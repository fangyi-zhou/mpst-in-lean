import Mpst.Scribble.Syntax

namespace Mpst.Scribble

private inductive TokenKind where
  | word (text : String)
  | symbol (text : String)
  | quoted (text : String)
  deriving BEq

private structure Token where
  kind : TokenKind
  pos : Position

private def advance (pos : Position) (c : Char) : Position :=
  if c == '\n' then ⟨pos.line + 1, 1⟩ else ⟨pos.line, pos.column + 1⟩

private def advanceAll (pos : Position) (chars : List Char) : Position :=
  chars.foldl advance pos

private def identifierStart (c : Char) : Bool :=
  c.isAlpha || c == '_'

private def identifierRest (c : Char) : Bool :=
  identifierStart c || c.isDigit || c == '\''

private def skipComment (starter : Char) (start : Position) :
    List Char → Position → Nat → Except Diagnostic (List Char × Position)
  | [], _, _ => .error ⟨start, "unterminated block comment"⟩
  | c :: d :: rest, pos, depth =>
      let next := advance (advance pos c) d
      if c == starter && d == '*' then
        skipComment starter start rest next (depth + 1)
      else if c == '*' && d == (if starter == '/' then '/' else ')') then
        match depth with
        | 0 => .ok (rest, next)
        | n + 1 => skipComment starter start rest next n
      else
        skipComment starter start (d :: rest) (advance pos c) depth
  | [_], _, _ => .error ⟨start, "unterminated block comment"⟩

private def readQuoted (start : Position) :
    List Char → Position → List Char → Except Diagnostic (String × List Char × Position)
  | [], _, _ => .error ⟨start, "unterminated quoted string"⟩
  | '"' :: rest, pos, acc => .ok (String.ofList acc.reverse, rest, advance pos '"')
  | '\\' :: c :: rest, pos, acc =>
      if c == '"' || c == '\\' then
        readQuoted start rest (advance (advance pos '\\') c) (c :: acc)
      else .error ⟨pos, "expected an escaped quote or backslash"⟩
  | c :: rest, pos, acc =>
      if c == '\n' || c == '\r' then .error ⟨start, "unterminated quoted string"⟩
      else readQuoted start rest (advance pos c) (c :: acc)

-- Each recursive call consumes at least one character. The caller supplies input length as fuel.
private def lex : Nat → List Char → Position → Array Token →
    Except Diagnostic (Array Token × Position)
  | _, [], pos, tokens => .ok (tokens, pos)
  | 0, _ :: _, pos, _ => .error ⟨pos, "lexer ran out of input budget"⟩
  | fuel + 1, '/' :: '/' :: rest, pos, tokens =>
      let (comment, remaining) := rest.span (· != '\n')
      lex fuel remaining (advanceAll (advance (advance pos '/') '/') comment) tokens
  | fuel + 1, '/' :: '*' :: rest, pos, tokens => do
      let (remaining, next) ← skipComment '/' pos rest (advance (advance pos '/') '*') 0
      lex fuel remaining next tokens
  | fuel + 1, '(' :: '*' :: rest, pos, tokens => do
      let (remaining, next) ← skipComment '(' pos rest (advance (advance pos '(') '*') 0
      lex fuel remaining next tokens
  | fuel + 1, '"' :: rest, pos, tokens => do
      let (value, remaining, next) ← readQuoted pos rest (advance pos '"') []
      lex fuel remaining next (tokens.push ⟨.quoted value, pos⟩)
  | fuel + 1, c :: rest, pos, tokens =>
      if c.isWhitespace then
        lex fuel rest (advance pos c) tokens
      else if identifierStart c then
        let (word, remaining) := rest.span identifierRest
        let kind := TokenKind.word (String.ofList (c :: word))
        lex fuel remaining (advanceAll (advance pos c) word) (tokens.push ⟨kind, pos⟩)
      else if "(){};,.:<>@[]".contains c then
        lex fuel rest (advance pos c) (tokens.push ⟨.symbol (String.singleton c), pos⟩)
      else
        .error ⟨pos, s!"unexpected character '{c}'"⟩

private structure Cursor where
  tokens : Array Token
  endPos : Position
  index : Nat := 0

private abbrev Parser := StateT Cursor (Except Diagnostic)

private def peek : Parser (Option Token) := do
  let cursor ← get
  pure cursor.tokens[cursor.index]?

private def reject (message : String) : Parser α := do
  let pos := (← peek).map Token.pos |>.getD (← get).endPos
  throw ⟨pos, message⟩

private def consume : Parser Unit := modify fun cursor => { cursor with index := cursor.index + 1 }

private def nextIs (kind : TokenKind) : Parser Bool := do
  pure ((← peek).any (·.kind == kind))

private def accept (kind : TokenKind) : Parser Bool := do
  let found ← nextIs kind
  if found then consume
  pure found

private def expect (kind : TokenKind) (text : String) : Parser Unit := do
  unless ← accept kind do reject s!"expected '{text}'"

private def word (text : String) : Parser Unit := expect (.word text) text
private def symbol (text : String) : Parser Unit := expect (.symbol text) text

private def reserved : List String :=
  ["module", "import", "as", "type", "sig", "global", "local", "protocol", "role",
   "from", "to", "choice", "at", "or", "rec", "continue", "do", "aux", "explicit",
   "connect", "disconnect", "wrap", "interruptible", "par"]

private def identifier : Parser Identifier := do
  if let some ⟨.word text, pos⟩ := ← peek then
    unless reserved.contains text do
      consume
      return ⟨text, pos⟩
  reject "expected an identifier"

private def quoted : Parser String := do
  if let some ⟨.quoted text, _⟩ := ← peek then
    consume
    return text
  reject "expected a quoted string"

private def remaining : Parser Nat := do
  let cursor ← get
  pure (cursor.tokens.size - cursor.index)

private def repeatWhile (test : Parser Bool) (item : Parser α) : Parser (List α) := do
  go ((← remaining) + 1) []
where
  go : Nat → List α → Parser (List α)
    | 0, _ => reject "parser ran out of input budget"
    | fuel + 1, acc => do
        if ← test then go fuel ((← item) :: acc) else pure acc.reverse

private def qualified : Parser Identifier := do
  let first ← identifier
  let rest ← repeatWhile (accept (.symbol ".")) identifier
  return { first with text := String.intercalate "." (first.text :: rest.map (·.text)) }

private def nonempty (item : Parser α) : Parser (List α) := do
  let first ← item
  return first :: (← repeatWhile (accept (.symbol ",")) item)

private def parentheses (items : Parser α) : Parser α := do
  symbol "("
  let value ← items
  symbol ")"
  pure value

private def payload : Parser Payload := do
  let first ← qualified
  if ← accept (.symbol ":") then
    if first.text.contains '.' then
      throw ⟨first.pos, "expected an unqualified payload name"⟩
    return ⟨some first, ← qualified⟩
  return ⟨none, first⟩

private def optionalItems (item : Parser α) : Parser (List α) :=
  parentheses do
    if ← nextIs (.symbol ")") then pure [] else nonempty item

private def transfer : Parser Interaction := do
  let label ← qualified
  let payloads ← if ← nextIs (.symbol "(") then optionalItems payload else pure []
  word "from"
  let sender ← identifier
  word "to"
  let receivers ← nonempty identifier
  symbol ";"
  return .transfer label payloads sender receivers

private def block : Nat → Parser (List Interaction)
  | 0 => reject "parser ran out of block nesting budget"
  | fuel + 1 => do
    symbol "{"
    let body ← repeatWhile (return (← peek).isSome && !(← nextIs (.symbol "}"))) do
      if ← accept (.word "choice") then
        word "at"
        let chooser ← identifier
        let first ← block fuel
        let others ← repeatWhile (accept (.word "or")) (block fuel)
        return .choice chooser (first :: others)
      else if ← accept (.word "rec") then
        return .recursion (← identifier) (← block fuel)
      else if ← accept (.word "continue") then
        let binder ← identifier
        symbol ";"
        return .continue binder
      else if ← accept (.word "do") then
        let name ← qualified
        let roles ← parentheses (nonempty identifier)
        symbol ";"
        return .call name roles
      else
        transfer
    symbol "}"
    pure body

private def protocol : Parser Protocol := do
  if ← accept (.word "global") then
    let _ ← accept (.word "protocol")
  else
    word "protocol"
  let name ← identifier
  let roles ← parentheses (nonempty (word "role" *> identifier))
  let body ← block ((← remaining) + 1)
  return ⟨name, roles, body⟩

private def importDecl : Parser Import := do
  let target ← qualified
  let alias ← if ← accept (.word "as") then some <$> identifier else pure none
  symbol ";"
  return ⟨target, alias⟩

private def externalDecl : Parser External := do
  let isSignature ← accept (.word "sig")
  unless isSignature do word "type"
  symbol "<"
  let schema ← identifier
  symbol ">"
  let externalName ← quoted
  word "from"
  let source ← quoted
  word "as"
  let alias ← identifier
  symbol ";"
  return ⟨isSignature, schema, externalName, source, alias⟩

private def document : Parser Document := do
  let name ← if ← accept (.word "module") then do
      let name ← qualified
      symbol ";"
      pure (some name)
    else pure none
  let imports ← repeatWhile (accept (.word "import")) importDecl
  let externals ← repeatWhile (return (← nextIs (.word "type")) || (← nextIs (.word "sig")))
    externalDecl
  let protocols ← repeatWhile (return (← peek).isSome) protocol
  return ⟨name, imports, externals, protocols⟩

/-- Parse an entire Scribble source file into the surface syntax. -/
def parse (source : String) : Except Diagnostic Document := do
  let chars := source.toList
  let (tokens, endPos) ← lex (chars.length + 1) chars {} #[]
  return (← document.run { tokens, endPos }).1

end Mpst.Scribble
