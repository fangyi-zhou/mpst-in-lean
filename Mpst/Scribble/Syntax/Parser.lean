import Mpst.Scribble.Syntax.Grammar
import Mpst.Scribble.Syntax.Lexer

namespace Mpst.Scribble

namespace Parsing

structure Cursor where
  tokens : Array Token
  endPos : Position
  index : Nat := 0

def Cursor.current (cursor : Cursor) : Option Token :=
  cursor.tokens[cursor.index]?

def Cursor.advance (cursor : Cursor) : Cursor :=
  { cursor with index := cursor.index + 1 }

abbrev Parser := StateT Cursor (Except Diagnostic)

def peek : Parser (Option Token) := Cursor.current <$> get

def reject (message : String) : Parser α := do
  let pos := (← peek).map Token.pos |>.getD (← get).endPos
  throw ⟨pos, message⟩

def consume : Parser Unit := modify Cursor.advance

def nextIs (kind : TokenKind) : Parser Bool :=
  (fun cursor : Cursor => cursor.current.any (·.kind == kind)) <$> get

def accept (kind : TokenKind) : Parser Bool := do
  let found ← nextIs kind
  if found then consume
  pure found

def expect (kind : TokenKind) (text : String) : Parser Unit := do
  unless ← accept kind do reject s!"expected '{text}'"

def word (text : String) : Parser Unit := expect (.word text) text
def symbol (text : String) : Parser Unit := expect (.symbol text) text

def identifier : Parser Identifier := do
  if let some ⟨.word text, pos⟩ := ← peek then
    unless reservedWords.contains text do
      consume
      return ⟨identifierText text, pos⟩
  reject "expected an identifier"

def quoted : Parser String := do
  if let some ⟨.quoted text, _⟩ := ← peek then
    consume
    return text
  reject "expected a quoted string"

def remaining : Parser Nat := do
  let cursor ← get
  pure (cursor.tokens.size - cursor.index)

def repeatWhile (test : Parser Bool) (item : Parser α) : Parser (List α) := do
  go ((← remaining) + 1) []
where
  go : Nat → List α → Parser (List α)
    | 0, _ => reject "parser ran out of input budget"
    | fuel + 1, acc => do
        if ← test then go fuel ((← item) :: acc) else pure acc.reverse

def qualifiedTail (first : Identifier) : Parser Identifier := do
  let rest ← repeatWhile (accept (.symbol ".")) identifier
  return { first with text := String.intercalate "." (first.text :: rest.map (·.text)) }

def qualified : Parser Identifier := identifier >>= qualifiedTail

def nonempty (item : Parser α) : Parser (List α) := do
  let first ← item
  return first :: (← repeatWhile (accept (.symbol ",")) item)

def parentheses (items : Parser α) : Parser α := do
  symbol "("
  let value ← items
  symbol ")"
  pure value

def payloadTail (first : Identifier) : Parser Payload := do
  if ← accept (.symbol ":") then
    return ⟨some first, ← qualified⟩
  let sort ← qualifiedTail first
  if ← nextIs (.symbol ":") then
    throw ⟨first.pos, "expected an unqualified payload name"⟩
  return ⟨none, sort⟩

def payload : Parser Payload := identifier >>= payloadTail

def optionalItems (item : Parser α) : Parser (List α) :=
  parentheses do
    if ← nextIs (.symbol ")") then pure [] else nonempty item

def transferPayloads : Parser (List Payload) := do
  if ← nextIs (.symbol "(") then optionalItems payload else pure []

def transfer : Parser Interaction := do
  let label ← qualified
  let payloads ← transferPayloads
  word "from"
  let sender ← identifier
  word "to"
  let receivers ← nonempty identifier
  symbol ";"
  return .transfer label payloads sender receivers

def callBody : Parser Interaction := do
  let name ← qualified
  let roles ← parentheses (nonempty identifier)
  symbol ";"
  return .call name roles

def continuationBody : Parser Interaction := do
  let binder ← identifier
  symbol ";"
  pure (.continue binder)

def choiceBody (nested : Parser (List Interaction)) : Parser Interaction := do
  word "at"
  let chooser ← identifier
  let first ← nested
  let others ← repeatWhile (accept (.word "or")) nested
  return .choice chooser (first :: others)

def recursionBody (nested : Parser (List Interaction)) : Parser Interaction := do
  return .recursion (← identifier) (← nested)

def interaction (nested : Parser (List Interaction)) : Parser Interaction := do
  if ← accept (.word "choice") then
    choiceBody nested
  else if ← accept (.word "rec") then
    recursionBody nested
  else if ← accept (.word "continue") then
    continuationBody
  else if ← accept (.word "do") then
    callBody
  else
    transfer

def blockHasNext : Parser Bool :=
  (fun cursor : Cursor => cursor.current.any (·.kind != .symbol "}")) <$> get

def block : Nat → Parser (List Interaction)
  | 0 => reject "parser ran out of block nesting budget"
  | fuel + 1 => do
    symbol "{"
    let body ← repeatWhile blockHasNext (interaction (block fuel))
    symbol "}"
    pure body

def protocolHeader : Parser Unit := do
  if ← accept (.word "global") then
    let _ ← accept (.word "protocol")
  else
    word "protocol"

def auxiliary : Parser Bool := do
  if ← accept (.word "aux") then pure true else pure false

def protocol : Parser Protocol := do
  let isAux ← auxiliary
  protocolHeader
  let name ← identifier
  let roles ← parentheses (nonempty (word "role" *> identifier))
  let body ← block ((← remaining) + 1)
  return ⟨name, roles, body, isAux⟩

def importAlias : Parser (Option Identifier) := do
  if ← accept (.word "as") then some <$> identifier else pure none

def importBody : Parser Import := do
  let target ← qualified
  let alias ← importAlias
  symbol ";"
  return ⟨target, alias⟩

def externalKind : Parser Bool := do
  if ← accept (.word "sig") then pure true else word "type" *> pure false

def externalDecl : Parser External := do
  let isSignature ← externalKind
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

def moduleHeader : Parser (Option Identifier) := do
  if ← accept (.word "module") then some <$> (qualified <* symbol ";") else pure none

def externalHasNext : Parser Bool :=
  (fun cursor : Cursor => cursor.current.any
    (fun token => token.kind == .word "type" || token.kind == .word "sig")) <$> get

def hasToken : Parser Bool :=
  (fun cursor : Cursor => cursor.current.isSome) <$> get

def document : Parser Document := do
  let name ← moduleHeader
  let imports ← repeatWhile (accept (.word "import")) importBody
  let externals ← repeatWhile externalHasNext externalDecl
  let protocols ← repeatWhile hasToken protocol
  return ⟨name, imports, externals, protocols⟩

end Parsing

open Parsing

/-- Parse all tokens in a Scribble document. `endPos` locates end-of-input errors. -/
def parseTokens (tokens : Array Token) (endPos : Position) : Except Diagnostic Document := do
  let (result, after) ← document.run { tokens, endPos }
  match after.current with
  | some token => .error ⟨token.pos, "expected end of input"⟩
  | none => .ok result

/-- Parse an entire Scribble source file into the surface syntax. -/
def parse (source : String) : Except Diagnostic Document := do
  let (tokens, endPos) ← tokenize source
  parseTokens tokens endPos

end Mpst.Scribble
