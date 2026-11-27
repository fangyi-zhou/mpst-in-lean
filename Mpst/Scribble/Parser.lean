import Mpst.Scribble.Grammar

namespace Mpst.Scribble

private def advance (pos : Position) (c : Char) : Position :=
  if c == '\n' then ⟨pos.line + 1, 1⟩ else ⟨pos.line, pos.column + 1⟩

private def advanceAll (pos : Position) (chars : List Char) : Position :=
  chars.foldl advance pos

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

private def Cursor.current (cursor : Cursor) : Option Token :=
  cursor.tokens[cursor.index]?

private def Cursor.advance (cursor : Cursor) : Cursor :=
  { cursor with index := cursor.index + 1 }

private abbrev Parser := StateT Cursor (Except Diagnostic)

private def peek : Parser (Option Token) := Cursor.current <$> get

private def reject (message : String) : Parser α := do
  let pos := (← peek).map Token.pos |>.getD (← get).endPos
  throw ⟨pos, message⟩

private def consume : Parser Unit := modify Cursor.advance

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

private def identifier : Parser Identifier := do
  if let some ⟨.word text, pos⟩ := ← peek then
    unless reservedWords.contains text do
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

private def continuationBody : Parser Interaction := do
  let binder ← identifier
  symbol ";"
  pure (.continue binder)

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
        continuationBody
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

private def Cursor.unread (cursor : Cursor) : List Token :=
  cursor.tokens.toList.drop cursor.index

private theorem Cursor.unread_advance {cursor : Cursor} {token : Token}
    (head : cursor.current = some token) :
    cursor.unread = token :: cursor.advance.unread := by
  simp only [Cursor.current] at head
  calc
    cursor.unread = cursor.tokens.toList[cursor.index]?.toList ++ cursor.advance.unread :=
      List.drop_eq_getElem?_toList_append
    _ = token :: cursor.advance.unread := by rw [Array.getElem?_toList, head]; rfl

private def Cursor.WordsWellFormed (cursor : Cursor) : Prop :=
  ∀ text pos, (⟨.word text, pos⟩ : Token) ∈ cursor.unread → IsWord text

/-- Successful runs consume a prefix described by the production, preserving the
remaining input for the next production. Word shape is supplied by the lexer. -/
private def Parser.Sound (parser : Parser α) (rule : Grammar α) : Prop :=
  ∀ before value after, before.WordsWellFormed → parser.run before = .ok (value, after) →
    ∃ consumed, before.unread = consumed ++ after.unread ∧ rule consumed value

private theorem Parser.Sound.pure (value : α) :
    Parser.Sound (pure value) (pure value) := by
  intro before result after _ run
  change Except.ok (value, before) = Except.ok (result, after) at run
  cases run
  exact ⟨[], rfl, rfl, rfl⟩

@[simp] private theorem pure_ok (value : α) :
    (pure value : Except Diagnostic α) = .ok value := rfl

@[simp] private theorem bind_ok (value : α) (next : α → Except Diagnostic β) :
    (Except.ok value >>= next) = next value := rfl

@[simp] private theorem bind_error (err : Diagnostic) (next : α → Except Diagnostic β) :
    (Except.error err >>= next) = .error err := rfl

@[simp] private theorem map_ok (value : α) (f : α → β) :
    (f <$> (Except.ok value : Except Diagnostic α)) = .ok (f value) := rfl

private theorem Parser.Sound.bind {p : Parser α} {g : Grammar α}
    {next : α → Parser β} {rule : α → Grammar β}
    (firstSound : p.Sound g) (nextSound : ∀ a, (next a).Sound (rule a)) :
    (p >>= next).Sound (g >>= rule) := by
  intro before result after words run
  rw [StateT.run_bind] at run
  cases first : p.run before with
  | error d => simp [first] at run
  | ok pair =>
    obtain ⟨value, middle⟩ := pair
    obtain ⟨left, leftSplit, leftRule⟩ := firstSound before value middle words first
    have middleWords : middle.WordsWellFormed := by
      intro text pos mem
      exact words text pos (by rw [leftSplit]; exact List.mem_append_right _ mem)
    have nextRun : (next value).run middle = .ok (result, after) := by
      simpa only [first, bind_ok] using run
    obtain ⟨right, rightSplit, rightRule⟩ := nextSound value middle result after middleWords nextRun
    exact ⟨left ++ right, by simp [leftSplit, rightSplit, List.append_assoc],
      left, right, value, rfl, leftRule, rightRule⟩

@[simp] private theorem run_peek (cursor : Cursor) :
    peek.run cursor = .ok (cursor.current, cursor) := rfl

@[simp] private theorem run_consume (cursor : Cursor) :
    consume.run cursor = .ok ((), cursor.advance) := rfl

@[simp] private theorem run_reject (cursor : Cursor) (message : String) :
    (reject message : Parser α).run cursor =
    .error ⟨(cursor.current.map Token.pos).getD cursor.endPos, message⟩ := rfl

@[simp] private theorem run_accept (kind : TokenKind) (cursor : Cursor) :
    (accept kind).run cursor =
    if cursor.current.any (·.kind == kind) then .ok (true, cursor.advance) else .ok (false, cursor) := by
  cases h : cursor.current.any (·.kind == kind) <;> simp [accept, nextIs, h]

private theorem accept_sound (kind : TokenKind) :
    (accept kind).Sound (fun tokens found =>
      if found then Grammar.terminal kind tokens () else tokens = []) := by
  intro before result after _ run
  cases current : before.current with
  | none =>
    obtain ⟨rfl, rfl⟩ : false = result ∧ before = after := by simpa [current] using run
    exact ⟨[], rfl, rfl⟩
  | some token =>
    by_cases matchesKind : token.kind = kind
    · obtain ⟨rfl, rfl⟩ : true = result ∧ before.advance = after := by
        simpa [current, matchesKind] using run
      refine ⟨[token], before.unread_advance current, token.pos, ?_⟩
      cases token
      cases matchesKind
      rfl
    · obtain ⟨rfl, rfl⟩ : false = result ∧ before = after := by
        simpa [current, matchesKind] using run
      exact ⟨[], rfl, rfl⟩

private theorem expect_sound (kind : TokenKind) (text : String) :
    (expect kind text).Sound (Grammar.terminal kind) := by
  intro before result after words run
  rw [expect, StateT.run_bind] at run
  cases accepted : (accept kind).run before with
  | error err => simp [accepted] at run
  | ok pair =>
    obtain ⟨found, middle⟩ := pair
    cases found with
    | false => simp [accepted] at run
    | true =>
      cases result
      have eq : middle = after := by simpa [accepted] using run
      subst after
      simpa using accept_sound kind before true middle words accepted

private theorem identifier_sound : identifier.Sound Grammar.simpleName := by
  intro before result after words run
  cases current : before.current with
  | none => simp [identifier, current] at run
  | some token =>
    obtain ⟨kind, pos⟩ := token
    cases kind with
    | symbol text => simp [identifier, current] at run
    | quoted text => simp [identifier, current] at run
    | word text =>
      by_cases reserved : text ∈ reservedWords
      · simp [identifier, current, reserved] at run
      · have eq : (⟨text, pos⟩ : Identifier) = result ∧ before.advance = after := by
          simpa [identifier, current, reserved] using run
        obtain ⟨rfl, rfl⟩ := eq
        have split := before.unread_advance current
        refine ⟨[⟨.word text, pos⟩], split, rfl, reserved, words text pos ?_⟩
        rw [split]
        simp

private theorem quoted_sound : quoted.Sound Grammar.quoted := by
  intro before result after _ run
  cases current : before.current with
  | none => simp [quoted, current] at run
  | some token =>
    obtain ⟨kind, pos⟩ := token
    cases kind with
    | word text => simp [quoted, current] at run
    | symbol text => simp [quoted, current] at run
    | quoted text =>
      have eq : text = result ∧ before.advance = after := by simpa [quoted, current] using run
      obtain ⟨rfl, rfl⟩ := eq
      exact ⟨[⟨.quoted text, pos⟩], before.unread_advance current, pos, rfl⟩

private theorem continuationBody_sound : continuationBody.Sound Grammar.continuationBody :=
  Parser.Sound.bind identifier_sound fun binder =>
    Parser.Sound.bind (expect_sound (.symbol ";") ";") fun _ =>
      Parser.Sound.pure (Interaction.continue binder)

end Mpst.Scribble
