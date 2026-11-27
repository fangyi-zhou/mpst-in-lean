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

private def nextIs (kind : TokenKind) : Parser Bool :=
  (fun cursor : Cursor => cursor.current.any (·.kind == kind)) <$> get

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

private def qualifiedTail (first : Identifier) : Parser Identifier := do
  let rest ← repeatWhile (accept (.symbol ".")) identifier
  return { first with text := String.intercalate "." (first.text :: rest.map (·.text)) }

private def qualified : Parser Identifier := identifier >>= qualifiedTail

private def nonempty (item : Parser α) : Parser (List α) := do
  let first ← item
  return first :: (← repeatWhile (accept (.symbol ",")) item)

private def parentheses (items : Parser α) : Parser α := do
  symbol "("
  let value ← items
  symbol ")"
  pure value

private def payloadTail (first : Identifier) : Parser Payload := do
  if ← accept (.symbol ":") then
    return ⟨some first, ← qualified⟩
  let sort ← qualifiedTail first
  if ← nextIs (.symbol ":") then
    throw ⟨first.pos, "expected an unqualified payload name"⟩
  return ⟨none, sort⟩

private def payload : Parser Payload := identifier >>= payloadTail

private def optionalItems (item : Parser α) : Parser (List α) :=
  parentheses do
    if ← nextIs (.symbol ")") then pure [] else nonempty item

private def transferPayloads : Parser (List Payload) := do
  if ← nextIs (.symbol "(") then optionalItems payload else pure []

private def transfer : Parser Interaction := do
  let label ← qualified
  let payloads ← transferPayloads
  word "from"
  let sender ← identifier
  word "to"
  let receivers ← nonempty identifier
  symbol ";"
  return .transfer label payloads sender receivers

private def callBody : Parser Interaction := do
  let name ← qualified
  let roles ← parentheses (nonempty identifier)
  symbol ";"
  return .call name roles

private def continuationBody : Parser Interaction := do
  let binder ← identifier
  symbol ";"
  pure (.continue binder)

private def choiceBody (nested : Parser (List Interaction)) : Parser Interaction := do
  word "at"
  let chooser ← identifier
  let first ← nested
  let others ← repeatWhile (accept (.word "or")) nested
  return .choice chooser (first :: others)

private def recursionBody (nested : Parser (List Interaction)) : Parser Interaction := do
  return .recursion (← identifier) (← nested)

private def interaction (nested : Parser (List Interaction)) : Parser Interaction := do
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

private def blockHasNext : Parser Bool :=
  (fun cursor : Cursor => cursor.current.any (·.kind != .symbol "}")) <$> get

private def block : Nat → Parser (List Interaction)
  | 0 => reject "parser ran out of block nesting budget"
  | fuel + 1 => do
    symbol "{"
    let body ← repeatWhile blockHasNext (interaction (block fuel))
    symbol "}"
    pure body

private def protocolHeader : Parser Unit := do
  if ← accept (.word "global") then
    let _ ← accept (.word "protocol")
  else
    word "protocol"

private def protocol : Parser Protocol := do
  protocolHeader
  let name ← identifier
  let roles ← parentheses (nonempty (word "role" *> identifier))
  let body ← block ((← remaining) + 1)
  return ⟨name, roles, body⟩

private def importAlias : Parser (Option Identifier) := do
  if ← accept (.word "as") then some <$> identifier else pure none

private def importBody : Parser Import := do
  let target ← qualified
  let alias ← importAlias
  symbol ";"
  return ⟨target, alias⟩

private def externalKind : Parser Bool := do
  if ← accept (.word "sig") then pure true else word "type" *> pure false

private def externalDecl : Parser External := do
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

private def moduleHeader : Parser (Option Identifier) := do
  if ← accept (.word "module") then some <$> (qualified <* symbol ";") else pure none

private def externalHasNext : Parser Bool :=
  (fun cursor : Cursor => cursor.current.any
    (fun token => token.kind == .word "type" || token.kind == .word "sig")) <$> get

private def hasToken : Parser Bool :=
  (fun cursor : Cursor => cursor.current.isSome) <$> get

private def document : Parser Document := do
  let name ← moduleHeader
  let imports ← repeatWhile (accept (.word "import")) importBody
  let externals ← repeatWhile externalHasNext externalDecl
  let protocols ← repeatWhile hasToken protocol
  return ⟨name, imports, externals, protocols⟩

/-- Parse all tokens in a Scribble document. `endPos` locates end-of-input errors. -/
def parseTokens (tokens : Array Token) (endPos : Position) : Except Diagnostic Document := do
  let (result, after) ← document.run { tokens, endPos }
  match after.current with
  | some token => .error ⟨token.pos, "expected end of input"⟩
  | none => .ok result

/-- Parse an entire Scribble source file into the surface syntax. -/
def parse (source : String) : Except Diagnostic Document := do
  let chars := source.toList
  let (tokens, endPos) ← lex (chars.length + 1) chars {} #[]
  parseTokens tokens endPos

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

private abbrev Cursor.WordsWellFormed (cursor : Cursor) : Prop :=
  Token.WordsWellFormed cursor.unread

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

private theorem Parser.Sound.weaken {p : Parser α} {narrow broad : Grammar α}
    (sound : p.Sound narrow) (contains : ∀ ts v, narrow ts v → broad ts v) :
    p.Sound broad := by
  intro before value after words run
  obtain ⟨consumed, split, derives⟩ := sound before value after words run
  exact ⟨consumed, split, contains _ _ derives⟩

private theorem Parser.Sound.map {p : Parser α} {g : Grammar α} (f : α → β)
    (sound : p.Sound g) : (f <$> p).Sound (f <$> g) :=
  Parser.Sound.bind sound (fun value => Parser.Sound.pure (f value))

private theorem Parser.Sound.seqRight {p : Parser α} {g : Grammar α}
    {next : Parser β} {rule : Grammar β} (firstSound : p.Sound g)
    (nextSound : next.Sound rule) : (p *> next).Sound (g *> rule) :=
  Parser.Sound.bind firstSound (fun _ => nextSound)

private theorem Parser.Sound.seqLeft {p : Parser α} {g : Grammar α}
    {next : Parser β} {rule : Grammar β} (firstSound : p.Sound g)
    (nextSound : next.Sound rule) : (p <* next).Sound (g <* rule) :=
  Parser.Sound.bind firstSound (fun value => nextSound.seqRight (Parser.Sound.pure value))

private abbrev TestGrammar (separator : Grammar Unit) : Grammar Bool :=
  fun tokens result => if result then separator tokens () else tokens = []

private theorem Parser.Sound.inspect (inspect : Cursor → α) :
    (inspect <$> (get : Parser Cursor)).Sound (fun tokens _ => tokens = []) := by
  intro before result after _ run
  simp at run
  rw [← run.2]
  exact ⟨[], rfl, rfl⟩

private theorem nextIs_sound (kind : TokenKind) :
    (nextIs kind).Sound (fun tokens _ => tokens = []) :=
  Parser.Sound.inspect (fun (cursor : Cursor) => cursor.current.any (fun token : Token => token.kind == kind))

private theorem lookahead_sound {test : Parser Bool} {yes no : Parser α}
    {left right : Grammar α} (check : test.Sound (fun tokens _ => tokens = []))
    (yesSound : yes.Sound left) (noSound : no.Sound right) :
    (do if ← test then yes else no : Parser α).Sound (Grammar.either left right) := by
  let rule (found : Bool) : Grammar α := if found then left else right
  refine (Parser.Sound.bind (rule := rule) check (fun found => ?_)).weaken ?_
  · cases found
    · exact noSound
    · exact yesSound
  · intro tokens value derives
    obtain ⟨prefixTokens, suffixTokens, found, rfl, empty, branch⟩ := derives
    subst prefixTokens
    cases found
    · exact .inr branch
    · exact .inl branch

private theorem remaining_sound : remaining.Sound (fun tokens _ => tokens = []) :=
  Parser.Sound.inspect (fun cursor => cursor.tokens.size - cursor.index)

private theorem repeatLoop_sound {test : Parser Bool} {separator : Grammar Unit}
    {item : Parser α} {g : Grammar α}
    (testSound : test.Sound (TestGrammar separator))
    (itemSound : item.Sound g) (fuel : Nat) (acc : List α) :
    (repeatWhile.go test item fuel acc).Sound (fun tokens result =>
      ∃ values, result = acc.reverse ++ values ∧ Grammar.Many (separator *> g) tokens values) := by
  induction fuel generalizing acc with
  | zero =>
    intro before result after _ run
    simp [repeatWhile.go] at run
  | succ fuel ih =>
    rw [repeatWhile.go]
    let rule (found : Bool) : Grammar (List α) := fun tokens result =>
      if found then
        (g >>= fun value => fun ts out =>
          ∃ values, out = (value :: acc).reverse ++ values ∧
            Grammar.Many (separator *> g) ts values) tokens result
      else (pure acc.reverse : Grammar (List α)) tokens result
    refine (Parser.Sound.bind (rule := rule) testSound (fun found => ?_)).weaken ?_
    · cases found
      · exact Parser.Sound.pure _
      · exact Parser.Sound.bind itemSound (fun value => ih (value :: acc))
    · intro tokens result derives
      obtain ⟨prefixTokens, suffixTokens, found, rfl, prefixDerives, suffixDerives⟩ := derives
      cases found
      · have : prefixTokens = [] := prefixDerives
        subst prefixTokens
        obtain ⟨rfl, rfl⟩ := suffixDerives
        exact ⟨[], by simp, .nil⟩
      · obtain ⟨itemTokens, restTokens, value, rfl, itemDerives, suffixDerives⟩ := suffixDerives
        obtain ⟨values, rfl, restDerives⟩ := suffixDerives
        have first : (separator *> g) (prefixTokens ++ itemTokens) value :=
          ⟨prefixTokens, itemTokens, (), rfl, prefixDerives, itemDerives⟩
        exact ⟨value :: values, by simp [List.reverse_cons, List.append_assoc],
          List.append_assoc prefixTokens itemTokens restTokens ▸ Grammar.Many.cons first restDerives⟩

private theorem repeatWhile_sound {test : Parser Bool} {separator : Grammar Unit}
    {item : Parser α} {g : Grammar α}
    (testSound : test.Sound (TestGrammar separator)) (itemSound : item.Sound g) :
    (repeatWhile test item).Sound (Grammar.Many (separator *> g)) := by
  refine (Parser.Sound.bind remaining_sound
    (fun fuel => repeatLoop_sound testSound itemSound (fuel + 1) [])).weaken ?_
  intro tokens result derives
  obtain ⟨prefixTokens, rest, _, rfl, empty, values, rfl, derivation⟩ := derives
  subst prefixTokens
  exact derivation

private theorem nonempty_sound {item : Parser α} {g : Grammar α} (sound : item.Sound g) :
    (nonempty item).Sound (Grammar.separated "," g) :=
  Parser.Sound.bind sound fun first =>
    (repeatWhile_sound (accept_sound (.symbol ",")) sound).map (first :: ·)

private theorem parentheses_sound {inner : Parser α} {g : Grammar α}
    (sound : inner.Sound g) : (parentheses inner).Sound (Grammar.parens g) := by
  let left := expect_sound (.symbol "(") "("
  let right := expect_sound (.symbol ")") ")"
  exact left.seqRight (sound.seqLeft right)

private theorem optionalItems_sound {item : Parser α} {g : Grammar α} (sound : item.Sound g) :
    (optionalItems item).Sound (Grammar.parens (Grammar.either (pure []) (Grammar.separated "," g))) :=
  parentheses_sound (lookahead_sound (nextIs_sound (.symbol ")"))
    (Parser.Sound.pure []) (nonempty_sound sound))

private theorem Parser.Sound.reject (message : String) (rule : Grammar α) :
    (reject message).Sound rule := by
  intro before value after _ run
  simp at run

private theorem Parser.Sound.throw (diagnostic : Diagnostic) (rule : Grammar α) :
    (throw diagnostic : Parser α).Sound rule := by
  intro before value after _ run
  change Except.error diagnostic = Except.ok (value, after) at run
  cases run

private theorem acceptedBranch_sound {kind : TokenKind} {yes no : Parser α}
    {left right : Grammar α} (yesSound : yes.Sound left) (noSound : no.Sound right) :
    (do if ← accept kind then yes else no : Parser α).Sound
      (Grammar.either (Grammar.terminal kind *> left) right) := by
  let rule (found : Bool) : Grammar α := if found then left else right
  refine (Parser.Sound.bind (rule := rule) (accept_sound kind) (fun found => ?_)).weaken ?_
  · cases found
    · exact noSound
    · exact yesSound
  · intro tokens value derives
    obtain ⟨prefixTokens, suffixTokens, found, rfl, prefixDerives, suffixDerives⟩ := derives
    cases found
    · have empty : prefixTokens = [] := prefixDerives
      subst prefixTokens
      exact .inr suffixDerives
    · exact .inl ⟨prefixTokens, suffixTokens, (), rfl, prefixDerives, suffixDerives⟩

private theorem word_sound (text : String) : (word text).Sound (Grammar.keyword text) :=
  expect_sound (.word text) text

private theorem symbol_sound (text : String) : (symbol text).Sound (Grammar.symbol text) :=
  expect_sound (.symbol text) text

private theorem qualifiedTail_sound (first : Identifier) :
    (qualifiedTail first).Sound (Grammar.qualifiedTail first) :=
  Parser.Sound.bind (repeatWhile_sound (accept_sound (.symbol ".")) identifier_sound) fun rest =>
    Parser.Sound.pure ({ first with
      text := String.intercalate "." (first.text :: rest.map Identifier.text) } : Identifier)

private theorem qualified_sound : qualified.Sound Grammar.qualifiedName :=
  Parser.Sound.bind identifier_sound qualifiedTail_sound

private theorem payload_sound : payload.Sound Grammar.payload := by
  refine Parser.Sound.bind identifier_sound (fun first => ?_)
  unfold payloadTail Grammar.payloadTail
  refine acceptedBranch_sound (qualified_sound.map (fun sort => (⟨some first, sort⟩ : Payload))) ?_
  refine Parser.Sound.bind (qualifiedTail_sound first) (fun sort => ?_)
  let rule : Grammar Payload := pure ⟨none, sort⟩
  exact (lookahead_sound (nextIs_sound (.symbol ":"))
    (Parser.Sound.throw ⟨first.pos, "expected an unqualified payload name"⟩ rule)
    (Parser.Sound.pure ⟨none, sort⟩)).weaken fun _ _ derives => derives.elim id id

private theorem transferPayloads_sound : transferPayloads.Sound Grammar.transferPayloads :=
  lookahead_sound (nextIs_sound (.symbol "(")) (optionalItems_sound payload_sound)
    (Parser.Sound.pure [])

private theorem transfer_sound : transfer.Sound Grammar.transfer :=
  Parser.Sound.bind qualified_sound fun label =>
    Parser.Sound.bind transferPayloads_sound fun payloads =>
      (word_sound "from").seqRight
        (Parser.Sound.bind identifier_sound fun sender =>
          (word_sound "to").seqRight
            (Parser.Sound.bind (nonempty_sound identifier_sound) fun receivers =>
              (symbol_sound ";").seqRight (Parser.Sound.pure (Interaction.transfer label payloads sender receivers))))

private theorem callBody_sound : callBody.Sound Grammar.callBody :=
  Parser.Sound.bind qualified_sound fun target =>
    Parser.Sound.bind (parentheses_sound (nonempty_sound identifier_sound)) fun roles =>
      (symbol_sound ";").seqRight (Parser.Sound.pure (Interaction.call target roles))

private theorem protocolHeader_sound : protocolHeader.Sound Grammar.protocolHeader := by
  unfold protocolHeader Grammar.protocolHeader
  refine acceptedBranch_sound ?_ (word_sound "protocol")
  exact ((accept_sound (.word "protocol")).map fun _ => ()).weaken fun _ _ derives => by
    obtain ⟨prefixTokens, suffixTokens, found, rfl, prefixDerives, empty, rfl⟩ := derives
    subst suffixTokens
    rw [List.append_nil]
    cases found
    · exact .inr ⟨prefixDerives, rfl⟩
    · exact .inl prefixDerives

private theorem importAlias_sound : importAlias.Sound Grammar.importAlias :=
  acceptedBranch_sound (identifier_sound.map some) (Parser.Sound.pure none)

private theorem importBody_sound : importBody.Sound Grammar.importBody :=
  Parser.Sound.bind qualified_sound fun target =>
    Parser.Sound.bind importAlias_sound fun alias =>
      (symbol_sound ";").seqRight (Parser.Sound.pure (⟨target, alias⟩ : Import))

private theorem externalKind_sound : externalKind.Sound Grammar.externalKind :=
  acceptedBranch_sound (Parser.Sound.pure true)
    ((word_sound "type").seqRight (Parser.Sound.pure false))

private theorem externalDecl_sound : externalDecl.Sound Grammar.externalDecl :=
  Parser.Sound.bind externalKind_sound fun isSignature =>
    (symbol_sound "<").seqRight
      (Parser.Sound.bind identifier_sound fun schema =>
        (symbol_sound ">").seqRight
          (Parser.Sound.bind quoted_sound fun externalName =>
            (word_sound "from").seqRight
              (Parser.Sound.bind quoted_sound fun source =>
                (word_sound "as").seqRight
                  (Parser.Sound.bind identifier_sound fun alias =>
                    (symbol_sound ";").seqRight
                      (Parser.Sound.pure (⟨isSignature, schema, externalName, source, alias⟩ : External))))))

private theorem moduleHeader_sound : moduleHeader.Sound Grammar.moduleHeader :=
  acceptedBranch_sound ((qualified_sound.seqLeft (symbol_sound ";")).map some)
    (Parser.Sound.pure none)

private theorem many_mono {smaller larger : Grammar α} {tokens : List Token} {values : List α}
    (map : ∀ ts x, smaller ts x → larger ts x) (derivation : Grammar.Many smaller tokens values) :
    Grammar.Many larger tokens values := by
  induction derivation with
  | nil => exact .nil
  | cons head _ ih => exact .cons (map _ _ head) ih

private theorem repeatLookahead_sound {test : Parser Bool} {item : Parser α} {g : Grammar α}
    (check : test.Sound (fun ts _ => ts = [])) (itemSound : item.Sound g) :
    (repeatWhile test item).Sound (Grammar.Many g) := by
  have testSound : test.Sound (TestGrammar (pure ())) :=
    check.weaken fun _ found empty => by
      cases found
      · exact empty
      · exact ⟨empty, rfl⟩
  refine (repeatWhile_sound testSound itemSound).weaken (fun _ _ => many_mono ?_)
  intro tokens value step
  obtain ⟨prefixTokens, suffixTokens, _, rfl, empty, derivation⟩ := step
  have : prefixTokens = [] := empty.1
  subst prefixTokens
  exact derivation

private theorem branches_of_many {firstTokens tokens : List Token} {first : List Interaction}
    {others : List (List Interaction)} (head : Grammar.Block firstTokens first)
    (tail : Grammar.Many (Grammar.keyword "or" *> Grammar.Block) tokens others) :
    Grammar.Branches (firstTokens ++ tokens) (first :: others) := by
  induction tail generalizing firstTokens first with
  | nil =>
    simpa only [List.append_nil] using Grammar.Branches.single head
  | cons step _ ih =>
    obtain ⟨orTokens, nextTokens, _, rfl, ⟨orPos, rfl⟩, next⟩ := step
    rw [List.append_assoc]
    exact .cons (pos := orPos) head (ih next)

private def choiceDerivation : Grammar Interaction := do
  Grammar.keyword "at"
  let chooser ← Grammar.simpleName
  let first ← Grammar.Block
  let others ← Grammar.Many (Grammar.keyword "or" *> Grammar.Block)
  pure (.choice chooser (first :: others))

private theorem choiceBody_sound {nested : Parser (List Interaction)}
    (inner : nested.Sound Grammar.Block) :
    (choiceBody nested).Sound choiceDerivation :=
  (word_sound "at").seqRight
    (Parser.Sound.bind identifier_sound fun chooser =>
      Parser.Sound.bind inner fun first =>
        (repeatWhile_sound (accept_sound (.word "or")) inner).map
          fun others => Interaction.choice chooser (first :: others))

private theorem choice_derives (tokens : List Token) (value : Interaction)
    (derivation : (Grammar.keyword "choice" *> choiceDerivation) tokens value) :
    Grammar.Interaction tokens value := by
  obtain ⟨choiceTokens, tailTokens, _, rfl, ⟨choicePos, rfl⟩, tail⟩ := derivation
  obtain ⟨atTokens, tailTokens, _, rfl, ⟨atPos, rfl⟩, tail⟩ := tail
  obtain ⟨nameTokens, tailTokens, chooser, rfl, name, tail⟩ := tail
  obtain ⟨firstTokens, tailTokens, first, rfl, head, tail⟩ := tail
  obtain ⟨restTokens, endTokens, others, rfl, rest, empty, rfl⟩ := tail
  subst endTokens
  simp only [List.append_nil]
  change Grammar.Interaction (⟨.word "choice", choicePos⟩ :: ⟨.word "at", atPos⟩ ::
    (nameTokens ++ (firstTokens ++ restTokens))) (.choice chooser (first :: others))
  exact .choice name (branches_of_many head rest)

private def recursionDerivation : Grammar Interaction := do
  let binder ← Grammar.simpleName
  let body ← Grammar.Block
  pure (.recursion binder body)

private theorem recursionBody_sound {nested : Parser (List Interaction)}
    (inner : nested.Sound Grammar.Block) :
    (recursionBody nested).Sound recursionDerivation :=
  Parser.Sound.bind identifier_sound fun binder =>
    inner.map (Interaction.recursion binder)

private theorem recursion_derives (tokens : List Token) (value : Interaction)
    (derivation : (Grammar.keyword "rec" *> recursionDerivation) tokens value) :
    Grammar.Interaction tokens value := by
  obtain ⟨recTokens, tailTokens, _, rfl, ⟨recPos, rfl⟩, tail⟩ := derivation
  obtain ⟨nameTokens, tailTokens, binder, rfl, name, tail⟩ := tail
  obtain ⟨bodyTokens, endTokens, body, rfl, bodyRule, empty, rfl⟩ := tail
  subst endTokens
  simp only [List.append_nil]
  exact Grammar.Interaction.recursion (pos := recPos) (nameTokens := nameTokens) name bodyRule

private theorem acceptedProduction_sound {kind : TokenKind} {yes no : Parser α}
    {left full : Grammar α} (yesSound : yes.Sound left) (noSound : no.Sound full)
    (derives : ∀ ts x, (Grammar.terminal kind *> left) ts x → full ts x) :
    (do if ← accept kind then yes else no : Parser α).Sound full :=
  (acceptedBranch_sound yesSound noSound).weaken fun ts x derivation => derivation.elim (derives ts x) id

private theorem interaction_sound {nested : Parser (List Interaction)}
    (inner : nested.Sound Grammar.Block) : (interaction nested).Sound Grammar.Interaction := by
  unfold interaction
  apply acceptedProduction_sound (choiceBody_sound inner) _ choice_derives
  apply acceptedProduction_sound (recursionBody_sound inner) _ recursion_derives
  apply acceptedProduction_sound continuationBody_sound _ (fun _ _ => Grammar.Interaction.continuation)
  apply acceptedProduction_sound callBody_sound _ (fun _ _ => Grammar.Interaction.call)
  exact transfer_sound.weaken (fun _ _ => Grammar.Interaction.transfer)

private theorem sequence_of_many {tokens : List Token} {values : List Interaction}
    (many : Grammar.Many Grammar.Interaction tokens values) :
    Grammar.Sequence tokens values := by
  induction many with
  | nil => exact .nil
  | cons head _ ih => exact .cons head ih

private theorem block_sound (fuel : Nat) : (block fuel).Sound Grammar.Block := by
  induction fuel with
  | zero => exact Parser.Sound.reject _ _
  | succ fuel ih =>
    rw [block]
    have check : blockHasNext.Sound (fun ts _ => ts = []) :=
      Parser.Sound.inspect (fun (cursor : Cursor) => cursor.current.any
        (fun token : Token => token.kind != .symbol "}"))
    let body := repeatLookahead_sound check (interaction_sound ih)
    refine ((symbol_sound "{").seqRight (body.seqLeft (symbol_sound "}"))).weaken ?_
    intro tokens result derivation
    obtain ⟨openTokens, tailTokens, _, rfl, ⟨openPos, rfl⟩, tail⟩ := derivation
    obtain ⟨bodyTokens, tailTokens, body, rfl, many, tail⟩ := tail
    obtain ⟨closeTokens, endTokens, _, rfl, ⟨closePos, rfl⟩, empty, rfl⟩ := tail
    subst endTokens
    exact .braced (openPos := openPos) (closePos := closePos) (sequence_of_many many)

private theorem budgetedBlock_sound :
    (do block ((← remaining) + 1) : Parser (List Interaction)).Sound Grammar.Block := by
  refine (Parser.Sound.bind remaining_sound (fun rest => block_sound (rest + 1))).weaken ?_
  intro tokens value derivation
  obtain ⟨prefixTokens, suffixTokens, _, rfl, empty, body⟩ := derivation
  subst prefixTokens
  exact body

private theorem protocol_sound : protocol.Sound Grammar.protocol :=
  protocolHeader_sound.seqRight
    (Parser.Sound.bind identifier_sound fun name =>
      Parser.Sound.bind (parentheses_sound (nonempty_sound ((word_sound "role").seqRight identifier_sound)))
        fun roles => budgetedBlock_sound.map (fun body => (⟨name, roles, body⟩ : Protocol)))

private theorem document_sound : document.Sound Grammar.document := by
  have externalTest : externalHasNext.Sound (fun ts _ => ts = []) :=
    Parser.Sound.inspect (fun (cursor : Cursor) => cursor.current.any
      (fun token : Token => token.kind == .word "type" || token.kind == .word "sig"))
  have hasTokenSound : hasToken.Sound (fun ts _ => ts = []) :=
    Parser.Sound.inspect (fun (cursor : Cursor) => cursor.current.isSome)
  exact Parser.Sound.bind moduleHeader_sound fun name =>
    Parser.Sound.bind (repeatWhile_sound (accept_sound (.word "import")) importBody_sound)
      fun imports =>
        Parser.Sound.bind (repeatLookahead_sound externalTest externalDecl_sound) fun externals =>
          (repeatLookahead_sound hasTokenSound protocol_sound).map
            (fun protocols => (⟨name, imports, externals, protocols⟩ : Document))

private theorem Cursor.unread_empty {cursor : Cursor} (done : cursor.current = none) :
    cursor.unread = [] := by
  apply List.head?_eq_none_iff.mp
  simpa [Cursor.unread, Cursor.current] using done

/-- A successful token parse derives the returned AST from the entire input
under the word-shape invariant of the lexer. -/
theorem parseTokens_sound {tokens : Array Token} {endPos : Position} {result : Document}
    (words : Token.WordsWellFormed tokens.toList) (parsed : parseTokens tokens endPos = .ok result) :
    Grammar.document tokens.toList result := by
  let first : Cursor := { tokens, endPos }
  change (document.run first >>= _) = .ok result at parsed
  cases step : document.run first with
  | error diagnostic => simp [step] at parsed
  | ok pair =>
    obtain ⟨value, after⟩ := pair
    cases current : after.current with
    | some token => simp [step, current] at parsed
    | none =>
      have same : value = result := by simpa [step, current] using parsed
      subst result
      obtain ⟨used, partition, derives⟩ := document_sound first value after
        (by simpa [first, Cursor.WordsWellFormed, Cursor.unread] using words) step
      rw [Cursor.unread_empty current, List.append_nil] at partition
      have all : tokens.toList = used := by simpa [first, Cursor.unread] using partition
      rwa [all]

end Mpst.Scribble
