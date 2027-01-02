import Mpst.Scribble.Syntax.LexicalGrammar

namespace Mpst.Scribble

open LexicalGrammar

private def skipComment (style : CommentStyle) (start : Position) :
    List Char → Position → Nat → Except Diagnostic (List Char × Position)
  | [], _, _ => .error ⟨start, "unterminated block comment"⟩
  | c :: d :: rest, pos, depth =>
      let next := (pos.advance c).advance d
      if style = .parenthesis ∧ c = '(' ∧ d = '*' then
        match rest with
        | ')' :: tail => skipComment style start tail (next.advance ')') depth
        | body => skipComment style start body next (depth + 1)
      else if c == '*' && d == style.closer then
        match depth with
        | 0 => .ok (rest, next)
        | n + 1 => skipComment style start rest next n
      else
        skipComment style start (d :: rest) (pos.advance c) depth
  | [_], _, _ => .error ⟨start, "unterminated block comment"⟩

private def readQuoted (start : Position) :
    List Char → Position → List Char → Except Diagnostic (String × List Char × Position)
  | [], _, _ => .error ⟨start, "unterminated quoted string"⟩
  | c :: rest, pos, acc =>
    if c == '"' then
      .ok (String.ofList acc.reverse, rest, pos.advance c)
    else if c == '\\' then
      match rest with
      | [] => .error ⟨start, "unterminated quoted string"⟩
      | escaped :: tail =>
        if escaped == '"' || escaped == '\\' then
          readQuoted start tail ((pos.advance c).advance escaped) (escaped :: acc)
        else .error ⟨pos, "expected an escaped quote or backslash"⟩
    else if c == '\n' || c == '\r' then
      .error ⟨start, "unterminated quoted string"⟩
    else
      readQuoted start rest (pos.advance c) (c :: acc)

private abbrev LexedItem := Option Token × List Char × Position

private def blockComment (style : CommentStyle) (body : List Char) (pos : Position) :
    Except Diagnostic LexedItem :=
  match skipComment style pos body ((pos.advance style.opener).advance '*') 0 with
  | .error err => .error err
  | .ok (remaining, next) => .ok (none, remaining, next)

private def scanItem (c : Char) (rest : List Char) (pos : Position) : Except Diagnostic LexedItem :=
  if c == '/' then
    match rest with
    | [] => .error ⟨pos, "unexpected character '/'"⟩
    | next :: body =>
      if next == '/' then
        let (comment, remaining) := body.span (· != '\n')
        .ok (none, remaining, ((pos.advance '/').advance '/').advanceAll comment)
      else if next == '*' then
        blockComment .slash body pos
      else .error ⟨pos, "unexpected character '/'"⟩
  else if c == '(' && rest.head? == some '*' then
    match rest.drop 1 with
    | ')' :: body =>
      let (comment, remaining) := body.span (· != '\n')
      .ok (none, remaining, (((pos.advance '(').advance '*').advance ')').advanceAll comment)
    | body => blockComment .parenthesis body pos
  else if c == '"' then
    match readQuoted pos rest (pos.advance '"') [] with
    | .error err => .error err
    | .ok (value, remaining, next) => .ok (some ⟨.quoted value, pos⟩, remaining, next)
  else if c.isWhitespace then
    .ok (none, rest, pos.advance c)
  else if identifierStart c then
    let (word, remaining) := rest.span identifierRest
    let token : Token := ⟨.word (String.ofList (c :: word)), pos⟩
    .ok (some token, remaining, (pos.advance c).advanceAll word)
  else if isSymbol c then
    .ok (some ⟨.symbol (String.singleton c), pos⟩, rest, pos.advance c)
  else
    .error ⟨pos, s!"unexpected character '{c}'"⟩

/-- A document selects exactly one dialect. No pragma means classical MPST. -/
inductive Dialect where
  | classical
  | crashStop
  | connection
  deriving Repr, DecidableEq, BEq

private def selectDialect (chars : List Char) (pos : Position) (started : Bool)
    (selected : Option Dialect) : Except Diagnostic (Option Dialect) :=
  match chars with
  | '(' :: '*' :: '#' :: body => do
    if started then throw ⟨pos, "dialect pragma must precede the document"⟩
    if selected.isSome then throw ⟨pos, "only one dialect pragma is allowed"⟩
    let (name, tail) := body.span (· != '#')
    match tail with
    | '#' :: '*' :: ')' :: _ =>
      match (String.ofList name).trimAscii.toString with
      | "Classical" => return some .classical
      | "Connection" => return some .connection
      | "CrashStop" => return some .crashStop
      | _ => throw ⟨pos, "expected one dialect name (Classical, CrashStop or Connection)"⟩
    | _ => throw ⟨pos, "expected '#*)' to close dialect pragma"⟩
  | _ => .ok selected

-- Only check item boundaries. Quoted strings and nested comments stay opaque.
private def scan : Nat → List Char → Position → Array Token → Option Dialect →
    Except Diagnostic (Dialect × Array Token × Position)
  | _, [], pos, tokens, selected => .ok (selected.getD .classical, tokens, pos)
  | 0, _ :: _, pos, _, _ => .error ⟨pos, "lexer ran out of input budget"⟩
  | fuel + 1, c :: rest, pos, tokens, selected =>
    match selectDialect (c :: rest) pos (!tokens.isEmpty) selected with
    | .error err => .error err
    | .ok dialect =>
      match scanItem c rest pos with
      | .error err => .error err
      | .ok (token, remaining, next) =>
        let tokens := match token with
          | some item => tokens.push item
          | none => tokens
        scan fuel remaining next tokens dialect

def tokenizeDialect (source : String) : Except Diagnostic (Dialect × Array Token × Position) :=
  let chars := source.toList
  scan chars.length chars {} #[] none

/-- Classical clients must never silently erase a dialect declaration. -/
def tokenize (source : String) : Except Diagnostic (Array Token × Position) :=
  match tokenizeDialect source with
  | .error err => .error err
  | .ok (.classical, tokens) => .ok tokens
  | .ok (.connection, _) => .error ⟨{}, "Connection requires the explicit connection theory"⟩
  | .ok (.crashStop, _) => .error ⟨{}, "CrashStop has no global Scribble frontend yet"⟩

private theorem skipComment_sound (style : CommentStyle) (start : Position) :
    ∀ (chars : List Char) (pos : Position) (depth : Nat) (remaining : List Char) (next : Position),
      skipComment style start chars pos depth = .ok (remaining, next) →
      CommentTail style depth chars pos remaining next
  | [], _, _, _, _, run => by simp [skipComment] at run
  | [_], _, _, _, _, run => by simp [skipComment] at run
  | c :: d :: rest, pos, depth, remaining, next, run => by
    rw [skipComment.eq_def] at run
    by_cases opens : style = .parenthesis ∧ c = '(' ∧ d = '*'
    · obtain ⟨rfl, rfl, rfl⟩ := opens
      simp only [and_self, ↓reduceIte] at run
      split at run
      · exact .marker rfl (skipComment_sound _ start _ _ depth remaining next run)
      · apply CommentTail.openNested rfl
        · cases rest <;> simp_all
        · exact skipComment_sound _ start rest _ (depth + 1) remaining next run
    by_cases closes : c = '*' ∧ d = style.closer
    · obtain ⟨rfl, rfl⟩ := closes
      simp at run
      cases depth with
      | zero =>
        obtain ⟨rfl, rfl⟩ : rest = remaining ∧ (pos.advance '*').advance style.closer = next := by simpa using run
        exact .close
      | succ depth => exact .closeNested (skipComment_sound style start rest _ depth remaining next run)
    have notPair (x y : Char) (different : ¬ (c = x ∧ d = y)) : c ≠ x ∨ d ≠ y := by
      by_cases first : c = x
      · exact .inr fun second => different ⟨first, second⟩
      · exact .inl first
    simp [opens, closes] at run
    exact .char opens (notPair _ _ closes)
      (skipComment_sound style start (d :: rest) _ depth remaining next run)
termination_by chars => chars.length
decreasing_by all_goals simp_all <;> omega

private theorem readQuoted_sound (start : Position) :
    ∀ (chars : List Char) (pos : Position) (acc : List Char)
      (value : String) (remaining : List Char) (next : Position),
      readQuoted start chars pos acc = .ok (value, remaining, next) →
      ∃ decoded, value = String.ofList (acc.reverse ++ decoded) ∧
        QuotedTail chars pos decoded remaining next
  | [], _, _, _, _, _, run => by simp [readQuoted] at run
  | c :: rest, pos, acc, value, remaining, next, run => by
    rw [readQuoted.eq_def] at run
    by_cases quote : c = '"'
    · subst c
      simp at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      exact ⟨[], by simp, .close⟩
    by_cases escape : c = '\\'
    · subst c
      cases rest with
      | nil => simp at run
      | cons escaped tail =>
        by_cases valid : escaped = '"' ∨ escaped = '\\'
        · have recursive := readQuoted_sound start tail _ (escaped :: acc) value remaining next
            (by simpa [valid] using run)
          obtain ⟨decoded, eq, derivation⟩ := recursive
          exact ⟨escaped :: decoded, by simpa [List.reverse_cons, List.append_assoc] using eq,
            .escape valid derivation⟩
        · simp [valid] at run
    by_cases newline : c = '\n' ∨ c = '\r'
    · simp [quote, escape, newline] at run
    · have recursive := readQuoted_sound start rest _ (c :: acc) value remaining next
        (by simpa [quote, escape, newline] using run)
      obtain ⟨decoded, eq, derivation⟩ := recursive
      exact ⟨c :: decoded, by simpa [List.reverse_cons, List.append_assoc] using eq,
        .char quote escape (fun h => newline (.inl h)) (fun h => newline (.inr h)) derivation⟩
termination_by structural chars => chars

private theorem spanLoop_eq (p : Char → Bool) (chars acc : List Char) :
    List.span.loop p chars acc = (acc.reverse ++ chars.takeWhile p, chars.dropWhile p) := by
  induction chars generalizing acc with
  | nil => simp [List.span.loop]
  | cons c rest ih =>
    cases h : p c <;> simp [List.span.loop, h, ih, List.reverse_cons, List.append_assoc]

private theorem span_spec (p : Char → Bool) (chars : List Char) :
    let (taken, remaining) := chars.span p
    chars = taken ++ remaining ∧ taken.all p = true ∧ AtBoundary p remaining := by
  rw [List.span, spanLoop_eq]
  have boundary := List.head?_dropWhile_not p chars
  refine ⟨List.takeWhile_append_dropWhile.symm, List.all_takeWhile, ?_⟩
  cases h : chars.dropWhile p with
  | nil => trivial
  | cons head tail => simpa [h, AtBoundary] using boundary

private theorem blockComment_sound (style : CommentStyle) (body : List Char) (pos : Position)
    {token : Option Token} {remaining : List Char} {next : Position}
    (valid : style = .parenthesis → body.head? ≠ some ')')
    (run : blockComment style body pos = .ok (token, remaining, next)) :
    Item (style.opener :: '*' :: body) pos token remaining next := by
  unfold blockComment at run
  cases parsed : skipComment style pos body ((pos.advance style.opener).advance '*') 0 with
  | error err => simp [parsed] at run
  | ok pair =>
    obtain ⟨rest, newPos⟩ := pair
    simp [parsed] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact .blockComment valid (skipComment_sound style pos body _ 0 rest newPos parsed)

private theorem scanItem_sound (c : Char) (rest : List Char) (pos : Position)
    {token : Option Token} {remaining : List Char} {next : Position}
    (run : scanItem c rest pos = .ok (token, remaining, next)) :
    Item (c :: rest) pos token remaining next := by
  by_cases slash : c = '/'
  · subst c
    cases rest with
    | nil => simp [scanItem] at run
    | cons marker body =>
      by_cases line : marker = '/'
      · subst marker
        have spec := span_spec (· != '\n') body
        cases span : body.span (· != '\n') with
        | mk comment left =>
          rw [span] at spec
          simp [scanItem, span] at run
          obtain ⟨rfl, rfl, rfl⟩ := run
          obtain ⟨rfl, line, boundary⟩ := spec
          exact .lineComment line boundary
      by_cases block : marker = '*'
      · subst marker
        exact blockComment_sound .slash body pos (by simp) (by simpa [scanItem] using run)
      · simp [scanItem, line, block] at run
  by_cases paren : c = '(' ∧ rest.head? = some '*'
  · obtain ⟨rfl, head⟩ := paren
    cases rest with
    | nil => simp at head
    | cons marker body =>
      obtain rfl : marker = '*' := by simpa using head
      simp only [scanItem, List.head?_cons, List.drop_succ_cons, List.drop_zero,
        beq_self_eq_true, Bool.and_self, ↓reduceIte, Char.reduceBEq, Bool.false_eq_true] at run
      split at run
      · rename_i tail
        have spec := span_spec (· != '\n') tail
        cases span : tail.span (· != '\n') with
        | mk comment left =>
          rw [span] at spec
          simp [span] at run
          obtain ⟨rfl, rfl, rfl⟩ := run
          obtain ⟨rfl, line, boundary⟩ := spec
          exact .mlLineComment line boundary
      · exact blockComment_sound .parenthesis body pos (by cases body <;> simp_all) run
  by_cases quote : c = '"'
  · subst c
    cases read : readQuoted pos rest (pos.advance '"') [] with
    | error err => simp [scanItem, read] at run
    | ok parts =>
      obtain ⟨value, left, newPos⟩ := parts
      simp [scanItem, read] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      obtain ⟨decoded, same, derives⟩ := readQuoted_sound pos rest _ [] value left newPos read
      simp at same
      subst value
      exact .quoted derives
  by_cases ws : c.isWhitespace = true
  · simp [scanItem, slash, paren, quote, ws] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    exact .whitespace ws
  by_cases ident : identifierStart c = true
  · have spec := span_spec identifierRest rest
    cases span : rest.span identifierRest with
    | mk tail left =>
      rw [span] at spec
      simp [scanItem, slash, paren, quote, ws, ident, span] at run
      obtain ⟨rfl, rfl, rfl⟩ := run
      obtain ⟨rfl, continues, boundary⟩ := spec
      simpa using Item.word (pos := pos) ident continues boundary
  by_cases sym : isSymbol c = true
  · simp [scanItem, slash, paren, quote, ws, ident, sym] at run
    obtain ⟨rfl, rfl, rfl⟩ := run
    refine .symbol sym ?_
    by_cases first : c = '('
    · exact .inr fun second => paren ⟨first, second⟩
    · exact .inl first
  · simp [scanItem, slash, paren, quote, ws, ident, sym] at run

private theorem scan_sound (fuel : Nat) (chars : List Char) (pos : Position)
    (seen output : Array Token) (eof : Position)
    (selected : Option Dialect) (d : Dialect)
    (run : scan fuel chars pos seen selected = .ok (d, output, eof)) :
    ∃ fresh, output.toList = seen.toList ++ fresh ∧ Scan chars pos fresh eof := by
  induction fuel generalizing chars pos seen selected with
  | zero =>
    cases chars with
    | nil =>
      simp [scan] at run
      obtain ⟨_, rfl, rfl⟩ := run
      exact ⟨[], by simp, .empty⟩
    | cons c rest => simp [scan] at run
  | succ fuel ih =>
    cases chars with
    | nil =>
      simp [scan] at run
      obtain ⟨_, rfl, rfl⟩ := run
      exact ⟨[], by simp, .empty⟩
    | cons c rest =>
      cases sel : selectDialect (c :: rest) pos (!seen.isEmpty) selected with
      | error err => simp [scan, sel] at run
      | ok dialect =>
        cases step : scanItem c rest pos with
        | error err => simp [scan, sel, step] at run
        | ok parts =>
          obtain ⟨token, left, next⟩ := parts
          have item := scanItem_sound c rest pos step
          cases token with
          | none =>
            obtain ⟨fresh, eq, derives⟩ := ih left next seen dialect (by simpa [scan, sel, step] using run)
            exact ⟨fresh, eq, .next item derives⟩
          | some token =>
            obtain ⟨fresh, eq, derives⟩ := ih left next (seen.push token) dialect
              (by simpa [scan, sel, step] using run)
            exact ⟨token :: fresh, by simpa [List.append_assoc] using eq, .next item derives⟩

theorem tokenizeDialect_sound {d : Dialect} {source : String} {tokens : Array Token} {eof : Position}
    (run : tokenizeDialect source = .ok (d, tokens, eof)) : Scan source.toList {} tokens.toList eof := by
  obtain ⟨fresh, eq, derives⟩ := scan_sound source.toList.length source.toList {} #[] tokens eof none d run
  simp at eq
  rwa [eq]

theorem tokenize_sound {source : String} {tokens : Array Token} {eof : Position}
    (run : tokenize source = .ok (tokens, eof)) : Scan source.toList {} tokens.toList eof := by
  unfold tokenize at run
  split at run <;> try contradiction
  cases run
  exact tokenizeDialect_sound (by assumption)

end Mpst.Scribble
