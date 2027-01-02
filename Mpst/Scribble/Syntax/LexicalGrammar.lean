import Mpst.Scribble.Syntax.Token

namespace Mpst.Scribble

def Position.advance (pos : Position) (c : Char) : Position :=
  if c == '\n' then ⟨pos.line + 1, 1⟩ else ⟨pos.line, pos.column + 1⟩

def Position.advanceAll (pos : Position) (chars : List Char) : Position :=
  chars.foldl Position.advance pos

namespace LexicalGrammar

inductive CommentStyle where
  | slash
  | parenthesis
  deriving DecidableEq

def CommentStyle.opener : CommentStyle → Char
  | .slash => '/'
  | .parenthesis => '('

def CommentStyle.closer : CommentStyle → Char
  | .slash => '/'
  | .parenthesis => ')'

/-- The number of extra unclosed openers after the initial `/*` or `(*`.
Only ML comments nest. Inside them, `(*)` consumes three characters
without changing depth. C comments end at the first `*/`. -/
inductive CommentTail (style : CommentStyle) :
    Nat → List Char → Position → List Char → Position → Prop where
  | close :
      CommentTail style 0 ('*' :: style.closer :: remaining) pos remaining
        ((pos.advance '*').advance style.closer)
  | marker : style = .parenthesis →
      CommentTail style depth chars (((pos.advance '(').advance '*').advance ')') left next →
      CommentTail style depth ('(' :: '*' :: ')' :: chars) pos left next
  | openNested : style = .parenthesis → chars.head? ≠ some ')' →
      CommentTail style (depth + 1) chars ((pos.advance style.opener).advance '*') left next →
      CommentTail style depth (style.opener :: '*' :: chars) pos left next
  | closeNested :
      CommentTail style depth chars ((pos.advance '*').advance style.closer) left next →
      CommentTail style (depth + 1) ('*' :: style.closer :: chars) pos left next
  | char :
      ¬ (style = .parenthesis ∧ first = '(' ∧ second = '*') →
      (first ≠ '*' ∨ second ≠ style.closer) →
      CommentTail style depth (second :: chars) (pos.advance first) left next →
      CommentTail style depth (first :: second :: chars) pos left next

/-- Characters between quotes, with a closing quote and decoded escapes. -/
inductive QuotedTail : List Char → Position → List Char → List Char → Position → Prop where
  | close : QuotedTail ('"' :: remaining) pos [] remaining (pos.advance '"')
  | escape :
      (c = '"' ∨ c = '\\') →
      QuotedTail chars ((pos.advance '\\').advance c) value left next →
      QuotedTail ('\\' :: c :: chars) pos (c :: value) left next
  | char :
      c ≠ '"' → c ≠ '\\' → c ≠ '\n' → c ≠ '\r' →
      QuotedTail chars (pos.advance c) value left next →
      QuotedTail (c :: chars) pos (c :: value) left next

/-- The character after a maximal run fails the run's predicate, or input ends. -/
def AtBoundary (canContinue : Char → Bool) : List Char → Prop
  | [] => True
  | c :: _ => canContinue c = false

def isSymbol (c : Char) : Bool := "(){};,.:<>@[]".contains c

/-- One source item. Tokens keep their opening position and trivia produces no token. -/
inductive Item : List Char → Position → Option Token → List Char → Position → Prop where
  | whitespace : c.isWhitespace = true →
      Item (c :: remaining) pos none remaining (pos.advance c)
  | word :
      identifierStart first = true →
      tail.all identifierRest = true →
      AtBoundary identifierRest remaining →
      Item (first :: (tail ++ remaining)) pos (some ⟨.word (String.ofList (first :: tail)), pos⟩)
        remaining ((pos.advance first).advanceAll tail)
  | symbol :
      isSymbol c = true →
      (c ≠ '(' ∨ remaining.head? ≠ some '*') →
      Item (c :: remaining) pos (some ⟨.symbol (String.singleton c), pos⟩) remaining (pos.advance c)
  | quoted : QuotedTail chars (pos.advance '"') value remaining next →
      Item ('"' :: chars) pos (some ⟨.quoted (String.ofList value), pos⟩) remaining next
  | lineComment :
      body.all (· != '\n') = true →
      AtBoundary (· != '\n') remaining →
      Item ('/' :: '/' :: (body ++ remaining)) pos none remaining
        (((pos.advance '/').advance '/').advanceAll body)
  | mlLineComment :
      body.all (· != '\n') = true →
      AtBoundary (· != '\n') remaining →
      Item ('(' :: '*' :: ')' :: (body ++ remaining)) pos none remaining
        ((((pos.advance '(').advance '*').advance ')').advanceAll body)
  | blockComment : (style = .parenthesis → chars.head? ≠ some ')') →
      CommentTail style 0 chars ((pos.advance style.opener).advance '*') remaining next →
      Item (style.opener :: '*' :: chars) pos none remaining next

/-- A scan consumes all source characters and records the end-of-input position. -/
inductive Scan : List Char → Position → List Token → Position → Prop where
  | empty : Scan [] pos [] pos
  | next : Item chars pos token remaining nextPos → Scan remaining nextPos tokens eof →
      Scan chars pos (token.toList ++ tokens) eof

theorem Item.wordsWellFormed {chars remaining : List Char} {pos next : Position}
    {token : Option Token} (item : Item chars pos token remaining next) :
    Token.WordsWellFormed token.toList := by
  intro text atPos membership
  cases item with
  | whitespace | lineComment | mlLineComment | blockComment => simp at membership
  | symbol | quoted => simp at membership
  | @word first tail _ _ initial continues _ =>
    simp only [Option.toList_some, List.mem_singleton] at membership
    cases membership
    exact ⟨first, _, by simp, initial, continues⟩

theorem Scan.wordsWellFormed {chars : List Char} {pos eof : Position} {tokens : List Token}
    (scan : Scan chars pos tokens eof) : Token.WordsWellFormed tokens := by
  induction scan with
  | empty => intro text atPos membership; simp at membership
  | next item _ ih =>
    intro text atPos membership
    rcases List.mem_append.mp membership with fromItem | fromRest
    · exact item.wordsWellFormed text atPos fromItem
    · exact ih text atPos fromRest

end LexicalGrammar

end Mpst.Scribble
