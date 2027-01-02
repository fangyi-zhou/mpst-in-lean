import Mpst.Scribble.Syntax.Ast

namespace Mpst.Scribble

inductive TokenKind where
  | word (text : String)
  | symbol (text : String)
  | quoted (text : String)
  deriving BEq, DecidableEq, ReflBEq, LawfulBEq

structure Token where
  kind : TokenKind
  pos : Position

def identifierStart (c : Char) : Bool :=
  c.isAlphanum || c == '_'

def identifierRest (c : Char) : Bool :=
  identifierStart c || c == '\''

/-- νScr reads decimal names as integers. Keep mixed identifiers verbatim. -/
def identifierText (raw : String) : String :=
  match raw.toNat? with
  | some value => toString value
  | none => raw

def IsWord (text : String) : Prop :=
  ∃ first rest, text.toList = first :: rest ∧
    identifierStart first = true ∧ rest.all identifierRest = true

/-- Word tokens in the stream have the lexical shape of identifiers or keywords. -/
def Token.WordsWellFormed (tokens : List Token) : Prop :=
  ∀ text pos, (⟨.word text, pos⟩ : Token) ∈ tokens → IsWord text

def reservedWords : List String :=
  ["module", "import", "as", "type", "sig", "global", "local", "protocol", "role",
   "from", "to", "choice", "at", "or", "rec", "continue", "do", "aux", "explicit",
   "connect", "disconnect", "wrap", "interruptible", "par"]

end Mpst.Scribble
