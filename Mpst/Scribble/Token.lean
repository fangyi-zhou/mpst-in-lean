import Mpst.Scribble.Syntax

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
  c.isAlpha || c == '_'

def identifierRest (c : Char) : Bool :=
  identifierStart c || c.isDigit || c == '\''

def IsWord (text : String) : Prop :=
  ∃ first rest, text.toList = first :: rest ∧
    identifierStart first = true ∧ rest.all identifierRest = true

def reservedWords : List String :=
  ["module", "import", "as", "type", "sig", "global", "local", "protocol", "role",
   "from", "to", "choice", "at", "or", "rec", "continue", "do", "aux", "explicit",
   "connect", "disconnect", "wrap", "interruptible", "par"]

end Mpst.Scribble
