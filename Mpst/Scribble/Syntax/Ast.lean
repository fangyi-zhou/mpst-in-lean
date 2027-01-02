namespace Mpst.Scribble

structure Position where
  line : Nat := 1
  column : Nat := 1
  deriving Repr, BEq, Inhabited

instance : ToString Position where
  toString p := s!"{p.line}:{p.column}"

structure Diagnostic where
  pos : Position
  message : String
  deriving Repr, Inhabited

instance : ToString Diagnostic where
  toString d := s!"{d.pos}: {d.message}"

structure Identifier where
  text : String
  pos : Position
  deriving Repr, Inhabited

structure Payload where
  name : Option Identifier
  sort : Identifier
  deriving Repr, Inhabited

inductive Interaction where
  | transfer (label : Identifier) (payloads : List Payload)
      (sender : Identifier) (receivers : List Identifier)
  | choice (chooser : Identifier) (branches : List (List Interaction))
  | recursion (binder : Identifier) (body : List Interaction)
  | continue (binder : Identifier)
  | call (protocol : Identifier) (roles : List Identifier)
  deriving Repr

structure Protocol where
  name : Identifier
  roles : List Identifier
  body : List Interaction
  isAux : Bool := false
  deriving Repr

structure Import where
  target : Identifier
  alias : Option Identifier
  deriving Repr

structure External where
  isSignature : Bool
  schema : Identifier
  externalName : String
  source : String
  alias : Identifier
  deriving Repr

structure Document where
  name : Option Identifier
  imports : List Import
  externals : List External
  protocols : List Protocol
  deriving Repr

end Mpst.Scribble
