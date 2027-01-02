import Mpst.Scribble.Pipeline.Compiler

open Mpst.Scribble

namespace MpstTests

def check (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def checked (result : Except Diagnostic α) : IO α :=
  match result with
  | .ok value => pure value
  | .error diagnostic => throw (IO.userError (toString diagnostic))

def lowerOne (source : String) : IO (ScopedGlobalType 0) := do
  let document ← checked (Mpst.Scribble.parse source)
  let [protocol] ← checked (lower document)
    | throw (IO.userError "expected one protocol")
  pure protocol.type

def expectError (result : Except Diagnostic α) (fragment : String) : IO Unit :=
  match result with
  | .ok _ => throw (IO.userError s!"expected an error containing '{fragment}'")
  | .error diagnostic =>
    check (diagnostic.message.contains fragment) (toString diagnostic)

def expectLowerError (body fragment : String) : IO Unit := do
  let document ← checked (Mpst.Scribble.parse
    s!"global protocol P(role A, role B, role C) \{ {body} }")
  expectError (lower document) fragment

end MpstTests
