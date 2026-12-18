import Mpst

open Mpst Mpst.Scribble

private def summarizeControl : ScopedControl String depth → List String
  | .transfer action next =>
      s!"{action.sender} → {action.receiver}: {action.label}({String.intercalate ", " action.payloads})" ::
        summarizeControl next
  | .choice channel label _ _ rest =>
      [s!"choice at {channel.sender} toward {channel.receiver}, labels {repr (label :: rest.encode.labels)}"]
  | .stop => ["end"]
  | .recursion _ => ["recursion"]
  | .jump index => [s!"jump {index.val}"]

def main : IO Unit := do
  let source ← IO.FS.readFile "examples/TwoBuyer/TwoBuyer.scr"
  let .ok (tokens, eof) := tokenize source | throw (IO.userError "lexing failed")
  IO.println s!"TOKENS {tokens.size}, EOF {eof}"
  let .ok doc := Mpst.Scribble.parse source | throw (IO.userError "parsing failed")
  let [decl] := doc.protocols | throw (IO.userError "expected one declaration")
  IO.println s!"AST NAME {decl.name.text}, BODY {decl.body.length}"
  if let .transfer label payload sender receivers :: _ := decl.body then
    IO.println (repr (label, payload, sender, receivers))
  let .ok control := normalizeProtocol decl | throw (IO.userError "normalization failed")
  IO.println (String.intercalate "\n" (summarizeControl control))
  let .ok [protocol] := lower doc | throw (IO.userError "lowering failed")
  IO.println (repr protocol.type)
  let projected ← IO.ofExcept (protocol.project .plain)
  let compiled ← IO.ofExcept projected.compile
  for (role, endpoint) in projected.endpoints do
    IO.println s!"PROJECT {role} {repr endpoint}"
    let some checked := compiled.machine? role
      | throw (IO.userError s!"missing compiled endpoint for {role}")
    IO.println s!"CFSM {role} states {checked.machine.size}, start {checked.machine.start.val}"
    for edge in checked.transitions do
      let direction := match edge.direction with
        | .send => "!"
        | .receive => "?"
      let payloads := String.intercalate ", " edge.payloads
      IO.println s!"{edge.source} -- {direction}{edge.peer} {edge.label}({payloads}) --> {edge.target}"
