import Mpst

open Mpst Mpst.Scribble

private def roleId : String → Option (Fin 3)
  | "Buyer1" => some 0
  | "Buyer2" => some 1
  | "Seller" => some 2
  | _ => none

private def roleName : Fin 3 → String
  | 0 => "Buyer1"
  | 1 => "Buyer2"
  | 2 => "Seller"

mutual
  private def numberLocal : Local String String String → Option (Local (Fin 3) String String)
    | .end => some .end
    | .mu body => Local.mu <$> numberLocal body
    | .var index => some (.var index)
    | .branch dir peer first rest => do
      return .branch dir (← roleId peer) (← numberAlt first) (← numberAlts rest)

  private def numberAlt : Local.Alternative String String String →
      Option (Local.Alternative (Fin 3) String String)
    | (label, sorts, continuation) => do
      return (label, sorts, ← numberLocal continuation)

  private def numberAlts : List (Local.Alternative String String String) →
      Option (List (Local.Alternative (Fin 3) String String))
    | [] => some []
    | first :: rest => do
      return (← numberAlt first) :: (← numberAlts rest)
end

private def summarizeControl : Control → List String
  | .transfer action next =>
      s!"{action.sender} → {action.receiver}: {action.label}({String.intercalate ", " action.payloads})" ::
        summarizeControl next
  | .choice sender receiver _ first rest =>
      [s!"choice at {sender} toward {receiver}, labels {repr ((first :: rest).map Prod.fst)}"]
  | .stop => ["end"]
  | .recursion _ => ["recursion"]
  | .jump index => [s!"jump {index}"]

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
  IO.println (String.intercalate "\n" (summarizeControl control.erase))
  let .ok [protocol] := lower doc | throw (IO.userError "lowering failed")
  IO.println (repr protocol.type)
  for role in protocol.roles do
    let some endpoint := Scoped.Global.project role protocol.type | throw (IO.userError s!"failed projection for {role}")
    IO.println s!"PROJECT {role} {repr endpoint}"
    let some owner := roleId role | throw (IO.userError "unknown role")
    let some numbered := numberLocal (Scoped.Local.erase endpoint) | throw (IO.userError "unknown peer")
    let .ok machine := Cfsm.compileLocal owner numbered | throw (IO.userError "failed CFSM compilation")
    IO.println s!"CFSM {role} states {machine.size}, start {machine.start.val}"
    for (before, event, after) in machine.edges do
      let dir := match event.direction with
        | .send => "!"
        | .receive => "?"
      let peer := match event.direction with
        | .send => event.channel.receiver
        | .receive => event.channel.sender
      IO.println s!"{before.val} -- {dir}{roleName peer} {event.message.1}({String.intercalate ", " event.message.2}) --> {after.val}"
