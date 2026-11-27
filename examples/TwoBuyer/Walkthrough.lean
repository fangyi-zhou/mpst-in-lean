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
  private def numberLocal : {depth : Nat} → Scoped.Local String String String depth →
      Option (Scoped.Local (Fin 3) String String depth)
    | _, .end => some .end
    | _, .mu body => do return .mu (← numberLocal body)
    | _, .var index => some (.var index)
    | _, .branch (dir, peer) label sorts next rest => do
      return .branch (dir, ← roleId peer) label sorts (← numberLocal next) (← numberAlts rest)

  private def numberAlts : {depth : Nat} →
      Scoped.Branches (Direction × String) String String depth →
      Option (Scoped.Branches (Direction × Fin 3) String String depth)
    | _, .nil => some .nil
    | _, .cons label sorts next rest => do
      return .cons label sorts (← numberLocal next) (← numberAlts rest)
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
    let some numbered := numberLocal endpoint | throw (IO.userError "unknown peer")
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
