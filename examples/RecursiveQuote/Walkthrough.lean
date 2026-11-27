import Mpst

open Mpst Mpst.Scribble

private def request : Action := ⟨"Buyer", "Seller", by decide, "Request", ["Int"]⟩
private def offer : Action := ⟨"Seller", "Buyer", by decide, "Offer", ["Int"]⟩
private def leave : Action := ⟨"Buyer", "Seller", by decide, "Leave", []⟩

private def quote : ScopedGlobalType 0 :=
  .mu (.branch (Scoped.Global.channel request) "Request" ["Int"]
    (Scoped.Global.message offer (.var 0)) (.cons "Leave" [] .end .nil))

example : Run Scoped.Global.Step [request, offer] quote quote :=
  .cons (.unfold .selectHead) (.cons .selectHead .empty)

example : Scoped.Global.Step leave quote .end :=
  .unfold (.selectTail .here)

private def roleId : String → Option (Fin 2)
  | "Buyer" => some 0
  | "Seller" => some 1
  | _ => none

private def roleName (role : Fin 2) : String :=
  if role = 0 then "Buyer" else "Seller"

private def showMachine (owner : Fin 2) (endpoint : Scoped.Local (Fin 2) String String 0) : IO Unit := do
  let .ok machine := Cfsm.compileLocal owner endpoint
    | throw (IO.userError s!"CFSM compilation failed for {roleName owner}")
  IO.println s!"CFSM {roleName owner} states {machine.size}, start {machine.start.val}"
  for (before, event, after) in machine.edges do
    let (direction, peer) := match event.direction with
      | .send => ("!", event.channel.receiver)
      | .receive => ("?", event.channel.sender)
    let sorts := String.intercalate ", " event.message.2
    IO.println s!"{before.val} -- {direction}{roleName peer} {event.message.1}({sorts}) --> {after.val}"

def main : IO Unit := do
  let source ← IO.FS.readFile "examples/Quote.scr"
  let .ok (tokens, eof) := tokenize source
    | throw (IO.userError "lexing failed")
  IO.println s!"TOKENS {tokens.size}, EOF {eof}"

  let .ok document := Mpst.Scribble.parse source
    | throw (IO.userError "parsing failed")
  let [decl] := document.protocols | throw (IO.userError "expected one protocol")
  let [.recursion binder [.choice chooser [_, _]]] := decl.body
    | throw (IO.userError "expected a recursive two-way choice")
  IO.println s!"AST {decl.name.text}: rec {binder.text} at {binder.pos}, choice at {chooser.text}"

  let .ok (.recursion (.choice _ "Request" ["Int"] (.transfer _ (.jump index))
      (.cons "Leave" [] .stop .nil))) := normalizeProtocol decl
    | throw (IO.userError "expected a jump to the innermost binder")
  unless index.val = 0 do throw (IO.userError "unexpected recursion index")
  IO.println "RESOLVED CONTROL: the Request branch ends with jump 0 after Offer"

  let .ok [protocol] := lower document | throw (IO.userError "lowering failed")
  IO.println "MPST CORE"
  IO.println (repr protocol.type)
  let .mu body := protocol.type | throw (IO.userError "expected a recursive global type")
  let .branch _ "Request" _ (.branch _ "Offer" _ (.mu _) .nil) (.cons "Leave" [] .end .nil) :=
    body.unfold
    | throw (IO.userError "unexpected result from unfolding the global type")
  IO.println "UNFOLD ONCE: Request then Offer leads back to the recursive global type"

  for role in protocol.roles do
    let some endpoint := Scoped.Global.project role protocol.type
      | throw (IO.userError s!"projection failed for {role}")
    IO.println s!"PROJECT {role}: {repr endpoint}"
    let some owner := roleId role | throw (IO.userError "unknown role")
    let some indexed := Scoped.Local.mapRole roleId endpoint | throw (IO.userError "unknown peer")
    showMachine owner indexed
