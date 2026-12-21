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

def main : IO Unit := do
  let source ← IO.FS.readFile "examples/RecursiveQuote/Quote.scr"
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

  let projected ← IO.ofExcept (protocol.project .plain)
  let compiled ← IO.ofExcept projected.compile
  for (role, endpoint) in projected.endpoints do
    IO.println s!"PROJECT {role}: {repr endpoint}"
    let some checked := compiled.machine? role
      | throw (IO.userError s!"missing compiled endpoint for {role}")
    IO.println s!"CFSM {role} states {checked.machine.size}, start {checked.machine.start.val}"
    for edge in checked.transitions do
      let direction := match edge.direction with
        | .send => "!"
        | .receive => "?"
      let payloads := String.intercalate ", " edge.payloads
      IO.println s!"{edge.source} -- {direction}{edge.peer} {edge.label}({payloads}) --> {edge.target}"
