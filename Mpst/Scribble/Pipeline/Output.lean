import Lean.Data.Json
import Mpst.Scribble.Pipeline.Compiler

namespace Mpst.Scribble

open Lean (Json toJson)

private def directionJson : Direction → Json
  | .send => .str "send"
  | .receive => .str "receive"

private def alternativeJson (label : String) (payloads : List String) (next : Json) : Json :=
  Json.mkObj [("label", toJson label), ("payloads", toJson payloads), ("next", next)]

mutual
  private def localJson : {depth : Nat} → Scoped.Local String String String depth → Json
    | _, .end => Json.mkObj [("kind", .str "end")]
    | _, .mu body => Json.mkObj [("kind", .str "rec"), ("body", localJson body)]
    | _, .var index => Json.mkObj [("kind", .str "var"), ("index", toJson index.val)]
    | _, .branch (direction, peer) label payloads next rest =>
        let alternatives := alternativeJson label payloads (localJson next) :: branchesJson rest
        Json.mkObj [("kind", .str "choice"), ("direction", directionJson direction),
          ("peer", toJson peer), ("alternatives", toJson alternatives)]

  private def branchesJson : {depth : Nat} → Scoped.Branches (Direction × String) String String depth →
      List Json
    | _, .nil => []
    | _, .cons label payloads next rest =>
        alternativeJson label payloads (localJson next) :: branchesJson rest
end

instance : Lean.ToJson ProjectedProtocol where
  toJson protocol :=
    let endpoints := protocol.endpoints.map fun (role, localType) =>
      Json.mkObj [("role", toJson role), ("type", localJson localType)]
    Json.mkObj [("protocol", toJson protocol.name), ("endpoints", toJson endpoints)]

private def transitionJson (transition : NamedTransition) : Json :=
  Json.mkObj [("source", toJson transition.source), ("target", toJson transition.target),
    ("direction", directionJson transition.direction), ("peer", toJson transition.peer),
    ("label", toJson transition.label), ("payloads", toJson transition.payloads)]

instance : Lean.ToJson CompiledProtocol where
  toJson protocol :=
    let machines := protocol.machines.map fun endpoint =>
      Json.mkObj [("role", toJson endpoint.role), ("stateCount", toJson endpoint.machine.size),
        ("initialState", toJson endpoint.machine.start.val),
        ("transitions", toJson (endpoint.transitions.map transitionJson))]
    Json.mkObj [("protocol", toJson protocol.name), ("machines", toJson machines)]

end Mpst.Scribble
