import Mpst.CrashStop.Async.Core.Semantics

namespace Mpst.CrashStop.Async.Replay

variable {n : Nat} {L S : Type} [DecidableEq L] [DecidableEq S]
local notation "T" => Local n L S
local notation "M" => Scoped.Branches (Direction × Fin n) (Option L) S 0

private def pick (l : Option L) (args : List S) :
    (xs : M) → Option {t : T // Scoped.Branches.Selects l args t xs}
  | .nil => none
  | .cons k sorts t rest =>
    if eq : (l,args) = (k,sorts) then
      some ⟨t,by obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; exact .here⟩
    else (pick l args rest).map fun a => ⟨a.val,.there a.property⟩

private def localStep (dir : Direction) (r : Fin n) (l : Option L) (args : List S) :
    Nat → (t : T) → Option {u : T // Scoped.Local.Step dir r l args t u}
  | _, .end => none
  | _, .var i => Fin.elim0 i
  | 0, .mu _ => none
  | fuel+1, .mu body =>
    (localStep dir r l args fuel body.unfold).map fun a => ⟨a.val,.unfold a.property⟩
  | _, .branch guard k sorts t rest =>
    if eq : guard = (dir,r) then
      (pick l args (.cons k sorts t rest)).map fun a =>
        ⟨a.val,by subst guard; exact Scoped.Local.HeadStep.step (.select a.property)⟩
    else none

private def active : Nat → (t : T) → Option (PLift (¬ Scoped.Local.Exposes t .end))
  | _, .end => none
  | _, .var i => Fin.elim0 i
  | _, .branch .. => some ⟨by intro e; cases e⟩
  | 0, .mu _ => none
  | fuel+1, .mu body => (active fuel body.unfold).map fun a =>
      ⟨by intro e; cases e with | unfold h => exact a.down h⟩

/-- A failed replay may indicate insufficient fuel. Fuel bounds leading
    unfolds per action. A successful replay carries its derivation. -/
def step (reliable : Fin n → Bool) (fuel : Nat) (s : Config n L S) :
    (e : Action n L S) → Option {t // Step (fun r => reliable r) e s t}
  | .send c m =>
    match on : s.endpoint c.sender with
    | none => none
    | some a => (localStep .send c.receiver (some m.1) m.2 fuel a).map fun b =>
      ⟨_,.send on b.property⟩
  | .recv c m =>
    match on : s.endpoint c.receiver, head : s.queue c with
    | some a, some (k :: _rest) =>
      if eq : k = m then
        (localStep .receive c.sender (some m.1) m.2 fuel a).map fun b =>
          ⟨_,.recv on (eq ▸ head) b.property⟩
      else none
    | _, _ => none
  | .detect c =>
    match off : s.endpoint c.sender, on : s.endpoint c.receiver, empty : s.queue c with
    | none, some a, some [] =>
      (localStep .receive c.sender none [] fuel a).map fun b =>
        ⟨_,.detect off on empty b.property⟩
    | _, _, _ => none
  | .crash r =>
    if bad : reliable r = true then none else
      match on : s.endpoint r with
      | none => none
      | some a => (active fuel a).map fun h => ⟨_,.crash bad on h.down⟩

def run (reliable : Fin n → Bool) (fuel : Nat) (s : Config n L S) :
    (trace : List (Action n L S)) → Option {t // Run (Step (fun r => reliable r)) trace s t}
  | [] => some ⟨s,.empty⟩
  | e :: es => do
    let next ← step reliable fuel s e
    let final ← run reliable fuel next.val es
    return ⟨final.val,.cons next.property final.property⟩

end Mpst.CrashStop.Async.Replay
