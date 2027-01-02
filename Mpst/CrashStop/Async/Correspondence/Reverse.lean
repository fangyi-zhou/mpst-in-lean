import Mpst.CrashStop.Async.Correspondence.OrdinaryForward

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped (Term)
variable {n : Nat} {Label SortName : Type} {c : Scoped.Channel (Fin n)}
  {g h : Runtime n Label SortName 0} {gs : Menu n Label SortName 0}
  {l : Option Label} {sorts : List SortName} {j : Nat}
  {R : Fin n → Prop} {f : Failed n} {e : Action n Label SortName}
  {s : Config n Label SortName}

private inductive Communicates : Runtime n Label SortName 0 → Prop where
  | branch {p k args a rest} : Communicates (.branch p k args a rest)
  | loop {body} : Communicates (Term.unfold body) → Communicates (.mu body)

private theorem active_head {d : Nat} {a u : Runtime n Label SortName d} {r}
    (seen : focus r a = some u) (active : Scoped.Async.Association.hasActingParticipant r u)
    (σ : Fin d → Runtime n Label SortName 0) : Communicates (a.substitute σ) := by
  cases a with
  | «end» | var => cases seen; cases active
  | branch => exact .branch
  | mu body =>
    simp only [focus, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at seen
    obtain ⟨v, fv, rfl⟩ := seen
    unfold rebind at active
    split at active
    · cases active
    · apply Communicates.loop
      rw [Term.unfold_liftSubstitution]
      exact active_head fv active _

private theorem communicates (step : Reduces R f e g h) : Communicates g := by
  cases step with
  | failure _ _ active =>
    obtain ⟨_, seen, present⟩ := active
    simpa using active_head seen present Term.var
  | action ordinary live move =>
    induction move using Move.rec
      (motive_2 := fun _ _ _ _ => True) (motive_3 := fun _ _ _ _ _ => True) with
    | send | loss | recv | detect | ready | selected | pending => exact .branch
    | crash => exact (ordinary _ rfl).elim
    | unfold _ ih => exact .loop (ih ordinary live)
    | _ => trivial

variable [DecidableEq Label] [DecidableEq SortName]

def CanAct (r : Fin n) (R : Fin n → Prop) (s : Config n Label SortName) :=
  ∃ e t, subject e = r ∧ Ordinary e ∧ Step R e s t

theorem ready_enabled (ok : Associated f (.branch (.ready c) l sorts g gs) s)
    (live : f c.sender = false) : CanAct c.sender R s := by
  obtain ⟨a, b, on, pr, below⟩ := ok.implements live
  have cand := candidate_of_project pr
  have ready : Scoped.Local.Ready b .send c.receiver := by
    cases cand.front with
    | hidden src => exact (src rfl).elim
    | receive eq => exact (c.distinct eq).elim
    | @send x xs _ obs =>
      exact ⟨x.label, x.sorts, x.next, Scoped.Local.observes_step_iff.mp
        ⟨_, obs, .choose List.mem_cons_self⟩⟩
  obtain ⟨k, args, z, out⟩ := below.reflectReady ready
  obtain ⟨_, send, _⟩ := below.send out
  have data := (cand.output send).1 rfl
  cases k with
  | none => cases data
  | some m => exact ⟨_, _, rfl, (by intro r eq; cases eq),
      Step.send (c := channel c) (m := (m, args)) on out⟩

theorem pending_enabled (ok : Associated f (.branch (.pending c j) l sorts g gs) s)
    (shape : Shape R f false (.branch (.pending c j) l sorts g gs)) : CanAct c.receiver R s := by
  obtain ⟨a, b, on, pr, below⟩ := ok.implements shape.1.1
  have cand := candidate_of_project pr
  cases ok.queues with
  | data pos head =>
    obtain ⟨_, inp, _⟩ := cand.input pos
    obtain ⟨_, read, _⟩ := below.input inp
    exact ⟨_, _, rfl, (by intro r eq; cases eq), Step.recv (c := channel c) on head read⟩
  | detect pos empty =>
    have dead := (ok.stopped _).mpr (shape.marked _ pos)
    obtain ⟨_, inp, _⟩ := cand.input pos
    obtain ⟨_, read, _⟩ := below.input inp
    exact ⟨_, _, rfl, (by intro r eq; cases eq), Step.detect (c := channel c) dead on empty read⟩

def rootActor (p : Scoped.Async.Phase (Fin n)) : Fin n :=
  match p with
  | .ready d => d.sender
  | .pending d _ => d.receiver

theorem branch_enabled {p} (ok : Associated f (.branch p l sorts g gs) s)
    (shape : Shape R f false (.branch p l sorts g gs)) : CanAct (rootActor p) R s := by
  cases p with
  | ready => exact ready_enabled ok shape.1.1
  | pending => exact pending_enabled ok shape

/-- Reverse correspondence is existential in the action, since a
    refined sender may omit the particular output of the global step. -/
theorem reverse_correspondence (shape : Shape R f false g) (valid : Valid g)
    (ok : Associated f g s) (step : Reduces R f e g h) :
    ∃ d u t, Ordinary d ∧ Reduces R f d g u ∧ Step R d s t ∧ Associated f u t := by
  have enabled : ∃ r, CanAct r R s := by
    have communication := communicates step
    clear step
    induction communication with
    | branch => exact ⟨_, branch_enabled ok shape⟩
    | loop _ ih =>
      exact ih shape.opened.relax valid.opened (ok.unfold (shape.opens_valid valid))
  obtain ⟨_, d, t, _, ord, act⟩ := enabled
  obtain ⟨u, move, next⟩ := ordinary_forward shape valid ord ok act
  exact ⟨d, u, t, ord, move, act, next⟩

end Mpst.CrashStop.Async.Protocol.Committed
