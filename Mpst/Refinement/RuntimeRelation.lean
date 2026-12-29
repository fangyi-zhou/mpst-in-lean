import Mpst.Refinement.RuntimePreservation

namespace Mpst.Refinement.Recursive
open Scoped

variable {n k m : Nat} {L : Type} {r p : Fin n} {d : Direction} {l : L}
  {x y z : Endpoint n L} {s t : State n L} {e f : Event n L} {b : Payload Nat}

/-- The endpoint may still offer inputs from a skipped alternative.
    For each required offer its payload and successor agree exactly. -/
def Includes (x y : Endpoint n L) :=
  ∀ {d p l b z}, Move d p l b y z → Move d p l b x z ∧
    ∀ {a u}, Move d p l a x u → Move d p l a y u

theorem Includes.refl (x : Endpoint n L) : Includes x x :=
  fun h => ⟨h, id⟩

theorem Includes.trans (h : Includes x y) (g : Includes y z) : Includes x z := by
  intro d p l b u step
  obtain ⟨lift, back⟩ := g step
  refine ⟨(h lift).1, ?_⟩
  intro a v move
  exact back ((h lift).2 move)

theorem Includes.stop {k : Nat} {ctx : Ctx Nat} : Includes x (.atType ctx (.stop : Local n L k 0)) := by
  intro _ _ _ _ _ v; cases v

theorem Includes.loop {ctx : Ctx Nat} {u ty a} {body : Local n L (k+1) 1} :
    Includes (.atType ctx (.loop u ty a body))
      (advance ctx (if u then .omega else .zero) ty (unfold u ty body)) := by
  intro d p l b y move
  refine ⟨.loop move, ?_⟩
  intro _ _ other
  cases other with | loop step => exact step

theorem Includes.branch {ctx : Ctx Nat} {ls : Fin (m+1) → L} {ty}
    {next : Fin (m+1) → Local n L (k+1) 0}
    (apart : ∀ i j, i ≠ j → Compatible (next i) (next j)) (i : Fin (m+1)) :
    Includes (.atType ctx (.choice .sum ls ty next)) (advance ctx .zero (ty i) (next i)) := by
  intro d p l b y move
  refine ⟨.skip i move, ?_⟩
  intro a z other
  cases other with
  | skip j step =>
    by_cases eq : i = j
    · subst j; exact step
    · exact (((apart i j eq).silent move.control step.control).2.2.2 rfl).elim

structure Offer (x : Endpoint n L) (d : Direction) (p : Fin n) (e : Event n L)
    (y : Endpoint n L) : Prop where
  step : Move d p e.label e.data x y
  unique : ∀ {a z}, Move d p e.label a x z → a = e.data ∧ z = y

theorem Offer.lift (h : Offer y d p e z) (cover : Includes x y) : Offer x d p e z := by
  obtain ⟨step, back⟩ := cover h.step
  refine ⟨step, ?_⟩
  intro _ _ other
  exact h.unique (back other)

theorem Offer.act {ctx : Ctx Nat} {ls : Fin (m+1) → L} {ty c}
    {next : Fin (m+1) → Local n L (k+1) 0}
    (dist : ∀ i j, ls i = ls j → i = j) (i : Fin (m+1)) :
    Offer (.atType ctx (.choice (.act d p) ls ty next)) d p ⟨c, ls i, stamp (ty i)⟩
      (advance ctx .omega (ty i) (next i)) := by
  refine ⟨.act i, ?_⟩
  intro a z step
  generalize eq : (⟨c, ls i, stamp (ty i)⟩ : Event n L).label = l at step
  cases step with
  | act j => obtain rfl := dist i j eq; exact ⟨rfl, rfl⟩

inductive Side (e : Event n L) : Fin n → Direction → Fin n → Prop where
  | send : Side e e.channel.sender .send e.channel.receiver
  | recv : Side e e.channel.receiver .receive e.channel.sender

/-- A pending prefix remains at its participants. Other roles may have
    moved on without consuming it locally. -/
inductive Related (r : Fin n) : State n L → Endpoint n L → Prop where
  | cursor {k : Nat} {Γ : World n (Fin k)} {g : Global n L k 0} {ctx u x} :
      Projects r Fin.elim0 Fin.elim0 g u → Includes x (.atType ctx u) →
      x.context <+: ctx → ctx = project r (State.cursor Γ g).world →
      Related r (.cursor Γ g) x
  | wait {e : Event n L} {d : Direction} {p : Fin n} {s : State n L} {x y : Endpoint n L} : Side e r d p → Offer x d p e y → Related r s y →
      Related r (.hold e s) x
  | skip {e : Event n L} {s : State n L} {x : Endpoint n L} : Silent.Outside r e.channel → Related r s x →
      Related r (.hold e s) x

inductive Result (r : Fin n) (e : Event n L) (s : State n L) (x : Endpoint n L) : Prop where
  | acted {d : Direction} {p : Fin n} {y : Endpoint n L} : Side e r d p → Offer x d p e y → Related r s y → Result r e s x
  | idle : Silent.Outside r e.channel → Related r s x → Result r e s x

private theorem project_bind {Γ : World n (Fin k)} {g : Global n L k 0} {ctx}
    (eq : ctx = project r (State.cursor Γ g).world) (p ty) (body : Global n L (k+1) 0)
    {mode} (hm : mode = if p r then Mode.omega else Mode.zero) :
    ctx ++ [(stamp ty).entry mode] =
      project r (State.cursor (bindData Γ p ty) body).world := by
  rw [world_bind Γ g, eq, hm]
  simp [project, Payload.entry, Entry.map, Knowledge.atRole, stamp]

private theorem Related.ended {Γ : World n (Fin k)} {g : Global n L k 0} {ctx}
    (pre : x.context <+: ctx) (eq : ctx = project r (State.cursor Γ g).world)
    (p ty) {body : Global n L (k+1) 0}
    (dead : candidate r Fin.elim0 Fin.elim0 body = .stop) :
    Related r (.cursor (bindData Γ p ty) body) x :=
  .cursor ⟨dead, .stop⟩ Includes.stop (pre.trans (List.prefix_append _ _))
    (project_bind eq p ty body rfl)

theorem Related.pick {Γ : World n (Fin k)} {c : Channel (Fin n)}
    {ls : Fin (m+1) → L} {ty} {next : Fin (m+1) → Global n L (k+1) 0}
    (h : Related r (.cursor Γ (.choice c ls ty next)) x) (i : Fin (m+1)) :
    Result r ⟨c, ls i, stamp (ty i)⟩ (after Γ c (ty i) (next i)) x := by
  cases h with
  | @cursor _ _ _ ctx u _ pr cover pre eq =>
    obtain ⟨rfl, good⟩ := pr
    simp only [candidate] at good cover
    split at cover
    · rename_i live
      rw [ite_eq_left live] at good
      cases good with
      | choice dist sil all =>
        by_cases send : r = c.sender
        · subst r
          rw [show Loop.guard c.sender c = .act .send c.receiver by simp [Loop.guard]] at cover
          exact .acted .send ((Offer.act dist i).lift cover)
            (.cursor ⟨rfl, all i⟩ (Includes.refl _) (List.prefix_refl _)
              (project_bind eq (fun r => Loop.active r c) _ _ (by simp [Loop.active])))
        by_cases recv : r = c.receiver
        · subst r
          rw [show Loop.guard c.receiver c = .act .receive c.sender by
            simp [Loop.guard, Ne.symm c.distinct]] at cover
          exact .acted .recv ((Offer.act dist i).lift cover)
            (.cursor ⟨rfl, all i⟩ (Includes.refl _) (List.prefix_refl _)
              (project_bind eq (fun r => Loop.active r c) _ _ (by simp [Loop.active])))
        have idle : Loop.guard r c = .sum := by simp [Loop.guard, send, recv]
        rw [idle] at cover
        exact .idle ⟨send, recv⟩ (.cursor ⟨rfl, all i⟩
          (Includes.trans cover (Includes.branch (sil idle) i))
          (pre.trans (List.prefix_append _ _))
          (project_bind eq (fun r => Loop.active r c) _ _ (by simp [Loop.active, send, recv])))
    · rename_i dead
      simp [occurs, Loop.active] at dead
      exact .idle dead.1 (.ended pre eq _ _ (candidate_absent _ (dead.2 i)))

theorem Related.openLoop {Γ : World n (Fin k)} {p ty a} {body : Global n L (k+1) 1}
    (h : Related r (.cursor Γ (.loop p ty a body)) x) :
    Related r (.cursor (bindData Γ p ty) (unfold p ty body)) x := by
  cases h with
  | cursor pr cover pre eq =>
    obtain ⟨rfl, good⟩ := pr
    simp only [candidate] at good cover
    split at cover
    · rename_i live
      rw [ite_eq_left live] at good
      cases good with
      | loop ok =>
        exact .cursor ⟨candidate_unfold p ty body live, ok.unfolded _ _⟩
          (Includes.trans cover Includes.loop) (pre.trans (List.prefix_append _ _))
          (project_bind eq p ty _ rfl)
    · rename_i dead
      exact .ended pre eq p ty (absent_unfold p ty body (by simpa using dead))

theorem Result.defer (h : Result r f s x) : Related r (.hold f s) x := by
  cases h with
  | acted side offer next => exact .wait side offer next
  | idle out next => exact .skip out next

theorem Result.outside (h : Result r e t x) (out : Silent.Outside r e.channel) :
    Related r t x := by
  cases h with
  | idle _ next => exact next
  | acted side _ _ =>
    cases side with
    | send => exact (out.1 rfl).elim
    | recv => exact (out.2 rfl).elim

theorem Result.wrap (h : Result r e t x) (away : Silent.Outside r f.channel) :
    Result r e (.hold f t) x := by
  cases h with
  | acted side offer next => exact .acted side offer (.skip away next)
  | idle out next => exact .idle out (.skip away next)

private theorem crossEffect (away : Independent e f.channel) (h : Related r (.hold f s) x)
    (move : ∀ {y}, Related r s y → Result r e t y) : Result r e (.hold f t) x := by
  cases h with
  | skip out next => exact (move next).wrap out
  | wait side offer next =>
    have external : Silent.Outside r e.channel := by
      cases side with
      | send => exact ⟨Ne.symm away.1.1, Ne.symm away.2.1⟩
      | recv => exact ⟨Ne.symm away.1.2, Ne.symm away.2.2⟩
    exact .idle external (.wait side offer ((move next).outside external))

theorem Step.effect (st : Step e s t) (h : Related r s x) : Result r e t x := by
  induction st generalizing x with
  | select i => exact h.pick i
  | pass away _ ih => exact crossEffect away (h.pick 0).defer ih
  | resume =>
    cases h with
    | wait side offer next => exact .acted side offer next
    | skip out next => exact .idle out next
  | cross away _ ih => exact crossEffect away h ih
  | loop _ ih => exact ih h.openLoop

end Mpst.Refinement.Recursive
