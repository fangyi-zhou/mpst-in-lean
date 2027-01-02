import Mpst.Refinement.Runtime.Preservation

namespace Mpst.Refinement.Recursive
open Scoped

variable {n k m : Nat} {L : Type} {r p : Fin n} {d : Direction} {l : L}
  {u : Network n L} {a : Payload Nat} {x y z : Endpoint n L} {s t : State n L} {e f : Event n L} {b : Payload Nat}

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

/-- At a cursor the symbolic part of association checks inclusion
    against the exact endpoint in the projected context. -/
theorem Related.at_cursor {Γ : World n (Fin k)} {g : Global n L k 0}
    {r : Fin n} {t : Local n L k 0} (proj : Projects r Fin.elim0 Fin.elim0 g t) :
    Related r (.cursor Γ g) x ↔
      x.context <+: project r (State.cursor Γ g).world ∧
      Includes x (.atType (project r (State.cursor Γ g).world) t) := by
  constructor
  · intro h
    cases h with
    | cursor pr inc pre eq =>
      rw [← eq, ← proj.1, pr.1]
      exact ⟨pre, inc⟩
  · rintro ⟨pre, inc⟩
    exact .cursor proj inc pre rfl

def Ordered : Endpoint n L → Prop
  | .atType (k := k) ctx _ => ctx.map Entry.name = List.range k

private theorem orderedAdvance {ctx : Ctx Nat} {mode ty} {next : Local n L (k+1) 0}
    (h : ctx.map Entry.name = List.range k) : Ordered (advance ctx mode ty next) := by
  simp [advance, Ordered, h, List.range_succ, stamp, Payload.entry]

theorem Move.ordered (st : Move d p l a x y) (h : Ordered x) : Ordered y := by
  induction st with
  | act => exact orderedAdvance h
  | skip _ _ ih | loop _ ih => exact ih (orderedAdvance h)

theorem Move.records (st : Move d p l a x y) :
    ∃ extra, y.context = x.context ++ extra ++ [a.entry .omega] := by
  induction st with
  | act => exact ⟨[], by simp [advance, Endpoint.context]⟩
  | skip _ _ ih | loop _ ih =>
    obtain ⟨extra, eq⟩ := ih
    simp only [advance, Endpoint.context] at eq ⊢
    rw [eq, List.append_assoc _ [_] extra]
    exact ⟨_, rfl⟩

structure Associated (s : State n L) (u : Network n L) : Prop where
  sound : Sound s
  ordered : ∀ r, Ordered (u r)
  control : Silent.Associated s.control (fun r => (u r).control)
  symbolic : ∀ r, Related r s (u r)

/-! ## Effect of a global step on one role -/

inductive Result (r : Fin n) (e : Event n L) (s : State n L) (x : Endpoint n L) : Prop where
  | acted {d : Direction} {p : Fin n} {y : Endpoint n L} : Side e r d p → Offer x d p e y → Related r s y → Result r e s x
  | idle : Silent.Outside r e.channel → Related r s x → Result r e s x

theorem project_bind {Γ : World n (Fin k)} {g : Global n L k 0} {ctx}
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
      exact .cursor (.unfold_live live good)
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

theorem Result.sender (h : Result e.channel.sender e t x) :
    ∃ y, Offer x .send e.channel.receiver e y ∧ Related e.channel.sender t y := by
  cases h with
  | idle away _ => exact (away.1 rfl).elim
  | @acted d p y side offer next =>
    generalize eq : e.channel.sender = r at side next
    cases side with
    | send => exact ⟨_, offer, next⟩
    | recv => exact (e.channel.distinct eq).elim

theorem Result.receiver (h : Result e.channel.receiver e t x) :
    ∃ y, Offer x .receive e.channel.sender e y ∧ Related e.channel.receiver t y := by
  cases h with
  | idle away _ => exact (away.2 rfl).elim
  | @acted d p y side offer next =>
    generalize eq : e.channel.receiver = r at side next
    cases side with
    | recv => exact ⟨_, offer, next⟩
    | send => exact (e.channel.distinct eq.symm).elim

/-! ## Endpoint contexts and projected knowledge -/

private theorem uniqueName {xs : World n Nat} (nd : (xs.map Entry.name).Nodup)
    {a b : Binding n} (ha : a ∈ xs) (hb : b ∈ xs) (eq : a.name = b.name) : a = b := by
  induction xs with
  | nil => contradiction
  | cons head rest ih =>
    obtain ⟨no, tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp ha with rfl | ma <;> rcases List.mem_cons.mp hb with rfl | mb
    · rfl
    · exact (no (List.mem_map.mpr ⟨_, mb, eq.symm⟩)).elim
    · exact (no (List.mem_map.mpr ⟨_, ma, eq⟩)).elim
    · exact ih tail ma mb

private theorem outside_hold (wf : Sound s) (mem : Current s e.binding)
    (out : Silent.Outside r e.channel) :
    project r (.hold e s : State n L).world = project r s.world := by
  simp only [State.world, project, List.map_map]
  apply List.map_congr_left
  intro a ha
  simp only [Function.comp_apply]
  split
  · rename_i eq
    have nd : (s.world.map Entry.name).Nodup := by rw [wf.names]; exact List.nodup_range
    obtain rfl := uniqueName nd ha mem.1 eq
    simp [Event.binding, Payload.globalEntry, Entry.map, Knowledge.atRole, out.1, out.2]
  · rfl

private def reserve (name : Nat) (a : Entry Nat (Refinement Nat) Mode) :=
  if a.name = name ∧ a.mode = .omega then { a with mode := .pending } else a

private theorem project_hold :
    project r (.hold e s : State n L).world =
      (project r s.world).map (reserve e.data.name) := by
  simp only [State.world, project, List.map_map]
  apply List.map_congr_left
  intro a _
  by_cases eq : a.name = e.data.name
  · cases h : a.mode.phase <;> cases m : a.mode.knows r <;>
      simp [eq, Entry.map, reserve, Knowledge.atRole, h, m]
  · simp [eq, Entry.map, reserve]

theorem Related.context (h : Related r s x) (wf : Sound s) :
    x.context <+: project r s.world := by
  induction h with
  | cursor _ _ pre eq => rw [← eq]; exact pre
  | skip out _ ih =>
    cases wf with
    | hold ok mem => rw [outside_hold ok mem out]; exact ih ok
  | @wait e d p s x y _ offer _ ih =>
    cases wf with
    | hold ok _ =>
      obtain ⟨extra, he⟩ := offer.step.records
      obtain ⟨tail, ht⟩ := ih ok
      have nd : ((project r s.world).map Entry.name).Nodup := by
        have eq : (project r s.world).map Entry.name = s.world.map Entry.name := by
          simp [project, Function.comp_def, Entry.map]
        rw [eq, ok.names]
        exact List.nodup_range
      rw [← ht, he, List.map_append, List.map_append] at nd
      have no := (List.nodup_append.mp (List.nodup_append.mp nd).1).2.2
      have stable : x.context.map (reserve e.data.name) = x.context := by
        refine Eq.trans (b := x.context.map id) (List.map_congr_left ?_) (List.map_id _)
        intro a mem
        have ne : a.name ≠ e.data.name := no _ (List.mem_map.mpr
          ⟨a, List.mem_append_left extra mem, rfl⟩) _ (List.mem_map.mpr ⟨_, List.mem_cons_self, rfl⟩)
        simp [reserve, ne]
      rw [project_hold, ← ht, he, List.append_assoc, List.append_assoc, List.map_append, stable]
      exact List.prefix_append _ _

theorem Associated.context (h : Associated s u) (r : Fin n) :
    (u r).context <+: project r s.world :=
  (h.symbolic r).context h.sound

end Mpst.Refinement.Recursive
