import Mpst.Refinement.Finite.Knowledge
open Mpst.Scoped

namespace Mpst.Refinement

variable {n : Nat} {L X : Type}

abbrev Scope (X : Type) := X → Base → Prop

def extend (D : Scope X) (b : Payload X) : Scope X :=
  fun x s => (x = b.name ∧ s = b.ty.base) ∨ D x s

def Payload.check (D : Scope X) (b : Payload X) :=
  b.ty.pred.All fun x s => match x with
    | none => b.ty.base = s
    | some y => D y s

/-- Checking a predicate uses the unrestricted context. In particular
    all roles see the same base sorts, regardless of pending knowledge. -/
def declared (Γ : World n X) : Scope X :=
  fun x s => ∃ e ∈ Γ, e.name = x ∧ e.ty.base = s

theorem declared_iff (Γ : World n X) (r : Fin n) (x : X) (s : Base) :
    declared Γ x s ↔ Available (unrestricted (project r (promote Γ))) x s := by
  constructor
  · rintro ⟨e, mem, rfl, rfl⟩
    exact ⟨_, rfl, List.mem_map.mpr ⟨_, List.mem_map.mpr
      ⟨_, List.mem_map.mpr ⟨_, mem, rfl⟩, rfl⟩, rfl⟩⟩
  · rintro ⟨t, rfl, mem⟩
    obtain ⟨u, hu, eq⟩ := List.mem_map.mp mem
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hu
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp hv
    simp [Entry.map] at eq
    exact ⟨e, mem, eq.1, congrArg Refinement.base eq.2⟩

inductive Checks : Scope X → GType n L X → Prop where
  | stop : Term.Exposes g .end → Checks D g
  | branch : Silent.Head g c bs →
      (∀ {k b h}, Branches.Selects k [b] h bs → Payload.check D b) →
      (∀ {k b h}, Branches.Selects k [b] h bs → Checks (extend D b) h) → Checks D g

variable {D E : Scope X} {g h : GType n L X} {Γ Δ : World n X}
  {b : Payload X} {c : Channel (Fin n)}

theorem Payload.mono (ok : Payload.check D b) (le : ∀ x s, D x s → E x s) : Payload.check E b := by
  apply Expr.mono ok
  rintro (_ | x) s h
  · exact h
  · exact le x s h

theorem Checks.mono (ok : Checks D g) (le : ∀ x s, D x s → E x s) : Checks E g := by
  induction ok generalizing E with
  | stop e => exact .stop e
  | branch hd ck _ ih =>
    refine .branch hd (fun sel => Payload.mono (ck sel) le) ?_
    exact fun sel => ih sel (fun x s v => Or.imp_right (le x s) v)

theorem Checks.child {bs k} (ok : Checks D g) (hd : Silent.Head g c bs)
    (sel : Branches.Selects k [b] h bs) : Payload.check D b ∧ Checks (extend D b) h := by
  cases ok with
  | stop e => cases hd with | branch f => cases e.unique f
  | branch e ck next =>
    obtain ⟨rfl, rfl⟩ := e.unique hd
    exact ⟨ck sel, next sel⟩

variable [DecidableEq X] {a : Action n L X}

theorem declared_expand {phase} (ok : expand (b.globalEntry c phase) Γ = some Δ) :
    ∀ x s, extend (declared Γ) b x s → declared Δ x s := by
  have mem := List.mem_of_find?_eq_some (expand_lookup ok)
  intro x s h
  rcases h with ⟨rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩
  · exact ⟨_, mem, rfl, rfl⟩
  · clear mem
    induction Γ generalizing Δ with
    | nil => cases he
    | cons v tail ih =>
      by_cases same : v.name = (b.globalEntry c phase).name
      · simp [expand, same] at ok
        obtain ⟨⟨ht, _⟩, rfl⟩ := ok
        rcases List.mem_cons.mp he with rfl | sub
        · exact ⟨_, List.mem_cons_self, same.symm, congrArg Refinement.base ht.symm⟩
        · exact ⟨_, List.mem_cons_of_mem _ sub, rfl, rfl⟩
      · simp [expand, same] at ok
        obtain ⟨_, ex, rfl⟩ := ok
        rcases List.mem_cons.mp he with rfl | sub
        · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
        · obtain ⟨w, hw, eq⟩ := ih ex sub
          exact ⟨_, List.mem_cons_of_mem _ hw, eq⟩

theorem GlobalStep.grows {u v} (move : GlobalStep a u v) :
    ∀ x s, declared u.1 x s → declared v.1 x s := by
  induction move with
  | select _ _ _ _ _ ex => exact fun x s ok => declared_expand ex x s (.inr ok)
  | commute _ _ _ ex _ ih => exact fun x s ok => ih x s (declared_expand ex x s (.inr ok))

theorem GlobalStep.checks {u v} (move : GlobalStep a u v) (ok : Checks (declared u.1) u.2) :
    Checks (declared v.1) v.2 := by
  induction move with
  | select hd _ _ _ sel ex =>
    exact (ok.child hd sel).2.mono (declared_expand ex)
  | commute hd _ _ ex step ih =>
    obtain ⟨wf, tail⟩ := ok.child hd .here
    have next := ih (tail.mono (declared_expand ex))
    refine .branch (.branch .branch) ?_ ?_
    · intro _ _ _ sel
      obtain ⟨_, eq, _⟩ := Silent.singleton sel
      cases eq
      exact Payload.mono wf fun x s v => step.grows x s (declared_expand ex x s (.inr v))
    · intro _ _ _ sel
      obtain ⟨_, _, rfl⟩ := Silent.singleton sel
      exact next.mono fun _ _ v => .inr v

structure Valid (u : GlobalState n L X) : Prop where
  form : Form u.2
  reserved : Reserved u.1 u.2
  checks : Checks (declared u.1) u.2

theorem Valid.step {u v} (ok : Valid u) (move : GlobalStep a u v) : Valid v :=
  ⟨ok.form.after move.control, move.reserve ok.form ok.reserved, move.checks ok.checks⟩

theorem Valid.run {u v : GlobalState n L X} {trace} (ok : Valid u)
    (path : Run GlobalStep trace u v) : Valid v := by
  induction path with
  | empty => exact ok
  | cons st _ ih => exact ih (ok.step st)

end Mpst.Refinement
