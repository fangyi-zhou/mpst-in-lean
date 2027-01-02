import Mpst.CrashStop.Async.Projection.MenuImage

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (initial At Compatible CompatibleHead HalfProjects)
open Scoped.Local (Alternative observes observes_functional Includes)
variable {n : Nat} {Label SortName : Type} {r : Fin n} {c : Scoped.Channel (Fin n)}
  {g h : Runtime n Label SortName 0} {gs hs : Menu n Label SortName 0}
  {l k : Option Label} {args sorts : List SortName} {j : Nat}
  {a : Local n Label SortName}

abbrev EndpointAlt (n : Nat) (Label SortName : Type) :=
  Alternative (Option Label) SortName (Local n Label SortName)

/-- All retained branches must be implemented. Inputs can have extra
    labels from a surrounding full merge. -/
def Accepts (r : Fin n) (c : Scoped.Channel (Fin n)) (gs : Menu n Label SortName 0)
    (xs : List (EndpointAlt n Label SortName)) :=
  ∀ ⦃k args u i⦄, At k args u i gs → Kept r c k →
    ∃ b, ⟨k, args, b⟩ ∈ xs ∧ Candidate r u b

def Supported (r : Fin n) (c : Scoped.Channel (Fin n)) (gs : Menu n Label SortName 0)
    (xs : List (EndpointAlt n Label SortName)) :=
  ∀ x ∈ xs, Kept r c x.label ∧ ∃ u i, At x.label x.sorts u i gs ∧ Candidate r u x.next

inductive Front (r : Fin n) (c : Scoped.Channel (Fin n)) (gs : Menu n Label SortName 0)
    (a : Local n Label SortName) : Prop where
  | send {x xs} : r = c.sender → observes a (.choice .send c.receiver x xs) →
      ((x :: xs).map Alternative.label).Nodup →
      Accepts r c gs (x :: xs) → Supported r c gs (x :: xs) → Front r c gs a
  | receive {x xs} : r = c.receiver → observes a (.choice .receive c.sender x xs) →
      ((x :: xs).map Alternative.label).Nodup →
      Accepts r c gs (x :: xs) → Front r c gs a
  | hidden : r ≠ c.sender → r ≠ c.receiver →
      (∀ ⦃k args u i⦄, At k args u i gs → Candidate r u a) → Front r c gs a

variable {xs : List (EndpointAlt n Label SortName)}

private def Total (r : Fin n) (gs : Menu n Label SortName 0) :=
  ∀ ⦃k args u i⦄, At k args u i gs → ∃ v, visible r u = some v

local notation "G" => Scoped.Term.branch (Scoped.Async.Phase.ready c) l sorts g gs

private theorem ready_total {v} (seen : visible r G = some v) : Total r (.cons l sorts g gs) := by
  simp only [visible, focus, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] at seen
  obtain ⟨_, ⟨_, fu, _, fus, rfl⟩, vv⟩ := seen
  simp only [view, Option.bind_eq_bind, Option.bind_eq_some_iff] at vv
  obtain ⟨_, vw, _, vws, _⟩ := vv
  intro k args u i pos
  obtain ⟨_, sel, eq⟩ := (Scoped.Async.BranchProjection.cons fu (focus_menu _ fus)).selection (selection pos)
  obtain ⟨w, _, eq'⟩ := (Scoped.Async.BranchProjection.cons vw (view_menu _ vws)).selection sel
  exact ⟨w, by simp [visible, eq, eq']⟩

private theorem accepts_iff (image : MenuImage r c gs hs) (viewExists : Total r gs) :
    Accepts r c gs xs ↔ Includes (HalfProjects r) hs.alternatives xs := by
  constructor
  · rintro ok ⟨k, args, t⟩ mem
    obtain ⟨keep, u, v, src, seen, rfl⟩ := (image _ _ _).mp mem
    obtain ⟨_, pos⟩ := At.exists_of_alternative src
    obtain ⟨b, alt, w, viewed, compatible⟩ := ok pos keep
    cases Option.some.inj (seen.symm.trans viewed)
    exact ⟨_, alt, rfl, rfl, compatible⟩
  · intro ok k args u i pos keep
    have existsView : ∃ v, visible r u = some v := by
      exact viewExists pos
    obtain ⟨v, seen⟩ := existsView
    obtain ⟨⟨m, payload, b⟩, alt, eq, sorts, compatible⟩ :=
      ok _ ((image _ _ _).mpr ⟨keep, u, v, pos.alternative_mem, seen, rfl⟩)
    change k = m at eq
    change args = payload at sorts
    subst m payload
    exact ⟨b, alt, v, seen, compatible⟩

private theorem supported_iff (image : MenuImage r c gs hs) :
    Supported r c gs xs ↔ Includes (fun b t => HalfProjects r t b) xs hs.alternatives := by
  constructor
  · intro ok x mem
    obtain ⟨keep, u, _, pos, v, seen, compat⟩ := ok x mem
    exact ⟨_, (image _ _ _).mpr ⟨keep, u, v, pos.alternative_mem, seen, rfl⟩, rfl, rfl, compat⟩
  · intro ok x mem
    obtain ⟨⟨k, args, t⟩, alt, eq, sorts, compatible⟩ := ok x mem
    obtain ⟨keep, u, v, src, seen, rfl⟩ := (image _ _ _).mp alt
    obtain ⟨i, pos⟩ := At.exists_of_alternative src
    change x.label = k at eq
    change x.sorts = args at sorts
    subst k args
    exact ⟨keep, u, i, pos, v, seen, compatible⟩

theorem Candidate.front (ok : Candidate r G a) : Front r c (.cons l sorts g gs) a := by
  obtain ⟨v, seen, compatible⟩ := ok
  obtain ⟨k, args, t, ts, eq, image⟩ := ready_image seen
  have total := ready_total seen
  rw [eq] at compatible
  obtain ⟨head, obs, unique, covers⟩ := compatible.heads
  cases covers with
  | absent off =>
    have src : r ≠ c.sender := fun e => off (.ready (.inl e))
    refine .hidden src (fun e => off (.ready (.inr e))) ?_
    intro m payload u i pos
    obtain ⟨w, vw⟩ := total pos
    obtain ⟨_, p⟩ := At.exists_of_alternative ((image _ _ _).mpr
      ⟨fun e => (src e).elim, u, w, pos.alternative_mem, vw, rfl⟩)
    exact ⟨w, vw, Compatible.of_head obs unique (.absent fun h => off (.underReady p h))⟩
  | readyHidden src dst all =>
    refine .hidden src dst ?_
    intro m payload u i pos
    obtain ⟨w, vw⟩ := total pos
    obtain ⟨_, p⟩ := At.exists_of_alternative ((image _ _ _).mpr
      ⟨fun e => (src e).elim, u, w, pos.alternative_mem, vw, rfl⟩)
    exact ⟨w, vw, Compatible.of_head obs unique (all p)⟩
  | visible action menu =>
    cases action with
    | readySend sender =>
      cases menu with
      | send forward back =>
        exact .send sender obs unique ((accepts_iff image total).mpr back)
          ((supported_iff image).mpr forward)
    | readyReceive receiver =>
      cases menu with
      | receive back => exact .receive receiver obs unique ((accepts_iff image total).mpr back)

theorem Front.candidate {v} (front : Front r c (.cons l sorts g gs) a)
    (seen : visible r G = some v) : Candidate r G a := by
  obtain ⟨k, args, t, ts, eq, image⟩ := ready_image seen
  have total := ready_total seen
  refine ⟨v, seen, ?_⟩
  rw [eq]
  cases front with
  | send sender obs unique accepts supported =>
    exact Compatible.of_head obs unique (.visible (.readySend sender)
      (.send ((supported_iff image).mp supported) ((accepts_iff image total).mp accepts)))
  | receive receiver obs unique accepts =>
    exact Compatible.of_head obs unique (.visible (.readyReceive receiver)
      (.receive ((accepts_iff image total).mp accepts)))
  | hidden src dst all =>
    obtain ⟨_, _, first⟩ := all .here
    obtain ⟨head, obs, unique, _⟩ := first.heads
    refine Compatible.of_head obs unique (.readyHidden src dst ?_)
    intro m payload u i pos
    obtain ⟨_, b, w, alt, vw, rfl⟩ := (image _ _ _).mp pos.alternative_mem
    obtain ⟨_, p⟩ := At.exists_of_alternative alt
    obtain ⟨_, seen', good⟩ := all p
    cases Option.some.inj (seen'.symm.trans vw)
    obtain ⟨_, obs', _, covers⟩ := good.heads
    cases observes_functional obs obs'
    exact covers

end Mpst.CrashStop.Async.Protocol.Committed
