import Mpst.Scoped.Subtyping.SyncSubtyping
import Mpst.Scoped.Graph.ControlGraph

namespace Mpst.Scoped.Local

variable {Role Label SortName A B : Type}

def Head.action (head : Head Role Label SortName A) : Option (Direction × Role) :=
  match head with
  | .end => none
  | .choice dir peer _ _ => some (dir, peer)

private theorem Head.Sync.same_action {rel : A → B → Prop}
    {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    (related : Head.Sync rel left right) : left.action = right.action := by
  cases related <;> rfl

/-- A finite derivation of failed synchronous subtyping. Output failure tests
a subtype branch and input failure tests a supertype branch. In each case,
every matching continuation must itself fail. -/
inductive SyncRefutes (left : Observe Role Label SortName A) (right : Observe Role Label SortName B) :
    A → B → Prop where
  | action : left a first → right b last → first.action ≠ last.action → SyncRefutes left right a b
  | send :
      left a (.choice .send peer first rest) →
      right b (.choice .send peer other more) →
      (alt : Alternative Label SortName A) → alt ∈ first :: rest →
      (∀ matchAlt ∈ other :: more, alt.label = matchAlt.label → alt.sorts = matchAlt.sorts →
        SyncRefutes left right alt.next matchAlt.next) →
      SyncRefutes left right a b
  | receive :
      left a (.choice .receive peer first rest) →
      right b (.choice .receive peer other more) →
      (alt : Alternative Label SortName B) → alt ∈ other :: more →
      (∀ matchAlt ∈ first :: rest, alt.label = matchAlt.label → alt.sorts = matchAlt.sorts →
        SyncRefutes left right matchAlt.next alt.next) →
      SyncRefutes left right a b

theorem SyncRefutes.not_subtype {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    (leftFunctional : left.Functional) (rightFunctional : right.Functional) {a : A} {b : B}
    (refutation : SyncRefutes left right a b) : ¬ SyncSub left right a b := by
  induction refutation with
  | action first last different =>
    intro valid
    obtain ⟨_, _, firstView, lastView, heads⟩ := valid.heads
    obtain rfl := leftFunctional firstView first
    obtain rfl := rightFunctional lastView last
    exact different heads.same_action
  | send first last tested member _ rejects =>
    intro valid
    obtain ⟨_, _, firstView, lastView, heads⟩ := valid.heads
    obtain rfl := leftFunctional firstView first
    obtain rfl := rightFunctional lastView last
    cases heads with
    | send offers =>
      obtain ⟨other, present, label, sorts, next⟩ := offers tested member
      exact rejects other present label sorts next
  | receive first last tested member _ rejects =>
    intro valid
    obtain ⟨_, _, firstView, lastView, heads⟩ := valid.heads
    obtain rfl := leftFunctional firstView first
    obtain rfl := rightFunctional lastView last
    cases heads with
    | receive accepts =>
      obtain ⟨other, present, label, sorts, next⟩ := accepts tested member
      exact rejects other present label sorts next

/-- When local observations expose a head at every reachable state, the
absence of a finite refutation is a post-fixed point of synchronous subtyping. -/
theorem subtype_of_no_sync_refutation
    {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {validLeft : A → Prop} {validRight : B → Prop}
    (leftProgress : ∀ a, validLeft a →
      ∃ head, left a head ∧ ∀ alt ∈ head.alternatives, validLeft alt.next)
    (rightProgress : ∀ b, validRight b →
      ∃ head, right b head ∧ ∀ alt ∈ head.alternatives, validRight alt.next)
    {a : A} {b : B} (first : validLeft a) (last : validRight b) (clear : ¬ SyncRefutes left right a b) :
    SyncSub left right a b := by
  classical
  let related := fun a b => validLeft a ∧ validRight b ∧ ¬ SyncRefutes left right a b
  apply SyncSub.coinduct left right related ?_ a b ⟨first, last, clear⟩
  rintro _ _ ⟨first, last, clear⟩
  obtain ⟨firstHead, firstView, firstChildren⟩ := leftProgress _ first
  obtain ⟨lastHead, lastView, lastChildren⟩ := rightProgress _ last
  have sameAction : firstHead.action = lastHead.action := by
    exact Classical.byContradiction (fun different => clear (.action firstView lastView different))
  refine ⟨firstHead, lastHead, firstView, lastView, ?_⟩
  cases firstHead with
  | «end» =>
    cases lastHead with
    | «end» => exact .end
    | choice => cases sameAction
  | choice direction peer first rest =>
    cases lastHead with
    | «end» => cases sameAction
    | choice direction' peer' last more =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj sameAction)
      cases direction with
      | send =>
        apply Head.Sync.send
        intro alt present
        have good : ∃ matchAlt ∈ last :: more,
            alt.label = matchAlt.label ∧ alt.sorts = matchAlt.sorts ∧
            ¬ SyncRefutes left right alt.next matchAlt.next := by
          apply Classical.byContradiction
          intro missing
          apply clear (.send firstView lastView alt present ?_)
          intro other member label sorts
          exact Classical.byContradiction (fun no => missing ⟨other, member, label, sorts, no⟩)
        obtain ⟨other, member, label, sorts, no⟩ := good
        exact ⟨other, member, label, sorts, firstChildren alt present, lastChildren other member, no⟩
      | receive =>
        apply Head.Sync.receive
        intro alt present
        have good : ∃ matchAlt ∈ first :: rest,
            alt.label = matchAlt.label ∧ alt.sorts = matchAlt.sorts ∧
            ¬ SyncRefutes left right matchAlt.next alt.next := by
          apply Classical.byContradiction
          intro missing
          apply clear (.receive firstView lastView alt present ?_)
          intro other member label sorts
          exact Classical.byContradiction (fun no => missing ⟨other, member, label, sorts, no⟩)
        obtain ⟨other, member, label, sorts, no⟩ := good
        exact ⟨other, member, label, sorts, firstChildren other member, lastChildren alt present, no⟩

theorem not_sync_sub_iff_refutes
    {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {validLeft : A → Prop} {validRight : B → Prop}
    (leftFunctional : left.Functional) (rightFunctional : right.Functional)
    (leftProgress : ∀ a, validLeft a →
      ∃ head, left a head ∧ ∀ alt ∈ head.alternatives, validLeft alt.next)
    (rightProgress : ∀ b, validRight b →
      ∃ head, right b head ∧ ∀ alt ∈ head.alternatives, validRight alt.next)
    {a : A} {b : B} (first : validLeft a) (last : validRight b) :
    ¬ SyncSub left right a b ↔ SyncRefutes left right a b :=
  ⟨fun absent => Classical.byContradiction (fun clear =>
      absent (subtype_of_no_sync_refutation leftProgress rightProgress first last clear)),
    SyncRefutes.not_subtype leftFunctional rightFunctional⟩

section ScopedTypes

local notation "L" => Scoped.Local Role Label SortName 0

private theorem menu_labels {State : Type} {related : L → State → Prop}
    {offered : List (Alternative Label SortName State)}
    {branches : Scoped.Branches (Direction × Role) Label SortName 0}
    (menu : Control.MenuMatches related offered branches) :
    offered.map Alternative.label = branches.alternatives.map Alternative.label := by
  induction menu with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons, Branches.alternatives, ih]

private theorem compile_observations [DecidableEq Label] {type : L}
    {graph : Control.Graph (Direction × Role) Label SortName}
    (compiled : Control.compile type = .ok graph) :
    ∃ invariant : L → Prop, invariant type ∧ ∀ current, invariant current →
      ∃ head, observes current head ∧ (head.alternatives.map Alternative.label).Nodup ∧
        ∀ alt ∈ head.alternatives, invariant alt.next := by
  obtain ⟨view, initial, heads⟩ := Control.compile_respects_heads compiled
  refine ⟨fun current => ∃ state, Exposes current (view state), ⟨graph.start, initial⟩, ?_⟩
  rintro current ⟨state, visible⟩
  have matched := heads state
  generalize graph.head state = node at matched
  generalize view state = exposedHead at matched visible
  cases matched with
  | «end» =>
    exact ⟨.end, ⟨_, visible, rfl⟩, List.nodup_nil,
      fun _ impossible => (List.not_mem_nil impossible).elim⟩
  | @branch continuation offered branches action first distinct next rest =>
    rcases action with ⟨direction, peer⟩
    have menu : Control.MenuMatches
        (fun term target => Exposes term (view target)) (first :: offered)
        (.cons first.label first.sorts continuation branches) := .cons next rest
    refine ⟨.choice direction peer ⟨first.label, first.sorts, continuation⟩ branches.alternatives,
      ⟨_, visible, rfl⟩, ?_, ?_⟩
    · change ((Scoped.Branches.cons first.label first.sorts continuation branches).alternatives.map
          Alternative.label).Nodup
      rw [← menu_labels menu]
      exact distinct
    · intro alt present
      change alt ∈ ⟨first.label, first.sorts, continuation⟩ :: branches.alternatives at present
      obtain ⟨target, _, _, _, exposed⟩ := menu.same_offers.1 alt present
      exact ⟨target.next, exposed⟩

/-- Compilable recursive local types have finite refutations exactly when
synchronous subtyping fails. The control graph supplies total observations,
without changing the types in the counterexample. -/
theorem not_syncSubtype_iff_refutes_of_compiled [DecidableEq Label] {left right : L}
    {first last : Control.Graph (Direction × Role) Label SortName}
    (leftCompiled : Control.compile left = .ok first) (rightCompiled : Control.compile right = .ok last) :
    ¬ SyncSubtype left right ↔ SyncRefutes observes observes left right := by
  obtain ⟨_, leftValid, leftProgress⟩ := compile_observations leftCompiled
  obtain ⟨_, rightValid, rightProgress⟩ := compile_observations rightCompiled
  apply not_sync_sub_iff_refutes observes_functional observes_functional ?_ ?_ leftValid rightValid
  · intro _ valid
    obtain ⟨_, observed, _, next⟩ := leftProgress _ valid
    exact ⟨_, observed, next⟩
  · intro _ valid
    obtain ⟨_, observed, _, next⟩ := rightProgress _ valid
    exact ⟨_, observed, next⟩

theorem not_syncSubtype_iff_refutes_of_validated [DecidableEq Label] {left right : L}
    (leftGuarded : left.guarded) (leftDistinct : left.distinctLabels)
    (rightGuarded : right.guarded) (rightDistinct : right.distinctLabels) :
    ¬ SyncSubtype left right ↔ SyncRefutes observes observes left right := by
  obtain ⟨_, first⟩ := Control.compile_accepts leftGuarded leftDistinct
  obtain ⟨_, last⟩ := Control.compile_accepts rightGuarded rightDistinct
  exact not_syncSubtype_iff_refutes_of_compiled first last

theorem Unambiguous.of_compiled [DecidableEq Label] {type : L}
    {graph : Control.Graph (Direction × Role) Label SortName}
    (compiled : Control.compile type = .ok graph) : Unambiguous type := by
  obtain ⟨invariant, initial, progress⟩ := compile_observations compiled
  apply Unambiguous.coinduct invariant ?_ type initial
  intro current valid
  obtain ⟨_, observed, distinct, next⟩ := progress current valid
  constructor
  · intro _ view
    exact (observes_functional observed view) ▸ distinct
  · intro _ _ _ _ _ move
    obtain ⟨_, view, step⟩ := observes_step_iff.mpr move
    obtain rfl := observes_functional observed view
    cases step with
    | choose present => exact next _ present

theorem Unambiguous.of_validated [DecidableEq Label] {type : L}
    (guarded : type.guarded) (distinct : type.distinctLabels) : Unambiguous type := by
  obtain ⟨_, compiled⟩ := Control.compile_accepts guarded distinct
  exact Unambiguous.of_compiled compiled

/-- The existing validators provide a set of states closed under local
observations, with a unique label for each branch of every exposed choice. -/
theorem validated_observations [DecidableEq Label] {type : L}
    (guarded : type.guarded) (distinct : type.distinctLabels) :
    ∃ invariant : L → Prop, invariant type ∧ ∀ current, invariant current →
      ∃ head, observes current head ∧ (head.alternatives.map Alternative.label).Nodup ∧
        ∀ alt ∈ head.alternatives, invariant alt.next := by
  obtain ⟨_, compiled⟩ := Control.compile_accepts guarded distinct
  exact compile_observations compiled

end ScopedTypes

end Mpst.Scoped.Local
