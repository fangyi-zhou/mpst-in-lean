import Mpst.Scoped.Async.Subtyping.Definition
import Mpst.Scoped.Graph.ControlGraph

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A B C : Type}

namespace Pruning

theorem Menu.symm {related : A → B → Prop}
    {first : List (Alternative Label SortName A)} {last : List (Alternative Label SortName B)}
    (menu : Menu related first last) : Menu (fun b a => related a b) last first := by
  induction menu with
  | nil => exact .nil
  | cons label sorts related _ ih => exact .cons label.symm sorts.symm related ih

theorem Menu.trans {left : A → B → Prop} {right : B → C → Prop} {result : A → C → Prop}
    {first : List (Alternative Label SortName A)} {middle : List (Alternative Label SortName B)}
    {last : List (Alternative Label SortName C)}
    (firstMenu : Menu left first middle) (lastMenu : Menu right middle last)
    (compose : ∀ {a b c}, left a b → right b c → result a c) : Menu result first last := by
  induction firstMenu generalizing last with
  | nil => cases lastMenu; exact .nil
  | cons firstLabel firstSorts firstNext _ ih =>
    cases lastMenu with
    | cons lastLabel lastSorts lastNext more =>
      exact .cons (firstLabel.trans lastLabel) (firstSorts.trans lastSorts) (compose firstNext lastNext) (ih more)

/-- The visible heads have the same direction, peer and ordered menu. -/
inductive HeadMatch (related : A → B → Prop) :
    Head Role Label SortName A → Head Role Label SortName B → Prop where
  | end : HeadMatch related .end .end
  | choice : Menu related (first :: rest) (other :: more) →
      HeadMatch related (.choice direction peer first rest) (.choice direction peer other more)

theorem HeadMatch.symm {related : A → B → Prop}
    {before : Head Role Label SortName A} {after : Head Role Label SortName B}
    (heads : HeadMatch related before after) : HeadMatch (fun b a => related a b) after before := by
  cases heads with
  | «end» => exact .end
  | choice menu => exact .choice menu.symm

end Pruning

/-- An ordered menu correspondence transports pruning to a different
presentation of the same observed behavior. -/
theorem Prunes.of_matching_heads {first : Observe Role Label SortName A} {last : Observe Role Label SortName B}
    {linked : A → B → Prop} (functional : first.Functional)
    (heads : ∀ {a b}, linked a b → ∃ head other, first a head ∧ last b other ∧ Pruning.HeadMatch linked head other)
    {resolve : Direction} {a : A} {b : B} {tree : Tree Role Label SortName}
    (pruned : Prunes resolve first a tree) (related : linked a b) : Prunes resolve last b tree := by
  let transfers b tree := ∃ a, linked a b ∧ Prunes resolve first a tree
  apply Prunes.coinduct resolve last transfers ?_ b tree ⟨a, related, pruned⟩
  rintro b tree ⟨a, related, pruned⟩
  obtain ⟨_, current, rule⟩ := pruned.heads
  obtain ⟨head, other, before, after, same⟩ := heads related
  rw [functional current before] at rule
  refine ⟨other, after, ?_⟩
  generalize tree.head = child at rule ⊢
  cases same with
  | «end» => cases rule; exact .end
  | choice menus =>
    cases rule with
    | select chosen => exact .select (chosen.trans menus.forward (fun kept link => ⟨_, link, kept⟩))
    | retain different kept => exact .retain different (menus.symm.trans kept (fun link kept => ⟨_, link, kept⟩))

end Mpst.Scoped.Local.Async

namespace Mpst.Scoped.Control

open Local.Async

variable {Role Label SortName State : Type}
local notation "L" => Local Role Label SortName 0

private theorem MenuMatches.pruning_menu {related : L → State → Prop}
    {offered : List (Local.Alternative Label SortName State)} {branches : Branches (Direction × Role) Label SortName 0}
    (matchesMenu : MenuMatches related offered branches) :
    Pruning.Menu related branches.alternatives offered := by
  induction matchesMenu with
  | nil => exact .nil
  | cons next _ ih => exact .cons rfl rfl next ih

/-- A compiled control graph has exactly the same input and output
prunings as its source, including the order of retained alternatives. -/
theorem compile_prunes_iff [DecidableEq Label] {endpoint : L} {graph : Graph (Direction × Role) Label SortName}
    (compiled : compile endpoint = .ok graph) {resolve : Direction} {tree : Tree Role Label SortName} :
    Prunes resolve Local.observes endpoint tree ↔ Prunes resolve graph.toLocal.observe graph.start tree := by
  obtain ⟨view, root, heads⟩ := compile_respects_heads compiled
  let linked (source : L) (state : Fin graph.size) := Local.Exposes source (view state)
  have matching {source : L} {state : Fin graph.size} (linkedState : linked source state) :
      ∃ head other, Local.observes source head ∧ graph.toLocal.observe state other ∧
        Pruning.HeadMatch linked head other := by
    have exposesHead := heads state
    change Local.Exposes source (view state) at linkedState
    generalize seen : view state = scopedHead at exposesHead linkedState
    generalize encoded : graph.head state = node at exposesHead
    cases exposesHead with
    | «end» =>
      refine ⟨.end, .end, ⟨.end, linkedState, rfl⟩, ?_, .end⟩
      simp [Local.Graph.observe, Graph.toLocal, encoded] <;> rfl
    | @branch continuation rest branches action first labels next more =>
      obtain ⟨direction, peer⟩ := action
      have entire : MenuMatches linked (first :: rest) (.cons first.label first.sorts continuation branches) :=
        .cons next more
      refine ⟨_, .choice direction peer first rest, ⟨_, linkedState, rfl⟩, ?_, .choice entire.pruning_menu⟩
      simp [Local.Graph.observe, Graph.toLocal, encoded] <;> rfl
  constructor
  · exact fun pruned => pruned.of_matching_heads Local.observes_functional matching root
  · intro pruned
    apply pruned.of_matching_heads graph.toLocal.observe_functional (linked := fun state source => linked source state) ?_ root
    intro state source related
    obtain ⟨head, other, scopedSeen, graphSeen, same⟩ := matching related
    exact ⟨other, head, graphSeen, scopedSeen, same.symm⟩

end Mpst.Scoped.Control
