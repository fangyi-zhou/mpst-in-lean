import Mpst.Scoped.Projection.Graph
import Mpst.Scoped.Graph.ControlRuntime
import Mpst.Scoped.Projection.Plain

namespace Mpst.Scoped.Async

open Mpst.Scoped.Control (Graph MenuMatches Node)
open Mpst.Scoped.Local (Alternative Head)

variable {n : Nat} {Label SortName : Type}

local notation "G" => Scoped.Global (Fin n) Label SortName 0
local notation "R" => State (Fin n) Label SortName 0
local notation "B" => Alternatives (Fin n) Label SortName 0
local notation "L" => Endpoint n Label SortName
local notation "CG" => Graph (Channel (Fin n)) Label SortName

private def PlainRelated {size : Nat} (view : Fin size → G) (role : Fin n) (localType : L)
    (state : Fin size) : Prop :=
  ∃ runtime, SourceOf view runtime state ∧ Projects role runtime localType

private theorem MenuMatches.with_projection {size : Nat} {view : Fin size → G} {role : Fin n}
    {offered : List (Alternative Label SortName (Fin size))} {source : B}
    {localTypes : Branches (Direction × Fin n) Label SortName 0}
    (matched : MenuMatches (SourceOf view) offered source)
    (projected : BranchProjection (Projects role) source localTypes) :
    MenuMatches (PlainRelated view role) offered localTypes := by
  induction matched generalizing localTypes with
  | nil => cases projected; exact .nil
  | cons related _ ih =>
    cases projected with
    | cons first rest => exact .cons ⟨_, related, first⟩ (ih rest)

private theorem paired_menus {size : Nat} {view : Fin size → G} {role peer : Fin n} {direction : Direction}
    {first : Alternative Label SortName (Fin size)} {offered : List (Alternative Label SortName (Fin size))}
    {label : Label} {sorts : List SortName} {next : L} {rest : Branches (Direction × Fin n) Label SortName 0}
    (paired : MenuMatches (PlainRelated view role) (first :: offered) (.cons label sorts next rest)) :
    Head.Half (PlainRelated view role)
      (.choice direction peer ⟨label, sorts, next⟩ rest.alternatives) (.choice direction peer first offered) ∧
    Head.Half (fun state term => PlainRelated view role term state)
      (.choice direction peer first offered) (.choice direction peer ⟨label, sorts, next⟩ rest.alternatives) := by
  obtain ⟨left, right⟩ := paired.same_offers
  cases direction
  · exact ⟨.send left right, .send right left⟩
  · exact ⟨.receive right, .receive left⟩

private theorem HeadProjection.observed_labels {role : Fin n} {before : R} {syntaxHead : L}
    {head : Head (Fin n) Label SortName L}
    (projected : HeadProjection role (Projects role) before syntaxHead)
    (visible : Local.headView syntaxHead = some head) :
    (head.alternatives.map Alternative.label).Nodup := by
  cases syntaxHead with
  | «end» => cases visible; exact List.nodup_nil
  | mu => cases visible
  | var index => exact index.elim0
  | branch action label sorts next rest =>
    obtain ⟨direction, peer⟩ := action
    cases visible
    simpa only [Head.alternatives, List.map_cons, Alternative.label, Branches.alternatives_labels] using
      projected.branch_labels

private def SameMenus {size : Nat} (view : Fin size → G) (role : Fin n)
    (head : Head (Fin n) Label SortName L) (menus : List (Head (Fin n) Label SortName (Fin size))) : Prop :=
  ∀ menu ∈ menus, Head.Half (PlainRelated view role) head menu ∧
    Head.Half (fun state term => PlainRelated view role term state) menu head

private theorem same_end {size : Nat} {view : Fin size → G} {role : Fin n} :
    SameMenus view role .end [.end] := by
  intro menu offered
  obtain rfl := List.mem_singleton.mp offered
  exact ⟨.end, .end⟩

private theorem HeadProjection.compiled_frontier {graph : CG} {view : Fin graph.size → G} {role : Fin n}
    (compiled : GraphViews graph view) {before : R} {syntaxHead : L}
    (projected : HeadProjection role (Projects role) before syntaxHead)
    {state : Fin graph.size} (represented : SourceOf view before state) :
    ∃ head frontier, Local.headView syntaxHead = some head ∧
      graph.ExposesFrontier role state frontier ∧ SameMenus view role head frontier := by
  induction projected generalizing state with
  | absent missing =>
    exact ⟨.end, [.end], rfl, .absent (fun reaches => missing (represented.participates compiled reaches)), same_end⟩
  | unfold _ ih => exact ih represented.unfold
  | readySend actor _ choices =>
    obtain ⟨_, _, _, node, branches⟩ := represented.ready compiled
    refine ⟨_, _, rfl, .sender node actor, ?_⟩
    intro menu offered
    obtain rfl := List.mem_singleton.mp offered
    exact paired_menus (MenuMatches.with_projection branches choices)
  | readyReceive actor _ choices =>
    obtain ⟨_, _, _, node, branches⟩ := represented.ready compiled
    refine ⟨_, _, rfl, .receiver node actor, ?_⟩
    intro menu offered
    obtain rfl := List.mem_singleton.mp offered
    exact paired_menus (MenuMatches.with_projection branches choices)
  | readyHidden sender receiver every ih =>
    rename_i hiddenHead channel
    obtain ⟨first, rest, _, node, branches⟩ := represented.ready compiled
    have invisible : ¬ (graph.head state).involves role := by
      intro active
      rw [node] at active
      exact active.elim sender receiver
    have children : ∀ alt ∈ first :: rest, ∃ head frontier, Local.headView hiddenHead = some head ∧
        graph.ExposesFrontier role alt.next frontier ∧ SameMenus view role head frontier := by
      intro alt offered
      obtain ⟨_, _, selected, represented⟩ := MenuMatches.at_alternative branches offered
      exact ih selected represented
    obtain ⟨head, firstMenu, visible, firstExposes, firstReflects⟩ := children first List.mem_cons_self
    by_cases reaches : graph.ReachesRole role state
    · have each : ∀ alt : {a // a ∈ (graph.head state).alternatives}, ∃ frontier,
          graph.ExposesFrontier role alt.val.next frontier ∧ SameMenus view role head frontier := by
        intro alt
        have offered : alt.val ∈ first :: rest := by
          simpa only [node, Node.alternatives] using alt.property
        obtain ⟨otherHead, frontier, other, exposes, same⟩ := children alt.val offered
        obtain rfl := Option.some.inj (visible.symm.trans other)
        exact ⟨frontier, exposes, same⟩
      let resume := fun alt => Classical.choose (each alt)
      have sources := fun alt => (Classical.choose_spec (each alt)).1
      have lifts := fun alt => (Classical.choose_spec (each alt)).2
      refine ⟨head, _, visible, .hidden invisible reaches resume sources, ?_⟩
      intro menu offered
      obtain ⟨alt, _, appears⟩ := List.mem_flatMap.mp offered
      exact lifts alt menu appears
    · have firstOff : ¬ graph.ReachesRole role first.next := by
        intro firstReaches
        apply reaches
        apply Control.Graph.ReachesRole.later (alternative := first) _ firstReaches
        rw [node]
        exact List.mem_cons_self
      have menuEnd := firstExposes.unique graph role (.absent firstOff)
      have atEnd := (firstReflects .end (menuEnd.symm ▸ List.mem_cons_self)).1
      cases atEnd
      exact ⟨.end, [.end], visible, .absent reaches, same_end⟩
  | pendingReceive _ _ _ => exact (SourceOf.not_pending represented).elim
  | pendingHidden _ _ _ _ => exact (SourceOf.not_pending represented).elim

private theorem plain_frontier_witness {graph : CG} {view : Fin graph.size → G} {role : Fin n}
    (compiled : GraphViews graph view) {type : L} {state : Fin graph.size}
    (related : PlainRelated view role type state) :
    ∃ head frontier, Local.observes type head ∧ (head.alternatives.map Alternative.label).Nodup ∧
      graph.ExposesFrontier role state frontier ∧ SameMenus view role head frontier := by
  obtain ⟨runtime, represented, projected⟩ := related
  obtain ⟨syntaxHead, visible, plain⟩ := projected.exposes
  obtain ⟨head, frontier, headEq, exposes, same⟩ := plain.compiled_frontier compiled represented
  exact ⟨head, frontier, ⟨syntaxHead, visible, headEq⟩, plain.observed_labels headEq, exposes, same⟩

private theorem plain_menu_candidate {graph : CG} {view : Fin graph.size → G} {role : Fin n}
    (compiled : GraphViews graph view) : graph.MenuCandidate role Local.observes (PlainRelated view role) where
  ready relation := by
    obtain ⟨_, _, _, _, exposes, _⟩ := plain_frontier_witness compiled relation
    exact exposes.ready
  exposes relation := by
    obtain ⟨head, _, visible, unique, witnessed, same⟩ := plain_frontier_witness compiled relation
    refine ⟨head, visible, unique, ?_⟩
    intro frontier exposes menu present
    have identical := exposes.unique graph role witnessed
    exact (same menu (identical ▸ present)).1

private theorem plain_reflects {graph : CG} {view : Fin graph.size → G} {role : Fin n}
    (compiled : GraphViews graph view) {type : L} {state : Fin graph.size}
    {head : Head (Fin n) Label SortName L} {frontier : List (Head (Fin n) Label SortName (Fin graph.size))}
    (related : PlainRelated view role type state) (seen : Local.observes type head)
    (exposes : graph.ExposesFrontier role state frontier) :
    ∀ menu ∈ frontier, Head.Half (fun state term => PlainRelated view role term state) menu head := by
  obtain ⟨_, _, visible, _, witnessed, same⟩ := plain_frontier_witness compiled related
  obtain rfl := Local.observes_functional seen visible
  intro menu present
  exact (same menu (exposes.unique graph role witnessed ▸ present)).2

end Mpst.Scoped.Async

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type} [DecidableEq Label] [DecidableEq SortName]

/-- A successful plain projection also fully projects, with the same local
behavior up to unfolding. -/
theorem projectFull_agrees_with_plain {role : Fin n} {protocol : Scoped.Global (Fin n) Label SortName 0}
    {plain : Scoped.Local (Fin n) Label SortName 0} (projected : project role protocol = some plain) :
    ∃ full, projectFull role protocol = some full ∧
      Local.Bisimilar Local.observes Local.observes plain full := by
  obtain ⟨guarded, unique⟩ := projectRecursive_valid_input projected
  obtain ⟨graph, built⟩ := Control.compile_accepts guarded unique
  obtain ⟨view, exposed, compiled⟩ := Control.compile_respects_heads built
  have related : Async.PlainRelated view role plain graph.start :=
    ⟨Async.initial protocol, ⟨protocol, exposed, rfl⟩, project_async projected⟩
  obtain ⟨endpoint, found, equivalent⟩ := Control.Graph.projectFull_bisimilar_of_candidate
    (Async.plain_menu_candidate compiled) Local.observes_functional (Async.plain_reflects compiled) related
  refine ⟨endpoint.reify endpoint.start, ?_, ?_⟩
  · simp only [projectFull, built, found]
  · exact equivalent.trans endpoint.observe_functional (endpoint.reify_bisimilar endpoint.start).symm

end Mpst.Scoped.Global
