import Mpst.Scoped.Graph.Observable
import Mpst.Scoped.Async.Projection.Queue
import Mpst.Scoped.Async.Participation

namespace Mpst.Scoped.Async

open Mpst.Scoped.Control (Graph MenuMatches Node)
open Mpst.Scoped.Local (Alternative Head)

variable {n : Nat} {Label SortName : Type}

local notation "G" => Scoped.Global (Fin n) Label SortName 0
local notation "R" => State (Fin n) Label SortName 0
local notation "B" => Alternatives (Fin n) Label SortName 0
local notation "CG" => Graph (Channel (Fin n)) Label SortName

/-- The runtime term is the initial form of scoped syntax that exposes the
recorded head of this control state. -/
def SourceOf {size : Nat} (view : Fin size → G) (runtime : R) (state : Fin size) : Prop :=
  ∃ original, original.Exposes (view state) ∧ initial original = runtime

/-- The lexical views of a compiled graph match its visible rows. -/
def GraphViews (graph : CG) (view : Fin graph.size → G) : Prop :=
  ∀ state, (graph.head state).Matches (fun term target => term.Exposes (view target)) (view state)

theorem MenuMatches.from_initial {size : Nat} {view : Fin size → G}
    {offered : List (Alternative Label SortName (Fin size))} {source : Branches (Channel (Fin n)) Label SortName 0}
    (matched : MenuMatches (fun term state => term.Exposes (view state)) offered source) :
    MenuMatches (SourceOf view) offered (initialAlternatives source) := by
  induction matched with
  | nil => exact .nil
  | cons related _ ih => exact .cons ⟨_, related, rfl⟩ ih

theorem MenuMatches.at_alternative {Endpoint : Type} {related : R → Endpoint → Prop}
    {offered : List (Alternative Label SortName (Endpoint))} {source : B}
    (matched : MenuMatches related offered source)
    {alt : Alternative Label SortName (Endpoint)} (present : alt ∈ offered) :
    ∃ after index, At alt.label alt.sorts after index source ∧ related after alt.next := by
  induction matched with
  | nil => cases present
  | cons related _ ih =>
    rcases List.mem_cons.mp present with rfl | later
    · exact ⟨_, 0, .here, related⟩
    · obtain ⟨next, index, atBranch, relation⟩ := ih later
      exact ⟨next, index + 1, .there atBranch, relation⟩

theorem SourceOf.unfold {size : Nat} {view : Fin size → G} {state : Fin size}
    {body : State (Fin n) Label SortName 1} (represented : SourceOf view (.mu body) state) :
    SourceOf view body.unfold state := by
  obtain ⟨source, visible, initialized⟩ := represented
  cases source with
  | «end» => cases initialized
  | var => cases initialized
  | branch => cases initialized
  | mu original =>
    cases initialized
    cases visible with
    | unfold visible => exact ⟨original.unfold, visible, initial_unfold original⟩

theorem SourceOf.ready {graph : CG} {view : Fin graph.size → G} (compiled : GraphViews graph view)
    {state : Fin graph.size} {channel : Channel (Fin n)} {label : Label} {sorts : List SortName}
    {next : R} {rest : B}
    (represented : SourceOf view (.branch (.ready channel) label sorts next rest) state) :
    ∃ first offered distinct, graph.head state = .branch channel first offered distinct ∧
      MenuMatches (SourceOf view) (first :: offered) (.cons label sorts next rest) := by
  obtain ⟨source, visible, initialized⟩ := represented
  cases source with
  | «end» => cases initialized
  | var => cases initialized
  | mu => cases initialized
  | branch action firstLabel firstSorts first more =>
    cases initialized
    have nodeView := visible.unique Term.Exposes.branch
    have matched := compiled state
    rw [nodeView] at matched
    generalize graph.head state = node at matched ⊢
    cases matched with
    | branch enters alternatives =>
      exact ⟨_, _, _, rfl, MenuMatches.from_initial (.cons enters alternatives)⟩

theorem SourceOf.not_pending {size : Nat} {view : Fin size → G} {state : Fin size}
    {channel : Channel (Fin n)} {selected : Nat} {label : Label} {sorts : List SortName}
    {next : R} {rest : B} : ¬ SourceOf view (.branch (.pending channel selected) label sorts next rest) state := by
  rintro ⟨source, _, initialized⟩
  cases source <;> cases initialized

theorem SourceOf.of_view {size : Nat} {view : Fin size → G} {state : Fin size} {term : R}
    (represented : SourceOf view term state) (property : R → Prop)
    (unfolds : ∀ body : State (Fin n) Label SortName 1, property body.unfold → property (.mu body))
    (visible : property (initial (view state))) : property term := by
  obtain ⟨source, exposed, rfl⟩ := represented
  generalize view state = head at exposed visible
  induction exposed with
  | «end» | branch => exact visible
  | unfold _ ih =>
    apply unfolds
    rw [← initial_unfold]
    exact ih visible

theorem SourceOf.participates {graph : CG} {view : Fin graph.size → G} (compiled : GraphViews graph view)
    {role : Fin n} {state : Fin graph.size} {term : R}
    (reaches : graph.ReachesRole role state) (represented : SourceOf view term state) :
    Participates role term := by
  induction reaches generalizing term with
  | @here state involved =>
    apply represented.of_view (Participates role) (fun _ below => .unfold below)
    have matched := compiled state
    generalize graph.head state = node at matched involved
    generalize view state = syntaxHead at matched ⊢
    cases matched with
    | «end» => cases involved
    | branch => exact .ready involved
  | @later state alt available _ ih =>
    apply represented.of_view (Participates role) (fun _ below => .unfold below)
    have matched := compiled state
    generalize graph.head state = node at matched available
    generalize view state = syntaxHead at matched ⊢
    cases matched with
    | «end» => cases available
    | branch enters alternatives =>
      obtain ⟨_, _, selected, below⟩ :=
        MenuMatches.at_alternative (MenuMatches.from_initial (.cons enters alternatives)) available
      exact .underReady selected (ih below)

theorem MenuMatches.chosen_at {Endpoint : Type} {related : R → Endpoint → Prop}
    {offered : List (Alternative Label SortName (Endpoint))} {source : B}
    (matched : MenuMatches related offered source)
    {label : Label} {sorts : List SortName} {next : R} {index : Nat}
    (selected : At label sorts next index source) :
    ∃ target, ⟨label, sorts, target⟩ ∈ offered ∧ related next target := by
  induction matched generalizing index with
  | nil => cases selected
  | cons matched _ ih =>
    cases selected with
    | here => exact ⟨_, List.mem_cons_self, matched⟩
    | there atTail =>
      obtain ⟨target, present, relates⟩ := ih atTail
      exact ⟨target, List.mem_cons_of_mem _ present, relates⟩

theorem SourceOf.reaches {graph : CG} {view : Fin graph.size → G} (compiled : GraphViews graph view)
    {role : Fin n} {state : Fin graph.size} {term : R}
    (represented : SourceOf view term state) (participates : Participates role term) :
    graph.ReachesRole role state := by
  induction participates generalizing state with
  | ready involved =>
    obtain ⟨_, _, _, shown, _⟩ := represented.ready compiled
    apply Control.Graph.ReachesRole.here
    rw [shown]
    exact involved
  | pending _ => exact (represented.not_pending).elim
  | underReady branch _ ih =>
    obtain ⟨first, rest, _, shown, paired⟩ := represented.ready compiled
    obtain ⟨target, present, related⟩ := MenuMatches.chosen_at paired branch
    have offered : ∃ alt ∈ (graph.head state).alternatives, alt.next = target := by
      rw [shown]
      exact ⟨_, present, rfl⟩
    obtain ⟨_, inMenu, rfl⟩ := offered
    exact .later inMenu (ih related)
  | underPending _ _ _ => exact (represented.not_pending).elim
  | unfold _ ih => exact ih represented.unfold

theorem GraphViews.exposed_branch {graph : CG} {view : Fin graph.size → G} (compiled : GraphViews graph view)
    {state : Fin graph.size} {channel : Channel (Fin n)}
    {first : Alternative Label SortName (Fin graph.size)} {rest : List (Alternative Label SortName (Fin graph.size))}
    {unique : ((first :: rest).map Alternative.label).Nodup}
    (node : graph.head state = .branch channel first rest unique) :
    ∃ next tail, view state = .branch channel first.label first.sorts next tail ∧
      MenuMatches (SourceOf view) (first :: rest)
        (.cons first.label first.sorts (initial next) (initialAlternatives tail)) := by
  have source := compiled state
  rw [node] at source
  generalize view state = exposed at source ⊢
  cases source with
  | branch goes alternatives =>
    exact ⟨_, _, rfl, MenuMatches.from_initial (.cons goes alternatives)⟩

end Mpst.Scoped.Async
