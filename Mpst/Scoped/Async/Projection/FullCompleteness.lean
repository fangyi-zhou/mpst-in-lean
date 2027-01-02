import Mpst.Scoped.Async.Projection.FullInitial

namespace Mpst.Scoped.Async

open Local (Head Alternative Observe)
open Control (Graph MenuMatches Node)

variable {n : Nat} {Label SortName E : Type} {r : Fin n}
local notation "G" => Scoped.Global (Fin n) Label SortName 0
local notation "T" => State (Fin n) Label SortName 0
variable {graph : Graph (Channel (Fin n)) Label SortName}
  {views : Fin graph.size → Scoped.Global (Fin n) Label SortName 0} {i : Fin graph.size}
  {rel : State (Fin n) Label SortName 0 → E → Prop} {g : State (Fin n) Label SortName 0} {head : Head (Fin n) Label SortName E}

private def AtControl {size : Nat} (views : Fin size → G) (rel : T → E → Prop)
    (a : E) (i : Fin size) := ∃ g, SourceOf views g i ∧ rel g a

theorem CompatibleHead.inactive (ok : CompatibleHead r rel g head)
    (absent : ¬ Participates r g) : head = .end := by
  induction ok with
  | absent => rfl
  | unfold _ ih => exact ih (fun p => absent (.unfold p))
  | visible seen _ =>
    cases seen with
    | readySend eq => exact (absent (.ready (.inl eq))).elim
    | readyReceive eq => exact (absent (.ready (.inr eq))).elim
    | pendingReceive eq => exact (absent (.pending eq)).elim
  | readyHidden _ _ _ ih => exact ih .here (fun p => absent (.underReady .here p))
  | pendingHidden _ pos _ ih => exact ih (fun p => absent (.underPending pos p))

private theorem menu_at_control {first : Alternative Label SortName (Fin graph.size)} {rest}
    {l args g gs dir peer}
    (paired : MenuMatches (SourceOf views) (first :: rest) (.cons l args g gs))
    (covers : Head.Half (fun a g => rel g a) head (.choice dir peer ⟨l, args, g⟩ gs.alternatives)) :
    Head.Half (AtControl views rel) head (.choice dir peer first rest) := by
  obtain ⟨forth, back⟩ := paired.same_offers
  have same : Head.Half (SourceOf views)
      (.choice dir peer ⟨l, args, g⟩ gs.alternatives) (.choice dir peer first rest) := by
    cases dir
    · exact .send forth back
    · exact .receive back
  exact covers.trans same (fun a b => ⟨_, b, a⟩)

private theorem compatible_frontier (compiled : GraphViews graph views)
    (ok : CompatibleHead r rel g head) (source : SourceOf views g i) :
    ∃ menus, graph.ExposesFrontier r i menus ∧
      ∀ menu ∈ menus, Head.Half (AtControl views rel) head menu := by
  induction ok generalizing i with
  | absent off =>
    refine ⟨_, .absent (fun h => off (source.participates compiled h)), ?_⟩
    intro menu mem
    obtain rfl := List.mem_singleton.mp mem
    exact .end
  | unfold _ ih => exact ih source.unfold
  | pendingHidden => exact source.not_pending.elim
  | visible seen covers =>
    cases seen with
    | pendingReceive => exact source.not_pending.elim
    | readySend eq =>
      obtain ⟨_, _, _, row, paired⟩ := source.ready compiled
      refine ⟨_, .sender row eq, ?_⟩
      intro menu mem
      obtain rfl := List.mem_singleton.mp mem
      exact menu_at_control paired covers
    | readyReceive eq =>
      obtain ⟨_, _, _, row, paired⟩ := source.ready compiled
      refine ⟨_, .receiver row eq, ?_⟩
      intro menu mem
      obtain rfl := List.mem_singleton.mp mem
      exact menu_at_control paired covers
  | readyHidden src dst children ih =>
    rename_i visibleHead _
    obtain ⟨_, _, _, row, paired⟩ := source.ready compiled
    by_cases reaches : graph.ReachesRole r i
    · have hidden : ¬ (graph.head i).involves r := by
        rw [row]
        exact fun p => p.elim src dst
      have child (alt : {a // a ∈ (graph.head i).alternatives}) :
          ∃ menus, graph.ExposesFrontier r alt.val.next menus ∧
            ∀ menu ∈ menus, Head.Half (AtControl views rel) visibleHead menu := by
        obtain ⟨a, mem⟩ := alt
        rw [row] at mem
        obtain ⟨_, _, pos, linked⟩ := MenuMatches.at_alternative paired mem
        exact ih pos linked
      refine ⟨_, .hidden hidden reaches (fun a => (child a).choose)
        (fun a => (child a).choose_spec.1), ?_⟩
      intro menu mem
      obtain ⟨a, _, found⟩ := List.mem_flatMap.mp mem
      exact (child a).choose_spec.2 _ found
    · have eq := CompatibleHead.inactive (.readyHidden src dst children)
        (fun p => reaches (source.reaches compiled p))
      subst_vars
      refine ⟨_, .absent reaches, ?_⟩
      intro menu mem
      obtain rfl := List.mem_singleton.mp mem
      exact .end

private theorem candidate_of_compatible (compiled : GraphViews graph views)
    (observe : Observe (Fin n) Label SortName E) (role : Fin n) :
    graph.MenuCandidate role observe (AtControl views (Compatible observe role)) := by
  constructor
  · rintro _ _ ⟨_, source, ok⟩
    obtain ⟨_, _, _, head⟩ := ok.heads
    obtain ⟨_, frontier, _⟩ := compatible_frontier compiled head source
    exact frontier.ready graph role
  · rintro _ _ ⟨_, source, ok⟩
    obtain ⟨_, seen, unique, head⟩ := ok.heads
    obtain ⟨_, frontier, covers⟩ := compatible_frontier compiled head source
    refine ⟨_, seen, unique, ?_⟩
    intro menus actual
    cases frontier.unique graph role actual
    exact covers

/-- Every compatible observer lies below the executable full projection.
    Guardedness and distinct labels let the compiler build the source graph. -/
theorem Compatible.projectFull [DecidableEq Label] [DecidableEq SortName]
    {observe : Observe (Fin n) Label SortName E} {a : E} {protocol : G}
    (ok : Compatible observe r (initial protocol) a) (functional : observe.Functional)
    (guarded : protocol.guarded) (distinct : protocol.distinctLabels) :
    ∃ b, Global.projectFull r protocol = some b ∧ Local.HalfSub observe Local.observes a b := by
  obtain ⟨graph, code⟩ := Control.compile_accepts guarded distinct
  obtain ⟨views, root, viewsOk⟩ := Control.compile_respects_heads code
  have candidate := candidate_of_compatible (graph := graph) viewsOk observe r
  obtain ⟨endpoint, success, below⟩ := Control.Graph.projectFull_of_menu_candidate
    candidate functional (state := a) ⟨_, ⟨_, root, rfl⟩, ok⟩
  exact ⟨_, by simp [Global.projectFull, code, success],
    below.trans endpoint.observe_functional (endpoint.reify_half_equivalent endpoint.start).1⟩

end Mpst.Scoped.Async
