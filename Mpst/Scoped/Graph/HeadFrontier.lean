import Mpst.Scoped.Graph.Observable

namespace Mpst.Scoped.Control.Graph

variable {Role Label SortName : Type}
variable (graph : Graph (Channel Role) Label SortName) (role : Role)

local notation "S" => Fin graph.size
local notation "H" => Local.Head Role Label SortName (Fin graph.size)

private def HiddenEdge (next state : S) : Prop :=
  ¬ (graph.head state).involves role ∧ graph.ReachesRole role state ∧
    ∃ alternative ∈ (graph.head state).alternatives, alternative.next = next

private theorem HeadReady.accessible {state : S} (ready : graph.HeadReady role state) :
    Acc (graph.HiddenEdge role) state := by
  induction ready with
  | visible seen => exact ⟨_, fun _ edge => (edge.1 seen).elim⟩
  | absent off => exact ⟨_, fun _ edge => (off edge.2.1).elim⟩
  | hidden _ _ ih =>
    refine ⟨_, ?_⟩
    intro next edge
    obtain ⟨alternative, offered, rfl⟩ := edge.2.2
    exact ih alternative offered

private theorem HeadReady.underHidden {state next : S} (ready : graph.HeadReady role state)
    (edge : graph.HiddenEdge role next state) : graph.HeadReady role next := by
  cases ready with
  | visible seen => exact (edge.1 seen).elim
  | absent off => exact (off edge.2.1).elim
  | hidden _ children =>
    obtain ⟨alternative, offered, rfl⟩ := edge.2.2
    exact children alternative offered

/-- The nonempty collection of next visible menus of an endpoint. A hidden
choice contributes the menus of every branch, retaining their original targets. -/
inductive ExposesFrontier : S → List H → Prop where
  | absent {state} : ¬ graph.ReachesRole role state → ExposesFrontier state [.end]
  | sender {state channel first rest distinct} :
      graph.head state = .branch channel first rest distinct →
      role = channel.sender →
      ExposesFrontier state [.choice .send channel.receiver first rest]
  | receiver {state channel first rest distinct} :
      graph.head state = .branch channel first rest distinct →
      role = channel.receiver →
      ExposesFrontier state [.choice .receive channel.sender first rest]
  | hidden {state}
      (invisible : ¬ (graph.head state).involves role) (reachable : graph.ReachesRole role state)
      (resume : {alt // alt ∈ (graph.head state).alternatives} → List H)
      (children : ∀ alt, ExposesFrontier alt.val.next (resume alt)) :
      ExposesFrontier state ((graph.head state).alternatives.attach.flatMap resume)

theorem ExposesFrontier.nonempty {state : S} {heads : List H} (frontier : graph.ExposesFrontier role state heads) :
    heads ≠ [] := by
  induction frontier with
  | absent _ | sender _ _ | receiver _ _ => simp
  | @hidden state invisible reachable resume _ ih =>
    intro empty
    cases reachable with
    | here seen => exact invisible seen
    | later offered _ =>
      let alt : {a // a ∈ (graph.head state).alternatives} := ⟨_, offered⟩
      exact ih alt (List.flatMap_eq_nil_iff.mp empty alt (List.mem_attach _ alt))

private theorem involves_of_endpoint {state : S} {channel : Channel Role} {first rest distinct}
    (node : graph.head state = .branch channel first rest distinct)
    (endpoint : role = channel.sender ∨ role = channel.receiver) :
    (graph.head state).involves role := node ▸ endpoint

theorem ExposesFrontier.ready {state : S} {heads : List H}
    (frontier : graph.ExposesFrontier role state heads) : graph.HeadReady role state := by
  induction frontier with
  | absent off => exact .absent off
  | sender node sends => exact .visible (involves_of_endpoint graph role node (.inl sends))
  | receiver node receives => exact .visible (involves_of_endpoint graph role node (.inr receives))
  | hidden off _ _ _ ih => exact .hidden off (fun alt present => ih ⟨alt, present⟩)

theorem ExposesFrontier.distinct_labels {state : S} {heads : List H}
    (frontier : graph.ExposesFrontier role state heads) :
    ∀ head ∈ heads, (head.alternatives.map Local.Alternative.label).Nodup := by
  induction frontier with
  | absent _ =>
    intro head present
    obtain rfl := List.mem_singleton.mp present
    exact List.nodup_nil
  | @sender _ _ _ _ distinct _ _ | @receiver _ _ _ _ distinct _ _ =>
    intro head present
    obtain rfl := List.mem_singleton.mp present
    exact distinct
  | hidden _ _ _ _ ih =>
    intro head present
    obtain ⟨alt, _, found⟩ := List.mem_flatMap.mp present
    exact ih alt head found

theorem ExposesFrontier.unique {state : S} {first second : List H}
    (left : graph.ExposesFrontier role state first) (right : graph.ExposesFrontier role state second) :
    first = second := by
  induction left generalizing second with
  | absent off =>
    cases right with
    | absent _ => rfl
    | sender node sender => exact (off (.here (involves_of_endpoint graph role node (.inl sender)))).elim
    | receiver node receiver => exact (off (.here (involves_of_endpoint graph role node (.inr receiver)))).elim
    | hidden _ active _ _ => exact (off active).elim
  | @sender state channel first rest distinct node sends =>
    have involved := involves_of_endpoint graph role node (.inl sends)
    cases right with
    | absent off => exact (off (.here involved)).elim
    | sender other _ => cases node.symm.trans other; rfl
    | receiver other receives =>
      cases node.symm.trans other
      exact (channel.distinct (sends.symm.trans receives)).elim
    | hidden off _ _ _ => exact (off involved).elim
  | @receiver state channel first rest distinct node receives =>
    have involved := involves_of_endpoint graph role node (.inr receives)
    cases right with
    | absent off => exact (off (.here involved)).elim
    | sender other sends =>
      cases node.symm.trans other
      exact (channel.distinct (sends.symm.trans receives)).elim
    | receiver other _ => cases node.symm.trans other; rfl
    | hidden off _ _ _ => exact (off involved).elim
  | @hidden state off active _ _ ih =>
    cases right with
    | absent missing => exact (missing active).elim
    | sender node sends => exact (off (involves_of_endpoint graph role node (.inl sends))).elim
    | receiver node receives => exact (off (involves_of_endpoint graph role node (.inr receives))).elim
    | hidden _ _ _ children =>
      exact congrArg (fun resume => (graph.head state).alternatives.attach.flatMap resume)
        (funext fun alt => ih alt (children alt))

section Decide

variable [DecidableEq Role]

private abbrev ReadyState := {s : S // graph.HeadReady role s}

omit [DecidableEq Role] in
private theorem readyWellFounded :
    WellFounded (InvImage (graph.HiddenEdge role) (Subtype.val : ReadyState graph role → S)) :=
  ⟨fun s => InvImage.accessible Subtype.val (s.property.accessible graph role)⟩

private def frontierReady (absent : List S) (decidesAbsent : ∀ s, s ∈ absent ↔ ¬ graph.ReachesRole role s)
    (state : ReadyState graph role) : {heads : List H // graph.ExposesFrontier role state.val heads} :=
  (readyWellFounded graph role).fix
    (C := fun state => {heads : List H // graph.ExposesFrontier role state.val heads})
    (fun state recurse =>
      if missing : state.val ∈ absent then
        ⟨[.end], .absent ((decidesAbsent _).mp missing)⟩
      else
        let reachable : graph.ReachesRole role state.val :=
          Classical.byContradiction (fun off => missing ((decidesAbsent _).mpr off))
        match headEq : graph.head state.val with
        | .end => False.elim (by
            cases reachable with
            | here seen => simp [headEq, Node.involves] at seen
            | later offered _ => simp [headEq, Node.alternatives] at offered)
        | .branch channel first rest _ =>
          if sender : role = channel.sender then
            ⟨[.choice .send channel.receiver first rest], .sender headEq sender⟩
          else if receiver : role = channel.receiver then
            ⟨[.choice .receive channel.sender first rest], .receiver headEq receiver⟩
          else
            let invisible : ¬ (graph.head state.val).involves role := by
              simp [headEq, Node.involves, sender, receiver]
            let branch (alt : {alt // alt ∈ (graph.head state.val).alternatives}) :=
              let step : graph.HiddenEdge role alt.val.next state.val :=
                ⟨invisible, reachable, alt.val, alt.property, rfl⟩
              recurse ⟨alt.val.next, state.property.underHidden graph role step⟩ step
            let resume := fun alt => (branch alt).val
            ⟨(graph.head state.val).alternatives.attach.flatMap resume,
              .hidden invisible reachable resume (fun alt => (branch alt).property)⟩)
    state

private def checkedFrontier : (state : S) → Option {heads : List H // graph.ExposesFrontier role state heads} :=
  let absent := graph.absentStates role
  let blocked := graph.blockedStates role
  fun state =>
    if delayed : state ∈ blocked then none else
      let ready : graph.HeadReady role state :=
        Classical.byContradiction (fun notReady => delayed ((graph.mem_blockedStates role).mpr notReady))
      some (frontierReady graph role absent (fun _ => graph.mem_absentStates role) ⟨state, ready⟩)

/-- Enumerate the next visible menus through hidden choices. A blocked state
has no finite frontier. Compute the checks once when projecting a role. -/
def frontiers : S → Option (List H) :=
  let checked := checkedFrontier graph role
  fun state => (checked state).map Subtype.val

theorem frontiers_sound {state : S} {heads : List H} (found : graph.frontiers role state = some heads) :
    graph.ExposesFrontier role state heads := by
  unfold frontiers at found
  obtain ⟨checked, _, same⟩ := Option.map_eq_some_iff.mp found
  exact same ▸ checked.property

theorem frontiers_isSome_iff {state : S} : (graph.frontiers role state).isSome ↔ graph.HeadReady role state := by
  unfold frontiers checkedFrontier
  dsimp only
  by_cases delayed : state ∈ graph.blockedStates role
  · simp [delayed, (graph.mem_blockedStates role).mp delayed]
  · have ready : graph.HeadReady role state :=
      Classical.byContradiction (fun notReady => delayed ((graph.mem_blockedStates role).mpr notReady))
    simp [delayed, ready]

theorem frontiers_iff {state : S} {heads : List H} :
    graph.frontiers role state = some heads ↔ graph.ExposesFrontier role state heads := by
  constructor
  · exact frontiers_sound graph role
  · intro frontier
    obtain ⟨found, returned⟩ := Option.isSome_iff_exists.mp ((graph.frontiers_isSome_iff role).mpr frontier.ready)
    have same := (graph.frontiers_sound role returned).unique graph role frontier
    exact same ▸ returned

end Decide
end Mpst.Scoped.Control.Graph
