import Mpst.Scoped.Characteristic.Peer
import Mpst.Scoped.Syntax.LocalHead

namespace Mpst.Scoped.Global

variable {n : Nat} {Label SortName : Type}

local notation "L" => Scoped.Local (Fin n) Label SortName 0
local notation "A" => Communication (Fin n) Label SortName

/-- A communication as seen by one of its participants. -/
abbrev LocalAction (Role Label SortName : Type) := Direction × Role × Label × List SortName

def localStep (action : LocalAction (Fin n) Label SortName) (before after : L) : Prop :=
  Scoped.Local.Step action.1 action.2.1 action.2.2.1 action.2.2.2 before after

/-- A terminating local endpoint with one branch per action. -/
def linearEndpoint : List (LocalAction (Fin n) Label SortName) → L
  | [] => .end
  | (direction, peer, label, sorts) :: rest =>
    .branch (direction, peer) label sorts (linearEndpoint rest) .nil

theorem linearEndpoint_run (trace : List (LocalAction (Fin n) Label SortName)) :
    Run localStep trace (linearEndpoint trace) .end := by
  induction trace with
  | nil => exact .empty
  | cons action rest ih =>
    cases action
    exact .cons .selectHead ih

/-- A finite run of a linear endpoint follows a prefix of its stated actions. -/
theorem linearEndpoint_prefix {tested performed : List (LocalAction (Fin n) Label SortName)} {after : L}
    (run : Run localStep performed (linearEndpoint tested) after) : performed <+: tested := by
  induction tested generalizing performed after with
  | nil =>
    cases run with
    | empty => exact ⟨[], rfl⟩
    | cons first _ => cases first
  | cons selected rest ih =>
    obtain ⟨direction, peer, label, sorts⟩ := selected
    cases run with
    | empty => exact List.nil_prefix
    | cons first moves =>
      cases first with
      | selectHead =>
        obtain ⟨suffix, same⟩ := ih moves
        exact ⟨suffix, congrArg (_ :: ·) same⟩
      | selectTail selected => cases selected

def atRole (role : Fin n) (action : A) : Option (LocalAction (Fin n) Label SortName) :=
  if role = action.sender then some (.send, action.receiver, action.label, action.payloads)
  else if role = action.receiver then some (.receive, action.sender, action.label, action.payloads)
  else none

def traceAt (role : Fin n) (trace : List A) : List (LocalAction (Fin n) Label SortName) :=
  trace.filterMap (atRole role)

def roundTrace (hole : Fin n) (direction : Direction) (peer : Fin n) (distinct : hole ≠ peer)
    (label : Label) (sorts : List SortName) : List A :=
  characteristicAction hole direction peer distinct label sorts :: (relayRing hole peer).map (relayMessage label)

theorem relayLocal_run (role : Fin n) (channels : List (Channel (Fin n))) (label : Label) (next : L) :
    Run localStep (traceAt role (channels.map (relayMessage label))) (relayLocal role channels label next) next := by
  induction channels with
  | nil => exact .empty
  | cons channel rest ih =>
    by_cases sender : role = channel.sender
    · simp only [List.map_cons, traceAt, List.filterMap_cons, atRole, relayMessage, ite_eq_left sender,
        relayLocal]
      exact .cons .selectHead ih
    · by_cases receiver : role = channel.receiver
      · simp only [List.map_cons, traceAt, List.filterMap_cons, atRole, relayMessage,
          ite_eq_right sender, ite_eq_left receiver, relayLocal]
        exact .cons .selectHead ih
      · simp only [List.map_cons, traceAt, List.filterMap_cons, atRole, relayMessage,
          ite_eq_right sender, ite_eq_right receiver, relayLocal]
        exact ih

private theorem relay_trace_front {role : Fin n} {channels remaining : List (Channel (Fin n))}
    {direction : Direction} {peer : Fin n}
    (front : relayFront role channels = some ((direction, peer), remaining)) (label : Label) :
    traceAt role (channels.map (relayMessage (SortName := SortName) label)) =
      (direction, peer, label, []) :: traceAt role (remaining.map (relayMessage label)) := by
  induction channels with
  | nil => cases front
  | cons channel rest ih =>
    by_cases sender : role = channel.sender
    · simp only [relayFront, ite_eq_left sender, Option.some.injEq, Prod.mk.injEq] at front
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := front
      simp only [List.map_cons, traceAt, List.filterMap_cons, atRole, relayMessage, ite_eq_left sender]
    · by_cases receiver : role = channel.receiver
      · simp only [relayFront, ite_eq_right sender, ite_eq_left receiver, Option.some.injEq, Prod.mk.injEq] at front
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := front
        simp only [List.map_cons, traceAt, List.filterMap_cons, atRole, relayMessage,
          ite_eq_right sender, ite_eq_left receiver]
      · simp only [List.map_cons, traceAt, List.filterMap_cons, atRole, relayMessage,
          ite_eq_right sender, ite_eq_right receiver]
        exact ih (by simpa [relayFront, sender, receiver] using front)

private theorem relay_trace_hidden {role : Fin n} {channels : List (Channel (Fin n))}
    (outside : ∀ channel ∈ channels, role ≠ channel.sender ∧ role ≠ channel.receiver) (label : Label) :
    traceAt role (channels.map (relayMessage (SortName := SortName) label)) = [] := by
  induction channels with
  | nil => rfl
  | cons channel rest ih =>
    have here := outside channel List.mem_cons_self
    simp only [List.map_cons, traceAt, List.filterMap_cons, atRole, relayMessage,
      ite_eq_right here.1, ite_eq_right here.2]
    exact ih (fun later member => outside later (List.mem_cons_of_mem _ member))

private theorem active_at_hole {hole peer : Fin n} {direction : Direction} {distinct : hole ≠ peer}
    {label : Label} {sorts : List SortName} :
    atRole hole (characteristicAction hole direction peer distinct label sorts) =
      some (direction, peer, label, sorts) := by
  cases direction <;> simp [atRole, characteristicAction, characteristicChannel, distinct]

private theorem active_at_peer {hole peer : Fin n} {direction : Direction} {distinct : hole ≠ peer}
    {label : Label} {sorts : List SortName} :
    atRole peer (characteristicAction hole direction peer distinct label sorts) =
      some (opposite direction, hole, label, sorts) := by
  cases direction <;> simp [atRole, characteristicAction, characteristicChannel, opposite, distinct.symm]

private theorem passive_at_choice {hole role peer : Fin n} {direction : Direction} {distinct : hole ≠ peer}
    {label : Label} {sorts : List SortName} (notHole : role ≠ hole) (notPeer : role ≠ peer) :
    atRole role (characteristicAction hole direction peer distinct label sorts) = none := by
  cases direction <;> simp [atRole, characteristicAction, characteristicChannel, notHole, notPeer]

/-- The hole performs only the leading communication of the round. -/
theorem traceAt_round_hole {hole peer : Fin n} {direction : Direction} {distinct : hole ≠ peer}
    {label : Label} {sorts : List SortName} :
    traceAt hole (roundTrace hole direction peer distinct label sorts) = [(direction, peer, label, sorts)] := by
  have hidden : traceAt hole ((relayRing hole peer).map (relayMessage (SortName := SortName) label)) = [] :=
    relay_trace_hidden (fun _ member =>
      let away := relayRing_avoids distinct.symm member
      ⟨away.1.symm, away.2.symm⟩) label
  change ((characteristicAction hole direction peer distinct label sorts ::
    (relayRing hole peer).map (relayMessage label)).filterMap (atRole hole)) = _
  rw [List.filterMap_cons, active_at_hole]
  change (direction, peer, label, sorts) :: traceAt hole ((relayRing hole peer).map (relayMessage label)) = _
  rw [hidden]

private theorem trace_round_of_plan {hole role peer : Fin n} {direction : Direction}
    {distinct : hole ≠ peer} {label : Label} {sorts : List SortName}
    {guard : Direction × Fin n} {keep : Bool} {remaining : List (Channel (Fin n))}
    (planned : characteristicPeerChoice hole role peer direction = some (guard, keep, remaining)) :
    traceAt role (roundTrace hole direction peer distinct label sorts) =
      (guard.1, guard.2, label, characteristicPeerPayload keep sorts) ::
        traceAt role (remaining.map (relayMessage label)) := by
  by_cases atHole : role = hole
  · subst role
    simp only [characteristicPeerChoice] at planned
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := planned
    simp only [roundTrace, traceAt, List.filterMap_cons, active_at_hole, characteristicPeerPayload, ite_true]
  · by_cases active : role = peer
    · subst role
      simp only [characteristicPeerChoice, ite_eq_right atHole] at planned
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := planned
      simp only [roundTrace, traceAt, List.filterMap_cons, active_at_peer, characteristicPeerPayload, ite_true]
    · obtain ⟨sender, suffix, shown⟩ := relayRing_first_receive atHole active
      simp only [characteristicPeerChoice, ite_eq_right atHole, ite_eq_right active, shown, Option.map_some,
        Option.some.injEq, Prod.mk.injEq] at planned
      obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := planned
      have skip := passive_at_choice (distinct := distinct) (direction := direction)
        (label := label) (sorts := sorts) atHole active
      simpa only [roundTrace, traceAt, List.filterMap_cons, skip, characteristicPeerPayload, Bool.false_eq_true,
        ite_false] using relay_trace_front (SortName := SortName) shown label

/-- The complete characteristic communication trace of a linear endpoint. -/
def linearRounds (hole : Fin n) (trace : List (LocalAction (Fin n) Label SortName)) : List A :=
  trace.flatMap fun action => if different : hole ≠ action.2.1 then
    roundTrace hole action.1 action.2.1 different action.2.2.1 action.2.2.2 else []

private theorem relayLocal_linear (role : Fin n) (channels : List (Channel (Fin n))) (label : Label)
    (rest : List (LocalAction (Fin n) Label SortName)) :
    relayLocal role channels label (linearEndpoint rest) =
      linearEndpoint (traceAt role (channels.map (relayMessage label)) ++ rest) := by
  induction channels with
  | nil => rfl
  | cons channel channels ih =>
    by_cases sender : role = channel.sender
    · rw [relayLocal, ite_eq_left sender, ih]
      simp only [traceAt, List.map_cons, List.filterMap_cons, atRole, relayMessage,
        ite_eq_left sender, List.cons_append, linearEndpoint]
    · by_cases receiver : role = channel.receiver
      · rw [relayLocal, ite_eq_right sender, ite_eq_left receiver, ih]
        simp only [traceAt, List.map_cons, List.filterMap_cons, atRole, relayMessage,
          ite_eq_right sender, ite_eq_left receiver, List.cons_append, linearEndpoint]
      · simpa [relayLocal, traceAt, atRole, relayMessage, sender, receiver] using ih

/-- Projecting a finite linear tester gives a linear endpoint at every
peer, with the actions it observes in the complete characteristic trace. -/
theorem characteristicPeer_linear {hole role : Fin n} {tested : List (LocalAction (Fin n) Label SortName)}
    {endpoint : L} (distinct : ∀ action ∈ tested, hole ≠ action.2.1)
    (projected : characteristicPeer hole role (linearEndpoint tested) = some endpoint) :
    endpoint = linearEndpoint (traceAt role (linearRounds hole tested)) := by
  induction tested generalizing endpoint with
  | nil =>
    exact (Option.some.inj projected).symm
  | cons action rest ih =>
    obtain ⟨direction, peer, label, sorts⟩ := action
    have different := distinct _ List.mem_cons_self
    cases plan : characteristicPeerChoice hole role peer direction with
    | none => simp [linearEndpoint, characteristicPeer, plan] at projected
    | some planned =>
      obtain ⟨⟨dir, actor⟩, keep, remaining⟩ := planned
      cases next : characteristicPeer hole role (linearEndpoint rest) with
      | none => simp [linearEndpoint, characteristicPeer, plan, next] at projected
      | some residual =>
        simp [linearEndpoint, characteristicPeer, characteristicPeerAlternatives, plan, next] at projected
        subst endpoint
        have continues := ih (fun a present => distinct a (List.mem_cons_of_mem _ present)) next
        have first := trace_round_of_plan (distinct := different) (label := label) (sorts := sorts) plan
        have split : traceAt role (linearRounds hole ((direction, peer, label, sorts) :: rest)) =
            traceAt role (roundTrace hole direction peer different label sorts) ++
              traceAt role (linearRounds hole rest) := by
          simp only [linearRounds, List.flatMap_cons, dite_eq_left different, traceAt, List.filterMap_append]
        rw [split, first, continues, relayLocal_linear]
        rfl

private theorem characteristicPeerChoice_has_plan (hole role peer : Fin n) (direction : Direction) :
    ∃ plan, characteristicPeerChoice hole role peer direction = some plan := by
  by_cases atHole : role = hole
  · exact ⟨((direction, peer), true, relayRing hole peer), by
      simp only [characteristicPeerChoice, ite_eq_left atHole]⟩
  · by_cases active : role = peer
    · exact ⟨((opposite direction, hole), true, relayRing hole peer), by
        simp only [characteristicPeerChoice, ite_eq_right atHole, ite_eq_left active]⟩
    · obtain ⟨sender, suffix, shown⟩ := relayRing_first_receive atHole active
      exact ⟨((.receive, sender), false, suffix), by
        simp only [characteristicPeerChoice, ite_eq_right atHole, ite_eq_right active, shown, Option.map_some]⟩

local notation "Alts" => Branches (Direction × Fin n) Label SortName 0

private theorem projected_selection {hole role : Fin n} {keep : Bool}
    {remaining : List (Channel (Fin n))} {label : Label} {sorts : List SortName}
    {after : L} {rest endpoints : Alts}
    (selected : Branches.Selects label sorts after rest)
    (encoded : characteristicPeerAlternatives hole role keep remaining rest = some endpoints) :
    ∃ target, characteristicPeer hole role after = some target ∧
      Branches.Selects label (characteristicPeerPayload keep sorts) (relayLocal role remaining label target) endpoints := by
  induction selected generalizing endpoints with
  | here =>
    rename_i rest
    cases projected : characteristicPeer hole role after with
    | none => simp [characteristicPeerAlternatives, projected] at encoded
    | some target =>
      cases tail : characteristicPeerAlternatives hole role keep remaining rest with
      | none => simp [characteristicPeerAlternatives, projected, tail] at encoded
      | some alternatives =>
        simp [characteristicPeerAlternatives, projected, tail] at encoded
        subst endpoints
        exact ⟨target, rfl, .here⟩
  | there selected ih =>
    rename_i rest other payload first
    cases projected : characteristicPeer hole role first with
    | none => simp [characteristicPeerAlternatives, projected] at encoded
    | some endpoint =>
      cases tail : characteristicPeerAlternatives hole role keep remaining rest with
      | none => simp [characteristicPeerAlternatives, projected, tail] at encoded
      | some alternatives =>
        simp [characteristicPeerAlternatives, projected, tail] at encoded
        subst endpoints
        obtain ⟨target, built, chosen⟩ := ih tail
        exact ⟨target, built, .there chosen⟩

private theorem characteristicPeer_head_step {hole role peer : Fin n} {direction : Direction}
    {guard : Direction × Fin n} {keep : Bool} {remaining : List (Channel (Fin n))}
    {label : Label} {sorts : List SortName} {source after endpoint : L}
    (move : Scoped.Local.HeadStep direction peer label sorts source after)
    (projected : characteristicPeer hole role source = some endpoint)
    (plan : characteristicPeerChoice hole role peer direction = some (guard, keep, remaining)) :
    ∃ target, characteristicPeer hole role after = some target ∧
      Scoped.Local.Step guard.1 guard.2 label (characteristicPeerPayload keep sorts) endpoint
        (relayLocal role remaining label target) := by
  cases move with
  | @select next first payload before rest chose =>
    cases head : characteristicPeer hole role before with
    | none => simp [characteristicPeer, plan, head] at projected
    | some firstEndpoint =>
      cases tail : characteristicPeerAlternatives hole role keep remaining rest with
      | none => simp [characteristicPeer, plan, head, tail] at projected
      | some restEndpoints =>
        simp [characteristicPeer, plan, head, tail] at projected
        subst endpoint
        have all : characteristicPeerAlternatives hole role keep remaining (.cons first payload before rest) =
            some (.cons first (characteristicPeerPayload keep payload)
              (relayLocal role remaining first firstEndpoint) restEndpoints) := by
          simp [characteristicPeerAlternatives, head, tail]
        obtain ⟨target, targetProjection, selection⟩ := projected_selection chose all
        rcases guard with ⟨action, actor⟩
        exact ⟨target, targetProjection, Scoped.Local.HeadStep.step (.select selection)⟩

/-- The tester's selected branch gives its characteristic peer's first
action, followed by the remaining relay for that branch. -/
theorem characteristicPeer_choice_step {hole role peer : Fin n} {direction : Direction}
    {guard : Direction × Fin n} {keep : Bool} {remaining : List (Channel (Fin n))}
    {label : Label} {sorts : List SortName} {source after endpoint : L}
    (move : Scoped.Local.Step direction peer label sorts source after)
    (projected : characteristicPeer hole role source = some endpoint)
    (plan : characteristicPeerChoice hole role peer direction = some (guard, keep, remaining)) :
    ∃ target, characteristicPeer hole role after = some target ∧
      Scoped.Local.Step guard.1 guard.2 label (characteristicPeerPayload keep sorts) endpoint
        (relayLocal role remaining label target) := by
  obtain ⟨_, visible, action⟩ := move.exposes
  clear move
  induction visible generalizing endpoint with
  | «end» | branch => exact characteristicPeer_head_step action projected plan
  | @unfold _ body _ ih =>
    cases bodyProjection : characteristicPeer hole role body with
    | none => simp [characteristicPeer, bodyProjection] at projected
    | some inner =>
      simp [characteristicPeer, bodyProjection] at projected
      subst endpoint
      obtain ⟨target, targetProjection, first⟩ :=
        ih (characteristicPeer_unfold hole role bodyProjection) action
      exact ⟨target, targetProjection, .unfold first⟩

/-- The projection of an entire characteristic round consumes exactly the
expected actions at this role and leaves the projection of the original
local continuation. -/
theorem characteristicPeer_round {hole role peer : Fin n} {direction : Direction}
    {distinct : hole ≠ peer} {label : Label} {sorts : List SortName} {source after endpoint : L}
    (move : Scoped.Local.Step direction peer label sorts source after)
    (projected : characteristicPeer hole role source = some endpoint) :
    ∃ target, characteristicPeer hole role after = some target ∧
      Run localStep (traceAt role (roundTrace hole direction peer distinct label sorts)) endpoint target := by
  obtain ⟨⟨guard, keep, remaining⟩, plan⟩ := characteristicPeerChoice_has_plan hole role peer direction
  obtain ⟨target, targetProjection, first⟩ := characteristicPeer_choice_step move projected plan
  refine ⟨target, targetProjection, ?_⟩
  rw [trace_round_of_plan plan]
  exact .cons first (relayLocal_run role remaining label target)

end Mpst.Scoped.Global
