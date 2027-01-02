import Mpst.Scoped.Characteristic.Peer
import Mpst.Scoped.Async.Projection.Half
import Mpst.Scoped.Subtyping.SyncRefutation

namespace Mpst.Scoped.Global

open Async (At CompatibleHead)
open Scoped.Local (Alternative Head)

variable {n : Nat} {Label SortName : Type}

local notation "L" => Scoped.Local (Fin n) Label SortName 0
local notation "G" => Scoped.Global (Fin n) Label SortName 0
local notation "S" => Async.State (Fin n) Label SortName 0
local notation "H" => Head (Fin n) Label SortName

private theorem relay_hidden_step {role : Fin n} {related : S → L → Prop}
    {channel : Channel (Fin n)} {channels : List (Channel (Fin n))}
    {label : Label} {global : G} {head : H L}
    (outsideSender : role ≠ channel.sender) (outsideReceiver : role ≠ channel.receiver)
    (tail : CompatibleHead role related (Async.initial (relay channels label global)) head) :
    CompatibleHead role related (Async.initial (relay (channel :: channels) label global)) head := by
  apply CompatibleHead.readyHidden outsideSender outsideReceiver
  intro _ _ _ _ picked
  cases picked with
  | here => exact tail
  | there absent => cases absent

/-- Expose the first visible relay under any preceding hidden notifications. -/
private theorem relay_front_covers {role : Fin n} {related : S → L → Prop}
    {channels remaining : List (Channel (Fin n))} {direction : Direction} {peer : Fin n}
    {label : Label} {global : G} {head : H L}
    (front : relayFront role channels = some ((direction, peer), remaining))
    (outside : Head.Half (fun localType state => related state localType) head
      (.choice direction peer ⟨label, [], Async.initial (relay remaining label global)⟩ [])) :
    CompatibleHead role related (Async.initial (relay channels label global)) head := by
  induction channels with
  | nil => cases front
  | cons channel rest ih =>
    by_cases sender : role = channel.sender
    · simp only [relayFront, ite_eq_left sender, Option.some.injEq, Prod.mk.injEq] at front
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := front
      exact .visible (.readySend sender) outside
    · by_cases receiver : role = channel.receiver
      · simp only [relayFront, ite_eq_right sender, ite_eq_left receiver, Option.some.injEq, Prod.mk.injEq] at front
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := front
        exact .visible (.readyReceive receiver) outside
      · exact relay_hidden_step sender receiver (ih (by simpa [relayFront, sender, receiver] using front))

private theorem relay_hidden_covers {role : Fin n} {related : S → L → Prop}
    {channels : List (Channel (Fin n))} {label : Label} {global : G} {head : H L}
    (front : relayFront role channels = none)
    (continuation : CompatibleHead role related (Async.initial global) head) :
    CompatibleHead role related (Async.initial (relay channels label global)) head := by
  induction channels with
  | nil => exact continuation
  | cons channel rest ih =>
    by_cases sender : role = channel.sender
    · simp [relayFront, sender] at front
    · by_cases receiver : role = channel.receiver
      · simp only [relayFront, ite_eq_right sender, ite_eq_left receiver] at front
        cases front
      · exact relay_hidden_step sender receiver (ih (by simpa [relayFront, sender, receiver] using front))

private theorem relayLocal_no_front {role : Fin n} {channels : List (Channel (Fin n))}
    (front : relayFront role channels = none) (label : Label) (next : L) :
    relayLocal role channels label next = next := by
  induction channels with
  | nil => rfl
  | cons channel rest ih =>
    by_cases sender : role = channel.sender
    · simp [relayFront, sender] at front
    · by_cases receiver : role = channel.receiver
      · simp only [relayFront, ite_eq_right sender, ite_eq_left receiver] at front
        cases front
      · rw [relayLocal, ite_eq_right sender, ite_eq_right receiver]
        exact ih (by simpa [relayFront, sender, receiver] using front)

local notation "LA" => Branches (Direction × Fin n) Label SortName 0
local notation "GA" => Branches (Channel (Fin n)) Label SortName 0

private inductive MenuPairs (hole role : Fin n) (keep : Bool)
    (ring remaining : List (Channel (Fin n))) : LA → GA → LA → Prop where
  | nil : MenuPairs hole role keep ring remaining .nil .nil .nil
  | cons : characteristic hole source = some global →
      characteristicPeer hole role source = some endpoint →
      MenuPairs hole role keep ring remaining sources globals endpoints →
      MenuPairs hole role keep ring remaining
        (.cons label sorts source sources)
        (.cons label sorts (relay ring label global) globals)
        (.cons label (characteristicPeerPayload keep sorts) (relayLocal role remaining label endpoint) endpoints)

private theorem menuPairs_of_encoding {hole role : Fin n} {keep : Bool}
    {ring remaining : List (Channel (Fin n))}
    : ∀ (sources : LA) {globals : GA} {endpoints : LA},
    characteristicAlternatives hole ring sources = some globals →
    characteristicPeerAlternatives hole role keep remaining sources = some endpoints →
      MenuPairs hole role keep ring remaining sources globals endpoints
  | .nil, globals, endpoints, encoded, projected => by
    simp [characteristicAlternatives] at encoded
    simp [characteristicPeerAlternatives] at projected
    subst globals
    subst endpoints
    exact .nil
  | .cons _ _ first rest, globals, endpoints, encoded, projected => by
    cases gHead : characteristic hole first with
    | none => simp [characteristicAlternatives, gHead] at encoded
    | some global =>
      cases gTail : characteristicAlternatives hole ring rest with
      | none => simp [characteristicAlternatives, gHead, gTail] at encoded
      | some globalRest =>
        cases eHead : characteristicPeer hole role first with
        | none => simp [characteristicPeerAlternatives, eHead] at projected
        | some endpoint =>
          cases eTail : characteristicPeerAlternatives hole role keep remaining rest with
          | none => simp [characteristicPeerAlternatives, eHead, eTail] at projected
          | some endpointRest =>
            simp [characteristicAlternatives, gHead, gTail] at encoded
            simp [characteristicPeerAlternatives, eHead, eTail] at projected
            subst globals
            subst endpoints
            exact .cons gHead eHead (menuPairs_of_encoding rest gTail eTail)

private structure MenuEntry (n : Nat) (Label SortName : Type) where
  label : Label
  sorts : List SortName
  source : Scoped.Local (Fin n) Label SortName 0
  global : Scoped.Global (Fin n) Label SortName 0
  endpoint : Scoped.Local (Fin n) Label SortName 0

private def MenuEntry.sourceAlt (entry : MenuEntry n Label SortName) : Alternative Label SortName L :=
  ⟨entry.label, entry.sorts, entry.source⟩

private def MenuEntry.globalAlt (ring : List (Channel (Fin n))) (entry : MenuEntry n Label SortName) :
    Alternative Label SortName S :=
  ⟨entry.label, entry.sorts, Async.initial (relay ring entry.label entry.global)⟩

private def MenuEntry.endpointAlt (role : Fin n) (keep : Bool) (remaining : List (Channel (Fin n)))
    (entry : MenuEntry n Label SortName) : Alternative Label SortName L :=
  ⟨entry.label, characteristicPeerPayload keep entry.sorts,
    relayLocal role remaining entry.label entry.endpoint⟩

private theorem MenuPairs.entries {hole role : Fin n} {keep : Bool}
    {ring remaining : List (Channel (Fin n))} {source : LA} {global : GA} {endpoint : LA}
    (paired : MenuPairs hole role keep ring remaining source global endpoint) :
    ∃ entries : List (MenuEntry n Label SortName),
      source.alternatives = entries.map MenuEntry.sourceAlt ∧
      (Async.initialAlternatives global).alternatives = entries.map (MenuEntry.globalAlt ring) ∧
      endpoint.alternatives = entries.map (MenuEntry.endpointAlt role keep remaining) ∧
      ∀ entry ∈ entries, characteristic hole entry.source = some entry.global ∧
        characteristicPeer hole role entry.source = some entry.endpoint := by
  induction paired with
  | nil => exact ⟨[], rfl, rfl, rfl, fun _ impossible => (List.not_mem_nil impossible).elim⟩
  | @cons source global endpoint sources globals endpoints label sorts encoded projected _ ih =>
    obtain ⟨entries, sourceAlts, globalAlts, endpointAlts, related⟩ := ih
    let entry : MenuEntry n Label SortName := ⟨label, sorts, source, global, endpoint⟩
    refine ⟨entry :: entries, ?_, ?_, ?_, ?_⟩
    · simp [Branches.alternatives, sourceAlts, MenuEntry.sourceAlt, entry]
    · simp [Async.initialAlternatives, Branches.alternatives, globalAlts, MenuEntry.globalAlt, entry]
    · simp [Branches.alternatives, endpointAlts, MenuEntry.endpointAlt, entry]
    · intro other present
      rcases List.mem_cons.mp present with rfl | later
      · exact ⟨encoded, projected⟩
      · exact related other later

/-- A context endpoint is at the start of a characteristic round, or is
finishing its visible part of a relay for one selected branch. -/
private inductive PeerRelated (hole role : Fin n) (valid : L → Prop) : S → L → Prop where
  | root : valid source → characteristic hole source = some global →
      characteristicPeer hole role source = some endpoint →
      PeerRelated hole role valid (Async.initial global) endpoint
  | relay : valid source → characteristic hole source = some global →
      characteristicPeer hole role source = some endpoint →
      PeerRelated hole role valid
        (Async.initial (Mpst.Scoped.Global.relay channels label global)) (relayLocal role channels label endpoint)

private theorem MenuEntry.related {hole role : Fin n} {valid : L → Prop}
    {entry : MenuEntry n Label SortName}
    (accepted : valid entry.source)
    (encoded : characteristic hole entry.source = some entry.global)
    (projected : characteristicPeer hole role entry.source = some entry.endpoint)
    (channels : List (Channel (Fin n))) :
    PeerRelated hole role valid
      (Async.initial (relay channels entry.label entry.global))
      (relayLocal role channels entry.label entry.endpoint) :=
  .relay accepted encoded projected

private theorem regular_menu_covers {hole role peer : Fin n} {valid : L → Prop}
    {direction : Direction} {ring : List (Channel (Fin n))}
    {entries : List (MenuEntry n Label SortName)}
    {first : Alternative Label SortName L} {rest : List (Alternative Label SortName L)}
    {globalFirst : Alternative Label SortName S} {globalRest : List (Alternative Label SortName S)}
    (localAlts : first :: rest = entries.map (MenuEntry.endpointAlt role true ring))
    (globalAlts : globalFirst :: globalRest = entries.map (MenuEntry.globalAlt ring))
    (related : ∀ entry ∈ entries, valid entry.source ∧
      characteristic hole entry.source = some entry.global ∧ characteristicPeer hole role entry.source = some entry.endpoint) :
    Head.Half (fun endpoint state => PeerRelated hole role valid state endpoint)
      (.choice direction peer first rest) (.choice direction peer globalFirst globalRest) := by
  have outgoing : Scoped.Local.Includes (fun endpoint state => PeerRelated hole role valid state endpoint)
      (first :: rest) (globalFirst :: globalRest) := by
    rw [localAlts, globalAlts]
    intro alt position
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp position
    obtain ⟨accepted, encoded, projected⟩ := related entry member
    exact ⟨_, List.mem_map_of_mem member, rfl, rfl, entry.related accepted encoded projected ring⟩
  have incoming : Scoped.Local.Includes (PeerRelated hole role valid) (globalFirst :: globalRest) (first :: rest) := by
    rw [localAlts, globalAlts]
    intro alt position
    obtain ⟨entry, member, rfl⟩ := List.mem_map.mp position
    obtain ⟨accepted, encoded, projected⟩ := related entry member
    exact ⟨_, List.mem_map_of_mem member, rfl, rfl, entry.related accepted encoded projected ring⟩
  cases direction
  · exact .send outgoing incoming
  · exact .receive incoming

private theorem waiting_menu_covers {hole role active peer : Fin n} {valid : L → Prop}
    {channel : Channel (Fin n)} {label : Label} {sorts : List SortName} {globalFirst : S}
    {globalRest : Async.Alternatives (Fin n) Label SortName 0}
    {first : Alternative Label SortName L} {rest : List (Alternative Label SortName L)}
    {remaining : List (Channel (Fin n))} {entries : List (MenuEntry n Label SortName)}
    (notSender : role ≠ channel.sender) (notReceiver : role ≠ channel.receiver)
    (front : relayFront role (relayRing hole active) = some ((.receive, peer), remaining))
    (localAlts : first :: rest = entries.map (MenuEntry.endpointAlt role false remaining))
    (globalAlts : ⟨label, sorts, globalFirst⟩ :: globalRest.alternatives =
      entries.map (MenuEntry.globalAlt (relayRing hole active)))
    (related : ∀ entry ∈ entries, valid entry.source ∧
      characteristic hole entry.source = some entry.global ∧ characteristicPeer hole role entry.source = some entry.endpoint) :
    CompatibleHead role (PeerRelated hole role valid) (.branch (.ready channel) label sorts globalFirst globalRest)
      (.choice .receive peer first rest) := by
  apply CompatibleHead.readyHidden notSender notReceiver
  intro picked payload successor index chosen
  have member := chosen.alternative_mem
  simp only [Branches.alternatives, globalAlts] at member
  obtain ⟨entry, present, same⟩ := List.mem_map.mp member
  obtain ⟨accepted, encoded, projected⟩ := related entry present
  have continuation := congrArg Alternative.next same
  change Async.initial (relay (relayRing hole active) entry.label entry.global) = successor at continuation
  subst successor
  apply relay_front_covers front
  apply Head.Half.receive
  intro alt offered
  rcases List.mem_cons.mp offered with rfl | impossible
  · exact ⟨_, localAlts.symm ▸ List.mem_map_of_mem present, rfl, rfl,
      entry.related accepted encoded projected remaining⟩
  · exact (List.not_mem_nil impossible).elim

private theorem characteristic_branch_heads {hole role peer : Fin n} {direction : Direction}
    {valid : L → Prop} {label : Label} {sorts : List SortName} {first endpoint : L}
    {rest : LA} {global : G}
    (encoded : characteristic hole (.branch (direction, peer) label sorts first rest) = some global)
    (projected : characteristicPeer hole role (.branch (direction, peer) label sorts first rest) = some endpoint)
    (unique : ((.cons label sorts first rest : LA).alternatives.map Alternative.label).Nodup)
    (children : ∀ alt ∈ (.cons label sorts first rest : LA).alternatives, valid alt.next) :
    ∃ head, Scoped.Local.observes endpoint head ∧ (head.alternatives.map Alternative.label).Nodup ∧
      CompatibleHead role (PeerRelated hole role valid) (Async.initial global) head := by
  by_cases distinct : hole ≠ peer
  · cases gHead : characteristic hole first with
    | none => simp [characteristic, distinct, gHead] at encoded
    | some gFirst =>
      cases gTail : characteristicAlternatives hole (relayRing hole peer) rest with
      | none => simp [characteristic, distinct, gHead, gTail] at encoded
      | some gRest =>
        cases planned : characteristicPeerChoice hole role peer direction with
        | none => simp [characteristicPeer, planned] at projected
        | some plan =>
          obtain ⟨guard, keep, remaining⟩ := plan
          cases pHead : characteristicPeer hole role first with
          | none => simp [characteristicPeer, planned, pHead] at projected
          | some pFirst =>
            cases pTail : characteristicPeerAlternatives hole role keep remaining rest with
            | none => simp [characteristicPeer, planned, pHead, pTail] at projected
            | some pRest =>
              simp [characteristic, distinct, gHead, gTail] at encoded
              simp [characteristicPeer, planned, pHead, pTail] at projected
              subst global
              subst endpoint
              let pairs : MenuPairs hole role keep (relayRing hole peer) remaining
                  (.cons label sorts first rest)
                  (.cons label sorts (relay (relayRing hole peer) label gFirst) gRest)
                  (.cons label (characteristicPeerPayload keep sorts) (relayLocal role remaining label pFirst) pRest) :=
                .cons gHead pHead (menuPairs_of_encoding rest gTail pTail)
              obtain ⟨entries, sourceMenu, globalAlts, localAlts, aligned⟩ := pairs.entries
              have all (entry : MenuEntry n Label SortName) (member : entry ∈ entries) :
                  valid entry.source ∧ characteristic hole entry.source = some entry.global ∧
                    characteristicPeer hole role entry.source = some entry.endpoint := by
                have present := List.mem_map_of_mem (f := MenuEntry.sourceAlt) member
                rw [← sourceMenu] at present
                exact ⟨children _ present, aligned entry member⟩
              let localFirst : Alternative Label SortName L :=
                ⟨label, characteristicPeerPayload keep sorts, relayLocal role remaining label pFirst⟩
              let globalFirst : Alternative Label SortName S :=
                ⟨label, sorts, Async.initial (relay (relayRing hole peer) label gFirst)⟩
              let head : H L := .choice guard.1 guard.2 localFirst pRest.alternatives
              change localFirst :: pRest.alternatives = _ at localAlts
              change globalFirst :: (Async.initialAlternatives gRest).alternatives = _ at globalAlts
              have localLabels : head.alternatives.map Alternative.label =
                  (.cons label sorts first rest : LA).alternatives.map Alternative.label := by
                change (localFirst :: pRest.alternatives).map Alternative.label = _
                rw [localAlts, sourceMenu, List.map_map, List.map_map]
                rfl
              have viewed : Scoped.Local.observes
                  (.branch guard label (characteristicPeerPayload keep sorts)
                    (relayLocal role remaining label pFirst) pRest) head := by
                rcases guard with ⟨dir, other⟩
                exact ⟨_, .branch, rfl⟩
              refine ⟨head, viewed, localLabels.symm ▸ unique, ?_⟩
              by_cases atHole : role = hole
              · subst role
                simp only [characteristicPeerChoice] at planned
                obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := planned
                cases direction
                · exact .visible (.readySend rfl) (regular_menu_covers localAlts globalAlts all)
                · exact .visible (.readyReceive rfl) (regular_menu_covers localAlts globalAlts all)
              · by_cases active : role = peer
                · simp only [characteristicPeerChoice, ite_eq_right atHole, ite_eq_left active,
                    Option.some.injEq, Prod.mk.injEq] at planned
                  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := planned
                  cases direction
                  · exact .visible (.readyReceive active) (regular_menu_covers localAlts globalAlts all)
                  · exact .visible (.readySend active) (regular_menu_covers localAlts globalAlts all)
                · obtain ⟨sender, suffix, front⟩ := relayRing_first_receive atHole active
                  simp only [characteristicPeerChoice, ite_eq_right atHole, ite_eq_right active, front,
                    Option.map_some, Option.some.injEq, Prod.mk.injEq] at planned
                  obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := planned
                  cases direction
                  · exact waiting_menu_covers atHole active front localAlts globalAlts all
                  · exact waiting_menu_covers active atHole front localAlts globalAlts all
  · simp [characteristic, distinct] at encoded

private theorem characteristic_root_head {hole role : Fin n} {valid : L → Prop}
    {source exposed endpoint : L} {global : G} {head : H L}
    (visible : Scoped.Local.Exposes source exposed)
    (view : Scoped.Local.headView exposed = some head)
    (unique : (head.alternatives.map Alternative.label).Nodup)
    (children : ∀ alt ∈ head.alternatives, valid alt.next)
    (encoded : characteristic hole source = some global)
    (projected : characteristicPeer hole role source = some endpoint) :
    ∃ result, Scoped.Local.observes endpoint result ∧ (result.alternatives.map Alternative.label).Nodup ∧
      CompatibleHead role (PeerRelated hole role valid) (Async.initial global) result := by
  induction visible generalizing global endpoint with
  | «end» =>
    simp [characteristic] at encoded
    simp [characteristicPeer] at projected
    subst global
    subst endpoint
    exact ⟨.end, ⟨_, .end, rfl⟩, List.nodup_nil, .absent (fun live => by cases live)⟩
  | @branch guard label sorts first rest =>
    obtain ⟨direction, peer⟩ := guard
    cases view
    exact characteristic_branch_heads encoded projected unique children
  | @unfold _ body _ ih =>
    cases built : characteristic hole body with
    | none => simp [characteristic, built] at encoded
    | some globalBody =>
      cases pBody : characteristicPeer hole role body with
      | none => simp [characteristicPeer, pBody] at projected
      | some endpointBody =>
        simp [characteristic, built] at encoded
        simp [characteristicPeer, pBody] at projected
        subst global
        subst endpoint
        obtain ⟨result, ⟨_, visible, view⟩, unique, covered⟩ :=
          ih view (characteristic_unfold hole built) (characteristicPeer_unfold hole role pBody)
        exact ⟨result, ⟨_, .unfold visible, view⟩, unique,
          .unfold (Async.initial_unfold globalBody ▸ covered)⟩

private theorem single_relay_covers {hole role peer : Fin n} {valid : L → Prop}
    {direction : Direction} {state : S} {endpoint : L} {label : Label}
    (related : PeerRelated hole role valid state endpoint) :
    Head.Half (SortName := SortName) (fun endpoint state => PeerRelated hole role valid state endpoint)
      (.choice direction peer ⟨label, [], endpoint⟩ []) (.choice direction peer ⟨label, [], state⟩ []) := by
  have send : Scoped.Local.Includes (SortName := SortName) (fun endpoint state => PeerRelated hole role valid state endpoint)
      [⟨label, [], endpoint⟩] [⟨label, [], state⟩] := by
    intro _ here
    obtain rfl := List.mem_singleton.mp here
    exact ⟨_, List.mem_cons_self, rfl, rfl, related⟩
  have receive : Scoped.Local.Includes (SortName := SortName) (PeerRelated hole role valid)
      [⟨label, [], state⟩] [⟨label, [], endpoint⟩] := by
    intro _ here
    obtain rfl := List.mem_singleton.mp here
    exact ⟨_, List.mem_cons_self, rfl, rfl, related⟩
  cases direction
  · exact .send send receive
  · exact .receive receive

private theorem peer_related_heads {hole role : Fin n} {valid : L → Prop}
    (progress : ∀ source, valid source →
      ∃ head, Scoped.Local.observes source head ∧ (head.alternatives.map Alternative.label).Nodup ∧
        ∀ alt ∈ head.alternatives, valid alt.next)
    {state : S} {endpoint : L} (related : PeerRelated hole role valid state endpoint) :
    ∃ head, Scoped.Local.observes endpoint head ∧ (head.alternatives.map Alternative.label).Nodup ∧
      CompatibleHead role (PeerRelated hole role valid) state head := by
  cases related with
  | root ready encoded projected =>
    obtain ⟨_, ⟨_, visible, view⟩, unique, children⟩ := progress _ ready
    exact characteristic_root_head visible view unique children encoded projected
  | @relay source global endpoint channels label ready encoded projected =>
    cases front : relayFront role channels with
    | none =>
      obtain ⟨_, ⟨_, visible, view⟩, unique, children⟩ := progress _ ready
      obtain ⟨head, observed, distinct, covered⟩ :=
        characteristic_root_head visible view unique children encoded projected
      rw [relayLocal_no_front front]
      exact ⟨head, observed, distinct, relay_hidden_covers front covered⟩
    | some plan =>
      obtain ⟨⟨direction, peer⟩, remaining⟩ := plan
      have next : PeerRelated hole role valid (Async.initial (relay remaining label global))
          (relayLocal role remaining label endpoint) := .relay ready encoded projected
      rw [relayLocal_front front]
      refine ⟨.choice direction peer ⟨label, [], relayLocal role remaining label endpoint⟩ [],
        ⟨_, .branch, rfl⟩, by simp [Head.alternatives], ?_⟩
      exact relay_front_covers front (single_relay_covers next)

/-- Characteristic peer projections realize the relay protocol, including
the union of notification labels at peers that wait for the choice. -/
theorem characteristicPeer_async_of_invariant {hole role : Fin n} {valid : L → Prop}
    (progress : ∀ source, valid source →
      ∃ head, Scoped.Local.observes source head ∧ (head.alternatives.map Alternative.label).Nodup ∧
        ∀ alt ∈ head.alternatives, valid alt.next)
    {source endpoint : L} {global : G} (ready : valid source)
    (encoded : characteristic hole source = some global)
    (projected : characteristicPeer hole role source = some endpoint) :
    Async.HalfProjects role (Async.initial global) endpoint := by
  apply Async.Compatible.coinduct Scoped.Local.observes role (PeerRelated hole role valid)
    ?_ _ _ (.root ready encoded projected)
  intro _ _ related
  exact peer_related_heads progress related

/-- A validated local type and its characteristic global encoding yield
compatible projections for every role, with the hole's type recovered exactly. -/
theorem characteristic_configuration [DecidableEq Label] {hole : Fin n} {source : L} {global : G}
    (encoded : characteristic hole source = some global)
    (guarded : source.guarded) (distinct : source.distinctLabels) :
    ∃ endpoints : Async.Endpoints n Label SortName,
      endpoints hole = source ∧
      (∀ role, characteristicEndpoint hole role source = some (endpoints role)) ∧
      Async.HalfProjectsConfiguration (Async.initial global) (.initial endpoints) := by
  classical
  let ends : Async.Endpoints n Label SortName := fun role =>
    Classical.choose (characteristicEndpoint_defined (role := role) encoded)
  have projected (role : Fin n) : characteristicEndpoint hole role source = some (ends role) :=
    Classical.choose_spec (characteristicEndpoint_defined (role := role) encoded)
  have same : ends hole = source := by
    have atHole := projected hole
    simpa [characteristicEndpoint, eq_comm] using atHole
  obtain ⟨_, initial, observations⟩ := Scoped.Local.validated_observations guarded distinct
  refine ⟨ends, same, projected, ?_, Async.initial_projects_queues global⟩
  intro role
  apply characteristicPeer_async_of_invariant observations initial encoded
  rw [← characteristicEndpoint_agrees (role := role) encoded]
  exact projected role

end Mpst.Scoped.Global
