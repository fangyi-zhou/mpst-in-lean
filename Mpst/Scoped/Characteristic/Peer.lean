import Mpst.Scoped.Characteristic.Global

namespace Mpst.Scoped.Global

variable {n depth : Nat} {Label SortName : Type}

local notation "L" => Scoped.Local (Fin n) Label SortName
local notation "G" => Scoped.Global (Fin n) Label SortName
local notation "LAlts" => Branches (Direction × Fin n) Label SortName
local notation "GAlts" => Branches (Channel (Fin n)) Label SortName

/-- The visible part of a relay round at one role. -/
def relayLocal (role : Fin n) : List (Channel (Fin n)) → Label → L depth → L depth
  | [], _, next => next
  | channel :: rest, label, next =>
    let continuation := relayLocal role rest label next
    if role = channel.sender then .branch (.send, channel.receiver) label [] continuation .nil
    else if role = channel.receiver then .branch (.receive, channel.sender) label [] continuation .nil
    else continuation

theorem relayLocal_front {role : Fin n} {channels remaining : List (Channel (Fin n))}
    {direction : Direction} {peer : Fin n} (front : relayFront role channels = some ((direction, peer), remaining))
    (label : Label) (next : L depth) :
    relayLocal role channels label next =
      .branch (direction, peer) label [] (relayLocal role remaining label next) .nil := by
  induction channels with
  | nil => cases front
  | cons channel rest ih =>
    by_cases sender : role = channel.sender
    · simp only [relayFront, ite_eq_left sender, Option.some.injEq, Prod.mk.injEq] at front
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := front
      simp [relayLocal, sender]
    · by_cases receiver : role = channel.receiver
      · simp only [relayFront, ite_eq_right sender, ite_eq_left receiver, Option.some.injEq, Prod.mk.injEq] at front
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := front
        simp [relayLocal, receiver, channel.distinct.symm]
      · simp only [relayFront, ite_eq_right sender, ite_eq_right receiver] at front
        simpa [relayLocal, sender, receiver] using ih front

theorem relayLocal_hidden {role : Fin n} {channels : List (Channel (Fin n))}
    (outside : ∀ channel ∈ channels, role ≠ channel.sender ∧ role ≠ channel.receiver)
    (label : Label) (next : L depth) : relayLocal role channels label next = next := by
  induction channels with
  | nil => rfl
  | cons channel rest ih =>
    have here := outside channel List.mem_cons_self
    simpa [relayLocal, here.1, here.2] using
      ih (fun later member => outside later (List.mem_cons_of_mem _ member))

def opposite : Direction → Direction
  | .send => .receive
  | .receive => .send

def characteristicPeerChoice (hole role peer : Fin n) (direction : Direction) :
    Option ((Direction × Fin n) × Bool × List (Channel (Fin n))) :=
  if role = hole then some ((direction, peer), true, relayRing hole peer)
  else if role = peer then some ((opposite direction, hole), true, relayRing hole peer)
  else (relayFront role (relayRing hole peer)).map fun (guard, remaining) => (guard, false, remaining)

def characteristicPeerPayload (keep : Bool) (sorts : List SortName) : List SortName :=
  if keep then sorts else []

mutual
  /-- The distinguished peer of this choice communicates with the hole, then
  participates in the relay. Other peers branch on their first notification
  and finish their part of the relay before continuing. -/
  def characteristicPeer (hole role : Fin n) : {depth : Nat} → L depth → Option (L depth)
    | _, .end => some .end
    | _, .var index => some (.var index)
    | _, .mu body => .mu <$> characteristicPeer hole role body
    | _, .branch (direction, peer) label sorts next rest => do
      let (guard, keep, remaining) ← characteristicPeerChoice hole role peer direction
      let first ← characteristicPeer hole role next
      let tail ← characteristicPeerAlternatives hole role keep remaining rest
      return .branch guard label (characteristicPeerPayload keep sorts) (relayLocal role remaining label first) tail

  def characteristicPeerAlternatives (hole role : Fin n) (keep : Bool)
      (remaining : List (Channel (Fin n))) : {depth : Nat} → LAlts depth → Option (LAlts depth)
    | _, .nil => some .nil
    | _, .cons label sorts next rest => do
      let first ← characteristicPeer hole role next
      let tail ← characteristicPeerAlternatives hole role keep remaining rest
      return .cons label (characteristicPeerPayload keep sorts) (relayLocal role remaining label first) tail
end

/-- The hole keeps its original local type. Every other role follows its
characteristic peer projection. -/
def characteristicEndpoint (hole role : Fin n) (type : L depth) : Option (L depth) :=
  if role = hole then some type else characteristicPeer hole role type

private theorem characteristicPeerChoice_exists {hole role peer : Fin n} {direction : Direction} (outside : role ≠ hole) :
    ∃ plan, characteristicPeerChoice hole role peer direction = some plan := by
  by_cases active : role = peer
  · exact ⟨((opposite direction, hole), true, relayRing hole peer), by simp only [characteristicPeerChoice, ite_eq_right outside, ite_eq_left active]⟩
  · obtain ⟨other, remaining, front⟩ := relayRing_first_receive outside active
    exact ⟨((.receive, other), false, remaining), by simp [characteristicPeerChoice, outside, active, front]⟩

mutual
  /-- Every encoded characteristic protocol has a peer projection. -/
  theorem characteristicPeer_defined (hole role : Fin n) (outside : role ≠ hole) :
      ∀ {depth : Nat} {type : L depth} {global : G depth},
      characteristic hole type = some global → ∃ endpoint, characteristicPeer hole role type = some endpoint
    | _, .end, _, _ => ⟨_, rfl⟩
    | _, .var _, _, _ => ⟨_, rfl⟩
    | _, .mu body, _, encoded => by
      cases built : characteristic hole body with
      | none => simp [characteristic, built] at encoded
      | some resume =>
        obtain ⟨projected, projection⟩ := characteristicPeer_defined hole role outside built
        exact ⟨.mu projected, by simp [characteristicPeer, projection]⟩
    | _, .branch (direction, peer) label sorts next rest, _, encoded => by
      by_cases distinct : hole ≠ peer
      · cases first : characteristic hole next with
        | none => simp [characteristic, distinct, first] at encoded
        | some resume =>
          cases tail : characteristicAlternatives hole (relayRing hole peer) rest with
          | none => simp [characteristic, distinct, first, tail] at encoded
          | some branches =>
            obtain ⟨⟨guard, keep, remaining⟩, plan⟩ := characteristicPeerChoice_exists (direction := direction) (peer := peer) outside
            obtain ⟨projected, projection⟩ := characteristicPeer_defined hole role outside first
            obtain ⟨restProjected, restProjection⟩ :=
              characteristicPeerAlternatives_defined hole role outside keep remaining tail
            exact ⟨.branch guard label (characteristicPeerPayload keep sorts) (relayLocal role remaining label projected) restProjected,
              by simp [characteristicPeer, plan, projection, restProjection]⟩
      · simp [characteristic, distinct] at encoded

  private theorem characteristicPeerAlternatives_defined (hole role : Fin n) (outside : role ≠ hole)
      (keep : Bool) (remaining : List (Channel (Fin n))) :
      ∀ {depth : Nat} {rest : LAlts depth} {global : GAlts depth} {ring : List (Channel (Fin n))},
      characteristicAlternatives hole ring rest = some global →
      ∃ endpoint, characteristicPeerAlternatives hole role keep remaining rest = some endpoint
    | _, .nil, _, _, _ => ⟨_, rfl⟩
    | _, .cons label sorts next rest, _, ring, encoded => by
      cases first : characteristic hole next with
      | none => simp [characteristicAlternatives, first] at encoded
      | some resume =>
        cases tail : characteristicAlternatives hole ring rest with
        | none => simp [characteristicAlternatives, first, tail] at encoded
        | some branches =>
          obtain ⟨projected, projection⟩ := characteristicPeer_defined hole role outside first
          obtain ⟨restProjected, restProjection⟩ :=
            characteristicPeerAlternatives_defined hole role outside keep remaining tail
          exact ⟨.cons label (characteristicPeerPayload keep sorts) (relayLocal role remaining label projected) restProjected,
            by simp [characteristicPeerAlternatives, projection, restProjection]⟩
end

theorem characteristicEndpoint_defined {hole role : Fin n} {type : L depth} {global : G depth}
    (encoded : characteristic hole type = some global) :
    ∃ endpoint, characteristicEndpoint hole role type = some endpoint := by
  by_cases same : role = hole
  · exact ⟨type, by simp [characteristicEndpoint, same]⟩
  · obtain ⟨endpoint, found⟩ := characteristicPeer_defined hole role same encoded
    exact ⟨endpoint, by simpa [characteristicEndpoint, same] using found⟩

mutual
  /-- Projecting the generated protocol back to the hole recovers its type. -/
  theorem characteristicPeer_at_hole (hole : Fin n) :
      ∀ {depth : Nat} {type : L depth} {global : G depth},
      characteristic hole type = some global → characteristicPeer hole hole type = some type
    | _, .end, _, _ => rfl
    | _, .var _, _, _ => rfl
    | _, .mu body, _, encoded => by
      cases built : characteristic hole body with
      | none => simp [characteristic, built] at encoded
      | some resume =>
        simp [characteristicPeer, characteristicPeer_at_hole hole built]
    | _, .branch (direction, peer) label sorts next rest, _, encoded => by
      by_cases distinct : hole ≠ peer
      · cases first : characteristic hole next with
        | none => simp [characteristic, distinct, first] at encoded
        | some resume =>
          cases tail : characteristicAlternatives hole (relayRing hole peer) rest with
          | none => simp [characteristic, distinct, first, tail] at encoded
          | some branches =>
            have outside (channel : Channel (Fin n)) (member : channel ∈ relayRing hole peer) :
                hole ≠ channel.sender ∧ hole ≠ channel.receiver :=
              let avoids := relayRing_avoids distinct.symm member
              ⟨avoids.1.symm, avoids.2.symm⟩
            simp [characteristicPeer, characteristicPeerChoice, characteristicPeerPayload,
              characteristicPeer_at_hole hole first, characteristicPeerAlternatives_at_hole hole tail outside,
              relayLocal_hidden outside]
      · simp [characteristic, distinct] at encoded

  private theorem characteristicPeerAlternatives_at_hole (hole : Fin n) :
      ∀ {depth : Nat} {rest : LAlts depth} {global : GAlts depth} {ring : List (Channel (Fin n))},
      characteristicAlternatives hole ring rest = some global →
      (∀ channel ∈ ring, hole ≠ channel.sender ∧ hole ≠ channel.receiver) →
      characteristicPeerAlternatives hole hole true ring rest = some rest
    | _, .nil, _, _, _, _ => rfl
    | _, .cons label sorts next rest, _, ring, encoded, outside => by
      cases first : characteristic hole next with
      | none => simp [characteristicAlternatives, first] at encoded
      | some resume =>
        cases tail : characteristicAlternatives hole ring rest with
        | none => simp [characteristicAlternatives, first, tail] at encoded
        | some branches =>
          simp [characteristicPeerAlternatives, characteristicPeerPayload, characteristicPeer_at_hole hole first,
            characteristicPeerAlternatives_at_hole hole tail outside, relayLocal_hidden outside]
end

theorem characteristicEndpoint_agrees {hole role : Fin n} {type : L depth} {global : G depth}
    (encoded : characteristic hole type = some global) :
    characteristicEndpoint hole role type = characteristicPeer hole role type := by
  by_cases same : role = hole
  · subst role
    simp [characteristicEndpoint, characteristicPeer_at_hole hole encoded]
  · simp [characteristicEndpoint, same]

private theorem relayLocal_rename {source target : Nat} (role : Fin n)
    (channels : List (Channel (Fin n))) (label : Label) (next : L source)
    (rename : Fin source → Fin target) :
    (relayLocal role channels label next).rename rename =
      relayLocal role channels label (next.rename rename) := by
  induction channels with
  | nil => rfl
  | cons channel rest ih =>
    by_cases sender : role = channel.sender
    · simp only [relayLocal, ite_eq_left sender, Term.rename, Branches.rename, ih]
    · by_cases receiver : role = channel.receiver
      · simp only [relayLocal, ite_eq_right sender, ite_eq_left receiver, Term.rename, Branches.rename, ih]
      · simp [relayLocal, sender, receiver, ih]

mutual
  theorem characteristicPeer_rename (hole role : Fin n) :
      ∀ {source target : Nat} {type : L source} {endpoint : L source},
      characteristicPeer hole role type = some endpoint → (rename : Fin source → Fin target) →
      characteristicPeer hole role (type.rename rename) = some (endpoint.rename rename)
    | _, _, .end, endpoint, projected, _ => by
      simp [characteristicPeer] at projected
      subst endpoint
      rfl
    | _, _, .var _, endpoint, projected, _ => by
      simp [characteristicPeer] at projected
      subst endpoint
      rfl
    | _, _, .mu body, endpoint, projected, rename => by
      cases encoded : characteristicPeer hole role body with
      | none => simp [characteristicPeer, encoded] at projected
      | some first =>
        simp [characteristicPeer, encoded] at projected
        subst endpoint
        simp [characteristicPeer, Term.rename, characteristicPeer_rename hole role encoded (liftRenaming rename)]
    | _, _, .branch (direction, peer) label sorts first rest, endpoint, projected, rename => by
      cases planned : characteristicPeerChoice hole role peer direction with
      | none => simp [characteristicPeer, planned] at projected
      | some plan =>
        obtain ⟨guard, keep, remaining⟩ := plan
        cases head : characteristicPeer hole role first with
        | none => simp [characteristicPeer, planned, head] at projected
        | some next =>
          cases tail : characteristicPeerAlternatives hole role keep remaining rest with
          | none => simp [characteristicPeer, planned, head, tail] at projected
          | some lowered =>
            simp [characteristicPeer, planned, head, tail] at projected
            subst endpoint
            simp [characteristicPeer, Term.rename, planned, relayLocal_rename,
              characteristicPeer_rename hole role head rename,
              characteristicPeerAlternatives_rename hole role keep remaining tail rename]

  private theorem characteristicPeerAlternatives_rename (hole role : Fin n)
      (keep : Bool) (remaining : List (Channel (Fin n))) :
      ∀ {source target : Nat} {rest endpoint : LAlts source},
      characteristicPeerAlternatives hole role keep remaining rest = some endpoint →
      (rename : Fin source → Fin target) →
      characteristicPeerAlternatives hole role keep remaining (rest.rename rename) = some (endpoint.rename rename)
    | _, _, .nil, endpoint, projected, _ => by
      simp [characteristicPeerAlternatives] at projected
      subst endpoint
      rfl
    | _, _, .cons label sorts first rest, endpoint, projected, rename => by
      cases head : characteristicPeer hole role first with
      | none => simp [characteristicPeerAlternatives, head] at projected
      | some next =>
        cases tail : characteristicPeerAlternatives hole role keep remaining rest with
        | none => simp [characteristicPeerAlternatives, head, tail] at projected
        | some lowered =>
          simp [characteristicPeerAlternatives, head, tail] at projected
          subst endpoint
          simp [characteristicPeerAlternatives, Branches.rename, relayLocal_rename,
            characteristicPeer_rename hole role head rename,
            characteristicPeerAlternatives_rename hole role keep remaining tail rename]
end

private theorem relayLocal_substitute {source target : Nat} (role : Fin n)
    (channels : List (Channel (Fin n))) (label : Label) (next : L source)
    (sigma : Fin source → L target) :
    (relayLocal role channels label next).substitute sigma =
      relayLocal role channels label (next.substitute sigma) := by
  induction channels with
  | nil => rfl
  | cons channel rest ih =>
    by_cases sender : role = channel.sender
    · simp only [relayLocal, ite_eq_left sender, Term.substitute, Branches.substitute, ih]
    · by_cases receiver : role = channel.receiver
      · simp only [relayLocal, ite_eq_right sender, ite_eq_left receiver, Term.substitute, Branches.substitute, ih]
      · simp [relayLocal, sender, receiver, ih]

private theorem lift_characteristicPeer (hole role : Fin n) {source target : Nat}
    {types endpoints : Fin source → L target}
    (aligned : ∀ index, characteristicPeer hole role (types index) = some (endpoints index)) :
    ∀ index : Fin (source + 1),
      characteristicPeer hole role (liftSubstitution types index) = some (liftSubstitution endpoints index) := by
  intro index
  refine Fin.cases ?_ (fun outer => ?_) index
  · rfl
  · simpa using characteristicPeer_rename hole role (aligned outer) Fin.succ

mutual
  theorem characteristicPeer_substitute (hole role : Fin n) :
      ∀ {source target : Nat} {type : L source} {endpoint : L source},
      characteristicPeer hole role type = some endpoint →
      {types endpoints : Fin source → L target} →
      (∀ index, characteristicPeer hole role (types index) = some (endpoints index)) →
      characteristicPeer hole role (type.substitute types) = some (endpoint.substitute endpoints)
    | _, _, .end, endpoint, projected, _, _, _ => by
      simp [characteristicPeer] at projected
      subst endpoint
      rfl
    | _, _, .var index, endpoint, projected, _, _, aligned => by
      simp [characteristicPeer] at projected
      subst endpoint
      exact aligned index
    | _, _, .mu body, endpoint, projected, _, _, aligned => by
      cases encoded : characteristicPeer hole role body with
      | none => simp [characteristicPeer, encoded] at projected
      | some first =>
        simp [characteristicPeer, encoded] at projected
        subst endpoint
        simp [characteristicPeer, Term.substitute, characteristicPeer_substitute hole role encoded (lift_characteristicPeer hole role aligned)]
    | _, _, .branch (direction, peer) label sorts first rest, endpoint, projected, _, _, aligned => by
      cases planned : characteristicPeerChoice hole role peer direction with
      | none => simp [characteristicPeer, planned] at projected
      | some plan =>
        obtain ⟨guard, keep, remaining⟩ := plan
        cases head : characteristicPeer hole role first with
        | none => simp [characteristicPeer, planned, head] at projected
        | some next =>
          cases tail : characteristicPeerAlternatives hole role keep remaining rest with
          | none => simp [characteristicPeer, planned, head, tail] at projected
          | some lowered =>
            simp [characteristicPeer, planned, head, tail] at projected
            subst endpoint
            simp [characteristicPeer, Term.substitute, planned, relayLocal_substitute,
              characteristicPeer_substitute hole role head aligned,
              characteristicPeerAlternatives_substitute hole role keep remaining tail aligned]

  private theorem characteristicPeerAlternatives_substitute (hole role : Fin n)
      (keep : Bool) (remaining : List (Channel (Fin n))) :
      ∀ {source target : Nat} {rest endpoint : LAlts source},
      characteristicPeerAlternatives hole role keep remaining rest = some endpoint →
      {types endpoints : Fin source → L target} →
      (∀ index, characteristicPeer hole role (types index) = some (endpoints index)) →
      characteristicPeerAlternatives hole role keep remaining (rest.substitute types) =
        some (endpoint.substitute endpoints)
    | _, _, .nil, endpoint, projected, _, _, _ => by
      simp [characteristicPeerAlternatives] at projected
      subst endpoint
      rfl
    | _, _, .cons label sorts first rest, endpoint, projected, _, _, aligned => by
      cases head : characteristicPeer hole role first with
      | none => simp [characteristicPeerAlternatives, head] at projected
      | some next =>
        cases tail : characteristicPeerAlternatives hole role keep remaining rest with
        | none => simp [characteristicPeerAlternatives, head, tail] at projected
        | some lowered =>
          simp [characteristicPeerAlternatives, head, tail] at projected
          subst endpoint
          simp [characteristicPeerAlternatives, Branches.substitute, relayLocal_substitute,
            characteristicPeer_substitute hole role head aligned,
            characteristicPeerAlternatives_substitute hole role keep remaining tail aligned]
end

theorem characteristicPeer_unfold (hole role : Fin n)
    {body endpoint : L (depth + 1)} (projected : characteristicPeer hole role body = some endpoint) :
    characteristicPeer hole role body.unfold = some endpoint.unfold := by
  unfold Term.unfold
  apply characteristicPeer_substitute hole role projected
  intro index
  refine Fin.cases ?_ (fun outer => ?_) index
  · simp [characteristicPeer, projected]
  · rfl

theorem characteristicEndpoint_unfold (hole role : Fin n)
    {body endpoint : L (depth + 1)} (projected : characteristicEndpoint hole role body = some endpoint) :
    characteristicEndpoint hole role body.unfold = some endpoint.unfold := by
  by_cases same : role = hole
  · simp [characteristicEndpoint, same] at projected
    simp [characteristicEndpoint, same, projected]
  · simp only [characteristicEndpoint, ite_eq_right same] at projected ⊢
    exact characteristicPeer_unfold hole role projected

end Mpst.Scoped.Global
