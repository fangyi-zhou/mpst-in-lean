import Mpst.Scoped.Reduction
import Mpst.Scoped.AsyncLocal
import Mpst.Scoped.Validation
import Mpst.Scoped.Expose

namespace Mpst.Scoped.Global

variable {n depth : Nat} {Label SortName : Type}

private def routeFrom (sender : Fin n) : List (Fin n) → List (Channel (Fin n))
  | [] => []
  | receiver :: rest =>
    if distinct : sender ≠ receiver then
      ⟨sender, receiver, distinct⟩ :: routeFrom receiver rest
    else routeFrom receiver rest

/-- A round starts and finishes at the peer that interacted with the hole.
Every other participant except the hole is visited in role order. With a
single peer the round consists of no messages. -/
def relayRing (hole peer : Fin n) : List (Channel (Fin n)) :=
  let others := (List.finRange n).filter (fun role => role != hole && role != peer)
  routeFrom peer (others ++ [peer])

private theorem routeFrom_avoids {hole first : Fin n} {destinations : List (Fin n)}
    (start : first ≠ hole) (others : ∀ role ∈ destinations, role ≠ hole)
    {channel : Channel (Fin n)} (onRoute : channel ∈ routeFrom first destinations) :
    channel.sender ≠ hole ∧ channel.receiver ≠ hole := by
  induction destinations generalizing first with
  | nil => exact (List.not_mem_nil onRoute).elim
  | cons next rest ih =>
    have nextAway := others next List.mem_cons_self
    have restAway : ∀ role ∈ rest, role ≠ hole :=
      fun role position => others role (List.mem_cons_of_mem _ position)
    by_cases different : first ≠ next
    · rw [routeFrom, dite_eq_left different] at onRoute
      rcases List.mem_cons.mp onRoute with rfl | later
      · exact ⟨start, nextAway⟩
      · exact ih nextAway restAway later
    · rw [routeFrom, dite_eq_right different] at onRoute
      exact ih nextAway restAway onRoute

theorem relayRing_avoids {hole peer : Fin n} (outside : peer ≠ hole)
    {channel : Channel (Fin n)} (onRing : channel ∈ relayRing hole peer) :
    channel.sender ≠ hole ∧ channel.receiver ≠ hole := by
  apply routeFrom_avoids outside ?_ onRing
  intro role present
  rcases List.mem_append.mp present with earlier | later
  · have filter := (List.mem_filter.mp earlier).2
    have different := (Bool.and_eq_true_iff.mp filter).1
    exact bne_iff_ne.mp different
  · exact (List.mem_singleton.mp later).symm ▸ outside

private theorem routeFrom_reaches {first target : Fin n} {destinations : List (Fin n)}
    (different : target ≠ first) (visits : target ∈ destinations) :
    ∃ channel ∈ routeFrom first destinations, channel.receiver = target := by
  induction destinations generalizing first with
  | nil => exact (List.not_mem_nil visits).elim
  | cons next rest ih =>
    by_cases arrives : target = next
    · subst next
      rw [routeFrom, dite_eq_left different.symm]
      exact ⟨_, List.mem_cons_self, rfl⟩
    · have later : target ∈ rest := ((List.mem_cons.mp visits).resolve_left arrives)
      obtain ⟨channel, present, receiver⟩ := ih arrives later
      by_cases distinct : first ≠ next
      · rw [routeFrom, dite_eq_left distinct]
        exact ⟨channel, List.mem_cons_of_mem _ present, receiver⟩
      · rw [routeFrom, dite_eq_right distinct]
        exact ⟨channel, present, receiver⟩

/-- Every other participant is notified during the round. -/
theorem relayRing_visits {hole peer role : Fin n} (outside : role ≠ hole) (other : role ≠ peer) :
    ∃ channel ∈ relayRing hole peer, channel.receiver = role := by
  apply routeFrom_reaches other
  apply List.mem_append_left
  exact List.mem_filter.mpr ⟨List.mem_finRange _, Bool.and_eq_true_iff.mpr
    ⟨bne_iff_ne.mpr outside, bne_iff_ne.mpr other⟩⟩

/-- The first relay visible to this role, together with the unconsumed
suffix. The result is independent of the message label. -/
def relayFront (role : Fin n) : List (Channel (Fin n)) →
    Option ((Direction × Fin n) × List (Channel (Fin n)))
  | [] => none
  | channel :: rest =>
    if role = channel.sender then some ((.send, channel.receiver), rest)
    else if role = channel.receiver then some ((.receive, channel.sender), rest)
    else relayFront role rest

private theorem routeFrom_first_to {first role : Fin n} {destinations : List (Fin n)}
    (different : role ≠ first) (visits : role ∈ destinations) :
    ∃ peer remaining,
      relayFront role (routeFrom first destinations) = some ((.receive, peer), remaining) := by
  induction destinations generalizing first with
  | nil => exact (List.not_mem_nil visits).elim
  | cons next rest ih =>
    by_cases arrives : role = next
    · subst next
      rw [routeFrom, dite_eq_left different.symm]
      exact ⟨first, routeFrom role rest, by simp [relayFront, different]⟩
    · obtain ⟨peer, remaining, shown⟩ := ih arrives ((List.mem_cons.mp visits).resolve_left arrives)
      refine ⟨peer, remaining, ?_⟩
      by_cases distinct : first ≠ next
      · rw [routeFrom, dite_eq_left distinct]
        simpa [relayFront, different, arrives] using shown
      · rw [routeFrom, dite_eq_right distinct]
        exact shown

/-- A nonactive peer first learns the choice by receiving a notification.
All branches of a characteristic choice use this same incoming channel. -/
theorem relayRing_first_receive {hole active role : Fin n} (outside : role ≠ hole)
    (waiting : role ≠ active) :
    ∃ peer remaining,
      relayFront role (relayRing hole active) = some ((.receive, peer), remaining) := by
  apply routeFrom_first_to waiting
  apply List.mem_append_left
  exact List.mem_filter.mpr ⟨List.mem_finRange _, Bool.and_eq_true_iff.mpr
    ⟨bne_iff_ne.mpr outside, bne_iff_ne.mpr waiting⟩⟩

private abbrev L (n : Nat) (Label SortName : Type) :=
  Scoped.Local (Fin n) Label SortName
private abbrev G (n : Nat) (Label SortName : Type) :=
  Scoped.Global (Fin n) Label SortName

def relayMessage (label : Label) (channel : Channel (Fin n)) : Communication (Fin n) Label SortName :=
  ⟨channel.sender, channel.receiver, channel.distinct, label, []⟩

def relay (channels : List (Channel (Fin n))) (label : Label)
    (next : G n Label SortName depth) : G n Label SortName depth :=
  channels.foldr (fun channel continuation => message (relayMessage label channel) continuation) next

/-- All notifications of a relay round can be performed in their ring order. -/
theorem relay_run (channels : List (Channel (Fin n))) (label : Label)
    (next : G n Label SortName depth) :
    Run Step (channels.map (relayMessage label)) (relay channels label next) next := by
  induction channels with
  | nil => exact .empty
  | cons channel _ ih => exact .cons .selectHead ih

def characteristicChannel (hole : Fin n) (direction : Direction) (peer : Fin n)
    (distinct : hole ≠ peer) : Channel (Fin n) :=
  match direction with
  | .send => ⟨hole, peer, distinct⟩
  | .receive => ⟨peer, hole, distinct.symm⟩

/-- The global communication for a local action at the distinguished role. -/
def characteristicAction (hole : Fin n) (direction : Direction) (peer : Fin n)
    (distinct : hole ≠ peer) (label : Label) (sorts : List SortName) :
    Communication (Fin n) Label SortName :=
  let channel := characteristicChannel hole direction peer distinct
  ⟨channel.sender, channel.receiver, channel.distinct, label, sorts⟩

mutual
  /-- Turn a local type at the hole into a global type. Each choice is followed
  by a round relaying the selected label among the other participants. -/
  def characteristic (hole : Fin n) : {depth : Nat} → L n Label SortName depth →
      Option (G n Label SortName depth)
    | _, .end => some .end
    | _, .var index => some (.var index)
    | _, .mu body => .mu <$> characteristic hole body
    | _, .branch (direction, peer) label sorts next rest => do
      if distinct : hole ≠ peer then
        let channel := characteristicChannel hole direction peer distinct
        let ring := relayRing hole peer
        let head ← characteristic hole next
        let tail ← characteristicAlternatives hole ring rest
        return .branch channel label sorts (relay ring label head) tail
      else none

  def characteristicAlternatives (hole : Fin n) (ring : List (Channel (Fin n))) :
      {depth : Nat} → Scoped.Branches (Direction × Fin n) Label SortName depth →
      Option (Scoped.Branches (Channel (Fin n)) Label SortName depth)
    | _, .nil => some .nil
    | _, .cons label sorts next rest => do
      let continuation ← characteristic hole next
      return .cons label sorts (relay ring label continuation) (← characteristicAlternatives hole ring rest)
end

mutual
  /-- A local type uses only peers distinct from the distinguished role. -/
  def peersDistinct (hole : Fin n) : {depth : Nat} → L n Label SortName depth → Prop
    | _, .end | _, .var _ => True
    | _, .mu body => peersDistinct hole body
    | _, .branch (_, peer) _ _ first rest =>
      hole ≠ peer ∧ peersDistinct hole first ∧ alternativesPeersDistinct hole rest

  /-- All alternative continuations avoid self-communication. -/
  def alternativesPeersDistinct (hole : Fin n) :
      {depth : Nat} → Scoped.Branches (Direction × Fin n) Label SortName depth → Prop
    | _, .nil => True
    | _, .cons _ _ first rest => peersDistinct hole first ∧ alternativesPeersDistinct hole rest
end

mutual
  private theorem peersDistinct_rename (hole : Fin n) :
      ∀ {source target} {type : L n Label SortName source},
      peersDistinct hole type → (f : Fin source → Fin target) → peersDistinct hole (type.rename f)
    | _, _, .end, _, _ => trivial
    | _, _, .var _, _, _ => trivial
    | _, _, .mu body, valid, _ => peersDistinct_rename hole (type := body) valid _
    | _, _, .branch (_, peer) _ _ first rest, valid, f => by
      obtain ⟨different, firstValid, restValid⟩ := valid
      exact ⟨different, peersDistinct_rename hole firstValid f, alternativesPeersDistinct_rename hole restValid f⟩

  private theorem alternativesPeersDistinct_rename (hole : Fin n) :
      ∀ {source target} {rest : Scoped.Branches (Direction × Fin n) Label SortName source},
      alternativesPeersDistinct hole rest → (f : Fin source → Fin target) →
      alternativesPeersDistinct hole (rest.rename f)
    | _, _, .nil, _, _ => trivial
    | _, _, .cons _ _ first rest, valid, f => by
      obtain ⟨firstValid, restValid⟩ := valid
      exact ⟨peersDistinct_rename hole firstValid f, alternativesPeersDistinct_rename hole restValid f⟩
end

mutual
  private theorem peersDistinct_substitute (hole : Fin n) :
      ∀ {source target : Nat} {type : L n Label SortName source},
      peersDistinct hole type → (sigma : Fin source → L n Label SortName target) →
      (∀ index, peersDistinct hole (sigma index)) → peersDistinct hole (type.substitute sigma)
    | _, _, .end, _, _, _ => trivial
    | _, _, .var index, _, _, valid => valid index
    | _, _, .mu body, valid, sigma, all => by
      apply peersDistinct_substitute hole (type := body) valid
      intro index
      refine Fin.cases trivial (fun previous => ?_) index
      exact peersDistinct_rename hole (all previous) Fin.succ
    | _, _, .branch (direction, peer) label sorts first rest, valid, sigma, all => by
      obtain ⟨different, firstValid, restValid⟩ := valid
      exact ⟨different, peersDistinct_substitute hole firstValid sigma all,
        alternativesPeersDistinct_substitute hole restValid sigma all⟩

  private theorem alternativesPeersDistinct_substitute (hole : Fin n) :
      ∀ {source target : Nat} {rest : Scoped.Branches (Direction × Fin n) Label SortName source},
      alternativesPeersDistinct hole rest → (sigma : Fin source → L n Label SortName target) →
      (∀ index, peersDistinct hole (sigma index)) → alternativesPeersDistinct hole (rest.substitute sigma)
    | _, _, .nil, _, _, _ => trivial
    | _, _, .cons label sorts first rest, valid, sigma, all => by
      obtain ⟨firstValid, restValid⟩ := valid
      exact ⟨peersDistinct_substitute hole firstValid sigma all,
        alternativesPeersDistinct_substitute hole restValid sigma all⟩
end

private theorem peersDistinct_unfold {hole : Fin n} {body : L n Label SortName (depth + 1)}
    (valid : peersDistinct hole (.mu body)) : peersDistinct hole body.unfold := by
  apply peersDistinct_substitute hole (type := body) valid
  intro index
  exact Fin.cases valid (fun _ => trivial) index

private theorem peersDistinct_selected {hole : Fin n} {label : Label} {sorts : List SortName}
    {next : L n Label SortName depth} {rest : Scoped.Branches (Direction × Fin n) Label SortName depth}
    (selected : rest.Selects label sorts next) (valid : alternativesPeersDistinct hole rest) :
    peersDistinct hole next := by
  induction selected with
  | here => exact valid.1
  | there _ ih => exact ih valid.2

/-- A valid endpoint communicates with a different role and retains that
property after every local step. -/
theorem peersDistinct_step {hole peer : Fin n} {direction : Direction}
    {label : Label} {sorts : List SortName} {before after : L n Label SortName depth}
    (valid : peersDistinct hole before) (step : Local.Step direction peer label sorts before after) :
    hole ≠ peer ∧ peersDistinct hole after := by
  induction step with
  | selectHead => exact ⟨valid.1, valid.2.1⟩
  | selectTail selected => exact ⟨valid.1, peersDistinct_selected selected valid.2.2⟩
  | unfold _ ih => exact ih (peersDistinct_unfold valid)

mutual
  /-- The characteristic encoding succeeds for types without self-communication. -/
  theorem characteristic_defined (hole : Fin n) :
      ∀ {depth : Nat} {type : L n Label SortName depth},
      peersDistinct hole type → ∃ global, characteristic hole type = some global
    | _, .end, _ => ⟨_, rfl⟩
    | _, .var _, _ => ⟨_, rfl⟩
    | _, .mu body, valid => by
      obtain ⟨lowered, encoded⟩ := characteristic_defined hole (type := body) valid
      exact ⟨.mu lowered, by simp [characteristic, encoded]⟩
    | _, .branch (direction, peer) label sorts first rest, valid => by
      obtain ⟨different, active, inactive⟩ := valid
      obtain ⟨continuation, head⟩ := characteristic_defined hole active
      obtain ⟨remaining, tail⟩ := characteristicAlternatives_defined hole (relayRing hole peer) inactive
      exact ⟨.branch (characteristicChannel hole direction peer different) label sorts
        (relay (relayRing hole peer) label continuation) remaining,
        by simp [characteristic, different, head, tail]⟩

  private theorem characteristicAlternatives_defined (hole : Fin n) (ring : List (Channel (Fin n))) :
      ∀ {depth : Nat} {rest : Scoped.Branches (Direction × Fin n) Label SortName depth},
      alternativesPeersDistinct hole rest → ∃ globals, characteristicAlternatives hole ring rest = some globals
    | _, .nil, _ => ⟨_, rfl⟩
    | _, .cons label sorts first rest, valid => by
      obtain ⟨active, inactive⟩ := valid
      obtain ⟨continuation, head⟩ := characteristic_defined hole active
      obtain ⟨remaining, tail⟩ := characteristicAlternatives_defined hole ring inactive
      exact ⟨.cons label sorts (relay ring label continuation) remaining,
        by simp [characteristicAlternatives, head, tail]⟩
end

private theorem relay_rename {source target : Nat} (channels : List (Channel (Fin n)))
    (label : Label) (next : G n Label SortName source) (f : Fin source → Fin target) :
    (relay channels label next).rename f = relay channels label (next.rename f) := by
  induction channels with
  | nil => rfl
  | cons first rest ih =>
    change (message (relayMessage label first) (relay rest label next)).rename f =
      message (relayMessage label first) (relay rest label (next.rename f))
    simp [message, Term.rename, Branches.rename, ih]

mutual
  theorem characteristic_rename (hole : Fin n) :
      ∀ {source target : Nat} {type : L n Label SortName source} {global : G n Label SortName source},
      characteristic hole type = some global → (f : Fin source → Fin target) →
      characteristic hole (type.rename f) = some (global.rename f)
    | _, _, .end, global, built, _ => by simp [characteristic] at built; subst global; rfl
    | _, _, .var index, global, built, f => by simp [characteristic] at built; subst global; rfl
    | _, _, .mu body, global, built, f => by
      cases run : characteristic hole body with
      | none => simp [characteristic, run] at built
      | some lowered =>
        simp [characteristic, run] at built
        subst global
        simp [Term.rename, characteristic, characteristic_rename hole run (liftRenaming f)]
    | _, _, .branch (direction, peer) label sorts next rest, global, built, f => by
      by_cases distinct : hole ≠ peer
      · cases head : characteristic hole next with
        | none => simp [characteristic, distinct, head] at built
        | some first =>
          cases tail : characteristicAlternatives hole (relayRing hole peer) rest with
          | none => simp [characteristic, distinct, head, tail] at built
          | some remaining =>
            simp [characteristic, distinct, head, tail] at built
            subst global
            simp [Term.rename, characteristic, distinct, relay_rename,
              characteristic_rename hole head f, characteristicAlternatives_rename hole _ tail f]
      · simp [characteristic, distinct] at built

  private theorem characteristicAlternatives_rename (hole : Fin n) (ring : List (Channel (Fin n))) :
      ∀ {source target : Nat} {rest : Scoped.Branches (Direction × Fin n) Label SortName source}
        {lowered : Scoped.Branches (Channel (Fin n)) Label SortName source},
      characteristicAlternatives hole ring rest = some lowered → (f : Fin source → Fin target) →
      characteristicAlternatives hole ring (rest.rename f) = some (lowered.rename f)
    | _, _, .nil, lowered, built, _ => by simp [characteristicAlternatives] at built; subst lowered; rfl
    | _, _, .cons label sorts next rest, lowered, built, f => by
      cases head : characteristic hole next with
      | none => simp [characteristicAlternatives, head] at built
      | some first =>
        cases tail : characteristicAlternatives hole ring rest with
        | none => simp [characteristicAlternatives, head, tail] at built
        | some remaining =>
          simp [characteristicAlternatives, head, tail] at built
          subst lowered
          simp [Branches.rename, characteristicAlternatives, relay_rename,
            characteristic_rename hole head f, characteristicAlternatives_rename hole ring tail f]
end

private theorem relay_substitute {source target : Nat} (channels : List (Channel (Fin n)))
    (label : Label) (next : G n Label SortName source) (sigma : Fin source → G n Label SortName target) :
    (relay channels label next).substitute sigma = relay channels label (next.substitute sigma) := by
  induction channels with
  | nil => rfl
  | cons first rest ih =>
    change (message (relayMessage label first) (relay rest label next)).substitute sigma =
      message (relayMessage label first) (relay rest label (next.substitute sigma))
    simp [message, Term.substitute, Branches.substitute, ih]

private theorem lift_characteristic (hole : Fin n) {source target : Nat}
    {locals : Fin source → L n Label SortName target} {globals : Fin source → G n Label SortName target}
    (encoded : ∀ i, characteristic hole (locals i) = some (globals i)) :
    ∀ i : Fin (source + 1),
      characteristic hole (liftSubstitution locals i) = some (liftSubstitution globals i) := by
  intro i
  refine Fin.cases ?_ (fun index => ?_) i
  · rfl
  · simpa using characteristic_rename hole (encoded index) Fin.succ

mutual
  theorem characteristic_substitute (hole : Fin n) :
      ∀ {source target : Nat} {type : L n Label SortName source} {global : G n Label SortName source},
      characteristic hole type = some global →
      {locals : Fin source → L n Label SortName target} →
      {globals : Fin source → G n Label SortName target} →
      (∀ i, characteristic hole (locals i) = some (globals i)) →
      characteristic hole (type.substitute locals) = some (global.substitute globals)
    | _, _, .end, global, built, _, _, _ => by simp [characteristic] at built; subst global; rfl
    | _, _, .var index, global, built, _, _, aligned => by
      simp [characteristic] at built
      subst global
      exact aligned index
    | _, _, .mu body, global, built, _, _, aligned => by
      cases run : characteristic hole body with
      | none => simp [characteristic, run] at built
      | some lowered =>
        simp [characteristic, run] at built
        subst global
        simp [Term.substitute, characteristic, characteristic_substitute hole run (lift_characteristic hole aligned)]
    | _, _, .branch (direction, peer) label sorts next rest, global, built, _, _, aligned => by
      by_cases distinct : hole ≠ peer
      · cases head : characteristic hole next with
        | none => simp [characteristic, distinct, head] at built
        | some first =>
          cases tail : characteristicAlternatives hole (relayRing hole peer) rest with
          | none => simp [characteristic, distinct, head, tail] at built
          | some remaining =>
            simp [characteristic, distinct, head, tail] at built
            subst global
            simp [Term.substitute, characteristic, distinct, relay_substitute,
              characteristic_substitute hole head aligned, characteristicAlternatives_substitute hole _ tail aligned]
      · simp [characteristic, distinct] at built

  private theorem characteristicAlternatives_substitute (hole : Fin n) (ring : List (Channel (Fin n))) :
      ∀ {source target : Nat} {rest : Scoped.Branches (Direction × Fin n) Label SortName source}
        {lowered : Scoped.Branches (Channel (Fin n)) Label SortName source},
      characteristicAlternatives hole ring rest = some lowered →
      {locals : Fin source → L n Label SortName target} →
      {globals : Fin source → G n Label SortName target} →
      (∀ i, characteristic hole (locals i) = some (globals i)) →
      characteristicAlternatives hole ring (rest.substitute locals) = some (lowered.substitute globals)
    | _, _, .nil, lowered, built, _, _, _ => by simp [characteristicAlternatives] at built; subst lowered; rfl
    | _, _, .cons label sorts next rest, lowered, built, _, _, aligned => by
      cases head : characteristic hole next with
      | none => simp [characteristicAlternatives, head] at built
      | some first =>
        cases tail : characteristicAlternatives hole ring rest with
        | none => simp [characteristicAlternatives, head, tail] at built
        | some remaining =>
          simp [characteristicAlternatives, head, tail] at built
          subst lowered
          simp [Branches.substitute, characteristicAlternatives, relay_substitute,
            characteristic_substitute hole head aligned, characteristicAlternatives_substitute hole ring tail aligned]
end

/-- Unfolding the local input commutes with unfolding its generated global protocol. -/
theorem characteristic_unfold (hole : Fin n) {body : L n Label SortName (depth + 1)}
    {global : G n Label SortName (depth + 1)} (encoded : characteristic hole body = some global) :
    characteristic hole body.unfold = some global.unfold := by
  unfold Term.unfold
  apply characteristic_substitute hole encoded
  intro index
  refine Fin.cases ?_ (fun outer => ?_) index
  · simp [characteristic, encoded]
  · rfl

/-- Leading local unfoldings commute with the characteristic encoding. -/
theorem characteristic_exposes {hole : Fin n} {source front : L n Label SortName depth}
    {global : G n Label SortName depth} (view : Term.Exposes source front)
    (encoded : characteristic hole source = some global) :
    ∃ head, characteristic hole front = some head ∧ Term.Exposes global head := by
  induction view generalizing global with
  | «end» =>
    simp [characteristic] at encoded
    subst global
    exact ⟨.end, rfl, .end⟩
  | branch =>
    rename_i action label sorts first rest
    obtain ⟨direction, peer⟩ := action
    by_cases different : hole ≠ peer
    · cases active : characteristic hole first with
      | none => simp [characteristic, different, active] at encoded
      | some lowered =>
        cases remaining : characteristicAlternatives hole (relayRing hole peer) rest with
        | none => simp [characteristic, different, active, remaining] at encoded
        | some loweredRest =>
          simp [characteristic, different, active, remaining] at encoded
          subst global
          exact ⟨_, by simp [characteristic, different, active, remaining], .branch⟩
    · simp [characteristic, different] at encoded
  | @unfold front body _ ih =>
    cases build : characteristic hole body with
    | none => simp [characteristic, build] at encoded
    | some lowered =>
      simp [characteristic, build] at encoded
      subst global
      obtain ⟨head, agrees, exposes⟩ := ih (characteristic_unfold hole build)
      exact ⟨head, agrees, .unfold exposes⟩

/-- The selected characteristic branch comes from an original alternative,
and its global continuation starts with the label notification ring. -/
theorem characteristicAlternatives_reflects (hole : Fin n) (ring : List (Channel (Fin n))) :
    ∀ {depth : Nat} {source : Branches (Direction × Fin n) Label SortName depth}
      {lowered : Branches (Channel (Fin n)) Label SortName depth} {label : Label}
      {sorts : List SortName} {target : G n Label SortName depth},
    characteristicAlternatives hole ring source = some lowered → lowered.Selects label sorts target →
    ∃ (localNext : L n Label SortName depth) (globalNext : G n Label SortName depth),
      source.Selects label sorts localNext ∧ characteristic hole localNext = some globalNext ∧
      target = relay ring label globalNext
  | _, .nil, _, _, _, _, built, picked => by
    simp [characteristicAlternatives] at built
    subst_vars
    cases picked
  | _, .cons label sorts first rest, _, _, _, _, built, picked => by
    cases active : characteristic hole first with
    | none => simp [characteristicAlternatives, active] at built
    | some loweredFirst =>
      cases inactive : characteristicAlternatives hole ring rest with
      | none => simp [characteristicAlternatives, active, inactive] at built
      | some loweredRest =>
        simp [characteristicAlternatives, active, inactive] at built
        subst_vars
        cases picked with
        | here => exact ⟨_, loweredFirst, .here, active, rfl⟩
        | there tail =>
          obtain ⟨next, converted, occurs, compiled, replay⟩ :=
            characteristicAlternatives_reflects hole ring inactive tail
          exact ⟨next, converted, .there occurs, compiled, replay⟩

private theorem characteristicAlternatives_selects (hole : Fin n) (ring : List (Channel (Fin n)))
    {rest : Scoped.Branches (Direction × Fin n) Label SortName depth}
    {output : Scoped.Branches (Channel (Fin n)) Label SortName depth}
    {label : Label} {sorts : List SortName} {next : L n Label SortName depth}
    (choice : Scoped.Branches.Selects label sorts next rest)
    (encoded : characteristicAlternatives hole ring rest = some output) :
    ∃ continuation, characteristic hole next = some continuation ∧
      Scoped.Branches.Selects label sorts (relay ring label continuation) output := by
  induction choice generalizing output with
  | here =>
    rename_i rest
    cases run : characteristic hole next with
    | none => simp [characteristicAlternatives, run] at encoded
    | some continuation =>
      cases tail : characteristicAlternatives hole ring rest with
      | none => simp [characteristicAlternatives, run, tail] at encoded
      | some lowered =>
        simp [characteristicAlternatives, run, tail] at encoded
        subst output
        exact ⟨continuation, rfl, .here⟩
  | there selected ih =>
    rename_i rest other payload before
    cases run : characteristic hole before with
    | none => simp [characteristicAlternatives, run] at encoded
    | some first =>
      cases tail : characteristicAlternatives hole ring rest with
      | none => simp [characteristicAlternatives, run, tail] at encoded
      | some lowered =>
        simp [characteristicAlternatives, run, tail] at encoded
        subst output
        obtain ⟨continuation, converted, receives⟩ := ih tail
        exact ⟨continuation, converted, .there receives⟩

/-- Every step at the hole corresponds to a global step followed by a relay
round, including when the local step unfolds recursion. -/
theorem characteristic_step (hole : Fin n) {before after : L n Label SortName depth}
    {global : G n Label SortName depth} {direction : Direction} {peer : Fin n}
    {label : Label} {sorts : List SortName}
    (move : Scoped.Local.Step direction peer label sorts before after)
    (encoded : characteristic hole before = some global) :
    ∃ (distinct : hole ≠ peer) (continuation : G n Label SortName depth),
      characteristic hole after = some continuation ∧
      Step (characteristicAction hole direction peer distinct label sorts) global
        (relay (relayRing hole peer) label continuation) := by
  induction move generalizing global with
  | @selectHead next rest =>
    by_cases distinct : hole ≠ peer
    · cases head : characteristic hole next with
      | none => simp [characteristic, distinct, head] at encoded
      | some continuation =>
        cases tail : characteristicAlternatives hole (relayRing hole peer) rest with
        | none => simp [characteristic, distinct, head, tail] at encoded
        | some lowered =>
          simp [characteristic, distinct, head, tail] at encoded
          subst global
          exact ⟨distinct, continuation, rfl, .selectHead⟩
    · simp [characteristic, distinct] at encoded
  | selectTail selected =>
    rename_i rest other payload first
    by_cases distinct : hole ≠ peer
    · cases head : characteristic hole first with
      | none => simp [characteristic, distinct, head] at encoded
      | some firstLowered =>
        cases tail : characteristicAlternatives hole (relayRing hole peer) rest with
        | none => simp [characteristic, distinct, head, tail] at encoded
        | some lowered =>
          simp [characteristic, distinct, head, tail] at encoded
          subst global
          obtain ⟨continuation, converted, choice⟩ :=
            characteristicAlternatives_selects hole _ selected tail
          exact ⟨distinct, continuation, converted, .selectTail choice⟩
    · simp [characteristic, distinct] at encoded
  | @unfold body _ _ ih =>
    cases run : characteristic hole body with
    | none => simp [characteristic, run] at encoded
    | some unfolded =>
      simp [characteristic, run] at encoded
      subst global
      obtain ⟨distinct, next, converted, moved⟩ := ih (characteristic_unfold hole run)
      exact ⟨distinct, next, converted, .unfold moved⟩

theorem characteristic_round (hole : Fin n) {before after : L n Label SortName depth}
    {global : G n Label SortName depth} {direction : Direction} {peer : Fin n}
    {label : Label} {sorts : List SortName}
    (move : Scoped.Local.Step direction peer label sorts before after)
    (encoded : characteristic hole before = some global) :
    ∃ (distinct : hole ≠ peer) (continuation : G n Label SortName depth),
      characteristic hole after = some continuation ∧
      Run Step (characteristicAction hole direction peer distinct label sorts ::
        (relayRing hole peer).map (relayMessage label)) global continuation := by
  obtain ⟨distinct, continuation, aligned, moved⟩ := characteristic_step hole move encoded
  exact ⟨distinct, continuation, aligned, .cons moved (relay_run _ _ _)⟩

private theorem relay_guarded (channels : List (Channel (Fin n))) (label : Label)
    (next : G n Label SortName depth) :
    (relay channels label next).guarded = next.guarded := by
  induction channels with
  | nil => rfl
  | cons first rest ih =>
    change (message (relayMessage label first) (relay rest label next)).guarded = next.guarded
    simpa [Term.guarded, Term.guardedFrom, Branches.guardedContinuations, message] using ih

private theorem relay_distinct [DecidableEq Label] (channels : List (Channel (Fin n))) (label : Label)
    (next : G n Label SortName depth) :
    (relay channels label next).distinctLabels = next.distinctLabels := by
  induction channels with
  | nil => rfl
  | cons first rest ih =>
    change (message (relayMessage label first) (relay rest label next)).distinctLabels = next.distinctLabels
    simpa [Term.distinctLabels, Branches.distinctAlternatives, Branches.labels, message] using ih

section Validation

variable [DecidableEq Label]

mutual
  private theorem characteristic_checks (hole : Fin n) :
      ∀ {depth : Nat} {type : L n Label SortName depth} {global : G n Label SortName depth},
      characteristic hole type = some global →
        (∀ flags, global.guardedFrom flags = type.guardedFrom flags) ∧
        global.distinctLabels = type.distinctLabels
    | _, .end, global, built => by simp [characteristic] at built; subst global; exact ⟨fun _ => rfl, rfl⟩
    | _, .var _, global, built => by simp [characteristic] at built; subst global; exact ⟨fun _ => rfl, rfl⟩
    | _, .mu body, global, built => by
      cases run : characteristic hole body with
      | none => simp [characteristic, run] at built
      | some lowered =>
        simp [characteristic, run] at built
        subst global
        obtain ⟨guarded, distinct⟩ := characteristic_checks hole run
        exact ⟨fun _ => guarded _, distinct⟩
    | _, .branch (direction, peer) label sorts next rest, global, built => by
      by_cases different : hole ≠ peer
      · cases head : characteristic hole next with
        | none => simp [characteristic, different, head] at built
        | some first =>
          cases tail : characteristicAlternatives hole (relayRing hole peer) rest with
          | none => simp [characteristic, different, head, tail] at built
          | some remaining =>
            simp [characteristic, different, head, tail] at built
            subst global
            obtain ⟨firstGuarded, firstDistinct⟩ := characteristic_checks hole head
            obtain ⟨restGuarded, restLabels, restDistinct⟩ := characteristicAlternatives_checks hole _ tail
            constructor
            · intro flags
              change ((relay (relayRing hole peer) label first).guarded && remaining.guarded) =
                (next.guarded && rest.guarded)
              rw [relay_guarded, restGuarded, Term.guarded, firstGuarded]
              rfl
            · simp [Term.distinctLabels, restLabels, relay_distinct, firstDistinct, restDistinct]
      · simp [characteristic, different] at built

  private theorem characteristicAlternatives_checks (hole : Fin n) (ring : List (Channel (Fin n))) :
      ∀ {depth : Nat} {rest : Scoped.Branches (Direction × Fin n) Label SortName depth}
        {lowered : Scoped.Branches (Channel (Fin n)) Label SortName depth},
      characteristicAlternatives hole ring rest = some lowered →
        lowered.guarded = rest.guarded ∧ lowered.labels = rest.labels ∧
        lowered.distinctAlternatives = rest.distinctAlternatives
    | _, .nil, lowered, built => by
      simp [characteristicAlternatives] at built
      subst lowered
      exact ⟨rfl, rfl, rfl⟩
    | _, .cons label sorts next rest, lowered, built => by
      cases head : characteristic hole next with
      | none => simp [characteristicAlternatives, head] at built
      | some first =>
        cases tail : characteristicAlternatives hole ring rest with
        | none => simp [characteristicAlternatives, head, tail] at built
        | some remaining =>
          simp [characteristicAlternatives, head, tail] at built
          subst lowered
          obtain ⟨firstGuarded, firstDistinct⟩ := characteristic_checks hole head
          obtain ⟨restGuarded, restLabels, restDistinct⟩ := characteristicAlternatives_checks hole ring tail
          refine ⟨?_, ?_, ?_⟩
          · rw [Branches.guarded_cons, Branches.guarded_cons, relay_guarded, restGuarded, Term.guarded, firstGuarded]
            rfl
          · simp [Branches.labels, restLabels]
          · simp [Branches.distinctAlternatives, relay_distinct, firstDistinct, restDistinct]
end

/-- The characteristic encoding preserves guardedness and uniqueness of labels. -/
theorem characteristic_preserves_validation (hole : Fin n) {type : L n Label SortName depth}
    {global : G n Label SortName depth} (encoded : characteristic hole type = some global) :
    global.guarded = type.guarded ∧ global.distinctLabels = type.distinctLabels := by
  obtain ⟨guarded, distinct⟩ := characteristic_checks hole encoded
  exact ⟨guarded _, distinct⟩

end Validation

end Mpst.Scoped.Global
