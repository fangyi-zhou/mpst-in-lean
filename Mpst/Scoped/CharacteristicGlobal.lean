import Mpst.Scoped.Reduction
import Mpst.Scoped.Local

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
        let channel : Channel (Fin n) := match direction with
          | .send => ⟨hole, peer, distinct⟩
          | .receive => ⟨peer, hole, distinct.symm⟩
        let ring := relayRing hole peer
        let head ← characteristic hole next
        let tail ← characteristicAlternatives hole ring rest
        return .branch channel label sorts (relay ring label head) tail
      else none

  private def characteristicAlternatives (hole : Fin n) (ring : List (Channel (Fin n))) :
      {depth : Nat} → Scoped.Branches (Direction × Fin n) Label SortName depth →
      Option (Scoped.Branches (Channel (Fin n)) Label SortName depth)
    | _, .nil => some .nil
    | _, .cons label sorts next rest => do
      let continuation ← characteristic hole next
      return .cons label sorts (relay ring label continuation) (← characteristicAlternatives hole ring rest)
end

end Mpst.Scoped.Global
