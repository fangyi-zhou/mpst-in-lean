import Mpst.Scoped.Async.Subtyping.ChannelOrder

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName : Type} [DecidableEq Role]

local notation "Act" => Action Role Label SortName
local notation "Linear" => Path Act

local instance (action : Act) (key : Direction × Role) : Decidable (action.OnChannel key) :=
  inferInstanceAs (Decidable (action.direction = key.1 ∧ action.peer = key.2))

/-- Count a direction and peer separately from all other actions. -/
def channelCount (key : Direction × Role) (trace : List Act) : Nat :=
  trace.countP fun action => decide (action.OnChannel key)

@[simp] theorem channelCount_nil (key : Direction × Role) :
    channelCount (Label := Label) (SortName := SortName) key [] = 0 := rfl

theorem channelCount_cons (key : Direction × Role) (action : Act) (rest : List Act) :
    channelCount key (action :: rest) = channelCount key rest + if action.OnChannel key then 1 else 0 := by
  simp [channelCount, List.countP_cons]

theorem channelCount_append (key : Direction × Role) (front back : List Act) :
    channelCount key (front ++ back) = channelCount key front + channelCount key back :=
  List.countP_append

private theorem channelCount_zero {key : Direction × Role} {trace : List Act}
    (away : ∀ action ∈ trace, ¬ action.OnChannel key) :
    channelCount key trace = 0 :=
  List.countP_eq_zero.mpr (fun action present => by simpa using away action present)

omit [DecidableEq Role] in
private theorem Action.overtakes_output {action barrier : Act}
    (output : barrier.direction = .send) (crosses : action.CanOvertake barrier) :
    action.direction = .send ∧ action.peer ≠ barrier.peer := by
  cases direction : action.direction <;> simp [Action.CanOvertake, output, direction] at crosses ⊢
  exact crosses

/-- As long as the performed prefix has not executed the designated
right-hand send, its receives must have matched strictly before that send.
The ordinal on the send channel identifies the barrier even for repeated
labels. -/
theorem Refines.receive_count_le_before_output {performed before : List Act}
    {leftTail rightTail : Linear} {barrier : Act} (peer : Role)
    (output : barrier.direction = .send)
    (refines : Refines (Path.prepend performed leftTail) (Path.prepend before (.cons barrier rightTail)))
    (unmatched : channelCount (.send, barrier.peer) performed ≤ channelCount (.send, barrier.peer) before) :
    channelCount (.receive, peer) performed ≤ channelCount (.receive, peer) before := by
  induction performed generalizing before rightTail with
  | nil => simp
  | cons action performed ih =>
    obtain ⟨skipped, tail, same, legal, _, continues⟩ := refines.step.match_of_cons
    have impossible_at_barrier (isBarrier : action = barrier) (samePrefix : before = skipped) : False := by
      subst action
      subst before
      have zero := channelCount_zero (key := (.send, barrier.peer)) (trace := skipped) (fun other present => by
        exact Action.off_channel_of_overtaken ⟨output, rfl⟩ (legal other present))
      rw [zero, channelCount_cons, ite_eq_left (show barrier.OnChannel (.send, barrier.peer) from ⟨output, rfl⟩)] at unmatched
      omega
    rcases Path.compare_prepended same.symm with ⟨extra, split, shape⟩ | ⟨extra, split, shape⟩
    · cases extra with
      | nil =>
        have same := Path.cons_injective shape
        exact (impossible_at_barrier same.1 (by simpa using split)).elim
      | cons first later =>
        obtain ⟨rfl, rfl⟩ := Path.cons_injective shape
        have next : Refines (Path.prepend performed leftTail)
            (Path.prepend (skipped ++ later) (.cons barrier rightTail)) := by
          rwa [Path.prepend_append]
        have beforeCount (key : Direction × Role) :
            channelCount key before =
              channelCount key (skipped ++ later) + if action.OnChannel key then 1 else 0 := by
          rw [split, channelCount_append, channelCount_cons, channelCount_append, Nat.add_assoc]
        have valid : channelCount (.send, barrier.peer) performed ≤ channelCount (.send, barrier.peer) (skipped ++ later) := by
          rw [channelCount_cons, beforeCount] at unmatched
          exact Nat.le_of_add_le_add_right unmatched
        have bound := ih next valid
        rw [channelCount_cons, beforeCount]
        exact Nat.add_le_add_right bound _
    · cases extra with
      | nil =>
        have same := Path.cons_injective shape
        exact (impossible_at_barrier same.1.symm (by simpa using split.symm)).elim
      | cons first later =>
        obtain ⟨rfl, rfl⟩ := Path.cons_injective shape
        have crossed := Action.overtakes_output output
          (legal barrier (split.symm ▸ List.mem_append_right _ List.mem_cons_self))
        have next : Refines (Path.prepend performed leftTail)
            (Path.prepend before (.cons barrier (Path.prepend later tail))) := by
          rwa [split, Path.prepend_append] at continues
        have otherSend : ¬ action.OnChannel (.send, barrier.peer) := fun on => crossed.2 on.2
        have notReceive : ¬ action.OnChannel (.receive, peer) := fun on => by
          exact Direction.noConfusion (crossed.1.symm.trans on.1)
        rw [channelCount_cons, ite_eq_right otherSend, Nat.add_zero] at unmatched
        rw [channelCount_cons, ite_eq_right notReceive, Nat.add_zero]
        exact ih next unmatched

/-- If the left side is about to receive while a right-hand send is still
unmatched, the matching receive is available in the prefix before that send. -/
theorem Refines.receive_count_lt_before_output {performed before : List Act}
    {leftTail rightTail : Linear} {incoming barrier : Act}
    (input : incoming.direction = .receive) (output : barrier.direction = .send)
    (refines : Refines (Path.prepend performed (.cons incoming leftTail))
      (Path.prepend before (.cons barrier rightTail)))
    (unmatched : channelCount (.send, barrier.peer) performed ≤ channelCount (.send, barrier.peer) before) :
    channelCount (.receive, incoming.peer) performed < channelCount (.receive, incoming.peer) before := by
  have full : Refines (Path.prepend (performed ++ [incoming]) leftTail) (Path.prepend before (.cons barrier rightTail)) := by
    rwa [Path.prepend_append]
  have noSend : ¬ incoming.OnChannel (.send, barrier.peer) := fun on => by
    exact Direction.noConfusion (input.symm.trans on.1)
  have room : channelCount (.send, barrier.peer) (performed ++ [incoming]) ≤ channelCount (.send, barrier.peer) before := by
    simpa [channelCount_append, channelCount_cons, noSend] using unmatched
  have enough := full.receive_count_le_before_output incoming.peer output room
  have active : incoming.OnChannel (.receive, incoming.peer) := ⟨input, rfl⟩
  rw [channelCount_append, channelCount_cons, channelCount_nil, ite_eq_left active, Nat.zero_add] at enough
  exact enough

private def channelActions (key : Direction × Role) (trace : List Act) : List Act :=
  trace.filter fun action => decide (action.OnChannel key)

private theorem channelActions_length (key : Direction × Role) (trace : List Act) :
    (channelActions key trace).length = channelCount key trace :=
  List.countP_eq_length_filter.symm

private theorem ChannelPrefix.of_prepend (key : Direction × Role) (actions : List Act) (tail : Linear) :
    ChannelPrefix key (Path.prepend actions tail) (channelActions key actions) := by
  induction actions with
  | nil => exact .empty
  | cons action rest ih =>
    change ChannelPrefix key (.cons action (Path.prepend rest tail)) (channelActions key (action :: rest))
    by_cases active : action.OnChannel key
    · simpa [channelActions, List.filter_cons, active] using ChannelPrefix.take active ih
    · simpa [channelActions, List.filter_cons, active] using ChannelPrefix.skip active ih

omit [DecidableEq Role] in
private theorem ChannelPrefix.compatible {key : Direction × Role} {source : Linear} {first last : List Act}
    (records : ChannelPrefix key source first) (also : ChannelPrefix key source last) :
    first <+: last ∨ last <+: first := by
  induction records generalizing last with
  | empty => exact .inl ⟨last, rfl⟩
  | @take path rest action active records ih =>
    cases last with
    | nil => exact .inr ⟨_, rfl⟩
    | cons selected remaining =>
      obtain ⟨sameHead, follows⟩ := (ChannelPrefix.cons_on active).mp also
      subst selected
      rcases ih follows with ⟨suffix, same⟩ | ⟨suffix, same⟩
      · exact .inl ⟨suffix, congrArg (action :: ·) same⟩
      · exact .inr ⟨suffix, congrArg (action :: ·) same⟩
  | skip off _ ih => exact ih ((ChannelPrefix.cons_off off).mp also)

omit [DecidableEq Role] in
private theorem ChannelPrefix.same_at {key : Direction × Role} {source : Linear} {first last : List Act}
    (records : ChannelPrefix key source first) (also : ChannelPrefix key source last)
    {index : Nat} (inFirst : index < first.length) (inLast : index < last.length) :
    first[index] = last[index] := by
  rcases records.compatible also with includes | includes
  · exact includes.getElem inFirst
  · exact (includes.getElem inLast).symm

private theorem channelActions_append_on {key : Direction × Role} {action : Act} (on : action.OnChannel key)
    (trace : List Act) :
    channelActions key (trace ++ [action]) = channelActions key trace ++ [action] := by
  simp [channelActions, List.filter_append, on]

private theorem ChannelPrefix.of_prepend_next {key : Direction × Role}
    {actions : List Act} {action : Act} {tail : Linear} (on : action.OnChannel key) :
    ChannelPrefix key (Path.prepend actions (.cons action tail)) (channelActions key actions ++ [action]) := by
  simpa only [Path.prepend_append, Path.prepend_cons, Path.prepend_nil, channelActions_append_on on] using
    ChannelPrefix.of_prepend key (actions ++ [action]) tail

private theorem next_of_channelPrefix {key : Direction × Role}
    {before observed : List Act} {action : Act} {tail : Linear}
    (enough : channelCount key before < channelCount key observed)
    (records : ChannelPrefix key (Path.prepend observed tail) (channelActions key before ++ [action])) :
    action = (channelActions key observed)[(channelActions key before).length]'(by
      simpa only [channelActions_length] using enough) := by
  have observedPrefix := ChannelPrefix.of_prepend key observed tail
  have found := records.same_at observedPrefix (index := (channelActions key before).length)
    (by simp) (by simpa only [channelActions_length] using enough)
  simpa only [List.getElem_concat_length rfl] using found

/-- Two refinements of paths sharing the same current prefixes must agree on
the next left action on a channel when the common right prefix already
contains its FIFO position. -/
theorem Refines.next_left_eq_of_right_prefix {left right : List Act} {a b : Act}
    {leftTailA leftTailB rightTailA rightTailB : Linear} {key : Direction × Role}
    (first : Refines (Path.prepend left (.cons a leftTailA)) (Path.prepend right rightTailA))
    (second : Refines (Path.prepend left (.cons b leftTailB)) (Path.prepend right rightTailB))
    (activeA : a.OnChannel key) (activeB : b.OnChannel key)
    (enough : channelCount key left < channelCount key right) : a = b := by
  have foundA := next_of_channelPrefix enough (first.channel_prefix_forward (ChannelPrefix.of_prepend_next activeA))
  have foundB := next_of_channelPrefix enough (second.channel_prefix_forward (ChannelPrefix.of_prepend_next activeB))
  exact foundA.trans foundB.symm

/-- A common left prefix likewise determines a next right action whose
FIFO position is in that prefix. -/
theorem Refines.next_right_eq_of_left_prefix {left right : List Act} {a b : Act}
    {leftTailA leftTailB rightTailA rightTailB : Linear} {key : Direction × Role}
    (first : Refines (Path.prepend left leftTailA) (Path.prepend right (.cons a rightTailA)))
    (second : Refines (Path.prepend left leftTailB) (Path.prepend right (.cons b rightTailB)))
    (activeA : a.OnChannel key) (activeB : b.OnChannel key)
    (enough : channelCount key right < channelCount key left) : a = b := by
  have foundA := next_of_channelPrefix enough (first.channel_prefix_backward (ChannelPrefix.of_prepend_next activeA))
  have foundB := next_of_channelPrefix enough (second.channel_prefix_backward (ChannelPrefix.of_prepend_next activeB))
  exact foundA.trans foundB.symm

/-- Under two refinements, a left input and a right output from common
prefixes cannot both change their labels. The relevant FIFO position is
already supplied by one of the prefixes. -/
theorem Refines.agree_at_input_or_output {left right : List Act} {inputA inputB outputA outputB : Act}
    {leftTailA leftTailB rightTailA rightTailB : Linear} {sender receiver : Role}
    (first : Refines (Path.prepend left (.cons inputA leftTailA)) (Path.prepend right (.cons outputA rightTailA)))
    (second : Refines (Path.prepend left (.cons inputB leftTailB)) (Path.prepend right (.cons outputB rightTailB)))
    (receivesA : inputA.OnChannel (.receive, sender)) (receivesB : inputB.OnChannel (.receive, sender))
    (sendsA : outputA.OnChannel (.send, receiver)) (sendsB : outputB.OnChannel (.send, receiver)) :
    inputA = inputB ∨ outputA = outputB := by
  rcases Nat.lt_or_ge (channelCount (.send, receiver) right) (channelCount (.send, receiver) left) with supplied | waits
  · exact .inr (first.next_right_eq_of_left_prefix second sendsA sendsB supplied)
  · have waitsAtOutput : channelCount (.send, outputA.peer) left ≤ channelCount (.send, outputA.peer) right := by
      simpa only [sendsA.2] using waits
    have readBefore := first.receive_count_lt_before_output receivesA.1 sendsA.1 waitsAtOutput
    rw [receivesA.2] at readBefore
    exact .inl (first.next_left_eq_of_right_prefix second receivesA receivesB readBefore)

/-- Within the indicated depth, a divergent pair of actions must use the
same channel in the specified direction. The second path must be able to
advance whenever the first path can at a common prefix. -/
def Path.ControlledPrefix (first second : Linear) (depth : Nat) (choices : Direction) : Prop :=
  ∀ (common : List Act) {action : Act} {firstTail secondRest : Linear}, common.length < depth →
    first = Path.prepend common (.cons action firstTail) →
    second = Path.prepend common secondRest →
    ∃ other tail, secondRest = .cons other tail ∧
      (action = other ∨ ∃ peer, action.OnChannel (choices, peer) ∧ other.OnChannel (choices, peer))

omit [DecidableEq Role] in
private theorem Path.ControlledPrefix.decompose {first second : Linear} {depth : Nat} {choices : Direction}
    (controlled : first.ControlledPrefix second depth choices) {actions : List Act}
    {firstTail : Linear} (shape : first = Path.prepend actions firstTail) (inside : actions.length ≤ depth) :
    (∃ tail, second = Path.prepend actions tail) ∨
      ∃ (common later : List Act) (action other : Act) (tail : Linear) (peer : Role),
        actions = common ++ action :: later ∧ second = Path.prepend common (.cons other tail) ∧
          action ≠ other ∧ action.OnChannel (choices, peer) ∧ other.OnChannel (choices, peer) := by
  have split (before remaining : List Act) (secondTail : Linear)
      (divides : actions = before ++ remaining) (agrees : second = Path.prepend before secondTail) :
      (∃ tail, second = Path.prepend actions tail) ∨
        ∃ (common later : List Act) (action other : Act) (tail : Linear) (peer : Role),
          actions = common ++ action :: later ∧ second = Path.prepend common (.cons other tail) ∧
            action ≠ other ∧ action.OnChannel (choices, peer) ∧ other.OnChannel (choices, peer) := by
    induction remaining generalizing before secondTail with
    | nil => exact .inl ⟨secondTail, by simpa only [divides, List.append_nil] using agrees⟩
    | cons action rest ih =>
      have short : before.length < depth := by
        rw [divides, List.length_append, List.length_cons] at inside
        omega
      have firstShape : first = Path.prepend before (.cons action (Path.prepend rest firstTail)) := by
        rw [shape, divides, Path.prepend_append, Path.prepend_cons]
      obtain ⟨other, tail, rfl, available⟩ := controlled before short firstShape agrees
      by_cases same : action = other
      · subst other
        have extended : actions = (before ++ [action]) ++ rest := by
          simpa only [List.append_assoc, List.singleton_append] using divides
        have agrees' : second = Path.prepend (before ++ [action]) tail := by
          simpa only [Path.prepend_append, Path.prepend_cons, Path.prepend_nil] using agrees
        exact ih (before ++ [action]) tail extended agrees'
      · obtain ⟨peer, firstOn, secondOn⟩ := available.resolve_left same
        exact .inr ⟨before, rest, action, other, tail, peer, divides, agrees, same, firstOn, secondOn⟩
  exact split [] actions second rfl rfl

/-- A finite right prefix of one refinement is forced in another
refinement when the paths share the choices of the left sender and
the right receiver within the indicated depths. The chosen left prefix
only needs to supply every send of the right prefix in FIFO order. -/
theorem Refines.forces_covered_right_prefix {left right : List Act}
    {leftTail rightTail secondLeft secondRight : Linear}
    (first : Refines (Path.prepend left leftTail) (Path.prepend right rightTail))
    (second : Refines secondLeft secondRight)
    (leftChoices : (Path.prepend left leftTail).ControlledPrefix secondLeft left.length .receive)
    (rightChoices : (Path.prepend right rightTail).ControlledPrefix secondRight right.length .send)
    (covers : ∀ peer, channelCount (.send, peer) right ≤ channelCount (.send, peer) left) :
    ∃ suffix, secondRight = Path.prepend right suffix := by
  rcases rightChoices.decompose rfl (Nat.le_refl _) with valid |
    ⟨rightBefore, rightLater, outputA, outputB, following, receiver, takesRight, otherRight, disagreeRight, sendsA, sendsB⟩
  · exact valid
  have shownRight : Path.prepend right rightTail =
      Path.prepend rightBefore (.cons outputA (Path.prepend rightLater rightTail)) := by
    rw [takesRight, Path.prepend_append, Path.prepend_cons]
  rw [shownRight] at first
  rw [otherRight] at second
  rcases leftChoices.decompose rfl (Nat.le_refl _) with ⟨leftRest, otherLeft⟩ |
    ⟨leftBefore, leftLater, inputA, inputB, rest, sender, takesLeft, otherLeft, disagreeLeft, receivesA, receivesB⟩
  · rw [otherLeft] at second
    have covered := covers receiver
    rw [takesRight, channelCount_append, channelCount_cons, ite_eq_left sendsA] at covered
    have enough : channelCount (.send, receiver) rightBefore < channelCount (.send, receiver) left := by omega
    exact (disagreeRight (first.next_right_eq_of_left_prefix second sendsA sendsB enough)).elim
  · have shownLeft : Path.prepend left leftTail =
        Path.prepend leftBefore (.cons inputA (Path.prepend leftLater leftTail)) := by
      rw [takesLeft, Path.prepend_append, Path.prepend_cons]
    rw [shownLeft] at first
    rw [otherLeft] at second
    rcases first.agree_at_input_or_output second receivesA receivesB sendsA sendsB with equal | equal
    · exact (disagreeLeft equal).elim
    · exact (disagreeRight equal).elim

private theorem ChannelPrefix.length_le_of_finite {key : Direction × Role}
    {actions trace : List Act} (recorded : ChannelPrefix key (Path.prepend actions .end) trace) :
    trace.length ≤ channelCount key actions := by
  induction actions generalizing trace with
  | nil =>
    cases trace with
    | nil => simp
    | cons first rest =>
      obtain ⟨_, _, _, impossible, _⟩ := recorded.mem_occurs List.mem_cons_self
      cases impossible
  | cons action rest ih =>
    rw [channelCount_cons]
    by_cases active : action.OnChannel key
    · rw [ite_eq_left active]
      cases trace with
      | nil => simp
      | cons first later =>
        have shorter := ih ((ChannelPrefix.cons_on active).mp recorded).2
        simp only [List.length_cons]
        omega
    · rw [ite_eq_right active, Nat.add_zero]
      exact ih ((ChannelPrefix.cons_off active).mp recorded)

/-- Every finite right prefix of a refinement has a finite left prefix
that supplies all of its sends on their respective channels. -/
theorem Refines.exists_left_prefix_covering_sends {left : Linear} {right : List Act} {rightTail : Linear}
    (related : Refines left (Path.prepend right rightTail)) :
    ∃ actions tail, left = Path.prepend actions tail ∧
      ∀ peer, channelCount (.send, peer) right ≤ channelCount (.send, peer) actions := by
  have onePeer (peer : Role) : ∃ actions tail, left = Path.prepend actions tail ∧
      channelCount (.send, peer) right ≤ channelCount (.send, peer) actions := by
    have rightPrefix := ChannelPrefix.of_prepend (.send, peer) right rightTail
    obtain ⟨actions, tail, shape, recorded⟩ := (related.channel_prefix_backward rightPrefix).finite_cut
    exact ⟨actions, tail, shape, by simpa only [channelActions_length] using recorded.length_le_of_finite⟩
  have listed (peers : List Role) : ∃ actions tail, left = Path.prepend actions tail ∧
      ∀ peer ∈ peers, channelCount (.send, peer) right ≤ channelCount (.send, peer) actions := by
    induction peers with
    | nil => exact ⟨[], left, rfl, by simp⟩
    | cons peer rest ih =>
      obtain ⟨front, tail, first, covered⟩ := onePeer peer
      obtain ⟨other, restTail, last, coversRest⟩ := ih
      rcases Path.compare_prepended (first.symm.trans last) with ⟨extra, rfl, _⟩ | ⟨extra, rfl, _⟩
      · refine ⟨_, _, last, ?_⟩
        intro who present
        rcases List.mem_cons.mp present with rfl | inRest
        · rw [channelCount_append]
          omega
        · exact coversRest _ inRest
      · refine ⟨_, _, first, ?_⟩
        intro who present
        rcases List.mem_cons.mp present with rfl | inRest
        · exact covered
        · have enough := coversRest _ inRest
          rw [channelCount_append]
          omega
  obtain ⟨actions, tail, shape, covers⟩ := listed (right.map Action.peer)
  refine ⟨actions, tail, shape, fun peer => ?_⟩
  by_cases present : peer ∈ right.map Action.peer
  · exact covers peer present
  · have zero : channelCount (.send, peer) right = 0 := channelCount_zero (fun action member on => by
      apply present
      exact List.mem_map.mpr ⟨action, member, on.2⟩)
    simp [zero]

/-- A right prefix of a successful refinement depends on bounded prefixes
of the sender's choices on the left and the receiver's choices on the
right. The bound on the right is the length of the requested prefix. -/
theorem Refines.finite_right_prefix_forcing {left : Linear} {right : List Act} {rightTail : Linear}
    (related : Refines left (Path.prepend right rightTail)) :
    ∃ actions tail, left = Path.prepend actions tail ∧
      ∀ {secondLeft secondRight : Linear}, Refines secondLeft secondRight →
        left.ControlledPrefix secondLeft actions.length .receive →
        (Path.prepend right rightTail).ControlledPrefix secondRight right.length .send →
        ∃ suffix, secondRight = Path.prepend right suffix := by
  obtain ⟨actions, tail, rfl, covers⟩ := related.exists_left_prefix_covering_sends
  exact ⟨actions, tail, rfl, fun refined leftChoices rightChoices =>
    related.forces_covered_right_prefix refined leftChoices rightChoices covers⟩

end Mpst.Scoped.Local.Async
