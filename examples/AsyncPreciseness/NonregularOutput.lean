import Mpst.Scoped.Async.Subtyping.ChannelOrder
import Mpst.Scoped.Async.Pruning.Support
import Mpst.Scoped.Async.Subtyping.RegularDecomposition

namespace Mpst.Examples.AsyncPreciseness.NonregularOutput

open Scoped (Local)
open Scoped.Local (Alternative Head)
open Scoped.Local.Async

private def Doubles (word : Nat → Bool) : Prop :=
  ∀ i, word (2 * i) = word i ∧ word (2 * i + 1) = !(word i)

private def PeriodFrom (word : Nat → Bool) (start period : Nat) : Prop :=
  ∀ i, start ≤ i → word (i + period) = word i

private def thueMorse (i : Nat) : Bool :=
  if i = 0 then false
  else if i % 2 = 0 then thueMorse (i / 2) else !(thueMorse (i / 2))
termination_by i
decreasing_by all_goals omega

private theorem thueMorse_doubles : Doubles thueMorse := by
  intro i
  constructor
  · by_cases zero : i = 0
    · subst i
      rfl
    · rw [thueMorse, ite_eq_right (by omega), ite_eq_left (by omega)]
      congr 1
      omega
  · rw [thueMorse, ite_eq_right (by omega), ite_eq_right (by omega)]
    congr 2
    omega

private theorem doubles_has_no_positive_period {word : Nat → Bool} (doubles : Doubles word)
    {period : Nat} (positive : 0 < period) (start : Nat) : ¬ PeriodFrom word start period := by
  induction period using Nat.strongRecOn generalizing start with
  | ind period ih =>
    intro repeats
    let half := period / 2
    by_cases even : period % 2 = 0
    · apply ih half (by dsimp [half]; omega) (by dsimp [half]; omega) start
      intro i beyond
      have equality := repeats (2 * i) (by omega)
      have doubled : 2 * i + period = 2 * (i + half) := by dsimp [half]; omega
      rw [doubled, (doubles _).1, (doubles _).1] at equality
      exact equality
    · have adjacent (i : Nat) (beyond : start ≤ i) : word (i + half + 1) = word (i + half) := by
        have fromEven := repeats (2 * i) (by omega)
        have fromOdd := repeats (2 * i + 1) (by omega)
        have oddIndex : 2 * i + period = 2 * (i + half) + 1 := by dsimp [half]; omega
        have evenIndex : 2 * i + 1 + period = 2 * (i + half + 1) := by dsimp [half]; omega
        rw [oddIndex, (doubles _).2, (doubles _).1] at fromEven
        rw [evenIndex, (doubles _).1, (doubles _).2] at fromOdd
        rw [fromOdd, ← fromEven]
        cases word (i + half) <;> rfl
      let j := start + half
      have next := adjacent (2 * j - half) (by dsimp [j]; omega)
      have index : 2 * j - half + half = 2 * j := by dsimp [j]; omega
      rw [index, (doubles j).2, (doubles j).1] at next
      cases bit : word j <;> simp [bit] at next

private abbrev Peer := Fin 3
private abbrev Event := Action Peer Bool Unit
private abbrev Linear := Path Event

private def control : Peer := 0
private def check : Peer := 1
private def data : Peer := 2

private def send (peer : Peer) (bit : Bool) : Event := ⟨.send, peer, bit, []⟩

-- A run chooses a channel, emits its next bit, and advances that channel.
private structure Machine (State : Type) where
  peer : State → Peer
  step : State → Bool → State

private abbrev Counters := Peer → Nat

private def bump (counts : Counters) (peer : Peer) : Counters :=
  fun p => if p = peer then counts p + 1 else counts p

private def bits (word : Nat → Bool) (peer : Peer) : Nat → Bool :=
  if peer = data then fun _ => false else word

private abbrev RunState (State : Type) := State × Counters

private def Machine.advance {State : Type} (machine : Machine State) (word : Nat → Bool)
    (here : RunState State) : Event × RunState State :=
  let peer := machine.peer here.1
  let bit := bits word peer (here.2 peer)
  (send peer bit, machine.step here.1 bit, bump here.2 peer)

private def Machine.path {State : Type} (machine : Machine State) (word : Nat → Bool)
    (here : RunState State) : Linear :=
  Path.unfold (some ∘ machine.advance word) here

private theorem Machine.path_cons {State : Type} (machine : Machine State) (word : Nat → Bool)
    (here : RunState State) :
    machine.path word here = .cons (machine.advance word here).1
      (machine.path word (machine.advance word here).2) := by
  conv => lhs; rw [Path.eq_cons (show (machine.path word here).atIndex 0 =
    some (machine.advance word here).1 from rfl)]
  exact congrArg (Path.cons _) (Path.unfold_tail (advance := some ∘ machine.advance word) rfl)

private def Machine.run {State : Type} (machine : Machine State) (word : Nat → Bool) :
    Nat → RunState State → RunState State
  | 0, here => here
  | n + 1, here => machine.run word n (machine.advance word here).2

private theorem Machine.run_add {State : Type} (machine : Machine State) (word : Nat → Bool)
    (i j : Nat) (here : RunState State) :
    machine.run word (i + j) here = machine.run word j (machine.run word i here) := by
  induction i generalizing here with
  | zero => simp [Machine.run]
  | succ i ih => rw [show i + 1 + j = (i + j) + 1 by omega, Machine.run, Machine.run, ih]

private theorem Machine.path_at {State : Type} (machine : Machine State) (word : Nat → Bool)
    (n : Nat) (here : RunState State) :
    (machine.path word here).atIndex n = some (machine.advance word (machine.run word n here)).1 := by
  induction n generalizing here with
  | zero => rfl
  | succ n ih =>
    rw [machine.path_cons]
    exact ih _

private def channelBits (word : Nat → Bool) (peer : Peer) (offset : Nat) : Nat → List Event
  | 0 => []
  | n + 1 => send peer (bits word peer offset) :: channelBits word peer (offset + 1) n

private theorem Machine.prefix_sound {State : Type} (machine : Machine State) (word : Nat → Bool)
    {here : RunState State} {peer : Peer} {trace : List Event}
    (seen : ChannelPrefix (.send, peer) (machine.path word here) trace) :
    trace = channelBits word peer (here.2 peer) trace.length := by
  generalize shape : machine.path word here = path at seen
  induction seen generalizing here with
  | empty => rfl
  | @take rest tail action on seen ih =>
    rw [machine.path_cons] at shape
    obtain ⟨same, later⟩ := Path.cons_injective shape
    subst action
    have atPeer : machine.peer here.1 = peer := on.2
    have offset : (machine.advance word here).2.2 peer = here.2 peer + 1 := by
      simp [Machine.advance, bump, atPeer]
    have suffix := ih later
    rw [offset] at suffix
    simpa [Machine.advance, atPeer, channelBits] using
      congrArg (send peer (bits word peer (here.2 peer)) :: ·) suffix
  | @skip rest trace action off seen ih =>
    rw [machine.path_cons] at shape
    obtain ⟨same, later⟩ := Path.cons_injective shape
    subst action
    have away : machine.peer here.1 ≠ peer := fun equal => off ⟨rfl, equal⟩
    have offset : (machine.advance word here).2.2 peer = here.2 peer := by
      simp [Machine.advance, bump, Ne.symm away]
    have suffix := ih later
    rwa [offset] at suffix

private def Machine.Cofinal {State : Type} (machine : Machine State) (word : Nat → Bool)
    (here : RunState State) (peer : Peer) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ machine.peer (machine.run word m here).1 = peer

private theorem Machine.cofinal_after {State : Type} {machine : Machine State} {word : Nat → Bool}
    {here : RunState State} {peer : Peer} (cofinal : machine.Cofinal word here peer) (i : Nat) :
    machine.Cofinal word (machine.run word i here) peer := by
  intro n
  obtain ⟨m, before, sends⟩ := cofinal (i + n)
  have equal : m = i + (m - i) := by omega
  refine ⟨m - i, by omega, ?_⟩
  rwa [← Machine.run_add, ← equal]

private theorem Machine.prefix_complete {State : Type} (machine : Machine State) (word : Nat → Bool)
    {here : RunState State} {peer : Peer} (cofinal : machine.Cofinal word here peer) (length : Nat) :
    ChannelPrefix (.send, peer) (machine.path word here) (channelBits word peer (here.2 peer) length) := by
  induction length generalizing here with
  | zero => exact .empty
  | succ length ih =>
    obtain ⟨n, _, found⟩ := cofinal 0
    induction n generalizing here with
    | zero | succ n search =>
      rw [machine.path_cons]
      have tail := Machine.cofinal_after cofinal 1
      by_cases on : machine.peer here.1 = peer
      · have offset : (machine.advance word here).2.2 peer = here.2 peer + 1 := by
          simp [Machine.advance, bump, on]
        have remaining := ih tail
        change ChannelPrefix (.send, peer) (machine.path word (machine.advance word here).2)
          (channelBits word peer ((machine.advance word here).2.2 peer) length) at remaining
        rw [offset] at remaining
        have takes : (machine.advance word here).1 = send peer (bits word peer (here.2 peer)) := by
          simp [Machine.advance, on]
        rw [takes]
        exact .take ⟨rfl, rfl⟩ remaining
      · first
        | exact (on found).elim
        | have offset : (machine.advance word here).2.2 peer = here.2 peer := by
            simp [Machine.advance, bump, Ne.symm on]
          have remaining := search tail (Nat.zero_le n) found
          change ChannelPrefix (.send, peer) (machine.path word (machine.advance word here).2)
            (channelBits word peer ((machine.advance word here).2.2 peer) (length + 1)) at remaining
          rw [offset] at remaining
          exact .skip (fun equal => on equal.2) remaining

private inductive Schedule
  | readControl
  | checkEven (bit : Bool)
  | checkOdd (bit : Bool)
  | fairControl
  | fairCheck
  | fairData
  deriving DecidableEq

private def scheduler : Machine Schedule where
  peer
    | .readControl | .fairControl => control
    | .checkEven _ | .checkOdd _ | .fairCheck => check
    | .fairData => data
  step
    | .readControl, bit => .checkEven bit
    | .checkEven want, bit => if bit = want then .checkOdd want else .fairControl
    | .checkOdd want, bit => if bit = !want then .readControl else .fairControl
    | .fairControl, _ => .fairCheck
    | .fairCheck, _ => .fairData
    | .fairData, _ => .fairControl

private def chooseBits {State : Type} (peer : Peer) (step : Bool → State) :
    Head Peer Bool Unit State :=
  .choice .send peer ⟨false, [], step false⟩ [⟨true, [], step true⟩]

private def schedulerGraph : Local.Graph Peer Bool Unit where
  State := Schedule
  states := [.readControl, .checkEven false, .checkEven true, .checkOdd false, .checkOdd true,
    .fairControl, .fairCheck, .fairData]
  allStates := by rintro (_ | (_ | _) | (_ | _) | _ | _ | _) <;> decide
  stateEq := inferInstance
  start := .readControl
  head
    | .fairData => .choice .send data ⟨false, [], .fairControl⟩ []
    | state => chooseBits (scheduler.peer state) (scheduler.step state)

private def initialCounts : Counters := fun _ => 0
private def schedulerStart : RunState Schedule := (.readControl, initialCounts)

private theorem scheduler_follows (word : Nat → Bool) :
    Follows schedulerGraph.observe schedulerGraph.start (scheduler.path word schedulerStart) := by
  apply Follows.of_unfold (some ∘ scheduler.advance word) Prod.fst ?_ schedulerStart
  rintro ⟨state, counts⟩
  apply schedulerGraph.observed_step.mpr
  cases state <;> first
    | exact .choose List.mem_cons_self
    | generalize bit : bits word (scheduler.peer _) (counts (scheduler.peer _)) = b
      cases b <;>
        first | exact .choose List.mem_cons_self | exact .choose (List.mem_cons_of_mem _ List.mem_cons_self)

private def Schedule.Fair : Schedule → Prop
  | .fairControl | .fairCheck | .fairData => True
  | _ => False

private theorem scheduler_fair_after (word : Nat → Bool) (n : Nat) (here : RunState Schedule)
    (fair : here.1.Fair) : (scheduler.run word n here).1.Fair := by
  induction n generalizing here with
  | zero => exact fair
  | succ n ih =>
    apply ih
    rcases here with ⟨state, counts⟩
    cases state <;> first | exact fair | exact fair.elim

private theorem scheduler_fair_cofinal (word : Nat → Bool) {here : RunState Schedule}
    (fair : here.1.Fair) (peer : Peer) : scheduler.Cofinal word here peer := by
  intro n
  have current := scheduler_fair_after word n here fair
  rcases atN : scheduler.run word n here with ⟨state, counts⟩
  rw [atN] at current
  suffices ∃ extra, scheduler.peer (scheduler.run word extra (state, counts)).1 = peer by
    obtain ⟨extra, found⟩ := this
    refine ⟨n + extra, by omega, ?_⟩
    rwa [Machine.run_add, atN]
  cases state <;> first
    | exact current.elim
    | have choices : peer = control ∨ peer = check ∨ peer = data := by
        have below := peer.isLt
        have shape : peer.val = 0 ∨ peer.val = 1 ∨ peer.val = 2 := by omega
        rcases shape with v | v | v <;> simp [Fin.ext_iff, control, check, data, v]
      rcases choices with rfl | rfl | rfl <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

private theorem scheduler_check_step (word : Nat → Bool) (i : Nat) (counts : Counters)
    (q : counts control = i) (r : counts check = 2 * i) :
    let after := scheduler.run word 3 (.readControl, counts)
    (word (2 * i) = word i ∧ word (2 * i + 1) = !(word i) →
      after.1 = .readControl ∧ after.2 control = i + 1 ∧ after.2 check = 2 * (i + 1)) ∧
    (¬ (word (2 * i) = word i ∧ word (2 * i + 1) = !(word i)) → after.1.Fair) := by
  have distinct : control ≠ check := by decide
  have controlData : control ≠ data := by decide
  have checkData : check ≠ data := by decide
  by_cases even : word (2 * i) = word i
  · by_cases odd : word (2 * i + 1) = !(word i)
    · simp [Machine.run, Machine.advance, scheduler, bump, bits, controlData, checkData,
        Ne.symm distinct, distinct, q, r, even, odd, Nat.mul_add]
    · simp [Machine.run, Machine.advance, scheduler, bump, bits, controlData, checkData,
        Ne.symm distinct, q, r, even, odd, Schedule.Fair]
  · simp [Machine.run, Machine.advance, scheduler, bump, bits, controlData, checkData,
      Ne.symm distinct, q, r, even, Schedule.Fair]

private theorem scheduler_round (word : Nat → Bool) (i : Nat) :
    let here := scheduler.run word (3 * i) schedulerStart
    here.1.Fair ∨ (here.1 = .readControl ∧ here.2 control = i ∧ here.2 check = 2 * i) := by
  induction i with
  | zero => exact .inr ⟨rfl, rfl, rfl⟩
  | succ i ih =>
    rw [show 3 * (i + 1) = 3 * i + 3 by omega, Machine.run_add]
    generalize h : scheduler.run word (3 * i) schedulerStart = here at ih ⊢
    rcases ih with fair | ⟨reads, q, r⟩
    · exact .inl (scheduler_fair_after word 3 here fair)
    · obtain ⟨state, counts⟩ := here
      change state = Schedule.readControl at reads
      subst state
      have step := scheduler_check_step word i counts q r
      by_cases valid : word (2 * i) = word i ∧ word (2 * i + 1) = !(word i)
      · exact .inr (step.1 valid)
      · exact .inl (step.2 valid)

private theorem scheduler_eventually_fair (word : Nat → Bool) (invalid : ¬ Doubles word) :
    ∃ n, (scheduler.run word n schedulerStart).1.Fair := by
  classical
  obtain ⟨i, fails⟩ := Classical.not_forall.mp invalid
  let here := scheduler.run word (3 * i) schedulerStart
  have round : here.1.Fair ∨ (here.1 = .readControl ∧ here.2 control = i ∧ here.2 check = 2 * i) :=
    scheduler_round word i
  rcases round with fair | ⟨reads, q, r⟩
  · exact ⟨3 * i, fair⟩
  · refine ⟨3 * i + 3, ?_⟩
    rw [Machine.run_add]
    change (scheduler.run word 3 here).1.Fair
    have same : here = (.readControl, here.2) := Prod.ext reads rfl
    exact same ▸ (scheduler_check_step word i here.2 q r).2 fails

private theorem scheduler_checks (word : Nat → Bool) (valid : Doubles word) (i : Nat) :
    let here := scheduler.run word (3 * i) schedulerStart
    here.1 = .readControl ∧ here.2 control = i ∧ here.2 check = 2 * i := by
  induction i with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ i ih =>
    rw [show 3 * (i + 1) = 3 * i + 3 by omega, Machine.run_add]
    generalize h : scheduler.run word (3 * i) schedulerStart = here at ih ⊢
    obtain ⟨state, counts⟩ := here
    obtain ⟨reads, q, r⟩ := ih
    change state = Schedule.readControl at reads
    subst state
    exact (scheduler_check_step word i counts q r).1 (valid i)

private theorem scheduler_check_cofinal (word : Nat → Bool) (valid : Doubles word) :
    scheduler.Cofinal word schedulerStart control ∧ scheduler.Cofinal word schedulerStart check := by
  constructor
  · intro n
    refine ⟨3 * n, by omega, ?_⟩
    rw [(scheduler_checks word valid n).1]
    rfl
  · intro n
    refine ⟨3 * n + 1, by omega, ?_⟩
    rw [Machine.run_add]
    simp only [Machine.run, Machine.advance, (scheduler_checks word valid n).1]
    rfl

private theorem scheduler_check_avoids_data (word : Nat → Bool) (valid : Doubles word)
    (n : Nat) : scheduler.peer (scheduler.run word n schedulerStart).1 ≠ data := by
  let i := n / 3
  let here := scheduler.run word (3 * i) schedulerStart
  have active := scheduler_checks word valid i
  change here.1 = .readControl ∧ here.2 control = i ∧ here.2 check = 2 * i at active
  obtain ⟨reads, q, r⟩ := active
  rw [show n = 3 * i + n % 3 by dsimp [i]; omega, Machine.run_add]
  change scheduler.peer (scheduler.run word (n % 3) here).1 ≠ data
  have rem : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  have controlData : control ≠ data := by decide
  have checkData : check ≠ data := by decide
  have distinct : control ≠ check := by decide
  rcases rem with zero | one | two
  · simpa [zero, Machine.run, reads, scheduler] using controlData
  · simpa [one, Machine.run, Machine.advance, reads, scheduler] using checkData
  · simp only [two, Machine.run, Machine.advance, reads, scheduler, bits, controlData,
      checkData, ite_false, bump, Ne.symm distinct, q, r, (valid i).1, ite_true]
    exact checkData

private inductive Producer
  | control
  | check (bit : Bool)
  | data
  deriving DecidableEq

private def producer : Machine Producer where
  peer
    | .control => control
    | .check _ => check
    | .data => data
  step
    | .control, bit => .check bit
    | .check _, _ => .data
    | .data, _ => .control

private def producerGraph : Local.Graph Peer Bool Unit where
  State := Producer
  states := [.control, .check false, .check true, .data]
  allStates := by rintro (_ | (_ | _) | _) <;> decide
  stateEq := inferInstance
  start := .control
  head
    | .control => chooseBits control .check
    | .check bit => .choice .send check ⟨bit, [], .data⟩ []
    | .data => .choice .send data ⟨false, [], .control⟩ []

private theorem producer_label_deterministic : producerGraph.WellFormed := by
  rintro (_ | (_ | _) | _) <;> decide

private def producerStart : RunState Producer := (.control, initialCounts)

private def producerHeads (word : Nat → Bool) (seed : RunState Producer) :
    Head Peer Bool Unit (RunState Producer) :=
  let (action, next) := producer.advance word seed
  .choice .send action.peer ⟨action.label, [], next⟩ []

private def ProducerAligned (word : Nat → Bool) (seed : RunState Producer) : Prop :=
  match seed.1 with
  | .control | .data => seed.2 control = seed.2 check
  | .check bit => seed.2 control = seed.2 check + 1 ∧ bit = word (seed.2 check)

private theorem producer_alignment (word : Nat → Bool) (seed : RunState Producer)
    (aligned : ProducerAligned word seed) :
    ProducerAligned word (producer.advance word seed).2 := by
  have distinct : control ≠ check := by decide
  have controlData : control ≠ data := by decide
  have checkData : check ≠ data := by decide
  obtain ⟨state, counters⟩ := seed
  cases state <;>
    simp [ProducerAligned, producer, Machine.advance, bits, controlData, checkData,
      Ne.symm distinct, distinct, bump] at aligned ⊢ <;> simp [*]

private theorem producer_prunes (word : Nat → Bool) :
    ∃ output, Prunes .send producerGraph.observe producerGraph.start output ∧
      Follows Tree.observes output (producer.path word producerStart) := by
  let output := Tree.ofHeads (producerHeads word)
  let related (state : Producer) (seed : RunState Producer) :=
    state = seed.1 ∧ ProducerAligned word seed
  refine ⟨output producerStart, Prunes.of_coalgebra .send (producerHeads word) related ?_ ⟨rfl, rfl⟩, ?_⟩
  · intro original seed linked
    obtain ⟨state, counts⟩ := seed
    obtain ⟨same, aligned⟩ := linked
    subst original
    refine ⟨producerGraph.head state, rfl, ?_⟩
    let next := (producer.advance word (state, counts)).2
    have continues : related next.1 next := ⟨rfl, producer_alignment word _ aligned⟩
    have controlData : control ≠ data := by decide
    have checkData : check ≠ data := by decide
    cases state with
    | control =>
      cases bit : word (counts control)
      all_goals
        simp [producerHeads, Machine.advance, producer, bits, controlData, bit, send]
        simp [next, Machine.advance, producer, bits, controlData, bit] at continues
        apply Pruning.Rule.select
        intro alt member
        obtain rfl := List.mem_singleton.mp member
        first
        | exact ⟨_, List.mem_cons_self, rfl, rfl, continues⟩
        | exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, rfl, continues⟩
    | check bit =>
      change counts control = counts check + 1 ∧ bit = word (counts check) at aligned
      simp [producerHeads, Machine.advance, producer, bits, checkData, ← aligned.2, send]
      apply Pruning.Rule.select
      intro alt member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨_, List.mem_cons_self, rfl, rfl, continues⟩
    | data =>
      apply Pruning.Rule.select
      intro alt member
      obtain rfl := List.mem_singleton.mp member
      exact ⟨_, List.mem_cons_self, rfl, rfl, continues⟩
  · apply Follows.of_unfold (some ∘ producer.advance word) output ?_ producerStart
    intro seed
    exact ⟨_, Tree.head_ofHeads (producerHeads word) seed, .choose List.mem_cons_self⟩

private theorem producer_cofinal (word : Nat → Bool) (peer : Peer) :
    producer.Cofinal word producerStart peer := by
  intro n
  rcases atN : producer.run word n producerStart with ⟨state, counts⟩
  suffices ∃ extra, producer.peer (producer.run word extra (state, counts)).1 = peer by
    obtain ⟨extra, found⟩ := this
    refine ⟨n + extra, by omega, ?_⟩
    rwa [Machine.run_add, atN]
  have choices : peer = control ∨ peer = check ∨ peer = data := by
    have below := peer.isLt
    have shape : peer.val = 0 ∨ peer.val = 1 ∨ peer.val = 2 := by omega
    rcases shape with v | v | v <;> simp [Fin.ext_iff, control, check, data, v]
  cases state <;> rcases choices with rfl | rfl | rfl <;>
    first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩

private theorem producer_block {path : Linear}
    (follows : Follows producerGraph.observe .control path) :
    ∃ bit rest, path = .cons (send control bit) (.cons (send check bit) (.cons (send data false) rest)) ∧
      Follows producerGraph.observe .control rest := by
  rcases (Follows.eq_1 _ _ _).mp follows with ⟨_, stopped⟩ |
    ⟨action, after, first, move, walked⟩
  · cases stopped
  obtain ⟨dir, peer, label, sorts⟩ := action
  have moves := producerGraph.observed_step.mp move
  change Head.Step dir peer label sorts (chooseBits control Producer.check) after at moves
  cases moves with
  | choose member =>
    have shape : sorts = [] ∧ after = .check label := by
      rcases List.mem_cons.mp member with left | right
      · cases left
        exact ⟨rfl, rfl⟩
      · cases List.mem_singleton.mp right
        exact ⟨rfl, rfl⟩
    obtain ⟨rfl, rfl⟩ := shape
    rcases (Follows.eq_1 _ _ _).mp walked with ⟨_, stopped⟩ |
      ⟨action, after, second, move, walked⟩
    · cases stopped
    obtain ⟨dir, peer, bit, sorts⟩ := action
    have moves := producerGraph.observed_step.mp move
    change Head.Step dir peer bit sorts (.choice .send check ⟨label, [], Producer.data⟩ []) after at moves
    cases moves with
    | choose member =>
      obtain ⟨rfl, rfl, rfl⟩ := Alternative.mk.inj (List.mem_singleton.mp member)
      rcases (Follows.eq_1 _ _ _).mp walked with ⟨_, stopped⟩ |
        ⟨action, after, third, move, walked⟩
      · cases stopped
      obtain ⟨dir, peer, bit, sorts⟩ := action
      have moves := producerGraph.observed_step.mp move
      change Head.Step dir peer bit sorts (.choice .send data ⟨false, [], Producer.control⟩ []) after at moves
      cases moves with
      | choose member =>
        obtain ⟨rfl, rfl, rfl⟩ := Alternative.mk.inj (List.mem_singleton.mp member)
        refine ⟨bit, _, ?_, walked⟩
        rw [Path.eq_cons first, Path.eq_cons second, Path.eq_cons third]
        rfl

private def producerWord (path : Linear) (i : Nat) : Bool :=
  ((path.atIndex (3 * i)).map Action.label).getD false

private theorem producer_round (word : Nat → Bool) (i : Nat) :
    let here := producer.run word (3 * i) producerStart
    here.1 = .control ∧ here.2 control = i ∧ here.2 check = i := by
  induction i with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ i ih =>
    rw [show 3 * (i + 1) = 3 * i + 3 by omega, Machine.run_add]
    generalize h : producer.run word (3 * i) producerStart = here at ih ⊢
    obtain ⟨state, counts⟩ := here
    obtain ⟨reads, q, r⟩ := ih
    change state = Producer.control at reads
    subst state
    have distinct : control ≠ check := by decide
    have controlData : control ≠ data := by decide
    have checkData : check ≠ data := by decide
    change counts control = i at q
    change counts check = i at r
    simp [Machine.run, Machine.advance, producer, bump, distinct, Ne.symm distinct, controlData, checkData, q, r]

private theorem producer_path_actions (word : Nat → Bool) (i : Nat) :
    (producer.path word producerStart).atIndex (3 * i) = some (send control (word i)) ∧
    (producer.path word producerStart).atIndex (3 * i + 1) = some (send check (word i)) ∧
    (producer.path word producerStart).atIndex (3 * i + 2) = some (send data false) := by
  have controlData : control ≠ data := by decide
  have checkData : check ≠ data := by decide
  have distinct : control ≠ check := by decide
  obtain ⟨h, q, r⟩ := producer_round word i
  simp only [Machine.path_at, Machine.run_add]
  generalize same : producer.run word (3 * i) producerStart = here at h q r ⊢
  obtain ⟨state, counts⟩ := here
  change state = Producer.control at h
  subst state
  change counts control = i at q
  change counts check = i at r
  simp [Machine.run, Machine.advance, producer, q, r, bits, bump, controlData, checkData, Ne.symm distinct]

private theorem producer_block_actions {path : Linear}
    (follows : Follows producerGraph.observe .control path) (i : Nat) :
    path.atIndex (3 * i) = some (send control (producerWord path i)) ∧
    path.atIndex (3 * i + 1) = some (send check (producerWord path i)) ∧
    path.atIndex (3 * i + 2) = some (send data false) := by
  induction i generalizing path with
  | zero =>
    obtain ⟨bit, rest, rfl, _⟩ := producer_block follows
    exact ⟨rfl, rfl, rfl⟩
  | succ i ih =>
    obtain ⟨bit, rest, rfl, tail⟩ := producer_block follows
    unfold producerWord
    have index : 3 * (i + 1) = 3 * i + 3 := by omega
    rw [index]
    exact ih tail

private theorem producer_path_eq {path : Linear} (follows : Follows producerGraph.observe .control path) :
    path = producer.path (producerWord path) producerStart := by
  apply Path.ext
  funext index
  have left := producer_block_actions follows (index / 3)
  have right := producer_path_actions (producerWord path) (index / 3)
  have offsets : index = 3 * (index / 3) ∨ index = 3 * (index / 3) + 1 ∨
      index = 3 * (index / 3) + 2 := by omega
  rcases offsets with first | second | third
  · exact (congrArg path.atIndex first).trans (left.1.trans ((congrArg _ first).trans right.1).symm)
  · exact (congrArg path.atIndex second).trans (left.2.1.trans ((congrArg _ second).trans right.2.1).symm)
  · exact (congrArg path.atIndex third).trans (left.2.2.trans ((congrArg _ third).trans right.2.2).symm)

private theorem Machine.sends {State : Type} (machine : Machine State) (word : Nat → Bool)
    (here : RunState State) {index : Nat} {event : Event}
    (seen : (machine.path word here).atIndex index = some event) : event.direction = .send := by
  rw [machine.path_at] at seen
  obtain rfl := Option.some.inj seen
  rfl

private theorem Machine.receive_prefix_empty {State : Type} {machine : Machine State}
    {word : Nat → Bool} {here : RunState State} {peer : Peer} {trace : List Event}
    (records : ChannelPrefix (.receive, peer) (machine.path word here) trace) : trace = [] := by
  cases trace with
  | nil => rfl
  | cons action rest =>
    obtain ⟨on, index, _, seen, rfl⟩ := records.mem_occurs List.mem_cons_self
    have dir := machine.sends word here seen
    rw [on.1] at dir
    cases dir

private theorem scheduler_carries_data (word : Nat → Bool) (invalid : ¬ Doubles word)
    (peer : Peer) : scheduler.Cofinal word schedulerStart peer := by
  obtain ⟨start, fair⟩ := scheduler_eventually_fair word invalid
  intro n
  obtain ⟨m, after, present⟩ := scheduler_fair_cofinal word fair peer n
  refine ⟨start + m, by omega, ?_⟩
  rwa [Machine.run_add]

private theorem scheduler_matches (word : Nat → Bool) (invalid : ¬ Doubles word) :
    Refines (producer.path word producerStart) (scheduler.path word schedulerStart) := by
  apply Refines.of_send_channel_prefixes (fun _ _ => producer.sends word producerStart)
  rintro ⟨direction, peer⟩ trace
  cases direction with
  | receive =>
    constructor <;> intro records
    · rw [Machine.receive_prefix_empty records]; exact .empty
    · rw [Machine.receive_prefix_empty records]; exact .empty
  | send =>
    constructor <;> intro records
    · rw [producer.prefix_sound word records]
      exact scheduler.prefix_complete word (scheduler_carries_data word invalid peer) trace.length
    · rw [scheduler.prefix_sound word records]
      exact producer.prefix_complete word (producer_cofinal word peer) trace.length

private theorem scheduler_label_deterministic : schedulerGraph.WellFormed := by
  rintro (_ | (_ | _) | (_ | _) | _ | _ | _) <;> decide

private theorem scheduler_never_ends (state : Schedule) : ¬ schedulerGraph.observe state .end := by
  cases state <;> intro ended <;> cases ended

private theorem scheduler_action {state next : Schedule} {event : Event}
    (move : Head.Step event.direction event.peer event.label event.sorts (schedulerGraph.head state) next) :
    event.OnChannel (.send, control) ∨ event.OnChannel (.send, check) ∨ event = send data false := by
  obtain ⟨direction, peer, label, sorts⟩ := event
  cases state <;> cases move <;>
    first
    | exact .inl ⟨rfl, rfl⟩
    | exact .inr (.inl ⟨rfl, rfl⟩)
    | rename_i member
      obtain ⟨rfl, rfl, rfl⟩ := Alternative.mk.inj (List.mem_singleton.mp member)
      exact .inr (.inr rfl)

private theorem scheduler_same_channel {state left right : Schedule} {a b : Event}
    (first : Head.Step a.direction a.peer a.label a.sorts (schedulerGraph.head state) left)
    (last : Head.Step b.direction b.peer b.label b.sorts (schedulerGraph.head state) right) :
    a.direction = b.direction ∧ a.peer = b.peer := by
  obtain ⟨firstDir, firstPeer, firstLabel, firstSorts⟩ := a
  obtain ⟨lastDir, lastPeer, lastLabel, lastSorts⟩ := b
  cases state <;> cases first <;> cases last <;> exact ⟨rfl, rfl⟩

private theorem scheduler_path_unique {state : Schedule} {left right : Linear}
    (first : Follows schedulerGraph.observe state left) (last : Follows schedulerGraph.observe state right)
    (prefixes : ∀ peer, peer ≠ data → ∀ trace,
      ChannelPrefix (.send, peer) left trace ↔ ChannelPrefix (.send, peer) right trace) :
    left = right := by
  apply Path.ext
  funext index
  induction index generalizing state left right with
  | zero | succ index ih =>
    rcases (Follows.eq_1 _ _ _).mp first with ⟨_, ended⟩ | ⟨a, next, seen, firstMove, leftTail⟩
    · exact (scheduler_never_ends _ ended).elim
    rcases (Follows.eq_1 _ _ _).mp last with ⟨_, ended⟩ | ⟨b, other, visible, lastMove, rightTail⟩
    · exact (scheduler_never_ends _ ended).elim
    have stepA := schedulerGraph.observed_step.mp firstMove
    have stepB := schedulerGraph.observed_step.mp lastMove
    have channel := scheduler_same_channel stepA stepB
    have align {peer : Peer} (on : a.OnChannel (.send, peer)) (different : peer ≠ data) : a = b := by
      have otherOn : b.OnChannel (.send, peer) := ⟨channel.1.symm.trans on.1, channel.2.symm.trans on.2⟩
      have recorded : ChannelPrefix (.send, peer) left [a] := Path.eq_cons seen ▸ .take on .empty
      have taken := (prefixes peer different _).mp recorded
      rw [Path.eq_cons visible] at taken
      exact ((ChannelPrefix.cons_on otherOn).mp taken).1
    have equal : a = b := by
      rcases scheduler_action stepA with atControl | atCheck | dataA
      · exact align atControl (by decide)
      · exact align atCheck (by decide)
      · rcases scheduler_action stepB with atControl | atCheck | dataB
        · exact ((by decide : data ≠ control) ((congrArg Action.peer dataA).symm.trans
            (channel.2.trans atControl.2))).elim
        · exact ((by decide : data ≠ check) ((congrArg Action.peer dataA).symm.trans
            (channel.2.trans atCheck.2))).elim
        · exact dataA.trans dataB.symm
    subst b
    first
    | exact seen.trans visible.symm
    | have sameAfter := stepA.deterministic (scheduler_label_deterministic state) stepB
      subst other
      apply ih leftTail rightTail
      intro peer different trace
      by_cases on : a.OnChannel (.send, peer)
      · have suffix := prefixes peer different (a :: trace)
        rw [Path.eq_cons seen, Path.eq_cons visible, ChannelPrefix.cons_on on, ChannelPrefix.cons_on on] at suffix
        simpa only [true_and] using suffix
      · have suffix := prefixes peer different trace
        rwa [Path.eq_cons seen, Path.eq_cons visible, ChannelPrefix.cons_off on, ChannelPrefix.cons_off on] at suffix

private theorem scheduler_rejects (word : Nat → Bool) (valid : Doubles word)
    {tested : Linear} (follows : Follows schedulerGraph.observe schedulerGraph.start tested) :
    ¬ Refines (producer.path word producerStart) tested := by
  intro related
  have shared := scheduler_check_cofinal word valid
  have equal := scheduler_path_unique follows (scheduler_follows word) (by
    intro peer different trace
    have cofinal : scheduler.Cofinal word schedulerStart peer := by
      have below := peer.isLt
      have notData : peer.val ≠ 2 := fun equal => different (Fin.ext equal)
      have oneOf : peer.val = 0 ∨ peer.val = 1 := by omega
      rcases oneOf with left | right
      · exact (show peer = control from Fin.ext left).symm ▸ shared.1
      · exact (show peer = check from Fin.ext right).symm ▸ shared.2
    refine related.channel_prefix_iff.symm.trans ⟨?_, ?_⟩
    · intro records
      rw [producer.prefix_sound word records]
      exact scheduler.prefix_complete word cofinal trace.length
    · intro records
      rw [scheduler.prefix_sound word records]
      exact producer.prefix_complete word (producer_cofinal word peer) trace.length)
  have sendsData : (producer.path word producerStart).Occurs (·.OnChannel (.send, data)) :=
    ⟨2, send data false, (producer_path_actions word 0).2.2, rfl, rfl⟩
  obtain ⟨index, event, seen, _, peer⟩ := (related.sameActions .send data).mp sendsData
  rw [equal, scheduler.path_at] at seen
  obtain rfl := Option.some.inj seen
  exact scheduler_check_avoids_data word valid index peer

/-- A producer stream fails to refine every scheduler path exactly when
its duplicated bit stream satisfies the Thue–Morse recurrence. -/
theorem stream_refutes_iff (word : Nat → Bool) :
    (∀ tested, Follows schedulerGraph.observe schedulerGraph.start tested →
      ¬ Refines (producer.path word producerStart) tested) ↔ Doubles word := by
  constructor
  · intro rejects
    apply Classical.byContradiction
    intro invalid
    exact rejects _ (scheduler_follows word) (scheduler_matches word invalid)
  · intro valid _ follows
    exact scheduler_rejects word valid follows

private theorem scheduler_inputs :
    ∃ input, Prunes .receive schedulerGraph.observe schedulerGraph.start input :=
  Prunes.exists_of_progress (invariant := fun _ => True)
    (fun state _ => ⟨schedulerGraph.head state, rfl, fun _ _ => trivial⟩) .receive trivial

/-- The Thue–Morse output pruning refutes the comparison of two finite
recursive endpoint graphs. -/
theorem async_subtyping_fails :
    ¬ AsyncSub producerGraph.observe schedulerGraph.observe producerGraph.start schedulerGraph.start := by
  obtain ⟨output, leftPrunes, thuePath⟩ := producer_prunes thueMorse
  obtain ⟨input, rightPrunes⟩ := scheduler_inputs
  intro subtype
  obtain ⟨left, right, first, last, related⟩ := subtype output leftPrunes input rightPrunes
  have equal := leftPrunes.unique_path_of_resolved_actions thuePath first
    (fun _ _ => producer.sends thueMorse producerStart)
  exact (stream_refutes_iff thueMorse).mpr thueMorse_doubles _ (rightPrunes.source_path last) (equal.symm ▸ related)

private def firstAction (graph : Local.Graph Peer Bool Unit) (state : graph.State) : Option Event :=
  match graph.head state with
  | .end => none
  | .choice dir peer alt _ => some ⟨dir, peer, alt.label, alt.sorts⟩

private def firstNext (graph : Local.Graph Peer Bool Unit) (state : graph.State) : graph.State :=
  match graph.head state with
  | .end => state
  | .choice _ _ alt _ => alt.next

private def firstPath (graph : Local.Graph Peer Bool Unit) (state : graph.State) : Linear :=
  Path.unfold (fun seed => (firstAction graph seed).map (fun action => (action, firstNext graph seed))) state

private theorem firstPath_follows (graph : Local.Graph Peer Bool Unit) (state : graph.State) :
    Follows graph.observe state (firstPath graph state) := by
  apply Follows.of_unfold _ id _ state
  intro seed
  simp only [id_eq]
  unfold firstAction firstNext
  cases seen : graph.head seed with
  | «end» => exact seen
  | choice direction peer first other =>
    exact graph.observed_step.mpr (seen.symm ▸ .choose List.mem_cons_self)

private def firstWalk (graph : Local.Graph Peer Bool Unit) : Nat → graph.State → graph.State
  | 0, state => state
  | n + 1, state => firstWalk graph n (firstNext graph state)

private theorem firstWalk_add (graph : Local.Graph Peer Bool Unit) (i j : Nat) (state : graph.State) :
    firstWalk graph (i + j) state = firstWalk graph j (firstWalk graph i state) := by
  induction i generalizing state with
  | zero => simp [firstWalk]
  | succ i ih => rw [show i + 1 + j = (i + j) + 1 by omega, firstWalk, firstWalk, ih]

private theorem firstPath_at (graph : Local.Graph Peer Bool Unit) (i : Nat) (state : graph.State) :
    (firstPath graph state).atIndex i = firstAction graph (firstWalk graph i state) := by
  induction i generalizing state with
  | zero => cases chosen : firstAction graph state <;> simp [firstPath, firstWalk, Path.unfold, chosen]
  | succ i ih =>
    cases chosen : firstAction graph state with
    | none =>
      have stopped : (firstPath graph state).atIndex 0 = none := by simp [firstPath, Path.unfold, chosen]
      have fixed : firstNext graph state = state := by
        unfold firstNext
        cases shape : graph.head state with
        | «end» => rfl
        | choice direction peer alt rest => simp [firstAction, shape] at chosen
      rw [Path.eq_end stopped, firstWalk, fixed, ← ih, Path.eq_end stopped]
      rfl
    | some action =>
      have next : (firstPath graph state).tail = firstPath graph (firstNext graph state) :=
        Path.unfold_tail (action := action) (by simp [chosen])
      calc
        (firstPath graph state).atIndex (i + 1) = (firstPath graph state).tail.atIndex i := rfl
        _ = firstAction graph (firstWalk graph i (firstNext graph state)) := by rw [next, ih]
        _ = firstAction graph (firstWalk graph (i + 1) state) := rfl

private theorem firstPath_periodic (graph : Local.Graph Peer Bool Unit) (state : graph.State) :
    ∃ start period, 0 < period ∧ ∀ i, start ≤ i →
      (firstPath graph state).atIndex (i + period) = (firstPath graph state).atIndex i := by
  classical
  let visited := List.ofFn (fun i : Fin (graph.states.length + 1) => firstWalk graph i state)
  have repeats : ∃ i j : Nat, i < j ∧ firstWalk graph i state = firstWalk graph j state := by
    apply Classical.byContradiction
    intro noRepeat
    have unique : visited.Nodup := by
      apply List.pairwise_iff_getElem.mpr
      intro i j hi hj before equal
      simp only [visited, List.getElem_ofFn] at equal
      exact noRepeat ⟨i, j, before, equal⟩
    have included : visited ⊆ graph.states := fun last _ => graph.allStates last
    have enough := unique.length_le_of_subset included
    simp [visited] at enough
    omega
  obtain ⟨first, last, before, same⟩ := repeats
  refine ⟨first, last - first, by omega, ?_⟩
  intro i beyond
  have early : i = first + (i - first) := by omega
  have late : i + (last - first) = last + (i - first) := by omega
  rw [firstPath_at, firstPath_at]
  congr 1
  calc
    firstWalk graph (i + (last - first)) state =
        firstWalk graph (i - first) (firstWalk graph last state) := by rw [late, firstWalk_add]
    _ = firstWalk graph (i - first) (firstWalk graph first state) := by rw [same]
    _ = firstWalk graph i state := by rw [← firstWalk_add, ← early]

private theorem producerWord_periodic {path : Linear}
    (regular : ∃ start period, 0 < period ∧ ∀ i, start ≤ i → path.atIndex (i + period) = path.atIndex i) :
    ∃ start period, 0 < period ∧ PeriodFrom (producerWord path) start period := by
  obtain ⟨start, period, positive, repeats⟩ := regular
  refine ⟨start, period, positive, ?_⟩
  intro i beyond
  unfold producerWord
  have equal : path.atIndex (3 * (i + period)) = path.atIndex (3 * i) := by
    rw [show 3 * (i + period) = ((3 * i + period) + period) + period by omega,
      repeats _ (by omega), repeats _ (by omega), repeats _ (by omega)]
  rw [equal]

/-- Every finite-graph output pruning of the producer has a matching path
in every input pruning of the scheduler. Reading the regular output policy
gives an eventually periodic word, so it must violate the recurrence. -/
theorem every_regular_output_pruning_matches (graph : Local.Graph Peer Bool Unit) (root : graph.State)
    (pruned : Prunes .send producerGraph.observe producerGraph.start (Tree.ofHeads graph.head root))
    {input : Tree Peer Bool Unit}
    (prunesIn : Prunes .receive schedulerGraph.observe schedulerGraph.start input) :
    ∃ first last, Follows Tree.observes (Tree.ofHeads graph.head root) first ∧
      Follows Tree.observes input last ∧ Refines first last := by
  let first := firstPath graph root
  have outputWalk : Follows Tree.observes (Tree.ofHeads graph.head root) first :=
    (firstPath_follows graph root).of_bisimilar graph.observe_functional (graph_bisimilar_unfolding graph root)
  obtain ⟨start, period, positive, periodic⟩ := producerWord_periodic (firstPath_periodic graph root)
  let word := producerWord first
  have invalid : ¬ Doubles word := fun doubles => doubles_has_no_positive_period doubles positive start periodic
  have pathEq : first = producer.path word producerStart := producer_path_eq (pruned.source_path outputWalk)
  have lastWalk := prunesIn.retained_path schedulerGraph.observe_functional (scheduler_follows word) (by
    rintro ⟨index, action, present, receive⟩
    have send := scheduler.sends word schedulerStart present
    rw [send] at receive
    cases receive)
  exact ⟨first, _, outputWalk, lastWalk, pathEq.symm ▸ scheduler_matches word invalid⟩

/-- Guarded, label-deterministic scoped endpoints can fail asynchronous
subtyping even though every finite-state output policy has a match
against every single-input pruning. -/
theorem exists_scoped_refutation_requiring_nonregular_output :
    ∃ candidate expected : Local Peer Bool Unit 0,
      candidate.guarded ∧ candidate.distinctLabels ∧ expected.guarded ∧ expected.distinctLabels ∧
      ¬ AsyncSubtype candidate expected ∧
      ∀ (graph : Local.Graph Peer Bool Unit) (root : graph.State) (input : Tree Peer Bool Unit),
        Prunes .send Local.observes candidate (Tree.ofHeads graph.head root) →
        Prunes .receive Local.observes expected input →
        ∃ first last, Follows Tree.observes (Tree.ofHeads graph.head root) first ∧
          Follows Tree.observes input last ∧ Refines first last := by
  refine ⟨producerGraph.reify producerGraph.start, schedulerGraph.reify schedulerGraph.start,
    producerGraph.reify_guarded _, producerGraph.reify_distinct producer_label_deterministic _,
    schedulerGraph.reify_guarded _, schedulerGraph.reify_distinct scheduler_label_deterministic _,
    ?_, ?_⟩
  · intro subtype
    apply async_subtyping_fails
    intro output out input inp
    exact subtype output ((reify_prunes_iff _ _ _ _).mpr out) input ((reify_prunes_iff _ _ _ _).mpr inp)
  · intro graph root input out inp
    exact every_regular_output_pruning_matches graph root
      ((reify_prunes_iff _ _ _ _).mp out) ((reify_prunes_iff _ _ _ _).mp inp)

/-- No finite output cut with suffix action-set restrictions can
certify the refutation, even with a fixed arbitrary input pruning. -/
theorem output_cuts_do_not_certify_refutation {output input : Tree Peer Bool Unit}
    (out : Prunes .send producerGraph.observe producerGraph.start output)
    (inp : Prunes .receive schedulerGraph.observe schedulerGraph.start input)
    (depth : Nat) :
    ∃ reference candidate tested,
      Follows Tree.observes output reference ∧ Path.Restricts depth reference candidate ∧
      Follows Tree.observes input tested ∧ Refines candidate tested := by
  classical
  obtain ⟨regular, root, _, stillOut, compares⟩ :=
    exists_regular_pruning_preserving_suffix_action_sets producerGraph producerGraph.start
      .send producer_label_deterministic depth out
  obtain ⟨candidate, tested, chosen, last, related⟩ :=
    every_regular_output_pruning_matches regular root stillOut inp
  obtain ⟨reference, original, restricted⟩ := compares candidate chosen
  exact ⟨reference, candidate, tested, original, restricted, last, related⟩

/-- Every refuting output policy for this comparison has infinitely many
distinct reachable continuations after normalization. -/
theorem every_refuting_output_has_infinite_residuals {output input : Tree Peer Bool Unit}
    (out : Prunes .send producerGraph.observe producerGraph.start output)
    (inp : Prunes .receive schedulerGraph.observe schedulerGraph.start input)
    (rejects : ∀ first last, Follows Tree.observes output first → Follows Tree.observes input last →
      ¬ Refines first last) : ¬ output.normalize.HasFiniteResiduals := by
  intro finite
  obtain ⟨_, tester, ⟨regular, root, _, rfl⟩, stillOut, stillIn, rejectsRegular⟩ :=
    (exists_bounded_output_refutation_iff producerGraph producerGraph.start producer_label_deterministic
      schedulerGraph.observe schedulerGraph.start).mpr ⟨output, input, finite, out, inp, rejects⟩
  obtain ⟨first, last, walks, tested, related⟩ :=
    every_regular_output_pruning_matches regular root stillOut stillIn
  exact rejectsRegular first last walks tested related

end Mpst.Examples.AsyncPreciseness.NonregularOutput
