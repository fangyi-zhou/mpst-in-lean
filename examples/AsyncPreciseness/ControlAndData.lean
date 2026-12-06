import Mpst.Process.AsyncSafety
import Mpst.Scoped.AsyncRegularDecomposition

namespace Mpst.Examples.AsyncPreciseness.ControlAndData

open Scoped (Local)
open Scoped.Local (Alternative Head)
open Scoped.Local.Async

private abbrev Value (_ : Unit) := Unit
private abbrev Endpoint := Scoped.Local (Fin 3) Bool Unit 0
private abbrev Event := Action (Fin 3) Bool Unit
private abbrev Linear := Path Event

private def control (bit : Bool) : Event := ⟨.send, 1, bit, []⟩
private def data : Event := ⟨.send, 2, false, []⟩
private def controlKey : Direction × Fin 3 := (.send, 1)
private def dataKey : Direction × Fin 3 := (.send, 2)

private def dataBranch (next : Scoped.Local (Fin 3) Bool Unit depth) : Scoped.Local (Fin 3) Bool Unit depth :=
  .branch (.send, 2) false [] next .nil

private def controls (first second : Scoped.Local (Fin 3) Bool Unit depth) : Scoped.Local (Fin 3) Bool Unit depth :=
  .branch (.send, 1) false [] first (.cons true [] second .nil)

private def producerBody : Scoped.Local (Fin 3) Bool Unit 1 :=
  controls (dataBranch (.var 0)) (dataBranch (.var 0))

private def producer : Endpoint := .mu producerBody

private inductive State
  | first
  | compare (previous : Bool)
  | emit (previous : Bool)
  deriving DecidableEq

private def scheduler : Local.Graph (Fin 3) Bool Unit where
  State := State
  states := [.first, .compare false, .compare true, .emit false, .emit true]
  allStates := by rintro (_ | (_ | _) | (_ | _)) <;> simp
  stateEq := inferInstance
  start := .first
  head
    | .first => .choice .send 1 ⟨false, [], .compare false⟩ [⟨true, [], .compare true⟩]
    | .compare false => .choice .send 1 ⟨false, [], .emit false⟩ [⟨true, [], .compare true⟩]
    | .compare true => .choice .send 1 ⟨false, [], .compare false⟩ [⟨true, [], .emit true⟩]
    | .emit previous => .choice .send 2 ⟨false, [], .compare previous⟩ []

private def expected : Endpoint := scheduler.reify scheduler.start

private theorem scheduler_wellFormed : scheduler.WellFormed := by
  rintro (_ | (_ | _) | (_ | _)) <;> decide

private theorem scheduler_separate :
    ∀ state direction peer first rest, scheduler.head state = .choice direction peer first rest → (0 : Fin 3) ≠ peer := by
  rintro (_ | (_ | _) | (_ | _)) _ _ _ _ visible <;> cases visible <;> decide

private theorem producer_valid : producer.guarded ∧ producer.distinctLabels ∧ Scoped.Global.peersDistinct 0 producer := ⟨by decide, by decide, by
    change (0 : Fin 3) ≠ 1 ∧ ((0 : Fin 3) ≠ 2 ∧ True ∧ True) ∧
      (((0 : Fin 3) ≠ 2 ∧ True ∧ True) ∧ True)
    decide⟩

private theorem expected_valid : expected.guarded ∧ expected.distinctLabels ∧ Scoped.Global.peersDistinct 0 expected :=
  ⟨scheduler.reify_guarded _, scheduler.reify_distinct scheduler_wellFormed _,
    scheduler.reify_peersDistinct 0 scheduler_separate _⟩

private def controlMatches (word : Nat → Bool) : Nat → Bool
  | 0 => false
  | i + 1 => word i == word (i + 1)

-- A round sends the next control and optionally one data message.
private def advance (word emit : Nat → Bool) : Nat ⊕ Nat → Option (Event × (Nat ⊕ Nat))
  | .inl index => some (control (word index), if emit index then .inr index else .inl (index + 1))
  | .inr index => some (data, .inl (index + 1))

private def rounds (word emit : Nat → Bool) (index : Nat) : Linear :=
  Path.unfold (advance word emit) (.inl index)

private theorem rounds_cons (word emit : Nat → Bool) (index : Nat) :
    rounds word emit index = .cons (control (word index))
      (if emit index then .cons data (rounds word emit (index + 1)) else rounds word emit (index + 1)) := by
  unfold rounds
  rw [Path.eq_cons (show (Path.unfold (advance word emit) (.inl index)).atIndex 0 =
    some (control (word index)) from rfl)]
  rw [Path.unfold_tail (show advance word emit (.inl index) =
    some (control (word index), if emit index then .inr index else .inl (index + 1)) from rfl)]
  cases emit index <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [Path.eq_cons (show (Path.unfold (advance word emit) (.inr index)).atIndex 0 = some data from rfl)]
  rw [Path.unfold_tail (show advance word emit (.inr index) = some (data, .inl (index + 1)) from rfl)]

private theorem control_on (bit : Bool) : (control bit).OnChannel controlKey := ⟨rfl, rfl⟩
private theorem data_off_control : ¬ data.OnChannel controlKey := fun on => (by decide : (2 : Fin 3) ≠ 1) on.2

private theorem control_prefixes_eq (word first second : Nat → Bool) (index : Nat) (trace : List Event) :
    ChannelPrefix controlKey (rounds word first index) trace ↔
      ChannelPrefix controlKey (rounds word second index) trace := by
  induction trace generalizing index with
  | nil => exact ⟨fun _ => .empty, fun _ => .empty⟩
  | cons action tail ih =>
    rw [rounds_cons word first, rounds_cons word second,
      ChannelPrefix.cons_on (control_on _), ChannelPrefix.cons_on (control_on _)]
    cases first index <;> cases second index <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, ChannelPrefix.cons_off data_off_control, ih]

private def readState (word : Nat → Bool) : Nat → State
  | 0 => .first
  | i + 1 => .compare (word i)

private def scheduleState (word : Nat → Bool) : Nat ⊕ Nat → State
  | .inl index => readState word index
  | .inr index => .emit (word index)

private theorem scheduled_follows (word : Nat → Bool) :
    Follows scheduler.observe scheduler.start (rounds word (controlMatches word) 0) := by
  apply Follows.of_unfold (advance word (controlMatches word)) (scheduleState word) ?_ (.inl 0)
  rintro (index | index)
  · simp only [advance]
    apply scheduler.observed_step.mpr
    cases index with
    | zero =>
      cases current : word 0 <;> simp only [scheduleState, controlMatches, control, readState, scheduler,
        current, Bool.false_eq_true, ite_false]
      · exact .choose List.mem_cons_self
      · exact .choose (List.mem_cons_of_mem _ List.mem_cons_self)
    | succ previous =>
      cases before : word previous <;> cases current : word (previous + 1) <;>
        simp [controlMatches, before, current, scheduleState, readState, scheduler, control] <;>
        first | exact .choose List.mem_cons_self | exact .choose (List.mem_cons_of_mem _ List.mem_cons_self)
  · exact scheduler.observed_step.mpr (.choose List.mem_cons_self)

private def producerState : Nat ⊕ Nat → Endpoint
  | .inl _ => producer
  | .inr _ => dataBranch producer

private def producerHeads (word : Nat → Bool) : Nat ⊕ Nat → Head (Fin 3) Bool Unit (Nat ⊕ Nat)
  | .inl index => .choice .send 1 ⟨word index, [], .inr index⟩ []
  | .inr index => .choice .send 2 ⟨false, [], .inl (index + 1)⟩ []

private theorem producer_rounds (word : Nat → Bool) :
    ∃ tree, Prunes .send Local.observes producer tree ∧
      Follows Tree.observes tree (rounds word (fun _ => true) 0) := by
  let output := Tree.ofHeads (producerHeads word)
  refine ⟨output (.inl 0), ?_, ?_⟩
  · let related (source : Endpoint) tree := ∃ state, source = producerState state ∧ tree = output state
    apply Prunes.coinduct .send Local.observes related ?_ _ _ ⟨.inl 0, rfl, rfl⟩
    rintro _ _ ⟨state, rfl, rfl⟩
    cases state with
    | inl index =>
      refine ⟨_, ⟨_, .unfold .branch, rfl⟩, ?_⟩
      rw [show output (.inl index) = Tree.ofHeads (producerHeads word) (.inl index) from rfl, Tree.head_ofHeads]
      cases bit : word index <;> apply Pruning.Rule.select
      · intro alt present
        obtain rfl := List.mem_singleton.mp present
        exact ⟨_, List.mem_cons_self, bit, rfl, .inr index, rfl, rfl⟩
      · intro alt present
        obtain rfl := List.mem_singleton.mp present
        exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, bit, rfl, .inr index, rfl, rfl⟩
    | inr index =>
      refine ⟨_, ⟨_, .branch, rfl⟩, ?_⟩
      rw [show output (.inr index) = Tree.ofHeads (producerHeads word) (.inr index) from rfl, Tree.head_ofHeads]
      apply Pruning.Rule.select
      intro alt present
      obtain rfl := List.mem_singleton.mp present
      exact ⟨_, List.mem_cons_self, rfl, rfl, .inl (index + 1), rfl, rfl⟩
  · apply Follows.of_unfold (advance word (fun _ => true)) output ?_ (.inl 0)
    rintro (index | index) <;>
      exact ⟨_, Tree.head_ofHeads (producerHeads word) _, .choose List.mem_cons_self⟩

private theorem scheduler_actions {state next other : scheduler.State} {first last : Event}
    (moves : Head.Step first.direction first.peer first.label first.sorts (scheduler.head state) next)
    (tested : Head.Step last.direction last.peer last.label last.sorts (scheduler.head state) other) :
    (first.OnChannel controlKey ∧ last.OnChannel controlKey) ∨ first = last := by
  obtain ⟨dir, peer, label, sorts⟩ := first
  obtain ⟨otherDir, otherPeer, otherLabel, otherSorts⟩ := last
  rcases state with _ | (_ | _) | previous
  all_goals
    cases moves with
    | choose member =>
      cases tested with
      | choose present =>
        first
        | exact .inl ⟨⟨rfl, rfl⟩, rfl, rfl⟩
        | obtain ⟨rfl, rfl, rfl⟩ := Alternative.mk.inj
            ((List.mem_singleton.mp member).trans (List.mem_singleton.mp present).symm)
          exact .inr rfl

private theorem scheduled_path_unique {state : scheduler.State} {left right : Linear}
    (first : Follows scheduler.observe state left) (last : Follows scheduler.observe state right)
    (prefixes : ∀ trace, ChannelPrefix controlKey left trace ↔ ChannelPrefix controlKey right trace) :
    left = right := by
  apply Path.ext
  funext index
  induction index generalizing left right state with
  | zero | succ index ih =>
    rcases (Follows.eq_1 _ _ _).mp first with ⟨_, ended⟩ | ⟨a, next, seen, firstMove, leftTail⟩
    · change scheduler.head state = .end at ended
      rcases state with _ | (_ | _) | _ <;> cases ended
    rcases (Follows.eq_1 _ _ _).mp last with ⟨_, ended⟩ | ⟨b, other, visible, lastMove, rightTail⟩
    · change scheduler.head state = .end at ended
      rcases state with _ | (_ | _) | _ <;> cases ended
    have stepA := scheduler.observed_step.mp firstMove
    have stepB := scheduler.observed_step.mp lastMove
    have same : a = b := by
      rcases scheduler_actions stepA stepB with ⟨onA, onB⟩ | equal
      · have recorded : ChannelPrefix controlKey left [a] := Path.eq_cons seen ▸ .take onA .empty
        have taken := (prefixes _).mp recorded
        rw [Path.eq_cons visible] at taken
        exact ((ChannelPrefix.cons_on onB).mp taken).1
      · exact equal
    subst b
    first
    | exact seen.trans visible.symm
    | have sameAfter := stepA.deterministic (scheduler_wellFormed state) stepB
      subst other
      apply ih leftTail rightTail
      intro trace
      by_cases on : a.OnChannel controlKey
      · have remaining := prefixes (a :: trace)
        rw [Path.eq_cons seen, Path.eq_cons visible, ChannelPrefix.cons_on on, ChannelPrefix.cons_on on] at remaining
        simpa only [true_and] using remaining
      · have remaining := prefixes trace
        rwa [Path.eq_cons seen, Path.eq_cons visible, ChannelPrefix.cons_off on, ChannelPrefix.cons_off on] at remaining

private def alternating (index : Nat) : Bool := decide (index % 2 = 0)

private theorem alternating_skips (index : Nat) : controlMatches alternating index = false := by
  cases index with
  | zero => rfl
  | succ index =>
    by_cases even : index % 2 = 0
    · simp [controlMatches, alternating, even, show (index + 1) % 2 ≠ 0 by omega]
    · simp [controlMatches, alternating, even, show (index + 1) % 2 = 0 by omega]

private theorem alternating_no_data (i index : Nat) {action : Event}
    (seen : (rounds alternating (controlMatches alternating) i).atIndex index = some action) :
    ¬ action.OnChannel dataKey := by
  induction index generalizing i with
  | zero =>
    rw [rounds_cons, Path.cons_head] at seen
    obtain rfl := Option.some.inj seen.symm
    exact fun on => (by decide : (1 : Fin 3) ≠ 2) on.2
  | succ index ih =>
    rw [rounds_cons, alternating_skips] at seen
    exact ih _ seen

private theorem alternating_rejects {path : Linear} (tested : Follows Local.observes expected path) :
    ¬ Refines (rounds alternating (fun _ => true) 0) path := by
  intro refinePath
  have testedInGraph := tested.of_bisimilar Local.observes_functional (scheduler.reify_bisimilar _)
  have equal := scheduled_path_unique testedInGraph (scheduled_follows alternating) (fun trace =>
    refinePath.channel_prefix_iff.symm.trans (control_prefixes_eq alternating _ _ 0 trace))
  have dataInProducer : (rounds alternating (fun _ => true) 0).Occurs (fun action => action.OnChannel dataKey) := by
    exact ⟨1, data, by rw [rounds_cons]; rfl, rfl, rfl⟩
  obtain ⟨index, action, seen, on⟩ := (refinePath.sameActions .send 2).mp dataInProducer
  rw [equal] at seen
  exact alternating_no_data 0 index seen on

private theorem producer_sends : producer.AllGuards (fun guard => guard.1 = .send) := by
  exact ⟨rfl, ⟨rfl, trivial, trivial⟩, ⟨rfl, trivial, trivial⟩, trivial⟩

/-- The alternating control trace makes the scheduler permanently omit data,
although the producer sends data in every round. -/
theorem alternating_controls_refute_subtyping : ¬ AsyncSubtype producer expected := by
  obtain ⟨output, pruned, follows⟩ := producer_rounds alternating
  obtain ⟨inv, initial, ready⟩ := Local.validated_observations (type := expected) expected_valid.1 expected_valid.2.1
  obtain ⟨input, inputs⟩ := Prunes.exists_of_progress (invariant := inv) (fun state progress => by
    obtain ⟨head, observed, _, continues⟩ := ready state progress
    exact ⟨head, observed, continues⟩) .receive initial
  intro subtype
  obtain ⟨candidate, reference, outputWalk, inputWalk, refines⟩ := subtype output pruned input inputs
  have chosen := pruned.unique_path_of_resolved_actions follows outputWalk
    (fun _ _ seen => (pruned.source_path follows).allGuards producer_sends seen)
  exact alternating_rejects (inputs.source_path inputWalk) (chosen.symm ▸ refines)

end Mpst.Examples.AsyncPreciseness.ControlAndData
