import Mpst.Scoped.Async.Association.Queues.Depth

namespace Mpst.Scoped.Async.Association

open OptionalDepth

variable {Role Label SortName : Type}
variable {accepts : List SortName → List SortName → Prop}

local notation "Runtime" => State Role Label SortName
local notation "Menu" => Alternatives Role Label SortName

variable [DecidableEq Role]

/-- Balancedness as described in Definition 14 and Example 11. Depth is
checked in each reachable residual, including the source via the empty run.
The displayed condition in Definition 14 writes the source in that position. -/
def BalancedWith (accepts : List SortName → List SortName → Prop) (source : Runtime 0) : Prop :=
  ∀ {trace after}, Run (StepWith accepts) trace source after →
    ∀ role, hasParticipant role after = true → ∃ amount, participantDepth role after = some amount

/-- Balancedness with consistently defined en-route counts, as in Definition 17. -/
def BalancedPlusWith (accepts : List SortName → List SortName → Prop) (source : Runtime 0) : Prop :=
  BalancedWith accepts source ∧ ∀ channel, ∃ amount, count channel source = some amount

abbrev Balanced : Runtime 0 → Prop := BalancedWith Eq
abbrev BalancedPlus : Runtime 0 → Prop := BalancedPlusWith Eq

theorem BalancedWith.step {event : Event Role Label SortName} {before after : Runtime 0}
    (balanced : BalancedWith accepts before) (moved : StepWith accepts event before after) :
    BalancedWith accepts after :=
  fun run role present => balanced (.cons moved run) role present

theorem BalancedWith.exposed_ready_child (reflexive : ∀ sorts, accepts sorts sorts)
    {before first child : Runtime 0} {channel : Channel Role} {firstLabel label : Label}
    {firstSorts sorts : List SortName} {rest : Menu 0} {index : Nat}
    (balanced : BalancedWith accepts before)
    (exposed : Term.Exposes before (.branch (.ready channel) firstLabel firstSorts first rest))
    (chosen : At label sorts child index (.cons firstLabel firstSorts first rest)) :
    BalancedWith accepts child := by
  let message : Communication Role Label SortName :=
    ⟨channel.sender, channel.receiver, channel.distinct, label, sorts⟩
  have send : StepWith accepts ⟨.send, message⟩ before (.branch (.pending channel 0) label sorts child .nil) :=
    .of_exposes exposed (.send chosen (reflexive sorts))
  have receive : StepWith accepts ⟨.receive, message⟩ (.branch (.pending channel 0) label sorts child .nil) child :=
    .receive
  exact fun {_ _} run role present => balanced (.cons send (.cons receive run)) role present

theorem BalancedWith.exposed_pending_child
    {before next : Runtime 0} {channel : Channel Role} {label : Label} {sorts : List SortName}
    (balanced : BalancedWith accepts before)
    (exposed : Term.Exposes before (.branch (.pending channel 0) label sorts next .nil)) :
    BalancedWith accepts next :=
  let message : Communication Role Label SortName :=
    ⟨channel.sender, channel.receiver, channel.distinct, label, sorts⟩
  balanced.step (show StepWith accepts ⟨.receive, message⟩ before next from .of_exposes exposed .receive)

theorem BalancedPlusWith.step {event : Event Role Label SortName} {before after : Runtime 0}
    (balanced : BalancedPlusWith accepts before) (moved : StepWith accepts event before after) :
    BalancedPlusWith accepts after := by
  refine ⟨BalancedWith.step balanced.1 moved, ?_⟩
  intro channel
  obtain ⟨amount, defined⟩ := balanced.2 channel
  exact ⟨advanceCount channel event amount, (count_step moved defined).1⟩

theorem Balanced.step {event : Event Role Label SortName} {before after : Runtime 0}
    (balanced : Balanced before) (moved : Step event before after) : Balanced after :=
  BalancedWith.step balanced moved

theorem BalancedPlus.step {event : Event Role Label SortName} {before after : Runtime 0}
    (balanced : BalancedPlus before) (moved : Step event before after) : BalancedPlus after :=
  BalancedPlusWith.step balanced moved

theorem balancedPlusWith_initial_iff {global : Scoped.Global Role Label SortName 0} :
    BalancedPlusWith accepts (initial global) ↔ BalancedWith accepts (initial global) :=
  ⟨And.left, fun balanced => ⟨balanced, fun channel => ⟨0, count_initial channel global⟩⟩⟩

theorem balancedPlus_initial_iff {global : Scoped.Global Role Label SortName 0} :
    BalancedPlus (initial global) ↔ Balanced (initial global) :=
  balancedPlusWith_initial_iff

section RecursionFree

omit [DecidableEq Role]

mutual
  /-- Closed recursion-free journal terms, including their singleton pending choices. -/
  inductive FiniteRuntime : Runtime 0 → Prop where
    | end : FiniteRuntime .end
    | ready : FiniteRuntime first → FiniteRuntimeMenu rest →
        FiniteRuntime (.branch (.ready channel) label sorts first rest)
    | pending : FiniteRuntime next →
        FiniteRuntime (.branch (.pending channel 0) label sorts next .nil)

  inductive FiniteRuntimeMenu : Menu 0 → Prop where
    | nil : FiniteRuntimeMenu .nil
    | cons : FiniteRuntime next → FiniteRuntimeMenu rest → FiniteRuntimeMenu (.cons label sorts next rest)
end

theorem FiniteRuntimeMenu.at {menu : Menu 0} {label : Label} {sorts : List SortName}
    {next : Runtime 0} {index : Nat} (finite : FiniteRuntimeMenu menu) (picked : At label sorts next index menu) :
    FiniteRuntime next := by
  induction picked with
  | here => cases finite; assumption
  | there _ ih =>
    cases finite with
    | cons _ rest => exact ih rest

theorem FiniteRuntime.step {event : Event Role Label SortName} {before after : Runtime 0}
    (finite : FiniteRuntime before) (moved : StepWith accepts event before after) : FiniteRuntime after := by
  refine StepWith.rec
    (motive_1 := fun _ before after _ => FiniteRuntime before → FiniteRuntime after)
    (motive_2 := fun _ _ before after _ => FiniteRuntimeMenu before → FiniteRuntimeMenu after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved finite
  · intro _ _ _ _ _ _ _ _ chosen _ current
    cases current with
    | ready first rest => exact .pending ((FiniteRuntimeMenu.cons first rest).at chosen)
  · intro _ _ current
    cases current with
    | pending next => exact next
  · intro _ _ _ _ _ current
    cases current
  · intro _ _ _ _ _ _ _ _ _ _ ih current
    cases current with
    | ready first rest =>
      cases ih (.cons first rest) with
      | cons first rest => exact .ready first rest
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih current
    cases current with
    | ready first rest =>
      cases ih (.cons first rest) with
      | cons first rest => exact .ready first rest
  · intro _ _ _ _ _ _ _ _ ih current
    cases current with
    | pending next => exact .pending (ih next)
  · intro _ _ _
    exact .nil
  · intro _ _ _ _ _ _ _ _ _ _ first rest current
    cases current with
    | cons next tail => exact .cons (first next) (rest tail)
  · intro _ _ _ _ _ _ _ ih current
    cases current with
    | cons _ tail => exact ih tail

theorem FiniteRuntime.run {trace : List (Event Role Label SortName)} {before after : Runtime 0}
    (finite : FiniteRuntime before) (walk : Run (StepWith accepts) trace before after) : FiniteRuntime after := by
  induction walk with
  | empty => exact finite
  | cons first _ ih => exact ih (finite.step first)

end RecursionFree

theorem FiniteRuntime.depth_exists {state : Runtime 0} (finite : FiniteRuntime state) (role : Role) :
    ∃ amount, participantDepth role state = some amount := by
  refine FiniteRuntime.rec
    (motive_1 := fun state _ => ∃ amount, participantDepth role state = some amount)
    (motive_2 := fun branches _ => ∃ amount, maxParticipantDepth role branches = some amount)
    ?_ ?_ ?_ ?_ ?_ finite
  · exact ⟨1, rfl⟩
  · rintro _ _ _ _ _ _ _ ⟨first, head⟩ ⟨rest, tail⟩
    unfold participantDepth
    split
    · exact ⟨1, rfl⟩
    · exact ⟨max first rest + 1, by simp [maxDepth, head, tail]⟩
  · rintro _ _ _ _ _ ⟨amount, counted⟩
    unfold participantDepth
    split
    · exact ⟨1, rfl⟩
    · exact ⟨amount + 1, by simp [counted]⟩
  · exact ⟨0, rfl⟩
  · rintro _ _ _ _ _ _ ⟨first, head⟩ ⟨rest, tail⟩
    exact ⟨max first rest, by simp [maxParticipantDepth, maxDepth, head, tail]⟩

theorem FiniteRuntime.balancedWith {state : Runtime 0} (finite : FiniteRuntime state) :
    BalancedWith accepts state :=
  fun walk role _ => (finite.run walk).depth_exists role

theorem FiniteRuntime.balanced {state : Runtime 0} (finite : FiniteRuntime state) : Balanced state :=
  finite.balancedWith

end Mpst.Scoped.Async.Association
