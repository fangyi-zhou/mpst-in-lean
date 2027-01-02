import Mpst.Scoped.Async.Association.Variance.Subsort
import Mpst.Scoped.Syntax.Validation

namespace Mpst.Scoped.Async.Association

variable {Role Label SortName : Type} {depth : Nat}

local notation "Runtime" => State Role Label SortName depth
local notation "Menu" => Alternatives Role Label SortName depth
local notation "Action" => Event Role Label SortName

/-- The receive on an en-route channel consumes its head message. Actions on
other channels, and sends on this channel, may proceed in its continuation. -/
def PermitsUnderPending (event : Action) (channel : Channel Role) : Prop :=
  event.direction = .send ∨ Global.channel event.communication ≠ channel

mutual
  /-- Global reduction parameterized by the relation between the sent and
  declared payloads. A send records the actual payload and retains one
  continuation. An earlier send by the original sender may retain any
  nonempty subset of the branches that can take the same step. -/
  inductive StepWith (accepts : List SortName → List SortName → Prop) : Action → Runtime → Runtime → Prop where
    | send {message : Communication Role Label SortName} :
        At message.label declared next index (.cons label sorts first rest) →
        accepts message.payloads declared →
        StepWith accepts ⟨.send, message⟩
          (.branch (.ready (Global.channel message)) label sorts first rest)
          (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil)
    | receive {message : Communication Role Label SortName} :
        StepWith accepts ⟨.receive, message⟩
          (.branch (.pending (Global.channel message) 0) message.label message.payloads next .nil) next
    | unfold : StepWith accepts event body.unfold after → StepWith accepts event (.mu body) after
    | underReady {event : Action} {channel : Channel Role} :
        event.subject ≠ channel.sender →
        StepMenuWith accepts event false (.cons label sorts first rest) (.cons label sorts nextFirst nextRest) →
        StepWith accepts event (.branch (.ready channel) label sorts first rest)
          (.branch (.ready channel) label sorts nextFirst nextRest)
    | anticipateSend {message : Communication Role Label SortName} {channel : Channel Role} :
        message.sender = channel.sender → message.receiver ≠ channel.receiver →
        StepMenuWith accepts ⟨.send, message⟩ true (.cons label sorts first rest) (.cons kept payload nextFirst nextRest) →
        StepWith accepts ⟨.send, message⟩ (.branch (.ready channel) label sorts first rest)
          (.branch (.ready channel) kept payload nextFirst nextRest)
    | underPending {event : Action} {channel : Channel Role} :
        PermitsUnderPending event channel → StepWith accepts event first nextFirst →
        StepWith accepts event (.branch (.pending channel 0) label sorts first .nil)
          (.branch (.pending channel 0) label sorts nextFirst .nil)

  /-- Advance the retained alternatives and preserve their labels, payloads
  and order. The flag permits dropping alternatives only for send anticipation. -/
  inductive StepMenuWith (accepts : List SortName → List SortName → Prop) : Action → Bool → Menu → Menu → Prop where
    | nil : StepMenuWith accepts event canDiscard .nil .nil
    | keep : StepWith accepts event before after → StepMenuWith accepts event canDiscard rest nextRest →
        StepMenuWith accepts event canDiscard (.cons label sorts before rest) (.cons label sorts after nextRest)
    | discard : StepMenuWith accepts event true rest nextRest →
        StepMenuWith accepts event true (.cons label sorts before rest) nextRest
end

/-- The journal's global transitions, with the declared payload in each event. -/
abbrev Step : Action → Runtime → Runtime → Prop := StepWith Eq

abbrev StepMenu : Action → Bool → Menu → Menu → Prop := StepMenuWith Eq

/-- Variance-aware reduction. Every retained branch must accept the one
actual payload carried by the send, which is recorded in its pending entry. -/
abbrev SubsortedStep (subsort : SortName → SortName → Prop) :
    Action → Runtime → Runtime → Prop := StepWith (PayloadSubsort subsort)

variable {accepts : List SortName → List SortName → Prop}

theorem StepWith.of_exposes {event : Action} {before head after : Runtime}
    (exposed : Term.Exposes before head) (moved : StepWith accepts event head after) :
    StepWith accepts event before after := by
  induction exposed with
  | «end» | branch => exact moved
  | unfold _ ih => exact .unfold (ih moved)

theorem StepWith.at_exposed {accepts : List SortName → List SortName → Prop}
    {event : Action} {before head after : Runtime}
    (moved : StepWith accepts event before after) (exposed : Term.Exposes before head) :
    StepWith accepts event head after := by
  induction exposed with
  | «end» | branch => exact moved
  | unfold _ ih =>
    cases moved with
    | unfold moved => exact ih moved

theorem StepWith.mono {checks : List SortName → List SortName → Prop} {event : Action} {before after : Runtime}
    (moved : StepWith accepts event before after) (included : ∀ {actual declared}, accepts actual declared → checks actual declared) :
    StepWith checks event before after := by
  refine StepWith.rec
    (motive_1 := fun event before after _ => StepWith checks event before after)
    (motive_2 := fun event discards before after _ => StepMenuWith checks event discards before after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved
  · intro _ _ _ _ _ _ _ _ selected payload
    exact .send selected (included payload)
  · intros
    exact .receive
  · intro _ _ _ _ moved
    exact .unfold moved
  · intro _ _ _ _ _ _ _ _ different _ moved
    exact .underReady different moved
  · intro _ _ _ _ _ _ _ _ _ _ same different _ moved
    exact .anticipateSend same different moved
  · intro _ _ _ _ _ _ permits _ moved
    exact .underPending permits moved
  · intros
    exact .nil
  · intro _ _ _ _ _ _ _ _ _ _ first rest
    exact .keep first rest
  · intro _ _ _ _ _ _ _ tail
    exact .discard tail

theorem SubsortedStep.of_exact (subsort : SortName → SortName → Prop)
    (reflexive : ∀ sort, subsort sort sort) {event : Action} {before after : Runtime}
    (moved : Step event before after) :
    SubsortedStep subsort event before after :=
  moved.mono (fun equal => equal ▸ ListRelated.refl reflexive _)

theorem subsortedStep_eq_iff {event : Action} {before after : Runtime} :
    SubsortedStep Eq event before after ↔ Step event before after :=
  ⟨fun step => step.mono ListRelated.eq_iff.mp, SubsortedStep.of_exact Eq (fun _ => rfl)⟩

/-- Receiving on the head pending channel consumes its recorded message
and exposes its continuation. -/
theorem pending_receive_eq {event : Action} {channel : Channel Role}
    {label : Label} {sorts : List SortName} {next after : Runtime}
    (receiving : event.direction = .receive) (same : Global.channel event.communication = channel)
    (moved : StepWith accepts event (.branch (.pending channel 0) label sorts next .nil) after) :
    event.communication.label = label ∧ event.communication.payloads = sorts ∧ after = next := by
  cases moved with
  | receive => exact ⟨rfl, rfl, rfl⟩
  | underPending permitted _ =>
    rcases permitted with sends | different
    · cases receiving.symm.trans sends
    · exact (different same).elim

/-- A finite run of the global semantics from source syntax. -/
def Traces (global : Scoped.Global Role Label SortName 0) (trace : List Action) : Prop :=
  ∃ after, Run Step trace (Async.initial global) after

theorem _root_.Mpst.Scoped.Async.At.distinctLabels [DecidableEq Label] {tag : Label}
    {payload : List SortName} {index : Nat} {next : Runtime} {menu : Menu}
    (branch : At tag payload next index menu) (distinct : menu.distinctAlternatives) :
    next.distinctLabels := by
  induction branch with
  | here => exact (Bool.and_eq_true_iff.mp distinct).1
  | there _ ih => exact ih (Bool.and_eq_true_iff.mp distinct).2

private theorem distinct_ready_after_menu [DecidableEq Label] {channel : Channel Role}
    {label label' : Label} {sorts sorts' : List SortName} {next next' : Runtime} {rest rest' : Menu}
    (distinct : (.branch (.ready channel) label sorts next rest : Runtime).distinctLabels)
    (retains : (Branches.cons label sorts next rest).distinctAlternatives →
      (Branches.cons label' sorts' next' rest').distinctAlternatives ∧
        (Branches.cons label' sorts' next' rest').labels.Sublist (Branches.cons label sorts next rest).labels) :
    (Term.branch (.ready channel) label' sorts' next' rest').distinctLabels := by
  have ⟨head, tail⟩ := Bool.and_eq_true_iff.mp distinct
  obtain ⟨labels, sub⟩ := retains (Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp head).2, tail⟩)
  have unique := sub.nodup (of_decide_eq_true (Bool.and_eq_true_iff.mp head).1)
  have ⟨newHead, newTail⟩ := Bool.and_eq_true_iff.mp labels
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨decide_eq_true unique, newHead⟩, newTail⟩

/-- Global reduction retains the relative order of the branch labels
and preserves the distinct-label invariant in every continuation. -/
theorem StepWith.preserves_distinctLabels [DecidableEq Label] {event : Action} {before after : Runtime}
    (moved : StepWith accepts event before after) (distinct : before.distinctLabels) :
    after.distinctLabels := by
  refine StepWith.rec
    (motive_1 := fun _ before after _ => before.distinctLabels → after.distinctLabels)
    (motive_2 := fun _ _ before after _ =>
      before.distinctAlternatives → after.distinctAlternatives ∧ after.labels.Sublist before.labels)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved distinct
  · intro _ _ _ _ _ _ _ _ selected _ valid
    simp only [Term.distinctLabels, Branches.labels, Branches.distinctAlternatives, Bool.and_eq_true]
    have branchValid := Bool.and_eq_true_iff.mp valid
    exact ⟨⟨by simp, selected.distinctLabels (Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp branchValid.1).2, branchValid.2⟩)⟩, trivial⟩
  · intro _ _ valid
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2
  · intro _ _ _ _ ih valid
    exact ih (Term.distinctLabels_unfold valid)
  · intro _ _ _ _ _ _ _ _ _ _ ih valid
    exact distinct_ready_after_menu valid ih
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih valid
    exact distinct_ready_after_menu valid ih
  · intro _ _ _ _ _ _ _ _ ih valid
    exact Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨by simp [Branches.labels], ih (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2⟩, rfl⟩
  · intros
    exact ⟨rfl, .slnil⟩
  · intro _ _ _ _ _ _ _ _ _ _ ihFirst ihRest valid
    have ⟨head, tail⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨after, sub⟩ := ihRest tail
    exact ⟨Bool.and_eq_true_iff.mpr ⟨ihFirst head, after⟩, sub.cons_cons _⟩
  · intro _ _ _ _ _ _ _ ih valid
    obtain ⟨after, sub⟩ := ih (Bool.and_eq_true_iff.mp valid).2
    exact ⟨after, sub.cons _⟩

end Mpst.Scoped.Async.Association
