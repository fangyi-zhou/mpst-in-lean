import Mpst.Process.Core.Typing
import Mpst.Scoped.Syntax.LocalHead

namespace Mpst.Process

variable {Role Label SortName : Type} {Value : SortName → Type} {depth : Nat}

/-- Expose an endpoint's next communication or successful termination. -/
inductive Exposes : Proc Role Label Value depth → Proc Role Label Value depth → Prop where
  | stop : Exposes .stop .stop
  | send : Exposes (.send peer message next) (.send peer message next)
  | recv : Exposes (.recv peer inputs) (.recv peer inputs)
  | condTrue : Exposes yes head → Exposes (.cond true yes no) head
  | condFalse : Exposes no head → Exposes (.cond false yes no) head
  | roll : Exposes program head → Exposes (.roll program) head
  | unfold : Exposes body.unfold head → Exposes (.mu body) head

abbrev Terminates (program : Proc Role Label Value depth) : Prop := Exposes program .stop

theorem Terminates.exposes_end {program : Proc Role Label Value depth}
    {type : Scoped.Local Role Label SortName depth} (done : Terminates program)
    (typed : Typed program type) : Scoped.Local.Exposes type .end := by
  change Exposes program .stop at done
  generalize same : (Proc.stop : Proc Role Label Value depth) = head at done
  induction done generalizing type with
  | stop => cases typed; exact .end
  | send | recv => cases same
  | condTrue _ ih => cases typed with | cond yes _ => exact ih yes same
  | condFalse _ ih => cases typed with | cond _ no => exact ih no same
  | roll _ ih => cases typed with | roll body => exact .unfold (ih body same)
  | unfold _ ih => cases typed with | mu body => exact .unfold (ih body.unfold same)

theorem Exposes.step {program head after : Proc Role Label Value depth} {direction : Direction}
    {peer : Role} {message : Message Label Value} (exposed : Exposes program head)
    (step : Step peer message direction head after) : Step peer message direction program after := by
  induction exposed with
  | stop | send | recv => exact step
  | condTrue _ ih => exact .condTrue (ih step)
  | condFalse _ ih => exact .condFalse (ih step)
  | roll _ ih => exact .roll (ih step)
  | unfold _ ih => exact .unfold (ih step)

private inductive Conditions : Proc Role Label Value depth → Proc Role Label Value depth → Prop where
  | refl : Conditions program program
  | yes : Conditions yes result → Conditions (.cond true yes no) result
  | no : Conditions no result → Conditions (.cond false yes no) result

private theorem Conditions.exposes {first next head : Proc Role Label Value depth}
    (evaluated : Conditions first next) (step : Exposes next head) : Exposes first head := by
  induction evaluated with
  | refl => exact step
  | yes _ ih => exact .condTrue (ih step)
  | no _ ih => exact .condFalse (ih step)

private def nonConditional : Proc Role Label Value depth → Bool
  | .cond .. => false
  | _ => true

private theorem Exposes.nonConditional {program head : Proc Role Label Value depth}
    (exposed : Exposes program head) : nonConditional head = true := by
  induction exposed with
  | stop | send | recv => rfl
  | condTrue _ ih | condFalse _ ih | roll _ ih | unfold _ ih => exact ih

private theorem Typed.resolveConditions : ∀ {program : Proc Role Label Value depth}
    {type : Scoped.Local Role Label SortName depth}, Typed program type →
    ∃ result, Conditions program result ∧ Typed result type ∧ nonConditional result = true
  | _, _, .stop => ⟨_, .refl, .stop, rfl⟩
  | _, _, .send selection next => ⟨_, .refl, .send selection next, rfl⟩
  | _, _, .recv inputs => ⟨_, .refl, .recv inputs, rfl⟩
  | _, _, .mu body => ⟨_, .refl, .mu body, rfl⟩
  | _, _, .roll typed => ⟨_, .refl, .roll typed, rfl⟩
  | _, _, .var => ⟨_, .refl, .var, rfl⟩
  | _, _, .cond (test := true) yes _ =>
    let ⟨_, branch, typed, normal⟩ := yes.resolveConditions
    ⟨_, .yes branch, typed, normal⟩
  | _, _, .cond (test := false) _ no =>
    let ⟨_, branch, typed, normal⟩ := no.resolveConditions
    ⟨_, .no branch, typed, normal⟩

/-- Every head exposed by the local type is implemented by an exposed process
head at that type. -/
theorem Typed.exposes {program : Proc Role Label Value depth}
    {type head : Scoped.Local Role Label SortName depth} (typed : Typed program type)
    (exposed : Scoped.Local.Exposes type head) :
    ∃ next, Exposes program next ∧ Typed next head := by
  induction exposed generalizing program with
  | «end» =>
    obtain ⟨_, evaluated, next, normal⟩ := typed.resolveConditions
    cases next with
    | stop => exact ⟨_, evaluated.exposes .stop, .stop⟩
    | cond => cases normal
  | branch =>
    obtain ⟨_, evaluated, next, normal⟩ := typed.resolveConditions
    cases next with
    | send selects tail => exact ⟨_, evaluated.exposes .send, .send selects tail⟩
    | recv inputs => exact ⟨_, evaluated.exposes .recv, .recv inputs⟩
    | cond => cases normal
  | unfold _ ih =>
    obtain ⟨_, evaluated, next, normal⟩ := typed.resolveConditions
    cases next with
    | mu body =>
      obtain ⟨_, hot, headTyping⟩ := ih body.unfold
      exact ⟨_, evaluated.exposes (.unfold hot), headTyping⟩
    | roll body =>
      obtain ⟨_, hot, headTyping⟩ := ih body
      exact ⟨_, evaluated.exposes (.roll hot), headTyping⟩
    | cond => cases normal

theorem Typed.terminates {program : Proc Role Label Value depth}
    {type : Scoped.Local Role Label SortName depth} (typed : Typed program type)
    (exposed : Scoped.Local.Exposes type .end) : Terminates program := by
  obtain ⟨_, hot, headTyping⟩ := typed.exposes exposed
  have normal := hot.nonConditional
  cases headTyping with
  | stop => exact hot
  | cond => cases normal

theorem Typed.send_ready {program : Proc Role Label Value depth} {peer : Role} {label : Label}
    {sorts : List SortName} {type next : Scoped.Local Role Label SortName depth}
    (typed : Typed program type) (enabled : Scoped.Local.Step .send peer label sorts type next) :
    ∃ message after, Step peer message .send program after := by
  obtain ⟨_, exposed, headStep⟩ := enabled.exposes
  cases headStep with
  | select =>
    obtain ⟨_, hot, headTyping⟩ := typed.exposes exposed
    have normal := hot.nonConditional
    cases headTyping with
    | send => exact ⟨_, _, hot.step .send⟩
    | cond => cases normal

/-- A type waiting for an input on a channel exposes the same receive
in any process implementing it. No payload value is needed. -/
theorem Typed.receive_exposed {program : Proc Role Label Value depth} {peer : Role}
    {type next : Scoped.Local Role Label SortName depth} {label : Label} {sorts : List SortName}
    (typed : Typed program type) (enabled : Scoped.Local.Step .receive peer label sorts type next) :
    ∃ inputs, Exposes program (.recv peer inputs) := by
  obtain ⟨_, exposed, headStep⟩ := enabled.exposes
  cases headStep with
  | select =>
    obtain ⟨_, hot, headTyping⟩ := typed.exposes exposed
    have normal := hot.nonConditional
    cases headTyping with
    | recv => exact ⟨_, hot⟩
    | cond => cases normal

private theorem TypedInputs.realizes {inputs : Inputs Role Label Value depth}
    {types : Scoped.Branches (Direction × Role) Label SortName depth}
    {label : Label} {sorts : List SortName} {nextType : Scoped.Local Role Label SortName depth}
    (selected : Scoped.Branches.Selects label sorts nextType types)
    (typed : TypedInputs inputs types) (payload : Payload Value sorts) :
    ∃ after, Inputs.Selects ⟨label, sorts, payload⟩ after inputs ∧ Typed after nextType := by
  induction selected generalizing inputs with
  | here =>
    cases typed with
    | cons next _ => exact ⟨_, .here, next payload⟩
  | there _ ih =>
    cases typed with
    | cons _ rest =>
      obtain ⟨_, action, continuation⟩ := ih rest
      exact ⟨_, .there action, continuation⟩

theorem Typed.receive_ready {program : Proc Role Label Value depth} {peer : Role}
    {message : Message Label Value} {type next : Scoped.Local Role Label SortName depth}
    (typed : Typed program type)
    (enabled : Scoped.Local.Step .receive peer message.label message.sorts type next) :
    ∃ after, Step peer message .receive program after ∧ Typed after next := by
  obtain ⟨_, exposed, headStep⟩ := enabled.exposes
  cases headStep with
  | select selected =>
    obtain ⟨_, hot, headTyping⟩ := typed.exposes exposed
    have normal := hot.nonConditional
    cases headTyping with
    | recv inputs =>
      obtain ⟨_, received, nextTyped⟩ := TypedInputs.realizes selected inputs message.payload
      exact ⟨_, hot.step (.recv received), nextTyped⟩
    | cond => cases normal

/-- A send fixes its peer, message, and continuation. -/
theorem Step.send_deterministic {program firstAfter secondAfter : Proc Role Label Value depth}
    {firstPeer secondPeer : Role} {firstMessage secondMessage : Message Label Value}
    {direction otherDirection : Direction}
    (first : Step firstPeer firstMessage direction program firstAfter) (sending : direction = .send)
    (second : Step secondPeer secondMessage otherDirection program secondAfter) :
    otherDirection = .send ∧ secondPeer = firstPeer ∧ secondMessage = firstMessage ∧ secondAfter = firstAfter := by
  induction first generalizing secondPeer secondMessage otherDirection secondAfter with
  | send => cases second; exact ⟨rfl, rfl, rfl, rfl⟩
  | recv => cases sending
  | condTrue _ ih => cases second with | condTrue moved => exact ih sending moved
  | condFalse _ ih => cases second with | condFalse moved => exact ih sending moved
  | roll _ ih => cases second with | roll moved => exact ih sending moved
  | unfold _ ih => cases second with | unfold moved => exact ih sending moved

/-- A process that takes a send step has committed to that peer and message. -/
theorem Step.send_only {program firstAfter secondAfter : Proc Role Label Value depth}
    {firstPeer secondPeer : Role} {firstMessage secondMessage : Message Label Value}
    {direction otherDirection : Direction}
    (first : Step firstPeer firstMessage direction program firstAfter) (sending : direction = .send)
    (second : Step secondPeer secondMessage otherDirection program secondAfter) :
    otherDirection = .send ∧ secondPeer = firstPeer ∧ secondMessage = firstMessage := by
  obtain ⟨kind, peer, message, _⟩ := first.send_deterministic sending second
  exact ⟨kind, peer, message⟩

theorem Exposes.typed_head {program head : Proc Role Label Value depth}
    {type : Scoped.Local Role Label SortName depth} (exposed : Exposes program head)
    (typed : Typed program type) :
    ∃ visible, Scoped.Local.Exposes type visible ∧ Typed head visible := by
  induction exposed generalizing type with
  | stop =>
    cases typed
    exact ⟨_, .end, .stop⟩
  | send | recv =>
    cases typed
    exact ⟨_, .branch, by constructor <;> assumption⟩
  | condTrue _ ih =>
    cases typed with | cond yes _ => exact ih yes
  | condFalse _ ih =>
    cases typed with | cond _ no => exact ih no
  | roll _ ih =>
    cases typed with
    | roll body =>
      obtain ⟨_, visible, typing⟩ := ih body
      exact ⟨_, .unfold visible, typing⟩
  | unfold _ ih =>
    cases typed with
    | mu body =>
      obtain ⟨_, visible, typing⟩ := ih body.unfold
      exact ⟨_, .unfold visible, typing⟩

theorem Exposes.step_iff {program head after : Proc Role Label Value depth} {direction : Direction}
    {peer : Role} {message : Message Label Value} (exposed : Exposes program head) :
    Step peer message direction program after ↔ Step peer message direction head after := by
  refine ⟨?_, exposed.step⟩
  induction exposed with
  | stop | send | recv => exact id
  | condTrue _ ih =>
    intro move
    cases move with | condTrue move => exact ih move
  | condFalse _ ih =>
    intro move
    cases move with | condFalse move => exact ih move
  | roll _ ih =>
    intro move
    cases move with | roll move => exact ih move
  | unfold _ ih =>
    intro move
    cases move with | unfold move => exact ih move

end Mpst.Process
