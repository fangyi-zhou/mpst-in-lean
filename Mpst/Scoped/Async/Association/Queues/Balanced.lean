import Mpst.Scoped.Async.Association.Queues.Counting
import Mpst.Scoped.Async.Participation
import Mpst.Scoped.Syntax.Expose

namespace Mpst.Scoped.Async.Association

open OptionalDepth

variable {Role Label SortName : Type}
variable {accepts : List SortName → List SortName → Prop}

local notation "Runtime" => State Role Label SortName
local notation "Menu" => Alternatives Role Label SortName

mutual
  private def hasRole (ready pending : Channel Role → Bool) : {depth : Nat} → Runtime depth → Bool
    | _, .end | _, .var _ => false
    | _, .mu body => hasRole ready pending body
    | _, .branch (.ready channel) _ _ first rest =>
      ready channel || hasRole ready pending first || hasRoleIn ready pending rest
    | _, .branch (.pending channel 0) _ _ first _ =>
      pending channel || hasRole ready pending first
    | _, .branch (.pending channel (index + 1)) _ _ _ rest =>
      pending channel || hasRoleAt ready pending index rest

  private def hasRoleIn (ready pending : Channel Role → Bool) : {depth : Nat} → Menu depth → Bool
    | _, .nil => false
    | _, .cons _ _ first rest => hasRole ready pending first || hasRoleIn ready pending rest

  private def hasRoleAt (ready pending : Channel Role → Bool) : {depth : Nat} → Nat → Menu depth → Bool
    | _, _, .nil => false
    | _, 0, .cons _ _ first _ => hasRole ready pending first
    | _, index + 1, .cons _ _ _ rest => hasRoleAt ready pending index rest
end

mutual
  private theorem hasRole_rename (ready pending : Channel Role → Bool) :
      ∀ {source target : Nat} (term : Runtime source) (rho : Fin source → Fin target),
        hasRole ready pending (term.rename rho) = hasRole ready pending term
    | _, _, .end, _ => rfl
    | _, _, .var _, _ => rfl
    | _, _, .mu body, _ => hasRole_rename ready pending body _
    | _, _, .branch (.ready _) _ _ first rest, rho => by
      simp only [Term.rename, hasRole, hasRole_rename ready pending first rho, hasRoleIn_rename ready pending rest rho]
    | _, _, .branch (.pending _ 0) _ _ first _, rho => by
      simp only [Term.rename, hasRole, hasRole_rename ready pending first rho]
    | _, _, .branch (.pending _ (index + 1)) _ _ _ rest, rho => by
      simp only [Term.rename, hasRole, hasRoleAt_rename ready pending index rest rho]

  private theorem hasRoleIn_rename (ready pending : Channel Role → Bool) :
      ∀ {source target : Nat} (rest : Menu source) (rho : Fin source → Fin target),
        hasRoleIn ready pending (rest.rename rho) = hasRoleIn ready pending rest
    | _, _, .nil, _ => rfl
    | _, _, .cons _ _ first rest, rho => by
      simp only [Branches.rename, hasRoleIn, hasRole_rename ready pending first rho, hasRoleIn_rename ready pending rest rho]

  private theorem hasRoleAt_rename (ready pending : Channel Role → Bool) :
      ∀ {source target : Nat} (index : Nat) (rest : Menu source) (rho : Fin source → Fin target),
        hasRoleAt ready pending index (rest.rename rho) = hasRoleAt ready pending index rest
    | _, _, _, .nil, _ => rfl
    | _, _, 0, .cons _ _ first _, rho => hasRole_rename ready pending first rho
    | _, _, index + 1, .cons _ _ _ rest, rho => hasRoleAt_rename ready pending index rest rho
end

private abbrev AddsNoRole (ready pending : Channel Role → Bool) {source target : Nat}
    (uses : Fin source → Bool) (sigma : Fin source → Runtime target) : Prop :=
  ∀ index, uses index = true → hasRole ready pending (sigma index) = false

mutual
  private theorem hasRole_substitute (ready pending : Channel Role → Bool) :
      ∀ {source target : Nat} (term : Runtime source) (sigma : Fin source → Runtime target),
        AddsNoRole ready pending term.usesVar sigma →
          hasRole ready pending (term.substitute sigma) = hasRole ready pending term
    | _, _, .end, _, _ => rfl
    | _, _, .var index, _, avoids => avoids index (by simp [Term.usesVar])
    | _, _, .mu body, sigma, avoids => by
      apply hasRole_substitute ready pending body (liftSubstitution sigma)
      intro index occurs
      cases index using Fin.cases with
      | zero => rfl
      | succ smaller =>
        simpa only [liftSubstitution, Fin.cases_succ, hasRole_rename] using avoids smaller occurs
    | _, _, .branch (.ready _) _ _ first rest, sigma, avoids => by
      have firstUnchanged := hasRole_substitute ready pending first sigma
        (fun index occurs => avoids index (by simp [Term.usesVar, occurs]))
      have restUnchanged := hasRoleIn_substitute ready pending rest sigma
        (fun index occurs => avoids index (by simp [Term.usesVar, occurs]))
      simp only [Term.substitute, hasRole, firstUnchanged, restUnchanged]
    | _, _, .branch (.pending _ 0) _ _ first _, sigma, avoids => by
      have unchanged := hasRole_substitute ready pending first sigma
        (fun index occurs => avoids index (by simp [Term.usesVar, occurs]))
      simp only [Term.substitute, hasRole, unchanged]
    | _, _, .branch (.pending _ (index + 1)) _ _ _ rest, sigma, avoids => by
      have unchanged := hasRoleAt_substitute ready pending index rest sigma
        (fun index occurs => avoids index (by simp [Term.usesVar, occurs]))
      simp only [Term.substitute, hasRole, unchanged]

  private theorem hasRoleIn_substitute (ready pending : Channel Role → Bool) :
      ∀ {source target : Nat} (rest : Menu source) (sigma : Fin source → Runtime target),
        AddsNoRole ready pending rest.usesVar sigma →
          hasRoleIn ready pending (rest.substitute sigma) = hasRoleIn ready pending rest
    | _, _, .nil, _, _ => rfl
    | _, _, .cons _ _ first rest, sigma, avoids => by
      have firstUnchanged := hasRole_substitute ready pending first sigma
        (fun index occurs => avoids index (by simp [Branches.usesVar, occurs]))
      have restUnchanged := hasRoleIn_substitute ready pending rest sigma
        (fun index occurs => avoids index (by simp [Branches.usesVar, occurs]))
      simp only [Branches.substitute, hasRoleIn, firstUnchanged, restUnchanged]

  private theorem hasRoleAt_substitute (ready pending : Channel Role → Bool) :
      ∀ {source target : Nat} (index : Nat) (rest : Menu source) (sigma : Fin source → Runtime target),
        AddsNoRole ready pending rest.usesVar sigma →
          hasRoleAt ready pending index (rest.substitute sigma) = hasRoleAt ready pending index rest
    | _, _, _, .nil, _, _ => rfl
    | _, _, 0, .cons _ _ first _, sigma, avoids =>
      hasRole_substitute ready pending first sigma (fun index occurs => avoids index (by simp [Branches.usesVar, occurs]))
    | _, _, index + 1, .cons _ _ _ rest, sigma, avoids =>
      hasRoleAt_substitute ready pending index rest sigma (fun index occurs => avoids index (by simp [Branches.usesVar, occurs]))
end

mutual
  private theorem hasRole_before_substitute (ready pending : Channel Role → Bool) :
      ∀ {source target : Nat} (term : Runtime source) (sigma : Fin source → Runtime target),
        hasRole ready pending (term.substitute sigma) = false → hasRole ready pending term = false
    | _, _, .end, _, _ => rfl
    | _, _, .var _, _, _ => rfl
    | _, _, .mu body, sigma, absent =>
      hasRole_before_substitute ready pending body (liftSubstitution sigma) absent
    | _, _, .branch (.ready _) _ _ first rest, sigma, absent => by
      simp only [Term.substitute, hasRole, Bool.or_eq_false_iff] at absent ⊢
      exact ⟨⟨absent.1.1, hasRole_before_substitute ready pending first sigma absent.1.2⟩,
        hasRoleIn_before_substitute ready pending rest sigma absent.2⟩
    | _, _, .branch (.pending _ 0) _ _ first _, sigma, absent => by
      simp only [Term.substitute, hasRole, Bool.or_eq_false_iff] at absent ⊢
      exact ⟨absent.1, hasRole_before_substitute ready pending first sigma absent.2⟩
    | _, _, .branch (.pending _ (index + 1)) _ _ _ rest, sigma, absent => by
      simp only [Term.substitute, hasRole, Bool.or_eq_false_iff] at absent ⊢
      exact ⟨absent.1, hasRoleAt_before_substitute ready pending index rest sigma absent.2⟩

  private theorem hasRoleIn_before_substitute (ready pending : Channel Role → Bool) :
      ∀ {source target : Nat} (menu : Menu source) (sigma : Fin source → Runtime target),
        hasRoleIn ready pending (menu.substitute sigma) = false → hasRoleIn ready pending menu = false
    | _, _, .nil, _, _ => rfl
    | _, _, .cons _ _ first rest, sigma, absent => by
      simp only [Branches.substitute, hasRoleIn, Bool.or_eq_false_iff] at absent ⊢
      exact ⟨hasRole_before_substitute ready pending first sigma absent.1,
        hasRoleIn_before_substitute ready pending rest sigma absent.2⟩

  private theorem hasRoleAt_before_substitute (ready pending : Channel Role → Bool) :
      ∀ {source target : Nat} (index : Nat) (menu : Menu source) (sigma : Fin source → Runtime target),
        hasRoleAt ready pending index (menu.substitute sigma) = false → hasRoleAt ready pending index menu = false
    | _, _, _, .nil, _, _ => rfl
    | _, _, 0, .cons _ _ first _, sigma, absent => hasRole_before_substitute ready pending first sigma absent
    | _, _, index + 1, .cons _ _ _ rest, sigma, absent => hasRoleAt_before_substitute ready pending index rest sigma absent
end

private theorem hasRole_unfold_absent (ready pending : Channel Role → Bool) {depth : Nat} {body : Runtime (depth + 1)}
    (absent : hasRole ready pending body = false) : hasRole ready pending body.unfold = false := by
  unfold Term.unfold
  rw [hasRole_substitute ready pending, absent]
  intro index _
  cases index using Fin.cases
  · exact absent
  · rfl

private theorem hasRole_unfold (ready pending : Channel Role → Bool) {depth : Nat} (body : Runtime (depth + 1)) :
    hasRole ready pending body.unfold = hasRole ready pending body := by
  by_cases absent : hasRole ready pending body = false
  · exact (hasRole_unfold_absent ready pending absent).trans absent.symm
  · have after : hasRole ready pending body.unfold ≠ false :=
      fun impossible => absent (hasRole_before_substitute ready pending body _ impossible)
    exact (Bool.eq_true_of_ne_false after).trans (Bool.eq_true_of_ne_false absent).symm

private theorem hasRoleIn_absent_at (ready pending : Channel Role → Bool)
    {depth index : Nat} {menu : Menu depth} {label : Label} {sorts : List SortName} {next : Runtime depth}
    (atBranch : At label sorts next index menu) (absent : hasRoleIn ready pending menu = false) :
    hasRole ready pending next = false := by
  induction atBranch with
  | here => exact (Bool.or_eq_false_iff.mp absent).1
  | there _ ih => exact ih (Bool.or_eq_false_iff.mp absent).2

private theorem hasRole_step_absent (ready pending : Channel Role → Bool)
    (covered : ∀ channel, ready channel = false → pending channel = false)
    {depth : Nat} {event : Event Role Label SortName} {before after : Runtime depth}
    (moved : StepWith accepts event before after) (absent : hasRole ready pending before = false) :
    hasRole ready pending after = false := by
  refine StepWith.rec
    (motive_1 := fun _ before after _ => hasRole ready pending before = false → hasRole ready pending after = false)
    (motive_2 := fun _ _ before after _ => hasRoleIn ready pending before = false → hasRoleIn ready pending after = false)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved absent
  · intro _ _ _ label sorts first rest message chosen _ absent
    have outside : ready (Global.channel message) = false ∧
        hasRoleIn ready pending (.cons label sorts first rest) = false := by
      simp only [hasRole, hasRoleIn, Bool.or_eq_false_iff] at absent ⊢
      exact ⟨absent.1.1, absent.1.2, absent.2⟩
    simp only [hasRole, covered _ outside.1, hasRoleIn_absent_at ready pending chosen outside.2, Bool.or_self]
  · intro _ _ absent
    exact (Bool.or_eq_false_iff.mp absent).2
  · intro _ _ _ _ ih absent
    exact ih (hasRole_unfold_absent ready pending absent)
  · intro _ _ _ _ _ _ _ _ _ _ ih absent
    simp only [hasRole, Bool.or_eq_false_iff] at absent ⊢
    obtain ⟨first, rest⟩ := Bool.or_eq_false_iff.mp (ih (Bool.or_eq_false_iff.mpr ⟨absent.1.2, absent.2⟩))
    exact ⟨⟨absent.1.1, first⟩, rest⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih absent
    simp only [hasRole, Bool.or_eq_false_iff] at absent ⊢
    obtain ⟨first, rest⟩ := Bool.or_eq_false_iff.mp (ih (Bool.or_eq_false_iff.mpr ⟨absent.1.2, absent.2⟩))
    exact ⟨⟨absent.1.1, first⟩, rest⟩
  · intro _ _ _ _ _ _ _ _ ih absent
    obtain ⟨here, deeper⟩ := Bool.or_eq_false_iff.mp absent
    exact Bool.or_eq_false_iff.mpr ⟨here, ih deeper⟩
  · intro _ _ _
    rfl
  · intro _ _ _ _ _ _ _ _ _ _ first rest absent
    obtain ⟨head, tail⟩ := Bool.or_eq_false_iff.mp absent
    exact Bool.or_eq_false_iff.mpr ⟨first head, rest tail⟩
  · intro _ _ _ _ _ _ _ ih absent
    exact ih (Bool.or_eq_false_iff.mp absent).2

mutual
  private theorem no_pending_roles_initial (pending : Channel Role → Bool) :
      ∀ {depth : Nat} (state : Scoped.Global Role Label SortName depth),
        hasRole (fun _ => false) pending (initial state) = false
    | _, .end => rfl
    | _, .var _ => rfl
    | _, .mu body => no_pending_roles_initial pending body
    | _, .branch _ _ _ first rest => by
      simp [initial, hasRole, no_pending_roles_initial pending first, no_pending_roles_initialMenu pending rest]

  private theorem no_pending_roles_initialMenu (pending : Channel Role → Bool) :
      ∀ {depth : Nat} (menu : Branches (Channel Role) Label SortName depth),
        hasRoleIn (fun _ => false) pending (initialAlternatives menu) = false
    | _, .nil => rfl
    | _, .cons _ _ first rest => by
      simp [initialAlternatives, hasRoleIn, no_pending_roles_initial pending first, no_pending_roles_initialMenu pending rest]
end

variable [DecidableEq Role]

private def involves (role : Role) (channel : Channel Role) : Bool :=
  decide (role = channel.sender ∨ role = channel.receiver)

/-- Membership in the journal's `roles`, including senders of en-route messages. -/
def hasParticipant {depth : Nat} (role : Role) (state : Runtime depth) : Bool :=
  hasRole (involves role) (involves role) state

/-- Participants in an open menu and in its selected continuation.
    These are the two traversals used by hasParticipant. -/
def hasParticipantIn {depth : Nat} (role : Role) (menu : Menu depth) : Bool :=
  hasRoleIn (involves role) (involves role) menu

def hasParticipantAt {depth : Nat} (role : Role) (index : Nat) (menu : Menu depth) : Bool :=
  hasRoleAt (involves role) (involves role) index menu

theorem hasParticipant_ready {depth : Nat} (role : Role) (c : Channel Role)
    (l : Label) (args : List SortName) (g : Runtime depth) (gs : Menu depth) :
    hasParticipant role (.branch (.ready c) l args g gs) =
      (decide (role = c.sender ∨ role = c.receiver) || hasParticipantIn role (.cons l args g gs)) := by
  simp only [hasParticipant, hasParticipantIn, hasRole, hasRoleIn, involves, Bool.or_assoc]

theorem hasParticipant_pending {depth : Nat} (role : Role) (c : Channel Role) (j : Nat)
    (l : Label) (args : List SortName) (g : Runtime depth) (gs : Menu depth) :
    hasParticipant role (.branch (.pending c j) l args g gs) =
      (decide (role = c.sender ∨ role = c.receiver) || hasParticipantAt role j (.cons l args g gs)) := by
  cases j <;> rfl

theorem hasParticipant_unfold {depth : Nat} (role : Role) (body : Runtime (depth + 1)) :
    hasParticipant role body.unfold = hasParticipant role (.mu body) :=
  hasRole_unfold _ _ body

/-- Membership in `aRoles`. At an en-route head only the receiver has an action. -/
def hasActingParticipant {depth : Nat} (role : Role) (state : Runtime depth) : Bool :=
  hasRole (involves role) (fun channel => decide (role = channel.receiver)) state

/-- Membership in `sRoles`, the senders of en-route messages. -/
def hasQueuedSender {depth : Nat} (role : Role) (state : Runtime depth) : Bool :=
  hasRole (fun _ => false) (fun channel => decide (role = channel.sender)) state

private theorem involves_split (role : Role) (channel : Channel Role) :
    involves role channel = (decide (role = channel.receiver) || decide (role = channel.sender)) := by
  simp [involves, Bool.or_comm]

mutual
  /-- A participant either has a remaining local action or owns an en-route
  message. The scopes include exactly the retained alternatives of a pending head. -/
  theorem hasParticipant_split (role : Role) :
      ∀ {depth : Nat} (term : Runtime depth),
        hasParticipant role term = (hasActingParticipant role term || hasQueuedSender role term)
    | _, .end | _, .var _ => rfl
    | _, .mu body => hasParticipant_split role body
    | _, .branch (.ready _) _ _ first rest => by
      simp only [hasParticipant, hasActingParticipant, hasQueuedSender, hasRole, Bool.false_or]
      rw [show hasRole (involves role) (involves role) first = _ from hasParticipant_split role first,
        hasParticipant_menu_split role rest]
      ac_rfl
    | _, .branch (.pending _ 0) _ _ first _ => by
      simp only [hasParticipant, hasActingParticipant, hasQueuedSender, hasRole, involves_split]
      rw [show hasRole (involves role) (involves role) first = _ from hasParticipant_split role first]
      ac_rfl
    | _, .branch (.pending _ (index + 1)) _ _ _ rest => by
      simp only [hasParticipant, hasActingParticipant, hasQueuedSender, hasRole, involves_split]
      rw [hasParticipant_menu_at_split role index rest]
      ac_rfl

  private theorem hasParticipant_menu_split (role : Role) :
      ∀ {depth : Nat} (menu : Menu depth),
        hasRoleIn (involves role) (involves role) menu =
          (hasRoleIn (involves role) (fun channel => decide (role = channel.receiver)) menu ||
            hasRoleIn (fun _ => false) (fun channel => decide (role = channel.sender)) menu)
    | _, .nil => rfl
    | _, .cons _ _ first rest => by
      simp only [hasRoleIn]
      rw [show hasRole (involves role) (involves role) first = _ from hasParticipant_split role first,
        hasParticipant_menu_split role rest]
      ac_rfl

  private theorem hasParticipant_menu_at_split (role : Role) :
      ∀ {depth : Nat} (index : Nat) (menu : Menu depth),
        hasRoleAt (involves role) (involves role) index menu =
          (hasRoleAt (involves role) (fun channel => decide (role = channel.receiver)) index menu ||
            hasRoleAt (fun _ => false) (fun channel => decide (role = channel.sender)) index menu)
    | _, _, .nil => rfl
    | _, 0, .cons _ _ first _ => hasParticipant_split role first
    | _, index + 1, .cons _ _ _ rest => hasParticipant_menu_at_split role index rest
end

omit [DecidableEq Role] in
private theorem hasRoleAt_of_at (ready pending : Channel Role → Bool)
    {depth index : Nat} {menu : Menu depth} {label : Label} {sorts : List SortName} {next : Runtime depth}
    (selected : At label sorts next index menu) :
    hasRoleAt ready pending index menu = hasRole ready pending next := by
  induction selected with
  | here => rfl
  | there _ ih => exact ih

/-- Participation along a finite unfolding path witnesses an acting role
in the journal's structural test. -/
theorem hasActingParticipant_of_participates {n : Nat} {role : Fin n}
    {state : State (Fin n) Label SortName 0} (participates : Participates role state) :
    hasActingParticipant role state = true := by
  induction participates with
  | ready involved => simp [hasActingParticipant, hasRole, involves, involved]
  | pending receiver =>
    rename_i channel selected label sorts first rest
    cases selected <;> simp [hasActingParticipant, hasRole, receiver]
  | underReady selected rest ih =>
    apply Bool.eq_true_of_ne_false
    intro absent
    simp only [hasActingParticipant, hasRole, Bool.or_eq_false_iff] at absent
    have noBranch := hasRoleIn_absent_at (involves role) (fun channel => decide (role = channel.receiver))
      selected (Bool.or_eq_false_iff.mpr ⟨absent.1.2, absent.2⟩)
    exact Bool.noConfusion (noBranch.symm.trans ih)
  | underPending selected rest ih =>
    cases selected with
    | here => exact Bool.or_eq_true_iff.mpr (.inr ih)
    | there selected =>
      simp only [hasActingParticipant, hasRole, hasRoleAt_of_at (involves role) _ selected]
      exact Bool.or_eq_true_iff.mpr (.inr ih)
  | unfold _ ih =>
    apply Bool.eq_true_of_ne_false
    intro absent
    exact Bool.noConfusion ((hasRole_unfold_absent (involves role) _ absent).symm.trans ih)

omit [DecidableEq Role] in
mutual
  private theorem initial_roles_independent (ready pending other : Channel Role → Bool) :
      ∀ {depth : Nat} (source : Scoped.Global Role Label SortName depth),
        hasRole ready pending (initial source) = hasRole ready other (initial source)
    | _, .end | _, .var _ => rfl
    | _, .mu body => initial_roles_independent ready pending other body
    | _, .branch _ _ _ first rest => by
      simp only [initial, hasRole, initial_roles_independent ready pending other first,
        initial_menu_roles_independent ready pending other rest]

  private theorem initial_menu_roles_independent (ready pending other : Channel Role → Bool) :
      ∀ {depth : Nat} (source : Branches (Channel Role) Label SortName depth),
        hasRoleIn ready pending (initialAlternatives source) = hasRoleIn ready other (initialAlternatives source)
    | _, .nil => rfl
    | _, .cons _ _ first rest => by
      simp only [initialAlternatives, hasRoleIn, initial_roles_independent ready pending other first,
        initial_menu_roles_independent ready pending other rest]
end

theorem initial_roles_act {depth : Nat} (role : Role) (source : Scoped.Global Role Label SortName depth) :
    hasParticipant role (initial source) = hasActingParticipant role (initial source) :=
  initial_roles_independent _ _ _ source

theorem hasQueuedSender_initial {depth : Nat} (role : Role) (state : Scoped.Global Role Label SortName depth) :
    hasQueuedSender role (initial state) = false := no_pending_roles_initial _ state

theorem hasActingParticipant_ready_first {depth : Nat} {role : Role} {channel : Channel Role}
    {label : Label} {sorts : List SortName} {first : Runtime depth} {rest : Menu depth}
    (inactive : hasActingParticipant role (.branch (.ready channel) label sorts first rest) = false) :
    hasActingParticipant role first = false :=
  (Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp inactive).1).2

theorem hasActingParticipant_pending {depth : Nat} (role : Role) (channel : Channel Role)
    (label : Label) (sorts : List SortName) (next : Runtime depth) :
    hasActingParticipant role (.branch (.pending channel 0) label sorts next .nil) =
      (decide (role = channel.receiver) || hasActingParticipant role next) := rfl

theorem hasQueuedSender_ready_first {depth : Nat} {role : Role} {channel : Channel Role}
    {label : Label} {sorts : List SortName} {first : Runtime depth} {rest : Menu depth}
    (empty : hasQueuedSender role (.branch (.ready channel) label sorts first rest) = false) :
    hasQueuedSender role first = false := by
  exact (Bool.or_eq_false_iff.mp empty).1

theorem hasQueuedSender_pending {depth : Nat} (role : Role) (channel : Channel Role)
    (label : Label) (sorts : List SortName) (next : Runtime depth) :
    hasQueuedSender role (.branch (.pending channel 0) label sorts next .nil) =
      (decide (role = channel.sender) || hasQueuedSender role next) := rfl

private theorem hasQueuedSender_pending_at {depth index : Nat} (role : Role) (channel : Channel Role)
    {label selected : Label} {sorts payloads : List SortName} {first next : Runtime depth} {rest : Menu depth}
    (chosen : At selected payloads next index (.cons label sorts first rest)) :
    hasQueuedSender role (.branch (.pending channel index) label sorts first rest) =
      (decide (role = channel.sender) || hasQueuedSender role next) := by
  cases chosen with
  | here => rfl
  | there later => simp only [hasQueuedSender, hasRole, hasRoleAt_of_at _ _ later]

/-- Every nonempty projected FIFO identifies a queued sender in the
global type, including under ready choices and pending prefixes. -/
theorem hasQueuedSender_of_projected_fifo {n depth : Nat} {tracked : Cfsm.Channel n}
    {state : State (Fin n) Label SortName depth} {messages : List (Label × List SortName)}
    (fifo : ChannelProjection tracked state messages) (nonempty : messages ≠ []) :
    hasQueuedSender tracked.sender state = true := by
  refine ChannelProjection.rec
    (motive_1 := fun state messages _ => messages ≠ [] → hasQueuedSender tracked.sender state = true)
    (motive_2 := fun _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ ?_ fifo nonempty
  · intro nonempty
    exact (nonempty rfl).elim
  · intro _ nonempty
    exact (nonempty rfl).elim
  · intro _ nonempty
    exact (nonempty rfl).elim
  · intro _ _ _ _ _ _ _ _ _ head _ nonempty
    exact Bool.or_eq_true_iff.mpr (.inl (head nonempty))
  · intro _ _ _ _ _ _ _ _ _ channel chosen _ next nonempty
    rw [hasQueuedSender_pending_at tracked.sender channel chosen]
    by_cases same : tracked = fifoChannel channel
    · have sender : tracked.sender = channel.sender := congrArg Cfsm.Channel.sender same
      simp [sender]
    · exact Bool.or_eq_true_iff.mpr (.inr (next (by simpa [prependMessage, same] using nonempty)))
  · intros
    trivial
  · intros
    trivial

theorem StepWith.preserves_absent {depth : Nat} {event : Event Role Label SortName}
    {before after : Runtime depth} (moved : StepWith accepts event before after) (role : Role)
    (absent : hasParticipant role before = false) : hasParticipant role after = false :=
  hasRole_step_absent (involves role) (involves role) (fun _ same => same) moved absent

theorem StepWith.preserves_inactive {depth : Nat} {event : Event Role Label SortName}
    {before after : Runtime depth} (moved : StepWith accepts event before after) (role : Role)
    (inactive : hasActingParticipant role before = false) : hasActingParticipant role after = false := by
  apply hasRole_step_absent (involves role) (fun channel => decide (role = channel.receiver)) _ moved inactive
  intro channel off
  apply decide_eq_false
  intro receiver
  have involved : involves role channel = true := decide_eq_true (.inr receiver)
  cases off.symm.trans involved

/-- Unfolding a recursive runtime type preserves its acting participants. -/
theorem hasActingParticipant_unfold {depth : Nat} (role : Role) (body : Runtime (depth + 1)) :
    hasActingParticipant role body.unfold = hasActingParticipant role (.mu body) :=
  hasRole_unfold _ _ body

/-- Unfolding a recursive runtime type preserves its en-route senders. -/
theorem hasQueuedSender_unfold {depth : Nat} (role : Role) (body : Runtime (depth + 1)) :
    hasQueuedSender role body.unfold = hasQueuedSender role (.mu body) :=
  hasRole_unfold _ _ body

/-- Unfolding leading recursion preserves the current participant set. -/
theorem hasParticipant_exposes (role : Role) {before head : Runtime 0}
    (exposed : Term.Exposes before head) : hasParticipant role head = hasParticipant role before := by
  induction exposed with
  | «end» | branch => rfl
  | @unfold _ body _ ih =>
    rw [ih, hasParticipant_split role body.unfold, hasActingParticipant_unfold, hasQueuedSender_unfold,
      hasParticipant_split role (.mu body)]

omit [DecidableEq Role] in
private theorem hasRole_receive (ready pending : Channel Role → Bool)
    {depth : Nat} {event : Event Role Label SortName} {before after : Runtime depth}
    (moved : StepWith accepts event before after) (receives : event.direction = .receive)
    (ignored : pending (Global.channel event.communication) = false) :
    hasRole ready pending after = hasRole ready pending before := by
  refine StepWith.rec
    (motive_1 := fun event before after _ => event.direction = .receive →
      pending (Global.channel event.communication) = false → hasRole ready pending after = hasRole ready pending before)
    (motive_2 := fun event discard before after _ => event.direction = .receive → discard = false →
      pending (Global.channel event.communication) = false → hasRoleIn ready pending after = hasRoleIn ready pending before)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved receives ignored
  · intro _ _ _ _ _ _ _ _ _ _ impossible
    cases impossible
  · intro _ _ _ ignored
    simp only [hasRole, ignored, Bool.false_or]
  · intro _ _ body _ ih receives ignored
    exact (ih receives ignored).trans (hasRole_unfold ready pending body)
  · intro _ _ _ _ _ _ _ _ _ _ ih receives ignored
    have same := ih receives rfl ignored
    simpa only [hasRole, hasRoleIn, Bool.or_assoc] using congrArg (fun branches => ready _ || branches) same
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ impossible
    cases impossible
  · intro _ _ _ _ _ _ _ _ ih receives ignored
    simp only [hasRole, ih receives ignored]
  · intro _ _ _ _ _
    rfl
  · intro _ _ _ _ _ _ _ _ _ _ ihFirst ihRest receives keeps ignored
    simp only [hasRoleIn, ihFirst receives ignored, ihRest receives keeps ignored]
  · intro _ _ _ _ _ _ _ _ _ impossible
    cases impossible

theorem StepWith.receive_preserves_acting_others {depth : Nat} {event : Event Role Label SortName}
    {before after : Runtime depth} (moved : StepWith accepts event before after)
    (receives : event.direction = .receive) {role : Role} (other : role ≠ event.communication.receiver) :
    hasActingParticipant role after = hasActingParticipant role before :=
  hasRole_receive _ _ moved receives (decide_eq_false other)

theorem StepWith.receive_preserves_other_senders {depth : Nat} {event : Event Role Label SortName}
    {before after : Runtime depth} (moved : StepWith accepts event before after)
    (receives : event.direction = .receive) {role : Role} (other : role ≠ event.communication.sender) :
    hasQueuedSender role after = hasQueuedSender role before :=
  hasRole_receive _ _ moved receives (decide_eq_false other)

private def absentAndClosed {depth : Nat} (role : Role) (state : Runtime depth) : Bool :=
  !hasParticipant role state && decide (∀ index, state.usesVar index = false)

mutual
  /-- Participant depth from Definition 13. A free variable reached before
  the role becomes visible or absent makes the depth undefined. -/
  def participantDepth (role : Role) : {depth : Nat} → Runtime depth → Option Nat
    | _, .end => some 1
    | _, .var _ => none
    | _, term@(.mu body) =>
      if absentAndClosed role term then some 1 else participantDepth role body
    | _, term@(.branch (.ready channel) _ _ first rest) =>
      if absentAndClosed role term || involves role channel then some 1 else
        (maxDepth (participantDepth role first) (maxParticipantDepth role rest)).map (· + 1)
    | _, term@(.branch (.pending channel 0) _ _ first _) =>
      if absentAndClosed role term || decide (role = channel.receiver) then some 1 else
        (participantDepth role first).map (· + 1)
    | _, term@(.branch (.pending channel (index + 1)) _ _ _ rest) =>
      if absentAndClosed role term || decide (role = channel.receiver) then some 1 else
        (participantDepthAt role index rest).map (· + 1)

  private def maxParticipantDepth (role : Role) : {depth : Nat} → Menu depth → Option Nat
    | _, .nil => some 0
    | _, .cons _ _ first rest =>
      maxDepth (participantDepth role first) (maxParticipantDepth role rest)

  private def participantDepthAt (role : Role) : {depth : Nat} → Nat → Menu depth → Option Nat
    | _, _, .nil => none
    | _, 0, .cons _ _ first _ => participantDepth role first
    | _, index + 1, .cons _ _ _ rest => participantDepthAt role index rest
end

private theorem absentAndClosed_data {depth : Nat} {role : Role} {term : Runtime depth}
    (absent : absentAndClosed role term = true) :
    hasParticipant role term = false ∧ ∀ index, term.usesVar index = false := by
  simpa [absentAndClosed, Bool.and_eq_true_iff] using absent

private theorem absentAndClosed_substitute {source target : Nat} {role : Role} {term : Runtime source}
    (sigma : Fin source → Runtime target) (original : absentAndClosed role term = true) :
    absentAndClosed role (term.substitute sigma) = true := by
  obtain ⟨noneParticipate, closed⟩ := absentAndClosed_data original
  have subsClosed : ∀ index, (term.substitute sigma).usesVar index = false := by
    intro index
    apply Bool.eq_false_iff.mpr
    intro someUse
    obtain ⟨old, earlier, _⟩ := (term.usesVar_substitute_iff sigma index).mp someUse
    rw [closed old] at earlier
    cases earlier
  have subsAbsent : hasParticipant role (term.substitute sigma) = false := by
    unfold hasParticipant at noneParticipate ⊢
    rw [hasRole_substitute _ _ _ sigma, noneParticipate]
    intro index used
    rw [closed index] at used
    cases used
  simp [absentAndClosed, subsClosed, subsAbsent]

private theorem absentAndClosed_closed {role : Role} {term : Runtime 0}
    (absent : hasParticipant role term = false) : absentAndClosed role term = true := by
  have closed : ∀ index, term.usesVar index = false := fun index => index.elim0
  simp [absentAndClosed, absent, closed]

private theorem participantDepth_of_absent {depth : Nat} {role : Role} {term : Runtime depth}
    (absent : absentAndClosed role term = true) : participantDepth role term = some 1 := by
  cases term with
  | «end» => rfl
  | var index =>
    have impossible := (absentAndClosed_data absent).2 index
    simp [Term.usesVar] at impossible
  | mu body => simp [participantDepth, absent]
  | branch phase =>
    cases phase with
    | ready => simp [participantDepth, absent]
    | pending _ selected => cases selected <;> simp [participantDepth, absent]

private theorem positive_of_optional_succ {value : Option Nat} {bound : Nat}
    (found : value.map (· + 1) = some bound) : 0 < bound := by
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp found
  omega

/-- Every defined participant depth is positive. -/
private theorem participantDepth_positive (role : Role) :
    ∀ {depth : Nat} (term : Runtime depth) {bound : Nat}, participantDepth role term = some bound → 0 < bound
  | _, .end, _, defined => by
    have same : 1 = _ := Option.some.inj defined
    omega
  | _, .var _, _, defined => by cases defined
  | _, .mu body, _, defined => by
    rw [participantDepth] at defined
    split at defined
    · have same := Option.some.inj defined
      omega
    · exact participantDepth_positive role body defined
  | _, .branch (.ready _) _ _ _ _, _, defined
  | _, .branch (.pending _ 0) _ _ _ _, _, defined
  | _, .branch (.pending _ (_ + 1)) _ _ _ _, _, defined => by
    rw [participantDepth] at defined
    split at defined
    · have same := Option.some.inj defined
      omega
    · exact positive_of_optional_succ defined

private theorem depth_one_le (role : Role) {depth : Nat} (term : Runtime depth) :
    DepthLe (some 1) (participantDepth role term) :=
  fun _ defined => ⟨1, rfl, participantDepth_positive role term defined⟩

private theorem depthLe_of_stopping (role : Role) {source target : Nat}
    {before : Runtime source} {after : Runtime target} {hit : Bool} {oldBody newBody : Option Nat}
    (staysAbsent : absentAndClosed role before = true → absentAndClosed role after = true)
    (oldDepth : participantDepth role before = if absentAndClosed role before || hit then some 1 else oldBody)
    (newDepth : participantDepth role after = if absentAndClosed role after || hit then some 1 else newBody)
    (bounded : DepthLe newBody oldBody) : DepthLe (participantDepth role after) (participantDepth role before) := by
  by_cases old : absentAndClosed role before = true
  · rw [participantDepth_of_absent old, participantDepth_of_absent (staysAbsent old)]
    exact DepthLe.refl _
  · by_cases new : absentAndClosed role after = true
    · rw [participantDepth_of_absent new]
      exact depth_one_le role before
    · cases hit <;> simp [oldDepth, newDepth, old, new]
      · exact bounded
      · exact DepthLe.refl _

mutual
  private theorem participantDepth_substitute (role : Role) :
      ∀ {source target : Nat} (term : Runtime source) (sigma : Fin source → Runtime target),
        DepthLe (participantDepth role (term.substitute sigma)) (participantDepth role term)
    | _, _, .end, _ => DepthLe.refl _
    | _, _, .var _, _ => by intro _ impossible; cases impossible
    | _, _, .mu body, sigma =>
      depthLe_of_stopping role (hit := false) (absentAndClosed_substitute sigma)
        (by simp [participantDepth]) (by simp [Term.substitute, participantDepth])
        (participantDepth_substitute role body (liftSubstitution sigma))
    | _, _, .branch (.ready channel) _ _ first rest, sigma =>
      depthLe_of_stopping role (hit := involves role channel) (absentAndClosed_substitute sigma) rfl rfl
        (DepthLe.max (participantDepth_substitute role first sigma)
          (maxParticipantDepth_substitute role rest sigma)).succ
    | _, _, .branch (.pending channel 0) _ _ first _, sigma =>
      depthLe_of_stopping role (hit := decide (role = channel.receiver)) (absentAndClosed_substitute sigma) rfl rfl
        (participantDepth_substitute role first sigma).succ
    | _, _, .branch (.pending channel (index + 1)) _ _ _ rest, sigma =>
      depthLe_of_stopping role (hit := decide (role = channel.receiver)) (absentAndClosed_substitute sigma) rfl rfl
        (participantDepthAt_substitute role index rest sigma).succ

  private theorem maxParticipantDepth_substitute (role : Role) :
      ∀ {source target : Nat} (menu : Menu source) (sigma : Fin source → Runtime target),
        DepthLe (maxParticipantDepth role (menu.substitute sigma)) (maxParticipantDepth role menu)
    | _, _, .nil, _ => DepthLe.refl _
    | _, _, .cons _ _ first rest, sigma =>
      DepthLe.max (participantDepth_substitute role first sigma) (maxParticipantDepth_substitute role rest sigma)

  private theorem participantDepthAt_substitute (role : Role) :
      ∀ {source target : Nat} (index : Nat) (menu : Menu source) (sigma : Fin source → Runtime target),
        DepthLe (participantDepthAt role index (menu.substitute sigma)) (participantDepthAt role index menu)
    | _, _, _, .nil, _ => DepthLe.refl _
    | _, _, 0, .cons _ _ first _, sigma => participantDepth_substitute role first sigma
    | _, _, index + 1, .cons _ _ _ rest, sigma => participantDepthAt_substitute role index rest sigma
end

private theorem participantDepth_menu_at (role : Role) {depth index : Nat}
    {label : Label} {sorts : List SortName} {next : Runtime depth} {rest : Menu depth}
    (selected : At label sorts next index rest) :
    DepthLe (participantDepth role next) (maxParticipantDepth role rest) := by
  induction selected with
  | here => exact DepthLe.left _ _
  | there _ ih => exact ih.trans (DepthLe.right _ _)

/-- Exposing the head of a recursive type does not increase the depth of
a participant whose depth was defined. -/
theorem participantDepth_exposes (role : Role) {before head : Runtime 0}
    (exposed : Term.Exposes before head) : DepthLe (participantDepth role head) (participantDepth role before) := by
  induction exposed with
  | «end» | branch => exact DepthLe.refl _
  | @unfold _ body _ ih =>
    refine ih.trans ?_
    by_cases absent : absentAndClosed role (.mu body) = true
    · have unfolded : hasParticipant role body.unfold = false := by
        simpa only [hasParticipant, hasRole_unfold, hasRole] using (absentAndClosed_data absent).1
      rw [participantDepth_of_absent absent, participantDepth_of_absent (absentAndClosed_closed unfolded)]
      exact DepthLe.refl _
    · simpa [participantDepth, absent, Term.unfold] using
        participantDepth_substitute role body (Fin.cases (.mu body) Term.var)

/-- A hidden choice places every branch with an active participant at
strictly smaller depth. -/
theorem participantDepth_ready_child {depth index bound : Nat} {role : Role}
    {channel : Channel Role} {firstLabel label : Label} {firstSorts sorts : List SortName}
    {first next : Runtime depth} {rest : Menu depth}
    (otherSender : role ≠ channel.sender) (otherReceiver : role ≠ channel.receiver)
    (active : hasParticipant role next = true)
    (chosen : At label sorts next index (.cons firstLabel firstSorts first rest))
    (defined : participantDepth role (.branch (.ready channel) firstLabel firstSorts first rest) = some bound) :
    ∃ amount, participantDepth role next = some amount ∧ amount < bound := by
  have present : hasParticipant role (.branch (.ready channel) firstLabel firstSorts first rest) = true := by
    apply Bool.eq_true_of_ne_false
    intro absent
    have absentBranches : hasRoleIn (involves role) (involves role) (.cons firstLabel firstSorts first rest) = false :=
      (Bool.or_eq_false_iff.mp (show
        (involves role channel || hasRoleIn (involves role) (involves role) (.cons firstLabel firstSorts first rest)) = false
        from by simpa only [hasParticipant, hasRole, hasRoleIn, Bool.or_assoc] using absent)).2
    exact Bool.noConfusion ((hasRoleIn_absent_at _ _ chosen absentBranches).symm.trans active)
  have notAbsent : absentAndClosed role (.branch (.ready channel) firstLabel firstSorts first rest) = false := by
    apply Bool.eq_false_iff.mpr
    intro absent
    exact Bool.noConfusion ((absentAndClosed_data absent).1.symm.trans present)
  simp [participantDepth, notAbsent, involves, otherSender, otherReceiver] at defined
  obtain ⟨prior, atDepth, rfl⟩ := defined
  obtain ⟨amount, actual, upper⟩ := participantDepth_menu_at role chosen prior atDepth
  exact ⟨amount, actual, Nat.lt_succ_of_le upper⟩

/-- A pending message adds one level to the depth of an active role whose
next local action is in its continuation. -/
theorem participantDepth_pending_child {depth bound : Nat} {role : Role} {channel : Channel Role}
    {label : Label} {sorts : List SortName} {next : Runtime depth}
    (otherReceiver : role ≠ channel.receiver) (active : hasParticipant role next = true)
    (defined : participantDepth role (.branch (.pending channel 0) label sorts next .nil) = some bound) :
    ∃ amount, participantDepth role next = some amount ∧ amount < bound := by
  have present : hasParticipant role (.branch (.pending channel 0) label sorts next .nil) = true := by
    exact Bool.or_eq_true_iff.mpr (.inr active)
  have notAbsent : absentAndClosed role (.branch (.pending channel 0) label sorts next .nil) = false := by
    apply Bool.eq_false_iff.mpr
    intro absent
    exact Bool.noConfusion ((absentAndClosed_data absent).1.symm.trans present)
  simp [participantDepth, notAbsent, otherReceiver] at defined
  obtain ⟨amount, actual, rfl⟩ := defined
  exact ⟨amount, actual, Nat.lt_succ_self _⟩

private theorem absentAndClosed_step {role : Role} {event : Event Role Label SortName}
    {before after : Runtime 0} (moved : StepWith accepts event before after)
    (absent : absentAndClosed role before = true) : absentAndClosed role after = true :=
  absentAndClosed_closed (moved.preserves_absent role (absentAndClosed_data absent).1)

private theorem participantDepth_step_when_present {role : Role} {event : Event Role Label SortName}
    {before after : Runtime 0} (moved : StepWith accepts event before after)
    (bounded : absentAndClosed role before = false → absentAndClosed role after = false →
      DepthLe (participantDepth role after) (participantDepth role before)) :
    DepthLe (participantDepth role after) (participantDepth role before) := by
  by_cases old : absentAndClosed role before = true
  · rw [participantDepth_of_absent old, participantDepth_of_absent (absentAndClosed_step moved old)]
    exact DepthLe.refl _
  · by_cases new : absentAndClosed role after = true
    · rw [participantDepth_of_absent new]
      exact depth_one_le role before
    · exact bounded (Bool.eq_false_iff.mpr old) (Bool.eq_false_iff.mpr new)

/-- The remaining participant depth cannot grow during a transition by a
different role, as in the participant-depth part of Lemma 4. -/
theorem participantDepth_step {role : Role} {event : Event Role Label SortName}
    {before after : Runtime 0} {bound : Nat} (moved : StepWith accepts event before after)
    (different : role ≠ event.subject) (defined : participantDepth role before = some bound) :
    ∃ next, participantDepth role after = some next ∧ next ≤ bound := by
  suffices monotone : role ≠ event.subject → DepthLe (participantDepth role after) (participantDepth role before) from
    monotone different bound defined
  refine StepWith.rec
    (motive_1 := fun event before after _ => role ≠ event.subject →
      DepthLe (participantDepth role after) (participantDepth role before))
    (motive_2 := fun event _ before after _ => role ≠ event.subject →
      DepthLe (maxParticipantDepth role after) (maxParticipantDepth role before))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved
  · intro _ _ _ _ _ _ _ message chosen payload notSender
    apply participantDepth_step_when_present (StepWith.send (accepts := accepts) chosen payload)
    intro headActive pendingActive
    by_cases receiver : role = message.receiver
    · have visible : involves role (Global.channel message) = true := decide_eq_true (.inr receiver)
      have seesPending : decide (role = (Global.channel message).receiver) = true := decide_eq_true receiver
      simp only [participantDepth, visible, seesPending, Bool.or_true, ite_true]
      exact DepthLe.refl _
    · have visible : involves role (Global.channel message) = false := decide_eq_false (fun
        | .inl sender => notSender sender
        | .inr receiverEq => receiver receiverEq)
      have hidden : decide (role = (Global.channel message).receiver) = false := decide_eq_false receiver
      simp only [participantDepth, headActive, pendingActive, visible, hidden, Bool.or_false, Bool.false_eq_true, ite_false]
      exact (participantDepth_menu_at role chosen).succ
  · intro next message notReceiver
    apply participantDepth_step_when_present (StepWith.receive (accepts := accepts))
    intro headActive _
    have hidden : decide (role = (Global.channel message).receiver) = false := decide_eq_false notReceiver
    simp only [participantDepth, headActive, hidden, Bool.or_false, Bool.false_eq_true, ite_false]
    exact DepthLe.le_succ (participantDepth role next)
  · intro _ _ body rest ih outside
    apply participantDepth_step_when_present (StepWith.unfold rest)
    intro headActive _
    simp only [participantDepth, headActive, Bool.false_eq_true, ite_false]
    exact (ih outside).trans (participantDepth_substitute role body _)
  · intro _ _ _ _ _ _ _ channel away alternatives ih outside
    have kept := StepWith.underReady away alternatives
    exact depthLe_of_stopping role (hit := involves role channel) (absentAndClosed_step kept) rfl rfl (ih outside).succ
  · intro _ _ _ _ _ _ _ _ _ channel sender receiver alternatives ih outside
    have kept := StepWith.anticipateSend sender receiver alternatives
    exact depthLe_of_stopping role (hit := involves role channel) (absentAndClosed_step kept) rfl rfl (ih outside).succ
  · intro _ _ label sorts _ channel permitted advance ih outside
    have kept := StepWith.underPending (label := label) (sorts := sorts) permitted advance
    exact depthLe_of_stopping role (hit := decide (role = channel.receiver)) (absentAndClosed_step kept)
      rfl rfl (ih outside).succ
  · intro _ _ _
    exact DepthLe.refl _
  · intro _ _ _ _ _ _ _ _ _ _ first rest outside
    exact DepthLe.max (first outside) (rest outside)
  · intro _ _ _ _ _ _ _ ih outside
    exact (ih outside).trans (DepthLe.right _ _)

theorem participantDepth_run {role : Role} {trace : List (Event Role Label SortName)}
    {before after : Runtime 0} {bound : Nat} (run : Run (StepWith accepts) trace before after)
    (otherSubjects : ∀ event ∈ trace, role ≠ event.subject) (defined : participantDepth role before = some bound) :
    ∃ next, participantDepth role after = some next ∧ next ≤ bound := by
  induction run generalizing bound with
  | empty => exact ⟨bound, defined, Nat.le_refl _⟩
  | cons step _ ih =>
    obtain ⟨_, middle, upper⟩ := participantDepth_step step (otherSubjects _ List.mem_cons_self) defined
    obtain ⟨next, last, lower⟩ := ih (fun event seen => otherSubjects event (List.mem_cons_of_mem _ seen)) middle
    exact ⟨next, last, Nat.le_trans lower upper⟩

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
