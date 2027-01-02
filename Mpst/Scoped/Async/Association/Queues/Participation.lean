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
  def hasRole (ready pending : Channel Role → Bool) : {depth : Nat} → Runtime depth → Bool
    | _, .end | _, .var _ => false
    | _, .mu body => hasRole ready pending body
    | _, .branch (.ready channel) _ _ first rest =>
      ready channel || hasRole ready pending first || hasRoleIn ready pending rest
    | _, .branch (.pending channel 0) _ _ first _ =>
      pending channel || hasRole ready pending first
    | _, .branch (.pending channel (index + 1)) _ _ _ rest =>
      pending channel || hasRoleAt ready pending index rest

  def hasRoleIn (ready pending : Channel Role → Bool) : {depth : Nat} → Menu depth → Bool
    | _, .nil => false
    | _, .cons _ _ first rest => hasRole ready pending first || hasRoleIn ready pending rest

  def hasRoleAt (ready pending : Channel Role → Bool) : {depth : Nat} → Nat → Menu depth → Bool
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
  theorem hasRole_substitute (ready pending : Channel Role → Bool) :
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

theorem hasRole_unfold (ready pending : Channel Role → Bool) {depth : Nat} (body : Runtime (depth + 1)) :
    hasRole ready pending body.unfold = hasRole ready pending body := by
  by_cases absent : hasRole ready pending body = false
  · exact (hasRole_unfold_absent ready pending absent).trans absent.symm
  · have after : hasRole ready pending body.unfold ≠ false :=
      fun impossible => absent (hasRole_before_substitute ready pending body _ impossible)
    exact (Bool.eq_true_of_ne_false after).trans (Bool.eq_true_of_ne_false absent).symm

theorem hasRoleIn_absent_at (ready pending : Channel Role → Bool)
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

def involves (role : Role) (channel : Channel Role) : Bool :=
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

end Mpst.Scoped.Async.Association
