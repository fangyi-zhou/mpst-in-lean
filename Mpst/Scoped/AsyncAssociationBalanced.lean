import Mpst.Scoped.AsyncAssociationCounting

namespace Mpst.Scoped.Async.Association

variable {Role Label SortName : Type}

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

/-- Membership in `aRoles`. At an en-route head only the receiver has an action. -/
def hasActingParticipant {depth : Nat} (role : Role) (state : Runtime depth) : Bool :=
  hasRole (involves role) (fun channel => decide (role = channel.receiver)) state

/-- Membership in `sRoles`, the senders of en-route messages. -/
def hasQueuedSender {depth : Nat} (role : Role) (state : Runtime depth) : Bool :=
  hasRole (fun _ => false) (fun channel => decide (role = channel.sender)) state

theorem hasQueuedSender_initial {depth : Nat} (role : Role) (state : Scoped.Global Role Label SortName depth) :
    hasQueuedSender role (initial state) = false := no_pending_roles_initial _ state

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
      if absentAndClosed role term || involves role channel then some 1 else do
        let head ← participantDepth role first
        let tail ← maxParticipantDepth role rest
        pure (max head tail + 1)
    | _, term@(.branch (.pending channel 0) _ _ first _) =>
      if absentAndClosed role term || decide (role = channel.receiver) then some 1 else
        (participantDepth role first).map (· + 1)
    | _, term@(.branch (.pending channel (index + 1)) _ _ _ rest) =>
      if absentAndClosed role term || decide (role = channel.receiver) then some 1 else
        (participantDepthAt role index rest).map (· + 1)

  private def maxParticipantDepth (role : Role) : {depth : Nat} → Menu depth → Option Nat
    | _, .nil => some 0
    | _, .cons _ _ first rest => do
      let depth ← participantDepth role first
      let tail ← maxParticipantDepth role rest
      pure (max depth tail)

  private def participantDepthAt (role : Role) : {depth : Nat} → Nat → Menu depth → Option Nat
    | _, _, .nil => none
    | _, 0, .cons _ _ first _ => participantDepth role first
    | _, index + 1, .cons _ _ _ rest => participantDepthAt role index rest
end

/-- Balancedness as described in Definition 14 and Example 11. Depth is
checked in each reachable residual, including the source via the empty run.
The displayed condition in Definition 14 writes the source in that position. -/
def Balanced (source : Runtime 0) : Prop :=
  ∀ {trace after}, Run Step trace source after →
    ∀ role, hasParticipant role after = true → ∃ amount, participantDepth role after = some amount

/-- Balancedness with consistently defined en-route counts, as in Definition 17. -/
def BalancedPlus (source : Runtime 0) : Prop :=
  Balanced source ∧ ∀ channel, ∃ amount, count channel source = some amount

theorem Balanced.step {event : Event Role Label SortName} {before after : Runtime 0}
    (balanced : Balanced before) (moved : Step event before after) : Balanced after :=
  fun run role present => balanced (.cons moved run) role present

theorem BalancedPlus.step {event : Event Role Label SortName} {before after : Runtime 0}
    (balanced : BalancedPlus before) (moved : Step event before after) : BalancedPlus after := by
  refine ⟨Balanced.step balanced.1 moved, ?_⟩
  intro channel
  obtain ⟨amount, defined⟩ := balanced.2 channel
  exact ⟨advanceCount channel event amount, (count_step moved defined).1⟩

theorem balancedPlus_initial_iff {global : Scoped.Global Role Label SortName 0} :
    BalancedPlus (initial global) ↔ Balanced (initial global) :=
  ⟨And.left, fun balanced => ⟨balanced, fun channel => ⟨0, count_initial channel global⟩⟩⟩

end Mpst.Scoped.Async.Association
