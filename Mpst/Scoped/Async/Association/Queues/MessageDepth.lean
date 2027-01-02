import Mpst.Scoped.Async.Association.Step
import Mpst.Scoped.Syntax.OptionalDepth

namespace Mpst.Scoped.Async.Association

open OptionalDepth

variable {Role Label SortName : Type} [DecidableEq Role]
variable {accepts : List SortName → List SortName → Prop}

local notation "Runtime" => State Role Label SortName
local notation "Menu" => Alternatives Role Label SortName

mutual
  /-- Definition 18. The depth of the first pending message on this
  channel is defined when every path reaches such a message. -/
  def messageDepth (tracked : Channel Role) : {depth : Nat} → Runtime depth → Option Nat
    | _, .end | _, .var _ => none
    | _, .mu body => messageDepth tracked body
    | _, .branch (.ready _) _ _ first rest =>
      (maxDepth (messageDepth tracked first) (maxMessageDepth tracked rest)).map (· + 1)
    | _, .branch (.pending channel 0) _ _ first _ =>
      if tracked = channel then some 1 else (messageDepth tracked first).map (· + 1)
    | _, .branch (.pending channel (index + 1)) _ _ _ rest =>
      if tracked = channel then some 1 else (messageDepthAt tracked index rest).map (· + 1)

  def maxMessageDepth (tracked : Channel Role) : {depth : Nat} → Menu depth → Option Nat
    | _, .nil => some 0
    | _, .cons _ _ first rest =>
      maxDepth (messageDepth tracked first) (maxMessageDepth tracked rest)

  def messageDepthAt (tracked : Channel Role) : {depth : Nat} → Nat → Menu depth → Option Nat
    | _, _, .nil => none
    | _, 0, .cons _ _ first _ => messageDepth tracked first
    | _, index + 1, .cons _ _ _ rest => messageDepthAt tracked index rest
end

mutual
  private theorem messageDepth_substitute (tracked : Channel Role) :
      ∀ {source target : Nat} (term : Runtime source) (sigma : Fin source → Runtime target),
        DepthLe (messageDepth tracked (term.substitute sigma)) (messageDepth tracked term)
    | _, _, .end, _ => DepthLe.refl _
    | _, _, .var _, _ => by intro bound impossible; cases impossible
    | _, _, .mu body, sigma => messageDepth_substitute tracked body (liftSubstitution sigma)
    | _, _, .branch (.ready _) _ _ first rest, sigma =>
      DepthLe.succ (DepthLe.max (messageDepth_substitute tracked first sigma)
        (maxMessageDepth_substitute tracked rest sigma))
    | _, _, .branch (.pending channel 0) _ _ first _, sigma => by
      by_cases same : tracked = channel
      · simpa only [messageDepth, Term.substitute, ite_eq_left same] using DepthLe.refl (some 1)
      · simpa only [messageDepth, Term.substitute, ite_eq_right same] using
          (messageDepth_substitute tracked first sigma).succ
    | _, _, .branch (.pending channel (index + 1)) _ _ _ rest, sigma => by
      by_cases same : tracked = channel
      · simpa only [messageDepth, Term.substitute, ite_eq_left same] using DepthLe.refl (some 1)
      · simpa only [messageDepth, Term.substitute, ite_eq_right same] using
          (messageDepthAt_substitute tracked index rest sigma).succ

  private theorem maxMessageDepth_substitute (tracked : Channel Role) :
      ∀ {source target : Nat} (rest : Menu source) (sigma : Fin source → Runtime target),
        DepthLe (maxMessageDepth tracked (rest.substitute sigma)) (maxMessageDepth tracked rest)
    | _, _, .nil, _ => DepthLe.refl _
    | _, _, .cons _ _ first rest, sigma =>
      DepthLe.max (messageDepth_substitute tracked first sigma) (maxMessageDepth_substitute tracked rest sigma)

  private theorem messageDepthAt_substitute (tracked : Channel Role) :
      ∀ {source target : Nat} (index : Nat) (rest : Menu source) (sigma : Fin source → Runtime target),
        DepthLe (messageDepthAt tracked index (rest.substitute sigma)) (messageDepthAt tracked index rest)
    | _, _, _, .nil, _ => DepthLe.refl _
    | _, _, 0, .cons _ _ first _, sigma => messageDepth_substitute tracked first sigma
    | _, _, index + 1, .cons _ _ _ rest, sigma => messageDepthAt_substitute tracked index rest sigma
end

/-- Unfolding leading recursion does not increase a defined message depth. -/
theorem messageDepth_exposes (tracked : Channel Role) {before head : Runtime 0}
    (exposed : Term.Exposes before head) : DepthLe (messageDepth tracked head) (messageDepth tracked before) := by
  induction exposed with
  | «end» | branch => exact DepthLe.refl _
  | @unfold _ body _ ih =>
    refine ih.trans ?_
    simpa only [messageDepth, Term.unfold] using
      messageDepth_substitute tracked body (Fin.cases (.mu body) Term.var)

/-- Consuming the head on another channel strictly reduces a defined
message depth. -/
theorem messageDepth_pending_child {depth bound : Nat} {tracked channel : Channel Role}
    {label : Label} {sorts : List SortName} {next : Runtime depth}
    (other : tracked ≠ channel)
    (defined : messageDepth tracked (.branch (.pending channel 0) label sorts next .nil) = some bound) :
    ∃ amount, messageDepth tracked next = some amount ∧ amount < bound := by
  simp only [messageDepth, ite_eq_right other, Option.map_eq_some_iff] at defined
  obtain ⟨depth, found, rfl⟩ := defined
  exact ⟨depth, found, Nat.lt_succ_self _⟩

private theorem messageDepth_menu_at {depth index : Nat} (tracked : Channel Role)
    {label : Label} {sorts : List SortName} {next : Runtime depth} {rest : Menu depth}
    (selected : At label sorts next index rest) : DepthLe (messageDepth tracked next) (maxMessageDepth tracked rest) := by
  induction selected with
  | here => exact DepthLe.left _ _
  | there _ ih => exact ih.trans (DepthLe.right _ _)

private def LeavesMessagePending (tracked : Channel Role) (event : Event Role Label SortName) : Prop :=
  event.direction = .send ∨ Global.channel event.communication ≠ tracked

/-- The first pending message on a channel is no deeper after a step
that does not receive on that channel, as in the message-depth part of
Lemma 4. The result also holds for variance-aware global steps. -/
theorem messageDepth_step {depth bound : Nat} {tracked : Channel Role} {event : Event Role Label SortName}
    {before after : Runtime depth} (moved : StepWith accepts event before after)
    (permitted : event.direction = .send ∨ Global.channel event.communication ≠ tracked)
    (defined : messageDepth tracked before = some bound) :
    ∃ next, messageDepth tracked after = some next ∧ next ≤ bound := by
  suffices monotone : LeavesMessagePending tracked event → DepthLe (messageDepth tracked after) (messageDepth tracked before) from
    monotone permitted bound defined
  refine StepWith.rec
    (motive_1 := fun event before after _ => LeavesMessagePending tracked event →
      DepthLe (messageDepth tracked after) (messageDepth tracked before))
    (motive_2 := fun event _ before after _ => LeavesMessagePending tracked event →
      DepthLe (maxMessageDepth tracked after) (maxMessageDepth tracked before))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved
  · intro _ _ _ _ _ _ _ message selected _ _
    by_cases same : tracked = Global.channel message
    · simpa only [messageDepth, ite_eq_left same, Option.map_some, Nat.zero_add] using (DepthLe.zero _).succ
    · simpa only [messageDepth, maxMessageDepth, ite_eq_right same] using (messageDepth_menu_at tracked selected).succ
  · intro next message permitted
    have different : tracked ≠ Global.channel message := by
      rcases permitted with impossible | other
      · cases impossible
      · exact Ne.symm other
    simpa only [messageDepth, ite_eq_right different] using DepthLe.le_succ (messageDepth tracked next)
  · intro _ _ body _ ih keeps
    exact (ih keeps).trans (messageDepth_substitute tracked body _)
  · intro _ _ _ _ _ _ _ _ _ _ ih keeps
    exact (ih keeps).succ
  · intro _ _ _ _ _ _ _ _ _ _ _ _ _ ih keeps
    exact (ih keeps).succ
  · intro _ _ _ _ _ channel _ _ ih keeps
    by_cases same : tracked = channel
    · simpa only [messageDepth, ite_eq_left same] using DepthLe.refl (some 1)
    · simpa only [messageDepth, ite_eq_right same] using (ih keeps).succ
  · intro _ _ _
    exact DepthLe.refl _
  · intro _ _ _ _ _ _ _ _ _ _ first rest keeps
    exact DepthLe.max (first keeps) (rest keeps)
  · intro _ _ _ _ _ _ _ rest keeps
    exact (rest keeps).trans (DepthLe.right _ _)

end Mpst.Scoped.Async.Association
