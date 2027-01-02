import Mpst.Scoped.Async.Association.Step
import Mpst.Scoped.Async.Projection.Queue

namespace Mpst.Scoped.Async.Association

variable {Role Label SortName : Type} {depth target : Nat}

local notation "Runtime" => State Role Label SortName
local notation "Menu" => Alternatives Role Label SortName
local notation "Action" => Event Role Label SortName

private def pendingAt (channel : Channel Role) : Nat → Menu depth → Runtime depth
  | _, .nil => .end
  | 0, .cons label sorts first _ => .branch (.pending channel 0) label sorts first .nil
  | index + 1, .cons _ _ _ rest => pendingAt channel index rest

mutual
  /-- Remove unselected continuations from pending communications in the
  existing runtime representation. An invalid branch index has no pending
  communication to retain. -/
  def erasePending : {depth : Nat} → Runtime depth → Runtime depth
    | _, .end => .end
    | _, .var index => .var index
    | _, .mu body => .mu (erasePending body)
    | _, .branch (.ready channel) label sorts first rest =>
      .branch (.ready channel) label sorts (erasePending first) (erasePendingMenu rest)
    | _, .branch (.pending channel selected) label sorts first rest =>
      pendingAt channel selected (.cons label sorts (erasePending first) (erasePendingMenu rest))

  def erasePendingMenu : {depth : Nat} → Menu depth → Menu depth
    | _, .nil => .nil
    | _, .cons label sorts first rest => .cons label sorts (erasePending first) (erasePendingMenu rest)
end

private theorem pendingAt_rename (channel : Channel Role) (index : Nat) (menu : Menu depth)
    (rho : Fin depth → Fin target) :
    pendingAt channel index (menu.rename rho) = (pendingAt channel index menu).rename rho := by
  induction index generalizing menu with
  | zero => cases menu <;> rfl
  | succ index ih =>
    cases menu with
    | nil => rfl
    | cons _ _ _ rest => exact ih rest

mutual
  private theorem erasePending_rename : ∀ {depth target : Nat} (term : Runtime depth)
      (rho : Fin depth → Fin target), erasePending (term.rename rho) = (erasePending term).rename rho
    | _, _, .end, _ => rfl
    | _, _, .var _, _ => rfl
    | _, _, .mu body, rho => by simp only [Term.rename, erasePending, erasePending_rename body]
    | _, _, .branch (.ready _) _ _ first rest, rho => by
      simp only [Term.rename, erasePending, erasePending_rename first, erasePendingMenu_rename rest]
    | _, _, .branch (.pending channel selected) label sorts first rest, rho => by
      simp only [Term.rename, erasePending, erasePending_rename first, erasePendingMenu_rename rest]
      simpa only [Branches.rename] using
        pendingAt_rename channel selected (.cons label sorts (erasePending first) (erasePendingMenu rest)) rho

  private theorem erasePendingMenu_rename : ∀ {depth target : Nat} (menu : Menu depth)
      (rho : Fin depth → Fin target), erasePendingMenu (menu.rename rho) = (erasePendingMenu menu).rename rho
    | _, _, .nil, _ => rfl
    | _, _, .cons _ _ first rest, rho => by
      simp only [Branches.rename, erasePendingMenu, erasePending_rename first, erasePendingMenu_rename rest]
end

private theorem pendingAt_substitute (channel : Channel Role) (index : Nat) (menu : Menu depth)
    (sigma : Fin depth → Runtime target) :
    pendingAt channel index (menu.substitute sigma) = (pendingAt channel index menu).substitute sigma := by
  induction index generalizing menu with
  | zero => cases menu <;> rfl
  | succ index ih =>
    cases menu with
    | nil => rfl
    | cons _ _ _ rest => exact ih rest

private theorem erasePending_liftSubstitution (sigma : Fin depth → Runtime target) :
    (fun index => erasePending (liftSubstitution sigma index)) =
      liftSubstitution (fun index => erasePending (sigma index)) := by
  funext index
  refine Fin.cases rfl (fun i => ?_) index
  simpa only [liftSubstitution, Fin.cases_succ] using erasePending_rename (sigma i) Fin.succ

mutual
  private theorem erasePending_substitute : ∀ {depth target : Nat} (term : Runtime depth)
      (sigma : Fin depth → Runtime target),
      erasePending (term.substitute sigma) = (erasePending term).substitute (fun i => erasePending (sigma i))
    | _, _, .end, _ => rfl
    | _, _, .var _, _ => rfl
    | _, _, .mu body, sigma => by
      simp only [Term.substitute, erasePending, erasePending_substitute body, erasePending_liftSubstitution]
    | _, _, .branch (.ready _) _ _ first rest, sigma => by
      simp only [Term.substitute, erasePending, erasePending_substitute first, erasePendingMenu_substitute rest]
    | _, _, .branch (.pending channel selected) label sorts first rest, sigma => by
      simp only [Term.substitute, erasePending, erasePending_substitute first, erasePendingMenu_substitute rest]
      simpa only [Branches.substitute] using
        pendingAt_substitute channel selected (.cons label sorts (erasePending first) (erasePendingMenu rest))
          (fun i => erasePending (sigma i))

  private theorem erasePendingMenu_substitute : ∀ {depth target : Nat} (menu : Menu depth)
      (sigma : Fin depth → Runtime target),
      erasePendingMenu (menu.substitute sigma) = (erasePendingMenu menu).substitute (fun i => erasePending (sigma i))
    | _, _, .nil, _ => rfl
    | _, _, .cons _ _ first rest, sigma => by
      simp only [Branches.substitute, erasePendingMenu, erasePending_substitute first, erasePendingMenu_substitute rest]
end

private theorem erasePending_unfold (body : Runtime (depth + 1)) :
    erasePending body.unfold = (erasePending body).unfold := by
  unfold Term.unfold
  rw [erasePending_substitute]
  congr 1
  funext index
  refine Fin.cases rfl (fun _ => rfl) index

private theorem pendingAt_erasePendingMenu {label : Label} {sorts : List SortName} {next : Runtime depth}
    {index : Nat} {menu : Menu depth} (entry : At label sorts next index menu) (channel : Channel Role) :
    pendingAt channel index (erasePendingMenu menu) =
      .branch (.pending channel 0) label sorts (erasePending next) .nil := by
  induction entry with
  | here => rfl
  | there _ ih => exact ih

private theorem at_erasePendingMenu {label : Label} {sorts : List SortName} {next : Runtime depth}
    {index : Nat} {menu : Menu depth} (entry : At label sorts next index menu) :
    At label sorts (erasePending next) index (erasePendingMenu menu) := by
  induction entry with
  | here => exact .here
  | there _ ih => exact .there ih

mutual
  @[simp] theorem erasePending_initial : ∀ {depth : Nat} (term : Scoped.Global Role Label SortName depth),
      erasePending (initial term) = initial term
    | _, .end => rfl
    | _, .var _ => rfl
    | _, .mu body => by simp only [initial, erasePending, erasePending_initial body]
    | _, .branch _ _ _ first rest => by
      simp only [initial, erasePending, erasePending_initial first, erasePendingMenu_initialAlternatives rest]

  @[simp] theorem erasePendingMenu_initialAlternatives : ∀ {depth : Nat}
      (menu : Branches (Channel Role) Label SortName depth),
      erasePendingMenu (initialAlternatives menu) = initialAlternatives menu
    | _, .nil => rfl
    | _, .cons _ _ first rest => by
      simp only [initialAlternatives, erasePendingMenu, erasePending_initial first, erasePendingMenu_initialAlternatives rest]
end

private theorem permitted_of_other_receiver {event : Action} {channel : Channel Role}
    (different : event.subject ≠ channel.receiver) : PermitsUnderPending event channel := by
  unfold PermitsUnderPending
  cases direction : event.direction with
  | send => exact .inl rfl
  | receive =>
    right
    intro same
    apply different
    simpa [Event.subject, direction, Global.channel] using congrArg Channel.receiver same

/-- The journal LTS simulates an existing asynchronous step after removing
the unselected pending continuations. -/
theorem step_of_existing {event : Action} {before after : Runtime depth}
    (moved : Async.Step event before after) : Step event (erasePending before) (erasePending after) := by
  refine Async.Step.rec
    (motive_1 := fun event first last _ => Step event (erasePending first) (erasePending last))
    (motive_2 := fun event first last _ => StepMenu event false (erasePendingMenu first) (erasePendingMenu last))
    (motive_3 := fun event index first last _ => ∀ channel, PermitsUnderPending event channel →
      Step event (pendingAt channel index (erasePendingMenu first)) (pendingAt channel index (erasePendingMenu last)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved
  · intro _ _ _
    exact .send .here rfl
  · intro _ _ _ _ _ _ _ chosen
    simp only [erasePending, pendingAt, pendingAt_erasePendingMenu chosen]
    exact .send (.there (at_erasePendingMenu chosen)) rfl
  · intro _ _ _
    exact .receive
  · intro _ _ _ _ _ _ _ chosen
    simp only [erasePending, pendingAt, pendingAt_erasePendingMenu chosen]
    exact .receive
  · intro event body _ _ step
    exact .unfold (erasePending_unfold body ▸ step)
  · intro _ _ _ _ _ _ _ _ outside _ _ _ first rest
    exact .underReady outside (.keep first rest)
  · intro _ _ _ _ _ _ _ different _ step
    exact .underPending (permitted_of_other_receiver different) step
  · intro _ _ _ _ _ _ _ channel different _ step
    exact step channel (permitted_of_other_receiver different)
  · intro _
    exact .nil
  · intro _ _ _ _ _ _ _ _ _ first rest
    exact .keep first rest
  · intro _ _ _ _ _ _ _ step channel permitted
    exact .underPending permitted step
  · intro _ _ _ _ _ _ _ _ step channel permitted
    exact step channel permitted

/-- Existing asynchronous runs embed into the journal global semantics. -/
theorem run_of_existing {trace : List Action} {before after : Runtime depth}
    (walk : Run Async.Step trace before after) : Run Step trace (erasePending before) (erasePending after) := by
  induction walk with
  | empty => exact .empty
  | cons first _ ih => exact .cons (step_of_existing first) ih

theorem traces_of_existing {global : Scoped.Global Role Label SortName 0} {trace : List Action}
    (walk : Async.Traces global trace) : Traces global trace := by
  obtain ⟨after, steps⟩ := walk
  exact ⟨erasePending after, by simpa only [erasePending_initial] using run_of_existing steps⟩

private theorem channelProjection_erasePending {n : Nat} {channel : Cfsm.Channel n}
    {before : State (Fin n) Label SortName depth} {messages : List (Label × List SortName)}
    (projected : ChannelProjection channel before messages) :
    ChannelProjection channel (erasePending before) messages := by
  refine ChannelProjection.rec
    (motive_1 := fun term messages _ => ChannelProjection channel (erasePending term) messages)
    (motive_2 := fun menu messages _ => AlternativesProjection channel (erasePendingMenu menu) messages)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ projected
  · exact .end
  · intro index
    exact .var
  · intro body
    simpa only [erasePending, erasePending_initial] using ChannelProjection.mu (tracked := channel) body
  · intro _ _ _ _ _ _ empty _ _ first rest
    exact .ready empty first rest
  · intro _ _ _ _ _ _ _ _ _ pendingChannel chosen _ projectedNext
    rw [erasePending]
    have selected := pendingAt_erasePendingMenu chosen pendingChannel
    simp only [erasePendingMenu] at selected
    rw [selected]
    exact .pending .here projectedNext
  · intro _
    exact .nil
  · intro _ _ _ _ _ _ _ first rest
    exact .cons first rest

/-- Removing dormant branches preserves the projected FIFO contents
of every channel. -/
theorem queues_of_existing {n : Nat} {before : State (Fin n) Label SortName depth}
    {queues : Cfsm.Queues n (Label × List SortName)}
    (projected : QueueProjection before queues) : QueueProjection (erasePending before) queues :=
  fun channel => channelProjection_erasePending (projected channel)

end Mpst.Scoped.Async.Association
