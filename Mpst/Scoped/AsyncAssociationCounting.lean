import Mpst.Scoped.AsyncAssociationQueueProjection

namespace Mpst.Scoped

variable {Guard Role Label SortName : Type}

mutual
  /-- Whether the given free index occurs in the scoped term. -/
  def Term.usesVar : {depth : Nat} → Term Guard Label SortName depth → Fin depth → Bool
    | _, .end, _ => false
    | _, .var used, index => decide (used = index)
    | _, .mu body, index => body.usesVar index.succ
    | _, .branch _ _ _ first rest, index => first.usesVar index || rest.usesVar index

  def Branches.usesVar : {depth : Nat} → Branches Guard Label SortName depth → Fin depth → Bool
    | _, .nil, _ => false
    | _, .cons _ _ first rest, index => first.usesVar index || rest.usesVar index
end

namespace Async.Association

variable [DecidableEq Role]

local notation "Runtime" => State Role Label SortName
local notation "Menu" => Alternatives Role Label SortName

mutual
  /-- The partial en-route message count of Definition 16. A choice shares
  one count across its continuations. Its own channel must have count zero.
  A recursive binder with a back edge can only enclose count zero. -/
  def count (tracked : Channel Role) : {depth : Nat} → Runtime depth → Option Nat
    | _, .end => some 0
    | _, .var _ => some 0
    | _, .mu body => do
      let amount ← count tracked body
      if body.usesVar 0 && amount != 0 then none else some amount
    | _, .branch (.ready channel) _ _ first rest => do
      let amount ← count tracked first
      if (tracked = channel → amount = 0) ∧ countAgrees tracked amount rest then some amount else none
    | _, .branch (.pending channel 0) _ _ first _ =>
      (count tracked first).map (fun amount => amount + if tracked = channel then 1 else 0)
    | _, .branch (.pending channel (index + 1)) _ _ _ rest =>
      (countAt tracked index rest).map (fun amount => amount + if tracked = channel then 1 else 0)

  private def countAgrees (tracked : Channel Role) (amount : Nat) : {depth : Nat} → Menu depth → Bool
    | _, .nil => true
    | _, .cons _ _ next rest => count tracked next == some amount && countAgrees tracked amount rest

  private def countAt (tracked : Channel Role) : {depth : Nat} → Nat → Menu depth → Option Nat
    | _, _, .nil => none
    | _, 0, .cons _ _ first _ => count tracked first
    | _, index + 1, .cons _ _ _ rest => countAt tracked index rest
end

mutual
  theorem count_initial (tracked : Channel Role) :
      ∀ {depth : Nat} (global : Scoped.Global Role Label SortName depth), count tracked (initial global) = some 0
    | _, .end => rfl
    | _, .var _ => rfl
    | _, .mu body => by simp [count, initial, count_initial tracked body]
    | _, .branch _ _ _ first rest => by
      simp [count, initial, count_initial tracked first, initial_countAgrees tracked rest]

  private theorem initial_countAgrees (tracked : Channel Role) : ∀ {depth : Nat}
      (rest : Branches (Channel Role) Label SortName depth),
      countAgrees tracked 0 (initialAlternatives rest) = true
    | _, .nil => rfl
    | _, .cons _ _ next rest => by
      simp [initialAlternatives, countAgrees, count_initial tracked next, initial_countAgrees tracked rest]
end

private theorem countAt_eq {depth : Nat} (tracked : Channel Role)
    {label : Label} {sorts : List SortName} {next : Runtime depth} {index : Nat} {rest : Menu depth}
    (chosen : At label sorts next index rest) : countAt tracked index rest = count tracked next := by
  induction chosen with
  | here => rfl
  | there _ ih => exact ih

private theorem count_pending_eq {depth : Nat} (tracked channel : Channel Role)
    {selectedLabel label : Label} {selectedSorts sorts : List SortName} {next first : Runtime depth}
    {index : Nat} {rest : Menu depth} (chosen : At selectedLabel selectedSorts next index (.cons label sorts first rest)) :
    count tracked (.branch (.pending channel index) label sorts first rest) =
      (count tracked next).map (fun amount => amount + if tracked = channel then 1 else 0) := by
  cases chosen with
  | here => rfl
  | there chosen => simp only [count, countAt_eq tracked chosen]

/-- Queue projection refines the en-route count with the actual label and
payload of each buffered message. -/
theorem count_of_channelProjection {n depth : Nat} {tracked : Channel (Fin n)}
    {state : State (Fin n) Label SortName depth} {messages : List (Label × List SortName)}
    (projected : ChannelProjection (fifoChannel tracked) state messages) :
    count tracked state = some messages.length := by
  refine ChannelProjection.rec
    (motive_1 := fun state messages _ => count tracked state = some messages.length)
    (motive_2 := fun rest messages _ => countAgrees tracked messages.length rest = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ projected
  · rfl
  · intro _
    rfl
  · intro body
    exact count_initial tracked (.mu body)
  · intro channel messages _ _ _ _ empty _ _ first rest
    have ready : tracked = channel → messages = [] := fun same => empty (congrArg fifoChannel same)
    simpa [count, first, rest] using ready
  · intro _ _ _ _ _ _ _ _ _ channel chosen _ next
    rw [count_pending_eq tracked channel chosen, next]
    by_cases same : tracked = channel <;> simp [prependMessage, fifoChannel_eq_iff, same]
  · intro _
    rfl
  · intro _ _ _ _ _ _ _ first rest
    simp [countAgrees, first, rest]

/-- The en-route count exists for every channel of every state reached from
source syntax, the reachability corollary of Theorem 3. The same witness
records the exact FIFO run. -/
theorem initial_run_counts {n : Nat} {global : Scoped.Global (Fin n) Label SortName 0}
    {trace : List (Event (Fin n) Label SortName)} {after : State (Fin n) Label SortName 0}
    (run : Run Step trace (initial global) after) :
    ∃ queues : Cfsm.Queues n (Label × List SortName),
      Run Cfsm.QueueStep (trace.map Event.toCfsm) Cfsm.emptyQueues queues ∧
      ∀ channel, count channel after = some (queues (fifoChannel channel)).length := by
  obtain ⟨queues, walked, projected⟩ := initial_run_projects_queues run
  exact ⟨queues, walked, fun channel => count_of_channelProjection (projected (fifoChannel channel))⟩

end Async.Association

end Mpst.Scoped
