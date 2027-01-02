import Mpst.Scoped.Async.Association.Queues.Projection
import Mpst.Scoped.Async.Association.Queues.MessageDepth
import Mpst.Scoped.Syntax.Variables

namespace Mpst.Scoped.Async.Association

open OptionalDepth (maxDepth)

variable {Role Label SortName : Type}
variable {accepts : List SortName → List SortName → Prop}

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
  private theorem count_rename (tracked : Channel Role) :
      ∀ {source target : Nat} (term : Runtime source) (rho : Fin source → Fin target),
        count tracked (term.rename rho) = count tracked term
    | _, _, .end, _ => rfl
    | _, _, .var _, _ => rfl
    | _, _, .mu body, rho => by
      simp only [Term.rename, count, count_rename tracked body, body.usesVar_under_rename rho]
    | _, _, .branch (.ready _) _ _ first rest, rho => by
      simp only [Term.rename, count, count_rename tracked first, countAgrees_rename tracked rest]
    | _, _, .branch (.pending _ 0) _ _ first _, rho => by
      simp only [Term.rename, count, count_rename tracked first]
    | _, _, .branch (.pending _ (index + 1)) _ _ _ rest, rho => by
      simp only [Term.rename, count, countAt_rename tracked index rest]

  private theorem countAgrees_rename (tracked : Channel Role) :
      ∀ {source target : Nat} (rest : Menu source) (rho : Fin source → Fin target) (amount : Nat),
        countAgrees tracked amount (rest.rename rho) = countAgrees tracked amount rest
    | _, _, .nil, _, _ => rfl
    | _, _, .cons _ _ first rest, rho, _ => by
      simp only [Branches.rename, countAgrees, count_rename tracked first, countAgrees_rename tracked rest]

  private theorem countAt_rename (tracked : Channel Role) :
      ∀ {source target : Nat} (index : Nat) (rest : Menu source) (rho : Fin source → Fin target),
        countAt tracked index (rest.rename rho) = countAt tracked index rest
    | _, _, _, .nil, _ => rfl
    | _, _, 0, .cons _ _ first _, rho => by
      simp only [Branches.rename, countAt, count_rename tracked first]
    | _, _, index + 1, .cons _ _ _ rest, rho => by
      simp only [Branches.rename, countAt, countAt_rename tracked index rest]
end

private abbrev ZeroOn {source target : Nat} (tracked : Channel Role) (uses : Fin source → Bool)
    (sigma : Fin source → Runtime target) : Prop :=
  ∀ index, uses index = true → count tracked (sigma index) = some 0

mutual
  private theorem count_substitute (tracked : Channel Role) :
      ∀ {source target : Nat} (term : Runtime source) (sigma : Fin source → Runtime target),
        ZeroOn tracked term.usesVar sigma → count tracked (term.substitute sigma) = count tracked term
    | _, _, .end, _, _ => rfl
    | _, _, .var index, _, safe => safe index (by simp [Term.usesVar])
    | _, _, .mu body, sigma, safe => by
      have lifted : ZeroOn tracked body.usesVar (liftSubstitution sigma) := by
        intro index used
        cases index using Fin.cases with
        | zero => rfl
        | succ index =>
          simpa only [liftSubstitution, Fin.cases_succ, count_rename] using safe index used
      simp only [Term.substitute, count, count_substitute tracked body _ lifted, Term.usesVar_under_substitute]
    | _, _, .branch (.ready _) _ _ first rest, sigma, safe => by
      have onFirst := count_substitute tracked first sigma
        (fun index used => safe index (by simp [Term.usesVar, used]))
      have onRest := countAgrees_substitute tracked rest sigma
        (fun index used => safe index (by simp [Term.usesVar, used]))
      simp only [Term.substitute, count, onFirst, onRest]
    | _, _, .branch (.pending _ 0) _ _ first _, sigma, safe => by
      have onFirst := count_substitute tracked first sigma
        (fun index used => safe index (by simp [Term.usesVar, used]))
      simp only [Term.substitute, count, onFirst]
    | _, _, .branch (.pending _ (index + 1)) _ _ _ rest, sigma, safe => by
      have onRest := countAt_substitute tracked index rest sigma
        (fun i used => safe i (by simp [Term.usesVar, used]))
      simp only [Term.substitute, count, onRest]

  private theorem countAgrees_substitute (tracked : Channel Role) :
      ∀ {source target : Nat} (rest : Menu source) (sigma : Fin source → Runtime target),
        ZeroOn tracked rest.usesVar sigma →
        ∀ amount, countAgrees tracked amount (rest.substitute sigma) = countAgrees tracked amount rest
    | _, _, .nil, _, _, _ => rfl
    | _, _, .cons _ _ first rest, sigma, safe, _ => by
      have onFirst := count_substitute tracked first sigma
        (fun index used => safe index (by simp [Branches.usesVar, used]))
      have onRest := countAgrees_substitute tracked rest sigma
        (fun index used => safe index (by simp [Branches.usesVar, used]))
      simp only [Branches.substitute, countAgrees, onFirst, onRest]

  private theorem countAt_substitute (tracked : Channel Role) :
      ∀ {source target : Nat} (index : Nat) (rest : Menu source) (sigma : Fin source → Runtime target),
        ZeroOn tracked rest.usesVar sigma →
        countAt tracked index (rest.substitute sigma) = countAt tracked index rest
    | _, _, _, .nil, _, _ => rfl
    | _, _, 0, .cons _ _ first _, sigma, safe => by
      have onFirst := count_substitute tracked first sigma
        (fun index used => safe index (by simp [Branches.usesVar, used]))
      simp only [Branches.substitute, countAt, onFirst]
    | _, _, index + 1, .cons _ _ _ rest, sigma, safe => by
      have onRest := countAt_substitute tracked index rest sigma
        (fun i used => safe i (by simp [Branches.usesVar, used]))
      simp only [Branches.substitute, countAt, onRest]
end

private theorem count_mu_body {depth : Nat} {tracked : Channel Role} {body : Runtime (depth + 1)}
    {amount : Nat} (defined : count tracked (.mu body) = some amount) :
    count tracked body = some amount := by
  cases counted : count tracked body with
  | none => simp [count, counted] at defined
  | some inside =>
    simp only [count, counted] at defined
    change (if body.usesVar 0 && inside != 0 then none else some inside) = _ at defined
    split at defined <;> simp_all

private theorem count_unfold {depth : Nat} {tracked : Channel Role} {body : Runtime (depth + 1)} {amount : Nat}
    (defined : count tracked (.mu body) = some amount) :
    count tracked body.unfold = some amount := by
  have countedBody := count_mu_body defined
  unfold Term.unfold
  rw [count_substitute tracked, countedBody]
  intro index used
  cases index using Fin.cases with
  | zero =>
    have empty : amount = 0 := by simpa [count, countedBody, used] using defined
    exact defined.trans (congrArg some empty)
  | succ index => rfl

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

private theorem countAgrees_cons {depth amount : Nat} {tracked : Channel Role}
    {label : Label} {sorts : List SortName} {first : Runtime depth} {rest : Menu depth} :
    countAgrees tracked amount (.cons label sorts first rest) = true ↔
      count tracked first = some amount ∧ countAgrees tracked amount rest = true := by
  simp [countAgrees, Bool.and_eq_true]

private theorem countAgrees_at {depth amount : Nat} {tracked : Channel Role}
    {label : Label} {sorts : List SortName} {next : Runtime depth} {index : Nat} {rest : Menu depth}
    (chosen : At label sorts next index rest) (agrees : countAgrees tracked amount rest = true) :
    count tracked next = some amount := by
  induction chosen with
  | here => exact (countAgrees_cons.mp agrees).1
  | there _ ih => exact ih (countAgrees_cons.mp agrees).2

private theorem count_ready_iff {depth amount : Nat} {tracked channel : Channel Role}
    {label : Label} {sorts : List SortName} {first : Runtime depth} {rest : Menu depth} :
    count tracked (.branch (.ready channel) label sorts first rest) = some amount ↔
      (tracked = channel → amount = 0) ∧ countAgrees tracked amount (.cons label sorts first rest) = true := by
  rw [countAgrees_cons]
  cases found : count tracked first with
  | none => simp [count, found]
  | some actual =>
    simp only [count, found, Option.some.injEq]
    change ((if (tracked = channel → actual = 0) ∧ countAgrees tracked actual rest
      then some actual else none) = some amount) ↔ _
    split
    · rename_i agrees
      constructor
      · rintro ⟨⟩
        exact ⟨agrees.1, rfl, agrees.2⟩
      · exact fun proofs => congrArg some proofs.2.1
    · rename_i mismatch
      constructor
      · intro impossible
        cases impossible
      · rintro ⟨empty, rfl, agrees⟩
        exact (mismatch ⟨empty, agrees⟩).elim

private theorem count_map_add_zero {amount : Nat} {value : Option Nat} :
    value.map (fun n => n + 0) = some amount → value = some amount := by
  simp

mutual
  /-- A positive, defined en-route count guarantees a finite bound to the
  first pending message on every branch. -/
  theorem messageDepth_of_positive_count (tracked : Channel Role) :
      ∀ {depth : Nat} (term : Runtime depth) {amount : Nat},
        0 < amount → count tracked term = some amount → ∃ bound, messageDepth tracked term = some bound
    | _, .end, _, positive, counted => by
      have empty : 0 = _ := Option.some.inj counted
      omega
    | _, .var _, _, positive, counted => by
      have empty : 0 = _ := Option.some.inj counted
      omega
    | _, .mu body, _, positive, counted =>
      messageDepth_of_positive_count tracked body positive (count_mu_body counted)
    | _, .branch (.ready _) _ _ first rest, _, positive, counted => by
      obtain ⟨_, agrees⟩ := count_ready_iff.mp counted
      obtain ⟨head, tail⟩ := countAgrees_cons.mp agrees
      obtain ⟨firstDepth, firstBound⟩ := messageDepth_of_positive_count tracked first positive head
      obtain ⟨restDepth, restBound⟩ := maxMessageDepth_of_positive_count tracked rest positive tail
      exact ⟨max firstDepth restDepth + 1, by simp [messageDepth, maxDepth, firstBound, restBound]⟩
    | _, .branch (.pending channel 0) _ _ first _, _, positive, counted => by
      by_cases same : tracked = channel
      · exact ⟨1, by simp [messageDepth, same]⟩
      · have deeper : count tracked first = some _ := count_map_add_zero (by simpa only [count, ite_eq_right same] using counted)
        obtain ⟨bound, defined⟩ := messageDepth_of_positive_count tracked first positive deeper
        exact ⟨bound + 1, by simp [messageDepth, same, defined]⟩
    | _, .branch (.pending channel (index + 1)) _ _ _ rest, _, positive, counted => by
      by_cases same : tracked = channel
      · exact ⟨1, by simp [messageDepth, same]⟩
      · have deeper : countAt tracked index rest = some _ := count_map_add_zero (by
          simpa only [count, ite_eq_right same] using counted)
        obtain ⟨bound, defined⟩ := messageDepthAt_of_positive_count tracked index rest positive deeper
        exact ⟨bound + 1, by simp [messageDepth, same, defined]⟩

  private theorem maxMessageDepth_of_positive_count (tracked : Channel Role) :
      ∀ {depth : Nat} (rest : Menu depth) {amount : Nat},
        0 < amount → countAgrees tracked amount rest = true →
        ∃ bound, maxMessageDepth tracked rest = some bound
    | _, .nil, _, _, _ => ⟨0, rfl⟩
    | _, .cons _ _ first rest, _, positive, agrees => by
      obtain ⟨firstCount, restCount⟩ := countAgrees_cons.mp agrees
      obtain ⟨firstDepth, firstBound⟩ := messageDepth_of_positive_count tracked first positive firstCount
      obtain ⟨restDepth, restBound⟩ := maxMessageDepth_of_positive_count tracked rest positive restCount
      exact ⟨max firstDepth restDepth, by simp [maxMessageDepth, maxDepth, firstBound, restBound]⟩

  private theorem messageDepthAt_of_positive_count (tracked : Channel Role) :
      ∀ {depth : Nat} (index : Nat) (rest : Menu depth) {amount : Nat},
        0 < amount → countAt tracked index rest = some amount → ∃ bound, messageDepthAt tracked index rest = some bound
    | _, _, .nil, _, _, counted => by cases counted
    | _, 0, .cons _ _ first _, _, positive, counted =>
      messageDepth_of_positive_count tracked first positive counted
    | _, index + 1, .cons _ _ _ rest, _, positive, counted =>
      messageDepthAt_of_positive_count tracked index rest positive counted
end

/-- Update the count on the channel named by an event. A receive requires
a positive source count, which is proved by `count_step`. -/
def advanceCount (tracked : Channel Role) (event : Event Role Label SortName) (amount : Nat) : Nat :=
  if tracked = Global.channel event.communication then
    match event.direction with
    | .send => amount + 1
    | .receive => amount - 1
  else amount

private def ReceivePositive (tracked : Channel Role) (event : Event Role Label SortName) (amount : Nat) : Prop :=
  tracked = Global.channel event.communication → event.direction = .receive → 0 < amount

private theorem advanceCount_ready {tracked channel : Channel Role} {event : Event Role Label SortName}
    {amount : Nat} (empty : tracked = channel → amount = 0)
    (sendsAway : event.direction = .send → Global.channel event.communication ≠ channel) :
    tracked = channel → advanceCount tracked event amount = 0 := by
  intro onReady
  rw [empty onReady]
  by_cases active : tracked = Global.channel event.communication
  · cases direction : event.direction with
    | receive => simp [advanceCount, active, direction]
    | send => exact (sendsAway direction (active.symm.trans onReady)).elim
  · simp [advanceCount, active]

private theorem advanceCount_pending {tracked channel : Channel Role} {event : Event Role Label SortName}
    (amount : Nat) (permitted : PermitsUnderPending event channel) :
    let increment := if tracked = channel then 1 else 0
    advanceCount tracked event (amount + increment) = advanceCount tracked event amount + increment := by
  by_cases onPending : tracked = channel
  · by_cases active : tracked = Global.channel event.communication
    · rcases permitted with sending | different
      · simp only [advanceCount, ite_eq_left active, ite_eq_left onPending, sending]
      · exact (different (active.symm.trans onPending)).elim
    · simp [advanceCount, active]
  · simp [onPending]

/-- Definition 16 counts are preserved by each journal transition, with the
exact change specified in Theorem 3. This includes runtime terms containing
en-route messages under a vacuous recursion binder. -/
theorem count_step {depth amount : Nat} {tracked : Channel Role} {event : Event Role Label SortName}
    {before after : Runtime depth} (moved : StepWith accepts event before after)
    (defined : count tracked before = some amount) :
    count tracked after = some (advanceCount tracked event amount) ∧
    (tracked = Global.channel event.communication → event.direction = .receive → 0 < amount) := by
  revert amount
  refine StepWith.rec
    (motive_1 := fun event before after _ => ∀ {amount}, count tracked before = some amount →
      count tracked after = some (advanceCount tracked event amount) ∧ ReceivePositive tracked event amount)
    (motive_2 := fun event _ before after _ => ∀ {amount}, countAgrees tracked amount before = true →
      countAgrees tracked (advanceCount tracked event amount) after = true ∧
      (∀ {label sorts first rest}, after = .cons label sorts first rest → ReceivePositive tracked event amount))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ moved
  · intro _ _ _ _ _ _ _ message selected _ amount counted
    obtain ⟨_, agrees⟩ := count_ready_iff.mp counted
    have continuation := countAgrees_at selected agrees
    constructor
    · by_cases active : tracked = Global.channel message
      · simp only [count, continuation, Option.map_some, advanceCount, ite_eq_left active]
      · simp only [count, continuation, Option.map_some, advanceCount, ite_eq_right active, Nat.add_zero]
    · intro _ impossible
      cases impossible
  · intro next message amount counted
    cases found : count tracked next with
    | none => simp [count, found] at counted
    | some inside =>
      by_cases active : tracked = Global.channel message
      · have beforeEq : inside + 1 = amount := by simpa only [count, found, Option.map_some, ite_eq_left active, Option.some.injEq] using counted
        refine ⟨?_, fun _ _ => by omega⟩
        simp [advanceCount, active, ← beforeEq]
      · have beforeEq : inside = amount := by simpa [count, found, active] using counted
        exact ⟨by simp [advanceCount, active, beforeEq], fun same _ => (active same).elim⟩
  · intro _ _ _ _ ih _ counted
    exact ih (count_unfold counted)
  · intro _ _ _ _ _ _ event channel different _ ih _ counted
    obtain ⟨empty, agreement⟩ := count_ready_iff.mp counted
    obtain ⟨advanced, receive⟩ := ih agreement
    refine ⟨count_ready_iff.mpr ⟨advanceCount_ready empty ?_, advanced⟩, receive rfl⟩
    intro sending same
    apply different
    simpa [Event.subject, sending, Global.channel] using congrArg Channel.sender same
  · intro _ _ _ _ _ _ _ _ _ _ _ different _ ih _ counted
    obtain ⟨empty, agreement⟩ := count_ready_iff.mp counted
    obtain ⟨advanced, receive⟩ := ih agreement
    refine ⟨count_ready_iff.mpr ⟨advanceCount_ready empty ?_, advanced⟩, receive rfl⟩
    exact fun _ same => different (congrArg Channel.receiver same)
  · intro first next _ _ event channel permitted _ ih amount counted
    cases found : count tracked first with
    | none => simp [count, found] at counted
    | some inside =>
      have beforeEq : inside + (if tracked = channel then 1 else 0) = amount := by simpa [count, found] using counted
      obtain ⟨advanced, positive⟩ := ih found
      refine ⟨?_, ?_⟩
      · simp only [count, advanced, Option.map_some, ← beforeEq, advanceCount_pending inside permitted]
      · intro active receiving
        have nonempty := positive active receiving
        omega
  · intro _ _ _ _
    exact ⟨rfl, fun impossible => nomatch impossible⟩
  · intro _ _ _ _ _ _ _ _ _ _ first rest _ counted
    obtain ⟨head, tail⟩ := countAgrees_cons.mp counted
    exact ⟨countAgrees_cons.mpr ⟨(first head).1, (rest tail).1⟩, fun _ => (first head).2⟩
  · intro _ _ _ _ _ _ _ ih _ counted
    exact ih (countAgrees_cons.mp counted).2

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
    (run : Run (StepWith accepts) trace (initial global) after) :
    ∃ queues : Cfsm.Queues n (Label × List SortName),
      Run Cfsm.QueueStep (trace.map Event.toCfsm) Cfsm.emptyQueues queues ∧
      ∀ channel, count channel after = some (queues (fifoChannel channel)).length := by
  obtain ⟨queues, walked, projected⟩ := initial_run_projects_queues run
  exact ⟨queues, walked, fun channel => count_of_channelProjection (projected (fifoChannel channel))⟩

end Mpst.Scoped.Async.Association
