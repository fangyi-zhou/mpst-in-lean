import Mpst.Process.Async.Preciseness.TopDownVariance
import Mpst.Scoped.Async.Association.Variance.Scoped
import Mpst.Scoped.Async.Association.Initial
import Mpst.Scoped.Async.Association.Receive.Step
import Mpst.Scoped.Async.Association.Send.Step
import Mpst.Scoped.Async.Association.Receive.ReceiverSend
import Mpst.Scoped.Async.Association.Variance.SubtypingTransport

namespace Mpst.Examples.AsyncAssociation.PayloadBranching

open Scoped
open Scoped.Async (State Event FifoEvent)
open Scoped.Async.Association
open Scoped.Local (Observe Head Alternative ObservedStep)
open Scoped.Local.Async (Action Path Prunes Follows FollowTrace AsyncSubSubsort RefinesSubsort Tree)

inductive GroundSort where
  | int
  | real
  deriving DecidableEq, Repr

def Subsort (first last : GroundSort) : Prop :=
  first = last ∨ first = .int ∧ last = .real

private theorem reflexive (sort : GroundSort) : Subsort sort sort := .inl rfl

theorem Subsort.trans {a b c : GroundSort} (first : Subsort a b) (second : Subsort b c) :
    Subsort a c := by
  rcases first with rfl | ⟨rfl, rfl⟩
  · exact second
  · rcases second with rfl | ⟨impossible, _⟩
    · exact .inr ⟨rfl, rfl⟩
    · cases impossible

private abbrev Role := Fin 3
private abbrev Runtime := State Role String GroundSort 0
private abbrev GlobalEvent := Event Role String GroundSort

private def controller : Role := 0
private def worker : Role := 1
private def consumer : Role := 2

private def control : Channel Role := ⟨controller, worker, by decide⟩
private def announce : Channel Role := ⟨controller, consumer, by decide⟩
private def result : Channel Role := ⟨worker, consumer, by decide⟩

private def ready (channel : Channel Role) (label : String) (sorts : List GroundSort) (next : Runtime) : Runtime :=
  .branch (.ready channel) label sorts next .nil

private abbrev GlobalTerm := Scoped.Global Role String GroundSort 0

private def sourceBranch (tag : String) (sort : GroundSort) : GlobalTerm :=
  .branch announce tag [.int] (.branch result "Result" [sort] .end .nil) .nil

private def source : GlobalTerm :=
  .branch control "L" [.int] (sourceBranch "L" .int) (.cons "R" [.int] (sourceBranch "R" .real) .nil)

private def branch (tag : String) (sort : GroundSort) : Runtime :=
  Scoped.Async.initial (sourceBranch tag sort)

private def protocol : Runtime := Scoped.Async.initial source

private def message (payloads : List GroundSort) : Communication Role String GroundSort :=
  ⟨worker, consumer, by decide, "Result", payloads⟩

private def early : FifoEvent 3 String GroundSort :=
  (Event.mk .send (message [.int])).toCfsm

private theorem wellFormed : RuntimeWellFormed protocol := by
  have finite : FiniteRuntime protocol :=
    .ready (.ready (.ready .end .nil) .nil) (.cons (.ready (.ready .end .nil) .nil) .nil)
  exact ⟨by decide, by decide, finite.balanced, fun channel => ⟨0, count_initial channel source⟩⟩

private theorem send_in_singleton_ready {event : GlobalEvent} {channel : Channel Role}
    {label : String} {sorts : List GroundSort} {next after : Runtime}
    (sending : event.direction = .send) (different : event.subject ≠ channel.sender)
    (moved : Step event (ready channel label sorts next) after) :
    ∃ residual, Step event next residual := by
  unfold ready at moved
  cases moved with
  | send _ _ => exact (different rfl).elim
  | underReady _ choices =>
    cases choices with
    | keep first _ => exact ⟨_, first⟩
  | anticipateSend same _ _ => exact (different same).elim

private theorem send_payload {payloads : List GroundSort} {tag : String} {sort : GroundSort} {after : Runtime}
    (moved : Step ⟨.send, message payloads⟩ (branch tag sort) after) :
    payloads = [sort] := by
  obtain ⟨_, performed⟩ := send_in_singleton_ready (event := ⟨.send, message payloads⟩) (channel := announce) rfl (by decide :
    worker ≠ controller) moved
  change Step ⟨.send, message payloads⟩
    (.branch (.ready (Global.channel (message payloads))) "Result" [sort] .end .nil) _ at performed
  cases performed with
  | send entry compared =>
    cases entry with
    | here => exact compared
    | there impossible => cases impossible
  | underReady different _ => exact (different rfl).elim
  | anticipateSend _ different _ => exact (different rfl).elim

private theorem cannot_send {payloads : List GroundSort} {after : Runtime} :
    ¬ Step ⟨.send, message payloads⟩ protocol after := by
  intro moved
  change Step ⟨.send, message payloads⟩
    (.branch (.ready control) "L" [.int] (branch "L" .int) (.cons "R" [.int] (branch "R" .real) .nil)) after at moved
  cases moved with
  | anticipateSend same _ _ =>
    exact (by decide : worker ≠ controller) same
  | underReady _ allBranches =>
    cases allBranches with
    | keep left rest =>
      cases rest with
      | keep right _ =>
        exact (by decide : ([GroundSort.int] : List GroundSort) ≠ [.real]) ((send_payload left).symm.trans (send_payload right))

private abbrev Endpoint := Local Role String GroundSort 0
private abbrev LocalHead := Head Role String GroundSort Endpoint

private def single (direction : Direction) (peer : Role) (label : String) (sorts : List GroundSort)
    (next : Endpoint) : Endpoint :=
  .branch (direction, peer) label sorts next .nil

private def pair (direction : Direction) (peer : Role) (left right : Endpoint) : Endpoint :=
  .branch (direction, peer) "L" [.int] left (.cons "R" [.int] right .nil)

private def controllerBranch (tag : String) : Endpoint := single .send consumer tag [.int] .end
private def workerBranch (sort : GroundSort) : Endpoint := single .send consumer "Result" [sort] .end
private def consumerResult (sort : GroundSort) : Endpoint := single .receive worker "Result" [sort] .end
private def consumerBranch (tag : String) (sort : GroundSort) : Endpoint :=
  single .receive controller tag [.int] (consumerResult sort)

private def controllerSpec : Endpoint := pair .send worker (controllerBranch "L") (controllerBranch "R")
private def workerSpec : Endpoint := pair .receive controller (workerBranch .int) (workerBranch .real)
private def consumerSpec : Endpoint := pair .receive controller (consumerResult .int) (consumerResult .real)
private def workerAfter : Endpoint := pair .receive controller .end .end
private def workerImpl : Endpoint := single .send consumer "Result" [.int] workerAfter

private theorem end_observed : Local.observes (.end : Endpoint) .end := ⟨.end, .end, rfl⟩

private theorem exact_subtype (type : Endpoint) (guarded : type.guarded) (unique : type.distinctLabels) :
    AsyncSubSubsort Subsort Local.observes Local.observes type type := by
  obtain ⟨valid, initial, progress⟩ := Local.validated_observations guarded unique
  have structurally : Local.SyncSub Local.observes Local.observes type type := by
    apply Local.SyncSub.refl (invariant := valid) ?_ initial
    intro state holds
    obtain ⟨view, visible, _, children⟩ := progress state holds
    exact ⟨view, visible, children⟩
  exact AsyncSubSubsort.of_existing Subsort reflexive
    (structurally.async Local.observes_functional Local.observes_functional)

private theorem merge_singleton (type : Endpoint) (guarded : type.guarded) (unique : type.distinctLabels) :
    Local.FullMerge Local.observes [type] type := by
  obtain ⟨_, start, progress⟩ := Local.validated_observations guarded unique
  exact Local.FullMerge.singleton progress start

private theorem single_active {role peer : Role} {direction : Direction} {channel : Channel Role}
    {label : String} {sorts : List GroundSort} {next : Runtime} {localNext : Endpoint}
    (visible : Scoped.Async.VisibleTo role (.ready channel) direction peer)
    (active : hasActingParticipant role (ready channel label sorts next) = true)
    (child : Projects Local.observes role next [] localNext) :
    Projects Local.observes role (ready channel label sorts next) [] (single direction peer label sorts localNext) :=
  Projects.of_head (fun off => by cases off.symm.trans active) (fun _ => rfl) .branch
    (.readyActive visible ⟨_, .branch, rfl⟩ (.refl _) (.cons child .nil))

private theorem single_hidden {role : Role} {channel : Channel Role}
    {label : String} {sorts : List GroundSort} {next : Runtime} {localType : Endpoint}
    {queue : List (Role × (String × List GroundSort))}
    (sender : role ≠ channel.sender) (receiver : role ≠ channel.receiver)
    (inactive : hasActingParticipant role (ready channel label sorts next) = false → Local.observes localType .end)
    (empty : hasQueuedSender role (ready channel label sorts next) = false → queue = [])
    (child : Projects Local.observes role next queue localType)
    (singleton : Local.FullMerge Local.observes [localType] localType) :
    Projects Local.observes role (ready channel label sorts next) queue localType :=
  Projects.of_head inactive empty .branch
    (.readyHidden sender receiver (.cons child .nil) singleton)

private theorem controller_projects : Projects Local.observes controller protocol [] controllerSpec := by
  have subbranch (tag : String) (sort : GroundSort) :
      Projects Local.observes controller (branch tag sort) [] (controllerBranch tag) :=
    single_active (.readySend rfl) rfl
      (single_hidden (by decide) (by decide) (fun _ => end_observed) (fun _ => rfl)
        (.terminated end_observed) (merge_singleton _ rfl rfl))
  exact Projects.of_head (fun impossible => nomatch impossible) (fun _ => rfl) .branch
    (.readyActive (.readySend rfl) ⟨_, .branch, rfl⟩ (.refl _)
      (.cons (subbranch "L" .int) (.cons (subbranch "R" .real) .nil)))

private theorem worker_projects : Projects Local.observes worker protocol [] workerSpec := by
  have subbranch (tag : String) (sort : GroundSort) :
      Projects Local.observes worker (branch tag sort) [] (workerBranch sort) :=
    single_hidden (by decide) (by decide) (fun impossible => nomatch impossible) (fun _ => rfl)
      (single_active (.readySend rfl) rfl (.terminated end_observed)) (merge_singleton _ rfl rfl)
  exact Projects.of_head (fun impossible => nomatch impossible) (fun _ => rfl) .branch
    (.readyActive (.readyReceive rfl) ⟨_, .branch, rfl⟩ (.refl _)
      (.cons (subbranch "L" .int) (.cons (subbranch "R" .real) .nil)))

private def consumerOffer (tag : String) (sort : GroundSort) : Alternative String GroundSort Endpoint :=
  ⟨tag, [.int], consumerResult sort⟩

private theorem consumer_merged (rightSort : GroundSort) :
    Local.FullMerge Local.observes [consumerBranch "L" .int, consumerBranch "R" rightSort]
      (pair .receive controller (consumerResult .int) (consumerResult rightSort)) := by
  let lhs := consumerOffer "L" .int
  let rhs := consumerOffer "R" rightSort
  let seen (endpoint : Endpoint) : LocalHead :=
    if endpoint = consumerBranch "L" .int then .choice .receive controller lhs []
    else .choice .receive controller rhs []
  apply (Local.FullMerge.eq_1 _ _ _).mpr
  refine ⟨by simp, seen, .choice .receive controller lhs [rhs], ?_, ⟨_, .branch, rfl⟩, ?_⟩
  · intro type listed
    rcases List.mem_cons.mp listed with rfl | other
    · simp only [seen, ite_true, eq_self]
      exact ⟨_, .branch, rfl⟩
    · obtain rfl := List.mem_singleton.mp other
      have unequal : consumerBranch "R" rightSort ≠ consumerBranch "L" .int := by cases rightSort <;> decide
      simp only [seen, unequal, ite_false]
      exact ⟨_, .branch, rfl⟩
  · change Local.MergeHeads _ [.choice .receive controller lhs [], .choice .receive controller rhs []]
      (.choice .receive controller lhs [rhs])
    refine ⟨by cases rightSort <;> decide, ?_, ?_, ?_, ?_⟩
    · intro head listed
      rcases List.mem_cons.mp listed with rfl | other
      · exact ⟨lhs, [], rfl, by cases rightSort <;> decide⟩
      · obtain rfl := List.mem_singleton.mp other
        exact ⟨rhs, [], rfl, by cases rightSort <;> decide⟩
    · intro head listed alt present
      rcases List.mem_cons.mp listed with rfl | other
      · obtain rfl := List.mem_singleton.mp present
        exact ⟨lhs, List.mem_cons_self, rfl⟩
      · obtain rfl := List.mem_singleton.mp other
        obtain rfl := List.mem_singleton.mp present
        exact ⟨rhs, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · intro impossible
      cases impossible
    · intro alt present
      rcases List.mem_cons.mp present with rfl | other
      · refine ⟨by cases rightSort <;> decide, ?_, merge_singleton (consumerResult .int) rfl rfl⟩
        intro source shared
        have same : source = lhs := List.mem_singleton.mp shared
        exact congrArg Alternative.sorts same
      · obtain rfl := List.mem_singleton.mp other
        refine ⟨by cases rightSort <;> decide, ?_, merge_singleton (consumerResult rightSort) rfl rfl⟩
        intro source shared
        have same : source = rhs := List.mem_singleton.mp shared
        exact congrArg Alternative.sorts same

private theorem consumer_projects : Projects Local.observes consumer protocol [] consumerSpec := by
  have subbranch (tag : String) (sort : GroundSort) :
      Projects Local.observes consumer (branch tag sort) [] (consumerBranch tag sort) :=
    single_active (.readyReceive rfl) rfl
      (single_active (.readyReceive rfl) rfl (.terminated end_observed))
  exact Projects.of_head (fun impossible => nomatch impossible) (fun _ => rfl) .branch
    (.readyHidden (by decide) (by decide)
      (.cons (subbranch "L" .int) (.cons (subbranch "R" .real) .nil)) (consumer_merged .real))

private abbrev Act := Action Role String GroundSort
private abbrev BranchTree := Tree Role String GroundSort
private abbrev LocalPath := Path Act

private def receivingTag (tag : String) : Act := ⟨.receive, controller, tag, [.int]⟩
private def sendingResult (sort : GroundSort) : Act := ⟨.send, consumer, "Result", [sort]⟩

private theorem pruned_end {tree : BranchTree} {direction : Direction}
    (pruned : Prunes direction Local.observes (.end : Endpoint) tree) :
    Follows Tree.observes tree (.end : LocalPath) := by
  obtain ⟨path, followed⟩ := Tree.exists_path tree
  have ended := (Follows.end_head Local.observes_functional end_observed).mp (pruned.source_path followed)
  exact ended ▸ followed

private theorem implemented_path {tree : BranchTree} {tag : String}
    (pruned : Prunes .send Local.observes workerImpl tree)
    (receive : Local.Step .receive controller tag [.int] workerAfter .end) :
    Follows Tree.observes tree (.cons (sendingResult .int) (.cons (receivingTag tag) .end)) := by
  have head : Local.observes workerImpl (.choice .send consumer ⟨"Result", [.int], workerAfter⟩ []) :=
    ⟨_, .branch, rfl⟩
  obtain ⟨choice, member, child, first, retained⟩ := pruned.selected_action Local.observes_functional head
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨last, input, terminated⟩ := retained.retained_step Local.observes_functional (by decide)
    (Local.observes_step_iff.mpr receive)
  exact FollowTrace.prepend_path (trace := [sendingResult .int, receivingTag tag])
    (.cons first (.cons input .empty)) (pruned_end terminated)

private theorem specified_path {tree child : BranchTree} {tag : String} {sort : GroundSort}
    (first : ObservedStep Tree.observes .receive controller tag [.int] tree child)
    (pruned : Prunes .receive Local.observes (workerBranch sort) child) :
    Follows Tree.observes tree (.cons (receivingTag tag) (.cons (sendingResult sort) .end)) := by
  have send : Local.Step .send consumer "Result" [sort] (workerBranch sort) .end := .selectHead
  obtain ⟨last, second, terminated⟩ := pruned.retained_step Local.observes_functional (by decide)
    (Local.observes_step_iff.mpr send)
  exact FollowTrace.prepend_path (trace := [receivingTag tag, sendingResult sort])
    (.cons first (.cons second .empty)) (pruned_end terminated)

private theorem worker_refines_path (tag : String) (sort : GroundSort) (narrower : Subsort .int sort) :
    RefinesSubsort Subsort (.cons (sendingResult .int) (.cons (receivingTag tag) .end))
      (.cons (receivingTag tag) (.cons (sendingResult sort) .end)) := by
  let receivePath := Path.cons (receivingTag tag) .end
  have continues := RefinesSubsort.of_existing Subsort reflexive (Scoped.Local.Async.Refines.refl receivePath)
  refine RefinesSubsort.of_step Subsort (.matchAction (sendingResult .int) (sendingResult sort)
    [receivingTag tag] receivePath .end ⟨rfl, rfl, rfl, .cons narrower .nil⟩ ?_ ?_ continues)
  · intro prior member
    obtain rfl := List.mem_singleton.mp member
    exact .inl rfl
  · intro _ _ _
    exact Iff.rfl

private theorem worker_refines :
    AsyncSubSubsort Subsort Local.observes Local.observes workerImpl workerSpec := by
  intro leftTree leftPrunes rightTree rightPrunes
  have head : Local.observes workerSpec
      (.choice .receive controller ⟨"L", [.int], workerBranch .int⟩ [⟨"R", [.int], workerBranch .real⟩]) :=
    ⟨_, .branch, rfl⟩
  obtain ⟨chosen, member, child, received, prunedChild⟩ := rightPrunes.selected_action Local.observes_functional head
  rcases List.mem_cons.mp member with rfl | other
  · exact ⟨_, _, implemented_path leftPrunes .selectHead, specified_path received prunedChild,
      worker_refines_path "L" .int (reflexive _)⟩
  · obtain rfl := List.mem_singleton.mp other
    exact ⟨_, _, implemented_path leftPrunes (.selectTail .here), specified_path received prunedChild,
      worker_refines_path "R" .real (.inr ⟨rfl, rfl⟩)⟩

private abbrev Context := TypingContext 3 String GroundSort Endpoint

private def endpoints (workerType : Endpoint) (role : Role) : Endpoint :=
  if role = controller then controllerSpec else if role = worker then workerType else consumerSpec

private def before : Scoped.Async.Configuration 3 String GroundSort :=
  Scoped.Async.Configuration.initial (endpoints workerImpl)

private def after : Scoped.Async.Configuration 3 String GroundSort :=
  ⟨endpoints workerAfter, fun channel => if channel = early.channel then [early.message] else []⟩

private def sourceContext : Context := TypingContext.ofConfiguration before
private def residualContext : Context := TypingContext.ofConfiguration after

private theorem associated :
    AssociatedContext Subsort Local.observes Local.observes protocol sourceContext := by
  have covers : ∀ role : Role, hasParticipant role protocol = true := by decide
  have participants : ∀ role : Role, role = controller ∨ role = worker ∨ role = consumer := by decide
  refine ⟨?_, fun role absent => by cases absent.symm.trans (covers role)⟩
  intro role _
  have empty := SenderQueueSubtype.refl Subsort (n := 3) (Label := String) reflexive []
  rcases participants role with rfl | rfl | rfl
  · exact ⟨⟨[], controllerSpec⟩, [], controllerSpec, rfl, controller_projects, empty,
      exact_subtype _ rfl rfl⟩
  · exact ⟨⟨[], workerImpl⟩, [], workerSpec, rfl, worker_projects, empty, worker_refines⟩
  · exact ⟨⟨[], consumerSpec⟩, [], consumerSpec, rfl, consumer_projects, empty, exact_subtype _ rfl rfl⟩

private theorem early_step :
    ContextStep Subsort Local.observes early sourceContext residualContext := by
  refine ⟨⟨workerImpl, workerAfter, rfl, rfl, Local.observes_step_iff.mpr .selectHead⟩, by decide, ?_⟩
  refine ⟨[.int], rfl, ?_⟩
  have validBefore := SenderQueues.ofFifos_valid before.queues
  have validAfter := SenderQueues.ofFifos_valid after.queues
  have correspondence := SenderQueues.step_iff_fifo_step early validBefore validAfter
  apply correspondence.mpr
  rw [SenderQueues.fifos_ofFifos, SenderQueues.fifos_ofFifos]
  constructor
  · simp [before, after, Scoped.Async.Configuration.initial, Cfsm.emptyQueues, early, message, Scoped.Async.Event.toCfsm]
  · intro channel different
    simp [before, after, Scoped.Async.Configuration.initial, Cfsm.emptyQueues, different]

private theorem event_shape {event : GlobalEvent} (compares : EventSubtype Subsort early event.toCfsm) :
    event = ⟨.send, message event.communication.payloads⟩ := by
  rcases event with ⟨direction, ⟨sender, receiver, distinct, label, sorts⟩⟩
  have sends : .send = direction := compares.1
  have channel : (⟨worker, consumer, by decide⟩ : Cfsm.Channel 3) = ⟨sender, receiver, distinct⟩ :=
    compares.2.1
  have name : "Result" = label := compares.2.2.1
  obtain ⟨sameSender, sameReceiver⟩ := Cfsm.Channel.mk.inj channel
  subst direction
  subst label
  subst sender
  subst receiver
  rfl

/-- Even with exactly the protocol's roles, the context can send a
subsort accepted in both branches while Definition 7 requires the
same global payload signature in both branches. -/
theorem completeness_with_payload_subsorting_counterexample :
    ∃ (global : Runtime) (source next : Context) (event : FifoEvent 3 String GroundSort),
      RuntimeWellFormed global ∧ AssociatedContext Subsort Local.observes Local.observes global source ∧
      ContextStep Subsort Local.observes event source next ∧
      ¬ (∃ action residual, EventSubtype Subsort event action.toCfsm ∧ Step action global residual) := by
  refine ⟨protocol, sourceContext, residualContext, early, wellFormed, associated, early_step, ?_⟩
  rintro ⟨action, residual, compared, moved⟩
  exact cannot_send (event_shape compared ▸ moved)

/-- The general send-matching proof finds a transition with the actual
payload across both retained branches. -/
theorem variance_aware_send_from_projection :
    ∃ residual, SubsortedStep Subsort ⟨.send, message [.int]⟩ protocol residual := by
  obtain ⟨valid, start, progress⟩ := Local.validated_observations
    (show workerSpec.guarded from by decide) (show workerSpec.distinctLabels from by decide)
  obtain ⟨validAfter, startsAfter, progressAfter⟩ := Local.validated_observations
    (show workerAfter.guarded from by decide) (show workerAfter.distinctLabels from by decide)
  have observeChildren (state : Endpoint) (holds : valid state) :
      ∃ head, Local.observes state head ∧ ∀ alt ∈ head.alternatives, valid alt.next := by
    obtain ⟨head, seen, _, children⟩ := progress state holds
    exact ⟨head, seen, children⟩
  obtain ⟨tree, pruning⟩ := Prunes.exists_of_progress (invariant := validAfter)
    (fun state holds => by
      obtain ⟨head, seen, _, children⟩ := progressAfter state holds
      exact ⟨head, seen, children⟩) .send startsAfter
  have sends : ObservedStep Local.observes .send consumer "Result" [.int] workerImpl workerAfter :=
    Local.observes_step_iff.mpr .selectHead
  have context := Local.Async.OutputContext.of_selected_send Subsort Local.observes consumer "Result" [.int]
    observeChildren worker_refines sends pruning start
  obtain ⟨_, bounded⟩ := context.exists_bound Subsort Local.observes consumer "Result" [.int]
  have finite : FiniteRuntime protocol :=
    .ready (.ready (.ready .end .nil) .nil) (.cons (.ready (.ready .end .nil) .nil) .nil)
  exact worker_projects.send_of_output_context Local.observes_functional reflexive
    (message := message [.int]) finite.balancedWith bounded

private def sentResult : Runtime :=
  .branch (.pending result 0) "Result" [.int] .end .nil

private def announcedAfterSend (tag : String) : Runtime := ready announce tag [.int] sentResult

private def afterEarlySend : Runtime :=
  .branch (.ready control) "L" [.int] (announcedAfterSend "L")
    (.cons "R" [.int] (announcedAfterSend "R") .nil)

private theorem variance_step :
    SubsortedStep Subsort ⟨.send, message [.int]⟩ protocol afterEarlySend := by
  exact .underReady (by decide)
    (.keep (.underReady (by decide) (.keep (.send .here (.cons (reflexive _) .nil)) .nil))
      (.keep (.underReady (by decide) (.keep (.send .here (.cons (.inr ⟨rfl, rfl⟩) .nil)) .nil)) .nil))

/-- In the variance-aware semantics the actual payload is queued once
and is recorded identically across the two global continuations. -/
theorem variance_aware_send_projects_fifo :
    SubsortedStep Subsort ⟨.send, message [.int]⟩ protocol afterEarlySend ∧
      Scoped.Async.QueueProjection afterEarlySend after.queues := by
  obtain ⟨queues, queued, projected⟩ :=
    step_projects_queues variance_step (Scoped.Async.initial_projects_queues source)
  have expected : Cfsm.QueueStep early Cfsm.emptyQueues after.queues := by
    constructor
    · simp [after, Cfsm.emptyQueues, early, Scoped.Async.Event.toCfsm]
    · intro channel different
      simp [after, different, Cfsm.emptyQueues]
  exact ⟨variance_step, Cfsm.QueueStep.unique queued expected ▸ projected⟩

/-- The general receiver projection proof rebuilds the full merge while
the worker's earlier input choice remains unresolved. -/
theorem receiver_projection_after_anticipation :
    ∃ original updated : BranchTree,
      Projects Tree.observes consumer protocol [] original ∧
      Projects Tree.observes consumer afterEarlySend [] updated ∧
      Local.HalfSub Tree.observes Tree.observes
        (original.editReceiveAt worker (Local.Async.queuedReceivePayload Subsort "Result" [.int]) (some 0)) updated := by
  have succeeds : (Global.projectFull consumer source).isSome := by native_decide
  obtain ⟨_, computed⟩ := Option.isSome_iff_exists.mp succeeds
  obtain ⟨tree, projection, _⟩ := Global.projectFull_initial_projects computed
  have finite : FiniteRuntime protocol :=
    .ready (.ready (.ready .end .nil) .nil) (.cons (.ready (.ready .end .nil) .nil) .nil)
  have valid := projection.distinct_labels (ListRelated.refl reflexive) (by decide) finite.balancedWith
  obtain ⟨updated, after, compared, _⟩ := projection.send_receiver_edit valid variance_step
    (Scoped.Async.initial_projects_channel _ source)
  exact ⟨tree, updated, projection, after, compared⟩

private def workerQueue : List (Role × (String × List GroundSort)) :=
  [(consumer, ("Result", [.int]))]

private def consumerNarrow : Endpoint :=
  pair .receive controller (consumerResult .int) (consumerResult .int)

private theorem controller_projects_after : Projects Local.observes controller afterEarlySend [] controllerSpec := by
  have subbranch (tag : String) : Projects Local.observes controller (announcedAfterSend tag) [] (controllerBranch tag) :=
    single_active (.readySend rfl) rfl (Projects.of_head (fun _ => end_observed) (fun _ => rfl) .branch
      (.pendingHidden (by decide) (by decide) (.terminated end_observed)))
  exact Projects.of_head (fun impossible => nomatch impossible) (fun _ => rfl) .branch
    (.readyActive (.readySend rfl) ⟨_, .branch, rfl⟩ (.refl _)
      (.cons (subbranch "L") (.cons (subbranch "R") .nil)))

private theorem worker_projects_after : Projects Local.observes worker afterEarlySend workerQueue workerAfter := by
  have subbranch (tag : String) : Projects Local.observes worker (announcedAfterSend tag) workerQueue (.end : Endpoint) :=
    single_hidden (by decide) (by decide) (fun _ => end_observed) (fun impossible => nomatch impossible)
      (Projects.of_head (fun _ => end_observed) (fun impossible => nomatch impossible) .branch
        (.pendingSender rfl .refl (.terminated end_observed))) (merge_singleton _ rfl rfl)
  exact Projects.of_head (fun impossible => nomatch impossible) (fun impossible => nomatch impossible) .branch
    (.readyActive (.readyReceive rfl) ⟨_, .branch, rfl⟩ (.refl _) (.cons (subbranch "L") (.cons (subbranch "R") .nil)))

private theorem consumer_projects_after : Projects Local.observes consumer afterEarlySend [] consumerNarrow := by
  have subbranch (tag : String) :
      Projects Local.observes consumer (announcedAfterSend tag) [] (consumerBranch tag .int) :=
    single_active (.readyReceive rfl) rfl (Projects.of_head (fun impossible => nomatch impossible) (fun _ => rfl) .branch
      (.pendingReceiver rfl ⟨_, .branch, rfl⟩ (.terminated end_observed)))
  exact Projects.of_head (fun impossible => nomatch impossible) (fun _ => rfl) .branch
    (.readyHidden (by decide) (by decide) (.cons (subbranch "L") (.cons (subbranch "R") .nil)) (consumer_merged .int))

private theorem consumer_refines_narrow :
    AsyncSubSubsort Subsort Local.observes Local.observes consumerSpec consumerNarrow := by
  apply (exact_subtype consumerSpec (by decide) (by decide)).transport_right Subsort
    Local.observes_functional Subsort.trans
  have results (sort : GroundSort) (covers : Subsort .int sort) :
      Local.Async.SyncSubSubsort Subsort Local.observes Local.observes (consumerResult sort) (consumerResult .int) := by
    apply Local.Async.SyncSubSubsort.of_heads Subsort
      (show Local.observes (consumerResult sort) (.choice .receive worker ⟨"Result", [sort], .end⟩ []) from
        ⟨_, .branch, rfl⟩)
      (show Local.observes (consumerResult .int) (.choice .receive worker ⟨"Result", [.int], .end⟩ []) from
        ⟨_, .branch, rfl⟩)
    apply Local.Async.SyncSubsortHead.receive
    intro alt present
    obtain rfl := List.mem_singleton.mp present
    exact ⟨_, List.mem_cons_self, rfl, .cons covers .nil,
      Local.Async.SyncSubSubsort.of_heads Subsort end_observed end_observed .end⟩
  apply Local.Async.SyncSubSubsort.of_heads Subsort
    (show Local.observes consumerSpec
      (.choice .receive controller ⟨"L", [.int], consumerResult .int⟩ [⟨"R", [.int], consumerResult .real⟩]) from
        ⟨_, .branch, rfl⟩)
    (show Local.observes consumerNarrow
      (.choice .receive controller ⟨"L", [.int], consumerResult .int⟩ [⟨"R", [.int], consumerResult .int⟩]) from
        ⟨_, .branch, rfl⟩)
  apply Local.Async.SyncSubsortHead.receive
  intro alt present
  rcases List.mem_cons.mp present with rfl | other
  · exact ⟨_, List.mem_cons_self, rfl, .cons (reflexive _) .nil, results .int (reflexive _)⟩
  · obtain rfl := List.mem_singleton.mp other
    exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, .cons (reflexive _) .nil,
      results .real (.inr ⟨rfl, rfl⟩)⟩

private theorem associated_after_repair :
    AssociatedContext Subsort Local.observes Local.observes afterEarlySend residualContext := by
  have covers : ∀ role : Role, hasParticipant role afterEarlySend = true := by decide
  have participants : ∀ role : Role, role = controller ∨ role = worker ∨ role = consumer := by decide
  refine ⟨?_, fun role absent => by cases absent.symm.trans (covers role)⟩
  intro role _
  have empty := SenderQueueSubtype.refl Subsort (n := 3) (Label := String) reflexive []
  rcases participants role with rfl | rfl | rfl
  · exact ⟨⟨[], controllerSpec⟩, [], controllerSpec, rfl, controller_projects_after, empty, exact_subtype _ rfl rfl⟩
  · exact ⟨⟨workerQueue, workerAfter⟩, workerQueue, workerAfter, rfl, worker_projects_after,
      SenderQueueSubtype.refl Subsort reflexive workerQueue, exact_subtype _ rfl rfl⟩
  · exact ⟨⟨[], consumerSpec⟩, [], consumerNarrow, rfl, consumer_projects_after, empty, consumer_refines_narrow⟩

/-- Variance-aware reduction matches the formerly unmatched local step
and preserves association for this example. -/
theorem variance_aware_example :
    SubsortedStep Subsort ⟨.send, message [.int]⟩ protocol afterEarlySend ∧
      ContextStep Subsort Local.observes early sourceContext residualContext ∧
      AssociatedContext Subsort Local.observes Local.observes afterEarlySend residualContext :=
  ⟨variance_step, early_step, associated_after_repair⟩

/-- The projected Result is consumable while both control branches remain
unresolved. At the receiver the Result lies under an input from the controller. -/
theorem repaired_protocol_can_receive_early :
    ∃ residual, SubsortedStep Subsort ⟨.receive, message [.int]⟩ afterEarlySend residual := by
  have reaches : Local.Async.InputContext Local.observes worker
      (fun label sorts => label = "Result" ∧ sorts = [.int]) consumerNarrow := by
    have resultContext : Local.Async.InputContext Local.observes worker
        (fun label sorts => label = "Result" ∧ sorts = [.int]) (consumerResult .int) := by
      apply Local.Async.InputContext.target
        (show Local.observes (consumerResult .int) (.choice .receive worker ⟨"Result", [.int], .end⟩ []) from
          ⟨_, .branch, rfl⟩)
      intro alt present
      obtain rfl := List.mem_singleton.mp present
      exact ⟨rfl, rfl⟩
    apply Local.Async.InputContext.earlier (other := controller) (by decide)
      (show Local.observes consumerNarrow (.choice .receive controller
        ⟨"L", [.int], consumerResult .int⟩ [⟨"R", [.int], consumerResult .int⟩]) from ⟨_, .branch, rfl⟩)
    intro alt present
    rcases List.mem_cons.mp present with rfl | later
    · exact resultContext
    · obtain rfl := List.mem_singleton.mp later
      exact resultContext
  have fifo : Scoped.Async.ChannelProjection early.channel afterEarlySend [("Result", [.int])] := by
    simpa [after, early, Scoped.Async.Event.toCfsm, message] using variance_aware_send_projects_fifo.2 early.channel
  obtain ⟨residual, moved, _⟩ :=
    consumer_projects_after.receive_of_fifo_head (sendPayload := PayloadSubsort Subsort)
      Local.observes_functional fifo reaches
  exact ⟨_, moved⟩

private def pendingResult (payload : GroundSort) (next : Runtime) : Runtime :=
  .branch (.pending result 0) "Result" [payload] next .nil

private def resultInput (payload : GroundSort) (next : BranchTree) : Local.Head Role String GroundSort BranchTree :=
  .choice .receive worker ⟨"Result", [payload], next⟩ []

/-- Sending a second Result on the same FIFO narrows the second projected
receive, while the earlier pending Result keeps its original real sorts. -/
theorem anticipated_send_narrows_second_receive :
    let waiting := ready result "Result" [.real] .end
    let before := pendingResult .real waiting
    let after := pendingResult .real (pendingResult .int .end)
    let ended := Tree.graft (.end : Head Role String GroundSort BranchTree)
    let original := Tree.graft (resultInput .real (Tree.graft (resultInput .real ended)))
    SubsortedStep Subsort ⟨.send, message [.int]⟩ before after ∧
      ∃ updated, Projects Tree.observes consumer after [] updated ∧
        Local.HalfSub Tree.observes Tree.observes
          (original.editReceiveAt worker (Local.Async.queuedReceivePayload Subsort "Result" [.int]) (some 1)) updated ∧
        ∃ child last, Tree.observes updated (resultInput .real child) ∧ Tree.observes child (resultInput .int last) := by
  intro waiting before after ended original
  let second := Tree.graft (resultInput .real ended)
  have earlier : Projects Tree.observes consumer waiting [] second :=
    .of_head (fun off => nomatch off) (fun _ => rfl) .branch
      (.readyActive (.readyReceive rfl) (Tree.head_graft _) (.refl _) (.cons (.terminated (Tree.head_graft _)) .nil))
  have projected : Projects Tree.observes consumer before [] original :=
    .of_head (fun off => nomatch off) (fun _ => rfl) .branch (.pendingReceiver rfl (Tree.head_graft _) earlier)
  have narrower : PayloadSubsort Subsort [.int] [.real] := .cons (.inr ⟨rfl, rfl⟩) .nil
  have step : SubsortedStep Subsort ⟨.send, message [.int]⟩ before after :=
    .underPending (.inl rfl) (.send .here narrower)
  let fifo := (Event.mk .send (message [.int])).toCfsm.channel
  have waitingFifo : Scoped.Async.ChannelProjection fifo waiting [] :=
    .ready (fun _ => rfl) .end .nil
  have projectedFifo : Scoped.Async.ChannelProjection fifo before [("Result", [.real])] :=
    .pending .here waitingFifo
  have finite : FiniteRuntime before := .pending (.ready .end .nil)
  have valid := projected.distinct_labels (ListRelated.refl reflexive) (by decide) finite.balancedWith
  obtain ⟨updated, projectedAfter, compared, _⟩ := projected.send_receiver_edit valid step projectedFifo
  refine ⟨step, updated, projectedAfter, compared, ?_⟩
  · obtain ⟨_, _, _, exposed, view⟩ := projectedAfter.heads
    obtain rfl := exposed.unique Term.Exposes.branch
    cases view with
    | pendingSender sender _ _ => exact (by decide : consumer ≠ worker) sender |>.elim
    | pendingHidden _ receiver _ => exact (receiver rfl).elim
    | pendingReceiver _ earlier child =>
      obtain ⟨_, _, _, exposed, nextView⟩ := child.heads
      obtain rfl := exposed.unique Term.Exposes.branch
      cases nextView with
      | pendingSender sender _ _ => exact (by decide : consumer ≠ worker) sender |>.elim
      | pendingHidden _ receiver _ => exact (receiver rfl).elim
      | pendingReceiver _ later _ => exact ⟨_, _, earlier, later⟩

/-- The sender's existing real payload stays ahead of the newly sent int
payload, even when both messages have the same label. -/
theorem anticipated_send_appends_to_nonempty_sender_fifo :
    let after := pendingResult .real (pendingResult .int .end)
    ∀ {queue endpoint}, Projects Local.observes worker after queue endpoint →
      messagesFor consumer queue = [("Result", [.real]), ("Result", [.int])] := by
  intro after queue endpoint targetProjection
  let waiting := ready result "Result" [.real] .end
  let before := pendingResult .real waiting
  let oldQueue : List (Role × (String × List GroundSort)) := [(consumer, ("Result", [.real]))]
  have projectsWaiting : Projects Local.observes worker waiting [] (workerBranch .real) :=
    single_active (.readySend rfl) rfl (.terminated end_observed)
  have sourceProjection : Projects Local.observes worker before oldQueue (workerBranch .real) :=
    .of_head (fun off => nomatch off) (fun off => nomatch off) .branch (.pendingSender rfl .refl projectsWaiting)
  have sourceFifos : Scoped.Async.QueueProjection before (fun channel =>
      Scoped.Async.prependMessage channel early.channel ("Result", [.real]) []) := by
    intro channel
    exact .pending .here (.ready (fun _ => rfl) .end .nil)
  have compatible := sourceProjection.send_queue targetProjection sourceFifos anticipated_send_narrows_second_receive.1
  exact compatible.messagesFor_eq consumer

private def oneResult : GlobalTerm := .branch result "Result" [.int] .end .nil

private def resultEndpoints (received : GroundSort) : Scoped.Async.Endpoints 3 String GroundSort :=
  fun role => if role = worker then .mu (.branch (.send, consumer) "Result" [.int] .end .nil)
    else if role = consumer then .mu (.branch (.receive, worker) "Result" [received] .end .nil)
    else .end

private theorem resultEndpoints_valid (received : GroundSort) (role : Role) :
    (resultEndpoints received role).guarded ∧ (resultEndpoints received role).distinctLabels ∧
      Global.peersDistinct role (resultEndpoints received role) := by
  have roles : ∀ role : Role, role = controller ∨ role = worker ∨ role = consumer := by decide
  rcases roles role with rfl | rfl | rfl <;>
    simp [resultEndpoints, controller, worker, consumer, Term.guarded, Term.guardedFrom, Branches.guardedContinuations,
      Term.distinctLabels, Branches.labels, Branches.distinctAlternatives, Global.peersDistinct, Term.AllGuards, Branches.AllGuards]

private theorem result_receive_observed (received : GroundSort) :
    Local.observes (resultEndpoints received consumer) (.choice .receive worker ⟨"Result", [received], .end⟩ []) :=
  ⟨_, .unfold .branch, rfl⟩

private theorem one_result_wellFormed :
    RuntimeWellFormedWith (PayloadSubsort Subsort) (Scoped.Async.initial oneResult) := by
  have finite : FiniteRuntime (Scoped.Async.initial oneResult) := .ready .end .nil
  exact ⟨by decide, by decide, balancedPlusWith_initial_iff.mpr finite.balancedWith⟩

private theorem one_result_projected (role : Role) :
    Global.projectFull role oneResult = some (resultEndpoints .int role) := by
  have all : ∀ role, Global.projectFull role oneResult = some (resultEndpoints .int role) := by native_decide
  exact all role

private theorem result_subtypes (role : Role) :
    Local.Async.AsyncSubSubsort Subsort Local.observes Local.observes (resultEndpoints .real role)
      (resultEndpoints .int role) := by
  have valid := resultEndpoints_valid .real role
  by_cases receives : role = consumer
  · subst role
    apply (exact_subtype _ valid.1 valid.2.1).transport_right Subsort Local.observes_functional Subsort.trans
    apply Local.Async.SyncSubSubsort.of_heads Subsort (result_receive_observed .real) (result_receive_observed .int)
    apply Local.Async.SyncSubsortHead.receive
    intro alt present
    obtain rfl := List.mem_singleton.mp present
    exact ⟨_, List.mem_cons_self, rfl, .cons (.inr ⟨rfl, rfl⟩) .nil,
      Local.Async.SyncSubSubsort.of_heads Subsort end_observed end_observed .end⟩
  · have same : resultEndpoints .int role = resultEndpoints .real role := by simp [resultEndpoints, receives]
    rw [same]
    exact exact_subtype _ valid.1 valid.2.1

/-- The int projection remains safe, deadlock-free and live when the
consumer accepts the result at real instead. The extra role stays idle. -/
example :
    ContextSafe (subsort := Subsort) (observe := Local.observes) (fun role => some ([], resultEndpoints .real role)) ∧
    ContextDeadlockFree (subsort := Subsort) (observe := Local.observes) (fun role => some ([], resultEndpoints .real role)) ∧
    ContextLive (subsort := Subsort) (observe := Local.observes) (fun role => some ([], resultEndpoints .real role)) :=
  initial_projection_subtypes_properties reflexive Subsort.trans one_result_wellFormed
    one_result_projected result_subtypes (resultEndpoints_valid .real)

private def partialResultContext : Context :=
  fun role => if role = controller then none else some ([], resultEndpoints .real role)

/-- The journal association theorem also covers the widened receiver
when the inactive controller is omitted entirely. -/
example : ContextSafe (subsort := Subsort) (observe := Local.observes) partialResultContext ∧
    ContextDeadlockFree (subsort := Subsort) (observe := Local.observes) partialResultContext ∧
    ContextLive (subsort := Subsort) (observe := Local.observes) partialResultContext := by
  have domain (role : Role) : hasParticipant role (Scoped.Async.initial oneResult) = true ↔ role ≠ controller := by
    have all : ∀ role : Role, hasParticipant role (Scoped.Async.initial oneResult) = true ↔ role ≠ controller := by decide
    exact all role
  have associated : AssociatedContext Subsort Local.observes Tree.observes
      (Scoped.Async.initial oneResult) partialResultContext := by
    constructor
    · intro role active
      obtain ⟨tree, projection, same⟩ := Global.projectFull_initial_projects (one_result_projected role)
      exact ⟨([], resultEndpoints .real role), [], tree, by simp [partialResultContext, (domain role).mp active],
        projection, SenderQueueSubtype.refl Subsort reflexive [],
        (result_subtypes role).transport_right Subsort Tree.observes_functional Subsort.trans
          (Local.Async.SyncSubSubsort.of_sync Subsort reflexive same.half.sync)⟩
    · intro role idle entry found
      have absent : role = controller := Classical.byContradiction (fun present =>
        Bool.noConfusion (idle.symm.trans ((domain role).mpr present)))
      simp [partialResultContext, absent] at found
  have validated : partialResultContext.Valid Local.observes := by
    constructor
    · intro role
      by_cases omitted : role = controller <;> simp [partialResultContext, TypingContext.queues, omitted, messagesFor]
    · intro role source present
      by_cases omitted : role = controller
      · simp [TypingContext.endpoint, partialResultContext, omitted] at present
      · have same : resultEndpoints .real role = source := by
          simpa [TypingContext.endpoint, partialResultContext, omitted] using present
        rw [← same]
        exact scoped_validated (resultEndpoints_valid .real role).1 (resultEndpoints_valid .real role).2.1
          (resultEndpoints_valid .real role).2.2
  exact associated.properties reflexive Subsort.trans Local.observes_functional validated one_result_wellFormed.distinct
    one_result_wellFormed.balanced.1 (Scoped.Async.initial_projects_queues oneResult)


section Processes

open Mpst.Process (Proc Inputs Typed Message PayloadCast StepWith)
open Mpst.Process.Async (TopDownTypedWith ProcessLiveWith)

private abbrev Value : GroundSort → Type
  | .int => Int
  | .real => Rat

private abbrev Program := Proc Role String Value 0
private abbrev Network := Mpst.Process.Configuration 3 String Value

private def coerce : PayloadCast Subsort Value
  | .int, .int, _, value => value
  | .int, .real, _, value => Rat.ofInt value
  | .real, .real, _, value => value
  | .real, .int, impossible, _ => False.elim (by rcases impossible with eq | ⟨eq, _⟩ <;> cases eq)

private def intMessage (label : String) (value : Int) : Message String Value :=
  ⟨label, [.int], (value, ())⟩

private def resultMessage : Message String Value := intMessage "Result" 7

private def checkedResult (payload : Mpst.Process.Payload Value [.real]) : Program :=
  .cond (payload.1 == Rat.ofInt 7) .stop .stop

private def realReceiver : Program := .recv worker (.cons "Result" [.real] checkedResult .nil)

private def resultPrograms : Mpst.Process.Programs 3 String Value :=
  fun role => if role = worker then .roll (.send consumer resultMessage .stop)
    else if role = consumer then .roll realReceiver else .stop

private theorem resultPrograms_typed (role : Role) : Typed (resultPrograms role) (resultEndpoints .real role) := by
  have roles : ∀ role : Role, role = controller ∨ role = worker ∨ role = consumer := by decide
  rcases roles role with rfl | rfl | rfl
  · exact .stop
  · exact .roll (.send .here .stop)
  · exact .roll (.recv (.cons (fun _ => .cond .stop .stop) .nil))

private theorem result_topDown : TopDownTypedWith Subsort (Mpst.Process.Configuration.initial resultPrograms)
    (Scoped.Async.Configuration.initial (resultEndpoints .real)) (Scoped.Async.initial oneResult) :=
  TopDownTypedWith.initial_of_projections reflexive Subsort.trans one_result_wellFormed
    one_result_projected result_subtypes (resultEndpoints_valid .real) resultPrograms_typed

/-- The process that accepts a real-valued result is live with the integer
sender. The inactive controller stays stopped. -/
example : ProcessLiveWith coerce (Mpst.Process.Configuration.initial resultPrograms) :=
  result_topDown.process_live reflexive Subsort.trans coerce

private def resultWire (direction : Direction) : Mpst.Process.Event 3 String Value :=
  ⟨direction, ⟨worker, consumer, by decide⟩, resultMessage⟩

private def sentOneResult : Network :=
  ⟨fun role => if role = consumer then .roll realReceiver else .stop,
    fun channel => if channel = (resultWire .send).channel then [resultMessage] else []⟩

private def consumedOneResult : Network :=
  ⟨fun role => if role = consumer then .cond true .stop .stop else .stop, Cfsm.emptyQueues⟩

private theorem send_one_result : Mpst.Process.Configuration.stepWith coerce (resultWire .send)
    (Mpst.Process.Configuration.initial resultPrograms) sentOneResult := by
  refine ⟨⟨resultMessage, .send, .roll .send⟩, ?_, ?_⟩
  · intro role idle
    have roles : ∀ role : Role, role = controller ∨ role = worker ∨ role = consumer := by decide
    rcases roles role with rfl | rfl | rfl
    · rfl
    · exact (idle rfl).elim
    · rfl
  · constructor
    · simp [sentOneResult, resultWire, Cfsm.emptyQueues, Mpst.Process.Configuration.initial]
    · intro channel different
      simp [sentOneResult, Mpst.Process.Configuration.initial, Cfsm.emptyQueues, different]

private theorem receive_one_result : Mpst.Process.Configuration.stepWith coerce (resultWire .receive)
    sentOneResult consumedOneResult := by
  let fits : PayloadSubsort Subsort resultMessage.sorts [.real] := .cons (.inr ⟨rfl, rfl⟩) .nil
  refine ⟨⟨resultMessage.upcast coerce fits, .receive fits, ?_⟩, ?_, ?_⟩
  · apply Mpst.Process.Step.roll
    apply Mpst.Process.Step.recv
    change Inputs.Selects ⟨"Result", [.real], (Rat.ofInt 7, ())⟩
      (checkedResult (Rat.ofInt 7, ())) (.cons "Result" [.real] checkedResult .nil)
    exact .here
  · intro role idle
    have roles : ∀ role : Role, role = controller ∨ role = worker ∨ role = consumer := by decide
    rcases roles role with rfl | rfl | rfl
    · rfl
    · rfl
    · exact (idle rfl).elim
  · constructor
    · simp [sentOneResult, consumedOneResult, resultWire, Cfsm.emptyQueues]
    · intro channel different
      change channel ≠ (resultWire .send).channel at different
      simp [sentOneResult, consumedOneResult, Cfsm.emptyQueues, different]

/-- The wire event consumes the integer message, and its continuation
observes the converted rational value. Subject reduction applies to both steps. -/
example : ∃ residual target, TopDownTypedWith Subsort consumedOneResult residual target := by
  obtain ⟨afterSend, globalAfterSend, _, _, _, _, _, _, _, preserved⟩ :=
    result_topDown.subject_reduction reflexive Subsort.trans send_one_result
  obtain ⟨residual, target, _, _, _, _, _, _, _, final⟩ :=
    preserved.subject_reduction reflexive Subsort.trans receive_one_result
  exact ⟨residual, target, final⟩

private def wrappedSingle {depth : Nat} (direction : Direction) (peer : Role) (label : String)
    (sort : GroundSort) : Local Role String GroundSort depth :=
  .mu (.branch (direction, peer) label [sort] .end .nil)

private def wrappedPair (direction : Direction) (peer : Role) (nextDirection : Direction) (nextPeer : Role)
    (leftLabel rightLabel : String) (leftSort rightSort : GroundSort) : Endpoint :=
  .mu (.branch (direction, peer) "L" [.int] (wrappedSingle nextDirection nextPeer leftLabel leftSort)
    (.cons "R" [.int] (wrappedSingle nextDirection nextPeer rightLabel rightSort) .nil))

private theorem single_refines_wrapped (direction : Direction) (peer : Role) (label : String) (sort : GroundSort) :
    Local.Async.SyncSubSubsort Subsort Local.observes Local.observes
      (single direction peer label [sort] .end) (wrappedSingle direction peer label sort) := by
  have first : Local.observes (single direction peer label [sort] .end)
      (.choice direction peer ⟨label, [sort], .end⟩ []) := ⟨_, .branch, rfl⟩
  have last : Local.observes (wrappedSingle direction peer label sort : Endpoint)
      (.choice direction peer ⟨label, [sort], .end⟩ []) := ⟨_, .unfold .branch, rfl⟩
  apply Local.Async.SyncSubSubsort.of_heads Subsort first last
  cases direction
  · apply Local.Async.SyncSubsortHead.send
    intro alt offered
    obtain rfl := List.mem_singleton.mp offered
    exact ⟨_, List.mem_cons_self, rfl, .cons (reflexive sort) .nil,
      Local.Async.SyncSubSubsort.of_heads Subsort end_observed end_observed .end⟩
  · apply Local.Async.SyncSubsortHead.receive
    intro alt offered
    obtain rfl := List.mem_singleton.mp offered
    exact ⟨_, List.mem_cons_self, rfl, .cons (reflexive sort) .nil,
      Local.Async.SyncSubSubsort.of_heads Subsort end_observed end_observed .end⟩

private theorem pair_refines_wrapped (direction : Direction) (peer : Role) (nextDirection : Direction) (nextPeer : Role)
    (leftLabel rightLabel : String) (leftSort rightSort : GroundSort) :
    Local.Async.SyncSubSubsort Subsort Local.observes Local.observes
      (pair direction peer (single nextDirection nextPeer leftLabel [leftSort] .end)
        (single nextDirection nextPeer rightLabel [rightSort] .end))
      (wrappedPair direction peer nextDirection nextPeer leftLabel rightLabel leftSort rightSort) := by
  let left := single nextDirection nextPeer leftLabel [leftSort] .end
  let right := single nextDirection nextPeer rightLabel [rightSort] .end
  let leftWrapped : Endpoint := wrappedSingle nextDirection nextPeer leftLabel leftSort
  let rightWrapped : Endpoint := wrappedSingle nextDirection nextPeer rightLabel rightSort
  have first : Local.observes (pair direction peer left right)
      (.choice direction peer ⟨"L", [.int], left⟩ [⟨"R", [.int], right⟩]) := ⟨_, .branch, rfl⟩
  have last : Local.observes (wrappedPair direction peer nextDirection nextPeer leftLabel rightLabel leftSort rightSort)
      (.choice direction peer ⟨"L", [.int], leftWrapped⟩ [⟨"R", [.int], rightWrapped⟩]) := ⟨_, .unfold .branch, rfl⟩
  apply Local.Async.SyncSubSubsort.of_heads Subsort first last
  cases direction
  · apply Local.Async.SyncSubsortHead.send
    intro alt offered
    rcases List.mem_cons.mp offered with rfl | later
    · exact ⟨_, List.mem_cons_self, rfl, .cons (reflexive _) .nil, single_refines_wrapped _ _ _ _⟩
    · obtain rfl := List.mem_singleton.mp later
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, .cons (reflexive _) .nil, single_refines_wrapped _ _ _ _⟩
  · apply Local.Async.SyncSubsortHead.receive
    intro alt offered
    rcases List.mem_cons.mp offered with rfl | later
    · exact ⟨_, List.mem_cons_self, rfl, .cons (reflexive _) .nil, single_refines_wrapped _ _ _ _⟩
    · obtain rfl := List.mem_singleton.mp later
      exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl, .cons (reflexive _) .nil, single_refines_wrapped _ _ _ _⟩

private def branchProjected (role : Role) : Endpoint :=
  if role = controller then wrappedPair .send worker .send consumer "L" "R" .int .int
  else if role = worker then wrappedPair .receive controller .send consumer "Result" "Result" .int .real
  else wrappedPair .receive controller .receive worker "Result" "Result" .int .real

private theorem branch_projected (role : Role) : Global.projectFull role source = some (branchProjected role) := by
  have all : ∀ role : Role, Global.projectFull role source = some (branchProjected role) := by native_decide
  exact all role

private theorem branch_subtypes (role : Role) :
    AsyncSubSubsort Subsort Local.observes Local.observes (endpoints workerImpl role) (branchProjected role) := by
  have roles : ∀ role : Role, role = controller ∨ role = worker ∨ role = consumer := by decide
  rcases roles role with rfl | rfl | rfl
  · exact (exact_subtype controllerSpec rfl rfl).transport_right Subsort Local.observes_functional Subsort.trans
      (pair_refines_wrapped .send worker .send consumer "L" "R" .int .int)
  · exact worker_refines.transport_right Subsort Local.observes_functional Subsort.trans
      (pair_refines_wrapped .receive controller .send consumer "Result" "Result" .int .real)
  · exact (exact_subtype consumerSpec rfl rfl).transport_right Subsort Local.observes_functional Subsort.trans
      (pair_refines_wrapped .receive controller .receive worker "Result" "Result" .int .real)

private theorem branch_valid (role : Role) : (endpoints workerImpl role).guarded ∧
    (endpoints workerImpl role).distinctLabels ∧ Global.peersDistinct role (endpoints workerImpl role) := by
  have roles : ∀ role : Role, role = controller ∨ role = worker ∨ role = consumer := by decide
  rcases roles role with rfl | rfl | rfl <;>
    refine ⟨by decide, by decide, ?_⟩ <;>
    simp [endpoints, controllerSpec, workerImpl, workerAfter, consumerSpec, controllerBranch,
      consumerResult, pair, single, controller, worker, consumer, Global.peersDistinct, Term.AllGuards, Branches.AllGuards]

private theorem branch_wellFormed : RuntimeWellFormedWith (PayloadSubsort Subsort) protocol := by
  have finite : FiniteRuntime protocol :=
    .ready (.ready (.ready .end .nil) .nil) (.cons (.ready (.ready .end .nil) .nil) .nil)
  exact ⟨wellFormed.guarded, wellFormed.distinct, balancedPlusWith_initial_iff.mpr finite.balancedWith⟩

private def workerWaiting : Program := .recv controller
  (.cons "L" [.int] (fun _ => .stop) (.cons "R" [.int] (fun _ => .stop) .nil))

private def branchingPrograms (role : Role) : Program :=
  if role = controller then .send worker (intMessage "R" 0) (.send consumer (intMessage "R" 0) .stop)
  else if role = worker then .send consumer resultMessage workerWaiting
  else .recv controller (.cons "L" [.int] (fun _ => .recv worker (.cons "Result" [.int] (fun _ => .stop) .nil))
    (.cons "R" [.int] (fun _ => realReceiver) .nil))

private theorem branchingPrograms_typed (role : Role) : Typed (branchingPrograms role) (endpoints workerImpl role) := by
  have roles : ∀ role : Role, role = controller ∨ role = worker ∨ role = consumer := by decide
  rcases roles role with rfl | rfl | rfl
  · exact .send (.there .here) (.send .here .stop)
  · exact .send .here (.recv (.cons (fun _ => .stop) (.cons (fun _ => .stop) .nil)))
  · exact .recv (.cons (fun _ => .recv (.cons (fun _ => .stop) .nil))
      (.cons (fun _ => .recv (.cons (fun _ => .cond .stop .stop) .nil)) .nil))

private theorem branching_topDown : TopDownTypedWith Subsort (Mpst.Process.Configuration.initial branchingPrograms) before protocol :=
  TopDownTypedWith.initial_of_projections reflexive Subsort.trans branch_wellFormed branch_projected
    branch_subtypes branch_valid branchingPrograms_typed

/-- The branch-dependent payload example is live at process level, with
an anticipated integer send and a consumer that can accept a rational. -/
example : ProcessLiveWith coerce (Mpst.Process.Configuration.initial branchingPrograms) :=
  branching_topDown.process_live reflexive Subsort.trans coerce

private def afterBranchSend : Network :=
  ⟨fun role => if role = worker then workerWaiting else branchingPrograms role,
    fun channel => if channel = (resultWire .send).channel then [resultMessage] else []⟩

private theorem branch_early_send : Mpst.Process.Configuration.stepWith coerce (resultWire .send)
    (Mpst.Process.Configuration.initial branchingPrograms) afterBranchSend := by
  refine ⟨⟨resultMessage, .send, .send⟩, ?_, ?_⟩
  · intro role idle
    change role ≠ worker at idle
    simp [afterBranchSend, Mpst.Process.Configuration.initial, idle]
  · constructor
    · simp [afterBranchSend, resultWire, Cfsm.emptyQueues, Mpst.Process.Configuration.initial]
    · intro channel different
      simp [afterBranchSend, Mpst.Process.Configuration.initial, Cfsm.emptyQueues, different]

/-- The general subject reduction theorem matches the worker's anticipated
send while the controller's branch remains unresolved. -/
example : ∃ residual target action globalEvent,
    ContextStep Subsort Local.observes action sourceContext (TypingContext.ofConfiguration residual) ∧
    eraseEventPayloads action = (resultWire .send).erasePayloads ∧
    GlobalFifoStep Subsort globalEvent protocol target ∧ EventSubtype Subsort action globalEvent ∧
    TopDownTypedWith Subsort afterBranchSend residual target := by
  obtain ⟨residual, target, action, globalEvent, step, same, _, globalStep, compared, preserved⟩ :=
    branching_topDown.subject_reduction reflexive Subsort.trans branch_early_send
  exact ⟨residual, target, action, globalEvent, step, same, globalStep, compared, preserved⟩

/-- The proposed variance-aware global transition gives a concrete process
communication and a residual top-down typing derivation. -/
example : ∃ event next residual target action globalEvent,
    Mpst.Process.Configuration.stepWith coerce event (Mpst.Process.Configuration.initial branchingPrograms) next ∧
    ContextStep Subsort Local.observes action sourceContext (TypingContext.ofConfiguration residual) ∧
    eraseEventPayloads action = event.erasePayloads ∧
    GlobalFifoStep Subsort globalEvent protocol target ∧ EventSubtype Subsort action globalEvent ∧
    TopDownTypedWith Subsort next residual target := by
  have proposed : GlobalFifoStep Subsort early protocol afterEarlySend := by simpa [early, GlobalFifoStep] using variance_step
  obtain ⟨event, next, residual, target, action, globalEvent, moved, step, same, _, globalStep, compared, preserved⟩ :=
    branching_topDown.session_fidelity reflexive Subsort.trans coerce proposed
  exact ⟨event, next, residual, target, action, globalEvent, moved, step, same, globalStep, compared, preserved⟩

end Processes

end Mpst.Examples.AsyncAssociation.PayloadBranching
