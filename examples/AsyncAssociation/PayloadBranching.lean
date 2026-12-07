import Mpst.Scoped.AsyncAssociation
import Mpst.Scoped.AsyncAssociationOutputContext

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
  | send _ => exact (different rfl).elim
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
  | send entry =>
    cases entry with
    | here => rfl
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
    (sender : role ≠ channel.sender) (receiver : role ≠ channel.receiver)
    (inactive : hasActingParticipant role (ready channel label sorts next) = false → Local.observes localType .end)
    (child : Projects Local.observes role next [] localType)
    (singleton : Local.FullMerge Local.observes [localType] localType) :
    Projects Local.observes role (ready channel label sorts next) [] localType :=
  Projects.of_head inactive (fun _ => rfl) .branch
    (.readyHidden sender receiver (.cons child .nil) singleton)

private theorem controller_projects : Projects Local.observes controller protocol [] controllerSpec := by
  have subbranch (tag : String) (sort : GroundSort) :
      Projects Local.observes controller (branch tag sort) [] (controllerBranch tag) :=
    single_active (.readySend rfl) rfl
      (single_hidden (by decide) (by decide) (fun _ => end_observed)
        (.terminated end_observed) (merge_singleton _ rfl rfl))
  exact Projects.of_head (fun impossible => nomatch impossible) (fun _ => rfl) .branch
    (.readyActive (.readySend rfl) ⟨_, .branch, rfl⟩ (.refl _)
      (.cons (subbranch "L" .int) (.cons (subbranch "R" .real) .nil)))

private theorem worker_projects : Projects Local.observes worker protocol [] workerSpec := by
  have subbranch (tag : String) (sort : GroundSort) :
      Projects Local.observes worker (branch tag sort) [] (workerBranch sort) :=
    single_hidden (by decide) (by decide) (fun impossible => nomatch impossible)
      (single_active (.readySend rfl) rfl (.terminated end_observed)) (merge_singleton _ rfl rfl)
  exact Projects.of_head (fun impossible => nomatch impossible) (fun _ => rfl) .branch
    (.readyActive (.readyReceive rfl) ⟨_, .branch, rfl⟩ (.refl _)
      (.cons (subbranch "L" .int) (.cons (subbranch "R" .real) .nil)))

private def consumerOffer (tag : String) (sort : GroundSort) : Alternative String GroundSort Endpoint :=
  ⟨tag, [.int], consumerResult sort⟩

private theorem consumer_merged :
    Local.FullMerge Local.observes [consumerBranch "L" .int, consumerBranch "R" .real] consumerSpec := by
  let lhs := consumerOffer "L" .int
  let rhs := consumerOffer "R" .real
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
      have unequal : consumerBranch "R" .real ≠ consumerBranch "L" .int := by decide
      simp only [seen, unequal, ite_false]
      exact ⟨_, .branch, rfl⟩
  · change Local.MergeHeads _ [.choice .receive controller lhs [], .choice .receive controller rhs []]
      (.choice .receive controller lhs [rhs])
    refine ⟨by decide, ?_, ?_, ?_, ?_⟩
    · intro head listed
      rcases List.mem_cons.mp listed with rfl | other
      · exact ⟨lhs, [], rfl, by decide⟩
      · obtain rfl := List.mem_singleton.mp other
        exact ⟨rhs, [], rfl, by decide⟩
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
      · refine ⟨by decide, ?_, merge_singleton (consumerResult .int) rfl rfl⟩
        intro source shared
        have same : source = lhs := List.mem_singleton.mp shared
        exact congrArg Alternative.sorts same
      · obtain rfl := List.mem_singleton.mp other
        refine ⟨by decide, ?_, merge_singleton (consumerResult .real) rfl rfl⟩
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
      (.cons (subbranch "L" .int) (.cons (subbranch "R" .real) .nil)) consumer_merged)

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

end Mpst.Examples.AsyncAssociation.PayloadBranching
