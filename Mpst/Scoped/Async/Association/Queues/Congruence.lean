import Mpst.Scoped.Async.Association.Variance.Subsort

namespace Mpst.Scoped.Async.Association

variable {Role Message : Type} {n : Nat}

/-- A sender queue can commute adjacent messages to distinct recipients.
The recipient's own message order is preserved. -/
inductive QueueCongruent : List (Role × Message) → List (Role × Message) → Prop where
  | refl : QueueCongruent queue queue
  | cons : QueueCongruent before after → QueueCongruent (first :: before) (first :: after)
  | swap : first.1 ≠ second.1 → QueueCongruent (first :: second :: rest) (second :: first :: rest)
  | trans : QueueCongruent first middle → QueueCongruent middle last → QueueCongruent first last

theorem QueueCongruent.symm {first last : List (Role × Message)}
    (same : QueueCongruent first last) : QueueCongruent last first := by
  induction same with
  | refl => exact .refl
  | cons _ ih => exact .cons ih
  | swap different => exact .swap (Ne.symm different)
  | trans _ _ ihLeft ihRight => exact ihRight.trans ihLeft

/-- Mapping messages preserves the permitted commutations. -/
theorem QueueCongruent.map {Target : Type} (f : Message → Target)
    {first last : List (Role × Message)} (same : QueueCongruent first last) :
    QueueCongruent (first.map fun entry => (entry.1, f entry.2))
      (last.map fun entry => (entry.1, f entry.2)) := by
  induction same with
  | refl => exact .refl
  | cons _ ih => exact .cons ih
  | swap different => exact .swap different
  | trans _ _ left right => exact left.trans right

theorem QueueCongruent.length_eq {first last : List (Role × Message)}
    (same : QueueCongruent first last) : first.length = last.length := by
  induction same with
  | refl | swap => rfl
  | cons _ ih => simp [ih]
  | trans _ _ first last => exact first.trans last

theorem QueueCongruent.eq_nil {first last : List (Role × Message)}
    (same : QueueCongruent first last) (empty : last = []) : first = [] :=
  List.length_eq_zero_iff.mp (same.length_eq.trans (by simp [empty]))

/-- Read the FIFO addressed to one recipient in a sender queue. -/
def messagesFor [DecidableEq Role] (recipient : Role) (queue : List (Role × Message)) : List Message :=
  queue.filterMap fun entry => if entry.1 = recipient then some entry.2 else none

theorem QueueCongruent.messagesFor_eq [DecidableEq Role] {first last : List (Role × Message)}
    (same : QueueCongruent first last) (recipient : Role) :
    messagesFor recipient first = messagesFor recipient last := by
  induction same with
  | refl => rfl
  | cons _ ih => simp only [messagesFor, List.filterMap_cons] at ih ⊢; rw [ih]
  | @swap first second rest different =>
    by_cases atFirst : first.1 = recipient
    · have away : second.1 ≠ recipient := fun atSecond => different (atFirst.trans atSecond.symm)
      simp [messagesFor, atFirst, away]
    · by_cases atSecond : second.1 = recipient <;> simp [messagesFor, atFirst, atSecond]
  | trans _ _ ihLeft ihRight => exact ihLeft.trans ihRight

private theorem commute_to_front {earlier suffix : List (Role × Message)} {entry : Role × Message}
    (different : ∀ other ∈ earlier, other.1 ≠ entry.1) :
    QueueCongruent (earlier ++ entry :: suffix) (entry :: (earlier ++ suffix)) := by
  induction earlier with
  | nil => exact .refl
  | cons first rest ih =>
    apply QueueCongruent.trans (.cons (ih (fun other member => different other (List.mem_cons_of_mem _ member))))
    exact .swap (different first List.mem_cons_self)

theorem QueueCongruent.snoc {first last : List (Role × Message)}
    (same : QueueCongruent first last) (entry : Role × Message) :
    QueueCongruent (first ++ [entry]) (last ++ [entry]) := by
  induction same with
  | refl => exact .refl
  | cons _ ih => exact .cons ih
  | swap different => exact .swap different
  | trans _ _ left right => exact .trans left right

/-- Appending on an empty recipient FIFO commutes the message past every
entry already held in the sender queue. -/
theorem append_eq_cons_of_empty_fifo [DecidableEq Role] {queue : List (Role × Message)}
    {entry : Role × Message} (empty : messagesFor entry.1 queue = []) :
    QueueCongruent (queue ++ [entry]) (entry :: queue) := by
  simpa using commute_to_front (earlier := queue) (entry := entry) (suffix := []) (by
    intro other present equal
    have found : other.2 ∈ messagesFor entry.1 queue :=
      List.mem_filterMap.mpr ⟨other, present, by simp [equal]⟩
    simp [empty] at found)

/-- The family of recipient FIFOs characterizes sender queues modulo
commutation. This lets association use the existing CFSM queues. -/
theorem queueCongruent_iff_messagesFor_eq [DecidableEq Role] (first last : List (Role × Message)) :
    QueueCongruent first last ↔ ∀ recipient, messagesFor recipient first = messagesFor recipient last := by
  refine ⟨QueueCongruent.messagesFor_eq, ?_⟩
  intro equal
  induction first generalizing last with
  | nil =>
    cases last with
    | nil => exact .refl
    | cons first rest => have impossible := equal first.1; simp [messagesFor] at impossible
  | cons first rest ih =>
    have starts : messagesFor first.1 last = first.2 :: messagesFor first.1 rest := by
      rw [← equal first.1]
      simp [messagesFor]
    obtain ⟨earlier, entry, suffix, rfl, invisible, selected, _⟩ := List.filterMap_eq_cons_iff.mp starts
    have onPeer : entry.1 = first.1 := by
      by_cases here : entry.1 = first.1
      · exact here
      · simp [here] at selected
    have message : entry.2 = first.2 := by simpa [onPeer] using selected
    have same : entry = first := Prod.ext onPeer message
    subst entry
    have away : ∀ other ∈ earlier, other.1 ≠ first.1 := by
      intro other member here
      simpa [here] using invisible other member
    have commutes := commute_to_front (suffix := suffix) away
    apply QueueCongruent.trans (.cons (ih (last := earlier ++ suffix) ?_)) commutes.symm
    intro recipient
    have remaining := (equal recipient).trans (commutes.messagesFor_eq recipient)
    by_cases on : first.1 = recipient
    · simpa [messagesFor, on] using remaining
    · simpa [messagesFor, on] using remaining

/-- Remove the oldest message addressed to a recipient. -/
def dequeueFor [DecidableEq Role] (recipient : Role) (queue : List (Role × Message)) : List (Role × Message) :=
  queue.eraseP (fun entry => decide (entry.1 = recipient))

@[simp] theorem dequeueFor_here [DecidableEq Role] (recipient : Role) (message : Message)
    (queue : List (Role × Message)) :
    dequeueFor recipient ((recipient, message) :: queue) = queue := by
  simp [dequeueFor]

theorem dequeueFor_other [DecidableEq Role] {recipient : Role} {first : Role × Message}
    (other : first.1 ≠ recipient) (queue : List (Role × Message)) :
    dequeueFor recipient (first :: queue) = first :: dequeueFor recipient queue := by
  simp [dequeueFor, other]

theorem messagesFor_dequeueFor [DecidableEq Role] (recipient peer : Role) (queue : List (Role × Message)) :
    messagesFor peer (dequeueFor recipient queue) =
      if peer = recipient then (messagesFor peer queue).tail else messagesFor peer queue := by
  induction queue with
  | nil => simp [dequeueFor, messagesFor]
  | cons first rest ih =>
    by_cases selected : first.1 = recipient
    · have removes : dequeueFor recipient (first :: rest) = rest := by
        rw [dequeueFor]
        exact List.eraseP_cons_of_pos (p := fun entry : Role × Message => decide (entry.1 = recipient))
          (decide_eq_true selected)
      rw [removes]
      by_cases same : peer = recipient
      · subst peer; simp [messagesFor, selected]
      · have different : first.1 ≠ peer := fun h => same (h.symm.trans selected)
        simp [messagesFor, different, same]
    · rw [dequeueFor_other selected]
      by_cases same : peer = recipient
      · subst peer
        simpa only [messagesFor, List.filterMap_cons, selected, ite_false, List.append_nil] using ih
      · by_cases visible : first.1 = peer <;> simp [messagesFor, visible, same] at ih ⊢ <;> exact ih

theorem QueueCongruent.dequeueFor [DecidableEq Role] {first last : List (Role × Message)}
    (same : QueueCongruent first last) (recipient : Role) :
    QueueCongruent (Association.dequeueFor recipient first) (Association.dequeueFor recipient last) := by
  apply (queueCongruent_iff_messagesFor_eq _ _).mpr
  intro peer
  simp only [messagesFor_dequeueFor, same.messagesFor_eq peer]

/-- The paper's context has one queue of tagged messages per sender. -/
abbrev SenderQueues (n : Nat) (Message : Type) := Fin n → List (Fin n × Message)

def SenderQueues.fifos (queues : SenderQueues n Message) : Cfsm.Queues n Message :=
  fun channel => messagesFor channel.receiver (queues channel.sender)

/-- Map message payloads and keep their recipient tags. -/
def SenderQueues.map {Target : Type} (f : Message → Target) (queues : SenderQueues n Message) :
    SenderQueues n Target :=
  fun sender => (queues sender).map fun entry => (entry.1, f entry.2)

theorem messagesFor_map {Target : Type} [DecidableEq Role] (f : Message → Target) (recipient : Role)
    (queue : List (Role × Message)) :
    messagesFor recipient (queue.map fun entry => (entry.1, f entry.2)) = (messagesFor recipient queue).map f := by
  induction queue with
  | nil => rfl
  | cons entry rest ih =>
    by_cases same : entry.1 = recipient <;> simp [messagesFor, same] at ih ⊢ <;> rw [ih]

theorem SenderQueues.fifos_map {Target : Type} (f : Message → Target) (queues : SenderQueues n Message)
    (channel : Cfsm.Channel n) :
    (queues.map f).fifos channel = (queues.fifos channel).map f :=
  messagesFor_map f channel.receiver (queues channel.sender)

/-- Sender queues contain messages to other participants. -/
def SenderQueues.Valid (queues : SenderQueues n Message) : Prop :=
  ∀ sender, messagesFor sender (queues sender) = []

/-- Equality of the existing per-channel representation exactly captures
pointwise congruence of valid sender queues. -/
theorem SenderQueues.fifos_eq_iff {first last : SenderQueues n Message}
    (leftValid : first.Valid) (rightValid : last.Valid) :
    first.fifos = last.fifos ↔ ∀ sender, QueueCongruent (first sender) (last sender) := by
  constructor
  · intro equal sender
    apply (queueCongruent_iff_messagesFor_eq _ _).mpr
    intro receiver
    by_cases self : receiver = sender
    · subst receiver
      exact (leftValid sender).trans (rightValid sender).symm
    · exact congrFun equal ⟨sender, receiver, Ne.symm self⟩
  · intro same
    funext channel
    exact (same channel.sender).messagesFor_eq channel.receiver

private def tagQueue (queues : Cfsm.Queues n Message) (sender receiver : Fin n) :
    List (Fin n × Message) :=
  if distinct : sender ≠ receiver then (queues ⟨sender, receiver, distinct⟩).map (receiver, ·) else []

private theorem messagesFor_tagQueue (queues : Cfsm.Queues n Message) (sender receiver peer : Fin n) :
    messagesFor peer (tagQueue queues sender receiver) =
      if h : sender ≠ peer ∧ receiver = peer then queues ⟨sender, peer, h.1⟩ else [] := by
  by_cases received : receiver = peer
  · subst receiver
    by_cases away : sender ≠ peer
    · simp [tagQueue, messagesFor, away, List.filterMap_map, Function.comp_def]
    · simp [tagQueue, messagesFor, away]
  · by_cases away : sender ≠ receiver
    · simp [tagQueue, messagesFor, away, received, List.filterMap_map, Function.comp_def]
    · simp [tagQueue, messagesFor, away, received]

private theorem messagesFor_flatMap_tagQueue (queues : Cfsm.Queues n Message)
    (sender receiver : Fin n) {recipients : List (Fin n)} (unique : recipients.Nodup) :
    messagesFor receiver (recipients.flatMap (tagQueue queues sender)) =
      if h : sender ≠ receiver ∧ receiver ∈ recipients then queues ⟨sender, receiver, h.1⟩ else [] := by
  induction recipients with
  | nil => simp [messagesFor]
  | cons first rest ih =>
    obtain ⟨fresh, restUnique⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons]
    simp only [messagesFor, List.filterMap_append]
    change messagesFor receiver (tagQueue queues sender first) ++
      messagesFor receiver (rest.flatMap (tagQueue queues sender)) = _
    rw [messagesFor_tagQueue, ih restUnique]
    by_cases here : first = receiver
    · subst first
      by_cases distinct : sender ≠ receiver <;> simp [fresh, distinct]
    · simp [here, Ne.symm here]

/-- Choose a sender queue by listing the recipient FIFOs in role order. -/
def SenderQueues.ofFifos (queues : Cfsm.Queues n Message) : SenderQueues n Message :=
  fun sender => (List.finRange n).flatMap (tagQueue queues sender)

theorem SenderQueues.ofFifos_map {Message Result : Type} (f : Message → Result)
    (queues : Cfsm.Queues n Message) :
    SenderQueues.ofFifos (fun channel => (queues channel).map f) = (SenderQueues.ofFifos queues).map f := by
  funext role
  unfold SenderQueues.ofFifos SenderQueues.map
  rw [List.map_flatMap]
  apply congrArg (List.flatMap · (List.finRange n))
  funext receiver
  change (if h : role ≠ receiver then ((queues ⟨role, receiver, h⟩).map f).map (receiver, ·) else []) =
    (if h : role ≠ receiver then (queues ⟨role, receiver, h⟩).map (receiver, ·) else []).map
      (fun message => (message.1, f message.2))
  by_cases distinct : role ≠ receiver <;> simp [distinct, List.map_map, Function.comp_def]

theorem SenderQueues.ofFifos_valid (queues : Cfsm.Queues n Message) : (ofFifos queues).Valid := by
  intro sender
  rw [ofFifos, messagesFor_flatMap_tagQueue queues sender sender (List.nodup_finRange n)]
  simp

@[simp] theorem SenderQueues.fifos_ofFifos (queues : Cfsm.Queues n Message) : (ofFifos queues).fifos = queues := by
  funext channel
  rw [fifos, ofFifos, messagesFor_flatMap_tagQueue queues channel.sender channel.receiver (List.nodup_finRange n)]
  simp [channel.distinct]

private def insertMessage (append : Bool) (event : Cfsm.Event n Message)
    (queues : SenderQueues n Message) : SenderQueues n Message :=
  fun sender =>
    if sender = event.channel.sender then
      if append then queues sender ++ [(event.channel.receiver, event.message)]
      else (event.channel.receiver, event.message) :: queues sender
    else queues sender

private theorem insertMessage_valid (append : Bool) (event : Cfsm.Event n Message)
    {queues : SenderQueues n Message} (valid : queues.Valid) :
    (insertMessage append event queues).Valid := by
  intro sender
  by_cases active : sender = event.channel.sender
  · subst sender
    cases append <;>
      simp only [insertMessage, ↓reduceIte, Bool.false_eq_true, messagesFor,
        List.filterMap_cons, List.filterMap_append, Ne.symm event.channel.distinct,
        List.filterMap_nil, List.append_nil] <;> exact valid event.channel.sender
  · simpa [insertMessage, active] using valid sender

private theorem insertMessage_fifos (append : Bool) (event : Cfsm.Event n Message)
    (queues : SenderQueues n Message) (channel : Cfsm.Channel n) :
    (insertMessage append event queues).fifos channel =
      if channel = event.channel then
        if append then queues.fifos channel ++ [event.message] else event.message :: queues.fifos channel
      else queues.fifos channel := by
  by_cases same : channel = event.channel
  · subst channel
    cases append <;> simp [insertMessage, SenderQueues.fifos, messagesFor]
  · by_cases sender : channel.sender = event.channel.sender
    · have receiver : event.channel.receiver ≠ channel.receiver := by
        intro equal
        apply same
        have channel_eq {left right : Cfsm.Channel n} (s : left.sender = right.sender)
            (r : left.receiver = right.receiver) : left = right := by
          cases left
          cases right
          exact Cfsm.Channel.mk.injEq .. ▸ ⟨s, r⟩
        exact channel_eq sender equal.symm
      cases append <;> simp [insertMessage, SenderQueues.fifos, sender, same, receiver, messagesFor]
    · simp [insertMessage, SenderQueues.fifos, sender, same]

/-- A send appends to the sender's queue. A receive takes a matching entry
from its head after commuting past messages for other recipients. -/
def SenderQueues.step (event : Cfsm.Event n Message) (before after : SenderQueues n Message) : Prop :=
  match event.direction with
  | .send => ∀ sender, QueueCongruent (after sender) (insertMessage true event before sender)
  | .receive => ∀ sender, QueueCongruent (before sender) (insertMessage false event after sender)

/-- A message map transports sender-queue steps, including their
commutations across distinct recipients. -/
theorem SenderQueues.step_map {Target : Type} (f : Message → Target) {event : Cfsm.Event n Message}
    {before after : SenderQueues n Message} (moved : SenderQueues.step event before after) :
    SenderQueues.step (⟨event.direction, event.channel, f event.message⟩ : Cfsm.Event n Target)
      (before.map f) (after.map f) := by
  cases direction : event.direction <;> simp only [SenderQueues.step, direction] at moved ⊢
  all_goals
    intro sender
    have same := (moved sender).map f
    by_cases active : sender = event.channel.sender <;>
      simpa [SenderQueues.map, direction, insertMessage, active] using same

/-- Permuting messages for distinct recipients preserves a sender-queue step. -/
theorem SenderQueues.step_congr {event : Cfsm.Event n Message}
    {before after source target : SenderQueues n Message}
    (moved : SenderQueues.step event before after)
    (first : ∀ sender, QueueCongruent (before sender) (source sender))
    (last : ∀ sender, QueueCongruent (after sender) (target sender)) :
    SenderQueues.step event source target := by
  have insert_congr (append : Bool) {left right : SenderQueues n Message} (sender : Fin n)
      (congruent : QueueCongruent (left sender) (right sender)) :
      QueueCongruent (insertMessage append event left sender) (insertMessage append event right sender) := by
    by_cases active : sender = event.channel.sender
    · cases append
      · simpa [insertMessage, active] using QueueCongruent.cons congruent
      · simpa [insertMessage, active] using congruent.snoc (event.channel.receiver, event.message)
    · simpa [insertMessage, active] using congruent
  cases direction : event.direction
  · rw [SenderQueues.step, direction] at moved ⊢
    intro sender
    exact (last sender).symm.trans ((moved sender).trans (insert_congr true sender (first sender)))
  · rw [SenderQueues.step, direction] at moved ⊢
    intro sender
    exact (first sender).symm.trans ((moved sender).trans (insert_congr false sender (last sender)))

theorem SenderQueues.step_to_fifos {event : Cfsm.Event n Message} {before after : SenderQueues n Message}
    (moved : SenderQueues.step event before after) : Cfsm.QueueStep event before.fifos after.fifos := by
  cases direction : event.direction with
  | send =>
    simp only [SenderQueues.step, direction] at moved
    have agrees (channel : Cfsm.Channel n) :
        after.fifos channel = (insertMessage true event before).fifos channel :=
      (moved channel.sender).messagesFor_eq channel.receiver
    constructor
    · simpa [direction, insertMessage_fifos] using agrees event.channel
    · intro channel different
      simpa [insertMessage_fifos, different] using agrees channel
  | receive =>
    simp only [SenderQueues.step, direction] at moved
    have agrees (channel : Cfsm.Channel n) :
        before.fifos channel = (insertMessage false event after).fifos channel :=
      (moved channel.sender).messagesFor_eq channel.receiver
    constructor
    · simpa [direction, insertMessage_fifos] using agrees event.channel
    · intro channel different
      simpa [insertMessage_fifos, different] using (agrees channel).symm

theorem SenderQueues.receive_dequeueFor {event : Cfsm.Event n Message} {before after : SenderQueues n Message}
    (moved : SenderQueues.step event before after) (receives : event.direction = .receive) (role : Fin n) :
    QueueCongruent (after role)
      (if role = event.channel.sender then dequeueFor event.channel.receiver (before role) else before role) := by
  simp only [SenderQueues.step, receives] at moved
  by_cases sender : role = event.channel.sender
  · simpa [insertMessage, sender] using ((moved role).dequeueFor event.channel.receiver).symm
  · simpa [insertMessage, sender] using (moved role).symm

theorem SenderQueues.send_append {event : Cfsm.Event n Message} {before after : SenderQueues n Message}
    (moved : SenderQueues.step event before after) (sends : event.direction = .send) (role : Fin n) :
    QueueCongruent (after role)
      (if role = event.channel.sender then before role ++ [(event.channel.receiver, event.message)]
        else before role) := by
  simp [SenderQueues.step, sends, insertMessage] at moved
  exact moved role

/-- Appending an outgoing message constructs a sender-queue transition. -/
theorem SenderQueues.send_to_append {event : Cfsm.Event n Message} (sending : event.direction = .send)
    (before : SenderQueues n Message) :
    SenderQueues.step event before (fun sender =>
      if sender = event.channel.sender then before sender ++ [(event.channel.receiver, event.message)]
      else before sender) := by
  rw [SenderQueues.step, sending]
  exact fun _ => .refl

/-- Dequeueing the available FIFO head constructs a sender-queue transition,
commuting past any earlier messages for other peers. -/
theorem SenderQueues.receive_to_dequeue {event : Cfsm.Event n Message}
    (receiving : event.direction = .receive) {before : SenderQueues n Message} {rest : List Message}
    (available : before.fifos event.channel = event.message :: rest) :
    SenderQueues.step event before (fun sender =>
      if sender = event.channel.sender then dequeueFor event.channel.receiver (before sender)
      else before sender) := by
  rw [SenderQueues.step, receiving]
  intro sender
  by_cases active : sender = event.channel.sender
  · subst sender
    simp only [insertMessage, ↓reduceIte, Bool.false_eq_true]
    apply (queueCongruent_iff_messagesFor_eq _ _).mpr
    intro peer
    let remaining := dequeueFor event.channel.receiver (before event.channel.sender)
    have unfoldHead : messagesFor peer ((event.channel.receiver, event.message) :: remaining) =
        if event.channel.receiver = peer then event.message :: messagesFor peer remaining
        else messagesFor peer remaining := by
      by_cases equal : event.channel.receiver = peer <;> simp [messagesFor, equal]
    rw [unfoldHead]
    dsimp only [remaining]
    rw [messagesFor_dequeueFor]
    by_cases same : peer = event.channel.receiver
    · subst peer
      change messagesFor event.channel.receiver (before event.channel.sender) = _ at available
      simp [available]
    · simp [same, Ne.symm same]
  · simp only [insertMessage, active, ite_false]
    exact .refl

/-- The sender-queue transitions modulo commutation are exactly the
existing channel FIFO transitions. -/
theorem SenderQueues.step_iff_fifo_step (event : Cfsm.Event n Message) {before after : SenderQueues n Message}
    (beforeValid : before.Valid) (afterValid : after.Valid) :
    SenderQueues.step event before after ↔ Cfsm.QueueStep event before.fifos after.fifos := by
  refine ⟨step_to_fifos, ?_⟩
  cases direction : event.direction with
  | send =>
    simp only [SenderQueues.step, direction, Cfsm.QueueStep]
    rw [← fifos_eq_iff afterValid (insertMessage_valid true event beforeValid), funext_iff]
    rintro ⟨on, off⟩ channel
    by_cases same : channel = event.channel
    · subst channel
      simpa [insertMessage_fifos] using on
    · simpa [insertMessage_fifos, same] using off channel same
  | receive =>
    simp only [SenderQueues.step, direction, Cfsm.QueueStep]
    rw [← fifos_eq_iff beforeValid (insertMessage_valid false event afterValid), funext_iff]
    rintro ⟨on, off⟩ channel
    by_cases same : channel = event.channel
    · subst channel
      simpa [insertMessage_fifos] using on
    · simpa [insertMessage_fifos, same] using (off channel same).symm

section PayloadSubsorting

variable {Label SortName : Type} (subsort : SortName → SortName → Prop)

local notation "Msg" => Label × List SortName

/-- Covariant comparison of one sender's queue modulo commutation.
Corresponding messages keep their recipient and label. -/
def SenderQueueSubtype (first last : List (Fin n × Msg)) : Prop :=
  ∃ left right, QueueCongruent first left ∧ QueueCongruent last right ∧
    ListRelated (fun a b => a.1 = b.1 ∧ MessageSubsort subsort a.2 b.2) left right

theorem SenderQueueSubtype.refl (reflexive : ∀ sort, subsort sort sort) (queue : List (Fin n × Msg)) :
    SenderQueueSubtype subsort queue queue :=
  ⟨queue, queue, .refl, .refl, ListRelated.refl (fun _ => ⟨rfl, rfl, ListRelated.refl reflexive _⟩) queue⟩

theorem senderQueueSubtype_eq_iff {first last : List (Fin n × Msg)} :
    SenderQueueSubtype Eq first last ↔ QueueCongruent first last := by
  constructor
  · rintro ⟨left, right, firstCong, lastCong, compared⟩
    have same : left = right := ListRelated.eq_iff.mp (compared.mono (fun matched =>
      Prod.ext matched.1 (Prod.ext matched.2.1 (ListRelated.eq_iff.mp matched.2.2))))
    exact firstCong.trans (same.symm ▸ lastCong.symm)
  · intro congruent
    exact ⟨last, last, congruent, .refl, ListRelated.refl (fun _ =>
      ⟨rfl, rfl, ListRelated.refl (fun _ => rfl) _⟩) last⟩

theorem SenderQueueSubtype.eq_nil {first : List (Fin n × Msg)}
    (compared : SenderQueueSubtype subsort first []) : first = [] := by
  obtain ⟨left, right, leftCong, rightCong, aligned⟩ := compared
  obtain rfl := rightCong.symm.eq_nil rfl
  cases aligned
  exact leftCong.eq_nil rfl

theorem SenderQueueSubtype.congr {first last first' last' : List (Fin n × Msg)}
    (compared : SenderQueueSubtype subsort first last)
    (firstSame : QueueCongruent first' first) (lastSame : QueueCongruent last' last) :
    SenderQueueSubtype subsort first' last' := by
  obtain ⟨left, right, leftCong, rightCong, aligned⟩ := compared
  exact ⟨left, right, firstSame.trans leftCong, lastSame.trans rightCong, aligned⟩

theorem SenderQueueSubtype.snoc {first last : List (Fin n × Msg)}
    (compared : SenderQueueSubtype subsort first last) (entry : Fin n × Msg)
    (reflexive : ∀ sort, subsort sort sort) :
    SenderQueueSubtype subsort (first ++ [entry]) (last ++ [entry]) := by
  obtain ⟨left, right, leftCong, rightCong, aligned⟩ := compared
  exact ⟨_, _, leftCong.snoc entry, rightCong.snoc entry,
    aligned.append (.cons ⟨rfl, rfl, ListRelated.refl reflexive _⟩ .nil)⟩

/-- Both queues retain their covariance relation after consuming the head
on the same recipient FIFO. -/
theorem SenderQueueSubtype.dequeueFor {first last : List (Fin n × Msg)}
    (compared : SenderQueueSubtype subsort first last) (recipient : Fin n) :
    SenderQueueSubtype subsort (Association.dequeueFor recipient first) (Association.dequeueFor recipient last) := by
  obtain ⟨left, right, leftCong, rightCong, aligned⟩ := compared
  refine ⟨_, _, leftCong.dequeueFor recipient, rightCong.dequeueFor recipient, ?_⟩
  clear leftCong rightCong
  induction aligned with
  | nil => exact .nil
  | @cons a b left right related rest ih =>
    have same := related.1
    by_cases selected : a.1 = recipient
    · have selected' : b.1 = recipient := same.symm.trans selected
      simpa [Association.dequeueFor, selected, selected'] using rest
    · have selected' : b.1 ≠ recipient := fun present => selected (same.trans present)
      rw [Association.dequeueFor_other selected, Association.dequeueFor_other selected']
      exact .cons related ih

/-- The sender queues of a context compare pointwise. -/
def SenderQueues.Subtype (first last : SenderQueues n Msg) : Prop :=
  ∀ sender, SenderQueueSubtype subsort (first sender) (last sender)

private theorem related_messagesFor {first last : List (Fin n × Msg)}
    (matched : ListRelated (fun a b => a.1 = b.1 ∧ MessageSubsort subsort a.2 b.2) first last)
    (recipient : Fin n) :
    ListRelated (MessageSubsort subsort) (messagesFor recipient first) (messagesFor recipient last) := by
  induction matched with
  | nil => exact .nil
  | @cons first last left right heads _ ih =>
    by_cases seen : last.1 = recipient
    · simpa [messagesFor, heads.1, seen] using ListRelated.cons heads.2 ih
    · simpa [messagesFor, heads.1, seen] using ih

theorem SenderQueueSubtype.messagesFor {first last : List (Fin n × Msg)}
    (compared : SenderQueueSubtype subsort first last) (recipient : Fin n) :
    ListRelated (MessageSubsort subsort) (Association.messagesFor recipient first) (Association.messagesFor recipient last) := by
  obtain ⟨left, right, leftCong, rightCong, matched⟩ := compared
  rw [leftCong.messagesFor_eq recipient, rightCong.messagesFor_eq recipient]
  exact related_messagesFor subsort matched recipient

private theorem related_tagQueues {first last : Cfsm.Queues n Msg}
    (matched : QueueSubtype subsort first last) (sender : Fin n) (recipients : List (Fin n)) :
    ListRelated (fun a b => a.1 = b.1 ∧ MessageSubsort subsort a.2 b.2)
      (recipients.flatMap (tagQueue first sender)) (recipients.flatMap (tagQueue last sender)) := by
  induction recipients with
  | nil => exact .nil
  | cons receiver rest ih =>
    rw [List.flatMap_cons, List.flatMap_cons]
    apply ListRelated.append _ ih
    by_cases different : sender ≠ receiver
    · simpa only [tagQueue, dite_eq_left different] using
        (matched ⟨sender, receiver, different⟩).map (receiver, ·) (fun pair => ⟨rfl, pair⟩)
    · rw [tagQueue, tagQueue, dite_eq_right different, dite_eq_right different]
      exact .nil

/-- Comparing sender queues modulo commutation is equivalent to comparing
the existing recipient FIFOs independently. -/
theorem SenderQueues.subtype_iff_fifo_subtype {first last : SenderQueues n Msg}
    (firstValid : first.Valid) (lastValid : last.Valid) :
    SenderQueues.Subtype subsort first last ↔ QueueSubtype subsort first.fifos last.fifos := by
  constructor
  · intro subtype channel
    exact (subtype channel.sender).messagesFor subsort channel.receiver
  · intro subtype sender
    let left := SenderQueues.ofFifos first.fifos
    let right := SenderQueues.ofFifos last.fifos
    refine ⟨left sender, right sender, ?_, ?_, related_tagQueues subsort subtype sender (List.finRange n)⟩
    · exact ((fifos_eq_iff firstValid (ofFifos_valid _)).mp (fifos_ofFifos _).symm) sender
    · exact ((fifos_eq_iff lastValid (ofFifos_valid _)).mp (fifos_ofFifos _).symm) sender

end PayloadSubsorting

end Mpst.Scoped.Async.Association
