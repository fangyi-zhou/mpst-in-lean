/- (*# Connection #*) -/
import Mpst.Connection

namespace Example.Connection

open Mpst Mpst.Connection

def ab : Cfsm.Channel 2 := ⟨0, 1, by decide⟩
def ba := reverse ab

abbrev T := Local 2 Bool 0
abbrev State := Session Bool (fun _ : Fin 2 => T)

def loop : Global 2 Bool 0 :=
  .mu (.branch () (.connect ab true) []
    (.branch () (.message ab false) []
      (.branch () (.disconnect ab) [] (.var 0) .nil) .nil) .nil)

def client : T := .mu (.branch () (.request 1 true) []
    (.branch () (.send 1 false) [] (.branch () (.disconnect 1) [] (.var 0) .nil) .nil) .nil)
def server : T := .mu (.branch () (.accept 0 true) []
    (.branch () (.recv 0 false) [] (.branch () (.disconnect 0) [] (.var 0) .nil) .nil) .nil)

def roles (x y : T) (r : Fin 2) := if r = 0 then x else y
def machine := endpoints (roles client server)

theorem projected : compile loop = some machine := by
  apply compile_iff.mpr
  exact ⟨rfl, rfl, by decide⟩

def closeA : T := .branch () (.disconnect 1) [] client .nil
def closeB : T := .branch () (.disconnect 0) [] server .nil
def writer : T := .branch () (.send 1 false) [] closeA .nil
def reader : T := .branch () (.recv 0 false) [] closeB .nil

def state (x y : T) (forward back : Buffer Bool) : State :=
  ⟨roles x y, fun d => if d = ab then forward else back⟩

def opened := state writer reader (some []) (some [])
def pending := state closeA reader (some [false]) (some [])
def half := state client reader (some [false]) none
def drained := state client closeB (some []) none

def hello : Event 2 Bool := .connect ab true
def send : Event 2 Bool := .data ⟨.send, ab, false⟩
def read : Event 2 Bool := .data ⟨.receive, ab, false⟩

theorem channels (d : Cfsm.Channel 2) : d = ab ∨ d = ba := by
  have cases : ∀ x y : Fin 2, ∀ h : x ≠ y, (Cfsm.Channel.mk x y h) = ab ∨
      (Cfsm.Channel.mk x y h) = ba := by decide
  exact cases d.sender d.receiver d.distinct

private theorem step {e : Event 2 Bool} {s t : State}
    (a : ControlRule machine e 0 (s.ctrl 0) (t.ctrl 0))
    (b : ControlRule machine e 1 (s.ctrl 1) (t.ctrl 1))
    (f : QueueRule (some 1) e ab (s.queue ab) (t.queue ab))
    (r : QueueRule (some 1) e ba (s.queue ba) (t.queue ba)) :
    Step machine (some 1) e s t := by
  constructor
  · intro i
    have split : i = 0 ∨ i = 1 := by omega
    rcases split with rfl | rfl <;> assumption
  · intro d
    rcases channels d with rfl | rfl <;> assumption

theorem connect : Step machine (some 1) hello (initial machine) opened :=
  step (LocalStep.unfold (.choose .here)) (LocalStep.unfold (.choose .here))
    ⟨rfl, rfl⟩ ⟨rfl, rfl⟩

theorem write : Step machine (some 1) send opened pending :=
  step (LocalStep.choose .here) rfl
    ⟨[], rfl, by intro b eq; cases eq; decide, rfl⟩ ⟨rfl, by intro _; exact Option.some_ne_none _⟩

theorem half_close : Step machine (some 1) (.disconnect ba) pending half :=
  step (LocalStep.choose .here) rfl rfl ⟨rfl, rfl⟩

theorem drain : Step machine (some 1) read half drained :=
  step rfl (LocalStep.choose .here) ⟨[], rfl, rfl⟩ rfl

theorem close : Step machine (some 1) (.disconnect ab) drained (initial machine) :=
  step rfl (LocalStep.choose .here) ⟨rfl, rfl⟩ rfl

theorem reconnect : Run (Step machine (some 1))
    [hello, send, .disconnect ba, read, .disconnect ab, hello] (initial machine) opened :=
  .cons connect (.cons write (.cons half_close (.cons drain (.cons close (.cons connect .empty)))))

example {t : State} : ¬ Step machine none (.disconnect ab) half t := by
  intro move
  cases move.disconnect.1

example {t : State} : ¬ Step machine none hello drained t := by
  intro move
  cases move.handshake.2.2.1

-- The local action itself is available. The nonempty queue forbids it.
def premature := state client closeB (some [false]) none

example : Fault machine premature :=
  .disconnect ab ⟨server, LocalStep.choose .here⟩ (by decide)

example {t : State} : ¬ Step machine none (.disconnect ab) premature t := by
  intro move
  cases move.disconnect.1

example {t : State} : ¬ Step machine none send (state writer reader (some []) none) t :=
  fun move => move.send.1 rfl

example {t : State} : ¬ Step machine (some 1) send (state writer reader (some [false]) (some [])) t := by
  intro move
  obtain ⟨_, xs, eq, room, _⟩ := move.send
  change some [false] = some xs at eq
  cases eq
  exact (Nat.lt_irrefl 1) (room 1 rfl)

-- Seven distinct states, including the two possible orders of closure.
inductive Phase where
  | start | openLink | sent | halfClosed | readFirst | onlyA | onlyB
  deriving DecidableEq

open Phase

def phase : Phase → State
  | start => initial machine
  | openLink => opened
  | sent => pending
  | halfClosed => half
  | readFirst => state closeA closeB (some []) (some [])
  | onlyA => state closeA server none (some [])
  | onlyB => drained

def left : Phase → Port 2 Bool
  | start | halfClosed | onlyB => .request 1 true
  | openLink => .send 1 false
  | _ => .disconnect 1

def right : Phase → Port 2 Bool
  | start | onlyA => .accept 0 true
  | openLink | sent | halfClosed => .recv 0 false
  | _ => .disconnect 0

def port (i : Phase) (r : Fin 2) := if r = 0 then left i else right i

def target : Port 2 Bool → T
  | .request .. => writer
  | .accept .. => reader
  | .send .. => closeA
  | .recv .. => closeB
  | .disconnect peer => if peer = 1 then client else server

theorem unary {a p : Port 2 Bool} {x y : T} :
    LocalStep p (.branch () a [] x .nil) y ↔ p = a ∧ y = x := by
  constructor
  · intro step
    cases step with
    | choose pos =>
      cases pos with
      | here => exact ⟨rfl, rfl⟩
      | there pos => cases pos
  · rintro ⟨rfl, rfl⟩; exact .choose .here

theorem client_step {p : Port 2 Bool} {y : T} :
    LocalStep p client y ↔ p = .request 1 true ∧ y = writer := by
  constructor
  · intro move
    cases move with
    | unfold act => exact (unary (a := .request 1 true) (x := writer)).mp act
  · rintro ⟨rfl, rfl⟩; exact .unfold (.choose .here)

theorem server_step {p : Port 2 Bool} {y : T} :
    LocalStep p server y ↔ p = .accept 0 true ∧ y = reader := by
  constructor
  · intro move
    cases move with
    | unfold act => exact (unary (a := .accept 0 true) (x := reader)).mp act
  · rintro ⟨rfl, rfl⟩; exact .unfold (.choose .here)

theorem local_iff (i : Phase) (r : Fin 2) (p : Port 2 Bool) (y : T) :
    machine.step r p ((phase i).ctrl r) y ↔ p = port i r ∧ y = target (port i r) := by
  change LocalStep p _ _ ↔ _
  have h : r = 0 ∨ r = 1 := by omega
  rcases h with rfl | rfl <;> cases i <;>
    first | exact client_step | exact server_step | exact unary

theorem offer (i : Phase) (r : Fin 2) (p : Port 2 Bool) :
    Offers machine (phase i) r p ↔ p = port i r := by
  simp [Offers, local_iff]

theorem unique {i : Phase} {a : Event 2 Bool} {s t : State}
    (x : Step machine (some 1) a (phase i) s) (y : Step machine (some 1) a (phase i) t) :
    s = t := by
  have ctrl : s.ctrl = t.ctrl := by
    funext r
    have f := x.controls r
    have g := y.controls r
    cases eq : a.port r <;> simp only [ControlRule, eq, local_iff] at f g
    · exact f.trans g.symm
    · exact f.2.trans g.2.symm
  have qs : s.queue = t.queue := by
    funext c
    have f := x.queues c
    have g := y.queues c
    match a with
    | .connect .. | .disconnect .. | .data ⟨.send, _, _⟩ | .data ⟨.receive, _, _⟩ =>
      simp only [QueueRule] at f g
      split at f <;> grind
  cases s; cases t; simp_all

theorem readFirstStep : Step machine (some 1) read (phase sent) (phase readFirst) :=
  step rfl (LocalStep.choose .here) ⟨[], rfl, rfl⟩ rfl

theorem aAfterRead : Step machine (some 1) (.disconnect ba) (phase readFirst) drained :=
  step (LocalStep.choose .here) rfl rfl ⟨rfl, rfl⟩

theorem bAfterRead : Step machine (some 1) (.disconnect ab) (phase readFirst) (phase onlyA) :=
  step rfl (LocalStep.choose .here) ⟨rfl, rfl⟩ rfl

theorem lastA : Step machine (some 1) (.disconnect ba) (phase onlyA) (initial machine) :=
  step (LocalStep.choose .here) rfl rfl ⟨rfl, rfl⟩

-- Control-compatible events. Before the first send, the empty FIFO
-- separately rules out the reader taking its offered input.
def allowed : Phase → List (Event 2 Bool)
  | start => [hello]
  | openLink => [send, read]
  | sent => [.disconnect ba, read]
  | halfClosed => [read]
  | readFirst => [.disconnect ba, .disconnect ab]
  | onlyA => [.disconnect ba]
  | onlyB => [.disconnect ab]

def agrees (i : Phase) (a : Event 2 Bool) (r : Fin 2) : Bool :=
  match a.port r with
  | none => true
  | some p => decide (p = port i r)

theorem allowed_iff (i : Phase) (a : Event 2 Bool) :
    (agrees i a 0 && agrees i a 1) = true ↔ a ∈ allowed i := by
  match a with
  | .connect c l =>
    rcases channels c with rfl | rfl <;> cases l <;> cases i <;> decide
  | .data ⟨dir, c, l⟩ =>
    rcases channels c with rfl | rfl <;> cases dir <;> cases l <;> cases i <;> decide
  | .disconnect c =>
    rcases channels c with rfl | rfl <;> cases i <;> decide

theorem closed {i} {a} {t : State} (move : Step machine (some 1) a (phase i) t) :
    ∃ j, t = phase j := by
  have matchPort (r) : agrees i a r := by
    have ctrl := move.controls r
    unfold agrees
    split
    · rfl
    · rename_i p eq
      simp only [ControlRule, eq, local_iff] at ctrl
      exact decide_eq_true ctrl.1
  have legal := (allowed_iff i a).mp (by simp [matchPort])
  cases i <;> simp [allowed] at legal
  · subst a; exact ⟨openLink, unique move connect⟩
  · rcases legal with rfl | rfl
    · exact ⟨sent, unique move write⟩
    · obtain ⟨_, head, _⟩ := move.recv
      cases head
  · rcases legal with rfl | rfl
    · exact ⟨halfClosed, unique move half_close⟩
    · exact ⟨readFirst, unique move readFirstStep⟩
  · subst a; exact ⟨onlyB, unique move drain⟩
  · rcases legal with rfl | rfl
    · exact ⟨onlyB, unique move aAfterRead⟩
    · exact ⟨onlyA, unique move bAfterRead⟩
  · subst a; exact ⟨start, unique move lastA⟩
  · subst a; exact ⟨start, unique move close⟩

theorem invariant {s : State} (reach : Reach machine (some 1) (initial machine) s) :
    ∃ i, s = phase i := by
  obtain ⟨_, run⟩ := reach
  have base : ∃ i, initial machine = phase i := ⟨start, rfl⟩
  generalize initial machine = init at run base
  induction run with
  | empty => exact base
  | cons move _ ih =>
    obtain ⟨i, rfl⟩ := base
    exact ih (closed move)

theorem capacity : NoOverflow machine (some 1) := by
  intro s reach c l xs out _ q
  obtain ⟨i, rfl⟩ := invariant reach
  rw [offer] at out
  rcases channels c with rfl | rfl <;> cases i <;>
    simp [port, ab, ba, reverse, left, right] at out
  change some [] = some xs at q
  cases q
  intro b eq; cases eq; decide

theorem no_fault (i : Phase) : ¬ Fault machine (phase i) := by
  intro bad
  cases bad with
  | reception c menu head missing =>
    obtain ⟨l, offered⟩ := menu.1
    rw [offer] at offered missing
    rcases channels c with rfl | rfl <;> cases i <;>
      simp [port, ab, ba, reverse, left, right] at offered missing
    all_goals
      first | change some [] = some (_ :: _) at head; cases head
            | change some [false] = some (_ :: _) at head; cases head; contradiction
  | connection c _ ready linked =>
    rw [offer] at ready
    rcases channels c with rfl | rfl <;> cases i <;>
      simp [port, ab, ba, reverse, left, right] at ready
    all_goals exact linked rfl
  | disconnect c ready nonempty =>
    rw [offer] at ready
    rcases channels c with rfl | rfl <;> cases i <;>
      simp [port, ab, ba, reverse, left, right] at ready
    all_goals exact nonempty rfl
  | unconnected c ready off =>
    rw [offer] at ready
    rcases channels c with rfl | rfl <;> cases i <;>
      simp [port, ab, ba, reverse, left, right] at ready
    all_goals cases off
  | synchronisation c req menu missing =>
    obtain ⟨l, acc⟩ := menu.1
    rw [offer] at req acc missing
    rcases channels c with rfl | rfl <;> cases i <;>
      simp [port, ab, ba, reverse, left, right] at req acc missing
    all_goals grind
  | orphan c inactive head =>
    rcases channels c with rfl | rfl <;> cases i <;> try cases head
    all_goals
      rcases inactive with terminal | ⟨orig, _⟩
      · change reader = .end at terminal; cases terminal
      · change reader = server at orig; cases orig

theorem returns (i : Phase) : Reach machine (some 1) (phase i) (initial machine) := by
  have finish : Reach machine (some 1) pending (initial machine) :=
    ⟨_, .cons half_close (.cons drain (.cons close .empty))⟩
  cases i with
  | start => exact ⟨_, .empty⟩
  | openLink =>
    obtain ⟨_, path⟩ := finish
    exact ⟨_, .cons write path⟩
  | sent => exact finish
  | halfClosed => exact ⟨_, .cons drain (.cons close .empty)⟩
  | readFirst => exact ⟨_, .cons aAfterRead (.cons close .empty)⟩
  | onlyA => exact ⟨_, .cons lastA .empty⟩
  | onlyB => exact ⟨_, .cons close .empty⟩

theorem progressAt (i : Phase) : ProgressAt machine (some 1) (phase i) := by
  constructor
  · intro r _
    refine ⟨_, hello, _, returns i, ?_, connect⟩
    rw [hello, handshake_subject]
    change r = 0 ∨ r = 1
    omega
  · intro c l req
    rw [offer] at req
    rcases channels c with rfl | rfl <;> cases i <;>
      simp [port, ab, ba, reverse, left, right] at req
    all_goals
      subst l
      refine ⟨initial machine, ?_, reader, LocalStep.unfold (.choose .here)⟩
    · exact ⟨_, .empty, by simp⟩
    · exact ⟨_, .cons drain (.cons close .empty), by
        simp [Event.Subject, Event.port, read, Cfsm.Event.subject, ab]⟩
    · exact ⟨_, .cons close .empty, by simp [Event.Subject, Event.port, ab]⟩
  · intro c
    rcases channels c with rfl | rfl <;> cases i
    all_goals try exact ⟨_, ⟨_, .empty, by simp⟩, .inl rfl⟩
    all_goals try exact ⟨_, ⟨_, .empty, by simp⟩, .inr rfl⟩
    · exact ⟨_, ⟨_, .cons readFirstStep .empty, by
        simp [Event.Subject, Event.port, read, Cfsm.Event.subject, ab]⟩, .inr rfl⟩
    · exact ⟨_, ⟨_, .cons drain .empty, by
        simp [Event.Subject, Event.port, read, Cfsm.Event.subject, ab]⟩, .inr rfl⟩

theorem validated : Safe machine none ∧ Progress machine none := by
  apply capacity.lift
  · intro s reach bad
    obtain ⟨i, rfl⟩ := invariant reach
    rcases bad with fault | ⟨stuck, r, active⟩
    · exact no_fault i fault
    · exact active ((progressAt i).finished stuck r)
  · intro s reach
    obtain ⟨i, rfl⟩ := invariant reach
    exact progressAt i

theorem loop_verified : ∃ M, compile loop = some M ∧ Safe M none ∧ Progress M none :=
  ⟨machine, projected, validated⟩

theorem reconnect_correspondence (k : Capacity) :
    Choreography.Forward loop (roles client server) k ∧
    Choreography.Backward loop (roles client server) k :=
  Choreography.certifies_sound (fuel := 8) projected (by decide) k

end Example.Connection
