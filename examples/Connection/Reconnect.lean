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

-- The optional supplier skips the recursive quote branch entirely.
def ca : Cfsm.Channel 3 := ⟨0, 1, by decide⟩
def cs : Cfsm.Channel 3 := ⟨0, 2, by decide⟩
def travel : Global 3 String 0 :=
  .branch () (.connect ca "open") []
    (.mu (.branch () (.message ca "quote") [] (.var 0)
      (.cons (.connect cs "pay") [] (.branch () (.message ca "book") [] .end .nil)
        (.cons (.message ca "cancel") [] .end .nil)))) .nil

def supplier : Local 3 String 0 := .mu (.branch () (.accept 0 "pay") [] .end .nil)

example : (compile travel).isSome := by decide
example : project travel 2 = some supplier := by decide

theorem optional {locals : Fin 3 → Local 3 String 0}
    (ok : compile travel = some (endpoints locals)) :
    Inactive (endpoints locals) (initial (endpoints locals)) 2 := by
  have eq : locals 2 = supplier :=
    Option.some.inj (((compile_iff.mp ok).2.2 2).symm.trans (by decide))
  right
  refine ⟨rfl, 0, ?_, ?_⟩
  · exact ⟨"pay", .end, show LocalStep _ (locals 2) _ from by rw [eq]; exact .unfold (.choose .here)⟩
  · rintro p ⟨u, act⟩
    change LocalStep p (locals 2) u at act
    rw [eq] at act
    cases act with | unfold opened =>
      change LocalStep p (.branch () (.accept 0 "pay") [] .end .nil) u at opened
      cases opened with
      | choose pos =>
        cases pos with
        | here => exact ⟨_, rfl⟩
        | there tail => cases tail

end Example.Connection
