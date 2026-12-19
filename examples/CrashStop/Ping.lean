/- (*# CrashStop #*) -/
import Mpst.CrashStop.Sync

namespace Example.CrashStop

open Mpst Mpst.CrashStop.Sync

inductive Label where
  | ping
  | crash

abbrev L := Scoped.Local (Fin 2) Label Unit 0
abbrev State := Types 2 Label Unit

def policy : Policy 2 Label := ⟨fun i => i = 1, some .crash⟩
def channel : Cfsm.Channel 2 := ⟨0, 1, by decide⟩
def sender : L := .branch (.send, 1) .ping [] .end .nil
def receiver : L := .branch (.receive, 0) .ping [] .end (.cons .crash [] .end .nil)
def start : State := fun i => if i = 0 then some sender else some receiver

/-- Every potential receiver handles both ordinary delivery and failure. -/
inductive Allowed : Option L → Prop where
  | send : Allowed (some sender)
  | recv : Allowed (some receiver)
  | done : Allowed (some .end)
  | failed : Allowed none

def Valid (t : State) := ∀ i, Allowed (t i)

theorem shape {t : State} (h : Valid t) {i a d r l sorts next} (atRole : t i = some a)
    (move : Scoped.Local.Step d r l sorts a next) :
    next = .end ∧ sorts = [] ∧
      ((d = .send ∧ l = .ping) ∨ (d = .receive ∧ r = 0 ∧ a = receiver)) := by
  have allowed := h i
  rw [atRole] at allowed
  cases allowed <;> cases move <;> simp_all [receiver]
  all_goals cases ‹Scoped.Branches.Selects ..› <;> first | trivial | cases ‹Scoped.Branches.Selects ..›


theorem Valid.putRole {t : State} (h : Valid t) (i : Fin 2) {a} (ok : Allowed a) :
    Valid (put t i a) := by
  intro j
  by_cases eq : j = i
  · simpa [put, eq] using ok
  · simpa [put, eq] using h j

theorem invariant : SafetyProperty policy Valid where
  holds h := by
    constructor
    · intro i a d r l sorts next ha move reserved
      obtain ⟨_, empty, choice⟩ := shape h ha move
      simp [policy] at reserved
      grind
    · intro c a b l sorts a' k args b' ha hb send recv
      obtain ⟨_, empty, out⟩ := shape h ha send
      obtain ⟨_, _, inp⟩ := shape h hb recv
      simp at out inp
      rw [out, empty, inp.1, inp.2]
      exact ⟨_, .selectHead⟩
    · intro c b k args b' _ hb recv
      obtain ⟨_, _, inp⟩ := shape h hb recv
      simp at inp
      rw [inp.1, inp.2]
      exact ⟨.crash, _, rfl, .selectTail .here⟩
  closed h move := by
    cases move with
    | deliver _ a b send recv =>
      rw [(shape h a send).1, (shape h b recv).1]
      exact (h.putRole _ .done).putRole _ .done
    | crash => exact h.putRole _ .failed
    | loss _ a _ send =>
      rw [(shape h a send).1]
      exact h.putRole _ .done
    | detect _ _ _ b recv =>
      rw [(shape h b recv).1]
      exact h.putRole _ .done

theorem safe : Safe policy start := by
  refine ⟨Valid, invariant, ?_⟩
  intro i
  unfold start
  split
  · exact .send
  · exact .recv

def failed : State := put start 0 none

theorem failure : typeStep policy (.crash 0) start failed :=
  .crash (by simp [policy]) (show start 0 = some sender from rfl) (by intro e; cases e)

example : typeStep policy (.transmit channel (.ping, [])) start
    (put (put start 0 (some .end)) 1 (some .end)) :=
  .deliver (by intro eq; cases eq) (show start 0 = some sender from rfl)
    (show start 1 = some receiver from rfl) .selectHead .selectHead

example : typeStep policy (.detect channel) failed (put failed 1 (some .end)) :=
  .detect (m := (Label.crash, ([] : List Unit))) rfl rfl rfl
    (show failed 1 = some receiver from rfl) (.selectTail .here)

example {t u : State} : ¬ typeStep policy (.crash 1) t u := by
  intro h
  cases h with
  | crash unreliable _ _ => exact unreliable rfl

example {t u : State} : ¬ typeStep policy (.transmit channel (.crash, [])) t u := by
  intro h
  cases h with
  | deliver ordinary | loss ordinary => exact ordinary rfl

-- For loss we switch to a policy where the receiver can fail.
example : typeStep (⟨fun _ => False, some .crash⟩ : Policy 2 Label)
    (.transmit channel (.ping, [])) (put start 1 none)
    (put (put start 1 none) 0 (some .end)) :=
  .loss (by intro eq; cases eq) (show put start 1 none 0 = some sender from rfl) rfl .selectHead

def unhandled : L := .branch (.receive, 0) .ping [] .end .nil
def unsafeStart := put start 1 (some unhandled)

theorem missing_handler : ¬ Safe policy unsafeStart := by
  rintro ⟨_, inv, ok⟩
  have crash : typeStep policy (.crash 0) unsafeStart (put unsafeStart 0 none) :=
    .crash (by simp [policy]) (show unsafeStart 0 = some sender from rfl) (by intro e; cases e)
  have h := inv.holds (inv.closed ok crash)
  obtain ⟨l, _, eq, accepts⟩ := h.recovery channel rfl
    (show put unsafeStart 0 none 1 = some unhandled from rfl) .selectHead
  simp [policy] at eq
  subst l
  cases accepts with
  | selectTail sel => cases sel

abbrev Value (_ : Unit) := Unit
abbrev Program := Process.Proc (Fin 2) Label Value 0

def ping : Program := .send 1 ⟨.ping, [], ()⟩ .stop
def listen : Program := .recv 0
  (.cons .ping [] (fun _ => .stop) (.cons .crash [] (fun _ => .stop) .nil))
def programs : Programs 2 Label Value := fun i => if i = 0 then some ping else some listen

theorem typed : AllTyped programs start := by
  intro i
  unfold programs start
  split
  · exact .some (.send .here .stop)
  · exact .some (.recv (.cons (fun _ => .stop) (.cons (fun _ => .stop) .nil)))

example : Run (step policy) [.crash 0, .detect channel] programs
    (put (put programs 0 none) 1 (some .stop)) := by
  have crash : step policy (.crash 0) programs (put programs 0 none) :=
    .crash (by simp [policy]) (show programs 0 = some ping from rfl) (by intro e; cases e)
  exact .cons crash (.cons (.detect (m := (⟨.crash, [], ()⟩ : Process.Message Label Value))
    rfl rfl rfl (show put programs 0 none 1 = some listen from rfl)
    (.recv (.there .here))) .empty)

example {trace residual} (run : Run (step policy) trace programs residual) :
    Responsive policy residual :=
  safe.after_run typed run

end Example.CrashStop
