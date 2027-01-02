import Mpst.CrashStop.Async.Safety.Definition

namespace Mpst.CrashStop.Async.Stream

variable {n : Nat} {Label SortName : Type}

abbrev Data (Label SortName : Type) := List (Message Label SortName)

/-- Each interaction has one data branch and a terminating crash branch.
The sent prefix is in flight. Failure marks the first unsent interaction
as a pending crash detection without dropping earlier transmissions. -/
inductive Global (Label SortName : Type) where
  | running (sent remaining : Data Label SortName)
  | failed (sent : Data Label SortName) (blocked : Message Label SortName)
      (suffix : Data Label SortName)
  | recovered

variable (c : Cfsm.Channel n)

def reliable (r : Fin n) := r ≠ c.sender

def initial (xs : Data Label SortName) : Global Label SortName := .running [] xs

/-- The global transition rules have no reference to endpoint states or queues. -/
inductive Move : Action n Label SortName → Global Label SortName → Global Label SortName → Prop where
  | send : Move (.send c m) (.running q (m :: xs)) (.running (q ++ [m]) xs)
  | recv : Move (.recv c m) (.running (m :: q) xs) (.running q xs)
  | crash : Move (.crash c.sender) (.running q (m :: xs)) (.failed q m xs)
  | drain : Move (.recv c m) (.failed (m :: q) k xs) (.failed q k xs)
  | detect : Move (.detect c) (.failed [] k xs) .recovered

def outputs : Data Label SortName → Local n Label SortName
  | [] => .end
  | m :: xs => .branch (.send, c.receiver) (some m.1) m.2 (outputs xs) .nil

def inputs : Data Label SortName → Local n Label SortName
  | [] => .end
  | m :: xs => .branch (.receive, c.sender) (some m.1) m.2 (inputs xs)
      (.cons none [] .end .nil)

def source : Global Label SortName → Option (Local n Label SortName)
  | .running _ xs => some (outputs c xs)
  | .failed .. | .recovered => none

def expected : Global Label SortName → Data Label SortName
  | .running q xs => q ++ xs
  | .failed q k xs => q ++ k :: xs
  | .recovered => []

def pending : Global Label SortName → Data Label SortName
  | .running q _ | .failed q .. => q
  | .recovered => []

/-- Exact association. Other roles are ended, and only the stream can carry data. -/
def project (g : Global Label SortName) : Config n Label SortName where
  endpoint i := if i = c.sender then source c g
    else if i = c.receiver then some (inputs c (expected g)) else some .end
  queue d := if d = c then some (pending g)
    else if d.receiver = c.sender ∧ source c g = none then none else some []

def Associated (g : Global Label SortName) (s : Config n Label SortName) := s = project c g

variable (g : Global Label SortName)

@[simp] theorem sender : (project c g).endpoint c.sender = source c g := by simp [project]
@[simp] theorem receiver : (project c g).endpoint c.receiver = some (inputs c (expected g)) := by
  simp [project, c.distinct.symm]
@[simp] theorem fifo : (project c g).queue c = some (pending g) := by simp [project]

theorem available : Available (project c g) := by
  intro d
  have := c.distinct
  simp only [project]
  grind

theorem empty_initial (xs : Data Label SortName) (d : Cfsm.Channel n) :
    (project c (initial xs)).queue d = some [] := by
  simp [project, initial, source, pending]

end Mpst.CrashStop.Async.Stream
