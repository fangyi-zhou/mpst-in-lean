import Mpst.Connection.Analysis.Frontier

namespace Mpst.Connection.Check

open Cfsm (Channel)
variable {n : Nat} {L : Type} [DecidableEq L]

abbrev State (n : Nat) (L : Type) := Session L (fun _ : Fin n => Ty n L)

def channels (n : Nat) : List (Channel n) :=
  (List.finRange n).flatMap fun x => (List.finRange n).filterMap fun y =>
    if h : x = y then none else some ⟨x,y,h⟩

theorem channels_all (c : Channel n) : c ∈ channels n := by
  exact List.mem_flatMap.mpr ⟨_, List.mem_finRange c.sender,
    List.mem_filterMap.mpr ⟨_, List.mem_finRange c.receiver, by simp [c.distinct]⟩⟩

def nextQueue (k : Capacity) (e : Event n L) (d : Channel n) (q : Buffer L) :
    Option (Buffer L) :=
  match e with
  | .connect c _ =>
    if d = c ∨ d = reverse c then if q = none then some (some []) else none else some q
  | .disconnect c =>
    if d = c then if q = some [] then some none else none else some q
  | .data ⟨.send,c,l⟩ =>
    if d = c then do
      let xs ← q
      if k.all (xs.length < ·) then some (some (xs ++ [l])) else none
    else if d = reverse c ∧ q = none then none else some q
  | .data ⟨.receive,c,l⟩ =>
    if d = c then match q with
      | some (x :: xs) => if x = l then some (some xs) else none
      | _ => none
    else some q

theorem nextQueue_iff {k e} {d : Channel n} {q q' : Buffer L} :
    nextQueue k e d q = some q' ↔ QueueRule k e d q q' := by
  match e with
  | .connect .. | .disconnect .. =>
    simp only [nextQueue, QueueRule]; grind
  | .data ⟨.send,c,l⟩ =>
    by_cases eq : d = c
    · subst d
      cases q <;> cases k <;> simp [nextQueue, QueueRule, Room, eq_comm] <;> grind
    · simp [nextQueue, QueueRule, eq]; grind
  | .data ⟨.receive,c,l⟩ =>
    by_cases eq : d = c
    · subst d
      cases q with
      | none => simp [nextQueue, QueueRule]
      | some xs => cases xs <;> simp [nextQueue, QueueRule] <;> grind
    · simp [nextQueue, QueueRule, eq, eq_comm]

def Valid (s : State n L) := ∀ r, Checked (s.ctrl r)

instance (s : State n L) : Decidable (Valid s) := by unfold Valid; infer_instance

def fire (k : Capacity) (s : State n L) (e : Event n L) : Option (State n L) :=
  let ctrl := fun r => nextCtrl e r (s.ctrl r)
  let queue := fun d => nextQueue k e d (s.queue d)
  if (List.finRange n).all (fun r => (ctrl r).isSome) &&
      (channels n).all (fun d => (queue d).isSome) then
    some ⟨fun r => (ctrl r).getD .end, fun d => (queue d).getD none⟩
  else none

variable {s t : State n L} {k : Capacity} {e : Event n L} {ls : Fin n → Ty n L}

private theorem get_eq {X : Type} {x : Option X} {d} (h : x.isSome) :
    x = some (x.getD d) := by cases x <;> simp_all

theorem fire_iff (valid : Valid s) : fire k s e = some t ↔ Step (endpoints ls) k e s t := by
  unfold fire
  dsimp only
  split
  · rename_i ok
    simp only [Bool.and_eq_true, List.all_eq_true] at ok
    constructor
    · rintro eq
      cases eq
      constructor
      · intro r
        apply (valid r).control.mp
        exact get_eq (ok.1 r (List.mem_finRange r))
      · intro d
        apply nextQueue_iff.mp
        exact get_eq (ok.2 d (channels_all d))
    · intro step
      have ctrl (r) := (valid r).control.mpr (step.controls r)
      have fifo (d) := nextQueue_iff.mpr (step.queues d)
      simp [ctrl, fifo]
  · rename_i failed
    simp only [Bool.and_eq_true, List.all_eq_true] at failed
    constructor
    · intro h; cases h
    · intro step
      apply False.elim
      apply failed
      exact ⟨fun r _ => by rw [(valid r).control.mpr (step.controls r)]; rfl,
        fun d _ => by rw [nextQueue_iff.mpr (step.queues d)]; rfl⟩

def emit (r : Fin n) : Port n L → Option (Event n L)
  | .request p l => if h : r = p then none else some (.connect ⟨r,p,h⟩ l)
  | .accept .. => none
  | .send p l => if h : r = p then none else some (.data ⟨.send, ⟨r,p,h⟩, l⟩)
  | .recv p l => if h : p = r then none else some (.data ⟨.receive, ⟨p,r,h⟩, l⟩)
  | .disconnect p => if h : p = r then none else some (.disconnect ⟨p,r,h⟩)

def candidates (s : State n L) :=
  (List.finRange n).flatMap fun r => (menu (s.ctrl r)).filterMap fun x => emit r x.1

def moves (k : Capacity) (s : State n L) :=
  (candidates s).filterMap fun a => (fire k s a).map fun u => (a,u)

theorem mem_moves (valid : Valid s) :
    (e,t) ∈ moves k s ↔ Step (endpoints ls) k e s t := by
  constructor
  · intro mem
    obtain ⟨a, _, eq⟩ := List.mem_filterMap.mp mem
    obtain ⟨u, fired, same⟩ := Option.map_eq_some_iff.mp eq
    cases same
    exact (fire_iff valid).mp fired
  · intro step
    refine List.mem_filterMap.mpr ⟨e, ?_, by rw [(fire_iff valid).mpr step]; rfl⟩
    have actor : ∃ r p, e.port r = some p ∧ emit r p = some e := by
      match e with
      | .connect c l =>
        exact ⟨c.sender, .request c.receiver l, by simp [Event.port], by simp [emit, c.distinct]⟩
      | .data ⟨.send,c,l⟩ =>
        exact ⟨c.sender, .send c.receiver l, by simp [Event.port, Cfsm.Event.subject],
          by simp [emit, c.distinct]⟩
      | .data ⟨.receive,c,l⟩ =>
        exact ⟨c.receiver, .recv c.sender l, by simp [Event.port, Cfsm.Event.subject],
          by simp [emit, c.distinct]⟩
      | .disconnect c =>
        exact ⟨c.receiver, .disconnect c.sender, by simp [Event.port], by simp [emit, c.distinct]⟩
    obtain ⟨r, p, port, out⟩ := actor
    have act := step.controls r
    simp only [ControlRule, port, endpoints] at act
    exact List.mem_flatMap.mpr ⟨r, List.mem_finRange r, List.mem_filterMap.mpr
      ⟨(p,t.ctrl r), (valid r).mem.mpr act, out⟩⟩

end Mpst.Connection.Check
