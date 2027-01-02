import Mpst.Theory.Cfsm.Linear

namespace Mpst.Linear.Cfsm

variable {n l : Nat}

/-- Channel actions relative to the role owning the machine. -/
inductive Label (n l : Nat) where
  | send (peer : Fin n) (message : Fin l)
  | recv (peer : Fin n) (message : Fin l)
  deriving DecidableEq, Repr

def Label.prepend : Label n l → Local n l → Local n l
  | .send peer message => .send peer message
  | .recv peer message => .recv peer message

private def actions : Local n l → List (Label n l)
  | .end => []
  | .send peer message next => .send peer message :: actions next
  | .recv peer message next => .recv peer message :: actions next

private def fromActions : List (Label n l) → Local n l
  | [] => .end
  | e :: rest => e.prepend (fromActions rest)

@[simp] private theorem fromActions_actions (t : Local n l) :
    fromActions (actions t) = t := by
  induction t <;> simp [actions, fromActions, Label.prepend, *]

@[simp] private theorem actions_fromActions (es : List (Label n l)) :
    actions (fromActions es) = es := by
  induction es with
  | nil => rfl
  | cons e rest ih => cases e <;> simp [fromActions, actions, Label.prepend, ih]

@[simp] private theorem actions_prepend (e : Label n l) (t : Local n l) :
    actions (e.prepend t) = e :: actions t := by cases e <;> rfl

/-- The acyclic endpoint automaton of a linear local type. Its states are
numbered from zero up to and including the number of actions. -/
structure Machine (n l : Nat) where
  labels : List (Label n l)
  deriving Repr

def compile (t : Local n l) : Machine n l := ⟨actions t⟩

abbrev Machine.State (m : Machine n l) := Fin (m.labels.length + 1)

def Machine.initial (m : Machine n l) : m.State := ⟨0, Nat.zero_lt_succ _⟩

def Machine.decode (m : Machine n l) (s : m.State) : Local n l :=
  fromActions (m.labels.drop s.val)

def Machine.Edge (m : Machine n l) (s : m.State) (e : Label n l) (t : m.State) : Prop :=
  m.labels[s.val]? = some e ∧ t.val = s.val + 1

@[simp] theorem decode_initial (t : Local n l) :
    (compile t).decode (compile t).initial = t := by
  simp [compile, Machine.decode, Machine.initial]

private theorem Machine.decode_injective (m : Machine n l) {s t : m.State}
    (h : m.decode s = m.decode t) : s = t := by
  have lengths := congrArg (fun localType => (actions localType).length) h
  simp [Machine.decode, List.length_drop] at lengths
  apply Fin.ext
  have := s.isLt
  have := t.isLt
  omega

/-- A numbered edge is exactly one prefix consumption on decoded local types. -/
theorem Machine.edge_iff (m : Machine n l) (s t : m.State) (e : Label n l) :
    m.Edge s e t ↔ m.decode s = e.prepend (m.decode t) := by
  constructor
  · rintro ⟨head, next⟩
    have bound : s.val < m.labels.length := by have := t.isLt; omega
    rw [List.getElem?_eq_getElem bound, Option.some.injEq] at head
    simp [Machine.decode, List.drop_eq_getElem_cons bound, fromActions, head, next]
  · intro h
    have suffix := congrArg actions h
    simp [Machine.decode] at suffix
    have head := congrArg List.head? suffix
    simp at head
    have lengths := congrArg List.length suffix
    simp [List.length_drop] at lengths
    have := s.isLt
    have := t.isLt
    exact ⟨head, by omega⟩

theorem Machine.lift_edge (m : Machine n l) (s : m.State) (e : Label n l) (next : Local n l)
    (h : m.decode s = e.prepend next) :
    ∃ t : m.State, m.Edge s e t ∧ m.decode t = next := by
  have suffix := congrArg actions h
  simp [Machine.decode] at suffix
  have lengths := congrArg List.length suffix
  simp [List.length_drop] at lengths
  have bound : s.val < m.labels.length := by omega
  let t : m.State := ⟨s.val + 1, by omega⟩
  rw [List.drop_eq_getElem_cons bound, List.cons.injEq] at suffix
  refine ⟨t, ⟨?_, rfl⟩, ?_⟩
  · simp [List.getElem?_eq_getElem bound, suffix.1]
  · change fromActions (m.labels.drop (s.val + 1)) = next
    simp [suffix.2]

abbrev States (c : Configuration n l) := ∀ p, (compile (c p)).State

def initial (c : Configuration n l) : States c := fun p => (compile (c p)).initial

def decode {c : Configuration n l} (s : States c) : Configuration n l :=
  fun p => (compile (c p)).decode (s p)

@[simp] theorem decode_start (c : Configuration n l) : decode (initial c) = c :=
  funext fun _ => decode_initial _

/-- Rendezvous product of the endpoint machines, with no channel contents in the state. -/
def SyncStep {c : Configuration n l} (a : Action n l) (s t : States c) : Prop :=
  (compile (c a.sender)).Edge (s a.sender) (.send a.receiver a.label) (t a.sender) ∧
  (compile (c a.receiver)).Edge (s a.receiver) (.recv a.sender a.label) (t a.receiver) ∧
  ∀ p, p ≠ a.sender → p ≠ a.receiver → s p = t p

theorem sync_iff {c : Configuration n l} {a : Action n l} {s t : States c} :
    SyncStep a s t ↔ ConfigStep a (decode s) (decode t) := by
  constructor
  · rintro ⟨send, recv, unchanged⟩ p
    by_cases hs : p = a.sender
    · subst p
      simpa [decode, Label.prepend] using (Machine.edge_iff ..).mp send
    by_cases hr : p = a.receiver
    · subst p
      simpa [decode, Label.prepend] using (Machine.edge_iff ..).mp recv
    simp [decode, Local.prepend, hs, hr, unchanged p hs hr]
  · intro step
    refine ⟨?_, ?_, fun p hs hr => ?_⟩
    · apply (Machine.edge_iff ..).mpr
      simpa [decode, Label.prepend] using step a.sender
    · apply (Machine.edge_iff ..).mpr
      simpa [decode, Label.prepend] using step a.receiver
    · apply Machine.decode_injective
      simpa [decode, Local.prepend, hs, hr] using step p

theorem lift_sync {c after : Configuration n l} {a : Action n l} {s : States c}
    (step : ConfigStep a (decode s) after) :
    ∃ t, SyncStep a s t ∧ decode t = after := by
  obtain ⟨sender, send, senderDecode⟩ :=
    Machine.lift_edge (compile (c a.sender)) (s a.sender) (.send a.receiver a.label)
      (after a.sender) (by simpa [decode, Label.prepend] using step a.sender)
  obtain ⟨receiver, recv, receiverDecode⟩ :=
    Machine.lift_edge (compile (c a.receiver)) (s a.receiver) (.recv a.sender a.label)
      (after a.receiver) (by simpa [decode, Label.prepend] using step a.receiver)
  let t : States c := fun p =>
    if hs : a.sender = p then hs ▸ sender
    else if hr : a.receiver = p then hr ▸ receiver else s p
  refine ⟨t, ⟨?_, ?_, ?_⟩, funext fun p => ?_⟩
  · simpa [t] using send
  · simpa [t, a.distinct] using recv
  · intro p hs hr
    simp [t, Ne.symm hs, Ne.symm hr]
  · by_cases hs : p = a.sender
    · subst p
      simpa [decode, t] using senderDecode
    by_cases hr : p = a.receiver
    · subst p
      simpa [decode, t, a.distinct] using receiverDecode
    simpa [decode, t, Local.prepend, hs, hr, Ne.symm hs, Ne.symm hr] using step p

/-- A global reduction lifts to a rendezvous in the compiled endpoint machines. -/
theorem global_to_cfsm {g g' : Global n l} {a : Action n l} (h : g.Step a g') :
    ∃ t, SyncStep a (initial (project g)) t ∧ decode t = project g' :=
  lift_sync (by simpa using soundness h)

/-- Every initial rendezvous in the compiled network reflects a global reduction. -/
theorem cfsm_to_global {g : Global n l} {a : Action n l} {t : States (project g)}
    (h : SyncStep a (initial (project g)) t) :
    ∃ g', g.Step a g' ∧ project g' = decode t :=
  completeness (by simpa using sync_iff.mp h)

/-- Finite labelled runs, used for both global reduction and the machine product. -/
inductive Run {State : Type} (step : Action n l → State → State → Prop) :
    List (Action n l) → State → State → Prop where
  | nil : Run step [] s s
  | cons : step a s t → Run step trace t u → Run step (a :: trace) s u

private theorem lift_run {c : Configuration n l} {g g' : Global n l}
    {trace : List (Action n l)} (run : Run (fun a g g' => Global.Step a g g') trace g g')
    (s : States c) (related : decode s = project g) :
    ∃ t, Run SyncStep trace s t ∧ decode t = project g' := by
  induction run generalizing s with
  | nil => exact ⟨s, .nil, related⟩
  | cons head _ ih =>
    obtain ⟨t, first, decoded⟩ := lift_sync (by rw [related]; exact soundness head)
    obtain ⟨u, rest, result⟩ := ih t decoded
    exact ⟨u, .cons first rest, result⟩

private theorem reflect_run {c : Configuration n l} {g : Global n l}
    {trace : List (Action n l)} {s t : States c} (run : Run SyncStep trace s t)
    (related : decode s = project g) :
    ∃ g', Run (fun a g g' => Global.Step a g g') trace g g' ∧ decode t = project g' := by
  induction run generalizing g with
  | nil => exact ⟨g, .nil, related⟩
  | cons head _ ih =>
    have step := sync_iff.mp head
    rw [related] at step
    obtain ⟨g', first, decoded⟩ := completeness step
    obtain ⟨g'', rest, result⟩ := ih decoded.symm
    exact ⟨g'', .cons first rest, result⟩

/-- Global runs and rendezvous runs of the projected machines realize exactly
the same finite traces, with related final configurations. -/
theorem trace_iff {g : Global n l} {trace : List (Action n l)} {after : Configuration n l} :
    (∃ g', Run (fun a g g' => Global.Step a g g') trace g g' ∧ project g' = after) ↔
    (∃ t, Run SyncStep trace (initial (project g)) t ∧ decode t = after) := by
  constructor
  · rintro ⟨g', run, rfl⟩
    exact lift_run run _ (decode_start _)
  · rintro ⟨t, run, rfl⟩
    obtain ⟨g', path, decoded⟩ := reflect_run run (decode_start _)
    exact ⟨g', path, decoded.symm⟩

end Mpst.Linear.Cfsm
