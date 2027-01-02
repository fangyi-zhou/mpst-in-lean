import Mpst.Scoped.Subtyping.SyncSubtyping

namespace Mpst.Scoped.Local.Async

/-- An action of one endpoint, with the complete message signature. -/
structure Action (Role Label SortName : Type) where
  direction : Direction
  peer : Role
  label : Label
  sorts : List SortName

variable {Role Label SortName : Type}
variable {A : Type}

/-- The actions along a single-input single-output tree. A finite path stays
ended at every index after its last action. -/
@[ext] structure Path (A : Type) where
  atIndex : Nat → Option A
  staysEnded : ∀ index, atIndex index = none → atIndex (index + 1) = none

namespace Path

def «end» : Path A := ⟨fun _ => none, fun _ _ => rfl⟩

def cons (first : A) (rest : Path A) : Path A where
  atIndex
    | 0 => some first
    | i + 1 => rest.atIndex i
  staysEnded i ended := by
    cases i with
    | zero => cases ended
    | succ i => exact rest.staysEnded i ended

def tail (path : Path A) : Path A :=
  ⟨fun i => path.atIndex (i + 1), fun i => path.staysEnded (i + 1)⟩

@[simp] theorem cons_head (first : A) (rest : Path A) :
    (cons first rest).atIndex 0 = some first := rfl

@[simp] theorem cons_tail (first : A) (rest : Path A) : (cons first rest).tail = rest := by
  apply Path.ext
  rfl

theorem eq_end {path : Path A} (ended : path.atIndex 0 = none) : path = .end := by
  apply Path.ext
  funext index
  induction index with
  | zero => exact ended
  | succ index ih => exact path.staysEnded index ih

theorem eq_cons {path : Path A} {first : A} (head : path.atIndex 0 = some first) :
    path = .cons first path.tail := by
  apply Path.ext
  funext index
  cases index with
  | zero => exact head
  | succ => rfl

/-- Place a finite prefix before a possibly infinite path. -/
def prepend (actions : List A) (rest : Path A) : Path A :=
  actions.foldr cons rest

@[simp] theorem prepend_nil (rest : Path A) : prepend [] rest = rest := rfl

@[simp] theorem prepend_cons (first : A) (actions : List A) (rest : Path A) :
    prepend (first :: actions) rest = cons first (prepend actions rest) := rfl

theorem prepend_append (first second : List A) (rest : Path A) :
    prepend (first ++ second) rest = prepend first (prepend second rest) := by
  induction first with
  | nil => rfl
  | cons action first ih => simp [ih]

def Occurs (path : Path A) (satisfies : A → Prop) : Prop :=
  ∃ index action, path.atIndex index = some action ∧ satisfies action

theorem occurs_cons {first : A} {rest : Path A} {satisfies : A → Prop} :
    (cons first rest).Occurs satisfies ↔ satisfies first ∨ rest.Occurs satisfies := by
  constructor
  · rintro ⟨index, action, present, property⟩
    cases index with
    | zero => exact .inl ((Option.some.inj present).symm ▸ property)
    | succ i => exact .inr ⟨i, action, present, property⟩
  · rintro (property | ⟨i, action, present, property⟩)
    · exact ⟨0, first, rfl, property⟩
    · exact ⟨i + 1, action, present, property⟩

theorem occurs_prepend {actions : List A} {rest : Path A} {satisfies : A → Prop} :
    (prepend actions rest).Occurs satisfies ↔ (∃ a ∈ actions, satisfies a) ∨ rest.Occurs satisfies := by
  induction actions with
  | nil => simp
  | cons first actions ih => simp [occurs_cons, ih, or_assoc]

end Path

local notation "Act" => Action Role Label SortName
local notation "Linear" => Path (Action Role Label SortName)

/-- An input can cross only inputs from other participants. An output can
cross any input and outputs to other participants. -/
def Action.CanOvertake (early skipped : Act) : Prop :=
  match early.direction with
  | .receive => skipped.direction = .receive ∧ early.peer ≠ skipped.peer
  | .send => skipped.direction = .receive ∨ early.peer ≠ skipped.peer

/-- Equality of the direction/participant pairs that appear at any finite
index of the paths, corresponding to the paper's action sets. -/
def SameActions (left right : Linear) : Prop :=
  ∀ direction peer,
    left.Occurs (fun a => a.direction = direction ∧ a.peer = peer) ↔
      right.Occurs (fun a => a.direction = direction ∧ a.peer = peer)

private theorem occurs_skip_match (before : List Act) (action : Act) (after : Linear)
    (satisfies : Act → Prop) :
    (Path.prepend before (.cons action after)).Occurs satisfies ↔
      satisfies action ∨ (Path.prepend before after).Occurs satisfies := by
  simp only [Path.occurs_prepend, Path.occurs_cons]
  simp only [or_left_comm]

namespace Refinement

/-- One layer of single-input single-output refinement. The empty prefix
gives the same-action rules. A nonempty prefix must be legally overtaken and
preserve the continuation action set. Payload signatures are compared by equality. -/
inductive Rule (next : Linear → Linear → Prop) : Linear → Linear → Prop where
  | end : Rule next .end .end
  | matchAction (action : Act) (skipped : List Act) (left right : Linear) :
      (∀ prior ∈ skipped, action.CanOvertake prior) →
      (skipped ≠ [] → SameActions left (.prepend skipped right)) →
      next left (.prepend skipped right) →
      Rule next (.cons action left) (.prepend skipped (.cons action right))

theorem Rule.mono {rel rel' : Linear → Linear → Prop} {left right : Linear}
    (step : Rule rel left right) (implies : ∀ {a b}, rel a b → rel' a b) : Rule rel' left right := by
  cases step with
  | «end» => exact .end
  | matchAction action skipped left right legal preserves next =>
    exact .matchAction action skipped left right legal preserves (implies next)

end Refinement

/-- The coinductive refinement of linear paths (Definition 3.2 of
Ghilezan et al., specialized to equal payload signatures). -/
def Refines (left right : Linear) : Prop := Refinement.Rule Refines left right
coinductive_fixpoint monotonicity by
  intro first last implies left right step
  exact step.mono (fun next => implies _ _ next)

theorem Refines.step {left right : Linear} (related : Refines left right) :
    Refinement.Rule Refines left right := Refines.eq_1 left right ▸ related

theorem Refines.of_step {left right : Linear} (step : Refinement.Rule Refines left right) :
    Refines left right := (Refines.eq_1 left right).mpr step

theorem Refines.refl (path : Linear) : Refines path path := by
  apply Refines.coinduct (· = ·) ?_ path path rfl
  rintro first _ rfl
  cases head : first.atIndex 0 with
  | none =>
    rw [Path.eq_end head]
    exact .end
  | some action =>
    rw [Path.eq_cons head]
    exact .matchAction action [] first.tail first.tail (by simp) (by simp) rfl

theorem Refines.cons (action : Act) {left right : Linear} (related : Refines left right) :
    Refines (.cons action left) (.cons action right) :=
  .of_step (.matchAction action [] left right (by simp) (by simp) related)

/-- Every action executed by the refinement is present in the
reference, with its full signature. -/
theorem Refines.occurs_signature_forward {left right : Linear} {test : Act → Prop}
    (related : Refines left right) (occurs : left.Occurs test) : right.Occurs test := by
  obtain ⟨index, action, present, satisfies⟩ := occurs
  induction index generalizing left right with
  | zero =>
    cases related.step with
    | «end» => cases present
    | matchAction first skipped left right _ _ _ =>
      obtain rfl := Option.some.inj present
      exact (occurs_skip_match skipped first right test).mpr (.inl satisfies)
  | succ index ih =>
    cases related.step with
    | «end» => cases present
    | matchAction first skipped left right _ _ next =>
      exact (occurs_skip_match skipped first right test).mpr (.inr (ih next present))

/-- Refinement preserves the set of participant/direction pairs of the
entire path. At an anticipation this follows from its explicit side
condition, and at a direct match we can follow the occurrence one step. -/
private theorem Refines.occurs_forward {left right : Linear}
    (related : Refines left right) (index : Nat) {action : Act}
    (found : left.atIndex index = some action) {direction peer}
    (shape : action.direction = direction ∧ action.peer = peer) :
    right.Occurs (fun a => a.direction = direction ∧ a.peer = peer) := by
  induction index generalizing left right with
  | zero =>
    cases related.step with
    | «end» => cases found
    | matchAction first before left right _ _ _ =>
      obtain rfl := Option.some.inj found
      exact (occurs_skip_match before first right _).mpr (.inl shape)
  | succ index ih =>
    cases related.step with
    | «end» => cases found
    | matchAction first before left right _ keeps next =>
      apply (occurs_skip_match before first right _).mpr
      right
      by_cases direct : before = []
      · subst before
        exact ih next found
      · exact (keeps direct direction peer).mp ⟨index, action, found, shape⟩

private theorem Refines.occurs_backward {left right : Linear}
    (related : Refines left right) (index : Nat) {action : Act}
    (found : right.atIndex index = some action) {direction peer}
    (shape : action.direction = direction ∧ action.peer = peer) :
    left.Occurs (fun a => a.direction = direction ∧ a.peer = peer) := by
  induction index generalizing left right with
  | zero =>
    cases related.step with
    | «end» => cases found
    | matchAction first before left right _ keeps next =>
      apply Path.occurs_cons.mpr
      by_cases direct : before = []
      · subst before
        obtain rfl := Option.some.inj found
        exact .inl shape
      · have occurs : (Path.prepend before (.cons first right)).Occurs
            (fun a => a.direction = direction ∧ a.peer = peer) := ⟨0, action, found, shape⟩
        rcases (occurs_skip_match before first right _).mp occurs with same | later
        · exact .inl same
        · exact .inr ((keeps direct direction peer).mpr later)
  | succ index ih =>
    cases related.step with
    | «end» => cases found
    | matchAction first before left right _ keeps next =>
      apply Path.occurs_cons.mpr
      by_cases direct : before = []
      · subst before
        exact .inr (ih next found)
      · have occurs : (Path.prepend before (.cons first right)).Occurs
            (fun a => a.direction = direction ∧ a.peer = peer) := ⟨index + 1, action, found, shape⟩
        rcases (occurs_skip_match before first right _).mp occurs with same | later
        · exact .inl same
        · exact .inr ((keeps direct direction peer).mpr later)

theorem Refines.sameActions {left right : Linear} (related : Refines left right) :
    SameActions left right := by
  intro direction peer
  constructor
  · rintro ⟨index, action, found, shape⟩
    exact related.occurs_forward index found shape
  · rintro ⟨index, action, found, shape⟩
    exact related.occurs_backward index found shape

end Mpst.Scoped.Local.Async
