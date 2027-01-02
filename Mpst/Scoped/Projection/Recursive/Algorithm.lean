import Mpst.Scoped.Syntax.NoEndBinder
import Mpst.Scoped.Syntax.Local
import Mpst.Scoped.Async.Projection.Endpoint
import Mpst.Scoped.Syntax.Validation

namespace Mpst.Scoped

variable {Guard Role Label SortName : Type}

mutual
  /-- Every branch continuation is free of recursion binders and variables. -/
  def Term.recursionFree : {depth : Nat} → Term Guard Label SortName depth → Bool
    | _, .end => true
    | _, .mu _ | _, .var _ => false
    | _, .branch _ _ _ next rest => next.recursionFree && rest.recursionFree

  def Branches.recursionFree : {depth : Nat} → Branches Guard Label SortName depth → Bool
    | _, .nil => true
    | _, .cons _ _ next rest => next.recursionFree && rest.recursionFree
end

private theorem finite_selection {Guard : Type} [SizeOf Guard] {depth : Nat}
    {label : Label} {sorts : List SortName} {next : Term Guard Label SortName depth}
    {branches : Branches Guard Label SortName depth}
    (selected : branches.Selects label sorts next) (finite : branches.recursionFree) :
    next.recursionFree ∧ sizeOf next < sizeOf branches := by
  induction selected with
  | here =>
    exact ⟨(Bool.and_eq_true_iff.mp finite).1, by simp [Branches.cons.sizeOf_spec]; omega⟩
  | there _ ih =>
    obtain ⟨recursionFree, smaller⟩ := ih (Bool.and_eq_true_iff.mp finite).2
    exact ⟨recursionFree, by simp [Branches.cons.sizeOf_spec]; omega⟩

/-- A recursion-free endpoint step enters a smaller recursion-free continuation. -/
theorem Local.Step.finite_continuation [SizeOf Role] {source next : Local Role Label SortName 0} {direction : Direction} {peer : Role}
    {label : Label} {sorts : List SortName} (step : Local.Step direction peer label sorts source next)
    (finite : source.recursionFree) : next.recursionFree ∧ sizeOf next < sizeOf source := by
  cases step with
  | selectHead => exact ⟨(Bool.and_eq_true_iff.mp finite).1, by simp [Term.branch.sizeOf_spec]; omega⟩
  | selectTail choice =>
    obtain ⟨recursionFree, smaller⟩ := finite_selection choice (Bool.and_eq_true_iff.mp finite).2
    refine ⟨recursionFree, Nat.lt_trans smaller ?_⟩
    simp [Term.branch.sizeOf_spec] <;> omega
  | unfold _ => cases finite

abbrev BinderFlags (depth : Nat) := Fin depth → Bool

theorem extend_flags_mono {depth : Nat} {smaller larger : BinderFlags depth}
    (included : ∀ i, smaller i = true → larger i = true) (i : Fin (depth + 1)) :
    Fin.cases false smaller i = true → Fin.cases false larger i = true := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simpa only [Fin.cases_succ] using included j

private theorem Term.guardedFrom_mono : ∀ {depth : Nat} (term : Term Guard Label SortName depth)
    (smaller larger : BinderFlags depth), (∀ i, smaller i = true → larger i = true) →
    term.guardedFrom smaller = true → term.guardedFrom larger = true
  | _, .end, _, _, _, _ => rfl
  | _, .var index, _, _, included, guarded => included index guarded
  | _, .branch _ _ _ _ _, _, _, _, guarded => guarded
  | _, .mu body, smaller, larger, included, guarded => by
    rw [Term.guardedFrom] at guarded ⊢
    exact Term.guardedFrom_mono body _ _ (@extend_flags_mono _ smaller larger included) guarded

theorem Term.guarded_of_guardedFrom {depth : Nat} {term : Term Guard Label SortName depth}
    {flags : BinderFlags depth} (guarded : term.guardedFrom flags = true) : term.guarded :=
  term.guardedFrom_mono flags (fun _ => true) (fun _ _ => rfl) guarded

mutual
  private theorem Term.recursionFree_guardedFrom : ∀ {depth : Nat} (term : Term Guard Label SortName depth)
      (flags : BinderFlags depth), term.recursionFree = true → term.guardedFrom flags = true
    | _, .end, _, _ => rfl
    | _, .mu _, _, finite | _, .var _, _, finite => by cases finite
    | _, .branch _ _ _ first rest, _, finite => by
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp finite
      exact Bool.and_eq_true_iff.mpr
        ⟨Term.recursionFree_guardedFrom first _ head, Branches.recursionFree_guardedContinuations rest tail⟩

  private theorem Branches.recursionFree_guardedContinuations :
      ∀ {depth : Nat} (rest : Branches Guard Label SortName depth),
        rest.recursionFree = true → rest.guardedContinuations = true
    | _, .nil, _ => rfl
    | _, .cons _ _ next rest, finite => by
      obtain ⟨head, tail⟩ := Bool.and_eq_true_iff.mp finite
      exact Bool.and_eq_true_iff.mpr
        ⟨Term.recursionFree_guardedFrom next _ head, Branches.recursionFree_guardedContinuations rest tail⟩
end

theorem Term.recursionFree_guarded {depth : Nat} {term : Term Guard Label SortName depth}
    (finite : term.recursionFree) : term.guarded :=
  term.recursionFree_guardedFrom _ finite

namespace Local

/-- An endpoint contributes a send, a receive, or an unchanged state to
one atomic communication. -/
def RendezvousAt [DecidableEq Role] (action : Communication Role Label SortName) (role : Role)
    (before after : Local Role Label SortName 0) : Prop :=
  if role = action.sender then Step .send action.receiver action.label action.payloads before after
  else if role = action.receiver then Step .receive action.sender action.label action.payloads before after
  else after = before

/-- A synchronous communication advances the two participants together. -/
def ConfigStep [DecidableEq Role] (action : Communication Role Label SortName)
    (before after : Role → Local Role Label SortName 0) : Prop :=
  ∀ role, RendezvousAt action role (before role) (after role)

end Local

namespace Global

variable [DecidableEq Role]

local notation "G" => Scoped.Global Role Label SortName
local notation "L" => Scoped.Local Role Label SortName
local notation "GBranches" => Branches (Channel Role) Label SortName
local notation "LBranches" => Branches (Direction × Role) Label SortName

open Term (distinctLabels)
open Branches (distinctAlternatives)

namespace Projector

mutual
  -- Bound flags record whether a jump can lead to an action of the observer.
  -- At a binder, the least solution starts with its own flag set to false.
  def observes (role : Role) : {depth : Nat} → BinderFlags depth → G depth → Bool
    | _, _, .end => false
    | _, flags, .var index => flags index
    | _, flags, .mu body => observes role (Fin.cases false flags) body
    | _, flags, .branch channel _ _ next rest =>
      decide (role = channel.sender ∨ role = channel.receiver) ||
        observes role flags next || observesAlternatives role flags rest

  def observesAlternatives (role : Role) : {depth : Nat} →
      BinderFlags depth → GBranches depth → Bool
    | _, _, .nil => false
    | _, flags, .cons _ _ next rest => observes role flags next || observesAlternatives role flags rest
end

end Projector

open Projector

section Executable

variable [DecidableEq Label] [DecidableEq SortName]

namespace Projector

def allSame {depth : Nat} (first : L depth) : LBranches depth → Bool
  | .nil => true
  | .cons _ _ next rest => decide (first = next) && allSame first rest

def bindLocal {depth : Nat} (body : L (depth + 1)) : L depth :=
  match body with
  | .end => .end
  | .var index => Fin.cases (.mu body) .var index
  | _ => .mu body

def projectChoice {depth : Nat} (role : Role) (channel : Channel Role)
    (label : Label) (sorts : List SortName) (first : L depth) (rest : LBranches depth) : Option (L depth) :=
  if role = channel.sender then some (.branch (.send, channel.receiver) label sorts first rest)
  else if role = channel.receiver then some (.branch (.receive, channel.sender) label sorts first rest)
  else if allSame first rest then some first else none

mutual
  def projectBody (role : Role) : {depth : Nat} → G depth → Option (L depth)
    | _, .end => some .end
    | _, .var index => some (.var index)
    | _, .mu body =>
      if observes role (Fin.cases false (fun _ => true)) body then
        bindLocal <$> projectBody role body
      else some .end
    | _, .branch channel label sorts next rest => do
      let head ← projectBody role next
      let tail ← projectAlternatives role rest
      projectChoice role channel label sorts head tail

  def projectAlternatives (role : Role) : {depth : Nat} → GBranches depth → Option (LBranches depth)
    | _, .nil => some .nil
    | _, .cons label sorts next rest => do
      return .cons label sorts (← projectBody role next) (← projectAlternatives role rest)
end

end Projector

/-- Project guarded recursion with plain merge. An entirely unobservable loop
projects to termination. Every retained local back edge must be guarded by a
visible action. Free indices in an open input are treated as already guarded. -/
def projectRecursive {depth : Nat} (role : Role) (global : G depth) : Option (L depth) := do
  if !(global.guarded && distinctLabels global) then none
  else
    let localType ← projectBody role global
    if localType.guarded then some localType else none

theorem projectRecursive_success {role : Role} {depth : Nat}
    {global : G depth} {type : L depth} (success : projectRecursive role global = some type) :
    distinctLabels global = true ∧ projectBody role global = some type ∧ type.guarded := by
  by_cases valid : (global.guarded && distinctLabels global) = true
  · obtain ⟨_, distinct⟩ := Bool.and_eq_true_iff.mp valid
    cases candidate : projectBody role global with
    | none => simp [projectRecursive, valid, candidate] at success
    | some localType =>
      by_cases guarded : localType.guarded = true
      · have eq : type = localType := by simpa [projectRecursive, valid, candidate, guarded] using success.symm
        exact ⟨distinct, by simp [eq], by simpa [eq] using guarded⟩
      · simp [projectRecursive, valid, candidate, guarded] at success
  · simp [projectRecursive, valid] at success

omit [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] in
private theorem bindLocal_noEndBinder {d} {b : L (d+1)} (ok : b.NoEndBinder) :
    (bindLocal b).NoEndBinder := by
  cases b with
  | «end» => trivial
  | var i => cases i using Fin.cases <;> simp [bindLocal, Term.NoEndBinder]
  | branch | mu => exact ⟨by simp, ok⟩

theorem projectRecursive_noEndBinder {d} {r : Role} {g : G d} {a : L d}
    (pr : projectRecursive r g = some a) : a.NoEndBinder := by
  have body := (projectRecursive_success pr).2.1
  clear pr
  induction g using Term.rec
    (motive_2 := fun d gs => ∀ {as : LBranches d}, projectAlternatives r gs = some as →
      as.NoEndBinder) with
  | «end» | var => simp [projectBody] at body; subst a; trivial
  | mu _ ih =>
    simp only [projectBody] at body
    split at body
    · obtain ⟨_, found, rfl⟩ := Option.map_eq_some_iff.mp body
      exact bindLocal_noEndBinder (ih found)
    · cases body; trivial
  | branch _ _ _ _ _ ih tail =>
    simp only [projectBody, Option.bind_eq_bind, Option.bind_eq_some_iff] at body
    obtain ⟨_, first, _, rest, choice⟩ := body
    unfold projectChoice at choice
    split at choice
    · cases choice; exact ⟨ih first, tail rest⟩
    split at choice
    · cases choice; exact ⟨ih first, tail rest⟩
    split at choice
    · cases choice; exact ih first
    · cases choice
  | nil => rename_i as h; simp [projectAlternatives] at h; subst as; trivial
  | cons _ _ _ _ ih tail =>
    rename_i as h
    simp only [projectAlternatives, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, first, _, rest, rfl⟩ := h
    exact ⟨ih first, tail rest⟩

theorem projectRecursive_valid_input {depth : Nat} {role : Role} {global : G depth} {localType : L depth}
    (success : projectRecursive role global = some localType) : global.guarded ∧ global.distinctLabels := by
  by_cases valid : (global.guarded && global.distinctLabels) = true
  · exact Bool.and_eq_true_iff.mp valid
  · simp [projectRecursive, valid] at success

theorem projectRecursive_guarded {depth : Nat} {role : Role} {global : G depth} {localType : L depth}
    (success : projectRecursive role global = some localType) : localType.guarded :=
  (projectRecursive_success success).2.2

omit [DecidableEq Role] [DecidableEq SortName] in
private theorem bindLocal_distinct {d : Nat} {body : L (d+1)} (ok : body.distinctLabels) :
    (bindLocal body).distinctLabels := by
  cases body with
  | «end» => rfl
  | branch | mu => exact ok
  | var i => cases i using Fin.cases <;> rfl

mutual
  private theorem body_distinct {d : Nat} {g : G d} {a : L d} {r : Role}
      (valid : g.distinctLabels) (run : projectBody r g = some a) : a.distinctLabels := by
    cases g with
    | «end» | var => cases run; rfl
    | mu body =>
      simp only [projectBody] at run
      split at run
      · obtain ⟨_, child, rfl⟩ := Option.map_eq_some_iff.mp run
        exact bindLocal_distinct (body_distinct (g := body) valid child)
      · cases run; rfl
    | branch c l sorts g gs =>
      simp only [Term.distinctLabels, Bool.and_eq_true] at valid
      simp only [projectBody, Option.bind_eq_bind, Option.bind_eq_some_iff] at run
      obtain ⟨_, first, _, tail, choice⟩ := run
      have head := body_distinct valid.1.2 first
      obtain ⟨labels, rest⟩ := alternatives_distinct valid.2 tail
      unfold projectChoice at choice
      split at choice
      · cases choice; simp only [Term.distinctLabels, labels, head, rest, valid.1.1, Bool.and_self]
      · split at choice
        · cases choice; simp only [Term.distinctLabels, labels, head, rest, valid.1.1, Bool.and_self]
        · split at choice
          · cases choice; exact head
          · cases choice
  private theorem alternatives_distinct {d : Nat} {gs : GBranches d} {as' : LBranches d} {r : Role}
      (valid : gs.distinctAlternatives) (run : projectAlternatives r gs = some as') :
      as'.labels = gs.labels ∧ as'.distinctAlternatives := by
    cases gs with
    | nil => cases run; exact ⟨rfl, rfl⟩
    | cons =>
      simp only [Branches.distinctAlternatives, Bool.and_eq_true] at valid
      simp only [projectAlternatives, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at run
      obtain ⟨_, first, _, tail, rfl⟩ := run
      obtain ⟨labels, rest⟩ := alternatives_distinct valid.2 tail
      exact ⟨by simp [Branches.labels, labels], Bool.and_eq_true_iff.mpr ⟨body_distinct valid.1 first, rest⟩⟩
end

theorem projectRecursive_distinctLabels {d : Nat} {g : G d} {a : L d} {r : Role}
    (ok : projectRecursive r g = some a) : a.distinctLabels := by
  obtain ⟨valid, run, _⟩ := projectRecursive_success ok
  exact body_distinct valid run

end Executable

end Global

end Mpst.Scoped
