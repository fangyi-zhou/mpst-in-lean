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

private abbrev BinderFlags (depth : Nat) := Fin depth → Bool

private theorem extend_flags_mono {depth : Nat} {smaller larger : BinderFlags depth}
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

private theorem Term.guarded_of_guardedFrom {depth : Nat} {term : Term Guard Label SortName depth}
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

mutual
  -- Bound flags record whether a jump can lead to an action of the observer.
  -- At a binder, the least solution starts with its own flag set to false.
  private def observes (role : Role) : {depth : Nat} → BinderFlags depth → G depth → Bool
    | _, _, .end => false
    | _, flags, .var index => flags index
    | _, flags, .mu body => observes role (Fin.cases false flags) body
    | _, flags, .branch channel _ _ next rest =>
      decide (role = channel.sender ∨ role = channel.receiver) ||
        observes role flags next || observesAlternatives role flags rest

  private def observesAlternatives (role : Role) : {depth : Nat} →
      BinderFlags depth → GBranches depth → Bool
    | _, _, .nil => false
    | _, flags, .cons _ _ next rest => observes role flags next || observesAlternatives role flags rest
end

section Executable

variable [DecidableEq Label] [DecidableEq SortName]

private def allSame {depth : Nat} (first : L depth) : LBranches depth → Bool
  | .nil => true
  | .cons _ _ next rest => decide (first = next) && allSame first rest

private def bindLocal {depth : Nat} (body : L (depth + 1)) : L depth :=
  match body with
  | .end => .end
  | .var index => Fin.cases (.mu body) .var index
  | _ => .mu body

private def projectChoice {depth : Nat} (role : Role) (channel : Channel Role)
    (label : Label) (sorts : List SortName) (first : L depth) (rest : LBranches depth) : Option (L depth) :=
  if role = channel.sender then some (.branch (.send, channel.receiver) label sorts first rest)
  else if role = channel.receiver then some (.branch (.receive, channel.sender) label sorts first rest)
  else if allSame first rest then some first else none

mutual
  private def projectBody (role : Role) : {depth : Nat} → G depth → Option (L depth)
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

  private def projectAlternatives (role : Role) : {depth : Nat} → GBranches depth → Option (LBranches depth)
    | _, .nil => some .nil
    | _, .cons label sorts next rest => do
      return .cons label sorts (← projectBody role next) (← projectAlternatives role rest)
end

/-- Project guarded recursion with plain merge. An entirely unobservable loop
projects to termination. Every retained local back edge must be guarded by a
visible action. Free indices in an open input are treated as already guarded. -/
def projectRecursive {depth : Nat} (role : Role) (global : G depth) : Option (L depth) := do
  if !(global.guarded && distinctLabels global) then none
  else
    let localType ← projectBody role global
    if localType.guarded then some localType else none

private theorem projectRecursive_success {role : Role} {depth : Nat}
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

private theorem observes_liftRenaming {source target : Nat} (rho : Fin source → Fin target)
    (flags : BinderFlags target) :
    Fin.cases false flags ∘ liftRenaming rho = Fin.cases false (flags ∘ rho) := by
  funext index
  refine Fin.cases ?_ (fun _ => ?_) index <;> simp [Function.comp_def]

mutual
  private theorem observes_rename (role : Role) : ∀ {a b : Nat} (global : G a) (rho : Fin a → Fin b)
      (flags : BinderFlags b), observes role flags (global.rename rho) = observes role (flags ∘ rho) global
    | _, _, .end, _, _ => rfl
    | _, _, .var _, _, _ => rfl
    | _, _, .mu body, rho, flags => by
      simp only [Term.rename, observes, observes_rename role body, observes_liftRenaming]
    | _, _, .branch _ _ _ first rest, _, _ => by
      simp only [Term.rename, observes, observes_rename role first, observesAlternatives_rename role rest]

  private theorem observesAlternatives_rename (role : Role) : ∀ {a b : Nat} (rest : GBranches a)
      (rho : Fin a → Fin b) (flags : BinderFlags b),
      observesAlternatives role flags (rest.rename rho) = observesAlternatives role (flags ∘ rho) rest
    | _, _, .nil, _, _ => rfl
    | _, _, .cons _ _ next rest, _, _ => by
      simp only [Branches.rename, observesAlternatives, observes_rename role next, observesAlternatives_rename role rest]
end

private theorem observes_liftSubstitution (role : Role) {a b : Nat} (sigma : Fin a → G b)
    (flags : BinderFlags b) :
    (fun index => observes role (Fin.cases false flags) (liftSubstitution sigma index)) =
      Fin.cases false (fun index => observes role flags (sigma index)) := by
  funext index
  refine Fin.cases ?_ (fun i => ?_) index
  · rfl
  · simp only [liftSubstitution_succ, Fin.cases_succ, observes_rename]
    have same : Fin.cases false flags ∘ Fin.succ = flags := by
      funext older
      simp
    rw [same]

mutual
  private theorem observes_substitute (role : Role) : ∀ {a b : Nat} (global : G a) (sigma : Fin a → G b)
      (flags : BinderFlags b), observes role flags (global.substitute sigma) =
        observes role (fun index => observes role flags (sigma index)) global
    | _, _, .end, _, _ => rfl
    | _, _, .var _, _, _ => rfl
    | _, _, .mu body, _, _ => by
      simp only [Term.substitute, observes, observes_substitute role body, observes_liftSubstitution]
    | _, _, .branch _ _ _ first rest, _, _ => by
      simp only [Term.substitute, observes, observes_substitute role first, observesAlternatives_substitute role rest]

  private theorem observesAlternatives_substitute (role : Role) : ∀ {a b : Nat} (rest : GBranches a)
      (sigma : Fin a → G b) (flags : BinderFlags b),
      observesAlternatives role flags (rest.substitute sigma) =
        observesAlternatives role (fun index => observes role flags (sigma index)) rest
    | _, _, .nil, _, _ => rfl
    | _, _, .cons _ _ next rest, _, _ => by
      simp only [Branches.substitute, observesAlternatives, observes_substitute role next,
        observesAlternatives_substitute role rest]
end

mutual
  private theorem observes_mono (role : Role) : ∀ {depth : Nat} (global : G depth)
      (smaller larger : BinderFlags depth), (∀ i, smaller i = true → larger i = true) →
      observes role smaller global = true → observes role larger global = true
    | _, .end, _, _, _, found => found
    | _, .var index, _, _, included, found => included index found
    | _, .mu body, smaller, larger, included, found => by
      rw [observes] at found ⊢
      exact observes_mono role body _ _ (@extend_flags_mono _ smaller larger included) found
    | _, .branch _ _ _ first rest, smaller, larger, included, found => by
      simp only [observes, Bool.or_eq_true] at found ⊢
      rcases found with (head | first) | remaining
      · exact .inl (.inl head)
      · exact .inl (.inr (observes_mono role _ smaller larger included first))
      · exact .inr (observesAlternatives_mono role rest smaller larger included remaining)

  private theorem observesAlternatives_mono (role : Role) : ∀ {depth : Nat} (rest : GBranches depth)
      (smaller larger : BinderFlags depth), (∀ i, smaller i = true → larger i = true) →
      observesAlternatives role smaller rest = true → observesAlternatives role larger rest = true
    | _, .nil, _, _, _, found => found
    | _, .cons _ _ next rest, smaller, larger, included, found => by
      simp only [observesAlternatives, Bool.or_eq_true] at found ⊢
      exact found.imp (observes_mono role next smaller larger included)
        (observesAlternatives_mono role rest smaller larger included)
end

private theorem observes_unfold_invisible {depth : Nat} (role : Role) (body : G (depth + 1))
    (flags : BinderFlags depth) (invisible : observes role flags (.mu body) = false) :
    observes role flags body.unfold = false := by
  unfold Term.unfold
  rw [observes_substitute]
  have same : (fun index => observes role flags (Fin.cases (.mu body) Term.var index)) =
      Fin.cases false flags := by
    funext index
    refine Fin.cases ?_ (fun _ => ?_) index
    · exact invisible
    · simp only [Fin.cases_succ, observes]
  rw [same]
  exact invisible

private theorem observes_closed_invisible {depth : Nat} (role : Role) (body : G (depth + 1))
    (sigma : Fin depth → G 0)
    (unobservable : observes role (Fin.cases false (fun _ => true)) body = false) :
    observes role Fin.elim0 ((Term.mu body).substitute sigma) = false := by
  rw [observes_substitute, observes]
  cases found : observes role (Fin.cases false (fun index => observes role Fin.elim0 (sigma index))) body
  · rfl
  · have smaller : ∀ index, Fin.cases false (fun i => observes role Fin.elim0 (sigma i)) index = true →
        Fin.cases false (fun _ => true) index = true := by
      intro index
      refine Fin.cases ?_ (fun _ => ?_) index <;> simp
    have impossible := observes_mono role body _ _ smaller found
    rw [unobservable] at impossible
    cases impossible

private theorem at_initial_invisible {n : Nat} {role : Fin n} :
    ∀ {depth : Nat} (rest : Scoped.Branches (Channel (Fin n)) Label SortName depth)
      (flags : BinderFlags depth) {label : Label} {sorts : List SortName}
      {next : Async.State (Fin n) Label SortName depth} {index : Nat},
      Async.At label sorts next index (Async.initialAlternatives rest) →
      observesAlternatives role flags rest = false →
      ∃ global, Async.initial global = next ∧ observes role flags global = false
  | _, .nil, _, _, _, _, _, selected, _ => nomatch selected
  | _, .cons _ _ first rest, flags, _, _, _, _, selected, silent => by
    simp only [observesAlternatives, Bool.or_eq_false_iff] at silent
    cases selected with
    | here => exact ⟨first, rfl, silent.1⟩
    | there picked => exact at_initial_invisible rest flags picked silent.2

private theorem initial_absent {n : Nat} {role : Fin n} {global : Scoped.Global (Fin n) Label SortName 0}
    (invisible : observes role Fin.elim0 global = false) : ¬ Async.Participates role (Async.initial global) := by
  have excludes : ∀ {runtime}, Async.Participates role runtime →
      ∀ original : Scoped.Global (Fin n) Label SortName 0, Async.initial original = runtime →
        observes role Fin.elim0 original = false → False := by
    intro runtime visible
    induction visible with
    | ready participant =>
      intro original same silent
      cases original <;> simp only [Async.initial] at same
      case branch channel label sorts next rest =>
        cases same
        simp [observes, participant] at silent
      all_goals cases same
    | pending =>
      intro original same _
      cases original <;> cases same
    | @underReady _ _ _ _ label sorts _ _ _ selected _ ih =>
      intro original same silent
      cases original <;> simp only [Async.initial] at same
      case branch channel _ _ first rest =>
        cases same
        simp only [observes, Bool.or_eq_false_iff] at silent
        have branches : observesAlternatives role Fin.elim0 (.cons label sorts first rest) = false :=
          Bool.or_eq_false_iff.mpr ⟨silent.1.2, silent.2⟩
        obtain ⟨global, initialized, unseen⟩ := at_initial_invisible _ Fin.elim0 selected branches
        exact ih global initialized unseen
      all_goals cases same
    | underPending =>
      intro original same _
      cases original <;> cases same
    | unfold _ ih =>
      intro original same silent
      cases original <;> simp only [Async.initial] at same
      case mu body =>
        cases same
        exact ih body.unfold (Async.initial_unfold body) (observes_unfold_invisible role body Fin.elim0 silent)
      all_goals cases same
  exact fun visible => excludes visible global rfl invisible

section RuntimeProjection

variable {n : Nat} [DecidableEq Label] [DecidableEq SortName]

local notation "CGlobal" => Scoped.Global (Fin n) Label SortName
local notation "CLocal" => Scoped.Local (Fin n) Label SortName
local notation "CGBranches" => Branches (Channel (Fin n)) Label SortName
local notation "CLBranches" => Branches (Direction × Fin n) Label SortName
local notation "Runtime" => Async.State (Fin n) Label SortName 0

/-- Closure environments associate the same lexical binder with its closed
global type and the closure of its computed local projection. -/
private inductive ProjectionContext (role : Fin n) : {depth : Nat} →
    (Fin depth → CGlobal 0) → (Fin depth → CLocal 0) → Prop where
  | empty : ProjectionContext role Fin.elim0 Fin.elim0
  | extend {depth : Nat} {globals : Fin depth → CGlobal 0} {locals : Fin depth → CLocal 0}
      {body : CGlobal (depth + 1)} {type : CLocal depth} :
      ProjectionContext role globals locals →
      distinctLabels (Term.mu body) = true →
      projectBody role (.mu body) = some type →
      type.guarded →
      ProjectionContext role
        (Fin.cases ((Term.mu body).substitute globals) globals)
        (Fin.cases (type.substitute locals) locals)

private def ProjectionCandidate (role : Fin n) (runtime : Runtime) (endpoint : CLocal 0) : Prop :=
  ∃ (depth : Nat) (global : CGlobal depth) (type : CLocal depth)
    (globals : Fin depth → CGlobal 0) (locals : Fin depth → CLocal 0),
    ProjectionContext role globals locals ∧ distinctLabels global = true ∧
      projectBody role global = some type ∧ type.guarded ∧
      runtime = Async.initial (global.substitute globals) ∧ endpoint = type.substitute locals

private def ProjectsHeadFor (role : Fin n) (runtime : Runtime) (endpoint : CLocal 0) : Prop :=
  ∃ head, Local.Exposes endpoint head ∧ Async.HeadProjection role (ProjectionCandidate role) runtime head

private def ExposedBindings (role : Fin n) {depth : Nat} (flags : BinderFlags depth)
    (globals : Fin depth → CGlobal 0) (locals : Fin depth → CLocal 0) : Prop :=
  ∀ index, flags index = true → ProjectsHeadFor role (Async.initial (globals index)) (locals index)

private theorem ExposedBindings.extend {role : Fin n} {depth : Nat} {flags : BinderFlags depth}
    {globals : Fin depth → CGlobal 0} {locals : Fin depth → CLocal 0}
    (available : ExposedBindings role flags globals locals) (global : CGlobal 0) (type : CLocal 0) :
    ExposedBindings role (Fin.cases false flags) (Fin.cases global globals) (Fin.cases type locals) := by
  intro index
  refine Fin.cases ?_ (fun earlier => ?_) index
  · simp
  · simpa only [Fin.cases_succ] using available earlier

omit [DecidableEq Label] [DecidableEq SortName] in
private theorem bindLocal_body_guarded {depth : Nat} (body : CLocal (depth + 1))
    (flags : BinderFlags depth) (guarded : (bindLocal body).guardedFrom flags = true) :
    body.guardedFrom (Fin.cases false flags) = true := by
  cases body with
  | «end» => rfl
  | branch | mu => exact guarded
  | var index =>
    refine Fin.cases ?_ (fun i => ?_) index guarded
    · intro wrong
      exact wrong
    · intro valid
      simpa [bindLocal, Term.guardedFrom] using valid

omit [DecidableEq Label] [DecidableEq SortName] in
private theorem bindLocal_exposes {depth : Nat} (body : CLocal (depth + 1))
    (locals : Fin depth → CLocal 0) {head : CLocal 0}
    (view : Local.Exposes (body.substitute (Fin.cases ((bindLocal body).substitute locals) locals)) head) :
    Local.Exposes ((bindLocal body).substitute locals) head := by
  have recursive {body : CLocal (depth + 1)} (kept : bindLocal body = .mu body)
      (view : Local.Exposes (body.substitute (Fin.cases ((bindLocal body).substitute locals) locals)) head) :
      Local.Exposes ((bindLocal body).substitute locals) head := by
    rw [kept] at view ⊢
    apply Local.Exposes.unfold
    rw [Term.unfold_liftSubstitution]
    exact view
  cases body with
  | «end» => exact view
  | branch | mu => exact recursive rfl view
  | var index =>
    refine Fin.cases ?_ (fun i => ?_) index view
    · intro view
      exact recursive rfl view
    · intro view
      simpa [bindLocal, Term.substitute] using view

omit [DecidableEq Label] [DecidableEq SortName] in
private theorem unfold_initial_closure {depth : Nat} (body : CGlobal (depth + 1))
    (globals : Fin depth → CGlobal 0) :
    (Async.initial (body.substitute (liftSubstitution globals))).unfold =
      Async.initial (body.substitute (Fin.cases ((Term.mu body).substitute globals) globals)) := by
  rw [← Async.initial_unfold, Term.unfold_liftSubstitution]
  rfl

private theorem projectAlternatives_cons {role : Fin n} {depth : Nat} {label : Label} {sorts : List SortName}
    {first : CGlobal depth} {rest : CGBranches depth} {types : CLBranches depth}
    (success : projectAlternatives role (.cons label sorts first rest) = some types) :
    ∃ firstType restTypes, projectBody role first = some firstType ∧
      projectAlternatives role rest = some restTypes ∧ types = .cons label sorts firstType restTypes := by
  cases firstRun : projectBody role first with
  | none => simp [projectAlternatives, firstRun] at success
  | some firstType =>
    cases restRun : projectAlternatives role rest with
    | none => simp [projectAlternatives, firstRun, restRun] at success
    | some restTypes =>
      exact ⟨_, _, rfl, rfl, by simpa [projectAlternatives, firstRun, restRun] using success.symm⟩

private theorem allSame_cons {depth : Nat} {first other : CLocal depth}
    {label : Label} {sorts : List SortName} {rest : CLBranches depth}
    (checked : allSame first (.cons label sorts other rest) = true) :
    first = other ∧ allSame first rest = true := by
  simp only [allSame, Bool.and_eq_true, decide_eq_true_eq] at checked
  exact checked

private theorem candidate_branches (role : Fin n) : ∀ {depth : Nat} (rest : CGBranches depth)
    {types : CLBranches depth} {globals : Fin depth → CGlobal 0} {locals : Fin depth → CLocal 0},
    ProjectionContext role globals locals →
    distinctAlternatives rest = true → projectAlternatives role rest = some types →
    types.guardedContinuations = true →
    Async.BranchProjection (ProjectionCandidate role) (Async.initialAlternatives (rest.substitute globals))
      (types.substitute locals)
  | _, .nil, _, _, _, _, _, success, _ => by
    have typesEq : Branches.nil = _ := Option.some.inj success
    cases typesEq
    exact .nil
  | _, .cons _ _ first rest, _, _, _, scope, distinct, success, guarded => by
    obtain ⟨firstType, restTypes, firstRun, restRun, rfl⟩ := projectAlternatives_cons success
    simp only [distinctAlternatives, Bool.and_eq_true] at distinct
    simp only [Branches.guardedContinuations, Bool.and_eq_true] at guarded
    exact .cons
      ⟨_, first, firstType, _, _, scope, distinct.1, firstRun, guarded.1, rfl, rfl⟩
      (candidate_branches role rest scope distinct.2 restRun guarded.2)

omit [DecidableEq Label] [DecidableEq SortName] in
private theorem initialized_closed_labels : ∀ {depth : Nat} (rest : CGBranches depth)
    (globals : Fin depth → CGlobal 0),
    (Async.initialAlternatives (rest.substitute globals)).labels = rest.labels
  | _, .nil, _ => rfl
  | _, .cons _ _ _ rest, globals => by
    simp only [Branches.substitute, Async.initialAlternatives, Branches.labels, initialized_closed_labels rest globals]

mutual
  private theorem projectBody_head (role : Fin n) : ∀ {depth : Nat} (global : CGlobal depth)
      {type : CLocal depth} {globals : Fin depth → CGlobal 0} {locals : Fin depth → CLocal 0}
      {flags : BinderFlags depth},
      ProjectionContext role globals locals → ExposedBindings role flags globals locals →
      distinctLabels global = true → projectBody role global = some type →
      type.guardedFrom flags = true →
      ProjectsHeadFor role (Async.initial (global.substitute globals)) (type.substitute locals)
    | _, .end, type, _, _, _, _, _, _, projected, _ => by
      have eq : type = .end := (Option.some.inj projected).symm
      subst type
      exact ⟨.end, .end, .absent (fun seen => nomatch seen)⟩
    | _, .var index, type, _, _, _, _, available, _, projected, guarded => by
      have eq : type = .var index := (Option.some.inj projected).symm
      subst type
      rw [Term.guardedFrom] at guarded
      exact available index guarded
    | _, .mu body, type, globals, locals, flags, scope, available, distinct, projected, guarded => by
      cases observesBody : observes role (Fin.cases false (fun _ => true)) body
      · have eq : type = .end := by simpa [projectBody, observesBody] using projected.symm
        subst type
        exact ⟨.end, .end, .absent (initial_absent (observes_closed_invisible role body globals observesBody))⟩
      · cases bodyRun : projectBody role body with
        | none => simp [projectBody, observesBody, bodyRun] at projected
        | some bodyType =>
          have eq : type = bindLocal bodyType := by simpa [projectBody, observesBody, bodyRun] using projected.symm
          subst type
          have nested := ProjectionContext.extend scope distinct projected (Term.guarded_of_guardedFrom guarded)
          have ancestorHeads := available.extend ((Term.mu body).substitute globals)
            ((bindLocal bodyType).substitute locals)
          have innerGuard := bindLocal_body_guarded bodyType flags guarded
          have innerDistinct : distinctLabels body = true := by simpa only [distinctLabels] using distinct
          obtain ⟨head, exposed, projectedHead⟩ :=
            projectBody_head role body nested ancestorHeads innerDistinct bodyRun innerGuard
          refine ⟨head, bindLocal_exposes bodyType locals exposed, ?_⟩
          change Async.HeadProjection role (ProjectionCandidate role)
            (.mu (Async.initial (body.substitute (liftSubstitution globals)))) head
          apply Async.HeadProjection.unfold
          rw [unfold_initial_closure]
          exact projectedHead
    | _, .branch channel label sorts first rest, type, globals, locals, flags, scope, available, distinct,
        projected, guarded => by
      cases firstRun : projectBody role first with
      | none => simp [projectBody, firstRun] at projected
      | some firstType =>
        cases restRun : projectAlternatives role rest with
        | none => simp [projectBody, firstRun, restRun] at projected
        | some restTypes =>
          simp only [distinctLabels, Bool.and_eq_true, decide_eq_true_eq] at distinct
          have initializedDistinct : (label :: (Async.initialAlternatives (rest.substitute globals)).labels).Nodup :=
            by simpa only [initialized_closed_labels] using distinct.1.1
          have children (checked : firstType.guarded ∧ restTypes.guardedContinuations = true) :
              Async.BranchProjection (ProjectionCandidate role)
                (.cons label sorts (Async.initial (first.substitute globals))
                  (Async.initialAlternatives (rest.substitute globals)))
                (.cons label sorts (firstType.substitute locals) (restTypes.substitute locals)) := .cons
            ⟨_, first, firstType, _, _, scope, distinct.1.2, firstRun, checked.1, rfl, rfl⟩
            (candidate_branches role rest scope distinct.2 restRun checked.2)
          simp only [projectBody, firstRun, restRun] at projected
          change (if role = channel.sender then some (.branch (.send, channel.receiver) label sorts firstType restTypes)
            else if role = channel.receiver then some (.branch (.receive, channel.sender) label sorts firstType restTypes)
            else if allSame firstType restTypes then some firstType else none) = some type at projected
          by_cases sender : role = channel.sender
          · rw [ite_eq_left sender, Option.some.injEq] at projected
            subst type
            simp only [Term.guardedFrom, Bool.and_eq_true] at guarded
            exact ⟨_, .branch, .readySend sender initializedDistinct (children guarded)⟩
          · by_cases receiver : role = channel.receiver
            · rw [ite_eq_right sender, ite_eq_left receiver, Option.some.injEq] at projected
              subst type
              simp only [Term.guardedFrom, Bool.and_eq_true] at guarded
              exact ⟨_, .branch, .readyReceive receiver initializedDistinct (children guarded)⟩
            · cases merge : allSame firstType restTypes
              · simp [sender, receiver, merge] at projected
              · have eq : type = firstType :=
                  by simpa [sender, receiver, merge] using projected.symm
                subst type
                obtain ⟨head, exposed, projectHead⟩ :=
                  projectBody_head role first scope available distinct.1.2 firstRun guarded
                refine ⟨head, exposed, Async.HeadProjection.readyHidden sender receiver ?_⟩
                intro _ _ _ _ selected
                cases selected with
                | here => exact projectHead
                | there chosen =>
                  exact projectAlternatives_head role rest scope available distinct.2 restRun merge guarded exposed chosen

  private theorem projectAlternatives_head (role : Fin n) : ∀ {depth : Nat} (rest : CGBranches depth)
      {types : CLBranches depth} {common : CLocal depth} {globals : Fin depth → CGlobal 0}
      {locals : Fin depth → CLocal 0} {flags : BinderFlags depth} {head : CLocal 0},
      ProjectionContext role globals locals → ExposedBindings role flags globals locals →
      distinctAlternatives rest = true → projectAlternatives role rest = some types →
      allSame common types = true → common.guardedFrom flags = true →
      Local.Exposes (common.substitute locals) head →
      ∀ {label sorts next index}, Async.At label sorts next index (Async.initialAlternatives (rest.substitute globals)) →
        Async.HeadProjection role (ProjectionCandidate role) next head
    | _, .nil, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, selected => nomatch selected
    | _, .cons _ _ first rest, _, common, _, _, _, _, scope, available, distinct, projected, merge,
        guarded, exposed, _, _, _, _, selected => by
      obtain ⟨firstType, _, firstRun, restRun, rfl⟩ := projectAlternatives_cons projected
      obtain ⟨sameType, sameRest⟩ := allSame_cons merge
      subst firstType
      simp only [distinctAlternatives, Bool.and_eq_true] at distinct
      cases selected with
      | here =>
        obtain ⟨_, alternativeExposure, alternativeHead⟩ :=
          projectBody_head role first scope available distinct.1 firstRun guarded
        exact alternativeExposure.unique exposed ▸ alternativeHead
      | there chosen =>
        exact projectAlternatives_head role rest scope available distinct.2 restRun sameRest guarded exposed chosen
end

private theorem context_exposes {role : Fin n} {depth : Nat} {globals : Fin depth → CGlobal 0}
    {locals : Fin depth → CLocal 0} (context : ProjectionContext role globals locals) :
    ExposedBindings role (fun _ => true) globals locals := by
  induction context with
  | empty =>
    intro index
    exact index.elim0
  | @extend _ _ _ body type context distinct projected guarded ih =>
    intro index
    refine Fin.cases ?_ (fun previous => ?_) index
    · intro _
      exact projectBody_head role (.mu body) context ih distinct projected guarded
    · intro _
      simpa only [Fin.cases_succ] using ih previous rfl

private theorem projection_candidate_projects {role : Fin n} {global : Runtime} {type : CLocal 0}
    (candidate : ProjectionCandidate role global type) : Async.Projects role global type := by
  apply Async.Projects.coinduct role (ProjectionCandidate role) ?_ global type candidate
  rintro _ _ ⟨_, global, _, _, _, context, distinct, projected, guarded, rfl, rfl⟩
  exact projectBody_head role global context (context_exposes context) distinct projected guarded

/-- Successful executable guarded projection agrees with the runtime projection
used by the asynchronous simulations, including the initial closed binders. -/
theorem projectRecursive_async {role : Fin n} {global : CGlobal 0} {type : CLocal 0}
    (success : projectRecursive role global = some type) : Async.Projects role (Async.initial global) type := by
  obtain ⟨distinct, projected, guarded⟩ := projectRecursive_success success
  apply projection_candidate_projects
  exact ⟨0, global, type, Fin.elim0, Fin.elim0, .empty, distinct, projected, guarded,
    by rw [Term.substitute_closed], by rw [Term.substitute_closed]⟩

end RuntimeProjection

section ScopedSynchronousProjection

variable [DecidableEq Label] [DecidableEq SortName]

local notation "Action" => Communication Role Label SortName

private theorem project_body_branch {role : Role} {channel : Channel Role}
    {label : Label} {sorts : List SortName} {first : G 0} {rest : GBranches 0} {result : L 0}
    (success : projectBody role (.branch channel label sorts first rest) = some result) :
    ∃ head tail, projectBody role first = some head ∧ projectAlternatives role rest = some tail ∧
      projectChoice role channel label sorts head tail = some result := by
  simp only [projectBody, Option.bind_eq_bind, Option.bind_eq_some_iff] at success
  obtain ⟨head, firstRun, tail, restRun, combined⟩ := success
  exact ⟨head, tail, firstRun, restRun, combined⟩

private theorem project_alternatives_aligned (role : Role) :
    ∀ {rest : GBranches 0} {types : LBranches 0},
      projectAlternatives role rest = some types ↔
        Async.BranchProjection (fun global localType => projectBody role global = some localType) rest types
  | .nil, types => by
    constructor
    · intro success
      change some .nil = some types at success
      cases success
      exact .nil
    · intro aligned
      cases aligned
      rfl
  | .cons label sorts first rest, types => by
    constructor
    · intro success
      simp only [projectAlternatives, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at success
      obtain ⟨head, firstRun, tail, restRun, rfl⟩ := success
      exact .cons firstRun ((project_alternatives_aligned role).mp restRun)
    · intro aligned
      cases aligned with
      | cons head tail =>
        simp only [projectAlternatives, head, (project_alternatives_aligned role).mpr tail]
        rfl

omit [DecidableEq SortName] in
private theorem selected_valid {l : Label} {args : List SortName} {guard : Type}
    {next : Term guard Label SortName 0} {rest}
    (chosen : Branches.Selects l args next rest)
    (valid : rest.guarded ∧ rest.distinctAlternatives) :
    next.guarded ∧ next.distinctLabels := by
  induction chosen with
  | here =>
    simp only [Branches.guarded_cons, Branches.distinctAlternatives, Bool.and_eq_true] at valid
    exact ⟨valid.1.1, valid.2.1⟩
  | there _ ih =>
    simp only [Branches.guarded_cons, Branches.distinctAlternatives, Bool.and_eq_true] at valid
    exact ih ⟨valid.1.2, valid.2.2⟩

/-- Projecting a closed input and then selecting one branch gives the same
    continuation as projecting that branch on its own, even under recursion. -/
theorem projectRecursive_receiver {c : Channel Role} {l k : Label} {args sorts : List SortName}
    {first next : G 0} {rest : GBranches 0} {endpoint : L 0}
    (ok : projectRecursive c.receiver (.branch c l sorts first rest) = some endpoint)
    (unique : endpoint.distinctLabels)
    (pos : Branches.Selects k args next (.cons l sorts first rest)) :
    ∃ b, Local.Step .receive c.sender k args endpoint b ∧
      projectRecursive c.receiver next = some b ∧ b.distinctLabels := by
  obtain ⟨guarded, distinct⟩ := projectRecursive_valid_input ok
  obtain ⟨_, body, localGuarded⟩ := projectRecursive_success ok
  obtain ⟨head, tail, firstRun, restRun, choice⟩ := project_body_branch body
  simp [projectChoice, c.distinct.symm] at choice
  subst endpoint
  have aligned : Async.BranchProjection (fun g t => projectBody c.receiver g = some t)
      (.cons l sorts first rest) (.cons l sorts head tail) :=
    .cons firstRun ((project_alternatives_aligned _).mp restRun)
  obtain ⟨b, picked, bodyNext⟩ := aligned.selection pos
  simp only [Term.distinctLabels, Bool.and_eq_true] at distinct unique
  obtain ⟨gg, gd⟩ := selected_valid pos ⟨guarded, by
    simpa only [Branches.distinctAlternatives, Bool.and_eq_true] using And.intro distinct.1.2 distinct.2⟩
  obtain ⟨lg, ld⟩ := selected_valid picked ⟨localGuarded, by
    simpa only [Branches.distinctAlternatives, Bool.and_eq_true] using And.intro unique.1.2 unique.2⟩
  refine ⟨b, ?_, ?_, ld⟩
  · cases picked with
    | here => exact .selectHead
    | there sel => exact .selectTail sel
  · simp [projectRecursive, gg, gd, bodyNext, lg]

/-- A projected output comes from a source branch with the same payloads.
    Its continuation is the standalone projection of the chosen branch. -/
theorem projectRecursive_sender {c : Channel Role} {l k : Label} {args sorts : List SortName}
    {first : G 0} {rest : GBranches 0} {endpoint b : L 0} {peer}
    (ok : projectRecursive c.sender (.branch c l sorts first rest) = some endpoint)
    (unique : endpoint.distinctLabels)
    (out : Local.Step .send peer k args endpoint b) :
    peer = c.receiver ∧ ∃ next, Branches.Selects k args next (.cons l sorts first rest) ∧
      projectRecursive c.sender next = some b ∧ b.distinctLabels := by
  obtain ⟨guarded, distinct⟩ := projectRecursive_valid_input ok
  obtain ⟨_, body, localGuarded⟩ := projectRecursive_success ok
  obtain ⟨head, tail, firstRun, restRun, choice⟩ := project_body_branch body
  simp [projectChoice] at choice
  subst endpoint
  have aligned : Async.BranchProjection (fun g t => projectBody c.sender g = some t)
      (.cons l sorts first rest) (.cons l sorts head tail) :=
    .cons firstRun ((project_alternatives_aligned _).mp restRun)
  have pair : peer = c.receiver ∧ Branches.Selects k args b (.cons l sorts head tail) := by
    cases out with
    | selectHead => exact ⟨rfl, .here⟩
    | selectTail sel => exact ⟨rfl, .there sel⟩
  obtain ⟨next, pos, bodyNext⟩ := aligned.symm.selection pair.2
  simp only [Term.distinctLabels, Bool.and_eq_true] at distinct unique
  obtain ⟨gg, gd⟩ := selected_valid pos ⟨guarded, by
    simpa only [Branches.distinctAlternatives, Bool.and_eq_true] using And.intro distinct.1.2 distinct.2⟩
  obtain ⟨lg, ld⟩ := selected_valid pair.2 ⟨localGuarded, by
    simpa only [Branches.distinctAlternatives, Bool.and_eq_true] using And.intro unique.1.2 unique.2⟩
  exact ⟨pair.1, next, pos, by simp [projectRecursive, gg, gd, bodyNext, lg], ld⟩

theorem projectRecursive_output_ready {c : Channel Role} {l : Label} {sorts : List SortName}
    {first : G 0} {rest : GBranches 0} {endpoint : L 0}
    (ok : projectRecursive c.sender (.branch c l sorts first rest) = some endpoint) :
    ∃ b, Local.Step .send c.receiver l sorts endpoint b := by
  obtain ⟨_, body, _⟩ := projectRecursive_success ok
  obtain ⟨_, _, _, _, choice⟩ := project_body_branch body
  simp [projectChoice] at choice
  subst endpoint
  exact ⟨_, .selectHead⟩

private theorem same_selected {l k : Label} {args sorts : List SortName}
    {head next : L 0} {tail : LBranches 0}
    (same : allSame head tail) (sel : Branches.Selects k args next (.cons l sorts head tail)) :
    next = head := by
  cases sel with
  | here => rfl
  | there rest =>
    induction rest with
    | here => simp [allSame] at same; exact same.1.symm
    | there _ ih => simp [allSame] at same; exact ih same.2

theorem projectRecursive_idle {role : Role} {c : Channel Role} {l k : Label} {args sorts : List SortName}
    {first next : G 0} {rest : GBranches 0} {endpoint : L 0}
    (ok : projectRecursive role (.branch c l sorts first rest) = some endpoint)
    (other : role ≠ c.sender) (idle : role ≠ c.receiver)
    (pos : Branches.Selects k args next (.cons l sorts first rest)) :
    projectRecursive role next = some endpoint := by
  obtain ⟨guarded, distinct⟩ := projectRecursive_valid_input ok
  obtain ⟨_, body, localGuarded⟩ := projectRecursive_success ok
  obtain ⟨head, tail, firstRun, restRun, choice⟩ := project_body_branch body
  simp [projectChoice, other, idle] at choice
  have aligned : Async.BranchProjection (fun g t => projectBody role g = some t)
      (.cons l sorts first rest) (.cons l sorts head tail) :=
    .cons firstRun ((project_alternatives_aligned _).mp restRun)
  obtain ⟨_, picked, bodyNext⟩ := aligned.selection pos
  simp only [Term.distinctLabels, Bool.and_eq_true] at distinct
  obtain ⟨gg, gd⟩ := selected_valid pos ⟨guarded, by
    simpa only [Branches.distinctAlternatives, Bool.and_eq_true] using And.intro distinct.1.2 distinct.2⟩
  rw [same_selected choice.1 picked, choice.2] at bodyNext
  simp [projectRecursive, gg, gd, bodyNext, localGuarded]

private theorem project_body_choice_of_aligned {role : Role} {channel : Channel Role}
    {label : Label} {sorts : List SortName} {first : G 0} {rest : GBranches 0}
    {head : L 0} {tail : LBranches 0} {result : L 0}
    (firstRun : projectBody role first = some head)
    (tailRun : Async.BranchProjection (fun global localType => projectBody role global = some localType) rest tail)
    (combined : projectChoice role channel label sorts head tail = some result) :
    projectBody role (.branch channel label sorts first rest) = some result := by
  rw [projectBody, firstRun, (project_alternatives_aligned role).mpr tailRun]
  exact combined

mutual
  private theorem finite_body_labels (role : Role) :
      ∀ (global : G 0) {localType : L 0}, global.recursionFree → global.distinctLabels →
        projectBody role global = some localType → localType.recursionFree ∧ localType.distinctLabels
    | .end, _, _, _, success => by cases success; exact ⟨rfl, rfl⟩
    | .mu _, _, finite, _, _ => by cases finite
    | .var index, _, _, _, _ => index.elim0
    | .branch channel label sorts first rest, _, finite, valid, success => by
      obtain ⟨head, tail, firstRun, restRun, combined⟩ := project_body_branch success
      obtain ⟨firstFinite, restFinite⟩ := Bool.and_eq_true_iff.mp finite
      simp only [Term.distinctLabels, Bool.and_eq_true, decide_eq_true_eq] at valid
      obtain ⟨⟨labels, firstValid⟩, restValid⟩ := valid
      have headValid := finite_body_labels role first firstFinite firstValid firstRun
      have tailValid := finite_alternative_labels role rest restFinite restValid ((project_alternatives_aligned role).mp restRun)
      have labelsMatch := ((project_alternatives_aligned role).mp restRun).labels
      have visible (guard : Direction × Role) :
          (Term.branch guard label sorts head tail).recursionFree ∧
            (Term.branch guard label sorts head tail).distinctLabels := by
        simp only [Term.recursionFree, Term.distinctLabels, Bool.and_eq_true, decide_eq_true_eq, ← labelsMatch]
        exact ⟨⟨headValid.1, tailValid.1⟩, ⟨⟨labels, headValid.2⟩, tailValid.2⟩⟩
      unfold projectChoice at combined
      split at combined
      · cases combined
        exact visible _
      · split at combined
        · cases combined
          exact visible _
        · split at combined
          · cases combined
            exact headValid
          · cases combined

  private theorem finite_alternative_labels (role : Role) :
      ∀ (rest : GBranches 0) {types : LBranches 0}, rest.recursionFree → rest.distinctAlternatives →
        Async.BranchProjection (fun global localType => projectBody role global = some localType) rest types →
        types.recursionFree ∧ types.distinctAlternatives
    | .nil, _, _, _, relation => by cases relation; exact ⟨rfl, rfl⟩
    | .cons _ _ first rest, _, finite, valid, relation => by
      cases relation with
      | cons head tail =>
        obtain ⟨firstFinite, restFinite⟩ := Bool.and_eq_true_iff.mp finite
        obtain ⟨firstDistinct, restDistinct⟩ := Bool.and_eq_true_iff.mp valid
        obtain ⟨headFinite, headValid⟩ := finite_body_labels role first firstFinite firstDistinct head
        obtain ⟨tailFinite, tailValid⟩ := finite_alternative_labels role rest restFinite restDistinct tail
        exact ⟨Bool.and_eq_true_iff.mpr ⟨headFinite, tailFinite⟩,
          Bool.and_eq_true_iff.mpr ⟨headValid, tailValid⟩⟩
end

private theorem allSame_select {common next : L 0} {label : Label} {sorts : List SortName}
    {rest : LBranches 0} (same : allSame common rest) (selected : rest.Selects label sorts next) :
    next = common := by
  induction selected with
  | here => exact ((Bool.and_eq_true_iff.mp same).1 |> of_decide_eq_true).symm
  | there _ ih => exact ih (Bool.and_eq_true_iff.mp same).2

omit [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] in
private theorem selected_step {direction : Direction} {peer : Role} {label firstLabel : Label}
    {sorts firstSorts : List SortName} {first next : L 0} {rest : LBranches 0}
    (selected : (Branches.cons firstLabel firstSorts first rest).Selects label sorts next) :
    Local.Step direction peer label sorts (.branch (direction, peer) firstLabel firstSorts first rest) next :=
  (Local.HeadStep.select selected).step

omit [DecidableEq SortName] in
private theorem endpoint_move_unique (action : Action) (role : Role) {type first second : L 0}
    (finite : type.recursionFree) (valid : type.distinctLabels)
    (left : Local.RendezvousAt action role type first) (right : Local.RendezvousAt action role type second) :
    first = second := by
  have unique {direction : Direction} {peer : Role} {label : Label} {sorts : List SortName}
      (step : Local.Step direction peer label sorts type first)
      (other : Local.Step direction peer label sorts type second) : first = second := by
    cases type with
    | «end» => cases step
    | var index => exact index.elim0
    | mu => cases finite
    | branch guard label payloads first rest =>
      obtain ⟨direction, peer⟩ := guard
      have chosen := ((Local.Exposes.step_iff .branch).mp step).choice_of_branch.2.2
      have selected := ((Local.Exposes.step_iff .branch).mp other).choice_of_branch.2.2
      simp only [Term.distinctLabels, Bool.and_eq_true, decide_eq_true_eq] at valid
      exact chosen.unique selected valid.1.1
  by_cases sender : role = action.sender
  · exact unique (by simpa only [Local.RendezvousAt, ite_eq_left sender] using left)
      (by simpa only [Local.RendezvousAt, ite_eq_left sender] using right)
  · by_cases receiver : role = action.receiver
    · exact unique (by simpa only [Local.RendezvousAt, ite_eq_right sender, ite_eq_left receiver] using left)
        (by simpa only [Local.RendezvousAt, ite_eq_right sender, ite_eq_left receiver] using right)
    · simp only [Local.RendezvousAt, ite_eq_right sender, ite_eq_right receiver] at left right
      exact left.trans right.symm

private theorem project_selection {action : Action} {role : Role} {label : Label} {sorts : List SortName}
    {first next : G 0} {rest : GBranches 0} {result : L 0}
    (selected : (Branches.cons label sorts first rest).Selects action.label action.payloads next)
    (projected : projectBody role (.branch (channel action) label sorts first rest) = some result) :
    ∃ output, projectBody role next = some output ∧ Local.RendezvousAt action role result output := by
  obtain ⟨head, tail, firstRun, restRun, combined⟩ := project_body_branch projected
  have aligned := Async.BranchProjection.cons (label := label) (sorts := sorts) firstRun
    ((project_alternatives_aligned role).mp restRun)
  obtain ⟨output, chosen, residual⟩ := aligned.selection selected
  refine ⟨output, residual, ?_⟩
  by_cases sender : role = action.sender
  · simp only [projectChoice, channel, sender, ite_true, Option.some.injEq] at combined
    exact combined ▸ (by simpa only [Local.RendezvousAt, ite_eq_left sender] using
      (selected_step (direction := .send) (peer := action.receiver) chosen))
  · by_cases receiver : role = action.receiver
    · rw [projectChoice, channel, ite_eq_right sender, ite_eq_left receiver, Option.some.injEq] at combined
      exact combined ▸ (by simpa only [Local.RendezvousAt, ite_eq_right sender, ite_eq_left receiver] using
        (selected_step (direction := .receive) (peer := action.sender) chosen))
    · simp only [projectChoice, channel, sender, receiver, ite_false] at combined
      split at combined
      · rename_i same
        simp only [Option.some.injEq] at combined
        rw [← combined, Local.RendezvousAt, ite_eq_right sender, ite_eq_right receiver]
        cases chosen with
        | here => rfl
        | there later => exact allSame_select same later
      · cases combined

omit [DecidableEq Label] [DecidableEq SortName] in
private theorem idle_alternatives {action : Action} {role : Role} {first after : LBranches 0}
    (otherSender : role ≠ action.sender) (otherReceiver : role ≠ action.receiver)
    (updates : Async.BranchProjection (Local.RendezvousAt action role) first after) :
    after = first := by
  induction updates with
  | nil => rfl
  | cons head _ ih =>
    simp only [Local.RendezvousAt, ite_eq_right otherSender, ite_eq_right otherReceiver] at head
    rw [head, ih]

private theorem allSame_after_rendezvous {action : Action} {role : Role} {first after : L 0}
    {rest output : LBranches 0} (finite : first.recursionFree) (valid : first.distinctLabels)
    (before : allSame first rest) (move : Local.RendezvousAt action role first after)
    (updates : Async.BranchProjection (Local.RendezvousAt action role) rest output) :
    allSame after output := by
  induction updates with
  | nil => rfl
  | cons head _ ih =>
    obtain ⟨same, remaining⟩ := Bool.and_eq_true_iff.mp before
    have equal : _ = first := (of_decide_eq_true same).symm
    have sameAfter := endpoint_move_unique action role finite valid move (equal ▸ head)
    simp only [allSame, ← sameAfter, decide_true, Bool.true_and]
    exact ih remaining

private theorem project_commute {action : Action} {role : Role} {guard : Channel Role}
    {label : Label} {sorts : List SortName} {next : G 0} {nextRest : GBranches 0}
    {head headAfter result : L 0} {tail tailAfter : LBranches 0}
    (disjoint : action.Disjoint guard.sender guard.receiver)
    (finite : head.recursionFree) (valid : head.distinctLabels)
    (combined : projectChoice role guard label sorts head tail = some result)
    (headRun : projectBody role next = some headAfter)
    (tailRun : projectAlternatives role nextRest = some tailAfter)
    (headStep : Local.RendezvousAt action role head headAfter)
    (tailSteps : Async.BranchProjection (Local.RendezvousAt action role) tail tailAfter) :
    ∃ output, projectBody role (.branch guard label sorts next nextRest) = some output ∧
      Local.RendezvousAt action role result output := by
  have build {output : L 0} (choice : projectChoice role guard label sorts headAfter tailAfter = some output) :=
    project_body_choice_of_aligned headRun ((project_alternatives_aligned role).mp tailRun) choice
  have idle (notSender : role ≠ action.sender) (notReceiver : role ≠ action.receiver) :
      ∃ output, projectBody role (.branch guard label sorts next nextRest) = some output ∧
        Local.RendezvousAt action role result output := by
    have sameHead : headAfter = head := by
      simpa only [Local.RendezvousAt, ite_eq_right notSender, ite_eq_right notReceiver] using headStep
    rw [sameHead, idle_alternatives notSender notReceiver tailSteps] at build
    exact ⟨_, build combined, by simp [Local.RendezvousAt, notSender, notReceiver]⟩
  rcases disjoint with ⟨sendFirst, sendSecond, receiveFirst, receiveSecond⟩
  by_cases sender : role = guard.sender
  · exact idle (sender ▸ sendFirst.symm) (sender ▸ receiveFirst.symm)
  · by_cases receiver : role = guard.receiver
    · exact idle (receiver ▸ sendSecond.symm) (receiver ▸ receiveSecond.symm)
    · simp only [projectChoice, ite_eq_right sender, ite_eq_right receiver] at combined
      split at combined
      · rename_i same
        have sameAfter := allSame_after_rendezvous finite valid same headStep tailSteps
        refine ⟨headAfter, build ?_, (Option.some.inj combined) ▸ headStep⟩
        simp only [projectChoice, ite_eq_right sender, ite_eq_right receiver, sameAfter, ite_true]
      · cases combined

private theorem project_step_body (role : Role) {action : Action} {before after : G 0}
    (step : Step action before after) (finite : before.recursionFree) (valid : before.distinctLabels)
    {result : L 0} (projected : projectBody role before = some result) :
    ∃ output, projectBody role after = some output ∧ Local.RendezvousAt action role result output := by
  revert finite valid result
  refine Step.rec
    (motive_1 := fun before after _ => before.recursionFree → before.distinctLabels →
      ∀ {result}, projectBody role before = some result →
        ∃ output, projectBody role after = some output ∧ Local.RendezvousAt action role result output)
    (motive_2 := fun before after _ => before.recursionFree → before.distinctAlternatives →
      ∀ {result}, projectAlternatives role before = some result →
        ∃ output, projectAlternatives role after = some output ∧
          Async.BranchProjection (Local.RendezvousAt action role) result output)
    ?_ ?_ ?_ ?_ ?_ ?_ step
  · intro _ _ _ _ _ projected
    exact project_selection .here projected
  · intro _ _ _ _ _ chosen _ _ _ projected
    exact project_selection (.there chosen) projected
  · intro _ _ _ _ finite
    cases finite
  · intro _ _ _ _ _ _ _ independent _ _ head tail finite valid _ projected
    obtain ⟨headType, tailTypes, headRun, tailRun, combined⟩ := project_body_branch projected
    obtain ⟨headFinite, tailFinite⟩ := Bool.and_eq_true_iff.mp finite
    obtain ⟨headLabels, tailLabels⟩ := Bool.and_eq_true_iff.mp valid
    have firstValid := (Bool.and_eq_true_iff.mp headLabels).2
    obtain ⟨_, headAfter, headStep⟩ := head headFinite firstValid headRun
    obtain ⟨_, tailAfter, tailSteps⟩ := tail tailFinite tailLabels tailRun
    obtain ⟨finite, valid⟩ := finite_body_labels role _ headFinite firstValid headRun
    exact project_commute independent finite valid combined headAfter tailAfter headStep tailSteps
  · intro _ _ _ result
    cases result
    exact ⟨_, rfl, .nil⟩
  · intro _ _ _ _ _ _ _ _ head tail finite valid _ projected
    have aligned := (project_alternatives_aligned role).mp projected
    cases aligned with
    | cons firstRun restRun =>
      obtain ⟨headFinite, tailFinite⟩ := Bool.and_eq_true_iff.mp finite
      obtain ⟨headValid, tailValid⟩ := Bool.and_eq_true_iff.mp valid
      obtain ⟨_, newHead, movedHead⟩ := head headFinite headValid firstRun
      obtain ⟨_, newTail, movedTail⟩ := tail tailFinite tailValid ((project_alternatives_aligned role).mpr restRun)
      exact ⟨_, (project_alternatives_aligned role).mpr (.cons newHead ((project_alternatives_aligned role).mp newTail)),
        .cons movedHead movedTail⟩

private def ProjectionReady (role : Role) (direction : Direction) (peer : Role) (action : Action) (global : G 0) : Prop :=
  ∃ type next, projectBody role global = some type ∧ Local.Step direction peer action.label action.payloads type next

private theorem ready_at_choice {role peer : Role} {direction : Direction} {action : Action} {guard : Channel Role}
    {label : Label} {sorts : List SortName} {first : G 0} {rest : GBranches 0}
    (ready : ProjectionReady role direction peer action (.branch guard label sorts first rest)) :
    (((direction = .send ∧ role = guard.sender ∧ peer = guard.receiver) ∨
        (direction = .receive ∧ role = guard.receiver ∧ peer = guard.sender)) ∧
      ∃ next, (Branches.cons label sorts first rest).Selects action.label action.payloads next) ∨
    (role ≠ guard.sender ∧ role ≠ guard.receiver ∧ ProjectionReady role direction peer action first ∧
      ∀ {other payloads next}, rest.Selects other payloads next → ProjectionReady role direction peer action next) := by
  obtain ⟨type, next, projected, move⟩ := ready
  obtain ⟨head, tail, firstRun, restRun, combined⟩ := project_body_branch projected
  have aligned := (project_alternatives_aligned role).mp restRun
  by_cases sender : role = guard.sender
  · simp only [projectChoice, ite_eq_left sender, Option.some.injEq] at combined
    subst type
    obtain ⟨kind, target, selected⟩ := ((Local.Exposes.step_iff .branch).mp move).choice_of_branch
    obtain ⟨after, chosen, _⟩ := (Async.BranchProjection.cons firstRun aligned).symm.selection selected
    exact .inl ⟨.inl ⟨kind, sender, target⟩, after, chosen⟩
  · by_cases receiver : role = guard.receiver
    · simp only [projectChoice, ite_eq_right sender, ite_eq_left receiver, Option.some.injEq] at combined
      subst type
      obtain ⟨kind, target, selected⟩ := ((Local.Exposes.step_iff .branch).mp move).choice_of_branch
      obtain ⟨after, chosen, _⟩ := (Async.BranchProjection.cons firstRun aligned).symm.selection selected
      exact .inl ⟨.inr ⟨kind, receiver, target⟩, after, chosen⟩
    · simp only [projectChoice, ite_eq_right sender, ite_eq_right receiver] at combined
      split at combined
      · rename_i same
        cases combined
        refine .inr ⟨sender, receiver, ⟨_, _, firstRun, move⟩, ?_⟩
        intro _ _ _ selected
        obtain ⟨after, chosen, residual⟩ := aligned.selection selected
        rw [allSame_select same chosen] at residual
        exact ⟨_, _, residual, move⟩
      · cases combined

omit [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] in
private theorem step_of_selection {action : Action} {guard : Channel Role}
    {label : Label} {sorts : List SortName} {first next : G 0} {rest : GBranches 0}
    (sender : action.sender = guard.sender) (receiver : action.receiver = guard.receiver)
    (selected : (Branches.cons label sorts first rest).Selects action.label action.payloads next) :
    Step action (.branch guard label sorts first rest) next := by
  have same : guard = channel action := by
    cases guard
    simp only at sender receiver
    subst_vars
    rfl
  rw [same]
  cases selected with
  | here => exact .selectHead
  | there tail => exact .selectTail tail

mutual
  private theorem step_of_projected_ready (action : Action) :
      ∀ (global : G 0), global.recursionFree →
        ProjectionReady action.sender .send action.receiver action global →
        ProjectionReady action.receiver .receive action.sender action global →
        ∃ next, Step action global next
    | .end, _, out, _ => by
      obtain ⟨type, _, projected, move⟩ := out
      change some .end = some type at projected
      cases projected
      cases move
    | .mu _, finite, _, _ => by cases finite
    | .var index, _, _, _ => index.elim0
    | .branch guard label sorts first rest, finite, out, input => by
      rcases ready_at_choice out with ⟨visible, next, selected⟩ | ⟨sendFirst, sendSecond, outHead, outTail⟩
      · rcases visible with ⟨_, sender, receiver⟩ | ⟨impossible, _⟩
        · exact ⟨next, step_of_selection sender receiver selected⟩
        · cases impossible
      · rcases ready_at_choice input with ⟨visible, next, selected⟩ |
          ⟨receiveFirst, receiveSecond, inputHead, inputTail⟩
        · rcases visible with ⟨impossible, _⟩ | ⟨_, receiver, sender⟩
          · cases impossible
          · exact ⟨next, step_of_selection sender receiver selected⟩
        · obtain ⟨headFinite, tailFinite⟩ := Bool.and_eq_true_iff.mp finite
          obtain ⟨nextFirst, head⟩ := step_of_projected_ready action first headFinite outHead inputHead
          obtain ⟨nextRest, tail⟩ := steps_of_projected_ready action rest tailFinite outTail inputTail
          exact ⟨_, .commute ⟨sendFirst, sendSecond, receiveFirst, receiveSecond⟩ head tail⟩

  private theorem steps_of_projected_ready (action : Action) :
      ∀ (rest : GBranches 0), rest.recursionFree →
        (∀ {label sorts next}, rest.Selects label sorts next →
          ProjectionReady action.sender .send action.receiver action next) →
        (∀ {label sorts next}, rest.Selects label sorts next →
          ProjectionReady action.receiver .receive action.sender action next) →
        ∃ next, StepAlternatives action rest next
    | .nil, _, _, _ => ⟨_, .nil⟩
    | .cons _ _ first rest, finite, out, input => by
      obtain ⟨headFinite, tailFinite⟩ := Bool.and_eq_true_iff.mp finite
      obtain ⟨_, head⟩ := step_of_projected_ready action first headFinite (out .here) (input .here)
      obtain ⟨_, tail⟩ := steps_of_projected_ready action rest tailFinite
        (fun selected => out (.there selected)) (fun selected => input (.there selected))
      exact ⟨_, .cons head tail⟩
end

omit [DecidableEq Role] [DecidableEq SortName] in
private theorem selects_finite_labels {label : Label} {sorts : List SortName}
    {rest : GBranches 0} {next : G 0} (selected : rest.Selects label sorts next)
    (finite : rest.recursionFree) (valid : rest.distinctAlternatives) : next.recursionFree ∧ next.distinctLabels := by
  induction selected with
  | here => exact ⟨(Bool.and_eq_true_iff.mp finite).1, (Bool.and_eq_true_iff.mp valid).1⟩
  | there _ ih => exact ih (Bool.and_eq_true_iff.mp finite).2 (Bool.and_eq_true_iff.mp valid).2

omit [DecidableEq Role] [DecidableEq SortName] in
private theorem step_preserves_finite_labels {action : Action} {before after : G 0}
    (step : Step action before after) (finite : before.recursionFree) (valid : before.distinctLabels) :
    after.recursionFree ∧ after.distinctLabels := by
  revert finite valid
  refine Step.rec
    (motive_1 := fun before after _ => before.recursionFree → before.distinctLabels →
      after.recursionFree ∧ after.distinctLabels)
    (motive_2 := fun before after _ => before.recursionFree → before.distinctAlternatives →
      after.recursionFree ∧ after.distinctAlternatives ∧ before.labels = after.labels)
    ?_ ?_ ?_ ?_ ?_ ?_ step
  · intro _ _ finite valid
    exact ⟨(Bool.and_eq_true_iff.mp finite).1, (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp valid).1).2⟩
  · intro _ _ _ _ _ selected finite valid
    exact selects_finite_labels selected (Bool.and_eq_true_iff.mp finite).2 (Bool.and_eq_true_iff.mp valid).2
  · intro _ _ _ _ finite
    cases finite
  · intro _ _ _ _ _ _ _ _ _ _ head tail finite valid
    obtain ⟨headFinite, tailFinite⟩ := Bool.and_eq_true_iff.mp finite
    simp only [Term.distinctLabels, Bool.and_eq_true, decide_eq_true_eq] at valid
    obtain ⟨⟨labels, headLabels⟩, tailLabels⟩ := valid
    obtain ⟨newHeadFinite, newHeadLabels⟩ := head headFinite headLabels
    obtain ⟨newTailFinite, newTailLabels, same⟩ := tail tailFinite tailLabels
    simp only [Term.recursionFree, Term.distinctLabels, Bool.and_eq_true, decide_eq_true_eq, ← same]
    exact ⟨⟨newHeadFinite, newTailFinite⟩, ⟨⟨labels, newHeadLabels⟩, newTailLabels⟩⟩
  · intro _ _
    exact ⟨rfl, rfl, rfl⟩
  · intro _ _ _ _ _ _ _ _ head tail finite valid
    obtain ⟨headFinite, tailFinite⟩ := Bool.and_eq_true_iff.mp finite
    obtain ⟨headLabels, tailLabels⟩ := Bool.and_eq_true_iff.mp valid
    obtain ⟨newHeadFinite, newHeadLabels⟩ := head headFinite headLabels
    obtain ⟨newTailFinite, newTailLabels, same⟩ := tail tailFinite tailLabels
    exact ⟨Bool.and_eq_true_iff.mpr ⟨newHeadFinite, newTailFinite⟩,
      Bool.and_eq_true_iff.mpr ⟨newHeadLabels, newTailLabels⟩, by simp only [Branches.labels, same]⟩

/-- On recursion-free terms, synchronous global steps and rendezvous
between the plain projections agree on the action and residual endpoints. -/
theorem projectRecursive_step_iff {action : Action} {global : G 0} {initial after : Role → L 0}
    (finite : global.recursionFree)
    (projected : ∀ role, projectRecursive role global = some (initial role)) :
    Local.ConfigStep action initial after ↔
      ∃ next, Step action global next ∧ ∀ role, projectRecursive role next = some (after role) := by
  classical
  have valid := (projectRecursive_success (projected action.sender)).1
  have projectedBody (role : Role) := (projectRecursive_success (projected role)).2.1
  have sound : ∀ {next}, Step action global next →
      ∃ final, (∀ role, projectRecursive role next = some (final role)) ∧ Local.ConfigStep action initial final := by
    intro next step
    have results (role : Role) := project_step_body role step finite valid (projectedBody role)
    let final role := (results role).choose
    have checked role := (results role).choose_spec
    have ⟨nextFinite, nextValid⟩ := step_preserves_finite_labels step finite valid
    refine ⟨final, ?_, fun role => (checked role).2⟩
    intro role
    have guarded := Term.recursionFree_guarded (finite_body_labels role next nextFinite nextValid (checked role).1).1
    have accepted : (next.guarded && next.distinctLabels) = true :=
      Bool.and_eq_true_iff.mpr ⟨Term.recursionFree_guarded nextFinite, nextValid⟩
    rw [projectRecursive, accepted]
    change (do
      let selected ← projectBody role next
      if selected.guarded then some selected else none) = some (final role)
    rw [show projectBody role next = some (final role) from (checked role).1]
    exact ite_eq_left guarded
  constructor
  · intro localMove
    have sender := localMove action.sender
    have receiver := localMove action.receiver
    simp only [Local.RendezvousAt, ite_true] at sender
    simp only [Local.RendezvousAt, ite_eq_right action.distinct.symm, ite_true] at receiver
    obtain ⟨next, step⟩ := step_of_projected_ready action global finite
      ⟨_, _, projectedBody action.sender, sender⟩ ⟨_, _, projectedBody action.receiver, receiver⟩
    obtain ⟨final, finalProjects, moves⟩ := sound step
    have same : final = after := by
      funext role
      obtain ⟨finite, valid⟩ := finite_body_labels role global finite valid (projectedBody role)
      exact endpoint_move_unique action role finite valid (moves role) (localMove role)
    exact ⟨next, step, same ▸ finalProjects⟩
  · rintro ⟨next, step, target⟩
    obtain ⟨final, finalProjects, moves⟩ := sound step
    have same : final = after := funext fun role => Option.some.inj ((finalProjects role).symm.trans (target role))
    exact same ▸ moves

end ScopedSynchronousProjection

end Global

end Mpst.Scoped
