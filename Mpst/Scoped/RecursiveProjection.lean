import Mpst.Scoped.Global
import Mpst.Scoped.Local
import Mpst.Scoped.AsyncEndpointProjection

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

private abbrev BinderFlags (depth : Nat) := Fin depth → Bool

mutual
  private def Term.guardedFrom : {depth : Nat} → BinderFlags depth → Term Guard Label SortName depth → Bool
    | _, _, .end => true
    | _, flags, .var index => flags index
    | _, flags, .mu body => body.guardedFrom (Fin.cases false flags)
    | _, _, .branch _ _ _ next rest => next.guardedFrom (fun _ => true) && rest.guardedContinuations

  private def Branches.guardedContinuations : {depth : Nat} → Branches Guard Label SortName depth → Bool
    | _, .nil => true
    | _, .cons _ _ next rest => next.guardedFrom (fun _ => true) && rest.guardedContinuations
end

/-- Every jump to a binder introduced by this term crosses at least one action.
The free variables of an open term are assumed to have been guarded already. -/
def Term.guarded {depth : Nat} (term : Term Guard Label SortName depth) : Bool :=
  term.guardedFrom (fun _ => true)

/-- Each alternative is guarded, with the surrounding action guarding the
binders already in scope. -/
def Branches.guarded {depth : Nat} (branches : Branches Guard Label SortName depth) : Bool :=
  branches.guardedContinuations

@[simp] theorem Branches.guarded_nil {depth : Nat} :
    (Branches.nil : Branches Guard Label SortName depth).guarded = true := rfl

@[simp] theorem Branches.guarded_cons {depth : Nat} (label : Label) (sorts : List SortName)
    (next : Term Guard Label SortName depth) (rest : Branches Guard Label SortName depth) :
    (Branches.cons label sorts next rest).guarded = (next.guarded && rest.guarded) := rfl

/-- A branch directly below a binder guards occurrences of that binder. -/
theorem Term.guarded_mu_branch {depth : Nat} (guard : Guard) (label : Label) (sorts : List SortName)
    {next : Term Guard Label SortName (depth + 1)} {rest : Branches Guard Label SortName (depth + 1)}
    (headGuarded : next.guarded) (tailGuarded : rest.guarded) :
    (Term.mu (.branch guard label sorts next rest)).guarded :=
  Bool.and_eq_true_iff.mpr ⟨headGuarded, tailGuarded⟩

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

namespace Global

variable [DecidableEq Role]

local notation "G" => Scoped.Global Role Label SortName
local notation "L" => Scoped.Local Role Label SortName
local notation "GBranches" => Branches (Channel Role) Label SortName
local notation "LBranches" => Branches (Direction × Role) Label SortName

section LabelCheck

variable [DecidableEq Label]

mutual
  private def distinctLabels : {depth : Nat} → G depth → Bool
    | _, .end | _, .var _ => true
    | _, .mu body => distinctLabels body
    | _, .branch _ label _ next rest =>
      decide (label :: rest.labels).Nodup && distinctLabels next && distinctAlternatives rest

  private def distinctAlternatives : {depth : Nat} → GBranches depth → Bool
    | _, .nil => true
    | _, .cons _ _ next rest => distinctLabels next && distinctAlternatives rest
end

end LabelCheck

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
  | .cons _ _ next rest => decide (Local.erase first = Local.erase next) && allSame first rest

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

theorem projectRecursive_guarded {depth : Nat} {role : Role} {global : G depth} {localType : L depth}
    (success : projectRecursive role global = some localType) : localType.guarded :=
  (projectRecursive_success success).2.2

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
  exact ⟨Local.erase_injective checked.1, checked.2⟩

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

section FiniteProjection

variable [DecidableEq Label] [DecidableEq SortName]

omit [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName] in
private theorem erased_branch_labels : ∀ {depth : Nat} (branches : GBranches depth),
    (eraseBranches branches).map Prod.fst = branches.labels
  | _, .nil => rfl
  | _, .cons _ _ _ rest => by simp only [eraseBranches, Branches.labels, List.map_cons, erased_branch_labels rest]

private theorem allSame_erased {depth : Nat} (first : L depth) : ∀ rest : LBranches depth,
    allSame first rest = ((Local.eraseBranches rest).map (·.2.2)).all (fun next => decide (next = Local.erase first))
  | .nil => rfl
  | .cons _ _ next rest => by
    have symmetric : decide (Local.erase first = Local.erase next) =
        decide (Local.erase next = Local.erase first) := by
      by_cases same : Local.erase first = Local.erase next
      · exact (decide_eq_true same).trans (decide_eq_true same.symm).symm
      · exact (decide_eq_false same).trans (decide_eq_false (Ne.symm same)).symm
    simp only [allSame, Local.eraseBranches, List.map_cons, List.all_cons, symmetric, allSame_erased first rest]

private theorem projectChoice_erase {depth : Nat} (role : Role) (channel : Channel Role)
    (label : Label) (sorts : List SortName) (first : L depth) (rest : LBranches depth) :
    (projectChoice role channel label sorts first rest).map Local.erase =
      (if role = channel.sender then
        some (.branch .send channel.receiver (label, sorts, Local.erase first) (Local.eraseBranches rest))
      else if role = channel.receiver then
        some (.branch .receive channel.sender (label, sorts, Local.erase first) (Local.eraseBranches rest))
      else Mpst.Local.merge (Local.erase first) ((Local.eraseBranches rest).map (·.2.2))) := by
  unfold projectChoice
  by_cases sender : role = channel.sender
  · rw [ite_eq_left sender, ite_eq_left sender]
    rfl
  · rw [ite_eq_right sender, ite_eq_right sender]
    by_cases receiver : role = channel.receiver
    · rw [ite_eq_left receiver, ite_eq_left receiver]
      rfl
    · rw [ite_eq_right receiver, ite_eq_right receiver, Mpst.Local.merge, ← allSame_erased]
      cases allSame first rest <;> rfl

private theorem projectChoice_guarded {depth : Nat} {role : Role} {channel : Channel Role}
    {label : Label} {sorts : List SortName} {first : L depth} {rest : LBranches depth}
    {result : L depth} (firstGuarded : first.guarded) (restGuarded : rest.guardedContinuations)
    (success : projectChoice role channel label sorts first rest = some result) : result.guarded := by
  unfold projectChoice at success
  split at success
  · cases success
    exact Bool.and_eq_true_iff.mpr ⟨firstGuarded, restGuarded⟩
  · split at success
    · cases success
      exact Bool.and_eq_true_iff.mpr ⟨firstGuarded, restGuarded⟩
    · split at success
      · cases success
        exact firstGuarded
      · cases success

-- The erased projector checks labels as it visits each branch. The scoped
-- projector checks them up front. Compare both checks on every finite subtree.
mutual
  private theorem finite_projectBody (role : Role) : ∀ {depth : Nat} (global : G depth),
      global.recursionFree = true →
      let checked := if distinctLabels global then projectBody role global else none
      checked.map Local.erase = Mpst.Global.project role (erase global) ∧
        (∀ {result}, checked = some result → result.guarded)
    | _, .end, _ => ⟨rfl, fun success => by cases success; rfl⟩
    | _, .mu _, finite | _, .var _, finite => by cases finite
    | _, .branch channel label sorts first rest, finite => by
      obtain ⟨firstFinite, restFinite⟩ := Bool.and_eq_true_iff.mp finite
      obtain ⟨firstAgrees, firstGuarded⟩ := finite_projectBody role first firstFinite
      obtain ⟨restAgrees, restGuarded⟩ := finite_projectAlternatives role rest restFinite
      dsimp only
      simp only [erase, Mpst.Global.project]
      by_cases labels : (label :: rest.labels).Nodup
      · have erasedLabels : (((label, sorts, erase first) :: eraseBranches rest).map Prod.fst).Nodup :=
          by simpa only [List.map_cons, erased_branch_labels] using labels
        rw [ite_eq_right (not_not_intro erasedLabels), Mpst.Global.projectAlternative, ← firstAgrees, ← restAgrees]
        by_cases firstLabels : distinctLabels first = true
        · by_cases restLabels : distinctAlternatives rest = true
          · have valid : distinctLabels (.branch channel label sorts first rest) = true := by
              simp [distinctLabels, labels, firstLabels, restLabels]
            simp only [valid, firstLabels, restLabels, ite_true]
            cases head : projectBody role first with
            | none => simp [projectBody, head]
            | some scopedFirst =>
              cases tail : projectAlternatives role rest with
              | none => simp [projectBody, head, tail]
              | some scopedRest =>
                simp only [projectBody, head, tail]
                exact ⟨projectChoice_erase role channel label sorts scopedFirst scopedRest,
                  projectChoice_guarded (firstGuarded (by simpa only [firstLabels, ite_true] using head))
                    (restGuarded (by simpa only [restLabels, ite_true] using tail))⟩
          · have invalid : distinctLabels (.branch channel label sorts first rest) = false := by
              simp [distinctLabels, restLabels]
            simp [invalid, restLabels]
        · have invalid : distinctLabels (.branch channel label sorts first rest) = false := by
            simp [distinctLabels, firstLabels]
          simp [invalid, firstLabels]
      · have invalid : distinctLabels (.branch channel label sorts first rest) = false := by
          simp [distinctLabels, labels]
        simp [invalid, List.map_cons, erased_branch_labels, labels]

  private theorem finite_projectAlternatives (role : Role) : ∀ {depth : Nat} (rest : GBranches depth),
      rest.recursionFree = true →
      let checked := if distinctAlternatives rest then projectAlternatives role rest else none
      checked.map Local.eraseBranches = Mpst.Global.projectAlternatives role (eraseBranches rest) ∧
        (∀ {result}, checked = some result → result.guardedContinuations)
    | _, .nil, _ => ⟨rfl, fun success => by cases success; rfl⟩
    | _, .cons label sorts first rest, finite => by
      obtain ⟨firstFinite, restFinite⟩ := Bool.and_eq_true_iff.mp finite
      obtain ⟨firstAgrees, firstGuarded⟩ := finite_projectBody role first firstFinite
      obtain ⟨restAgrees, restGuarded⟩ := finite_projectAlternatives role rest restFinite
      dsimp only
      rw [eraseBranches, Mpst.Global.projectAlternatives, Mpst.Global.projectAlternative, ← firstAgrees, ← restAgrees]
      by_cases firstLabels : distinctLabels first = true
      · by_cases restLabels : distinctAlternatives rest = true
        · have valid : distinctAlternatives (.cons label sorts first rest) = true := by
            simp [distinctAlternatives, firstLabels, restLabels]
          simp only [valid, firstLabels, restLabels, ite_true]
          cases head : projectBody role first with
          | none => simp [projectAlternatives, head]
          | some scopedFirst =>
            cases tail : projectAlternatives role rest with
            | none => simp [projectAlternatives, head, tail]
            | some scopedRest =>
              simp only [projectAlternatives, head, tail]
              refine ⟨rfl, ?_⟩
              intro result success
              change some (.cons label sorts scopedFirst scopedRest) = some result at success
              cases success
              exact Bool.and_eq_true_iff.mpr
                ⟨firstGuarded (by simpa only [firstLabels, ite_true] using head),
                 restGuarded (by simpa only [restLabels, ite_true] using tail)⟩
        · have invalid : distinctAlternatives (.cons label sorts first rest) = false := by
            simp [distinctAlternatives, restLabels]
          simp [invalid, restLabels]
      · have invalid : distinctAlternatives (.cons label sorts first rest) = false := by
          simp [distinctAlternatives, firstLabels]
        simp [invalid, firstLabels]
end

/-- The scoped projector agrees with the erased projection on acyclic terms,
including rejection of nonprojectable choices. -/
theorem projectRecursive_finite_erase {depth : Nat} (role : Role) (global : G depth)
    (finite : global.recursionFree) :
    (projectRecursive role global).map Local.erase = Mpst.Global.project role (erase global) := by
  obtain ⟨agrees, localGuard⟩ := finite_projectBody role global finite
  have guarded : global.guarded := global.recursionFree_guardedFrom _ finite
  rw [← agrees]
  by_cases labels : distinctLabels global = true
  · simp only [labels, ite_true]
    cases projected : projectBody role global with
    | none => simp [projectRecursive, guarded, labels, projected]
    | some localType =>
      have valid := localGuard (by simpa only [labels, ite_true] using projected)
      simp [projectRecursive, guarded, labels, projected, valid]
  · simp [projectRecursive, guarded, labels]

/-- Every successful acyclic projection from the erased model is also
accepted by the native guarded scoped projector with the same result. -/
theorem projectRecursive_of_erased {depth : Nat} {role : Role} {global : G depth} {type : L depth}
    (finite : global.recursionFree = true) (projected : Mpst.Global.project role (erase global) = some (Local.erase type)) :
    projectRecursive role global = some type := by
  have agree := (projectRecursive_finite_erase role global finite).trans projected
  cases result : projectRecursive role global with
  | none => simp [result] at agree
  | some localType =>
    have same : Local.erase localType = Local.erase type := by simpa [result] using agree
    rw [Local.erase_injective same]

end FiniteProjection

end Global

end Mpst.Scoped
