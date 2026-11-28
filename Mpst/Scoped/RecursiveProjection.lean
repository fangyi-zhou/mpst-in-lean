import Mpst.Scoped.Global
import Mpst.Scoped.Local
import Mpst.Scoped.AsyncParticipation
import Mpst.Scoped.AsyncQueueProjection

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
      if role = channel.sender then
        some (.branch (.send, channel.receiver) label sorts head tail)
      else if role = channel.receiver then
        some (.branch (.receive, channel.sender) label sorts head tail)
      else if allSame head tail then some head else none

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

theorem projectRecursive_guarded {depth : Nat} {role : Role} {global : G depth} {localType : L depth}
    (success : projectRecursive role global = some localType) : localType.guarded := by
  by_cases valid : (global.guarded && distinctLabels global) = true
  · cases result : projectBody role global with
    | none => simp [projectRecursive, valid, result] at success
    | some candidate =>
      by_cases guarded : candidate.guarded = true
      · have same : candidate = localType := by simpa [projectRecursive, valid, result, guarded] using success
        exact same ▸ guarded
      · simp [projectRecursive, valid, result, guarded] at success
  · simp [projectRecursive, valid] at success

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

end Global

end Mpst.Scoped
