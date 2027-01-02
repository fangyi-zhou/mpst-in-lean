import Mpst.Scoped.Async.Association.Projection.PayloadErasure
import Mpst.Scoped.Syntax.Guards
import Mpst.Scoped.Graph.ObservationMap
import Mpst.Scoped.Syntax.Validation

namespace Mpst.Scoped

variable {Guard Role Label SortName : Type}

mutual
  /-- Drop signatures while preserving binder depth, branch labels and peers. -/
  def Term.erasePayloads : {depth : Nat} → Term Guard Label SortName depth → Term Guard Label Unit depth
    | _, .end => .end
    | _, .var index => .var index
    | _, .mu body => .mu body.erasePayloads
    | _, .branch guard label _ next rest => .branch guard label [] next.erasePayloads rest.erasePayloads

  def Branches.erasePayloads : {depth : Nat} → Branches Guard Label SortName depth → Branches Guard Label Unit depth
    | _, .nil => .nil
    | _, .cons label _ next rest => .cons label [] next.erasePayloads rest.erasePayloads
end

mutual
  theorem Term.erasePayloads_rename {source target : Nat} (rho : Fin source → Fin target) :
      ∀ type : Term Guard Label SortName source, (type.rename rho).erasePayloads = type.erasePayloads.rename rho
    | .end | .var _ => rfl
    | .mu body => by simp only [Term.rename, Term.erasePayloads, body.erasePayloads_rename]
    | .branch _ _ _ next rest =>
      by simp only [Term.rename, Term.erasePayloads, next.erasePayloads_rename, rest.erasePayloads_rename]

  theorem Branches.erasePayloads_rename {source target : Nat} (rho : Fin source → Fin target) :
      ∀ rest : Branches Guard Label SortName source, (rest.rename rho).erasePayloads = rest.erasePayloads.rename rho
    | .nil => rfl
    | .cons _ _ next rest =>
      by simp only [Branches.rename, Branches.erasePayloads, next.erasePayloads_rename, rest.erasePayloads_rename]
end

private theorem erasePayloads_liftSubstitution {source target : Nat} (sigma : Fin source → Term Guard Label SortName target) :
    (fun index => (liftSubstitution sigma index).erasePayloads) =
      liftSubstitution (fun index => (sigma index).erasePayloads) := by
  funext index
  refine Fin.cases rfl (fun previous => ?_) index
  simpa only [liftSubstitution, Fin.cases_succ] using (sigma previous).erasePayloads_rename Fin.succ

mutual
  theorem Term.erasePayloads_substitute {source target : Nat} (sigma : Fin source → Term Guard Label SortName target) :
      ∀ type : Term Guard Label SortName source,
        (type.substitute sigma).erasePayloads = type.erasePayloads.substitute (fun index => (sigma index).erasePayloads)
    | .end | .var _ => rfl
    | .mu body =>
      by simp only [Term.substitute, Term.erasePayloads, body.erasePayloads_substitute, erasePayloads_liftSubstitution]
    | .branch _ _ _ next rest =>
      by simp only [Term.substitute, Term.erasePayloads, next.erasePayloads_substitute, rest.erasePayloads_substitute]

  theorem Branches.erasePayloads_substitute {source target : Nat} (sigma : Fin source → Term Guard Label SortName target) :
      ∀ rest : Branches Guard Label SortName source,
        (rest.substitute sigma).erasePayloads = rest.erasePayloads.substitute (fun index => (sigma index).erasePayloads)
    | .nil => rfl
    | .cons _ _ next rest =>
      by simp only [Branches.substitute, Branches.erasePayloads, next.erasePayloads_substitute, rest.erasePayloads_substitute]
end

theorem Term.erasePayloads_unfold {depth : Nat} (body : Term Guard Label SortName (depth + 1)) :
    body.unfold.erasePayloads = body.erasePayloads.unfold := by
  unfold unfold
  rw [body.erasePayloads_substitute]
  congr 1
  funext index
  exact Fin.cases rfl (fun previous => by simp [Term.erasePayloads]) index

theorem Term.Exposes.erasePayloads {depth : Nat} {before head : Term Guard Label SortName depth}
    (seen : before.Exposes head) : before.erasePayloads.Exposes head.erasePayloads := by
  induction seen with
  | «end» => exact .end
  | branch => exact .branch
  | unfold _ ih => exact .unfold (by simpa only [Term.erasePayloads_unfold] using ih)

theorem Term.Exposes.before_erasePayloads {depth : Nat} {before : Term Guard Label SortName depth}
    {head : Term Guard Label Unit depth} (seen : before.erasePayloads.Exposes head) :
    ∃ original, before.Exposes original ∧ original.erasePayloads = head := by
  generalize same : before.erasePayloads = erased at seen
  induction seen generalizing before with
  | «end» =>
    cases before <;> cases same
    exact ⟨_, .end, rfl⟩
  | branch =>
    cases before <;> cases same
    exact ⟨_, .branch, rfl⟩
  | unfold _ ih =>
    cases before with
    | mu body =>
      obtain rfl : body.erasePayloads = _ := Term.mu.inj same
      obtain ⟨original, exposed, rfl⟩ := ih (before := body.unfold) body.erasePayloads_unfold
      exact ⟨original, .unfold exposed, rfl⟩
    | «end» | var | branch => cases same

private theorem Branches.erasePayloads_alternatives :
    ∀ {depth : Nat} (rest : Branches Guard Label SortName depth),
      rest.erasePayloads.alternatives =
        rest.alternatives.map (fun alt => alt.erasePayloads.map Term.erasePayloads)
  | _, .nil => rfl
  | _, .cons _ _ _ rest =>
    by simp only [Branches.erasePayloads, Branches.alternatives, List.map_cons,
      Local.Alternative.erasePayloads, Local.Alternative.map, rest.erasePayloads_alternatives]

local notation "L" => Local Role Label SortName 0

private theorem Local.headView_erasePayloads (type : L) :
    headView type.erasePayloads = (headView type).map (fun head => head.erasePayloads.map Term.erasePayloads) := by
  cases type with
  | «end» | mu | var => rfl
  | branch guard _ _ _ rest =>
    cases guard
    simp only [Term.erasePayloads, headView, Option.map_some, Head.erasePayloads, Head.map,
      List.map_map, Function.comp_def, Alternative.map, Alternative.erasePayloads, rest.erasePayloads_alternatives]

theorem Local.observes_erasePayloads {type : L} {head : Local.Head Role Label SortName L}
    (seen : Local.observes type head) :
    Local.observes type.erasePayloads (head.erasePayloads.map Term.erasePayloads) := by
  obtain ⟨_, exposed, shown⟩ := seen
  exact ⟨_, exposed.erasePayloads, by simp only [Local.headView_erasePayloads, shown, Option.map_some]⟩

theorem Local.observes_before_erasePayloads {type : L}
    {head : Local.Head Role Label Unit (Local Role Label Unit 0)}
    (seen : Local.observes type.erasePayloads head) :
    ∃ original, Local.observes type original ∧ original.erasePayloads.map Term.erasePayloads = head := by
  obtain ⟨_, exposed, shown⟩ := seen
  obtain ⟨original, visible, rfl⟩ := exposed.before_erasePayloads
  rw [Local.headView_erasePayloads] at shown
  obtain ⟨head, seen, rfl⟩ := Option.map_eq_some_iff.mp shown
  exact ⟨head, ⟨original, visible, seen⟩, rfl⟩

namespace Local

theorem observes_erasure_translates :
    Observe.Translates (Observe.erasePayloads (observes (Role := Role) (Label := Label) (SortName := SortName)))
      observes Term.erasePayloads := by
  intro source head
  constructor
  · intro seen
    obtain ⟨original, observes, same⟩ := observes_before_erasePayloads seen
    exact ⟨original.erasePayloads, ⟨original, observes, rfl⟩, same⟩
  · rintro ⟨_, ⟨original, seen, rfl⟩, rfl⟩
    exact observes_erasePayloads seen

/-- Erasing a scoped payload-variance judgement gives an equality-payload
subtyping judgement on the erased scoped syntax. -/
theorem Async.AsyncSubSubsort.eraseScopedPayloads {subsort : SortName → SortName → Prop}
    {candidate expected : L} (related : Async.AsyncSubSubsort subsort observes observes candidate expected) :
    Async.AsyncSubtype candidate.erasePayloads expected.erasePayloads :=
  related.erasePayloads.translate observes_erasure_translates observes_erasure_translates

end Local

mutual
  theorem Term.guardedFrom_erasePayloads :
      ∀ {depth : Nat} (type : Term Guard Label SortName depth) (flags : Fin depth → Bool),
        type.erasePayloads.guardedFrom flags = type.guardedFrom flags
    | _, .end, _ | _, .var _, _ => rfl
    | _, .mu body, _ => by simp only [Term.erasePayloads, Term.guardedFrom, body.guardedFrom_erasePayloads]
    | _, .branch _ _ _ next rest, _ =>
      by simp only [Term.erasePayloads, Term.guardedFrom, next.guardedFrom_erasePayloads, rest.guardedContinuations_erasePayloads]

  theorem Branches.guardedContinuations_erasePayloads :
      ∀ {depth : Nat} (rest : Branches Guard Label SortName depth),
        rest.erasePayloads.guardedContinuations = rest.guardedContinuations
    | _, .nil => rfl
    | _, .cons _ _ next rest =>
      by simp only [Branches.erasePayloads, Branches.guardedContinuations,
        next.guardedFrom_erasePayloads, rest.guardedContinuations_erasePayloads]
end

@[simp] theorem Term.guarded_erasePayloads {depth : Nat} (type : Term Guard Label SortName depth) :
    type.erasePayloads.guarded = type.guarded := type.guardedFrom_erasePayloads _

private theorem Branches.labels_erasePayloads :
    ∀ {depth : Nat} (rest : Branches Guard Label SortName depth), rest.erasePayloads.labels = rest.labels
  | _, .nil => rfl
  | _, .cons _ _ _ rest => by simp only [Branches.erasePayloads, Branches.labels, rest.labels_erasePayloads]

mutual
  @[simp] theorem Term.distinctLabels_erasePayloads [DecidableEq Label] :
      ∀ {depth : Nat} (type : Term Guard Label SortName depth),
        type.erasePayloads.distinctLabels = type.distinctLabels
    | _, .end | _, .var _ => rfl
    | _, .mu body => by simp only [Term.erasePayloads, Term.distinctLabels, body.distinctLabels_erasePayloads]
    | _, .branch _ _ _ next rest =>
      by simp only [Term.erasePayloads, Term.distinctLabels, rest.labels_erasePayloads,
        next.distinctLabels_erasePayloads, rest.distinctAlternatives_erasePayloads]

  theorem Branches.distinctAlternatives_erasePayloads [DecidableEq Label] :
      ∀ {depth : Nat} (rest : Branches Guard Label SortName depth),
        rest.erasePayloads.distinctAlternatives = rest.distinctAlternatives
    | _, .nil => rfl
    | _, .cons _ _ next rest =>
      by simp only [Branches.erasePayloads, Branches.distinctAlternatives,
        next.distinctLabels_erasePayloads, rest.distinctAlternatives_erasePayloads]
end

mutual
  @[simp] theorem Term.allGuards_erasePayloads (allowed : Guard → Prop) :
      ∀ {depth : Nat} (type : Term Guard Label SortName depth),
        type.erasePayloads.AllGuards allowed ↔ type.AllGuards allowed
    | _, .end | _, .var _ => Iff.rfl
    | _, .mu body => by simp only [Term.erasePayloads, Term.AllGuards, body.allGuards_erasePayloads]
    | _, .branch _ _ _ next rest =>
      by simp only [Term.erasePayloads, Term.AllGuards, next.allGuards_erasePayloads, rest.allGuards_erasePayloads]

  theorem Branches.allGuards_erasePayloads (allowed : Guard → Prop) :
      ∀ {depth : Nat} (rest : Branches Guard Label SortName depth),
        rest.erasePayloads.AllGuards allowed ↔ rest.AllGuards allowed
    | _, .nil => Iff.rfl
    | _, .cons _ _ next rest =>
      by simp only [Branches.erasePayloads, Branches.AllGuards, next.allGuards_erasePayloads, rest.allGuards_erasePayloads]
end

end Mpst.Scoped
