import Mpst.Theory.Projection

namespace Mpst

variable {Role Label SortName : Type}
variable [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]

/-- Look up a labelled alternative. The projector checks labels are distinct. -/
def pickAlternative {Cont : Type} (label : Label) (choices : List (Label × List SortName × Cont)) :
    Option (Label × List SortName × Cont) :=
  choices.find? (fun choice => decide (choice.1 = label))

omit [DecidableEq SortName] in
theorem pickAlternative_eq_of_mem {Cont : Type} {choices : List (Label × List SortName × Cont)}
    {choice : Label × List SortName × Cont} (distinct : (choices.map Prod.fst).Nodup)
    (member : choice ∈ choices) : pickAlternative choice.1 choices = some choice := by
  induction choices with
  | nil => simp at member
  | cons first rest ih =>
    have ⟨fresh, tailDistinct⟩ := List.nodup_cons.mp distinct
    rcases List.mem_cons.mp member with same | tailMember
    · subst first
      simp [pickAlternative]
    · have different : first.1 ≠ choice.1 := by
        intro same
        exact fresh (same ▸ List.mem_map.mpr ⟨choice, tailMember, rfl⟩)
      simpa [pickAlternative, different] using ih tailDistinct tailMember

omit [DecidableEq SortName] in
theorem pickAlternative_map {Cont Next : Type} (f : Cont → Next) (label : Label)
    (choices : List (Label × List SortName × Cont)) :
    pickAlternative label (choices.map (fun alt => (alt.1, alt.2.1, f alt.2.2))) =
    (pickAlternative label choices).map (fun alt => (alt.1, alt.2.1, f alt.2.2)) := by
  induction choices with
  | nil => rfl
  | cons head tail ih =>
    by_cases labelMatches : head.1 = label
    · simp [pickAlternative, labelMatches]
    · simpa [pickAlternative, labelMatches] using ih

omit [DecidableEq SortName] in
theorem pickAlternative_some {Cont : Type} {choices : List (Label × List SortName × Cont)}
    {choice : Label × List SortName × Cont} {label : Label}
    (found : pickAlternative label choices = some choice) : choice ∈ choices ∧ choice.1 = label := by
  refine ⟨List.mem_of_find?_eq_some found, ?_⟩
  exact of_decide_eq_true (List.find?_some (p := fun (alt : Label × List SortName × Cont) => decide (alt.1 = label)) found)

namespace Local

/-- Consume one local prefix on the given channel. Other nodes have no such step. -/
def consume (dir : Direction) (peer : Role) (label : Label) (payloads : List SortName) :
    Local Role Label SortName → Option (Local Role Label SortName)
  | .branch headDir headPeer first rest =>
    if dir = headDir ∧ peer = headPeer then
      match pickAlternative label (first :: rest) with
      | some (_, sorts, next) => if sorts = payloads then some next else none
      | none => none
    else none
  | _ => none

/-- One endpoint's contribution to an atomic synchronous communication. -/
def advance (action : Communication Role Label SortName) (observer : Role)
    (current : Local Role Label SortName) : Option (Local Role Label SortName) :=
  if observer = action.sender then
    consume .send action.receiver action.label action.payloads current
  else if observer = action.receiver then
    consume .receive action.sender action.label action.payloads current
  else some current

@[simp] theorem advance_sender (action : Communication Role Label SortName)
    (localType : Local Role Label SortName) :
    advance action action.sender localType =
      consume .send action.receiver action.label action.payloads localType := by
  simp [advance]

@[simp] theorem advance_receiver (action : Communication Role Label SortName)
    (localType : Local Role Label SortName) :
    advance action action.receiver localType =
      consume .receive action.sender action.label action.payloads localType := by
  simp [advance, Ne.symm action.distinct]

theorem advance_other {action : Communication Role Label SortName} {observer : Role}
    (notSender : observer ≠ action.sender) (notReceiver : observer ≠ action.receiver)
    (localType : Local Role Label SortName) :
    advance action observer localType = some localType := by
  simp [advance, notSender, notReceiver]

theorem consume_branch {dir : Direction} {peer : Role} {label : Label} {sorts : List SortName}
    {first : Alternative Role Label SortName} {rest : List (Alternative Role Label SortName)}
    {next : Local Role Label SortName}
    (found : pickAlternative label (first :: rest) = some (label, sorts, next)) :
    consume dir peer label sorts (.branch dir peer first rest) = some next := by
  simp [consume, found]

theorem consume_branch_inv {dir headDir : Direction} {peer headPeer : Role}
    {label : Label} {payloads : List SortName}
    {first : Alternative Role Label SortName} {rest : List (Alternative Role Label SortName)}
    {next : Local Role Label SortName}
    (step : consume dir peer label payloads (.branch headDir headPeer first rest) = some next) :
    dir = headDir ∧ peer = headPeer ∧
      pickAlternative label (first :: rest) = some (label, payloads, next) := by
  rw [consume] at step
  by_cases same : dir = headDir ∧ peer = headPeer
  · rw [ite_eq_left same] at step
    cases found : pickAlternative label (first :: rest) with
    | none => simp [found] at step
    | some choice =>
      obtain ⟨name, sorts, continuation⟩ := choice
      by_cases payloadMatch : sorts = payloads
      · have after : continuation = next := by simpa [found, payloadMatch] using step
        have labelMatch : name = label := (pickAlternative_some found).2
        exact ⟨same.1, same.2, by simp [labelMatch, payloadMatch, after]⟩
      · simp [found, payloadMatch] at step
  · simp [same] at step

abbrev Configuration (Role Label SortName : Type) := Role → Local Role Label SortName

def ConfigStep (action : Communication Role Label SortName)
    (before after : Configuration Role Label SortName) : Prop :=
  ∀ role, advance action role (before role) = some (after role)

end Local

namespace Global

def Projects (g : Global Role Label SortName) (endpoint : Local.Configuration Role Label SortName) :
    Prop :=
  ∀ role, project role g = some (endpoint role)

def view (g : Global Role Label SortName) (role : Role) : Local Role Label SortName :=
  (project role g).getD .end

def localAlternative (role : Role) (alt : Alternative Role Label SortName) :
    Local.Alternative Role Label SortName :=
  (alt.1, alt.2.1, view alt.2.2 role)

def ProjectableBranches (role : Role) (alts : List (Alternative Role Label SortName)) : Prop :=
  ∀ alt ∈ alts, (project role alt.2.2).isSome

theorem projectableBranches_cons {role : Role} {first : Alternative Role Label SortName}
    {rest : List (Alternative Role Label SortName)} :
    ProjectableBranches role (first :: rest) ↔
      (project role first.2.2).isSome ∧ ProjectableBranches role rest := by
  constructor
  · intro projectable
    exact ⟨projectable first (List.mem_cons_self), fun alt member =>
      projectable alt (List.mem_cons_of_mem _ member)⟩
  · rintro ⟨head, tail⟩ alt member
    rcases List.mem_cons.mp member with rfl | member
    · exact head
    · exact tail alt member

theorem project_eq_view {role : Role} {g : Global Role Label SortName}
    (existsView : (project role g).isSome) : project role g = some (view g role) := by
  cases h : project role g with
  | none => simp [h] at existsView
  | some result => simp [view, h]

theorem projectAlternative_spec {role : Role} {alt : Alternative Role Label SortName}
    {localAlt : Local.Alternative Role Label SortName} :
    projectAlternative role alt = some localAlt ↔
      (project role alt.2.2).isSome ∧ localAlt = localAlternative role alt := by
  rcases alt with ⟨label, sorts, next⟩
  rw [projectAlternative]
  cases h : project role next <;> simp [h, localAlternative, view, eq_comm]

theorem projectAlternatives_spec {role : Role} {alts : List (Alternative Role Label SortName)}
    {results : List (Local.Alternative Role Label SortName)} :
    projectAlternatives role alts = some results ↔
      ProjectableBranches role alts ∧ results = alts.map (localAlternative role) := by
  induction alts generalizing results with
  | nil =>
    rw [projectAlternatives, Option.some.injEq]
    exact ⟨fun h => ⟨(fun _ mem => nomatch mem), h.symm⟩, fun h => h.2.symm⟩
  | cons first rest ih =>
    rw [projectAlternatives, projectableBranches_cons, List.map_cons]
    cases hFirst : projectAlternative role first with
    | none =>
      have impossible : ¬ (project role first.2.2).isSome := by
        intro someProjection
        have yes := projectAlternative_spec (localAlt := localAlternative role first) |>.mpr
          ⟨someProjection, rfl⟩
        rw [hFirst] at yes
        cases yes
      exact ⟨(fun h => nomatch h), fun h => (impossible h.1.1).elim⟩
    | some firstResult =>
      obtain ⟨headProj, rfl⟩ := projectAlternative_spec.mp hFirst
      cases hTail : projectAlternatives role rest with
      | none =>
        have impossible : ¬ ProjectableBranches role rest := by
          intro someProjection
          have yes := (ih (results := rest.map (localAlternative role))).mpr ⟨someProjection, rfl⟩
          rw [hTail] at yes
          cases yes
        exact ⟨(fun h => nomatch h), fun h => (impossible h.1.2).elim⟩
      | some tailResults =>
        obtain ⟨tailProj, rfl⟩ := ih.mp hTail
        exact ⟨fun h => ⟨⟨headProj, tailProj⟩, (Option.some.inj h).symm⟩,
          fun h => congrArg some h.2.symm⟩

/-- Assemble the three cases of the projection of a choice. -/
def combine (role sender receiver : Role) (first : Local.Alternative Role Label SortName)
    (rest : List (Local.Alternative Role Label SortName)) : Option (Local Role Label SortName) :=
  if role = sender then some (.branch .send receiver first rest)
  else if role = receiver then some (.branch .receive sender first rest)
  else Local.merge first.2.2 (rest.map (fun alt => alt.2.2))

theorem projectChoice_spec {role sender receiver : Role} {distinct : sender ≠ receiver}
    {first : Alternative Role Label SortName} {rest : List (Alternative Role Label SortName)}
    {result : Local Role Label SortName} :
    project role (.comm sender receiver distinct first rest) = some result ↔
      ((first :: rest).map Prod.fst).Nodup ∧ ProjectableBranches role (first :: rest) ∧
      combine role sender receiver (localAlternative role first) (rest.map (localAlternative role)) =
        some result := by
  by_cases labels : ((first :: rest).map Prod.fst).Nodup
  · rw [project, ite_eq_right (not_not_intro labels), projectableBranches_cons]
    cases head : projectAlternative role first with
    | none =>
      have impossible : ¬ (project role first.2.2).isSome := by
        intro present
        have yes := projectAlternative_spec.mpr ⟨present, rfl⟩
        rw [head] at yes
        cases yes
      exact ⟨(fun h => nomatch h), fun h => (impossible h.2.1.1).elim⟩
    | some headResult =>
      obtain ⟨headProj, rfl⟩ := projectAlternative_spec.mp head
      cases tail : projectAlternatives role rest with
      | none =>
        have impossible : ¬ ProjectableBranches role rest := by
          intro present
          have yes := projectAlternatives_spec.mpr ⟨present, rfl⟩
          rw [tail] at yes
          cases yes
        exact ⟨(fun h => nomatch h), fun h => (impossible h.2.1.2).elim⟩
      | some tailResults =>
        obtain ⟨tailProj, rfl⟩ := projectAlternatives_spec.mp tail
        exact ⟨fun h => ⟨labels, ⟨headProj, tailProj⟩, h⟩, fun h => h.2.2⟩
  · rw [project, ite_eq_left labels]
    exact ⟨(fun h => nomatch h), fun h => (labels h.1).elim⟩

end Global

end Mpst
