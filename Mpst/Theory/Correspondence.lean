import Mpst.Theory.ProjectionFacts

namespace Mpst.Global

variable {Role Label SortName : Type}
variable [DecidableEq Role] [DecidableEq Label] [DecidableEq SortName]

local notation "G" => Global Role Label SortName
local notation "Alts" => List (Alternative Role Label SortName)
local notation "Act" => Communication Role Label SortName

private theorem view_of_eq {g : G} {r : Role} {t : Local Role Label SortName}
    (h : project r g = some t) : view g r = t := by
  simp [view, h]

private theorem hidden_choice {r p q : Role} {first : Alternative Role Label SortName}
    {rest : Alts} {localType : Local Role Label SortName}
    (awaySender : r ≠ p) (awayReceiver : r ≠ q)
    (combined : combine r p q (localAlternative r first) (rest.map (localAlternative r)) =
      some localType) :
    ∀ alt ∈ first :: rest, view alt.2.2 r = localType := by
  have merged := Local.merge_eq_some.mp
    (show Local.merge (view first.2.2 r) (rest.map (fun alt => view alt.2.2 r)) = some localType by
      simpa [combine, awaySender, awayReceiver, localAlternative, List.map_map, Function.comp_def]
        using combined)
  intro alt member
  rcases List.mem_cons.mp member with same | later
  · subst alt
    exact merged.1.symm
  · exact (merged.2 _ (List.mem_map.mpr ⟨alt, later, rfl⟩)).trans merged.1.symm

private def ViewStep (a : Act) (r : Role) (before after : G) : Prop :=
  (project r after).isSome ∧ Local.advance a r (view before r) = some (view after r)

private inductive ViewsStep (a : Act) (r : Role) : Alts → Alts → Prop where
  | nil : ViewsStep a r [] []
  | cons :
      ViewStep a r before after → ViewsStep a r rest newRest →
        ViewsStep a r ((label, sorts, before) :: rest) ((label, sorts, after) :: newRest)

private theorem ViewsStep.projectable {a : Act} {r : Role} {before after : Alts}
    (steps : ViewsStep a r before after) : ProjectableBranches r after := by
  induction steps with
  | nil => intro alt mem; cases mem
  | cons head _ ih => exact projectableBranches_cons.mpr ⟨head.1, ih⟩

private theorem ViewsStep.sameLabels {a : Act} {r : Role} {before after : Alts}
    (steps : ViewsStep a r before after) : after.map Prod.fst = before.map Prod.fst := by
  induction steps with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem ViewsStep.sameWhenInactive {a : Act} {r : Role} {before after : Alts}
    (steps : ViewsStep a r before after) (hs : r ≠ a.sender) (hr : r ≠ a.receiver) :
    after.map (localAlternative r) = before.map (localAlternative r) := by
  induction steps with
  | nil => rfl
  | cons head _ ih =>
    have same := head.2
    rw [Local.advance_other hs hr] at same
    simp [ih, localAlternative, Option.some.inj same]

private theorem ViewsStep.uniformResult {a : Act} {r : Role} {before after : Alts}
    {old new : Local Role Label SortName}
    (steps : ViewsStep a r before after) (move : Local.advance a r old = some new)
    (agree : ∀ alt ∈ before, view alt.2.2 r = old) :
    ∀ alt ∈ after, view alt.2.2 r = new := by
  induction steps with
  | nil => intro alt mem; cases mem
  | cons head _ ih =>
    intro alt mem
    rcases List.mem_cons.mp mem with same | later
    · subst alt
      have run := head.2
      rw [agree _ List.mem_cons_self, move] at run
      exact (Option.some.inj run).symm
    · exact ih (fun b member => agree b (List.mem_cons_of_mem _ member)) alt later

private theorem view_select {a : Act} {r : Role} {first : Alternative Role Label SortName}
    {rest : Alts} {next : G}
    (member : (a.label, a.payloads, next) ∈ first :: rest)
    (available : (project r (.comm a.sender a.receiver a.distinct first rest)).isSome) :
    ViewStep a r (.comm a.sender a.receiver a.distinct first rest) next := by
  obtain ⟨distinct, children, shape⟩ := projectChoice_spec.mp (project_eq_view available)
  refine ⟨children _ member, ?_⟩
  have picked : pickAlternative a.label
      (localAlternative r first :: rest.map (localAlternative r)) =
      some (a.label, a.payloads, view next r) := by
    have chosen := pickAlternative_eq_of_mem distinct member
    change pickAlternative a.label (first :: rest) = _ at chosen
    change pickAlternative a.label
      ((first :: rest).map (fun alt => (alt.1, alt.2.1, view alt.2.2 r))) = _
    rw [pickAlternative_map (fun (g : G) => view g r), chosen]
    rfl
  by_cases send : r = a.sender
  · have shape' : .branch .send a.receiver (localAlternative r first)
        (rest.map (localAlternative r)) = view (.comm a.sender a.receiver a.distinct first rest) r :=
      Option.some.inj (by simpa [combine, send] using shape)
    rw [← shape', send, Local.advance_sender]
    exact Local.consume_branch (by simpa [send] using picked)
  by_cases recv : r = a.receiver
  · have shape' : .branch .receive a.sender (localAlternative r first)
        (rest.map (localAlternative r)) = view (.comm a.sender a.receiver a.distinct first rest) r :=
      Option.some.inj (by simpa [combine, recv, Ne.symm a.distinct] using shape)
    rw [← shape', recv, Local.advance_receiver]
    exact Local.consume_branch (by simpa [recv] using picked)
  have agreed := hidden_choice send recv shape _ member
  rw [Local.advance_other send recv, agreed]

private theorem view_commute {a : Act} {r p q : Role} {distinct : p ≠ q}
    {label : Label} {sorts : List SortName} {head nextHead : G} {rest nextRest : Alts}
    (outside : a.Disjoint p q) (headStep : ViewStep a r head nextHead)
    (tailSteps : ViewsStep a r rest nextRest)
    (available : (project r (.comm p q distinct (label, sorts, head) rest)).isSome) :
    ViewStep a r (.comm p q distinct (label, sorts, head) rest)
      (.comm p q distinct (label, sorts, nextHead) nextRest) := by
  let before : G := .comm p q distinct (label, sorts, head) rest
  let after : G := .comm p q distinct (label, sorts, nextHead) nextRest
  obtain ⟨labels, _, shape⟩ := projectChoice_spec.mp (project_eq_view available)
  have newLabels : (((label, sorts, nextHead) :: nextRest).map Prod.fst).Nodup := by
    simpa only [List.map_cons, tailSteps.sameLabels] using labels
  have newChildren : ProjectableBranches r ((label, sorts, nextHead) :: nextRest) :=
    projectableBranches_cons.mpr ⟨headStep.1, tailSteps.projectable⟩
  suffices ∃ result, project r after = some result ∧
      Local.advance a r (view before r) = some result by
    obtain ⟨result, projected, localStep⟩ := this
    change ViewStep a r before after
    exact ⟨by simp [projected], by rw [view_of_eq projected]; exact localStep⟩
  by_cases atChannel : r = p ∨ r = q
  · have senderAway : r ≠ a.sender := by
      rcases atChannel with rfl | rfl
      · exact Ne.symm outside.1
      · exact Ne.symm outside.2.1
    have receiverAway : r ≠ a.receiver := by
      rcases atChannel with rfl | rfl
      · exact Ne.symm outside.2.2.1
      · exact Ne.symm outside.2.2.2
    have same := headStep.2
    rw [Local.advance_other senderAway receiverAway] at same
    refine ⟨view before r, projectChoice_spec.mpr ⟨newLabels, newChildren, ?_⟩,
      Local.advance_other senderAway receiverAway _⟩
    rw [tailSteps.sameWhenInactive senderAway receiverAway]
    simpa [localAlternative, ← Option.some.inj same] using shape
  · have notP : r ≠ p := fun eq => atChannel (.inl eq)
    have notQ : r ≠ q := fun eq => atChannel (.inr eq)
    have agreement := hidden_choice notP notQ shape
    have move : Local.advance a r (view before r) = some (view nextHead r) := by
      exact (agreement _ List.mem_cons_self) ▸ headStep.2
    have equalAfter := tailSteps.uniformResult move (fun alt member =>
      agreement alt (List.mem_cons_of_mem _ member))
    refine ⟨view nextHead r, projectChoice_spec.mpr ⟨newLabels, newChildren, ?_⟩, move⟩
    simp only [combine, ite_eq_right notP, ite_eq_right notQ]
    apply Local.merge_eq_some.mpr
    refine ⟨rfl, fun alt mem => ?_⟩
    obtain ⟨source, sourceMem, rfl⟩ := List.mem_map.mp mem
    obtain ⟨original, originalMem, rfl⟩ := List.mem_map.mp sourceMem
    exact equalAfter original originalMem

private theorem view_step {a : Act} {r : Role} {before after : G}
    (step : Step a before after) (available : (project r before).isSome) :
    ViewStep a r before after := by
  revert available
  refine Step.rec
    (motive_1 := fun before after _ => (project r before).isSome → ViewStep a r before after)
    (motive_2 := fun before after _ => ProjectableBranches r before → ViewsStep a r before after)
    ?_ ?_ ?_ ?_ ?_ step
  · intro _ _ _ member ready
    exact view_select member ready
  · intro _ _ _ _ ready
    simp [project] at ready
  · intro _ _ _ _ _ _ _ _ _ disjoint _ _ first others ready
    obtain ⟨_, children, _⟩ := projectChoice_spec.mp (project_eq_view ready)
    obtain ⟨head, rest⟩ := projectableBranches_cons.mp children
    exact view_commute disjoint (first head) (others rest) ready
  · intro _
    exact .nil
  · intro _ _ _ _ _ _ _ _ first others ready
    obtain ⟨head, rest⟩ := projectableBranches_cons.mp ready
    exact .cons (first head) (others rest)

/-- Synchronous global reduction preserves plain-merge projectability and
is simulated by a matching pair of local transitions. -/
theorem projection_sound {a : Act} {before after : G}
    {initial : Local.Configuration Role Label SortName}
    (steps : Step a before after) (projection : Projects before initial) :
    ∃ result, Projects after result ∧ Local.ConfigStep a initial result := by
  refine ⟨view after, ?_, ?_⟩
  · intro r
    exact project_eq_view (view_step steps (by simp [projection r])).1
  · intro r
    exact (view_of_eq (projection r)) ▸ (view_step steps (by simp [projection r])).2

private def Ready (a : Act) (g : G) : Prop :=
  (∃ current next, project a.sender g = some current ∧
    Local.consume .send a.receiver a.label a.payloads current = some next) ∧
  (∃ current next, project a.receiver g = some current ∧
    Local.consume .receive a.sender a.label a.payloads current = some next)

private theorem stepOfSelection {a : Act} {first : Alternative Role Label SortName}
    {rest : Alts} {next : Local Role Label SortName}
    (found : pickAlternative a.label (localAlternative a.sender first :: rest.map (localAlternative a.sender)) =
      some (a.label, a.payloads, next)) :
    ∃ after, Step a (.comm a.sender a.receiver a.distinct first rest) after := by
  change pickAlternative a.label
    ((first :: rest).map (fun alt => (alt.1, alt.2.1, view alt.2.2 a.sender))) = _ at found
  rw [pickAlternative_map (fun (g : G) => view g a.sender)] at found
  cases choice : pickAlternative a.label (first :: rest) with
  | none => simp [choice] at found
  | some candidate =>
    obtain ⟨label, sorts, after⟩ := candidate
    have keys : label = a.label ∧ sorts = a.payloads ∧ view after a.sender = next := by
      simpa [choice] using found
    obtain ⟨rfl, rfl, _⟩ := keys
    exact ⟨after, .select (pickAlternative_some choice).1⟩

private theorem readyChoice {a : Act} {p q : Role} {distinct : p ≠ q}
    {first : Alternative Role Label SortName} {rest : Alts}
    (ready : Ready a (.comm p q distinct first rest)) :
    (∃ after, Step a (.comm p q distinct first rest) after) ∨
      (a.Disjoint p q ∧ ∀ alt ∈ first :: rest, Ready a alt.2.2) := by
  obtain ⟨⟨outgoing, outNext, outProj, outStep⟩, ⟨incoming, inNext, inProj, inStep⟩⟩ := ready
  obtain ⟨_, outChildren, outShape⟩ := projectChoice_spec.mp outProj
  obtain ⟨_, inChildren, inShape⟩ := projectChoice_spec.mp inProj
  by_cases outP : a.sender = p
  · have localEq : outgoing = .branch .send q (localAlternative a.sender first)
        (rest.map (localAlternative a.sender)) :=
      (Option.some.inj (by simpa [combine, outP] using outShape)).symm
    rw [localEq] at outStep
    obtain ⟨_, dst, found⟩ := Local.consume_branch_inv outStep
    subst p
    subst q
    exact .inl (stepOfSelection found)
  by_cases outQ : a.sender = q
  · have localEq : outgoing = .branch .receive p (localAlternative a.sender first)
        (rest.map (localAlternative a.sender)) :=
      (Option.some.inj (by simpa [combine, outQ, Ne.symm distinct] using outShape)).symm
    rw [localEq] at outStep
    cases (Local.consume_branch_inv outStep).1
  by_cases inP : a.receiver = p
  · have localEq : incoming = .branch .send q (localAlternative a.receiver first)
        (rest.map (localAlternative a.receiver)) :=
      (Option.some.inj (by simpa [combine, inP] using inShape)).symm
    rw [localEq] at inStep
    cases (Local.consume_branch_inv inStep).1
  by_cases inQ : a.receiver = q
  · have localEq : incoming = .branch .receive p (localAlternative a.receiver first)
        (rest.map (localAlternative a.receiver)) :=
      (Option.some.inj (by simpa [combine, inQ, Ne.symm distinct] using inShape)).symm
    rw [localEq] at inStep
    exact (outP (Local.consume_branch_inv inStep).2.1).elim
  refine .inr ⟨⟨outP, outQ, inP, inQ⟩, fun alt member => ?_⟩
  have outView := project_eq_view (outChildren alt member)
  have inView := project_eq_view (inChildren alt member)
  rw [hidden_choice outP outQ outShape alt member] at outView
  rw [hidden_choice inP inQ inShape alt member] at inView
  exact ⟨⟨outgoing, outNext, outView, outStep⟩, ⟨incoming, inNext, inView, inStep⟩⟩

private theorem step_of_ready {a : Act} (g : G) (ready : Ready a g) :
    ∃ after, Step a g after := by
  revert ready
  refine Global.rec
    (motive_1 := fun g => Ready a g → ∃ after, Step a g after)
    (motive_2 := fun alt => Ready a alt.2.2 → ∃ after, Step a alt.2.2 after)
    (motive_3 := fun alts => (∀ alt ∈ alts, Ready a alt.2.2) →
      ∃ after, StepAlternatives a alts after)
    (motive_4 := fun pair => Ready a pair.2 → ∃ after, Step a pair.2 after)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ g
  · rintro ⟨⟨current, _, outProj, outStep⟩, _⟩
    have : current = .end := by simpa [project, eq_comm] using outProj
    subst current
    cases outStep
  · intro p q distinct first rest head tail ready
    rcases readyChoice ready with step | ⟨independent, each⟩
    · exact step
    · obtain ⟨nextHead, headStep⟩ := head (each _ List.mem_cons_self)
      obtain ⟨nextRest, restStep⟩ := tail (fun alt member => each alt (List.mem_cons_of_mem _ member))
      obtain ⟨label, sorts, first⟩ := first
      exact ⟨_, .commute independent headStep restStep⟩
  · rintro _ _ ⟨⟨_, _, outProj, _⟩, _⟩
    simp [project] at outProj
  · rintro _ ⟨⟨_, _, outProj, _⟩, _⟩
    simp [project] at outProj
  · intro _ _ ih
    exact ih
  · intro _
    exact ⟨[], .nil⟩
  · intro first rest head tail each
    obtain ⟨nextHead, headStep⟩ := head (each _ List.mem_cons_self)
    obtain ⟨nextRest, restStep⟩ := tail (fun alt member => each alt (List.mem_cons_of_mem _ member))
    obtain ⟨label, sorts, first⟩ := first
    exact ⟨_, .cons headStep restStep⟩
  · intro _ _ ih
    exact ih

/-- A rendezvous among the plain-merge projections reflects a global step
and yields the projected continuations of that step. -/
theorem projection_complete {a : Act} {before : G}
    {initial result : Local.Configuration Role Label SortName}
    (projection : Projects before initial) (move : Local.ConfigStep a initial result) :
    ∃ after, Step a before after ∧ Projects after result := by
  have ready : Ready a before :=
    ⟨⟨_, _, projection a.sender, by simpa using move a.sender⟩,
      ⟨_, _, projection a.receiver, by simpa using move a.receiver⟩⟩
  obtain ⟨after, step⟩ := step_of_ready before ready
  obtain ⟨intermediate, projects, steps⟩ := projection_sound step projection
  have equal : intermediate = result := funext fun role =>
    Option.some.inj ((steps role).symm.trans (move role))
  exact ⟨after, step, equal ▸ projects⟩

/-- For acyclic projectable global types, synchronous reduction and local
rendezvous agree on both the action and the projected residual. -/
theorem projection_step_iff {a : Act} {before : G}
    {initial result : Local.Configuration Role Label SortName}
    (projection : Projects before initial) :
    Local.ConfigStep a initial result ↔ ∃ after, Step a before after ∧ Projects after result := by
  constructor
  · exact projection_complete projection
  · rintro ⟨after, step, expected⟩
    obtain ⟨intermediate, actual, moves⟩ := projection_sound step projection
    have equal : intermediate = result := funext fun role =>
      Option.some.inj ((actual role).symm.trans (expected role))
    exact equal ▸ moves

end Mpst.Global
