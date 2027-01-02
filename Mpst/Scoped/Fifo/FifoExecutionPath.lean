import Mpst.Scoped.Async.Subtyping.Definition
import Mpst.Theory.Fifo.ExecutionPrefix

namespace Mpst.Cfsm.Execution

open Scoped.Local.Async (Path)

variable {n : Nat} {Message State A : Type}
variable {step : Event n Message → State → State → Prop}

local notation "Fifo" => Event n Message
local notation "Exec" => Execution step

noncomputable def advanceProjection (run : Exec) (keep : Fifo → Prop) (view : Fifo → A)
    (start : Nat) : Option (A × Nat) :=
  (run.nextSelected keep start).map fun (index, event) => (view event, index + 1)

/-- Read the selected events from a FIFO execution in their original order. -/
noncomputable def projectedPath (run : Exec) (keep : Fifo → Prop) (view : Fifo → A) (start : Nat) : Path A :=
  Path.unfoldFrom (advanceProjection run keep view) start

noncomputable def projectedTrace (keep : Fifo → Prop) (view : Fifo → A) (trace : List Fifo) : List A := by
  classical
  exact trace.filterMap fun event => if keep event then some (view event) else none

theorem projectedTrace_eq_filterMap (keep : Fifo → Prop) [DecidablePred keep]
    (view : Fifo → A) (trace : List Fifo) :
    projectedTrace keep view trace = trace.filterMap (fun event => if keep event then some (view event) else none) := by
  unfold projectedTrace
  congr 1
  funext event
  by_cases selected : keep event <;> simp [selected]

private theorem projectedTrace_append (keep : Fifo → Prop) (view : Fifo → A) (first last : List Fifo) :
    projectedTrace keep view (first ++ last) = projectedTrace keep view first ++ projectedTrace keep view last :=
  List.filterMap_append

theorem projectedPath_ended_iff {run : Exec} {keep : Fifo → Prop} {view : Fifo → A} {start : Nat} :
    (projectedPath run keep view start).atIndex 0 = none ↔ run.nextSelected keep start = none := by
  rw [projectedPath, Path.unfoldFrom_head, advanceProjection]
  cases run.nextSelected keep start <;> simp

theorem projectedPath_head_of_selected {run : Exec} {keep : Fifo → Prop} {view : Fifo → A}
    {start index : Nat} {event : Fifo} (selected : run.nextSelected keep start = some (index, event)) :
    (projectedPath run keep view start).atIndex 0 = some (view event) := by
  simp [projectedPath, advanceProjection, selected]

theorem projectedPath_cons_selected {run : Exec} {keep : Fifo → Prop} {view : Fifo → A}
    {start index : Nat} {event : Fifo} (selected : run.nextSelected keep start = some (index, event)) :
    projectedPath run keep view start = Path.cons (view event) (projectedPath run keep view (index + 1)) := by
  have after : advanceProjection run keep view start = some (view event, index + 1) := by
    simp [advanceProjection, selected]
  exact (Path.eq_cons (projectedPath_head_of_selected selected)).trans
    (congrArg (Path.cons (view event)) (Path.unfoldFrom_tail after))

private theorem first_selected {run : Exec} {keep : Fifo → Prop} {start index : Nat} {event : Fifo}
    (later : start ≤ index) (fires : run.events index = some event) (active : keep event)
    (earliest : ∀ i, start ≤ i → i < index → ∀ other, run.events i = some other → ¬ keep other) :
    run.nextSelected keep start = some (index, event) := by
  cases picked : run.nextSelected keep start with
  | none =>
    exact ((Cfsm.Execution.nextSelected_none_iff _ _ _).mp picked index later event fires active).elim
  | some pair =>
    obtain ⟨time, other⟩ := pair
    obtain ⟨begins, emits, belongs, first⟩ := Cfsm.Execution.nextSelected_spec picked
    have same : time = index := by
      apply Nat.le_antisymm
      · exact Nat.le_of_not_gt (fun after => first index later after event fires active)
      · exact Nat.le_of_not_gt (fun before => earliest time begins before other emits belongs)
    subst time
    cases Option.some.inj (fires.symm.trans emits)
    rfl

theorem projectedPath_head_of_fired {run : Exec} {keep : Fifo → Prop} {view : Fifo → A}
    {index : Nat} {event : Fifo} (fired : run.events index = some event) (selected : keep event) :
    (projectedPath run keep view index).atIndex 0 = some (view event) :=
  projectedPath_head_of_selected (first_selected (Nat.le_refl index) fired selected
    (fun _ later before => (Nat.not_lt_of_ge later before).elim))

private theorem projectedPath_skip_idle (run : Exec) (keep : Fifo → Prop) (view : Fifo → A) (index : Nat)
    (idle : ∀ event, run.events index = some event → ¬ keep event) :
    projectedPath run keep view index = projectedPath run keep view (index + 1) := by
  cases selected : run.nextSelected keep index with
  | none =>
    have absent := (Cfsm.Execution.nextSelected_none_iff _ _ _).mp selected
    have later := (Cfsm.Execution.nextSelected_none_iff run keep (index + 1)).mpr
      (fun time after event fired => absent time (Nat.le_trans (Nat.le_succ _) after) event fired)
    rw [Path.eq_end (projectedPath_ended_iff.mpr selected), Path.eq_end (projectedPath_ended_iff.mpr later)]
  | some pair =>
    obtain ⟨time, event⟩ := pair
    obtain ⟨later, fires, active, earliest⟩ := Cfsm.Execution.nextSelected_spec selected
    have after : index + 1 ≤ time := by
      apply Nat.succ_le_of_lt
      exact Nat.lt_of_le_of_ne later (fun same => idle event (same.symm ▸ fires) active)
    have next := first_selected after fires active
      (fun i fromStart => earliest i (Nat.le_trans (Nat.le_succ _) fromStart))
    exact (projectedPath_cons_selected selected).trans (projectedPath_cons_selected next).symm

private theorem projectedPath_prepend_event (run : Exec) (keep : Fifo → Prop) (view : Fifo → A) (index : Nat) :
    projectedPath run keep view index =
      Path.prepend (projectedTrace keep view (run.events index).toList) (projectedPath run keep view (index + 1)) := by
  classical
  cases fired : run.events index with
  | none =>
    exact projectedPath_skip_idle run keep view index (fun _ move => by rw [fired] at move; cases move)
  | some event =>
    by_cases active : keep event
    · have picked := first_selected (Nat.le_refl index) fired active
        (fun _ later before => (Nat.not_lt_of_ge later before).elim)
      simpa only [Option.toList_some, projectedTrace, List.filterMap_cons, active, ite_true, List.filterMap_nil,
        Path.prepend_cons, Path.prepend_nil] using projectedPath_cons_selected picked
    · have idle (other : Fifo) (same : run.events index = some other) : ¬ keep other :=
        Option.some.inj (fired.symm.trans same) ▸ active
      simpa only [Option.toList_some, projectedTrace, List.filterMap_cons, ite_eq_right active, List.filterMap_nil,
        Path.prepend_nil] using projectedPath_skip_idle run keep view index idle

private theorem projectedSelection_suffix (run : Exec) (keep : Fifo → Prop) (start time : Nat) :
    (run.suffix start).nextSelected keep time =
      (run.nextSelected keep (start + time)).map
        (fun (index, event) => (index - start, event)) := by
  cases selected : run.nextSelected keep (start + time) with
  | none =>
    apply (Cfsm.Execution.nextSelected_none_iff _ _ _).mpr
    have idle := (Cfsm.Execution.nextSelected_none_iff _ _ _).mp selected
    exact fun i after event fired => idle (start + i) (Nat.add_le_add_left after _) event fired
  | some found =>
    obtain ⟨index, event⟩ := found
    obtain ⟨bound, fired, active, earliest⟩ := Cfsm.Execution.nextSelected_spec selected
    have atEnd : start + (index - start) = index := by omega
    have occurs : (run.suffix start).events (index - start) = some event := by
      simpa only [Cfsm.Execution.suffix, atEnd] using fired
    exact first_selected (by omega) occurs active
      (fun i after earlier other emits => earliest (start + i) (by omega) (by omega) other emits)

/-- Projecting a suffix keeps exactly the selected events from its cut onward. -/
theorem projectedPath_suffix (run : Exec) (keep : Fifo → Prop) (view : Fifo → A) (start time : Nat) :
    projectedPath (run.suffix start) keep view time = projectedPath run keep view (start + time) := by
  apply Path.ext
  funext position
  induction position generalizing time with
  | zero =>
    have paired := projectedSelection_suffix run keep start time
    cases selected : run.nextSelected keep (start + time) with
    | none =>
      rw [selected] at paired
      exact (projectedPath_ended_iff.mpr paired).trans (projectedPath_ended_iff.mpr selected).symm
    | some found =>
      obtain ⟨index, event⟩ := found
      rw [selected] at paired
      exact (projectedPath_head_of_selected paired).trans (projectedPath_head_of_selected selected).symm
  | succ position ih =>
    have paired := projectedSelection_suffix run keep start time
    cases selected : run.nextSelected keep (start + time) with
    | none =>
      rw [selected] at paired
      rw [Path.eq_end (projectedPath_ended_iff.mpr paired), Path.eq_end (projectedPath_ended_iff.mpr selected)]
    | some found =>
      obtain ⟨index, event⟩ := found
      rw [selected] at paired
      have bounds := (Cfsm.Execution.nextSelected_spec selected).1
      have atEnd : start + (index - start) = index := by omega
      rw [projectedPath_cons_selected paired, projectedPath_cons_selected selected]
      change (projectedPath (run.suffix start) keep view (index - start + 1)).atIndex position =
        (projectedPath run keep view (index + 1)).atIndex position
      simpa only [← Nat.add_assoc, atEnd] using ih (index - start + 1)

/-- The projected finite trace is a prefix of the entire projected path,
followed by the projection from the cut onward. -/
theorem projectedPath_prepend_traceBefore (run : Exec) (keep : Fifo → Prop) (view : Fifo → A) (time : Nat) :
    projectedPath run keep view 0 =
      Path.prepend (projectedTrace keep view (run.traceBefore time)) (projectedPath run keep view time) := by
  induction time with
  | zero => rfl
  | succ index ih =>
    rw [Cfsm.Execution.traceBefore_succ, projectedTrace_append, Path.prepend_append, ← projectedPath_prepend_event]
    exact ih

/-- The projected path depends only on the execution events. -/
theorem projectedPath_eq_of_events {Target : Type} {targetStep : Fifo → Target → Target → Prop}
    {run : Exec} {other : Execution targetStep} (same : ∀ i, run.events i = other.events i)
    (keep : Fifo → Prop) (view : Fifo → A) (start : Nat) :
    run.projectedPath keep view start = other.projectedPath keep view start := by
  have advance : advanceProjection run keep view = advanceProjection other keep view := by
    funext time
    unfold advanceProjection
    congr 1
    cases found : run.nextSelected keep time with
    | none =>
      have absent := (nextSelected_none_iff run keep time).mp found
      exact ((nextSelected_none_iff other keep time).mpr
        (fun i later event fired => absent i later event ((same i).trans fired))).symm
    | some pair =>
      obtain ⟨i, event⟩ := pair
      obtain ⟨later, fires, selected, earliest⟩ := nextSelected_spec found
      exact (first_selected later ((same i).symm.trans fires) selected
        (fun j first before action fired => earliest j first before action ((same j).trans fired))).symm
  simp only [projectedPath, advance]

/-- A projected action occurs exactly when an emitted, selected event
has that view. -/
theorem projectedPath_occurs_iff {run : Exec} {keep : Fifo → Prop} {view : Fifo → A} {wanted : A → Prop} :
    (run.projectedPath keep view 0).Occurs wanted ↔
      ∃ time event, run.events time = some event ∧ keep event ∧ wanted (view event) := by
  constructor
  · rintro ⟨index, action, present, accepts⟩
    suffices existsEvent : ∀ start, (run.projectedPath keep view start).atIndex index = some action →
        ∃ time event, run.events time = some event ∧ keep event ∧ wanted (view event) from
      existsEvent 0 present
    clear present
    induction index with
    | zero =>
      intro start found
      cases selection : run.nextSelected keep start with
      | none => cases ((projectedPath_ended_iff.mpr selection).symm.trans found)
      | some pair =>
        obtain ⟨time, event⟩ := pair
        obtain ⟨_, fires, retained, _⟩ := nextSelected_spec selection
        have sameView : view event = action :=
          Option.some.inj ((projectedPath_head_of_selected selection).symm.trans found)
        exact ⟨time, event, fires, retained, sameView.symm ▸ accepts⟩
    | succ index ih =>
      intro start found
      cases selection : run.nextSelected keep start with
      | none =>
        rw [Path.eq_end (projectedPath_ended_iff.mpr selection)] at found
        cases found
      | some pair =>
        obtain ⟨time, event⟩ := pair
        rw [projectedPath_cons_selected selection] at found
        exact ih (time + 1) found
  · classical
    rintro ⟨time, event, emitted, retained, wanted⟩
    rw [projectedPath_prepend_traceBefore run keep view (time + 1)]
    refine Path.occurs_prepend.mpr (.inl ⟨view event, ?_, wanted⟩)
    exact List.mem_filterMap.mpr ⟨event, mem_traceBefore_iff.mpr ⟨time, Nat.lt_succ_self _, emitted⟩,
      by simp [retained]⟩

end Mpst.Cfsm.Execution
