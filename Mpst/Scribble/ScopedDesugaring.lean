import Mpst.Scribble.Lower
import Mpst.Scribble.ScopedSubstitution
import Mpst.Scoped.Reduction

namespace Mpst.Scribble

variable {depth : Nat}

namespace ScopedControlBranches

inductive Selects (label : String) (sorts : List String) (next : ScopedControl depth) :
    ScopedControlBranches depth → Prop where
  | here : Selects label sorts next (.cons label sorts next rest)
  | there : Selects label sorts next rest → Selects label sorts next (.cons other payload continuation rest)

theorem Selects.encode {label : String} {sorts : List String} {next : ScopedControl depth}
    {rest : ScopedControlBranches depth} (selected : Selects label sorts next rest) :
    Scoped.Branches.Selects label sorts next.encode rest.encode := by
  induction selected with
  | here => exact .here
  | there _ ih => exact .there ih

theorem reflect_selection {label : String} {sorts : List String} :
    ∀ (rest : ScopedControlBranches depth) {next : ScopedGlobalType depth},
      Scoped.Branches.Selects label sorts next rest.encode →
        ∃ source, Selects label sorts source rest ∧ source.encode = next
  | .nil, _, selected => by cases selected
  | .cons _ _ next rest, _, selected => by
    rw [ScopedControlBranches.encode] at selected
    cases selected with
    | here => exact ⟨next, .here, rfl⟩
    | there tail =>
      obtain ⟨source, found, encoded⟩ := reflect_selection rest tail
      exact ⟨source, .there found, encoded⟩

end ScopedControlBranches

namespace ScopedControl

local notation "CoreBranches" => Scoped.Branches (Scoped.Channel String) String String

mutual
  /-- Synchronous reduction of the resolved source in its binder context. -/
  inductive Step (action : Action) : ScopedControl depth → ScopedControl depth → Prop where
    | transfer : Step action (.transfer action next) next
    | passTransfer {guard : Action} :
        action.Disjoint guard.sender guard.receiver → Step action before after →
        Step action (.transfer guard before) (.transfer guard after)
    | chooseHead :
        Step action (.choice (Scoped.Global.channel action) action.label action.payloads next rest) next
    | chooseTail :
        ScopedControlBranches.Selects action.label action.payloads next rest →
        Step action (.choice (Scoped.Global.channel action) label sorts first rest) next
    | passChoice {guard : Scoped.Channel String} :
        action.Disjoint guard.sender guard.receiver → Step action first nextFirst →
        BranchSteps action rest nextRest →
        Step action (.choice guard label sorts first rest) (.choice guard label sorts nextFirst nextRest)
    | unfold : Step action body.unfold after → Step action (.recursion body) after

  inductive BranchSteps (action : Action) :
      ScopedControlBranches depth → ScopedControlBranches depth → Prop where
    | nil : BranchSteps action .nil .nil
    | cons :
        Step action before after → BranchSteps action rest nextRest →
        BranchSteps action (.cons label sorts before rest) (.cons label sorts after nextRest)
end

theorem step_encode {action : Action} {before after : ScopedControl depth}
    (step : Step action before after) : Scoped.Global.Step action before.encode after.encode := by
  refine Step.rec
    (motive_1 := fun before after _ => Scoped.Global.Step action before.encode after.encode)
    (motive_2 := fun before after _ =>
      Scoped.Global.StepAlternatives action before.encode after.encode)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ step
  · intro _
    exact .selectHead
  · intro _ _ _ disjoint _ step
    exact .commute disjoint step .nil
  · intro _ _
    exact .selectHead
  · intro _ _ _ _ _ selected
    exact .selectTail selected.encode
  · intro _ _ _ _ _ _ _ disjoint _ _ head rest
    exact .commute disjoint head rest
  · intro _ _ _ step
    exact .unfold (by simpa only [encode_unfold] using step)
  · exact .nil
  · intro _ _ _ _ _ _ _ _ head rest
    exact .cons head rest

private theorem reflect_head {action : Action} {next : ScopedGlobalType depth}
    {rest : CoreBranches depth} (source : ScopedControl depth)
    (encoded : source.encode = .branch (Scoped.Global.channel action) action.label action.payloads next rest) :
    ∃ result, Step action source result ∧ result.encode = next := by
  cases source with
  | stop => cases encoded
  | recursion => cases encoded
  | jump => cases encoded
  | transfer original tail =>
    obtain ⟨p, q, distinct, label, payloads⟩ := original
    obtain ⟨sender, receiver, separate, name, sorts⟩ := action
    simp only [ScopedControl.encode, Scoped.Global.channel, Scoped.Term.branch.injEq,
      Scoped.Channel.mk.injEq] at encoded
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, tailShape, _⟩ := encoded
    exact ⟨tail, .transfer, tailShape⟩
  | choice channel label sorts first rest =>
    simp only [ScopedControl.encode, Scoped.Term.branch.injEq] at encoded
    obtain ⟨rfl, rfl, rfl, headShape, _⟩ := encoded
    exact ⟨first, .chooseHead, headShape⟩

private theorem reflect_tail {action : Action} {next first : ScopedGlobalType depth}
    {label : String} {sorts : List String} {rest : CoreBranches depth}
    (selected : Scoped.Branches.Selects action.label action.payloads next rest)
    (source : ScopedControl depth)
    (encoded : source.encode = .branch (Scoped.Global.channel action) label sorts first rest) :
    ∃ result, Step action source result ∧ result.encode = next := by
  cases source with
  | stop => cases encoded
  | recursion => cases encoded
  | jump => cases encoded
  | transfer =>
    simp only [ScopedControl.encode, Scoped.Term.branch.injEq] at encoded
    rw [← encoded.2.2.2.2] at selected
    cases selected
  | choice channel label sorts first arms =>
    simp only [ScopedControl.encode, Scoped.Term.branch.injEq] at encoded
    obtain ⟨rfl, _, _, _, tailShape⟩ := encoded
    rw [← tailShape] at selected
    obtain ⟨result, found, same⟩ := arms.reflect_selection selected
    exact ⟨result, .chooseTail found, same⟩

private theorem reflect_commute {action : Action} {guard : Scoped.Channel String}
    {first nextFirst : ScopedGlobalType depth} {rest nextRest : CoreBranches depth}
    {label : String} {sorts : List String}
    (disjoint : action.Disjoint guard.sender guard.receiver)
    (head : ∀ original : ScopedControl depth, original.encode = first →
      ∃ result, Step action original result ∧ result.encode = nextFirst)
    (tail : ∀ original : ScopedControlBranches depth, original.encode = rest →
      ∃ result, BranchSteps action original result ∧ result.encode = nextRest)
    (source : ScopedControl depth)
    (encoded : source.encode = .branch guard label sorts first rest) :
    ∃ result, Step action source result ∧ result.encode = .branch guard label sorts nextFirst nextRest := by
  cases source with
  | stop => cases encoded
  | recursion => cases encoded
  | jump => cases encoded
  | transfer original cont =>
    simp only [ScopedControl.encode, Scoped.Term.branch.injEq] at encoded
    obtain ⟨rfl, rfl, rfl, headShape, rfl⟩ := encoded
    obtain ⟨next, stepped, nextShape⟩ := head cont headShape
    obtain ⟨remaining, restStep, restShape⟩ := tail .nil rfl
    cases restStep
    subst nextRest
    exact ⟨.transfer original next, .passTransfer disjoint stepped,
      by simp only [ScopedControl.encode, ScopedControlBranches.encode, nextShape]⟩
  | choice original label sorts cont arms =>
    simp only [ScopedControl.encode, Scoped.Term.branch.injEq] at encoded
    obtain ⟨rfl, rfl, rfl, headShape, tailShape⟩ := encoded
    obtain ⟨next, stepped, nextShape⟩ := head cont headShape
    obtain ⟨rest', restStep, restShape⟩ := tail arms tailShape
    exact ⟨.choice original label sorts next rest', .passChoice disjoint stepped restStep,
      by simp only [ScopedControl.encode, nextShape, restShape]⟩

private theorem reflect_step {action : Action} {before after : ScopedGlobalType depth}
    (step : Scoped.Global.Step action before after)
    (source : ScopedControl depth) (encoded : source.encode = before) :
    ∃ result, Step action source result ∧ result.encode = after := by
  revert source
  refine Scoped.Global.Step.rec
    (motive_1 := fun before after _ => ∀ source : ScopedControl depth, source.encode = before →
      ∃ result, Step action source result ∧ result.encode = after)
    (motive_2 := fun before after _ => ∀ source : ScopedControlBranches depth, source.encode = before →
      ∃ result, BranchSteps action source result ∧ result.encode = after)
    ?_ ?_ ?_ ?_ ?_ ?_ step
  · intro _ _
    exact reflect_head
  · intro _ _ _ _ _ selected
    exact reflect_tail selected
  · intro body after _ ih source shape
    cases source with
    | stop => cases shape
    | transfer => cases shape
    | choice => cases shape
    | jump => cases shape
    | recursion original =>
      have same : original.encode = body := by
        simpa only [ScopedControl.encode, Scoped.Term.mu.injEq] using shape
      obtain ⟨result, stepped, resultShape⟩ := ih original.unfold (by rw [encode_unfold, same])
      exact ⟨result, .unfold stepped, resultShape⟩
  · intro _ _ _ _ _ _ _ disjoint _ _ head tail
    exact reflect_commute disjoint head tail
  · intro source shape
    cases source with
    | nil => exact ⟨.nil, .nil, rfl⟩
    | cons => cases shape
  · intro _ _ _ _ _ _ _ _ head tail source shape
    cases source with
    | nil => cases shape
    | cons label sorts cont arms =>
      simp only [ScopedControlBranches.encode, Scoped.Branches.cons.injEq] at shape
      obtain ⟨rfl, rfl, headShape, tailShape⟩ := shape
      obtain ⟨result, stepped, nextShape⟩ := head cont headShape
      obtain ⟨others, restStep, restShape⟩ := tail arms tailShape
      exact ⟨.cons label sorts result others, .cons stepped restStep,
        by simp only [ScopedControlBranches.encode, nextShape, restShape]⟩

/-- The scoped encoding preserves and reflects one synchronous step. -/
theorem step_encode_iff {action : Action} {before : ScopedControl depth} {after : ScopedGlobalType depth} :
    Scoped.Global.Step action before.encode after ↔
      ∃ result, Step action before result ∧ result.encode = after := by
  constructor
  · intro step
    exact reflect_step step before rfl
  · rintro ⟨result, step, rfl⟩
    exact step_encode step

private theorem trace_encode {actions : List Action} {before after : ScopedControl depth}
    (path : Run Step actions before after) : Run Scoped.Global.Step actions before.encode after.encode := by
  induction path with
  | empty => exact .empty
  | cons head _ ih => exact .cons (step_encode head) ih

private theorem reflect_trace {actions : List Action} {before after : ScopedGlobalType depth}
    (path : Run Scoped.Global.Step actions before after) (source : ScopedControl depth)
    (encoded : source.encode = before) :
    ∃ result, Run Step actions source result ∧ result.encode = after := by
  induction path generalizing source with
  | empty => exact ⟨source, .empty, encoded⟩
  | cons head _ ih =>
    obtain ⟨middle, first, middleShape⟩ := reflect_step head source encoded
    obtain ⟨result, rest, resultShape⟩ := ih middle middleShape
    exact ⟨result, .cons first rest, resultShape⟩

/-- Encoding preserves and reflects finite runs in the same scope. -/
theorem trace_encode_iff {actions : List Action} {before : ScopedControl depth}
    {after : ScopedGlobalType depth} :
    Run Scoped.Global.Step actions before.encode after ↔
      ∃ result, Run Step actions before result ∧ result.encode = after := by
  constructor
  · intro path
    exact reflect_trace path before rfl
  · rintro ⟨result, path, rfl⟩
    exact trace_encode path

end ScopedControl

/-- The executable lowerer preserves and reflects the finite synchronous traces
between resolved Scribble and the MPST core, with closed residuals. -/
theorem lowerProtocol_scoped_trace_iff {protocol : Protocol} {lowered : LoweredProtocol}
    (success : lowerProtocol protocol = .ok lowered) :
    ∃ source, normalizeProtocol protocol = .ok source ∧
      ∀ trace final, Run Scoped.Global.Step trace lowered.type final ↔
        ∃ result, Run ScopedControl.Step trace source result ∧ result.encode = final := by
  cases resolved : normalizeProtocol protocol with
  | error err =>
    change (normalizeProtocol protocol >>= _) = .ok lowered at success
    rw [resolved] at success
    cases success
  | ok source =>
    unfold lowerProtocol at success
    rw [resolved] at success
    have equality := Except.ok.inj (show Except.ok _ = Except.ok _ from success)
    subst lowered
    exact ⟨source, rfl, fun _ _ => ScopedControl.trace_encode_iff⟩

end Mpst.Scribble
