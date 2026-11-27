import Mpst.Scribble.Lower
import Mpst.Scribble.Reduction
import Mpst.Trace

namespace Mpst.Scribble.Control

local notation "GlobalAlts" => List (Global.Alternative String String String)

theorem step_encode {action : Action} {before after : Control}
    (step : Step action before after) : Global.Step action before.encode after.encode := by
  refine Step.rec
    (motive_1 := fun before after _ => Global.Step action before.encode after.encode)
    (motive_2 := fun before after _ =>
      Global.StepAlternatives action (encodeAlternatives before) (encodeAlternatives after))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ step
  · intro next
    exact Global.Step.prefix_step action next.encode
  · intro before after guard disjoint _ ih
    exact Global.Step.commute_prefix (guard := guard) disjoint ih
  · intro first rest next member
    apply Global.Step.select
    change encodeAlternative (action.label, action.payloads, next) ∈
      encodeAlternatives (first :: rest)
    rw [encodeAlternatives_eq_map]
    exact List.mem_map_of_mem member
  · intro _ _ _ _ _ _ _ _ _ disjoint _ _ head tail
    exact Global.Step.commute disjoint head tail
  · intro body after _ ih
    apply Global.Step.unfold
    simpa only [encode_unfold] using ih
  · exact .nil
  · intro _ _ _ _ _ _ _ _ head tail
    exact .cons head tail

private theorem reflection_select {action : Action} {first : Global.Alternative String String String}
    {rest : GlobalAlts} {next : GlobalType}
    (member : (action.label, action.payloads, next) ∈ first :: rest)
    (source : Control)
    (encoded : source.encode = .comm action.sender action.receiver action.distinct first rest) :
    ∃ result, Step action source result ∧ result.encode = next := by
  cases source with
  | stop => cases encoded
  | recursion => cases encoded
  | jump => cases encoded
  | transfer guard tail =>
    obtain ⟨sender, receiver, distinct, label, sorts⟩ := guard
    obtain ⟨p, q, separate, name, payloads⟩ := action
    simp only [encode, Global.message, Global.comm.injEq] at encoded
    obtain ⟨rfl, rfl, rfl, rfl⟩ := encoded
    simp only [List.mem_singleton, Prod.mk.injEq] at member
    obtain ⟨rfl, rfl, rfl⟩ := member
    exact ⟨tail, .transfer, rfl⟩
  | choice sender receiver distinct head arms =>
    simp only [encode, Global.comm.injEq] at encoded
    obtain ⟨rfl, rfl, rfl, rfl⟩ := encoded
    change (action.label, action.payloads, next) ∈ encodeAlternatives (head :: arms) at member
    rw [encodeAlternatives_eq_map, List.mem_map] at member
    obtain ⟨⟨label, payloads, result⟩, found, same⟩ := member
    simp only [encodeAlternative, Prod.mk.injEq] at same
    obtain ⟨rfl, rfl, same⟩ := same
    exact ⟨result, .choose found, same⟩

private theorem reflection_commute {action : Action} {sender receiver : String}
    {first nextFirst : GlobalType} {rest nextRest : GlobalAlts}
    {distinct : sender ≠ receiver} {label : String} {sorts : List String}
    (disjoint : action.Disjoint sender receiver)
    (head : ∀ source : Control, source.encode = first →
      ∃ result, Step action source result ∧ result.encode = nextFirst)
    (tail : ∀ source : List Alternative, encodeAlternatives source = rest →
      ∃ result, BranchSteps action source result ∧ encodeAlternatives result = nextRest)
    (source : Control)
    (encoded : source.encode = .comm sender receiver distinct (label, sorts, first) rest) :
    ∃ result, Step action source result ∧
      result.encode = .comm sender receiver distinct (label, sorts, nextFirst) nextRest := by
  cases source with
  | stop => cases encoded
  | recursion => cases encoded
  | jump => cases encoded
  | transfer guard cont =>
    obtain ⟨p, q, guardDistinct, name, payloads⟩ := guard
    simp only [encode, Global.message, Global.comm.injEq, Prod.mk.injEq] at encoded
    obtain ⟨rfl, rfl, ⟨rfl, rfl, same⟩, rfl⟩ := encoded
    obtain ⟨next, stepped, nextShape⟩ := head cont same
    obtain ⟨rest', restStep, restShape⟩ := tail [] rfl
    cases restStep
    subst nextRest
    exact ⟨.transfer _ next, .passTransfer disjoint stepped, by simp [encode, Global.message, encodeAlternatives, nextShape]⟩
  | choice p q guardDistinct alt arms =>
    obtain ⟨name, payloads, cont⟩ := alt
    simp only [encode, encodeAlternative, Global.comm.injEq, Prod.mk.injEq] at encoded
    obtain ⟨rfl, rfl, ⟨rfl, rfl, same⟩, sameTail⟩ := encoded
    obtain ⟨next, stepped, nextShape⟩ := head cont same
    obtain ⟨rest', restStep, restShape⟩ := tail arms sameTail
    exact ⟨.choice _ _ guardDistinct (_, _, next) rest', .passChoice disjoint stepped restStep,
      by simp [encode, encodeAlternative, nextShape, restShape]⟩

private theorem reflect_step {action : Action} {before after : GlobalType}
    (step : Global.Step action before after) (source : Control) (encoded : source.encode = before) :
    ∃ result, Step action source result ∧ result.encode = after := by
  revert source
  refine Global.Step.rec
    (motive_1 := fun before after _ => ∀ source : Control, source.encode = before →
      ∃ result, Step action source result ∧ result.encode = after)
    (motive_2 := fun before after _ => ∀ source : List Alternative,
      encodeAlternatives source = before →
      ∃ result, BranchSteps action source result ∧ encodeAlternatives result = after)
    ?_ ?_ ?_ ?_ ?_ step
  · intro _ _ _ member
    exact reflection_select member
  · intro body after _ ih source same
    cases source with
    | stop => cases same
    | transfer => cases same
    | choice => cases same
    | jump => cases same
    | recursion original =>
      have bodyShape : original.encode = body := by simpa only [encode, Global.mu.injEq] using same
      obtain ⟨result, stepped, shape⟩ := ih original.unfold (by rw [encode_unfold, bodyShape])
      exact ⟨result, .unfold stepped, shape⟩
  · intro _ _ _ _ _ _ _ _ _ disjoint _ _ first others
    exact reflection_commute disjoint first others
  · intro source same
    cases source with
    | nil => exact ⟨[], .nil, rfl⟩
    | cons first rest => cases same
  · intro _ _ _ _ _ _ _ _ head tail source same
    cases source with
    | nil => cases same
    | cons first rest =>
      obtain ⟨label, payloads, cont⟩ := first
      simp only [encodeAlternatives, encodeAlternative, List.cons.injEq, Prod.mk.injEq] at same
      obtain ⟨⟨rfl, rfl, shape⟩, tailShape⟩ := same
      obtain ⟨result, stepped, nextShape⟩ := head cont shape
      obtain ⟨others, restStep, restShape⟩ := tail rest tailShape
      exact ⟨(label, payloads, result) :: others, .cons stepped restStep,
        by simp [encodeAlternatives, encodeAlternative, nextShape, restShape]⟩

/-- Synchronous source steps correspond to the core step under encoding,
including choices, independent actions, and recursion. -/
theorem step_encode_iff {action : Action} {before : Control} {after : GlobalType} :
    Global.Step action before.encode after ↔
      ∃ result, Step action before result ∧ result.encode = after := by
  constructor
  · intro step
    exact reflect_step step before rfl
  · rintro ⟨result, step, rfl⟩
    exact step_encode step

private theorem trace_encode {trace : List Action} {before after : Control}
    (path : Run Step trace before after) : Run Global.Step trace before.encode after.encode := by
  induction path with
  | empty => exact .empty
  | cons head _ ih => exact .cons (step_encode head) ih

private theorem reflect_trace {trace : List Action} {before after : GlobalType}
    (path : Run Global.Step trace before after) (source : Control) (encoded : source.encode = before) :
    ∃ result, Run Step trace source result ∧ result.encode = after := by
  induction path generalizing source with
  | empty => exact ⟨source, .empty, encoded⟩
  | cons head _ ih =>
    obtain ⟨middle, step, shape⟩ := reflect_step head source encoded
    obtain ⟨result, steps, finalShape⟩ := ih middle shape
    exact ⟨result, .cons step steps, finalShape⟩

/-- Encoding preserves and reflects finite synchronous traces and their residuals. -/
theorem trace_encode_iff {trace : List Action} {before : Control} {after : GlobalType} :
    Run Global.Step trace before.encode after ↔
      ∃ result, Run Step trace before result ∧ result.encode = after := by
  constructor
  · intro path
    exact reflect_trace path before rfl
  · rintro ⟨result, path, rfl⟩
    exact trace_encode path

end Mpst.Scribble.Control

namespace Mpst.Scribble

/-- Successful desugaring agrees with resolved Scribble on all finite
synchronous traces in the reduction model. Both executable inputs are closed
by construction. -/
theorem lowerProtocol_trace_iff {protocol : Protocol} {lowered : LoweredProtocol}
    (loweredOk : lowerProtocol protocol = .ok lowered) :
    ∃ source, normalizeProtocol protocol = .ok source ∧
      ∀ trace final, Run Global.Step trace (Mpst.Scoped.Global.erase lowered.type) final ↔
        ∃ result, Run Control.Step trace source.erase result ∧ result.encode = final := by
  cases resolved : normalizeProtocol protocol with
  | error err =>
    change (normalizeProtocol protocol >>= _) = .ok lowered at loweredOk
    rw [resolved] at loweredOk
    cases loweredOk
  | ok source =>
    have equality : LoweredProtocol.mk protocol.name.text (protocol.roles.map Identifier.text)
        source.encode = lowered := by
      unfold lowerProtocol at loweredOk
      rw [resolved] at loweredOk
      exact Except.ok.inj (show Except.ok _ = Except.ok _ from loweredOk)
    have shape : Mpst.Scoped.Global.erase lowered.type = source.erase.encode := by
      rw [← congrArg LoweredProtocol.type equality]
      exact source.erase_encode
    exact ⟨source, rfl, fun trace final => by rw [shape]; exact Control.trace_encode_iff⟩

end Mpst.Scribble
