import Mpst.Refinement

namespace Mpst.Refinement.Hidden

abbrev X := Fin 2
def same (x : X) : Expr (Option X) .bool := .eq (.var none .int) (.var (some x) .int)

/-- C knows y, with the assumption y = x, but cannot read x. -/
def ctx (m : Mode) : Ctx X :=
  [⟨0, ⟨.int, .bool true⟩, m⟩, ⟨1, ⟨.int, same 0⟩, .omega⟩]

theorem send_y (m : Mode) : Typed (ctx m) (.var 1 .int) (same 0) := by
  constructor
  · exact ⟨_, rfl, List.mem_cons_of_mem _ List.mem_cons_self⟩
  · exact ⟨rfl, _, rfl, List.mem_cons_self⟩
  · intro ρ models
    exact models ⟨1, ⟨.int, same 0⟩, .omega⟩ (by simp [ctx])

theorem cannot_send_x {m : Mode} (hidden : m ≠ .omega) (p : Expr (Option X) .bool) :
    ¬ Typed (ctx m) (.var 0 .int) p := by
  intro h
  obtain ⟨_, _, mem⟩ := h.reads
  simp [ctx, Ne.symm hidden] at mem

example : Typed (unrestricted (ctx .zero)) (.var 0 .int) (same 0) :=
  by simpa [ctx, unrestricted, Entry.map, exactType, Expr.rename, same] using
    (selfify (Γ := ctx .omega) (e := Expr.var 0 .int)
      (by exact ⟨⟨.int, .bool true⟩, rfl, List.mem_cons_self⟩))

example : ScopedPred (X := X) [] .int (.bool false) := trivial
example : ¬ Typed (X := X) [] (.int 1) (.bool false) := by
  intro h
  have bad := h.valid (fun _ b => match b with | .int => 0 | .bool => false)
    (by simp [Models])
  cases bad

end Mpst.Refinement.Hidden
