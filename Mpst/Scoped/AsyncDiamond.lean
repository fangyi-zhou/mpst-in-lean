import Mpst.Scoped.SyncSubtyping
import Mpst.Theory.FifoDiamond

namespace Mpst.Scoped.Async

variable {n : Nat} {Label SortName : Type}

local notation "Types" => Configuration n Label SortName
local notation "Fifo" => FifoEvent n Label SortName

/-- Two enabled events by different roles can run in either order and
reach the same endpoint states and FIFO buffers. -/
theorem Configuration.diamond {source left right : Types} {first second : Fifo}
    (firstMove : Configuration.step first source left) (secondMove : Configuration.step second source right)
    (independent : first.subject ≠ second.subject) :
    ∃ final, Configuration.step second left final ∧ Configuration.step first right final := by
  obtain ⟨buffers, afterFirst, afterSecond⟩ := firstMove.2.2.diamond secondMove.2.2 independent
  let endpoints role := if role = first.subject then left.endpoints role else right.endpoints role
  let final : Types := ⟨endpoints, buffers⟩
  refine ⟨final, ⟨?_, ?_, afterFirst⟩, ⟨?_, ?_, afterSecond⟩⟩
  · have unchanged := firstMove.2.1 second.subject (Ne.symm independent)
    simpa [final, endpoints, Ne.symm independent, unchanged] using secondMove.1
  · intro role other
    by_cases atFirst : role = first.subject
    · simp [final, endpoints, atFirst]
    · rw [show final.endpoints role = right.endpoints role by simp [final, endpoints, atFirst],
        secondMove.2.1 role other, firstMove.2.1 role atFirst]
  · have unchanged := secondMove.2.1 first.subject independent
    simpa [final, endpoints, unchanged] using firstMove.1
  · intro role other
    simp [final, endpoints, other]

/-- An already enabled action can move ahead of a block of actions by
other participants, with both runs reaching the same configuration. -/
theorem Configuration.run_diamond {source left right : Types} {event : Fifo} {trace : List Fifo}
    (initial : Configuration.step event source left) (run : Run Configuration.step trace source right)
    (otherRoles : ∀ action ∈ trace, event.subject ≠ action.subject) :
    ∃ final, Run Configuration.step trace left final ∧ Configuration.step event right final := by
  induction run generalizing left with
  | empty => exact ⟨left, .empty, initial⟩
  | cons moved _ ih =>
    obtain ⟨_, initialAfter, movedAfter⟩ := Configuration.diamond initial moved (otherRoles _ List.mem_cons_self)
    obtain ⟨final, rest, atRight⟩ := ih movedAfter
      (fun action member => otherRoles action (List.mem_cons_of_mem _ member))
    exact ⟨final, .cons initialAfter rest, atRight⟩

private theorem Configuration.idle_after_run {source after : Types} {trace : List Fifo} {role : Fin n}
    (run : Run Configuration.step trace source after) (idle : ∀ event ∈ trace, role ≠ event.subject) :
    after.endpoints role = source.endpoints role := by
  induction run with
  | empty => rfl
  | cons moved _ ih =>
    exact (ih (fun later member => idle later (List.mem_cons_of_mem _ member))).trans
      (moved.2.1 role (idle _ List.mem_cons_self))

/-- Move the first action of a role ahead of a finite prefix if it was
already enabled. The role's continuation and all queues are preserved. -/
theorem Configuration.move_first_earlier_of_unique {source other final : Types} {event : Fifo} {trace : List Fifo}
    (run : Run Configuration.step trace source other) (observed : Configuration.step event other final)
    (enabled : ∃ after, Configuration.step event source after)
    (otherRoles : ∀ action ∈ trace, event.subject ≠ action.subject)
    (unique : ∀ {left right}, EndpointStep event (source.endpoints event.subject) left →
      EndpointStep event (source.endpoints event.subject) right → left = right) :
    Run Configuration.step (event :: trace) source final := by
  obtain ⟨left, starts⟩ := enabled
  obtain ⟨after, reordered, last⟩ := Configuration.run_diamond starts run otherRoles
  have idle := Configuration.idle_after_run run otherRoles
  have same := Configuration.step_unique_of
    (fun left right => unique (idle ▸ left) (idle ▸ right)) last observed
  exact .cons starts (same ▸ reordered)

/-- Move the first action of a role ahead of a finite prefix if it was
already enabled. The role's continuation and all queues are preserved. -/
theorem Configuration.move_first_earlier {source other final : Types} {event : Fifo} {trace : List Fifo}
    (run : Run Configuration.step trace source other) (observed : Configuration.step event other final)
    (enabled : ∃ after, Configuration.step event source after)
    (otherRoles : ∀ action ∈ trace, event.subject ≠ action.subject)
    (unique : Local.Unambiguous (source.endpoints event.subject)) :
    Run Configuration.step (event :: trace) source final :=
  Configuration.move_first_earlier_of_unique run observed enabled otherRoles (fun first second => unique.step_unique first second)

end Mpst.Scoped.Async
