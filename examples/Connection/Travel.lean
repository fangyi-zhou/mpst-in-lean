/- (*# Connection #*) -/
import Mpst.Connection

namespace Example.Connection.Travel

open Mpst Mpst.Connection Mpst.Connection.Choreography

-- The optional supplier skips the recursive quote branch entirely.
def ca : Cfsm.Channel 3 := ⟨0, 1, by decide⟩
def cs : Cfsm.Channel 3 := ⟨0, 2, by decide⟩
def travel : Global 3 String 0 :=
  .branch () (.connect ca "open") []
    (.mu (.branch () (.message ca "quote") [] (.var 0)
      (.cons (.connect cs "pay") [] (.branch () (.message ca "book") [] .end .nil)
        (.cons (.message ca "cancel") [] .end .nil)))) .nil

def supplier : Local 3 String 0 := .mu (.branch () (.accept 0 "pay") [] .end .nil)

def locals (r : Fin 3) := (project travel r).getD .end

theorem projected (r : Fin 3) : project travel r = some (locals r) := by
  revert r; decide

theorem travel_correspondence (k : Capacity) :
    Forward travel locals k ∧ Backward travel locals k :=
  of_projection projected k

example : (verifiedCompile travel).isSome := by decide

-- Increasing the old search bound cannot add its missing three-way rule.
theorem outside_binary_checker (fuel : Nat) : certifies travel fuel = false := by
  cases fuel with
  | zero => rfl
  | succ f =>
    cases f with
    | zero => rfl
    | succ f =>
      cases f with
      | zero => rfl
      | succ => rfl
example : project travel 2 = some supplier := by decide

theorem optional {locals : Fin 3 → Local 3 String 0}
    (ok : compile travel = some (endpoints locals)) :
    Inactive (endpoints locals) (initial (endpoints locals)) 2 := by
  have eq : locals 2 = supplier :=
    Option.some.inj (((compile_iff.mp ok).2.2 2).symm.trans (by decide))
  right
  refine ⟨rfl, 0, ?_, ?_⟩
  · exact ⟨"pay", .end, show LocalStep _ (locals 2) _ from by rw [eq]; exact .unfold (.choose .here)⟩
  · rintro p ⟨u, act⟩
    change LocalStep p (locals 2) u at act
    rw [eq] at act
    cases act with | unfold opened =>
      change LocalStep p (.branch () (.accept 0 "pay") [] .end .nil) u at opened
      cases opened with
      | choose pos =>
        cases pos with
        | here => exact ⟨_, rfl⟩
        | there tail => cases tail

end Example.Connection.Travel
