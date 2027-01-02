import Mpst.Connection.Correspondence.History

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {d e : Demand n L} {k : Capacity} {tr : List (Event n L)}

/-- The residual of a history has a chain of FIFO-consistent prefixes.
    In one increment each role observes at most its port of a single event. -/
inductive Causal : Demand n L → Prop where
  | start : Causal (fun _ => [])
  | grow (a : Event n L) {e d} : Causal e → Consistent d →
      (∀ r, d r = e r ∨ d r = e r ++ (a.port r).toList) → Causal d

theorem causal {q} (wire : Run (Wire k) tr (fun _ => none) q) :
    Causal (fun r => observed r tr) := by
  rw [← List.reverse_reverse tr] at wire ⊢
  generalize tr.reverse = rev at wire ⊢
  induction rev generalizing q with
  | nil => exact .start
  | cons a es ih =>
    rw [List.reverse_cons] at wire ⊢
    obtain ⟨u,pre,_⟩ := Run.split_append es.reverse wire
    exact .grow a (ih pre) (consistent wire) fun r => .inr (by
      simp only [observed,List.filterMap_append,List.filterMap_cons,List.filterMap_nil]
      cases a.port r <;> rfl)

theorem Causal.consistent (h : Causal d) : Consistent d := by
  cases h with
  | start => intro c; simp
  | grow _ _ co _ => exact co

theorem Causal.rest [DecidableEq L] (h : Causal d) {a : Interaction n L} (ok : agrees a d) :
    Causal (Choreography.rest a d) := by
  induction h with
  | start =>
    have eq : Choreography.rest a (fun _ => []) = fun _ => [] := by funext r; simp [Choreography.rest]
    rw [eq]; exact .start
  | @grow b e d _ co inc ih =>
    have early : agrees a e := by
      apply List.all_eq_true.mpr
      intro r mem
      have yes := List.all_eq_true.mp ok r mem
      rcases inc r with h | h <;> rw [h] at yes <;> cases he : e r <;> cases ha : a.port r <;> simp [ha,he] at yes ⊢ <;> assumption
    refine .grow b (ih early) (co.rest ok) ?_
    intro r
    rcases inc r with h | h
    · left; simp [Choreography.rest,h]
    simp only [Choreography.rest,h]
    cases a.port r <;> cases e r <;> cases b.port r <;> simp

theorem distinct_input {r : Fin n} {a : Event n L} {p : Port n L}
    (ok : a.port r = some p) : p.inputPeer ≠ some r := by
  cases a with
  | data e =>
    rcases e with ⟨dir,c,l⟩
    have ne := c.distinct
    cases dir <;> simp only [Event.port,Cfsm.Event.subject] at ok
    · by_cases h : r = c.sender <;> simp [h] at ok
      subst p; simp [Port.inputPeer]
    · by_cases h : r = c.receiver <;> simp [h] at ok
      subst p; simp [Port.inputPeer,h,ne]
  | connect c l =>
    have ne := c.distinct
    simp only [Event.port] at ok
    (repeat' split at ok) <;> simp_all <;> subst p <;> simp_all [Port.inputPeer]
  | disconnect c =>
    simp only [Event.port] at ok
    split at ok <;> simp_all <;> subst p <;> simp_all [Port.inputPeer]

theorem Causal.first (h : Causal d) :
    (∀ r, d r = []) ∨ ∃ r p ps, d r = p :: ps ∧ p.inputPeer = none := by
  induction h with
  | start => exact .inl fun _ => rfl
  | @grow a e d _ co inc ih =>
    rcases ih with blank | ⟨r,p,ps,eq,out⟩
    · have small (r) : d r = [] ∨ ∃ p, d r = [p] ∧ a.port r = some p := by
        rcases inc r with h | h <;> rw [h,blank] <;> cases a.port r <;> simp
      by_cases all : ∀ r, d r = []
      · exact .inl all
      obtain ⟨r,ne⟩ := Classical.not_forall.mp all
      obtain ⟨p,eq,port⟩ := (small r).resolve_left ne
      right
      cases h : p.inputPeer with
      | none => exact ⟨_,_,_,eq,h⟩
      | some s =>
        have ns : s ≠ r := by rintro rfl; exact distinct_input port h
        have fifo := co ⟨s,r,ns⟩
        have got : (d r).filterMap (inputs s) ≠ [] := by
          cases p <;> simp_all [Port.inputPeer,inputs]
        have sent : (d s).filterMap (outputs r) ≠ [] := by
          intro nil
          apply got
          simpa [nil] using fifo
        rcases small s with nil | ⟨q,hq,_⟩
        · simp [nil] at sent
        exact ⟨_,_,_,hq,by cases q <;> simp_all [outputs,Port.inputPeer]⟩
    · right
      rcases inc r with h | h <;> rw [eq] at h <;> exact ⟨_,_,_,h,out⟩

end Mpst.Connection.Choreography
