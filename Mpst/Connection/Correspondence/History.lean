import Mpst.Connection.Correspondence.Demand

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} {k : Capacity}
  {ls : Fin n → Local n L 0} {tr : List (Event n L)}

open Cfsm (Channel)

/-- Tag handshakes with true and data with false. Equal payload labels
    alone cannot justify matching an accept with a buffered send. -/
def outputs (r : Fin n) : Port n L → Option (Bool × L)
  | .request peer l => if peer = r then some (true,l) else none
  | .send peer l => if peer = r then some (false,l) else none
  | _ => none

def inputs (s : Fin n) : Port n L → Option (Bool × L)
  | .accept peer l => if peer = s then some (true,l) else none
  | .recv peer l => if peer = s then some (false,l) else none
  | _ => none

def Consistent (d : Demand n L) :=
  ∀ c : Channel n, ((d c.receiver).filterMap (inputs c.sender)).IsPrefix
    ((d c.sender).filterMap (outputs c.receiver))

def sent (c : Channel n) (es : List (Event n L)) :=
  (observed c.sender es).filterMap (outputs c.receiver)
def received (c : Channel n) (es : List (Event n L)) :=
  (observed c.receiver es).filterMap (inputs c.sender)

theorem balance_step {a : Event n L} {q q' : Buffer L} {c : Channel n}
    (h : QueueRule k a c q q') :
    (q.getD []).map (Prod.mk false) ++ sent c [a] = received c [a] ++ (q'.getD []).map (Prod.mk false) := by
  have ne := c.distinct
  have send (e : Event n L) : sent c [e] = ((e.port c.sender).bind (outputs c.receiver)).toList := by
    simp only [sent, observed, List.filterMap_filterMap]; rw [List.filterMap_cons]; split <;> rename_i h <;> rw [h] <;> rfl
  have recv (e : Event n L) : received c [e] = ((e.port c.receiver).bind (inputs c.sender)).toList := by
    simp only [received, observed, List.filterMap_filterMap]; rw [List.filterMap_cons]; split <;> rename_i h <;> rw [h] <;> rfl
  rw [send, recv]
  match a with
  | .disconnect b =>
    have same : q.getD [] = q'.getD [] := by
      simp only [QueueRule] at h; split at h <;> simp_all
    rw [same]
    simp only [Event.port]; (repeat' split) <;> simp [inputs, outputs]
  | .connect b l =>
    by_cases eq : c = b
    · subst b
      simp [QueueRule] at h
      simp [Event.port, inputs, outputs, h, Ne.symm ne]
    · have same : q.getD [] = q'.getD [] := by
        simp only [QueueRule] at h; split at h <;> simp_all
      rw [same]
      simp only [Event.port]
      (repeat' split) <;> simp [inputs, outputs] <;> grind [Channel]
  | .data ⟨.send,b,l⟩ | .data ⟨.receive,b,l⟩ =>
    by_cases eq : c = b
    · subst b
      simp [QueueRule] at h
      obtain ⟨xs, rfl, h⟩ := h
      simp_all [Event.port, Cfsm.Event.subject, inputs, outputs, Ne.symm ne]
    · have same : q = q' := by simp only [QueueRule] at h; split at h <;> grind
      subst q'
      simp only [Event.port]
      (repeat' split) <;> simp [inputs, outputs] <;> grind [Channel, Cfsm.Event.subject]

theorem balance {q q' : Queues n L} (run : Run (Wire k) tr q q') (c : Channel n) :
    ((q c).getD []).map (Prod.mk false) ++ sent c tr = received c tr ++ ((q' c).getD []).map (Prod.mk false) := by
  induction run with
  | empty => simp [received, sent, observed]
  | @cons e s m es t step _ ih =>
    have a : sent c (e :: es) = sent c [e] ++ sent c es := by
      change sent c ([e] ++ es) = _; simp only [sent, observed, List.filterMap_append]
    have b : received c (e :: es) = received c [e] ++ received c es := by
      change received c ([e] ++ es) = _; simp only [received, observed, List.filterMap_append]
    rw [a, b, ← List.append_assoc, balance_step (step c), List.append_assoc, ih, List.append_assoc]

theorem consistent {q} (wire : Run (Wire k) tr (fun _ => none) q) :
    Consistent (fun r => observed r tr) :=
  fun c => ⟨_, (balance wire c).symm⟩

theorem paired (a : Interaction n L) (c : Channel n) :
    (a.port c.sender).bind (outputs c.receiver) =
    (a.port c.receiver).bind (inputs c.sender) := by
  have ne := c.distinct
  cases a <;> simp only [Interaction.port, Event.port] <;>
    (repeat' split) <;> simp [inputs, outputs] <;> grind [Channel]

variable [DecidableEq L]

theorem filter_rest {a : Interaction n L} {d} (ok : agrees a d) (r : Fin n)
    (f : Port n L → Option (Bool × L)) :
    (rest a d r).filterMap f = if ((a.port r).bind f).isSome then
      ((d r).filterMap f).tail else (d r).filterMap f := by
  have h := List.all_eq_true.mp ok r (List.mem_finRange r)
  cases p : a.port r with
  | none => simp [rest, p]
  | some x =>
    cases q : d r with
    | nil => simp [rest, p, q]
    | cons y ys =>
      simp [p, q] at h
      subst y
      cases z : f x <;> simp [rest, p, q, z]

theorem Consistent.rest {a : Interaction n L} {d} (co : Consistent d) (ok : agrees a d) :
    Consistent (Choreography.rest a d) := by
  intro c
  rw [filter_rest ok, filter_rest ok, paired]
  split
  · have h := co c
    obtain ⟨t, eq⟩ := h
    rw [← eq]
    cases (d c.receiver).filterMap (inputs c.sender) <;> simp
  · exact co c

end Mpst.Connection.Choreography
