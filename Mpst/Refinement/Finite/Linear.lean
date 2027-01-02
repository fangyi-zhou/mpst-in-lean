import Mpst.Refinement.Finite.Correspondence

namespace Mpst.Refinement.Linear
open Scoped Silent

structure Message (n : Nat) (L X : Type) where
  channel : Channel (Fin n)
  label : L
  data : Payload X

variable {n : Nat} {L X : Type}
abbrev Script (n : Nat) (L X : Type) := List (Message n L X)

def Message.action (m : Message n L X) : Action n L X :=
  ⟨m.channel.sender, m.channel.receiver, m.channel.distinct, m.label, [m.data]⟩

def protocol : Script n L X → GType n L X
  | [] => .end
  | m :: rest => wrap m.channel m.label [m.data] (protocol rest)

def endpoint (r : Fin n) : Script n L X → LType n L X
  | [] => .end
  | m :: rest =>
    let y := endpoint r rest
    if r = m.channel.sender then .branch (.act .send m.channel.receiver) m.label [m.data] y .nil
    else if r = m.channel.receiver then .branch (.act .receive m.channel.sender) m.label [m.data] y .nil
    else match y with
      | .end => .end
      | _ => .branch .sum m.label [m.data] y .nil

theorem used {b c} {ms : Script n L X} (u : Uses b c (protocol ms)) :
    b.name ∈ ms.map (fun m => m.data.name) := by
  induction ms with
  | nil => cases u with
    | here hd _ | later hd _ _ => cases hd with | branch e => cases e
  | cons m ms ih =>
    have hd : Head (protocol (m :: ms)) m.channel (.cons m.label [m.data] (protocol ms) .nil) :=
      .branch .branch
    cases u with
    | here e sel =>
      obtain ⟨_, rfl⟩ := e.unique hd
      obtain ⟨_, eq, _⟩ := singleton sel
      simp only [List.cons.injEq] at eq
      exact List.mem_cons.mpr (.inl (congrArg Payload.name eq.1))
    | later e sel more =>
      obtain ⟨_, rfl⟩ := e.unique hd
      obtain ⟨_, _, rfl⟩ := singleton sel
      exact List.mem_cons_of_mem _ (ih more)

theorem form {ms : Script n L X} (fresh : (ms.map (fun m => m.data.name)).Nodup) :
    Form (protocol ms) := by
  induction ms with
  | nil => exact .stop .end
  | cons m ms ih =>
    obtain ⟨no, next⟩ := List.nodup_cons.mp fresh
    refine .branch (.branch .branch) (by simp [Branches.labels]) ?_ ?_
    · intro _ _ _ sel
      obtain ⟨_, rfl, rfl⟩ := singleton sel
      exact ⟨_, rfl, fun u eq => no (by simpa only [eq] using used u)⟩
    · intro _ _ _ sel
      obtain ⟨_, _, rfl⟩ := singleton sel
      exact ih next

def Graph (r : Fin n) : Rel (Fin n) L (Payload X) :=
  fun g x => ∃ ms, g = protocol ms ∧ x = endpoint r ms

theorem front (r : Fin n) (ms : Script n L X) :
    ProjectFront r (Graph r) (protocol ms) (endpoint r ms) ∧
      ((endpoint r ms = .end ∧ ¬ Occurs r (protocol ms)) ∨ Productive (endpoint r ms)) := by
  induction ms with
  | nil =>
    have no : ¬ Occurs r (protocol ([] : Script n L X)) := by
      intro u
      cases u with
      | here hd _ | later hd _ _ => cases hd with | branch e => cases e
    exact ⟨.absent no .end, .inl ⟨rfl, no⟩⟩
  | cons m ms ih =>
    have hd : Head (protocol (m :: ms)) m.channel (.cons m.label [m.data] (protocol ms) .nil) :=
      .branch .branch
    have next : Graph r (protocol ms) (endpoint r ms) := ⟨ms, rfl, rfl⟩
    rw [endpoint]
    split
    · exact ⟨.send hd ‹_› (.head .branch) (.one next), .inr ⟨_, _, _, _, _, .act .branch .here⟩⟩
    split
    · exact ⟨.recv hd ‹_› (.head .branch) (.one next), .inr ⟨_, _, _, _, _, .act .branch .here⟩⟩
    have away : Outside r m.channel := ⟨by assumption, by assumption⟩
    rcases ih with ⟨prev, ⟨stop, no⟩ | live⟩
    · have absent : ¬ Occurs r (protocol (m :: ms)) := by
        intro u
        cases u with
        | here e active =>
          obtain ⟨rfl, _⟩ := e.unique hd
          exact active away
        | later e sel more =>
          obtain ⟨_, rfl⟩ := e.unique hd
          obtain ⟨_, _, rfl⟩ := singleton sel
          exact no more
      rw [stop]
      exact ⟨.absent absent .end, .inl ⟨rfl, absent⟩⟩
    · split
      · obtain ⟨_, _, _, _, _, v⟩ := live
        exact (v.at_end (by rw [‹endpoint r ms = .end›]; exact .end)).elim
      · refine ⟨.silent hd away .branch live prev, .inr ?_⟩
        obtain ⟨_, _, _, _, _, v⟩ := live
        exact ⟨_, _, _, _, _, .pre (.skip .branch .here) v⟩

theorem projects (r : Fin n) (ms : Script n L X) :
    Projects r (protocol ms) (endpoint r ms) := by
  refine ⟨Graph r, ⟨ms, rfl, rfl⟩, ?_⟩
  rintro _ _ ⟨xs, rfl, rfl⟩
  exact (front r xs).1

end Mpst.Refinement.Linear
