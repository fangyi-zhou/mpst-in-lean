import Mpst.CrashStop.Async.Core.Global

namespace Mpst.CrashStop.Async.Stream

variable {n : Nat} {Label SortName : Type} {c d : Cfsm.Channel n}
  {g h : Global Label SortName} {s t : Config n Label SortName}
  {e : Action n Label SortName} {q xs : Data Label SortName} {m k : Message Label SortName}

private theorem same (a b : Config n Label SortName)
    (ends : ∀ i, a.endpoint i = b.endpoint i) (queues : ∀ i, a.queue i = b.queue i) : a = b := by
  cases a; cases b
  have := funext ends
  have := funext queues
  simp_all

private theorem sent :
    ((project c (.running q (m :: xs))).advance c.sender (outputs c xs)).write c
      (((project c (.running q (m :: xs))).queue c).map (· ++ [m])) =
    project c (.running (q ++ [m]) xs) := by
  apply same <;> intro i <;>
    simp [Config.write, Config.advance, replaceAt, project, expected, source, pending] <;> grind

private theorem received (before after : Global Label SortName)
    (sameSource : source c before = source c after) (tail : pending after = q) :
    ((project c before).advance c.receiver (inputs c (expected after))).write c (some q) =
      project c after := by
  have := c.distinct
  apply same <;> intro i <;>
    simp only [Config.write, Config.advance, replaceAt, project, sameSource, tail] <;> grind

private theorem crashed :
    (project c (.running q (m :: xs))).fail c.sender = project c (.failed q m xs) := by
  have := c.distinct
  apply same <;> intro i <;>
    simp [Config.fail, replaceAt, project, expected, source, pending] <;> grind

private theorem detected :
    (project c (.failed [] k xs)).advance c.receiver .end = project c .recovered := by
  have := c.distinct
  apply same <;> intro i <;>
    simp [Config.advance, replaceAt, project, expected, source, pending, inputs] <;> grind

theorem sound (move : Move c e g h) :
    Step (reliable c) e (project c g) (project c h) := by
  cases move with
  | send =>
    rw [← sent]
    exact .send (sender _ _) .selectHead
  | @recv m q xs =>
    rw [← received (c := c) (.running (m :: q) xs) (.running q xs) rfl rfl]
    exact .recv (receiver _ _) (fifo _ _) .selectHead
  | @drain m q k xs =>
    rw [← received (c := c) (.failed (m :: q) k xs) (.failed q k xs) rfl rfl]
    exact .recv (receiver _ _) (fifo _ _) .selectHead
  | crash =>
    rw [← crashed]
    exact .crash (fun ne => ne rfl) (sender _ _) (by intro x; cases x)
  | detect =>
    rw [← detected]
    exact .detect (sender _ _) (receiver _ _) (fifo _ _) (.selectTail .here)

private theorem sameChannel (a : d.sender = c.sender) (b : d.receiver = c.receiver) :
    d = c := by cases d; cases c; simp_all

theorem input_shape {a l sorts b} (live : (project c g).endpoint d.receiver = some a)
    (move : Scoped.Local.Step .receive d.sender l sorts a b) :
    d = c ∧ a = inputs c (expected g) ∧ expected g ≠ [] := by
  simp only [project] at live
  split at live
  · cases g with
    | running q xs =>
      cases xs <;> simp [source, outputs] at live <;> subst a <;> cases move
    | _ => cases live
  split at live
  · rename_i eq
    obtain rfl := Option.some.inj live
    cases h : expected g with
    | nil => rw [h] at move; cases move
    | cons m ms =>
      rw [h] at move
      generalize hp : d.sender = p at move
      cases move <;> exact ⟨sameChannel hp eq, rfl, by simp⟩
  · cases live; cases move

private theorem output_shape {a b} (live : (project c g).endpoint d.sender = some a)
    (move : Scoped.Local.Step .send d.receiver (some m.1) m.2 a b) :
    d = c ∧ ∃ q xs, g = .running q (m :: xs) ∧ b = outputs c xs := by
  simp only [project] at live
  split at live
  · rename_i eq
    cases g with
    | running q xs =>
      simp only [source, Option.some.injEq] at live
      subst a
      cases xs with
      | nil => cases move
      | cons k xs =>
        cases m; cases k
        generalize hp : d.receiver = p at move
        cases move with
        | selectHead => exact ⟨sameChannel eq hp, _, _, rfl, rfl⟩
        | selectTail sel => cases sel
    | _ => cases live
  split at live
  · obtain rfl := Option.some.inj live
    cases h : expected g <;> rw [h] at move <;> cases move
  · cases live; cases move

private theorem data_next {b} (h : Scoped.Local.Step .receive c.sender (some m.1) m.2
    (inputs c (m :: xs)) b) : b = inputs c xs := by
  cases h with
  | selectHead => rfl
  | selectTail sel => cases sel with | there tail => cases tail

private theorem recovery_next {b} (h : Scoped.Local.Step .receive c.sender none []
    (inputs c (m :: xs)) b) : b = .end := by
  cases h with
  | selectTail sel =>
    cases sel with
    | here => rfl
    | there tail => cases tail

theorem detection_shape (ne : expected g ≠ []) (dead : (project c g).endpoint c.sender = none)
    (empty : (project c g).queue c = some []) : ∃ k xs, g = .failed [] k xs := by
  cases g <;> simp_all [source, pending, expected]

theorem complete (move : Step (reliable c) e (project c g) t) :
    ∃ h, Move c e g h ∧ Associated c h t := by
  cases move with
  | @send _ d a b m live out =>
    obtain ⟨rfl, q, xs, rfl, rfl⟩ := output_shape (m := m) live out
    exact ⟨_, .send, sent⟩
  | @recv _ d a b rest m live head inp =>
    obtain ⟨eq, rfl, _⟩ := input_shape live inp
    subst d
    rw [fifo, Option.some.injEq] at head
    cases g with
    | running q xs =>
      simp only [pending] at head
      subst q
      rw [data_next (m := m) (xs := rest ++ xs) inp]
      exact ⟨_, .recv, received (c := c) (.running (m :: rest) xs) (.running rest xs) rfl rfl⟩
    | failed q k xs =>
      simp only [pending] at head
      subst q
      rw [data_next (m := m) (xs := rest ++ k :: xs) inp]
      exact ⟨_, .drain, received (c := c) (.failed (m :: rest) k xs) (.failed rest k xs) rfl rfl⟩
    | recovered => cases head
  | @crash _ r a unreliable live active =>
    have eq : r = c.sender := by simpa [reliable] using unreliable
    subst r
    rw [sender] at live
    cases g with
    | running q xs =>
      cases xs with
      | nil =>
        cases live
        exact (active .end).elim
      | cons => exact ⟨_, .crash, crashed⟩
    | _ => cases live
  | @detect _ d a b dead live empty inp =>
    obtain ⟨eq, rfl, ne⟩ := input_shape live inp
    subst d
    obtain ⟨k, xs, rfl⟩ := detection_shape ne dead empty
    rw [recovery_next (m := k) (xs := xs) inp]
    exact ⟨_, .detect, detected⟩

theorem runs_iff {trace} :
    Run (Step (reliable c)) trace (project c g) t ↔
      ∃ h, Run (Move c) trace g h ∧ Associated c h t := by
  constructor
  · intro run
    generalize eq : project c g = start at run
    induction run generalizing g with
    | empty => exact ⟨_, .empty, eq.symm⟩
    | cons move _ ih =>
      rw [← eq] at move
      obtain ⟨_, head, assoc⟩ := complete move
      obtain ⟨_, tail, final⟩ := ih assoc.symm
      exact ⟨_, .cons head tail, final⟩
  · rintro ⟨h, run, eq⟩
    rw [show t = _ from eq]
    clear eq
    induction run with
    | empty => exact .empty
    | cons head _ ih => exact .cons (sound head) ih

end Mpst.CrashStop.Async.Stream
