import Mpst.CrashStop.Async.CommittedStep
import Mpst.CrashStop.Async.Reducibility

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {g h : Runtime n Label SortName 0} {c : Scoped.Channel (Fin n)}
  {s t x : Config n Label SortName} {e : Action n Label SortName}
  {j : Nat} {l k : Option Label} {args sorts : List SortName}

theorem same_index {gs : Menu n Label SortName 0}
    (a : Scoped.Async.At l args g j gs) (b : Scoped.Async.At k sorts h j gs) :
    l = k ∧ args = sorts ∧ g = h := by
  induction a with
  | here => cases b; exact ⟨rfl, rfl, rfl⟩
  | there _ ih => cases b with | there pos => exact ih pos

/-- The selected index fixes both the queue head and the residual queue relation. -/
theorem data_queue {q : Buffers n Label SortName} {first rest m}
    (selected : Scoped.Async.At (some m) args h j (.cons l sorts first rest))
    (aligned : SelectedQueues f q (.branch (.pending c j) l sorts first rest)) :
    ∃ tail, q (channel c) = some ((m, args) :: tail) ∧
      SelectedQueues f (replaceAt q (channel c) (some tail)) h := by
  cases aligned with
  | detect pos => cases (same_index selected pos).1
  | data pos head next =>
    obtain ⟨eq, rfl, rfl⟩ := same_index selected pos
    cases eq
    exact ⟨_, head, next⟩

theorem recovery_queue {q : Buffers n Label SortName} {first rest}
    (selected : Scoped.Async.At none [] h j (.cons l sorts first rest))
    (aligned : SelectedQueues f q (.branch (.pending c j) l sorts first rest)) :
    q (channel c) = some [] ∧ SelectedQueues f q h := by
  cases aligned with
  | data pos => cases (same_index selected pos).1
  | detect pos empty next =>
    obtain ⟨_, _, rfl⟩ := same_index selected pos
    exact ⟨empty, next⟩

private theorem input_peer {a b u : Local n Label SortName} {dir p r}
    (inp : Scoped.Local.Step .receive p l args a b)
    (act : Scoped.Local.Step dir r k sorts a u) : dir = .receive ∧ r = p := by
  obtain ⟨_, exposed, head⟩ := inp.exposes
  obtain ⟨_, exposed', head'⟩ := act.exposes
  cases exposed.unique exposed'
  cases head; cases head'
  exact ⟨rfl, rfl⟩

def Receiving (s : Config n Label SortName) (c : Scoped.Channel (Fin n))
    (l : Option Label) (args : List SortName) (u : Local n Label SortName) :=
  ∃ a, s.endpoint c.receiver = some a ∧ Scoped.Local.Step .receive c.sender l args a u

private theorem same_channel {d : Cfsm.Channel n} (src : d.sender = c.sender)
    (dst : d.receiver = c.receiver) : d = channel c := by
  cases d; cases c; simp_all [channel]

/-- Larger input menus cannot create a second action for the receiver.
    A crash of the receiver itself is a separate whole-session operation. -/
theorem receiver_unique {u : Local n Label SortName}
    (input : Receiving s c l args u)
    (unique : ∀ a, s.endpoint c.receiver = some a → Scoped.Local.Unambiguous a)
    {v} (first : Step R e s t) (actor : subject e = c.receiver) (ordinary : Ordinary e)
    {e'} (second : Step R e' s v) (actor' : subject e' = c.receiver) (ordinary' : Ordinary e') :
    e = e' ∧ t = v := by
  obtain ⟨a, atRole, inp⟩ := input
  have det := unique a atRole
  have shape {event after} (move : Step R event s after) (who : subject event = c.receiver)
      (comm : Ordinary event) :
      (∃ m : Message Label SortName, ∃ b tail, event = .recv (channel c) m ∧
        s.queue (channel c) = some (m :: tail) ∧
        Scoped.Local.Step .receive c.sender (some m.1) m.2 a b ∧
        after = (s.advance c.receiver b).write (channel c) (some tail)) ∨
      (∃ b, event = .detect (channel c) ∧ s.queue (channel c) = some [] ∧
        Scoped.Local.Step .receive c.sender none [] a b ∧ after = s.advance c.receiver b) := by
    cases move with
    | crash => exact (comm _ rfl).elim
    | send live out =>
      simp only [subject] at who
      rw [who, atRole, Option.some.injEq] at live
      subst_vars
      cases (input_peer inp out).1
    | recv live head act =>
      simp only [subject] at who
      rw [who, atRole, Option.some.injEq] at live
      cases live
      cases same_channel (input_peer inp act).2 who
      exact .inl ⟨_, _, _, rfl, head, act, rfl⟩
    | detect _ live empty act =>
      simp only [subject] at who
      rw [who, atRole, Option.some.injEq] at live
      cases live
      cases same_channel (input_peer inp act).2 who
      exact .inr ⟨_, rfl, empty, act, rfl⟩
  rcases shape first actor ordinary with ⟨m, b, tail, rfl, head, act, rfl⟩ | ⟨b, rfl, empty, act, rfl⟩ <;>
    rcases shape second actor' ordinary' with ⟨m', b', tail', rfl, head', act', rfl⟩ | ⟨b', rfl, empty', act', rfl⟩
  · obtain ⟨rfl, rfl⟩ := List.cons.inj (Option.some.inj (head.symm.trans head'))
    rw [det.step_unique act act']
    exact ⟨rfl, rfl⟩
  · rw [head] at empty'; cases empty'
  · rw [empty] at head'; cases head'
  · rw [det.step_unique act act']
    exact ⟨rfl, rfl⟩

end Mpst.CrashStop.Async.Protocol.Committed
