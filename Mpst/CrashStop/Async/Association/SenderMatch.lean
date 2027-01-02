import Mpst.CrashStop.Async.Association.SenderProjection

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {c : Scoped.Channel (Fin n)}
  {f : Failed n} {l : Option Label} {sorts : List SortName}
  {first h : Runtime n Label SortName 0} {rest : Menu n Label SortName 0}
  {s t x : Config n Label SortName} {R : Fin n → Prop}
  {a b : Local n Label SortName} {m : Message Label SortName}

local notation "G" => Scoped.Term.branch (Scoped.Async.Phase.ready c) l sorts first rest

variable [DecidableEq Label] [DecidableEq SortName]

/-- No plain-projection restriction on the blocked receiver or on failed participants. -/
def PlainAway (f : Failed n) (receiver : Fin n) (g : Runtime n Label SortName 0) :=
  ∀ r, f r = false → r ≠ receiver → Plain r g

private theorem actual_projection {g : Runtime n Label SortName 0} (ex : Exact f g x)
    {r} (live : f r = false) : ∃ a, x.endpoint r = some a ∧ project r g = some a := by
  rw [ex.projection r live]
  cases eq : x.endpoint r with
  | none => rw [(ex.stopped _).mp eq] at live; cases live
  | some => exact ⟨_, rfl, rfl⟩

private theorem send_residual {j}
    (ex : Exact f G x) (plain : PlainAway f c.receiver G)
    (active : f c.sender = false)
    (pos : Scoped.Async.At (some m.1) m.2 h j (.cons l sorts first rest))
    (next : project c.sender h = some b)
    (typed : Step R (.send (channel c) m) x t)
    (state : t = (x.advance c.sender b).write (channel c) ((x.queue (channel c)).map (· ++ [m]))) :
    ∃ u, Reduces R f (.send (channel c) m) G u ∧ Exact f u t := by
  subst t
  have avail := typed.available ex.available
  have stopped : ∀ r, (x.advance c.sender b).endpoint r = none ↔ f r = true := by
    intro r
    by_cases eq : r = c.sender
    · simp [Config.advance, replaceAt, eq, active]
    · simpa [Config.advance, replaceAt, eq] using ex.stopped r
  have idle (r) (live : f r = false) (other : r ≠ c.receiver) :
      project r h = (x.advance c.sender b).endpoint r := by
    by_cases eq : r = c.sender
    · simp [eq, Config.advance, replaceAt, next]
    obtain ⟨_, same, seen⟩ := actual_projection ex live
    simpa [Config.advance, replaceAt, eq, same] using idle_branch eq other (plain r live other) seen pos
  cases ex.aligned with
  | ready empty all =>
    have tail := all.atIndex pos
    cases status : f c.receiver with
    | true =>
      refine ⟨_, .action (by intro r eq; cases eq) active (.loss status pos),
        stopped, ?_, avail, ?_⟩
      · intro r live
        exact idle r live (by intro eq; rw [eq, status] at live; cases live)
      · have off := (ex.available (channel c)).mpr ((ex.stopped _).mpr status)
        have eq : replaceAt x.queue (channel c) ((x.queue (channel c)).map (· ++ [m])) = x.queue := by
          funext d
          by_cases same : d = channel c <;> simp [replaceAt, same, off]
        simpa only [Config.write, Config.advance, eq] using tail
    | false =>
      refine ⟨_, .action (by intro r eq; cases eq) active (.send status pos),
        stopped, ?_, avail, ?_⟩
      · intro r live
        by_cases eq : r = c.receiver
        · subst r
          simp [Config.write, Config.advance, replaceAt, c.distinct.symm, receiver_keeps_menu,
            ex.projection _ live]
        · exact (pending_eq eq pos).trans (idle r live eq)
      · have start := empty status
        refine .data pos (rest := []) ?_ ?_
        · simp [Config.write, Config.advance, replaceAt, start]
        · have eq : replaceAt (replaceAt x.queue (channel c) ((x.queue (channel c)).map (· ++ [m])))
              (channel c) (some []) = x.queue := by
            funext d
            by_cases same : d = channel c <;> simp [replaceAt, same, start]
          simpa only [Config.write, Config.advance, eq] using tail

/-- Every implementation send at the ready prefix has a global match.
    This includes sends that disappear into an unavailable FIFO. -/
theorem sender_forward (ok : Associated f G s) (plain : PlainAway f c.receiver G)
    (sent : Step R (.send (channel c) m) s t) :
    ∃ u, Reduces R f (.send (channel c) m) G u ∧ Associated f u t := by
  obtain ⟨x, ex, sub⟩ := ok
  cases sent with
  | send live out =>
    obtain ⟨_, eq, rel⟩ := sub.live live
    have active : f c.sender = false := by
      cases status : f c.sender with
      | false => rfl
      | true => simp only [channel] at eq; rw [(ex.stopped _).mpr status] at eq; cases eq
    obtain ⟨_, sent, next⟩ := rel.send out
    obtain ⟨_, _, _, _, pos, seen⟩ := sender_branch (plain _ active c.distinct)
      ((ex.projection _ active).trans eq) sent
    obtain ⟨_, step, final⟩ := send_residual (R := R) (m := m) ex plain active pos seen
      (.send eq sent) rfl
    rw [sub.queues]
    exact ⟨_, step, _, final, (sub.advance _ next).write _ _⟩

/-- Reverse reducibility is existential in the data label. A subtype can
    remove outputs, but must implement a nonempty menu at the same peer. -/
theorem sender_progress (R : Fin n → Prop) (ok : Associated f G s)
    (active : f c.sender = false) (plain : PlainAway f c.receiver G) :
    ∃ m u t, Reduces R f (.send (channel c) m) G u ∧ Step R (.send (channel c) m) s t ∧
      Associated f u t := by
  obtain ⟨x, ex, sub⟩ := id ok
  obtain ⟨_, eq, projected⟩ := actual_projection ex active
  obtain ⟨_, live, rel⟩ := sub.actual eq
  have source := plain _ active c.distinct
  obtain ⟨k, args, b, out⟩ := rel.reflectReady (sender_ready source projected)
  cases k with
  | none =>
    obtain ⟨_, sent, _⟩ := rel.send out
    exact ((sender_branch source projected sent).2.1 rfl).elim
  | some k =>
    have can : Enabled R s (.send (channel c) (k, args)) := ⟨_, .send live out⟩
    obtain ⟨_, sent⟩ := can
    obtain ⟨_, move, final⟩ := sender_forward ok plain sent
    exact ⟨_, _, _, move, sent, final⟩

end Mpst.CrashStop.Async.Protocol.Committed
