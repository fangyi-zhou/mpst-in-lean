import Mpst.CrashStop.Async.ReceiverInversion

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {g h : Runtime n Label SortName 0} {c : Scoped.Channel (Fin n)}
  {s t x : Config n Label SortName} {e : Action n Label SortName}
  {j : Nat} {l k : Option Label} {args sorts : List SortName}
  {a b : Local n Label SortName}

private theorem deterministic_below (sub : Below a b) (det : Scoped.Local.Unambiguous b) :
    Scoped.Local.Unambiguous a := by
  induction sub with
  | base rel =>
    rcases rel with rfl | ⟨_, valid⟩
    · exact det
    · exact valid
  | unfold _ ih =>
    have ok := ih det
    rw [Scoped.Local.Unambiguous.eq_1]
    constructor
    · rintro head ⟨_, exposed, shape⟩
      exact (Scoped.Local.Unambiguous.eq_1 _ ▸ ok).1 head ⟨_, .unfold exposed, shape⟩
    · intro _ _ _ _ _ move
      exact ok.step (.unfold move)

variable [DecidableEq Label] [DecidableEq SortName]

theorem project_unambiguous {r} (ok : project r g = some a) : Scoped.Local.Unambiguous a := by
  obtain ⟨_, _, projected⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, _, success⟩ := Option.bind_eq_some_iff.mp projected
  split at success
  · rename_i _ plain
    split at success
    · rename_i distinct
      cases success
      exact .of_validated (Scoped.Global.projectRecursive_guarded plain) distinct
    · cases success
  · exact .of_validated (Scoped.Global.projectFull_guarded success)
      (Scoped.Global.projectFull_distinctLabels success)

theorem Associated.deterministic (ok : Associated f g s) {r} (live : s.endpoint r = some a) :
    Scoped.Local.Unambiguous a := by
  obtain ⟨_, exactProj, refines⟩ := ok
  obtain ⟨_, eq, sub⟩ := refines.live live
  have active : f r = false := by
    cases b : f r with
    | false => rfl
    | true => rw [(exactProj.stopped r).mpr b] at eq; cases eq
  exact deterministic_below sub (project_unambiguous ((exactProj.projection r active).trans eq))

/-- Local equation needed at the blocked receiver. No buffer, reduction
    or assumption about the implementation occurs in this obligation. -/
def InputView (c : Scoped.Channel (Fin n)) (g : Runtime n Label SortName 0)
    (l : Option Label) (args : List SortName) (h : Runtime n Label SortName 0) : Prop :=
  ∃ a b, project c.receiver g = some a ∧ project c.receiver h = some b ∧
    Scoped.Local.Step .receive c.sender l args a b

/-- Both LTSs have the indicated action, and it accounts for every ordinary
    step with this subject. The actual residual still refines the projection. -/
structure ReceiverMatch (R : Fin n → Prop) (f : Failed n) (c : Scoped.Channel (Fin n))
    (g : Runtime n Label SortName 0) (s : Config n Label SortName)
    (e : Action n Label SortName) (h : Runtime n Label SortName 0) (t : Config n Label SortName) : Prop where
  globalStep : Reduces R f e g h
  localStep : Step R e s t
  residual : Associated f h t
  globalOnly : ∀ {d u}, Reduces R f d g u → Ordinary d → subject d = c.receiver → d = e ∧ u = h
  localOnly : ∀ {d v}, Step R d s v → Ordinary d → subject d = c.receiver → d = e ∧ v = t

variable {first : Runtime n Label SortName 0} {rest : Menu n Label SortName 0}
local notation "P" => Scoped.Term.branch (Scoped.Async.Phase.pending c j) l sorts first rest

private theorem residual_projection
    (exactProj : Exact f P x) (selected : Scoped.Async.At k args h j (.cons l sorts first rest))
    (active : f c.receiver = false)
    (next : project c.receiver h = some b)
    {y : Config n Label SortName} (endpoints : y.endpoint = (x.advance c.receiver b).endpoint)
    (available : Available y) (queues : SelectedQueues f y.queue h) :
    Exact f h y := by
  refine ⟨?_, ?_, available, queues⟩
  · intro r
    rw [endpoints]
    by_cases eq : r = c.receiver
    · subst r
      simp [Config.advance, replaceAt, active]
    · simpa [Config.advance, replaceAt, eq] using exactProj.stopped r
  · intro r live
    rw [endpoints]
    by_cases eq : r = c.receiver
    · subst r; simp [Config.advance, replaceAt, next]
    · simp [Config.advance, replaceAt, eq]
      exact (pending_eq eq selected).symm.trans (exactProj.projection r live)

private theorem receiver_live (ex : Exact f P x) : f c.receiver = false := by
  cases eq : f c.receiver with
  | false => rfl
  | true =>
    have disabled := (ex.available (channel c)).mpr ((ex.stopped _).mpr eq)
    cases ex.aligned with
    | data _ head _ => rw [head] at disabled; cases disabled
    | detect _ empty _ => rw [empty] at disabled; cases disabled

theorem delivery (R : Fin n → Prop) {m : Label}
    (ok : Associated f P s)
    (pos : Scoped.Async.At (some m) args h j (.cons l sorts first rest))
    (view : InputView c P (some m) args h) :
    ∃ t, ReceiverMatch R f c P s (.recv (channel c) (m, args)) h t := by
  have det : ∀ a, s.endpoint c.receiver = some a → Scoped.Local.Unambiguous a :=
    fun _ live => ok.deterministic live
  obtain ⟨x, ex, sub⟩ := ok
  obtain ⟨a, b, atRole, next, input⟩ := view
  have active := receiver_live ex
  have live := (ex.projection c.receiver active).symm.trans atRole
  obtain ⟨_, eq, rel⟩ := sub.actual live
  obtain ⟨_, received, residual⟩ := rel.input input
  obtain ⟨tail, head, queues⟩ := data_queue pos ex.aligned
  have exactStep : Step R (.recv (channel c) (m, args)) x
      ((x.advance c.receiver b).write (channel c) (some tail)) := .recv live head input
  have actualHead := head
  rw [← sub.queues] at actualHead
  refine ⟨_, .action (by intro r eq; cases eq) active (.recv pos),
    .recv eq actualHead received, ⟨_, residual_projection (y := (x.advance c.receiver b).write (channel c) (some tail))
      ex pos active next rfl
      (exactStep.available ex.available) queues, (sub.advance _ residual).write _ _⟩, ?_, ?_⟩
  · intro d u move ordinary actor
    cases move with
    | failure => exact (ordinary _ rfl).elim
    | action _ _ step =>
      cases step with
      | recv chosen =>
        obtain ⟨labels, rfl, rfl⟩ := same_index chosen pos
        cases labels
        exact ⟨rfl, rfl⟩
      | detect chosenDead chosen => cases (same_index chosen pos).1
      | crash => exact (ordinary _ rfl).elim
      | selected ne | pending ne => exact (ne actor).elim
  · intro d v move ordinary actor
    exact receiver_unique ⟨_, eq, received⟩ det move actor ordinary
      (.recv eq actualHead received) rfl (by intro r e; cases e)

theorem detection (R : Fin n → Prop)
    (ok : Associated f P s) (failed : f c.sender = true)
    (pos : Scoped.Async.At none [] h j (.cons l sorts first rest))
    (view : InputView c P none [] h) :
    ∃ t, ReceiverMatch R f c P s (.detect (channel c)) h t := by
  have det : ∀ a, s.endpoint c.receiver = some a → Scoped.Local.Unambiguous a :=
    fun _ live => ok.deterministic live
  obtain ⟨x, ex, sub⟩ := ok
  obtain ⟨a, b, atRole, next, input⟩ := view
  have active := receiver_live ex
  have live := (ex.projection c.receiver active).symm.trans atRole
  have dead := (ex.stopped c.sender).mpr failed
  obtain ⟨_, eq, rel⟩ := sub.actual live
  obtain ⟨_, received, residual⟩ := rel.input input
  obtain ⟨empty, queues⟩ := recovery_queue pos ex.aligned
  have exactStep : Step R (.detect (channel c)) x (x.advance c.receiver b) :=
    .detect dead live empty input
  rw [← sub.queues] at empty
  refine ⟨_, .action (by intro r eq; cases eq) active (.detect failed pos),
    .detect (sub.stopped dead) eq empty received, ⟨_, residual_projection ex pos active next rfl
      (exactStep.available ex.available) queues, sub.advance _ residual⟩, ?_, ?_⟩
  · intro d u move ordinary actor
    cases move with
    | failure => exact (ordinary _ rfl).elim
    | action _ _ step =>
      cases step with
      | recv chosen => cases (same_index chosen pos).1
      | detect _ chosen => exact ⟨rfl, (same_index chosen pos).2.2⟩
      | crash => exact (ordinary _ rfl).elim
      | selected ne | pending ne => exact (ne actor).elim
  · intro d v move ordinary actor
    exact receiver_unique ⟨_, eq, received⟩ det move actor ordinary
      (.detect (sub.stopped dead) eq empty received) rfl (by intro r e; cases e)

end Mpst.CrashStop.Async.Protocol.Committed
