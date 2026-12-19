import Mpst.CrashStop.Async.ActorForward

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {g : Runtime n Label SortName 0} {s t : Config n Label SortName}
  {e : Action n Label SortName} {c : Scoped.Channel (Fin n)}
  {l : Option Label} {sorts : List SortName}
  {gs : Menu n Label SortName 0}

private theorem untouched_queue (step : Step R e s t) (ordinary : Ordinary e)
    (src : subject e ≠ c.sender) (dst : subject e ≠ c.receiver) :
    t.queue (channel c) = s.queue (channel c) := by
  cases step with
  | crash => exact (ordinary _ rfl).elim
  | detect => rfl
  | @send _ d =>
    have ne : channel c ≠ d := by intro eq; subst d; exact src rfl
    simp [Config.write, Config.advance, replaceAt, ne]
  | @recv _ d =>
    have ne : channel c ≠ d := by intro eq; subst d; exact dst rfl
    simp [Config.write, Config.advance, replaceAt, ne]

variable [DecidableEq Label] [DecidableEq SortName]

private theorem all_branches {gs : Menu n Label SortName 0} (stopped : ∀ i, s.endpoint i = none ↔ f i = true)
    (avail : Available s) (step : Step R e s t) (aligned : SelectedAll f s.queue gs)
    (branches : ∀ k args u j, Scoped.Async.At k args u j gs →
      Implements s (subject e) u ∧ ActorForward R f e u) :
    ∃ hs, All .selectedOnly R f e gs hs ∧ SelectedAll f t.queue hs := by
  cases aligned with
  | nil => exact ⟨_, .nil, .nil⟩
  | cons head tail =>
    obtain ⟨actor, forward⟩ := branches _ _ _ _ .here
    obtain ⟨_, move, next, _⟩ := forward stopped avail head actor step
    obtain ⟨_, moves, rest⟩ := all_branches stopped avail step tail
      (fun _ _ _ _ sel => branches _ _ _ _ (.there sel))
    exact ⟨_, .cons move moves, .cons next rest⟩

termination_by gs

local notation "G" => Scoped.Term.branch (Scoped.Async.Phase.ready c) l sorts g gs

/-- An independent actor can take the same step in every branch. The
    residual plain projection checks that the resulting branches still
    agree on that actor. No branch needs to type either outer principal. -/
theorem actor_ready (ordinary : Ordinary e)
    (src : subject e ≠ c.sender) (dst : subject e ≠ c.receiver)
    (plain : Plain (subject e) G)
    (branches : ∀ k args u j, Scoped.Async.At k args u j (.cons l sorts g gs) →
      ActorForward R f e u)
    (merged : ∀ h hs, All .selectedOnly R f e (.cons l sorts g gs) (.cons l sorts h hs) →
      Plain (subject e) (.branch (.ready c) l sorts h hs) ∧
      (project (subject e) (.branch (.ready c) l sorts h hs)).isSome) :
    ActorForward R f e G := by
  intro s t stopped avail aligned actor step
  obtain ⟨a, b, on, view, sub⟩ := actor
  have atBranch {k args u j} (index : Scoped.Async.At k args u j (.cons l sorts g gs)) :
      Implements s (subject e) u := by
    exact ⟨a, b, on, idle_branch src dst plain view index, sub⟩
  cases aligned with
  | ready empty all =>
    cases all with
    | cons head tail =>
      obtain ⟨h, move, first, w, z, live, projected, le⟩ :=
        branches _ _ _ _ .here stopped avail head (atBranch .here) step
      obtain ⟨hs, moves, rest⟩ := all_branches stopped avail step tail
        (fun _ _ _ _ sel => ⟨atBranch (.there sel), branches _ _ _ _ (.there sel)⟩)
      have all := All.cons move moves (l := l) (sorts := sorts)
      obtain ⟨after, someView⟩ := merged h hs all
      obtain ⟨u, pr⟩ := Option.isSome_iff_exists.mp someView
      have eq := Option.some.inj ((idle_branch src dst after pr .here).symm.trans projected)
      subst u
      refine ⟨_, .ready src dst all, .ready ?_ (.cons first rest), w, z, live, pr, le⟩
      intro alive
      rw [untouched_queue step ordinary src dst]
      exact empty alive

variable {j : Nat} {m : Message Label SortName}

local notation "P" => Scoped.Term.branch (Scoped.Async.Phase.pending c j) l sorts g gs

private theorem input_residual {k args a z h}
    (on : s.endpoint c.receiver = some a)
    (read : Scoped.Local.Step .receive c.sender k args a z)
    (pos : Scoped.Async.At k args h j (.cons l sorts g gs))
    (plain : Plain c.receiver P) (actor : Implements s c.receiver P) :
    ∃ u, project c.receiver h = some u ∧ Below z u := by
  obtain ⟨_, b, live, pr, sub⟩ := actor
  obtain ⟨_, u, old, next, inp⟩ := input_of_plain pos plain (by simp [pr])
  cases Option.some.inj (live.symm.trans on)
  cases Option.some.inj (old.symm.trans pr)
  obtain ⟨_, atType, le⟩ := sub.matching read ⟨_, inp⟩
  cases (project_unambiguous pr).step_unique atType inp
  exact ⟨_, next, le⟩

theorem actor_delivery (plain : Plain c.receiver P) :
    ActorForward R f (.recv (channel c) m) P := by
  intro s t _ _ aligned actor step
  cases step with
  | @recv _ _ _ z rest _ on queue read =>
    cases aligned with
    | detect _ empty => rw [empty] at queue; cases queue
    | data pos head tail =>
      rw [queue] at head
      cases head
      obtain ⟨_, pr, le⟩ := input_residual on read pos plain actor
      exact ⟨_, .recv pos, tail, z, _, by simp [subject, Config.write, Config.advance, replaceAt],
        pr, le⟩

theorem actor_detection (plain : Plain c.receiver P) :
    ActorForward R f (.detect (channel c)) P := by
  intro s t stopped _ aligned actor step
  cases step with
  | @detect _ _ _ z dead on empty read =>
    cases aligned with
    | data _ head => rw [empty] at head; cases head
    | detect pos _ tail =>
      obtain ⟨_, pr, le⟩ := input_residual on read pos plain actor
      exact ⟨_, .detect ((stopped _).mp dead) pos, tail, z, _,
        by simp [subject, Config.advance, replaceAt], pr, le⟩

end Mpst.CrashStop.Async.Protocol.Committed
