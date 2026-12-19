import Mpst.CrashStop.Async.PendingForward

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop} {f : Failed n}
  {g h : Runtime n Label SortName 0} {s t : Config n Label SortName}
  {e : Action n Label SortName} {r : Fin n}

variable [DecidableEq Label] [DecidableEq SortName]

/-- Only the endpoint at r needs to implement this projection. -/
def Implements (s : Config n Label SortName) (r : Fin n) (g : Runtime n Label SortName 0) :=
  ∃ a b, s.endpoint r = some a ∧ project r g = some b ∧ Below a b

theorem Implements.retain (ok : Implements s r g) (keep : Retains r g h) : Implements s r h := by
  obtain ⟨a, b, live, old, sub⟩ := ok
  obtain ⟨u, next, le⟩ := keep b old
  refine ⟨a, u, live, next, ?_⟩
  rcases le with rfl | le
  · exact sub
  · exact widen_projection sub (project_unambiguous old) le

theorem Associated.implements (ok : Associated f g s) (live : f r = false) :
    Implements s r g := by
  obtain ⟨x, ex, sub⟩ := ok
  cases eq : x.endpoint r with
  | none => rw [(ex.stopped r).mp eq] at live; cases live
  | some b =>
    obtain ⟨a, actual, le⟩ := sub.actual eq
    exact ⟨a, b, actual, (ex.projection r live).trans eq, le⟩

theorem Associated.stopped (ok : Associated f g s) (i : Fin n) :
    s.endpoint i = none ↔ f i = true := by
  obtain ⟨_, ex, sub⟩ := ok
  exact Iff.trans ⟨sub.dead, sub.stopped⟩ (ex.stopped i)

theorem associate (stopped : ∀ i, s.endpoint i = none ↔ f i = true)
    (avail : Available s) (aligned : SelectedQueues f s.queue g)
    (endpoints : ∀ i, f i = false → Implements s i g) : Associated f g s := by
  let x : Config n Label SortName := ⟨fun i => if f i then none else project i g, s.queue⟩
  have off : ∀ i, x.endpoint i = none ↔ f i = true := by
    intro i
    cases status : f i with
    | true => simp [x, status]
    | false =>
      obtain ⟨_, _, _, pr, _⟩ := endpoints i status
      simp [x, status, pr]
  refine ⟨x, ⟨off, fun i live => by simp [x, live],
    fun d => (avail d).trans ((stopped _).trans (off _).symm), aligned⟩, ⟨?_, rfl⟩⟩
  intro i
  cases status : f i with
  | true =>
    rw [(off i).mpr status, (stopped i).mpr status]
    exact .none
  | false =>
    obtain ⟨a, b, eq, pr, sub⟩ := endpoints i status
    simp only [x, status, pr, eq, Bool.false_eq_true, ↓reduceIte]
    exact .some sub

/-- Inside a choice, the two principals may still be at their outer
    menus. Demanding full association with each branch would exclude them. -/
def ActorForward (R : Fin n → Prop) (f : Failed n) (e : Action n Label SortName)
    (g : Runtime n Label SortName 0) : Prop :=
  ∀ ⦃s t⦄, (∀ i, s.endpoint i = none ↔ f i = true) → Available s →
    SelectedQueues f s.queue g → Implements s (subject e) g → Step R e s t →
    ∃ h, Move .selectedOnly R f e g h ∧ SelectedQueues f t.queue h ∧ Implements t (subject e) h

theorem ActorForward.forward (actor : ActorForward R f e g) (ordinary : Ordinary e)
    (idle : ∀ h, Reduces R f e g h → ∀ r, f r = false → subject e ≠ r → Retains r g h) :
    Forward R f e g := by
  intro s t ok step
  have live : f (subject e) = false := by
    cases status : f (subject e) with
    | false => rfl
    | true =>
      have off := (ok.stopped _).mpr status
      cases step <;> simp [subject] at off <;> grind
  obtain ⟨h, move, queues, next⟩ := actor ok.stopped ok.available ok.queues (ok.implements live) step
  have globalStep := Reduces.action ordinary live move
  have same (i) (ne : subject e ≠ i) : t.endpoint i = s.endpoint i := by
    cases step with
    | crash => exact (ordinary _ rfl).elim
    | _ => simp only [subject] at ne; simp [Config.advance, Config.write, replaceAt, Ne.symm ne]
  refine ⟨h, globalStep, associate ?_ (step.available ok.available) queues ?_⟩
  · intro i
    by_cases eq : subject e = i
    · subst i
      obtain ⟨_, _, on, _⟩ := next
      simp [on, live]
    · rw [same i eq, ok.stopped]
  · intro i on
    by_cases eq : subject e = i
    · subst i; exact next
    · unfold Implements
      rw [same i eq]
      exact (ok.implements on).retain (idle h globalStep i on eq)

theorem ActorForward.unfold {body : Runtime n Label SortName 1}
    (opens : Opens f body) (inner : ActorForward R f e (Scoped.Term.unfold body)) :
    ActorForward R f e (.mu body) := by
  intro s t stopped avail aligned actor step
  have live : f (subject e) = false := by
    obtain ⟨_, _, on, _⟩ := actor
    cases status : f (subject e) with
    | false => rfl
    | true => rw [(stopped _).mpr status] at on; cases on
  cases aligned with
  | loop empty =>
    obtain ⟨_, move, result⟩ := inner stopped avail (opens.queues _ empty)
      (actor.retain (opens.endpoints _ live)) step
    exact ⟨_, .unfold move, result⟩

variable {c : Scoped.Channel (Fin n)} {l : Option Label} {sorts : List SortName}
  {first : Runtime n Label SortName 0} {rest : Menu n Label SortName 0}
  {m : Message Label SortName}

local notation "G" => Scoped.Term.branch (Scoped.Async.Phase.ready c) l sorts first rest

/-- The actor calculation only uses the sender's plain projection. -/
theorem actor_send (plain : Plain c.sender G) :
    ActorForward R f (.send (channel c) m) G := by
  intro s t stopped avail aligned actor step
  obtain ⟨a, b, live, projected, sub⟩ := actor
  cases step with
  | @send _ _ _ z _ eq out =>
    have same := Option.some.inj (live.symm.trans eq)
    subst a
    obtain ⟨u, sent, next⟩ := sub.send out
    obtain ⟨_, _, j, h, pos, after⟩ := sender_branch plain projected sent
    cases aligned with
    | ready empty all =>
      have tail := all.atIndex pos
      cases status : f c.receiver with
      | true =>
        refine ⟨_, .loss status pos, ?_, z, u, by simp [subject, Config.write, Config.advance, replaceAt],
          after, next⟩
        have off := (avail (channel c)).mpr ((stopped _).mpr status)
        have same : replaceAt s.queue (channel c) ((s.queue (channel c)).map (· ++ [m])) = s.queue := by
          funext d
          by_cases ne : d = channel c <;> simp [replaceAt, ne, off]
        simpa only [Config.write, Config.advance, same] using tail
      | false =>
        refine ⟨_, .send status pos, .data pos (rest := []) ?_ ?_, z, u,
          by simp [subject, Config.write, Config.advance, replaceAt], (pending_eq c.distinct pos).trans after, next⟩
        · simp [Config.write, Config.advance, replaceAt, empty status]
        · have same : replaceAt (replaceAt s.queue (channel c)
              ((s.queue (channel c)).map (· ++ [m]))) (channel c) (some []) = s.queue := by
            funext d
            by_cases ne : d = channel c <;> simp [replaceAt, ne, empty status]
          simpa only [Config.write, Config.advance, same] using tail

end Mpst.CrashStop.Async.Protocol.Committed
