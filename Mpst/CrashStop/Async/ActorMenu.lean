import Mpst.CrashStop.Async.ActorExposure

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Local (observes observes_functional observes_step_iff Unambiguous)
open Scoped.Async (At)
variable {n : Nat} {Label SortName : Type} {r : Fin n} {c : Scoped.Channel (Fin n)}
  {g h : Runtime n Label SortName 0} {gs : Menu n Label SortName 0}
  {l k : Option Label} {args sorts : List SortName} {j : Nat}
  {a b : Local n Label SortName} {R : Fin n → Prop} {f : Failed n} {e : Action n Label SortName}

/-- For an input, subtyping determines the peer but only the FIFO or
    failure marker determines whether the offered label is required. -/
def Attempt (e : Action n Label SortName) (a : Local n Label SortName) : Prop :=
  match e with
  | .send d m => ∃ b, Scoped.Local.Step .send d.receiver (some m.1) m.2 a b
  | .recv d _ | .detect d => Scoped.Local.Ready a .receive d.sender
  | .crash _ => False

def Residual (e : Action n Label SortName) (a b : Local n Label SortName) : Prop :=
  match e with
  | .send d m => Scoped.Local.Step .send d.receiver (some m.1) m.2 a b
  | .recv d m => Scoped.Local.Step .receive d.sender (some m.1) m.2 a b
  | .detect d => Scoped.Local.Step .receive d.sender none [] a b
  | .crash _ => False

theorem Residual.unique {u} (ok : Unambiguous a) (left : Residual e a b)
    (right : Residual e a u) : b = u := by
  cases e with
  | crash => cases left
  | _ => exact ok.step_unique left right

/-- Keep the same semantic endpoint through every hidden branch, so
    matching the action produces a common residual for the full merge. -/
def Matches (R : Fin n → Prop) (f : Failed n) (e : Action n Label SortName)
    (g : Runtime n Label SortName 0) :=
  ∀ ⦃s t a⦄, (∀ i, s.endpoint i = none ↔ f i = true) → Available s →
    SelectedQueues f s.queue g → Candidate (subject e) g a → Unambiguous a →
    Attempt e a → Step R e s t →
    ∃ h b, Move .selectedOnly R f e g h ∧ SelectedQueues f t.queue h ∧
      Residual e a b ∧ Candidate (subject e) h b

private theorem channel_eq {d : Cfsm.Channel n}
    (src : d.sender = c.sender) (dst : d.receiver = c.receiver) : d = channel c := by
  cases c; cases d; simp_all [channel]

private theorem attempt_peer {dir peer x xs}
    (view : observes a (.choice dir peer x xs)) (act : Attempt e a) :
    match e with
    | .send d _ => dir = .send ∧ d.receiver = peer
    | .recv d _ | .detect d => dir = .receive ∧ d.sender = peer
    | .crash _ => False := by
  cases e with
  | crash => exact act
  | send =>
    obtain ⟨_, move⟩ := act
    obtain ⟨_, obs, step⟩ := observes_step_iff.mpr move
    cases observes_functional view obs
    cases step
    exact ⟨rfl, rfl⟩
  | recv | detect =>
    obtain ⟨_, _, _, move⟩ := act
    obtain ⟨_, obs, step⟩ := observes_step_iff.mpr move
    cases observes_functional view obs
    cases step
    exact ⟨rfl, rfl⟩

local notation "G" => Scoped.Term.branch (Scoped.Async.Phase.ready c) l sorts g gs
local notation "P" => Scoped.Term.branch (Scoped.Async.Phase.pending c j) l sorts g gs

theorem Candidate.output (ok : Candidate c.sender G a)
    (out : Scoped.Local.Step .send c.receiver k args a b) :
    Kept c.sender c k ∧ ∃ h i, At k args h i (.cons l sorts g gs) ∧ Candidate c.sender h b := by
  cases ok.front with
  | hidden src => exact (src rfl).elim
  | receive eq => exact (c.distinct eq).elim
  | send _ obs _ _ supported =>
    obtain ⟨_, seen, step⟩ := observes_step_iff.mpr out
    cases observes_functional obs seen
    cases step with
    | choose mem => exact supported _ mem

theorem Candidate.input (ok : Candidate c.receiver P a) (pos : At k args h j (.cons l sorts g gs)) :
    ∃ b, Scoped.Local.Step .receive c.sender k args a b ∧ Candidate c.receiver h b := by
  cases (candidate_receiver.mp ok).front with
  | hidden _ dst => exact (dst rfl).elim
  | send eq => exact (c.distinct eq.symm).elim
  | receive _ obs _ accepts =>
    obtain ⟨b, mem, child⟩ := accepts pos (fun e => (c.distinct e.symm).elim)
    exact ⟨b, observes_step_iff.mp ⟨_, obs, .choose mem⟩, child⟩

theorem match_send {m : Message Label SortName} : Matches R f (.send (channel c) m) G := by
  intro s t a stopped avail aligned candidate _ act step
  obtain ⟨b, sent⟩ := act
  obtain ⟨_, _, _, pos, after⟩ := Candidate.output (c := c) candidate sent
  cases step with
  | send =>
    cases aligned with
    | ready empty all =>
      have tail := all.atIndex pos
      cases status : f c.receiver with
      | true =>
        refine ⟨_, b, .loss status pos, ?_, sent, after⟩
        have off := (avail (channel c)).mpr ((stopped _).mpr status)
        have same : replaceAt s.queue (channel c) ((s.queue (channel c)).map (· ++ [m])) = s.queue := by
          funext d
          by_cases ne : d = channel c <;> simp [replaceAt, ne, off]
        simpa only [Config.write, Config.advance, same] using tail
      | false =>
        refine ⟨_, b, .send status pos, .data pos (rest := []) ?_ ?_, sent,
          (candidate_pending c.distinct pos).mpr after⟩
        · simp [Config.write, Config.advance, replaceAt, empty status]
        · have same : replaceAt (replaceAt s.queue (channel c)
              ((s.queue (channel c)).map (· ++ [m]))) (channel c) (some []) = s.queue := by
            funext d
            by_cases ne : d = channel c <;> simp [replaceAt, ne, empty status]
          simpa only [Config.write, Config.advance, same] using tail

private theorem input_action (actor : subject e = c.receiver)
    (candidate : Candidate (subject e) G a) (act : Attempt e a) :
    (∃ m, e = .recv (channel c) m) ∨ e = .detect (channel c) := by
  cases candidate.front with
  | hidden _ dst => exact (dst actor).elim
  | send eq => exact (c.distinct (eq.symm.trans actor)).elim
  | receive _ obs =>
    have peer := attempt_peer obs act
    cases e with
    | crash => cases act
    | send => cases peer.1
    | recv => cases channel_eq peer.2 actor; exact .inl ⟨_, rfl⟩
    | detect => cases channel_eq peer.2 actor; exact .inr rfl

theorem match_receiver (actor : subject e = c.receiver) : Matches R f e P := by
  intro s t a stopped _ aligned candidate _ act step
  have ready : Candidate (subject e) G a := by rw [actor] at *; exact candidate_receiver.mp candidate
  rcases input_action actor ready act with ⟨m, rfl⟩ | rfl
  · cases step with
    | recv _ queue =>
      cases aligned with
      | detect _ empty => rw [empty] at queue; cases queue
      | data pos head tail =>
        rw [queue] at head
        cases head
        obtain ⟨_, inp, next⟩ := Candidate.input (c := c) candidate pos
        exact ⟨_, _, .recv pos, tail, inp, next⟩
  · cases step with
    | detect dead _ empty =>
      cases aligned with
      | data _ head => rw [empty] at head; cases head
      | detect pos _ tail =>
        obtain ⟨_, inp, next⟩ := Candidate.input (c := c) candidate pos
        exact ⟨_, _, .detect ((stopped _).mp dead) pos, tail, inp, next⟩

theorem match_principal (actor : subject e = c.sender ∨ subject e = c.receiver)
    (shape : Shape R f false G) : Matches R f e G := by
  intro s t a stopped avail aligned candidate unique act step
  rcases actor with src | dst
  · cases candidate.front with
    | hidden off => exact (off src).elim
    | receive eq => exact (c.distinct (src.symm.trans eq)).elim
    | send _ obs =>
      have peer := attempt_peer obs act
      cases e with
      | crash => cases act
      | recv | detect => cases peer.1
      | send =>
        cases channel_eq src peer.2
        exact match_send stopped avail aligned candidate unique act step
  · rcases input_action dst candidate act with ⟨m, rfl⟩ | rfl
    · cases step with
      | recv on queue =>
        have live : f c.receiver = false := by
          cases status : f c.receiver with
          | false => rfl
          | true => rw [(stopped (channel c).receiver).mpr status] at on; cases on
        cases aligned with
        | ready empty =>
          rw [empty live] at queue
          cases queue
    · cases step with
      | detect dead =>
        have failed : f c.sender = true := (stopped _).mp dead
        rw [shape.1.1] at failed
        cases failed

end Mpst.CrashStop.Async.Protocol.Committed
