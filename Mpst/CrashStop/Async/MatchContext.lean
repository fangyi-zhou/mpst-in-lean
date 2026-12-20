import Mpst.CrashStop.Async.ActorMenu
import Mpst.CrashStop.Async.ActorPending

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (At)
variable {n : Nat} {Label SortName : Type} {c : Scoped.Channel (Fin n)}
  {g h : Runtime n Label SortName 0} {gs : Menu n Label SortName 0}
  {l k : Option Label} {args sorts : List SortName} {j : Nat}
  {a b : Local n Label SortName} {R : Fin n → Prop} {f : Failed n} {e : Action n Label SortName}
  {s t : Config n Label SortName}

theorem subject_live (stopped : ∀ i, s.endpoint i = none ↔ f i = true) (step : Step R e s t) :
    f (subject e) = false := by
  cases status : f (subject e) with
  | false => rfl
  | true =>
    have off := (stopped _).mpr status
    cases step <;> simp [subject] at off <;> grind

private theorem match_rest {gs : Menu n Label SortName 0}
    (stopped : ∀ i, s.endpoint i = none ↔ f i = true) (avail : Available s)
    (unique : Scoped.Local.Unambiguous a) (act : Attempt e a) (step : Step R e s t)
    (res : Residual e a b) (aligned : SelectedAll f s.queue gs)
    (all : ∀ ⦃k args u i⦄, At k args u i gs → Candidate (subject e) u a ∧ Matches R f e u) :
    ∃ hs, All .selectedOnly R f e gs hs ∧ SelectedAll f t.queue hs ∧
      ∀ ⦃k args u i⦄, At k args u i hs → Candidate (subject e) u b := by
  cases aligned with
  | nil => exact ⟨_, .nil, .nil, by intros; contradiction⟩
  | cons head tail =>
    obtain ⟨cand, next⟩ := all .here
    obtain ⟨_, _, move, queues, other, after⟩ := next stopped avail head cand unique act step
    cases res.unique unique other
    obtain ⟨_, moves, rest, children⟩ := match_rest stopped avail unique act step res tail
      (fun _ _ _ _ p => all (.there p))
    refine ⟨_, .cons move moves, .cons queues rest, ?_⟩
    intro k args u i pos
    cases pos with
    | here => exact after
    | there p => exact children p
termination_by gs

variable [DecidableEq Label]

private theorem match_hidden (ordinary : Ordinary e) (src : subject e ≠ c.sender)
    (dst : subject e ≠ c.receiver)
    (shape : Shape R f false (.branch (.ready c) l sorts g gs))
    (valid : Valid (.branch (.ready c) l sorts g gs))
    (branches : ∀ ⦃k args u i⦄, At k args u i (.cons l sorts g gs) → Matches R f e u) :
    Matches R f e (.branch (.ready c) l sorts g gs) := by
  intro s t a stopped avail aligned actor unique act step
  cases aligned with
  | ready empty all =>
    cases all with
    | cons head tail =>
      obtain ⟨_, b, move, queues, res, after⟩ :=
        branches .here stopped avail head (actor.hidden src dst .here) unique act step
      obtain ⟨_, moves, rest, children⟩ := match_rest stopped avail unique act step res tail
        (fun _ _ _ _ p => ⟨actor.hidden src dst (.there p), branches (.there p)⟩)
      have moved := Move.ready src dst (All.cons move moves (l := l) (sorts := sorts))
      have next := shape.step (.action ordinary (subject_live stopped step) moved)
      obtain ⟨_, seen, _⟩ := next.visible (valid.move moved) (subject e)
      refine ⟨_, b, moved, .ready ?_ (.cons queues rest), res, Front.candidate (.hidden src dst ?_) seen⟩
      · intro alive
        rw [untouched_queue step ordinary src dst]
        exact empty alive
      · intro k args u i pos
        cases pos with
        | here => exact after
        | there p => exact children p

omit [DecidableEq Label] in
private theorem match_selected (ordinary : Ordinary e) (other : subject e ≠ c.receiver)
    (marked : Marked f c j (.cons l sorts g gs))
    (pos : At k args h j (.cons l sorts g gs)) (branch : Matches R f e h) :
    Matches R f e (.branch (.pending c j) l sorts g gs) := by
  intro s t a stopped avail aligned actor unique act step
  have active := subject_live stopped step
  have child := (candidate_pending other pos).mp actor
  cases aligned with
  | detect pick empty tail =>
    obtain ⟨_, _, eq⟩ := same_index pos pick
    subst h
    obtain ⟨_, _, move, queues, res, after⟩ := branch stopped avail tail child unique act step
    obtain ⟨_, _, lifted, index⟩ := lift_pending pick ordinary other (.action ordinary active move)
    have dead := (stopped _).mpr (marked _ pick)
    cases lifted with
    | failure => exact (ordinary _ rfl).elim
    | action _ _ moved =>
      exact ⟨_, _, moved, .detect index ((under_signal dead step ordinary other).trans empty) queues,
        res, (candidate_pending other index).mpr after⟩
  | data pick head tail =>
    obtain ⟨_, _, eq⟩ := same_index pos pick
    subst h
    obtain ⟨last, out, inner⟩ := under_head head step ordinary other
    have available : ∀ rest, Available (s.write (channel c) (some rest)) := by
      intro rest d
      by_cases eq : d = channel c
      · subst d; simp [Config.write, replaceAt, ← avail (channel c), head]
      · simpa [Config.write, replaceAt, eq] using avail d
    obtain ⟨_, _, move, queues, res, after⟩ := branch (s := s.write (channel c) (some _))
      stopped (available _) tail child unique act inner
    obtain ⟨_, _, lifted, index⟩ := lift_pending pick ordinary other (.action ordinary active move)
    cases lifted with
    | failure => exact (ordinary _ rfl).elim
    | action _ _ moved =>
      exact ⟨_, _, moved, .data index out queues, res, (candidate_pending other index).mpr after⟩

omit [DecidableEq Label] in
theorem Shape.child {p} (shape : Shape R f false (.branch p l sorts g gs))
    (pos : At k args h j (.cons l sorts g gs)) : Shape R f false h :=
  (MenuShape.atPos (gs := .cons l sorts g gs) shape.2 pos).2

theorem Exposure.matches (exposed : Exposure (subject e) g) (shape : Shape R f false g)
    (valid : Valid g) (ordinary : Ordinary e) : Matches R f e g := by
  induction exposed with
  | principal actor => exact match_principal actor shape
  | receiver actor => exact match_receiver actor
  | selected other pos _ ih =>
    exact match_selected ordinary other shape.marked pos
      (ih (shape.child pos) ((valid_offer.mp valid).2.selected pos))
  | hidden src dst _ ih =>
    exact match_hidden ordinary src dst shape valid fun _ _ _ _ pos =>
      ih pos (shape.child pos) ((valid_offer.mp valid).2.selected pos)
  | loop _ ih =>
    intro s t a stopped avail aligned actor unique act step
    cases aligned with
    | loop empty =>
      obtain ⟨_, _, move, next⟩ := ih shape.opened.relax valid.opened stopped avail
        (shape.opened.empty_queues empty) (actor.opened shape valid) unique act step
      exact ⟨_, _, .unfold move, next⟩

end Mpst.CrashStop.Async.Protocol.Committed
