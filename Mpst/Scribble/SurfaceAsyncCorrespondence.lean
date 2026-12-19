import Mpst.Scribble.SurfaceAsyncMenu

namespace Mpst.Scribble.Surface.Async

open Scoped
open Scoped.Async (At StepAll StepAt)

variable {ρ : Type} {s t : Runtime ρ} {g h : Target ρ} {p : Channel ρ}
  {xs ys us vs : MenuOf ρ} {i : Nat} {l : String} {ps : List String} {e : Event ρ}

private def Forward (ev : Event ρ) (u v : Runtime ρ) : Prop :=
  ∀ {x}, Related u x → ∃ y, Scoped.Async.Step ev x y ∧ Related v y

/-- Retain the induction hypotheses while descending through an offer.
Only crossing a transfer or a paired binder needs a recursive simulation. -/
private inductive Checked : Event ρ → Runtime ρ → Runtime ρ → Prop where
  | send {a u} : Checked ⟨.send, a⟩ (ready a u) (pending a u)
  | receive {a u} : Checked ⟨.receive, a⟩ (pending a u) u
  | pass {ev : Event ρ} {a : ActionOf ρ} {u v} :
      ev.subject ≠ a.sender → ev.subject ≠ a.receiver → Forward ev u v →
      Checked ev (ready a u) (ready a v)
  | wait {ev : Event ρ} {a : ActionOf ρ} {u v} :
      ev.subject ≠ a.receiver → Forward ev u v → Checked ev (pending a u) (pending a v)
  | left {a : ActionOf ρ} {r u v q} : a.sender = q → Checked ⟨.send, a⟩ u v →
      Checked ⟨.send, a⟩ (choice q u r) v
  | right {a : ActionOf ρ} {r u v q} : a.sender = q → Checked ⟨.send, a⟩ r v →
      Checked ⟨.send, a⟩ (choice q u r) v
  | both {ev : Event ρ} {q u v r w} : ev.subject ≠ q → Checked ev u v → Checked ev r w →
      Checked ev (choice q u r) (choice q v w)
  | unfold {ev b v} : Checked ev b.unfold v → Forward ev b.unfold v → Checked ev (.mu b) v

private inductive Outcome (q : Channel ρ) (menu : MenuOf ρ) : Event ρ → Runtime ρ → Prop where
  | select {a : ActionOf ρ} {u x j} : Global.channel a = q →
      At a.label a.payloads x j menu → Related u x → Outcome q menu ⟨.send, a⟩ (pending a u)
  | pass {ev : Event ρ} {next v} : ev.subject ≠ q.sender → ev.subject ≠ q.receiver →
      StepAll ev menu next → Offer Related q v next → Outcome q menu ev v

private theorem Offer.advance (offer : Offer Related p s xs) (move : Checked e s t) :
    Outcome p xs e t := by
  induction offer generalizing e t with
  | one eq tail =>
    subst_vars
    cases move with
    | send => exact .select rfl .here tail
    | pass first second ih =>
      obtain ⟨_, step, rel⟩ := ih tail
      exact .pass first second (.cons step .nil) (.one rfl rel)
  | expand _ ih => cases move with | unfold smaller _ => exact ih smaller
  | join _ _ left right =>
    cases move with
    | left same smaller =>
      cases left smaller with
      | select eq found rel => exact .select eq (at_left found _) rel
      | pass other _ _ _ => exact (other same).elim
    | right same smaller =>
      cases right smaller with
      | select eq found rel => exact .select eq (at_right _ found) rel
      | pass other _ _ _ => exact (other same).elim
    | both other l r =>
      cases left l with
      | select eq _ _ => subst_vars; exact (other rfl).elim
      | pass first second moved a =>
        cases right r with
        | select eq _ _ => subst_vars; exact (other rfl).elim
        | pass _ _ moved' b => exact .pass first second (all_cat moved moved') (.join a b)

private theorem forward_view (v : View Related s g) (move : Checked e s t) :
    ∃ h, Scoped.Async.Step e g h ∧ Related t h := by
  induction v generalizing e t with
  | stop => cases move
  | paired rel =>
    cases move with
    | unfold _ ih =>
      obtain ⟨_, step, next⟩ := ih rel
      exact ⟨_, .unfold step, next⟩
  | expand _ ih => cases move with | unfold smaller _ => exact ih smaller
  | wrap _ ih =>
    obtain ⟨_, step, next⟩ := ih move
    exact ⟨_, .unfold step, next⟩
  | offer o =>
    cases o.advance move with
    | select eq found rel =>
      subst_vars
      cases found with
      | here => exact ⟨_, .sendHead, .close (.sent .here rel)⟩
      | there pos => exact ⟨_, .sendTail pos, .close (.sent (.there pos) rel)⟩
    | pass first second moved next =>
      cases moved with
      | cons head tail => exact ⟨_, .underReady first second head tail, .close (.offer next)⟩
  | sent found rel =>
    cases move with
    | receive =>
      cases found with
      | here => exact ⟨_, .receiveHead, rel⟩
      | there pos => exact ⟨_, .receiveTail pos, rel⟩
    | wait other ih =>
      obtain ⟨_, moved, next⟩ := ih rel
      cases found with
      | here => exact ⟨_, .underPendingHead other moved, .close (.sent .here next)⟩
      | there pos =>
        obtain ⟨_, advanced, selected⟩ := advance_at pos moved
        exact ⟨_, .underPendingTail other advanced, .close (.sent (.there selected) next)⟩

theorem Related.forward (rel : Related s g) (move : Step e s t) :
    ∃ h, Scoped.Async.Step e g h ∧ Related t h := by
  suffices Checked e s t from forward_view rel.view this
  clear rel
  induction move with
  | send => exact .send
  | receive => exact .receive
  | pass a b _ ih => exact .pass a b (fun rel => forward_view rel.view ih)
  | wait a _ ih => exact .wait a (fun rel => forward_view rel.view ih)
  | left eq _ ih => exact .left eq ih
  | right eq _ ih => exact .right eq ih
  | both other _ _ left right => exact .both other left right
  | unfold _ ih => exact .unfold ih (fun rel => forward_view rel.view ih)

private def Back (ev : Event ρ) (x y : Target ρ) : Prop :=
  ∀ {u}, Related u x → ∃ v, Step ev u v ∧ Related v y

private theorem same_action {a b : ActionOf ρ} (channel : Global.channel a = Global.channel b)
    (label : a.label = b.label) (sorts : a.payloads = b.payloads) : a = b := by
  cases a; cases b; cases channel; cases label; cases sorts; rfl

private theorem singleton_index {k qs x} (pos : At l ps g i (.cons k qs x .nil)) : i = 0 := by
  cases pos with
  | here => rfl
  | there tail => cases tail

private theorem Offer.select {a : ActionOf ρ} (o : Offer Related p s xs)
    (eq : Global.channel a = p) (found : At a.label a.payloads g i xs) :
    ∃ u, Step ⟨.send, a⟩ s (pending a u) ∧ Related u g := by
  induction o generalizing i with
  | one same rel =>
    obtain rfl := singleton_index found
    obtain ⟨label, sorts, rfl⟩ := At.unique found .here
    cases same_action (eq.trans same.symm) label sorts
    exact ⟨_, .send, rel⟩
  | expand _ ih =>
    obtain ⟨_, moved, next⟩ := ih eq found
    exact ⟨_, .unfold moved, next⟩
  | join _ _ left right =>
    rcases at_split found with pos | ⟨_, _, pos⟩
    · obtain ⟨_, moved, next⟩ := left eq pos
      exact ⟨_, .left (congrArg Channel.sender eq) moved, next⟩
    · obtain ⟨_, moved, next⟩ := right eq pos
      exact ⟨_, .right (congrArg Channel.sender eq) moved, next⟩

private theorem Offer.pass (o : Offer Related p s xs) (first : e.subject ≠ p.sender)
    (second : e.subject ≠ p.receiver) (moves : Across (Back e) xs ys) :
    ∃ t, Step e s t ∧ Offer Related p t ys := by
  induction o generalizing ys with
  | one eq rel =>
    subst_vars
    cases moves with
    | cons head tail =>
      cases tail
      obtain ⟨_, moved, next⟩ := head rel
      exact ⟨_, .pass first second moved, .one rfl next⟩
  | expand _ ih =>
    obtain ⟨_, moved, next⟩ := ih first second moves
    exact ⟨_, .unfold moved, next⟩
  | join _ _ left right =>
    obtain ⟨_, _, rfl, a, b⟩ := moves.split
    obtain ⟨_, moved, next⟩ := left first second a
    obtain ⟨_, moved', next'⟩ := right first second b
    exact ⟨_, .both first moved moved', .join next next'⟩

private inductive Inspected : Event ρ → Target ρ → Target ρ → Prop where
  | send {q : Channel ρ} {a : ActionOf ρ} {k qs x rest j y} :
      Global.channel a = q → At a.label a.payloads y j (.cons k qs x rest) →
      Inspected ⟨.send, a⟩ (.branch (.ready q) k qs x rest) (.branch (.pending q j) k qs x rest)
  | receive {q : Channel ρ} {a : ActionOf ρ} {k qs x rest j y} :
      Global.channel a = q → At a.label a.payloads y j (.cons k qs x rest) →
      Inspected ⟨.receive, a⟩ (.branch (.pending q j) k qs x rest) y
  | unfold {ev b y} : Back ev b.unfold y → Inspected ev (.mu b) y
  | pass {ev : Event ρ} {q : Channel ρ} {k qs x rest y more} :
      ev.subject ≠ q.sender → ev.subject ≠ q.receiver →
      Across (Back ev) (.cons k qs x rest) (.cons k qs y more) →
      Inspected ev (.branch (.ready q) k qs x rest) (.branch (.ready q) k qs y more)
  | wait {ev : Event ρ} {q : Channel ρ} {k qs x rest j y more} :
      ev.subject ≠ q.receiver → AtMove (Back ev) j (.cons k qs x rest) (.cons k qs y more) →
      Inspected ev (.branch (.pending q j) k qs x rest) (.branch (.pending q j) k qs y more)

private theorem backward_view (v : View Related s g) (move : Inspected e g h) :
    ∃ t, Step e s t ∧ Related t h := by
  induction v generalizing e h with
  | stop => cases move
  | paired rel =>
    cases move with
    | unfold ih =>
      obtain ⟨_, moved, next⟩ := ih rel
      exact ⟨_, .unfold moved, next⟩
  | expand _ ih =>
    obtain ⟨_, moved, next⟩ := ih move
    exact ⟨_, .unfold moved, next⟩
  | wrap inner _ => cases move with | unfold ih => exact ih (.close inner)
  | offer o =>
    cases move with
    | send eq found =>
      obtain ⟨_, moved, next⟩ := o.select eq found
      subst_vars
      exact ⟨_, moved, .close (.sent found next)⟩
    | pass first second moves =>
      obtain ⟨_, moved, next⟩ := o.pass first second moves
      exact ⟨_, moved, .close (.offer next)⟩
  | sent pos rel =>
    cases move with
    | receive eq found =>
      obtain ⟨label, sorts, rfl⟩ := At.unique found pos
      cases same_action eq label sorts
      exact ⟨_, .receive, rel⟩
    | wait other moveAt =>
      obtain ⟨_, ih, selected⟩ := moveAt pos
      obtain ⟨_, moved, next⟩ := ih rel
      exact ⟨_, .wait other moved, .close (.sent selected next)⟩

private theorem reflectStep (move : Inspected e g h) : Back e g h :=
  fun rel => backward_view rel.view move

theorem Related.backward (rel : Related s g) (move : Scoped.Async.Step e g h) :
    ∃ t, Step e s t ∧ Related t h := by
  suffices Back e g h from this rel
  refine Scoped.Async.Step.rec (motive_1 := fun ev x y _ => Back ev x y)
    (motive_2 := fun ev x y _ => Across (Back ev) x y)
    (motive_3 := fun ev j x y _ => AtMove (Back ev) j x y)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ move
  · exact fun {_ _ _} => reflectStep (.send rfl .here)
  · exact fun {_ _ _ _ _ _ _} pos => reflectStep (.send rfl (.there pos))
  · exact fun {_ _ _} => reflectStep (.receive rfl .here)
  · exact fun {_ _ _ _ _ _ _} pos => reflectStep (.receive rfl (.there pos))
  · exact fun {_ _ _} _ ih => reflectStep (.unfold ih)
  · exact fun {_ _ _ _ _ _ _ _} a b _ _ first tail => reflectStep (.pass a b (.cons first tail))
  · intro _ _ _ _ _ _ _ other _ ih
    apply reflectStep
    refine .wait other ?_
    intro _ _ _ found
    cases found
    exact ⟨_, ih, .here⟩
  · intro _ _ _ _ _ _ _ _ other _ ih
    apply reflectStep
    refine .wait other ?_
    intro _ _ _ found
    cases found with
    | there pos =>
      obtain ⟨_, back, next⟩ := ih pos
      exact ⟨_, back, .there next⟩
  · exact fun {_} => .nil
  · exact fun {_ _ _ _ _ _ _} _ _ first tail => .cons first tail
  · intro _ _ _ _ _ _ _ ih _ _ _ found
    cases found
    exact ⟨_, ih, .here⟩
  · intro _ _ _ _ _ _ _ _ ih _ _ _ found
    cases found with
    | there pos =>
      obtain ⟨_, back, next⟩ := ih pos
      exact ⟨_, back, .there next⟩

theorem Related.run_forward {trace} (rel : Related s g) (run : Run Step trace s t) :
    ∃ h, Run Scoped.Async.Step trace g h ∧ Related t h := by
  induction run generalizing g with
  | empty => exact ⟨_, .empty, rel⟩
  | cons move _ ih =>
    obtain ⟨_, moved, next⟩ := rel.forward move
    obtain ⟨_, rest, final⟩ := ih next
    exact ⟨_, .cons moved rest, final⟩

theorem Related.run_backward {trace} (rel : Related s g) (run : Run Scoped.Async.Step trace g h) :
    ∃ t, Run Step trace s t ∧ Related t h := by
  induction run generalizing s with
  | empty => exact ⟨_, .empty, rel⟩
  | cons move _ ih =>
    obtain ⟨_, moved, next⟩ := rel.backward move
    obtain ⟨_, rest, final⟩ := ih next
    exact ⟨_, .cons moved rest, final⟩

end Mpst.Scribble.Surface.Async

namespace Mpst.Scribble

theorem Translation.async_traces_iff {ρ : Type} {s : Surface.SourceOf ρ 0} {g : GlobalOf ρ 0}
    (rel : Translation s g) (events : List (Surface.Async.Event ρ)) :
    Surface.Async.Traces s events ↔ Scoped.Async.Traces g events := by
  have related := Surface.Async.Related.seed rel
  constructor
  · rintro ⟨_, run⟩
    obtain ⟨_, path, _⟩ := related.run_forward run
    exact ⟨_, path⟩
  · rintro ⟨_, run⟩
    obtain ⟨_, path, _⟩ := related.run_backward run
    exact ⟨_, path⟩

/-- Observable prefixes of a resolved protocol, before choice normalisation.
For documents with calls, use the declaration returned by call expansion. -/
def Protocol.AsyncTraces (p : Protocol) (events : List (Surface.Async.Event String)) : Prop :=
  ∃ r, resolveProtocol p = .ok r ∧ Surface.Async.Traces r.source events

theorem lowerProtocol_surface_async_trace_iff {protocol : Protocol} {lowered : LoweredProtocol}
    (success : lowerProtocol protocol = .ok lowered) (events : List (Surface.Async.Event String)) :
    protocol.AsyncTraces events ↔ Scoped.Async.Traces lowered.type events := by
  obtain ⟨_, found, related⟩ := lowerProtocol_translates success
  rw [← related.async_traces_iff]
  simp [Protocol.AsyncTraces, found]

end Mpst.Scribble
