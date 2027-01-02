import Mpst.CrashStop.Async.Core.Runtime
import Mpst.CrashStop.Async.Safety.Definition
import Mpst.Process.Sync.Safety

namespace Mpst.CrashStop.Async

variable {n : Nat} {Label SortName : Type} {R : Fin n → Prop}
  {s t x y : Config n Label SortName} {c : Cfsm.Channel n}

local notation "L" => Local n Label SortName

/-- Structural session subtyping, with explicit left unfolding for S-µ. -/
inductive Below : L → L → Prop where
  | base : Process.Sync.Refines a b → Below a b
  | unfold : Below (.mu body) b → Below (Scoped.Term.unfold body) b

variable {a b u : Local n Label SortName} {r : Fin n} {l : Option Label} {args : List SortName}

theorem Below.send (h : Below a b) (out : Scoped.Local.Step .send r l args a u) :
    ∃ v, Scoped.Local.Step .send r l args b v ∧ Below u v := by
  induction h with
  | base rel =>
    obtain ⟨_, move, next⟩ := rel.send out
    exact ⟨_, move, .base next⟩
  | unfold _ ih => exact ih (.unfold out)

theorem Below.input (h : Below a b) (inp : Scoped.Local.Step .receive r l args b u) :
    ∃ v, Scoped.Local.Step .receive r l args a v ∧ Below v u := by
  induction h with
  | base rel =>
    obtain ⟨_, move, next⟩ := rel.receive inp
    exact ⟨_, move, .base next⟩
  | unfold _ ih =>
    obtain ⟨_, move, next⟩ := ih inp
    cases move with | unfold step => exact ⟨_, step, next⟩

theorem Below.ready (h : Below a b) (inp : Scoped.Local.Step .receive r l args a u) :
    Scoped.Local.Ready b .receive r := by
  induction h with
  | base rel => exact rel.ready.mp ⟨_, _, _, inp⟩
  | unfold _ ih => exact ih (.unfold inp)

theorem Below.matching (h : Below a b) (inp : Scoped.Local.Step .receive r l args a u)
    (can : ∃ v, Scoped.Local.Step .receive r l args b v) :
    ∃ v, Scoped.Local.Step .receive r l args b v ∧ Below u v := by
  induction h with
  | base rel =>
    obtain ⟨_, move, next⟩ := rel.match_receive inp can
    exact ⟨_, move, .base next⟩
  | unfold _ ih => exact ih (.unfold inp) can

theorem Below.ended (h : Below a b) (done : Scoped.Local.Exposes b .end) :
    Scoped.Local.Exposes a .end := by
  induction h with
  | base rel =>
    rcases rel with rfl | ⟨sub, _⟩
    · exact done
    · exact sub.exposes_end done
  | unfold _ ih => cases ih done with | unfold e => exact e

structure Refines (s x : Config n Label SortName) : Prop where
  endpoints : ∀ i, Option.Rel Below (s.endpoint i) (x.endpoint i)
  queues : s.queue = x.queue

namespace Refines

theorem live (h : Refines s x) (eq : s.endpoint r = some a) :
    ∃ b, x.endpoint r = some b ∧ Below a b := by
  have rel := h.endpoints r
  rw [eq] at rel
  generalize x.endpoint r = v at *
  cases rel with | some sub => exact ⟨_, rfl, sub⟩

theorem dead (h : Refines s x) (eq : s.endpoint r = none) : x.endpoint r = none := by
  have rel := h.endpoints r
  rw [eq] at rel
  generalize x.endpoint r = v at *
  cases rel; rfl

theorem advance (h : Refines s x) (r : Fin n) (sub : Below a b) :
    Refines (s.advance r a) (x.advance r b) := by
  refine ⟨?_, h.queues⟩
  intro i
  by_cases eq : i = r
  · simpa [Config.advance, replaceAt, eq] using sub
  · simpa [Config.advance, replaceAt, eq] using h.endpoints i

theorem write (h : Refines s x) (c : Cfsm.Channel n) (q) :
    Refines (s.write c q) (x.write c q) :=
  ⟨h.endpoints, by simp [Config.write, h.queues]⟩

theorem fail (h : Refines s x) (r : Fin n) : Refines (s.fail r) (x.fail r) := by
  refine ⟨?_, by simp [Config.fail, h.queues]⟩
  intro i
  by_cases eq : i = r
  · simp [Config.fail, replaceAt, eq]
  · simpa [Config.fail, replaceAt, eq] using h.endpoints i

theorem waiting (h : Refines s x) (wait : Waiting s c) : Waiting x c := by
  obtain ⟨_, _, _, _, eq, inp⟩ := wait
  obtain ⟨_, live, sub⟩ := h.live eq
  obtain ⟨_, _, _, enabled⟩ := sub.ready inp
  exact ⟨_, _, _, _, live, enabled⟩

theorem simulate {e} (h : Refines s x) (safe : Safe R x) (step : Step R e s t) :
    ∃ y, Step R e x y ∧ Refines t y := by
  cases step with
  | send live out =>
    obtain ⟨_, eq, sub⟩ := h.live live
    obtain ⟨_, move, next⟩ := sub.send out
    rw [h.queues]
    exact ⟨_, .send eq move, (h.advance _ next).write _ _⟩
  | recv live head inp =>
    obtain ⟨_, eq, sub⟩ := h.live live
    rw [h.queues] at head
    obtain ⟨_, can⟩ := safe_property.head safe (h.waiting ⟨_, _, _, _, live, inp⟩) head
    cases can with
    | recv other _ accept =>
      rw [eq, Option.some.injEq] at other
      subst_vars
      obtain ⟨_, move, next⟩ := sub.matching inp ⟨_, accept⟩
      exact ⟨_, .recv eq head move, (h.advance _ next).write _ _⟩
  | crash unrel live active =>
    obtain ⟨_, eq, sub⟩ := h.live live
    exact ⟨_, .crash unrel eq (fun done => active (sub.ended done)), h.fail _⟩
  | detect dead live empty inp =>
    obtain ⟨_, eq, sub⟩ := h.live live
    rw [h.queues] at empty
    obtain ⟨_, can⟩ := safe_property.recover safe (h.waiting ⟨_, _, _, _, live, inp⟩) (h.dead dead) empty
    cases can with
    | detect _ other _ accept =>
      rw [eq, Option.some.injEq] at other
      subst_vars
      obtain ⟨_, move, next⟩ := sub.matching inp ⟨_, accept⟩
      exact ⟨_, .detect (h.dead dead) eq empty move, h.advance _ next⟩

theorem unfold_endpoint {body} (sub : Refines s x) (mu : s.endpoint r = some (.mu body)) :
    Refines (s.advance r (Scoped.Term.unfold body)) x := by
  obtain ⟨_, eq, rel⟩ := sub.live mu
  refine ⟨?_, sub.queues⟩
  intro j
  by_cases same : j = r
  · simp [Config.advance, replaceAt, same, eq]
    exact .unfold rel
  · simpa [Config.advance, replaceAt, same] using sub.endpoints j

theorem safe (h : Refines s x) (ok : Safe R x) : Safe R s := by
  let φ := fun z : Config n Label SortName => ∃ y, Refines z y ∧ Safe R y
  refine ⟨φ, ?_, x, h, ok⟩
  constructor
  · rintro z d m rest ⟨y, sub, valid⟩ wait head
    have ready := sub.waiting wait
    obtain ⟨a, _, _, _, live, _⟩ := wait
    obtain ⟨_, eq, rel⟩ := sub.live live
    obtain ⟨_, step⟩ := safe_property.head valid ready (sub.queues ▸ head : y.queue d = some (m :: rest))
    cases step with
    | recv other _ accept =>
      rw [eq, Option.some.injEq] at other
      subst_vars
      obtain ⟨_, inp, _⟩ := rel.input accept
      exact ⟨_, .recv live head inp⟩
  · rintro z d ⟨y, sub, valid⟩ wait dead empty
    have ready := sub.waiting wait
    obtain ⟨a, _, _, _, live, _⟩ := wait
    obtain ⟨_, eq, rel⟩ := sub.live live
    obtain ⟨_, step⟩ := safe_property.recover valid ready (sub.dead dead) (by rw [← sub.queues, empty])
    cases step with
    | detect _ other _ accept =>
      rw [eq, Option.some.injEq] at other
      subst_vars
      obtain ⟨_, inp, _⟩ := rel.input accept
      exact ⟨_, .detect dead live empty inp⟩
  · rintro z i body ⟨y, sub, valid⟩ mu
    exact ⟨y, sub.unfold_endpoint mu, valid⟩
  · rintro z e u ⟨y, sub, valid⟩ step
    obtain ⟨_, move, next⟩ := sub.simulate valid step
    exact ⟨_, next, safe_property.closed valid move⟩

theorem runs {trace} (h : Refines s x) (ok : Safe R x) (run : Run (Step R) trace s t) :
    ∃ y, Run (Step R) trace x y ∧ Refines t y := by
  induction run generalizing x with
  | empty => exact ⟨_, .empty, h⟩
  | cons head _ ih =>
    obtain ⟨_, move, next⟩ := h.simulate ok head
    obtain ⟨_, tail, final⟩ := ih next (safe_property.closed ok move)
    exact ⟨_, .cons move tail, final⟩

end Refines

namespace Protocol

abbrev Buffers (n : Nat) (Label SortName : Type) := Cfsm.Channel n → Queue Label SortName

def EmptyLive (f : Failed n) (q : Buffers n Label SortName) :=
  ∀ d, f d.receiver = false → q d = some []

/- Definition 10 A4. All continuations see the same residual queues. -/
mutual
  inductive Aligned (f : Failed n) :
      Buffers n Label SortName → Runtime n Label SortName 0 → Prop where
    | done : EmptyLive f q → Aligned f q .end
    | loop : EmptyLive f q → Aligned f q (.mu body)
    | ready {c : Scoped.Channel (Fin n)} :
        (f c.receiver = false → q (channel c) = some []) →
        AlignedAll f q (.cons firstLabel sorts g gs) → Aligned f q (.branch (.ready c) firstLabel sorts g gs)
    | detect {c : Scoped.Channel (Fin n)} :
        Scoped.Async.At none [] next j (.cons firstLabel sorts g gs) →
        q (channel c) = some [] → AlignedAll f q (.cons firstLabel sorts g gs) →
        Aligned f q (.branch (.pending c j) firstLabel sorts g gs)
    | data {c : Scoped.Channel (Fin n)} :
        Scoped.Async.At (some label) payloads next j (.cons firstLabel sorts g gs) →
        q (channel c) = some ((label, payloads) :: rest) →
        AlignedAll f (replaceAt q (channel c) (some rest)) (.cons firstLabel sorts g gs) →
        Aligned f q (.branch (.pending c j) firstLabel sorts g gs)

  inductive AlignedAll (f : Failed n) :
      Buffers n Label SortName → Menu n Label SortName 0 → Prop where
    | nil : AlignedAll f q .nil
    | cons : Aligned f q g → AlignedAll f q gs → AlignedAll f q (.cons firstLabel sorts g gs)
end

variable [DecidableEq Label] [DecidableEq SortName]

structure Exact (f : Failed n) (g : Runtime n Label SortName 0) (x : Config n Label SortName) : Prop where
  stopped : ∀ r, x.endpoint r = none ↔ f r = true
  projection : ∀ r, f r = false → projectAt r g = x.endpoint r
  available : Available x
  aligned : Aligned f x.queue g

def Associated (f : Failed n) (g : Runtime n Label SortName 0) (s : Config n Label SortName) :=
  ∃ x, Exact f g x ∧ Refines s x

theorem Associated.safe {f : Failed n} {g : Runtime n Label SortName 0}
    (h : Associated f g s) (base : ∀ x, Exact f g x → Safe R x) : Safe R s := by
  obtain ⟨x, exactProj, sub⟩ := h
  exact sub.safe (base x exactProj)

end Protocol
end Mpst.CrashStop.Async
