import Mpst.Silent.Projection

namespace Mpst.Silent
open Scoped

variable {R L S : Type} {r : R} {g h : Protocol R L S} {x y : Endpoint R L S}
  {c : Channel R} {bs : Menu R L S} {a : Communication R L S}

/-- At the intended receiver a pending input from a different peer
    blocks the rendezvous. A pending output blocks it too. -/
theorem Front.receiver (t : Front a.receiver (Related a.receiver) g y)
    (hd : Head g c bs) (out : Outside a.sender c)
    (v : Visible .receive a.sender a.label a.payloads y z) :
    Outside a.receiver c ∧ ∀ {l s f}, Branches.Selects l s f bs →
      Front a.receiver (Related a.receiver) f y := by
  cases t with
  | absent _ quiet => exact (quiet v).elim
  | send e _ o => cases (o.only v).1
  | recv e _ o =>
    obtain ⟨rfl, _⟩ := e.unique hd
    exact (out.1 (o.only v).2.1).elim
  | skip e away _ next =>
    obtain ⟨rfl, rfl⟩ := e.unique hd
    exact ⟨away, next⟩

theorem enabled (tx : Front r (Related r) g x) (eq : r = a.sender)
    (ty : Front a.receiver (Related a.receiver) g y)
    (send : Visible .send a.receiver a.label a.payloads x u)
    (recv : Visible .receive a.sender a.label a.payloads y v) :
    ∃ h, Step a g h := by
  induction tx with
  | absent _ quiet => exact (quiet send).elim
  | send hd p o =>
    obtain ⟨_, q, sel⟩ := o.only send
    obtain ⟨_, pick⟩ := sel rfl
    exact ⟨_, .select hd (eq.symm.trans p) q pick⟩
  | recv _ _ o => cases (o.only send).1
  | skip hd out one _ ih =>
    subst r
    obtain ⟨l, s, f, e⟩ := one send
    subst_vars
    obtain ⟨away, next⟩ := ty.receiver hd out recv
    obtain ⟨_, step⟩ := ih .here (next .here) send
    exact ⟨_, .commute hd out away step⟩

/-- Readiness plus preservation for every matching successor. -/
def Respond (r : R) (h : Protocol R L S) (x : Endpoint R L S)
    (d : Direction) (p : R) (a : Communication R L S) :=
  (∃ y, Visible d p a.label a.payloads x y) ∧
    ∀ {y}, Visible d p a.label a.payloads x y → Related r h y

structure Effect (r : R) (a : Communication R L S) (h : Protocol R L S)
    (x : Endpoint R L S) : Prop where
  send : r = a.sender → Respond r h x .send a.receiver a
  recv : r = a.receiver → Respond r h x .receive a.sender a
  idle : r ≠ a.sender → r ≠ a.receiver → Related r h x

theorem idleEffect (p : r ≠ a.sender) (q : r ≠ a.receiver) (t : Related r h x) :
    Effect r a h x := ⟨fun e => (p e).elim, fun e => (q e).elim, fun _ _ => t⟩

theorem Related.wrap {l s} (t : Related r h x) (out : Outside r c) :
    Related r (wrap c l s h) x := by
  apply Front.close
  refine .skip (.branch .branch) out (fun _ => ⟨_, _, _, rfl⟩) ?_
  intro _ _ _ sel
  obtain ⟨_, _, rfl⟩ := singleton sel
  exact t.front

theorem Effect.wrap {l s} (t : Effect r a h x) (out : Outside r c) :
    Effect r a (wrap c l s h) x := by
  exact ⟨fun e => ⟨(t.send e).1, fun v => ((t.send e).2 v).wrap out⟩,
    fun e => ⟨(t.recv e).1, fun v => ((t.recv e).2 v).wrap out⟩,
    fun p q => (t.idle p q).wrap out⟩

theorem Offers.change {l s d p} (o : Offers (Related r) d p (.cons l s g .nil) x)
    (f : ∀ {z}, Related r g z → Related r h z) :
    Offers (Related r) d p (.cons l s h .nil) x := by
  constructor
  · intro _ _ _ sel
    obtain ⟨rfl, rfl, _⟩ := singleton sel
    exact o.ready .here
  · intro _ _ _ _ sel v
    obtain ⟨rfl, rfl, rfl⟩ := singleton sel
    exact f (o.follow .here v)
  · intro _ _ _ _ _ v
    obtain ⟨e, q, pick⟩ := o.only v
    refine ⟨e, q, fun send => ?_⟩
    obtain ⟨_, sel⟩ := pick send
    obtain ⟨rfl, rfl, _⟩ := singleton sel
    exact ⟨_, .here⟩

theorem Step.effect (step : Step a g h) (t : Related r g x) : Effect r a h x := by
  induction step generalizing x with
  | select hd p q sel =>
    cases t.front with
    | absent no quiet =>
      have st := Step.select hd p q sel
      exact idleEffect (fun e => no (st.occurs (.inl e))) (fun e => no (st.occurs (.inr e)))
        (Front.close (.absent (fun o => no (st.before o)) quiet))
    | send e eq o =>
      obtain ⟨rfl, rfl⟩ := e.unique hd
      have yes := eq.trans p.symm
      refine ⟨fun _ => ?_, fun bad => (a.distinct (yes.symm.trans bad)).elim,
        fun n => (n yes).elim⟩
      unfold Respond
      rw [q]
      exact ⟨o.ready sel, o.follow sel⟩
    | recv e eq o =>
      obtain ⟨rfl, rfl⟩ := e.unique hd
      have yes := eq.trans q.symm
      refine ⟨fun bad => (a.distinct (bad.symm.trans yes)).elim, fun _ => ?_,
        fun _ n => (n yes).elim⟩
      unfold Respond
      rw [p]
      exact ⟨o.ready sel, o.follow sel⟩
    | skip e out _ next =>
      obtain ⟨rfl, rfl⟩ := e.unique hd
      exact idleEffect (p ▸ out.1) (q ▸ out.2) (next sel).close
  | commute hd p q move ih =>
    cases t.front with
    | absent no quiet =>
      have st := Step.commute hd p q move
      exact idleEffect (fun e => no (st.occurs (.inl e))) (fun e => no (st.occurs (.inr e)))
        (Front.close (.absent (fun o => no (st.before o)) quiet))
    | send e eq o =>
      obtain ⟨rfl, rfl⟩ := e.unique hd
      have u := fun h => p.1 (Eq.trans (Eq.symm h) eq)
      have v := fun h => q.1 (Eq.trans (Eq.symm h) eq)
      exact idleEffect u v (Front.close (.send (.branch .branch) eq
        (o.change fun z => (ih z).idle u v)))
    | recv e eq o =>
      obtain ⟨rfl, rfl⟩ := e.unique hd
      have u := fun h => p.2 (Eq.trans (Eq.symm h) eq)
      have v := fun h => q.2 (Eq.trans (Eq.symm h) eq)
      exact idleEffect u v (Front.close (.recv (.branch .branch) eq
        (o.change fun z => (ih z).idle u v)))
    | skip e out _ next =>
      obtain ⟨rfl, rfl⟩ := e.unique hd
      exact (ih (next .here).close).wrap out

variable {m n : Network R L S}

theorem Associated.after (t : Associated g m) (step : Step a g h) (sync : Sync a m n) :
    Associated h n := by
  intro r
  by_cases p : r = a.sender
  · subst r; exact ((step.effect (t _)).send rfl).2 sync.send
  by_cases q : r = a.receiver
  · subst r; exact ((step.effect (t _)).recv rfl).2 sync.recv
  rw [sync.idle r p q]
  exact (step.effect (t r)).idle p q

theorem Associated.forward (t : Associated g m) (step : Step a g h) :
    ∃ n, Sync a m n ∧ Associated h n := by
  classical
  obtain ⟨u, send⟩ := ((step.effect (t _)).send rfl).1
  obtain ⟨v, recv⟩ := ((step.effect (t _)).recv rfl).1
  let n := fun r => if r = a.sender then u else if r = a.receiver then v else m r
  have sync : Sync a m n := by
    exact ⟨by simpa [n] using send, by simpa [n, Ne.symm a.distinct] using recv,
      fun r p q => by simp [n, p, q]⟩
  exact ⟨n, sync, t.after step sync⟩

theorem Associated.reverse (t : Associated g m) (sync : Sync a m n) :
    ∃ h, Step a g h ∧ Associated h n := by
  obtain ⟨_, step⟩ := enabled (t a.sender).front rfl (t a.receiver).front sync.send sync.recv
  exact ⟨_, step, t.after step sync⟩

def Bisimulation (B : Protocol R L S → Network R L S → Prop) : Prop :=
  ∀ ⦃g m⦄, B g m →
    (∀ ⦃a h⦄, Step a g h → ∃ n, Sync a m n ∧ B h n) ∧
    (∀ ⦃a n⦄, Sync a m n → ∃ h, Step a g h ∧ B h n)

theorem bisimulation : Bisimulation (Associated (R := R) (L := L) (S := S)) :=
  fun _ _ t => ⟨fun _ _ => t.forward, fun _ _ => t.reverse⟩

theorem operational_correspondence (t : ∀ r, Projects r g (m r)) :
    ∃ B, Bisimulation B ∧ B g m :=
  ⟨Associated, bisimulation, fun r => (t r).related⟩

theorem Associated.forward_run {trace} (t : Associated g m) (path : Run Step trace g h) :
    ∃ n, Run Sync trace m n ∧ Associated h n := by
  induction path generalizing m with
  | empty => exact ⟨_, .empty, t⟩
  | cons step _ ih =>
    obtain ⟨_, move, next⟩ := t.forward step
    obtain ⟨_, run, final⟩ := ih next
    exact ⟨_, .cons move run, final⟩

theorem Associated.reverse_run {trace} (t : Associated g m) (path : Run Sync trace m n) :
    ∃ h, Run Step trace g h ∧ Associated h n := by
  induction path generalizing g with
  | empty => exact ⟨_, .empty, t⟩
  | cons move _ ih =>
    obtain ⟨_, step, next⟩ := t.reverse move
    obtain ⟨_, run, final⟩ := ih next
    exact ⟨_, .cons step run, final⟩

end Mpst.Silent
