import Mpst.Connection.Fork

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} {k : Capacity}
  {ls : Fin n → Local n L 0} {tr : List (Event n L)}

theorem route_expose {w} : Route (expose g) w ↔ Route g w := by
  cases g with
  | mu t =>
    refine ⟨Route.unfold, ?_⟩
    intro p; cases p with
    | stop => exact .stop
    | unfold h => exact h
  | _ => rfl

abbrev Cut (n : Nat) (L : Type) := Global n L 0 → Family n L → Prop

def mass (d : Demand n L) := ((List.finRange n).map fun r => (d r).length).sum

theorem mass_drop (a : Interaction n L) (d : Demand n L) :
    mass (rest a d) ≤ mass d ∧
    ∀ r, (a.port r).isSome → d r ≠ [] → mass (rest a d) < mass d := by
  suffices ∀ rs : List (Fin n),
      let weight := fun (v : Demand n L) => (rs.map fun r => (v r).length).sum
      weight (rest a d) ≤ weight d ∧
        ∀ r ∈ rs, (a.port r).isSome → d r ≠ [] → weight (rest a d) < weight d by
    have h := this (List.finRange n)
    exact ⟨h.1, fun r => h.2 r (List.mem_finRange r)⟩
  intro rs
  induction rs with
  | nil => simp
  | cons i rs ih =>
    simp only [List.map_cons, List.sum_cons, List.mem_cons] at *
    obtain ⟨le, lt⟩ := ih
    have small : (rest a d i).length ≤ (d i).length := by
      unfold rest; split <;> simp
    refine ⟨Nat.add_le_add small le, ?_⟩
    intro r pos somePort active
    rcases pos with rfl | mem
    · have e : rest a d r = (d r).tail := by simp [rest, somePort]
      rw [e]
      have : (d r).length > 0 := List.length_pos_iff.mpr active
      simp only [List.length_tail] at this ⊢; omega
    · exact Nat.add_lt_add_of_le_of_lt small (lt r mem somePort active)

/-- A guide need only reach one role with an outstanding observation.
    It need not realise the observation, nor visit all participants. -/
def Guide (g : Global n L 0) (d : Demand n L) (k : Nat) :=
  ∃ w, Route g w ∧ w.length ≤ k ∧ ∃ a ∈ w, ∃ r, (a.port r).isSome ∧ d r ≠ []

def Supported (g : Global n L 0) (x : Family n L) :=
  ∀ r, x r = .end ∨ Visits r g

def Limit (seen : Bool) (k : Nat) :=
  if seen then k else k+1

def Budget (m k : Nat) (seen : Bool) (g : Global n L 0) (d : Demand n L) :=
  mass d < m ∨ mass d = m ∧ Guide g d (Limit seen k)

theorem Budget.next {m k seen} {d : Demand n L} {a : Interaction n L}
    (h : Budget m k seen (single a g) d) : Budget m k true g (rest a d) := by
  obtain ⟨le, lt⟩ := mass_drop a d
  rcases h with small | ⟨eq, w, path, size, b, mem, r, port, ne⟩
  · exact .inl (Nat.lt_of_le_of_lt le small)
  by_cases drop : mass (rest a d) < m
  · exact .inl drop
  have same : rest a d = d := by
    funext i
    unfold rest
    split
    · rename_i yes
      have nil : d i = [] := Classical.byContradiction fun active => drop (eq ▸ lt i yes active)
      simp [nil]
    · rfl
  rw [same]
  cases path with
  | stop => simp at mem
  | @choose _ _ _ _ _ _ _ sel more =>
    cases sel with
    | there h => cases h
    | here =>
      rcases List.mem_cons.mp mem with rfl | pos
      · exact False.elim (drop (eq ▸ lt r port ne))
      refine .inr ⟨eq, _, more, ?_, b, pos, r, port, ne⟩
      simp only [List.length_cons, Limit] at size ⊢
      simp at * <;> split at size <;> omega

theorem Budget.split {m k seen} {d : Demand n L} {a b : Interaction n L} {u v}
    (h : Budget m k seen (binary a u b v) d) :
    Budget m k seen (single a u) d ∨ Budget m k seen (single b v) d := by
  rcases h with small | ⟨eq, w, path, rest⟩
  · exact .inl (.inl small)
  rcases fork_route.mp path with p | p
  · exact .inl (.inr ⟨eq, w, p, rest⟩)
  · exact .inr (.inr ⟨eq, w, p, rest⟩)

theorem Budget.redirect {m k seen} {d : Demand n L} {a : Interaction n L} {u s}
    (h : Budget m k seen g d) (port : (a.port s).isSome) (active : d s ≠ []) :
    Budget m k seen (single a u) d := by
  rcases h with small | ⟨eq, w, _, size, b, mem, _⟩
  · exact .inl small
  exact .inr ⟨eq, [a], .choose .here .stop, Nat.le_trans (List.length_pos_of_mem mem) size,
    a, by simp, s, port, active⟩

variable [DecidableEq L]
/-- A skipped arm may retain the recursive control whose unfolding
    exposes exactly the exit menu. -/
def joins (u v t : Local n L 0) : Bool :=
  decide (join? u v = some t) || decide (expose u = expose t ∧ expose v = expose t)

theorem joins_reads {u v t : Local n L 0} {r : Fin n} {tr : Demand n L}
    (ok : joins u v t) : Reads t r tr ↔ Reads u r tr ∨ Reads v r tr := by
  simp only [joins, Bool.or_eq_true, decide_eq_true_eq] at ok
  rcases ok with joined | ⟨l, h⟩
  · exact join_reads joined
  rw [← read_expose (t := u), ← read_expose (t := v), l, h, read_expose, or_self]

/-- A finite derivation between recursive calls. The flag records whether
    at least one global prefix has been crossed since the last cut. -/
inductive Layer (R : Cut n L) : Bool → Cut n L where
  | done {seen src x} : Fragment src x → Layer R seen src x
  | returnTo {seen src x} : seen = true → Supported src x → R src x → Layer R seen src x
  | align {seen src x y} :
      (∀ r, expose (x r) = expose (y r)) → Layer R seen src y → Layer R seen src x
  | openHead {seen src x} :
      Layer R seen (expose src) (fun r => expose (x r)) → Layer R seen src x
  | prefix {seen src x} (a : Interaction n L) :
      Layer R true src x → Layer R seen (single a src) (prepend a x)
  | fork {seen} {a b : Interaction n L} {u v} {x y z : Family n L} (s : Fin n) :
      Layer R seen (single a u) x → Layer R seen (single b v) y →
      (∀ r, joins (x r) (y r) (z r)) →
      (∀ r, informed s x y r ∧ informed s y x r) →
      (a.port s).isSome → (b.port s).isSome → Layer R seen (binary a u b v) z

variable {R : Cut n L}

def Realised (g : Global n L 0) (d : Demand n L) := ∃ w, Route g w ∧ Fits d w

/-- When the chooser has no observation, follow the guide. Otherwise
    the chooser's first action consumes demand on whichever arm it selects. -/
theorem Layer.backward {m k seen} (layer : Layer R seen g ls)
    (back : ∀ {src x}, R src x → Supported src x → ∀ d, Consistent d →
      (mass d < m ∨ mass d = m ∧ Guide src d k) → (∀ r, Reads (x r) r d) → Realised src d)
    {d} (co : Consistent d) (budget : Budget m k seen g d) (reads : ∀ r, Reads (ls r) r d) :
    Realised g d := by
  induction layer generalizing d with
  | done h => exact (h.exactness _ co).mpr reads
  | returnTo guard support h =>
    exact back h support d co (by simpa [Budget, Limit, guard] using budget) reads
  | align eq _ ih =>
    apply ih co budget
    intro r
    apply read_expose.mp
    rw [← eq r]
    exact read_expose.mpr (reads r)
  | openHead _ ih =>
    obtain ⟨w, path, ok⟩ := ih co (by simpa [Budget, Guide, route_expose] using budget)
      (fun r => read_expose.mpr (reads r))
    exact ⟨w, route_expose.mp path, ok⟩
  | «prefix» a _ ih =>
    obtain ⟨good, more⟩ := prepend_reads.mp reads
    obtain ⟨_, path, fits⟩ := ih (co.rest good) budget.next more
    exact ⟨_, .choose .here path, fits_cons.mpr ⟨good, fits⟩⟩
  | fork s _ _ joined tags pa pb left right =>
    have options (r) := (joins_reads (r := r) (tr := d) (joined r)).mp (reads r)
    have pick := budget.split
    by_cases active : d s = []
    · rcases pick with l | h
      · obtain ⟨w, p, ok⟩ := left co l (choose_arm co (fun r => (tags r).1) options
          (by unfold Reads; rw [active]; exact ⟨_, .empty⟩))
        exact ⟨w, fork_route.mpr (.inl p), ok⟩
      · obtain ⟨w, p, ok⟩ := right co h (choose_arm co (fun r => (tags r).2)
          (fun r => (options r).symm) (by unfold Reads; rw [active]; exact ⟨_, .empty⟩))
        exact ⟨w, fork_route.mpr (.inr p), ok⟩
    rcases options s with l | h
    · obtain ⟨w, p, ok⟩ := left co (budget.redirect pa active) (choose_arm co (fun r => (tags r).1) options l)
      exact ⟨w, fork_route.mpr (.inl p), ok⟩
    · obtain ⟨w, p, ok⟩ := right co (budget.redirect pb active) (choose_arm co (fun r => (tags r).2)
        (fun r => (options r).symm) h)
      exact ⟨w, fork_route.mpr (.inr p), ok⟩

/-- A finite global path gets shorter at each prefix, regardless of
    whether its interaction has yet been observed locally. -/
theorem Layer.forward {m seen} (layer : Layer R seen g ls)
    (back : ∀ {src x}, R src x → ∀ d, Consistent d → ∀ w, w.length < m →
      Route src w → Fits d w → ∀ r, Reads (x r) r d)
    {d w} (co : Consistent d) (path : Route g w) (fits : Fits d w)
    (size : w.length ≤ m) (used : seen → w.length < m) :
    ∀ r, Reads (ls r) r d := by
  induction layer generalizing d w with
  | done h => exact (h.exactness _ co).mp ⟨_, path, fits⟩
  | returnTo guard _ h =>
    exact back h d co w (used guard) path fits
  | align eq _ ih =>
    intro r
    apply read_expose.mp
    rw [eq r]
    exact read_expose.mpr (ih co path fits size used r)
  | openHead _ ih =>
    exact fun r => read_expose.mp (ih co (route_expose.mpr path) fits size used r)
  | «prefix» a _ ih =>
    cases path with
    | stop => exact blank fits _
    | choose sel path =>
      cases sel with
      | there h => cases h
      | here =>
        obtain ⟨good, more⟩ := fits_cons.mp fits
        simp only [List.length_cons] at size
        exact prepend_reads.mpr ⟨good, ih (co.rest good) path more (by omega) (by intros; omega)⟩
  | fork _ _ _ joined _ _ _ left right =>
    intro r
    apply (joins_reads (r := r) (tr := d) (joined r)).mpr
    rcases fork_route.mp path with p | p
    · exact .inl (left co p fits size used r)
    · exact .inr (right co p fits size used r)

def Closed (R : Cut n L) := ∀ ⦃src x⦄, R src x → Layer R false src x

/-- Forward induction counts global steps. Backward induction first counts
    outstanding ports, then the distance to a participant with a pending port.
    A fresh guide is needed only after the first measure strictly decreases. -/
theorem Closed.exactness (closed : Closed R) (root : R g ls) : Exact g ls := by
  intro d co
  constructor
  · rintro ⟨w, path, fits⟩
    suffices ∀ m : Nat, ∀ {src x}, R src x → ∀ d, Consistent d → ∀ w : List (Interaction n L),
        w.length = m → Route src w → Fits d w → ∀ r, Reads (x r) r d from
      this w.length root d co w rfl path fits
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro src x node d ok w size path fits
      exact (closed node).forward (m := m)
        (fun {_ _} h d valid w less => ih w.length less h d valid w rfl)
        ok path fits (Nat.le_of_eq size) (by simp)
  · intro reads
    suffices ∀ m k : Nat, ∀ {src x}, R src x → ∀ d, Consistent d →
        Budget m k false src d → (∀ r, Reads (x r) r d) → Realised src d from
      this (mass d + 1) 0 root d co (.inl (Nat.lt_succ_self _)) reads
    intro m
    induction m using Nat.strongRecOn with
    | ind m smaller =>
      intro k
      induction k using Nat.strongRecOn with
      | ind k shorter =>
        intro src x node d ok credit run
        refine (closed node).backward ?_ ok credit run
        intro t y loop supported e valid bound accepted
        rcases bound with less | ⟨eq, w, path, size, hit⟩
        · by_cases empty : ∀ r, e r = []
          · exact ⟨[], .stop, fun r => by simp [empty r]⟩
          obtain ⟨r, ne⟩ := Classical.not_forall.mp empty
          rcases supported r with done | ⟨w, path, a, mem, port⟩
          · obtain ⟨_, p⟩ := accepted r
            rw [done] at p
            generalize e r = ps at p ne
            cases p with
            | empty => contradiction
            | cons step _ => cases step
          exact smaller (mass e) less w.length loop e valid
            (.inr ⟨rfl, w, path, by simp [Limit], a, mem, r, port, ne⟩) accepted
        · cases k with
          | zero =>
            obtain ⟨a, mem, _⟩ := hit
            have := List.length_pos_of_mem mem
            omega
          | succ k =>
            exact shorter k (Nat.lt_succ_self _) loop e valid
              (.inr ⟨eq, w, path, by simpa [Limit] using size, hit⟩) accepted

theorem Closed.correspondence (closed : Closed R) (root : R g ls)
    (compiled : compile g = some (endpoints ls)) (bound : Capacity) :
    Forward g ls bound ∧ Backward g ls bound :=
  (closed.exactness root).correspondence compiled bound

end Mpst.Connection.Choreography
