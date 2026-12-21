import Mpst.Connection.Projection

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} {g : Global n L 0} {k : Capacity}
  {ls : Fin n → Local n L 0} {tr : List (Event n L)}

abbrev Family (n : Nat) (L : Type) := Fin n → Local n L 0

def expose {α : Type} : Scoped.Term Unit α Empty 0 → Scoped.Term Unit α Empty 0
  | .mu t => t.unfold
  | t => t

abbrev Term (α : Type) := Scoped.Term Unit α Empty 0

def single {α : Type} (a : α) (u : Term α) : Term α := .branch () a [] u .nil
def binary {α : Type} (a : α) (u : Term α) (b : α) (v : Term α) : Term α :=
  .branch () a [] u (.cons b [] v .nil)

/-- One finite prefix through the actual global syntax, shared by all roles. -/
inductive Route : Global n L 0 → List (Interaction n L) → Prop where
  | stop {source} : Route source []
  | choose : Scoped.Branches.Selects a [] u (.cons b sorts t ts) →
      Route u w → Route (.branch () b sorts t ts) (a :: w)
  | unfold : Route body.unfold w → Route (.mu body) w

/-- A finite path can witness the presence of a participant even when
    arbitrarily many other paths skip it. -/
def Visits (r : Fin n) (g : Global n L 0) :=
  ∃ w, Route g w ∧ ∃ a ∈ w, (a.port r).isSome

private theorem no_visit {src : Global n L 0} {r : Fin n} {g : Global n L 0} {a : Interaction n L}
    (step : ∀ {w}, Route g w → Route src (a :: w)) (absent : ¬ Visits r src) :
    a.port r = none ∧ ¬ Visits r g := by
  constructor
  · cases eq : a.port r with
    | none => rfl
    | some p => exact False.elim (absent ⟨_, step .stop, a, by simp, by simp [eq]⟩)
  · rintro ⟨w, path, b, pos, ok⟩
    exact absent ⟨_, step path, b, List.mem_cons_of_mem _ pos, ok⟩

private def Absent (r : Fin n) (ts : Alternatives n L 0) :=
  ∀ {a t}, Scoped.Branches.Selects a [] t ts → a.port r = none ∧ ¬ Visits r t

mutual
  private theorem silentAt (r : Fin n) : ∀ {d} (src : Global n L d) (env : Fin d → Global n L 0)
      {flags t}, ¬ Visits r (src.substitute env) → projectAt r flags src = some t → Silent t := by
    intro d src env flags t absent eq
    cases src with
    | «end» | var => simp [projectAt, BinderPolicy.projectAt] at eq; subst t; trivial
    | mu b =>
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.mp eq
      cases h
      have silent := silentAt r b (Fin.cases ((Scoped.Term.mu b).substitute env) env)
        (by intro hit; apply absent; obtain ⟨w, path, rest⟩ := hit
            refine ⟨w, .unfold ?_, rest⟩
            rwa [Scoped.Term.unfold_liftSubstitution]) hu
      cases u with
      | var i => cases i using Fin.cases <;> simp [BinderPolicy.close, Silent]
      | «end» => trivial
      | _ => contradiction
    | branch guardVal a args b bs =>
      cases guardVal
      have nil : args = [] := by cases args with | nil => rfl | cons x _ => cases x
      subst args
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨ts, ht, hm⟩ := Option.bind_eq_some_iff.mp h
      have skip := no_visit (g := b.substitute env) (a := a) (fun p => .choose .here p) absent
      apply merge_silent _ _ hm
      · exact silentAt r b env skip.2 (by rwa [prefixAt_skip skip.1] at hp)
      · exact silentRest r bs env (fun sel => no_visit (fun p => .choose (.there sel) p) absent) ht

  private theorem silentRest (r : Fin n) : ∀ {d} (bs : Alternatives n L d)
      (env : Fin d → Global n L 0) {flags ts}, Absent r (bs.substitute env) →
      projectRest r flags bs = some ts → ∀ v ∈ ts, Silent v := by
    intro d bs env flags ts absent eq
    cases bs with
    | nil => simp [projectRest, BinderPolicy.projectRest] at eq; subst ts; simp
    | cons a args b bs =>
      have nil : args = [] := by cases args with | nil => rfl | cons x _ => cases x
      subst args
      obtain ⟨p, hp, h⟩ := Option.bind_eq_some_iff.mp eq
      obtain ⟨us, hu, hh⟩ := Option.bind_eq_some_iff.mp h
      cases hh
      have skip := absent .here
      intro v mem
      rcases List.mem_cons.mp mem with rfl | pos
      · exact silentAt r b env skip.2 (by rwa [prefixAt_skip skip.1] at hp)
      · exact silentRest r bs env (fun sel => absent (.there sel)) hu v pos
end

theorem absent_project {r : Fin n} {t : Local n L 0} {flags}
    (missing : ¬ Visits r g) (ok : projectAt r flags g = some t) : t = .end := by
  have quiet := silentAt r g Fin.elim0 (by simpa using missing) ok
  cases t with
  | «end» => rfl
  | var i => exact Fin.elim0 i
  | _ => contradiction

def observed (r : Fin n) (es : List (Event n L)) := es.filterMap fun e => e.port r
def view (r : Fin n) (w : List (Interaction n L)) := w.filterMap (Interaction.port r)

def Compatible (g : Global n L 0) (es : List (Event n L)) :=
  ∃ w, Route g w ∧ ∀ r, (observed r es).IsPrefix (view r w)

theorem Compatible.prefix {more} (h : Compatible g (tr ++ more)) : Compatible g tr := by
  obtain ⟨w, path, ok⟩ := h
  refine ⟨w, path, fun r => ?_⟩
  apply List.IsPrefix.trans _ (ok r)
  exact ⟨observed r more, by simp [observed]⟩

def Wire (k : Capacity) (e : Event n L) (q q' : Queues n L) :=
  ∀ d, QueueRule k e d (q d) (q' d)

structure State (n : Nat) (L : Type) where
  history : List (Event n L)
  queue : Queues n L

def start : State n L := ⟨[], fun _ => none⟩

/-- Delay commitment to a branch until it is forced by an observable event. -/
structure Move (g : Global n L 0) (k : Capacity) (e : Event n L) (s t : State n L) : Prop where
  record : t.history = s.history ++ [e]
  path : Compatible g t.history
  wire : Wire k e s.queue t.queue

theorem moves {s t : State n L} (base : Compatible g s.history) :
    Run (Move g k) tr s t ↔ t.history = s.history ++ tr ∧ Compatible g t.history ∧
      Run (Wire k) tr s.queue t.queue := by
  induction tr generalizing s with
  | nil =>
    constructor
    · rintro ⟨⟩; exact ⟨by simp, base, .empty⟩
    · rintro ⟨eq, _, run⟩
      have same : s.queue = t.queue := by generalize s.queue = a, t.queue = b at *; cases run; rfl
      simp only [List.append_nil] at eq
      have : s = t := by cases s; cases t; simp_all
      subst t; exact .empty
  | cons a es ih =>
    constructor
    · intro path; cases path; rename_i middle step tail
      obtain ⟨eq, ok, run⟩ := (ih step.path).mp tail
      exact ⟨by rw [eq, step.record]; simp, ok, .cons step.wire run⟩
    · rintro ⟨eq, ok, run⟩
      cases run with
      | @cons _ _ q _ _ head tail =>
        have mid : Compatible g (s.history ++ [a]) := by
          apply Compatible.prefix (more := es)
          simpa [eq] using ok
        exact .cons (middle := ⟨_, q⟩) ⟨rfl, mid, head⟩
          ((ih mid).mpr ⟨by simpa using eq, ok, tail⟩)

theorem initial_moves {q} :
    Run (Move g k) tr start ⟨tr, q⟩ ↔ Compatible g tr ∧ Run (Wire k) tr (fun _ => none) q := by
  rw [moves (by exact ⟨[], .stop, fun _ => ⟨[], rfl⟩⟩)]
  simp [start]

abbrev Network (n : Nat) (L : Type) := Session L (fun _ : Fin n => Local n L 0)

theorem cons_role {a : Event n L} {r : Fin n} {u v : Local n L 0} :
    Run LocalStep (observed r (a :: tr)) u v ↔
      ∃ m, ControlRule (endpoints ls) a r u m ∧ Run LocalStep (observed r tr) m v := by
  unfold observed ControlRule
  cases h : a.port r <;> simp [h, endpoints]
  constructor
  · intro p; cases p; exact ⟨_, by assumption, by assumption⟩
  · rintro ⟨_, x, y⟩; exact .cons x y

theorem sessions {s t : Network n L} :
    Run (Step (endpoints ls) k) tr s t ↔ Run (Wire k) tr s.queue t.queue ∧
      ∀ r, Run LocalStep (observed r tr) (s.ctrl r) (t.ctrl r) := by
  induction tr generalizing s with
  | nil =>
    constructor
    · rintro ⟨⟩; exact ⟨.empty, fun _ => .empty⟩
    · rintro ⟨wire, roles⟩
      have qs : s.queue = t.queue := by generalize s.queue = a, t.queue = b at wire ⊢; cases wire; rfl
      have cs : s.ctrl = t.ctrl := by
        funext r
        have p : Run LocalStep [] (s.ctrl r) (t.ctrl r) := roles r
        generalize s.ctrl r = u, t.ctrl r = v at p ⊢; cases p; rfl
      have : s = t := by cases s; cases t; simp_all
      subst t; exact .empty
  | cons a es ih =>
    constructor
    · intro run; cases run; rename_i mid step rest
      obtain ⟨wire, roles⟩ := ih.mp rest
      exact ⟨.cons step.queues wire, fun r =>
        (cons_role (ls := ls)).mpr ⟨_, step.controls r, roles r⟩⟩
    · rintro ⟨wire, roles⟩
      have parts (r) := (cons_role (ls := ls)).mp (roles r)
      cases wire; rename_i q head tail
      refine Run.cons (middle := (⟨fun r => (parts r).choose, q⟩ : Network n L)) ?_ ?_
      · exact ⟨fun r => (parts r).choose_spec.1, head⟩
      · exact ih.mpr ⟨tail, fun r => (parts r).choose_spec.2⟩

end Mpst.Connection.Choreography
