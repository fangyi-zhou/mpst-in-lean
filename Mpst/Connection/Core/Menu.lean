import Mpst.Connection.Core.Projection

namespace Mpst.Connection.Choreography

variable {n d : Nat} {L : Type}
def Head (t : Local n L d) (p : Port n L) (v : Local n L d) :=
  match t with
  | .branch _ a args b bs => Scoped.Branches.Selects p [] v (.cons a args b bs)
  | _ => False

def Dropped (δ : Fin d → Bool) (t : Local n L d) :=
  t = .end ∨ ∃ i, t = .var i ∧ δ i = true

def Retained (δ : Fin d → Bool) (t u : Local n L d) :=
  Dropped δ t ∨ ∃ p v, t = .branch () p [] v .nil ∧ Head u p v

def Homogeneous (t : Local n L d) :=
  ∀ ⦃p u q v⦄, Head t p u → Head t q v → p.inputPeer = q.inputPeer

theorem collected {δ : Fin d → Bool} {ts : List (Local n L d)} {xs}
    (ok : collect δ ts = some xs) :
    (∀ t ∈ ts, Dropped δ t ∨ ∃ p v, t = .branch () p [] v .nil ∧ (p,v) ∈ xs) ∧
    (∀ p v, (p,v) ∈ xs → Scoped.Term.branch () p [] v .nil ∈ ts) := by
  induction ts generalizing xs with
  | nil => simp [collect] at ok; subst xs; simp
  | cons t ts ih =>
    cases t with
    | «end» =>
      obtain ⟨a,b⟩ := ih ok
      exact ⟨by rintro t mem; rcases List.mem_cons.mp mem with rfl | h
                · exact .inl (.inl rfl)
                · exact a t h, fun p v mem => List.mem_cons_of_mem _ (b p v mem)⟩
    | var i =>
      simp only [collect] at ok
      split at ok <;> try contradiction
      rename_i yes
      obtain ⟨a,b⟩ := ih ok
      exact ⟨by rintro t mem; rcases List.mem_cons.mp mem with rfl | h
                · exact .inl (.inr ⟨i,rfl,yes⟩)
                · exact a t h, fun p v mem => List.mem_cons_of_mem _ (b p v mem)⟩
    | mu => contradiction
    | branch guard p args v bs =>
      cases guard; have empty : args = [] := by cases args with | nil => rfl | cons x _ => cases x
      subst args; cases bs with
      | cons => contradiction
      | nil =>
        obtain ⟨ys, eq, h⟩ := Option.bind_eq_some_iff.mp ok
        cases h
        obtain ⟨a,b⟩ := ih eq
        constructor
        · intro t mem
          rcases List.mem_cons.mp mem with rfl | pos
          · exact .inr ⟨p,v,rfl,by simp⟩
          rcases a t pos with drop | ⟨q,w,rfl,m⟩
          · exact .inl drop
          exact .inr ⟨q,w,rfl,List.mem_cons_of_mem _ m⟩
        · intro q w pos
          rcases List.mem_cons.mp pos with eq | mem
          · cases eq; exact .head _
          exact List.mem_cons_of_mem _ (b q w mem)

def pack (xs : List (Port n L × Local n L d)) : Scoped.Branches Unit (Port n L) Empty d :=
  xs.foldr (fun pair bs => .cons pair.1 [] pair.2 bs) .nil

theorem in_pack {xs : List (Port n L × Local n L d)} {p v} :
    Scoped.Branches.Selects p [] v (pack xs) ↔ (p,v) ∈ xs := by
  induction xs with
  | nil => constructor <;> intro h <;> cases h
  | cons e xs ih =>
    rcases e with ⟨q,u⟩
    constructor
    · intro h
      cases h with
      | here => exact .head _
      | there h => exact .tail _ (ih.mp h)
    · intro h
      rcases List.mem_cons.mp h with eq | mem
      · cases eq; exact .here
      exact .there (ih.mpr mem)

def Shape (δ : Fin d → Bool) (ts : List (Local n L d)) (u : Local n L d) :=
  (∀ t ∈ ts, t = u) ∨
    ((∀ t ∈ ts, Retained δ t u) ∧ Homogeneous u ∧ (∃ p v, Head u p v) ∧
      ∀ ⦃p v⦄, Head u p v → Scoped.Term.branch () p [] v .nil ∈ ts)

private theorem assembled {δ : Fin d → Bool} {ts : List (Local n L d)} {p u xs}
    (ok : collect δ ts = some ((p,u)::xs))
    (same : xs.all fun pair => pair.1.inputPeer == p.inputPeer) :
    Shape δ ts (.branch () p [] u (pack xs)) := by
  obtain ⟨forward, back⟩ := collected ok
  have head {q v} : Head (.branch () p [] u (pack xs)) q v ↔ (q,v) ∈ (p,u)::xs :=
    in_pack (xs := (p,u)::xs)
  have peer {q v} (h : Head (.branch () p [] u (pack xs)) q v) : q.inputPeer = p.inputPeer := by
    rcases List.mem_cons.mp (head.mp h) with eq | mem
    · cases eq; rfl
    · exact eq_of_beq (List.all_eq_true.mp same _ mem)
  right
  refine ⟨?_, fun _ _ _ _ a b => (peer a).trans (peer b).symm,
    ⟨p,u,head.mpr (.head _)⟩, fun q v h => back q v (head.mp h)⟩
  intro t mem
  rcases forward t mem with drop | ⟨q,v,eq,pos⟩
  · exact .inl drop
  exact .inr ⟨q,v,eq,head.mpr pos⟩

theorem merge_shape {δ : Fin d → Bool} {t u : Local n L d} {ts}
    (ok : merge δ t ts = some u) : Shape δ (t :: ts) u := by
  unfold merge at ok
  split at ok
  · simp_all [Shape]
  split at ok <;> try split at ok
  case h_1.isTrue =>
      rename_i same
      cases ok
      left
      intro v mem
      rcases List.mem_cons.mp mem with rfl | pos
      · rfl
      have h := List.all_eq_true.mp same v pos
      cases v <;> simp_all
  case h_2.isTrue =>
      rename_i same
      cases ok
      left
      intro v mem
      rcases List.mem_cons.mp mem with rfl | pos
      · rfl
      have h := List.all_eq_true.mp same v pos
      cases v <;> simp_all
  all_goals
    obtain ⟨xs,h,eq⟩ := Option.bind_eq_some_iff.mp ok
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨_, check, made⟩ := Option.bind_eq_some_iff.mp eq
      cases made
      apply assembled h
      simpa [guard] using check

def Arm (r : Fin n) (δ : Fin d → Bool) (a : Interaction n L) (b : Global n L d) :=
  prefixAt r δ a (fun flags => projectAt r flags b)

theorem alternatives {r : Fin n} {δ : Fin d → Bool} {bs : Alternatives n L d} {ts}
    (ok : projectRest r δ bs = some ts) :
    (∀ ⦃a b⦄, Scoped.Branches.Selects a [] b bs → ∃ t ∈ ts, Arm r δ a b = some t) ∧
    (∀ t ∈ ts, ∃ a b, Scoped.Branches.Selects a [] b bs ∧ Arm r δ a b = some t) := by
  cases bs with
  | nil =>
    cases ok
    exact ⟨(by intro a b sel; cases sel), by simp⟩
  | cons a args b bs =>
    have nil : args = [] := by cases args with | nil => rfl | cons x _ => cases x
    subst args
    obtain ⟨t, first, more⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨us, rest, eq⟩ := Option.bind_eq_some_iff.mp more
    cases eq
    obtain ⟨f,g⟩ := alternatives rest
    constructor
    · intro c v sel
      cases sel with
      | here => exact ⟨t, .head _, first⟩
      | there pos =>
        obtain ⟨w, h, p⟩ := f pos
        exact ⟨w, .tail _ h, p⟩
    · intro v mem
      rcases List.mem_cons.mp mem with rfl | h
      · exact ⟨a,b,.here,first⟩
      obtain ⟨c,w,pos,p⟩ := g _ h
      exact ⟨c,w,.there pos,p⟩

theorem projected_menu {r : Fin n} {δ : Fin d → Bool} {a : Interaction n L} {b bs t}
    (ok : projectAt r δ (.branch () a [] b bs) = some t) :
    ∃ ts, projectRest r δ (.cons a [] b bs) = some ts ∧ Shape δ ts t := by
  obtain ⟨u, first, more⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨us, rest, merged⟩ := Option.bind_eq_some_iff.mp more
  refine ⟨u :: us, ?_, merge_shape merged⟩
  exact Option.bind_eq_some_iff.mpr ⟨_, first, Option.bind_eq_some_iff.mpr ⟨_, rest, rfl⟩⟩

end Mpst.Connection.Choreography
