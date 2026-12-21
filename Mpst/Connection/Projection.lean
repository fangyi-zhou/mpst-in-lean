import Mpst.Connection.Semantics
import Mpst.Scoped.Reduction
import Mpst.Scoped.Validation

namespace Mpst.Connection

open Cfsm (Channel)
variable {n : Nat} {Label : Type} {S : Fin n → Type}

inductive Interaction (n : Nat) (Label : Type) where
  | connect (c : Channel n) (label : Label)
  | message (c : Channel n) (label : Label)
  | disconnect (c : Channel n)
  deriving DecidableEq

/-- Figure 2 puts the interaction on each alternative. The paper has
    labels only, so the shared term's sort list is necessarily empty. -/
abbrev Global (n : Nat) (Label : Type) := Scoped.Term Unit (Interaction n Label) Empty
abbrev Local (n : Nat) (Label : Type) := Scoped.Term Unit (Port n Label) Empty
abbrev Alternatives (n : Nat) (Label : Type) := Scoped.Branches Unit (Interaction n Label) Empty

def Interaction.link : Interaction n Label → Channel n
  | .connect c _ | .message c _ | .disconnect c => c

def Interaction.port (r : Fin n) : Interaction n Label → Option (Port n Label)
  | .connect c l => (Event.connect c l).port r
  | .message c l =>
    if r = c.sender then some (.send c.receiver l)
    else if r = c.receiver then some (.recv c.sender l) else none
  | .disconnect c =>
    if r = c.sender then some (.disconnect c.receiver)
    else if r = c.receiver then some (.disconnect c.sender) else none

def Port.inputPeer : Port n Label → Option (Fin n)
  | .accept r _ | .recv r _ => some r
  | _ => none

variable {d : Nat}

private def collect (delta : Fin d → Bool) :
    List (Local n Label d) → Option (List (Port n Label × Local n Label d))
  | [] => some []
  | .end :: xs => collect delta xs
  | .var i :: xs => if delta i then collect delta xs else none
  | .branch _ p _ u .nil :: xs => return (p, u) :: (← collect delta xs)
  | _ => none

/-- Only unguarded jumps and termination may disappear alongside an
    observable alternative. Equal jumps survive a silent choice. -/
private def merge (delta : Fin d → Bool) (first : Local n Label d)
    (rest : List (Local n Label d)) : Option (Local n Label d) := do
  if rest.isEmpty then return first
  match first with
  | .var i =>
    if rest.all (fun t => match t with | .var j => i == j | _ => false) then return first
  | .end =>
    if rest.all (fun t => match t with | .end => true | _ => false) then return first
  | _ => pure ()
  let (p, u) :: tail ← collect delta (first :: rest) | none
  guard (tail.all fun pair => pair.1.inputPeer == p.inputPeer)
  return .branch () p [] u (tail.foldr (fun pair bs => .cons pair.1 [] pair.2 bs) .nil)

def Silent : Local n Label d → Prop
  | .end | .var _ => True
  | _ => False

private theorem collect_silent {delta : Fin d → Bool} {ts : List (Local n Label d)}
    (h : ∀ t ∈ ts, Silent t) (xs) (eq : collect delta ts = some xs) : xs = [] := by
  induction ts with
  | nil => simpa [collect] using eq.symm
  | cons t ts ih =>
    have head := h t (by simp)
    have tail := ih (fun u mem => h u (by simp [mem]))
    cases t with
    | «end» => exact tail eq
    | var i =>
      simp only [collect] at eq
      split at eq
      · exact tail eq
      · contradiction
    | _ => contradiction

theorem merge_silent {delta : Fin d → Bool} {t u : Local n Label d} {ts}
    (head : Silent t) (tail : ∀ v ∈ ts, Silent v) (eq : merge delta t ts = some u) : Silent u := by
  have empty := collect_silent (delta := delta) (ts := t :: ts)
    (by intro v mem; rcases List.mem_cons.mp mem with rfl | pos; assumption; exact tail v pos)
  unfold merge at eq
  cases t <;> try contradiction
  all_goals
    simp only [Option.bind_eq_bind, Option.bind] at eq
    repeat' first | split at eq | contradiction | cases eq | trivial
    all_goals
      rename_i xs got
      rw [empty xs got] at eq
      contradiction

private def prefixAt (r : Fin n) (delta : Fin d → Bool) (a : Interaction n Label)
    (next : (Fin d → Bool) → Option (Local n Label d)) : Option (Local n Label d) :=
  match a.port r with
  | none => next delta
  | some p => return .branch () p [] (← next (fun _ => false)) .nil

theorem prefixAt_skip {r : Fin n} {delta : Fin d → Bool} {a : Interaction n Label}
    {next : (Fin d → Bool) → Option (Local n Label d)} (h : a.port r = none) :
    prefixAt r delta a next = next delta := by simp [prefixAt, h]

/-- The draft reading erases every variable at a binder. The repaired
    projection erases only a jump to the binder being closed. -/
inductive BinderPolicy where
  | draft
  | preserve

namespace BinderPolicy

variable (policy : BinderPolicy)

def close (t : Local n Label (d+1)) : Local n Label d :=
  match t with
  | .end => .end
  | .var i => match policy with
    | .draft => .end
    | .preserve => Fin.cases .end (fun j => .var j) i
  | other => .mu other

mutual
  def projectAt (r : Fin n) : {d : Nat} → (Fin d → Bool) → Global n Label d →
      Option (Local n Label d)
    | _, _, .end => some .end
    | _, _, .var i => some (.var i)
    | _, delta, .mu body => do
      return policy.close (← projectAt r (Fin.cases true delta) body)
    | _, delta, .branch _ a _ g gs => do
      let first ← prefixAt r delta a (fun flags => projectAt r flags g)
      merge delta first (← projectRest r delta gs)

  def projectRest (r : Fin n) : {d : Nat} → (Fin d → Bool) → Alternatives n Label d →
      Option (List (Local n Label d))
    | _, _, .nil => some []
    | _, delta, .cons a _ g gs => do
      let first ← prefixAt r delta a (fun flags => projectAt r flags g)
      return first :: (← projectRest r delta gs)
end

end BinderPolicy

abbrev projectAt := @BinderPolicy.projectAt n Label .preserve
abbrev projectRest := @BinderPolicy.projectRest n Label .preserve

/-- A choice resets the set of enabled roles to the choosing sender
    and its branch-specific peer. Ordinary prefixes extend that set. -/
private def selectable (r : Fin n) : Interaction n Label → Bool
  | .disconnect _ => false
  | a => a.link.sender == r

private def pair (a : Interaction n Label) (r : Fin n) :=
  r == a.link.sender || r == a.link.receiver

mutual
  def enabled (active : Fin n → Bool) : {d : Nat} → Global n Label d → Bool
    | _, .end | _, .var _ => true
    | _, .mu body => enabled active body
    | _, .branch _ a _ g gs =>
      active a.link.sender && match gs with
      | .nil =>
        (match a with | .disconnect c => active c.receiver | _ => true) &&
          enabled (fun r => active r || pair a r) g
      | .cons .. =>
        selectable a.link.sender a && enabled (pair a) g && enabledRest a.link.sender gs

  def enabledRest (r : Fin n) : {d : Nat} → Alternatives n Label d → Bool
    | _, .nil => true
    | _, .cons a _ g gs => selectable r a && enabled (pair a) g && enabledRest r gs
end

inductive LocalStep : Port n Label → Local n Label 0 → Local n Label 0 → Prop where
  | choose : Scoped.Branches.Selects p [] u (.cons a sorts g gs) →
      LocalStep p (.branch () a sorts g gs) u
  | unfold : LocalStep p body.unfold u → LocalStep p (.mu body) u

def endpoints (locals : Fin n → Local n Label 0) :
    System n Label (fun _ => Local n Label 0) where
  start := locals
  step _ := LocalStep
  ended _ t := t = .end

variable [DecidableEq Label]

namespace BinderPolicy

variable (policy : BinderPolicy)

def project (g : Global n Label 0) (r : Fin n) : Option (Local n Label 0) := do
  if !(g.guarded && enabled (fun _ => true) g) then none
  else
    let t ← policy.projectAt r (fun _ => false) g
    if t.guarded && t.distinctLabels then some t else none

def compile (g : Global n Label 0) : Option (System n Label (fun _ => Local n Label 0)) :=
  if h : g.guarded = true ∧ enabled (fun _ => true) g = true ∧ ∀ r, (policy.project g r).isSome then
    some (endpoints fun r => (policy.project g r).get (h.2.2 r))
  else none

theorem project_valid {g : Global n Label 0} {r t} (ok : policy.project g r = some t) :
    t.guarded ∧ t.distinctLabels := by
  unfold project at ok
  split at ok
  · cases ok
  obtain ⟨_, _, check⟩ := Option.bind_eq_some_iff.mp ok
  split at check
  · rename_i valid
    cases check
    exact Bool.and_eq_true_iff.mp valid
  · cases check

theorem compile_iff {g : Global n Label 0} {locals : Fin n → Local n Label 0} :
    policy.compile g = some (endpoints locals) ↔
      g.guarded ∧ enabled (fun _ => true) g ∧ ∀ r, policy.project g r = some (locals r) := by
  unfold compile
  split
  · rename_i h
    constructor
    · intro eq
      have starts := congrArg System.start (Option.some.inj eq)
      refine ⟨h.1, h.2.1, ?_⟩
      intro r
      have atRole : (policy.project g r).get (h.2.2 r) = locals r := congrFun starts r
      rw [← atRole, Option.some_get]
    · rintro ⟨_, _, pr⟩
      congr 2
      funext r
      exact Option.some.inj ((Option.some_get _).trans (pr r))
  · rename_i bad
    constructor
    · intro eq; cases eq
    · rintro ⟨gd, en, pr⟩
      exact (bad ⟨gd, en, fun r => by simp [pr r]⟩).elim

end BinderPolicy

abbrev project := @BinderPolicy.project n Label _ .preserve
abbrev compile := @BinderPolicy.compile n Label _ .preserve

theorem project_valid {g : Global n Label 0} {r t} (ok : project g r = some t) :
    t.guarded ∧ t.distinctLabels :=
  BinderPolicy.project_valid .preserve ok

theorem compile_iff {g : Global n Label 0} {locals : Fin n → Local n Label 0} :
    compile g = some (endpoints locals) ↔
      g.guarded ∧ enabled (fun _ => true) g ∧ ∀ r, project g r = some (locals r) :=
  BinderPolicy.compile_iff .preserve

end Mpst.Connection
