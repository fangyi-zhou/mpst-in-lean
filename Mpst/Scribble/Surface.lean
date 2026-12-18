import Mpst.Scribble.ScopedControl
import Mpst.Scoped.Reduction

namespace Mpst.Scribble.Surface

open Scoped

/-- The surface language has separate transfer and internal choice nodes.
Use the generic scoped binder machinery, with unit edge names and no sorts
on the structural edges. All message data lives on the transfer itself. -/
inductive Node where
  | send (action : Action)
  | choice (chooser : String)

abbrev Source := Term Node Unit Empty

variable {d e : Nat}

def send (a : Action) (next : Source d) : Source d :=
  .branch (.send a) () [] next .nil

def choice (p : String) (left right : Source d) : Source d :=
  .branch (.choice p) () [] left (.cons () [] right .nil)

/-- A synchronous transfer commits a choice only when its sender is the
chooser. A step independent of the chooser must be possible on both sides
and preserves the choice. Recursion is transparent to visible actions. -/
inductive Step (a : Action) : Source d → Source d → Prop where
  | transfer : Step a (send a next) next
  | pass {b : Action} : a.Disjoint b.sender b.receiver → Step a s t →
      Step a (send b s) (send b t)
  | left : a.sender = p → Step a s t → Step a (choice p s r) t
  | right : a.sender = p → Step a r t → Step a (choice p s r) t
  | both : a.sender ≠ p → a.receiver ≠ p → Step a s t → Step a r u →
      Step a (choice p s r) (choice p t u)
  | unfold : Step a body.unfold t → Step a (.mu body) t

abbrev Menu := Branches (Channel String) String String

def append (xs ys : Menu d) : Menu d :=
  match xs with
  | .nil => ys
  | .cons l sorts t rest => .cons l sorts t (append rest ys)

/-- Structural translation. Expanding a leading binder and joining two
menus are separate rules. Neither rule inspects the transition relation. -/
inductive Translates : {d : Nat} → Source d → ScopedGlobalType d → Prop where
  | stop {d : Nat} : Translates (d := d) .end .end
  | jump {d : Nat} (i : Fin d) : Translates (.var i) (.var i)
  | send {d : Nat} {s : Source d} {g : ScopedGlobalType d} (a : Action) :
      Translates s g → Translates (Surface.send a s) (Global.message a g)
  | loop {d : Nat} {s : Source (d+1)} {g : ScopedGlobalType (d+1)} :
      Translates s g → Translates (.mu s) (.mu g)
  | expand {d : Nat} {s : Source (d+1)} {g : ScopedGlobalType d} :
      Translates s.unfold g → Translates (.mu s) g
  | join {d : Nat} {p : Channel String} {s r : Source d} {x y : ScopedGlobalType d}
      {l k : String} {ps qs : List String} {xs ys : Menu d} :
      Translates s (.branch p l ps x xs) → Translates r (.branch p k qs y ys) →
      Translates (choice p.sender s r) (.branch p l ps x (append xs (.cons k qs y ys)))

private theorem rename_append (xs ys : Menu d) (f : Fin d → Fin e) :
    (append xs ys).rename f = append (xs.rename f) (ys.rename f) := by
  cases xs with
  | nil => rfl
  | cons _ _ _ rest => simp only [append, Branches.rename, rename_append rest]

private theorem substitute_append (xs ys : Menu d) (f : Fin d → ScopedGlobalType e) :
    (append xs ys).substitute f = append (xs.substitute f) (ys.substitute f) := by
  cases xs with
  | nil => rfl
  | cons _ _ _ rest => simp only [append, Branches.substitute, substitute_append rest]

namespace Translates

variable {s : Source d} {g : ScopedGlobalType d}

theorem rename (related : Translates s g) (f : Fin d → Fin e) :
    Translates (s.rename f) (g.rename f) := by
  induction related generalizing e with
  | stop => exact .stop
  | jump i => exact .jump (f i)
  | send a _ ih => exact .send a (ih f)
  | loop _ ih => exact .loop (ih (liftRenaming f))
  | expand _ ih => exact .expand (by rw [← Term.rename_unfold]; exact ih f)
  | join _ _ left right =>
    simp only [choice, Term.rename, Branches.rename, rename_append]
    exact .join (left f) (right f)

theorem substitute (related : Translates s g) {f : Fin d → Source e} {h : Fin d → ScopedGlobalType e}
    (aligned : ∀ i, Translates (f i) (h i)) :
    Translates (s.substitute f) (g.substitute h) := by
  induction related generalizing e with
  | stop => exact .stop
  | jump i => exact aligned i
  | send a _ ih => exact .send a (ih aligned)
  | loop _ ih =>
    apply Translates.loop
    apply ih
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact .jump 0
    · exact (aligned j).rename Fin.succ
  | expand _ ih => exact .expand (by rw [← Term.substitute_unfold]; exact ih aligned)
  | join _ _ left right =>
    simp only [choice, Term.substitute, Branches.substitute, substitute_append]
    exact .join (left aligned) (right aligned)

theorem unfold {body : Source (d+1)} {target : ScopedGlobalType (d+1)}
    (related : Translates body target) : Translates body.unfold target.unfold := by
  apply related.substitute
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact .loop related
  · exact .jump j

theorem expose {body : ScopedGlobalType (d+1)} (related : Translates s (.mu body)) :
    Translates s body.unfold := by
  generalize eq : Term.mu body = target at related
  induction related with
  | loop relation _ => cases eq; exact .expand relation.unfold
  | expand _ ih => exact .expand (ih eq)
  | _ => cases eq

end Translates

variable {a : Action} {p : Channel String} {x y : ScopedGlobalType d}
  {l k : String} {ps qs : List String} {xs ys : Menu d}

private theorem selects_append {xs : Menu d} {z : ScopedGlobalType d} :
    Branches.Selects l ps z (append xs ys) ↔
      Branches.Selects l ps z xs ∨ Branches.Selects l ps z ys := by
  cases xs with
  | nil => exact ⟨Or.inr, fun h => h.elim (fun nope => nomatch nope) id⟩
  | cons _ _ _ rest =>
    rw [append]
    constructor
    · intro selected
      cases selected with
      | here => exact .inl .here
      | there tail =>
        rcases (selects_append (xs := rest)).mp tail with found | found
        · exact .inl (.there found)
        · exact .inr found
    · rintro (selected | selected)
      · cases selected with
        | here => exact .here
        | there tail => exact .there ((selects_append (xs := rest)).mpr (.inl tail))
      · exact .there ((selects_append (xs := rest)).mpr (.inr selected))
termination_by xs

private theorem select_iff (same : a.sender = p.sender) :
    Global.Step a (.branch p l ps x xs) y ↔
      Global.channel a = p ∧ Branches.Selects a.label a.payloads y (.cons l ps x xs) := by
  constructor
  · intro moved
    cases moved with
    | selectHead => exact ⟨rfl, .here⟩
    | selectTail tail => exact ⟨rfl, .there tail⟩
    | commute disjoint _ _ => exact (disjoint.1 same).elim
  · rintro ⟨rfl, selected⟩
    cases selected with
    | here => exact .selectHead
    | there tail => exact .selectTail tail

private theorem pass_inv {z : ScopedGlobalType d} (other : a.sender ≠ p.sender)
    (step : Global.Step a (.branch p l ps x xs) z) :
    ∃ next rest, z = .branch p l ps next rest ∧ a.Disjoint p.sender p.receiver ∧
      Global.Step a x next ∧ Global.StepAlternatives a xs rest := by
  cases step with
  | selectHead | selectTail => exact (other rfl).elim
  | commute disjoint first tail => exact ⟨_, _, rfl, disjoint, first, tail⟩

private theorem append_steps {xs : Menu d} {us vs : Menu d}
    (first : Global.StepAlternatives a xs us) (last : Global.StepAlternatives a ys vs) :
    Global.StepAlternatives a (append xs ys) (append us vs) := by
  cases first with
  | nil => exact last
  | cons head tail => exact .cons head (append_steps tail last)
termination_by xs

theorem Translates.forward {s t : Source d} {g : ScopedGlobalType d}
    (related : Translates s g) (step : Step a s t) :
    ∃ target, Global.Step a g target ∧ Translates t target := by
  induction step generalizing g with
  | transfer =>
    cases related with
    | send _ tail => exact ⟨_, .selectHead, tail⟩
  | pass disjoint _ ih =>
    cases related with
    | send b tail =>
      obtain ⟨_, moved, rest⟩ := ih tail
      exact ⟨_, .commute disjoint moved .nil, .send _ rest⟩
  | left sender _ ih =>
    cases related with
    | join left _ =>
      obtain ⟨_, moved, rest⟩ := ih left
      obtain ⟨same, selected⟩ := (select_iff sender).mp moved
      refine ⟨_, (select_iff sender).mpr ⟨same, ?_⟩, rest⟩
      cases selected with
      | here => exact .here
      | there tail => exact .there (selects_append.mpr (.inl tail))
  | right sender _ ih =>
    cases related with
    | join _ right =>
      obtain ⟨_, moved, rest⟩ := ih right
      obtain ⟨same, selected⟩ := (select_iff sender).mp moved
      exact ⟨_, (select_iff sender).mpr ⟨same, .there (selects_append.mpr (.inr selected))⟩, rest⟩
  | both other _ _ _ leftIH rightIH =>
    cases related with
    | join left right =>
      obtain ⟨_, moved, rest⟩ := leftIH left
      obtain ⟨_, moved', rest'⟩ := rightIH right
      obtain ⟨_, _, rfl, disjoint, first, tail⟩ := pass_inv other moved
      obtain ⟨_, _, rfl, _, first', tail'⟩ := pass_inv other moved'
      exact ⟨_, .commute disjoint first (append_steps tail (.cons first' tail')), .join rest rest'⟩
  | unfold _ ih =>
    cases related with
    | expand inner => exact ih inner
    | loop inner =>
      obtain ⟨_, moved, rest⟩ := ih inner.unfold
      exact ⟨_, .unfold moved, rest⟩

private def Reflects (a : Action) (before after : ScopedGlobalType d) : Prop :=
  ∀ {s}, Translates s before → ∃ t, Step a s t ∧ Translates t after

private inductive Across (a : Action) : Menu d → Menu d → Prop where
  | nil : Across a .nil .nil
  | cons {x y : ScopedGlobalType d} {l : String} {ps : List String} {xs ys : Menu d} :
      Reflects a x y → Across a xs ys →
      Across a (.cons l ps x xs) (.cons l ps y ys)

private theorem Across.split {xs ys zs : Menu d} (moved : Across a (append xs ys) zs) :
    ∃ us vs, zs = append us vs ∧ Across a xs us ∧ Across a ys vs := by
  cases xs with
  | nil => exact ⟨_, _, rfl, .nil, moved⟩
  | cons _ _ _ rest =>
    rw [append] at moved
    cases moved with
    | cons first tail =>
      obtain ⟨_, _, rfl, left, right⟩ := Across.split tail
      exact ⟨_, _, rfl, .cons first left, right⟩
termination_by xs

private theorem reflect_select {s : Source d} {g : ScopedGlobalType d} (related : Translates s g)
    (shape : g = .branch (Global.channel a) l ps x xs)
    (selected : Branches.Selects a.label a.payloads y (.cons l ps x xs)) :
    ∃ t, Step a s t ∧ Translates t y := by
  induction related generalizing l ps with
  | stop | jump | loop => cases shape
  | expand _ ih =>
    obtain ⟨_, moved, next⟩ := ih shape selected
    exact ⟨_, .unfold moved, next⟩
  | send b rest =>
    rcases a with ⟨sender, receiver, _, label, sorts⟩
    rcases b with ⟨other, peer, _, tag, payload⟩
    simp only [Global.message, Global.channel, Term.branch.injEq, Channel.mk.injEq] at shape
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := shape
    cases selected with
    | here => exact ⟨_, .transfer, rest⟩
    | there tail => cases tail
  | join _ _ left right =>
    cases shape
    cases selected with
    | here =>
      obtain ⟨_, step, next⟩ := left rfl .here
      exact ⟨_, .left rfl step, next⟩
    | there more =>
      rcases selects_append.mp more with first | last
      · obtain ⟨_, step, next⟩ := left rfl (.there first)
        exact ⟨_, .left rfl step, next⟩
      · obtain ⟨_, step, next⟩ := right rfl last
        exact ⟨_, .right rfl step, next⟩

private theorem reflect_pass {s : Source d} {g : ScopedGlobalType d} (related : Translates s g)
    (shape : g = .branch p l ps x xs) (disjoint : a.Disjoint p.sender p.receiver)
    (first : Reflects a x y) (tail : Across a xs ys) :
    ∃ t, Step a s t ∧ Translates t (.branch p l ps y ys) := by
  induction related generalizing l ps with
  | stop | jump | loop => cases shape
  | expand _ ih =>
    obtain ⟨_, moved, next⟩ := ih shape first tail
    exact ⟨_, .unfold moved, next⟩
  | send b rest =>
    cases shape
    cases tail
    obtain ⟨_, step, next⟩ := first rest
    exact ⟨_, .pass disjoint step, .send b next⟩
  | join _ _ left right =>
    cases shape
    obtain ⟨_, _, rfl, front, back⟩ := tail.split
    cases back with
    | cons head more =>
      obtain ⟨_, step, next⟩ := left rfl first front
      obtain ⟨_, step', next'⟩ := right rfl head more
      exact ⟨_, .both disjoint.1 disjoint.2.2.1 step step', .join next next'⟩

theorem Translates.backward {s : Source d} {g target : ScopedGlobalType d}
    (related : Translates s g) (step : Global.Step a g target) :
    ∃ t, Step a s t ∧ Translates t target := by
  suffices Reflects a g target from this related
  refine Global.Step.rec (motive_1 := fun before after _ => Reflects a before after)
    (motive_2 := fun before after _ => Across a before after) ?_ ?_ ?_ ?_ ?_ ?_ step
  · intro _ _ _ rel
    exact reflect_select rel rfl .here
  · intro _ _ _ _ _ selected _ rel
    exact reflect_select rel rfl (.there selected)
  · intro _ _ _ ih _ rel
    exact ih rel.expose
  · intro _ _ _ _ _ _ _ disjoint _ _ first tail _ rel
    exact reflect_pass rel rfl disjoint first tail
  · exact .nil
  · intro _ _ _ _ _ _ _ _ first rest
    exact .cons first rest

namespace Translates

variable {s t : Source d} {g target : ScopedGlobalType d} {trace : List Action}

theorem run_forward (related : Translates s g) (run : Run Step trace s t) :
    ∃ target, Run Global.Step trace g target ∧ Translates t target := by
  induction run generalizing g with
  | empty => exact ⟨_, .empty, related⟩
  | cons step _ ih =>
    obtain ⟨_, moved, next⟩ := related.forward step
    obtain ⟨_, rest, final⟩ := ih next
    exact ⟨_, .cons moved rest, final⟩

theorem run_backward (related : Translates s g) (run : Run Global.Step trace g target) :
    ∃ t, Run Step trace s t ∧ Translates t target := by
  induction run generalizing s with
  | empty => exact ⟨_, .empty, related⟩
  | cons step _ ih =>
    obtain ⟨_, moved, next⟩ := related.backward step
    obtain ⟨_, rest, final⟩ := ih next
    exact ⟨_, .cons moved rest, final⟩

theorem traces_iff (related : Translates s g) (actions : List Action) :
    (∃ t, Run Step actions s t) ↔ ∃ target, Run Global.Step actions g target := by
  constructor
  · rintro ⟨_, run⟩
    obtain ⟨_, path, _⟩ := related.run_forward run
    exact ⟨_, path⟩
  · rintro ⟨_, run⟩
    obtain ⟨_, path, _⟩ := related.run_backward run
    exact ⟨_, path⟩

end Translates
end Mpst.Scribble.Surface
