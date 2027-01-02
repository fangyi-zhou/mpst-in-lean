import Mpst.Scribble.Semantics.Surface
import Mpst.Scoped.Syntax.Expose

namespace Mpst.Scribble.Surface

open Scoped

variable {ρ : Type}

variable {d e : Nat}

/-- One communication frontier. Recursive hypotheses can only be used
after a transfer. Every fork records and checks its own chooser. -/
inductive Frontier (R : SourceOf ρ 0 → GlobalOf ρ d → Prop) :
    SourceOf ρ 0 → GlobalOf ρ d → Prop where
  | stop : Frontier R .end .end
  | send (a : ActionOf ρ) : R s g → Frontier R (Surface.send a s) (Global.message a g)
  | expand : Frontier R body.unfold g → Frontier R (.mu body) g
  | join {p : Channel ρ} {l k : String} {ps qs : List String} {x y : GlobalOf ρ d} {xs ys : Menu ρ d} :
      Frontier R s (.branch p l ps x xs) → Frontier R r (.branch p k qs y ys) →
      Frontier R (choice p.sender s r) (.branch p l ps x (append xs (.cons k qs y ys)))

namespace Frontier

theorem map {R : SourceOf ρ 0 → GlobalOf ρ d → Prop} {T : SourceOf ρ 0 → GlobalOf ρ e → Prop}
    {s g} (h : Frontier R s g) (σ : Fin d → GlobalOf ρ e)
    (f : ∀ s g, R s g → T s (g.substitute σ)) : Frontier T s (g.substitute σ) := by
  induction h with
  | stop => exact .stop
  | send a tail => exact .send a (f _ _ tail)
  | expand _ ih => exact .expand ih
  | join _ _ left right =>
    simp only [Term.substitute, substitute_append, Branches.substitute]
    exact .join left right

end Frontier

abbrev Relation (ρ : Type) := SourceOf ρ 0 → GlobalOf ρ 0 → Prop

def Presents (R : Relation ρ) (s : SourceOf ρ 0) (g : GlobalOf ρ 0) : Prop :=
  ∃ h, Term.Exposes g h ∧ Frontier R s h

def Corresponds (s : SourceOf ρ 0) (g : GlobalOf ρ 0) : Prop :=
  ∃ R : Relation ρ, R s g ∧ ∀ u v, R u v → Presents R u v

namespace Corresponds

variable {s t : SourceOf ρ 0} {g h : GlobalOf ρ 0} {R T : Relation ρ}

private theorem mono (present : Presents R s g) (f : ∀ u v, R u v → T u v) :
    Presents T s g := by
  obtain ⟨_, exposed, front⟩ := present
  exact ⟨_, exposed, by simpa using front.map Term.var (T := T) (by simpa using f)⟩

theorem view (rel : Corresponds s g) : Presents Corresponds s g := by
  obtain ⟨R, pair, ok⟩ := rel
  exact mono (ok _ _ pair) fun _ _ p => ⟨R, p, ok⟩

theorem intro (present : Presents Corresponds s g) : Corresponds s g := by
  refine ⟨fun u v => Corresponds u v ∨ (u = s ∧ v = g), .inr ⟨rfl,rfl⟩, ?_⟩
  rintro u v (rel | ⟨rfl,rfl⟩)
  · exact mono rel.view fun _ _ => Or.inl
  · exact mono present fun _ _ => Or.inl

theorem ofFront (front : Frontier Corresponds s g) : Corresponds s g := by
  apply intro
  refine ⟨_, ?_, front⟩
  induction front with
  | stop => exact .end
  | expand _ ih => exact ih
  | _ => exact .branch

theorem head {p l ps x xs} (rel : Corresponds s (.branch p l ps x xs)) :
    Frontier Corresponds s (.branch p l ps x xs) := by
  obtain ⟨_, exposed, front⟩ := rel.view
  cases exposed
  exact front

theorem expose {b} (rel : Corresponds s (.mu b)) : Corresponds s b.unfold := by
  obtain ⟨_, exposed, front⟩ := rel.view
  cases exposed with
  | unfold e => exact intro ⟨_, e, front⟩

private theorem liftStep {a : ActionOf ρ} (seen : Term.Exposes g h) (step : Global.Step a h target) :
    Global.Step a g target := by
  induction seen with
  | unfold _ ih => exact .unfold (ih step)
  | _ => exact step

variable {a : ActionOf ρ} {p : Channel ρ} {x y : GlobalOf ρ 0}
  {l k : String} {ps qs : List String} {xs ys : Menu ρ 0}

theorem forward {s t : SourceOf ρ 0} {g : GlobalOf ρ 0}
    (related : Corresponds s g) (step : Step a s t) :
    ∃ target, Global.Step a g target ∧ Corresponds t target := by
  obtain ⟨h, seen, front⟩ := related.view
  clear related
  suffices ∃ target, Global.Step a h target ∧ Corresponds t target from by
    obtain ⟨_, moved, next⟩ := this
    exact ⟨_, liftStep seen moved, next⟩
  clear seen g
  induction step generalizing h with
  | transfer =>
    cases front with
    | send _ tail => exact ⟨_, .selectHead, tail⟩
  | pass disjoint _ ih =>
    cases front with
    | send b tail =>
      obtain ⟨_, seen, inner⟩ := tail.view
      obtain ⟨_, moved, rest⟩ := ih _ inner
      exact ⟨_, .commute disjoint (liftStep seen moved) .nil, ofFront (.send _ rest)⟩
  | left sender _ ih =>
    cases front with
    | join left _ =>
      obtain ⟨_, moved, rest⟩ := ih _ left
      obtain ⟨same, selected⟩ := (select_iff sender).mp moved
      refine ⟨_, (select_iff sender).mpr ⟨same, ?_⟩, rest⟩
      cases selected with
      | here => exact .here
      | there tail => exact .there (selects_append.mpr (.inl tail))
  | right sender _ ih =>
    cases front with
    | join _ right =>
      obtain ⟨_, moved, rest⟩ := ih _ right
      obtain ⟨same, selected⟩ := (select_iff sender).mp moved
      exact ⟨_, (select_iff sender).mpr ⟨same, .there (selects_append.mpr (.inr selected))⟩, rest⟩
  | both other _ _ _ leftIH rightIH =>
    cases front with
    | join left right =>
      obtain ⟨_, moved, rest⟩ := leftIH _ left
      obtain ⟨_, moved', rest'⟩ := rightIH _ right
      obtain ⟨_, _, rfl, disjoint, first, tail⟩ := pass_inv other moved
      obtain ⟨_, _, rfl, _, first', tail'⟩ := pass_inv other moved'
      exact ⟨_, .commute disjoint first (append_steps tail (.cons first' tail')), ofFront (.join rest.head rest'.head)⟩
  | unfold _ ih =>
    cases front with
    | expand inner => exact ih _ inner

private def Mirrors (a : ActionOf ρ) (before after : GlobalOf ρ 0) : Prop :=
  ∀ {s}, Corresponds s before → ∃ t, Step a s t ∧ Corresponds t after

private inductive AllMoves (a : ActionOf ρ) : Menu ρ 0 → Menu ρ 0 → Prop where
  | nil : AllMoves a .nil .nil
  | cons {x y : GlobalOf ρ 0} {l : String} {ps : List String} {xs ys : Menu ρ 0} :
      Mirrors a x y → AllMoves a xs ys →
      AllMoves a (.cons l ps x xs) (.cons l ps y ys)

private theorem AllMoves.split {xs ys zs : Menu ρ 0} (moved : AllMoves a (append xs ys) zs) :
    ∃ us vs, zs = append us vs ∧ AllMoves a xs us ∧ AllMoves a ys vs := by
  cases xs with
  | nil => exact ⟨_, _, rfl, .nil, moved⟩
  | cons _ _ _ rest =>
    rw [append] at moved
    cases moved with
    | cons first tail =>
      obtain ⟨_, _, rfl, left, right⟩ := AllMoves.split tail
      exact ⟨_, _, rfl, .cons first left, right⟩
termination_by xs

private theorem matchSelect {s : SourceOf ρ 0} {g : GlobalOf ρ 0} (related : Frontier Corresponds s g)
    (shape : g = .branch (Global.channel a) l ps x xs)
    (selected : Branches.Selects a.label a.payloads y (.cons l ps x xs)) :
    ∃ t, Step a s t ∧ Corresponds t y := by
  induction related generalizing l ps x xs with
  | stop => cases shape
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

private theorem matchPass {s : SourceOf ρ 0} {g : GlobalOf ρ 0} (related : Frontier Corresponds s g)
    (shape : g = .branch p l ps x xs) (disjoint : a.Disjoint p.sender p.receiver)
    (first : Mirrors a x y) (tail : AllMoves a xs ys) :
    ∃ t, Step a s t ∧ Corresponds t (.branch p l ps y ys) := by
  induction related generalizing l ps x xs y ys with
  | stop => cases shape
  | expand _ ih =>
    obtain ⟨_, moved, next⟩ := ih shape first tail
    exact ⟨_, .unfold moved, next⟩
  | send b rest =>
    cases shape
    cases tail
    obtain ⟨_, step, next⟩ := first rest
    exact ⟨_, .pass disjoint step, ofFront (.send b next)⟩
  | join _ _ left right =>
    cases shape
    obtain ⟨_, _, rfl, front, back⟩ := tail.split
    cases back with
    | cons head more =>
      obtain ⟨_, step, next⟩ := left rfl first front
      obtain ⟨_, step', next'⟩ := right rfl head more
      exact ⟨_, .both disjoint.1 disjoint.2.2.1 step step', ofFront (.join next.head next'.head)⟩

theorem backward {s : SourceOf ρ 0} {g target : GlobalOf ρ 0}
    (related : Corresponds s g) (step : Global.Step a g target) :
    ∃ t, Step a s t ∧ Corresponds t target := by
  suffices Mirrors a g target from this related
  refine Global.Step.rec (motive_1 := fun before after _ => Mirrors a before after)
    (motive_2 := fun before after _ => AllMoves a before after) ?_ ?_ ?_ ?_ ?_ ?_ step
  · intro _ _ _ rel
    exact matchSelect rel.head rfl .here
  · intro _ _ _ _ _ selected _ rel
    exact matchSelect rel.head rfl (.there selected)
  · intro _ _ _ ih _ rel
    exact ih rel.expose
  · intro _ _ _ _ _ _ _ disjoint _ _ first tail _ rel
    exact matchPass rel.head rfl disjoint first tail
  · exact .nil
  · intro _ _ _ _ _ _ _ _ first rest
    exact .cons first rest



variable {s t : SourceOf ρ 0} {g target : GlobalOf ρ 0} {trace : List (ActionOf ρ)}

theorem run_forward (related : Corresponds s g) (run : Run Step trace s t) :
    ∃ target, Run Global.Step trace g target ∧ Corresponds t target := by
  induction run generalizing g with
  | empty => exact ⟨_, .empty, related⟩
  | cons step _ ih =>
    obtain ⟨_, moved, next⟩ := related.forward step
    obtain ⟨_, rest, final⟩ := ih next
    exact ⟨_, .cons moved rest, final⟩

theorem run_backward (related : Corresponds s g) (run : Run Global.Step trace g target) :
    ∃ t, Run Step trace s t ∧ Corresponds t target := by
  induction run generalizing s with
  | empty => exact ⟨_, .empty, related⟩
  | cons step _ ih =>
    obtain ⟨_, moved, next⟩ := related.backward step
    obtain ⟨_, rest, final⟩ := ih next
    exact ⟨_, .cons moved rest, final⟩

theorem traces_iff (related : Corresponds s g) (actions : List (ActionOf ρ)) :
    (∃ t, Run Step actions s t) ↔ ∃ target, Run Global.Step actions g target := by
  constructor
  · rintro ⟨_, run⟩
    obtain ⟨_, path, _⟩ := related.run_forward run
    exact ⟨_, path⟩
  · rintro ⟨_, run⟩
    obtain ⟨_, path, _⟩ := related.run_backward run
    exact ⟨_, path⟩


end Corresponds

/-- A finite proof tree for a graph traversal. A jump identifies the
entire closed source state saved at that binder, including its chooser. -/
inductive Models : {d : Nat} → (Fin d → SourceOf ρ 0) → SourceOf ρ 0 → GlobalOf ρ d → Prop where
  | jump {d : Nat} {env : Fin d → SourceOf ρ 0} (i : Fin d) : Models env (env i) (.var i)
  | stop {d : Nat} {env : Fin d → SourceOf ρ 0} : Models env .end .end
  | bind {d : Nat} {env : Fin d → SourceOf ρ 0} {s body} :
      {children : SourceOf ρ 0 → GlobalOf ρ (d+1) → Prop} →
      Frontier children s body → (∀ u v, children u v → Models (Fin.cases s env) u v) →
      Models env s (.mu body)

namespace Models

private inductive Saved : SourceOf ρ 0 → GlobalOf ρ 0 → Prop where
  | stop : Saved .end .end
  | bind {d : Nat} {env : Fin d → SourceOf ρ 0} {s body} {σ : Fin d → GlobalOf ρ 0} :
      (∀ i, Saved (env i) (σ i)) → Frontier (Models (Fin.cases s env)) s body →
      Saved s (.mu (body.substitute (liftSubstitution σ)))

private theorem close {env : Fin d → SourceOf ρ 0} {s g} (cert : Models env s g)
    {σ : Fin d → GlobalOf ρ 0} (ok : ∀ i, Saved (env i) (σ i)) :
    Saved s (g.substitute σ) := by
  cases cert with
  | jump i => exact ok i
  | stop => exact .stop
  | @bind d env s body children front ih =>
    apply Saved.bind ok
    simpa using front.map Term.var (T := Models (Fin.cases s env)) (by simpa using ih)

private theorem exposed {R : SourceOf ρ 0 → GlobalOf ρ d → Prop} {s g}
    (front : Frontier R s g) (σ : Fin d → GlobalOf ρ 0) :
    Term.Exposes (g.substitute σ) (g.substitute σ) := by
  induction front with
  | stop => exact .end
  | expand _ ih => exact ih
  | _ => exact .branch

theorem sound {s : SourceOf ρ 0} {g} (cert : Models Fin.elim0 s g) : Corresponds s g := by
  refine ⟨Saved, by simpa using close cert (σ := Term.var) (fun i => Fin.elim0 i), ?_⟩
  intro u v pair
  cases pair with
  | stop => exact ⟨_, .end, .stop⟩
  | @bind d env s body σ ok front =>
    refine ⟨(body.substitute (liftSubstitution σ)).unfold, .unfold ?_, ?_⟩
    · rw [Term.unfold_liftSubstitution]
      apply exposed front
    · rw [Term.unfold_liftSubstitution]
      exact front.map _ fun _ _ child => close child (Fin.cases (.bind ok front) ok)

end Models

end Mpst.Scribble.Surface
