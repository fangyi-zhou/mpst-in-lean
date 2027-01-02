import Mpst.Scribble.Semantics.Async
import Mpst.Scribble.Lowering.Lower
import Mpst.Scoped.Async.Projection.Queue

namespace Mpst.Scribble.Surface.Async

open Scoped

variable {ρ : Type}

abbrev Runtime (ρ : Type) := State ρ 0
abbrev Target (ρ : Type) := Scoped.Async.State ρ String String 0
abbrev MenuOf (ρ : Type) := Scoped.Async.Alternatives ρ String String 0

def cat (xs ys : MenuOf ρ) : MenuOf ρ :=
  match xs with
  | .nil => ys
  | .cons l ps x rest => .cons l ps x (cat rest ys)

/-- The leaves of an unresolved binary choice, in source order. -/
inductive Offer (R : Runtime ρ → Target ρ → Prop) : Channel ρ → Runtime ρ → MenuOf ρ → Prop where
  | one {p : Channel ρ} {a : ActionOf ρ} : Global.channel a = p → R s g →
      Offer R p (ready a s) (.cons a.label a.payloads g .nil)
  | expand : Offer R p b.unfold xs → Offer R p (.mu b) xs
  | join {p : Channel ρ} : Offer R p s xs → Offer R p r ys → Offer R p (choice p.sender s r) (cat xs ys)

/-- One finite inspection of a related pair. Paired binders may be
unproductive, so their unfoldings are delayed until a step is observed. -/
inductive View (R : Runtime ρ → Target ρ → Prop) : Runtime ρ → Target ρ → Prop where
  | stop : View R .end .end
  | paired : R b.unfold c.unfold → View R (.mu b) (.mu c)
  | expand : View R b.unfold g → View R (.mu b) g
  | wrap : View R s c.unfold → View R s (.mu c)
  | offer : Offer R p s (.cons l ps x xs) → View R s (.branch (.ready p) l ps x xs)
  | sent {a : ActionOf ρ} :
      Scoped.Async.At a.label a.payloads g i (.cons l ps x xs) → R s g →
      View R (pending a s) (.branch (.pending (Global.channel a) i) l ps x xs)

inductive Related : Runtime ρ → Target ρ → Prop where
  | seed {s : SourceOf ρ 0} {g : GlobalOf ρ 0} :
      Translation s g → Related (initial s) (Scoped.Async.initial g)
  | close : View Related s g → Related s g

variable {s t : Runtime ρ} {g h : Target ρ} {p : Channel ρ}

theorem View.asOffer {R : Runtime ρ → Target ρ → Prop} {l ps x xs} (v : View R s (.branch (.ready p) l ps x xs)) :
    Offer R p s (.cons l ps x xs) := by
  generalize eq : (Term.branch (.ready p) l ps x xs : Target ρ) = goal at v
  induction v with
  | expand _ ih => exact .expand (ih eq)
  | offer o => cases eq; exact o
  | _ => cases eq

private theorem initial_cat (xs ys : Surface.Menu ρ 0) :
    Scoped.Async.initialAlternatives (append xs ys) =
      cat (Scoped.Async.initialAlternatives xs) (Scoped.Async.initialAlternatives ys) := by
  cases xs with
  | nil => simp [append, cat, Scoped.Async.initialAlternatives]
  | cons _ _ _ rest => simp only [append, Scoped.Async.initialAlternatives, cat, initial_cat rest]

theorem initial_choice {d} (p : ρ) (s r : SourceOf ρ d) :
    initial (Surface.choice p s r) = choice p (initial s) (initial r) := by
  rfl

private theorem direct {d} {u : SourceOf ρ d} {v : GlobalOf ρ d} (rel : Translates u v)
    (hd : d = 0) : View Related (initial (hd ▸ u)) (Scoped.Async.initial (hd ▸ v)) := by
  induction rel with
  | stop => subst_vars; exact .stop
  | jump i => subst_vars; exact Fin.elim0 i
  | send a tail _ => subst_vars; exact .offer (.one rfl (.seed (.inl tail)))
  | loop inner _ =>
    subst_vars
    apply View.paired
    rw [← initial_unfold, ← Scoped.Async.initial_unfold]
    exact .seed (.inl inner.unfold)
  | expand _ ih =>
    subst_vars
    apply View.expand
    rw [← initial_unfold]
    exact ih rfl
  | join _ _ left right =>
    subst_vars
    simp only [initial_choice, Scoped.Async.initial, initial_cat, Scoped.Async.initialAlternatives]
    apply View.offer
    simpa only [cat] using Offer.join (left rfl).asOffer (right rfl).asOffer

private theorem front {u : SourceOf ρ 0} {v : GlobalOf ρ 0} (rel : Frontier Corresponds u v) :
    View Related (initial u) (Scoped.Async.initial v) := by
  induction rel with
  | stop => exact .stop
  | send a tail => exact .offer (.one rfl (.seed (.inr tail)))
  | expand _ ih =>
    apply View.expand
    rw [← initial_unfold]
    exact ih
  | join _ _ left right =>
    simp only [initial_choice, Scoped.Async.initial, initial_cat, Scoped.Async.initialAlternatives]
    apply View.offer
    simpa only [cat] using Offer.join left.asOffer right.asOffer

theorem Related.view (rel : Related s g) : View Related s g := by
  cases rel with
  | close v => exact v
  | seed pair =>
    rcases pair with structural | graph
    · exact direct structural rfl
    obtain ⟨_, exposure, tree⟩ := graph.view
    have v := front tree
    clear graph tree
    induction exposure with
    | «end» | branch => exact v
    | unfold _ ih =>
      apply View.wrap
      rw [← Scoped.Async.initial_unfold]
      exact ih v

end Mpst.Scribble.Surface.Async
