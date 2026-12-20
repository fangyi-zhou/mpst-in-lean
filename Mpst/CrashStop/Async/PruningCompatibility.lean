import Mpst.CrashStop.Async.ViewPruning

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (At Participates Compatible CompatibleHead HalfProjects)
open Scoped.Local (observes Includes)
open Scoped (Term Branches)
variable {n d : Nat} {Label SortName : Type} {r : Fin n}
  {g h : Runtime n Label SortName 0} {gs hs : Menu n Label SortName 0}
  {a : Local n Label SortName} {k : Option Label} {args : List SortName} {j : Nat}

theorem PruneMenu.next (ok : PruneMenu r gs hs) (pos : At k args g j gs) :
    ∃ h, At k args h j hs ∧ Prune r g h := by
  induction pos generalizing hs with
  | here => cases ok with | cons head _ => exact ⟨_, .here, head⟩
  | there _ ih =>
    cases ok with
    | cons _ rest =>
      obtain ⟨_, p, step⟩ := ih rest
      exact ⟨_, .there p, step⟩

theorem PruneMenu.previous (ok : PruneMenu r gs hs) (pos : At k args h j hs) :
    ∃ g, At k args g j gs ∧ Prune r g h := by
  induction pos generalizing gs with
  | here => cases ok with | cons head _ => exact ⟨_, .here, head⟩
  | there _ ih =>
    cases ok with
    | cons _ rest =>
      obtain ⟨_, p, step⟩ := ih rest
      exact ⟨_, .there p, step⟩

private theorem smaller (pos : At k args g j gs) : sizeOf g < sizeOf gs := by
  induction pos with
  | here => simp; omega
  | there _ ih => simp; omega

private theorem pull {g : Runtime n Label SortName 0} (cut : Prune r g h) (active : Participates r h)
    (loop : ∀ {u v : Runtime n Label SortName 1}, h = .mu v → Prune r u v → Participates r (.mu u))
    (branch : ∀ {c l sorts u v us vs}, h = .branch (.ready c) l sorts v vs →
      Prune r u v → PruneMenu r us vs → Participates r (.branch (.ready c) l sorts u us)) :
    Participates r g := by
  cases cut with
  | done | stop | var => cases active
  | keep first rest => exact branch rfl first rest
  | loop body => exact loop rfl body
  | skip _ _ pos next => exact .underReady pos (pull next active loop branch)
termination_by sizeOf g
decreasing_by
  subst_vars
  clear pos
  expose_names
  have lt := smaller pos
  simp at lt ⊢
  omega

theorem Prune.reflect (cut : Prune r g h) (active : Participates r h) : Participates r g := by
  induction active generalizing g with
  | ready who =>
    apply pull cut (.ready who) (by intros; contradiction)
    intro c l sorts u v us vs eq _ _
    cases eq
    exact .ready who
  | underReady pos child ih =>
    apply pull cut (.underReady pos child) (by intros; contradiction)
    intro c l sorts u v us vs eq first rest
    cases eq
    obtain ⟨_, p, sub⟩ := (PruneMenu.cons first rest).previous pos
    exact .underReady p (ih sub)
  | pending who => exact pull cut (.pending who) (by simp) (by simp)
  | underPending pos child => exact pull cut (.underPending pos child) (by simp) (by simp)
  | unfold child ih =>
    apply pull cut (.unfold child) _ (by simp)
    intro u v eq body
    cases eq
    exact .unfold (ih body.opened)

private theorem spine_absent (silent : Spine g) : ¬ Participates r g := by
  intro active
  induction active with
  | unfold _ ih =>
    apply ih
    rename_i body _
    apply Spine.subst (g := body) silent
    intro i _
    cases i using Fin.cases with
    | zero => exact silent
    | succ => trivial
  | _ => cases silent

private def Related (r : Fin n) (h : Runtime n Label SortName 0) (a : Local n Label SortName) :=
  ∃ g, HalfProjects r g a ∧ Prune r g h

private theorem include_in {xs} (ok : PruneMenu r gs hs)
    (all : Includes (HalfProjects r) gs.alternatives xs) :
    Includes (Related r) hs.alternatives xs := by
  rintro ⟨k, args, u⟩ mem
  obtain ⟨_, pos⟩ := At.exists_of_alternative mem
  obtain ⟨_, prev, cut⟩ := ok.previous pos
  obtain ⟨alt, present, label, payload, child⟩ := all _ prev.alternative_mem
  exact ⟨alt, present, label, payload, _, child, cut⟩

private theorem include_out {xs} (ok : PruneMenu r gs hs)
    (all : Includes (fun a g => HalfProjects r g a) xs gs.alternatives) :
    Includes (fun a h => Related r h a) xs hs.alternatives := by
  intro alt mem
  obtain ⟨⟨_, _, _⟩, present, label, payload, child⟩ := all alt mem
  obtain ⟨_, pos⟩ := At.exists_of_alternative present
  obtain ⟨_, next, cut⟩ := ok.next pos
  exact ⟨_, next.alternative_mem, label, payload, _, child, cut⟩

private theorem prune_head {head}
    (ok : CompatibleHead r (HalfProjects r) g head) (cut : Prune r g h) :
    CompatibleHead r (Related r) h head := by
  induction ok generalizing h with
  | absent off => exact .absent fun p => off (cut.reflect p)
  | unfold _ ih =>
    cases cut with
    | loop sub => exact .unfold (ih sub.opened)
    | stop sub closed =>
      have head := ih sub.opened
      have eq := (CompatibleHead.unfold head).inactive (spine_absent closed.1)
      rw [eq]
      exact .absent (by intro p; cases p)
  | @visible _ _ _ label sorts _ _ _ action menu =>
    cases cut with
    | skip src dst =>
      cases action with
      | readySend eq => exact (src eq).elim
      | readyReceive eq => exact (dst eq).elim
    | keep first rest =>
      refine .visible action ?_
      have pair := PruneMenu.cons (l := label) (sorts := sorts) first rest
      cases menu with
      | send forward back =>
        exact .send (include_out pair forward) (include_in pair back)
      | receive back => exact .receive (include_in pair back)
  | readyHidden src dst _ ih =>
    cases cut with
    | skip _ _ pos next => exact ih pos next
    | keep first rest =>
      refine .readyHidden src dst ?_
      intro k args u i pos
      obtain ⟨_, p, sub⟩ := (PruneMenu.cons first rest).previous pos
      exact ih p sub
  | pendingHidden => cases cut

theorem Prune.compatible (cut : Prune r g h) (ok : HalfProjects r g a) :
    HalfProjects r h a := by
  apply Compatible.coinduct observes r (Related r) _ h a ⟨g, ok, cut⟩
  intro after endpoint pair
  obtain ⟨_, before, sub⟩ := pair
  obtain ⟨_, obs, unique, covers⟩ := before.heads
  exact ⟨_, obs, unique, prune_head covers sub⟩

end Mpst.CrashStop.Async.Protocol.Committed
