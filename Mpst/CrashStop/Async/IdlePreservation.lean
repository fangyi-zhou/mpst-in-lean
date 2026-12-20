import Mpst.CrashStop.Async.PrefixCandidate

namespace Mpst.CrashStop.Async.Protocol.Committed

open Scoped.Async (At)
variable {n : Nat} {Label SortName : Type} {r : Fin n} {c : Scoped.Channel (Fin n)}
  {g h : Runtime n Label SortName 0} {gs hs : Menu n Label SortName 0}
  {l k : Option Label} {args sorts : List SortName} {j : Nat}
  {a : Local n Label SortName} {R : Fin n → Prop} {f : Failed n} {e : Action n Label SortName}

def Preserves (r : Fin n) (g h : Runtime n Label SortName 0) :=
  ∀ ⦃a⦄, Candidate r g a → Candidate r h a

inductive Across (r : Fin n) : Menu n Label SortName 0 → Menu n Label SortName 0 → Prop where
  | nil : Across r .nil .nil
  | cons {u v us vs m payload} : Preserves r u v → Across r us vs →
      Across r (.cons m payload u us) (.cons m payload v vs)

theorem Across.refl (gs : Menu n Label SortName 0) : Across r gs gs := by
  cases gs with
  | nil => exact .nil
  | cons _ _ _ rest => exact .cons (fun _ ok => ok) (.refl rest)

theorem Across.next (ok : Across r gs hs) (pos : At k args g j gs) :
    ∃ h, At k args h j hs ∧ Preserves r g h := by
  induction pos generalizing hs with
  | here => cases ok with | cons head _ => exact ⟨_, .here, head⟩
  | there _ ih =>
    cases ok with
    | cons _ rest =>
      obtain ⟨_, p, step⟩ := ih rest
      exact ⟨_, .there p, step⟩

theorem Across.previous (ok : Across r gs hs) (pos : At k args h j hs) :
    ∃ g, At k args g j gs ∧ Preserves r g h := by
  induction pos generalizing gs with
  | here => cases ok with | cons head _ => exact ⟨_, .here, head⟩
  | there _ ih =>
    cases ok with
    | cons _ rest =>
      obtain ⟨_, p, step⟩ := ih rest
      exact ⟨_, .there p, step⟩

theorem Accepts.across {xs} (accepts : Accepts r c gs xs) (ok : Across r gs hs) :
    Accepts r c hs xs := by
  intro k args u i pos kept
  obtain ⟨_, p, retain⟩ := ok.previous pos
  obtain ⟨b, mem, child⟩ := accepts p kept
  exact ⟨b, mem, retain child⟩

theorem Front.across (front : Front r c gs a) (ok : Across r gs hs) : Front r c hs a := by
  cases front with
  | send src obs unique accepts supported =>
    refine .send src obs unique (accepts.across ok) ?_
    intro alt mem
    obtain ⟨keep, _, _, p, child⟩ := supported alt mem
    obtain ⟨_, pos, retain⟩ := ok.next p
    exact ⟨keep, _, _, pos, retain child⟩
  | receive dst obs unique accepts => exact .receive dst obs unique (accepts.across ok)
  | hidden src dst all =>
    refine .hidden src dst ?_
    intro k args u i pos
    obtain ⟨_, p, retain⟩ := ok.previous pos
    exact retain (all p)

theorem Candidate.hidden (ok : Candidate r (.branch (.ready c) l sorts g gs) a)
    (src : r ≠ c.sender) (dst : r ≠ c.receiver)
    (pos : At k args h j (.cons l sorts g gs)) : Candidate r h a := by
  cases ok.front with
  | send eq => exact (src eq).elim
  | receive eq => exact (dst eq).elim
  | hidden _ _ all => exact all pos

theorem candidate_pending (dst : r ≠ c.receiver) (pos : At k args h j (.cons l sorts g gs)) :
    Candidate r (.branch (.pending c j) l sorts g gs) a ↔ Candidate r h a := by
  simp only [Candidate, visible_pending dst pos]

theorem candidate_receiver :
    Candidate c.receiver (.branch (.pending c j) l sorts g gs) a ↔
      Candidate c.receiver (.branch (.ready c) l sorts g gs) a := by
  simp only [Candidate, visible_receiver]

variable [DecidableEq Label]

theorem idle_move (move : Move .selectedOnly R f e g h) (shape : Shape R f false g)
    (valid : Valid g) (ord : Ordinary e) (alive : f (subject e) = false)
    (live : f r = false) (idle : r ≠ subject e) : Preserves r g h := by
  induction move using Move.rec
    (motive_2 := fun e (gs hs : Menu n Label SortName 0) _ => MenuShape R f false gs → ValidMenu gs → Ordinary e →
      f (subject e) = false → r ≠ subject e → Across r gs hs)
    (motive_3 := fun e _ (gs hs : Menu n Label SortName 0) _ => MenuShape R f false gs → ValidMenu gs → Ordinary e →
      f (subject e) = false → r ≠ subject e → Across r gs hs) with
  | @send _ _ _ _ _ _ _ _ c _ pos =>
    intro a ok
    by_cases dst : r = c.receiver
    · subst r; exact candidate_receiver.mpr ok
    · exact (candidate_pending dst pos).mpr (ok.hidden idle dst pos)
  | loss gone pos =>
    intro a ok
    exact ok.hidden idle (fun eq => by rw [eq, gone] at live; cases live) pos
  | recv pos | detect _ pos =>
    intro a ok
    exact (candidate_pending idle pos).mp ok
  | crash => exact (ord _ rfl).elim
  | unfold _ ih =>
    intro a ok
    exact ih shape.opened.relax valid.opened ord alive idle (ok.opened shape valid)
  | ready src dst moves ih =>
    intro a ok
    have step := Move.ready src dst moves
    have after := shape.step (.action ord alive step)
    obtain ⟨_, seen, _⟩ := after.visible (valid.move step) r
    exact (ok.front.across (ih shape.2 (valid_offer.mp valid).2 ord alive idle)).candidate seen
  | pending _ bad => cases bad
  | @selected _ j l sorts g gs _ _ c other rule moves ih =>
    intro a ok
    have transport := ih shape.2 (valid_offer.mp valid).2 ord alive idle
    by_cases dst : r = c.receiver
    · subst r
      have step := Move.selected other rule moves
      have after := shape.step (.action ord alive step)
      obtain ⟨_, seen, _⟩ := after.visible (valid.move step) c.receiver
      rw [visible_receiver] at seen
      exact candidate_receiver.mpr (((candidate_receiver.mp ok).front.across transport).candidate seen)
    · obtain ⟨_, idx, _⟩ := shape.1.2
      obtain ⟨_, _, pos⟩ := label_at (gs := .cons l sorts g gs) idx
      obtain ⟨_, pos', keep⟩ := transport.next pos
      exact (candidate_pending dst pos').mpr (keep ((candidate_pending dst pos).mp ok))
  | nil => intros; exact .nil
  | cons _ _ first rest =>
    rename_i s v ord alive idle
    obtain ⟨head, tail⟩ := valid_cons.mp v
    exact .cons (first s.2.1 head ord alive idle) (rest s.2.2 tail ord alive idle)
  | here _ ih =>
    rename_i s v ord alive idle
    exact .cons (ih s.2.1 (valid_cons.mp v).1 ord alive idle) (.refl _)
  | there _ ih =>
    rename_i s v ord alive idle
    exact .cons (fun _ ok => ok) (ih s.2.2 (valid_cons.mp v).2 ord alive idle)

variable [DecidableEq SortName]

theorem retains_idle (step : Reduces R f e g h) (shape : Shape R f false g) (valid : Valid g)
    (ord : Ordinary e) (live : f r = false) (idle : subject e ≠ r) : Retains r g h := by
  apply retains_of_candidates ((shape.step step).validView (valid.step step) r)
  cases step with
  | failure => exact (ord _ rfl).elim
  | action _ alive move => exact fun _ ok => idle_move move shape valid ord alive live idle.symm ok

theorem ActorForward.forward_valid (actor : ActorForward R f e g)
    (shape : Shape R f false g) (valid : Valid g) (ord : Ordinary e) : Forward R f e g :=
  actor.forward ord fun _ step _ live idle => retains_idle step shape valid ord live idle

end Mpst.CrashStop.Async.Protocol.Committed
