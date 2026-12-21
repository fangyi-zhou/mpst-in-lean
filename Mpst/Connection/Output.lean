import Mpst.Connection.Residual

namespace Mpst.Connection.Choreography

variable {n d : Nat} {L : Type} {r : Fin n} {δ : Fin d → Bool}
  {a b : Interaction n L} {g u : Global n L d} {bs : Alternatives n L d}
  {α : Fin n → Bool} {p : Port n L} {v t : Local n L d}
  {x y : Local n L 0} {τ : Fin d → Local n L 0} {σ : Fin d → Global n L 0}
  {src : Global n L 0}

theorem select_subst (σ : Fin d → Global n L 0) (sel : Scoped.Branches.Selects b [] u bs) :
    Scoped.Branches.Selects b [] (u.substitute σ) (bs.substitute σ) := by
  induction sel with
  | here => exact .here
  | there _ ih => exact .there ih

private theorem small (sel : Scoped.Branches.Selects b [] u bs) : sizeOf u < sizeOf bs := by
  induction sel <;> simp <;> omega

private theorem absent {d : Nat} {g : Global n L d} {t : Local n L d} {δ : Fin d → Bool}
    {σ : Fin d → Global n L 0} (no : ¬ Visits r (g.substitute σ))
    (proj : projectAt r δ g = some t) :
    t = .end ∨ ∃ i, t = .var i ∧ ¬ Visits r (σ i) := by
  cases g with
  | «end» => cases proj; exact .inl rfl
  | var i => cases proj; exact .inr ⟨i,rfl,no⟩
  | mu body =>
    obtain ⟨w,h,e⟩ := Option.bind_eq_some_iff.mp proj
    cases e
    have miss : ¬ Visits r (body.substitute (Fin.cases ((Scoped.Term.mu body).substitute σ) σ)) := by
      rintro ⟨w,path,hit⟩
      exact no ⟨w,.unfold (by rwa [Scoped.Term.unfold_liftSubstitution]),hit⟩
    rcases absent miss h with rfl | ⟨i,rfl,skip⟩
    · exact .inl rfl
    cases i using Fin.cases with
    | zero => exact .inl rfl
    | succ j => exact .inr ⟨j,by simp [BinderPolicy.close],by simpa using skip⟩
  | branch s a args g bs =>
    cases s; cases args with
    | cons z _ => cases z
    | nil =>
      obtain ⟨ts,h,shape⟩ := projected_menu proj
      have first (b : Interaction n L) (u : Global n L _) (sel : Scoped.Branches.Selects b [] u (.cons a [] g bs))
          (z : Local n L _) (arm : Arm r δ b u = some z) :
          z = .end ∨ ∃ i, z = .var i ∧ ¬ Visits r (σ i) := by
        have sub : Scoped.Branches.Selects b [] (u.substitute σ) ((Scoped.Branches.cons a [] g bs).substitute σ) := select_subst σ sel
        have miss : b.port r = none := by
          cases e : b.port r with
          | none => rfl
          | some p => exact False.elim (no ⟨_,.choose sub .stop,b,by simp,by simp [e]⟩)
        have skip : ¬ Visits r (u.substitute σ) := by
          rintro ⟨w,path,c,pos,port⟩
          exact no ⟨_,.choose sub path,c,.tail _ pos,port⟩
        exact absent skip (by simpa [Arm,prefixAt,miss] using arm)
      rcases shape with same | ⟨_,_,⟨p,v,hd⟩,back⟩
      · obtain ⟨z,pos,hz⟩ := (alternatives h).1 .here
        rw [← same _ pos]
        exact first _ _ .here _ hz
      obtain ⟨b,u,sel,arm⟩ := (alternatives h).2 _ (back hd)
      rcases first b u sel _ arm with bad | ⟨_,bad,_⟩ <;> contradiction
termination_by sizeOf g
decreasing_by
  all_goals
    subst_vars
    try have := small sel
    simp at *; omega

theorem Residual.visit (h : Residual r src x) (step : LocalStep p x y)
    (out : p.inputPeer = none) : Visits r src := by
  induction h with
  | @frame d g δ α t x σ τ en proj fit bound silent ih is =>
    rcases fit with same | ⟨_,wait,_⟩
    · apply Classical.byContradiction
      intro no
      have run := (@same p y).mpr step
      rcases absent no proj with rfl | ⟨i,rfl,miss⟩
      · cases run
      exact miss (ih i run)
    · exact False.elim (wait step out)

variable {w dest : Global n L 0} {us : Alternatives n L 0} {args : List Empty}

theorem sender_port (a : Interaction n L) :
    ∃ p, a.port a.link.sender = some p ∧ p.inputPeer = none := by
  cases a <;> simp [Interaction.port, Event.port, Interaction.link, Port.inputPeer]

theorem all_act (en : enabled α (.branch () a [] g bs))
    (sel : Scoped.Branches.Selects b [] u (.cons a [] g bs))
    (port : b.port r = some p) (out : p.inputPeer = none)
    {c z} (other : Scoped.Branches.Selects c [] z (.cons a [] g bs)) : c.port r ≠ none := by
  by_cases nil : bs = .nil
  · subst bs
    cases sel with
    | there h => cases h
    | here =>
      cases other with
      | here => simp [port]
      | there h => cases h
  have ok := legal en sel
  have eq : r = b.link.sender := by
    have close := ok.close
    cases b <;> simp only [Interaction.port, Event.port, Interaction.link] at * <;>
      (repeat' split at port) <;> simp_all <;> subst p <;> contradiction
  rw [eq,ok.sender,← (legal en other).sender]
  obtain ⟨q,h,_⟩ := sender_port c
  simp [h]

/-- On a global output every enabled local action selects a real arm.
    At an input all local alternatives use the specified peer. -/
theorem Residual.options (h : Residual r (.branch () a args w us) x)
    (sel : Scoped.Branches.Selects b [] dest (.cons a args w us))
    (port : b.port r = some p) {q} (act : LocalStep q x y) :
    q.inputPeer = p.inputPeer ∧
    (p.inputPeer = none → ∃ c z, Scoped.Branches.Selects c [] z (.cons a args w us) ∧
      c.port r = some q) := by
  obtain ⟨d,g,bs,α,δ,σ,τ,t,rfl,rfl,rfl,en,proj,fit,bound,silent⟩ := h.menu
  obtain ⟨u,pos,rfl⟩ := unsubst_select (ts := .cons a [] g bs) (env := σ) sel
  obtain ⟨ts,h,shape⟩ := projected_menu proj
  obtain ⟨v,mem,arm⟩ := (alternatives h).1 pos
  simp only [Arm, prefixAt, port] at arm
  obtain ⟨l,_,eq⟩ := Option.bind_eq_some_iff.mp arm
  cases eq
  have info : Head t p l ∧ Homogeneous t := by
    rcases shape with same | ⟨kept,hom,_⟩
    · rw [← same _ mem]
      refine ⟨Scoped.Branches.Selects.here, ?_⟩
      intro i m j n f k
      change Scoped.Branches.Selects _ _ _ _ at f k
      cases f with
      | there e => cases e
      | here => cases k with
        | there e => cases e
        | here => rfl
    rcases kept _ mem with (bad | ⟨_,bad,_⟩) | ⟨_,_,e,step⟩
    · contradiction
    · contradiction
    cases e; exact ⟨step,hom⟩
  have take := fit.head info.1
  rcases fit with same | ⟨_,wait,uni,_⟩
  · obtain ⟨v,hd,_⟩ := head_of_step (head_branch info.1) ((@same q y).mpr act)
    refine ⟨info.2 hd info.1, fun out => ?_⟩
    obtain ⟨c,z,t',sub,arm,head⟩ := head_arm proj hd
    refine ⟨_,_,select_subst σ sub,?_⟩
    exact (arm_head arm head).resolve_right (fun bad => all_act en pos port out sub bad.1)
  exact ⟨uni act take,fun out => False.elim (wait take out)⟩

end Mpst.Connection.Choreography
