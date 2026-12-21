import Mpst.Connection.Output
import Mpst.Connection.Causal

namespace Mpst.Connection.Choreography

variable {n : Nat} {L : Type} [DecidableEq L] {d : Demand n L}
  {a b : Interaction n L} {g u : Global n L 0} {bs : Alternatives n L 0}
  {args : List Empty} {r : Fin n} {p q : Port n L} {ps : List (Port n L)}

def Pending (g : Global n L 0) (d : Demand n L) :=
  ∀ r, ∃ x y, Residual r g x ∧ x.distinctLabels ∧ Run LocalStep (d r) x y

theorem Pending.take (pending : Pending (.branch () a args g bs) d)
    (sel : Scoped.Branches.Selects b [] u (.cons a args g bs)) (ok : agrees b d) :
    Pending u (rest b d) := by
  intro r
  obtain ⟨x,y,h,valid,run⟩ := pending r
  obtain ⟨z,step,next⟩ := h.follow sel
  have good := List.all_eq_true.mp ok r (List.mem_finRange r)
  unfold Follows at step
  cases e : b.port r with
  | none =>
    simp [e] at step
    subst z
    exact ⟨_,_,next,valid,by simpa [rest,e] using run⟩
  | some p =>
    rw [e] at step
    generalize eq : d r = ds at run
    cases run with
    | empty => exact ⟨_,z,next,(deterministic step valid step).2,by simp [rest,e,eq]; exact .empty⟩
    | cons head tail =>
      simp [eq,e] at good
      subst p
      obtain ⟨rfl,distinct⟩ := deterministic head valid step
      exact ⟨_,_,next,distinct,by simpa [rest,e,eq] using tail⟩

theorem Pending.options (pending : Pending (.branch () a args g bs) d)
    (sel : Scoped.Branches.Selects b [] u (.cons a args g bs))
    (port : b.port r = some p) (eq : d r = q :: ps) :
    q.inputPeer = p.inputPeer ∧
    (p.inputPeer = none → ∃ c z, Scoped.Branches.Selects c [] z (.cons a args g bs) ∧
      c.port r = some q) := by
  obtain ⟨x,y,h,_,run⟩ := pending r
  rw [eq] at run
  cases run with
  | cons step _ => exact h.options sel port step

theorem Pending.sender (pending : Pending (.branch () a args g bs) d)
    (sel : Scoped.Branches.Selects b [] u (.cons a args g bs)) :
    b.link.sender = a.link.sender ∧ (∀ c, b = .disconnect c → bs = .nil) := by
  obtain ⟨x,y,h,_⟩ := pending a.link.sender
  obtain ⟨_,g,bs,α,δ,σ,τ,t,rfl,rfl,rfl,en,_⟩ := h.menu
  obtain ⟨u,pos,rfl⟩ := unsubst_select (ts := .cons a [] g bs) (env := σ) sel
  have ok := legal en pos
  exact ⟨ok.sender,fun c eq => by rw [(ok.close c eq).2]; rfl⟩

def SenderOK (b : Interaction n L) (d : Demand n L) :=
  ∀ ⦃q ps⦄, d b.link.sender = q :: ps → b.port b.link.sender = some q

omit [DecidableEq L] in
private theorem reception {c : Cfsm.Channel n} {token : Bool × L}
    (fifo : Consistent d) (eq : d c.receiver = q :: ps)
    (peer : q.inputPeer = some c.sender)
    (sent : ∀ ⦃p tail⦄, d c.sender = p :: tail → outputs c.receiver p = some token) :
    inputs c.sender q = some token := by
  have co := fifo c
  rw [eq] at co
  have got : ∃ z, inputs c.sender q = some z := by
    cases q <;> simp_all [Port.inputPeer,inputs]
  obtain ⟨z,hz⟩ := got
  cases e : d c.sender with
  | nil => simp [e,hz] at co
  | cons p tail =>
    have hp := sent e
    simp [e,hz,hp] at co
    simp [hz,co.1]

theorem Pending.agree (pending : Pending (.branch () a args g bs) d)
    (sel : Scoped.Branches.Selects b [] u (.cons a args g bs))
    (fifo : Consistent d) (sender : SenderOK b d) : agrees b d := by
  apply List.all_eq_true.mpr
  intro r _
  cases e : b.port r with
  | none => rfl
  | some p =>
    cases eq : d r with
    | nil => rfl
    | cons q ps =>
      apply decide_eq_true
      by_cases same : r = b.link.sender
      · subst r
        exact Option.some.inj (e.symm.trans (sender eq))
      obtain ⟨peer,back⟩ := pending.options sel e eq
      cases b with
      | disconnect c =>
        obtain ⟨v,z,pos,hv⟩ := back (by
          change r ≠ c.sender at same
          simp [Interaction.port,same] at e
          rw [← e.2]; rfl)
        have nil := (pending.sender sel).2 c rfl
        subst bs
        cases sel with
        | there h => cases h
        | here =>
          cases pos with
          | there h => cases h
          | here => exact Option.some.inj (e.symm.trans hv)
      | connect c l =>
        change r ≠ c.sender at same
        simp only [Interaction.port, Event.port, same, ↓reduceIte] at e
        split at e <;> try contradiction
        rename_i hit
        subst r
        cases e
        have recv := reception (c := c) fifo eq peer (token := (true,l)) (by
          intro i tail h
          have m := sender h
          simp [Interaction.link,Interaction.port,Event.port] at m
          subst i; simp [outputs])
        cases q <;> simp_all [Port.inputPeer,inputs]
      | message c l =>
        change r ≠ c.sender at same
        simp only [Interaction.port, same, ↓reduceIte] at e
        split at e <;> try contradiction
        rename_i hit
        subst r
        cases e
        have recv := reception (c := c) fifo eq peer (token := (false,l)) (by
          intro i tail h
          have m := sender h
          simp [Interaction.link,Interaction.port] at m
          subst i; simp [outputs])
        cases q <;> simp_all [Port.inputPeer,inputs]

/-- Pick a pending output from a causal prefix and a finite path to its
    participant. When the sender has acted we can select its actual arm,
    decreasing the number of pending actions. Otherwise follow the path,
    shortening it until a pending action must be consumed. -/
theorem Pending.realise (pending : Pending g d) (ca : Causal d) : Realised g d := by
  suffices ∀ m : Nat, ∀ {src : Global n L 0} {e : Demand n L}, mass e = m →
      Pending src e → Causal e → Realised src e from this _ rfl pending ca
  clear pending ca
  intro m
  induction m using Nat.strongRecOn with
  | ind m smaller =>
    intro src e size live causal
    rcases causal.first with blank | ⟨i,p,ps,eq,out⟩
    · exact ⟨[],.stop,fun r => by simp [blank r]⟩
    obtain ⟨x,y,h,_,run⟩ := live i
    rw [eq] at run
    have visit : Visits i src := by cases run with | cons step _ => exact h.visit step out
    clear h run
    obtain ⟨w,path,hit⟩ := visit
    induction path with
    | stop => simp at hit
    | unfold _ ih =>
      have next : Pending _ e := fun r => by
        obtain ⟨x,y,h,distinct,run⟩ := live r
        exact ⟨x,y,h.unfold,distinct,run⟩
      obtain ⟨v,route,fits⟩ := ih next hit
      exact ⟨v,.unfold route,fits⟩
    | @choose b u a args t ts w sel path ih =>
      have finish {c : Interaction n L} {z : Global n L 0}
          (chosen : Scoped.Branches.Selects c [] z (.cons a args t ts))
          (ok : agrees c e) (less : mass (rest c e) < mass e) :
          Realised (.branch () a args t ts) e := by
        obtain ⟨v,route,fits⟩ := smaller _ (show mass (rest c e) < m by rwa [← size]) rfl (live.take chosen ok) (causal.rest ok)
        exact ⟨_,.choose chosen route,fits_cons.mpr ⟨ok,fits⟩⟩
      cases he : e b.link.sender with
      | cons q qs =>
        obtain ⟨j,port,output⟩ := sender_port b
        obtain ⟨c,z,chosen,matchPort⟩ := (live.options sel port he).2 output
        have actors := (live.sender chosen).1.trans (live.sender sel).1.symm
        have sender : SenderOK c e := by
          intro q' qs' eq'
          rw [actors,he] at eq'
          cases eq'
          rwa [actors]
        exact finish chosen (live.agree chosen causal.consistent sender)
          ((mass_drop c e).2 b.link.sender (by simp [matchPort]) (by simp [he]))
      | nil =>
        have sender : SenderOK b e := by intro q qs eq'; simp [he] at eq'
        have ok := live.agree sel causal.consistent sender
        by_cases less : mass (rest b e) < mass e
        · exact finish sel ok less
        have idle (r) (somePort : (b.port r).isSome) : e r = [] :=
          Classical.byContradiction fun ne => less ((mass_drop b e).2 r somePort ne)
        have same : rest b e = e := by
          funext r
          unfold rest; split
          · rename_i yes; simp [idle r yes]
          · rfl
        have next := live.take sel ok
        rw [same] at next
        obtain ⟨c,pos,port⟩ := hit
        rcases List.mem_cons.mp pos with rfl | mem
        · have := idle i port; simp [eq] at this
        obtain ⟨v,route,fits⟩ := ih next ⟨c,mem,port⟩
        exact ⟨_,.choose sel route,fits_cons.mpr ⟨ok,by rwa [same]⟩⟩

theorem projected_backward {ls : Fin n → Local n L 0}
    (ok : compile g = some (endpoints ls)) (k : Capacity) : Backward g ls k := by
  apply backward_iff.mpr
  intro es q wire accepted
  refine Pending.realise ?_ (causal wire)
  intro r
  have proj := (compile_iff.mp ok).2.2 r
  obtain ⟨y,run⟩ := accepted r
  exact ⟨_,y,residual_root proj,(project_valid proj).2,run⟩

/-- Successful compilation suffices, independently of queue capacity,
    role participation in cycles, menu size, or any safety check. -/
theorem projected_correspondence {ls : Fin n → Local n L 0}
    (ok : compile g = some (endpoints ls)) (k : Capacity) :
    Forward g ls k ∧ Backward g ls k :=
  ⟨projected_forward ok k, projected_backward ok k⟩

theorem of_projection {ls : Fin n → Local n L 0}
    (proj : ∀ r, project g r = some (ls r)) (k : Capacity) :
    Forward g ls k ∧ Backward g ls k := by
  by_cases roles : Nonempty (Fin n)
  · obtain ⟨r⟩ := roles
    have p := proj r
    unfold project BinderPolicy.project at p
    split at p
    · contradiction
    rename_i h
    simp at h
    exact projected_correspondence (compile_iff.mpr ⟨h.1,h.2,proj⟩) k
  have impossible (e : Event n L) : False := by
    cases e with
    | connect c _ | disconnect c => exact roles ⟨c.sender⟩
    | data a => exact roles ⟨a.channel.sender⟩
  exact ⟨fun _ _ e _ _ _ => (impossible e).elim, fun _ _ e _ _ _ => (impossible e).elim⟩

private theorem compile_start (g : Global n L 0) (h : (compile g).isSome) :
    compile g = some (endpoints ((compile g).get h).start) := by
  have canonical (m) (eq : compile g = some m) : m = endpoints m.start := by
    unfold compile BinderPolicy.compile at eq
    split at eq <;> cases eq
    rfl
  exact (Option.some_get h).symm.trans (congrArg some (canonical _ (Option.some_get h).symm))

/-- Compile once and attach the two simulations without a search bound. -/
def verifiedCompile (g : Global n L 0) :
    Option {ls : Fin n → Local n L 0 // compile g = some (endpoints ls) ∧
      ∀ k, Forward g ls k ∧ Backward g ls k} :=
  if h : (compile g).isSome then
    some ⟨((compile g).get h).start,compile_start g h,projected_correspondence (compile_start g h)⟩
  else none

@[simp] theorem verifiedCompile_isSome :
    (verifiedCompile g).isSome = (compile g).isSome := by
  unfold verifiedCompile
  split <;> simp_all

end Mpst.Connection.Choreography
