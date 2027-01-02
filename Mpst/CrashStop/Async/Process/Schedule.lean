import Mpst.Process.Async.Schedule
import Mpst.CrashStop.Async.Safety.Fidelity

namespace Mpst.CrashStop.Async.Network

variable {n : Nat} {L S : Type} {V : S → Type} {R : Fin n → Prop}
  {s t : Network n L V}

abbrev Event (n : Nat) (L : Type) {S : Type} (V : S → Type) :=
  Cfsm.Event n (Option (Process.Message L V))

/-- Schedule the non-crashing suffix. A receive of none is detection,
    never a message enqueued by a sender. -/
inductive Scheduled : Event n L V → Network n L V → Network n L V → Prop where
  | send {s : Network n L V} {c : Cfsm.Channel n} {a b} {m : Process.Message L V} :
      s.program c.sender = some a → Process.Step c.receiver (tag m) .send a b →
      Scheduled ⟨.send,c,some m⟩ s ((s.advance c.sender b).write c
        ((s.queue c).map (· ++ [m])))
  | recv {s : Network n L V} {c : Cfsm.Channel n} {a b rest} {m : Process.Message L V} :
      s.program c.receiver = some a → s.queue c = some (m :: rest) →
      Process.Step c.sender (tag m) .receive a b →
      Scheduled ⟨.receive,c,some m⟩ s ((s.advance c.receiver b).write c (some rest))
  | detect {s : Network n L V} {c : Cfsm.Channel n} {a b} :
      s.program c.sender = none → s.program c.receiver = some a →
      s.queue c = some [] → Process.Step c.sender signal .receive a b →
      Scheduled ⟨.receive,c,none⟩ s (s.advance c.receiver b)

def action (e : Event n L V) : Action n L S :=
  match e.message with
  | none => .detect e.channel
  | some m => match e.direction with
    | .send => .send e.channel m.erase
    | .receive => .recv e.channel m.erase

theorem Scheduled.reduces {e} (h : Scheduled e s t) : Reduces R (action e) s t := by
  cases h with
  | send a b => exact .send a b
  | recv a b c => exact .recv a b c
  | detect a b c d => exact .detect a b c d

theorem unique : Cfsm.ReceiveUnique (Scheduled (n := n) (L := L) (V := V)) := by
  intro s t u c m k a b
  cases a <;> cases b <;> grind

private theorem actor {e} (move : Scheduled e s t) :
    ∃ a b m, s.program e.subject = some a ∧
      Process.Step (match e.direction with | .send => e.channel.receiver | .receive => e.channel.sender) m e.direction a b := by
  cases move with
  | send a b => exact ⟨_,_,_,a,b⟩
  | recv a _ b | detect _ a _ b => exact ⟨_,_,_,a,b⟩

theorem Scheduled.idle {e r} (move : Scheduled e s t) (ne : r ≠ e.subject) :
    t.program r = s.program r := by
  cases move <;> simp [Cfsm.Event.subject] at ne <;> simp [advance,write,replaceAt,ne]

theorem Scheduled.head {e} {c : Cfsm.Channel n} {m rest} (move : Scheduled e s t)
    (q : s.queue c = some (m :: rest)) (ne : e ≠ ⟨.receive,c,some m⟩) :
    ∃ more, t.queue c = some (m :: (rest ++ more)) := by
  cases move with
  | @send _ d _ _ k =>
    by_cases eq : c = d
    · subst d; exact ⟨[k],by simp [write,replaceAt,q]⟩
    · exact ⟨[],by simp [write,advance,replaceAt,eq,q]⟩
  | @recv _ d _ _ _ _ _ front _ =>
    have diff : c ≠ d := by grind
    exact ⟨[],by simp [write,advance,replaceAt,diff,q]⟩
  | detect => exact ⟨[],by simpa [advance] using q⟩

private theorem separate {u : Network n L V} {e f} (a : Scheduled e s t) (b : Scheduled f s u)
    (miss : ¬ e.Serves f) : f.subject ≠ e.subject := by
  intro eq
  obtain ⟨_,_,_,on,p⟩ := actor a
  obtain ⟨_,_,_,on',q⟩ := actor b
  rw [eq] at on'
  cases Option.some.inj (on.symm.trans on')
  obtain ⟨dir,peer⟩ := p.direction_peer q
  have key := Cfsm.Event.key_of_subject_peer dir eq.symm peer
  obtain ⟨_,ch⟩ := Prod.mk.inj key
  apply miss
  refine ⟨dir,ch,?_⟩
  rcases e with ⟨d,c,m⟩
  rcases f with ⟨d',c',m'⟩
  intro r
  change d' = _ at r
  change d = d' at dir
  change c = c' at ch
  subst_vars
  exact unique a b

theorem persistent : Cfsm.Persistent (Scheduled (n := n) (L := L) (V := V)) := by
  intro s t u e f move pending miss
  have idle := move.idle (separate move pending miss)
  cases pending with
  | send on out => exact ⟨_,.send (idle.trans on) out⟩
  | recv on front inp =>
    obtain ⟨_,q⟩ := move.head front (by intro eq; subst e; exact miss ⟨rfl,rfl,fun _ => rfl⟩)
    exact ⟨_,.recv (idle.trans on) q inp⟩
  | @detect _ c _ _ dead on empty inp =>
    have stopped : t.program c.sender = none := by
      obtain ⟨_,_,_,atRole,_⟩ := actor move
      exact (move.idle (by grind)).trans dead
    have still : t.queue c = some [] := by
      cases move <;> simp only [write,advance,replaceAt] <;> grind
    exact ⟨_,.detect stopped (idle.trans on) still inp⟩

end Mpst.CrashStop.Async.Network
