import Mpst.CrashStop.Sync.Semantics

namespace Mpst.CrashStop.Sync

variable {n : Nat} {Label SortName A M : Type} {Value : SortName → Type}

def classicalPolicy (n : Nat) (Label : Type) : Policy n Label := ⟨fun _ => True, none⟩

def live (s : Fin n → A) : Network n A := fun i => some (s i)

/-- All successors of an embedded state are embedded classical successors. -/
theorem classical_iff {view : M → Label × List SortName} {finished : A → Prop}
    {move : Direction → Fin n → M → A → A → Prop} {e s t} :
    Reduction (classicalPolicy n Label) view finished move e (live s) t ↔
      ∃ c m u, e = .transmit c m ∧ t = live u ∧ Process.Sync.Rendezvous move c m s u := by
  constructor
  · intro h
    cases h with
    | @deliver c _ m a b a' b' _ ha hb send recv =>
      simp [live] at ha hb
      subst a b
      let u := fun i => if i = c.receiver then b' else if i = c.sender then a' else s i
      refine ⟨c, m, u, rfl, ?_, ?_, ?_, ?_⟩
      · funext i
        simp only [live, put, u]
        grind
      · simpa [u, c.distinct] using send
      · simpa [u] using recv
      · intro i x y
        simp [u, x, y]
    | loss _ _ impossible _ => cases impossible
    | crash unreliable _ _ => exact False.elim (unreliable trivial)
    | detect _ _ impossible _ _ => cases impossible
  · rintro ⟨c, m, u, rfl, rfl, h⟩
    have eq : live u = put (put (live s) c.sender (some (u c.sender))) c.receiver
        (some (u c.receiver)) := by
      funext i
      by_cases x : i = c.receiver
      · simp [live, put, x]
      by_cases y : i = c.sender
      · simp [live, put, y, c.distinct]
      simp [live, put, x, y, h.idle i y x]
    rw [eq]
    exact .deliver (by simp [classicalPolicy]) rfl rfl h.send h.receive

theorem step_classical_iff {s : Process.Programs n Label Value} {e t} :
    step (classicalPolicy n Label) e (live s) t ↔
      ∃ c m u, e = .transmit c m ∧ t = live u ∧ Process.Sync.step (c, m) s u :=
  classical_iff

theorem typeStep_classical_iff {s : Scoped.Async.Endpoints n Label SortName} {e t} :
    typeStep (classicalPolicy n Label) e (live s) t ↔
      ∃ c m u, e = .transmit c m ∧ t = live u ∧ Process.Sync.typeStep (c, m) s u :=
  classical_iff

end Mpst.CrashStop.Sync
