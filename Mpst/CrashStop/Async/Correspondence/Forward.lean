import Mpst.CrashStop.Async.Removal.CrashRetention
import Mpst.CrashStop.Async.Correspondence.Reverse

namespace Mpst.CrashStop.Async.Protocol.Committed

variable {n : Nat} {Label SortName : Type} [DecidableEq Label] [DecidableEq SortName]
  {R : Fin n → Prop} {f : Failed n} {g h : Runtime n Label SortName 0}
  {s t : Config n Label SortName} {e : Action n Label SortName}
  {trace : List (Action n Label SortName)}

theorem forward_valid (shape : Shape R f false g) (valid : Valid g) : ForwardAt R f g :=
  ⟨shape.tagged, crash_ready_valid shape valid, fun _ ord => ordinary_forward shape valid ord⟩

/-- The configuration determines the exact action in the forward direction,
    including crashes. The reverse direction asks for a common successor
    action because a subtype may narrow a sender's menu. -/
structure Corresponds (R : Fin n → Prop) (f : Failed n) (g : Runtime n Label SortName 0)
    (s : Config n Label SortName) : Prop where
  forward : ∀ ⦃e t⦄, Step R e s t →
    ∃ h, transition R e (f, g) (after f e, h) ∧ Associated (after f e) h t
  reverse : ∀ ⦃e h⦄, Reduces R f e g h →
    ∃ d u t, Ordinary d ∧ Reduces R f d g u ∧ Step R d s t ∧ Associated f u t

/-- Operational correspondence for the committed semantics at any
    well-formed runtime state, including states with buffered messages. -/
theorem operational_correspondence (shape : Shape R f false g) (valid : Valid g)
    (ok : Associated f g s) : Corresponds R f g s :=
  ⟨fun _ _ step => (forward_valid shape valid).step ok step,
    fun _ _ step => reverse_correspondence shape valid ok step⟩

/-- The same relation holds at the end of every finite implementation
    run, with the complete event sequence preserved. -/
theorem correspondence_run (shape : Shape R f false g) (valid : Valid g)
    (ok : Associated f g s) (run : Run (Step R) trace s t) :
    ∃ f' h, Run (transition R) trace (f, g) (f', h) ∧
      Associated f' h t ∧ Corresponds R f' h t := by
  obtain ⟨_, _, path, next⟩ := forward_run
    (fun _ _ _ path => forward_valid (shape.run path) (valid.run path)) ok run
  exact ⟨_, _, path, next, operational_correspondence (shape.run path) (valid.run path) next⟩

variable {reliable : Fin n → Bool} {source : Global n Label SortName 0}

/-- Start each FIFO empty and use the executable per-role projector. -/
def initialConfig (reliable : Fin n → Bool) (source : Global n Label SortName 0) :
    Config n Label SortName :=
  ⟨fun r => Protocol.project reliable r source, fun _ => some []⟩

structure Checked (reliable : Fin n → Bool) (source : Global n Label SortName 0) : Prop where
  guarded : source.guarded
  distinct : source.distinctLabels
  handlers : covered reliable source
  projected : ∀ r, (Protocol.project reliable r source).isSome

theorem Checked.exact (ok : Checked reliable source) :
    Exact (fun _ => false) (Scoped.Async.initial source) (initialConfig reliable source) := by
  have present (r) : Protocol.project reliable r source ≠ none :=
    Option.isSome_iff_ne_none.mp (ok.projected r)
  constructor
  · intro r; simp [initialConfig, present r]
  · intro r _
    simp [initialConfig, initial_eq, Protocol.project, ok.guarded, ok.distinct, ok.handlers]
  · intro d; simp [initialConfig, present]
  · exact (initial_shape ok.handlers).empty_queues (fun _ _ => rfl)

/-- Reachability supplies all syntactic invariants. Association may use
    any refinement at the reached state. -/
theorem Checked.reachable (ok : Checked reliable source)
    (path : Run (transition (fun i => reliable i)) trace
      (fun _ => false, Scoped.Async.initial source) (f, h))
    (assoc : Associated f h s) : Corresponds (fun i => reliable i) f h s :=
  operational_correspondence (reachable_shape ok.handlers path)
    ((valid_initial.mpr ⟨ok.guarded, ok.distinct⟩).run path) assoc

theorem Checked.correspondence (ok : Checked reliable source) :
    Corresponds (fun i => reliable i) (fun _ => false) (Scoped.Async.initial source)
      (initialConfig reliable source) :=
  ok.reachable .empty ok.exact.associated

/-- End-to-end version for any implementation refining the checked
    source projections. The empty run gives initial correspondence. -/
theorem Checked.run (ok : Checked reliable source)
    (implementation : Refines s (initialConfig reliable source))
    (run : Run (Step (fun i => reliable i)) trace s t) :
    ∃ f h, Run (transition (fun i => reliable i)) trace
        (fun _ => false, Scoped.Async.initial source) (f, h) ∧
      Associated f h t ∧ Corresponds (fun i => reliable i) f h t :=
  correspondence_run (initial_shape ok.handlers) (valid_initial.mpr ⟨ok.guarded, ok.distinct⟩)
    ⟨_, ok.exact, implementation⟩ run

end Mpst.CrashStop.Async.Protocol.Committed
