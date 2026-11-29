import Mpst.Scoped.AsyncRefutation

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName : Type}

local notation "Act" => Action Role Label SortName
local notation "Linear" => Path (Action Role Label SortName)

def Action.OnChannel (action : Act) (key : Direction × Role) : Prop :=
  action.direction = key.1 ∧ action.peer = key.2

/-- A finite prefix of the actions seen on one channel in one direction.
Actions on other channels or in the opposite direction are ignored. -/
inductive ChannelPrefix (key : Direction × Role) : Linear → List Act → Prop where
  | empty : ChannelPrefix key path []
  | take : action.OnChannel key → ChannelPrefix key rest trace →
      ChannelPrefix key (.cons action rest) (action :: trace)
  | skip : ¬ action.OnChannel key → ChannelPrefix key rest trace →
      ChannelPrefix key (.cons action rest) trace

namespace ChannelPrefix

variable {key : Direction × Role}

theorem cons_off {action : Act} {rest : Linear} {trace : List Act} (off : ¬ action.OnChannel key) :
    ChannelPrefix key (.cons action rest) trace ↔ ChannelPrefix key rest trace := by
  refine ⟨?_, .skip off⟩
  intro recorded
  generalize h : Path.cons action rest = path at recorded
  cases recorded with
  | empty => exact .empty
  | take on tail =>
    obtain ⟨rfl, rfl⟩ := Path.cons_injective h
    exact (off on).elim
  | skip _ tail =>
    obtain ⟨rfl, rfl⟩ := Path.cons_injective h
    exact tail

theorem cons_on {action first : Act} {rest : Linear} {trace : List Act} (on : action.OnChannel key) :
    ChannelPrefix key (.cons action rest) (first :: trace) ↔
      first = action ∧ ChannelPrefix key rest trace := by
  refine ⟨?_, ?_⟩
  · intro recorded
    generalize h : Path.cons action rest = path at recorded
    cases recorded with
    | take _ tail =>
      obtain ⟨rfl, rfl⟩ := Path.cons_injective h
      exact ⟨rfl, tail⟩
    | skip off _ =>
      obtain ⟨rfl, rfl⟩ := Path.cons_injective h
      exact (off on).elim
  · rintro ⟨rfl, tail⟩
    exact .take on tail

theorem prepend_off {skipped : List Act} {rest : Linear} {trace : List Act}
    (off : ∀ action ∈ skipped, ¬ action.OnChannel key) :
    ChannelPrefix key (.prepend skipped rest) trace ↔ ChannelPrefix key rest trace := by
  induction skipped with
  | nil => exact Iff.rfl
  | cons first more ih =>
    exact (cons_off (off first List.mem_cons_self)).trans
      (ih (fun action member => off action (List.mem_cons_of_mem _ member)))

private theorem remove_off {action : Act} (off : ¬ action.OnChannel key) (skipped : List Act)
    {rest : Linear} {trace : List Act} :
    ChannelPrefix key (.prepend skipped (.cons action rest)) trace ↔
      ChannelPrefix key (.prepend skipped rest) trace := by
  induction skipped generalizing trace with
  | nil => exact cons_off off
  | cons first more ih =>
    by_cases on : first.OnChannel key
    · cases trace with
      | nil => exact ⟨fun _ => .empty, fun _ => .empty⟩
      | cons firstTrace tail =>
        rw [Path.prepend_cons, Path.prepend_cons, cons_on on, cons_on on, ih]
    · rw [Path.prepend_cons, Path.prepend_cons, cons_off on, cons_off on]
      exact ih

private theorem head_occurs {path : Linear} {first : Act} {tail : List Act}
    (records : ChannelPrefix key path (first :: tail)) :
    path.Occurs (fun action => action.OnChannel key) := by
  generalize shape : first :: tail = trace at records
  induction records with
  | empty => cases shape
  | take on _ _ => exact ⟨0, _, rfl, on⟩
  | skip _ _ ih =>
    obtain ⟨i, action, present, on⟩ := ih shape
    exact ⟨i + 1, action, present, on⟩

end ChannelPrefix

private theorem Action.off_channel_of_overtaken {early crossed : Act} {key : Direction × Role}
    (on : early.OnChannel key) (could : early.CanOvertake crossed) :
    ¬ crossed.OnChannel key := by
  intro also
  have direction := on.1.trans also.1.symm
  have peer := on.2.trans also.2.symm
  cases earlyDir : early.direction with
  | send =>
    have same : crossed.direction = .send := direction.symm.trans earlyDir
    simp [Action.CanOvertake, earlyDir, same, peer] at could
  | receive => simp [Action.CanOvertake, earlyDir, peer] at could

theorem Refines.channel_prefix_forward {key : Direction × Role} {left right : Linear} {trace : List Act}
    (related : Refines left right) (records : ChannelPrefix key left trace) :
    ChannelPrefix key right trace := by
  induction records generalizing right with
  | empty => exact .empty
  | take on _ ih =>
    obtain ⟨skipped, after, rfl, legal, _, next⟩ := related.step.match_of_cons
    have off := fun prior present => Action.off_channel_of_overtaken on (legal prior present)
    apply (ChannelPrefix.prepend_off off).mpr
    apply ChannelPrefix.take on
    exact (ChannelPrefix.prepend_off off).mp (ih next)
  | skip off _ ih =>
    obtain ⟨skipped, after, rfl, _, _, next⟩ := related.step.match_of_cons
    exact (ChannelPrefix.remove_off off skipped).mpr (ih next)

private theorem Refines.channel_prefix_backward_of_occurs {key : Direction × Role}
    {first : Act} {tail : List Act}
    (liftTail : ∀ {left right : Linear}, Refines left right →
      ChannelPrefix key right tail → ChannelPrefix key left tail)
    {left right : Linear} (related : Refines left right) (records : ChannelPrefix key right (first :: tail))
    (index : Nat) {seen : Act} (found : left.atIndex index = some seen) (on : seen.OnChannel key) :
    ChannelPrefix key left (first :: tail) := by
  induction index generalizing left right with
  | zero =>
    rw [Path.eq_cons found] at related ⊢
    obtain ⟨skipped, after, rfl, legal, _, next⟩ := related.step.match_of_cons
    have off := fun prior present => Action.off_channel_of_overtaken on (legal prior present)
    obtain ⟨rfl, channels⟩ := (ChannelPrefix.cons_on on).mp ((ChannelPrefix.prepend_off off).mp records)
    exact .take on (liftTail next ((ChannelPrefix.prepend_off off).mpr channels))
  | succ index ih =>
    cases related.step with
    | «end» => cases found
    | matchAction action skipped left right legal _ next =>
      by_cases active : action.OnChannel key
      · have off := fun prior present => Action.off_channel_of_overtaken active (legal prior present)
        obtain ⟨rfl, channels⟩ := (ChannelPrefix.cons_on active).mp ((ChannelPrefix.prepend_off off).mp records)
        exact .take active (liftTail next ((ChannelPrefix.prepend_off off).mpr channels))
      · exact .skip active (ih next ((ChannelPrefix.remove_off active skipped).mp records) found)

theorem Refines.channel_prefix_backward {key : Direction × Role} {left right : Linear} {trace : List Act}
    (related : Refines left right) (records : ChannelPrefix key right trace) :
    ChannelPrefix key left trace := by
  induction trace generalizing left right with
  | nil => exact .empty
  | cons first tail ih =>
    obtain ⟨index, action, present, on⟩ := (related.sameActions key.1 key.2).mpr records.head_occurs
    exact related.channel_prefix_backward_of_occurs (fun next tailRecords => ih next tailRecords)
      records index present on

/-- An asynchronous refinement preserves all finite projections of sends
and receives separately for each peer, including payload signatures. -/
theorem Refines.channel_prefix_iff {key : Direction × Role} {left right : Linear} {trace : List Act}
    (related : Refines left right) : ChannelPrefix key left trace ↔ ChannelPrefix key right trace :=
  ⟨related.channel_prefix_forward, related.channel_prefix_backward⟩

end Mpst.Scoped.Local.Async
