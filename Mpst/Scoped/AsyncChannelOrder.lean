import Mpst.Scoped.AsyncMatchedPrefix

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

/-- Any channel prefix already present in the finite history survives
appending an arbitrary suffix. -/
theorem extend_history {history : List Act} {trace : List Act}
    (recorded : ChannelPrefix key (Path.prepend history .end) trace) (tail : Linear) :
    ChannelPrefix key (Path.prepend history tail) trace := by
  classical
  induction history generalizing trace with
  | nil =>
    change ChannelPrefix key .end trace at recorded
    generalize same : (Path.end : Linear) = path at recorded
    cases recorded with
    | empty => exact .empty
    | take _ _ | skip _ _ => cases congrArg (fun path : Linear => path.atIndex 0) same
  | cons first rest ih =>
    by_cases on : first.OnChannel key
    · cases trace with
      | nil => exact .empty
      | cons action trace =>
        obtain ⟨rfl, continues⟩ := (cons_on on).mp recorded
        exact .take on (ih continues)
    · exact .skip on (ih ((cons_off on).mp recorded))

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

/-- A recorded channel action occurs with its full signature in the path. -/
theorem mem_occurs {path : Linear} {trace : List Act} {action : Act}
    (records : ChannelPrefix key path trace) (present : action ∈ trace) :
    action.OnChannel key ∧ path.Occurs (· = action) := by
  induction records with
  | empty => cases present
  | take on _ ih =>
    rcases List.mem_cons.mp present with rfl | later
    · exact ⟨on, Path.occurs_cons.mpr (.inl rfl)⟩
    · obtain ⟨onChannel, occurs⟩ := ih later
      exact ⟨onChannel, Path.occurs_cons.mpr (.inr occurs)⟩
  | skip _ _ ih =>
    obtain ⟨onChannel, occurs⟩ := ih present
    exact ⟨onChannel, Path.occurs_cons.mpr (.inr occurs)⟩

private theorem head_occurs {path : Linear} {first : Act} {tail : List Act}
    (records : ChannelPrefix key path (first :: tail)) :
    path.Occurs (fun action => action.OnChannel key) := by
  obtain ⟨on, index, _, present, rfl⟩ := records.mem_occurs List.mem_cons_self
  exact ⟨index, _, present, on⟩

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

/-- A finite match consumes exactly the performed prefix of each channel.
The unmatched actions give the exact remaining sequence on that channel. -/
theorem Refinement.MatchesPrefix.channel_messages_eq [DecidableEq Role] {Message : Type}
    {performed tested pending : List Act} (matched : Refinement.MatchesPrefix performed tested pending)
    (key : Direction × Role) (signature : Act → Message) :
    let pick := fun action : Act => if action.direction = key.1 ∧ action.peer = key.2 then some (signature action) else none
    tested.filterMap pick = performed.filterMap pick ++ pending.filterMap pick := by
  let pick := fun action : Act => if action.direction = key.1 ∧ action.peer = key.2 then some (signature action) else none
  change tested.filterMap pick = performed.filterMap pick ++ pending.filterMap pick
  induction matched with
  | empty => rfl
  | advance action skipped later legal _ ih =>
    by_cases on : action.OnChannel key
    · have away : skipped.filterMap pick = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro message member
        obtain ⟨prior, present, selected⟩ := List.mem_filterMap.mp member
        have off : ¬ (prior.direction = key.1 ∧ prior.peer = key.2) :=
          Action.off_channel_of_overtaken on (legal prior present)
        simp [pick, off] at selected
      have picked : pick action = some (signature action) := ite_eq_left on
      simp only [List.filterMap_append, List.filterMap_cons, picked, away, List.nil_append, List.cons_append] at ih ⊢
      exact congrArg (signature action :: ·) ih
    · have picked : pick action = none := ite_eq_right on
      simpa only [List.filterMap_append, List.filterMap_cons, picked] using ih

/-- If the next send has no legal match, appending its signature to the
already performed sends produces a sequence outside the tester's FIFO prefix. -/
theorem Refinement.MatchesPrefix.send_not_prefix_of_blocked [DecidableEq Role]
    {performed tested pending : List Act} (matched : Refinement.MatchesPrefix performed tested pending)
    {peer : Role} {label : Label} {sorts : List SortName}
    (blocked : ¬ ∃ skipped later, pending = skipped ++ ⟨.send, peer, label, sorts⟩ :: later ∧
      ∀ prior ∈ skipped, (⟨.send, peer, label, sorts⟩ : Act).CanOvertake prior) :
    let pick := fun action : Act =>
      if action.direction = .send ∧ action.peer = peer then some (action.label, action.sorts) else none
    ¬ (performed.filterMap pick ++ [(label, sorts)]) <+: tested.filterMap pick := by
  let pick := fun action : Act =>
    if action.direction = .send ∧ action.peer = peer then some (action.label, action.sorts) else none
  change ¬ (performed.filterMap pick ++ [(label, sorts)]) <+: tested.filterMap pick
  rintro ⟨tail, expanded⟩
  have balance : tested.filterMap pick = performed.filterMap pick ++ pending.filterMap pick :=
    matched.channel_messages_eq (.send, peer) (fun action => (action.label, action.sorts))
  rw [balance, List.append_assoc] at expanded
  have head : pending.filterMap pick = (label, sorts) :: tail :=
    (List.append_cancel_left expanded).symm
  obtain ⟨skipped, selected, later, shape, invisible, picked, _⟩ :=
    List.filterMap_eq_cons_iff.mp head
  have same : selected = (⟨.send, peer, label, sorts⟩ : Act) := by
    obtain ⟨direction, actor, actualLabel, actualSorts⟩ := selected
    have fields : (direction = .send ∧ actor = peer) ∧ (actualLabel = label ∧ actualSorts = sorts) := by
      simpa [pick] using picked
    obtain ⟨⟨rfl, rfl⟩, rfl, rfl⟩ := fields
    rfl
  subst selected
  apply blocked ⟨skipped, later, shape, ?_⟩
  intro prior member
  have off : ¬ (prior.direction = .send ∧ prior.peer = peer) := by
    simpa [pick] using invisible prior member
  cases direction : prior.direction with
  | receive => exact .inl direction
  | send => exact .inr (fun equal => off ⟨direction, equal.symm⟩)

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

private theorem ChannelPrefix.exists_singleton_of_occurs {key : Direction × Role} {path : Linear}
    (occurs : path.Occurs (fun action => action.OnChannel key)) :
    ∃ action, ChannelPrefix key path [action] := by
  obtain ⟨index, action, present, active⟩ := occurs
  induction index generalizing path with
  | zero =>
    rw [Path.eq_cons present]
    exact ⟨action, .take active .empty⟩
  | succ index ih =>
    cases first : path.atIndex 0 with
    | none => rw [Path.eq_end first] at present; cases present
    | some head =>
      rw [Path.eq_cons first]
      by_cases sends : head.OnChannel key
      · exact ⟨head, .take sends .empty⟩
      · obtain ⟨next, records⟩ := ih (path := path.tail) present
        exact ⟨next, .skip sends records⟩

private theorem sameActions_of_channel_prefixes {left right : Linear}
    (same : ∀ key trace, ChannelPrefix key left trace ↔ ChannelPrefix key right trace) :
    SameActions left right := by
  intro direction peer
  constructor
  · intro present
    obtain ⟨action, record⟩ := ChannelPrefix.exists_singleton_of_occurs (key := (direction, peer)) present
    exact ((same (direction, peer) [action]).mp record).head_occurs
  · intro present
    obtain ⟨action, record⟩ := ChannelPrefix.exists_singleton_of_occurs (key := (direction, peer)) present
    exact ((same (direction, peer) [action]).mpr record).head_occurs

private theorem channel_prefixes_after_match {action : Act} {skipped : List Act} {left right : Linear}
    (legal : ∀ prior ∈ skipped, action.CanOvertake prior)
    (same : ∀ key trace, ChannelPrefix key (.cons action left) trace ↔
      ChannelPrefix key (.prepend skipped (.cons action right)) trace) :
    ∀ key trace, ChannelPrefix key left trace ↔ ChannelPrefix key (.prepend skipped right) trace := by
  intro key trace
  by_cases on : action.OnChannel key
  · have off := fun prior present => Action.off_channel_of_overtaken on (legal prior present)
    have aligned := same key (action :: trace)
    rw [ChannelPrefix.cons_on on, ChannelPrefix.prepend_off off, ChannelPrefix.cons_on on] at aligned
    rw [ChannelPrefix.prepend_off off]
    exact ⟨fun kept => (aligned.mp ⟨rfl, kept⟩).2, fun kept => (aligned.mpr ⟨rfl, kept⟩).2⟩
  · have aligned := same key trace
    rwa [ChannelPrefix.cons_off on, ChannelPrefix.remove_off on skipped] at aligned

private theorem ChannelPrefix.split_first {key : Direction × Role} {path : Linear} {action : Act}
    (records : ChannelPrefix key path [action]) :
    ∃ skipped suffix, path = Path.prepend skipped (.cons action suffix) ∧
      ∀ prior ∈ skipped, ¬ prior.OnChannel key := by
  generalize shape : [action] = trace at records
  induction records with
  | empty => cases shape
  | take on rest =>
    cases shape
    exact ⟨[], _, rfl, by simp⟩
  | @skip remainder trace prior off rest ih =>
    obtain ⟨skipped, suffix, rfl, avoids⟩ := ih shape
    refine ⟨prior :: skipped, suffix, rfl, ?_⟩
    intro other present
    rcases List.mem_cons.mp present with rfl | later
    · exact off
    · exact avoids other later

/-- For a path consisting of sends, equality of finite channel prefixes
suffices for asynchronous refinement. The first send can pass any
action preceding its first projected occurrence on its own channel. -/
theorem Refines.of_send_channel_prefixes {left right : Linear}
    (sends : ∀ index action, left.atIndex index = some action → action.direction = .send)
    (same : ∀ key trace, ChannelPrefix key left trace ↔ ChannelPrefix key right trace) :
    Refines left right := by
  let related (left right : Linear) :=
    (∀ index action, left.atIndex index = some action → action.direction = .send) ∧
      (∀ key trace, ChannelPrefix key left trace ↔ ChannelPrefix key right trace)
  apply Refines.coinduct related ?_ left right ⟨sends, same⟩
  rintro first last ⟨onlySends, channels⟩
  cases seen : first.atIndex 0 with
  | none =>
    have ends := Path.eq_end seen
    have lastEnds : last.atIndex 0 = none := by
      cases head : last.atIndex 0 with
      | none => rfl
      | some action =>
        obtain ⟨_, _, impossible, _⟩ := (sameActions_of_channel_prefixes channels action.direction action.peer).mpr
          ⟨0, action, head, rfl, rfl⟩
        rw [ends] at impossible
        cases impossible
    rw [ends, Path.eq_end lastEnds]
    exact .end
  | some action =>
    have recorded : ChannelPrefix (action.direction, action.peer) first [action] := by
      rw [Path.eq_cons seen]
      exact .take ⟨rfl, rfl⟩ .empty
    obtain ⟨skipped, suffix, shape, off⟩ := ((channels _ _).mp recorded).split_first
    have legal : ∀ prior ∈ skipped, action.CanOvertake prior := by
      intro prior present
      have send := onlySends 0 action seen
      have notOn := off prior present
      rw [Action.CanOvertake, send]
      cases dir : prior.direction with
      | receive => exact .inl rfl
      | send => exact .inr (fun peer => notOn ⟨dir.trans send.symm, peer.symm⟩)
    have continues := channel_prefixes_after_match legal (Path.eq_cons seen ▸ shape ▸ channels)
    rw [Path.eq_cons seen, shape]
    exact .matchAction action skipped first.tail suffix legal
      (fun _ => sameActions_of_channel_prefixes continues)
      ⟨fun index step taken => onlySends (index + 1) step taken, continues⟩

private theorem Refinement.MatchesPrefix.first_match {action : Act} {performed tested pending : List Act}
    (matched : Refinement.MatchesPrefix (action :: performed) tested pending) :
    ∃ skipped later, tested = skipped ++ action :: later ∧
      (∀ early ∈ skipped, action.CanOvertake early) ∧
      Refinement.MatchesPrefix performed (skipped ++ later) pending := by
  cases matched with
  | advance _ _ _ legal rest => exact ⟨_, _, rfl, legal, rest⟩

private def MatchesEveryPrefix (left right : Linear) : Prop :=
  ∀ performed remaining, left = Path.prepend performed remaining →
    ∃ tested pending suffix, right = Path.prepend tested suffix ∧
      Refinement.MatchesPrefix performed tested pending

/-- A SISO refinement amounts to legal matching of every finite left
prefix, with equal FIFO projections in both directions. Equality of
the projections enforces the continuation action-set check. -/
theorem refines_iff_finite_matches_and_channel_prefixes {left right : Linear} :
    Refines left right ↔
      (∀ performed remaining, left = Path.prepend performed remaining →
        ∃ tested pending suffix, right = Path.prepend tested suffix ∧
          Refinement.MatchesPrefix performed tested pending) ∧
      (∀ key trace, ChannelPrefix key left trace ↔ ChannelPrefix key right trace) := by
  constructor
  · intro related
    refine ⟨fun performed remaining exposes => ?_, fun _ _ => related.channel_prefix_iff⟩
    obtain ⟨tested, pending, suffix, rightEq, matched, _⟩ := (exposes ▸ related).exists_prefix_match
    exact ⟨tested, pending, suffix, rightEq, matched⟩
  · let safe (left right : Linear) := MatchesEveryPrefix left right ∧
        ∀ key trace, ChannelPrefix key left trace ↔ ChannelPrefix key right trace
    intro initial
    apply Refines.coinduct safe ?_ left right initial
    intro first last ⟨finiteMatches, same⟩
    cases observation : first.atIndex 0 with
    | none =>
      have leftEnds := Path.eq_end observation
      have rightEnds : last = .end := by
        cases head : last.atIndex 0 with
        | none => exact Path.eq_end head
        | some action =>
          have rightHas : last.Occurs (fun found => found.OnChannel (action.direction, action.peer)) :=
            ⟨0, action, head, rfl, rfl⟩
          obtain ⟨_, _, impossible, _⟩ :=
            (sameActions_of_channel_prefixes same action.direction action.peer).mpr rightHas
          rw [leftEnds] at impossible
          cases impossible
      rw [leftEnds, rightEnds]
      exact .end
    | some action =>
      obtain ⟨tested, pending, suffix, rightEq, matched⟩ :=
        finiteMatches [action] first.tail (Path.eq_cons observation)
      obtain ⟨skipped, later, split, legal, _⟩ := matched.first_match
      have rightShape : last = Path.prepend skipped (Path.cons action (Path.prepend later suffix)) := by
        rw [rightEq, split, Path.prepend_append, Path.prepend_cons]
      let residual := Path.prepend later suffix
      have continues := channel_prefixes_after_match legal (Path.eq_cons observation ▸ rightShape ▸ same)
      have matching : MatchesEveryPrefix first.tail (Path.prepend skipped residual) := by
        intro performed remaining exposes
        have leftShape : first = Path.prepend (action :: performed) remaining := by
          rw [Path.eq_cons observation, exposes, Path.prepend_cons]
        obtain ⟨all, pending, tail, allEq, allMatches⟩ := finiteMatches _ _ leftShape
        obtain ⟨crossed, after, allSplit, permitted, rest⟩ := allMatches.first_match
        have alternative : last = Path.prepend crossed (Path.cons action (Path.prepend after tail)) := by
          rw [allEq, allSplit, Path.prepend_append, Path.prepend_cons]
        obtain ⟨rfl, aligned⟩ := Path.matching_prefix_unique action legal permitted (rightShape.symm.trans alternative)
        refine ⟨skipped ++ after, pending, tail, ?_, rest⟩
        rw [Path.prepend_append, ← aligned]
      rw [Path.eq_cons observation, rightShape]
      exact .matchAction action skipped first.tail residual legal
        (fun _ => sameActions_of_channel_prefixes continues) ⟨matching, continues⟩

/-- A failed action-set check at a legal match already witnesses a
disagreement on finite FIFO channel projections before the match. -/
theorem channel_disagreement_of_lost_action {action : Act} {skipped : List Act} {left right : Linear}
    (legal : ∀ prior ∈ skipped, action.CanOvertake prior)
    (lost : ¬ SameActions left (.prepend skipped right)) :
    ∃ key trace, ¬ (ChannelPrefix key (.cons action left) trace ↔
      ChannelPrefix key (.prepend skipped (.cons action right)) trace) := by
  classical
  apply Classical.byContradiction
  intro agrees
  have exactOnEveryChannel (key : Direction × Role) (trace : List Act) :
      ChannelPrefix key (.cons action left) trace ↔
        ChannelPrefix key (.prepend skipped (.cons action right)) trace := by
    exact Classical.byContradiction (fun disagreement => agrees ⟨key, trace, disagreement⟩)
  exact lost (sameActions_of_channel_prefixes (channel_prefixes_after_match legal exactOnEveryChannel))

private theorem ChannelPrefix.finite_cut {key : Direction × Role} {path : Linear} {trace : List Act}
    (recorded : ChannelPrefix key path trace) :
    ∃ actions tail, path = Path.prepend actions tail ∧ ChannelPrefix key (Path.prepend actions .end) trace := by
  induction recorded with
  | empty => exact ⟨[], _, rfl, .empty⟩
  | take on _ ih =>
    obtain ⟨actions, tail, rfl, keeps⟩ := ih
    exact ⟨_ :: actions, tail, rfl, .take on keeps⟩
  | skip off _ ih =>
    obtain ⟨actions, tail, rfl, keeps⟩ := ih
    exact ⟨_ :: actions, tail, rfl, .skip off keeps⟩

private theorem Refinement.MatchesPrefix.channel_prefix_forward
    {performed tested pending trace : List Act} {key : Direction × Role} {tail : Linear}
    (matched : Refinement.MatchesPrefix performed tested pending)
    (recorded : ChannelPrefix key (Path.prepend performed .end) trace) :
    ChannelPrefix key (Path.prepend tested tail) trace := by
  induction matched generalizing trace with
  | empty tested =>
    cases trace with
    | nil => exact .empty
    | cons first rest =>
      obtain ⟨_, _, impossible, _⟩ := recorded.head_occurs
      cases impossible
  | @advance action skipped later consumed pending legal _ ih =>
    rw [Path.prepend_append, Path.prepend_cons]
    have through {record : List Act} (found : ChannelPrefix key (Path.prepend consumed .end) record) :
        ChannelPrefix key (Path.prepend skipped (Path.prepend later tail)) record := by
      rw [← Path.prepend_append]
      exact ih found
    change ChannelPrefix key (.cons action _) trace at recorded
    by_cases on : action.OnChannel key
    · have off := fun prior member => Action.off_channel_of_overtaken on (legal prior member)
      cases trace with
      | nil => exact .empty
      | cons first rest =>
        obtain ⟨rfl, suffix⟩ := (ChannelPrefix.cons_on on).mp recorded
        exact (ChannelPrefix.prepend_off off).mpr
          (.take on ((ChannelPrefix.prepend_off off).mp (through suffix)))
    · exact (ChannelPrefix.remove_off on skipped).mpr (through ((ChannelPrefix.cons_off on).mp recorded))

private theorem channel_prefix_forward_of_finite_matches {left right : Linear}
    (finiteMatches : MatchesEveryPrefix left right) :
    ∀ key trace, ChannelPrefix key left trace → ChannelPrefix key right trace := by
  intro key trace recorded
  obtain ⟨actions, tail, expresses, kept⟩ := recorded.finite_cut
  obtain ⟨tested, pending, suffix, starts, matched⟩ := finiteMatches actions tail expresses
  rw [starts]
  exact matched.channel_prefix_forward kept

/-- A failed refinement either has a finite left prefix that cannot be
legally matched, or has a right FIFO prefix absent on the left. Legal
matching already preserves every left channel prefix. -/
theorem not_refines_iff_finite_failure {left right : Linear} :
    ¬ Refines left right ↔
      (∃ performed remaining, left = Path.prepend performed remaining ∧
        ¬ ∃ tested pending suffix, right = Path.prepend tested suffix ∧
          Refinement.MatchesPrefix performed tested pending) ∨
      (∃ key trace, ChannelPrefix key right trace ∧ ¬ ChannelPrefix key left trace) := by
  classical
  constructor
  · intro fails
    by_cases prefixMatches : MatchesEveryPrefix left right
    · right
      apply Classical.byContradiction
      intro noMissing
      apply fails
      refine refines_iff_finite_matches_and_channel_prefixes.mpr ⟨prefixMatches, fun key trace => ?_⟩
      exact ⟨channel_prefix_forward_of_finite_matches prefixMatches key trace, fun recorded =>
        Classical.byContradiction (fun missing => noMissing ⟨key, trace, recorded, missing⟩)⟩
    · left
      apply Classical.byContradiction
      intro noFailure
      apply prefixMatches
      intro performed remaining exposes
      exact Classical.byContradiction (fun missing => noFailure ⟨performed, remaining, exposes, missing⟩)
  · rintro (⟨performed, remaining, exposes, missing⟩ | ⟨key, trace, present, missing⟩) related
    · exact missing ((refines_iff_finite_matches_and_channel_prefixes.mp related).1 performed remaining exposes)
    · exact missing (related.channel_prefix_backward present)

end Mpst.Scoped.Local.Async
