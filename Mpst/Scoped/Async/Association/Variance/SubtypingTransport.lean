import Mpst.Scoped.Async.Association.Variance.LocalSubtyping
import Mpst.Scoped.Async.Pruning.Schedule

namespace Mpst.Scoped.Local.Async

open Mpst.Scoped.Async.Association (ListRelated PayloadSubsort)

variable {Role Label SortName A B C : Type}

local notation "Act" => Action Role Label SortName
local notation "Linear" => Path Act

variable (subsort : SortName → SortName → Prop)

/-- Line up the actions of two paths without permuting their positions. -/
def Path.Subsorts (first last : Linear) : Prop :=
  ∀ index, match first.atIndex index, last.atIndex index with
    | none, none => True
    | some a, some b => a.Subsort subsort b
    | _, _ => False

private theorem Path.Subsorts.end_right {last : Linear}
    (compared : Path.Subsorts subsort .end last) : last = .end := by
  apply Path.eq_end
  have first := compared 0
  cases observed : last.atIndex 0 with
  | none => rfl
  | some => simp [observed, Path.end] at first

private theorem Path.Subsorts.cons {first last : Linear} {a b : Act}
    (actions : a.Subsort subsort b) (tails : Path.Subsorts subsort first last) :
    Path.Subsorts subsort (.cons a first) (.cons b last) :=
  fun index => match index with
    | 0 => actions
    | i + 1 => tails i

private theorem Path.Subsorts.split_cons {a : Act} {tail last : Linear}
    (paths : Path.Subsorts subsort (.cons a tail) last) :
    ∃ b remainder, last = .cons b remainder ∧ a.Subsort subsort b ∧ Path.Subsorts subsort tail remainder := by
  have first := paths 0
  cases seen : last.atIndex 0 with
  | none =>
    simp [seen] at first
  | some b =>
    have shape := Path.eq_cons seen
    refine ⟨b, last.tail, shape, ?_, fun index => paths (index + 1)⟩
    rw [shape] at first
    exact first

private theorem Path.Subsorts.split_prefix {first last : Linear} (skipped : List Act)
    (paths : Path.Subsorts subsort (.prepend skipped first) last) :
    ∃ front back, last = .prepend front back ∧
      ListRelated (Action.Subsort subsort) skipped front ∧ Path.Subsorts subsort first back := by
  induction skipped generalizing last with
  | nil => exact ⟨[], last, rfl, .nil, paths⟩
  | cons a tail ih =>
    obtain ⟨b, remainder, rfl, heads, later⟩ := paths.split_cons subsort
    obtain ⟨front, back, rfl, prefixes, suffixes⟩ := ih later
    exact ⟨b :: front, back, rfl, .cons heads prefixes, suffixes⟩

private theorem Path.Subsorts.prepend {first last : Linear} {old new : List Act}
    (prefixes : ListRelated (Action.Subsort subsort) old new)
    (suffixes : Path.Subsorts subsort first last) :
    Path.Subsorts subsort (.prepend old first) (.prepend new last) := by
  induction prefixes with
  | nil => exact suffixes
  | cons heads _ ih => exact .cons subsort heads ih

private theorem Path.Subsorts.sameActions {first last : Linear}
    (paths : Path.Subsorts subsort first last) : SameActions first last := by
  intro direction peer
  constructor
  · rintro ⟨index, a, seen, hd, hp⟩
    have compared := paths index
    rw [seen] at compared
    cases next : last.atIndex index with
    | none => simp [next] at compared
    | some b =>
      rw [next] at compared
      exact ⟨index, b, next, compared.1.symm.trans hd, compared.2.1.symm.trans hp⟩
  · rintro ⟨index, b, seen, hd, hp⟩
    have compared := paths index
    rw [seen] at compared
    cases prior : first.atIndex index with
    | none => simp [prior] at compared
    | some a =>
      rw [prior] at compared
      exact ⟨index, a, prior, compared.1.trans hd, compared.2.1.trans hp⟩

private theorem CanOvertake.subsort_right {action first last : Act}
    (legal : action.CanOvertake first) (comparable : first.Subsort subsort last) :
    action.CanOvertake last := by
  obtain ⟨direction, peer, _, _⟩ := comparable
  cases side : action.direction <;> simpa [Action.CanOvertake, side, ← direction, ← peer] using legal

private theorem all_overtake {action : Act} {old new : List Act}
    (prefixes : ListRelated (Action.Subsort subsort) old new)
    (legal : ∀ prior ∈ old, action.CanOvertake prior) :
    ∀ prior ∈ new, action.CanOvertake prior := by
  induction prefixes with
  | nil => simp
  | cons compared _ ih =>
    intro prior member
    rcases List.mem_cons.mp member with rfl | later
    · exact CanOvertake.subsort_right subsort (legal _ List.mem_cons_self) compared
    · exact ih (fun act present => legal act (List.mem_cons_of_mem _ present)) prior later

/-- Refinement remains valid when the reference path's payloads are
changed pointwise in the supertype direction. The chosen anticipation
positions and all continuation action sets are preserved. -/
theorem RefinesSubsort.transport_right
    (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {first middle last : Linear} (refined : RefinesSubsort subsort first middle)
    (retyped : Path.Subsorts subsort middle last) :
    RefinesSubsort subsort first last := by
  let related (a c : Linear) := ∃ b, RefinesSubsort subsort a b ∧ Path.Subsorts subsort b c
  apply RefinesSubsort.coinduct subsort related ?_ first last ⟨middle, refined, retyped⟩
  rintro first last ⟨middle, refined, retyped⟩
  cases refined.step subsort with
  | «end» =>
    rw [retyped.end_right subsort]
    exact .end
  | matchAction action reference skipped left right compared legal preserves next =>
    obtain ⟨newSkipped, rest, rfl, prefixes, restCompared⟩ := Path.Subsorts.split_prefix subsort skipped retyped
    obtain ⟨newReference, newRight, rfl, payload, suffixes⟩ := restCompared.split_cons subsort
    have continuations := Path.Subsorts.prepend subsort prefixes suffixes
    refine .matchAction action newReference newSkipped left newRight
      (compared.trans subsort transitive payload) (all_overtake subsort prefixes legal) ?_
      ⟨_, next, continuations⟩
    intro nonempty direction peer
    have hadPrefix : skipped ≠ [] := by
      intro empty
      have length := prefixes.length_eq
      simp [empty] at length
      exact nonempty (List.length_eq_zero_iff.mp length.symm)
    exact (preserves hadPrefix direction peer).trans (continuations.sameActions subsort direction peer)

/-- Each branch has an alternative with the same label and related payloads
and continuations. The order of a menu is immaterial here. -/
def IncludesSubsort (subsort : SortName → SortName → Prop) (related : A → B → Prop)
    (first : List (Alternative Label SortName A)) (last : List (Alternative Label SortName B)) : Prop :=
  ∀ alt ∈ first, ∃ target ∈ last, alt.label = target.label ∧
    PayloadSubsort subsort alt.sorts target.sorts ∧ related alt.next target.next

/-- The synchronous choice rules with ground payload variance. Outputs may
be restricted and inputs extended. -/
inductive SyncSubsortHead (subsort : SortName → SortName → Prop) (related : A → B → Prop) :
    Head Role Label SortName A → Head Role Label SortName B → Prop where
  | end : SyncSubsortHead subsort related .end .end
  | send : IncludesSubsort subsort related (first :: rest) (other :: more) →
      SyncSubsortHead subsort related (.choice .send peer first rest) (.choice .send peer other more)
  | receive : IncludesSubsort subsort (fun b a => related a b) (other :: more) (first :: rest) →
      SyncSubsortHead subsort related (.choice .receive peer first rest) (.choice .receive peer other more)

/-- Structural endpoint subtyping with ground payload subsorting. -/
def SyncSubSubsort (left : Observe Role Label SortName A) (right : Observe Role Label SortName B)
    (a : A) (b : B) : Prop :=
  ∃ first last, left a first ∧ right b last ∧ SyncSubsortHead subsort (SyncSubSubsort left right) first last
coinductive_fixpoint monotonicity by
  rintro related larger lift a b ⟨first, last, observedFirst, observedLast, heads⟩
  refine ⟨first, last, observedFirst, observedLast, ?_⟩
  cases heads with
  | «end» => exact .end
  | send offered =>
    apply SyncSubsortHead.send
    intro alt present
    obtain ⟨target, found, label, sorts, continues⟩ := offered alt present
    exact ⟨target, found, label, sorts, lift _ _ continues⟩
  | receive accepted =>
    apply SyncSubsortHead.receive
    intro alt present
    obtain ⟨target, found, label, sorts, continues⟩ := accepted alt present
    exact ⟨target, found, label, sorts, lift _ _ continues⟩

theorem SyncSubSubsort.heads {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {a : A} {b : B} (typed : SyncSubSubsort subsort left right a b) :
    ∃ first last, left a first ∧ right b last ∧
      SyncSubsortHead subsort (SyncSubSubsort subsort left right) first last :=
  SyncSubSubsort.eq_1 subsort left right a b ▸ typed

theorem SyncSubSubsort.of_heads {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {a : A} {b : B} {first : Head Role Label SortName A} {last : Head Role Label SortName B}
    (source : left a first) (target : right b last)
    (typed : SyncSubsortHead subsort (SyncSubSubsort subsort left right) first last) :
    SyncSubSubsort subsort left right a b :=
  (SyncSubSubsort.eq_1 subsort left right a b).mpr ⟨first, last, source, target, typed⟩

theorem SyncSubSubsort.of_sync {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    (reflexive : ∀ sort, subsort sort sort) {a : A} {b : B} (typed : SyncSub left right a b) :
    SyncSubSubsort subsort left right a b := by
  apply SyncSubSubsort.coinduct subsort left right (SyncSub left right) ?_ a b typed
  intro source target subtype
  obtain ⟨first, last, sourceHead, targetHead, aligned⟩ := subtype.heads
  refine ⟨first, last, sourceHead, targetHead, ?_⟩
  cases aligned with
  | «end» => exact .end
  | send offered =>
    apply SyncSubsortHead.send
    intro alt present
    obtain ⟨target, found, label, sorts, next⟩ := offered alt present
    exact ⟨target, found, label, by rw [← sorts]; exact ListRelated.refl reflexive _, next⟩
  | receive accepted =>
    apply SyncSubsortHead.receive
    intro alt present
    obtain ⟨target, found, label, sorts, next⟩ := accepted alt present
    exact ⟨target, found, label, by rw [← sorts]; exact ListRelated.refl reflexive _, next⟩

/-- Structural subtyping composes through a deterministic observer,
using transitivity of ground subtyping in both variances. -/
theorem SyncSubSubsort.trans {C : Type} {left : Observe Role Label SortName A}
    {middle : Observe Role Label SortName B} {right : Observe Role Label SortName C}
    (functional : middle.Functional) (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {a : A} {b : B} {c : C}
    (first : SyncSubSubsort subsort left middle a b) (second : SyncSubSubsort subsort middle right b c) :
    SyncSubSubsort subsort left right a c := by
  let composed a c := ∃ b, SyncSubSubsort subsort left middle a b ∧ SyncSubSubsort subsort middle right b c
  apply SyncSubSubsort.coinduct subsort left right composed ?_ a c ⟨b, first, second⟩
  rintro source target ⟨between, first, second⟩
  obtain ⟨_, _, atSource, atMiddle, firstHeads⟩ := first.heads
  obtain ⟨_, _, atMiddle', atTarget, secondHeads⟩ := second.heads
  rw [functional atMiddle' atMiddle] at secondHeads
  refine ⟨_, _, atSource, atTarget, ?_⟩
  cases firstHeads with
  | «end» =>
    cases secondHeads
    exact .end
  | send fromSource =>
    cases secondHeads with
    | send fromMiddle =>
      apply SyncSubsortHead.send
      intro alt present
      obtain ⟨between, found, firstLabel, firstSorts, firstNext⟩ := fromSource alt present
      obtain ⟨target, issued, secondLabel, secondSorts, secondNext⟩ := fromMiddle between found
      exact ⟨target, issued, firstLabel.trans secondLabel,
        ListRelated.trans (related := subsort) transitive firstSorts secondSorts, between.next, firstNext, secondNext⟩
  | receive fromMiddle =>
    cases secondHeads with
    | receive fromTarget =>
      apply SyncSubsortHead.receive
      intro alt present
      obtain ⟨between, found, firstLabel, firstSorts, secondNext⟩ := fromTarget alt present
      obtain ⟨source, issued, secondLabel, secondSorts, firstNext⟩ := fromMiddle between found
      exact ⟨source, issued, firstLabel.trans secondLabel,
        ListRelated.trans (related := subsort) transitive firstSorts secondSorts, between.next, firstNext, secondNext⟩

private structure InputTransport (left : Observe Role Label SortName A) (right : Observe Role Label SortName B) where
  source : A
  target : B
  retained : Tree Role Label SortName
  subtype : SyncSubSubsort subsort left right source target
  pruning : Prunes .receive right target retained

private def ForwardHead {State : Type} (project : State → Tree Role Label SortName)
    (head : Head Role Label SortName State) (target : Head Role Label SortName (Tree Role Label SortName)) : Prop :=
  (head = .end → target = .end) ∧
  ∀ (action : Act) next, Head.Step action.direction action.peer action.label action.sorts head next →
    ∃ (newAction : Act), action.Subsort subsort newAction ∧
      Head.Step newAction.direction newAction.peer newAction.label newAction.sorts target (project next)

private theorem transport_head {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    (functional : right.Functional) (seed : InputTransport subsort left right) :
    ∃ (source : Head Role Label SortName A) (chosen : Head Role Label SortName (InputTransport subsort left right)),
      left seed.source source ∧
      Pruning.Rule .receive (fun a next => a = next.source) source chosen ∧
      ForwardHead subsort InputTransport.retained chosen seed.retained.head := by
  classical
  obtain ⟨original, expected, sourceHead, targetHead, subtype⟩ := seed.subtype.heads subsort
  obtain ⟨_, visible, pruned⟩ := seed.pruning.heads
  rw [functional visible targetHead] at pruned
  generalize seed.retained.head = actual at pruned ⊢
  cases subtype with
  | «end» =>
    cases pruned
    exact ⟨.end, .end, sourceHead, .end, fun _ => rfl, fun _ _ impossible => nomatch impossible⟩
  | send offers =>
    cases pruned with
    | retain _ ordered =>
      rename_i first rest _ _ peer retainedFirst retainedRest _
      let Seed := InputTransport subsort left right
      have children (alt : Alternative Label SortName A) (member : alt ∈ first :: rest) :
          ∃ (next : Seed) (kept : Alternative Label SortName (Tree Role Label SortName)),
            alt.next = next.source ∧ kept ∈ retainedFirst :: retainedRest ∧
            alt.label = kept.label ∧ PayloadSubsort subsort alt.sorts kept.sorts ∧ kept.next = next.retained := by
        obtain ⟨matching, present, tag, payload, continues⟩ := offers alt member
        obtain ⟨kept, found, label, sorts, next⟩ := ordered.forward matching present
        exact ⟨⟨alt.next, matching.next, kept.next, continues, next⟩, kept, rfl, found,
          tag.trans label, sorts ▸ payload, rfl⟩
      let child (alt : Alternative Label SortName A) : Seed :=
        if member : alt ∈ first :: rest then (children alt member).choose else seed
      let mapAlt (alt : Alternative Label SortName A) := alt.map (fun _ => child alt)
      have describe {alt : Alternative Label SortName A} (member : alt ∈ first :: rest) :
          ∃ kept ∈ retainedFirst :: retainedRest,
            alt.next = (child alt).source ∧ alt.label = kept.label ∧
            PayloadSubsort subsort alt.sorts kept.sorts ∧ kept.next = (child alt).retained := by
        obtain ⟨kept, eq, found, label, sorts, next⟩ := (children alt member).choose_spec
        exact ⟨kept, found, by simpa only [child, dite_eq_left member] using eq, label, sorts,
          by simpa only [child, dite_eq_left member] using next⟩
      refine ⟨_, .choice .send peer (mapAlt first) (rest.map mapAlt), sourceHead,
        .retain (by decide) (Pruning.Menu.map_children child _ (fun alt present => (describe present).choose_spec.2.1)),
        ?_⟩
      constructor
      · intro impossible
        cases impossible
      intro action next step
      obtain ⟨sends, recipient, member⟩ := step.in_choice
      change _ ∈ (first :: rest).map mapAlt at member
      obtain ⟨alt, present, same⟩ := List.mem_map.mp member
      obtain ⟨kept, found, _, name, payload, continuation⟩ := describe present
      have label : alt.label = action.label := congrArg Alternative.label same
      have sorts : alt.sorts = action.sorts := congrArg Alternative.sorts same
      have childEq : child alt = next := congrArg Alternative.next same
      refine ⟨⟨.send, peer, kept.label, kept.sorts⟩, ⟨sends, recipient, label.symm.trans name, ?_⟩, ?_⟩
      · simpa only [sends, ← sorts] using payload
      · exact .choose (by simpa only [← childEq, ← continuation] using found)
  | receive accepts =>
    cases pruned with
    | retain impossible _ => exact (impossible rfl).elim
    | select selected =>
      rename_i _ _ _ _ peer kept
      obtain ⟨expectedAlt, offered, label, sorts, prunes⟩ := selected kept List.mem_cons_self
      obtain ⟨alt, present, comparedLabel, payload, nextSubtype⟩ := accepts expectedAlt offered
      let next : InputTransport subsort left right := ⟨alt.next, expectedAlt.next, kept.next, nextSubtype, prunes⟩
      let old := alt.map (fun _ => next)
      refine ⟨_, .choice .receive peer old [], sourceHead, .select ?_, ?_⟩
      · intro branch member
        obtain rfl := List.mem_singleton.mp member
        exact ⟨alt, present, rfl, rfl, rfl⟩
      · constructor
        · intro impossible
          cases impossible
        intro action successor step
        obtain ⟨receives, sender, member⟩ := step.in_choice
        have same := List.mem_singleton.mp member
        have name : action.label = alt.label := congrArg Alternative.label same
        have oldSorts : action.sorts = alt.sorts := congrArg Alternative.sorts same
        have continuation : successor = next := congrArg Alternative.next same
        refine ⟨⟨.receive, peer, kept.label, kept.sorts⟩, ⟨receives, sender, name.trans (comparedLabel.symm.trans label.symm), ?_⟩, ?_⟩
        · simpa only [receives, oldSorts, sorts] using payload
        · exact .choose (by simpa only [continuation] using List.mem_cons_self)

private theorem transport_pruning {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    (functional : right.Functional) (initial : InputTransport subsort left right) :
    ∃ sourceTree, Prunes .receive left initial.source sourceTree ∧
      ∀ path, Follows Tree.observes sourceTree path →
        ∃ retyped, Follows Tree.observes initial.retained retyped ∧ Path.Subsorts subsort path retyped := by
  let Seed := InputTransport subsort left right
  let original (seed : Seed) := (transport_head subsort functional seed).choose
  let heads (seed : Seed) := (transport_head subsort functional seed).choose_spec.choose
  have spec (seed : Seed) :
      left seed.source (original seed) ∧
      Pruning.Rule .receive (fun a (next : Seed) => a = next.source) (original seed) (heads seed) ∧
      ForwardHead subsort InputTransport.retained (heads seed) seed.retained.head :=
    (transport_head subsort functional seed).choose_spec.choose_spec
  refine ⟨Tree.ofHeads heads initial, Prunes.of_coalgebra .receive heads (fun a seed => a = seed.source) ?_ rfl, ?_⟩
  · rintro _ seed rfl
    exact ⟨_, (spec seed).1, (spec seed).2.1⟩
  intro path follows
  let Cursor := {p : Seed × Linear // Follows Tree.observes (Tree.ofHeads heads p.1) p.2}
  let readTree (cursor : Cursor) := cursor.val.1.retained
  let readPath (cursor : Cursor) := cursor.val.2
  let Legal (cursor : Cursor) (step : Option (Act × Cursor)) : Prop :=
    match step with
    | none => readPath cursor = .end ∧ Tree.observes (readTree cursor) .end
    | some (action, next) =>
      ∃ original, readPath cursor = .cons original (readPath next) ∧ original.Subsort subsort action ∧
        ObservedStep Tree.observes action.direction action.peer action.label action.sorts
          (readTree cursor) (readTree next)
  have existsMove (cursor : Cursor) : ∃ step, Legal cursor step := by
    obtain ⟨⟨seed, path⟩, follows⟩ := cursor
    rcases (Follows.eq_1 _ _ _).mp follows with ⟨ended, observed⟩ | ⟨act, next, first, moved, tail⟩
    · refine ⟨none, Path.eq_end ended, (spec seed).2.2.1 ?_⟩
      have empty := (Tree.head_ofHeads heads seed).symm.trans observed
      cases shape : heads seed <;> simp [Head.map, shape] at empty ⊢
    · obtain ⟨child, step, rfl⟩ := Tree.step_from_unfolding moved
      obtain ⟨action, payload, advances⟩ := (spec seed).2.2.2 act child step
      exact ⟨some (action, ⟨(child, path.tail), tail⟩), act, Path.eq_cons first, payload, ⟨_, rfl, advances⟩⟩
  let advance (cursor : Cursor) := (existsMove cursor).choose
  have transitions (cursor : Cursor) : match advance cursor with
      | none => Tree.observes (readTree cursor) .end
      | some (action, next) =>
        ObservedStep Tree.observes action.direction action.peer action.label action.sorts
          (readTree cursor) (readTree next) := by
    have legal : Legal cursor (advance cursor) := (existsMove cursor).choose_spec
    cases step : advance cursor with
    | none => exact (show Legal cursor none from step ▸ legal).2
    | some pair =>
      obtain ⟨_, _, _, moved⟩ := show Legal cursor (some pair) from step ▸ legal
      exact moved
  have aligned (index : Nat) (cursor : Cursor) :
      match (readPath cursor).atIndex index, (Path.unfold advance cursor).atIndex index with
      | none, none => True
      | some a, some b => a.Subsort subsort b
      | _, _ => False := by
    induction index generalizing cursor with
    | zero =>
      have legal : Legal cursor (advance cursor) := (existsMove cursor).choose_spec
      cases step : advance cursor with
      | none =>
        have ended := (show Legal cursor none from step ▸ legal).1
        simp [ended, Path.unfold, step, Path.end]
      | some pair =>
        obtain ⟨source, pathEq, compared, _⟩ := show Legal cursor (some pair) from step ▸ legal
        simpa [pathEq, Path.unfold, step] using compared
    | succ index ih =>
      have legal : Legal cursor (advance cursor) := (existsMove cursor).choose_spec
      cases step : advance cursor with
      | none =>
        have ended := (show Legal cursor none from step ▸ legal).1
        have target : Path.unfold advance cursor = .end := by
          apply Path.eq_end
          simp [Path.unfold, step]
        simp [ended, target, Path.end]
      | some pair =>
        obtain ⟨source, pathEq, _, _⟩ := show Legal cursor (some pair) from step ▸ legal
        have target := Path.unfold_tail step
        simpa only [pathEq, Path.cons, ← target, Path.tail] using ih pair.2
  let start : Cursor := ⟨(initial, path), follows⟩
  exact ⟨_, Follows.of_unfold advance readTree transitions start, fun index => aligned index start⟩

/-- An asynchronous subtype of an endpoint remains a subtype when the
endpoint itself is structurally widened, including payload variance.
Each input pruning of the widened endpoint induces an input pruning of
the original, whose paths are simulated in order. -/
theorem AsyncSubSubsort.transport_right {left : Observe Role Label SortName A}
    {middle : Observe Role Label SortName B} {right : Observe Role Label SortName C}
    (functional : right.Functional)
    (transitive : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {a : A} {b : B} {c : C}
    (typed : AsyncSubSubsort subsort left middle a b)
    (widened : SyncSubSubsort subsort middle right b c) :
    AsyncSubSubsort subsort left right a c := by
  intro out outPruning input inputPruning
  let seed : InputTransport subsort middle right := ⟨b, c, input, widened, inputPruning⟩
  obtain ⟨old, pruned, retype⟩ := transport_pruning subsort functional seed
  obtain ⟨p, q, leftPath, rightPath, refines⟩ := typed out outPruning old pruned
  obtain ⟨r, newPath, compared⟩ := retype q rightPath
  exact ⟨p, r, leftPath, newPath, refines.transport_right subsort transitive compared⟩

end Mpst.Scoped.Local.Async
