import Mpst.Scoped.Async.Pruning.Prefix

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A B C : Type}

local notation "T" => Tree Role Label SortName
local notation "Alt[" A "]" => Alternative Label SortName A

private def Cofinal (accept : Nat → Prop) : Prop :=
  ∀ lower, ∃ index, lower ≤ index ∧ accept index

private theorem Cofinal.exists_mem {Entry : Type} {entries : List Entry} {accept : Entry → Nat → Prop}
    (frequently : Cofinal (fun i => ∃ entry ∈ entries, accept entry i)) :
    ∃ entry ∈ entries, Cofinal (accept entry) := by
  classical
  induction entries with
  | nil =>
    obtain ⟨_, _, entry, member, _⟩ := frequently 0
    cases member
  | cons first rest ih =>
    by_cases persists : Cofinal (accept first)
    · exact ⟨first, List.mem_cons_self, persists⟩
    · have stops : ∃ cutoff, ∀ i, cutoff ≤ i → ¬ accept first i := by
        simpa [Cofinal] using persists
      obtain ⟨cutoff, stops⟩ := stops
      have remains : Cofinal (fun i => ∃ entry ∈ rest, accept entry i) := by
        intro lower
        obtain ⟨i, later, entry, offered, accepted⟩ := frequently (max lower cutoff)
        have lowerBound := Nat.le_trans (Nat.le_max_left _ _) later
        rcases List.mem_cons.mp offered with rfl | member
        · exact (stops i (Nat.le_trans (Nat.le_max_right _ _) later) accepted).elim
        · exact ⟨i, lowerBound, entry, member, accepted⟩
      obtain ⟨entry, member, many⟩ := ih remains
      exact ⟨entry, List.mem_cons_of_mem _ member, many⟩

private def ApproximatesAt (resolve : Direction) (observe : Observe Role Label SortName A)
    (depth : Nat) (source : A) (target : T) : Prop :=
  ∃ pruned, Prunes resolve observe source pruned ∧ target.AgreesThrough depth pruned

private theorem ApproximatesAt.lower {resolve : Direction} {observe : Observe Role Label SortName A}
    {small large : Nat} {source : A} {target : T}
    (existsAt : ApproximatesAt resolve observe large source target) (inside : small ≤ large) :
    ApproximatesAt resolve observe small source target := by
  obtain ⟨pruned, valid, same⟩ := existsAt
  exact ⟨pruned, valid, same.lower inside⟩

private theorem Pruning.Menu.pullback {R : A → B → Prop} {S : C → B → Prop}
    {left : List (Alt[A])} {right : List (Alt[B])} {target : List (Alt[C])}
    (first : Pruning.Menu R left right) (second : Pruning.Menu S target right) :
    Pruning.Menu (fun a c => ∃ b, R a b ∧ S c b) left target := by
  induction first generalizing target with
  | nil =>
    cases second
    exact .nil
  | cons label sorts related _ ih =>
    cases second with
    | cons sameLabel sameSorts next rest =>
      exact .cons (label.trans sameLabel.symm) (sorts.trans sameSorts.symm) ⟨_, related, next⟩ (ih rest)

private theorem Pruning.Rule.approximate {resolve : Direction} {observe : Observe Role Label SortName A}
    {sourceHead : Head Role Label SortName A} {depth : Nat} {target pruned : T}
    (rule : Pruning.Rule resolve (Prunes resolve observe) sourceHead pruned.head)
    (agrees : target.AgreesThrough (depth + 1) pruned) :
    Pruning.Rule resolve (ApproximatesAt resolve observe depth) sourceHead target.head := by
  generalize shown : pruned.head = prunedHead at rule
  cases rule with
  | «end» =>
    cases visible : target.head with
    | «end» => exact .end
    | choice => simp [Tree.AgreesThrough, Tree.MatchesThrough, visible, shown] at agrees
  | select included =>
    cases visible : target.head with
    | «end» => simp [Tree.AgreesThrough, Tree.MatchesThrough, visible, shown] at agrees
    | choice direction peer first rest =>
      simp only [Tree.AgreesThrough, Tree.MatchesThrough, visible, shown] at agrees
      obtain ⟨rfl, rfl, paired⟩ := agrees
      cases paired with
      | cons label sorts child last =>
        cases last
        apply Pruning.Rule.select
        intro alt present
        obtain rfl := List.mem_singleton.mp present
        obtain ⟨original, offered, sameLabel, sameSorts, next⟩ := included _ List.mem_cons_self
        exact ⟨original, offered, label.trans sameLabel, sorts.trans sameSorts, _, next, child⟩
  | retain other menu =>
    cases visible : target.head with
    | «end» => simp [Tree.AgreesThrough, Tree.MatchesThrough, visible, shown] at agrees
    | choice direction peer first rest =>
      simp only [Tree.AgreesThrough, Tree.MatchesThrough, visible, shown] at agrees
      obtain ⟨rfl, rfl, paired⟩ := agrees
      exact .retain other (menu.pullback paired)

private theorem Pruning.Menu.forall_depth {related : Nat → A → B → Prop}
    {left : List (Alt[A])} {right : List (Alt[B])}
    (each : ∀ i, Pruning.Menu (related i) left right) :
    Pruning.Menu (fun a b => ∀ i, related i a b) left right := by
  induction left generalizing right with
  | nil =>
    cases each 0
    exact .nil
  | cons a rest ih =>
    cases right with
    | nil => cases each 0
    | cons b tail =>
      have split (i : Nat) : a.label = b.label ∧ a.sorts = b.sorts ∧ related i a.next b.next ∧
          Pruning.Menu (related i) rest tail := by
        cases each i with
        | cons sameLabel sameSorts next paired => exact ⟨sameLabel, sameSorts, next, paired⟩
      obtain ⟨label, sorts, _, _⟩ := split 0
      cases a
      cases b
      exact .cons label sorts (fun i => (split i).2.2.1) (ih (fun i => (split i).2.2.2))

private theorem Pruning.Rule.forall_depth {resolve : Direction} {observe : Observe Role Label SortName A}
    {source : Head Role Label SortName A} {target : Head Role Label SortName T}
    (each : ∀ i, Pruning.Rule resolve (ApproximatesAt resolve observe i) source target) :
    Pruning.Rule resolve (fun state tree => ∀ i, ApproximatesAt resolve observe i state tree) source target := by
  cases each 0 with
  | «end» => exact .end
  | @select selected first rest peer _ =>
    let candidate (alt : Alt[A]) (i : Nat) :=
      selected.label = alt.label ∧ selected.sorts = alt.sorts ∧
        ApproximatesAt resolve observe i alt.next selected.next
    have existsCandidate : Cofinal (fun i => ∃ alt ∈ first :: rest, candidate alt i) := by
      intro lower
      cases each lower with
      | select choices =>
        obtain ⟨alt, offered, label, sorts, next⟩ := choices selected List.mem_cons_self
        exact ⟨lower, Nat.le_refl _, alt, offered, label, sorts, next⟩
      | retain different _ => exact (different rfl).elim
    obtain ⟨alt, offered, often⟩ := existsCandidate.exists_mem
    obtain ⟨_, _, label, sorts, _⟩ := often 0
    apply Pruning.Rule.select
    intro branch present
    obtain rfl := List.mem_singleton.mp present
    refine ⟨alt, offered, label, sorts, fun depth => ?_⟩
    obtain ⟨larger, inside, _, _, possible⟩ := often depth
    exact possible.lower inside
  | retain different _ =>
    refine .retain different (Pruning.Menu.forall_depth (fun i => ?_))
    cases each i with
    | select _ => exact (different rfl).elim
    | retain _ pair => exact pair

/-- If every finite prefix of a tree extends to a pruning of the same
source, the tree itself is a pruning of that source. -/
theorem Prunes.of_approximations {resolve : Direction} {observe : Observe Role Label SortName A}
    (functional : observe.Functional) {source : A} {target : T}
    (approximates : ∀ depth, ∃ pruned, Prunes resolve observe source pruned ∧ target.AgreesThrough depth pruned) :
    Prunes resolve observe source target := by
  let linked (state : A) (tree : T) := ∀ depth, ApproximatesAt resolve observe depth state tree
  apply Prunes.coinduct resolve observe linked ?_ source target approximates
  intro state tree approximates
  obtain ⟨someTree, pruned, _⟩ := approximates 0
  obtain ⟨original, seen, _⟩ := pruned.heads
  refine ⟨original, seen, Pruning.Rule.forall_depth (fun depth => ?_)⟩
  obtain ⟨prunedTree, pruned, agrees⟩ := approximates (depth + 1)
  obtain ⟨head, displayed, rule⟩ := pruned.heads
  obtain rfl := functional displayed seen
  exact rule.approximate agrees

/-- A sequence of prunings of the same endpoint has a pruning that agrees
through each finite depth with arbitrarily late members of the sequence. -/
theorem Prunes.exists_cluster {observe : Observe Role Label SortName A} (functional : observe.Functional)
    {resolve : Direction} {source : A} (sequence : Nat → T)
    (pruned : ∀ i, Prunes resolve observe source (sequence i)) :
    ∃ limit, Prunes resolve observe source limit ∧
      ∀ depth lower, ∃ i, lower ≤ i ∧ limit.AgreesThrough depth (sequence i) := by
  classical
  let frequent (depth : Nat) (tree : T) : Prop :=
    Cofinal (fun i => tree.truncate depth = (sequence i).truncate depth)
  have extend (depth : Nat) (tree : T) (often : frequent depth tree) :
      ∃ after, frequent (depth + 1) after ∧ tree.truncate depth = after.truncate depth := by
    obtain ⟨options, covers⟩ := Prunes.finitely_many_truncations functional resolve (depth + 1) source
    let acceptable (cut : T) (i : Nat) : Prop :=
      tree.truncate depth = (sequence i).truncate depth ∧ cut = (sequence i).truncate (depth + 1)
    have withOption : Cofinal (fun i => ∃ cut ∈ options, acceptable cut i) := by
      intro lower
      obtain ⟨i, later, agrees⟩ := often lower
      exact ⟨i, later, _, covers (sequence i) (pruned i), agrees, rfl⟩
    obtain ⟨cut, _, persists⟩ := withOption.exists_mem
    obtain ⟨picked, _, shallower, atCut⟩ := persists 0
    refine ⟨sequence picked, ?_, shallower⟩
    intro lower
    obtain ⟨i, later, _, cutAt⟩ := persists lower
    exact ⟨i, later, atCut.symm.trans cutAt⟩
  let stages : (depth : Nat) → {tree : T // frequent depth tree} :=
    Nat.rec ⟨sequence 0, fun lower => ⟨lower, Nat.le_refl _, rfl⟩⟩ fun depth current =>
      ⟨(extend depth current.1 current.2).choose, (extend depth current.1 current.2).choose_spec.1⟩
  have extendsEach (depth : Nat) :
      (stages depth).1.truncate depth = (stages (depth + 1)).1.truncate depth :=
    (extend depth (stages depth).1 (stages depth).2).choose_spec.2
  have coherent {i j : Nat} (inside : i ≤ j) :
      (stages i).1.truncate i = (stages j).1.truncate i := by
    induction inside with
    | refl => rfl
    | @step depth shorter ih =>
      have next := congrArg (Tree.truncate i) (extendsEach depth)
      rw [Tree.truncate_truncate shorter, Tree.truncate_truncate shorter] at next
      exact ih.trans next
  obtain ⟨limit, agreesLimit⟩ :=
    Tree.exists_of_coherent_truncations (fun depth => (stages depth).1) (fun inside => coherent inside)
  have agreesOften (depth lower : Nat) : ∃ i, lower ≤ i ∧ limit.AgreesThrough depth (sequence i) := by
    obtain ⟨i, later, same⟩ := (stages depth).2 lower
    exact ⟨i, later, Tree.truncate_eq_iff.mp ((Tree.truncate_eq_iff.mpr (agreesLimit depth)).trans same)⟩
  refine ⟨limit, Prunes.of_approximations functional ?_, agreesOften⟩
  intro depth
  obtain ⟨i, _, agrees⟩ := agreesOften depth 0
  exact ⟨sequence i, pruned i, agrees⟩

/-- Two sequences indexed together have a pair of pruning limits with
simultaneous finite agreement. -/
theorem Prunes.exists_pair_cluster
    {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    (leftFunctional : left.Functional) (rightFunctional : right.Functional)
    {leftResolve rightResolve : Direction} {leftState : A} {rightState : B}
    (leftSequence rightSequence : Nat → T)
    (leftPrunes : ∀ i, Prunes leftResolve left leftState (leftSequence i))
    (rightPrunes : ∀ i, Prunes rightResolve right rightState (rightSequence i)) :
    ∃ leftLimit rightLimit,
      Prunes leftResolve left leftState leftLimit ∧ Prunes rightResolve right rightState rightLimit ∧
      ∀ leftDepth rightDepth lower, ∃ i, lower ≤ i ∧
        leftLimit.AgreesThrough leftDepth (leftSequence i) ∧ rightLimit.AgreesThrough rightDepth (rightSequence i) := by
  classical
  obtain ⟨leftLimit, leftValid, leftAgrees⟩ := Prunes.exists_cluster leftFunctional leftSequence leftPrunes
  let pick (depth : Nat) := (leftAgrees depth depth).choose
  have stays (depth : Nat) : depth ≤ pick depth ∧ leftLimit.AgreesThrough depth (leftSequence (pick depth)) :=
    (leftAgrees depth depth).choose_spec
  obtain ⟨rightLimit, rightValid, rightAgrees⟩ := Prunes.exists_cluster rightFunctional
    (fun depth => rightSequence (pick depth)) (fun depth => rightPrunes (pick depth))
  refine ⟨leftLimit, rightLimit, leftValid, rightValid, fun leftDepth rightDepth lower => ?_⟩
  obtain ⟨depth, later, agreesRight⟩ := rightAgrees rightDepth (max leftDepth lower)
  have long := (stays depth).1
  exact ⟨pick depth, Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans later long),
    (stays depth).2.lower (Nat.le_trans (Nat.le_max_left _ _) later), agreesRight⟩

end Mpst.Scoped.Local.Async
