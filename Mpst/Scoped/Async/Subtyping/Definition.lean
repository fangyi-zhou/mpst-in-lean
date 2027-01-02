import Mpst.Scoped.Async.Subtyping.Refinement

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A B : Type}

local notation "Act" => Action Role Label SortName
local notation "Linear" => Path (Action Role Label SortName)

/-- An unfolded tree queried by a finite history of branch indices.
Only histories formed by following offered alternatives are reachable.
The representation allows branch selections to depend on the full history. -/
abbrev Tree (Role Label SortName : Type) :=
  List Nat → Head Role Label SortName Nat

namespace Tree

def child (tree : Tree Role Label SortName) (branch : Nat) : Tree Role Label SortName :=
  fun history => tree (branch :: history)

def head (tree : Tree Role Label SortName) : Head Role Label SortName (Tree Role Label SortName) :=
  (tree []).map tree.child

def observes : Observe Role Label SortName (Tree Role Label SortName) :=
  fun tree visible => tree.head = visible

theorem observes_functional : (observes (Role := Role) (Label := Label) (SortName := SortName)).Functional :=
  fun {_ _ _} first second => first.symm.trans second

end Tree

namespace Pruning

/-- When a choice is retained, its alternatives correspond position by position. -/
inductive Menu (related : A → B → Prop) :
    List (Alternative Label SortName A) → List (Alternative Label SortName B) → Prop where
  | nil : Menu related [] []
  | cons : label = otherLabel → sorts = otherSorts → related a b →
      Menu related left right →
      Menu related (⟨label, sorts, a⟩ :: left) (⟨otherLabel, otherSorts, b⟩ :: right)

theorem Menu.mono {related stronger : A → B → Prop}
    {left : List (Alternative Label SortName A)} {right : List (Alternative Label SortName B)}
    (menu : Menu related left right) (lift : ∀ {a b}, related a b → stronger a b) :
    Menu stronger left right := by
  induction menu with
  | nil => exact .nil
  | cons labels sorts next _ ih => exact .cons labels sorts (lift next) ih

theorem Menu.forward {related : A → B → Prop}
    {left : List (Alternative Label SortName A)} {right : List (Alternative Label SortName B)}
    (menu : Menu related left right) : Includes related left right := by
  induction menu with
  | nil => simp [Includes]
  | cons labels sorts next _ ih =>
    intro alt present
    rcases List.mem_cons.mp present with rfl | later
    · exact ⟨_, List.mem_cons_self, labels, sorts, next⟩
    · obtain ⟨_, member, label, payload, cont⟩ := ih alt later
      exact ⟨_, List.mem_cons_of_mem _ member, label, payload, cont⟩

theorem Menu.backward {related : A → B → Prop}
    {left : List (Alternative Label SortName A)} {right : List (Alternative Label SortName B)}
    (menu : Menu related left right) : Includes (fun b a => related a b) right left := by
  induction menu with
  | nil => simp [Includes]
  | cons labels sorts next _ ih =>
    intro alt present
    rcases List.mem_cons.mp present with rfl | later
    · exact ⟨_, List.mem_cons_self, labels.symm, sorts.symm, next⟩
    · obtain ⟨_, member, label, payload, cont⟩ := ih alt later
      exact ⟨_, List.mem_cons_of_mem _ member, label, payload, cont⟩

inductive Rule (resolve : Direction) (related : A → B → Prop) :
    Head Role Label SortName A → Head Role Label SortName B → Prop where
  | end : Rule resolve related .end .end
  | select : Includes (fun b a => related a b) [selected] (first :: rest) →
      Rule resolve related (.choice resolve peer first rest) (.choice resolve peer selected [])
  | retain : direction ≠ resolve → Menu related (first :: rest) (other :: more) →
      Rule resolve related (.choice direction peer first rest) (.choice direction peer other more)

theorem Rule.mono {resolve : Direction} {related stronger : A → B → Prop}
    {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    (rule : Rule resolve related left right) (lift : ∀ {a b}, related a b → stronger a b) :
    Rule resolve stronger left right := by
  cases rule with
  | «end» => exact .end
  | select included => exact .select (included.mono (fun next => lift next))
  | retain different menu => exact .retain different (menu.mono lift)

end Pruning

theorem Pruning.Menu.labels {related : A → B → Prop}
    {source : List (Alternative Label SortName A)} {target : List (Alternative Label SortName B)}
    (same : Pruning.Menu related source target) :
    source.map Alternative.label = target.map Alternative.label := by
  induction same with
  | nil => rfl
  | cons label _ _ _ ih => simp [label, ih]

theorem Pruning.Rule.unique {resolve : Direction} {related : A → B → Prop}
    {source : Local.Head Role Label SortName A} {target : Local.Head Role Label SortName B}
    (rule : Pruning.Rule resolve related source target)
    (form : (source.alternatives.map Alternative.label).Nodup) : (target.alternatives.map Alternative.label).Nodup := by
  cases rule with
  | «end» => exact List.nodup_nil
  | select _ => simp [Local.Head.alternatives]
  | retain _ menu => exact menu.labels ▸ form


/-- Resolve one direction throughout the unfolding, preserving every branch
of the opposite direction. The choice at a node can vary on recursive visits. -/
def Prunes (resolve : Direction) (source : Observe Role Label SortName A)
    (state : A) (tree : Tree Role Label SortName) : Prop :=
  ∃ before, source state before ∧ Pruning.Rule resolve (Prunes resolve source) before tree.head
coinductive_fixpoint monotonicity by
  intro first last implies state tree
  rintro ⟨before, observes, pruned⟩
  exact ⟨before, observes, pruned.mono (fun next => implies _ _ next)⟩

theorem Prunes.heads {resolve : Direction} {observe : Observe Role Label SortName A}
    {state : A} {tree : Tree Role Label SortName} (pruned : Prunes resolve observe state tree) :
    ∃ before, observe state before ∧ Pruning.Rule resolve (Prunes resolve observe) before tree.head :=
  Prunes.eq_1 resolve observe state tree ▸ pruned

/-- A maximal path of a tree or observed endpoint. A finite path must end
at an observed termination. An infinite path has a step at each index. -/
def Follows (observe : Observe Role Label SortName A) (state : A) (path : Linear) : Prop :=
  (path.atIndex 0 = none ∧ observe state .end) ∨
    ∃ action next, path.atIndex 0 = some action ∧
      ObservedStep observe action.direction action.peer action.label action.sorts state next ∧
      Follows observe next path.tail
coinductive_fixpoint monotonicity by
  intro first last implies state path
  rintro (ended | ⟨action, next, head, move, follows⟩)
  · exact .inl ended
  · exact .inr ⟨action, next, head, move, implies _ _ follows⟩

namespace Path

variable {Item : Type}

private def unfoldAt {State : Type} (advance : State → Option (Item × State)) : Nat → State → Option Item
  | 0, state => (advance state).map Prod.fst
  | index + 1, state => (advance state).bind fun (_, next) => unfoldAt advance index next

private theorem unfoldAt_staysEnded {State : Type} (advance : State → Option (Item × State)) :
    ∀ index state, unfoldAt advance index state = none → unfoldAt advance (index + 1) state = none
  | 0, state, ended => by
    cases choice : advance state with
    | none => simp [unfoldAt, choice]
    | some => simp [unfoldAt, choice] at ended
  | index + 1, state, ended => by
    cases choice : advance state with
    | none => simp [unfoldAt, choice]
    | some move =>
      simp only [unfoldAt, choice] at ended ⊢
      exact unfoldAt_staysEnded advance index move.2 ended

/-- Read a possibly infinite linear path from a deterministic transition function. -/
def unfoldFrom {State : Type} (advance : State → Option (Item × State)) (state : State) : Path Item :=
  ⟨fun index => unfoldAt advance index state, fun index => unfoldAt_staysEnded advance index state⟩

@[simp] theorem unfoldFrom_head {State : Type} (advance : State → Option (Item × State)) (state : State) :
    (unfoldFrom advance state).atIndex 0 = (advance state).map Prod.fst := rfl

theorem unfoldFrom_tail {State : Type} {advance : State → Option (Item × State)} {state next : State}
    {action : Item} (step : advance state = some (action, next)) :
    (unfoldFrom advance state).tail = unfoldFrom advance next := by
  apply Path.ext
  funext index
  simp [Path.tail, unfoldFrom, unfoldAt, step]

def unfold {State : Type} (advance : State → Option (Act × State)) (state : State) : Linear :=
  unfoldFrom advance state

@[simp] theorem unfold_head {State : Type} (advance : State → Option (Act × State)) (state : State) :
    (unfold advance state).atIndex 0 = (advance state).map Prod.fst :=
  unfoldFrom_head advance state

theorem unfold_tail {State : Type} {advance : State → Option (Act × State)} {state next : State}
    {action : Act} (step : advance state = some (action, next)) : (unfold advance state).tail = unfold advance next :=
  unfoldFrom_tail step

end Path

theorem Follows.of_unfold {State : Type} {observe : Observe Role Label SortName A}
    (advance : State → Option (Act × State)) (project : State → A)
    (valid : ∀ state, match advance state with
      | none => observe (project state) .end
      | some (action, next) =>
        ObservedStep observe action.direction action.peer action.label action.sorts (project state) (project next))
    (state : State) : Follows observe (project state) (Path.unfold advance state) := by
  apply Follows.coinduct observe
    (fun a path => ∃ seed, a = project seed ∧ path = Path.unfold advance seed) ?_ _ _
    ⟨state, rfl, rfl⟩
  rintro _ _ ⟨seed, rfl, rfl⟩
  have move := valid seed
  cases step : advance seed with
  | none => exact .inl ⟨by simp [Path.unfold, step], by simpa [step] using move⟩
  | some chosen =>
    obtain ⟨action, next⟩ := chosen
    refine .inr ⟨action, project next, by simp [Path.unfold, step], ?_, next, rfl, ?_⟩
    · simpa [step] using move
    · exact Path.unfold_tail step

/-- SO/SI decomposition over observations, parameterized by the
refinement between the resulting single-input single-output paths. -/
def AsyncSubBy (refines : Linear → Linear → Prop)
    (left : Observe Role Label SortName A) (right : Observe Role Label SortName B)
    (a : A) (b : B) : Prop :=
  ∀ outputTree, Prunes .send left a outputTree →
    ∀ inputTree, Prunes .receive right b inputTree →
      ∃ first last, Follows Tree.observes outputTree first ∧ Follows Tree.observes inputTree last ∧ refines first last

theorem AsyncSubBy.mono {first last : Linear → Linear → Prop}
    {left : Observe Role Label SortName A} {right : Observe Role Label SortName B} {a : A} {b : B}
    (related : AsyncSubBy first left right a b) (included : ∀ {p q}, first p q → last p q) :
    AsyncSubBy last left right a b := by
  intro output outputPruned input inputPruned
  obtain ⟨p, q, fromOutput, fromInput, refines⟩ := related output outputPruned input inputPruned
  exact ⟨p, q, fromOutput, fromInput, included refines⟩

/-- Definition 3.7 of Ghilezan et al. at equality payload signatures. -/
def AsyncSub (left : Observe Role Label SortName A) (right : Observe Role Label SortName B)
    (a : A) (b : B) : Prop :=
  AsyncSubBy Refines left right a b

private def Together (first : Observe Role Label SortName A) (last : Observe Role Label SortName B)
    (related : A → B → Prop) (a : A) (b : B) : Prop :=
  (first a .end ∧ last b .end) ∨
    ∃ action : Act, ∃ a' b',
      ObservedStep first action.direction action.peer action.label action.sorts a a' ∧
      ObservedStep last action.direction action.peer action.label action.sorts b b' ∧ related a' b'

private theorem Follows.common {first : Observe Role Label SortName A} {last : Observe Role Label SortName B}
    {related : A → B → Prop} (moves : ∀ a b, related a b → Together first last related a b)
    {a : A} {b : B} (valid : related a b) :
    ∃ path, Follows first a path ∧ Follows last b path := by
  let State := {pair : A × B // related pair.1 pair.2}
  let left (seed : State) := seed.val.1
  let right (seed : State) := seed.val.2
  let legal (state : State) (step : Option (Act × State)) : Prop :=
    match step with
    | none => first (left state) .end ∧ last (right state) .end
    | some (action, next) =>
      ObservedStep first action.direction action.peer action.label action.sorts (left state) (left next) ∧
      ObservedStep last action.direction action.peer action.label action.sorts (right state) (right next)
  have existsMove (state : State) : ∃ step, legal state step := by
    rcases moves _ _ state.property with ended | ⟨action, a', b', firstStep, lastStep, next⟩
    · exact ⟨none, ended⟩
    · exact ⟨some (action, ⟨(a', b'), next⟩), firstStep, lastStep⟩
  let advance state := (existsMove state).choose
  have leftMoves (state : State) : match advance state with
      | none => first (left state) .end
      | some (action, next) =>
        ObservedStep first action.direction action.peer action.label action.sorts (left state) (left next) := by
    have move := (existsMove state).choose_spec
    change legal state (advance state) at move
    cases step : advance state with
    | none =>
      simp only [legal, step] at move
      exact move.1
    | some pair =>
      obtain ⟨action, next⟩ := pair
      simp only [legal, step] at move
      exact move.1
  have rightMoves (state : State) : match advance state with
      | none => last (right state) .end
      | some (action, next) =>
        ObservedStep last action.direction action.peer action.label action.sorts (right state) (right next) := by
    have move := (existsMove state).choose_spec
    change legal state (advance state) at move
    cases step : advance state with
    | none =>
      simp only [legal, step] at move
      exact move.2
    | some pair =>
      obtain ⟨action, next⟩ := pair
      simp only [legal, step] at move
      exact move.2
  let initial : State := ⟨(a, b), valid⟩
  exact ⟨_, Follows.of_unfold advance left leftMoves initial, Follows.of_unfold advance right rightMoves initial⟩

/-- An observation with a head at each reachable state has a maximal path. -/
theorem Follows.exists_of_progress {observe : Observe Role Label SortName A}
    {invariant : A → Prop}
    (progress : ∀ state, invariant state →
      ∃ head, observe state head ∧ ∀ alt ∈ head.alternatives, invariant alt.next)
    {state : A} (valid : invariant state) : ∃ path, Follows observe state path := by
  let related := fun a b => a = b ∧ invariant a
  have moves : ∀ a b, related a b → Together observe observe related a b := by
    rintro a _ ⟨rfl, valid⟩
    obtain ⟨head, observed, continues⟩ := progress a valid
    cases head with
    | «end» => exact .inl ⟨observed, observed⟩
    | choice dir peer alt rest =>
      have move : ObservedStep observe dir peer alt.label alt.sorts a alt.next :=
        ⟨_, observed, .choose (by cases alt; exact List.mem_cons_self)⟩
      exact .inr ⟨⟨dir, peer, alt.label, alt.sorts⟩, alt.next, alt.next, move, move,
        rfl, continues alt List.mem_cons_self⟩
  obtain ⟨path, follows, _⟩ := Follows.common moves (a := state) (b := state) ⟨rfl, valid⟩
  exact ⟨path, follows⟩

theorem Tree.exists_path (tree : Tree Role Label SortName) :
    ∃ path, Follows Tree.observes tree path :=
  Follows.exists_of_progress (invariant := fun _ => True) (fun node _ => ⟨node.head, rfl, fun _ _ => trivial⟩)
    trivial

/-- Failed asynchronous subtyping gives a single-output and a single-input
decomposition whose maximal paths are pairwise unrelated. -/
theorem AsyncSub.not_iff {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {a : A} {b : B} :
    ¬ AsyncSub left right a b ↔
      ∃ outputTree, Prunes .send left a outputTree ∧
        ∃ inputTree, Prunes .receive right b inputTree ∧
          ∀ first last, Follows Tree.observes outputTree first → Follows Tree.observes inputTree last →
            ¬ Refines first last := by
  constructor
  · intro rejects
    apply Classical.byContradiction
    intro noPair
    apply rejects
    intro outputTree leftPruned inputTree rightPruned
    apply Classical.byContradiction
    intro noMatch
    apply noPair
    exact ⟨outputTree, leftPruned, inputTree, rightPruned,
      fun first last leftPath rightPath related => noMatch ⟨first, last, leftPath, rightPath, related⟩⟩
  · rintro ⟨outputTree, leftPruned, inputTree, rightPruned, noMatch⟩ related
    obtain ⟨first, last, leftPath, rightPath, refines⟩ := related outputTree leftPruned inputTree rightPruned
    exact noMatch first last leftPath rightPath refines

section Sync

variable {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
local notation "BranchTree" => Tree Role Label SortName

private def Compatible (left : Observe Role Label SortName A) (right : Observe Role Label SortName B)
    (first last : BranchTree) : Prop :=
  ∃ a b, Prunes .send left a first ∧ SyncSub left right a b ∧ Prunes .receive right b last

private theorem compatible_steps (leftFunctional : left.Functional) (rightFunctional : right.Functional)
    (first last : BranchTree) (compatible : Compatible left right first last) :
    Together Tree.observes Tree.observes (Compatible left right) first last := by
  obtain ⟨a, b, leftTree, related, rightTree⟩ := compatible
  obtain ⟨_, leftView, leftPrunes⟩ := leftTree.heads
  obtain ⟨_, rightView, rightPrunes⟩ := rightTree.heads
  obtain ⟨_, _, leftView', rightView', aligned⟩ := related.heads
  obtain rfl := leftFunctional leftView leftView'
  obtain rfl := rightFunctional rightView rightView'
  generalize firstHead : first.head = firstVisible at leftPrunes
  generalize lastHead : last.head = lastVisible at rightPrunes
  cases aligned with
  | «end» =>
    cases leftPrunes
    cases rightPrunes
    exact .inl ⟨firstHead, lastHead⟩
  | send offers =>
    cases leftPrunes with
    | select leftCovered =>
      cases rightPrunes with
      | retain _ rightMenu =>
        -- The selected output has a match in the supertype's retained menu.
        obtain ⟨selectedSource, belongs, label, sorts, leftNext⟩ := leftCovered _ List.mem_cons_self
        obtain ⟨to, present, label', sorts', relatedNext⟩ := offers selectedSource belongs
        obtain ⟨⟨otherLabel, otherSorts, after⟩, found, label'', sorts'', rightNext⟩ := rightMenu.forward to present
        have eqLabel := label.trans (label'.trans label'')
        have eqSorts := sorts.trans (sorts'.trans sorts'')
        cases eqLabel
        cases eqSorts
        exact .inr ⟨⟨.send, _, _, _⟩, _, _, ⟨_, firstHead, .choose List.mem_cons_self⟩,
          ⟨_, lastHead, .choose found⟩, ⟨_, _, leftNext, relatedNext, rightNext⟩⟩
    | retain impossible _ => exact (impossible rfl).elim
  | receive accepts =>
    cases rightPrunes with
    | select rightCovered =>
      cases leftPrunes with
      | retain _ leftMenu =>
        -- The selected input has a match in the subtype's retained menu.
        obtain ⟨selectedSource, belongs, label, sorts, rightNext⟩ := rightCovered _ List.mem_cons_self
        obtain ⟨to, present, label', sorts', relatedNext⟩ := accepts selectedSource belongs
        obtain ⟨⟨otherLabel, otherSorts, after⟩, found, label'', sorts'', leftNext⟩ := leftMenu.forward to present
        have eqLabel := label.trans (label'.trans label'')
        have eqSorts := sorts.trans (sorts'.trans sorts'')
        cases eqLabel
        cases eqSorts
        exact .inr ⟨⟨.receive, _, _, _⟩, _, _, ⟨_, firstHead, .choose found⟩,
          ⟨_, lastHead, .choose List.mem_cons_self⟩, ⟨_, _, leftNext, relatedNext, rightNext⟩⟩
    | retain impossible _ => exact (impossible rfl).elim

/-- Synchronous structural subtyping embeds into asynchronous subtyping.
Each pair of prunings has a common path, which refines itself without anticipation. -/
theorem _root_.Mpst.Scoped.Local.SyncSub.async
    (leftFunctional : left.Functional) (rightFunctional : right.Functional)
    {a : A} {b : B} (related : SyncSub left right a b) : AsyncSub left right a b := by
  intro first prunedLeft last prunedRight
  have compatible : Compatible left right first last := ⟨a, b, prunedLeft, related, prunedRight⟩
  obtain ⟨path, firstFollows, lastFollows⟩ :=
    Follows.common (compatible_steps leftFunctional rightFunctional) compatible
  exact ⟨path, path, firstFollows, lastFollows, Refines.refl path⟩

end Sync

/-- Asynchronous subtyping on closed scoped local types with observable
guarded unfoldings. Payload signatures are compared by equality. -/
abbrev AsyncSubtype (left right : Local Role Label SortName 0) : Prop :=
  AsyncSub observes observes left right

end Mpst.Scoped.Local.Async
