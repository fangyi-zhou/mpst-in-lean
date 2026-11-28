import Mpst.Theory.AsyncCfsm
import Mpst.Scoped.LocalHead
import Mpst.Scoped.FifoBisimulation

namespace Mpst.Cfsm

variable {n : Nat} {Label SortName : Type}

abbrev Message (Label SortName : Type) := Label × List SortName

inductive CompileError where
  | unguardedVariable (index : Nat)
  | selfChannel
  | duplicateLabel
  | invalidState
  deriving Repr, DecidableEq

private structure NumberedEdge (n : Nat) (Label SortName : Type) (owner : Fin n) where
  source : Nat
  event : Event n (Message Label SortName)
  target : Nat
  owned : event.subject = owner

private structure Builder (n : Nat) (Label SortName : Type) (owner : Fin n) where
  size : Nat := 0
  edges : List (NumberedEdge n Label SortName owner) := []

private def Builder.reserve {owner : Fin n} (built : Builder n Label SortName owner) :
    Builder n Label SortName owner := { built with size := built.size + 1 }

private def Builder.record {owner : Fin n} (built : Builder n Label SortName owner)
    (edge : NumberedEdge n Label SortName owner) : Builder n Label SortName owner :=
  { built with edges := edge :: built.edges }

private abbrev Compiler (Label SortName : Type) (owner : Fin n) :=
  StateT (Builder n Label SortName owner) (Except CompileError)

private def fresh {owner : Fin n} : Compiler Label SortName owner Nat := do
  let size := (← get).size
  modify Builder.reserve
  return size

private def makeChannel (owner peer : Fin n) (dir : Direction) (distinct : owner ≠ peer) : Channel n :=
  match dir with
  | .send => ⟨owner, peer, distinct⟩
  | .receive => ⟨peer, owner, Ne.symm distinct⟩

private def makeEvent (owner peer : Fin n) (dir : Direction) (distinct : owner ≠ peer)
    (message : Message Label SortName) :
    { event : Event n (Message Label SortName) // event.subject = owner } :=
  ⟨⟨dir, makeChannel owner peer dir distinct, message⟩, by cases dir <;> rfl⟩

private abbrev Scope (depth : Nat) := Fin depth → Option Nat

private def addEdge {owner : Fin n} (source target : Nat)
    (event : { event : Event n (Message Label SortName) // event.subject = owner }) :
    Compiler Label SortName owner Unit :=
  modify fun state => state.record ⟨source, event.val, target, event.property⟩

section Compilation

variable [DecidableEq Label]

mutual
  /-- A binder is assigned a control state by the next visible action. In-scope
  variables without an assigned state are unguarded. -/
  private def compileNode (owner : Fin n) : {depth : Nat} → Scope depth →
      Scoped.Local (Fin n) Label SortName depth → Compiler Label SortName owner Nat
    | _, _, .end => fresh
    | _, scope, .mu body => compileNode owner (Fin.cases none scope) body
    | _, scope, .var index =>
      match scope index with
      | none => throw (.unguardedVariable index.val)
      | some target => pure target
    | _, scope, .branch (direction, peer) label sorts next rest =>
      if distinct : owner ≠ peer then
        if ¬ (label :: rest.labels).Nodup then
          throw .duplicateLabel
        else do
          let source ← fresh
          let guarded := fun index => (scope index).or (some source)
          let target ← compileNode owner guarded next
          addEdge source target (makeEvent owner peer direction distinct (label, sorts))
          compileEdges owner guarded source peer direction distinct rest >>= fun _ => pure source
      else throw .selfChannel

  private def compileEdges (owner : Fin n) : {depth : Nat} → Scope depth →
      (source : Nat) → (peer : Fin n) → (direction : Direction) → (distinct : owner ≠ peer) →
      Scoped.Branches (Direction × Fin n) Label SortName depth → Compiler Label SortName owner Unit
    | _, _, _, _, _, _, .nil => pure ()
    | _, scope, source, peer, direction, distinct, .cons label sorts next rest => do
      let target ← compileNode owner scope next
      addEdge source target (makeEvent owner peer direction distinct (label, sorts))
      compileEdges owner scope source peer direction distinct rest
end

private abbrev CheckedEdge (n : Nat) (Label SortName : Type) (size : Nat) (owner : Fin n) :=
  { triplet : Fin size × Event n (Message Label SortName) × Fin size // triplet.2.1.subject = owner }

private def NumberedEdge.checked {owner : Fin n} (size : Nat)
    (edge : NumberedEdge n Label SortName owner) :
    Except CompileError (CheckedEdge n Label SortName size owner) :=
  if sources : edge.source < size then
    if targets : edge.target < size then
      .ok ⟨(⟨edge.source, sources⟩, edge.event, ⟨edge.target, targets⟩), edge.owned⟩
    else .error .invalidState
  else .error .invalidState

private def Builder.machine {owner : Fin n} (built : Builder n Label SortName owner)
    (start : Fin built.size) (edges : List (CheckedEdge n Label SortName built.size owner)) :
    Machine n (Message Label SortName) owner where
  size := built.size
  start := start
  edges := edges.map Subtype.val
  owned := by
    intro result member
    obtain ⟨edge, _, rfl⟩ := List.mem_map.mp member
    exact edge.property

/-- Convert a closed, guarded local type to a finite machine. Recursion
variables become back edges and introduce no silent actions. -/
def compileLocal (owner : Fin n) (type : Scoped.Local (Fin n) Label SortName 0) :
    Except CompileError (Machine n (Message Label SortName) owner) := do
  let (start, built) ← (compileNode owner Fin.elim0 type).run {}
  if h : start < built.size then
    let edges ← built.edges.reverse.mapM (NumberedEdge.checked built.size)
    return built.machine ⟨start, h⟩ edges
  else
    throw .invalidState

end Compilation

open Scoped

local notation "L" => Scoped.Local (Fin n) Label SortName
local notation "LS" => Scoped.Branches (Direction × Fin n) Label SortName
local notation "Views" => Nat → L 0
local notation "AutomatonEvent" => Event n (Message Label SortName)

private abbrev headAction (event : AutomatonEvent) : L 0 → L 0 → Prop :=
  Scoped.Local.HeadStep event.direction (Scoped.Async.peer event) event.message.1 event.message.2

private theorem peer_makeEvent (owner peer : Fin n) (dir : Direction) (distinct : owner ≠ peer)
    (message : Message Label SortName) :
    Scoped.Async.peer (makeEvent owner peer dir distinct message).val = peer := by
  cases dir <;> rfl

private theorem event_eq_makeEvent {owner peer : Fin n} {dir : Direction}
    {distinct : owner ≠ peer} {event : AutomatonEvent}
    (subject : event.subject = owner) (direction : event.direction = dir)
    (other : Scoped.Async.peer event = peer) :
    event = (makeEvent owner peer dir distinct event.message).val := by
  rcases event with ⟨direction', ⟨sender, receiver, unequal⟩, message⟩
  cases direction'
  · change sender = owner at subject
    change receiver = peer at other
    subst_vars
    rfl
  · change receiver = owner at subject
    change sender = peer at other
    subst_vars
    rfl

private def NumberedEdge.Sound {owner : Fin n} (views : Views)
    (edge : NumberedEdge n Label SortName owner) : Prop :=
  ∃ residual, headAction edge.event (views edge.source) residual ∧
    Scoped.Local.Exposes residual (views edge.target)

/-- Views record the unfolded local type for each allocated state. While a
choice is being emitted, its state is listed in unfinished so descendants
may target it before all its outgoing edges have been added. -/
private structure Builder.Valid {owner : Fin n} (built : Builder n Label SortName owner)
    (views : Views) (unfinished : List Nat) : Prop where
  bounded : ∀ edge ∈ built.edges, edge.source < built.size ∧ edge.target < built.size
  sound : ∀ edge ∈ built.edges, edge.Sound views
  complete : ∀ {source event residual}, source < built.size → source ∉ unfinished →
    event.subject = owner → headAction event (views source) residual →
    ∃ edge ∈ built.edges, edge.source = source ∧ edge.event = event ∧
      Scoped.Local.Exposes residual (views edge.target)

private structure Builder.Extends {owner : Fin n} (before after : Builder n Label SortName owner)
    (oldViews newViews : Views) : Prop where
  size : before.size ≤ after.size
  views : ∀ {state}, state < before.size → newViews state = oldViews state
  edges : ∀ {edge}, edge ∈ before.edges → edge ∈ after.edges

private theorem Builder.Extends.refl {owner : Fin n} (built : Builder n Label SortName owner)
    (views : Views) : built.Extends built views views :=
  ⟨Nat.le_refl _, fun _ => rfl, fun member => member⟩

private theorem Builder.Extends.trans {owner : Fin n} {a b c : Builder n Label SortName owner}
    {first middle last : Views} (left : a.Extends b first middle) (right : b.Extends c middle last) :
    a.Extends c first last where
  size := Nat.le_trans left.size right.size
  views bound := (right.views (Nat.lt_of_lt_of_le bound left.size)).trans (left.views bound)
  edges member := right.edges (left.edges member)

private def appendView (views : Views) (index : Nat) (head : L 0) : Views :=
  fun state => if state = index then head else views state

private theorem Builder.reserve_extends {owner : Fin n} (built : Builder n Label SortName owner)
    (views : Views) (head : L 0) : built.Extends built.reserve views (appendView views built.size head) :=
  ⟨Nat.le_succ _, fun bound => by simp [appendView, Nat.ne_of_lt bound], fun member => member⟩

private theorem Builder.Valid.reserve {owner : Fin n} {built : Builder n Label SortName owner}
    {views : Views} {unfinished afterUnfinished : List Nat} {head : L 0}
    (valid : built.Valid views unfinished)
    (stillOpen : ∀ {index}, index ∈ unfinished → index ∈ afterUnfinished)
    (atFresh : built.size ∈ afterUnfinished ∨ ∀ {event residual},
      headAction event head residual → False) :
    built.reserve.Valid (appendView views built.size head) afterUnfinished where
  bounded edge member := by
    obtain ⟨source, target⟩ := valid.bounded edge member
    exact ⟨Nat.lt_succ_of_lt source, Nat.lt_succ_of_lt target⟩
  sound edge member := by
    obtain ⟨source, target⟩ := valid.bounded edge member
    simpa [NumberedEdge.Sound, appendView, Nat.ne_of_lt source, Nat.ne_of_lt target] using valid.sound edge member
  complete := by
    intro source event residual bound finished subject action
    by_cases fresh : source = built.size
    · subst source
      rcases atFresh with openState | blocked
      · exact (finished openState).elim
      · exact (blocked (by simpa [appendView] using action)).elim
    · have oldBound : source < built.size := by
        change source < built.size + 1 at bound
        omega
      have oldMove : headAction event (views source) residual := by simpa [appendView, fresh] using action
      obtain ⟨edge, member, src, ev, exposed⟩ := valid.complete oldBound (fun h => finished (stillOpen h))
        subject oldMove
      exact ⟨edge, member, src, ev, by
        simpa [appendView, Nat.ne_of_lt (valid.bounded edge member).2] using exposed⟩

private theorem Builder.record_extends {owner : Fin n} (built : Builder n Label SortName owner)
    (views : Views) (edge : NumberedEdge n Label SortName owner) :
    built.Extends (built.record edge) views views :=
  ⟨Nat.le_refl _, fun _ => rfl, fun member => List.mem_cons_of_mem _ member⟩

private theorem Builder.Valid.record {owner : Fin n} {built : Builder n Label SortName owner}
    {views : Views} {unfinished : List Nat} (valid : built.Valid views unfinished)
    (edge : NumberedEdge n Label SortName owner) (source : edge.source < built.size)
    (target : edge.target < built.size) (sound : edge.Sound views) :
    (built.record edge).Valid views unfinished where
  bounded existing member := by
    rcases List.mem_cons.mp member with rfl | older
    · exact ⟨source, target⟩
    · exact valid.bounded existing older
  sound existing member := by
    rcases List.mem_cons.mp member with rfl | older
    · exact sound
    · exact valid.sound existing older
  complete bound finished subject action := by
    obtain ⟨existing, member, agrees, eventEq, exposed⟩ := valid.complete bound finished subject action
    exact ⟨existing, List.mem_cons_of_mem _ member, agrees, eventEq, exposed⟩

private theorem Builder.Valid.finish {owner : Fin n} {built : Builder n Label SortName owner}
    {views : Views} {unfinished : List Nat} {source : Nat}
    (valid : built.Valid views (source :: unfinished))
    (finish : ∀ {event residual}, event.subject = owner → headAction event (views source) residual →
      ∃ edge ∈ built.edges, edge.source = source ∧ edge.event = event ∧
        Scoped.Local.Exposes residual (views edge.target)) :
    built.Valid views unfinished where
  bounded := valid.bounded
  sound := valid.sound
  complete := by
    intro state event residual bound finished subject action
    by_cases same : state = source
    · subst state
      exact finish subject action
    · exact valid.complete bound (by simpa [same] using finished) subject action

private def Scope.Assigned {depth : Nat} (scope : Scope depth) (sigma : Fin depth → L 0)
    (views : Views) (size : Nat) : Prop :=
  ∀ index, ∃ state, scope index = some state ∧ state < size ∧
    Scoped.Local.Exposes (sigma index) (views state)

/-- Assigned binders already have an allocated view. Pending binders unfold
through the current term, so they will expose whichever head it reaches. -/
private structure Scope.Resolves {depth : Nat} (scope : Scope depth) (sigma : Fin depth → L 0)
    (views : Views) (size : Nat) (type : L depth) : Prop where
  assigned : ∀ {index state}, scope index = some state → state < size ∧
    Scoped.Local.Exposes (sigma index) (views state)
  pending : ∀ {index head}, scope index = none → Scoped.Local.Exposes (type.substitute sigma) head →
    Scoped.Local.Exposes (sigma index) head

private theorem Scope.Assigned.resolves {depth : Nat} {scope : Scope depth} {sigma : Fin depth → L 0}
    {views : Views} {size : Nat} (assigned : scope.Assigned sigma views size) (type : L depth) :
    scope.Resolves sigma views size type where
  assigned := by
    intro index state known
    obtain ⟨_, value, bound, exposed⟩ := assigned index
    cases Option.some.inj (value.symm.trans known)
    exact ⟨bound, exposed⟩
  pending := by
    intro index head unassigned _
    obtain ⟨_, value, _, _⟩ := assigned index
    simp [value] at unassigned

private theorem Scope.Assigned.extend {owner : Fin n} {a b : Builder n Label SortName owner}
    {depth : Nat} {scope : Scope depth} {sigma : Fin depth → L 0} {first second : Views}
    (assigned : scope.Assigned sigma first a.size) (extension : a.Extends b first second) :
    scope.Assigned sigma second b.size := by
  intro index
  obtain ⟨state, value, bound, exposed⟩ := assigned index
  exact ⟨state, value, Nat.lt_of_lt_of_le bound extension.size, (extension.views bound).symm ▸ exposed⟩

private theorem Scope.Resolves.enter {depth : Nat} {scope : Scope depth} {sigma : Fin depth → L 0}
    {views : Views} {size : Nat} {body : L (depth + 1)}
    (resolve : scope.Resolves sigma views size (.mu body)) :
    Scope.Resolves (Fin.cases none scope)
      (Fin.cases ((Term.mu body).substitute sigma) sigma) views size body where
  assigned := by
    intro index
    refine Fin.cases ?_ (fun i => ?_) index
    · simp
    · simpa only [Fin.cases_succ] using @resolve.assigned i
  pending := by
    intro index head
    have unfoldExposure (exposed : Scoped.Local.Exposes
        (body.substitute (Fin.cases ((Term.mu body).substitute sigma) sigma)) head) :
        Scoped.Local.Exposes ((Term.mu body).substitute sigma) head := by
      apply Scoped.Local.Exposes.unfold
      rw [Term.unfold_liftSubstitution]
      exact exposed
    refine Fin.cases ?_ (fun i => ?_) index
    · exact fun _ exposed => unfoldExposure exposed
    · exact fun unassigned exposed => resolve.pending (by simpa using unassigned) (unfoldExposure exposed)

private theorem Scope.Resolves.assign_fresh {owner : Fin n} {built : Builder n Label SortName owner}
    {depth : Nat} {scope : Scope depth} {sigma : Fin depth → L 0} {views : Views}
    {type : L depth} {head : L 0} (resolve : scope.Resolves sigma views built.size type)
    (exposed : Scoped.Local.Exposes (type.substitute sigma) head) :
    Scope.Assigned (fun i => (scope i).or (some built.size)) sigma
      (appendView views built.size head) built.reserve.size := by
  intro index
  cases value : scope index with
  | some state =>
    obtain ⟨bound, exposed⟩ := resolve.assigned value
    exact ⟨state, by simp [value], Nat.lt_succ_of_lt bound, by
      simpa [appendView, Nat.ne_of_lt bound] using exposed⟩
  | none =>
    exact ⟨built.size, by simp [value], Nat.lt_succ_self _, by
      simpa [appendView] using resolve.pending value exposed⟩

private def ChoiceFits {owner peer : Fin n} {direction : Direction} (distinct : owner ≠ peer)
    (head : L 0) (choices : LS 0) : Prop :=
  ∀ {label sorts residual}, Branches.Selects label sorts residual choices →
    headAction (makeEvent owner peer direction distinct (label, sorts)).val head residual

private theorem ChoiceFits.branch {owner peer : Fin n} {direction : Direction} (distinct : owner ≠ peer)
    {label : Label} {sorts : List SortName} {first : L 0} {rest : LS 0} :
    ChoiceFits (direction := direction) distinct (.branch (direction, peer) label sorts first rest)
      (.cons label sorts first rest) := by
  intro _ _ _ selection
  unfold headAction
  rw [peer_makeEvent]
  exact .select selection

private def ChoicesCovered {owner peer : Fin n} {direction : Direction} (distinct : owner ≠ peer)
    (built : Builder n Label SortName owner) (views : Views) (source : Nat) (choices : LS 0) : Prop :=
  ∀ {label sorts residual}, Branches.Selects label sorts residual choices →
    ∃ edge ∈ built.edges, edge.source = source ∧
      edge.event = (makeEvent owner peer direction distinct (label, sorts)).val ∧
      Scoped.Local.Exposes residual (views edge.target)

private theorem ChoicesCovered.extend {owner peer : Fin n} {direction : Direction} {distinct : owner ≠ peer}
    {before after : Builder n Label SortName owner} {oldViews newViews : Views} {source : Nat}
    {choices : LS 0} {unfinished : List Nat} (covered : ChoicesCovered (direction := direction) distinct
      before oldViews source choices)
    (valid : before.Valid oldViews unfinished) (extension : before.Extends after oldViews newViews) :
    ChoicesCovered (direction := direction) distinct after newViews source choices := by
  intro label sorts residual choice
  obtain ⟨edge, member, src, ev, exposed⟩ := covered choice
  exact ⟨edge, extension.edges member, src, ev,
    (extension.views (valid.bounded edge member).2).symm ▸ exposed⟩

private theorem compile_bind_success {owner : Fin n} {A B : Type}
    {action : Compiler Label SortName owner A} {next : A → Compiler Label SortName owner B}
    {state result : Builder n Label SortName owner} {value : B}
    (success : (action >>= next).run state = .ok (value, result)) :
    ∃ first intermediate, action.run state = .ok (first, intermediate) ∧
      (next first).run intermediate = .ok (value, result) := by
  change (action.run state >>= fun (first, intermediate) => (next first).run intermediate) = _ at success
  cases part : action.run state with
  | error reason => simp [part, bind, Except.bind] at success
  | ok pair =>
    rcases pair with ⟨first, intermediate⟩
    exact ⟨first, intermediate, rfl, by simpa [part, bind, Except.bind] using success⟩

private theorem ChoicesCovered.cons {owner peer : Fin n} {direction : Direction} {distinct : owner ≠ peer}
    {built : Builder n Label SortName owner} {views : Views} {source : Nat} {label : Label}
    {sorts : List SortName} {first : L 0} {rest : LS 0}
    (coveredHead : ∃ edge ∈ built.edges, edge.source = source ∧
      edge.event = (makeEvent owner peer direction distinct (label, sorts)).val ∧
      Scoped.Local.Exposes first (views edge.target))
    (coveredTail : ChoicesCovered (direction := direction) distinct built views source rest) :
    ChoicesCovered (direction := direction) distinct built views source (.cons label sorts first rest) := by
  intro _ _ _ choice
  cases choice with
  | here => exact coveredHead
  | there selected => exact coveredTail selected

private theorem Builder.record_choice {owner peer : Fin n} {direction : Direction} {distinct : owner ≠ peer}
    {built : Builder n Label SortName owner} {views : Views} {source target : Nat} {label : Label}
    {sorts : List SortName} {next : L 0}
    (exposed : Scoped.Local.Exposes next (views target)) :
    ChoicesCovered (direction := direction) distinct
      (built.record ⟨source, (makeEvent owner peer direction distinct (label, sorts)).val, target,
        (makeEvent owner peer direction distinct (label, sorts)).property⟩)
      views source (.cons label sorts next .nil) := by
  intro _ _ _ selection
  cases selection with
  | here => exact ⟨_, List.mem_cons_self, rfl, rfl, exposed⟩
  | there impossible => cases impossible

section Verification

variable [DecidableEq Label]

mutual
  private theorem compileNode_sound (owner : Fin n) : ∀ {depth : Nat} (type : L depth)
      {scope : Scope depth} {sigma : Fin depth → L 0}
      {built result : Builder n Label SortName owner} {views : Views} {unfinished : List Nat} {start : Nat},
      scope.Resolves sigma views built.size type → built.Valid views unfinished →
      (compileNode owner scope type).run built = .ok (start, result) →
      ∃ newViews, built.Extends result views newViews ∧ result.Valid newViews unfinished ∧
        start < result.size ∧ Scoped.Local.Exposes (type.substitute sigma) (newViews start)
  | _, .end => by
      rename_i built result views unfinished start depth scope sigma
      intro resolves valid success
      change Except.ok (built.size, built.reserve) = _ at success
      cases success
      have noMove : ∀ {event : AutomatonEvent} {residual : L 0}, headAction event .end residual → False := by
        intro event residual action
        cases action
      exact ⟨_, built.reserve_extends views .end,
        valid.reserve (fun member => member) (.inr noMove), Nat.lt_succ_self _,
        by simpa [appendView, Term.substitute] using Scoped.Local.Exposes.end⟩
  | _, .var index => by
      rename_i built result views unfinished start depth scope sigma
      intro resolves valid success
      rw [compileNode] at success
      cases value : scope index with
      | none =>
        rw [value] at success
        change Except.error (CompileError.unguardedVariable index.val) = _ at success
        cases success
      | some target =>
        rw [value] at success
        change Except.ok (target, built) = _ at success
        cases success
        obtain ⟨bound, exposed⟩ := resolves.assigned value
        exact ⟨views, .refl built views, valid, bound, exposed⟩
  | _, .mu body => by
      rename_i built result views unfinished start depth scope sigma
      intro resolves valid success
      rw [compileNode] at success
      obtain ⟨newViews, extension, newValid, bound, exposes⟩ :=
        compileNode_sound owner body resolves.enter valid success
      refine ⟨newViews, extension, newValid, bound, .unfold ?_⟩
      rw [Term.unfold_liftSubstitution]
      exact exposes
  | _, .branch action label sorts next rest => by
      rename_i built result views unfinished start depth scope sigma
      intro resolves valid success
      rcases action with ⟨direction, peer⟩
      rw [compileNode] at success
      by_cases distinct : owner ≠ peer
      · rw [dite_eq_left distinct] at success
        by_cases labelsDistinct : (label :: rest.labels).Nodup
        · rw [ite_eq_right (not_not_intro labelsDistinct)] at success
          obtain ⟨source, reserved, freshRun, compileBody⟩ := compile_bind_success success
          change Except.ok (built.size, built.reserve) = _ at freshRun
          cases freshRun
          obtain ⟨target, bodyResult, bodyRun, recordHead⟩ := compile_bind_success compileBody
          obtain ⟨⟨⟩, emitted, recordRun, compileTail⟩ := compile_bind_success recordHead
          let edge : NumberedEdge n Label SortName owner :=
            ⟨built.size, (makeEvent owner peer direction distinct (label, sorts)).val, target,
              (makeEvent owner peer direction distinct (label, sorts)).property⟩
          change Except.ok ((), bodyResult.record edge) = _ at recordRun
          cases recordRun
          obtain ⟨⟨⟩, tailResult, tailRun, finish⟩ := compile_bind_success compileTail
          change Except.ok (built.size, tailResult) = _ at finish
          cases finish
          let head : L 0 := .branch (direction, peer) label sorts (next.substitute sigma) (rest.substitute sigma)
          let afterReserve := appendView views built.size head
          have initialExt := built.reserve_extends views head
          have pendingValid : built.reserve.Valid afterReserve (built.size :: unfinished) :=
            valid.reserve (fun member => List.mem_cons_of_mem _ member) (.inl List.mem_cons_self)
          have freshScope := resolves.assign_fresh (show Scoped.Local.Exposes
            ((Term.branch (direction, peer) label sorts next rest).substitute sigma) head from .branch)
          obtain ⟨afterBody, bodyExt, bodyValid, targetBound, targetExposed⟩ :=
            compileNode_sound owner next (freshScope.resolves next) pendingValid bodyRun
          have freshBound : built.size < built.reserve.size := Nat.lt_succ_self _
          have sourceAtBody : afterBody built.size = head := by
            simpa [afterReserve, appendView] using bodyExt.views freshBound
          have sourceBound := Nat.lt_of_lt_of_le freshBound bodyExt.size
          have headFits : ChoiceFits (direction := direction) distinct (afterBody built.size)
              (.cons label sorts (next.substitute sigma) (rest.substitute sigma)) := by
            rw [sourceAtBody]
            exact ChoiceFits.branch distinct
          have sound : edge.Sound afterBody := ⟨_, headFits .here, targetExposed⟩
          have validWithHead := bodyValid.record edge sourceBound targetBound sound
          have extendsWithHead := bodyResult.record_extends afterBody edge
          have compileScope := freshScope.extend (bodyExt.trans extendsWithHead)
          have tailFits : ChoiceFits (direction := direction) distinct (afterBody built.size) (rest.substitute sigma) :=
            fun chosen => headFits (.there chosen)
          obtain ⟨newViews, tailExt, tailValid, tailCovered⟩ :=
            compileEdges_sound owner rest compileScope validWithHead sourceBound tailFits tailRun
          have withHead : ChoicesCovered (direction := direction) distinct (bodyResult.record edge)
              afterBody built.size (.cons label sorts (next.substitute sigma) .nil) :=
            Builder.record_choice targetExposed
          have completeHead : ChoicesCovered (direction := direction) distinct result
              newViews built.size (.cons label sorts (next.substitute sigma) .nil) :=
            ChoicesCovered.extend withHead validWithHead tailExt
          have complete : ChoicesCovered (direction := direction) distinct result newViews built.size
              (.cons label sorts (next.substitute sigma) (rest.substitute sigma)) :=
            ChoicesCovered.cons (completeHead .here) tailCovered
          have sourceAtFinish := (tailExt.views sourceBound).trans sourceAtBody
          have finishedValid := tailValid.finish (fun {event residual} subject action => by
            rw [sourceAtFinish] at action
            obtain ⟨directionEq, peerEq, chosen⟩ := action.choice_of_branch
            obtain ⟨edge, member, src, eventEq, exposed⟩ := complete chosen
            have mentions := event_eq_makeEvent (distinct := distinct) subject directionEq peerEq
            exact ⟨edge, member, src, eventEq.trans mentions.symm, exposed⟩)
          exact ⟨newViews, initialExt.trans (bodyExt.trans (extendsWithHead.trans tailExt)), finishedValid,
            Nat.lt_of_lt_of_le sourceBound tailExt.size, sourceAtFinish.symm ▸ .branch⟩
        · rw [ite_eq_left labelsDistinct] at success
          change Except.error CompileError.duplicateLabel = _ at success
          cases success
      · rw [dite_eq_right distinct] at success
        change Except.error CompileError.selfChannel = _ at success
        cases success
  termination_by depth type => sizeOf type
  decreasing_by all_goals (simp_wf; omega)

  private theorem compileEdges_sound (owner : Fin n) : ∀ {depth : Nat} (rest : LS depth)
      {scope : Scope depth} {sigma : Fin depth → L 0} {built result : Builder n Label SortName owner}
      {views : Views} {unfinished : List Nat} {source : Nat} {peer : Fin n} {direction : Direction}
      {distinct : owner ≠ peer},
      scope.Assigned sigma views built.size → built.Valid views unfinished → source < built.size →
      ChoiceFits (direction := direction) distinct (views source) (rest.substitute sigma) →
      (compileEdges owner scope source peer direction distinct rest).run built = .ok ((), result) →
      ∃ newViews, built.Extends result views newViews ∧ result.Valid newViews unfinished ∧
        ChoicesCovered (direction := direction) distinct result newViews source (rest.substitute sigma)
  | _, .nil => by
      rename_i built result views unfinished source peer direction distinct depth scope sigma
      intro assigned valid sourceBound fits success
      change Except.ok ((), built) = _ at success
      cases success
      exact ⟨views, .refl built views, valid, fun chosen => nomatch chosen⟩
  | _, .cons label sorts next rest => by
      rename_i built result views unfinished source peer direction distinct depth scope sigma
      intro assigned valid sourceBound fits success
      rw [compileEdges] at success
      obtain ⟨target, bodyResult, bodyRun, remaining⟩ := compile_bind_success success
      obtain ⟨⟨⟩, recorded, recordRun, tailRun⟩ := compile_bind_success remaining
      let edge : NumberedEdge n Label SortName owner :=
        ⟨source, (makeEvent owner peer direction distinct (label, sorts)).val, target,
          (makeEvent owner peer direction distinct (label, sorts)).property⟩
      change Except.ok ((), bodyResult.record edge) = _ at recordRun
      cases recordRun
      obtain ⟨afterBody, bodyExt, bodyValid, targetBound, targetExposed⟩ :=
        compileNode_sound owner next (assigned.resolves next) valid bodyRun
      have sourceAtBody := bodyExt.views sourceBound
      have sourceInBody := Nat.lt_of_lt_of_le sourceBound bodyExt.size
      have sound : edge.Sound afterBody :=
        ⟨_, sourceAtBody.symm ▸ fits .here, targetExposed⟩
      have validWithHead := bodyValid.record edge sourceInBody targetBound sound
      have extendsWithHead := bodyResult.record_extends afterBody edge
      have extension := bodyExt.trans extendsWithHead
      have fitsTail : ChoiceFits (direction := direction) distinct (afterBody source) (rest.substitute sigma) :=
        fun chosen => sourceAtBody.symm ▸ fits (.there chosen)
      obtain ⟨newViews, tailExt, tailValid, tailCovered⟩ :=
        compileEdges_sound owner rest (assigned.extend extension) validWithHead sourceInBody fitsTail tailRun
      have withHead : ChoicesCovered (direction := direction) distinct (bodyResult.record edge)
          afterBody source (.cons label sorts (next.substitute sigma) .nil) :=
        Builder.record_choice targetExposed
      have completeHead : ChoicesCovered (direction := direction) distinct result
          newViews source (.cons label sorts (next.substitute sigma) .nil) :=
        ChoicesCovered.extend withHead validWithHead tailExt
      exact ⟨newViews, extension.trans tailExt, tailValid, ChoicesCovered.cons (completeHead .here) tailCovered⟩
  termination_by depth rest => sizeOf rest
  decreasing_by all_goals (simp_wf; omega)
end

end Verification

private theorem checked_values {owner : Fin n} {size : Nat} {edge : NumberedEdge n Label SortName owner}
    {checked : CheckedEdge n Label SortName size owner}
    (converted : edge.checked size = .ok checked) :
    checked.val.1.val = edge.source ∧ checked.val.2.1 = edge.event ∧ checked.val.2.2.val = edge.target := by
  unfold NumberedEdge.checked at converted
  split at converted
  · split at converted
    · cases converted
      exact ⟨rfl, rfl, rfl⟩
    · cases converted
  · cases converted

private theorem mapM_ok_members {E A B : Type} {convert : A → Except E B}
    {input : List A} {output : List B} (converted : input.mapM convert = .ok output) :
    (∀ item ∈ output, ∃ original ∈ input, convert original = .ok item) ∧
    (∀ original ∈ input, ∃ item ∈ output, convert original = .ok item) := by
  induction input generalizing output with
  | nil =>
    change Except.ok [] = .ok output at converted
    cases converted
    simp
  | cons first rest ih =>
    rw [List.mapM_cons] at converted
    cases headRun : convert first with
    | error reason =>
      rw [headRun] at converted
      cases converted
    | ok head =>
      cases tailRun : rest.mapM convert with
      | error reason =>
        rw [headRun] at converted
        change ((rest.mapM convert) >>= _) = _ at converted
        rw [tailRun] at converted
        cases converted
      | ok tail =>
        rw [headRun] at converted
        change ((rest.mapM convert) >>= _) = _ at converted
        rw [tailRun] at converted
        change Except.ok (head :: tail) = _ at converted
        cases converted
        obtain ⟨fromTail, toTail⟩ := ih tailRun
        constructor
        · intro item member
          rcases List.mem_cons.mp member with rfl | inTail
          · exact ⟨first, List.mem_cons_self, headRun⟩
          · obtain ⟨original, oldMember, oldRun⟩ := fromTail item inTail
            exact ⟨original, List.mem_cons_of_mem _ oldMember, oldRun⟩
        · intro original member
          rcases List.mem_cons.mp member with rfl | inTail
          · exact ⟨head, List.mem_cons_self, headRun⟩
          · obtain ⟨item, found, oldRun⟩ := toTail original inTail
            exact ⟨item, List.mem_cons_of_mem _ found, oldRun⟩

private theorem Builder.machine_step_iff {owner : Fin n} {built : Builder n Label SortName owner}
    {initial source target : Fin built.size} {event : AutomatonEvent}
    {checked : List (CheckedEdge n Label SortName built.size owner)}
    (checkedAll : built.edges.reverse.mapM (NumberedEdge.checked built.size) = .ok checked) :
    (built.machine initial checked).Step event source target ↔
      ∃ edge ∈ built.edges, edge.source = source.val ∧ edge.event = event ∧ edge.target = target.val := by
  change (source, event, target) ∈ checked.map Subtype.val ↔ _
  constructor
  · intro step
    obtain ⟨new, member, same⟩ : ∃ new ∈ checked, new.val = (source, event, target) := List.mem_map.mp step
    obtain ⟨edge, old, checkedEdge⟩ := (mapM_ok_members checkedAll).1 new member
    obtain ⟨src, ev, dst⟩ := checked_values checkedEdge
    rw [same] at src ev dst
    exact ⟨edge, List.mem_reverse.mp old, src.symm, ev.symm, dst.symm⟩
  · rintro ⟨edge, member, src, ev, dst⟩
    obtain ⟨new, checkedMember, converted⟩ :=
      (mapM_ok_members checkedAll).2 edge (List.mem_reverse.mpr member)
    obtain ⟨sourceValue, eventValue, targetValue⟩ := checked_values converted
    refine List.mem_map.mpr ⟨new, checkedMember, ?_⟩
    exact Prod.ext (Fin.ext (sourceValue.trans src))
      (Prod.ext (eventValue.trans ev) (Fin.ext (targetValue.trans dst)))

private def Builder.bisimulation {owner : Fin n} {built : Builder n Label SortName owner}
    {views : Views} {start : Fin built.size} {checked : List (CheckedEdge n Label SortName built.size owner)}
    (valid : built.Valid views [])
    (checkedAll : built.edges.reverse.mapM (NumberedEdge.checked built.size) = .ok checked) :
    Scoped.Async.EndpointBisimulation (built.machine start checked) where
  related type state := Scoped.Local.Exposes type (views state.val)
  forward := by
    intro event before after state subject exposed moved
    obtain ⟨edge, member, src, ev, residual⟩ :=
      valid.complete state.isLt (by simp) subject (exposed.step_iff.mp moved)
    let next : Fin built.size := ⟨edge.target, (valid.bounded edge member).2⟩
    exact ⟨next, (built.machine_step_iff checkedAll).mpr ⟨edge, member, src, ev, rfl⟩, residual⟩
  reverse := by
    intro event before state next _subject exposed moved
    obtain ⟨edge, member, src, ev, dst⟩ := (built.machine_step_iff checkedAll).mp moved
    obtain ⟨residual, step, nextExposed⟩ := valid.sound edge member
    rw [src, ev] at step
    exact ⟨residual, exposed.step step, dst ▸ nextExposed⟩

/-- Every successful compilation relates its start state to the input type
and matches each local action in both directions, including recursion jumps. -/
theorem compileLocal_bisimulation [DecidableEq Label] {owner : Fin n} {type : L 0}
    {machine : Machine n (Message Label SortName) owner}
    (success : compileLocal owner type = .ok machine) :
    ∃ bisimulation : Scoped.Async.EndpointBisimulation machine, bisimulation.related type machine.start := by
  unfold compileLocal at success
  cases ran : (compileNode owner Fin.elim0 type).run {} with
  | error reason =>
    rw [ran] at success
    cases success
  | ok result =>
    rcases result with ⟨start, built⟩
    rw [ran] at success
    change (if bound : start < built.size then
      built.edges.reverse.mapM (NumberedEdge.checked built.size) >>= fun edges =>
        .ok (built.machine ⟨start, bound⟩ edges)
      else .error .invalidState) = .ok machine at success
    by_cases bound : start < built.size
    · rw [dite_eq_left bound] at success
      cases checkedAll : built.edges.reverse.mapM (NumberedEdge.checked built.size) with
      | error error =>
        rw [checkedAll] at success
        cases success
      | ok checked =>
        rw [checkedAll] at success
        change Except.ok (built.machine ⟨start, bound⟩ checked) = _ at success
        cases success
        let sigma : Fin 0 → L 0 := Fin.elim0
        let views : Views := fun _ => .end
        have resolves : Scope.Resolves Fin.elim0 sigma views 0 type :=
          ⟨fun {index} => Fin.elim0 index, fun {index} => Fin.elim0 index⟩
        have empty : ({} : Builder n Label SortName owner).Valid views [] := by
          refine ⟨?_, ?_, ?_⟩
          · intro edge member
            cases member
          · intro edge member
            cases member
          · intro _ _ _ bound
            exact (Nat.not_lt_zero _ bound).elim
        obtain ⟨views, _, valid, _, related⟩ := compileNode_sound owner type resolves empty ran
        have identity : sigma = Term.var := funext fun index => Fin.elim0 index
        rw [identity, Term.substitute_var] at related
        exact ⟨built.bisimulation valid checkedAll, related⟩
    · rw [dite_eq_right bound] at success
      cases success

end Mpst.Cfsm
