import Mpst.Scoped.Async.Pruning.Trace

namespace Mpst.Scoped.Local.Async

variable {Role Label SortName A B C : Type}

local notation "Act" => Action Role Label SortName
local notation "Linear" => Path (Action Role Label SortName)

theorem _root_.Mpst.Scoped.Local.Head.Step.in_choice {State : Type} {event : Act} {after : State}
    {direction : Direction} {other : Role} {first : Alternative Label SortName State}
    {rest : List (Alternative Label SortName State)}
    (step : Head.Step event.direction event.peer event.label event.sorts (.choice direction other first rest) after) :
    event.direction = direction ∧ event.peer = other ∧
      (⟨event.label, event.sorts, after⟩ : Alternative Label SortName State) ∈ first :: rest := by
  cases event
  cases step with
  | choose member => exact ⟨rfl, rfl, member⟩

theorem _root_.Mpst.Scoped.Local.Head.Step.of_mapped_head {Source Target : Type} (map : Source → Target)
    {head : Head Role Label SortName Source} {action : Act} {after : Target}
    (moved : Head.Step action.direction action.peer action.label action.sorts (head.map map) after) :
    ∃ original, Head.Step action.direction action.peer action.label action.sorts head original ∧ map original = after := by
  cases head with
  | «end» =>
    change Head.Step _ _ _ _ .end _ at moved
    cases moved
  | choice direction other first rest =>
    obtain ⟨sameDirection, samePeer, member⟩ := moved.in_choice
    change _ ∈ (first :: rest).map (Alternative.map map) at member
    obtain ⟨⟨originalLabel, originalSorts, originalNext⟩, present, same⟩ := List.mem_map.mp member
    obtain ⟨sameLabel, sameSorts, sameNext⟩ := Alternative.mk.inj same
    rw [sameDirection, samePeer, ← sameLabel, ← sameSorts]
    exact ⟨originalNext, .choose present, sameNext⟩

theorem Tree.step_from_unfolding {Seed : Type} {heads : Seed → Head Role Label SortName Seed}
    {start : Seed} {action : Act} {after : Tree Role Label SortName}
    (step : ObservedStep Tree.observes action.direction action.peer action.label action.sorts
      (Tree.ofHeads heads start) after) :
    ∃ next, Head.Step action.direction action.peer action.label action.sorts (heads start) next ∧
      Tree.ofHeads heads next = after := by
  obtain ⟨head, seen, move⟩ := step
  change (Tree.ofHeads heads start).head = head at seen
  rw [Tree.head_ofHeads] at seen
  subst head
  exact move.of_mapped_head (Tree.ofHeads heads)

theorem Pruning.Menu.map_right {related : A → B → Prop} {after : A → C → Prop}
    {source : List (Alternative Label SortName A)} {target : List (Alternative Label SortName B)}
    (menu : Pruning.Menu related source target) (lift : B → C)
    (maps : ∀ {a b}, related a b → after a (lift b)) :
    Pruning.Menu after source (target.map (Alternative.map lift)) := by
  induction menu with
  | nil => exact .nil
  | cons label sorts next _ ih => exact .cons label sorts (maps next) ih

theorem Pruning.Rule.map_right {resolve : Direction} {related : A → B → Prop} {after : A → C → Prop}
    {source : Head Role Label SortName A} {target : Head Role Label SortName B}
    (rule : Pruning.Rule resolve related source target) (lift : B → C)
    (maps : ∀ {a b}, related a b → after a (lift b)) :
    Pruning.Rule resolve after source (target.map lift) := by
  cases rule with
  | «end» => exact .end
  | select covers =>
    apply Pruning.Rule.select
    have keep := covers.map (mapped := fun c a => after a c) lift id (fun step => maps step)
    simpa only [Alternative.map_id, List.map_id, List.map_cons, List.map_nil, id_eq] using keep
  | retain other ordered => exact .retain other (ordered.map_right lift maps)

/-- Unfolding a coalgebra whose heads prune the source heads produces a
pruned tree, even if the coalgebra tracks unbounded execution history. -/
theorem Prunes.of_coalgebra {source : Observe Role Label SortName A}
    (resolve : Direction) (heads : B → Head Role Label SortName B) (related : A → B → Prop)
    (consistent : ∀ a b, related a b →
      ∃ head, source a head ∧ Pruning.Rule resolve related head (heads b))
    {a : A} {b : B} (initial : related a b) :
    Prunes resolve source a (Tree.ofHeads heads b) := by
  let rel := fun state tree => ∃ b, related state b ∧ tree = Tree.ofHeads heads b
  apply Prunes.coinduct resolve source rel ?_ a _ ⟨b, initial, rfl⟩
  rintro state _ ⟨b, current, rfl⟩
  obtain ⟨visible, exposure, step⟩ := consistent state b current
  refine ⟨visible, exposure, ?_⟩
  rw [Tree.head_ofHeads]
  exact step.map_right (Tree.ofHeads heads) (fun residual => ⟨_, residual, rfl⟩)

private theorem choose_head_with_step {direction resolve : Direction} {peer : Role}
    {first : Alternative Label SortName A} {rest : List (Alternative Label SortName A)}
    {label : Label} {sorts : List SortName} {successor : B} (read : B → A)
    (defaults : ∀ alt ∈ first :: rest, ∃ b, alt.next = read b)
    (chosen : (⟨label, sorts, read successor⟩ : Alternative Label SortName A) ∈ first :: rest) :
    ∃ target, Pruning.Rule resolve (fun a b => a = read b) (.choice direction peer first rest) target ∧
      Head.Step direction peer label sorts target successor := by
  classical
  by_cases picks : direction = resolve
  · subst direction
    refine ⟨.choice resolve peer ⟨label, sorts, successor⟩ [], .select ?_, .choose List.mem_cons_self⟩
    intro alt member
    obtain rfl := List.mem_singleton.mp member
    exact ⟨⟨label, sorts, read successor⟩, chosen, rfl, rfl, rfl⟩
  · let branch := (⟨label, sorts, read successor⟩ : Alternative Label SortName A)
    let child (alt : Alternative Label SortName A) : B :=
      if alt = branch then successor
      else if inMenu : alt ∈ first :: rest then (defaults alt inMenu).choose else successor
    let expand (alt : Alternative Label SortName A) := alt.map (fun _ => child alt)
    have related : ∀ alt ∈ first :: rest, alt.next = read (child alt) := by
      intro alt member
      by_cases same : alt = branch
      · subst alt
        simp [child, branch]
      · simpa only [child, same, ite_false, dite_eq_left member] using (defaults alt member).choose_spec
    have retained : expand branch ∈ expand first :: rest.map expand := List.mem_map_of_mem chosen
    have selected : expand branch = (⟨label, sorts, successor⟩ : Alternative Label SortName B) := by
      simp [expand, branch, child, Alternative.map]
    refine ⟨.choice direction peer (expand first) (rest.map expand), .retain picks ?_, .choose ?_⟩
    · exact Pruning.Menu.map_children child _ related
    · exact selected ▸ retained

private theorem choose_head_for_schedule (resolve : Direction) (read : B → A)
    (head : Head Role Label SortName A) (advance : Option (Act × B))
    (defaults : ∀ alt ∈ head.alternatives, ∃ b, alt.next = read b)
    (possible : ∀ action next, advance = some (action, next) →
      Head.Step action.direction action.peer action.label action.sorts head (read next)) :
    ∃ target, Pruning.Rule resolve (fun a b => a = read b) head target ∧
      ∀ action next, advance = some (action, next) →
        Head.Step action.direction action.peer action.label action.sorts target next := by
  cases advance with
  | none =>
    cases head with
    | «end» => exact ⟨.end, .end, fun _ _ impossible => nomatch impossible⟩
    | choice direction peer first rest =>
      obtain ⟨next, readNext⟩ := defaults first List.mem_cons_self
      have offered : (⟨first.label, first.sorts, read next⟩ : Alternative Label SortName A) ∈ first :: rest := by
        rw [← readNext]
        cases first
        exact List.mem_cons_self
      obtain ⟨target, follows, _⟩ := choose_head_with_step (resolve := resolve) (direction := direction)
        (peer := peer) read defaults offered
      exact ⟨target, follows, fun _ _ impossible => nomatch impossible⟩
  | some pair =>
    obtain ⟨action, next⟩ := pair
    have step := possible action next rfl
    cases step with
    | choose present =>
      obtain ⟨target, follows, moved⟩ := choose_head_with_step (resolve := resolve)
        (direction := action.direction) (peer := action.peer) read defaults present
      refine ⟨target, follows, ?_⟩
      intro other successor same
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj same).symm
      exact moved

private theorem mapped_step {direction : Direction} {peer : Role} {label : Label} {sorts : List SortName}
    {head : Head Role Label SortName B} {next : B}
    (move : Head.Step direction peer label sorts head next) (map : B → C) :
    Head.Step direction peer label sorts (head.map map) (map next) := by
  cases move with
  | choose present => exact .choose (List.mem_map_of_mem present)

private def pick_first (head : Head Role Label SortName B) : Option (Act × B) :=
  match head with
  | .end => none
  | .choice direction peer first _ => some (⟨direction, peer, first.label, first.sorts⟩, first.next)

private theorem pick_first_correct (head : Head Role Label SortName B) :
    match pick_first head with
    | none => head = .end
    | some (action, next) => Head.Step action.direction action.peer action.label action.sorts head next := by
  cases head with
  | «end» => rfl
  | choice _ _ first _ =>
    cases first
    exact .choose List.mem_cons_self

/-- The completed path contains exactly the specified actions at all
positions where the prescribed action stream has a step. -/
def Path.Extends (complete prescribed : Linear) : Prop :=
  ∀ index action, prescribed.atIndex index = some action → complete.atIndex index = some action

theorem Path.unfold_extends (prescribed : A → Option (Act × A)) (complete : B → Option (Act × B))
    (related : A → B → Prop)
    (continues : ∀ a b, related a b →
      ∀ action after, prescribed a = some (action, after) →
        ∃ next, complete b = some (action, next) ∧ related after next)
    {a : A} {b : B} (initial : related a b) :
    (Path.unfold complete b).Extends (Path.unfold prescribed a) := by
  intro index action present
  induction index generalizing a b with
  | zero =>
    cases taken : prescribed a with
    | none => simp [taken] at present
    | some move =>
      obtain ⟨label, after⟩ := move
      have same : label = action := by simpa [taken] using present
      subst label
      obtain ⟨_, step, _⟩ := continues a b initial action after taken
      simp [step]
  | succ index ih =>
    cases taken : prescribed a with
    | none =>
      have ended : (Path.unfold prescribed a).atIndex 0 = none := by simp [taken]
      rw [Path.eq_end ended] at present
      cases present
    | some move =>
      obtain ⟨label, after⟩ := move
      obtain ⟨next, step, residual⟩ := continues a b initial label after taken
      change (Path.unfold prescribed a).tail.atIndex index = some action at present
      change (Path.unfold complete b).tail.atIndex index = some action
      rw [Path.unfold_tail taken] at present
      rw [Path.unfold_tail step]
      exact ih residual present

/-- Resolve an endpoint consistently with an entire prescribed stream of
actions. The stream may be infinite or stop at a blocked input. In the
finite case the pruned path completes the remaining behaviour. -/
theorem Prunes.exists_following_schedule
    {source : Observe Role Label SortName A} {invariant : A → Prop}
    (functional : source.Functional)
    (progress : ∀ state, invariant state →
      ∃ head, source state head ∧ ∀ alt ∈ head.alternatives, invariant alt.next)
    (resolve : Direction) (visited : Nat → A) (scheduled : Nat → Option (Act × Nat))
    (validSchedule : ∀ i action j, scheduled i = some (action, j) →
      ObservedStep source action.direction action.peer action.label action.sorts (visited i) (visited j))
    (start : Nat) (active : invariant (visited start)) :
    ∃ tree path, Prunes resolve source (visited start) tree ∧ Follows Tree.observes tree path ∧
      path.Extends (Path.unfold scheduled start) := by
  let Seed := {a : A // invariant a} ⊕ {index : Nat // invariant (visited index)}
  let read : Seed → A
    | .inl state => state.val
    | .inr atTime => visited atTime.val
  let mark (i : Nat) (valid : invariant (visited i)) : Seed := .inr ⟨i, valid⟩
  have validRead (seed : Seed) : invariant (read seed) := by
    cases seed with
    | inl state => exact state.property
    | inr index => exact index.property
  have validNext {i : Nat} (current : invariant (visited i)) (move : Act × Nat)
      (enacted : scheduled i = some move) : invariant (visited move.2) := by
    obtain ⟨_, exposed, step⟩ := validSchedule i move.1 move.2 enacted
    obtain ⟨_, view, ready⟩ := progress _ current
    obtain rfl := functional view exposed
    cases step with
    | choose offered => exact ready _ offered
  let demand (seed : Seed) : Option (Act × Seed) :=
    match seed with
    | .inl _ => none
    | .inr ⟨i, valid⟩ =>
      (scheduled i).pmap (fun act ok => (act.1, mark act.2 ok)) (validNext valid)
  have demand_step {seed : Seed} {action : Act} {next : Seed}
      (marked : demand seed = some (action, next)) :
      ObservedStep source action.direction action.peer action.label action.sorts (read seed) (read next) := by
    cases seed with
    | inl state => cases marked
    | inr index =>
      obtain ⟨⟨move, j⟩, valid, fired, selected⟩ := Option.pmap_eq_some_iff.mp marked
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj selected
      exact validSchedule index.val _ _ fired
  have chosen (seed : Seed) : ∃ head : Head Role Label SortName Seed,
      (∃ original, source (read seed) original ∧ Pruning.Rule resolve (fun a b => a = read b) original head) ∧
      ∀ action next, demand seed = some (action, next) →
        Head.Step action.direction action.peer action.label action.sorts head next := by
    obtain ⟨original, exposed, guarded⟩ := progress (read seed) (validRead seed)
    have defaults : ∀ alt ∈ original.alternatives, ∃ b : Seed, alt.next = read b :=
      fun alt member => ⟨.inl ⟨alt.next, guarded alt member⟩, rfl⟩
    have possible (action : Act) (next : Seed) (fires : demand seed = some (action, next)) :
        Head.Step action.direction action.peer action.label action.sorts original (read next) := by
      obtain ⟨_, observed, move⟩ := demand_step fires
      exact functional observed exposed ▸ move
    obtain ⟨head, pruned, selected⟩ := choose_head_for_schedule resolve read original (demand seed) defaults possible
    exact ⟨head, ⟨original, exposed, pruned⟩, selected⟩
  let heads seed := (chosen seed).choose
  let advance seed := (demand seed).orElse (fun _ => pick_first (heads seed))
  have follows (seed : Seed) : match advance seed with
      | none => Tree.observes (Tree.ofHeads heads seed) .end
      | some (action, next) =>
        ObservedStep Tree.observes action.direction action.peer action.label action.sorts
          (Tree.ofHeads heads seed) (Tree.ofHeads heads next) := by
    have observed : Tree.observes (Tree.ofHeads heads seed) ((heads seed).map (Tree.ofHeads heads)) :=
      Tree.head_ofHeads heads seed
    have fallback := pick_first_correct (heads seed)
    have selected := (chosen seed).choose_spec.2
    cases selectedDemand : demand seed with
    | none =>
      cases defaultStep : pick_first (heads seed) with
      | none =>
        simp only [defaultStep] at fallback
        simpa [advance, selectedDemand, defaultStep, fallback, pick_first, Head.map] using observed
      | some move =>
        obtain ⟨action, next⟩ := move
        simp only [defaultStep] at fallback
        simpa [advance, selectedDemand, defaultStep] using
          (show ObservedStep Tree.observes action.direction action.peer action.label action.sorts
              (Tree.ofHeads heads seed) (Tree.ofHeads heads next) from
            ⟨_, observed, mapped_step fallback (Tree.ofHeads heads)⟩)
    | some move =>
      obtain ⟨action, next⟩ := move
      have actual := selected action next selectedDemand
      simpa [advance, selectedDemand] using
        (show ObservedStep Tree.observes action.direction action.peer action.label action.sorts
            (Tree.ofHeads heads seed) (Tree.ofHeads heads next) from
          ⟨_, observed, mapped_step actual (Tree.ofHeads heads)⟩)
  let initial := mark start active
  have pruned : Prunes resolve source (visited start) (Tree.ofHeads heads initial) :=
    Prunes.of_coalgebra resolve heads (fun a b => a = read b)
      (fun _ seed same => same.symm ▸ (chosen seed).choose_spec.1) (b := initial) rfl
  refine ⟨_, Path.unfold advance initial, pruned, Follows.of_unfold advance (Tree.ofHeads heads) follows initial, ?_⟩
  let tracks i seed := ∃ valid, seed = mark i valid
  apply Path.unfold_extends scheduled advance tracks ?_ (b := initial) ⟨active, rfl⟩
  rintro i _ ⟨current, rfl⟩ action next dispatched
  let good := validNext current (action, next) dispatched
  have demanded : demand (mark i current) = some (action, mark next good) :=
    Option.pmap_eq_some_iff.mpr ⟨(action, next), good, dispatched, rfl⟩
  exact ⟨mark next good, by simp [advance, demanded], good, rfl⟩

end Mpst.Scoped.Local.Async
