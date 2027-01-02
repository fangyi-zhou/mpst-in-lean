import Mpst.Scoped.Async.Subtyping.Definition

namespace Mpst.Scoped.Local

variable {Role Label SortName A B C D : Type}

/-- Translating states preserves and reflects their observed head after
translating the head's successors. The translation may identify states. -/
def Observe.Translates (source : Observe Role Label SortName A)
    (target : Observe Role Label SortName B) (translate : A → B) : Prop :=
  ∀ a head, target (translate a) head ↔ ∃ original, source a original ∧ original.map translate = head

theorem Observe.Translates.observe {source : Observe Role Label SortName A} {target : Observe Role Label SortName B}
    {translate : A → B} (translation : source.Translates target translate) {a head}
    (seen : source a head) : target (translate a) (head.map translate) :=
  (translation _ _).mpr ⟨head, seen, rfl⟩

theorem Head.Step.map {translate : A → B} {head : Head Role Label SortName A}
    {direction peer label sorts next} (step : head.Step direction peer label sorts next) :
    (head.map translate).Step direction peer label sorts (translate next) := by
  cases step with
  | choose member => exact .choose (List.mem_map_of_mem member)

theorem Head.Step.before_map {translate : A → B} {head : Head Role Label SortName A}
    {direction peer label sorts next} (step : (head.map translate).Step direction peer label sorts next) :
    ∃ original, head.Step direction peer label sorts original ∧ translate original = next := by
  cases head with
  | «end» => cases step
  | choice side other first rest =>
    cases step with
    | choose member =>
      obtain ⟨⟨label, sorts, next⟩, found, mapped⟩ := List.mem_map.mp
        (show _ ∈ (first :: rest).map (Alternative.map translate) from member)
      obtain ⟨rfl, rfl, same⟩ := Alternative.mk.inj mapped
      exact ⟨next, .choose found, same⟩

theorem Observe.Translates.step {source : Observe Role Label SortName A} {target : Observe Role Label SortName B}
    {translate : A → B} (translation : source.Translates target translate) {direction peer label sorts before after}
    (moved : ObservedStep source direction peer label sorts before after) :
    ObservedStep target direction peer label sorts (translate before) (translate after) := by
  obtain ⟨_, seen, chosen⟩ := moved
  exact ⟨_, translation.observe seen, chosen.map⟩

theorem Observe.Translates.step_before {source : Observe Role Label SortName A} {target : Observe Role Label SortName B}
    {translate : A → B} (translation : source.Translates target translate) {direction peer label sorts before after}
    (moved : ObservedStep target direction peer label sorts (translate before) after) :
    ∃ original, ObservedStep source direction peer label sorts before original ∧ translate original = after := by
  obtain ⟨head, seen, chosen⟩ := moved
  obtain ⟨_, original, rfl⟩ := (translation before head).mp seen
  obtain ⟨_, lifted, rfl⟩ := chosen.before_map
  exact ⟨_, ⟨_, original, lifted⟩, rfl⟩

namespace Async

private theorem Pruning.Menu.before_map {translate : A → B} {related : B → C → Prop}
    {source : List (Alternative Label SortName A)} {target : List (Alternative Label SortName C)}
    (menu : Menu related (source.map (Alternative.map translate)) target) :
    Menu (fun a b => related (translate a) b) source target := by
  induction source generalizing target with
  | nil => cases menu; exact .nil
  | cons first rest ih =>
    cases first
    cases menu with
    | cons label sorts next tail => exact .cons label sorts next (ih tail)

private theorem Pruning.Rule.before_map {translate : A → B} {related : B → C → Prop}
    {direction} {source : Head Role Label SortName A} {target : Head Role Label SortName C}
    (rule : Rule direction related (source.map translate) target) :
    Rule direction (fun a b => related (translate a) b) source target := by
  cases source with
  | «end» => cases rule; exact .end
  | choice direction peer first rest =>
    cases rule with
    | retain other menu => exact .retain other (Menu.before_map (source := first :: rest) menu)
    | select covered =>
      apply Rule.select
      have unmap := Includes.unmap id translate (left := [_]) (right := first :: rest)
        (by simpa only [List.map_cons, List.map_nil, Alternative.map_id, id_eq] using covered)
      exact unmap

theorem Prunes.before_translation {source : Observe Role Label SortName A} {target : Observe Role Label SortName B}
    {translate : A → B} (translation : source.Translates target translate) {resolve state tree}
    (pruned : Prunes resolve target (translate state) tree) : Prunes resolve source state tree := by
  apply Prunes.coinduct resolve source (fun a b => Prunes resolve target (translate a) b) ?_ state tree pruned
  intro before retained pruning
  obtain ⟨head, seen, rule⟩ := pruning.heads
  obtain ⟨original, visible, rfl⟩ := (translation before head).mp seen
  exact ⟨original, visible, rule.before_map⟩

/-- Translations of either observer preserve asynchronous subtyping. -/
theorem AsyncSubBy.translate {refines : Path (Action Role Label SortName) → Path (Action Role Label SortName) → Prop}
    {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {leftTarget : Observe Role Label SortName C} {rightTarget : Observe Role Label SortName D}
    {f : A → C} {g : B → D} (mapsLeft : left.Translates leftTarget f) (mapsRight : right.Translates rightTarget g)
    {a b} (related : AsyncSubBy refines left right a b) : AsyncSubBy refines leftTarget rightTarget (f a) (g b) :=
  fun first out last in_ => related first (out.before_translation mapsLeft) last (in_.before_translation mapsRight)

theorem AsyncSub.translate {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {leftTarget : Observe Role Label SortName C} {rightTarget : Observe Role Label SortName D}
    {f : A → C} {g : B → D} (mapsLeft : left.Translates leftTarget f) (mapsRight : right.Translates rightTarget g)
    {a b} (related : AsyncSub left right a b) : AsyncSub leftTarget rightTarget (f a) (g b) :=
  AsyncSubBy.translate mapsLeft mapsRight related

end Async
end Mpst.Scoped.Local
