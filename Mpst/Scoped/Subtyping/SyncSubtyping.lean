import Mpst.Scoped.Subtyping.HalfSubtyping

namespace Mpst.Scoped.Local

variable {Role Label SortName : Type} {A B C : Type}

/-- The synchronous structural subtyping rule. Outputs may be restricted and
inputs may be extended. Matching branches carry the same payload signature. -/
inductive Head.Sync (related : A → B → Prop) :
    Head Role Label SortName A → Head Role Label SortName B → Prop where
  | end : Sync related .end .end
  | send : Includes related (first :: rest) (other :: more) →
      Sync related (.choice .send peer first rest) (.choice .send peer other more)
  | receive : Includes (fun b a => related a b) (other :: more) (first :: rest) →
      Sync related (.choice .receive peer first rest) (.choice .receive peer other more)

theorem Head.Sync.mono {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    {rel rel' : A → B → Prop} (heads : Head.Sync rel left right)
    (strengthen : ∀ {a b}, rel a b → rel' a b) : Head.Sync rel' left right := by
  cases heads with
  | «end» => exact .end
  | send offers => exact .send (offers.mono strengthen)
  | receive accepts => exact .receive (accepts.mono strengthen)

theorem Head.Half.sync {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    {rel : A → B → Prop} (heads : Head.Half rel left right) : Head.Sync rel left right := by
  cases heads with
  | «end» => exact .end
  | send offers _ => exact .send offers
  | receive accepts => exact .receive accepts

theorem Head.Sync.refl {head : Head Role Label SortName A} {rel : A → A → Prop}
    (successors : ∀ alt ∈ head.alternatives, rel alt.next alt.next) : Head.Sync rel head head :=
  (Head.Half.refl successors).sync

theorem Head.Sync.trans {first : Head Role Label SortName A} {middle : Head Role Label SortName B}
    {last : Head Role Label SortName C} {rel : A → B → Prop} {rel' : B → C → Prop}
    {result : A → C → Prop} (left : Head.Sync rel first middle) (right : Head.Sync rel' middle last)
    (compose : ∀ {a b c}, rel a b → rel' b c → result a c) : Head.Sync result first last := by
  cases left with
  | «end» => cases right; exact .end
  | send offers =>
    cases right with
    | send offers' => exact .send (offers.trans offers' compose)
  | receive accepts =>
    cases right with
    | receive accepts' => exact .receive (accepts'.trans accepts (fun b a => compose a b))

/-- Coinductive synchronous subtyping on observed local types. Taking the
observations as arguments lets the relation compare syntax and finite graphs. -/
def SyncSub (left : Observe Role Label SortName A) (right : Observe Role Label SortName B)
    (a : A) (b : B) : Prop :=
  ∃ first last, left a first ∧ right b last ∧ Head.Sync (SyncSub left right) first last
coinductive_fixpoint monotonicity by
  intro rel rel' more a b related
  obtain ⟨first, last, exposesFirst, exposesLast, heads⟩ := related
  exact ⟨first, last, exposesFirst, exposesLast, heads.mono (fun step => more _ _ step)⟩

theorem SyncSub.heads {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {a : A} {b : B} (related : SyncSub left right a b) :
    ∃ first last, left a first ∧ right b last ∧ Head.Sync (SyncSub left right) first last :=
  SyncSub.eq_1 left right a b ▸ related

theorem HalfSub.sync {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {a : A} {b : B} (related : HalfSub left right a b) : SyncSub left right a b := by
  apply SyncSub.coinduct left right (HalfSub left right) ?_ a b related
  intro first last witness
  obtain ⟨firstHead, lastHead, firstView, lastView, heads⟩ := witness.heads
  exact ⟨firstHead, lastHead, firstView, lastView, heads.sync⟩

theorem SyncSub.trans {left : Observe Role Label SortName A} {middle : Observe Role Label SortName B}
    {right : Observe Role Label SortName C} (functional : middle.Functional) {a : A} {b : B} {c : C}
    (first : SyncSub left middle a b) (second : SyncSub middle right b c) : SyncSub left right a c := by
  apply SyncSub.coinduct left right (fun a c => ∃ b, SyncSub left middle a b ∧ SyncSub middle right b c)
    ?_ a c ⟨b, first, second⟩
  rintro _ _ ⟨_, first, second⟩
  obtain ⟨firstHead, mid, firstView, midView, leftHeads⟩ := first.heads
  obtain ⟨mid', lastHead, midView', lastView, rightHeads⟩ := second.heads
  obtain rfl := functional midView midView'
  exact ⟨firstHead, lastHead, firstView, lastView, leftHeads.trans rightHeads (fun x y => ⟨_, x, y⟩)⟩

theorem SyncSub.refl {observe : Observe Role Label SortName A} {invariant : A → Prop}
    (progress : ∀ a, invariant a →
      ∃ head, observe a head ∧ ∀ alt ∈ head.alternatives, invariant alt.next)
    {a : A} (valid : invariant a) : SyncSub observe observe a a :=
  (HalfSub.refl progress valid).sync

/-- A send offered by the subtype is offered by the supertype, with related
continuations. -/
theorem SyncSub.send {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    (functional : left.Functional) {a : A} {b : B} {next : A}
    {peer : Role} {label : Label} {sorts : List SortName}
    (typed : SyncSub left right a b) (move : ObservedStep left .send peer label sorts a next) :
    ∃ after, ObservedStep right .send peer label sorts b after ∧ SyncSub left right next after := by
  obtain ⟨_, _, leftView, rightView, heads⟩ := typed.heads
  obtain ⟨_, actionView, action⟩ := move
  obtain rfl := functional actionView leftView
  cases action with
  | choose present =>
    cases heads with
    | send offers =>
      obtain ⟨⟨otherLabel, otherSorts, after⟩, offered, rfl, rfl, residual⟩ := offers _ present
      exact ⟨after, ⟨_, rightView, .choose offered⟩, residual⟩

/-- A receive accepted by the supertype is accepted by the subtype, with
related continuations. -/
theorem SyncSub.receive {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    (functional : right.Functional) {a : A} {b : B} {next : B}
    {peer : Role} {label : Label} {sorts : List SortName}
    (typed : SyncSub left right a b) (move : ObservedStep right .receive peer label sorts b next) :
    ∃ after, ObservedStep left .receive peer label sorts a after ∧ SyncSub left right after next := by
  obtain ⟨_, _, leftView, rightView, heads⟩ := typed.heads
  obtain ⟨_, actionView, action⟩ := move
  obtain rfl := functional actionView rightView
  cases action with
  | choose present =>
    cases heads with
    | receive accepts =>
      obtain ⟨⟨otherLabel, otherSorts, after⟩, offered, rfl, rfl, residual⟩ := accepts _ present
      exact ⟨after, ⟨_, leftView, .choose offered⟩, residual⟩

/-- Synchronous subtyping on closed scoped local types. -/
abbrev SyncSubtype (left right : Local Role Label SortName 0) : Prop :=
  SyncSub observes observes left right

/-- The transition relation agrees with the actions of observed heads. -/
abbrev Observe.StepIff (observe : Observe Role Label SortName A)
    (transition : Direction → Role → Label → List SortName → A → A → Prop) : Prop :=
  ∀ {direction peer label sorts before after},
    ObservedStep observe direction peer label sorts before after ↔ transition direction peer label sorts before after

theorem Observe.StepIff.single_guard {n : Nat} {observe : Observe (Fin n) Label SortName A}
    {transition : Async.EndpointTransition n Label SortName A}
    (steps : observe.StepIff transition) (functional : observe.Functional) :
    transition.SingleGuard :=
  fun first second => (steps.mpr first).direction_peer functional (steps.mpr second)

/-- Every reachable observed head has unique labels, including along
continuations of extra input branches. -/
def Observe.Unambiguous (observe : Observe Role Label SortName A) (state : A) : Prop :=
  (∀ head, observe state head → (head.alternatives.map Alternative.label).Nodup) ∧
    ∀ dir peer label sorts next, ObservedStep observe dir peer label sorts state next → observe.Unambiguous next
coinductive_fixpoint monotonicity by
  intro first second preserves state valid
  exact ⟨valid.1, fun _ _ _ _ next step => preserves _ (valid.2 _ _ _ _ next step)⟩

theorem Observe.Unambiguous.labels {observe : Observe Role Label SortName A} {state : A}
    (valid : observe.Unambiguous state) {head} (seen : observe state head) :
    (head.alternatives.map Alternative.label).Nodup :=
  (Observe.Unambiguous.eq_1 observe state ▸ valid).1 head seen

theorem Observe.Unambiguous.step {observe : Observe Role Label SortName A} {state next : A}
    {direction : Direction} {peer : Role} {label : Label} {sorts : List SortName}
    (valid : observe.Unambiguous state) (move : ObservedStep observe direction peer label sorts state next) :
    observe.Unambiguous next :=
  (Observe.Unambiguous.eq_1 observe state ▸ valid).2 _ _ _ _ _ move

theorem Observe.Unambiguous.step_unique {observe : Observe Role Label SortName A} (functional : observe.Functional)
    {state first second : A} {direction : Direction} {peer : Role} {label : Label} {sorts : List SortName}
    (valid : observe.Unambiguous state) (left : ObservedStep observe direction peer label sorts state first)
    (right : ObservedStep observe direction peer label sorts state second) : first = second := by
  obtain ⟨_, observed, action⟩ := left
  obtain ⟨_, other, next⟩ := right
  obtain rfl := functional other observed
  exact action.deterministic (valid.labels observed) next

/-- A validated unfolding has a head in every reachable control, with
unique labels at each head. -/
def Observe.Validated (observe : Observe Role Label SortName A) (initial : A) : Prop :=
  ∃ invariant : A → Prop, invariant initial ∧
    ∀ state, invariant state →
      ∃ head, observe state head ∧ (head.alternatives.map Alternative.label).Nodup ∧
        ∀ alt ∈ head.alternatives, invariant alt.next

theorem Observe.Validated.unambiguous {observe : Observe Role Label SortName A} (functional : observe.Functional)
    {state : A} (validated : observe.Validated state) : observe.Unambiguous state := by
  obtain ⟨invariant, initial, progress⟩ := validated
  apply Observe.Unambiguous.coinduct observe invariant ?_ state initial
  intro state holds
  obtain ⟨_, seen, labels, next⟩ := progress state holds
  refine ⟨fun _ other => functional seen other ▸ labels, ?_⟩
  rintro _ _ _ _ _ ⟨_, other, step⟩
  obtain rfl := functional other seen
  cases step with
  | choose present => exact next _ present

section ScopedTypes

local notation "L" => Local Role Label SortName 0

theorem SyncSubtype.send {left right after : L} {peer : Role} {label : Label}
    {sorts : List SortName} (related : SyncSubtype left right)
    (sent : Step .send peer label sorts left after) :
    ∃ next, Step .send peer label sorts right next ∧ SyncSubtype after next := by
  obtain ⟨_, moved, residual⟩ := SyncSub.send observes_functional related (observes_step_iff.mpr sent)
  exact ⟨_, observes_step_iff.mp moved, residual⟩

theorem SyncSubtype.receive {left right after : L} {peer : Role} {label : Label}
    {sorts : List SortName} (related : SyncSubtype left right)
    (received : Step .receive peer label sorts right after) :
    ∃ next, Step .receive peer label sorts left next ∧ SyncSubtype next after := by
  obtain ⟨_, moved, residual⟩ :=
    SyncSub.receive observes_functional related (observes_step_iff.mpr received)
  exact ⟨_, observes_step_iff.mp moved, residual⟩

abbrev Ready (type : L) (direction : Direction) (peer : Role) : Prop :=
  ∃ label sorts after, Step direction peer label sorts type after

private theorem Head.Sync.right_ready {left : Head Role Label SortName L}
    {right : Head Role Label SortName L} {rel : L → L → Prop} {dir : Direction}
    {peer : Role} {label : Label} {sorts : List SortName} {after : L}
    (related : Head.Sync rel left right) (moved : Head.Step dir peer label sorts left after) :
    ∃ l s next, Head.Step dir peer l s right next := by
  cases related with
  | «end» => cases moved
  | send _ | receive _ =>
    cases moved
    exact ⟨_, _, _, .choose List.mem_cons_self⟩

private theorem Head.Sync.left_ready {left : Head Role Label SortName L}
    {right : Head Role Label SortName L} {rel : L → L → Prop} {dir : Direction}
    {peer : Role} {label : Label} {sorts : List SortName} {after : L}
    (related : Head.Sync rel left right) (moved : Head.Step dir peer label sorts right after) :
    ∃ l s next, Head.Step dir peer l s left next := by
  cases related with
  | «end» => cases moved
  | send _ | receive _ =>
    cases moved
    exact ⟨_, _, _, .choose List.mem_cons_self⟩

theorem SyncSubtype.ready_iff {left right : L} {dir : Direction} {peer : Role}
    (related : SyncSubtype left right) : Ready left dir peer ↔ Ready right dir peer := by
  obtain ⟨_, _, leftView, rightView, heads⟩ := SyncSub.heads related
  constructor
  · rintro ⟨_, _, _, move⟩
    obtain ⟨_, observed, action⟩ := observes_step_iff.mpr move
    obtain rfl := observes_functional observed leftView
    obtain ⟨_, _, _, next⟩ := heads.right_ready action
    exact ⟨_, _, _, observes_step_iff.mp ⟨_, rightView, next⟩⟩
  · rintro ⟨_, _, _, move⟩
    obtain ⟨_, observed, action⟩ := observes_step_iff.mpr move
    obtain rfl := observes_functional observed rightView
    obtain ⟨_, _, _, next⟩ := heads.left_ready action
    exact ⟨_, _, _, observes_step_iff.mp ⟨_, leftView, next⟩⟩

theorem SyncSubtype.exposes_end {left right : L} (related : SyncSubtype left right)
    (done : Exposes right .end) : Exposes left .end := by
  obtain ⟨_, _, leftView, rightView, heads⟩ := SyncSub.heads related
  have observed : observes right .end := ⟨_, done, rfl⟩
  obtain rfl := observes_functional observed rightView
  cases heads
  obtain ⟨head, exposed, shape⟩ := leftView
  cases head <;> simp [headView] at shape
  exact exposed

/-- Every reachable local head has unique labels. This invariant concerns
all continuations, including extra input branches. -/
def Unambiguous (type : L) : Prop :=
  (∀ head, observes type head → (head.alternatives.map Alternative.label).Nodup) ∧
    ∀ dir peer label sorts next, Step dir peer label sorts type next → Unambiguous next
coinductive_fixpoint monotonicity by
  intro first second preserves type hypothesis
  exact ⟨hypothesis.1, fun _ _ _ _ next step => preserves _ (hypothesis.2 _ _ _ _ next step)⟩

theorem Unambiguous.step {type next : L} {dir : Direction} {peer : Role}
    {label : Label} {sorts : List SortName} (valid : Unambiguous type)
    (move : Step dir peer label sorts type next) : Unambiguous next :=
  (Unambiguous.eq_1 type ▸ valid).2 _ _ _ _ _ move

theorem Unambiguous.step_unique {type first second : L} {dir : Direction} {peer : Role}
    {label : Label} {sorts : List SortName} (valid : Unambiguous type)
    (left : Step dir peer label sorts type first) (right : Step dir peer label sorts type second) :
    first = second := by
  obtain ⟨_, observed, action⟩ := observes_step_iff.mpr left
  obtain ⟨_, other, next⟩ := observes_step_iff.mpr right
  obtain rfl := observes_functional other observed
  exact action.deterministic ((Unambiguous.eq_1 type ▸ valid).1 _ observed) next

/-- The scoped uniqueness invariant also holds on its observed transitions. -/
theorem Unambiguous.observed {type : L} (initial : Unambiguous type) : Observe.Unambiguous observes type := by
  apply Observe.Unambiguous.coinduct observes Unambiguous ?_ type initial
  intro source valid
  refine ⟨(Unambiguous.eq_1 source ▸ valid).1, ?_⟩
  intro _ _ _ _ _ action
  exact valid.step (observes_step_iff.mp action)


end ScopedTypes

end Mpst.Scoped.Local
