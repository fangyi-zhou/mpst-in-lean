import Mpst.Scoped.Syntax.LocalHead

namespace Mpst.Scoped.Local

variable {Role Label SortName : Type}
variable {A B C D : Type}

structure Alternative (Label SortName State : Type) where
  label : Label
  sorts : List SortName
  next : State
  deriving DecidableEq, Repr

/-- A visible state of a directed local type. Recursion lives in the successors. -/
inductive Head (Role Label SortName State : Type) where
  | end
  | choice (direction : Direction) (peer : Role) (first : Alternative Label SortName State)
      (rest : List (Alternative Label SortName State))
  deriving DecidableEq, Repr

def Head.alternatives : Head Role Label SortName A → List (Alternative Label SortName A)
  | .end => []
  | .choice _ _ first rest => first :: rest

def Alternative.map (f : A → B) (alt : Alternative Label SortName A) : Alternative Label SortName B :=
  ⟨alt.label, alt.sorts, f alt.next⟩

@[simp] theorem Alternative.map_id :
    Alternative.map (Label := Label) (SortName := SortName) (id : A → A) = id := by
  funext alternative
  cases alternative
  rfl

def Head.map (f : A → B) : Head Role Label SortName A → Head Role Label SortName B
  | .end => .end
  | .choice direction peer first rest => .choice direction peer (first.map f) (rest.map (Alternative.map f))

@[simp] theorem Head.alternatives_map (head : Head Role Label SortName A) (mapState : A → B) :
    (head.map mapState).alternatives = head.alternatives.map (Alternative.map mapState) := by
  cases head <;> rfl

@[simp] theorem Head.map_labels (head : Head Role Label SortName A) (mapState : A → B) :
    (head.map mapState).alternatives.map Alternative.label = head.alternatives.map Alternative.label := by
  simp [List.map_map, Function.comp_def, Alternative.map]

theorem Alternative.eq_of_label {alts : List (Alternative Label SortName A)} {a b : Alternative Label SortName A}
    (nodup : (alts.map Alternative.label).Nodup) (ha : a ∈ alts) (hb : b ∈ alts) (same : a.label = b.label) :
    a = b := by
  induction alts with
  | nil => cases ha
  | cons alt rest ih =>
    obtain ⟨absent, unique⟩ := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp ha with rfl | tailA
    · rcases List.mem_cons.mp hb with rfl | tailB
      · rfl
      · exact (absent (same.symm ▸ List.mem_map_of_mem tailB)).elim
    · rcases List.mem_cons.mp hb with rfl | tailB
      · exact (absent (same ▸ List.mem_map_of_mem tailA)).elim
      · exact ih unique tailA tailB

/-- Every alternative on the left has a match on the right with the same
label and payload signature. Continuations are compared by the given relation. -/
def Includes (related : A → B → Prop) (left : List (Alternative Label SortName A))
    (right : List (Alternative Label SortName B)) : Prop :=
  ∀ alt ∈ left, ∃ other ∈ right, alt.label = other.label ∧ alt.sorts = other.sorts ∧ related alt.next other.next

theorem Includes.mono {left : List (Alternative Label SortName A)} {right : List (Alternative Label SortName B)}
    {rel rel' : A → B → Prop} (covered : Includes rel left right)
    (more : ∀ {a b}, rel a b → rel' a b) : Includes rel' left right := by
  intro alt belongs
  obtain ⟨other, present, label, sorts, next⟩ := covered alt belongs
  exact ⟨other, present, label, sorts, more next⟩

theorem Includes.refl {alts : List (Alternative Label SortName A)} {rel : A → A → Prop}
    (successors : ∀ alt ∈ alts, rel alt.next alt.next) : Includes rel alts alts :=
  fun alt belongs => ⟨alt, belongs, rfl, rfl, successors alt belongs⟩

theorem Includes.trans {first : List (Alternative Label SortName A)}
    {middle : List (Alternative Label SortName B)} {last : List (Alternative Label SortName C)}
    {rel : A → B → Prop} {rel' : B → C → Prop} {result : A → C → Prop}
    (left : Includes rel first middle) (right : Includes rel' middle last)
    (compose : ∀ {a b c}, rel a b → rel' b c → result a c) : Includes result first last := by
  intro alt belongs
  obtain ⟨other, present, label, sorts, next⟩ := left alt belongs
  obtain ⟨final, found, label', sorts', next'⟩ := right other present
  exact ⟨final, found, label.trans label', sorts.trans sorts', compose next next'⟩

theorem Includes.map {left : List (Alternative Label SortName A)} {right : List (Alternative Label SortName B)}
    {rel : A → B → Prop} {mapped : C → D → Prop} (covered : Includes rel left right)
    (f : A → C) (g : B → D) (lift : ∀ {a b}, rel a b → mapped (f a) (g b)) :
    Includes mapped (left.map (Alternative.map f)) (right.map (Alternative.map g)) := by
  intro alt present
  obtain ⟨source, offered, rfl⟩ := List.mem_map.mp present
  obtain ⟨matched, found, label, sorts, next⟩ := covered source offered
  exact ⟨matched.map g, List.mem_map_of_mem found, label, sorts, lift next⟩

theorem Includes.unmap {left : List (Alternative Label SortName A)} {right : List (Alternative Label SortName B)}
    {rel : C → D → Prop} (f : A → C) (g : B → D)
    (covered : Includes rel (left.map (Alternative.map f)) (right.map (Alternative.map g))) :
    Includes (fun a b => rel (f a) (g b)) left right := by
  intro alt present
  obtain ⟨matched, found, label, sorts, next⟩ := covered (alt.map f) (List.mem_map_of_mem present)
  obtain ⟨original, belongs, rfl⟩ := List.mem_map.mp found
  exact ⟨original, belongs, label, sorts, next⟩

/-- The head constraints of half subtyping. An implementation offers the
same outputs and accepts at least the inputs of its specification. -/
inductive Head.Half (related : A → B → Prop) :
    Head Role Label SortName A → Head Role Label SortName B → Prop where
  | end : Half related .end .end
  | send :
      Includes related (first :: rest) (other :: more) →
      Includes (fun b a => related a b) (other :: more) (first :: rest) →
      Half related (.choice .send peer first rest) (.choice .send peer other more)
  | receive :
      Includes (fun b a => related a b) (other :: more) (first :: rest) →
      Half related (.choice .receive peer first rest) (.choice .receive peer other more)

theorem Head.Half.mono {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    {rel rel' : A → B → Prop} (heads : Head.Half rel left right)
    (more : ∀ {a b}, rel a b → rel' a b) : Head.Half rel' left right := by
  cases heads with
  | «end» => exact .end
  | send forth back => exact .send (forth.mono more) (back.mono more)
  | receive back => exact .receive (back.mono more)

theorem Head.Half.covers_alternatives {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    {related : A → B → Prop} (heads : Head.Half related left right) :
    Includes (fun b a => related a b) right.alternatives left.alternatives := by
  cases heads with
  | «end» => exact fun _ impossible => (List.not_mem_nil impossible).elim
  | send _ covered | receive covered => exact covered

theorem Head.Half.with_target_invariant {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    {related : A → B → Prop} {valid : B → Prop} (heads : Head.Half related left right)
    (targets : ∀ alt ∈ right.alternatives, valid alt.next) :
    Head.Half (fun a b => valid b ∧ related a b) left right := by
  have back := heads.covers_alternatives
  have strengthened : Includes (fun b a => valid b ∧ related a b) right.alternatives left.alternatives := by
    intro alt offered
    obtain ⟨matched, present, label, sorts, next⟩ := back alt offered
    exact ⟨matched, present, label, sorts, targets alt offered, next⟩
  cases heads with
  | «end» => exact .end
  | send offered _ =>
    refine .send ?_ strengthened
    intro alt present
    obtain ⟨matched, found, label, sorts, next⟩ := offered alt present
    exact ⟨matched, found, label, sorts, targets matched found, next⟩
  | receive _ => exact .receive strengthened

theorem Head.Half.refl {head : Head Role Label SortName A} {rel : A → A → Prop}
    (successors : ∀ alt ∈ head.alternatives, rel alt.next alt.next) : Head.Half rel head head := by
  cases head with
  | «end» => exact .end
  | choice direction peer first rest =>
    cases direction
    · exact .send (Includes.refl successors) (Includes.refl successors)
    · exact .receive (Includes.refl successors)

@[simp] theorem Head.map_id (head : Head Role Label SortName A) : head.map id = head := by
  cases head <;> simp [Head.map]

theorem Head.Half.map {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    {rel : A → B → Prop} {mapped : C → D → Prop} (related : Head.Half rel left right)
    (f : A → C) (g : B → D) (lift : ∀ {a b}, rel a b → mapped (f a) (g b)) :
    Head.Half mapped (left.map f) (right.map g) := by
  cases related with
  | «end» => exact .end
  | send outputs inputs => exact .send (outputs.map f g lift) (inputs.map g f (fun h => lift h))
  | receive inputs => exact .receive (inputs.map g f (fun h => lift h))

theorem Head.Half.map_left {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    {rel : A → B → Prop} {mapped : C → B → Prop} (related : Head.Half rel left right)
    (f : A → C) (lift : ∀ {a b}, rel a b → mapped (f a) b) :
    Head.Half mapped (left.map f) right := by
  simpa only [Head.map_id] using related.map f id lift

theorem Head.Half.map_right {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    {rel : A → B → Prop} {mapped : A → C → Prop} (related : Head.Half rel left right)
    (f : B → C) (lift : ∀ {a b}, rel a b → mapped a (f b)) :
    Head.Half mapped left (right.map f) := by
  simpa only [Head.map_id] using related.map id f lift

theorem Head.Half.unmap {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    {rel : C → D → Prop} (f : A → C) (g : B → D) (related : Head.Half rel (left.map f) (right.map g)) :
    Head.Half (fun a b => rel (f a) (g b)) left right := by
  cases left with
  | «end» =>
    cases right with
    | «end» => exact .end
    | choice => cases related
  | choice direction peer first rest =>
    cases right with
    | «end» => cases related
    | choice direction' peer' other more =>
      cases direction <;> cases direction' <;> cases related
      · rename_i outputs inputs
        exact .send (Includes.unmap f g outputs) (Includes.unmap g f (rel := fun d c => rel c d) inputs)
      · rename_i inputs
        exact .receive (Includes.unmap g f (rel := fun d c => rel c d) inputs)

theorem Head.Half.unmap_left {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    {rel : C → B → Prop} (f : A → C) (related : Head.Half rel (left.map f) right) :
    Head.Half (fun a b => rel (f a) b) left right :=
  Head.Half.unmap f (id : B → B) (by simpa only [Head.map_id] using related)

theorem Head.Half.unmap_right {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    {rel : A → C → Prop} (f : B → C) (related : Head.Half rel left (right.map f)) :
    Head.Half (fun a b => rel a (f b)) left right :=
  Head.Half.unmap (id : A → A) f (by simpa only [Head.map_id] using related)

theorem Head.Half.trans {first : Head Role Label SortName A} {middle : Head Role Label SortName B}
    {last : Head Role Label SortName C} {rel : A → B → Prop} {rel' : B → C → Prop}
    {result : A → C → Prop} (left : Head.Half rel first middle) (right : Head.Half rel' middle last)
    (compose : ∀ {a b c}, rel a b → rel' b c → result a c) :
    Head.Half result first last := by
  cases left with
  | «end» => cases right; exact .end
  | send forth back =>
    cases right with
    | send forth' back' => exact .send (forth.trans forth' compose) (back'.trans back (fun a b => compose b a))
  | receive back =>
    cases right with
    | receive back' => exact .receive (back'.trans back (fun a b => compose b a))

/-- Mutual menu coverage permits both directions to use the same continuation
relation. Unique labels ensure that a reverse input match uses the original
alternative. -/
theorem Head.Half.reverse_with {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    {related : A → B → Prop} {reverse : B → A → Prop}
    (first : Head.Half related left right) (second : Head.Half reverse right left)
    (unique : (left.alternatives.map Alternative.label).Nodup) :
    Head.Half (fun b a => related a b) right left := by
  cases first with
  | «end» => exact .end
  | send outputs inputs => exact .send inputs outputs
  | receive inputs =>
    cases second with
    | receive covers =>
      apply Head.Half.receive
      intro alt offered
      obtain ⟨other, present, label, sorts, _⟩ := covers alt offered
      obtain ⟨returned, seen, label', _, related⟩ := inputs other present
      have same := Alternative.eq_of_label unique offered seen (label.trans label')
      exact ⟨other, present, label, sorts, same ▸ related⟩

abbrev Observe (Role Label SortName State : Type) := State → Head Role Label SortName State → Prop

/-- Half subtyping can compare two presentations of local behavior, such as
scoped recursive syntax and the finite graph that exposes its heads. -/
def HalfSub (left : Observe Role Label SortName A) (right : Observe Role Label SortName B) (a : A) (b : B) : Prop :=
  ∃ first last, left a first ∧ right b last ∧ Head.Half (HalfSub left right) first last
coinductive_fixpoint monotonicity by
  intro rel rel' more a b related
  obtain ⟨first, last, exposedFirst, exposedLast, heads⟩ := related
  exact ⟨first, last, exposedFirst, exposedLast, heads.mono (fun proof => more _ _ proof)⟩

theorem HalfSub.heads {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {a : A} {b : B} (related : HalfSub left right a b) :
    ∃ first last, left a first ∧ right b last ∧ Head.Half (HalfSub left right) first last :=
  HalfSub.eq_1 left right a b ▸ related

theorem HalfSub.of_heads {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {a : A} {b : B} {first : Head Role Label SortName A} {last : Head Role Label SortName B}
    (exposedFirst : left a first) (exposedLast : right b last)
    (heads : Head.Half (HalfSub left right) first last) : HalfSub left right a b :=
  (HalfSub.eq_1 left right a b).symm ▸ ⟨first, last, exposedFirst, exposedLast, heads⟩

def Observe.Functional (observe : Observe Role Label SortName A) : Prop :=
  ∀ ⦃a first last⦄, observe a first → observe a last → first = last

theorem HalfSub.refl {observe : Observe Role Label SortName A} {invariant : A → Prop}
    (progress : ∀ a, invariant a →
      ∃ head, observe a head ∧ ∀ alt ∈ head.alternatives, invariant alt.next)
    {a : A} (valid : invariant a) : HalfSub observe observe a a := by
  apply HalfSub.coinduct observe observe (fun a b => a = b ∧ invariant a) ?_ a a ⟨rfl, valid⟩
  intro first last witness
  obtain ⟨rfl, valid⟩ := witness
  obtain ⟨head, observed, successors⟩ := progress first valid
  exact ⟨head, head, observed, observed, Head.Half.refl (fun alt member => ⟨rfl, successors alt member⟩)⟩

theorem HalfSub.trans {left : Observe Role Label SortName A} {middle : Observe Role Label SortName B}
    {right : Observe Role Label SortName C} (functional : middle.Functional) {a : A} {b : B} {c : C}
    (first : HalfSub left middle a b) (second : HalfSub middle right b c) : HalfSub left right a c := by
  apply HalfSub.coinduct left right (fun a c => ∃ b, HalfSub left middle a b ∧ HalfSub middle right b c)
    ?_ a c ⟨b, first, second⟩
  rintro _ _ ⟨_, first, second⟩
  obtain ⟨start, mid, observesStart, observesMid, leftHeads⟩ := first.heads
  obtain ⟨mid', finish, observesMid', observesFinish, rightHeads⟩ := second.heads
  obtain rfl := functional observesMid observesMid'
  exact ⟨start, finish, observesStart, observesFinish, leftHeads.trans rightHeads (fun x y => ⟨_, x, y⟩)⟩

/-- A bisimulation relates the same subsequent states in both directions,
with matching labels, payloads, peers, and terminating heads. -/
def Bisimilar (left : Observe Role Label SortName A) (right : Observe Role Label SortName B) (a : A) (b : B) : Prop :=
  ∃ related : A → B → Prop, related a b ∧
    ∀ {a b}, related a b → ∃ first last, left a first ∧ right b last ∧
      Head.Half related first last ∧ Head.Half (fun b a => related a b) last first

theorem Bisimilar.symm {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {a : A} {b : B} (proof : Bisimilar left right a b) : Bisimilar right left b a := by
  obtain ⟨related, source, observes⟩ := proof
  refine ⟨fun b a => related a b, source, ?_⟩
  intro _ _ same
  obtain ⟨first, last, visibleFirst, visibleLast, forward, backward⟩ := observes same
  exact ⟨last, first, visibleLast, visibleFirst, backward, forward⟩

theorem Bisimilar.trans {left : Observe Role Label SortName A} {middle : Observe Role Label SortName B}
    {right : Observe Role Label SortName C} (functional : middle.Functional) {a : A} {b : B} {c : C}
    (first : Bisimilar left middle a b) (second : Bisimilar middle right b c) : Bisimilar left right a c := by
  obtain ⟨relFirst, rootFirst, stepsFirst⟩ := first
  obtain ⟨relLast, rootLast, stepsLast⟩ := second
  refine ⟨fun a c => ∃ b, relFirst a b ∧ relLast b c, ⟨b, rootFirst, rootLast⟩, ?_⟩
  rintro _ _ ⟨_, sameFirst, sameLast⟩
  obtain ⟨first, mid, leftVisible, midVisible, forth, back⟩ := stepsFirst sameFirst
  obtain ⟨other, last, otherVisible, rightVisible, forth', back'⟩ := stepsLast sameLast
  obtain rfl := functional midVisible otherVisible
  exact ⟨first, last, leftVisible, rightVisible,
    forth.trans forth' (fun x y => ⟨_, x, y⟩), back'.trans back (fun y x => ⟨_, x, y⟩)⟩

theorem Bisimilar.half {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {a : A} {b : B} (proof : Bisimilar left right a b) : HalfSub left right a b := by
  obtain ⟨related, root, heads⟩ := proof
  exact HalfSub.coinduct left right related (fun _ _ same => by
    obtain ⟨first, last, exposedFirst, exposedLast, forward, _⟩ := heads same
    exact ⟨first, last, exposedFirst, exposedLast, forward⟩) a b root

inductive Head.Step (direction : Direction) (peer : Role) (label : Label) (sorts : List SortName) :
    Head Role Label SortName A → A → Prop where
  | choose : ⟨label, sorts, next⟩ ∈ first :: rest → Step direction peer label sorts (.choice direction peer first rest) next

theorem Head.Step.deterministic {head : Head Role Label SortName A} {dir : Direction} {peer : Role}
    {label : Label} {sorts : List SortName} {first second : A}
    (unique : (head.alternatives.map Alternative.label).Nodup)
    (left : Head.Step dir peer label sorts head first) (right : Head.Step dir peer label sorts head second) :
    first = second := by
  cases left with
  | choose a =>
    cases right with
    | choose b => exact congrArg Alternative.next (Alternative.eq_of_label unique a b rfl)

theorem Head.Half.step_action {left : Head Role Label SortName A} {related : A → B → Prop}
    {direction d : Direction} {peer p : Role} {label : Label} {sorts : List SortName} {after : A}
    {first : Alternative Label SortName B} {rest : List (Alternative Label SortName B)}
    (heads : Head.Half related left (.choice direction peer first rest))
    (move : Head.Step d p label sorts left after) : d = direction ∧ p = peer := by
  cases heads with
  | send _ _ | receive _ => cases move; exact ⟨rfl, rfl⟩

theorem Head.Half.cover_step {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    {rel : A → B → Prop} {dir : Direction} {peer : Role} {label : Label} {sorts : List SortName}
    {next : B} (heads : Head.Half rel left right) (move : Head.Step dir peer label sorts right next) :
    ∃ after, Head.Step dir peer label sorts left after ∧ rel after next := by
  have matched {left right} (back : Includes (fun b a => rel a b) right left)
      (present : (⟨label, sorts, next⟩ : Alternative Label SortName B) ∈ right) :
      ∃ after, (⟨label, sorts, after⟩ : Alternative Label SortName A) ∈ left ∧ rel after next := by
    obtain ⟨⟨_, _, after⟩, member, labelEq, sortsEq, cont⟩ := back _ present
    cases labelEq
    cases sortsEq
    exact ⟨after, member, cont⟩
  cases heads with
  | «end» => cases move
  | send _ back | receive back =>
    cases move with
    | choose present =>
      obtain ⟨after, member, cont⟩ := matched back present
      exact ⟨after, .choose member, cont⟩

theorem Head.Half.reflect_send {left : Head Role Label SortName A} {right : Head Role Label SortName B}
    {rel : A → B → Prop} {peer : Role} {label : Label} {sorts : List SortName}
    {after : A} (heads : Head.Half rel left right) (move : Head.Step .send peer label sorts left after) :
    ∃ next, Head.Step .send peer label sorts right next ∧ rel after next := by
  cases heads with
  | «end» | receive => cases move
  | send forth _ =>
    cases move with
    | choose present =>
      obtain ⟨⟨_, _, next⟩, member, labelEq, sortsEq, cont⟩ := forth _ present
      cases labelEq
      cases sortsEq
      exact ⟨next, .choose member, cont⟩

def ObservedStep (observe : Observe Role Label SortName A)
    (dir : Direction) (peer : Role) (label : Label) (sorts : List SortName) (before after : A) : Prop :=
  ∃ head, observe before head ∧ Head.Step dir peer label sorts head after

/-- A functional head observation fixes the direction and peer of any
available action at that control. -/
theorem ObservedStep.direction_peer {observe : Observe Role Label SortName A}
    (functional : observe.Functional) {before firstAfter secondAfter : A}
    {firstDir secondDir : Direction} {firstPeer secondPeer : Role}
    {firstLabel secondLabel : Label} {firstSorts secondSorts : List SortName}
    (first : ObservedStep observe firstDir firstPeer firstLabel firstSorts before firstAfter)
    (second : ObservedStep observe secondDir secondPeer secondLabel secondSorts before secondAfter) :
    firstDir = secondDir ∧ firstPeer = secondPeer := by
  obtain ⟨_, firstHead, firstStep⟩ := first
  obtain ⟨_, secondHead, secondStep⟩ := second
  obtain rfl := functional firstHead secondHead
  cases firstStep
  cases secondStep
  exact ⟨rfl, rfl⟩

theorem HalfSub.cover_step {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {a : A} {b next : B} {dir : Direction} {peer : Role} {label : Label} {sorts : List SortName}
    (functional : right.Functional) (related : HalfSub left right a b)
    (move : ObservedStep right dir peer label sorts b next) :
    ∃ after, ObservedStep left dir peer label sorts a after ∧ HalfSub left right after next := by
  obtain ⟨first, last, observesFirst, observesLast, heads⟩ := related.heads
  obtain ⟨head, observed, action⟩ := move
  obtain rfl := functional observed observesLast
  obtain ⟨after, action, continuations⟩ := heads.cover_step action
  exact ⟨after, ⟨first, observesFirst, action⟩, continuations⟩

theorem HalfSub.reflect_send {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {a after : A} {b : B} {peer : Role} {label : Label} {sorts : List SortName}
    (functional : left.Functional) (related : HalfSub left right a b)
    (move : ObservedStep left .send peer label sorts a after) :
    ∃ next, ObservedStep right .send peer label sorts b next ∧ HalfSub left right after next := by
  obtain ⟨first, last, observesFirst, observesLast, heads⟩ := related.heads
  obtain ⟨head, observed, action⟩ := move
  obtain rfl := functional observed observesFirst
  obtain ⟨next, action, continuations⟩ := heads.reflect_send action
  exact ⟨next, ⟨last, observesLast, action⟩, continuations⟩

theorem HalfSub.preserve_step {left : Observe Role Label SortName A} {right : Observe Role Label SortName B}
    {a after : A} {b next : B} {dir : Direction} {peer : Role} {label : Label} {sorts : List SortName}
    (functional : right.Functional)
    (deterministic : ∀ {other}, ObservedStep left dir peer label sorts a other → after = other)
    (related : HalfSub left right a b) (move : ObservedStep right dir peer label sorts b next) :
    HalfSub left right after next := by
  obtain ⟨_, leftStep, continuations⟩ := related.cover_step functional move
  exact (deterministic leftStep).symm ▸ continuations

variable {Guard : Type}

def _root_.Mpst.Scoped.Branches.alternatives : {depth : Nat} →
    Branches Guard Label SortName depth → List (Alternative Label SortName (Term Guard Label SortName depth))
  | _, .nil => []
  | _, .cons label sorts next rest => ⟨label, sorts, next⟩ :: rest.alternatives

@[simp] theorem _root_.Mpst.Scoped.Branches.alternatives_labels :
    ∀ {depth : Nat} (rest : Branches Guard Label SortName depth),
      rest.alternatives.map Alternative.label = rest.labels
  | _, .nil => rfl
  | _, .cons label sorts next rest => by
    simp only [Branches.alternatives, List.map_cons, Branches.labels, rest.alternatives_labels]

theorem _root_.Mpst.Scoped.Branches.selects_iff_mem : ∀ {depth : Nat} (rest : Branches Guard Label SortName depth)
    {label : Label} {sorts : List SortName} {next : Term Guard Label SortName depth},
    Branches.Selects label sorts next rest ↔ ⟨label, sorts, next⟩ ∈ rest.alternatives
  | _, .nil, _, _, _ => by constructor <;> intro impossible <;> cases impossible
  | _, .cons _ _ _ rest, _, _, _ => by
    constructor
    · intro h
      cases h with
      | here => exact List.mem_cons_self
      | there h => exact List.mem_cons_of_mem _ ((rest.selects_iff_mem).mp h)
    · intro h
      rcases List.mem_cons.mp h with same | later
      · obtain ⟨rfl, rfl, rfl⟩ := Alternative.mk.inj same
        exact .here
      · exact .there ((rest.selects_iff_mem).mpr later)

local notation "L" => Local Role Label SortName 0

/-- Describe a head of scoped syntax after its leading binders have unfolded. -/
def headView : L → Option (Head Role Label SortName L)
  | .end => some .end
  | .branch (direction, peer) label sorts next rest =>
    some (.choice direction peer ⟨label, sorts, next⟩ rest.alternatives)
  | .mu _ | .var _ => none

def observes (type : L) (head : Head Role Label SortName L) : Prop :=
  ∃ exposed, Exposes type exposed ∧ headView exposed = some head

theorem observes_functional :
    Observe.Functional (observes (Role := Role) (Label := Label) (SortName := SortName)) := by
  rintro _ _ _ ⟨_, first, firstView⟩ ⟨_, second, secondView⟩
  obtain rfl := first.unique second
  exact Option.some.inj (firstView.symm.trans secondView)

theorem observes_step_iff {dir : Direction} {peer : Role} {label : Label} {sorts : List SortName}
    {before after : L} : ObservedStep observes dir peer label sorts before after ↔ Step dir peer label sorts before after := by
  constructor
  · rintro ⟨_, exposed, atHead⟩
    obtain ⟨head, exposes, view⟩ := exposed
    cases head with
    | «end» => cases view; cases atHead
    | mu => cases view
    | var index => exact index.elim0
    | branch action firstLabel firstSorts first rest =>
      rcases action with ⟨direction, other⟩
      cases view
      cases atHead with
      | choose present => exact exposes.step (.select ((Branches.selects_iff_mem _).mpr present))
  · intro move
    obtain ⟨_, exposed, action⟩ := move.exposes
    cases action with
    | select selection =>
      exact ⟨_, ⟨_, exposed, rfl⟩, .choose ((Branches.selects_iff_mem _).mp selection)⟩

/-- Half subtyping of closed scoped local types, up to recursive unfolding. -/
abbrev HalfSubtype (left right : L) : Prop := HalfSub observes observes left right

theorem HalfSubtype.cover_step {left right next : L} {dir : Direction} {peer : Role} {label : Label}
    {sorts : List SortName} (related : HalfSubtype left right) (move : Step dir peer label sorts right next) :
    ∃ after, Step dir peer label sorts left after ∧ HalfSubtype after next := by
  obtain ⟨after, step, continuations⟩ :=
    HalfSub.cover_step observes_functional related (observes_step_iff.mpr move)
  exact ⟨after, observes_step_iff.mp step, continuations⟩

theorem HalfSubtype.reflect_send {left right after : L} {peer : Role} {label : Label}
    {sorts : List SortName} (related : HalfSubtype left right) (move : Step .send peer label sorts left after) :
    ∃ next, Step .send peer label sorts right next ∧ HalfSubtype after next := by
  obtain ⟨next, step, continuations⟩ :=
    HalfSub.reflect_send observes_functional related (observes_step_iff.mpr move)
  exact ⟨next, observes_step_iff.mp step, continuations⟩

theorem HalfSubtype.trans {left middle right : L}
    (first : HalfSubtype left middle) (second : HalfSubtype middle right) : HalfSubtype left right :=
  HalfSub.trans observes_functional first second

theorem HalfSubtype.preserve_step {left right after next : L} {dir : Direction} {peer : Role}
    {label : Label} {sorts : List SortName} (related : HalfSubtype left right)
    (leftStep : Step dir peer label sorts left after) (rightStep : Step dir peer label sorts right next)
    (distinct : ∀ {firstLabel firstSorts first rest},
      Exposes left (.branch (dir, peer) firstLabel firstSorts first rest) → (firstLabel :: rest.labels).Nodup) :
    HalfSubtype after next := by
  obtain ⟨other, simulated, continuations⟩ := HalfSubtype.cover_step related rightStep
  obtain ⟨_, exposes, atHead⟩ := leftStep.exposes
  cases atHead with
  | select chosen =>
    have otherChosen := (exposes.step_iff.mp simulated).choice_of_branch.2.2
    exact (chosen.unique otherChosen (distinct exposes)).symm ▸ continuations

end Mpst.Scoped.Local
