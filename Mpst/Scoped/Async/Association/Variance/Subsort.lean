import Mpst.Scoped.Async.Local

namespace Mpst.Scoped.Async.Association

variable {A : Type} {n : Nat} {Label SortName : Type}

/-- Lists of the same length with related entries at each position. -/
inductive ListRelated (related : A → A → Prop) : List A → List A → Prop where
  | nil : ListRelated related [] []
  | cons : related first last → ListRelated related left right → ListRelated related (first :: left) (last :: right)

theorem ListRelated.mono {original stronger : A → A → Prop} {left right : List A}
    (matched : ListRelated original left right) (lift : ∀ {a b}, original a b → stronger a b) :
    ListRelated stronger left right := by
  induction matched with
  | nil => exact .nil
  | cons first _ ih => exact .cons (lift first) ih

theorem ListRelated.refl {related : A → A → Prop} (refl : ∀ value, related value value)
    (items : List A) : ListRelated related items items := by
  induction items with
  | nil => exact .nil
  | cons first _ ih => exact .cons (refl first) ih

theorem ListRelated.trans {related : A → A → Prop}
    (trans : ∀ {a b c}, related a b → related b c → related a c)
    {first middle last : List A} (left : ListRelated related first middle)
    (right : ListRelated related middle last) : ListRelated related first last := by
  induction left generalizing last with
  | nil => cases right; exact .nil
  | cons current _ ih =>
    cases right with
    | cons next later => exact .cons (trans current next) (ih later)

theorem ListRelated.append {related : A → A → Prop} {first last front back : List A}
    (prefixMatch : ListRelated related first last) (suffixMatch : ListRelated related front back) :
    ListRelated related (first ++ front) (last ++ back) := by
  induction prefixMatch with
  | nil => exact suffixMatch
  | cons heads _ ih => exact .cons heads ih

theorem ListRelated.map {B : Type} {source : A → A → Prop} {target : B → B → Prop}
    {left right : List A} (matched : ListRelated source left right) (f : A → B)
    (maps : ∀ {a b}, source a b → target (f a) (f b)) :
    ListRelated target (left.map f) (right.map f) := by
  induction matched with
  | nil => exact .nil
  | cons heads _ ih => exact .cons (maps heads) ih

theorem ListRelated.length_eq {related : A → A → Prop}
    {left right : List A} (matched : ListRelated related left right) : left.length = right.length := by
  induction matched with
  | nil => rfl
  | cons _ _ ih => simpa only [List.length_cons, Nat.add_right_cancel_iff] using ih

theorem ListRelated.eq_iff {left right : List A} : ListRelated Eq left right ↔ left = right := by
  refine ⟨?_, fun equal => equal ▸ ListRelated.refl (fun _ => rfl) left⟩
  intro matched
  induction matched with
  | nil => rfl
  | cons heads _ ih => rw [heads, ih]

variable (subsort : SortName → SortName → Prop)

/-- Compare the payload sorts componentwise. Taking the ground sorts of
the paper and singleton payload lists recovers its payload comparison. -/
abbrev PayloadSubsort := ListRelated subsort

/-- Queue messages preserve their labels and are covariant in payloads. -/
def MessageSubsort (first last : Label × List SortName) : Prop :=
  first.1 = last.1 ∧ PayloadSubsort subsort first.2 last.2

/-- The sender queue comparison from §2.4 on the per-channel representation. -/
def QueueSubtype (first last : Cfsm.Queues n (Label × List SortName)) : Prop :=
  ∀ channel, ListRelated (MessageSubsort subsort) (first channel) (last channel)

/-- Definition 6 compares actions on the same channel with the same label.
Sends are covariant in payloads and receives are contravariant. -/
def EventSubtype (first last : FifoEvent n Label SortName) : Prop :=
  first.direction = last.direction ∧ first.channel = last.channel ∧ first.message.1 = last.message.1 ∧
    match first.direction with
    | .send => PayloadSubsort subsort first.message.2 last.message.2
    | .receive => PayloadSubsort subsort last.message.2 first.message.2

theorem EventSubtype.subject_eq {first last : FifoEvent n Label SortName}
    (refines : EventSubtype subsort first last) : first.subject = last.subject := by
  simp only [Cfsm.Event.subject, refines.1, refines.2.1]

theorem QueueSubtype.refl (refl : ∀ sort, subsort sort sort)
    (queues : Cfsm.Queues n (Label × List SortName)) : QueueSubtype subsort queues queues :=
  fun channel => ListRelated.refl (fun message => ⟨rfl, ListRelated.refl refl message.2⟩) (queues channel)

theorem QueueSubtype.trans (trans : ∀ {a b c}, subsort a b → subsort b c → subsort a c)
    {first middle last : Cfsm.Queues n (Label × List SortName)}
    (before : QueueSubtype subsort first middle) (after : QueueSubtype subsort middle last) :
    QueueSubtype subsort first last :=
  fun channel => (before channel).trans (fun h k => ⟨h.1.trans k.1, ListRelated.trans (related := subsort) trans h.2 k.2⟩) (after channel)

/-- At equality subsorting, queue subtyping is just equality of the
channel queues already used in the operational semantics. -/
theorem queueSubtype_eq_iff {first last : Cfsm.Queues n (Label × List SortName)} :
    QueueSubtype Eq first last ↔ first = last := by
  constructor
  · intro matched
    funext channel
    apply ListRelated.eq_iff.mp
    exact (matched channel).mono (fun h => Prod.ext h.1 (ListRelated.eq_iff.mp h.2))
  · rintro rfl
    exact QueueSubtype.refl Eq (fun _ => rfl) first

end Mpst.Scoped.Async.Association
