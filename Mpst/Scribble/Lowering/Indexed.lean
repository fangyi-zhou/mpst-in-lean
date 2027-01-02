import Mpst.Scribble.Lowering.Lower

namespace Mpst.Scribble

open Scoped Surface

/-- Role indices have a checked inverse in declaration order, including unused roles. -/
structure RoleTable where
  names : Array String
  lookup : ∀ i : Fin names.size, names.finIdxOf? names[i] = some i
  deriving Repr

namespace RoleTable

abbrev Role (t : RoleTable) := Fin t.names.size

def name (t : RoleTable) (i : t.Role) := t.names[i]

def ofArray (names : Array String) : Option {t : RoleTable // t.names = names} :=
  if h : ∀ i : Fin names.size, names.finIdxOf? names[i] = some i then some ⟨⟨names, h⟩, rfl⟩
  else none

variable (t : RoleTable)

theorem injective {i j : t.Role} (eq : t.name i = t.name j) : i = j :=
  Option.some.inj ((t.lookup i).symm.trans ((congrArg t.names.finIdxOf? eq).trans (t.lookup j)))

def index (s : String) : Option {i : t.Role // t.name i = s} :=
  match h : t.names.finIdxOf? s with
  | none => none
  | some i => some ⟨i, (Array.finIdxOf?_eq_some_iff.mp h).1⟩

def action (a : ActionOf t.Role) : Action :=
  ⟨t.name a.sender, t.name a.receiver, fun eq => a.distinct (t.injective eq), a.label, a.payloads⟩

theorem action_injective {a b : ActionOf t.Role} (h : t.action a = t.action b) : a = b := by
  cases a; cases b
  simp only [action, Communication.mk.injEq] at *
  exact ⟨t.injective h.1, t.injective h.2.1, h.2.2⟩

theorem disjoint {a : ActionOf t.Role} {x y : t.Role} :
    (t.action a).Disjoint (t.name x) (t.name y) ↔ a.Disjoint x y := by
  have eq (i j : t.Role) : t.name i = t.name j ↔ i = j := ⟨t.injective, congrArg t.name⟩
  simp only [Communication.Disjoint, action, ne_eq, eq]

/-- State correspondence before normalisation. Both sides have the same
binder context and the same choice tree, with only the role alphabet changed. -/
inductive Numbers : {d : Nat} → Source d → SourceOf t.Role d → Prop where
  | stop {d : Nat} : Numbers (d := d) .end .end
  | jump {d : Nat} (i : Fin d) : Numbers (.var i) (.var i)
  | send {d : Nat} {s : Source d} {u : SourceOf t.Role d} (a : ActionOf t.Role) :
      Numbers s u → Numbers (Surface.send (t.action a) s) (Surface.send a u)
  | choice {d : Nat} {s r : Source d} {u v : SourceOf t.Role d} (i : t.Role) :
      Numbers s u → Numbers r v → Numbers (Surface.choice (t.name i) s r) (Surface.choice i u v)
  | loop {d : Nat} {s : Source (d+1)} {u : SourceOf t.Role (d+1)} :
      Numbers s u → Numbers (.mu s) (.mu u)

namespace Numbers

variable {t} {d e : Nat} {s r : Source d} {u v : SourceOf t.Role d}

theorem rename (h : t.Numbers s u) (f : Fin d → Fin e) : t.Numbers (s.rename f) (u.rename f) := by
  induction h generalizing e with
  | stop => exact .stop
  | jump i => exact .jump _
  | send a _ ih => exact .send a (ih f)
  | choice i _ _ left right => exact .choice i (left f) (right f)
  | loop _ ih => exact .loop (ih (liftRenaming f))

theorem substitute (h : t.Numbers s u) {f : Fin d → Source e} {g : Fin d → SourceOf t.Role e}
    (ok : ∀ i, t.Numbers (f i) (g i)) : t.Numbers (s.substitute f) (u.substitute g) := by
  induction h generalizing e with
  | stop => exact .stop
  | jump i => exact ok i
  | send a _ ih => exact .send a (ih ok)
  | choice i _ _ left right => exact .choice i (left ok) (right ok)
  | loop _ ih =>
    apply Numbers.loop
    apply ih
    intro i
    exact Fin.cases (.jump 0) (fun j => (ok j).rename Fin.succ) i

theorem unfold {s : Source (d+1)} {u : SourceOf t.Role (d+1)} (h : t.Numbers s u) :
    t.Numbers s.unfold u.unfold := by
  apply h.substitute
  intro i
  exact Fin.cases (.loop h) (fun j => .jump j) i

theorem named {a : ActionOf t.Role} (h : t.Numbers s u) (step : Step a u v) :
    ∃ r, Step (t.action a) s r ∧ t.Numbers r v := by
  induction step generalizing s with
  | transfer => cases h with | send _ tail => exact ⟨_, .transfer, tail⟩
  | pass dis _ ih =>
    cases h with
    | send b tail =>
      obtain ⟨_, moved, next⟩ := ih tail
      exact ⟨_, .pass (t.disjoint.mpr dis) moved, .send _ next⟩
  | left eq _ ih =>
    cases h with
    | choice _ left _ =>
      obtain ⟨_, moved, next⟩ := ih left
      exact ⟨_, .left (congrArg t.name eq) moved, next⟩
  | right eq _ ih =>
    cases h with
    | choice _ _ right =>
      obtain ⟨_, moved, next⟩ := ih right
      exact ⟨_, .right (congrArg t.name eq) moved, next⟩
  | both ds dr _ _ ih jh =>
    cases h with
    | choice i left right =>
      obtain ⟨_, l, x⟩ := ih left
      obtain ⟨_, r, y⟩ := jh right
      exact ⟨_, .both (fun eq => ds (t.injective eq)) (fun eq => dr (t.injective eq)) l r,
        .choice _ x y⟩
  | unfold _ ih =>
    cases h with
    | loop body =>
      obtain ⟨_, move, next⟩ := ih body.unfold
      exact ⟨_, .unfold move, next⟩

theorem indexed {a : Action} (h : t.Numbers s u) (step : Step a s r) :
    ∃ b v, t.action b = a ∧ Step b u v ∧ t.Numbers r v := by
  induction step generalizing u with
  | transfer =>
    cases h with
    | send b tail => exact ⟨b, _, rfl, .transfer, tail⟩
  | pass dis _ ih =>
    cases h with
    | send b tail =>
      obtain ⟨_, _, rfl, moved, next⟩ := ih tail
      exact ⟨_, _, rfl, .pass (t.disjoint.mp dis) moved, .send b next⟩
  | left eq _ ih =>
    cases h with
    | choice _ left _ =>
      obtain ⟨_, _, rfl, moved, next⟩ := ih left
      exact ⟨_, _, rfl, .left (t.injective eq) moved, next⟩
  | right eq _ ih =>
    cases h with
    | choice _ _ right =>
      obtain ⟨_, _, rfl, moved, next⟩ := ih right
      exact ⟨_, _, rfl, .right (t.injective eq) moved, next⟩
  | both ds dr _ _ ih jh =>
    cases h with
    | choice i left right =>
      obtain ⟨_, _, rfl, l, x⟩ := ih left
      obtain ⟨_, _, same, r, y⟩ := jh right
      cases t.action_injective same
      exact ⟨_, _, rfl, .both (fun eq => ds (congrArg t.name eq))
        (fun eq => dr (congrArg t.name eq)) l r, .choice i x y⟩
  | unfold _ ih =>
    cases h with
    | loop body =>
      obtain ⟨_, _, same, move, next⟩ := ih body.unfold
      exact ⟨_, _, same, .unfold move, next⟩

theorem traces_iff (h : t.Numbers s u) (trace : List (ActionOf t.Role)) :
    (∃ r, Run Step (trace.map t.action) s r) ↔ ∃ v, Run Step trace u v := by
  induction trace generalizing s u with
  | nil => exact ⟨fun _ => ⟨_, .empty⟩, fun _ => ⟨_, .empty⟩⟩
  | cons a rest ih =>
    constructor
    · rintro ⟨_, path⟩
      cases path with
      | cons move tail =>
        obtain ⟨_, _, same, step, next⟩ := h.indexed move
        cases t.action_injective same
        obtain ⟨_, run⟩ := (ih next).mp ⟨_, tail⟩
        exact ⟨_, .cons step run⟩
    · rintro ⟨_, path⟩
      cases path with
      | cons move tail =>
        obtain ⟨_, step, next⟩ := h.named move
        obtain ⟨_, run⟩ := (ih next).mpr ⟨_, tail⟩
        exact ⟨_, .cons step run⟩

end Numbers

def indexAction (a : Action) : Option {b : ActionOf t.Role // t.action b = a} := do
  let some ⟨i, hi⟩ := t.index a.sender | none
  let some ⟨j, hj⟩ := t.index a.receiver | none
  have ne : i ≠ j := fun same => a.distinct (hi.symm.trans ((congrArg t.name same).trans hj))
  return ⟨⟨i, j, ne, a.label, a.payloads⟩, by
    cases a
    simp only [action, Communication.mk.injEq]
    exact ⟨hi, hj, trivial, trivial⟩⟩

mutual
  def number : {d : Nat} → (s : Resolved String d) →
      Option {u : Resolved t.Role d // t.Numbers s.source u.source}
    | _, .stop => some ⟨.stop, .stop⟩
    | _, .jump i => some ⟨.jump i, .jump i⟩
    | _, .transfer a next => do
      let ⟨b, same⟩ ← t.indexAction a
      let tail ← number next
      return ⟨.transfer b tail.val, by subst a; exact .send b tail.property⟩
    | _, .recursion body => do
      let inner ← number body
      return ⟨.recursion inner.val, .loop inner.property⟩
    | _, .choice p arms => do
      let ⟨i, same⟩ ← t.index p
      let branches ← numberArms i arms
      return ⟨.choice i branches.val, by subst p; exact branches.property⟩

  def numberArms (i : t.Role) : {d : Nat} → (arms : Arms String d) →
      Option {us : Arms t.Role d // t.Numbers (arms.source (t.name i)) (us.source i)}
    | _, .last pos branch => do
      let x ← number branch
      return ⟨.last pos x.val, x.property⟩
    | _, .cons pos branch rest => do
      let x ← number branch
      let xs ← numberArms i rest
      return ⟨.cons pos x.val xs.val, .choice i x.property xs.property⟩
end

end RoleTable

structure IndexedProtocol where
  name : String
  table : RoleTable
  type : GlobalOf table.Role 0
  deriving Repr

/-- Evidence ties the actual resolved program and role declarations to
the indexed global type without retaining a second AST at runtime. -/
def IndexedProtocol.From (g : IndexedProtocol) (p : Protocol) : Prop :=
  g.name = p.name.text ∧ g.table.names = (p.roles.map (·.text)).toArray ∧
  ∃ s u, resolveProtocol p = .ok s ∧ g.table.Numbers s.source u ∧ Translation u g.type

theorem IndexedProtocol.From.traces_iff {g : IndexedProtocol} {p : Protocol}
    (h : g.From p) (trace : List (ActionOf g.table.Role)) :
    p.Traces (trace.map g.table.action) ↔ ∃ v, Run Global.Step trace g.type v := by
  obtain ⟨_, _, s, u, found, numbered, translated⟩ := h
  rw [← translated.traces_iff, ← numbered.traces_iff]
  simp [Protocol.Traces, found]

/-- Resolve names once, then normalise with bounded roles throughout. -/
def indexProtocol (p : Protocol) : Except Diagnostic {g : IndexedProtocol // g.From p} := do
  match found : resolveProtocol p with
  | .error err => throw err
  | .ok s =>
    let names := (p.roles.map (·.text)).toArray
    let some ⟨t, ordered⟩ := RoleTable.ofArray names
      | throw ⟨p.name.pos, "duplicate role declaration"⟩
    let some u := t.number s | throw ⟨p.name.pos, "undeclared role in resolved protocol"⟩
    let result := letI : ToString t.Role := ⟨t.name⟩; normalizeResolved p u.val
    let checked ← result
    return ⟨⟨p.name.text, t, checked.val.encode⟩, rfl, ordered, s, u.val.source, found,
      u.property, checked.property⟩

end Mpst.Scribble
