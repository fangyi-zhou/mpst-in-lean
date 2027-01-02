import Mpst.Refinement.Finite.Linear
import Mpst.Refinement.Finite.Scope

namespace Mpst.Refinement
open Scoped
variable {n : Nat} {L X : Type}

theorem Checks.cons {m : Linear.Message n L X} {ms : Linear.Script n L X} {D}
    (ok : Payload.check D m.data) (next : Checks (extend D m.data) (Linear.protocol ms)) :
    Checks D (Linear.protocol (m :: ms)) := by
  refine .branch (.branch .branch) ?_ ?_
  · intro _ _ _ sel
    obtain ⟨_, eq, _⟩ := Silent.singleton sel
    cases eq
    exact ok
  · intro _ _ _ sel
    obtain ⟨_, eq, rfl⟩ := Silent.singleton sel
    cases eq
    exact next

end Mpst.Refinement

namespace Mpst.Refinement.Loop
open Scoped Linear

variable {n : Nat} {L X : Type} {b : Base}

/-- One non-nested parameterised binder with a linear body and one tail call.
    Names inside a template are local to an iteration. -/
structure Template (n : Nat) (L X : Type) (b : Base) where
  param : X
  invariant : Expr (Option X) .bool
  knows : Fin n → Bool
  init : Expr X b
  body : Script n L X
  update : Expr X b

def active (r : Fin n) (c : Channel (Fin n)) : Bool :=
  r == c.sender || r == c.receiver

def participates (r : Fin n) (ms : Script n L X) :=
  ms.any fun m => active r m.channel

def guard (r : Fin n) (c : Channel (Fin n)) : Silent.Guard (Fin n) :=
  if r = c.sender then .act .send c.receiver else
  if r = c.receiver then .act .receive c.sender else .sum

structure Prefix (n : Nat) (L X : Type) where
  action : Silent.Guard (Fin n)
  label : L
  data : Payload X

/-- The empty tail is end. A present tail is an open call or its replacement. -/
abbrev Spine (n : Nat) (L X A : Type) := List (Prefix n L X) × Option A

/-- Figure 3.3 for a string of singleton messages. The continuation of
    the last message participates precisely when tailActive holds.
    The open variable itself still projects to a call. -/
def spine {A : Type} (r : Fin n) (tailActive : Bool) (tail : A) :
    Script n L X → Spine n L X A
  | [] => ([], some tail)
  | m :: rest =>
    if active r m.channel || participates r rest || tailActive then
      let k := spine r tailActive tail rest
      (⟨guard r m.channel, m.label, m.data⟩ :: k.1, k.2)
    else ([], none)

theorem spine_map {A B : Type} (f : A → B) (r : Fin n) (live : Bool) (tail : A)
    (ms : Script n L X) :
    spine r live (f tail) ms =
      ((spine r live tail ms).1, (spine r live tail ms).2.map f) := by
  induction ms with
  | nil => rfl
  | cons m rest ih => simp only [spine]; split <;> simp [ih]

def stamped (i : Nat) (x : X) := (i, x)

def fresh (i : Nat) (m : Message n L X) : Message n L (Nat × X) :=
  ⟨m.channel, m.label, stamped i m.data.name,
    m.data.ty.base, m.data.ty.pred.rename (Option.map (stamped i))⟩

def argument (t : Template n L X b) (r : Fin n) (i : Nat) : Option (Expr (Nat × X) b) :=
  if t.knows r then some (t.update.rename (stamped i)) else none

/-- Projection of the replacement binder. An outsider receives an irrelevant
    parameter without an initialiser. The update sees the previous scope. -/
structure Restart (n : Nat) (L X : Type) (b : Base) where
  param : Nat × X
  invariant : Expr (Option (Nat × X)) .bool
  init : Option (Expr (Nat × X) b)
  body : Spine n L (Nat × X) (Option (Expr (Nat × X) b))

inductive Policy where
  | syntactic
  | throughCall

def openBody (policy : Policy) (t : Template n L X b) (r : Fin n) (i : Nat) :=
  let live := match policy with
    | .syntactic => false
    | .throughCall => participates r t.body
  spine r live (argument t r i) (t.body.map (fresh i))

def restart (policy : Policy) (t : Template n L X b) (r : Fin n) (i : Nat)
    (arg : Option (Expr (Nat × X) b)) : Restart n L X b :=
  ⟨stamped (i+1) t.param, t.invariant.rename (Option.map (stamped (i+1))), arg,
    openBody policy t r (i+1)⟩

/-- Substitute at the surviving local call, using its argument. -/
def unfoldLocal (policy : Policy) (t : Template n L X b) (r : Fin n) (i : Nat) :=
  let l := openBody policy t r i
  (l.1, l.2.map (restart policy t r i))

/-- A single global unfolding retains the prefix and allocates a fresh
    replacement body, with the call argument evaluated in the old scope. -/
structure Unfolded (n : Nat) (L X : Type) (b : Base) where
  before : Script n L X
  param : X
  invariant : Expr (Option X) .bool
  knows : Fin n → Bool
  init : Expr X b
  body : Script n L X
  update : Expr X b

def unfoldGlobal (t : Template n L X b) (i : Nat) : Unfolded n L (Nat × X) b :=
  ⟨t.body.map (fresh i), stamped (i+1) t.param,
   t.invariant.rename (Option.map (stamped (i+1))), t.knows,
   t.update.rename (stamped i), t.body.map (fresh (i+1)), t.update.rename (stamped (i+1))⟩

/-- For a participant in the replacement binder, the new body is now
    syntactically visible at the end of the old prefix. -/
def projectUnfolded (policy : Policy) (r : Fin n) (u : Unfolded n L (Nat × X) b) :=
  let bodyLive := match policy with
    | .syntactic => false
    | .throughCall => participates r u.body
  let body := spine r bodyLive (if u.knows r then some u.update else none) u.body
  let recType : Restart n L X b :=
    ⟨u.param, u.invariant, if u.knows r then some u.init else none, body⟩
  spine r (participates r u.body) recType u.before

theorem participates_fresh (ms : Script n L X) (r : Fin n) (i : Nat) :
    participates r (ms.map (fresh i)) = participates r ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih => simp_all [participates, fresh]

theorem project_unfold (t : Template n L X b) (r : Fin n) (i : Nat) :
    projectUnfolded .throughCall r (unfoldGlobal t i) = unfoldLocal .throughCall t r i := by
  simp only [projectUnfolded, unfoldGlobal, participates_fresh]
  exact spine_map (restart .throughCall t r i) r _ _ _

theorem spine_live {A : Type} (r : Fin n) (tail : A) (ms : Script n L X) :
    (spine r true tail ms).2 = some tail := by
  induction ms with
  | nil => rfl
  | cons _ _ ih => simp [spine, ih]

theorem retains_call (t : Template n L X b) (r : Fin n) (i : Nat)
    (live : participates r t.body = true) :
    (openBody .throughCall t r i).2 = some (argument t r i) := by
  simp [openBody, live, spine_live]

theorem different_iterations (i j : Nat) (ne : i ≠ j) (x y : X) :
    stamped i x ≠ stamped j y := fun h => ne (congrArg Prod.fst h)


def parameter (t : Template n L X b) : Entry X (Refinement X) (Knowledge n) :=
  ⟨t.param, ⟨b, t.invariant⟩, ⟨t.knows, .actual⟩⟩

def bindings (t : Template n L X b) : World n X :=
  parameter t :: t.body.map (fun m => m.data.globalEntry m.channel .actual)

/-- One closed binder. The invariant is checked outside the binder, and
    the update is checked with the parameter and the body in scope. -/
structure Admissible (t : Template n L X b) : Prop where
  nonempty : ∃ r, t.knows r = true
  participants : ∀ r, t.knows r = true → participates r t.body = true
  fresh : ((bindings t).map Entry.name).Nodup
  payloads : Checks (declared [parameter t]) (protocol t.body)
  start : ∀ r, t.knows r = true → Typed [] t.init t.invariant
  update : ∀ r, t.knows r = true → Typed (project r (bindings t)) t.update t.invariant

theorem Admissible.computable {t : Template n L X b} (ok : Admissible t)
    {r} (knows : t.knows r = true) {ρ σ : Env X}
    (same : ∀ x s, Available (project r (bindings t)) x s → ρ x s = σ x s) :
    t.update.eval ρ = t.update.eval σ :=
  (ok.update r knows).independent same

theorem Admissible.initial {t : Template n L X b} (ok : Admissible t) (ρ : Env X) :
    t.invariant.eval (bind ρ (t.init.eval ρ)) = true := by
  obtain ⟨r, h⟩ := ok.nonempty
  exact (ok.start r h).valid ρ (by simp [Models])

theorem Admissible.preserved {t : Template n L X b} (ok : Admissible t)
    {r} (knows : t.knows r = true) {ρ : Env X} (h : Models ρ (project r (bindings t))) :
    t.invariant.eval (bind ρ (t.update.eval ρ)) = true :=
  (ok.update r knows).valid ρ h

end Mpst.Refinement.Loop
