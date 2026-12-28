import Mpst.Silent.Global

namespace Mpst.Silent
open Scoped

variable {R L S : Type}

abbrev Rel (R L S : Type) := Protocol R L S → Endpoint R L S → Prop

/-- Extra receives are allowed only from the projected peer. Outputs are exact.
    Every implementation successor on a required label must match. -/
structure Offers (P : Rel R L S) (d : Direction) (p : R) (bs : Menu R L S)
    (x : Endpoint R L S) : Prop where
  ready : ∀ {k s g}, Branches.Selects k s g bs → ∃ y, Visible d p k s x y
  follow : ∀ {k s g y}, Branches.Selects k s g bs → Visible d p k s x y → P g y
  only : ∀ {e q k s y}, Visible e q k s x y →
    e = d ∧ q = p ∧ (d = .send → ∃ g, Branches.Selects k s g bs)

/-- Finite descent to the next participation of r. All branches of a
    skipped choice keep the same actual endpoint. -/
inductive Front (r : R) (P : Rel R L S) : Rel R L S where
  | absent : (¬ Occurs r g) → (∀ {d p k s y}, ¬ Visible d p k s x y) → Front r P g x
  | send : Head g c bs → r = c.sender → Offers P .send c.receiver bs x → Front r P g x
  | recv : Head g c bs → r = c.receiver → Offers P .receive c.sender bs x → Front r P g x
  | skip : Head g c bs → Outside r c →
      (∀ {p k s y}, Visible .send p k s x y → Single bs) →
      (∀ {k s h}, Branches.Selects k s h bs → Front r P h x) → Front r P g x

/-- Greatest fixed point only at visible actions. -/
def Related (r : R) (g : Protocol R L S) (x : Endpoint R L S) :=
  ∃ P : Rel R L S, P g x ∧ ∀ {h y}, P h y → Front r P h y

def Associated (g : Protocol R L S) (x : Network R L S) :=
  ∀ r, Related r g (x r)

variable {P Q : Rel R L S} {r : R} {g : Protocol R L S} {x : Endpoint R L S}

theorem Offers.map {d p bs} (o : Offers P d p bs x) (f : ∀ {h y}, P h y → Q h y) :
    Offers Q d p bs x :=
  ⟨o.ready, fun sel v => f (o.follow sel v), o.only⟩

theorem Front.map (t : Front r P g x) (f : ∀ {h y}, P h y → Q h y) : Front r Q g x := by
  induction t with
  | absent no quiet => exact .absent no quiet
  | send hd eq o => exact .send hd eq (o.map f)
  | recv hd eq o => exact .recv hd eq (o.map f)
  | skip hd out one _ ih => exact .skip hd out one ih

theorem Related.front (t : Related r g x) : Front r (Related r) g x := by
  obtain ⟨P, h, closed⟩ := t
  exact (closed h).map fun v => ⟨P, v, closed⟩

theorem Front.close (t : Front r (Related r) g x) : Related r g x := by
  exact ⟨Front r (Related r), t, fun v => v.map Related.front⟩

end Mpst.Silent
