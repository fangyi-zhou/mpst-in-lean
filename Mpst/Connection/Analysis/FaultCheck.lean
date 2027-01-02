import Mpst.Connection.Analysis.Explore
import Mpst.Connection.Correspondence.Safety

namespace Mpst.Connection.Check

open Cfsm (Channel)
variable {n : Nat} {L : Type} [DecidableEq L]

variable {s : State n L} {ls : Fin n → Ty n L} {r : Fin n} {p : Port n L}

def ports (s : State n L) (r : Fin n) := (menu (s.ctrl r)).map Prod.fst

omit [DecidableEq L] in
theorem Valid.offer (ok : Valid s) :
    Offers (endpoints ls) s r p ↔ p ∈ ports s r := by
  constructor
  · rintro ⟨u, act⟩
    exact List.mem_map.mpr ⟨(p,u), (ok r).mem.mpr act, rfl⟩
  · intro h
    obtain ⟨⟨a,u⟩, pos, rfl⟩ := List.mem_map.mp h
    exact ⟨u, (ok r).mem.mp pos⟩

def accepts (peer : Fin n) : Port n L → Bool
  | .accept x _ => x == peer
  | _ => false

def dormant (ls : Fin n → Ty n L) (s : State n L) (r : Fin n) : Bool :=
  s.ctrl r == .end || (s.ctrl r == ls r && !(ports s r).isEmpty &&
    (List.finRange n).any fun peer => (ports s r).all (accepts peer))

theorem Valid.dormant_iff (ok : Valid s) :
    dormant ls s r ↔ Inactive (endpoints ls) s r := by
  simp only [dormant, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    List.any_eq_true, List.all_eq_true, List.mem_finRange, true_and, Bool.not_eq_true',
    List.isEmpty_eq_false_iff, Inactive, endpoints]
  constructor
  · rintro (done | ⟨⟨orig, ne⟩, peer, all⟩)
    · exact .inl done
    have acc : ∀ p ∈ ports s r, ∃ l, p = .accept peer l := by
      intro p mem
      have h := all p mem
      cases p <;> simp_all [accepts]
    obtain ⟨a, mem⟩ := List.exists_mem_of_ne_nil _ ne
    obtain ⟨l, rfl⟩ := acc a mem
    exact .inr ⟨orig, peer, ⟨l, ok.offer.mpr mem⟩, fun p h => acc p (ok.offer.mp h)⟩
  · rintro (done | ⟨orig, peer, ⟨l, offer⟩, all⟩)
    · exact .inl done
    refine .inr ⟨⟨orig, List.ne_nil_of_mem (ok.offer.mp offer)⟩, peer, ?_⟩
    intro a mem
    obtain ⟨k, rfl⟩ := all _ (ok.offer.mpr mem)
    simp [accepts]

def incomingOK (s : State n L) (c : Channel n) (sleep : Bool) : Bool :=
  let ps := ports s c.receiver
  let q := s.queue c
  (match q with | some (_ :: _) => !sleep | _ => true) &&
  ps.all fun a => match a with
    | .accept x _ => x != c.sender || sleep || q.isNone
    | .disconnect x => x != c.sender || q == some []
    | .recv x _ => x != c.sender || match q with
      | none => false
      | some [] => true
      | some (l :: _) => ps.contains (.recv x l)
    | _ => true

def outgoingOK (s : State n L) (c : Channel n) : Bool :=
  (ports s c.sender).all fun a => match a with
    | .request x l => x != c.receiver || !(ports s x).any (accepts c.sender) ||
        (ports s x).contains (.accept c.sender l)
    | _ => true

/-- Conservative for mixed menus. Success rules out all six faults. -/
def clean (ls : Fin n → Ty n L) (s : State n L) : Bool :=
  (channels n).all fun c =>
    incomingOK s c (dormant ls s c.receiver) && outgoingOK s c

theorem Valid.no_fault (ok : Valid s) (good : clean ls s) : ¬ Fault (endpoints ls) s := by
  have checks (c) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp good c (channels_all c))
  intro bad
  cases bad with
  | reception c m head missing =>
    obtain ⟨_, inp⟩ := m.1
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checks c).1).2 _ (ok.offer.mp inp)
    simp [head] at h
    exact missing (ok.offer.mpr h)
  | connection c active inp linked =>
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checks c).1).2 _ (ok.offer.mp inp)
    simp [ok.dormant_iff, active, linked] at h
  | disconnect c inp ne =>
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checks c).1).2 _ (ok.offer.mp inp)
    simp [ne] at h
  | unconnected c inp off =>
    have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (checks c).1).2 _ (ok.offer.mp inp)
    simp [off] at h
  | synchronisation c req m miss =>
    obtain ⟨_, inp⟩ := m.1
    have acc : (ports s c.receiver).any (accepts c.sender) :=
      List.any_eq_true.mpr ⟨_, ok.offer.mp inp, by simp [accepts]⟩
    have h := List.all_eq_true.mp (checks c).2 _ (ok.offer.mp req)
    simp [acc] at h
    exact miss (ok.offer.mpr h)
  | orphan c idle head =>
    have h := (Bool.and_eq_true_iff.mp (checks c).1).1
    simp [head, ok.dormant_iff.mpr idle] at h

end Mpst.Connection.Check
