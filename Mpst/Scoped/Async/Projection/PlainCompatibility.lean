import Mpst.Scoped.Async.Projection.FullCompleteness
import Mpst.Scoped.Async.Projection.Endpoint

namespace Mpst.Scoped.Async

open Local (Alternative Head HalfSub observes headView)

variable {n : Nat} {Label SortName : Type} {r : Fin n}
  {g : State (Fin n) Label SortName 0} {a b : Endpoint n Label SortName}
  {rel : State (Fin n) Label SortName 0 → Endpoint n Label SortName → Prop}
local notation "T" => State (Fin n) Label SortName 0
local notation "L" => Endpoint n Label SortName
local notation "H" => Head (Fin n) Label SortName L

private theorem paired_menus {d : Direction} {p : Fin n} {l args g gs a as'}
    (pair : BranchProjection rel (.cons l args g gs) (.cons l args a as')) :
    Head.Half rel (.choice d p ⟨l, args, g⟩ gs.alternatives) (.choice d p ⟨l, args, a⟩ as'.alternatives) ∧
      Head.Half (fun x y => rel y x) (.choice d p ⟨l, args, a⟩ as'.alternatives)
        (.choice d p ⟨l, args, g⟩ gs.alternatives) := by
  have left : Local.Includes rel (⟨l, args, g⟩ :: gs.alternatives) (⟨l, args, a⟩ :: as'.alternatives) := by
    rintro ⟨k, sorts, u⟩ mem
    obtain ⟨v, pos, ok⟩ := pair.selection (Branches.selects_iff_mem _ |>.mpr mem)
    exact ⟨⟨k, sorts, v⟩, (Branches.selects_iff_mem _).mp pos, rfl, rfl, ok⟩
  have right : Local.Includes (fun x y => rel y x)
      (⟨l, args, a⟩ :: as'.alternatives) (⟨l, args, g⟩ :: gs.alternatives) := by
    rintro ⟨k, sorts, u⟩ mem
    obtain ⟨v, pos, ok⟩ := pair.symm.selection (Branches.selects_iff_mem _ |>.mpr mem)
    exact ⟨⟨k, sorts, v⟩, (Branches.selects_iff_mem _).mp pos, rfl, rfl, ok⟩
  cases d with
  | send => exact ⟨.send left right, .send right left⟩
  | receive => exact ⟨.receive right, .receive left⟩

private theorem head_sound (ok : HeadProjection r rel g a) :
    ∃ head : H, headView a = some head ∧ (head.alternatives.map Alternative.label).Nodup ∧
      CompatibleHead r rel g head := by
  induction ok with
  | absent off => exact ⟨.end, rfl, .nil, .absent off⟩
  | unfold _ ih =>
    obtain ⟨_, eq, unique, child⟩ := ih
    exact ⟨_, eq, unique, .unfold child⟩
  | readySend eq unique pair =>
    refine ⟨_, rfl, ?_, .visible (.readySend eq) (paired_menus pair).2⟩
    simpa [Head.alternatives, ← (List.cons.inj pair.labels).2] using unique
  | readyReceive eq unique pair =>
    refine ⟨_, rfl, ?_, .visible (.readyReceive eq) (paired_menus pair).2⟩
    simpa [Head.alternatives, ← (List.cons.inj pair.labels).2] using unique
  | pendingReceive eq unique pair =>
    refine ⟨_, rfl, ?_, .visible (.pendingReceive eq) (paired_menus pair).2⟩
    simpa [Head.alternatives, ← (List.cons.inj pair.labels).2] using unique
  | readyHidden src dst _ ih =>
    obtain ⟨head, eq, unique, _⟩ := ih .here
    refine ⟨head, eq, unique, .readyHidden src dst ?_⟩
    intro _ _ _ _ pos
    obtain ⟨_, other, _, child⟩ := ih pos
    cases Option.some.inj (other.symm.trans eq)
    exact child
  | pendingHidden dst pos _ ih =>
    obtain ⟨_, eq, unique, child⟩ := ih
    exact ⟨_, eq, unique, .pendingHidden dst pos child⟩

theorem Projects.compatible (ok : Projects r g a) : HalfProjects r g a := by
  apply Compatible.coinduct observes r (Projects r) _ g a ok
  intro source endpoint proj
  obtain ⟨_, exposed, head⟩ := proj.exposes
  obtain ⟨_, eq, unique, matchesHead⟩ := head_sound head
  exact ⟨_, ⟨_, exposed, eq⟩, unique, matchesHead⟩

private theorem head_bound {head : H} (plain : HeadProjection r (Projects r) g b)
    (candidate : CompatibleHead r (HalfProjects r) g head) :
    ∃ target, headView b = some target ∧
      Head.Half (fun a b => ∃ u, HalfProjects r u a ∧ Projects r u b) head target := by
  induction plain with
  | absent off =>
    cases candidate.inactive off
    exact ⟨.end, rfl, .end⟩
  | unfold _ ih =>
    cases candidate with
    | absent off => exact ih (.absent (fun p => off (.unfold p)))
    | unfold child => exact ih child
  | readySend eq _ pair =>
    cases candidate with
    | absent off => exact (off (.ready (.inl eq))).elim
    | readyHidden ne => exact (ne eq).elim
    | visible seen covers =>
      cases seen with
      | readyReceive other => exact (by grind [Channel.distinct])
      | readySend => exact ⟨_, rfl, covers.trans (paired_menus pair).1 (fun a b => ⟨_, a, b⟩)⟩
  | readyReceive eq _ pair =>
    cases candidate with
    | absent off => exact (off (.ready (.inr eq))).elim
    | readyHidden _ ne => exact (ne eq).elim
    | visible seen covers =>
      cases seen with
      | readySend other => exact (by grind [Channel.distinct])
      | readyReceive => exact ⟨_, rfl, covers.trans (paired_menus pair).1 (fun a b => ⟨_, a, b⟩)⟩
  | pendingReceive eq _ pair =>
    cases candidate with
    | absent off => exact (off (.pending eq)).elim
    | pendingHidden ne => exact (ne eq).elim
    | visible seen covers =>
      cases seen with
      | pendingReceive => exact ⟨_, rfl, covers.trans (paired_menus pair).1 (fun a b => ⟨_, a, b⟩)⟩
  | readyHidden src dst _ ih =>
    cases candidate with
    | absent off => exact ih .here (.absent (fun p => off (.underReady .here p)))
    | readyHidden _ _ children => exact ih .here (children .here)
    | visible seen =>
      cases seen with
      | readySend eq => exact (src eq).elim
      | readyReceive eq => exact (dst eq).elim
  | pendingHidden dst pos _ ih =>
    cases candidate with
    | absent off => exact ih (.absent (fun p => off (.underPending pos p)))
    | pendingHidden _ other next =>
      cases (At.unique pos other).2.2
      exact ih next
    | visible seen => cases seen with | pendingReceive eq => exact (dst eq).elim

/-- A plain projection bounds every compatible implementation, including
    those that offer additional inputs. -/
theorem Projects.greatest (plain : Projects r g b) (candidate : HalfProjects r g a) :
    Local.HalfSubtype a b := by
  apply HalfSub.coinduct observes observes
    (fun a b => ∃ u, HalfProjects r u a ∧ Projects r u b) _ a b ⟨g, candidate, plain⟩
  rintro _ _ ⟨_, ok, proj⟩
  obtain ⟨_, seen, _, covered⟩ := ok.heads
  obtain ⟨_, exposed, head⟩ := proj.exposes
  obtain ⟨_, shape, bound⟩ := head_bound head covered
  exact ⟨_, _, seen, ⟨_, exposed, shape⟩, bound⟩

end Mpst.Scoped.Async
