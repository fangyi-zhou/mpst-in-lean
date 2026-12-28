import Mpst.Silent.Correspondence

namespace Mpst.Silent
open Scoped

variable {R L S : Type} {g h : Protocol R L S} {a : Communication R L S}

private theorem exposeStep {f : Protocol R L S} (e : Term.Exposes g f)
    (step : Global.Step a f h) : Global.Step a g h := by
  induction e with
  | «end» | branch => exact step
  | unfold _ ih => exact .unfold (ih step)

theorem Step.classical (step : Step a g h) : Global.Step a g h := by
  induction step with
  | @select _ _ c _ hd p q sel =>
    have : c = Global.channel a := by cases c; simp_all [Global.channel]
    subst c
    cases hd with
    | branch e =>
      apply exposeStep e
      have pick {l s f rest k t} {h : Protocol R L S} (v : Branches.Selects k t h (.cons l s f rest))
          (el : k = a.label) (es : t = a.payloads) :
          Global.Step a (.branch (Global.channel a) l s f rest) h := by
        cases v with
        | here => subst_vars; exact .selectHead
        | there j => subst_vars; exact .selectTail j
      exact pick sel rfl rfl
  | commute hd p q _ ih =>
    cases hd with
    | branch e =>
      exact exposeStep e (.commute ⟨p.1, p.2, q.1, q.2⟩ ih .nil)

/-- A classical commuting derivation needs a send in the first alternative.
    At a genuine choice this contradicts the sender's silent projection. -/
theorem of_classical {x : Endpoint R L S} (step : Global.Step a g h)
    (t : Related a.sender g x) : Step a g h := by
  suffices ∀ {b : Protocol R L S},
      (∀ {c bs}, Head g c bs → Head b c bs) → Related a.sender b x → Step a b h from
    this (fun e => e) t
  refine Global.Step.rec
    (motive_1 := fun g h _ => ∀ {b : Protocol R L S},
      (∀ {c bs}, Head g c bs → Head b c bs) → Related a.sender b x → Step a b h)
    (motive_2 := fun _ _ _ => True) ?_ ?_ ?_ ?_ ?_ ?_ step
  · intro _ _ _ lift _
    exact .select (lift (.branch .branch)) rfl rfl .here
  · intro _ _ _ _ _ pick _ lift _
    exact .select (lift (.branch .branch)) rfl rfl (.there pick)
  · intro _ _ _ ih _ lift tx
    apply ih _ tx
    intro _ _ hd
    cases hd with | branch e => exact lift (.branch (.unfold e))
  · intro first next rest more l s c dis _ tail ih _ b lift tx
    have hd : Head b c (.cons l s first rest) := lift (.branch .branch)
    have p : Outside a.sender c := ⟨dis.1, dis.2.1⟩
    have q : Outside a.receiver c := ⟨dis.2.2.1, dis.2.2.2⟩
    cases tx.front with
    | absent no quiet =>
      have sub : Related a.sender first x :=
        Front.close (.absent (fun o => no (.later hd .here o)) quiet)
      exact (no (.later hd .here ((ih (fun e => e) sub).occurs (.inl rfl)))).elim
    | send e eq _ =>
      obtain ⟨rfl, _⟩ := e.unique hd
      exact (p.1 eq).elim
    | recv e eq _ =>
      obtain ⟨rfl, _⟩ := e.unique hd
      exact (p.2 eq).elim
    | skip e _ one child =>
      obtain ⟨rfl, rfl⟩ := e.unique hd
      have sub := (child .here).close
      have move := ih (fun e => e) sub
      obtain ⟨_, v⟩ := ((move.effect sub).send rfl).1
      obtain ⟨_, _, _, eq⟩ := one v
      cases eq
      cases tail
      exact .commute hd p q move
  · intros; trivial
  · intros; trivial

theorem Associated.classical_iff {m : Network R L S} (t : Associated g m) :
    Global.Step a g h ↔ Step a g h :=
  ⟨fun st => of_classical st (t _), Step.classical⟩

end Mpst.Silent
