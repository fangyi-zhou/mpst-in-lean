import Mpst.Refinement

namespace Mpst.Refinement.Hello
open Scoped Linear

abbrev X := Fin 4
abbrev M := Message 4 String X
def ab : Channel (Fin 4) := ⟨0, 1, by decide⟩
def cd : Channel (Fin 4) := ⟨2, 3, by decide⟩
def value : Expr (Option X) .int := .var none .int
def varAt (x : X) : Expr (Option X) .int := .var (some x) .int

def hello : M := ⟨ab, "Hello", 0, .int, .lt value (.int 0)⟩
def hola : M := ⟨cd, "Hola", 1, .int, .lt (varAt 0) value⟩
def bye : M := ⟨ab, "Bye", 2, .int, .lt (.int 0) value⟩
def adios : M := ⟨cd, "Adios", 3, .int, .lt value (varAt 2)⟩

def script := [hello, hola, bye, adios]
def start : GlobalState 4 String X := ([], protocol script)
def net := initial (fun r => endpoint r script)

theorem related : Associated start net :=
  associated_initial (form (ms := script) (by decide)) (fun r => projects r script)

def record (m : M) (phase : Phase := .actual) := m.data.globalEntry m.channel phase
def afterHola : GlobalState 4 String X :=
  ([record hello .pending, record hola], protocol [hello, bye, adios])

theorem hola_first : GlobalStep hola.action start afterHola :=
  .commute (.branch .branch) (by unfold Silent.Outside; decide)
    (by unfold Silent.Outside; decide) rfl (.select (.branch .branch) rfl rfl rfl .here rfl)

def afterBoth : GlobalState 4 String X :=
  ([record hello, record hola], protocol [bye, adios])

theorem upgrade : GlobalStep hello.action afterHola afterBoth :=
  .select (.branch .branch) rfl rfl rfl .here rfl

def seen : Ctx X := [hello.data.entry .zero, hola.data.entry .omega]
def received : Config 4 String X :=
  fun r => if r = 2 then (seen, endpoint 2 [bye, adios])
    else if r = 3 then (seen, endpoint 3 [bye, adios]) else net r

theorem receive_hola : ConfigStep hola.action net received := by
  refine ⟨.pre (.head .branch) .here rfl (.act (.head .branch) rfl .here rfl),
    .pre (.head .branch) .here rfl (.act (.head .branch) rfl .here rfl), ?_⟩
  intro r p q
  change r ≠ 2 at p
  change r ≠ 3 at q
  simp [received, p, q]

example : Associated afterHola received := related.after hola_first receive_hola

example : (received 0).1 = [] ∧ (received 1).1 = [] ∧
    (received 2).1 = seen ∧ (received 3).1 = seen := by decide

def finish : GlobalState 4 String X :=
  ([record hello, record hola, record bye, record adios], .end)

private theorem first {m : M} {ms : Script 4 String X} {Γ Δ}
    (ex : expand (record m) Γ = some Δ) :
    GlobalStep m.action (Γ, protocol (m :: ms)) (Δ, protocol ms) :=
  .select (.branch .branch) rfl rfl rfl .here ex

private theorem skip {m : M} {ms rest : Script 4 String X} {Γ Θ Δ} {a : Action 4 String X}
    (p : Silent.Outside a.sender m.channel) (q : Silent.Outside a.receiver m.channel)
    (ex : expand (record m .pending) Γ = some Θ)
    (sub : GlobalStep a (Θ, protocol ms) (Δ, protocol rest)) :
    GlobalStep a (Γ, protocol (m :: ms)) (Δ, protocol (m :: rest)) :=
  .commute (.branch .branch) p q ex sub

def schedules := [[hello, hola, bye, adios], [hello, hola, adios, bye],
  [hello, bye, hola, adios], [hola, hello, bye, adios],
  [hola, hello, adios, bye], [hola, adios, hello, bye]]

theorem all_schedules {ms} (mem : ms ∈ schedules) :
    Run GlobalStep (ms.map Message.action) start finish := by
  simp [schedules] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [List.map_cons, List.map_nil, start, script, finish]
    repeat' first
      | apply Run.cons
      | exact Run.empty
      | exact first rfl
      | apply skip <;> first | (unfold Silent.Outside; decide) | rfl | skip

theorem endpoints {ms} (mem : ms ∈ schedules) :
    ∃ t, Run ConfigStep (ms.map Message.action) net t ∧ Associated finish t :=
  related.run (all_schedules mem)

private theorem cons {m : M} {ms : Script 4 String X} {D}
    (ok : Payload.check D m.data) (next : Checks (extend D m.data) (protocol ms)) :
    Checks D (protocol (m :: ms)) := by
  refine .branch (.branch .branch) ?_ ?_
  · intro _ _ _ sel
    obtain ⟨_, eq, _⟩ := Silent.singleton sel
    cases eq
    exact ok
  · intro _ _ _ sel
    obtain ⟨_, eq, rfl⟩ := Silent.singleton sel
    cases eq
    exact next

theorem wf : WellFormed start := by
  refine ⟨⟨related.form, related.reserved, ?_⟩, fun r => ⟨_, projects r script⟩⟩
  change Checks (declared ([] : World 4 X)) (protocol [hello, hola, bye, adios])
  refine cons ?_ (cons ?_ (cons ?_ (cons ?_ (.stop .end))))
  · exact ⟨rfl, trivial⟩
  · exact ⟨.inl ⟨rfl, rfl⟩, rfl⟩
  · exact ⟨trivial, rfl⟩
  · exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩

example : WellFormed afterHola := wf.step hola_first
example : WellFormed afterBoth := (wf.step hola_first).step upgrade

theorem missing_dependency :
    ¬ Checks (declared ([] : World 4 X)) (protocol [hola]) := by
  intro bad
  have hd : Silent.Head (protocol [hola]) cd (.cons hola.label [hola.data] .end .nil) :=
    .branch .branch
  have missing : declared ([] : World 4 X) 0 .int := (bad.child hd .here).1.1
  simp [declared] at missing

end Mpst.Refinement.Hello
