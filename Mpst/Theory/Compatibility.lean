import Mpst.Theory.AsyncCfsm

/-!
# Multiparty compatibility

These definitions follow Deniélou and Yoshida, ICALP 2013
(<https://arxiv.org/abs/1304.1902>). The local automata are finite, while
their asynchronous product has unbounded queues.
-/

namespace Mpst.Cfsm

variable {n : Nat} {Message : Type}

def Machine.Deterministic {owner : Fin n} (machine : Machine n Message owner) : Prop :=
  ∀ s event t u, machine.Step event s t → machine.Step event s u → t = u

def Machine.Directed {owner : Fin n} (machine : Machine n Message owner) : Prop :=
  ∀ s e f t u, machine.Step e s t → machine.Step f s u →
    e.direction = f.direction → e.channel = f.channel

def Machine.NoMixed {owner : Fin n} (machine : Machine n Message owner) : Prop :=
  ∀ s e f t u, machine.Step e s t → machine.Step f s u → e.direction = f.direction

def Machine.Connected {owner : Fin n} (machine : Machine n Message owner) : Prop :=
  ∀ state, ∃ trace, Run machine.Step trace machine.start state

def Machine.Basic {owner : Fin n} (machine : Machine n Message owner) : Prop :=
  machine.Deterministic ∧ machine.Directed ∧ machine.NoMixed

def Basic (system : Network n Message) : Prop := ∀ owner, (system owner).Basic

/-- Paired sends and receives internal to the machines other than `excluded`.
Neither endpoint of an internal channel may be `excluded`. -/
inductive Alternation {system : Network n Message} (excluded : Fin n) :
    Controls system → Controls system → Prop where
  | empty : Alternation excluded state state
  | pair {channel : Channel n} {message : Message} :
      channel.sender ≠ excluded →
      channel.receiver ≠ excluded →
      ControlStep ⟨.send, channel, message⟩ before queued →
      ControlStep ⟨.receive, channel, message⟩ queued consumed →
      Alternation excluded consumed after →
      Alternation excluded before after

/-- The other machines match each requested action with its dual, possibly
after some internal alternations. Matching uses the associated control product,
so an action on a channel to the excluded participant need not inspect a queue. -/
inductive Matches {system : Network n Message} (excluded : Fin n) :
    List (Event n Message) → Controls system → Controls system → Prop where
  | empty : Matches excluded [] state state
  | cons :
      Alternation excluded before ready →
      event.dual.subject ≠ excluded →
      ControlStep event.dual ready matched →
      Matches excluded rest matched after →
      Matches excluded (event :: rest) before after

/-- Definition 4.2. From each stable 1-bounded reachable state every finite
local path must have a match in the control product of the other machines. -/
def MultipartyCompatible (system : Network n Message) : Prop :=
  2 ≤ n ∧
  ∀ state : Configuration system, OneBoundedStable state →
    ∀ owner trace localEnd, Run (system owner).Step trace (state.controls owner) localEnd →
      ∃ controls, Matches owner trace state.controls controls

theorem Run.append {Action State : Type} {step : Action → State → State → Prop}
    {before middle after : State} {prefixTrace suffixTrace : List Action}
    (first : Run step prefixTrace before middle) (rest : Run step suffixTrace middle after) :
    Run step (prefixTrace ++ suffixTrace) before after := by
  induction first with
  | empty => exact rest
  | cons head _ ih => exact .cons head (ih rest)

/-- The internal alternations used in compatibility can run with FIFO queues
under bound one, starting and ending with empty channels. -/
theorem Alternation.oneBoundedRun {system : Network n Message} {owner : Fin n}
    {before after : Controls system} (path : Alternation owner before after) :
    ∃ trace, Run (BoundedStep 1) trace
      (⟨before, emptyQueues⟩ : Configuration system) ⟨after, emptyQueues⟩ := by
  induction path with
  | empty => exact ⟨[], .empty⟩
  | pair _ _ send recv _ ih =>
    obtain ⟨trace, tail⟩ := ih
    exact ⟨_, (control_pair_is_one_bounded _ _ send recv).append tail⟩

end Mpst.Cfsm
