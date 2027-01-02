import Mpst.CrashStop.Async.Projection.Projection
import Mpst.Scoped.Async.Association.Queues.Balanced
import Mpst.Scoped.Syntax.Variables

namespace Mpst.CrashStop.Async.Protocol

variable {n depth : Nat} {Label SortName : Type}

abbrev Failed (n : Nat) := Fin n → Bool

def atIndex : Nat → Menu n Label SortName depth → Option (Runtime n Label SortName depth)
  | _, .nil => none
  | 0, .cons _ _ g _ => some g
  | j+1, .cons _ _ _ rest => atIndex j rest

def recoveryIndex : Menu n Label SortName depth → Option Nat
  | .nil => none
  | .cons none _ _ _ => some 0
  | .cons (some _) _ _ rest => (recoveryIndex rest).map Nat.succ

def mark (f : Failed n) (r : Fin n) := replaceAt f r true

open Scoped.Async.Association (hasParticipant)

def collapse (f : Failed n) (g : Runtime n Label SortName depth) : Runtime n Label SortName depth :=
  if (List.finRange n).any (fun r => !f r && hasParticipant r g) ||
      (List.finRange depth).any g.usesVar then g else .end

/- Definition 5. The failure set supplies the dagger annotations. A receiver
   failure drops an in-flight prefix, retaining its selected continuation. -/
mutual
  def remove (f : Failed n) (r : Fin n) : {d : Nat} →
      Runtime n Label SortName d → Option (Runtime n Label SortName d)
    | _, .end => some .end
    | _, .var i => some (.var i)
    | _, .mu body => return collapse (mark f r) (.mu (← remove f r body))
    | _, .branch phase l sorts first rest => do
      let next ← remove f r first
      let tail ← removeRest f r rest
      let menu := Scoped.Branches.cons l sorts next tail
      match phase with
      | .ready c =>
        if r = c.sender then
          let j ← recoveryIndex menu
          if f c.receiver then atIndex j menu
          else return .branch (.pending c j) l sorts next tail
        else return .branch phase l sorts next tail
      | .pending c j =>
        if r = c.receiver then atIndex j menu
        else return .branch phase l sorts next tail

  def removeRest (f : Failed n) (r : Fin n) : {d : Nat} →
      Menu n Label SortName d → Option (Menu n Label SortName d)
    | _, .nil => some .nil
    | _, .cons l sorts first rest => return .cons l sorts (← remove f r first) (← removeRest f r rest)
end

/-- Invert successful removal without splitting into impossible failure cases. -/
theorem remove_mu_inv {f : Failed n} {r : Fin n}
    {body : Runtime n Label SortName (depth+1)} {h}
    (cut : remove f r (.mu body) = some h) :
    ∃ u, remove f r body = some u ∧ collapse (mark f r) (.mu u) = h := by
  simpa only [remove, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] using cut

theorem remove_cons_inv {f : Failed n} {r : Fin n} {l args}
    {g : Runtime n Label SortName depth} {gs hs}
    (cut : removeRest f r (.cons l args g gs) = some hs) :
    ∃ u, remove f r g = some u ∧ ∃ us, removeRest f r gs = some us ∧
      Scoped.Branches.cons l args u us = hs := by
  simpa only [removeRest, Option.bind_eq_bind, Option.bind_eq_some_iff,
    Option.pure_def, Option.some.injEq] using cut

inductive PendingRule where
  | allBranches
  | selectedOnly

def subject : Action n Label SortName → Fin n
  | .send c _ => c.sender
  | .recv c _ | .detect c => c.receiver
  | .crash r => r

def after (f : Failed n) : Action n Label SortName → Failed n
  | .crash r => mark f r
  | _ => f

variable (rule : PendingRule) (R : Fin n → Prop) (f : Failed n)

local notation "G" => Runtime n Label SortName 0
local notation "M" => Menu n Label SortName 0

/- Figure 7. The annotation after a transition is determined by its action.
   The two policies differ only in the premise of GR-Ctx-ii. -/
mutual
  inductive Move : Action n Label SortName → G → G → Prop where
    | send {c : Scoped.Channel (Fin n)} :
        f c.receiver = false →
        Scoped.Async.At (some l) sorts next j (.cons first args g gs) →
        Move (.send (channel c) (l, sorts)) (.branch (.ready c) first args g gs)
          (.branch (.pending c j) first args g gs)
    | loss {c : Scoped.Channel (Fin n)} :
        f c.receiver = true →
        Scoped.Async.At (some l) sorts next j (.cons first args g gs) →
        Move (.send (channel c) (l, sorts)) (.branch (.ready c) first args g gs) next
    | recv {c : Scoped.Channel (Fin n)} :
        Scoped.Async.At (some l) sorts next j (.cons first args g gs) →
        Move (.recv (channel c) (l, sorts)) (.branch (.pending c j) first args g gs) next
    | detect {c : Scoped.Channel (Fin n)} :
        f c.sender = true → Scoped.Async.At none [] next j (.cons first args g gs) →
        Move (.detect (channel c)) (.branch (.pending c j) first args g gs) next
    | crash {r : Fin n} {g : G} :
        ¬ R r → f r = false → hasParticipant r g →
        (∀ body, g ≠ .mu body) → remove f r g = some h → Move (.crash r) g h
    | unfold : Move e (Scoped.Term.unfold body) h → Move e (.mu body) h
    | ready {c : Scoped.Channel (Fin n)} :
        subject e ≠ c.sender → subject e ≠ c.receiver →
        All e (.cons l sorts g gs) (.cons l sorts h hs) →
        Move e (.branch (.ready c) l sorts g gs) (.branch (.ready c) l sorts h hs)
    | pending {c : Scoped.Channel (Fin n)} :
        subject e ≠ c.receiver →
        rule = .allBranches → All e (.cons l sorts g gs) (.cons l sorts h hs) →
        Move e (.branch (.pending c j) l sorts g gs) (.branch (.pending c j) l sorts h hs)
    | selected {c : Scoped.Channel (Fin n)} :
        subject e ≠ c.receiver →
        rule = .selectedOnly → One e j (.cons l sorts g gs) (.cons l sorts h hs) →
        Move e (.branch (.pending c j) l sorts g gs) (.branch (.pending c j) l sorts h hs)

  inductive All : Action n Label SortName → M → M → Prop where
    | nil : All e .nil .nil
    | cons : Move e g h → All e gs hs → All e (.cons l sorts g gs) (.cons l sorts h hs)

  inductive One : Action n Label SortName → Nat → M → M → Prop where
    | here : Move e g h → One e 0 (.cons l sorts g rest) (.cons l sorts h rest)
    | there : One e i gs hs → One e (i+1) (.cons l sorts g gs) (.cons l sorts g hs)
end

def transition (e : Action n Label SortName) (s t : Failed n × G) :=
  Move rule R s.1 e s.2 t.2 ∧ t.1 = after s.1 e

end Mpst.CrashStop.Async.Protocol
