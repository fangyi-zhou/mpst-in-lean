import Mpst.Theory.Synchronous

namespace Mpst.Scribble

abbrev GlobalType := Mpst.Global String String String
abbrev Action := Mpst.Communication String String String

/-- Scoped Scribble control after resolving names and sequencing blocks.
Ordinary transfers and guarded choices remain distinct source constructs. -/
inductive Control where
  | stop
  | transfer (action : Action) (next : Control)
  | choice (sender receiver : String) (distinct : sender ≠ receiver)
      (first : String × List String × Control) (rest : List (String × List String × Control))
  | recursion (body : Control)
  | jump (index : Nat)

namespace Control

abbrev Alternative := String × List String × Control

mutual
  /-- Encode ordinary transfers as singleton selections. -/
  def encode : Control → GlobalType
    | .stop => .end
    | .transfer action next => Global.message action (encode next)
    | .choice p q distinct first rest =>
      .comm p q distinct (encodeAlternative first) (encodeAlternatives rest)
    | .recursion body => .mu (encode body)
    | .jump index => .var index

  def encodeAlternative : Alternative → Global.Alternative String String String
    | (label, sorts, next) => (label, sorts, encode next)

  def encodeAlternatives : List Alternative → List (Global.Alternative String String String)
    | [] => []
    | first :: rest => encodeAlternative first :: encodeAlternatives rest
end

theorem encodeAlternatives_eq_map (alts : List Alternative) :
    encodeAlternatives alts = alts.map encodeAlternative := by
  induction alts with
  | nil => rfl
  | cons first rest ih => simp [encodeAlternatives, ih]

end Control

end Mpst.Scribble
