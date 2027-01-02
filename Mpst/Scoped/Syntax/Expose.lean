import Mpst.Scoped.Syntax.Term

namespace Mpst.Scoped.Term

variable {Guard Label SortName : Type} {depth : Nat}

local notation "T" => Term Guard Label SortName depth

/-- Unfold the leading recursion binders to expose the first branch or end. -/
inductive Exposes : T → T → Prop where
  | end : Exposes .end .end
  | branch : Exposes (.branch action label sorts next rest) (.branch action label sorts next rest)
  | unfold : Exposes body.unfold head → Exposes (.mu body) head

theorem Exposes.unique {before head other : T} (left : Exposes before head)
    (right : Exposes before other) : head = other := by
  induction left generalizing other with
  | «end» => cases right; rfl
  | branch => cases right; rfl
  | unfold _ ih =>
    cases right with
    | unfold exposed => exact ih exposed

end Mpst.Scoped.Term
