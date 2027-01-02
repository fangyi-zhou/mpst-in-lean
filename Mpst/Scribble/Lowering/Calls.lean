import Mpst.Scribble.Syntax.Ast

namespace Mpst.Scribble.Calls

private abbrev Block := List Interaction
private abbrev Names := List (String × String)

private structure Frame where
  protocol : String
  arguments : List String
  binder : Identifier
  returns : Nat

private structure Context where
  roles : Names
  binders : Names
  stack : List Frame
  -- Number of outstanding suffixes. A jump may not discard any of them.
  returns : Nat

private structure Supply where
  next : Nat := 0
  used : List String := []

private abbrev Expand := StateT Supply (Except Diagnostic)

private def fresh (id : Identifier) : Expand Identifier := do
  let n := (← get).next
  modify fun s => { s with next := n + 1 }
  -- '$' is outside the identifier alphabet. Positions remain source positions.
  return { id with text := s!"{id.text}${n}" }

private def lookup (names : Names) (kind : String) (id : Identifier) : Expand Identifier := do
  let some (_, text) := names.find? (·.1 == id.text)
    | throw ⟨id.pos, s!"{kind} '{id.text}'"⟩
  return { id with text }

private def role (ctx : Context) := lookup ctx.roles "undeclared role"

private def instantiate (decl : Protocol) (actuals : List String) (stack : List Frame)
    (returns : Nat) (binder : Identifier) : Context :=
  let frame := { protocol := decl.name.text, arguments := actuals, binder, returns : Frame }
  ⟨(decl.roles.map (·.text)).zip actuals, [], frame :: stack, returns⟩

private def bindIfUsed (binder : Identifier) (body : Block) : Expand Block := do
  if (← get).used.contains binder.text then return [.recursion binder body]
  return body

/-- First expand calls without moving any continuations. Recursive instances
are keyed by both the declaration and the ordered actual role tuple. -/
private def inlineBlock (decls : List Protocol) : Nat → Context → Block → Expand Block
  | _, _, [] => pure []
  | 0, _, _ :: _ => throw ⟨{}, "call expansion exceeded the declaration bound"⟩
  | fuel+1, ctx, item :: rest => do
    let here := if rest.isEmpty then ctx else { ctx with returns := ctx.returns + 1 }
    let first : Block ← match item with
      | .transfer l ps sender receivers => do
        pure [.transfer l ps (← role ctx sender) (← receivers.mapM (role ctx))]
      | .choice chooser branches => do
        let p ← role ctx chooser
        pure [.choice p (← branches.mapM (inlineBlock decls fuel here))]
      | .recursion binder body => do
        -- A caller may resume after this helper. Within the declaration
        -- itself an explicit recursion must still end its enclosing sequence.
        unless ctx.stack.head?.any (·.returns == here.returns) do
          throw ⟨binder.pos, "recursion with a following continuation is not supported"⟩
        let id ← fresh binder
        let inner := { here with binders := (binder.text, id.text) :: ctx.binders }
        pure [.recursion id (← inlineBlock decls fuel inner body)]
      | .continue binder => do
        unless rest.isEmpty do throw ⟨binder.pos, "continue must end its block"⟩
        pure [.continue (← lookup ctx.binders "unbound recursion variable" binder)]
      | .call target args => do
        let some decl := decls.find? (·.name.text == target.text)
          | throw ⟨target.pos, s!"unknown protocol '{target.text}'"⟩
        unless decl.roles.length == args.length do
          throw ⟨target.pos, s!"'{target.text}' expects {decl.roles.length} roles, got {args.length}"⟩
        let actuals := (← args.mapM (role ctx)).map (·.text)
        unless actuals.Nodup do throw ⟨target.pos, s!"duplicate role argument to '{target.text}'"⟩
        if let some frame := ctx.stack.find? (fun f =>
            f.protocol == target.text && f.arguments == actuals) then
          unless frame.returns == here.returns do
            throw ⟨target.pos, s!"non-tail recursive call to '{target.text}' would discard a continuation"⟩
          modify fun s => { s with used := frame.binder.text :: s.used }
          pure [.continue { frame.binder with pos := target.pos }]
        else
          let binder ← fresh target
          let child := instantiate decl actuals ctx.stack here.returns binder
          bindIfUsed binder (← inlineBlock decls fuel child decl.body)
    return first ++ (← inlineBlock decls fuel ctx rest)

mutual
  private def contains (test : Interaction → Bool) : Block → Bool
    | [] => false
    | item :: rest =>
      test item || (match item with
        | .recursion _ body => contains test body
        | .choice _ arms => inArms test arms
        | _ => false) || contains test rest

  private def inArms (test : Interaction → Bool) : List Block → Bool
    | [] => false
    | arm :: rest => contains test arm || inArms test rest
end

mutual
  /-- Place the caller's suffix on normal exits only. Fresh binders ensure
  a continuation from the caller cannot be captured by a callee's loop. -/
  private def splice : Block → Block → Except Diagnostic Block
    | [], after => pure after
    | .transfer l ps p qs :: rest, after => do
      return .transfer l ps p qs :: (← splice rest after)
    | .continue i :: [], _ => pure [.continue i]
    | .continue i :: _ :: _, _ => throw ⟨i.pos, "continue must end its block"⟩
    | .recursion i body :: rest, after => do
      let suffix ← splice rest after
      return [.recursion i (← splice body suffix)]
    | .choice p arms :: rest, after => do
      let suffix ← splice rest after
      -- Preserve sharing unless a binder in a branch needs the suffix inside it.
      unless inArms (fun i => i matches .recursion ..) arms do
        return .choice p arms :: suffix
      return [.choice p (← spliceArms p arms suffix)]
    | .call p _ :: _, _ => throw ⟨p.pos, "unexpanded protocol call"⟩

  private def spliceArms (p : Identifier) : List Block → Block → Except Diagnostic (List Block)
    | [], _ => pure []
    | [] :: _, _ => throw ⟨p.pos, "each choice branch must start with a message"⟩
    | arm :: arms, after => do
      return (← splice arm after) :: (← spliceArms p arms after)
end

mutual
  def blockCount : Block → Nat
    | [] => 0
    | .choice _ arms :: rest => 1 + armsSize arms + blockCount rest
    | .recursion _ body :: rest => 1 + blockCount body + blockCount rest
    | _ :: rest => 1 + blockCount rest

  private def armsSize : List Block → Nat
    | [] => 0
    | arm :: rest => blockCount arm + armsSize rest
end

def expand (decls : List Protocol) (p : Protocol) : Except Diagnostic Protocol := do
  unless contains (fun i => i matches .call ..) p.body do return p
  let args := p.roles.map (·.text)
  -- Each active instance is distinct. A declaration of arity k has at
  -- most n^k instantiations over the n roles of the public entry point.
  let budget := decls.foldl (fun n q =>
    n + args.length ^ q.roles.length * (blockCount q.body + 1)) 1
  let run : Expand Block := do
    let binder ← fresh p.name
    let root := instantiate p args [] 0 binder
    bindIfUsed binder (← inlineBlock decls budget root p.body)
  let (body, _) ← run.run {}
  return { p with body := ← splice body [] }

end Mpst.Scribble.Calls
