import Mpst.Scribble.Token

namespace Mpst.Scribble

/-- A production relates exactly the tokens it consumes to its AST value. -/
def Grammar (α : Type) := List Token → α → Prop

namespace Grammar

variable {α β : Type}

instance : Monad Grammar where
  pure value := fun tokens result => tokens = [] ∧ result = value
  bind first next := fun tokens result =>
    ∃ left right value, tokens = left ++ right ∧ first left value ∧ next value right result

def either (left right : Grammar α) : Grammar α :=
  fun tokens value => left tokens value ∨ right tokens value

inductive Many (item : Grammar α) : Grammar (List α) where
  | nil : Many item [] []
  | cons : item tokens value → Many item rest values →
      Many item (tokens ++ rest) (value :: values)

def optional (item : Grammar α) : Grammar (Option α) :=
  either (pure none) (some <$> item)

def terminal (kind : TokenKind) : Grammar Unit :=
  fun tokens _ => ∃ pos, tokens = [⟨kind, pos⟩]

abbrev keyword (text : String) : Grammar Unit := terminal (.word text)
abbrev symbol (text : String) : Grammar Unit := terminal (.symbol text)

def separated (separator : String) (item : Grammar α) : Grammar (List α) := do
  let first ← item
  let rest ← Many (symbol separator *> item)
  pure (first :: rest)

def parens (inner : Grammar α) : Grammar α :=
  symbol "(" *> inner <* symbol ")"

def simpleName : Grammar Identifier := fun tokens name =>
  tokens = [⟨.word name.text, name.pos⟩] ∧
  name.text ∉ reservedWords ∧
  ∃ initial rest, name.text.toList = initial :: rest ∧
    identifierStart initial = true ∧ rest.all identifierRest = true

def qualifiedName : Grammar Identifier := do
  let first ← simpleName
  let rest ← Many (symbol "." *> simpleName)
  pure { first with text := String.intercalate "." (first.text :: rest.map (·.text)) }

def quoted : Grammar String :=
  fun tokens value => ∃ pos, tokens = [⟨.quoted value, pos⟩]

def payload : Grammar Payload :=
  either (do
    let name ← simpleName
    symbol ":"
    pure ⟨some name, ← qualifiedName⟩)
    (do pure ⟨none, ← qualifiedName⟩)

def transfer : Grammar Scribble.Interaction := do
  let label ← qualifiedName
  let payloads ← either (pure []) (parens (either (pure []) (separated "," payload)))
  keyword "from"
  let sender ← simpleName
  keyword "to"
  let receivers ← separated "," simpleName
  symbol ";"
  pure (.transfer label payloads sender receivers)

def call : Grammar Scribble.Interaction := do
  keyword "do"
  let target ← qualifiedName
  let roles ← parens (separated "," simpleName)
  symbol ";"
  pure (.call target roles)

def continuation : Grammar Scribble.Interaction := do
  keyword "continue"
  let binder ← simpleName
  symbol ";"
  pure (.continue binder)

private abbrev wordAt (text : String) (pos : Position) : Token := ⟨.word text, pos⟩
private abbrev symbolAt (text : String) (pos : Position) : Token := ⟨.symbol text, pos⟩

mutual
  inductive Interaction : Grammar Scribble.Interaction where
    | transfer : Grammar.transfer tokens value → Interaction tokens value
    | call : Grammar.call tokens value → Interaction tokens value
    | continuation : Grammar.continuation tokens value → Interaction tokens value
    | recursion : simpleName nameTokens binder → Block bodyTokens body →
        Interaction (wordAt "rec" pos :: (nameTokens ++ bodyTokens)) (.recursion binder body)
    | choice : simpleName nameTokens chooser → Branches branchTokens branches →
        Interaction (wordAt "choice" choicePos :: wordAt "at" atPos ::
          (nameTokens ++ branchTokens)) (.choice chooser branches)

  inductive Block : Grammar (List Scribble.Interaction) where
    | braced : Sequence bodyTokens body →
        Block (symbolAt "{" openPos :: (bodyTokens ++ [symbolAt "}" closePos])) body

  inductive Sequence : Grammar (List Scribble.Interaction) where
    | nil : Sequence [] []
    | cons : Interaction firstTokens first → Sequence restTokens rest →
        Sequence (firstTokens ++ restTokens) (first :: rest)

  inductive Branches : Grammar (List (List Scribble.Interaction)) where
    | single : Block tokens body → Branches tokens [body]
    | cons : Block firstTokens first → Branches restTokens rest →
        Branches (firstTokens ++ wordAt "or" pos :: restTokens) (first :: rest)
end

def protocolHeader : Grammar Unit :=
  either (keyword "global" *> keyword "protocol")
    (either (keyword "global") (keyword "protocol"))

def protocol : Grammar Protocol := do
  protocolHeader
  let name ← simpleName
  let roles ← parens (separated "," (keyword "role" *> simpleName))
  let body ← Block
  pure ⟨name, roles, body⟩

def moduleHeader : Grammar Identifier :=
  keyword "module" *> qualifiedName <* symbol ";"

def importDecl : Grammar Import := do
  keyword "import"
  let target ← qualifiedName
  let alias ← optional (keyword "as" *> simpleName)
  symbol ";"
  pure ⟨target, alias⟩

def externalDecl : Grammar External := do
  let isSignature ← either (keyword "sig" *> pure true) (keyword "type" *> pure false)
  let schema ← symbol "<" *> simpleName <* symbol ">"
  let externalName ← quoted
  let source ← keyword "from" *> quoted
  let alias ← keyword "as" *> simpleName
  symbol ";"
  pure ⟨isSignature, schema, externalName, source, alias⟩

/-- The token-level grammar for a complete document, including declaration order. -/
def document : Grammar Document := do
  let name ← optional moduleHeader
  let imports ← Many importDecl
  let externals ← Many externalDecl
  let protocols ← Many protocol
  pure ⟨name, imports, externals, protocols⟩

end Grammar

end Mpst.Scribble
