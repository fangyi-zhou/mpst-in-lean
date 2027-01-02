import Mpst.Scribble.Syntax.LexicalGrammar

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

def terminal (kind : TokenKind) : Grammar Unit :=
  fun tokens _ => ∃ pos, tokens = [⟨kind, pos⟩]

abbrev keyword (text : String) : Grammar Unit := terminal (.word text)
abbrev symbol (text : String) : Grammar Unit := terminal (.symbol text)

def separated (separator : String) (item : Grammar α) : Grammar (List α) := do
  let first ← item
  let rest ← Many (symbol separator *> item)
  pure (first :: rest)

def parens (inner : Grammar α) : Grammar α :=
  symbol "(" *> (inner <* symbol ")")

def simpleName : Grammar Identifier := fun tokens name =>
  ∃ raw, tokens = [⟨.word raw, name.pos⟩] ∧ raw ∉ reservedWords ∧
    IsWord raw ∧ name.text = identifierText raw

def qualifiedTail (first : Identifier) : Grammar Identifier := do
  let rest ← Many (symbol "." *> simpleName)
  pure { first with text := String.intercalate "." (first.text :: rest.map (·.text)) }

def qualifiedName : Grammar Identifier := simpleName >>= qualifiedTail

def quoted : Grammar String :=
  fun tokens value => ∃ pos, tokens = [⟨.quoted value, pos⟩]

def payloadTail (first : Identifier) : Grammar Payload :=
  either (symbol ":" *> (do pure ⟨some first, ← qualifiedName⟩))
    (do pure ⟨none, ← qualifiedTail first⟩)

def payload : Grammar Payload := simpleName >>= payloadTail

def transferPayloads : Grammar (List Payload) :=
  either (parens (either (pure []) (separated "," payload))) (pure [])

def transfer : Grammar Scribble.Interaction := do
  let label ← qualifiedName
  let payloads ← transferPayloads
  keyword "from"
  let sender ← simpleName
  keyword "to"
  let receivers ← separated "," simpleName
  symbol ";"
  pure (.transfer label payloads sender receivers)

def callBody : Grammar Scribble.Interaction := do
  let target ← qualifiedName
  let roles ← parens (separated "," simpleName)
  symbol ";"
  pure (.call target roles)

def call : Grammar Scribble.Interaction :=
  keyword "do" *> callBody

def continuationBody : Grammar Scribble.Interaction := do
  let binder ← simpleName
  symbol ";"
  pure (.continue binder)

def continuation : Grammar Scribble.Interaction :=
  keyword "continue" *> continuationBody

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
  either (keyword "global" *> either (keyword "protocol") (pure ()))
    (keyword "protocol")

def auxiliary : Grammar Bool :=
  either (keyword "aux" *> pure true) (pure false)

def protocol : Grammar Protocol := do
  let isAux ← auxiliary
  protocolHeader
  let name ← simpleName
  let roles ← parens (separated "," (keyword "role" *> simpleName))
  let body ← Block
  pure ⟨name, roles, body, isAux⟩

def moduleBody : Grammar (Option Identifier) :=
  some <$> (qualifiedName <* symbol ";")

def moduleHeader : Grammar (Option Identifier) :=
  either (keyword "module" *> moduleBody) (pure none)

def importAlias : Grammar (Option Identifier) :=
  either (keyword "as" *> (some <$> simpleName)) (pure none)

def importBody : Grammar Import := do
  let target ← qualifiedName
  let alias ← importAlias
  symbol ";"
  pure ⟨target, alias⟩

def importDecl : Grammar Import := keyword "import" *> importBody

def externalKind : Grammar Bool :=
  either (keyword "sig" *> pure true) (keyword "type" *> pure false)

def externalDecl : Grammar External := do
  let isSignature ← externalKind
  symbol "<"
  let schema ← simpleName
  symbol ">"
  let externalName ← quoted
  keyword "from"
  let source ← quoted
  keyword "as"
  let alias ← simpleName
  symbol ";"
  pure ⟨isSignature, schema, externalName, source, alias⟩

/-- The token-level grammar for a complete document, including declaration order. -/
def document : Grammar Document := do
  let name ← moduleHeader
  let imports ← Many importDecl
  let externals ← Many externalDecl
  let protocols ← Many protocol
  pure ⟨name, imports, externals, protocols⟩

/-- A complete source document derives its AST through the lexical and token grammars. -/
def source (text : String) (result : Document) : Prop :=
  ∃ tokens eof, LexicalGrammar.Scan text.toList {} tokens eof ∧ document tokens result

end Grammar

end Mpst.Scribble
