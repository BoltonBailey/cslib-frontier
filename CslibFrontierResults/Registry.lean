/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: local-only (result registry tooling)

public meta import Lean

/-!
# Checked declarations for the result registry

`register_result` stores human-readable result and source metadata alongside resolved Lean
identifiers. Ordinary name resolution provides editor navigation and compilation failures for
missing imports and declarations. Source theorem names/numbers and section/page locators are
separate fields; `unverified` marks information not yet collected from the cited source.

Optional fields record independent formulations (`original := true`, allowing empty or omitted
`sources`), cross-module corollary theorems (`corollaries := [...]`), and explicit source-review
provenance (`review` and `reviewNote`; agent review is never recorded as `humanReviewed`), while
capturing the declaring registry file and line number automatically.

The command rejects private names, non-propositions and duplicate IDs or primary theorem
references. The existing compiled-output audit additionally checks original theorem kind: under
Lean's module system an imported theorem and an unexposed proof definition can both appear as
axioms in the exported environment. Bibliography keys are validated against `references.bib` by CI.
-/

public meta section

namespace CslibFrontierResults

open Lean Elab Command

/-- Provenance tier of source verification for a registered result.
Agent review is never reported as human review (`AGENTS.md`, Review cycle). -/
inductive ReviewStatus where
  /-- Citation copied from repository documentation without a separate source check. -/
  | recorded
  /-- Statement and opened definitions checked against the source by a non-author agent. -/
  | agentReviewed
  /-- Statement and opened definitions checked against the source by an outside-fleet agent. -/
  | externalAgentReviewed
  /-- Statement and opened definitions verified against the source by a human reviewer. -/
  | humanReviewed
  deriving Inhabited, BEq, DecidableEq, Repr

/-- Canonical wire identifier emitted in generated registry JSON. -/
def ReviewStatus.asString : ReviewStatus → String
  | .recorded => "recorded"
  | .agentReviewed => "agent_reviewed"
  | .externalAgentReviewed => "external_agent_reviewed"
  | .humanReviewed => "human_reviewed"

/-- A citation recorded from repository documentation, without claiming a new source audit. -/
structure Source where
  /-- Key in the authoritative bibliography. -/
  bibKey : String
  /-- The source theorem's name or number, if collected. -/
  sourceTheorem : Option String
  /-- Additional section/page locator, if collected. -/
  locator : Option String
  deriving Inhabited

/-- One named result group; declaration names and their defining modules are elaborated. -/
structure Entry where
  /-- Stable registry identifier. -/
  id : String
  /-- Human-readable result title. -/
  title : String
  /-- Subject classification. -/
  topic : String
  /-- Defining module shared by the primary registered declarations. -/
  moduleName : Name
  /-- Fully resolved primary declaration identifiers. -/
  theorems : Array Name
  /-- Optional related or corollary theorems paired with their defining modules. -/
  corollaries : Array (Name × Name) := #[]
  /-- Source correspondences, or optional background references when `original` is true. -/
  sources : Array Source
  /-- Whether the entry claims no external endpoint. This flag makes no claim of novelty. -/
  original : Bool := false
  /-- Explicit source-review provenance tier; never `.humanReviewed` for agent checks. -/
  review : ReviewStatus := .recorded
  /-- Reviewer, date, pinned source version or review link backing `review`. -/
  reviewNote : String := ""
  /-- Repository-relative path of the registry module declaring this entry. -/
  registryFile : String := ""
  /-- 1-based line number of the `register_result` command in `registryFile`. -/
  registryLine : Nat := 1
  /-- Hypotheses, model and quantitative limitations. -/
  scope : String
  deriving Inhabited

/-- Registry records persist across ordinary imports. -/
initialize entries : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun imported => imported.foldl (· ++ ·) #[]
  }

/-- Optional source information must be explicit, rather than omitted or guessed. -/
declare_syntax_cat resultSourceInfo
/-- A recorded source theorem identifier or locator. -/
syntax str : resultSourceInfo
/-- Source information that has not yet been collected. -/
syntax "unverified" : resultSourceInfo

/-- A bibliography key, source theorem name/number, and additional locator. -/
declare_syntax_cat resultSource
/-- A structured source citation with independently recorded identifier and locator. -/
syntax "{" "paper" ":=" ident "," "theorem" ":=" resultSourceInfo
  "," "locator" ":=" resultSourceInfo "}" : resultSource

/-- Source-review provenance literal accepted in `register_result` (`foo` or `.foo`). -/
declare_syntax_cat resultReviewStatus
/-- Bare review-status identifier (`recorded`, `agentReviewed`, `externalAgentReviewed`,
`humanReviewed`). -/
syntax ident : resultReviewStatus
/-- Dotted review-status identifier (`.recorded`, `.agentReviewed`, `.externalAgentReviewed`,
`.humanReviewed`). -/
syntax "." ident : resultReviewStatus

/-- Optional metadata clause in a `register_result` declaration. -/
declare_syntax_cat resultOptField
/-- Marks an independent formulation (`sources` may then be empty or omitted). -/
syntax "original" ":=" ident : resultOptField
/-- Optional public corollary theorems (which may reside in other modules). -/
syntax "corollaries" ":=" "[" ident,* "]" : resultOptField
/-- Explicit source-review provenance tier. -/
syntax "review" ":=" resultReviewStatus : resultOptField
/-- Provenance note naming the reviewer, date, pinned source or review link. -/
syntax "reviewNote" ":=" str : resultOptField

/-- A human-readable result whose theorem identifiers are checked by elaboration. -/
syntax (name := registerResult) "register_result " str "where"
  "title" ":=" str "topic" ":=" str
  ("original" ":=" ident)?
  ("sources" ":=" "[" resultSource,* "]")?
  "theorems" ":=" "[" ident,* "]"
  (resultOptField)*
  "scope" ":=" str
  (resultOptField)* : command

private def sourceInfo : Syntax → CommandElabM (Option String)
  | `(resultSourceInfo| unverified) => pure none
  | `(resultSourceInfo| $value:str) => do
    if value.getString.trimAscii.isEmpty then
      throwErrorAt value "source information must be nonempty or unverified"
    pure (some value.getString)
  | _ => throwUnsupportedSyntax

private def parseSource : Syntax → CommandElabM Source
  | `(resultSource| { paper := $key:ident, theorem := $number:resultSourceInfo,
      locator := $sourceLoc:resultSourceInfo }) => do
    pure ⟨key.getId.toString, ← sourceInfo number, ← sourceInfo sourceLoc⟩
  | _ => throwUnsupportedSyntax

private def parseBool (stx : TSyntax `ident) : CommandElabM Bool :=
  match stx.getId with
  | `true => pure true
  | `false => pure false
  | _ => throwErrorAt stx "expected `true` or `false` for `original`"

private def parseReviewName (stx : Syntax) : Name → CommandElabM ReviewStatus
  | `recorded => pure .recorded
  | `agentReviewed => pure .agentReviewed
  | `externalAgentReviewed => pure .externalAgentReviewed
  | `humanReviewed => pure .humanReviewed
  | other => throwErrorAt stx
      "unknown review status `{other}`; expected recorded, agentReviewed, externalAgentReviewed \
        or humanReviewed"

private def parseReviewStatus : Syntax → CommandElabM ReviewStatus
  | `(resultReviewStatus| $id:ident) => parseReviewName id id.getId
  | `(resultReviewStatus| .$id:ident) => parseReviewName id id.getId
  | _ => throwUnsupportedSyntax

private def normalizeRegistryFile (raw : String) : String :=
  let posix := (raw.replace "\\" "/").dropPrefix "./" |>.toString
  let byResults := posix.splitOn "CslibFrontierResults/"
  if byResults.length > 1 then
    "CslibFrontierResults/" ++ byResults.getLast!
  else
    let byTests := posix.splitOn "CslibFrontierTests/"
    if byTests.length > 1 then
      "CslibFrontierTests/" ++ byTests.getLast!
    else
      posix

private def resolveImportedProp (env : Environment) (decl : TSyntax `ident) :
    CommandElabM (Name × Name) := do
  let name ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo decl
  if isPrivateName name then
    throwErrorAt decl "private declarations cannot be registered"
  let info ← getConstInfo name
  unless ← liftTermElabM <| Meta.isProp info.type do
    throwErrorAt decl "registered declarations must be propositions"
  let some index := env.getModuleIdxFor? name
    | throwErrorAt decl "register an imported declaration, not a local declaration"
  pure (name, env.header.moduleNames[index.toNat]!)

/-- Elaborate a `register_result` entry and record it in `entries`. -/
@[command_elab registerResult] def elabRegisterResult : CommandElab
  | `(register_result $id:str where
      title := $resultTitle:str topic := $resultTopic:str
      $[original := $origLead:ident]?
      $[sources := [$sourceList:resultSource,*]]?
      theorems := [$declList:ident,*]
      $preOpts:resultOptField*
      scope := $resultScope:str
      $postOpts:resultOptField*) => do
    let env ← getEnv
    let previous := entries.getState env
    let idValue := id.getString
    unless !idValue.isEmpty && idValue.toList.all (fun c =>
        ('a' ≤ c && c ≤ 'z') || c.isDigit || c == '-') &&
        (idValue.splitOn "-").all (!·.isEmpty) do
      throwErrorAt id "result ID must contain lowercase letters, digits or hyphens"
    if previous.any (·.id == idValue) then
      throwErrorAt id "duplicate result ID: {idValue}"
    for field in #[resultTitle, resultTopic, resultScope] do
      if field.getString.trimAscii.isEmpty then
        throwErrorAt field "result metadata must be nonempty"
    let mut isOriginal := false
    let mut origSeen := false
    if let some b := origLead then
      isOriginal ← parseBool b
      origSeen := true
    let mut corStx : Array (TSyntax `ident) := #[]
    let mut corSeen := false
    let mut reviewStatus : ReviewStatus := .recorded
    let mut reviewSeen := false
    let mut revNoteVal := ""
    let mut noteSeen := false
    for opt in preOpts ++ postOpts do
      match opt with
      | `(resultOptField| original := $b:ident) =>
        if origSeen then throwErrorAt opt "duplicate result field: original"
        isOriginal ← parseBool b
        origSeen := true
      | `(resultOptField| corollaries := [$cors:ident,*]) =>
        if corSeen then throwErrorAt opt "duplicate result field: corollaries"
        corStx := cors.getElems
        corSeen := true
      | `(resultOptField| review := $rev:resultReviewStatus) =>
        if reviewSeen then throwErrorAt opt "duplicate result field: review"
        reviewStatus ← parseReviewStatus rev
        reviewSeen := true
      | `(resultOptField| reviewNote := $note:str) =>
        if noteSeen then throwErrorAt opt "duplicate result field: reviewNote"
        if !note.getString.isEmpty && note.getString.trimAscii.isEmpty then
          throwErrorAt note "result metadata must be nonempty"
        revNoteVal := note.getString
        noteSeen := true
      | _ => throwUnsupportedSyntax
    if reviewStatus != .recorded && revNoteVal.trimAscii.isEmpty then
      throwError "non-recorded review status requires a nonempty reviewNote naming the reviewer"
    if declList.getElems.isEmpty then
      throwError "a result needs at least one theorem"
    let mut names : Array Name := #[]
    let mut owner : Option Name := none
    for decl in declList.getElems do
      let (name, moduleName) ← resolveImportedProp env decl
      if names.contains name || previous.any (·.theorems.contains name) then
        throwErrorAt decl "duplicate registered theorem: {name}"
      if let some expected := owner then
        unless expected == moduleName do
          throwErrorAt decl "result declarations must share one defining module"
      owner := some moduleName
      names := names.push name
    let mut corList : Array (Name × Name) := #[]
    for decl in corStx do
      let (name, moduleName) ← resolveImportedProp env decl
      if names.contains name || corList.any (·.1 == name) then
        throwErrorAt decl "duplicate corollary theorem: {name}"
      corList := corList.push (name, moduleName)
    let rawSources := match sourceList with
      | some elems => elems.getElems
      | none => #[]
    let references ← rawSources.mapM parseSource
    if !isOriginal && references.isEmpty then
      throwError "a recorded result needs a source reference"
    let mut keys : Array String := #[]
    for reference in references do
      if keys.contains reference.bibKey then
        throwError "duplicate source reference: {reference.bibKey}"
      keys := keys.push reference.bibKey
    let registryFile := normalizeRegistryFile (← getFileName)
    let fileMap ← getFileMap
    let ref ← getRef
    let registryLine := match ref.getPos? <|> id.raw.getPos? with
      | some pos => (fileMap.toPosition pos).line
      | none => 1
    let entry : Entry := ⟨idValue, resultTitle.getString, resultTopic.getString,
      owner.getD .anonymous, names, corList, references, isOriginal, reviewStatus,
      revNoteVal, registryFile, registryLine, resultScope.getString⟩
    modifyEnv (entries.addEntry · entry)
  | _ => throwUnsupportedSyntax

/-- Generated machine-readable representation consumed by the Python catalogue adapter. -/
def Source.json (source : Source) : Json := Json.mkObj [
  ("bib_key", toJson source.bibKey), ("source_theorem", toJson source.sourceTheorem),
  ("locator", toJson source.locator)]

/-- Module and theorem strings are generated from resolved identifiers, never authored copies. -/
def Entry.json (entry : Entry) : Json := Json.mkObj [
  ("id", toJson entry.id),
  ("title", toJson entry.title),
  ("topic", toJson entry.topic),
  ("module", toJson entry.moduleName.toString),
  ("theorems", toJson (entry.theorems.map Name.toString)),
  ("corollaries", toJson (entry.corollaries.map (·.1.toString))),
  ("corollary_modules", Json.mkObj (entry.corollaries.toList.map fun (n, m) =>
    (n.toString, toJson m.toString))),
  ("sources", Json.arr (entry.sources.map Source.json)),
  ("original", toJson entry.original),
  ("source_review", toJson entry.review.asString),
  ("review_note", toJson entry.reviewNote),
  ("registry_file", toJson entry.registryFile),
  ("registry_line", toJson entry.registryLine),
  ("scope", toJson entry.scope)]

end CslibFrontierResults

end
