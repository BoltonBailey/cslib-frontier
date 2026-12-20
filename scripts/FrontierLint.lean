/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
-- upstream: local-only (project validation tooling)
import Lean

/-!
# Compiled Lean-native linter for cslib-frontier (`frontier_lint`)

Subcommands:
* `frontier_lint tactics [--lib-dir DIR] [--src-dir DIR] [--all] < stdin`
* `frontier_lint dead-code [--lib-dir DIR] [--src-dir DIR] [--all] [--pure-imports] [--import-all-file FILE] < stdin`
* `frontier_lint projections [--lib-dir DIR] [--src-dir DIR] [--all] < stdin`

Reads built `.olean`/`.olean.server`/`.olean.private` and `.ilean` (v6) outputs without
importing target modules, emitting JSONL findings and a final summary line.
-/

open Lean

namespace CslibFrontierScripts.FrontierLint

/-! ## Core: `.olean`/`.ilean` loading, extensions, memoized walks, closures, line index -/
namespace Core

structure Finding where
  rule : String
  path : String
  line : Nat
  message : String
  deriving Inhabited

def Finding.toJson (f : Finding) : Json :=
  Json.mkObj [("rule", Lean.toJson f.rule), ("path", Lean.toJson f.path),
    ("line", Lean.toJson f.line), ("message", Lean.toJson f.message)]

/-- A resolved `.ilean` v6 constant usage (1-based line numbers). -/
structure RefUse where
  constName : String
  line : Nat
  col : Nat
  parentDecl : Name
  deriving Inhabited

/-- Loaded `.olean` + `.ilean` + pre-tokenized source data for one module. -/
structure ModInfo where
  modName : Name
  relPath : String
  exported : ModuleData
  full : ModuleData
  exportedConsts : Std.HashMap Name ConstantInfo
  ranges : NameMap DeclarationRanges
  docDecls : NameSet
  instances : NameSet
  projections : NameSet
  deprecated : NameSet
  extraModUses : Array ExtraModUse
  moduleDocs : Array ModuleDoc
  wramArithDecls : Std.HashSet String
  usesByDecl : Std.HashMap Name (Array RefUse)
  ileanModUses : NameSet
  ileanLocalUses : Std.HashMap Name (Array (Nat × Name))
  hasIlean : Bool
  srcText : String
  rawLines : Array String
  codeLines : Array String
  lineWords : Array (Std.HashSet String)
  fileWords : Std.HashSet String

def hasSub (s sub : String) : Bool :=
  !sub.isEmpty && (s.splitOn sub).length > 1

def dropPrefixStr (s p : String) : String :=
  if s.startsWith p then (s.drop p.length).toString else s

def dropSuffixStr (s p : String) : String :=
  if s.endsWith p then (s.dropEnd p.length).toString else s

def modToRelPath (mod : Name) : String :=
  mod.toString.replace "." "/" ++ ".lean"

def leafStr (s : String) : String :=
  match (s.splitOn ".").reverse with | last :: _ => last | [] => s

def isIdentChar (c : Char) : Bool :=
  c.isAlphanum || c == '_' || c == '\'' || c.val ≥ 0x0370

def isHexDigit (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def matchCharLitEnd? (src : String) (i n : String.Pos.Raw) : Option (String.Pos.Raw × Nat) :=
  let i1 := i.next src
  if !(i1 < n) then none else
  let c1 := i1.get src
  if c1 == '\\' then
    let i2 := i1.next src
    if !(i2 < n) then none else
    let c2 := i2.get src
    if c2 == 'x' || c2 == 'u' then
      let need := if c2 == 'x' then 2 else 4
      Id.run do
        let mut p := i2.next src
        for _ in [0 : need] do
          if !(p < n) || !isHexDigit (p.get src) then return none
          p := p.next src
        if p < n && p.get src == '\'' then return some (p.next src, need + 4)
        else return none
    else if c2 != '\n' then
      let i3 := i2.next src
      if i3 < n && i3.get src == '\'' then some (i3.next src, 4) else none
    else none
  else if c1 != '\'' && c1 != '\n' then
    let i2 := i1.next src
    if i2 < n && i2.get src == '\'' then some (i2.next src, 3) else none
  else none

/-- Strip Lean comments (`-- ...`, `/- ... -/`), string literals, and char literals, preserving line numbers. -/
def stripComments (src : String) : String := Id.run do
  let mut out : String := ""
  let mut i : String.Pos.Raw := 0
  let n := src.rawEndPos
  let mut depth : Nat := 0
  let mut inLine := false
  let mut inStr := false
  let mut prevIdent := false
  while i < n do
    let c := i.get src
    let i1 := i.next src
    let nxt : Option Char := if i1 < n then some (i1.get src) else none
    if inLine then
      if c == '\n' then inLine := false; out := out.push '\n' else out := out.push ' '
      prevIdent := false; i := i1
    else if depth > 0 then
      if c == '/' && nxt == some '-' then depth := depth + 1; out := out ++ "  "; i := i1.next src
      else if c == '-' && nxt == some '/' then depth := depth - 1; out := out ++ "  "; i := i1.next src
      else out := out.push (if c == '\n' then '\n' else ' '); i := i1
      prevIdent := false
    else if inStr then
      if c == '\\' && i1 < n then
        let c1 := i1.get src
        out := out.push ' ' |>.push (if c1 == '\n' then '\n' else ' '); i := i1.next src
      else if c == '"' then inStr := false; out := out.push ' '; i := i1
      else out := out.push (if c == '\n' then '\n' else ' '); i := i1
      prevIdent := false
    else if c == '-' && nxt == some '-' then inLine := true; prevIdent := false; out := out ++ "  "; i := i1.next src
    else if c == '/' && nxt == some '-' then depth := 1; prevIdent := false; out := out ++ "  "; i := i1.next src
    else if c == '"' then inStr := true; prevIdent := false; out := out.push ' '; i := i1
    else if c == '\'' && !prevIdent then
      if let some (nextPos, cnt) := matchCharLitEnd? src i n then
        out := out ++ String.ofList (List.replicate cnt ' ')
        prevIdent := false; i := nextPos
      else
        out := out.push c; prevIdent := isIdentChar c; i := i1
    else out := out.push c; prevIdent := isIdentChar c; i := i1
  return out

/-- Parse `(isPublic, isImportAll, modName)` from a comment-stripped Lean import line. -/
def parseImportLine? (line : String) : Option (Bool × Bool × String) :=
  let toks := (line.splitOn " ").flatMap (·.splitOn "\t")
    |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
  let rec go (isPub : Bool) : List String → Option (Bool × Bool × String)
    | "public" :: rest => go true rest
    | "private" :: rest => go isPub rest
    | "meta" :: rest => go isPub rest
    | "import" :: "all" :: mod :: _ => some (isPub, true, mod)
    | "import" :: mod :: _ => some (isPub, false, mod)
    | _ => none
  go false toks

/-- Extract identifier words from a single line in left-to-right source order. -/
def tokenizeWordList (s : String) : Array String := Id.run do
  let mut ws : Array String := #[]
  let mut i : String.Pos.Raw := 0
  let n := s.rawEndPos
  let mut start : Option String.Pos.Raw := none
  while i < n do
    let c := i.get s
    if isIdentChar c then
      if start.isNone then start := some i
    else if let some st := start then
      ws := ws.push (String.Pos.Raw.extract s st i)
      start := none
    i := i.next s
  if let some st := start then
    ws := ws.push (String.Pos.Raw.extract s st n)
  return ws

/-- Extract all identifier words from a single line in one O(len) pass. -/
def tokenizeWords (s : String) : Std.HashSet String := Id.run do
  let mut ws : Std.HashSet String := {}
  let mut i : String.Pos.Raw := 0
  let n := s.rawEndPos
  let mut start : Option String.Pos.Raw := none
  while i < n do
    let c := i.get s
    if isIdentChar c then
      if start.isNone then start := some i
    else if let some st := start then
      ws := ws.insert (String.Pos.Raw.extract s st i)
      start := none
    i := i.next s
  if let some st := start then
    ws := ws.insert (String.Pos.Raw.extract s st n)
  return ws

def hasWordAt (info : ModInfo) (ln : Nat) (tok : String) : Bool :=
  match info.lineWords[ln - 1]? with | some ws => ws.contains tok | none => false

def parseRanges (spec : String) : Option (Array (Nat × Nat)) :=
  if spec == "*" then none else
  some <| (spec.splitOn ",").toArray.filterMap fun r =>
    match r.splitOn "-" with
    | [a, b] => do pure (← a.toNat?, ← b.toNat?)
    | [a] => a.toNat?.map fun x => (x, x)
    | _ => none

def lineInRanges (ln : Nat) (ranges : Option (Array (Nat × Nat))) : Bool :=
  match ranges with | none => true | some rs => rs.any fun (lo, hi) => lo ≤ ln && ln ≤ hi

def spanInRanges (lo hi : Nat) (ranges : Option (Array (Nat × Nat))) : Bool :=
  match ranges with | none => true | some rs => rs.any fun (a, b) => a ≤ hi && lo ≤ b

def indentOf (s : String) : Nat :=
  s.toList.takeWhile (fun c => c == ' ' || c == '\t') |>.length

def proofIndentOf (s : String) : Nat := Id.run do
  let mut i := 0
  for c in s.toList do
    if c == ' ' || c == '\t' || c == '·' then i := i + 1 else break
  return i

def generatedSuffixes : List String :=
  ["rec", "recOn", "casesOn", "brecOn", "binductionOn", "below", "ibelow", "noConfusion",
    "noConfusionType", "ctorIdx", "toCtorIdx", "ctorElim", "ctorElimType", "mk", "sizeOf_spec",
    "proxyType", "proxyTypeEquiv", "eq_def", "eq_unfold", "injEq", "inj", "induct",
    "induct_unfolding", "mutual_induct", "fun_cases", "fun_cases_unfolding", "congr_simp"]

def isGenerated (n : Name) : Bool :=
  let u := privateToUserName n
  u.isInternalDetail || u.hasMacroScopes ||
    match u with | .str _ s => generatedSuffixes.contains s | _ => false

/-- Extract local `@[wram_arith]` / `attribute [... wram_arith]` decl leaf names from source. -/
def sourceWramArithNames (codeLines : Array String) (lineWords : Array (Std.HashSet String)) :
    Std.HashSet String := Id.run do
  let mut out : Std.HashSet String := {}
  for i in [0 : codeLines.size] do
    if !(lineWords[i]!.contains "wram_arith") then continue
    let ln := codeLines[i]!
    if lineWords[i]!.contains "attribute" && hasSub ln "]" then
      let rest := match ln.splitOn "]" with | _ :: xs => "]".intercalate xs | [] => ""
      for tok in rest.splitOn " " do
        let t := tok.trimAscii.toString
        if !t.isEmpty then out := out.insert (leafStr t)
    else
      for k in [i : min codeLines.size (i + 3)] do
        let l := codeLines[k]!
        for kw in ["def ", "abbrev "] do
          match l.splitOn kw with
          | _ :: rhs :: _ =>
            let nm := (((rhs.trimAscii.toString.splitOn " ").headD "" |>.splitOn "(").headD ""
              |>.splitOn "{").headD "" |>.splitOn ":" |>.headD ""
            if !nm.isEmpty then out := out.insert (leafStr nm)
          | _ => pure ()
  return out

/-- Read all `.olean` parts safely, retaining every `CompactedRegion`. -/
unsafe def readModuleParts (base : System.FilePath) :
    IO (ModuleData × ModuleData × ModuleData × Array CompactedRegion) := do
  let split ← (base.addExtension "private").pathExists
  let server ← (base.addExtension "server").pathExists
  unless split == server do
    throw <| IO.userError s!"incomplete split module outputs for {base}"
  let paths :=
    if split then #[base, base.addExtension "server", base.addExtension "private"] else #[base]
  let parts ← readModuleDataParts paths
  let some (expData, _) := parts[0]? | throw <| IO.userError s!"cannot read {base}"
  unless expData.isModule == split do
    throw <| IO.userError s!"incomplete split module outputs for {base}"
  let some (srvData, _) := parts[if split then 1 else 0]?
    | throw <| IO.userError s!"cannot read server data of {base}"
  let some (fullData, _) := parts[if split then 2 else 0]?
    | throw <| IO.userError s!"cannot read private data of {base}"
  return (expData, srvData, fullData, parts.map (·.2))

structure IleanData where
  hasIlean : Bool := false
  usesByDecl : Std.HashMap Name (Array RefUse) := {}
  usedMods : NameSet := {}
  localUses : Std.HashMap Name (Array (Nat × Name)) := {}

def loadIleanUses (ileanPath : System.FilePath) (selfModStr : String) : IO IleanData := do
  unless ← ileanPath.pathExists do return {}
  try
    let ilean ← Lean.Server.Ilean.load ileanPath
    let mut byDecl : Std.HashMap Name (Array RefUse) := {}
    let mut usedMods : NameSet := {}
    let mut localUses : Std.HashMap Name (Array (Nat × Name)) := {}
    for (ident, info) in ilean.references do
      if let .const modStr constName := ident then
        if !info.usages.isEmpty then
          if modStr == selfModStr then
            let cn := constName.toName
            let mut arr := localUses.getD cn #[]
            for loc in info.usages do
              let parent := if loc.parentDecl.isEmpty then .anonymous else loc.parentDecl.toName
              arr := arr.push (loc.startPosLine + 1, parent)
            localUses := localUses.insert cn arr
          else
            usedMods := usedMods.insert modStr.toName
        for loc in info.usages do
          let parent := if loc.parentDecl.isEmpty then .anonymous else loc.parentDecl.toName
          let u : RefUse := {
            constName, line := loc.startPosLine + 1, col := loc.startPosCharacter, parentDecl := parent
          }
          byDecl := byDecl.insert parent ((byDecl.getD parent #[]).push u)
    let mut sorted : Std.HashMap Name (Array RefUse) := {}
    for (k, v) in byDecl do
      sorted := sorted.insert k (v.qsort fun a b => a.line < b.line || (a.line == b.line && a.col < b.col))
    return { hasIlean := true, usesByDecl := sorted, usedMods, localUses }
  catch _ =>
    return {}

unsafe def loadModInfo (libDir srcDir : System.FilePath) (modName : Name) :
    IO (Option (ModInfo × Array CompactedRegion)) := do
  let modPath := modName.toString.replace "." "/"
  let base := (libDir / System.FilePath.mk modPath).addExtension "olean"
  unless ← base.pathExists do return none
  let (expData, srvData, fullData, regions) ← readModuleParts base
  let mut exportedConsts : Std.HashMap Name ConstantInfo := {}
  for c in expData.constants do exportedConsts := exportedConsts.insert c.name c
  let mut ranges : NameMap DeclarationRanges := {}
  let mut docDecls : NameSet := {}
  let mut instances : NameSet := {}
  let mut projections : NameSet := {}
  let mut deprecated : NameSet := {}
  let mut extraModUses : Array ExtraModUse := #[]
  let mut moduleDocs : Array ModuleDoc := #[]
  let mut wramArithDecls : Std.HashSet String := {}
  for entries in #[expData.entries, srvData.entries, fullData.entries] do
    for (ext, es) in entries do
      let uext := privateToUserName ext
      if ext == `Lean.declRangeExt then
        for e in es do
          let (n, r) := (unsafeCast e : Name × DeclarationRanges)
          ranges := ranges.insert n r
      else if ext == `Lean.docStringExt then
        for e in es do
          docDecls := docDecls.insert (unsafeCast e : Name × String).1
      else if ext == `Lean.projectionFnInfoExt then
        for e in es do projections := projections.insert (unsafeCast e : Name × ProjectionFunctionInfo).1
      else if ext == `Lean.Meta.instanceExtension then
        for e in es do
          let ent := match (unsafeCast e : ScopedEnvExtension.Entry Meta.InstanceEntry) with
            | .global a => a | .scoped _ a => a
          if let some n := ent.globalName? then instances := instances.insert n
      else if ext == `Lean.Linter.deprecatedAttr then
        for e in es do deprecated := deprecated.insert (unsafeCast e : Name × Linter.DeprecationEntry).1
      else if uext == `Lean.extraModUses then
        for e in es do extraModUses := extraModUses.push (unsafeCast e : ExtraModUse)
      else if uext == `Lean.moduleDocExt && moduleDocs.isEmpty then
        for e in es do moduleDocs := moduleDocs.push (unsafeCast e : ModuleDoc)
      else if uext == `Cslib.Tactic.WramOmega.wramArithExt then
        for e in es do
          let ent := (unsafeCast e : ScopedEnvExtension.Entry (Name × UInt8))
          let nm := match ent with | .global p => p.1 | .scoped _ p => p.1
          wramArithDecls := wramArithDecls.insert (leafStr (privateToUserName nm).toString)
  let ileanData ← loadIleanUses ((libDir / System.FilePath.mk modPath).addExtension "ilean") modName.toString
  let relPath := modToRelPath modName
  let srcPath := srcDir / System.FilePath.mk relPath
  let srcText ← if ← srcPath.pathExists then IO.FS.readFile srcPath else pure ""
  let rawLines := (srcText.splitOn "\n").toArray
  let codeLines := ((stripComments srcText).splitOn "\n").toArray
  let lineWords := codeLines.map tokenizeWords
  let mut fileWords : Std.HashSet String := {}
  for ws in lineWords do
    for w in ws do fileWords := fileWords.insert w
  if fileWords.contains "wram_arith" then
    for nm in sourceWramArithNames codeLines lineWords do
      wramArithDecls := wramArithDecls.insert nm
  return some ({
    modName, relPath, exported := expData, full := fullData, exportedConsts, ranges, docDecls,
    instances, projections, deprecated, extraModUses, moduleDocs, wramArithDecls,
    usesByDecl := ileanData.usesByDecl, ileanModUses := ileanData.usedMods,
    ileanLocalUses := ileanData.localUses, hasIlean := ileanData.hasIlean, srcText,
    rawLines, codeLines, lineWords, fileWords
  }, regions)

/-- Summary of an imported module's exported `.olean` surface for import-usage checks. -/
structure ModSummary where
  isModule : Bool
  constNames : Array Name
  indirectUses : Array IndirectModUse
  isExtraRevUse : Bool
  isPureLemma : Bool
  pubNamespaces : Std.HashSet String

/-- Lazy import-closure and exported-surface cache over `.olean` headers. -/
structure ClosureCache where
  libDir : System.FilePath
  srcDir : System.FilePath
  directImports : Std.HashMap Name (Array Import) := {}
  closures : Std.HashMap String NameSet := {}
  pubClosures : Std.HashMap Name NameSet := {}
  allClosures : Std.HashMap Name NameSet := {}
  summaries : Std.HashMap Name (Option ModSummary) := {}
  regions : Array CompactedRegion := #[]

def nsPrefixesOf (n : Name) : List String := Id.run do
  let mut out : List String := []
  let mut cur := n
  while let .str p _ := cur do
    if p != .anonymous then out := p.toString :: out
    cur := p
  return out

unsafe def loadModSummary (c : ClosureCache) (mod : Name) : IO (ClosureCache × Option ModSummary) := do
  if let some s? := c.summaries[mod]? then return (c, s?)
  let modPath := mod.toString.replace "." "/"
  let localOlean := (c.libDir / System.FilePath.mk modPath).addExtension "olean"
  let mut regs := c.regions
  let md? ←
    if ← localOlean.pathExists then
      try
        let (md, reg) ← readModuleData localOlean
        regs := regs.push reg
        pure (some md)
      catch _ => pure none
    else
      try
        let (md, reg) ← readModuleData (← findOLean mod)
        regs := regs.push reg
        pure (some md)
      catch _ => pure none
  let sum? := md?.map fun md => Id.run do
    let mut indirectUses : Array IndirectModUse := #[]
    let mut isExtraRevUse := false
    let mut hasSemanticExt := false
    let mut origKinds : Std.HashMap Name ConstantKind := {}
    for (ext, es) in md.entries do
      if es.isEmpty then continue
      let uext := privateToUserName ext
      if ext == `Lean.indirectModUseExt then
        hasSemanticExt := true
        for e in es do indirectUses := indirectUses.push (unsafeCast e : IndirectModUse)
      else if uext == `Lean.isExtraRevModUseExt then
        hasSemanticExt := true
        isExtraRevUse := true
      else if uext == `Lean.privateConstKindsExt then
        for e in es do
          let (nm, ck) := (unsafeCast e : Name × ConstantKind)
          origKinds := origKinds.insert nm ck
      else
        let us := uext.toString
        if !(ext == `Lean.declRangeExt || ext == `Lean.docStringExt || ext == `Lean.deprecatedModuleExt ||
            ext == `Lean.defeqAttr || ext == `Lean.backwardDefeqAttr ||
            us == "Lean.moduleDocExt" || us == "Lean.exportedAxiomsExt" ||
            us == "Lean.modPkgExt" ||
            us.startsWith "Lean.Linter." || us.startsWith "Lean.Compiler." || us.startsWith "Lean.Verso") then
          hasSemanticExt := true
    let allConsts := md.constNames ++ md.extraConstNames
    let mut pubNs : Std.HashSet String := {}
    let mut hasThm := false
    let mut onlyThms := true
    for ci in md.constants do
      if !isPrivateName ci.name && !isGenerated ci.name then
        for ns in nsPrefixesOf ci.name do pubNs := pubNs.insert ns
        let isThm := match ci with
          | .thmInfo _ => true
          | _ => match origKinds[ci.name]? with | some .thm => true | _ => false
        if isThm then hasThm := true
        else
          if let .inductInfo _ := ci then pubNs := pubNs.insert ci.name.toString
          onlyThms := false
    let isPureLemma := md.isModule && !hasSemanticExt && hasThm && onlyThms &&
      !md.imports.any (fun i => i.module != `Init && i.isExported && (i.isMeta || i.importAll))
    return {
      isModule := md.isModule, constNames := allConsts, indirectUses,
      isExtraRevUse, isPureLemma, pubNamespaces := pubNs
    }
  return ({ c with summaries := c.summaries.insert mod sum?, regions := regs }, sum?)

unsafe def readDirectImports (c : ClosureCache) (mod : Name) : IO (ClosureCache × Array Import) := do
  if let some imps := c.directImports[mod]? then return (c, imps)
  let modPath := mod.toString.replace "." "/"
  let srcFile := c.srcDir / System.FilePath.mk (modPath ++ ".lean")
  let mut regs := c.regions
  let imps ←
    if ← srcFile.pathExists then
      try
        let hdr ← Lean.parseImports' (← IO.FS.readFile srcFile) srcFile.toString
        pure hdr.imports
      catch _ => pure #[]
    else
      let localOlean := (c.libDir / System.FilePath.mk modPath).addExtension "olean"
      if ← localOlean.pathExists then
        try
          let (md, reg) ← readModuleData localOlean
          regs := regs.push reg
          pure md.imports
        catch _ => pure #[]
      else
        try
          let (md, reg) ← readModuleData (← findOLean mod)
          regs := regs.push reg
          pure md.imports
        catch _ => pure #[]
  return ({ c with directImports := c.directImports.insert mod imps, regions := regs }, imps)

unsafe def cslibClosure (c : ClosureCache) (key : String) (roots : Array Name) :
    IO (ClosureCache × NameSet) := do
  if let some s := c.closures[key]? then return (c, s)
  let mut cache := c
  let mut visited : NameSet := {}
  let mut queue := roots
  while let some m := queue.back? do
    queue := queue.pop
    if visited.contains m then continue
    visited := visited.insert m
    let (c', imps) ← readDirectImports cache m
    cache := c'
    for imp in imps do
      if imp.module.getRoot == `CslibFrontier && !visited.contains imp.module then
        queue := queue.push imp.module
  return ({ cache with closures := cache.closures.insert key visited }, visited)

unsafe def publicClosure (c : ClosureCache) (root : Name) : IO (ClosureCache × NameSet) := do
  if let some s := c.pubClosures[root]? then return (c, s)
  let mut cache := c
  let mut visited : NameSet := {}
  let mut queue : Array Name := #[root]
  while let some m := queue.back? do
    queue := queue.pop
    if visited.contains m then continue
    visited := visited.insert m
    let (c', imps) ← readDirectImports cache m
    cache := c'
    for imp in imps do
      if imp.isExported && !visited.contains imp.module then
        queue := queue.push imp.module
  return ({ cache with pubClosures := cache.pubClosures.insert root visited }, visited)

/-- Transitive closure reachable through `import all root` (follows private imports along `import all` edges, and `publicClosure` from regular edges). -/
unsafe def allClosure (c : ClosureCache) (root : Name) : IO (ClosureCache × NameSet) := do
  if let some s := c.allClosures[root]? then return (c, s)
  let mut cache := c
  let mut visited : NameSet := {}
  let mut allQueue : Array Name := #[root]
  let mut pubRoots : Array Name := #[]
  while let some m := allQueue.back? do
    allQueue := allQueue.pop
    if visited.contains m then continue
    visited := visited.insert m
    let (c', imps) ← readDirectImports cache m
    cache := c'
    for imp in imps do
      if imp.importAll then
        if !visited.contains imp.module then allQueue := allQueue.push imp.module
      else if !imp.isMeta then
        pubRoots := pubRoots.push imp.module
  for pr in pubRoots do
    let (c', pc) ← publicClosure cache pr
    cache := c'
    for m in pc do visited := visited.insert m
  return ({ cache with allClosures := cache.allClosures.insert root visited }, visited)

/-- Discover `.lake/packages/*/.lake/build/lib/lean` and `LEAN_PATH` so `findOLean` works standalone. -/
def collectSearchPaths (libDir srcDir : System.FilePath) : IO (List System.FilePath) := do
  let mut paths : List System.FilePath := [libDir]
  if let some lp ← IO.getEnv "LEAN_PATH" then
    for seg in System.SearchPath.parse lp do
      if !paths.contains seg then paths := paths ++ [seg]
  let cwd ← IO.currentDir
  let mut pkgDirs : List System.FilePath :=
    [libDir / ".." / ".." / ".." / "packages", srcDir / ".lake" / "packages", cwd / ".lake" / "packages"]
  try
    let appPackages := (← IO.appDir) / ".." / ".." / "packages"
    if !pkgDirs.contains appPackages then pkgDirs := pkgDirs ++ [appPackages]
  catch _ => pure ()
  for pkgRoot in pkgDirs do
    if ← pkgRoot.isDir then
      for entry in ← pkgRoot.readDir do
        let p := entry.path / ".lake" / "build" / "lib" / "lean"
        if (← p.isDir) && !paths.contains p then paths := paths ++ [p]
  return paths

partial def discoverOleans (libDir dir : System.FilePath) (acc : Array Name := #[]) :
    IO (Array Name) := do
  unless ← dir.pathExists do return acc
  let mut out := acc
  for entry in ← dir.readDir do
    let p := entry.path
    if ← p.isDir then out ← discoverOleans libDir p out
    else if (p.fileName.getD "").endsWith ".olean" then
      let rel := dropPrefixStr p.toString (libDir.toString ++ "/")
      out := out.push ((dropSuffixStr rel ".olean").replace "/" ".").toName
  return out

partial def codomainOf : Expr → Expr
  | .forallE _ _ b _ | .mdata _ b => codomainOf b
  | e => e

def endsWithWord (s kw : String) : Bool :=
  if !s.endsWith kw then false
  else
    let cs := s.toList.toArray
    let k := kw.length
    cs.size == k || !isIdentChar cs[cs.size - k - 1]!

/-- Whether `s` invokes tactic `t` in tactic position (not after `.`, not inside `[...]`). -/
def lineInvokesTactic (s t : String) : Bool := Id.run do
  let cs := s.toList.toArray
  let ts := t.toList.toArray
  let n := cs.size; let m := ts.size
  if m == 0 || m > n then return false
  let mut brDepth : Nat := 0
  for i in [0 : n - m + 1] do
    let c := cs[i]!
    if c == '[' then brDepth := brDepth + 1
    else if c == ']' then brDepth := brDepth - 1
    if brDepth > 0 then continue
    let prevOk := i == 0 || (!isIdentChar cs[i - 1]! && cs[i - 1]! != '.')
    let nextOk := i + m == n || !isIdentChar cs[i + m]!
    if prevOk && nextOk then
      let mut eq := true
      for j in [0 : m] do
        if cs[i + j]! != ts[j]! then eq := false; break
      if eq then
        let before := (String.ofList (cs.extract 0 i).toList).trimAscii.toString
        if before.isEmpty || before.endsWith "·" || before.endsWith ";" || before.endsWith "<;>"
            || before.endsWith "<|>" || before.endsWith "|" || before.endsWith "=>"
            || endsWithWord before "by" || endsWithWord before "try"
            || endsWithWord before "repeat" || endsWithWord before "all_goals"
            || endsWithWord before "any_goals" || endsWithWord before "focus" then
          return true
  return false

def declInvokesTactic (info : ModInfo) (lo hi : Nat) (tactics : List String) : Bool :=
  if !tactics.any info.fileWords.contains then false else Id.run do
    for ln in [max 1 lo : min info.codeLines.size hi + 1] do
      let ws := info.lineWords[ln - 1]!
      let s := info.codeLines[ln - 1]!
      for t in tactics do
        if ws.contains t && lineInvokesTactic s t then
          return true
    return false

/-- Collect `(startLine, endLine, joinedCode)` spans of `simp`/`simpa`/`rw`/`erw`/`dsimp` blocks. -/
def collectRewriteBlocks (info : ModInfo) (lo hi : Nat) : Array (Nat × Nat × String) := Id.run do
  let mut out : Array (Nat × Nat × String) := #[]
  let mut ln := max 1 lo
  let hi' := min info.codeLines.size hi
  while ln ≤ hi' do
    let ws := info.lineWords[ln - 1]!
    if ws.contains "simp" || ws.contains "simpa" || ws.contains "rw" || ws.contains "erw" || ws.contains "dsimp" then
      let s0 := info.codeLines[ln - 1]!
      let mut depth : Int := 0
      let mut sawOpen := false
      for c in s0.toList do
        if c == '[' then depth := depth + 1; sawOpen := true
        else if c == ']' then depth := depth - 1
      let mut endLn := ln
      let mut parts : Array String := #[s0]
      if sawOpen then
        while depth > 0 && endLn < hi' && endLn - ln < 14 do
          endLn := endLn + 1
          let sk := info.codeLines[endLn - 1]!
          parts := parts.push sk
          for c in sk.toList do
            if c == '[' then depth := depth + 1
            else if c == ']' then depth := depth - 1
      out := out.push (ln, endLn, " ".intercalate parts.toList)
      ln := endLn + 1
    else
      ln := ln + 1
  return out

def sameBranchWithin (info : ModInfo) (l1 l2 maxDist : Nat)
    (stopOnHave : Bool := false) (stopOnCalc : Bool := false) : Bool :=
  let lo := min l1 l2; let hi := max l1 l2
  if hi - lo > maxDist then false
  else if lo == hi then true
  else Id.run do
    let minInd := min (proofIndentOf (info.codeLines[lo - 1]?.getD ""))
      (proofIndentOf (info.codeLines[hi - 1]?.getD ""))
    for ln in [lo + 1 : hi + 1] do
      let s := info.codeLines[ln - 1]?.getD ""
      let t := s.trimAscii.toString
      if t.isEmpty then continue
      let ind := indentOf s
      if ind < minInd then return false
      if ln < hi && ind ≤ minInd &&
          (t.startsWith "·" || t.startsWith "| " || t.startsWith "case " || t.startsWith "next ") then
        return false
      if stopOnHave && ln > lo && ind ≤ minInd &&
          (t.startsWith "have " || t.startsWith "haveI " || t.startsWith "· have ") then
        return false
      if stopOnCalc && (t.startsWith "calc" || t.startsWith "_ ") then return false
    return true

def followedByArith? (info : ModInfo) (endLn hi : Nat) (allowLiaLin : Bool := false) :
    Option (Nat × String) := Id.run do
  let toks := if allowLiaLin then ["omega", "lia", "linarith"] else ["omega"]
  if !toks.any info.fileWords.contains then return none
  let cur := info.codeLines[endLn - 1]?.getD ""
  if hasSub cur ";" || hasSub cur "<;>" then
    let after := tokenizeWords ((cur.splitOn ";").reverse.headD "")
    for tok in toks do if after.contains tok then return some (endLn, tok)
  let baseInd := proofIndentOf cur
  for ln in [endLn + 1 : min info.codeLines.size hi + 1] do
    let s := info.codeLines[ln - 1]!
    let t := s.trimAscii.toString
    if t.isEmpty then continue
    if proofIndentOf s != baseInd then return none
    for tok in toks do
      if t == tok || t == s!"· {tok}" then return some (ln, tok)
    return none
  return none

end Core

/-! ## Tactics: All 33 tactic-adoption and proof-hygiene rules -/
namespace Tactics

open Core

/-! ### Static tables & declarative rule descriptors -/

def mathlibPureTactics : List Name :=
  ["Abel", "ByContra", "Contrapose", "DeriveFintype", "FieldSimp", "FinCases", "Group",
    "IntervalCases", "Linarith", "LinearCombination", "Module", "NormNum", "Omega", "Peel",
    "Positivity", "Push", "Ring", "SplitIfs", "Tauto", "WLOG"].map (Name.mkStr3 "Mathlib" "Tactic")

def cslibPureTactics : List Name :=
  (["CircuitBound", "CommuteLeft", "DecideParse", "DecideStepBand", "Degree", "ENNRealToNNReal",
    "ENNRealToReal", "EncLen", "FOOperator", "FinIndex", "FinsetCard", "FirstOrder", "Fits",
    "GameHop", "LRATTauto", "LinarithCast", "LogSpace", "NatDegree", "NatFarkas", "NatLog", "Negligible",
    "OptionMatch", "PMFSwap", "PPT", "PRHL", "PolyTime", "RealLog", "Realize", "RealizeOraclePPT",
    "RealizePPT", "RealizeRand", "Space", "StrideOmega", "SumMatch", "SumRing", "SuppCases",
    "Synthesis", "TotalDegree", "UniformRelabel", "UpdateSimp", "ValidProg", "WramOmega"
  ].map (Name.mkStr3 "CslibFrontier" "Tactic")) ++ [
    `CslibFrontier.Tactic.FirstOrder.Simp, `CslibFrontier.Tactic.GameHop.Common,
    `CslibFrontier.Tactic.GameHop.HybridStep, `CslibFrontier.Tactic.GameHop.ROReprogram,
    `CslibFrontier.Tactic.GameHop.UntilBad, `CslibFrontier.Tactic.Realize.Goals,
    `CslibFrontier.Tactic.Realize.PPTCommon, `CslibFrontier.Tactic.ValidProg.Cost]

def cslibTacticInitCompanion : List (Name × String) := [
  (`CslibFrontier.Tactic.CircuitBound, "CslibFrontier.Tactic.CircuitBound.Init"),
  (`CslibFrontier.Tactic.ENNRealToReal, "CslibFrontier.Tactic.ENNRealToReal.Init"),
  (`CslibFrontier.Tactic.FOOperator, "CslibFrontier.Tactic.FOOperator.Init"),
  (`CslibFrontier.Tactic.FinIndex, "CslibFrontier.Tactic.FinIndex.Init"),
  (`CslibFrontier.Tactic.FirstOrder, "CslibFrontier.Tactic.FirstOrder.Init"),
  (`CslibFrontier.Tactic.FirstOrder.Simp, "CslibFrontier.Tactic.FirstOrder.Init"),
  (`CslibFrontier.Tactic.Fits, "CslibFrontier.Tactic.WramOmega.Init"),
  (`CslibFrontier.Tactic.LogSpace, "CslibFrontier.Tactic.LogSpace.Init"),
  (`CslibFrontier.Tactic.PPT, "CslibFrontier.Tactic.PPT.Init"),
  (`CslibFrontier.Tactic.PolyTime, "CslibFrontier.Tactic.PolyTime.Init"),
  (`CslibFrontier.Tactic.StrideOmega, "CslibFrontier.Tactic.WramOmega.Init"),
  (`CslibFrontier.Tactic.SuppCases, "CslibFrontier.Tactic.SuppCases.Init"),
  (`CslibFrontier.Tactic.ValidProg, "CslibFrontier.Tactic.ValidProg.Init"),
  (`CslibFrontier.Tactic.WramOmega, "CslibFrontier.Tactic.WramOmega.Init")
]

/-! ### Declarative Tier B combinator-count rule engine (covers Rules 1, 17, 21a/b, 24, 26b, 32a/b) -/

structure CountRule where
  rule : String
  closureKey : String
  closureRoots : Array Name
  exemptPrefixes : List String := []
  pathFilter : String → Bool := fun _ => true
  sigPred : Array Name → Bool := fun _ => true
  combPred : String → Bool
  minCount : Nat
  corePred : Option (String → Bool) := none
  minCore : Nat := 0
  exclUsePred : String → Bool := fun _ => false
  tactics : List String
  fileLevelTactic : Bool := false
  mkMsg : String → Nat → String

def isPolyTimeComb (s : String) : Bool :=
  s.startsWith "Turing.MultiTapeTM.ComputableInPolyTime." &&
    let leaf := leafStr s
    let base := if leaf.endsWith "'" then (leaf.dropEnd 1).toString else leaf
    ["comp", "prod", "cons", "fst", "snd", "bool_and", "bool_or", "bool_not", "bool_xor"].contains base
      || base.startsWith "unary_" || base.startsWith "binary_"

def isRealizePPTComb (s : String) : Bool :=
  ((s.startsWith "Cslib.Probability.IsPPTOn." || s.startsWith "Cslib.Probability.IsOraclePPTOn.") &&
    ["bind_with", "map_with", "preprocess", "query_take", "query_take_with", "cond", "ite",
      "optionElim", "sumElim", "sumElimSnd", "isOraclePPTOn"].contains (leafStr s))
  || s == "Turing.MultiTapeTM.ComputableInPolyTime.isPPTOn"
  || s == "Turing.MultiTapeTM.ComputableInPolyTime.isOraclePPTOn"

def isLogSpaceComb (s : String) : Bool :=
  s.startsWith "Turing.MultiTapeTM.ComputableInLogSpace." &&
    ["comp", "pair", "prod", "fst", "snd", "id", "const", "ite", "ite_decide", "ite_subtype",
      "bool_and", "bool_not", "bool_or", "equal", "bitsLength", "bitsAppend", "listLength",
      "listHeadD", "unaryToBinary", "optionGetD", "mapToBits_range_of_le", "of_eq"].contains (leafStr s)

def isSpaceComb (s : String) : Bool :=
  s.startsWith "Turing.MultiTapeTM.ComputableInSpaceWithOutput." &&
    let leaf := leafStr s
    let base := if leaf.endsWith "'" then (leaf.dropEnd 1).toString else leaf
    ["comp", "prod", "pair", "fst", "snd", "id", "const", "ite"].contains base
      || leaf.startsWith "budget_"

def isPolyBoundedComb (s : String) : Bool :=
  s.startsWith "Turing.MultiTapeTM.PolyBounded." &&
    ["const", "self", "add", "mul", "pow", "mono", "of_le", "max", "comp", "ite", "cond", "dite",
      "min_left", "min_right", "sum", "log", "clog", "sqrt", "natLog", "log2", "sub", "div",
      "mod"].contains (leafStr s)

def isValidProgComb (s : String) : Bool :=
  let leaf := leafStr s
  (hasSub s "ValidProg." && ["pure", "bind", "read", "write", "alloc", "ite", "cond"].contains leaf)
  || ["validProg_pure", "validProg_bind", "validProg_read", "validProg_write",
      "validProg_alloc", "validProg_ite"].contains leaf

def isFramedStep (s : String) : Bool :=
  hasSub s "FramedTriple." &&
    ["pure", "read_bind", "write_bind", "write_bind_of_mem", "write", "read", "allocDirty_bind",
      "allocBlockDirty_bind", "alloc_bind", "call_eq_tail", "call_eq", "call", "seq",
      "bind_same", "ite_max", "dite_max", "ite", "dite"].contains (leafStr s)

def isWramWpCall (s : String) : Bool :=
  hasSub s "WordRAM." &&
    ((hasSub s ".WP." &&
      (["seq", "of_spec", "of_spec'", "of_execWithin", "of_execWithin_eq", "of_execWithin_wit",
        "of_execWithin_and"].contains (leafStr s) ||
       (hasSub s ".Exact." && ["of_spec", "of_spec'", "of_exec", "of_exec_eq", "of_exec_wit",
         "of_exec_and"].contains (leafStr s))))
    || ((hasSub s ".ExecWithin." || hasSub s ".Exec.") && leafStr s == "rename_post"))

def countRules : Array CountRule := #[
  { rule := "polytime-bypass", closureKey := "polytime",
    closureRoots := #[`CslibFrontier.Tactic.PolyTime, `CslibFrontier.Tactic.RealizePPT],
    exemptPrefixes := ["CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/PolyTime/"],
    combPred := isPolyTimeComb, minCount := 3, tactics := ["polytime", "ppt", "realize_ppt"],
    mkMsg := fun nm n => s!"`{nm}` has {n} manual `ComputableInPolyTime` combinator calls without invoking `polytime`/`ppt`/`realize_ppt`; consider `polytime` / `ppt` / `realize_ppt`." },
  { rule := "realize-ppt-bypass", closureKey := "realize_ppt",
    closureRoots := #[`CslibFrontier.Tactic.RealizePPT],
    combPred := isRealizePPTComb, minCount := 3,
    exclUsePred := fun s => let l := leafStr s; l == "iterateWith_of_bounded_growth" || l == "mapMWith",
    tactics := ["realize_ppt"],
    mkMsg := fun nm n => s!"`{nm}` has {n} manual PPT combinator calls without invoking `realize_ppt`; consider `realize_ppt` from `CslibFrontier.Tactic.RealizePPT`." },
  { rule := "logspace-bypass", closureKey := "logspace",
    closureRoots := #[`CslibFrontier.Tactic.LogSpace],
    exemptPrefixes := ["CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/LogSpace/",
      "CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/InSpace/"],
    sigPred := (·.contains `Turing.MultiTapeTM.ComputableInLogSpace),
    combPred := isLogSpaceComb, minCount := 3, tactics := ["logspace"],
    mkMsg := fun nm n => s!"`{nm}` has {n} manual `ComputableInLogSpace` combinator calls without invoking `logspace`; consider `logspace` from `CslibFrontier.Tactic.LogSpace`." },
  { rule := "logspace-bypass", closureKey := "space",
    closureRoots := #[`CslibFrontier.Tactic.Space],
    exemptPrefixes := ["CslibFrontier/Computability/Machines/Turing/MultiTape/Complexity/InSpace/"],
    sigPred := (·.contains `Turing.MultiTapeTM.ComputableInSpaceWithOutput),
    combPred := isSpaceComb, minCount := 3, tactics := ["space"],
    mkMsg := fun nm n => s!"`{nm}` has {n} manual `ComputableInSpaceWithOutput` / `budget_*` combinator calls without invoking `space`; consider `space` from `CslibFrontier.Tactic.Space`." },
  { rule := "growth-poly-bypass", closureKey := "growth_poly",
    closureRoots := #[`CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation],
    exemptPrefixes := ["CslibFrontier/Computability/Machines/Turing/MultiTape/ResourceBounds/Polynomial/"],
    combPred := isPolyBoundedComb, minCount := 2, tactics := ["growth_poly"], fileLevelTactic := true,
    mkMsg := fun _ n => s!"Manual `PolyBounded` proof ({n} `PolyBounded.*` combinators); consider `growth_poly` from `CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation`." },
  { rule := "wram-framed-bypass", closureKey := "wram_framed_triple",
    closureRoots := #[`CslibFrontier.Computability.WordRAM.Realization.FramedLoop],
    exemptPrefixes := ["CslibFrontier/Computability/WordRAM/Signed/"],
    pathFilter := (hasSub · "WordRAM"),
    sigPred := fun cs => !cs.any (fun n => hasSub n.toString "PointerMachine" || hasSub n.toString "Program.ExecWithin"),
    combPred := isFramedStep, minCount := 3,
    corePred := some (fun s => isFramedStep s && leafStr s != "pure"), minCore := 2,
    tactics := ["framed_triple", "framed_walk", "framed_triple_step"],
    mkMsg := fun _ n => s!"Manual `FramedTriple` stepping ({n} steps); consider `framed_triple` / `framed_walk` from `CslibFrontier.Computability.WordRAM.Realization.FramedLoop`." },
  { rule := "wram-framed-bypass", closureKey := "wram_call",
    closureRoots := #[`CslibFrontier.Computability.WordRAM.SymbolicExec.Call,
      `CslibFrontier.Computability.WordRAM.SymbolicExec.Havoc],
    exemptPrefixes := ["CslibFrontier/Computability/WordRAM/Signed/"],
    pathFilter := (hasSub · "WordRAM"),
    sigPred := fun cs => !cs.any (fun n => hasSub n.toString "PointerMachine" || hasSub n.toString "Program.ExecWithin"),
    combPred := isWramWpCall, minCount := 2,
    corePred := some (fun s => isWramWpCall s && leafStr s != "seq"), minCore := 1,
    tactics := ["wram_call"],
    mkMsg := fun _ n => s!"Manual WordRAM `WP`/`ExecWithin` contract composition ({n} steps); consider `wram_call` from `CslibFrontier.Computability.WordRAM.SymbolicExec.Call`." }
]

/-! ### Remaining Tier B predicates (compact) -/

def isBapaCard (s : String) : Bool :=
  s.startsWith "Finset.card_" && !s.startsWith "Finset.card_image_of_inj" &&
    let rest := (s.drop "Finset.card_".length).toString
    ["union", "inter", "sdiff", "compl", "le_card", "lt_card", "filter_", "insert", "erase"].any
      (fun p => rest.startsWith p)

def isEncLenStruct (s : String) : Bool :=
  s.startsWith "Cslib.Encoding." &&
    ["length_encProd", "length_delimit", "length_encSum", "encList_cons", "encList_nil",
      "encSum_inl", "encSum_inr", "encSilentOption_some", "encSilentOption_none",
      "encOption_some", "encOption_none"].contains (leafStr s)

def isSuppIff (s : String) : Bool :=
  ((s.startsWith "PMF." || s.startsWith "Cslib.Probability.PMF.") &&
    ["mem_support_bind_iff", "mem_support_map_iff", "mem_support_pure_iff",
      "mem_support_ite_iff", "mem_support_dite_iff", "mem_support_uniformOfFintype_iff"].contains (leafStr s))
  || (s.startsWith "Cslib.OracleComp." &&
    ["mem_supportWith_bind_iff", "mem_supportWith_freeMBind_iff", "mem_supportWith_map_iff",
      "mem_supportWith_freeMMap_iff", "mem_supportWith_ite_iff"].contains (leafStr s))

def isSuppNormLemma (s : String) : Bool :=
  isSuppIff s || ["Cslib.OracleComp.supportWith_pure", "Cslib.OracleComp.supportWith_query",
    "Cslib.ProbComp.mem_support_unifFin", "Cslib.Probability.PMF.mem_support_uniformOfFintype"].contains s

def isNegBound (s : String) : Bool :=
  ["negligible_of_le", "negligible_of_coe_le", "negligible_of_eventually_le",
    "negligible_of_eventually_coe_le"].contains (leafStr s)
  || s == "Cslib.Crypto.Negligible.of_le" || s == "Cslib.Crypto.Negligible.of_eventually_le"

def isNegComb (s : String) : Bool :=
  (s.startsWith "Cslib.Crypto.Negligible." &&
    ["add", "add_fun", "mul", "const_mul", "mul_const", "div_const", "div_const_right", "sqrt",
      "pow", "shift", "shift_left", "polynomiallyBounded_mul", "polynomiallyBounded_div",
      "polynomiallyBoundedNNReal_mul", "polynomiallyBoundedNNReal_div",
      "mul_polynomiallyBounded", "mul_polynomiallyBoundedNNReal", "mul_param_left",
      "mul_param_right", "sum_range_const", "sum_range_of_le", "inv_mul_left", "inv_mul_right",
      "const_div", "div_of_inv", "comp_polynomiallyLowerBounded"].contains (leafStr s))
  || (s.startsWith "Cslib.Crypto.negligible_" &&
    ["negligible_inv_two_pow", "negligible_inv_two_pow_of_polynomiallyLowerBounded",
      "negligible_one_div_two_pow", "negligible_const_div_two_pow", "negligible_seven_div_two_pow",
      "negligible_div_two_pow", "negligible_mul_inv_two_pow", "negligible_choose_two_mul_inv_two_pow",
      "negligible_choose_two_div_two_pow", "negligible_sqrt_pow_two_div_pow_two",
      "negligible_mul_sqrt_pow_two_div_pow_two"].contains (leafStr s))

def isPolyDegAll (s : String) : Bool :=
  if !s.startsWith "Polynomial." then false else
  let leaf := leafStr s
  let r? := if leaf.startsWith "natDegree_" then some (leaf.drop 10).toString
    else if leaf.startsWith "degree_" then some (leaf.drop 7).toString else none
  match r? with
  | none => false
  | some r => !r.startsWith "comp" && !r.startsWith "sum" && !r.startsWith "prod" &&
    ["add", "sub", "mul", "pow", "C_mul", "C", "X", "X_pow", "smul", "neg", "monomial",
      "X_sub_C", "X_add_C", "C_mul_X", "one", "natCast", "ofNat", "mul_X_pow", "C_mul_X_pow",
      "sub_C", "add_C"].any fun p => r == p || r.startsWith (p ++ "_")

def isTotalDegAll (s : String) : Bool :=
  s.startsWith "MvPolynomial.totalDegree_" &&
    ["totalDegree_add", "totalDegree_sub", "totalDegree_mul", "totalDegree_pow", "totalDegree_neg",
      "totalDegree_C", "totalDegree_X", "totalDegree_X_le", "totalDegree_X_pow_le",
      "totalDegree_pow_le", "totalDegree_zero", "totalDegree_one", "totalDegree_monomial_le",
      "totalDegree_rename_le", "totalDegree_map_le", "totalDegree_finset_sum",
      "totalDegree_finset_prod", "totalDegree_finsetSum", "totalDegree_finsetProd",
      "totalDegree_finsetSum_le", "totalDegree_finsetProd_le", "totalDegree_finsetProd_le_card_mul",
      "totalDegree_add_le", "totalDegree_sub_le", "totalDegree_mul_le",
      "totalDegree_le_of_support_subset", "totalDegree_smul_le", "totalDegree_C_mul_le"
    ].contains (leafStr s)

def isCircuitQual (s : String) : Bool :=
  (hasSub s ".Circuit." && ["depth_comp_le", "depth_append_le", "depth_pi_le", "depth_iterate_le",
    "depthWith_comp_le", "depthWith_append_le", "depthWith_pi_le", "depthWith_iterate_le",
    "size_balanced_le", "depth_balanced_le_max"].contains (leafStr s))
  || (hasSub s ".Formula." && ["depth_toCircuit_le", "depthWith_toCircuit_le", "depth_bind_le",
    "size_bind_le"].contains (leafStr s))
  || (hasSub s ".Unbounded." && ["depth_constCircuit_le", "depth_notCircuit_le"].contains (leafStr s))

def isFinAll (s : String) : Bool :=
  s.startsWith "Fin." &&
    ["ext_iff", "lt_def", "le_def", "val_castAdd", "val_natAdd", "val_addNat", "val_castSucc",
      "coe_castPred", "val_succ", "val_pred", "val_last", "val_cast", "val_castLE", "val_rev",
      "val_zero", "val_one", "append_left", "append_right", "ite_val", "dite_val", "mk.injEq"
    ].any (fun k => s == s!"Fin.{k}")

/-! ### Tier A: Memoized pure `.olean` `Expr` / `ConstantInfo` checks (Rules 5, 6, 9, 11) -/

partial def stripLams : Expr → Expr
  | .lam _ _ b _ | .mdata _ b => stripLams b
  | e => e

/-- Rule 5 (memoized): `Relation.EqvGen.rec`/`recOn` with trivial `refl`/`symm`/`trans` arms. -/
unsafe def hasTrivialEqvGenRec (e : Expr) : Bool :=
  let used := e.getUsedConstants
  if !used.any (fun n => n == `Relation.EqvGen.rec || n == `Relation.EqvGen.recOn) then false
  else
    let checkArm (kind : String) (arm : Expr) : Bool :=
      let b := stripLams arm
      match b.getAppFn with
      | .const n _ =>
        let leaf := leafStr n.toString
        if kind == "refl" then ["refl", "rfl"].contains leaf
        else if kind == "symm" then leaf == "symm" && b.getAppArgs.any (·.consumeMData.isBVar)
        else leaf == "trans" && (b.getAppArgs.filter (·.consumeMData.isBVar)).size ≥ 2
      | _ => false
    let rec go (x : Expr) : StateM (Std.HashSet USize) Bool := do
      let k := ptrAddrUnsafe x
      if (← get).contains k then return false
      modify (·.insert k)
      let fn := x.getAppFn; let args := x.getAppArgs
      if let .const n _ := fn then
        if n == `Relation.EqvGen.rec && args.size ≥ 7 &&
            checkArm "refl" args[4]! && checkArm "symm" args[5]! && checkArm "trans" args[6]! then
          return true
        if n == `Relation.EqvGen.recOn && args.size ≥ 10 &&
            checkArm "refl" args[7]! && checkArm "symm" args[8]! && checkArm "trans" args[9]! then
          return true
      match x with
      | .app f a => if ← go f then return true else go a
      | .lam _ _ b _ | .forallE _ _ b _ | .mdata _ b | .proj _ _ b => go b
      | .letE _ _ v b _ => if ← go v then return true else go b
      | _ => return false
    (go e).run' {}

/-- Rule 6 (memoized): hand-rolled `dite (∃ x, f x = y) (... Classical.choose h / h.choose ...) (...)`. -/
unsafe def hasFunctionExtendHandroll (e : Expr) : Bool :=
  let used := e.getUsedConstants
  let hasChoose := used.contains ``Classical.choose || used.contains ``Exists.choose
  if !(used.contains ``dite && hasChoose && used.contains ``Exists) then false
  else
    let isBadTarget (t : Expr) : Bool :=
      match t.consumeMData.getAppFn with
      | .lit _ => true
      | .const n _ => [`Bool.true, `Bool.false, `Option.none, `List.nil, `Nat.zero,
          `Unit.unit, `OfNat.ofNat].contains n
      | _ => false
    let rec hasBadCtrl (x : Expr) : StateM (Std.HashSet USize) Bool := do
      let k := ptrAddrUnsafe x
      if (← get).contains k then return false
      modify (·.insert k)
      if let .const n _ := x.getAppFn then
        let ns := n.toString
        if ns == "ite" || ns == "dite" || ns.endsWith ".casesOn" || ns.endsWith ".match_1" then
          return true
      match x with
      | .app f a => if ← hasBadCtrl f then return true else hasBadCtrl a
      | .lam _ _ b _ | .mdata _ b | .proj _ _ b => hasBadCtrl b
      | .letE .. => return true
      | _ => return false
    let rec onlyViaChoose (depth : Nat) (x : Expr) :
        StateM (Std.HashMap (Nat × USize) (Bool × Bool)) (Bool × Bool) := do
      let k := (depth, ptrAddrUnsafe x)
      if let some r := (← get)[k]? then return r
      let r ← match x with
        | .bvar idx => pure (false, idx == depth)
        | .app .. =>
          let fn := x.getAppFn; let args := x.getAppArgs
          if (fn.isConstOf ``Classical.choose || fn.isConstOf ``Exists.choose) && args.size == 3 &&
              args[2]!.consumeMData == .bvar depth then
            pure (true, false)
          else do
            let mut acc ← onlyViaChoose depth fn
            for a in args do
              let (c, bad) ← onlyViaChoose depth a
              acc := (acc.1 || c, acc.2 || bad)
            pure acc
        | .lam _ t b _ | .forallE _ t b _ => do
          let (c1, b1) ← onlyViaChoose depth t
          let (c2, b2) ← onlyViaChoose (depth + 1) b
          pure (c1 || c2, b1 || b2)
        | .letE _ t v b _ => do
          let (c1, b1) ← onlyViaChoose depth t
          let (c2, b2) ← onlyViaChoose depth v
          let (c3, b3) ← onlyViaChoose (depth + 1) b
          pure (c1 || c2 || c3, b1 || b2 || b3)
        | .mdata _ b | .proj _ _ b => onlyViaChoose depth b
        | _ => pure (false, false)
      modify (·.insert k r)
      return r
    let rec go (x : Expr) : StateM (Std.HashSet USize) Bool := do
      let k := ptrAddrUnsafe x
      if (← get).contains k then return false
      modify (·.insert k)
      let fn := x.getAppFn; let args := x.getAppArgs
      if fn.isConstOf ``dite && args.size ≥ 5 then
        let cond := args[1]!.consumeMData
        if cond.isAppOfArity ``Exists 2 then
          if let .lam _ btype body _ := cond.appArg!.consumeMData then
            let body := body.consumeMData
            if body.isAppOfArity ``Eq 3 then
              let eqArgs := body.getAppArgs
              let lhs := eqArgs[1]!; let rhs := eqArgs[2]!
              let pair? := if lhs.hasLooseBVar 0 && !rhs.hasLooseBVar 0 then some (lhs, rhs)
                else if rhs.hasLooseBVar 0 && !lhs.hasLooseBVar 0 then some (rhs, lhs) else none
              if let some (fnSide, target) := pair? then
                let depOk := match target.consumeMData with
                  | .bvar idx => idx > 0 && !btype.hasLooseBVar (idx - 1) && !fnSide.hasLooseBVar idx
                  | _ => true
                if !isBadTarget target && depOk then
                  if let (.lam _ _ tBody _, .lam _ _ eBody _) :=
                      (args[3]!.consumeMData, args[4]!.consumeMData) then
                    let (sawChoose, badH) := (onlyViaChoose 0 tBody).run' {}
                    if sawChoose && !badH && !eBody.hasLooseBVar 0 &&
                        !(hasBadCtrl tBody).run' {} && !(hasBadCtrl eBody).run' {} then
                      return true
      match x with
      | .app f a => if ← go f then return true else go a
      | .lam _ _ b _ | .forallE _ _ b _ | .mdata _ b | .proj _ _ b => go b
      | .letE _ _ v b _ => if ← go v then return true else go b
      | _ => return false
    (go e).run' {}

/-- Rule 9: monomorphic `(X : Type)` binders in exported `Foundations/` declarations. -/
def foundationsMonoTypeBinders (c : ConstantInfo) : Array Name := Id.run do
  let ty := c.type
  let consts := ty.getUsedConstants
  let pinnedAny := ["ClockedComp", "HadamardClass", "PPExpr", "DimCalculus",
    "Covering", "CoveredBy", "OracleComp.interpret"]
  if consts.any fun n => pinnedAny.any (hasSub n.toString) then return #[]
  let partyNames := ["PartyTensor", "UpperFunctional", "SpectralPoint", "AdditiveSpectralPoint",
    "PricedSpace", "SpectralSpace", "IsPrice", "prices", "priceCone", "twoSite"]
  let hasParty := consts.any fun n => partyNames.any (hasSub n.toString)
  let scalarTCs := ["CommSemiring", "Field", "Semiring", "Ring", "CommRing", "AddCommGroup"]
  let mut bs : Array (Name × Expr × BinderInfo) := #[]
  let mut cur := ty
  while let .forallE nm bty body bi := cur.consumeMData do
    bs := bs.push (nm, bty, bi); cur := body
  for (_, bty, _) in bs do
    if let .forallE _ (.sort (.succ .zero)) (.sort (.succ _)) _ := bty.consumeMData then return #[]
  let mut out : Array Name := #[]
  for i in [0 : bs.size] do
    let (nm, bty, bi) := bs[i]!
    if bi.isInstImplicit || bty.consumeMData != .sort (.succ .zero) then continue
    if nm.isInternal || nm.toString.startsWith "_" then continue
    let mut depPinned := false; let mut isScalar := false
    for j in [i + 1 : bs.size] do
      let (_, btyJ, biJ) := bs[j]!
      if btyJ.hasLooseBVar (j - i - 1) then
        if codomainOf btyJ == .sort (.succ .zero) && btyJ.isForall then depPinned := true
        if biJ.isInstImplicit then
          if let .const cn _ := btyJ.getAppFn then
            if scalarTCs.contains (leafStr cn.toString) then isScalar := true
    if !depPinned && (!hasParty || isScalar) then out := out.push nm
  return out

/-- Rule 11 (memoized): non-literal `HDiv.hDiv` in `c.type` outside `ComputableInPolyTime`. -/
unsafe def hasNonLitDivExpr (e : Expr) : Bool :=
  if !e.getUsedConstants.contains ``HDiv.hDiv then false else
  let rec unwrap (x : Expr) : Expr :=
    let x := x.consumeMData; let fn := x.getAppFn; let args := x.getAppArgs
    if (fn.isConstOf ``Nat.cast || fn.isConstOf ``Int.cast) && args.size > 0 then unwrap args.back! else x
  let isNonZeroLit (d : Expr) : Bool :=
    let u := unwrap d; let fn := u.getAppFn; let args := u.getAppArgs
    if fn.isConstOf ``OfNat.ofNat && args.size ≥ 2 then
      match args[1]! with | .lit (.natVal n) => n > 0 | _ => false
    else if fn.isConstOf ``OfScientific.ofScientific && args.size ≥ 3 then
      match args[2]! with | .lit (.natVal n) => n > 0 | _ => false
    else false
  let rec go (x : Expr) : StateM (Std.HashSet USize) Bool := do
    let x := x.consumeMData
    let k := ptrAddrUnsafe x
    if (← get).contains k then return false
    modify (·.insert k)
    let fn := x.getAppFn; let args := x.getAppArgs
    if fn.isConstOf `Turing.MultiTapeTM.ComputableInPolyTime then return false
    if fn.isConstOf ``HDiv.hDiv && args.size ≥ 6 && !isNonZeroLit args[5]! then return true
    match x with
    | .app f a => if ← go f then return true else go a
    | .lam _ t b _ | .forallE _ t b _ => if ← go t then return true else go b
    | .letE _ t v b _ => if ← go t then return true else if ← go v then return true else go b
    | .proj _ _ b => go b
    | _ => return false
  (go e).run' {}

def isJunkExemptName (n : Name) : Bool := Id.run do
  let cs := (privateToUserName n).toString.toList.toArray
  let mut words : Array String := #[]; let mut cur : Array Char := #[]
  for i in [0 : cs.size] do
    let c := cs[i]!
    if c == '.' || c == '_' then
      if !cur.isEmpty then words := words.push (String.ofList cur.toList).toLower; cur := #[]
    else
      if c.isUpper && i > 0 && (cs[i - 1]!.isLower || cs[i - 1]!.isDigit) && !cur.isEmpty then
        words := words.push (String.ofList cur.toList).toLower; cur := #[]
      cur := cur.push c
  if !cur.isEmpty then words := words.push (String.ofList cur.toList).toLower
  return words.any fun w => ["zero", "empty", "bot", "nil"].contains w

def isJunkDivZeroConst (s : String) : Bool :=
  s != "ENNReal.div_zero" && s != "EReal.div_zero" && s != "WithTop.div_zero" &&
    ["div_zero", "Real.div_zero", "Rat.div_zero", "NNReal.div_zero", "Nat.div_zero",
      "Int.div_zero", "GroupWithZero.div_zero", "DivisionRing.div_zero", "Field.div_zero"].contains s

/-! ### Tier C & shared helpers (Rules 8, 10, 19/29, 22) -/

def hasImportAllReason (info : ModInfo) (modStr : String) (lineNo : Nat) : Bool := Id.run do
  let leaf := leafStr modStr
  let hasComment (l : String) : Bool :=
    match l.splitOn "--" with | _ :: rest :: _ => !(rest.trimAscii.toString.isEmpty) | _ => false
  if hasComment (info.rawLines[lineNo - 1]?.getD "") then return true
  let mut k := lineNo - 1
  while k > 0 do
    let prev := (info.rawLines[k - 1]?.getD "").trimAscii.toString
    if prev.startsWith "--" && prev.length > 2 then return true
    if (parseImportLine? (info.codeLines[k - 1]?.getD "")).any (·.2.1) then
      k := k - 1; continue
    break
  for md in info.moduleDocs do
    if hasSub md.doc "import all" && (hasSub md.doc modStr || hasSub md.doc leaf) &&
        !hasSub md.doc "import all by" && !hasSub md.doc "via `import all`" &&
        !hasSub md.doc "via import all" then
      return true
  return false

def measureLongInlineBy (info : ModInfo) (lo hi : Nat) : Nat × Nat × Array Nat := Id.run do
  let mut total := 0; let mut blocks := 0; let mut counted : Array Nat := #[]
  let mut i := lo
  while i ≤ hi do
    let s := info.codeLines[i - 1]?.getD ""
    let trim := s.trimAscii.toString
    if trim.startsWith "termination_by" || trim.startsWith "decreasing_by" then break
    let endsWithBy := trim == "by" || trim.endsWith " by" || trim.endsWith "(by"
      || trim.endsWith ":= by" || trim.endsWith "=> by"
    if endsWithBy && i > lo then
      let baseInd := indentOf s
      let mut blk : Array Nat := #[]; let mut j := i + 1
      while j ≤ hi do
        let sj := info.codeLines[j - 1]?.getD ""
        let tj := sj.trimAscii.toString
        if tj.startsWith "termination_by" || tj.startsWith "decreasing_by" then break
        if !tj.isEmpty then
          if indentOf sj ≤ baseInd then break
          blk := blk.push j
        j := j + 1
      if blk.size ≥ 4 then blocks := blocks + 1; total := total + blk.size; counted := counted ++ blk
      i := j
    else i := i + 1
  return (total, blocks, counted)

def fitsArgIsLinear (line : String) (col : Nat) : Bool := Id.run do
  let tail := (line.drop col).toString
  let after := match tail.splitOn "of_le" with | _ :: r :: _ => r.trimAscii.toString | _ => ""
  if after.isEmpty then return false
  let nonlin := ["nlinarith", "unfold", "dsimp", "simp", "Nat.mul_le_mul", "Nat.mul_lt_mul",
    "Nat.pow_le_pow", "Nat.pow_lt_pow", "Nat.one_le_pow", "Nat.pow_pos"]
  if nonlin.any (hasSub after) then return false
  let inner : String :=
    if after.startsWith "(" then Id.run do
      let cs := after.toList.toArray
      let mut depth := 0; let mut closeIdx := cs.size
      for idx in [0 : cs.size] do
        if cs[idx]! == '(' then depth := depth + 1
        else if cs[idx]! == ')' then depth := depth - 1; if depth == 0 then closeIdx := idx; break
      return (String.ofList (cs.extract 1 closeIdx).toList).trimAscii.toString
    else ((after.splitOn ",").headD "" |>.splitOn ")").headD "" |>.trimAscii.toString
  if inner.isEmpty then return false
  if inner.startsWith "by " || inner.startsWith "show " then
    let ws := tokenizeWords inner
    return ws.contains "omega" || ws.contains "linarith" || inner == "by decide"
  ["le_add_left", "le_add_right", "Nat.le_add_left", "Nat.le_add_right", "Nat.le_succ",
    "le_rfl", "rfl", "Nat.le_of_lt", "Nat.succ_le_succ", "Nat.add_le_add"].any (fun p => inner.startsWith p)

def checkEnnPush (info : ModInfo) (rule label tactic modPkg : String)
    (isPush isSide isNontriv isBridge : String → Bool)
    (uses : Array RefUse) (rwBlocks : Array (Nat × Nat × String)) (lo hi : Nat)
    (changed : Option (Array (Nat × Nat))) : Option Finding := Id.run do
  if declInvokesTactic info lo hi [tactic] then return none
  for (blkLo, blkHi, _) in rwBlocks do
    let ls := uses.filter fun u => u.line ≥ blkLo && u.line ≤ blkHi && isPush u.constName
    if ls.size < 2 then continue
    let mut distinct : Std.HashSet String := {}; let mut hasSide := false
    for u in ls do
      distinct := distinct.insert u.constName
      if isSide u.constName then hasSide := true
    if (distinct.size ≥ 3 || (distinct.size ≥ 2 && hasSide)) && spanInRanges blkLo blkHi changed then
      return some (Finding.mk rule info.relPath blkLo
        s!"Manual `{label}` push-through ({distinct.size} lemmas); consider `{tactic}` from `{modPkg}`.")
  let bridges := uses.filter fun u => u.line ≥ lo && u.line ≤ hi && isBridge u.constName
  let neTop (s : String) := s.startsWith "ENNReal." &&
    ["add_ne_top", "mul_ne_top", "sum_ne_top", "pow_ne_top", "inv_ne_top", "div_ne_top",
      "prod_ne_top"].contains (leafStr s)
  let partners := uses.filter fun u => u.line ≥ lo && u.line ≤ hi && (isNontriv u.constName || neTop u.constName)
  for b in bridges do
    for p in partners do
      if sameBranchWithin info b.line p.line 8 && (lineInRanges b.line changed || lineInRanges p.line changed) then
        return some (Finding.mk rule info.relPath (min b.line p.line)
          s!"Manual `{label}` bridge paired with push-through/`ne_top` plumbing; consider `{tactic}` from `{modPkg}`.")
  return none

/-- Per-line flag indicating whether line `idx` lies inside an open `meta section`. -/
def computeMetaSectionLines (codeLines : Array String) : Array Bool := Id.run do
  let mut stack : Array Bool := #[]
  let mut out : Array Bool := Array.mkEmpty codeLines.size
  for line in codeLines do
    let toks := (line.trimAscii.toString.splitOn " ").flatMap (·.splitOn "\t")
      |>.map (·.trimAscii.toString) |>.filter (!·.isEmpty)
    match toks with
    | ["end"] =>
      if !stack.isEmpty then stack := stack.pop
    | ["end", name] =>
      if name.toList.head?.any isIdentChar && !stack.isEmpty then stack := stack.pop
    | ["mutual"] =>
      stack := stack.push false
    | ["namespace", _] | ["public", "namespace", _] =>
      stack := stack.push false
    | _ =>
      let rec checkSection (hasMeta : Bool) : List String → Option Bool
        | "section" :: rest => if rest.length ≤ 1 then some hasMeta else none
        | "meta" :: rest => checkSection true rest
        | "public" :: rest | "private" :: rest | "noncomputable" :: rest => checkSection hasMeta rest
        | _ => none
      if let some isM := checkSection false toks then
        stack := stack.push isM
    out := out.push (stack.any id)
  return out

/-- Find the top-level `:=` of a `def` header (ignoring `:=` inside `(...)`/`{...}`/`[...]`)
    and report `(assignLine, isTopBy, startsClassical)`. -/
def inspectDefHeader (info : ModInfo) (selLo hi : Nat) : Nat × Bool × Bool := Id.run do
  let checkBy (afterBy : String) (nextLineIdx : Nat) : Bool × Bool :=
    let nxt := (info.codeLines[nextLineIdx]?.getD "").trimAscii.toString
    (true, afterBy.startsWith "classical" ||
      (afterBy.isEmpty && (nxt == "classical" || nxt.startsWith "classical ")))
  let mut depth : Nat := 0
  for ln in [selLo : hi + 1] do
    let lineTxt := info.codeLines[ln - 1]?.getD ""
    let trimTxt := lineTxt.trimAscii.toString
    if depth == 0 && (trimTxt.startsWith "| " || trimTxt == "|") then
      return (0, false, false)
    let cs := lineTxt.toList.toArray
    let n := cs.size
    let mut i := 0
    while i < n do
      let c := cs[i]!
      if c == '(' || c == '{' || c == '[' then
        depth := depth + 1; i := i + 1
      else if c == ')' || c == '}' || c == ']' then
        depth := depth - 1; i := i + 1
      else if depth == 0 then
        if i + 5 ≤ n && cs[i]! == 'w' && cs[i + 1]! == 'h' && cs[i + 2]! == 'e'
            && cs[i + 3]! == 'r' && cs[i + 4]! == 'e'
            && (i == 0 || !isIdentChar cs[i - 1]!)
            && (i + 5 == n || !isIdentChar cs[i + 5]!) then
          return (0, false, false)
        if i + 2 ≤ n && cs[i]! == ':' && cs[i + 1]! == '=' then
          let rhs := String.ofList (cs.extract (i + 2) n).toList
          let rt := rhs.trimAscii.toString
          if rt == "by" || rt.startsWith "by " || rt.startsWith "by;" then
            let (tb, cl) := checkBy (rt.drop 2).trimAscii.toString ln
            return (ln, tb, cl)
          else if rt.isEmpty then
            for k in [ln + 1 : hi + 1] do
              let kt := (info.codeLines[k - 1]?.getD "").trimAscii.toString
              if kt.isEmpty then continue
              if kt == "by" || kt.startsWith "by " || kt.startsWith "by;" then
                let (tb, cl) := checkBy (kt.drop 2).trimAscii.toString k
                return (ln, tb, cl)
              return (ln, false, false)
            return (ln, false, false)
          else
            return (ln, false, false)
        i := i + 1
      else
        i := i + 1
  return (0, false, false)

/-! ### Main per-module rule runner (all 33 rules) -/

unsafe def checkModule (cache : ClosureCache) (info : ModInfo)
    (changed : Option (Array (Nat × Nat))) : IO (ClosureCache × Array Finding) := do
  let mut c := cache
  let mut findings : Array Finding := #[]
  let rel := info.relPath
  let isTacticFile := rel.startsWith "CslibFrontier/Tactic/"
  let inClosure := fun (cc : ClosureCache) (key : String) (roots : Array Name) => do
    let (cc', s) ← cslibClosure cc key roots
    return (cc', s.contains info.modName)

  -- Rule 8: `added-import-all` (Tier C via `.olean` `full.imports` + `moduleDocs`)
  for imp in info.full.imports do
    if imp.importAll then
      let modStr := imp.module.toString
      let mut foundLine := 0
      for i in [0 : info.codeLines.size] do
        if let some (_, true, m) := parseImportLine? info.codeLines[i]! then
          if m == modStr then foundLine := i + 1; break
      if foundLine > 0 && lineInRanges foundLine changed && !hasImportAllReason info modStr foundLine then
        findings := findings.push {
          rule := "added-import-all", path := rel, line := foundLine
          message := s!"`import all {modStr}` has no reason in a comment beside the import or in the module docstring; per `CONTRIBUTING.md`, prefer a public lemma or `@[expose]`, or document the private items read."
        }

  -- Rule 12: `public-tactic-import` (Tier A via `.olean` `exported.imports` + `extraModUses`)
  let hasKeepAll := info.rawLines.any (hasSub · "shake: keep-all")
  let definesPublicTactic := (["syntax", "macro", "elab", "elab_rules", "simproc", "dsimproc"].any info.fileWords.contains) &&
    info.codeLines.any fun l => hasSub l ": tactic" || hasSub l "simproc " || hasSub l "dsimproc "
  if !hasSub rel "/Tactic/" && !hasKeepAll && !definesPublicTactic then
    let pubImports := info.exported.imports.filter (·.isExported)
    let purePub := pubImports.filter fun imp =>
      mathlibPureTactics.contains imp.module || cslibPureTactics.contains imp.module
    if !purePub.isEmpty then
      let expExtraUses : NameSet := info.extraModUses.foldl (init := {}) fun s u =>
        if u.isExported then s.insert u.module else s
      for imp in purePub do
        let (c', impClos) ← publicClosure c imp.module; c := c'
        let mut otherClos : NameSet := {}
        for o in pubImports do
          if o.module != imp.module then
            let (c'', oc) ← publicClosure c o.module; c := c''
            for m in oc do otherClos := otherClos.insert m
        if expExtraUses.any fun u =>
            (imp.module != `Mathlib.Tactic.DeriveFintype || u != imp.module) &&
            impClos.contains u && !otherClos.contains u then continue
        let modStr := imp.module.toString
        let mut foundLine := 0
        for i in [0 : info.codeLines.size] do
          if let some (true, _, m) := parseImportLine? info.codeLines[i]! then
            if m == modStr then foundLine := i + 1; break
        if foundLine > 0 && lineInRanges foundLine changed &&
            !hasSub (info.rawLines[foundLine - 1]?.getD "") "shake: keep" then
          let msg := if imp.module == `Mathlib.Tactic.DeriveFintype then
              s!"`public import {modStr}` re-exports a pure deriving tactic; demote to plain `import {modStr}` (or add `-- shake: keep`)."
            else match cslibTacticInitCompanion.lookup imp.module with
            | some initMod => s!"`public import {modStr}` re-exports a pure proof tactic; demote to plain `import {modStr}` (use `public import {initMod}` only for attributes/simp sets, or `-- shake: keep`)."
            | none => s!"`public import {modStr}` re-exports a pure proof/deriving tactic into the public module interface; demote to plain `import {modStr}` (or add `-- shake: keep`)."
          findings := findings.push { rule := "public-tactic-import", path := rel, line := foundLine, message := msg }

  let isWramFile := hasSub rel "WordRAM" || info.full.imports.any (fun i => hasSub i.module.toString "WordRAM")
  let isWramSigned := rel.startsWith "CslibFrontier/Computability/WordRAM/Signed/"
  let metaLines := computeMetaSectionLines info.codeLines
  let isChooseUse (u : RefUse) : Bool :=
    u.constName == "Classical.choose" || u.constName == "Exists.choose"
  let fileHasGrowthPoly := declInvokesTactic info 1 info.codeLines.size ["growth_poly"]
  let fileHasValidProg := declInvokesTactic info 1 info.codeLines.size ["valid_prog", "prog_cost"]
  let fileHasCastCand := (info.fileWords.contains "linarith" || info.fileWords.contains "nlinarith") &&
    (info.fileWords.contains "push_cast" || info.fileWords.contains "exact_mod_cast")
  let fileHasWramCand := !isTacticFile && (isWramFile || !info.wramArithDecls.isEmpty) &&
    info.fileWords.contains "omega" &&
    (info.fileWords.contains "unfold" || info.fileWords.contains "dsimp" || info.fileWords.contains "simp")

  for ci in info.full.constants do
    if isGenerated ci.name || info.projections.contains ci.name || info.deprecated.contains ci.name then continue
    let some r := info.ranges.find? ci.name | continue
    let lo := r.range.pos.line; let hi := r.range.endPos.line; let selLo := r.selectionRange.pos.line
    if !spanInRanges lo hi changed then continue
    let uName := (privateToUserName ci.name).toString
    let declUses := info.usesByDecl.getD ci.name #[]
    let isExported := info.exportedConsts.contains ci.name
    let isInst := info.instances.contains ci.name

    -- Rule 9: `foundations-mono-type` (Tier A)
    if rel.startsWith "CslibFrontier/Foundations/" && isExported && !isInst then
      let monoBinders := foundationsMonoTypeBinders ci
      if !monoBinders.isEmpty && lineInRanges selLo changed then
        let hasReason := (Array.range (selLo + 3 - max 1 (lo - 1))).any fun idx =>
          hasSub (info.rawLines[max 1 (lo - 1) + idx - 1]?.getD "") "mono-type:"
        if !hasReason then
          let bList := ", ".intercalate (monoBinders.toList.map (·.toString))
          findings := findings.push (Finding.mk "foundations-mono-type" rel selLo
            s!"Public `{uName}` in `Foundations/` binds `{bList}` at universe `Type`; prefer `Type*` unless fixed to `Type` (or annotate with `-- mono-type: <reason>`).")

    match ci with
    | .defnInfo v =>
      let isAbbrev := if let .abbrev := v.hints then true else false
      let isMeta := metaLines[selLo - 1]?.getD false ||
        (Array.range (selLo + 1 - lo)).any (fun d => hasWordAt info (lo + d) "meta")
      let (assignLn, isTopBy, startsClassical) := inspectDefHeader info selLo hi
      -- Rule 7: `tactic-mode-def` (Tier C)
      if !isAbbrev && !isInst && isTopBy && (lineInRanges selLo changed || lineInRanges assignLn changed) then
        let msg := if startsClassical then
            s!"`def {leafStr uName} ... := by` uses tactic mode starting with `classical`; prefer a term-mode definition with `open Classical in` where possible (AGENTS.md, Proof hygiene)."
          else s!"`def {leafStr uName} ... := by` uses tactic mode; prefer a term-mode definition where possible (AGENTS.md, Proof hygiene)."
        findings := findings.push { rule := "tactic-mode-def", path := rel, line := selLo, message := msg }
      -- Rule 10: `long-inline-def-by` (Tier C)
      if !isMeta && !isTopBy && info.fileWords.contains "by" then
        let (byTotal, byBlocks, byLines) := measureLongInlineBy info selLo hi
        if byTotal ≥ 30 && (lineInRanges selLo changed || byLines.any (lineInRanges · changed)) then
          findings := findings.push (Finding.mk "long-inline-def-by" rel selLo
            s!"`{leafStr uName}` embeds {byTotal} non-blank tactic line(s) across {byBlocks} multi-line `by` block(s); extract long embedded proof blocks to `private theorem`s.")
      -- Rule 6 on defs: `function-extend-handroll` (Tier A)
      if !declUses.any (·.constName == "Function.extend_def") && hasFunctionExtendHandroll v.value then
        let ln := (declUses.find? isChooseUse).map (·.line) |>.getD selLo
        if lineInRanges ln changed then
          findings := findings.push (Finding.mk "function-extend-handroll" rel ln
            "Hand-rolled `if h : ∃ x, f x = y then ... h.choose`; consider `Function.extend`.")

    | .thmInfo v =>
      let typeConsts := v.type.getUsedConstants
      let rwBlocks := collectRewriteBlocks info selLo hi

      -- Rule 5: `eqvgen-induction` (Tier A)
      if hasTrivialEqvGenRec v.value then
        let ln := (declUses.find? fun u =>
          u.constName == "Relation.EqvGen.rec" || u.constName == "Relation.EqvGen.recOn").map (·.line) |>.getD selLo
        if lineInRanges ln changed then
          findings := findings.push (Finding.mk "eqvgen-induction" rel ln
            "`Relation.EqvGen.rec` / `induction` uses boilerplate `refl`/`symm`/`trans` branches; consider Mathlib's `Relation.eqvGen_le`, `Equivalence.eqvGen_iff`, or `Quot.eqvGen_sound`.")

      -- Rule 6 on theorems: `function-extend-handroll` (Tier A)
      if !declUses.any (·.constName == "Function.extend_def") && hasFunctionExtendHandroll v.value then
        let ln := (declUses.find? isChooseUse).map (·.line) |>.getD selLo
        if lineInRanges ln changed then
          findings := findings.push (Finding.mk "function-extend-handroll" rel ln
            "Hand-rolled `if h : ∃ x, f x = y then ... h.choose`; consider `Function.extend`.")

      -- Rule 11: `junk-boundary-lemma` (Tier A)
      if isExported && !isJunkExemptName ci.name then
        let hasLog := typeConsts.contains `Real.log || typeConsts.contains `Real.logb
        let hasDiv := hasNonLitDivExpr v.type
        if hasLog || hasDiv then
          let isLocalAtContra (ln : Nat) : Bool :=
            let s := info.codeLines[ln - 1]?.getD ""
            hasSub s " at " && !hasSub s "⊢" && !hasSub s "*" &&
              ((Array.range 3).any (fun d =>
                ["contradiction", "exfalso", "absurd", "omega", "linarith"].any (hasWordAt info (ln + d))) ||
               (Array.range 4).any (fun d => ln > d && hasWordAt info (ln - d) "by_contra"))
          let mut invoked : Array String := #[]; let mut hitLines : Array Nat := #[]
          if hasLog then
            let hits := declUses.filter fun u =>
              (u.constName == "Real.log_zero" || u.constName == "Real.logb_zero") && !isLocalAtContra u.line
            if !hits.isEmpty then invoked := invoked.push s!"`{hits[0]!.constName}`"; hitLines := hitLines ++ hits.map (·.line)
          if hasDiv then
            let hits := declUses.filter fun u => isJunkDivZeroConst u.constName && !isLocalAtContra u.line
            if !hits.isEmpty then invoked := invoked.push s!"`{hits[0]!.constName}`"; hitLines := hitLines ++ hits.map (·.line)
          if !invoked.isEmpty && (spanInRanges lo selLo changed || hitLines.any (lineInRanges · changed)) then
            findings := findings.push (Finding.mk "junk-boundary-lemma" rel (hitLines.foldl min hi)
              s!"Public `{leafStr uName}` invokes {" and ".intercalate invoked.toList} in its proof; invoking `log_zero`/`logb_zero`/`div_zero` often masks an omitted domain guard (`policy/statements.md`).")

      -- Data-driven Tier B CountRules (Rules 1, 17, 21a/b, 24, 32a/b)
      let mut wfEmitted := false
      if !isTacticFile then
        for cr in countRules do
          if cr.rule == "wram-framed-bypass" && wfEmitted then continue
          if !cr.pathFilter rel || cr.exemptPrefixes.any (fun p => rel.startsWith p) then continue
          if !cr.sigPred typeConsts then continue
          if cr.fileLevelTactic && (if cr.closureKey == "growth_poly" then fileHasGrowthPoly else false) then continue
          let hits := declUses.filter (fun u => cr.combPred u.constName)
          if hits.size < cr.minCount then continue
          if let some cp := cr.corePred then
            if (hits.filter (fun u => cp u.constName)).size < cr.minCore then continue
          if declUses.any (fun u => cr.exclUsePred u.constName) then continue
          if !hits.any (fun u => lineInRanges u.line changed) then continue
          if !cr.fileLevelTactic && declInvokesTactic info lo hi cr.tactics then continue
          let (c', exempt) ← inClosure c cr.closureKey cr.closureRoots; c := c'
          if !exempt then
            findings := findings.push {
              rule := cr.rule, path := rel, line := hits[0]!.line
              message := cr.mkMsg (leafStr uName) hits.size
            }
            if cr.rule == "wram-framed-bypass" then wfEmitted := true

      -- Rule 2: `cast-linarith-bypass` (Tier C)
      if fileHasCastCand && (typeConsts.any (fun n => n == `Real || n == `Rat || n == `Field) ||
          declUses.any (fun u => u.constName == "Real" || u.constName == "Rat" || u.constName == "Field")) then
        let mut castHit : Option (Nat × String) := none
        let mut prevNB : Option (Nat × String) := none
        for ln in [selLo : hi + 1] do
          let s := info.codeLines[ln - 1]?.getD ""; let t := s.trimAscii.toString
          if t.isEmpty then continue
          let linTok? := if hasWordAt info ln "nlinarith" then some "nlinarith"
            else if hasWordAt info ln "linarith" then some "linarith" else none
          if let some ltok := linTok? then
            let sug := if ltok == "nlinarith" then "cast_nlinarith" else "cast_linarith"
            let before := (s.splitOn ltok).headD ""
            if hasSub before "push_cast" && (hasSub before ";" || hasSub before "<;>") &&
                !hasSub before "push_cast [" && !hasSub before "field_simp" && lineInRanges ln changed then
              castHit := some (ln, s!"`push_cast` immediately before `{ltok}`; consider `{sug}` from `CslibFrontier.Tactic.LinarithCast`."); break
            if let some (pLn, pStr) := prevNB then
              if (t.startsWith ltok || t.startsWith s!"constructor <;> {ltok}") &&
                  hasWordAt info pLn "push_cast" && !hasSub pStr "push_cast [" &&
                  !hasWordAt info pLn "field_simp" && !hasWordAt info pLn "linarith" && !hasWordAt info pLn "nlinarith" &&
                  proofIndentOf pStr == proofIndentOf s && (lineInRanges pLn changed || lineInRanges ln changed) then
                castHit := some (pLn, s!"`push_cast` immediately before `{ltok}` (line {ln}); consider `{sug}` from `CslibFrontier.Tactic.LinarithCast`."); break
            if t.startsWith ltok || t.startsWith s!"· {ltok}" then
              let linPI := proofIndentOf s
              for back in [max selLo (ln - 3) : ln] do
                let bs := info.codeLines[back - 1]?.getD ""
                let bTrim := bs.trimAscii.toString
                let bPI := proofIndentOf bs
                if (bTrim.startsWith "have " || bTrim.startsWith "· have ") && bPI ≤ linPI &&
                    hasSub bs ":= by exact_mod_cast" && !hasSub bs "(by exact_mod_cast" &&
                    !hasSub bs "calc" && !hasSub bs "≠" && !hasWordAt info back "field_simp" &&
                    (hasSub bs "ℝ" || hasSub bs "ℚ" || hasWordAt info back "Real" || hasWordAt info back "Rat") &&
                    (lineInRanges back changed || lineInRanges ln changed) then
                  let scopeOk := (Array.range (ln - back)).all fun d =>
                    let mid := info.codeLines[back + d]?.getD ""
                    mid.trimAscii.toString.isEmpty || indentOf mid ≥ bPI
                  let afterHave := (bs.splitOn "have ").tailD [] |>.headD "" |>.trimAscii.toString
                  let hname := (afterHave.splitOn " ").headD "" |>.splitOn ":" |>.headD "" |>.trimAscii.toString
                  let nameClean := hname.isEmpty || hname == "_" || hname.startsWith "(" || hname.startsWith ":" ||
                    (!(hasWordAt info ln hname) &&
                     (Array.range (ln - back - 1)).all (fun d => !hasWordAt info (back + 1 + d) hname) &&
                     Id.run do
                       for k in [ln + 1 : hi + 1] do
                         let ks := info.codeLines[k - 1]?.getD ""
                         if ks.trimAscii.toString.isEmpty then continue
                         if indentOf ks < bPI then break
                         if hasWordAt info k hname then return false
                       return true)
                  if scopeOk && nameClean then
                    castHit := some (back, s!"`exact_mod_cast` followed within {ln - back} line(s) by `{ltok}` (line {ln}); consider `{sug}` from `CslibFrontier.Tactic.LinarithCast`."); break
            if castHit.isSome then break
          prevNB := some (ln, s)
        if let some (ln, msg) := castHit then
          let (c', exempt) ← inClosure c "cast_linarith" #[`CslibFrontier.Tactic.LinarithCast]; c := c'
          if !exempt then findings := findings.push { rule := "cast-linarith-bypass", path := rel, line := ln, message := msg }

      -- Rule 3: `pmf-bypass` (Tier B)
      let pmfComm := declUses.filter (·.constName == "PMF.bind_comm")
      if !pmfComm.isEmpty && !declInvokesTactic info lo hi ["pmf_swap", "pmf_hoist"] then
        let hasCongrBind := declUses.any (·.constName == "congrArg") && declUses.any (·.constName == "PMF.bind") &&
          (Array.range (hi + 1 - lo)).any fun i => hasSub (info.codeLines[lo + i - 1]?.getD "") "congrArg (PMF.bind"
        let mut hit? : Option (Nat × String) := none
        if hasCongrBind && pmfComm.any (fun u => lineInRanges u.line changed) then
          hit? := some (pmfComm[0]!.line, "`PMF.bind_comm` paired with `congrArg (PMF.bind ...)` in one proof; consider `pmf_swap` from `CslibFrontier.Tactic.PMFSwap`.")
        else
          for u in pmfComm do
            for ln in [max lo (u.line - 4) : min hi (u.line + 4) + 1] do
              let s := info.codeLines[ln - 1]?.getD ""
              let isPeel := (hasSub s "congr 1" && (hasWordAt info ln "funext" || hasWordAt info ln "ext" || hasWordAt info ln "with"))
                || hasSub s "congrArg _ (funext"
                || (hasSub s "congr 1" && ln < hi && (hasWordAt info (ln + 1) "funext" || hasWordAt info (ln + 1) "ext"))
              if isPeel && sameBranchWithin info u.line ln 4 (stopOnHave := true) &&
                  (lineInRanges u.line changed || lineInRanges ln changed) then
                hit? := some (min u.line ln, "`PMF.bind_comm` paired with manual bind-peeling; consider `pmf_swap` from `CslibFrontier.Tactic.PMFSwap`."); break
            if hit?.isSome then break
        if let some (ln, msg) := hit? then
          let (c', exempt) ← inClosure c "pmf_swap" #[`CslibFrontier.Tactic.PMFSwap]; c := c'
          if !exempt then findings := findings.push { rule := "pmf-bypass", path := rel, line := ln, message := msg }
      let pmfBB := declUses.filter (·.constName == "PMF.bind_bind")
      let pmfBM := declUses.filter (·.constName == "PMF.bind_map")
      if !pmfBB.isEmpty && !pmfBM.isEmpty then
        if let some (blkLo, _, _) := rwBlocks.find? fun (blo, bhi, txt) =>
            hasSub txt "simp only" &&
            pmfBB.any (fun u => u.line ≥ blo && u.line ≤ bhi) &&
            pmfBM.any (fun u => u.line ≥ blo && u.line ≤ bhi) &&
            spanInRanges blo bhi changed then
          let (c', exempt) ← inClosure c "pmf_norm" #[`CslibFrontier.Languages.Probabilistic.Norm]; c := c'
          if !exempt then
            findings := findings.push (Finding.mk "pmf-bypass" rel blkLo
              "`simp only` rewrites with both `PMF.bind_bind` and `PMF.bind_map`; consider `simp only [pmf_norm]` from `CslibFrontier.Languages.Probabilistic.Norm`.")

      -- Rule 4: `finset-card-bypass` (Tier B)
      let cardUses := declUses.filter (fun u => isBapaCard u.constName)
      if cardUses.size ≥ 2 && info.fileWords.contains "omega" && !declInvokesTactic info lo hi ["finset_card"] then
        for ln in [selLo : hi + 1] do
          if !hasWordAt info ln "omega" || hasSub (info.codeLines[ln - 1]?.getD "") "Nat.cast_sub" then continue
          let near := cardUses.filter fun u => u.line ≤ ln && ln - u.line ≤ 6 && sameBranchWithin info u.line ln 6
          if near.size ≥ 2 && (lineInRanges ln changed || near.any (fun u => lineInRanges u.line changed)) then
            let (c', exempt) ← inClosure c "finset_card" #[`CslibFrontier.Tactic.FinsetCard]; c := c'
            if !exempt then
              findings := findings.push (Finding.mk "finset-card-bypass" rel near[0]!.line
                s!"`{leafStr uName}` combines {near.size} `Finset.card_*` lemmas with `omega` (line {ln}); consider `finset_card` from `CslibFrontier.Tactic.FinsetCard`.")
            break

      -- Rule 13: `update-simp-bypass` (Tier B)
      let updNe := declUses.filter fun u => u.constName == "Function.update_of_ne" || u.constName == "Function.update_noteq"
      let updCore := declUses.filter fun u =>
        u.constName == "Function.update_of_ne" || u.constName == "Function.update_noteq" || u.constName == "Function.update_self"
      let updApply := declUses.filter (·.constName == "Function.update_apply")
      if !isTacticFile && (!updCore.isEmpty || !updApply.isEmpty) && !declInvokesTactic info lo hi ["update_simp"] then
        let mut updHit : Option (Nat × String) := none
        for u in updCore do
          let win := updCore.filter fun v => v.line ≥ u.line && v.line ≤ u.line + 2
          let hasDis := win.any fun v =>
            ["omega", "wram_omega", "stride_omega", "decide", "contradiction"].any (hasWordAt info v.line)
          if win.size ≥ 2 && hasDis && win.any (fun v => lineInRanges v.line changed) then
            updHit := some (u.line, "Chained `Function.update` peeling with inline disproof; consider `update_simp` from `CslibFrontier.Tactic.UpdateSimp`."); break
        if updHit.isNone then
          for u in updNe do
            let win := updNe.filter fun v => v.line ≥ u.line && v.line ≤ u.line + 3
            if win.size ≥ 3 && win.any (fun v => lineInRanges v.line changed) then
              updHit := some (u.line, s!"Chained `Function.update_of_ne` peeling ({win.size} steps); consider `update_simp` from `CslibFrontier.Tactic.UpdateSimp`."); break
        if updHit.isNone then
          for u in updNe do
            let s := info.codeLines[u.line - 1]?.getD ""
            if (hasWordAt info u.line "repeat" || (hasWordAt info u.line "split_ifs" && hasSub s "<;>")) && lineInRanges u.line changed then
              updHit := some (u.line, "Repeated/conditional `Function.update` peeling; consider `update_simp` from `CslibFrontier.Tactic.UpdateSimp`."); break
        if updHit.isNone then
          for u in updApply do
            let s := info.codeLines[u.line - 1]?.getD ""
            let isDisch := hasSub s "disch :=" && (hasWordAt info u.line "omega" || hasWordAt info u.line "decide")
            let hasPrevFunext := (Array.range 3).any fun d =>
              u.line > d && (hasWordAt info (u.line - d) "funext" || hasWordAt info (u.line - d) "ext")
            let nearSplit := !hasPrevFunext && (Array.range 3).any fun d =>
              hasWordAt info (u.line + d) "split_ifs" || hasWordAt info (u.line + d) "if_neg"
            if (isDisch || nearSplit) && lineInRanges u.line changed then
              updHit := some (u.line, "Manual `Function.update_apply` simplification; consider `update_simp` from `CslibFrontier.Tactic.UpdateSimp`."); break
        if let some (ln, msg) := updHit then
          let (c', exempt) ← inClosure c "update_simp" #[`CslibFrontier.Tactic.UpdateSimp]; c := c'
          if !exempt then findings := findings.push { rule := "update-simp-bypass", path := rel, line := ln, message := msg }

      -- Rule 14: `enc-len-bypass` (Tier B)
      let encStruct := declUses.filter (fun u => isEncLenStruct u.constName)
      let encLeaf := declUses.filter fun u =>
        (u.constName.startsWith "Cslib.Encoding." || u.constName.startsWith "Turing.MultiTapeTM.") &&
          ["encUnary_apply", "encBits_apply", "encBool_apply"].contains (leafStr u.constName)
      let listLen := declUses.filter fun u =>
        ["List.length_replicate", "List.length_nil", "List.length_cons", "List.length_append"].contains u.constName
      if !isTacticFile && (!encStruct.isEmpty || (!encLeaf.isEmpty && !listLen.isEmpty)) &&
          !declInvokesTactic info lo hi ["enc_len"] then
        for (blkLo, blkHi, _) in rwBlocks do
          let hasS := encStruct.any fun u => u.line ≥ blkLo && u.line ≤ blkHi
          let hasL := encLeaf.any (fun u => u.line ≥ blkLo && u.line ≤ blkHi) &&
            listLen.any (fun u => u.line ≥ blkLo && u.line ≤ blkHi)
          if !(hasS || hasL) then continue
          if let some (omLn, tok) := followedByArith? info blkHi hi (allowLiaLin := true) then
            if spanInRanges blkLo omLn changed then
              let (c', exempt) ← inClosure c "enc_len" #[`CslibFrontier.Tactic.EncLen]; c := c'
              if !exempt then
                findings := findings.push (Finding.mk "enc-len-bypass" rel blkLo
                  s!"Manual encoding-length expansion immediately before `{tok}` (line {omLn}); consider `enc_len` from `CslibFrontier.Tactic.EncLen`.")
              break

      -- Rule 15: `supp-cases-bypass` (Tier B)
      let suppUses := declUses.filter (fun u => isSuppNormLemma u.constName)
      if !isTacticFile && suppUses.size ≥ 2 && !declInvokesTactic info lo hi ["supp_cases"] then
        let mut hit? : Option (Nat × String) := none
        for (blkLo, blkHi, txt) in rwBlocks do
          if (hasSub txt "simp only" || hasSub txt "rw " || hasSub txt "rw[") && hasSub txt " at " &&
              !hasSub txt "⊢" && !hasSub txt "*" &&
              (suppUses.filter fun u => u.line ≥ blkLo && u.line ≤ blkHi).size ≥ 2 &&
              spanInRanges blkLo blkHi changed then
            hit? := some (blkLo, "Manual support-membership expansion at hypothesis; consider `supp_cases` from `CslibFrontier.Tactic.SuppCases`."); break
        if hit?.isNone then
          let iffMp := suppUses.filter fun u =>
            isSuppIff u.constName && (hasSub (info.codeLines[u.line - 1]?.getD "") ".mp" ||
              hasSub (info.codeLines[u.line - 1]?.getD "") ".1")
          for i in [0 : iffMp.size] do
            if i + 1 < iffMp.size then
              let a := iffMp[i]!; let b := iffMp[i + 1]!
              if sameBranchWithin info a.line b.line 10 (stopOnHave := true) &&
                  (lineInRanges a.line changed || lineInRanges b.line changed) then
                hit? := some (a.line, s!"Chained manual `.mp`/`.1` support-membership inversions (lines {a.line}-{b.line}); consider `supp_cases` from `CslibFrontier.Tactic.SuppCases`."); break
        if let some (ln, msg) := hit? then
          let (c', exempt) ← inClosure c "supp_cases" #[`CslibFrontier.Tactic.SuppCases]; c := c'
          if !exempt then findings := findings.push { rule := "supp-cases-bypass", path := rel, line := ln, message := msg }

      -- Rule 16: `wram-omega-bypass` (Tier C)
      if fileHasWramCand then
        let stdPfx := ["Nat.", "Int.", "List.", "Prod.", "Fin.", "Option.", "Sum.", "Bool.",
          "Set.", "Function.", "Eq.", "Subtype.", "Vector.", "Array.", "BitVec.", "Finset."]
        let mut hit? : Option (Nat × String) := none
        for ln in [selLo : hi + 1] do
          let isUnf := hasWordAt info ln "unfold"
          let s := info.codeLines[ln - 1]?.getD ""
          let isDsimp := hasSub s "dsimp only ["; let isSimp := hasSub s "simp only ["
          if !(isUnf || isDsimp || isSimp) || hasSub s "try unfold" then continue
          let some (omLn, _) := followedByArith? info ln hi | continue
          if !spanInRanges ln omLn changed then continue
          let hasFits := isWramFile && (hasWordAt info ln "Fits" ||
            declUses.any (fun u => u.line == ln && u.constName == "Cslib.WordRAM.Fits"))
          let hasWramArith := info.wramArithDecls.toArray.any (hasWordAt info ln)
          let domUses := declUses.filter fun u => u.line == ln && !stdPfx.any (fun p => u.constName.startsWith p)
          if hasFits then
            hit? := some (ln, s!"Manual unfolding of `Fits` immediately before `omega` (line {omLn}); consider `fits` or `wram_omega` from `CslibFrontier.Tactic.WramOmega`."); break
          else if hasWramArith then
            hit? := some (ln, s!"Manual unfolding of `@[wram_arith]` definition(s) immediately before `omega` (line {omLn}); consider `wram_omega` from `CslibFrontier.Tactic.WramOmega`."); break
          else if !isSimp && hasSub rel "WordRAM" && domUses.size ≥ 2 then
            hit? := some (ln, s!"Manual `unfold`/`dsimp only` of {domUses.size} definitions immediately before `omega` (line {omLn}) in a WordRAM proof; consider `@[wram_arith]` + `wram_omega`."); break
        if let some (ln, msg) := hit? then
          let (c', exempt) ← inClosure c "wram_omega" #[`CslibFrontier.Tactic.WramOmega]; c := c'
          if !exempt then findings := findings.push { rule := "wram-omega-bypass", path := rel, line := ln, message := msg }

      -- Rule 18: `negligible-bypass` (Tier B)
      if !isTacticFile && !rel.startsWith "CslibFrontier/Crypto/Negligible" &&
          !hasSub uName "not_negligible_" && !declInvokesTactic info lo hi ["negligible"] then
        let negBounds := declUses.filter (fun u => isNegBound u.constName)
        let negCombs := declUses.filter (fun u => isNegComb u.constName)
        if (!negBounds.isEmpty || negCombs.size ≥ 2) && !declUses.any (fun u => hasSub u.constName "not_negligible_") then
          let negNear := declUses.filter fun u =>
            isNegComb u.constName || u.constName == "Real.toNNReal" || leafStr u.constName == "negligible_geometric"
          let mut hit? : Option (Nat × String) := none
          for b in negBounds do
            if let some p := negNear.find? (fun n => sameBranchWithin info b.line n.line 10 (stopOnHave := true)) then
              if lineInRanges b.line changed || lineInRanges p.line changed then
                hit? := some (b.line, "upper-bound + closure combinator"); break
          if hit?.isNone && negCombs.size ≥ 2 && negCombs.any (fun u => lineInRanges u.line changed) then
            hit? := some (negCombs[0]!.line, s!"{negCombs.size} closure combinators")
          if let some (ln, kind) := hit? then
            let (c', exempt) ← inClosure c "negligible" #[`CslibFrontier.Tactic.Negligible]; c := c'
            if !exempt then
              findings := findings.push (Finding.mk "negligible-bypass" rel ln
                s!"Manual `Negligible` proof ({kind}); consider `negligible` / `negligible using` from `CslibFrontier.Tactic.Negligible`.")

      -- Rules 19 & 29: `ennreal-to-real-bypass` & `ennreal-to-nnreal-bypass` (Tier B)
      if !isTacticFile && declUses.any (·.constName.startsWith "ENNReal.") then
        let isRPush (s : String) := s.startsWith "ENNReal." &&
          ["toReal_add", "toReal_mul", "toReal_sum", "toReal_prod", "toReal_pow", "toReal_inv",
            "toReal_div", "toReal_natCast", "toReal_ofNat", "toReal_one", "toReal_zero",
            "toReal_ofReal", "toReal_sub_of_le", "tsum_toReal_eq", "coe_toReal", "toReal_rpow"].contains (leafStr s)
        let isRSide (s : String) := s.startsWith "ENNReal." &&
          ["toReal_add", "toReal_sum", "toReal_sub_of_le", "tsum_toReal_eq", "toReal_ofReal", "toReal_rpow"].contains (leafStr s)
        let isRNontriv (s : String) := isRPush s && !["toReal_natCast", "toReal_ofNat", "toReal_one", "toReal_zero"].contains (leafStr s)
        let isRBridge (s : String) := s.startsWith "ENNReal." &&
          ["toReal_mono", "toReal_strict_mono", "toReal_le_toReal", "toReal_lt_toReal",
            "toReal_eq_toReal_iff", "toReal_eq_toReal_iff'", "ofReal_le_iff_le_toReal", "le_ofReal_iff_toReal_le"].contains (leafStr s)
        if let some f := checkEnnPush info "ennreal-to-real-bypass" "ENNReal.toReal" "ennreal_to_real"
            "CslibFrontier.Tactic.ENNRealToReal" isRPush isRSide isRNontriv isRBridge declUses rwBlocks lo hi changed then
          let (c', exempt) ← inClosure c "ennreal_to_real" #[`CslibFrontier.Tactic.ENNRealToReal]; c := c'
          if !exempt then findings := findings.push f
        let isNPush (s : String) := s.startsWith "ENNReal." &&
          ["toNNReal_add", "toNNReal_mul", "toNNReal_sum", "toNNReal_prod", "toNNReal_pow",
            "toNNReal_inv", "toNNReal_div", "toNNReal_natCast", "toNNReal_ofNat", "toNNReal_one",
            "toNNReal_zero", "toNNReal_coe", "toNNReal_sub", "coe_toNNReal"].contains (leafStr s)
        let isNSide (s : String) := s.startsWith "ENNReal." &&
          ["toNNReal_add", "toNNReal_sum", "toNNReal_sub", "coe_toNNReal"].contains (leafStr s)
        let isNNontriv (s : String) := isNPush s && !["toNNReal_natCast", "toNNReal_ofNat", "toNNReal_one", "toNNReal_zero"].contains (leafStr s)
        let isNBridge (s : String) := s.startsWith "ENNReal." &&
          ["toNNReal_mono", "toNNReal_le_toNNReal", "toNNReal_eq_toNNReal_iff", "toNNReal_eq_toNNReal_iff'",
            "coe_le_iff_le_toNNReal", "le_coe_iff_toNNReal_le", "toNNReal_le_iff_le_coe", "coe_le_toNNReal_iff"].contains (leafStr s)
        if let some f := checkEnnPush info "ennreal-to-nnreal-bypass" "ENNReal.toNNReal" "ennreal_to_nnreal"
            "CslibFrontier.Tactic.ENNRealToNNReal" isNPush isNSide isNNontriv isNBridge declUses rwBlocks lo hi changed then
          let (c', exempt) ← inClosure c "ennreal_to_nnreal" #[`CslibFrontier.Tactic.ENNRealToNNReal]; c := c'
          if !exempt then findings := findings.push f

      -- Rule 20: `game-hop-bypass` (Tier B)
      if !isTacticFile then
        let isTri (s : String) := s == "Cslib.Probability.CloseTo.trans" ||
          ((hasSub s ".Game." || hasSub s ".Encryption." || hasSub s ".Experiment.") &&
            ["advantage_triangle", "coe_advantage_triangle_add"].contains (leafStr s))
        let isPeel (s : String) := s == "Cslib.Probability.CloseTo.bind_right" ||
          ((hasSub s ".Game." || hasSub s ".Encryption." || hasSub s ".Experiment.") &&
            ["advantage_bind_le", "advantage_bind_le_of_support", "advantage_bind_le_nnreal",
              "coe_advantage_bind_le_of_support", "coe_advantage_runStatelessOracle_le_of_support",
              "runStatelessOracle_congr_on_support"].contains (leafStr s))
        let tris := declUses.filter (fun u => isTri u.constName)
        let peels := declUses.filter (fun u => isPeel u.constName)
        if !tris.isEmpty || peels.size ≥ 2 then
          let (c', exempt) ← inClosure c "game_hop" #[`CslibFrontier.Tactic.GameHop]; c := c'
          if !exempt then
            let mut triLn := 0
            if !tris.isEmpty && !declInvokesTactic info lo hi ["game_trans"] then
              if tris.size ≥ 2 && tris.any (fun u => lineInRanges u.line changed) then
                triLn := tris[0]!.line
                findings := findings.push (Finding.mk "game-hop-bypass" rel triLn
                  s!"Chained manual game-hop triangle steps ({tris.size} calls); consider `game_trans` from `CslibFrontier.Tactic.GameHop`.")
              else if tris.size == 1 then
                let t := tris[0]!
                let sups := declUses.filter fun u =>
                  (u.constName == "NNReal.coe_le_coe" || u.constName == "NNReal.coe_add" || leafStr u.constName == "advantage_comm")
                  && sameBranchWithin info t.line u.line 6
                if !sups.isEmpty && (lineInRanges t.line changed || sups.any (fun u => lineInRanges u.line changed)) then
                  triLn := t.line
                  findings := findings.push (Finding.mk "game-hop-bypass" rel triLn
                    "Manual game-hop triangle step with symmetry/coercion plumbing; consider `game_trans` from `CslibFrontier.Tactic.GameHop`.")
            if peels.size ≥ 2 && !declInvokesTactic info lo hi ["peel_binds"] then
              for i in [0 : peels.size - 1] do
                let a := peels[i]!; let b := peels[i + 1]!
                if a.line != triLn && sameBranchWithin info a.line b.line 15 (stopOnHave := true) &&
                    (lineInRanges a.line changed || lineInRanges b.line changed) then
                  findings := findings.push (Finding.mk "game-hop-bypass" rel a.line
                    s!"Chained manual bind-peeling steps (lines {a.line}-{b.line}); consider `peel_binds` from `CslibFrontier.Tactic.GameHop`.")
                  break

      -- Rule 22: `fits-bypass` (Tier B)
      if !isTacticFile then
        let fitsHits := declUses.filter (·.constName == "Cslib.WordRAM.Fits.of_le")
        if !fitsHits.isEmpty && !declInvokesTactic info lo hi ["fits"] then
          if let some u := fitsHits.find? (fun u => fitsArgIsLinear (info.codeLines[u.line - 1]?.getD "") u.col && lineInRanges u.line changed) then
            let (c', exempt) ← inClosure c "fits" #[`CslibFrontier.Tactic.Fits]; c := c'
            if !exempt then
              findings := findings.push (Finding.mk "fits-bypass" rel u.line
                "Manual linear `Fits.of_le` word-size bound; consider `fits` from `CslibFrontier.Tactic.Fits`.")

      -- Rule 23: `stride-omega-bypass` (Tier C)
      if !isTacticFile && hasSub rel "WordRAM" && !declInvokesTactic info lo hi ["stride_omega"] then
        let isSMul (s : String) := ["Nat.mul_le_mul_left", "Nat.mul_le_mul_right", "Nat.mul_lt_mul_left",
          "Nat.mul_lt_mul_right", "Nat.mul_le_mul_of_pos_left", "Nat.mul_le_mul_of_pos_right",
          "Nat.mul_lt_mul_of_pos_left", "Nat.mul_lt_mul_of_pos_right"].contains s
        let isSDm (s : String) := ["Nat.div_add_mod", "Nat.div_add_mod'", "Nat.mul_add_div",
          "Nat.add_mul_div_left", "Nat.add_mul_div_right", "Nat.mul_add_mod",
          "Nat.div_lt_of_lt_mul", "Nat.lt_div_iff_mul_lt", "Nat.le_div_iff_mul_le"].contains s
        let mulHits := declUses.filter (fun u => isSMul u.constName)
        let dmHits := declUses.filter (fun u => isSDm u.constName)
        if !mulHits.isEmpty || !dmHits.isEmpty then
          let hasExcl := typeConsts.any (fun n => n == `Real || n == `Nat.clog || n == `Nat.log) ||
            declUses.any (fun u => u.constName == "Real" || u.constName == "Nat.clog" ||
              u.constName == "Nat.log" || hasSub u.constName "iterLog" ||
              hasSub u.constName "iterClog" || u.constName.startsWith "Nat.pow_") ||
            declInvokesTactic info lo hi ["nlinarith", "ring"]
          if !hasExcl then
            let succHits := declUses.filter fun u =>
              ["Nat.succ_mul", "Nat.mul_succ", "Nat.add_one_mul", "Nat.mul_add_one"].contains u.constName
            let dmSup := declUses.filter fun u =>
              ["Nat.div_eq_of_lt", "Nat.mod_lt", "Nat.mul_comm", "mul_comm"].contains u.constName
            let mut hit? : Option (Nat × String) := none
            for m in mulHits do
              if let some sc := succHits.find? (fun x => sameBranchWithin info m.line x.line 4) then
                if lineInRanges m.line changed || lineInRanges sc.line changed then
                  hit? := some (m.line, "strided product monotonicity + `succ_mul`/`mul_succ`"); break
              if hasWordAt info m.line "have" && !hasSub (info.codeLines[m.line - 1]?.getD "") "^" then
                for omLn in [m.line : min hi (m.line + 3) + 1] do
                  if hasWordAt info omLn "omega" && sameBranchWithin info m.line omLn 3 &&
                      (lineInRanges m.line changed || lineInRanges omLn changed) then
                    hit? := some (m.line, "strided product `have` + `omega`"); break
              if hit?.isSome then break
            if hit?.isNone then
              for d in dmHits do
                if hasSub (info.codeLines[d.line - 1]?.getD "") "^" then continue
                if let some sp := dmSup.find? (fun x => sameBranchWithin info d.line x.line 5) then
                  if lineInRanges d.line changed || lineInRanges sp.line changed then
                    hit? := some (d.line, "variable-divisor `div`/`mod` arithmetic"); break
                for omLn in [d.line : min hi (d.line + 5) + 1] do
                  if hasWordAt info omLn "omega" && sameBranchWithin info d.line omLn 5 &&
                      (lineInRanges d.line changed || lineInRanges omLn changed) then
                    hit? := some (d.line, "variable-divisor `div`/`mod` arithmetic"); break
                if hit?.isSome then break
            if let some (ln, kind) := hit? then
              let (c', exempt) ← inClosure c "stride_omega" #[`CslibFrontier.Tactic.StrideOmega]; c := c'
              if !exempt then
                findings := findings.push (Finding.mk "stride-omega-bypass" rel ln
                  s!"Manual WordRAM {kind}; consider `stride_omega` from `CslibFrontier.Tactic.StrideOmega`.")

      -- Rule 25: `compute-degree-bypass` (Tier B; recognizes BOTH `compute_degree` AND `nat_degree`!)
      if !isTacticFile && !declInvokesTactic info lo hi ["compute_degree", "compute_degree!", "nat_degree"] then
        let degCombs := declUses.filter fun u => isPolyDegAll u.constName && hasSub u.constName "_le"
        let degAll := declUses.filter (fun u => isPolyDegAll u.constName)
        if !degCombs.isEmpty && degAll.size ≥ 2 && !typeConsts.contains ``LT.lt &&
            !declUses.any (fun u => u.constName == "Finset.sum" || u.constName == "Finset.prod" ||
              hasSub u.constName "comp_le" || u.constName == "lt_of_le_of_lt" || u.constName == "max_lt") then
          for cl in degCombs do
            let near := degAll.filter fun a => sameBranchWithin info cl.line a.line 8 (stopOnHave := true) (stopOnCalc := true)
            let mut dist : Std.HashSet String := {}
            for a in near do dist := dist.insert a.constName
            if dist.size ≥ 2 && near.any (fun a => lineInRanges a.line changed) then
              findings := findings.push (Finding.mk "compute-degree-bypass" rel cl.line
                s!"Manual univariate polynomial degree bound ({dist.size} degree lemmas); consider `compute_degree` / `compute_degree!` or `nat_degree`.")
              break

      -- Rule 26: `valid-prog-bypass` (Tier B)
      if !isTacticFile && !fileHasValidProg then
        let isMC (s : String) := hasSub s "memoryCost_" &&
          ["memoryCost_pure", "memoryCost_bind", "memoryCost_bind'", "memoryCost_ite",
            "memoryCost_read", "memoryCost_write", "memoryCost_alloc", "memoryCost_allocDirty"].contains (leafStr s)
        let mcAll := declUses.filter (fun u => isMC u.constName)
        let mcNp := mcAll.filter (fun u => leafStr u.constName != "memoryCost_pure")
        let vpHits := declUses.filter (fun u => isValidProgComb u.constName)
        if !mcNp.isEmpty || vpHits.size ≥ 3 then
          let mut hit? : Option (Nat × String) := none
          for (blkLo, blkHi, txt) in rwBlocks do
            if !(hasSub txt "simp only" || hasSub txt "rw " || hasSub txt "rw[") || hasSub txt " at " then continue
            let nNp := (mcNp.filter fun u => u.line ≥ blkLo && u.line ≤ blkHi).size
            let nAll := (mcAll.filter fun u => u.line ≥ blkLo && u.line ≤ blkHi).size
            if nNp ≥ 2 && spanInRanges blkLo blkHi changed then
              hit? := some (blkLo, s!"Manual `memoryCost` unfolding ({nAll} lemmas); consider `prog_cost` from `CslibFrontier.Tactic.ValidProg`."); break
            else if nNp ≥ 1 && nAll ≥ 2 then
              if let some (omLn, _) := followedByArith? info blkHi hi then
                if spanInRanges blkLo omLn changed then
                  hit? := some (blkLo, s!"Manual `memoryCost` unfolding ({nAll} lemmas); consider `prog_cost` from `CslibFrontier.Tactic.ValidProg`."); break
          if hit?.isNone && vpHits.size ≥ 3 && vpHits.any (fun u => lineInRanges u.line changed) then
            hit? := some (vpHits[0]!.line, s!"Manual `ValidProg` decomposition ({vpHits.size} steps); consider `valid_prog` from `CslibFrontier.Tactic.ValidProg`.")
          if let some (ln, msg) := hit? then
            let (c', exempt) ← inClosure c "valid_prog" #[`CslibFrontier.Tactic.ValidProg]; c := c'
            if !exempt then findings := findings.push { rule := "valid-prog-bypass", path := rel, line := ln, message := msg }

      -- Rule 27: `circuit-bound-bypass` (Tier B)
      if !isTacticFile && typeConsts.contains ``LE.le && !declInvokesTactic info lo hi ["circuit_bound"] then
        let qualHits := declUses.filter (fun u => isCircuitQual u.constName)
        if !qualHits.isEmpty then
          let coreHits := declUses.filter fun u =>
            isCircuitQual u.constName ||
              ((leafStr u.constName |>.startsWith "depth_") || (leafStr u.constName |>.startsWith "depthWith_") ||
                (leafStr u.constName |>.startsWith "size_")) && u.constName.endsWith "Circuit_le"
          let supHits := declUses.filter fun u =>
            u.constName == "max_le" || u.constName == "Nat.add_le_add" ||
              (hasSub u.constName ".Circuit." && ["depth_wiring", "depth_oneGate", "depthWith_wiring",
                "depthWith_oneGate", "size_wiring", "size_oneGate"].contains (leafStr u.constName))
          let mut hit? : Option (Nat × String) := none
          for q in qualHits do
            let nearC := coreHits.filter fun a => (a.line != q.line || a.col != q.col) && sameBranchWithin info q.line a.line 8 (stopOnCalc := true)
            if !nearC.isEmpty && (lineInRanges q.line changed || nearC.any (fun a => lineInRanges a.line changed)) then
              hit? := some (q.line, s!"Chained manual circuit/formula depth/size bounds ({nearC.size + 1} lemmas); consider `circuit_bound` from `CslibFrontier.Tactic.CircuitBound`."); break
            let nearS := supHits.filter fun s => sameBranchWithin info q.line s.line 6 (stopOnCalc := true)
            if !nearS.isEmpty && (lineInRanges q.line changed || nearS.any (fun s => lineInRanges s.line changed)) then
              hit? := some (q.line, "Manual circuit/formula depth/size bound paired with `max_le`/`add_le_add`/wiring plumbing; consider `circuit_bound` from `CslibFrontier.Tactic.CircuitBound`."); break
          if let some (ln, msg) := hit? then
            let (c', exempt) ← inClosure c "circuit_bound" #[`CslibFrontier.Tactic.CircuitBound, `CslibFrontier.Computability.Circuit.Simps]; c := c'
            if !exempt then findings := findings.push { rule := "circuit-bound-bypass", path := rel, line := ln, message := msg }

      -- Rule 28: `fin-index-bypass` (Tier B)
      if !isTacticFile && info.fileWords.contains "omega" && !declInvokesTactic info lo hi ["fin_index"] then
        let finAll := declUses.filter (fun u => isFinAll u.constName)
        let finVal := declUses.filter (·.constName.startsWith "Fin.val_")
        if !finAll.isEmpty || !finVal.isEmpty then
          let mut hit? : Option (Nat × String) := none
          for (blkLo, blkHi, txt) in rwBlocks do
            let ls := finAll.filter fun u => u.line ≥ blkLo && u.line ≤ blkHi
            if ls.size < 2 then continue
            if !(hasSub txt "simp only" || hasSub txt "rw " || hasSub txt "rw[") || hasSub txt "-Fin." then continue
            let mut dist : Std.HashSet String := {}; let mut hasCore := false
            for u in ls do
              dist := dist.insert u.constName
              if !["Fin.val_succ", "Fin.val_pred", "Fin.val_last", "Fin.val_zero", "Fin.val_one"].contains u.constName then
                hasCore := true
            let hasExcl := declUses.any fun u => u.line ≥ blkLo && u.line ≤ blkHi &&
              (["Finset.", "Set.", "List.", "PMF.", "Multiset.", "Fintype.", "Option.", "Sum.",
                "Bool."].any (fun p => u.constName.startsWith p) || hasSub u.constName "Formula.realize_")
            if hasCore && dist.size ≥ 2 && !hasExcl then
              if let some (omLn, _) := followedByArith? info blkHi hi then
                if spanInRanges blkLo omLn changed then
                  hit? := some (blkLo, s!"Manual `Fin` value expansion ({dist.size} lemmas) immediately before `omega` (line {omLn}); consider `fin_index` from `CslibFrontier.Tactic.FinIndex`."); break
          if hit?.isNone then
            for u in finVal do
              let s := info.codeLines[u.line - 1]?.getD ""
              if hasSub s "simp [" && !hasSub s "simp only" &&
                  (declUses.filter (·.line == u.line)).all (·.constName.startsWith "Fin.val_") then
                if let some (omLn, _) := followedByArith? info u.line hi then
                  if spanInRanges u.line omLn changed then
                    hit? := some (u.line, s!"Manual `Fin` value expansion (`simp [Fin.val_*]`) immediately before `omega` (line {omLn}); consider `fin_index` from `CslibFrontier.Tactic.FinIndex`."); break
          if let some (ln, msg) := hit? then
            let (c', exempt) ← inClosure c "fin_index" #[`CslibFrontier.Tactic.FinIndex]; c := c'
            if !exempt then findings := findings.push { rule := "fin-index-bypass", path := rel, line := ln, message := msg }

      -- Rule 30: `total-degree-bypass` (Tier B)
      if !isTacticFile && !declInvokesTactic info lo hi ["total_degree"] then
        let tdAll := declUses.filter (fun u => isTotalDegAll u.constName)
        let tdCombs := tdAll.filter fun u =>
          !["totalDegree_neg", "totalDegree_C", "totalDegree_X", "totalDegree_X_le",
            "totalDegree_X_pow_le", "totalDegree_zero", "totalDegree_one",
            "totalDegree_monomial_le", "totalDegree_le_of_support_subset"].contains (leafStr u.constName)
        if !tdCombs.isEmpty && tdAll.size ≥ 2 && !(typeConsts.contains ``LT.lt && typeConsts.contains `MvPolynomial.totalDegree) then
          for cl in tdCombs do
            let near := tdAll.filter fun a => sameBranchWithin info cl.line a.line 10 (stopOnHave := true) (stopOnCalc := true)
            let mut dist : Std.HashSet String := {}
            for a in near do dist := dist.insert a.constName
            if dist.size ≥ 2 && near.any (fun a => lineInRanges a.line changed) then
              let (c', exempt) ← inClosure c "total_degree" #[`CslibFrontier.Tactic.TotalDegree]; c := c'
              if !exempt then
                findings := findings.push (Finding.mk "total-degree-bypass" rel cl.line
                  s!"Manual `MvPolynomial.totalDegree` bound ({dist.size} distinct degree lemmas); consider `total_degree` from `CslibFrontier.Tactic.TotalDegree`.")
              break

      -- Rule 31: `uniform-relabel-bypass` (Tier B)
      if !isTacticFile then
        let urHits := declUses.filter fun u =>
          ["uniformOfFintype_bind_bijective", "uniformOfFintype_bind_equiv",
            "uniformOfFintype_map_bijective", "uniformOfFintype_map_equiv",
            "uniformOfFintype_bind_bind_equiv"].contains (leafStr u.constName)
        let bcHits := declUses.filter (·.constName == "PMF.bind_const")
        if !urHits.isEmpty || !bcHits.isEmpty then
          let mut hit? : Option (Nat × String) := none
          if !urHits.isEmpty && !declInvokesTactic info lo hi ["relabel_uniform"] then
            let nonBij := declUses.filter fun u =>
              ["uniformOfFintype_prod_map_fst", "uniformOfFintype_prod_map_snd",
                "uniformOfFintype_pi_map_comp_embedding", "uniformOfFintype_map_addHom",
                "uniformOfFintype_map_surjective", "uniformOfFintype_map_linearMap"].contains (leafStr u.constName)
            let specP := declUses.filter fun u =>
              ["Equiv.prodAssoc", "Equiv.prodComm", "Equiv.prodCongr",
                "Fintype.bijective_iff_injective_and_card", "Function.Involutive.bijective",
                "Finite.injective_iff_bijective"].contains u.constName || leafStr u.constName == "uniformOfFintype_prod"
            let genP := declUses.filter fun u =>
              ["PMF.bind_map", "PMF.map_bind", "PMF.map_comp", "PMF.bind_bind"].contains u.constName
            for u in urHits do
              let us := info.codeLines[u.line - 1]?.getD ""
              if (hasSub us " at " && !hasSub us "⊢") ||
                  nonBij.any (fun nb => nb.line + 2 ≥ u.line && u.line + 2 ≥ nb.line) then continue
              let isExact := us.trimAscii.toString.startsWith "exact " || us.trimAscii.toString.startsWith "· exact "
              let ok := specP.any (fun p => sameBranchWithin info u.line p.line (if isExact then 4 else 10) (stopOnHave := true))
                || (!isExact && genP.any (fun p => sameBranchWithin info u.line p.line 10 (stopOnHave := true)))
                || (Array.range (min hi (u.line + 10) + 1 - max lo (u.line - 10))).any fun d =>
                    let ln := max lo (u.line - 10) + d; let l := info.codeLines[ln - 1]?.getD ""
                    hasSub l "congrArg _ (funext" || (!isExact && hasSub l "congr 1" && hasWordAt info ln "funext")
              if ok && lineInRanges u.line changed then
                hit? := some (u.line, "Manual `uniformOfFintype` relabeling paired with `PMF`/equiv/bijectivity plumbing; consider `relabel_uniform` from `CslibFrontier.Tactic.UniformRelabel`."); break
          if hit?.isNone && !bcHits.isEmpty && !declInvokesTactic info lo hi ["drop_uniform"] then
            for b in bcHits do
              let bs := info.codeLines[b.line - 1]?.getD ""
              let isRev := hasSub bs "← PMF.bind_const" || hasSub bs "<- PMF.bind_const"
              let hasConv := isRev && (Array.range (b.line + 1 - max lo (b.line - 6))).any fun d =>
                let ln := max lo (b.line - 6) + d
                hasWordAt info ln "conv" || hasWordAt info ln "conv_lhs" || hasWordAt info ln "conv_rhs"
              let hasPeel := (hasSub bs "congr 1" && (hasWordAt info b.line "funext" || hasWordAt info b.line "ext" || hasWordAt info b.line "with"))
                || (hasSub bs "congrArg" && hasWordAt info b.line "funext")
                || (hasSub bs ".trans" && hasWordAt info b.line "funext")
              if (hasConv || hasPeel) && lineInRanges b.line changed then
                hit? := some (b.line, "Manual `PMF.bind_const` unused-sample introduction/elimination plumbing; consider `drop_uniform` from `CslibFrontier.Tactic.UniformRelabel`."); break
          if let some (ln, msg) := hit? then
            let (c', exempt) ← inClosure c "uniform_relabel" #[`CslibFrontier.Tactic.UniformRelabel]; c := c'
            if !exempt then findings := findings.push { rule := "uniform-relabel-bypass", path := rel, line := ln, message := msg }

      -- Rule 32c (`wram_fold`) & Rule 33 (`framed-triple-unpack-bypass`)
      if !isTacticFile && !wfEmitted && hasSub rel "WordRAM" && !isWramSigned &&
          !typeConsts.any (fun n => hasSub n.toString "PointerMachine" || hasSub n.toString "Program.ExecWithin") then
        let iterHit := declUses.find? fun u =>
          u.constName == "Cslib.WordRAM.ExecWithin.loop_iter" || u.constName == "Cslib.WordRAM.WP.loop_iter"
        let exitHit := declUses.find? fun u =>
          u.constName == "Cslib.WordRAM.ExecWithin.loop_exit" || u.constName == "Cslib.WordRAM.WP.loop_exit"
        if let (some it, some ex) := (iterHit, exitHit) then
          if !declUses.any (fun u => leafStr u.constName == "loop_list") &&
              !declInvokesTactic info lo hi ["wram_fold"] &&
              (Array.range (hi + 1 - lo)).any (fun i => hasSub (info.codeLines[lo + i - 1]?.getD "") "| nil") &&
              (Array.range (hi + 1 - lo)).any (fun i => hasSub (info.codeLines[lo + i - 1]?.getD "") "| cons") &&
              (lineInRanges it.line changed || lineInRanges ex.line changed) then
            let (c', exempt) ← inClosure c "wram_fold" #[`CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop]; c := c'
            if !exempt then
              findings := findings.push (Finding.mk "wram-framed-bypass" rel (min it.line ex.line)
                "Manual list induction with `loop_iter`/`loop_exit`; consider `wram_fold` from `CslibFrontier.Computability.WordRAM.SymbolicExec.ListLoop`.")
              wfEmitted := true
      if !isTacticFile && !wfEmitted then
        let cod := codomainOf v.type
        let isFtCod := match cod.getAppFn with | .const n _ => leafStr n.toString == "FramedTriple" | _ => false
        if isFtCod && !cod.isAppOf ``Iff then
          let unpackUses := declUses.filter fun u =>
            (leafStr u.constName == "framedTriple_iff" || leafStr u.constName == "framedTriple_iff_realization") &&
            let s := info.codeLines[u.line - 1]?.getD ""
            hasSub s ".mp" || hasSub s ".1" || ((hasWordAt info u.line "rw" || hasWordAt info u.line "erw" || hasWordAt info u.line "simp") && hasSub s " at ")
          if !unpackUses.isEmpty && unpackUses.any (fun u => lineInRanges u.line changed) then
            let (c', exempt) ← inClosure c "wram_framed_triple" #[`CslibFrontier.Computability.WordRAM.Realization.FramedLoop]; c := c'
            if !exempt then
              findings := findings.push (Finding.mk "framed-triple-unpack-bypass" rel unpackUses[0]!.line
                "Manual unpack of `FramedTriple` via `framedTriple_iff*`; compose via `FramedTriple.{call,seq,weaken}` or `framed_triple`/`framed_walk`.")
    | _ => pure ()

  findings := findings.qsort fun a b => a.line < b.line || (a.line == b.line && a.rule < b.rule)
  return (c, findings)

unsafe def run (libDir srcDir : System.FilePath) (scanAll : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot) (← collectSearchPaths libDir srcDir)
  let stdout ← IO.getStdout
  let targets : Array (Name × Option (Array (Nat × Nat))) ←
    if scanAll then
      let mods ← discoverOleans libDir (libDir / "CslibFrontier")
      pure <| (mods.qsort (fun a b => a.toString < b.toString)).map (·, none)
    else
      let stdin ← IO.getStdin
      let mut reqs : Array (Name × Option (Array (Nat × Nat))) := #[]
      repeat
        let line ← stdin.getLine
        if line.isEmpty then break
        let trimmed := line.trimAscii.toString
        if trimmed.isEmpty then continue
        match trimmed.splitOn "\t" with
        | [m] => reqs := reqs.push (m.toName, none)
        | [m, spec] => reqs := reqs.push (m.toName, parseRanges spec)
        | _ => throw <| IO.userError s!"malformed stdin line: {trimmed}"
      pure reqs
  let mut cache : ClosureCache := { libDir, srcDir }
  let mut scanned := 0
  let mut extraModUsesCount := 0
  let mut missing : Array String := #[]
  let mut incomplete : Array String := #[]
  for (mod, ranges) in targets do
    let loaded ←
      try
        pure (Except.ok (← loadModInfo libDir srcDir mod))
      catch e =>
        pure (Except.error e)
    match loaded with
    | .error e => incomplete := incomplete.push s!"{modToRelPath mod}: {e}"
    | .ok none => missing := missing.push mod.toString
    | .ok (some (info, regions)) =>
      scanned := scanned + 1
      extraModUsesCount := extraModUsesCount + info.extraModUses.size
      unless info.hasIlean do incomplete := incomplete.push s!"{info.relPath}: missing `.ilean` output"
      let (cache', fs) ← checkModule cache info ranges
      cache := cache'
      for f in fs do stdout.putStrLn f.toJson.compress
      if regions.isEmpty then stdout.flush
  stdout.putStrLn <| Json.compress <| Json.mkObj [
    ("summary", Lean.toJson true), ("scanned", Lean.toJson scanned),
    ("extraModUses", Lean.toJson extraModUsesCount),
    ("missing", Lean.toJson missing), ("incomplete", Lean.toJson incomplete)
  ]
  if cache.regions.isEmpty then stdout.flush
  return 0

end Tactics

/-! ## DeadCode: Orphaned `private` decls, duplicate/subsumed imports, unused tactic/private imports -/
namespace DeadCode

open Core

/-- Tracked single-tactic `Mathlib.Tactic.*` modules + pure `CslibFrontier.Tactic.*` modules. -/
def trackedTacticImports : NameSet := Id.run do
  let mut s : NameSet := {}
  let mathlibExtras : List Name :=
    [`Mathlib.Tactic.Ring.RingNF, `Mathlib.Tactic.GCongr, `Mathlib.Tactic.NoncommRing, `Mathlib.Tactic.Zify]
  for m in Tactics.mathlibPureTactics ++ mathlibExtras ++ Tactics.cslibPureTactics do
    s := s.insert m
  return s

structure DeadFinding where
  rule : String
  path : String
  line : Nat
  name : String
  message : String
  deriving Inhabited

def DeadFinding.toJson (f : DeadFinding) : Json :=
  Json.mkObj [("rule", Lean.toJson f.rule), ("path", Lean.toJson f.path),
    ("line", Lean.toJson f.line), ("name", Lean.toJson f.name), ("message", Lean.toJson f.message)]

structure HeaderImp where
  imp : Import
  line : Nat
  endLine : Nat
  hasKeep : Bool
  deriving Inhabited

structure ParsedHeader where
  isModule : Bool
  hasPrelude : Bool
  imports : Array HeaderImp
  isImportOnlyHub : Bool
  hasKeepAll : Bool

/-- Extract the `-- ...` line comment text on a single raw line (ignoring strings, chars, and `/- -/` blocks). -/
def lineCommentOf (raw : String) : Option String := Id.run do
  let mut i : String.Pos.Raw := 0
  let n := raw.rawEndPos
  let mut depth : Nat := 0
  let mut inStr := false
  let mut prevIdent := false
  while i < n do
    let c := i.get raw
    let i1 := i.next raw
    let nxt : Option Char := if i1 < n then some (i1.get raw) else none
    if depth > 0 then
      if c == '/' && nxt == some '-' then depth := depth + 1; i := i1.next raw
      else if c == '-' && nxt == some '/' then depth := depth - 1; i := i1.next raw
      else i := i1
      prevIdent := false
    else if inStr then
      if c == '\\' && i1 < n then i := i1.next raw
      else if c == '"' then inStr := false; i := i1
      else i := i1
      prevIdent := false
    else if c == '-' && nxt == some '-' then
      return some (String.Pos.Raw.extract raw (i1.next raw) n)
    else if c == '/' && nxt == some '-' then depth := 1; prevIdent := false; i := i1.next raw
    else if c == '"' then inStr := true; prevIdent := false; i := i1
    else if c == '\'' && !prevIdent then
      if let some (nextPos, _) := matchCharLitEnd? raw i n then
        prevIdent := false; i := nextPos
      else
        prevIdent := isIdentChar c; i := i1
    else prevIdent := isIdentChar c; i := i1
  return none

/-- Whether a `-- ...` comment body contains `shake: <kind>` at token boundaries. -/
def commentHasShake (cmt : String) (keepAll : Bool) : Bool := Id.run do
  let parts := cmt.splitOn "shake:"
  if parts.length ≤ 1 then return false
  for i in [1 : parts.length] do
    let prev := parts[i - 1]!
    let prevOk := match prev.toList.reverse with
      | [] => true
      | c :: _ => !(c.isAlphanum || c == '_' || c == '-')
    if !prevOk then continue
    let after := parts[i]!.trimAsciiStart.toString
    if keepAll then
      if after.startsWith "keep-all" then
        let rest := (after.drop 8).toString
        if rest.isEmpty || !(isIdentChar (rest.toList.head!)) then return true
    else
      if after.startsWith "keep" then
        let rest := (after.drop 4).toString
        match rest.toList with
        | [] => return true
        | c :: _ => if !(c.isAlphanum || c == '_' || c == '-') then return true
  return false

def lineHasShakeKeep (raw : String) : Bool :=
  match lineCommentOf raw with | some c => commentHasShake c false | none => false

def fileHasShakeKeepAll (rawLines : Array String) : Bool :=
  rawLines.any fun l => hasSub l "keep-all" && match lineCommentOf l with
    | some c => commentHasShake c true | none => false

/-- Reusable header parser state (avoids per-file `mkEmptyEnvironment` allocation). -/
structure HeaderParserCtx where
  env : Environment
  tokens : Parser.TokenTable

def mkHeaderParserCtx : IO HeaderParserCtx := do
  let env ← mkEmptyEnvironment
  let tokens := Parser.Module.updateTokens (Parser.getTokenTable env)
  return { env, tokens }

/-- Source keywords for facade tactic modules whose submodules may be transitively imported by another tactic. -/
def tacticSubtreeWords (mod : Name) : List String :=
  match mod with
  | `Mathlib.Tactic.Ring => ["ring", "ring1", "ring_nf", "ring1_nf", "ring2", "name_poly_vars", "name_power_vars"]
  | `Mathlib.Tactic.Ring.RingNF => ["ring_nf", "ring1_nf"]
  | `Mathlib.Tactic.Linarith => ["linarith", "nlinarith"]
  | `Mathlib.Tactic.NormNum => ["norm_num", "norm_num1"]
  | `Mathlib.Tactic.Positivity => ["positivity"]
  | `Mathlib.Tactic.FieldSimp => ["field_simp", "field_simps", "field"]
  | `Mathlib.Tactic.Abel => ["abel", "abel1", "abel_nf"]
  | `Mathlib.Tactic.GCongr => ["gcongr", "gconvert", "rel"]
  | `Mathlib.Tactic.Zify => ["zify", "qify"]
  | `Mathlib.Tactic.Push => ["push_neg", "push", "push_cast"]
  | `Mathlib.Tactic.SplitIfs => ["split_ifs"]
  | `Mathlib.Tactic.Tauto => ["tauto"]
  | `Mathlib.Tactic.Group => ["group"]
  | `Mathlib.Tactic.Module => ["module"]
  | `Mathlib.Tactic.Omega => ["omega"]
  | `Mathlib.Tactic.LinearCombination => ["linear_combination", "linear_combination'"]
  | `Mathlib.Tactic.NoncommRing => ["noncomm_ring"]
  | `Mathlib.Tactic.FinCases => ["fin_cases"]
  | `Mathlib.Tactic.IntervalCases => ["interval_cases"]
  | `Mathlib.Tactic.ByContra => ["by_contra"]
  | `Mathlib.Tactic.Contrapose => ["contrapose"]
  | `Mathlib.Tactic.Peel => ["peel"]
  | `Mathlib.Tactic.WLOG => ["wlog"]
  | _ => []

def parseHeaderInfo (hctx : HeaderParserCtx) (info : ModInfo) : ParsedHeader := Id.run do
  let hasKeepAll := fileHasShakeKeepAll info.rawLines
  let inputCtx := Parser.mkInputContext info.srcText info.relPath
  let p := Parser.andthenFn Parser.whitespace Parser.Module.header.fn
  let pstate := p.run inputCtx { env := hctx.env, options := {} } hctx.tokens
    (Parser.mkParserState inputCtx.inputString)
  let stx : Syntax := if pstate.stxStack.isEmpty then .missing else pstate.stxStack.back
  let mut isModule := info.exported.isModule
  let mut hasPrelude := false
  let mut imps : Array HeaderImp := #[]
  if let `(Parser.Module.header| $[module%$modTk?]? $[prelude%$preTk?]? $impStxs*) := stx then
    isModule := modTk?.isSome
    hasPrelude := preTk?.isSome
    for ist in impStxs do
      if let `(Parser.Module.import| $[public%$pubTk?]? $[meta%$metaTk?]? import $[all%$allTk?]? $mod) := ist then
        let imp : Import := {
          module := mod.getId
          isExported := if isModule then pubTk?.isSome else true
          isMeta := metaTk?.isSome
          importAll := allTk?.isSome
        }
        let startPos := ist.raw.getPos?.getD 0
        let endPos := ist.raw.getTailPos?.getD startPos
        let line := (inputCtx.fileMap.toPosition startPos).line
        let endLine := (inputCtx.fileMap.toPosition endPos).line
        let mut hasKeep := false
        for ln in [line : endLine + 1] do
          if lineHasShakeKeep (info.rawLines[ln - 1]?.getD "") then hasKeep := true
        imps := imps.push { imp, line, endLine, hasKeep }
  let bodyLine := (inputCtx.fileMap.toPosition pstate.pos).line
  let mut hub := true
  let tailCol := (inputCtx.fileMap.toPosition pstate.pos).column
  if bodyLine ≥ 1 && bodyLine ≤ info.codeLines.size then
    let firstTail := ((info.codeLines[bodyLine - 1]!).drop tailCol).trimAscii.toString
    if !firstTail.isEmpty then hub := false
  if hub then
    for ln in [bodyLine + 1 : info.codeLines.size + 1] do
      if !((info.codeLines[ln - 1]?.getD "").trimAscii.toString.isEmpty) then
        hub := false; break
  return { isModule, hasPrelude, imports := imps, isImportOnlyHub := hub, hasKeepAll }

def fmtImport (isModule : Bool) (imp : Import) : String :=
  let parts : List String :=
    (if isModule && imp.isExported then ["public"] else []) ++
    (if imp.isMeta then ["meta"] else []) ++
    ["import"] ++
    (if imp.importAll then ["all"] else []) ++
    [imp.module.toString]
  " ".intercalate parts

/-- Check 2: Exact duplicate and same-phase subsumed imports (GATE). -/
def checkDuplicateImports (info : ModInfo) (hdr : ParsedHeader) : Array DeadFinding × Std.HashSet Nat := Id.run do
  if hdr.imports.size < 2 then return (#[], {})
  let mut groups : Std.HashMap (Name × Bool) (Array (Nat × HeaderImp)) := {}
  for i in [0 : hdr.imports.size] do
    let hi := hdr.imports[i]!
    let k := (hi.imp.module, hi.imp.isMeta)
    groups := groups.insert k ((groups.getD k #[]).push (i, hi))
  let mut findings : Array DeadFinding := #[]
  let mut dupIdxs : Std.HashSet Nat := {}
  for (_, entries) in groups do
    if entries.size < 2 then continue
    let effPub (h : HeaderImp) : Bool := hdr.isModule && h.imp.isExported
    let mut subsumed : Std.HashSet Nat := {}
    for (idx, h) in entries do
      let ep := effPub h; let ea := h.imp.importAll
      let sub? := entries.find? fun (oidx, o) =>
        oidx != idx &&
        (!ep || effPub o) && (!ea || o.imp.importAll) &&
        (effPub o != ep || o.imp.importAll != ea)
      if let some (_, sup) := sub? then
        subsumed := subsumed.insert idx
        dupIdxs := dupIdxs.insert idx
        findings := findings.push {
          rule := "duplicate_import", path := info.relPath, line := h.line
          name := h.imp.module.toString
          message := s!"redundant `{fmtImport hdr.isModule h.imp}` is subsumed by `{fmtImport hdr.isModule sup.imp}` on line {sup.line} (remove the redundant import)"
        }
    let mut firstByKind : Std.HashMap (Bool × Bool) Nat := {}
    for (idx, h) in entries do
      if subsumed.contains idx then continue
      let kk := (effPub h, h.imp.importAll)
      if let some firstLn := firstByKind[kk]? then
        dupIdxs := dupIdxs.insert idx
        findings := findings.push {
          rule := "duplicate_import", path := info.relPath, line := h.line
          name := h.imp.module.toString
          message := s!"duplicate `{fmtImport hdr.isModule h.imp}` (already imported on line {firstLn}; remove the duplicate)"
        }
      else
        firstByKind := firstByKind.insert kk h.line
  return (findings, dupIdxs)

/-- Extract backticked identifiers listed under `## Main ...` sections in module docstrings. -/
def mainDocListedIds (moduleDocs : Array ModuleDoc) : Std.HashSet String := Id.run do
  let mut out : Std.HashSet String := {}
  for md in moduleDocs do
    let mut inMain := false
    for line in md.doc.splitOn "\n" do
      let t := line.trimAscii.toString
      if t.startsWith "#" then
        inMain := t.startsWith "## Main" || t.startsWith "### Main"
      else if inMain && hasSub line "`" then
        let parts := line.splitOn "`"
        let mut idx := 1
        while idx < parts.length do
          let tok := parts[idx]!.trimAscii.toString
          if !tok.isEmpty && !hasSub tok " " then
            out := out.insert tok
            out := out.insert (leafStr tok)
          idx := idx + 2
  return out

/-- Whether `cand` is a compiler-generated auxiliary belonging to `owner`. -/
def isAuxOf (info : ModInfo) (owner cand : Name) : Bool :=
  cand == owner || (owner.isPrefixOf cand && (isGenerated cand || !info.ranges.contains cand))

/-- Whether declaration at `[lo, selLo]` carries `@[...]` on its header or immediately preceding lines. -/
def hasDeclAttr (info : ModInfo) (lo selLo : Nat) : Bool := Id.run do
  for ln in [max 1 lo : min info.codeLines.size selLo + 1] do
    if hasSub (info.codeLines[ln - 1]!) "@[" then return true
  -- Also check contiguous attribute lines immediately above `lo` (e.g. `set_option ... in\n@[...]\nprivate ...`).
  let mut k := lo - 1
  let mut steps := 0
  while k ≥ 1 && steps < 6 do
    let s := (info.codeLines[k - 1]!).trimAscii.toString
    if hasSub s "@[" then return true
    if s.isEmpty then break
    let ws := info.lineWords[k - 1]!
    if ws.contains "in" || ws.contains "set_option" || ws.contains "open" || ws.contains "omit" ||
        ws.contains "include" || s.startsWith "]" || s.startsWith "," then
      k := k - 1; steps := steps + 1
    else break
  return false

/-- Whether declaration at `[lo, selLo]` has `-- shake: keep` on its header or immediately preceding comments. -/
def hasDeclShakeKeep (info : ModInfo) (lo selLo : Nat) : Bool := Id.run do
  for ln in [max 1 lo : min info.rawLines.size selLo + 1] do
    if lineHasShakeKeep (info.rawLines[ln - 1]!) then return true
  let mut anchor := lo - 1
  -- Skip an immediately preceding `/-- ... -/` docstring block.
  if anchor ≥ 1 then
    let prev := (info.rawLines[anchor - 1]!).trimAscii.toString
    if prev.endsWith "-/" then
      let mut j := anchor
      while j ≥ 1 do
        let s := (info.rawLines[j - 1]!).trimAscii.toString
        if s.startsWith "/--" && !s.startsWith "/---" then
          anchor := j - 1; break
        if s.startsWith "/-" then break
        j := j - 1
  while anchor ≥ 1 do
    let raw := info.rawLines[anchor - 1]!
    let trim := raw.trimAscii.toString
    if trim.startsWith "--" then
      if lineHasShakeKeep raw then return true
      anchor := anchor - 1
    else break
  return false

/-- Check that source header `[lo, selLo]` has an explicit `private` modifier before a
`theorem`/`lemma`/`def`/`abbrev` keyword (excluding macro/elab/simproc/initialize and unmarked
`module`-local declarations outside `public section`). -/
def declKeyword? (info : ModInfo) (lo selLo : Nat) (isThm isAbbrev : Bool) : Option String := Id.run do
  let nonDeclKws := ["macro", "macro_rules", "elab", "elab_rules", "syntax", "notation", "notation3",
    "simproc", "dsimproc", "builtin_simproc", "builtin_dsimproc", "initialize", "builtin_initialize",
    "structure", "inductive", "coinductive", "class", "instance", "opaque", "axiom",
    "enc_structure", "word_enc_structure", "enc_inductive", "dec_structure", "dec_inductive",
    "port_equiv", "derive_encoding"]
  let mut sawPrivate := false
  let mut sawDeclKw : Option String := none
  for ln in [max 1 lo : min info.codeLines.size selLo + 1] do
    for w in tokenizeWordList info.codeLines[ln - 1]! do
      if nonDeclKws.contains w then return none
      if sawDeclKw.isNone then
        if w == "private" then sawPrivate := true
        else if isThm then
          if w == "lemma" then sawDeclKw := some "lemma"
          else if w == "theorem" then sawDeclKw := some "theorem"
        else if isAbbrev then
          if w == "abbrev" then sawDeclKw := some "abbrev"
        else
          if w == "def" then sawDeclKw := some "def"
          else if w == "abbrev" then sawDeclKw := some "abbrev"
  return if sawPrivate then sawDeclKw else none

/-- Check 1: Orphaned `private` declarations (GATE). -/
def checkOrphanedPrivate (info : ModInfo) (importAllTargets : NameSet) : Array DeadFinding := Id.run do
  if importAllTargets.contains info.modName then return #[]
  let isTest := info.relPath.startsWith "CslibFrontierTests/"
  let mut privCands : Array (ConstantInfo × DeclarationRanges × Bool × Bool) := #[]
  let mut privSet : NameSet := {}
  for ci in info.full.constants do
    if !isPrivateName ci.name || isGenerated ci.name || info.projections.contains ci.name ||
        info.instances.contains ci.name || info.deprecated.contains ci.name then continue
    let some r := info.ranges.find? ci.name | continue
    match ci with
    | .thmInfo _ =>
      if !isTest then
        privCands := privCands.push (ci, r, true, false)
        privSet := privSet.insert ci.name
    | .defnInfo v =>
      let isAbbrev := match v.hints with | .abbrev => true | _ => false
      privCands := privCands.push (ci, r, false, isAbbrev)
      privSet := privSet.insert ci.name
    | _ => pure ()
  if privCands.isEmpty then return #[]

  -- Kernel references from all other non-auxiliary constants in this module.
  let mut usedPriv : NameSet := {}
  for c in info.full.constants do
    for u in c.type.getUsedConstants do
      if privSet.contains u && !isAuxOf info u c.name then usedPriv := usedPriv.insert u
    if let some val := c.value? (allowOpaque := true) then
      for u in val.getUsedConstants do
        if privSet.contains u && !isAuxOf info u c.name then usedPriv := usedPriv.insert u

  let mainListed := mainDocListedIds info.moduleDocs
  let hasMacroOrNotation := ["macro", "macro_rules", "notation", "notation3", "elab", "elab_rules", "run_tac"].any
    info.fileWords.contains
  let mut findings : Array DeadFinding := #[]
  for (ci, r, isThm, isAbbrev) in privCands do
    if usedPriv.contains ci.name then continue
    let lo := r.range.pos.line; let hi := r.range.endPos.line; let selLo := r.selectionRange.pos.line
    -- Check `.ilean` references (covers `example`, `#guard`, `#check`, `attribute`, `grind_pattern`, `s!"{...}"`).
    let ileanUsed := (info.ileanLocalUses.getD ci.name #[]).any fun (useLn, parent) =>
      if parent != .anonymous then !isAuxOf info ci.name parent
      else useLn < lo || useLn > hi
    if ileanUsed then continue
    if hasDeclAttr info lo selLo then continue
    if hasDeclShakeKeep info lo selLo then continue
    let some kw := declKeyword? info lo selLo isThm isAbbrev | continue
    let uName := (privateToUserName ci.name).toString
    if mainListed.contains uName || mainListed.contains (leafStr uName) then continue
    -- Local macros / notations quote names as syntax (not elaborated `Expr.const`s or `.ilean` refs).
    if hasMacroOrNotation then
      let leaf := leafStr uName
      if info.fileWords.contains leaf then
        let usedOutside := (Array.range info.lineWords.size).any fun i =>
          let ln := i + 1
          (ln < lo || ln > hi) && info.lineWords[i]!.contains leaf
        if usedOutside then continue
    if isTest then
      if let .defnInfo v := ci then
        let cod := codomainOf v.type
        if !isAbbrev && (cod.isConstOf ``Unit || cod.isConstOf ``PUnit) then continue
        if !isAbbrev && !v.type.isForall && info.docDecls.contains ci.name then
          let hasWhere := (Array.range (min info.codeLines.size hi + 1 - max 1 selLo)).any fun d =>
            hasWordAt info (max 1 selLo + d) "where"
          if hasWhere then continue
    let detail := if isTest then
        s!"orphaned `private {kw} {uName}` has no references in this file (remove it, use it, turn a witness into `example`, or add `-- shake: keep` if it is an intentional compile-time witness)"
      else
        s!"orphaned `private {kw} {uName}` has no references in this file (remove it, use it, or make it public if it is intended API)"
    findings := findings.push { rule := "private", path := info.relPath, line := selLo, name := uName, message := detail }
  return findings

/-- Extract identifier words appearing in `open` / `export` / `scoped[...]` lines. -/
def extractOpenTokens (info : ModInfo) : Std.HashSet String := Id.run do
  if !(info.fileWords.contains "open" || info.fileWords.contains "export" || info.fileWords.contains "scoped") then
    return {}
  let mut toks : Std.HashSet String := {}
  for i in [0 : info.codeLines.size] do
    let ws := info.lineWords[i]!
    if ws.contains "open" || ws.contains "export" || ws.contains "scoped" then
      for w in ws do
        if w != "open" && w != "export" && w != "scoped" && w != "in" && w != "hiding" && w != "renaming" then
          toks := toks.insert w
  return toks

def hasEnvSearchConstruct (info : ModInfo) : Bool :=
  let triggers := ["exact?", "apply?", "rw?", "rw??", "have?", "hint", "try?",
    "library_search", "loogle", "leansearch", "set_library_suggestions",
    "assert_not_exists", "assert_not_imported", "assert_no_sorry",
    "to_additive", "to_dual", "getEnv", "getConstInfo", "findConstVal?",
    "resolveGlobalConst", "realizeGlobalConst", "containsOnBranch", "findAsync?"]
  triggers.any info.fileWords.contains ||
    info.codeLines.any fun l => hasSub l "+suggestions" || hasSub l "suggestions :=" || hasSub l "#find"

/-- Whether any module in `mods` is needed by `M` (via `extraModUses`, `.ilean`, constants, or `indirectModUses`). -/
unsafe def anyModNeeded (cache : ClosureCache) (mods : Array Name)
    (extraMods ileanMods : NameSet) (getUsedConsts : Unit → NameSet)
    (useIlean honorRevUse : Bool) : IO (ClosureCache × Bool) := do
  -- Fast O(1) pass over `extraMods` and `ileanMods` first.
  for m in mods do
    if extraMods.contains m then return (cache, true)
    if useIlean && ileanMods.contains m then return (cache, true)
  if mods.isEmpty then return (cache, false)
  let usedConsts := getUsedConsts ()
  let mut c := cache
  for m in mods do
    let (c', sum?) ← loadModSummary c m
    c := c'
    match sum? with
    | none => return (c, true) -- fail safe if an imported `.olean` is unreadable
    | some s =>
      if honorRevUse && s.isExtraRevUse then return (c, true)
      if s.constNames.any usedConsts.contains then return (c, true)
      if s.indirectUses.any (fun imu => usedConsts.contains imu.declName) then return (c, true)
  return (c, false)

/-- Whether any namespace introduced by `exclMods` and named in `openTokens` is missing from `keptClosure`. -/
unsafe def anyOpenNsExclusive (cache : ClosureCache) (exclMods : Array Name) (keptDirect : Array Name)
    (keptClosure : NameSet) (openTokens : Std.HashSet String) : IO (ClosureCache × Bool) := do
  if openTokens.isEmpty then return (cache, false)
  let mut c := cache
  let mut neededNs : Array String := #[]
  for m in exclMods do
    let (c', sum?) ← loadModSummary c m
    c := c'
    if let some s := sum? then
      for ns in s.pubNamespaces do
        if openTokens.contains (leafStr ns) && !neededNs.contains ns then
          neededNs := neededNs.push ns
  if neededNs.isEmpty then return (c, false)
  let mut rem := neededNs
  -- Check kept direct imports first (fast common path for `Cslib`, `Nat`, etc.).
  for km in keptDirect do
    let (c', sum?) ← loadModSummary c km
    c := c'
    if let some s := sum? then
      rem := rem.filter (!s.pubNamespaces.contains ·)
      if rem.isEmpty then return (c, false)
  for km in keptClosure do
    if keptDirect.contains km then continue
    let (c', sum?) ← loadModSummary c km
    c := c'
    if let some s := sum? then
      rem := rem.filter (!s.pubNamespaces.contains ·)
      if rem.isEmpty then return (c, false)
  return (c, !rem.isEmpty)

unsafe def closureForImp (c : ClosureCache) (imp : Import) : IO (ClosureCache × NameSet) :=
  if imp.importAll then allClosure c imp.module else publicClosure c imp.module

/-- Check 3a (GATE: unused tracked tactic imports) and Check 3b (`--pure-imports` advisory). -/
unsafe def checkUnusedImports (cache : ClosureCache) (info : ModInfo) (hdr : ParsedHeader)
    (dupIdxs : Std.HashSet Nat) (importAllTargets : NameSet) (pureImports : Bool) :
    IO (ClosureCache × Array DeadFinding) := do
  if hdr.hasKeepAll || hdr.isImportOnlyHub || hdr.imports.isEmpty then return (cache, #[])
  let mut c := cache

  -- Non-meta imports (deduplicating duplicates already flagged).
  let mut nonMeta : Array (Nat × HeaderImp) := #[]
  let mut keepMarkedMods : NameSet := {}
  for i in [0 : hdr.imports.size] do
    let hi := hdr.imports[i]!
    if hi.imp.isMeta then continue
    if hi.hasKeep then keepMarkedMods := keepMarkedMods.insert hi.imp.module
    if !dupIdxs.contains i then nonMeta := nonMeta.push (i, hi)

  -- Fast early exits before scanning any `Expr` constants or computing closures!
  if !pureImports then
    let mut tacCands : Std.HashSet Nat := {}
    let mut seenCand : NameSet := {}
    for (idx, hi) in nonMeta do
      let isPriv := !hdr.isModule || !hi.imp.isExported
      let m := hi.imp.module
      if isPriv && !hi.imp.importAll && !hi.hasKeep && !keepMarkedMods.contains m &&
          trackedTacticImports.contains m && !seenCand.contains m then
        -- `deriving Fintype` does not record `Mathlib.Tactic.DeriveFintype` in `extraModUses`.
        if m == `Mathlib.Tactic.DeriveFintype &&
            info.fileWords.contains "deriving" && info.fileWords.contains "Fintype" then
          continue
        tacCands := tacCands.insert idx
        seenCand := seenCand.insert m
    if tacCands.isEmpty then return (c, #[])

    let mut allExtraMods : NameSet := {}
    for u in info.extraModUses do allExtraMods := allExtraMods.insert u.module
    let allUsedRef ← IO.mkRef (none : Option NameSet)
    let getAllUsed : IO NameSet := do
      if let some s ← allUsedRef.get then return s
      let mut s : NameSet := {}
      for ci in info.full.constants do
        for n in ci.type.getUsedConstants do s := s.insert n
        if let some v := ci.value? (allowOpaque := true) then
          for n in v.getUsedConstants do s := s.insert n
      allUsedRef.set (some s)
      return s
    let openTokens := extractOpenTokens info
    let mut impClosures : Array (Nat × HeaderImp × NameSet) := #[]
    let mut modCounts : Std.HashMap Name Nat := {}
    for (idx, hi) in nonMeta do
      let (c', clos) ← closureForImp c hi.imp; c := c'
      impClosures := impClosures.push (idx, hi, clos)
      for m in clos do modCounts := modCounts.insert m (modCounts.getD m 0 + 1)
    let mut kept : Array (Nat × HeaderImp × NameSet) := #[]
    let mut droppable : Array (Nat × HeaderImp × NameSet) := #[]
    for entry@(idx, hi, clos) in impClosures do
      if !tacCands.contains idx then
        kept := kept.push entry
        continue
      let mod := hi.imp.module
      let words := tacticSubtreeWords mod
      let directSubtree := allExtraMods.contains mod || info.ileanModUses.contains mod ||
        ((words.isEmpty || words.any info.fileWords.contains) &&
          (allExtraMods.any (mod.isPrefixOf ·) || info.ileanModUses.any (mod.isPrefixOf ·)))
      if directSubtree then
        kept := kept.push entry
        continue
      let excl := clos.foldl (init := #[]) fun acc m => if modCounts.getD m 0 == 1 then acc.push m else acc
      let mut needed := excl.any fun m => allExtraMods.contains m || info.ileanModUses.contains m
      if !needed && !excl.isEmpty then
        let usedConsts ← getAllUsed
        let (c', nd) ← anyModNeeded c excl allExtraMods info.ileanModUses (fun _ => usedConsts) true false
        c := c'; needed := nd
      if needed then kept := kept.push entry else droppable := droppable.push entry
    if droppable.isEmpty then return (c, #[])
    let mut keptClosure : NameSet := {}
    let mut keptDirect : Array Name := #[]
    for (_, hi, clos) in kept do
      keptDirect := keptDirect.push hi.imp.module
      for m in clos do keptClosure := keptClosure.insert m
    let mut findings : Array DeadFinding := #[]
    for (_, hi, clos) in droppable do
      let uncov := clos.foldl (init := #[]) fun acc m => if keptClosure.contains m then acc else acc.push m
      let mut needed := uncov.any fun m => allExtraMods.contains m || info.ileanModUses.contains m
      if !needed && !uncov.isEmpty then
        let usedConsts ← getAllUsed
        let (c', nd) ← anyModNeeded c uncov allExtraMods info.ileanModUses (fun _ => usedConsts) true false
        c := c'; needed := nd
      if needed then continue
      let (c'', nsNeeded) ← anyOpenNsExclusive c uncov keptDirect keptClosure openTokens; c := c''
      if nsNeeded then continue
      findings := findings.push {
        rule := "import", path := info.relPath, line := hi.line, name := hi.imp.module.toString
        message := s!"unused tactic import `{hi.imp.module}` (neither its tactic nor any exclusive dependency is used in this file; remove it or add `-- shake: keep`)"
      }
    return (c, findings)

  -- Check 3b (`--pure-imports`, ADVISORY): only `module` files not targeted by `import all` or env-search.
  if !hdr.isModule || importAllTargets.contains info.modName || hasEnvSearchConstruct info then
    return (c, #[])

  let mut allExtraMods : NameSet := {}
  let mut pubExtraMods : NameSet := {}
  for u in info.extraModUses do
    allExtraMods := allExtraMods.insert u.module
    if u.isExported then pubExtraMods := pubExtraMods.insert u.module

  let allUsedRef ← IO.mkRef (none : Option NameSet)
  let getAllUsed : IO NameSet := do
    if let some s ← allUsedRef.get then return s
    let mut s : NameSet := {}
    for ci in info.full.constants do
      for n in ci.type.getUsedConstants do s := s.insert n
      if let some v := ci.value? (allowOpaque := true) then
        for n in v.getUsedConstants do s := s.insert n
    allUsedRef.set (some s)
    return s

  let openTokens := extractOpenTokens info
  let mut findings : Array DeadFinding := #[]

  let runPartition := fun (cc : ClosureCache) (imps : Array (Nat × HeaderImp))
      (candIdxs : Std.HashSet Nat) (extraMods ileanMods : NameSet)
      (getUsed : IO NameSet) (useIlean : Bool) => do
    let mut c := cc
    let mut impClosures : Array (Nat × HeaderImp × NameSet) := #[]
    let mut modCounts : Std.HashMap Name Nat := {}
    for (idx, hi) in imps do
      let (c', clos) ← closureForImp c hi.imp; c := c'
      impClosures := impClosures.push (idx, hi, clos)
      for m in clos do modCounts := modCounts.insert m (modCounts.getD m 0 + 1)
    let mut kept : Array (Nat × HeaderImp × NameSet) := #[]
    let mut droppable : Array (Nat × HeaderImp × NameSet) := #[]
    for entry@(idx, _, clos) in impClosures do
      if !candIdxs.contains idx then
        kept := kept.push entry
        continue
      let excl := clos.foldl (init := #[]) fun acc m => if modCounts.getD m 0 == 1 then acc.push m else acc
      let mut needed := excl.any fun m => extraMods.contains m || (useIlean && ileanMods.contains m)
      if !needed && !excl.isEmpty then
        let usedConsts ← getUsed
        let (c', nd) ← anyModNeeded c excl extraMods ileanMods (fun _ => usedConsts) useIlean true
        c := c'; needed := nd
      if needed then kept := kept.push entry else droppable := droppable.push entry
    if droppable.isEmpty then return (c, #[])
    let mut keptClosure : NameSet := {}
    let mut keptDirect : Array Name := #[]
    for (_, hi, clos) in kept do
      keptDirect := keptDirect.push hi.imp.module
      for m in clos do keptClosure := keptClosure.insert m
    let mut confirmed : Array HeaderImp := #[]
    for (_, hi, clos) in droppable do
      let uncov := clos.foldl (init := #[]) fun acc m => if keptClosure.contains m then acc else acc.push m
      let mut needed := uncov.any fun m => extraMods.contains m || (useIlean && ileanMods.contains m)
      if !needed && !uncov.isEmpty then
        let usedConsts ← getUsed
        let (c', nd) ← anyModNeeded c uncov extraMods ileanMods (fun _ => usedConsts) useIlean true
        c := c'; needed := nd
      if needed then continue
      let (c'', nsNeeded) ← anyOpenNsExclusive c uncov keptDirect keptClosure openTokens; c := c''
      if nsNeeded then continue
      confirmed := confirmed.push hi
    return (c, confirmed)

  -- Part 1: Unused plain private imports (`pure_import`).
  let mut privCands : Std.HashSet Nat := {}
  let mut seenPriv : NameSet := {}
  for (idx, hi) in nonMeta do
    let m := hi.imp.module
    if !hi.imp.isExported && !hi.imp.importAll && !hi.hasKeep && !keepMarkedMods.contains m &&
        m != `Init && m != `CslibFrontier.Init && m != `Cslib.Init &&
        !trackedTacticImports.contains m && !seenPriv.contains m then
      privCands := privCands.insert idx
      seenPriv := seenPriv.insert m
  if !privCands.isEmpty then
    let (c', unused) ← runPartition c nonMeta privCands allExtraMods info.ileanModUses getAllUsed true
    c := c'
    for hi in unused do
      findings := findings.push {
        rule := "pure_import", path := info.relPath, line := hi.line, name := hi.imp.module.toString
        message := s!"unused private import `{hi.imp.module}` (nothing from its exclusive public closure is used in this file; remove it—adding a direct import to any downstream non-`module` client if needed—or add `-- shake: keep`)"
      }

  -- Part 2: Proof-only or unused `public import` of pure-lemma library modules (`public_pure_import`).
  if info.relPath.startsWith "CslibFrontier/" then
    let mut pubOnly : Array (Nat × HeaderImp) := #[]
    let mut pubCands : Std.HashSet Nat := {}
    let mut seenPub : NameSet := {}
    let mut privNonMetaMods : NameSet := {}
    for (idx, hi) in nonMeta do
      let m := hi.imp.module
      if !hi.imp.isExported then
        privNonMetaMods := privNonMetaMods.insert m
      else
        pubOnly := pubOnly.push (idx, hi)
        if !hi.imp.importAll && !hi.hasKeep && !keepMarkedMods.contains m &&
            m.getRoot == `CslibFrontier && m != `CslibFrontier.Init &&
            !info.modName.isPrefixOf m && !trackedTacticImports.contains m && !seenPub.contains m then
          let (c', sum?) ← loadModSummary c m; c := c'
          if sum?.any (·.isPureLemma) then
            pubCands := pubCands.insert idx
            seenPub := seenPub.insert m
    if !pubCands.isEmpty then
      let pubUsedRef ← IO.mkRef (none : Option NameSet)
      let getPubUsed : IO NameSet := do
        if let some s ← pubUsedRef.get then return s
        let mut s : NameSet := {}
        for ci in info.exported.constants do
          for n in ci.type.getUsedConstants do s := s.insert n
          if let some v := ci.value? (allowOpaque := true) then
            for n in v.getUsedConstants do s := s.insert n
        pubUsedRef.set (some s)
        return s
      let (c', unusedPub) ← runPartition c pubOnly pubCands pubExtraMods {} getPubUsed false
      c := c'
      for hi in unusedPub do
        let (c', clos) ← publicClosure c hi.imp.module; c := c'
        let usedConsts ← getAllUsed
        let (c'', usedPriv) ← anyModNeeded c' clos.toArray allExtraMods info.ileanModUses (fun _ => usedConsts) true true; c := c''
        let msg := if usedPriv then
            if privNonMetaMods.contains hi.imp.module then
              s!"proof-only public pure-lemma import `{hi.imp.module}` (only used in proofs and its public imports are already covered; remove it—a private import already exists—or add `-- shake: keep`)"
            else
              s!"proof-only public pure-lemma import `{hi.imp.module}` (only used in proofs and its public imports are already covered; demote to plain `import`, or add `-- shake: keep` if intentionally re-exported)"
          else
            s!"unused public pure-lemma import `{hi.imp.module}` (nothing from its public closure is used and its public imports are already covered; remove it or add `-- shake: keep` if intentionally re-exported)"
        findings := findings.push { rule := "public_pure_import", path := info.relPath, line := hi.line, name := hi.imp.module.toString, message := msg }

  return (c, findings)

unsafe def checkModule (hctx : HeaderParserCtx) (cache : ClosureCache) (info : ModInfo)
    (importAllTargets : NameSet) (pureImports : Bool) : IO (ClosureCache × Array DeadFinding) := do
  let hdr := parseHeaderInfo hctx info
  let mut findings : Array DeadFinding := #[]
  let mut dupIdxs : Std.HashSet Nat := {}
  if !pureImports then
    let (dupFs, didxs) := checkDuplicateImports info hdr
    findings := findings ++ dupFs
    dupIdxs := didxs
    findings := findings ++ checkOrphanedPrivate info importAllTargets
  let (c', impFs) ← checkUnusedImports cache info hdr dupIdxs importAllTargets pureImports
  findings := (findings ++ impFs).qsort fun a b =>
    a.line < b.line || (a.line == b.line && (a.rule < b.rule || (a.rule == b.rule && a.name < b.name)))
  return (c', findings)

unsafe def run (libDir srcDir : System.FilePath) (scanAll pureImports : Bool)
    (importAllFile? : Option System.FilePath) : IO UInt32 := do
  initSearchPath (← findSysroot) (← collectSearchPaths libDir srcDir)
  let hctx ← mkHeaderParserCtx
  let stdout ← IO.getStdout
  let mut importAllTargets : NameSet := {}
  if let some p := importAllFile? then
    if ← p.pathExists then
      for line in (← IO.FS.readFile p).splitOn "\n" do
        let t := line.trimAscii.toString
        if !t.isEmpty then importAllTargets := importAllTargets.insert t.toName
  let targets : Array Name ←
    if scanAll then
      let mut mods : Array Name := #[]
      for rootDir in #["CslibFrontier", "CslibFrontierTests"] do
        mods ← discoverOleans libDir (libDir / rootDir) mods
      pure <| mods.qsort (fun a b => a.toString < b.toString)
    else
      let stdin ← IO.getStdin
      let mut reqs : Array Name := #[]
      repeat
        let line ← stdin.getLine
        if line.isEmpty then break
        let trimmed := line.trimAscii.toString
        if trimmed.isEmpty then continue
        let modStr := match trimmed.splitOn "\t" with | m :: _ => m | [] => trimmed
        reqs := reqs.push modStr.toName
      pure reqs
  -- Also record any `import all` edges directly among the target modules (for standalone runs/fixtures).
  let mut cache : ClosureCache := { libDir, srcDir }
  if importAllFile?.isNone then
    for mod in targets do
      let (c', imps) ← readDirectImports cache mod; cache := c'
      for imp in imps do
        if imp.importAll then importAllTargets := importAllTargets.insert imp.module
  let mut scanned := 0
  let mut extraModUsesCount := 0
  let mut missing : Array String := #[]
  let mut incomplete : Array String := #[]
  for mod in targets do
    let loaded ←
      try
        pure (Except.ok (← loadModInfo libDir srcDir mod))
      catch e =>
        pure (Except.error e)
    match loaded with
    | .error e => incomplete := incomplete.push s!"{modToRelPath mod}: {e}"
    | .ok none => missing := missing.push mod.toString
    | .ok (some (info, regions)) =>
      scanned := scanned + 1
      extraModUsesCount := extraModUsesCount + info.extraModUses.size
      unless info.hasIlean do incomplete := incomplete.push s!"{info.relPath}: missing `.ilean` output"
      let (cache', fs) ← checkModule hctx cache info importAllTargets pureImports
      cache := cache'
      for f in fs do stdout.putStrLn f.toJson.compress
      if regions.isEmpty then stdout.flush
  stdout.putStrLn <| Json.compress <| Json.mkObj [
    ("summary", Lean.toJson true), ("scanned", Lean.toJson scanned),
    ("extraModUses", Lean.toJson extraModUsesCount),
    ("missing", Lean.toJson missing), ("incomplete", Lean.toJson incomplete)
  ]
  if cache.regions.isEmpty then stdout.flush
  return 0

end DeadCode

/-! ## Projections: Positional tuple projection chains (`#1764`) -/
namespace Projections

open Core

structure ProjFinding where
  path : String
  line : Nat
  startLine : Nat
  endLine : Nat
  decl : String
  chain : String
  deriving Inhabited

def ProjFinding.toJson (f : ProjFinding) : Json :=
  Json.mkObj [("rule", Lean.toJson "projection-chain"), ("path", Lean.toJson f.path),
    ("line", Lean.toJson f.line), ("startLine", Lean.toJson f.startLine),
    ("endLine", Lean.toJson f.endLine), ("decl", Lean.toJson f.decl), ("chain", Lean.toJson f.chain)]

def isTupleStruct (s : Name) : Bool :=
  s == ``Prod || s == ``PProd || s == ``Sigma || s == ``PSigma

def tupleProjInfo? (n : Name) : Option (Name × String) :=
  match n with
  | .str p "fst" => if isTupleStruct p then some (p, ".1") else none
  | .str p "snd" => if isTupleStruct p then some (p, ".2") else none
  | _ => none

/-- Peel a tuple projection head, returning `(structName, stepLabel, projectedExpr, coreExpr, extraArgs)`. -/
def splitProjHead? (e : Expr) : Option (Name × String × Expr × Expr × Array Expr) :=
  let e' := e.consumeMData
  match e' with
  | .proj s idx inner =>
    if isTupleStruct s && idx ≤ 1 then some (s, if idx == 0 then ".1" else ".2", inner, e', #[]) else none
  | _ =>
    if !e'.isApp then none else
    let fn := e'.getAppFn.consumeMData; let args := e'.getAppArgs
    match fn with
    | .const n _ =>
      if args.size ≥ 3 then
        (tupleProjInfo? n).map fun (s, lbl) => (s, lbl, args[2]!, mkAppN fn (args.extract 0 3), args.extract 3 args.size)
      else none
    | .proj s idx inner =>
      if isTupleStruct s && idx ≤ 1 then some (s, if idx == 0 then ".1" else ".2", inner, fn, args) else none
    | _ => none

/-- Peel one exact tuple projection step (no extra applied arguments). -/
def projStep? (e : Expr) : Option (Name × String × Expr) :=
  match splitProjHead? e with
  | some (s, lbl, inner, _, extra) => if extra.isEmpty then some (s, lbl, inner) else none
  | none => none

/-- Efficiency predicates exempt from the projection-chain rule (`CONTRIBUTING.md`). -/
def isEfficiencyPred (n : Name) : Bool :=
  match n with
  | .str _ s =>
    (s.startsWith "Computable" && hasSub (dropPrefixStr s "Computable") "In") ||
      s.startsWith "IsPPT" || s.startsWith "IsOraclePPT" || s.startsWith "PolyTimeComputable" || s == "Refines"
  | _ => false

def isMatcherOrRecursor (fn : Name) : Bool :=
  match fn with
  | .str _ s => s.startsWith "match_" || ["casesOn", "recOn", "rec", "brecOn", "binductionOn"].contains s
  | _ => false

partial def isAccessorBody (env? : Option Environment := none) : Expr → Bool
  | .mdata _ b | .lam _ _ b _ => isAccessorBody env? b
  | e => go e 0
where
  go (cur : Expr) (depth : Nat) : Bool :=
    let cur' := cur.consumeMData
    match projStep? cur' with
    | some (_, _, inner) => go inner (depth + 1)
    | none =>
      match cur' with
      | .proj _ _ inner => go inner depth
      | .bvar _ => depth ≥ 2
      | _ =>
        match env? with
        | some env =>
          if cur'.isApp then
            match cur'.getAppFn.consumeMData with
            | .const n _ =>
              match env.getProjectionFnInfo? n with
              | some pinfo =>
                let args := cur'.getAppArgs
                if args.size == pinfo.numParams + 1 then go args[pinfo.numParams]! depth else false
              | none => false
            | _ => false
          else false
        | none => false

partial def countLeadingForalls : Expr → Nat
  | .mdata _ b => countLeadingForalls b
  | .forallE _ _ b _ => 1 + countLeadingForalls b
  | _ => 0

partial def peelBinders (isLam : Bool) (n : Nat) (e : Expr) (lp : List Bool := []) : Expr × List Bool :=
  if n == 0 then (e, lp) else
  match isLam, e.consumeMData with
  | true, .lam _ _ b _ => peelBinders true (n - 1) b (false :: lp)
  | false, .forallE _ _ b _ => peelBinders false (n - 1) b (false :: lp)
  | _, _ => (e, lp)

/-- Fast sound pure-`Expr` pre-filter (no `importModules`): whether `e` may contain any chain. -/
partial def exprHasCandidate (lp : List Bool) (e : Expr) : Bool :=
  let e' := e.consumeMData
  if e'.isApp && e'.getAppFn.consumeMData.constName?.any isEfficiencyPred then false
  else match splitProjHead? e' with
  | some (_, _, inner, _, extraArgs) =>
    let rec peel (cur : Expr) (d : Nat) : Nat × Expr :=
      match projStep? cur with | some (_, _, nxt) => peel nxt (d + 1) | none => (d, cur.consumeMData)
    let (depth, base) := peel inner 1
    let isAlias := match base with | .bvar idx => lp[idx]?.getD false | _ => false
    depth ≥ 2 || isAlias || exprHasCandidate lp base || extraArgs.any (exprHasCandidate lp)
  | none =>
    match e' with
    | .forallE _ t b _ | .lam _ t b _ => exprHasCandidate lp t || exprHasCandidate (false :: lp) b
    | .letE n t v b _ =>
      let isProj := !n.hasMacroScopes && !n.isAnonymous && (projStep? v).isSome
      exprHasCandidate lp t || exprHasCandidate lp v || exprHasCandidate (isProj :: lp) b
    | .app f a => exprHasCandidate lp f || exprHasCandidate lp a
    | .proj _ _ b => exprHasCandidate lp b
    | _ => false

def isCertAttrItem (cs : Array Char) (s e : Nat) : Bool :=
  let toks := (tokenizeWordList (String.ofList (cs.extract s e).toList)).toList
  let toks := match toks with | "local" :: r | "scoped" :: r => r | r => r
  match toks with | nm :: _ => nm == "program_certificate" || nm == "fun_prop" | [] => false

/-- Parse top-level attribute names from `@[...]` blocks in `text`, respecting nested brackets. -/
def headerCertAttrs (text : String) : Bool := Id.run do
  let cs := text.toList.toArray; let n := cs.size; let mut i : Nat := 0
  while i + 1 < n do
    if cs[i]! == '@' && cs[i + 1]! == '[' then
      let mut j : Nat := i + 2; let mut depth : Nat := 0; let mut st : Nat := j
      while j < n do
        let ch := cs[j]!
        if ch == '[' || ch == '(' || ch == '{' || ch == '⟨' || ch == '⦃' then depth := depth + 1
        else if ch == ']' && depth == 0 then
          if isCertAttrItem cs st j then return true
          j := j + 1; break
        else if ch == ']' || ch == ')' || ch == '}' || ch == '⟩' || ch == '⦄' then
          if depth > 0 then depth := depth - 1
        else if ch == ',' && depth == 0 then
          if isCertAttrItem cs st j then return true
          st := j + 1
        j := j + 1
      i := j
    else i := i + 1
  return false

/-- Whether `[lo, selLo]` declares a user-written declaration (not `enc_structure`/`dec_inductive` etc.). -/
def hasUserDeclKeyword (codeLines : Array String) (lo selLo : Nat) : Bool := Id.run do
  let macroKws := ["enc_structure", "word_enc_structure", "enc_inductive",
    "dec_structure", "dec_inductive", "port_equiv", "derive_encoding"]
  let declKws := ["theorem", "lemma", "def", "abbrev", "instance", "opaque", "axiom",
    "structure", "class", "inductive", "coinductive"]
  let mut found := false
  for ln in [max 1 lo : min codeLines.size selLo + 1] do
    let ws := tokenizeWords codeLines[ln - 1]!
    if macroKws.any ws.contains then return false
    if declKws.any ws.contains then found := true
  return found

/-- Whether declaration at `[lo, selLo]` carries `@[program_certificate]` or `@[fun_prop]`. -/
def hasCertAttr (codeLines : Array String) (lo selLo : Nat) : Bool := Id.run do
  let mut startLn := max 1 lo; let mut k := startLn - 1; let mut steps := 0
  while k ≥ 1 && steps < 6 do
    let s := (codeLines[k - 1]!).trimAscii.toString
    if s.isEmpty then break
    let ws := tokenizeWords s
    if hasSub s "@[" || ["in", "set_option", "open", "omit", "include"].any ws.contains ||
        s.startsWith "]" || s.startsWith "," then
      startLn := k; k := k - 1; steps := steps + 1
    else break
  let mut hdr := ""
  for ln in [startLn : min codeLines.size selLo + 1] do hdr := hdr ++ codeLines[ln - 1]! ++ "\n"
  return headerCertAttrs hdr

def isOpenDelim (c : Char) : Bool := c == '(' || c == '[' || c == '{' || c == '⟨' || c == '⦃'
def isCloseDelim (c : Char) : Bool := c == ')' || c == ']' || c == '}' || c == '⟩' || c == '⦄'

/-- Split `s` at the first top-level return-type `:` (not `:=` or `::`). -/
def splitTopColon (s : String) : String × String := Id.run do
  let cs := s.toList.toArray; let n := cs.size; let mut d : Nat := 0
  for i in [0 : n] do
    let c := cs[i]!
    if isOpenDelim c then d := d + 1
    else if isCloseDelim c then d := d - 1
    else if d == 0 && c == ':' && !(i > 0 && cs[i - 1]! == ':') &&
        !(i + 1 < n && (cs[i + 1]! == '=' || cs[i + 1]! == ':')) then
      return (String.ofList (cs.extract 0 i).toList, String.ofList (cs.extract (i + 1) n).toList)
  return (s, "")

/-- Extract binder names from `(x : ...)`, `{x : ...}`, `[x : ...]`, `⦃x : ...⦄` (and, when
`anyDepth`, bare `∀`/`Π`/`forall` binders before `:`). -/
def extractBinderNames (s : String) (anyDepth allowUntyped : Bool := false)
    (init : Std.HashSet String := {}) : Std.HashSet String := Id.run do
  let mut res := init; let cs := s.toList.toArray; let n := cs.size; let mut i := 0; let mut depth := 0
  let readBinders (start : Nat) (allowClose : Bool) (acc : Std.HashSet String) := Id.run do
    let mut j := start; let mut names : Array String := #[]
    while j < n do
      while j < n && (cs[j]! == ' ' || cs[j]! == '\t' || cs[j]! == '\n') do j := j + 1
      if j < n && cs[j]! == ':' then
        return if !(j + 1 < n && (cs[j + 1]! == '=' || cs[j + 1]! == ':')) then names.foldl (·.insert ·) acc else acc
      if allowClose && j < n && (cs[j]! == ')' || cs[j]! == '}' || cs[j]! == '⦄') then
        return names.foldl (·.insert ·) acc
      let st := j; while j < n && isIdentChar cs[j]! do j := j + 1
      if j == st then return acc
      names := names.push (String.ofList (cs.extract st j).toList)
    return acc
  while i < n do
    let c := cs[i]!
    if isOpenDelim c then
      if (anyDepth || depth == 0) && c != '⟨' then res := readBinders (i + 1) (allowUntyped && c != '[') res
      depth := depth + 1; i := i + 1
    else if isCloseDelim c then depth := depth - 1; i := i + 1
    else if anyDepth && (c == '∀' || c == 'Π') then res := readBinders (i + 1) false res; i := i + 1
    else if anyDepth && isIdentChar c then
      let st := i; while i < n && isIdentChar cs[i]! do i := i + 1
      if (st == 0 || cs[st - 1]! != '.') && String.ofList (cs.extract st i).toList == "forall" then
        res := readBinders i false res
    else i := i + 1
  return res

def hasTupleProjToken (s : String) (allowBareFstSnd : Bool := false) : Bool := Id.run do
  let ws := tokenizeWords s
  if ["Prod", "PProd", "Sigma", "PSigma"].any ws.contains then return true
  if allowBareFstSnd && (ws.contains "fst" || ws.contains "snd") then return true
  let cs := s.toList.toArray; let n := cs.size
  for i in [0 : n] do
    if cs[i]! == '.' then
      let st := i + 1; let mut ed := st
      while ed < n && isIdentChar cs[ed]! do ed := ed + 1
      let tok := String.ofList (cs.extract st ed).toList
      if tok == "1" || tok == "2" || tok == "fst" || tok == "snd" then return true
  return false

/-- Active `(allSecVars, projSecVars)` from unclosed `section`/`namespace`/`mutual` scopes above `lo`. -/
def sectionVarNamesAbove (codeLines : Array String) (lo : Nat) : Std.HashSet String × Std.HashSet String := Id.run do
  let mut frames : Array (Std.HashSet String × Std.HashSet String) := #[({}, {})]
  let mut inVar := false; let mut varInd := 0; let mut buf := ""
  let flush (s : String) (fs : Array (Std.HashSet String × Std.HashSet String)) :=
    let (a, p) := fs.back!
    fs.set! (fs.size - 1) (extractBinderNames s false true a, if hasTupleProjToken s then extractBinderNames s false true p else p)
  let scopeN : List String → Nat | nm :: _ => max 1 (nm.splitOn ".").length | [] => 1
  for i in [0 : min codeLines.size (lo - 1)] do
    let ln := codeLines[i]!; let t := ln.trimAscii.toString
    let words := ((t.splitOn " ").flatMap (·.splitOn "\t")).filter (!·.isEmpty)
    let isVar := words.head? == some "variable"
    let (pushN, popN) := match words with
      | "end" :: r => (0, scopeN r) | "mutual" :: _ => (1, 0)
      | "section" :: r | "namespace" :: r | "public" :: "section" :: r | "noncomputable" :: "section" :: r
      | "public" :: "noncomputable" :: "section" :: r | "noncomputable" :: "public" :: "section" :: r => (scopeN r, 0)
      | _ => (0, 0)
    if inVar && (isVar || pushN > 0 || popN > 0 || t.isEmpty || indentOf ln ≤ varInd) then
      frames := flush buf frames; inVar := false; buf := ""
    if isVar then inVar := true; varInd := indentOf ln; buf := ln ++ "\n"
    else if inVar then buf := buf ++ ln ++ "\n"
    else if pushN > 0 then for _ in [0 : pushN] do frames := frames.push ({}, {})
    else if popN > 0 then for _ in [0 : popN] do if frames.size > 1 then frames := frames.pop
  if inVar then frames := flush buf frames
  return frames.foldl (init := ({}, {})) fun (av, pv) (a, p) => (a.fold (·.insert ·) av, p.fold (·.insert ·) pv)

/-- Find top-level `:=` or `where` split index (tracking nested delimiters and statement-local binders). -/
def topLevelBodySplit (s : String) (depth pending : Nat) : Option Nat × Nat × Nat := Id.run do
  let cs := s.toList.toArray; let n := cs.size; let mut d := depth; let mut p := pending; let mut i := 0
  while i < n do
    let c := cs[i]!
    if isOpenDelim c then d := d + 1; i := i + 1
    else if isCloseDelim c then d := d - 1; i := i + 1
    else if d == 0 then
      if c == ':' && i + 1 < n && cs[i + 1]! == '=' then
        if p == 0 then return (some i, d, p)
        p := p - 1; i := i + 2
      else if c == '←' || (c == '<' && i + 1 < n && cs[i + 1]! == '-') then
        p := p - 1; i := i + (if c == '←' then 1 else 2)
      else if isIdentChar c then
        let st := i; while i < n && isIdentChar cs[i]! do i := i + 1
        if st == 0 || cs[st - 1]! != '.' then
          let tok := String.ofList (cs.extract st i).toList
          if tok == "where" then return (some st, d, p)
          if tok == "let" || tok == "letI" || tok == "have" || tok == "haveI" then p := p + 1
      else i := i + 1
    else i := i + 1
  return (none, d, p)

/-- Declared binder names (header before `:` plus conclusion binders after `:`) and signature end line. -/
def declSigBindersAndEnd (codeLines : Array String) (selLo hi : Nat) : Std.HashSet String × Nat := Id.run do
  let mut sig := ""; let mut d := 0; let mut p := 0; let mut endLn := hi
  for ln in [max 1 selLo : min codeLines.size hi + 1] do
    let s := codeLines[ln - 1]!; let (split?, d', p') := topLevelBodySplit s d p; d := d'; p := p'
    match split? with
    | some idx => sig := sig ++ String.ofList ((s.toList.toArray.extract 0 idx).toList) ++ "\n"; endLn := ln; break
    | none => sig := sig ++ s ++ "\n"
  let (hdr, concl) := splitTopColon sig
  return (extractBinderNames concl true false (extractBinderNames hdr false false {}), endLn)

/-- Whether comment/string-stripped `declSrc` syntactically evidences dotted chain `chain`
(used only to drop `abbrev`-unfolding chains inside `inferInstanceAs`/`Decidable.intro`). -/
def sourceConfirmsChain (declSrc : String) (chain : String) : Bool := Id.run do
  if !chain.startsWith "." then return true
  if ["Prod.fst", "Prod.snd", "PProd.fst", "PProd.snd", "Sigma.fst", "Sigma.snd", "PSigma.fst", "PSigma.snd", "|>"].any
      (hasSub declSrc ·) then return true
  let steps := ((chain.splitOn ".").filter (!·.isEmpty)).toArray
  if steps.size < 2 then return true
  let matchStep (st tok : String) := (st == "1" && (tok == "1" || tok == "fst")) || (st == "2" && (tok == "2" || tok == "snd"))
  let cs := declSrc.toList.toArray; let n := cs.size
  let dotTok (pos : Nat) : Option (String × Nat) := Id.run do
    if pos < n && cs[pos]! == '.' then
      let st := pos + 1; let mut ed := st; while ed < n && isIdentChar cs[ed]! do ed := ed + 1
      if ed > st then return some (String.ofList (cs.extract st ed).toList, ed)
    return none
  for i in [0 : n] do
    if let some (tok1, next1) := dotTok i then
      let mut j := next1
      while j < n && (cs[j]! == ' ' || cs[j]! == '\t' || cs[j]! == '\n' || isCloseDelim cs[j]!) do j := j + 1
      if let some (tok2, _) := dotTok j then
        for k in [0 : steps.size - 1] do
          if matchStep steps[k]! tok1 && matchStep steps[k + 1]! tok2 then return true
  return false

/-- Compute which arguments of `fn` applied to `args` are explicit user arguments. -/
def explicitArgMask (fn : Expr) (args : Array Expr) : MetaM (Array Bool) := do
  let fnName? := fn.consumeMData.constName?
  let skipMotive := fnName?.any isMatcherOrRecursor; let isNatFix := fnName? == some ``WellFounded.Nat.fix
  let mut ty ← try Meta.inferType fn catch _ => return Array.replicate args.size true
  let mut mask : Array Bool := Array.mkEmpty args.size
  for i in [0 : args.size] do
    ty ← try Meta.whnfD ty catch _ => pure ty
    match ty with
    | .forallE bName _ b bi =>
      mask := mask.push (bi.isExplicit && !(skipMotive && bName == `motive) && !(isNatFix && i == 2))
      ty := b.instantiate1 args[i]!
    | _ => mask := mask.push true
  return mask

def isBelowType (t : Expr) : Bool :=
  match t.consumeMData.getAppFn.consumeMData with | .const (.str _ s) _ => s == "below" || s == "ibelow" | _ => false

def headConstIs (t : Expr) (c : Name) : Bool := t.consumeMData.getAppFn.consumeMData.constName? == some c

partial def isSyntheticRootChain (skipPProd skipPSigma : Std.HashSet FVarId) (e : Expr) : Bool := go e none
where
  go (cur : Expr) (req? : Option Name) : Bool :=
    match projStep? cur with
    | some (s, _, nxt) => if req?.all (· == s) && (s == ``PProd || s == ``PSigma) then go nxt (some s) else false
    | none => match cur.consumeMData, req? with
      | .fvar fv, some s => (s == ``PProd && skipPProd.contains fv) || (s == ``PSigma && skipPSigma.contains fv)
      | _, _ => false

structure ScanCfg where
  declSrc : String
  skipVars : Std.HashSet String := {}
  allSecVars : Std.HashSet String := {}
  declBinders : Std.HashSet String := {}
  isBelow : Bool := false

/-- Exact `MetaM` walker collecting projection-chain labels outside proofs, implicit args,
efficiency predicates, and compiler-synthesized recursion projections. -/
partial def scanExprMeta (cfg : ScanCfg) (inBody inSynth atTopForall : Bool)
    (letProjs : Std.HashMap FVarId (Name × String)) (skipPProd skipPSigma : Std.HashSet FVarId)
    (hits : IO.Ref (Array String)) (e : Expr) : MetaM Unit := do
  if ← (try Meta.isProof e catch _ => pure false) then return
  let e' := e.consumeMData
  if e'.isApp && e'.getAppFn.consumeMData.constName?.any isEfficiencyPred then return
  if let some (firstStruct, firstLbl, inner, core, extraArgs) := splitProjHead? e' then
    let rec peel (cur : Expr) (acc : List (Name × String)) : List (Name × String) × Expr :=
      match projStep? cur with | some (s, lbl, nxt) => peel nxt ((s, lbl) :: acc) | none => (acc, cur.consumeMData)
    let (rawSteps, base) := peel inner [(firstStruct, firstLbl)]
    let steps : List (Name × String) := match base with
      | .fvar fv =>
        if skipPProd.contains fv then rawSteps.dropWhile (fun p => p.1 == ``PProd)
        else if skipPSigma.contains fv then rawSteps.dropWhile (fun p => p.1 == ``PSigma)
        else rawSteps
      | _ => rawSteps
    if steps.length ≥ 2 then
      let ch := String.join (steps.map (fun p => p.2))
      if !inSynth || sourceConfirmsChain cfg.declSrc ch then hits.modify (·.push ch)
      scanExprMeta cfg inBody inSynth false letProjs skipPProd skipPSigma hits base
    else if steps.length == 1 then
      match base with
      | .fvar fv =>
        if let some (varName, rhsLbl) := letProjs[fv]? then
          hits.modify (·.push s!"{varName}{steps[0]!.2} (via let {varName} := …{rhsLbl})")
      | _ => scanExprMeta cfg inBody inSynth false letProjs skipPProd skipPSigma hits base
    if !extraArgs.isEmpty then
      let mask ← explicitArgMask core extraArgs
      for i in [0 : extraArgs.size] do
        if mask[i]! then scanExprMeta cfg inBody inSynth false letProjs skipPProd skipPSigma hits extraArgs[i]!
    return
  match e' with
  | .forallE n t b bi =>
    let isSecVar := !inBody && atTopForall &&
      ((bi.isInstImplicit && n.hasMacroScopes) ||
       (cfg.allSecVars.contains n.toString && !cfg.declBinders.contains n.toString))
    unless isSecVar && !n.isAnonymous && cfg.skipVars.contains n.toString do
      scanExprMeta cfg inBody inSynth false letProjs skipPProd skipPSigma hits t
    Meta.withLocalDecl n bi t fun x =>
      scanExprMeta cfg inBody inSynth isSecVar letProjs skipPProd skipPSigma hits (b.instantiate1 x)
  | .lam n t b bi =>
    unless inBody do scanExprMeta cfg inBody inSynth false letProjs skipPProd skipPSigma hits t
    Meta.withLocalDecl n bi t fun x =>
      let sp := if cfg.isBelow && isBelowType t then skipPProd.insert x.fvarId! else skipPProd
      scanExprMeta cfg inBody inSynth false letProjs sp skipPSigma hits (b.instantiate1 x)
  | .letE n t v b _ =>
    unless inBody do scanExprMeta cfg inBody inSynth false letProjs skipPProd skipPSigma hits t
    if ← (try Meta.isProp t catch _ => pure false) then
      Meta.withLetDecl n t v fun x => scanExprMeta cfg inBody inSynth false letProjs skipPProd skipPSigma hits (b.instantiate1 x)
    else
      scanExprMeta cfg inBody inSynth false letProjs skipPProd skipPSigma hits v
      let synthRoot := isSyntheticRootChain skipPProd skipPSigma v
      let rhsLbl? := if synthRoot || n.hasMacroScopes || n.isAnonymous then none else (projStep? v).map (·.2.1)
      Meta.withLetDecl n t v fun x =>
        let lp := match rhsLbl? with | some lbl => letProjs.insert x.fvarId! (n, lbl) | none => letProjs
        let sp := if synthRoot && (headConstIs t ``PProd || isBelowType t) then skipPProd.insert x.fvarId! else skipPProd
        let ss := if synthRoot && headConstIs t ``PSigma then skipPSigma.insert x.fvarId! else skipPSigma
        scanExprMeta cfg inBody inSynth false lp sp ss hits (b.instantiate1 x)
  | .app _ _ =>
    let fn := e'.getAppFn; let args := e'.getAppArgs; let fnName? := fn.consumeMData.constName?
    let inSynth' := inSynth || fnName? == some ``Decidable.intro
    let wfIdx? := if fnName? == some ``WellFounded.Nat.fix then some 3 else if fnName? == some ``WellFounded.fix then some 4 else none
    scanExprMeta cfg inBody inSynth' false letProjs skipPProd skipPSigma hits fn
    let mask ← explicitArgMask fn args
    for i in [0 : args.size] do
      if mask[i]! then
        if wfIdx? == some i then
          if let .lam n t b bi := args[i]!.consumeMData then
            if headConstIs t ``PSigma then
              Meta.withLocalDecl n bi t fun x =>
                scanExprMeta cfg inBody inSynth' false letProjs skipPProd (skipPSigma.insert x.fvarId!) hits (b.instantiate1 x)
              continue
        scanExprMeta cfg inBody inSynth' false letProjs skipPProd skipPSigma hits args[i]!
  | .proj _ _ b => scanExprMeta cfg inBody inSynth false letProjs skipPProd skipPSigma hits b
  | _ => pure ()

inductive BodyTarget | self | direct (h : Name) (isBelow : Bool) | mutualWF (h : Name) (path : List Bool) | mutualFix (h : Name) (path : List Bool)
inductive CandKind | typeOnly | defWithBody (canBeAccessor : Bool) (target : BodyTarget) | induct (numParams : Nat) (ctors : Array Name)

structure CandidateDecl where
  relPath : String
  name : Name
  userDecl : String
  line : Nat
  startLine : Nat
  endLine : Nat
  kind : CandKind
  skipVars : Std.HashSet String
  allSecVars : Std.HashSet String
  declBinders : Std.HashSet String
  declSrc : String
  usesInferInstanceAs : Bool

def peelAllLams : Expr → Expr | .mdata _ b | .lam _ _ b _ => peelAllLams b | e => e

partial def peelPSumPath (e : Expr) : List Bool :=
  let e' := e.consumeMData
  if !e'.isApp then [] else match e'.getAppFn.consumeMData with
    | .const ``PSum.inl _ => [false]
    | .const ``PSum.inr _ => true :: (e'.getAppArgs.back?.map peelPSumPath |>.getD [])
    | _ => []

partial def peelPProdCall (e : Expr) (acc : List Bool := []) : Expr × List Bool :=
  let e' := e.consumeMData
  match e' with
  | .proj s idx inner => if s == ``PProd && idx ≤ 1 then peelPProdCall inner ((idx == 1) :: acc) else (e', acc)
  | _ => if e'.isApp then peelPProdCall e'.getAppFn acc else (e', acc)

def resolveBodyTarget (fullMap : Std.HashMap Name ConstantInfo) (userMap : Std.HashMap Name Name)
    (ci : ConstantInfo) (val : Expr) : BodyTarget × Expr × Expr :=
  let uDecl := privateToUserName ci.name
  let find? (suf : Name) :=
    let nm := uDecl ++ suf
    let hit? := fullMap[nm]?.map (nm, ·) |>.orElse fun _ => userMap[nm]?.bind fun r => fullMap[r]?.map (r, ·)
    hit?.bind fun (r, hci) => (hci.value? (allowOpaque := true)).map (r, hci, ·)
  if let some (h, hci, hv) := find? `_unsafe_rec then (.direct h false, hci.type, hv)
  else if let some (h, hci, hv) := find? `_sunfold then (.direct h false, hci.type, hv)
  else if let some (h, hci, hv) := find? `_f then (.direct h true, hci.type, hv)
  else if let some (h, hci, hv) := find? `_unary then (.direct h false, hci.type, hv)
  else
    let core := peelAllLams val
    let mutWF? := if !core.isApp then none else match core.getAppFn.consumeMData with
      | .const h _ => if (privateToUserName h).toString.endsWith "._mutual" then
          fullMap[h]?.bind fun hci => (hci.value? (allowOpaque := true)).map
            (.mutualWF h (core.getAppArgs.back?.map peelPSumPath |>.getD []), hci.type, ·)
        else none
      | _ => none
    mutWF?.getD <|
      let (hd, pprodPath) := peelPProdCall core
      let mutFix? : Option (BodyTarget × Expr × Expr) := match hd with
        | .const h _ => if (privateToUserName h).toString.endsWith ".mutual" then
            fullMap[h]?.bind fun hci => (hci.value? (allowOpaque := true)).bind fun hv =>
              let hc := peelAllLams hv
              if hc.isApp && hc.getAppFn.consumeMData.constName?.any (fun n => n.toString.startsWith "Lean.Order.") then
                some (.mutualFix h pprodPath, hci.type, hv)
              else none
          else none
        | _ => none
      mutFix?.getD (.self, ci.type, val)

def cloneName : Name → Name
  | .anonymous => .anonymous
  | .str p s => .str (cloneName p) (String.ofList s.toList)
  | .num p i => .num (cloneName p) (toString i).toNat!

def cloneTarget : BodyTarget → BodyTarget
  | .self => .self
  | .direct h b => .direct (cloneName h) b
  | .mutualWF h p => .mutualWF (cloneName h) p
  | .mutualFix h p => .mutualFix (cloneName h) p

/-- Lightweight per-module pre-filter (reads only `.olean` parts, freeing their regions before returning). -/
unsafe def prefilterModule (libDir srcDir : System.FilePath) (modName : Name) :
    IO (Option (Array CandidateDecl)) := do
  let base := (libDir / System.FilePath.mk (modName.toString.replace "." "/")).addExtension "olean"
  unless ← base.pathExists do return none
  let (expData, srvData, fullData, regions) ← readModuleParts base
  try
    let mut exportedNames : NameSet := {}; for c in expData.constants do exportedNames := exportedNames.insert c.name
    let mut ranges : NameMap DeclarationRanges := {}
    let mut instances : NameSet := {}; let mut projections : NameSet := {}; let mut certDecls : NameSet := {}
    for entries in #[expData.entries, srvData.entries, fullData.entries] do
      for (ext, es) in entries do
        let uext := privateToUserName ext
        if ext == `Lean.declRangeExt then
          for e in es do let (n, r) := (unsafeCast e : Name × DeclarationRanges); ranges := ranges.insert n r
        else if ext == `Lean.projectionFnInfoExt then
          for e in es do projections := projections.insert (unsafeCast e : Name × ProjectionFunctionInfo).1
        else if ext == `Lean.Meta.instanceExtension then
          for e in es do
            let ent := match (unsafeCast e : ScopedEnvExtension.Entry Meta.InstanceEntry) with | .global a | .scoped _ a => a
            if let some n := ent.globalName? then instances := instances.insert n
        else if uext == `Cslib.Tactic.certificateExt then
          for e in es do
            let nm := match (unsafeCast e : ScopedEnvExtension.Entry ((Name × Name × Bool) × Name × Array Name)) with
              | .global p | .scoped _ p => p.2.1
            certDecls := certDecls.insert nm
    let mut fullMap : Std.HashMap Name ConstantInfo := {}; let mut userMap : Std.HashMap Name Name := {}
    for c in fullData.constants do
      fullMap := fullMap.insert c.name c
      if isPrivateName c.name then userMap := userMap.insert (privateToUserName c.name) c.name
    let mut rawCands : Array (ConstantInfo × DeclarationRanges × CandKind) := #[]
    for ci in fullData.constants do
      if !exportedNames.contains ci.name || isPrivateName ci.name || certDecls.contains ci.name ||
          projections.contains ci.name || isGenerated ci.name then continue
      let some r := ranges.find? ci.name | continue
      match ci with
      | .thmInfo v | .axiomInfo v =>
        if exprHasCandidate [] v.type then rawCands := rawCands.push (ci, r, .typeOnly)
      | .defnInfo _ | .opaqueInfo _ =>
        let some val := ci.value? (allowOpaque := true) | continue
        let isOpaque := match ci with | .opaqueInfo _ => true | _ => false
        let isInst := !isOpaque && instances.contains ci.name
        let (target, bTy, bVal) := resolveBodyTarget fullMap userMap ci val
        let isRec := match target with | .self => false | _ => true
        let checkBody := isOpaque || isInst || isRec || !isAccessorBody none val
        let (bodyCore, lp) := peelBinders true (countLeadingForalls bTy) bVal
        if exprHasCandidate [] ci.type || (checkBody && exprHasCandidate lp bodyCore) then
          rawCands := rawCands.push (ci, r, if checkBody then .defWithBody (!isOpaque && !isInst && !isRec) target else .typeOnly)
      | .inductInfo v =>
        let ctors := v.ctors.toArray
        let hit := exprHasCandidate [] v.type || ctors.any fun cn =>
          match fullMap[cn]? with
          | some (.ctorInfo cv) => let (cb, lp) := peelBinders false v.numParams cv.type; exprHasCandidate lp cb
          | _ => false
        if hit then rawCands := rawCands.push (ci, r, .induct v.numParams ctors)
      | .ctorInfo _ | .recInfo _ | .quotInfo _ => pure ()
    if rawCands.isEmpty then return some #[]
    let relPath := modToRelPath modName; let srcPath := srcDir / System.FilePath.mk relPath
    let srcText ← if ← srcPath.pathExists then IO.FS.readFile srcPath else pure ""
    let codeLines := ((stripComments srcText).splitOn "\n").toArray
    let mut cands : Array CandidateDecl := #[]
    for (ci, r, kind) in rawCands do
      let lo := r.range.pos.line; let hi := r.range.endPos.line; let selLo := r.selectionRange.pos.line
      if !hasUserDeclKeyword codeLines lo selLo || hasCertAttr codeLines lo selLo then continue
      let (declBinders, sigEnd) := declSigBindersAndEnd codeLines selLo hi
      let endLine := match kind with | .typeOnly => sigEnd | _ => hi
      let mut declSrc := ""
      for ln in [max 1 lo : min codeLines.size endLine + 1] do declSrc := declSrc ++ codeLines[ln - 1]! ++ "\n"
      if !declSrc.isEmpty && !hasTupleProjToken declSrc true then continue
      let (allSecVars, projSecVars) := sectionVarNamesAbove codeLines lo
      let skipVars : Std.HashSet String :=
        projSecVars.fold (init := {}) fun acc v => if declBinders.contains v then acc else acc.insert v
      let name := cloneName ci.name
      let clonedKind := match kind with
        | .typeOnly => .typeOnly
        | .defWithBody acc t => .defWithBody acc (cloneTarget t)
        | .induct n ctors => .induct n (ctors.map cloneName)
      cands := cands.push {
        relPath, name, userDecl := (privateToUserName name).toString, line := selLo,
        startLine := lo, endLine, kind := clonedKind, skipVars, allSecVars, declBinders, declSrc,
        usesInferInstanceAs := hasSub declSrc "inferInstanceAs" }
    return some cands
  finally
    for r in regions do r.free

partial def scanMutualWFBranch (cfg : ScanCfg) (inSynth : Bool) (skipPSigma : Std.HashSet FVarId)
    (hits : IO.Ref (Array String)) (path : List Bool) (e : Expr) : MetaM Unit := do
  Meta.lambdaTelescope e fun xs core => do
    let mut ss := skipPSigma
    for x in xs do
      let ld ← x.fvarId!.getDecl
      if headConstIs ld.type ``PSigma && (ld.userName == `_x || ld.userName.hasMacroScopes) then ss := ss.insert x.fvarId!
    match path with
    | [] => scanExprMeta cfg true inSynth false {} {} ss hits core
    | dir :: rest =>
      let c := core.consumeMData
      if c.isApp && c.getAppFn.consumeMData.constName? == some ``PSum.casesOn && c.getAppArgs.size ≥ 6 then
        scanMutualWFBranch cfg inSynth ss hits rest (if dir then c.getAppArgs[5]! else c.getAppArgs[4]!)
      else scanExprMeta cfg true inSynth false {} {} ss hits core

partial def selectPProdBranch (path : List Bool) (e : Expr) : Expr :=
  match path with
  | [] => e
  | dir :: rest =>
    let e' := e.consumeMData
    if e'.isApp && e'.getAppFn.consumeMData.constName? == some ``PProd.mk && e'.getAppArgs.size ≥ 4 then
      selectPProdBranch rest (if dir then e'.getAppArgs[3]! else e'.getAppArgs[2]!)
    else e'

def verifyInEnv (env : Environment) (cands : Array CandidateDecl) : IO (Array ProjFinding) := do
  let ctx : Core.Context := { fileName := "<FrontierLint.Projections>", fileMap := default }
  let mut out : Array ProjFinding := #[]
  for cand in cands do
    let some ci := env.find? cand.name | continue
    let hitsRef ← IO.mkRef (#[] : Array String)
    let bodyCfg (isBelow := false) : ScanCfg := { declSrc := cand.declSrc, isBelow }
    let baseCfg : ScanCfg := {
      declSrc := cand.declSrc, skipVars := cand.skipVars, allSecVars := cand.allSecVars, declBinders := cand.declBinders }
    let act : MetaM Unit := do
      scanExprMeta baseCfg false false true {} {} {} hitsRef ci.type
      match cand.kind with
      | .defWithBody canBeAccessor .self =>
        if let some val := ci.value? (allowOpaque := true) then
          unless canBeAccessor && isAccessorBody (some env) val do
            Meta.lambdaBoundedTelescope val (countLeadingForalls ci.type) fun _ body =>
              scanExprMeta (bodyCfg) true cand.usesInferInstanceAs false {} {} {} hitsRef body
      | .defWithBody _ (.direct h isBelow) =>
        if let some (hci, hv) := (env.find? h).bind fun c => (c.value? (allowOpaque := true)).map (c, ·) then
          Meta.lambdaBoundedTelescope hv (countLeadingForalls hci.type) fun xs body => do
            let mut sp : Std.HashSet FVarId := {}
            if isBelow then for x in xs do if isBelowType (← x.fvarId!.getType) then sp := sp.insert x.fvarId!
            scanExprMeta (bodyCfg isBelow) true cand.usesInferInstanceAs false {} sp {} hitsRef body
      | .defWithBody _ (.mutualWF h path) =>
        if let some hv := (env.find? h).bind (·.value? (allowOpaque := true)) then
          Meta.lambdaTelescope hv fun _ core => do
            let c := core.consumeMData; let fn? := c.getAppFn.consumeMData.constName?
            let step? := if fn? == some ``WellFounded.Nat.fix then c.getAppArgs[3]? else if fn? == some ``WellFounded.fix then c.getAppArgs[4]? else none
            match step? with
            | some step => scanMutualWFBranch (bodyCfg) cand.usesInferInstanceAs {} hitsRef path step
            | none => scanExprMeta (bodyCfg) true cand.usesInferInstanceAs false {} {} {} hitsRef core
      | .defWithBody _ (.mutualFix h path) =>
        if let some hv := (env.find? h).bind (·.value? (allowOpaque := true)) then
          Meta.lambdaTelescope hv fun _ core => do
            match core.consumeMData.getAppArgs[2]?.map Expr.consumeMData with
            | some (.lam n t b bi) =>
              Meta.withLocalDecl n bi t fun x =>
                scanExprMeta (bodyCfg) true cand.usesInferInstanceAs false {} (({} : Std.HashSet FVarId).insert x.fvarId!) {} hitsRef
                  (selectPProdBranch path (b.instantiate1 x))
            | _ => scanExprMeta (bodyCfg) true cand.usesInferInstanceAs false {} {} {} hitsRef core
      | .induct numParams ctors =>
        for cn in ctors do
          if let some (.ctorInfo cv) := env.find? cn then
            Meta.forallBoundedTelescope cv.type (some numParams) fun _ ctorBody =>
              scanExprMeta (bodyCfg) false false false {} {} {} hitsRef ctorBody
      | .typeOnly => pure ()
    discard <| act.toIO ctx { env }
    for ch in (← hitsRef.get) do
      out := out.push {
        path := cand.relPath, line := cand.line, startLine := cand.startLine,
        endLine := cand.endLine, decl := cand.userDecl, chain := ch }
  return out

unsafe def run (libDir srcDir : System.FilePath) (scanAll : Bool) : IO UInt32 := do
  initSearchPath (← findSysroot) (← collectSearchPaths libDir srcDir)
  let stdout ← IO.getStdout
  let targets : Array Name ←
    if scanAll then
      pure <| (← discoverOleans libDir (libDir / "CslibFrontier")).qsort (·.toString < ·.toString)
    else
      let stdin ← IO.getStdin; let mut reqs : Array Name := #[]
      repeat
        let line ← stdin.getLine; if line.isEmpty then break
        let trimmed := line.trimAscii.toString; if trimmed.isEmpty then continue
        reqs := reqs.push ((trimmed.splitOn "\t").headD trimmed).toName
      pure reqs
  let mut scanned := 0; let mut missing : Array String := #[]; let mut incomplete : Array String := #[]
  let mut byMod : Std.HashMap Name (Array CandidateDecl) := {}; let mut candMods : Array Name := #[]
  for mod in targets do
    let pre ←
      try
        pure (Except.ok (← prefilterModule libDir srcDir mod))
      catch e =>
        pure (Except.error e)
    match pre with
    | .error e => incomplete := incomplete.push s!"{modToRelPath mod}: {e}"
    | .ok none => missing := missing.push mod.toString
    | .ok (some cands) =>
      scanned := scanned + 1
      if !cands.isEmpty then byMod := byMod.insert mod cands; candMods := candMods.push mod
  let mut allFindings : Array ProjFinding := #[]; let mut idx := 0
  let verifyBatch (mods : Array Name) : IO (Array ProjFinding) := do
    let env ← importModules (mods.map fun m => { module := m, importAll := true }) {} (level := .private)
    try
      let mut fs : Array ProjFinding := #[]
      for m in mods do fs := fs ++ (← verifyInEnv env (byMod.getD m #[]))
      return fs
    finally
      env.freeRegions
  while idx < candMods.size do
    let batch := candMods.extract idx (min candMods.size (idx + 16)); idx := idx + 16
    try allFindings := allFindings ++ (← verifyBatch batch)
    catch _ =>
      for m in batch do
        try allFindings := allFindings ++ (← verifyBatch #[m])
        catch e => incomplete := incomplete.push s!"{modToRelPath m}: failed to import ({e})"
  allFindings := allFindings.qsort fun a b =>
    a.path < b.path || (a.path == b.path && (a.line < b.line ||
      (a.line == b.line && (a.decl < b.decl || (a.decl == b.decl && a.chain < b.chain)))))
  for f in allFindings do stdout.putStrLn f.toJson.compress
  stdout.putStrLn <| Json.compress <| Json.mkObj [("summary", Lean.toJson true),
    ("scanned", Lean.toJson scanned), ("missing", Lean.toJson missing), ("incomplete", Lean.toJson incomplete)]
  return 0

end Projections

/-! ## CLI router (extensible for PR 4: `encodings`) -/

unsafe def parseTacticsArgs :
    List String → System.FilePath → System.FilePath → Bool →
      Except String (System.FilePath × System.FilePath × Bool)
  | [], libDir, srcDir, scanAll => .ok (libDir, srcDir, scanAll)
  | "--lib-dir" :: dir :: rest, _, srcDir, scanAll => parseTacticsArgs rest dir srcDir scanAll
  | "--src-dir" :: dir :: rest, libDir, _, scanAll => parseTacticsArgs rest libDir dir scanAll
  | "--all" :: rest, libDir, srcDir, _ => parseTacticsArgs rest libDir srcDir true
  | flag :: _, _, _, _ => .error s!"unknown flag: {flag}"

unsafe def parseDeadCodeArgs :
    List String → System.FilePath → System.FilePath → Bool → Bool → Option System.FilePath →
      Except String (System.FilePath × System.FilePath × Bool × Bool × Option System.FilePath)
  | [], libDir, srcDir, scanAll, pureImports, iaFile => .ok (libDir, srcDir, scanAll, pureImports, iaFile)
  | "--lib-dir" :: dir :: rest, _, srcDir, scanAll, pureImports, iaFile =>
    parseDeadCodeArgs rest dir srcDir scanAll pureImports iaFile
  | "--src-dir" :: dir :: rest, libDir, _, scanAll, pureImports, iaFile =>
    parseDeadCodeArgs rest libDir dir scanAll pureImports iaFile
  | "--all" :: rest, libDir, srcDir, _, pureImports, iaFile =>
    parseDeadCodeArgs rest libDir srcDir true pureImports iaFile
  | "--pure-imports" :: rest, libDir, srcDir, scanAll, _, iaFile =>
    parseDeadCodeArgs rest libDir srcDir scanAll true iaFile
  | "--import-all-file" :: path :: rest, libDir, srcDir, scanAll, pureImports, _ =>
    parseDeadCodeArgs rest libDir srcDir scanAll pureImports (some path)
  | flag :: _, _, _, _, _, _ => .error s!"unknown flag: {flag}"

end CslibFrontierScripts.FrontierLint

unsafe def main (args : List String) : IO UInt32 := do
  match args with
  | "tactics" :: rest =>
    match CslibFrontierScripts.FrontierLint.parseTacticsArgs rest ".lake/build/lib/lean" "." false with
    | .ok (libDir, srcDir, scanAll) => CslibFrontierScripts.FrontierLint.Tactics.run libDir srcDir scanAll
    | .error msg => IO.eprintln s!"frontier_lint tactics: {msg}"; return 2
  | "dead-code" :: rest =>
    match CslibFrontierScripts.FrontierLint.parseDeadCodeArgs rest ".lake/build/lib/lean" "." false false none with
    | .ok (libDir, srcDir, scanAll, pureImports, iaFile) =>
      CslibFrontierScripts.FrontierLint.DeadCode.run libDir srcDir scanAll pureImports iaFile
    | .error msg => IO.eprintln s!"frontier_lint dead-code: {msg}"; return 2
  | "projections" :: rest =>
    match CslibFrontierScripts.FrontierLint.parseTacticsArgs rest ".lake/build/lib/lean" "." false with
    | .ok (libDir, srcDir, scanAll) => CslibFrontierScripts.FrontierLint.Projections.run libDir srcDir scanAll
    | .error msg => IO.eprintln s!"frontier_lint projections: {msg}"; return 2
  | _ =>
    IO.eprintln "usage: frontier_lint <tactics|dead-code|projections> [--lib-dir DIR] [--src-dir DIR] [--all] < stdin"
    return 2
