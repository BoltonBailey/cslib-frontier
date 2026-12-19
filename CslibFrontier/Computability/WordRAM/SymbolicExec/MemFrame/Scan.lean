/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Computability.WordRAM.Heap
public meta import CslibFrontier.Computability.WordRAM.StoreFree
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame.Core
public meta import Mathlib.Data.Set.Function

/-!
# Local-context and hint scanning for `mem_frame`

Scans local hypotheses and user-supplied hints into indexed `Facts`: whole-memory equations,
`Data` state equalities, `Modifies` and `Set.EqOn` frames, quantified pointwise frames and slice
equations, lazy `J.mem_eq` execution frames, conjunctions, and nested `Prop`-valued structures
that may carry memory facts.

## Main definitions

* `Cslib.WordRAM.MemFrame.scan`: two-pass incremental scanner over the local context and hints.
-/

public meta section

namespace Cslib.WordRAM.MemFrame

open Lean Meta

/-- The frame `J.mem_eq he` of an execution hypothesis `he : J ...`, such as `Exec` or
`ExecWithin`, when the lemma `J.mem_eq` exists in the environment. -/
private def execFrame? (he ty : Expr) (J : Name) : MetaM (Option (Expr × Frame)) := do
  let ty := ty.cleanupAnnotations
  if J == ``ExecWithin && ty.getAppNumArgs == 7 then
    let args := ty.getAppArgs
    let proof := mkAppN (mkConst ``ExecWithin.mem_eq)
      #[args[0]!, args[1]!, args[2]!, args[6]!, args[3]!, args[4]!, args[5]!, he]
    let sfTy := mkApp3 (mkConst ``Code.StoreFree) args[0]! args[1]! args[3]!
    let yMem := mkApp2 (mkConst ``Data.mem) args[1]! args[5]!
    let xMem := mkApp2 (mkConst ``Data.mem) args[1]! args[4]!
    let memTy := mkForall `_ .default (mkConst ``Nat) (mkConst ``Nat)
    let pTy := mkForall `hc .default sfTy (mkApp3 (mkConst ``Eq [.succ .zero]) memTy yMem xMem)
    return some (memKey yMem,
      { proof, type := pTy, name := m!"{he}.mem_eq", targetMem? := some xMem })
  let lemmaName := if J == ``Cslib.Program.Exec then ``Exec.mem_eq else J ++ `mem_eq
  unless (← getEnv).contains lemmaName do return none
  withNewMCtxDepth do
    let c ← mkConstWithFreshMVarLevels lemmaName
    let (xs, bis, _) ← forallMetaTelescope (← inferType c)
    let some idx := bis.findIdx? (· == .default) | return none
    unless ← isDefEq (← inferType xs[idx]!) ty do return none
    unless ← isDefEq xs[idx]! he do return none
    let proof := (← abstractMVars (mkAppN c xs) (levels := false)).expr
    if proof.hasMVar then return none
    let pTy ← inferType proof
    let some (α, lhs, rhs) := pTy.getForallBody.eq? | return none
    let (keyMem, tgt?) ← if ← isMemType α then
        pure (lhs, if !rhs.hasLooseBVars then some rhs else none)
      else if α.isConstOf ``Nat then
        let .app m' _ := lhs.cleanupAnnotations | return none
        if m'.hasLooseBVars then return none
        let t? := match rhs.cleanupAnnotations with
          | .app mR _ => if !mR.hasLooseBVars then some mR else none
          | _ => none
        pure (m', t?)
      else return none
    return some (memKey keyMem, { proof, type := pTy, name := m!"{he}.mem_eq", targetMem? := tgt? })

private def quantReadEq? (ty : Expr) : Option (Expr × Expr × Expr × Expr) := do
  guard ty.isForall
  let (α, lhs, rhs) ← ty.getForallBody.cleanupAnnotations.eq?
  guard (α.isConstOf ``Nat)
  let .app m addr := lhs.cleanupAnnotations | none
  guard (addr.hasLooseBVars && !m.hasLooseBVars)
  return (m, addr, lhs.cleanupAnnotations, rhs.cleanupAnnotations)

private def frameHead? (ty : Expr) : Option (Expr × Expr) := do
  let (m', aL, _, rhs) ← quantReadEq? ty
  let .app m aR := rhs | none
  guard (aL == aR && !m.hasLooseBVars && m' != m)
  return (m', m)

private def sliceHead? (ty : Expr) : Option Expr := do
  let (m, _, lhs, rhs) ← quantReadEq? ty
  guard (rhs.find? (· == lhs)).isNone
  return m

private partial def stripForallsAndLets (e : Expr) : Expr :=
  match e.cleanupAnnotations with
  | .forallE _ _ b _ | .letE _ _ _ b _ => stripForallsAndLets b
  | e => e

private def memFieldConsts : Array Name :=
  #[``Data, ``Data.mem, ``Function.update, ``Modifies, ``Set.EqOn, ``ExecWithin,
    ``Cslib.Program.Exec, ``And]

/-- Whether a `Prop`-valued structure `c` can yield any memory fact directly or via nested `Prop`
structures (keyed by `(c, depth)` so depth cutoffs never poison shallower lookups). -/
private partial def structMayHaveMemField (env : Environment) (unfoldDefs : NameSet)
    (memo : IO.Ref (Std.HashMap (Name × ℕ) Bool)) (c : Name) (depth : ℕ := 0) : MetaM Bool := do
  if depth ≥ 3 then return false
  if let some b := (← memo.get)[(c, depth)]? then return b
  let cacheRes (b : Bool) : MetaM Bool := do
    memo.modify (·.insert (c, depth) b)
    return b
  if !isStructure env c || isClass env c || c == ``Iff then return ← cacheRes false
  let some info := env.find? c | return false
  unless info.type.getForallBody.isProp do return ← cacheRes false
  for field in getStructureFields env c do
    let some proj := getProjFnForField? env c field | continue
    let some pInfo := env.find? proj | continue
    let fTy := pInfo.type.getForallBody
    let hasMemConst := (fTy.find? fun e =>
      match e.constName? with
      | some n => memFieldConsts.contains n || unfoldDefs.contains n ||
          env.contains (n ++ `mem_eq) || isMatcherCore env n
      | none => false).isSome
    if hasMemConst then return ← cacheRes true
    let body := stripForallsAndLets fTy
    if body.getAppFn.isBVar then return ← cacheRes true
    if let some (α, lhs, rhs) := body.eq? then
      if lhs.cleanupAnnotations.getAppFn.isBVar || rhs.cleanupAnnotations.getAppFn.isBVar ||
          isSyntacticMemTy α then
        return ← cacheRes true
    if let .const sub _ := body.getAppFn then
      if sub != c then
        if ← structMayHaveMemField env unfoldDefs memo sub (depth + 1) then
          return ← cacheRes true
  cacheRes false

private def unfoldOrWhnf (e : Expr) : MetaM Expr := do
  if let some e' ← withAtLeastTransparency .default <| unfoldDefinition? e then
    return e'
  whnf e

private def insertKnownMem (s : Std.HashSet Expr) (m : Expr) : Std.HashSet Expr :=
  (s.insert (memKey m)).insert m.cleanupAnnotations

private def pushMap {α : Type} (m : Std.HashMap Expr (Array α)) (k : Expr) (v : α) :
    Std.HashMap Expr (Array α) :=
  m.insert k ((m.getD k #[]).push v)

/-- Record `h : ty` into `Facts`. -/
private partial def addFact (structMemo : IO.Ref (Std.HashMap (Name × ℕ) Bool)) (h ty : Expr)
    (name : MessageData) (depth : ℕ := 0) (isHint : Bool := false) : StateT Facts MetaM Unit := do
  let ty := headZeta ty.cleanupAnnotations.headBeta
  if isNonMemScanHead ty then return
  let reg (m : Expr) : StateT Facts MetaM Unit :=
    modify fun F => { F with knownMems := insertKnownMem F.knownMems m }
  let isKnownOrFVarMem (m : Expr) : StateT Facts MetaM Bool := do
    if isIntrinsicMem m then return true
    if (← get).knownMems.contains (memKey m) then return true
    if m.isFVar then isMemType (← inferType m) else return false
  let addWholePair (m₁ m₂ pf occL occR : Expr) : StateT Facts MetaM Unit := do
    let addOne (a b p : Expr) (fwd : Bool) (nm : MessageData) : StateT Facts MetaM Unit := do
      let kA := memKey a
      if kA == memKey b then return
      reg a
      reg b
      let eq : WholeEq := { proof := p, rhs := b, forward := fwd, name := nm }
      modify fun F => { F with wholeEqs := pushMap F.wholeEqs kA eq }
    if (occR.find? (· == occL)).isNone then addOne m₁ m₂ pf true name
    if (occL.find? (· == occR)).isNone then addOne m₂ m₁ (← mkEqSymm pf) false m!"{name}.symm"
  let addFrame (m' : Expr) (f : Frame) : StateT Facts MetaM Unit := do
    reg m'
    modify fun F => { F with frames := pushMap F.frames (memKey m') f }
  let addCell (m addr val proof : Expr) (nm : MessageData) : StateT Facts MetaM Unit := do
    reg m
    modify fun F =>
      { F with cellVals := pushMap F.cellVals (memKey m) { addr, val, proof, name := nm } }
  if let some (α, lhs, rhs) := ty.eq? then
    let lhs := lhs.cleanupAnnotations
    let rhs := rhs.cleanupAnnotations
    if lhs == rhs then return
    if α.isConstOf ``Nat then
      let defs := (← get).unfoldDefs
      let lhsU ← unfoldHeadDefs defs lhs
      let rhsU ← unfoldHeadDefs defs rhs
      let mkH : MetaM Expr :=
        if lhsU == lhs && rhsU == rhs then pure h else mkExpectedTypeHint h (mkNatEq lhsU rhsU)
      let mut handledLhs := false
      if let .app m a := lhsU then
        if (rhsU.find? (· == lhsU)).isNone then
          if ← isKnownOrFVarMem m then
            let h' ← mkH
            addCell m a rhsU h' name
            if let .app mR aR := rhsU then
              let isMemR ← if isIntrinsicMem mR then pure true
                else pure ((← get).knownMems.contains (memKey mR))
              if isMemR then
                reg mR
                if aR == a && (lhsU.find? (· == rhsU)).isNone then
                  addCell mR a lhsU (← mkEqSymm h') m!"{name}.symm"
            handledLhs := true
      if !handledLhs then
        if let .app m a := rhsU then
          if isIntrinsicMem m && (lhsU.find? (· == rhsU)).isNone then
            addCell m a lhsU (← mkEqSymm (← mkH)) m!"{name}.symm"
      return
    if ← isMemType α then
      addWholePair lhs rhs h lhs rhs
      return
    if α.isAppOfArity ``Data 1 then
      let r := α.appArg!
      let pf ← mkAppM ``congrArg #[mkApp (mkConst ``Data.mem) r, h]
      addWholePair (mkApp2 (mkConst ``Data.mem) r lhs) (mkApp2 (mkConst ``Data.mem) r rhs)
        pf lhs rhs
    return
  if ty.isAppOfArity ``Modifies 3 then
    let writes := ty.getArg! 0
    let before := ty.getArg! 1
    let after := ty.getArg! 2
    reg before
    let (pf, fTy) ← if writes.cleanupAnnotations.isAppOfArity ``Block.footprint 1 then
        let b := writes.cleanupAnnotations.appArg!
        let pf ← mkAppOptM ``Iff.mp #[none, none,
          some (← mkAppOptM ``Modifies.block_iff #[some b, some before, some after]), some h]
        pure (pf, ← inferType pf)
      else pure (h, ← unfoldOrWhnf ty)
    addFrame after { proof := pf, type := fTy, name, targetMem? := some before }
    return
  if ty.isAppOfArity ``Set.EqOn 5 then
    let f₁ := ty.getArg! 2
    let f₂ := ty.getArg! 3
    if ← isMemType (← inferType f₁) then
      let ty' ← unfoldOrWhnf ty
      addFrame f₁ { proof := h, type := ty', name, targetMem? := some f₂ }
      let hSymm ← mkAppM ``Set.EqOn.symm #[h]
      let tySymm ← unfoldOrWhnf (← inferType hSymm)
      addFrame f₂
        { proof := hSymm, type := tySymm, name := m!"{name}.symm", targetMem? := some f₁ }
    return
  if ty.isForall then
    if let some (m', m) := frameHead? ty then
      let isMem ← if isIntrinsicMem m' || isIntrinsicMem m then pure true
        else isMemType (← inferType m')
      if isMem then
        reg m
        addFrame m' { proof := h, type := ty, name, targetMem? := some m }
        return
    if let some m := sliceHead? ty then
      if ← isKnownOrFVarMem m then
        reg m
        modify fun F =>
          { F with sliceVals := pushMap F.sliceVals (memKey m) { proof := h, type := ty, name } }
        return
    if isHint then
      if let some (α, lhs, _) := ty.getForallBody.cleanupAnnotations.eq? then
        if α.isConstOf ``Nat && lhs.isApp then
          modify fun F =>
            { F with patternFrames := F.patternFrames.push { proof := h, type := ty, name } }
    return
  if let some (p, q) := ty.and? then
    addFact structMemo (mkApp3 (mkConst ``And.left) p q h) p name depth isHint
    addFact structMemo (mkApp3 (mkConst ``And.right) p q h) q name depth isHint
    return
  let .const c lvls := ty.getAppFn | return
  if let some (mk, ef) ← execFrame? h ty c then
    modify fun F =>
      { F with knownMems := F.knownMems.insert mk, execFrames := pushMap F.execFrames mk ef }
    return
  if depth < 4 then
    if (← get).unfoldDefs.contains c then
      if let some ty' ← unfoldHeadDef? (← get).unfoldDefs ty then
        addFact structMemo h ty' name (depth + 1) isHint
        return
    if ← isMatcher c then
      let ty' ← withAtLeastTransparency .default <| whnf ty
      if ty' != ty then
        addFact structMemo h ty' name (depth + 1) isHint
        return
  let env ← getEnv
  unless depth < 3 do return
  unless ← structMayHaveMemField env (← get).unfoldDefs structMemo c depth do return
  let tyArgs := ty.getAppArgs
  for field in getStructureFields env c do
    let some proj := getProjFnForField? env c field | continue
    let p := mkApp (mkAppN (mkConst proj lvls) tyArgs) h
    addFact structMemo p (← inferType p) m!"{name}.{field}" (depth + 1) isHint

private def registerMemFromType (ty : Expr) (F : Facts) : MetaM Facts := do
  let ty := headZeta ty.cleanupAnnotations.headBeta
  if isNonMemScanHead ty then return F
  let add2 (m₁ m₂ : Expr) : Facts :=
    { F with knownMems := insertKnownMem (insertKnownMem F.knownMems m₁) m₂ }
  if let some (α, lhs, rhs) := ty.eq? then
    if !α.isConstOf ``Nat then
      if ← isMemType α then return add2 lhs rhs
    return F
  if ty.isAppOfArity ``Modifies 3 then return add2 (ty.getArg! 1) (ty.getArg! 2)
  if ty.isAppOfArity ``Set.EqOn 5 then
    let f₁ := ty.getArg! 2
    if ← isMemType (← inferType f₁) then return add2 f₁ (ty.getArg! 3)
  if let some (m', m) := frameHead? ty then return add2 m' m
  return F

private def declMayProvideStoreFree (ty : Expr) : MetaM Bool := do
  let hasSF (e : Expr) : Bool :=
    (e.find? fun t => t.isConstOf ``Code.StoreFree || t.isConstOf ``Op.StoreFree).isSome
  let ty := ty.cleanupAnnotations
  if hasSF ty then return true
  if let .const n _ := ty.getAppFn then
    if ← isReducible n then return hasSF (← whnfR ty)
  return false

/-- Two-pass scan over the local context plus explicit hints, optionally extending an already
scanned parent `Facts` (falling back to a full scan whenever newly introduced declarations
register a new memory in `knownMems`). Also returns whether any newly scanned local declaration
could supply a `StoreFree` assumption. -/
partial def scan (unfoldDefs : NameSet) (hints : Array (Expr × MessageData × Bool))
    (base? : Option (Facts × FVarIdSet × IO.Ref (Std.HashMap (Name × ℕ) Bool)) := none) :
    MetaM (Facts × FVarIdSet × IO.Ref (Std.HashMap (Name × ℕ) Bool) × Bool) := do
  let (F0, skipFVars, structMemo) ← match base? with
    | some b => pure b
    | none => pure (({ unfoldDefs } : Facts), ({} : FVarIdSet), ← IO.mkRef {})
  let mut F := F0
  let prevKnownSize := F0.knownMems.size
  let mut newDecls : Array LocalDecl := #[]
  let mut allFVars := skipFVars
  let mut hasNewSF := false
  for d in ← getLCtx do
    if d.isImplementationDetail || skipFVars.contains d.fvarId then continue
    allFVars := allFVars.insert d.fvarId
    newDecls := newDecls.push d
    let ty ← instantiateMVars d.type
    if !hasNewSF then
      if ← declMayProvideStoreFree ty then hasNewSF := true
    if !isNonMemScanHead ty then
      if ← isMemType ty then F := { F with knownMems := F.knownMems.insert d.toExpr }
      F ← registerMemFromType ty F
  if base?.isNone then
    for (h, _, _) in hints do
      F ← registerMemFromType (← instantiateMVars (← inferType h)) F
  for d in newDecls do
    let ty ← instantiateMVars d.type
    if !isNonMemScanHead ty then
      (_, F) ← (addFact structMemo d.toExpr ty m!"{d.toExpr}").run F
  if base?.isSome && F.knownMems.size > prevKnownSize then
    let (Ffull, allFull, memoFull, _) ← scan unfoldDefs hints none
    return (Ffull, allFull, memoFull, hasNewSF)
  if base?.isNone then
    let mut arithHints : Array Expr := #[]
    for (h, nm, isHint) in hints do
      let ty ← instantiateMVars (← inferType h)
      (_, F) ← (addFact structMemo h ty nm (isHint := isHint)).run F
      unless ty.isForall do arithHints := arithHints.push h
    F := { F with arithHints }
  return (F, allFVars, structMemo, hasNewSF)

end Cslib.WordRAM.MemFrame

end
