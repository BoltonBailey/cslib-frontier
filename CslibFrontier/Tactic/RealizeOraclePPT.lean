/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Probabilistic.Oracle.Repeat
public import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
public import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
public import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
public import CslibFrontier.Tactic.RealizePPT
public meta import CslibFrontier.Tactic.Realize.PPTCommon
public meta import Lean.Elab.Tactic

/-!
# Syntax-directed oracle-PPT lowering (`@[oracle_ppt]` and `realize_oracle_ppt`)

Provides the scoped `@[oracle_ppt]` certificate registry and the deterministic syntax-directed
tactic `realize_oracle_ppt` for lowering `IsOraclePPT`, `IsOraclePPTOn`, `IsPPT`, `IsPPTOn`, and
`ComputableInPolyTime` goals across:

* scoped `@[oracle_ppt]` caller certificates (`local`/`scoped`/global),
* multi-channel oracle handlers on finite nullary inductives (`IsOraclePPTOn.finite_cases`),
* stateless open and closed oracle substitution (`OracleComp.interpret`, `ProbOracleComp.simulate`,
  and `ProbOracleComp.run`),
* bounded oracle loops (`OracleComp.replicate`, `List.mapM`), and
* framed `enc_structure`/`dec_structure` records in unopened namespaces plus `let`-sharing.

Pure deterministic and closed-PPT subgoals delegate to `realize_ppt`, sharing core meta utilities
with `CslibFrontier.Tactic.RealizePPT` via `CslibFrontier.Tactic.Realize.PPTCommon`.

## Main definitions

* `oracle_ppt`: scoped attribute registering `IsOraclePPT`, `IsOraclePPTOn`, `IsPPT`, `IsPPTOn`,
  and `ComputableInPolyTime` lemmas for `realize_oracle_ppt`.
* `realize_oracle_ppt`: syntax-directed lowering tactic for oracle-PPT, PPT, and polynomial-time
  goals.
-/

public meta section

namespace Cslib.Tactic.RealizeOraclePPT

open Lean Meta Elab Tactic Cslib.Probability Turing.MultiTapeTM Cslib.Tactic.Realize.PPTCommon

/-- One registered `@[oracle_ppt]` lowering rule. -/
structure OraclePPTRule where
  /-- Declaration name of the theorem. -/
  declName : Name
  /-- Canonicalized target predicate (`IsOraclePPTOn`, `IsPPTOn`, or `ComputableInPolyTime`). -/
  pred : Name
  /-- Head constant of the program body, if any. -/
  progHead? : Option Name
  deriving Inhabited, BEq, Repr

/-- Indexed lookup table for `@[oracle_ppt]` rules. -/
structure OraclePPTTable where
  /-- Rules indexed by `(canonicalPred, headConst)`. -/
  byHead : Std.HashMap (Name × Name) (Array OraclePPTRule) := {}
  /-- Fallback rules indexed only by `canonicalPred` (variable-headed conclusions). -/
  wildcard : Std.HashMap Name (Array OraclePPTRule) := {}
  deriving Inhabited

private def OraclePPTTable.insert (tbl : OraclePPTTable) (r : OraclePPTRule) : OraclePPTTable :=
  let pushUnique (arr : Array OraclePPTRule) :=
    if arr.any (·.declName == r.declName) then arr else arr.push r
  match r.progHead? with
  | some h =>
    let k := (r.pred, h)
    { tbl with byHead := tbl.byHead.insert k (pushUnique (tbl.byHead.getD k #[])) }
  | none =>
    { tbl with wildcard := tbl.wildcard.insert r.pred (pushUnique (tbl.wildcard.getD r.pred #[])) }

/-- Scoped persistent extension holding theorems tagged with `@[oracle_ppt]`. -/
initialize oraclePptExt : SimpleScopedEnvExtension OraclePPTRule OraclePPTTable ←
  registerSimpleScopedEnvExtension { addEntry := OraclePPTTable.insert, initial := {} }

private def parseRuleConclusion? (concl : Expr) : MetaM (Option (Name × Expr)) := do
  let c := (← whnfR concl).consumeMData
  if c.isAppOfArity ``IsOraclePPTOn 7 then return some (``IsOraclePPTOn, c.getAppArgs[6]!)
  if c.isAppOfArity ``IsOraclePPT 5 then return some (``IsOraclePPTOn, c.getAppArgs[4]!)
  if c.isAppOfArity ``IsPPTOn 5 then return some (``IsPPTOn, c.getAppArgs[4]!)
  if c.isAppOfArity ``IsPPT 3 then return some (``IsPPTOn, c.getAppArgs[2]!)
  if c.isAppOfArity ``ComputableInPolyTime 5 then
    return some (``ComputableInPolyTime, c.getAppArgs[2]!)
  return none

/-- Register a theorem as an oracle-PPT lowering rule for `realize_oracle_ppt`.
The theorem must conclude `IsOraclePPTOn`, `IsOraclePPT`, `IsPPTOn`, `IsPPT`, or
`ComputableInPolyTime` (optionally under universal binders). Respects `local`, `scoped`, and
global attribute modifiers. -/
syntax (name := oraclePptAttr) "oracle_ppt" : attr

initialize registerBuiltinAttribute {
  name := `oraclePptAttr
  descr := "registers a certificate lemma for the `realize_oracle_ppt` tactic"
  applicationTime := .afterTypeChecking
  add := fun declName stx kind => do
    unless stx.isOfKind ``oraclePptAttr do throwUnsupportedSyntax
    let rule ← withoutExporting do
      MetaM.run' do
        let info ← getConstInfo declName
        forallTelescope info.type fun _ concl => do
          let some (pred, prog) ← parseRuleConclusion? concl
            | throwError "`@[oracle_ppt]`: `{.ofConstName declName}` must conclude \
                `IsOraclePPTOn`, `IsOraclePPT`, `IsPPTOn`, `IsPPT`, or `ComputableInPolyTime`, \
                got{indentExpr concl}"
          let prog ← flattenStructMatches (← Core.betaReduce (← etaExpand prog))
          let progHead? ← lambdaTelescope prog fun _ b => headConstName? b
          return ({ declName, pred, progHead? } : OraclePPTRule)
    oraclePptExt.add rule kind
}

private def unfoldOracleWrappers (e : Expr) : MetaM Expr :=
  deltaExpand e fun n =>
    n == ``IsOraclePPT || n == ``IsPPT || n == ``encHandlerCall ||
    n == ``encStatelessHandlerCall

private def defaultOpEncoding (opTy : Expr) : MetaM Expr := do
  let opTy := (← whnfR (← instantiateMVars opTy)).consumeMData
  if opTy == mkConst ``Unit || opTy == mkConst ``PUnit [Level.one] then return mkConst ``encUnit
  if opTy.isConstOf ``Bool then return mkConst ``encBool
  let env ← getEnv
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let rawTy ← instantiateMVars decl.type
    if (rawTy.find? fun
        | .const n _ => n == ``IsOraclePPTOn || n == ``IsOraclePPT ||
            n == ``IsPPTOn || n == ``IsPPT
        | _ => false).isNone then continue
    let ty ← deltaExpand rawTy fun n =>
      getReducibilityStatusCore env n == .reducible
    if let some found := ty.find? fun e =>
        e.isAppOfArity ``encProd 4 && (e.getArg! 0).consumeMData == opTy &&
          (e.getArg! 3).consumeMData.isConstOf ``encBits then
      return found.getArg! 2
    if let some found := ty.find? fun e =>
        e.isAppOfArity ``encFinEnum 2 && (e.getArg! 0).consumeMData == opTy then
      return found
  mkAppOptM ``encFinite #[opTy, ← synthInstance (← mkAppM ``Finite #[opTy])]

private def solveSubgoals (recSolve : MVarId → MetaM Unit) (sgs : List MVarId) : MetaM Unit := do
  for sg in sgs do
    if ← sg.isAssigned then continue
    sg.withContext do
      let ty ← instantiateMVars (← sg.getType)
      if !ty.hasExprMVar && (← isClass? ty).isSome then
        match ← synthInstance? ty with
        | some inst => sg.assign inst
        | none => throwError "realize_oracle_ppt: missing instance{indentExpr ty}"
  let mut encDeferred := #[]
  let mut constDeferred := #[]
  let mut deferred := #[]
  for sg in sgs do
    if ← sg.isAssigned then continue
    let ty ← sg.withContext do instantiateMVars (← sg.getType)
    if ← sg.withContext do pure ((← isClass? ty).isSome || !(← isProp ty)) then
      let tagStr := match ← sg.getTag with | .str _ s => s | n => n.toString
      if tagStr == "operationEncoding" || tagStr == "opEncoding" ||
          tagStr == "externalEncoding" then
        if ty.isAppOfArity ``Function.Embedding 2 then
          let _ ← tryMeta <| sg.withContext do
            let enc ← defaultOpEncoding (ty.getArg! 0)
            if ← isDefEq (← inferType enc) ty then sg.assign enc
      if !(← sg.isAssigned) then deferred := deferred.push sg
    else if ← sg.withContext (hasMVarEncIn ty) then encDeferred := encDeferred.push sg
    else if ← sg.withContext (isConstCompWithMVarOut ty) then
      constDeferred := constDeferred.push sg
    else recSolve sg
  for sg in constDeferred ++ encDeferred do
    if !(← sg.isAssigned) then recSolve sg
  for dg in deferred do
    if ← dg.isAssigned then continue
    dg.withContext do
      let ty ← instantiateMVars (← dg.getType)
      if let some inst ← synthInstance? ty then dg.assign inst
      else throwError "realize_oracle_ppt: undetermined parameter{indentExpr ty}"

private def tryOraclePPTRules (goal : MVarId) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return false
  let headName? ← lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[spec.progIdx]!))
    fun _ b => headConstName? b
  let tbl := oraclePptExt.getState (← getEnv)
  let wild := (tbl.wildcard.getD spec.pred #[]).reverse
  let cands := match headName? with
    | some h => (tbl.byHead.getD (spec.pred, h) #[]).reverse ++ wild
    | none => wild
  for rule in cands do
    if ← tryApplyOrPreprocess goal (mkConstWithFreshMVarLevels rule.declName) spec recSolve
        (solveSubgoals recSolve) unfoldOracleWrappers (checkOut := true) then
      return true
  return false

private def tryRuleOn (recSolve : MVarId → MetaM Unit) (spec : PredSpec)
    (g : MVarId) (r : Name) : MetaM Bool :=
  tryMeta do
    applyThmProgFirst g (← mkConstWithFreshMVarLevels r) spec (solveSubgoals recSolve)
      unfoldOracleWrappers

private def tryRulesOn (recSolve : MVarId → MetaM Unit) (spec : PredSpec)
    (g : MVarId) (rs : Array Name) : MetaM Bool :=
  rs.anyM (tryRuleOn recSolve spec g)

private def tryRealizePPT (goal : MVarId) : MetaM Bool := do
  if ← goal.withContext (hasMVarEncIn (← goal.getType)) then return false
  tryMeta do
    let rem ← (Lean.Elab.Tactic.run goal <| Term.withoutErrToSorry <| withoutRecover <|
      evalTactic (← `(tactic| realize_ppt))).run'
    unless rem.isEmpty do throwError "realize_ppt left open goals"

private def isNullaryFiniteInductive (ty : Expr) : MetaM (Option Expr) := do
  let ty := (← whnfR ty).consumeMData
  let some indName := ty.getAppFn.constName? | return none
  if #[``Bool, ``Option, ``Sum, ``Unit, ``PUnit].contains indName then return none
  let some (.inductInfo ind) := (← getEnv).find? indName | return none
  if ind.ctors.length < 2 || ind.numIndices != 0 then return none
  for c in ind.ctors do
    let some (.ctorInfo ci) := (← getEnv).find? c | return none
    if ci.numFields != 0 then return none
  synthInstance? (← mkAppM ``Finite #[ty])

/-- Split a multi-branch `match` or `casesOn` on a finite nullary inductive via
`IsOraclePPTOn.finite_cases` and certify each constructor branch. -/
private def tryFiniteCases (goal : MVarId) (recSolve : MVarId → MetaM Unit) : MetaM Bool :=
  goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity ``IsOraclePPTOn 7 do return false
  let args := target.getAppArgs
  let dom := args[oraclePPTSpec.domIdx]!
  let encIn := args[oraclePPTSpec.encInIdx]!
  let prog ← Core.betaReduce (← etaExpand args[oraclePPTSpec.progIdx]!)
  tryMeta do
    let some (opTy, finInst, tagFn, branchFn) ← lambdaTelescope prog fun xs b => do
        unless xs.size == 1 do return none
        let x := xs[0]!
        let b := b.consumeMData
        if let some (.str indName "casesOn") := b.getAppFn.constName? then
          let some (.inductInfo ind) := (← getEnv).find? indName | return none
          let bArgs := b.getAppArgs
          if bArgs.size ≥ ind.numParams + 2 &&
              bArgs[ind.numParams + 1]!.containsFVar x.fvarId! then
            let opTy ← inferType bArgs[ind.numParams + 1]!
            if let some finInst ← isNullaryFiniteInductive opTy then
              let branchFn ← withLocalDeclD `op opTy fun op =>
                mkLambdaFVars #[op, x] (mkAppN b.getAppFn (bArgs.set! (ind.numParams + 1) op))
              return some (opTy, finInst, ← mkLambdaFVars #[x] bArgs[ind.numParams + 1]!, branchFn)
        let some m ← matchMatcherApp? b | return none
        unless m.alts.size ≥ 2 && m.remaining.isEmpty do return none
        for idx in [:m.discrs.size] do
          let d := m.discrs[idx]!
          if !d.containsFVar x.fvarId! then continue
          let dTy ← whnfR (← inferType d)
          if let some finInst ← isNullaryFiniteInductive dTy then
            let branchFn ← withLocalDeclD `op dTy fun op =>
              mkLambdaFVars #[op, x] { m with discrs := m.discrs.set! idx op }.toExpr
            return some (dTy, finInst, ← mkLambdaFVars #[x] d, branchFn)
          if dTy.isAppOfArity ``Prod 2 then
            if let some finInst ← isNullaryFiniteInductive (dTy.getArg! 0) then
              let d2 ← mkAppM ``Prod.snd #[d]
              let branchFn ← withLocalDeclD `op (dTy.getArg! 0) fun op => do
                let pair ← mkAppM ``Prod.mk #[op, d2]
                mkLambdaFVars #[op, x] { m with discrs := m.discrs.set! idx pair }.toExpr
              return some (dTy.getArg! 0, finInst,
                ← mkLambdaFVars #[x] (← mkAppM ``Prod.fst #[d]), branchFn)
        return none
      | throwError "no finite inductive match"
    let tagEnc ← mkFreshExprMVar (← mkAppM ``Function.Embedding #[opTy, listBoolTy])
    let htag ← mkFreshExprMVar
      (← mkAppOptM ``ComputableInPolyTime #[dom, opTy, tagFn, encIn, tagEnc])
    recSolve htag.mvarId!
    let hbranch ← mkFreshExprMVar (← withLocalDeclD `op opTy fun op => do
      mkForallFVars #[op] (mkAppN target.getAppFn
        (args.set! oraclePPTSpec.progIdx (← Core.betaReduce (mkApp branchFn op)))))
    let (opFv, gBody) ← hbranch.mvarId!.intro1
    for sub in ← gBody.cases opFv do
      let gCase ← sub.mvarId.withContext do
        let t ← instantiateMVars (← sub.mvarId.getType)
        replaceTargetIfDefEq sub.mvarId t (← flattenStructMatches (← normNoZeta t))
      recSolve gCase
    let mut tagEnc ← instantiateMVars tagEnc
    if tagEnc.hasExprMVar then
      let enc ← defaultOpEncoding opTy
      unless ← isDefEq tagEnc enc do throwError "finite_cases: undetermined tag encoding"
      tagEnc ← instantiateMVars tagEnc
    if tagEnc.hasExprMVar then throwError "finite_cases: undetermined tag encoding"
    let htag ← instantiateMVars htag
    let hbranch ← instantiateMVars hbranch
    let prf ← instantiateMVars <| ← mkAppOptM ``IsOraclePPTOn.finite_cases
      #[none, none, none, none, none, none, opTy, finInst, tagEnc, tagFn, branchFn, none,
        htag, hbranch]
    if prf.hasExprMVar && !(← instantiateMVars target).hasExprMVar then
      throwError "finite_cases: unassigned metavariable"
    unless ← isDefEq (← inferType prf) target do throwError "finite_cases mismatch"
    goal.assign prf

private partial def mkStructArgMVar (dom ty : Expr) : MetaM Expr := do
  let ty ← whnfR ty
  if ty.isAppOfArity ``Prod 2 || ty.isConstOf ``PUnit then return ← mkTupleArgMVar dom ty
  let env ← getEnv
  if let some structName := ty.getAppFn.constName? then
    if isStructure env structName && !(← isProp ty) then
      let ctor := getStructureCtor env structName
      let ctorApp := mkAppN (mkConst ctor.name ty.getAppFn.constLevels!) ty.getAppArgs
      let ctorTy ← inferType ctorApp
      let fieldTys? : Option (Array Expr) ← forallTelescope ctorTy fun xs _ => do
        let tys ← xs.mapM inferType
        if tys.any fun t => xs.any fun x => t.containsFVar x.fvarId! then return none
        return some tys
      if let some fieldTys := fieldTys? then
        let fieldFns ← fieldTys.mapM (mkStructArgMVar dom)
        return ← withLocalDeclD `x dom fun x =>
          mkLambdaFVars #[x] (mkAppN ctorApp (fieldFns.map (mkApp · x)))
  mkFreshExprMVar (← mkArrow dom ty)

private def matchLocalOracleCert? (dom outTy innerProg : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr)) := do
  let innerProg ← Core.betaReduce (← etaExpand innerProg)
  let (head, headName?) ← lambdaTelescope innerProg fun _ b =>
    do pure (b.getAppFn, ← headConstName? b)
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let dty ← flattenStructMatches (← whnfR (← unfoldOracleWrappers
      (← instantiateMVars decl.type).consumeMData)).consumeMData
    unless dty.isAppOfArity ``IsOraclePPTOn 7 do continue
    let certDom := dty.getAppArgs[1]!
    let certOut := dty.getAppArgs[2]!
    let certEncIn := dty.getAppArgs[4]!
    let certProg ← Core.betaReduce (← etaExpand dty.getAppArgs[6]!)
    let (certHead, certHeadName?) ← lambdaTelescope certProg fun _ b =>
      do pure (b.getAppFn, ← headConstName? b)
    if certHead == head || (headName?.isSome && certHeadName? == headName?) then
      let saved ← saveState
      try
        let arg ← mkStructArgMVar dom certDom
        let composed ← withLocalDeclD `x dom fun x =>
          mkLambdaFVars #[x] (mkApp certProg (mkApp arg x))
        unless ← withReducible (isDefEq (← withReducible (reduce composed)) innerProg) do
          throwError "mismatch"
        unless ← isDefEq certOut outTy do throwError "out mismatch"
        let arg ← instantiateMVars arg
        if arg.hasExprMVar then throwError "arg undetermined"
        return some (certDom, certEncIn, arg, decl.toExpr)
      catch ex =>
        if ex.isInterrupt || ex.isRuntime then throw ex
        saved.restore
  return none

private def resolveInnerOracle (innerOp dom outTy encIn encOut innerFn : Expr)
    (recSolve : MVarId → MetaM Unit) : MetaM (Expr × Expr) := do
  if let some (certDom, source, prepFn, hcert) ← matchLocalOracleCert? dom outTy innerFn then
    return (hcert, ← solveMVar recSolve (← mkAppOptM ``ComputableInPolyTime
      #[dom, certDom, prepFn, encIn, source]))
  let hprog ← solveMVar recSolve (← mkAppOptM ``IsOraclePPTOn
    #[innerOp, dom, outTy, none, encIn, encOut, innerFn])
  return (hprog, ← mkAppOptM ``ComputableInPolyTime.id' #[dom, encIn])

private def applyStatelessSubRule (goal : MVarId) (target : Expr) (ruleName : Name)
    (opEnc handlerFn hprog hprep : Expr) (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let ruleConst ← mkConstWithFreshMVarLevels ruleName
  let (mvars, _, _) ← forallMetaTelescope (← inferType ruleConst)
  let n := mvars.size
  unless n ≥ 7 do throwError "unexpected substitution rule arity"
  unless ← isDefEq mvars[n - 7]! opEnc do throwError "opEnc mismatch"
  unless ← isDefEq mvars[n - 5]! handlerFn do throwError "handler mismatch"
  unless ← isDefEq mvars[n - 3]! hprog do throwError "hprog mismatch"
  unless ← isDefEq mvars[n - 2]! hprep do throwError "hprep mismatch"
  for i in [:n - 1] do
    let mv := mvars[i]!.mvarId!
    if !(← mv.isAssigned) then
      let ty ← instantiateMVars (← mv.getType)
      if (← isClass? ty).isSome then
        if let some inst ← synthInstance? ty then mv.assign inst
  recSolve mvars[n - 1]!.mvarId!
  let prf ← instantiateMVars (mkAppN ruleConst mvars)
  if prf.hasExprMVar && !(← instantiateMVars target).hasExprMVar then
    throwError "stateless sub: unassigned metavariable"
  unless ← isDefEq (← inferType prf) target do throwError "stateless sub mismatch"
  goal.assign prf

/-- Deterministically lower stateless open (`OracleComp.interpret`, `ProbOracleComp.simulate`) or
closed (`ProbOracleComp.run`) oracle substitution by resolving the inner oracle program against
local certificates and instantiating `operationEncoding` concretely. -/
private def tryStatelessSub (goal : MVarId) (spec : PredSpec)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := goal.withContext do
  let target := (← instantiateMVars (← goal.getType)).consumeMData
  unless target.isAppOfArity spec.pred spec.arity do return false
  let args := target.getAppArgs
  let (dom, outTy, encIn, encOut, prog0) :=
    (args[spec.domIdx]!, args[spec.domIdx + 1]!, args[spec.encInIdx]!, args[spec.encOutIdx]!,
      args[spec.progIdx]!)
  tryMeta do
    let some (ruleName, innerOp, handlerFn, innerFn) ← lambdaTelescope
        (← Core.betaReduce (← etaExpand prog0)) fun xs b => do
        unless xs.size == 1 do return none
        let x := xs[0]!
        let b := b.consumeMData
        if spec.pred == ``IsOraclePPTOn && b.isAppOf ``OracleComp.interpret &&
            b.getAppNumArgs ≥ 7 then
          let iArgs := b.getAppArgs
          let sumH := iArgs[5]!.consumeMData
          unless sumH.isAppOf ``OracleComp.sumHandler && sumH.getAppNumArgs ≥ 7 do return none
          let sArgs := sumH.getAppArgs
          let qTy ← whnfR sArgs[1]!
          unless qTy.isAppOfArity ``Prod 2 do return none
          return some (``IsOraclePPTOn.interpret_preprocess_open, qTy.getArg! 0,
            ← mkLambdaFVars #[x] sArgs[6]!, ← mkLambdaFVars #[x] iArgs[6]!)
        if spec.pred == ``IsOraclePPTOn && b.isAppOf ``ProbOracleComp.simulate &&
            b.getAppNumArgs ≥ 7 then
          let sArgs := b.getAppArgs
          let qTy ← whnfR sArgs[0]!
          unless qTy.isAppOfArity ``Prod 2 do return none
          return some (``IsOraclePPTOn.isOraclePPTOn_simulate, qTy.getArg! 0,
            ← mkLambdaFVars #[x] sArgs[5]!, ← mkLambdaFVars #[x] sArgs[6]!)
        if spec.pred == ``IsPPTOn && b.isAppOf ``ProbOracleComp.run && b.getAppNumArgs ≥ 5 then
          let rArgs := b.getAppArgs
          let qTy ← whnfR rArgs[0]!
          unless qTy.isAppOfArity ``Prod 2 do return none
          return some (``IsOraclePPTOn.isPPTOn_run, qTy.getArg! 0,
            ← mkLambdaFVars #[x] rArgs[4]!, ← mkLambdaFVars #[x] rArgs[3]!)
        return none
      | throwError "not stateless substitution"
    let opEnc ← defaultOpEncoding innerOp
    let (hprog, hprep) ← resolveInnerOracle innerOp dom outTy encIn encOut innerFn recSolve
    applyStatelessSubRule goal target ruleName opEnc handlerFn hprog hprep recSolve

/-- Resolve `enc_structure` constructors and projections directly even when their namespace is not
open. -/
private def tryEncStructureRule (goal : MVarId) (target body encOut : Expr)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  let env ← getEnv
  if (body.consumeMData.getAppFn.constName?.map env.isConstructor).getD false then
    if let some encName := encOut.consumeMData.getAppFn.constName? then
      let mkRule := encName.appendAfter "_mk_polyTime"
      if env.contains mkRule then
        if ← tryRuleOn recSolve polyTimeSpec goal mkRule then return true
  let fieldName? : Option Name := match body.consumeMData with
    | .proj structName idx _ =>
      let fields := getStructureFields env structName
      if h : idx < fields.size then some fields[idx] else none
    | e => match e.getAppFn.constName? with
      | some c => if (env.getProjectionFnInfo? c).isSome then
          match c with | .str _ f => some (Name.mkSimple f) | _ => none
        else none
      | none => none
  if let some fieldName := fieldName? then
    let suffix := s!"_{fieldName}_polyTime"
    let collect (e : Expr) (acc : Array Name) : Array Name :=
      e.foldConsts acc fun n acc =>
        if env.contains (n.appendAfter suffix) && !acc.contains n then acc.push n else acc
    let mut encNames := collect target.getAppArgs[3]! #[]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        encNames := collect (← instantiateMVars decl.type) encNames
    for encName in encNames do
      if ← tryRuleOn recSolve polyTimeSpec goal (encName.appendAfter suffix) then return true
  return false

private def polyTimeDispatch : Array (Name × Array Name) := #[
  (``Prod.mk, #[``ComputableInPolyTime.prod]),
  (``DFunLike.coe, #[``ComputableInPolyTime.encoding_comp]),
  (``HAdd.hAdd, #[``ComputableInPolyTime.unary_add', ``ComputableInPolyTime.binary_add']),
  (``HSub.hSub, #[``ComputableInPolyTime.unary_sub', ``ComputableInPolyTime.binary_sub']),
  (``HMul.hMul, #[``ComputableInPolyTime.unary_mul', ``ComputableInPolyTime.binary_mul']),
  (``HDiv.hDiv, #[``ComputableInPolyTime.binary_div']),
  (``HMod.hMod, #[``ComputableInPolyTime.binary_mod']),
  (``BEq.beq, #[``ComputableInPolyTime.beq]),
  (``and, #[``ComputableInPolyTime.bool_and']),
  (``or, #[``ComputableInPolyTime.bool_or']),
  (``List.cons, #[``ComputableInPolyTime.cons', ``ComputableInPolyTime.bitsCons]),
  (``HAppend.hAppend, #[``ComputableInPolyTime.bitsAppend, ``ComputableInPolyTime.listAppend']),
  (``ite, #[``ComputableInPolyTime.ite, ``ComputableInPolyTime.ite_decide]),
  (``Option.elim, #[``ComputableInPolyTime.optionElimWithInput]),
  (``Option.map, #[``ComputableInPolyTime.optionMapWithInput]),
  (``Option.getD, #[``ComputableInPolyTime.optionGetDWithInput]),
  (``Sum.elim, #[``ComputableInPolyTime.sumElimWithInput]),
  (``List.map, #[``ComputableInPolyTime.mapToBitsWithInput, ``ComputableInPolyTime.mapWithInput])]

private def provePolyTimeGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let some (goal, target) ← peelAndRefresh goal polyTimeSpec recSolve | return
  let prog ← Core.betaReduce (← etaExpand target.getAppArgs[2]!)
  let encOut := (← whnfR (← instantiateMVars target.getAppArgs[4]!)).consumeMData
  let body ← lambdaTelescope prog fun _ b => pure b.consumeMData
  if ← tryLocalCall goal polyTimeSpec recSolve unfoldOracleWrappers (checkOut := true) then return
  if ← tryOraclePPTRules goal polyTimeSpec recSolve then return
  if body.isAppOf ``not then
    if ← tryMeta do
        applyCertWithArg goal (mkConst ``ComputableInPolyTime.bool_not)
          polyTimeSpec recSolve unfoldOracleWrappers (checkOut := true)
    then return
  if body.isAppOf ``xor then
    if ← tryMeta do
        applyCertWithArg goal (mkConst ``ComputableInPolyTime.bool_xor)
          polyTimeSpec recSolve unfoldOracleWrappers (checkOut := true)
    then return
  if body.isAppOf ``Decoder.decode && body.getAppNumArgs ≥ 3 then
    if ← tryMeta do
        applyCertWithArg goal (← mkAppM ``Decoder.computableInPolyTime #[body.getAppArgs[2]!])
          polyTimeSpec recSolve unfoldOracleWrappers (checkOut := true)
    then return
  if ← tryEncStructureRule goal target body encOut recSolve then return
  let tbl := oraclePptExt.getState (← getEnv)
  let hasOracleRule := (prog.find? fun
    | .const n _ => tbl.byHead.contains (``ComputableInPolyTime, n)
    | _ => false).isSome
  if body.isAppOf ``Option.some then
    if ← tryApplyOrPreprocess goal (mkConstWithFreshMVarLevels ``ComputableInPolyTime.optionSome)
        polyTimeSpec recSolve (solveSubgoals recSolve) unfoldOracleWrappers
        (checkOut := true) then return
  if !hasOracleRule then
    if ← tryRealizePPT goal then return
  for (h, rs) in polyTimeDispatch do
    if body.isAppOf h then if ← tryRulesOn recSolve polyTimeSpec goal rs then return
  if ← tryFunPropHead goal polyTimeSpec recSolve (solveSubgoals recSolve) unfoldOracleWrappers
      (checkOut := true) then return
  if ← tryRealizePPT goal then return
  recordFailOn hint target
  throwError "realize_oracle_ppt: cannot certify{indentExpr target}"

private def provePPTGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let some (goal, target) ← peelAndRefresh goal pptSpec recSolve | return
  if ← tryLocalCall goal pptSpec recSolve unfoldOracleWrappers (checkOut := true) then return
  if ← tryOraclePPTRules goal pptSpec recSolve then return
  let body ← lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[4]!))
    fun _ b => pure b.consumeMData
  let tryRules := tryRulesOn recSolve pptSpec goal
  if body.isAppOf ``ProbOracleComp.run then
    if ← tryStatelessSub goal pptSpec recSolve then return
  for (h, rs) in #[
      (``Pure.pure, #[``ComputableInPolyTime.isPPTOn]),
      (``ite, #[``IsPPTOn.cond, ``IsPPTOn.ite]),
      (``Option.elim, #[``IsPPTOn.optionElim]),
      (``Sum.elim, #[``Cslib.Tactic.RealizePPT.Internal.pptSumElim]),
      (``OracleComp.replicate, #[``IsPPTOn.replicate]),
      (``Bind.bind, #[``IsPPTOn.bind_with]),
      (``Functor.map, #[``IsPPTOn.map_with])] do
    if body.isAppOf h then if ← tryRules rs then return
  if ← tryFunPropHead goal pptSpec recSolve (solveSubgoals recSolve) unfoldOracleWrappers
      (checkOut := true) then return
  if ← tryRealizePPT goal then return
  recordFailOn hint target
  throwError "realize_oracle_ppt: cannot certify{indentExpr target}"

private def proveOraclePPTGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let some (goal, target) ← peelAndRefresh goal oraclePPTSpec recSolve (allowShare := true) | return
  if ← tryLocalCall goal oraclePPTSpec recSolve unfoldOracleWrappers (checkOut := true) then return
  if ← tryOraclePPTRules goal oraclePPTSpec recSolve then return
  let body ← lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[6]!))
    fun _ b => pure b.consumeMData
  let tryRules := tryRulesOn recSolve oraclePPTSpec goal
  if body.isAppOfArity ``Functor.map 6 &&
      body.getAppArgs[5]!.consumeMData.isAppOf ``ProbOracleComp.query &&
      body.getAppArgs[4]!.consumeMData.isAppOf ``List.take then
    if ← tryRules #[``IsOraclePPTOn.query_take, ``IsOraclePPTOn.query_take_with] then return
  if body.isAppOf ``OracleComp.interpret || body.isAppOf ``ProbOracleComp.simulate then
    if ← tryStatelessSub goal oraclePPTSpec recSolve then return
  if body.isAppOf ``OracleComp.replicate then
    let encOut := (← whnfR (← instantiateMVars target.getAppArgs[5]!)).consumeMData
    let rules := if encOut.isConstOf ``encBits then
      #[``IsOraclePPTOn.replicate_bool, ``IsOraclePPTOn.replicate]
      else #[``IsOraclePPTOn.replicate, ``IsOraclePPTOn.replicate_bool]
    if ← tryRules rules then return
  for (h, rs) in #[
      (``List.mapM, #[``IsOraclePPTOn.mapM_query_take, ``IsOraclePPTOn.mapMWith]),
      (``Pure.pure, #[``ComputableInPolyTime.isOraclePPTOn]),
      (``ProbOracleComp.sample, #[``IsPPTOn.isOraclePPTOn]),
      (``ite, #[``IsOraclePPTOn.cond, ``IsOraclePPTOn.ite]),
      (``Option.elim, #[``IsOraclePPTOn.optionElim]),
      (``Bind.bind, #[``IsOraclePPTOn.bind_with]),
      (``Functor.map, #[``IsOraclePPTOn.map_with])] do
    if body.isAppOf h then if ← tryRules rs then return
  if ← tryFiniteCases goal recSolve then return
  if ← tryFunPropHead goal oraclePPTSpec recSolve (solveSubgoals recSolve) unfoldOracleWrappers
      (checkOut := true) then return
  if ← tryRealizePPT goal then return
  recordFailOn hint target
  throwError "realize_oracle_ppt: cannot certify{indentExpr target}"

private partial def proveGoal (depth : Nat) (hint : IO.Ref (Option String))
    (goal : MVarId) : MetaM Unit :=
  goal.withContext do
    if depth == 0 then throwError "realize_oracle_ppt: recursion depth exceeded"
    let target := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
    let goal ← replaceTargetIfDefEq goal target
      (← flattenStructMatches (← unfoldOracleWrappers target))
    goal.withContext do
      let target0 := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
      let target := (← whnfR target0).consumeMData
      let goal ← replaceTargetIfDefEq goal target0 target
      let recSolve (sg : MVarId) : MetaM Unit := proveGoal (depth - 1) hint sg
      if target.isAppOfArity ``IsOraclePPTOn 7 then proveOraclePPTGoal goal hint recSolve; return
      if target.isAppOfArity ``IsPPTOn 5 then provePPTGoal goal hint recSolve; return
      if target.isAppOfArity ``ComputableInPolyTime 5 then
        provePolyTimeGoal goal hint recSolve; return
      recordFailOn hint target
      throwError "realize_oracle_ppt: unsupported goal{indentExpr target}"

/-- Syntax-directed oracle-PPT certificate lowering tactic.
Automates `IsOraclePPT`, `IsOraclePPTOn`, `IsPPT`, `IsPPTOn`, and `ComputableInPolyTime` goals
across stateless open/closed oracle substitution (`OracleComp.interpret`, `ProbOracleComp.simulate`,
`ProbOracleComp.run`), finite-inductive multi-channel handlers (`IsOraclePPTOn.finite_cases`),
bounded oracle loops (`OracleComp.replicate`, `List.mapM`), framed `enc_structure`/`dec_structure`
records, and custom `@[oracle_ppt]` lemmas, delegating pure and closed PPT subgoals to
`realize_ppt`. -/
syntax (name := realizeOraclePptTactic) "realize_oracle_ppt" (" [" ident,* "]")? : tactic

/-- Elaborator for `realize_oracle_ppt`. -/
@[tactic realizeOraclePptTactic]
def evalRealizeOraclePPT : Tactic := fun stx => do
  let hints := match stx with
    | `(tactic| realize_oracle_ppt [$hints,*]) => hints.getElems
    | _ => #[]
  prepareAndNormalizeGoal hints unfoldOracleWrappers
  Cslib.Tactic.withEncodingGuard do
    liftMetaTactic fun goal => do
      let hint ← IO.mkRef (none : Option String)
      try
        proveGoal 64 hint goal
        if (← instantiateMVars (mkMVar goal)).hasExprMVar then
          throwError "realize_oracle_ppt: proof contains unassigned metavariables"
        return []
      catch ex =>
        if let some msg ← hint.get then
          throwError "{ex.toMessageData}\nfirst failing subgoal:\n{msg}"
        throw ex

end Cslib.Tactic.RealizeOraclePPT
