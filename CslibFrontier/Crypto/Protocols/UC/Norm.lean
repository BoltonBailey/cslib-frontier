/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Composition
public import CslibFrontier.Crypto.Protocols.UC.Machine.Combinators
public import CslibFrontier.Crypto.Protocols.UC.Norm.Init
public import CslibFrontier.Languages.Probabilistic.Norm
public meta import Lean.Elab.Tactic.Simp

/-!
# Stepping and monad normalization for UC interactive machines

Tags `[uc_norm]` and provides `uc_norm` (and `uc_norm!`). Because `simp only [uc_norm, pmf_norm]`
uses reducible transparency, it cannot unify concrete state types such as `F.State` with
`(corruptRouter C (F.toProtocol κ C)).State` (`def`s). `uc_norm` runs `Simp.main` over `uc_norm` +
`pmf_norm` under `.default` transparency guarded by precompiled `Pat` skeletons (blocking `.default`
unfolding of `Functor.map`, `PMF.map`, opaque `def`s, `let`-bindings, non-matching monads, and
transition handlers), and closes definitional equalities without assigning outer metavariables or
reducing powers/shifts. The opt-in variant `uc_norm! [d₁, …]` additionally compiles user-supplied
equation/iff rules into `Pat`-guarded `.default`-transparency rules so `erw` chains on `def`-wrapped
machine state types collapse directly without changing existing `uc_norm [d₁, …]` callers.
-/

public section

/-- An external query written as `OracleComp.query (.inr q)` steps via `M.handle q`. -/
@[uc_norm]
theorem Cslib.Crypto.Protocols.UC.runFrom_query_inr {ιI ιE : Type} {I : ιI → Type} {E : ιE → Type}
    (M : Cslib.Crypto.Protocols.UC.Machine I E) (q : ιE) (s : M.State) :
    M.runFrom (Cslib.OracleComp.query (spec := Cslib.probOracleSpec E) (Sum.inr q)) s =
      (M.handle q).run s :=
  Cslib.Crypto.Protocols.UC.Machine.runFrom_query M q s

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Machine Cslib.ProbOracleComp in
attribute [uc_norm 1100]
  runFrom_sample_bind runFrom_liftRightProgram_sample_bind closeEval_runFrom_bind
  closeEval_runFrom_sample_bind closeEval_runFrom_query_bind closeEval_runFrom_liftRightProgram_bind
  closeEval_runFrom_liftRightProgram_sample_bind eval_run_sample_bind
  closeEval_runFrom_liftNet_sample_bind closeEval_runFrom_liftParty_sample_bind

open Cslib.Crypto.Protocols.UC Cslib.Crypto.Protocols.UC.Machine Cslib.ProbOracleComp in
attribute [uc_norm]
  runFrom_pure runFrom_bind runFrom_map runFrom_query runFrom_sample
  closeProgram_pure closeProgram_bind closeProgram_map closeProgram_sample closeEval_pure
  closeEval_bind closeEval_map closeEval_sample liftRightProgram_pure liftRightProgram_bind
  liftRightProgram_map liftRightProgram_query liftRightProgram_sample liftParty_pure liftParty_bind
  liftParty_map liftParty_query liftParty_sample sample_pure sample_bind sample_map StateT.run_pure
  StateT.run_bind StateT.run_map StateT.run_lift pure_bind bind_pure bind_assoc bind_map_left
  map_pure map_bind Functor.map_map id_map id_map' Prod.map_apply Prod.map_fst Prod.map_snd id_eq

end

public meta section

namespace Cslib.Crypto.Protocols.UC.Norm

open Lean Meta Elab Tactic Parser.Tactic

/-- Precompiled structural LHS skeleton checked before allocating metavariables or running
`.default` `isDefEq`. -/
private inductive Pat where
  | any
  | prodAnyVar
  | const (nm : Name)
  | impDisjoint (nm : Name)
  | app (nm : Name) (arity : Nat) (args : Array (Nat × Pat))
  | lamBVar (idx : Nat)
  | lam (body : Pat)
  | other (e : Expr)

private inductive RuleSource where
  | decl (name : Name) (levelParams : List Name) (type : Expr)
  | user (thm : SimpTheorem)

private structure CompiledRule where
  source : RuleSource
  pat : Pat

private def withNoZeta {α : Type} (t : TransparencyMode) (act : MetaM α) : MetaM α :=
  withConfig (fun c => { c with transparency := t, zeta := false, zetaDelta := false }) act

private partial def compilePat (params : Array Expr) (pat : Expr)
    (isUser : Bool := false) (isTop : Bool := true) :
    MetaM Pat := do
  let mut pat := pat.consumeMData.eta
  if params.any (· == pat) then return .any
  if let .bvar idx := pat then return .lamBVar idx
  if isUser && !isTop && !pat.hasLooseBVars then
    if let some pnm := pat.getAppFn.consumeMData.constName? then
      if ← isReducible pnm then
        pat := (← withNoZeta .reducible (whnf pat)).consumeMData.eta
        if params.any (· == pat) then return .any
        if let .bvar idx := pat then return .lamBVar idx
  if pat.isApp then
    let pfn := pat.getAppFn.consumeMData
    if params.any (· == pfn) then return .any
    let some pnm := pfn.constName? | return if isUser then .any else .other pat
    let pargs := pat.getAppArgs
    if pnm == ``Prod.mk && pargs.size == 4 &&
        params.any (· == pargs[2]!.consumeMData.eta) &&
        params.any (· == pargs[3]!.consumeMData.eta) then
      return .prodAnyVar
    let info ← getFunInfoNArgs pfn pargs.size
    let env ← getEnv
    let mut checks : Array (Nat × Pat) := #[]
    for i in [:pargs.size] do
      let bi := if h : i < info.paramInfo.size then info.paramInfo[i].binderInfo else .default
      if bi.isExplicit then
        let sub ← compilePat params pargs[i]! isUser (isTop := false)
        if !(sub matches .any) then checks := checks.push (i, sub)
      else if !bi.isInstImplicit then
        if let some cnm := pargs[i]!.consumeMData.constName? then
          if cnm == ``PMF || (env.find? cnm matches some (.inductInfo _)) then
            checks := checks.push (i, .impDisjoint cnm)
    return .app pnm pargs.size checks
  if let some pnm := pat.constName? then return .const pnm
  if let .lam _ _ pb _ := pat then
    let pb := pb.consumeMData
    if params.any (· == pb) || params.any (· == pb.getAppFn.consumeMData) then return .any
    return .lam (← compilePat params pb isUser (isTop := false))
  return if isUser then .any else .other pat

/-- Collect and precompile `(priority, declName)` post-rules from `uc_norm` and `pmf_norm`, indexed
by LHS head constant in descending priority order. -/
private def getRuleTable : MetaM (Std.HashMap Name (Array CompiledRule)) := do
  let env ← getEnv
  let mut entries : Array (Nat × Name × ConstantInfo) := #[]
  let mut seen : Std.HashSet Name := {}
  for attr in #[`uc_norm, `pmf_norm] do
    let some ext ← getSimpExtension? attr | continue
    let st ← ext.getTheorems
    for thm in st.post.values do
      if let .decl nm true false := thm.origin then
        if !st.erased.contains thm.origin && !seen.contains nm then
          if let some info := env.find? nm then
            seen := seen.insert nm
            entries := entries.push (thm.priority, nm, info)
  let mut m : Std.HashMap Name (Array CompiledRule) := {}
  for (_, nm, info) in entries.qsort fun a b => a.1 > b.1 do
    let ty := info.type
    let rule? ← forallTelescopeReducing ty fun xs body => do
      let some (_, lhs, _) := body.eq? | return none
      let some hd := lhs.getAppFn.consumeMData.constName? | return none
      let pat ← compilePat xs lhs
      return some (hd, { source := .decl nm info.levelParams ty, pat })
    if let some (hd, rule) := rule? then
      m := m.insert hd ((m.getD hd #[]).push rule)
  return m

/-- Compile user-supplied equation and iff lemmas from `uc_norm! [d₁, …]` into `Pat`-guarded
`.default`-transparency rules, skipping unfold equations (handled by `Simp.main`), permutations,
and propositional `= True`/`= False` rewrites. -/
private def compileUserRules (us : MkSimpContextResult) :
    MetaM (Std.HashMap Name (Array CompiledRule)) := do
  let mut unfoldEqns : Std.HashSet Name := {}
  for st in us.ctx.simpTheorems do
    unfoldEqns := st.toUnfoldThms.foldl (fun acc _ eqns => eqns.foldl (·.insert ·) acc) unfoldEqns
  let mut entries : Array (Nat × SimpTheorem) := #[]
  for st in us.ctx.simpTheorems do
    for tree in #[st.pre, st.post] do
      for thm in tree.values do
        if thm.perm || st.erased.contains thm.origin then continue
        let skipDecl := match thm.origin with
          | .decl nm _ _ => nm == ``eq_self || nm == ``iff_self || unfoldEqns.contains nm
          | _ => false
        if skipDecl then continue
        entries := entries.push (thm.priority, thm)
  let mut m : Std.HashMap Name (Array CompiledRule) := {}
  for (_, thm) in entries.qsort fun a b => a.1 > b.1 do
    let rule? ← withNewMCtxDepth do
      let val ← thm.getValue
      let ty ← inferType val
      forallTelescopeReducing ty fun xs body => do
        let some (_, lhs, rhs) := body.eq? | return none
        if rhs == mkConst ``True || rhs == mkConst ``False then return none
        let some hd := lhs.getAppFn.consumeMData.constName? | return none
        if hd == ``DFunLike.coe || us.ctx.simpTheorems.any (·.isDeclToUnfold hd) then return none
        let pat ← compilePat xs lhs (isUser := true)
        return some (hd, { source := .user thm, pat })
    if let some (hd, rule) := rule? then
      m := m.insert hd ((m.getD hd #[]).push rule)
  return m

private def mergeRuleTables (high low : Std.HashMap Name (Array CompiledRule)) :
    Std.HashMap Name (Array CompiledRule) :=
  high.fold (fun acc hd rs => acc.insert hd (rs ++ acc.getD hd #[])) low

private def isBuiltinNatOp (nm : Name) : Bool :=
  nm == ``Nat.succ || nm == ``Nat.add || nm == ``Nat.sub || nm == ``Nat.mul ||
    nm == ``Nat.div || nm == ``Nat.mod || nm == ``Nat.pow || nm == ``Nat.gcd ||
    nm == ``Nat.beq || nm == ``Nat.ble || nm == ``Nat.land || nm == ``Nat.lor ||
    nm == ``Nat.xor || nm == ``Nat.shiftLeft || nm == ``Nat.shiftRight

private def canWhnfRedConst (env : Lean.Environment) (nm : Name) : MetaM Bool := do
  if isBuiltinNatOp nm then return true
  match env.find? nm with
  | some (.defnInfo _) =>
    return (← isReducible nm) || env.isProjectionFn nm || isAuxRecursor env nm ||
      isMatcherCore env nm
  | some (.recInfo _) | some (.quotInfo _) => return true
  | _ => return false

private def canWhnfRedFVar (id : FVarId) : MetaM Bool := do
  let some decl := (← getLCtx).find? id | return false
  match decl with
  | .ldecl (nondep := false) .. =>
    return decl.isImplementationDetail || (← read).zetaDeltaSet.contains id
  | _ => return false

private def canWhnfRed (env : Lean.Environment) (e : Expr) : MetaM Bool := do
  if (← read).customCanUnfoldPredicate?.isSome ||
      !((← getConfig).canUnfoldPredicateConfig matches .default) then
    return true
  let e := e.consumeMData
  match e with
  | .bvar _ | .sort _ | .lit _ | .forallE _ _ _ _ | .lam _ _ _ _ => return false
  | .fvar id => canWhnfRedFVar id
  | .letE _ _ _ b _ => return !b.hasLooseBVars
  | .proj _ _ _ | .mvar _ => return true
  | _ =>
    match e.getAppFn.consumeMData with
    | .const nm _ => canWhnfRedConst env nm
    | .fvar id => canWhnfRedFVar id
    | .lam _ _ _ _ | .letE _ _ _ _ _ | .proj _ _ _ | .mvar _ | .app .. => return true
    | _ => return false

private def whnfRedNoZeta (e : Expr) : MetaM Expr := do
  if ← canWhnfRed (← getEnv) e then withNoZeta .reducible (whnf e) else return e.consumeMData

/-- Check whether `e'` (already reduced under `.reducible` non-zeta `whnf`) is provably disjoint
from implicit constant `pnm` (`PMF` or an inductive type). Non-reducible user `def`s always pass
through (`true`) so `.default` `isDefEq` retains full completeness. -/
private def matchImpDisjoint (pnm : Name) (e : Expr) : MetaM Bool := do
  if e.constName? == some pnm then return true
  let e' := (← whnfRedNoZeta e).consumeMData
  if e'.eta.constName? == some pnm then return true
  let env ← getEnv
  if pnm == ``PMF then
    let isDisjointFromPMF (t : Expr) : Bool :=
      match t.getAppFn.consumeMData with
      | .const enm _ =>
        enm == ``StateT || enm == ``ReaderT ||
          (enm != ``Subtype && (env.find? enm matches some (.inductInfo _)))
      | .forallE .. | .sort .. | .lit .. => true
      | _ => false
    if isDisjointFromPMF e' then return false
    if let .lam ln ld eb _ := e' then
      let bodyDisjoint ← withLocalDeclD ln ld fun fv =>
        return isDisjointFromPMF (← whnfRedNoZeta (eb.instantiate1 fv))
      if bodyDisjoint then return false
    return true
  else
    match e'.eta.getAppFn.consumeMData with
    | .const enm _ =>
      if enm != pnm && (env.find? enm matches some (.inductInfo _)) then return false
      if enm == ``PMF && pnm != ``Subtype then return false
      if enm == ``StateT || enm == ``ReaderT then return false
      return true
    | .forallE .. | .sort .. | .lit .. => return false
    | _ => return true

/-- Check precompiled `Pat` against `e` up to reducible non-zeta unfolding; blocks `.default`
unfolding of `Functor.map`, `PMF.map`, opaque `def`s, `let`-bound programs, and provably disjoint
monads such as `StateT`/`ProbOracleComp` against `PMF`. -/
private partial def matchPat (bvars : Array Expr) (pat : Pat) (e : Expr) : MetaM Bool := do
  let e := e.consumeMData.eta
  match pat with
  | .any => return true
  | .prodAnyVar =>
    if let some id := e.fvarId? then
      if (((← getLCtx).find? id).bind LocalDecl.value?).isNone then return true
    let e' ←
      if e.isApp && e.getAppFn.consumeMData.constName? == some ``Prod.mk then pure e
      else whnfRedNoZeta e
    return e'.isApp && e'.getAppFn.consumeMData.constName? == some ``Prod.mk &&
      e'.getAppNumArgs == 4
  | .const pnm =>
    if e.constName? == some pnm then return true
    return (← whnfRedNoZeta e).constName? == some pnm
  | .impDisjoint pnm => matchImpDisjoint pnm e
  | .app pnm arity checks =>
    let e' ←
      if e.isApp && e.getAppFn.consumeMData.constName? == some pnm then pure e
      else whnfRedNoZeta e
    if !e'.isApp || e'.getAppFn.consumeMData.constName? != some pnm then return false
    let eargs := e'.getAppArgs
    if eargs.size != arity then return false
    for (i, sub) in checks do
      if !(← matchPat bvars sub eargs[i]!) then return false
    return true
  | .lamBVar idx =>
    let some target := bvars[bvars.size - 1 - idx]? | return false
    if e == target then return true
    withNoZeta .reducible <| withNewMCtxDepth <| isDefEq target e
  | .lam body =>
    match ← (if e.isLambda then pure e else whnfRedNoZeta e) with
    | .lam en ed eb _ =>
      if body matches .lamBVar 0 then
        if eb.consumeMData.eta == .bvar 0 then return true
        return ← withLocalDeclD en ed fun fv =>
          withNoZeta .reducible <| withNewMCtxDepth <| isDefEq fv (eb.instantiate1 fv)
      withLocalDeclD en ed fun fv => matchPat (bvars.push fv) body (eb.instantiate1 fv)
    | _ => return false
  | .other pe => return pe == e

/-- Definitional equality check that peels matching `PMF.bind`/`PMF.map`/`PMF.pure` heads and
lambdas structurally so failed reflexivity probes do not unfold `PMF` operations into `tsum`. -/
private partial def isDefEqNoUnfoldPMF (l r : Expr) : MetaM Bool := do
  let (l, r) := (l.consumeMData, r.consumeMData)
  if l == r then return true
  if l.isApp && r.isApp then
    let (lfn, rfn) := (l.getAppFn.consumeMData, r.getAppFn.consumeMData)
    if let (some lnm, some rnm) := (lfn.constName?, rfn.constName?) then
      if lnm == rnm && (lnm == ``PMF.bind || lnm == ``PMF.map || lnm == ``PMF.pure) then
        let (largs, rargs) := (l.getAppArgs, r.getAppArgs)
        if largs.size == rargs.size then
          if !(← isDefEq lfn rfn) then return false
          for i in [:largs.size] do
            if !(← isDefEqNoUnfoldPMF largs[i]! rargs[i]!) then return false
          return true
  if let (.lam ln ld lb _, .lam _ rd rb _) := (l, r) then
    if !(← isDefEq ld rd) then return false
    return ← withLocalDeclD ln ld fun fv =>
      isDefEqNoUnfoldPMF (lb.instantiate1 fv) (rb.instantiate1 fv)
  isDefEq l r

private def tryRewriteDefault (rule : CompiledRule) (e : Expr)
    (usedUser? : Option (IO.Ref Bool) := none) : MetaM (Option Simp.Result) := do
  if !(← matchPat #[] rule.pat e) then return none
  withNewMCtxDepth do
    let (mvars, body, mkPf) :
        Array Expr × Expr × (Array Expr → MetaM (Option Expr)) ← match rule.source with
      | .decl nm lparams ty =>
        let us ← lparams.mapM fun _ => mkFreshLevelMVar
        let (mvars, _, body) ← forallMetaTelescopeReducing (ty.instantiateLevelParams lparams us)
        pure (mvars, body, fun args => do
          let us' ← us.mapM instantiateLevelMVars
          if us'.any Level.hasMVar then return none
          return some (mkAppN (mkConst nm us') args))
      | .user thm =>
        let val ← thm.getValue
        let ty ← inferType val
        let (mvars, _, body) ← forallMetaTelescopeReducing ty
        pure (mvars, body, fun args => do
          let val' ← instantiateMVars val
          if val'.hasLevelMVar then return none
          return some (mkAppN val' args).headBeta)
    let some (_, lhs, rhs) := body.eq? | return none
    if !(← withNoZeta .default <| isDefEq lhs e) then return none
    let isUser := rule.source matches .user _
    for mv in mvars do
      let id := mv.mvarId!
      if !(← id.isAssigned) then
        let ty ← instantiateMVars (← id.getType)
        if (← isClass? ty).isSome then
          if let some inst ← synthInstance? ty then id.assign inst
        else if isUser then
          if ← isProp ty then
            for ldecl in ← getLCtx do
              if !ldecl.isImplementationDetail then
                let ltype ← instantiateMVars ldecl.type
                if ← withNoZeta .default <| isDefEq ltype ty then
                  id.assign ldecl.toExpr
                  break
    if ← mvars.anyM fun mv => return !(← mv.mvarId!.isAssigned) then return none
    let args ← mvars.mapM instantiateMVars
    let some pf ← mkPf args | return none
    let rhs' ← instantiateMVars rhs
    let pf' ← instantiateMVars pf
    if rhs' == e || pf'.hasMVar || rhs'.hasMVar then return none
    if isUser then
      if let some ref := usedUser? then ref.set true
    return some { expr := rhs', proof? := some pf' }

private def ucStep (rules : Std.HashMap Name (Array CompiledRule))
    (usedUser? : Option (IO.Ref Bool) := none) (e : Expr) :
    SimpM Simp.Step := do
  let fn := e.getAppFn.consumeMData
  let some nm := fn.constName? | return .continue
  let mut cands := rules.getD nm #[]
  if cands.isEmpty then
    if ← canWhnfRedConst (← getEnv) nm then
      let e' ← withNoZeta .reducible (whnf e)
      if e' != e then
        if let some nm' := e'.getAppFn.consumeMData.constName? then
          cands := rules.getD nm' #[]
  for rule in cands do
    if let some r ← tryRewriteDefault rule e usedUser? then return .visit r
  return .continue

private def applyPassResult (g : MVarId) (fv? : Option FVarId) (e : Expr) (res : Simp.Result) :
    TacticM Bool := do
  if res.expr == e then return false
  match fv? with
  | none =>
    if res.expr.isTrue then
      match res.proof? with
      | some proof => g.assign (← mkOfEqTrue proof)
      | none => g.assign (mkConst ``True.intro)
      replaceMainGoal []
    else
      replaceMainGoal [← applySimpResultToTarget g e res]
  | some fv =>
    replaceMainGoal <|
      (← applySimpResultToLocalDecl g fv res (mayCloseGoal := true)).elim [] fun (_, g') => [g']
  return true

private def runPass (rmap : Std.HashMap Name (Array CompiledRule)) (h? : Option Ident)
    (usedUser? : Option (IO.Ref Bool) := none) : TacticM Bool :=
  withMainContext do
    let g ← getMainGoal
    let ctx ← Simp.mkContext (config := { Simp.neutralConfig with beta := true, dsimp := true })
    let fv? ← h?.mapM getFVarId
    let e ← instantiateMVars (← fv?.elim g.getType fun fv => LocalDecl.type <$> fv.getDecl)
    let (res, _) ← Simp.main e ctx (methods := { post := ucStep rmap usedUser? })
    applyPassResult g fv? e res

/-- Run a speculative `TacticM Bool` probe, returning `some true` on progress, `some false` on a
clean no-op, and `none` on logged errors or non-interrupt runtime exceptions (`maxRecDepth` /
`maxHeartbeats`), restoring state and `Core.State.messages` unless `some true`. -/
private def runCleanProbe (act : TacticM Bool) : TacticM (Option Bool) := do
  let (st, savedMsgs) := (← saveState, ← Core.getMessageLog)
  Core.resetMessageLog
  let res ← tryCatchRuntimeEx (some <$> (withoutRecover <| Term.withoutErrToSorry act)) fun e => do
    if e.isInterrupt then throw e
    return none
  let msgs ← Core.getMessageLog
  match res with
  | some true =>
    if msgs.hasErrors then restoreState st; Core.setMessageLog savedMsgs; return none
    Core.setMessageLog (savedMsgs ++ msgs); return some true
  | some false =>
    restoreState st; Core.setMessageLog savedMsgs
    return if msgs.hasErrors then none else some false
  | none =>
    restoreState st; Core.setMessageLog savedMsgs; return none

private def ucStepOnHeads (rules : Std.HashMap Name (Array CompiledRule))
    (heads : Std.HashSet Name) (anyUC : IO.Ref Bool) (e : Expr) : SimpM Simp.Step := do
  let some nm := e.getAppFn.consumeMData.constName? | return .continue
  if !heads.contains nm then return .continue
  for rule in rules.getD nm #[] do
    if let some r ← tryRewriteDefault rule e then
      anyUC.set true
      return .visit r
  return .continue

/-- Single-pass `Simp.main` combining user `[d₁, …]` simplification with `ucStep` (including
`.default`-transparency user rules) so unchanged subterms reuse `Simp.Cache` instead of
re-traversing across alternating passes. When `preNormalized` is true, user `pre`/`post` passes
are skipped until `ucStep` performs its first rewrite. -/
private def runFusedPass (rmap userMap : Std.HashMap Name (Array CompiledRule))
    (us : MkSimpContextResult) (h? : Option Ident) (preNormalized trackUser : Bool)
    (usedUser : IO.Ref Bool) : TacticM (Option Bool) :=
  runCleanProbe <| withMainContext do
    let g ← getMainGoal
    let fv? ← h?.mapM getFVarId
    let e ← instantiateMVars (← fv?.elim g.getType fun fv => LocalDecl.type <$> fv.getDecl)
    let mergedMap := mergeRuleTables userMap rmap
    let mut unfoldHeads : Std.HashSet Name := {}
    for st in us.ctx.simpTheorems do
      for (nm, _) in rmap do
        if st.isDeclToUnfold nm then unfoldHeads := unfoldHeads.insert nm
    let anyUC ← IO.mkRef (!preNormalized)
    let ucTracked : Simp.Simproc := fun t => do
      let st ← ucStep mergedMap (some usedUser) t
      if !(st matches .continue none) then anyUC.set true
      return st
    let (res, stats) ← us.dischargeWrapper.with fun d? => do
      let base := match d? with
        | some d => Simp.mkMethods us.simprocs d false
        | none => Simp.mkDefaultMethodsCore us.simprocs
      let mark (f : Simp.Simproc) : Simp.Simproc := fun t => do
        let st ← f t
        if !(st matches .continue none) then usedUser.set true
        return st
      let basePre : Simp.Simproc :=
        if !trackUser then base.pre
        else Simp.rewritePre >> Simp.simpMatch >> mark (Simp.userPreSimprocs us.simprocs) >>
          Simp.simpUsingDecide
      let basePost : Simp.Simproc :=
        if !trackUser then base.post
        else Simp.rewritePost >> mark (Simp.userPostSimprocs us.simprocs) >>
          Simp.simpGround >> Simp.simpArith >> Simp.simpUsingDecide
      let pre : Simp.Simproc :=
        let gPre :=
          if !preNormalized then basePre
          else fun t => do if !(← anyUC.get) then return .continue else basePre t
        if unfoldHeads.isEmpty then gPre else ucStepOnHeads rmap unfoldHeads anyUC >> gPre
      let post : Simp.Simproc :=
        if !preNormalized then basePost >> ucStep mergedMap (some usedUser)
        else
          let fusedPost := basePost >> ucTracked
          fun t => do if !(← anyUC.get) then ucTracked t else fusedPost t
      Simp.main e us.ctx (methods := { base with pre, post })
    if trackUser && stats.usedTheorems.map.foldl (fun acc o _ =>
        acc || (o.key != ``eq_self && o.key != ``iff_self)) false then
      usedUser.set true
    applyPassResult g fv? e res

private def tryCloseRefl? (syntacticOnly : Bool := false) : TacticM Bool :=
  withMainContext do
    let g ← getMainGoal
    let some (_, lhs, rhs) := (← instantiateMVars (← g.getType)).consumeMData.eq? | return false
    if lhs == rhs then g.assign (← mkEqRefl lhs); replaceMainGoal []; return true
    if syntacticOnly then return false
    return (← runCleanProbe do
      let h0 ← IO.getNumHeartbeats
      let ok ← withOptions (fun o =>
          exponentiation.threshold.set
            (shiftLeft.threshold.set o (min 64 (shiftLeft.threshold.get o)))
            (min 8 (exponentiation.threshold.get o))) <|
        withTheReader Core.Context (fun ctx =>
          let rem := if ctx.maxHeartbeats == 0 then 10000000
            else ctx.maxHeartbeats - (h0 - ctx.initHeartbeats)
          { ctx with initHeartbeats := h0, maxHeartbeats := max 1 (min 10000000 (rem / 4)),
                     maxRecDepth := min ctx.maxRecDepth (ctx.currRecDepth + 128) }) <|
        withTransparency .default <| withNewMCtxDepth <| isDefEqNoUnfoldPMF lhs rhs
      if !ok || (← Core.getMessageLog).hasErrors then return false
      Core.resetMessageLog; g.assign (← mkEqRefl lhs); replaceMainGoal []; return true) == some true

private def elabUserSimp? (args? : Option (Syntax.TSepArray `Lean.Parser.Tactic.simpLemma ",")) :
    TacticM (Option (MkSimpContextResult × MessageLog)) := do
  let some args := args? | return none
  let (elems, savedMsgs) := (args.getElems, ← Core.getMessageLog)
  Core.resetMessageLog
  let res ← try withoutRecover <| Term.withoutErrToSorry <|
    mkSimpContext (← `(tactic| simp only [$elems,*])) (eraseLocal := false)
  catch e => Core.setMessageLog (savedMsgs ++ (← Core.getMessageLog)); throw e
  let elabMsgs ← Core.getMessageLog
  if elabMsgs.hasErrors then
    Core.setMessageLog (savedMsgs ++ elabMsgs)
    throwError "uc_norm: failed to elaborate simp arguments"
  Core.setMessageLog savedMsgs; return some (res, elabMsgs)

private def runUserSimpStep (us : MkSimpContextResult) (h? : Option Ident) :
    TacticM (Option Bool) :=
  runCleanProbe <| withMainContext do
    let g ← getMainGoal
    us.dischargeWrapper.with fun d? => match h? with
      | some hid => do
        let fv ← getFVarId hid
        let (r, _) ← simpLocalDecl g fv us.ctx us.simprocs d?
        if let some (fv', g') := r then if g' == g && fv' == fv then return false
        replaceMainGoal (r.elim [] fun (_, g') => [g']); return true
      | none => do
        let (r, _) ← simpTarget g us.ctx us.simprocs d?
        if r == some g then return false else replaceMainGoal r.toList; return true

private def runUcNorm (useDefaultUser : Bool)
    (args : Option (Syntax.TSepArray `Lean.Parser.Tactic.simpLemma ",")) (h : Option Ident) :
    TacticM Unit := Tactic.focus do
  let rmap ← getRuleTable
  let userSimp? ← elabUserSimp? args
  let mut changed := false
  let mut usedUserSimp := false
  match userSimp? with
  | some (us, msgs) =>
    let userRes ← runUserSimpStep us h
    if userRes == some true then
      changed := true; usedUserSimp := true
    if !(← getUnsolvedGoals).isEmpty then
      if h.isNone && changed then
        if ← tryCloseRefl? (syntacticOnly := true) then
          if usedUserSimp then Core.setMessageLog ((← Core.getMessageLog) ++ msgs)
          return
      let usedUser ← IO.mkRef usedUserSimp
      let trackUser := !msgs.toList.isEmpty && !usedUserSimp
      let userMap ←
        if useDefaultUser then withMainContext <| compileUserRules us
        else pure {}
      let mut fusedRes ← runFusedPass rmap userMap us h userRes.isSome trackUser usedUser
      if fusedRes == some false && userRes.isSome && !userMap.isEmpty then
        fusedRes ← runFusedPass rmap userMap us h false trackUser usedUser
      match fusedRes with
      | some true =>
        changed := true
        usedUserSimp := usedUserSimp || (← usedUser.get)
      | some false => pure ()
      | none =>
        let mergedMap := mergeRuleTables userMap rmap
        let mut first := true
        for _ in [:16] do
          if (← getUnsolvedGoals).isEmpty then break
          let mut progress := false
          if !first then
            if (← runUserSimpStep us h) == some true then
              progress := true; usedUserSimp := true
          first := false
          if !(← getUnsolvedGoals).isEmpty then
            if ← runPass mergedMap h (some usedUser) then progress := true
          if !progress then break
          changed := true
          usedUserSimp := usedUserSimp || (← usedUser.get)
          if h.isNone && !(← getUnsolvedGoals).isEmpty then
            if ← tryCloseRefl? (syntacticOnly := true) then break
    if usedUserSimp then Core.setMessageLog ((← Core.getMessageLog) ++ msgs)
  | none =>
    if ← runPass rmap h then changed := true
  if h.isNone && !(← getUnsolvedGoals).isEmpty then
    if ← tryCloseRefl? then changed := true
  unless changed do throwError "uc_norm: made no progress"

/-- Normalize UC machine stepping and monad expressions (`Machine.runFrom`, `Machine.closeEval`,
`Machine.closeProgram`, `liftNet`, `liftParty`, `StateT.run`, `ProbOracleComp.sample`, `PMF`)
under `.default` state-type transparency, with optional `[d₁, …]` simplification and `at h`. -/
syntax (name := ucNorm) "uc_norm" (" [" simpLemma,* "]")? (" at " ident)? : tactic

/-- Like `uc_norm`, but also applies user-supplied `[d₁, …]` equation/iff rules under `Pat`-guarded
`.default` transparency (eliminating `erw` on `def`-wrapped machine state types). -/
syntax (name := ucNormDefault) "uc_norm!" (" [" simpLemma,* "]")? (" at " ident)? : tactic

elab_rules : tactic
  | `(tactic| uc_norm $[[$args,*]]? $[at $h]?) => runUcNorm false args h
  | `(tactic| uc_norm! $[[$args,*]]? $[at $h]?) => runUcNorm true args h

end Cslib.Crypto.Protocols.UC.Norm

end
