/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
meta import CslibFrontier.Computability.WordRAM.Call
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.Call.Specs
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.Call.Premises

/-!
# Contract application, sequence peeling, and tactic elaborators for `wram_call`

Implements `wram_call`'s scoped `Data.comap` normalization (`simpComapScoped`), witness-retaining
introduction (`introWithWitness`), hinted `Code.seq` peeling (`withSeqPeel`), automatic contract
telescope instantiation (`applyAuto`), and the five `wram_call` syntax elaborators. Loaded via
`public meta import` to keep metaprogramming internals out of non-meta kernel interfaces.

## Main definitions

* `Cslib.WordRAM.WramCall.run`, `Cslib.WordRAM.WramCall.introWithWitness`,
  `Cslib.WordRAM.WramCall.withSeqPeel`: public helpers re-exported by
  `CslibFrontier.Computability.WordRAM.SymbolicExec.Call`.
-/

public meta section

namespace Cslib.WordRAM.WramCall

open Lean Meta Elab Tactic

private def errorOf (tac : TSyntax `tactic) : TacticM (Option MessageData) := do
  let s ← saveState
  try
    withoutRecover (evalTactic tac)
    s.restore (restoreInfo := true)
    return none
  catch ex =>
    WP.Exec.rethrowFatal ex
    s.restore (restoreInfo := true)
    return some ex.toMessageData

private def contractType (h : Term) : TacticM (Option (Name × MessageData)) := do
  let s ← saveState
  let res ← WP.Exec.tryTactic? do
    let e ← withoutRecover (Tactic.elabTerm h none true)
    let ty ← whnfR (← instantiateMVars (← inferType e))
    return (ty.getAppFn.constName, ← addMessageContext (indentExpr ty))
  s.restore (restoreInfo := true)
  return res

private def explain (h : Term) (rules : Name → Option (MessageData × List (Name × Syntax))) :
    TacticM MessageData := withMainContext do
  let tgt ← instantiateMVars (← getMainTarget)
  let some (expected, rs) := rules (← whnfR tgt).getAppFn.constName
    | return m!"wram_call: expected a goal `WP w c x Q` or `WP.Exact w c x Q`, which `wram_exec` \
        leaves at a routine, got{indentExpr tgt}"
  let head := m!"wram_call: the contract does not apply to the goal{indentExpr tgt}\n{expected}"
  let ty? ← contractType h
  let pick := match ty? with
    | some (n, _) => rs.lookup n
    | none => rs.head?.map (·.2)
  match pick, ty? with
  | some rule, _ =>
    let err ← errorOf ⟨rule⟩
    return m!"{head}{(err.map fun e => m!"\n{e}").getD m!""}"
  | none, some (_, ty) => return m!"{head}\nThe contract has type{ty}"
  | none, none => return head

/-- Refine the goal with the first of `tacs` that succeeds and run `cont`; if none succeeds,
explain the failure with `rules` (see `explain`). -/
def run (h : Term) (tacs : List (TSyntax `tactic)) (cont : TSyntax `tactic)
    (rules : Name → Option (MessageData × List (Name × Syntax))) : TacticM Unit := do
  for tac in tacs do
    if (← WP.Exec.tryTactic? (withoutRecover (evalTactic tac))).isSome then
      evalTactic cont
      return
  throwError (← explain h rules)

private partial def hasComapOrCtorProj (env : Environment) (e : Expr) (depth : ℕ := 2) : Bool :=
  let isCtorApp (t : Expr) : Bool :=
    t.cleanupAnnotations.getAppFn.constName?.any fun k => (env.find? k).any (· matches .ctorInfo _)
  let rec isReducibleCtorVal (k : Name) (d : ℕ) : Bool :=
    if d == 0 || getReducibilityStatusCore env k != .reducible then false
    else match env.find? k with
      | some (.defnInfo di) =>
        let body := di.value.getLambdaBody
        isCtorApp body ||
          body.cleanupAnnotations.getAppFn.constName?.any (isReducibleCtorVal · (d - 1)) ||
          hasComapOrCtorProj env di.value (d - 1)
      | _ => false
  let isCtorOrReducible (t : Expr) : Bool :=
    isCtorApp t || t.cleanupAnnotations.getAppFn.constName?.any (isReducibleCtorVal · depth)
  (e.find? fun t =>
    let tc := t.cleanupAnnotations
    tc.isAppOf ``Data.comap ||
    match tc with
    | .proj _ _ inner => isCtorOrReducible inner
    | .app fn arg =>
      fn.cleanupAnnotations.getAppFn.constName?.any env.isProjectionFn && isCtorOrReducible arg
    | .const k _ =>
      depth > 0 && getReducibilityStatusCore env k == .reducible &&
        match env.find? k with
        | some (.defnInfo di) => hasComapOrCtorProj env di.value (depth - 1)
        | _ => false
    | _ => false).isSome

private def simpComapScoped (oldFVars : FVarIdSet) : TacticM Unit := do
  if (← getGoals).isEmpty then return
  withMainContext do
    let env ← getEnv
    let g ← getMainGoal
    let tgt := (← instantiateMVars (← g.getType)).cleanupAnnotations
    let simplifyTarget :=
      if tgt.isAppOfArity ``WP 6 || tgt.isAppOfArity ``WP.Exact 6 then
        hasComapOrCtorProj env (tgt.getArg! 4) || hasComapOrCtorProj env (tgt.getArg! 5)
      else true
    let lctx ← getLCtx
    let mut hypsToSimp : Array FVarId := #[]
    for fv in ← g.getNondepPropHyps do
      let some d := lctx.find? fv | continue
      let ty ← instantiateMVars d.type
      let tyC := ty.cleanupAnnotations
      if oldFVars.contains fv || tyC.isAppOf ``ExecWithin || tyC.isAppOf ``Cslib.Program.Exec then
        if hasComapOrCtorProj env ty then hypsToSimp := hypsToSimp.push fv
      else hypsToSimp := hypsToSimp.push fv
    if !simplifyTarget && hypsToSimp.isEmpty then return
    discard <| WP.Exec.tryTactic? do
      let stx ← `(tactic| simp only [Cslib.WordRAM.Data.comap_regs, Cslib.WordRAM.Data.comap_mem])
      let { ctx, simprocs, .. } ← mkSimpContext stx (eraseLocal := false)
      let (res?, stats) ← simpGoal g (ctx.setFailIfUnchanged false) (simprocs := simprocs)
        (simplifyTarget := simplifyTarget) (fvarIdsToSimp := hypsToSimp)
      Simp.reportDiag stats.diag
      match res? with
      | none => replaceMainGoal []
      | some (_, g') => replaceMainGoal [g']

private def snapshotFVars : TacticM FVarIdSet := withMainContext do
  let mut s : FVarIdSet := {}
  for d in ← getLCtx do s := s.insert d.fvarId
  return s

/-- Introduce `pats` across a continuation where the witness `ExecWithin`/`Exec` sits after the
initial `witAfter` binders (`y` for `of_spec'`, `y T` for `mono'`, `0` for `of_execWithin_wit`).
The witness is introduced with an inaccessible name so it never shadows user variables while
staying visible to `regs_frame` and `mem_frame`. -/
def introWithWitness (witAfter : ℕ) (pats : TSyntaxArray `rintroPat) : TacticM Unit := do
  let oldFVars ← snapshotFVars
  let k := min witAfter pats.size
  for p in pats[:k] do
    evalTactic (← `(tactic| rintro $p))
  if (← getGoals).isEmpty then return
  if pats.size ≥ witAfter then
    let g ← getMainGoal
    if (← instantiateMVars (← g.getType)).isForall then
      replaceMainGoal [(← g.intro (← mkFreshUserName `hexec)).2]
  let post := pats[k:].toArray
  unless post.isEmpty do
    evalTactic (← `(tactic| rintro $post*))
  simpComapScoped oldFVars

private def wpTarget? (tgt : Expr) : MetaM (Option (Bool × Expr)) := do
  let check (e : Expr) : Option (Bool × Expr) :=
    if e.isAppOfArity ``WP 6 then some (false, e)
    else if e.isAppOfArity ``WP.Exact 6 then some (true, e)
    else none
  let tgt := (WP.Exec.headBetaAll tgt).consumeMData
  if let some r := check tgt then return some r
  return check (← whnfR tgt).consumeMData

private def tryPeelSeq (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let some (exact, tgt) ← wpTarget? (← instantiateMVars (← g.getType)) | return none
  unless (← whnfR (tgt.getArg! 3)).isAppOfArity ``Cslib.Program.Code.seq 4 do return none
  let rule := if exact then ``WP.Exact.seq else ``WP.seq
  let [g'] ← (← g.replaceTargetDefEq tgt).apply (← mkConstWithFreshMVarLevels rule) | return none
  return some g'

private partial def headIdentOfTerm? (stx : Syntax) : Option Ident :=
  match stx with
  | `($id:ident) => some id
  | `(($inner:term)) => headIdentOfTerm? inner
  | `($fn:term $_:term*) => headIdentOfTerm? fn
  | _ =>
    if stx.getKind == ``Lean.Parser.Term.app && stx.getNumArgs ≥ 1 then headIdentOfTerm? stx[0]
    else if (stx.getKind == ``Lean.Parser.Term.paren && stx.getNumArgs == 3) ||
        (stx.getKind == ``Lean.Parser.Term.explicit && stx.getNumArgs == 2) then
      headIdentOfTerm? stx[1]
    else none

private def peekContractShape (hTerm : Term) : TacticM (Option Name × Option Name) :=
    withMainContext do
  let some id := headIdentOfTerm? hTerm.raw | return (none, none)
  let ty? : Option Expr ←
    if let some d := (← getLCtx).findFromUserName? id.getId then
      pure (some (← instantiateMVars d.type))
    else
      try
        let c ← resolveGlobalConstNoOverload id
        pure ((← getEnv).find? c |>.map (·.type))
      catch ex =>
        WP.Exec.rethrowFatal ex
        pure none
  let some ty := ty? | return (none, none)
  let body := ty.getForallBody.cleanupAnnotations
  let conclHead? := body.getAppFn.constName?
  let codeFromExec (e : Expr) : Option Expr :=
    let ec := e.cleanupAnnotations
    match ec.getAppFn.constName?, ec.getAppNumArgs with
    | some ``ExecWithin, 7 => some (ec.getArg! 3)
    | some ``Cslib.Program.Exec, 5 => some (ec.getArg! 1)
    | _, _ => none
  let calleeCode? := match conclHead?, body.getAppNumArgs with
    | some ``Exists, 2 => match body.getArg! 1 with
      | .lam _ _ b _ => b.cleanupAnnotations.and?.bind (codeFromExec ·.1)
      | _ => none
    | some ``WP, 6 | some ``WP.Exact, 6 => some (body.getArg! 3)
    | some ``And, _ => body.and?.bind (codeFromExec ·.1)
    | _, _ => codeFromExec body
  return (conclHead?, calleeCode?.bind fun c => c.cleanupAnnotations.getAppFn.constName?)

private def hintSeqDepth? (calleeCodeHead : Name) (renamed : Bool := false) :
    TacticM (Option Nat) := withMainContext do
  let some (_, tgt) ← wpTarget? (← instantiateMVars (← (← getMainGoal).getType)) | return none
  let matchesCode (c : Expr) : MetaM Bool := do
    let cR ← whnfR c
    if renamed then
      unless cR.isAppOfArity ``Code.rename 5 do return false
      let inner := (cR.getArg! 4).cleanupAnnotations
      if inner.getAppFn.constName? == some calleeCodeHead then return true
      return (← whnfR inner).getAppFn.constName? == some calleeCodeHead
    if c.cleanupAnnotations.getAppFn.constName? == some calleeCodeHead then return true
    return cR.getAppFn.constName? == some calleeCodeHead
  let mut cur := tgt.getArg! 3
  for d in [:9] do
    if ← matchesCode cur then return some d
    let curR ← whnfR cur
    if curR.isAppOfArity ``Cslib.Program.Code.seq 4 then cur := curR.getArg! 2 else break
  return none

private def peekHint (hTerm : Term) (renamed : Bool := false) :
    TacticM (Option Name × Option Nat) := do
  let (conclHead?, codeHead?) ← peekContractShape hTerm
  let depth? ← match codeHead? with
    | some ch => hintSeqDepth? ch renamed
    | none => pure none
  return (conclHead?, depth?)

private def withSeqPeelHinted (hintDepth? : Option Nat) (attempt : TacticM Bool) :
    TacticM Bool := do
  let original ← saveState
  let g ← getMainGoal
  if (← g.getType).isAppOf ``Cslib.Program.WP then
    discard <| WP.Exec.tryTactic? do replaceMainGoal [(← WP.Exec.toWP g).1]
  let tryCur : TacticM Bool := do
    let s ← saveState
    if ← attempt then return true
    s.restore (restoreInfo := true)
    return false
  let sBase ← saveState
  if let some d := hintDepth? then
    if d > 0 then
      let mut cur ← getMainGoal
      let mut peeled := true
      for _ in [:d] do
        if let some next ← tryPeelSeq cur then
          replaceMainGoal [next]
          cur := next
        else
          peeled := false
          break
      if peeled then
        if ← attempt then return true
      sBase.restore (restoreInfo := true)
  if ← tryCur then return true
  let mut cur ← getMainGoal
  for d in [1:9] do
    let some next ← tryPeelSeq cur | break
    replaceMainGoal [next]
    if hintDepth? != some d then
      if ← tryCur then return true
    cur := next
  original.restore (restoreInfo := true)
  return false

/-- Run `attempt` against the current goal, peeling leading `Code.seq` layers via `WP.seq` /
`WP.Exact.seq` only if the direct call fails. Restores the state on failure. -/
def withSeqPeel (attempt : TacticM Bool) : TacticM Bool :=
  withSeqPeelHinted none attempt

private def execInput? (e : Expr) : MetaM (Option Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``ExecWithin 7 then return some (e.getArg! 4)
  if e.isAppOfArity ``Cslib.Program.Exec 5 then return some (e.getArg! 2)
  return none

private def tryApplyRule (g : MVarId) (hApp : Expr) (ruleName : Name) (witAfter : ℕ)
    (wrapArg : Expr → MetaM Expr) : TacticM (Option (MVarId × ℕ)) :=
  WP.Exec.tryTactic? do
    let arg ← wrapArg hApp
    let c ← mkConstWithFreshMVarLevels ruleName
    let (rArgs, _, rConcl) ← forallMetaTelescope (← inferType c)
    unless ← isDefEq rConcl (← g.getType) do failure
    let n := rArgs.size
    unless n ≥ 2 do failure
    let (argSlot, contSlot) := (rArgs[n - 2]!, rArgs[n - 1]!)
    unless ← isDefEq (← inferType arg) (← inferType argSlot) do failure
    unless ← isDefEq argSlot arg do failure
    g.assign (← instantiateMVars (mkAppN c rArgs))
    return (contSlot.mvarId!, witAfter)

private def wrapRenamedArg (hf targetX smallX : Expr) (nm : Name) (e : Expr) : MetaM Expr := do
  let ety ← whnfR (← instantiateMVars (← inferType e))
  if ety.isAppOfArity ``Exists 2 then
    if let .lam vn yTy body bi := ety.getArg! 1 then
      if let some (exTerm, qBody) := body.and? then
        if let some input ← execInput? exTerm then
          discard <| isDefEq input smallX
          let qLam := Expr.lam vn yTy (← instantiateMVars qBody) bi
          return ← mkAppOptM nm #[none, none, none, none, none, none, some hf,
            none, some targetX, some qLam, some e]
  else if let some input ← execInput? ety then
    discard <| isDefEq input smallX
  mkAppOptM nm #[none, none, none, none, none, none, some hf, none, some targetX, none, some e]

private def directRule? (exact hasPats : Bool) (head? : Option Name) :
    Option (Name × ℕ × Bool) :=
  match exact, head? with
  | false, some ``Exists => some (``WP.of_spec', 1, false)
  | false, some ``WP => some (``WP.mono', 2, false)
  | false, some ``ExecWithin =>
    some (if hasPats then (``WP.of_execWithin_eq, 1, false) else (``WP.of_execWithin_wit, 0, false))
  | false, some ``And =>
    some (if hasPats then (``WP.of_execWithin_and, 0, false) else (``WP.of_execWithin_wit, 0, true))
  | true, some ``Exists => some (``WP.Exact.of_spec', 1, false)
  | true, some ``WP.Exact | true, some ``Cslib.Program.WP => some (``WP.Exact.mono', 2, false)
  | true, some ``Cslib.Program.Exec =>
    some (if hasPats then (``WP.Exact.of_exec_eq, 1, false) else (``WP.Exact.of_exec_wit, 0, false))
  | true, some ``And =>
    some (if hasPats then (``WP.Exact.of_exec_and, 0, false) else (``WP.Exact.of_exec_wit, 0, true))
  | _, _ => none

private def renamedRule? (exact : Bool) (head? : Option Name) : Option (Name × Name) :=
  match exact, head? with
  | false, some ``Exists => some (``WP.of_spec', ``ExecWithin.rename_post)
  | false, some ``ExecWithin => some (``WP.of_spec', ``ExecWithin.rename_post_of_exec)
  | true, some ``Exists => some (``WP.Exact.of_spec', ``Exec.rename_post)
  | true, some ``Cslib.Program.Exec => some (``WP.Exact.of_spec', ``Exec.rename_post_of_exec)
  | _, _ => none

private def applyAuto (renamed : Bool) (hTerm : Term) (hf? : Option Term)
    (hintTerms : Array Term) (pats? : Option (TSyntaxArray `rintroPat)) :
    TacticM Bool := withMainContext do
  let g ← getMainGoal
  let some (exact, tgt) ← wpTarget? (← instantiateMVars (← g.getType)) | return false
  let g ← g.replaceTargetDefEq tgt
  let targetCode := tgt.getArg! 3
  let renamedArgs? : Option (Expr × Expr) ←
    if !renamed then pure none
    else do
      let codeR ← whnfR targetCode
      unless codeR.isAppOfArity ``Code.rename 5 do return false
      let f := codeR.getArg! 3
      let hf? ← match hf? with
        | some hfTerm =>
          let ty ← mkAppM ``Function.Injective #[f]
          WP.Exec.tryTactic? (withoutRecover (Tactic.elabTermEnsuringType hfTerm (some ty)))
        | none => RegsFrame.proveBankInjective? f
      let some hf := hf? | return false
      pure (some (f, hf))
  let some (hExpr, holeMVars) ← WP.Exec.tryTactic? (do
      let e ← withoutRecover (Tactic.elabTerm hTerm none true)
      Term.synthesizeSyntheticMVars (postpone := .yes)
      return (e, ← getMVars (← instantiateMVars e))) | return false
  let hTy ← whnfR (← instantiateMVars (← inferType hExpr))
  let (teleArgs, _, concl) ← forallMetaTelescope hTy
  let names ← forallTelescope hTy fun xs _ => xs.mapM (·.fvarId!.getUserName)
  for (arg, nm) in teleArgs.zip names do arg.mvarId!.setTag nm
  let hApp := mkAppN hExpr teleArgs
  let conclHead := (← whnfR (← instantiateMVars concl)).getAppFn.constName?
  let applied? : Option (MVarId × ℕ) ← match renamedArgs? with
    | none =>
      match directRule? exact pats?.isSome conclHead with
      | some (rn, wit, takeFst) =>
        tryApplyRule g hApp rn wit (if takeFst then fun e => mkAppM ``And.left #[e] else pure)
      | none => pure none
    | some (f, hf) =>
      match renamedRule? exact conclHead with
      | some (rn, wrapNm) =>
        let targetX := tgt.getArg! 4
        let smallX ← mkAppM ``Data.comap #[f, targetX]
        tryApplyRule g hApp rn 1 (wrapRenamedArg hf targetX smallX wrapNm)
      | none => pure none
  let some (contM, witAfter) := applied? | return false
  replaceMainGoal [contM]
  let allM := (holeMVars ++ teleArgs.map (·.mvarId!)).filter (· != contM)
  let leftover ← withMainContext <| dischargePremises allM hintTerms
  let contM ← contM.replaceTargetDefEq
    (WP.Exec.headBetaAll (← contM.withContext <| instantiateMVars (← contM.getType)))
  replaceMainGoal [contM]
  introWithWitness (if pats?.isSome then witAfter else 0) (pats?.getD #[])
  setGoals ((← getGoals) ++ leftover.toList)
  pruneSolvedGoals
  return true

private def needsAuto (hTerm : Term) : TacticM Bool := withMainContext do
  let s ← saveState
  let r? ← WP.Exec.tryTactic? do
    let e ← withoutRecover (Tactic.elabTerm hTerm none true)
    let ty ← whnfR (← instantiateMVars (← inferType e))
    return ty.isForall || !(← getMVars e).isEmpty ||
      ty.isAppOf ``ExecWithin || ty.isAppOf ``Cslib.Program.Exec || ty.isAppOf ``And
  s.restore (restoreInfo := true)
  return r?.getD false

private def mkRefineRule (rule : Name) (arg : Term) : MacroM (TSyntax `tactic) :=
  `(tactic| refine $(mkCIdent rule) $arg ?_)

private def mkRefineRenamed (rule wrap : Name) (hf h : Term) : MacroM (TSyntax `tactic) :=
  `(tactic| refine $(mkCIdent rule) ($(mkCIdent wrap) $hf $h) ?_)

private def tryRefineIntro (tac : TSyntax `tactic) (witAfter : ℕ)
    (pats : TSyntaxArray `rintroPat) : TacticM Bool := do
  return (← WP.Exec.tryTactic? do
    withoutRecover (evalTactic tac)
    introWithWitness witAfter pats).isSome

/-- Elaborator for `wram_call h with pats`. -/
def elabCallWith (h : Term) (pats : TSyntaxArray `rintroPat) : TacticM Unit := do
  let (conclHead?, hintDepth?) ← peekHint h false
  let runLegacy : TacticM Bool := do
    let some (exact, _) ← wpTarget? (← instantiateMVars (← (← getMainGoal).getType)) | return false
    let ofSpec ← liftMacroM <| mkRefineRule (if exact then ``WP.Exact.of_spec' else ``WP.of_spec') h
    let mono ← liftMacroM <| mkRefineRule (if exact then ``WP.Exact.mono' else ``WP.mono') h
    let ordered :=
      if conclHead? == some ``WP || conclHead? == some ``WP.Exact ||
          conclHead? == some ``Cslib.Program.WP then [(mono, 2), (ofSpec, 1)]
      else [(ofSpec, 1), (mono, 2)]
    for (tac, witAfter) in ordered do
      if ← tryRefineIntro tac witAfter pats then return true
    return false
  if ← withSeqPeelHinted hintDepth? runLegacy then return
  if ← needsAuto h then
    if ← withSeqPeelHinted hintDepth? (applyAuto false h none #[] (some pats)) then return
  let ofSpec ← liftMacroM <| mkRefineRule ``WP.of_spec h
  let mono ← liftMacroM <| mkRefineRule ``WP.mono h
  let exactOfSpec ← liftMacroM <| mkRefineRule ``WP.Exact.of_spec h
  let exactMono ← liftMacroM <| mkRefineRule ``WP.Exact.mono h
  run h [ofSpec, mono, exactOfSpec, exactMono] (← `(tactic| rintro $pats*)) fun
    | ``WP => some (m!"The contract must have type `∃ y, ExecWithin w c x y T ∧ P y` or \
        `WP w c x Q'`.", [(``Exists, ofSpec), (``WP, mono)])
    | ``WP.Exact => some (m!"The contract must have type `∃ y, Exec w c x y T ∧ P y` or \
        `WP.Exact w c x Q'`.", [(``Exists, exactOfSpec), (``WP.Exact, exactMono)])
    | _ => none

/-- Elaborator for `wram_call h renamed hf [hints] with pats`. -/
def elabCallRenamed (h hf : Term) (hs : Array Term) (pats : TSyntaxArray `rintroPat) :
    TacticM Unit := do
  let (_, hintDepth?) ← peekHint h true
  if hs.isEmpty then
    let runLegacy : TacticM Bool := do
      let g ← getMainGoal
      let some (exact, _) ← wpTarget? (← instantiateMVars (← g.getType)) | return false
      let tac ← liftMacroM <| if exact then
          mkRefineRenamed ``WP.Exact.of_spec' ``Exec.rename_post hf h
        else
          mkRefineRenamed ``WP.of_spec' ``ExecWithin.rename_post hf h
      tryRefineIntro tac 1 pats
    if ← withSeqPeelHinted hintDepth? runLegacy then return
  if ← withSeqPeelHinted hintDepth? (applyAuto true h (some hf) hs (some pats)) then return
  let within ← liftMacroM <| mkRefineRenamed ``WP.of_spec ``ExecWithin.rename_post hf h
  let exact ← liftMacroM <| mkRefineRenamed ``WP.Exact.of_spec ``Exec.rename_post hf h
  run h [within, exact] (← `(tactic| rintro $pats*)) fun
    | ``WP => some (m!"For the goal `WP w (c.rename f) x Q`, the contract must have type \
        `∃ y, ExecWithin w c (x.comap f) y T ∧ P y`, with `hf : f.Injective`.",
        [(``Exists, within)])
    | ``WP.Exact => some (m!"For the goal `WP.Exact w (c.rename f) x Q`, the contract must \
        have type `∃ y, Exec w c (x.comap f) y T ∧ P y`, with `hf : f.Injective`.",
        [(``Exists, exact)])
    | _ => none

/-- Elaborator for auto-discharged `wram_call` forms (`direct`, `[hints]`, and auto-`renamed`). -/
def elabCallAuto (renamed : Bool) (h : Term) (hs : Array Term)
    (pats? : Option (TSyntaxArray `rintroPat)) (errMsg : MessageData) : TacticM Unit := do
  let (_, hintDepth?) ← peekHint h renamed
  if ← withSeqPeelHinted hintDepth? (applyAuto renamed h none hs pats?) then return
  throwError errMsg

end Cslib.WordRAM.WramCall

end
