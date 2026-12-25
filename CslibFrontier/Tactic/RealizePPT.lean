/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Probabilistic.Oracle.Combinators
public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Computability.Probabilistic.PPT.Cases
public import CslibFrontier.Computability.Probabilistic.Repeat
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
public import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
public import CslibFrontier.Tactic.OptionMatch
public import CslibFrontier.Tactic.PPT
public import CslibFrontier.Tactic.SumMatch
public meta import CslibFrontier.Tactic.Realize.PPTCommon

/-!
# Syntax-directed PPT realization

Provides the `realize_ppt` syntax-directed tactic for deterministically lowering `IsOraclePPT`,
`IsOraclePPTOn`, `IsPPT`, `IsPPTOn`, and `ComputableInPolyTime` goals without Aesop search
blowups. It flattens irrefutable product matches (`fun (a, b) => …`, `let (a, b) := …`) in both
the goal and local certificates, converts `Option` and `Sum` matches via `option_match_to_elim` and
`sum_match_to_elim`, shares computed `let` bindings via `comp'`/`preprocess`, handles encoding
coercions (`encoding_comp`, `unary_to_binary`), decoders, capped queries
(`List.take _ <$> ProbOracleComp.query _`), `ProbOracleComp.sample`, `OracleComp.replicate`
(`IsPPTOn.replicate`), `Unit`-domain certificate auto-lifting, monadic `bind`/`map`
(certifying the first stage first so intermediate encodings are uniquely determined), bitstring and
framed-list operations (`++`, `::`, `map`, `flatMap`, `filter`, `find?`, `reverse`, `all`, `any`,
`contains`, `count`, `getD`, `zip`, `range`, `take`, `drop`, `tail`, `replicate`), unary and binary
arithmetic (`+`, `-`, `*`, `/`, `%`), Boolean and `decide` comparisons (`∧`, `∨`, `¬`, `=`, `≠`,
`∈`, `<`, `≤`), options, sums, conditionals (`cond`/`ite` across plain, `IsPPTOn`, and
`IsOraclePPTOn`), single-step `@[fun_prop]` head-constant dispatch (picking up `enc_structure`,
`enc_inductive`, and domain `@[fun_prop]` certificates), and bottom-up finite-domain subterm
factoring (`of_finite`), with no hidden encoding typeclasses.

## Main definitions

* `realize_ppt`: syntax-directed certificate lowering tactic for `IsOraclePPT`, `IsOraclePPTOn`,
  `IsPPT`, `IsPPTOn`, and `ComputableInPolyTime`.
-/

public section

namespace Cslib.Tactic.RealizePPT

open Probability Turing.MultiTapeTM

/-- Internal helper used by `realize_ppt` to compose `Sum.inl` with a computed payload. -/
theorem Internal.sumInlComp {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → α}
    (hf : ComputableInPolyTime f encIn encA) :
    ComputableInPolyTime (fun x => (Sum.inl (f x) : α ⊕ β)) encIn (encSum encA encB) :=
  (ComputableInPolyTime.sumInl encA encB).comp hf

/-- Internal helper used by `realize_ppt` to compose `Sum.inr` with a computed payload. -/
theorem Internal.sumInrComp {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {f : γ → β}
    (hf : ComputableInPolyTime f encIn encB) :
    ComputableInPolyTime (fun x => (Sum.inr (f x) : α ⊕ β)) encIn (encSum encA encB) :=
  (ComputableInPolyTime.sumInr encA encB).comp hf

/-- Internal helper used by `realize_ppt` for closed strict-PPT `Sum.elim`. -/
theorem Internal.pptSumElim {α β γ δ : Type}
    {input : α ↪ List Bool} {leftEnc : β ↪ List Bool} {rightEnc : δ ↪ List Bool}
    {output : γ ↪ List Bool} {val : α → β ⊕ δ}
    {left : α → β → ProbComp γ} {right : α → δ → ProbComp γ}
    (hval : ComputableInPolyTime val input (encSum leftEnc rightEnc))
    (hleft : IsPPTOn (encProd input leftEnc) output (fun p => left p.1 p.2))
    (hright : IsPPTOn (encProd input rightEnc) output (fun p => right p.1 p.2)) :
    IsPPTOn input output (fun a => (val a).elim (left a) (right a)) :=
  (IsPPTOn.sumElimSnd (inlFn := fun p => left p.1 p.2)
    (inrFn := fun p => right p.1 p.2) hleft hright).preprocess
    (ComputableInPolyTime.id'.prod hval)

/-! ### Meta engine: product-match flattening, finite factoring, and syntax-directed lowering -/

section Meta

open Lean Meta Elab Tactic Cslib.Tactic.Realize.PPTCommon

private meta def runPlainFunProp (goal : MVarId) (maxSteps : Nat := 128) : MetaM Unit := do
  let rem ← (Lean.Elab.Tactic.run goal <| Term.withoutErrToSorry <| withoutRecover do
    Cslib.Tactic.PolyTime.Internal.funPropWithPlainBoundary maxSteps).run'
  unless rem.isEmpty do throwError "fun_prop left open goals"

private meta def solveSubgoals (recSolve : MVarId → MetaM Unit) (sgs : List MVarId) :
    MetaM Unit := do
  let mut constDeferred := #[]
  let mut deferred := #[]
  for sg in sgs do
    if ← sg.isAssigned then continue
    let ty ← instantiateMVars (← sg.getType)
    if (← isClass? ty).isSome || !(← isProp ty) then deferred := deferred.push sg
    else if ← sg.withContext (isConstCompWithMVarOut ty) then constDeferred := constDeferred.push sg
    else recSolve sg
  for sg in constDeferred do
    if ← sg.isAssigned then continue
    recSolve sg
  for dg in deferred do
    if ← dg.isAssigned then continue
    let ty ← instantiateMVars (← dg.getType)
    if let some inst ← synthInstance? ty then dg.assign inst
    else throwError "realize_ppt: undetermined parameter{indentExpr ty}"

private meta def realizeExtraRules (encOut : Expr) : Array (Name × Array Name) :=
  let bits := encOut.isConstOf ``encBits
  let sumRules := if encOut.hasExprMVar then #[] else
    #[(``Sum.inl, #[``Internal.sumInlComp]), (``Sum.inr, #[``Internal.sumInrComp])]
  #[ (``ite, #[``ComputableInPolyTime.ite, ``ComputableInPolyTime.ite_decide]),
     (``List.range, if !bits then #[``ComputableInPolyTime.unary_range'] else #[]) ] ++
    sumRules

private meta def tryRuleOn (recSolve : MVarId → MetaM Unit) (g : MVarId) (r : Name) : MetaM Bool :=
  tryMeta do solveSubgoals recSolve (← g.applyConst r)

private meta def tryRulesOn (recSolve : MVarId → MetaM Unit) (g : MVarId)
    (rs : Array Name) : MetaM Bool :=
  rs.anyM (tryRuleOn recSolve g)

private meta def proveOraclePPTGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve recSpec : MVarId → MetaM Unit) (allowFallback : Bool) : MetaM Unit := do
  let prePeelHint ← hint.get
  let some (goal, target) ← peelAndRefresh goal oraclePPTSpec recSolve false (some recSpec) | return
  hint.set prePeelHint
  let tryRules := tryRulesOn recSolve goal
  let body ← lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[6]!))
    fun _ b => pure b.consumeMData
  if body.isAppOfArity ``Functor.map 6 &&
      body.getAppArgs[5]!.isAppOf ``ProbOracleComp.query &&
      body.getAppArgs[4]!.isAppOf ``List.take then
    if ← tryRules #[``IsOraclePPTOn.query_take, ``IsOraclePPTOn.query_take_with] then return
  if body.isAppOf ``Sum.elim then
    if ← tryOracleSumElim goal recSolve then return
  for (h, rs) in #[(``Pure.pure, #[``ComputableInPolyTime.isOraclePPTOn]),
      (``ProbOracleComp.sample, #[``IsPPTOn.isOraclePPTOn]),
      (``ite, #[``IsOraclePPTOn.cond, ``IsOraclePPTOn.ite]),
      (``Option.elim, #[``IsOraclePPTOn.optionElim]),
      (``Bind.bind, #[``IsOraclePPTOn.bind_with]),
      (``Functor.map, #[``IsOraclePPTOn.map_with])] do
    if body.isAppOf h then if ← tryRules rs then return
  if ← tryLocalCall goal oraclePPTSpec recSolve then return
  if ← tryFunPropHead goal oraclePPTSpec recSolve (solveSubgoals recSolve)
      (progFirstOnlyOracleOrPPT := true) then return
  if allowFallback then
    if ← tryMeta (runPlainFunProp goal) then return
  recordFailOn hint target
  throwError "realize_ppt: cannot certify{indentExpr target}"

private meta def provePPTGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve recSpec : MVarId → MetaM Unit) (allowFallback : Bool) : MetaM Unit := do
  let prePeelHint ← hint.get
  let some (goal, target) ← peelAndRefresh goal pptSpec recSolve true (some recSpec) | return
  hint.set prePeelHint
  let tryRules := tryRulesOn recSolve goal
  let body ← lambdaTelescope (← Core.betaReduce (← etaExpand target.getAppArgs[4]!))
    fun _ b => pure b.consumeMData
  if body.isAppOf ``BitString.sampleList then
    if ← tryMeta do
        let h ← mkConstWithFreshMVarLevels ``isPPTOn_sampleList
        applyCertWithArg goal h pptSpec recSolve
    then return
  for (h, rs) in #[(``Pure.pure, #[``ComputableInPolyTime.isPPTOn]),
      (``ite, #[``IsPPTOn.cond, ``IsPPTOn.ite]),
      (``Option.elim, #[``IsPPTOn.optionElim]),
      (``Sum.elim, #[``Internal.pptSumElim]),
      (``OracleComp.replicate, #[``IsPPTOn.replicate]),
      (``Bind.bind, #[``IsPPTOn.bind_with]), (``Functor.map, #[``IsPPTOn.map_with])] do
    if body.isAppOf h then if ← tryRules rs then return
  if ← tryLocalCall goal pptSpec recSolve then return
  if ← tryFunPropHead goal pptSpec recSolve (solveSubgoals recSolve)
      (progFirstOnlyOracleOrPPT := true) then return
  if allowFallback then
    if ← tryMeta (runPlainFunProp goal) then return
  recordFailOn hint target
  throwError "realize_ppt: cannot certify{indentExpr target}"

private meta def provePolyTimeGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve recSpec : MVarId → MetaM Unit) (allowFallback : Bool) : MetaM Unit := do
  let prePeelHint ← hint.get
  let some (goal, target) ← peelAndRefresh goal polyTimeSpec recSolve true (some recSpec) | return
  hint.set prePeelHint
  let tryRule := tryRuleOn recSolve goal
  let dom := target.getAppArgs[0]!
  let encIn := target.getAppArgs[3]!
  let encOut := (← whnfR (← instantiateMVars target.getAppArgs[4]!)).consumeMData
  let prog ← Core.betaReduce (← etaExpand target.getAppArgs[2]!)
  let (isId, isConst, xFVar?, body) ← lambdaTelescope prog fun xs b => do
    let b := b.consumeMData
    pure (xs.size == 1 && b == xs[0]!, xs.size == 1 && !b.containsFVar xs[0]!.fvarId!,
      if xs.size == 1 then some xs[0]!.fvarId! else none, b)
  let outTy ← whnfR (← instantiateMVars target.getAppArgs[1]!)
  if isId then
    if ← tryPolyTimeIdentity goal encIn encOut tryRule recSolve then return
    recordFailOn hint target
    throwError "realize_ppt: encoding mismatch on identity{indentExpr target}"
  if isConst then
    if !encOut.hasExprMVar then if ← tryRule ``ComputableInPolyTime.const then return
    else if outTy.isConstOf ``Bool then
      if ← tryMeta do
          unless ← isDefEq encOut (mkConst ``encBool) do throwError "not encBool"
          solveSubgoals recSolve (← goal.applyConst ``ComputableInPolyTime.const)
      then return
  if ← tryLocalCall goal polyTimeSpec recSolve then return
  if ← tryPolyTimeCoercions goal target dom outTy encIn encOut true false recSolve then return
  for (projFn, idx, rule) in #[(``Prod.fst, 0, ``ComputableInPolyTime.fst'),
      (``Prod.snd, 1, ``ComputableInPolyTime.snd')] do
    let isRawProj := match body with | .proj ``Prod i _ => i == idx | _ => false
    if body.isAppOf projFn || isRawProj then
      if ← tryRule rule then return
      if !(outTy.isConstOf ``Nat && encOut.isConstOf ``encNat) then
        if ← lambdaTelescope prog fun xs b =>
            pure (xs.size == 1 && isProdProjOf xs[0]!.fvarId! b) then
          throwError "realize_ppt: projection encoding mismatch{indentExpr target}"
  if ← tryPolyTimeEncodingComp goal target dom prog encIn encOut recSolve then return
  if ← tryPolyTimePrimHead goal outTy encOut body xFVar? recSolve tryRule
      (solveSubgoals recSolve) (extraRules := realizeExtraRules encOut) then return
  if ← tryFunPropHead goal polyTimeSpec recSolve (solveSubgoals recSolve)
      (progFirstOnlyOracleOrPPT := true) then return
  let preFallbackHint ← hint.get
  if ← tryPolyTimeCoercions goal target dom outTy encIn encOut false true recSolve then return
  if (← synthInstance? (← mkAppM ``Finite #[dom])).isSome then
    if ← tryRule ``ComputableInPolyTime.of_finite then return
  if ← tryPolyTimeFiniteFactor goal target dom prog recSolve (solveSubgoals recSolve) then return
  hint.set preFallbackHint
  if allowFallback then
    if ← tryMeta (runPlainFunProp goal 48) then return
  recordFailOn hint target
  throwError "realize_ppt: cannot certify{indentExpr target}"

/-- Syntax-directed certificate prover (`IsOraclePPTOn`, `IsPPTOn`, `ComputableInPolyTime`). -/
private meta partial def proveGoal (depth : Nat) (hint : IO.Ref (Option String))
    (goal : MVarId) (allowFallback : Bool := true) : MetaM Unit :=
  goal.withContext do
    if depth == 0 then throwError "realize_ppt: recursion depth exceeded"
    let target := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
    let goal ← replaceTargetIfDefEq goal target (← flattenStructMatches target)
    goal.withContext do
      let target0 := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
      let target := (← whnfR target0).consumeMData
      let goal ← replaceTargetIfDefEq goal target0 target
      let savedHint ← hint.get
      let recSolve (sg : MVarId) : MetaM Unit := proveGoal (depth - 1) hint sg allowFallback
      let recSpec (sg : MVarId) : MetaM Unit := do
        proveGoal (depth - 1) (← IO.mkRef none) sg false
      if target.isAppOfArity ``IsOraclePPTOn 7 then
        proveOraclePPTGoal goal hint recSolve recSpec allowFallback
        hint.set savedHint; return
      if target.isAppOfArity ``IsPPTOn 5 then
        provePPTGoal goal hint recSolve recSpec allowFallback
        hint.set savedHint; return
      if target.isAppOfArity ``ComputableInPolyTime 5 then
        provePolyTimeGoal goal hint recSolve recSpec allowFallback
        hint.set savedHint; return
      recordFailOn hint target
      throwError "realize_ppt: unsupported goal{indentExpr target}"

/-- Syntax-directed PPT and polynomial-time certificate lowering tactic.
Handles `IsOraclePPT`, `IsOraclePPTOn`, `IsPPT`, `IsPPTOn`, and `ComputableInPolyTime` without
Aesop search blowups. -/
syntax (name := realizePptTactic) "realize_ppt" (" [" ident,* "]")? : tactic

/-- Elaborator for `realize_ppt`. -/
@[tactic realizePptTactic]
meta def evalRealizePPT : Tactic := fun stx => do
  let hints := match stx with
    | `(tactic| realize_ppt [$hints,*]) => hints.getElems
    | _ => #[]
  let unfoldParam (e : Expr) : MetaM Expr :=
    deltaExpand e fun n => n == ``IsOraclePPT || n == ``IsPPT
  prepareAndNormalizeGoal hints unfoldParam
  Cslib.Tactic.PolyTime.Internal.withPlainRuleCache <| Cslib.Tactic.withEncodingGuard do
    liftMetaTactic fun goal => do
      let hint ← IO.mkRef (none : Option String)
      try proveGoal 64 hint goal; return []
      catch ex =>
        if let some msg ← hint.get then
          throwError "{ex.toMessageData}\nfirst failing subgoal:\n{msg}"
        throw ex

end Meta

end Cslib.Tactic.RealizePPT

end
