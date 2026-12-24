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

/-- Internal helper used by `realize_ppt` to zip two polynomial-time lists directly from their
component certificates. -/
theorem Internal.zipWithInput {α β γ : Type} {encIn : γ ↪ List Bool}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {l₁ : γ → List α} {l₂ : γ → List β}
    (h₁ : ComputableInPolyTime l₁ encIn (encList encA))
    (h₂ : ComputableInPolyTime l₂ encIn (encList encB)) :
    ComputableInPolyTime (fun x => (l₁ x).zip (l₂ x)) encIn (encList (encProd encA encB)) :=
  (ComputableInPolyTime.zip encA encB).comp (h₁.prod h₂)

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

/-- Collect finite-typed subterms covering all occurrences of `x`, preferring `Prod` projection
chains (bottom-up on compound expressions). -/
private meta partial def collectFiniteSubterms (x : FVarId) (inner : Array FVarId) (e : Expr)
    (acc : Array Expr) (isRoot : Bool := false) : MetaM (Option (Array Expr)) := do
  let e := e.consumeMData
  unless e.containsFVar x do return some acc
  let capturesInner := inner.any fun fv => e.containsFVar fv
  let isFin : MetaM Bool := do
    if isRoot || capturesInner || e == .fvar x then return false
    let ty ← instantiateMVars (← inferType e)
    if ty.hasExprMVar || ty.containsFVar x || inner.any fun fv => ty.containsFVar fv then
      return false
    return (← synthInstance? (← mkAppM ``Finite #[ty])).isSome
  if isProdProjOf x e && (← isFin) then
    return some (if acc.any (· == e) then acc else acc.push e)
  if !capturesInner && e == .fvar x then return none
  let descend : MetaM (Option (Array Expr)) := match e with
    | .app f a => do
      let some acc ← collectFiniteSubterms x inner f acc | return none
      collectFiniteSubterms x inner a acc
    | .lam n d b bi => do
      let some acc ← collectFiniteSubterms x inner d acc | return none
      withLocalDecl n bi d fun fv =>
        collectFiniteSubterms x (inner.push fv.fvarId!) (b.instantiate1 fv) acc
    | .letE n t v b _ => do
      let some acc ← collectFiniteSubterms x inner v acc | return none
      withLocalDeclD n t fun fv =>
        collectFiniteSubterms x (inner.push fv.fvarId!) (b.instantiate1 fv) acc
    | .proj _ _ s => collectFiniteSubterms x inner s acc
    | _ => return none
  if let some acc' ← descend then return some acc'
  if ← isFin then return some (if acc.any (· == e) then acc else acc.push e)
  return none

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

private meta def compRuleTable (encOut : Expr) : Array (Name × Array Name) :=
  let bits := encOut.isConstOf ``encBits
  let bitsOrMVar := bits || encOut.hasExprMVar
  let natOrMVar := encOut.isConstOf ``encNat || encOut.hasExprMVar
  let unaryOrMVar := encOut.isConstOf ``encUnary || encOut.hasExprMVar
  let natPair (u b : Name) :=
    (if unaryOrMVar then #[u] else #[]) ++ (if natOrMVar then #[b] else #[])
  let bitsOrList (b l : Name) :=
    (if bitsOrMVar then #[b] else #[]) ++ (if !bits then #[l] else #[])
  let sumRules := if encOut.hasExprMVar then #[] else
    #[(``Sum.inl, #[``Internal.sumInlComp]), (``Sum.inr, #[``Internal.sumInrComp])]
  #[ (``Prod.mk, #[``ComputableInPolyTime.prod]),
     (``ite, #[``ComputableInPolyTime.ite, ``ComputableInPolyTime.ite_decide]),
     (``and, #[``ComputableInPolyTime.bool_and']),
     (``or, #[``ComputableInPolyTime.bool_or']),
     (``BEq.beq, #[``ComputableInPolyTime.beq]),
     (``HAdd.hAdd, natPair ``ComputableInPolyTime.unary_add' ``ComputableInPolyTime.binary_add'),
     (``HSub.hSub, natPair ``ComputableInPolyTime.unary_sub' ``ComputableInPolyTime.binary_sub'),
     (``HMul.hMul, natPair ``ComputableInPolyTime.unary_mul' ``ComputableInPolyTime.binary_mul'),
     (``HDiv.hDiv, natPair ``ComputableInPolyTime.unary_div' ``ComputableInPolyTime.binary_div'),
     (``HMod.hMod, natPair ``ComputableInPolyTime.unary_mod' ``ComputableInPolyTime.binary_mod'),
     (``Option.elim, #[``ComputableInPolyTime.optionElimWithInput]),
     (``Option.map, #[``ComputableInPolyTime.optionMapWithInput]),
     (``Option.getD, #[``ComputableInPolyTime.optionGetDWithInput]),
     (``Sum.elim, #[``ComputableInPolyTime.sumElimWithInput]),
     (``List.map, bitsOrList ``ComputableInPolyTime.mapToBitsWithInput
       ``ComputableInPolyTime.mapWithInput),
     (``List.flatMap, bitsOrList ``ComputableInPolyTime.flatMapToBitsWithInput
       ``ComputableInPolyTime.flatMapWithInput),
     (``List.filter, if !bits then #[``ComputableInPolyTime.filterWithInput] else #[]),
     (``List.find?, #[``ComputableInPolyTime.findWithInput]),
     (``List.reverse, bitsOrList ``ComputableInPolyTime.bitsReverseWithInput
       ``ComputableInPolyTime.listReverseWithInput),
     (``List.all, #[``ComputableInPolyTime.allWithInput]),
     (``List.any, #[``ComputableInPolyTime.bitsAnyWithInput,
       ``ComputableInPolyTime.anyWithInput]),
     (``List.contains, #[``ComputableInPolyTime.contains]),
     (``List.count, if unaryOrMVar then #[``ComputableInPolyTime.bitsCountWithInput] else #[]),
     (``List.getD, #[``ComputableInPolyTime.bitsGetDWithInput,
       ``ComputableInPolyTime.listGetDWithInput]),
     (``List.zip, #[``Internal.zipWithInput]),
     (``List.range, if !bits then #[``ComputableInPolyTime.unary_range'] else #[]),
     (``List.take, bitsOrList ``ComputableInPolyTime.bitsTakeWithInput
       ``ComputableInPolyTime.listTakeWithInput),
     (``List.drop, bitsOrList ``ComputableInPolyTime.bitsDropWithInput
       ``ComputableInPolyTime.listDropWithInput),
     (``HAppend.hAppend, bitsOrList ``ComputableInPolyTime.bitsAppend
       ``ComputableInPolyTime.listAppend'),
     (``List.append, bitsOrList ``ComputableInPolyTime.bitsAppend
       ``ComputableInPolyTime.listAppend'),
     (``List.cons, bitsOrList ``ComputableInPolyTime.bitsCons
       ``ComputableInPolyTime.cons') ] ++ sumRules

private meta def tryRuleOn (recSolve : MVarId → MetaM Unit) (g : MVarId) (r : Name) : MetaM Bool :=
  tryMeta do solveSubgoals recSolve (← g.applyConst r)

private meta def tryRulesOn (recSolve : MVarId → MetaM Unit) (g : MVarId)
    (rs : Array Name) : MetaM Bool :=
  rs.anyM (tryRuleOn recSolve g)

private meta def proveOraclePPTGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let some (goal, target) ← peelAndRefresh goal oraclePPTSpec recSolve false | return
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
  if ← tryMeta (runPlainFunProp goal) then return
  recordFailOn hint target
  throwError "realize_ppt: cannot certify{indentExpr target}"

private meta def provePPTGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let some (goal, target) ← peelAndRefresh goal pptSpec recSolve | return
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
  if ← tryMeta (runPlainFunProp goal) then return
  recordFailOn hint target
  throwError "realize_ppt: cannot certify{indentExpr target}"

private meta def tryPolyTimeId (goal : MVarId) (target encOut : Expr)
    (hint : IO.Ref (Option String)) (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  if ← tryMeta do
      solveSubgoals recSolve (← goal.applyConst ``ComputableInPolyTime.id')
  then return
  if ← tryMeta do
      unless ← withReducible (isDefEq target.getAppArgs[3]! (mkConst ``encBits)) do
        throwError "not encBits"
      unless ← withReducible (isDefEq encOut (← mkAppM ``encList #[mkConst ``encBool])) do
        throwError "not encList encBool"
      goal.assign (mkConst ``ComputableInPolyTime.bitsToList)
  then return
  if ← tryMeta do
      unless ← withReducible (isDefEq target.getAppArgs[3]! (mkConst ``encUnary)) do
        throwError "not encUnary"
      unless ← withReducible (isDefEq encOut (mkConst ``encNat)) do
        throwError "not encNat"
      goal.assign (mkConst ``ComputableInPolyTime.unary_to_binary)
  then return
  recordFailOn hint target
  throwError "realize_ppt: encoding mismatch on identity{indentExpr target}"

private meta def tryPolyTimeBitsList (goal : MVarId) (target dom outTy encOut : Expr)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  unless outTy.isAppOfArity ``List 1 && outTy.getAppArgs[0]!.isConstOf ``Bool &&
      encOut.isAppOfArity ``encList 2 do
    return false
  tryMeta do
    unless ← isDefEq encOut.getAppArgs[1]! (mkConst ``encBool) do throwError "not bool"
    let hBits ← mkFreshExprMVar (← mkAppOptM ``ComputableInPolyTime
      #[dom, outTy, target.getAppArgs[2]!, target.getAppArgs[3]!, mkConst ``encBits])
    recSolve hBits.mvarId!
    let prf ← mkAppM ``ComputableInPolyTime.comp'
      #[mkConst ``ComputableInPolyTime.bitsToList, ← instantiateMVars hBits]
    unless ← withReducible (isDefEq (← inferType prf) target) do throwError "mismatch"
    goal.assign prf

private meta def tryPolyTimeEncodingComp (goal : MVarId) (target dom prog encOut : Expr)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  unless encOut.isConstOf ``encBits do return false
  tryMeta do
    let (encArg, innerTy, innerFn) ← lambdaTelescope prog fun xs b => do
      let b := b.consumeMData
      unless xs.size == 1 && b.isAppOfArity ``DFunLike.coe 6 do throwError "not coe"
      let e := b.getAppArgs[4]!
      if e.containsFVar xs[0]!.fvarId! || e.isConstOf ``encBits then throwError "skip"
      let eTy ← whnfR (← inferType e)
      unless eTy.isAppOfArity ``Function.Embedding 2 do throwError "not emb"
      return (e, eTy.getAppArgs[0]!, ← mkLambdaFVars xs b.getAppArgs[5]!)
    let hInner ← mkFreshExprMVar (← mkAppOptM ``ComputableInPolyTime
      #[dom, innerTy, innerFn, target.getAppArgs[3]!, encArg])
    recSolve hInner.mvarId!
    let prf ← mkAppM ``ComputableInPolyTime.encoding_comp #[← instantiateMVars hInner]
    unless ← isDefEq (← inferType prf) target do throwError "encoding_comp mismatch"
    goal.assign prf

private meta def tryPolyTimePrimHead (goal : MVarId) (encOut body : Expr)
    (xFVar? : Option FVarId) (recSolve : MVarId → MetaM Unit) : MetaM Bool := do
  let tryRule := tryRuleOn recSolve goal
  let tryRules := tryRulesOn recSolve goal
  let tryComp1 (mkH : MetaM Expr) : MetaM Bool :=
    tryMeta do applyCertWithArg goal (← mkH) polyTimeSpec recSolve
  if body.isAppOf ``Decoder.decode then
    if ← tryComp1 (mkAppM ``Decoder.computableInPolyTime #[body.getAppArgs[2]!]) then return true
  if body.isAppOf ``not then
    if ← tryComp1 (pure (mkConst ``ComputableInPolyTime.bool_not)) then return true
  if body.isAppOf ``xor then
    if ← tryComp1 (pure (mkConst ``ComputableInPolyTime.bool_xor)) then return true
  if body.isAppOf ``Option.some then
    if ← tryComp1 (mkAppOptM ``ComputableInPolyTime.optionSome #[none, none]) then return true
  if body.isAppOf ``List.length then
    if ← tryRule ``ComputableInPolyTime.length_bits_comp then return true
    if ← tryComp1 (mkAppOptM ``ComputableInPolyTime.length_list #[none, none]) then return true
  if body.isAppOf ``List.tail then
    let bits := encOut.isConstOf ``encBits
    if bits || encOut.hasExprMVar then
      if ← tryComp1 (pure (mkConst ``ComputableInPolyTime.bitsTail)) then return true
    if !bits then
      if ← tryComp1 (mkAppOptM ``ComputableInPolyTime.listTail #[none, none]) then return true
  if body.isAppOfArity ``List.replicate 3 &&
      (encOut.isConstOf ``encBits || encOut.hasExprMVar) then
    let bit := body.getAppArgs[2]!
    if !(xFVar?.any (bit.containsFVar ·)) then
      if ← tryComp1 (mkAppM ``ComputableInPolyTime.bitsReplicate #[bit]) then return true
  if body.isAppOf ``decide then
    let p := body.getAppArgs[0]!.consumeMData
    for (h, rs) in #[(``And, #[``ComputableInPolyTime.decide_and]),
        (``Or, #[``ComputableInPolyTime.decide_or]),
        (``Not, #[``ComputableInPolyTime.decide_not]),
        (``Eq, #[``ComputableInPolyTime.decide_eq']),
        (``Ne, #[``ComputableInPolyTime.decide_ne]),
        (``Membership.mem, #[``ComputableInPolyTime.decide_mem]),
        (``LT.lt, #[``ComputableInPolyTime.unary_lt', ``ComputableInPolyTime.binary_lt']),
        (``LE.le, #[``ComputableInPolyTime.unary_le', ``ComputableInPolyTime.binary_le'])] do
      if p.isAppOf h then if ← tryRules rs then return true
  for (head, rs) in compRuleTable encOut do
    if body.isAppOf head then if ← tryRules rs then return true
  return false

private meta def tryPolyTimeFiniteFactor (goal : MVarId) (target dom prog : Expr)
    (recSolve : MVarId → MetaM Unit) : MetaM Bool :=
  tryMeta do
    if (← instantiateMVars (target.getAppArgs[4]!)).hasExprMVar then throwError "mvar"
    let (tupleTy, fTuple, gFin) ← lambdaTelescope prog fun xs body => do
      unless xs.size == 1 do throwError "not unary"
      let some subs ← collectFiniteSubterms xs[0]!.fvarId! #[] body.consumeMData #[] true
        | throwError "non-finite"
      if subs.isEmpty then throwError "empty"
      let mut tupleExpr := subs.back!
      for i in [1:subs.size] do
        tupleExpr ← mkAppM ``Prod.mk #[subs[subs.size - 1 - i]!, tupleExpr]
      if tupleExpr == body.consumeMData then throwError "trivial"
      let tupleTy ← inferType tupleExpr
      let _ ← synthInstance (← mkAppM ``Finite #[tupleTy])
      let fTuple ← mkLambdaFVars xs tupleExpr
      let gFin ← withLocalDeclD `t tupleTy fun t => do
        let mut cur := t
        let mut b := body.consumeMData
        for i in [:subs.size] do
          let proj ← if i + 1 == subs.size then pure cur else mkAppM ``Prod.fst #[cur]
          b := b.replace fun s => if s == subs[i]! then some proj else none
          if i + 1 < subs.size then cur ← mkAppM ``Prod.snd #[cur]
        mkLambdaFVars #[t] b
      return (tupleTy, fTuple, gFin)
    let encMid ← mkFreshExprMVar (← mkAppM ``Function.Embedding
      #[tupleTy, mkApp (mkConst ``List [Level.zero]) (mkConst ``Bool)])
    let hTuple ← mkFreshExprMVar (← mkAppOptM ``ComputableInPolyTime
      #[dom, tupleTy, fTuple, target.getAppArgs[3]!, encMid])
    recSolve hTuple.mvarId!
    let encMid ← instantiateMVars encMid
    if encMid.hasExprMVar then throwError "undetermined encMid"
    let hFin ← mkFreshExprMVar (← mkAppOptM ``ComputableInPolyTime
      #[tupleTy, target.getAppArgs[1]!, gFin, encMid, target.getAppArgs[4]!])
    solveSubgoals recSolve (← hFin.mvarId!.applyConst ``ComputableInPolyTime.of_finite)
    let prf ← mkAppM ``ComputableInPolyTime.comp'
      #[← instantiateMVars hFin, ← instantiateMVars hTuple]
    unless ← isDefEq (← inferType prf) target do throwError "finite mismatch"
    goal.assign prf

private meta def provePolyTimeGoal (goal : MVarId) (hint : IO.Ref (Option String))
    (recSolve : MVarId → MetaM Unit) : MetaM Unit := do
  let some (goal, target) ← peelAndRefresh goal polyTimeSpec recSolve | return
  let tryRule := tryRuleOn recSolve goal
  let dom := target.getAppArgs[0]!
  let encOut := (← whnfR (← instantiateMVars target.getAppArgs[4]!)).consumeMData
  let prog ← Core.betaReduce (← etaExpand target.getAppArgs[2]!)
  let (isId, isConst, xFVar?, body) ← lambdaTelescope prog fun xs b => do
    let b := b.consumeMData
    pure (xs.size == 1 && b == xs[0]!, xs.size == 1 && !b.containsFVar xs[0]!.fvarId!,
      if xs.size == 1 then some xs[0]!.fvarId! else none, b)
  let outTy ← whnfR (← instantiateMVars target.getAppArgs[1]!)
  if isId then tryPolyTimeId goal target encOut hint recSolve; return
  if isConst then
    if !encOut.hasExprMVar then if ← tryRule ``ComputableInPolyTime.const then return
    else if outTy.isConstOf ``Bool then
      if ← tryMeta do
          unless ← isDefEq encOut (mkConst ``encBool) do throwError "not encBool"
          solveSubgoals recSolve (← goal.applyConst ``ComputableInPolyTime.const)
      then return
  if ← tryLocalCall goal polyTimeSpec recSolve then return
  if ← tryPolyTimeBitsList goal target dom outTy encOut recSolve then return
  for (projFn, idx, rule) in #[(``Prod.fst, 0, ``ComputableInPolyTime.fst'),
      (``Prod.snd, 1, ``ComputableInPolyTime.snd')] do
    let isRawProj := match body with | .proj ``Prod i _ => i == idx | _ => false
    if body.isAppOf projFn || isRawProj then
      if ← tryRule rule then return
      if !(outTy.isConstOf ``Nat && encOut.isConstOf ``encNat) then
        if ← lambdaTelescope prog fun xs b =>
            pure (xs.size == 1 && isProdProjOf xs[0]!.fvarId! b) then
          throwError "realize_ppt: projection encoding mismatch{indentExpr target}"
  if ← tryPolyTimeEncodingComp goal target dom prog encOut recSolve then return
  if ← tryPolyTimePrimHead goal encOut body xFVar? recSolve then return
  if ← tryFunPropHead goal polyTimeSpec recSolve (solveSubgoals recSolve)
      (progFirstOnlyOracleOrPPT := true) then return
  if outTy.isConstOf ``Nat && encOut.isConstOf ``encNat then
    if ← tryMeta do
        let hUnary ← mkFreshExprMVar (← mkAppOptM ``ComputableInPolyTime
          #[dom, outTy, target.getAppArgs[2]!, target.getAppArgs[3]!, mkConst ``encUnary])
        recSolve hUnary.mvarId!
        let prf ← mkAppM ``ComputableInPolyTime.comp'
          #[mkConst ``ComputableInPolyTime.unary_to_binary, ← instantiateMVars hUnary]
        unless ← withReducible (isDefEq (← inferType prf) target) do throwError "mismatch"
        goal.assign prf
    then return
  if (← synthInstance? (← mkAppM ``Finite #[dom])).isSome then
    if ← tryRule ``ComputableInPolyTime.of_finite then return
  if ← tryPolyTimeFiniteFactor goal target dom prog recSolve then return
  if ← tryMeta (runPlainFunProp goal 48) then return
  recordFailOn hint target
  throwError "realize_ppt: cannot certify{indentExpr target}"

/-- Syntax-directed certificate prover (`IsOraclePPTOn`, `IsPPTOn`, `ComputableInPolyTime`). -/
private meta partial def proveGoal (depth : Nat) (hint : IO.Ref (Option String))
    (goal : MVarId) : MetaM Unit :=
  goal.withContext do
    if depth == 0 then throwError "realize_ppt: recursion depth exceeded"
    let target := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
    let goal ← replaceTargetIfDefEq goal target (← flattenStructMatches target)
    goal.withContext do
      let target0 := (← Core.betaReduce (← instantiateMVars (← goal.getType))).consumeMData
      let target := (← whnfR target0).consumeMData
      let goal ← replaceTargetIfDefEq goal target0 target
      let recSolve (sg : MVarId) : MetaM Unit := proveGoal (depth - 1) hint sg
      if target.isAppOfArity ``IsOraclePPTOn 7 then
        proveOraclePPTGoal goal hint recSolve; return
      if target.isAppOfArity ``IsPPTOn 5 then
        provePPTGoal goal hint recSolve; return
      if target.isAppOfArity ``ComputableInPolyTime 5 then
        provePolyTimeGoal goal hint recSolve; return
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
