/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame.Core
public meta import CslibFrontier.Computability.WordRAM.SymbolicExec.MemFrame.Discharge

/-!
# Frame application, memory-graph search, and simplification for `mem_frame`

Implements the graph-search and rewriting engine used by `mem_frame`:

* whole-memory bidirectional BFS (`findWholeMemEq?`);
* two-phase read BFS (`runReadBFS`) and deferred slice/arithmetic-cell expansion
  (`expandDeferredVals`) powering `solveNatEq?` and `bestReadTarget`;
* single-path `simp` reduction (`frameSimpStep`) for memory reads and maps nested inside
  compound expressions.

## Main definitions

* `Cslib.WordRAM.MemFrame.findWholeMemEq?`: prove whole-memory equalities `m₁ = m₂`.
* `Cslib.WordRAM.MemFrame.solveNatEq?`: prove `ℕ` equalities involving at least one memory read.
* `Cslib.WordRAM.MemFrame.frameSimpStep`: `Simp.Step` rewriting nested memory maps and reads.
* `Cslib.WordRAM.MemFrame.bestReadTarget`: diagnostic read target reached after frame chaining.
-/

public meta section

namespace Cslib.WordRAM.MemFrame

open Lean Meta

/-! ## Tracked-read recognition, deterministic state stepping, and frame application -/

private def isTrackedMem (F : Facts) (m : Expr) : Bool :=
  isIntrinsicMem (canonMem m) || F.knownMems.contains (memKey m) ||
    F.knownMems.contains m.cleanupAnnotations

private def readMem? (F : Facts) (e : Expr) : Option (Expr × Expr) := do
  let .app m a := e.cleanupAnnotations | none
  guard (isTrackedMem F m)
  return (m, a)

/-- Step `(x.havoc c v mem).mem = mem` when `SymbolicExec.Havoc` is in the environment. -/
private def stepHavocMem? (m : Expr) : MetaM (Option (Expr × Expr)) := do
  unless (← getEnv).contains `Cslib.WordRAM.Data.havoc_mem do return none
  let some (d, _) := dataMemParts? m | return none
  let d := d.cleanupAnnotations
  unless d.isAppOfArity `Cslib.WordRAM.Data.havoc 6 do return none
  let args := d.getAppArgs
  return some (args[5]!, mkAppN (mkConst `Cslib.WordRAM.Data.havoc_mem) (args.extract 0 6))

private def stepStateDef? (unfoldDefs : NameSet) (m : Expr) : MetaM (Option Expr) := do
  let stepLocal (e : Expr) : MetaM (Option Expr) := do
    if let .fvar fv := e then
      if let some val ← fv.getValue? then return some (← instantiateMVars val)
    unfoldHeadDef? unfoldDefs e
  let m := m.cleanupAnnotations
  if let some m' ← stepLocal m then return some m'
  let some (d, mkWrap) := dataMemParts? m | return none
  let d := d.cleanupAnnotations
  if let some d' ← stepLocal d then return some (mkWrap d')
  let d' ← whnfR d
  return if d' != d then some (mkWrap d') else none

/-- Discharge all unassigned `Prop` metavariables in `xs` and apply `k` to the instantiated proof
`mkAppN proof xs`. -/
private def withDischargedMVars (F : Facts) (cache : IO.Ref Cache) (proof : Expr) (xs : Array Expr)
    (k : Expr → MetaM (Except (Option Expr) (Expr × Expr))) :
    MetaM (Except (Option Expr) (Expr × Expr)) := do
  for x in xs do
    let x' ← instantiateMVars x
    unless x'.isMVar do continue
    let p ← instantiateMVars (← inferType x')
    unless ← isProp p do return .error none
    let some h ← discharge F cache p | return .error (some p)
    x'.mvarId!.assign h
  k (← instantiateMVars (mkAppN proof xs))

private def defeqReducible (a b : Expr) : MetaM Bool := do
  if a == b then return true
  withReducible (isDefEq a b)

private def sameMemMap (m₁ m₂ : Expr) : MetaM Bool := do
  if memKey m₁ == memKey m₂ then return true
  isDefEq (canonMem m₁) (canonMem m₂)

private def matchReadExpr (lhs e m a : Expr) : MetaM Bool := do
  if ← withReducible (isDefEq lhs e) then return true
  let .app mL aL := lhs.cleanupAnnotations | return false
  if ← sameMemMap mL m then withReducible (isDefEq aL a) else return false

/-- Direct zero-metavariable application of a standard pointwise frame
`∀ (a : ℕ) (h₁ : P₁ a) … (hₖ : Pₖ a), m' a = m a` to `e = mE aE`. -/
private def applyFrameDirect? (F : Facts) (cache : IO.Ref Cache) (f : Frame) (e : Expr) :
    MetaM (Option (Except (Option Expr) (Expr × Expr))) := do
  let .app mE aE := e.cleanupAnnotations | return none
  let .forallE _ dom0 rest0 _ := f.type.cleanupAnnotations | return none
  unless dom0.cleanupAnnotations.isConstOf ``Nat do return none
  let mut cur := rest0.cleanupAnnotations
  let mut premDoms : Array Expr := #[]
  while cur.isForall do
    let .forallE _ d b _ := cur | break
    premDoms := premDoms.push d
    cur := b.cleanupAnnotations
  let some (α, lhs, rhs) := cur.eq? | return none
  unless α.cleanupAnnotations.isConstOf ``Nat do return none
  let .app mL iL := lhs.cleanupAnnotations | return none
  let .app mR iR := rhs.cleanupAnnotations | return none
  let k := premDoms.size
  unless iL == .bvar k && iR == .bvar k && !mL.hasLooseBVars && !mR.hasLooseBVars &&
      memKey mL == memKey mE do
    return none
  let mut subst : Array Expr := #[aE]
  for dom in premDoms do
    let p := if dom.hasLooseBVars then dom.instantiateRev subst else dom
    unless ← isProp p do return none
    let some h ← discharge F cache p | return some (.error (some p))
    subst := subst.push h
  let rhsE := mkApp mR aE
  let pf := mkAppN f.proof subst
  let pf ← if mL == mE then pure pf else mkExpectedTypeHint pf (mkNatEq e rhsE)
  return some (.ok (rhsE, pf))

private def applyFrame (F : Facts) (cache : IO.Ref Cache) (f : Frame) (e : Expr) :
    MetaM (Except (Option Expr) (Expr × Expr)) := do
  if let some res ← applyFrameDirect? F cache f e then return res
  withNewMCtxDepth do
    let (xs, _, body) ← forallMetaTelescope f.type
    let some (_, lhs, rhs) := body.cleanupAnnotations.eq? | return .error none
    let .app mE earg := e.cleanupAnnotations | return .error none
    if ← matchReadExpr lhs e mE earg then
      return ← withDischargedMVars F cache f.proof xs fun pf => do
        let rhs' ← instantiateMVars rhs
        return .ok (rhs', ← mkExpectedTypeHint pf (← mkEq e rhs'))
    -- Special case: `lhs` is `mL (base + ?k)` and `e` is `mE base` (`?k := 0`, `Nat.add_zero`).
    let .app mL larg := lhs.cleanupAnnotations | return .error none
    unless larg.isAppOfArity ``HAdd.hAdd 6 do return .error none
    let k := larg.getArg! 5
    unless k.isMVar do return .error none
    unless ← sameMemMap mL mE do return .error none
    unless ← withReducible (isDefEq (larg.getArg! 4) earg) do return .error none
    k.mvarId!.assign (mkNatLit 0)
    withDischargedMVars F cache f.proof xs fun pfRaw => do
      let .app rfn _ := (← instantiateMVars rhs).cleanupAnnotations | return .error none
      let lhsZero := mkApp (mkConst ``Nat.add_zero) earg
      let p1 ← mkCongrArg mE (← mkEqSymm lhsZero)
      let p3 ← mkCongrArg rfn lhsZero
      let pf ← mkEqTrans p1 (← mkEqTrans (← mkExpectedTypeHint pfRaw
        (mkNatEq (mkApp mE (mkNatAdd earg (mkNatLit 0)))
          (mkApp rfn (mkNatAdd earg (mkNatLit 0))))) p3)
      return .ok (mkApp rfn earg, ← mkExpectedTypeHint pf (mkNatEq e (mkApp rfn earg)))

private def applyExecFrame (F : Facts) (cache : IO.Ref Cache) (ef : Frame) :
    MetaM (Except (Option Expr) (Expr × Expr)) := do
  match ef.type.cleanupAnnotations with
  | .forallE _ p body _ =>
    if !body.hasLooseBVars && !p.hasLooseBVars then
      if let some (α, _, rhs) := body.cleanupAnnotations.eq? then
        if ← isMemType α then
          if ← isProp p then
            let some h ← discharge F cache p | return .error (some p)
            return .ok (rhs, mkApp ef.proof h)
  | _ =>
    if let some (α, _, rhs) := ef.type.cleanupAnnotations.eq? then
      if ← isMemType α then return .ok (rhs, ef.proof)
  withNewMCtxDepth do
    let (xs, _, body) ← forallMetaTelescope ef.type
    let some (α, _, rhs) := body.cleanupAnnotations.eq? | return .error none
    unless ← isMemType α do return .error none
    withDischargedMVars F cache ef.proof xs fun pf => return .ok (← instantiateMVars rhs, pf)

private def recordStuck (cache : IO.Ref Cache) (e : Expr)
    (failed : Array (MessageData × Expr)) : MetaM Unit :=
  cache.modify fun st =>
    match st.stuck.findIdx? (·.1 == e) with
    | none => { st with stuck := st.stuck.push (e, failed) }
    | some idx =>
      if failed.isEmpty then st
      else
        let merged := failed.foldl (init := st.stuck[idx]!.2) fun acc item =>
          if acc.any (·.2 == item.2) then acc else acc.push item
        { st with stuck := st.stuck.set! idx (e, merged) }

private def clearEmptyStuck (cache : IO.Ref Cache) (e : Expr) : MetaM Unit :=
  cache.modify fun st =>
    { st with stuck := st.stuck.filter fun (ex, failed) => !(ex == e && failed.isEmpty) }

private def stepWriteCore (F : Facts) (cache : IO.Ref Cache) (m a b v nextRead : Expr)
    (mkSelf : MetaM Expr) (mkOfNe : Expr → MetaM Expr) (mkOfEq : Expr → MetaM Expr) :
    MetaM (Except (MessageData × Expr) (Option (Expr × Expr × Bool))) := do
  let read := mkApp m a
  if ← defeqReducible a b then
    return .ok (some (v, ← mkExpectedTypeHint (← mkSelf) (mkNatEq read v), true))
  let neProp := mkNatNe a b
  if let some hne ← discharge F cache neProp then
    return .ok (some (nextRead, ← mkExpectedTypeHint (← mkOfNe hne) (mkNatEq read nextRead), false))
  if let some heq ← discharge F cache (mkNatEq a b) then
    return .ok (some (v, ← mkExpectedTypeHint (← mkOfEq heq) (mkNatEq read v), true))
  return .error (m!"write at {b}", neProp)

private def stepWrite? (F : Facts) (cache : IO.Ref Cache) (m a : Expr) :
    MetaM (Except (MessageData × Expr) (Option (Expr × Expr × Bool))) := do
  let m' := m.cleanupAnnotations
  if let some (d, _) := dataMemParts? m' then
    let_expr Data.write r' x b v := d.cleanupAnnotations | return .ok none
    let nxt := mkApp (mkApp2 (mkConst ``Data.mem) r' x) a
    return ← stepWriteCore F cache m a b v nxt
      (pure (mkApp4 (mkConst ``Data.write_mem_self) r' x b v))
      (fun hne => pure (mkAppN (mkConst ``Data.write_mem_of_ne) #[r', x, b, a, hne, v]))
      (fun heq => pure (mkAppN (mkConst ``Data.write_mem_of_eq) #[r', x, b, a, heq, v]))
  if isNatUpdate m' then
    let args := m'.getAppArgs
    let mkSelf := mkAppOptM ``Function.update_self
      #[some args[0]!, some args[1]!, some args[2]!, some args[4]!, some args[5]!, some args[3]!]
    return ← stepWriteCore F cache m a args[4]! args[5]! (mkApp args[3]! a) mkSelf
      (fun hne => mkAppOptM ``Function.update_of_ne
        #[some args[0]!, some args[1]!, some args[2]!, some a, some args[4]!, some hne,
          some args[5]!, some args[3]!])
      (fun heq => do mkEqTrans (← mkCongrArg m' heq) (← mkSelf))
  return .ok none

/-! ## Whole-memory bidirectional BFS -/

/-- Try to connect two whole memory expressions `m₁ m₂ : ℕ → ℕ` using `Data.set`, `Data.comap`,
`Data.extend`, `Data.havoc`, `let`-bindings, `unfoldDefs`, `WholeEq`, and `ExecFrame` (`J.mem_eq`).
Returns a proof of `m₁ = m₂`. -/
def findWholeMemEq? (F : Facts) (cache : IO.Ref Cache) (m₁ m₂ : Expr) : MetaM (Option Expr) := do
  let expand (root : Expr) : MetaM (Array (Expr × Expr) × Std.HashMap Expr (Expr × Expr)) := do
    let initProof ← mkEqRefl root
    let visRef ← IO.mkRef
      (({} : Std.HashMap Expr (Expr × Expr)).insert (memKey root) (root, initProof))
    let qRef ← IO.mkRef #[(root, initProof)]
    let mut idx := 0
    repeat
      let q ← qRef.get
      if idx ≥ q.size then break
      if (← visRef.get).size ≥ 64 then break
      let (cur, pCur) := q[idx]!
      idx := idx + 1
      let mCanon := canonMem cur
      let key := memKey cur
      let push (nxt stepPf : Expr) : MetaM Unit := do
        let nKey := memKey nxt
        if (← visRef.get).contains nKey then return
        let pNew ← mkEqTrans pCur (← mkExpectedTypeHint stepPf (← mkEq cur nxt))
        visRef.modify (·.insert nKey (nxt, pNew))
        qRef.modify (·.push (nxt, pNew))
      if let some (nxt, pf) ← stepHavocMem? mCanon then push nxt pf
      if let some nxt ← stepStateDef? F.unfoldDefs mCanon then push nxt (← mkEqRefl cur)
      let weqs := (F.wholeEqs.getD key #[]).reverse
      for we in weqs do if we.forward then push we.rhs we.proof
      let mut failed : Array (MessageData × Expr) := #[]
      for ef in (F.execFrames.getD key #[]).reverse do
        if let some mTgt := ef.targetMem? then
          if (← visRef.get).contains (memKey mTgt) then continue
        match ← applyExecFrame F cache ef with
        | .ok (rhs, pf) => push rhs pf
        | .error (some p) => failed := failed.push (ef.name, p)
        | .error none => pure ()
      if !failed.isEmpty then recordStuck cache cur failed
      for we in weqs do if !we.forward then push we.rhs we.proof
    return (← qRef.get, ← visRef.get)
  if !m₁.hasExprMVar && !m₂.hasExprMVar then
    if ← withReducible (isDefEq m₁ m₂) then return some (← mkEqRefl m₁)
  let (q₁, v₁) ← expand m₁
  if let some (mHit, p₁) := v₁[memKey m₂]? then
    if ← isDefEq mHit m₂ then return some (← mkExpectedTypeHint p₁ (← mkEq m₁ m₂))
  let (q₂, _) ← expand m₂
  let join (pA pB : Expr) := do mkExpectedTypeHint (← mkEqTrans pA (← mkEqSymm pB)) (← mkEq m₁ m₂)
  for (mB, pB) in q₂ do
    if let some (mA, pA) := v₁[memKey mB]? then
      if ← isDefEq mA mB then return some (← join pA pB)
  for (mA, pA) in q₁ do
    for (mB, pB) in q₂ do
      if !mA.hasExprMVar && !mB.hasExprMVar then
        if ← withReducible (isDefEq mA mB) then
          return some (← join pA pB)
  return none

/-! ## Two-phase read BFS and deferred slice/cell matching -/

private structure Reach where
  reads : Std.HashMap Expr (Expr × Expr) := {}
  readList : Array (Expr × Expr × Expr × Expr) := #[]
  values : Array (Expr × Expr) := #[]

private structure BFSState where
  reach : Reach
  advanced : Array Bool
  failed : Array (Array (MessageData × Expr))

private def readKey (m a : Expr) : Expr :=
  mkApp (memKey m) a.cleanupAnnotations

private def checkTarget? (start : Expr) (target? : Option Expr) (e pf : Expr) :
    MetaM (Option Expr) := do
  let some tgt := target? | return none
  if ← withReducible (isDefEq e tgt) then return some (← mkExpectedTypeHint pf (mkNatEq start tgt))
  return none

private def pushReachRead (start : Expr) (target? : Option Expr) (m' a' nxt pTotal : Expr)
    (r : Reach) : MetaM (Option Expr × Reach × Bool) := do
  let k := readKey m' a'
  if r.reads.contains k then return (none, r, false)
  if let some hit ← checkTarget? start target? nxt pTotal then return (some hit, r, false)
  return (none, { r with
    reads := r.reads.insert k (nxt, pTotal)
    readList := r.readList.push (m', a', nxt, pTotal) }, true)

private def pushReachVal (F : Facts) (start : Expr) (target? : Option Expr) (pCur v stepPf : Expr)
    (r : Reach) : MetaM (Option Expr × Reach × Bool) := do
  let pTotal ← mkEqTrans pCur stepPf
  if let some hit ← checkTarget? start target? v pTotal then return (some hit, r, false)
  if let some (m', a') := readMem? F v then
    return ← pushReachRead start target? m' a' v pTotal r
  return (none, { r with values := r.values.push (v, pTotal) }, false)

private def matchingCellVals (F : Facts) (cache : IO.Ref Cache) (m a : Expr) (arith : Bool) :
    MetaM (Array (Expr × Expr)) := do
  let mut hits : Array (Expr × Expr) := #[]
  let read := mkApp m a
  for cv in (F.cellVals.getD (memKey m) #[]).reverse do
    let isExact ← defeqReducible a cv.addr
    if !arith then
      if isExact then
        hits := hits.push (cv.val, ← mkExpectedTypeHint cv.proof (← mkEq read cv.val))
    else if !isExact then
      if let some heq ← discharge F cache (← mkEq a cv.addr) then
        let pf ← mkEqTrans (← mkCongrArg m heq)
          (← mkExpectedTypeHint cv.proof (← mkEq (mkApp m cv.addr) cv.val))
        hits := hits.push (cv.val, pf)
  return hits

private def matchingSliceVals (F : Facts) (cache : IO.Ref Cache) (m a : Expr) :
    MetaM (Array (Expr × Expr) × Array (MessageData × Expr)) := do
  let mut hits : Array (Expr × Expr) := #[]
  let mut failed : Array (MessageData × Expr) := #[]
  let read := mkApp m a
  for sv in (F.sliceVals.getD (memKey m) #[]).reverse do
    let res ← withNewMCtxDepth do
      let (xs, _, body) ← forallMetaTelescope sv.type
      let some (_, lhs, rhs) := body.cleanupAnnotations.eq? | return Except.error none
      unless ← matchReadExpr lhs read m a do return Except.error none
      withDischargedMVars F cache sv.proof xs fun pf => do
        let rhs' ← instantiateMVars rhs
        return .ok (rhs', ← mkExpectedTypeHint pf (← mkEq read rhs'))
    match res with
    | .ok hit => hits := hits.push hit
    | .error (some p) => failed := failed.push (sv.name, p)
    | .error none => pure ()
  return (hits, failed)

/-- Core two-phase BFS loop over `reach.readList` starting from index `startIdx`: exhausts cheap
edges (`CellVal` exact match, `Data.havoc`, `WholeEq`, `stepStateDef?`, `stepWrite?`) before
pointwise `Frame`s, `ExecFrame`s, and polymorphic pattern frames. -/
private def runReadBFS (F : Facts) (cache : IO.Ref Cache) (start : Expr)
    (target? : Option Expr) (maxReads : ℕ) (reach : Reach) (startIdx : ℕ) :
    MetaM (Option Expr × Reach) := do
  let stRef ← IO.mkRef ({
    reach
    advanced := Array.replicate reach.readList.size false
    failed := Array.replicate reach.readList.size #[] } : BFSState)
  let markAdv (idx : ℕ) :=
    stRef.modify fun s => { s with advanced := s.advanced.set! idx true }
  let addFail (idx : ℕ) (item : MessageData × Expr) :=
    stRef.modify fun s => { s with failed := s.failed.modify idx (·.push item) }
  let recordRes (res : Option Expr × Reach × Bool) : MetaM (Option Expr) := do
    let (hit?, r', added) := res
    stRef.modify fun st => {
      reach := r'
      advanced := if added then st.advanced.push false else st.advanced
      failed := if added then st.failed.push #[] else st.failed }
    return hit?
  let enqueueVal (pCur v stepPf : Expr) : MetaM (Option Expr) := do
    recordRes (← pushReachVal F start target? pCur v stepPf (← stRef.get).reach)
  let enqueueRead (cur pCur m' a' stepPf : Expr) : MetaM (Option Expr) := do
    let m' := canonMem m'
    let st ← stRef.get
    if st.reach.reads.contains (readKey m' a') then return none
    let nxt := mkApp m' a'
    let pTotal ← mkEqTrans pCur (← mkExpectedTypeHint stepPf (mkNatEq cur nxt))
    recordRes (← pushReachRead start target? m' a' nxt pTotal st.reach)
  let stepWhole (idx : ℕ) (cur pCur mCanon a mNext pf : Expr) : MetaM (Option Expr) := do
    markAdv idx
    if (← stRef.get).reach.reads.contains (readKey mNext a) then return none
    enqueueRead cur pCur mNext a (← mkCongrFun (← mkExpectedTypeHint pf (← mkEq mCanon mNext)) a)
  let stepRhs (idx : ℕ) (cur pCur rhs step : Expr) (isVal : Bool := false) :
      MetaM (Option Expr) := do
    markAdv idx
    let step' ← mkExpectedTypeHint step (mkNatEq cur rhs)
    if isVal then enqueueVal pCur rhs step'
    else match rhs.cleanupAnnotations with
      | .app m' a' => enqueueRead cur pCur m' a' step'
      | _ => enqueueVal pCur rhs step'
  let loop : MetaM (Option Expr) := do
    let mut cheapIdx := startIdx
    let mut frameIdx := startIdx
    repeat
      let size := (← stRef.get).reach.readList.size
      if !(cheapIdx < size || frameIdx < size) || size > maxReads then break
      if cheapIdx < size then
        let idx := cheapIdx
        let (m, a, cur, pCur) := (← stRef.get).reach.readList[idx]!
        cheapIdx := cheapIdx + 1
        let mCanon := canonMem m
        let weqs := (F.wholeEqs.getD (memKey m) #[]).reverse
        let stepWeqs (fwd : Bool) : MetaM (Option Expr) := do
          for we in weqs do
            if we.forward == fwd then
              if let some hit ← stepWhole idx cur pCur mCanon a we.rhs we.proof then return some hit
          return none
        for (v, step) in ← matchingCellVals F cache mCanon a false do
          if let some hit ← stepRhs idx cur pCur v step true then return some hit
        if let some (mNext, pf) ← stepHavocMem? mCanon then
          if let some hit ← stepWhole idx cur pCur mCanon a mNext pf then return some hit
        if let some hit ← stepWeqs true then return some hit
        if let some m' ← stepStateDef? F.unfoldDefs mCanon then
          markAdv idx
          if let some hit ← enqueueRead cur pCur m' a (← mkEqRefl cur) then return some hit
        if let some hit ← stepWeqs false then return some hit
        match ← stepWrite? F cache mCanon a with
        | .ok (some (rhs, step, isVal)) =>
          if let some hit ← stepRhs idx cur pCur rhs step isVal then return some hit
        | .ok none => pure ()
        | .error f => addFail idx f
      else
        let idx := frameIdx
        let (m, a, cur, pCur) := (← stRef.get).reach.readList[idx]!
        frameIdx := frameIdx + 1
        let mCanon := canonMem m
        let mKey := memKey m
        let tryRuleList (fs : Array Frame) (isExec : Bool) : MetaM (Option Expr) := do
          for f in fs do
            if let some mTgt := f.targetMem? then
              if (← stRef.get).reach.reads.contains (readKey mTgt a) then
                markAdv idx
                continue
            let res ← if isExec then applyExecFrame F cache f
              else applyFrame F cache f (mkApp mCanon a)
            match res with
            | .ok (rhs, step) =>
              let hit? ← if isExec then stepWhole idx cur pCur mCanon a rhs step
                else stepRhs idx cur pCur rhs step
              if hit?.isSome then return hit?
            | .error (some p) => addFail idx (f.name, p)
            | .error none => pure ()
          return none
        if let some hit ← tryRuleList (F.frames.getD mKey #[]).reverse false then return some hit
        if let some hit ← tryRuleList (F.execFrames.getD mKey #[]).reverse true then return some hit
        if let some hit ← tryRuleList F.patternFrames false then return some hit
        let stNow ← stRef.get
        let fld := stNow.failed[idx]!
        if !stNow.advanced[idx]! ||
            (!fld.isEmpty && stNow.reach.readList.size == frameIdx &&
              stNow.reach.values.isEmpty) then
          recordStuck cache cur fld
    return none
  return (← loop, (← stRef.get).reach)

/-- Deferred pass over `reach.readList`: quantified `SliceVal` equations, then arithmetic
`CellVal` address matches, resuming two-phase BFS whenever a new tracked read is enqueued. -/
private def expandDeferredVals (F : Facts) (cache : IO.Ref Cache) (start : Expr)
    (reach : Reach) (target? : Option Expr := none) (maxReads : ℕ := 64) :
    MetaM (Option Expr × Reach) := do
  let rRef ← IO.mkRef reach
  let applyHits (cur pCur : Expr) (hits : Array (Expr × Expr)) : MetaM (Option Expr) := do
    for (v, step) in hits do
      let (hit?, r', _) ← pushReachVal F start target? pCur v
        (← mkExpectedTypeHint step (mkNatEq cur v)) (← rRef.get)
      rRef.set r'
      if hit?.isSome then return hit?
    if !hits.isEmpty then clearEmptyStuck cache cur
    return none
  let loop : MetaM (Option Expr) := do
    let mut defIdx := 0
    repeat
      let curSize := (← rRef.get).readList.size
      if defIdx ≥ curSize || curSize > maxReads then break
      for i in [defIdx:curSize] do
        let (m, a, cur, pCur) := (← rRef.get).readList[i]!
        let (sliceHits, sliceFailed) ← matchingSliceVals F cache (canonMem m) a
        if let some hit ← applyHits cur pCur sliceHits then return some hit
        if sliceHits.isEmpty && !sliceFailed.isEmpty then recordStuck cache cur sliceFailed
      for i in [defIdx:curSize] do
        let (m, a, cur, pCur) := (← rRef.get).readList[i]!
        let hits ← matchingCellVals F cache (canonMem m) a true
        if let some hit ← applyHits cur pCur hits then return some hit
      defIdx := curSize
      if (← rRef.get).readList.size > curSize then
        let (hit?, r') ← runReadBFS F cache start target? maxReads (← rRef.get) curSize
        rRef.set r'
        if hit?.isSome then return hit?
    return none
  return (← loop, ← rRef.get)

private def exploreRead (F : Facts) (cache : IO.Ref Cache) (m₀ a₀ : Expr)
    (target? : Option Expr := none) (maxReads : ℕ := 64) (runDeferred : Bool := true) :
    MetaM (Option Expr × Reach) := do
  let start := mkApp m₀ a₀
  let initPf ← mkEqRefl start
  let initReach : Reach := {
    reads := ({} : Std.HashMap Expr (Expr × Expr)).insert (readKey m₀ a₀) (start, initPf)
    readList := #[(m₀, a₀, start, initPf)] }
  let (hit?, reach) ← runReadBFS F cache start target? maxReads initReach 0
  if hit?.isSome || !runDeferred then return (hit?, reach)
  expandDeferredVals F cache start reach target? maxReads

/-! ## Nat-equality solver, compound `simp` step, and diagnostic target -/

private def solveReadVsExpr? (F : Facts) (cache : IO.Ref Cache) (m a other : Expr) :
    MetaM (Option Expr) := do
  let read := mkApp m a
  let target? := if other.hasExprMVar then none else some other
  let matchValues (r : Reach) : MetaM (Option Expr) := do
    if other.cleanupAnnotations.isMVar || !other.hasExprMVar then
      for (v, p) in r.values do
        if ← isDefEq v other then return some (← mkExpectedTypeHint p (mkNatEq read other))
    return none
  let (hit?, r) ← exploreRead F cache m a (target? := target?) (runDeferred := false)
  if let some pf := hit? then return some pf
  if let some pf ← matchValues r then return some pf
  let (hit2?, r) ← expandDeferredVals F cache read r (target? := target?)
  if let some pf := hit2? then return some pf
  if let some pf ← matchValues r then return some pf
  if !other.hasExprMVar then
    for (v, p) in r.values do
      if let some hv ← discharge F cache (mkNatEq v other) then return some (← mkEqTrans p hv)
    for (_, _, e, p) in r.readList do
      if ← isDefEq e other then return some (← mkExpectedTypeHint p (mkNatEq read other))
  return none

/-- Try to connect two `ℕ` expressions `lhs` and `rhs` when at least one is a memory read. -/
def solveNatEq? (F : Facts) (cache : IO.Ref Cache) (lhs rhs : Expr) : MetaM (Option Expr) := do
  let lhs0 := lhs
  let rhs0 := rhs
  let lhs ← unfoldHeadDefs F.unfoldDefs lhs
  let rhs ← unfoldHeadDefs F.unfoldDefs rhs
  let finish (pf : Expr) : MetaM (Option Expr) :=
    return some (← mkExpectedTypeHint pf (mkNatEq lhs0 rhs0))
  if !lhs.hasExprMVar && !rhs.hasExprMVar then
    if ← isDefEq lhs rhs then return ← finish (← mkEqRefl lhs)
  let meetValues (rL rR : Reach) : MetaM (Option Expr) := do
    for (v1, p1) in rL.values do
      for (v2, p2) in rR.values do
        if !v1.hasExprMVar && !v2.hasExprMVar then
          if ← isDefEq v1 v2 then
            return some (← mkEqTrans p1 (← mkEqSymm p2))
    return none
  let meetReads (rL rR : Reach) : MetaM (Option Expr) := do
    let tryAddrMatch (m1 a1 p1 a2 p2 : Expr) : MetaM (Option Expr) := do
      if ← defeqReducible a1 a2 then
        let p1' ← mkExpectedTypeHint p1 (mkNatEq lhs (mkApp m1 a1))
        let p2' ← mkExpectedTypeHint p2 (mkNatEq rhs (mkApp m1 a1))
        return some (← mkEqTrans p1' (← mkEqSymm p2'))
      if let some ha ← discharge F cache (mkNatEq a1 a2) then
        let mC := canonMem m1
        let p1' ← mkExpectedTypeHint p1 (mkNatEq lhs (mkApp mC a1))
        let p2' ← mkExpectedTypeHint p2 (mkNatEq rhs (mkApp mC a2))
        return some (← mkEqTrans p1' (← mkEqTrans (← mkCongrArg mC ha) (← mkEqSymm p2')))
      return none
    for (m1, a1, _, p1) in rL.readList do
      for (m2, a2, _, p2) in rR.readList do
        let eqMem ← if memKey m1 == memKey m2 then pure true
          else if !m1.hasExprMVar && !m2.hasExprMVar then
            withReducible (isDefEq (canonMem m1) (canonMem m2))
          else pure false
        if eqMem then
          if let some pf ← tryAddrMatch m1 a1 p1 a2 p2 then return some pf
    if lhs.hasExprMVar || rhs.hasExprMVar then
      for (m1, a1, _, p1) in rL.readList do
        for (m2, a2, _, p2) in rR.readList do
          if (m1.hasExprMVar != m2.hasExprMVar) &&
              !m1.cleanupAnnotations.isMVar && !m2.cleanupAnnotations.isMVar then
            let sPair ← saveState
            if ← withReducible (isDefEq (canonMem m1) (canonMem m2)) then
              if let some pf ← tryAddrMatch (← instantiateMVars m1) (← instantiateMVars a1) p1
                  (← instantiateMVars a2) p2 then
                return some pf
            sPair.restore
    return none
  match readMem? F lhs, readMem? F rhs with
  | some (mL, aL), some (mR, aR) =>
    let tgtR? := if rhs.hasExprMVar then none else some rhs
    let tgtL? := if lhs.hasExprMVar then none else some lhs
    let meet (rL rR : Reach) (tryReads : Bool) : MetaM (Option Expr) := do
      if tryReads then if let some pf ← meetReads rL rR then return some pf
      meetValues rL rR
    let (hit?, rL) ← exploreRead F cache mL aL (target? := tgtR?) (runDeferred := false)
    if let some pf := hit? then return ← finish pf
    let (hitR?, rR) ← exploreRead F cache mR aR (target? := tgtL?) (runDeferred := false)
    if let some pf := hitR? then return ← finish (← mkEqSymm pf)
    if let some pf ← meet rL rR true then return ← finish pf
    let nL := rL.readList.size
    let nR := rR.readList.size
    let (hitL2?, rL) ← expandDeferredVals F cache (mkApp mL aL) rL (target? := tgtR?)
    if let some pf := hitL2? then return ← finish pf
    let (hitR2?, rR) ← expandDeferredVals F cache (mkApp mR aR) rR (target? := tgtL?)
    if let some pf := hitR2? then return ← finish (← mkEqSymm pf)
    if let some pf ← meet rL rR (rL.readList.size > nL || rR.readList.size > nR) then
      return ← finish pf
    return none
  | some (mL, aL), none =>
    if let some pf ← solveReadVsExpr? F cache mL aL rhs then finish pf else pure none
  | none, some (mR, aR) =>
    if let some pf ← solveReadVsExpr? F cache mR aR lhs then finish (← mkEqSymm pf) else pure none
  | none, none => return none

/-- Single-path `simp` step used when memory reads/maps occur *inside* a compound expression
(e.g. `some (y.mem a) = some (x.mem a)` or `TableRep ... y.mem`). -/
def frameSimpStep (F : Facts) (cache : IO.Ref Cache) (e : Expr) : SimpM Simp.Step := do
  let isMem ← if isTrackedMem F e then isMemType (← inferType e) else pure false
  if isMem then
    let mut cur := e
    let mut proof? : Option Expr := none
    let mut visited : Std.HashSet Expr := {}
    let mut changed := false
    let stepEq (cur : Expr) (proof? : Option Expr) (nxt pf : Expr) :
        MetaM (Expr × Option Expr) := do
      let h ← mkExpectedTypeHint pf (← mkEq cur nxt)
      return (nxt, some (← match proof? with | none => pure h | some p => mkEqTrans p h))
    repeat
      let k := canonMem cur
      if k != cur.cleanupAnnotations then
        cur := k
        changed := true
      let mK := memKey cur
      if visited.contains mK then break
      visited := visited.insert mK
      if let some (nxt, pf) ← stepHavocMem? cur then
        (cur, proof?) ← stepEq cur proof? nxt pf
        continue
      if let some we := (F.wholeEqs.getD mK #[]).reverse.find? (·.forward) then
        (cur, proof?) ← stepEq cur proof? we.rhs we.proof
        continue
      if let some (rhs, pf) ← (F.execFrames.getD mK #[]).reverse.findSomeM? fun ef => do
          match ← applyExecFrame F cache ef with
          | .ok p => return some p
          | .error _ => return none then
        (cur, proof?) ← stepEq cur proof? rhs pf
        continue
      if let some nxt ← stepStateDef? F.unfoldDefs cur then
        cur := nxt
        changed := true
        continue
      break
    return if proof?.isNone && !changed then .continue else .visit { expr := cur, proof? }
  let some (m, a) := readMem? F e | return .continue
  let (_, r) ← exploreRead F cache m a
  if let some (v, pf) := r.values[0]? then return .done { expr := v, proof? := some pf }
  if !r.readList.isEmpty then
    let (lastM, lastA, lastE, lastPf) := r.readList.back!
    let canonE := mkApp (canonMem lastM) lastA
    if canonE != e then
      let pf ← if canonE == lastE then pure lastPf else mkExpectedTypeHint lastPf (← mkEq e canonE)
      return .done { expr := canonE, proof? := some pf }
  return .continue

/-- Return the furthest value or read reached from `e` for failure-diagnostic reporting. -/
def bestReadTarget (F : Facts) (cache : IO.Ref Cache) (e : Expr) : MetaM Expr := do
  let some (m, a) := readMem? F e | return e
  let (_, r) ← exploreRead F cache m a
  if let some (v, _) := r.values[0]? then return v
  let (_, _, v, _) := r.readList.back!
  return v

end Cslib.WordRAM.MemFrame

end
