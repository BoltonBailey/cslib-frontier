/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, beside `Mathlib/Tactic/Linarith/Preprocessing.lean`)

public import CslibFrontier.Init
public import Mathlib.Tactic.Linarith

/-!
# Casting numeric comparisons for `linarith`

A real-valued bound often rests on facts proved in `ℕ`, `ℤ`, `ℚ`, `ℚ≥0`, or `ℝ≥0`:
`hk : k < n`, `hcut : c ≤ a + b`, `hq : q₁ ≤ q₂`, `hr : r₁ < r₂`.
`linarith` casts `ℕ` facts to `ℤ` and no further (and only handles `ℝ≥0` when
`Mathlib.Tactic.Linarith.NNRealPreprocessor` is imported), so a goal in `ℝ` does not see them,
and each one is restated in `ℝ` by hand first:

```lean
have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
have hcut' : (c : ℝ) ≤ a + b := by exact_mod_cast hcut
linarith
```

`cast_linarith` is `linarith` with one more preprocessing step: every comparison in `ℕ`, `ℤ`, `ℚ`,
`ℚ≥0`, or `ℝ≥0` among the hypotheses and the supplied terms is also cast into each ordered field
in which the problem has a comparison (`ℝ≥0` into `ℝ`, and `ℚ` only into fields other than `ℚ`),
and the casts are pushed to the leaves with `push_cast`. A strict comparison `a < b` of natural
numbers or integers is first strengthened to `a + 1 ≤ b`, which the field no longer knows.
`linarith` itself then adds `0 ≤ (x : K)` for each cast natural number `x`. The comparisons
already in the field, the negated goal among them, have their casts pushed to the leaves as well,
so `↑(a + b)` and `↑a + ↑b` are one sum and a `push_cast` before the call is not needed. The
example above becomes `cast_linarith [hk, hcut]`, or with a scoped hypothesis list,
`cast_linarith only [hk, hcut]`.

`cast_nlinarith` is the same step in front of `nlinarith`.

## Main definitions

* `Mathlib.Tactic.Linarith.castToField`: the preprocessor.
* `cast_linarith`, `cast_nlinarith`: `linarith` and `nlinarith` with the preprocessor, taking the
  same arguments (`!`, a configuration, `only`, a list of terms).

## Implementation notes

The fields are the types, other than `ℕ`, `ℤ`, `ℚ≥0`, and `ℝ≥0`, of the comparisons that reach the
preprocessor (the negated goal among them) and that are linearly ordered fields. `ℝ≥0` support
references `NNReal` by constant name so this module does not import `Mathlib.Basic.Real.Basic` or
`Mathlib.Basic.NNReal.Defs`. Original facts are kept by `castToField`, so `linarith`'s own cast to
`ℤ` still applies when `castToField` is used as a standalone preprocessor. When `cast_linarith` or
`cast_nlinarith` runs with the default preprocessor list, it first runs a target-field fast path
producing the target-field comparison list in the exact forward order expected by `linarith`
without redundant `ℕ → ℤ` lifting, non-target equalities, or per-fact typeclass synthesis, falling
back cleanly to the full `linarith` pipeline whenever needed.

A cast term is compared with the other atoms up to reducible defeq, as in `linarith`. A local
definition `x := (n : ℝ)` made with `set` unfolds at that transparency, so `x` and the cast
`(n : ℝ)` are the same atom.
-/

public meta section

namespace Mathlib.Tactic.Linarith

open Lean Meta Elab Tactic

/-- Non-throwing comparison parser returning `(rel, type, leOrLtInst?, lhs, rhs)` while avoiding
`observing?` state saves and error formatting. -/
private def parseIneq? (e : Expr) :
    MetaM (Option (Ineq × Expr × Option Expr × Expr × Expr)) := do
  let e ← if e.hasExprMVar then instantiateMVars e else pure e
  if let some r := matchIneq e.consumeMData then
    return some r
  return matchIneq (← whnfR e).consumeMData
where
  matchIneq (e : Expr) : Option (Ineq × Expr × Option Expr × Expr × Expr) :=
    match e.getAppFnArgs with
    | (``Eq, #[α, a, b]) => some (.eq, α, none, a, b)
    | (``LE.le, #[α, inst, a, b]) => some (.le, α, some inst, a, b)
    | (``LT.lt, #[α, inst, a, b]) => some (.lt, α, some inst, a, b)
    | (``GE.ge, #[α, inst, a, b]) => some (.le, α, some inst, b, a)
    | (``GT.gt, #[α, inst, a, b]) => some (.lt, α, some inst, b, a)
    | _ => none

/-- Check whether parsed relation instance `inst?` matches canonical `leInst`/`ltInst`. -/
private def instCompat (rel : Ineq) (leInst ltInst : Expr) (inst? : Option Expr) :
    MetaM Bool := do
  match rel, inst? with
  | .eq, none => return true
  | .le, some inst => if inst == leInst then return true else isDefEq inst leInst
  | .lt, some inst => if inst == ltInst then return true else isDefEq inst ltInst
  | _, _ => return false

/-- Source numeric types that `castToField` lifts into ordered fields. -/
private inductive SrcKind where
  | nat | int | rat | nnrat | nnreal | other
  deriving BEq

private def classifySrcConst (e : Expr) : SrcKind :=
  match e with
  | .const ``Nat _ => .nat
  | .const ``Int _ => .int
  | .const ``Rat _ => .rat
  | .const ``NNRat _ => .nnrat
  | .const `NNReal _ => .nnreal
  | _ => .other

private def classifySrc (α : Expr) : MetaM (SrcKind × Expr) := do
  let k := classifySrcConst α
  if k != .other then return (k, α)
  let α' := (← whnfR α).cleanupAnnotations
  return (classifySrcConst α', α')

/-- Metadata for a linearly ordered target field `K`. -/
private structure FieldInfo where
  type : Expr
  isRat : Bool
  isReal : Bool

/-- Whether `K` is a linearly ordered field, returning its cached metadata. -/
private def checkOrderedField (K : Expr) : MetaM (Option FieldInfo) := do
  if K.isConstOf ``Nat || K.isConstOf ``Int || K.isConstOf ``NNRat || K.isConstOf `NNReal then
    return none
  if K.isSort || K.isForall then
    return none
  try
    let some _ ← synthInstance? (← mkAppM ``Field #[K]) | return none
    let some _ ← synthInstance? (← mkAppM ``LinearOrder #[K]) | return none
    let some _ ← synthInstance? (← mkAppOptM ``IsStrictOrderedRing #[K, none, none]) | return none
    let Kw := (← whnfR K).cleanupAnnotations
    return some { type := K, isRat := Kw.isConstOf ``Rat, isReal := Kw.isConstOf `Real }
  catch _ => return none

/-- Whether `n` is one of the numeric cast constants pushed by `castToField`. -/
private def isCastConst (n : Name) : Bool :=
  n == ``Nat.cast || n == ``Int.cast || n == ``Rat.cast || n == ``NNRat.cast ||
    n == `NNReal.toReal

/-- DAG-memoized syntactic check for whether `e` may be changed by `push_cast`. Used only inside
the fallback-guarded fast path so already-pushed bare `fvar` casts skip `simp`. -/
private def hasPushableCast (isRatTarget : Bool) (e : Expr) : Bool :=
  (e.findExt? fun sub =>
    match sub with
    | .letE .. | .proj .. => .found
    | .const n _ => if isCastConst n then .found else .done
    | .app fn arg =>
      if fn.isLambda then .found
      else match sub with
        | .app (.app (.app (.const n _) _) _) _ =>
          if n == ``Nat.cast || n == ``Int.cast || n == ``NNRat.cast then
            if arg.isFVar then .done else .found
          else if n == ``Rat.cast then
            if isRatTarget || !arg.isFVar then .found else .done
          else .visit
        | .app (.const `NNReal.toReal _) _ =>
          if arg.isFVar then .done else .found
        | _ => .visit
    | _ => .visit).isSome

/-- Shared lazy `push_cast` state threaded across simplifications in one local context. -/
private structure PushCastState where
  ctx? : Option (Simp.Context × Simp.Methods) := none
  state : Simp.State := {}

private def PushCastState.simplify (st : PushCastState) (prop : Expr) :
    MetaM (Simp.Result × PushCastState) := do
  let (ctx, methods, st) ← match st.ctx? with
    | some (c, m) => pure (c, m, st)
    | none =>
      let some ext ← getSimpExtension? `push_cast | throwError "the simp set `push_cast` is missing"
      let ctx ← Simp.mkContext { failIfUnchanged := false } (simpTheorems := #[← ext.getTheorems])
      let methods := Simp.mkDefaultMethodsCore #[]
      pure (ctx, methods, { st with ctx? := some (ctx, methods) })
  let (r, simpSt) ← profileitM Exception "simp" (← getOptions) <|
    Simp.mainCore prop ctx { st.state with numSteps := 0 } methods
  return (r, { st with state := simpSt })

/-- Check that a post-`push_cast` comparison kept the expected type and `LE`/`LT` instance. -/
private def sameIneqTypeAndInst (expectedTy : Expr) (rel : Ineq) (inst? : Option Expr)
    (rel' : Ineq) (α' : Expr) (inst'? : Option Expr) : MetaM Bool := do
  unless rel' == rel do return false
  let tyOk ← if α' == expectedTy then pure true else isDefEq α' expectedTy
  unless tyOk do return false
  match inst?, inst'? with
  | none, none => return true
  | some i0, some i1 => if i0 == i1 then return true else isDefEq i0 i1
  | _, _ => return false

/-- Apply `push_cast` to `pf : prop` (`a rel b`), threading `PushCastState`. When `useFastSkip`
is `true` (used only inside the fallback-guarded fast path), skips `simp` when neither side matches
`hasPushableCast`. Verifies the simplified comparison preserves `expectedTy` and `LE`/`LT` instance.
Returns `(pf', rel', inst'?, a', b', st')`. -/
private def pushCastsFast (st : PushCastState) (useFastSkip isRatTarget : Bool)
    (expectedTy pf prop : Expr) (rel : Ineq) (inst? : Option Expr) (a b : Expr) :
    MetaM (Expr × Ineq × Option Expr × Expr × Expr × PushCastState) := do
  if useFastSkip && !hasPushableCast isRatTarget a && !hasPushableCast isRatTarget b then
    return (pf, rel, inst?, a, b, st)
  try
    let (r, st') ← st.simplify prop
    let (pf', prop') ← Zify.applySimpResultToProp' pf prop r
    if let some (rel', α', inst'?, a', b') ← parseIneq? prop' then
      if ← sameIneqTypeAndInst expectedTy rel inst? rel' α' inst'? then
        return (pf', rel', inst'?, a', b', st')
    return (pf, rel, inst?, a, b, st')
  catch _ =>
    return (pf, rel, inst?, a, b, st)

/-- Pre-synthesized proof templates for casting comparisons from one source type into `K`,
each abstracted over `#[a, b, h]`, together with the canonical source `LE`/`LT` instances. -/
private structure SrcCaster where
  leInst : Expr
  ltInst : Expr
  eqTmpl : Expr
  leTmpl : Expr
  ltTmpl : Expr

private def SrcCaster.apply? (sc : SrcCaster) (rel : Ineq) (inst? : Option Expr)
    (a b pf : Expr) : MetaM (Option Expr) := do
  unless ← instCompat rel sc.leInst sc.ltInst inst? do return none
  let tmpl := match rel with | .eq => sc.eqTmpl | .le => sc.leTmpl | .lt => sc.ltTmpl
  return some (tmpl.instantiateRev #[a, b, pf])

/-- Build per-source casting templates once per `(field, kind)` via `mkAppM` (zero positional
argument slicing), recording the exact synthesized source `LE`/`LT` instances. -/
private def mkSrcCaster? (info : FieldInfo) (kind : SrcKind) : MetaM (Option SrcCaster) := do
  let K := info.type
  let srcTy? : Option Expr := match kind with
    | .nat => some (mkConst ``Nat)
    | .int => some (mkConst ``Int)
    | .rat => if info.isRat then none else some (mkConst ``Rat)
    | .nnrat => some (mkConst ``NNRat)
    | .nnreal => if info.isReal then some (mkConst `NNReal) else none
    | .other => none
  let some srcTy := srcTy? | return none
  try
    let leInst ← synthInstance (← mkAppM ``LE #[srcTy])
    let ltInst ← synthInstance (← mkAppM ``LT #[srcTy])
    let mkTmpl (rel : Ineq) (mkPf : Expr → Expr → Expr → MetaM Expr) : MetaM Expr :=
      withLocalDeclD `a srcTy fun a =>
      withLocalDeclD `b srcTy fun b => do
        let relProp ← match rel with
          | .eq => mkAppM ``Eq #[a, b]
          | .le => mkAppOptM ``LE.le #[some srcTy, some leInst, some a, some b]
          | .lt => mkAppOptM ``LT.lt #[some srcTy, some ltInst, some a, some b]
        withLocalDeclD `h relProp fun h => do
          return (← mkPf a b h).abstract #[a, b, h]
    match kind with
    | .nat =>
      let castFn ← mkAppOptM ``Nat.cast #[K, none]
      let mono ← mkAppOptM ``Nat.mono_cast #[K, none, none, none, none]
      let eqTmpl ← mkTmpl .eq fun _ _ h => mkAppM ``congrArg #[castFn, h]
      let leTmpl ← mkTmpl .le fun _ _ h => mkAppM' mono #[h]
      let ltTmpl ← mkTmpl .lt fun a _ h => do
        let monoPf ← mkAppM' mono #[← mkAppM ``Nat.succ_le_of_lt #[h]]
        let castSucc ← mkAppOptM ``Nat.cast_succ #[K, none, some a]
        mkAppM ``_root_.le_of_eq_of_le #[← mkAppM ``Eq.symm #[castSucc], monoPf]
      return some { leInst, ltInst, eqTmpl, leTmpl, ltTmpl }
    | .int =>
      let castFn ← mkAppOptM ``Int.cast #[K, none]
      let mono ← mkAppOptM ``Int.cast_mono #[K, none, none, none, none]
      let eqTmpl ← mkTmpl .eq fun _ _ h => mkAppM ``congrArg #[castFn, h]
      let leTmpl ← mkTmpl .le fun _ _ h => mkAppM' mono #[h]
      let ltTmpl ← mkTmpl .lt fun a b h => do
        let lePf ← mkAppM ``Iff.mpr #[← mkAppOptM ``Int.add_one_le_iff #[some a, some b], h]
        mkAppM' mono #[lePf]
      return some { leInst, ltInst, eqTmpl, leTmpl, ltTmpl }
    | .rat | .nnrat =>
      let (castNm, monoNm, smonoNm) :=
        if kind == .rat then (``Rat.cast, ``Rat.cast_mono, ``Rat.cast_strictMono)
        else (``NNRat.cast, ``NNRat.cast_mono, ``NNRat.cast_strictMono)
      let castFn ← mkAppOptM castNm #[K, none]
      let mono ← mkAppOptM monoNm #[K, none, none, none]
      let smono ← mkAppOptM smonoNm #[K, none, none, none]
      let eqTmpl ← mkTmpl .eq fun _ _ h => mkAppM ``congrArg #[castFn, h]
      let leTmpl ← mkTmpl .le fun _ _ h => mkAppM' mono #[h]
      let ltTmpl ← mkTmpl .lt fun _ _ h => mkAppM' smono #[h]
      return some { leInst, ltInst, eqTmpl, leTmpl, ltTmpl }
    | .nnreal =>
      let eqTmpl ← mkTmpl .eq fun _ _ h => mkAppM ``congrArg #[mkConst `NNReal.toReal, h]
      let leTmpl ← mkTmpl .le fun a b h => do
        mkAppM ``Iff.mpr #[← mkAppOptM `NNReal.coe_le_coe #[some a, some b], h]
      let ltTmpl ← mkTmpl .lt fun a b h => do
        mkAppM ``Iff.mpr #[← mkAppOptM `NNReal.coe_lt_coe #[some a, some b], h]
      return some { leInst, ltInst, eqTmpl, leTmpl, ltTmpl }
    | .other => return none
  catch _ => return none

/-- Per-field lazy cache of `SrcCaster` templates. -/
private structure FieldCasters where
  info : FieldInfo
  cache : Array (SrcKind × Option SrcCaster) := #[]

private def FieldCasters.get (fc : FieldCasters) (kind : SrcKind) :
    MetaM (Option SrcCaster × FieldCasters) := do
  for (k, sc?) in fc.cache do
    if k == kind then return (sc?, fc)
  let sc? ← mkSrcCaster? fc.info kind
  return (sc?, { fc with cache := fc.cache.push (kind, sc?) })

/-- Cast a pre-parsed comparison `(kind, rel, inst?, a, b, pf)` into `fc.info.type`, pushing casts
with shared `PushCastState`. When `useFastSkip` is `true`, skips `simp` when neither side matches
`hasPushableCast`. Verifies source `LE`/`LT` instance compatibility and post-`push_cast` target
type and instance preservation. Returns `(some (pf', rel', inst'?, a', b'), fc', st')`. -/
private def castParsedComparison (fc : FieldCasters) (st : PushCastState) (useFastSkip : Bool)
    (kind : SrcKind) (rel : Ineq) (inst? : Option Expr) (a b pf : Expr) :
    MetaM (Option (Expr × Ineq × Option Expr × Expr × Expr) × FieldCasters × PushCastState) := do
  let (some sc, fc) ← fc.get kind | return (none, fc, st)
  try
    let some castPf ← sc.apply? rel inst? a b pf | return (none, fc, st)
    let prop ← inferType castPf
    let some (outRel, _, outInst?, lhs, rhs) ← parseIneq? prop | return (none, fc, st)
    if useFastSkip && !hasPushableCast fc.info.isRat lhs && !hasPushableCast fc.info.isRat rhs then
      return (some (castPf, outRel, outInst?, lhs, rhs), fc, st)
    let (r, st') ← st.simplify prop
    let (pf', prop') ← Zify.applySimpResultToProp' castPf prop r
    if let some (rel', α', inst'?, a', b') ← parseIneq? prop' then
      if ← sameIneqTypeAndInst fc.info.type outRel outInst? rel' α' inst'? then
        return (some (pf', rel', inst'?, a', b'), fc, st')
      else
        return (some (castPf, outRel, outInst?, lhs, rhs), fc, st')
    else
      return (none, fc, st')
  catch e =>
    trace[linarith] "castToField: could not cast {pf} into {fc.info.type}: {e.toMessageData}"
    return (none, fc, st)

/--
`castToField` casts every comparison in `ℕ`, `ℤ`, `ℚ`, `ℚ≥0`, or `ℝ≥0` into each linearly ordered
field in which the input has a comparison (`ℝ≥0` into `ℝ`, and `ℚ` only into fields other than
`ℚ`), pushing the casts to the leaves. A strict comparison `a < b` of natural numbers or integers
is cast as `(a : K) + 1 ≤ b`. The original comparisons are kept. The casts in the comparisons of
those fields are pushed to the leaves too, so that `↑(a + b)` and `↑a + ↑b` are the same sum.

Run it after `filterComparisons`, so that negated comparisons are already rewritten, and before
`natToInt`, which adds `0 ≤ (x : K)` for the cast natural numbers `x`.
-/
def castToField : GlobalPreprocessor where
  description := "cast ℕ, ℤ, ℚ, ℚ≥0, and ℝ≥0 comparisons into the ordered fields of the problem"
  transform l := do
    let mut fields : Array FieldCasters := #[]
    let mut seenTypes : Array (Expr × Option Nat) := #[]
    let mut parsed :
        Array (TaggedProof × Expr ×
          Option (Ineq × Option Expr × SrcKind × Option Nat × Expr × Expr)) :=
      Array.mkEmpty l.length
    for tp in l do
      let prop ← inferType tp.proof
      let prop ← if prop.hasExprMVar then instantiateMVars prop else pure prop
      let some (rel, α, inst?, a, b) ← parseIneq? prop
        | parsed := parsed.push (tp, prop, none); continue
      let (srcKind, αNorm) ← classifySrc α
      let mut fieldIdx? : Option Nat := none
      if srcKind == .other || srcKind == .rat then
        let mut found : Option (Option Nat) := none
        for (t, idx?) in seenTypes do
          if t == αNorm then found := some idx?; break
        if found.isNone then
          for (t, idx?) in seenTypes do
            if ← isDefEq t αNorm then found := some idx?; break
        match found with
        | some idx? => fieldIdx? := idx?
        | none =>
          if let some info ← checkOrderedField αNorm then
            let idx := fields.size
            fields := fields.push { info }
            seenTypes := seenTypes.push (αNorm, some idx)
            fieldIdx? := some idx
          else
            seenTypes := seenTypes.push (αNorm, none)
      parsed := parsed.push (tp, prop, some (rel, inst?, srcKind, fieldIdx?, a, b))
    if fields.isEmpty then return l
    let mut st : PushCastState := {}
    let mut out : Array TaggedProof := Array.mkEmpty parsed.size
    let mut castable : Array (SrcKind × Ineq × Option Expr × Expr × Expr × TaggedProof) := #[]
    for (tp, prop, info?) in parsed do
      match info? with
      | none => out := out.push tp
      | some (rel, inst?, srcKind, fieldIdx?, a, b) =>
        let mut pf' := tp.proof; let mut rel' := rel; let mut inst'? := inst?
        let mut a' := a; let mut b' := b
        if let some fc := fieldIdx?.bind (fields[·]?) then
          let info := fc.info
          let (pNew, rNew, iNew, aNew, bNew, st') ←
            pushCastsFast st false info.isRat info.type tp.proof prop rel inst? a b
          pf' := pNew; rel' := rNew; inst'? := iNew; a' := aNew; b' := bNew; st := st'
        let tp' : TaggedProof := ⟨pf', tp.origin⟩
        out := out.push tp'
        if srcKind != .other then
          castable := castable.push (srcKind, rel', inst'?, a', b', tp')
    let mut cast : Array TaggedProof := Array.mkEmpty (fields.size * castable.size)
    for fc in fields do
      let mut fc := fc
      for (srcKind, rel, inst?, a, b, tp) in castable do
        let (res?, fc', st') ← castParsedComparison fc st false srcKind rel inst? a b tp.proof
        fc := fc'; st := st'
        if let some (pf', _, _, _, _) := res? then
          cast := cast.push ⟨pf', tp.origin⟩
    return out.toList ++ cast.toList

/-- Inserts `castToField` before `natToInt` in a list of preprocessors. When `natToInt` is absent,
it goes after `filterComparisons`, which turns negated comparisons into comparisons, or at the
front when that is absent too. -/
private def addCastToField (pps : List GlobalBranchingPreprocessor) :
    List GlobalBranchingPreprocessor :=
  if pps.any (·.name == natToInt.name) then
    pps.flatMap fun pp => if pp.name == natToInt.name then [castToField.branching, pp] else [pp]
  else if pps.any (·.name == filterComparisons.name) then
    pps.flatMap fun pp =>
      if pp.name == filterComparisons.name then [pp, castToField.branching] else [pp]
  else
    castToField.branching :: pps

/-! ### Fast target-field pipeline for `cast_linarith` / `cast_nlinarith` -/

/-- Whether `pps` is the exact default `linarith` preprocessor list. -/
private def isDefaultPreprocessors (pps : List GlobalBranchingPreprocessor) : Bool :=
  match pps with
  | [p1, p2, p3, p4, p5, p6] =>
    p1.name == filterComparisons.name &&
    p2.name == nnrealToReal.name &&
    p3.name == natToInt.name &&
    p4.name == strengthenStrictInt.name &&
    p5.name == compWithZero.name &&
    p6.name == Linarith.cancelDenoms.name
  | _ => false

/-- Pre-synthesized zero-TCI templates for `compWithZero` and `natCast_nonneg` in target field `K`,
built once per field via `mkAppM` without positional `Expr` slicing, together with the canonical
synthesized `LE`/`LT` instances for `K`. -/
private structure FieldOps where
  info : FieldInfo
  leInst : Expr
  ltInst : Expr
  subLeTmpl : Expr       -- `#[a, b, h] ↦ Linarith.sub_nonpos_of_le h`
  subLtTmpl : Expr       -- `#[a, b, h] ↦ Linarith.sub_neg_of_lt h`
  subEqTmpl : Expr       -- `#[a, b, h] ↦ sub_eq_zero_of_eq h`
  natNonnegPfTmpl : Expr -- `#[n] ↦ Linarith.sub_nonpos_of_le (Linarith.natCast_nonneg K n)`

private def mkFieldOps? (info : FieldInfo) : MetaM (Option FieldOps) := do
  let K := info.type
  try
    let leInst ← synthInstance (← mkAppM ``LE #[K])
    let ltInst ← synthInstance (← mkAppM ``LT #[K])
    let mkSub (rel : Ineq) (pfNm : Name) : MetaM Expr :=
      withLocalDeclD `a K fun a =>
      withLocalDeclD `b K fun b => do
        let relProp ← match rel with
          | .eq => mkAppM ``Eq #[a, b]
          | .le => mkAppOptM ``LE.le #[some K, some leInst, some a, some b]
          | .lt => mkAppOptM ``LT.lt #[some K, some ltInst, some a, some b]
        withLocalDeclD `h relProp fun h =>
          return (← mkAppM pfNm #[h]).abstract #[a, b, h]
    let subLeTmpl ← mkSub .le ``Linarith.sub_nonpos_of_le
    let subLtTmpl ← mkSub .lt ``Linarith.sub_neg_of_lt
    let subEqTmpl ← mkSub .eq ``sub_eq_zero_of_eq
    let natNonnegPfTmpl ←
      withLocalDeclD `n (mkConst ``Nat) fun n => do
        let pf ← mkAppM ``Linarith.sub_nonpos_of_le #[← mkAppM ``Linarith.natCast_nonneg #[K, n]]
        return pf.abstract #[n]
    return some { info, leInst, ltInst, subLeTmpl, subLtTmpl, subEqTmpl, natNonnegPfTmpl }
  catch _ => return none

private def FieldOps.toCompZero? (ops : FieldOps) (rel : Ineq) (inst? : Option Expr)
    (a b pf : Expr) : MetaM (Option Expr) := do
  unless ← instCompat rel ops.leInst ops.ltInst inst? do return none
  let tmpl := match rel with
    | .le => ops.subLeTmpl | .lt => ops.subLtTmpl | .eq => ops.subEqTmpl
  return some (tmpl.instantiateRev #[a, b, pf])

/-- Whether a top-level arithmetic expression in `K` has any denominator that `cancelDenoms`
can cancel or rewrite. Avoids calling `CancelDenoms.derive` on purely symbolic divisions
like `x / Real.log n` or divisions inside opaque atoms (fallback recovers any edge case). -/
private partial def needsCancelDenoms (e : Expr) : Bool :=
  match e.consumeMData.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b])
  | (``HSub.hSub, #[_, _, _, _, a, b])
  | (``HMul.hMul, #[_, _, _, _, a, b]) =>
    needsCancelDenoms a || needsCancelDenoms b
  | (``Neg.neg, #[_, _, a]) => needsCancelDenoms a
  | (``HPow.hPow, #[_, _, _, _, a, b]) =>
    if b.nat?.isSome then needsCancelDenoms a else false
  | (``HDiv.hDiv, #[_, _, _, _, a, b])
  | (``Div.div, #[_, _, a, b]) =>
    if needsCancelDenoms a then true
    else if !b.hasFVar then true
    else b.containsConst fun n =>
      n == ``HDiv.hDiv || n == ``Div.div || n == ``Inv.inv || n == ``Neg.neg ||
        n == ``OfScientific.ofScientific
  | (``Inv.inv, #[_, _, a]) =>
    if !a.hasFVar then true
    else a.containsConst fun n =>
      n == ``HDiv.hDiv || n == ``Div.div || n == ``Inv.inv || n == ``Neg.neg ||
        n == ``OfScientific.ofScientific
  | (``OfScientific.ofScientific, _) => true
  | _ => false

/-- Cancel numeric denominators in `pf : (a - b) rel 0` only when `a` or `b` needs it. -/
private def cancelDenomsFast (a b pf : Expr) : MetaM Expr := do
  unless needsCancelDenoms a || needsCancelDenoms b do return pf
  try
    let (_, lhs) ← parseCompAndExpr (← inferType pf)
    normalizeDenominatorsLHS pf lhs
  catch _ =>
    return pf

/-- Collect all `Nat.cast` arguments `n` appearing in top-level arithmetic of `e`. -/
private partial def collectNatCastArgs (e : Expr) (acc : Array Expr) : Array Expr :=
  match e.consumeMData.getAppFnArgs with
  | (``Nat.cast, #[_, _, n]) => acc.push n
  | (``HAdd.hAdd, #[_, _, _, _, a, b])
  | (``HMul.hMul, #[_, _, _, _, a, b])
  | (``HSub.hSub, #[_, _, _, _, a, b]) =>
    collectNatCastArgs b (collectNatCastArgs a acc)
  | (``Neg.neg, #[_, _, a]) => collectNatCastArgs a acc
  | _ => acc

/-- Collect all `NNReal.toReal` arguments `x` appearing in top-level arithmetic of `e`. -/
private partial def collectNNRealArgs (e : Expr) (acc : Array Expr) : Array Expr :=
  match e with
  | .app (.const `NNReal.toReal _) x => acc.push x
  | _ =>
    match e.getAppFnArgs with
    | (``HAdd.hAdd, #[_, _, _, _, a, b])
    | (``HMul.hMul, #[_, _, _, _, a, b])
    | (``HSub.hSub, #[_, _, _, _, a, b]) =>
      collectNNRealArgs b (collectNNRealArgs a acc)
    | (``HDiv.hDiv, #[_, _, _, _, a, _]) => collectNNRealArgs a acc
    | (``Neg.neg, #[_, _, a]) => collectNNRealArgs a acc
    | _ => acc

/-- Pre-classified candidate hypothesis relevant to target field `K`. -/
private structure CandHyp where
  pf : Expr
  prop : Expr
  rel : Ineq
  inst? : Option Expr
  a : Expr
  b : Expr
  kind : SrcKind -- `.other` means already in `K`; otherwise castable source type

/-- Classify whether comparison type `α` is native to `info` (returns `some .other`), castable
into `info` (returns `some srcKind`), or unrelated (returns `none`). -/
private def matchTargetOrCastable (info : FieldInfo) (α : Expr) : MetaM (Option SrcKind) := do
  let (srcKind, αNorm) ← classifySrc α
  if αNorm == info.type then return some .other
  if srcKind != .other then
    if srcKind == .rat && info.isRat then return some .other
    if srcKind == .nnreal && !info.isReal then return none
    return some srcKind
  if ← isDefEq αNorm info.type then return some .other
  return none

/-- Split conjunctions with zero-TCI `And.left` / `And.right` and keep only comparisons in `K` or
castable numeric source types, preserving exact order (checking type relevance before invoking
`lt_of_not_ge` / `le_of_not_gt`). -/
private partial def collectCandHyps (info : FieldInfo) (splitConj : Bool)
    (hyps : List Expr) : MetaM (Array CandHyp × Array CandHyp) := do
  let mut nativeK : Array CandHyp := Array.mkEmpty hyps.length
  let mut castable : Array CandHyp := #[]
  let mut stack : List (Expr × Expr) := []
  for h in hyps do
    let ty ← inferType h
    let ty ← if ty.hasExprMVar then instantiateMVars ty else pure ty
    stack := (h, ty) :: stack
  let mut work := stack.reverse
  while !work.isEmpty do
    match work with
    | [] => break
    | (h, ty) :: rest =>
      work := rest
      let ty' := ty.consumeMData
      if splitConj && ty'.isAppOfArity ``And 2 then
        let p := ty'.appFn!.appArg!
        let q := ty'.appArg!
        let hl := mkApp3 (mkConst ``And.left) p q h
        let hr := mkApp3 (mkConst ``And.right) p q h
        work := (hl, p) :: (hr, q) :: work
        continue
      match ty'.not? with
      | some inner =>
        let some (rel0, α, _, _, _) ← parseIneq? inner | continue
        if rel0 == .eq then continue
        let some kind ← matchTargetOrCastable info α | continue
        let lemNm := if rel0 == .le then ``lt_of_not_ge else ``le_of_not_gt
        let some h' ← try? (mkAppM lemNm #[h]) | continue
        let tyNew ← inferType h'
        let some (rel, _, inst?, a, b) ← parseIneq? tyNew | continue
        let cand := { pf := h', prop := tyNew, rel, inst?, a, b, kind }
        if kind == .other then nativeK := nativeK.push cand else castable := castable.push cand
      | none =>
        let some (rel, α, inst?, a, b) ← parseIneq? ty | continue
        let some kind ← matchTargetOrCastable info α | continue
        let cand := { pf := h, prop := ty, rel, inst?, a, b, kind }
        if kind == .other then nativeK := nativeK.push cand else castable := castable.push cand
  return (nativeK, castable)

/-- Build `0 - (n : K) ≤ 0` proofs (and `0 - (x : ℝ) ≤ 0` when `NNRealPreprocessor` is imported)
for atoms occurring in `termPairs`, with structural deduplication. -/
private def mkNonnegProofsK (ops : FieldOps) (termPairs : Array (Expr × Expr)) :
    MetaM (Array Expr) := do
  let mut natArgs : Array Expr := #[]
  let mut seenNat : Std.HashSet Expr := {}
  let useNNReal := ops.info.isReal &&
    (← getEnv).contains `Mathlib.Tactic.Linarith.mkToRealNonnegProof?
  let mut nnrealArgs : Array Expr := #[]
  let mut seenNNReal : Std.HashSet Expr := {}
  for (a, b) in termPairs do
    for n in collectNatCastArgs b (collectNatCastArgs a #[]) do
      if !seenNat.contains n then
        seenNat := seenNat.insert n
        natArgs := natArgs.push n
    if useNNReal then
      for x in collectNNRealArgs b (collectNNRealArgs a #[]) do
        if !seenNNReal.contains x then
          seenNNReal := seenNNReal.insert x
          nnrealArgs := nnrealArgs.push x
  let mut out : Array Expr := Array.mkEmpty (natArgs.size + nnrealArgs.size)
  for n in natArgs do
    out := out.push (ops.natNonnegPfTmpl.instantiate1 n)
  if !nnrealArgs.isEmpty then
    for x in nnrealArgs do
      if let some pf ← observing? (mkAppM `NNReal.coe_nonneg #[x]) then
        if let some pf' ← observing? (mkAppM ``Linarith.sub_nonpos_of_le #[pf]) then
          out := out.push pf'
  return out

/-- Deduplicate `Expr.fvar` entries while preserving exact order and keeping all non-fvar terms. -/
private def dedupFVarHyps (excluded : Std.HashSet FVarId) (hyps : List Expr) :
    List Expr × Std.HashSet FVarId :=
  Id.run do
    let mut seen := excluded
    let mut out : Array Expr := Array.mkEmpty hyps.length
    for h in hyps do
      match h.fvarId? with
      | some id =>
        if !seen.contains id then
          seen := seen.insert id
          out := out.push h
      | none =>
        out := out.push h
    return (out.toList, seen)

/-- Solve one or two `False` goals `(g, goalVar?)` over target ordered field `K`. Shared context
hypotheses are preprocessed once in `sharedGoal`'s context; each subgoal's `goalVar?` and solver
call run inside `g.withContext`. Hypotheses are passed in `forward.reverse` order so
`proveFalseByLinarith`'s internal reversal hands the oracle the exact forward order of
`castToField` + `linarith`. -/
private def solveFieldGoals (cfg : LinarithConfig) (nonlinear : Bool) (only : Bool)
    (args : List Expr) (info : FieldInfo) (sharedGoal : MVarId)
    (goals : List (MVarId × Option Expr)) : MetaM Bool := do
  let (ops?, nativeLocalPfs, nativeArgPfs, castPfs, sharedTerms, pushCtx?) ←
    sharedGoal.withContext do
      let some ops ← mkFieldOps? info | return (none, #[], #[], #[], #[], none)
      let goalFVars : Std.HashSet FVarId :=
        goals.foldl (init := {}) fun s (_, v?) =>
          match v?.bind (·.fvarId?) with | some id => s.insert id | none => s
      let (localHyps, argHyps) ←
        if only then
          let (aHyps, _) := dedupFVarHyps goalFVars args
          pure ([], aHyps)
        else
          let (lHyps, seen) := dedupFVarHyps goalFVars (← getLocalHyps).toList
          let (aHyps, _) := dedupFVarHyps seen args
          pure (lHyps, aHyps)
      let (natLoc, castLoc) ← collectCandHyps info cfg.splitHypotheses localHyps
      let (natArg, castArg) ← collectCandHyps info cfg.splitHypotheses argHyps
      let mut fc : FieldCasters := { info }
      let mut pushSt : PushCastState := {}
      let mut sharedTerms : Array (Expr × Expr) :=
        Array.mkEmpty (natLoc.size + natArg.size + castLoc.size + castArg.size)
      let pushNative (cs : Array CandHyp) (pushSt : PushCastState)
          (terms : Array (Expr × Expr)) :
          MetaM (Array Expr × PushCastState × Array (Expr × Expr)) := do
        let mut out : Array Expr := Array.mkEmpty cs.size
        let mut st := pushSt
        let mut ts := terms
        for c in cs do
          let (pf', rel', inst'?, a', b', st') ←
            pushCastsFast st true info.isRat info.type c.pf c.prop c.rel c.inst? c.a c.b
          st := st'
          if let some pf0 ← ops.toCompZero? rel' inst'? a' b' pf' then
            let pf1 ← cancelDenomsFast a' b' pf0
            out := out.push pf1
            ts := ts.push (a', b')
        return (out, st, ts)
      let (nativeLocalPfs, pushSt1, sharedTerms1) ← pushNative natLoc pushSt sharedTerms
      let (nativeArgPfs, pushSt2, sharedTerms2) ← pushNative natArg pushSt1 sharedTerms1
      pushSt := pushSt2; sharedTerms := sharedTerms2
      let mut castPfs : Array Expr := Array.mkEmpty (castLoc.size + castArg.size)
      for c in castLoc ++ castArg do
        let (res?, fc', st') ←
          castParsedComparison fc pushSt true c.kind c.rel c.inst? c.a c.b c.pf
        fc := fc'; pushSt := st'
        if let some (pf', rel', inst'?, a', b') := res? then
          if let some pf0 ← ops.toCompZero? rel' inst'? a' b' pf' then
            let pf1 ← cancelDenomsFast a' b' pf0
            castPfs := castPfs.push pf1
            sharedTerms := sharedTerms.push (a', b')
      return (some ops, nativeLocalPfs, nativeArgPfs, castPfs, sharedTerms, pushSt.ctx?)
  let some ops := ops? | return false
  let mut cachedCtx? := pushCtx?
  for (g, v?) in goals do
    let (ok, newCtx?) ← g.withContext do
      let (gPf?, gTerms?, nextCtx?) ← match v? with
        | none => pure (none, none, cachedCtx?)
        | some v =>
          let vProp ← inferType v
          let vProp ← if vProp.hasExprMVar then instantiateMVars vProp else pure vProp
          let some (rel0, _, inst0?, a0, b0) ← parseIneq? vProp | return (false, cachedCtx?)
          let pushSt : PushCastState := { ctx? := cachedCtx?, state := {} }
          let (vPf', rel', inst'?, a', b', st') ←
            pushCastsFast pushSt true info.isRat info.type v vProp rel0 inst0? a0 b0
          let some pf0 ← ops.toCompZero? rel' inst'? a' b' vPf' | return (false, st'.ctx?)
          let pf1 ← cancelDenomsFast a' b' pf0
          pure (some pf1, some (a', b'), st'.ctx?)
      -- Exact `castToField` + `linarith` forward order:
      -- `nonnegs ++ nativeLocals ++ [goal] ++ nativeArgs ++ castable`.
      let basePfs := match gPf? with
        | some p => nativeLocalPfs ++ #[p] ++ nativeArgPfs ++ castPfs
        | none => nativeLocalPfs ++ nativeArgPfs ++ castPfs
      if basePfs.isEmpty then return (false, nextCtx?)
      let allTerms := match gTerms? with | some p => sharedTerms.push p | none => sharedTerms
      let nonnegs ← mkNonnegProofsK ops allTerms
      let allBase := (nonnegs ++ basePfs).toList
      let forwardPfs : List Expr ←
        if !nonlinear then
          pure allBase
        else
          (·.map (·.proof)) <$> nlinarithExtras.transform (allBase.map (⟨·, []⟩))
      try
        -- `proveFalseByLinarith` reverses its input list once (mirroring `partitionByTypeIdx`).
        let (pf, _) ←
          proveFalseByLinarith cfg.transparency cfg.oracle cfg.discharger g forwardPfs.reverse
        g.assign pf
        (Expr.mvar g).ensureHasNoMVars
        return (true, nextCtx?)
      catch _ =>
        return (false, nextCtx?)
    cachedCtx? := newCtx?
    if !ok then return false
  return true

/-- Find all linearly ordered fields appearing in comparison hypotheses `hyps` (checking `args`
first, then locals, respecting `splitConj`). Used for `False` / `exfalso` goals. -/
private partial def findOrderedFields (splitConj : Bool) (hyps : List Expr) :
    MetaM (Array FieldInfo) := do
  let mut seen : Array Expr := #[]
  let mut fields : Array FieldInfo := #[]
  let mut work : List Expr := []
  for h in hyps do
    let ty ← inferType h
    let ty ← if ty.hasExprMVar then instantiateMVars ty else pure ty
    work := ty :: work
  work := work.reverse
  while !work.isEmpty do
    match work with
    | [] => break
    | ty :: rest =>
      work := rest
      let ty0 := ty.consumeMData
      if splitConj && ty0.isAppOfArity ``And 2 then
        work := ty0.appFn!.appArg! :: ty0.appArg! :: work
        continue
      let (isNeg, ty') := match ty0.not? with | some p => (true, p) | none => (false, ty0)
      let some (rel, α, _, _, _) ← parseIneq? ty' | continue
      if isNeg && rel == .eq then continue
      let (srcKind, αNorm) ← classifySrc α
      if srcKind != .other && srcKind != .rat then continue
      if seen.any (· == αNorm) then continue
      seen := seen.push αNorm
      if let some info ← checkOrderedField αNorm then
        fields := fields.push info
  return fields

/-- Target-field fast path for `cast_linarith` / `cast_nlinarith`. Returns `true` iff it closed `g`.
Falls back cleanly (restoring exact state) whenever the goal uses non-default preprocessors or
requires a contradiction in another type. -/
private def tryFastCastLinarith (nonlinear : Bool) (only : Bool) (args : List Expr)
    (cfg : LinarithConfig) (g : MVarId) : MetaM Bool := do
  if cfg.splitNe || !isDefaultPreprocessors cfg.preprocessors then
    return false
  let st0 ← saveState
  try
    let ok ← g.withContext do
      let target ← whnfR (← instantiateMVars (← g.getType))
      if let some (K, _, _) := target.eq? then
        let some info ← checkOrderedField K | return false
        let some [g₁, g₂] ← try? (g.apply (← mkConst' ``eq_of_not_lt_of_not_gt)) | return false
        let (some (_, v₁), g₁') ← applyContrLemma g₁ | return false
        let (some (_, v₂), g₂') ← applyContrLemma g₂ | return false
        solveFieldGoals cfg nonlinear only args info g [(g₁', some v₁), (g₂', some v₂)]
      else
        match ← applyContrLemma g with
        | (some (K, v), g') =>
          let some info ← checkOrderedField K | return false
          solveFieldGoals cfg nonlinear only args info g' [(g', some v)]
        | (none, g') =>
          let isFalse := target.isFalse
          if !isFalse && !cfg.exfalso then return false
          let g'' ← if isFalse then pure g' else g'.exfalso
          g''.withContext do
            let probe ← if only then pure args else pure (args ++ (← getLocalHyps).toList)
            let fields ← findOrderedFields cfg.splitHypotheses probe
            for info in fields do
              let stField ← saveState
              if ← solveFieldGoals cfg nonlinear only args info g'' [(g'', none)] then
                return true
              stField.restore
            return false
    if ok then return true
    st0.restore
    return false
  catch _ =>
    st0.restore
    return false

end Mathlib.Tactic.Linarith

namespace Mathlib.Tactic

open Lean Elab Tactic Linarith

/--
`cast_linarith` is `linarith` that also uses comparisons in `ℕ`, `ℤ`, `ℚ`, `ℚ≥0`, and `ℝ≥0`
among its hypotheses, cast into the ordered field of the goal (`ℝ≥0` into `ℝ`). A strict
comparison `a < b` of naturals or integers is used as `(a : K) + 1 ≤ b`. The casts in the goal
and in the hypotheses in the field are pushed to the leaves.

```lean
example (k n : ℕ) (x : ℝ) (hk : k < n) (hx : x ≤ k) : x + 1 ≤ n := by
  cast_linarith [hk]
```

It takes the arguments of `linarith`: `cast_linarith!`, a configuration, `only` and a list of
terms. Each cast fact costs a `push_cast` call; `cast_linarith only [...]` casts only the listed
facts.
-/
syntax (name := castLinarith) "cast_linarith" "!"? linarithArgsRest : tactic

/-- `cast_nlinarith` is `nlinarith` with the preprocessing of `cast_linarith`: comparisons in `ℕ`,
`ℤ`, `ℚ`, `ℚ≥0`, and `ℝ≥0` are also cast into the ordered field of the goal. -/
syntax (name := castNlinarith) "cast_nlinarith" "!"? linarithArgsRest : tactic

@[tactic_alt castLinarith] macro "cast_linarith!" rest:linarithArgsRest : tactic =>
  `(tactic| cast_linarith ! $rest:linarithArgsRest)

@[tactic_alt castNlinarith] macro "cast_nlinarith!" rest:linarithArgsRest : tactic =>
  `(tactic| cast_nlinarith ! $rest:linarithArgsRest)

/-- Runs `linarith`, or `nlinarith` when `nonlinear`, with `castToField` among its
preprocessors. The other arguments are those of the `linarith` syntax. -/
private def evalCastLinarith (nonlinear : Bool) (bang : Bool)
    (cfg : TSyntax ``Parser.Tactic.optConfig) (only : Bool) (args : Array Term) :
    TacticM Unit := withMainContext do
  let args ← args.mapM (elabTermWithoutNewMVars `cast_linarith)
  let cfg := (← elabLinarithConfig cfg).updateReducibility bang
  commitIfNoEx do
    liftMetaFinishingTactic fun g => do
      if ← tryFastCastLinarith nonlinear only args.toList cfg g then
        return
      let pps := addCastToField cfg.preprocessors
      let cfg := { cfg with preprocessors := if nonlinear then pps.concat nlinarithExtras else pps }
      Linarith.linarith only args.toList cfg g

elab_rules : tactic
  | `(tactic| cast_linarith $[!%$bang]? $cfg:optConfig $[only%$o]? $[[$args,*]]?) =>
    evalCastLinarith false bang.isSome cfg o.isSome ((args.map (·.getElems)).getD #[])
  | `(tactic| cast_nlinarith $[!%$bang]? $cfg:optConfig $[only%$o]? $[[$args,*]]?) =>
    evalCastLinarith true bang.isSome cfg o.isSome ((args.map (·.getElems)).getD #[])

end Mathlib.Tactic
