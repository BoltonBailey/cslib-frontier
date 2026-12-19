/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public meta import CslibFrontier.Computability.WordRAM.Structured

/-!
# Core data structures and memory normalization for `mem_frame`

Provides the shared internal representation (`WholeEq`, `Frame`, `CellVal`, `Facts`, `Cache`),
fast `ℕ` expression builders (`mkNatAdd`, `mkNatNe`, `mkNatEq`), exception and environment guards
(`rethrowFatal`, `tryMeta?`, `constsInEnv`), and definitional memory-map normalization
(`dataMemParts?`, `memKey`, `canonMem`, `isNatUpdate`, `isIntrinsicMem`) shared across
`MemFrame.Discharge`, `MemFrame.Scan`, `MemFrame.Search`, and the `mem_frame` tactic facade.

## Main definitions

* `Cslib.WordRAM.MemFrame.Facts`, `Cslib.WordRAM.MemFrame.Cache`: collected local-context memory
  facts and per-subgoal mutable caches.
* `Cslib.WordRAM.MemFrame.memKey`, `Cslib.WordRAM.MemFrame.canonMem`: `rfl`-equivalent memory
  wrapper stripping and canonical hash keys.
-/

public meta section

namespace Cslib.WordRAM.MemFrame

open Lean Meta

/-- A memory map (`ℕ → ℕ`) equality `m₁ = m₂`. -/
structure WholeEq where
  /-- The proof of `lhs = rhs`. -/
  proof : Expr
  /-- The target memory map `rhs`. -/
  rhs : Expr
  /-- Whether this edge is oriented in its hypothesis direction (`false` means reversed `.symm`). -/
  forward : Bool
  /-- How error messages name the equality. -/
  name : MessageData

/-- A quantified or lazy memory rule (`∀ xs, m' pat = m pat`, `Set.EqOn`, `Modifies`, lazy
`J.mem_eq` execution frame, or quantified slice equation `∀ xs, m pat = val`). -/
structure Frame where
  /-- The proof term of the frame or slice rule. -/
  proof : Expr
  /-- The type of `proof`. -/
  type : Expr
  /-- How error messages name the rule. -/
  name : MessageData
  /-- Target memory map `m` when statically known. -/
  targetMem? : Option Expr := none

/-- A concrete cell equation `m a = v`. -/
structure CellVal where
  /-- The address `a : ℕ`. -/
  addr : Expr
  /-- The value `v : ℕ`. -/
  val : Expr
  /-- The proof of `m addr = val`. -/
  proof : Expr
  /-- How error messages name the fact. -/
  name : MessageData

/-- Collected memory facts in a local context. -/
structure Facts where
  /-- Whole-memory equalities `m' = m`, keyed by canonical `m'`. -/
  wholeEqs : Std.HashMap Expr (Array WholeEq) := {}
  /-- Lazy execution-based whole-memory frames (`J.mem_eq`), keyed by canonical `y.mem`. -/
  execFrames : Std.HashMap Expr (Array Frame) := {}
  /-- Pointwise frames `∀ xs, m' pat = m pat`, keyed by canonical `m'`. -/
  frames : Std.HashMap Expr (Array Frame) := {}
  /-- Polymorphic / parametric frames from user hints `mem_frame [...]`. -/
  patternFrames : Array Frame := #[]
  /-- Concrete cell values `m a = v`, keyed by canonical `m`. -/
  cellVals : Std.HashMap Expr (Array CellVal) := {}
  /-- Quantified slice value equations `∀ xs, m addrExpr = valExpr`, keyed by canonical `m`. -/
  sliceVals : Std.HashMap Expr (Array Frame) := {}
  /-- All bare memory maps (`ℕ → ℕ`) that appear in collected facts. -/
  knownMems : Std.HashSet Expr := {}
  /-- Constant names to unfold during fact/goal decomposition and state stepping. -/
  unfoldDefs : NameSet := {}
  /-- Extra hint proof expressions (used when discharging arithmetic bounds). -/
  arithHints : Array Expr := #[]

/-- Mutable caches scoped to a single local context (per subgoal). -/
structure Cache where
  /-- Cached `discharge` results: `p ↦ some proof` or `none` (failed). -/
  disch : Std.HashMap Expr (Option Expr) := {}
  /-- Cached `proveStoreFree?` results for code terms `c`. -/
  storeFree : Std.HashMap Expr (Option Expr) := {}
  /-- Lazily computed arithmetic note proofs extracted from the current local context. -/
  derivedArith? : Option (Array Expr) := none
  /-- Reads/memories where search could not advance, for diagnostics. -/
  stuck : Array (Expr × Array (MessageData × Expr)) := #[]

/-- Rethrow fatal exceptions (`interrupt`, `maxHeartbeats`, `maxRecDepth`) instead of swallowing
them in speculative backtracking paths. -/
def rethrowFatal (ex : Exception) : MetaM Unit := do
  if ex.isInterrupt || ex.isRuntime then throw ex

/-- Run a speculative `MetaM` action, restoring state on failure while always rethrowing
`interrupt`, `maxHeartbeats`, and `maxRecDepth`. -/
def tryMeta? {α : Type} (x : MetaM α) : MetaM (Option α) := do
  let saved ← saveState
  try return some (← x)
  catch ex =>
    rethrowFatal ex
    saved.restore
    return none

/-- Whether every constant referenced by `e` is still present in `env` (guarding cached proof
terms against rolled-back `mkAuxLemma` / `mkAuxTheorem` constants). -/
def constsInEnv (env : Environment) (e : Expr) : Bool :=
  (e.find? fun t => match t with | .const n _ => !env.contains n | _ => false).isNone

/-- Direct `mkAppN` builder for `a + b` on `ℕ`, avoiding `mkAppM` typeclass synthesis. -/
def mkNatAdd (a b : Expr) : Expr :=
  mkApp6 (mkConst ``HAdd.hAdd [.zero, .zero, .zero]) (mkConst ``Nat) (mkConst ``Nat)
    (mkConst ``Nat) (mkApp2 (mkConst ``instHAdd [.zero]) (mkConst ``Nat) (mkConst ``instAddNat)) a b

/-- Direct `mkAppN` builder for `a ≠ b` on `ℕ`. -/
def mkNatNe (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Ne [.succ .zero]) (mkConst ``Nat) a b

/-- Direct `mkAppN` builder for `a = b` on `ℕ`. -/
def mkNatEq (a b : Expr) : Expr :=
  mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Nat) a b

/-- Head constants that cannot be `ℕ → ℕ` or yield memory facts directly. -/
private def nonMemScanHeads : Array Name :=
  #[``Nat, ``Int, ``Bool, ``Fin, ``Data, ``Cslib.Program.Code, ``Basis, ``List, ``Array,
    ``Option, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Ne, ``Not, ``Fits]

/-- Known non-memory head constants that cannot be `ℕ → ℕ` or yield memory facts directly. -/
def isNonMemScanHead (ty : Expr) : Bool :=
  match ty.cleanupAnnotations.getAppFn.constName? with
  | some n => nonMemScanHeads.contains n
  | none => false

/-- Whether `α` is syntactically `ℕ → ℕ` (safe on expressions containing loose `bvar`s). -/
def isSyntacticMemTy (α : Expr) : Bool :=
  match α.cleanupAnnotations with
  | .forallE _ d b _ =>
    !b.hasLooseBVars && d.cleanupAnnotations.isConstOf ``Nat &&
      b.cleanupAnnotations.isConstOf ``Nat
  | _ => false

/-- Whether `ty` is `ℕ → ℕ` (up to reducible unfolding / metadata). -/
def isMemType (ty : Expr) : MetaM Bool := do
  let ty := ty.cleanupAnnotations
  if isSyntacticMemTy ty then return true
  if isNonMemScanHead ty then return false
  return isSyntacticMemTy (← whnfR ty)

private partial def normData (d : Expr) : Expr :=
  let d := d.cleanupAnnotations.headBeta
  let proj? : Option (Nat × Expr) := match d with
    | .proj ``Prod 0 p => some (0, p)
    | .proj ``Prod 1 p => some (1, p)
    | _ =>
      if d.isAppOfArity ``Prod.fst 3 then some (0, d.getArg! 2)
      else if d.isAppOfArity ``Prod.snd 3 then some (1, d.getArg! 2)
      else none
  match proj? with
  | none => d
  | some (idx, p) =>
    let p := p.cleanupAnnotations.headBeta
    if p.isAppOfArity ``Prod.mk 4 then normData (p.getArg! (2 + idx)) else .proj ``Prod idx p

/-- Extract the underlying `Data r` expression and its wrapper constructor from `Data.mem r d` or
`.proj ``Data 1 d`. -/
def dataMemParts? (m : Expr) : Option (Expr × (Expr → Expr)) :=
  match_expr m.cleanupAnnotations with
  | Data.mem r d => some (d, fun d' => mkApp2 (mkConst ``Data.mem) r d')
  | _ => match m.cleanupAnnotations with
    | .proj ``Data 1 d => some (d, fun d' => .proj ``Data 1 d')
    | _ => none

/-- Strip `rfl`-equivalent memory wrappers (`Data.set`, `Data.comap`, `Data.extend`, `Data.mk`)
and normalize `Prod.fst` / `Prod.snd` projections, unfolding no `let` bindings. -/
partial def canonMem (m : Expr) : Expr :=
  let m := m.cleanupAnnotations.headBeta
  match dataMemParts? m with
  | none => m
  | some (d, mkWrap) =>
    let d' := normData d
    match_expr d' with
    | Data.set r' x _ _ => canonMem (mkApp2 (mkConst ``Data.mem) r' x)
    | Data.comap _ r' _ x => canonMem (mkApp2 (mkConst ``Data.mem) r' x)
    | Data.extend r₀ _ _ y _ => canonMem (mkApp2 (mkConst ``Data.mem) r₀ y)
    | Data.mk _ _ mb => canonMem mb
    | _ => mkWrap d'

/-- Canonical lookup key for a memory expression `m : ℕ → ℕ`. Strips `rfl`-equivalent
wrappers and erases `r` in `Data.mem r d` so `Data.mem rLP x` and `Data.mem 24 x` share one
key (`r` is uniquely fixed by `d`'s type). -/
def memKey (m : Expr) : Expr :=
  let m' := canonMem m
  match dataMemParts? m' with
  | some (d, _) => mkApp2 (mkConst ``Data.mem) (mkRawNatLit 0) d
  | none => m'

/-- Whether `m` is a `Function.update` on a `ℕ → ℕ` memory map. -/
def isNatUpdate (m : Expr) : Bool :=
  let m := m.cleanupAnnotations
  m.isAppOfArity ``Function.update 6 &&
    (m.getArg! 0).cleanupAnnotations.isConstOf ``Nat &&
    match (m.getArg! 1).cleanupAnnotations with
    | .lam _ d b _ => !b.hasLooseBVars && d.cleanupAnnotations.isConstOf ``Nat &&
        b.cleanupAnnotations.isConstOf ``Nat
    | _ => false

/-- Recognize a `Data.mem r s`, `.proj ``Data 1 s`, or `Function.update ...` (`ℕ → ℕ`) term. -/
def isIntrinsicMem (m : Expr) : Bool :=
  (dataMemParts? m).isSome || isNatUpdate m

/-- Unfold a single application of `name` at the head of `e` when `name` is transparent. -/
def unfoldHeadDef? (names : NameSet) (e : Expr) : MetaM (Option Expr) := do
  let .const n us := e.getAppFn | return none
  unless names.contains n do return none
  let info ← getConstInfo n
  unless info.hasValue && info.levelParams.length == us.length do return none
  let val ← instantiateValueLevelParams info us
  return some (val.betaRev e.getAppRevArgs (useZeta := true))

/-- Repeatedly unfold transparent constants from `names` at the head of `e` (bounded). -/
def unfoldHeadDefs (names : NameSet) (e : Expr) (fuel : ℕ := 4) : MetaM Expr := do
  if names.isEmpty then return e
  let mut cur := e.cleanupAnnotations
  for _ in [:fuel] do
    let some nxt ← unfoldHeadDef? names cur | break
    cur := nxt.cleanupAnnotations.headBeta
  return cur

/-- Head-reduce `let` expressions (replacing `let x := v; body` with `body[v/x]`). -/
partial def headZeta (e : Expr) : Expr :=
  match e.cleanupAnnotations with
  | .letE _ _ v b _ => headZeta (b.instantiate1 v)
  | e => e

end Cslib.WordRAM.MemFrame

end
