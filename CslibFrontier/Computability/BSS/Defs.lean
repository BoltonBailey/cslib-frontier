/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Fin.Tuple.Basic

/-!
# Core definitions for algebraic computation trees

Defines branch-alphabet-parameterized algebraic computation trees `Cslib.BSS.AlgTree` over a field
`K` with arithmetic operations `+`, `-`, `*`, `/` (with division-by-zero-safe `Option` semantics),
configurable branch tests `β` (`EqBranch.zero` for `v = 0` or `PosBranch.pos` for `0 < v`), and
intrinsically scoped operands `AlgArg K σ k` indexing previously computed values by `Fin k`.

This lightweight base module contains only the core syntax, operational semantics, structural
measures (`depth`, `IsDivFree`, `mulDepth`), and nonuniform decision-tree class `ADT_poly`, with no
dependency on multivariate polynomials, arithmetic circuit synthesis, or concrete polynomial
families (`Permanent`, `HamiltonianCycle`, `RootCircuit`).

## Main definitions

* `Cslib.BSS.EqBranch`, `Cslib.BSS.PosBranch`, `Cslib.BSS.BranchSem`, `Cslib.BSS.HasZeroTest`:
  branch-test alphabets, semantic interpretation (`= 0` vs `0 < ·`), and constant-depth zero-test
  support.
* `Cslib.BSS.AlgOp`, `Cslib.BSS.AlgArg`: arithmetic operations and intrinsically scoped operands
  referencing input coordinates `σ`, constants in `K`, or previously computed values `Fin k`.
* `Cslib.BSS.AlgTree`, `Cslib.BSS.OrdAlgTree`, `Cslib.BSS.AlgRunResult`: scope-indexed algebraic
  computation trees and terminal execution results.
* `Cslib.BSS.AlgTree.depth`, `Cslib.BSS.AlgTree.IsDivFree`, `Cslib.BSS.AlgTree.mulDepth`:
  structural depth, division-freeness, and multiplicative depth.
* `Cslib.BSS.AlgTree.runFrom`, `Cslib.BSS.AlgTree.evalFrom`, `Cslib.BSS.AlgTree.eval`,
  `Cslib.BSS.AlgTree.evalArgFrom`, `Cslib.BSS.AlgTree.evalArg`, `Cslib.BSS.AlgTree.Accepts`,
  `Cslib.BSS.AlgTree.zeroTest`: division-safe operational semantics and total zero-test gadget.
* `Cslib.BSS.AlgLanguage`, `Cslib.BSS.ADT_poly`: nonuniform algebraic language families and
  index-parameterized polynomial-depth algebraic decision tree classes.

## References

* [L. Blum, M. Shub, S. Smale, *On a Theory of Computation and Complexity over the Real Numbers*]
  [BlumShubSmale1989] (algebraic computation model; primary text not checked for section-level
  locators)
* [P. Bürgisser, *Completeness and Reduction in Algebraic Complexity Theory*][Burgisser2000]
  (algebraic computation trees and complexity classes)
-/

public section

namespace Cslib.BSS

universe u

/-! ### Branch-test alphabets -/

/-- Branch-test alphabet for unordered equality-branching computation trees and BSS machines
(`v = 0`). -/
inductive EqBranch : Type
  /-- Equality test `v = 0`. -/
  | zero
  deriving DecidableEq

/-- Branch-test alphabet for ordered algebraic computation trees and BSS machines (`0 < v`,
subsuming `<`, `≤`, `=`, `≠`). -/
inductive PosBranch : Type
  /-- Strict positivity test `0 < v`. -/
  | pos
  deriving DecidableEq

/-- Semantic interpretation of branch-test alphabet `β` over a carrier `K`. -/
class BranchSem (β : Type) (K : Type u) : Type u where
  /-- Predicate tested at a branch node of kind `k` on value `v : K`. -/
  branchPred : β → K → Prop

instance instBranchSemEqBranch (K : Type u) [Zero K] : BranchSem EqBranch K where
  branchPred _ v := v = 0

instance instBranchSemPosBranch (R : Type u) [Zero R] [LT R] : BranchSem PosBranch R where
  branchPred _ v := 0 < v

/-- Equality branch semantics on `EqBranch.zero`. -/
@[simp, scoped grind =]
theorem branchPred_zero {K : Type u} [Zero K] (v : K) :
    BranchSem.branchPred EqBranch.zero v ↔ v = 0 := Iff.rfl

/-- Strict positivity branch semantics on `PosBranch.pos`. -/
@[simp, scoped grind =]
theorem branchPred_pos {R : Type u} [Zero R] [LT R] (v : R) :
    BranchSem.branchPred PosBranch.pos v ↔ 0 < v := Iff.rfl

/-- Typeclass witnessing that branch-test alphabet `β` over a field `K` admits a constant-depth
division-free zero test: either a direct `v = 0` test (`directZero = true`, as in `EqBranch`) or
a strict sign test satisfying `branchPred zeroKind v ∨ branchPred zeroKind (-v) ↔ v ≠ 0`
(`directZero = false`, as in `PosBranch` over a linearly ordered field). -/
class HasZeroTest (β : Type) (K : Type u) [Field K] [BranchSem β K] : Type where
  /-- Branch kind used to test whether a field element is zero. -/
  zeroKind : β
  /-- Whether `branchPred zeroKind` directly tests `v = 0` (`true`) or tests a strict sign with
  `branchPred zeroKind v ∨ branchPred zeroKind (-v) ↔ v ≠ 0` (`false`). -/
  directZero : Bool
  /-- Soundness of `zeroKind` as a zero test over `K`. -/
  zeroKind_spec : ∀ v : K,
    if directZero then
      (BranchSem.branchPred zeroKind v ↔ v = 0)
    else
      (BranchSem.branchPred zeroKind v ∨ BranchSem.branchPred zeroKind (-v) ↔ v ≠ 0)

instance instHasZeroTestEqBranch (K : Type u) [Field K] : HasZeroTest EqBranch K where
  zeroKind := .zero
  directZero := true
  zeroKind_spec _ := Iff.rfl

instance instHasZeroTestPosBranch (R : Type u) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    HasZeroTest PosBranch R where
  zeroKind := .pos
  directZero := false
  zeroKind_spec v := by
    simp only [Bool.false_eq_true, ↓reduceIte, branchPred_pos, Left.neg_pos_iff]
    exact ⟨fun h => h.elim ne_of_gt ne_of_lt, fun h => (lt_or_gt_of_ne h).symm⟩

/-! ### Arithmetic operations and intrinsically scoped operands -/

/-- Binary arithmetic operations of an algebraic computation tree (`+`, `-`, `*`, `/`). -/
inductive AlgOp : Type
  /-- Addition `a + b`. -/
  | add
  /-- Subtraction `a - b`. -/
  | sub
  /-- Multiplication `a * b`. -/
  | mul
  /-- Division `a / b` (terminating with `none` when `b = 0`). -/
  | div
  deriving DecidableEq

/-- Operands of an algebraic computation tree over a field `K` with input coordinate type `σ`
and `k` previously computed values in scope. -/
inductive AlgArg (K : Type u) (σ : Type*) (k : ℕ) : Type _
  /-- Input coordinate `i`. -/
  | input (i : σ)
  /-- Field constant `c : K`. -/
  | const (c : K)
  /-- Previously computed value at 0-based index `j : Fin k`. -/
  | val (j : Fin k)

/-- Weaken an operand from `k` to `k + 1` computed values in scope. -/
@[expose] def AlgArg.castSucc {K : Type u} {σ : Type*} {k : ℕ} :
    AlgArg K σ k → AlgArg K σ (k + 1)
  | .input i => .input i
  | .const c => .const c
  | .val j => .val j.castSucc

/-- Weakening an input operand leaves it unchanged. -/
@[simp, scoped grind =]
theorem AlgArg.castSucc_input {K : Type u} {σ : Type*} {k : ℕ} (i : σ) :
    (AlgArg.input i : AlgArg K σ k).castSucc = .input i := rfl

/-- Weakening a constant operand leaves it unchanged. -/
@[simp, scoped grind =]
theorem AlgArg.castSucc_const {K : Type u} {σ : Type*} {k : ℕ} (c : K) :
    (AlgArg.const c : AlgArg K σ k).castSucc = .const c := rfl

/-- Weakening a computed-value operand applies `Fin.castSucc` to its index. -/
@[simp, scoped grind =]
theorem AlgArg.castSucc_val {K : Type u} {σ : Type*} {k : ℕ} (j : Fin k) :
    (AlgArg.val j : AlgArg K σ k).castSucc = .val j.castSucc := rfl

/-- Evaluate a scoped operand at input `x : σ → K` and computed-value tuple `vals : Fin k → K`. -/
@[expose] def AlgArg.eval {K : Type u} {σ : Type*} {k : ℕ} (x : σ → K) (vals : Fin k → K) :
    AlgArg K σ k → K
  | .input i => x i
  | .const c => c
  | .val j => vals j

/-- Evaluating an input operand returns `x i`. -/
@[simp, scoped grind =]
theorem AlgArg.eval_input {K : Type u} {σ : Type*} {k : ℕ} (x : σ → K) (vals : Fin k → K)
    (i : σ) : (AlgArg.input i : AlgArg K σ k).eval x vals = x i := rfl

/-- Evaluating a constant operand returns `c`. -/
@[simp, scoped grind =]
theorem AlgArg.eval_const {K : Type u} {σ : Type*} {k : ℕ} (x : σ → K) (vals : Fin k → K)
    (c : K) : (AlgArg.const c : AlgArg K σ k).eval x vals = c := rfl

/-- Evaluating a computed-value operand looks up `vals j`. -/
@[simp, scoped grind =]
theorem AlgArg.eval_val {K : Type u} {σ : Type*} {k : ℕ} (x : σ → K) (vals : Fin k → K)
    (j : Fin k) : (AlgArg.val j : AlgArg K σ k).eval x vals = vals j := rfl

/-- Appending a newly computed value preserves the evaluation of every weakened operand. -/
@[simp, scoped grind =]
theorem AlgArg.eval_castSucc {K : Type u} {σ : Type*} {k : ℕ}
    (x : σ → K) (vals : Fin k → K) (v : K) (a : AlgArg K σ k) :
    a.castSucc.eval x (Fin.snoc vals v) = a.eval x vals := by
  cases a <;> simp

/-! ### Scope-indexed algebraic computation trees -/

/-- Field-polymorphic algebraic computation tree over `K` with operations `+`, `-`, `*`, `/`,
branch tests indexed by `β` (`EqBranch` for `v = 0` or `PosBranch` for `0 < v`), scope-indexed
leaf outputs `α : ℕ → Type*` (e.g. `fun _ => Bool` for decision trees or `AlgArg K σ` for function
trees), and `k` previously computed values in scope. -/
inductive AlgTree (K : Type u) (σ : Type*) (α : ℕ → Type*) (β : Type) : ℕ → Type _
  /-- Leaf outputting `out : α k` with `k` computed values in scope. -/
  | leaf {k : ℕ} (out : α k) : AlgTree K σ α β k
  /-- Compute `op a b`, append the result (advancing scope `k ↦ k + 1`), and continue with
  `next`. -/
  | comp {k : ℕ} (op : AlgOp) (a b : AlgArg K σ k) (next : AlgTree K σ α β (k + 1)) :
      AlgTree K σ α β k
  /-- Branch to `yes` if `BranchSem.branchPred kind v`, else to `no`. -/
  | branch {k : ℕ} (kind : β) (v : AlgArg K σ k) (yes no : AlgTree K σ α β k) :
      AlgTree K σ α β k

/-- Ordered algebraic computation tree over `R` with strict positivity tests `0 < v` vs `v ≤ 0`
(specialization of `AlgTree R σ α PosBranch k`, defaulting to root scope `k = 0`). -/
abbrev OrdAlgTree (R : Type u) (σ : Type*) (α : ℕ → Type*) (k : ℕ := 0) :=
  AlgTree R σ α PosBranch k

/-- Terminal configuration of an `AlgTree` execution: final scope size `len`, leaf output
`out : α len`, and computed-value environment `vals : Fin len → K`. -/
structure AlgRunResult (K : Type u) (α : ℕ → Type*) : Type _ where
  /-- Number of computed values produced along the executed path. -/
  len : ℕ
  /-- Leaf output at the terminal scope `len`. -/
  out : α len
  /-- Computed values along the executed path. -/
  vals : Fin len → K

/-- Maximum number of internal computation and branch nodes along any root-to-leaf path. -/
@[expose] def AlgTree.depth {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} :
    {k : ℕ} → AlgTree K σ α β k → ℕ
  | _, .leaf _ => 0
  | _, .comp _ _ _ next => next.depth + 1
  | _, .branch _ _ yes no => max yes.depth no.depth + 1

/-- Depth of a leaf is `0`. -/
@[simp, scoped grind =]
theorem AlgTree.depth_leaf {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} {k : ℕ}
    (out : α k) : (AlgTree.leaf out : AlgTree K σ α β k).depth = 0 := rfl

/-- Depth of a `.comp` node is `next.depth + 1`. -/
@[simp, scoped grind =]
theorem AlgTree.depth_comp {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} {k : ℕ}
    (op : AlgOp) (a b : AlgArg K σ k) (next : AlgTree K σ α β (k + 1)) :
    (AlgTree.comp op a b next).depth = next.depth + 1 := rfl

/-- Depth of a `.branch` node is `max yes.depth no.depth + 1`. -/
@[simp, scoped grind =]
theorem AlgTree.depth_branch {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} {k : ℕ}
    (kind : β) (v : AlgArg K σ k) (yes no : AlgTree K σ α β k) :
    (AlgTree.branch kind v yes no).depth = max yes.depth no.depth + 1 := rfl

/-- Division-free predicate on `AlgTree`. -/
@[expose] def AlgTree.IsDivFree {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} :
    {k : ℕ} → AlgTree K σ α β k → Prop
  | _, .leaf _ => True
  | _, .comp op _ _ next => op ≠ .div ∧ next.IsDivFree
  | _, .branch _ _ yes no => yes.IsDivFree ∧ no.IsDivFree

/-- Every leaf is division-free. -/
@[simp, scoped grind .]
theorem AlgTree.isDivFree_leaf {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} {k : ℕ}
    (out : α k) : (AlgTree.leaf out : AlgTree K σ α β k).IsDivFree := trivial

/-- A `.comp` node is division-free iff `op ≠ .div` and `next` is division-free. -/
@[simp, scoped grind =]
theorem AlgTree.isDivFree_comp {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} {k : ℕ}
    (op : AlgOp) (a b : AlgArg K σ k) (next : AlgTree K σ α β (k + 1)) :
    (AlgTree.comp op a b next).IsDivFree ↔ op ≠ .div ∧ next.IsDivFree := Iff.rfl

/-- A `.branch` node is division-free iff both children are division-free. -/
@[simp, scoped grind =]
theorem AlgTree.isDivFree_branch {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} {k : ℕ}
    (kind : β) (v : AlgArg K σ k) (yes no : AlgTree K σ α β k) :
    (AlgTree.branch kind v yes no).IsDivFree ↔ yes.IsDivFree ∧ no.IsDivFree := Iff.rfl

/-- Multiplicative depth of a division-free `AlgTree` (`mul` costs `1`, `add`/`sub`/branches cost
`0`). -/
@[expose] def AlgTree.mulDepth {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} :
    {k : ℕ} → AlgTree K σ α β k → ℕ
  | _, .leaf _ => 0
  | _, .comp .mul _ _ next => next.mulDepth + 1
  | _, .comp _ _ _ next => next.mulDepth
  | _, .branch _ _ yes no => max yes.mulDepth no.mulDepth

/-- Multiplicative depth of a leaf is `0`. -/
@[simp, scoped grind =]
theorem AlgTree.mulDepth_leaf {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} {k : ℕ}
    (out : α k) : (AlgTree.leaf out : AlgTree K σ α β k).mulDepth = 0 := rfl

/-- Multiplicative depth of an `.add` computation node equals `next.mulDepth`. -/
@[simp, scoped grind =]
theorem AlgTree.mulDepth_comp_add {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} {k : ℕ}
    (a b : AlgArg K σ k) (next : AlgTree K σ α β (k + 1)) :
    (AlgTree.comp .add a b next).mulDepth = next.mulDepth := rfl

/-- Multiplicative depth of a `.sub` computation node equals `next.mulDepth`. -/
@[simp, scoped grind =]
theorem AlgTree.mulDepth_comp_sub {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} {k : ℕ}
    (a b : AlgArg K σ k) (next : AlgTree K σ α β (k + 1)) :
    (AlgTree.comp .sub a b next).mulDepth = next.mulDepth := rfl

/-- Multiplicative depth of a `.mul` computation node equals `next.mulDepth + 1`. -/
@[simp, scoped grind =]
theorem AlgTree.mulDepth_comp_mul {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} {k : ℕ}
    (a b : AlgArg K σ k) (next : AlgTree K σ α β (k + 1)) :
    (AlgTree.comp .mul a b next).mulDepth = next.mulDepth + 1 := rfl

/-- Multiplicative depth of a `.div` computation node equals `next.mulDepth`. -/
@[simp, scoped grind =]
theorem AlgTree.mulDepth_comp_div {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} {k : ℕ}
    (a b : AlgArg K σ k) (next : AlgTree K σ α β (k + 1)) :
    (AlgTree.comp .div a b next).mulDepth = next.mulDepth := rfl

/-- Multiplicative depth of a `.branch` node equals `max yes.mulDepth no.mulDepth`. -/
@[simp, scoped grind =]
theorem AlgTree.mulDepth_branch {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} {k : ℕ}
    (kind : β) (v : AlgArg K σ k) (yes no : AlgTree K σ α β k) :
    (AlgTree.branch kind v yes no).mulDepth = max yes.mulDepth no.mulDepth := rfl

/-- Multiplicative depth never exceeds total depth. -/
theorem AlgTree.mulDepth_le_depth {K : Type u} {σ : Type*} {α : ℕ → Type*} {β : Type} {k : ℕ}
    (T : AlgTree K σ α β k) : T.mulDepth ≤ T.depth := by
  induction T with
  | leaf _ => exact le_rfl
  | comp op _ _ _ ih => cases op <;> simp <;> omega
  | branch _ _ _ _ ihY ihN => simp; omega

scoped grind_pattern AlgTree.mulDepth_le_depth => T.mulDepth

/-! ### Operational semantics -/

/-- Execute an `AlgTree` from a scoped tuple `vals : Fin k → K` of previously computed values,
returning the terminal scope, leaf output, and computed values, or `none` if a division by zero
occurs. -/
noncomputable def AlgTree.runFrom {K : Type u} [Field K] {σ : Type*} {α : ℕ → Type*} {β : Type}
    [BranchSem β K] (x : σ → K) :
    {k : ℕ} → (Fin k → K) → AlgTree K σ α β k → Option (AlgRunResult K α)
  | k, vals, .leaf out => some ⟨k, out, vals⟩
  | _, vals, .comp .add a b next => next.runFrom x (Fin.snoc vals (a.eval x vals + b.eval x vals))
  | _, vals, .comp .sub a b next => next.runFrom x (Fin.snoc vals (a.eval x vals - b.eval x vals))
  | _, vals, .comp .mul a b next => next.runFrom x (Fin.snoc vals (a.eval x vals * b.eval x vals))
  | _, vals, .comp .div a b next =>
      let bv := b.eval x vals
      @ite _ (bv = 0) (Classical.propDecidable _) none
        (next.runFrom x (Fin.snoc vals (a.eval x vals / bv)))
  | _, vals, .branch k v yes no =>
      @ite _ (BranchSem.branchPred k (v.eval x vals)) (Classical.propDecidable _)
        (yes.runFrom x vals) (no.runFrom x vals)

/-- Evaluate a scope-independent-output `AlgTree` from computed values `vals`, returning its leaf
output (or `none` on division by zero). -/
@[expose] noncomputable def AlgTree.evalFrom {K : Type u} [Field K] {σ γ : Type*} {β : Type}
    [BranchSem β K] {k : ℕ} (T : AlgTree K σ (fun _ => γ) β k) (x : σ → K) (vals : Fin k → K) :
    Option γ :=
  (T.runFrom x vals).map AlgRunResult.out

/-- Evaluate a scope-independent-output `AlgTree` from the root, returning its leaf output (or
`none` on division by zero). -/
@[expose] noncomputable def AlgTree.eval {K : Type u} [Field K] {σ γ : Type*} {β : Type}
    [BranchSem β K] (T : AlgTree K σ (fun _ => γ) β 0) (x : σ → K) : Option γ :=
  T.evalFrom x Fin.elim0

/-- Evaluate a scalar-output `AlgTree K σ (AlgArg K σ) β k` from computed values `vals`, returning
the field value referenced by its leaf operand (or `none` on division by zero). -/
@[expose] noncomputable def AlgTree.evalArgFrom {K : Type u} [Field K] {σ : Type*} {β : Type}
    [BranchSem β K] {k : ℕ} (T : AlgTree K σ (AlgArg K σ) β k) (x : σ → K) (vals : Fin k → K) :
    Option K :=
  (T.runFrom x vals).map fun r => r.out.eval x r.vals

/-- Evaluate a scalar-output `AlgTree K σ (AlgArg K σ) β 0` from the root, returning the field
value referenced by its leaf operand (or `none` on division by zero). -/
@[expose] noncomputable def AlgTree.evalArg {K : Type u} [Field K] {σ : Type*} {β : Type}
    [BranchSem β K] (T : AlgTree K σ (AlgArg K σ) β 0) (x : σ → K) : Option K :=
  T.evalArgFrom x Fin.elim0

/-- Acceptance predicate of a Boolean decision tree: execution reaches `some true` without dividing
by zero. -/
@[expose] def AlgTree.Accepts {K : Type u} [Field K] {σ : Type*} {β : Type} [BranchSem β K]
    (T : AlgTree K σ (fun _ => Bool) β 0) (x : σ → K) : Prop :=
  T.eval x = some true

/-- Unfolding equation for `AlgTree.runFrom` on a leaf. -/
@[simp, scoped grind =]
theorem AlgTree.runFrom_leaf {K : Type u} [Field K] {σ : Type*} {α : ℕ → Type*} {β : Type}
    [BranchSem β K] {k : ℕ} (x : σ → K) (vals : Fin k → K) (out : α k) :
    (AlgTree.leaf out : AlgTree K σ α β k).runFrom x vals = some ⟨k, out, vals⟩ := by
  rw [AlgTree.runFrom]

/-- Unfolding equation for `AlgTree.runFrom` on an `.add` computation node. -/
@[simp, scoped grind =]
theorem AlgTree.runFrom_comp_add {K : Type u} [Field K] {σ : Type*} {α : ℕ → Type*} {β : Type}
    [BranchSem β K] {k : ℕ} (x : σ → K) (vals : Fin k → K) (a b : AlgArg K σ k)
    (next : AlgTree K σ α β (k + 1)) :
    (AlgTree.comp .add a b next).runFrom x vals =
      next.runFrom x (Fin.snoc vals (a.eval x vals + b.eval x vals)) := by
  rw [AlgTree.runFrom]

/-- Unfolding equation for `AlgTree.runFrom` on a `.sub` computation node. -/
@[simp, scoped grind =]
theorem AlgTree.runFrom_comp_sub {K : Type u} [Field K] {σ : Type*} {α : ℕ → Type*} {β : Type}
    [BranchSem β K] {k : ℕ} (x : σ → K) (vals : Fin k → K) (a b : AlgArg K σ k)
    (next : AlgTree K σ α β (k + 1)) :
    (AlgTree.comp .sub a b next).runFrom x vals =
      next.runFrom x (Fin.snoc vals (a.eval x vals - b.eval x vals)) := by
  rw [AlgTree.runFrom]

/-- Unfolding equation for `AlgTree.runFrom` on a `.mul` computation node. -/
@[simp, scoped grind =]
theorem AlgTree.runFrom_comp_mul {K : Type u} [Field K] {σ : Type*} {α : ℕ → Type*} {β : Type}
    [BranchSem β K] {k : ℕ} (x : σ → K) (vals : Fin k → K) (a b : AlgArg K σ k)
    (next : AlgTree K σ α β (k + 1)) :
    (AlgTree.comp .mul a b next).runFrom x vals =
      next.runFrom x (Fin.snoc vals (a.eval x vals * b.eval x vals)) := by
  rw [AlgTree.runFrom]

/-- Unfolding equation for `AlgTree.runFrom` on a `.div` computation node. -/
theorem AlgTree.runFrom_comp_div {K : Type u} [Field K] {σ : Type*} {α : ℕ → Type*} {β : Type}
    [BranchSem β K] {k : ℕ} (x : σ → K) (vals : Fin k → K) (a b : AlgArg K σ k)
    (next : AlgTree K σ α β (k + 1)) :
    (AlgTree.comp .div a b next).runFrom x vals =
      @ite _ (b.eval x vals = 0) (Classical.propDecidable _) none
        (next.runFrom x (Fin.snoc vals (a.eval x vals / b.eval x vals))) := by
  rw [AlgTree.runFrom]

/-- Unfolding equation for `AlgTree.runFrom` on a `.branch` node. -/
theorem AlgTree.runFrom_branch {K : Type u} [Field K] {σ : Type*} {α : ℕ → Type*} {β : Type}
    [BranchSem β K] {k : ℕ} (x : σ → K) (vals : Fin k → K) (kind : β) (v : AlgArg K σ k)
    (yes no : AlgTree K σ α β k) :
    (AlgTree.branch kind v yes no).runFrom x vals =
      @ite _ (BranchSem.branchPred kind (v.eval x vals)) (Classical.propDecidable _)
        (yes.runFrom x vals) (no.runFrom x vals) := by
  rw [AlgTree.runFrom]

/-- Unfolding equation for `AlgTree.evalFrom` on a leaf. -/
@[simp, scoped grind =]
theorem AlgTree.evalFrom_leaf {K : Type u} [Field K] {σ γ : Type*} {β : Type} [BranchSem β K]
    {k : ℕ} (x : σ → K) (vals : Fin k → K) (out : γ) :
    (AlgTree.leaf out : AlgTree K σ (fun _ => γ) β k).evalFrom x vals = some out := by
  simp only [AlgTree.evalFrom, AlgTree.runFrom_leaf, Option.map_some]

/-- Unfolding equation for `AlgTree.evalFrom` on an `.add` computation node. -/
@[simp, scoped grind =]
theorem AlgTree.evalFrom_comp_add {K : Type u} [Field K] {σ γ : Type*} {β : Type} [BranchSem β K]
    {k : ℕ} (x : σ → K) (vals : Fin k → K) (a b : AlgArg K σ k)
    (next : AlgTree K σ (fun _ => γ) β (k + 1)) :
    (AlgTree.comp .add a b next).evalFrom x vals =
      next.evalFrom x (Fin.snoc vals (a.eval x vals + b.eval x vals)) := by
  simp only [AlgTree.evalFrom, AlgTree.runFrom_comp_add]

/-- Unfolding equation for `AlgTree.evalFrom` on a `.sub` computation node. -/
@[simp, scoped grind =]
theorem AlgTree.evalFrom_comp_sub {K : Type u} [Field K] {σ γ : Type*} {β : Type} [BranchSem β K]
    {k : ℕ} (x : σ → K) (vals : Fin k → K) (a b : AlgArg K σ k)
    (next : AlgTree K σ (fun _ => γ) β (k + 1)) :
    (AlgTree.comp .sub a b next).evalFrom x vals =
      next.evalFrom x (Fin.snoc vals (a.eval x vals - b.eval x vals)) := by
  simp only [AlgTree.evalFrom, AlgTree.runFrom_comp_sub]

/-- Unfolding equation for `AlgTree.evalFrom` on a `.mul` computation node. -/
@[simp, scoped grind =]
theorem AlgTree.evalFrom_comp_mul {K : Type u} [Field K] {σ γ : Type*} {β : Type} [BranchSem β K]
    {k : ℕ} (x : σ → K) (vals : Fin k → K) (a b : AlgArg K σ k)
    (next : AlgTree K σ (fun _ => γ) β (k + 1)) :
    (AlgTree.comp .mul a b next).evalFrom x vals =
      next.evalFrom x (Fin.snoc vals (a.eval x vals * b.eval x vals)) := by
  simp only [AlgTree.evalFrom, AlgTree.runFrom_comp_mul]

/-- Unfolding equation for `AlgTree.evalFrom` on a `.div` computation node. -/
theorem AlgTree.evalFrom_comp_div {K : Type u} [Field K] {σ γ : Type*} {β : Type} [BranchSem β K]
    {k : ℕ} (x : σ → K) (vals : Fin k → K) (a b : AlgArg K σ k)
    (next : AlgTree K σ (fun _ => γ) β (k + 1)) :
    (AlgTree.comp .div a b next).evalFrom x vals =
      @ite _ (b.eval x vals = 0) (Classical.propDecidable _) none
        (next.evalFrom x (Fin.snoc vals (a.eval x vals / b.eval x vals))) := by
  classical
  simp only [AlgTree.evalFrom, AlgTree.runFrom_comp_div]
  split_ifs <;> rfl

/-- Unfolding equation for `AlgTree.evalFrom` on a `.branch` node. -/
theorem AlgTree.evalFrom_branch {K : Type u} [Field K] {σ γ : Type*} {β : Type} [BranchSem β K]
    {k : ℕ} (x : σ → K) (vals : Fin k → K) (kind : β) (v : AlgArg K σ k)
    (yes no : AlgTree K σ (fun _ => γ) β k) :
    (AlgTree.branch kind v yes no).evalFrom x vals =
      @ite _ (BranchSem.branchPred kind (v.eval x vals)) (Classical.propDecidable _)
        (yes.evalFrom x vals) (no.evalFrom x vals) := by
  classical
  simp only [AlgTree.evalFrom, AlgTree.runFrom_branch]
  split_ifs <;> rfl

/-- Unfolding equation for `AlgTree.evalArgFrom` on a leaf. -/
@[simp, scoped grind =]
theorem AlgTree.evalArgFrom_leaf {K : Type u} [Field K] {σ : Type*} {β : Type} [BranchSem β K]
    {k : ℕ} (x : σ → K) (vals : Fin k → K) (out : AlgArg K σ k) :
    (AlgTree.leaf out : AlgTree K σ (AlgArg K σ) β k).evalArgFrom x vals =
      some (out.eval x vals) := by
  simp only [AlgTree.evalArgFrom, AlgTree.runFrom_leaf, Option.map_some]

/-- Unfolding equation for `AlgTree.evalArgFrom` on an `.add` computation node. -/
@[simp, scoped grind =]
theorem AlgTree.evalArgFrom_comp_add {K : Type u} [Field K] {σ : Type*} {β : Type} [BranchSem β K]
    {k : ℕ} (x : σ → K) (vals : Fin k → K) (a b : AlgArg K σ k)
    (next : AlgTree K σ (AlgArg K σ) β (k + 1)) :
    (AlgTree.comp .add a b next).evalArgFrom x vals =
      next.evalArgFrom x (Fin.snoc vals (a.eval x vals + b.eval x vals)) := by
  simp only [AlgTree.evalArgFrom, AlgTree.runFrom_comp_add]

/-- Unfolding equation for `AlgTree.evalArgFrom` on a `.sub` computation node. -/
@[simp, scoped grind =]
theorem AlgTree.evalArgFrom_comp_sub {K : Type u} [Field K] {σ : Type*} {β : Type} [BranchSem β K]
    {k : ℕ} (x : σ → K) (vals : Fin k → K) (a b : AlgArg K σ k)
    (next : AlgTree K σ (AlgArg K σ) β (k + 1)) :
    (AlgTree.comp .sub a b next).evalArgFrom x vals =
      next.evalArgFrom x (Fin.snoc vals (a.eval x vals - b.eval x vals)) := by
  simp only [AlgTree.evalArgFrom, AlgTree.runFrom_comp_sub]

/-- Unfolding equation for `AlgTree.evalArgFrom` on a `.mul` computation node. -/
@[simp, scoped grind =]
theorem AlgTree.evalArgFrom_comp_mul {K : Type u} [Field K] {σ : Type*} {β : Type} [BranchSem β K]
    {k : ℕ} (x : σ → K) (vals : Fin k → K) (a b : AlgArg K σ k)
    (next : AlgTree K σ (AlgArg K σ) β (k + 1)) :
    (AlgTree.comp .mul a b next).evalArgFrom x vals =
      next.evalArgFrom x (Fin.snoc vals (a.eval x vals * b.eval x vals)) := by
  simp only [AlgTree.evalArgFrom, AlgTree.runFrom_comp_mul]

/-- Unfolding equation for `AlgTree.evalArgFrom` on a `.div` computation node. -/
theorem AlgTree.evalArgFrom_comp_div {K : Type u} [Field K] {σ : Type*} {β : Type} [BranchSem β K]
    {k : ℕ} (x : σ → K) (vals : Fin k → K) (a b : AlgArg K σ k)
    (next : AlgTree K σ (AlgArg K σ) β (k + 1)) :
    (AlgTree.comp .div a b next).evalArgFrom x vals =
      @ite _ (b.eval x vals = 0) (Classical.propDecidable _) none
        (next.evalArgFrom x (Fin.snoc vals (a.eval x vals / b.eval x vals))) := by
  classical
  simp only [AlgTree.evalArgFrom, AlgTree.runFrom_comp_div]
  split_ifs <;> rfl

/-- Unfolding equation for `AlgTree.evalArgFrom` on a `.branch` node. -/
theorem AlgTree.evalArgFrom_branch {K : Type u} [Field K] {σ : Type*} {β : Type} [BranchSem β K]
    {k : ℕ} (x : σ → K) (vals : Fin k → K) (kind : β) (v : AlgArg K σ k)
    (yes no : AlgTree K σ (AlgArg K σ) β k) :
    (AlgTree.branch kind v yes no).evalArgFrom x vals =
      @ite _ (BranchSem.branchPred kind (v.eval x vals)) (Classical.propDecidable _)
        (yes.evalArgFrom x vals) (no.evalArgFrom x vals) := by
  classical
  simp only [AlgTree.evalArgFrom, AlgTree.runFrom_branch]
  split_ifs <;> rfl

/-- Root evaluation `T.eval x` equals `T.evalFrom x Fin.elim0`. -/
@[scoped grind =]
theorem AlgTree.eval_eq_evalFrom {K : Type u} [Field K] {σ γ : Type*} {β : Type} [BranchSem β K]
    (T : AlgTree K σ (fun _ => γ) β 0) (x : σ → K) :
    T.eval x = T.evalFrom x Fin.elim0 := rfl

/-- Root scalar evaluation `T.evalArg x` equals `T.evalArgFrom x Fin.elim0`. -/
@[scoped grind =]
theorem AlgTree.evalArg_eq_evalArgFrom {K : Type u} [Field K] {σ : Type*} {β : Type}
    [BranchSem β K] (T : AlgTree K σ (AlgArg K σ) β 0) (x : σ → K) :
    T.evalArg x = T.evalArgFrom x Fin.elim0 := rfl

/-- Constant-depth (`≤ 3`), division-free Boolean zero-test tree returning `some ifZero` when
`v.eval x vals = 0` and `some ifNonZero` when `v.eval x vals ≠ 0`. -/
@[expose] def AlgTree.zeroTest {K : Type u} [Field K] {σ : Type*} {β : Type}
    [BranchSem β K] [HasZeroTest β K] {k : ℕ}
    (v : AlgArg K σ k) (ifZero ifNonZero : Bool) :
    AlgTree K σ (fun _ => Bool) β k :=
  if HasZeroTest.directZero (β := β) (K := K) then
    .branch (HasZeroTest.zeroKind (K := K)) v (.leaf ifZero) (.leaf ifNonZero)
  else
    .branch (HasZeroTest.zeroKind (K := K)) v (.leaf ifNonZero)
      (.comp .sub (.const 0) v
        (.branch (HasZeroTest.zeroKind (K := K)) (.val (Fin.last k))
          (.leaf ifNonZero) (.leaf ifZero)))

/-- `AlgTree.zeroTest` has depth at most `3`. -/
theorem AlgTree.depth_zeroTest_le {K : Type u} [Field K] {σ : Type*} {β : Type}
    [BranchSem β K] [HasZeroTest β K] {k : ℕ}
    (v : AlgArg K σ k) (ifZero ifNonZero : Bool) :
    (AlgTree.zeroTest (β := β) v ifZero ifNonZero).depth ≤ 3 := by
  unfold AlgTree.zeroTest
  split_ifs <;> simp only [AlgTree.depth_branch, AlgTree.depth_comp, AlgTree.depth_leaf] <;> decide

/-- `AlgTree.zeroTest` returns `some ifZero` when `v` evaluates to `0`. -/
theorem AlgTree.evalFrom_zeroTest_eq_zero {K : Type u} [Field K] {σ : Type*} {β : Type}
    [BranchSem β K] [HasZeroTest β K] {k : ℕ}
    (v : AlgArg K σ k) (ifZero ifNonZero : Bool) (x : σ → K) (vals : Fin k → K)
    (hv : v.eval x vals = 0) :
    (AlgTree.zeroTest (β := β) v ifZero ifNonZero).evalFrom x vals = some ifZero := by
  have hspec := HasZeroTest.zeroKind_spec (β := β) (v.eval x vals)
  unfold AlgTree.zeroTest
  cases hd : HasZeroTest.directZero (β := β) (K := K) with
  | true =>
    simp only [hd, ↓reduceIte] at hspec ⊢
    rw [AlgTree.evalFrom_branch]
    split_ifs with h
    · exact AlgTree.evalFrom_leaf ..
    · exact absurd (hspec.mpr hv) h
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at hspec ⊢
    rw [AlgTree.evalFrom_branch]
    split_ifs with h1
    · exact absurd hv (hspec.mp (.inl h1))
    · rw [AlgTree.evalFrom_comp_sub, AlgTree.evalFrom_branch]
      split_ifs with h2
      · simp only [AlgArg.eval_val, Fin.snoc_last, AlgArg.eval_const, zero_sub] at h2
        exact absurd hv (hspec.mp (.inr h2))
      · exact AlgTree.evalFrom_leaf ..

/-- `AlgTree.zeroTest` returns `some ifNonZero` when `v` evaluates to a nonzero value. -/
theorem AlgTree.evalFrom_zeroTest_ne_zero {K : Type u} [Field K] {σ : Type*} {β : Type}
    [BranchSem β K] [HasZeroTest β K] {k : ℕ}
    (v : AlgArg K σ k) (ifZero ifNonZero : Bool) (x : σ → K) (vals : Fin k → K)
    (hv : v.eval x vals ≠ 0) :
    (AlgTree.zeroTest (β := β) v ifZero ifNonZero).evalFrom x vals = some ifNonZero := by
  have hspec := HasZeroTest.zeroKind_spec (β := β) (v.eval x vals)
  unfold AlgTree.zeroTest
  cases hd : HasZeroTest.directZero (β := β) (K := K) with
  | true =>
    simp only [hd, ↓reduceIte] at hspec ⊢
    rw [AlgTree.evalFrom_branch]
    split_ifs with h
    · exact absurd (hspec.mp h) hv
    · exact AlgTree.evalFrom_leaf ..
  | false =>
    simp only [hd, Bool.false_eq_true, ↓reduceIte] at hspec ⊢
    rw [AlgTree.evalFrom_branch]
    split_ifs with h1
    · exact AlgTree.evalFrom_leaf ..
    · rw [AlgTree.evalFrom_comp_sub, AlgTree.evalFrom_branch]
      split_ifs with h2
      · exact AlgTree.evalFrom_leaf ..
      · simp only [AlgArg.eval_val, Fin.snoc_last, AlgArg.eval_const, zero_sub] at h2
        exact absurd ((hspec.mpr hv).resolve_left h1) h2

/-! ### Nonuniform algebraic language families and `ADT_poly` -/

/-- A nonuniform language family over a field `K`: at size parameter `n`, a subset of
`K ^ (inputDim n)`. -/
structure AlgLanguage (K : Type u) : Type u where
  /-- Number of field input coordinates at size parameter `n`. -/
  inputDim : ℕ → ℕ
  /-- Accepted points at size parameter `n`. -/
  mem (n : ℕ) : Set (Fin (inputDim n) → K)

/-- Index-parameterized polynomial-depth algebraic decision tree class `ADT_poly`: languages
whose input dimension is polynomially bounded and that are totally decided by `AlgTree`s of depth
`T.depth ≤ d n`, returning `some true` on `L.mem n` and `some false` outside `L.mem n` without
dividing by zero (allowing up to `2 ^ (d n)` leaves and `2 ^ (d n + 1) - 1` total nodes, with no
polynomial bound on tree size or restriction on hardcoded field constants). -/
@[expose, nolint defsWithUnderscore] def ADT_poly (K : Type u) [Field K]
    (β : Type := EqBranch) [BranchSem β K] : Set (AlgLanguage K) :=
  {L | PolynomiallyBounded L.inputDim ∧
    ∃ d : ℕ → ℕ, PolynomiallyBounded d ∧
      ∀ n, ∃ T : AlgTree K (Fin (L.inputDim n)) (fun _ => Bool) β 0,
        T.depth ≤ d n ∧
        ∀ x, (x ∈ L.mem n → T.eval x = some true) ∧
          (x ∉ L.mem n → T.eval x = some false)}

end Cslib.BSS
