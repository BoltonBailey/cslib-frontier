/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, a new file `Mathlib/Analysis/ODE/Interconnection.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.TransferFunction
public import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Instances.Matrix

/-!
# Series and parallel interconnections of LTI systems

Two `LTISystem`s `S₁ : u ↦ y₁` and `S₂` are connected

* **in series** (`Cslib.ForMathlib.LTISystem.series`, a cascade) when the output of `S₁` is the
  input of `S₂`: `u₂ = y₁`, with input `u` and output `y₂`;
* **in parallel** (`Cslib.ForMathlib.LTISystem.parallel`) when both are driven by the same input
  and their outputs are added: `u₁ = u₂ = u`, `y = y₁ + y₂`.

In both cases the state is `(x₁, x₂)`, indexed by `n₁ ⊕ n₂`, and the realization is the block
system
`A = [[A₁, 0], [B₂ C₁, A₂]]`, `B = [[B₁], [B₂ D₁]]`, `C = [D₂ C₁, C₂]`, `D = D₂ D₁` (series),
`A = [[A₁, 0], [0, A₂]]`, `B = [[B₁], [B₂]]`, `C = [C₁, C₂]`, `D = D₁ + D₂` (parallel).
The feedback interconnection is `Cslib.ForMathlib.LTISystem.feedback` in
`CslibFrontier.Foundations.Analysis.ODE.Feedback`. The connections here are one-way, so no
well-posedness condition arises: a cascade is block lower triangular and a parallel connection
block diagonal.

## Realizations

These realizations mean what their names say: the solutions of the series realization are exactly
the pairs `(x₁, x₂)` in which `x₁` solves `S₁` driven by `u` and `x₂` solves `S₂` driven by the
output `C₁ x₁ + D₁ u` of `S₁` (`Cslib.ForMathlib.LTISystem.isSolutionOn_series_iff`), and its
output is the output of `S₂` (`Cslib.ForMathlib.LTISystem.series_output`). The parallel
realization's solutions are the pairs of solutions of the two parts driven by the same input, and
its output is the sum of their outputs (`Cslib.ForMathlib.LTISystem.isSolutionOn_parallel_iff`,
`Cslib.ForMathlib.LTISystem.parallel_output`).

## Transfer functions

Off the spectra of `A₁` and `A₂`, `H_series = H₂ H₁`
(`Cslib.ForMathlib.LTISystem.transferFunction_series`) and `H_parallel = H₁ + H₂`
(`Cslib.ForMathlib.LTISystem.transferFunction_parallel`), by the resolvent of a block
lower-triangular matrix (`Matrix.inv_smul_one_sub_map_fromBlocks_zero₁₂`).

## Order of composition

Bracketing and order change the realization only by a permutation of the state coordinates,
`Cslib.ForMathlib.LTISystem.reindexState`, which is a similarity transformation by a permutation
matrix and so preserves the transfer function
(`Cslib.ForMathlib.LTISystem.transferFunction_reindexState`, at every `s`) and the response kernel
(`Cslib.ForMathlib.LTISystem.responseKernel_reindexState`, at every `t`). Series composition is
associative (`Cslib.ForMathlib.LTISystem.series_assoc`), and parallel composition is associative
and commutative (`Cslib.ForMathlib.LTISystem.parallel_assoc`,
`Cslib.ForMathlib.LTISystem.parallel_comm`), as equalities of realizations after the permutations
`Equiv.sumAssoc` and `Equiv.sumComm`. The equalities of transfer functions and response kernels
follow by rewriting with these laws and the `@[simp]` lemmas
`Cslib.ForMathlib.LTISystem.transferFunction_reindexState` and
`Cslib.ForMathlib.LTISystem.responseKernel_reindexState`.

## Main definitions

* `Cslib.ForMathlib.LTISystem.series`, `Cslib.ForMathlib.LTISystem.parallel`: the interconnections.
* `Cslib.ForMathlib.LTISystem.reindexState`: relabelling of the state coordinates by an
  equivalence.

## Main results

* `Cslib.ForMathlib.LTISystem.isSolutionOn_series_iff`,
  `Cslib.ForMathlib.LTISystem.series_output`,
  `Cslib.ForMathlib.LTISystem.isSolutionOn_parallel_iff`,
  `Cslib.ForMathlib.LTISystem.parallel_output`: the realizations.
* `Cslib.ForMathlib.LTISystem.transferFunction_series`,
  `Cslib.ForMathlib.LTISystem.transferFunction_parallel`.
* `Cslib.ForMathlib.LTISystem.transferFunction_reindexState`,
  `Cslib.ForMathlib.LTISystem.responseKernel_reindexState`.
* `Cslib.ForMathlib.LTISystem.series_assoc`, `Cslib.ForMathlib.LTISystem.parallel_assoc`,
  `Cslib.ForMathlib.LTISystem.parallel_comm`.
-/

public section

open Set Matrix NormedSpace LTISystem

namespace Cslib.ForMathlib.LTISystem

/-! ### The interconnections -/

section Construction

variable {n n' n₁ n₂ m p q : Type*}

/-- The **series connection** (cascade) of `S₁ : m → p` and `S₂ : p → q`: the output of `S₁` is
the input of `S₂`. The state is `(x₁, x₂)`, the input that of `S₁` and the output that of `S₂`;
the realization is `A = [[A₁, 0], [B₂ C₁, A₂]]`, `B = [[B₁], [B₂ D₁]]`, `C = [D₂ C₁, C₂]`,
`D = D₂ D₁`. -/
@[expose, simps] def series [Fintype p] (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ p q) :
    LTISystem (n₁ ⊕ n₂) m q where
  A := fromBlocks S₁.A 0 (S₂.B * S₁.C) S₂.A
  B := fromRows S₁.B (S₂.B * S₁.D)
  C := fromCols (S₂.D * S₁.C) S₂.C
  D := S₂.D * S₁.D

/-- The **parallel connection** of `S₁, S₂ : m → p`: both are driven by the same input, and the
output is the sum of their outputs. The state is `(x₁, x₂)`; the realization is
`A = [[A₁, 0], [0, A₂]]`, `B = [[B₁], [B₂]]`, `C = [C₁, C₂]`, `D = D₁ + D₂`. -/
@[expose, simps] def parallel (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ m p) :
    LTISystem (n₁ ⊕ n₂) m p where
  A := fromBlocks S₁.A 0 0 S₂.A
  B := fromRows S₁.B S₂.B
  C := fromCols S₁.C S₂.C
  D := S₁.D + S₂.D

/-- The system `S` with its state coordinates relabelled by `e : n ≃ n'`: the state
`x' = x ∘ e.symm` satisfies `ẋ' = A' x' + B' u`, `y = C' x' + D u` with `A' = P A P⁻¹`,
`B' = P B`, `C' = C P⁻¹` for the permutation matrix `P` of `e`. -/
@[expose, simps] def reindexState (e : n ≃ n') (S : LTISystem n m p) : LTISystem n' m p where
  A := S.A.submatrix e.symm e.symm
  B := S.B.submatrix e.symm id
  C := S.C.submatrix id e.symm
  D := S.D

end Construction

/-! ### The realizations -/

section Realization

variable {n₁ n₂ m p q : Type*} [Fintype n₁] [Fintype n₂] [Fintype m]

omit [Fintype n₁] [Fintype n₂] in
/-- A curve in `(n₁ ⊕ n₂) → ℝ` has a derivative within `s` iff both of its parts do. -/
private theorem hasDerivWithinAt_sumElim_iff {x₁ : ℝ → n₁ → ℝ} {x₂ : ℝ → n₂ → ℝ}
    {v₁ : n₁ → ℝ} {v₂ : n₂ → ℝ} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt (fun τ => Sum.elim (x₁ τ) (x₂ τ)) (Sum.elim v₁ v₂) s t ↔
      HasDerivWithinAt x₁ v₁ s t ∧ HasDerivWithinAt x₂ v₂ s t := by
  rw [hasDerivWithinAt_pi, hasDerivWithinAt_pi (φ := x₁), hasDerivWithinAt_pi (φ := x₂),
    Sum.forall]
  rfl

variable (S₁ : LTISystem n₁ m p)

/-- **The series realization is the cascade.** A state curve `(x₁, x₂)` solves the series
connection with input `u` iff `x₁` solves `S₁` with input `u` and `x₂` solves `S₂` with input
the output `C₁ x₁ + D₁ u` of `S₁`. -/
theorem isSolutionOn_series_iff [Fintype p] (S₂ : LTISystem n₂ p q) {u : ℝ → m → ℝ}
    {x₁ : ℝ → n₁ → ℝ} {x₂ : ℝ → n₂ → ℝ} {s : Set ℝ} :
    (series S₁ S₂).IsSolutionOn u (fun t => Sum.elim (x₁ t) (x₂ t)) s ↔
      S₁.IsSolutionOn u x₁ s ∧
        S₂.IsSolutionOn (fun t => S₁.C *ᵥ x₁ t + S₁.D *ᵥ u t) x₂ s := by
  have e : ∀ t, (series S₁ S₂).A *ᵥ Sum.elim (x₁ t) (x₂ t) + (series S₁ S₂).B *ᵥ u t =
      Sum.elim (S₁.A *ᵥ x₁ t + S₁.B *ᵥ u t)
        (S₂.A *ᵥ x₂ t + S₂.B *ᵥ (S₁.C *ᵥ x₁ t + S₁.D *ᵥ u t)) := fun t => by
    rw [series_A, series_B, fromBlocks_mulVec, fromRows_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, ← Sum.elim_add_add, mulVec_add, ← mulVec_mulVec, ← mulVec_mulVec]
    simp only [zero_mulVec, add_zero]
    congr 1
    abel
  simp only [IsSolutionOn, e, hasDerivWithinAt_sumElim_iff, imp_and, forall_and]

/-- **The output of the series realization** is the output of `S₂` driven by the output of
`S₁`. -/
theorem series_output [Fintype p] (S₂ : LTISystem n₂ p q) (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) (v : m → ℝ) :
    (series S₁ S₂).C *ᵥ Sum.elim x₁ x₂ + (series S₁ S₂).D *ᵥ v =
      S₂.C *ᵥ x₂ + S₂.D *ᵥ (S₁.C *ᵥ x₁ + S₁.D *ᵥ v) := by
  rw [series_C, series_D, fromCols_mulVec_sumElim, mulVec_add, ← mulVec_mulVec,
    ← mulVec_mulVec]
  abel

/-- **The parallel realization is the parallel connection.** A state curve `(x₁, x₂)` solves the
parallel connection with input `u` iff `x₁` solves `S₁` and `x₂` solves `S₂`, both with input
`u`. -/
theorem isSolutionOn_parallel_iff (S₂ : LTISystem n₂ m p) {u : ℝ → m → ℝ} {x₁ : ℝ → n₁ → ℝ}
    {x₂ : ℝ → n₂ → ℝ} {s : Set ℝ} :
    (parallel S₁ S₂).IsSolutionOn u (fun t => Sum.elim (x₁ t) (x₂ t)) s ↔
      S₁.IsSolutionOn u x₁ s ∧ S₂.IsSolutionOn u x₂ s := by
  have e : ∀ t, (parallel S₁ S₂).A *ᵥ Sum.elim (x₁ t) (x₂ t) + (parallel S₁ S₂).B *ᵥ u t =
      Sum.elim (S₁.A *ᵥ x₁ t + S₁.B *ᵥ u t) (S₂.A *ᵥ x₂ t + S₂.B *ᵥ u t) := fun t => by
    rw [parallel_A, parallel_B, fromBlocks_mulVec, fromRows_mulVec, Sum.elim_comp_inl,
      Sum.elim_comp_inr, ← Sum.elim_add_add]
    simp only [zero_mulVec, add_zero, zero_add]
  simp only [IsSolutionOn, e, hasDerivWithinAt_sumElim_iff, imp_and, forall_and]

/-- **The output of the parallel realization** is the sum of the outputs of `S₁` and `S₂`. -/
theorem parallel_output (S₂ : LTISystem n₂ m p) (x₁ : n₁ → ℝ) (x₂ : n₂ → ℝ) (v : m → ℝ) :
    (parallel S₁ S₂).C *ᵥ Sum.elim x₁ x₂ + (parallel S₁ S₂).D *ᵥ v =
      (S₁.C *ᵥ x₁ + S₁.D *ᵥ v) + (S₂.C *ᵥ x₂ + S₂.D *ᵥ v) := by
  rw [parallel_C, parallel_D, fromCols_mulVec_sumElim, add_mulVec]
  abel

end Realization

/-! ### Transfer functions -/

section TransferFunction

variable {n₁ n₂ m p q : Type*} [DecidableEq n₁] [DecidableEq n₂] [Fintype n₁] [Fintype n₂]

/-- **The transfer function of a cascade is the product.** Off the spectra of `A₁` and `A₂`,
`H_series s = H₂ s * H₁ s`. -/
theorem transferFunction_series [Fintype p] (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ p q)
    {s : ℂ} (h₁ : IsUnit (s • (1 : Matrix n₁ n₁ ℂ) - S₁.A.map (algebraMap ℝ ℂ)))
    (h₂ : IsUnit (s • (1 : Matrix n₂ n₂ ℂ) - S₂.A.map (algebraMap ℝ ℂ))) :
    (series S₁ S₂).transferFunction s = S₂.transferFunction s * S₁.transferFunction s := by
  rw [transferFunction, series_A, inv_smul_one_sub_map_fromBlocks_zero₁₂ _ _ _ _ h₁ h₂, series_B,
    series_C, series_D, fromRows_map, fromCols_map, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [transferFunction, Matrix.map_mul, Matrix.mul_zero, zero_add, Matrix.mul_add,
    Matrix.add_mul, Matrix.mul_assoc]
  abel

/-- **The transfer function of a parallel connection is the sum.** Off the spectra of `A₁` and
`A₂`, `H_parallel s = H₁ s + H₂ s`. -/
theorem transferFunction_parallel (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ m p) {s : ℂ}
    (h₁ : IsUnit (s • (1 : Matrix n₁ n₁ ℂ) - S₁.A.map (algebraMap ℝ ℂ)))
    (h₂ : IsUnit (s • (1 : Matrix n₂ n₂ ℂ) - S₂.A.map (algebraMap ℝ ℂ))) :
    (parallel S₁ S₂).transferFunction s = S₁.transferFunction s + S₂.transferFunction s := by
  rw [transferFunction, parallel_A, inv_smul_one_sub_map_fromBlocks_zero₁₂ _ _ _ _ h₁ h₂,
    Matrix.map_zero _ (map_zero _), Matrix.mul_zero, Matrix.zero_mul, parallel_B, parallel_C,
    parallel_D, fromRows_map, fromCols_map, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  simp only [transferFunction, Matrix.map_add _ (map_add _), Matrix.mul_zero, add_zero]
  abel_nf

end TransferFunction

/-! ### Relabelling the state -/

section Reindex

variable {n n' m p : Type*} [Fintype n] [DecidableEq n] [Fintype n'] [DecidableEq n']

/-- **Relabelling the state preserves the transfer function**, at every `s` (including the
eigenvalues of `A`, where both sides take the junk value `D`). -/
@[simp]
theorem transferFunction_reindexState (e : n ≃ n') (S : LTISystem n m p) (s : ℂ) :
    (reindexState e S).transferFunction s = S.transferFunction s := by
  have hA : s • (1 : Matrix n' n' ℂ) - (reindexState e S).A.map (algebraMap ℝ ℂ) =
      (s • (1 : Matrix n n ℂ) - S.A.map (algebraMap ℝ ℂ)).submatrix e.symm e.symm := by
    ext i j
    simp [Matrix.one_apply]
  rw [transferFunction, hA, inv_submatrix_equiv, reindexState_B, reindexState_C, reindexState_D,
    ← submatrix_map, ← submatrix_map, submatrix_mul_equiv (e₂ := e.symm),
    submatrix_mul_equiv (e₂ := e.symm), submatrix_id_id, transferFunction]

/-- **Relabelling the state preserves the response kernel**, at every `t`. -/
@[simp]
theorem responseKernel_reindexState (e : n ≃ n') (S : LTISystem n m p) (t : ℝ) :
    (reindexState e S).responseKernel t = S.responseKernel t := by
  have hexp : exp (t • (reindexState e S).A) = (exp (t • S.A)).submatrix e.symm e.symm := by
    open scoped Matrix.Norms.Operator in
    have h := NormedSpace.map_exp (reindexAlgEquiv ℝ ℝ e)
      (by exact continuous_id.matrix_reindex e e) (t • S.A)
    rw [coe_reindexAlgEquiv, reindex_apply, reindex_apply] at h
    exact h.symm
  rw [responseKernel_eq, responseKernel_eq, hexp, reindexState_B, reindexState_C,
    submatrix_mul_equiv (e₂ := e.symm), submatrix_mul_equiv (e₂ := e.symm), submatrix_id_id]

end Reindex

/-! ### Order of composition -/

section Order

variable {n₁ n₂ n₃ m p q r : Type*}

/-- **Series connection is associative up to similarity.** Relabelling the state
`((x₁, x₂), x₃)` of `(S₁ ⟶ S₂) ⟶ S₃` as `(x₁, (x₂, x₃))` gives exactly `S₁ ⟶ (S₂ ⟶ S₃)`. -/
theorem series_assoc [Fintype p] [Fintype q] (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ p q)
    (S₃ : LTISystem n₃ q r) :
    reindexState (Equiv.sumAssoc n₁ n₂ n₃) (series (series S₁ S₂) S₃) =
      series S₁ (series S₂ S₃) := by
  simp only [reindexState, series, mul_fromCols, fromRows_mul, Matrix.mul_assoc]
  congr 1
  · ext (i | i | i) (j | j | j) <;> simp
  · ext (i | i | i) j <;> simp
  · ext i (j | j | j) <;> simp

/-- **Parallel connection is associative up to similarity.** Relabelling the state
`((x₁, x₂), x₃)` as `(x₁, (x₂, x₃))` turns `(S₁ ∥ S₂) ∥ S₃` into `S₁ ∥ (S₂ ∥ S₃)`. -/
theorem parallel_assoc (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ m p)
    (S₃ : LTISystem n₃ m p) :
    reindexState (Equiv.sumAssoc n₁ n₂ n₃) (parallel (parallel S₁ S₂) S₃) =
      parallel S₁ (parallel S₂ S₃) := by
  simp only [reindexState, parallel, add_assoc]
  congr 1
  · ext (i | i | i) (j | j | j) <;> simp
  · ext (i | i | i) j <;> simp
  · ext i (j | j | j) <;> simp

/-- **Parallel connection is commutative up to similarity.** Swapping the state `(x₁, x₂)` to
`(x₂, x₁)` turns `S₁ ∥ S₂` into `S₂ ∥ S₁`. -/
theorem parallel_comm (S₁ : LTISystem n₁ m p) (S₂ : LTISystem n₂ m p) :
    reindexState (Equiv.sumComm n₁ n₂) (parallel S₁ S₂) = parallel S₂ S₁ := by
  simp only [reindexState, parallel, add_comm S₁.D]
  congr 1
  · ext (i | i) (j | j) <;> simp
  · ext (i | i) j <;> simp
  · ext i (j | j) <;> simp

end Order

end Cslib.ForMathlib.LTISystem
