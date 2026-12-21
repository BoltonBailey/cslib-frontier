/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Discrepancy.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Grothendieck
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rigidity.Hadamard
public import Mathlib.Analysis.Matrix.Spectrum
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Tactic.Ring

/-!
# Spectral and Hadamard discrepancy lower bounds and cut-norm upper bound

This module pairs Spencer's upper bound with matching spectral and Hadamard lower bounds as well as
an upper bound by the Alon–Naor cut-norm (`Cslib.ForMathlib.Matrix.cutNorm`):

1. **Quadratic-form & spectral discrepancy lower bounds:**
   * `Cslib.Combinatorics.Discrepancy.mul_card_le_card_mul_sq_matrixDiscrepancy`: if
     `c * ∑ j, (v j) ^ 2 ≤ ∑ i, ((A *ᵥ v) i) ^ 2` for every `v : n → ℝ`, then
     `c * |n| ≤ |m| * (matrixDiscrepancy A) ^ 2`.
   * `Cslib.Combinatorics.Discrepancy.min_eigenvalue_mul_card_le_card_mul_sq_matrixDiscrepancy`:
     specializing to the minimum eigenvalue of the Hermitian Gram matrix `Aᵀ * A` yields
     `λ_min(Aᵀ * A) * |n| ≤ |m| * (matrixDiscrepancy A) ^ 2`.
2. **Hadamard & Sylvester–Hadamard tightness (`Θ(√n)`):**
   * `Cslib.Combinatorics.Discrepancy.sqrt_card_le_matrixDiscrepancy_of_isHadamard`: every real
     `|n| × |n|` Hadamard matrix `H` (`H.IsHadamard`) satisfies `√|n| ≤ matrixDiscrepancy H`.
   * `Cslib.Combinatorics.Discrepancy.sqrt_two_pow_le_matrixDiscrepancy_sylvesterHadamard`: every
     `2 ^ k × 2 ^ k` Sylvester–Hadamard matrix satisfies
     `√(2 ^ k) ≤ matrixDiscrepancy (Matrix.sylvesterHadamard ℝ k)`, proving Spencer's `O(√n)` bound
     asymptotically tight across all powers of `2`.
3. **Elementary cut-norm upper bound:**
   * `Cslib.Combinatorics.Discrepancy.hereditaryDiscrepancy_le_cutNorm`:
     `hereditaryDiscrepancy A ≤ cutNorm A`, proved directly by the trivial all-ones colouring
     `χ ≡ +1` (each row sum on `J` is the `{i} × J` cut sum `≤ cutNorm A`; tight on `[1]` and
     `H₂`).
-/

public section

namespace Cslib.Combinatorics.Discrepancy

open Finset Matrix
open Cslib.ForMathlib.Matrix (abs_sum_le_cutNorm cutNorm cutNorm_nonneg)
open scoped RealInnerProductSpace

/-! ### 1. Spectral and Hadamard discrepancy lower bounds -/

/-- **Quadratic-form discrepancy lower bound**: if `c * ‖v‖₂² ≤ ‖A v‖₂²` for every `v : n → ℝ`,
then `c * |n| ≤ |m| * (matrixDiscrepancy A) ^ 2`. -/
theorem mul_card_le_card_mul_sq_matrixDiscrepancy {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) {c : ℝ}
    (hc : ∀ v : n → ℝ, c * (∑ j : n, v j ^ 2) ≤ ∑ i : m, (A.mulVec v i) ^ 2) :
    c * (Fintype.card n : ℝ) ≤ (Fintype.card m : ℝ) * (matrixDiscrepancy A) ^ 2 := by
  obtain ⟨x, hx⟩ := exists_coloring_eq_matrixDiscrepancy A
  let v : n → ℝ := fun j => if x j then 1 else -1
  have hv_sq : ∑ j : n, v j ^ 2 = (Fintype.card n : ℝ) := by
    have h1 : ∀ j : n, v j ^ 2 = 1 := fun j => by
      dsimp only [v]
      cases x j <;> norm_num
    simp only [h1, Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
  have hrow_sq (i : m) : (A.mulVec v i) ^ 2 ≤ (matrixDiscrepancy A) ^ 2 := by
    have h1 : |A.mulVec v i| ≤ matrixDiscrepancy A := by
      rw [← hx]
      exact abs_sum_mul_le_colorDiscrepancy A v i
    have h2 : |A.mulVec v i| ^ 2 ≤ (matrixDiscrepancy A) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    rwa [sq_abs] at h2
  calc c * (Fintype.card n : ℝ)
      = c * (∑ j : n, v j ^ 2) := by rw [hv_sq]
    _ ≤ ∑ i : m, (A.mulVec v i) ^ 2 := hc v
    _ ≤ ∑ _i : m, (matrixDiscrepancy A) ^ 2 := Finset.sum_le_sum fun i _ => hrow_sq i
    _ = (Fintype.card m : ℝ) * (matrixDiscrepancy A) ^ 2 := by
        rw [Finset.sum_const, card_univ, nsmul_eq_mul]

private theorem sum_sq_mulVec_eq_dotProduct_gram {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (v : n → ℝ) :
    ∑ i : m, (A.mulVec v i) ^ 2 = v ⬝ᵥ ((Aᵀ * A).mulVec v) := by
  have h1 : v ⬝ᵥ ((Aᵀ * A).mulVec v) = (A.mulVec v) ⬝ᵥ (A.mulVec v) := by
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, dotProduct]
  exact Finset.sum_congr rfl fun i _ => sq _

/-- **Spectral discrepancy lower bound**: if every eigenvalue of the Hermitian Gram matrix `Aᵀ * A`
is at least `μ`, then `μ * |n| ≤ |m| * (matrixDiscrepancy A) ^ 2`. -/
theorem min_eigenvalue_mul_card_le_card_mul_sq_matrixDiscrepancy {m n : Type*} [Fintype m]
    [Fintype n] [DecidableEq n] (A : Matrix m n ℝ) {μ : ℝ}
    (hμ : ∀ k : n, μ ≤ (Matrix.isHermitian_conjTranspose_mul_self A).eigenvalues k) :
    μ * (Fintype.card n : ℝ) ≤ (Fintype.card m : ℝ) * (matrixDiscrepancy A) ^ 2 := by
  let hH : (Aᵀ * A).IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hUU : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  refine mul_card_le_card_mul_sq_matrixDiscrepancy A fun v => ?_
  have hspec_quad : v ⬝ᵥ ((Aᵀ * A).mulVec v) = ∑ k : n, hH.eigenvalues k * (Uᴴ *ᵥ v) k ^ 2 := by
    have h := hH.re_star_dotProduct_cfc_mulVec id v
    rw [cfc_id ℝ _ hH.isSelfAdjoint] at h
    simpa only [U, RCLike.re_to_real, star_trivial, id_eq, Real.norm_eq_abs, sq_abs] using h
  have hnorm_eq : ∑ j : n, v j ^ 2 = ∑ k : n, (Uᴴ *ᵥ v) k ^ 2 := by
    simpa only [Real.norm_eq_abs, abs_mul_abs_self, RCLike.re_to_real, star_trivial, dotProduct,
      sq] using (Matrix.sum_norm_sq_isometry_mulVec hUU v).symm
  rw [sum_sq_mulVec_eq_dotProduct_gram A v, hspec_quad, hnorm_eq, Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hμ k) (sq_nonneg _)

/-- **Hadamard discrepancy lower bound**: every real `|n| × |n|` Hadamard matrix `H`
(`H.IsHadamard`) satisfies `√|n| ≤ matrixDiscrepancy H`, proving Spencer's `O(√n)` bound tight. -/
theorem sqrt_card_le_matrixDiscrepancy_of_isHadamard {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHadamard) :
    Real.sqrt (Fintype.card n : ℝ) ≤ matrixDiscrepancy H := by
  rcases Nat.eq_zero_or_pos (Fintype.card n) with hn0 | hn_pos
  · simp only [hn0, Nat.cast_zero, Real.sqrt_zero, matrixDiscrepancy_nonneg]
  · have hquad : ∀ v : n → ℝ,
        (Fintype.card n : ℝ) * (∑ j : n, v j ^ 2) ≤ ∑ i : n, (H.mulVec v i) ^ 2 := fun v => by
      have hHTH : Hᵀ * H = (Fintype.card n : ℝ) • (1 : Matrix n n ℝ) := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hH.conjTranspose_mul
      rw [sum_sq_mulVec_eq_dotProduct_gram H v, hHTH, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, dotProduct]
      exact le_of_eq (congrArg _ (Finset.sum_congr rfl fun j _ => by ring))
    have hsq := mul_card_le_card_mul_sq_matrixDiscrepancy H hquad
    have hdisc_sq : (Fintype.card n : ℝ) ≤ (matrixDiscrepancy H) ^ 2 :=
      le_of_mul_le_mul_left hsq (Nat.cast_pos.2 hn_pos)
    exact Real.sqrt_le_iff.2 ⟨matrixDiscrepancy_nonneg H, hdisc_sq⟩

/-- **Sylvester–Hadamard tightness witness**: for every `k : ℕ`, the `2 ^ k × 2 ^ k`
Sylvester–Hadamard matrix satisfies `√(2 ^ k) ≤ matrixDiscrepancy (sylvesterHadamard ℝ k)`. -/
theorem sqrt_two_pow_le_matrixDiscrepancy_sylvesterHadamard (k : ℕ) :
    Real.sqrt ((2 : ℝ) ^ k) ≤ matrixDiscrepancy (Matrix.sylvesterHadamard ℝ k) := by
  have h := sqrt_card_le_matrixDiscrepancy_of_isHadamard (Matrix.isHadamard_sylvesterHadamard ℝ k)
  simpa only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] using h

/-! ### 2. Cut-norm upper bound (`Cslib.ForMathlib.Matrix.cutNorm`) -/

/-- **Elementary cut-norm upper bound on hereditary discrepancy**: for every finite real matrix `A`,
`hereditaryDiscrepancy A ≤ cutNorm A`. This is the trivial all-ones-colouring bound (`χ ≡ +1`),
bounding each row sum over a column subset `J` by the single-row `{i} × J` cut sum `≤ cutNorm A`
(tight on `[1]` and `H₂`). -/
theorem hereditaryDiscrepancy_le_cutNorm {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A : Matrix m n ℝ) :
    hereditaryDiscrepancy A ≤ cutNorm A := by
  unfold hereditaryDiscrepancy
  refine Finset.sup'_le Finset.univ_nonempty _ fun J _ => ?_
  rw [matrixDiscrepancy_le_iff]
  refine ⟨fun _ => true, cutNorm_nonneg A, fun i => ?_⟩
  have hsum : ∑ j : J, A.submatrix id (Subtype.val : J → n) i j * (1 : ℝ) =
      ∑ i' ∈ ({i} : Finset m), ∑ j ∈ J, A i' j := by
    rw [Finset.sum_singleton, ← Finset.sum_attach J]
    exact Finset.sum_congr rfl fun j _ => by simp only [Matrix.submatrix_apply, id_eq, mul_one]
  simpa only [↓reduceIte, hsum] using abs_sum_le_cutNorm A {i} J

end Cslib.Combinatorics.Discrepancy
