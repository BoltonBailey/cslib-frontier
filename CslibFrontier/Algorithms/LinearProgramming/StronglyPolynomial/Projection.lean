/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Abel
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Complementary-Frame Frobenius Defect, Gram Projectors, and Triangular Conditioning

This module formalizes the orthogonal-projection perturbation estimates from Section 2 of
[OpenAI2026StronglyPolynomialLP]:

1. **Triangular back-substitution conditioning** (`triangular_l1_bound`, `projection_precision`):
   a unit-diagonal triangular pivot frame with entries in `[-1, 1]` represents every `ℓ_∞`-unit
   vector in its span with coefficient `ℓ_1` norm at most `2^k - 1`, and the dimension cutoff
   `100 * (n + 1)^3` keeps all accumulated projection errors below `1 / (2000 * n)`.
2. **Complementary-frame Frobenius identity** (`frobeniusSq`, `complementary_frame_defect`,
   `complementary_frame_residual_le`): for orthonormal frames `U ∈ ℝ^{n × r}`, `V ∈ ℝ^{n × s}`
   with `r + s = n`, `‖U Uᵀ + V Vᵀ - I‖_F² = 2 ‖Uᵀ V‖_F²`, bounding the residual `‖(I - U Uᵀ) x‖₂`
   directly by `‖(V Vᵀ) x‖₂` plus the cross-frame correlation error.
3. **Rational Gram projector** (`rowGramProjector`, `exists_orthonormal_frame_of_rows`,
   `rowGramProjector_map`, `rounded_projector_estimates`): the exact rational matrix
   `Dᵀ (D Dᵀ)⁻¹ D` agrees with `U Uᵀ` over `ℝ` and yields `1 / (2000 * n)` residual bounds from
   bounded pairwise row correlations alone.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.frobeniusSq`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.coordinateNorm`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.rowGramProjector`:
  Frobenius squared norm, Euclidean coordinate norm, and Gram projector `Dᵀ (D Dᵀ)⁻¹ D`.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.triangular_l1_bound`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.projection_precision`:
  `2^k - 1` coefficient conditioning and explicit precision budget inequality.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.complementary_frame_defect`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.complementary_frame_residual_le`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.geometric_projection_bounds`:
  complementary-dimension Frobenius identity and residual transfer.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_orthonormal_frame_of_rows`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.rowGramProjector_map`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.rounded_projector_estimates`:
  Gram–Schmidt orthonormalization and end-to-end rounded-projector residual bounds.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP], Section 2
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Geometry.{Triangular,Projection}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Finset Matrix InnerProductSpace
open scoped BigOperators Matrix

section TriangularConditioning

/-- Back-substitution `ℓ_1` bound for a normalized unit-diagonal triangular pivot frame: any
vector with `|x j| ≤ 1` in its span has coefficient `ℓ_1` norm at most `2^k - 1`. -/
theorem triangular_l1_bound {ι : Type*} (k : ℕ) (row : ℕ → ι → ℝ) (pivot : ℕ → ι)
    (c : ℕ → ℝ) (x : ι → ℝ)
    (hdiag : ∀ i < k, row i (pivot i) = 1)
    (hzero : ∀ i < k, ∀ j < k, i < j → row j (pivot i) = 0)
    (hr : ∀ i < k, ∀ j, |row i j| ≤ 1)
    (hx : ∀ j, |x j| ≤ 1)
    (hrep : ∀ j, x j = ∑ s ∈ range k, c s * row s j) :
    ∑ s ∈ range k, |c s| ≤ 2 ^ k - 1 := by
  have coeff (i : ℕ) (hi : i < k) : |c i| ≤ 1 + ∑ s ∈ range i, |c s| := by
    have hsplit : ∑ s ∈ range (i + 1), c s * row s (pivot i) = x (pivot i) :=
      (sum_subset (range_mono hi) fun j hj hji => by
        have hij : i < j := by
          have := mem_range.not.mp hji
          omega
        rw [hzero i hi j (mem_range.mp hj) hij, mul_zero]).trans (hrep (pivot i)).symm
    rw [sum_range_succ, hdiag i hi, mul_one] at hsplit
    have hsum : |∑ s ∈ range i, c s * row s (pivot i)| ≤ ∑ s ∈ range i, |c s| :=
      (abs_sum_le_sum_abs _ _).trans <| sum_le_sum fun s hs => by
        rw [abs_mul]
        exact mul_le_of_le_one_right (abs_nonneg _) (hr s ((mem_range.mp hs).trans hi) _)
    rw [show c i = x (pivot i) - ∑ s ∈ range i, c s * row s (pivot i) by linarith]
    exact (abs_sub _ _).trans (add_le_add (hx _) hsum)
  suffices ∀ p ≤ k, ∑ s ∈ range p, |c s| ≤ 2 ^ p - 1 from this k le_rfl
  intro p hp
  induction p with
  | zero => simp
  | succ p ih =>
    rw [sum_range_succ, pow_succ]
    linarith [ih (by omega), coeff p (by omega)]

/-- Concrete dimension precision budget: `30 n³ 4^n 2^(-100 (n+1)³) ≤ 1 / (2000 n)`. -/
theorem projection_precision (n : ℕ) (hn : 0 < n) :
    30 * (n : ℝ) ^ 3 * 4 ^ n * (2 : ℝ) ^ (-(100 * (n + 1) ^ 3 : ℕ) : ℝ) ≤
      1 / (2000 * (n : ℝ)) := by
  have hbig : 60000 * n ^ 4 * 4 ^ n ≤ 2 ^ (100 * (n + 1) ^ 3) := calc
    60000 * n ^ 4 * 4 ^ n ≤ 2 ^ 16 * (2 ^ n) ^ 4 * (2 ^ 2) ^ n := by
      gcongr
      · norm_num
      · exact Nat.lt_two_pow_self.le
      · norm_num
    _ = 2 ^ (16 + n * 4 + 2 * n) := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by decide)
      (by nlinarith [Nat.zero_le (n ^ 3), Nat.zero_le (n ^ 2)])
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hb : 60000 * (n : ℝ) ^ 4 * 4 ^ n ≤ (2 : ℝ) ^ (100 * (n + 1) ^ 3) := by exact_mod_cast hbig
  nlinarith only [hb]

end TriangularConditioning

section FrameProjectors

variable {n r s : ℕ}

/-- Squared Frobenius norm `∑ i, ∑ j, (A i j) ^ 2`. -/
@[expose] def frobeniusSq (A : Matrix (Fin r) (Fin s) ℝ) : ℝ := ∑ i, ∑ j, A i j ^ 2

/-- Trace representation `frobeniusSq A = (Aᵀ * A).trace`. -/
theorem frobeniusSq_eq_trace (A : Matrix (Fin r) (Fin s) ℝ) :
    frobeniusSq A = (Aᵀ * A).trace := by
  unfold frobeniusSq Matrix.trace
  rw [Finset.sum_comm]
  simp [Matrix.mul_apply, Matrix.diag, pow_two]

/-- An orthonormal column frame `Uᵀ * U = 1` yields a symmetric idempotent `U * Uᵀ` of trace `r`. -/
theorem frame_projector_properties (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ * U = 1) :
    (U * Uᵀ)ᵀ = U * Uᵀ ∧ (U * Uᵀ) * (U * Uᵀ) = U * Uᵀ ∧ (U * Uᵀ).trace = r := by
  refine ⟨by simp, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ U Uᵀ, hU, Matrix.one_mul]
  · rw [Matrix.trace_mul_comm, hU, Matrix.trace_one, Fintype.card_fin]

/-- Trace identity for two symmetric idempotents whose traces sum to the ambient dimension `n`. -/
theorem frobeniusSq_projector_defect (P Q : Matrix (Fin n) (Fin n) ℝ)
    (hPt : Pᵀ = P) (hQt : Qᵀ = Q) (hP : P * P = P) (hQ : Q * Q = Q)
    (htrace : P.trace + Q.trace = n) :
    frobeniusSq (P + Q - 1) = 2 * (P * Q).trace := by
  rw [frobeniusSq_eq_trace]
  simp only [Matrix.transpose_sub, Matrix.transpose_add, Matrix.transpose_one, hPt, hQt]
  simp only [sub_mul, mul_sub, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    hP, hQ, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_one, Fintype.card_fin]
  rw [Matrix.trace_mul_comm Q P]
  linarith

/-- `((U * Uᵀ) * (V * Vᵀ)).trace = frobeniusSq (Uᵀ * V)`. -/
theorem trace_projector_product (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin s) ℝ) :
    ((U * Uᵀ) * (V * Vᵀ)).trace = frobeniusSq (Uᵀ * V) := by
  rw [frobeniusSq_eq_trace, Matrix.transpose_mul, Matrix.transpose_transpose]
  calc
    _ = (((U * Uᵀ) * V) * Vᵀ).trace := by simp only [Matrix.mul_assoc]
    _ = (Vᵀ * ((U * Uᵀ) * V)).trace := Matrix.trace_mul_comm _ _
    _ = _ := by simp only [Matrix.mul_assoc]

/-- **Complementary-frame Frobenius defect identity**: `‖U Uᵀ + V Vᵀ - I‖_F² = 2 ‖Uᵀ V‖_F²`. -/
theorem complementary_frame_defect (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hrank : r + s = n) :
    frobeniusSq (U * Uᵀ + V * Vᵀ - 1) = 2 * frobeniusSq (Uᵀ * V) := by
  obtain ⟨Ut, Ui, Utr⟩ := frame_projector_properties U hU
  obtain ⟨Vt, Vi, Vtr⟩ := frame_projector_properties V hV
  rw [frobeniusSq_projector_defect _ _ Ut Vt Ui Vi (by rw [Utr, Vtr]; exact_mod_cast hrank),
    trace_projector_product]

/-- Entrywise cross-correlation bound on `Uᵀ * V` bounds `frobeniusSq (U Uᵀ + V Vᵀ - 1)`. -/
theorem complementary_frame_defect_le (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hrank : r + s = n) {ε : ℝ} (hcross : ∀ i j, |(Uᵀ * V) i j| ≤ ε) :
    frobeniusSq (U * Uᵀ + V * Vᵀ - 1) ≤ 2 * n ^ 2 * ε ^ 2 := by
  rw [complementary_frame_defect U V hU hV hrank]
  have hp : frobeniusSq (Uᵀ * V) ≤ (r : ℝ) * s * ε ^ 2 := by
    have hsum : frobeniusSq (Uᵀ * V) ≤ ∑ _ : Fin r, ∑ _ : Fin s, ε ^ 2 :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hcross i j) 2
    simpa [mul_assoc] using hsum
  have hrs : (r : ℝ) * s ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega) : r * s ≤ n ^ 2)
  exact (mul_le_mul_of_nonneg_left
    (hp.trans (mul_le_mul_of_nonneg_right hrs (sq_nonneg ε))) (by norm_num)).trans_eq
    (by rw [mul_assoc])

/-- Euclidean `ℓ_2` norm of a coordinate vector `Fin n → ℝ`. -/
@[expose] noncomputable def coordinateNorm (x : Fin n → ℝ) : ℝ :=
  ‖WithLp.toLp 2 x‖

/-- `coordinateNorm x ^ 2 = ∑ i, x i ^ 2`. -/
theorem coordinateNorm_sq (x : Fin n → ℝ) :
    coordinateNorm x ^ 2 = ∑ i, x i ^ 2 :=
  EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)

/-- Submultiplicativity of the Frobenius norm on `A *ᵥ x`. -/
theorem coordinateNorm_mulVec_le (A : Matrix (Fin r) (Fin s) ℝ) (x : Fin s → ℝ) :
    coordinateNorm (A *ᵥ x) ≤ Real.sqrt (frobeniusSq A) * coordinateNorm x := by
  have hF : 0 ≤ frobeniusSq A := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : coordinateNorm (A *ᵥ x) ^ 2 ≤ frobeniusSq A * coordinateNorm x ^ 2 := by
    rw [coordinateNorm_sq, coordinateNorm_sq, frobeniusSq, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) x
  exact le_of_sq_le_sq (by simpa [mul_pow, Real.sq_sqrt hF] using hs)
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))

/-- Residual bound `‖(1 - U Uᵀ) x‖₂ ≤ ‖(V Vᵀ) x‖₂ + 2 n ε ‖x‖₂` for nearly orthogonal
complementary orthonormal frames `U, V`. -/
theorem complementary_frame_residual_le (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hrank : r + s = n) (x : Fin n → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hcross : ∀ i j, |(Uᵀ * V) i j| ≤ ε) :
    coordinateNorm ((1 - U * Uᵀ) *ᵥ x) ≤ coordinateNorm ((V * Vᵀ) *ᵥ x) +
      2 * n * ε * coordinateNorm x := by
  let P := U * Uᵀ
  let Q := V * Vᵀ
  have hsqrt : Real.sqrt (frobeniusSq (P + Q - 1)) ≤ 2 * n * ε :=
    Real.sqrt_le_iff.mpr ⟨by positivity,
      (complementary_frame_defect_le U V hU hV hrank hcross).trans
        (by nlinarith [sq_nonneg ((n : ℝ) * ε)])⟩
  have h := (coordinateNorm_mulVec_le (P + Q - 1) x).trans
    (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _))
  have hid : (1 - P) *ᵥ x = Q *ᵥ x - (P + Q - 1) *ᵥ x := by
    rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.one_mulVec]
    abel
  change coordinateNorm ((1 - P) *ᵥ x) ≤ coordinateNorm (Q *ᵥ x) + _
  rw [hid]
  exact (norm_sub_le (WithLp.toLp 2 (Q *ᵥ x)) (WithLp.toLp 2 ((P + Q - 1) *ᵥ x))).trans
    (add_le_add_right h _)

/-- Unit-box vectors have Euclidean norm at most `√n`. -/
theorem coordinateNorm_le_sqrt_card (x : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1) :
    coordinateNorm x ≤ Real.sqrt n := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [coordinateNorm_sq]
  exact (Finset.sum_le_sum fun i _ => by
    simpa only [sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hx i) 2).trans (by simp)

/-- Testing all unit fixed vectors of a symmetric idempotent `P` bounds `‖P *ᵥ y‖₂`. -/
theorem coordinateNorm_projector_le_of_unit_test (P : Matrix (Fin n) (Fin n) ℝ)
    (hPt : Pᵀ = P) (hP : P * P = P) (y : Fin n → ℝ) {a : ℝ} (ha : 0 ≤ a)
    (htest : ∀ w : Fin n → ℝ, P *ᵥ w = w → coordinateNorm w = 1 → |w ⬝ᵥ y| ≤ a) :
    coordinateNorm (P *ᵥ y) ≤ a := by
  let z := P *ᵥ y
  have hzfix : P *ᵥ z = z := by rw [Matrix.mulVec_mulVec, hP]
  have hzn : 0 ≤ coordinateNorm z := norm_nonneg _
  by_cases hz : coordinateNorm z = 0
  · simpa only [z, hz] using ha
  have hdot : z ⬝ᵥ y = coordinateNorm z ^ 2 := by
    have hsym := Matrix.dotProduct_transpose_mulVec P z y
    rw [hPt, hzfix, ← dotProduct_comm z y] at hsym
    rw [← hsym, coordinateNorm_sq]
    simp only [z, dotProduct, sq]
  have hwunit : coordinateNorm ((coordinateNorm z)⁻¹ • z) = 1 := by
    simp only [coordinateNorm, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_nonneg (norm_nonneg _)]
    exact inv_mul_cancel₀ hz
  have h := htest ((coordinateNorm z)⁻¹ • z) (by simp [Matrix.mulVec_smul, hzfix]) hwunit
  rwa [smul_dotProduct, smul_eq_mul, hdot, sq, ← mul_assoc,
    inv_mul_cancel₀ hz, one_mul, abs_of_nonneg hzn] at h

/-- Explicit `1 / (2000 * n)` projection-error bounds from cross-frame and single-vector bounds. -/
theorem geometric_projection_bounds (U : Matrix (Fin n) (Fin r) ℝ)
    (V : Matrix (Fin n) (Fin s) ℝ) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hrank : r + s = n) (hn : 0 < n) (x y : Fin n → ℝ)
    (hx : ∀ i, |x i| ≤ 1) (δ : ℝ)
    (hbudget : 30 * (n : ℝ) ^ 3 * 4 ^ n * δ ≤ 1 / (2000 * n))
    (hcross : ∀ i j, |(Uᵀ * V) i j| ≤ 10 * n * 4 ^ n * δ)
    (hQx : coordinateNorm ((V * Vᵀ) *ᵥ x) ≤ 10 * n * 2 ^ n * δ)
    (hPy : coordinateNorm ((U * Uᵀ) *ᵥ y) ≤ 10 * n * 2 ^ n * δ) :
    coordinateNorm ((1 - U * Uᵀ) *ᵥ x) ≤ 1 / (2000 * n) ∧
    coordinateNorm ((U * Uᵀ) *ᵥ y) ≤ 1 / (2000 * n) := by
  have hδ0 : 0 ≤ δ := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hQx) (by positivity)
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have h2n : (2 : ℝ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have hxN : coordinateNorm x ≤ n :=
    (coordinateNorm_le_sqrt_card x hx).trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have hsmall : 10 * (n : ℝ) * 2 ^ n * δ ≤ 10 * n ^ 3 * 4 ^ n * δ := by
    gcongr
    nlinarith [sq_nonneg (n : ℝ)]
  refine ⟨(complementary_frame_residual_le U V hU hV hrank x (by positivity) hcross).trans <|
      (add_le_add (hQx.trans hsmall) (mul_le_mul_of_nonneg_left hxN (by positivity))).trans
        (by linarith only [hbudget]),
    (hPy.trans hsmall).trans (by
      linarith only [hbudget, (show 0 ≤ 20 * (n : ℝ) ^ 3 * 4 ^ n * δ by positivity)])⟩

/-- Orthogonal Gram projector `Dᵀ * (D * Dᵀ)⁻¹ * D` onto the row space of `D`. -/
@[expose] noncomputable def rowGramProjector {K : Type*} [Field K] (D : Matrix (Fin r) (Fin n) K) :
    Matrix (Fin n) (Fin n) K :=
  Dᵀ * (D * Dᵀ)⁻¹ * D

/-- Linear independence of `D.row` over a linearly ordered field makes `D * Dᵀ` invertible. -/
theorem gram_det_isUnit_of_independent_rows {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (D : Matrix (Fin r) (Fin n) K) (h : LinearIndependent K D.row) :
    IsUnit (D * Dᵀ).det := by
  have hker : LinearMap.ker Dᵀ.mulVecLin = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    apply Matrix.mulVec_injective_iff.mpr
    simpa only [Matrix.col_transpose] using h
  have hgram : LinearMap.ker (D * Dᵀ).mulVecLin = ⊥ :=
    (by simpa only [Matrix.transpose_transpose] using
      (Matrix.ker_mulVecLin_transpose_mul_self Dᵀ).trans hker)
  exact (Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.mulVec_injective_iff_isUnit.mp (LinearMap.ker_eq_bot.mp hgram))

/-- `rowGramProjector D` is symmetric. -/
@[simp, scoped grind =]
theorem rowGramProjector_transpose {K : Type*} [Field K] (D : Matrix (Fin r) (Fin n) K) :
    (rowGramProjector D)ᵀ = rowGramProjector D := by
  simp [rowGramProjector, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]

/-- `rowGramProjector D` fixes `Dᵀ`. -/
theorem rowGramProjector_fix_rows {K : Type*} [Field K] (D : Matrix (Fin r) (Fin n) K)
    (h : IsUnit (D * Dᵀ).det) : rowGramProjector D * Dᵀ = Dᵀ := by
  unfold rowGramProjector
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ h, Matrix.mul_one]

/-- `rowGramProjector D` is idempotent whenever `D * Dᵀ` is invertible. -/
theorem rowGramProjector_idempotent {K : Type*} [Field K] (D : Matrix (Fin r) (Fin n) K)
    (h : IsUnit (D * Dᵀ).det) : rowGramProjector D * rowGramProjector D = rowGramProjector D := by
  rw [show rowGramProjector D * rowGramProjector D =
    ((rowGramProjector D * Dᵀ) * (D * Dᵀ)⁻¹) * D by simp [rowGramProjector, Matrix.mul_assoc],
    rowGramProjector_fix_rows D h]
  rfl

/-- The fixed points of `rowGramProjector D` are precisely the vectors in the row space of `D`. -/
theorem rowGramProjector_fix_iff {K : Type*} [Field K] (D : Matrix (Fin r) (Fin n) K)
    (h : IsUnit (D * Dᵀ).det) (x : Fin n → K) :
    rowGramProjector D *ᵥ x = x ↔ ∃ c, Dᵀ *ᵥ c = x :=
  ⟨fun hx => ⟨(D * Dᵀ)⁻¹ *ᵥ (D *ᵥ x),
      by simpa only [rowGramProjector, ← Matrix.mulVec_mulVec] using hx⟩,
    fun ⟨c, hc⟩ => hc ▸ by rw [Matrix.mulVec_mulVec, rowGramProjector_fix_rows D h]⟩

/-- Trace of `rowGramProjector D` equals the row count `r`. -/
theorem rowGramProjector_trace {K : Type*} [Field K] (D : Matrix (Fin r) (Fin n) K)
    (h : IsUnit (D * Dᵀ).det) : (rowGramProjector D).trace = r := by
  rw [rowGramProjector, Matrix.trace_mul_cycle, Matrix.mul_nonsing_inv _ h,
    Matrix.trace_one, Fintype.card_fin]

/-- Two symmetric idempotents with the same fixed subspace are equal. -/
theorem projector_eq_of_fix_iff {K : Type*} [Field K] (P Q : Matrix (Fin n) (Fin n) K)
    (hPt : Pᵀ = P) (hQt : Qᵀ = Q) (hP : P * P = P) (hQ : Q * Q = Q)
    (hfix : ∀ x, P *ᵥ x = x ↔ Q *ᵥ x = x) : P = Q := by
  have hmul {A B : Matrix (Fin n) (Fin n) K} (hB : B * B = B)
      (hAB : ∀ x, B *ᵥ x = x → A *ᵥ x = x) : A * B = B :=
    Matrix.mulVec_injective <| funext fun x => by
      rw [← Matrix.mulVec_mulVec]
      exact hAB _ (by rw [Matrix.mulVec_mulVec, hB])
  have hPQ := hmul hQ fun x => (hfix x).mpr
  have hQP := hmul hP fun x => (hfix x).mp
  simpa only [Matrix.transpose_mul, hPt, hQt, hPQ] using (congrArg Matrix.transpose hQP).symm

/-- `rowGramProjector D` equals `U * Uᵀ` for any orthonormal column frame `U` spanning `D.row`. -/
theorem rowGramProjector_eq_frame (D : Matrix (Fin r) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (hD : LinearIndependent ℝ D.row)
    (hU : Uᵀ * U = 1)
    (hspan : Submodule.span ℝ (Set.range D.row) = Submodule.span ℝ (Set.range U.col)) :
    rowGramProjector D = U * Uᵀ := by
  have hg := gram_det_isUnit_of_independent_rows D hD
  obtain ⟨hUt, hUi, _⟩ := frame_projector_properties U hU
  refine projector_eq_of_fix_iff _ _ (rowGramProjector_transpose D) hUt
    (rowGramProjector_idempotent D hg) hUi fun x => ?_
  rw [rowGramProjector_fix_iff D hg]
  have hmem : (∃ c, Dᵀ *ᵥ c = x) ↔ ∃ c, U *ᵥ c = x := by
    change x ∈ LinearMap.range Dᵀ.mulVecLin ↔ x ∈ LinearMap.range U.mulVecLin
    simp only [Matrix.range_mulVecLin, Matrix.col_transpose, hspan]
  rw [hmem]
  exact ⟨fun ⟨c, hc⟩ => hc ▸ by rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, hU, Matrix.mul_one],
    fun hx => ⟨Uᵀ *ᵥ x, (Matrix.mulVec_mulVec x U Uᵀ).trans hx⟩⟩

/-- Gram–Schmidt produces an orthonormal column frame `U` with `rowGramProjector D = U * Uᵀ`. -/
theorem exists_orthonormal_frame_of_rows (D : Matrix (Fin r) (Fin n) ℝ)
    (hD : LinearIndependent ℝ D.row) :
    ∃ U : Matrix (Fin n) (Fin r) ℝ, Uᵀ * U = 1 ∧
      Submodule.span ℝ (Set.range D.row) = Submodule.span ℝ (Set.range U.col) ∧
      rowGramProjector D = U * Uᵀ := by
  let e : (Fin n → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := (WithLp.linearEquiv 2 ℝ _).symm
  let v := e ∘ D.row
  let u := gramSchmidtNormed ℝ v
  have hu : Orthonormal ℝ u :=
    gramSchmidtNormed_orthonormal (hD.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective))
  let U : Matrix (Fin n) (Fin r) ℝ := fun i j => u j i
  have hU : Uᵀ * U = 1 := by
    ext i j
    have hinner := orthonormal_iff_ite.mp hu j i
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hinner
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.transpose_apply]
    simpa [U, dotProduct, eq_comm] using hinner
  have hspan : Submodule.span ℝ (Set.range D.row) = Submodule.span ℝ (Set.range U.col) := by
    have hm := congrArg (Submodule.map e.symm.toLinearMap)
      ((span_gramSchmidtNormed_range (𝕜 := ℝ) v).trans (span_gramSchmidt ℝ v)).symm
    have hv : (e.symm.toLinearMap : _ → _) ∘ v = D.row := rfl
    have hu' : (e.symm.toLinearMap : _ → _) ∘ gramSchmidtNormed ℝ v = U.col := rfl
    simpa only [Submodule.map_span, ← Set.range_comp, hv, hu'] using hm
  exact ⟨U, hU, hspan, rowGramProjector_eq_frame D U hD hU hspan⟩

/-- Field homomorphisms commute with `rowGramProjector`. -/
theorem rowGramProjector_map {K L : Type*} [Field K] [Field L] (f : K →+* L)
    (D : Matrix (Fin r) (Fin n) K) :
    (rowGramProjector D).map f = rowGramProjector (D.map f) := by
  have hi (A : Matrix (Fin r) (Fin r) K) : A⁻¹.map f = (A.map f)⁻¹ := by
    ext i j
    have hadj : f (A.adjugate i j) = (A.map f).adjugate i j := by
      simpa [RingHom.mapMatrix_apply] using congrFun (congrFun (f.map_adjugate A) i) j
    simp only [Matrix.map_apply, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply,
      smul_eq_mul, map_mul, map_inv₀, f.map_det, RingHom.mapMatrix_apply, hadj]
  simp only [rowGramProjector, Matrix.map_mul, Matrix.transpose_map, hi]

/-- Row correlations scale linearly with the `ℓ_1` norm of combination coefficients `c`. -/
theorem row_combination_dot_bound (D : Matrix (Fin r) (Fin n) ℝ) (c : Fin r → ℝ)
    (y : Fin n → ℝ) {ε : ℝ} (hrows : ∀ i, |D.row i ⬝ᵥ y| ≤ ε) :
    |(Dᵀ *ᵥ c) ⬝ᵥ y| ≤ (∑ i, |c i|) * ε := by
  rw [dotProduct_comm (Dᵀ *ᵥ c) y, Matrix.dotProduct_transpose_mulVec, Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans <| Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hrows i) (abs_nonneg _)

/-- Bound `‖rowGramProjector D *ᵥ y‖₂` by `L * ε` from row correlations `ε` and unit-sphere
coefficient `ℓ_1` bound `L`. -/
theorem rowGramProjector_mulVec_le_of_row_test (D : Matrix (Fin r) (Fin n) ℝ)
    (hD : LinearIndependent ℝ D.row) (y : Fin n → ℝ) {ε L : ℝ} (hε : 0 ≤ ε) (hL : 0 ≤ L)
    (hrows : ∀ i, |D.row i ⬝ᵥ y| ≤ ε)
    (hrepr : ∀ c : Fin r → ℝ, coordinateNorm (Dᵀ *ᵥ c) = 1 → ∑ i, |c i| ≤ L) :
    coordinateNorm (rowGramProjector D *ᵥ y) ≤ L * ε := by
  have hg := gram_det_isUnit_of_independent_rows D hD
  refine coordinateNorm_projector_le_of_unit_test _ (rowGramProjector_transpose D)
    (rowGramProjector_idempotent D hg) _ (mul_nonneg hL hε) fun w hw hnorm => ?_
  obtain ⟨c, rfl⟩ := (rowGramProjector_fix_iff D hg w).mp hw
  exact (row_combination_dot_bound D c y hrows).trans
    (mul_le_mul_of_nonneg_right (hrepr c hnorm) hε)

private theorem frame_column_unit (U : Matrix (Fin n) (Fin r) ℝ) (hU : Uᵀ * U = 1)
    (i : Fin r) : coordinateNorm (U.col i) = 1 := by
  have hsq : coordinateNorm (U.col i) ^ 2 = 1 := by
    rw [coordinateNorm_sq]
    simpa [Matrix.col, Matrix.mul_apply, sq] using congrFun (congrFun hU i) i
  have h0 : 0 ≤ coordinateNorm (U.col i) := norm_nonneg _
  nlinarith

private theorem frame_column_rep (D : Matrix (Fin r) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ)
    (hspan : Submodule.span ℝ (Set.range D.row) = Submodule.span ℝ (Set.range U.col))
    (i : Fin r) : ∃ c, Dᵀ *ᵥ c = U.col i := by
  change U.col i ∈ LinearMap.range Dᵀ.mulVecLin
  rw [Matrix.range_mulVecLin, Matrix.col_transpose, hspan]
  exact Submodule.subset_span (Set.mem_range_self i)

/-- Cross-frame inner-product bound `|(Uᵀ * V) i j| ≤ L² ε` from row correlations `ε` and
unit-sphere coefficient bounds `L`. -/
theorem cross_frame_bound_of_rows
    (D : Matrix (Fin r) (Fin n) ℝ) (E : Matrix (Fin s) (Fin n) ℝ)
    (U : Matrix (Fin n) (Fin r) ℝ) (V : Matrix (Fin n) (Fin s) ℝ)
    (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hsD : Submodule.span ℝ (Set.range D.row) = Submodule.span ℝ (Set.range U.col))
    (hsE : Submodule.span ℝ (Set.range E.row) = Submodule.span ℝ (Set.range V.col))
    {ε L : ℝ}
    (hrows : ∀ i j, |D.row i ⬝ᵥ E.row j| ≤ ε)
    (hD : ∀ c : Fin r → ℝ, coordinateNorm (Dᵀ *ᵥ c) = 1 → ∑ i, |c i| ≤ L)
    (hE : ∀ c : Fin s → ℝ, coordinateNorm (Eᵀ *ᵥ c) = 1 → ∑ i, |c i| ≤ L)
    (i : Fin r) (j : Fin s) : |(Uᵀ * V) i j| ≤ L * (L * ε) := by
  obtain ⟨c, hc⟩ := frame_column_rep D U hsD i
  obtain ⟨d, hd⟩ := frame_column_rep E V hsE j
  have hcn := hD c (hc ▸ frame_column_unit U hU i)
  have hdn := hE d (hd ▸ frame_column_unit V hV j)
  have hε : 0 ≤ ε := (abs_nonneg _).trans (hrows i j)
  have hL : 0 ≤ L := (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans hcn
  have hrow k : |D.row k ⬝ᵥ V.col j| ≤ L * ε := by
    rw [dotProduct_comm, ← hd]
    exact (row_combination_dot_bound E d (D.row k) fun l => by
      simpa only [dotProduct_comm] using hrows k l).trans (mul_le_mul_of_nonneg_right hdn hε)
  change |U.col i ⬝ᵥ V.col j| ≤ _
  rw [← hc]
  exact (row_combination_dot_bound D c (V.col j) hrow).trans
    (mul_le_mul_of_nonneg_right hcn (mul_nonneg hL hε))

/-- **End-to-end rounded Gram-projector residual bounds**: bounded row correlations between `D, E`
and `2^n` triangular conditioning yield `≤ 1 / (2000 * n)` projection residuals on both sides. -/
theorem rounded_projector_estimates
    (D : Matrix (Fin r) (Fin n) ℝ) (E : Matrix (Fin s) (Fin n) ℝ)
    (hD : LinearIndependent ℝ D.row) (hE : LinearIndependent ℝ E.row)
    (hrank : r + s = n) (hn : 0 < n) (δ : ℝ)
    (hbudget : 30 * (n : ℝ) ^ 3 * 4 ^ n * δ ≤ 1 / (2000 * n))
    (x y : Fin n → ℝ) (hx : ∀ i, |x i| ≤ 1)
    (hrows : ∀ i j, |D.row i ⬝ᵥ E.row j| ≤ 10 * n * δ)
    (hyD : ∀ i, |D.row i ⬝ᵥ y| ≤ 10 * n * δ)
    (hxE : ∀ i, |E.row i ⬝ᵥ x| ≤ 10 * n * δ)
    (hrepD : ∀ c : Fin r → ℝ, coordinateNorm (Dᵀ *ᵥ c) = 1 → ∑ i, |c i| ≤ 2 ^ n)
    (hrepE : ∀ c : Fin s → ℝ, coordinateNorm (Eᵀ *ᵥ c) = 1 → ∑ i, |c i| ≤ 2 ^ n) :
    coordinateNorm ((1 - rowGramProjector D) *ᵥ x) ≤ 1 / (2000 * n) ∧
    coordinateNorm (rowGramProjector D *ᵥ y) ≤ 1 / (2000 * n) := by
  have hδ : 0 ≤ δ := by
    by_cases hr : 0 < r
    · exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hyD ⟨0, hr⟩)) (by positivity)
    · exact nonneg_of_mul_nonneg_right ((abs_nonneg _).trans (hxE ⟨0, by omega⟩)) (by positivity)
  obtain ⟨U, hU, hsD, hDP⟩ := exists_orthonormal_frame_of_rows D hD
  obtain ⟨V, hV, hsE, hEQ⟩ := exists_orthonormal_frame_of_rows E hE
  have hcross := cross_frame_bound_of_rows D E U V hU hV hsD hsE hrows hrepD hrepE
  have hPy := hDP ▸ rowGramProjector_mulVec_le_of_row_test D hD y
    (by positivity) (by positivity) hyD hrepD
  have hQx := hEQ ▸ rowGramProjector_mulVec_le_of_row_test E hE x
    (by positivity) (by positivity) hxE hrepE
  rw [hDP]
  refine geometric_projection_bounds U V hU hV hrank hn x y hx δ hbudget (fun i j => ?_)
    (by linarith only [hQx]) (by linarith only [hPy])
  have hpow : (2 : ℝ) ^ n * 2 ^ n = 4 ^ n := by rw [← mul_pow]; norm_num
  exact (hcross i j).trans_eq (by linear_combination (10 * (n : ℝ) * δ) * hpow)

end FrameProjectors

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
