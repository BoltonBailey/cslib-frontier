/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Nonsingular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polyhedron Vertex Heights, Cramer Bounds, and Bounded Projection Cuts

This module formalizes the rational polyhedron vertex-height and Fourier–Motzkin projection
bounds underlying Section 3 of [OpenAI2026StronglyPolynomialLP], unified directly onto
`Matrix.not_exists_mulVec_le_iff` and
`Cslib.ForMathlib.Matrix.exists_linearIndepOn_convex_sum_le`
(`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`).

Every nonempty rational inequality system `A *ᵥ x ≤ b` over an ordered field contains a rational
vertex whose reduced numerator and denominator heights depend solely on the variable dimension and
individual row heights (`exists_small_rat_feasible`, `exists_small_rat_feasible_with_fixed`),
independent of the number of inequalities. Likewise, membership in the projection of a rational
polyhedron onto a subset of generator coordinates is preserved whenever all bounded-height integer
halfspaces are preserved (`rational_projection_of_affine_tests`,
`preserves_generator_fiber`).

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.projectionMultiplierBound`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.projectionCoefficientBound`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.clearedProjectionRowBound`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.projectionTestBitBound`: explicit
  dimension-only height and bit bounds for projected integer cuts.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.orthantCutRows`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.fiberRows`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.fiberRhs`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.fiberParameter`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.fiberConstant`: orthant-pointing and
  coordinate-pinning augmentations for polyhedral vertices and generator fibers.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.det_natAbs_le_factorial_mul_pow`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.cramer_coordinate`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.reduced_fraction_height`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_small_rat_of_tight_system`:
  Leibniz/Cramer determinant and height bounds for integral and rational tight subsystems.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.bounded_integer_obstruction`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_bounded_projection_cut`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.rational_projection_of_affine_tests`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.rational_projection_iff_bounded_cuts`:
  row-count-independent bounded integer separation cuts for rational projections.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_small_rat_feasible`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.exists_small_rat_feasible_with_fixed`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.preserves_generator_fiber`: small rational
  witnesses in polyhedra and pinned generator fibers.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP], Section 3
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Compression.{ProjectionCramer,Projection}`,
  `OAI.Optimization.LinearProgramming.Compression.{ProjectionCuts,ProjectionRational}`,
  `OAI.Optimization.LinearProgramming.Compression.{ProjectionVertex,ProjectionSmallPoint}`, and
  `OAI.Optimization.LinearProgramming.Compression.{Fiber,FiberProjection}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Finset Matrix
open scoped BigOperators Matrix

section CramerHeights

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Leibniz bound: an integer `n × n` matrix with entries bounded by `B` has `|det A| ≤ n! B^n`. -/
theorem det_natAbs_le_factorial_mul_pow (A : Matrix ι ι ℤ) {B : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ B) :
    A.det.natAbs ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  have term (σ : Equiv.Perm ι) :
      |Equiv.Perm.sign σ • ∏ i, A (σ i) i| ≤ (B : ℤ) ^ Fintype.card ι := by
    have hprod : |∏ i, A (σ i) i| ≤ (B : ℤ) ^ Fintype.card ι := by
      rw [Finset.abs_prod]
      exact (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i _ => by
        simpa only [← Int.natCast_natAbs] using Int.ofNat_le.mpr (hA (σ i) i)).trans_eq (by simp)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simpa [h] using hprod
  have hdet : |A.det| ≤ ((Fintype.card ι).factorial : ℤ) * (B : ℤ) ^ Fintype.card ι := by
    rw [Matrix.det_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun σ _ => term σ).trans_eq (by simp [Fintype.card_perm])
  exact_mod_cast (show (A.det.natAbs : ℤ) ≤ _ from (Int.natCast_natAbs _).symm ▸ hdet)

private theorem updateCol_det_natAbs_le (A : Matrix ι ι ℤ) (b : ι → ℤ) {B : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B) (i : ι) :
    (A.updateCol i b).det.natAbs ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι :=
  det_natAbs_le_factorial_mul_pow _ fun j k => by
    by_cases hk : k = i
    · subst k
      simpa using hb j
    · simpa [Matrix.updateCol_ne hk] using hA j k

/-- Cramer's coordinate formula for an integer matrix solved over any characteristic-zero field. -/
theorem cramer_coordinate {K : Type*} [Field K] [CharZero K] (A : Matrix ι ι ℤ)
    (b : ι → ℤ) (x : ι → K) (hdet : A.det ≠ 0)
    (hx : (A.map (fun z : ℤ => (z : K))) *ᵥ x = fun i => (b i : K)) (i : ι) :
    x i = (((A.updateCol i b).det : ℤ) : K) / (A.det : K) := by
  let M := A.map (fun z : ℤ => (z : K))
  have h : M.cramer (fun i => (b i : K)) = M.det • x := by
    rw [← hx, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hi : (M.updateCol i (fun j => (b j : K))).det = M.det * x i := by
    simpa only [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] using congrFun h i
  refine (eq_div_iff (Int.cast_ne_zero.mpr hdet)).2 ?_
  rw [Int.cast_det (A.updateCol i b), Matrix.map_updateCol, Int.cast_det A, mul_comm]
  exact hi.symm

/-- Reducing an integer quotient `n / d` weakly decreases both numerator and denominator. -/
theorem reduced_fraction_height (n d : ℤ) (hd : d ≠ 0) :
    let q : ℚ := (n : ℚ) / (d : ℚ)
    q.num.natAbs ≤ n.natAbs ∧ q.den ≤ d.natAbs := by
  rw [← Rat.divInt_eq_div]
  refine ⟨?_, Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
    (by simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd n d))⟩
  obtain rfl | hn := eq_or_ne n 0
  · simp
  · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd n hd))

/-- Reduced coordinate heights of the unique rational solution to a nonsingular integer system. -/
theorem cramer_reduced_height (A : Matrix ι ι ℤ) (b : ι → ℤ) {B : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B)
    (hdet : A.det ≠ 0) (x : ι → ℚ)
    (hx : (A.map (fun z : ℤ => (z : ℚ))) *ᵥ x = fun i => (b i : ℚ)) (i : ι) :
    (x i).num.natAbs ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι ∧
    (x i).den ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [cramer_coordinate A b x hdet hx i]
  exact ⟨(reduced_fraction_height _ _ hdet).1.trans (updateCol_det_natAbs_le A b hA hb i),
    (reduced_fraction_height _ _ hdet).2.trans (det_natAbs_le_factorial_mul_pow _ hA)⟩

/-- Clear all denominators in a rational vector of bounded height simultaneously. -/
theorem clear_bounded_row {ι : Type*} [Fintype ι] (v : ι → ℚ) {B : ℕ}
    (hn : ∀ i, (v i).num.natAbs ≤ B) (hd : ∀ i, (v i).den ≤ B) :
    ∃ (D : ℕ) (a : ι → ℤ), 0 < D ∧ D ≤ B ^ Fintype.card ι ∧
      ∀ i, (a i : ℚ) = (D : ℚ) * v i ∧ (a i).natAbs ≤ B ^ (Fintype.card ι + 1) := by
  classical
  let D := ∏ i, (v i).den
  let e (i : ι) := ∏ j ∈ Finset.univ.erase i, (v j).den
  have he (i : ι) : e i * (v i).den = D := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hD : D ≤ B ^ Fintype.card ι :=
    (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => hd i).trans_eq (by simp)
  refine ⟨D, fun i => (e i : ℤ) * (v i).num, Finset.prod_pos fun i _ => Rat.den_pos (v i), hD,
    fun i => ⟨?_, ?_⟩⟩
  · rw [← he i, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, mul_assoc, Rat.den_mul_eq_num]
  · simpa only [Int.natAbs_mul, Int.natAbs_natCast, pow_succ] using
      Nat.mul_le_mul ((he i ▸ Nat.le_mul_of_pos_right (e i) (Rat.den_pos (v i))).trans hD) (hn i)

/-- A solution over a characteristic-zero field to a nonsingular bounded integer system is a
small rational vector. -/
theorem exists_rat_of_tight_integer_system {K : Type*} [Field K] [CharZero K]
    (A : Matrix ι ι ℤ) (b : ι → ℤ) {B : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B)
    (hdet : A.det ≠ 0) (x : ι → K)
    (hx : (A.map (fun z : ℤ => (z : K))) *ᵥ x = fun i => (b i : K)) :
    ∃ q : ι → ℚ, ∀ i, (q i : K) = x i ∧
      (q i).num.natAbs ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι ∧
      (q i).den ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι :=
  ⟨fun i => ((A.updateCol i b).det : ℚ) / (A.det : ℚ), fun i =>
    ⟨by rw [cramer_coordinate A b x hdet hx i, Rat.cast_div, Rat.cast_intCast, Rat.cast_intCast],
     (reduced_fraction_height _ _ hdet).1.trans (updateCol_det_natAbs_le A b hA hb i),
     (reduced_fraction_height _ _ hdet).2.trans (det_natAbs_le_factorial_mul_pow _ hA)⟩⟩

/-- Rowwise clearing lifts `exists_rat_of_tight_integer_system` to nonsingular rational systems. -/
theorem exists_small_rat_of_tight_system {K : Type*} [Field K] [CharZero K]
    (A : Matrix ι ι ℚ) (b : ι → ℚ) {B : ℕ}
    (hA : ∀ i j, (A i j).num.natAbs ≤ B ∧ (A i j).den ≤ B)
    (hb : ∀ i, (b i).num.natAbs ≤ B ∧ (b i).den ≤ B)
    (hdet : A.det ≠ 0) (x : ι → K)
    (hx : (A.map (fun z : ℚ => (z : K))) *ᵥ x = fun i => (b i : K)) :
    ∃ q : ι → ℚ, ∀ i, (q i : K) = x i ∧
      (q i).num.natAbs ≤ (Fintype.card ι).factorial *
        (B ^ (Fintype.card ι + 2)) ^ Fintype.card ι ∧
      (q i).den ≤ (Fintype.card ι).factorial *
        (B ^ (Fintype.card ι + 2)) ^ Fintype.card ι := by
  classical
  let row (i : ι) : Option ι → ℚ := fun j => j.elim (b i) (A i)
  have hrow (i : ι) (j : Option ι) : (row i j).num.natAbs ≤ B ∧ (row i j).den ≤ B :=
    j.casesOn (hb i) (hA i)
  choose D a hD _ hclear using fun i =>
    clear_bounded_row (row i) (fun j => (hrow i j).1) (fun j => (hrow i j).2)
  let C : Matrix ι ι ℤ := fun i j => a i (some j)
  let d : ι → ℤ := fun i => a i none
  have hcast : C.map (fun z : ℤ => (z : ℚ)) = Matrix.diagonal (fun i => (D i : ℚ)) * A :=
    Matrix.ext fun i j => by rw [Matrix.diagonal_mul]; exact (hclear i (some j)).1
  have hCdet : C.det ≠ 0 := fun hz => by
    have hzq : (C.det : ℚ) = 0 := by exact_mod_cast hz
    rw [Int.cast_det, hcast, Matrix.det_mul, Matrix.det_diagonal] at hzq
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (hD i).ne')
      hdet hzq
  have hmul (i : ι) (j : Option ι) : (a i j : K) = (D i : K) * (row i j : K) := by
    simpa only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] using
      congrArg (Rat.cast : ℚ → K) (hclear i j).1
  have hxC : (C.map (fun z : ℤ => (z : K))) *ᵥ x = fun i => (d i : K) := funext fun i => by
    change (∑ j, (C i j : K) * x j) = (d i : K)
    simp_rw [show ∀ j, (C i j : K) = (D i : K) * (A i j : K) from fun j => hmul i (some j),
      mul_assoc, ← Finset.mul_sum]
    simpa only [d, row, Option.elim_none, hmul i none, Matrix.mulVec, dotProduct,
      Matrix.map_apply] using congrArg ((D i : K) * ·) (congrFun hx i)
  exact exists_rat_of_tight_integer_system C d
    (fun i j => by simpa only [Fintype.card_option, Nat.add_assoc] using (hclear i (some j)).2)
    (fun i => by simpa only [Fintype.card_option, Nat.add_assoc] using (hclear i none).2)
    hCdet x hxC

/-- Binary logarithm bound for Cramer heights of cleared rational rows. -/
theorem log2_le_of_cramer_height {h n B : ℕ}
    (hh : h ≤ n.factorial * (B ^ (n + 2)) ^ n) :
    h.log2 ≤ n * n + (B.log2 + 1) * (n + 2) * n := by
  have hf : n.factorial ≤ 2 ^ (n * n) :=
    n.factorial_le_pow.trans <|
      (Nat.pow_le_pow_left n.lt_two_pow_self.le n).trans_eq (pow_mul ..).symm
  have hp : h ≤ 2 ^ (n * n + (B.log2 + 1) * (n + 2) * n) :=
    (hh.trans (Nat.mul_le_mul hf
      (Nat.pow_le_pow_left (Nat.pow_le_pow_left B.lt_log2_self.le _) _))).trans_eq
      (by rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_assoc])
  obtain rfl | hz := eq_or_ne h 0
  · simp
  · exact Nat.le_of_lt_succ ((Nat.log2_lt hz).mpr (hp.trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

end CramerHeights

section ProjectionObstructions

private theorem weighted_height {σ : Type*} [Fintype σ] (p a : σ → ℤ) {P B : ℕ}
    (hp : ∀ i, (p i).natAbs ≤ P) (ha : ∀ i, (a i).natAbs ≤ B) :
    (∑ i, p i * a i).natAbs ≤ Fintype.card σ * (P * B) := by
  suffices h : |∑ i, p i * a i| ≤ ((Fintype.card σ : ℕ) : ℤ) * ((P : ℤ) * (B : ℤ)) by
    exact_mod_cast (show ((∑ i, p i * a i).natAbs : ℤ) ≤ _ from (Int.natCast_natAbs _).symm ▸ h)
  calc
    _ ≤ ∑ i, |p i * a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : σ, (P : ℤ) * (B : ℤ) := sum_le_sum fun i _ => by
      rw [abs_mul, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact_mod_cast Nat.mul_le_mul (hp i) (ha i)
    _ = _ := by simp

/-- Any nonnegative multiplier annihilating the columns of `H` gives `0 ≤ w ⬝ᵥ r` whenever
`H *ᵥ y ≤ r` is feasible. -/
theorem projected_inequality_of_witness {K ι ν : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] [Fintype ν] (H : Matrix ι ν K) (r : ι → K) (y : ν → K)
    (hy : H *ᵥ y ≤ r) (w : ι → K) (hw : 0 ≤ w) (hH : Hᵀ *ᵥ w = 0) : 0 ≤ w ⬝ᵥ r := by
  have h := dotProduct_le_dotProduct_of_nonneg_left hy hw
  rwa [dotProduct_mulVec, ← mulVec_transpose, hH, zero_dotProduct] at h

/-- Normalize any violating Farkas multiplier to unit `ℓ₁` mass `∑ i, v i = 1`. -/
theorem normalize_violating_multiplier {K ι ν : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype ι] (H : Matrix ι ν K) (r : ι → K)
    (w : ι → K) (hw : 0 ≤ w) (hH : Hᵀ *ᵥ w = 0) (hr : w ⬝ᵥ r < 0) :
    ∃ v : ι → K, 0 ≤ v ∧ Hᵀ *ᵥ v = 0 ∧ (∑ i, v i) = 1 ∧ v ⬝ᵥ r < 0 := by
  obtain ⟨i, hi⟩ : ∃ i, 0 < w i := by
    by_contra! h
    simp [show w = 0 from funext fun i => le_antisymm (h i) (hw i)] at hr
  have hsum : 0 < ∑ i, w i := sum_pos' (fun j _ => hw j) ⟨i, mem_univ i, hi⟩
  refine ⟨(∑ i, w i)⁻¹ • w, fun j => mul_nonneg (inv_nonneg.mpr hsum.le) (hw j),
    by rw [mulVec_smul, hH, smul_zero],
    by simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hsum.ne'],
    by rw [smul_dotProduct, smul_eq_mul]; exact mul_neg_of_pos_of_neg (inv_pos.mpr hsum) hr⟩

/-- Gram matrix `Mᵀ * M` of a real matrix with linearly independent columns is nonsingular. -/
theorem det_gram_ne_zero_of_independent {ι ν : Type*} [Fintype ι] [Fintype ν] [DecidableEq ν]
    {M : Matrix ι ν ℝ} (hM : LinearIndependent ℝ M.col) : (Mᵀ * M).det ≠ 0 := by
  refine nonsingular_iff_det_ne_zero.mp <| Nonsingular.of_linearIndependent_col <|
    mulVec_injective_iff.mp ?_
  change Function.Injective (Mᵀ * M).mulVecLin
  rw [← LinearMap.ker_eq_bot, ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
  exact mulVec_injective_iff.mpr hM

/-- Positive common integer denominator and numerator bounds for an injective rectangular integer
system via Gram normal equations. -/
theorem exists_bounded_scaled_integer_solution {ι ν : Type*} [Fintype ι] [Fintype ν]
    (A : Matrix ι ν ℤ) (b : ι → ℤ) (z : ν → ℝ)
    (hcol : LinearIndependent ℝ (A.map (Int.cast : ℤ → ℝ)).col)
    (hz : (A.map (Int.cast : ℤ → ℝ)) *ᵥ z = (fun j => (b j : ℝ)))
    {B : ℕ} (hA : ∀ i j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B) :
    let T := (Fintype.card ν).factorial * (Fintype.card ι * B ^ 2) ^ Fintype.card ν
    ∃ (q : ℤ) (w : ν → ℤ), 0 < q ∧ q.natAbs ≤ T ^ 2 ∧
      (∀ i, (w i).natAbs ≤ T ^ 2) ∧ ∀ i, (w i : ℝ) = (q : ℝ) * z i := by
  classical
  let G : Matrix ν ν ℤ := Aᵀ * A
  let c : ν → ℤ := Aᵀ *ᵥ b
  have hG : G.map (Int.cast : ℤ → ℝ) =
      (A.map (Int.cast : ℤ → ℝ))ᵀ * A.map (Int.cast : ℤ → ℝ) :=
    Matrix.ext fun i j => by simp [G, Matrix.mul_apply]
  have hdet : G.det ≠ 0 := fun hf =>
    det_gram_ne_zero_of_independent hcol (by rw [← hG, ← Int.cast_det, hf, Int.cast_zero])
  have hgram : G.map (Int.cast : ℤ → ℝ) *ᵥ z = fun j => (c j : ℝ) := by
    have hb' : (fun j => (c j : ℝ)) = (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ fun j => (b j : ℝ) :=
      funext fun j => by simp [c, Matrix.mulVec, dotProduct]
    rw [hG, hb', ← mulVec_mulVec, hz]
  have hgB (i j : ν) : (G i j).natAbs ≤ Fintype.card ι * B ^ 2 := by
    change (∑ k, A k i * A k j).natAbs ≤ _
    simpa only [sq] using weighted_height (fun k => A k i) (fun k => A k j) (hA · i) (hA · j)
  have hcB (j : ν) : (c j).natAbs ≤ Fintype.card ι * B ^ 2 := by
    change (∑ k, A k j * b k).natAbs ≤ _
    simpa only [sq] using weighted_height (fun k => A k j) b (hA · j) hb
  have hD := det_natAbs_le_factorial_mul_pow G hgB
  refine ⟨G.det * G.det, fun i => G.det * (G.updateCol i c).det, mul_self_pos.mpr hdet,
    by simpa [Int.natAbs_mul, pow_two] using Nat.mul_le_mul hD hD,
    fun i => by
      simpa [Int.natAbs_mul, pow_two] using
        Nat.mul_le_mul hD (updateCol_det_natAbs_le G c hgB hcB i),
    fun i => ?_⟩
  have he := (eq_div_iff (Int.cast_ne_zero.mpr hdet)).mp (cramer_coordinate G c z hdet hgram i)
  simp only [Int.cast_mul]
  rw [← he]
  ring

/-- Uniform bound on integer multipliers eliminating `d` variables from rows bounded by `B`. -/
@[expose] def projectionMultiplierBound (d B : ℕ) : ℕ :=
  ((d + 1).factorial * ((d + 1) * max 1 B ^ 2) ^ (d + 1)) ^ 2

/-- Every infeasible system `H *ᵥ y ≤ r` with integer matrix `H` of entry bound `B` has a
nonnegative integer Farkas witness supported on at most `d + 1` rows with entries bounded by
`projectionMultiplierBound d B` (independent of row count `|ι|`). -/
theorem bounded_integer_obstruction {ι : Type*} [Finite ι] {d : ℕ}
    (H : Matrix ι (Fin d) ℤ) (r : ι → ℝ) {B : ℕ} (hH : ∀ i j, (H i j).natAbs ≤ B)
    (hempty : ¬ ∃ y, H.map (Int.cast : ℤ → ℝ) *ᵥ y ≤ r) :
    ∃ (t : Finset ι) (p : t → ℤ), t.card ≤ d + 1 ∧
      (∀ i, 0 ≤ p i ∧ (p i).natAbs ≤ projectionMultiplierBound d B) ∧
      (∀ j, ∑ i : t, p i * H i j = 0) ∧ ∑ i : t, (p i : ℝ) * r i < 0 := by
  classical
  have := Fintype.ofFinite ι
  let H' := H.map (Int.cast : ℤ → ℝ)
  obtain ⟨w, hw, hwH, hwr⟩ := (Matrix.not_exists_mulVec_le_iff H' r).mp hempty
  rw [← Matrix.mulVec_transpose] at hwH
  obtain ⟨v, hv, hvH, hvm, hvr⟩ := normalize_violating_multiplier H' r w hw hwH hwr
  obtain ⟨t, z, _, hind, hz, hzs, hzm, hzr⟩ :=
    Cslib.ForMathlib.Matrix.exists_linearIndepOn_convex_sum_le (fun i => H' i) r Finset.univ v
      fun i _ => hv i
  have hcard : t.card ≤ d + 1 := by
    simpa [Module.finrank_prod] using hind.linearIndependent.fintype_card_le_finrank
  let A : Matrix (Option (Fin d)) t ℤ := of fun j i => j.elim 1 (fun k => H i k)
  let b : Option (Fin d) → ℤ := fun j => j.elim 1 (fun _ => 0)
  let e : ((Fin d → ℝ) × ℝ) ≃ₗ[ℝ] (Option (Fin d) → ℝ) :=
    (LinearEquiv.prodComm ℝ (Fin d → ℝ) ℝ).trans
      (LinearEquiv.piOptionEquivProd ℝ (M := fun _ : Option (Fin d) => ℝ)).symm
  have hAcol : LinearIndependent ℝ (A.map (Int.cast : ℤ → ℝ)).col := by
    convert hind.linearIndependent.map' e.toLinearMap e.ker using 1
    ext i j
    cases j with
    | none => exact Int.cast_one
    | some _ => rfl
  have hsum (j : Fin d) : (∑ i ∈ t, z i * H' i j) = 0 := by
    have h := congrFun hzs j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h.trans (by simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hvH j)
  have hx : (A.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i : t => z i) = fun j => (b j : ℝ) := funext fun j =>
    j.casesOn (by simpa [A, b, Matrix.mulVec, dotProduct, ← t.sum_coe_sort] using hzm.trans hvm)
      fun j => by
        simpa [A, b, H', Matrix.mulVec, dotProduct, ← t.sum_coe_sort, mul_comm] using hsum j
  obtain ⟨q, p, hq, _, hp, hpz⟩ := exists_bounded_scaled_integer_solution A b
    (fun i : t => z i) hAcol hx (B := max 1 B)
    (fun j i => j.casesOn (by simp [A]) fun j => by
      simpa [A] using (hH i j).trans (le_max_right 1 B))
    (fun j => by cases j <;> simp [b])
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨t, p, hcard, fun i => ⟨by exact_mod_cast (show (0 : ℝ) ≤ (p i : ℝ) from
      (hpz i).symm ▸ mul_nonneg hqR.le (hz i i.property)), (hp i).trans <| by
        simp only [Fintype.card_coe, Fintype.card_option, Fintype.card_fin,
          projectionMultiplierBound]
        gcongr⟩, fun j => by
      suffices h : (∑ i : t, (p i : ℝ) * (H i j : ℝ)) = 0 by exact_mod_cast h
      simpa [hpz, mul_assoc, ← Finset.mul_sum, H', ← t.sum_coe_sort] using
        Or.inr (hsum j), by
    simpa only [hpz, mul_assoc, ← Finset.mul_sum, ← t.sum_coe_sort] using
      mul_neg_of_pos_of_neg hqR (hzr.trans_lt hvr)⟩

end ProjectionObstructions

section BoundedProjectionCuts

variable {ι κ : Type*} [Fintype κ] {d : ℕ}

/-- Coefficient and constant height bound for every relevant projected integer cut. -/
@[expose] def projectionCoefficientBound (d B : ℕ) : ℕ :=
  (d + 1) * (projectionMultiplierBound d B * B)

/-- Polynomial bit-length bound for `projectionCoefficientBound d B`. -/
theorem projectionCoefficientBound_le_pow (d B L : ℕ) (hB : B ≤ 2 ^ L) :
    projectionCoefficientBound d B ≤
      2 ^ ((d + 1) + 2 * ((d + 1) ^ 2 + ((d + 1) + 2 * L) * (d + 1)) + L) := by
  let n := d + 1
  have hn : n ≤ 2 ^ n := n.lt_two_pow_self.le
  have hf : n.factorial ≤ 2 ^ (n * n) :=
    n.factorial_le_pow.trans <| (Nat.pow_le_pow_left hn n).trans_eq (pow_mul ..).symm
  have hinner : n * (max 1 B) ^ 2 ≤ 2 ^ (n + 2 * L) :=
    (Nat.mul_le_mul hn (Nat.pow_le_pow_left (max_le Nat.one_le_two_pow hB) 2)).trans_eq
      (by rw [← pow_mul, ← pow_add, Nat.mul_comm L 2])
  have hT : n.factorial * (n * (max 1 B) ^ 2) ^ n ≤ 2 ^ (n ^ 2 + (n + 2 * L) * n) :=
    (Nat.mul_le_mul hf (Nat.pow_le_pow_left hinner n)).trans_eq (by rw [← pow_mul, ← pow_add, sq])
  exact (Nat.mul_le_mul hn (Nat.mul_le_mul (Nat.pow_le_pow_left hT 2) hB)).trans_eq <| by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    dsimp only [n]
    ring

private theorem projected_cut_valid (G : Matrix ι κ ℤ) (H : Matrix ι (Fin d) ℤ)
    (c : ι → ℤ) (t : Finset ι) (p : t → ℤ) (hp : ∀ i, 0 ≤ p i)
    (hz : ∀ j, ∑ i : t, p i * H i j = 0) (x : κ → ℝ) (y : Fin d → ℝ)
    (hxy : H.map (Int.cast : ℤ → ℝ) *ᵥ y ≤
      (fun i => (c i : ℝ)) - G.map (Int.cast : ℤ → ℝ) *ᵥ x) :
    0 ≤ ∑ i : t, (p i : ℝ) * (c i - (G.map (Int.cast : ℤ → ℝ) *ᵥ x) i) :=
  projected_inequality_of_witness (of fun (i : t) j => (H i j : ℝ)) _ y (fun i => hxy i)
    (fun i : t => (p i : ℝ)) (fun i => by change (0 : ℝ) ≤ (p i : ℝ); exact_mod_cast hp i) <|
      funext fun j => by
        have hj : ∑ i : t, (p i : ℝ) * (H i j : ℝ) = 0 := by exact_mod_cast hz j
        simpa [Matrix.mulVec, dotProduct, mul_comm] using hj

private theorem weighted_affine_residual (G : Matrix ι κ ℤ) (c : ι → ℤ) (t : Finset ι)
    (p : t → ℤ) (x : κ → ℝ) :
    (∑ i : t, (p i : ℝ) * ((c i : ℝ) - (G.map (Int.cast : ℤ → ℝ) *ᵥ x) i)) =
      ((∑ i : t, p i * c i : ℤ) : ℝ) -
      ∑ j, ((∑ i : t, p i * G i j : ℤ) : ℝ) * x j := by
  simp only [Int.cast_sum, Int.cast_mul, mul_sub, sum_sub_distrib, Matrix.mulVec,
    dotProduct, Matrix.map_apply, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm (f := fun i j => (p i : ℝ) * ((G i j : ℝ) * x j))]

/-- Every point outside an integer polyhedron projection is separated by a bounded-height integer
halfspace valid on the entire projection. -/
theorem exists_bounded_projection_cut [Finite ι] (G : Matrix ι κ ℤ) (H : Matrix ι (Fin d) ℤ)
    (c : ι → ℤ) {B : ℕ} (hG : ∀ i j, (G i j).natAbs ≤ B)
    (hH : ∀ i j, (H i j).natAbs ≤ B) (hc : ∀ i, (c i).natAbs ≤ B) (x : κ → ℝ)
    (hout : ¬ ∃ y, H.map (Int.cast : ℤ → ℝ) *ᵥ y ≤
      (fun i => (c i : ℝ)) - G.map (Int.cast : ℤ → ℝ) *ᵥ x) :
    ∃ (a : κ → ℤ) (b : ℤ), (∀ j, (a j).natAbs ≤ projectionCoefficientBound d B) ∧
      b.natAbs ≤ projectionCoefficientBound d B ∧
      (∀ (u : κ → ℝ) (v : Fin d → ℝ), H.map (Int.cast : ℤ → ℝ) *ᵥ v ≤
        (fun i => (c i : ℝ)) - G.map (Int.cast : ℤ → ℝ) *ᵥ u →
        (∑ j, (a j : ℝ) * u j) ≤ b) ∧ (b : ℝ) < ∑ j, (a j : ℝ) * x j := by
  obtain ⟨t, p, ht, hp, hz, hneg⟩ := bounded_integer_obstruction H _ hH hout
  have bound (f : t → ℤ) (hf : ∀ i, (f i).natAbs ≤ B) :
      (∑ i : t, p i * f i).natAbs ≤ projectionCoefficientBound d B :=
    (weighted_height p f (fun i => (hp i).2) hf).trans <| by
      simpa [projectionCoefficientBound] using Nat.mul_le_mul_right _ ht
  refine ⟨fun j => ∑ i : t, p i * G i j, ∑ i : t, p i * c i,
    fun j => bound _ (hG · j), bound _ (hc ·),
    fun u v hv => sub_nonneg.mp <| weighted_affine_residual G c t p u ▸
      projected_cut_valid G H c t p (fun i => (hp i).1) hz u v hv,
    sub_neg.mp <| weighted_affine_residual G c t p x ▸ hneg⟩

/-- Preserving bounded integer affine inequalities preserves membership in an integer projection. -/
theorem projection_of_preserving_affine_tests [Finite ι] (G : Matrix ι κ ℤ)
    (H : Matrix ι (Fin d) ℤ) (c : ι → ℤ) {B : ℕ} (hG : ∀ i j, (G i j).natAbs ≤ B)
    (hH : ∀ i j, (H i j).natAbs ≤ B) (hc : ∀ i, (c i).natAbs ≤ B) {x x' : κ → ℝ}
    (hx : ∃ y, H.map (Int.cast : ℤ → ℝ) *ᵥ y ≤
      (fun i => (c i : ℝ)) - G.map (Int.cast : ℤ → ℝ) *ᵥ x)
    (tests : ∀ (a : κ → ℤ) (b : ℤ), (∀ j, (a j).natAbs ≤ projectionCoefficientBound d B) →
      b.natAbs ≤ projectionCoefficientBound d B → (∑ j, (a j : ℝ) * x j) ≤ b →
      (∑ j, (a j : ℝ) * x' j) ≤ b) :
    ∃ y, H.map (Int.cast : ℤ → ℝ) *ᵥ y ≤
      (fun i => (c i : ℝ)) - G.map (Int.cast : ℤ → ℝ) *ᵥ x' := by
  by_contra h
  obtain ⟨a, b, ha, hb, hvalid, hviol⟩ := exists_bounded_projection_cut G H c hG hH hc x' h
  obtain ⟨y, hy⟩ := hx
  exact hviol.not_ge (tests a b ha hb (hvalid x y hy))

/-- Integer entry height after clearing one rational block row of `k + d + 1` entries. -/
@[expose] def clearedProjectionRowBound (k d B : ℕ) : ℕ := B ^ (k + d + 2)

/-- Bit-length exponent bounding projected integer cuts from `L`-bit rational rows. -/
@[expose] def projectionTestBitBound (k d L : ℕ) : ℕ :=
  let n := d + 1
  let u := L * (k + d + 2)
  n + ((n * n + (n + u * 2) * n) * 2 + u)

/-- Power-of-two bound for `projectionCoefficientBound d (clearedProjectionRowBound k d B)`. -/
theorem projection_test_height_le_pow (k d B L : ℕ) (hB : B ≤ 2 ^ L) :
    projectionCoefficientBound d (clearedProjectionRowBound k d B) ≤
      2 ^ projectionTestBitBound k d L := by
  have hC : clearedProjectionRowBound k d B ≤ 2 ^ (L * (k + d + 2)) :=
    (Nat.pow_le_pow_left hB (k + d + 2)).trans_eq (pow_mul 2 L (k + d + 2)).symm
  refine (projectionCoefficientBound_le_pow d _ _ hC).trans_eq (congrArg (2 ^ ·) ?_)
  dsimp only [projectionTestBitBound]
  ring

private theorem sum_scaled_coefficients {j : Type*} [Fintype j] (q : j → ℚ) (a : j → ℤ)
    (D : ℕ) (h : ∀ i, (a i : ℚ) = (D : ℚ) * q i) (v : j → ℝ) :
    (∑ i, (a i : ℝ) * v i) = (D : ℝ) * ∑ i, (q i : ℝ) * v i := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by
    rw [show (a i : ℝ) = (D : ℝ) * (q i : ℝ) by exact_mod_cast h i, mul_assoc]

/-- Rowwise clearing turns a bounded rational block system into an equivalent integer system. -/
theorem exists_integer_projection_system (G : Matrix ι κ ℚ) (H : Matrix ι (Fin d) ℚ)
    (c : ι → ℚ) {B : ℕ}
    (hG : ∀ i j, (G i j).num.natAbs ≤ B ∧ (G i j).den ≤ B)
    (hH : ∀ i j, (H i j).num.natAbs ≤ B ∧ (H i j).den ≤ B)
    (hc : ∀ i, (c i).num.natAbs ≤ B ∧ (c i).den ≤ B) :
    ∃ (G' : Matrix ι κ ℤ) (H' : Matrix ι (Fin d) ℤ) (c' : ι → ℤ),
      (∀ i j, (G' i j).natAbs ≤ clearedProjectionRowBound (Fintype.card κ) d B) ∧
      (∀ i j, (H' i j).natAbs ≤ clearedProjectionRowBound (Fintype.card κ) d B) ∧
      (∀ i, (c' i).natAbs ≤ clearedProjectionRowBound (Fintype.card κ) d B) ∧
      ∀ (x : κ → ℝ) (y : Fin d → ℝ),
        (H.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤ (fun i => (c i : ℝ)) - G.map (Rat.cast : ℚ → ℝ) *ᵥ x) ↔
        H'.map (Int.cast : ℤ → ℝ) *ᵥ y ≤
          (fun i => (c' i : ℝ)) - G'.map (Int.cast : ℤ → ℝ) *ᵥ x := by
  classical
  let row (i : ι) : Option (κ ⊕ Fin d) → ℚ := fun j => j.elim (c i) (Sum.elim (G i) (H i))
  have hrow (i : ι) (j : Option (κ ⊕ Fin d)) :
      (row i j).num.natAbs ≤ B ∧ (row i j).den ≤ B :=
    j.casesOn (hc i) fun j => j.casesOn (hG i) (hH i)
  choose D a hD _ ha using fun i =>
    clear_bounded_row (row i) (fun j => (hrow i j).1) (fun j => (hrow i j).2)
  let G' : Matrix ι κ ℤ := fun i j => a i (some (.inl j))
  let H' : Matrix ι (Fin d) ℤ := fun i j => a i (some (.inr j))
  let c' := fun i => a i none
  have bound (i : ι) (j : Option (κ ⊕ Fin d)) :
      (a i j).natAbs ≤ clearedProjectionRowBound (Fintype.card κ) d B := by
    simpa [clearedProjectionRowBound, Nat.add_assoc] using (ha i j).2
  refine ⟨G', H', c', (fun i j => bound i (some (.inl j))),
    (fun i j => bound i (some (.inr j))), (fun i => bound i none),
    fun x y => forall_congr' fun i => ?_⟩
  change (∑ j, (H i j : ℝ) * y j) ≤ (c i : ℝ) - ∑ j, (G i j : ℝ) * x j ↔
    (∑ j, (H' i j : ℝ) * y j) ≤ (c' i : ℝ) - ∑ j, (G' i j : ℝ) * x j
  rw [sum_scaled_coefficients (G i) (G' i) (D i) (fun j => (ha i (some (.inl j))).1) x,
    sum_scaled_coefficients (H i) (H' i) (D i) (fun j => (ha i (some (.inr j))).1) y,
    show (c' i : ℝ) = (D i : ℝ) * (c i : ℝ) by exact_mod_cast (ha i none).1, ← mul_sub]
  exact (mul_le_mul_iff_right₀ (by exact_mod_cast hD i : (0 : ℝ) < D i)).symm

private theorem integer_projection_presentation {ν : Type*} [Fintype ν]
    (G : Matrix ι κ ℚ) (H : Matrix ι ν ℚ) (c : ι → ℚ) {B : ℕ}
    (hG : ∀ i j, (G i j).num.natAbs ≤ B ∧ (G i j).den ≤ B)
    (hH : ∀ i j, (H i j).num.natAbs ≤ B ∧ (H i j).den ≤ B)
    (hc : ∀ i, (c i).num.natAbs ≤ B ∧ (c i).den ≤ B) :
    ∃ (G' : Matrix ι κ ℤ) (H' : Matrix ι (Fin (Fintype.card ν)) ℤ) (c' : ι → ℤ),
      (∀ i j, (G' i j).natAbs ≤ clearedProjectionRowBound (Fintype.card κ) (Fintype.card ν) B) ∧
      (∀ i j, (H' i j).natAbs ≤ clearedProjectionRowBound (Fintype.card κ) (Fintype.card ν) B) ∧
      (∀ i, (c' i).natAbs ≤ clearedProjectionRowBound (Fintype.card κ) (Fintype.card ν) B) ∧
      ∀ x : κ → ℝ, (∃ y, H.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤
          (fun i => (c i : ℝ)) - G.map (Rat.cast : ℚ → ℝ) *ᵥ x) ↔
        ∃ y, H'.map (Int.cast : ℤ → ℝ) *ᵥ y ≤
          (fun i => (c' i : ℝ)) - G'.map (Int.cast : ℤ → ℝ) *ᵥ x := by
  classical
  let e := Fintype.equivFin ν
  let Hf : Matrix ι (Fin (Fintype.card ν)) ℚ := H.submatrix id e.symm
  have remap (v : ν → ℝ) :
      Hf.map (Rat.cast : ℚ → ℝ) *ᵥ (v ∘ e.symm) = H.map (Rat.cast : ℚ → ℝ) *ᵥ v :=
    funext fun i => e.symm.sum_comp fun j => (H i j : ℝ) * v j
  obtain ⟨G', H', c', hGI, hHI, hcI, hequiv⟩ :=
    exists_integer_projection_system G Hf c hG (fun i j => hH i (e.symm j)) hc
  exact ⟨G', H', c', hGI, hHI, hcI, fun x =>
    ⟨fun ⟨y, hy⟩ => ⟨y ∘ e.symm, (hequiv x _).mp ((remap y).symm ▸ hy)⟩,
     fun ⟨z, hz⟩ => ⟨z ∘ e, (remap _).symm.trans_le
       (by simpa [Function.comp_def] using (hequiv x z).mpr hz)⟩⟩⟩

/-- Preserving bounded integer halfspaces preserves membership in any rational projection. -/
theorem rational_projection_of_affine_tests [Finite ι] {ν : Type*} [Fintype ν]
    (G : Matrix ι κ ℚ) (H : Matrix ι ν ℚ) (c : ι → ℚ) {B : ℕ}
    (hG : ∀ i j, (G i j).num.natAbs ≤ B ∧ (G i j).den ≤ B)
    (hH : ∀ i j, (H i j).num.natAbs ≤ B ∧ (H i j).den ≤ B)
    (hc : ∀ i, (c i).num.natAbs ≤ B ∧ (c i).den ≤ B) {x x' : κ → ℝ}
    (hx : ∃ y, H.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤
      (fun i => (c i : ℝ)) - G.map (Rat.cast : ℚ → ℝ) *ᵥ x)
    (tests : ∀ (a : κ → ℤ) (b : ℤ), (∀ j, (a j).natAbs ≤
        projectionCoefficientBound (Fintype.card ν)
          (clearedProjectionRowBound (Fintype.card κ) (Fintype.card ν) B)) →
      b.natAbs ≤ projectionCoefficientBound (Fintype.card ν)
        (clearedProjectionRowBound (Fintype.card κ) (Fintype.card ν) B) →
      (∑ j, (a j : ℝ) * x j) ≤ b → (∑ j, (a j : ℝ) * x' j) ≤ b) :
    ∃ y, H.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤
      (fun i => (c i : ℝ)) - G.map (Rat.cast : ℚ → ℝ) *ᵥ x' := by
  have := Fintype.ofFinite ι
  obtain ⟨G', H', c', hGI, hHI, hcI, hequiv⟩ :=
    integer_projection_presentation G H c hG hH hc
  exact (hequiv x').mpr <| projection_of_preserving_affine_tests G' H' c' hGI hHI hcI
    ((hequiv x).mp hx) tests

/-- A rational projection equals the intersection of its valid bounded-height integer cuts. -/
theorem rational_projection_iff_bounded_cuts [Finite ι] {ν : Type*} [Fintype ν]
    (G : Matrix ι κ ℚ) (H : Matrix ι ν ℚ) (c : ι → ℚ) {B : ℕ}
    (hG : ∀ i j, (G i j).num.natAbs ≤ B ∧ (G i j).den ≤ B)
    (hH : ∀ i j, (H i j).num.natAbs ≤ B ∧ (H i j).den ≤ B)
    (hc : ∀ i, (c i).num.natAbs ≤ B ∧ (c i).den ≤ B) (x : κ → ℝ) :
    (∃ y, H.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤
        (fun i => (c i : ℝ)) - G.map (Rat.cast : ℚ → ℝ) *ᵥ x) ↔
      ∀ (a : κ → ℤ) (b : ℤ), (∀ j, (a j).natAbs ≤ projectionCoefficientBound
        (Fintype.card ν) (clearedProjectionRowBound (Fintype.card κ) (Fintype.card ν) B)) →
      b.natAbs ≤ projectionCoefficientBound (Fintype.card ν)
        (clearedProjectionRowBound (Fintype.card κ) (Fintype.card ν) B) →
      (∀ (u : κ → ℝ) (v : ν → ℝ), H.map (Rat.cast : ℚ → ℝ) *ᵥ v ≤
          (fun i => (c i : ℝ)) - G.map (Rat.cast : ℚ → ℝ) *ᵥ u →
        (∑ j, (a j : ℝ) * u j) ≤ b) → (∑ j, (a j : ℝ) * x j) ≤ b := by
  have := Fintype.ofFinite ι
  refine ⟨fun ⟨y, hy⟩ a b _ _ h => h x y hy, fun tests => ?_⟩
  obtain ⟨G', H', c', hGI, hHI, hcI, hequiv⟩ := integer_projection_presentation G H c hG hH hc
  refine (hequiv x).mpr (by_contra fun h => ?_)
  obtain ⟨a, b, ha, hb, hvalid, hcut⟩ := exists_bounded_projection_cut G' H' c' hGI hHI hcI x h
  exact hcut.not_ge (tests a b ha hb fun u v hv =>
    let ⟨z, hz⟩ := (hequiv u).mp ⟨v, hv⟩; hvalid u z hz)

end BoundedProjectionCuts

section PolyhedronVertices

variable {K E ι : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  [AddCommGroup E] [Module K E] [Finite ι]

private theorem moveToTightRow (A : ι → E →ₗ[K] K) (b : ι → K) (x d : E)
    (hx : ∀ i, A i x ≤ b i) (hd : ∀ i, A i x = b i → A i d = 0)
    (hpos : ∃ i, 0 < A i d) :
    ∃ y, (∀ i, A i y ≤ b i) ∧ (∀ i, A i x = b i → A i y = b i) ∧
      ∃ k, A k x < b k ∧ A k y = b k := by
  classical
  have := Fintype.ofFinite ι
  let s := univ.filter fun i => 0 < A i d
  obtain ⟨k, hk, hmin⟩ := s.exists_min_image (fun i => (b i - A i x) / A i d)
    (let ⟨i, hi⟩ := hpos; ⟨i, by simpa [s] using hi⟩)
  have hkpos : 0 < A k d := by simpa [s] using hk
  refine ⟨x + ((b k - A k x) / A k d) • d, fun j => ?_, fun j hj => by simp [hd j hj, hj],
    k, lt_of_le_of_ne (hx k) fun he => hkpos.ne' (hd k he),
    by simp only [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hkpos.ne', add_sub_cancel]⟩
  simp only [map_add, map_smul, smul_eq_mul]
  by_cases hj : 0 < A j d
  · linarith [(le_div_iff₀ hj).mp (hmin j (by simpa [s] using hj))]
  · exact (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (div_nonneg (sub_nonneg.mpr (hx k)) hkpos.le) (le_of_not_gt hj))).trans (hx j)

/-- Every nonempty pointed finite inequality system has a feasible point whose tight rows separate
directions. -/
theorem exists_feasible_tight_rows_separate (A : ι → E →ₗ[K] K) (b : ι → K)
    (hsep : ∀ d : E, (∀ i, A i d = 0) → d = 0)
    (hne : ∃ x, ∀ i, A i x ≤ b i) :
    ∃ x, (∀ i, A i x ≤ b i) ∧
      ∀ d : E, (∀ i, A i x = b i → A i d = 0) → d = 0 := by
  classical
  have := Fintype.ofFinite ι
  let slack (x : E) := univ.filter fun i => A i x < b i
  have hex : ∃ n, ∃ x, (∀ i, A i x ≤ b i) ∧ (slack x).card = n :=
    let ⟨x₀, hx₀⟩ := hne; ⟨_, x₀, hx₀, rfl⟩
  obtain ⟨x, hx, hcard⟩ := Nat.find_spec hex
  refine ⟨x, hx, fun d hd => by_contra fun hne' => ?_⟩
  obtain ⟨j, hj⟩ : ∃ i, A i d ≠ 0 := by_contra fun h => hne' (hsep d (by push Not at h; exact h))
  obtain ⟨y, hy, hpres, k, hk, hky⟩ := (lt_or_gt_of_ne hj).elim
    (fun hneg => moveToTightRow A b x (-d) hx (fun i hi => by simp [hd i hi])
      ⟨j, by simpa using hneg⟩)
    (fun hpos => moveToTightRow A b x d hx hd ⟨j, hpos⟩)
  have hlt : slack y ⊂ slack x := Finset.ssubset_iff_exists_subset_erase.mpr
    ⟨k, by simpa [slack] using hk, fun i hi => by
      have hyi : A i y < b i := by simpa [slack] using hi
      exact Finset.mem_erase.mpr ⟨fun h => hyi.ne (h ▸ hky), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_le_of_ne (hx i) fun he => hyi.ne (hpres i he)⟩⟩⟩
  exact Nat.find_min hex (hcard ▸ Finset.card_lt_card hlt) ⟨y, hy, rfl⟩

/-- At a pointed vertex the active normals span the full dual space. -/
theorem exists_feasible_tight_rows_span (A : ι → E →ₗ[K] K) (b : ι → K)
    (hsep : ∀ d : E, (∀ i, A i d = 0) → d = 0)
    (hne : ∃ x, ∀ i, A i x ≤ b i) :
    ∃ x, (∀ i, A i x ≤ b i) ∧
      Submodule.span K (Set.range (fun i : {i // A i x = b i} => A i)) = ⊤ := by
  obtain ⟨x, hx, hker⟩ := exists_feasible_tight_rows_separate A b hsep hne
  exact ⟨x, hx, eq_top_iff.mpr fun f _ => mem_span_of_iInf_ker_le_ker fun d hd => by
    simp [hker d fun i hi => ((Submodule.mem_iInf _).mp hd ⟨i, hi⟩ : A i d = 0)]⟩

/-- A pointed feasible system admits a feasible vertex cut out by a square nonsingular
submatrix of active rows. -/
theorem exists_feasible_tight_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ K) (b : ι → K)
    (hsep : ∀ d : κ → K, A *ᵥ d = 0 → d = 0) (hne : ∃ x, A *ᵥ x ≤ b) :
    ∃ x, A *ᵥ x ≤ b ∧ ∃ sel : κ → ι, Function.Injective sel ∧
      (A.submatrix sel id).det ≠ 0 ∧ ∀ j, (A *ᵥ x) (sel j) = b (sel j) := by
  classical
  let row (i : ι) : (κ → K) →ₗ[K] K := (LinearMap.proj (R := K) i).comp A.mulVecLin
  have hrow : ∀ d, (∀ i, row i d = 0) → d = 0 := fun d hd => hsep d (funext hd)
  obtain ⟨x, hx, hspan⟩ := exists_feasible_tight_rows_span row b hrow hne
  obtain ⟨σ, pick, hp, hs, hli⟩ :=
    exists_linearIndependent' K (fun i : {i // row i x = b i} => row i)
  let forms := (fun i : {i // row i x = b i} => row i) ∘ pick
  have hfull : Submodule.span K (Set.range forms) = ⊤ := hs.trans hspan
  have : Finite σ := Finite.of_injective pick hp
  let : Fintype σ := Fintype.ofFinite σ
  let e : κ ≃ σ := Fintype.equivOfCardEq <|
    (Module.finrank_eq_card_basis (Pi.basisFun K κ).dualBasis).symm.trans
      (Module.finrank_eq_card_basis (Module.Basis.mk hli hfull.ge))
  let sel (j : κ) := (pick (e j)).val
  refine ⟨x, hx, sel, Subtype.val_injective.comp (hp.comp e.injective),
    IsUnit.ne_zero <| (A.submatrix sel id).isUnit_iff_isUnit_det.mp <|
      Matrix.mulVec_injective_iff_isUnit.mp fun u v huv => sub_eq_zero.mp <| hrow _ fun i => ?_,
    fun j => (pick (e j)).property⟩
  refine Submodule.span_induction (p := fun f _ => f (u - v) = 0)
    (by
      rintro _ ⟨j, rfl⟩
      rw [map_sub, sub_eq_zero]
      have h : row (sel (e.symm j)) u = row (sel (e.symm j)) v := congrFun huv (e.symm j)
      simpa [forms, sel] using h)
    (by simp) (fun _ _ _ _ h₁ h₂ => by simp [h₁, h₂]) (fun _ _ _ h => by simp [h])
    (by simp [hfull] : row i ∈ Submodule.span K (Set.range forms))

omit [LinearOrder K] [IsStrictOrderedRing K] [Finite ι] in
/-- Append signed orthant constraints (`-x_j ≤ 0` if `positive j`, else `x_j ≤ 0`). -/
@[expose] def orthantCutRows {κ : Type*} [DecidableEq κ] (A : Matrix ι κ K) (positive : κ → Bool) :
    Matrix (ι ⊕ κ) κ K :=
  Matrix.of fun i j => i.elim (fun r => A r j)
    (fun k => if j = k then (if positive k then -1 else 1) else 0)

omit [LinearOrder K] [IsStrictOrderedRing K] [Finite ι] in
@[simp, scoped grind =]
theorem orthantCutRows_mulVec_inl {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ K) (positive : κ → Bool) (x : κ → K) (i : ι) :
    (orthantCutRows A positive *ᵥ x) (.inl i) = (A *ᵥ x) i := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] [Finite ι] in
@[simp, scoped grind =]
theorem orthantCutRows_mulVec_inr {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ K) (positive : κ → Bool) (x : κ → K) (j : κ) :
    (orthantCutRows A positive *ᵥ x) (.inr j) = if positive j then -x j else x j := by
  simp [orthantCutRows, Matrix.mulVec, dotProduct, ite_mul]

/-- Every nonempty finite inequality system has a feasible point determined by a square
nonsingular tight subsystem of original and orthant-sign rows. -/
theorem exists_orthant_tight_submatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ K) (b : ι → K) (hne : ∃ x, A *ᵥ x ≤ b) :
    ∃ (positive : κ → Bool) (x : κ → K), A *ᵥ x ≤ b ∧
      ∃ sel : κ → ι ⊕ κ, Function.Injective sel ∧
        ((orthantCutRows A positive).submatrix sel id).det ≠ 0 ∧
        ∀ j, (orthantCutRows A positive *ᵥ x) (sel j) = (sel j).elim b (fun _ => 0) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  let positive (j : κ) := decide (0 ≤ x₀ j)
  have hfeas : orthantCutRows A positive *ᵥ x₀ ≤ Sum.elim b (fun _ => 0) := fun i =>
    i.casesOn (hx₀ ·) fun j => by
      by_cases hj : 0 ≤ x₀ j
      · simp [positive, hj]
      · simpa [positive, hj] using le_of_not_ge hj
  have hsep (d : κ → K) (hd : orthantCutRows A positive *ᵥ d = 0) : d = 0 := funext fun j => by
    cases hj : positive j <;> simpa [hj] using congrFun hd (.inr j)
  obtain ⟨x, hx, sel, hs, hdet, ht⟩ :=
    exists_feasible_tight_submatrix (orthantCutRows A positive) _ hsep ⟨_, hfeas⟩
  exact ⟨positive, x, fun i => hx (.inl i), sel, hs, hdet, ht⟩

end PolyhedronVertices

section SmallRationalWitnesses

/-- A nonempty rational polyhedron over any ordered field contains a rational point with reduced
numerator and denominator bounded solely in terms of variable dimension and row height. -/
theorem exists_small_rat_feasible
    {K ι κ : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [Finite ι] [Fintype κ]
    (A : Matrix ι κ ℚ) (b : ι → ℚ) {B : ℕ} (hB : 1 ≤ B)
    (hA : ∀ i j, (A i j).num.natAbs ≤ B ∧ (A i j).den ≤ B)
    (hb : ∀ i, (b i).num.natAbs ≤ B ∧ (b i).den ≤ B)
    (hne : ∃ x : κ → K, (A.map (fun z : ℚ => (z : K))) *ᵥ x ≤ fun i => (b i : K)) :
    ∃ q : κ → ℚ, A *ᵥ q ≤ b ∧ ∀ j,
      (q j).num.natAbs ≤ (Fintype.card κ).factorial *
        (B ^ (Fintype.card κ + 2)) ^ Fintype.card κ ∧
      (q j).den ≤ (Fintype.card κ).factorial *
        (B ^ (Fintype.card κ + 2)) ^ Fintype.card κ := by
  classical
  let A' := A.map (fun z : ℚ => (z : K))
  obtain ⟨p, x, hx, sel, _, hdet, ht⟩ := exists_orthant_tight_submatrix A' _ hne
  let M := (orthantCutRows A p).submatrix sel id
  let r : κ → ℚ := fun j => (sel j).elim b (fun _ => 0)
  have hC : M.map (fun z : ℚ => (z : K)) = (orthantCutRows A' p).submatrix sel id :=
    Matrix.ext fun i j => by
      cases hi : sel i with
      | inl k => simp [M, orthantCutRows, hi, A']
      | inr k => by_cases hj : j = k <;> cases hp : p k <;> simp [M, orthantCutRows, hi, hj, hp]
  have hM (i j : κ) : (M i j).num.natAbs ≤ B ∧ (M i j).den ≤ B := by
    cases hi : sel i with
    | inl k => simpa [M, orthantCutRows, hi] using hA k j
    | inr k =>
      by_cases hj : j = k <;> cases hp : p k <;> simpa [M, orthantCutRows, hi, hj, hp] using hB
  have hr (i : κ) : (r i).num.natAbs ≤ B ∧ (r i).den ≤ B := by
    cases hi : sel i with
    | inl k => simpa [r, hi] using hb k
    | inr k => simpa [r, hi] using hB
  have hMx : (M.map (fun z : ℚ => (z : K))) *ᵥ x = fun j => (r j : K) := funext fun i => by
    rw [hC]
    change (orthantCutRows A' p *ᵥ x) (sel i) = (r i : K)
    rw [ht i]
    cases hi : sel i <;> simp [r, hi]
  obtain ⟨q, hq⟩ := exists_small_rat_of_tight_system M r hM hr
    (fun hz => hdet (by rw [← hC, ← Rat.cast_det, hz, Rat.cast_zero])) x hMx
  refine ⟨q, fun i => ?_, fun j => (hq j).2⟩
  exact_mod_cast (show ((A *ᵥ q) i : K) ≤ (b i : K) by
    simpa only [A', Matrix.mulVec, dotProduct, Matrix.map_apply, Rat.cast_sum, Rat.cast_mul,
      fun j => (hq j).1] using hx i)

/-- Append coordinate-pinning inequalities `y (anchor j) ≤ x j` and `-y (anchor j) ≤ -x j`. -/
@[expose] def fiberRows {ι σ κ K : Type*} [Field K] [DecidableEq κ]
    (A : Matrix ι κ K) (anchor : σ → κ) : Matrix (ι ⊕ (σ × Bool)) κ K :=
  Matrix.of fun t i => t.elim (fun u => A u i) (fun jb =>
    if i = anchor jb.1 then if jb.2 then 1 else -1 else 0)

/-- Right-hand side for `fiberRows A anchor`. -/
@[expose] def fiberRhs {ι σ K : Type*} [Neg K] (b : ι → K) (x : σ → K) :
    (ι ⊕ (σ × Bool)) → K :=
  Sum.elim b (fun jb => if jb.2 then x jb.1 else -x jb.1)

@[simp, scoped grind =]
theorem fiberRows_mulVec_inr {ι σ κ K : Type*} [Field K] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ K) (anchor : σ → κ) (y : κ → K) (j : σ) (s : Bool) :
    (fiberRows A anchor *ᵥ y) (.inr (j, s)) = if s then y (anchor j) else -y (anchor j) := by
  cases s <;> simp [fiberRows, Matrix.mulVec, dotProduct, ite_mul]

/-- `fiberRows A anchor *ᵥ y ≤ fiberRhs b x` iff `A *ᵥ y ≤ b` and `∀ j, y (anchor j) = x j`. -/
theorem fiberRows_mulVec_le_iff {ι σ κ K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ K) (b : ι → K) (anchor : σ → κ) (x : σ → K) (y : κ → K) :
    fiberRows A anchor *ᵥ y ≤ fiberRhs b x ↔ A *ᵥ y ≤ b ∧ ∀ j, y (anchor j) = x j :=
  ⟨fun h => ⟨fun u => h (.inl u), fun j => le_antisymm
      (by simpa [fiberRhs] using h (.inr (j, true)))
      (by simpa [fiberRhs] using h (.inr (j, false)))⟩,
   fun ⟨h, hy⟩ => Sum.rec h fun ⟨j, s⟩ => by
     simp only [fiberRows_mulVec_inr, fiberRhs, Sum.elim_inr, hy, le_refl]⟩

/-- Parameter matrix `G` writing `fiberRows A anchor *ᵥ y ≤ fiberConstant b - G *ᵥ x`. -/
@[expose] def fiberParameter {ι σ K : Type*} [Ring K] [DecidableEq σ] :
    Matrix (ι ⊕ (σ × Bool)) σ K :=
  Matrix.of fun t j => t.elim (fun _ => 0) (fun js =>
    if j = js.1 then if js.2 then -1 else 1 else 0)

/-- Zero-extended constant vector for `fiberParameter`. -/
@[expose] def fiberConstant {ι σ K : Type*} [Zero K] (b : ι → K) : (ι ⊕ (σ × Bool)) → K :=
  Sum.elim b (fun _ => 0)

private theorem fiberRows_cast {ι σ κ K : Type*} [Field K] [DecidableEq κ]
    (A : Matrix ι κ ℚ) (anchor : σ → κ) :
    (fiberRows A anchor).map (Rat.cast : ℚ → K) =
      fiberRows (A.map (Rat.cast : ℚ → K)) anchor := by
  ext (r | ⟨j, s⟩) i
  · rfl
  · cases s <;> by_cases h : i = anchor j <;> simp [Matrix.map, fiberRows, h]

private theorem fiberRhs_cast {ι σ K : Type*} [Field K]
    (b : ι → ℚ) (x : σ → ℚ) (r : ι ⊕ (σ × Bool)) :
    ((fiberRhs b x r : ℚ) : K) = fiberRhs (fun i => (b i : K)) (fun j => (x j : K)) r := by
  rcases r with r | ⟨j, s⟩
  · rfl
  · cases s <;> simp [fiberRhs]

private theorem fiberRows_height {ι σ κ : Type*} [DecidableEq κ]
    (A : Matrix ι κ ℚ) (anchor : σ → κ) {H : ℕ} (hH : 0 < H)
    (hA : ∀ i j, (A i j).num.natAbs ≤ H ∧ (A i j).den ≤ H) (t : ι ⊕ (σ × Bool)) (i : κ) :
    (fiberRows A anchor t i).num.natAbs ≤ H ∧ (fiberRows A anchor t i).den ≤ H := by
  rcases t with r | ⟨j, s⟩
  · exact hA r i
  · cases s <;> by_cases h : i = anchor j <;> simp [fiberRows, h] <;> omega

private theorem fiberRhs_height {ι σ : Type*} (b : ι → ℚ) (x : σ → ℚ) {H : ℕ}
    (hb : ∀ i, (b i).num.natAbs ≤ H ∧ (b i).den ≤ H)
    (hx : ∀ j, (x j).num.natAbs ≤ H ∧ (x j).den ≤ H) (t : ι ⊕ (σ × Bool)) :
    (fiberRhs b x t).num.natAbs ≤ H ∧ (fiberRhs b x t).den ≤ H := by
  rcases t with r | ⟨j, s⟩
  · exact hb r
  · cases s <;> simpa [fiberRhs] using hx j

private theorem fiberConstant_sub_mulVec {ι σ K : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    (b : ι → K) (x : σ → K) : fiberConstant b - fiberParameter *ᵥ x = fiberRhs b x := by
  funext r
  rcases r with r | ⟨j, s⟩
  · simp [fiberConstant, fiberRhs, fiberParameter, Matrix.mulVec, dotProduct]
  · cases s <;> simp [fiberConstant, fiberRhs, fiberParameter, Matrix.mulVec, dotProduct, ite_mul]

private theorem fiberParameter_cast_real {ι σ : Type*} [DecidableEq σ] :
    (fiberParameter (ι := ι) (σ := σ) (K := ℚ)).map (Rat.cast : ℚ → ℝ) = fiberParameter := by
  ext (r | ⟨j, s⟩) i
  · simp [fiberParameter, Matrix.map]
  · cases s <;> by_cases h : i = j <;> simp [Matrix.map, fiberParameter, h]

private theorem fiberParameter_height {ι σ : Type*} [DecidableEq σ]
    (r : ι ⊕ (σ × Bool)) (i : σ) :
    (fiberParameter (K := ℚ) r i).num.natAbs ≤ 1 ∧ (fiberParameter (K := ℚ) r i).den ≤ 1 := by
  rcases r with r | ⟨j, s⟩
  · simp [fiberParameter]
  · cases s <;> by_cases h : i = j <;> simp [fiberParameter, h]

/-- Small rational feasible witness extending fixed rational coordinates `idx ↦ g`. -/
theorem exists_small_rat_feasible_with_fixed {K ι κ σ : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] [Finite ι] [Fintype κ] [Finite σ]
    (A : Matrix ι κ ℚ) (b : ι → ℚ) (idx : σ → κ) (g : σ → ℚ)
    {B : ℕ} (hB : 1 ≤ B)
    (hA : ∀ i j, (A i j).num.natAbs ≤ B ∧ (A i j).den ≤ B)
    (hb : ∀ i, (b i).num.natAbs ≤ B ∧ (b i).den ≤ B)
    (hg : ∀ i, (g i).num.natAbs ≤ B ∧ (g i).den ≤ B)
    (hne : ∃ x : κ → K, (A.map (fun z : ℚ => (z : K))) *ᵥ x ≤ (fun i => (b i : K)) ∧
      ∀ i, x (idx i) = (g i : K)) :
    ∃ q : κ → ℚ, A *ᵥ q ≤ b ∧ (∀ i, q (idx i) = g i) ∧ ∀ j,
      (q j).num.natAbs ≤ (Fintype.card κ).factorial *
        (B ^ (Fintype.card κ + 2)) ^ Fintype.card κ ∧
      (q j).den ≤ (Fintype.card κ).factorial *
        (B ^ (Fintype.card κ + 2)) ^ Fintype.card κ := by
  classical
  obtain ⟨x, hx, hfixed⟩ := hne
  obtain ⟨q, hq, hheight⟩ := exists_small_rat_feasible (fiberRows A idx) (fiberRhs b g) hB
    (fiberRows_height A idx hB hA) (fiberRhs_height b g hb hg)
    ⟨x, by
      rw [fiberRows_cast, funext (fiberRhs_cast b g)]
      exact (fiberRows_mulVec_le_iff ..).mpr ⟨hx, hfixed⟩⟩
  obtain ⟨hineq, hpins⟩ := (fiberRows_mulVec_le_iff A b idx g q).mp hq
  exact ⟨q, hineq, hpins, hheight⟩

/-- Preserving bounded integer halfspaces on the anchored generator coordinates preserves
nonemptiness of the fiber `{y | A *ᵥ y ≤ b ∧ ∀ j, y (anchor j) = x' j}`. -/
theorem preserves_generator_fiber {ι κ σ : Type*} [Finite ι] [Fintype κ] [Fintype σ]
    (A : Matrix ι κ ℚ) (b : ι → ℚ) (anchor : σ → κ) {B : ℕ} (hB : 1 ≤ B)
    (hA : ∀ i j, (A i j).num.natAbs ≤ B ∧ (A i j).den ≤ B)
    (hb : ∀ i, (b i).num.natAbs ≤ B ∧ (b i).den ≤ B)
    {x x' : σ → ℝ} (hx : ∃ y, A.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤ (fun i => (b i : ℝ)) ∧
      ∀ j, y (anchor j) = x j)
    (tests : ∀ (a : σ → ℤ) (c : ℤ), (∀ j, (a j).natAbs ≤
        projectionCoefficientBound (Fintype.card κ)
          (clearedProjectionRowBound (Fintype.card σ) (Fintype.card κ) B)) →
      c.natAbs ≤ projectionCoefficientBound (Fintype.card κ)
        (clearedProjectionRowBound (Fintype.card σ) (Fintype.card κ) B) →
      (∑ j, (a j : ℝ) * x j) ≤ c → (∑ j, (a j : ℝ) * x' j) ≤ c) :
    ∃ y, A.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤ (fun i => (b i : ℝ)) ∧ ∀ j, y (anchor j) = x' j := by
  classical
  have htransfer (u : σ → ℝ) (y : κ → ℝ) :
      (fiberRows A anchor).map (Rat.cast : ℚ → ℝ) *ᵥ y ≤
        (fun i => ((fiberConstant (σ := σ) b i : ℚ) : ℝ)) -
          (fiberParameter (ι := ι) (σ := σ) (K := ℚ)).map (Rat.cast : ℚ → ℝ) *ᵥ u ↔
        A.map (Rat.cast : ℚ → ℝ) *ᵥ y ≤ (fun i => (b i : ℝ)) ∧ ∀ j, y (anchor j) = u j := by
    rw [fiberRows_cast, fiberParameter_cast_real,
      show (fun i => ((fiberConstant (σ := σ) b i : ℚ) : ℝ)) =
        fiberConstant (fun i => (b i : ℝ)) from
        funext fun i => by cases i <;> simp [fiberConstant],
      fiberConstant_sub_mulVec, fiberRows_mulVec_le_iff]
  obtain ⟨y, hy⟩ := hx
  obtain ⟨y', hy'⟩ := rational_projection_of_affine_tests
    (fiberParameter (ι := ι) (σ := σ) (K := ℚ)) (fiberRows A anchor) (fiberConstant b) (B := B)
    (fun s j => ⟨(fiberParameter_height s j).1.trans hB, (fiberParameter_height s j).2.trans hB⟩)
    (fiberRows_height A anchor hB hA)
    (Sum.rec hb fun _ => by simpa [fiberConstant] using hB)
    ⟨y, (htransfer x y).mpr hy⟩ tests
  exact ⟨y', (htransfer x' y').mp hy'⟩

end SmallRationalWitnesses

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
