/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Farkas
public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.CharZero
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polyhedron Vertex Heights, Cramer Bounds, and Bounded Projection Cuts

This module formalizes the rational polyhedron vertex-height and Fourier–Motzkin projection
bounds underlying Section 3 of [OpenAI2026StronglyPolynomialLP], unified directly onto
`Matrix.not_exists_mulVec_le_iff` (`CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas`) and
`convex_sparse_min` (`CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.Farkas`).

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
      calc
        ∏ i, |A (σ i) i| ≤ ∏ _i : ι, (B : ℤ) := by
          apply Finset.prod_le_prod₀
          · intro i _; exact abs_nonneg _
          · intro i _; simpa only [← Int.natCast_natAbs] using (Int.ofNat_le.mpr (hA (σ i) i))
        _ = _ := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simpa [h] using hprod
  have hdet : |A.det| ≤ ((Fintype.card ι).factorial : ℤ) * (B : ℤ) ^ Fintype.card ι := by
    rw [Matrix.det_apply]
    exact (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum fun σ _ => term σ).trans_eq (by simp [Fintype.card_perm])
  exact_mod_cast (show (A.det.natAbs : ℤ) ≤ _ from (Int.natCast_natAbs _).symm ▸ hdet)

/-- Cramer's coordinate formula for an integer matrix solved over any characteristic-zero field. -/
theorem cramer_coordinate {K : Type*} [Field K] [CharZero K] (A : Matrix ι ι ℤ)
    (b : ι → ℤ) (x : ι → K) (hdet : A.det ≠ 0)
    (hx : (A.map (fun z : ℤ => (z : K))) *ᵥ x = fun i => (b i : K)) (i : ι) :
    x i = (((A.updateCol i b).det : ℤ) : K) / (A.det : K) := by
  let M := A.map (fun z : ℤ => (z : K))
  have h : M.cramer (fun i => (b i : K)) = M.det • x := by
    rw [← hx, Matrix.cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, Matrix.adjugate_mul,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hi := congrFun h i
  rw [Matrix.cramer_apply] at hi
  change (M.updateCol i (fun j => (b j : K))).det = M.det * x i at hi
  have hn : ((A.updateCol i b).det : K) = (M.updateCol i (fun j => (b j : K))).det := by
    rw [Int.cast_det, Matrix.map_updateCol]; rfl
  apply (eq_div_iff (Int.cast_ne_zero.mpr hdet)).2
  rw [hn, hi, Int.cast_det, mul_comm]

/-- Reducing an integer quotient `n / d` weakly decreases both numerator and denominator. -/
theorem reduced_fraction_height (n d : ℤ) (hd : d ≠ 0) :
    let q : ℚ := (n : ℚ) / (d : ℚ)
    q.num.natAbs ≤ n.natAbs ∧ q.den ≤ d.natAbs := by
  rw [← Rat.divInt_eq_div]
  constructor
  · obtain rfl | hn := eq_or_ne n 0
    · simp
    · exact Nat.le_of_dvd (Int.natAbs_pos.mpr hn) (Int.natAbs_dvd_natAbs.mpr (Rat.num_dvd n hd))
  · apply Nat.le_of_dvd (Int.natAbs_pos.mpr hd)
    simpa only [Int.natAbs_natCast] using (Int.natAbs_dvd_natAbs.mpr (Rat.den_dvd n d))

/-- Reduced coordinate heights of the unique rational solution to a nonsingular integer system. -/
theorem cramer_reduced_height (A : Matrix ι ι ℤ) (b : ι → ℤ) {B : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B)
    (hdet : A.det ≠ 0) (x : ι → ℚ)
    (hx : (A.map (fun z : ℤ => (z : ℚ))) *ᵥ x = fun i => (b i : ℚ)) (i : ι) :
    (x i).num.natAbs ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι ∧
    (x i).den ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  rw [cramer_coordinate A b x hdet hx i]
  have hu : ∀ j k, ((A.updateCol i b) j k).natAbs ≤ B := by
    intro j k
    by_cases hk : k = i
    · subst k; simpa using hb j
    · simpa [Matrix.updateCol_ne hk] using hA j k
  exact ⟨(reduced_fraction_height _ _ hdet).1.trans (det_natAbs_le_factorial_mul_pow _ hu),
    (reduced_fraction_height _ _ hdet).2.trans (det_natAbs_le_factorial_mul_pow _ hA)⟩

/-- Clear all denominators in a rational vector of bounded height simultaneously. -/
theorem clear_bounded_row {ι : Type*} [Fintype ι] (v : ι → ℚ) {B : ℕ}
    (hn : ∀ i, (v i).num.natAbs ≤ B) (hd : ∀ i, (v i).den ≤ B) :
    ∃ (D : ℕ) (a : ι → ℤ), 0 < D ∧ D ≤ B ^ Fintype.card ι ∧
      ∀ i, (a i : ℚ) = (D : ℚ) * v i ∧ (a i).natAbs ≤ B ^ (Fintype.card ι + 1) := by
  classical
  let den := fun i => (v i).den
  let D := ∏ i, den i
  let e := fun i : ι => ∏ j ∈ Finset.univ.erase i, den j
  have he (i : ι) : e i * den i = D := Finset.prod_erase_mul _ _ (Finset.mem_univ i)
  have hD : D ≤ B ^ Fintype.card ι := by
    calc
      D ≤ ∏ _i : ι, B := Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun i _ => hd i)
      _ = _ := by simp
  refine ⟨D, fun i => (e i : ℤ) * (v i).num,
    Finset.prod_pos (fun i _ => Rat.den_pos (v i)), hD, ?_⟩
  intro i
  constructor
  · rw [← he i, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    simp only [den, mul_assoc, Rat.den_mul_eq_num]
  · have hei : e i ≤ D := he i ▸ Nat.le_mul_of_pos_right (e i) (Rat.den_pos (v i))
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, pow_succ] using
      Nat.mul_le_mul (hei.trans hD) (hn i)

/-- A solution over a characteristic-zero field to a nonsingular bounded integer system is a
small rational vector. -/
theorem exists_rat_of_tight_integer_system {K : Type*} [Field K] [CharZero K]
    (A : Matrix ι ι ℤ) (b : ι → ℤ) {B : ℕ}
    (hA : ∀ i j, (A i j).natAbs ≤ B) (hb : ∀ i, (b i).natAbs ≤ B)
    (hdet : A.det ≠ 0) (x : ι → K)
    (hx : (A.map (fun z : ℤ => (z : K))) *ᵥ x = fun i => (b i : K)) :
    ∃ q : ι → ℚ, ∀ i, (q i : K) = x i ∧
      (q i).num.natAbs ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι ∧
      (q i).den ≤ (Fintype.card ι).factorial * B ^ Fintype.card ι := by
  refine ⟨fun i => ((A.updateCol i b).det : ℚ) / (A.det : ℚ), ?_⟩
  intro i
  refine ⟨?_, ?_, ?_⟩
  · rw [cramer_coordinate A b x hdet hx i]; simp only [Rat.cast_div, Rat.cast_intCast]
  · apply (reduced_fraction_height _ _ hdet).1.trans
    apply det_natAbs_le_factorial_mul_pow
    intro j k
    by_cases hk : k = i
    · subst k; simpa using hb j
    · simpa [Matrix.updateCol_ne hk] using hA j k
  · exact (reduced_fraction_height _ _ hdet).2.trans (det_natAbs_le_factorial_mul_pow _ hA)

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
  have hrow (i : ι) (j : Option ι) : (row i j).num.natAbs ≤ B ∧ (row i j).den ≤ B := by
    cases j with
    | none => exact hb i
    | some k => exact hA i k
  choose D a hD _ hclear using fun i =>
    clear_bounded_row (row i) (fun j => (hrow i j).1) (fun j => (hrow i j).2)
  let C : Matrix ι ι ℤ := fun i j => a i (some j)
  let d : ι → ℤ := fun i => a i none
  have hcq (i j : ι) : (C i j : ℚ) = (D i : ℚ) * A i j := (hclear i (some j)).1
  have hdq (i : ι) : (d i : ℚ) = (D i : ℚ) * b i := (hclear i none).1
  have hcast : C.map (fun z : ℤ => (z : ℚ)) = Matrix.diagonal (fun i => (D i : ℚ)) * A := by
    ext i j; rw [Matrix.diagonal_mul]; exact hcq i j
  have hCdet : C.det ≠ 0 := by
    intro hz
    have hzq : (C.det : ℚ) = 0 := by exact_mod_cast hz
    rw [Int.cast_det, hcast, Matrix.det_mul, Matrix.det_diagonal] at hzq
    exact (mul_ne_zero (Finset.prod_ne_zero_iff.mpr
      (fun i _ => by exact_mod_cast (hD i).ne')) hdet) hzq
  have hcK (i j : ι) : (C i j : K) = (D i : K) * (A i j : K) := by
    simpa only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] using
      congrArg (fun r : ℚ => (r : K)) (hcq i j)
  have hdK (i : ι) : (d i : K) = (D i : K) * (b i : K) := by
    simpa only [Rat.cast_mul, Rat.cast_intCast, Rat.cast_natCast] using
      congrArg (fun r : ℚ => (r : K)) (hdq i)
  have hxC : (C.map (fun z : ℤ => (z : K))) *ᵥ x = (fun i => (d i : K)) := by
    ext i
    have hxi := congrFun hx i
    change (∑ j, (A i j : K) * x j) = (b i : K) at hxi
    change (∑ j, (C i j : K) * x j) = (d i : K)
    simp_rw [hcK, mul_assoc]
    rw [← Finset.mul_sum, hxi, hdK]
  apply exists_rat_of_tight_integer_system C d _ _ hCdet x hxC
  · intro i j; simpa only [Fintype.card_option, Nat.add_assoc] using (hclear i (some j)).2
  · intro i; simpa only [Fintype.card_option, Nat.add_assoc] using (hclear i none).2

/-- Binary logarithm bound for Cramer heights of cleared rational rows. -/
theorem log2_le_of_cramer_height {h n B : ℕ}
    (hh : h ≤ n.factorial * (B ^ (n + 2)) ^ n) :
    h.log2 ≤ n * n + (B.log2 + 1) * (n + 2) * n := by
  have hf : n.factorial ≤ 2 ^ (n * n) := by
    rw [pow_mul]
    exact n.factorial_le_pow.trans (Nat.pow_le_pow_left n.lt_two_pow_self.le n)
  have hp : h ≤ 2 ^ (n * n + (B.log2 + 1) * (n + 2) * n) := calc
    h ≤ n.factorial * (B ^ (n + 2)) ^ n := hh
    _ ≤ 2 ^ (n * n) * ((2 ^ (B.log2 + 1)) ^ (n + 2)) ^ n :=
      Nat.mul_le_mul hf (Nat.pow_le_pow_left (Nat.pow_le_pow_left B.lt_log2_self.le _) _)
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_assoc]
  obtain rfl | hz := eq_or_ne h 0
  · simp
  · exact Nat.le_of_lt_succ ((Nat.log2_lt hz).mpr (hp.trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))))

end CramerHeights

section ProjectionObstructions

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
  have hw0 : ∃ i, 0 < w i := by
    by_contra! h
    have hwz : w = 0 := funext fun i => le_antisymm (h i) (hw i)
    simp [hwz] at hr
  obtain ⟨i, hi⟩ := hw0
  have hsum : 0 < ∑ i, w i := sum_pos' (fun j _ => hw j) ⟨i, mem_univ i, hi⟩
  refine ⟨(∑ i, w i)⁻¹ • w, fun j => mul_nonneg (inv_nonneg.mpr hsum.le) (hw j), ?_, ?_, ?_⟩
  · rw [mulVec_smul, hH, smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, inv_mul_cancel₀ hsum.ne']
  · rw [smul_dotProduct, smul_eq_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hsum) hr

/-- Gram matrix `Mᵀ * M` of a real matrix with linearly independent columns is nonsingular. -/
theorem det_gram_ne_zero_of_independent {ι ν : Type*} [Fintype ι] [Fintype ν] [DecidableEq ν]
    {M : Matrix ι ν ℝ} (hM : LinearIndependent ℝ M.col) : (Mᵀ * M).det ≠ 0 := by
  apply nonsingular_iff_det_ne_zero.mp
  apply Nonsingular.of_linearIndependent_col
  apply mulVec_injective_iff.mp
  change Function.Injective (Mᵀ * M).mulVecLin
  rw [← LinearMap.ker_eq_bot, ker_mulVecLin_transpose_mul_self, LinearMap.ker_eq_bot]
  exact mulVec_injective_iff.mpr hM

private theorem integer_gram_equations {ι ν : Type*} [Fintype ι] [Fintype ν]
    (A : Matrix ι ν ℤ) (b : ι → ℤ) (z : ν → ℝ)
    (hz : (A.map (Int.cast : ℤ → ℝ)) *ᵥ z = (fun j => (b j : ℝ))) :
    ((Aᵀ * A).map (Int.cast : ℤ → ℝ)) *ᵥ z = (fun j => ((Aᵀ *ᵥ b) j : ℝ)) := by
  have h := congrArg ((A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ ·) hz
  have hg : (Aᵀ * A).map (Int.cast : ℤ → ℝ) =
      (A.map (Int.cast : ℤ → ℝ))ᵀ * (A.map (Int.cast : ℤ → ℝ)) := by
    ext i j; simp [Matrix.mul_apply]
  have hb : (fun j => ((Aᵀ *ᵥ b) j : ℝ)) =
      (A.map (Int.cast : ℤ → ℝ))ᵀ *ᵥ (fun j => (b j : ℝ)) := by
    ext j; simp [Matrix.mulVec, dotProduct]
  rwa [hg, hb, ← mulVec_mulVec]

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
      (A.map (Int.cast : ℤ → ℝ))ᵀ * A.map (Int.cast : ℤ → ℝ) := by
    ext i j; simp [G, Matrix.mul_apply]
  have hdet : G.det ≠ 0 := by
    intro hf
    apply det_gram_ne_zero_of_independent hcol
    rw [← hG, ← Int.cast_det, hf, Int.cast_zero]
  have hbd (f g : ι → ℤ) (hf : ∀ j, (f j).natAbs ≤ B) (hg : ∀ j, (g j).natAbs ≤ B) :
      (∑ j, f j * g j).natAbs ≤ Fintype.card ι * B ^ 2 := by
    suffices h : |∑ j, f j * g j| ≤ ((Fintype.card ι : ℕ) : ℤ) * (B : ℤ) ^ 2 by
      exact_mod_cast (show ((∑ j, f j * g j).natAbs : ℤ) ≤ _ from
        (Int.natCast_natAbs _).symm ▸ h)
    calc
      _ ≤ ∑ j, |f j * g j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j : ι, (B : ℤ) ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul, pow_two, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
        exact_mod_cast Nat.mul_le_mul (hf j) (hg j)
      _ = _ := by simp
  have hgB (i j : ν) : (G i j).natAbs ≤ Fintype.card ι * B ^ 2 :=
    hbd (fun k => A k i) (fun k => A k j) (fun k => hA k i) (fun k => hA k j)
  have hcB (j : ν) : (c j).natAbs ≤ Fintype.card ι * B ^ 2 :=
    hbd (fun k => A k j) b (fun k => hA k j) hb
  have hD := det_natAbs_le_factorial_mul_pow G hgB
  have hN (i : ν) := det_natAbs_le_factorial_mul_pow (G.updateCol i c)
    (B := Fintype.card ι * B ^ 2) (fun j k => by
      by_cases h : k = i
      · subst k; simpa using hcB j
      · simpa [Matrix.updateCol_ne h] using hgB j k)
  refine ⟨G.det * G.det, fun i => G.det * (G.updateCol i c).det,
    mul_self_pos.mpr hdet, ?_, ?_, ?_⟩
  · simpa [Int.natAbs_mul, pow_two] using Nat.mul_le_mul hD hD
  · intro i
    simpa [Int.natAbs_mul, pow_two] using Nat.mul_le_mul hD (hN i)
  · intro i
    have h := cramer_coordinate G c z hdet (integer_gram_equations A b z hz) i
    have he := (eq_div_iff (Int.cast_ne_zero.mpr hdet)).mp h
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
  obtain ⟨t, z, hind, hz, hzs, hzm, hzr⟩ := convex_sparse_min (fun i => H' i) r v hv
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
    | none => change ((1 : ℤ) : ℝ) = 1; exact Int.cast_one
    | some _ => rfl
  have hsum (j : Fin d) : (∑ i ∈ t, z i * H' i j) = 0 := by
    have h := congrFun hzs j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    exact h.trans (by simpa [Matrix.mulVec, dotProduct, mul_comm] using congrFun hvH j)
  have hx : (A.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i : t => z i) = (fun j => (b j : ℝ)) := by
    funext j
    cases j with
    | none => simpa [A, b, Matrix.mulVec, dotProduct, ← t.sum_coe_sort] using hzm.trans hvm
    | some j => simpa [A, b, H', Matrix.mulVec, dotProduct, ← t.sum_coe_sort, mul_comm] using hsum j
  obtain ⟨q, p, hq, _, hp, hpz⟩ := exists_bounded_scaled_integer_solution A b
    (fun i : t => z i) hAcol hx (B := max 1 B)
    (fun j i => by
      cases j with
      | none => simp [A]
      | some j => simpa [A] using (hH i j).trans (le_max_right 1 B))
    (fun j => by cases j <;> simp [b])
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  refine ⟨t, p, hcard, ?_, ?_, ?_⟩
  · intro i
    constructor
    · exact_mod_cast (show (0 : ℝ) ≤ (p i : ℝ) from
        (hpz i).symm ▸ mul_nonneg hqR.le (hz i i.property))
    · apply (hp i).trans
      simp only [Fintype.card_coe, Fintype.card_option, Fintype.card_fin,
        projectionMultiplierBound]
      gcongr
  · intro j
    suffices h : (∑ i : t, (p i : ℝ) * (H i j : ℝ)) = 0 by exact_mod_cast h
    simp only [hpz, mul_assoc, ← Finset.mul_sum]
    have h : (∑ i : t, z i * (H i j : ℝ)) = 0 := by simpa [H', ← t.sum_coe_sort] using hsum j
    rw [h, mul_zero]
  · simp only [hpz, mul_assoc, ← Finset.mul_sum]
    apply mul_neg_of_pos_of_neg hqR
    have h : ∑ i ∈ t, z i * r i < 0 := hzr.trans_lt hvr
    simpa only [← t.sum_coe_sort] using h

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
  have hm : max 1 B ≤ 2 ^ L := max_le (Nat.one_le_pow _ _ (by decide)) hB
  have hf : n.factorial ≤ 2 ^ (n * n) := by
    rw [pow_mul]
    exact n.factorial_le_pow.trans (Nat.pow_le_pow_left hn n)
  have hinner : n * (max 1 B) ^ 2 ≤ 2 ^ (n + 2 * L) := calc
    _ ≤ 2 ^ n * (2 ^ L) ^ 2 := Nat.mul_le_mul hn (Nat.pow_le_pow_left hm 2)
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mul_comm L 2]
  have hT : n.factorial * (n * (max 1 B) ^ 2) ^ n ≤ 2 ^ (n ^ 2 + (n + 2 * L) * n) := calc
    _ ≤ 2 ^ (n * n) * (2 ^ (n + 2 * L)) ^ n := Nat.mul_le_mul hf (Nat.pow_le_pow_left hinner n)
    _ = _ := by rw [← pow_mul, ← pow_add, pow_two]
  change n * ((n.factorial * (n * max 1 B ^ 2) ^ n) ^ 2 * B) ≤ _
  calc
    _ ≤ 2 ^ n * ((2 ^ (n ^ 2 + (n + 2 * L) * n)) ^ 2 * 2 ^ L) :=
      Nat.mul_le_mul hn (Nat.mul_le_mul (Nat.pow_le_pow_left hT 2) hB)
    _ = 2 ^ (n + 2 * (n ^ 2 + (n + 2 * L) * n) + L) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      omega

private theorem weighted_height {σ : Type*} [Fintype σ] (p a : σ → ℤ) {P B : ℕ}
    (hp : ∀ i, (p i).natAbs ≤ P) (ha : ∀ i, (a i).natAbs ≤ B) :
    (∑ i, p i * a i).natAbs ≤ Fintype.card σ * (P * B) := by
  suffices h : |∑ i, p i * a i| ≤ ((Fintype.card σ : ℕ) : ℤ) * ((P : ℤ) * (B : ℤ)) by
    exact_mod_cast (show ((∑ i, p i * a i).natAbs : ℤ) ≤ _ from (Int.natCast_natAbs _).symm ▸ h)
  calc
    _ ≤ ∑ i, |p i * a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : σ, (P : ℤ) * (B : ℤ) := by
      apply sum_le_sum
      intro i _
      rw [abs_mul, ← Int.natCast_natAbs, ← Int.natCast_natAbs]
      exact_mod_cast Nat.mul_le_mul (hp i) (ha i)
    _ = _ := by simp

private theorem projected_cut_valid (G : Matrix ι κ ℤ) (H : Matrix ι (Fin d) ℤ)
    (c : ι → ℤ) (t : Finset ι) (p : t → ℤ) (hp : ∀ i, 0 ≤ p i)
    (hz : ∀ j, ∑ i : t, p i * H i j = 0) (x : κ → ℝ) (y : Fin d → ℝ)
    (hxy : H.map (Int.cast : ℤ → ℝ) *ᵥ y ≤
      (fun i => (c i : ℝ)) - G.map (Int.cast : ℤ → ℝ) *ᵥ x) :
    0 ≤ ∑ i : t, (p i : ℝ) * (c i - (G.map (Int.cast : ℤ → ℝ) *ᵥ x) i) := by
  let Ht : Matrix t (Fin d) ℝ := of fun i j => (H i j : ℝ)
  have hz' : Htᵀ *ᵥ (fun i : t => (p i : ℝ)) = 0 := by
    funext j
    have hj : ∑ i : t, (p i : ℝ) * (H i j : ℝ) = 0 := by exact_mod_cast hz j
    simpa [Ht, Matrix.mulVec, dotProduct, mul_comm] using hj
  exact projected_inequality_of_witness Ht _ y (fun i => hxy i)
    (fun i : t => (p i : ℝ)) (fun i => by change (0 : ℝ) ≤ (p i : ℝ); exact_mod_cast hp i) hz'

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
      (∑ i : t, p i * f i).natAbs ≤ projectionCoefficientBound d B := by
    apply (weighted_height p f (fun i => (hp i).2) hf).trans
    simpa [projectionCoefficientBound] using
      Nat.mul_le_mul_right (projectionMultiplierBound d B * B) ht
  refine ⟨fun j => ∑ i : t, p i * G i j, ∑ i : t, p i * c i,
    fun j => bound _ (fun i => hG i j), bound _ (fun i => hc i), ?_, ?_⟩
  · intro u v hv
    exact sub_nonneg.mp <| (weighted_affine_residual G c t p u) ▸
      projected_cut_valid G H c t p (fun i => (hp i).1) hz u v hv
  · change (∑ i : t, (p i : ℝ) * ((c i : ℝ) - (G.map (Int.cast : ℤ → ℝ) *ᵥ x) i)) < 0 at hneg
    exact sub_neg.mp <| (weighted_affine_residual G c t p x) ▸ hneg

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
  let n := d + 1
  let u := L * (k + d + 2)
  let C := clearedProjectionRowBound k d B
  have hC : C ≤ 2 ^ u :=
    (Nat.pow_le_pow_left hB (k + d + 2)).trans_eq (pow_mul 2 L (k + d + 2)).symm
  have hn : n ≤ 2 ^ n := n.lt_two_pow_self.le
  have hf : n.factorial ≤ 2 ^ (n * n) :=
    n.factorial_le_pow.trans <| (Nat.pow_le_pow_left hn n).trans_eq (pow_mul 2 n n).symm
  have hc : max 1 C ≤ 2 ^ u := max_le Nat.one_le_two_pow hC
  have hbase : n * max 1 C ^ 2 ≤ 2 ^ (n + u * 2) := by
    rw [pow_add 2 n (u * 2), pow_mul 2 u 2]
    exact Nat.mul_le_mul hn (Nat.pow_le_pow_left hc 2)
  have hmult : n.factorial * (n * max 1 C ^ 2) ^ n ≤ 2 ^ (n * n + (n + u * 2) * n) := by
    rw [pow_add 2 (n * n) ((n + u * 2) * n), pow_mul 2 (n + u * 2) n]
    exact Nat.mul_le_mul hf (Nat.pow_le_pow_left hbase n)
  change n * ((n.factorial * (n * max 1 C ^ 2) ^ n) ^ 2 * C) ≤
    2 ^ (n + ((n * n + (n + u * 2) * n) * 2 + u))
  rw [pow_add 2 n _, pow_add 2 ((n * n + (n + u * 2) * n) * 2) u,
    pow_mul 2 (n * n + (n + u * 2) * n) 2]
  exact Nat.mul_le_mul hn (Nat.mul_le_mul (Nat.pow_le_pow_left hmult 2) hC)

private theorem sum_scaled_coefficients {j : Type*} [Fintype j] (q : j → ℚ) (a : j → ℤ)
    (D : ℕ) (h : ∀ i, (a i : ℚ) = (D : ℚ) * q i) (v : j → ℝ) :
    (∑ i, (a i : ℝ) * v i) = (D : ℝ) * ∑ i, (q i : ℝ) * v i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (a i : ℝ) = (D : ℝ) * (q i : ℝ) := by exact_mod_cast h i
  rw [hi, mul_assoc]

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
      (row i j).num.natAbs ≤ B ∧ (row i j).den ≤ B := by
    obtain _ | j := j
    · exact hc i
    · cases j with
      | inl j => exact hG i j
      | inr j => exact hH i j
  choose D a hD _ ha using fun i =>
    clear_bounded_row (row i) (fun j => (hrow i j).1) (fun j => (hrow i j).2)
  let G' : Matrix ι κ ℤ := fun i j => a i (some (.inl j))
  let H' : Matrix ι (Fin d) ℤ := fun i j => a i (some (.inr j))
  let c' := fun i => a i none
  have bound (i : ι) (j : Option (κ ⊕ Fin d)) :
      (a i j).natAbs ≤ clearedProjectionRowBound (Fintype.card κ) d B := by
    simpa [clearedProjectionRowBound, Nat.add_assoc] using (ha i j).2
  refine ⟨G', H', c', (fun i j => bound i (some (.inl j))),
    (fun i j => bound i (some (.inr j))), (fun i => bound i none), ?_⟩
  intro x y
  change (∀ i, (∑ j, (H i j : ℝ) * y j) ≤ (c i : ℝ) - ∑ j, (G i j : ℝ) * x j) ↔
    ∀ i, (∑ j, (H' i j : ℝ) * y j) ≤ (c' i : ℝ) - ∑ j, (G' i j : ℝ) * x j
  apply forall_congr'
  intro i
  have hG' := sum_scaled_coefficients (G i) (G' i) (D i) (fun j => (ha i (some (.inl j))).1) x
  have hH' := sum_scaled_coefficients (H i) (H' i) (D i) (fun j => (ha i (some (.inr j))).1) y
  have hc' : (c' i : ℝ) = (D i : ℝ) * (c i : ℝ) := by
    exact_mod_cast (show (c' i : ℚ) = (D i : ℚ) * c i from (ha i none).1)
  rw [hG', hH', hc', ← mul_sub]
  exact (mul_le_mul_iff_right₀ (show (0 : ℝ) < D i by exact_mod_cast hD i)).symm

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
      Hf.map (Rat.cast : ℚ → ℝ) *ᵥ (v ∘ e.symm) = H.map (Rat.cast : ℚ → ℝ) *ᵥ v := by
    funext i
    exact e.symm.sum_comp (fun j => (H i j : ℝ) * v j)
  obtain ⟨G', H', c', hGI, hHI, hcI, hequiv⟩ :=
    exists_integer_projection_system G Hf c hG (fun i j => hH i (e.symm j)) hc
  refine ⟨G', H', c', hGI, hHI, hcI, fun x => ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy⟩
    exact ⟨y ∘ e.symm, (hequiv x (y ∘ e.symm)).mp ((remap y).symm ▸ hy)⟩
  · rintro ⟨z, hz⟩
    refine ⟨z ∘ e, ?_⟩
    rw [← remap (z ∘ e)]
    simpa [Function.comp_def] using (hequiv x z).mpr hz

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
  constructor
  · rintro ⟨y, hy⟩ a b _ _ h
    exact h x y hy
  · intro tests
    obtain ⟨G', H', c', hGI, hHI, hcI, hequiv⟩ :=
      integer_projection_presentation G H c hG hH hc
    apply (hequiv x).mpr
    by_contra h
    obtain ⟨a, b, ha, hb, hvalid, hcut⟩ :=
      exists_bounded_projection_cut G' H' c' hGI hHI hcI x h
    apply hcut.not_ge
    apply tests a b ha hb
    intro u v hv
    obtain ⟨z, hz⟩ := (hequiv u).mp ⟨v, hv⟩
    exact hvalid u z hz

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
  obtain ⟨i, hi⟩ := hpos
  have hs : s.Nonempty := ⟨i, by simpa [s] using hi⟩
  let ratio := fun i => (b i - A i x) / A i d
  obtain ⟨k, hk, hmin⟩ := s.exists_min_image ratio hs
  have hkpos : 0 < A k d := by simpa [s] using hk
  have hnonneg : 0 ≤ ratio k := div_nonneg (sub_nonneg.mpr (hx k)) hkpos.le
  have hhit : ratio k * A k d = b k - A k x := div_mul_cancel₀ _ hkpos.ne'
  refine ⟨x + ratio k • d, ?_, ?_, k, ?_, ?_⟩
  · intro j
    simp only [map_add, map_smul, smul_eq_mul]
    by_cases hj : 0 < A j d
    · have hle : ratio k * A j d ≤ b j - A j x :=
        (le_div_iff₀ hj).mp (hmin j (by simpa [s] using hj))
      linarith
    · exact (add_le_of_nonpos_right
        (mul_nonpos_of_nonneg_of_nonpos hnonneg (le_of_not_gt hj))).trans (hx j)
  · intro j hj
    simp [hd j hj, hj]
  · exact lt_of_le_of_ne (hx k) fun he => hkpos.ne' (hd k he)
  · simp only [map_add, map_smul, smul_eq_mul, hhit, add_sub_cancel]

/-- Every nonempty pointed finite inequality system has a feasible point whose tight rows separate
directions. -/
theorem exists_feasible_tight_rows_separate (A : ι → E →ₗ[K] K) (b : ι → K)
    (hsep : ∀ d : E, (∀ i, A i d = 0) → d = 0)
    (hne : ∃ x, ∀ i, A i x ≤ b i) :
    ∃ x, (∀ i, A i x ≤ b i) ∧
      ∀ d : E, (∀ i, A i x = b i → A i d = 0) → d = 0 := by
  classical
  have := Fintype.ofFinite ι
  let slack := fun x : E => univ.filter fun i => A i x < b i
  let p := fun n : ℕ => ∃ x, (∀ i, A i x ≤ b i) ∧ (slack x).card = n
  obtain ⟨x₀, hx₀⟩ := hne
  have hex : ∃ n, p n := ⟨_, x₀, hx₀, rfl⟩
  obtain ⟨x, hx, hcard⟩ := Nat.find_spec hex
  refine ⟨x, hx, fun d hd => ?_⟩
  by_contra hne'
  obtain ⟨j, hj⟩ : ∃ i, A i d ≠ 0 := by
    by_contra! h
    exact hne' (hsep d h)
  have hmove : ∃ y, (∀ i, A i y ≤ b i) ∧ (∀ i, A i x = b i → A i y = b i) ∧
      ∃ k, A k x < b k ∧ A k y = b k := by
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · exact moveToTightRow A b x (-d) hx (fun i hi => by simp [hd i hi]) ⟨j, by simpa using hneg⟩
    · exact moveToTightRow A b x d hx hd ⟨j, hpos⟩
  obtain ⟨y, hy, hpres, k, hk, hky⟩ := hmove
  have hlt : slack y ⊂ slack x := by
    refine Finset.ssubset_iff_exists_subset_erase.mpr ⟨k, by simpa [slack] using hk, ?_⟩
    intro i hi
    have hyi : A i y < b i := by simpa [slack] using hi
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl; exact hyi.ne hky
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, lt_of_le_of_ne (hx i) fun he => hyi.ne (hpres i he)⟩
  have hsmall := Finset.card_lt_card hlt
  rw [hcard] at hsmall
  exact (Nat.find_min hex hsmall) ⟨y, hy, rfl⟩

/-- At a pointed vertex the active normals span the full dual space. -/
theorem exists_feasible_tight_rows_span (A : ι → E →ₗ[K] K) (b : ι → K)
    (hsep : ∀ d : E, (∀ i, A i d = 0) → d = 0)
    (hne : ∃ x, ∀ i, A i x ≤ b i) :
    ∃ x, (∀ i, A i x ≤ b i) ∧
      Submodule.span K (Set.range (fun i : {i // A i x = b i} => A i)) = ⊤ := by
  obtain ⟨x, hx, hker⟩ := exists_feasible_tight_rows_separate A b hsep hne
  refine ⟨x, hx, eq_top_iff.mpr fun f _ => mem_span_of_iInf_ker_le_ker ?_⟩
  intro d hd
  have h := hker d fun i hi => ((Submodule.mem_iInf _).mp hd ⟨i, hi⟩ : A i d = 0)
  simp [h]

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
  let tight := {i // row i x = b i}
  obtain ⟨σ, pick, hp, hs, hli⟩ := exists_linearIndependent' K (fun i : tight => row i)
  let forms : σ → (κ → K) →ₗ[K] K := (fun i : tight => row i) ∘ pick
  have hfull : Submodule.span K (Set.range forms) = ⊤ := hs.trans hspan
  let : Finite σ := Finite.of_injective pick hp
  let : Fintype σ := Fintype.ofFinite σ
  let B : Module.Basis σ K ((κ → K) →ₗ[K] K) := Module.Basis.mk hli hfull.ge
  let e : κ ≃ σ := Fintype.equivOfCardEq <|
    (Module.finrank_eq_card_basis (Pi.basisFun K κ).dualBasis).symm.trans
      (Module.finrank_eq_card_basis B)
  let sel := fun j : κ => (pick (e j)).val
  refine ⟨x, hx, sel, Subtype.val_injective.comp (hp.comp e.injective), ?_,
    fun j => (pick (e j)).property⟩
  apply IsUnit.ne_zero
  apply (A.submatrix sel id).isUnit_iff_isUnit_det.mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  apply sub_eq_zero.mp
  apply hrow
  intro i
  have hz (j : σ) : forms j (u - v) = 0 := by
    rw [map_sub, sub_eq_zero]
    have h := congrFun huv (e.symm j)
    change row (sel (e.symm j)) u = row (sel (e.symm j)) v at h
    simpa [forms, sel] using h
  have hm : row i ∈ Submodule.span K (Set.range forms) := by simp [hfull]
  apply Submodule.span_induction (p := fun f _ => f (u - v) = 0) _ _ _ _ hm
  · rintro _ ⟨j, rfl⟩; exact hz j
  · simp
  · intro _ _ _ _ h₁ h₂; simp [h₁, h₂]
  · intro _ _ _ h; simp [h]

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
  let positive := fun j => decide (0 ≤ x₀ j)
  let cut := orthantCutRows A positive
  let rhs : ι ⊕ κ → K := Sum.elim b (fun _ => 0)
  have hfeas : cut *ᵥ x₀ ≤ rhs := by
    intro i
    cases i with
    | inl i => exact hx₀ i
    | inr j =>
      by_cases hj : 0 ≤ x₀ j
      · simp [cut, rhs, positive, hj]
      · simpa [cut, rhs, positive, hj] using (le_of_not_ge hj)
  have hsep (d : κ → K) (hd : cut *ᵥ d = 0) : d = 0 := by
    funext j
    have h := congrFun hd (.inr j)
    cases hj : positive j <;> simpa [cut, hj] using h
  obtain ⟨x, hx, sel, hs, hdet, ht⟩ := exists_feasible_tight_submatrix cut rhs hsep ⟨_, hfeas⟩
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
  have hC : M.map (fun z : ℚ => (z : K)) = (orthantCutRows A' p).submatrix sel id := by
    ext i j
    cases hi : sel i with
    | inl k => simp [M, orthantCutRows, hi, A']
    | inr k => by_cases hj : j = k <;> cases hp : p k <;> simp [M, orthantCutRows, hi, hj, hp]
  have hM : ∀ i j, (M i j).num.natAbs ≤ B ∧ (M i j).den ≤ B := by
    intro i j
    cases hi : sel i with
    | inl k => simpa [M, orthantCutRows, hi] using hA k j
    | inr k =>
      by_cases hj : j = k <;> cases hp : p k <;> simpa [M, orthantCutRows, hi, hj, hp] using hB
  have hr : ∀ i, (r i).num.natAbs ≤ B ∧ (r i).den ≤ B := by
    intro i
    cases hi : sel i with
    | inl k => simpa [r, hi] using hb k
    | inr k => simpa [r, hi] using hB
  have hdetQ : M.det ≠ 0 := by
    intro hz
    apply hdet
    rw [← hC, ← Rat.cast_det, hz, Rat.cast_zero]
  have hMx : (M.map (fun z : ℚ => (z : K))) *ᵥ x = fun j => (r j : K) := by
    rw [hC]
    funext i
    change (orthantCutRows A' p *ᵥ x) (sel i) = (r i : K)
    rw [ht i]
    cases hi : sel i <;> simp [r, hi]
  obtain ⟨q, hq⟩ := exists_small_rat_of_tight_system M r hM hr hdetQ x hMx
  refine ⟨q, ?_, fun j => (hq j).2⟩
  intro i
  have hqx : (fun j => (q j : K)) = x := funext fun j => (hq j).1
  have hqi : ((A *ᵥ q) i : K) ≤ (b i : K) := by
    calc
      ((A *ᵥ q) i : K) = (A' *ᵥ x) i := by
        rw [← hqx]
        change ((∑ j, A i j * q j : ℚ) : K) = ∑ j, (A i j : K) * (q j : K)
        push_cast; rfl
      _ ≤ _ := hx i
  exact_mod_cast hqi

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
    fiberRows A anchor *ᵥ y ≤ fiberRhs b x ↔ A *ᵥ y ≤ b ∧ ∀ j, y (anchor j) = x j := by
  constructor
  · intro h
    refine ⟨fun u => h (.inl u), fun j => ?_⟩
    have h₁ : y (anchor j) ≤ x j := by
      simpa [fiberRows_mulVec_inr, fiberRhs] using h (.inr (j, true))
    have h₂ : x j ≤ y (anchor j) := by
      simpa [fiberRows_mulVec_inr, fiberRhs] using h (.inr (j, false))
    exact le_antisymm h₁ h₂
  · rintro ⟨h, hy⟩ (u | ⟨j, s⟩)
    · exact h u
    · simp only [fiberRows_mulVec_inr, fiberRhs, Sum.elim_inr, hy, le_refl]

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
  ext r i
  cases r with
  | inl r => rfl
  | inr js =>
    rcases js with ⟨j, s⟩
    cases s <;> by_cases h : i = anchor j <;> simp [Matrix.map, fiberRows, h]

private theorem fiberRhs_cast {ι σ K : Type*} [Field K]
    (b : ι → ℚ) (x : σ → ℚ) (r : ι ⊕ (σ × Bool)) :
    ((fiberRhs b x r : ℚ) : K) = fiberRhs (fun i => (b i : K)) (fun j => (x j : K)) r := by
  cases r with
  | inl r => rfl
  | inr js =>
    rcases js with ⟨j, s⟩
    cases s <;> simp [fiberRhs]

private theorem fiberRows_height {ι σ κ : Type*} [DecidableEq κ]
    (A : Matrix ι κ ℚ) (anchor : σ → κ) {H : ℕ} (hH : 0 < H)
    (hA : ∀ i j, (A i j).num.natAbs ≤ H ∧ (A i j).den ≤ H) (t : ι ⊕ (σ × Bool)) (i : κ) :
    (fiberRows A anchor t i).num.natAbs ≤ H ∧ (fiberRows A anchor t i).den ≤ H := by
  cases t with
  | inl r => exact hA r i
  | inr js =>
    rcases js with ⟨j, s⟩
    cases s <;> by_cases h : i = anchor j <;> simp [fiberRows, h] <;> omega

private theorem fiberRhs_height {ι σ : Type*} (b : ι → ℚ) (x : σ → ℚ) {H : ℕ}
    (hb : ∀ i, (b i).num.natAbs ≤ H ∧ (b i).den ≤ H)
    (hx : ∀ j, (x j).num.natAbs ≤ H ∧ (x j).den ≤ H) (t : ι ⊕ (σ × Bool)) :
    (fiberRhs b x t).num.natAbs ≤ H ∧ (fiberRhs b x t).den ≤ H := by
  cases t with
  | inl r => exact hb r
  | inr js =>
    rcases js with ⟨j, s⟩
    cases s <;> simpa [fiberRhs] using hx j

private theorem fiberConstant_sub_mulVec {ι σ K : Type*} [Field K] [Fintype σ] [DecidableEq σ]
    (b : ι → K) (x : σ → K) : fiberConstant b - fiberParameter *ᵥ x = fiberRhs b x := by
  funext r
  cases r with
  | inl r => simp [fiberConstant, fiberRhs, fiberParameter, Matrix.mulVec, dotProduct]
  | inr js =>
    obtain ⟨j, s⟩ := js
    cases s <;> simp [fiberConstant, fiberRhs, fiberParameter, Matrix.mulVec, dotProduct, ite_mul]

private theorem fiberParameter_cast_real {ι σ : Type*} [DecidableEq σ] :
    (fiberParameter (ι := ι) (σ := σ) (K := ℚ)).map (Rat.cast : ℚ → ℝ) = fiberParameter := by
  ext r i
  cases r with
  | inl r => simp [fiberParameter, Matrix.map]
  | inr js =>
    obtain ⟨j, s⟩ := js
    cases s <;> by_cases h : i = j <;> simp [Matrix.map, fiberParameter, h]

private theorem fiberParameter_height {ι σ : Type*} [DecidableEq σ]
    (r : ι ⊕ (σ × Bool)) (i : σ) :
    (fiberParameter (K := ℚ) r i).num.natAbs ≤ 1 ∧ (fiberParameter (K := ℚ) r i).den ≤ 1 := by
  cases r with
  | inl r => simp [fiberParameter]
  | inr js =>
    obtain ⟨j, s⟩ := js
    cases s <;> by_cases h : i = j <;> simp [fiberParameter, h]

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
  let M := fiberRows A idx
  let r := fiberRhs b g
  obtain ⟨x, hx, hfixed⟩ := hne
  have hne' : ∃ y : κ → K, M.map (fun z : ℚ => (z : K)) *ᵥ y ≤ (fun i => (r i : K)) := by
    refine ⟨x, ?_⟩
    rw [fiberRows_cast]
    have hr : (fun i => (r i : K)) = fiberRhs (fun i => (b i : K)) (fun i => (g i : K)) :=
      funext (fiberRhs_cast b g)
    rw [hr]
    exact (fiberRows_mulVec_le_iff _ _ _ _ _).mpr ⟨hx, hfixed⟩
  obtain ⟨q, hq, hheight⟩ := exists_small_rat_feasible M r hB
    (fiberRows_height A idx hB hA) (fiberRhs_height b g hb hg) hne'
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
    have hc : (fun i => ((fiberConstant (σ := σ) b i : ℚ) : ℝ)) =
        fiberConstant (fun i => (b i : ℝ)) := by
      funext i
      cases i <;> simp [fiberConstant]
    rw [fiberRows_cast, fiberParameter_cast_real, hc, fiberConstant_sub_mulVec,
      fiberRows_mulVec_le_iff]
  obtain ⟨y, hy⟩ := hx
  obtain ⟨y', hy'⟩ := rational_projection_of_affine_tests
    (fiberParameter (ι := ι) (σ := σ) (K := ℚ)) (fiberRows A anchor)
    (fiberConstant b) (B := B)
    (fun s j => ⟨(fiberParameter_height s j).1.trans hB, (fiberParameter_height s j).2.trans hB⟩)
    (fiberRows_height A anchor hB hA)
    (fun i => by
      cases i with
      | inl t => exact hb t
      | inr js => simpa [fiberConstant] using hB)
    ⟨y, (htransfer x y).mpr hy⟩ tests
  exact ⟨y', (htransfer x' y').mp hy'⟩

end SmallRationalWitnesses

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
