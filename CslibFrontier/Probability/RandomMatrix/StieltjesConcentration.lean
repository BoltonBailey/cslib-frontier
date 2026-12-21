/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
import CslibFrontier.Foundations.Analysis.Complex.CauchyKernel
import CslibFrontier.Foundations.LinearAlgebra.Matrix.CauchyInterlacing
import CslibFrontier.Probability.BoundedDifferences
import CslibFrontier.Probability.SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cauchy-interlacing spectral stability and Stieltjes concentration for Hermitian random matrices

This module develops non-asymptotic spectral perturbation bounds and distribution-free
Stieltjes-transform, empirical-CDF, and interval eigenvalue-count concentration for
finite-dimensional Hermitian random matrices over `[RCLike 𝕜]` (real symmetric and complex
Hermitian):

1. **Empirical spectral observables and Cauchy-interlacing row/column stability**:
   Using `Cslib.ForMathlib.Matrix.IsHermitian.cauchyInterlacing_submatrix`, modifying a single row
   and column of an
   `m × m` Hermitian matrix shifts `empiricalCDF` by at most `m⁻¹`, every closed-interval
   eigenvalue count `eigCount · (Icc u v)` by at most `2`, and both the real and imaginary parts of
   `empiricalStieltjes · z` (`0 < z.im`) by at most `2 / (m * z.im)` [Tao, Section 2.4][Tao2012],
   [Anderson, Guionnet, and Zeitouni, Sections 2.3–2.4][AndersonGuionnetZeitouni2010]. We also
   record the Stieltjes exterior spectral-exclusion criterion
   `no_eigenvalue_in_interval_of_im_empiricalStieltjes_lt`.
2. **Distribution-free concentration for independent-row Hermitian matrices**:
   Parameterizing `m × m` Hermitian matrices over `[RCLike 𝕜]` by independent lower-triangular rows
   `HermitianRow 𝕜 r = (Fin r → 𝕜) × ℝ` (`hermitianOfRows`) and applying product-measure McDiarmid
   (`Cslib.Probability.hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi`) and sub-Gaussian
   variance (`ProbabilityTheory.HasSubgaussianMGF.variance_le`) yields sub-Gaussian MGF,
   `2 / (m * z.im ^ 2)` variance, and exponential tail bounds for `empiricalCDF`,
   `eigCount · (Icc a b)`, and `empiricalStieltjes` with no moment or boundedness hypotheses on the
   entry distributions.

## Main definitions

* `Cslib.Probability.RandomMatrix.eigCount`, `Cslib.Probability.RandomMatrix.empiricalCDF`,
  `Cslib.Probability.RandomMatrix.empiricalStieltjes`: empirical spectral observables.
* `Cslib.Probability.RandomMatrix.HermitianRow`, `Cslib.Probability.RandomMatrix.hermitianOfRows`:
  row-coordinate Hermitian matrices over `[RCLike 𝕜]`.

## Main results

* `Cslib.Probability.RandomMatrix.abs_empiricalCDF_sub_le_of_offRowCol_eq`,
  `Cslib.Probability.RandomMatrix.abs_eigCount_Icc_sub_le_two_of_offRowCol_eq`,
  `Cslib.Probability.RandomMatrix.abs_re_empiricalStieltjes_sub_le_of_offRowCol_eq`,
  `Cslib.Probability.RandomMatrix.abs_im_empiricalStieltjes_sub_le_of_offRowCol_eq`: single
  row/column Cauchy-interlacing stability.
* `Cslib.Probability.RandomMatrix.measure_abs_empiricalCDF_sub_mean_ge_le`,
  `Cslib.Probability.RandomMatrix.measure_abs_eigCount_Icc_sub_mean_ge_le`,
  `Cslib.Probability.RandomMatrix.measure_norm_empiricalStieltjes_sub_mean_ge_le`,
  `Cslib.Probability.RandomMatrix.variance_empiricalStieltjes_le`: distribution-free concentration
  and variance bounds for independent-row Hermitian random matrices.

## References

* [G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random
  Matrices*][AndersonGuionnetZeitouni2010], Sections 2.3–2.4
* [C. McDiarmid, *On the method of bounded differences*][McDiarmid1989], Lemma 1.2
* [T. Tao, *Topics in Random Matrix Theory*][Tao2012], Section 2.4
-/

public section

namespace Cslib.Probability.RandomMatrix

open MeasureTheory ProbabilityTheory Real Set
open Cslib.ForMathlib.Complex (ofReal_sub_ne_zero_of_im_pos norm_inv_ofReal_sub_le
  im_inv_ofReal_sub re_inv_ofReal_sub)
open Cslib.ForMathlib.Matrix.IsHermitian (cauchyInterlacing_submatrix weyl_abs_sub_le)
open scoped BigOperators Matrix NNReal

/-! ### Part 1: Empirical spectral observables and Cauchy-interlacing stability -/

/-- Number of points of an `m`-point real spectrum `lam : Fin m → ℝ` lying in `I ⊆ ℝ`. -/
@[expose] noncomputable def eigCount {m : ℕ} (lam : Fin m → ℝ) (I : Set ℝ) : ℕ :=
  open Classical in (Finset.univ.filter fun i : Fin m => lam i ∈ I).card

/-- Empirical cumulative distribution function `F_m(x) = m⁻¹ |{i | lam i ≤ x}|`. -/
@[expose] noncomputable def empiricalCDF {m : ℕ} (lam : Fin m → ℝ) (x : ℝ) : ℝ :=
  (eigCount lam (Iic x) : ℝ) / (m : ℝ)

/-- Empirical Stieltjes transform `s_m(z) = m⁻¹ ∑ i, (lam i - z)⁻¹` at `z ∈ ℂ`. -/
@[expose] noncomputable def empiricalStieltjes {m : ℕ} (lam : Fin m → ℝ) (z : ℂ) : ℂ :=
  ((m : ℂ)⁻¹) * ∑ i : Fin m, ((lam i : ℂ) - z)⁻¹

/-- Eigenvalues of a Hermitian `m × m` matrix indexed by `Fin m` in nonincreasing order. -/
private noncomputable def descEigenvalues {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (k : Fin m) : ℝ :=
  hA.eigenvalues₀ (finCongr (Fintype.card_fin m).symm k)

private theorem sum_eigenvalues_eq_sum_descEigenvalues {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {M : Type*} [AddCommMonoid M] {A : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian)
    (φ : ℝ → M) :
    ∑ i : Fin m, φ (hA.eigenvalues i) = ∑ i : Fin m, φ (descEigenvalues hA i) := by
  let e : Fin m ≃ Fin m :=
    (Fintype.equivOfCardEq (Fintype.card_fin _)).symm.trans (finCongr (Fintype.card_fin m))
  exact Fintype.sum_equiv e _ _ fun i => by
    simp [e, descEigenvalues, Matrix.IsHermitian.eigenvalues]

theorem norm_empiricalStieltjes_le {m : ℕ} (lam : Fin m → ℝ) {z : ℂ} (hz : 0 < z.im) :
    ‖empiricalStieltjes lam z‖ ≤ z.im⁻¹ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa [empiricalStieltjes] using inv_nonneg.mpr hz.le
  · rw [empiricalStieltjes, norm_mul, norm_inv, Complex.norm_natCast]
    calc (m : ℝ)⁻¹ * ‖∑ i : Fin m, ((lam i : ℂ) - z)⁻¹‖
        ≤ (m : ℝ)⁻¹ * ∑ i : Fin m, ‖((lam i : ℂ) - z)⁻¹‖ := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ (m : ℝ)⁻¹ * ∑ _ : Fin m, z.im⁻¹ := by
          gcongr
          exact norm_inv_ofReal_sub_le hz
      _ = z.im⁻¹ := by simp [hm.ne']

private theorem im_empiricalStieltjes_eq {m : ℕ} (lam : Fin m → ℝ) (z : ℂ) :
    (empiricalStieltjes lam z).im =
      (m : ℝ)⁻¹ * ∑ i : Fin m, z.im / ((lam i - z.re) ^ 2 + z.im ^ 2) := by
  rw [empiricalStieltjes, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.im_ofReal_mul,
    Complex.im_sum]
  simp only [im_inv_ofReal_sub]

private theorem re_empiricalStieltjes_eq {m : ℕ} (lam : Fin m → ℝ) (z : ℂ) :
    (empiricalStieltjes lam z).re =
      (m : ℝ)⁻¹ * ∑ i : Fin m, (lam i - z.re) / ((lam i - z.re) ^ 2 + z.im ^ 2) := by
  rw [empiricalStieltjes, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
    Complex.re_sum]
  simp only [re_inv_ofReal_sub]

/-- **Deterministic Stieltjes spectral-exclusion criterion**: if
`Im (empiricalStieltjes lam (E + i η)) < (2 * m * η)⁻¹` (`0 < η`), then no point of `lam` lies in
`[E - η, E + η]`. -/
theorem no_eigenvalue_in_interval_of_im_empiricalStieltjes_lt {m : ℕ} {lam : Fin m → ℝ}
    {E η : ℝ} (hη : 0 < η)
    (him : (empiricalStieltjes lam ((E : ℂ) + (η : ℂ) * Complex.I)).im < (2 * (m : ℝ) * η)⁻¹) :
    ∀ i : Fin m, lam i ∉ Icc (E - η) (E + η) := by
  intro i hi
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr i.pos
  rw [im_empiricalStieltjes_eq] at him
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add] at him
  have hterm : (2 * η)⁻¹ ≤ η / ((lam i - E) ^ 2 + η ^ 2) := by
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [hi.1, hi.2]
  have hsum : (2 * η)⁻¹ ≤ ∑ j : Fin m, η / ((lam j - E) ^ 2 + η ^ 2) :=
    hterm.trans (Finset.single_le_sum (f := fun j : Fin m => η / ((lam j - E) ^ 2 + η ^ 2))
      (fun _ _ => by positivity) (Finset.mem_univ i))
  have hge : (2 * (m : ℝ) * η)⁻¹ ≤ (m : ℝ)⁻¹ * ∑ j : Fin m, η / ((lam j - E) ^ 2 + η ^ 2) := by
    rw [show (2 * (m : ℝ) * η)⁻¹ = (m : ℝ)⁻¹ * (2 * η)⁻¹ by field_simp]
    gcongr
  linarith

/-- Telescoping bound for a monotone bounded function evaluated on interlacing spectra
`a (k + 1) ≤ b k ≤ a k`. -/
private theorem sum_sub_mem_Icc_of_interlace_monotone {n : ℕ} {a : Fin (n + 1) → ℝ}
    {b : Fin n → ℝ} (hint : ∀ k : Fin n, a k.succ ≤ b k ∧ b k ≤ a k.castSucc)
    {φ : ℝ → ℝ} {L U : ℝ} (hmono : Monotone φ) (hbdd : ∀ x, φ x ∈ Icc L U) :
    (∑ i : Fin (n + 1), φ (a i)) - (∑ k : Fin n, φ (b k)) ∈ Icc L U := by
  refine ⟨?_, ?_⟩
  · rw [Fin.sum_univ_castSucc, add_sub_right_comm, ← Finset.sum_sub_distrib]
    have h0 : 0 ≤ ∑ k : Fin n, (φ (a k.castSucc) - φ (b k)) :=
      Finset.sum_nonneg fun k _ => sub_nonneg.mpr (hmono (hint k).2)
    linarith [(hbdd (a (Fin.last n))).1]
  · rw [Fin.sum_univ_succ, add_sub_assoc, ← Finset.sum_sub_distrib]
    have h0 : ∑ k : Fin n, (φ (a k.succ) - φ (b k)) ≤ 0 :=
      Finset.sum_nonpos fun k _ => sub_nonpos.mpr (hmono (hint k).1)
    linarith [(hbdd (a 0)).2]

private theorem sum_sub_mem_Icc_of_interlace_antitone {n : ℕ} {a : Fin (n + 1) → ℝ}
    {b : Fin n → ℝ} (hint : ∀ k : Fin n, a k.succ ≤ b k ∧ b k ≤ a k.castSucc)
    {φ : ℝ → ℝ} {L U : ℝ} (hanti : Antitone φ) (hbdd : ∀ x, φ x ∈ Icc L U) :
    (∑ i : Fin (n + 1), φ (a i)) - (∑ k : Fin n, φ (b k)) ∈ Icc L U := by
  have h := sum_sub_mem_Icc_of_interlace_monotone hint hanti.neg
    (L := -U) (U := -L) fun x => ⟨neg_le_neg (hbdd x).2, neg_le_neg (hbdd x).1⟩
  simp only [Finset.sum_neg_distrib] at h
  exact ⟨by linarith [h.2], by linarith [h.1]⟩

private theorem interlace_descEigenvalues_submatrix {𝕜 : Type*} [RCLike 𝕜] {n : ℕ}
    {A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜} (hA : A.IsHermitian) (r : Fin (n + 1))
    (k : Fin n) :
    descEigenvalues hA k.succ ≤ descEigenvalues (hA.submatrix r.succAboveEmb) k ∧
      descEigenvalues (hA.submatrix r.succAboveEmb) k ≤ descEigenvalues hA k.castSucc := by
  have hc := cauchyInterlacing_submatrix hA r.succAboveEmb
    (finCongr (Fintype.card_fin n).symm k)
  refine ⟨le_trans ?_ hc.1, hc.2.trans ?_⟩ <;> exact le_of_eq (congrArg hA.eigenvalues₀
    (Fin.ext (by simp [Fintype.card_fin])))

/-- Two Hermitian matrices agreeing outside row `r` and column `r` interlace the same
`(m - 1) × (m - 1)` principal submatrix, controlling linear spectral statistics. -/
private theorem abs_sum_eigenvalues_sub_le_of_offRowCol_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : Fin m)
    (hoff : ∀ i j, i ≠ r → j ≠ r → A i j = B i j) {φ : ℝ → ℝ} {L U : ℝ}
    (hstep : ∀ {n : ℕ} {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ},
      (∀ k : Fin n, a k.succ ≤ b k ∧ b k ≤ a k.castSucc) →
      (∑ i : Fin (n + 1), φ (a i)) - (∑ k : Fin n, φ (b k)) ∈ Icc L U) :
    |(∑ i : Fin m, φ (hA.eigenvalues i)) - ∑ i : Fin m, φ (hB.eigenvalues i)| ≤ U - L := by
  rcases m with _ | n
  · exact r.elim0
  rw [sum_eigenvalues_eq_sum_descEigenvalues hA, sum_eigenvalues_eq_sum_descEigenvalues hB]
  let f : Fin n ↪ Fin (n + 1) := r.succAboveEmb
  have hsub : A.submatrix f f = B.submatrix f f :=
    Matrix.ext fun i j => hoff (r.succAbove i) (r.succAbove j)
      (Fin.succAbove_ne r i) (Fin.succAbove_ne r j)
  have heig : descEigenvalues (hB.submatrix f) = descEigenvalues (hA.submatrix f) := by
    funext k
    dsimp only [descEigenvalues]
    congr 1
    exact hsub.symm
  have h1 := hstep (interlace_descEigenvalues_submatrix hA r)
  have h2 := hstep (b := descEigenvalues (hA.submatrix f)) fun k => by
    simpa only [← heig] using interlace_descEigenvalues_submatrix hB r k
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

private theorem abs_eigCount_sub_le_one_of_anti {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : Fin m)
    (hoff : ∀ i j, i ≠ r → j ≠ r → A i j = B i j) {I : Set ℝ}
    (hI : ∀ ⦃a b : ℝ⦄, a ≤ b → b ∈ I → a ∈ I) :
    |(eigCount hA.eigenvalues I : ℝ) - (eigCount hB.eigenvalues I : ℝ)| ≤ 1 := by
  classical
  let φ : ℝ → ℝ := fun t => if t ∈ I then 1 else 0
  have hanti : Antitone φ := fun _ _ hab => by
    dsimp only [φ]
    split_ifs with hb ha ha
    · exact le_rfl
    · exact absurd (hI hab hb) ha
    · exact zero_le_one
    · exact le_rfl
  have hbdd : ∀ t, φ t ∈ Icc (0 : ℝ) 1 := fun _ => by
    dsimp only [φ]
    split_ifs <;> norm_num
  have heq (lam : Fin m → ℝ) : (eigCount lam I : ℝ) = ∑ i : Fin m, φ (lam i) := by
    simp [eigCount, φ]
  rw [heq, heq]
  simpa using abs_sum_eigenvalues_sub_le_of_offRowCol_eq hA hB r hoff
    (φ := φ) (L := 0) (U := 1) fun hint => sum_sub_mem_Icc_of_interlace_antitone hint hanti hbdd

/-- Modifying row `r` and column `r` of a Hermitian matrix shifts `empiricalCDF` by at most `m⁻¹`
uniformly over `x ∈ ℝ`. -/
theorem abs_empiricalCDF_sub_le_of_offRowCol_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : Fin m)
    (hoff : ∀ i j, i ≠ r → j ≠ r → A i j = B i j) (x : ℝ) :
    |empiricalCDF hA.eigenvalues x - empiricalCDF hB.eigenvalues x| ≤ (m : ℝ)⁻¹ := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr r.pos
  rw [empiricalCDF, empiricalCDF, ← sub_div, abs_div, abs_of_pos hm, div_eq_mul_inv]
  simpa using mul_le_mul_of_nonneg_right
    (abs_eigCount_sub_le_one_of_anti hA hB r hoff fun _ _ hab hb => hab.trans hb)
    (inv_nonneg.mpr hm.le)

/-- Modifying row `r` and column `r` shifts any closed-interval eigenvalue count by at most `2`. -/
theorem abs_eigCount_Icc_sub_le_two_of_offRowCol_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : Fin m)
    (hoff : ∀ i j, i ≠ r → j ≠ r → A i j = B i j) (u v : ℝ) :
    |(eigCount hA.eigenvalues (Icc u v) : ℝ) - (eigCount hB.eigenvalues (Icc u v) : ℝ)| ≤ 2 := by
  classical
  by_cases huv : u ≤ v
  · have hsplit (lam : Fin m → ℝ) : (eigCount lam (Icc u v) : ℝ) =
        (eigCount lam (Iic v) : ℝ) - (eigCount lam (Iio u) : ℝ) := by
      simp only [eigCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [mem_Icc, mem_Iic, mem_Iio]
      grind
    have h1 := abs_le.mp (abs_eigCount_sub_le_one_of_anti hA hB r hoff
      (I := Iic v) fun _ _ hab hb => hab.trans hb)
    have h2 := abs_le.mp (abs_eigCount_sub_le_one_of_anti hA hB r hoff
      (I := Iio u) fun _ _ hab hb => hab.trans_lt hb)
    rw [hsplit, hsplit, abs_le]
    constructor <;> linarith
  · simp [Icc_eq_empty huv, eigCount]

/-- Modifying row `r` and column `r` of a Hermitian matrix shifts `Im (empiricalStieltjes · z)` by
at most `2 / (m * z.im)` [Tao, Section 2.4][Tao2012]. -/
theorem abs_im_empiricalStieltjes_sub_le_of_offRowCol_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : Fin m)
    (hoff : ∀ i j, i ≠ r → j ≠ r → A i j = B i j) {z : ℂ} (hz : 0 < z.im) :
    |(empiricalStieltjes hA.eigenvalues z).im - (empiricalStieltjes hB.eigenvalues z).im| ≤
      2 / ((m : ℝ) * z.im) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr r.pos
  let ψ : ℝ → ℝ := fun t => z.im / ((t - z.re) ^ 2 + z.im ^ 2)
  have hψ_bdd (t : ℝ) : ψ t ∈ Icc 0 z.im⁻¹ := by
    refine ⟨div_nonneg hz.le (by positivity), ?_⟩
    dsimp only [ψ]
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hz]
    nlinarith [sq_nonneg (t - z.re)]
  have hm₁ : Monotone (fun t => ψ (min t z.re)) := fun a b hab => by
    dsimp only [ψ]
    exact div_le_div_of_nonneg_left hz.le (by positivity)
      (by nlinarith [min_le_right a z.re, min_le_right b z.re, min_le_min_right z.re hab])
  have ha₂ : Antitone (fun t => ψ (max t z.re)) := fun a b hab => by
    dsimp only [ψ]
    exact div_le_div_of_nonneg_left hz.le (by positivity)
      (by nlinarith [le_max_right a z.re, le_max_right b z.re, max_le_max_right z.re hab])
  have hpt (t : ℝ) : ψ t = ψ (min t z.re) + ψ (max t z.re) - z.im⁻¹ := by
    have hpeak : ψ z.re = z.im⁻¹ := by
      dsimp only [ψ]
      rw [sub_self, zero_pow two_ne_zero, zero_add]
      field_simp
    rcases le_total t z.re with h | h <;>
      simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, h, hpeak] <;> ring
  have hsum := abs_sum_eigenvalues_sub_le_of_offRowCol_eq hA hB r hoff
    (φ := ψ) (L := -z.im⁻¹) (U := z.im⁻¹) fun {n a b} hint => by
      have h1 := sum_sub_mem_Icc_of_interlace_monotone hint hm₁ fun t => hψ_bdd (min t z.re)
      have h2 := sum_sub_mem_Icc_of_interlace_antitone hint ha₂ fun t => hψ_bdd (max t z.re)
      have hdec : (∑ i : Fin (n + 1), ψ (a i)) - (∑ k : Fin n, ψ (b k)) =
          ((∑ i, ψ (min (a i) z.re)) - ∑ k, ψ (min (b k) z.re)) +
            ((∑ i, ψ (max (a i) z.re)) - ∑ k, ψ (max (b k) z.re)) - z.im⁻¹ := by
        rw [Finset.sum_congr rfl fun i _ => hpt (a i), Finset.sum_congr rfl fun k _ => hpt (b k)]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_fin, nsmul_eq_mul]
        push_cast
        ring
      rw [hdec]
      exact ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  rw [im_empiricalStieltjes_eq, im_empiricalStieltjes_eq, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hm)]
  calc (m : ℝ)⁻¹ * |(∑ i, ψ (hA.eigenvalues i)) - ∑ i, ψ (hB.eigenvalues i)|
      ≤ (m : ℝ)⁻¹ * (z.im⁻¹ - -z.im⁻¹) := by gcongr
    _ = 2 / ((m : ℝ) * z.im) := by
        field_simp
        ring

/-- Three-piece monotone/antitone decomposition of the real Cauchy kernel
`ρ(t) = (t - E) / ((t - E) ^ 2 + η ^ 2)` (`0 < η`) with total interlacing range `[-η⁻¹, η⁻¹]`. -/
private theorem real_cauchy_interlace_mem_Icc {n : ℕ} {a : Fin (n + 1) → ℝ} {b : Fin n → ℝ}
    (hint : ∀ k : Fin n, a k.succ ≤ b k ∧ b k ≤ a k.castSucc) {E η : ℝ} (hη : 0 < η) :
    (∑ i : Fin (n + 1), (a i - E) / ((a i - E) ^ 2 + η ^ 2)) -
      (∑ k : Fin n, (b k - E) / ((b k - E) ^ 2 + η ^ 2)) ∈ Icc (-η⁻¹) η⁻¹ := by
  let s : ℝ → ℝ := fun t => (t - E) / η
  let q : ℝ → ℝ := fun u => u / (u ^ 2 + 1)
  have hbdd (u : ℝ) : q u ∈ Icc (-(1 / 2)) (1 / 2) :=
    ⟨(le_div_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (u + 1)]),
      (div_le_iff₀ (by positivity)).mpr (by nlinarith [sq_nonneg (u - 1)])⟩
  have hle {u v : ℝ} (h : 0 ≤ (v - u) * (1 - u * v)) : q u ≤ q v :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
  have hs_mono : Monotone s := fun _ _ huv =>
    div_le_div_of_nonneg_right (sub_le_sub_right huv E) hη.le
  let g₁ : ℝ → ℝ := fun u => q (min u (-1))
  let g₂ : ℝ → ℝ := fun u => q (max (-1) (min u 1))
  let g₃ : ℝ → ℝ := fun u => q (max u 1)
  have ha₁ : Antitone g₁ := fun u v huv =>
    hle (mul_nonneg_of_nonpos_of_nonpos (by linarith [min_le_min_right (-1) huv])
      (by nlinarith [min_le_right u (-1), min_le_right v (-1)]))
  have ha₃ : Antitone g₃ := fun u v huv =>
    hle (mul_nonneg_of_nonpos_of_nonpos (by linarith [max_le_max_right 1 huv])
      (by nlinarith [le_max_right u 1, le_max_right v 1]))
  have hc (u : ℝ) : -1 ≤ max (-1) (min u 1) ∧ max (-1) (min u 1) ≤ 1 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩
  have hm₂ : Monotone g₂ := fun u v huv =>
    hle (mul_nonneg (sub_nonneg.mpr (max_le_max_left (-1) (min_le_min_right 1 huv)))
      (by nlinarith [hc u, hc v]))
  have h13 := sum_sub_mem_Icc_of_interlace_antitone hint ((ha₁.add ha₃).comp_monotone hs_mono)
    (L := -(1 / 2)) (U := 1 / 2) fun t => by
      dsimp only [Function.comp_apply, Pi.add_apply, g₁, g₃]
      have hg1 : q (min (s t) (-1)) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg ((min_le_right _ _).trans (by norm_num)) (by positivity)
      have hg3 : 0 ≤ q (max (s t) 1) :=
        div_nonneg (zero_le_one.trans (le_max_right _ _)) (by positivity)
      exact ⟨by linarith [(hbdd (min (s t) (-1))).1], by linarith [(hbdd (max (s t) 1)).2]⟩
  have h2 := sum_sub_mem_Icc_of_interlace_monotone hint (hm₂.comp hs_mono)
    (L := -(1 / 2)) (U := 1 / 2) fun _ => hbdd _
  have hpair (x y : ℝ) : q (min x y) + q (max x y) = q x + q y := (le_total x y).elim
    (fun h => by rw [min_eq_left h, max_eq_right h])
    (fun h => by rw [min_eq_right h, max_eq_left h, add_comm])
  have hρ (t : ℝ) : (t - E) / ((t - E) ^ 2 + η ^ 2) = η⁻¹ * ((g₁ (s t) + g₃ (s t)) + g₂ (s t)) := by
    have hp1 := hpair (s t) 1
    have hp2 := hpair (min (s t) 1) (-1)
    rw [min_assoc, min_eq_right (by norm_num : (-1 : ℝ) ≤ 1), max_comm] at hp2
    dsimp only [g₁, g₂, g₃]
    rw [show q (min (s t) (-1)) + q (max (s t) 1) + q (max (-1) (min (s t) 1)) = q (s t) by
      linarith [show q (-1) + q 1 = 0 by norm_num [q]]]
    dsimp only [q, s]
    field_simp
  simp_rw [hρ, ← Finset.mul_sum, ← mul_sub, Finset.sum_add_distrib]
  simp only [Function.comp_apply, Finset.sum_add_distrib] at h13 h2
  exact ⟨by nlinarith [inv_nonneg.mpr hη.le, h13.1, h2.1],
    by nlinarith [inv_nonneg.mpr hη.le, h13.2, h2.2]⟩

/-- Modifying row `r` and column `r` of a Hermitian matrix shifts `Re (empiricalStieltjes · z)` by
at most `2 / (m * z.im)` [Tao, Section 2.4][Tao2012]. -/
theorem abs_re_empiricalStieltjes_sub_le_of_offRowCol_eq {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {A B : Matrix (Fin m) (Fin m) 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian) (r : Fin m)
    (hoff : ∀ i j, i ≠ r → j ≠ r → A i j = B i j) {z : ℂ} (hz : 0 < z.im) :
    |(empiricalStieltjes hA.eigenvalues z).re - (empiricalStieltjes hB.eigenvalues z).re| ≤
      2 / ((m : ℝ) * z.im) := by
  have hm : (0 : ℝ) < m := Nat.cast_pos.mpr r.pos
  have hsum := abs_sum_eigenvalues_sub_le_of_offRowCol_eq hA hB r hoff
    (φ := fun t => (t - z.re) / ((t - z.re) ^ 2 + z.im ^ 2))
    (L := -z.im⁻¹) (U := z.im⁻¹) fun hint => real_cauchy_interlace_mem_Icc hint hz
  rw [re_empiricalStieltjes_eq, re_empiricalStieltjes_eq, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr hm)]
  calc (m : ℝ)⁻¹ * _ ≤ (m : ℝ)⁻¹ * (z.im⁻¹ - -z.im⁻¹) := by gcongr
    _ = 2 / ((m : ℝ) * z.im) := by
        field_simp
        ring

/-! ### Part 2: Independent-row Hermitian matrices and distribution-free concentration -/

/-- Coordinate space for the `r`-th lower-triangular row of a Hermitian matrix over `𝕜`:
strictly lower-triangular off-diagonal entries `Fin r → 𝕜` and a real diagonal entry `ℝ`. -/
abbrev HermitianRow (𝕜 : Type*) (r : ℕ) : Type _ := (Fin r → 𝕜) × ℝ

/-- Assemble an `m × m` Hermitian matrix over `[RCLike 𝕜]` from its lower-triangular rows. -/
@[expose] def hermitianOfRows {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : ∀ r : Fin m, HermitianRow 𝕜 r) : Matrix (Fin m) (Fin m) 𝕜 :=
  Matrix.of fun i j =>
    if h : j.val < i.val then (v i).1 ⟨j.val, h⟩
    else if h' : i.val < j.val then star ((v j).1 ⟨i.val, h'⟩)
    else ((v i).2 : 𝕜)

theorem isHermitian_hermitianOfRows {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : ∀ r : Fin m, HermitianRow 𝕜 r) : (hermitianOfRows v).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, hermitianOfRows, Matrix.of_apply]
  by_cases h1 : i.val < j.val
  · simp [h1, Nat.not_lt.mpr h1.le]
  · by_cases h2 : j.val < i.val
    · simp [h1, h2]
    · obtain rfl : i = j := Fin.ext (by omega); simp

theorem isHermitian_smul_hermitianOfRows {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (s : ℝ)
    (v : ∀ r : Fin m, HermitianRow 𝕜 r) :
    ((s : 𝕜) • hermitianOfRows v).IsHermitian :=
  (isHermitian_hermitianOfRows v).smul (by simp [IsSelfAdjoint])

private theorem hermitianOfRows_update_offRowCol {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (v : ∀ r : Fin m, HermitianRow 𝕜 r) (r : Fin m) (z : HermitianRow 𝕜 r)
    {i j : Fin m} (hi : i ≠ r) (hj : j ≠ r) :
    hermitianOfRows (Function.update v r z) i j = hermitianOfRows v i j := by
  simp only [hermitianOfRows, Matrix.of_apply]
  split_ifs <;> simp [Function.update_of_ne hi, Function.update_of_ne hj]

@[local fun_prop]
private theorem continuous_hermitianOfRows {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} :
    Continuous (hermitianOfRows (𝕜 := 𝕜) (m := m)) := by
  refine continuous_matrix fun i j => ?_
  simp only [hermitianOfRows, Matrix.of_apply]
  split_ifs <;> fun_prop

open scoped Matrix.Norms.L2Operator InnerProductSpace in
/-- Each eigenvalue `v ↦ ((s : 𝕜) • hermitianOfRows v).eigenvalues k` is continuous, by Weyl's
perturbation inequality `Cslib.ForMathlib.Matrix.IsHermitian.weyl_abs_sub_le`. -/
@[local fun_prop]
private theorem continuous_eigenvalues_smul_hermitianOfRows {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (s : ℝ) (k : Fin m) :
    Continuous (fun v : ∀ r : Fin m, HermitianRow 𝕜 r =>
      (isHermitian_smul_hermitianOfRows s v).eigenvalues k) := by
  have hlip : LipschitzWith 1
      (fun A : {A : Matrix (Fin m) (Fin m) 𝕜 // A.IsHermitian} => A.property.eigenvalues k) := by
    refine LipschitzWith.of_dist_le_mul fun A B => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Subtype.dist_eq, dist_eq_norm]
    have hweyl := weyl_abs_sub_le B.property (A.property.sub B.property)
      (M := ‖A.val - B.val‖) (fun x => by
        calc |RCLike.re ⟪x, Matrix.toEuclideanLin (A.val - B.val) x⟫_𝕜|
            ≤ ‖⟪x, Matrix.toEuclideanLin (A.val - B.val) x⟫_𝕜‖ := RCLike.abs_re_le_norm _
          _ ≤ ‖x‖ * ‖Matrix.toEuclideanLin (A.val - B.val) x‖ := norm_inner_le_norm _ _
          _ ≤ ‖x‖ * (‖A.val - B.val‖ * ‖x‖) := by
              gcongr
              exact (A.val - B.val).l2_opNorm_mulVec x.ofLp
          _ = ‖A.val - B.val‖ * ‖x‖ ^ 2 := by ring)
      ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm k)
    have hadd : (B.property.add (A.property.sub B.property)).eigenvalues₀
        ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm k) =
        A.property.eigenvalues₀ ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm k) := by
      congr 1
      exact add_sub_cancel B.val A.val
    simpa only [Matrix.IsHermitian.eigenvalues, hadd] using hweyl
  exact hlip.continuous.comp
    (Continuous.subtype_mk (by fun_prop) (isHermitian_smul_hermitianOfRows s))

private theorem measurable_eigCount_smul_hermitianOfRows {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (s : ℝ) {I : Set ℝ} (hI : MeasurableSet I) :
    Measurable (fun v : ∀ r : Fin m, HermitianRow 𝕜 r =>
      (eigCount (isHermitian_smul_hermitianOfRows s v).eigenvalues I : ℝ)) := by
  classical
  have heq : (fun v : ∀ r : Fin m, HermitianRow 𝕜 r =>
      (eigCount (isHermitian_smul_hermitianOfRows s v).eigenvalues I : ℝ)) =
      fun v => ∑ k : Fin m, Set.indicator I (fun _ => (1 : ℝ))
        ((isHermitian_smul_hermitianOfRows s v).eigenvalues k) := by
    ext v
    simp [eigCount, Set.indicator_apply]
  rw [heq]
  exact Finset.measurable_sum _ fun k _ => (measurable_const.indicator hI).comp (by fun_prop)

/-- **Distribution-free sub-Gaussian concentration of `empiricalCDF`** for any `m × m` Hermitian
random matrix with independent lower-triangular rows under arbitrary real scaling `s` (including
Wigner scaling `s = √(m⁻¹)`). -/
theorem hasSubgaussianMGF_empiricalCDF_sub_mean {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (hm : 0 < m)
    {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s x : ℝ) :
    let F := fun v => empiricalCDF (isHermitian_smul_hermitianOfRows s v).eigenvalues x
    HasSubgaussianMGF (fun v => F v - ∫ w, F w ∂Measure.pi μ)
      ((4 * (m : ℝ≥0))⁻¹) (Measure.pi μ) := by
  intro F
  have hmeas : Measurable F :=
    (measurable_eigCount_smul_hermitianOfRows s measurableSet_Iic).div_const _
  have hsub := hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi (μ := μ) hmeas
    (c := fun _ => (m : ℝ≥0)⁻¹) (fun v r z => by
      simpa only [NNReal.coe_inv, NNReal.coe_natCast] using
        abs_empiricalCDF_sub_le_of_offRowCol_eq
          (isHermitian_smul_hermitianOfRows s (Function.update v r z))
          (isHermitian_smul_hermitianOfRows s v) r
          (fun i j hi hj => by simp [hermitianOfRows_update_offRowCol v r z hi hj]) x)
  have hpar : (∑ _ : Fin m, ((m : ℝ≥0)⁻¹ / 2) ^ 2) = (4 * (m : ℝ≥0))⁻¹ := by
    apply NNReal.eq
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast; simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hm']; ring
  exact hpar ▸ hsub

/-- Two-sided exponential tail bound `P(|F_H(x) - 𝔼 F_H(x)| ≥ t) ≤ 2 exp(-2 m t²)` for the
empirical CDF of any independent-row Hermitian random matrix. -/
theorem measure_abs_empiricalCDF_sub_mean_ge_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (hm : 0 < m)
    {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s x : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let F := fun v => empiricalCDF (isHermitian_smul_hermitianOfRows s v).eigenvalues x
    (Measure.pi μ).real {v | t ≤ |F v - ∫ w, F w ∂Measure.pi μ|} ≤
      2 * exp (-2 * (m : ℝ) * t ^ 2) := by
  intro F
  have hexp : -t ^ 2 / (2 * ((4 * (m : ℝ≥0))⁻¹ : ℝ)) = -2 * (m : ℝ) * t ^ 2 := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    field_simp [hm']
    ring
  rw [← hexp]
  exact (hasSubgaussianMGF_empiricalCDF_sub_mean (μ := μ) hm s x).measure_abs_ge_le ht

/-- **Distribution-free sub-Gaussian concentration of closed-interval eigenvalue counts**
`eigCount · (Icc a b)` with variance proxy `m`. -/
theorem hasSubgaussianMGF_eigCount_Icc_sub_mean {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s a b : ℝ) :
    let N := fun v => (eigCount (isHermitian_smul_hermitianOfRows s v).eigenvalues (Icc a b) : ℝ)
    HasSubgaussianMGF (fun v => N v - ∫ w, N w ∂Measure.pi μ) (m : ℝ≥0) (Measure.pi μ) := by
  intro N
  have hsub := hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi (μ := μ)
    (measurable_eigCount_smul_hermitianOfRows s measurableSet_Icc)
    (c := fun _ => 2) (fun v r z =>
      abs_eigCount_Icc_sub_le_two_of_offRowCol_eq
        (isHermitian_smul_hermitianOfRows s (Function.update v r z))
        (isHermitian_smul_hermitianOfRows s v) r
        (fun i j hi hj => by simp [hermitianOfRows_update_offRowCol v r z hi hj]) a b)
  have hc_eq : (∑ _ : Fin m, ((2 : ℝ≥0) / 2) ^ 2) = (m : ℝ≥0) := by apply NNReal.eq; simp
  exact hc_eq ▸ hsub

/-- Two-sided exponential concentration `P(|N_H([a, b]) - 𝔼 N_H([a, b])| ≥ u) ≤ 2 exp(-u² / (2 m))`
for closed-interval eigenvalue counts of any independent-row Hermitian random matrix of order
`m > 0`. -/
theorem measure_abs_eigCount_Icc_sub_mean_ge_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (hm : 0 < m)
    {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s a b : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    let N := fun v => (eigCount (isHermitian_smul_hermitianOfRows s v).eigenvalues (Icc a b) : ℝ)
    (Measure.pi μ).real {v | u ≤ |N v - ∫ w, N w ∂Measure.pi μ|} ≤
      2 * exp (-u ^ 2 / (2 * (m : ℝ))) := by
  have _ := hm
  exact (hasSubgaussianMGF_eigCount_Icc_sub_mean (μ := μ) s a b).measure_abs_ge_le hu

@[local fun_prop]
private theorem continuous_empiricalStieltjes_smul {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    Continuous (fun v : ∀ r : Fin m, HermitianRow 𝕜 r =>
      empiricalStieltjes (isHermitian_smul_hermitianOfRows s v).eigenvalues z) := by
  unfold empiricalStieltjes
  fun_prop (disch := exact fun _ => ofReal_sub_ne_zero_of_im_pos hz _)

private theorem stieltjes_proxy_eq {m : ℕ} (hm : 0 < m) {z : ℂ} (hz : 0 < z.im) :
    (∑ _ : Fin m, (2 / ((m : ℝ≥0) * ⟨z.im, hz.le⟩) / 2) ^ 2) =
      ((m : ℝ≥0) * ⟨z.im, hz.le⟩ ^ 2)⁻¹ := by
  apply NNReal.eq
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  change (m : ℝ) * (2 / ((m : ℝ) * z.im) / 2) ^ 2 = ((m : ℝ) * z.im ^ 2)⁻¹
  field_simp [hm', hz.ne']

private theorem hasSubgaussianMGF_proj_empiricalStieltjes_sub_mean {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (hm : 0 < m) {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s : ℝ) {z : ℂ} (hz : 0 < z.im) (proj : ℂ → ℝ) (hcont : Continuous proj)
    (hdiff : ∀ (A B : Matrix (Fin m) (Fin m) 𝕜) (hA : A.IsHermitian) (hB : B.IsHermitian)
      (r : Fin m), (∀ i j, i ≠ r → j ≠ r → A i j = B i j) →
      |proj (empiricalStieltjes hA.eigenvalues z) - proj (empiricalStieltjes hB.eigenvalues z)| ≤
        2 / ((m : ℝ) * z.im)) :
    let g := fun v => proj (empiricalStieltjes (isHermitian_smul_hermitianOfRows s v).eigenvalues z)
    HasSubgaussianMGF (fun v => g v - ∫ w, g w ∂Measure.pi μ)
      (((m : ℝ≥0) * ⟨z.im, hz.le⟩ ^ 2)⁻¹) (Measure.pi μ) := by
  intro g
  have hsub := hasSubgaussianMGF_sub_integral_of_boundedDifferences_pi (μ := μ)
    (hcont.comp (continuous_empiricalStieltjes_smul s hz)).measurable
    (c := fun _ => 2 / ((m : ℝ≥0) * ⟨z.im, hz.le⟩)) fun v r w =>
      (hdiff _ _ (isHermitian_smul_hermitianOfRows s (Function.update v r w))
        (isHermitian_smul_hermitianOfRows s v) r
        (fun i j hi hj => by simp [hermitianOfRows_update_offRowCol v r w hi hj])).trans_eq
        (by push_cast; rfl)
  exact stieltjes_proxy_eq hm hz ▸ hsub

/-- Sub-Gaussian concentration of `Re (empiricalStieltjes · z)` with variance proxy
`(m * z.im ^ 2)⁻¹`. -/
theorem hasSubgaussianMGF_re_empiricalStieltjes_sub_mean {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (hm : 0 < m) {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    let g := fun v => (empiricalStieltjes (isHermitian_smul_hermitianOfRows s v).eigenvalues z).re
    HasSubgaussianMGF (fun v => g v - ∫ w, g w ∂Measure.pi μ)
      (((m : ℝ≥0) * ⟨z.im, hz.le⟩ ^ 2)⁻¹) (Measure.pi μ) :=
  hasSubgaussianMGF_proj_empiricalStieltjes_sub_mean hm s hz Complex.re Complex.continuous_re
    fun _ _ hA hB r hoff =>
      abs_re_empiricalStieltjes_sub_le_of_offRowCol_eq hA hB r hoff hz

/-- Sub-Gaussian concentration of `Im (empiricalStieltjes · z)` with variance proxy
`(m * z.im ^ 2)⁻¹`. -/
theorem hasSubgaussianMGF_im_empiricalStieltjes_sub_mean {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
    (hm : 0 < m) {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    let g := fun v => (empiricalStieltjes (isHermitian_smul_hermitianOfRows s v).eigenvalues z).im
    HasSubgaussianMGF (fun v => g v - ∫ w, g w ∂Measure.pi μ)
      (((m : ℝ≥0) * ⟨z.im, hz.le⟩ ^ 2)⁻¹) (Measure.pi μ) :=
  hasSubgaussianMGF_proj_empiricalStieltjes_sub_mean hm s hz Complex.im Complex.continuous_im
    fun _ _ hA hB r hoff =>
      abs_im_empiricalStieltjes_sub_le_of_offRowCol_eq hA hB r hoff hz

/-- **Distribution-free Stieltjes-transform variance bound**
`Var(Re s_m(z)) + Var(Im s_m(z)) ≤ 2 / (m * z.im ^ 2)` for every independent-row Hermitian random
matrix and every `z : ℂ` with `0 < z.im`. -/
theorem variance_empiricalStieltjes_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (hm : 0 < m)
    {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s : ℝ) {z : ℂ} (hz : 0 < z.im) :
    let S := fun v => empiricalStieltjes (isHermitian_smul_hermitianOfRows s v).eigenvalues z
    variance (fun v => (S v).re) (Measure.pi μ) + variance (fun v => (S v).im) (Measure.pi μ) ≤
      2 / ((m : ℝ) * z.im ^ 2) := by
  intro S
  have hre := (hasSubgaussianMGF_re_empiricalStieltjes_sub_mean (μ := μ) hm s hz).variance_le
  have him := (hasSubgaussianMGF_im_empiricalStieltjes_sub_mean (μ := μ) hm s hz).variance_le
  rw [variance_sub_const (by fun_prop : Continuous fun v => (S v).re).aestronglyMeasurable] at hre
  rw [variance_sub_const (by fun_prop : Continuous fun v => (S v).im).aestronglyMeasurable] at him
  change _ ≤ ((m : ℝ) * z.im ^ 2)⁻¹ at hre him
  linarith [show ((m : ℝ) * z.im ^ 2)⁻¹ + ((m : ℝ) * z.im ^ 2)⁻¹ = 2 / ((m : ℝ) * z.im ^ 2) by
    ring]

/-- **Distribution-free exponential concentration of `empiricalStieltjes`**
[Tao, Section 2.4][Tao2012],
[Anderson, Guionnet, and Zeitouni, Sections 2.3–2.4][AndersonGuionnetZeitouni2010]:
`P(‖s_m(z) - 𝔼 s_m(z)‖ ≥ t) ≤ 4 exp(-m * z.im ^ 2 * t ^ 2 / 4)`. -/
theorem measure_norm_empiricalStieltjes_sub_mean_ge_le {𝕜 : Type*} [RCLike 𝕜] {m : ℕ} (hm : 0 < m)
    {μ : ∀ r : Fin m, Measure (HermitianRow 𝕜 r)} [∀ r, IsProbabilityMeasure (μ r)]
    (s : ℝ) {z : ℂ} (hz : 0 < z.im) {t : ℝ} (ht : 0 ≤ t) :
    let S := fun v => empiricalStieltjes (isHermitian_smul_hermitianOfRows s v).eigenvalues z
    (Measure.pi μ).real {v | t ≤ ‖S v - ∫ w, S w ∂Measure.pi μ‖} ≤
      4 * exp (-(m : ℝ) * z.im ^ 2 * t ^ 2 / 4) := by
  intro S
  have hS_int : Integrable S (Measure.pi μ) :=
    Integrable.of_bound (by fun_prop) z.im⁻¹
      (Filter.Eventually.of_forall fun _ => norm_empiricalStieltjes_le _ hz)
  have hre_int : (∫ w, S w ∂Measure.pi μ).re = ∫ w, (S w).re ∂Measure.pi μ := by
    simpa [Complex.reCLM_apply] using (Complex.reCLM.integral_comp_comm hS_int).symm
  have him_int : (∫ w, S w ∂Measure.pi μ).im = ∫ w, (S w).im ∂Measure.pi μ := by
    simpa [Complex.imCLM_apply] using (Complex.imCLM.integral_comp_comm hS_int).symm
  set u := t / √2
  have hu : 0 ≤ u := by positivity
  let X (v) := (S v).re - ∫ w, (S w).re ∂Measure.pi μ
  let Y (v) := (S v).im - ∫ w, (S w).im ∂Measure.pi μ
  have hcover : {v | t ≤ ‖S v - ∫ w, S w ∂Measure.pi μ‖} ⊆
      {v | u ≤ |X v|} ∪ {v | u ≤ |Y v|} := fun v hv => by
    by_contra hnot
    simp only [mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
    have hnsq : ‖S v - ∫ w, S w ∂Measure.pi μ‖ ^ 2 = X v ^ 2 + Y v ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, hre_int, him_int, X, Y]
      ring
    have hu2 : 2 * u ^ 2 = t ^ 2 := by
      dsimp only [u]
      rw [div_pow, sq_sqrt (by norm_num)]
      ring
    nlinarith [sq_lt_sq.mpr (hnot.1.trans_le (le_abs_self u)),
      sq_lt_sq.mpr (hnot.2.trans_le (le_abs_self u)),
      show t ≤ ‖S v - ∫ w, S w ∂Measure.pi μ‖ from hv,
      norm_nonneg (S v - ∫ w, S w ∂Measure.pi μ)]
  have hexp : -u ^ 2 / (2 * ((((m : ℝ≥0) * ⟨z.im, hz.le⟩ ^ 2)⁻¹ : ℝ≥0) : ℝ)) =
      -(m : ℝ) * z.im ^ 2 * t ^ 2 / 4 := by
    have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    change -u ^ 2 / (2 * ((m : ℝ) * z.im ^ 2)⁻¹) = _
    simp only [u, div_pow, sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    field_simp [hm', hz.ne']
    ring
  calc (Measure.pi μ).real {v | t ≤ ‖S v - ∫ w, S w ∂Measure.pi μ‖}
      ≤ (Measure.pi μ).real {v | u ≤ |X v|} + (Measure.pi μ).real {v | u ≤ |Y v|} :=
        (measureReal_mono hcover).trans (measureReal_union_le _ _)
    _ ≤ 2 * exp (-(m : ℝ) * z.im ^ 2 * t ^ 2 / 4) +
          2 * exp (-(m : ℝ) * z.im ^ 2 * t ^ 2 / 4) := by
        rw [← hexp]
        exact add_le_add
          ((hasSubgaussianMGF_re_empiricalStieltjes_sub_mean (μ := μ) hm s hz).measure_abs_ge_le hu)
          ((hasSubgaussianMGF_im_empiricalStieltjes_sub_mean (μ := μ) hm s hz).measure_abs_ge_le hu)
    _ = 4 * exp (-(m : ℝ) * z.im ^ 2 * t ^ 2 / 4) := by ring

end Cslib.Probability.RandomMatrix
