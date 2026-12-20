/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order

/-!
# Spectral calculus, threshold truncation, and noncommutative 4th-moment Khintchine inequality

This module provides the operator-norm, Hermitian spectral-truncation, and matrix Rademacher moment
machinery for finite-dimensional complex matrix C*-algebras `Matrix m m ℂ` used by the
noncommutative Grothendieck modules (`StateExtraction.lean` and `CompletelyBounded.lean`):

1. **Bilinear operator norm (`bilinOpNorm`)**: supremum of `‖B X Y‖` over `‖X‖ ≤ 1, ‖Y‖ ≤ 1` in
   the `ℓ²` (C*-algebra) matrix operator norm, with finiteness and homogeneity.
2. **Hermitian spectral clamp decomposition**: built directly on Mathlib's continuous functional
   calculus `cfc`, for any Hermitian matrix `H` and threshold `a > 0`,
   `H = hermitianClamp a H + hermitianTail a H` with `‖hermitianClamp a H‖ ≤ a`,
   `(hermitianClamp a H)^2 ≤ H^2`, and `(hermitianTail a H)^2 ≤ (16 a²)⁻¹ • H^4` in the Loewner
   positive-semidefinite order.
3. **Noncommutative 4th-moment Khintchine inequality**: for Hermitian matrices `A_1, ..., A_r` with
   `∑ k, A_k * A_k ≤ 1`, the Rademacher average of `(∑ k, ε_k A_k)^4` is bounded by `3 • 1` in the
   Loewner order (`Cslib.Analysis.Grothendieck.rademacher_fourth_moment_le_three`).

## Main definitions

* `Cslib.Analysis.Grothendieck.bilinOpNorm`: operator norm of a complex bilinear form on matrix
  algebras.
* `Cslib.Analysis.Grothendieck.hermitianClamp`, `Cslib.Analysis.Grothendieck.hermitianTail`:
  Hermitian spectral threshold truncation and tail via Mathlib's `cfc`.
* `Cslib.Analysis.Grothendieck.radSum`: Rademacher signed sum of a finite family of matrices.

## Main results

* `Cslib.Analysis.Grothendieck.norm_bilin_le_bilinOpNorm_of_norm_le_one`,
  `Cslib.Analysis.Grothendieck.bilinOpNorm_nonneg`, `Cslib.Analysis.Grothendieck.bilinOpNorm_le`,
  `Cslib.Analysis.Grothendieck.norm_bilin_le_bilinOpNorm`: basic properties of `bilinOpNorm`.
* `Cslib.Analysis.Grothendieck.abs_eigenvalues_le_opNorm`,
  `Cslib.Analysis.Grothendieck.hermitian_sq_le_one_of_norm_le_one`,
  `Cslib.Analysis.Grothendieck.norm_sq_le_trace_sq_herm`: eigenvalue, Loewner, and trace bounds.
* `Cslib.Analysis.Grothendieck.hermitianClamp_add_tail`,
  `Cslib.Analysis.Grothendieck.norm_hermitianClamp_le`,
  `Cslib.Analysis.Grothendieck.hermitianClamp_sq_le`,
  `Cslib.Analysis.Grothendieck.hermitianTail_sq_le`: spectral clamp and tail inequalities.
* `Cslib.Analysis.Grothendieck.rademacher_second_moment_eq`,
  `Cslib.Analysis.Grothendieck.rademacher_fourth_moment_le_three`: operator-valued Rademacher 2nd-
  and 4th-moment inequalities in the Loewner order.

## References

* [G. Pisier, *Grothendieck's Theorem for Noncommutative C*-Algebras, with an Appendix on
  Grothendieck's Constants*][Pisier1978] (locator not verified against primary text).
* [G. Pisier, *Probabilistic Methods in the Geometry of Banach Spaces*][Pisier1986] (locator not
  verified against primary text).
* [G. Pisier, *Grothendieck's Theorem, Past and Present*][Pisier2012] (locator not verified
  against primary text).
-/

public section

namespace Cslib.Analysis.Grothendieck

open Finset Matrix
open Cslib.BitString (signVal)
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator

/-! ### Bilinear operator norm on complex matrix algebras -/

section BilinOpNorm

variable {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]

/-- Operator norm of a complex bilinear form `B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ`
with respect to the `ℓ²` (C*-algebra) matrix operator norm. -/
@[expose] noncomputable def bilinOpNorm (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) : ℝ :=
  ⨆ (X : {X : Matrix m m ℂ // ‖X‖ ≤ 1}) (Y : {Y : Matrix n n ℂ // ‖Y‖ ≤ 1}), ‖B X.val Y.val‖

theorem norm_bilin_le_bilinOpNorm_of_norm_le_one (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ)
    {X : Matrix m m ℂ} {Y : Matrix n n ℂ} (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1) :
    ‖B X Y‖ ≤ bilinOpNorm B := by
  let f : Matrix m m ℂ →L[ℂ] Matrix n n ℂ →L[ℂ] ℂ :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp B).toContinuousLinearMap
  have hbd (A : {A : Matrix m m ℂ // ‖A‖ ≤ 1}) (C : {C : Matrix n n ℂ // ‖C‖ ≤ 1}) :
      ‖B A.val C.val‖ ≤ ‖f‖ :=
    calc ‖B A.val C.val‖ = ‖f A.val C.val‖ := rfl
      _ ≤ ‖f‖ * ‖A.val‖ * ‖C.val‖ := (f.le_opNorm₂ A.val C.val)
      _ ≤ ‖f‖ * 1 * 1 := by
        gcongr
        · exact A.property
        · exact C.property
      _ = ‖f‖ := by ring
  have : Nonempty {C : Matrix n n ℂ // ‖C‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  refine (le_ciSup ⟨‖f‖, Set.forall_mem_range.mpr (hbd ⟨X, hX⟩)⟩ ⟨Y, hY⟩).trans ?_
  exact le_ciSup ⟨‖f‖, Set.forall_mem_range.mpr fun A => ciSup_le (hbd A)⟩ ⟨X, hX⟩

theorem bilinOpNorm_nonneg (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) : 0 ≤ bilinOpNorm B :=
  (norm_nonneg (B 0 0)).trans (norm_bilin_le_bilinOpNorm_of_norm_le_one B (by simp) (by simp))

theorem bilinOpNorm_le (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ) {C : ℝ}
    (h : ∀ X : Matrix m m ℂ, ∀ Y : Matrix n n ℂ, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ‖B X Y‖ ≤ C) :
    bilinOpNorm B ≤ C := by
  have : Nonempty {X : Matrix m m ℂ // ‖X‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  have : Nonempty {Y : Matrix n n ℂ // ‖Y‖ ≤ 1} := ⟨⟨0, by simp⟩⟩
  exact ciSup_le fun X => ciSup_le fun Y => h X.val Y.val X.property Y.property

/-- Homogeneity bound for `bilinOpNorm`: `‖B X Y‖ ≤ bilinOpNorm B * ‖X‖ * ‖Y‖`. -/
theorem norm_bilin_le_bilinOpNorm (B : Matrix m m ℂ →ₗ[ℂ] Matrix n n ℂ →ₗ[ℂ] ℂ)
    (X : Matrix m m ℂ) (Y : Matrix n n ℂ) :
    ‖B X Y‖ ≤ bilinOpNorm B * ‖X‖ * ‖Y‖ := by
  by_cases hX : X = 0
  · simp [hX]
  by_cases hY : Y = 0
  · simp [hY]
  have hXp : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hYp : 0 < ‖Y‖ := norm_pos_iff.mpr hY
  have hbd := norm_bilin_le_bilinOpNorm_of_norm_le_one B
    (X := ((‖X‖⁻¹ : ℝ) : ℂ) • X) (Y := ((‖Y‖⁻¹ : ℝ) : ℂ) • Y)
    (by simp [norm_smul, inv_mul_cancel₀ hXp.ne'])
    (by simp [norm_smul, inv_mul_cancel₀ hYp.ne'])
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hXp), abs_of_pos (inv_pos.mpr hYp)] at hbd
  have h1 := (inv_mul_le_iff₀ hXp).mp ((inv_mul_le_iff₀ hYp).mp hbd)
  linarith

end BilinOpNorm

/-! ### Spectral threshold clamp for Hermitian matrices via `cfc` -/

section SpectralClamp

variable {m : Type*} [Fintype m] [DecidableEq m]

private theorem cfc_le_cfc_of_eigenvalues_le {f g : ℝ → ℝ} {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (hfg : ∀ i : m, f (hH.eigenvalues i) ≤ g (hH.eigenvalues i)) :
    cfc f H ≤ cfc g H :=
  (cfc_le_iff f g H (ha := hH.isSelfAdjoint)
    (hf := continuousOn_iff_continuous_domRestrict.mpr (by fun_prop))
    (hg := continuousOn_iff_continuous_domRestrict.mpr (by fun_prop))).mpr fun x hx => by
    obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
    exact hfg i

private theorem norm_cfc_le_of_eigenvalues {f : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) {H : Matrix m m ℂ}
    (hH : H.IsHermitian) (hf : ∀ i : m, |f (hH.eigenvalues i)| ≤ C) :
    ‖cfc f H‖ ≤ C :=
  norm_cfc_le hC fun x hx => by
    obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
    simpa only [Real.norm_eq_abs] using hf i

/-- Every eigenvalue of a Hermitian matrix has absolute value at most its `ℓ²` operator norm. -/
theorem abs_eigenvalues_le_opNorm {H : Matrix m m ℂ} (hH : H.IsHermitian) (i : m) :
    |hH.eigenvalues i| ≤ ‖H‖ :=
  Real.norm_eq_abs _ ▸ spectrum.norm_le_norm_of_mem (hH.eigenvalues_mem_spectrum_real i)

/-- For a Hermitian matrix `H`, `‖H‖² ≤ Re Tr(H²)`. -/
theorem norm_sq_le_trace_sq_herm {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    ‖H‖ ^ 2 ≤ (H * H).trace.re := by
  have hsq : H * H = cfc (fun t : ℝ => t ^ 2) H := by
    rw [← sq, cfc_pow_id (R := ℝ) H 2 (ha := hH.isSelfAdjoint)]
  have htr : (H * H).trace.re = ∑ j : m, hH.eigenvalues j ^ 2 := by
    rw [hsq, hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
      Matrix.trace_mul_cycle, Unitary.star_mul_self_of_mem hH.eigenvectorUnitary.property,
      Matrix.one_mul, Matrix.trace_diagonal, Complex.re_sum]
    simp only [Function.comp_apply, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
  rw [sq, ← CStarRing.norm_star_mul_self, star_eq_conjTranspose, hH.eq, htr, hsq]
  exact norm_cfc_le_of_eigenvalues (sum_nonneg fun _ _ => sq_nonneg _) hH fun i => by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (mem_univ i)

/-- For a Hermitian matrix `H` with `‖H‖ ≤ 1`, `H * H ≤ 1` in the Loewner order. -/
theorem hermitian_sq_le_one_of_norm_le_one {H : Matrix m m ℂ} (hH : H.IsHermitian)
    (hnorm : ‖H‖ ≤ 1) : H * H ≤ 1 := by
  rw [← sq, ← cfc_pow_id (R := ℝ) H 2 (ha := hH.isSelfAdjoint)]
  refine cfc_le_one _ H fun x hx => ?_
  obtain ⟨i, rfl⟩ := hH.spectrum_real_eq_range_eigenvalues ▸ hx
  have hi : |hH.eigenvalues i| ≤ 1 := (abs_eigenvalues_le_opNorm hH i).trans hnorm
  nlinarith [sq_abs (hH.eigenvalues i), abs_nonneg (hH.eigenvalues i)]

/-- Spectral clamp of a Hermitian matrix `H` at threshold `a`:
`cfc (fun t => max (-a) (min a t)) H`. -/
@[expose]
noncomputable def hermitianClamp (a : ℝ) (H : Matrix m m ℂ) : Matrix m m ℂ :=
  cfc (fun t => max (-a) (min a t)) H

/-- Spectral tail of a Hermitian matrix `H` at threshold `a`:
`cfc (fun t => t - max (-a) (min a t)) H`. -/
@[expose]
noncomputable def hermitianTail (a : ℝ) (H : Matrix m m ℂ) : Matrix m m ℂ :=
  cfc (fun t => t - max (-a) (min a t)) H

theorem hermitianClamp_add_tail (a : ℝ) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    hermitianClamp a H + hermitianTail a H = H := by
  rw [hermitianClamp, hermitianTail, ← cfc_add (hf := by fun_prop) (hg := by fun_prop)]
  simp only [add_sub_cancel, cfc_id' ℝ H (ha := hH.isSelfAdjoint)]

theorem hermitianClamp_isHermitian (a : ℝ) (H : Matrix m m ℂ) :
    (hermitianClamp a H).IsHermitian :=
  cfc_predicate _ H

theorem hermitianTail_isHermitian (a : ℝ) (H : Matrix m m ℂ) :
    (hermitianTail a H).IsHermitian :=
  cfc_predicate _ H

theorem norm_hermitianClamp_le {a : ℝ} (ha : 0 ≤ a) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    ‖hermitianClamp a H‖ ≤ a :=
  norm_cfc_le_of_eigenvalues ha hH fun i =>
    abs_le.mpr ⟨le_max_left (-a) _, max_le (by linarith) (min_le_left a _)⟩

theorem hermitianClamp_sq_le {a : ℝ} (ha : 0 ≤ a) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    hermitianClamp a H * hermitianClamp a H ≤ H * H := by
  rw [hermitianClamp, ← cfc_mul (hf := by fun_prop) (hg := by fun_prop),
    ← sq, ← cfc_pow_id (R := ℝ) H 2 (ha := hH.isSelfAdjoint)]
  refine cfc_le_cfc_of_eigenvalues_le hH fun i => ?_
  set t := hH.eigenvalues i
  have h1 : -|t| ≤ max (-a) (min a t) :=
    le_max_of_le_right (le_min (by linarith [abs_nonneg t]) (neg_abs_le t))
  have h2 : max (-a) (min a t) ≤ |t| :=
    max_le (by linarith [abs_nonneg t]) ((min_le_right a t).trans (le_abs_self t))
  nlinarith [sq_abs t]

theorem hermitianTail_sq_le {a : ℝ} (ha : 0 < a) {H : Matrix m m ℂ} (hH : H.IsHermitian) :
    hermitianTail a H * hermitianTail a H ≤ (((16 * a ^ 2)⁻¹ : ℝ) : ℂ) • (H ^ 4) := by
  rw [hermitianTail, ← cfc_mul (hf := by fun_prop) (hg := by fun_prop),
    show (((16 * a ^ 2)⁻¹ : ℝ) : ℂ) • (H ^ 4) = cfc (fun t : ℝ => (16 * a ^ 2)⁻¹ * t ^ 4) H by
      rw [cfc_const_mul (16 * a ^ 2)⁻¹ (fun t : ℝ => t ^ 4) H,
        cfc_pow_id (R := ℝ) H 4 (ha := hH.isSelfAdjoint)]
      ext i j
      simp [Complex.real_smul]]
  refine cfc_le_cfc_of_eigenvalues_le hH fun i => ?_
  set t := hH.eigenvalues i
  rw [← sq, inv_mul_eq_div, le_div_iff₀' (by positivity)]
  rcases le_total t (-a) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1]
    nlinarith [mul_nonneg (sq_nonneg (t + 2 * a))
      (show 0 ≤ t ^ 2 - 4 * a * (t + a) by nlinarith)]
  · rcases le_total a t with h2 | h2
    · rw [min_eq_left h2, max_eq_right (by linarith)]
      nlinarith [mul_nonneg (sq_nonneg (t - 2 * a))
        (show 0 ≤ t ^ 2 + 4 * a * (t - a) by nlinarith)]
    · rw [min_eq_right h2, max_eq_right h1, sub_self, zero_pow two_ne_zero, mul_zero]
      positivity

end SpectralClamp

/-! ### Noncommutative 4th-moment Khintchine inequality -/

section Khintchine

/-- Rademacher signed sum `∑ k, signVal (ε k) • A k` of a finite family of complex matrices. -/
@[expose] noncomputable def radSum {m : Type*} {r : ℕ} (A : Fin r → Matrix m m ℂ)
    (ε : Fin r → Bool) :
    Matrix m m ℂ :=
  ∑ k : Fin r, ((signVal (ε k) : ℝ) : ℂ) • A k

theorem radSum_isHermitian {m : Type*} {r : ℕ} {A : Fin r → Matrix m m ℂ}
    (hA : ∀ k, (A k).IsHermitian) (ε : Fin r → Bool) :
    (radSum A ε).IsHermitian := by
  simp only [radSum, Matrix.IsHermitian, conjTranspose_sum, conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal]
  exact sum_congr rfl fun k _ => by rw [(hA k).eq]

private theorem radSum_avg_succ {m : Type*} {r : ℕ} (A : Fin (r + 1) → Matrix m m ℂ)
    (F : Matrix m m ℂ → Matrix m m ℂ) :
    (((2 ^ (r + 1) : ℝ)⁻¹ : ℝ) : ℂ) • (∑ ε : Fin (r + 1) → Bool, F (radSum A ε)) =
      (((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) • ∑ ε : Fin r → Bool,
        ((2⁻¹ : ℝ) : ℂ) • (F (-A 0 + radSum (A ∘ Fin.succ) ε) +
          F (A 0 + radSum (A ∘ Fin.succ) ε)) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (r + 1) => Bool)) _ _ fun _ => rfl,
    Fintype.sum_prod_type_right,
    show (((2 ^ (r + 1) : ℝ)⁻¹ : ℝ) : ℂ) = (((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) * ((2⁻¹ : ℝ) : ℂ) by
      push_cast [pow_succ]
      ring, ← smul_smul]
  congr 1
  rw [← smul_sum]
  congr 1
  refine sum_congr rfl fun ε _ => ?_
  simp [Fin.consEquiv_apply, radSum, Fin.sum_univ_succ]

private theorem rademacher_quadratic_eq {m : Type*} [Fintype m] {r : ℕ}
    (A : Fin r → Matrix m m ℂ) (f : Matrix m m ℂ →ₗ[ℂ] Matrix m m ℂ) :
    (((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) • (∑ ε : Fin r → Bool, radSum A ε * f (radSum A ε)) =
      ∑ k : Fin r, A k * f (A k) := by
  induction r with
  | zero => simp [radSum]
  | succ r ih =>
    rw [radSum_avg_succ A (fun X => X * f X)]
    have hstep (X : Matrix m m ℂ) :
        ((2⁻¹ : ℝ) : ℂ) • ((-A 0 + X) * f (-A 0 + X) + (A 0 + X) * f (A 0 + X)) =
          A 0 * f (A 0) + X * f X := by
      have h2 : (-A 0 + X) * f (-A 0 + X) + (A 0 + X) * f (A 0 + X) =
          (2 : ℂ) • (A 0 * f (A 0) + X * f X) := by
        simp only [map_add, map_neg, Matrix.add_mul, Matrix.mul_add, Matrix.neg_mul, Matrix.mul_neg,
          two_smul]
        abel
      rw [h2, smul_smul]
      norm_num
    simp_rw [hstep, sum_add_distrib, smul_add]
    rw [ih (A ∘ Fin.succ), Fin.sum_univ_succ]
    congr 1
    rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
    simp

/-- Second-moment Rademacher identity:
`(2^r)⁻¹ • ∑ ε, (radSum A ε) * (radSum A ε) = ∑ k, A k * A k`. -/
theorem rademacher_second_moment_eq {m : Type*} [Fintype m] {r : ℕ}
    (A : Fin r → Matrix m m ℂ) :
    (((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) • (∑ ε : Fin r → Bool, radSum A ε * radSum A ε) =
      ∑ k : Fin r, A k * A k :=
  rademacher_quadratic_eq A LinearMap.id

private theorem rademacher_fourth_moment_expand {m : Type*} [Fintype m] [DecidableEq m] {r : ℕ}
    (A : Fin r → Matrix m m ℂ) :
    let S : Matrix m m ℂ := ∑ k : Fin r, A k * A k
    (((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) • (∑ ε : Fin r → Bool, radSum A ε ^ 4) =
      S * S + (∑ i : Fin r, ∑ j : Fin r, A i * A j * A i * A j) +
      (∑ i : Fin r, ∑ j : Fin r, A i * A j * A j * A i) -
      (2 : ℂ) • ∑ i : Fin r, A i * A i * A i * A i := by
  induction r with
  | zero => simp [radSum]
  | succ r ih =>
    intro S
    rw [radSum_avg_succ A (· ^ 4)]
    set B := A 0
    set A' : Fin r → Matrix m m ℂ := A ∘ Fin.succ
    have hstep (X : Matrix m m ℂ) :
        ((2⁻¹ : ℝ) : ℂ) • ((-B + X) ^ 4 + (B + X) ^ 4) =
          X ^ 4 + B * B * B * B + (X * X) * (B * B) + (B * B) * (X * X) +
            B * (X * X) * B + X * (B * B * X) + (X * (B * X)) * B + B * (X * (B * X)) := by
      have h2 : (-B + X) ^ 4 + (B + X) ^ 4 =
          (2 : ℂ) • (X ^ 4 + B * B * B * B + (X * X) * (B * B) + (B * B) * (X * X) +
            B * (X * X) * B + X * (B * B * X) + (X * (B * X)) * B + B * (X * (B * X))) := by
        rw [two_smul]
        noncomm_ring
      rw [h2, smul_smul]
      norm_num
    have hB4 : (((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) • (∑ _ : Fin r → Bool, B * B * B * B) =
        B * B * B * B := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      simp
    have hS2 := rademacher_second_moment_eq A'
    have hSB := rademacher_quadratic_eq A' (LinearMap.mulLeft ℂ B)
    have hSB2 := rademacher_quadratic_eq A' (LinearMap.mulLeft ℂ (B * B))
    dsimp only [LinearMap.mulLeft_apply] at hSB hSB2
    simp_rw [hstep, sum_add_distrib, smul_add]
    rw [ih A', hB4, ← sum_mul, ← mul_sum, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← sum_mul, ← mul_sum, ← Matrix.smul_mul, ← Matrix.mul_smul,
      ← sum_mul, ← Matrix.smul_mul, ← mul_sum, ← Matrix.mul_smul, hS2, hSB, hSB2]
    simp only [S, Fin.sum_univ_succ, Function.comp_apply, B, A', Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_assoc, sum_mul, mul_sum, sum_add_distrib, smul_add, two_smul]
    abel

private theorem sum_alternating_le_sum_nested {m : Type*} [Fintype m] {r : ℕ}
    {A : Fin r → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian) :
    ∑ i : Fin r, ∑ j : Fin r, A i * A j * A i * A j ≤
      ∑ i : Fin r, ∑ j : Fin r, A i * A j * A j * A i := by
  rw [Matrix.le_iff]
  set N := ∑ i : Fin r, ∑ j : Fin r, A i * A j * A j * A i
  set M := ∑ i : Fin r, ∑ j : Fin r, A i * A j * A i * A j
  have hpsd : ((2 : ℂ) • (N - M)).PosSemidef := by
    have h := Matrix.posSemidef_sum univ fun i _ => Matrix.posSemidef_sum univ fun j _ =>
      posSemidef_conjTranspose_mul_self (A i * A j - A j * A i)
    have hterm (i j : Fin r) : (A i * A j - A j * A i)ᴴ * (A i * A j - A j * A i) =
        (A j * A i * A i * A j + A i * A j * A j * A i) -
        (A j * A i * A j * A i + A i * A j * A i * A j) := by
      rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, (hA i).eq, (hA j).eq]
      noncomm_ring
    simp_rw [hterm, sum_sub_distrib, sum_add_distrib] at h
    rw [sum_comm (f := fun i j => A j * A i * A i * A j),
      sum_comm (f := fun i j => A j * A i * A j * A i)] at h
    rwa [show (N + N) - (M + M) = (2 : ℂ) • (N - M) by
      rw [two_smul]
      abel] at h
  simpa [smul_smul] using
    hpsd.smul (a := ((1 / 2 : ℝ) : ℂ)) (Complex.zero_le_real.mpr (by norm_num))

/-- **Noncommutative 4th-moment Khintchine inequality** in the Loewner order:
if `A_1, ..., A_r` are Hermitian matrices with `∑ k, A_k * A_k ≤ 1`, then
`(2^r)⁻¹ • ∑ ε, (∑ k, ε_k A_k)^4 ≤ 3 • 1`. -/
theorem rademacher_fourth_moment_le_three {m : Type*} [Fintype m] [DecidableEq m] {r : ℕ}
    {A : Fin r → Matrix m m ℂ} (hA : ∀ k, (A k).IsHermitian)
    (hsum : ∑ k : Fin r, A k * A k ≤ 1) :
    (((2 ^ r : ℝ)⁻¹ : ℝ) : ℂ) • (∑ ε : Fin r → Bool, radSum A ε ^ 4) ≤ (3 : ℂ) • 1 := by
  set S : Matrix m m ℂ := ∑ k : Fin r, A k * A k
  have hS_psd : S.PosSemidef := Matrix.posSemidef_sum univ fun k _ => by
    simpa only [(hA k).eq] using posSemidef_conjTranspose_mul_self (A k)
  rw [rademacher_fourth_moment_expand A]
  have h1 : S * S ≤ 1 := by
    rw [← sq, ← cfc_pow_id (R := ℝ) S 2 (ha := hS_psd.isHermitian.isSelfAdjoint)]
    refine cfc_le_one _ S fun x hx => ?_
    have h0 : 0 ≤ x := spectrum_nonneg_of_nonneg hS_psd.nonneg hx
    have h1' : x ≤ 1 := (le_algebraMap_iff_spectrum_le (ha := hS_psd.isHermitian.isSelfAdjoint)).mp
      (by simpa using hsum) x hx
    nlinarith
  have h2 : ∑ i : Fin r, ∑ j : Fin r, A i * A j * A j * A i ≤ 1 := by
    have heq : ∑ i : Fin r, ∑ j : Fin r, A i * A j * A j * A i = ∑ i : Fin r, A i * S * A i :=
      sum_congr rfl fun i _ => by simp only [S, mul_sum, sum_mul, Matrix.mul_assoc]
    have hleS : ∑ i : Fin r, A i * S * A i ≤ S := by
      rw [Matrix.le_iff, show S - ∑ i : Fin r, A i * S * A i =
        ∑ i : Fin r, A i * (1 - S) * (A i)ᴴ by
          simp only [S, ← sum_sub_distrib, mul_sub, sub_mul, Matrix.mul_one]
          exact sum_congr rfl fun i _ => by rw [(hA i).eq]]
      exact Matrix.posSemidef_sum univ fun i _ =>
        (Matrix.le_iff.mp hsum).mul_mul_conjTranspose_same (A i)
    exact heq ▸ hleS.trans hsum
  have h4 : (0 : Matrix m m ℂ) ≤ (2 : ℂ) • ∑ i : Fin r, A i * A i * A i * A i :=
    Matrix.nonneg_iff_posSemidef.mpr <| (Matrix.posSemidef_sum univ fun i _ => by
      simpa only [conjTranspose_mul, (hA i).eq, Matrix.mul_assoc] using
        posSemidef_conjTranspose_mul_self (A i * A i)).smul (Complex.zero_le_real.mpr (by norm_num))
  rw [show (3 : ℂ) • (1 : Matrix m m ℂ) = 1 + 1 + 1 by
    rw [show (3 : ℂ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]]
  exact (sub_le_self _ h4).trans
    (add_le_add (add_le_add h1 ((sum_alternating_le_sum_nested hA).trans h2)) h2)

end Khintchine

end Cslib.Analysis.Grothendieck
