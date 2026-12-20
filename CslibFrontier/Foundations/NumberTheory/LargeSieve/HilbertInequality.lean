/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Spectral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hilbert's Inequality (Non-Periodic and Periodic Forms)

This module provides foundational step infrastructure (toward downstream consumers and
`CslibFrontierResults/` registration tracked in `#17923`) formalizing Montgomery and Vaughan's
finite-set Hilbert inequalities (after [MontgomeryVaughan1974]; [IwaniecKowalski2004]):

* For `δ`-separated real points `λ : ι → ℝ` (`|λ r - λ t| ≥ δ > 0` for `r ≠ t`),
  `‖∑ r ∈ s, ∑ t ∈ s.erase r, u r * star (u t) / (λ r - λ t : ℂ)‖`
  is at most `π * δ⁻¹ * ∑ r ∈ s, ‖u r‖ ^ 2`.
* For `δ`-well-spaced points on `UnitAddCircle = ℝ ⧸ ℤ`
  (`dist (α r : UnitAddCircle) (α t : UnitAddCircle) ≥ δ > 0` for `r ≠ t`),
  `‖∑ r ∈ s, ∑ t ∈ s.erase r, u r * star (u t) / (Real.sin (π * (α r - α t)) : ℂ)‖`
  is at most `δ⁻¹ * ∑ r ∈ s, ‖u r‖ ^ 2`.

Both inequalities are proved through a shared Montgomery–Vaughan Hermitian-eigenvector
partial-fraction bound (via `Matrix.IsHermitian.re_star_dotProduct_cfc_mulVec`) combined with a
`Finset` separation comparison against `∑_{k ≥ 1} k⁻² = π² / 6`.

## Main results

* `Cslib.NumberTheory.LargeSieve.le_dist_unitAddCircle_iff`: integer-shift characterization of
  `δ ≤ dist (x : UnitAddCircle) (y : UnitAddCircle)`.
* `Cslib.NumberTheory.LargeSieve.sin_pi_mul_sub_ne_zero`: nonvanishing of `sin (π * (x - y))` for
  points separated on `UnitAddCircle`.
* `Cslib.NumberTheory.LargeSieve.complex_norm_sq_sum`: diagonal plus off-diagonal expansion of
  `((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ)`.
* `Cslib.NumberTheory.LargeSieve.hilbert_inequality`: foundational step toward `#17923` for the
  non-periodic Hilbert inequality with constant `π * δ⁻¹`.
* `Cslib.NumberTheory.LargeSieve.periodic_hilbert_inequality`: foundational step toward `#17923`
  for the periodic Hilbert inequality with constant `δ⁻¹`.

## References

* [H. Iwaniec and E. Kowalski, *Analytic Number Theory*][IwaniecKowalski2004]
* [H. L. Montgomery and R. C. Vaughan, *Hilbert's Inequality*][MontgomeryVaughan1974]
-/

public section

namespace Cslib.NumberTheory.LargeSieve

open scoped BigOperators
open Finset Matrix

/-! ### Unit circle separation and shared complex norm-square helpers -/

/-- `δ ≤ dist (x : UnitAddCircle) (y : UnitAddCircle)` holds if and only if every integer shift
`|x - y - k|` is at least `δ`. -/
theorem le_dist_unitAddCircle_iff (x y δ : ℝ) :
    δ ≤ dist (x : UnitAddCircle) (y : UnitAddCircle) ↔ ∀ k : ℤ, δ ≤ |x - y - k| := by
  rw [dist_eq_norm, ← AddCircle.coe_sub, QuotientAddGroup.le_norm_iff]
  refine ⟨fun h k => h (x - y - k) (by
    rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg, ← zsmul_one k,
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, neg_zero, add_zero]), fun h m hm => ?_⟩
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hm)
  rw [zsmul_eq_mul, mul_one] at hk
  simpa [show m = x - y - k by linarith] using h k

/-- If `x` and `y` have positive distance on `UnitAddCircle`, then `sin (π * (x - y)) ≠ 0`. -/
theorem sin_pi_mul_sub_ne_zero {x y δ : ℝ} (hδ : 0 < δ)
    (hxy : δ ≤ dist (x : UnitAddCircle) (y : UnitAddCircle)) :
    Real.sin (Real.pi * (x - y)) ≠ 0 := fun hsin => by
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have h := (le_dist_unitAddCircle_iff x y δ).mp hxy k
  rw [mul_left_cancel₀ Real.pi_ne_zero (by linarith : Real.pi * (x - y) = Real.pi * k),
    sub_self, abs_zero] at h
  linarith

/-- Diagonal plus off-diagonal expansion of `((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ)`. -/
theorem complex_norm_sq_sum {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ) :
    ((‖∑ i ∈ s, f i‖ ^ 2 : ℝ) : ℂ) =
      ∑ i ∈ s, ((‖f i‖ ^ 2 : ℝ) : ℂ) + ∑ i ∈ s, ∑ j ∈ s.erase i, f i * star (f j) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, Finset.sum_mul]
  simp_rw [star_sum, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.add_sum_erase s _ hi, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]

/-! ### Trigonometric and separation summation bounds -/

private lemma sq_mul_one_add_two_cos_le_three_sin_sq {t : ℝ} (ht0 : 0 ≤ t)
    (ht : t ≤ Real.pi / 2) :
    t ^ 2 * (1 + 2 * Real.cos t) ≤ 3 * Real.sin t ^ 2 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  let u : ℝ := t / 2
  let s : ℝ := Real.sin u
  let s₀ : ℝ := u - u ^ 3 / 6
  have hu_def : t = 2 * u := by dsimp only [u]; ring
  have hu1 : u < 1 := by linarith [Real.pi_lt_four]
  have hs_gt : s₀ < s := Real.sin_gt_sub_cube (by linarith)
  have hs_sq : s ^ 2 ≤ 1 / 2 := by
    linarith [Real.cos_nonneg_of_mem_Icc (x := 2 * u) ⟨by linarith [Real.pi_pos], by linarith⟩,
      Real.cos_two_mul' u, Real.sin_sq_add_cos_sq u]
  have hs₀_sq : s₀ ^ 2 ≤ s ^ 2 := by
    have : 0 ≤ u - u ^ 3 / 6 := by nlinarith [sq_nonneg u]
    nlinarith [show s₀ = u - u ^ 3 / 6 from rfl]
  have hid : 3 * Real.sin t ^ 2 - t ^ 2 * (1 + 2 * Real.cos t) =
      4 * ((s ^ 2 - s₀ ^ 2) * (3 + 4 * u ^ 2 - 3 * (s ^ 2 + s₀ ^ 2)) +
        u ^ 6 * ((3 / 4 - 7 / 18 * u ^ 2) + u ^ 4 * (1 / 18 - 1 / 432 * u ^ 2))) := by
    rw [hu_def, Real.sin_two_mul, Real.cos_two_mul, mul_pow, mul_pow, Real.cos_sq' u]
    dsimp only [s, s₀]
    ring
  have hpoly : 0 ≤ u ^ 6 * ((3 / 4 - 7 / 18 * u ^ 2) + u ^ 4 * (1 / 18 - 1 / 432 * u ^ 2)) :=
    mul_nonneg (by positivity)
      (add_nonneg (by nlinarith) (mul_nonneg (by positivity) (by nlinarith)))
  nlinarith

private lemma sum_le_sum_nat_mul_of_separated {ι : Type*} (A : Finset ι) (g : ι → ℝ)
    (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hg_lb : ∀ r ∈ A, δ ≤ g r)
    (hg_sep : ∀ r₁ ∈ A, ∀ r₂ ∈ A, r₁ ≠ r₂ → δ ≤ |g r₁ - g r₂|)
    (hf_anti : ∀ ⦃x y⦄, δ ≤ x → x ≤ y → f y ≤ f x) :
    ∑ r ∈ A, f (g r) ≤ ∑ j ∈ Finset.range A.card, f (((j : ℝ) + 1) * δ) := by
  classical
  induction hcard : A.card generalizing A g f with
  | zero => simp [Finset.card_eq_zero.mp hcard]
  | succ m ih =>
    obtain ⟨r₀, hr₀, hmin⟩ := A.exists_min_image g (Finset.card_pos.mp (by omega))
    have hih := ih (A.erase r₀) (fun r => g r - δ) (fun x => f (x + δ))
      (fun r hr => by
        obtain ⟨hne, hrA⟩ := Finset.mem_erase.mp hr
        linarith [hg_lb r₀ hr₀, (abs_of_nonneg (sub_nonneg.mpr (hmin r hrA))) ▸
          hg_sep r hrA r₀ hr₀ hne])
      (fun r₁ hr₁ r₂ hr₂ hne => by
        simpa [sub_sub_sub_cancel_right] using
          hg_sep r₁ (Finset.mem_erase.mp hr₁).2 r₂ (Finset.mem_erase.mp hr₂).2 hne)
      (fun _ _ hx hxy => hf_anti (by linarith) (by linarith))
      (by simp [Finset.card_erase_of_mem hr₀, hcard])
    rw [← Finset.add_sum_erase A _ hr₀, Finset.sum_range_succ', add_comm]
    exact add_le_add (by simpa [sub_add_cancel, add_mul, add_assoc] using hih)
      (by simpa using hf_anti le_rfl (hg_lb r₀ hr₀))

private lemma sum_inv_sq_le_pi_sq_div_six_of_separated {ι : Type*} (A : Finset ι) (g : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hg_lb : ∀ r ∈ A, δ ≤ g r)
    (hg_sep : ∀ r₁ ∈ A, ∀ r₂ ∈ A, r₁ ≠ r₂ → δ ≤ |g r₁ - g r₂|) :
    ∑ r ∈ A, (g r ^ 2)⁻¹ ≤ Real.pi ^ 2 / (6 * δ ^ 2) := by
  have h1 := sum_le_sum_nat_mul_of_separated A g (fun x => (x ^ 2)⁻¹) hδ hg_lb hg_sep
    (fun x y hx hxy =>
      inv_anti₀ (pow_pos (hδ.trans_le hx) 2) (pow_le_pow_left₀ (by linarith) hxy 2))
  have hnat : ∑ j ∈ Finset.range A.card, (((j : ℝ) + 1) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
    have hle := hasSum_zeta_two.summable.sum_le_tsum ((Finset.range A.card).image (· + 1))
      (fun _ _ => by positivity)
    rw [Finset.sum_image (fun _ _ _ _ h => by omega), hasSum_zeta_two.tsum_eq] at hle
    simpa [one_div] using hle
  exact ((by simpa [Finset.mul_sum, mul_pow, mul_inv, mul_comm] using h1 :
      ∑ r ∈ A, (g r ^ 2)⁻¹ ≤ (δ ^ 2)⁻¹ * ∑ j ∈ Finset.range A.card, (((j : ℝ) + 1) ^ 2)⁻¹).trans
    (mul_le_mul_of_nonneg_left hnat (by positivity))).trans_eq (by ring)

private lemma sum_inv_sq_le_of_separated {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (lam : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ |lam r - lam t|) {t : ι} (ht : t ∈ s) :
    ∑ r ∈ s.erase t, ((lam r - lam t) ^ 2)⁻¹ ≤ Real.pi ^ 2 / (3 * δ ^ 2) := by
  have hhalf (A : Finset ι) (hA : A ⊆ s.erase t) (σ : ℝ) (hσ : |σ| = 1)
      (hnn : ∀ r ∈ A, 0 ≤ σ * (lam r - lam t)) :
      ∑ r ∈ A, ((lam r - lam t) ^ 2)⁻¹ ≤ Real.pi ^ 2 / (6 * δ ^ 2) :=
    (Finset.sum_congr rfl fun _ _ => by
      rw [mul_pow, ← sq_abs σ, hσ, one_pow, one_mul]).symm.trans_le <|
      sum_inv_sq_le_pi_sq_div_six_of_separated A (fun r => σ * (lam r - lam t)) hδ
        (fun r hr => by
          obtain ⟨hne, hrs⟩ := Finset.mem_erase.mp (hA hr)
          rw [← abs_of_nonneg (hnn r hr), abs_mul, hσ, one_mul]
          exact hsep r hrs t ht hne)
        fun r₁ hr₁ r₂ hr₂ hne => by
          rw [show σ * (lam r₁ - lam t) - σ * (lam r₂ - lam t) = σ * (lam r₁ - lam r₂) by ring,
            abs_mul, hσ, one_mul]
          exact hsep r₁ (Finset.mem_erase.mp (hA hr₁)).2 r₂ (Finset.mem_erase.mp (hA hr₂)).2 hne
  rw [← Finset.sum_filter_add_sum_filter_not (s.erase t) (fun r => lam t < lam r)]
  exact (add_le_add
    (hhalf _ (Finset.filter_subset _ _) 1 abs_one fun _ hr =>
      by linarith [(Finset.mem_filter.mp hr).right])
    (hhalf _ (Finset.filter_subset _ _) (-1) (by norm_num) fun _ hr => by
      linarith [not_lt.mp (Finset.mem_filter.mp hr).2])).trans_eq (by ring)

private lemma trig_kernel_le_inv_dist_sq {x y δ : ℝ} (hδ : 0 < δ)
    (hy_lb : δ ≤ dist (x : UnitAddCircle) (y : UnitAddCircle)) :
    (1 + 2 * |Real.cos (Real.pi * (x - y))|) / Real.sin (Real.pi * (x - y)) ^ 2 ≤
      3 / (Real.pi ^ 2 * dist (x : UnitAddCircle) (y : UnitAddCircle) ^ 2) := by
  let k : ℤ := round (x - y)
  let d : ℝ := (x - y) - k
  let z : ℝ := dist (x : UnitAddCircle) (y : UnitAddCircle)
  have hz_eq : z = |d| := by
    simp only [z, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq, d, k]
  have hz_pos : 0 < z := hδ.trans_le hy_lb
  have hz_half : z ≤ 1 / 2 := by
    simpa [z, dist_eq_norm, AddCircle.coe_sub] using
      AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := ((x - y : ℝ) : UnitAddCircle))
  have hdiff : Real.pi * (x - y) = Real.pi * d + (k : ℤ) * Real.pi := by ring
  have hsign : |(-1 : ℝ) ^ k| = 1 := by simp [abs_zpow]
  have hsin_eq : Real.sin (Real.pi * (x - y)) ^ 2 = Real.sin (Real.pi * z) ^ 2 := by
    rw [hdiff, Real.sin_add_int_mul_pi, mul_pow, ← sq_abs ((-1 : ℝ) ^ k), hsign, one_pow, one_mul,
      hz_eq]
    rcases le_or_gt 0 d with hd | hd <;> simp [abs_of_nonneg, abs_of_neg, hd]
  have hcos_eq : |Real.cos (Real.pi * (x - y))| = Real.cos (Real.pi * z) := by
    rw [hdiff, Real.cos_add_int_mul_pi, abs_mul, hsign, one_mul, ← Real.cos_abs (Real.pi * d),
      abs_mul, abs_of_pos Real.pi_pos, ← hz_eq,
      abs_of_nonneg (Real.cos_nonneg_of_mem_Icc
        ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩)]
  rw [hsin_eq, hcos_eq, div_le_div_iff₀ (pow_pos (Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by nlinarith [Real.pi_pos])) 2) (by positivity)]
  nlinarith [sq_mul_one_add_two_cos_le_three_sin_sq (by positivity : 0 ≤ Real.pi * z)
    (by nlinarith [Real.pi_pos])]

private lemma sum_trig_kernel_le_of_circleSeparated {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ dist (α r : UnitAddCircle) (α t : UnitAddCircle))
    {t : ι} (ht : t ∈ s) :
    ∑ r ∈ s.erase t, (1 + 2 * |Real.cos (Real.pi * (α r - α t))|) /
        Real.sin (Real.pi * (α r - α t)) ^ 2 ≤
      δ⁻¹ ^ 2 := by
  let lam : ι → ℝ := fun r => (α r - α t) - round (α r - α t)
  have hlam_t : lam t = 0 := by simp [lam, round_zero]
  have hlam_sep : ∀ r₁ ∈ s, ∀ r₂ ∈ s, r₁ ≠ r₂ → δ ≤ |lam r₁ - lam r₂| := fun r₁ hr₁ r₂ hr₂ hne => by
    rw [show lam r₁ - lam r₂ =
      (α r₁ - α r₂) - ((round (α r₁ - α t) - round (α r₂ - α t) : ℤ) : ℝ) by
      simp only [lam, Int.cast_sub]; ring]
    exact (le_dist_unitAddCircle_iff (α r₁) (α r₂) δ).mp (hsep r₁ hr₁ r₂ hr₂ hne) _
  calc _ ≤ (3 / Real.pi ^ 2) * ∑ r ∈ s.erase t, ((lam r - lam t) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have hdist :
            (lam r - lam t) ^ 2 = dist (α r : UnitAddCircle) (α t : UnitAddCircle) ^ 2 := by
          rw [← sq_abs, hlam_t, sub_zero, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
        simpa only [hdist, div_eq_mul_inv, mul_inv, mul_assoc] using
          trig_kernel_le_inv_dist_sq hδ
            (hsep r (Finset.mem_erase.mp hr).2 t ht (Finset.mem_erase.mp hr).1)
    _ ≤ (3 / Real.pi ^ 2) * (Real.pi ^ 2 / (3 * δ ^ 2)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sq_le_of_separated s lam hδ hlam_sep ht) (by positivity)
    _ = δ⁻¹ ^ 2 := by field_simp [Real.pi_ne_zero, hδ.ne']

/-! ### Shared Hermitian spectral bound via partial fractions -/

private lemma hermitian_quadForm_le_of_eig_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (heig : ∀ k : n, (hA.eigenvalues k) ^ 2 ≤ B ^ 2) (v : n → ℂ) :
    ‖star v ⬝ᵥ (A *ᵥ v)‖ ≤ B * ∑ r : n, ‖v r‖ ^ 2 := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have him : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := Complex.conj_eq_iff_im.mp <| by
    change star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v)
    rw [← star_dotProduct, star_mulVec, hA.eq, dotProduct_mulVec]
  have hspec := cfc_id ℝ _ hA.isSelfAdjoint ▸ hA.re_star_dotProduct_cfc_mulVec id v
  rw [← Complex.re_add_im (star v ⬝ᵥ (A *ᵥ v)), him, Complex.ofReal_zero, zero_mul, add_zero,
    Complex.norm_real, Real.norm_eq_abs,
    show (star v ⬝ᵥ (A *ᵥ v)).re = RCLike.re (star v ⬝ᵥ (A *ᵥ v)) from rfl, hspec]
  calc |∑ i : n, hA.eigenvalues i * ‖(Uᴴ *ᵥ v) i‖ ^ 2|
      ≤ ∑ i : n, |hA.eigenvalues i| * ‖(Uᴴ *ᵥ v) i‖ ^ 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun i _ => by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(Uᴴ *ᵥ v) i‖)]
    _ ≤ ∑ i : n, B * ‖(Uᴴ *ᵥ v) i‖ ^ 2 := Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_right (abs_le.mpr (abs_le_of_sq_le_sq' (heig i) hB)) (sq_nonneg _)
    _ = B * ∑ r : n, ‖v r‖ ^ 2 := by
        rw [← Finset.mul_sum, sum_norm_sq_isometry_mulVec
          ((conjTranspose_conjTranspose U).symm ▸ Unitary.coe_mul_star_self hA.eigenvectorUnitary)
          v, re_star_dotProduct_self]

private lemma triple_sum_partialFraction_re {n : Type*} [Fintype n] [DecidableEq n]
    (K C : n → n → ℝ) (hK_skew : ∀ r t, K r t = -K t r)
    (hpf : ∀ r t₁ t₂, r ≠ t₁ → r ≠ t₂ → t₁ ≠ t₂ →
      (K r t₁ * K r t₂)⁻¹ = (K t₁ t₂)⁻¹ * (C r t₁ / K r t₁ - C r t₂ / K r t₂))
    (w : n → ℂ) (μ : ℝ)
    (hw : ∀ r : n, (μ : ℂ) * Complex.I * w r = ∑ t ∈ Finset.univ.erase r, w t / (K r t : ℂ)) :
    (∑ r : n, ∑ t₁ ∈ Finset.univ.erase r, ∑ t₂ ∈ (Finset.univ.erase r).erase t₁,
        (w t₁ * star (w t₂)) / ((K r t₁ : ℂ) * (K r t₂ : ℂ))).re =
      2 * ∑ r : n, ∑ t ∈ Finset.univ.erase r,
        (w t * star (w r)).re * C r t / (K r t) ^ 2 := by
  let f (r t₁ t₂ : n) : ℂ := (w t₁ * star (w t₂)) * ((C r t₁ : ℂ) / (K r t₁ : ℂ)) / (K t₁ t₂ : ℂ)
  have hPQ : ∑ r : n, ∑ t₁ ∈ Finset.univ.erase r, ∑ t₂ ∈ (Finset.univ.erase r).erase t₁,
      (w t₁ * star (w t₂)) / ((K r t₁ : ℂ) * (K r t₂ : ℂ)) =
      (∑ r : n, ∑ t₁ ∈ Finset.univ.erase r, ∑ t₂ ∈ (Finset.univ.erase r).erase t₁, f r t₁ t₂) +
      star (∑ r : n, ∑ t₁ ∈ Finset.univ.erase r,
        ∑ t₂ ∈ (Finset.univ.erase r).erase t₁, f r t₁ t₂) := by
    rw [star_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp_rw [star_sum]
    rw [Finset.sum_comm' (t' := Finset.univ.erase r) (s' := (Finset.univ.erase r).erase)
        (f := fun t₁ t₂ => star (f r t₁ t₂)) (fun _ _ => by simp only [Finset.mem_erase]; tauto),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t₁ ht₁ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t₂ ht₂ => ?_
    have hpf_c : ((K r t₁ : ℂ) * (K r t₂ : ℂ))⁻¹ =
        (K t₁ t₂ : ℂ)⁻¹ * ((C r t₁ : ℂ) / (K r t₁ : ℂ) - (C r t₂ : ℂ) / (K r t₂ : ℂ)) := by
      exact_mod_cast hpf r t₁ t₂ (Finset.mem_erase.mp ht₁).1.symm
        (Finset.mem_erase.mp (Finset.mem_erase.mp ht₂).2).1.symm (Finset.mem_erase.mp ht₂).1.symm
    have hskew : (K t₂ t₁ : ℂ) = -(K t₁ t₂ : ℂ) := by exact_mod_cast hK_skew t₂ t₁
    simp only [f, div_eq_mul_inv, hpf_c, star_mul, star_inv₀, Complex.star_def, map_neg,
      Complex.conj_ofReal, hskew, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [hPQ, Complex.add_re, Complex.star_def, Complex.conj_re, ← two_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun r _ => (Complex.re_sum _ _).trans <|
    Finset.sum_congr rfl fun t₁ ht₁ => ?_
  have hconj : -(μ : ℂ) * Complex.I * star (w t₁) =
      ∑ t₂ ∈ Finset.univ.erase t₁, star (w t₂) / (K t₁ t₂ : ℂ) := by
    simpa only [map_mul, map_sum, map_div₀, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_mul] using congrArg star (hw t₁)
  have hinner : ∑ t₂ ∈ (Finset.univ.erase r).erase t₁, f r t₁ t₂ =
      (w t₁ * ((C r t₁ / K r t₁ : ℝ) : ℂ)) *
        (-(μ : ℂ) * Complex.I * star (w t₁) + star (w r) / (K r t₁ : ℂ)) := by
    rw [Finset.erase_right_comm, show ∑ t₂ ∈ (Finset.univ.erase t₁).erase r, f r t₁ t₂ =
        (w t₁ * ((C r t₁ / K r t₁ : ℝ) : ℂ)) *
          ∑ t₂ ∈ (Finset.univ.erase t₁).erase r, star (w t₂) / (K t₁ t₂ : ℂ) by
      rw [Finset.mul_sum, Complex.ofReal_div]
      exact Finset.sum_congr rfl fun _ _ => by dsimp only [f]; ring,
      Finset.sum_erase_eq_sub
        (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp ht₁).1.symm, Finset.mem_univ _⟩),
      ← hconj, show (K t₁ r : ℂ) = -(K r t₁ : ℂ) by exact_mod_cast hK_skew t₁ r]
    ring
  rw [hinner]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.star_def, Complex.conj_re,
    Complex.conj_im, Complex.neg_re, Complex.neg_im, Complex.div_ofReal_re, Complex.div_ofReal_im]
  ring

private lemma eig_sq_le_of_partialFraction {n : Type*} [Fintype n] [DecidableEq n]
    (K C : n → n → ℝ) (hK_skew : ∀ r t, K r t = -K t r)
    (hC_symm : ∀ r t, C r t = C t r)
    (hpf : ∀ r t₁ t₂, r ≠ t₁ → r ≠ t₂ → t₁ ≠ t₂ →
      (K r t₁ * K r t₂)⁻¹ = (K t₁ t₂)⁻¹ * (C r t₁ / K r t₁ - C r t₂ / K r t₂))
    {B : ℝ} (hrow : ∀ r : n, ∑ t ∈ Finset.univ.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 ≤ B ^ 2)
    {w : n → ℂ} {μ : ℝ} (hw_ne : 0 < ∑ r : n, ‖w r‖ ^ 2)
    (hw : ∀ r : n, (μ : ℂ) * Complex.I * w r = ∑ t ∈ Finset.univ.erase r, w t / (K r t : ℂ)) :
    μ ^ 2 ≤ B ^ 2 := by
  have hdiag : μ ^ 2 * ∑ r : n, ‖w r‖ ^ 2 =
      ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w t‖ ^ 2 / (K r t) ^ 2 +
        2 * ∑ r : n, ∑ t ∈ Finset.univ.erase r, (w t * star (w r)).re * C r t / (K r t) ^ 2 :=
    calc μ ^ 2 * ∑ r : n, ‖w r‖ ^ 2
        = (∑ r : n, ((‖∑ t ∈ Finset.univ.erase r, w t / (K r t : ℂ)‖ ^ 2 : ℝ) : ℂ)).re := by
          rw [Complex.re_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun r _ => by
            rw [← hw r, Complex.ofReal_re, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
              mul_one, Real.norm_eq_abs, mul_pow, sq_abs]
      _ = _ := by
          simp_rw [complex_norm_sq_sum, Finset.sum_add_distrib, Complex.add_re]
          rw [(congrArg Complex.re <| Finset.sum_congr rfl fun r _ =>
              Finset.sum_congr rfl fun t₁ _ =>
            Finset.sum_congr rfl fun t₂ _ => by
              simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]; ring).trans
            (triple_sum_partialFraction_re K C hK_skew hpf w μ hw)]
          simp only [Complex.re_sum, Complex.ofReal_re, norm_div, Complex.norm_real,
            Real.norm_eq_abs, div_pow, sq_abs]
  have hswap (F : n → n → ℝ) (hF : ∀ r t, F r t = F t r) :
      ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w t‖ ^ 2 * F r t / (K r t) ^ 2 =
      ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w r‖ ^ 2 * F r t / (K r t) ^ 2 :=
    (Finset.sum_comm' fun _ _ => by simp only [Finset.mem_erase]; tauto).trans <|
      Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun t _ => by rw [hK_skew t r, neg_sq, hF t r]
  refine le_of_mul_le_mul_right ?_ hw_ne
  calc μ ^ 2 * ∑ r : n, ‖w r‖ ^ 2
      = ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w r‖ ^ 2 / (K r t) ^ 2 +
          2 * ∑ r : n, ∑ t ∈ Finset.univ.erase r, (w t * star (w r)).re * C r t / (K r t) ^ 2 := by
        rw [hdiag, show ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w t‖ ^ 2 / (K r t) ^ 2 = _ from by
          simpa only [mul_one] using hswap (fun _ _ => 1) fun _ _ => rfl]
    _ ≤ ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w r‖ ^ 2 / (K r t) ^ 2 +
          ∑ r : n, ∑ t ∈ Finset.univ.erase r, (‖w t‖ ^ 2 + ‖w r‖ ^ 2) * |C r t| / (K r t) ^ 2 := by
        refine add_le_add le_rfl ?_
        simp_rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun t _ => ?_
        have hre : |(w t * star (w r)).re| ≤ ‖w t‖ * ‖w r‖ := by
          simpa [norm_mul, Complex.norm_conj] using Complex.abs_re_le_norm (w t * star (w r))
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by
          nlinarith [abs_le.mp hre, le_abs_self (C r t), neg_abs_le (C r t),
            two_mul_le_add_sq ‖w t‖ ‖w r‖]) (sq_nonneg _)
    _ = ∑ r : n, ‖w r‖ ^ 2 * ∑ t ∈ Finset.univ.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 := by
        simp_rw [Finset.mul_sum]
        simp only [add_mul, add_div, Finset.sum_add_distrib]
        rw [hswap (fun r t => |C r t|) (fun r t => by rw [hC_symm r t])]
        simp_rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
    _ ≤ ∑ r : n, ‖w r‖ ^ 2 * B ^ 2 :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hrow r) (sq_nonneg _)
    _ = B ^ 2 * ∑ r : n, ‖w r‖ ^ 2 := by rw [← Finset.sum_mul, mul_comm]

private lemma hermitian_quadForm_le_of_partialFraction {n : Type*} [Fintype n] [DecidableEq n]
    (K C : n → n → ℝ) (hK_skew : ∀ r t, K r t = -K t r)
    (hC_symm : ∀ r t, C r t = C t r)
    (hpf : ∀ r t₁ t₂, r ≠ t₁ → r ≠ t₂ → t₁ ≠ t₂ →
      (K r t₁ * K r t₂)⁻¹ = (K t₁ t₂)⁻¹ * (C r t₁ / K r t₁ - C r t₂ / K r t₂))
    {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ r : n, ∑ t ∈ Finset.univ.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 ≤ B ^ 2)
    (u : n → ℂ) :
    ‖∑ r : n, ∑ t ∈ Finset.univ.erase r, u r * star (u t) / (K r t : ℂ)‖ ≤
      B * ∑ r : n, ‖u r‖ ^ 2 := by
  let A : Matrix n n ℂ := Matrix.of fun r t => if r = t then 0 else (Complex.I * (K r t : ℂ))⁻¹
  have hA : A.IsHermitian := by
    ext r t
    by_cases hrt : t = r
    · simp [A, hrt]
    · have hskew : (K t r : ℂ) = -(K r t : ℂ) := by exact_mod_cast hK_skew t r
      simp only [Matrix.conjTranspose_apply, A, Matrix.of_apply, ite_eq_right (Ne.symm hrt),
        ite_eq_right hrt, star_inv₀, star_mul, RCLike.star_def, Complex.conj_I, hskew, map_neg,
        Complex.conj_ofReal]
      ring_nf
  have hAv (v : n → ℂ) (r : n) :
      (A *ᵥ v) r = (Complex.I)⁻¹ * ∑ t ∈ Finset.univ.erase r, v t / (K r t : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, Finset.mul_sum]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r), ite_eq_left rfl, zero_mul,
      zero_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [ite_eq_right (Finset.mem_erase.mp ht).1.symm]
    ring
  have heig (k : n) : (hA.eigenvalues k) ^ 2 ≤ B ^ 2 :=
    eig_sq_le_of_partialFraction K C hK_skew hC_symm hpf hrow (w := ⇑(hA.eigenvectorBasis k))
      (by
        rw [← EuclideanSpace.norm_sq_eq, hA.eigenvectorBasis.orthonormal.1 k]
        norm_num)
      fun r => by
        have hmul := congrArg (Complex.I * ·) (congrFun (hA.mulVec_eigenvectorBasis k) r)
        rw [hAv, Pi.smul_apply, Complex.real_smul, ← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero,
          one_mul] at hmul
        rw [hmul]
        ring
  have hEq : star (fun r => star (u r)) ⬝ᵥ (A *ᵥ (fun r => star (u r))) =
      (Complex.I)⁻¹ * ∑ r : n, ∑ t ∈ Finset.univ.erase r, u r * star (u t) / (K r t : ℂ) := by
    simp only [dotProduct, Pi.star_apply, star_star, hAv, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring
  simpa only [hEq, norm_mul, norm_inv, Complex.norm_I, inv_one, one_mul, norm_star] using
    hermitian_quadForm_le_of_eig_sq hA hB heig (fun r => star (u r))

private lemma sum_univ_erase_coe {ι α : Type*} [DecidableEq ι] [AddCommMonoid α]
    (s : Finset ι) (r : s) (f : ι → α) :
    ∑ t ∈ Finset.univ.erase r, f t.val = ∑ t ∈ s.erase r.val, f t := by
  rw [← Finset.filter_ne', ← Finset.filter_ne', Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_coe_sort s]
  exact Finset.sum_congr rfl fun t _ => by simp only [ne_eq, Subtype.coe_inj]

private lemma hermitian_quadForm_finset_le_of_partialFraction {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (K C : ι → ι → ℝ) (hK_skew : ∀ r t, K r t = -K t r)
    (hC_symm : ∀ r t, C r t = C t r)
    (hpf : ∀ r ∈ s, ∀ t₁ ∈ s, ∀ t₂ ∈ s, r ≠ t₁ → r ≠ t₂ → t₁ ≠ t₂ →
      (K r t₁ * K r t₂)⁻¹ = (K t₁ t₂)⁻¹ * (C r t₁ / K r t₁ - C r t₂ / K r t₂))
    {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ r ∈ s, ∑ t ∈ s.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 ≤ B ^ 2)
    (u : ι → ℂ) :
    ‖∑ r ∈ s, ∑ t ∈ s.erase r, u r * star (u t) / (K r t : ℂ)‖ ≤
      B * ∑ r ∈ s, ‖u r‖ ^ 2 := by
  have hbound := hermitian_quadForm_le_of_partialFraction (fun r t : s => K r.val t.val)
    (fun r t : s => C r.val t.val) (fun r t => hK_skew r.val t.val)
    (fun r t => hC_symm r.val t.val)
    (fun r t₁ t₂ h1 h2 h3 => hpf r.val r.property t₁.val t₁.property t₂.val t₂.property
      (Subtype.coe_ne_coe.mpr h1) (Subtype.coe_ne_coe.mpr h2) (Subtype.coe_ne_coe.mpr h3))
    hB (fun r => by
      rw [sum_univ_erase_coe s r (fun t => (1 + 2 * |C r.val t|) / (K r.val t) ^ 2)]
      exact hrow r.val r.property) (fun r => u r.val)
  simpa only [← Finset.sum_coe_sort s, ← sum_univ_erase_coe s] using hbound

/-! ### Main theorems -/

/-- Foundational step toward `#17923` (after [MontgomeryVaughan1974]; [IwaniecKowalski2004];
primary-source check and `CslibFrontierResults/` registration tracked in `#17923`): non-periodic
Hilbert inequality for `δ`-separated real points `λ r` (`|λ r - λ t| ≥ δ > 0` for `r ≠ t`),
giving constant `π * δ⁻¹`. -/
theorem hilbert_inequality {ι : Type*} [DecidableEq ι] (s : Finset ι) (lam : ι → ℝ)
    (u : ι → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ |lam r - lam t|) :
    ‖∑ r ∈ s, ∑ t ∈ s.erase r, u r * star (u t) / ((lam r - lam t : ℝ) : ℂ)‖ ≤
      Real.pi * δ⁻¹ * ∑ r ∈ s, ‖u r‖ ^ 2 := by
  have hne (r : ι) (hr : r ∈ s) (t : ι) (ht : t ∈ s) (h : r ≠ t) : lam r - lam t ≠ 0 :=
    fun heq => hδ.not_ge (by simpa [heq] using hsep r hr t ht h)
  refine hermitian_quadForm_finset_le_of_partialFraction s (fun r t => lam r - lam t) (fun _ _ => 1)
    (fun _ _ => by ring) (fun _ _ => rfl) (fun r hr t₁ ht₁ t₂ ht₂ h1 h2 h3 => ?_)
    (by positivity) (fun r hr => ?_) u
  · field_simp [hne r hr t₁ ht₁ h1, hne r hr t₂ ht₂ h2, hne t₁ ht₁ t₂ ht₂ h3]
    ring
  · exact ((Finset.sum_congr rfl fun t _ => by
        rw [abs_one, show (lam r - lam t) ^ 2 = (lam t - lam r) ^ 2 by ring]
        ring :
        ∑ t ∈ s.erase r, (1 + 2 * |(1 : ℝ)|) / (lam r - lam t) ^ 2 =
          ∑ t ∈ s.erase r, 3 * ((lam t - lam r) ^ 2)⁻¹).trans_le <|
      (Finset.mul_sum ..).symm.trans_le <|
        mul_le_mul_of_nonneg_left (sum_inv_sq_le_of_separated s lam hδ hsep hr)
          (by norm_num)).trans_eq (by field_simp [hδ.ne'])

/-- Foundational step toward `#17923` (after [MontgomeryVaughan1974]; [IwaniecKowalski2004];
primary-source check and `CslibFrontierResults/` registration tracked in `#17923`): periodic
Hilbert inequality for points `α r` separated by `δ > 0` on `UnitAddCircle = ℝ ⧸ ℤ`, giving
constant `δ⁻¹`. -/
theorem periodic_hilbert_inequality {ι : Type*} [DecidableEq ι] (s : Finset ι) (α : ι → ℝ)
    (u : ι → ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ dist (α r : UnitAddCircle) (α t : UnitAddCircle)) :
    ‖∑ r ∈ s, ∑ t ∈ s.erase r,
        u r * star (u t) / (Real.sin (Real.pi * (α r - α t)) : ℂ)‖ ≤
      δ⁻¹ * ∑ r ∈ s, ‖u r‖ ^ 2 := by
  refine hermitian_quadForm_finset_le_of_partialFraction s
    (fun r t => Real.sin (Real.pi * (α r - α t))) (fun r t => Real.cos (Real.pi * (α r - α t)))
    (fun r t => by rw [← Real.sin_neg]; congr 1; ring)
    (fun r t => by rw [← Real.cos_neg]; congr 1; ring)
    (fun r hr t₁ ht₁ t₂ ht₂ h1 h2 h3 => ?_) (by positivity) (fun r hr => ?_) u
  · field_simp [sin_pi_mul_sub_ne_zero hδ (hsep r hr t₁ ht₁ h1),
      sin_pi_mul_sub_ne_zero hδ (hsep r hr t₂ ht₂ h2),
      sin_pi_mul_sub_ne_zero hδ (hsep t₁ ht₁ t₂ ht₂ h3)]
    rw [show Real.pi * (α t₁ - α t₂) = Real.pi * (α r - α t₂) - Real.pi * (α r - α t₁) by ring,
      Real.sin_sub]
    ring
  · refine (Finset.sum_congr rfl fun t _ => ?_).trans_le
      (sum_trig_kernel_le_of_circleSeparated s α hδ hsep hr)
    simp only [show Real.pi * (α r - α t) = -(Real.pi * (α t - α r)) by ring,
      Real.cos_neg, Real.sin_neg, neg_sq]

/-! ### Inline boundary and non-vacuity checks -/

private example : (2 : ℝ) ≤ Real.pi * 2 := by
  let s : Finset ℕ := {0, 1}
  let lam : ℕ → ℝ := fun i => (i : ℝ)
  let u : ℕ → ℂ := fun i => if i = 0 then 1 else Complex.I
  have hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → (1 : ℝ) ≤ |lam r - lam t| := by
    intro r hr t ht hrt
    simp only [s, Finset.mem_insert, Finset.mem_singleton] at hr ht
    rcases hr with rfl | rfl <;> rcases ht with rfl | rfl <;> simp_all [lam]
  have hh := hilbert_inequality s lam u one_pos hsep
  have hsum : ‖∑ r ∈ s, ∑ t ∈ s.erase r, u r * star (u t) / ((lam r - lam t : ℝ) : ℂ)‖ = 2 := by
    simp only [s, Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1} : Finset ℕ)),
      Finset.sum_singleton, show ({0, 1} : Finset ℕ).erase 0 = {1} by decide,
      show ({0, 1} : Finset ℕ).erase 1 = {0} by decide, u, lam, ↓reduceIte, one_ne_zero,
      Nat.cast_zero, Nat.cast_one, zero_sub, sub_zero, Complex.ofReal_neg, Complex.ofReal_one,
      div_neg, div_one, Complex.star_def, map_one, mul_one, one_mul, Complex.conj_I, neg_neg]
    rw [show Complex.I + Complex.I = ((2 : ℝ) : ℂ) * Complex.I by
        norm_num
        ring,
      Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), Complex.norm_I,
      mul_one]
  have hnorm : ∑ r ∈ s, ‖u r‖ ^ 2 = 2 := by
    simp [s, u]
    norm_num
  rwa [hsum, hnorm, inv_one, mul_one] at hh

end Cslib.NumberTheory.LargeSieve
