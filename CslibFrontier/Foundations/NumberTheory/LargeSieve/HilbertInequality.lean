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
  refine ⟨fun h k => h (x - y - k) ?_, fun h m hm => ?_⟩
  · rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg, ← zsmul_one k,
      AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, neg_zero, add_zero]
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hm)
    have hm_eq : m = x - y - k := by
      rw [zsmul_eq_mul, mul_one] at hk
      linarith
    simpa [hm_eq] using h k

/-- If `x` and `y` have positive distance on `UnitAddCircle`, then `sin (π * (x - y)) ≠ 0`. -/
theorem sin_pi_mul_sub_ne_zero {x y δ : ℝ} (hδ : 0 < δ)
    (hxy : δ ≤ dist (x : UnitAddCircle) (y : UnitAddCircle)) :
    Real.sin (Real.pi * (x - y)) ≠ 0 := by
  intro hsin
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
  have hxy_eq : x - y = k := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have hk_abs := (le_dist_unitAddCircle_iff x y δ).mp hxy k
  rw [hxy_eq, sub_self, abs_zero] at hk_abs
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
  set u : ℝ := t / 2
  have hu_pos : 0 < u := by positivity
  have hu_le : u ≤ Real.pi / 4 := by
    dsimp only [u]
    linarith
  have hu_lt_one : u < 1 := by linarith [Real.pi_lt_four]
  set s : ℝ := Real.sin u
  set s₀ : ℝ := u - u ^ 3 / 6
  have hs_gt : s₀ < s := Real.sin_gt_sub_cube hu_pos
  have hs₀_pos : 0 < s₀ := by
    have hfac : s₀ = u * (1 - u ^ 2 / 6) := by
      simp only [s₀]
      ring
    rw [hfac]
    exact mul_pos hu_pos (by nlinarith)
  have hs_le : s ≤ √2 / 2 := by
    have hpi4 : Real.pi / 4 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
    simpa [s, Real.sin_pi_div_four] using
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hpi4 hu_le
  have hs_sq_le : s ^ 2 ≤ 1 / 2 := by
    have h := pow_le_pow_left₀ (hs₀_pos.le.trans hs_gt.le) hs_le 2
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hs₀_sq_le : s₀ ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ hs₀_pos.le hs_gt.le 2
  have hmono : s₀ ^ 2 * (3 + 4 * u ^ 2) - 3 * s₀ ^ 4 ≤ s ^ 2 * (3 + 4 * u ^ 2) - 3 * s ^ 4 := by
    have hfac : (s ^ 2 * (3 + 4 * u ^ 2) - 3 * s ^ 4) -
        (s₀ ^ 2 * (3 + 4 * u ^ 2) - 3 * s₀ ^ 4) =
        (s ^ 2 - s₀ ^ 2) * (3 + 4 * u ^ 2 - 3 * (s ^ 2 + s₀ ^ 2)) := by ring
    nlinarith
  have hpoly : 3 * u ^ 2 ≤ s₀ ^ 2 * (3 + 4 * u ^ 2) - 3 * s₀ ^ 4 := by
    have hdiff : s₀ ^ 2 * (3 + 4 * u ^ 2) - 3 * s₀ ^ 4 - 3 * u ^ 2 =
        u ^ 6 * ((3 / 4 - 7 / 18 * u ^ 2) + u ^ 4 * (1 / 18 - 1 / 432 * u ^ 2)) := by
      simp only [s₀]
      ring
    have hpos : 0 ≤ (3 / 4 - 7 / 18 * u ^ 2) + u ^ 4 * (1 / 18 - 1 / 432 * u ^ 2) :=
      add_nonneg (by nlinarith) (mul_nonneg (by positivity) (by nlinarith))
    linarith [mul_nonneg (show (0 : ℝ) ≤ u ^ 6 by positivity) hpos, hdiff]
  have htrig : 3 * Real.sin t ^ 2 - t ^ 2 * (1 + 2 * Real.cos t) =
      4 * (s ^ 2 * (3 + 4 * u ^ 2) - 3 * s ^ 4 - 3 * u ^ 2) := by
    rw [show t = 2 * u by ring, Real.sin_two_mul, Real.cos_two_mul, mul_pow, mul_pow,
      Real.cos_sq' u]
    ring
  linarith

private lemma sum_le_sum_nat_mul_of_separated {ι : Type*} (A : Finset ι) (g : ι → ℝ)
    (f : ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hg_lb : ∀ r ∈ A, δ ≤ g r)
    (hg_sep : ∀ r₁ ∈ A, ∀ r₂ ∈ A, r₁ ≠ r₂ → δ ≤ |g r₁ - g r₂|)
    (hf_anti : ∀ ⦃x y⦄, δ ≤ x → x ≤ y → f y ≤ f x) :
    ∑ r ∈ A, f (g r) ≤ ∑ j ∈ Finset.range A.card, f (((j : ℝ) + 1) * δ) := by
  classical
  induction hcard : A.card generalizing A g f with
  | zero =>
    rw [Finset.card_eq_zero.mp hcard]
    simp
  | succ m ih =>
    obtain ⟨r₀, hr₀, hr₀_min⟩ := A.exists_min_image g (Finset.card_pos.mp (by omega))
    let A' := A.erase r₀
    have hA'_card : A'.card = m := by
      rw [Finset.card_erase_of_mem hr₀, hcard]
      omega
    have hih := ih A' (fun r => g r - δ) (fun x => f (x + δ))
      (fun r hr => by
        obtain ⟨hne, hrA⟩ := Finset.mem_erase.mp hr
        have hsep := hg_sep r hrA r₀ hr₀ hne
        rw [abs_of_nonneg (sub_nonneg.mpr (hr₀_min r hrA))] at hsep
        linarith [hg_lb r₀ hr₀])
      (fun r₁ hr₁ r₂ hr₂ hne => by
        simpa [sub_sub_sub_cancel_right] using
          hg_sep r₁ (Finset.mem_erase.mp hr₁).2 r₂ (Finset.mem_erase.mp hr₂).2 hne)
      (fun x y hx hxy => hf_anti (by linarith) (by linarith)) hA'_card
    have hr₀_term : f (g r₀) ≤ f ((((0 : ℕ) : ℝ) + 1) * δ) := by
      simpa using hf_anti le_rfl (hg_lb r₀ hr₀)
    have hih1 : ∑ r ∈ A', f (g r) ≤ ∑ j ∈ Finset.range m, f (((j : ℝ) + 1) * δ + δ) := by
      simpa [sub_add_cancel] using hih
    have hih' : ∑ r ∈ A', f (g r) ≤
        ∑ j ∈ Finset.range m, f (((((j + 1 : ℕ) : ℝ) + 1) * δ)) := by
      refine hih1.trans_eq (Finset.sum_congr rfl fun j _ => ?_)
      push_cast
      ring_nf
    rw [← Finset.add_sum_erase A (fun r => f (g r)) hr₀, Finset.sum_range_succ', add_comm]
    exact add_le_add hih' hr₀_term

private lemma sum_inv_sq_le_pi_sq_div_six_of_separated {ι : Type*} (A : Finset ι) (g : ι → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (hg_lb : ∀ r ∈ A, δ ≤ g r)
    (hg_sep : ∀ r₁ ∈ A, ∀ r₂ ∈ A, r₁ ≠ r₂ → δ ≤ |g r₁ - g r₂|) :
    ∑ r ∈ A, (g r ^ 2)⁻¹ ≤ Real.pi ^ 2 / (6 * δ ^ 2) := by
  have h1 := sum_le_sum_nat_mul_of_separated A g (fun x => (x ^ 2)⁻¹) hδ hg_lb hg_sep
    (fun x y hx hxy => inv_anti₀ (pow_pos (hδ.trans_le hx) 2)
      (pow_le_pow_left₀ (hδ.le.trans hx) hxy 2))
  have hsum := hasSum_zeta_two
  have hnat : ∑ j ∈ Finset.range A.card, (((j : ℝ) + 1) ^ 2)⁻¹ ≤ Real.pi ^ 2 / 6 := by
    have hinj : ∀ a ∈ Finset.range A.card, ∀ b ∈ Finset.range A.card, a + 1 = b + 1 → a = b :=
      fun a _ b _ h => by omega
    have hle := hsum.summable.sum_le_tsum ((Finset.range A.card).image (· + 1)) (fun _ _ => by
      positivity)
    rw [Finset.sum_image hinj, hsum.tsum_eq] at hle
    refine (le_of_eq (Finset.sum_congr rfl fun j _ => ?_)).trans hle
    push_cast
    rw [one_div]
  have h2 : ∑ j ∈ Finset.range A.card, ((((j : ℝ) + 1) * δ) ^ 2)⁻¹ =
      (δ ^ 2)⁻¹ * ∑ j ∈ Finset.range A.card, (((j : ℝ) + 1) ^ 2)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, mul_inv, mul_comm]
  calc ∑ r ∈ A, (g r ^ 2)⁻¹
      ≤ (δ ^ 2)⁻¹ * ∑ j ∈ Finset.range A.card, (((j : ℝ) + 1) ^ 2)⁻¹ := h2 ▸ h1
    _ ≤ (δ ^ 2)⁻¹ * (Real.pi ^ 2 / 6) := mul_le_mul_of_nonneg_left hnat (by positivity)
    _ = Real.pi ^ 2 / (6 * δ ^ 2) := by ring

private lemma sum_inv_sq_le_of_separated {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (lam : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ |lam r - lam t|) {t : ι} (ht : t ∈ s) :
    ∑ r ∈ s.erase t, ((lam r - lam t) ^ 2)⁻¹ ≤ Real.pi ^ 2 / (3 * δ ^ 2) := by
  have hhalf : ∀ σ : ℝ, |σ| = 1 →
      ∑ r ∈ (s.erase t).filter (fun r => 0 < σ * (lam r - lam t)),
        ((lam r - lam t) ^ 2)⁻¹ ≤ Real.pi ^ 2 / (6 * δ ^ 2) := by
    intro σ hσ
    have heq : ∑ r ∈ (s.erase t).filter (fun r => 0 < σ * (lam r - lam t)),
          ((lam r - lam t) ^ 2)⁻¹ =
        ∑ r ∈ (s.erase t).filter (fun r => 0 < σ * (lam r - lam t)),
          ((σ * (lam r - lam t)) ^ 2)⁻¹ := by
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [mul_pow, ← sq_abs σ, hσ, one_pow, one_mul]
    rw [heq]
    refine sum_inv_sq_le_pi_sq_div_six_of_separated _ (fun r => σ * (lam r - lam t)) hδ ?_ ?_
    · intro r hr
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hr
      have hne := Finset.mem_erase.mp h1
      rw [← abs_of_pos h2, abs_mul, hσ, one_mul]
      exact hsep r hne.2 t ht hne.1
    · intro r₁ hr₁ r₂ hr₂ hne
      have h1 := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₁).1).2
      have h2 := (Finset.mem_erase.mp (Finset.mem_filter.mp hr₂).1).2
      rw [show σ * (lam r₁ - lam t) - σ * (lam r₂ - lam t) = σ * (lam r₁ - lam r₂) by ring,
        abs_mul, hσ, one_mul]
      exact hsep r₁ h1 r₂ h2 hne
  have hsplit : ∑ r ∈ s.erase t, ((lam r - lam t) ^ 2)⁻¹ =
      ∑ r ∈ (s.erase t).filter (fun r => 0 < 1 * (lam r - lam t)), ((lam r - lam t) ^ 2)⁻¹ +
        ∑ r ∈ (s.erase t).filter (fun r => 0 < (-1) * (lam r - lam t)),
          ((lam r - lam t) ^ 2)⁻¹ := by
    rw [← Finset.sum_filter_add_sum_filter_not (s.erase t) (fun r => 0 < 1 * (lam r - lam t))]
    congr 1
    refine Finset.sum_congr (Finset.ext fun r => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_erase, one_mul, neg_mul, not_lt]
    refine and_congr_right fun hr => ⟨fun h => ?_, fun h => by linarith⟩
    have hne : lam r ≠ lam t := fun heq => by
      have := hsep r hr.2 t ht hr.1
      rw [heq, sub_self, abs_zero] at this
      linarith
    exact lt_of_le_of_ne (neg_nonneg.mpr h) (neg_ne_zero.mpr (sub_ne_zero.mpr hne)).symm
  rw [hsplit]
  calc _ ≤ Real.pi ^ 2 / (6 * δ ^ 2) + Real.pi ^ 2 / (6 * δ ^ 2) :=
        add_le_add (hhalf 1 abs_one) (hhalf (-1) (by norm_num))
    _ = Real.pi ^ 2 / (3 * δ ^ 2) := by ring

private lemma trig_kernel_le_inv_dist_sq {x y δ : ℝ} (hδ : 0 < δ)
    (hy_lb : δ ≤ dist (x : UnitAddCircle) (y : UnitAddCircle)) :
    (1 + 2 * |Real.cos (Real.pi * (x - y))|) / Real.sin (Real.pi * (x - y)) ^ 2 ≤
      3 / (Real.pi ^ 2 * dist (x : UnitAddCircle) (y : UnitAddCircle) ^ 2) := by
  set k : ℤ := round (x - y)
  set d : ℝ := (x - y) - k
  set z : ℝ := dist (x : UnitAddCircle) (y : UnitAddCircle)
  have hz_eq : z = |d| := by
    simp only [z, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq, d, k]
  have hz_pos : 0 < z := hδ.trans_le hy_lb
  have hz_half : z ≤ 1 / 2 := by
    simpa [z, dist_eq_norm, AddCircle.coe_sub] using
      (AddCircle.norm_le_half_period (1 : ℝ) one_ne_zero (x := ((x - y : ℝ) : UnitAddCircle)))
  have hcos_nn : 0 ≤ Real.cos (Real.pi * z) :=
    Real.cos_nonneg_of_mem_Icc ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hdiff : Real.pi * (x - y) = Real.pi * d + (k : ℤ) * Real.pi := by
    simp only [d]
    ring
  have hsin_eq : Real.sin (Real.pi * (x - y)) ^ 2 = Real.sin (Real.pi * z) ^ 2 := by
    rw [hdiff, Real.sin_add_int_mul_pi, mul_pow, ← sq_abs ((-1 : ℝ) ^ k), abs_zpow, abs_neg,
      abs_one, _root_.one_zpow, one_pow, one_mul, hz_eq]
    rcases le_or_gt 0 d with hd | hd
    · rw [abs_of_nonneg hd]
    · rw [abs_of_neg hd, mul_neg, Real.sin_neg, neg_sq]
  have hcos_eq : |Real.cos (Real.pi * (x - y))| = Real.cos (Real.pi * z) := by
    rw [hdiff, Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, _root_.one_zpow,
      one_mul, ← Real.cos_abs (Real.pi * d), abs_mul, abs_of_pos Real.pi_pos, ← hz_eq,
      abs_of_nonneg hcos_nn]
  have hsin_pos : 0 < Real.sin (Real.pi * z) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hkey := sq_mul_one_add_two_cos_le_three_sin_sq (by positivity : 0 ≤ Real.pi * z)
    (by nlinarith [Real.pi_pos])
  rw [hsin_eq, hcos_eq, div_le_div_iff₀ (pow_pos hsin_pos 2) (by positivity)]
  nlinarith

private lemma sum_trig_kernel_le_of_circleSeparated {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (α : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → δ ≤ dist (α r : UnitAddCircle) (α t : UnitAddCircle))
    {t : ι} (ht : t ∈ s) :
    ∑ r ∈ s.erase t, (1 + 2 * |Real.cos (Real.pi * (α r - α t))|) /
        Real.sin (Real.pi * (α r - α t)) ^ 2 ≤
      δ⁻¹ ^ 2 := by
  let lam : ι → ℝ := fun r => (α r - α t) - round (α r - α t)
  have hlam_t : lam t = 0 := by simp [lam, round_zero]
  have hlam_sep : ∀ r₁ ∈ s, ∀ r₂ ∈ s, r₁ ≠ r₂ → δ ≤ |lam r₁ - lam r₂| := by
    intro r₁ hr₁ r₂ hr₂ hne
    rw [show lam r₁ - lam r₂ =
      (α r₁ - α r₂) - ((round (α r₁ - α t) - round (α r₂ - α t) : ℤ) : ℝ) by
      simp only [lam, Int.cast_sub]; ring]
    exact (le_dist_unitAddCircle_iff (α r₁) (α r₂) δ).mp (hsep r₁ hr₁ r₂ hr₂ hne) _
  have hinv := sum_inv_sq_le_of_separated s lam hδ hlam_sep ht
  calc ∑ r ∈ s.erase t, (1 + 2 * |Real.cos (Real.pi * (α r - α t))|) /
          Real.sin (Real.pi * (α r - α t)) ^ 2
      ≤ (3 / Real.pi ^ 2) * ∑ r ∈ s.erase t, ((lam r - lam t) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r hr => ?_
        have hr' := Finset.mem_erase.mp hr
        have hdist : |lam r - lam t| = dist (α r : UnitAddCircle) (α t : UnitAddCircle) := by
          rw [hlam_t, sub_zero, dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
        rw [← sq_abs (lam r - lam t), hdist,
          show 3 / Real.pi ^ 2 * (dist (α r : UnitAddCircle) (α t : UnitAddCircle) ^ 2)⁻¹ =
            3 / (Real.pi ^ 2 * dist (α r : UnitAddCircle) (α t : UnitAddCircle) ^ 2) by ring]
        exact trig_kernel_le_inv_dist_sq hδ (hsep r hr'.2 t ht hr'.1)
    _ ≤ (3 / Real.pi ^ 2) * (Real.pi ^ 2 / (3 * δ ^ 2)) :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
    _ = δ⁻¹ ^ 2 := by
        field_simp [Real.pi_ne_zero, hδ.ne']

/-! ### Shared Hermitian spectral bound via partial fractions -/

private lemma hermitian_quadForm_le_of_eig_sq {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.IsHermitian) {B : ℝ} (hB : 0 ≤ B)
    (heig : ∀ k : n, (hA.eigenvalues k) ^ 2 ≤ B ^ 2) (v : n → ℂ) :
    ‖star v ⬝ᵥ (A *ᵥ v)‖ ≤ B * ∑ r : n, ‖v r‖ ^ 2 := by
  let U : Matrix n n ℂ := hA.eigenvectorUnitary
  have him : (star v ⬝ᵥ (A *ᵥ v)).im = 0 := Complex.conj_eq_iff_im.mp <| by
    change star (star v ⬝ᵥ (A *ᵥ v)) = star v ⬝ᵥ (A *ᵥ v)
    rw [← star_dotProduct, star_mulVec, hA.eq, dotProduct_mulVec]
  have hnorm : ‖star v ⬝ᵥ (A *ᵥ v)‖ = |RCLike.re (star v ⬝ᵥ (A *ᵥ v))| := by
    rw [← Complex.re_add_im (star v ⬝ᵥ (A *ᵥ v)), him, Complex.ofReal_zero, zero_mul, add_zero,
      Complex.norm_real, Real.norm_eq_abs]
    rfl
  have hspec := hA.re_star_dotProduct_cfc_mulVec id v
  rw [cfc_id ℝ _ hA.isSelfAdjoint] at hspec
  have hUU : (Uᴴ)ᴴ * Uᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  rw [hnorm, hspec]
  calc |∑ i : n, hA.eigenvalues i * ‖(Uᴴ *ᵥ v) i‖ ^ 2|
      ≤ ∑ i : n, |hA.eigenvalues i| * ‖(Uᴴ *ᵥ v) i‖ ^ 2 :=
        (Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun i _ => by
          rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(Uᴴ *ᵥ v) i‖)]
    _ ≤ ∑ i : n, B * ‖(Uᴴ *ᵥ v) i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_right (abs_le.mpr (abs_le_of_sq_le_sq' (heig i) hB)) (sq_nonneg _)
    _ = B * ∑ r : n, ‖v r‖ ^ 2 := by
        rw [← Finset.mul_sum, sum_norm_sq_isometry_mulVec hUU v, re_star_dotProduct_self]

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
  let P : ℂ := ∑ r : n, ∑ t₁ ∈ Finset.univ.erase r, ∑ t₂ ∈ (Finset.univ.erase r).erase t₁,
    (w t₁ * star (w t₂)) * ((C r t₁ : ℂ) / (K r t₁ : ℂ)) / (K t₁ t₂ : ℂ)
  let Q : ℂ := ∑ r : n, ∑ t₁ ∈ Finset.univ.erase r, ∑ t₂ ∈ (Finset.univ.erase r).erase t₁,
    (w t₁ * star (w t₂)) * ((C r t₂ : ℂ) / (K r t₂ : ℂ)) / (K t₁ t₂ : ℂ)
  have hPQ : ∑ r : n, ∑ t₁ ∈ Finset.univ.erase r, ∑ t₂ ∈ (Finset.univ.erase r).erase t₁,
      (w t₁ * star (w t₂)) / ((K r t₁ : ℂ) * (K r t₂ : ℂ)) = P - Q := by
    simp only [P, Q, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t₁ ht₁ =>
      Finset.sum_congr rfl fun t₂ ht₂ => ?_
    have hpf_c : ((K r t₁ : ℂ) * (K r t₂ : ℂ))⁻¹ =
        (K t₁ t₂ : ℂ)⁻¹ * ((C r t₁ : ℂ) / (K r t₁ : ℂ) - (C r t₂ : ℂ) / (K r t₂ : ℂ)) := by
      exact_mod_cast hpf r t₁ t₂ (Finset.mem_erase.mp ht₁).1.symm
        (Finset.mem_erase.mp (Finset.mem_erase.mp ht₂).2).1.symm (Finset.mem_erase.mp ht₂).1.symm
    rw [div_eq_mul_inv, hpf_c]
    ring
  have hQ_star : Q = -star P := by
    simp only [Q, P]
    rw [Finset.sum_congr rfl (fun r _ => Finset.sum_comm' (s := Finset.univ.erase r)
      (t := (Finset.univ.erase r).erase) (t' := Finset.univ.erase r)
      (s' := (Finset.univ.erase r).erase)
      (fun _ _ => by
        simp only [Finset.mem_erase]
        exact ⟨fun ⟨hx, hne, hy⟩ => ⟨⟨hne.symm, hx⟩, hy⟩,
          fun ⟨⟨hne, hx⟩, hy⟩ => ⟨hx, hne.symm, hy⟩⟩)
      (f := fun x y => (w x * star (w y)) * ((C r y : ℂ) / (K r y : ℂ)) / (K x y : ℂ)))]
    simp only [star_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t₂ _ =>
      Finset.sum_congr rfl fun t₁ _ => ?_
    have hskew : (K t₁ t₂ : ℂ) = -(K t₂ t₁ : ℂ) := by exact_mod_cast hK_skew t₁ t₂
    simp only [star_div₀, star_mul, Complex.star_def, Complex.conj_ofReal, hskew,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  have hPre : P.re = ∑ r : n, ∑ t ∈ Finset.univ.erase r,
      (w t * star (w r)).re * C r t / (K r t) ^ 2 := by
    have hP_eval : P = ∑ r : n, ∑ t₁ ∈ Finset.univ.erase r,
        (w t₁ * ((C r t₁ : ℂ) / (K r t₁ : ℂ))) *
          (-(μ : ℂ) * Complex.I * star (w t₁) + star (w r) / (K r t₁ : ℂ)) := by
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t₁ ht₁ => ?_
      have hconj := congrArg star (hw t₁)
      simp only [map_mul, map_sum, map_div₀, Complex.star_def, Complex.conj_ofReal,
        Complex.conj_I] at hconj
      have hsplit := Finset.sum_erase_eq_sub (Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp ht₁).1.symm, Finset.mem_univ _⟩)
        (f := fun t₂ => star (w t₂) / (K t₁ t₂ : ℂ))
      rw [show ∑ t₂ ∈ (Finset.univ.erase r).erase t₁,
          (w t₁ * star (w t₂)) * ((C r t₁ : ℂ) / (K r t₁ : ℂ)) / (K t₁ t₂ : ℂ) =
          (w t₁ * ((C r t₁ : ℂ) / (K r t₁ : ℂ))) *
            ∑ t₂ ∈ (Finset.univ.erase t₁).erase r, star (w t₂) / (K t₁ t₂ : ℂ) by
        rw [Finset.erase_right_comm, Finset.mul_sum]
        congr! 1 with t₂
        ring]
      simp only [Complex.star_def] at hsplit ⊢
      rw [hsplit, ← hconj, show (K t₁ r : ℂ) = -(K r t₁ : ℂ) by exact_mod_cast hK_skew t₁ r]
      ring
    rw [hP_eval]
    simp only [Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t₁ _ => ?_
    have h1 : (w t₁ * ((C r t₁ : ℂ) / (K r t₁ : ℂ)) * (-(μ : ℂ) * Complex.I * star (w t₁))).re =
        0 := by
      have hre : w t₁ * ((C r t₁ : ℂ) / (K r t₁ : ℂ)) * (-(μ : ℂ) * Complex.I * star (w t₁)) =
          ((-(‖w t₁‖ ^ 2 * (C r t₁ / K r t₁) * μ) : ℝ) : ℂ) * Complex.I := by
        calc w t₁ * ((C r t₁ : ℂ) / (K r t₁ : ℂ)) * (-(μ : ℂ) * Complex.I * star (w t₁))
            = (w t₁ * star (w t₁)) * (-(C r t₁ : ℂ) / (K r t₁ : ℂ) * (μ : ℂ)) * Complex.I := by
              ring
          _ = _ := by
              rw [Complex.star_def, Complex.mul_conj']
              push_cast
              ring
      rw [hre, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
    have h2 : (w t₁ * ((C r t₁ : ℂ) / (K r t₁ : ℂ)) * (star (w r) / (K r t₁ : ℂ))).re =
        (w t₁ * star (w r)).re * C r t₁ / (K r t₁) ^ 2 := by
      have hre : w t₁ * ((C r t₁ : ℂ) / (K r t₁ : ℂ)) * (star (w r) / (K r t₁ : ℂ)) =
          (w t₁ * star (w r)) * ((C r t₁ / (K r t₁) ^ 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hre, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      ring
    rw [mul_add, Complex.add_re, h1, h2, zero_add]
  rw [hPQ, hQ_star, sub_neg_eq_add, Complex.add_re, Complex.star_def, Complex.conj_re, hPre,
    ← two_mul]
  rfl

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
        2 * ∑ r : n, ∑ t ∈ Finset.univ.erase r, (w t * star (w r)).re * C r t / (K r t) ^ 2 := by
    have hdecomp : ∑ r : n, ((‖∑ t ∈ Finset.univ.erase r, w t / (K r t : ℂ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ r : n, ∑ t ∈ Finset.univ.erase r, ((‖w t‖ ^ 2 / (K r t) ^ 2 : ℝ) : ℂ) +
          ∑ r : n, ∑ t₁ ∈ Finset.univ.erase r, ∑ t₂ ∈ (Finset.univ.erase r).erase t₁,
            (w t₁ * star (w t₂)) / ((K r t₁ : ℂ) * (K r t₂ : ℂ)) := by
      simp_rw [complex_norm_sq_sum, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
        simp only [norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
      · refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t₁ _ =>
          Finset.sum_congr rfl fun t₂ _ => ?_
        simp only [star_div₀, Complex.star_def, Complex.conj_ofReal]
        ring
    have hlhs : μ ^ 2 * ∑ r : n, ‖w r‖ ^ 2 =
        (∑ r : n, ((‖∑ t ∈ Finset.univ.erase r, w t / (K r t : ℂ)‖ ^ 2 : ℝ) : ℂ)).re := by
      rw [Complex.re_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← hw r, Complex.ofReal_re, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hlhs, hdecomp, Complex.add_re, triple_sum_partialFraction_re K C hK_skew hpf w μ hw]
    simp only [Complex.re_sum, Complex.ofReal_re]
  have hswap : ∀ F : n → n → ℝ, (∀ r t, F r t = F t r) →
      ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w t‖ ^ 2 * F r t / (K r t) ^ 2 =
      ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w r‖ ^ 2 * F r t / (K r t) ^ 2 := fun F hF => by
    rw [Finset.sum_comm' (s := Finset.univ) (t := Finset.univ.erase) (t' := Finset.univ)
      (s' := Finset.univ.erase)
      (fun _ _ => by
        simp only [Finset.mem_erase]
        exact ⟨fun ⟨hx, hne, hy⟩ => ⟨⟨hne.symm, hx⟩, hy⟩,
          fun ⟨⟨hne, hx⟩, hy⟩ => ⟨hx, hne.symm, hy⟩⟩)
      (f := fun r t => ‖w t‖ ^ 2 * F r t / (K r t) ^ 2)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hK_skew t r, neg_sq, hF t r]
  have hcross_le := calc
    2 * ∑ r : n, ∑ t ∈ Finset.univ.erase r, (w t * star (w r)).re * C r t / (K r t) ^ 2
      ≤ ∑ r : n, ∑ t ∈ Finset.univ.erase r, (‖w t‖ ^ 2 + ‖w r‖ ^ 2) * |C r t| / (K r t) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun t _ => ?_
        have hre : |(w t * star (w r)).re| ≤ ‖w t‖ * ‖w r‖ := by
          simpa [norm_mul, Complex.norm_conj] using Complex.abs_re_le_norm (w t * star (w r))
        rw [← mul_div_assoc]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        nlinarith [abs_le.mp hre, le_abs_self (C r t), neg_abs_le (C r t),
          two_mul_le_add_sq ‖w t‖ ‖w r‖]
    _ = 2 * ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w r‖ ^ 2 * |C r t| / (K r t) ^ 2 := by
        simp only [add_mul, add_div, Finset.sum_add_distrib]
        rw [hswap (fun r t => |C r t|) (fun r t => by rw [hC_symm r t]), two_mul]
  refine le_of_mul_le_mul_right ?_ hw_ne
  calc μ ^ 2 * ∑ r : n, ‖w r‖ ^ 2
      ≤ ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w r‖ ^ 2 / (K r t) ^ 2 +
          2 * ∑ r : n, ∑ t ∈ Finset.univ.erase r, ‖w r‖ ^ 2 * |C r t| / (K r t) ^ 2 :=
        hdiag ▸ add_le_add (le_of_eq (by simpa using hswap (fun _ _ => 1) fun _ _ => rfl))
          hcross_le
    _ = ∑ r : n, ‖w r‖ ^ 2 * ∑ t ∈ Finset.univ.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 := by
        simp_rw [Finset.mul_sum]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun t _ => by ring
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
    simp only [Matrix.conjTranspose_apply, A, Matrix.of_apply]
    by_cases hrt : t = r
    · subst hrt
      simp
    · rw [ite_eq_right (Ne.symm hrt), ite_eq_right hrt]
      have hskew : (K t r : ℂ) = -(K r t : ℂ) := by exact_mod_cast hK_skew t r
      simp only [star_inv₀, star_mul, RCLike.star_def, Complex.conj_I, hskew, map_neg,
        Complex.conj_ofReal]
      ring_nf
  have heig : ∀ k : n, (hA.eigenvalues k) ^ 2 ≤ B ^ 2 := by
    intro k
    let μ : ℝ := hA.eigenvalues k
    let w : n → ℂ := ⇑(hA.eigenvectorBasis k)
    have hw_ne : 0 < ∑ r : n, ‖w r‖ ^ 2 := by
      have hnorm : ∑ r : n, ‖w r‖ ^ 2 = ‖hA.eigenvectorBasis k‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
      rw [hnorm, hA.eigenvectorBasis.orthonormal.1 k, one_pow]
      exact zero_lt_one
    have hw : ∀ r : n, (μ : ℂ) * Complex.I * w r =
        ∑ t ∈ Finset.univ.erase r, w t / (K r t : ℂ) := by
      intro r
      have hmul := congrFun (hA.mulVec_eigenvectorBasis k) r
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Complex.real_smul, A,
        Matrix.of_apply] at hmul
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
        ite_eq_left rfl, zero_mul, zero_add] at hmul
      have hsum : ∑ t ∈ Finset.univ.erase r,
          (if r = t then 0 else (Complex.I * (K r t : ℂ))⁻¹) * w t =
          (Complex.I)⁻¹ * ∑ t ∈ Finset.univ.erase r, w t / (K r t : ℂ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [ite_eq_right (Finset.mem_erase.mp ht).1.symm]
        ring
      rw [hsum] at hmul
      calc (μ : ℂ) * Complex.I * w r = Complex.I * ((μ : ℂ) * w r) := by ring
        _ = Complex.I * ((Complex.I)⁻¹ * ∑ t ∈ Finset.univ.erase r, w t / (K r t : ℂ)) := by
            rw [← hmul]
        _ = ∑ t ∈ Finset.univ.erase r, w t / (K r t : ℂ) := by
            rw [← mul_assoc, mul_inv_cancel₀ Complex.I_ne_zero, one_mul]
    exact eig_sq_le_of_partialFraction K C hK_skew hC_symm hpf hrow hw_ne hw
  have hquad := hermitian_quadForm_le_of_eig_sq hA hB heig (fun r => star (u r))
  have hEq : star (fun r => star (u r)) ⬝ᵥ (A *ᵥ (fun r => star (u r))) =
      (Complex.I)⁻¹ * ∑ r : n, ∑ t ∈ Finset.univ.erase r, u r * star (u t) / (K r t : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_star, A, Matrix.of_apply,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ r),
      ite_eq_left rfl, zero_mul, mul_zero, zero_add]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [ite_eq_right (Finset.mem_erase.mp ht).1.symm]
    ring
  rw [show ‖∑ r : n, ∑ t ∈ Finset.univ.erase r, u r * star (u t) / (K r t : ℂ)‖ =
      ‖star (fun r => star (u r)) ⬝ᵥ (A *ᵥ (fun r => star (u r)))‖ by
    rw [hEq, norm_mul, norm_inv, Complex.norm_I, inv_one, one_mul]]
  simpa only [norm_star] using hquad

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
  have hlhs : ∑ r ∈ s, ∑ t ∈ s.erase r, u r * star (u t) / (K r t : ℂ) =
      ∑ r : s, ∑ t ∈ Finset.univ.erase r, u r.val * star (u t.val) / (K r.val t.val : ℂ) := by
    rw [← Finset.sum_coe_sort s]
    exact Finset.sum_congr rfl fun r _ =>
      (sum_univ_erase_coe s r (fun t => u r.val * star (u t) / (K r.val t : ℂ))).symm
  rw [hlhs, ← Finset.sum_coe_sort s]
  exact hbound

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
  let K : ι → ι → ℝ := fun r t => lam r - lam t
  let C : ι → ι → ℝ := fun _ _ => 1
  have hK_ne : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → K r t ≠ 0 := by
    intro r hr t ht hne heq
    have := hsep r hr t ht hne
    change lam r - lam t = 0 at heq
    rw [heq, abs_zero] at this
    linarith
  have hpf : ∀ r ∈ s, ∀ t₁ ∈ s, ∀ t₂ ∈ s, r ≠ t₁ → r ≠ t₂ → t₁ ≠ t₂ →
      (K r t₁ * K r t₂)⁻¹ = (K t₁ t₂)⁻¹ * (C r t₁ / K r t₁ - C r t₂ / K r t₂) := by
    intro r hr t₁ ht₁ t₂ ht₂ h1 h2 h3
    have a : K r t₁ ≠ 0 := hK_ne r hr t₁ ht₁ h1
    have b : K r t₂ ≠ 0 := hK_ne r hr t₂ ht₂ h2
    have c : K t₁ t₂ ≠ 0 := hK_ne t₁ ht₁ t₂ ht₂ h3
    have hdiff : K t₁ t₂ = K r t₂ - K r t₁ := by
      simp only [K]
      ring
    simp only [C]
    field_simp [a, b, c]
    rw [hdiff]
  have hrow : ∀ r ∈ s, ∑ t ∈ s.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 ≤
      (Real.pi * δ⁻¹) ^ 2 := by
    intro r hr
    have hsub : ∑ t ∈ s.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 =
        3 * ∑ t ∈ s.erase r, ((lam t - lam r) ^ 2)⁻¹ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [C, K, abs_one]
      rw [show (lam r - lam t) ^ 2 = (lam t - lam r) ^ 2 by ring, div_eq_mul_inv]
      ring
    rw [hsub]
    calc 3 * ∑ t ∈ s.erase r, ((lam t - lam r) ^ 2)⁻¹
        ≤ 3 * (Real.pi ^ 2 / (3 * δ ^ 2)) :=
          mul_le_mul_of_nonneg_left (sum_inv_sq_le_of_separated s lam hδ hsep hr) (by norm_num)
      _ = (Real.pi * δ⁻¹) ^ 2 := by field_simp [hδ.ne']
  exact hermitian_quadForm_finset_le_of_partialFraction s K C
    (fun r t => by simp [K]) (fun _ _ => rfl) hpf (by positivity) hrow u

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
  let K : ι → ι → ℝ := fun r t => Real.sin (Real.pi * (α r - α t))
  let C : ι → ι → ℝ := fun r t => Real.cos (Real.pi * (α r - α t))
  have hK_skew : ∀ r t : ι, K r t = -K t r := fun r t => by
    dsimp only [K]
    rw [← Real.sin_neg]
    congr 1
    ring
  have hC_symm : ∀ r t : ι, C r t = C t r := fun r t => by
    dsimp only [C]
    rw [← Real.cos_neg]
    congr 1
    ring
  have hK_ne : ∀ r ∈ s, ∀ t ∈ s, r ≠ t → K r t ≠ 0 := fun r hr t ht hne =>
    sin_pi_mul_sub_ne_zero hδ (hsep r hr t ht hne)
  have hpf : ∀ r ∈ s, ∀ t₁ ∈ s, ∀ t₂ ∈ s, r ≠ t₁ → r ≠ t₂ → t₁ ≠ t₂ →
      (K r t₁ * K r t₂)⁻¹ = (K t₁ t₂)⁻¹ * (C r t₁ / K r t₁ - C r t₂ / K r t₂) := by
    intro r hr t₁ ht₁ t₂ ht₂ h1 h2 h3
    have a : K r t₁ ≠ 0 := hK_ne r hr t₁ ht₁ h1
    have b : K r t₂ ≠ 0 := hK_ne r hr t₂ ht₂ h2
    have c : K t₁ t₂ ≠ 0 := hK_ne t₁ ht₁ t₂ ht₂ h3
    have hsin : K t₁ t₂ = K r t₂ * C r t₁ - K r t₁ * C r t₂ := by
      dsimp only [K, C]
      rw [show Real.pi * (α t₁ - α t₂) =
        Real.pi * (α r - α t₂) - Real.pi * (α r - α t₁) by ring, Real.sin_sub]
      ring
    field_simp [a, b, c]
    exact hsin
  have hrow : ∀ r ∈ s, ∑ t ∈ s.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 ≤ δ⁻¹ ^ 2 := by
    intro r hr
    have hsymm : ∑ t ∈ s.erase r, (1 + 2 * |C r t|) / (K r t) ^ 2 =
        ∑ t ∈ s.erase r, (1 + 2 * |Real.cos (Real.pi * (α t - α r))|) /
          Real.sin (Real.pi * (α t - α r)) ^ 2 := by
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [C, K, show Real.pi * (α r - α t) = -(Real.pi * (α t - α r)) by ring,
        Real.cos_neg, Real.sin_neg, neg_sq]
    rw [hsymm]
    exact sum_trig_kernel_le_of_circleSeparated s α hδ hsep hr
  exact hermitian_quadForm_finset_le_of_partialFraction s K C hK_skew hC_symm hpf (by positivity)
    hrow u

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
