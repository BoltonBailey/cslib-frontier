/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.Scattering
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.FieldSimp

/-!
# Mismatch: delivered power and its uncertainty under bounded reflection coefficients

A source of open-circuit phasor voltage `V_s` and internal impedance `Z_s` drives a load `Z_L`.
With a real reference impedance `z0 > 0`, their reflection coefficients are
`Γ = (Z - z0) / (Z + z0)` (`Cslib.Electrical.reflection`). This file proves:

* **Delivered power.** With `I = V_s / (Z_s + Z_L)` and `V = Z_L I`, the power `Re (V conj I)`
  (twice the average power of peak phasors) is the available power `|V_s|² / (4 Re Z_s)` times
  the **mismatch ratio** `(1 - |Γ_s|²)(1 - |Γ_L|²) / |1 - Γ_s Γ_L|²`
  (`Cslib.Electrical.re_mul_conj_eq_mismatchRatio`). The ratio is at most `1`, with equality
  exactly when `Γ_L = conj Γ_s`, by the identity
  `|1 - a b|² - (1 - |a|²)(1 - |b|²) = |a - conj b|²` (`Cslib.Electrical.mismatchRatio_le_one`,
  `Cslib.Electrical.mismatchRatio_eq_one_iff`).
* **Mismatch uncertainty.** If only `|Γ_s| ≤ ρ_s` and `|Γ_L| ≤ ρ_L` are known, with
  `ρ_s ρ_L < 1`, the **mismatch factor** `1 / |1 - Γ_s Γ_L|²` lies in
  `[1 / (1 + ρ_s ρ_L)², 1 / (1 - ρ_s ρ_L)²]`, and both ends are attained, at `Γ_s = ρ_s` and
  `Γ_L = ∓ρ_L` (`Cslib.Electrical.isLeast_mismatchFactor`,
  `Cslib.Electrical.isGreatest_mismatchFactor`). The mismatch ratio is then at least
  `(1 - ρ_s²)(1 - ρ_L²) / (1 + ρ_s ρ_L)²`, also attained
  (`Cslib.Electrical.isLeast_mismatchRatio`).
* **Two-port input reflection under an uncertain load.** For a two-port `S` loaded by `|Γ| ≤ ρ`
  with `|S₂₂| ρ < 1`, the input reflection coefficient `TwoPort.terminate S Γ` lies in the disk
  `|Γ_in - S₁₁| ≤ |S₁₂ S₂₁| ρ / (1 - |S₂₂| ρ)`, and the bound is attained on `|Γ| = ρ`
  (`Cslib.Electrical.TwoPort.norm_terminate_sub_le`,
  `Cslib.Electrical.TwoPort.exists_norm_terminate_sub_eq`). This disk is centred at `S₁₁`; the
  exact image of the load disk is a disk with another centre, which is not computed here.

Rational instances are in `CslibFrontierTests.Mismatch`.

## Main definitions

* `Cslib.Electrical.reflection`, `Cslib.Electrical.mismatchFactor`,
  `Cslib.Electrical.mismatchRatio`.

## Main results

* `Cslib.Electrical.re_mul_conj_eq_mismatchRatio`: the delivered power.
* `Cslib.Electrical.mismatchRatio_le_one`, `Cslib.Electrical.mismatchRatio_eq_one_iff`.
* `Cslib.Electrical.isLeast_mismatchFactor`, `Cslib.Electrical.isGreatest_mismatchFactor`,
  `Cslib.Electrical.isLeast_mismatchRatio`: the mismatch-uncertainty interval.
* `Cslib.Electrical.norm_one_sub_mul_mem`: `1 - ρ_s ρ_L ≤ |1 - Γ_s Γ_L| ≤ 1 + ρ_s ρ_L`.
* `Cslib.Electrical.TwoPort.norm_terminate_sub_le`,
  `Cslib.Electrical.TwoPort.exists_norm_terminate_sub_eq`: the input-reflection disk.

## References

The definitions follow [D. M. Pozar, *Microwave Engineering*, 4th ed., Wiley, 2012][Pozar2012],
Chapters 2 and 12 (§12.1 for the two-port gains). The reflection coefficient is his (2.35)
(p. 57) and (12.1) (p. 559). The mismatch ratio is his transducer gain (12.13) (p. 561) for a
through connection (`S₁₁ = S₂₂ = 0`, `S₁₂ = S₂₁ = 1`); its equality case is conjugate matching,
his (2.80) (p. 78). His powers are `Re (V conj I) / 2`, half of the quantity used here. The
input-reflection formula is his (12.3a) (p. 560) and Example 4.7 (p. 197). Pozar does not state
the mismatch-uncertainty interval or the input-reflection disk, which are proved here; his bound
(12.45) (p. 576) on the unilateral approximation has the same `1 / (1 ± x)²` form. The proofs
here do not follow a source.
-/

public section

open Complex ComplexConjugate

namespace Cslib.Electrical

/-- The **reflection coefficient** of an impedance `Z` for the reference impedance `z0`:
`(Z - z0) / (Z + z0)`. -/
@[expose] noncomputable def reflection (z0 : ℝ) (Z : ℂ) : ℂ := (Z - z0) / (Z + z0)

/-- The **mismatch factor** `1 / |1 - Γ_s Γ_L|²`. -/
@[expose] noncomputable def mismatchFactor (Γs ΓL : ℂ) : ℝ := (‖1 - Γs * ΓL‖ ^ 2)⁻¹

/-- The **mismatch ratio** `(1 - |Γ_s|²)(1 - |Γ_L|²) / |1 - Γ_s Γ_L|²`, the delivered power as a
fraction of the available power. -/
@[expose] noncomputable def mismatchRatio (Γs ΓL : ℂ) : ℝ :=
  (1 - ‖Γs‖ ^ 2) * (1 - ‖ΓL‖ ^ 2) * mismatchFactor Γs ΓL

/-- `1 - |Γ|² = 4 z0 Re Z / |Z + z0|²`. -/
theorem one_sub_sq_norm_reflection {z0 : ℝ} {Z : ℂ} (hZ : Z + z0 ≠ 0) :
    1 - ‖reflection z0 Z‖ ^ 2 = 4 * z0 * Z.re / ‖Z + z0‖ ^ 2 := by
  have h : ‖Z + z0‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hZ)
  rw [reflection, norm_div, div_pow, eq_div_iff h, sub_mul, div_mul_cancel₀ _ h,
    Complex.sq_norm, Complex.sq_norm, normSq_apply, normSq_apply]
  simp only [add_re, add_im, sub_re, sub_im, ofReal_re, ofReal_im, one_mul]
  ring

/-- `1 - Γ_s Γ_L = 2 z0 (Z_s + Z_L) / ((Z_s + z0)(Z_L + z0))`. -/
theorem one_sub_reflection_mul {z0 : ℝ} {Zs ZL : ℂ} (hs : Zs + z0 ≠ 0) (hl : ZL + z0 ≠ 0) :
    1 - reflection z0 Zs * reflection z0 ZL = 2 * z0 * (Zs + ZL) / ((Zs + z0) * (ZL + z0)) := by
  rw [reflection, reflection]
  field_simp
  ring

/-- `|1 - a b|² - (1 - |a|²)(1 - |b|²) = |a - conj b|²`. -/
theorem sq_norm_one_sub_mul_sub (a b : ℂ) :
    ‖1 - a * b‖ ^ 2 - (1 - ‖a‖ ^ 2) * (1 - ‖b‖ ^ 2) = ‖a - conj b‖ ^ 2 := by
  simp only [Complex.sq_norm, normSq_apply, sub_re, sub_im, mul_re, mul_im, one_re, one_im,
    conj_re, conj_im]
  ring

/-- **Delivered power.** A source `V_s` with internal impedance `Z_s` (`Re Z_s > 0`) drives a
load `Z_L`: with `I = V_s / (Z_s + Z_L)` and `V = Z_L I`, the power `Re (V conj I)` is the
available power `|V_s|² / (4 Re Z_s)` times the mismatch ratio of their reflection coefficients
for any real reference `z0 > 0`. -/
theorem re_mul_conj_eq_mismatchRatio {z0 : ℝ} (hz0 : 0 < z0) {Vs Zs ZL : ℂ} (hRs : 0 < Zs.re)
    (hsl : Zs + ZL ≠ 0) (hl : ZL + z0 ≠ 0) :
    (ZL * (Vs / (Zs + ZL)) * conj (Vs / (Zs + ZL))).re =
      ‖Vs‖ ^ 2 / (4 * Zs.re) * mismatchRatio (reflection z0 Zs) (reflection z0 ZL) := by
  have hs : Zs + z0 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    rw [add_re, ofReal_re, zero_re] at this
    linarith
  have hsl' : ‖Zs + ZL‖ ≠ 0 := norm_ne_zero_iff.2 hsl
  have hs' : ‖Zs + z0‖ ≠ 0 := norm_ne_zero_iff.2 hs
  have hl' : ‖ZL + z0‖ ≠ 0 := norm_ne_zero_iff.2 hl
  have hlhs : (ZL * (Vs / (Zs + ZL)) * conj (Vs / (Zs + ZL))).re =
      ZL.re * ‖Vs‖ ^ 2 / ‖Zs + ZL‖ ^ 2 := by
    rw [mul_assoc, Complex.mul_conj, Complex.re_mul_ofReal, normSq_div,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    ring
  rw [hlhs, mismatchRatio, mismatchFactor, one_sub_sq_norm_reflection hs,
    one_sub_sq_norm_reflection hl, one_sub_reflection_mul hs hl, norm_div, norm_mul, norm_mul,
    norm_mul, norm_ofNat, Complex.norm_real, Real.norm_of_nonneg hz0.le]
  field_simp
  ring

/-- **The mismatch ratio is at most `1`.** -/
theorem mismatchRatio_le_one (Γs ΓL : ℂ) (h : 1 - Γs * ΓL ≠ 0) : mismatchRatio Γs ΓL ≤ 1 := by
  have hpos : 0 < ‖1 - Γs * ΓL‖ ^ 2 := by positivity
  rw [mismatchRatio, mismatchFactor, ← div_eq_mul_inv, div_le_one hpos]
  have := sq_norm_one_sub_mul_sub Γs ΓL
  nlinarith [sq_nonneg ‖Γs - conj ΓL‖]

/-- **Conjugate match**: the mismatch ratio is `1` exactly when `Γ_L = conj Γ_s`. -/
theorem mismatchRatio_eq_one_iff {Γs ΓL : ℂ} (h : 1 - Γs * ΓL ≠ 0) :
    mismatchRatio Γs ΓL = 1 ↔ ΓL = conj Γs := by
  have hpos : 0 < ‖1 - Γs * ΓL‖ ^ 2 := by positivity
  rw [mismatchRatio, mismatchFactor, ← div_eq_mul_inv, div_eq_one_iff_eq hpos.ne']
  have e := sq_norm_one_sub_mul_sub Γs ΓL
  constructor
  · intro h1
    have : ‖Γs - conj ΓL‖ ^ 2 = 0 := by linarith
    have h0 : Γs - conj ΓL = 0 := by simpa using this
    rw [sub_eq_zero] at h0
    rw [h0, Complex.conj_conj]
  · rintro rfl
    rw [Complex.conj_conj, sub_self, norm_zero] at e
    linarith

/-- `1 - ρ_s ρ_L ≤ |1 - Γ_s Γ_L| ≤ 1 + ρ_s ρ_L` for `|Γ_s| ≤ ρ_s` and `|Γ_L| ≤ ρ_L`, over any
normed field. -/
theorem norm_one_sub_mul_mem {𝕜 : Type*} [NormedField 𝕜] {ρs ρL : ℝ} {Γs ΓL : 𝕜}
    (hs : ‖Γs‖ ≤ ρs) (hl : ‖ΓL‖ ≤ ρL) :
    1 - ρs * ρL ≤ ‖1 - Γs * ΓL‖ ∧ ‖1 - Γs * ΓL‖ ≤ 1 + ρs * ρL := by
  have hp : ‖Γs * ΓL‖ ≤ ρs * ρL := norm_mul_le_of_le hs hl
  refine ⟨?_, ?_⟩
  · have := norm_sub_norm_le (1 : 𝕜) (Γs * ΓL)
    rw [norm_one] at this
    linarith
  · have := norm_sub_le (1 : 𝕜) (Γs * ΓL)
    rw [norm_one] at this
    linarith

/-- **The mismatch-factor interval**: for `|Γ_s| ≤ ρ_s`, `|Γ_L| ≤ ρ_L` and `ρ_s ρ_L < 1`,
`1 / (1 + ρ_s ρ_L)² ≤ 1 / |1 - Γ_s Γ_L|² ≤ 1 / (1 - ρ_s ρ_L)²`. -/
theorem mismatchFactor_mem_Icc {ρs ρL : ℝ} (hρ : ρs * ρL < 1) {Γs ΓL : ℂ} (hs : ‖Γs‖ ≤ ρs)
    (hl : ‖ΓL‖ ≤ ρL) :
    mismatchFactor Γs ΓL ∈ Set.Icc ((1 + ρs * ρL) ^ 2)⁻¹ ((1 - ρs * ρL) ^ 2)⁻¹ := by
  obtain ⟨h1, h2⟩ := norm_one_sub_mul_mem hs hl
  have hd : 0 < 1 - ρs * ρL := by linarith
  have hn : 0 < ‖1 - Γs * ΓL‖ := hd.trans_le h1
  exact ⟨inv_anti₀ (by positivity) (pow_le_pow_left₀ hn.le h2 2),
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hd.le h1 2)⟩

/-- The mismatch factors of all reflection coefficients in the disks `‖Γ_s‖ ≤ ρ_s`,
`‖Γ_L‖ ≤ ρ_L`. -/
@[expose] def mismatchFactors (ρs ρL : ℝ) : Set ℝ :=
  {M | ∃ Γs ΓL : ℂ, ‖Γs‖ ≤ ρs ∧ ‖ΓL‖ ≤ ρL ∧ M = mismatchFactor Γs ΓL}

/-- **The largest mismatch factor** is `1 / (1 - ρ_s ρ_L)²`, at `Γ_s = ρ_s`, `Γ_L = ρ_L`. -/
theorem isGreatest_mismatchFactor {ρs ρL : ℝ} (hs : 0 ≤ ρs) (hl : 0 ≤ ρL) (hρ : ρs * ρL < 1) :
    IsGreatest (mismatchFactors ρs ρL) ((1 - ρs * ρL) ^ 2)⁻¹ := by
  refine ⟨⟨ρs, ρL, by simp [abs_of_nonneg hs], by simp [abs_of_nonneg hl], ?_⟩, ?_⟩
  · rw [mismatchFactor, ← ofReal_mul, ← ofReal_one, ← ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  · rintro _ ⟨Γs, ΓL, h1, h2, rfl⟩
    exact (mismatchFactor_mem_Icc hρ h1 h2).2

/-- **The smallest mismatch factor** is `1 / (1 + ρ_s ρ_L)²`, at `Γ_s = ρ_s`, `Γ_L = -ρ_L`. -/
theorem isLeast_mismatchFactor {ρs ρL : ℝ} (hs : 0 ≤ ρs) (hl : 0 ≤ ρL) (hρ : ρs * ρL < 1) :
    IsLeast (mismatchFactors ρs ρL) ((1 + ρs * ρL) ^ 2)⁻¹ := by
  refine ⟨⟨ρs, -ρL, by simp [abs_of_nonneg hs], by simp [abs_of_nonneg hl], ?_⟩, ?_⟩
  · rw [mismatchFactor, mul_neg, sub_neg_eq_add, ← ofReal_mul, ← ofReal_one, ← ofReal_add,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  · rintro _ ⟨Γs, ΓL, h1, h2, rfl⟩
    exact (mismatchFactor_mem_Icc hρ h1 h2).1

/-- The mismatch ratios of all reflection coefficients in the disks `‖Γ_s‖ ≤ ρ_s`,
`‖Γ_L‖ ≤ ρ_L`. -/
@[expose] def mismatchRatios (ρs ρL : ℝ) : Set ℝ :=
  {r | ∃ Γs ΓL : ℂ, ‖Γs‖ ≤ ρs ∧ ‖ΓL‖ ≤ ρL ∧ r = mismatchRatio Γs ΓL}

/-- **The smallest mismatch ratio** for `|Γ_s| ≤ ρ_s ≤ 1`, `|Γ_L| ≤ ρ_L ≤ 1` (with
`ρ_s ρ_L < 1`) is `(1 - ρ_s²)(1 - ρ_L²) / (1 + ρ_s ρ_L)²`, at `Γ_s = ρ_s`, `Γ_L = -ρ_L`: the
worst-case mismatch loss. -/
theorem isLeast_mismatchRatio {ρs ρL : ℝ} (hs : 0 ≤ ρs) (hl : 0 ≤ ρL) (hs1 : ρs ≤ 1)
    (hl1 : ρL ≤ 1) (hρ : ρs * ρL < 1) :
    IsLeast (mismatchRatios ρs ρL) ((1 - ρs ^ 2) * (1 - ρL ^ 2) * ((1 + ρs * ρL) ^ 2)⁻¹) := by
  refine ⟨⟨ρs, -ρL, by simp [abs_of_nonneg hs], by simp [abs_of_nonneg hl], ?_⟩, ?_⟩
  · rw [mismatchRatio, mismatchFactor, mul_neg, sub_neg_eq_add, ← ofReal_mul, ← ofReal_one,
      ← ofReal_add, Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_neg, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  · rintro _ ⟨Γs, ΓL, h1, h2, rfl⟩
    have hf := (mismatchFactor_mem_Icc hρ h1 h2).1
    have ha : 1 - ρs ^ 2 ≤ 1 - ‖Γs‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2]
    have hb : 1 - ρL ^ 2 ≤ 1 - ‖ΓL‖ ^ 2 := by
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2]
    have ha0 : 0 ≤ 1 - ρs ^ 2 := by nlinarith
    have hb0 : 0 ≤ 1 - ρL ^ 2 := by nlinarith
    rw [mismatchRatio]
    exact mul_le_mul (mul_le_mul ha hb hb0 (ha0.trans ha)) hf (by positivity)
      (mul_nonneg (ha0.trans ha) (hb0.trans hb))

namespace TwoPort

/-- **The input-reflection disk under an uncertain load**: for `|Γ| ≤ ρ` with `|S₂₂| ρ < 1`,
`|Γ_in - S₁₁| ≤ |S₁₂ S₂₁| ρ / (1 - |S₂₂| ρ)`. -/
theorem norm_terminate_sub_le (S : Matrix (Fin 2) (Fin 2) ℂ) {ρ : ℝ} {Γ : ℂ} (hΓ : ‖Γ‖ ≤ ρ)
    (h : ‖S 1 1‖ * ρ < 1) :
    ‖terminate S Γ - S 0 0‖ ≤ ‖S 0 1 * S 1 0‖ * ρ / (1 - ‖S 1 1‖ * ρ) := by
  have hd : 1 - ‖S 1 1‖ * ρ ≤ ‖1 - S 1 1 * Γ‖ := by
    have := norm_sub_norm_le (1 : ℂ) (S 1 1 * Γ)
    rw [norm_one, norm_mul] at this
    nlinarith [mul_le_mul_of_nonneg_left hΓ (norm_nonneg (S 1 1))]
  have hpos : 0 < 1 - ‖S 1 1‖ * ρ := by linarith
  rw [terminate, add_sub_cancel_left, norm_div, norm_mul]
  rw [div_le_div_iff₀ (hpos.trans_le hd) hpos]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hΓ (norm_nonneg _)) hd hpos.le
    (mul_nonneg (norm_nonneg _) ((norm_nonneg Γ).trans hΓ))

/-- **The bound is attained** on the circle `|Γ| = ρ`, at `Γ = ρ conj S₂₂ / |S₂₂|` (any point of
the circle when `S₂₂ = 0`). -/
theorem exists_norm_terminate_sub_eq (S : Matrix (Fin 2) (Fin 2) ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ‖S 1 1‖ * ρ < 1) :
    ∃ Γ : ℂ, ‖Γ‖ = ρ ∧
      ‖terminate S Γ - S 0 0‖ = ‖S 0 1 * S 1 0‖ * ρ / (1 - ‖S 1 1‖ * ρ) := by
  by_cases h0 : S 1 1 = 0
  · refine ⟨ρ, by simp [abs_of_nonneg hρ], ?_⟩
    rw [terminate, add_sub_cancel_left, h0]
    simp [abs_of_nonneg hρ]
  · have hn : ‖S 1 1‖ ≠ 0 := norm_ne_zero_iff.2 h0
    set Γ : ℂ := (ρ / ‖S 1 1‖ : ℝ) * conj (S 1 1)
    have hΓ : ‖Γ‖ = ρ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hρ (norm_nonneg _)),
        Complex.norm_conj, div_mul_cancel₀ _ hn]
    have e : S 1 1 * Γ = ((‖S 1 1‖ * ρ : ℝ) : ℂ) := by
      rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← ofReal_mul]
      congr 1
      field_simp
    refine ⟨Γ, hΓ, ?_⟩
    rw [terminate, add_sub_cancel_left, mul_div_assoc, e, norm_mul, norm_div, hΓ, ← ofReal_one,
      ← ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    ring

end TwoPort

end Cslib.Electrical
