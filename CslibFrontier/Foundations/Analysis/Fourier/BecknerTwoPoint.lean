/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.MeasureTheory.Integral.MinkowskiIntegral
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.ConjExponents
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.UniformOn

import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity
import CslibFrontier.Foundations.BooleanAnalysis.Hypercontractivity.TwoPoint
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Positivity.Finset -- shake: keep
import Mathlib.Tactic.Ring

/-!
# Beckner's Complex Two-Point Inequality

This module formalizes Lemma 1 (eq. `[9]`) of [Beckner1975] (p. 639):

* **Beckner's complex two-point inequality** ([Beckner1975], Lemma 1, eq. `[9]`,
  `norm_add_mul_I_sqrt_twoPoint_le`): for `1 < p ≤ 2`, `1 / p + 1 / q = 1`, and
  `ω = Complex.I * Real.sqrt (p - 1)`, every `a, b : ℂ` satisfies
  `((‖a + ω * b‖ ^ q + ‖a - ω * b‖ ^ q) / 2) ^ (1 / q) ≤`
  `((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p)`.
  The proof reduces to `a = 1`, `b = x + i y`, applies Minkowski's inequality in `L^{q/2}` and
  reverse Minkowski's inequality in `L^{p/2}` on `Fin 2`, and closes via the real `(p, 2)` and
  `(2, q)` two-point inequalities from `Cslib.BitString`.
* **Two-point kernel operator** (`twoPointKernel`, `eLpNorm_twoPointOp_le`): on `Bool` equipped
  with `ProbabilityTheory.uniformOn (Set.univ : Set Bool)`, the kernel operator
  `kernelOp (ProbabilityTheory.uniformOn Set.univ) (twoPointKernel (I * √(p - 1)))` contracts
  `L^p → L^q`.

## Main definitions

* `Cslib.ForMathlib.Analysis.Fourier.twoPointKernel`: the Bernoulli two-point kernel
  `1 + ω * signVal x * signVal y`.

## Main results

* `Cslib.ForMathlib.Analysis.Fourier.norm_add_mul_I_sqrt_twoPoint_le`: Beckner's complex two-point
  inequality ([Beckner1975], Lemma 1, eq. `[9]`).
* `Cslib.ForMathlib.Analysis.Fourier.eLpNorm_twoPointOp_le`: the two-point operator
  `kernelOp (ProbabilityTheory.uniformOn Set.univ) (twoPointKernel (I * √(p - 1)))` contracts
  `L^p → L^q` on `Bool` with uniform probability measure.

## References

* [W. Beckner, *Inequalities in Fourier Analysis on $R^n$*][Beckner1975], Lemma 1, eq. `[9]`,
  p. 639.
-/

public section

open MeasureTheory Complex Real Cslib.ForMathlib.MeasureTheory
open scoped ENNReal Finset

namespace Cslib.ForMathlib.Analysis.Fourier

/-! ### Real two-point and Minkowski inequalities on `Fin 2` -/

section TwoPoint

/-- Real `(p, 2)` two-point inequality for `1 ≤ p ≤ 2`
(`1 + (p - 1) * x ^ 2 ≤ ((|1 + x| ^ p + |1 - x| ^ p) / 2) ^ (2 / p)`), derived from
`Cslib.BitString.sq_add_sq_mul_sq_rpow_le`. -/
private theorem real_twoPoint_p_two {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (x : ℝ) :
    1 + (p - 1) * x ^ 2 ≤ ((|1 + x| ^ p + |1 - x| ^ p) / 2) ^ (2 / p) := by
  have hp0 : 0 < p := by linarith
  have hbase := Cslib.BitString.sq_add_sq_mul_sq_rpow_le (a := 1) (b := x) (ρ := √(p - 1))
    hp1 hp2 (sq_sqrt (sub_nonneg.2 hp1)).le
  rw [one_pow, sq_sqrt (sub_nonneg.2 hp1)] at hbase
  have hrhs := rpow_le_rpow (rpow_nonneg (by positivity) _) hbase (by positivity : 0 ≤ 2 / p)
  rw [← rpow_mul (by positivity), show (p / 2) * (2 / p) = 1 by field_simp, rpow_one] at hrhs
  exact hrhs

/-- Real `(2, q)` two-point inequality for `2 ≤ q`
(`((|1 + (√(q - 1))⁻¹ * y| ^ q + |1 - (√(q - 1))⁻¹ * y| ^ q) / 2) ^ (2 / q) ≤ 1 + y ^ 2`),
derived from `Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two` on one bit. -/
private theorem real_twoPoint_two_q {q : ℝ} (hq2 : 2 ≤ q) (y : ℝ) :
    ((|1 + (√(q - 1))⁻¹ * y| ^ q + |1 - (√(q - 1))⁻¹ * y| ^ q) / 2) ^ (2 / q) ≤ 1 + y ^ 2 := by
  set r := (√(q - 1))⁻¹
  let f : (Unit → Bool) → ℝ := fun x => if x () then 1 - y else 1 + y
  have hsq := pow_le_pow_left₀ (Cslib.lpNorm_nonneg _ _)
    (Cslib.BitString.lpNorm_noiseOp_le_lpNorm_two (ι := Unit) hq2
      (inv_nonneg.2 (sqrt_nonneg _)) le_rfl f) 2
  rw [Cslib.lpNorm_two_sq, Fintype.expect_unique_bool, Cslib.lpNorm, Fintype.expect_unique_bool,
    ← rpow_natCast (n := 2), ← rpow_mul (by positivity)] at hsq
  simp only [Cslib.BitString.noiseOp_unit, Bool.not_false, Bool.not_true, f, Bool.false_eq_true,
    ↓reduceIte, Nat.cast_ofNat] at hsq
  have h1 : q⁻¹ * 2 = 2 / q := by ring
  have h2 : (1 + r) / 2 * (1 + y) + (1 - r) / 2 * (1 - y) = 1 + r * y ∧
      (1 + r) / 2 * (1 - y) + (1 - r) / 2 * (1 + y) = 1 - r * y := ⟨by ring, by ring⟩
  dsimp only [r] at h2 ⊢
  rw [h1, h2.1, h2.2] at hsq
  linarith

/-- Binary Minkowski inequality for averages (`1 ≤ r`). -/
private theorem minkowski_two_avg {r : ℝ} (a₁ a₂ b₁ b₂ : ℝ) (hr : 1 ≤ r) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    (((a₁ + b₁) ^ r + (a₂ + b₂) ^ r) / 2) ^ (1 / r) ≤
      ((a₁ ^ r + a₂ ^ r) / 2) ^ (1 / r) + ((b₁ ^ r + b₂ ^ r) / 2) ^ (1 / r) := by
  have hmink := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := ![a₁, a₂]) (g := ![b₁, b₂]) hr
    (fun i _ => by fin_cases i <;> assumption) (fun i _ => by fin_cases i <;> assumption)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hmink
  have h2 : (0 : ℝ) ≤ 2⁻¹ := by norm_num
  rw [div_eq_mul_inv _ 2, div_eq_mul_inv _ 2, div_eq_mul_inv _ 2,
    mul_rpow (by positivity) h2, mul_rpow (by positivity) h2, mul_rpow (by positivity) h2,
    ← add_mul]
  exact mul_le_mul_of_nonneg_right hmink (by positivity)

/-- Two-term reverse Minkowski inequality for `0 < θ ≤ 1`. -/
private theorem reverse_minkowski_two_avg {θ : ℝ} (a₁ a₂ b₁ b₂ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    ((a₁ ^ θ + a₂ ^ θ) / 2) ^ (1 / θ) + ((b₁ ^ θ + b₂ ^ θ) / 2) ^ (1 / θ) ≤
      (((a₁ + b₁) ^ θ + (a₂ + b₂) ^ θ) / 2) ^ (1 / θ) := by
  have hmink := Real.Lp_add_le_of_nonneg (s := Finset.univ) (f := ![a₁ ^ θ, b₁ ^ θ])
    (g := ![a₂ ^ θ, b₂ ^ θ]) (one_le_one_div hθ0 hθ1)
    (fun i _ => by fin_cases i <;> exact Real.rpow_nonneg (by assumption) _)
    (fun i _ => by fin_cases i <;> exact Real.rpow_nonneg (by assumption) _)
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_div_one_div,
    ← Real.rpow_mul ha₁, ← Real.rpow_mul ha₂, ← Real.rpow_mul hb₁, ← Real.rpow_mul hb₂,
    mul_one_div_cancel hθ0.ne', Real.rpow_one] at hmink
  have hpow := Real.rpow_le_rpow (by positivity) hmink (by positivity : 0 ≤ 1 / θ)
  rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hθ0.ne', Real.rpow_one] at hpow
  simp_rw [div_eq_mul_inv _ (2 : ℝ)]
  rw [mul_rpow (by positivity) (by positivity), mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) (by positivity), ← add_mul]
  exact mul_le_mul_of_nonneg_right hpow (by positivity)

private lemma avg_rpow_self {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) :
    ((t ^ s + t ^ s) / 2) ^ (1 / s) = t := by
  rw [show (t ^ s + t ^ s) / 2 = t ^ s by ring, ← rpow_mul ht,
    mul_one_div_cancel hs.ne', rpow_one]

/-- Normalized (`a = 1`) case of Beckner's complex two-point inequality ([Beckner1975],
Lemma 1, eq. `[9]`). -/
private theorem norm_add_mul_I_sqrt_twoPoint_one {p q : ℝ} (hpq : Real.HolderConjugate p q)
    (hp2 : p ≤ 2) (b : ℂ) :
    ((‖(1 : ℂ) + (I * ↑(√(p - 1))) * b‖ ^ q +
        ‖(1 : ℂ) - (I * ↑(√(p - 1))) * b‖ ^ q) / 2) ^ (1 / q) ≤
      ((‖(1 : ℂ) + b‖ ^ p + ‖(1 : ℂ) - b‖ ^ p) / 2) ^ (1 / p) := by
  have hp1 : 1 < p := hpq.lt
  have hq2 : 2 ≤ q := by nlinarith [hpq.mul_eq_add]
  have hconj : √(p - 1) = (√(q - 1))⁻¹ := eq_inv_of_mul_eq_one_left <| by
    rw [← sqrt_mul (by linarith), show (p - 1) * (q - 1) = 1 by linarith [hpq.mul_eq_add], sqrt_one]
  set r := √(p - 1)
  have hsq_pow (s : ℝ) (z : ℂ) : ‖z‖ ^ s = (‖z‖ ^ 2) ^ (s / 2) := by
    rw [← rpow_natCast (n := 2), ← rpow_mul (norm_nonneg z)]; ring_nf
  have habs (s t : ℝ) : (t ^ 2) ^ (s / 2) = |t| ^ s := by
    rw [← sq_abs t, ← rpow_natCast (n := 2), ← rpow_mul (abs_nonneg t)]; ring_nf
  have hmink := minkowski_two_avg ((1 - r * b.im) ^ 2) ((1 + r * b.im) ^ 2) (r ^ 2 * b.re ^ 2)
    (r ^ 2 * b.re ^ 2) (by linarith : 1 ≤ q / 2) (sq_nonneg _) (sq_nonneg _)
    (by positivity) (by positivity)
  rw [show 1 / (q / 2) = 2 / q by ring,
    show 2 / q = 1 / (q / 2) by ring,
    avg_rpow_self (half_pos hpq.symm.pos) (by positivity),
    show 1 / (q / 2) = 2 / q by ring, habs, habs, add_comm (|1 - r * b.im| ^ q)] at hmink
  have hup := hmink.trans <| add_le_add_left (show ((|1 + r * b.im| ^ q + |1 - r * b.im| ^ q) / 2) ^
    (2 / q) ≤ 1 + b.im ^ 2 by rw [hconj]; exact real_twoPoint_two_q hq2 b.im) _
  have hrev := reverse_minkowski_two_avg ((1 + b.re) ^ 2) ((1 - b.re) ^ 2) (b.im ^ 2) (b.im ^ 2)
    (by linarith : 0 < p / 2) (by linarith) (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) (sq_nonneg _)
  rw [avg_rpow_self (half_pos hpq.pos) (sq_nonneg _), show 1 / (p / 2) = 2 / p by ring,
    habs, habs] at hrev
  have hlo := (add_le_add_left (real_twoPoint_p_two hp1.le hp2 b.re) _).trans hrev
  have hnorm_eq :
      ‖(1 : ℂ) + (I * ↑r) * b‖ ^ 2 = (1 - r * b.im) ^ 2 + r ^ 2 * b.re ^ 2 ∧
      ‖(1 : ℂ) - (I * ↑r) * b‖ ^ 2 = (1 + r * b.im) ^ 2 + r ^ 2 * b.re ^ 2 ∧
      ‖(1 : ℂ) + b‖ ^ 2 = (1 + b.re) ^ 2 + b.im ^ 2 ∧
      ‖(1 : ℂ) - b‖ ^ 2 = (1 - b.re) ^ 2 + b.im ^ 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Complex.sq_norm, Complex.normSq_apply] <;>
      ring
  have hsq : ((‖(1 : ℂ) + (I * ↑r) * b‖ ^ q + ‖(1 : ℂ) - (I * ↑r) * b‖ ^ q) / 2) ^ (2 / q) ≤
      ((‖(1 : ℂ) + b‖ ^ p + ‖(1 : ℂ) - b‖ ^ p) / 2) ^ (2 / p) := by
    rw [hsq_pow q, hsq_pow q, hsq_pow p, hsq_pow p, hnorm_eq.1, hnorm_eq.2.1,
      hnorm_eq.2.2.1, hnorm_eq.2.2.2]
    have hr2 : r ^ 2 = p - 1 := sq_sqrt (by linarith)
    rw [hr2] at hup ⊢
    linarith
  have hhalf := rpow_le_rpow (rpow_nonneg (by positivity) _) hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rwa [← rpow_mul (by positivity), ← rpow_mul (by positivity),
    show (2 / q) * (1 / 2) = 1 / q by ring, show (2 / p) * (1 / 2) = 1 / p by ring] at hhalf

/-- **Beckner's Complex Two-Point Inequality** ([Beckner1975], Lemma 1, eq. `[9]`):
for `1 < p ≤ 2` with Hölder conjugate `q` (`1 / p + 1 / q = 1`) and `ω = I * √(p - 1)`,
every `a, b : ℂ` satisfies
`((‖a + ω * b‖ ^ q + ‖a - ω * b‖ ^ q) / 2) ^ (1 / q) ≤ ((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p)`.
-/
theorem norm_add_mul_I_sqrt_twoPoint_le {p q : ℝ} (hpq : Real.HolderConjugate p q) (hp2 : p ≤ 2)
    (a b : ℂ) :
    ((‖a + (I * ↑(√(p - 1))) * b‖ ^ q + ‖a - (I * ↑(√(p - 1))) * b‖ ^ q) / 2) ^ (1 / q) ≤
      ((‖a + b‖ ^ p + ‖a - b‖ ^ p) / 2) ^ (1 / p) := by
  by_cases ha : a = 0
  · subst ha
    simp only [zero_add, zero_sub, norm_neg, Complex.norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg (sqrt_nonneg _),
      avg_rpow_self hpq.symm.pos (mul_nonneg (sqrt_nonneg _) (norm_nonneg _)),
      avg_rpow_self hpq.pos (norm_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg b) (sqrt_le_one.2 (by linarith [hpq.lt]))
  · have factor (r : ℝ) (hr : 0 < r) (u : ℂ) :
        ‖a‖ * ((‖1 + u‖ ^ r + ‖1 - u‖ ^ r) / 2) ^ (1 / r) =
          ((‖a + a * u‖ ^ r + ‖a - a * u‖ ^ r) / 2) ^ (1 / r) := by
      conv_lhs => rw [show ‖a‖ = (‖a‖ ^ r) ^ (1 / r) by
        rw [← rpow_mul (norm_nonneg a), mul_one_div_cancel hr.ne', rpow_one]]
      have ha0 := norm_nonneg a
      rw [← mul_rpow (rpow_nonneg ha0 _) (by positivity), ← mul_div_assoc, mul_add,
        ← mul_rpow ha0 (norm_nonneg _), ← mul_rpow ha0 (norm_nonneg _),
        ← Complex.norm_mul, ← Complex.norm_mul,
        show a * (1 + u) = a + a * u by ring, show a * (1 - u) = a - a * u by ring]
    have hmul := mul_le_mul_of_nonneg_left (norm_add_mul_I_sqrt_twoPoint_one hpq hp2 (b / a))
      (norm_nonneg a)
    rw [factor q hpq.symm.pos, factor p hpq.pos] at hmul
    rwa [show a * ((I * ↑(√(p - 1))) * (b / a)) = (I * ↑(√(p - 1))) * b by field_simp,
      show a * (b / a) = b by field_simp] at hmul

end TwoPoint

section KernelOp

private lemma integral_uniformOn_bool (f : Bool → ℂ) :
    ∫ x, f x ∂ProbabilityTheory.uniformOn (Set.univ : Set Bool) =
      (2 : ℝ)⁻¹ • (f false + f true) := by
  have hs (b : Bool) :
      (ProbabilityTheory.uniformOn (Set.univ : Set Bool)).real {b} = (2 : ℝ)⁻¹ := by
    rw [Measure.real_def, ProbabilityTheory.uniformOn_univ, Measure.count_singleton,
      Fintype.card_bool, Nat.cast_ofNat, one_div, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [integral_fintype .of_finite, Fintype.univ_bool, Finset.sum_pair (by decide : true ≠ false),
    hs, hs, ← smul_add, add_comm (f true)]

private lemma lintegral_uniformOn_bool (f : Bool → ℝ≥0∞) :
    ∫⁻ x, f x ∂ProbabilityTheory.uniformOn (Set.univ : Set Bool) =
      (2 : ℝ≥0∞)⁻¹ * (f false + f true) := by
  have hs (b : Bool) : ProbabilityTheory.uniformOn (Set.univ : Set Bool) {b} = (2 : ℝ≥0∞)⁻¹ := by
    rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, Fintype.card_bool,
      Nat.cast_ofNat, one_div]
  rw [lintegral_fintype, Fintype.sum_bool, hs false, hs true]
  ring

/-- The Bernoulli two-point kernel `K_ω(y, x) = 1 + ω * signVal y * signVal x` on `Bool`. -/
noncomputable def twoPointKernel (ω : ℂ) (y x : Bool) : ℂ :=
  1 + ω * (Cslib.BitString.signVal y : ℂ) * (Cslib.BitString.signVal x : ℂ)

/-- Unfolding lemma for `twoPointKernel`. -/
theorem twoPointKernel_apply (ω : ℂ) (y x : Bool) :
    twoPointKernel ω y x =
      1 + ω * (Cslib.BitString.signVal y : ℂ) * (Cslib.BitString.signVal x : ℂ) := by
  rfl

private lemma twoPointOp_apply (ω : ℂ) (f : Bool → ℂ) (y : Bool) :
    kernelOp (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) (twoPointKernel ω) f y =
      ((f false + f true) / 2) +
        (Cslib.BitString.signVal y : ℂ) * ω * ((f false - f true) / 2) := by
  rw [kernelOp_apply, integral_uniformOn_bool]
  simp only [twoPointKernel, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true,
    real_smul]
  cases y <;> simp <;> ring

/-- **Two-point operator contraction** ([Beckner1975], Lemma 1, operator form): for `1 < p ≤ 2`
with Hölder conjugate `q` and `ω = I * √(p - 1)`, the two-point kernel operator
`kernelOp (ProbabilityTheory.uniformOn Set.univ) (twoPointKernel ω)` maps
`L^p(uniformOn Set.univ)` to `L^q(uniformOn Set.univ)` with norm at most `1`. -/
theorem eLpNorm_twoPointOp_le {p q : ℝ} (hpq : Real.HolderConjugate p q) (hp2 : p ≤ 2)
    (f : Bool → ℂ) :
    eLpNorm (kernelOp (ProbabilityTheory.uniformOn (Set.univ : Set Bool))
        (twoPointKernel (I * ↑(√(p - 1)))) f)
        (ENNReal.ofReal q) (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) ≤
      eLpNorm f (ENNReal.ofReal p) (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) := by
  have hp0 : 0 < p := by linarith [hpq.lt]
  have hq0 : 0 < q := by linarith [hpq.symm.lt]
  have havg (g : Bool → ℂ) (r : ℝ) (hr : 0 < r) :
      eLpNorm g (ENNReal.ofReal r) (ProbabilityTheory.uniformOn (Set.univ : Set Bool)) =
        ENNReal.ofReal (((‖g false‖ ^ r + ‖g true‖ ^ r) / 2) ^ (1 / r)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hr).ne'
      ENNReal.ofReal_ne_top Measurable.of_discrete.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofReal hr.le, lintegral_uniformOn_bool]
    have hpow_ofReal (z : ℂ) : ‖z‖ₑ ^ r = ENNReal.ofReal (‖z‖ ^ r) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg z) hr.le]
    have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (zero_lt_two : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
    rw [hpow_ofReal, hpow_ofReal, h2, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    congr 2; ring
  rw [havg _ q hq0, havg f p hp0, ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have h1 :=
    norm_add_mul_I_sqrt_twoPoint_le hpq hp2 ((f false + f true) / 2) ((f false - f true) / 2)
  simp only [twoPointOp_apply, Cslib.BitString.signVal_false, Cslib.BitString.signVal_true,
    sub_eq_add_neg] at h1 ⊢
  simpa [show (f false + f true) / 2 + (f false + -f true) / 2 = f false by ring,
    show (f false + f true) / 2 + -((f false + -f true) / 2) = f true by ring] using h1

end KernelOp

end Cslib.ForMathlib.Analysis.Fourier

end
