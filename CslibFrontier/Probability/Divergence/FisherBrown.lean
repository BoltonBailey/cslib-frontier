/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Probability.Divergence.FisherHellinger
import CslibFrontier.Foundations.Probability.Gaussian.Real
import CslibFrontier.Foundations.Probability.Gaussian.Stein
import CslibFrontier.Probability.Divergence.FisherMixture

/-!
# Brown's identity for a finite dither on a Gaussian floor

Let a dither `D t`, with `t` drawn with weights `w t`, be added to independent Gaussian noise of
variance `v`. The sum has the density `f x = ∑ t, w t φₜ(x)` with `φₜ = φ(· - D t)` the Gaussian
density of mean `D t` and variance `v`. `Probability/Divergence/FisherMixture` shows
`J (f) ≤ 1 / v`, which gives the same advantage bound as the Gaussian floor alone. This file
computes the gap exactly:

`J (f) = 1 / v - (1 / v²) ∫ R`, where
`R x = (∑ s, ∑ t, w s w t (D s - D t)² φₛ(x) φₜ(x)) / (2 f x) ≥ 0`

(`Cslib.Probability.ditherResidual`). Here `R x` is `f x` times the conditional variance of the
dither given the sum `x`, so `∫ R` is the minimum mean-square error of estimating the dither from
the sum, and the identity is the finite-dither case of Brown's identity relating Fisher
information and MMSE.

Since `R ≥ 0`, every lower bound `M ≤ ∫_S R` over any set `S` gives `J (f) ≤ 1 / v - M / v²`
(`Cslib.Probability.fisherInformation_sum_gaussianPDFReal_le_sub`): a certificate needs neither
a bound on the tails nor a lower bound on `f`, only a lower bound on `R` over finitely many cells.
That certificate, which turns a declared dither into an advantage bound strictly below the
Gaussian floor's, is the next step.

**Proof.** `f′ = -(1 / v) ∑ t, w t (x - D t) φₜ` (`hasDerivAt_gaussianPDFReal`), so with
`A = f`, `B = ∑ t, w t (x - D t) φₜ` and `C = ∑ t, w t (x - D t)² φₜ` the integrand of the Fisher
information is `f′² / f = B² / (v² A)`. Lagrange's identity gives `A C - B² = A R`, so
`f′² / f = (C - R) / v²`, and `∫ C = ∑ t, w t v = v`.

**Sources.** For `Y = √snr X + N` with `N` standard Gaussian independent of `X`,
[Guo, Shamai and Verdú][GuoShamaiVerdu2005], Eq. (58), states `J (Y) = 1 - snr · mmse (snr)`.
With `snr = 1 / v` and `X + Z = √v Y` this is `J (X + Z) = (1 - mmse / v) / v`, the identity
above. The name "Brown's identity" is from memory. The finite-dither statement and the proof here,
through Lagrange's identity, are ours.

## Main definitions

* `Cslib.Probability.ditherResidual`: the MMSE density `R` above, with its defining equation
  `Cslib.Probability.ditherResidual_def` and `Cslib.Probability.ditherResidual_nonneg`.

## Main results

* `Cslib.Probability.fisherInformation_sum_gaussianPDFReal_eq`: Brown's identity
  `J (f) = 1 / v - (∫ R) / v²`.
* `Cslib.Probability.fisherInformation_sum_gaussianPDFReal_le_sub`: `M ≤ ∫_S R` gives
  `J (f) ≤ 1 / v - M / v²`.
* `Cslib.Probability.fisherInformation_sum_gaussianPDFReal_lt`: a dither taking two distinct
  values with positive weight has `J (f) < 1 / v`.
* `Cslib.Probability.le_ditherResidual`: a lower bound on `R x` from bounds `c mₜ ≤ φₜ(x) ≤ c uₜ`
  on the Gaussian terms, the cell bound of a certificate.

## References

* [D. Guo, S. Shamai and S. Verdú, *Mutual information and minimum mean-square error in Gaussian
  channels*][GuoShamaiVerdu2005], IEEE Trans. Inform. Theory 51 (4), 2005, pp. 1261–1282,
  doi:10.1109/TIT.2005.844072, arXiv:cs/0412108: Eq. (58).
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped NNReal

variable {T : Type*} [Fintype T] (w D : T → ℝ) (v : ℝ≥0)

/-- The **MMSE density** of a finite dither `D` with weights `w` on a Gaussian floor of variance
`v`: `R x = (∑ s, ∑ t, w s w t (D s - D t)² φₛ(x) φₜ(x)) / (2 f x)`, with `φₜ` the Gaussian
density of mean `D t` and `f = ∑ t, w t φₜ`. It is `f x` times the conditional variance of the
dither given the sum `x`. -/
noncomputable def ditherResidual (x : ℝ) : ℝ :=
  (∑ s, ∑ t, w s * w t * (D s - D t) ^ 2 *
      (gaussianPDFReal (D s) v x * gaussianPDFReal (D t) v x)) /
    (2 * ∑ t, w t * gaussianPDFReal (D t) v x)

variable {w D v}

/-- The defining equation of `Cslib.Probability.ditherResidual`, for clients that bound it at a
point. -/
theorem ditherResidual_def (x : ℝ) :
    ditherResidual w D v x =
      (∑ s, ∑ t, w s * w t * (D s - D t) ^ 2 *
          (gaussianPDFReal (D s) v x * gaussianPDFReal (D t) v x)) /
        (2 * ∑ t, w t * gaussianPDFReal (D t) v x) := by
  unfold ditherResidual; rfl

/-- **Lagrange's identity**:
`∑ s, ∑ t, a s a t (y s - y t)² = 2 ((∑ a) (∑ a y²) - (∑ a y)²)`. -/
private theorem sum_sum_mul_sub_sq (a y : T → ℝ) :
    ∑ s, ∑ t, a s * a t * (y s - y t) ^ 2 =
      2 * ((∑ t, a t) * (∑ t, a t * y t ^ 2) - (∑ t, a t * y t) ^ 2) := by
  have h (s t : T) : a s * a t * (y s - y t) ^ 2 =
      a t * (a s * y s ^ 2) + a s * (a t * y t ^ 2) - 2 * ((a s * y s) * (a t * y t)) := by ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- The dithered density is positive when the weights are nonnegative and not all `0`. -/
theorem sum_gaussianPDFReal_pos (hw : ∀ t, 0 ≤ w t) (hw0 : ∑ t, w t ≠ 0) (hv : v ≠ 0)
    (x : ℝ) : 0 < ∑ t, w t * gaussianPDFReal (D t) v x := by
  obtain ⟨t, -, ht⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := Finset.univ) (f := w) hw0
  exact Finset.sum_pos' (fun t _ => mul_nonneg (hw t) (gaussianPDFReal_nonneg _ _ _))
    ⟨t, Finset.mem_univ t, mul_pos ((hw t).lt_of_ne' ht) (gaussianPDFReal_pos _ _ _ hv)⟩

/-- The MMSE density is nonnegative. -/
theorem ditherResidual_nonneg (hw : ∀ t, 0 ≤ w t) (x : ℝ) :
    0 ≤ ditherResidual w D v x := by
  rw [ditherResidual_def]
  exact div_nonneg (Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => by
      have := gaussianPDFReal_nonneg (D s) v x
      have := gaussianPDFReal_nonneg (D t) v x
      have := hw s; have := hw t
      positivity)
    (mul_nonneg zero_le_two
      (Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (gaussianPDFReal_nonneg _ _ _)))

/-- Lagrange's identity for the MMSE density: with `A = f x`, `B = ∑ t, w t (x - D t) φₜ` and
`C = ∑ t, w t (x - D t)² φₜ`, `R x = (A C - B²) / A`. -/
private theorem ditherResidual_eq_div (x : ℝ) :
    ditherResidual w D v x =
      ((∑ t, w t * gaussianPDFReal (D t) v x) *
          (∑ t, w t * gaussianPDFReal (D t) v x * (x - D t) ^ 2) -
        (∑ t, w t * gaussianPDFReal (D t) v x * (x - D t)) ^ 2) /
        ∑ t, w t * gaussianPDFReal (D t) v x := by
  have e : ∑ s, ∑ t, w s * w t * (D s - D t) ^ 2 *
      (gaussianPDFReal (D s) v x * gaussianPDFReal (D t) v x) =
      ∑ s, ∑ t, w s * gaussianPDFReal (D s) v x * (w t * gaussianPDFReal (D t) v x) *
        ((x - D s) - (x - D t)) ^ 2 :=
    Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  rw [ditherResidual_def, e, sum_sum_mul_sub_sq, mul_div_mul_left _ _ two_ne_zero]

/-- The MMSE density is at most `∑ t, w t (x - D t)² φₜ`, by `R = (A C - B²) / A`. -/
private theorem ditherResidual_le (hw : ∀ t, 0 ≤ w t) (x : ℝ) :
    ditherResidual w D v x ≤ ∑ t, w t * gaussianPDFReal (D t) v x * (x - D t) ^ 2 := by
  have hA : 0 ≤ ∑ t, w t * gaussianPDFReal (D t) v x :=
    Finset.sum_nonneg fun t _ => mul_nonneg (hw t) (gaussianPDFReal_nonneg _ _ _)
  have hC : 0 ≤ ∑ t, w t * gaussianPDFReal (D t) v x * (x - D t) ^ 2 :=
    Finset.sum_nonneg fun t _ =>
      mul_nonneg (mul_nonneg (hw t) (gaussianPDFReal_nonneg _ _ _)) (sq_nonneg _)
  rw [ditherResidual_eq_div]
  generalize (∑ t, w t * gaussianPDFReal (D t) v x) = A at hA ⊢
  generalize (∑ t, w t * gaussianPDFReal (D t) v x * (x - D t)) = B
  generalize (∑ t, w t * gaussianPDFReal (D t) v x * (x - D t) ^ 2) = C at hC ⊢
  exact div_le_of_le_mul₀ hA hC (by nlinarith [sq_nonneg B])

/-- **A pointwise lower bound on the MMSE density from bounds on the Gaussian terms.** If
`c mₜ ≤ φₜ(x) ≤ c uₜ` with `c > 0` and `mₜ ≥ 0`, and the weights are nonnegative and not all `0`,
then
`c ((∑ w m) (∑ w m D²) - (∑ w m D)²) / ∑ w u ≤ R x`. A certificate evaluates the left side with
`m` and `u` read from tables of the Gaussian at grid points. -/
theorem le_ditherResidual (hw : ∀ t, 0 ≤ w t) (hw0 : ∑ t, w t ≠ 0) (hv : v ≠ 0) {x c : ℝ}
    (hc : 0 < c) {m u : T → ℝ} (hm : ∀ t, 0 ≤ m t)
    (hlo : ∀ t, c * m t ≤ gaussianPDFReal (D t) v x)
    (hhi : ∀ t, gaussianPDFReal (D t) v x ≤ c * u t) :
    c * ((∑ t, w t * m t) * (∑ t, w t * m t * D t ^ 2) - (∑ t, w t * m t * D t) ^ 2) /
        ∑ t, w t * u t ≤ ditherResidual w D v x := by
  have hF := sum_gaussianPDFReal_pos (D := D) hw hw0 hv x
  have hFU : ∑ t, w t * gaussianPDFReal (D t) v x ≤ c * ∑ t, w t * u t := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun t _ => by nlinarith [hw t, hhi t]
  have hU : 0 < ∑ t, w t * u t := pos_of_mul_pos_right (hF.trans_le hFU) hc.le
  have hL := sum_sum_mul_sub_sq (fun t => w t * m t) D
  have hN : c ^ 2 * (2 * ((∑ t, w t * m t) * (∑ t, w t * m t * D t ^ 2) -
      (∑ t, w t * m t * D t) ^ 2)) ≤ ∑ s, ∑ t, w s * w t * (D s - D t) ^ 2 *
        (gaussianPDFReal (D s) v x * gaussianPDFReal (D t) v x) := by
    rw [← hL, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have h1 := mul_le_mul (hlo s) (hlo t) (mul_nonneg hc.le (hm t))
      (gaussianPDFReal_nonneg _ _ _)
    have h2 : 0 ≤ w s * w t * (D s - D t) ^ 2 := by
      have := hw s; have := hw t; positivity
    nlinarith
  have hN0 : 0 ≤ ∑ s, ∑ t, w s * w t * (D s - D t) ^ 2 *
      (gaussianPDFReal (D s) v x * gaussianPDFReal (D t) v x) :=
    Finset.sum_nonneg fun s _ => Finset.sum_nonneg fun t _ => by
      have := gaussianPDFReal_nonneg (D s) v x
      have := gaussianPDFReal_nonneg (D t) v x
      have := hw s; have := hw t
      positivity
  rw [ditherResidual_def]
  calc c * ((∑ t, w t * m t) * (∑ t, w t * m t * D t ^ 2) - (∑ t, w t * m t * D t) ^ 2) /
        ∑ t, w t * u t
      = c ^ 2 * (2 * ((∑ t, w t * m t) * (∑ t, w t * m t * D t ^ 2) -
          (∑ t, w t * m t * D t) ^ 2)) / (2 * (c * ∑ t, w t * u t)) := by
        field_simp
    _ ≤ _ := div_le_div₀ hN0 hN (by positivity) (by linarith)

/-- **The pointwise identity:** `4 ((√f)′)² = (∑ t, w t (x - D t)² φₜ - R) / v²`. -/
private theorem four_mul_deriv_sqrt_sq (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1) (hv : v ≠ 0)
    (x : ℝ) :
    4 * deriv (fun y => √(∑ t, w t * gaussianPDFReal (D t) v y)) x ^ 2 =
      ((∑ t, w t * gaussianPDFReal (D t) v x * (x - D t) ^ 2) - ditherResidual w D v x) /
        (v : ℝ) ^ 2 := by
  have hA : 0 < ∑ t, w t * gaussianPDFReal (D t) v x :=
    sum_gaussianPDFReal_pos hw (hw1 ▸ one_ne_zero) hv x
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  have hd : HasDerivAt (fun y => ∑ t, w t * gaussianPDFReal (D t) v y)
      (∑ t, w t * (-((x - D t) / v) * gaussianPDFReal (D t) v x)) x :=
    HasDerivAt.fun_sum fun t _ => (hasDerivAt_gaussianPDFReal (D t) v x).const_mul (w t)
  have hB : ∑ t, w t * (-((x - D t) / v) * gaussianPDFReal (D t) v x) =
      -(∑ t, w t * gaussianPDFReal (D t) v x * (x - D t)) / v := by
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun t _ => by field_simp
  rw [deriv_sqrt_sq hd.differentiableAt (fun y => Finset.sum_nonneg fun t _ =>
    mul_nonneg (hw t) (gaussianPDFReal_nonneg _ _ _)), hd.deriv, ditherResidual_eq_div, hB]
  generalize (∑ t, w t * gaussianPDFReal (D t) v x) = A at hA ⊢
  generalize (∑ t, w t * gaussianPDFReal (D t) v x * (x - D t)) = B
  generalize (∑ t, w t * gaussianPDFReal (D t) v x * (x - D t) ^ 2) = C
  field_simp
  ring

/-- The MMSE density is measurable, as a quotient of continuous functions. -/
private theorem measurable_ditherResidual : Measurable (ditherResidual w D v) := by
  simp only [funext ditherResidual_def]
  exact (Continuous.measurable (by fun_prop)).div (Continuous.measurable (by fun_prop))

/-- `∑ t, w t (x - D t)² φₜ` is integrable, with integral `v ∑ t, w t`. -/
private theorem integrable_and_integral_sum_mul_sq (hv : v ≠ 0) :
    Integrable (fun x => ∑ t, w t * gaussianPDFReal (D t) v x * (x - D t) ^ 2) ∧
      ∫ x, ∑ t, w t * gaussianPDFReal (D t) v x * (x - D t) ^ 2 = (∑ t, w t) * v := by
  have hi (t : T) : Integrable fun x => gaussianPDFReal (D t) v x * (x - D t) ^ 2 :=
    Integrable.of_integral_ne_zero (by
      rw [integral_gaussianPDFReal_mul_sq _ hv]; exact_mod_cast hv)
  have e (x : ℝ) : ∑ t, w t * gaussianPDFReal (D t) v x * (x - D t) ^ 2 =
      ∑ t, w t * (gaussianPDFReal (D t) v x * (x - D t) ^ 2) :=
    Finset.sum_congr rfl fun t _ => mul_assoc _ _ _
  simp only [e]
  refine ⟨integrable_finsetSum _ fun t _ => (hi t).const_mul _, ?_⟩
  rw [integral_finsetSum _ fun t _ => (hi t).const_mul _]
  simp [integral_const_mul, integral_gaussianPDFReal_mul_sq _ hv, ← Finset.sum_mul]

/-- The MMSE density is integrable: it lies between `0` and `∑ t, w t (x - D t)² φₜ`. -/
theorem integrable_ditherResidual (hw : ∀ t, 0 ≤ w t) (hv : v ≠ 0) :
    Integrable (ditherResidual w D v) :=
  (integrable_and_integral_sum_mul_sq (w := w) (D := D) hv).1.mono'
    measurable_ditherResidual.aestronglyMeasurable (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (ditherResidual_nonneg hw x)]
      exact ditherResidual_le hw x)

/-- **Brown's identity for a finite dither.** For weights `w t ≥ 0` summing to `1`, offsets `D` and
a Gaussian floor of variance `v ≠ 0`, the dithered density `f = ∑ t, w t φ(· - D t)` has
`J (f) = 1 / v - (∫ R) / v²`, with `R` the MMSE density `Cslib.Probability.ditherResidual`. -/
theorem fisherInformation_sum_gaussianPDFReal_eq (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hv : v ≠ 0) :
    fisherInformation (fun x => ∑ t, w t * gaussianPDFReal (D t) v x) =
      (v : ℝ)⁻¹ - (∫ x, ditherResidual w D v x) / (v : ℝ) ^ 2 := by
  obtain ⟨hC, hCv⟩ := integrable_and_integral_sum_mul_sq (w := w) (D := D) hv
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv
  rw [fisherInformation_def, ← integral_const_mul]
  simp only [four_mul_deriv_sqrt_sq hw hw1 hv, integral_div,
    integral_sub hC (integrable_ditherResidual hw hv), hCv, hw1, one_mul]
  field_simp

/-- **A lower bound on the MMSE bounds the Fisher information.** If `M ≤ ∫_S R` for some set `S`,
then `J (f) ≤ 1 / v - M / v²`. Since `R ≥ 0`, the rest of the line contributes nothing that needs a
bound. -/
theorem fisherInformation_sum_gaussianPDFReal_le_sub (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hv : v ≠ 0) {S : Set ℝ} {M : ℝ} (hM : M ≤ ∫ x in S, ditherResidual w D v x) :
    fisherInformation (fun x => ∑ t, w t * gaussianPDFReal (D t) v x) ≤
      (v : ℝ)⁻¹ - M / (v : ℝ) ^ 2 := by
  rw [fisherInformation_sum_gaussianPDFReal_eq hw hw1 hv]
  have hS : ∫ x in S, ditherResidual w D v x ≤ ∫ x, ditherResidual w D v x :=
    setIntegral_le_integral (integrable_ditherResidual hw hv)
      (ae_of_all _ (ditherResidual_nonneg hw))
  have hv2 : (0 : ℝ) < (v : ℝ) ^ 2 := by positivity
  gcongr
  exact hM.trans hS

/-- **A nondegenerate dither strictly lowers the Fisher information.** If the dither takes two
distinct values `D s ≠ D t` with positive weights, then `J (f) < 1 / v`: the advantage bound
through the Fisher information is strictly better than the Gaussian floor's. -/
theorem fisherInformation_sum_gaussianPDFReal_lt (hw : ∀ t, 0 ≤ w t) (hw1 : ∑ t, w t = 1)
    (hv : v ≠ 0) {s t : T} (hs : 0 < w s) (ht : 0 < w t) (hst : D s ≠ D t) :
    fisherInformation (fun x => ∑ t, w t * gaussianPDFReal (D t) v x) < (v : ℝ)⁻¹ := by
  rw [fisherInformation_sum_gaussianPDFReal_eq hw hw1 hv]
  have hpos (x : ℝ) : 0 < ditherResidual w D v x := by
    refine div_pos ?_ (mul_pos two_pos (sum_gaussianPDFReal_pos hw (hw1 ▸ one_ne_zero) hv x))
    have hterm (a b : T) : 0 ≤ w a * w b * (D a - D b) ^ 2 *
        (gaussianPDFReal (D a) v x * gaussianPDFReal (D b) v x) := by
      have := gaussianPDFReal_nonneg (D a) v x
      have := gaussianPDFReal_nonneg (D b) v x
      have := hw a; have := hw b
      positivity
    refine Finset.sum_pos' (fun a _ => Finset.sum_nonneg fun b _ => hterm a b)
      ⟨s, Finset.mem_univ s, Finset.sum_pos' (fun b _ => hterm s b) ⟨t, Finset.mem_univ t, ?_⟩⟩
    have := gaussianPDFReal_pos (D s) v x hv
    have := gaussianPDFReal_pos (D t) v x hv
    have : 0 < (D s - D t) ^ 2 := by positivity [sub_ne_zero.2 hst]
    positivity
  have hI : 0 < ∫ x, ditherResidual w D v x := by
    rw [integral_pos_iff_support_of_nonneg (ditherResidual_nonneg hw)
      (integrable_ditherResidual hw hv), Function.support_eq_univ fun x => (hpos x).ne']
    simp
  have hv2 : (0 : ℝ) < (v : ℝ) ^ 2 := by positivity
  linarith [div_pos hI hv2]

end Cslib.Probability
