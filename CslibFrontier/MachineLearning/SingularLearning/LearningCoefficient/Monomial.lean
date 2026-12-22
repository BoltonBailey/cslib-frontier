/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Integrability
import CslibFrontier.MachineLearning.SingularLearning.LearningCoefficient.Submersion
import CslibFrontier.Foundations.MeasureTheory.Integral.Pi
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere

/-!
# The learning coefficient at a normal crossing

`absMonomial a x` is `∏ i, |x i| ^ a i`, with real exponents. This file computes the local
learning coefficient of such a monomial at every point of `ι → ℝ`, and of every function that
near a point is a positive continuous factor times a monomial in coordinates given by a map with
an invertible strict derivative. The value is the least `1 / a i` over the coordinates that
vanish at the point and have a positive exponent, and `⊤` when there is none.

In singular learning theory [Watanabe2009], resolution of singularities gives a map under which
the pullback of a real-analytic `K` has this form near each point. That map is not a change of
coordinates, and no pullback is taken here: this file treats a function that has the form in
coordinates around the point itself, given by a map whose strict derivative there is invertible.
For a monomial at the origin with positive real exponents and at least one coordinate,
`CslibFrontier/MachineLearning/SingularLearning/LearningCoefficient/VolumeOrder.lean` also
computes the multiplicity, the number of coordinates attaining the least reciprocal exponent.

The proof goes through the integral of
`CslibFrontier/MachineLearning/SingularLearning/LearningCoefficient/Integrability.lean`. Off the
coordinate hyperplanes, a monomial weight and a negative power of a monomial multiply to a
monomial; over a cube the integral is a product of integrals in one variable; and `|t| ^ c` is
integrable near `0` exactly when `c > -1`. Exponents may be negative. For `a < 0` Lean's `|0| ^
a` is `0`, on a set of measure zero, and such coordinates do not enter the value.

## Main definitions

* `Cslib.MachineLearning.absMonomial`: the monomial.

## Main results

* `Cslib.MachineLearning.lintegral_absMonomial_mul_rpow_ne_top_iff`: with a monomial weight `h`,
  the integral of `|x| ^ h` times the monomial to the power `-s` over a cube about the origin is
  finite exactly when `a i * s < h i + 1` for every `i`.
* `Cslib.MachineLearning.learningCoeff_absMonomial`: the coefficient of a monomial at any point.
* `Cslib.MachineLearning.learningCoeff_eq_of_eventuallyEq_unit_mul_absMonomial`: the coefficient
  of a positive continuous factor times a monomial in given coordinates.

## References

* [S. Watanabe, *Algebraic Geometry and Statistical Learning Theory*][Watanabe2009]
-/

public section

namespace Cslib.MachineLearning

open Filter MeasureTheory
open scoped ENNReal Topology

/-- The monomial `∏ i, |x i| ^ a i` with real exponents. -/
noncomputable def absMonomial {ι : Type*} [Fintype ι] (a : ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∏ i, |x i| ^ a i

/-- Evaluate the monomial as a product of absolute powers. -/
theorem absMonomial_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) (x : ι → ℝ) :
    absMonomial a x = ∏ i, |x i| ^ a i := by rfl

/- A monomial with real exponents is integrable on a cube about the origin exactly when
every exponent exceeds `-1`. -/
private theorem lintegral_absMonomial_ne_top_iff {ι : Type*} [Fintype ι] {c : ι → ℝ} {r : ℝ}
    (hr : 0 < r) :
    (∫⁻ x in Metric.ball (0 : ι → ℝ) r, ENNReal.ofReal (absMonomial c x)) ≠ ⊤ ↔
      ∀ i, -1 < c i := by
  classical
  let F (i : ι) (t : ℝ) := ENNReal.ofReal (|t| ^ c i)
  have hm (i : ι) : Measurable (F i) := (continuous_abs.measurable.pow_const (c i)).ennreal_ofReal
  let I (i : ι) := ∫⁻ t in Metric.ball (0 : ℝ) r, F i t
  have hpos (i : ι) : I i ≠ 0 := by
    refine ((setLIntegral_pos_iff (hm i)).2 ?_).ne'
    refine lt_of_lt_of_le (show 0 < volume (Set.Ioo 0 r) by simpa using hr) (measure_mono ?_)
    intro t ht
    refine ⟨(ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos (abs_pos.2 ht.1.ne') _)).ne', ?_⟩
    simpa [Real.dist_eq, Metric.mem_ball, abs_of_pos ht.1] using ht.2
  have hi (i : ι) : I i ≠ ⊤ ↔ -1 < c i := by
    unfold I F
    rw [lintegral_ofReal_ne_top_iff_integrable
      (continuous_abs.measurable.pow_const (c i)).aestronglyMeasurable
      (Eventually.of_forall fun x => Real.rpow_nonneg (abs_nonneg x) _)]
    simpa [Real.norm_eq_abs, IntegrableOn] using
      (integrableOn_fun_norm_addHaar (volume : Measure ℝ) (f := fun t => t ^ c i) (r := r)).trans
        (by simpa using (intervalIntegral.integrableOn_Ioo_rpow_iff (s := c i) hr) :
          IntegrableOn (fun y : ℝ => y ^ (Module.finrank ℝ ℝ - 1) • y ^ c i) (Set.Ioo 0 r) ↔ _)
  have he : (∫⁻ x in Metric.ball (0 : ι → ℝ) r, ENNReal.ofReal (absMonomial c x)) =
      ∏ i, I i := by
    rw [ball_pi _ hr, volume_pi, Measure.restrict_pi_pi, ← lintegral_fintype_prod_eq_prod
      (μ := fun _ : ι => volume.restrict (Metric.ball (0 : ℝ) r)) hm]
    exact lintegral_congr fun x => ENNReal.ofReal_prod_of_nonneg
      (fun i _ => Real.rpow_nonneg (abs_nonneg (x i)) _)
  rw [he]
  refine ⟨fun h i => (hi i).1 fun ht => h ?_, fun h => ENNReal.prod_ne_top fun i _ =>
    (hi i).2 (h i)⟩
  rw [← Finset.mul_prod_erase _ I (Finset.mem_univ i), ht,
    ENNReal.top_mul (Finset.prod_ne_zero_iff.2 fun j _ => hpos j)]

/-- With a monomial weight `h` (a Jacobian or a prior), the integral at `s` over a cube
about the origin is finite exactly when `a i * s < h i + 1` for every `i`. -/
theorem lintegral_absMonomial_mul_rpow_ne_top_iff {ι : Type*} [Fintype ι] {a h : ι → ℝ}
    {r s : ℝ} (hr : 0 < r) :
    (∫⁻ x in Metric.ball (0 : ι → ℝ) r,
        ENNReal.ofReal (absMonomial h x) * ENNReal.ofReal (absMonomial a x) ^ (-s)) ≠ ⊤ ↔
      ∀ i, a i * s < h i + 1 := by
  have ha : ∀ᵐ x : ι → ℝ, ∀ i, x i ≠ 0 := by
    rw [volume_pi, ae_all_iff]
    intro i
    simp only [ae_iff, not_not]
    exact Measure.pi_eval_preimage_null (fun _ : ι => (volume : Measure ℝ)) (i := i)
      (measure_singleton (0 : ℝ))
  have he : (∫⁻ x in Metric.ball (0 : ι → ℝ) r,
        ENNReal.ofReal (absMonomial h x) * ENNReal.ofReal (absMonomial a x) ^ (-s)) =
      ∫⁻ x in Metric.ball (0 : ι → ℝ) r,
        ENNReal.ofReal (absMonomial (fun i => h i - a i * s) x) := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_of_ae ha] with x hx
    have hp (b : ι → ℝ) : 0 < absMonomial b x :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (abs_pos.2 (hx i)) _
    rw [ENNReal.ofReal_rpow_of_pos (hp a), ← ENNReal.ofReal_mul (hp h).le]
    congr 1
    unfold absMonomial
    rw [← Real.finsetProd_rpow _ _ (fun i _ => Real.rpow_nonneg (abs_nonneg (x i)) _),
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_add (abs_pos.2 (hx i)),
      mul_neg, ← sub_eq_add_neg]
  rw [he, lintegral_absMonomial_ne_top_iff hr]
  refine forall_congr' fun i => ?_
  constructor <;> intro h' <;> linarith

private theorem monomial_moment {ι : Type*} [Fintype ι] (b : ι → ℝ) {r : ℝ}
    (hr : 0 < r) (s : ℝ) :
    negPowerIntegral (absMonomial b) 0 r s ≠ ⊤ ↔ ∀ i, b i * s < 1 := by
  rw [negPowerIntegral_eq]
  have h1 : ∀ x, absMonomial (fun _ : ι => 0) x = 1 := by simp [absMonomial]
  simpa only [h1, ENNReal.ofReal_one, one_mul, zero_add] using
    (lintegral_absMonomial_mul_rpow_ne_top_iff (a := b) (h := fun _ => 0) (s := s) hr)

/-- The learning coefficient of a monomial at any point: the least `1 / a i` over the
coordinates that vanish at the point and have positive exponent; `⊤` if there is none.
For negative `a`, Lean sets `|0| ^ a = 0`, but the coordinate hyperplanes have measure zero, so
only positive exponents at vanishing coordinates enter the infimum. -/
theorem learningCoeff_absMonomial {ι : Type*} [Fintype ι] {a : ι → ℝ}
    (w : ι → ℝ) :
    learningCoeff (absMonomial a) w =
      ⨅ (i : ι) (_ : w i = 0 ∧ 0 < a i), (((a i)⁻¹ : ℝ) : EReal) := by
  classical
  let b (i : ι) := if w i = 0 then a i else 0
  let u (x : ι → ℝ) := ∏ i, if w i = 0 then (1 : ℝ) else |x i| ^ a i
  have hu : ContinuousAt u w := by
    unfold ContinuousAt u
    refine tendsto_finsetProd _ fun i _ => ?_
    by_cases hi : w i = 0
    · simp [hi]
    · simp only [hi, ite_false]
      have hc : ContinuousAt (fun x : ι → ℝ => |x i|) w := (continuous_apply i).abs.continuousAt
      exact (hc.rpow_const (p := a i) (Or.inl (abs_ne_zero.mpr hi))).tendsto
  have hp : 0 < u w := by
    apply Finset.prod_pos
    intro i _
    split
    · exact one_pos
    · exact Real.rpow_pos_of_pos (abs_pos.2 ‹w i ≠ 0›) _
  have he : absMonomial a = fun x => u x * (absMonomial b ∘ fun y => y - w) x := by
    funext x
    simp only [u, Function.comp_apply, absMonomial, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : w i = 0 <;> simp [b, hi]
  have hf : HasStrictFDerivAt (fun x => x - w)
      ((ContinuousLinearEquiv.refl ℝ (ι → ℝ)) : (ι → ℝ) →L[ℝ] (ι → ℝ)) w :=
    (hasStrictFDerivAt_id w).sub_const w
  rw [he, learningCoeff_mul_of_continuousAt_of_pos hu hp,
    learningCoeff_comp_of_hasStrictFDerivAt hf, sub_self]
  have hm : AEMeasurable (absMonomial b) := by
    unfold absMonomial
    exact (Finset.measurable_prod _ fun i _ =>
      (continuous_abs.measurable.comp (measurable_pi_apply i)).pow_const (b i)).aemeasurable
  apply le_antisymm
  · refine le_iInf fun i => le_iInf fun hi => EReal.ge_of_forall_gt_iff_ge.1 fun t ht => ?_
    obtain ⟨s, hts, r, hr, hs⟩ :=
      (lt_learningCoeff_iff_negPowerIntegral zero_lt_one hm.restrict).1 ht
    have h := (monomial_moment b hr s).1 hs i
    rw [show b i = a i by simp [b, hi.1], mul_comm] at h
    rw [← one_div]
    exact EReal.coe_le_coe_iff.2 (hts.trans ((lt_div_iff₀ hi.2).2 h)).le
  · refine EReal.ge_of_forall_gt_iff_ge.1 fun t ht => ?_
    have h : negPowerIntegral (absMonomial b) 0 1 (max t 0) ≠ ⊤ := by
      refine (monomial_moment b one_pos _).2 fun i => ?_
      by_cases hi : w i = 0
      · simp only [b, hi, ite_true]
        rcases le_or_gt (a i) 0 with hz | hp'
        · exact (mul_nonpos_of_nonpos_of_nonneg hz (le_max_right t 0)).trans_lt one_pos
        have ht' := ht.trans_le (iInf₂_le i ⟨hi, hp'⟩)
        rw [mul_comm, ← lt_div_iff₀ hp', one_div]
        exact max_lt (EReal.coe_lt_coe_iff.1 ht') (inv_pos.2 hp')
      · simp [b, hi]
    exact (EReal.coe_le_coe_iff.2 (le_max_left t 0)).trans
      ((le_volumeExponent_of_negPowerIntegral_ne_top hm.restrict (le_max_right _ _) h).trans
        (volumeExponent_le_learningCoeff _ _ one_pos))

/-- Normal crossing: if near `w` the function is a positive continuous unit times a monomial
in coordinates given by a map with invertible strict derivative, its learning coefficient at `w`
is the monomial's at the image point. -/
theorem learningCoeff_eq_of_eventuallyEq_unit_mul_absMonomial {ι : Type*} [Fintype ι]
    {K u : (ι → ℝ) → ℝ} {f : (ι → ℝ) → (ι → ℝ)} {f' : (ι → ℝ) ≃L[ℝ] (ι → ℝ)} {w : ι → ℝ}
    {a : ι → ℝ}
    (hf : HasStrictFDerivAt f (f' : (ι → ℝ) →L[ℝ] (ι → ℝ)) w)
    (hu : ContinuousAt u w) (hu0 : 0 < u w)
    (hK : K =ᶠ[𝓝 w] fun x => u x * absMonomial a (f x)) :
    learningCoeff K w =
      ⨅ (i : ι) (_ : f w i = 0 ∧ 0 < a i), (((a i)⁻¹ : ℝ) : EReal) := by
  rw [learningCoeff_congr hK, learningCoeff_mul_of_continuousAt_of_pos hu hu0]
  exact (learningCoeff_comp_of_hasStrictFDerivAt hf (absMonomial a)).trans
    (learningCoeff_absMonomial _)

end Cslib.MachineLearning
