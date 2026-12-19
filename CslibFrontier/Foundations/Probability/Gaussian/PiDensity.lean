/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Real
import CslibFrontier.Foundations.MeasureTheory.Constructions.PiWithDensity

/-!
# The density of a Gaussian vector with independent coordinates

The law of a vector of independent Gaussian coordinates `N(c k, v)` on `ι → ℝ` (for finite `ι`) has
the product density `Cslib.Probability.gaussProd c v`
(`Cslib.Probability.pi_gaussianReal_eq_withDensity`), which is nonnegative, measurable, integrable,
with integral `1` when `v ≠ 0`. The sum of two independent such vectors is again one, with the means
and the variances added (`Cslib.Probability.map_add_prod_pi_gaussianReal`).

## Main definitions

* `Cslib.Probability.gaussProd`.

## Main results

* `Cslib.Probability.pi_gaussianReal_eq_withDensity`, `Cslib.Probability.integral_gaussProd`,
  `Cslib.Probability.gaussProd_eq`, `Cslib.Probability.gaussProd_mul_div`,
  `Cslib.Probability.integral_gaussProd_mul_div`, `Cslib.Probability.integral_sq_sub_div_gaussProd`,
  `Cslib.Probability.map_add_prod_pi_gaussianReal`.
-/

public section

namespace Cslib.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {ι : Type*} [Fintype ι]

/-- The product Gaussian density on `ι → ℝ` with independent `N(c k, v)` coordinates. -/
@[expose] noncomputable def gaussProd (c : ι → ℝ) (v : ℝ≥0) (x : ι → ℝ) : ℝ :=
  ∏ k, gaussianPDFReal (c k) v (x k)

/-- The density `gaussProd` is nonnegative. -/
theorem gaussProd_nonneg (c : ι → ℝ) (v : ℝ≥0) (x : ι → ℝ) :
    0 ≤ gaussProd c v x :=
  Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg _ _ _

/-- The density `gaussProd` is measurable. -/
@[fun_prop]
theorem measurable_gaussProd (c : ι → ℝ) (v : ℝ≥0) : Measurable (gaussProd c v) :=
  Finset.measurable_prod _ fun k _ => (measurable_gaussianPDFReal _ _).comp (measurable_pi_apply k)

/-- The density `gaussProd` is positive when `v ≠ 0`. -/
theorem gaussProd_pos (c : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) (x : ι → ℝ) :
    0 < gaussProd c v x :=
  Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ hv

/-- A Gaussian vector density in exponential form. -/
theorem gaussProd_eq (c : ι → ℝ) (v : ℝ≥0) (x : ι → ℝ) :
    gaussProd c v x =
      (√(2 * Real.pi * v))⁻¹ ^ Fintype.card ι *
        Real.exp (-(∑ k, (x k - c k) ^ 2) / (2 * v)) := by
  simp only [gaussProd, gaussianPDFReal, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← Real.exp_sum, neg_div, Finset.sum_neg_distrib, Finset.sum_div]

/-- `φ_a φ_b / φ_c = exp ((a - c)(b - c) / w) φ_{a + b - c}` for Gaussian densities of variance
`w`, by completing the square. -/
private theorem gaussianPDFReal_mul_div (a b c : ℝ) {w : ℝ≥0} (hw : w ≠ 0) (x : ℝ) :
    gaussianPDFReal a w x * gaussianPDFReal b w x / gaussianPDFReal c w x =
      Real.exp ((a - c) * (b - c) / w) * gaussianPDFReal (a + b - c) w x := by
  have hw' : (0 : ℝ) < w := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hw)
  have hK : (√(2 * Real.pi * w))⁻¹ ≠ 0 := by positivity
  simp only [gaussianPDFReal]
  rw [mul_mul_mul_comm, mul_assoc (√(2 * Real.pi * w))⁻¹, mul_div_mul_left _ _ hK, mul_div_assoc,
    ← Real.exp_add, ← Real.exp_sub, mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- The vector form of `gaussianPDFReal_mul_div`:
`φ_a φ_b / φ_c = exp (⟨a - c, b - c⟩ / w) φ_{a + b - c}`. -/
theorem gaussProd_mul_div (a b c : ι → ℝ) {w : ℝ≥0} (hw : w ≠ 0) (y : ι → ℝ) :
    gaussProd a w y * gaussProd b w y / gaussProd c w y =
      Real.exp ((∑ k, (a k - c k) * (b k - c k)) / w) * gaussProd (a + b - c) w y := by
  simp only [gaussProd, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib,
    gaussianPDFReal_mul_div _ _ _ hw, Finset.sum_div, Real.exp_sum, Pi.add_apply, Pi.sub_apply]

/-- The density `gaussProd` is integrable. -/
theorem integrable_gaussProd (c : ι → ℝ) (v : ℝ≥0) : Integrable (gaussProd c v) := by
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun k => gaussianPDFReal (c k) v)
    fun _ => integrable_gaussianPDFReal _ _

/-- `∫ gaussProd c v = 1` for `v ≠ 0`. -/
theorem integral_gaussProd (c : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    ∫ x, gaussProd c v x = 1 := by
  simp only [gaussProd, integral_fintype_prod_volume_eq_prod,
    integral_gaussianPDFReal_eq_one _ hv, Finset.prod_const_one]

/-- `∫ φ_a φ_b / φ_c = exp (⟨a - c, b - c⟩ / w)` for Gaussian vector densities of variance `w`
(`gaussProd_mul_div`, then `integral_gaussProd`). -/
theorem integral_gaussProd_mul_div (a b c : ι → ℝ) {w : ℝ≥0} (hw : w ≠ 0) :
    ∫ y, gaussProd a w y * gaussProd b w y / gaussProd c w y =
      Real.exp ((∑ k, (a k - c k) * (b k - c k)) / w) := by
  simp only [gaussProd_mul_div a b c hw, integral_const_mul, integral_gaussProd _ hw, mul_one]

/-- **The χ² divergence of two Gaussian vectors** of variance `w`: `(φ_a - φ_c)² / φ_c` is
integrable, with integral `exp (‖a - c‖² / w) - 1`. -/
theorem integral_sq_sub_div_gaussProd (a c : ι → ℝ) {w : ℝ≥0} (hw : w ≠ 0) :
    Integrable (fun y => (gaussProd a w y - gaussProd c w y) ^ 2 / gaussProd c w y) ∧
      ∫ y, (gaussProd a w y - gaussProd c w y) ^ 2 / gaussProd c w y =
        Real.exp ((∑ k, (a k - c k) ^ 2) / w) - 1 := by
  have e (y : ι → ℝ) : (gaussProd a w y - gaussProd c w y) ^ 2 / gaussProd c w y =
      gaussProd a w y * gaussProd a w y / gaussProd c w y - 2 * gaussProd a w y +
        gaussProd c w y := by
    field_simp [(gaussProd_pos c hw y).ne']; ring
  have h1 : Integrable fun y => gaussProd a w y * gaussProd a w y / gaussProd c w y := by
    simp only [gaussProd_mul_div a a c hw]; exact (integrable_gaussProd _ _).const_mul _
  have h2 : Integrable fun y => gaussProd a w y * gaussProd a w y / gaussProd c w y -
      2 * gaussProd a w y := h1.sub ((integrable_gaussProd a w).const_mul 2)
  simp only [e]
  refine ⟨h2.add (integrable_gaussProd c w), ?_⟩
  rw [integral_add h2 (integrable_gaussProd c w), integral_sub h1
      ((integrable_gaussProd a w).const_mul 2), integral_const_mul,
    integral_gaussProd_mul_div _ _ _ hw, integral_gaussProd _ hw, integral_gaussProd _ hw]
  simp only [sq]; ring

/-- A product of Gaussians has the product density `gaussProd`. -/
theorem pi_gaussianReal_eq_withDensity (c : ι → ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    Measure.pi (fun k => gaussianReal (c k) v) =
      volume.withDensity fun x => ENNReal.ofReal (gaussProd c v x) := by
  have : ∀ k, SigmaFinite (volume.withDensity (gaussianPDF (c k) v)) := fun k =>
    gaussianReal_of_var_ne_zero (c k) hv ▸ inferInstance
  simp only [gaussianReal_of_var_ne_zero _ hv]
  rw [Measure.pi_withDensity fun k => measurable_gaussianPDF _ _, ← volume_pi]
  congr 1
  funext x
  rw [gaussProd, ENNReal.ofReal_prod_of_nonneg fun k _ => gaussianPDFReal_nonneg _ _ _]
  rfl

/-- **The sum of two independent Gaussian vectors** with independent coordinates: the means and
the variances add. -/
theorem map_add_prod_pi_gaussianReal (m₁ m₂ : ι → ℝ) (v₁ v₂ : ℝ≥0) :
    ((Measure.pi fun k => gaussianReal (m₁ k) v₁).prod
        (Measure.pi fun k => gaussianReal (m₂ k) v₂)).map (fun z => z.1 + z.2) =
      Measure.pi fun k => gaussianReal (m₁ k + m₂ k) (v₁ + v₂) := by
  rw [← (measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι _ _).map_eq, Measure.map_map
    (by fun_prop) (MeasurableEquiv.measurable _)]
  have : (fun z : (ι → ℝ) × (ι → ℝ) => z.1 + z.2) ∘
      MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ ι = fun x k => (x k).1 + (x k).2 := rfl
  rw [this, Measure.pi_map_pi (f := fun _ (p : ℝ × ℝ) => p.1 + p.2) (fun _ => by fun_prop)]
  congr 1
  funext k
  exact gaussianReal_conv_gaussianReal

end Cslib.Probability
