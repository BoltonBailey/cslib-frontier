/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.SitePairPrice
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogisticDifference
import CslibFrontier.Probability.SiteJointLaw

/-!
# Distances between continuum site flags

The exterior perfect-pairing prices determine the marginal at each site and the law of the
difference between two sites. They make the site map a similarity with ratio equal to the
standard logistic root mean square
[OpenAI2026HamiltonianPermanent, Section 10.2].

## Main results

* `dist_siteLimit_of_pair_prices` computes the distance between any two site limits,
  including coincident sites and the cone tip.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 10.2][OpenAI2026HamiltonianPermanent]
-/

public section

open MeasureTheory

namespace Cslib.SubspaceExpr.AdditiveSupplierValue

universe u

variable {K : Type u} {Z : Type*} [Field K] [MetricSpace Z] {C : SiteCone Z}
  (V : AdditiveSupplierValue.{u, 0} K C)

/-- All site distances scale by the standard logistic root mean square under the two-line
price formula. This includes pairs involving the cone tip. -/
theorem dist_siteLimit_of_pair_prices (hprice : V.HasPairPrices)
    (y z : Z) :
    dist (V.siteLimit y) (V.siteLimit z) = √(∫ x, x ^ 2 ∂Logistic.measure) * dist y z := by
  by_cases hyz : y = z
  · simp [hyz]
  obtain ⟨ν, hprob, hfst, hsnd, hν⟩ := V.exists_sitePairLaw y z _ _
    (hprice.dim_atom y) (hprice.dim_atom z)
  have h₁ : MemLp (fun x : ℝ => x) 2 (ν.map Prod.fst) := hfst ▸ Logistic.memLp_scaled_id _
  have h₂ : MemLp (fun x : ℝ => x) 2 (ν.map Prod.snd) := hsnd ▸ Logistic.memLp_scaled_id _
  have hf : MemLp Prod.fst 2 ν := h₁.comp_of_map measurable_fst.aemeasurable
  have hg : MemLp Prod.snd 2 ν := h₂.comp_of_map measurable_snd.aemeasurable
  have hr := dist_pos.mpr hyz
  have hd : ν.map (fun x => x.1 - x.2) = Logistic.scaledMeasure (dist y z) := by
    apply Logistic.map_sub_eq_scaledMeasure_of_max_price ν hr
    intro b
    rw [← hprice y z hyz b]
    symm
    apply hν.val_eq_integral_max b
    · simpa using hprice.tendsto_rootVal_sub (pairLines K) (pairLabels (y, b) (z, 0))
    · exact hprice.tendsto_rootVal _ _ (eq_top_iff.mpr (le_iSup_of_le (Sum.inl ()) le_rfl))
  rw [← Real.sqrt_sq (dist_nonneg : 0 ≤ dist (V.siteLimit y) (V.siteLimit z)),
    hν.dist_siteLimit_sq hf hg,
    ← integral_map (f := fun x : ℝ => x ^ 2) (φ := fun x : ℝ × ℝ => x.1 - x.2)
      (by fun_prop) (by fun_prop), hd, Logistic.integral_sq_scaledMeasure,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hr.le, mul_comm]

end Cslib.SubspaceExpr.AdditiveSupplierValue
