/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Geometry.DiagonalRate
import CslibFrontier.Foundations.Geometry.MeanWidthSupport
import CslibFrontier.Foundations.Probability.Gaussian.Multivariate

/-!
# Local increments of mean width on a convex patch

For a configuration containing the origin, magnify the directions from each vertex to the
whole configuration. After adjoining the vertex vector, the sum of the resulting width
increments tends to the width of the original configuration. A Gaussian direction almost
surely has a unique maximizing vertex, whose projected length supplies the surviving term.

## Main definitions

* `vertexDirections` scales the displacements from a fixed point.

## Main results

* `tendsto_sum_meanWidth_vertexDirections` recovers mean width for sets containing zero.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemma
  2.2][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Filter MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace Topology

namespace Cslib.DiagonalRate

variable {k : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin k)

/-- The finite set of directions from `v` to a configuration, magnified by `r`. -/
@[expose] noncomputable def vertexDirections (V : Finset E) (v : E) (r : ℝ) : Finset E :=
  V.image (fun x => r • (x - v))

private theorem support_vertexDirections {V : Finset E} (hV : V.Nonempty) (v g : E)
    {r : ℝ} (hr : 0 ≤ r) :
    polytopeSupport (hV.image (fun x => r • (x - v))) g =
      r * (polytopeSupport hV g - ⟪v, g⟫) := by
  unfold polytopeSupport
  rw [sup'_image]
  simp only [Function.comp_def, real_inner_smul_left, inner_sub_left, ← mul₀_sup' hr]
  congr 1
  exact (map_finset_sup' (OrderIso.subRight _) hV (fun x => ⟪x, g⟫)).symm

private theorem ae_injective_inner (V : Finset E) :
    ∀ᵐ g ∂stdGaussian E, Set.InjOn (fun v => ⟪v, g⟫) V := by
  have hp (v w : V) : ∀ᵐ g ∂stdGaussian E, ⟪(v : E), g⟫ = ⟪(w : E), g⟫ → v = w := by
    by_cases h : v = w
    · exact ae_of_all _ fun _ _ => h
    · have hn : (v : E) - (w : E) ≠ 0 := sub_ne_zero.mpr (fun he => h (Subtype.ext he))
      have hnull := stdGaussian_inner_mem_le hn (measurableSet_singleton (0 : ℝ))
      rw [measure_singleton, mul_zero, nonpos_iff_eq_zero] at hnull
      have hae : ∀ᵐ g ∂stdGaussian E, ⟪(v : E) - w, g⟫ ≠ 0 := by simpa [ae_iff] using hnull
      filter_upwards [hae] with g hg
      rw [inner_sub_left, sub_ne_zero] at hg
      exact fun h' => (hg h').elim
  filter_upwards [ae_all_iff.mpr fun v => ae_all_iff.mpr (hp v)] with g hg
  intro v hv w hw hh
  exact congrArg Subtype.val (hg ⟨v, hv⟩ ⟨w, hw⟩ hh)

/-- Summing the limiting Gaussian marginal contributions over vertices gives exactly the
mean width. Including the origin in the vertex set ensures the support is nonnegative. -/
theorem tendsto_sum_meanWidth_vertexDirections {V : Finset E} (h0 : 0 ∈ V) :
    Tendsto (fun n : ℕ => ∑ v ∈ V, (meanWidth (insert v (vertexDirections V v n)) -
      meanWidth (vertexDirections V v n))) atTop (𝓝 (meanWidth V)) := by
  classical
  have hV : V.Nonempty := ⟨0, h0⟩
  let s (g : E) := polytopeSupport hV g
  let gap (n : ℕ) (v g : E) := max 0 (⟪v, g⟫ - n * (s g - ⟪v, g⟫))
  have hle (v : E) (hv : v ∈ V) (g : E) : ⟪v, g⟫ ≤ s g :=
    le_sup' (fun x => ⟪x, g⟫) hv
  have nonneg (g) : 0 ≤ s g := by simpa using hle 0 h0 g
  have hs : Integrable s (stdGaussian E) := integrable_support hV
  have integrable (n : ℕ) (v : E) : Integrable (gap n v) (stdGaussian E) := by
    have hv : Integrable (fun g => ⟪v, g⟫) (stdGaussian E) :=
      IsGaussian.integrable_dual (stdGaussian E) (innerSL ℝ v)
    exact (integrable_const (0 : ℝ)).sup (hv.sub ((hs.sub hv).const_mul (n : ℝ)))
  have hinc (v : E) (n : ℕ) :
      meanWidth (insert v (vertexDirections V v n)) - meanWidth (vertexDirections V v n) =
        √(2 * π) * ∫ g, gap n v g ∂stdGaussian E := by
    let B := vertexDirections V v n
    have hB : B.Nonempty := hV.image _
    rw [meanWidth, dite_eq_left (insert_nonempty ..), meanWidth, dite_eq_left hB, ← mul_sub,
      ← integral_sub (integrable_support (insert_nonempty ..)) (integrable_support hB)]
    congr 1
    apply integral_congr_ae
    filter_upwards with g
    rw [sup'_insert hB]
    have hh := support_vertexDirections hV v g (Nat.cast_nonneg n)
    change max ⟪v, g⟫ (polytopeSupport hB g) - polytopeSupport hB g = _
    rw [show polytopeSupport hB g = _ from hh]
    rw [← max_sub_sub_right, sub_self, max_comm]
  -- Integrate the sum once. For almost every direction it eventually has exactly
  -- the contribution of the unique maximizer, with every other summand zero.
  simp_rw [hinc, ← mul_sum, ← integral_finsetSum _ (fun v _ => integrable _ v)]
  rw [meanWidth, dite_eq_left hV]
  apply tendsto_const_nhds.mul
  apply tendsto_integral_of_dominated_convergence (fun g => ∑ _v ∈ V, s g)
  · exact fun n => (integrable_finsetSum V fun v _ => integrable n v).aestronglyMeasurable
  · exact integrable_finsetSum V fun _ _ => hs
  · intro n
    filter_upwards with g
    refine (norm_sum_le _ _).trans (sum_le_sum fun v hv => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
    exact max_le (nonneg g) ((sub_le_self _
      (mul_nonneg (Nat.cast_nonneg n) (sub_nonneg.mpr (hle v hv g)))).trans (hle v hv g))
  · filter_upwards [ae_injective_inner V] with g hg
    obtain ⟨v, hv, hmax⟩ := exists_mem_eq_sup' hV (fun v => ⟪v, g⟫)
    have hvw : s g = ⟪v, g⟫ := hmax
    have vanish : ∀ᶠ n : ℕ in atTop, ∀ u ∈ V, u ≠ v → gap n u g = 0 := by
      rw [eventually_all_finset]
      intro u hu
      by_cases huv : u = v
      · simp [huv]
      have hlt := (hle u hu g).lt_of_ne (fun h => huv (hg hu hv (h.trans hvw)))
      have grows := (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const (sub_pos.mpr hlt)
      filter_upwards [grows.eventually_ge_atTop ⟪u, g⟫] with n hn
      exact fun _ => max_eq_left (sub_nonpos.mpr hn)
    apply tendsto_const_nhds.congr'
    filter_upwards [vanish] with n hn
    rw [sum_eq_single_of_mem v hv hn]
    change s g = gap n v g
    simp [gap, ← hvw, nonneg]

end Cslib.DiagonalRate
