/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCone
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Blowup

/-!
# Homogenizing spectral prices on a metric cone

Let the sites of a spectral space form a cone: a tip, dilations by real factors and
interpolation between two sites. The price of a nonzero tensor with every party at the tip is
zero. So if tensor prices are jointly convex under interpolation, the price of a nonzero tensor
at its sites dilated by `h`, divided by `h`, is monotone in `h > 0`. It is also nonnegative, so
it has a finite limit as `h → 0⁺`. The spectral blowup of `exists_of_tendsto_prices` realizes
all these limits at once as the prices of a single spectral space. When dilation by `h` scales
distances by `h` and commutes with interpolation, the limiting prices are positively
homogeneous and still jointly convex. As in the source, joint convexity of the original prices
is an input.

## Main results

* `Cslib.PartyTensor.SpectralSpace.hasHomogeneousPrice_of_tendsto`: rescaled price limits
  give homogeneous prices under dilation.
* `Cslib.PartyTensor.SpectralSpace.exists_homogeneous_of_geodesicConvexPrice`: on a cone whose
  dilations scale distances and commute with interpolation, jointly convex prices yield a
  spectral space on the same sites with homogeneous and jointly convex prices.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 2.3, paragraph before Lemma 2.2, p. 8][OpenAI2026HamiltonianPermanent]
-/

public section

open Filter
open scoped Topology

namespace Cslib.PartyTensor.SpectralSpace

variable {K X : Type*} [Field K] [PseudoMetricSpace X] [DecidableEq X] (S : SpectralSpace K X)
  (P : SubspaceExpr.SiteCone X)

/-- If tensor prices are jointly convex under interpolation, then the price of a nonzero tensor
at its sites dilated by `h`, divided by `h`, converges as `h → 0⁺`. The price with every party
at the tip is zero, so convexity makes this quotient monotone in `h`, and it is nonnegative. -/
private theorem exists_tendsto_dilated_price (hc : S.HasConvexPrice P)
    {I : Type} [Fintype I] [DecidableEq I] (z : I → X) (T : PartyTensor K I)
    (y : ∀ i, T.Index i) (hy : T.entry y ≠ 0) :
    ∃ d : ℝ, Tendsto (fun h : ℝ => S.toPricedSpace.price (P.dil h ∘ z) T / h)
      (𝓝[>] 0) (𝓝 d) := by
  let p (h : ℝ) := S.toPricedSpace.price (P.dil h ∘ z) T / h
  have htip : S.toPricedSpace.price (fun _ : I => P.tip) T = 0 :=
    S.toPricedSpace.price_const P.tip hy
  have hmono : MonotoneOn p (Set.Ioi 0) := by
    intro a ha b hb hab
    have h := hc (fun _ => P.tip) (P.dil b ∘ z) T y hy (a / b) (div_nonneg ha.le hb.le)
      ((div_le_one hb).mpr hab)
    simp only [P.geo_tip, Function.comp_apply, P.dil_mul, div_mul_cancel₀ _ hb.ne', htip,
      mul_zero, zero_add] at h
    exact (div_le_div_iff₀ ha hb).mpr (by
      calc
        _ ≤ (a / b * S.toPricedSpace.price (P.dil b ∘ z) T) * b :=
          mul_le_mul_of_nonneg_right h hb.le
        _ = _ := by field_simp [hb.ne'])
  refine ⟨_, hmono.tendsto_nhdsGT ⟨0, ?_⟩⟩
  rintro _ ⟨h, hh, rfl⟩
  apply div_nonneg _ hh.le
  rcases isEmpty_or_nonempty I with he | he
  · rw [S.price_isEmpty]
  exact mul_nonneg (S.delta_nonneg _)
    (Real.log_nonneg ((S.point _).toUpperFunctional.one_le hy))

/-- A price obtained by rescaling along every ray is homogeneous. The chart `e`
maps the dilated sites into the space where the original prices are evaluated. -/
theorem hasHomogeneousPrice_of_tendsto {Y : Type*} [PseudoMetricSpace Y] [DecidableEq Y]
    (R : SpectralSpace K Y) (e : X → Y)
    (hp : ∀ {I : Type} [Fintype I] [DecidableEq I] (z : I → X) (T : PartyTensor K I)
      (y : ∀ i, T.Index i), T.entry y ≠ 0 → Tendsto
        (fun h => R.toPricedSpace.price (e ∘ P.dil h ∘ z) T / h)
        (𝓝[>] 0) (𝓝 (S.toPricedSpace.price z T))) : S.HasHomogeneousPrice P := by
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  intro I _ _ z T y hy c hc'
  have hchange : Tendsto (fun h : ℝ => h * c) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, hpos.mono fun _ hh => mul_pos hh hc'⟩
    simpa using ((continuous_id.mul_const c).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  apply tendsto_nhds_unique (hp (fun i => P.dil c (z i)) T y hy)
  apply (tendsto_const_nhds.mul ((hp z T y hy).comp hchange)).congr'
  filter_upwards [hpos] with h hh
  dsimp [Function.comp_def]
  simp_rw [P.dil_mul]
  field_simp [hh.ne', hc'.ne']

/-- On a cone whose dilation by `h > 0` scales distances by `h` and commutes with interpolation,
spectral prices that are jointly convex under interpolation yield a spectral space on the same
sites whose prices are positively homogeneous under dilation and still jointly convex. The joint
convexity of the original prices is an input. The proof takes as new prices the limits, as
`h → 0⁺`, of the original prices at the sites dilated by `h`, divided by `h`. -/
theorem exists_homogeneous_of_geodesicConvexPrice (hc : S.HasConvexPrice P)
    (hd : ∀ h : ℝ, 0 < h → ∀ x y : X, dist (P.dil h x) (P.dil h y) = h * dist x y)
    (hg : ∀ h : ℝ, 0 < h → ∀ x y : X, ∀ r ∈ Set.Icc (0 : ℝ) 1,
      P.dil h (P.geo x y r) = P.geo (P.dil h x) (P.dil h y) r) :
    ∃ Q : SpectralSpace K X, Q.HasHomogeneousPrice P ∧ Q.HasConvexPrice P := by
  have hpos : ∀ᶠ h : ℝ in 𝓝[>] 0, 0 < h := self_mem_nhdsWithin
  obtain ⟨Q, _, hp⟩ := S.exists_of_tendsto_prices P.dil (S.exists_tendsto_dilated_price P hc)
    (fun x y => tendsto_const_nhds.congr' (hpos.mono fun h hh => by
      simp only [hd h hh x y, inv_mul_cancel_left₀ hh.ne']))
  refine ⟨Q, ?_, ?_⟩
  · exact Q.hasHomogeneousPrice_of_tendsto P S id hp
  · intro I _ _ z w T y hy r hr hr'
    apply le_of_tendsto_of_tendsto (hp (fun i => P.geo (z i) (w i) r) T y hy)
      ((tendsto_const_nhds.mul (hp z T y hy)).add (tendsto_const_nhds.mul (hp w T y hy)))
    filter_upwards [hpos] with h hh
    have hmap (x y : X) := hg h hh x y r ⟨hr, hr'⟩
    have hle := div_le_div_of_nonneg_right (hc (P.dil h ∘ z) (P.dil h ∘ w) T y hy r hr hr') hh.le
    simpa only [Function.comp_def, hmap, add_div, mul_div_assoc] using hle

end Cslib.PartyTensor.SpectralSpace
