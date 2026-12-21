/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.SiteCentering
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCone
import CslibFrontier.Probability.SiteNearStar
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierDiminishing
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierPairValue
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierTransport

/-!
# The near-star bound for actual exterior supplier values

For a pair of sites the diagonal rate is their distance and the spectral point is
normalized on each unit tensor. The two-line price formula for actual exterior
sectors therefore supplies the last value input to the near-star theorem.

## Main results

* `supplierValue_pair` evaluates two full lines at distinct sites.
* `toAdditiveSupplierValue_hasPairPrices` supplies the additive pair-price law.
* `exists_vandermonde_near_star` bounds the deficit of the exterior supplier value.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Theorem 8.1][OpenAI2026HamiltonianPermanent]
-/

public section

open Finset Cslib.CAT0 Cslib.SubspaceExpr Cslib.SubspaceExpr.AdditiveSupplierValue

namespace Cslib.PartyTensor.SpectralSpace

variable {K X : Type} [Field K] [MetricSpace X] [DecidableEq X] (S : SpectralSpace K X)

private def pairParties : Fin 2 ≃ Unit ⊕ Unit :=
  finTwoEquiv.trans Equiv.boolEquivPUnitSumPUnit

/-- The exterior supplier value of two full lines at distinct sites is the softplus price
at the distance between the sites. -/
theorem supplierValue_pair (y z : X) (hyz : y ≠ z) (t : ℝ) :
    S.supplierValue (pairLines K) (pairLabels (y, t) (z, 0)) =
      dist y z * Real.softplus (t / dist y z) := by
  let A := fun _ : Fin 2 => (⊤ : Submodule K K)
  let u := (LinearEquiv.funUnique Unit K K).symm
  let lab := pairLabels (y, t) (z, 0)
  have hm (i : Fin 2) : (A i).map u.toLinearMap = pairLines K (pairParties i) := by
    fin_cases i <;> simp [A, u, pairParties, pairLines, Submodule.map_top]
  have hv := S.supplierValue_equiv pairParties u A (pairLines K) lab hm
  change S.supplierValue (pairLines K) lab = _
  rw [← hv, S.supplierValue_eq_enumeration (Equiv.refl _)]
  let l := lab ∘ pairParties
  have hx : Prod.fst ∘ l = ![y, z] := by funext i; fin_cases i <;> rfl
  have hθ : Prod.snd ∘ l = ![t, 0] := by funext i; fin_cases i <;> rfl
  change supplierExteriorValue A (S.point (Prod.fst ∘ l)) (S.delta (univ.image (Prod.fst ∘ l)))
    (Prod.snd ∘ l) = _
  simp [hx, hθ, show (univ : Finset (Fin 2)) = {0, 1} by decide, S.delta_pair, A,
    S.supplierExteriorValue_pair, hyz, Real.transportCost]

variable (C : SiteCone X) (hd : S.HasHomogeneousPrice C) (hc : S.HasConvexPrice C)

/-- The additive supplier value satisfies the pair-price law for distinct sites. -/
theorem toAdditiveSupplierValue_hasPairPrices (hs : S.HasDiminishingIncrements) :
    (S.toAdditiveSupplierValue C hd hc hs).HasPairPrices := by
  intro y z hyz t
  rw [S.toAdditiveSupplierValue_val]
  exact S.supplierValue_pair y z hyz t

include hd hc in
/-- For exterior supplier values on a cone with homogeneous,
geodesically convex tensor prices, some Vandermonde choice achieves the unit-star budget
up to the stated loss with absolute constant 200. -/
theorem exists_vandermonde_near_star [Infinite K] [CompleteCAT0Space X]
    {ι : Type} [Fintype ι]
    {N b q : ℕ} (slots : Fin N ≃ ι × Fin q) (hNb : N = 2 * b) (hb : 0 < b)
    (y : ι → X) (hbar : IsBarycenter (fun _ => 1) y C.tip)
    (hy : ∀ i, dist (y i) C.tip = 1) (θ : Fin N → ℝ) {M : ℝ} (hM : 100 * Real.log N ≤ M)
    (hθ : ∀ i, θ i = midpointGrid q M (slots i).2) :
    ∃ t : Fin N → K, Function.Injective t ∧
      let loss := ∑ i, Real.softplus (θ i) -
        S.supplierValue (colSub (Matrix.rectVandermonde t 1 b).transpose)
          (fun i => (y (slots i).1, θ i))
      0 ≤ loss ∧ loss ≤ 200 * M * (1 + N / (q : ℝ) ^ 2) * Real.log N := by
  obtain ⟨t, ht, hlo, hhi⟩ :=
    (S.toAdditiveSupplierValue C hd hc S.hasDiminishingIncrements).exists_vandermonde_near_star
      slots hNb hb y hbar hy θ hM hθ (S.toAdditiveSupplierValue_hasPairPrices C hd hc _)
  refine ⟨t, ht, ?_⟩
  simpa only [toAdditiveSupplierValue_val] using And.intro hlo hhi

end Cslib.PartyTensor.SpectralSpace
