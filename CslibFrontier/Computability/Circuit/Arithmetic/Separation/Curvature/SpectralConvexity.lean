/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Basic
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCone
import CslibFrontier.Computability.Circuit.Arithmetic.Separation.Curvature.Curvature
import CslibFrontier.Foundations.Geometry.CAT0.Toolkit
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.ConeHomogenization
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.OfWirePrice
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Random

/-!
# Homogeneous and jointly convex spectral prices on a CAT(0) cone

A spectral space prices tensors whose parties sit at sites of a metric space. Its prices are
*jointly convex* along an interpolation of the sites when moving every leg of a nonzero tensor to
the point at fraction `r` of its own interval costs at most the weighted mean `(1 - r)` and `r` of
the prices at the two endpoint placements. This module shows that this holds whenever the
interpolation points are the points at fraction `r` in the CAT(0) sense, and combines it with
`SpectralSpace.exists_homogeneous_of_geodesicConvexPrice` to obtain homogeneous and jointly
convex prices on a metric cone whose metric is a wire price.

For joint convexity, adjoin one new party for every moving leg and extend the spectral point by
a common random choice of endpoints: both endpoints of every leg come from the same coin, which
is `a` with probability `1 - r` and `b` with probability `r`
(`SpectralPoint.exists_extend_keep`). The extension keeps the tensor at its old placement and the
old wire metric, and puts each new party within `r d(a, b)` of `a` and `(1 - r) d(a, b)` of `b`,
so by the triangle inequality exactly at those distances. The extended wire metric is realized
in a CAT(0) space (`exists_completeCAT0Space_of_isPrice`, Proposition C.3 of
[AnthropicVPVNP2026]), where the point with these two distances is unique. So each new party
sits at the old interval point, and the tensor moves from the old placement to the new parties
with zero wire cost.

## Main results

* `Cslib.PartyTensor.SpectralSpace.exists_homogeneous_convex_of_isPrice`: on a metric cone whose
  dilations scale distances and whose interpolation gives the points at fraction `r`, a wire
  price metric admits spectral prices that are positively homogeneous and jointly convex.

## References

* [OpenAI, *Euclidean Geometry in the Asymptotic Spectrum of Tensors*, Proposition 3.3
  (“Joint convexity of placement”), p. 14, and the last sentence of the proof of Corollary 3.4
  (“Geodesic extension”), p. 16][OpenAI2026EuclideanSpectrum]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 2.3, paragraph before Lemma 2.2, p. 8][OpenAI2026HamiltonianPermanent]
* [Anthropic, *VP ≠ VNP over every field*, paper and Lean formalization][AnthropicVPVNP2026],
  Proposition C.3 (the price-space realization, used through
  `exists_completeCAT0Space_of_isPrice`)
-/

public section

namespace Cslib.PartyTensor

open Finset

variable {K : Type} [Field K]

/-- Move every leg to the same fraction `r` of its wire interval. A common random endpoint
choice bounds the logarithmic tensor price by the weighted mean of the endpoint prices. -/
private theorem SpectralPoint.log_push_le_of_interval {J I : Type} [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I] (F : SpectralPoint K J) (a b m : I → J) (T : PartyTensor K I)
    {y : ∀ i, T.Index i} (hy : T.entry y ≠ 0) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (ha : ∀ i, F.wireExponent (a i) (m i) = r * F.wireExponent (a i) (b i))
    (hb : ∀ i, F.wireExponent (m i) (b i) = (1 - r) * F.wireExponent (a i) (b i)) :
    Real.log (F (push m T)) ≤
      (1 - r) * Real.log (F (push a T)) + r * Real.log (F (push b T)) := by
  rcases isEmpty_or_nonempty I with hI | ⟨⟨i⟩⟩
  · rw [Subsingleton.elim a m, Subsingleton.elim b m]
    linarith
  have : Nonempty J := ⟨a i⟩
  let R : Fin 2 → ℝ := ![1 - r, r]
  let σ : Fin 2 → I → J := ![a, b]
  have hR (l : Fin 2) : 0 ≤ R l := by fin_cases l <;> simp [R, hr, hr']
  have hpos (p : I → J) : 0 < F (push p T) :=
    zero_lt_one.trans_le (F.toUpperFunctional.one_le (push_entry_ne_zero p hy))
  obtain ⟨G, hG, hwire, hkeep⟩ := F.exists_extend_keep R hR
    (by simp [R, Fin.sum_univ_two]) σ
  obtain ⟨X, _, _, f, _, hf⟩ :=
    Circuits.Arithmetic.Separation.Curvature.exists_completeCAT0Space_of_isPrice
      (isPrice_wireExponent G)
  have hdist (p q : J) : dist (f (Sum.inl p)) (f (Sum.inl q)) = F.wireExponent p q := by
    rw [hf, ← G.pull_wireExponent, hkeep]
  have hzero (i : I) : G.wireExponent (Sum.inl (m i)) (Sum.inr i) = 0 := by
    have h₁ := hwire (Sum.inl (a i)) (Sum.inr i)
    have h₂ := hwire (Sum.inr i) (Sum.inl (b i))
    simp only [R, σ, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Sum.elim_inl, Sum.elim_inr, id_eq, F.wireExponent_self, mul_zero, zero_add, add_zero] at h₁ h₂
    rw [← hf] at h₁ h₂
    have htri := dist_triangle (f (Sum.inl (a i))) (f (Sum.inr i)) (f (Sum.inl (b i)))
    rw [hdist] at htri
    have hu := CAT0.existsUnique_dist_eq (f (Sum.inl (a i))) (f (Sum.inl (b i))) hr hr'
    have he := hu.unique (y₁ := f (Sum.inl (m i))) (y₂ := f (Sum.inr i))
      ⟨by rw [hdist, hdist, ha], by rw [hdist, hdist, hb]⟩
      ⟨by rw [hdist]; linarith, by rw [hdist]; linarith⟩
    rw [← hf, he, dist_self]
  have hmove := G.apply_push_le (Sum.inl ∘ m) Sum.inr T
  simp only [Function.comp_apply, hzero, Real.rpow_zero, prod_const_one, one_mul] at hmove
  have hkeepT : G (push (Sum.inl ∘ m) T) = F (push m T) :=
    (G.congr (antisymmRel_push_push Sum.inl m T)).symm.trans (by rw [← G.pull_apply, hkeep])
  rw [hkeepT] at hmove
  have hnew := hG (push Sum.inr T)
  have hcomp (q : I → J) : F (push (Sum.elim id q) (push Sum.inr T)) = F (push q T) :=
    F.congr (antisymmRel_push_push _ _ _)
  simp only [Fin.prod_univ_two, R, σ, Matrix.cons_val_zero, Matrix.cons_val_one, hcomp] at hnew
  have hlog := Real.log_le_log (hpos m) (hmove.trans hnew)
  rwa [Real.log_mul (Real.rpow_pos_of_pos (hpos a) _).ne' (Real.rpow_pos_of_pos (hpos b) _).ne',
    Real.log_rpow (hpos a), Real.log_rpow (hpos b)] at hlog

namespace SpectralSpace

variable {X : Type*} [MetricSpace X] [DecidableEq X] (P : SubspaceExpr.SiteCone X)

/-- Tensor prices on a spectral space are jointly convex along an interpolation that gives the
points at fraction `r` in the CAT(0) sense. Only the distances of each interpolation point to the
two endpoints are used. -/
private theorem hasConvexPrice_of_isPointAt (S : SpectralSpace K X)
    (hg : ∀ x y : X, ∀ r ∈ Set.Icc (0 : ℝ) 1, CAT0.IsPointAt x y r (P.geo x y r)) :
    S.HasConvexPrice P := by
  intro I _ _ x y T v hv r hr hr'
  let m (i : I) := P.geo (x i) (y i) r
  let z (p : Fin 3 × I) := ![x, y, m] p.1 p.2
  let F := S.point z
  let c := S.delta (univ.image z)
  let a (i : I) := ((0 : Fin 3), i)
  let b (i : I) := ((1 : Fin 3), i)
  let u (i : I) := ((2 : Fin 3), i)
  have hp (p : I → Fin 3 × I) :
      c * Real.log (F (push p T)) = S.toPricedSpace.price (z ∘ p) T :=
    S.price_push z p T v hv
  change S.toPricedSpace.price (z ∘ u) T ≤
    (1 - r) * S.toPricedSpace.price (z ∘ a) T + r * S.toPricedSpace.price (z ∘ b) T
  rw [← hp, ← hp, ← hp]
  rcases (S.delta_nonneg (univ.image z)).eq_or_lt with hd | hpos
  · change 0 = c at hd
    rw [← hd]; simp
  change 0 < c at hpos
  have hw (p q : Fin 3 × I) : c * F.wireExponent p q = dist (z p) (z q) :=
    S.toPricedSpace_hasExactWirePrices.wire_eq_dist z p q
  have h := F.log_push_le_of_interval a b u T hv hr hr' (fun i => ?_) (fun i => ?_)
  · simpa only [mul_add, mul_left_comm c] using mul_le_mul_of_nonneg_left h hpos.le
  · apply (mul_right_inj' hpos.ne').mp
    rw [hw, mul_left_comm c r, hw]
    exact (hg _ _ r ⟨hr, hr'⟩).dist_left hr hr'
  · apply (mul_right_inj' hpos.ne').mp
    rw [hw, mul_left_comm c (1 - r), hw]
    exact (hg _ _ r ⟨hr, hr'⟩).dist_right hr hr'

/-- On a metric cone whose dilations by `c > 0` scale distances by `c` and whose interpolation
gives the points at fraction `t` in the CAT(0) sense, a metric that is a tensor wire price over
`K` admits spectral prices over `K` that are positively homogeneous under dilation and jointly
convex along the interpolation. -/
theorem exists_homogeneous_convex_of_isPrice (h : IsPrice K (dist : X → X → ℝ))
    (hd : ∀ c : ℝ, 0 < c → ∀ x y : X, dist (P.dil c x) (P.dil c y) = c * dist x y)
    (hg : ∀ x y : X, ∀ t ∈ Set.Icc (0 : ℝ) 1, CAT0.IsPointAt x y t (P.geo x y t)) :
    ∃ Q : SpectralSpace K X, Q.HasHomogeneousPrice P ∧ Q.HasConvexPrice P := by
  obtain ⟨S⟩ := nonempty_iff_isPrice.mpr h
  refine S.exists_homogeneous_of_geodesicConvexPrice P (hasConvexPrice_of_isPointAt P S hg) hd
    fun c hc x y r hr => ?_
  apply (hg _ _ r hr).eq_of_dist
  · rw [hd c hc, hd c hc, (hg x y r hr).dist_left hr.1 hr.2]; ring
  · rw [hd c hc, hd c hc, (hg x y r hr).dist_right hr.1 hr.2]; ring

end SpectralSpace

end Cslib.PartyTensor
