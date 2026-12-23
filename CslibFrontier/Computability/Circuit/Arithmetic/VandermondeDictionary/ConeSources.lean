/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.NoPorts
public import CslibFrontier.Foundations.Geometry.PointwiseCertificate
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.SupplierCone
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.SpectralDiagonal
import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.FactorPrice
import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.MinorPrice
import CslibFrontier.Foundations.Geometry.CAT0.ProdLp

/-!
# The no-ports dictionary bound from spectral prices on the cones of lamp sources

The dictionary bound of [Anonymous, Section 9][Anonymous2026MonotoneCNF] prices the minor tables of
a Vandermonde dictionary on a Euclidean cone. The pointwise certificate
[Anonymous, Theorem 17][Anonymous2026MonotoneCNF] of a class with lamp sources
(`Cslib.Placement.exists_certificate_eventually_of_lampSources`) places the `d` sites at unit
centered points `u_i` of a cone in the class, and the label `f` at a supplier `Z_f` that pairs with
each of its sites at least `c √(log (2 d))`.

Suppose that each such cone, padded with spare Hilbert coordinates, carries a spectral space whose
prices are homogeneous and convex on a site cone with tip the zero lift of the tip of the cone, and
whose rate satisfies the diagonal rate axioms. The weighted price of a minor table at the zero lifts
of the sites then prices the dictionary (`Cslib.Circuits.DictionarySources`):

* the exterior near-star estimate and the parity correction
  [Anonymous, Theorem 14 and Lemma 15][Anonymous2026MonotoneCNF]
  (`Cslib.Circuits.exists_vandermonde_minorPrice`) give the lower price, with deficit constant
  `20000`;
* the transport bound (`Cslib.Circuits.IsVandermondeDictionary.weightedPrice_le`) at the dilated
  suppliers gives the upper price, and the diagonal rate of the unit sites is at most
  `5 √(log d)` (`Cslib.PartyTensor.SpectralSpace.rate_zeroLift_le_of_axioms`).

So the no-ports dictionary bound holds
(`Cslib.Circuits.noPortsDictionaryBound_of_coneRealizations`). The realizations are a hypothesis
here; they are supplied for the class of a field without library field ports in
`CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.FieldNoPorts`.

## Main results

* `Cslib.Circuits.noPortsDictionaryBound_of_coneRealizations`: the no-ports dictionary bound from
  lamp sources and spectral realizations on the padded cones of the class.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Theorems 14 and 17, Lemma 15 and Section 9][Anonymous2026MonotoneCNF]
-/

public section

open Finset Real Filter

namespace Cslib.Circuits

open Cslib.CAT0 Cslib.PartyTensor Cslib.SubspaceExpr Cslib.DiagonalRate SpectralSpace

variable {K : Type} [Field K] {Y : Type} [MetricSpace Y] {d q D L t : ℕ}

private theorem isBarycenter_of_centered (C : EuclideanCone Y) (u : Fin d → Y)
    (hc : C.Centered u) : IsBarycenter (fun _ => 1) u C.tip := by
  intro y
  have h := hc y
  simp only [pairing, div_eq_mul_inv, ← sum_mul, sum_sub_distrib, sum_add_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [dist_comm y C.tip]
  linarith

variable [DecidableEq (WithLp 2 (Y × SpareHilbert))]

/-- The weighted price of the minor tables at the zero lifts of the sites `u` of a cone, and the
pairings of the sites with the suppliers `Z`. -/
private noncomputable def conePricing (S : SpectralSpace K (WithLp 2 (Y × SpareHilbert)))
    (C : EuclideanCone Y) (u : Fin d → Y) (Z : Fin D → Y) (q : ℕ)
    (hu : ∀ i, dist C.tip (u i) = 1) : DictionaryPricing K d q D where
  price A := (S.toPricedSpace.weightedPrice ((zeroLift ∘ u) ∘ siteOf) (minorTensor A)
    (binaryWeights (slotBias d q))).toReal
  pairing f i := pairing C.tip (u i) (Z f)
  supplierNorm f := dist C.tip (Z f)
  abs_pairing_le f i := by simpa [hu] using abs_pairing_le C.tip (u i) (Z f)

/-- The cone pricing certifies a dictionary with deficit constant `20000` and sharing constant `5`,
when the sites are unit and centered, and the spectral space has homogeneous and convex cone prices
at the zero lift of the tip and satisfies the diagonal rate axioms. -/
private theorem certifies_conePricing [Infinite K] [CompleteCAT0Space Y]
    (S : SpectralSpace K (WithLp 2 (Y × SpareHilbert))) (C : EuclideanCone Y)
    (E : SiteCone (WithLp 2 (Y × SpareHilbert))) (htip : zeroLift C.tip = E.tip)
    (hhom : S.HasHomogeneousPrice E) (hconv : S.HasConvexPrice E) (hδ : DiagonalRate.Axioms S.delta)
    (hd : 0 < d) (hq : 0 < q) (hev : Even (d * q)) (u : Fin d → Y) (Z : Fin D → Y)
    (hc : C.Centered u) (hu : ∀ i, dist C.tip (u i) = 1)
    {A : Fin D → Finset (Fin (d * q))} {term : Fin L → Finset (Fin D)}
    (H : IsVandermondeDictionary K t A term) {lamp radius : ℝ}
    (hpair : ∀ f, ∀ i ∈ A f, lamp * √(log (2 * d)) ≤ pairing C.tip (u (siteOf i)) (Z f))
    (hnorm : ∀ f, dist C.tip (Z f) ^ 2 ≤ radius * log (2 * d * D)) :
    (conePricing S C u Z q hu).Certifies A term lamp radius 20000 5 := by
  classical
  have hu' (i : Fin d) : dist (u i) C.tip = 1 := (dist_comm _ _).trans (hu i)
  obtain ⟨ξ, hξ, lb, hval, hlb, -⟩ := exists_vandermonde_minorPrice S E hhom hconv hd hq
    hev (zeroLift ∘ u) (htip ▸ isBarycenter_zeroLift (isBarycenter_of_centered C u hc))
    (fun i => by simpa [← htip] using hu' i)
  refine ⟨hpair, hnorm, ⟨ξ, hξ, ?_⟩, ?_⟩
  · simpa [conePricing, hval] using hlb
  intro v hv τ hτ hsmall g hg B hcost
  have he (i : Fin d) (f : Fin D) : dist (u i) (C.dilate τ (Z f)) =
      supplyDistance τ (pairing C.tip (u i) (Z f)) (dist C.tip (Z f)) := by
    have h := C.dist_dilate_sq τ hτ (u i) (Z f)
    rw [hu, one_pow] at h
    rw [supplyDistance, ← h, Real.sqrt_sq dist_nonneg]
  have hpos (i : Fin d) (f : Fin D) : 0 < dist (u i) (C.dilate τ (Z f)) := by
    have h := dist_triangle (u i) (C.dilate τ (Z f)) C.tip
    rw [hu', dist_comm _ C.tip, C.dist_tip_dilate hτ] at h
    change ∀ f, τ * dist C.tip (Z f) ≤ 1 / 4 at hsmall
    linarith [hsmall f]
  have him : univ.image ((zeroLift ∘ u) ∘ siteOf (a := q)) = univ.image (zeroLift ∘ u) := by
    ext y
    simp only [mem_image, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨_, hi⟩, fun ⟨i, hi⟩ =>
      ⟨finProdFinEquiv (i, ⟨0, hq⟩), by simpa using hi⟩⟩
  let W := S.toPricedSpace.weightedPrice ((zeroLift ∘ u) ∘ siteOf)
    (minorTensor (Matrix.rectVandermonde v 1 (d * q / 2)).transpose) (binaryWeights (slotBias d q))
  have hb : W ≤ ((B + S.delta (univ.image (zeroLift ∘ u)) * log L : ℝ) : EReal) := by
    rw [← him]
    apply H.weightedPrice_le S v hv _ (zeroLift ∘ C.dilate τ ∘ Z) _ g hg
      (fun ℓ i => by simpa only [Function.comp_apply, dist_zeroLift] using hpos (siteOf i) (g ℓ i))
    intro ℓ
    simpa only [Function.comp_apply, dist_zeroLift, he, conePricing] using hcost ℓ
  change W.toReal ≤ _
  have hL := H.products_pos v hv
  have hB : 0 ≤ B :=
    (sum_nonneg fun i _ => mul_nonneg (Real.sqrt_nonneg _) (Real.softplus_pos _).le).trans
      (hcost ⟨0, hL⟩)
  have hrate : S.delta (univ.image (zeroLift ∘ u)) ≤ 5 * √(log (2 * d)) :=
    (S.rate_zeroLift_le_of_axioms hδ hd u C.tip fun i => (hu' i).le).trans
      (by gcongr; linarith [Nat.cast_nonneg (α := ℝ) d])
  have hlog : log (L : ℝ) ≤ log (2 * L) :=
    log_le_log (by exact_mod_cast hL) (by linarith [Nat.cast_nonneg (α := ℝ) L])
  have hupper : W.toReal ≤ B + S.delta (univ.image (zeroLift ∘ u)) * log L := by
    by_cases hbot : W = ⊥
    · rw [hbot, EReal.toReal_bot]
      exact add_nonneg hB (mul_nonneg (S.delta_nonneg _) (log_natCast_nonneg L))
    · simpa only [EReal.toReal_coe] using EReal.toReal_le_toReal hb hbot (EReal.coe_ne_top _)
  exact hupper.trans (add_le_add_right
    (mul_le_mul hrate hlog (log_natCast_nonneg L) (by positivity)) B)

/-- **The no-ports dictionary bound from spectral prices on the cones of lamp sources.** A step of
[Anonymous, Section 9][Anonymous2026MonotoneCNF] with the spectral prices as a hypothesis: over an
infinite field, suppose that each cone in the class of the lamp sources `M`, padded with spare
Hilbert coordinates, carries a spectral space whose prices are homogeneous and convex on a site cone
with tip the zero lift of the tip of the cone, and whose rate satisfies the diagonal rate axioms.
Then the no-ports dictionary bound holds. -/
theorem noPortsDictionaryBound_of_coneRealizations [Infinite K] (M : Placement.LampSources)
    (hreal : ∀ (Y : Type) [MetricSpace Y] [DecidableEq (WithLp 2 (Y × SpareHilbert))], M.Mem Y →
      ∀ C : EuclideanCone Y, ∃ (S : SpectralSpace K (WithLp 2 (Y × SpareHilbert)))
        (E : SiteCone (WithLp 2 (Y × SpareHilbert))), zeroLift C.tip = E.tip ∧
          S.HasHomogeneousPrice E ∧ S.HasConvexPrice E ∧ DiagonalRate.Axioms S.delta) :
    NoPortsDictionaryBound K := by
  obtain ⟨κ, hκ, lamp, hlamp, radius, hradius, hcert⟩ :=
    Placement.exists_certificate_eventually_of_lampSources M
  refine noPortsDictionaryBound_of_dictionarySources
    { infinite := inferInstance, certExponent := κ, certExponent_pos := hκ, lamp := lamp,
      lamp_pos := hlamp, radius := radius, radius_pos := hradius, star := 20000,
      star_nonneg := by norm_num, sharing := 5, sharing_nonneg := by norm_num,
      exists_pricing := fun α η Cη hα hη hsum => ?_ }
  classical
  filter_upwards [hcert α η Cη hα hη hsum, eventually_gt_atTop 0] with d hc hd
  intro q t D L hde hq ht hD A term H
  have hL := H.products_pos (fun i => Infinite.natEmbedding K i)
    ((Infinite.natEmbedding K).injective.comp Fin.val_injective)
  have hmem : (⟨0, Nat.mul_pos hd hq⟩ : Fin (d * q)) ∈ (term ⟨0, hL⟩).biUnion A := by
    simp [(H.2.1 ⟨0, hL⟩).2]
  obtain ⟨f, _, hf⟩ := mem_biUnion.mp hmem
  obtain ⟨Y, _, C, u, Z, hY, hu, hcent, hnorm, hpair⟩ :=
    hc (Fin D) (fun f => (A f).image siteOf) ⟨f, ⟨_, mem_image_of_mem _ hf⟩⟩
      (fun f => (Nat.cast_le.2 (card_image_le.trans (H.1 f).2)).trans ht) (by simpa using hD)
  let := M.cat0 Y hY
  obtain ⟨S, E, htip, hhom, hconv, hδ⟩ := hreal Y hY C
  exact ⟨conePricing S C u Z q hu, certifies_conePricing S C E htip hhom hconv hδ hd hq
    (hde.mul_right q) u Z hcent hu H (fun f i hi => hpair f _ (mem_image_of_mem _ hi))
    (by simpa using hnorm)⟩

end Cslib.Circuits
