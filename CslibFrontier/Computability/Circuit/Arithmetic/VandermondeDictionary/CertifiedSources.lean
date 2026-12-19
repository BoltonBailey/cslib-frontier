/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PricedSources
public import CslibFrontier.Foundations.Geometry.PointwiseCertificate

/-!
# The no-ports dictionary bound from the lamp sources

`Cslib.Circuits.PricedDictionarySources` takes the pointwise certificate
[Anonymous, Theorem 17][Anonymous2026MonotoneCNF] as a hypothesis. Here it comes from
`Cslib.Placement.exists_certificate_eventually_of_lampSources`, and the sources keep only results
of [OpenAI2026HamiltonianPermanent] (`Cslib.Circuits.CertifiedDictionarySources`):

* lamp sources (`Cslib.Placement.LampSources`): a class of complete CAT(0) spaces with the lamp
  placement lemma (Lemma 7.3) and tangent cones (Section 7.4); the coordinate exchange
  (Equation (7.1)) is proved for every complete CAT(0) space
  (`Cslib.CAT0.expect_dist_sq_le_sum_expect_update`);
* prices on the cones of the class: for unit centered sites `u_i` and any suppliers `Z_f`, a priced
  space (`Cslib.PartyTensor.PricedSpace`) on the cone with the exterior near-star estimate
  (Theorem 8.1, the manuscript's Theorem 14) for the sites, and the upper price of the weighted
  price rules (Lemmas 2.2 and 11.1) for the suppliers.

The sets of sites of the labels are the images of their sets of columns. A label has a nonempty set
of columns, so the certificate applies when there are labels; without labels, the certificate of a
single site gives the cone and its sites. The no-ports dictionary bound follows
(`Cslib.Circuits.noPortsDictionaryBound_of_certifiedDictionarySources`).

This is a conditional step of Section 9, not the no-ports case of Theorem 1. Every product class
without ports has lamp sources (`Cslib.Probability.LampChart.LampClass.toLampSources`), but
Theorem 8.1 and the weighted price rules remain hypotheses, open under #8623. They are stated in a
priced space on the cone: the manuscript prices the product of the cone with `ℓ²` by its priced
cones, and that these are priced spaces is not formalized either.

## Main definitions

* `Cslib.Circuits.CertifiedDictionarySources`.

## Main results

* `Cslib.Circuits.noPortsDictionaryBound_of_certifiedDictionarySources`.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Theorems 14 and 17 and Section 9][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemmas 2.2, 7.3 and
  11.1, Section 7.4, Equation (7.1) and Theorem 8.1][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Real Filter Cslib.PartyTensor Cslib.Placement

/-- **Dictionary sources from the lamp sources.** An infinite field supplies prices on the cones
of the lamp class. For unit centered sites `u_i` of a cone of the class,
points `Z_f` and a Vandermonde dictionary with even site count and positive slot multiplicity,
some priced space on the cone has

* some Vandermonde matrix with exterior value at least `S - nearStar (1 + d / a) log² (d a)`, the
  slots of site `i` at `u_i` and the slot biases, where `S` is the star budget (the exterior
  near-star estimate, [OpenAI2026HamiltonianPermanent, Theorem 8.1]);
* for every displacement `τ ≥ 0` with `τ |Z_f| ≤ 1/4`, the weighted price of every Vandermonde
  minor table at most `B + sharing √m log (2 L)` whenever the transport costs of the products from
  the displaced suppliers are at most `B` (the weighted price rules,
  [OpenAI2026HamiltonianPermanent, Lemmas 2.2 and 11.1]).

These are hypotheses, open under #8623. -/
structure CertifiedDictionarySources (K : Type) [Field K] where
  /-- The field is infinite. -/
  infinite : Infinite K
  /-- The lamp sources. -/
  space : LampSources
  /-- The constant of the exterior near-star estimate. -/
  nearStar : ℝ
  nearStar_nonneg : 0 ≤ nearStar
  /-- The constant of the cost of the sum over the products. -/
  sharing : ℝ
  sharing_nonneg : 0 ≤ sharing
  /-- Prices on the cones of the class. -/
  pricing : ∀ (d a t D L : ℕ) (Cn : Type) [MetricSpace Cn] (cone : CAT0.EuclideanCone Cn),
    Even d → 1 ≤ a → space.Mem Cn → ∀ u : Fin d → Cn,
    (∀ i, dist cone.tip (u i) = 1) → cone.Centered u →
    ∀ (Z : Fin D → Cn) (A : Fin D → Finset (Fin (d * a))) (term : Fin L → Finset (Fin D)),
    IsVandermondeDictionary K t A term → ∃ P : PricedSpace K Cn,
      (∃ v : Fin (d * a) → K, Function.Injective v ∧
        ((transportBudget (slotBias d a) - nearStar * ((1 + d / a) * log (d * a) ^ 2) : ℝ) :
          EReal) ≤
          exteriorValue P (Matrix.rectVandermonde v 1 (d * a / 2)).transpose (u ∘ siteOf)
            (slotBias d a)) ∧
      ∀ v : Fin (d * a) → K, Function.Injective v → ∀ τ : ℝ, 0 ≤ τ →
        (∀ f, τ * dist cone.tip (Z f) ≤ 1 / 4) → ∀ g : Fin L → Fin (d * a) → Fin D,
          (∀ ℓ k, g ℓ k ∈ term ℓ ∧ k ∈ A (g ℓ k)) → ∀ B : ℝ,
            (∀ ℓ, ∑ k, transportCost (supplyDistance τ
              (CAT0.pairing cone.tip (u (siteOf k)) (Z (g ℓ k))) (dist cone.tip (Z (g ℓ k))))
              (slotBias d a k) ≤ B) →
            P.weightedPrice (u ∘ siteOf)
                (minorTensor (Matrix.rectVandermonde v 1 (d * a / 2)).transpose)
                (binaryWeights (slotBias d a)) ≤
              ((B + sharing * √(log (2 * d)) * log (2 * L) : ℝ) : EReal)

/-- A conditional step of [Anonymous, Section 9][Anonymous2026MonotoneCNF] toward #8623.
The pointwise certificate from the lamp sources
(`Cslib.Placement.exists_certificate_eventually_of_lampSources`) supplies the sites and the
suppliers of `Cslib.Circuits.PricedDictionarySources`. -/
theorem noPortsDictionaryBound_of_certifiedDictionarySources {K : Type} [Field K]
    (S : CertifiedDictionarySources K) : NoPortsDictionaryBound K := by
  obtain ⟨cstar, hcstar, c, hc, C, hC, hcert⟩ :=
    exists_certificate_eventually_of_lampSources S.space
  refine noPortsDictionaryBound_of_pricedDictionarySources
    { infinite := S.infinite
      certExponent := cstar
      certExponent_pos := hcstar
      lamp := c
      lamp_pos := hc
      radius := C
      radius_pos := hC
      nearStar := S.nearStar
      nearStar_nonneg := S.nearStar_nonneg
      sharing := S.sharing
      sharing_nonneg := S.sharing_nonneg
      exists_pricing := fun α η Cη hα hη hlt => ?_ }
  filter_upwards [hcert α η Cη hα hη hlt, eventually_ge_atTop 1] with d hd hd1
  intro a t D L hde ha ht hD A term hdict
  -- The sites of the labels, at most `t ≤ d ^ α` of them each.
  set Ssite : Fin D → Finset (Fin d) := fun f => (A f).image siteOf
  have hSt (f : Fin D) : ((Ssite f).card : ℝ) ≤ (d : ℝ) ^ α :=
    (Nat.cast_le.2 (card_image_le.trans (hdict.1 f).2)).trans ht
  -- A cone with unit centered sites and suppliers for the labels; without labels, the certificate
  -- of a single site gives the cone.
  obtain ⟨Cn, _, cone, u, Z, hmem, hu, hcent, hZ, hpair⟩ : ∃ (Cn : Type) (_ : MetricSpace Cn)
      (cone : CAT0.EuclideanCone Cn) (u : Fin d → Cn) (Z : Fin D → Cn), S.space.Mem Cn ∧
      (∀ i, dist cone.tip (u i) = 1) ∧ cone.Centered u ∧
      (∀ f, dist cone.tip (Z f) ^ 2 ≤ C * log (2 * d * D)) ∧
      ∀ f, ∀ i ∈ Ssite f, c * √(log (2 * d)) ≤ CAT0.pairing cone.tip (u i) (Z f) := by
    rcases Nat.eq_zero_or_pos D with rfl | hD0
    · obtain ⟨Cn, _, cone, u, -, hmem, hu, hcent, -⟩ :=
        hd Unit (fun _ => {⟨0, by omega⟩}) ⟨(), singleton_nonempty _⟩
          (fun _ => by simpa using Real.one_le_rpow (by exact_mod_cast hd1) hα.le)
          (by simpa using hD)
      exact ⟨Cn, inferInstance, cone, u, Fin.elim0, hmem, hu, hcent, fun f => f.elim0,
        fun f => f.elim0⟩
    · obtain ⟨Cn, _, cone, u, Z, hmem, hu, hcent, hZ, hpair⟩ :=
        hd (Fin D) Ssite ⟨⟨0, hD0⟩, (hdict.1 _).1.image _⟩ hSt (by simpa using hD)
      exact ⟨Cn, inferInstance, cone, u, Z, hmem, hu, hcent, fun f => by simpa using hZ f, hpair⟩
  obtain ⟨P, h14, hup⟩ := S.pricing d a t D L Cn cone hde ha hmem u hu hcent Z A term hdict
  refine ⟨Cn, inferInstance, P, u, cone.tip, fun f i => CAT0.pairing cone.tip (u i) (Z f),
    fun f => dist cone.tip (Z f), fun i => (dist_comm _ _).trans_le (hu i).le, fun f i => ?_,
    fun f k hk => hpair f (siteOf k) (mem_image.2 ⟨k, hk, rfl⟩), hZ, h14, hup⟩
  have := CAT0.abs_pairing_le cone.tip (u i) (Z f)
  rwa [hu i, one_mul] at this

end Cslib.Circuits
