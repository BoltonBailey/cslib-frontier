/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ParityCorrection

/-!
# The no-ports dictionary sources in a priced space

`Cslib.Circuits.DictionarySources` takes the weighted price of a Vandermonde minor table as an
abstract number with a lower and an upper bound. Here the price is the weighted price
`Cslib.PartyTensor.PricedSpace.weightedPrice` of the minor table in a priced space, with the slots
of site `i` at a point `u i` within distance one of a tip `o` and the slot biases, and the bounds
are split by their sources (`Cslib.Circuits.PricedDictionarySources`):

* **the pointwise certificate** [Anonymous, Theorem 17][Anonymous2026MonotoneCNF], as before;
* **the exterior near-star estimate** [Anonymous, Theorem 14][Anonymous2026MonotoneCNF]
  ([OpenAI2026HamiltonianPermanent, Theorem 8.1]): for unit centered sites, some Vandermonde matrix
  has exterior value at least `S - C₀ (1 + d / a) log² (d a)`, where `S` is the star budget
  (`Cslib.Circuits.transportBudget` of the slot biases), with `M = 100 log (d a)` in the error
  `C₀ M (1 + d / a) log (d a)` of the theorem;
* **the upper price** in the priced space, by the weighted price rules (W2) and (W3) and the
  diagonal rate bound [OpenAI2026HamiltonianPermanent, Lemmas 2.2 and 11.1].

The inequality of the parity correction [Anonymous, Lemma 15][Anonymous2026MonotoneCNF] is no
longer a hypothesis: in a priced space it is `Cslib.Circuits.exteriorValue_le_weightedPrice_add`,
and it turns the exterior value into the lower price at the cost `d log 2`. So the no-ports
dictionary bound
follows from these sources (`Cslib.Circuits.noPortsDictionaryBound_of_pricedDictionarySources`).

The three sources remain hypotheses: they are steps of the manuscript's proof in every
characteristic, and their proofs remain open under #8623. They are stated in a priced space
(`Cslib.PartyTensor.PricedSpace`); the manuscript states them for its priced cones, which are not
yet shown to be priced spaces. So this file proves a conditional step of Section 9, not the
no-ports case of Theorem 1.

The weighted price is finite: it is above `⊥` at a Vandermonde minor table, which has a nonzero
entry, and below a real number by the upper price at the displacement `0`.

## Main definitions

* `Cslib.Circuits.PricedDictionarySources`: the sources, with the prices of a priced space.

## Main results

* `Cslib.Circuits.noPortsDictionaryBound_of_pricedDictionarySources` derives the Section 9
  bound assuming the pointwise certificate, exterior estimate and upper price in a priced space.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Theorem 14, Lemma 15, Theorem 17 and Section 9][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Lemmas 2.2 and 11.1,
  Theorem 8.1][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Real Filter Cslib.PartyTensor

/-- The three open hypotheses for the priced-space step of
[Anonymous, Section 9][Anonymous2026MonotoneCNF] (#8623). The manuscript uses priced cones. Here
the field is infinite and the hypotheses are
stated in a priced space. As
`Cslib.Circuits.DictionarySources`, with the pricing of each dictionary given by a priced space `X`,
points `u i` within distance one of a tip `o` for the sites, the pairings `⟨u_i, Z_f⟩` and the
norms `‖Z_f‖` of the suppliers, where `m = log (2 d)` and `Q = log (2 d D)`:

* every site covered by a label pairs with its supplier at least `lamp √m`, and the suppliers have
  squared norms at most `radius Q` (the pointwise certificate);
* some Vandermonde matrix has exterior value at least `S - nearStar (1 + d / a) log² (d a)` with
  the slot biases (the exterior near-star estimate);
* for every displacement `τ ≥ 0` with `τ ‖Z_f‖ ≤ 1/4` and every Vandermonde minor table, if the
  transport cost of supplying each column of each product from the displaced supplier of its label
  is at most `B`, then the weighted price is at most `B + sharing √m log (2 L)` (the weighted
  price rules (W2) and (W3) with the diagonal rate bound). -/
structure PricedDictionarySources (K : Type) [Field K] where
  /-- The field is infinite. -/
  infinite : Infinite K
  /-- The exponent `c_*` of the pointwise certificate. -/
  certExponent : ℝ
  certExponent_pos : 0 < certExponent
  /-- The constant `c` in `⟨u_i, Z_f⟩ ≥ c √m`. -/
  lamp : ℝ
  lamp_pos : 0 < lamp
  /-- The constant `C` in `‖Z_f‖² ≤ C Q`. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- The constant `C₀` of the exterior near-star estimate, with `M = 100 log (d a)` absorbed. -/
  nearStar : ℝ
  nearStar_nonneg : 0 ≤ nearStar
  /-- The constant of the cost `O(√m log (2 L))` of the sum over the products. -/
  sharing : ℝ
  sharing_nonneg : 0 ≤ sharing
  /-- The priced space, the sites and the suppliers of every dictionary, for every large even
  `d`. -/
  exists_pricing : ∀ α η Cη : ℝ, 0 < α → 0 < η → α + η < certExponent →
    ∀ᶠ d : ℕ in atTop, ∀ a t D L : ℕ, Even d → 1 ≤ a → (t : ℝ) ≤ (d : ℝ) ^ α →
      logb 2 D ≤ Cη * (d : ℝ) ^ η → ∀ (A : Fin D → Finset (Fin (d * a)))
        (term : Fin L → Finset (Fin D)), IsVandermondeDictionary K t A term →
        ∃ (X : Type) (_ : PseudoMetricSpace X) (P : PricedSpace K X) (u : Fin d → X) (o : X)
          (pairing : Fin D → Fin d → ℝ) (supplierNorm : Fin D → ℝ),
          (∀ i, dist (u i) o ≤ 1) ∧ (∀ f i, |pairing f i| ≤ supplierNorm f) ∧
          (∀ f, ∀ k ∈ A f, lamp * √(log (2 * d)) ≤ pairing f (siteOf k)) ∧
          (∀ f, supplierNorm f ^ 2 ≤ radius * log (2 * d * D)) ∧
          (∃ v : Fin (d * a) → K, Function.Injective v ∧
            ((transportBudget (slotBias d a) - nearStar * ((1 + d / a) * log (d * a) ^ 2) : ℝ) :
              EReal) ≤
              exteriorValue P (Matrix.rectVandermonde v 1 (d * a / 2)).transpose (u ∘ siteOf)
                (slotBias d a)) ∧
          ∀ v : Fin (d * a) → K, Function.Injective v → ∀ τ : ℝ, 0 ≤ τ →
            (∀ f, τ * supplierNorm f ≤ 1 / 4) → ∀ g : Fin L → Fin (d * a) → Fin D,
              (∀ ℓ k, g ℓ k ∈ term ℓ ∧ k ∈ A (g ℓ k)) → ∀ B : ℝ,
                (∀ ℓ, ∑ k, transportCost (supplyDistance τ (pairing (g ℓ k) (siteOf k))
                  (supplierNorm (g ℓ k))) (slotBias d a k) ≤ B) →
                P.weightedPrice (u ∘ siteOf)
                    (minorTensor (Matrix.rectVandermonde v 1 (d * a / 2)).transpose)
                    (binaryWeights (slotBias d a)) ≤
                  ((B + sharing * √(log (2 * d)) * log (2 * L) : ℝ) : EReal)

private theorem PricedDictionarySources.toDictionarySources_exists_pricing {K : Type} [Field K]
    (S : PricedDictionarySources K) (α η Cη : ℝ) (hα : 0 < α) (hη : 0 < η)
    (hlt : α + η < S.certExponent) :
    ∀ᶠ d : ℕ in atTop, ∀ a t D L : ℕ, Even d → 1 ≤ a → (t : ℝ) ≤ (d : ℝ) ^ α →
      logb 2 D ≤ Cη * (d : ℝ) ^ η → ∀ (A : Fin D → Finset (Fin (d * a)))
        (term : Fin L → Finset (Fin D)), IsVandermondeDictionary K t A term →
        ∃ P : DictionaryPricing K d a D,
          P.Certifies A term S.lamp S.radius (S.nearStar + log 2) S.sharing := by
  filter_upwards [S.exists_pricing α η Cη hα hη hlt] with d hd
  intro a t D L hde ha ht hD A term hdict
  obtain ⟨X, _, P, u, o, pairing, supplierNorm, hu, habs, hcert, hrad, ⟨v₀, hv₀, h14⟩, hup⟩ :=
    hd a t D L hde ha ht hD A term hdict
  -- The weighted price of a Vandermonde minor table is above `⊥`.
  have hbot (v : Fin (d * a) → K) (hv : Function.Injective v) :
      P.weightedPrice (u ∘ siteOf)
        (minorTensor (Matrix.rectVandermonde v 1 (d * a / 2)).transpose)
        (binaryWeights (slotBias d a)) ≠ ⊥ := by
    obtain ⟨x, hx⟩ := exists_minorTable_ne_zero v hv
    exact P.weightedPrice_ne_bot _ _ _ (x := x) hx
  -- The label of each column in each product.
  have hcover (ℓ : Fin L) (k : Fin (d * a)) : ∃ f, f ∈ term ℓ ∧ k ∈ A f := by
    have hk : k ∈ (term ℓ).biUnion A := by
      rw [(hdict.2.1 ℓ).2]
      exact Finset.mem_univ k
    exact Finset.mem_biUnion.mp hk
  choose g hg using hcover
  refine ⟨{ price := fun C => (P.weightedPrice (u ∘ siteOf) (minorTensor C)
              (binaryWeights (slotBias d a))).toReal
            pairing := pairing
            supplierNorm := supplierNorm
            abs_pairing_le := habs }, hcert, hrad, ⟨v₀, hv₀, ?_⟩, ?_⟩
  · -- The lower price: Theorem 14, then Lemma 15.
    set W := P.weightedPrice (u ∘ siteOf)
      (minorTensor (Matrix.rectVandermonde v₀ 1 (d * a / 2)).transpose)
      (binaryWeights (slotBias d a))
    -- The upper price at the displacement `0` makes the weighted price finite.
    have htop : W ≠ ⊤ := by
      have h := hup v₀ hv₀ 0 le_rfl (fun _ => by norm_num) g hg
        (transportBudget (slotBias d a)) fun _ => by
          simp [supplyDistance, Real.softplus_transportCost_one, transportBudget]
      exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h
    have h15 := exteriorValue_le_weightedPrice_add P
      (Matrix.rectVandermonde v₀ 1 (d * a / 2)).transpose u o hu (slotBias d a)
    have h : ((transportBudget (slotBias d a) -
        S.nearStar * ((1 + d / a) * log (d * a) ^ 2) : ℝ) : EReal) ≤
        W + ((d * log 2 : ℝ) : EReal) := h14.trans h15
    rw [← EReal.coe_toReal htop (hbot v₀ hv₀), ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    change _ ≤ W.toReal
    have hY : 0 ≤ (1 + (d : ℝ) / a) * log (d * a) ^ 2 := by positivity
    have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    have := S.nearStar_nonneg
    have := log_nonneg (one_le_two : (1 : ℝ) ≤ 2)
    nlinarith
  · -- The upper price.
    intro v hv τ hτ hτn g' hg' B hB
    exact (EReal.toReal_le_toReal (hup v hv τ hτ hτn g' hg' B hB) (hbot v hv)
      (EReal.coe_ne_top _)).trans_eq (EReal.toReal_coe _)

/-- **The abstract sources.** The weighted price of the minor tables in the priced space prices
every dictionary: the exterior near-star estimate and the inequality of the parity correction
(Lemma 15) in the priced space give the lower price with the deficit constant `nearStar + log 2`.
-/
private noncomputable def PricedDictionarySources.toDictionarySources {K : Type} [Field K]
    (S : PricedDictionarySources K) : DictionarySources K where
  infinite := S.infinite
  certExponent := S.certExponent
  certExponent_pos := S.certExponent_pos
  lamp := S.lamp
  lamp_pos := S.lamp_pos
  radius := S.radius
  radius_pos := S.radius_pos
  star := S.nearStar + log 2
  star_nonneg := add_nonneg S.nearStar_nonneg (log_nonneg one_le_two)
  sharing := S.sharing
  sharing_nonneg := S.sharing_nonneg
  exists_pricing := S.toDictionarySources_exists_pricing

/-- A conditional step of [Anonymous, Section 9][Anonymous2026MonotoneCNF]. The pointwise
certificate, exterior near-star estimate and upper price in a priced space are open hypotheses
in #8623. The parity correction gives the lower price needed for the dictionary bound. -/
theorem noPortsDictionaryBound_of_pricedDictionarySources {K : Type} [Field K]
    (S : PricedDictionarySources K) : NoPortsDictionaryBound K :=
  noPortsDictionaryBound_of_dictionarySources S.toDictionarySources

end Cslib.Circuits
