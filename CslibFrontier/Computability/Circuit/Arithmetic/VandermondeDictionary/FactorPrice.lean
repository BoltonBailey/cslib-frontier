/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.ParityCorrection
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.WeightedSum

/-!
# The transport price of a factorized minor table

Grouping the columns of a dictionary product at their respective suppliers gives a restriction
of the tensor unit. Transporting its binary legs and summing over products gives the upper
minor-table price in [Anonymous2026MonotoneCNF, Section 9] using the weighted price rules
[OpenAI2026HamiltonianPermanent, Lemma 11.1]. This is the `SpectralSpace` step before the cone
construction and the diagonal-rate estimate.

## Main results

* `IsVandermondeDictionary.weightedPrice_le` bounds the price by a per-product transport-cost
  bound plus the site rate times the logarithm of the product count.

## References

* [Anonymous, *A Monotone 2-CNF with an Exponential Lower Bound for Syntactically Multilinear
  Circuits*, Section 9][Anonymous2026MonotoneCNF]
* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 11
  ][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Matrix Cslib.PartyTensor

variable {K : Type} {X : Type*} [Field K] {k n D L t : ℕ}

/-- At its suppliers a product of factors on disjoint sets of columns is a restriction of
the tensor unit, including when its scalar coefficient is zero. -/
private theorem dictionaryProduct_push_le_one [Nonempty (Fin n)] (C : Matrix (Fin k) (Fin n) K)
    (A : Fin D → Finset (Fin n)) (P : Finset (Fin D)) (hd : (P : Set (Fin D)).PairwiseDisjoint A)
    (g : Fin n → Fin D) (hg : ∀ i, g i ∈ P ∧ i ∈ A (g i))
    (T : Fin D → (Fin n → Bool) → K) (hT : ∀ f, DependsOn (T f) (A f)) (c : K) :
    push g ((minorTensor C).withEntry fun x => c * ∏ f ∈ P, T f x) ≤ 1 := by
  classical
  let extend (f : Fin D) (x : {i // g i = f} → Bool) (i : Fin n) :=
    if h : g i = f then x ⟨i, h⟩ else false
  let f₀ := g (Classical.choice ‹Nonempty (Fin n)›)
  apply le_of_map (fun f x => (if f = f₀ then c else 1) *
    (if f ∈ P then T f (extend f x) else 1)) (fun _ _ => ())
  intro x
  change c * ∏ f ∈ P, T f (fun i => x (g i) ⟨i, rfl⟩) = _ * 1
  rw [mul_one, prod_mul_distrib, Fintype.prod_ite_eq', Fintype.prod_ite_mem]
  congr 1
  refine prod_congr rfl fun f hf => hT f fun i hi => ?_
  have he : g i = f := by
    by_contra hn
    exact disjoint_left.mp (hd (hg i).1 hf hn) (hg i).2 hi
  subst f
  simp only [extend, ↓reduceDIte]
  rfl

variable [PseudoMetricSpace X] [DecidableEq X]

/-- When all assigned suppliers are at positive distance and each product has transport cost
at most `B`, the minor table pays at most `B` plus the diagonal rate of its sites times the
logarithm of the product count. -/
theorem IsVandermondeDictionary.weightedPrice_le
    {A : Fin D → Finset (Fin n)} {term : Fin L → Finset (Fin D)}
    (H : IsVandermondeDictionary K t A term) (S : SpectralSpace K X)
    (v : Fin n → K) (hv : Function.Injective v)
    (z : Fin n → X) (supplier : Fin D → X) (θ : Fin n → ℝ)
    (g : Fin L → Fin n → Fin D) (hg : ∀ ℓ i, g ℓ i ∈ term ℓ ∧ i ∈ A (g ℓ i))
    (hr : ∀ ℓ i, 0 < dist (z i) (supplier (g ℓ i))) {B : ℝ}
    (hcost : ∀ ℓ, ∑ i, Real.transportCost (dist (z i) (supplier (g ℓ i))) (θ i) ≤ B) :
    S.toPricedSpace.weightedPrice z (minorTensor (rectVandermonde v 1 (n / 2)).transpose)
      (binaryWeights θ) ≤ ((B + S.delta (univ.image z) * Real.log L : ℝ) : EReal) := by
  classical
  let C := (rectVandermonde v 1 (n / 2)).transpose
  obtain ⟨T, coef, hT, hsum⟩ := H.2.2 v hv
  let a (ℓ : Fin L) (x : Fin n → Bool) := coef ℓ * ∏ f ∈ term ℓ, T f x
  have he : (fun x => ∑ ℓ, a ℓ x) = (minorTensor C).entry := funext fun x => (hsum x).symm
  have h := S.toPricedSpace.weightedPrice_sum_le z (minorTensor C) (binaryWeights θ)
    (H.products_pos v hv) a (β := B) ?_
  · exact (congrArg (fun b : (Fin n → Bool) → K =>
      S.toPricedSpace.weightedPrice z ((minorTensor C).withEntry b) (binaryWeights θ)) he).ge.trans
        h
  intro ℓ
  let s := (minorTensor C).withEntry (a ℓ)
  have hs : S.toPricedSpace.price (supplier ∘ g ℓ) s ≤ 0 := by
    cases isEmpty_or_nonempty (Fin n) with
    | inl hempty => exact (S.price_isEmpty _ _).le
    | inr hne =>
      have hone : push (g ℓ) s ≤ 1 :=
        dictionaryProduct_push_le_one C A (term ℓ) (H.2.1 ℓ).1 (g ℓ) (hg ℓ) T hT (coef ℓ)
      rw [← S.toPricedSpace.price_push supplier (g ℓ) s, PricedSpace.price]
      apply mul_nonpos_of_nonneg_of_nonpos (S.toPricedSpace.scale_nonneg _) (Real.log_nonpos _ _)
      · exact (S.toPricedSpace.point supplier).nonneg _
      · exact ((S.toPricedSpace.point supplier).toUpperFunctional.monotone hone).trans_eq
          (S.toPricedSpace.point supplier).map_one
  let V := fun _ : Fin n => (univ : Finset Bool)
  have hV (i : Fin n) : (V i).Nonempty := univ_nonempty
  have hb := S.toPricedSpace.weightedPrice_le z (supplier ∘ g ℓ) s (binaryWeights θ)
    V hV (fun _ _ _ => mem_univ _) hs
  refine hb.trans (EReal.coe_le_coe_iff.mpr ?_)
  rw [zero_add]
  exact (sum_congr rfl fun i _ => legBound_binaryWeights θ i (hr ℓ i)).le.trans (hcost ℓ)

end Cslib.Circuits
