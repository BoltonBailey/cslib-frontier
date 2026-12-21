/-
Copyright (c) 2026 Karn Seth, Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Communication.NIH.Protocol
public import CslibFrontier.Probability.Hellinger
public import CslibFrontier.Probability.Product
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Multiparty NIH leaf laws, Hellinger Cut-and-Paste, and Jayram's inequality

This module establishes the multiparty number-in-hand (NIH) Hellinger-distance machinery over
`CslibFrontier.Computability.Communication.NIH.Protocol`:

1. **Leaf-transcript product factorization (`leafDist`, `mixDist`):** Under any product input
   distribution `ν`, the leaf-transcript law `leafDist p ν` of a deterministic NIH protocol `p`
   factors across players (`∏ i, ν i (p.leafSide l i)`), yielding exact multiparty Hellinger
   Cut-and-Paste for disjoint player subsets `A, B` (`bhattacharyya_leafDist_cutAndPaste`,
   `hellingerSq_leafDist_cutAndPaste`,
   [BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.3], [Jayram2009]).
2. **Jayram's *Hellinger Strikes Back* inequality (`prod_mul_hellingerSq_leafDist_le`,
   `hellingerSq_leafDist_le_two_mul_sum`):** Instantiating the general Cut-and-Paste Hellinger
   inequality `Cslib.Probability.PMF.prod_mul_hellingerSq_biUnion_le` yields the sharp
   product-factor star-vs-diagonal squared Hellinger inequality
   `(∏ k < ⌈log₂ t⌉, (1 - 2 ^ -(k + 1))) * h²(leafDist p μ₀, leafDist p μ₁) ≤
     ∑ j, h²(leafDist p μ₀, leafDist p (update μ₀ j _))`
   for every `t : ℕ` [Jayram2009], together with the sharp `t = 2` constant `2`
   [BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.4].

## Main definitions

* `Cslib.Communication.NIH.leafDist`: leaf-transcript distribution of an NIH protocol under
  independent player input distributions.
* `Cslib.Communication.NIH.mixDist`: subset-indexed product distribution interpolating `μ₀` and
  `μ₁`.

## Main results

* `Cslib.Communication.NIH.bhattacharyya_leafDist_cutAndPaste`,
  `Cslib.Communication.NIH.hellingerSq_leafDist_cutAndPaste`: multiparty Hellinger Cut-and-Paste
  for disjoint player subsets.
* `Cslib.Communication.NIH.prod_mul_hellingerSq_leafDist_le`,
  `Cslib.Communication.NIH.hellingerSq_leafDist_le_two_mul_sum`: Jayram's product-factor
  multiparty star-vs-diagonal squared Hellinger inequality [Jayram2009] and its sharp `t = 2`
  specialization [BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.4].

## References

* [Z. Bar-Yossef, T. S. Jayram, R. Kumar, and D. Sivakumar, *An information statistics approach
  to data stream and communication complexity*, Section 6, Lemmas 6.3–6.4]
  [BarYossefJayramKumarSivakumar2004].
* [T. S. Jayram, *Hellinger strikes back: a note on the multi-party information complexity of
  AND*][Jayram2009].
-/

public section

namespace Cslib.Communication.NIH

open Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal

universe w

variable {Z : Type w}

/-- Leaf distribution of an NIH protocol `p` when players hold independent inputs drawn from
`ν : ∀ j, PMF (X j)`. -/
noncomputable def leafDist {t : ℕ} {X : Fin t → Type*} [∀ j, Finite (X j)]
    (p : ViewProtocol X Z) (ν : ∀ j, PMF (X j)) : PMF (Fin p.leafCount) :=
  (PMF.pi ν).map (p.leaf view)

theorem leafDist_eq {t : ℕ} {X : Fin t → Type*} [∀ j, Finite (X j)]
    (p : ViewProtocol X Z) (ν : ∀ j, PMF (X j)) :
    leafDist p ν = (PMF.pi ν).map (p.leaf view) := by
  rw [leafDist]

private lemma leafDist_apply_eq_prod {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (ν : ∀ i, PMF (X i)) (l : Fin p.leafCount) :
    (leafDist p ν l).toReal = ∏ i, ((ν i).toOuterMeasure (p.leafSide l i)).toReal := by
  classical
  let := fun i => Fintype.ofFinite (X i)
  have henn : leafDist p ν l = ∏ i, (ν i).toOuterMeasure (p.leafSide l i) := by
    rw [leafDist_eq, PMF.map_apply, tsum_fintype]
    have hpt (x : ∀ i, X i) :
        (@ite ℝ≥0∞ (l = p.leaf view x) (Classical.propDecidable _) ((PMF.pi ν) x) 0) =
          ∏ i, (p.leafSide l i).indicator (ν i) (x i) := by
      by_cases hl : l = p.leaf view x
      · have hall : ∀ i, x i ∈ p.leafSide l i := by
          simpa only [view_apply] using p.leaf_eq_iff.mp hl.symm
        rw [ite_eq_left hl, pi_apply]
        exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hall i) _).symm
      · have hnot : ¬ ∀ i, x i ∈ p.leafSide l i := fun h =>
          hl (p.leaf_eq_iff.mpr (by simpa only [view_apply] using h)).symm
        push Not at hnot
        obtain ⟨i₀, hi₀⟩ := hnot
        rw [ite_eq_right hl]
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
    refine (Finset.sum_congr rfl fun x _ => hpt x).trans ?_
    rw [← Fintype.prod_sum (fun i a => (p.leafSide l i).indicator (ν i) a)]
    exact Finset.prod_congr rfl fun i _ => (PMF.toOuterMeasure_apply_fintype _ _).symm
  rw [henn, ENNReal.toReal_prod]

/-- Subset-indexed product distribution assigning `μ₁ i` to players `i ∈ S` and `μ₀ i` to players
`i ∉ S`. -/
def mixDist {t : ℕ} {X : Fin t → Type*} (μ₀ μ₁ : ∀ i, PMF (X i)) (S : Finset (Fin t)) :
    ∀ i, PMF (X i) :=
  fun i => if i ∈ S then μ₁ i else μ₀ i

@[simp] theorem mixDist_empty {t : ℕ} {X : Fin t → Type*} (μ₀ μ₁ : ∀ i, PMF (X i)) :
    mixDist μ₀ μ₁ ∅ = μ₀ := by
  funext i
  simp [mixDist]

@[simp] theorem mixDist_univ {t : ℕ} {X : Fin t → Type*} (μ₀ μ₁ : ∀ i, PMF (X i)) :
    mixDist μ₀ μ₁ Finset.univ = μ₁ := by
  funext i
  simp [mixDist]

/-- Mixing `μ₀` and `μ₁` on a singleton `{j}` updates only coordinate `j`. -/
theorem mixDist_singleton {t : ℕ} {X : Fin t → Type*} (μ₀ μ₁ : ∀ i, PMF (X i)) (j : Fin t) :
    mixDist μ₀ μ₁ {j} = Function.update μ₀ j (μ₁ j) := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [mixDist]
  · simp [mixDist, hi]

/-- **Multiparty Hellinger Cut-and-Paste (Bhattacharyya form):** for disjoint subsets `A, B` of
players, the Bhattacharyya coefficient between `mixDist μ₀ μ₁ A` and `mixDist μ₀ μ₁ B` equals that
between `μ₀` and `mixDist μ₀ μ₁ (A ∪ B)`
[BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.3], [Jayram2009]. -/
theorem bhattacharyya_leafDist_cutAndPaste {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) {A B : Finset (Fin t)} (hdisj : Disjoint A B) :
    bhattacharyya (leafDist p (mixDist μ₀ μ₁ A)) (leafDist p (mixDist μ₀ μ₁ B)) =
      bhattacharyya (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A ∪ B))) := by
  rw [bhattacharyya_eq_sum, bhattacharyya_eq_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [leafDist_apply_eq_prod, leafDist_apply_eq_prod, leafDist_apply_eq_prod,
    leafDist_apply_eq_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases hiA : i ∈ A
  · have hiB : i ∉ B := Finset.disjoint_left.mp hdisj hiA
    simp only [mixDist, hiA, hiB, Finset.mem_union, true_or, ↓reduceIte, mul_comm]
  · by_cases hiB : i ∈ B
    · simp only [mixDist, hiA, hiB, Finset.mem_union, or_true, ↓reduceIte]
    · simp only [mixDist, hiA, hiB, Finset.mem_union, or_self, ↓reduceIte]

/-- **Multiparty Hellinger Cut-and-Paste:** for disjoint subsets `A, B` of players,
`h²(leafDist p (mixDist μ₀ μ₁ A), leafDist p (mixDist μ₀ μ₁ B)) =
 h²(leafDist p μ₀, leafDist p (mixDist μ₀ μ₁ (A ∪ B)))`
[BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.3], [Jayram2009]. -/
theorem hellingerSq_leafDist_cutAndPaste {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) {A B : Finset (Fin t)} (hdisj : Disjoint A B) :
    hellingerSq (leafDist p (mixDist μ₀ μ₁ A)) (leafDist p (mixDist μ₀ μ₁ B)) =
      hellingerSq (leafDist p μ₀) (leafDist p (mixDist μ₀ μ₁ (A ∪ B))) := by
  simp only [hellingerSq_eq_one_sub_bhattacharyya, bhattacharyya_leafDist_cutAndPaste p μ₀ μ₁ hdisj]

/-- **Product-factor form of Jayram's multiparty Hellinger inequality (*Hellinger Strikes Back*):**
for every `t : ℕ`, every deterministic `t`-party NIH protocol `p`, and all product input
distributions `μ₀, μ₁`,
`(∏ k < ⌈log₂ t⌉, (1 - (1 / 2) ^ (k + 1))) * h²(leafDist p μ₀, leafDist p μ₁) ≤
  ∑ j, h²(leafDist p μ₀, leafDist p (update μ₀ j (μ₁ j)))` [Jayram2009]. -/
theorem prod_mul_hellingerSq_leafDist_le
    {t : ℕ} {X : Fin t → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) :
    (∏ k ∈ Finset.range (Nat.clog 2 t), (1 - ((2 : ℝ)⁻¹) ^ (k + 1))) *
        hellingerSq (leafDist p μ₀) (leafDist p μ₁) ≤
      ∑ j : Fin t, hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ j (μ₁ j))) := by
  simpa only [Fintype.card_fin, Finset.biUnion_singleton_eq_self, mixDist_empty, mixDist_univ,
    mixDist_singleton] using
    prod_mul_hellingerSq_biUnion_le
      (fun S => leafDist p (mixDist μ₀ μ₁ S))
      (fun hdisj => hellingerSq_leafDist_cutAndPaste p μ₀ μ₁ hdisj)
      (fun j : Fin t => {j}) (fun _ _ h => Finset.disjoint_singleton.mpr h)

/-- **Two-party diagonal-to-axis Hellinger bound:** for every deterministic `2`-party NIH protocol
`p` and all product input distributions `μ₀, μ₁`,
`h²(leafDist p μ₀, leafDist p μ₁) ≤ 2 * ∑ j, h²(leafDist p μ₀, leafDist p (update μ₀ j (μ₁ j)))`
[BarYossefJayramKumarSivakumar2004, Section 6, Lemma 6.4]. -/
theorem hellingerSq_leafDist_le_two_mul_sum
    {X : Fin 2 → Type*} [∀ i, Finite (X i)]
    (p : ViewProtocol X Z) (μ₀ μ₁ : ∀ i, PMF (X i)) :
    hellingerSq (leafDist p μ₀) (leafDist p μ₁) ≤
      2 * ∑ j : Fin 2, hellingerSq (leafDist p μ₀) (leafDist p (Function.update μ₀ j (μ₁ j))) := by
  have hmain := prod_mul_hellingerSq_leafDist_le p μ₀ μ₁
  rw [show Nat.clog 2 2 = 1 by decide, Finset.prod_range_one] at hmain
  linarith

end Cslib.Communication.NIH
