/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.DecisionTree.Basic
public import CslibFrontier.Foundations.Combinatorics.BernoulliSubset
import CslibFrontier.Computability.DecisionTree.RandomRestriction

/-!
# Simultaneous restriction of a family of tests

For each test and small rejecting input, suppose that an accepting extension is unlikely
except on a small fraction of arrays. Charge those arrays separately, then apply the two
stages of thinning on the remaining arrays. The final estimate sums over all arrays, so
the incoming event `G` may depend on the array.
-/

public section

namespace Cslib.DecisionTree

open Finset Combinatorics.BernoulliSubset

variable {ι J X : Type*} [DecidableEq ι] [Fintype X]

/-- Cover a finite sum by a uniform bound plus the cardinalities of exceptional sets. -/
private theorem sum_le_of_exceptional_sets (I : Finset J) (B : J → Finset X)
    (f : X → ℝ) {b ε : ℝ} (hb : 0 ≤ b) (h1 : ∀ x, f x ≤ 1)
    (hB : ∀ j ∈ I, (#(B j) : ℝ) ≤ ε)
    (h : ∀ x, (∀ j ∈ I, x ∉ B j) → f x ≤ b) :
    ∑ x, f x ≤ Fintype.card X * b + #I * ε := by
  classical
  calc
    _ ≤ ∑ x, (b + if x ∈ I.biUnion B then 1 else 0) := sum_le_sum fun x _ => by
      split_ifs with hx
      · linarith [h1 x]
      · simpa using h x fun j hj hxj => hx (mem_biUnion.2 ⟨j, hj, hxj⟩)
    _ = Fintype.card X * b + (#(I.biUnion B) : ℝ) := by simp [sum_add_distrib, -mem_biUnion]
    _ ≤ _ := add_le_add_right ((Nat.cast_le.2 card_biUnion_le).trans <| by
      simpa [Nat.cast_sum] using sum_le_card_nsmul I (fun j => (#(B j) : ℝ)) ε hB) _

/-- Two-stage thinning for a family of tests on a uniform array. The parameter `ε`
bounds the fraction of arrays satisfying `G` that both reject at a fixed small base
set and have extension probability at least one half. Fractions use the entire array
space as denominator. The conclusion counts failures of the implication from `G` to
simultaneous depth at most `m`, summing over the same space. -/
theorem sum_bernProb_exists_no_tree_le (I : Finset J) (F : J → X → Finset ι → Bool)
    (R : Finset ι) (G : X → Prop) (m H c : ℕ) (hR : #R ≤ 2 ^ m) (hH : 0 < H)
    (hcert : ∀ i ∈ I, ∀ x, G x → ∀ Y ⊆ R, F i x Y = true →
      ∃ C : Finset ι, #C ≤ c ∧ ∀ Z ⊆ R, (∀ j ∈ C, j ∈ Z ↔ j ∈ Y) → F i x Z = true)
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 2)
    (hext : ∀ i ∈ I, ∀ T ⊆ R, #T ≤ m → ∀ B : Finset X,
      (∀ x ∈ B, G x ∧ F i x T = false ∧
        1 / 2 ≤ bernProb R p (fun S => ∃ D ⊆ S \ T, F i x (T ∪ D) = true)) →
      (#B : ℝ) ≤ Fintype.card X * ε) :
    (∑ x, bernProb R (p * p) (fun S => G x ∧ ∃ i ∈ I, ¬ ∃ t : DecisionTree ι Bool,
      t.depth ≤ m ∧ t.Computes (fun y => F i x (S.filter fun j => y j)))) ≤
      Fintype.card X * (#I : ℝ) * ((m + 1 : ℝ) * 2 ^ (m ^ 2) * (ε + (1 / 2) ^ H) +
        (2 * (H * c : ℝ) * p) ^ m) := by
  classical
  let fail (i : J) (x : X) (S : Finset ι) := G x ∧ ¬ ∃ t : DecisionTree ι Bool,
    t.depth ≤ m ∧ t.Computes (fun y => F i x (S.filter fun j => y j))
  have hp0' : 0 ≤ p * p := by positivity
  have hp1' : p * p ≤ 1 := by nlinarith
  refine ((sum_le_sum fun x _ =>
    (bernProb_mono hp0' hp1' fun _ _ ⟨hg, i, hi, h⟩ => ⟨i, hi, hg, h⟩).trans
      (bernProb_exists_le I R hp0' hp1' (fail · x))).trans_eq sum_comm).trans <|
    (sum_le_card_nsmul _ _ _ fun i hi => ?_).trans_eq
      (by rw [nsmul_eq_mul, ← mul_assoc, mul_comm (#I : ℝ)])
  let K := R.powerset.filter fun T => #T ≤ m
  let B (T : Finset ι) := univ.filter fun x => G x ∧ F i x T = false ∧
    1 / 2 ≤ bernProb R p (fun S => ∃ D ⊆ S \ T, F i x (T ∪ D) = true)
  have hε : 0 ≤ Fintype.card X * ε :=
    by simpa using hext i hi ∅ (empty_subset _) (Nat.zero_le _) ∅ (by simp)
  have hK : (#K : ℝ) ≤ (m + 1 : ℝ) * 2 ^ (m ^ 2) := by exact_mod_cast small_sets_bound hR
  have hb : 0 ≤ (m + 1 : ℝ) * 2 ^ (m ^ 2) * (1 / 2) ^ H + (2 * (H * c : ℝ) * p) ^ m := by
    positivity
  refine (sum_le_of_exceptional_sets K B _ hb (fun _ => bernProb_le_one _ hp0' hp1' _)
    (fun T hT => hext i hi T (mem_powerset.1 (mem_filter.1 hT).1) (mem_filter.1 hT).2 _
      fun _ h => (mem_filter.1 h).2)
    fun x hx => ?_).trans (by nlinarith)
  by_cases hg : G x
  · exact (bernProb_mono hp0' hp1' fun _ _ h => h.2).trans
      (bernProb_no_tree_le_of_extension_prob_le_half _ R m H c hR hH (hcert i hi x hg) hp0 hp
        fun T hT hm hf => le_of_not_ge fun hl => hx T (mem_filter.2 ⟨mem_powerset.2 hT, hm⟩)
          (mem_filter.2 ⟨mem_univ _, hg, hf, hl⟩))
  · simpa [fail, hg] using hb

end Cslib.DecisionTree
