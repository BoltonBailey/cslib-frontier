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

/-!
# Decision trees after thinning a set of variables

A test `F` takes the set of positive coordinates as input. For each small positive set `T`,
suppose that every extension changing the answer must meet a fixed set of at most `B` further
coordinates. A residual decision tree queries an available coordinate from that set. An answer
of one adds the coordinate to `T`. Both branches remove it from the available set.

## Main results

* `exists_exceptional_sets` counts the possible sets of coordinates on long paths before the
  last thinning.
* `bernProb_no_tree_le_of_no_disjoint_extensions` derives the probability bound from small
  accepting certificates and a bound on the number of disjoint accepting extensions.
-/

public section

namespace Cslib.DecisionTree

open Finset Combinatorics.BernoulliSubset
open scoped Function

variable {ι : Type*} [DecidableEq ι]

/-- Count the sets of coordinates on paths of length `m`. Each step has at most `B` choices
of coordinate and two answers. A surviving restriction that contains none of these sets
admits a tree of depth at most `m`. -/
theorem exists_exceptional_sets (F : Finset ι → Bool) (S : Finset ι) (m B : ℕ)
    (hP : ∀ T ⊆ S, #T ≤ m → ∃ P ⊆ S \ T, #P ≤ B ∧
      ∀ Y, T ⊆ Y → Y ⊆ S → Disjoint Y P → F Y = F T) :
    ∃ E : Finset (Finset ι), #E ≤ (2 * B) ^ m ∧ (∀ D ∈ E, D ⊆ S ∧ #D = m) ∧
      ∀ R ⊆ S, (∀ D ∈ E, ¬ D ⊆ R) → ∃ t : DecisionTree ι Bool,
        t.depth ≤ m ∧ t.Computes (fun x => F (R.filter fun i => x i)) := by
  -- T records earlier positive answers, A the coordinates still available for queries.
  suffices ∀ (k : ℕ) (T A : Finset ι), T ⊆ S → A ⊆ S → #T + k ≤ m →
      ∃ E : Finset (Finset ι), #E ≤ (2 * B) ^ k ∧ (∀ D ∈ E, D ⊆ A ∧ #D = k) ∧
        ∀ R ⊆ A, (∀ D ∈ E, ¬ D ⊆ R) → ∃ t : DecisionTree ι Bool,
          t.depth ≤ k ∧ t.Computes (fun x => F (T ∪ R.filter fun i => x i)) by
    simpa using this m ∅ S (empty_subset _) Subset.rfl (by simp)
  intro k
  induction k with
  | zero => exact fun _ _ _ _ _ =>
    ⟨{∅}, by simp, by simp, fun _ _ h => (h ∅ (by simp) (empty_subset _)).elim⟩
  | succ k ih =>
    intro T A hT hA hk
    obtain ⟨P, hPS, hB, hstable⟩ := hP T hT (by omega)
    let Q := A ∩ P
    choose E hE hsize htree using fun (i : Q) (b : Bool) =>
      ih (cond b (insert i.val T) T) (A.erase i.val)
        (by cases b <;> simp [insert_subset_iff, hT, hA (mem_inter.1 i.property).1])
        ((erase_subset _ _).trans hA) (by cases b <;> grind [card_insert_le])
    refine ⟨Q.attach.biUnion fun i => (E i false ∪ E i true).image (insert i.val), ?_, ?_, ?_⟩
    · refine (card_biUnion_le_card_mul _ _ (2 * (2 * B) ^ k) fun i _ => card_image_le.trans <|
        (card_union_le _ _).trans (by linarith [hE i false, hE i true])).trans ?_
      rw [card_attach, pow_succ', mul_comm 2 B, mul_assoc]
      exact Nat.mul_le_mul_right _ ((card_le_card inter_subset_right).trans hB)
    · intro D hD
      obtain ⟨i, -, hD'⟩ := mem_biUnion.1 hD
      obtain ⟨U, hU, rfl⟩ := mem_image.1 hD'
      have ⟨hUA, hcard⟩ := (mem_union.1 hU).elim (hsize i false U) (hsize i true U)
      exact ⟨insert_subset (mem_inter.1 i.property).1 (subset_erase.1 hUA).1,
        by rw [card_insert_of_notMem (subset_erase.1 hUA).2, hcard]⟩
    · intro R hR havoid
      by_cases h : Disjoint R P
      · exact ⟨leaf (F T), Nat.zero_le _, fun x => (hstable _ subset_union_left
          (union_subset hT ((filter_subset _ R).trans (hR.trans hA)))
          (disjoint_union_left.2 ⟨(subset_sdiff.1 hPS).2.symm,
            disjoint_of_subset_left (filter_subset _ _) h⟩)).symm⟩
      obtain ⟨i, hi, hiP⟩ := not_disjoint_iff.1 h
      let j : Q := ⟨i, mem_inter.2 ⟨hR hi, hiP⟩⟩
      have branch (b : Bool) := htree j b (R.erase i) (erase_subset_erase _ hR) fun D hD hsub =>
        havoid (insert i D) (mem_biUnion.2 ⟨j, mem_attach _ _, mem_image_of_mem _
          (by cases b <;> simp [hD])⟩) (insert_subset hi (hsub.trans (erase_subset _ _)))
      obtain ⟨⟨t₀, hd₀, he₀⟩, ⟨t₁, hd₁, he₁⟩⟩ := And.intro (branch false) (branch true)
      exact ⟨node i t₀ t₁, Nat.succ_le_succ (max_le hd₀ hd₁), fun x => by
        cases hx : x i <;>
          simp only [eval_node, hx, Bool.cond_false, Bool.cond_true, he₀ x, he₁ x] <;>
          exact congrArg F (ext fun u => by by_cases hu : u = i <;> simp [j, hu, hx, hi])⟩

omit [DecidableEq ι] in
/-- Greedy packing. Each chosen set removes at most `c` available coordinates, and
the process must stop before it finds `H` pairwise disjoint sets. -/
private theorem exists_transversal (S : Finset ι) (H c : ℕ) (A : Finset ι → Prop)
    (hpack : ¬ ∃ U : Fin H → Finset ι,
      (∀ i, U i ⊆ S ∧ A (U i)) ∧ Pairwise (Disjoint on U)) :
    ∃ P ⊆ S, #P ≤ H * c ∧ ∀ D ⊆ S, #D ≤ c → Disjoint D P → ¬ A D := by
  classical
  induction H generalizing S with
  | zero => exact (hpack ⟨Fin.elim0, fun i => i.elim0, fun {i} => i.elim0⟩).elim
  | succ H ih =>
    rcases em (∃ D ⊆ S, #D ≤ c ∧ A D) with ⟨D, hD, hc, ha⟩ | h
    · obtain ⟨P, hP, hcard, hmeet⟩ := ih (S \ D) fun ⟨U, hU, hdis⟩ =>
        hpack ⟨Fin.cons D U, Fin.forall_fin_succ.2 ⟨⟨hD, ha⟩,
            fun i => ⟨(hU i).1.trans sdiff_subset, (hU i).2⟩⟩,
          pairwise_fin_succ_iff.2 ⟨fun i => (subset_sdiff.1 (hU i).1).2,
            fun i => (subset_sdiff.1 (hU i).1).2.symm, hdis⟩⟩
      exact ⟨P ∪ D, union_subset (hP.trans sdiff_subset) hD,
        (card_union_le P D).trans (by linarith),
        fun X hX hsize hdis => hmeet X (subset_sdiff.2 ⟨hX, (disjoint_union_right.1 hdis).2⟩)
          hsize (disjoint_union_right.1 hdis).1⟩
    · exact ⟨∅, empty_subset _, Nat.zero_le _, fun D hD hc _ ha => h ⟨D, hD, hc, ha⟩⟩

/-- A step in the restriction argument. Suppose every accepting input has a certificate
of size at most `c`, and no rejecting input of size at most `m` has `H` disjoint accepting
extensions. Retaining each coordinate independently with probability `p` makes the test
computable by a depth-`m` tree except with probability at most `(2 H c p)^m`. -/
theorem bernProb_no_tree_le_of_no_disjoint_extensions (F : Finset ι → Bool) (S : Finset ι)
    (m H c : ℕ) (hH : 0 < H)
    (hcert : ∀ Y ⊆ S, F Y = true → ∃ C : Finset ι, #C ≤ c ∧
      ∀ Z ⊆ S, (∀ i ∈ C, i ∈ Z ↔ i ∈ Y) → F Z = true)
    (hpack : ∀ T ⊆ S, #T ≤ m → F T = false → ¬ ∃ U : Fin H → Finset ι,
      (∀ i, U i ⊆ S \ T ∧ F (T ∪ U i) = true) ∧ Pairwise (Disjoint on U))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    bernProb S p (fun R => ¬ ∃ t : DecisionTree ι Bool,
      t.depth ≤ m ∧ t.Computes (fun x => F (R.filter fun i => x i))) ≤
        (2 * (H * c : ℝ) * p) ^ m := by
  obtain ⟨E, hnum, hsize, htree⟩ := exists_exceptional_sets F S m (H * c) fun T hT hm => by
    cases ht : F T with
    | true =>
      obtain ⟨C, hC, hfix⟩ := hcert T hT ht
      exact ⟨C ∩ (S \ T), inter_subset_right,
        (card_le_card inter_subset_left).trans (hC.trans (Nat.le_mul_of_pos_left _ hH)),
        fun Y hTY hY hdis => hfix Y hY fun i hi =>
          ⟨fun h => by_contra fun hn => disjoint_left.1 hdis h (by simp [hi, hY h, hn]),
            fun h => hTY h⟩⟩
    | false =>
      obtain ⟨P, hPS, hcard, hmeet⟩ := exists_transversal (S \ T) H c
        (fun D => F (T ∪ D) = true) (hpack T hT hm ht)
      refine ⟨P, hPS, hcard, fun Y hTY hY hdis => Bool.eq_false_iff.2 fun ha => ?_⟩
      obtain ⟨C, hC, hfix⟩ := hcert Y hY ha
      -- Keep only the positive certificate coordinates outside T.
      have hDY : C ∩ (Y \ T) ⊆ Y := inter_subset_right.trans sdiff_subset
      exact hmeet _ (inter_subset_right.trans (sdiff_subset_sdiff hY Subset.rfl))
        ((card_le_card inter_subset_left).trans hC) (disjoint_of_subset_left hDY hdis)
        (hfix _ ((union_subset hTY hDY).trans hY) fun i hi =>
          ⟨fun h => union_subset hTY hDY h, fun h => by by_cases hiT : i ∈ T <;> simp [hi, hiT, h]⟩)
  calc
    _ ≤ ∑ D ∈ E, bernProb S p (fun R => D ⊆ R) :=
      (bernProb_mono hp0 hp1 fun R hR h => by_contra fun hn =>
        h (htree R hR fun D hD hs => hn ⟨D, hD, hs⟩)).trans (bernProb_exists_le E S hp0 hp1 _)
    _ ≤ #E • p ^ m := sum_le_card_nsmul _ _ _ fun D hD =>
      ((bernProb_subset (hsize D hD).1 p).trans (congrArg (p ^ ·) (hsize D hD).2)).le
    _ ≤ _ := by
      rw [nsmul_eq_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) (by positivity)

end Cslib.DecisionTree
