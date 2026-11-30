/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Mechanism.CombinatorialAuction.Hardness
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Checked client tests for single-minded WDP hardness (NRTV Propositions 11.5 & 11.6)

Exercises `SingleMindedWDP`, `SingleMindedWDP.verifier`, `IndependentSet.toSingleMindedWDP`,
`SingleMindedWDP_npComplete`, and `GapSingleMindedWDP_npHard` ([BlumrosenNisan2007], §11.2.1,
pp. 271–272):

* **Repeated-bid boundary witnesses**:
  - Two identical bids for the empty bundle `([], 5)` are mutually compatible (`optWelfare = 10`,
    and `SingleMindedWDP.verifier` accepts mask `[true, true]`).
  - Two identical bids for a nonempty bundle `([7], 5)` conflict (`optWelfare = 5`, so
    `SingleMindedWDP.verifier` rejects `[true, true]` and accepts `[true, false]`).
* **Duplicate-item bundle witness**: `([3, 3], 4)` and `([3], 5)` conflict (`optWelfare = 5`).
* **Graph reduction boundary witness (`noisyPathGraph`)**: a graph with duplicate declared vertices,
  a self-loop `(0, 0)`, directed-only edges `(0, 1), (1, 2)`, and a stray edge `(0, 99)` to an
  undeclared vertex; checks exact `optWelfare = indepNum = 2`, quadratic item bound
  `2 * m ≤ n * (n - 1)`, and `SingleMindedWDP` membership equivalence.
* **Complexity headline instantiations**: `SingleMindedWDP_npComplete` (Proposition 11.5) and
  `GapSingleMindedWDP_npHard` / `GapSingleMindedWDP_notMem_PromiseP` at `s = 1 / 2` and
  `s = 1 / 100`.
-/

public section

namespace CslibFrontierTests.GameTheory.CombinatorialAuctionHardness

open Cslib.Complexity Cslib.GameTheory.CombinatorialAuction

/-! ### 1. Repeated-bid and duplicate-item boundary witnesses -/

/-- Two identical bidders desiring the empty bundle `[]` with value `5` each are compatible and
achieve optimal welfare `10`, accepted by `SingleMindedWDP.verifier` on `[true, true]`. -/
def emptyBundleRepeatInst : SingleMindedWDPInstance :=
  ⟨[⟨[], 5⟩, ⟨[], 5⟩], 10⟩

/-- Two identical bidders desiring the nonempty bundle `[7]` with value `5` each conflict: optimal
welfare is `5`, so target `10` is rejected and `[true, true]` fails `SingleMindedWDP.verifier`. -/
def nonemptyBundleRepeatInst : SingleMindedWDPInstance :=
  ⟨[⟨[7], 5⟩, ⟨[7], 5⟩], 10⟩

example :
    SingleMindedWDP.verifier (emptyBundleRepeatInst, [true, true]) = true ∧
    emptyBundleRepeatInst ∈ SingleMindedWDP ∧
    SingleMindedWDP.verifier (nonemptyBundleRepeatInst, [true, true]) = false ∧
    SingleMindedWDP.verifier (⟨nonemptyBundleRepeatInst.bids, 5⟩, [true, false]) = true ∧
    nonemptyBundleRepeatInst ∉ SingleMindedWDP := by
  refine ⟨by decide, ?_, by decide, by decide, ?_⟩
  · rw [mem_SingleMindedWDP_iff]
    refine ⟨Finset.univ, fun i _ j _ _ => ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp [SingleMindedWDPInstance.toProfile, emptyBundleRepeatInst]
    · rw [SingleMindedWDPInstance.winnerWelfare]
      change 10 ≤ ∑ i : Fin 2, (emptyBundleRepeatInst.bids.get i).value
      rw [Fin.sum_univ_two]
      decide
  · rw [mem_SingleMindedWDP_iff]
    rintro ⟨W, hcomp, hval⟩
    have hcard : W.card ≤ 1 := by
      by_contra hgt
      obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (Nat.lt_of_not_ge hgt)
      have hdisj := hcomp hi hj hij
      have h7i : 7 ∈ (nonemptyBundleRepeatInst.toProfile i).bundle := by
        fin_cases i <;> simp [SingleMindedWDPInstance.toProfile, nonemptyBundleRepeatInst]
      have h7j : 7 ∈ (nonemptyBundleRepeatInst.toProfile j).bundle := by
        fin_cases j <;> simp [SingleMindedWDPInstance.toProfile, nonemptyBundleRepeatInst]
      exact Finset.disjoint_left.1 hdisj h7i h7j
    have hsum : nonemptyBundleRepeatInst.winnerWelfare W ≤ 5 := by
      have hle : ∀ i ∈ W, (nonemptyBundleRepeatInst.bids.get i).value ≤ 5 := fun i _ => by
        fin_cases i <;> simp [nonemptyBundleRepeatInst]
      calc
        nonemptyBundleRepeatInst.winnerWelfare W ≤ ∑ _i ∈ W, 5 := Finset.sum_le_sum hle
        _ = W.card * 5 := by simp
        _ ≤ 1 * 5 := Nat.mul_le_mul_right 5 hcard
        _ = 5 := by norm_num
    have htarget : nonemptyBundleRepeatInst.target = 10 := rfl
    omega

/-- Duplicate items inside a bundle (`[3, 3]` vs `[3]`) are treated as sets and still conflict. -/
example :
    let x : SingleMindedWDPInstance := ⟨[⟨[3, 3], 4⟩, ⟨[3], 5⟩], 6⟩
    SingleMindedWDP.verifier (x, [true, true]) = false ∧ x ∉ SingleMindedWDP := by
  intro x
  refine ⟨by decide, ?_⟩
  rw [mem_SingleMindedWDP_iff]
  rintro ⟨W, hcomp, hval⟩
  have hnot_both : ¬ ((0 : Fin 2) ∈ W ∧ (1 : Fin 2) ∈ W) := by
    rintro ⟨h0, h1⟩
    have hdisj := hcomp h0 h1 (by decide)
    have h30 : (3 : ℕ) ∈ (x.toProfile 0).bundle := by simp [SingleMindedWDPInstance.toProfile, x]
    have h31 : (3 : ℕ) ∈ (x.toProfile 1).bundle := by simp [SingleMindedWDPInstance.toProfile, x]
    exact Finset.disjoint_left.1 hdisj h30 h31
  have hle : x.winnerWelfare W ≤ 5 := by
    have hsub : W ⊆ Finset.univ := Finset.subset_univ W
    by_cases h0 : (0 : Fin 2) ∈ W <;> by_cases h1 : (1 : Fin 2) ∈ W
    · exact absurd ⟨h0, h1⟩ hnot_both
    · have hW : W = {0} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hW]; simp [SingleMindedWDPInstance.winnerWelfare, x]
    · have hW : W = {1} := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hW]; simp [SingleMindedWDPInstance.winnerWelfare, x]
    · have hW : W = ∅ := by ext i; fin_cases i <;> simp [h0, h1]
      rw [hW]; simp [SingleMindedWDPInstance.winnerWelfare]
  have htarget : x.target = 6 := rfl
  omega

/-! ### 2. Graph reduction boundary check (duplicates, self-loops, stray edges) -/

/-- Path `0 - 1 - 2` with duplicate vertex `1`, self-loop `(0, 0)`, directed-only edges, and a stray
edge `(0, 99)` to an undeclared vertex `99`: `toSingleMindedWDP` ignores self-loops, duplicates,
and undeclared endpoints, yielding `3` bidders, `2` items (`2 * 2 ≤ 3 * 2`), and
`optWelfare = indepNum = 2`. -/
def noisyPathGraph : Graph :=
  ⟨[0, 1, 1, 2], [(0, 0), (0, 1), (1, 2), (0, 99)]⟩

example :
    let inst : IndependentSetInstance := ⟨noisyPathGraph, 2⟩
    let red := IndependentSet.toSingleMindedWDP inst
    red.bids.length = 3 ∧
    red.items.card ≤ 3 ∧
    2 * red.items.card ≤ red.bids.length * (red.bids.length - 1) ∧
    red.optWelfare = noisyPathGraph.indepNum ∧
    red ∈ SingleMindedWDP := by
  intro inst red
  have hlen : red.bids.length = 3 := by
    rw [IndependentSet.length_bids_toSingleMindedWDP]
    decide
  have h2m := IndependentSet.two_mul_card_items_toSingleMindedWDP_le inst
  have hopt := IndependentSet.optWelfare_toSingleMindedWDP inst
  have hmem : inst ∈ IndependentSet := by
    rw [mem_IndependentSet_iff]
    refine ⟨{0, 2}, fun v hv => ?_, ?_, by decide⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> decide
    · intro u hu w hw huw hadj
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hu hw
      rw [Graph.toSimpleGraph_adj] at hadj
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact huw rfl
      · dsimp only [inst, noisyPathGraph] at hadj; simp at hadj
      · dsimp only [inst, noisyPathGraph] at hadj; simp at hadj
      · exact huw rfl
  have hitems_le : red.items.card ≤ 3 := by
    have h2m' := h2m
    change (IndependentSet.toSingleMindedWDP inst).bids.length = 3 at hlen
    rw [hlen] at h2m'
    exact (by omega : (IndependentSet.toSingleMindedWDP inst).items.card ≤ 3)
  refine ⟨hlen, hitems_le, h2m, hopt, (IndependentSet.toSingleMindedWDP_mem_iff inst).2 hmem⟩

/-! ### 3. Headline complexity instantiations (Propositions 11.5 & 11.6 step) -/

example : NPComplete encSingleMindedWDP SingleMindedWDP :=
  SingleMindedWDP_npComplete

example : PromiseProblem.NPHard encSingleMindedWDP (GapSingleMindedWDP (1 / 2)) :=
  GapSingleMindedWDP_npHard (by norm_num) (by norm_num)

example : PromiseProblem.NPHard encSingleMindedWDP (GapSingleMindedWDP (1 / 100)) :=
  GapSingleMindedWDP_npHard (by norm_num) (by norm_num)

example {β : Type} {enc : β ↪ List Bool} (h : P enc ≠ NP enc) :
    GapSingleMindedWDP (1 / 10) ∉ PromiseP encSingleMindedWDP :=
  GapSingleMindedWDP_notMem_PromiseP (by norm_num) (by norm_num) h

end CslibFrontierTests.GameTheory.CombinatorialAuctionHardness
