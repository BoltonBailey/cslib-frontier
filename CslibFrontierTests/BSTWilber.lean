/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.DataStructure.SplayTree.BSTModel
public import CslibFrontier.DataStructure.SplayTree.WilberFirst
public import CslibFrontier.DataStructure.SplayTree.WilberSecond

/-!
# Worked Examples and Boundary Tests for the BST Model and Wilber's Lower Bounds

These kernel-checked tests (with no `native_decide`) verify:

1. **Pointer-and-rotation BST model (`BSTModel`):** concrete `BSTStep` executions (`moveLeft`,
   `moveRight`, `moveUp`, `rotateUp`), inapplicable step boundary cases returning `none`
   (moving up or rotating at the root, moving into an empty child, opening an empty tree), and
   `UntouchedPreserved` on an explicit rotation.
2. **Splay tree strategy (`splayStrategy`):** concrete `splayStrategy.execute` evaluation matching
   `splaySeq`, single-node and empty-sequence boundary cases, and exact cost comparison against
   `splaySeqTime` (`touchedCost` and `stepCost`).
3. **Wilber's First Lower Bound (`WilberFirst`):** exact evaluation of `completeBST`,
   `bitRevLeaves`, `bitRev`, and `wilberFirst` on concrete 7-node complete trees (depth `3`,
   including `bitRevLeaves 0 2 = [1, 5, 3, 7]` and 2 repetitions giving `wilberFirst = 13`),
   empty/single-key boundary cases, and concrete instantiations of `wilberFirst_le_two_mul_stepCost`
   and `bitRev_stepCost_lower_bound`.
4. **Arboral satisfaction, independent rectangles, and Wilber's Second Lower Bound
   (`WilberSecond`):** sequential access (`wilberSecond = 0`), alternating funnel access
   (`[6, 4, 7, 3, 8, 2, 9, 1, 5]` with `funnelAlter = 7`), repeated-key cutoff boundary case
   (confirming `funnelScan` stops at the previous access of `x`), and concrete instantiations of
   `arborallySatisfied_executionPoints`, `wilberSecond_le_twelve_mul_cost_sub`, and
   `wilberSecond_le_twelve_mul_stepCost`.
5. **Dynamic Optimality Conjecture:** well-typedness of `IsDynamicallyOptimal` and
   `DynamicOptimalityConjecture`.
-/

public section

namespace CslibFrontierTests.BSTWilber

open Cslib.DataStructure
open Cslib.DataStructure.SplayTree
open Cslib.DataStructure.SearchTree (elements Ordered)

/-- Balanced 3-node BST on `{1, 2, 3}` with root `2`. -/
def tree3 : BinaryTree ℕ :=
  .node 2 (.node 1 .nil .nil) (.node 3 .nil .nil)

theorem ordered_tree3 : Ordered tree3 := by
  unfold tree3; simp [Ordered, elements]

/-- Balanced 7-node BST on `{1, …, 7}` (`completeBST 0 3`). -/
def tree7 : BinaryTree ℕ := completeBST 0 3

theorem ordered_tree7 : Ordered tree7 := ordered_completeBST 0 3

-- 1. Pointer-and-rotation atomic steps and boundary cases:
-- Moving left to `1` and rotating up transforms `tree3` into root `1` with right child `2`
-- (whose right child is `3`), touching `{1, 2}` and leaving subtree `3` untouched.
-- Inapplicable moves (`moveUp` / `rotateUp` at root, `moveLeft` at leaf, `ofTree? .nil`) return
-- `none`.
example :
    Focus.ofTree? (.nil : BinaryTree ℕ) = none ∧
      (Focus.ofTree? tree3 >>= fun f => f.applyStep? .moveUp) = none ∧
      (Focus.ofTree? tree3 >>= fun f => f.applyStep? .rotateUp) = none ∧
      (Focus.ofTree? tree3 >>= fun f => f.applyStep? .moveLeft >>= fun f' =>
        f'.applyStep? .moveLeft) = none ∧
      (Focus.ofTree? tree3 >>= fun f =>
        runSteps f {f.key} [.moveLeft, .rotateUp] |>.map fun p => (p.1.toTree, p.2)) =
        some (.node 1 .nil (.node 2 .nil (.node 3 .nil .nil)), {1, 2}) ∧
      splaySteps 1 tree3 = [.moveLeft, .rotateUp] ∧
      (splayAccess ordered_tree3 (by decide : 1 ∈ elements tree3)).steps =
        splaySteps 1 tree3 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, rfl, splayAccess_steps ordered_tree3 _⟩
  decide

-- Concrete `BSTAccess` and `BSTExecution` on a single-node tree and empty access sequence.
example :
    let t1 : BinaryTree ℕ := .node 42 .nil .nil
    let ht1 : Ordered t1 := by simp [t1, Ordered, elements]
    let eEmpty : BSTExecution t1 [] := .nil t1
    let eOne := splayStrategy.execute ht1 (xs := [42]) (by simp [t1, elements])
    eEmpty.stepCost = 0 ∧
      eEmpty.touchedCost = 0 ∧
      eOne.finalTree = t1 ∧
      eOne.touchedCost = 1 ∧
      eOne.stepCost = 1 := by
  intro t1 ht1 eEmpty eOne
  have hrot : (splay 42 t1).rotations = 0 := rfl
  refine ⟨rfl, rfl, ?_, ?_, ?_⟩
  · exact (splayStrategy_finalTree ht1 (xs := [42]) (by simp [t1, elements])).trans rfl
  · have hacc := splayAccess_touchedCost ht1 (x := 42) (by simp [t1, elements])
    rw [hrot] at hacc
    simpa only [eOne, splayStrategy, OnlineBSTStrategy.execute, OnlineBSTStrategy.executeFrom,
      BSTExecution.touchedCost, add_zero] using hacc
  · have h := splayAccess_stepCost_bounds ht1 (x := 42) (by simp [t1, elements])
    rw [hrot] at h
    have heq : eOne.stepCost =
        (splayAccess ht1 (by simp [t1, elements] : 42 ∈ elements t1)).stepCost := by
      simp [eOne, splayStrategy, OnlineBSTStrategy.execute, OnlineBSTStrategy.executeFrom,
        BSTExecution.stepCost]
    omega

-- 2. Splay strategy execution agrees with `splaySeq` and obeys constant-factor cost bounds.
example :
    let xs : List ℕ := [1, 7, 3, 5, 2, 6, 4]
    have hxs : ∀ x ∈ xs, x ∈ elements tree7 := by decide
    let e := splayStrategy.execute ordered_tree7 hxs
    e.finalTree = (splaySeq xs tree7).1 ∧
      splaySeqTime xs tree7 ≤ e.touchedCost ∧
      e.touchedCost ≤ 2 * splaySeqTime xs tree7 ∧
      splaySeqTime xs tree7 ≤ e.stepCost ∧
      e.stepCost ≤ 4 * splaySeqTime xs tree7 ∧
      e.touchedCost ≤ e.stepCost ∧
      xs.length ≤ e.touchedCost := by
  intro xs hxs e
  exact ⟨splayStrategy_finalTree ordered_tree7 hxs,
    splaySeqTime_le_splayStrategy_touchedCost ordered_tree7 hxs,
    splayStrategy_touchedCost_le ordered_tree7 hxs,
    splaySeqTime_le_splayStrategy_stepCost ordered_tree7 hxs,
    splayStrategy_stepCost_le ordered_tree7 hxs,
    e.touchedCost_le_stepCost,
    e.length_le_touchedCost⟩

-- 3. Wilber's First Lower Bound (Interleave Bound) and bit-reversal witness:
-- For `completeBST 0 3` (7 nodes on `{1, …, 7}`), `bitRevLeaves 0 2 = [1, 5, 3, 7]`.
-- On 1 pass (`r = 1`), `wilberFirst tree7 [1, 5, 3, 7] = 2 * 1 * 4 - 3 = 5`.
-- On 2 passes (`r = 2`), `wilberFirst tree7 (List.replicate 2 [1, 5, 3, 7]).flatten = 13`.
example :
    bitRevLeaves 0 2 = [1, 5, 3, 7] ∧
      bitRevLeaves 0 2 = (List.range (2 ^ 2)).map (fun i => 2 * bitRev 2 i + 1) ∧
      wilberFirst tree7 [] = 0 ∧
      wilberFirst tree7 [4, 4, 4] = 0 ∧
      wilberFirst tree7 (bitRevLeaves 0 2) = 5 ∧
      wilberFirst tree7 (List.replicate 2 (bitRevLeaves 0 2)).flatten = 13 := by
  refine ⟨rfl, bitRevLeaves_eq_map_bitRev 2, rfl, ?_, ?_, ?_⟩
  · decide
  · simpa [tree7] using wilberFirst_completeBST_replicate_bitRevLeaves 0 2 1 le_rfl
  · simpa [tree7] using wilberFirst_completeBST_replicate_bitRevLeaves 0 2 2 (by omega)

-- Non-vacuity instantiation of `wilberFirst_le_two_mul_stepCost` and `bitRev_stepCost_lower_bound`.
example :
    let xs := (List.replicate 2 (bitRevLeaves 0 2)).flatten
    have hxs : ∀ x ∈ xs, x ∈ elements tree7 := by
      intro x hx
      rw [tree7]
      exact mem_bitRevLeaves_mem_elements (by simpa [xs] using hx)
    let e := splayStrategy.execute ordered_tree7 hxs
    13 ≤ 2 * e.stepCost ∧ 13 ≤ 2 * e.touchedCost := by
  intro xs hxs e
  have h1 := bitRev_stepCost_lower_bound (d := 2) (r := 2) (by omega)
    ordered_tree7 rfl e
  have h2 := wilberFirst_le_two_mul_touchedCost ordered_tree7 ordered_tree7 rfl e
  have hw : wilberFirst tree7 xs = 13 := by
    simpa [tree7, xs] using wilberFirst_completeBST_replicate_bitRevLeaves 0 2 2 (by omega)
  exact ⟨by simpa using h1, hw ▸ h2⟩

-- 4. Wilber's Second Lower Bound (Funnel Bound), arboral satisfaction, and boundary cases:
-- - Sequential access `[1, 2, 3, 4, 5]` has `wilberSecond = 0`.
-- - Funnel sequence `[6, 4, 7, 3, 8, 2, 9, 1, 5]` produces 7 alternations at the final access `5`
--   (scanning backward: `1 (<), 9 (>), 2 (<), 8 (>), 3 (<), 7 (>), 4 (<), 6 (>)`).
-- - Repeated-key cutoff boundary: in `[1, 9, 2, 8, 5, 3, 7, 5]`, the funnel of the final `5` stops
--   at the earlier `5` (index 4), seeing only `7 (>), 3 (<)` (1 alternation, NOT 5!).
example :
    wilberSecond ([] : List ℕ) = 0 ∧
      wilberSecond [1, 2, 3, 4, 5] = 0 ∧
      funnelAlter [6, 4, 7, 3, 8, 2, 9, 1, 5] ⟨8, by decide⟩ = 7 ∧
      wilberSecond [6, 4, 7, 3, 8, 2, 9, 1, 5] = 7 ∧
      funnelAlter [1, 9, 2, 8, 5, 3, 7, 5] ⟨7, by decide⟩ = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide⟩

-- Non-vacuity instantiation of `arborallySatisfied_executionPoints`,
-- `wilberSecond_le_twelve_mul_cost_sub`, and `wilberSecond_le_twelve_mul_stepCost`.
example :
    let xs : List ℕ := [4, 2, 6, 1, 7, 3, 5]
    have hxs : ∀ x ∈ xs, x ∈ elements tree7 := by decide
    let e := splayStrategy.execute ordered_tree7 hxs
    ArborallySatisfied (executionPoints (e.toTouchedExecution ordered_tree7)) ∧
      wilberSecond xs ≤ 12 * ((e.toTouchedExecution ordered_tree7).cost - xs.length) ∧
      wilberSecond xs ≤ 12 * e.touchedCost ∧
      wilberSecond xs ≤ 12 * e.stepCost := by
  intro xs hxs e
  exact ⟨arborallySatisfied_executionPoints ordered_tree7 (e.toTouchedExecution ordered_tree7),
    wilberSecond_le_twelve_mul_cost_sub ordered_tree7 (e.toTouchedExecution ordered_tree7),
    wilberSecond_le_twelve_mul_touchedCost ordered_tree7 e,
    wilberSecond_le_twelve_mul_stepCost ordered_tree7 e⟩

-- 5. Dynamic Optimality Conjecture well-typedness check.
example : DynamicOptimalityConjecture =
    IsDynamicallyOptimal (fun _ _ => splayStrategy) := rfl

end CslibFrontierTests.BSTWilber
