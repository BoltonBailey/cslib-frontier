/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.SearchTree.Traversal
public import CslibFrontier.DataStructure.SplayTree.Geometry.History
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Finset.Lattice.Fold

/-!
# Initial geometric history of a finite binary search tree

This module encodes any `t : BinaryTree (Fin n)` into nonpositive rows `[-maxDepth t, 0]` of a
geometric `History n`, filling column `key` from `-maxDepth t` up to `-SearchTree.depth t key`
(`SearchTree.depth t key = SearchTree.searchVisits key t - 1`). All representation and freshness
properties hold directly on raw `BinaryTree (Fin n)` without requiring a separate wrapper type.

## Main definitions

* `Cslib.DataStructure.SplayTree.Geometry.maxDepth`: maximum search depth over `Fin n` (`0` when
  `n = 0`).
* `Cslib.DataStructure.SplayTree.Geometry.commonFloor`, `topRow`, `initialHeights`, `initialStack`:
  common floor `-maxDepth t`, column top `-depth t key`, initial frontier, and filled nonpositive
  point history.

## Main results

* `Cslib.DataStructure.SplayTree.Geometry.mem_initialStack`: exact point-membership
  characterization.
* `Cslib.DataStructure.SplayTree.Geometry.heightsOf_initialStack`,
  `Cslib.DataStructure.SplayTree.Geometry.represents_initialStack`: the column maxima of
  `initialStack t` match `initialHeights t`.
* `Cslib.DataStructure.SplayTree.Geometry.initialStack_historyBelow_one`,
  `Cslib.DataStructure.SplayTree.Geometry.initialHeights_freshAt_one`: the initial stack lies
  strictly below access row `1`.
-/

public section

namespace Cslib.DataStructure.SplayTree.Geometry

open Cslib.DataStructure.SearchTree (depth)

variable {n : ℕ}

/-- Maximum `SearchTree.depth` across `Fin n` (`0` when `n = 0`). -/
@[expose] def maxDepth (t : BinaryTree (Fin n)) : ℕ :=
  Finset.univ.sup (depth t)

/-- Bottom row `-maxDepth t` shared by every column of `initialStack t`. -/
@[expose] def commonFloor (t : BinaryTree (Fin n)) : ℤ :=
  -(maxDepth t : ℤ)

/-- Top row `-depth t key` of column `key` in `initialStack t`. -/
@[expose] def topRow (t : BinaryTree (Fin n)) (key : Fin n) : ℤ :=
  -(depth t key : ℤ)

/-- Initial column height frontier encoding the depth profile of `t` on nonpositive rows. -/
@[expose] def initialHeights (t : BinaryTree (Fin n)) : HeightState n :=
  fun key => (topRow t key : Height)

/-- Complete nonpositive common-floor point stack encoding `t` in rows `[-maxDepth t, 0]`. -/
@[expose] def initialStack (t : BinaryTree (Fin n)) : History n :=
  Finset.univ.biUnion fun key =>
    (Finset.Icc (commonFloor t) (topRow t key)).image fun row => (key, row)

/-- Every key depth is bounded above by `maxDepth t`. -/
theorem depth_le_maxDepth (t : BinaryTree (Fin n)) (key : Fin n) :
    depth t key ≤ maxDepth t :=
  Finset.le_sup (Finset.mem_univ key)

/-- The common floor lies weakly below every column top. -/
theorem commonFloor_le_topRow (t : BinaryTree (Fin n)) (key : Fin n) :
    commonFloor t ≤ topRow t key :=
  Int.neg_le_neg (Int.ofNat_le.mpr (depth_le_maxDepth t key))

/-- Every column top lies on or below row `0`. -/
theorem topRow_nonpositive (t : BinaryTree (Fin n)) (key : Fin n) : topRow t key ≤ 0 :=
  Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)

/-- Exact membership characterization of `initialStack t`. -/
@[simp] theorem mem_initialStack (t : BinaryTree (Fin n)) (p : Point n) :
    p ∈ initialStack t ↔ commonFloor t ≤ p.2 ∧ p.2 ≤ topRow t p.1 := by
  simp only [initialStack, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_Icc]
  grind

/-- Rows in column `key` of `initialStack t` are precisely `[commonFloor t, topRow t key]`. -/
@[simp] theorem mem_columnRows_initialStack (t : BinaryTree (Fin n)) (key : Fin n) (row : ℤ) :
    row ∈ columnRows (initialStack t) key ↔ commonFloor t ≤ row ∧ row ≤ topRow t key := by
  simp [columnRows]

/-- The column maxima of `initialStack t` coincide with `initialHeights t`. -/
theorem heightsOf_initialStack (t : BinaryTree (Fin n)) :
    heightsOf (initialStack t) = initialHeights t := funext fun key =>
  le_antisymm
    (Finset.max_le fun _ hr =>
      WithBot.coe_le_coe.mpr ((mem_columnRows_initialStack t key _).mp hr).2)
    (Finset.le_max
      ((mem_columnRows_initialStack t key _).mpr ⟨commonFloor_le_topRow t key, le_rfl⟩))

/-- `initialHeights t` represents `initialStack t`. -/
theorem represents_initialStack (t : BinaryTree (Fin n)) :
    Represents (initialStack t) (initialHeights t) :=
  heightsOf_initialStack t ▸ represents_heightsOf (initialStack t)

/-- Every point of `initialStack t` lies strictly below the first positive access row `1`. -/
theorem initialStack_historyBelow_one (t : BinaryTree (Fin n)) :
    HistoryBelow (initialStack t) 1 := fun p hp =>
  (((mem_initialStack t p).mp hp).2.trans (topRow_nonpositive t p.1)).trans_lt Int.zero_lt_one

/-- `initialHeights t` is fresh for sweep row `1`. -/
theorem initialHeights_freshAt_one (t : BinaryTree (Fin n)) : FreshAt (initialHeights t) 1 :=
  (represents_initialStack t).freshAt (initialStack_historyBelow_one t)

end Cslib.DataStructure.SplayTree.Geometry
