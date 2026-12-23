/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.DataStructure.BTree.Comparisons.BinarySearch
import CslibFrontier.DataStructure.BTree.Comparisons.Erase
import CslibFrontier.DataStructure.BTree.Comparisons.Insert
import CslibFrontier.DataStructure.BTree.Comparisons.LookupLowerBound
import CslibFrontier.DataStructure.BTree.Comparisons.LowerBound
import CslibFrontier.DataStructure.BTree.Comparisons.Range
import CslibFrontier.DataStructure.BTree.Erase.MinMax
import CslibFrontier.DataStructure.BTree.MinMax
import CslibFrontier.DataStructure.BTree.NodeAccess.Query
import CslibFrontier.DataStructure.BTree.NodeAccess.Range
import CslibFrontier.DataStructure.BTree.OfSortedList
import CslibFrontier.DataStructure.BTree.PredSucc
import CslibFrontier.DataStructure.BTree.Range
import CslibFrontier.DataStructure.BTree.Rank
import CslibFrontier.Init

/-!
# B-tree query, update, comparison-cost, lower-bound, and node-access tests

Consolidated behavioral and boundary tests for B-tree operations, comparison costs, lower
bounds, and external-memory node access.
-/

set_option linter.privateModule false
namespace CslibFrontierTests.Merged.BTreeBinarySearch

namespace CslibFrontierTests.BTreeBinarySearch

open Cslib (FreeM)
open Cslib.DataStructure
open Cslib.DataStructure.BTree
open Cslib.Query (LEQuery)

/-- A root with five keys, the most a node of minimum degree `3` holds. -/
def wide : BTree ℕ String :=
  .node .leaf [(1, "a", .leaf), (3, "b", .leaf), (5, "c", .leaf), (7, "d", .leaf),
    (9, "e", .leaf)]

/-- A tree of height two and minimum degree `2`. -/
def twoLevel : BTree ℕ String :=
  .node (.node .leaf [(1, "a", .leaf), (2, "b", .leaf)])
    [(3, "c", .node .leaf [(4, "d", .leaf), (5, "e", .leaf)]),
     (6, "f", .node .leaf [(7, "g", .leaf), (8, "h", .leaf), (9, "i", .leaf)])]

private theorem wide_isWF : IsWF 3 wide := isWF_iff.1 (by decide)

private theorem twoLevel_isWF : IsWF 2 twoLevel := isWF_iff.1 (by decide)

/-- An oracle that answers every comparison with `false`. -/
def falseOracle : {ι : Type} → LEQuery ℕ ι → ι :=
  LEQuery.oracleOf fun _ _ => false

/-! Binary search finds the last key of the wide node in three probes and one equality test,
where the linear scan needs five probes and the test. Four is the bound
`⌈log₂ (2 * 3)⌉ + 1` of `countQueries_lookupBinQ_le` at height one, so the bound is attained. -/

example : (lookupBinQ 9 wide).eval orderOracle = some "e" := by
  simp [wide, lookupBinQ_def, lookupBinM_node, lookupBinM_leaf, slotBinM_cons]

example : (lookupBinQ 9 wide).countQueries orderOracle = 4 := by
  simp [wide, lookupBinQ_def, lookupBinM_node, lookupBinM_leaf, slotBinM_cons]

example : (lookupQ 9 wide).countQueries orderOracle = 6 := by
  simp [wide, lookupQ_def, lookupM.eq_def]

example : (lookupBinQ 9 wide).countQueries orderOracle ≤ (Nat.clog 2 (2 * 3) + 1) * wide.height :=
  countQueries_lookupBinQ_le orderOracle wide_isWF 9

example : (Nat.clog 2 (2 * 3) + 1) * wide.height = 4 := by
  simp [wide, Nat.clog_of_two_le]

/-! An absent key, and an oracle unrelated to the order: the count stays within the bound. -/

example : (lookupBinQ 4 wide).eval orderOracle = none := by
  simp [wide, lookupBinQ_def, lookupBinM_node, lookupBinM_leaf, slotBinM_cons]

example : (lookupBinQ 4 wide).countQueries falseOracle = 2 := by
  simp [wide, falseOracle, lookupBinQ_def, lookupBinM_node, lookupBinM_leaf, slotBinM_cons]

/-! Two levels: lookup and rank descend into the child selected by the search. -/

example : (lookupBinQ 8 twoLevel).eval orderOracle = some "h" := by
  simp [twoLevel, lookupBinQ_def, lookupBinM_node, lookupBinM_leaf, slotBinM_cons]

example : (rankBinQ 8 twoLevel).eval orderOracle = 7 := by
  simp [twoLevel, rankBinQ_def, rankBinM_node, rankBinM_leaf, slotBinM_cons, size_node]

example : (rankBinQ 8 twoLevel).countQueries orderOracle = 3 := by
  simp [twoLevel, rankBinQ_def, rankBinM_node, rankBinM_leaf, slotBinM_cons]

example : rankBin 8 twoLevel = rank 8 twoLevel := rankBin_eq_rank twoLevel_isWF.sorted 8

example : lookupBin 8 twoLevel = lookup 8 twoLevel := lookupBin_eq_lookup twoLevel_isWF.sorted 8

/-! Sortedness is needed for agreement with linear search: on the keys `5, 1, 3` the linear scan
stops at `5`, the first key not below `2`, while binary search probes `1` and moves right. -/

example : slot 2 [(5, "a", (.leaf : BTree ℕ String)), (1, "b", .leaf), (3, "c", .leaf)] = 0 := by
  simp

example :
    slotBin 2 [(5, "a", (.leaf : BTree ℕ String)), (1, "b", .leaf), (3, "c", .leaf)] = 2 := by
  simp [slotBin_def, slotBinM_cons]

/-! Bounds in the number of entries. `twoLevel` has nine entries and minimum degree `2`, so the
bound for lookup is `(⌈log₂ 4⌉ + 1) * (log₂ 5 + 1) = 9` and the bound for rank is `6`. -/

example : (lookupBinQ 8 twoLevel).countQueries orderOracle ≤
    (Nat.clog 2 (2 * 2) + 1) * (Nat.log 2 ((twoLevel.size + 1) / 2) + 1) :=
  countQueries_lookupBinQ_le_log orderOracle twoLevel_isWF 8

example : (Nat.clog 2 (2 * 2) + 1) * (Nat.log 2 ((twoLevel.size + 1) / 2) + 1) = 9 := by
  decide

example : Nat.clog 2 (2 * 2) * (Nat.log 2 ((twoLevel.size + 1) / 2) + 1) = 6 := by
  decide

example : (rankBinQ 8 twoLevel).countQueries falseOracle ≤ 6 :=
  (countQueries_rankBinQ_le_log falseOracle twoLevel_isWF 8).trans (by decide)

/-! A bulk-loaded tree: the bounds are in the length of the list and need no sortedness. The
list below is in descending key order, so the tree built from it is not well-formed, and the
bounds at five entries and minimum degree `2` are `(2 + 1) * (log₂ 3 + 1) = 6` and `4`. -/

/-- Five entries in descending key order. -/
def descending : List (ℕ × String) := [(5, "e"), (4, "d"), (3, "c"), (2, "b"), (1, "a")]

example : ¬ descending.IsSortedAssoc := by decide

example (k : ℕ) : (lookupBinQ k (ofSortedList 2 descending)).countQueries orderOracle ≤ 6 :=
  countQueries_lookupBinQ_ofSortedList_le orderOracle (by decide) descending k

example (k : ℕ) : (rankBinQ k (ofSortedList 2 descending)).countQueries falseOracle ≤ 4 :=
  countQueries_rankBinQ_ofSortedList_le falseOracle (by decide) descending k

end CslibFrontierTests.BTreeBinarySearch

end CslibFrontierTests.Merged.BTreeBinarySearch

namespace CslibFrontierTests.Merged.BTreeComparisons

namespace CslibFrontierTests.BTreeComparisons

open Cslib (FreeM)
open Cslib.DataStructure
open Cslib.DataStructure.BTree
open Cslib.Query (LEQuery UpperBound)

private def exampleTree : BTree ℕ String :=
  BTree.node (BTree.node BTree.leaf [(1, "a", BTree.leaf), (2, "b", BTree.leaf)])
    [(3, "c", BTree.node BTree.leaf [(4, "d", BTree.leaf), (5, "e", BTree.leaf)]),
     (6, "f", BTree.node BTree.leaf [(7, "g", BTree.leaf), (8, "h", BTree.leaf)])]

example :
    (lookupQ 4 (BTree.node (BTree.node BTree.leaf [(1, 1, BTree.leaf)])
      [(2, 2, BTree.node BTree.leaf [(3, 3, BTree.leaf)])] : BTree ℕ ℕ)).countQueries
        orderOracle = 2 := by
  simp [lookupQ_def, lookupM.eq_def]

example : (rangeQ 2 7 exampleTree).countQueries orderOracle = 16 := by
  simp [exampleTree, rangeQ_def, rangeM_node, rangeM_leaf, rangeRestM_cons, rangeRestM_nil]

example : (rangeQ 9 10 exampleTree).countQueries orderOracle = 8 := by
  simp [exampleTree, rangeQ_def, rangeM_node, rangeM_leaf, rangeRestM_cons, rangeRestM_nil]

example : (insertQ (t := 2) 4 "new" exampleTree).countQueries orderOracle = 5 := by
  simp [exampleTree, insertQ_def, insertM, insertOrSplitM, insertRestM]

def falseOracle : {ι : Type} → LEQuery ℕ ι → ι :=
  LEQuery.oracleOf fun _ _ => false

example :
    (lookupQ 4 (BTree.node (BTree.node BTree.leaf [(1, 1, BTree.leaf)])
      [(2, 2, BTree.node BTree.leaf [(3, 3, BTree.leaf)])] : BTree ℕ ℕ)).countQueries
        falseOracle = 2 := by
  simp [lookupQ_def, lookupM.eq_def, falseOracle]

example : (insertQ (t := 2) 4 "new" exampleTree).eval orderOracle =
    insert (t := 2) 4 "new" exampleTree := by
  exact eval_insertQ

def exampleTreeFull : BTree ℕ String :=
  BTree.node (BTree.node BTree.leaf [(1, "a", BTree.leaf), (2, "b", BTree.leaf)])
    [(3, "c", BTree.node BTree.leaf [(4, "d", BTree.leaf), (5, "e", BTree.leaf)]),
     (6, "f", BTree.node BTree.leaf [(7, "g", BTree.leaf),
       (8, "h", BTree.leaf), (9, "i", BTree.leaf)])]

example : (insertQ (t := 2) 10 "j" exampleTreeFull).countQueries orderOracle = 5 := by
  simp [exampleTreeFull, insertQ_def, insertM, insertOrSplitM, insertRestM]

example : (insertQ (t := 2) 10 "j" exampleTreeFull).countQueries falseOracle = 5 := by
  simp [exampleTreeFull, falseOracle, insertQ_def, insertM, insertOrSplitM, insertRestM]

/-! ### Erasure -/

private def trueOracle : {ι : Type} → LEQuery ℕ ι → ι :=
  LEQuery.oracleOf fun _ _ => true

/-- Under the order's oracle the counted erasure returns the tree without the key. -/
example :
    ((eraseQ 2 4 exampleTree).eval orderOracle).toList =
      [(1, "a"), (2, "b"), (3, "c"), (5, "e"), (6, "f"), (7, "g"), (8, "h")] := by
  rw [eval_eraseQ]
  decide

/-- Under the order's oracle the counted extremal removals return the least and greatest
entries. -/
example :
    ((eraseMinQ 2 exampleTree).eval orderOracle).map (·.1) = some (1, "a") ∧
      ((eraseMaxQ 2 exampleTree).eval orderOracle).map (·.1) = some (8, "h") := by
  rw [eval_eraseMinQ, eval_eraseMaxQ, eraseMin?_eq, eraseMax?_eq]
  decide

/-- Three comparisons at the root (`4 ≤ 3` fails, `4 ≤ 6` holds, `6 ≤ 4` fails) and two in the
child holding the key. -/
example : (eraseQ 2 4 exampleTree).countQueries orderOracle = 5 := by
  simp [exampleTree, eraseQ_def, eraseM_def, eraseSubtreeM_node, eraseRestM_cons,
    popMinM_node, rebalanceRightM_def, rebalanceLastM_def, underflows]

/-- An interior key costs the two comparisons that find it: fetching its successor asks
nothing. -/
example : (eraseQ 2 3 exampleTree).countQueries orderOracle = 2 := by
  simp [exampleTree, eraseQ_def, eraseM_def, eraseSubtreeM_node, eraseRestM_cons,
    popMinM_node, rebalanceRightM_def, rebalanceLastM_def, underflows]

/-- When every answer is `false`, erasure scans both root keys and both keys of the last child. -/
example : (eraseQ 2 4 exampleTree).countQueries falseOracle = 4 := by
  simp [exampleTree, falseOracle, eraseQ_def, eraseM_def, eraseSubtreeM_node, eraseRestM_cons,
    popMinM_node, rebalanceRightM_def, rebalanceLastM_def, underflows]

/-- When every answer is `true`, erasure takes the first root key for the key sought. -/
example : (eraseQ 2 4 exampleTree).countQueries trueOracle = 2 := by
  simp [exampleTree, trueOracle, eraseQ_def, eraseM_def, eraseSubtreeM_node, eraseRestM_cons,
    popMinM_node, rebalanceRightM_def, rebalanceLastM_def, underflows]

example : (eraseQ 2 4 (.leaf : BTree ℕ String)).countQueries falseOracle = 0 := by simp

/-- An absent key: two comparisons at the root and two in the first child, where the search ends
in an empty subtree. -/
example : (eraseQ 2 0 exampleTree).countQueries orderOracle = 4 := by
  simp [exampleTree, eraseQ_def, eraseM_def, eraseSubtreeM_node, eraseRestM_cons, popMinM_node,
    rebalanceRightM_def, rebalanceLastM_def, underflows]

/-- A repair and a root collapse ask nothing: erasing `1` leaves its child empty, the child merges
with its sibling and the root collapses, for the two comparisons at each of the two nodes
scanned. -/
example :
    (eraseQ 2 1 (BTree.node (.node .leaf [(1, (), .leaf)])
      [(2, (), .node .leaf [(3, (), .leaf)])] : BTree ℕ Unit)).countQueries orderOracle = 4 := by
  simp [eraseQ_def, eraseM_def, eraseSubtreeM_node, eraseRestM_cons, popMinM_node,
    rebalanceRightM_def, rebalanceLastM_def, underflows]

/-- The bound is attained: erasing the last key of a full node at `t = 2` makes
`2 * t * height = 4` comparisons. -/
example :
    (eraseQ 2 3 (BTree.node .leaf [(1, (), .leaf), (2, (), .leaf), (3, (), .leaf)] :
      BTree ℕ Unit)).countQueries orderOracle = 4 := by
  simp [eraseQ_def, eraseM_def, eraseSubtreeM_node, eraseRestM_cons, rebalanceRightM_def,
    rebalanceLastM_def, underflows]

/-- The bound `2 * t * height` at `t = 2` and height `2`, under every oracle. -/
example (oracle : {ι : Type} → LEQuery ℕ ι → ι) :
    (eraseQ 2 4 exampleTree).countQueries oracle ≤ 8 :=
  countQueries_eraseQ_le oracle (tr := exampleTree) (by decide)

/-- The least key is `1`: two comparisons at the root and two in the first child. -/
example : (eraseMinQ 2 exampleTree).countQueries orderOracle = 4 := by
  simp [exampleTree, eraseMinQ_def, eraseMinM_def, minM, eraseM_def, eraseSubtreeM_node,
    eraseRestM_cons, popMinM_node, rebalanceRightM_def, rebalanceLastM_def, underflows]

/-- The greatest key is `8`: two comparisons at the root and three in the last child. -/
example : (eraseMaxQ 2 exampleTree).countQueries orderOracle = 5 := by
  simp [exampleTree, eraseMaxQ_def, eraseMaxM_def, maxM_node_cons_cons, maxM_node_singleton,
    maxM_leaf, eraseM_def, eraseSubtreeM_node, eraseRestM_cons, popMinM_node, rebalanceRightM_def,
    rebalanceLastM_def, underflows]

/-- Finding the least entry asks nothing, so an oracle that is not an order sees only the scan of
the erasure. -/
example : (eraseMinQ 2 exampleTree).countQueries falseOracle = 4 := by
  simp [exampleTree, falseOracle, eraseMinQ_def, eraseMinM_def, minM, eraseM_def,
    eraseSubtreeM_node, eraseRestM_cons, popMinM_node, rebalanceRightM_def,
    rebalanceLastM_def, underflows]

/-! The node-visit bounds of erasure times the per-node comparison bound, `2 * t * (2 * height)`
for `erase` and `2 * t * (3 * height)` for the extremal removals, follow from the bounds proved
here. -/

example {α β : Type} [LinearOrder α] {t : ℕ} :
    UpperBound (fun p : WFInput α β t => eraseQ t p.val.2 p.val.1)
      (fun p => p.val.1.height) (fun h => 2 * t * (2 * h)) :=
  fun oracle n x hx =>
    (eraseQ_upperBound oracle n x hx).trans (Nat.mul_le_mul_left _ (by omega))

example {α β : Type} [LinearOrder α] {t : ℕ} :
    UpperBound (fun p : {tr : BTree α β // IsWF t tr} => eraseMinQ t p.val)
      (fun p => p.val.height) (fun h => 2 * t * (3 * h)) :=
  fun oracle n x hx =>
    (eraseMinQ_upperBound oracle n x hx).trans (Nat.mul_le_mul_left _ (by omega))

example {α β : Type} [LinearOrder α] {t : ℕ} :
    UpperBound (fun p : {tr : BTree α β // IsWF t tr} => eraseMaxQ t p.val)
      (fun p => p.val.height) (fun h => 2 * t * (3 * h)) :=
  fun oracle n x hx =>
    (eraseMaxQ_upperBound oracle n x hx).trans (Nat.mul_le_mul_left _ (by omega))

end CslibFrontierTests.BTreeComparisons

end CslibFrontierTests.Merged.BTreeComparisons

namespace CslibFrontierTests.Merged.BTreeErase

namespace CslibFrontierTests.BTreeErase

open Cslib.DataStructure Cslib.DataStructure.BTree

/-! ### Erasure -/

/-- A root collapse at `t = 2`: erasing the only root key merges its two children. -/
example :
    (erase 2 2 (BTree.node (α := ℕ) (β := Unit)
      (.node .leaf [(1, (), .leaf)]) [(2, (), .node .leaf [(3, (), .leaf)])])).height = 1 := by
  decide

/-- After the collapse the tree is well-formed and holds the remaining keys. -/
example :
    let tr := erase 2 2 (BTree.node (α := ℕ) (β := Unit)
      (.node .leaf [(1, (), .leaf)]) [(2, (), .node .leaf [(3, (), .leaf)])])
    tr.toList = [(1, ()), (3, ())] ∧ IsWF 2 tr := by decide

/-- An interior key is replaced by its successor, and the child it came from, now empty, borrows
from its full sibling by merging and re-splitting: the height and the root key count stay. -/
example :
    let tr := erase 2 2 (BTree.node (α := ℕ) (β := String)
      (.node .leaf [(1, "a", .leaf)])
      [(2, "b", .node .leaf [(3, "c", .leaf)]), (4, "d", .node .leaf [(5, "e", .leaf),
        (6, "f", .leaf), (7, "g", .leaf)])])
    tr.height = 2 ∧ tr.rootKeys = 2 ∧
      tr.toList = [(1, "a"), (3, "c"), (4, "d"), (5, "e"), (6, "f"), (7, "g")] ∧ IsWF 2 tr := by
  decide

/-- Erasing the only key of a middle child merges it with its right sibling. -/
example :
    let tr := erase 2 3 (BTree.node (α := ℕ) (β := Unit)
      (.node .leaf [(1, (), .leaf)]) [(2, (), .node .leaf [(3, (), .leaf)]),
        (4, (), .node .leaf [(5, (), .leaf)])])
    tr.rootKeys = 1 ∧ tr.toList = [(1, ()), (2, ()), (4, ()), (5, ())] ∧ IsWF 2 tr := by
  decide

/-- Erasing the only key of the last child merges it into its left sibling. -/
example :
    let tr := erase 2 5 (BTree.node (α := ℕ) (β := Unit)
      (.node .leaf [(1, (), .leaf)]) [(2, (), .node .leaf [(3, (), .leaf)]),
        (4, (), .node .leaf [(5, (), .leaf)])])
    tr.rootKeys = 1 ∧ tr.children.map (·.toList) = [[(1, ())], [(3, ()), (4, ())]] ∧
      IsWF 2 tr := by
  decide

/-- An absent key leaves the entries in place. -/
example :
    (erase 2 7 (BTree.node (α := ℕ) (β := Unit) .leaf [(1, (), .leaf), (3, (), .leaf)])).toList =
      [(1, ()), (3, ())] := by decide

/-- At `t = 3` a three-key leaf-level child is erased from without repair. -/
example :
    let tr := erase 3 1 (BTree.node (α := ℕ) (β := Unit)
      (.node .leaf [(0, (), .leaf), (1, (), .leaf), (2, (), .leaf)])
      [(5, (), .node .leaf [(6, (), .leaf), (7, (), .leaf)])])
    tr.toList = [(0, ()), (2, ()), (5, ()), (6, ()), (7, ())] ∧ IsWF 3 tr := by decide

/-! ### Erasing the minimum and maximum -/

/-- `eraseMin?` returns the least entry and the rest. -/
example :
    ((eraseMin? 2 (BTree.node (α := ℕ) (β := String) .leaf
      [(1, "a", .leaf), (3, "c", .leaf)])).map fun p => (p.1, p.2.toList)) =
      some ((1, "a"), [(3, "c")]) := by decide

/-- Erasing the greatest key along the rightmost branch reduces with `decide` and preserves
well-formedness. -/
example :
    let tr := BTree.node (.node .leaf [(1, "a", .leaf)])
      [(2, "b", .node .leaf [(3, "c", .leaf)]), (4, "d", .node .leaf [(5, "e", .leaf)])]
    let tr' := erase 2 5 tr
    tr'.toList = [(1, "a"), (2, "b"), (3, "c"), (4, "d")] ∧ IsWF 2 tr' := by decide

/-- `eraseMax?` returns the greatest entry and erases it along the rightmost path. -/
example :
    let tr := BTree.node (.node .leaf [(1, "a", .leaf)])
      [(2, "b", .node .leaf [(3, "c", .leaf)]), (4, "d", .node .leaf [(5, "e", .leaf)])]
    ((eraseMax? 2 tr).map fun p => (p.1, p.2.toList)) =
      some ((5, "e"), [(1, "a"), (2, "b"), (3, "c"), (4, "d")]) := by
  dsimp only
  rw [eraseMax?_eq]
  decide

example {m n : Type → Type} [Monad m] [Monad n] {f : {γ : Type} → m γ → n γ}
    (hf : Cslib.IsMonadHom m n f) (le : ℕ → ℕ → m Bool) (visit : m Unit) :
    f (eraseRestM 2 le visit 5 .leaf (fun _ => pure .leaf) [(1, (), .leaf)]) =
      eraseRestM 2 (fun a b => f (le a b)) (f visit) 5 .leaf
        (fun _ => f (pure .leaf)) [(1, (), .leaf)] :=
  hf.map_eraseRestM 2 le visit 5 .leaf _ [(1, (), .leaf)]

end CslibFrontierTests.BTreeErase

end CslibFrontierTests.Merged.BTreeErase

namespace CslibFrontierTests.Merged.BTreeInsert

namespace CslibFrontierTests.BTreeInsert

open Cslib.DataStructure Cslib.DataStructure.BTree

/-! ### Insertion -/

/-- A root split at `t = 2`: a fourth key into a full root raises the height. -/
example :
    (insert 2 4 () (BTree.node (α := ℕ) (β := Unit) .leaf
      [(1, (), .leaf), (2, (), .leaf), (3, (), .leaf)])).height = 2 := by decide

/-- The split root keeps its first two keys on the left and promotes the third. -/
example :
    (insert 2 4 () (BTree.node (α := ℕ) (β := Unit) .leaf
      [(1, (), .leaf), (2, (), .leaf), (3, (), .leaf)])).children.map (·.toList) =
    [[(1, ()), (2, ())], [(4, ())]] := by decide

/-- The tree after the root split is well-formed. -/
example :
    IsWF 2 (insert 2 4 () (BTree.node (α := ℕ) (β := Unit) .leaf
      [(1, (), .leaf), (2, (), .leaf), (3, (), .leaf)])) := by decide

/-- Below the root, a full child splits and the root absorbs its median without growing. -/
example :
    let tr := insert 2 0 "z" (BTree.node (α := ℕ) (β := String)
      (.node .leaf [(1, "a", .leaf), (2, "b", .leaf), (3, "c", .leaf)]) [(5, "e", .node .leaf
        [(6, "f", .leaf)])])
    tr.height = 2 ∧ tr.rootKeys = 2 ∧
      tr.toList = [(0, "z"), (1, "a"), (2, "b"), (3, "c"), (5, "e"), (6, "f")] ∧ IsWF 2 tr := by
  decide

/-- An existing key is replaced in place: no split, no growth. -/
example :
    let tr := insert 2 2 "B" (BTree.node (α := ℕ) (β := String) .leaf
      [(1, "a", .leaf), (2, "b", .leaf), (3, "c", .leaf)])
    tr.height = 1 ∧ tr.toList = [(1, "a"), (2, "B"), (3, "c")] := by decide

/-- At `t = 3` the same root has room for a fourth key. -/
example :
    (insert 3 4 () (BTree.node (α := ℕ) (β := Unit) .leaf
      [(1, (), .leaf), (2, (), .leaf), (3, (), .leaf)])).height = 1 := by decide

/-- Insertion into the empty tree grows a one-key root. -/
example : (insert 2 1 "a" (.leaf : BTree ℕ String)).toList = [(1, "a")] := by decide

/-! ### Bulk loading -/

/-- The empty list builds the empty tree. -/
example : ofSortedList 2 ([] : List (ℕ × Unit)) = .leaf := rfl

/-- `2 * t - 1 = 3` entries: a single root. -/
example : ofSortedList 2 [(1, ()), (2, ()), (3, ())] =
    .node .leaf [(1, (), .leaf), (2, (), .leaf), (3, (), .leaf)] := rfl

/-- Four entries: the look ahead cuts a first group of `t - 1 = 1`. -/
example : ofSortedList 2 [(1, ()), (2, ()), (3, ()), (4, ())] =
    .node (.node .leaf [(1, (), .leaf)])
      [(2, (), .node .leaf [(3, (), .leaf), (4, (), .leaf)])] := rfl

/-- Seven entries: two groups of three, and the key `4` moves up. -/
example : ofSortedList 2 ((List.range' 1 7).map (·, ())) =
    .node (.node .leaf [(1, (), .leaf), (2, (), .leaf), (3, (), .leaf)])
      [(4, (), .node .leaf [(5, (), .leaf), (6, (), .leaf), (7, (), .leaf)])] := rfl

/-- At `t = 3`, six entries: a first group of `t - 1 = 2`. -/
example : ofSortedList 3 ((List.range' 1 6).map (·, ())) =
    .node (.node .leaf [(1, (), .leaf), (2, (), .leaf)])
      [(3, (), .node .leaf [(4, (), .leaf), (5, (), .leaf), (6, (), .leaf)])] := rfl

/-- Below `2` the loader uses minimum degree `2`. -/
example : ofSortedList 0 ((List.range' 1 7).map (·, ())) =
    ofSortedList 2 ((List.range' 1 7).map (·, ())) := rfl

/-- An unsorted list keeps its order. -/
example : (ofSortedList 2 [(3, ()), (1, ()), (2, ()), (5, ()), (4, ())]).toList =
    [(3, ()), (1, ()), (2, ()), (5, ()), (4, ())] := by decide

/-- The empty tree is well-formed. -/
example : isWF 2 (ofSortedList 2 ([] : List (ℕ × Unit))) = true := by decide

/-- Four entries at `t = 2`: a well-formed tree of two levels. -/
example : isWF 2 (ofSortedList 2 [(1, ()), (2, ()), (3, ()), (4, ())]) = true := by decide

/-- Twenty entries at `t = 2`: three levels, well-formed. -/
example : isWF 2 (ofSortedList 2 ((List.range' 1 20).map (·, ()))) = true := by decide

example : (ofSortedList 2 ((List.range' 1 20).map (·, ()))).height = 3 := by decide

/-- Twenty entries at `t = 3`: well-formed. -/
example : isWF 3 (ofSortedList 3 ((List.range' 1 20).map (·, ()))) = true := by decide

/-! ### A client: building a map by repeated insertion -/

/-- Insert the entries of a list into a tree, left to right. -/
def insertAll (t : ℕ) (tr : BTree ℕ String) (l : List (ℕ × String)) : BTree ℕ String :=
  l.foldl (fun tr (k, v) => insert t k v tr) tr

/-- Repeated insertion keeps a tree well-formed. -/
theorem isWF_insertAll {t : ℕ} {tr : BTree ℕ String} (h : IsWF t tr) (l : List (ℕ × String)) :
    IsWF t (insertAll t tr l) := by
  induction l generalizing tr with
  | nil => exact h
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    exact ih (h.insert k v)

/-- Repeated insertion acts on the entries as repeated insert-or-replace in the model. -/
theorem toList_insertAll {t : ℕ} {tr : BTree ℕ String} (h : IsWF t tr) (l : List (ℕ × String)) :
    (insertAll t tr l).toList =
      l.foldl (fun acc (k, v) => Cslib.SortedAssoc.insert k v acc) tr.toList := by
  induction l generalizing tr with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨k, v⟩ := p
    simp only [insertAll, List.foldl_cons] at ih ⊢
    rw [ih (h.insert k v), toList_insert h]

/-- Unsorted input with a repeated key: the result is sorted, the later value wins, and the tree
is a well-formed two-level 2-3-4 tree. -/
example :
    let tr := insertAll 2 .leaf [(5, "e"), (1, "a"), (3, "c"), (2, "b"), (4, "d"), (3, "C")]
    tr.toList = [(1, "a"), (2, "b"), (3, "C"), (4, "d"), (5, "e")] ∧ tr.height = 2 ∧
      IsWF 2 tr := by
  decide

end CslibFrontierTests.BTreeInsert

end CslibFrontierTests.Merged.BTreeInsert

namespace CslibFrontierTests.Merged.BTreeLookupLowerBound

namespace CslibFrontierTests.BTreeLookupLowerBound

open Cslib (FreeM)
open Cslib.DataStructure
open Cslib.DataStructure.BTree
open Cslib.Query (LEQuery LowerBound)

/-- Both B-tree lookup programs satisfy `IsLookup` on `(ℕ, ℕ)`. -/
example : IsLookup (lookupQ (α := ℕ) (β := ℕ)) := lookupQ_isLookup

example : IsLookup (lookupBinQ (α := ℕ) (β := ℕ)) := lookupBinQ_isLookup

/-- A well-formed two-level tree with keys `1, 2, 4, 6, 8`. -/
def sampleTree : BTree ℕ String :=
  .node (.node .leaf [(1, "a", .leaf), (2, "b", .leaf)])
    [(4, "c", .node .leaf [(6, "d", .leaf), (8, "e", .leaf)])]

-- Key oracle with ties: under `· / 2` the keys 4 and 5 tie, so lookup of 5 returns the value at 4.
example : (lookupQ 5 sampleTree).eval (LEQuery.keyOracle (· / 2)) = some "c" := by
  simp [sampleTree, lookupQ_def, lookupM.eq_def, LEQuery.keyOracle]

example : (lookupBinQ 5 sampleTree).eval (LEQuery.keyOracle (· / 2)) = some "c" := by
  rw [lookupBinQ_isLookup.correct (· / 2) 5 sampleTree (by decide)]
  decide

-- Order oracle: it has no ties, so the same lookup finds nothing.
example : (lookupQ 5 sampleTree).eval orderOracle = none := by
  simp [sampleTree, lookupQ_def, lookupM.eq_def, orderOracle]

-- Ties are needed: without them the predicate is vacuous. A program that asks nothing ...
/-- Lookup that asks no comparison and tests keys for equality natively. -/
def nativeLookup (k : ℕ) (tree : BTree ℕ String) : FreeM (LEQuery ℕ) (Option String) :=
  pure (tree.toList.lookup k)

-- ... makes zero comparisons under every oracle ...
example (oracle : {ι : Type} → LEQuery ℕ ι → ι) (k : ℕ) (tree : BTree ℕ String) :
    (nativeLookup k tree).countQueries oracle = 0 := rfl

-- ... and is correct under every injective key function ...
example {W : Type} [LinearOrder W] (key : ℕ → W) (hkey : Function.Injective key) (k : ℕ)
    (tree : BTree ℕ String) :
    (nativeLookup k tree).eval (LEQuery.keyOracle key) =
      (tree.toList.map fun x => (key x.1, x.2)).lookup (key k) := by
  simp only [nativeLookup, FreeM.eval_pure]
  generalize tree.toList = l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a, b⟩ := x
    by_cases h : k = a
    · simp [List.lookup, h]
    · have e1 : (k == a) = false := by simpa using h
      have e2 : (key k == key a) = false := by simpa using hkey.ne h
      simp only [List.lookup, List.map_cons, e1, e2, ih]

-- ... yet it is not `IsLookup`: under `· / 2` it misses the tied key 4 when asked for 5.
example : ¬ IsLookup nativeLookup := by
  intro h
  have := h.correct (fun n : ℕ => n / 2) 5 (.node .leaf [(4, "x", .leaf)])
    (by simp [BTree.toList])
  revert this
  simp only [nativeLookup, BTree.toList, FreeM.eval_pure]
  decide

/-- `lookupQ` on an out-of-order tree (`3 > 2 > 0`, with `0` hidden to the right of `2`). -/
def outOfOrderTree : BTree ℕ String :=
  .node (.node .leaf [(3, "a", .leaf)]) [(2, "b", .node .leaf [(0, "c", .leaf)])]

-- The strict-increase premise is needed: `0` is stored but `lookupQ 0` misses it.
example : (lookupQ 0 outOfOrderTree).eval orderOracle = none ∧
    outOfOrderTree.toList.lookup 0 = some "c" := by
  refine ⟨?_, by decide⟩
  simp [outOfOrderTree, lookupQ_def, lookupM.eq_def, orderOracle]

-- Empty tree: the per-tree bound is `0` ...
example : Nat.clog 2 (2 * (.leaf : BTree ℕ String).size + 1) = 0 := by decide

-- ... and it is attained: `lookupQ` asks nothing on the empty tree, under every oracle.
example (oracle : {ι : Type} → LEQuery ℕ ι → ι) (k : ℕ) :
    (lookupQ k (.leaf : BTree ℕ String)).countQueries oracle = 0 := by
  simp [lookupQ_def, lookupM.eq_def]

-- Five entries: eleven positions for the query key, so some lookup makes four comparisons.
example : ∃ (k : ℕ) (oracle : {ι : Type} → LEQuery ℕ ι → ι),
    4 ≤ (lookupBinQ k sampleTree).countQueries oracle := by
  have hkeys : (sampleTree.toList.map Prod.fst).Nodup := by decide
  obtain ⟨k, oracle, h⟩ := lookup_lowerBound_infinite lookupBinQ_isLookup sampleTree hkeys
  exact ⟨k, oracle, (by decide : 4 ≤ Nat.clog 2 (2 * sampleTree.size + 1)).trans h⟩

/-- A set of three keys: every value is `()`. -/
def sampleSet : BTree ℕ Unit :=
  .node .leaf [(1, (), .leaf), (2, (), .leaf), (4, (), .leaf)]

-- Sets are covered: lookup has two results here, yet some lookup makes three comparisons.
example : ∃ (k : ℕ) (oracle : {ι : Type} → LEQuery ℕ ι → ι),
    3 ≤ (lookupQ k sampleSet).countQueries oracle := by
  obtain ⟨k, oracle, h⟩ := lookup_lowerBound_infinite lookupQ_isLookup sampleSet (by decide)
  exact ⟨k, oracle, (by decide : 3 ≤ Nat.clog 2 (2 * sampleSet.size + 1)).trans h⟩

/-- A map whose three values are all `"a"`. -/
def repeatedTree : BTree ℕ String :=
  .node .leaf [(1, "a", .leaf), (2, "a", .leaf), (4, "a", .leaf)]

-- Repeated values are covered too.
example : ∃ (k : ℕ) (oracle : {ι : Type} → LEQuery ℕ ι → ι),
    3 ≤ (lookupBinQ k repeatedTree).countQueries oracle := by
  obtain ⟨k, oracle, h⟩ := lookup_lowerBound_infinite lookupBinQ_isLookup repeatedTree (by decide)
  exact ⟨k, oracle, (by decide : 3 ≤ Nat.clog 2 (2 * repeatedTree.size + 1)).trans h⟩

-- Uncurried `LowerBound` for `lookupQ` without fixing a tree degree.
example : LowerBound (fun p : BTree ℕ ℕ × ℕ => lookupQ p.2 p.1) (fun p => p.1.size)
    (fun n => Nat.clog 2 (2 * n + 1)) :=
  lookupQ_isLookup.lowerBound_infinite

-- The same for sets.
example : LowerBound (fun p : BTree ℕ Unit × ℕ => lookupQ p.2 p.1) (fun p => p.1.size)
    (fun n => Nat.clog 2 (2 * n + 1)) :=
  lookupQ_isLookup.lowerBound_infinite

-- The lower bound composes with the upper bound.
example {t : ℕ} (ht : 2 ≤ t) (n : ℕ) :
    Nat.clog 2 (2 * n + 1) ≤ (Nat.clog 2 (2 * t) + 1) * (Nat.log t ((n + 1) / 2) + 1) :=
  ((lookupBinQ_isLookup (α := ℕ) (β := ℕ)).lowerBound_wfInput_infinite ht).le_upperBound
    lookupBinQ_upperBound_size n

-- The same for linear in-node search.
example {t : ℕ} (ht : 2 ≤ t) (n : ℕ) :
    Nat.clog 2 (2 * n + 1) ≤ 2 * t * (Nat.log t ((n + 1) / 2) + 1) :=
  ((lookupQ_isLookup (α := ℕ) (β := ℕ)).lowerBound_wfInput_infinite ht).le_upperBound
    lookupQ_upperBound_size n

end CslibFrontierTests.BTreeLookupLowerBound

end CslibFrontierTests.Merged.BTreeLookupLowerBound

namespace CslibFrontierTests.Merged.BTreeLowerBound

namespace CslibFrontierTests.BTreeLowerBound

open Cslib.DataStructure
open Cslib.DataStructure.BTree
open Cslib.Query (LEQuery LowerBound)

/-- Both B-tree rank programs satisfy `IsRank` on `(ℕ, String)`. -/
example : IsRank (rankQ (α := ℕ) (β := String)) := rankQ_isRank

example : IsRank (rankBinQ (α := ℕ) (β := String)) := rankBinQ_isRank

/-- Concrete evaluation through `IsRank.correct` on a well-formed two-level tree. -/
def sampleTree : BTree ℕ String :=
  .node (.node .leaf [(1, "a", .leaf), (2, "b", .leaf)])
    [(4, "c", .node .leaf [(6, "d", .leaf), (8, "e", .leaf)])]

example : (rankQ 5 sampleTree).eval orderOracle = 3 := by
  have hsorted : (sampleTree.toList.map Prod.fst).Pairwise (fun a b : ℕ => a ≤ b ∧ ¬ b ≤ a) := by
    decide
  rw [rankQ_isRank.correct 5 sampleTree orderOracle (· ≤ ·) (fun _ _ => rfl) hsorted]
  decide

example : (rankBinQ 5 sampleTree).eval orderOracle = 3 := by
  have hsorted : (sampleTree.toList.map Prod.fst).Pairwise (fun a b : ℕ => a ≤ b ∧ ¬ b ≤ a) := by
    decide
  rw [rankBinQ_isRank.correct 5 sampleTree orderOracle (· ≤ ·) (fun _ _ => rfl) hsorted]
  decide

/-- Per-tree lower bound on `sampleTree` (`size = 5`, so `⌈log₂(5 + 1)⌉ = 3` comparisons). -/
example : ∃ (k : ℕ) (oracle : {ι : Type} → LEQuery ℕ ι → ι),
    3 ≤ (rankBinQ k sampleTree).countQueries oracle := by
  have hnodup : (sampleTree.toList.map Prod.fst).Nodup := by decide
  obtain ⟨k, oracle, h⟩ := rank_lowerBound_infinite rankBinQ_isRank sampleTree hnodup
  exact ⟨k, oracle, (by decide : 3 ≤ Nat.clog 2 (sampleTree.size + 1)).trans h⟩

/-- Uncurried `LowerBound` for `rankQ` and `rankBinQ` without fixing a tree degree. -/
example : LowerBound (fun p : BTree ℕ Unit × ℕ => rankQ p.2 p.1) (fun p => p.1.size)
    (fun n => Nat.clog 2 (n + 1)) :=
  rankQ_isRank.lowerBound_infinite

example : LowerBound (fun p : BTree ℕ Unit × ℕ => rankBinQ p.2 p.1) (fun p => p.1.size)
    (fun n => Nat.clog 2 (n + 1)) :=
  rankBinQ_isRank.lowerBound_infinite

/-- Composing `IsRank.lowerBound_wfInput_infinite` with `rankBinQ_upperBound_size` via
`LowerBound.le_upperBound` directly yields the numeric comparison inequality at every `t ≥ 2`
and `n`. -/
example {t : ℕ} (ht : 2 ≤ t) (n : ℕ) :
    Nat.clog 2 (n + 1) ≤ Nat.clog 2 (2 * t) * (Nat.log t ((n + 1) / 2) + 1) :=
  ((rankBinQ_isRank (α := ℕ) (β := Unit)).lowerBound_wfInput_infinite ht).le_upperBound
    rankBinQ_upperBound_size n

/-- The same for linear in-node scan, with `rankQ_upperBound_size`. -/
example {t : ℕ} (ht : 2 ≤ t) (n : ℕ) :
    Nat.clog 2 (n + 1) ≤ 2 * t * (Nat.log t ((n + 1) / 2) + 1) :=
  ((rankQ_isRank (α := ℕ) (β := Unit)).lowerBound_wfInput_infinite ht).le_upperBound
    rankQ_upperBound_size n

/-- Without the sortedness hypothesis of `IsRank`, `rankQ` on an out-of-order B-tree misses a
smaller key placed in the right subtree (`3 > 2 > 0`, with `0` hidden to the right of `2`). -/
def outOfOrderTree : BTree ℕ Unit :=
  .node (.node .leaf [(3, (), .leaf)]) [(2, (), .node .leaf [(0, (), .leaf)])]

example : (rankQ 1 outOfOrderTree).eval orderOracle = 0 ∧
    (outOfOrderTree.toList.filter fun x => x.1 < 1).length = 1 := by
  refine ⟨?_, by decide⟩
  simp [outOfOrderTree, rankQ_def, rankM_node_cons, rankM_leaf, orderOracle]

end CslibFrontierTests.BTreeLowerBound

end CslibFrontierTests.Merged.BTreeLowerBound

namespace CslibFrontierTests.Merged.BTreeNodeAccess

namespace CslibFrontierTests.BTreeNodeAccess

open PFunctor.FreeM Cslib.DataStructure Cslib.DataStructure.BTree
open Cslib.DataStructure.BTree.NodeAccess

/-- Well-formed height-2 B-tree of minimum degree `t = 2` holding 7 entries. -/
def sampleTree : BTree ℕ String :=
  .node
    (.node .leaf [(1, "a", .leaf), (3, "b", .leaf)])
    [ (5, "c", .node .leaf [(7, "d", .leaf), (9, "e", .leaf)]),
      (11, "f", .node .leaf [(13, "g", .leaf)]) ]

theorem isWF_sampleTree : IsWF 2 sampleTree := by decide

/-- Concrete integer-handle store (`H := ℕ`) with root at handle `0` and children at `1, 2, 3`. -/
def intStore : Store ℕ String ℕ
  | 0 => ⟨some 1, [⟨5, "c", some 2⟩, ⟨11, "f", some 3⟩]⟩
  | 1 => ⟨none, [⟨1, "a", none⟩, ⟨3, "b", none⟩]⟩
  | 2 => ⟨none, [⟨7, "d", none⟩, ⟨9, "e", none⟩]⟩
  | 3 => ⟨none, [⟨13, "g", none⟩]⟩
  | _ => ⟨none, []⟩

/-- Concrete integer-handle order-statistic store (`H := ℕ`) augmenting child slots with sizes. -/
def intRankedStore : RankedStore ℕ String ℕ
  | 0 => ⟨⟨some 1, 2⟩, [⟨5, "c", ⟨some 2, 2⟩⟩, ⟨11, "f", ⟨some 3, 1⟩⟩]⟩
  | 1 => ⟨⟨none, 0⟩, [⟨1, "a", ⟨none, 0⟩⟩, ⟨3, "b", ⟨none, 0⟩⟩]⟩
  | 2 => ⟨⟨none, 0⟩, [⟨7, "d", ⟨none, 0⟩⟩, ⟨9, "e", ⟨none, 0⟩⟩]⟩
  | 3 => ⟨⟨none, 0⟩, [⟨13, "g", ⟨none, 0⟩⟩]⟩
  | _ => ⟨⟨none, 0⟩, []⟩

theorem denotesRanked_intRankedStore : DenotesRanked intRankedStore (some 0) sampleTree := by
  simp only [sampleTree, denotesRanked_some_node_iff, intRankedStore, BTree.size, BTree.toList,
    BTree.toListRest, List.nil_append, List.cons_append, List.length_cons, List.length_nil,
    denotesRankedRest_cons_cons_iff, denotesRankedRest_nil_nil, denotesRanked_none_leaf, and_self]

theorem denotes_intStore : Denotes intStore (some 0) sampleTree := by
  have heq : intStore = intRankedStore.toStore := by
    funext h
    match h with
    | 0 | 1 | 2 | 3 | _ + 4 => rfl
  rw [heq]
  exact denotesRanked_intRankedStore.toDenotes

-- Empty-leaf reference (`none`) issues `0` page reads across all 8 operations, even with
-- `fuel = 5`:
example :
    countQueries intStore (minR 5 none) = 0 ∧
      countQueries intStore (maxR 5 none) = 0 ∧
      countQueries intStore (lookupR 5 7 none) = 0 ∧
      countQueries intStore (containsR 5 7 none) = 0 ∧
      countQueries intStore (predR 5 7 none) = 0 ∧
      countQueries intStore (succR 5 7 none) = 0 ∧
      countQueries intRankedStore (rankR 5 7 none) = 0 ∧
      countQueries intStore (rangeR 5 1 10 none) = 0 := by
  decide

-- Exact evaluation and page-read counts on `intStore` / `intRankedStore` with excess `fuel = 10`:
example :
    eval intStore (lookupR 10 5 (some 0)) = some "c" ∧
      countQueries intStore (lookupR 10 5 (some 0)) = 1 ∧
      eval intStore (lookupR 10 9 (some 0)) = some "e" ∧
      countQueries intStore (lookupR 10 9 (some 0)) = 2 ∧
      eval intStore (containsR 10 8 (some 0)) = false ∧
      countQueries intStore (containsR 10 8 (some 0)) = 2 ∧
      eval intStore (minR 10 (some 0)) = some (1, "a") ∧
      countQueries intStore (minR 10 (some 0)) = 2 ∧
      eval intStore (maxR 10 (some 0)) = some (13, "g") ∧
      countQueries intStore (maxR 10 (some 0)) = 2 ∧
      eval intStore (predR 10 7 (some 0)) = some (5, "c") ∧
      countQueries intStore (predR 10 7 (some 0)) = 2 ∧
      eval intStore (succR 10 9 (some 0)) = some (11, "f") ∧
      countQueries intStore (succR 10 9 (some 0)) = 2 ∧
      eval intRankedStore (rankR 10 10 (some 0)) = 5 ∧
      countQueries intRankedStore (rankR 10 10 (some 0)) = 2 ∧
      eval intStore (rangeR 10 3 9 (some 0)) = [(3, "b"), (5, "c"), (7, "d"), (9, "e")] ∧
      countQueries intStore (rangeR 10 3 9 (some 0)) = 3 := by
  decide

/-- Cyclic adversarial store where handle `0` points back to `0` on every child slot. -/
def cyclicStore : Store ℕ String ℕ :=
  fun h => ⟨some h, [⟨10, "x", some h⟩]⟩

example :
    eval cyclicStore (lookupR 4 99 (some 0)) = none ∧
      countQueries cyclicStore (lookupR 4 99 (some 0)) = 4 := by
  decide

-- Non-vacuity witness instantiating the logarithmic theorems on `sampleTree`:
example :
    eval intStore (lookupR 2 11 (some 0)) = BTree.lookup 11 sampleTree ∧
      countQueries intStore (lookupR 2 11 (some 0)) ≤
        Nat.log 2 ((sampleTree.size + 1) / 2) + 1 ∧
      eval intRankedStore (rankR 2 11 (some 0)) = BTree.rank 11 sampleTree ∧
      countQueries intRankedStore (rankR 2 11 (some 0)) ≤
        Nat.log 2 ((sampleTree.size + 1) / 2) + 1 ∧
      eval intStore (rangeR 2 3 11 (some 0)) = BTree.range 3 11 sampleTree ∧
      countQueries intStore (rangeR 2 3 11 (some 0)) ≤
        2 * (Nat.log 2 ((sampleTree.size + 1) / 2) + 1) +
          (BTree.range 3 11 sampleTree).length := by
  have hf : sampleTree.height ≤ 2 := by decide
  exact ⟨eval_lookupR denotes_intStore hf 11,
    countQueries_lookupR_le_log isWF_sampleTree denotes_intStore hf 11,
    eval_rankR denotesRanked_intRankedStore hf 11,
    countQueries_rankR_le_log isWF_sampleTree denotesRanked_intRankedStore hf 11,
    eval_rangeR denotes_intStore hf 3 11,
    countQueries_rangeR_le_log isWF_sampleTree denotes_intStore hf 3 11⟩

end CslibFrontierTests.BTreeNodeAccess

end CslibFrontierTests.Merged.BTreeNodeAccess

namespace CslibFrontierTests.Merged.BTreeQuery

namespace CslibFrontierTests.BTreeQuery

open Cslib.DataStructure Cslib.DataStructure.BTree

/-! ### Lookup -/

/-- Sorted but not well-formed: a two-level tree whose child has no keys. Lookup still agrees
with the model, which is what `lookup_eq_of_isSortedAssoc` promises. -/
example : lookup 1 (BTree.node (α := ℕ) (β := String) (.node .leaf []) [(1, "a", .leaf)]) =
    some "a" := by simp

example : lookup 2 (BTree.node (α := ℕ) (β := String) .leaf [(1, "a", .leaf), (3, "c", .leaf)]) =
    none := by simp

example : slot 2 ([(1, "a", .leaf), (3, "c", .leaf)] : List (ℕ × String × BTree ℕ String)) = 1 := by
  decide

example : contains 3 (BTree.node (α := ℕ) (β := String) .leaf [(1, "a", .leaf), (3, "c", .leaf)]) =
    true := by simp

/-! ### Minimum and maximum -/

-- Examples exercise both descent and fallback, including nodes with no keys.
example : min? (BTree.leaf : BTree ℕ String) = none := by decide

example : max? (BTree.leaf : BTree ℕ String) = none := by simp

example : min? (BTree.node (α := ℕ) (β := String) .leaf
    [(1, "a", .leaf), (3, "c", .leaf)]) = some (1, "a") := by decide

example : max? (BTree.node (α := ℕ) (β := String) .leaf
    [(1, "a", .leaf), (3, "c", .leaf)]) = some (3, "c") := by simp

example : min? (BTree.node (α := ℕ) (β := String)
    (.node .leaf [(1, "a", .leaf)]) [(3, "c", .node .leaf [(5, "e", .leaf)])]) =
    some (1, "a") := by decide

example : max? (BTree.node (α := ℕ) (β := String)
    (.node .leaf [(1, "a", .leaf)]) [(3, "c", .node .leaf [(5, "e", .leaf)])]) =
    some (5, "e") := by simp

example : min? (BTree.node (α := ℕ) (β := String) (.node .leaf []) []) = none := by decide

example : max? (BTree.node (α := ℕ) (β := String) (.node .leaf []) []) = none := by simp

example : min? (BTree.node (α := ℕ) (β := String) (.node .leaf [])
    [(3, "c", .node .leaf [])]) = some (3, "c") := by decide

example : max? (BTree.node (α := ℕ) (β := String) (.node .leaf [])
    [(3, "c", .node .leaf [])]) = some (3, "c") := by simp

/-! ### Predecessor and successor -/

-- Examples cover strictness at present keys, gaps, boundary failure, descent and fallback.
example : pred? 2 (.leaf : BTree ℕ String) = none := by simp

example : succ? 2 (.leaf : BTree ℕ String) = none := by simp

example : pred? 3 (BTree.node (α := ℕ) (β := String) .leaf
    [(1, "a", .leaf), (3, "c", .leaf), (5, "e", .leaf)]) = some (1, "a") := by simp

example : succ? 3 (BTree.node (α := ℕ) (β := String) .leaf
    [(1, "a", .leaf), (3, "c", .leaf), (5, "e", .leaf)]) = some (5, "e") := by simp

example : pred? 4 (BTree.node (α := ℕ) (β := String) .leaf
    [(1, "a", .leaf), (3, "c", .leaf), (5, "e", .leaf)]) = some (3, "c") := by simp

example : succ? 4 (BTree.node (α := ℕ) (β := String) .leaf
    [(1, "a", .leaf), (3, "c", .leaf), (5, "e", .leaf)]) = some (5, "e") := by simp

example : pred? 1 (BTree.node (α := ℕ) (β := String) .leaf
    [(1, "a", .leaf), (3, "c", .leaf)]) = none := by simp

example : succ? 3 (BTree.node (α := ℕ) (β := String) .leaf
    [(1, "a", .leaf), (3, "c", .leaf)]) = none := by simp

example : pred? 6 (BTree.node (α := ℕ) (β := String) .leaf
    [(1, "a", .leaf), (3, "c", .leaf)]) = some (3, "c") := by simp

example : succ? 0 (BTree.node (α := ℕ) (β := String) .leaf
    [(1, "a", .leaf), (3, "c", .leaf)]) = some (1, "a") := by simp

-- At an interior key, strict queries search its left and right children respectively.
example : pred? 3 (BTree.node (α := ℕ) (β := String)
    (.node .leaf [(1, "a", .leaf)]) [(3, "c", .node .leaf [(5, "e", .leaf)])]) =
    some (1, "a") := by simp

example : succ? 3 (BTree.node (α := ℕ) (β := String)
    (.node .leaf [(1, "a", .leaf)]) [(3, "c", .node .leaf [(5, "e", .leaf)])]) =
    some (5, "e") := by simp

-- The root separator wins when the chosen child's query fails.
example : pred? 5 (BTree.node (α := ℕ) (β := String)
    (.node .leaf [(1, "a", .leaf)]) [(3, "c", .node .leaf [(5, "e", .leaf)])]) =
    some (3, "c") := by simp

example : succ? 1 (BTree.node (α := ℕ) (β := String)
    (.node .leaf [(1, "a", .leaf)]) [(3, "c", .node .leaf [(5, "e", .leaf)])]) =
    some (3, "c") := by simp

-- A deeper candidate takes priority over the root separator.
example : pred? 6 (BTree.node (α := ℕ) (β := String)
    (.node .leaf [(1, "a", .leaf)]) [(3, "c", .node .leaf [(5, "e", .leaf)])]) =
    some (5, "e") := by simp

example : succ? 0 (BTree.node (α := ℕ) (β := String)
    (.node .leaf [(1, "a", .leaf)]) [(3, "c", .node .leaf [(5, "e", .leaf)])]) =
    some (1, "a") := by simp

-- Sorted trees with zero-key nodes need no occupancy hypothesis.
example : pred? 4 (BTree.node (α := ℕ) (β := String) (.node .leaf [])
    [(3, "c", .node .leaf [])]) = some (3, "c") := by simp

example : succ? 2 (BTree.node (α := ℕ) (β := String) (.node .leaf [])
    [(3, "c", .node .leaf [])]) = some (3, "c") := by simp

example : pred? 2 (BTree.node (α := ℕ) (β := String) (.node .leaf []) []) = none := by simp

example : succ? 2 (BTree.node (α := ℕ) (β := String) (.node .leaf []) []) = none := by simp

/-! ### Range restriction -/

/-- A well-formed tree of height two at `t = 2` and `t = 3`, with eight entries. -/
def rangeExample : BTree ℕ String :=
  .node (.node .leaf [(1, "a", .leaf), (2, "b", .leaf)])
    [(3, "c", .node .leaf [(4, "d", .leaf), (5, "e", .leaf)]),
     (6, "f", .node .leaf [(7, "g", .leaf), (8, "h", .leaf)])]

example : IsWF 2 rangeExample := by decide

example : IsWF 3 rangeExample := by decide

-- The interval includes entries from all three children and both root separators.
example : range 2 7 rangeExample =
    [(2, "b"), (3, "c"), (4, "d"), (5, "e"), (6, "f"), (7, "g")] := by
  simp [rangeExample]

example : range 7 2 rangeExample = [] := by simp [rangeExample]

example : range 3 3 rangeExample = [(3, "c")] := by simp [rangeExample]

example : range 0 0 rangeExample = [] := by simp [rangeExample]

example : range 9 10 rangeExample = [] := by simp [rangeExample]

-- Zero-key nodes are permitted by the query, even though they violate root occupancy.
example : range 1 2 (.node (.node .leaf [(1, "a", .leaf)]) []) = [(1, "a")] := by simp

/-! ### Rank -/

/-- A well-formed tree of height two at `t = 2` and `t = 3`, with odd keys from `1` to `15`. -/
def rankExample : BTree ℕ String :=
  .node (.node .leaf [(1, "a", .leaf), (3, "c", .leaf)])
    [(5, "e", .node .leaf [(7, "g", .leaf), (9, "i", .leaf)]),
     (11, "k", .node .leaf [(13, "m", .leaf), (15, "o", .leaf)])]

example : IsWF 2 rankExample := by decide

example : IsWF 3 rankExample := by decide

-- Equal root separators are excluded, while all entries of earlier children are counted.
example : rank 5 rankExample = 2 := by simp [rankExample, size]

example : rank 11 rankExample = 5 := by simp [rankExample, size]

-- Search in each child, including equality at a child key and a gap between keys.
example : rank 3 rankExample = 1 := by simp [rankExample, size]

example : rank 8 rankExample = 4 := by simp [rankExample, size]

example : rank 15 rankExample = 7 := by simp [rankExample, size]

example : rank 0 rankExample = 0 := by simp [rankExample]

example : rank 16 rankExample = 8 := by simp [rankExample, size]

example : rank 2 (.leaf : BTree ℕ String) = 0 := by simp

-- Sortedness suffices even for zero-key nodes, which need not satisfy occupancy.
example : rank 2 (.node (.node .leaf [(1, "a", .leaf)]) []) = 1 := by simp

end CslibFrontierTests.BTreeQuery

end CslibFrontierTests.Merged.BTreeQuery
