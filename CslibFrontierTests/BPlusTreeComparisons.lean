/-
Copyright (c) 2026 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.DataStructure.BPlusTree.Comparisons.Query
public import CslibFrontier.DataStructure.BPlusTree.Comparisons.Range

/-!
# B+-tree comparison cost examples

Checked examples for the comparison counts of the point queries and the closed-interval query of
`Cslib.DataStructure.BPlusTree`: values and the transfer lemmas under the order's oracle; counts
on a tree where the lookup and rank bounds are attained, on a root that is a leaf, on a node
with no separators, on predecessor and successor searches that take the sibling fallback, and
under two oracles that are not orders; and the bounds applied to a well-formed tree. For the
closed-interval query: values and counts on an empty interval, on intervals disjoint from the
keys, at a separator that is not a key and on a root that is a leaf, and a tree of singleton
leaves on which the count per returned entry is attained.
-/

public section

namespace CslibFrontierTests.BPlusTreeComparisons

open Cslib
open Cslib.DataStructure Cslib.DataStructure.BPlusTree
open Cslib.Query (LEQuery UpperBound)
open Cslib.SortedAssoc (leI)

/-- Height `2` at `t = 2`, full along its rightmost path: three separators, a last leaf of three
entries. -/
def full : BPlusTree ℕ String :=
  .node (.leaf [(1, "a")])
    [(2, .leaf [(2, "b")]), (3, .leaf [(3, "c")]), (4, .leaf [(4, "d"), (5, "e"), (6, "f")])]

/-- Height `3` at `t = 2`. The key `4` is absent. -/
def twoLevels : BPlusTree ℕ String :=
  .node (.node (.leaf [(1, "a")]) [(2, .leaf [(2, "b")])])
    [(3, .node (.leaf [(3, "c")]) [(5, .leaf [(5, "e"), (6, "f")])])]

/-- The separator `2` is not a key, as after erasing `2`. -/
def gap : BPlusTree ℕ String := .node (.leaf [(1, "a")]) [(2, .leaf [(3, "c")])]

theorem isWF_full : IsWF 2 full := by decide
theorem isWF_twoLevels : IsWF 2 twoLevels := by decide
theorem isWF_gap : IsWF 2 gap := by decide

/-! ### Values under the order's oracle -/

example : (lookupQ 6 full).eval BTree.orderOracle = some "f" := by
  simp [full, lookup_leaf, SortedAssoc.lookupM, leI]

/-- A separator that is not a key does not end the search. -/
example : (lookupQ 2 gap).eval BTree.orderOracle = none := by
  simp [gap, lookup_leaf, SortedAssoc.lookupM, leI]

example : (containsQ 4 twoLevels).eval BTree.orderOracle = false := by
  simp [twoLevels, lookup_leaf, SortedAssoc.lookupM, leI]

example : (minQ full).eval BTree.orderOracle = some (1, "a") := by simp [full]

example : (maxQ full).eval BTree.orderOracle = some (6, "f") := by simp [full]

/-- The sibling fallback: the search for `3` ends in the first leaf of the second subtree. -/
example : (predQ 3 twoLevels).eval BTree.orderOracle = some (2, "b") := by
  simp [twoLevels, pred?_leaf, SortedAssoc.predM, leI]

example : (succQ 2 gap).eval BTree.orderOracle = some (3, "c") := by
  simp [gap, succ?_leaf, SortedAssoc.succM, leI]

/-- The sibling fallback of the successor: the search for `1` ends in the first leaf, which has
no key above `1`; the answer is the least entry of the next child. -/
example : (succQ 1 gap).eval BTree.orderOracle = some (3, "c") := by
  simp [gap, succ?_leaf, SortedAssoc.succM, leI]

example : (rankQ 7 full).eval BTree.orderOracle = 6 := by
  simp [full, rank_leaf, SortedAssoc.rankM, leI]

/-! ### The transfer lemmas -/

example : (lookupQ 2 gap).eval BTree.orderOracle = lookup 2 gap := eval_lookupQ 2

example : (containsQ 4 twoLevels).eval BTree.orderOracle = contains 4 twoLevels :=
  eval_containsQ 4

example (oracle : {ι : Type} → LEQuery ℕ ι → ι) : (minQ full).eval oracle = min? full :=
  eval_minQ oracle

example (oracle : {ι : Type} → LEQuery ℕ ι → ι) : (maxQ full).eval oracle = max? full :=
  eval_maxQ oracle

example : (predQ 3 twoLevels).eval BTree.orderOracle = pred? 3 twoLevels := eval_predQ 3

example : (succQ 2 gap).eval BTree.orderOracle = succ? 2 gap := eval_succQ 2

example : (rankQ 7 full).eval BTree.orderOracle = rank 7 full := eval_rankQ 7

/-! ### Comparison counts -/

/-- The constantly true oracle, which is not the oracle of an order on `ℕ`. -/
def trueOracle : {ι : Type} → LEQuery ℕ ι → ι := LEQuery.oracleOf fun _ _ => true

/-- The constantly false oracle, which is not the oracle of an order on `ℕ`. -/
def falseOracle : {ι : Type} → LEQuery ℕ ι → ι := LEQuery.oracleOf fun _ _ => false

/-- Looking up the greatest key of `full` passes three separators, scans the three entries of the
last leaf and tests the last of them for equality. -/
example : (lookupQ 6 full).countQueries BTree.orderOracle = 7 := by
  simp [full, lookupQ_def, lookupM, SortedAssoc.lookupM]

/-- The lookup bound is attained. -/
example : (lookupQ 6 full).countQueries BTree.orderOracle = (2 * 2 - 1) * full.height + 1 := by
  simp [full, lookupQ_def, lookupM, SortedAssoc.lookupM, heightRest]

example : (rankQ 7 full).countQueries BTree.orderOracle = 6 := by
  simp [full, rankQ_def, rankM, SortedAssoc.rankM]

/-- The rank bound is attained. -/
example : (rankQ 7 full).countQueries BTree.orderOracle = (2 * 2 - 1) * full.height := by
  simp [full, rankQ_def, rankM, SortedAssoc.rankM, heightRest]

example : (predQ 7 full).countQueries BTree.orderOracle = 6 := by
  simp [full, predQ_def, predM, SortedAssoc.predM]

example : (succQ 7 full).countQueries BTree.orderOracle = 6 := by
  simp [full, succQ_def, succM, SortedAssoc.succM]

example : (lookupQ 6 twoLevels).countQueries BTree.orderOracle = 5 := by
  simp [twoLevels, lookupQ_def, lookupM, SortedAssoc.lookupM]

/-- The search for `3` takes the sibling fallback, which asks nothing: the count is that of the
descent. -/
example : (predQ 3 twoLevels).countQueries BTree.orderOracle = 3 := by
  simp [twoLevels, predQ_def, predM, SortedAssoc.predM, ← maxQ_def]

/-- Likewise for the successor: one comparison at the node and one in the leaf, none in the
fallback. -/
example : (succQ 1 gap).countQueries BTree.orderOracle = 2 := by
  simp [gap, succQ_def, succM, SortedAssoc.succM, ← minQ_def]

example : (lookupQ 2 gap).countQueries BTree.orderOracle = 3 := by
  simp [gap, lookupQ_def, lookupM, SortedAssoc.lookupM]

/-- Under an oracle that is not an order the value is wrong, but the count stays within the
bound of `7`. -/
example :
    (lookupQ 6 full).eval trueOracle = some "d" ∧
      (lookupQ 6 full).countQueries trueOracle = 5 := by
  simp [full, lookupQ_def, lookupM, SortedAssoc.lookupM, trueOracle]

example :
    (lookupQ 6 full).eval falseOracle = none ∧
      (lookupQ 6 full).countQueries falseOracle = 2 := by
  simp [full, lookupQ_def, lookupM, SortedAssoc.lookupM, falseOracle]

example : (minQ full).countQueries falseOracle = 0 ∧ (maxQ full).countQueries falseOracle = 0 := by
  simp

/-- A root that is an empty leaf asks nothing. -/
example : (lookupQ 1 (.leaf [] : BPlusTree ℕ String)).countQueries trueOracle = 0 := by
  simp [lookupQ_def, lookupM, SortedAssoc.lookupM]

/-- A root that is a leaf. -/
example :
    (lookupQ 1 (.leaf [(1, "a")] : BPlusTree ℕ String)).countQueries BTree.orderOracle = 2 := by
  simp [lookupQ_def, lookupM, SortedAssoc.lookupM]

/-- A full root leaf attains the bound at height `1`, which is `2 * t` and not `0`. -/
example :
    (lookupQ 3 (.leaf [(1, "a"), (2, "b"), (3, "c")] : BPlusTree ℕ String)).countQueries
      BTree.orderOracle = 2 * 2 := by
  simp [lookupQ_def, lookupM, SortedAssoc.lookupM]

/-- A node with no separators, which is not well-formed, costs what its only child costs, under
every oracle. -/
example (oracle : {ι : Type} → LEQuery ℕ ι → ι) (k : ℕ) (c : BPlusTree ℕ String) :
    (lookupQ k (.node c [])).countQueries oracle = (lookupQ k c).countQueries oracle := by
  simp [lookupQ_def, lookupM]

/-- The bounds applied to a well-formed tree, under every oracle and for every key. -/
example (oracle : {ι : Type} → LEQuery ℕ ι → ι) (k : ℕ) :
    (lookupQ k full).countQueries oracle ≤ 7 :=
  countQueries_lookupQ_le oracle isWF_full k

example (oracle : {ι : Type} → LEQuery ℕ ι → ι) (k : ℕ) :
    (rankQ k full).countQueries oracle ≤ 6 :=
  countQueries_rankQ_le oracle isWF_full k

/-! ### Range queries -/

example : (rangeQ 2 4 twoLevels).eval BTree.orderOracle = [(2, "b"), (3, "c")] := by
  simp [twoLevels, range_node_cons, range_leaf, SortedAssoc.rangeM, SortedAssoc.takeUpToM, leI]

example : (rangeQ 2 4 twoLevels).eval BTree.orderOracle = range 2 4 twoLevels := eval_rangeQ 2 4

example : (rangeQ 2 4 twoLevels).countQueries BTree.orderOracle = 10 := by
  simp [twoLevels, rangeQ_def, rangeM, SortedAssoc.rangeM, SortedAssoc.takeUpToM]

example : (rangeQ 1 6 twoLevels).countQueries BTree.orderOracle = 15 := by
  simp [twoLevels, rangeQ_def, rangeM, SortedAssoc.rangeM, SortedAssoc.takeUpToM]

/-- An empty interval still pays for the separators the walk reaches. -/
example : (rangeQ 4 2 twoLevels).countQueries BTree.orderOracle = 2 := by
  simp [twoLevels, rangeQ_def, rangeM, SortedAssoc.rangeM, SortedAssoc.takeUpToM]

example : (rangeQ 4 2 twoLevels).eval BTree.orderOracle = [] := by
  simp [twoLevels, range_node_cons]

/-- An interval above every key. -/
example : (rangeQ 7 9 twoLevels).countQueries BTree.orderOracle = 6 := by
  simp [twoLevels, rangeQ_def, rangeM, SortedAssoc.rangeM, SortedAssoc.takeUpToM]

/-- An interval below every key. -/
example : (rangeQ 0 0 twoLevels).countQueries BTree.orderOracle = 6 := by
  simp [twoLevels, rangeQ_def, rangeM, SortedAssoc.rangeM, SortedAssoc.takeUpToM]

/-- The interval ends at a separator that is not a key: the walk goes on past the separator and
returns nothing. -/
example : (rangeQ 2 2 gap).eval BTree.orderOracle = [] := by
  simp [gap, range_node_cons, range_leaf, SortedAssoc.rangeM, SortedAssoc.takeUpToM, leI]

example : (rangeQ 2 2 gap).countQueries BTree.orderOracle = 4 := by
  simp [gap, rangeQ_def, rangeM, SortedAssoc.rangeM, SortedAssoc.takeUpToM]

/-- The interval starts below that separator and ends at it: the first child is entered, the walk
goes on into the last child, which is left with no separator, and that child returns nothing. No
returned entry pays for the separator. -/
example : (rangeQ 1 2 gap).eval BTree.orderOracle = [(1, "a")] := by
  simp [gap, range_node_cons, range_leaf, SortedAssoc.rangeM, SortedAssoc.takeUpToM, leI]

/-- The same count through the node equations: two for the separator, two in the first child, and
two in the child the walk goes on into. -/
example : (rangeQ 1 2 gap).countQueries BTree.orderOracle = 6 := by
  rw [gap, countQueries_rangeQ_node_cons, countQueries_rangeQ_node_nil]
  simp [rangeQ_def, rangeM, SortedAssoc.rangeM, SortedAssoc.takeUpToM]

/-- A root that is a leaf. -/
example :
    (rangeQ 2 2 (.leaf [(1, "a"), (2, "b")] : BPlusTree ℕ String)).countQueries
      BTree.orderOracle = 3 := by
  simp [rangeQ_def, rangeM, SortedAssoc.rangeM, SortedAssoc.takeUpToM]

/-- A root that is an empty leaf asks nothing. -/
example : (rangeQ 0 9 (.leaf [] : BPlusTree ℕ String)).countQueries BTree.orderOracle = 0 := by
  simp [rangeQ_def, rangeM, SortedAssoc.rangeM]

/-- The range bound on a well-formed tree. -/
example : (rangeQ 2 4 twoLevels).countQueries BTree.orderOracle ≤
    4 * 2 * twoLevels.height + 4 * (range 2 4 twoLevels).length :=
  countQueries_rangeQ_le isWF_twoLevels 2 4

example : (rangeQ 1 3 gap).countQueries BTree.orderOracle = 6 := by
  simp [gap, rangeQ_def, rangeM, SortedAssoc.rangeM, SortedAssoc.takeUpToM]

/-- Singleton leaves inside the interval cost `4 * k - 2`, here with `k = 2`: the count of four
per returned entry, less two, is attained. -/
example :
    (rangeQ 1 3 gap).countQueries BTree.orderOracle = 4 * (range 1 3 gap).length - 2 := by
  simp [gap, rangeQ_def, rangeM, SortedAssoc.rangeM, SortedAssoc.takeUpToM, range_node_cons,
    range_leaf, leI]

/-! ### Upper bounds over all oracles -/

/-- An input of the bounded queries: the tree `full` with the query key `6`. -/
def fullInput : WFInput ℕ String 2 := ⟨full, 6, isWF_full⟩

/-- At `t = 2`, lookup asks at most `3 * height + 1` comparisons. -/
example :
    UpperBound (fun p : WFInput ℕ String 2 => lookupQ p.key p.tree) (fun p => p.tree.height)
      (fun h => 3 * h + 1) :=
  lookupQ_upperBound

/-- At `t = 2`, rank asks at most `3 * height` comparisons. -/
example :
    UpperBound (fun p : WFInput ℕ String 2 => rankQ p.key p.tree) (fun p => p.tree.height)
      (fun h => 3 * h) :=
  rankQ_upperBound

end CslibFrontierTests.BPlusTreeComparisons
