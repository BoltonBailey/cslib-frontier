/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Computability.ExternalMemory.BPlusTree

/-!
# Tests for linked-leaf B+-tree node access and external-memory I/O bounds

Kernel-checked concrete witnesses and boundary evaluations for
`Cslib.DataStructure.BPlusTree.NodeAccess` and `Cslib.ExternalMemory.BPlusTree`:
1. Well-formed minimum-degree `t = 3`, height-2 B+-tree with 4 linked leaves (10 entries), verified
   against both a hand-written linked `Store` and `canonicalStore`.
2. Concrete `eval`, `queryTrace`, `countQueries`, and single-block-cache `lruIOCost` evaluations
   for `lookupR` (hit and miss), `minR`, `maxR`, `succR` (crossing a leaf boundary in `height + 1`
   reads, staying within a leaf in `height` reads, and past the maximum), and linked-leaf `rangeR`
   (spanning all 4 leaves, stopping early on a key `> hi`, and returning `[]` with `0` reads on an
   inverted interval). The predecessor tests exercise saved and replaced left siblings.
3. Boundary witnesses on an empty root leaf `BPlusTree.leaf []` and on cyclic/malformed stores
   exercising universal `≤ fuel` termination.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.BPlusTreeNodeAccess

open PFunctor.FreeM Cslib.DataStructure Cslib.DataStructure.BPlusTree
open Cslib.DataStructure.BPlusTree.NodeAccess Cslib.ExternalMemory

/-- Single-block cache (`M = B = 4`, `cacheBlocks = 1`). -/
private def paramsOneBlock : Params := ⟨4, 4, by decide, by decide⟩

/-- Well-formed height-2 minimum-degree `t = 3` B+-tree holding 10 entries across 4 leaves. -/
def sampleBPlusTree3 : BPlusTree ℕ String :=
  .node
    (.leaf [(1, "a"), (2, "b")])
    [ (3, .leaf [(3, "c"), (4, "d"), (5, "e")]),
      (6, .leaf [(6, "f"), (7, "g")]),
      (8, .leaf [(8, "h"), (9, "i"), (10, "j")]) ]

private def bplus3Store : Store ℕ String ℕ
  | 0 => .node 1 [⟨3, 2⟩, ⟨6, 3⟩, ⟨8, 4⟩]
  | 1 => .leaf [(1, "a"), (2, "b")] (some 2)
  | 2 => .leaf [(3, "c"), (4, "d"), (5, "e")] (some 3)
  | 3 => .leaf [(6, "f"), (7, "g")] (some 4)
  | 4 => .leaf [(8, "h"), (9, "i"), (10, "j")] none
  | _ => .leaf [] none

/-- Well-formedness (`t = 3`) and linked-leaf store denotation witness for `sampleBPlusTree3`. -/
example :
    IsWF 3 sampleBPlusTree3 ∧
      Denotes bplus3Store 0 sampleBPlusTree3 ∧
      Denotes (canonicalStore sampleBPlusTree3) 0 sampleBPlusTree3 := by
  refine ⟨by decide, ⟨1, ?_⟩, denotes_canonicalStore sampleBPlusTree3⟩
  rw [sampleBPlusTree3, denotesLinked_node_iff]
  refine ⟨1, [⟨3, 2⟩, ⟨6, 3⟩, ⟨8, 4⟩], rfl, ?_⟩
  rw [denotesBranches_cons_cons_iff]
  refine ⟨rfl, 2, (denotesLinked_leaf_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [denotesBranches_cons_cons_iff]
  refine ⟨rfl, 3, (denotesLinked_leaf_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [denotesBranches_cons_cons_iff]
  refine ⟨rfl, 4, (denotesLinked_leaf_iff ..).mpr ⟨rfl, rfl⟩, ?_⟩
  rw [denotesBranches_nil_iff, denotesLinked_leaf_iff]
  exact ⟨rfl, rfl⟩

/-- Concrete evaluations for point queries (`lookupR`, `minR`, `maxR`) on `sampleBPlusTree3`,
checking exact outputs, `queryTrace`, `countQueries = 2 = height`, and single-block `lruIOCost`. -/
example :
    eval bplus3Store (lookupR 2 6 0) = some "f" ∧
      queryTrace bplus3Store (lookupR 2 6 0) = [0, 3] ∧
      eval bplus3Store (lookupR 2 11 0) = none ∧
      queryTrace bplus3Store (lookupR 2 11 0) = [0, 4] ∧
      eval bplus3Store (minR 2 0) = some (1, "a") ∧
      queryTrace bplus3Store (minR 2 0) = [0, 1] ∧
      eval bplus3Store (maxR 2 0) = some (10, "j") ∧
      queryTrace bplus3Store (maxR 2 0) = [0, 4] ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace bplus3Store (fun h => [h]) (lookupR 2 6 0)) = 2 ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace bplus3Store (fun h => [h]) (minR 2 0)) = 2 ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace bplus3Store (fun h => [h]) (maxR 2 0)) = 2 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    ?_, ?_, ?_⟩
  · rw [lruIOCost_empty]; decide
  · rw [lruIOCost_empty]; decide
  · rw [lruIOCost_empty]; decide

/-- Concrete linked-leaf `succR` witness:
* `k = 2` crosses from leaf 1 to leaf 2 in `3 = height + 1` reads (`[0, 1, 2]`),
* `k = 3` resolves within leaf 2 in `2 = height` reads (`[0, 2]`),
* `k = 10` returns `none` at the rightmost leaf (`next = none`) in `2` reads (`[0, 4]`). -/
example :
    eval bplus3Store (succR 3 2 0) = some (3, "c") ∧
      queryTrace bplus3Store (succR 3 2 0) = [0, 1, 2] ∧
      countQueries bplus3Store (succR 3 2 0) = 3 ∧
      lruIOCost paramsOneBlock ∅
        (oracleBlockTrace bplus3Store (fun h => [h]) (succR 3 2 0)) = 3 ∧
      eval bplus3Store (succR 3 3 0) = some (4, "d") ∧
      queryTrace bplus3Store (succR 3 3 0) = [0, 2] ∧
      eval bplus3Store (succR 3 10 0) = none ∧
      queryTrace bplus3Store (succR 3 10 0) = [0, 4] := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide, by decide⟩
  rw [lruIOCost_empty]; decide

/-- At separator 8, only the last of three skipped children supplies the fallback.
At 9 the answer is local, and at 1 there is no earlier child. -/
example :
    eval bplus3Store (predR 3 8 0) = some (7, "g") ∧
      queryTrace bplus3Store (predR 3 8 0) = [0, 4, 3] ∧
      eval bplus3Store (predR 3 9 0) = some (8, "h") ∧
      queryTrace bplus3Store (predR 3 9 0) = [0, 4] ∧
      eval bplus3Store (predR 3 1 0) = none ∧
      queryTrace bplus3Store (predR 3 1 0) = [0, 1] := by
  exact ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Separator 5 is absent. Searching for 6 misses in the leaf containing 8 and follows the saved
left subtree to leaf 3, attaining the five-read bound at height three. -/
private def looseTree : BPlusTree ℕ Unit :=
  .node (.node (.leaf [(1, ())]) [(3, .leaf [(3, ())])])
    [(5, .node (.leaf [(8, ())]) [(9, .leaf [(9, ())])])]

private def looseStore : Store ℕ Unit ℕ
  | 0 => .node 1 [⟨5, 4⟩]
  | 1 => .node 2 [⟨3, 3⟩]
  | 2 => .leaf [(1, ())] (some 3)
  | 3 => .leaf [(3, ())] (some 5)
  | 4 => .node 5 [⟨9, 6⟩]
  | 5 => .leaf [(8, ())] (some 6)
  | _ => .leaf [(9, ())] none

example :
    IsWF 2 looseTree ∧ Denotes looseStore 0 looseTree ∧
      eval looseStore (predR 5 6 0) = some (3, ()) ∧
      queryTrace looseStore (predR 5 6 0) = [0, 4, 5, 1, 3] := by
  refine ⟨by decide, ⟨2, ?_⟩, by decide, by decide⟩
  rw [looseTree, denotesLinked_node_iff]
  refine ⟨1, [⟨5, 4⟩], rfl, ?_⟩
  simp only [denotesBranches_cons_cons_iff, denotesBranches_nil_iff, denotesLinked_node_iff]
  refine ⟨trivial, 5, ⟨2, [⟨3, 3⟩], rfl, ?_⟩, ⟨5, [⟨9, 6⟩], rfl, ?_⟩⟩
  all_goals
    simp [denotesBranches_cons_cons_iff, denotesBranches_nil_iff, denotesLinked_leaf_iff,
      looseStore]

/-- Concrete linked-leaf `rangeR` witness on `sampleBPlusTree3`:
* `[2, 9]` spans all 4 leaves via a single root descent (`[0, 1, 2, 3, 4]`, `5` reads for `K = 8`
  keys, and `lruIOCost = 5` on a single-block `M = B = 4` cache under aligned 4-word placement),
* `[1, 4]` stops early at leaf 2 upon seeing key `5 > 4` (`[0, 1, 2]`, `3` reads),
* `[9, 2]` (inverted interval) returns `[]` with `0` page reads. -/
example :
    eval bplus3Store (rangeR 2 3 2 9 0) =
        [(2, "b"), (3, "c"), (4, "d"), (5, "e"), (6, "f"), (7, "g"), (8, "h"), (9, "i")] ∧
      queryTrace bplus3Store (rangeR 2 3 2 9 0) = [0, 1, 2, 3, 4] ∧
      countQueries bplus3Store (rangeR 2 3 2 9 0) = 5 ∧
      lruIOCost paramsOneBlock ∅
        (wordLayoutBlockTrace 4 bplus3Store (fun h => 4 * h) (fun _ => 4) (rangeR 2 3 2 9 0)) = 5 ∧
      eval bplus3Store (rangeR 2 3 1 4 0) = [(1, "a"), (2, "b"), (3, "c"), (4, "d")] ∧
      queryTrace bplus3Store (rangeR 2 3 1 4 0) = [0, 1, 2] ∧
      eval bplus3Store (rangeR 2 3 9 2 0) = [] ∧
      countQueries bplus3Store (rangeR 2 3 9 2 0) = 0 := by
  refine ⟨by decide, by decide, by decide, ?_, by decide, by decide, by decide, by decide⟩
  rw [lruIOCost_empty]; decide

/-! ### Empty root leaf and cyclic-store boundaries -/

private def emptyLeafStore : Store ℕ String ℕ := fun _ => .leaf [] none

private def cyclicStore : Store ℕ String ℕ
  | 0 => .node 0 []
  | _ => .leaf [(1, "a")] (some 1)

/-- Empty root leaf (`BPlusTree.leaf []`, height `1`, `leaves.length = 1`) and cyclic malformed
stores terminate cleanly within their fuel bounds. -/
example :
    IsWF 3 (BPlusTree.leaf ([] : List (ℕ × String))) ∧
      Denotes emptyLeafStore 0 (BPlusTree.leaf []) ∧
      eval emptyLeafStore (rangeR 1 0 0 10 0) = [] ∧
      countQueries emptyLeafStore (rangeR 1 0 0 10 0) = 1 ∧
      eval emptyLeafStore (predR 1 1 0) = none ∧
      countQueries cyclicStore (predR 4 1 0) = 4 ∧
      countQueries cyclicStore (lookupR 4 1 0) = 4 ∧
      countQueries cyclicStore (rangeR 1 3 0 5 1) = 4 := by
  refine ⟨by decide, ⟨0, (denotesLinked_leaf_iff ..).mpr ⟨rfl, rfl⟩⟩,
    by decide, by decide, by decide, by decide, by decide, by decide⟩

end CslibFrontierTests.BPlusTreeNodeAccess
