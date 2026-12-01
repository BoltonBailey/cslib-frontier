/-
Copyright (c) 2026 Paulo Matos. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paulo Matos
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.DataStructure.Rope.Compact
public import CslibFrontier.DataStructure.Rope.Edit
public import CslibFrontier.DataStructure.Rope.String
-- `import all` so that `decide +kernel` can evaluate `Rope.ofList` on concrete inputs through
-- `List.toChunks`, whose body Batteries does not expose.
import all Batteries.Data.List.Basic

/-!
# Rope well-formedness and model examples

Checked examples for `Cslib.DataStructure.Rope` at chunk bounds `B = 1` and `B = 2`. Each part
of `IsWF` is shown failing on a tree that satisfies the other two parts: a stale length cache, a
stale height cache, an oversized leaf, an empty leaf, an empty internal child and a height
imbalance. `balanceNode` is checked in each rotation case, on both sides, and with an empty side.
`join` is checked on spines that need a rotation, on both sides, and on equal heights, empty sides
and small chunks. `splitAt` is checked at `0`, at the length, past the length, inside a chunk and
between chunks. The derived edits are checked inside a chunk, at the length, past the length, on
reversed ranges and on the empty rope. Compaction is checked on under-full leaves, with a length
that is not a multiple of `B`, and on the empty rope. The string conversions are checked on a
short string, through a join and on the empty string.
-/

public section

namespace CslibFrontierTests.Rope

open Cslib.DataStructure Cslib.DataStructure.Rope

/-- `[1, 2]` and `[3]` under one node. -/
abbrev twoLeaves : Rope ℕ := .node 3 1 (.leaf [1, 2]) (.leaf [3])

/-- Three singleton leaves, balanced. -/
abbrev threeSingletons : Rope ℕ := .node 3 2 (.node 2 1 (.leaf [1]) (.leaf [2])) (.leaf [3])

/-! ### Well-formed trees -/

example : IsWF 2 (empty : Rope ℕ) := by decide
example : IsWF 1 (leaf [7]) := by decide
example : IsWF 2 twoLeaves := by decide
example : IsWF 1 threeSingletons := by decide

/-- A leaf of two elements is too large at `B = 1`. -/
example : ¬ IsWF 1 twoLeaves := by decide

/-! ### Each part of well-formedness fails on its own -/

/-- A stale length cache: the caches are wrong but the chunks and balance are fine. -/
example : ¬ CacheCorrect (Rope.node 4 1 (.leaf [1, 2]) (.leaf [3])) ∧
    Chunked 2 (Rope.node 4 1 (.leaf [1, 2]) (.leaf [3])) ∧
    Balanced (Rope.node 4 1 (.leaf [1, 2]) (.leaf [3])) := by decide

/-- A stale height cache. -/
example : ¬ CacheCorrect (Rope.node 3 2 (.leaf [1, 2]) (.leaf [3])) ∧
    Chunked 2 (Rope.node 3 2 (.leaf [1, 2]) (.leaf [3])) ∧
    Balanced (Rope.node 3 2 (.leaf [1, 2]) (.leaf [3])) := by decide

/-- An oversized leaf. -/
example : ¬ Chunked 2 (Rope.leaf [1, 2, 3]) ∧ CacheCorrect (Rope.leaf [1, 2, 3]) := by decide

/-- An empty leaf: the empty rope must be `empty`, never `leaf []`. -/
example : ¬ Chunked 2 (Rope.leaf ([] : List ℕ)) := by decide

/-- An internal node with an empty child. -/
example : ¬ Chunked 2 (Rope.node 1 1 .empty (.leaf [1])) ∧
    CacheCorrect (Rope.node 1 1 .empty (.leaf [1])) ∧
    Balanced (Rope.node 1 1 .empty (.leaf [1])) := by decide

/-- A height imbalance with correct caches and chunks. -/
example : ¬ Balanced (Rope.node 4 3 threeSingletons (.leaf [4])) ∧
    CacheCorrect (Rope.node 4 3 threeSingletons (.leaf [4])) ∧
    Chunked 1 (Rope.node 4 3 threeSingletons (.leaf [4])) := by decide

/-! ### The list model -/

example : threeSingletons.toList = [1, 2, 3] := by decide
example : threeSingletons.length = threeSingletons.toList.length := by decide
example : threeSingletons.get? 1 = some 2 := by decide
example : threeSingletons.get? 3 = none := by decide
/-- Lookups on either side of the boundary between the chunks `[1, 2]` and `[3]`. -/
example : twoLeaves.get? 1 = some 2 ∧ twoLeaves.get? 2 = some 3 := by decide
example : (twoLeaves.map (· * 10)).toList = [10, 20, 30] := by decide
example : twoLeaves.foldl (fun acc x => acc * 10 + x) 0 = 123 := by decide
example : twoLeaves.foldr (fun x acc => acc * 10 + x) 0 = 321 := by decide
example : 3 ∈ twoLeaves := by decide
example : 4 ∉ twoLeaves := by decide

/-- Bulk construction on a concrete input is well-formed and represents it. -/
example : IsWF 2 (ofList 2 [1, 2, 3, 4, 5]) ∧ (ofList 2 [1, 2, 3, 4, 5]).toList = [1, 2, 3, 4, 5] :=
  by decide +kernel

/-- Bulk construction at `B = 0` makes singleton chunks, as `max 1 B` says. -/
example : IsWF 1 (ofList 0 [1, 2, 3]) ∧ (ofList 0 [1, 2, 3]).get? 2 = some 3 := by decide +kernel

/-! ### Rotations in `balanceNode` -/

/-- Singleton leaves `[i]` and `[j]` under one node, of height `1`. -/
abbrev pair (i j : ℕ) : Rope ℕ := .node 2 1 (.leaf [i]) (.leaf [j])

/-- Left two levels taller, outer grandchild a node and as tall as the inner one: single rotation,
and the height grows by one. -/
example : IsWF 1 (balanceNode (.node 4 2 (pair 1 2) (pair 3 4)) (.leaf [5])) ∧
    (balanceNode (.node 4 2 (pair 1 2) (pair 3 4)) (.leaf [5])).toList = [1, 2, 3, 4, 5] ∧
    (balanceNode (.node 4 2 (pair 1 2) (pair 3 4)) (.leaf [5])).height = 3 := by decide

/-- Left two levels taller with a leaf as inner grandchild: single rotation. -/
example : IsWF 1 (balanceNode threeSingletons (.leaf [4])) ∧
    (balanceNode threeSingletons (.leaf [4])).toList = [1, 2, 3, 4] ∧
    (balanceNode threeSingletons (.leaf [4])).height = 2 := by decide

/-- Left two levels taller, inner grandchild taller: a plain node would be unbalanced, and the
double rotation is balanced. -/
example : ¬ Balanced (mkNode (.node 3 2 (.leaf [1]) (pair 2 3)) (.leaf [4])) ∧
    IsWF 1 (balanceNode (.node 3 2 (.leaf [1]) (pair 2 3)) (.leaf [4])) ∧
    (balanceNode (.node 3 2 (.leaf [1]) (pair 2 3)) (.leaf [4])).toList = [1, 2, 3, 4] ∧
    (balanceNode (.node 3 2 (.leaf [1]) (pair 2 3)) (.leaf [4])).height = 2 := by decide

/-- The mirror cases: right two levels taller, single and double rotations. -/
example : IsWF 1 (balanceNode (.leaf [1]) (.node 4 2 (pair 2 3) (pair 4 5))) ∧
    (balanceNode (.leaf [1]) (.node 4 2 (pair 2 3) (pair 4 5))).toList = [1, 2, 3, 4, 5] ∧
    (balanceNode (.leaf [1]) (.node 4 2 (pair 2 3) (pair 4 5))).height = 3 := by decide
example : IsWF 1 (balanceNode (.leaf [1]) (.node 3 2 (.leaf [2]) (pair 3 4))) ∧
    (balanceNode (.leaf [1]) (.node 3 2 (.leaf [2]) (pair 3 4))).toList = [1, 2, 3, 4] := by
  decide
example : ¬ Balanced (mkNode (.leaf [1]) (.node 3 2 (pair 2 3) (.leaf [4]))) ∧
    IsWF 1 (balanceNode (.leaf [1]) (.node 3 2 (pair 2 3) (.leaf [4]))) ∧
    (balanceNode (.leaf [1]) (.node 3 2 (pair 2 3) (.leaf [4]))).toList = [1, 2, 3, 4] ∧
    (balanceNode (.leaf [1]) (.node 3 2 (pair 2 3) (.leaf [4]))).height = 2 := by decide

/-- Heights within one of each other: a plain node. -/
example : balanceNode twoLeaves (.leaf [4]) = .node 4 2 twoLeaves (.leaf [4]) := rfl

/-- An empty side is dropped, even next to a taller rope. -/
example : balanceNode .empty threeSingletons = threeSingletons := rfl
example : balanceNode threeSingletons .empty = threeSingletons := rfl

/-- Bulk construction of `5` singleton chunks has height `⌈log₂ 5⌉ = 3`. -/
example : (ofList 1 [1, 2, 3, 4, 5]).height = 3 := by decide +kernel

/-! ### Join -/

/-- A rope of height `3` whose right spine ends in `pair 3 4`. -/
abbrev rightSpine : Rope ℕ := .node 5 3 (pair 0 1) (.node 3 2 (.leaf [2]) (pair 3 4))

/-- The mirror image of `rightSpine`, over `[1, 2, 3, 4, 5]`. -/
abbrev leftSpine : Rope ℕ := .node 5 3 (.node 3 2 (pair 1 2) (.leaf [3])) (pair 4 5)

/-- Joining a leaf onto the right spine fires a double rotation. Rebuilding the spine with plain
nodes would be unbalanced, and join is well-formed with the left side's height. -/
example : ¬ Balanced (mkNode (pair 0 1) (mkNode (.leaf [2]) (mkNode (pair 3 4) (.leaf [5])))) ∧
    IsWF 1 (join rightSpine (.leaf [5])) ∧
    (join rightSpine (.leaf [5])).toList = [0, 1, 2, 3, 4, 5] ∧
    (join rightSpine (.leaf [5])).height = 3 := by decide

/-- Joining a leaf onto this right spine fires a single rotation, one level above the base. -/
example : ¬ Balanced (mkNode (pair 0 1) (mkNode (pair 2 3) (mkNode (pair 4 5) (.leaf [6])))) ∧
    IsWF 1 (join (.node 6 3 (pair 0 1) (.node 4 2 (pair 2 3) (pair 4 5))) (.leaf [6])) := by
  decide
example : join (.node 6 3 (pair 0 1) (.node 4 2 (pair 2 3) (pair 4 5))) (.leaf [6]) =
    mkNode (mkNode (pair 0 1) (pair 2 3)) (mkNode (pair 4 5) (.leaf [6])) := rfl

/-- The mirror case of the double rotation, along the left spine. -/
example : ¬ Balanced (mkNode (mkNode (mkNode (.leaf [0]) (pair 1 2)) (.leaf [3])) (pair 4 5)) ∧
    IsWF 1 (join (.leaf [0]) leftSpine) ∧
    (join (.leaf [0]) leftSpine).toList = [0, 1, 2, 3, 4, 5] ∧
    (join (.leaf [0]) leftSpine).height = 3 := by decide

/-- Heights within one of each other: a plain node. -/
example : join twoLeaves (.leaf [4]) = .node 4 2 twoLeaves (.leaf [4]) := rfl

/-- An empty side is dropped. -/
example : join .empty rightSpine = rightSpine := rfl
example : join rightSpine .empty = rightSpine := rfl

/-- `++` is join. Join keeps the leaf chunks, so the short chunk `[3]` stays in the middle. -/
example : (ofList 2 [1, 2, 3] ++ ofList 2 [4, 5, 6, 7, 8]).chunks =
      [[1, 2], [3], [4, 5], [6, 7], [8]] ∧
    IsWF 2 (ofList 2 [1, 2, 3] ++ ofList 2 [4, 5, 6, 7, 8]) := by decide +kernel

/-! ### Split -/

/-- `[1, 2, 3, 4, 5]` in the chunks `[1, 2]`, `[3, 4]` and `[5]`. -/
abbrev fiveInPairs : Rope ℕ := ofList 2 [1, 2, 3, 4, 5]

/-- A cut inside the chunk `[3, 4]` cuts that leaf, and both sides are well-formed. -/
example : (splitAt fiveInPairs 3).1.chunks = [[1, 2], [3]] ∧
    (splitAt fiveInPairs 3).2.chunks = [[4], [5]] ∧
    IsWF 2 (splitAt fiveInPairs 3).1 ∧ IsWF 2 (splitAt fiveInPairs 3).2 := by decide +kernel

/-- A cut between chunks leaves every leaf whole. -/
example : (splitAt fiveInPairs 2).1.chunks = [[1, 2]] ∧
    (splitAt fiveInPairs 2).2.chunks = [[3, 4], [5]] ∧
    IsWF 2 (splitAt fiveInPairs 2).2 := by decide +kernel

/-- A cut after the first element of the first chunk. -/
example : (splitAt fiveInPairs 1).1.chunks = [[1]] ∧
    (splitAt fiveInPairs 1).2.chunks = [[2], [3, 4], [5]] ∧
    IsWF 2 (splitAt fiveInPairs 1).2 := by decide +kernel

/-- The ends: at `0`, at the length and past the length, the split returns the input tree. -/
example : splitAt rightSpine 0 = (.empty, rightSpine) := rfl
example : splitAt rightSpine 5 = (rightSpine, .empty) := rfl
example : splitAt rightSpine 9 = (rightSpine, .empty) := rfl
example : splitAt (.empty : Rope ℕ) 2 = (.empty, .empty) := rfl

/-- Splitting a rope of height `3` deep on its right spine: the left output is rebuilt with joins
and stays well-formed, no taller than the input. -/
example : (splitAt rightSpine 4).1.toList = [0, 1, 2, 3] ∧
    (splitAt rightSpine 4).2.toList = [4] ∧
    IsWF 1 (splitAt rightSpine 4).1 ∧ (splitAt rightSpine 4).1.height ≤ 3 := by decide

/-! ### Derived edits -/

/-- Insertion inside the chunk `[3, 4]`, at the length (an append) and past the length (the
identity). -/
example : (insertAt fiveInPairs 3 9).toList = [1, 2, 3, 9, 4, 5] ∧
    IsWF 2 (insertAt fiveInPairs 3 9) ∧
    (insertAt fiveInPairs 5 9).toList = [1, 2, 3, 4, 5, 9] ∧
    (insertAt fiveInPairs 6 9).toList = [1, 2, 3, 4, 5] := by decide +kernel

example : insertAt rightSpine 6 9 = rightSpine := rfl
example : insertAt (.empty : Rope ℕ) 0 9 = singleton 9 := rfl

/-- Extraction across a chunk boundary, past the length, and on a reversed range. -/
example : (extract fiveInPairs 1 4).toList = [2, 3, 4] ∧ IsWF 2 (extract fiveInPairs 1 4) ∧
    (extract fiveInPairs 3 9).toList = [4, 5] := by decide +kernel

example : extract rightSpine 3 1 = .empty := rfl
example : extract (.empty : Rope ℕ) 0 2 = .empty := rfl

/-- Erasure across a chunk boundary and up to past the length. A reversed range is the identity:
the list `take 3 ++ drop 1` would duplicate elements. -/
example : (erase fiveInPairs 1 4).toList = [1, 5] ∧ IsWF 2 (erase fiveInPairs 1 4) ∧
    (erase fiveInPairs 2 9).toList = [1, 2] := by decide +kernel

example : erase rightSpine 3 1 = rightSpine := rfl
example : erase (.empty : Rope ℕ) 0 2 = .empty := rfl

/-- Replacement inside a chunk and of the last element. At or past the length it is the
identity. -/
example : (set fiveInPairs 2 9).toList = [1, 2, 9, 4, 5] ∧ IsWF 2 (set fiveInPairs 2 9) ∧
    (set fiveInPairs 4 9).toList = [1, 2, 3, 4, 9] := by decide +kernel

example : set rightSpine 5 9 = rightSpine := rfl
example : set (.empty : Rope ℕ) 0 9 = .empty := rfl

/-- Edits deep on the right spine of a rope of height `3` stay well-formed and within the height
bounds. -/
example : (insertAt rightSpine 4 9).toList = [0, 1, 2, 3, 9, 4] ∧
    IsWF 1 (insertAt rightSpine 4 9) ∧ (insertAt rightSpine 4 9).height ≤ 5 ∧
    (erase rightSpine 1 4).toList = [0, 4] ∧ IsWF 1 (erase rightSpine 1 4) ∧
    (set rightSpine 3 9).toList = [0, 1, 2, 9, 4] ∧ IsWF 1 (set rightSpine 3 9) := by decide

/-! ### Compaction -/

example : (compact 2 threeSingletons).chunks = [[1, 2], [3]] ∧
    (compact 2 threeSingletons).height = 1 ∧ IsWF 2 (compact 2 threeSingletons) := by
  decide +kernel

example : (compact 3 rightSpine).chunks = [[0, 1, 2], [3, 4]] ∧
    (compact 3 rightSpine).height = 1 ∧ IsWF 3 (compact 3 rightSpine) := by
  decide +kernel

example : (compact 1 rightSpine).chunks = [[0], [1], [2], [3], [4]] ∧
    (compact 1 rightSpine).height = 3 := by
  decide +kernel

example : (compact 2 (.empty : Rope ℕ)).isEmpty := by decide +kernel

/-! ### Strings -/

example : (ofString 2 "rope").chunks = [['r', 'o'], ['p', 'e']] := by decide +kernel

example : toString (join (ofString 3 "ro") (ofString 1 "pe")) = "rope" := by decide +kernel

example : (ofString 2 "").isEmpty := by decide +kernel

end CslibFrontierTests.Rope
