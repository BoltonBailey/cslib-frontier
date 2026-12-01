/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Algorithms.Lean.Matrix.SMAWK
public import CslibFrontier.Algorithms.Lean.IntervalDP.Clients

/-!
# SMAWK and interval DP clients: kernel-checked witnesses

All checks below use kernel reduction (`decide` / `decide +kernel`) with no `native_decide`:

1. **SMAWK on a `4 × 6` Monge matrix** (exercising leftmost tie-breaking, stack pops, and discards):
   exact leftmost row minima and linear comparison-query count.
2. **SMAWK on a `3 × 4` non-Monge totally monotone matrix**: separates `IsTotallyMonotone` from
   `IsMonge` and verifies exact leftmost row minima and query count.
3. **Boundary witness on a `2 × 3` non-totally-monotone matrix**: `rowMinima` deletes column `0`
   during `reduce` and returns a strictly suboptimal column for row `1`, while its query count still
   obeys the universal oracle bound `≤ 4 m + 2 n`.
4. **CLRS Section 15.2 matrix-chain multiplication**: the six-matrix instance
   `[30, 35, 15, 5, 10, 20, 25]` has optimal cost `15125` attained by `((A₁(A₂A₃))((A₄A₅)A₆))`,
   plus brute-force optimality over all split trees for `n ≤ 5`.
5. **Optimal polygon triangulation**: a convex pentagon (`5`-gon) instance checked against all
   five triangulations, verifying `3` triangles and `2` pairwise non-crossing internal diagonals.
6. **Quadrangle-inequality and split-monotonicity failure** on `[1, 1, 2, 5, 1]`, and agreement of
   `intervalDP` with `OptimalBST.plainBST` on a `k`-independent weight.
-/

public section

namespace CslibFrontierTests.SMAWKIntervalDP

open Cslib.Algorithms.Lean.Matrix.SMAWK
open Cslib.Algorithms.Lean.IntervalDP
open Cslib.Algorithms.Lean.OptimalBST (QuadrangleIneq Solution knuthWeight plainBST)
open Cslib.Query

/-- Look up an entry of a matrix stored as a list of lists, defaulting to `0` out of bounds. -/
def matOfList (rows : List (List ℕ)) (i j : ℕ) : ℕ :=
  (rows.getD i []).getD j 0

/-! ### 1. SMAWK on a `4 × 6` Monge matrix -/

/-- A `4 × 6` Monge matrix `M(i, j) = (2i - j)² + [j = 0]`: row `0` has a tie at columns `0` and
`1` (testing leftmost tie-breaking), and `reduce` performs both stack pops and discards. -/
def monge4x6 : ℕ → ℕ → ℕ :=
  matOfList
    [ [1, 1, 4, 9, 16, 25],
      [5, 1, 0, 1, 4, 9],
      [17, 9, 4, 1, 0, 1],
      [37, 25, 16, 9, 4, 1] ]

example : IsMonge monge4x6 4 6 := by decide

example : IsTotallyMonotone monge4x6 4 6 :=
  (show IsMonge monge4x6 4 6 by decide).isTotallyMonotone

example : rowMinima monge4x6 4 6 = [0, 2, 4, 5] := by decide +kernel

example : ∀ i < 4, IsLeftmostRowMin monge4x6 6 i ((rowMinima monge4x6 4 6).getD i 0) := by
  decide +kernel

example :
    (rowMinimaQ 4 6).countQueries (LEQuery.keyOracle (Function.uncurry monge4x6)) ≤
      4 * 4 + 2 * 6 :=
  rowMinimaQ_countQueries_le _ 4 6

example :
    (rowMinimaQ 4 6).countQueries (LEQuery.keyOracle (Function.uncurry monge4x6)) = 16 := by
  decide +kernel

/-! ### 2. SMAWK on a non-Monge totally monotone `3 × 4` matrix -/

/-- A `3 × 4` matrix that is totally monotone for row minima yet violates the Monge inequality at
`(i₁, i₂, j₁, j₂) = (0, 1, 1, 2)` (`2 + 20 = 22 > 13 = 3 + 10`). -/
def nonMongeTM : ℕ → ℕ → ℕ :=
  matOfList
    [ [1, 2, 3, 4],
      [100, 10, 20, 30],
      [1000, 100, 10, 20] ]

example : ¬ IsMonge nonMongeTM 3 4 := by decide

example : IsTotallyMonotone nonMongeTM 3 4 := by decide

example : rowMinima nonMongeTM 3 4 = [0, 1, 2] := by decide +kernel

example : ∀ i < 3, IsLeftmostRowMin nonMongeTM 4 i ((rowMinima nonMongeTM 3 4).getD i 0) := by
  decide +kernel

example :
    (rowMinimaQ 3 4).countQueries (LEQuery.keyOracle (Function.uncurry nonMongeTM)) ≤
      4 * 3 + 2 * 4 := by
  decide +kernel

/-! ### 3. Boundary witness: failure of SMAWK without total monotonicity -/

/-- A `2 × 3` matrix that is not totally monotone: in row `0`, `1 < 2` causes `reduce` to pop
column `0`, even though column `0` is the unique minimum (`0`) of row `1`. -/
def nonTM2x3 : ℕ → ℕ → ℕ :=
  matOfList
    [ [2, 1, 3],
      [0, 5, 4] ]

example : ¬ IsTotallyMonotone nonTM2x3 2 3 := by decide

example : rowMinima nonTM2x3 2 3 = [1, 2] := by decide +kernel

example : ¬ IsLeftmostRowMin nonTM2x3 3 1 ((rowMinima nonTM2x3 2 3).getD 1 0) := by
  decide +kernel

example : nonTM2x3 1 0 < nonTM2x3 1 ((rowMinima nonTM2x3 2 3).getD 1 0) := by
  decide +kernel

example :
    (rowMinimaQ 2 3).countQueries (LEQuery.keyOracle (Function.uncurry nonTM2x3)) ≤
      4 * 2 + 2 * 3 :=
  rowMinimaQ_countQueries_le _ 2 3

/-! ### 4. CLRS Section 15.2 matrix-chain multiplication -/

/-- CLRS Section 15.2 six-matrix dimensions `30 × 35, 35 × 15, 15 × 5, 5 × 10, 10 × 20, 20 × 25`. -/
def clrsDims (i : ℕ) : ℕ :=
  [30, 35, 15, 5, 10, 20, 25].getD i 0

/-- Optimal parenthesization `((A₁(A₂A₃))((A₄A₅)A₆))` of the CLRS Section 15.2 chain. -/
def clrsChainTree : BinaryTree ℕ :=
  .node 3 (.node 1 .nil (.node 2 .nil .nil)) (.node 5 (.node 4 .nil .nil) .nil)

example : (intervalDP (matrixChainWeight clrsDims) 6).cost = 15125 := by decide +kernel

example : (intervalDP (matrixChainWeight clrsDims) 6).tree = clrsChainTree := by decide +kernel

example : intervalOptCost (matrixChainWeight clrsDims) 0 6 = 15125 := by
  have h := congrArg Solution.cost (intervalDP_eq (matrixChainWeight clrsDims) 6)
  dsimp only at h
  rw [← h]
  decide +kernel

example : IsSplitTree 0 6 clrsChainTree :=
  .split (by decide) (by decide)
    (.split (by decide) (by decide) (.leaf 0)
      (.split (by decide) (by decide) (.leaf 1) (.leaf 2)))
    (.split (by decide) (by decide)
      (.split (by decide) (by decide) (.leaf 3) (.leaf 4)) (.leaf 5))

example : splitTreeCost (matrixChainWeight clrsDims) 0 6 clrsChainTree = 15125 := by decide

/-- Enumerate every split tree of `[i, j]` (`i < j`), given fuel at least `j - i`. -/
def allSplitTrees : ℕ → ℕ → ℕ → List (BinaryTree ℕ)
  | 0, _, _ => [.nil]
  | f + 1, i, j =>
    if i + 1 < j then
      (List.range' (i + 1) (j - i - 1)).flatMap fun k =>
        (allSplitTrees f i k).flatMap fun l =>
          (allSplitTrees f k j).map fun r => .node k l r
    else [.nil]

theorem mem_allSplitTrees {i j : ℕ} {t : BinaryTree ℕ} (h : IsSplitTree i j t) :
    ∀ f, j - i ≤ f → t ∈ allSplitTrees f i j := by
  induction h with
  | leaf i =>
    intro f _
    cases f with
    | zero => exact List.mem_singleton_self _
    | succ f => simp only [allSplitTrees, lt_irrefl, ↓reduceIte, List.mem_singleton]
  | @split i j k l r hik hkj _ _ ihl ihr =>
    intro f hf
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [allSplitTrees, show i + 1 < j by omega, ↓reduceIte, List.mem_flatMap, List.mem_map,
      List.mem_range'_1]
    exact ⟨k, ⟨by omega, by omega⟩, l, ihl f (by omega), r, ihr f (by omega), rfl⟩

example : (allSplitTrees 4 0 4).length = 5 ∧ (allSplitTrees 5 0 5).length = 14 := by decide

/-- Brute-force check over all parenthesizations of prefixes of `clrsDims` of length `1..5`. -/
example : ∀ n, 1 ≤ n → n ≤ 5 →
    (∀ t ∈ allSplitTrees n 0 n,
      (intervalDP (matrixChainWeight clrsDims) n).cost ≤
        splitTreeCost (matrixChainWeight clrsDims) 0 n t) ∧
    (intervalDP (matrixChainWeight clrsDims) n).tree ∈ allSplitTrees n 0 n ∧
    splitTreeCost (matrixChainWeight clrsDims) 0 n
      (intervalDP (matrixChainWeight clrsDims) n).tree =
      (intervalDP (matrixChainWeight clrsDims) n).cost := by
  decide +kernel

/-! ### 5. Optimal polygon triangulation of a convex pentagon -/

/-- Triangle weights for a convex pentagon on vertices `0, 1, 2, 3, 4` where the optimal
triangulation uses triangles `(0, 2, 4)`, `(0, 1, 2)`, and `(2, 3, 4)` (cost `9`). -/
def pentagonWeight (T : Triangle) : ℕ :=
  match T.a, T.b, T.c with
  | 0, 1, 2 => 3
  | 0, 2, 4 => 2
  | 2, 3, 4 => 4
  | 0, 1, 4 => 6
  | 1, 2, 4 => 5
  | 0, 3, 4 => 7
  | 0, 1, 3 => 5
  | 1, 2, 3 => 4
  | 1, 3, 4 => 6
  | 0, 2, 3 => 5
  | _, _, _ => 100

def pentagonOptTree : BinaryTree ℕ :=
  .node 2 (.node 1 .nil .nil) (.node 3 .nil .nil)

example : (intervalDP (fun a b c => pentagonWeight ⟨a, b, c⟩) 4).cost = 9 := by decide +kernel

example : (intervalDP (fun a b c => pentagonWeight ⟨a, b, c⟩) 4).tree = pentagonOptTree := by
  decide +kernel

example : triangles 0 4 pentagonOptTree = [⟨0, 2, 4⟩, ⟨0, 1, 2⟩, ⟨2, 3, 4⟩] := rfl

example : (triangles 0 4 pentagonOptTree).length = 3 := by decide

example : diagonals 0 4 pentagonOptTree = [⟨0, 2⟩, ⟨2, 4⟩] := rfl

example : (diagonals 0 4 pentagonOptTree).length = 2 := by decide

example :
    ∀ t ∈ allSplitTrees 4 0 4,
      triangulationCost pentagonWeight 0 4 pentagonOptTree ≤
        triangulationCost pentagonWeight 0 4 t := by
  decide

/-! ### 6. Quadrangle-inequality failure and `OptimalBST` specialization -/

/-- Counterexample dimensions `[1, 1, 2, 5, 1]` where matrix-chain optimal cost fails
`QuadrangleIneq` and optimal split points fail monotonicity. -/
def badChainDims (i : ℕ) : ℕ :=
  [1, 1, 2, 5, 1].getD i 0

example : ¬ QuadrangleIneq (intervalOptCost (matrixChainWeight badChainDims)) := by
  intro hqi
  have h := hqi (show 0 ≤ 1 by decide) (show 1 ≤ 3 by decide) (show 3 ≤ 4 by decide)
  have hv :
      intervalOptCost (matrixChainWeight badChainDims) 0 3 = 12 ∧
      intervalOptCost (matrixChainWeight badChainDims) 1 4 = 12 ∧
      intervalOptCost (matrixChainWeight badChainDims) 0 4 = 13 ∧
      intervalOptCost (matrixChainWeight badChainDims) 1 3 = 10 := by decide
  omega

example :
    intervalOptSplit (matrixChainWeight badChainDims) 0 3 = 2 ∧
    intervalOptSplit (matrixChainWeight badChainDims) 0 4 = 1 := by
  decide

/-- Agreement of `intervalDP` with `OptimalBST.plainBST` on CLRS Section 15.5's five-key BST. -/
def clrsBstP (k : ℕ) : ℕ := [0, 15, 10, 5, 10, 20].getD k 0
def clrsBstQ (g : ℕ) : ℕ := [5, 10, 5, 5, 5, 10].getD g 0

example :
    (intervalDP (fun a _ b => knuthWeight clrsBstP clrsBstQ a (b - 1)) 6).cost =
      (plainBST (knuthWeight clrsBstP clrsBstQ) 5).cost := by
  decide +kernel

end CslibFrontierTests.SMAWKIntervalDP
