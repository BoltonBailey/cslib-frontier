/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.OptimalBST.Knuth

/-!
# Interval dynamic programming: matrix-chain multiplication and polygon triangulation

This module generalizes the `k`-independent interval recurrence of
`CslibFrontier.Algorithms.Lean.OptimalBST.Basic` to split-dependent weights `w : ℕ → ℕ → ℕ → β`:
```
c(i, j) = 0                                                   for j ≤ i + 1,
c(i, j) = min_{i < k < j} (w i k j + c(i, k) + c(k, j))       for i + 1 < j.
```
A split tree `t : BinaryTree ℕ` satisfying `IsSplitTree i j t` decomposes the interval `[i, j]`
(`i < j`) into atomic unit segments `[a, a + 1]` (leaves) by splitting each `[a, b]` at some
`a < k < b`. Shifting the right endpoint by one identifies `IsSplitTree i j` with
`OptimalBST.IsBST i (j - 1)` (`isSplitTree_iff_isBST`), and `intervalOptCost` specializes to
`OptimalBST.optCost` when `w` is independent of `k` (`intervalOptCost_eq_optimalBST`).

Reusing the table and scan infrastructure of `CslibFrontier.Algorithms.Lean.OptimalBST.Knuth`,
`intervalDP` computes `intervalOptCost w 0 n` and an attaining split tree `intervalOptTree w 0 n`
bottom-up by increasing interval length (`intervalDP_eq`).

Two classical clients instantiate the recurrence:

1. **Matrix-chain multiplication** ([CLRS2009], Section 15.2): `n` matrices `A₁, …, Aₙ` where
   `Aₜ` has dimensions `dims (t - 1) × dims t`, with split weight
   `matrixChainWeight dims i k j = dims i * dims k * dims j`. `isLeast_matrixChainCost` proves
   that `intervalOptCost (matrixChainWeight dims) i j` is the minimum scalar-multiplication cost
   over all full parenthesizations of `A_{i + 1} ⋯ A_j`.
2. **Optimal polygon triangulation**: a convex `(j - i + 1)`-gon on vertices `i, …, j`, where a
   split tree encodes its dual triangulation into `j - i - 1` triangles (`triangles`,
   `length_triangles`) and `j - i - 2` pairwise non-crossing internal chords (`diagonals`,
   `length_diagonals`, `diagonals_nonCrossing`). `isLeast_triangulationCost` proves optimality
   for any triangle weight `w : Triangle → β`.

Unlike Knuth's weight for optimal binary search trees, general matrix-chain multiplication fails
both the quadrangle inequality (`OptimalBST.QuadrangleIneq`) on its optimal cost table and
monotonicity of optimal split points under every tie-breaking rule
(`exists_matrixChain_not_quadrangleIneq_and_not_split_mono`, witnessed by `[1, 1, 2, 5, 1]`).

## Main definitions

* `Cslib.Algorithms.Lean.IntervalDP.IsSplitTree`: full binary split trees of `[i, j]` (`i < j`).
* `Cslib.Algorithms.Lean.IntervalDP.splitTreeCost`: split-weighted cost of a split tree.
* `Cslib.Algorithms.Lean.IntervalDP.intervalOptCost`, `intervalOptSplit`, `intervalOptTree`:
  the `k`-dependent interval recurrence, largest optimal split, and attaining tree.
* `Cslib.Algorithms.Lean.IntervalDP.intervalDP`: bottom-up cubic dynamic program returning the
  optimal cost and tree.
* `Cslib.Algorithms.Lean.IntervalDP.matrixChainWeight`: scalar-multiplication split weight
  `dims i * dims k * dims j`.
* `Cslib.Algorithms.Lean.IntervalDP.Triangle`, `triangles`, `diagonals`, `ChordsCross`,
  `triangulationCost`: triangle decomposition, non-crossing internal chords, and polygon
  triangulation cost.

## Main results

* `Cslib.Algorithms.Lean.IntervalDP.isSplitTree_iff_isBST`,
  `Cslib.Algorithms.Lean.IntervalDP.intervalOptCost_eq_optimalBST`: specialization to
  `Cslib.Algorithms.Lean.OptimalBST`.
* `Cslib.Algorithms.Lean.IntervalDP.isLeast_intervalOptCost`,
  `Cslib.Algorithms.Lean.IntervalDP.intervalDP_eq`: optimality of the recurrence and correctness
  of the bottom-up dynamic program.
* `Cslib.Algorithms.Lean.IntervalDP.isLeast_matrixChainCost`: optimality for matrix-chain
  multiplication.
* `Cslib.Algorithms.Lean.IntervalDP.length_triangles`,
  `Cslib.Algorithms.Lean.IntervalDP.length_diagonals`,
  `Cslib.Algorithms.Lean.IntervalDP.diagonals_nonCrossing`,
  `Cslib.Algorithms.Lean.IntervalDP.isLeast_triangulationCost`: geometric validity and optimality
  for convex polygon triangulation.
* `Cslib.Algorithms.Lean.IntervalDP.exists_matrixChain_not_quadrangleIneq_and_not_split_mono`:
  checked counterexample where matrix-chain optimal cost fails `QuadrangleIneq` and every optimal
  split violates split monotonicity.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Section 15.2][CLRS2009]
-/

public section

namespace Cslib.Algorithms.Lean.IntervalDP

open Finset
open Cslib.Algorithms.Lean.OptimalBST
  (Entry Table Solution setCell foldl_setCell scan ScanInv scanInv_scan QuadrangleIneq)

variable {β : Type*}

/-! ### Full binary split trees on `[i, j]` -/

/-- `IsSplitTree i j t`: `t` is a full binary split tree of the interval `[i, j]` (`i < j`),
whose leaves are unit segments `[a, a + 1]` and whose internal nodes split `[a, b]` at `k`
(`a < k < b`) into `[a, k]` and `[k, b]`. -/
inductive IsSplitTree : ℕ → ℕ → BinaryTree ℕ → Prop
  | leaf (i : ℕ) : IsSplitTree i (i + 1) .nil
  | split {i j k : ℕ} {l r : BinaryTree ℕ} (hik : i < k) (hkj : k < j) :
      IsSplitTree i k l → IsSplitTree k j r → IsSplitTree i j (.node k l r)

theorem IsSplitTree.lt {i j : ℕ} {t : BinaryTree ℕ} (h : IsSplitTree i j t) : i < j := by
  induction h <;> omega

/-- Shifting the right endpoint by one identifies split trees on `[i, j]` with binary search trees
on the keys `i + 1, …, j - 1`. -/
theorem isSplitTree_iff_isBST {i j : ℕ} {t : BinaryTree ℕ} :
    IsSplitTree i j t ↔ i < j ∧ OptimalBST.IsBST i (j - 1) t := by
  constructor
  · intro h
    induction h with
    | leaf i =>
      exact ⟨Nat.lt_succ_self i, by simpa only [Nat.add_sub_cancel] using OptimalBST.IsBST.nil i⟩
    | @split i j k l r hik hkj _ _ ihl ihr =>
      exact ⟨hik.trans hkj, .node hik (by omega) ihl.2 ihr.2⟩
  · rintro ⟨hij, hbst⟩
    generalize hj' : j - 1 = j' at hbst
    induction hbst generalizing j with
    | nil i =>
      obtain rfl : j = i + 1 := by omega
      exact .leaf i
    | @node i j' k l r hik hkj _ _ ihl ihr =>
      exact .split hik (by omega) (ihl (by omega) rfl) (ihr (by omega) hj')

/-! ### Split-dependent interval recurrence -/

section Cost

variable [AddCommMonoid β]

/-- Total split cost of a split tree `t` on `[i, j]`: leaves cost `0`, and a node splitting
`[a, b]` at `k` charges `w a k b` plus the costs of its left and right subtrees. -/
@[expose] def splitTreeCost (w : ℕ → ℕ → ℕ → β) : ℕ → ℕ → BinaryTree ℕ → β
  | _, _, .nil => 0
  | i, j, .node k l r => w i k j + splitTreeCost w i k l + splitTreeCost w k j r

/-- For a `k`-independent interval weight, `splitTreeCost` agrees with `OptimalBST.treeCost` after
shifting the right endpoint by one. -/
theorem splitTreeCost_eq_treeCost (w : ℕ → ℕ → β) {i j : ℕ} {t : BinaryTree ℕ}
    (h : IsSplitTree i j t) :
    splitTreeCost (fun a _ b => w a (b - 1)) i j t = OptimalBST.treeCost w i (j - 1) t := by
  induction h with
  | leaf _ => rfl
  | @split i j k l r _ _ _ _ ihl ihr =>
    rw [splitTreeCost, OptimalBST.treeCost, ihl, ihr]

end Cost

section Recurrence

variable [AddCommMonoid β] [LinearOrder β]

/-- Fuel-bounded evaluator for the `k`-dependent interval recurrence. -/
@[expose] def intervalOptCostAux (w : ℕ → ℕ → ℕ → β) : ℕ → ℕ → ℕ → β
  | 0, _, _ => 0
  | f + 1, i, j =>
    if h : i + 1 < j then
      (Ioo i j).inf' ⟨i + 1, mem_Ioo.2 ⟨Nat.lt_succ_self i, h⟩⟩ fun k =>
        w i k j + intervalOptCostAux w f i k + intervalOptCostAux w f k j
    else 0

/-- The optimal cost `c(i, j)` of the `k`-dependent interval recurrence
`c(i, j) = min_{i < k < j} (w i k j + c(i, k) + c(k, j))`, with `c(i, j) = 0` for `j ≤ i + 1`. -/
@[expose] def intervalOptCost (w : ℕ → ℕ → ℕ → β) (i j : ℕ) : β :=
  intervalOptCostAux w (j - i) i j

private theorem intervalOptCostAux_eq (w : ℕ → ℕ → ℕ → β) {f g i j : ℕ}
    (hf : j - i ≤ f) (hg : j - i ≤ g) :
    intervalOptCostAux w f i j = intervalOptCostAux w g i j := by
  induction f generalizing g i j with
  | zero =>
    cases g with
    | zero => rfl
    | succ g => rw [intervalOptCostAux, intervalOptCostAux, dite_eq_right (by omega)]
  | succ f ih =>
    cases g with
    | zero => rw [intervalOptCostAux, intervalOptCostAux, dite_eq_right (by omega)]
    | succ g =>
      simp only [intervalOptCostAux]
      split_ifs with h
      · refine inf'_congr _ rfl fun k hk => ?_
        rw [mem_Ioo] at hk
        rw [ih (g := g) (by omega) (by omega), ih (g := g) (by omega) (by omega)]
      · rfl

private theorem intervalOptCostAux_eq_intervalOptCost (w : ℕ → ℕ → ℕ → β) {f i j : ℕ}
    (hf : j - i ≤ f) :
    intervalOptCostAux w f i j = intervalOptCost w i j :=
  intervalOptCostAux_eq w hf le_rfl

/-- The total cost of splitting `[i, j]` at `k` using optimal subproblems on `[i, k]` and
`[k, j]`. -/
@[expose] def intervalSplitCost (w : ℕ → ℕ → ℕ → β) (i j k : ℕ) : β :=
  w i k j + intervalOptCost w i k + intervalOptCost w k j

theorem intervalOptCost_of_le (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (h : j ≤ i + 1) :
    intervalOptCost w i j = 0 := by
  unfold intervalOptCost
  cases hd : j - i with
  | zero => rfl
  | succ d => rw [intervalOptCostAux, dite_eq_right (by omega)]

/-- The recurrence equation for `intervalOptCost`. -/
theorem intervalOptCost_eq (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (h : i + 1 < j) :
    intervalOptCost w i j =
      (Ioo i j).inf' ⟨i + 1, mem_Ioo.2 ⟨Nat.lt_succ_self i, h⟩⟩ (intervalSplitCost w i j) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j - i ≠ 0)
  rw [intervalOptCost, hd, intervalOptCostAux, dite_eq_left h]
  refine inf'_congr _ rfl fun k hk => ?_
  rw [mem_Ioo] at hk
  rw [intervalSplitCost, intervalOptCostAux_eq_intervalOptCost w (by omega),
    intervalOptCostAux_eq_intervalOptCost w (by omega)]

/-- The largest optimal split point of `[i, j]` (and `0` when `j ≤ i + 1`). -/
@[expose] def intervalOptSplit (w : ℕ → ℕ → ℕ → β) (i j : ℕ) : ℕ :=
  ((Ioo i j).filter fun k =>
    ∀ k' ∈ Ioo i j, intervalSplitCost w i j k ≤ intervalSplitCost w i j k').sup id

theorem intervalOptSplit_spec (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (h : i + 1 < j) :
    intervalOptSplit w i j ∈ Ioo i j ∧
      ∀ k ∈ Ioo i j,
        intervalSplitCost w i j (intervalOptSplit w i j) ≤ intervalSplitCost w i j k := by
  obtain ⟨k, hk, hkeq⟩ :=
    exists_mem_eq_inf' ⟨i + 1, mem_Ioo.2 ⟨Nat.lt_succ_self i, h⟩⟩ (intervalSplitCost w i j)
  have hne : ((Ioo i j).filter fun k =>
      ∀ k' ∈ Ioo i j, intervalSplitCost w i j k ≤ intervalSplitCost w i j k').Nonempty :=
    ⟨k, mem_filter.2 ⟨hk, fun k' hk' => hkeq ▸ inf'_le _ hk'⟩⟩
  obtain ⟨r, hr, hreq⟩ := exists_mem_eq_sup _ hne id
  rw [intervalOptSplit, hreq]
  exact mem_filter.1 hr

theorem intervalOptSplit_mem (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (h : i + 1 < j) :
    intervalOptSplit w i j ∈ Ioo i j :=
  (intervalOptSplit_spec w h).1

theorem le_intervalOptSplit (w : ℕ → ℕ → ℕ → β) {i j k : ℕ} (hk : k ∈ Ioo i j)
    (hopt : ∀ k' ∈ Ioo i j, intervalSplitCost w i j k ≤ intervalSplitCost w i j k') :
    k ≤ intervalOptSplit w i j :=
  le_sup (f := id) (mem_filter.2 ⟨hk, hopt⟩)

theorem intervalOptSplit_of_le (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (h : j ≤ i + 1) :
    intervalOptSplit w i j = 0 := by
  have hempty : Ioo i j = ∅ :=
    eq_empty_iff_forall_notMem.2 fun k hk => by rw [mem_Ioo] at hk; omega
  simp only [intervalOptSplit, hempty, filter_empty, sup_empty, bot_eq_zero]

theorem intervalOptCost_eq_optSplit (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (h : i + 1 < j) :
    intervalOptCost w i j = intervalSplitCost w i j (intervalOptSplit w i j) := by
  rw [intervalOptCost_eq w h]
  have hspec := intervalOptSplit_spec w h
  exact le_antisymm (inf'_le _ hspec.1) (le_inf' _ _ fun k hk => hspec.2 k hk)

/-- Build a split tree from a split-point table `R` with explicit fuel. -/
@[expose] def buildSplitTree (R : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ → BinaryTree ℕ
  | 0, _, _ => .nil
  | f + 1, i, j =>
    if i + 1 < j then
      .node (R i j) (buildSplitTree R f i (R i j)) (buildSplitTree R f (R i j) j)
    else .nil

/-- An optimal split tree on `[i, j]`, read off the largest optimal splits. -/
@[expose] def intervalOptTree (w : ℕ → ℕ → ℕ → β) (i j : ℕ) : BinaryTree ℕ :=
  buildSplitTree (intervalOptSplit w) (j - i) i j

private theorem buildSplitTree_congr {R R' : ℕ → ℕ → ℕ} {f i j : ℕ}
    (hR : ∀ a b, i ≤ a → a + 1 < b → b ≤ j → R a b = R' a b)
    (hmem : ∀ a b, i ≤ a → a + 1 < b → b ≤ j → R a b ∈ Ioo a b) :
    buildSplitTree R f i j = buildSplitTree R' f i j := by
  induction f generalizing i j with
  | zero => rfl
  | succ f ih =>
    simp only [buildSplitTree]
    split_ifs with h
    · have hm := mem_Ioo.1 (hmem i j le_rfl h le_rfl)
      rw [← hR i j le_rfl h le_rfl,
        ih (fun a b h₁ h₂ h₃ => hR a b h₁ h₂ (by omega))
          (fun a b h₁ h₂ h₃ => hmem a b h₁ h₂ (by omega)),
        ih (fun a b h₁ h₂ h₃ => hR a b (by omega) h₂ h₃)
          (fun a b h₁ h₂ h₃ => hmem a b (by omega) h₂ h₃)]
    · rfl

private theorem buildSplitTree_optSplit_spec (w : ℕ → ℕ → ℕ → β) {f i j : ℕ}
    (hf : j - i ≤ f) (hij : i < j) :
    IsSplitTree i j (buildSplitTree (intervalOptSplit w) f i j) ∧
      splitTreeCost w i j (buildSplitTree (intervalOptSplit w) f i j) = intervalOptCost w i j := by
  induction f generalizing i j with
  | zero => omega
  | succ f ih =>
    by_cases h : i + 1 < j
    · rw [buildSplitTree, ite_eq_left h]
      have hm := mem_Ioo.1 (intervalOptSplit_mem w h)
      obtain ⟨hl, hlc⟩ := ih (i := i) (j := intervalOptSplit w i j) (by omega) hm.1
      obtain ⟨hr, hrc⟩ := ih (i := intervalOptSplit w i j) (j := j) (by omega) hm.2
      exact ⟨.split hm.1 hm.2 hl hr,
        by rw [splitTreeCost, hlc, hrc, intervalOptCost_eq_optSplit w h, intervalSplitCost]⟩
    · obtain rfl : j = i + 1 := by omega
      rw [buildSplitTree, ite_eq_right h, splitTreeCost, intervalOptCost_of_le w le_rfl]
      exact ⟨.leaf i, rfl⟩

theorem isSplitTree_intervalOptTree (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (hij : i < j) :
    IsSplitTree i j (intervalOptTree w i j) :=
  (buildSplitTree_optSplit_spec w le_rfl hij).1

theorem splitTreeCost_intervalOptTree (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (hij : i < j) :
    splitTreeCost w i j (intervalOptTree w i j) = intervalOptCost w i j :=
  (buildSplitTree_optSplit_spec w le_rfl hij).2

theorem intervalOptCost_le (w : ℕ → ℕ → ℕ → β) {i j k : ℕ} (hk : k ∈ Ioo i j) :
    intervalOptCost w i j ≤ intervalSplitCost w i j k := by
  rw [intervalOptCost_eq w (by rw [mem_Ioo] at hk; omega)]
  exact inf'_le _ hk

section Ordered

variable [IsOrderedAddMonoid β]

/-- The recurrence is at most the cost of every split tree on `[i, j]`. -/
theorem intervalOptCost_le_splitTreeCost (w : ℕ → ℕ → ℕ → β) {i j : ℕ} {t : BinaryTree ℕ}
    (h : IsSplitTree i j t) : intervalOptCost w i j ≤ splitTreeCost w i j t := by
  induction h with
  | leaf i => rw [intervalOptCost_of_le w le_rfl, splitTreeCost]
  | @split i j k l r hik hkj _ _ ihl ihr =>
    calc intervalOptCost w i j
        ≤ w i k j + intervalOptCost w i k + intervalOptCost w k j :=
          intervalOptCost_le w (mem_Ioo.2 ⟨hik, hkj⟩)
      _ ≤ w i k j + splitTreeCost w i k l + splitTreeCost w k j r :=
          add_le_add (add_le_add le_rfl ihl) ihr
      _ = splitTreeCost w i j (.node k l r) := rfl

/-- **Optimality of the `k`-dependent interval recurrence**: for `i < j`, `intervalOptCost w i j`
is the least cost over all split trees on `[i, j]`, attained by `intervalOptTree w i j`. -/
theorem isLeast_intervalOptCost (w : ℕ → ℕ → ℕ → β) {i j : ℕ} (hij : i < j) :
    IsLeast {c | ∃ t, IsSplitTree i j t ∧ splitTreeCost w i j t = c} (intervalOptCost w i j) :=
  ⟨⟨intervalOptTree w i j, isSplitTree_intervalOptTree w hij, splitTreeCost_intervalOptTree w hij⟩,
    fun _ ⟨_, ht, hc⟩ => hc ▸ intervalOptCost_le_splitTreeCost w ht⟩

/-- **Specialization to `OptimalBST.optCost`**: for a `k`-independent interval weight,
`intervalOptCost` recovers `OptimalBST.optCost` with the right endpoint shifted by one. -/
theorem intervalOptCost_eq_optimalBST (w : ℕ → ℕ → β) (i j : ℕ) :
    intervalOptCost (fun a _ b => w a (b - 1)) i j = OptimalBST.optCost w i (j - 1) := by
  generalize hd : j - i = d
  induction d using Nat.strong_induction_on generalizing i j with
  | _ d ih =>
    by_cases h : i + 1 < j
    · have hij' : i < j - 1 := by omega
      rw [intervalOptCost_eq _ h, OptimalBST.optCost_eq w hij']
      have hset : Ioo i j = Ioc i (j - 1) := by
        ext k; simp only [mem_Ioo, mem_Ioc]; omega
      refine le_antisymm ?_ ?_
      · obtain ⟨k, hk, hkeq⟩ := exists_mem_eq_inf' (nonempty_Ioc.2 hij')
          (OptimalBST.splitCost w i (j - 1))
        rw [hkeq]
        have hk' : k ∈ Ioo i j := hset.symm ▸ hk
        have hkm := mem_Ioo.1 hk'
        calc (Ioo i j).inf' ⟨i + 1, mem_Ioo.2 ⟨Nat.lt_succ_self i, h⟩⟩ _
            ≤ w i (j - 1) + intervalOptCost (fun a _ b => w a (b - 1)) i k +
                intervalOptCost (fun a _ b => w a (b - 1)) k j := inf'_le _ hk'
          _ = w i (j - 1) + (OptimalBST.optCost w i (k - 1) +
                OptimalBST.optCost w k (j - 1)) := by
              rw [ih (k - i) (by omega) i k rfl, ih (j - k) (by omega) k j rfl, add_assoc]
          _ = w i (j - 1) + OptimalBST.splitCost w i (j - 1) k := rfl
      · refine le_inf' _ _ fun k hk => ?_
        have hkm := mem_Ioo.1 hk
        have hk' : k ∈ Ioc i (j - 1) := hset ▸ hk
        rw [intervalSplitCost, ih (k - i) (by omega) i k rfl, ih (j - k) (by omega) k j rfl,
          add_assoc]
        exact add_le_add le_rfl (inf'_le (OptimalBST.splitCost w i (j - 1)) hk')
    · rw [intervalOptCost_of_le _ (by omega), OptimalBST.optCost_of_le w (by omega)]

end Ordered

/-! ### Bottom-up cubic dynamic program -/

/-- Candidate split cost for `[i, j]` at `k`, read from a dynamic-programming table `T`. -/
@[expose] def intervalCand (w : ℕ → ℕ → ℕ → β) (T : Table β) (i j k : ℕ) : β :=
  w i k j + (T i k).cost + (T k j).cost

/-- Fill the diagonal of intervals `[i, i + d]` (`d ≥ 2`, `i + d ≤ n`), reading only `T`. -/
@[expose] def intervalDiag (w : ℕ → ℕ → ℕ → β) (n d : ℕ) (T : Table β) : Table β :=
  (List.range (n + 1 - d)).foldl
    (fun U i => setCell d U i (scan (intervalCand w T i (i + d)) (i + 1) (i + d - 1))) T

/-- The bottom-up table after filling diagonals up to length `d`. -/
@[expose] def intervalTable (w : ℕ → ℕ → ℕ → β) (n : ℕ) : ℕ → Table β
  | 0 => fun _ _ => ⟨0, 0⟩
  | 1 => fun _ _ => ⟨0, 0⟩
  | d + 2 => intervalDiag w n (d + 2) (intervalTable w n (d + 1))

/-- Bottom-up cubic dynamic program computing the optimal cost and an attaining split tree on
`[0, n]`. -/
@[expose] def intervalDP (w : ℕ → ℕ → ℕ → β) (n : ℕ) : Solution β :=
  let T := intervalTable w n n
  ⟨(T 0 n).cost, buildSplitTree (fun i j => (T i j).root) n 0 n⟩

private def TableAgrees (w : ℕ → ℕ → ℕ → β) (n d : ℕ) (T : Table β) : Prop :=
  ∀ a b, b ≤ n → b - a ≤ d → T a b = ⟨intervalOptCost w a b, intervalOptSplit w a b⟩

private theorem intervalCell_eq_opt {w : ℕ → ℕ → ℕ → β} {n d : ℕ} {T : Table β}
    (hT : TableAgrees w n (d + 1) T) {i : ℕ} (hj : i + (d + 2) ≤ n) :
    scan (intervalCand w T i (i + (d + 2))) (i + 1) (i + (d + 2) - 1) =
      ⟨intervalOptCost w i (i + (d + 2)), intervalOptSplit w i (i + (d + 2))⟩ := by
  set j := i + (d + 2)
  have hij : i + 1 < j := by omega
  have hcand (k : ℕ) (hk₁ : i + 1 ≤ k) (hk₂ : k ≤ j - 1) :
      intervalCand w T i j k = intervalSplitCost w i j k := by
    rw [intervalCand, intervalSplitCost,
      hT i k (by omega) (by omega), hT k j hj (by omega)]
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ :=
    scanInv_scan (intervalCand w T i j) (lo := i + 1) (hi := j - 1) (by omega)
  set e := scan (intervalCand w T i j) (i + 1) (j - 1)
  have hopt := mem_Ioo.1 (intervalOptSplit_mem w hij)
  have her : e.root ∈ Ioo i j := mem_Ioo.2 ⟨by omega, by omega⟩
  have hecost : e.cost = intervalSplitCost w i j e.root :=
    e₃.trans (hcand _ e₁ e₂)
  have hmin : ∀ k ∈ Ioo i j,
      intervalSplitCost w i j e.root ≤ intervalSplitCost w i j k := fun k hk => by
    calc intervalSplitCost w i j e.root = e.cost := hecost.symm
      _ ≤ intervalCand w T i j (intervalOptSplit w i j) := e₄ _ (by omega) (by omega)
      _ = intervalSplitCost w i j (intervalOptSplit w i j) := hcand _ (by omega) (by omega)
      _ ≤ intervalSplitCost w i j k := (intervalOptSplit_spec w hij).2 k hk
  have heq : e.root = intervalOptSplit w i j := by
    refine le_antisymm (le_intervalOptSplit w her hmin) (not_lt.1 fun hlt => ?_)
    have hlt' : intervalSplitCost w i j e.root <
        intervalSplitCost w i j (intervalOptSplit w i j) := by
      rw [← hecost, ← hcand _ (by omega) (by omega)]
      exact e₅ _ hlt (by omega)
    exact hlt'.not_ge ((intervalOptSplit_spec w hij).2 e.root her)
  exact Entry.ext (by rw [intervalOptCost_eq_optSplit w hij, ← heq, hecost]) heq

private theorem agrees_intervalTable (w : ℕ → ℕ → ℕ → β) (n : ℕ) :
    ∀ d, TableAgrees w n d (intervalTable w n d)
  | 0 => fun a b _ hab => by
    rw [intervalTable, intervalOptCost_of_le w (by omega), intervalOptSplit_of_le w (by omega)]
  | 1 => fun a b _ hab => by
    rw [intervalTable, intervalOptCost_of_le w (by omega), intervalOptSplit_of_le w (by omega)]
  | d + 2 => by
    have hprev := agrees_intervalTable w n (d + 1)
    intro a b hb hab
    rw [intervalTable, intervalDiag, foldl_setCell]
    split_ifs with h
    · obtain ⟨ha, rfl⟩ := h
      rw [List.mem_range] at ha
      exact intervalCell_eq_opt hprev (by omega)
    · exact hprev a b hb (not_lt.1 fun hc => h ⟨List.mem_range.2 (by omega), by omega⟩)

/-- **Correctness of the bottom-up interval DP**: `intervalDP w n` computes `intervalOptCost w 0 n`
and `intervalOptTree w 0 n`. -/
theorem intervalDP_eq (w : ℕ → ℕ → ℕ → β) (n : ℕ) :
    intervalDP w n = ⟨intervalOptCost w 0 n, intervalOptTree w 0 n⟩ := by
  have hT := agrees_intervalTable w n n
  have hR : ∀ a b, 0 ≤ a → a + 1 < b → b ≤ n →
      (intervalTable w n n a b).root = intervalOptSplit w a b :=
    fun a b _ _ hb => congrArg Entry.root (hT a b hb ((Nat.sub_le b a).trans hb))
  rw [intervalDP]
  dsimp only
  rw [hT 0 n le_rfl le_rfl, intervalOptTree, Nat.sub_zero,
    buildSplitTree_congr hR fun a b ha hab hb => hR a b ha hab hb ▸ intervalOptSplit_mem w hab]

end Recurrence

/-! ### Client 1: Matrix-chain multiplication (CLRS Section 15.2) -/

/-- Scalar-multiplication cost of multiplying a `dims i × dims k` matrix by a
`dims k × dims j` matrix. -/
@[expose] def matrixChainWeight (dims : ℕ → ℕ) (i k j : ℕ) : ℕ :=
  dims i * dims k * dims j

/-- **Optimality of matrix-chain multiplication** ([CLRS2009], Section 15.2): for a chain of
matrices `A_{i + 1}, …, A_j` where `Aₜ` has dimensions `dims (t - 1) × dims t`, the interval
recurrence `intervalOptCost (matrixChainWeight dims) i j` is the least scalar-multiplication cost
over all full parenthesizations (`IsSplitTree i j`). -/
theorem isLeast_matrixChainCost (dims : ℕ → ℕ) {i j : ℕ} (hij : i < j) :
    IsLeast {c | ∃ t, IsSplitTree i j t ∧ splitTreeCost (matrixChainWeight dims) i j t = c}
      (intervalOptCost (matrixChainWeight dims) i j) :=
  isLeast_intervalOptCost (matrixChainWeight dims) hij

/-! ### Client 2: Optimal polygon triangulation -/

/-- A triangle `(a, b, c)` in a triangulation of a convex polygon with ordered vertices
`a < b < c`. -/
@[ext]
structure Triangle where
  /-- First vertex index. -/
  a : ℕ
  /-- Apex (middle) vertex index. -/
  b : ℕ
  /-- Last vertex index. -/
  c : ℕ
  deriving DecidableEq

/-- The list of triangles in the triangulation represented by split tree `t` on vertices
`i, …, j`: each internal split of `[a, b]` at `k` produces triangle `⟨a, k, b⟩`. -/
@[expose] def triangles : ℕ → ℕ → BinaryTree ℕ → List Triangle
  | _, _, .nil => []
  | i, j, .node k l r => ⟨i, k, j⟩ :: (triangles i k l ++ triangles k j r)

/-- An internal chord `(u, v)` (`u + 1 < v`) of a convex polygon triangulation. -/
@[ext]
structure Chord where
  /-- Smaller endpoint index. -/
  u : ℕ
  /-- Larger endpoint index. -/
  v : ℕ
  deriving DecidableEq

/-- Two chords `(u₁, v₁)` and `(u₂, v₂)` cross if their endpoints alternate strictly in cyclic
order. -/
@[expose] def ChordsCross (e₁ e₂ : Chord) : Prop :=
  (e₁.u < e₂.u ∧ e₂.u < e₁.v ∧ e₁.v < e₂.v) ∨ (e₂.u < e₁.u ∧ e₁.u < e₂.v ∧ e₂.v < e₁.v)

/-- The internal diagonals (chords strictly separating non-adjacent vertices) of the triangulation
represented by split tree `t` on vertices `i, …, j`. -/
@[expose] def diagonals : ℕ → ℕ → BinaryTree ℕ → List Chord
  | _, _, .nil => []
  | i, j, .node k l r =>
    (if i + 1 < k then [⟨i, k⟩] else []) ++ (if k + 1 < j then [⟨k, j⟩] else []) ++
      diagonals i k l ++ diagonals k j r

/-- A convex `(j - i + 1)`-gon triangulates into exactly `j - i - 1` triangles. -/
theorem length_triangles {i j : ℕ} {t : BinaryTree ℕ} (h : IsSplitTree i j t) :
    (triangles i j t).length = j - i - 1 := by
  induction h with
  | leaf i => simp only [triangles, List.length_nil]; omega
  | @split i j k l r hik hkj _ _ ihl ihr =>
    simp only [triangles, List.length_cons, List.length_append, ihl, ihr]
    omega

/-- Every triangle of a split tree on `[i, j]` has strictly ordered vertices inside `[i, j]`. -/
theorem mem_triangles_bounds {i j : ℕ} {t : BinaryTree ℕ} (h : IsSplitTree i j t)
    {T : Triangle} (hT : T ∈ triangles i j t) :
    i ≤ T.a ∧ T.a < T.b ∧ T.b < T.c ∧ T.c ≤ j := by
  induction h with
  | leaf _ => exact absurd hT List.not_mem_nil
  | @split i j k l r hik hkj _ _ ihl ihr =>
    simp only [triangles, List.mem_cons, List.mem_append] at hT
    rcases hT with rfl | hl | hr
    · exact ⟨le_rfl, hik, hkj, le_rfl⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ihl hl
      exact ⟨h1, h2, h3, by omega⟩
    · obtain ⟨h1, h2, h3, h4⟩ := ihr hr
      exact ⟨by omega, h2, h3, h4⟩

/-- A convex `(j - i + 1)`-gon triangulation has `j - i - 2` internal diagonals. -/
theorem length_diagonals {i j : ℕ} {t : BinaryTree ℕ} (h : IsSplitTree i j t) :
    (diagonals i j t).length = j - i - 2 := by
  induction h with
  | leaf i => simp only [diagonals, List.length_nil]; omega
  | @split i j k l r hik hkj _ _ ihl ihr =>
    simp only [diagonals, List.length_append, ihl, ihr]
    split_ifs <;> simp only [List.length_cons, List.length_nil] <;> omega

/-- Every internal diagonal of a split tree on `[i, j]` connects non-adjacent vertices inside
`[i, j]`. -/
theorem mem_diagonals_bounds {i j : ℕ} {t : BinaryTree ℕ} (h : IsSplitTree i j t)
    {e : Chord} (he : e ∈ diagonals i j t) :
    i ≤ e.u ∧ e.u + 1 < e.v ∧ e.v ≤ j := by
  induction h with
  | leaf _ => exact absurd he List.not_mem_nil
  | @split i j k l r hik hkj _ _ ihl ihr =>
    simp only [diagonals, List.mem_append] at he
    rcases he with ((h1 | h2) | hl) | hr
    · split_ifs at h1 with hk
      · rw [List.mem_singleton.1 h1]; exact ⟨le_rfl, hk, hkj.le⟩
      · exact absurd h1 List.not_mem_nil
    · split_ifs at h2 with hk
      · rw [List.mem_singleton.1 h2]; exact ⟨hik.le, hk, le_rfl⟩
      · exact absurd h2 List.not_mem_nil
    · obtain ⟨a, b, c⟩ := ihl hl; exact ⟨a, b, c.trans hkj.le⟩
    · obtain ⟨a, b, c⟩ := ihr hr; exact ⟨hik.le.trans a, b, c⟩

/-- **Non-crossing property**: no two internal diagonals of a split-tree triangulation cross. -/
theorem diagonals_nonCrossing {i j : ℕ} {t : BinaryTree ℕ} (h : IsSplitTree i j t) :
    ∀ e₁ ∈ diagonals i j t, ∀ e₂ ∈ diagonals i j t, ¬ ChordsCross e₁ e₂ := by
  induction h with
  | leaf _ => intro _ he; exact absurd he List.not_mem_nil
  | @split i j k l r hik hkj hl hr ihl ihr =>
    intro e₁ he₁ e₂ he₂
    have hmem (e : Chord) (he : e ∈ diagonals i j (.node k l r)) :
        (e = ⟨i, k⟩) ∨ (e = ⟨k, j⟩) ∨ (e ∈ diagonals i k l) ∨ (e ∈ diagonals k j r) := by
      simp only [diagonals, List.mem_append] at he
      rcases he with ((h1 | h2) | h3) | h4
      · split_ifs at h1
        · exact Or.inl (List.mem_singleton.1 h1)
        · exact absurd h1 List.not_mem_nil
      · split_ifs at h2
        · exact Or.inr (Or.inl (List.mem_singleton.1 h2))
        · exact absurd h2 List.not_mem_nil
      · exact Or.inr (Or.inr (Or.inl h3))
      · exact Or.inr (Or.inr (Or.inr h4))
    have hboundsL {e : Chord} (he : e ∈ diagonals i k l) := mem_diagonals_bounds hl he
    have hboundsR {e : Chord} (he : e ∈ diagonals k j r) := mem_diagonals_bounds hr he
    rcases hmem e₁ he₁ with rfl | rfl | h1L | h1R <;>
      rcases hmem e₂ he₂ with rfl | rfl | h2L | h2R
    · simp only [ChordsCross]; omega
    · simp only [ChordsCross]; omega
    · have := hboundsL h2L; simp only [ChordsCross]; omega
    · have := hboundsR h2R; simp only [ChordsCross]; omega
    · simp only [ChordsCross]; omega
    · simp only [ChordsCross]; omega
    · have := hboundsL h2L; simp only [ChordsCross]; omega
    · have := hboundsR h2R; simp only [ChordsCross]; omega
    · have := hboundsL h1L; simp only [ChordsCross]; omega
    · have := hboundsL h1L; simp only [ChordsCross]; omega
    · exact ihl e₁ h1L e₂ h2L
    · have := hboundsL h1L; have := hboundsR h2R; simp only [ChordsCross]; omega
    · have := hboundsR h1R; simp only [ChordsCross]; omega
    · have := hboundsR h1R; simp only [ChordsCross]; omega
    · have := hboundsR h1R; have := hboundsL h2L; simp only [ChordsCross]; omega
    · exact ihr e₁ h1R e₂ h2R

section TriangulationCost

variable [AddCommMonoid β]

/-- Total weight of a polygon triangulation: the sum of triangle weights over `triangles i j t`. -/
@[expose] def triangulationCost (w : Triangle → β) (i j : ℕ) (t : BinaryTree ℕ) : β :=
  ((triangles i j t).map w).sum

theorem triangulationCost_eq_splitTreeCost (w : Triangle → β) (i j : ℕ) (t : BinaryTree ℕ) :
    triangulationCost w i j t = splitTreeCost (fun a b c => w ⟨a, b, c⟩) i j t := by
  induction t generalizing i j with
  | nil => rfl
  | node k l r ihl ihr =>
    simp only [triangulationCost, triangles, List.map_cons, List.map_append, List.sum_cons,
      List.sum_append, splitTreeCost]
    rw [← triangulationCost, ← triangulationCost, ihl, ihr, add_assoc]

/-- **Optimality of polygon triangulation**: for any triangle weight `w : Triangle → β`,
`intervalOptCost (fun a b c => w ⟨a, b, c⟩) i j` is the least triangulation weight over all
split-tree triangulations of the convex `(j - i + 1)`-gon on vertices `i, …, j`. -/
theorem isLeast_triangulationCost [LinearOrder β] [IsOrderedAddMonoid β] (w : Triangle → β)
    {i j : ℕ} (hij : i < j) :
    IsLeast {c | ∃ t, IsSplitTree i j t ∧ triangulationCost w i j t = c}
      (intervalOptCost (fun a b c => w ⟨a, b, c⟩) i j) := by
  simpa only [triangulationCost_eq_splitTreeCost] using
    isLeast_intervalOptCost (fun a b c => w ⟨a, b, c⟩) hij

end TriangulationCost

/-! ### Failure of quadrangle inequality and split monotonicity for matrix-chain multiplication -/

/-- Four-matrix counterexample dimensions `[1, 1, 2, 5, 1]`. -/
private def counterexampleDims (i : ℕ) : ℕ :=
  [1, 1, 2, 5, 1].getD i 0

/-- **Failure of Yao's quadrangle inequality and optimal-split monotonicity for matrix-chain
multiplication**: there exists a dimension chain whose optimal cost table violates
`OptimalBST.QuadrangleIneq` and whose unique optimal splits satisfy `K(0, 3) = 2 > 1 = K(0, 4)`,
so optimal split points are non-monotone under every tie-breaking rule. -/
theorem exists_matrixChain_not_quadrangleIneq_and_not_split_mono :
    ∃ dims : ℕ → ℕ,
      ¬ QuadrangleIneq (intervalOptCost (matrixChainWeight dims)) ∧
      ∀ k₁ ∈ Ioo 0 3,
        (∀ k' ∈ Ioo 0 3,
          intervalSplitCost (matrixChainWeight dims) 0 3 k₁ ≤
            intervalSplitCost (matrixChainWeight dims) 0 3 k') →
      ∀ k₂ ∈ Ioo 0 4,
        (∀ k' ∈ Ioo 0 4,
          intervalSplitCost (matrixChainWeight dims) 0 4 k₂ ≤
            intervalSplitCost (matrixChainWeight dims) 0 4 k') →
        k₂ < k₁ := by
  refine ⟨counterexampleDims, ?_, ?_⟩
  · intro hqi
    have h := hqi (show 0 ≤ 1 by decide) (show 1 ≤ 3 by decide) (show 3 ≤ 4 by decide)
    have hval :
        intervalOptCost (matrixChainWeight counterexampleDims) 0 3 = 12 ∧
        intervalOptCost (matrixChainWeight counterexampleDims) 1 4 = 12 ∧
        intervalOptCost (matrixChainWeight counterexampleDims) 0 4 = 13 ∧
        intervalOptCost (matrixChainWeight counterexampleDims) 1 3 = 10 := by decide
    omega
  · intro k₁ hk₁ hopt₁ k₂ hk₂ hopt₂
    have h1 := hopt₁ 2 (by decide)
    have h2 := hopt₂ 1 (by decide)
    have hk1_eq : k₁ = 2 := by
      have hm := mem_Ioo.1 hk₁
      have hc1 : intervalSplitCost (matrixChainWeight counterexampleDims) 0 3 1 = 15 := by decide
      have hc2 : intervalSplitCost (matrixChainWeight counterexampleDims) 0 3 2 = 12 := by decide
      have : k₁ = 1 ∨ k₁ = 2 := by omega
      rcases this with rfl | rfl <;> omega
    have hk2_eq : k₂ = 1 := by
      have hm := mem_Ioo.1 hk₂
      have hc1 : intervalSplitCost (matrixChainWeight counterexampleDims) 0 4 1 = 13 := by decide
      have hc2 : intervalSplitCost (matrixChainWeight counterexampleDims) 0 4 2 = 14 := by decide
      have hc3 : intervalSplitCost (matrixChainWeight counterexampleDims) 0 4 3 = 17 := by decide
      have : k₂ = 1 ∨ k₂ = 2 ∨ k₂ = 3 := by omega
      rcases this with rfl | rfl | rfl <;> omega
    omega

end Cslib.Algorithms.Lean.IntervalDP
