/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Data.Nat.Fib

/-!
# Pure AVL Euler-Tour Trees and HLT Hierarchy Bounds

Pure binary tree model `NodeTree` for an augmented AVL Euler-tour tree at a fixed HLT level,
together with AVL height balance (`NodeTree.Balanced`), Fibonacci-based logarithmic height bounds,
and binary-halving hierarchy arithmetic [HolmDeLichtenbergThorup2001] [CLRS2009].

## Main definitions

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.NodeTree`: binary tree of 1-based Euler-tour
  node IDs (`root`, `inorder`, `ht`, `size`, `vertCount`, `aggMask`, `Balanced`).

## Main results

* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.NodeTree.size_eq_length_inorder`: tree size
  equals inorder list length.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.NodeTree.ht_le_two_log_add_five`: every
  balanced AVL tree with at most `3 * n` nodes has height at most `2 * Nat.log 2 n + 5`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.NodeTree.ht_le_four_of_size_le_nine`: small
  balanced AVL trees (`size ≤ 9`) have height at most `4`.
* `Cslib.DataStructure.DynamicGraph.HolmConnectivity.hlt_binary_halving`,
  `hlt_level_succ_le_log2`: HLT component-halving and level-index bounds.

## Implementation notes

`NodeTree.ht_le_two_log_add_five` derives `Nat.fib (t.ht + 2) ≤ t.size + 1` by structural
induction on balanced trees using `Cslib.ForMathlib.Nat.fib_max_add_three_le`, then applies
`Cslib.ForMathlib.Nat.le_two_mul_log_of_fib_le` from `CslibFrontier.Foundations.Data.Nat.Fib`.

## References

* [J. Holm, K. de Lichtenberg, and M. Thorup, *Poly-Logarithmic Deterministic Fully-Dynamic
  Algorithms for Connectivity, Minimum Spanning Tree, 2-Edge, and Biconnectivity*, J. ACM
  48(4):723–760, 2001][HolmDeLichtenbergThorup2001]
* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  3rd ed., MIT Press, 2009][CLRS2009]
-/

public section

namespace Cslib.DataStructure.DynamicGraph.HolmConnectivity

open Cslib.ForMathlib.Nat (fib_max_add_three_le le_two_mul_log_of_fib_le)

/-- Pure binary tree of 1-based Euler-tour node IDs modeling one AVL tree at a fixed level. -/
inductive NodeTree where
  | nil : NodeTree
  | node (id : ℕ) (l r : NodeTree) : NodeTree
  deriving DecidableEq

/-- Root node ID of a `NodeTree`, or `0` for the empty tree. -/
@[expose] def NodeTree.root : NodeTree → ℕ
  | .nil => 0
  | .node x _ _ => x

/-- Inorder sequence of node IDs in a `NodeTree`. -/
@[expose] def NodeTree.inorder : NodeTree → List ℕ
  | .nil => []
  | .node x l r => l.inorder ++ [x] ++ r.inorder

/-- Height of a `NodeTree` (`0` for `.nil`). -/
@[expose] def NodeTree.ht : NodeTree → ℕ
  | .nil => 0
  | .node _ l r => max l.ht r.ht + 1

/-- Total number of nodes in a `NodeTree`. -/
@[expose] def NodeTree.size : NodeTree → ℕ
  | .nil => 0
  | .node _ l r => l.size + 1 + r.size

/-- Count of vertex representative nodes (`1 ≤ x ≤ n`) in a `NodeTree`. -/
@[expose] def NodeTree.vertCount (n : ℕ) : NodeTree → ℕ
  | .nil => 0
  | .node x l r => l.vertCount n + (if 1 ≤ x ∧ x ≤ n then 1 else 0) + r.vertCount n

/-- Bitwise-OR aggregate of per-node flags `own` across all nodes of a `NodeTree`. -/
@[expose] def NodeTree.aggMask (own : ℕ → ℕ) : NodeTree → ℕ
  | .nil => 0
  | .node x l r => l.aggMask own ||| own x ||| r.aggMask own

/-- Standard AVL height-balance invariant (`|h(l) - h(r)| ≤ 1` at every node). -/
@[expose] def NodeTree.Balanced : NodeTree → Prop
  | .nil => True
  | .node _ l r => l.Balanced ∧ r.Balanced ∧ l.ht ≤ r.ht + 1 ∧ r.ht ≤ l.ht + 1

/-- The node count of a `NodeTree` equals the length of its inorder traversal. -/
theorem NodeTree.size_eq_length_inorder (t : NodeTree) :
    t.size = t.inorder.length := by
  induction t with
  | nil => rfl
  | node x l r ihl ihr =>
    simp only [NodeTree.size, NodeTree.inorder, List.length_append, List.length_singleton, ihl, ihr]

/-- `NodeTree.aggMask` depends only on the values of `own` on nodes in `t.inorder`. -/
theorem NodeTree.aggMask_congr {own₁ own₂ : ℕ → ℕ} (t : NodeTree)
    (h : ∀ y ∈ t.inorder, own₁ y = own₂ y) :
    t.aggMask own₁ = t.aggMask own₂ := by
  induction t with
  | nil => rfl
  | node z tl tr ihtl ihtr =>
    simp only [NodeTree.aggMask]
    rw [ihtl (fun y hy => h y (by simp [NodeTree.inorder, hy])),
      h z (by simp [NodeTree.inorder]),
      ihtr (fun y hy => h y (by simp [NodeTree.inorder, hy]))]

/-- Fibonacci lower bound on the size of a balanced AVL `NodeTree`:
`Nat.fib (t.ht + 2) ≤ t.size + 1`. -/
private theorem NodeTree.fib_le_size_add_one :
    ∀ t : NodeTree, t.Balanced → Nat.fib (t.ht + 2) ≤ t.size + 1
  | .nil, _ => by decide
  | .node _ l r, ⟨hlb, hrb, hlr, hrl⟩ => by
    have hl := l.fib_le_size_add_one hlb
    have hr := r.fib_le_size_add_one hrb
    have hstep := fib_max_add_three_le hlr hrl
    simp only [NodeTree.size]
    change Nat.fib (max l.ht r.ht + 3) ≤ _
    omega

/-- Every balanced AVL `NodeTree` with at most `3 * n` nodes has height at most
`2 * Nat.log 2 n + 5`. -/
theorem NodeTree.ht_le_two_log_add_five {n : ℕ} {t : NodeTree}
    (hb : t.Balanced) (hsz : t.size ≤ 3 * n) :
    t.ht ≤ 2 * Nat.log 2 n + 5 := by
  have hfib : Nat.fib (t.ht + 2) ≤ 3 * n + 1 := (t.fib_le_size_add_one hb).trans (by omega)
  have hlog : t.ht ≤ 2 * Nat.log 2 (3 * n + 1) := le_two_mul_log_of_fib_le hfib
  cases n with
  | zero =>
    have h1 : Nat.log 2 (3 * 0 + 1) = 0 := by decide
    omega
  | succ m =>
    have hle : 3 * (m + 1) + 1 ≤ (m + 1) * 2 ^ 2 := by omega
    have h1 := Nat.log_mono_right (b := 2) hle
    have h2 : Nat.log 2 ((m + 1) * 2 ^ 2) = Nat.log 2 (m + 1) + 2 := by
      rw [pow_succ, pow_one, ← Nat.mul_assoc,
        Nat.log_mul_base (by decide) (by omega),
        Nat.log_mul_base (by decide) (by omega)]
    omega

/-- Any balanced AVL `NodeTree` of size at most `9` has height at most `4`. -/
theorem NodeTree.ht_le_four_of_size_le_nine {t : NodeTree}
    (hb : t.Balanced) (hsz : t.size ≤ 9) : t.ht ≤ 4 := by
  by_contra hgt
  have h7 : 7 ≤ t.ht + 2 := by omega
  have hfib : Nat.fib 7 ≤ t.size + 1 := (Nat.fib_mono h7).trans (t.fib_le_size_add_one hb)
  have h7val : Nat.fib 7 = 13 := by decide
  omega

/-- Binary halving ceiling in HLT: if `2 ^ ℓ * (a + b) ≤ n` and `a ≤ b`, then
`2 ^ (ℓ + 1) * a ≤ n`. -/
theorem hlt_binary_halving {n ℓ a b : ℕ}
    (hsum : 2 ^ ℓ * (a + b) ≤ n) (hle : a ≤ b) :
    2 ^ (ℓ + 1) * a ≤ n := by
  have h1 : 2 ^ (ℓ + 1) * a = 2 ^ ℓ * (a + a) := by
    rw [pow_succ]
    ring
  rw [h1]
  exact (Nat.mul_le_mul_left (2 ^ ℓ) (by omega : a + a ≤ a + b)).trans hsum

/-- Promotion level bound preventing `Nat.sub` underflow: if `2 ^ (ℓ + 1) * s ≤ n` and `0 < s`,
then `ℓ + 1 ≤ Nat.log 2 n`. -/
theorem hlt_level_succ_le_log2 {n ℓ s : ℕ}
    (hcap : 2 ^ (ℓ + 1) * s ≤ n) (hs : 0 < s) :
    ℓ + 1 ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by decide) ((Nat.le_mul_of_pos_right _ hs).trans hcap)

end Cslib.DataStructure.DynamicGraph.HolmConnectivity
