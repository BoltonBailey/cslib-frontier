/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Huffman.TwoQueue
public import CslibFrontier.Algorithms.Lean.OptimalBST.Basic

/-!
# Optimal Alphabetic Binary Trees, Optimal-BST Bridge, and Phase 2 Reconstruction

An *alphabetic binary tree* for a nonempty leaf sequence `xs : List α` is a full binary
`CodeTree α` whose left-to-right fringe satisfies `t.leaves = xs`. Unlike unconstrained Huffman
coding (which may permute leaves freely), alphabetic coding fixes the left-to-right leaf order.

This module provides:
1. **Alphabetic optimality (`IsAlphabeticOptimal`)** over `CodeTree α`.
2. **Exact bijection with `OptimalBST.IsBST`** (`toBST`, `ofBST`): alphabetic `CodeTree ℕ`s on
   `List.range (n + 1)` correspond bijectively to `OptimalBST.IsBST 0 n` with identical cost under
   zero internal key weights `p = fun _ => 0` (`treeCost_toBST`, `weightedPathLength_ofBST`), so
   minimum alphabetic cost equals `OptimalBST.optCost (OptimalBST.knuthWeight (fun _ => 0) q) 0 n`
   (`weightedPathLength_eq_optCost_of_isAlphabeticOptimal`) and an optimal alphabetic tree exists
   for every nonempty leaf sequence (`exists_isAlphabeticOptimal`).
3. **Strict separation from unconstrained Huffman coding**
   (`exists_huffman_strictly_lt_alphabetic`): on weights `[1, 2, 1]`, the optimal unconstrained
   Huffman tree achieves `weightedPathLength ≤ 6`, strictly smaller than `7` attained by every
   alphabetic tree on `[0, 1, 2]`.
4. **Phase 2 linear-step alphabetic reconstruction from leaf depths** (`buildFromDepths`): a
   stack-based left-to-right merge algorithm that reconstructs the unique alphabetic `CodeTree`
   with a given `(symbol, depth)` list whenever one exists (`buildFromDepths_eq_some_iff`), in
   exact `2 * ds.length - 1` `pushMerge` calls (`ds.length - 1` merges)
   (`buildFromDepths_steps_eq`).

## Main definitions

* `Cslib.Algorithms.Lean.Huffman.IsAlphabeticOptimal`: optimality among alphabetic `CodeTree`s
  preserving the left-to-right leaf list `xs`.
* `Cslib.Algorithms.Lean.Huffman.toBST`, `ofBST`: exact bijection between alphabetic `CodeTree`s
  and `OptimalBST.IsBST i j`.
* `Cslib.Algorithms.Lean.Huffman.buildFromDepths`: stack-based Phase 2 alphabetic tree
  reconstruction from `(symbol, depth)` pairs.
* `Cslib.Algorithms.Lean.Huffman.buildStackSteps`: exact `pushMerge` call count of Phase 2
  reconstruction.

## Main results

* `Cslib.Algorithms.Lean.Huffman.isBST_toBST`, `leaves_ofBST`, `ofBST_toBST`, `toBST_ofBST`:
  bijection between alphabetic `CodeTree ℕ`s and `OptimalBST.IsBST`.
* `Cslib.Algorithms.Lean.Huffman.treeCost_toBST`, `weightedPathLength_ofBST`,
  `weightedPathLength_eq_optCost_of_isAlphabeticOptimal`: exact cost equivalence with
  `OptimalBST.optCost` for zero internal key weights (`p = 0`).
* `Cslib.Algorithms.Lean.Huffman.CodeTree.weightedPathLength_map`: mapping leaf labels preserves
  `weightedPathLength` when weights agree along the map.
* `Cslib.Algorithms.Lean.Huffman.exists_isAlphabeticOptimal`: existence of an optimal alphabetic
  `CodeTree` for every nonempty leaf sequence.
* `Cslib.Algorithms.Lean.Huffman.exists_huffman_strictly_lt_alphabetic`: strict separation between
  unconstrained Huffman coding (`≤ 6`) and optimal alphabetic coding (`7`) on weights `[1, 2, 1]`.
* `Cslib.Algorithms.Lean.Huffman.buildFromDepths_eq_some_iff`: `buildFromDepths ds = some t` if and
  only if `t.leafDepths = ds`.
* `Cslib.Algorithms.Lean.Huffman.buildFromDepths_steps_eq`: exact linear `2 * ds.length - 1`
  `pushMerge` call count for Phase 2 reconstruction.

## References

* [GarsiaWachs1977] Adriano M. Garsia and Michelle L. Wachs, *A New Algorithm for Minimum Cost
  Binary Trees*, SIAM Journal on Computing 6(4), pp. 622–642, 1977.
* [Knuth1971] Donald E. Knuth, *Optimum Binary Search Trees*, Acta Informatica 1, pp. 14–25, 1971.
-/

public section

namespace Cslib.Algorithms.Lean.Huffman

open Cslib.Algorithms.Lean.OptimalBST

/-! ## Alphabetic optimality -/

/-- `t` is an optimal alphabetic binary code tree for leaf sequence `xs` and weight function `w`:
its left-to-right leaves are `xs`, and no `CodeTree` with leaves `xs` has smaller weighted external
path length. -/
@[expose] def IsAlphabeticOptimal {α β : Type*} [Add β] [Zero β] [LE β]
    (w : α → β) (xs : List α) (t : CodeTree α) : Prop :=
  t.leaves = xs ∧
    ∀ t' : CodeTree α, t'.leaves = xs → t.weightedPathLength w ≤ t'.weightedPathLength w

/-! ## Exact bijection with `OptimalBST.IsBST` for zero internal weights -/

/-- Convert any `CodeTree α` covering `j - i + 1` gaps starting at `i` into a `BinaryTree ℕ` whose
internal nodes carry the split keys `i + l.leaves.length`. -/
@[expose] def toBST {α : Type*} (i : ℕ) : CodeTree α → BinaryTree ℕ
  | .leaf _ => .nil
  | .branch l r =>
    let k := i + l.leaves.length
    .node k (toBST i l) (toBST k r)

/-- Convert a `BinaryTree ℕ` satisfying `OptimalBST.IsBST i j` into an alphabetic `CodeTree ℕ`
whose leaves are `List.range' i (j - i + 1)`. -/
@[expose] def ofBST : ℕ → BinaryTree ℕ → CodeTree ℕ
  | i, .nil => .leaf i
  | i, .node k l r => .branch (ofBST i l) (ofBST k r)

theorem isBST_toBST {α : Type*} {i j : ℕ} (hij : i ≤ j) {t : CodeTree α}
    (ht : t.leaves.length = j - i + 1) :
    IsBST i j (toBST i t) := by
  induction t generalizing i j with
  | leaf a => exact (show i = j by grind [CodeTree.leaves_leaf]) ▸ .nil i
  | branch l r ihl ihr =>
    have := l.one_le_length_leaves
    have := r.one_le_length_leaves
    simp only [CodeTree.leaves_branch, List.length_append] at ht
    exact .node (by omega) (by omega) (ihl (by omega) (by omega)) (ihr (by omega) (by omega))

theorem leaves_ofBST {i j : ℕ} {b : BinaryTree ℕ} (hb : IsBST i j b) :
    (ofBST i b).leaves = List.range' i (j - i + 1) := by
  induction hb with
  | nil i => simp [ofBST]
  | @node i j k l r hik hkj hl hr ihl ihr =>
    have h1 := hl.le
    have h2 := hr.le
    rw [ofBST, CodeTree.leaves_branch, ihl, ihr]
    simpa only [show i + (k - 1 - i + 1) = k by omega,
      show (k - 1 - i + 1) + (j - k + 1) = j - i + 1 by omega] using
      (List.range'_append_1 (s := i) (m := k - 1 - i + 1) (n := j - k + 1))

theorem ofBST_toBST {i m : ℕ} {t : CodeTree ℕ} (ht : t.leaves = List.range' i m) :
    ofBST i (toBST i t) = t := by
  induction t generalizing i m with
  | leaf a =>
    cases m with
    | zero => simp at ht
    | succ m =>
      simp only [CodeTree.leaves_leaf, List.range'_succ, List.cons.injEq] at ht
      exact congrArg CodeTree.leaf ht.1.symm
  | branch l r ihl ihr =>
    have hlen : l.leaves.length + r.leaves.length = m := by simpa using congrArg List.length ht
    rw [CodeTree.leaves_branch, ← hlen, ← List.range'_append_1] at ht
    obtain ⟨hl, hr⟩ := List.append_inj ht (by simp)
    simp only [toBST, ofBST, ihl hl, ihr hr]

theorem toBST_ofBST {i j : ℕ} {b : BinaryTree ℕ} (hb : IsBST i j b) :
    toBST i (ofBST i b) = b := by
  induction hb with
  | nil i => rfl
  | @node i j k l r hik hkj hl hr ihl ihr =>
    have := hl.le
    have hk : i + (ofBST i l).leaves.length = k := by simp [leaves_ofBST hl]; omega
    simp only [ofBST, toBST, hk, ihl, ihr]

private theorem treeCost_toBST_of_map {α β : Type*} [AddCommMonoid β]
    (w : α → β) (q : ℕ → β) {i j : ℕ} (hij : i ≤ j) {t : CodeTree α}
    (ht : t.leaves.map w = (List.range' i (j - i + 1)).map q) :
    treeCost (knuthWeight (fun _ => 0) q) i j (toBST i t) = t.weightedPathLength w := by
  induction t generalizing i j with
  | leaf a => rfl
  | branch l r ihl ihr =>
    have h1l := l.one_le_length_leaves
    have h1r := r.one_le_length_leaves
    have hlen : l.leaves.length + r.leaves.length = j - i + 1 := by
      simpa using congrArg List.length ht
    have ⟨hl, hr⟩ : l.leaves.map w = (List.range' i l.leaves.length).map q ∧
        r.leaves.map w = (List.range' (i + l.leaves.length) r.leaves.length).map q :=
      List.append_inj (by simpa [← hlen, ← List.range'_append_1] using ht) (by simp)
    have hkw : knuthWeight (fun _ => 0) q i j = (CodeTree.branch l r).weight w := by
      rw [knuthWeight, Finset.sum_const_zero, zero_add, CodeTree.weight_eq_sum_leaves, ht,
        ← List.sum_toFinset _ List.nodup_range']
      congr 1
      ext x
      simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Icc]
      omega
    rw [toBST, treeCost, hkw, CodeTree.weight_branch, CodeTree.weightedPathLength_branch,
      ihl (by omega) (by rwa [show i + l.leaves.length - 1 - i + 1 = l.leaves.length by omega]),
      ihr (by omega) (by rwa [show j - (i + l.leaves.length) + 1 = r.leaves.length by omega])]
    ac_rfl

/-- Exact cost identity: for zero internal key weights `p = fun _ => 0`, `OptimalBST.treeCost` of
`toBST i t` equals `t.weightedPathLength q`. -/
theorem treeCost_toBST {β : Type*} [AddCommMonoid β] (q : ℕ → β) {i j : ℕ} (hij : i ≤ j)
    {t : CodeTree ℕ} (ht : t.leaves = List.range' i (j - i + 1)) :
    treeCost (knuthWeight (fun _ => 0) q) i j (toBST i t) = t.weightedPathLength q :=
  treeCost_toBST_of_map q q hij (congrArg (List.map q) ht)

/-- Exact cost identity in the reverse direction: `OptimalBST.treeCost` of any `b` satisfying
`IsBST i j b` equals `(ofBST i b).weightedPathLength q`. -/
theorem weightedPathLength_ofBST {β : Type*} [AddCommMonoid β] (q : ℕ → β) {i j : ℕ}
    {b : BinaryTree ℕ} (hb : IsBST i j b) :
    (ofBST i b).weightedPathLength q = treeCost (knuthWeight (fun _ => 0) q) i j b := by
  rw [← treeCost_toBST q hb.le (leaves_ofBST hb), toBST_ofBST hb]

/-- Bridge to `OptimalBST.optCost`: any optimal alphabetic `CodeTree` on `List.range (n + 1)`
with leaf weights `q` attains exact cost `OptimalBST.optCost (knuthWeight (fun _ => 0) q) 0 n`. -/
theorem weightedPathLength_eq_optCost_of_isAlphabeticOptimal {β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    (q : ℕ → β) (n : ℕ) {t : CodeTree ℕ}
    (hopt : IsAlphabeticOptimal q (List.range (n + 1)) t) :
    t.weightedPathLength q = optCost (knuthWeight (fun _ => 0) q) 0 n := by
  have hr : List.range (n + 1) = List.range' 0 (n - 0 + 1) := by simp [List.range_eq_range']
  have hopt_tree := isBST_optTree (knuthWeight (fun _ => 0) q) (Nat.zero_le n)
  refine le_antisymm ?_ ?_
  · rw [← treeCost_optTree _ (Nat.zero_le n), ← weightedPathLength_ofBST q hopt_tree]
    exact hopt.2 _ (hr.symm ▸ leaves_ofBST hopt_tree)
  · rw [← treeCost_toBST q (Nat.zero_le n) (hr ▸ hopt.1)]
    exact optCost_le_treeCost _ (isBST_toBST (Nat.zero_le n) (by simp [hopt.1]))

/-- Mapping leaf symbols along `f` preserves `weightedPathLength` whenever `w₂ ∘ f = w₁`. -/
theorem CodeTree.weightedPathLength_map {α γ β : Type*} [Add β] [Zero β]
    {w₁ : α → β} {w₂ : γ → β} {f : α → γ} (t : CodeTree α) (hw : ∀ a, w₂ (f a) = w₁ a) :
    (t.map f).weightedPathLength w₂ = t.weightedPathLength w₁ := by
  induction t with
  | leaf a => rfl
  | branch l r ihl ihr =>
    simp [CodeTree.map, CodeTree.weightedPathLength_branch, CodeTree.weight_map _ hw, ihl, ihr]

/-- Existence of an optimal alphabetic `CodeTree` for every nonempty leaf sequence `xs`, obtained
by lifting `OptimalBST.optTree` through `ofBST`. -/
theorem exists_isAlphabeticOptimal {α β : Type*}
    [AddCommMonoid β] [LinearOrder β] [IsOrderedAddMonoid β]
    (w : α → β) {xs : List α} (hne : xs ≠ []) :
    ∃ t : CodeTree α, IsAlphabeticOptimal w xs t := by
  let n := xs.length - 1
  have hlen : n + 1 = xs.length := Nat.sub_add_cancel (List.length_pos_of_ne_nil hne)
  let f : ℕ → α := fun i => xs.getD i (xs.head hne)
  let q : ℕ → β := fun i => w (f i)
  have hb := isBST_optTree (knuthWeight (fun _ => 0) q) (Nat.zero_le n)
  have hmap : (List.range' 0 (n - 0 + 1)).map f = xs := by
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
    simp [f, List.getD_eq_getElem?_getD, hi₂]
  refine ⟨(ofBST 0 (optTree _ 0 n)).map f, by rw [CodeTree.leaves_map, leaves_ofBST hb, hmap],
    fun t' ht' => ?_⟩
  rw [CodeTree.weightedPathLength_map (w₁ := q) (f := f) _ (fun _ => rfl),
    weightedPathLength_ofBST q hb, treeCost_optTree _ (Nat.zero_le n),
    ← treeCost_toBST_of_map w q (Nat.zero_le n) (ht'.symm ▸ hmap ▸ List.map_map)]
  exact optCost_le_treeCost _ (isBST_toBST (Nat.zero_le n) (by simp [ht', hlen]))

/-! ## Strict separation from unconstrained Huffman coding -/

/-- **Strict separation between unconstrained Huffman coding and alphabetic coding**: on leaf order
`[0, 1, 2]` with weights `![1, 2, 1]`, the optimal unconstrained Huffman tree merges leaves `0` and
`2` first for `weightedPathLength ≤ 6` (in fact `= 6`), strictly less than `7` attained by every
alphabetic `CodeTree` with leaves `[0, 1, 2]`. -/
theorem exists_huffman_strictly_lt_alphabetic :
    let w : Fin 3 → ℕ := ![1, 2, 1]
    ∃ T_h : CodeTree (Fin 3),
      huffman w [0, 1, 2] = some T_h ∧
      T_h.weightedPathLength w ≤ 6 ∧
      ∀ T_a : CodeTree (Fin 3), T_a.leaves = [0, 1, 2] →
        T_h.weightedPathLength w < T_a.weightedPathLength w := by
  intro w
  obtain ⟨T_h, hT_h, _, _⟩ :=
    huffman_spec (w := w) (syms := [0, 1, 2]) (by decide) (fun _ _ => Nat.zero_le _)
  let T_wit : CodeTree (Fin 3) := .branch (.leaf 1) (.branch (.leaf 0) (.leaf 2))
  have hle : T_h.weightedPathLength w ≤ 6 :=
    (huffman_optimal (fun _ _ => Nat.zero_le _) hT_h T_wit (List.Perm.swap 0 1 [2])).trans_eq
      (by decide)
  refine ⟨T_h, hT_h, hle, fun T_a hleaves => ?_⟩
  let q : ℕ → ℕ := fun i => w (Fin.ofNat 3 i)
  have hopt : optCost (knuthWeight (fun _ => 0) q) 0 2 ≤ T_a.weightedPathLength w := by
    rw [← treeCost_toBST_of_map w q (Nat.zero_le 2) (hleaves ▸ by decide)]
    exact optCost_le_treeCost _ (isBST_toBST (Nat.zero_le 2) (by simp [hleaves]))
  have h7 : optCost (knuthWeight (fun _ => 0) q) 0 2 = 7 := by decide
  omega

/-! ## Phase 2: Linear-step stack reconstruction from `(symbol, depth)` pairs -/

/-- Push subtree `t` at target depth `d` onto the right-to-left reconstruction stack `st`,
repeatedly combining adjacent equal-depth siblings of positive depth. -/
private def pushMerge {α : Type*} :
    List (CodeTree α × ℕ) → CodeTree α → ℕ → List (CodeTree α × ℕ)
  | (t₁, d₁) :: st, t₂, d₂ =>
    if d₁ = d₂ ∧ 0 < d₂ then
      pushMerge st (.branch t₁ t₂) (d₂ - 1)
    else
      (t₂, d₂) :: (t₁, d₁) :: st
  | [], t₂, d₂ => [(t₂, d₂)]

/-- Final reconstruction stack after feeding all `(symbol, depth)` pairs `ds` left-to-right. -/
private def buildStack {α : Type*} (ds : List (α × ℕ)) : List (CodeTree α × ℕ) :=
  ds.foldl (fun st p => pushMerge st (.leaf p.1) p.2) []

/-- Phase 2 of Garsia–Wachs: reconstruct the unique alphabetic `CodeTree α` whose `leafDepths`
equals `ds`, or `none` if no such alphabetic tree exists. -/
def buildFromDepths {α : Type*} (ds : List (α × ℕ)) : Option (CodeTree α) :=
  match buildStack ds with
  | [(t, 0)] => some t
  | _ => none

/-- Exact number of `pushMerge` calls performed when pushing `(t, d)` onto `st` (1 initial push
plus 1 per sibling merge). -/
private def pushMergeSteps {α : Type*} :
    List (CodeTree α × ℕ) → CodeTree α → ℕ → ℕ
  | (t₁, d₁) :: st, t₂, d₂ =>
    if d₁ = d₂ ∧ 0 < d₂ then
      1 + pushMergeSteps st (.branch t₁ t₂) (d₂ - 1)
    else
      1
  | [], _, _ => 1

/-- Exact total number of `pushMerge` calls performed by Phase 2 stack reconstruction on `ds`. -/
def buildStackSteps {α : Type*} (ds : List (α × ℕ)) : ℕ :=
  (ds.foldl (fun (acc : List (CodeTree α × ℕ) × ℕ) p =>
    (pushMerge acc.1 (.leaf p.1) p.2, acc.2 + pushMergeSteps acc.1 (.leaf p.1) p.2)) ([], 0)).2

private def stackDepths {α : Type*} (st : List (CodeTree α × ℕ)) : List (α × ℕ) :=
  (st.reverse.map fun p => p.1.leafDepths.map fun q => (q.1, q.2 + p.2)).flatten

private theorem map_leafDepths_branch {α : Type*} (l r : CodeTree α) (k : ℕ) :
    ((CodeTree.branch l r).leafDepths.map fun q => (q.1, q.2 + k)) =
      (l.leafDepths.map fun q => (q.1, q.2 + (k + 1))) ++
        (r.leafDepths.map fun q => (q.1, q.2 + (k + 1))) := by
  simp [CodeTree.leafDepths, Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

private theorem stackDepths_pushMerge {α : Type*} (st : List (CodeTree α × ℕ))
    (t : CodeTree α) (d : ℕ) :
    stackDepths (pushMerge st t d) =
      stackDepths st ++ t.leafDepths.map fun q => (q.1, q.2 + d) := by
  fun_induction pushMerge st t d with
  | case1 t₁ d₁ st t₂ d₂ h ih =>
    rw [ih, map_leafDepths_branch, Nat.sub_add_cancel h.2, h.1, ← List.append_assoc]
    simp [stackDepths]
  | case2 => simp [stackDepths]
  | case3 => simp [stackDepths]

private theorem stackDepths_foldl_pushMerge {α : Type*} (ds : List (α × ℕ))
    (st : List (CodeTree α × ℕ)) :
    stackDepths (ds.foldl (fun s p => pushMerge s (.leaf p.1) p.2) st) =
      stackDepths st ++ ds := by
  induction ds generalizing st with
  | nil => simp
  | cons p ds ih => simp [ih, stackDepths_pushMerge, CodeTree.leafDepths]

private theorem foldl_pushMerge_leafDepths {α : Type*} (t : CodeTree α)
    (k : ℕ) (st : List (CodeTree α × ℕ)) (hst : ∀ p ∈ st.head?, p.2 ≤ k) :
    (t.leafDepths.map fun p => (p.1, p.2 + k)).foldl
      (fun s p => pushMerge s (.leaf p.1) p.2) st = pushMerge st t k := by
  induction t generalizing k st with
  | leaf a => simp [CodeTree.leafDepths]
  | branch l r ihl ihr =>
    have hpush : pushMerge st l (k + 1) = (l, k + 1) :: st := by cases st <;> grind [pushMerge]
    rw [map_leafDepths_branch, List.foldl_append,
      ihl (k + 1) st (fun p hp => Nat.le_succ_of_le (hst p hp)), hpush,
      ihr (k + 1) _ (by simp)]
    simp [pushMerge]

private theorem buildStack_eq_of_buildFromDepths {α : Type*} {ds : List (α × ℕ)} {t : CodeTree α}
    (h : buildFromDepths ds = some t) : buildStack ds = [(t, 0)] := by
  unfold buildFromDepths at h
  split at h <;> simp_all

/-- **Exact characterization of Phase 2 reconstruction**: `buildFromDepths ds = some t` if and only
if `t.leafDepths = ds`. In particular, whenever an alphabetic `CodeTree` with depth list `ds`
exists, `buildFromDepths` recovers it uniquely. -/
theorem buildFromDepths_eq_some_iff {α : Type*} {ds : List (α × ℕ)} {t : CodeTree α} :
    buildFromDepths ds = some t ↔ t.leafDepths = ds := by
  refine ⟨fun h => ?_, ?_⟩
  · have hsd : stackDepths (buildStack ds) = stackDepths [] ++ ds :=
      stackDepths_foldl_pushMerge ds []
    rw [buildStack_eq_of_buildFromDepths h] at hsd
    simpa [stackDepths] using hsd
  · rintro rfl
    have hfold := foldl_pushMerge_leafDepths t 0 [] (by simp)
    simp_all [buildFromDepths, buildStack, pushMerge]

private theorem pushMergeSteps_add_length {α : Type*} (st : List (CodeTree α × ℕ))
    (t : CodeTree α) (d : ℕ) :
    pushMergeSteps st t d + (pushMerge st t d).length = st.length + 2 := by
  fun_induction pushMerge st t d <;> grind [pushMergeSteps]

private theorem foldl_buildStackSteps_spec {α : Type*} (ds : List (α × ℕ))
    (st : List (CodeTree α × ℕ)) (c : ℕ) :
    let res := ds.foldl (fun (acc : List (CodeTree α × ℕ) × ℕ) p =>
      (pushMerge acc.1 (.leaf p.1) p.2, acc.2 + pushMergeSteps acc.1 (.leaf p.1) p.2)) (st, c)
    res.1 = ds.foldl (fun s p => pushMerge s (.leaf p.1) p.2) st ∧
      res.2 + res.1.length = c + st.length + 2 * ds.length := by
  induction ds generalizing st c with
  | nil => simp
  | cons p ds ih =>
    obtain ⟨h1, h2⟩ := ih (pushMerge st (.leaf p.1) p.2) (c + pushMergeSteps st (.leaf p.1) p.2)
    have := pushMergeSteps_add_length st (.leaf p.1) p.2
    exact ⟨h1, by grind⟩

/-- When `buildFromDepths ds = some t`, Phase 2 terminates with a singleton stack `[(t, 0)]` after
exact `2 * ds.length - 1` calls to `pushMerge` (`ds.length` leaf pushes and `ds.length - 1`
sibling merges). -/
theorem buildFromDepths_steps_eq {α : Type*} {ds : List (α × ℕ)} {t : CodeTree α}
    (h : buildFromDepths ds = some t) :
    buildStackSteps ds = 2 * ds.length - 1 := by
  obtain ⟨h1, h2⟩ := foldl_buildStackSteps_spec ds [] 0
  have hst := buildStack_eq_of_buildFromDepths h
  grind [buildStackSteps, buildStack]

end Cslib.Algorithms.Lean.Huffman
