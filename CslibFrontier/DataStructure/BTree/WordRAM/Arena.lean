/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Copy
public import CslibFrontier.DataStructure.BTree.Height
public import CslibFrontier.DataStructure.BTree.Lookup
public import Mathlib.Order.Interval.Finset.Nat

import CslibFrontier.Tactic.NatFarkas

/-!
# Flat Word-RAM Arena Representation and Split/Insert Operations for Classic B-Trees

Pure memory-layout geometry, deterministic `BTree ℕ ℕ` decoding (`readTree`, `readNodeSet`), node
validity and key-order predicates (`ValidNode`, `SortedNode`), and index-level correctness of
proactive top-down node splitting (`memSplitRoot`, `memSplitChild`) and leaf/internal updates
(`memOverwriteVal`, `memInsertLeaf`) on a flat Word-RAM word array `mem : ℕ → ℕ`, following
[CLRS2009], Section 18.2.

## Arena layout at `base` and minimum degree `t ≥ 2`

* Header (`[base, base + 2)`):
  - `mem base`: root node index `root` (`0`-based when `mem (base + 1) > 0`).
  - `mem (base + 1)`: allocated node count `cnt` (`0` denotes the empty B-tree `.leaf`).
* Node `u` (`0 ≤ u < cnt`) occupies `nodeStride t = 6 * t` words at
  `nodeAddr base t u = base + 2 + u * (6 * t)`:
  - `+ 0`: `isLeaf` (`1` for leaf, `0` for internal node).
  - `+ 1`: `numKeys` (`m`, with `1 ≤ m ≤ 2 * t - 1`).
  - `+ 2 + i` (`0 ≤ i < 2 * t - 1`): `key[i]`.
  - `+ (2 * t + 1) + i` (`0 ≤ i < 2 * t - 1`): `val[i]`.
  - `+ 4 * t + j` (`0 ≤ j < 2 * t`): `child[j]` (`0`-based child node index when `isLeaf = 0`).

## Main definitions

* `BTree.WordRAM.nodeStride`, `BTree.WordRAM.nodeAddr`, `BTree.WordRAM.arenaWords`: arena address
  arithmetic.
* `BTree.WordRAM.leafFlag`, `BTree.WordRAM.numKeys`, `BTree.WordRAM.keyAt`,
  `BTree.WordRAM.valAt`, `BTree.WordRAM.childAt`: node field accessors on `mem : ℕ → ℕ`.
* `BTree.WordRAM.readTree`, `BTree.WordRAM.readNodeSet`: deterministic decoding of a `BTree ℕ ℕ`
  and its allocated node-index set from `(levelsBelow, base, t, mem, u)`.
* `BTree.WordRAM.ValidNode`, `BTree.WordRAM.SortedNode`: structural and strict key-order
  predicates on an allocated subtree.
* `BTree.WordRAM.slotCount`: within-node strict lower-key count computed by a counting loop.
* `BTree.WordRAM.shiftArrRight`: backward-shift memory transformer.
* `BTree.WordRAM.memInitSingle`, `BTree.WordRAM.memOverwriteVal`,
  `BTree.WordRAM.memInsertLeaf`, `BTree.WordRAM.memCopyUpper`, `BTree.WordRAM.memSplitRoot`,
  `BTree.WordRAM.memSplitChild`: pure memory transformers mirrored by the Word-RAM machine code.

## Main results

* `BTree.WordRAM.ValidNode.congr_mem`, `BTree.WordRAM.SortedNode.congr_mem`: disjoint-node memory
  framing for `ValidNode`, `SortedNode`, `readTree`, and `readNodeSet`.
* `BTree.WordRAM.SortedNode.isSortedAssoc`, `BTree.WordRAM.ValidNode.isWF`: any valid sorted node
  at `2 ≤ t` decodes to a well-formed `BTree.IsWF t` tree of height `l + 1`.
* `BTree.WordRAM.slotCount_spec`, `BTree.WordRAM.lookup_readTree_eq_some`,
  `BTree.WordRAM.lookup_readTree_leaf_none`, `BTree.WordRAM.lookup_readTree_succ_eq_child`:
  within-node search bounds and single-level reduction of `BTree.lookup`.
* `BTree.WordRAM.memSplitRoot_spec`, `BTree.WordRAM.memSplitChild_spec`: splitting a full
  (`2 * t - 1`-key) root or child preserves `ValidNode`, `SortedNode`, and exact `toList` while
  leaving `(t - 1)`-key halves.
* `BTree.WordRAM.memOverwriteVal_spec`, `BTree.WordRAM.memInsertLeaf_spec`,
  `BTree.WordRAM.childInsert_spec`: key overwrite, leaf shift-insertion, and recursive child
  insertion realize `Cslib.SortedAssoc.insert`.

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, *Introduction to Algorithms*,
  Section 18.2][CLRS2009]
-/

public section

namespace Cslib.DataStructure.BTree.WordRAM

open Cslib.DataStructure Cslib.WordRAM

/-! ## 1. Address geometry and field accessors -/

/-- Words per allocated B-tree node at minimum degree `t`. -/
@[expose] def nodeStride (t : ℕ) : ℕ := 6 * t

/-- Starting word address of `0`-based node `u` in an arena at `base` of minimum degree `t`. -/
@[expose] def nodeAddr (base t u : ℕ) : ℕ := base + 2 + u * nodeStride t

/-- Total word footprint of an arena with capacity `capNodes` at minimum degree `t`. -/
@[expose] def arenaWords (t capNodes : ℕ) : ℕ := 2 + capNodes * nodeStride t

theorem nodeAddr_lt_arena {base t u o capNodes : ℕ} (hu : u < capNodes) (ho : o < nodeStride t) :
    nodeAddr base t u + o < base + arenaWords t capNodes := by
  have hmul : (u + 1) * nodeStride t ≤ capNodes * nodeStride t := Nat.mul_le_mul_right _ hu
  rw [Nat.add_mul, Nat.one_mul] at hmul
  unfold nodeAddr arenaWords
  nat_farkas

theorem base_lt_nodeAddr (base t u o : ℕ) : base + 1 < nodeAddr base t u + o :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))

theorem nodeAddr_sep (base t : ℕ) {u v : ℕ} (huv : u ≠ v) :
    nodeAddr base t u + nodeStride t ≤ nodeAddr base t v ∨
      nodeAddr base t v + nodeStride t ≤ nodeAddr base t u := by
  wlog hlt : u < v generalizing u v
  · exact (this huv.symm (by nat_farkas)).symm
  left
  have hmul : (u + 1) * nodeStride t ≤ v * nodeStride t := Nat.mul_le_mul_right _ hlt
  rw [Nat.add_mul, Nat.one_mul] at hmul
  unfold nodeAddr
  nat_farkas

theorem nodeAddr_disjoint {base t u v o₁ o₂ : ℕ} (huv : u ≠ v)
    (ho₁ : o₁ < nodeStride t) (ho₂ : o₂ < nodeStride t) :
    nodeAddr base t u + o₁ ≠ nodeAddr base t v + o₂ := by
  rcases nodeAddr_sep base t huv with h | h <;> nat_farkas

private theorem nodeAddr_outside {base t w u o : ℕ} (hwu : w ≠ u) (ho : o < nodeStride t) :
    nodeAddr base t w + o < nodeAddr base t u ∨
      nodeAddr base t u + nodeStride t ≤ nodeAddr base t w + o :=
  (nodeAddr_sep base t hwu).imp (fun _ => by nat_farkas) fun _ => by nat_farkas

/-- Leaf flag (`1` = leaf, `0` = internal) of node `u`. -/
@[expose] def leafFlag (base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) : ℕ :=
  mem (nodeAddr base t u)

/-- Stored key count `m` of node `u`. -/
@[expose] def numKeys (base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) : ℕ :=
  mem (nodeAddr base t u + 1)

/-- `i`-th stored key of node `u`. -/
@[expose] def keyAt (base t : ℕ) (mem : ℕ → ℕ) (u i : ℕ) : ℕ :=
  mem (nodeAddr base t u + 2 + i)

/-- `i`-th stored value of node `u`. -/
@[expose] def valAt (base t : ℕ) (mem : ℕ → ℕ) (u i : ℕ) : ℕ :=
  mem (nodeAddr base t u + (2 * t + 1) + i)

/-- `j`-th child node index of internal node `u`. -/
@[expose] def childAt (base t : ℕ) (mem : ℕ → ℕ) (u j : ℕ) : ℕ :=
  mem (nodeAddr base t u + 4 * t + j)

/-! ## 2. Deterministic tree & node-set decoding -/

/-- Deterministically decode a `BTree ℕ ℕ` of height `l + 1` rooted at node `u`. -/
def readTree : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ → BTree ℕ ℕ
  | 0, base, t, mem, u =>
    let m := numKeys base t mem u
    .node .leaf (List.ofFn fun i : Fin m =>
      (keyAt base t mem u i.val, valAt base t mem u i.val, .leaf))
  | l + 1, base, t, mem, u =>
    let m := numKeys base t mem u
    let first := readTree l base t mem (childAt base t mem u 0)
    .node first (List.ofFn fun i : Fin m =>
      (keyAt base t mem u i.val, valAt base t mem u i.val,
        readTree l base t mem (childAt base t mem u (i.val + 1))))

/-- Set of allocated node indices visited when decoding `readTree l base t mem u`. -/
def readNodeSet : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ → Finset ℕ
  | 0, _, _, _, u => {u}
  | l + 1, base, t, mem, u =>
    let m := numKeys base t mem u
    insert u ((Finset.univ : Finset (Fin (m + 1))).biUnion fun j =>
      readNodeSet l base t mem (childAt base t mem u j.val))

@[simp] theorem readNodeSet_zero (base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) :
    readNodeSet 0 base t mem u = {u} := by
  simp [readNodeSet]

theorem self_mem_readNodeSet (l base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) :
    u ∈ readNodeSet l base t mem u := by
  cases l <;> simp [readNodeSet]

theorem child_subset_readNodeSet (l base t : ℕ) (mem : ℕ → ℕ) (u j : ℕ)
    (hj : j < numKeys base t mem u + 1) :
    readNodeSet l base t mem (childAt base t mem u j) ⊆ readNodeSet (l + 1) base t mem u :=
  fun _ hx => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨⟨j, hj⟩, Finset.mem_univ _, hx⟩)

private theorem mem_readNodeSet_succ {l base t : ℕ} {mem : ℕ → ℕ} {u x : ℕ} :
    x ∈ readNodeSet (l + 1) base t mem u ↔
      x = u ∨ ∃ j < numKeys base t mem u + 1,
        x ∈ readNodeSet l base t mem (childAt base t mem u j) := by
  simp only [readNodeSet, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact or_congr Iff.rfl ⟨fun ⟨⟨j, hj⟩, hx⟩ => ⟨j, hj, hx⟩, fun ⟨j, hj, hx⟩ => ⟨⟨j, hj⟩, hx⟩⟩

theorem readTree_ne_leaf (l base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) :
    readTree l base t mem u ≠ .leaf := by
  cases l <;> simp [readTree]

@[simp] theorem rootKeys_readTree (l base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) :
    (readTree l base t mem u).rootKeys = numKeys base t mem u := by
  cases l <;> simp [readTree]

theorem mem_children_readTree_zero_iff (base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) (c : BTree ℕ ℕ) :
    c ∈ (readTree 0 base t mem u).children ↔ c = .leaf := by
  simp only [readTree, BTree.children_node, List.mem_cons, List.mem_map, List.mem_ofFn]
  exact ⟨by rintro (rfl | ⟨_, ⟨_, rfl⟩, rfl⟩) <;> rfl, fun h => Or.inl h⟩

theorem mem_children_readTree_succ_iff (l base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) (c : BTree ℕ ℕ) :
    c ∈ (readTree (l + 1) base t mem u).children ↔
      ∃ j < numKeys base t mem u + 1, c = readTree l base t mem (childAt base t mem u j) := by
  simp only [readTree, BTree.children_node, List.mem_cons, List.mem_map, List.mem_ofFn]
  refine ⟨?_, fun ⟨j, hj, h⟩ => h ▸ match j, hj with
    | 0, _ => Or.inl rfl
    | i + 1, hj => Or.inr ⟨_, ⟨⟨i, Nat.lt_of_succ_lt_succ hj⟩, rfl⟩, rfl⟩⟩
  rintro (rfl | ⟨_, ⟨i, rfl⟩, rfl⟩)
  exacts [⟨0, Nat.zero_lt_succ _, rfl⟩, ⟨i.val + 1, Nat.succ_lt_succ i.isLt, rfl⟩]

/-! ## 3. Structural validity (`ValidNode`) and memory framing -/

/-- Structural validity of a subtree of height `l + 1` rooted at node `u`: valid `leafFlag`,
`1 ≤ numKeys ≤ 2 * t - 1`, `t - 1 ≤ numKeys` on all proper descendants, and pairwise disjoint
node sets. -/
def ValidNode : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ → Prop
  | 0, base, t, mem, u =>
    leafFlag base t mem u = 1 ∧ 1 ≤ numKeys base t mem u ∧ numKeys base t mem u ≤ 2 * t - 1
  | l + 1, base, t, mem, u =>
    let m := numKeys base t mem u
    leafFlag base t mem u = 0 ∧ 1 ≤ m ∧ m ≤ 2 * t - 1 ∧
      (∀ j < m + 1,
        let cid := childAt base t mem u j
        ValidNode l base t mem cid ∧
          t - 1 ≤ numKeys base t mem cid ∧
          u ∉ readNodeSet l base t mem cid) ∧
      (∀ j₁ j₂, j₁ < m + 1 → j₂ < m + 1 → j₁ ≠ j₂ →
        Disjoint (readNodeSet l base t mem (childAt base t mem u j₁))
          (readNodeSet l base t mem (childAt base t mem u j₂)))

theorem ValidNode.leafFlag_eq {l base t : ℕ} {mem : ℕ → ℕ} {u : ℕ}
    (hv : ValidNode l base t mem u) :
    leafFlag base t mem u = if l = 0 then 1 else 0 := by
  cases l <;> exact hv.1

theorem ValidNode.numKeys_pos {l base t : ℕ} {mem : ℕ → ℕ} {u : ℕ}
    (hv : ValidNode l base t mem u) : 1 ≤ numKeys base t mem u := by
  cases l <;> exact hv.2.1

theorem ValidNode.numKeys_le {l base t : ℕ} {mem : ℕ → ℕ} {u : ℕ}
    (hv : ValidNode l base t mem u) : numKeys base t mem u ≤ 2 * t - 1 := by
  cases l
  exacts [hv.2.2, hv.2.2.1]

theorem ValidNode.child_valid {l base t : ℕ} {mem : ℕ → ℕ} {u j : ℕ}
    (hv : ValidNode (l + 1) base t mem u) (hj : j < numKeys base t mem u + 1) :
    ValidNode l base t mem (childAt base t mem u j) :=
  (hv.2.2.2.1 j hj).1

theorem ValidNode.child_numKeys_ge {l base t : ℕ} {mem : ℕ → ℕ} {u j : ℕ}
    (hv : ValidNode (l + 1) base t mem u) (hj : j < numKeys base t mem u + 1) :
    t - 1 ≤ numKeys base t mem (childAt base t mem u j) :=
  (hv.2.2.2.1 j hj).2.1

theorem ValidNode.not_mem_child_readNodeSet {l base t : ℕ} {mem : ℕ → ℕ} {u j : ℕ}
    (hv : ValidNode (l + 1) base t mem u) (hj : j < numKeys base t mem u + 1) :
    u ∉ readNodeSet l base t mem (childAt base t mem u j) :=
  (hv.2.2.2.1 j hj).2.2

/-- Agreement on the cells of node `u` gives agreement on its decoded fields. -/
private theorem fields_eq_of_cells {base t u : ℕ} {mem mem' : ℕ → ℕ} (ht : 1 ≤ t)
    (h : ∀ o < nodeStride t, mem' (nodeAddr base t u + o) = mem (nodeAddr base t u + o)) :
    leafFlag base t mem' u = leafFlag base t mem u ∧ numKeys base t mem' u = numKeys base t mem u ∧
      ∀ i < 2 * t, keyAt base t mem' u i = keyAt base t mem u i ∧
        valAt base t mem' u i = valAt base t mem u i ∧
          childAt base t mem' u i = childAt base t mem u i := by
  have hst : nodeStride t = 6 * t := rfl
  refine ⟨h 0 (by nat_farkas), h 1 (by nat_farkas), fun i hi => ⟨?_, ?_, ?_⟩⟩ <;>
    simp only [keyAt, valAt, childAt, Nat.add_assoc] <;> exact h _ (by nat_farkas)

/-- Rebuild an internal node `w` of `mem'` whose `n` children are the window at offset `off` of
the children of `c` in `mem`, when each child in the window is unchanged and avoids `w`. -/
private theorem window_valid {l base t : ℕ} {mem mem' : ℕ → ℕ} {c w off n : ℕ}
    (hv : ValidNode (l + 1) base t mem c) (hlf : leafFlag base t mem' w = 0)
    (hnk : numKeys base t mem' w = n) (hn : 1 ≤ n) (hn₂ : n ≤ 2 * t - 1)
    (hwin : n + off ≤ numKeys base t mem c)
    (hcid : ∀ j < n + 1, childAt base t mem' w j = childAt base t mem c (j + off))
    (hvc : ∀ j < n + 1, ValidNode l base t mem' (childAt base t mem c (j + off)))
    (hset : ∀ j < n + 1, readNodeSet l base t mem' (childAt base t mem c (j + off)) =
      readNodeSet l base t mem (childAt base t mem c (j + off)))
    (hnkc : ∀ j < n + 1, numKeys base t mem' (childAt base t mem c (j + off)) =
      numKeys base t mem (childAt base t mem c (j + off)))
    (hw : ∀ j < n + 1, w ∉ readNodeSet l base t mem (childAt base t mem c (j + off))) :
    ValidNode (l + 1) base t mem' w ∧
      ∀ x, x ∈ readNodeSet (l + 1) base t mem' w ↔
        x = w ∨ ∃ j < n + 1, x ∈ readNodeSet l base t mem (childAt base t mem c (j + off)) := by
  refine ⟨?_, fun x => ?_⟩
  · simp only [ValidNode, hnk]
    refine ⟨hlf, hn, hn₂, fun j hj => ?_, fun j₁ j₂ hj₁ hj₂ hne => ?_⟩
    · rw [hcid j hj, hset j hj, hnkc j hj]
      exact ⟨hvc j hj, hv.child_numKeys_ge (by nat_farkas), hw j hj⟩
    · rw [hcid j₁ hj₁, hcid j₂ hj₂, hset j₁ hj₁, hset j₂ hj₂]
      exact hv.2.2.2.2 _ _ (by nat_farkas) (by nat_farkas) (by nat_farkas)
  · rw [mem_readNodeSet_succ, hnk]
    exact or_congr Iff.rfl (exists_congr fun j => and_congr_right fun hj =>
      (hcid j hj).symm ▸ (hset j hj).symm ▸ Iff.rfl)

/-- Every valid node decodes to a balanced `BTree` of exact height `l + 1`. -/
theorem ValidNode.balanced_and_height {l base t : ℕ} {mem : ℕ → ℕ} {u : ℕ}
    (hv : ValidNode l base t mem u) :
    BTree.Balanced (readTree l base t mem u) ∧ (readTree l base t mem u).height = l + 1 := by
  induction l generalizing u with
  | zero =>
    exact BTree.balanced_node_of_forall .leaf
      (List.forall_mem_ofFn_iff.mpr fun _ => ⟨.leaf, rfl⟩)
  | succ l ih =>
    obtain ⟨hb₀, hh₀⟩ := ih (hv.2.2.2.1 0 (Nat.zero_lt_succ _)).1
    exact (BTree.balanced_node_of_forall hb₀ (List.forall_mem_ofFn_iff.mpr fun ⟨i, hi⟩ =>
      let ⟨hbi, hhi⟩ := ih (hv.2.2.2.1 (i + 1) (Nat.succ_lt_succ hi)).1
      ⟨hbi, hhi.trans hh₀.symm⟩)).imp id (·.trans (congrArg Nat.succ hh₀))

theorem ValidNode.occupied_of_le {l base t : ℕ} {mem : ℕ → ℕ} {u : ℕ}
    (hv : ValidNode l base t mem u) (hle : t - 1 ≤ numKeys base t mem u) :
    BTree.Occupied t (readTree l base t mem u) := match l with
  | 0 => .node (hle.trans_eq List.length_ofFn.symm) (List.length_ofFn.trans_le hv.2.2) .leaf
      (List.forall_mem_ofFn_iff.mpr fun _ => .leaf)
  | _ + 1 => .node (hle.trans_eq List.length_ofFn.symm) (List.length_ofFn.trans_le hv.2.2.1)
      ((hv.2.2.2.1 0 (Nat.zero_lt_succ _)).1.occupied_of_le (hv.2.2.2.1 0 (Nat.zero_lt_succ _)).2.1)
      (List.forall_mem_ofFn_iff.mpr fun ⟨i, hi⟩ =>
        (hv.2.2.2.1 (i + 1) (Nat.succ_lt_succ hi)).1.occupied_of_le
          (hv.2.2.2.1 (i + 1) (Nat.succ_lt_succ hi)).2.1)

theorem ValidNode.occupied_children {l base t : ℕ} {mem : ℕ → ℕ} {u : ℕ}
    (hv : ValidNode l base t mem u) :
    ∀ c ∈ (readTree l base t mem u).children, BTree.Occupied t c :=
  fun _ hc => match l with
  | 0 => (mem_children_readTree_zero_iff ..).mp hc ▸ .leaf
  | _ + 1 =>
    let ⟨j, hj, h⟩ := (mem_children_readTree_succ_iff ..).mp hc
    h ▸ (hv.2.2.2.1 j hj).1.occupied_of_le (hv.2.2.2.1 j hj).2.1

/-! ## 4. Membership in `toList` and strict key-order predicate (`SortedNode`) -/

private theorem mem_toListRest_ofFn {m : ℕ} (f : Fin m → BTree.Triple ℕ ℕ) (p : ℕ × ℕ) :
    p ∈ BTree.toListRest (List.ofFn f) ↔
      ∃ i : Fin m, p = ((f i).1, (f i).val) ∨ p ∈ (f i).child.toList := by
  simp only [BTree.toListRest_eq_flatMap, List.mem_flatMap, List.mem_ofFn, List.mem_cons]
  exact ⟨fun ⟨_, ⟨i, rfl⟩, hp⟩ => ⟨i, hp⟩, fun ⟨i, hp⟩ => ⟨f i, ⟨i, rfl⟩, hp⟩⟩

theorem toList_readTree_zero (base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) :
    (readTree 0 base t mem u).toList =
      List.ofFn fun i : Fin (numKeys base t mem u) =>
        (keyAt base t mem u i.val, valAt base t mem u i.val) := by
  simpa only [readTree, BTree.toList_node, BTree.toList_leaf, List.nil_append, List.map_ofFn,
    Function.comp_def] using BTree.toListRest_map_leaf
      (List.ofFn fun i : Fin (numKeys base t mem u) =>
        (keyAt base t mem u i.val, valAt base t mem u i.val))

theorem mem_toList_readTree_zero (base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) (p : ℕ × ℕ) :
    p ∈ (readTree 0 base t mem u).toList ↔
      ∃ i < numKeys base t mem u, p = (keyAt base t mem u i, valAt base t mem u i) := by
  rw [toList_readTree_zero, List.mem_ofFn]
  exact ⟨fun ⟨⟨i, hi⟩, hp⟩ => ⟨i, hi, hp.symm⟩, fun ⟨i, hi, hp⟩ => ⟨⟨i, hi⟩, hp.symm⟩⟩

theorem mem_toList_readTree_succ (l base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) (p : ℕ × ℕ) :
    p ∈ (readTree (l + 1) base t mem u).toList ↔
      (∃ i < numKeys base t mem u, p = (keyAt base t mem u i, valAt base t mem u i)) ∨
        ∃ j < numKeys base t mem u + 1,
          p ∈ (readTree l base t mem (childAt base t mem u j)).toList := by
  simp only [readTree, BTree.toList_node, List.mem_append, mem_toListRest_ofFn,
    BTree.Triple.val_mk, BTree.Triple.child_mk]
  exact ⟨fun
    | Or.inl hp0 => Or.inr ⟨0, Nat.zero_lt_succ _, hp0⟩
    | Or.inr ⟨⟨i, hi⟩, Or.inl h⟩ => Or.inl ⟨i, hi, h⟩
    | Or.inr ⟨⟨i, hi⟩, Or.inr hpi⟩ => Or.inr ⟨i + 1, Nat.succ_lt_succ hi, hpi⟩, fun
    | Or.inl ⟨i, hi, h⟩ => Or.inr ⟨⟨i, hi⟩, Or.inl h⟩
    | Or.inr ⟨0, _, hpj⟩ => Or.inl hpj
    | Or.inr ⟨i + 1, hj, hpj⟩ => Or.inr ⟨⟨i, Nat.lt_of_succ_lt_succ hj⟩, Or.inr hpj⟩⟩

/-- Index-level strict key-order predicate for a subtree of height `l + 1` at node `u`. -/
def SortedNode : ℕ → ℕ → ℕ → (ℕ → ℕ) → ℕ → Prop
  | 0, base, t, mem, u =>
    ∀ i₁ i₂, i₁ < i₂ → i₂ < numKeys base t mem u → keyAt base t mem u i₁ < keyAt base t mem u i₂
  | l + 1, base, t, mem, u =>
    let m := numKeys base t mem u
    (∀ i₁ i₂, i₁ < i₂ → i₂ < m → keyAt base t mem u i₁ < keyAt base t mem u i₂) ∧
      (∀ j < m + 1, SortedNode l base t mem (childAt base t mem u j)) ∧
      (∀ i < m, ∀ p ∈ (readTree l base t mem (childAt base t mem u i)).toList,
        p.1 < keyAt base t mem u i) ∧
      (∀ i < m, ∀ p ∈ (readTree l base t mem (childAt base t mem u (i + 1))).toList,
        keyAt base t mem u i < p.1)

theorem SortedNode.keys_strict {l base t : ℕ} {mem : ℕ → ℕ} {u i₁ i₂ : ℕ}
    (hs : SortedNode l base t mem u) (h12 : i₁ < i₂) (h2 : i₂ < numKeys base t mem u) :
    keyAt base t mem u i₁ < keyAt base t mem u i₂ := by
  cases l
  exacts [hs i₁ i₂ h12 h2, hs.1 i₁ i₂ h12 h2]

theorem SortedNode.child_sorted {l base t : ℕ} {mem : ℕ → ℕ} {u j : ℕ}
    (hs : SortedNode (l + 1) base t mem u) (hj : j < numKeys base t mem u + 1) :
    SortedNode l base t mem (childAt base t mem u j) :=
  hs.2.1 j hj

/-- Order counterpart of `window_valid`: a node whose keys and children are a window of those of
a sorted node `c`, with unchanged sorted children, is sorted. -/
private theorem window_sorted {l base t : ℕ} {mem mem' : ℕ → ℕ} {c w off n : ℕ}
    (hs : SortedNode (l + 1) base t mem c) (hnk : numKeys base t mem' w = n)
    (hwin : n + off ≤ numKeys base t mem c)
    (hkey : ∀ i < n, keyAt base t mem' w i = keyAt base t mem c (i + off))
    (hcid : ∀ j < n + 1, childAt base t mem' w j = childAt base t mem c (j + off))
    (hsc : ∀ j < n + 1, SortedNode l base t mem' (childAt base t mem c (j + off)))
    (htr : ∀ j < n + 1, readTree l base t mem' (childAt base t mem c (j + off)) =
      readTree l base t mem (childAt base t mem c (j + off))) :
    SortedNode (l + 1) base t mem' w := by
  obtain ⟨hkeys, -, hleft, hright⟩ := hs
  simp only [SortedNode, hnk]
  refine ⟨fun i₁ i₂ h12 h2 => ?_, fun j hj => ?_, fun i hi p hp => ?_, fun i hi p hp => ?_⟩
  · rw [hkey i₁ (by nat_farkas), hkey i₂ h2]; exact hkeys _ _ (by nat_farkas) (by nat_farkas)
  · rw [hcid j hj]; exact hsc j hj
  · rw [hcid i (by nat_farkas), htr i (by nat_farkas)] at hp
    rw [hkey i hi]; exact hleft _ (by nat_farkas) p hp
  · rw [hcid (i + 1) (by nat_farkas), htr (i + 1) (by nat_farkas), Nat.add_right_comm i 1 off] at hp
    rw [hkey i hi]; exact hright _ (by nat_farkas) p hp

/-- Bundled framing result for a subtree whose cells agree between `mem` and `mem'`. -/
private def SubtreeFrame (l base t : ℕ) (mem mem' : ℕ → ℕ) (u : ℕ) : Prop :=
  ValidNode l base t mem' u ∧
    readTree l base t mem' u = readTree l base t mem u ∧
    readNodeSet l base t mem' u = readNodeSet l base t mem u ∧
    (SortedNode l base t mem u → SortedNode l base t mem' u) ∧
    numKeys base t mem' u = numKeys base t mem u

/-- Agreement on the cells of a subtree transports all of its decoding facts in one induction. -/
private theorem frame_subtree {l base t : ℕ} {mem mem' : ℕ → ℕ} {u : ℕ}
    (ht : 1 ≤ t) (hv : ValidNode l base t mem u)
    (hmem : ∀ v ∈ readNodeSet l base t mem u, ∀ o < nodeStride t,
      mem' (nodeAddr base t v + o) = mem (nodeAddr base t v + o)) :
    SubtreeFrame l base t mem mem' u := by
  induction l generalizing u <;>
    obtain ⟨hflag, hcount, hfields⟩ := fields_eq_of_cells ht (hmem u (self_mem_readNodeSet ..))
  all_goals
    have hmax := hv.numKeys_le
    have hroom : numKeys base t mem u + 1 ≤ 2 * t := by nat_farkas
  case zero =>
    refine ⟨⟨hflag.trans hv.1, hcount ▸ hv.2.1, hcount ▸ hv.2.2⟩,
      congrArg (BTree.node .leaf) <| (List.ofFn_congr hcount _).trans <| List.ofFn_inj.mpr <|
        funext fun ⟨i, hi⟩ => Prod.ext (hfields i (hi.trans (Nat.lt_of_succ_le hroom))).1 <|
          Prod.ext (hfields i (hi.trans (Nat.lt_of_succ_le hroom))).2.1 rfl,
      rfl, fun hs i j hij hj =>
        (hfields i (hij.trans ((hcount ▸ hj).trans (Nat.lt_of_succ_le hroom)))).1.symm ▸
        (hfields j ((hcount ▸ hj).trans (Nat.lt_of_succ_le hroom))).1.symm ▸
        hs i j hij (hcount ▸ hj), hcount⟩
  case succ l ih =>
    have hchild j (hj : j < numKeys base t mem u + 1) :
        childAt base t mem' u j = childAt base t mem u j := (hfields j (hj.trans_le hroom)).2.2
    have hframe j (hj : j < numKeys base t mem u + 1) :=
      ih (hv.child_valid hj) fun v hv' => hmem v (child_subset_readNodeSet l base t mem u j hj hv')
    obtain ⟨hv', hset⟩ := window_valid (off := 0) hv (hflag.trans hv.1) hcount hv.numKeys_pos
      hmax le_rfl hchild (fun j hj => (hframe j hj).1) (fun j hj => (hframe j hj).2.2.1)
      (fun j hj => (hframe j hj).2.2.2.2) (fun j hj => hv.not_mem_child_readNodeSet hj)
    refine ⟨hv',
      congrArg₂ BTree.node
        ((hchild 0 (Nat.zero_lt_succ _)).symm ▸ (hframe 0 (Nat.zero_lt_succ _)).2.1)
        ((List.ofFn_congr hcount _).trans <| List.ofFn_inj.mpr <| funext fun ⟨i, hi⟩ =>
          Prod.ext (hfields i (hi.trans (Nat.lt_of_succ_le hroom))).1 <|
            Prod.ext (hfields i (hi.trans (Nat.lt_of_succ_le hroom))).2.1
              ((hchild _ (Nat.succ_lt_succ hi)).symm ▸ (hframe _ (Nat.succ_lt_succ hi)).2.1)),
      Finset.ext fun x => (hset x).trans mem_readNodeSet_succ.symm, fun hs =>
        window_sorted (off := 0) hs hcount le_rfl
          (fun i hi => (hfields i (hi.trans (Nat.lt_of_succ_le hroom))).1) hchild
          (fun j hj => (hframe j hj).2.2.2.1 (hs.child_sorted hj)) (fun j hj => (hframe j hj).2.1),
      hcount⟩

/-- Disjoint-node framing: if `mem'` agrees with `mem` on every node in
`readNodeSet l base t mem u`, then `ValidNode`, `readTree`, and `readNodeSet` are preserved. -/
theorem ValidNode.congr_mem {l base t : ℕ} {mem mem' : ℕ → ℕ} {u : ℕ}
    (ht : 1 ≤ t) (hv : ValidNode l base t mem u)
    (hmem : ∀ v ∈ readNodeSet l base t mem u, ∀ o < nodeStride t,
      mem' (nodeAddr base t v + o) = mem (nodeAddr base t v + o)) :
    ValidNode l base t mem' u ∧
      readTree l base t mem' u = readTree l base t mem u ∧
      readNodeSet l base t mem' u = readNodeSet l base t mem u :=
  let h := frame_subtree ht hv hmem
  ⟨h.1, h.2.1, h.2.2.1⟩

theorem SortedNode.congr_mem {l base t : ℕ} {mem mem' : ℕ → ℕ} {u : ℕ}
    (ht : 1 ≤ t) (hv : ValidNode l base t mem u) (hs : SortedNode l base t mem u)
    (hmem : ∀ v ∈ readNodeSet l base t mem u, ∀ o < nodeStride t,
      mem' (nodeAddr base t v + o) = mem (nodeAddr base t v + o)) :
    SortedNode l base t mem' u :=
  (frame_subtree ht hv hmem).2.2.2.1 hs

theorem SortedNode.child_lt_key {l base t : ℕ} {mem : ℕ → ℕ} {u j i : ℕ}
    (hs : SortedNode (l + 1) base t mem u) (hji : j ≤ i) (hi : i < numKeys base t mem u)
    {p : ℕ × ℕ} (hp : p ∈ (readTree l base t mem (childAt base t mem u j)).toList) :
    p.1 < keyAt base t mem u i :=
  (eq_or_lt_of_le hji).elim (· ▸ hs.2.2.1 j (hji.trans_lt hi) p hp) fun hlt =>
    (hs.2.2.1 j (hji.trans_lt hi) p hp).trans (hs.1 j i hlt hi)

theorem SortedNode.key_lt_child {l base t : ℕ} {mem : ℕ → ℕ} {u i j : ℕ}
    (hs : SortedNode (l + 1) base t mem u) (_hi : i < numKeys base t mem u)
    (hij : i + 1 ≤ j) (hj : j < numKeys base t mem u + 1)
    {p : ℕ × ℕ} (hp : p ∈ (readTree l base t mem (childAt base t mem u j)).toList) :
    keyAt base t mem u i < p.1 := by
  obtain ⟨hkeys, _, _, hright⟩ := hs
  have h1 := hright (j - 1) (Nat.sub_lt_right_of_lt_add ((Nat.le_add_left 1 i).trans hij) hj) p
    (by rwa [Nat.sub_add_cancel ((Nat.le_add_left 1 i).trans hij)])
  rcases eq_or_lt_of_le hij with rfl | hlt
  exacts [Nat.add_sub_cancel i 1 ▸ h1, (hkeys i (j - 1) (by nat_farkas) (by nat_farkas)).trans h1]

private def toListUpTo (l base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => (readTree l base t mem (childAt base t mem u 0)).toList
  | n + 1 =>
    toListUpTo l base t mem u n ++
      (keyAt base t mem u n, valAt base t mem u n) ::
        (readTree l base t mem (childAt base t mem u (n + 1))).toList

private theorem toListRest_ofFn_succ {n : ℕ} (f : ℕ → BTree.Triple ℕ ℕ) :
    BTree.toListRest (List.ofFn fun i : Fin (n + 1) => f i.val) =
      BTree.toListRest (List.ofFn fun i : Fin n => f i.val) ++
        ((f n).1, (f n).val) :: (f n).child.toList := by
  rw [List.ofFn_succ_last, BTree.toListRest_append]
  simp only [Fin.val_last, Fin.val_castSucc]
  obtain ⟨k, v, c⟩ := f n
  simp only [BTree.toListRest, List.append_nil]

private theorem toList_readTree_succ_eq_upTo (l base t : ℕ) (mem : ℕ → ℕ) (u : ℕ) :
    (readTree (l + 1) base t mem u).toList =
      toListUpTo l base t mem u (numKeys base t mem u) := by
  simp only [readTree, BTree.toList_node]
  generalize numKeys base t mem u = n
  induction n with
  | zero => simp [toListUpTo]
  | succ n ih =>
    rw [toListRest_ofFn_succ
      (fun idx => (keyAt base t mem u idx, valAt base t mem u idx,
        readTree l base t mem (childAt base t mem u (idx + 1)))),
      ← List.append_assoc, ih, toListUpTo]

/-- `SortedNode` implies `List.IsSortedAssoc` on `(readTree l base t mem u).toList`. -/
theorem SortedNode.isSortedAssoc {l base t : ℕ} {mem : ℕ → ℕ} {u : ℕ}
    (hs : SortedNode l base t mem u) :
    (readTree l base t mem u).toList.IsSortedAssoc := by
  induction l generalizing u with
  | zero =>
    rw [toList_readTree_zero, List.isSortedAssoc_iff_pairwise, List.map_ofFn,
      List.pairwise_iff_getElem]
    intro i j _ hj hij
    simpa only [List.getElem_ofFn, Function.comp_apply] using
      hs i j hij (hj.trans_eq List.length_ofFn)
  | succ l ih =>
  have hboth n (hn : n ≤ numKeys base t mem u) :
      (toListUpTo l base t mem u n).IsSortedAssoc ∧
        (n < numKeys base t mem u →
          ∀ p ∈ toListUpTo l base t mem u n, p.1 < keyAt base t mem u n) := by
    induction n with
    | zero => exact ⟨ih (hs.2.1 0 (by nat_farkas)), fun h0 p hp => hs.2.2.1 0 h0 p hp⟩
    | succ n ihn =>
      obtain ⟨hsn, hlt_n⟩ := ihn (Nat.le_of_succ_le hn)
      refine ⟨List.isSortedAssoc_append_cons_iff.mpr
          ⟨hsn, ih (hs.2.1 (n + 1) (by nat_farkas)), hlt_n hn, hs.2.2.2 n hn⟩,
        fun hn1 p hp => ?_⟩
      rw [toListUpTo, List.mem_append, List.mem_cons] at hp
      rcases hp with hp | rfl | hp
      exacts [(hlt_n hn p hp).trans (hs.1 n (n + 1) (Nat.lt_succ_self n) hn1),
        hs.1 n (n + 1) (Nat.lt_succ_self n) hn1, hs.2.2.1 (n + 1) hn1 p hp]
  exact (toList_readTree_succ_eq_upTo ..).symm ▸ (hboth _ le_rfl).1

/-- A valid sorted node at `2 ≤ t` decodes to a well-formed `BTree.IsWF t` tree. -/
theorem ValidNode.isWF {l base t : ℕ} {mem : ℕ → ℕ} {u : ℕ}
    (ht : 2 ≤ t) (hv : ValidNode l base t mem u) (hs : SortedNode l base t mem u) :
    BTree.IsWF t (readTree l base t mem u) where
  two_le := ht
  rootKeys_le := by rw [rootKeys_readTree]; exact hv.numKeys_le
  rootKeys_pos _ := by rw [rootKeys_readTree]; exact hv.numKeys_pos
  occupied_of_mem_children := hv.occupied_children
  balanced := hv.balanced_and_height.1
  sorted := hs.isSortedAssoc

/-! ## 5. Within-node search (`slotCount`) and single-level lookup reduction -/

/-- Count how many keys in `[0, j)` of node `u` are strictly less than `k`. -/
@[expose] def slotCount (base t : ℕ) (mem : ℕ → ℕ) (u k : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => slotCount base t mem u k j + if keyAt base t mem u j < k then 1 else 0

theorem slotCount_spec {base t : ℕ} {mem : ℕ → ℕ} {u k m : ℕ}
    (hkeys : ∀ i₁ i₂, i₁ < i₂ → i₂ < m → keyAt base t mem u i₁ < keyAt base t mem u i₂)
    (j : ℕ) (hj : j ≤ m) :
    let s := slotCount base t mem u k j
    s ≤ j ∧
      (∀ i < s, keyAt base t mem u i < k) ∧
      (∀ i, s ≤ i → i < j → k ≤ keyAt base t mem u i) := by
  induction j with
  | zero => exact ⟨le_rfl, fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ j ih =>
    obtain ⟨hs_le, hlt, hge⟩ := ih (Nat.le_of_succ_le hj)
    rw [slotCount]
    split_ifs with hjk
    · have hsj_eq : slotCount base t mem u k j = j := le_antisymm hs_le (not_lt.mp fun h =>
        not_le_of_gt ((hkeys _ j h hj).trans hjk) (hge _ le_rfl h))
      rw [hsj_eq]
      refine ⟨le_rfl, fun i hi => (eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim
        (fun h => h ▸ hjk) (fun h => (hkeys i j h hj).trans hjk),
        fun _ _ _ => by exfalso; nat_farkas⟩
    · exact ⟨by nat_farkas, hlt, fun i hi₁ hi₂ => (eq_or_lt_of_le (Nat.le_of_lt_succ hi₂)).elim
        (fun h => h ▸ Nat.le_of_not_lt hjk) (fun h => hge i (Nat.le_of_add_right_le hi₁) h)⟩

/-- When `slot < numKeys` and `keyAt u slot = k`, `BTree.lookup k (readTree ...)` returns
`some (valAt u slot)`. -/
theorem lookup_readTree_eq_some {l base t : ℕ} {mem : ℕ → ℕ} {u slot k : ℕ}
    (hs : SortedNode l base t mem u)
    (hslot : slot < numKeys base t mem u) (heq : keyAt base t mem u slot = k) :
    BTree.lookup k (readTree l base t mem u) = some (valAt base t mem u slot) :=
  (BTree.lookup_eq_of_isSortedAssoc hs.isSortedAssoc k).trans <|
    hs.isSortedAssoc.lookup_eq_some_iff.mpr <| heq ▸ match l with
    | 0 => (mem_toList_readTree_zero ..).mpr ⟨slot, hslot, rfl⟩
    | _ + 1 => (mem_toList_readTree_succ ..).mpr (Or.inl ⟨slot, hslot, rfl⟩)

/-- On a sorted leaf node `u` (`l = 0`), if `keyAt u i ≠ k` for all `i < m`, lookup returns
`none`. -/
theorem lookup_readTree_leaf_none {base t : ℕ} {mem : ℕ → ℕ} {u k : ℕ}
    (hs : SortedNode 0 base t mem u)
    (hne : ∀ i < numKeys base t mem u, keyAt base t mem u i ≠ k) :
    BTree.lookup k (readTree 0 base t mem u) = none :=
  (BTree.lookup_eq_of_isSortedAssoc hs.isSortedAssoc k).trans <|
    List.lookup_eq_none_of_forall_ne fun _ hp =>
      let ⟨i, hi, hp⟩ := (mem_toList_readTree_zero ..).mp hp
      hp ▸ hne i hi

/-- On a sorted internal node `u` (`l + 1`), when `slot ≤ m` satisfies `keyAt u i < k` for
`i < slot` and `k < keyAt u i` for `slot ≤ i < m`, `BTree.lookup` reduces to child `slot`. -/
theorem lookup_readTree_succ_eq_child {l base t : ℕ} {mem : ℕ → ℕ} {u slot k : ℕ}
    (hs : SortedNode (l + 1) base t mem u)
    (hslot : slot ≤ numKeys base t mem u)
    (hlt : ∀ i < slot, keyAt base t mem u i < k)
    (hgt : ∀ i, slot ≤ i → i < numKeys base t mem u → k < keyAt base t mem u i) :
    BTree.lookup k (readTree (l + 1) base t mem u) =
      BTree.lookup k (readTree l base t mem (childAt base t mem u slot)) := by
  have hsort_u := hs.isSortedAssoc
  have hsort_c := (hs.2.1 slot (Nat.lt_succ_of_le hslot)).isSortedAssoc
  rw [BTree.lookup_eq_of_isSortedAssoc hsort_u, BTree.lookup_eq_of_isSortedAssoc hsort_c]
  cases hres : List.lookup k (readTree l base t mem (childAt base t mem u slot)).toList with
  | some v =>
    rw [hsort_u.lookup_eq_some_iff, mem_toList_readTree_succ]
    exact Or.inr ⟨slot, Nat.lt_succ_of_le hslot, hsort_c.lookup_eq_some_iff.mp hres⟩
  | none =>
    refine List.lookup_eq_none_of_forall_ne fun p hp => ?_
    rcases (mem_toList_readTree_succ ..).mp hp with ⟨i, hi, rfl⟩ | ⟨j, hj, hpj⟩
    · exact (lt_or_ge i slot).elim (fun h => (hlt i h).ne) (fun h => (hgt i h hi).ne')
    · rcases lt_trichotomy j slot with hj_lt | rfl | hj_gt
      · exact ((hs.child_lt_key le_rfl (hj_lt.trans_le hslot) hpj).trans (hlt j hj_lt)).ne
      · exact fun h => nomatch hres.symm.trans
          ((hsort_c.lookup_eq_some_iff (v := p.2)).mpr (by rwa [← h]))
      · exact (lt_trans (hgt slot le_rfl (by nat_farkas))
          (hs.key_lt_child (by nat_farkas) hj_gt hj hpj)).ne'

/-! ## 6. Generic backward-shift and insertion-reindexing helpers -/

/-- Shift `count` words `[upper - count .. upper - 1]` right by `1` into
`[upper - count + 1 .. upper]`. -/
@[expose] def shiftArrRight (arrBase upper : ℕ) : ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, mem => mem
  | j + 1, mem =>
    let prev := shiftArrRight arrBase upper j mem
    Function.update prev (arrBase + (upper - j)) (prev (arrBase + (upper - 1 - j)))

theorem shiftArrRight_outside (arrBase upper count : ℕ) (mem : ℕ → ℕ) (hcount : count ≤ upper)
    (a : ℕ) (ha : a < arrBase + (upper - count) + 1 ∨ arrBase + upper < a) :
    shiftArrRight arrBase upper count mem a = mem a := by
  induction count with
  | zero => rfl
  | succ j ih =>
    rw [shiftArrRight, Function.update_of_ne (by rcases ha with _ | _ <;> nat_farkas)]
    exact ih (by nat_farkas) (ha.imp (fun _ => by nat_farkas) id)

private theorem shiftArrRight_outside_lt (arrBase upper count : ℕ) (mem : ℕ → ℕ)
    (hcount : count ≤ upper) (a : ℕ) (ha : a < arrBase + (upper - count) + 1) :
    shiftArrRight arrBase upper count mem a = mem a :=
  shiftArrRight_outside arrBase upper count mem hcount a (Or.inl ha)

private theorem shiftArrRight_outside_gt (arrBase upper count : ℕ) (mem : ℕ → ℕ)
    (hcount : count ≤ upper) (a : ℕ) (ha : arrBase + upper < a) :
    shiftArrRight arrBase upper count mem a = mem a :=
  shiftArrRight_outside arrBase upper count mem hcount a (Or.inr ha)

private theorem copyPrefix_outside_lt {mem : ℕ → ℕ} {src dst k a : ℕ} (ha : a < dst) :
    ArrayCopy.copyPrefix mem src dst k a = mem a :=
  ArrayCopy.copyPrefix_outside fun h => Nat.not_lt_of_ge h.1 ha

private theorem copyPrefix_outside_ge {mem : ℕ → ℕ} {src dst k a : ℕ} (ha : dst + k ≤ a) :
    ArrayCopy.copyPrefix mem src dst k a = mem a :=
  ArrayCopy.copyPrefix_outside fun h => Nat.not_lt_of_ge ha h.2

theorem shiftArrRight_shifted (arrBase upper count : ℕ) (mem : ℕ → ℕ) (hcount : count ≤ upper)
    (i : ℕ) (hi₁ : upper - count < i) (hi₂ : i ≤ upper) :
    shiftArrRight arrBase upper count mem (arrBase + i) = mem (arrBase + (i - 1)) := by
  induction count with
  | zero => exact absurd (hi₁.trans_le hi₂) (Nat.lt_irrefl _)
  | succ j ih =>
    have hge : upper - j ≤ i := by nat_farkas
    rcases eq_or_lt_of_le hge with rfl | hgt
    · rw [shiftArrRight, Function.update_self, Nat.sub_right_comm upper j 1]
      exact shiftArrRight_outside arrBase upper j mem (by nat_farkas) _ (Or.inl (by nat_farkas))
    · rw [shiftArrRight, Function.update_of_ne (by nat_farkas)]
      exact ih (by nat_farkas) hgt

/-- Index `o` of a family with position `p` removed, read in the family with `p` present: `o`
below `p` and `o + 1` from `p` on (an `ℕ`-indexed `Fin.succAbove`). Inserting at `p` moves the
entry at `o` to `skipAt p o`. -/
private def skipAt (p o : ℕ) : ℕ := if o < p then o else o + 1

private theorem skipAt_spec (p o : ℕ) : o < p ∧ skipAt p o = o ∨ p ≤ o ∧ skipAt p o = o + 1 := by
  unfold skipAt; split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨Nat.le_of_not_lt h, rfl⟩

/-- Every index below `n + 1` is the inserted position `p` or the new place of an old index. -/
private theorem eq_or_eq_skipAt {n p j : ℕ} (hp : p ≤ n) (hj : j < n + 1) :
    j = p ∨ ∃ o < n, j = skipAt p o := by
  rcases lt_trichotomy j p with h | rfl | h
  · exact Or.inr ⟨j, by nat_farkas, by simp only [skipAt, h, ↓reduceIte]⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨j - 1, by nat_farkas, by
      simp only [skipAt, show ¬j - 1 < p by nat_farkas, ↓reduceIte]; nat_farkas⟩

private theorem forall_lt_succ_skipAt {n p : ℕ} (hp : p ≤ n) {P : ℕ → Prop} :
    (∀ j < n + 1, P j) ↔ P p ∧ ∀ o < n, P (skipAt p o) := by
  refine ⟨fun h => ⟨h p (by nat_farkas),
      fun o ho => h _ (by unfold skipAt; split_ifs <;> nat_farkas)⟩,
    fun ⟨h₀, h⟩ j hj => ?_⟩
  rcases eq_or_eq_skipAt hp hj with rfl | ⟨o, ho, rfl⟩
  exacts [h₀, h o ho]

private theorem exists_lt_succ_skipAt {n p : ℕ} (hp : p ≤ n) {P : ℕ → Prop} :
    (∃ j < n + 1, P j) ↔ P p ∨ ∃ o < n, P (skipAt p o) := by
  refine ⟨fun ⟨j, hj, h⟩ => ?_, ?_⟩
  · rcases eq_or_eq_skipAt hp hj with rfl | ⟨o, ho, rfl⟩
    exacts [Or.inl h, Or.inr ⟨o, ho, h⟩]
  · rintro (h | ⟨o, ho, h⟩)
    exacts [⟨p, by nat_farkas, h⟩, ⟨_, by unfold skipAt; split_ifs <;> nat_farkas, h⟩]

/-- Inserting `K` at position `p` of a strictly increasing run `f` of length `n`, above the entries
before `p` and below those from `p` on, gives a strictly increasing run `g` of length `n + 1`. -/
private theorem strict_skipAt {f g : ℕ → ℕ} {n p K : ℕ} (hp : p ≤ n)
    (hf : ∀ i₁ i₂, i₁ < i₂ → i₂ < n → f i₁ < f i₂) (hgp : g p = K)
    (hg : ∀ o < n, g (skipAt p o) = f o) (hlt : ∀ o < p, f o < K)
    (hgt : ∀ o, p ≤ o → o < n → K < f o) :
    ∀ i₁ i₂, i₁ < i₂ → i₂ < n + 1 → g i₁ < g i₂ := by
  intro i₁ i₂ h12 h2
  rcases eq_or_eq_skipAt hp (h12.trans h2) with h₁ | ⟨o₁, ho₁, rfl⟩ <;>
    rcases eq_or_eq_skipAt hp h2 with h₂ | ⟨o₂, ho₂, rfl⟩
  · exfalso; nat_farkas
  · rw [h₁, hgp, hg o₂ ho₂]
    exact hgt o₂ (by rcases skipAt_spec p o₂ with ⟨_, _⟩ | ⟨_, _⟩ <;> nat_farkas) ho₂
  · rw [h₂, hg o₁ ho₁, hgp]
    exact hlt o₁ (by rcases skipAt_spec p o₁ with ⟨_, _⟩ | ⟨_, _⟩ <;> nat_farkas)
  · rw [hg o₁ ho₁, hg o₂ ho₂]
    exact hf o₁ o₂ (by rcases skipAt_spec p o₁ with _ | _ <;> rcases skipAt_spec p o₂ with _ | _ <;>
      nat_farkas) ho₂

/-! ## 7. Pure memory operations: init, overwrite, leaf insert, and split -/

/-- Initialize a 1-key leaf root at node `0` (`root = 0, cnt = 1`). -/
@[expose] def memInitSingle (base t k v : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let a0 := nodeAddr base t 0
  let m1 := Function.update mem a0 1
  let m2 := Function.update m1 (a0 + 1) 1
  let m3 := Function.update m2 (a0 + 2) k
  let m4 := Function.update m3 (a0 + (2 * t + 1)) v
  let m5 := Function.update m4 base 0
  Function.update m5 (base + 1) 1

theorem memInitSingle_spec {base t k v : ℕ} (ht : 2 ≤ t) (mem : ℕ → ℕ) :
    let mem' := memInitSingle base t k v mem
    mem' base = 0 ∧
      mem' (base + 1) = 1 ∧
      ValidNode 0 base t mem' 0 ∧
      SortedNode 0 base t mem' 0 ∧
      (readTree 0 base t mem' 0).toList = [(k, v)] ∧
      readNodeSet 0 base t mem' 0 = {0} := by
  intro mem'
  have hb := base_lt_nodeAddr base t 0 0
  obtain ⟨hnk, hb0, hlf, hk0, hv0⟩ :
      numKeys base t mem' 0 = 1 ∧ mem' base = 0 ∧ leafFlag base t mem' 0 = 1 ∧
      keyAt base t mem' 0 0 = k ∧ valAt base t mem' 0 0 = v := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch :=
        refine id ?_
        nat_farkas) only [leafFlag, numKeys, keyAt, valAt, mem',
        memInitSingle, Function.update_of_ne, Function.update_self, Nat.add_zero]
  refine ⟨hb0, Function.update_self .., ⟨hlf, by nat_farkas, by nat_farkas⟩,
    fun _ _ h12 h2 => absurd (h12.trans h2) (by nat_farkas), ?_, rfl⟩
  simp only [toList_readTree_zero, List.ofFn_congr hnk, List.ofFn_succ, List.ofFn_zero,
    Fin.val_cast, Fin.val_zero, hk0, hv0]

/-- Overwrite the value at `slot` of node `u` with `v`. -/
@[expose] def memOverwriteVal (base t u slot v : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  Function.update mem (nodeAddr base t u + (2 * t + 1) + slot) v

theorem memOverwriteVal_spec {l base t u slot k v : ℕ} {mem : ℕ → ℕ}
    (ht : 2 ≤ t) (hv_u : ValidNode l base t mem u) (hs_u : SortedNode l base t mem u)
    (hslot : slot < numKeys base t mem u) (hk_eq : keyAt base t mem u slot = k) :
    let mem' := memOverwriteVal base t u slot v mem
    ValidNode l base t mem' u ∧
      SortedNode l base t mem' u ∧
      readNodeSet l base t mem' u = readNodeSet l base t mem u ∧
      (readTree l base t mem' u).toList =
        Cslib.SortedAssoc.insert k v (readTree l base t mem u).toList := by
  intro mem'
  have hst : nodeStride t = 6 * t := rfl
  have hm_le := hv_u.numKeys_le
  have hlf' : leafFlag base t mem' u = leafFlag base t mem u :=
    Function.update_of_ne (by nat_farkas) _ _
  have hnk' : numKeys base t mem' u = numKeys base t mem u :=
    Function.update_of_ne (by nat_farkas) _ _
  have hkey' i (hi : i < numKeys base t mem u) : keyAt base t mem' u i = keyAt base t mem u i :=
    Function.update_of_ne (by nat_farkas) _ _
  have hval_self : valAt base t mem' u slot = v := Function.update_self ..
  have hval_ne i (_ : i < numKeys base t mem u) (hne : i ≠ slot) :
      valAt base t mem' u i = valAt base t mem u i := Function.update_of_ne (by nat_farkas) _ _
  have entries_iff (p : ℕ × ℕ) :
      (∃ i < numKeys base t mem u, p = (keyAt base t mem' u i, valAt base t mem' u i)) ↔
        p = (k, v) ∨
          (∃ i < numKeys base t mem u, p = (keyAt base t mem u i, valAt base t mem u i)) ∧
            p.1 ≠ k := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, rfl⟩
      rw [hkey' i hi]
      rcases lt_trichotomy i slot with hlt | rfl | hgt
      · exact Or.inr ⟨⟨i, hi, by rw [hval_ne i hi hlt.ne]⟩, (hk_eq ▸ hs_u.keys_strict hlt hslot).ne⟩
      · exact Or.inl (by rw [hk_eq, hval_self])
      · exact Or.inr ⟨⟨i, hi, by rw [hval_ne i hi hgt.ne']⟩, (hk_eq ▸ hs_u.keys_strict hgt hi).ne'⟩
    · rintro (rfl | ⟨⟨i, hi, rfl⟩, hne⟩)
      exacts [⟨slot, hslot, by rw [hkey' slot hslot, hk_eq, hval_self]⟩,
        ⟨i, hi, by rw [hkey' i hi, hval_ne i hi fun h => hne (h ▸ hk_eq)]⟩]
  have hsort_old := hs_u.isSortedAssoc
  cases l with
  | zero =>
    have hs' : SortedNode 0 base t mem' u := fun i₁ i₂ h12 h2 =>
      hkey' i₁ (h12.trans (hnk' ▸ h2)) ▸ hkey' i₂ (hnk' ▸ h2) ▸ hs_u i₁ i₂ h12 (hnk' ▸ h2)
    refine ⟨⟨hlf'.trans hv_u.1, hnk' ▸ hv_u.2.1, hnk' ▸ hv_u.2.2⟩, hs', rfl,
      hs'.isSortedAssoc.eq_of_forall_mem_iff (Cslib.SortedAssoc.isSortedAssoc_insert hsort_old)
        fun p => by simpa only [Cslib.SortedAssoc.mem_insert_iff hsort_old,
          mem_toList_readTree_zero, hnk'] using entries_iff p⟩
  | succ l =>
    have hcid' : ∀ j < numKeys base t mem u + 1, childAt base t mem' u j = childAt base t mem u j :=
      fun j hj => Function.update_of_ne (by nat_farkas) _ _
    have hchild_congr := fun j (hj : j < numKeys base t mem u + 1) =>
      frame_subtree (mem' := mem') (by nat_farkas) (hv_u.child_valid hj) fun w hw o ho => by
        rcases nodeAddr_sep base t (fun heq : w = u =>
          hv_u.not_mem_child_readNodeSet hj (heq ▸ hw)) with _ | _ <;>
          exact Function.update_of_ne (by nat_farkas) _ _
    obtain ⟨hv', hset⟩ := window_valid (off := 0) hv_u (hlf'.trans hv_u.1) hnk'
      hv_u.numKeys_pos hm_le le_rfl hcid' (fun j hj => (hchild_congr j hj).1)
      (fun j hj => (hchild_congr j hj).2.2.1) (fun j hj => (hchild_congr j hj).2.2.2.2)
      fun j hj => hv_u.not_mem_child_readNodeSet hj
    have hs' := window_sorted (off := 0) hs_u hnk' le_rfl hkey' hcid'
      (fun j hj => (hchild_congr j hj).2.2.2.1 (hs_u.child_sorted hj))
      fun j hj => (hchild_congr j hj).2.1
    refine ⟨hv', hs', Finset.ext fun x => (hset x).trans mem_readNodeSet_succ.symm,
      hs'.isSortedAssoc.eq_of_forall_mem_iff (Cslib.SortedAssoc.isSortedAssoc_insert hsort_old)
        fun p => ?_⟩
    rw [Cslib.SortedAssoc.mem_insert_iff hsort_old, mem_toList_readTree_succ,
      mem_toList_readTree_succ, hnk', entries_iff]
    refine ⟨?_, ?_⟩
    · rintro (hroot | ⟨j, hj, hpj⟩)
      · exact hroot.imp_right fun ⟨hp, hne⟩ => ⟨Or.inl hp, hne⟩
      · rw [hcid' j hj, (hchild_congr j hj).2.1] at hpj
        exact Or.inr ⟨Or.inr ⟨j, hj, hpj⟩, (le_or_gt j slot).elim
          (fun h => (hk_eq ▸ hs_u.child_lt_key h hslot hpj).ne)
          (fun h => (hk_eq ▸ hs_u.key_lt_child hslot h hj hpj).ne')⟩
    · rintro (rfl | ⟨hroot | ⟨j, hj, hpj⟩, hne⟩)
      exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr ⟨hroot, hne⟩),
        Or.inr ⟨j, hj, by rwa [hcid' j hj, (hchild_congr j hj).2.1]⟩]

/-- Insert a new `(k, v)` pair into non-full leaf node `u` (`m ≤ 2 * t - 2`) at `slot ≤ m`. -/
@[expose] def memInsertLeaf (base t u m slot k v : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let au := nodeAddr base t u
  let m1 := shiftArrRight (au + 2) m (m - slot) mem
  let m2 := shiftArrRight (au + (2 * t + 1)) m (m - slot) m1
  let m3 := Function.update m2 (au + 2 + slot) k
  let m4 := Function.update m3 (au + (2 * t + 1) + slot) v
  Function.update m4 (au + 1) (m + 1)

theorem memInsertLeaf_outside {base t u m slot k v : ℕ} (ht : 2 ≤ t) (hm_le : m ≤ 2 * t - 2)
    (hslot : slot ≤ m) (mem : ℕ → ℕ) (a : ℕ)
    (ha : a < nodeAddr base t u ∨ nodeAddr base t u + nodeStride t ≤ a) :
    memInsertLeaf base t u m slot k v mem a = mem a := by
  have hst : nodeStride t = 6 * t := rfl
  rcases ha with ha | ha <;>
    simp (disch :=
      refine id ?_
      nat_farkas) only
      [memInsertLeaf, Function.update_of_ne, shiftArrRight_outside_lt, shiftArrRight_outside_gt]

theorem memInsertLeaf_spec {base t u slot k v : ℕ} {mem : ℕ → ℕ}
    (ht : 2 ≤ t) (hv_u : ValidNode 0 base t mem u) (hs_u : SortedNode 0 base t mem u)
    (hm_nonfull : numKeys base t mem u ≤ 2 * t - 2)
    (hslot : slot ≤ numKeys base t mem u)
    (hlt : ∀ i < slot, keyAt base t mem u i < k)
    (hgt : ∀ i, slot ≤ i → i < numKeys base t mem u → k < keyAt base t mem u i) :
    let m := numKeys base t mem u
    let mem' := memInsertLeaf base t u m slot k v mem
    ValidNode 0 base t mem' u ∧
      SortedNode 0 base t mem' u ∧
      numKeys base t mem' u = m + 1 ∧
      (readTree 0 base t mem' u).toList =
        Cslib.SortedAssoc.insert k v (readTree 0 base t mem u).toList := by
  set m := numKeys base t mem u
  set mem' := memInsertLeaf base t u m slot k v mem
  have hlf' : leafFlag base t mem' u = 1 := by
    simpa (disch :=
      refine id ?_
      nat_farkas) only
      [leafFlag, mem', memInsertLeaf, Function.update_of_ne, shiftArrRight_outside_lt] using hv_u.1
  have hnk' : numKeys base t mem' u = m + 1 := Function.update_self ..
  have hkv_slot : (keyAt base t mem' u slot, valAt base t mem' u slot) = (k, v) := by
    simp (disch :=
      refine id ?_
      nat_farkas) only
      [keyAt, valAt, mem', memInsertLeaf, Function.update_of_ne, Function.update_self]
  have hkv' o (ho : o < m) : (keyAt base t mem' u (skipAt slot o),
      valAt base t mem' u (skipAt slot o)) = (keyAt base t mem u o, valAt base t mem u o) := by
    rcases skipAt_spec slot o with ⟨h, he⟩ | ⟨h, he⟩ <;> rw [he] <;>
      simp (disch :=
        refine id ?_
        nat_farkas) only
        [keyAt, valAt, mem', memInsertLeaf, Function.update_of_ne,
          shiftArrRight_outside_lt, shiftArrRight_outside_gt,
          shiftArrRight_shifted, Nat.add_sub_cancel]
  have hv' : ValidNode 0 base t mem' u := ⟨hlf', by nat_farkas, by nat_farkas⟩
  have hs' : SortedNode 0 base t mem' u := by
    simpa only [SortedNode, hnk'] using strict_skipAt hslot hs_u (congrArg Prod.fst hkv_slot)
      (fun o ho => congrArg Prod.fst (hkv' o ho)) hlt hgt
  have hsort_old := hs_u.isSortedAssoc
  refine ⟨hv', hs', hnk', hs'.isSortedAssoc.eq_of_forall_mem_iff
    (Cslib.SortedAssoc.isSortedAssoc_insert hsort_old) fun p => ?_⟩
  rw [Cslib.SortedAssoc.mem_insert_iff hsort_old, mem_toList_readTree_zero,
    mem_toList_readTree_zero, hnk', exists_lt_succ_skipAt hslot, hkv_slot]
  refine or_congr_right ⟨fun ⟨o, ho, hp⟩ => ⟨⟨o, ho, hp.trans (hkv' o ho)⟩,
      hp ▸ hkv' o ho ▸ (lt_or_ge o slot).elim (fun h => (hlt o h).ne) (fun h => (hgt o h ho).ne')⟩,
    fun ⟨⟨o, ho, hp⟩, _⟩ => ⟨o, ho, hp.trans (hkv' o ho).symm⟩⟩

/-! ## 8. Upper-half copy, root/child splitting, and child-insertion lifting -/

/-- Split full node `c` (`2 * t - 1` keys) in place as the left `(t - 1)`-key half and initialize
newly allocated node `z` as the right `(t - 1)`-key half. -/
@[expose] def memCopyUpper (base t c z : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let ac := nodeAddr base t c
  let az := nodeAddr base t z
  let lf := mem ac
  let m1 := ArrayCopy.copyPrefix mem (ac + 2 + t) (az + 2) (t - 1)
  let m2 := ArrayCopy.copyPrefix m1 (ac + (2 * t + 1) + t) (az + (2 * t + 1)) (t - 1)
  let m3 := if lf = 0 then ArrayCopy.copyPrefix m2 (ac + 4 * t + t) (az + 4 * t) t else m2
  let m4 := Function.update m3 az lf
  let m5 := Function.update m4 (az + 1) (t - 1)
  Function.update m5 (ac + 1) (t - 1)

theorem memCopyUpper_outside {base t c z : ℕ} (ht : 2 ≤ t) (mem : ℕ → ℕ) (a : ℕ)
    (hac : a < nodeAddr base t c ∨ nodeAddr base t c + nodeStride t ≤ a)
    (haz : a < nodeAddr base t z ∨ nodeAddr base t z + nodeStride t ≤ a) :
    memCopyUpper base t c z mem a = mem a := by
  have hst : nodeStride t = 6 * t := rfl
  dsimp only [memCopyUpper]
  rw [Function.update_of_ne (hac.elim (fun _ => by nat_farkas) (fun _ => by nat_farkas))]
  rcases haz with haz | haz <;>
    simp (disch :=
      refine id ?_
      nat_farkas) only
      [Function.update_of_ne, ite_apply, copyPrefix_outside_lt, copyPrefix_outside_ge, ite_self]

theorem memCopyUpper_spec {l base t c z : ℕ} {mem : ℕ → ℕ}
    (ht : 2 ≤ t) (hv_c : ValidNode l base t mem c) (hs_c : SortedNode l base t mem c)
    (hfull : numKeys base t mem c = 2 * t - 1)
    (hz_fresh : z ∉ readNodeSet l base t mem c) :
    let mem₁ := memCopyUpper base t c z mem
    let k_med := keyAt base t mem c (t - 1)
    let v_med := valAt base t mem c (t - 1)
    ValidNode l base t mem₁ c ∧
      SortedNode l base t mem₁ c ∧
      numKeys base t mem₁ c = t - 1 ∧
      ValidNode l base t mem₁ z ∧
      SortedNode l base t mem₁ z ∧
      numKeys base t mem₁ z = t - 1 ∧
      readNodeSet l base t mem₁ c ⊆ readNodeSet l base t mem c ∧
      readNodeSet l base t mem₁ z ⊆ insert z (readNodeSet l base t mem c) ∧
      z ∉ readNodeSet l base t mem₁ c ∧
      c ∉ readNodeSet l base t mem₁ z ∧
      Disjoint (readNodeSet l base t mem₁ c) (readNodeSet l base t mem₁ z) ∧
      (∀ p ∈ (readTree l base t mem₁ c).toList, p.1 < k_med) ∧
      (∀ p ∈ (readTree l base t mem₁ z).toList, k_med < p.1) ∧
      (∀ p, p ∈ (readTree l base t mem c).toList ↔
        p ∈ (readTree l base t mem₁ c).toList ∨ p = (k_med, v_med) ∨
          p ∈ (readTree l base t mem₁ z).toList) := by
  set mem₁ := memCopyUpper base t c z mem
  have hcz : c ≠ z := fun heq => hz_fresh (heq ▸ self_mem_readNodeSet l base t mem c)
  have hst : nodeStride t = 6 * t := rfl
  have hsep := nodeAddr_sep base t hcz
  obtain ⟨hlf_c, hnk_c, hkey_c, hval_c, hlf_z, hnk_z, hkey_z, hval_z⟩ :
      leafFlag base t mem₁ c = leafFlag base t mem c ∧ numKeys base t mem₁ c = t - 1 ∧
      (∀ i < t - 1, keyAt base t mem₁ c i = keyAt base t mem c i) ∧
      (∀ i < t - 1, valAt base t mem₁ c i = valAt base t mem c i) ∧
      leafFlag base t mem₁ z = leafFlag base t mem c ∧ numKeys base t mem₁ z = t - 1 ∧
      (∀ i < t - 1, keyAt base t mem₁ z i = keyAt base t mem c (i + t)) ∧
      (∀ i < t - 1, valAt base t mem₁ z i = valAt base t mem c (i + t)) := by
    dsimp only [leafFlag, numKeys, keyAt, valAt, mem₁, memCopyUpper]
    generalize nodeAddr base t c = ac, nodeAddr base t z = az at hsep ⊢
    refine ⟨?_, ?_, fun i hi => ?_, fun i hi => ?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_⟩ <;>
      (rcases hsep with hsep | hsep <;>
        simp (disch :=
          refine id ?_
          nat_farkas) only
          [Function.update_of_ne, Function.update_self, ite_apply,
            copyPrefix_outside_lt, copyPrefix_outside_ge, ArrayCopy.copyPrefix_read, ite_self] <;>
        congr 1 <;> nat_farkas)
  cases l with
  | zero =>
    refine ⟨⟨hlf_c.trans hv_c.1, by nat_farkas, by nat_farkas⟩,
      fun i₁ i₂ h12 h2 => hkey_c i₁ (by nat_farkas) ▸ hkey_c i₂ (by nat_farkas) ▸
        hs_c i₁ i₂ h12 (by nat_farkas),
      hnk_c, ⟨hlf_z.trans hv_c.1, by nat_farkas, by nat_farkas⟩,
      fun i₁ i₂ h12 h2 => hkey_z i₁ (by nat_farkas) ▸ hkey_z i₂ (by nat_farkas) ▸
        hs_c _ _ (by nat_farkas) (by nat_farkas),
      hnk_z, Finset.Subset.refl _, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
      hz_fresh, by simpa only [readNodeSet, Finset.mem_singleton] using hcz,
      by simpa only [readNodeSet, Finset.disjoint_singleton] using hcz, ?_, ?_, ?_⟩
    · exact fun _ hp => let ⟨i, hi, hp⟩ := (mem_toList_readTree_zero ..).mp hp
        hp ▸ (hkey_c i (hnk_c ▸ hi)).trans_lt (hs_c i (t - 1) (hnk_c ▸ hi) (by nat_farkas))
    · exact fun _ hp => let ⟨i, hi, hp⟩ := (mem_toList_readTree_zero ..).mp hp
        hp ▸ (hs_c (t - 1) (i + t) (by nat_farkas) (by nat_farkas)).trans_eq
          (hkey_z i (hnk_z ▸ hi)).symm
    · intro p
      rw [mem_toList_readTree_zero, mem_toList_readTree_zero, mem_toList_readTree_zero,
        hfull, hnk_c, hnk_z]
      refine ⟨?_, ?_⟩
      · rintro ⟨i, hi, rfl⟩
        rcases lt_trichotomy i (t - 1) with hlt | rfl | hgt
        exacts [Or.inl ⟨i, hlt, by rw [hkey_c i hlt, hval_c i hlt]⟩, Or.inr (Or.inl rfl),
          Or.inr (Or.inr ⟨i - t, by nat_farkas, by rw [hkey_z _ (by nat_farkas),
            hval_z _ (by nat_farkas), Nat.sub_add_cancel (by nat_farkas)]⟩)]
      · rintro (⟨i, hi, rfl⟩ | rfl | ⟨i, hi, rfl⟩)
        exacts [⟨i, by nat_farkas, by rw [hkey_c i hi, hval_c i hi]⟩,
          ⟨t - 1, by nat_farkas, rfl⟩, ⟨i + t, by nat_farkas, by rw [hkey_z i hi, hval_z i hi]⟩]
  | succ l =>
    have hlf0 : mem (nodeAddr base t c) = 0 := hv_c.1
    obtain ⟨hcid_c, hcid_z⟩ : (∀ j < t, childAt base t mem₁ c j = childAt base t mem c j) ∧
        ∀ j < t, childAt base t mem₁ z j = childAt base t mem c (j + t) := by
      dsimp only [childAt, mem₁, memCopyUpper]
      rw [hlf0]
      generalize nodeAddr base t c = ac, nodeAddr base t z = az at hsep ⊢
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩ <;>
        (rcases hsep with hsep | hsep <;>
          simp (disch :=
            refine id ?_
            nat_farkas) only
            [↓reduceIte, Function.update_of_ne,
              copyPrefix_outside_lt, copyPrefix_outside_ge, ArrayCopy.copyPrefix_read])
      all_goals (congr 1; nat_farkas)
    have hchild_congr := fun j (hj : j < 2 * t) =>
      frame_subtree (mem' := mem₁) (by nat_farkas) (hv_c.child_valid (j := j) (by nat_farkas))
        fun w hw o ho => memCopyUpper_outside ht mem _
          (nodeAddr_outside (fun heq : w = c =>
            hv_c.not_mem_child_readNodeSet (j := j) (by nat_farkas) (heq ▸ hw)) ho)
          (nodeAddr_outside (fun heq : w = z =>
            hz_fresh (child_subset_readNodeSet l base t mem c j (by nat_farkas) (heq ▸ hw))) ho)
    have hwin {v off : ℕ} (hoff : off + t ≤ 2 * t) (hlfv : leafFlag base t mem₁ v = 0)
        (hnkv : numKeys base t mem₁ v = t - 1)
        (hkv : ∀ i < t - 1, keyAt base t mem₁ v i = keyAt base t mem c (i + off))
        (hcv : ∀ j < t, childAt base t mem₁ v j = childAt base t mem c (j + off))
        (hnv : ∀ j < t, v ∉ readNodeSet l base t mem (childAt base t mem c (j + off))) :=
      And.intro
        (window_valid (off := off) hv_c hlfv hnkv (by nat_farkas) (by nat_farkas) (by nat_farkas)
          (fun j _ => hcv j (by nat_farkas)) (fun j _ => (hchild_congr _ (by nat_farkas)).1)
          (fun j _ => (hchild_congr _ (by nat_farkas)).2.2.1)
          (fun j _ => (hchild_congr _ (by nat_farkas)).2.2.2.2) (fun j _ => hnv j (by nat_farkas)))
        (window_sorted (off := off) hs_c hnkv (by nat_farkas) hkv (fun j _ => hcv j (by nat_farkas))
          (fun j _ => (hchild_congr _ (by nat_farkas)).2.2.2.1 (hs_c.child_sorted (by nat_farkas)))
          (fun j _ => (hchild_congr _ (by nat_farkas)).2.1))
    obtain ⟨⟨hv_c', hset_c⟩, hs_c'⟩ := hwin (off := 0) (by nat_farkas) (hlf_c.trans hlf0) hnk_c
      hkey_c hcid_c fun j _ => hv_c.not_mem_child_readNodeSet (by nat_farkas)
    obtain ⟨⟨hv_z', hset_z⟩, hs_z'⟩ := hwin (off := t) (by nat_farkas) (hlf_z.trans hlf0) hnk_z
      hkey_z hcid_z fun j _ h =>
        hz_fresh (child_subset_readNodeSet l base t mem c _ (by nat_farkas) h)
    have hsub_c : readNodeSet (l + 1) base t mem₁ c ⊆ readNodeSet (l + 1) base t mem c :=
      fun x hx => ((hset_c x).1 hx).elim (fun h => h ▸ self_mem_readNodeSet ..)
        fun ⟨j, _, hx⟩ => child_subset_readNodeSet l base t mem c j (by nat_farkas) hx
    have hc_not_z : c ∉ readNodeSet (l + 1) base t mem₁ z := fun h =>
      ((hset_z c).1 h).elim hcz fun ⟨_, _, hx⟩ => hv_c.not_mem_child_readNodeSet (by nat_farkas) hx
    refine ⟨hv_c', hs_c', hnk_c, hv_z', hs_z', hnk_z, hsub_c,
      fun x hx => ((hset_z x).1 hx).elim (fun h => h ▸ Finset.mem_insert_self _ _)
        fun ⟨j, _, hx⟩ =>
          Finset.mem_insert_of_mem (child_subset_readNodeSet l base t mem c _ (by nat_farkas) hx),
      fun h => hz_fresh (hsub_c h), hc_not_z, Finset.disjoint_left.mpr fun x hxc hxz => by
        rcases (hset_c x).1 hxc with rfl | ⟨j₁, _, hx₁⟩
        · exact hc_not_z hxz
        rcases (hset_z x).1 hxz with rfl | ⟨j₂, _, hx₂⟩
        · exact hz_fresh (child_subset_readNodeSet l base t mem c j₁ (by nat_farkas) hx₁)
        exact Finset.disjoint_left.mp
          (hv_c.2.2.2.2 _ _ (by nat_farkas) (by nat_farkas) (by nat_farkas)) hx₁ hx₂, ?_, ?_, ?_⟩
    · intro p hp
      rw [mem_toList_readTree_succ, hnk_c] at hp
      exact hp.elim
        (fun ⟨i, hi, hp⟩ => hp ▸ (hkey_c i hi).trans_lt (hs_c.1 i (t - 1) hi (by nat_farkas)))
        fun ⟨j, _, hpj⟩ => hs_c.child_lt_key (by nat_farkas) (by nat_farkas)
          ((hchild_congr j (by nat_farkas)).2.1 ▸ hcid_c j (by nat_farkas) ▸ hpj)
    · intro p hp
      rw [mem_toList_readTree_succ, hnk_z] at hp
      exact hp.elim
        (fun ⟨i, hi, hp⟩ => hp ▸
          (hs_c.1 (t - 1) (i + t) (by nat_farkas) (by nat_farkas)).trans_eq (hkey_z i hi).symm)
        fun ⟨j, _, hpj⟩ => hs_c.key_lt_child (by nat_farkas) (by nat_farkas) (by nat_farkas)
          ((hchild_congr (j + t) (by nat_farkas)).2.1 ▸ hcid_z j (by nat_farkas) ▸ hpj)
    · intro p
      rw [mem_toList_readTree_succ, mem_toList_readTree_succ, mem_toList_readTree_succ,
        hfull, hnk_c, hnk_z]
      refine ⟨?_, ?_⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨j, _, hpj⟩)
        · rcases lt_trichotomy i (t - 1) with hlt | rfl | hgt
          exacts [Or.inl (Or.inl ⟨i, hlt, by rw [hkey_c i hlt, hval_c i hlt]⟩), Or.inr (Or.inl rfl),
            Or.inr (Or.inr (Or.inl ⟨i - t, by nat_farkas, by rw [hkey_z _ (by nat_farkas),
              hval_z _ (by nat_farkas), Nat.sub_add_cancel (by nat_farkas)]⟩))]
        · exact (lt_or_ge j t).elim
            (fun hlt => Or.inl (Or.inr ⟨j, by nat_farkas,
              by rwa [hcid_c j hlt, (hchild_congr j (by nat_farkas)).2.1]⟩))
            fun hge => Or.inr (Or.inr (Or.inr ⟨j - t, by nat_farkas, by
              rwa [hcid_z _ (by nat_farkas), (hchild_congr _ (by nat_farkas)).2.1,
                Nat.sub_add_cancel hge]⟩))
      · rintro ((⟨i, hi, rfl⟩ | ⟨j, _, hpj⟩) | rfl | (⟨i, hi, rfl⟩ | ⟨j, _, hpj⟩))
        exacts [Or.inl ⟨i, by nat_farkas, by rw [hkey_c i hi, hval_c i hi]⟩,
          Or.inr ⟨j, by nat_farkas,
            (hchild_congr j (by nat_farkas)).2.1 ▸ hcid_c j (by nat_farkas) ▸ hpj⟩,
          Or.inl ⟨t - 1, by nat_farkas, rfl⟩,
          Or.inl ⟨i + t, by nat_farkas, by rw [hkey_z i hi, hval_z i hi]⟩,
          Or.inr ⟨j + t, by nat_farkas,
            (hchild_congr (j + t) (by nat_farkas)).2.1 ▸ hcid_z j (by nat_farkas) ▸ hpj⟩]

/-- Bundled post-copy properties of the two halves `c` and `z` in a later memory `mem'` that
differs from `memCopyUpper` only on node `w`. -/
private def CopyUpperFrame (l base t c z w : ℕ) (mem mem' : ℕ → ℕ) : Prop :=
  ValidNode l base t mem' c ∧ SortedNode l base t mem' c ∧ numKeys base t mem' c = t - 1 ∧
    ValidNode l base t mem' z ∧ SortedNode l base t mem' z ∧ numKeys base t mem' z = t - 1 ∧
    readNodeSet l base t mem' c ⊆ readNodeSet l base t mem c ∧
    readNodeSet l base t mem' z ⊆ insert z (readNodeSet l base t mem c) ∧
    w ∉ readNodeSet l base t mem' c ∧ w ∉ readNodeSet l base t mem' z ∧
    Disjoint (readNodeSet l base t mem' c) (readNodeSet l base t mem' z) ∧
    (∀ p ∈ (readTree l base t mem' c).toList, p.1 < keyAt base t mem c (t - 1)) ∧
    (∀ p ∈ (readTree l base t mem' z).toList, keyAt base t mem c (t - 1) < p.1) ∧
    ∀ p, p ∈ (readTree l base t mem c).toList ↔
      p ∈ (readTree l base t mem' c).toList ∨
        p = (keyAt base t mem c (t - 1), valAt base t mem c (t - 1)) ∨
        p ∈ (readTree l base t mem' z).toList

/-- `memCopyUpper_spec` read in a later memory `mem'` that agrees with the copy on every node but
`w`, when `w` lies in neither half. -/
private theorem memCopyUpper_spec_frame {l base t c z w : ℕ} {mem mem' : ℕ → ℕ}
    (ht : 2 ≤ t) (hv_c : ValidNode l base t mem c) (hs_c : SortedNode l base t mem c)
    (hfull : numKeys base t mem c = 2 * t - 1) (hz_fresh : z ∉ readNodeSet l base t mem c)
    (hw_c : w ∉ readNodeSet l base t mem c) (hw_z : w ≠ z)
    (hframe : ∀ v ≠ w, ∀ o < nodeStride t,
      mem' (nodeAddr base t v + o) = memCopyUpper base t c z mem (nodeAddr base t v + o)) :
    CopyUpperFrame l base t c z w mem mem' := by
  obtain ⟨hv_c₁, hs_c₁, hnk_c₁, hv_z₁, hs_z₁, hnk_z₁, hsub_c₁, hsub_z₁, -, -, hdisj, hlt, hgt,
    hiff⟩ := memCopyUpper_spec ht hv_c hs_c hfull hz_fresh
  have hw_c₁ := fun h => hw_c (hsub_c₁ h)
  have hw_z₁ := fun h => (Finset.mem_insert.mp (hsub_z₁ h)).elim hw_z hw_c
  have hframe' {S : Finset ℕ} (hS : w ∉ S) v (hv : v ∈ S) := hframe v fun h => hS (h ▸ hv)
  obtain ⟨hvc', htr_c', hset_c', hsc', hnk_c'⟩ :=
    frame_subtree (by nat_farkas) hv_c₁ (hframe' hw_c₁)
  obtain ⟨hvz', htr_z', hset_z', hsz', hnk_z'⟩ :=
    frame_subtree (by nat_farkas) hv_z₁ (hframe' hw_z₁)
  exact ⟨hvc', hsc' hs_c₁, hnk_c'.trans hnk_c₁, hvz', hsz' hs_z₁, hnk_z'.trans hnk_z₁,
    hset_c' ▸ hsub_c₁, hset_z' ▸ hsub_z₁, hset_c' ▸ hw_c₁, hset_z' ▸ hw_z₁,
    hset_c' ▸ hset_z' ▸ hdisj, htr_c' ▸ hlt, htr_z' ▸ hgt, htr_c' ▸ htr_z' ▸ hiff⟩

/-- Split full root `oldRoot` (`2 * t - 1` keys), allocating right half `cnt` and new 1-key root
`cnt + 1`, and updating the arena header `mem base = cnt + 1, mem (base + 1) = cnt + 2`. -/
@[expose] def memSplitRoot (base t oldRoot cnt : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let k_med := keyAt base t mem oldRoot (t - 1)
  let v_med := valAt base t mem oldRoot (t - 1)
  let m1 := memCopyUpper base t oldRoot cnt mem
  let ar := nodeAddr base t (cnt + 1)
  let m2 := Function.update m1 ar 0
  let m3 := Function.update m2 (ar + 1) 1
  let m4 := Function.update m3 (ar + 2) k_med
  let m5 := Function.update m4 (ar + (2 * t + 1)) v_med
  let m6 := Function.update m5 (ar + 4 * t) oldRoot
  let m7 := Function.update m6 (ar + 4 * t + 1) cnt
  let m8 := Function.update m7 base (cnt + 1)
  Function.update m8 (base + 1) (cnt + 2)

theorem memSplitRoot_spec {l base t oldRoot cnt : ℕ} {mem : ℕ → ℕ}
    (ht : 2 ≤ t) (hv_r : ValidNode l base t mem oldRoot) (hs_r : SortedNode l base t mem oldRoot)
    (hfull : numKeys base t mem oldRoot = 2 * t - 1)
    (hrange : readNodeSet l base t mem oldRoot ⊆ Finset.range cnt) :
    let mem' := memSplitRoot base t oldRoot cnt mem
    mem' base = cnt + 1 ∧
      mem' (base + 1) = cnt + 2 ∧
      ValidNode (l + 1) base t mem' (cnt + 1) ∧
      SortedNode (l + 1) base t mem' (cnt + 1) ∧
      numKeys base t mem' (cnt + 1) = 1 ∧
      readNodeSet (l + 1) base t mem' (cnt + 1) ⊆ Finset.range (cnt + 2) ∧
      (readTree (l + 1) base t mem' (cnt + 1)).toList =
        (readTree l base t mem oldRoot).toList := by
  set mem' := memSplitRoot base t oldRoot cnt mem
  have hst : nodeStride t = 6 * t := rfl
  have hb_r := base_lt_nodeAddr base t (cnt + 1) 0
  have hfresh {x} (hx : cnt ≤ x) : x ∉ readNodeSet l base t mem oldRoot := fun h =>
    Nat.not_lt_of_ge hx (Finset.mem_range.mp (hrange h))
  obtain ⟨hv_c, hs_c, hnk_c, hv_z, hs_z, hnk_z, hsub_c, hsub_z, hnot_c, hnot_z, hdisj, hlt, hgt,
      hiff⟩ := memCopyUpper_spec_frame (w := cnt + 1) (mem' := mem') ht hv_r hs_r hfull
    (hfresh le_rfl) (hfresh (by nat_farkas)) (by nat_farkas) fun v hv o ho => by
      have hb_v := base_lt_nodeAddr base t v o
      rcases nodeAddr_sep base t hv with _ | _ <;>
        simp (disch :=
          refine id ?_
          nat_farkas) only [mem', memSplitRoot, Function.update_of_ne]
  obtain ⟨hlf_r, hnk_r, hk0_r, hv0_r, hc0_r, hc1_r, hb0_r⟩ :
      leafFlag base t mem' (cnt + 1) = 0 ∧ numKeys base t mem' (cnt + 1) = 1 ∧
      keyAt base t mem' (cnt + 1) 0 = keyAt base t mem oldRoot (t - 1) ∧
      valAt base t mem' (cnt + 1) 0 = valAt base t mem oldRoot (t - 1) ∧
      childAt base t mem' (cnt + 1) 0 = oldRoot ∧ childAt base t mem' (cnt + 1) 1 = cnt ∧
      mem' base = cnt + 1 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp (disch :=
        refine id ?_
        nat_farkas) only [leafFlag, numKeys, keyAt, valAt, childAt,
        mem', memSplitRoot, Function.update_of_ne, Function.update_self, Nat.add_zero]
  have hv_new : ValidNode (l + 1) base t mem' (cnt + 1) := by
    simp only [ValidNode, hnk_r]
    refine ⟨hlf_r, le_rfl, by nat_farkas,
      fun | 0, _ => ⟨hc0_r.symm ▸ hv_c, hc0_r.symm ▸ hnk_c.ge, hc0_r.symm ▸ hnot_c⟩
          | 1, _ => ⟨hc1_r.symm ▸ hv_z, hc1_r.symm ▸ hnk_z.ge, hc1_r.symm ▸ hnot_z⟩,
      fun | 0, 0, _, _, hne | 1, 1, _, _, hne => absurd rfl hne
          | 0, 1, _, _, _ => hc0_r.symm ▸ hc1_r.symm ▸ hdisj
          | 1, 0, _, _, _ => hc0_r.symm ▸ hc1_r.symm ▸ hdisj.symm⟩
  have hs_new : SortedNode (l + 1) base t mem' (cnt + 1) := by
    simp only [SortedNode, hnk_r]
    refine ⟨fun _ _ h12 h2 => absurd (h12.trans h2) (by nat_farkas),
      fun | 0, _ => hc0_r.symm ▸ hs_c | 1, _ => hc1_r.symm ▸ hs_z,
      fun | 0, _, p, hp => (hlt p (hc0_r ▸ hp)).trans_eq hk0_r.symm,
      fun | 0, _, p, hp => hk0_r.trans_lt (hgt p (hc1_r ▸ hp))⟩
  have hrange_new : readNodeSet (l + 1) base t mem' (cnt + 1) ⊆ Finset.range (cnt + 2) :=
    fun x hx => Finset.mem_range.mpr <| ((mem_readNodeSet_succ ..).mp hx).elim
      (· ▸ Nat.lt_succ_self _) fun ⟨j, hj, hx⟩ => match j, hnk_r ▸ hj with
      | 0, _ => (Finset.mem_range.mp (hrange (hsub_c (hc0_r ▸ hx)))).trans (by nat_farkas)
      | 1, _ => (Finset.mem_insert.mp (hsub_z (hc1_r ▸ hx))).elim (· ▸ by nat_farkas)
          fun hx' => (Finset.mem_range.mp (hrange hx')).trans (by nat_farkas)
  refine ⟨hb0_r, Function.update_self .., hv_new, hs_new, hnk_r, hrange_new,
    hs_new.isSortedAssoc.eq_of_forall_mem_iff hs_r.isSortedAssoc fun p => ?_⟩
  rw [mem_toList_readTree_succ, hnk_r, hiff]
  refine ⟨?_, ?_⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, hpj⟩)
    · exact Or.inr (Or.inl (Nat.lt_one_iff.mp hi ▸ by rw [hk0_r, hv0_r]))
    · match j, hj with
      | 0, _ => exact Or.inl (hc0_r ▸ hpj)
      | 1, _ => exact Or.inr (Or.inr (hc1_r ▸ hpj))
  · rintro (hpc | rfl | hpz)
    exacts [Or.inr ⟨0, by nat_farkas, hc0_r.symm ▸ hpc⟩,
      Or.inl ⟨0, Nat.zero_lt_one, by rw [hk0_r, hv0_r]⟩,
      Or.inr ⟨1, by nat_farkas, hc1_r.symm ▸ hpz⟩]

/-- Split full child `c = childAt u slot` (`2 * t - 1` keys) of non-full internal parent `u`
(`m ≤ 2 * t - 2`), allocating right half `cnt`, shifting `u`'s keys/values/children, inserting the
median at `slot`, and incrementing `mem (base + 1)` to `cnt + 1`. -/
@[expose] def memSplitChild (base t u m slot c cnt : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let k_med := keyAt base t mem c (t - 1)
  let v_med := valAt base t mem c (t - 1)
  let m1 := memCopyUpper base t c cnt mem
  let au := nodeAddr base t u
  let m2 := shiftArrRight (au + 2) m (m - slot) m1
  let m3 := shiftArrRight (au + (2 * t + 1)) m (m - slot) m2
  let m4 := shiftArrRight (au + 4 * t) (m + 1) (m - slot) m3
  let m5 := Function.update m4 (au + 2 + slot) k_med
  let m6 := Function.update m5 (au + (2 * t + 1) + slot) v_med
  let m7 := Function.update m6 (au + 4 * t + (slot + 1)) cnt
  let m8 := Function.update m7 (au + 1) (m + 1)
  Function.update m8 (base + 1) (cnt + 1)

theorem memSplitChild_outside {base t u m slot c cnt : ℕ} (ht : 2 ≤ t)
    (hm_le : m ≤ 2 * t - 2) (hslot : slot ≤ m) (mem : ℕ → ℕ) (a : ℕ)
    (hne_b1 : a ≠ base + 1)
    (hau : a < nodeAddr base t u ∨ nodeAddr base t u + nodeStride t ≤ a)
    (hac : a < nodeAddr base t c ∨ nodeAddr base t c + nodeStride t ≤ a)
    (haz : a < nodeAddr base t cnt ∨ nodeAddr base t cnt + nodeStride t ≤ a) :
    memSplitChild base t u m slot c cnt mem a = mem a := by
  have hst : nodeStride t = 6 * t := rfl
  rw [memSplitChild, Function.update_of_ne hne_b1]
  rcases hau with hau | hau <;>
    simp (disch :=
      refine id ?_
      nat_farkas) only
      [Function.update_of_ne, shiftArrRight_outside_lt, shiftArrRight_outside_gt]
  all_goals exact memCopyUpper_outside ht mem a hac haz

/-- Field readbacks of `memSplitChild` on the parent node `u`: the key count grows by one, the
median of `c` enters key slot `slot`, `cnt` enters child slot `slot + 1`, and the remaining keys
and children shift right past the insertion point. -/
private theorem memSplitChild_fields {base t u m slot c cnt : ℕ} {mem : ℕ → ℕ} (ht : 2 ≤ t)
    (hm : m ≤ 2 * t - 2) (hslot : slot ≤ m) (hu_ne_c : u ≠ c) (hu_ne_cnt : u ≠ cnt) :
    let mem' := memSplitChild base t u m slot c cnt mem
    leafFlag base t mem' u = leafFlag base t mem u ∧ numKeys base t mem' u = m + 1 ∧
      keyAt base t mem' u slot = keyAt base t mem c (t - 1) ∧
      valAt base t mem' u slot = valAt base t mem c (t - 1) ∧
      (∀ o < m, (keyAt base t mem' u (skipAt slot o), valAt base t mem' u (skipAt slot o)) =
        (keyAt base t mem u o, valAt base t mem u o)) ∧
      childAt base t mem' u (slot + 1) = cnt ∧
      ∀ o < m + 1, childAt base t mem' u (skipAt (slot + 1) o) = childAt base t mem u o := by
  intro mem'
  have hst : nodeStride t = 6 * t := rfl
  have hb := base_lt_nodeAddr base t u 0
  have hcu : ∀ a, nodeAddr base t u ≤ a → a < nodeAddr base t u + nodeStride t →
      memCopyUpper base t c cnt mem a = mem a := fun a h1 h2 =>
    memCopyUpper_outside ht mem a
      ((nodeAddr_sep base t hu_ne_c).imp (fun _ => by nat_farkas) fun _ => by nat_farkas)
      ((nodeAddr_sep base t hu_ne_cnt).imp (fun _ => by nat_farkas) fun _ => by nat_farkas)
  dsimp only [leafFlag, numKeys, keyAt, valAt, childAt, mem', memSplitChild]
  refine ⟨?_, ?_, ?_, ?_, fun o ho => ?_, ?_, fun o ho => ?_⟩
  all_goals try unfold skipAt
  all_goals try split_ifs
  all_goals simp (disch :=
      refine id ?_
      nat_farkas) only
      [Function.update_of_ne, Function.update_self, shiftArrRight_outside_lt,
        shiftArrRight_outside_gt, shiftArrRight_shifted, Nat.add_sub_cancel, hcu]

theorem memSplitChild_spec {l base t u slot cnt : ℕ} {mem : ℕ → ℕ}
    (ht : 2 ≤ t) (hv_u : ValidNode (l + 1) base t mem u) (hs_u : SortedNode (l + 1) base t mem u)
    (hm_nonfull : numKeys base t mem u ≤ 2 * t - 2)
    (hslot : slot ≤ numKeys base t mem u)
    (hfull : numKeys base t mem (childAt base t mem u slot) = 2 * t - 1)
    (hcnt_fresh : cnt ∉ readNodeSet (l + 1) base t mem u) :
    let m := numKeys base t mem u
    let c := childAt base t mem u slot
    let mem' := memSplitChild base t u m slot c cnt mem
    mem' (base + 1) = cnt + 1 ∧
      mem' base = mem base ∧
      ValidNode (l + 1) base t mem' u ∧
      SortedNode (l + 1) base t mem' u ∧
      numKeys base t mem' u = m + 1 ∧
      keyAt base t mem' u slot = keyAt base t mem c (t - 1) ∧
      valAt base t mem' u slot = valAt base t mem c (t - 1) ∧
      childAt base t mem' u slot = c ∧
      childAt base t mem' u (slot + 1) = cnt ∧
      numKeys base t mem' c = t - 1 ∧
      numKeys base t mem' cnt = t - 1 ∧
      readNodeSet (l + 1) base t mem' u ⊆ insert cnt (readNodeSet (l + 1) base t mem u) ∧
      (readTree (l + 1) base t mem' u).toList = (readTree (l + 1) base t mem u).toList := by
  set m := numKeys base t mem u
  set c := childAt base t mem u slot with hc
  have hst : nodeStride t = 6 * t := rfl
  have ⟨hlf_u, hm₁, _, hch_u, hdisj_u⟩ := hv_u
  have ⟨hkeys_u, hcs_u, hleft_u, hright_u⟩ := hs_u
  have hslot_lt1 : slot < m + 1 := by nat_farkas
  have hu_ne_c : u ≠ c := fun heq =>
    (hch_u slot hslot_lt1).2.2 ((congrArg (· ∈ readNodeSet l base t mem c) heq).mpr
      (self_mem_readNodeSet l base t mem c))
  have hu_ne_cnt : u ≠ cnt := fun heq =>
    hcnt_fresh (heq ▸ self_mem_readNodeSet (l + 1) base t mem u)
  -- Readbacks on `u` after the split:
  obtain ⟨hlf_u', hnk_u', hk_slot, hv_slot, hkv_u', hc_slot1, hcid_u'⟩ :=
    memSplitChild_fields (mem := mem) ht hm_nonfull hslot hu_ne_c hu_ne_cnt
  rw [hlf_u] at hlf_u'
  set mem' := memSplitChild base t u m slot c cnt mem
  have hc_slot : childAt base t mem' u slot = c := by
    simpa only [skipAt, Nat.lt_add_one, ↓reduceIte] using hcid_u' slot hslot_lt1
  obtain ⟨hv_c, hs_c, hnk_c, hv_z, hs_z, hnk_z, hsub_c, hsub_z, -, hnot_z, hdisj, hlt, hgt,
      hiff⟩ := memCopyUpper_spec_frame (c := c) (w := u) (mem' := mem') ht (hch_u slot hslot_lt1).1
    (hcs_u slot hslot_lt1) hfull
    (fun h => hcnt_fresh (child_subset_readNodeSet l base t mem u slot hslot_lt1 h))
    (hch_u slot hslot_lt1).2.2 hu_ne_cnt fun v hv o ho => by
      have hb := base_lt_nodeAddr base t v o
      rcases nodeAddr_sep base t hv with _ | _ <;>
        simp (disch :=
          refine id ?_
          nat_farkas) only
          [mem', memSplitChild, Function.update_of_ne,
            shiftArrRight_outside_lt, shiftArrRight_outside_gt]
  have hsib_congr := fun j (hj : j < m + 1) (hne : j ≠ slot) =>
    frame_subtree (mem' := mem') (by nat_farkas) (hch_u j hj).1 fun w hw o ho =>
      memSplitChild_outside ht hm_nonfull hslot mem _
        (by nat_farkas [base_lt_nodeAddr base t w o])
        (nodeAddr_outside (fun heq : w = u => (hch_u j hj).2.2 (heq ▸ hw)) ho)
        (nodeAddr_outside (fun heq : w = c =>
          Finset.disjoint_left.mp (hdisj_u j slot hj hslot_lt1 hne) hw
            (heq ▸ self_mem_readNodeSet l base t mem c)) ho)
        (nodeAddr_outside (fun heq : w = cnt =>
          hcnt_fresh (child_subset_readNodeSet l base t mem u j hj (heq ▸ hw))) ho)
  have hmed_in_c : (keyAt base t mem c (t - 1), valAt base t mem c (t - 1)) ∈
      (readTree l base t mem c).toList := (hiff _).mpr (Or.inr (Or.inl rfl))
  have hold o (ho : o < m + 1) : ValidNode l base t mem' (childAt base t mem u o) ∧
      SortedNode l base t mem' (childAt base t mem u o) ∧
      t - 1 ≤ numKeys base t mem' (childAt base t mem u o) ∧
      readNodeSet l base t mem' (childAt base t mem u o) ⊆
        readNodeSet l base t mem (childAt base t mem u o) ∧
      ∀ p ∈ (readTree l base t mem' (childAt base t mem u o)).toList,
        p ∈ (readTree l base t mem (childAt base t mem u o)).toList := by
    rcases eq_or_ne o slot with rfl | hos
    · rw [← hc, hnk_c]
      exact ⟨hv_c, hs_c, le_rfl, hsub_c, fun p hp => (hiff p).mpr (Or.inl hp)⟩
    · obtain ⟨hvs, htrs, hsets, hss, hnks⟩ := hsib_congr o ho hos
      exact ⟨hvs, hss (hcs_u o ho), hnks.symm ▸ (hch_u o ho).2.1, hsets.subset,
        fun _ hp => htrs ▸ hp⟩
  have hdisj_z o (ho : o < m + 1) : Disjoint (readNodeSet l base t mem' (childAt base t mem u o))
      (readNodeSet l base t mem' cnt) := by
    rcases eq_or_ne o slot with rfl | hos
    · exact hdisj
    rw [(hsib_congr o ho hos).2.2.1]
    refine Finset.disjoint_left.mpr fun x hx hxz =>
      (Finset.mem_insert.mp (hsub_z hxz)).elim
        (fun h => hcnt_fresh (child_subset_readNodeSet l base t mem u o ho (h ▸ hx)))
        fun hxc => Finset.disjoint_left.mp (hdisj_u o slot ho hslot_lt1 hos) hx hxc
  have hchild_old j (hj : j < m + 2) p
      (hp : p ∈ (readTree l base t mem' (childAt base t mem' u j)).toList) :
      ∃ o < m + 1, (o = j ∧ j ≤ slot ∨ o + 1 = j ∧ slot < j) ∧
        p ∈ (readTree l base t mem (childAt base t mem u o)).toList := by
    rcases eq_or_eq_skipAt (p := slot + 1) (by nat_farkas) hj with rfl | ⟨o, ho, rfl⟩
    · exact ⟨slot, hslot_lt1, Or.inr ⟨rfl, by nat_farkas⟩,
        (hiff p).mpr (Or.inr (Or.inr (hc_slot1 ▸ hp)))⟩
    · rw [hcid_u' o ho] at hp
      exact (skipAt_spec (slot + 1) o).elim
        (fun ⟨h, he⟩ => ⟨o, ho, Or.inl ⟨he.symm, by nat_farkas⟩, (hold o ho).2.2.2.2 p hp⟩)
        (fun ⟨h, he⟩ => ⟨o, ho, Or.inr ⟨he.symm, by nat_farkas⟩, (hold o ho).2.2.2.2 p hp⟩)
  have hv_u' : ValidNode (l + 1) base t mem' u := by
    simp only [ValidNode, hnk_u']
    refine ⟨hlf_u', by nat_farkas, by nat_farkas,
      (forall_lt_succ_skipAt (p := slot + 1) (by nat_farkas)).2 ⟨?_, fun o ho => ?_⟩, ?_⟩
    · exact ⟨hc_slot1.symm ▸ hv_z, (hc_slot1.symm ▸ hnk_z).ge, hc_slot1.symm ▸ hnot_z⟩
    · obtain ⟨hv, -, hnk, hsub, -⟩ := hold o ho
      rw [hcid_u' o ho]
      exact ⟨hv, hnk, fun h => (hch_u o ho).2.2 (hsub h)⟩
    · intro j₁ j₂ hj₁ hj₂ hne
      rcases eq_or_eq_skipAt (p := slot + 1) (by nat_farkas) hj₁ with h₁ | ⟨o₁, ho₁, rfl⟩ <;>
        rcases eq_or_eq_skipAt (p := slot + 1) (by nat_farkas) hj₂ with h₂ | ⟨o₂, ho₂, rfl⟩
      · exact absurd (h₁.trans h₂.symm) hne
      · exact h₁.symm ▸ hc_slot1.symm ▸ (hcid_u' o₂ ho₂).symm ▸ (hdisj_z o₂ ho₂).symm
      · exact h₂.symm ▸ hc_slot1.symm ▸ (hcid_u' o₁ ho₁).symm ▸ hdisj_z o₁ ho₁
      · rw [hcid_u' o₁ ho₁, hcid_u' o₂ ho₂]
        exact (hdisj_u o₁ o₂ ho₁ ho₂ fun h => hne (h ▸ rfl)).mono (hold o₁ ho₁).2.2.2.1
          (hold o₂ ho₂).2.2.2.1
  have hs_u' : SortedNode (l + 1) base t mem' u := by
    simp only [SortedNode, hnk_u']
    refine ⟨strict_skipAt hslot hkeys_u hk_slot (fun o ho => congrArg Prod.fst (hkv_u' o ho))
        (fun o ho => hs_u.key_lt_child (by nat_farkas) (by nat_farkas) hslot_lt1 hmed_in_c)
        (fun o ho ho' => hs_u.child_lt_key ho ho' hmed_in_c),
      (forall_lt_succ_skipAt (p := slot + 1) (by nat_farkas)).2
        ⟨hc_slot1 ▸ hs_z, fun o ho => (hcid_u' o ho).symm ▸ (hold o ho).2.1⟩,
      fun i hi p hp => ?_, fun i hi p hp => ?_⟩
    · rcases eq_or_eq_skipAt hslot hi with rfl | ⟨o, ho, rfl⟩
      · exact hk_slot.symm ▸ hlt p (hc_slot ▸ hp)
      obtain ⟨o', ho', hoj, hp'⟩ := hchild_old _ (by nat_farkas) p hp
      obtain rfl : o' = o := by
        rcases skipAt_spec slot o with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hoj with ⟨_, _⟩ | ⟨_, _⟩ <;>
          nat_farkas
      exact (Prod.mk.inj (hkv_u' o' ho)).1.symm ▸ hleft_u o' ho p hp'
    · rcases eq_or_eq_skipAt hslot hi with rfl | ⟨o, ho, rfl⟩
      · exact hk_slot.symm ▸ hgt p (hc_slot1 ▸ hp)
      obtain ⟨o', ho', hoj, hp'⟩ := hchild_old _ (by nat_farkas) p hp
      obtain rfl : o' = o + 1 := by
        rcases skipAt_spec slot o with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hoj with ⟨_, _⟩ | ⟨_, _⟩ <;>
          nat_farkas
      exact (Prod.mk.inj (hkv_u' o ho)).1.symm ▸ hright_u o ho p hp'
  have hsub_u' : readNodeSet (l + 1) base t mem' u ⊆
      insert cnt (readNodeSet (l + 1) base t mem u) := fun x hx => by
    rw [mem_readNodeSet_succ, hnk_u', exists_lt_succ_skipAt (p := slot + 1) (by nat_farkas)] at hx
    rcases hx with rfl | hx | ⟨o, ho, hx⟩
    exacts [Finset.mem_insert_of_mem (self_mem_readNodeSet _ _ _ _ _),
      Finset.insert_subset_insert _ (child_subset_readNodeSet l base t mem u slot hslot_lt1)
        (hsub_z (hc_slot1 ▸ hx)),
      Finset.mem_insert_of_mem
        (child_subset_readNodeSet l base t mem u o ho ((hold o ho).2.2.2.1 (hcid_u' o ho ▸ hx)))]
  refine ⟨Function.update_self ..,
    memSplitChild_outside ht hm_nonfull hslot mem base (by nat_farkas)
      (Or.inl (Nat.lt_of_succ_lt (base_lt_nodeAddr base t u 0)))
      (Or.inl (Nat.lt_of_succ_lt (base_lt_nodeAddr base t c 0)))
      (Or.inl (Nat.lt_of_succ_lt (base_lt_nodeAddr base t cnt 0))),
    hv_u', hs_u', hnk_u', hk_slot, hv_slot, hc_slot, hc_slot1, hnk_c, hnk_z, hsub_u',
    hs_u'.isSortedAssoc.eq_of_forall_mem_iff hs_u.isSortedAssoc fun p => ?_⟩
  have hkeys : (∃ i < m + 1, p = (keyAt base t mem' u i, valAt base t mem' u i)) ↔
      p = (keyAt base t mem c (t - 1), valAt base t mem c (t - 1)) ∨
        ∃ o < m, p = (keyAt base t mem u o, valAt base t mem u o) := by
    rw [exists_lt_succ_skipAt hslot, hk_slot, hv_slot,
      exists_congr fun o => and_congr_right fun ho => by rw [hkv_u' o ho]]
  have hkids : (∃ j < m + 1 + 1, p ∈ (readTree l base t mem' (childAt base t mem' u j)).toList) ↔
      p ∈ (readTree l base t mem' cnt).toList ∨ p ∈ (readTree l base t mem' c).toList ∨
        ∃ o < m, p ∈ (readTree l base t mem (childAt base t mem u (skipAt slot o))).toList := by
    rw [exists_lt_succ_skipAt (p := slot + 1) (by nat_farkas), hc_slot1,
      exists_congr fun o => and_congr_right fun ho => by rw [hcid_u' o ho],
      exists_lt_succ_skipAt hslot, exists_congr fun o => and_congr_right fun ho => by
        rw [(hsib_congr _ (by unfold skipAt; split_ifs <;> nat_farkas)
          (by unfold skipAt; split_ifs <;> nat_farkas)).2.1]]
  rw [mem_toList_readTree_succ, mem_toList_readTree_succ, hnk_u', hkeys, hkids,
    exists_lt_succ_skipAt hslot, hiff]
  refine ⟨?_, ?_⟩
  · rintro ((hmed | hkey) | hz | hc | hsib)
    exacts [Or.inr (Or.inl (Or.inr (Or.inl hmed))), Or.inl hkey,
      Or.inr (Or.inl (Or.inr (Or.inr hz))), Or.inr (Or.inl (Or.inl hc)), Or.inr (Or.inr hsib)]
  · rintro (hkey | (hc | hmed | hz) | hsib)
    exacts [Or.inl (Or.inr hkey), Or.inr (Or.inr (Or.inl hc)), Or.inl (Or.inl hmed),
      Or.inr (Or.inl hz), Or.inr (Or.inr (Or.inr hsib))]

/-- Lift a recursive subtree insertion at `c = childAt u slot` back up to internal node `u` when
`mem'` modifies no node in `readNodeSet (l + 1) base t mem u \ readNodeSet l base t mem c`. -/
theorem childInsert_spec {l base t u slot k v cnt cnt' : ℕ} {mem mem' : ℕ → ℕ}
    (ht : 2 ≤ t)
    (hv_u : ValidNode (l + 1) base t mem u)
    (hs_u : SortedNode (l + 1) base t mem u)
    (hslot : slot ≤ numKeys base t mem u)
    (hlt : ∀ i < slot, keyAt base t mem u i < k)
    (hgt : ∀ i, slot ≤ i → i < numKeys base t mem u → k < keyAt base t mem u i)
    (hrange : readNodeSet (l + 1) base t mem u ⊆ Finset.range cnt)
    (hframe : ∀ w_id, w_id ∉ readNodeSet l base t mem (childAt base t mem u slot) ∪
        Finset.Ico cnt cnt' →
      ∀ o < nodeStride t, mem' (nodeAddr base t w_id + o) = mem (nodeAddr base t w_id + o))
    (hv_c' : ValidNode l base t mem' (childAt base t mem u slot))
    (hs_c' : SortedNode l base t mem' (childAt base t mem u slot))
    (hnk_c' : t - 1 ≤ numKeys base t mem' (childAt base t mem u slot))
    (hsub_c' : readNodeSet l base t mem' (childAt base t mem u slot) ⊆
      readNodeSet l base t mem (childAt base t mem u slot) ∪ Finset.Ico cnt cnt')
    (htr_c' : (readTree l base t mem' (childAt base t mem u slot)).toList =
      Cslib.SortedAssoc.insert k v (readTree l base t mem (childAt base t mem u slot)).toList) :
    ValidNode (l + 1) base t mem' u ∧
      SortedNode (l + 1) base t mem' u ∧
      numKeys base t mem' u = numKeys base t mem u ∧
      readNodeSet (l + 1) base t mem' u ⊆
        readNodeSet (l + 1) base t mem u ∪ Finset.Ico cnt cnt' ∧
      (readTree (l + 1) base t mem' u).toList =
        Cslib.SortedAssoc.insert k v (readTree (l + 1) base t mem u).toList := by
  set m := numKeys base t mem u
  set c := childAt base t mem u slot
  have ⟨hlf_u, hm₁, hm₂, hch_u, hdisj_u⟩ := hv_u
  have ⟨hkeys_u, hcs_u, hleft_u, hright_u⟩ := hs_u
  have hslot_lt1 : slot < m + 1 := by nat_farkas
  have hu_in_range : u < cnt :=
    Finset.mem_range.mp (hrange (self_mem_readNodeSet (l + 1) base t mem u))
  have hu_not_mod : u ∉ readNodeSet l base t mem c ∪ Finset.Ico cnt cnt' := by
    simp only [Finset.mem_union, Finset.mem_Ico, not_or]
    exact ⟨(hch_u slot hslot_lt1).2.2, by nat_farkas⟩
  obtain ⟨hlf_u', hnk_u', hf⟩ := fields_eq_of_cells (by nat_farkas) (hframe u hu_not_mod)
  rw [hlf_u] at hlf_u'
  have hkey_u' i (hi : i < m) := (hf i (by nat_farkas)).1
  have hval_u' i (hi : i < m) := (hf i (by nat_farkas)).2.1
  have hcid_u' j (hj : j < m + 1) := (hf j (by nat_farkas)).2.2
  have hsib_congr := fun j (hj : j < m + 1) (hne : j ≠ slot) =>
    frame_subtree (mem' := mem') (by nat_farkas) (hch_u j hj).1 fun w hw o ho =>
      hframe w (by
        simp only [Finset.mem_union, Finset.mem_Ico, not_or]
        exact ⟨fun hwc => Finset.disjoint_left.mp (hdisj_u j slot hj hslot_lt1 hne) hw hwc,
          fun h => Nat.not_lt_of_ge h.1
            (Finset.mem_range.mp (hrange (child_subset_readNodeSet l base t mem u j hj hw)))⟩) o ho
  have hv_u'' : ValidNode (l + 1) base t mem' u := by
    simp only [ValidNode, hnk_u']
    refine ⟨hlf_u', hm₁, hm₂, fun j hj => ?_, fun j₁ j₂ hj₁ hj₂ hne => ?_⟩
    · rw [hcid_u' j hj]
      rcases eq_or_ne j slot with rfl | hjs
      · exact ⟨hv_c', hnk_c', fun hu_in => hu_not_mod (hsub_c' hu_in)⟩
      · obtain ⟨hvs, -, hsets, -, hnks⟩ := hsib_congr j hj hjs
        exact ⟨hvs, hnks.symm ▸ (hch_u j hj).2.1, hsets.symm ▸ (hch_u j hj).2.2⟩
    · wlog h2 : j₂ ≠ slot generalizing j₁ j₂
      · exact (this j₂ j₁ hj₂ hj₁ hne.symm (by have := of_not_not h2; nat_farkas)).symm
      rw [hcid_u' j₂ hj₂, (hsib_congr j₂ hj₂ h2).2.2.1, hcid_u' j₁ hj₁, Finset.disjoint_left]
      intro x hx₁ hx₂
      rcases eq_or_ne j₁ slot with rfl | h1
      · rcases Finset.mem_union.mp (hsub_c' hx₁) with hx₁ | hx₁
        · exact Finset.disjoint_left.mp (hdisj_u _ j₂ hslot_lt1 hj₂ hne) hx₁ hx₂
        · exact Nat.not_lt_of_ge (Finset.mem_Ico.mp hx₁).1
            (Finset.mem_range.mp (hrange (child_subset_readNodeSet l base t mem u j₂ hj₂ hx₂)))
      · exact Finset.disjoint_left.mp (hdisj_u j₁ j₂ hj₁ hj₂ hne)
          ((hsib_congr j₁ hj₁ h1).2.2.1 ▸ hx₁) hx₂
  have hs_u'' : SortedNode (l + 1) base t mem' u := by
    simp only [SortedNode, hnk_u']
    refine ⟨fun i₁ i₂ h12 h2 =>
      hkey_u' i₁ (h12.trans h2) ▸ hkey_u' i₂ h2 ▸ hkeys_u i₁ i₂ h12 h2,
      fun j hj => by
        rw [hcid_u' j hj]
        rcases eq_or_ne j slot with rfl | hjs
        exacts [hs_c', (hsib_congr j hj hjs).2.2.2.1 (hcs_u j hj)],
      fun i hi p hp => ?_, fun i hi p hp => ?_⟩
    · rw [hcid_u' i (Nat.lt_succ_of_lt hi)] at hp
      rw [hkey_u' i hi]
      rcases eq_or_ne i slot with rfl | his
      · exact (Cslib.SortedAssoc.eq_or_mem_of_mem_insert (htr_c' ▸ hp)).elim
          (fun h => (congrArg Prod.fst h).trans_lt (hgt i le_rfl hi)) (hleft_u i hi p)
      · exact hleft_u i hi p ((hsib_congr i (Nat.lt_succ_of_lt hi) his).2.1 ▸ hp)
    · rw [hcid_u' (i + 1) (Nat.succ_lt_succ hi)] at hp
      rw [hkey_u' i hi]
      rcases eq_or_ne (i + 1) slot with his1 | his1
      · exact (Cslib.SortedAssoc.eq_or_mem_of_mem_insert (htr_c' ▸ his1 ▸ hp)).elim
          (fun h => (hlt i (by nat_farkas)).trans_eq (congrArg Prod.fst h).symm)
          (fun hp' => hright_u i hi p (his1 ▸ hp'))
      · exact hright_u i hi p ((hsib_congr (i + 1) (Nat.succ_lt_succ hi) his1).2.1 ▸ hp)
  have hsub_u'' : readNodeSet (l + 1) base t mem' u ⊆
      readNodeSet (l + 1) base t mem u ∪ Finset.Ico cnt cnt' := fun x hx => by
    rw [mem_readNodeSet_succ, hnk_u'] at hx
    rcases hx with rfl | ⟨j, hj, hx⟩
    · exact Finset.mem_union_left _ (self_mem_readNodeSet _ _ _ _ _)
    rw [hcid_u' j hj] at hx
    rcases eq_or_ne j slot with rfl | hjs
    · exact (Finset.mem_union.mp (hsub_c' hx)).elim
        (fun hxc => Finset.mem_union_left _
          (child_subset_readNodeSet l base t mem u j hslot_lt1 hxc))
        (Finset.mem_union_right _)
    · exact Finset.mem_union_left _
        (child_subset_readNodeSet l base t mem u j hj ((hsib_congr j hj hjs).2.2.1 ▸ hx))
  have hsort_old := hs_u.isSortedAssoc
  have hsort_c_old := (hcs_u slot hslot_lt1).isSortedAssoc
  refine ⟨hv_u'', hs_u'', hnk_u', hsub_u'',
    hs_u''.isSortedAssoc.eq_of_forall_mem_iff
      (Cslib.SortedAssoc.isSortedAssoc_insert hsort_old) fun p => ?_⟩
  rw [Cslib.SortedAssoc.mem_insert_iff hsort_old, mem_toList_readTree_succ,
    mem_toList_readTree_succ, hnk_u']
  refine ⟨?_, ?_⟩
  · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, hpj⟩)
    · rw [hkey_u' i hi, hval_u' i hi]
      exact Or.inr ⟨Or.inl ⟨i, hi, rfl⟩,
        (lt_or_ge i slot).elim (fun h => (hlt i h).ne) (fun h => (hgt i h hi).ne')⟩
    · rw [hcid_u' j hj] at hpj
      rcases eq_or_ne j slot with rfl | hjs
      · exact ((Cslib.SortedAssoc.mem_insert_iff hsort_c_old).mp (htr_c' ▸ hpj)).imp_right
          fun ⟨hp_old, hne⟩ => ⟨Or.inr ⟨j, hslot_lt1, hp_old⟩, hne⟩
      · rw [(hsib_congr j hj hjs).2.1] at hpj
        exact Or.inr ⟨Or.inr ⟨j, hj, hpj⟩, (lt_or_gt_of_ne hjs).elim
          (fun h => ((hs_u.child_lt_key le_rfl (h.trans_le hslot) hpj).trans (hlt j h)).ne)
          (fun h => (lt_trans (hgt slot le_rfl (by nat_farkas))
            (hs_u.key_lt_child (by nat_farkas) h hj hpj)).ne')⟩
  · rintro (rfl | ⟨⟨i, hi, rfl⟩ | ⟨j, hj, hpj⟩, hne_k⟩)
    · exact Or.inr ⟨slot, hslot_lt1,
        (hcid_u' slot hslot_lt1).symm ▸ htr_c'.symm ▸ Cslib.SortedAssoc.mem_insert_self⟩
    · exact Or.inl ⟨i, hi, by rw [hkey_u' i hi, hval_u' i hi]⟩
    · refine Or.inr ⟨j, hj, ?_⟩
      rw [hcid_u' j hj]
      rcases eq_or_ne j slot with rfl | hjs
      · exact htr_c'.symm ▸ (Cslib.SortedAssoc.mem_insert_iff hsort_c_old).mpr (Or.inr ⟨hpj, hne_k⟩)
      · rwa [(hsib_congr j hj hjs).2.1]

end Cslib.DataStructure.BTree.WordRAM
