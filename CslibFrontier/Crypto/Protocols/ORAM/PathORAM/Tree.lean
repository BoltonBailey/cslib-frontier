/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.GeomSum

/-!
# Binary Tree Model for Path ORAM

Full binary tree of depth `L` (levels `0` through `L`) used by Path ORAM
([StefanovEtAl2013], [StefanovEtAl2018], `arXiv:1202.5150v3` §3): nodes (`PathNode L`),
root-to-leaf paths (`pathNode`, `onPath`), parent/child navigation (`parentNode`, `leftChild`,
`rightChild`), the ancestor partial order (`isAncestor`), and nonempty upward-closed rooted
subtrees (`RootSubtree L`).

## Main definitions

* `Cslib.Crypto.Protocols.ORAM.PathORAM.PathNode`: a node `(level, index)` in the depth-`L`
  full binary tree.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.onPath`: Boolean test for whether a node lies on a
  leaf's root-to-leaf path.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.isAncestor`: Boolean ancestor relation on `PathNode L`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.RootSubtree`: nonempty upward-closed subtree rooted at
  `rootNode L`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.SubtreeClosed`: upward-closed node subset below a given
  root node, shared by `RootSubtree` and bottom-up overflow inductions.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.PathNode.ind`: bottom-up induction principle on
  `PathNode L` (leaves `v.level.val = L`, internal nodes `v.level.val < L`).

## Main results

* `Cslib.Crypto.Protocols.ORAM.PathORAM.card_pathNode`: exact node count `2 ^ (L + 1) - 1` of
  `PathNode L`.

## References

* [StefanovEtAl2013] Emil Stefanov, Marten van Dijk, Elaine Shi, Christopher W. Fletcher,
  Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely Simple Oblivious RAM
  Protocol*, ACM CCS 2013, pp. 299–310.
* [StefanovEtAl2018] Emil Stefanov, Marten van Dijk, Elaine Shi, T.-H. Hubert Chan,
  Christopher W. Fletcher, Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely
  Simple Oblivious RAM Protocol*, J. ACM 65(4), Art. 18, 2018 (`arXiv:1202.5150v3` §3).
-/

public section

namespace Cslib.Crypto.Protocols.ORAM.PathORAM

/-- A node in the full binary tree of depth `L` (levels `0` through `L`). -/
structure PathNode (L : ℕ) where
  /-- Tree level (`0` at the root, `L` at the leaves). -/
  level : Fin (L + 1)
  /-- Zero-based horizontal position among the `2 ^ level` nodes at `level`. -/
  index : Fin (2 ^ level.val)
  deriving DecidableEq

/-- Extensionality for `PathNode L` via level equality and horizontal index value equality. -/
theorem PathNode.ext {L : ℕ} {u v : PathNode L}
    (hlev : u.level = v.level) (hidx : u.index.val = v.index.val) : u = v := by
  rcases u with ⟨lu, iu⟩
  rcases v with ⟨lv, iv⟩
  dsimp only at hlev hidx
  subst hlev
  congr 1
  exact Fin.ext hidx

instance (L : ℕ) : Fintype (PathNode L) where
  elems := (Finset.univ : Finset (Fin (L + 1))).biUnion fun ℓ =>
    (Finset.univ : Finset (Fin (2 ^ ℓ.val))).map
      ⟨fun i => ⟨ℓ, i⟩, fun _ _ h => by
        cases h
        rfl⟩
  complete v := Finset.mem_biUnion.mpr ⟨v.level, Finset.mem_univ _,
    Finset.mem_map.mpr ⟨v.index, Finset.mem_univ _, rfl⟩⟩

/-- The root node at level `0`. -/
@[expose] def rootNode (L : ℕ) : PathNode L :=
  ⟨0, ⟨0, by simp⟩⟩

/-- The leaf node at level `L` corresponding to `leaf : Fin (2 ^ L)`. -/
@[expose] def leafNode (L : ℕ) (leaf : Fin (2 ^ L)) : PathNode L :=
  ⟨⟨L, Nat.lt_succ_self L⟩, leaf⟩

/-- Horizontal index of the ancestor of `leaf` at level `ℓ`. -/
@[expose] def leafAncestor (L : ℕ) (leaf : Fin (2 ^ L)) (ℓ : Fin (L + 1)) : Fin (2 ^ ℓ.val) :=
  ⟨leaf.val / 2 ^ (L - ℓ.val), by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← pow_add,
      Nat.add_sub_cancel' (Nat.lt_succ_iff.mp ℓ.isLt)]
    exact leaf.isLt⟩

/-- The node on `leaf`'s root-to-leaf path at level `ℓ`. -/
@[expose] def pathNode {L : ℕ} (leaf : Fin (2 ^ L)) (ℓ : Fin (L + 1)) : PathNode L :=
  ⟨ℓ, leafAncestor L leaf ℓ⟩

/-- Boolean predicate checking whether node `v` lies on the root-to-leaf path for `leaf`. -/
@[expose] def onPath {L : ℕ} (leaf : Fin (2 ^ L)) (v : PathNode L) : Bool :=
  decide (v.index = leafAncestor L leaf v.level)

/-- Parent of a node in the binary tree (`rootNode L` maps to itself). -/
@[expose] def parentNode {L : ℕ} (v : PathNode L) : PathNode L :=
  if h : 0 < v.level.val then
    ⟨⟨v.level.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) v.level.isLt⟩,
      ⟨v.index.val / 2, by
        have hp : 2 ^ v.level.val = 2 ^ (v.level.val - 1) * 2 := by
          conv_lhs => rw [← Nat.sub_add_cancel h, pow_succ]
        rw [Nat.div_lt_iff_lt_mul (by decide), ← hp]
        exact v.index.isLt⟩⟩
  else
    rootNode L

/-- Left child of an internal node (`v.level.val < L`). -/
@[expose] def leftChild {L : ℕ} (v : PathNode L) (h : v.level.val < L) : PathNode L :=
  ⟨⟨v.level.val + 1, Nat.succ_lt_succ h⟩, ⟨2 * v.index.val, by simp [pow_succ', v.index.isLt]⟩⟩

/-- Right child of an internal node (`v.level.val < L`). -/
@[expose] def rightChild {L : ℕ} (v : PathNode L) (h : v.level.val < L) : PathNode L :=
  ⟨⟨v.level.val + 1, Nat.succ_lt_succ h⟩,
    ⟨2 * v.index.val + 1, by
      have := v.index.isLt
      simp [pow_succ']
      omega⟩⟩

/-- `isAncestor u v = true` iff `u` is an ancestor of `v` (reflexively, allowing `u = v`). -/
@[expose] def isAncestor {L : ℕ} (u v : PathNode L) : Bool :=
  decide (u.level.val ≤ v.level.val ∧ u.index.val = v.index.val / 2 ^ (v.level.val - u.level.val))

/-- Every leaf's path contains the root node. -/
theorem onPath_rootNode {L : ℕ} (leaf : Fin (2 ^ L)) : onPath leaf (rootNode L) = true := by
  simpa [onPath, rootNode, leafAncestor, Fin.ext_iff] using (Nat.div_eq_of_lt leaf.isLt).symm

/-- Every leaf's path contains its own leaf node. -/
theorem onPath_leafNode {L : ℕ} (leaf : Fin (2 ^ L)) : onPath leaf (leafNode L leaf) = true := by
  simp [onPath, leafNode, leafAncestor]

/-- Every node `pathNode leaf ℓ` lies on `leaf`'s path. -/
@[simp]
theorem onPath_pathNode {L : ℕ} (leaf : Fin (2 ^ L)) (ℓ : Fin (L + 1)) :
    onPath leaf (pathNode leaf ℓ) = true := by
  simp [onPath, pathNode]

/-- Taking the parent decreases the tree level by one (saturating at `0`). -/
theorem parentNode_level_val {L : ℕ} (v : PathNode L) :
    (parentNode v).level.val = v.level.val - 1 := by
  unfold parentNode
  split_ifs
  · rfl
  · simp [rootNode]
    omega

/-- Taking the parent halves the horizontal index. -/
theorem parentNode_index_val {L : ℕ} (v : PathNode L) :
    (parentNode v).index.val = v.index.val / 2 := by
  rcases v with ⟨⟨ℓ, hℓ⟩, ⟨i, hi⟩⟩
  cases ℓ with
  | zero =>
    change (0 : ℕ) = i / 2
    have : i < 2 ^ 0 := hi
    omega
  | succ _ =>
    simp [parentNode]

/-- The parent of `leftChild v h` is `v`. -/
theorem parentNode_leftChild {L : ℕ} (v : PathNode L) (h : v.level.val < L) :
    parentNode (leftChild v h) = v := by
  refine PathNode.ext (Fin.ext ?_) ?_
  · rw [parentNode_level_val]
    simp [leftChild]
  · rw [parentNode_index_val]
    simp [leftChild]

/-- The parent of `rightChild v h` is `v`. -/
theorem parentNode_rightChild {L : ℕ} (v : PathNode L) (h : v.level.val < L) :
    parentNode (rightChild v h) = v := by
  refine PathNode.ext (Fin.ext ?_) ?_
  · rw [parentNode_level_val]
    simp [rightChild]
  · rw [parentNode_index_val]
    simp only [rightChild]
    omega

/-- `isAncestor` is reflexive. -/
theorem isAncestor_refl {L : ℕ} (v : PathNode L) : isAncestor v v = true := by
  simp [isAncestor]

/-- The root node is an ancestor of every node. -/
theorem isAncestor_rootNode {L : ℕ} (v : PathNode L) : isAncestor (rootNode L) v = true := by
  simpa [isAncestor, rootNode] using (Nat.div_eq_of_lt v.index.isLt).symm

/-- `isAncestor` is transitive. -/
theorem isAncestor_trans {L : ℕ} {u v w : PathNode L}
    (huv : isAncestor u v = true) (hvw : isAncestor v w = true) : isAncestor u w = true := by
  rw [isAncestor, decide_eq_true_eq] at huv hvw ⊢
  refine ⟨le_trans huv.1 hvw.1, ?_⟩
  rw [huv.2, hvw.2, Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  omega

/-- An ancestor at the same level equals the node itself. -/
theorem isAncestor_eq_of_level_eq {L : ℕ} {u v : PathNode L}
    (huv : isAncestor u v = true) (hlev : u.level.val = v.level.val) : u = v := by
  rw [isAncestor, decide_eq_true_eq] at huv
  refine PathNode.ext (Fin.ext hlev) ?_
  rw [huv.2, hlev, Nat.sub_self, pow_zero, Nat.div_one]

/-- `isAncestor` is antisymmetric. -/
theorem isAncestor_antisymm {L : ℕ} {u v : PathNode L}
    (huv : isAncestor u v = true) (hvu : isAncestor v u = true) : u = v := by
  have h1 := huv
  have h2 := hvu
  rw [isAncestor, decide_eq_true_eq] at h1 h2
  exact isAncestor_eq_of_level_eq huv (le_antisymm h1.1 h2.1)

/-- The parent of any node is an ancestor of that node. -/
theorem isAncestor_parent {L : ℕ} (v : PathNode L) : isAncestor (parentNode v) v = true := by
  by_cases h0 : 0 < v.level.val
  · have hsub : v.level.val - (v.level.val - 1) = 1 := by omega
    simp [isAncestor, parentNode_level_val, parentNode_index_val, hsub]
  · simp [parentNode, h0, isAncestor_rootNode]

/-- Any internal node is an ancestor of its left child. -/
theorem isAncestor_leftChild {L : ℕ} (v : PathNode L) (h : v.level.val < L) :
    isAncestor v (leftChild v h) = true := by
  simpa [parentNode_leftChild v h] using isAncestor_parent (leftChild v h)

/-- Any internal node is an ancestor of its right child. -/
theorem isAncestor_rightChild {L : ℕ} (v : PathNode L) (h : v.level.val < L) :
    isAncestor v (rightChild v h) = true := by
  simpa [parentNode_rightChild v h] using isAncestor_parent (rightChild v h)

/-- Being an ancestor of `leafNode L leaf` is equivalent to lying on `leaf`'s path. -/
theorem isAncestor_leafNode_iff {L : ℕ} (v : PathNode L) (leaf : Fin (2 ^ L)) :
    isAncestor v (leafNode L leaf) = onPath leaf v := by
  apply Bool.eq_iff_iff.mpr
  rw [isAncestor, onPath, decide_eq_true_eq, decide_eq_true_eq]
  simp only [leafNode, leafAncestor, Fin.ext_iff]
  exact ⟨fun h => h.2, fun h => ⟨Nat.lt_succ_iff.mp v.level.isLt, h⟩⟩

/-- Ancestors of a node on `leaf`'s path also lie on `leaf`'s path. -/
theorem onPath_of_isAncestor {L : ℕ} {leaf : Fin (2 ^ L)} {u v : PathNode L}
    (huv : isAncestor u v = true) (hv : onPath leaf v = true) : onPath leaf u = true := by
  rw [← isAncestor_leafNode_iff] at hv ⊢
  exact isAncestor_trans huv hv

/-- Two nodes on the same leaf's path are ordered by `isAncestor` according to level. -/
theorem isAncestor_of_onPath_of_le {L : ℕ} {leaf : Fin (2 ^ L)} {u v : PathNode L}
    (hu : onPath leaf u = true) (hv : onPath leaf v = true) (hle : u.level.val ≤ v.level.val) :
    isAncestor u v = true := by
  simp only [onPath, leafAncestor, decide_eq_true_eq, Fin.ext_iff] at hu hv
  rw [isAncestor, decide_eq_true_eq]
  refine ⟨hle, ?_⟩
  rw [hu, hv, Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  have := Nat.lt_succ_iff.mp v.level.isLt
  omega

/-- Two ancestors of a common descendant are ordered by `isAncestor` according to level. -/
theorem isAncestor_total_of_ancestor {L : ℕ} {u v w : PathNode L}
    (hu : isAncestor u w = true) (hv : isAncestor v w = true) (hle : u.level.val ≤ v.level.val) :
    isAncestor u v = true := by
  rw [isAncestor, decide_eq_true_eq] at hu hv ⊢
  refine ⟨hle, ?_⟩
  rw [hu.2, hv.2, Nat.div_div_eq_div_mul, ← pow_add]
  congr 2
  omega

/-- `u` is an ancestor of `v` iff `u = v` or `v` lies in the left or right child subtree of `u`. -/
theorem isAncestor_iff_cases {L : ℕ} {u v : PathNode L} :
    isAncestor u v = true ↔
      u = v ∨ ∃ h : u.level.val < L,
        isAncestor (leftChild u h) v = true ∨ isAncestor (rightChild u h) v = true := by
  constructor
  · intro huv
    by_cases heq : u = v
    · exact Or.inl heq
    · right
      have huv' := huv
      rw [isAncestor, decide_eq_true_eq] at huv'
      have hlt := lt_of_le_of_ne huv'.1 fun h => heq (isAncestor_eq_of_level_eq huv h)
      refine ⟨lt_of_lt_of_le hlt (Nat.lt_succ_iff.mp v.level.isLt), ?_⟩
      set q := v.index.val / 2 ^ (v.level.val - (u.level.val + 1))
      have hq : q / 2 = u.index.val := by
        rw [Nat.div_div_eq_div_mul, ← pow_succ,
          show v.level.val - (u.level.val + 1) + 1 = v.level.val - u.level.val by omega]
        exact huv'.2.symm
      rcases Nat.mod_two_eq_zero_or_one q with hq0 | hq1
      · left
        rw [isAncestor, decide_eq_true_eq]
        refine ⟨hlt, ?_⟩
        change 2 * u.index.val = q
        omega
      · right
        rw [isAncestor, decide_eq_true_eq]
        refine ⟨hlt, ?_⟩
        change 2 * u.index.val + 1 = q
        omega
  · rintro (rfl | ⟨h, hc | hc⟩)
    · exact isAncestor_refl _
    · exact isAncestor_trans (isAncestor_leftChild u h) hc
    · exact isAncestor_trans (isAncestor_rightChild u h) hc

/-- Subtrees under `leftChild` and `rightChild` are disjoint. -/
theorem isAncestor_leftChild_disjoint_rightChild {L : ℕ} (v : PathNode L) (h : v.level.val < L)
    (u : PathNode L) :
    ¬ (isAncestor (leftChild v h) u = true ∧ isAncestor (rightChild v h) u = true) := by
  rintro ⟨hL, hR⟩
  rw [isAncestor, decide_eq_true_eq] at hL hR
  simp only [leftChild, rightChild] at hL hR
  omega

/-- Strict descendants of an internal node split into left and right child subtrees. -/
theorem isAncestor_sub_cases {L : ℕ} {v u : PathNode L} (h : v.level.val < L) :
    (isAncestor v u = true ∧ u ≠ v) ↔
      isAncestor (leftChild v h) u = true ∨ isAncestor (rightChild v h) u = true := by
  constructor
  · rintro ⟨hvu, hne⟩
    exact (isAncestor_iff_cases.mp hvu).elim (absurd ·.symm hne) (·.2)
  · rintro (hL | hR)
    · refine ⟨isAncestor_trans (isAncestor_leftChild v h) hL, fun heq => ?_⟩
      subst heq
      rw [isAncestor, decide_eq_true_eq] at hL
      simp only [leftChild] at hL
      omega
    · refine ⟨isAncestor_trans (isAncestor_rightChild v h) hR, fun heq => ?_⟩
      subst heq
      rw [isAncestor, decide_eq_true_eq] at hR
      simp only [rightChild] at hR
      omega

/-- Any node in a leaf's subtree equals that leaf. -/
theorem isAncestor_leaf_eq {L : ℕ} {v u : PathNode L} (hvL : v.level.val = L)
    (hvu : isAncestor v u = true) : u = v := by
  have : u.level.val ≤ L := Nat.lt_succ_iff.mp u.level.isLt
  have hvu' := hvu
  rw [isAncestor, decide_eq_true_eq] at hvu'
  exact (isAncestor_eq_of_level_eq hvu (by omega)).symm

/-- Any node on `leaf`'s path equals `pathNode leaf v.level`. -/
theorem eq_pathNode_of_onPath {L : ℕ} {leaf : Fin (2 ^ L)} {v : PathNode L}
    (hv : onPath leaf v = true) : v = pathNode leaf v.level := by
  rw [onPath, decide_eq_true_eq] at hv
  exact PathNode.ext rfl (congrArg Fin.val hv)

/-- If `c` is a strict ancestor of `u`, then `c` is also an ancestor of `parentNode u`. -/
theorem isAncestor_parent_of_ne {L : ℕ} {c u : PathNode L}
    (hc : isAncestor c u = true) (hne : u ≠ c) : isAncestor c (parentNode u) = true := by
  have hc' := hc
  rw [isAncestor, decide_eq_true_eq] at hc ⊢
  have hlt := lt_of_le_of_ne hc.1 fun h => hne (isAncestor_eq_of_level_eq hc' h).symm
  simp only [parentNode_level_val, parentNode_index_val]
  refine ⟨by omega, ?_⟩
  rw [hc.2, show u.level.val - c.level.val = (u.level.val - 1 - c.level.val) + 1 by omega,
    pow_succ', Nat.mul_comm 2, ← Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
    Nat.div_div_eq_div_mul, Nat.mul_comm 2]

/-- Bottom-up induction principle on `PathNode L`: a property holds at every node if it holds
at every leaf (`v.level.val = L`) and at every internal node (`h : v.level.val < L`) whenever it
holds at `leftChild v h` and `rightChild v h`. -/
theorem PathNode.ind {L : ℕ} {P : PathNode L → Prop}
    (leaf : ∀ v : PathNode L, v.level.val = L → P v)
    (node : ∀ (v : PathNode L) (h : v.level.val < L),
      P (leftChild v h) → P (rightChild v h) → P v) (v : PathNode L) : P v := by
  have hgen : ∀ d (u : PathNode L), L - u.level.val = d → P u := fun d => by
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro u hd
      by_cases h : u.level.val < L
      · have hL : L - (leftChild u h).level.val < d := by
          simp only [leftChild]
          omega
        have hR : L - (rightChild u h).level.val < d := by
          simp only [rightChild]
          omega
        exact node u h (ih _ hL (leftChild u h) rfl) (ih _ hR (rightChild u h) rfl)
      · have huL : u.level.val = L := by
          have := Nat.lt_succ_iff.mp u.level.isLt
          omega
        exact leaf u huL
  exact hgen _ v rfl

/-- A finite set of nodes under `root` that is upward-closed under `parentNode` below `root`. -/
structure SubtreeClosed {L : ℕ} (root : PathNode L) (nodes : Finset (PathNode L)) : Prop where
  /-- Every node in `nodes` lies in the subtree rooted at `root`. -/
  isAncestor_root : ∀ u ∈ nodes, isAncestor root u = true
  /-- Every node in `nodes` other than `root` has its parent in `nodes`. -/
  closed_parent : ∀ u ∈ nodes, u ≠ root → parentNode u ∈ nodes

/-- Any ancestor `c` of a node `u ∈ S` in a `SubtreeClosed root S` set belongs to `S` provided
`root` is an ancestor of `c`. -/
theorem SubtreeClosed.mem_of_isAncestor {L : ℕ} {root c : PathNode L} {S : Finset (PathNode L)}
    (hcl : SubtreeClosed root S) (hrc : isAncestor root c = true) :
    ∀ {u}, isAncestor c u = true → u ∈ S → c ∈ S := by
  intro u hu hw
  suffices h : ∀ d w, w.level.val - c.level.val = d → isAncestor c w = true → w ∈ S → c ∈ S from
    h _ u rfl hu hw
  intro d
  induction d with
  | zero =>
    intro w hd hcw hw
    have h' := hcw
    rw [isAncestor, decide_eq_true_eq] at h'
    simpa [isAncestor_eq_of_level_eq hcw (by omega)] using hw
  | succ d ih =>
    intro w hd hcw hw
    have h' := hcw
    rw [isAncestor, decide_eq_true_eq] at h'
    have hne_c : w ≠ c := by
      intro h
      subst h
      simp at hd
    have hne_r : w ≠ root := by
      intro h
      subst h
      have := isAncestor_antisymm hrc hcw
      exact hne_c this
    have hsub : (parentNode w).level.val - c.level.val = d := by
      rw [parentNode_level_val]
      omega
    exact ih (parentNode w) hsub (isAncestor_parent_of_ne hcw hne_c)
      (hcl.closed_parent w hw hne_r)

/-- Any nonempty `SubtreeClosed root S` set contains `root`. -/
theorem SubtreeClosed.mem_root {L : ℕ} {root : PathNode L} {S : Finset (PathNode L)}
    (hcl : SubtreeClosed root S) (hne : S.Nonempty) : root ∈ S :=
  let ⟨_, hu⟩ := hne
  hcl.mem_of_isAncestor (isAncestor_refl root) (hcl.isAncestor_root _ hu) hu

/-- A nonempty rooted subtree of the depth-`L` binary tree (upward-closed under `parentNode`). -/
structure RootSubtree (L : ℕ) where
  /-- The finite set of tree nodes belonging to the subtree. -/
  nodes : Finset (PathNode L)
  /-- A rooted subtree is nonempty (in particular, it contains `rootNode L`). -/
  nonempty : nodes.Nonempty
  /-- A rooted subtree is upward-closed under `parentNode`. -/
  closed_parent : ∀ v ∈ nodes, parentNode v ∈ nodes
  deriving DecidableEq

/-- Cardinality (number of nodes) of a rooted subtree. -/
abbrev RootSubtree.card {L : ℕ} (T : RootSubtree L) : ℕ :=
  T.nodes.card

/-- Every `RootSubtree L` is `SubtreeClosed` at `rootNode L`. -/
theorem RootSubtree.subtreeClosed {L : ℕ} (T : RootSubtree L) :
    SubtreeClosed (rootNode L) T.nodes :=
  ⟨fun u _ => isAncestor_rootNode u, fun u hu _ => T.closed_parent u hu⟩

/-- Rooted subtrees are upward-closed under `isAncestor`. -/
theorem RootSubtree.mem_of_isAncestor {L : ℕ} (T : RootSubtree L) {u v : PathNode L}
    (huv : isAncestor u v = true) (hv : v ∈ T.nodes) : u ∈ T.nodes :=
  T.subtreeClosed.mem_of_isAncestor (isAncestor_rootNode u) huv hv

/-- Every rooted subtree contains the root node. -/
theorem RootSubtree.root_mem {L : ℕ} (T : RootSubtree L) : rootNode L ∈ T.nodes :=
  T.subtreeClosed.mem_root T.nonempty

/-- Exact node count of the depth-`L` full binary tree: `2 ^ (L + 1) - 1`. -/
theorem card_pathNode (L : ℕ) : Fintype.card (PathNode L) = 2 ^ (L + 1) - 1 := by
  let e : PathNode L ≃ Σ ℓ : Fin (L + 1), Fin (2 ^ ℓ.val) :=
    ⟨fun v => ⟨v.level, v.index⟩, fun x => ⟨x.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range]
  simpa [Nat.div_one] using Nat.geomSum_eq (by decide : 2 ≤ 2) (L + 1)

end Cslib.Crypto.Protocols.ORAM.PathORAM
