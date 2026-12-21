/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.ORAM.PathORAM.Tree
public import CslibFrontier.Init

import Mathlib.Combinatorics.Enumerative.Catalan.Tree
import Mathlib.Data.Fintype.Powerset

/-!
# Rooted-Subtree Enumeration and Outer-Boundary Geometry for Path ORAM

Combinatorial tree-counting and boundary-geometry lemmas used in the Path ORAM stash-overflow
analysis ([StefanovEtAl2013], [StefanovEtAl2018], `arXiv:1202.5150v3` §§5.2–5.3):

* `card_rootSubtree_le_four_pow`: a prefix-free Euler-tour / DFS binary encoding bounds the number
  of size-`k` rooted subtrees of the depth-`L` binary tree by `4 ^ k`
  (`arXiv:1202.5150v3` §5.2, p. 13, `C_n ≤ 4^n`).
* `subtreeLeaves`, `outerBoundary`, and `outerBoundary_card_le`: every rooted subtree `T` has at
  most `T.card + 1` leaves and immediate outer-boundary nodes combined, and the outer boundary
  forms a path antichain covering all leaves outside `T` (`arXiv:1202.5150v3` §5.3, p. 14,
  Definition 2, Table 3, Fig. 2, `|Ê| = n - l + 1`).

## Main definitions

* `Cslib.Crypto.Protocols.ORAM.PathORAM.subtreeLeaves`: leaves of `Fin (2 ^ L)` contained in `T`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.outerBoundary`: tree nodes outside `T` whose parent lies
  in `T`.

## Main results

* `Cslib.Crypto.Protocols.ORAM.PathORAM.card_rootSubtree_le_four_pow`: at most `4 ^ k` rooted
  subtrees of depth `L` have cardinality `k`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.outerBoundary_card_le`:
  `(subtreeLeaves T).card + (outerBoundary T).card ≤ T.card + 1`.
* `Cslib.Crypto.Protocols.ORAM.PathORAM.exists_outerBoundary_of_notMem`,
  `outerBoundary_antichain`, `card_leaves_onPath`: path partition properties of `outerBoundary T`.

## References

* [StefanovEtAl2013] Emil Stefanov, Marten van Dijk, Elaine Shi, Christopher W. Fletcher,
  Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely Simple Oblivious RAM
  Protocol*, ACM CCS 2013, pp. 299–310.
* [StefanovEtAl2018] Emil Stefanov, Marten van Dijk, Elaine Shi, T.-H. Hubert Chan,
  Christopher W. Fletcher, Ling Ren, Xiangyao Yu, Srinivas Devadas, *Path ORAM: An Extremely
  Simple Oblivious RAM Protocol*, J. ACM 65(4), Art. 18, 2018 (`arXiv:1202.5150v3` §§5.2–5.3).
-/

public section

namespace Cslib.Crypto.Protocols.ORAM.PathORAM

/-- `RootSubtree L` is finite via its underlying node set `T.nodes : Finset (PathNode L)`. -/
noncomputable instance {L : ℕ} : Fintype (RootSubtree L) :=
  @Fintype.ofFinite _ (by
    exact Finite.of_injective (fun T : RootSubtree L => T.nodes) fun T₁ T₂ h => by
      cases T₁
      cases T₂
      simp_all)

/-! ### Binary-Tree Encoding and Counting Rooted Subtrees -/

private lemma subNodes_split {L : ℕ} {S : Finset (PathNode L)} {v : PathNode L} (hv : v ∈ S)
    (h : v.level.val < L) :
    S.filter (isAncestor v · = true) =
        insert v (S.filter (isAncestor (leftChild v h) · = true) ∪
          S.filter (isAncestor (rightChild v h) · = true)) ∧
      v ∉ S.filter (isAncestor (leftChild v h) · = true) ∪
        S.filter (isAncestor (rightChild v h) · = true) ∧
      Disjoint (S.filter (isAncestor (leftChild v h) · = true))
        (S.filter (isAncestor (rightChild v h) · = true)) := by
  refine ⟨Finset.ext fun x => ?_, ?_, Finset.disjoint_left.mpr fun x h₁ h₂ =>
      isAncestor_leftChild_disjoint_rightChild v h x
        ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩⟩
  · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, ← and_or_left,
      ← isAncestor_sub_cases h]
    exact ⟨fun ⟨hx, ha⟩ => (eq_or_ne x v).imp_right fun hne => ⟨hx, ha, hne⟩,
      fun h => h.elim (fun e => e.symm ▸ ⟨hv, isAncestor_refl _⟩) fun ⟨hx, ha, _⟩ => ⟨hx, ha⟩⟩
  · simp only [Finset.mem_union, Finset.mem_filter, ← and_or_left, ← isAncestor_sub_cases h]
    exact fun h => h.2.2 rfl

private def toBinaryTree {L : ℕ} (S : Finset (PathNode L)) (v : PathNode L) : BinaryTree Unit :=
  if v ∈ S then
    if h : v.level.val < L then
      .node () (toBinaryTree S (leftChild v h)) (toBinaryTree S (rightChild v h))
    else .node () .nil .nil
  else .nil
termination_by L - v.level.val
decreasing_by
  all_goals
    simp only [leftChild, rightChild]
    omega

private lemma subNodes_leaf {L : ℕ} {S : Finset (PathNode L)} {v : PathNode L} (hv : v ∈ S)
    (hvL : v.level.val = L) : S.filter (isAncestor v · = true) = {v} :=
  Finset.ext fun x => by
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨_, ha⟩ => isAncestor_leaf_eq hvL ha, fun h => h.symm ▸ ⟨hv, isAncestor_refl _⟩⟩

private lemma subNodes_empty {L : ℕ} {S : Finset (PathNode L)}
    (hcl : ∀ {a b}, isAncestor a b = true → b ∈ S → a ∈ S) {v : PathNode L} (hv : v ∉ S) :
    S.filter (isAncestor v · = true) = ∅ :=
  Finset.filter_eq_empty_iff.mpr fun _ hx ha => hv (hcl ha hx)

private lemma toBinaryTree_numNodes {L : ℕ} {S : Finset (PathNode L)}
    (hcl : ∀ {a b}, isAncestor a b = true → b ∈ S → a ∈ S) (v : PathNode L) :
    (toBinaryTree S v).numNodes = (S.filter (isAncestor v · = true)).card := by
  induction v using PathNode.ind with
  | leaf v hvL =>
    rw [toBinaryTree, dite_eq_right (Nat.not_lt.mpr hvL.ge)]
    split_ifs with hv
    · simp [BinaryTree.numNodes, subNodes_leaf hv hvL]
    · simp [BinaryTree.numNodes, subNodes_empty hcl hv]
  | node v hL ihL ihR =>
    rw [toBinaryTree, dite_eq_left hL]
    split_ifs with hv
    · obtain ⟨hs, hnotin, hdisj⟩ := subNodes_split hv hL
      rw [hs, Finset.card_insert_of_notMem hnotin, Finset.card_union_of_disjoint hdisj,
        BinaryTree.numNodes, ihL, ihR]
    · simp [BinaryTree.numNodes, subNodes_empty hcl hv]

private lemma toBinaryTree_inj {L : ℕ} {S₁ S₂ : Finset (PathNode L)}
    (hc₁ : ∀ {a b}, isAncestor a b = true → b ∈ S₁ → a ∈ S₁)
    (hc₂ : ∀ {a b}, isAncestor a b = true → b ∈ S₂ → a ∈ S₂)
    (v : PathNode L) (heq : toBinaryTree S₁ v = toBinaryTree S₂ v) :
    S₁.filter (isAncestor v · = true) = S₂.filter (isAncestor v · = true) := by
  induction v using PathNode.ind with
  | leaf v hvL =>
    rw [toBinaryTree, toBinaryTree] at heq
    by_cases h₁ : v ∈ S₁ <;> by_cases h₂ : v ∈ S₂ <;>
      simp only [h₁, h₂, dite_eq_right (Nat.not_lt.mpr hvL.ge), ↓reduceIte, reduceCtorEq] at heq
    · rw [subNodes_leaf h₁ hvL, subNodes_leaf h₂ hvL]
    · rw [subNodes_empty hc₁ h₁, subNodes_empty hc₂ h₂]
  | node v hL ihL ihR =>
    rw [toBinaryTree, toBinaryTree] at heq
    by_cases h₁ : v ∈ S₁ <;> by_cases h₂ : v ∈ S₂ <;>
      simp only [h₁, h₂, dite_eq_left hL, ↓reduceIte, reduceCtorEq] at heq
    · obtain ⟨_, hl, hr⟩ := BinaryTree.node.inj heq
      rw [(subNodes_split h₁ hL).1, (subNodes_split h₂ hL).1, ihL hl, ihR hr]
    · rw [subNodes_empty hc₁ h₁, subNodes_empty hc₂ h₂]

/-- At most `4 ^ k` rooted subtrees of depth `L` have size `k`. -/
theorem card_rootSubtree_le_four_pow (L k : ℕ) :
    (Finset.univ.filter fun T : RootSubtree L => T.card = k).card ≤ 4 ^ k := by
  have hsub (T : RootSubtree L) :
      T.nodes.filter (isAncestor (rootNode L) · = true) = T.nodes :=
    Finset.filter_true_of_mem fun x _ => isAncestor_rootNode x
  refine (Finset.card_le_card_of_injOn (fun T : RootSubtree L => toBinaryTree T.nodes (rootNode L))
    (fun T hT => BinaryTree.mem_treesOfNumNodesEq.mpr <|
      (toBinaryTree_numNodes (fun h => T.mem_of_isAncestor h) _).trans <|
        (congrArg _ (hsub T)).trans (Finset.mem_filter.mp hT).2)
    (fun T₁ _ T₂ _ heq => by
      have h := (hsub T₁).symm.trans <| (toBinaryTree_inj (fun h => T₁.mem_of_isAncestor h)
        (fun h => T₂.mem_of_isAncestor h) (rootNode L) heq).trans (hsub T₂)
      match T₁, T₂, h with | ⟨_, _, _⟩, ⟨_, _, _⟩, rfl => rfl)).trans ?_
  rw [BinaryTree.treesOfNumNodesEq_card_eq_catalan, catalan_eq_centralBinom_div]
  exact (Nat.div_le_self _ _).trans (Nat.centralBinom_le_four_pow k)

/-! ### Subtree Leaves and Outer-Boundary Antichain -/

/-- Leaves `y : Fin (2 ^ L)` whose leaf node lies inside the rooted subtree `T`. -/
@[expose] def subtreeLeaves {L : ℕ} (T : RootSubtree L) : Finset (Fin (2 ^ L)) :=
  Finset.univ.filter fun y => leafNode L y ∈ T.nodes

/-- Tree nodes immediately outside `T` (not in `T`, with parent in `T`). -/
@[expose] def outerBoundary {L : ℕ} (T : RootSubtree L) : Finset (PathNode L) :=
  Finset.univ.filter fun w => w ∉ T.nodes ∧ 0 < w.level.val ∧ parentNode w ∈ T.nodes

/-- The leaves inside `T` together with the outer boundary of `T` have total size at most
`T.card + 1`. -/
theorem outerBoundary_card_le {L : ℕ} (T : RootSubtree L) :
    (subtreeLeaves T).card + (outerBoundary T).card ≤ T.card + 1 := by
  let C := T.nodes.erase (rootNode L) ∪ outerBoundary T
  have hpos_C {u} (hu : u ∈ C) : 0 < u.level.val ∧ parentNode u ∈ T.nodes := by
    rcases Finset.mem_union.mp hu with h1 | h2
    · obtain ⟨hne, huT⟩ := Finset.mem_erase.mp h1
      exact ⟨Nat.pos_of_ne_zero fun h0 =>
        hne (isAncestor_eq_of_level_eq (isAncestor_rootNode u) h0.symm).symm, T.closed_parent u huT⟩
    · exact (Finset.mem_filter.mp h2).2.2
  have hC_le : C.card ≤ ((T.nodes.filter (·.level.val < L)) ×ˢ Finset.range 2).card :=
    Finset.card_le_card_of_injOn (fun u => (parentNode u, u.index.val % 2))
      (fun u hu => Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨(hpos_C hu).2,
        (parentNode_level_val u).symm ▸
          Nat.sub_one_lt_of_le (hpos_C hu).1 (Nat.lt_succ_iff.mp u.level.isLt)⟩,
        Finset.mem_range.mpr (Nat.mod_lt _ (by decide))⟩)
      (fun u₁ hu₁ u₂ hu₂ heq => by
        have ⟨hp, hm⟩ := Prod.mk.inj heq
        have hlv := (parentNode_level_val u₁).symm.trans <|
          (congrArg (·.level.val) hp).trans (parentNode_level_val u₂)
        have hix := (parentNode_index_val u₁).symm.trans <|
          (congrArg (·.index.val) hp).trans (parentNode_index_val u₂)
        exact PathNode.ext (Fin.ext (Nat.sub_one_cancel (hpos_C hu₁).1 (hpos_C hu₂).1 hlv))
          (by omega))
  have hL_le : (subtreeLeaves T).card ≤ (T.nodes.filter (fun v => ¬ v.level.val < L)).card :=
    Finset.card_le_card_of_injOn (leafNode L)
      (fun _ hy => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hy).2, by simp [leafNode]⟩)
      (fun _ _ _ _ h => by simpa [leafNode] using h)
  have hpart := Finset.card_filter_add_card_filter_not (s := T.nodes) (·.level.val < L)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_filter.mp h2).2.1 (Finset.mem_of_mem_erase h1)),
    Finset.card_erase_of_mem T.root_mem, Finset.card_product, Finset.card_range] at hC_le
  have hpos : 1 ≤ T.nodes.card := Finset.card_pos.mpr T.nonempty
  dsimp only [RootSubtree.card] at *
  omega

/-- Every leaf outside `subtreeLeaves T` has an ancestor in `outerBoundary T`. -/
theorem exists_outerBoundary_of_notMem {L : ℕ} (T : RootSubtree L) {y : Fin (2 ^ L)}
    (hy : y ∉ subtreeLeaves T) : ∃ w ∈ outerBoundary T, onPath y w = true := by
  suffices ∀ d (w : PathNode L), w.level.val = d → w ∉ T.nodes → onPath y w = true →
      ∃ u ∈ outerBoundary T, onPath y u = true from
    this L (leafNode L y) rfl (by simpa [subtreeLeaves] using hy) (onPath_leafNode y)
  intro d
  induction d with
  | zero => exact fun w h0 hw _ =>
      absurd (isAncestor_eq_of_level_eq (isAncestor_rootNode w) h0.symm ▸ T.root_mem) hw
  | succ d ih =>
    exact fun w hwL hw hyw =>
      if hp : parentNode w ∈ T.nodes then
        ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw, by omega, hp⟩, hyw⟩
      else
        ih (parentNode w) (by simp [parentNode_level_val, hwL]) hp
          (onPath_of_isAncestor (isAncestor_parent w) hyw)

/-- No leaf path meets two distinct nodes of `outerBoundary T`. -/
theorem outerBoundary_antichain {L : ℕ} {T : RootSubtree L} {y : Fin (2 ^ L)}
    {w₁ w₂ : PathNode L} (h1 : w₁ ∈ outerBoundary T) (h2 : w₂ ∈ outerBoundary T)
    (hy1 : onPath y w₁ = true) (hy2 : onPath y w₂ = true) : w₁ = w₂ := by
  wlog hle : w₁.level.val ≤ w₂.level.val generalizing w₁ w₂
  · exact (this h2 h1 hy2 hy1 (Nat.le_of_not_ge hle)).symm
  rcases hle.eq_or_lt with heq | hlt
  · exact isAncestor_eq_of_level_eq (isAncestor_of_onPath_of_le hy1 hy2 heq.le) heq
  · exact absurd (T.mem_of_isAncestor (isAncestor_of_onPath_of_le hy1
      (onPath_of_isAncestor (isAncestor_parent w₂) hy2)
      (parentNode_level_val w₂ ▸ Nat.le_sub_one_of_lt hlt))
      (Finset.mem_filter.mp h2).2.2.2) (Finset.mem_filter.mp h1).2.1

/-- Exactly `2 ^ (L - w.level)` leaves have `w` on their root-to-leaf path. -/
theorem card_leaves_onPath {L : ℕ} (w : PathNode L) :
    (Finset.univ.filter fun y : Fin (2 ^ L) => onPath y w = true).card = 2 ^ (L - w.level.val) := by
  set d := 2 ^ (L - w.level.val) with hd_def
  have hd : 0 < d := Nat.pow_pos (by decide)
  have hpow : 2 ^ w.level.val * d = 2 ^ L := by
    rw [hd_def, ← pow_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.mp w.level.isLt)]
  refine (Finset.card_bij
    (fun r _ => ⟨w.index.val * d + r.val, (Nat.add_lt_add_left r.isLt _).trans_le <|
      (Nat.succ_mul w.index.val d).symm.trans_le
        ((Nat.mul_le_mul_right d w.index.isLt).trans_eq hpow)⟩)
    (fun r _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      simp only [onPath, leafAncestor, decide_eq_true_eq, Fin.ext_iff, ← hd_def]
      rw [mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt r.isLt, add_zero]⟩)
    (fun _ _ _ _ h => Fin.ext (Nat.add_left_cancel (Fin.mk.inj h)))
    (fun y hy => ⟨⟨y.val % d, Nat.mod_lt _ hd⟩, Finset.mem_univ _, Fin.ext <| by
      simp only [Finset.mem_filter, onPath, leafAncestor, decide_eq_true_eq, Fin.ext_iff,
        ← hd_def] at hy
      simpa [hy.2, mul_comm] using Nat.div_add_mod y.val d⟩)).symm.trans (by simp)

end Cslib.Crypto.Protocols.ORAM.PathORAM
