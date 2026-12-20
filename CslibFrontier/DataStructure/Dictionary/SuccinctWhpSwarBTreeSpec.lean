/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpSwarBTree
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Subtree Correctness and Node-Splitting Lemmas for the SWAR B+-Tree

This module proves sorted SWAR rank routing (`swarRank_sorted_spec`, `branch_child_routing`),
subtree lookup, deletion, and in-place value update (`btreeLookup_eq_of_subtree`,
`btreeDelete_subtree_spec`, `btreeUpdate_subtree_spec`), unified proactive full-node splitting
(`splitFullNode_spec`, `splitRootIfFull_spec`), and leaf insertion (`finishLeafInsert_leaf_spec`)
for the top-down split-only SWAR B+-tree defined in
`CslibFrontier.DataStructure.Dictionary.SuccinctWhpSwarBTree`.

## Main results

* `Cslib.DataStructure.Dictionary.SuccinctWhp.btreeLookup_eq_of_subtree`:
  exact lookup agreement `btreeLookup ... sl q = mapFn q`.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.btreeDelete_subtree_spec`,
  `Cslib.DataStructure.Dictionary.SuccinctWhp.btreeUpdate_subtree_spec`:
  preservation of `ValidSubtree` and non-increasing `potential` under deletion and update.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.splitFullNode_spec`,
  `Cslib.DataStructure.Dictionary.SuccinctWhp.splitRootIfFull_spec`:
  proactive node splitting with excess-key split-potential drop.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.finishLeafInsert_leaf_spec`:
  exact map refinement and count bound for leaf insertion/overwrite.
* `Cslib.DataStructure.Dictionary.SuccinctWhp.ValidSubtree.rootIdx_lt_alloc`,
  `Cslib.DataStructure.Dictionary.SuccinctWhp.ValidSubtree.root_metaCount_le`,
  `Cslib.DataStructure.Dictionary.SuccinctWhp.validSubtree_root_bounds_gen`,
  `Cslib.DataStructure.Dictionary.SuccinctWhp.rootValsWord_lt`,
  `Cslib.DataStructure.Dictionary.SuccinctWhp.splitFullNode_bits_lt`,
  `Cslib.DataStructure.Dictionary.SuccinctWhp.splitFullChild_next_valid`: shared root allocation,
  count bounds, packed bit-width bounds, and child-split validity preservation.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul,
  *Modern Hashing Made Simple*, Section 4][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SuccinctWhp

open Finset
open scoped BigOperators

/-! ## Section 1: Sorted SWAR rank characterization, descent, lookup, delete, and update -/

/-- A strictly increasing lane array is weakly increasing. -/
private theorem lanes_le {f : ℕ → ℕ} {cnt : ℕ} (hmono : ∀ i j, i < j → j < cnt → f i < f j) :
    ∀ i j, i ≤ j → j < cnt → f i ≤ f j :=
  fun i j hij hj => hij.eq_or_lt.elim (· ▸ le_rfl) fun h => (hmono i j h hj).le

/-- Partition property of `swarRank` on a strictly increasing lane array:
`r ≤ cnt`, lanes `< r` are `< q`, and lanes `r .. cnt - 1` are `≥ q`. -/
theorem swarRank_sorted_spec {fpBits capLanes cnt q keysWord : ℕ}
    (hcnt : cnt < capLanes) (hcap : capLanes < 2 ^ (fpBits + 2))
    (hq : q < 2 ^ fpBits) (hkw : keysWord < 2 ^ (cnt * (fpBits + 2)))
    (hlanes : ∀ j < cnt, laneGet (fpBits + 2) keysWord j < 2 ^ fpBits)
    (hmono : ∀ i j, i < j → j < cnt →
      laneGet (fpBits + 2) keysWord i < laneGet (fpBits + 2) keysWord j) :
    let r := swarRank fpBits capLanes cnt q keysWord
    r ≤ cnt ∧
      (∀ j < r, laneGet (fpBits + 2) keysWord j < q) ∧
      (∀ j, r ≤ j → j < cnt → q ≤ laneGet (fpBits + 2) keysWord j) := by
  refine ⟨swarRank_le_cnt fpBits capLanes cnt q keysWord, ?_⟩
  rw [swarRank_eq_count_lt hcnt hcap hq hkw hlanes]
  refine ⟨fun j hj => ?_, fun j hrj hjc => ?_⟩
  · by_contra hnq
    refine hj.not_ge ((card_le_card fun k hk => ?_).trans_eq (card_range j))
    simp only [mem_filter, mem_range] at hk ⊢
    exact not_le.mp fun hjk => hnq ((lanes_le hmono _ _ hjk hk.1).trans_lt hk.2)
  · by_contra hlt_q
    refine (Nat.lt_succ_of_le hrj).not_ge
      ((card_range (j + 1)).symm.trans_le (card_le_card fun k hk => ?_))
    simp only [mem_filter, mem_range] at hk ⊢
    exact ⟨by omega, (lanes_le hmono _ _ (Nat.le_of_lt_succ hk) hjc).trans_lt (not_le.mp hlt_q)⟩

/-- Internal branch routing: `swarRank` selects the unique child interval `[childLo r, childHi r]`
containing `q`, and every other child interval is disjoint from `{q}`. -/
theorem branch_child_routing {isRoot : Bool} {fpBits W_val tMin alloc idx cnt lo hi q : ℕ}
    {nodes : ℕ → BTreeNode} {mapFn : ℕ → Option ℕ} {cs : Fin (cnt + 1) → BTreeTree}
    (ht2 : 2 ≤ tMin) (hcap : 2 * tMin < 2 ^ (fpBits + 2))
    (hv : ValidSubtree isRoot fpBits W_val tMin alloc nodes lo hi mapFn (.branch idx cnt cs))
    (hhi : hi < 2 ^ fpBits) (hqlo : lo ≤ q) (hqhi : q ≤ hi) :
    let W_key := fpBits + 2
    let nd := nodes idx
    let r := swarRank fpBits (2 * tMin) cnt q nd.keysWord
    r ≤ cnt ∧
      childLo W_key lo nd.keysWord r ≤ q ∧
      q ≤ childHi W_key hi cnt nd.keysWord r ∧
      (∀ i : Fin (cnt + 1), i.val ≠ r →
        ∀ q', childLo W_key lo nd.keysWord i.val ≤ q' →
          q' ≤ childHi W_key hi cnt nd.keysWord i.val → q' ≠ q) := by
  obtain ⟨_, _, hdeg, hcnt_le, hkw, _, hlo0, hhi_last, hmono, _, _, _, _⟩ := hv
  have hcnt1 : 1 ≤ cnt := by cases isRoot <;> simp at hdeg <;> omega
  have hle := lanes_le hmono
  obtain ⟨hr_le, hlt_r, hge_r⟩ := swarRank_sorted_spec (capLanes := 2 * tMin)
    (by omega) hcap (hqhi.trans_lt hhi) hkw
    (fun j hj => (hle _ _ (Nat.le_sub_one_of_lt hj) (by omega)).trans_lt (hhi_last.trans hhi)) hmono
  refine ⟨hr_le, ?_, ?_, fun i hne q' hq'_lo hq'_hi heq => ?_⟩
  · clear hmono hle hge_r
    grind [childLo]
  · clear hmono hle hlt_r
    grind [childHi]
  · subst heq
    have := hle (swarRank fpBits (2 * tMin) cnt q' (nodes idx).keysWord) (i.val - 1)
    clear hmono hle
    grind [childLo, childHi]

/-- Generic root-to-leaf structural lemma for `descendToLeaf`: reaches the unique leaf covering `q`,
and any valid in-place replacement of that leaf lifts back to the whole subtree `T` with identical
`rootIdx`, `nodeSet`, `height`, and bounded `potential`. -/
private theorem descendToLeaf_reaches_leaf {isRoot : Bool}
    {fpBits W_val tMin alloc lo hi q fuel : ℕ}
    {nodes : ℕ → BTreeNode} {mapFn : ℕ → Option ℕ} {T : BTreeTree}
    (ht2 : 2 ≤ tMin) (hcap : 2 * tMin < 2 ^ (fpBits + 2))
    (hv : ValidSubtree isRoot fpBits W_val tMin alloc nodes lo hi mapFn T)
    (hhi : hi < 2 ^ fpBits) (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hfuel : T.height ≤ fuel) :
    ∃ cnt loL hiL,
      let leafIdx := descendToLeaf fpBits W_val tMin nodes fuel T.rootIdx q
      leafIdx ∈ T.nodeSet ∧
      loL ≤ q ∧ q ≤ hiL ∧ hiL ≤ hi ∧
      ValidSubtree false fpBits W_val tMin alloc nodes loL hiL mapFn (.leaf leafIdx cnt) ∧
      ∀ (cnt' : ℕ) (nd' : BTreeNode) (mapFn' : ℕ → Option ℕ),
        cnt' ≤ cnt →
        (∀ q', q' ≠ q → mapFn' q' = mapFn q') →
        ValidSubtree false fpBits W_val tMin alloc (Function.update nodes leafIdx nd')
          loL hiL mapFn' (.leaf leafIdx cnt') →
        ∃ T' : BTreeTree,
          T'.rootIdx = T.rootIdx ∧
          T'.nodeSet = T.nodeSet ∧
          T'.height = T.height ∧
          T'.potential tMin ≤ T.potential tMin ∧
          ValidSubtree isRoot fpBits W_val tMin alloc (Function.update nodes leafIdx nd')
            lo hi mapFn' T' := by
  induction T generalizing isRoot lo hi fuel with
  | leaf idx cnt =>
    refine ⟨cnt, lo, hi, ?_⟩
    simp only [BTreeTree.rootIdx, show descendToLeaf fpBits W_val tMin nodes fuel idx q = idx by
      cases fuel <;> simp [descendToLeaf, hv.2.1]]
    exact ⟨by simp [BTreeTree.nodeSet], hqlo, hqhi, le_rfl, hv, fun cnt' nd' _ hcnt_le _ hv' =>
      ⟨.leaf idx cnt', rfl, rfl, rfl, Nat.sub_le_sub_right hcnt_le _, hv'⟩⟩
  | branch idx cnt cs ih =>
    obtain ⟨hr_le, hclo_q, hq_chi, hother⟩ := branch_child_routing ht2 hcap hv hhi hqlo hqhi
    obtain ⟨hidx, hmeta, hdeg, hcnt_le, hkw, hvw, hlo0, hhi_last, hmono,
      hnot, hdisj, hht, hcs⟩ := hv
    rw [BTreeTree.height_branch_of_eq hht] at hfuel
    obtain ⟨fuel', rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    let r : Fin (cnt + 1) := ⟨_, Nat.lt_succ_of_le hr_le⟩
    have hchi_le := childHi_le (r := r) hhi_last.le hmono
    obtain ⟨cntL, loL, hiL, hmem_c, hloL_q, hq_hiL, hhiL1, hv_leaf, hlift_c⟩ :=
      ih (fuel := fuel') r (hcs r).2 (hchi_le.trans_lt hhi) hclo_q hq_chi (by rw [hht r]; omega)
    refine ⟨cntL, loL, hiL, ?_⟩
    rw [BTreeTree.rootIdx, show descendToLeaf fpBits W_val tMin nodes (fuel' + 1) idx q =
        descendToLeaf fpBits W_val tMin nodes fuel' (cs r).rootIdx q by
      simp [descendToLeaf, hmeta, ← (hcs r).1, r]]
    refine ⟨mem_insert_of_mem (mem_biUnion.mpr ⟨r, mem_univ r, hmem_c⟩), hloL_q, hq_hiL,
      hhiL1.trans hchi_le, hv_leaf, fun cnt' nd' mapFn' hcnt_le' hmap_other hv_new => ?_⟩
    obtain ⟨T', hroot', hset', hht', hpot', hv'⟩ :=
      hlift_c cnt' nd' mapFn' hcnt_le' hmap_other hv_new
    have hup {α : Type} (f : BTreeTree → α) (h : f T' = f (cs r)) (i) :
        f (Function.update cs r T' i) = f (cs i) := by
      rcases eq_or_ne i r with rfl | hi <;> simp [*]
    refine ⟨.branch idx cnt (Function.update cs r T'), rfl,
      by simp only [BTreeTree.nodeSet, hup _ hset'], by simp only [BTreeTree.height, hup _ hht'],
      Nat.add_le_add_left
        (sum_le_sum fun i _ => by rcases eq_or_ne i r with rfl | hi <;> simp [*]) _, ?_⟩
    simp only [ValidSubtree, Function.update_of_ne (ne_of_mem_of_not_mem hmem_c (hnot r)).symm,
      hup _ hset', hup _ hht']
    refine ⟨hidx, hmeta, hdeg, hcnt_le, hkw, hvw, hlo0, hhi_last, hmono, hnot, hdisj, hht,
      fun i => ?_⟩
    rcases eq_or_ne i r with rfl | hi
    · simpa only [Function.update_self] using ⟨hroot' ▸ (hcs _).1, hv'⟩
    · exact Function.update_of_ne hi T' cs ▸ ⟨(hcs i).1, (hcs i).2.frame le_rfl
        (fun v hv_in => Function.update_of_ne
          (disjoint_iff_ne.mp (hdisj i r hi) v hv_in _ hmem_c) nd' nodes)
        fun q' hq1 hq2 => hmap_other q' (hother i (Fin.val_ne_of_ne hi) q' hq1 hq2)⟩

/-- `descendToLeaf` reaches a valid leaf covering `q` inside `T`'s upper key bound `hi`. -/
theorem descendToLeaf_leaf {isRoot : Bool}
    {fpBits W_val tMin alloc lo hi q fuel : ℕ}
    {nodes : ℕ → BTreeNode} {mapFn : ℕ → Option ℕ} {T : BTreeTree}
    (ht2 : 2 ≤ tMin) (hcap : 2 * tMin < 2 ^ (fpBits + 2))
    (hv : ValidSubtree isRoot fpBits W_val tMin alloc nodes lo hi mapFn T)
    (hhi : hi < 2 ^ fpBits) (hqlo : lo ≤ q) (hqhi : q ≤ hi) (hfuel : T.height ≤ fuel) :
    ∃ cnt loL hiL,
      hiL ≤ hi ∧
      ValidSubtree false fpBits W_val tMin alloc nodes loL hiL mapFn
        (.leaf (descendToLeaf fpBits W_val tMin nodes fuel T.rootIdx q) cnt) := by
  obtain ⟨cnt, loL, hiL, _, _, _, hhiL, hv_leaf, _⟩ :=
    descendToLeaf_reaches_leaf ht2 hcap hv hhi hqlo hqhi hfuel
  exact ⟨cnt, loL, hiL, hhiL, hv_leaf⟩

/-- Rank of a covered key `q` in a valid leaf: `swarRank` returns the partition point `r` of the
sorted keys, and either lane `r` holds `q` with `mapFn q` its value lane, or no lane holds `q` and
`mapFn q = none`. -/
private theorem ValidSubtree.leaf_rank {isRoot : Bool} {fpBits W_val tMin alloc idx cnt lo hi q : ℕ}
    {nodes : ℕ → BTreeNode} {mapFn : ℕ → Option ℕ}
    (ht1 : 1 ≤ tMin) (hcap : 2 * tMin < 2 ^ (fpBits + 2))
    (hv : ValidSubtree isRoot fpBits W_val tMin alloc nodes lo hi mapFn (.leaf idx cnt))
    (hhi : hi < 2 ^ fpBits) (hqlo : lo ≤ q) (hqhi : q ≤ hi) :
    let keys := laneGet (fpBits + 2) (nodes idx).keysWord
    let r := swarRank fpBits (2 * tMin) cnt q (nodes idx).keysWord
    r ≤ cnt ∧ (∀ j < r, keys j < q) ∧ (∀ j, r ≤ j → j < cnt → q ≤ keys j) ∧
      ((r < cnt ∧ keys r = q ∧ mapFn q = some (laneGet W_val (nodes idx).valsWord r)) ∨
        ((∀ j < cnt, keys j ≠ q) ∧ mapFn q = none)) := by
  obtain ⟨_, _, hcnt_le, hkw, _, hbounds, hmono, href⟩ := hv
  obtain ⟨hr_le, hlt_r, hge_r⟩ := swarRank_sorted_spec (capLanes := 2 * tMin) (by omega) hcap
    (hqhi.trans_lt hhi) hkw (fun j hj => (hbounds j hj).2.trans_lt hhi) hmono
  refine ⟨hr_le, hlt_r, hge_r, (href q hqlo hqhi).imp_left ?_⟩
  rintro ⟨r₀, hr₀, hkey, hmap⟩
  obtain rfl : r₀ = swarRank fpBits (2 * tMin) cnt q (nodes idx).keysWord :=
    le_antisymm
      (not_lt.mp fun h => (hge_r _ le_rfl (h.trans hr₀)).not_gt ((hmono _ r₀ h hr₀).trans_eq hkey))
      (not_lt.mp fun h => (hlt_r r₀ h).ne hkey)
  exact ⟨hr₀, hkey, hmap⟩

/-- Exact lookup specification on any valid subtree `T` with `T.height ≤ hMaxBTree`. -/
theorem btreeLookup_eq_of_subtree {fpBits W_val tMin : ℕ} {sl : BTreeSlice}
    {mapFn : ℕ → Option ℕ} {T : BTreeTree} {q : ℕ}
    (ht2 : 2 ≤ tMin) (hcap : 2 * tMin < 2 ^ (fpBits + 2))
    (halloc_pos : 1 ≤ sl.alloc) (hroot : T.rootIdx = sl.root)
    (hv : ValidSubtree true fpBits W_val tMin sl.alloc sl.nodes 0 (2 ^ fpBits - 1) mapFn T)
    (hfuel : T.height ≤ hMaxBTree) (hq : q < 2 ^ fpBits) :
    btreeLookup fpBits W_val tMin sl q = mapFn q := by
  have hhi : 2 ^ fpBits - 1 < 2 ^ fpBits := Nat.sub_one_lt (Nat.two_pow_pos fpBits).ne'
  obtain ⟨cntL, loL, hiL, _, hloL_q, hq_hiL, hhiL_le, hv_leaf, _⟩ :=
    descendToLeaf_reaches_leaf ht2 hcap hv hhi (Nat.zero_le q) (by omega) hfuel
  rw [btreeLookup, ite_eq_right (by omega), ← hroot]
  obtain ⟨-, -, -, ⟨hrc, hkey, hmap⟩ | ⟨hno, hmap⟩⟩ :=
    hv_leaf.leaf_rank (by omega) hcap (hhiL_le.trans_lt hhi) hloL_q hq_hiL
  · simp [hv_leaf.2.1, hrc, hkey, hmap]
  · simpa [hv_leaf.2.1, hmap] using hno _

/-- Shared root-to-leaf point-modification template for `btreeDelete_subtree_spec` and
`btreeUpdate_subtree_spec`: descend to the leaf covering `q` and, when its rank lane holds `q`,
replace the leaf node by `mk nd r`. The caller supplies leaf validity of the replaced node. -/
private theorem btreeModifyLeaf_subtree_spec {fpBits W_val tMin : ℕ} {sl : BTreeSlice}
    {mapFn mapFn' : ℕ → Option ℕ} {T : BTreeTree} {q : ℕ} {mk : BTreeNode → ℕ → BTreeNode}
    (ht2 : 2 ≤ tMin) (hcap : 2 * tMin < 2 ^ (fpBits + 2)) (hroot : T.rootIdx = sl.root)
    (hv : ValidSubtree true fpBits W_val tMin sl.alloc sl.nodes 0 (2 ^ fpBits - 1) mapFn T)
    (hfuel : T.height ≤ hMaxBTree) (hq : q < 2 ^ fpBits)
    (hmiss : mapFn q = none → mapFn' = mapFn) (hother : ∀ q', q' ≠ q → mapFn' q' = mapFn q')
    (hhit : ∀ {leafIdx cnt lo hi : ℕ},
      ValidSubtree false fpBits W_val tMin sl.alloc sl.nodes lo hi mapFn (.leaf leafIdx cnt) →
      swarRank fpBits (2 * tMin) cnt q (sl.nodes leafIdx).keysWord < cnt →
      laneGet (fpBits + 2) (sl.nodes leafIdx).keysWord
        (swarRank fpBits (2 * tMin) cnt q (sl.nodes leafIdx).keysWord) = q →
      (mapFn q).isSome →
      ∃ cnt' ≤ cnt, ValidSubtree false fpBits W_val tMin sl.alloc
        (Function.update sl.nodes leafIdx (mk (sl.nodes leafIdx)
          (swarRank fpBits (2 * tMin) cnt q (sl.nodes leafIdx).keysWord)))
        lo hi mapFn' (.leaf leafIdx cnt')) :
    let leafIdx := descendToLeaf fpBits W_val tMin sl.nodes hMaxBTree sl.root q
    let nd := sl.nodes leafIdx
    let r := swarRank fpBits (2 * tMin) (metaCount nd.metaWord) q nd.keysWord
    let sl' := if r < metaCount nd.metaWord && laneGet (fpBits + 2) nd.keysWord r == q then
      { sl with nodes := Function.update sl.nodes leafIdx (mk nd r) } else sl
    sl'.alloc = sl.alloc ∧
      ∃ T' : BTreeTree,
        T'.rootIdx = sl'.root ∧
        T'.height = T.height ∧
        T'.potential tMin ≤ T.potential tMin ∧
        ValidSubtree true fpBits W_val tMin sl'.alloc sl'.nodes 0 (2 ^ fpBits - 1) mapFn' T' := by
  have hhi : 2 ^ fpBits - 1 < 2 ^ fpBits := Nat.sub_one_lt (Nat.two_pow_pos fpBits).ne'
  obtain ⟨cntL, loL, hiL, _, hloL_q, hq_hiL, hhiL_le, hv_leaf, hlift⟩ :=
    descendToLeaf_reaches_leaf ht2 hcap hv hhi (Nat.zero_le q) (by omega) hfuel
  rw [hroot] at hv_leaf hlift
  simp only [hv_leaf.2.1, metaCount_mkNodeMeta]
  obtain ⟨-, -, -, ⟨hrc, hkey, hmap⟩ | ⟨hno, hmap⟩⟩ :=
    hv_leaf.leaf_rank (by omega) hcap (hhiL_le.trans_lt hhi) hloL_q hq_hiL
  · obtain ⟨cnt', hcnt', hv_new⟩ := hhit hv_leaf hrc hkey (by simp [hmap])
    obtain ⟨T', hrt', -, hht', hpot', hv'⟩ := hlift cnt' _ mapFn' hcnt' hother hv_new
    rw [ite_eq_left (by simp [hrc, hkey])]
    exact ⟨rfl, T', hrt', hht', hpot', hv'⟩
  · rw [ite_eq_right (by simpa using hno _), hmiss hmap]
    exact ⟨rfl, T, hroot, rfl, le_rfl, hv⟩

/-- Subtree deletion specification: `btreeDelete` preserves `ValidSubtree`, keeps `alloc` and
`height` unchanged, does not increase `potential`, and updates `mapFn` to
`Function.update mapFn q none`. -/
theorem btreeDelete_subtree_spec {fpBits W_val tMin : ℕ} {sl : BTreeSlice}
    {mapFn : ℕ → Option ℕ} {T : BTreeTree} {q : ℕ}
    (ht2 : 2 ≤ tMin) (hcap : 2 * tMin < 2 ^ (fpBits + 2))
    (halloc_pos : 1 ≤ sl.alloc) (hroot : T.rootIdx = sl.root)
    (hv : ValidSubtree true fpBits W_val tMin sl.alloc sl.nodes 0 (2 ^ fpBits - 1) mapFn T)
    (hfuel : T.height ≤ hMaxBTree) (hq : q < 2 ^ fpBits) :
    let sl' := btreeDelete fpBits W_val tMin sl q
    sl'.alloc = sl.alloc ∧
      ∃ T' : BTreeTree,
        T'.rootIdx = sl'.root ∧
        T'.height = T.height ∧
        T'.potential tMin ≤ T.potential tMin ∧
        ValidSubtree true fpBits W_val tMin sl'.alloc sl'.nodes 0 (2 ^ fpBits - 1)
          (Function.update mapFn q none) T' := by
  rw [btreeDelete, ite_eq_right (by omega)]
  refine btreeModifyLeaf_subtree_spec
    (mk := fun nd r => ⟨mkNodeMeta true (metaCount nd.metaWord - 1),
      wordDeleteAt (fpBits + 2) r nd.keysWord, wordDeleteAt W_val r nd.valsWord⟩)
    ht2 hcap hroot hv hfuel hq
    (fun h => h ▸ Function.update_eq_self q mapFn) (fun q' hne => Function.update_of_ne hne _ _)
    fun {leafIdx cnt lo hi} hv_leaf hrc hkey _ => ⟨cnt - 1, Nat.sub_le _ _, ?_⟩
  obtain ⟨hidx_lt, hmeta, hcnt_le, hkw, hvw, hbounds, hmono, href⟩ := hv_leaf
  generalize swarRank fpBits (2 * tMin) cnt q (sl.nodes leafIdx).keysWord = r at *
  have hcnt_eq : cnt - 1 + 1 = cnt := by omega
  simp only [ValidSubtree, Function.update_self, hmeta, metaCount_mkNodeMeta, laneGet_wordDeleteAt]
  refine ⟨hidx_lt, trivial, by omega, wordDeleteAt_lt (by omega) (by rwa [hcnt_eq]),
    wordDeleteAt_lt (by omega) (by rwa [hcnt_eq]),
    fun j hj => by split_ifs <;> exact hbounds _ (by omega),
    fun i j hij hjc => by split_ifs <;> exact hmono _ _ (by omega) (by omega),
    fun q' hq1 hq2 => ?_⟩
  rcases eq_or_ne q' q with rfl | hqq
  · refine .inr ⟨fun j hj => ?_, Function.update_self ..⟩
    have := hmono j r
    have := hmono r (j + 1)
    split_ifs <;> omega
  · rw [Function.update_of_ne hqq]
    rcases href q' hq1 hq2 with ⟨j₀, hj₀, hkj₀, hmj₀⟩ | ⟨hno, hmno⟩
    · clear hmono href hbounds
      exact .inl ⟨if j₀ < r then j₀ else j₀ - 1, by grind, by grind, by grind⟩
    · exact .inr ⟨fun j hj => by split_ifs <;> exact hno _ (by omega), hmno⟩

/-- Overwriting value lane `r < cnt` of a valid leaf with `val` keeps it valid for the map updated
at the key in lane `r`. -/
private theorem ValidSubtree.leaf_updateVal {isRoot : Bool}
    {fpBits W_val tMin alloc idx cnt lo hi r val : ℕ} {nodes : ℕ → BTreeNode}
    {mapFn : ℕ → Option ℕ}
    (hv : ValidSubtree isRoot fpBits W_val tMin alloc nodes lo hi mapFn (.leaf idx cnt))
    (hval : val < 2 ^ W_val) (hrc : r < cnt) :
    ValidSubtree isRoot fpBits W_val tMin alloc
      (Function.update nodes idx
        ⟨(nodes idx).metaWord, (nodes idx).keysWord, wordUpdateAt W_val r val (nodes idx).valsWord⟩)
      lo hi (Function.update mapFn (laneGet (fpBits + 2) (nodes idx).keysWord r) (some val))
      (.leaf idx cnt) := by
  obtain ⟨hidx_lt, hmeta, hcnt_le, hkw, hvw, hbounds, hmono, href⟩ := hv
  simp only [ValidSubtree, Function.update_self, laneGet_wordUpdateAt hval]
  refine ⟨hidx_lt, hmeta, hcnt_le, hkw, wordUpdateAt_lt hrc hval hvw, hbounds, hmono,
    fun q' hq1 hq2 => ?_⟩
  rcases eq_or_ne q' (laneGet (fpBits + 2) (nodes idx).keysWord r) with rfl | hqq
  · exact .inl ⟨r, hrc, rfl, by simp⟩
  · rw [Function.update_of_ne hqq]
    exact (href q' hq1 hq2).imp_left fun ⟨j₀, hj₀, hkj₀, hmj₀⟩ =>
      ⟨j₀, hj₀, hkj₀, by rw [ite_eq_right (by rintro rfl; exact hqq hkj₀.symm), hmj₀]⟩

/-- Subtree in-place value update specification: when `newVal < 2 ^ W_val`, `btreeUpdate` preserves
`ValidSubtree`, `alloc`, `height`, and `potential`, updating `mapFn q` to `some newVal` whenever `q`
is present (and leaving `mapFn` unchanged when `mapFn q = none`). -/
theorem btreeUpdate_subtree_spec {fpBits W_val tMin : ℕ} {sl : BTreeSlice}
    {mapFn : ℕ → Option ℕ} {T : BTreeTree} {q newVal : ℕ}
    (ht2 : 2 ≤ tMin) (hcap : 2 * tMin < 2 ^ (fpBits + 2))
    (halloc_pos : 1 ≤ sl.alloc) (hroot : T.rootIdx = sl.root)
    (hv : ValidSubtree true fpBits W_val tMin sl.alloc sl.nodes 0 (2 ^ fpBits - 1) mapFn T)
    (hfuel : T.height ≤ hMaxBTree) (hq : q < 2 ^ fpBits) (hval : newVal < 2 ^ W_val) :
    let sl' := btreeUpdate fpBits W_val tMin sl q newVal
    let mapFn' := if (mapFn q).isSome then Function.update mapFn q (some newVal) else mapFn
    sl'.alloc = sl.alloc ∧
      ∃ T' : BTreeTree,
        T'.rootIdx = sl'.root ∧
        T'.height = T.height ∧
        T'.potential tMin ≤ T.potential tMin ∧
        ValidSubtree true fpBits W_val tMin sl'.alloc sl'.nodes 0 (2 ^ fpBits - 1) mapFn' T' := by
  rw [btreeUpdate, ite_eq_right (by omega)]
  refine btreeModifyLeaf_subtree_spec
    (mk := fun nd r => ⟨nd.metaWord, nd.keysWord, wordUpdateAt W_val r newVal nd.valsWord⟩)
    ht2 hcap hroot hv hfuel hq (fun h => by simp [h])
    (fun q' hne => by update_simp)
    fun hv_leaf hrc hkey hsome => ⟨_, le_rfl, ?_⟩
  simpa only [hkey, hsome, ↓reduceIte] using hv_leaf.leaf_updateVal hval hrc

/-! ## Section 2: Proactive node splitting (`splitFullNode`, `splitRootIfFull`) -/

/-- The nodes of a child of a valid branch lie in the branch's node set minus its root. -/
private theorem mem_nodeSet_erase_of_child {idx cnt v : ℕ} {cs : Fin (cnt + 1) → BTreeTree}
    (hnot : ∀ i, idx ∉ (cs i).nodeSet) (k : Fin (cnt + 1)) (hv : v ∈ (cs k).nodeSet) :
    v ∈ (BTreeTree.branch idx cnt cs).nodeSet.erase idx :=
  mem_erase.mpr ⟨ne_of_mem_of_not_mem hv (hnot k),
    mem_insert_of_mem (mem_biUnion.mpr ⟨k, mem_univ k, hv⟩)⟩

/-- Left endpoint of child `i` of a window starting at child `a`. -/
private theorem childLo_window {W lo K K' a i m : ℕ}
    (hkeys : ∀ j < m, laneGet W K' j = laneGet W K (a + j)) (him : i ≤ m) :
    childLo W (childLo W lo K a) K' i = childLo W lo K (a + i) := by
  grind [childLo]

/-- Right endpoint of child `i` of a window of `m + 1` children starting at child `a`. -/
private theorem childHi_window {W hi cnt K K' a i m : ℕ}
    (hkeys : ∀ j < m, laneGet W K' j = laneGet W K (a + j)) (him : i ≤ m) (ham : a + m ≤ cnt) :
    childHi W (childHi W hi cnt K (a + m)) m K' i = childHi W hi cnt K (a + i) := by
  grind [childHi]

/-- A window of `tMin` consecutive children `a, …, a + tMin - 1` of a valid branch, together with a
node `nodes' idx'` holding the `tMin - 1` separators between them and their `tMin` child indices,
is a valid non-root branch on `[childLo a, childHi (a + tMin - 1)]`. -/
private theorem ValidSubtree.branch_window {isRoot : Bool}
    {fpBits W_val tMin alloc alloc' idx idx' cnt lo hi lo' hi' a K V : ℕ}
    {nodes nodes' : ℕ → BTreeNode} {mapFn : ℕ → Option ℕ} {cs : Fin (cnt + 1) → BTreeTree}
    (ht2 : 2 ≤ tMin)
    (hv : ValidSubtree isRoot fpBits W_val tMin alloc nodes lo hi mapFn (.branch idx cnt cs))
    (ham : a + (tMin - 1) ≤ cnt) (halloc : alloc ≤ alloc') (hidx' : idx' < alloc')
    (hnd : nodes' idx' = ⟨mkNodeMeta false (tMin - 1), K, V⟩)
    (hK : K < 2 ^ ((tMin - 1) * (fpBits + 2))) (hV : V < 2 ^ ((tMin - 1 + 1) * W_val))
    (hkeys : ∀ j < tMin - 1,
      laneGet (fpBits + 2) K j = laneGet (fpBits + 2) (nodes idx).keysWord (a + j))
    (hvals : ∀ j ≤ tMin - 1, laneGet W_val V j = laneGet W_val (nodes idx).valsWord (a + j))
    (hlo' : lo' = childLo (fpBits + 2) lo (nodes idx).keysWord a)
    (hhi' : hi' = childHi (fpBits + 2) hi cnt (nodes idx).keysWord (a + (tMin - 1)))
    (hframe : ∀ v ∈ (BTreeTree.branch idx cnt cs).nodeSet.erase idx,
      nodes' v = nodes v ∧ v ≠ idx') :
    let T' := BTreeTree.branch idx' (tMin - 1) fun i : Fin (tMin - 1 + 1) =>
      cs ⟨a + i.val, by omega⟩
    T'.height = (BTreeTree.branch idx cnt cs).height ∧
      T'.nodeSet ⊆ insert idx' ((BTreeTree.branch idx cnt cs).nodeSet.erase idx) ∧
      ValidSubtree false fpBits W_val tMin alloc' nodes' lo' hi' mapFn T' := by
  obtain ⟨_, _, _, _, _, _, hlo0, hhi_last, hmono, hnot, hdisj, hht, hcs⟩ := hv
  subst hlo' hhi'
  have hht' : ∀ i : Fin (tMin - 1 + 1), (cs ⟨a + i.val, by omega⟩).height =
      (cs ⟨a + (⟨0, Nat.succ_pos _⟩ : Fin (tMin - 1 + 1)).val, by omega⟩).height :=
    fun i => (hht _).trans (hht _).symm
  have hch := fun k v => mem_nodeSet_erase_of_child (v := v) hnot k
  refine ⟨by rw [BTreeTree.height_branch_of_eq hht', BTreeTree.height_branch_of_eq hht, hht],
    fun v hv_in => ?_, ?_⟩
  · rw [BTreeTree.nodeSet, mem_insert, mem_biUnion] at hv_in
    exact hv_in.elim (· ▸ mem_insert_self _ _) fun ⟨i, _, hvi⟩ => mem_insert_of_mem (hch _ v hvi)
  · simp only [ValidSubtree, hnd]
    refine ⟨hidx', trivial, by simp, by omega, hK, hV, ?_, ?_,
      fun i j hij hj => hkeys i (hij.trans hj) ▸ hkeys j hj ▸ hmono _ _ (by omega) (by omega),
      fun i hmem => (hframe _ (hch _ _ hmem)).2 rfl,
      fun i j hij => hdisj _ _ (Fin.ne_of_val_ne (by simpa [Fin.ext_iff] using hij)),
      hht', fun i => ?_⟩
    · rw [hkeys 0 (by omega), childLo]
      split_ifs with h <;> first | rwa [h] | exact hmono (a - 1) a (by omega) (by omega)
    · rw [hkeys (tMin - 1 - 1) (by omega), childHi]
      split_ifs with h <;>
        first | exact hmono _ _ (by omega) h | rwa [show a + (tMin - 1 - 1) = cnt - 1 by omega]
    · rw [hvals i (by omega), childLo_window hkeys (by omega), childHi_window hkeys (by omega) ham]
      have hc := hcs ⟨a + i.val, by omega⟩
      exact ⟨hc.1, hc.2.frame halloc (fun v hv_in => (hframe v (hch _ v hv_in)).1) fun _ _ _ => rfl⟩

/-- Root index of a valid subtree is strictly below `alloc`. -/
theorem ValidSubtree.rootIdx_lt_alloc {isRoot : Bool} {fpBits W_val tMin alloc : ℕ}
    {nodes : ℕ → BTreeNode} {lo hi : ℕ} {mapFn : ℕ → Option ℕ} {T : BTreeTree}
    (hv : ValidSubtree isRoot fpBits W_val tMin alloc nodes lo hi mapFn T) :
    T.rootIdx < alloc :=
  hv.leafCount_le_card_nodeSet.1 T.rootIdx T.rootIdx_mem_nodeSet

/-- Key count at the root of a valid subtree is at most `2 * tMin - 1`. -/
theorem ValidSubtree.root_metaCount_le {isRoot : Bool} {fpBits W_val tMin alloc : ℕ}
    {nodes : ℕ → BTreeNode} {lo hi : ℕ} {mapFn : ℕ → Option ℕ} {T : BTreeTree}
    (hv : ValidSubtree isRoot fpBits W_val tMin alloc nodes lo hi mapFn T) :
    metaCount (nodes T.rootIdx).metaWord ≤ 2 * tMin - 1 := by
  rcases T with ⟨_, _⟩ | ⟨_, _, _⟩
  · obtain ⟨_, hmeta, hcnt, _⟩ := hv
    simpa [BTreeTree.rootIdx, hmeta] using hcnt
  · obtain ⟨_, hmeta, _, hcnt, _⟩ := hv
    simpa [BTreeTree.rootIdx, hmeta] using hcnt

/-- Packed 2-child root `valsWord` (`alloc + ((alloc + 1) <<< wV)`) fits in `2 * wV` bits when
`alloc + 2 ≤ 2 ^ wV`. -/
theorem rootValsWord_lt {wV alloc : ℕ} (h : alloc + 2 ≤ 2 ^ wV) :
    alloc + ((alloc + 1) <<< wV) < 2 ^ (2 * wV) := by
  rw [Nat.shiftLeft_eq, two_mul, Nat.pow_add]
  have := (Nat.succ_mul (alloc + 1) (2 ^ wV)).symm.trans_le (Nat.mul_le_mul_right _ h)
  omega

/-- Unified specification of `splitFullNode` on any full (`2 * tMin - 1`-key) valid subtree `T`
(leaf or internal branch), covering both `splitRootIfFull` (`leftIdx = alloc`,
`rightIdx = alloc + 1`) and `descendSplitToLeaf` (`leftIdx = T.rootIdx`, `rightIdx = alloc`). -/
theorem splitFullNode_spec {isRoot : Bool} {fpBits W_val tMin alloc alloc' lo hi : ℕ}
    {leftIdx rightIdx : ℕ} {nodes nodes' : ℕ → BTreeNode} {mapFn : ℕ → Option ℕ}
    {T : BTreeTree}
    (ht2 : 2 ≤ tMin)
    (hv : ValidSubtree isRoot fpBits W_val tMin alloc nodes lo hi mapFn T)
    (hfull : metaCount (nodes T.rootIdx).metaWord = 2 * tMin - 1)
    (halloc : alloc ≤ alloc')
    (hl_lt : leftIdx < alloc') (hr_lt : rightIdx < alloc') (hlr_ne : leftIdx ≠ rightIdx)
    (hl_nd : nodes' leftIdx = (splitFullNode fpBits W_val tMin (nodes T.rootIdx)).left)
    (hr_nd : nodes' rightIdx = (splitFullNode fpBits W_val tMin (nodes T.rootIdx)).right)
    (herase : ∀ v ∈ T.nodeSet.erase T.rootIdx,
      nodes' v = nodes v ∧ v ≠ leftIdx ∧ v ≠ rightIdx) :
    let res := splitFullNode fpBits W_val tMin (nodes T.rootIdx)
    let sep := res.sep
    ∃ leftT rightT : BTreeTree,
      leftT.rootIdx = leftIdx ∧
      rightT.rootIdx = rightIdx ∧
      metaCount (nodes' leftIdx).metaWord ≤ tMin ∧
      metaCount (nodes' rightIdx).metaWord = tMin - 1 ∧
      leftT.height = T.height ∧
      rightT.height = T.height ∧
      leftT.nodeSet ⊆ insert leftIdx (T.nodeSet.erase T.rootIdx) ∧
      rightT.nodeSet ⊆ insert rightIdx (T.nodeSet.erase T.rootIdx) ∧
      Disjoint leftT.nodeSet rightT.nodeSet ∧
      lo ≤ sep ∧ sep < hi ∧
      leftT.potential tMin + rightT.potential tMin + (tMin - 1) ≤ T.potential tMin ∧
      ValidSubtree false fpBits W_val tMin alloc' nodes' lo sep mapFn leftT ∧
      ValidSubtree false fpBits W_val tMin alloc' nodes' (sep + 1) hi mapFn rightT := by
  cases T with
  | leaf idx cnt =>
    obtain ⟨_, hmeta, _, hkw, hvw, hbounds, hmono, href⟩ := hv
    simp only [BTreeTree.rootIdx, splitFullNode, hmeta, metaIsLeaf_mkNodeMeta,
      metaCount_mkNodeMeta, ↓reduceIte] at hfull hl_nd hr_nd ⊢
    subst hfull
    have hle := lanes_le hmono
    have hsep_hi := (hmono (tMin - 1) (2 * tMin - 2) (by omega) (by omega)).trans_le
      (hbounds (2 * tMin - 2) (by omega)).2
    have hcnt_sum : tMin + (tMin - 1) = 2 * tMin - 1 := by omega
    refine ⟨.leaf leftIdx tMin, .leaf rightIdx (tMin - 1), rfl, rfl, by simp [hl_nd],
      by simp [hr_nd], rfl, rfl, by simp [BTreeTree.nodeSet], by simp [BTreeTree.nodeSet],
      by simp [BTreeTree.nodeSet, hlr_ne], (hbounds (tMin - 1) (by omega)).1, hsep_hi,
      by grind [BTreeTree.potential], ?_, ?_⟩
    · simp only [ValidSubtree, hl_nd, laneGet_wordTakeLow]
      refine ⟨hl_lt, trivial, by omega, wordTakeLow_lt .., wordTakeLow_lt ..,
        fun j hj =>
          ite_eq_left hj ▸ ⟨(hbounds j (by omega)).1, hle j (tMin - 1) (by omega) (by omega)⟩,
        fun i j hij hj => ite_eq_left (hij.trans hj) ▸ ite_eq_left hj ▸ hmono i j hij (by omega),
        fun q hq1 hq2 => ?_⟩
      rcases href q hq1 (hq2.trans hsep_hi.le) with ⟨r₀, hr₀, hkr₀, hmr₀⟩ | ⟨hno, hmno⟩
      · have hr₀_lt : r₀ < tMin :=
          lt_of_not_ge fun h => (hmono (tMin - 1) r₀ (by omega) hr₀).not_ge (hkr₀ ▸ hq2)
        exact .inl ⟨r₀, hr₀_lt, ite_eq_left hr₀_lt ▸ hkr₀, ite_eq_left hr₀_lt ▸ hmr₀⟩
      · exact .inr ⟨fun r hr => ite_eq_left hr ▸ hno r (by omega), hmno⟩
    · simp only [ValidSubtree, hr_nd, laneGet_wordDropLow]
      refine ⟨hr_lt, trivial, by omega, wordDropLow_lt (by rwa [hcnt_sum]),
        wordDropLow_lt (by rwa [hcnt_sum]),
        fun j hj => ⟨hmono (tMin - 1) (tMin + j) (by omega) (by omega), (hbounds _ (by omega)).2⟩,
        fun i j hij hj => hmono _ _ (by omega) (by omega), fun q hq1 hq2 => ?_⟩
      rcases href q ((hbounds (tMin - 1) (by omega)).1.trans (by omega)) hq2 with
        ⟨r₀, hr₀, hkr₀, hmr₀⟩ | ⟨hno, hmno⟩
      · have hge : tMin ≤ r₀ := Nat.le_of_not_lt fun h =>
          (hle r₀ (tMin - 1) (by omega) (by omega)).not_gt (hkr₀.symm ▸ hq1)
        exact .inl ⟨r₀ - tMin, by omega, by rwa [Nat.add_sub_cancel' hge],
          by rwa [Nat.add_sub_cancel' hge]⟩
      · exact .inr ⟨fun r hr => hno _ (by omega), hmno⟩
  | branch idx cnt cs =>
    obtain ⟨_, hmeta, _, _, hkw, hvw, hlo0, hhi_last, hmono, hnot, hdisj, _, _⟩ := id hv
    simp only [BTreeTree.rootIdx, splitFullNode, hmeta, metaIsLeaf_mkNodeMeta,
      metaCount_mkNodeMeta, Bool.false_eq_true, ↓reduceIte] at hfull hl_nd hr_nd herase ⊢
    obtain ⟨hhtL, hsubL, hvL⟩ := hv.branch_window (a := 0) (lo' := lo)
      (hi' := laneGet (fpBits + 2) (nodes idx).keysWord (tMin - 1)) ht2 (by omega) halloc hl_lt
      hl_nd (wordTakeLow_lt ..)
      (by simpa [show tMin - 1 + 1 = tMin by omega] using wordTakeLow_lt W_val tMin _)
      (fun j hj => by simp [laneGet_wordTakeLow, hj])
      (fun j hj => by simp [laneGet_wordTakeLow, show j < tMin by omega])
      (by simp [childLo]) (by simp [childHi, show tMin - 1 < cnt by omega])
      fun v hv => ⟨(herase v hv).1, (herase v hv).2.1⟩
    obtain ⟨hhtR, hsubR, hvR⟩ := hv.branch_window (a := tMin)
      (lo' := laneGet (fpBits + 2) (nodes idx).keysWord (tMin - 1) + 1) (hi' := hi) ht2 (by omega)
      halloc hr_lt hr_nd
      (wordDropLow_lt (by rwa [show tMin + (tMin - 1) = cnt by omega]))
      (wordDropLow_lt (by rwa [show tMin + (tMin - 1 + 1) = cnt + 1 by omega]))
      (fun j _ => laneGet_wordDropLow ..) (fun j _ => laneGet_wordDropLow ..)
      (by simp [childLo, show tMin ≠ 0 by omega])
      (by simp [childHi, show ¬tMin + (tMin - 1) < cnt by omega])
      fun v hv => ⟨(herase v hv).1, (herase v hv).2.2⟩
    refine ⟨_, _, rfl, rfl, by simp [hl_nd], by simp [hr_nd], hhtL, hhtR, hsubL,
      hsubR, ?_, hlo0.trans (lanes_le hmono _ _ (Nat.zero_le _) (by omega)),
      (hmono (tMin - 1) (cnt - 1) (by omega) (by omega)).trans hhi_last, ?_, hvL, hvR⟩
    · refine disjoint_left.mpr fun v hL hR => ?_
      rw [BTreeTree.nodeSet, mem_insert, mem_biUnion] at hL hR
      rcases hL with rfl | ⟨i, _, hvi⟩ <;> rcases hR with heq | ⟨j, _, hvj⟩
      exacts [hlr_ne heq, (herase _ (mem_nodeSet_erase_of_child hnot _ hvj)).2.1 rfl,
        (herase _ (mem_nodeSet_erase_of_child hnot _ hvi)).2.2 heq,
        disjoint_left.mp (hdisj _ _ (Fin.ne_of_val_ne (by dsimp; omega))) hvi hvj]
    · simp only [BTreeTree.potential]
      have hsum : ∑ i : Fin (tMin - 1 + 1), (cs ⟨0 + i.val, by omega⟩).potential tMin +
          ∑ i : Fin (tMin - 1 + 1), (cs ⟨tMin + i.val, by omega⟩).potential tMin =
          ∑ k : Fin (cnt + 1), (cs k).potential tMin := by
        rw [← Equiv.sum_comp (finCongr (by omega : tMin - 1 + 1 + (tMin - 1 + 1) = cnt + 1))
          fun k => (cs k).potential tMin, Fin.sum_univ_add (a := tMin - 1 + 1)]
        congr 1 <;> exact sum_congr rfl fun i _ =>
          congrArg (fun k => (cs k).potential tMin) (Fin.ext (by dsimp; omega))
      omega

/-- Specification of `splitRootIfFull`: ensures the root is strictly non-full (`< 2 * tMin - 1`
keys), increases height by at most `1`, allocates at most `2` nodes, and never increases the
excess-key split potential `(tMin - 2) * (alloc - 1) + 2 * T.potential tMin` when `3 ≤ tMin`. -/
theorem splitRootIfFull_spec {fpBits W_val tMin : ℕ} {sl : BTreeSlice}
    {mapFn : ℕ → Option ℕ} {T : BTreeTree}
    (ht3 : 3 ≤ tMin) (halloc_pos : 1 ≤ sl.alloc) (halloc_val : sl.alloc + 1 < 2 ^ W_val)
    (hroot : T.rootIdx = sl.root)
    (hv : ValidSubtree true fpBits W_val tMin sl.alloc sl.nodes 0 (2 ^ fpBits - 1) mapFn T) :
    let sl1 := splitRootIfFull fpBits W_val tMin sl
    1 ≤ sl1.alloc ∧ sl1.alloc ≤ sl.alloc + 2 ∧ sl1.root = sl.root ∧
      ∃ T1 : BTreeTree,
        T1.rootIdx = sl1.root ∧
        metaCount (sl1.nodes sl1.root).metaWord < 2 * tMin - 1 ∧
        T1.height ≤ T.height + 1 ∧
        (tMin - 2) * (sl1.alloc - 1) + 2 * T1.potential tMin ≤
          (tMin - 2) * (sl.alloc - 1) + 2 * T.potential tMin ∧
        ValidSubtree true fpBits W_val tMin sl1.alloc sl1.nodes 0 (2 ^ fpBits - 1) mapFn T1 := by
  have hroot_lt : sl.root < sl.alloc := hroot ▸ hv.rootIdx_lt_alloc
  have hcnt_le := hroot ▸ hv.root_metaCount_le
  by_cases hfull : metaCount (sl.nodes sl.root).metaWord = 2 * tMin - 1
  · simp only [splitRootIfFull, hfull, beq_self_eq_true, ↓reduceIte]
    generalize hnodes' : Function.update _ sl.root _ = nodes'
    obtain ⟨leftT, rightT, hrtL, hrtR, -, -, hhtL, hhtR, hsubL, hsubR, hdisjLR, -, hsep_hi,
      hpotLR, hvL, hvR⟩ := splitFullNode_spec (alloc' := sl.alloc + 2) (nodes' := nodes')
        (leftIdx := sl.alloc) (rightIdx := sl.alloc + 1) (by omega) hv (by rwa [hroot])
        (by omega) (by omega) (by omega) (by omega)
        (hroot ▸ by update_simp [hnodes'.symm]) (hroot ▸ by update_simp [hnodes'.symm])
        fun v hv_er =>
          have := hv.leafCount_le_card_nodeSet.1 v (mem_of_mem_erase hv_er)
          have : v ≠ sl.root := hroot ▸ ne_of_mem_erase hv_er
          ⟨by update_simp [hnodes'.symm], by omega, by omega⟩
    subst hnodes'
    rw [hroot] at hsep_hi hvL hvR hsubL hsubR
    have hht_root : ∀ i : Fin 2, (![leftT, rightT] i).height =
        (![leftT, rightT] ⟨0, by decide⟩).height := Fin.forall_fin_two.2 ⟨rfl, hhtR.trans hhtL.symm⟩
    refine ⟨by omega, le_rfl, trivial, .branch sl.root 1 ![leftT, rightT], rfl,
      by simpa using show 1 < 2 * tMin - 1 by omega, BTreeTree.height_branch_of_eq hht_root ▸
        (Nat.add_comm _ _).trans_le (Nat.add_le_add_right hhtL.le 1), ?_, ?_⟩
    · rw [Nat.sub_add_comm halloc_pos, Nat.mul_add, BTreeTree.potential, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_zero]
      omega
    · set sp := splitFullNode fpBits W_val tMin (sl.nodes sl.root)
      have hsep_lt : sp.sep < 2 ^ (fpBits + 2) :=
        hsep_hi.trans ((Nat.sub_le _ _).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega)))
      have hlane0 : laneGet (fpBits + 2) sp.sep 0 = sp.sep := by
        simp [laneGet_eq_div_mod, Nat.mod_eq_of_lt hsep_lt]
      have hval0 : laneGet W_val (sl.alloc + (sl.alloc + 1) <<< W_val) 0 = sl.alloc := by
        simp [laneGet_eq_div_mod, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (Nat.lt_of_succ_lt halloc_val)]
      have hval1 : laneGet W_val (sl.alloc + (sl.alloc + 1) <<< W_val) 1 = sl.alloc + 1 := by
        simp [laneGet_eq_div_mod, Nat.shiftLeft_eq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _),
          Nat.div_eq_of_lt (Nat.lt_of_succ_lt halloc_val), Nat.mod_eq_of_lt halloc_val]
      simp only [ValidSubtree, Function.update_self, ↓reduceIte, le_refl, Nat.one_mul,
        Nat.sub_self, hlane0]
      refine ⟨by omega, trivial, trivial, by omega, hsep_lt, rootValsWord_lt halloc_val,
        Nat.zero_le _, hsep_hi, fun i j hij hj => by omega,
        Fin.forall_fin_two.2 ⟨mt (hsubL ·) (by simp [hroot_lt.ne]),
          mt (hsubR ·) (by simp [(hroot_lt.trans (Nat.lt_succ_self _)).ne])⟩,
        by simp [Fin.forall_fin_two, hdisjLR, hdisjLR.symm], hht_root,
        Fin.forall_fin_two.2
          ⟨⟨hval0.trans hrtL.symm, by simpa [childLo, childHi, hlane0] using hvL⟩,
            ⟨hval1.trans hrtR.symm, by simpa [childLo, childHi, hlane0] using hvR⟩⟩⟩
  · simp only [splitRootIfFull, beq_iff_eq, hfull, ↓reduceIte]
    exact ⟨halloc_pos, by omega, trivial, T, hroot, by omega, by omega, le_rfl, hv⟩

/-- Exact specification of `finishLeafInsert` on a non-full (`cnt < 2 * tMin - 1`) valid leaf. -/
theorem finishLeafInsert_leaf_spec {isRoot : Bool} {fpBits W_val tMin leafIdx cnt lo hi q val : ℕ}
    {sl : BTreeSlice} {mapFn : ℕ → Option ℕ}
    (ht2 : 2 ≤ tMin) (hcap : 2 * tMin < 2 ^ (fpBits + 2)) (hval : val < 2 ^ W_val)
    (hhi : hi < 2 ^ fpBits) (hqlo : lo ≤ q) (hqhi : q ≤ hi)
    (hv : ValidSubtree isRoot fpBits W_val tMin sl.alloc sl.nodes lo hi mapFn (.leaf leafIdx cnt))
    (hnonfull : cnt < 2 * tMin - 1) :
    let sl' := finishLeafInsert fpBits W_val tMin sl leafIdx q val
    sl'.alloc = sl.alloc ∧
      sl'.root = sl.root ∧
      (∀ v, v ≠ leafIdx → sl'.nodes v = sl.nodes v) ∧
      ∃ cnt' : ℕ,
        cnt' ≤ cnt + 1 ∧
        ValidSubtree isRoot fpBits W_val tMin sl'.alloc sl'.nodes lo hi
          (Function.update mapFn q (some val)) (.leaf leafIdx cnt') := by
  obtain ⟨hr_le, hlt_r, hge_r, hrank⟩ := hv.leaf_rank (by omega) hcap hhi hqlo hqhi
  obtain ⟨hidx_lt, hmeta, _, hkw, hvw, hbounds, hmono, href⟩ := id hv
  simp only [finishLeafInsert, hmeta, metaCount_mkNodeMeta]
  generalize swarRank fpBits (2 * tMin) cnt q (sl.nodes leafIdx).keysWord = r at *
  rcases hrank with ⟨hrc, hkey, -⟩ | ⟨hno, -⟩
  · rw [ite_eq_left (by simp [hrc, hkey])]
    exact ⟨rfl, rfl, fun v hv_ne => Function.update_of_ne hv_ne _ _, cnt, Nat.le_succ cnt,
      hkey ▸ hmeta ▸ hv.leaf_updateVal hval hrc⟩
  · have hq_lt : q < 2 ^ (fpBits + 2) :=
      (hqhi.trans_lt hhi).trans (Nat.pow_lt_pow_right (by decide) (by omega))
    rw [ite_eq_right (by simpa using hno r)]
    refine ⟨rfl, rfl, fun v hv_ne => Function.update_of_ne hv_ne _ _, cnt + 1, le_rfl, ?_⟩
    simp only [ValidSubtree, Function.update_self, laneGet_wordInsertAt hq_lt,
      laneGet_wordInsertAt hval]
    refine ⟨hidx_lt, trivial, by omega, wordInsertAt_lt hr_le hq_lt hkw,
      wordInsertAt_lt hr_le hval hvw,
      fun j hj => by split_ifs <;> first | exact ⟨hqlo, hqhi⟩ | exact hbounds _ (by omega),
      fun i j hij hj => ?_, fun q' hq1 hq2 => ?_⟩
    · have := hmono i j
      have := hmono (i - 1) (j - 1)
      have := hlt_r i
      have := hge_r (j - 1)
      have := hno (j - 1)
      split_ifs <;> omega
    · rcases eq_or_ne q' q with rfl | hqq
      · exact .inl ⟨r, by omega, by simp, by simp⟩
      · rw [Function.update_of_ne hqq]
        rcases href q' hq1 hq2 with ⟨j₀, hj₀, hkj₀, hmj₀⟩ | ⟨hno', hmno⟩
        · clear hmono href hbounds hlt_r hge_r hno
          exact .inl ⟨if j₀ < r then j₀ else j₀ + 1, by grind, by grind, by grind⟩
        · exact .inr
            ⟨fun j hj => by split_ifs <;> first | exact hqq.symm | exact hno' _ (by omega), hmno⟩

/-- Packed bit-width and SWAR preconditions at the root of any `ValidSubtree` under scalar
layout parameters. -/
theorem validSubtree_root_bounds_gen {isRoot : Bool}
    {fpBits wValLane tMin wMeta alloc lo hi : ℕ}
    {nodes : ℕ → BTreeNode} {mapFn : ℕ → Option ℕ} {T : BTreeTree}
    (ht1 : 1 ≤ tMin) (hmeta_cap : 4 * tMin ≤ 2 ^ wMeta) (hhi : hi < 2 ^ fpBits)
    (hv : ValidSubtree isRoot fpBits wValLane tMin alloc nodes lo hi mapFn T) :
    let nd := nodes T.rootIdx
    let cnt := metaCount nd.metaWord
    T.rootIdx < alloc ∧
    cnt ≤ 2 * tMin - 1 ∧
    nd.metaWord < 2 ^ wMeta ∧
    nd.keysWord < 2 ^ (cnt * (fpBits + 2)) ∧
    nd.keysWord < 2 ^ (2 * tMin * (fpBits + 2)) ∧
    nd.valsWord < 2 ^ (2 * tMin * wValLane) ∧
    (∀ j < cnt, laneGet (fpBits + 2) nd.keysWord j < 2 ^ fpBits) := by
  have hpow {c w x : ℕ} (hc : c ≤ 2 * tMin) (hx : x < 2 ^ (c * w)) : x < 2 ^ (2 * tMin * w) :=
    hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hc))
  have hmeta_lt {b : Bool} {c : ℕ} (hc : c ≤ 2 * tMin - 1) : mkNodeMeta b c < 2 ^ wMeta := by
    grind [mkNodeMeta]
  rcases T with ⟨idx, c0⟩ | ⟨idx, c0, cs⟩
  · obtain ⟨hidx, hmeta, hc_le, hkw, hvw, hbounds, _, _⟩ := hv
    simp only [BTreeTree.rootIdx, hmeta, metaCount_mkNodeMeta]
    exact ⟨hidx, hc_le, hmeta_lt hc_le, hkw, hpow (by omega) hkw, hpow (by omega) hvw,
      fun j hj => (hbounds j hj).2.trans_lt hhi⟩
  · obtain ⟨hidx, hmeta, _, hc_le, hkw, hvw, _, hhi_last, hmono, _, _, _, _⟩ := hv
    simp only [BTreeTree.rootIdx, hmeta, metaCount_mkNodeMeta]
    exact ⟨hidx, hc_le, hmeta_lt hc_le, hkw, hpow (by omega) hkw, hpow (by omega) hvw,
      fun j hj => (lanes_le hmono _ _ (Nat.le_sub_one_of_lt hj) (by omega)).trans_lt
        (hhi_last.trans hhi)⟩

/-- Packed metadata, keys, values, and separator bounds for `splitFullNode` under scalar lane
widths. -/
theorem splitFullNode_bits_lt {fp wV t wM : ℕ} {nd : BTreeNode}
    (ht1 : 1 ≤ t) (hmeta_cap : 4 * t ≤ 2 ^ wM)
    (hk : nd.keysWord < 2 ^ (2 * t * (fp + 2)))
    (hvW : nd.valsWord < 2 ^ (2 * t * wV)) :
    let res := splitFullNode fp wV t nd
    res.left.metaWord < 2 ^ wM ∧
    res.left.keysWord < 2 ^ (2 * t * (fp + 2)) ∧
    res.left.valsWord < 2 ^ (2 * t * wV) ∧
    res.sep < 2 ^ (fp + 2) ∧
    res.right.metaWord < 2 ^ wM ∧
    res.right.keysWord < 2 ^ (2 * t * (fp + 2)) ∧
    res.right.valsWord < 2 ^ (2 * t * wV) := by
  have htake {wL m x : ℕ} (hm : m ≤ 2 * t) : wordTakeLow wL m x < 2 ^ (2 * t * wL) :=
    (wordTakeLow_lt wL m x).trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right wL hm))
  have hdrop {wL x : ℕ} (hx : x < 2 ^ (2 * t * wL)) : wordDropLow wL t x < 2 ^ (2 * t * wL) :=
    wordDropLow_eq_div wL t x ▸ (Nat.div_le_self _ _).trans_lt hx
  unfold splitFullNode mkNodeMeta
  split_ifs <;> dsimp only <;> exact ⟨by omega, htake (by omega), htake (by omega),
    Cslib.DataStructure.laneGet_lt .., by omega, hdrop hk, hdrop hvW⟩

/-- Validity of both child subtrees after splitting a full child of a valid branch. -/
theorem splitFullChild_next_valid {isRoot : Bool}
    {fp wV t idx c0 lo hi : ℕ} {sl : BTreeSlice} {mf : ℕ → Option ℕ}
    {cs : Fin (c0 + 1) → BTreeTree} {r_fin : Fin (c0 + 1)}
    (ht2 : 2 ≤ t)
    (hv : ValidSubtree isRoot fp wV t sl.alloc sl.nodes lo hi mf (.branch idx c0 cs))
    (hfull : metaCount (sl.nodes (cs r_fin).rootIdx).metaWord = 2 * t - 1) :
    let sp := splitFullNode fp wV t (sl.nodes (cs r_fin).rootIdx)
    let nodes3 := Function.update (Function.update (Function.update sl.nodes
      (cs r_fin).rootIdx sp.left) sl.alloc sp.right) idx
      ⟨mkNodeMeta false (c0 + 1),
        wordInsertAt (fp + 2) r_fin.val sp.sep (sl.nodes idx).keysWord,
        wordInsertAt wV (r_fin.val + 1) sl.alloc (sl.nodes idx).valsWord⟩
    (∀ u, sl.alloc + 1 ≤ u → nodes3 u = sl.nodes u) ∧
    ∃ leftT rightT : BTreeTree,
      leftT.rootIdx = (cs r_fin).rootIdx ∧
      rightT.rootIdx = sl.alloc ∧
      metaCount (nodes3 (cs r_fin).rootIdx).metaWord < 2 * t - 1 ∧
      metaCount (nodes3 sl.alloc).metaWord < 2 * t - 1 ∧
      leftT.height = (cs r_fin).height ∧
      rightT.height = (cs r_fin).height ∧
      sp.sep < childHi (fp + 2) hi c0 (sl.nodes idx).keysWord r_fin.val ∧
      ValidSubtree false fp wV t (sl.alloc + 1) nodes3
        (childLo (fp + 2) lo (sl.nodes idx).keysWord r_fin.val) sp.sep mf leftT ∧
      ValidSubtree false fp wV t (sl.alloc + 1) nodes3 (sp.sep + 1)
        (childHi (fp + 2) hi c0 (sl.nodes idx).keysWord r_fin.val) mf rightT := by
  extract_lets sp nodes3
  obtain ⟨hidx, _, _, _, _, _, _, _, _, hnot, _, _, hcs⟩ := hv
  have hne_ci : (cs r_fin).rootIdx ≠ idx := fun h => hnot r_fin (h ▸ (cs r_fin).rootIdx_mem_nodeSet)
  have hchild_lt : (cs r_fin).rootIdx < sl.alloc := (hcs r_fin).2.rootIdx_lt_alloc
  obtain ⟨leftT, rightT, hrtL, hrtR, hcntL, hcntR, hhtL, hhtR, _, _, _, _, hsep_chi, _, hvL, hvR⟩ :=
    splitFullNode_spec (alloc' := sl.alloc + 1) (nodes' := nodes3)
      (leftIdx := (cs r_fin).rootIdx) (rightIdx := sl.alloc) ht2 (hcs r_fin).2 hfull
      (Nat.le_succ _) (Nat.lt_succ_of_lt hchild_lt) (Nat.lt_succ_self _) hchild_lt.ne
      (by update_simp [nodes3, sp]) (by update_simp [nodes3, sp])
      fun v hv_er =>
        have ⟨hne, hm⟩ := mem_erase.mp hv_er
        have hv_lt := (hcs r_fin).2.leafCount_le_card_nodeSet.1 v hm
        have hv_idx : v ≠ idx := fun h => hnot r_fin (h ▸ hm)
        ⟨by update_simp [nodes3], hne, hv_lt.ne⟩
  exact ⟨fun u hu => by update_simp [nodes3], leftT, rightT, hrtL, hrtR, by omega, by omega,
    hhtL, hhtR, hsep_chi, hvL, hvR⟩

end Cslib.DataStructure.Dictionary.SuccinctWhp

end
