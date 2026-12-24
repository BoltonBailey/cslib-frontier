/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SubconstantRedundancy.TreeQuery

/-!
# Normal-Path Fresh Insertion in the Multi-Level Dictionary Tree

This file formalizes collision- and overflow-free fresh insertion (`normalInsertFresh`) for the
subconstant-redundancy dictionary tree of Tianxiao Li, Jingxun Liang, Huacheng Yu, and Renfei Zhou,
*Dynamic Dictionary with Subconstant Wasted Bits per Key* ([LiLiangYuZhou2024, Section 5.3];
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1), PDF pp. 30–31 / printed pp. 29–30).

When all node seeds remain good on `Insert.insert x (P.paddedDom d)`, `normalInsertFresh` stores
`(x_quot^[1], v)` directly in the level-1 root storage table at `u_1 = nodeAt 1 x` and pushes
`(x_id^[ℓ], x_id^[ℓ - 1])` onto the waiting list of every visited node `u_ℓ = nodeAt ℓ x` across
levels `2 ≤ ℓ ≤ depth`.

## Main definitions

* `TreeSchedule.TreeState.normalInsertFresh`: normal-path fresh key insertion.
* `TreeSchedule.TreeState.removeWaitAtNode`: helper for Algorithm 3 (`deleteAndGetQuotient`)
  removing a waiting entry at an intermediate node.
* `TreeSchedule.TreeState.replaceAtNode`: helper for Algorithm 3 replacing a popped quotient at a
  node.

## Main results

* `TreeSchedule.TreeState.normalInsertFresh_root_cap`,
  `TreeSchedule.TreeState.normalInsertFresh_root_notMem`,
  `TreeSchedule.TreeState.normalInsertFresh_wait_cap`,
  `TreeSchedule.TreeState.normalInsertFresh_wait_notMem`: root-table and waiting-list capacity and
  freshness bounds when all seeds stay good on `Insert.insert x (P.paddedDom d)`.
* `TreeSchedule.TreeState.roots_normalInsertFresh`,
  `TreeSchedule.TreeState.rootKeyCount_normalInsertFresh`,
  `TreeSchedule.TreeState.inner_table_normalInsertFresh`,
  `TreeSchedule.TreeState.leaves_toFixedEncoded_normalInsertFresh`,
  `TreeSchedule.TreeState.nodeWait_normalInsertFresh_self_push`: root-table, root-key-count,
  inner-table, leaf-encoding, and visited waiting-list equations for `normalInsertFresh`.
* `TreeSchedule.TreeState.wellFormedPadded_normalInsertFresh`: preservation of `WellFormedPadded`
  with storage-level map `Function.update storeLvl x 1`.
* `TreeSchedule.TreeState.seeds_removeWaitAtNode`,
  `TreeSchedule.TreeState.sentCount_removeWaitAtNode`,
  `TreeSchedule.TreeState.nodeDom_removeWaitAtNode`,
  `TreeSchedule.TreeState.nodeQuery_removeWaitAtNode`,
  `TreeSchedule.TreeState.nodeWait_removeWaitAtNode_same`,
  `TreeSchedule.TreeState.nodeWait_removeWaitAtNode_other`: node-component frame equations after
  removing a waiting entry during Algorithm 3.
* `TreeSchedule.TreeState.seeds_replaceAtNode`,
  `TreeSchedule.TreeState.sentCount_replaceAtNode`,
  `TreeSchedule.TreeState.nodeDom_replaceAtNode_same`,
  `TreeSchedule.TreeState.nodeDom_replaceAtNode_other`,
  `TreeSchedule.TreeState.nodeQuery_replaceAtNode_same`,
  `TreeSchedule.TreeState.nodeQuery_replaceAtNode_other`,
  `TreeSchedule.TreeState.nodeWait_replaceAtNode_same`,
  `TreeSchedule.TreeState.nodeWait_replaceAtNode_other`: node-component update and frame equations
  after quotient replacement during Algorithm 3.
* `TreeSchedule.TreeState.untouched_removeWaitAtNode`,
  `TreeSchedule.TreeState.untouched_replaceAtNode`: whole-node frame equations for
  `removeWaitAtNode` and `replaceAtNode`.
* `TreeSchedule.TreeState.removeWaitAtNode_inner`,
  `TreeSchedule.TreeState.removeWaitAtNode_depth`,
  `TreeSchedule.TreeState.replaceAtNode_inner_of_mem`,
  `TreeSchedule.TreeState.replaceAtNode_depth_of_mem`: branch reduction equations rewriting
  `removeWaitAtNode` and `replaceAtNode` to `updateInner` and `updateLeaf`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.SubconstantRedundancy

open Cslib.DataStructure
open Cslib.DataStructure.Dictionary
open Finset
open scoped TreeSchedule TreeSchedule.SeedAssignment

namespace TreeSchedule.TreeState

variable {P : TreeSchedule}

private theorem notMem_image_idAt_of_fresh (seeds : P.SeedAssignment)
    {S : Finset (Fin P.paddedUniv)} {x : Fin P.paddedUniv} (hx_fresh : x ∉ S)
    (hgood' : seeds.AllGoodSeeds (Insert.insert x S)) {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth)
    {p : Fin P.paddedUniv → Prop} [DecidablePred p] :
    seeds.idAt ℓ h1 hℓ x ∉
      ((seeds.activeAt S ℓ hℓ (seeds.nodeAt ℓ hℓ x)).filter p).image (seeds.idAt ℓ h1 hℓ) := by
  intro hmem
  obtain ⟨y, hy_filt, hid_eq⟩ := mem_image.mp hmem
  have hinj := seeds.injOn_idAt_activeAt hgood' h1 hℓ (seeds.nodeAt ℓ hℓ x)
  rw [seeds.activeAt_insert_self] at hinj
  have := hinj (mem_insert_of_mem (mem_filter.mp hy_filt).1) (mem_insert_self x _) hid_eq
  grind

/-- The level-1 root table at `nodeAt 1 x` has strict spare capacity before inserting a fresh key
`x` whose augmented domain keeps all node seeds good. -/
theorem normalInsertFresh_root_cap
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d))) :
    (st.roots (st.seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) x)).table.tableMeta.dom.card <
      P.tableCap 1 := by
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have := card_root_dom_add_eq hwf (st.seeds.nodeAt 1 h1d x)
  have hhi := (st.seeds.load_bounds_of_allGoodSeeds hgood' h1d (st.seeds.nodeAt 1 h1d x)).2
  rw [st.seeds.activeAt_insert_self, card_insert_of_notMem (by grind)] at hhi
  grind

/-- The level-1 compressed ID `idAt 1 x` is absent from the root table at `nodeAt 1 x` for a fresh
key `x` whose augmented domain keeps all node seeds good. -/
theorem normalInsertFresh_root_notMem
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d))) :
    st.seeds.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x ∉
      (st.roots (st.seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) x)).table.tableMeta.dom :=
  (nodeDom_one st le_rfl (Nat.one_le_of_lt P.two_le_depth) _ ▸
    hwf.dom_eq 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) _) ▸
    notMem_image_idAt_of_fresh st.seeds hx_fresh hgood' le_rfl _

/-- The waiting list at `nodeAt ℓ x` (`2 ≤ ℓ ≤ depth`) has room for one more entry before inserting
a fresh key `x` whose augmented domain keeps all node seeds good. -/
theorem normalInsertFresh_wait_cap
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d)))
    (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) :
    (st.nodeWait ℓ h2 hℓ (st.seeds.nodeAt ℓ hℓ x)).entries.length + 1 ≤ P.waitCap ℓ := by
  rw [← WaitingList.card_dom, card_nodeWait_dom_eq hwf h2 hℓ]
  have := st.seeds.load_bounds_of_allGoodSeeds hwf.goodSeeds hℓ (st.seeds.nodeAt ℓ hℓ x)
  have hhi := (st.seeds.load_bounds_of_allGoodSeeds hgood' hℓ (st.seeds.nodeAt ℓ hℓ x)).2
  rw [st.seeds.activeAt_insert_self, card_insert_of_notMem (by grind)] at hhi
  have := P.nHigh_sub_nLow (by omega : 1 ≤ ℓ) hℓ
  omega

/-- The level-`ℓ` compressed ID `idAt ℓ x` (`2 ≤ ℓ ≤ depth`) is absent from the waiting list at
`nodeAt ℓ x` for a fresh key `x` whose augmented domain keeps all node seeds good. -/
theorem normalInsertFresh_wait_notMem
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d)))
    (ℓ : ℕ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) :
    st.seeds.idAt ℓ (by omega) hℓ x ∉
      (st.nodeWait ℓ h2 hℓ (st.seeds.nodeAt ℓ hℓ x)).dom :=
  hwf.wait_dom_eq ℓ h2 hℓ _ ▸ notMem_image_idAt_of_fresh st.seeds hx_fresh hgood' (by omega) hℓ

/-- Normal-path insertion of a fresh internal key `x ∉ P.paddedDom d` when all current node seeds
remain good on `Insert.insert x (P.paddedDom d)` (`Section 5.3`, PDF pp. 30–31 / printed
pp. 29–30): stores `(q_1, v)` at the root `u_1` and pushes `(x_id^[ℓ], x_id^[ℓ - 1])` onto each
visited node's waiting list at `2 ≤ ℓ ≤ depth`. -/
noncomputable def normalInsertFresh
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (v : Fin P.valBound) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d))) : P.TreeState :=
  let h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  let u₁ := st.seeds.nodeAt 1 h1d x
  let id₁ := st.seeds.idAt 1 le_rfl h1d x
  let q₁ := st.seeds.quotAt 1 le_rfl h1d x
  let u_d := st.seeds.nodeAt P.depth le_rfl x
  let ln := st.leaves u_d
  { topSeed := st.topSeed
    roots := Function.update st.roots u₁
      { (st.roots u₁) with
        table := (st.roots u₁).table.insert id₁ (q₁, v)
          (normalInsertFresh_root_cap st hwf x hx_fresh hgood')
          (normalInsertFresh_root_notMem st hwf x hx_fresh hgood') }
    inner := fun ℓ h2 hlt u =>
      if hu : u = st.seeds.nodeAt ℓ hlt.le x then
        have hwc : (st.inner ℓ h2 hlt u).wait.entries.length + 1 ≤ P.waitCap ℓ := by
          subst hu
          simpa only [nodeWait_inner _ h2 hlt hlt.le] using
            normalInsertFresh_wait_cap st hwf x hx_fresh hgood' ℓ h2 hlt.le
        have hwn : st.seeds.idAt ℓ (by omega) hlt.le x ∉ (st.inner ℓ h2 hlt u).wait.dom := by
          subst hu
          simpa only [nodeWait_inner _ h2 hlt hlt.le] using
            normalInsertFresh_wait_notMem st hwf x hx_fresh hgood' ℓ h2 hlt.le
        { (st.inner ℓ h2 hlt u) with
          wait := (st.inner ℓ h2 hlt u).wait.push
            (st.seeds.idAt ℓ (by omega) hlt.le x)
            (st.seeds.idAt (ℓ - 1) (by omega) (by omega) x) hwc hwn }
      else st.inner ℓ h2 hlt u
    leaves := Function.update st.leaves u_d
      { ln with
        leafMeta :=
          { ln.leafMeta with
            wait := ln.leafMeta.wait.push (st.seeds.idAt P.depth h1d le_rfl x)
              (st.seeds.idAt (P.depth - 1) (by have := P.two_le_depth; omega) (by omega) x)
              (by
                simpa only [nodeWait_depth] using
                  normalInsertFresh_wait_cap st hwf x hx_fresh hgood' P.depth P.two_le_depth le_rfl)
              (by
                simpa only [nodeWait_depth] using
                  normalInsertFresh_wait_notMem st hwf x hx_fresh hgood' P.depth P.two_le_depth
                    le_rfl) } }
    sentCount := st.sentCount }

@[simp]
theorem seeds_normalInsertFresh
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (v : Fin P.valBound) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d))) :
    (st.normalInsertFresh hwf x v hx_fresh hgood').seeds = st.seeds :=
  seeds_congr rfl
    (fun u => by
      by_cases hu : u = st.seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) x <;>
        simp [normalInsertFresh, hu])
    (fun _ _ _ _ => by
      dsimp only [normalInsertFresh]
      split_ifs <;> rfl)
    (fun u => by
      by_cases hu : u = st.seeds.nodeAt P.depth le_rfl x <;> simp [normalInsertFresh, hu])

theorem sentCount_normalInsertFresh
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (v : Fin P.valBound) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d))) :
    (st.normalInsertFresh hwf x v hx_fresh hgood').sentCount = st.sentCount := by
  dsimp only [normalInsertFresh]

/-- `normalInsertFresh` updates only the level-1 root node at `nodeAt 1 x`, inserting
`(x_quot^[1], v)` at `x_id^[1]` into its storage table. -/
theorem roots_normalInsertFresh
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (v : Fin P.valBound) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d))) :
    (st.normalInsertFresh hwf x v hx_fresh hgood').roots =
      Function.update st.roots (st.seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) x)
        { seed := (st.roots (st.seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) x)).seed
          table := (st.roots (st.seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) x)).table.insert
            (st.seeds.idAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x)
            (st.seeds.quotAt 1 le_rfl (Nat.one_le_of_lt P.two_le_depth) x, v)
            (normalInsertFresh_root_cap st hwf x hx_fresh hgood')
            (normalInsertFresh_root_notMem st hwf x hx_fresh hgood') } := by
  unfold normalInsertFresh
  rfl

/-- `normalInsertFresh` increases the total level-1 root key count by `1`. -/
theorem rootKeyCount_normalInsertFresh
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (v : Fin P.valBound) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d))) :
    (st.normalInsertFresh hwf x v hx_fresh hgood').rootKeyCount = st.rootKeyCount + 1 := by
  dsimp only [rootKeyCount]
  rw [roots_normalInsertFresh]
  have hmem := Finset.mem_univ (st.seeds.nodeAt 1 (Nat.one_le_of_lt P.two_le_depth) x)
  rw [← add_sum_erase Finset.univ _ hmem, ← add_sum_erase Finset.univ _ hmem,
    Function.update_self, Nat.add_right_comm _ _ 1]
  dsimp only
  rw [StorageTable.dom_insert,
    card_insert_of_notMem (normalInsertFresh_root_notMem st hwf x hx_fresh hgood')]
  congr 1
  exact sum_congr rfl fun u hu => by
    rw [Function.update_of_ne (ne_of_mem_erase hu)]

/-- `normalInsertFresh` leaves every inner-node storage table unchanged. -/
theorem inner_table_normalInsertFresh
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (v : Fin P.valBound) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d)))
    {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ)) :
    ((st.normalInsertFresh hwf x v hx_fresh hgood').inner ℓ h2 hlt u).table =
      (st.inner ℓ h2 hlt u).table := by
  dsimp only [normalInsertFresh]
  split_ifs <;> rfl

/-- `normalInsertFresh` leaves every leaf node's fixed-encoded minimap state unchanged. -/
theorem leaves_toFixedEncoded_normalInsertFresh
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (v : Fin P.valBound) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d)))
    (u : Fin (P.numNodes P.depth)) :
    ((st.normalInsertFresh hwf x v hx_fresh hgood').leaves u).toFixedEncoded =
      (st.leaves u).toFixedEncoded := by
  dsimp only [normalInsertFresh]
  rcases eq_or_ne u (st.seeds.nodeAt P.depth le_rfl x) with rfl | hu
  · rw [Function.update_self]
    rfl
  · rw [Function.update_of_ne hu]

/-- `normalInsertFresh` leaves the waiting list of every node other than `nodeAt ℓ x`
unchanged. -/
theorem nodeWait_normalInsertFresh_of_ne
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (v : Fin P.valBound) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d)))
    {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) {u : Fin (P.numNodes ℓ)}
    (hu : u ≠ st.seeds.nodeAt ℓ hℓ x) :
    (st.normalInsertFresh hwf x v hx_fresh hgood').nodeWait ℓ h2 hℓ u = st.nodeWait ℓ h2 hℓ u := by
  by_cases hlt : ℓ < P.depth
  · simp only [nodeWait_inner _ h2 hlt, normalInsertFresh, dite_eq_right hu]
  · obtain rfl : ℓ = P.depth := by omega
    simp only [nodeWait_depth, normalInsertFresh, Function.update_of_ne hu]

/-- `normalInsertFresh` pushes `(x_id^[ℓ], x_id^[ℓ - 1])` onto the waiting list of
`nodeAt ℓ x`. -/
private theorem nodeWait_normalInsertFresh_self
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (v : Fin P.valBound) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d)))
    {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) :
    ((st.normalInsertFresh hwf x v hx_fresh hgood').nodeWait ℓ h2 hℓ
        (st.seeds.nodeAt ℓ hℓ x)).dom =
        Insert.insert (st.seeds.idAt ℓ (by omega) hℓ x)
          (st.nodeWait ℓ h2 hℓ (st.seeds.nodeAt ℓ hℓ x)).dom ∧
      ((st.normalInsertFresh hwf x v hx_fresh hgood').nodeWait ℓ h2 hℓ
        (st.seeds.nodeAt ℓ hℓ x)).lookup =
        Function.update (st.nodeWait ℓ h2 hℓ (st.seeds.nodeAt ℓ hℓ x)).lookup
          (st.seeds.idAt ℓ (by omega) hℓ x)
          (some (st.seeds.idAt (ℓ - 1) (by omega) (by omega) x)) := by
  by_cases hlt : ℓ < P.depth
  · simp only [nodeWait_inner _ h2 hlt, normalInsertFresh]
    exact ⟨WaitingList.dom_push .., funext fun _ => WaitingList.lookup_push ..⟩
  · obtain rfl : ℓ = P.depth := by omega
    simp only [nodeWait_depth, normalInsertFresh, Function.update_self]
    exact ⟨WaitingList.dom_push .., funext fun _ => WaitingList.lookup_push ..⟩

/-- `normalInsertFresh` prepends `(x_id^[ℓ], x_id^[ℓ - 1])` to the `entries` of
`nodeAt ℓ x`. -/
theorem nodeWait_normalInsertFresh_self_entries
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (v : Fin P.valBound) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d)))
    {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) :
    ((st.normalInsertFresh hwf x v hx_fresh hgood').nodeWait ℓ h2 hℓ
        (st.seeds.nodeAt ℓ hℓ x)).entries =
      (st.seeds.idAt ℓ (by omega) hℓ x,
       st.seeds.idAt (ℓ - 1) (by omega) (by omega) x) ::
        (st.nodeWait ℓ h2 hℓ (st.seeds.nodeAt ℓ hℓ x)).entries := by
  by_cases hlt : ℓ < P.depth
  · simp [nodeWait_inner _ h2 hlt, normalInsertFresh, WaitingList.entries_push]
  · obtain rfl : ℓ = P.depth := by omega
    simp [nodeWait_depth, normalInsertFresh, WaitingList.entries_push]

/-- `normalInsertFresh` updates the waiting list of `nodeAt ℓ x` (`2 ≤ ℓ ≤ depth`) to
`WaitingList.push` of `(x_id^[ℓ], x_id^[ℓ - 1])`. -/
theorem nodeWait_normalInsertFresh_self_push
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (v : Fin P.valBound) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d)))
    {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) :
    (st.normalInsertFresh hwf x v hx_fresh hgood').nodeWait ℓ h2 hℓ (st.seeds.nodeAt ℓ hℓ x) =
      (st.nodeWait ℓ h2 hℓ (st.seeds.nodeAt ℓ hℓ x)).push
        (st.seeds.idAt ℓ (by omega) hℓ x)
        (st.seeds.idAt (ℓ - 1) (by omega) (by omega) x)
        (normalInsertFresh_wait_cap st hwf x hx_fresh hgood' ℓ h2 hℓ)
        (normalInsertFresh_wait_notMem st hwf x hx_fresh hgood' ℓ h2 hℓ) := by
  have hext : ∀ {w₁ w₂ : WaitingList (P.idBits ℓ) (P.idBits (ℓ - 1)) (P.waitCap ℓ)},
      w₁.entries = w₂.entries → w₁ = w₂ := by
    rintro ⟨e₁, _, _⟩ ⟨e₂, _, _⟩ rfl
    rfl
  exact hext ((nodeWait_normalInsertFresh_self_entries st hwf x v hx_fresh hgood' h2 hℓ).trans
    (WaitingList.entries_push ..).symm)

/-- **Normal-path fresh insertion preserves `WellFormedPadded`** (`storeLvl` extended with
`x ↦ 1`). -/
theorem wellFormedPadded_normalInsertFresh
    {scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)}
    (st : P.TreeState) {d : P.PaddedDict} {storeLvl : Fin P.paddedUniv → ℕ}
    (hwf : st.WellFormedPadded scheme d storeLvl)
    (x : Fin P.paddedUniv) (v : Fin P.valBound) (hx_fresh : x ∉ P.paddedDom d)
    (hgood' : st.seeds.AllGoodSeeds (Insert.insert x (P.paddedDom d))) :
    (st.normalInsertFresh hwf x v hx_fresh hgood').WellFormedPadded scheme
      (Function.update d x (some v)) (Function.update storeLvl x 1) := by
  set st' := st.normalInsertFresh hwf x v hx_fresh hgood'
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hgt1 {ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
      st'.nodeDom ℓ h1 hℓ u = st.nodeDom ℓ h1 hℓ u ∧
        ∀ k, st'.nodeQuery scheme ℓ h1 hℓ u k = st.nodeQuery scheme ℓ h1 hℓ u k := by
    rcases lt_or_eq_of_le hℓ with hlt | rfl
    · simp only [nodeDom_inner _ h1 h2 hlt hℓ, nodeQuery_inner _ _ h1 h2 hlt hℓ,
        st', normalInsertFresh]
      split_ifs <;> exact ⟨rfl, fun _ => rfl⟩
    · by_cases hu : u = st.seeds.nodeAt P.depth le_rfl x <;>
        simp [st', normalInsertFresh, LeafNode.dom, LeafNode.query, LeafNode.toFixedEncoded, hu]
  refine
    { goodSeeds := by simpa [st'] using hgood'
      storeLvl_bounds := fun y hy => by
        have := hwf.storeLvl_bounds y
        grind
      storeLvl_outside := fun y hy => by
        have := hwf.storeLvl_outside y
        grind
      dom_eq := fun ℓ h1 hℓ u => ?_
      query_eq_of_storeLvl := fun ℓ h1 hℓ u y vy hdy hny hsly => ?_
      inner_full := fun ℓ h2 hlt u => by
        dsimp only [st', normalInsertFresh]
        split_ifs <;> exact hwf.inner_full ℓ h2 hlt u
      wait_dom_eq := fun ℓ h2 hℓ u => ?_
      wait_lookup_eq := fun ℓ h2 hℓ u y hy hsly => ?_ }
  · simp only [st', seeds_normalInsertFresh, P.paddedDom_update_some]
    rcases eq_or_ne ℓ 1 with rfl | h_one
    · rcases eq_or_ne u (st.seeds.nodeAt 1 h1d x) with rfl | hu
      · rw [nodeDom_one, normalInsertFresh]
        simp only [Function.update_self, StorageTable.dom_insert,
          ← nodeDom_one st le_rfl hℓ, hwf.dom_eq 1 le_rfl hℓ, ← image_insert]
        exact congrArg _ (by grind)
      · rw [nodeDom_one, normalInsertFresh]
        simp only [Function.update_of_ne hu, ← nodeDom_one st le_rfl hℓ, hwf.dom_eq 1 le_rfl hℓ]
        exact congrArg _ (by grind)
    · rw [(hgt1 h1 (by omega) hℓ u).1, hwf.dom_eq ℓ h1 hℓ u]
      exact congrArg _ (by grind)
  · simp only [st', seeds_normalInsertFresh] at hny ⊢
    rcases eq_or_ne ℓ 1 with rfl | h_one
    · rcases eq_or_ne y x with rfl | hyx
      · obtain ⟨rfl, rfl⟩ : vy = v ∧ u = st.seeds.nodeAt 1 h1d y :=
          ⟨Option.some.inj (Function.update_self y (some v) d ▸ hdy).symm, hny.symm⟩
        simp [normalInsertFresh]
      · rw [Function.update_of_ne hyx] at hdy hsly
        have hy_old := hwf.query_eq_of_storeLvl 1 le_rfl hℓ u y vy hdy hny hsly
        rcases eq_or_ne u (st.seeds.nodeAt 1 h1d x) with rfl | hu
        · have hid_ne := (st.seeds.injOn_idAt_activeAt hgood' le_rfl h1d _).ne
            (SeedAssignment.mem_activeAt_iff.mpr ⟨mem_insert_of_mem (by simp [hdy]), hny⟩)
            (by grind) hyx
          simpa [normalInsertFresh, hid_ne] using hy_old
        · simpa [normalInsertFresh, hu] using hy_old
    · have hyx : y ≠ x := by grind
      rw [Function.update_of_ne hyx] at hdy hsly
      exact ((hgt1 h1 (by omega) hℓ u).2 _).trans
        (hwf.query_eq_of_storeLvl ℓ h1 hℓ u y vy hdy hny hsly)
  · simp only [st', seeds_normalInsertFresh, P.paddedDom_update_some]
    rcases eq_or_ne u (st.seeds.nodeAt ℓ hℓ x) with rfl | hu
    · rw [(nodeWait_normalInsertFresh_self st hwf x v hx_fresh hgood' h2 hℓ).1,
        hwf.wait_dom_eq ℓ h2 hℓ _, ← image_insert]
      exact congrArg _ (by grind)
    · rw [nodeWait_normalInsertFresh_of_ne st hwf x v hx_fresh hgood' h2 hℓ hu,
        hwf.wait_dom_eq ℓ h2 hℓ _]
      exact congrArg _ (by grind)
  · simp only [st', seeds_normalInsertFresh, P.paddedDom_update_some] at hy ⊢
    rcases eq_or_ne y x with rfl | hyx
    · obtain ⟨_, rfl⟩ := SeedAssignment.mem_activeAt_iff.mp hy
      rw [(nodeWait_normalInsertFresh_self st hwf y v hx_fresh hgood' h2 hℓ).2,
        Function.update_self]
    · rw [Function.update_of_ne hyx] at hsly
      have hy_old := hwf.wait_lookup_eq ℓ h2 hℓ u y (by grind) hsly
      rcases eq_or_ne u (st.seeds.nodeAt ℓ hℓ x) with rfl | hu
      · have hid_ne := (st.seeds.injOn_idAt_activeAt hgood' (by omega) hℓ _).ne hy (by grind) hyx
        rw [(nodeWait_normalInsertFresh_self st hwf x v hx_fresh hgood' h2 hℓ).2,
          Function.update_of_ne hid_ne, hy_old]
      · rw [nodeWait_normalInsertFresh_of_ne st hwf x v hx_fresh hgood' h2 hℓ hu, hy_old]

/-! ## Section 1: Uniform node helpers for `Algorithm 3` (`removeWaitAtNode`, `replaceAtNode`) -/

private def removeWaitLeafAt (st : P.TreeState) (u : Fin (P.numNodes P.depth))
    (k : Fin (2 ^ P.idBits P.depth)) : P.TreeState :=
  let ln := st.leaves u
  st.updateLeaf u
    { ln with leafMeta := { ln.leafMeta with wait := ln.leafMeta.wait.remove k } }

/-- Remove `k` from the waiting list of node `(L, uL)` (`2 ≤ L ≤ depth`). -/
def removeWaitAtNode (st : P.TreeState) (L : ℕ) (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L)) : P.TreeState :=
  if hlt : L < P.depth then
    let nd := st.inner L h2L hlt uL
    st.updateInner L h2L hlt uL { nd with wait := nd.wait.remove k }
  else
    have hd : L = P.depth := by omega
    Eq.ndrec
      (motive := fun m => Fin (P.numNodes m) → Fin (2 ^ P.idBits m) → P.TreeState)
      (removeWaitLeafAt st) hd.symm uL k

private theorem node_congr_of_untouched_ge_two {st st' : P.TreeState} {L : ℕ}
    (uL : Fin (P.numNodes L))
    (hunt : st'.roots = st.roots ∧
      (∀ {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ)),
        (∀ h_eq : ℓ = L, h_eq ▸ u ≠ uL) → st'.inner ℓ h2 hlt u = st.inner ℓ h2 hlt u) ∧
      (∀ (u : Fin (P.numNodes P.depth)), (∀ h_eq : P.depth = L, h_eq ▸ u ≠ uL) →
        st'.leaves u = st.leaves u))
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hdiff : ∀ h_eq : ℓ = L, h_eq ▸ u ≠ uL) :
    st'.nodeDom ℓ h1 hℓ u = st.nodeDom ℓ h1 hℓ u ∧
    (∀ (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)) k,
      st'.nodeQuery scheme ℓ h1 hℓ u k = st.nodeQuery scheme ℓ h1 hℓ u k) ∧
    (∀ h2 : 2 ≤ ℓ, st'.nodeWait ℓ h2 hℓ u = st.nodeWait ℓ h2 hℓ u) :=
  node_congr st' st h1 hℓ u (fun _ => congrFun hunt.1 _)
    (fun h2 hlt => hunt.2.1 h2 hlt u hdiff)
    (fun hd => by
      subst hd
      exact hunt.2.2 u hdiff)

private theorem removeWaitAtNode_frame (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L)
    (hLL : L ≤ P.depth) (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L)) :
    let st' := st.removeWaitAtNode L h2L hLL uL k
    st'.seeds = st.seeds ∧ st'.sentCount = st.sentCount ∧
      (st'.nodeDom L (by omega) hLL uL = st.nodeDom L (by omega) hLL uL ∧
        ∀ (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth)) k',
          st'.nodeQuery scheme L (by omega) hLL uL k' =
            st.nodeQuery scheme L (by omega) hLL uL k') ∧
      (st'.roots = st.roots ∧
        (∀ {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ)),
          (∀ h_eq : ℓ = L, h_eq ▸ u ≠ uL) → st'.inner ℓ h2 hlt u = st.inner ℓ h2 hlt u) ∧
        (∀ (u : Fin (P.numNodes P.depth)), (∀ h_eq : P.depth = L, h_eq ▸ u ≠ uL) →
          st'.leaves u = st.leaves u)) := by
  dsimp only [removeWaitAtNode]
  rcases lt_or_eq_of_le hLL with hLlt | rfl
  · rw [dite_eq_left hLlt]
    exact ⟨st.seeds_updateInner_of_seed_eq h2L hLlt _ _ rfl, rfl,
      ⟨by simp [nodeDom_inner _ (by omega) h2L hLlt hLL],
        fun _ _ => by simp [nodeQuery_inner _ _ (by omega) h2L hLlt hLL]⟩,
      rfl, fun h2 hlt u hd => st.inner_updateInner_of_ne h2L hLlt uL _ h2 hlt u hd,
      fun _ _ => rfl⟩
  · simp only [lt_irrefl, ↓reduceDIte, removeWaitLeafAt]
    exact ⟨st.seeds_updateLeaf_of_seed_eq _ _ rfl, rfl,
      ⟨by simp [LeafNode.dom, LeafNode.toFixedEncoded, updateLeaf],
        fun _ _ => by simp [LeafNode.query, LeafNode.toFixedEncoded, updateLeaf]⟩,
      rfl, fun _ _ _ _ => rfl, fun u hd => by simp [updateLeaf, hd trivial]⟩

theorem seeds_removeWaitAtNode (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L)) :
    (st.removeWaitAtNode L h2L hLL uL k).seeds = st.seeds :=
  (st.removeWaitAtNode_frame h2L hLL uL k).1

theorem sentCount_removeWaitAtNode (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L)) :
    (st.removeWaitAtNode L h2L hLL uL k).sentCount = st.sentCount :=
  (st.removeWaitAtNode_frame h2L hLL uL k).2.1

theorem nodeDom_removeWaitAtNode (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L))
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ)) :
    (st.removeWaitAtNode L h2L hLL uL k).nodeDom ℓ h1 hℓ u = st.nodeDom ℓ h1 hℓ u := by
  by_cases hs : ∃ h : ℓ = L, h ▸ u = uL
  · obtain ⟨rfl, rfl⟩ := hs
    exact (st.removeWaitAtNode_frame h2L hLL u k).2.2.1.1
  · exact (node_congr_of_untouched_ge_two uL (st.removeWaitAtNode_frame h2L hLL uL k).2.2.2
      h1 hℓ u (not_exists.mp hs)).1

theorem nodeQuery_removeWaitAtNode
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L))
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (k' : Fin (2 ^ P.idBits ℓ)) :
    (st.removeWaitAtNode L h2L hLL uL k).nodeQuery scheme ℓ h1 hℓ u k' =
      st.nodeQuery scheme ℓ h1 hℓ u k' := by
  by_cases hs : ∃ h : ℓ = L, h ▸ u = uL
  · obtain ⟨rfl, rfl⟩ := hs
    exact (st.removeWaitAtNode_frame h2L hLL u k).2.2.1.2 scheme k'
  · exact (node_congr_of_untouched_ge_two uL (st.removeWaitAtNode_frame h2L hLL uL k).2.2.2
      h1 hℓ u (not_exists.mp hs)).2.1 scheme k'

theorem nodeWait_removeWaitAtNode_same (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L)
    (hLL : L ≤ P.depth) (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L)) :
    (st.removeWaitAtNode L h2L hLL uL k).nodeWait L h2L hLL uL =
      (st.nodeWait L h2L hLL uL).remove k := by
  dsimp only [removeWaitAtNode]
  rcases lt_or_eq_of_le hLL with hLlt | rfl
  · simp [dite_eq_left hLlt, nodeWait_inner _ h2L hLlt hLL]
  · simp [removeWaitLeafAt, updateLeaf]

theorem nodeWait_removeWaitAtNode_other (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L)
    (hLL : L ≤ P.depth) (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L))
    {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hdiff : ∀ h_eq : ℓ = L, h_eq ▸ u ≠ uL) :
    (st.removeWaitAtNode L h2L hLL uL k).nodeWait ℓ h2 hℓ u = st.nodeWait ℓ h2 hℓ u :=
  (node_congr_of_untouched_ge_two uL (st.removeWaitAtNode_frame h2L hLL uL k).2.2.2
    (by omega) hℓ u hdiff).2.2 h2

private def replaceInnerAt (st : P.TreeState) (L : ℕ) (h2 : 2 ≤ L) (hlt : L < P.depth)
    (u : Fin (P.numNodes L))
    (wait' : WaitingList (P.idBits L) (P.idBits (L - 1)) (P.waitCap L))
    (k_old k_new : Fin (2 ^ P.idBits L)) (qv_new : Fin (P.quotUniv L) × Fin P.valBound) :
    P.TreeState :=
  let nd := st.inner L h2 hlt u
  if h : k_old ∈ nd.table.tableMeta.dom ∧ k_new ∉ nd.table.tableMeta.dom.erase k_old then
    st.updateInner L h2 hlt u
      { nd with wait := wait', table := nd.table.replace k_old k_new qv_new h.1 h.2 }
  else st

private def replaceLeafAt
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u : Fin (P.numNodes P.depth))
    (wait' : WaitingList (P.idBits P.depth) (P.idBits (P.depth - 1)) (P.waitCap P.depth))
    (k_old k_new : Fin (2 ^ P.idBits P.depth))
    (qv_new : Fin (P.quotUniv P.depth) × Fin P.valBound) : P.TreeState :=
  let ln := st.leaves u
  if h : k_old ∈ ln.dom ∧ k_new ∉ ln.dom.erase k_old then
    st.updateLeaf u (ln.replace scheme wait' k_old k_new qv_new h.1 h.2)
  else st

/-- Replace `k_old` with `(k_new, qv_new)` and update waiting list to `wait'` at `(L, uL)`
(`2 ≤ L ≤ depth`, `Algorithm 3` Branch 2). -/
def replaceAtNode (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (L : ℕ) (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L))
    (wait' : WaitingList (P.idBits L) (P.idBits (L - 1)) (P.waitCap L))
    (k_old k_new : Fin (2 ^ P.idBits L))
    (qv_new : Fin (P.quotUniv L) × Fin P.valBound) : P.TreeState :=
  if hlt : L < P.depth then
    replaceInnerAt st L h2L hlt uL wait' k_old k_new qv_new
  else
    have hd : L = P.depth := by omega
    Eq.ndrec
      (motive := fun m => Fin (P.numNodes m) →
        WaitingList (P.idBits m) (P.idBits (m - 1)) (P.waitCap m) →
        Fin (2 ^ P.idBits m) → Fin (2 ^ P.idBits m) →
        Fin (P.quotUniv m) × Fin P.valBound → P.TreeState)
      (replaceLeafAt scheme st) hd.symm uL wait' k_old k_new qv_new

private theorem replaceAtNode_frame
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L))
    (wait' : WaitingList (P.idBits L) (P.idBits (L - 1)) (P.waitCap L))
    (k_old k_new : Fin (2 ^ P.idBits L))
    (qv_new : Fin (P.quotUniv L) × Fin P.valBound) :
    let st' := st.replaceAtNode scheme L h2L hLL uL wait' k_old k_new qv_new
    st'.seeds = st.seeds ∧ st'.sentCount = st.sentCount ∧
      (st'.roots = st.roots ∧
        (∀ {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ)),
          (∀ h_eq : ℓ = L, h_eq ▸ u ≠ uL) → st'.inner ℓ h2 hlt u = st.inner ℓ h2 hlt u) ∧
        (∀ (u : Fin (P.numNodes P.depth)), (∀ h_eq : P.depth = L, h_eq ▸ u ≠ uL) →
          st'.leaves u = st.leaves u)) := by
  dsimp only [replaceAtNode]
  rcases lt_or_eq_of_le hLL with hLlt | rfl
  · simp only [hLlt, ↓reduceDIte, replaceInnerAt]
    split_ifs
    · exact ⟨st.seeds_updateInner_of_seed_eq h2L hLlt _ _ rfl, rfl, rfl,
        fun h2 hlt u hd => st.inner_updateInner_of_ne h2L hLlt uL _ h2 hlt u hd, fun _ _ => rfl⟩
    · exact ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩
  · simp only [lt_irrefl, ↓reduceDIte, replaceLeafAt]
    split_ifs
    · exact ⟨st.seeds_updateLeaf_of_seed_eq _ _ rfl, rfl, rfl, fun _ _ _ _ => rfl,
        fun u hd => by simp [updateLeaf, hd trivial]⟩
    · exact ⟨rfl, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem seeds_replaceAtNode
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L))
    (wait' : WaitingList (P.idBits L) (P.idBits (L - 1)) (P.waitCap L))
    (k_old k_new : Fin (2 ^ P.idBits L))
    (qv_new : Fin (P.quotUniv L) × Fin P.valBound) :
    (st.replaceAtNode scheme L h2L hLL uL wait' k_old k_new qv_new).seeds = st.seeds :=
  (st.replaceAtNode_frame scheme h2L hLL uL wait' k_old k_new qv_new).1

theorem sentCount_replaceAtNode
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L))
    (wait' : WaitingList (P.idBits L) (P.idBits (L - 1)) (P.waitCap L))
    (k_old k_new : Fin (2 ^ P.idBits L))
    (qv_new : Fin (P.quotUniv L) × Fin P.valBound) :
    (st.replaceAtNode scheme L h2L hLL uL wait' k_old k_new qv_new).sentCount = st.sentCount :=
  (st.replaceAtNode_frame scheme h2L hLL uL wait' k_old k_new qv_new).2.1

theorem nodeDom_replaceAtNode_same
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h1L : 1 ≤ L) (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L))
    (wait' : WaitingList (P.idBits L) (P.idBits (L - 1)) (P.waitCap L))
    (k_old k_new : Fin (2 ^ P.idBits L))
    (qv_new : Fin (P.quotUniv L) × Fin P.valBound)
    (hold : k_old ∈ st.nodeDom L h1L hLL uL)
    (hnew : k_new ∉ (st.nodeDom L h1L hLL uL).erase k_old) :
    (st.replaceAtNode scheme L h2L hLL uL wait' k_old k_new qv_new).nodeDom L h1L hLL uL =
      Insert.insert k_new ((st.nodeDom L h1L hLL uL).erase k_old) := by
  dsimp only [replaceAtNode, replaceInnerAt]
  rcases lt_or_eq_of_le hLL with hLlt | rfl
  · rw [nodeDom_inner st h1L h2L hLlt hLL] at hold hnew ⊢
    simp [hLlt, hold, hnew, nodeDom_inner _ h1L h2L hLlt hLL]
  · rw [nodeDom_depth] at hold hnew
    simp [replaceLeafAt, hold, hnew, updateLeaf]

theorem nodeDom_replaceAtNode_other
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L))
    (wait' : WaitingList (P.idBits L) (P.idBits (L - 1)) (P.waitCap L))
    (k_old k_new : Fin (2 ^ P.idBits L))
    (qv_new : Fin (P.quotUniv L) × Fin P.valBound)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hdiff : ∀ h_eq : ℓ = L, h_eq ▸ u ≠ uL) :
    (st.replaceAtNode scheme L h2L hLL uL wait' k_old k_new qv_new).nodeDom ℓ h1 hℓ u =
      st.nodeDom ℓ h1 hℓ u :=
  (node_congr_of_untouched_ge_two uL
    (st.replaceAtNode_frame scheme h2L hLL uL wait' k_old k_new qv_new).2.2 h1 hℓ u hdiff).1

theorem nodeQuery_replaceAtNode_same
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h1L : 1 ≤ L) (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L))
    (wait' : WaitingList (P.idBits L) (P.idBits (L - 1)) (P.waitCap L))
    (k_old k_new k' : Fin (2 ^ P.idBits L))
    (qv_new : Fin (P.quotUniv L) × Fin P.valBound)
    (hold : k_old ∈ st.nodeDom L h1L hLL uL)
    (hnew : k_new ∉ (st.nodeDom L h1L hLL uL).erase k_old) :
    (st.replaceAtNode scheme L h2L hLL uL wait' k_old k_new qv_new).nodeQuery scheme L h1L hLL uL
      k' = Function.update
        (Function.update (st.nodeQuery scheme L h1L hLL uL) k_old none) k_new (some qv_new) k' := by
  dsimp only [replaceAtNode, replaceInnerAt]
  rcases lt_or_eq_of_le hLL with hLlt | rfl
  · rw [nodeDom_inner st h1L h2L hLlt hLL] at hold hnew
    simp [hLlt, hold, hnew, nodeQuery_inner _ _ h1L h2L hLlt hLL,
      funext (nodeQuery_inner scheme st h1L h2L hLlt hLL uL)]
  · rw [nodeDom_depth] at hold hnew
    simp [replaceLeafAt, hold, hnew, updateLeaf,
      funext (nodeQuery_depth scheme st h1L hLL uL)]

theorem nodeQuery_replaceAtNode_other
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L))
    (wait' : WaitingList (P.idBits L) (P.idBits (L - 1)) (P.waitCap L))
    (k_old k_new : Fin (2 ^ P.idBits L))
    (qv_new : Fin (P.quotUniv L) × Fin P.valBound)
    {ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (k' : Fin (2 ^ P.idBits ℓ)) (hdiff : ∀ h_eq : ℓ = L, h_eq ▸ u ≠ uL) :
    (st.replaceAtNode scheme L h2L hLL uL wait' k_old k_new qv_new).nodeQuery scheme ℓ h1 hℓ u k' =
      st.nodeQuery scheme ℓ h1 hℓ u k' :=
  (node_congr_of_untouched_ge_two uL
    (st.replaceAtNode_frame scheme h2L hLL uL wait' k_old k_new qv_new).2.2 h1 hℓ u hdiff).2.1
    scheme k'

theorem nodeWait_replaceAtNode_same
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h1L : 1 ≤ L) (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L))
    (wait' : WaitingList (P.idBits L) (P.idBits (L - 1)) (P.waitCap L))
    (k_old k_new : Fin (2 ^ P.idBits L))
    (qv_new : Fin (P.quotUniv L) × Fin P.valBound)
    (hold : k_old ∈ st.nodeDom L h1L hLL uL)
    (hnew : k_new ∉ (st.nodeDom L h1L hLL uL).erase k_old) :
    (st.replaceAtNode scheme L h2L hLL uL wait' k_old k_new qv_new).nodeWait L h2L hLL uL =
      wait' := by
  dsimp only [replaceAtNode, replaceInnerAt]
  rcases lt_or_eq_of_le hLL with hLlt | rfl
  · rw [nodeDom_inner st h1L h2L hLlt hLL] at hold hnew
    simp [hLlt, hold, hnew]
  · rw [nodeDom_depth] at hold hnew
    simp [replaceLeafAt, hold, hnew, updateLeaf, LeafNode.replace, LeafNode.ofFixedEncoded]

theorem nodeWait_replaceAtNode_other
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L))
    (wait' : WaitingList (P.idBits L) (P.idBits (L - 1)) (P.waitCap L))
    (k_old k_new : Fin (2 ^ P.idBits L))
    (qv_new : Fin (P.quotUniv L) × Fin P.valBound)
    {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hℓ : ℓ ≤ P.depth) (u : Fin (P.numNodes ℓ))
    (hdiff : ∀ h_eq : ℓ = L, h_eq ▸ u ≠ uL) :
    (st.replaceAtNode scheme L h2L hLL uL wait' k_old k_new qv_new).nodeWait ℓ h2 hℓ u =
      st.nodeWait ℓ h2 hℓ u :=
  (node_congr_of_untouched_ge_two uL
    (st.replaceAtNode_frame scheme h2L hLL uL wait' k_old k_new qv_new).2.2 (by omega) hℓ u
    hdiff).2.2 h2

/-- `removeWaitAtNode` leaves all root nodes and all inner/leaf nodes other than `(L, uL)`
untouched. -/
theorem untouched_removeWaitAtNode (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L)
    (hLL : L ≤ P.depth) (uL : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L)) :
    (st.removeWaitAtNode L h2L hLL uL k).roots = st.roots ∧
    (∀ {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ)),
      (∀ h_eq : ℓ = L, h_eq ▸ u ≠ uL) →
        (st.removeWaitAtNode L h2L hLL uL k).inner ℓ h2 hlt u = st.inner ℓ h2 hlt u) ∧
    (∀ (u : Fin (P.numNodes P.depth)), (∀ h_eq : P.depth = L, h_eq ▸ u ≠ uL) →
      (st.removeWaitAtNode L h2L hLL uL k).leaves u = st.leaves u) :=
  (st.removeWaitAtNode_frame h2L hLL uL k).2.2.2

/-- `replaceAtNode` leaves all root nodes and all inner/leaf nodes other than `(L, uL)`
untouched. -/
theorem untouched_replaceAtNode
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h2L : 2 ≤ L) (hLL : L ≤ P.depth)
    (uL : Fin (P.numNodes L))
    (wait' : WaitingList (P.idBits L) (P.idBits (L - 1)) (P.waitCap L))
    (k_old k_new : Fin (2 ^ P.idBits L))
    (qv_new : Fin (P.quotUniv L) × Fin P.valBound) :
    (st.replaceAtNode scheme L h2L hLL uL wait' k_old k_new qv_new).roots = st.roots ∧
    (∀ {ℓ : ℕ} (h2 : 2 ≤ ℓ) (hlt : ℓ < P.depth) (u : Fin (P.numNodes ℓ)),
      (∀ h_eq : ℓ = L, h_eq ▸ u ≠ uL) →
        (st.replaceAtNode scheme L h2L hLL uL wait' k_old k_new qv_new).inner ℓ h2 hlt u =
          st.inner ℓ h2 hlt u) ∧
    (∀ (u : Fin (P.numNodes P.depth)), (∀ h_eq : P.depth = L, h_eq ▸ u ≠ uL) →
      (st.replaceAtNode scheme L h2L hLL uL wait' k_old k_new qv_new).leaves u = st.leaves u) :=
  (st.replaceAtNode_frame scheme h2L hLL uL wait' k_old k_new qv_new).2.2

/-- At an inner level `2 ≤ L < P.depth`, `removeWaitAtNode` updates only the waiting list of
`st.inner L h2 hlt u`. -/
theorem removeWaitAtNode_inner (st : P.TreeState) {L : ℕ} (h2 : 2 ≤ L) (hlt : L < P.depth)
    (u : Fin (P.numNodes L)) (k : Fin (2 ^ P.idBits L)) :
    st.removeWaitAtNode L h2 hlt.le u k =
      st.updateInner L h2 hlt u
        { st.inner L h2 hlt u with wait := (st.inner L h2 hlt u).wait.remove k } := by
  dsimp only [removeWaitAtNode]
  rw [dite_eq_left hlt]

/-- At the leaf level `P.depth`, `removeWaitAtNode` updates only the waiting list of
`st.leaves u`. -/
theorem removeWaitAtNode_depth (st : P.TreeState) (u : Fin (P.numNodes P.depth))
    (k : Fin (2 ^ P.idBits P.depth)) :
    st.removeWaitAtNode P.depth P.two_le_depth le_rfl u k =
      st.updateLeaf u
        { st.leaves u with
          leafMeta :=
            { (st.leaves u).leafMeta with wait := (st.leaves u).leafMeta.wait.remove k } } := by
  simp only [removeWaitAtNode, lt_irrefl, ↓reduceDIte, removeWaitLeafAt]

/-- At an inner level `2 ≤ L < P.depth`, `replaceAtNode` on a present `k_old` and fresh `k_new`
reduces to `updateInner` with `wait'` and `StorageTable.replace`. -/
theorem replaceAtNode_inner_of_mem
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) {L : ℕ} (h2 : 2 ≤ L) (hlt : L < P.depth)
    (u : Fin (P.numNodes L))
    (wait' : WaitingList (P.idBits L) (P.idBits (L - 1)) (P.waitCap L))
    (k_old k_new : Fin (2 ^ P.idBits L))
    (qv_new : Fin (P.quotUniv L) × Fin P.valBound)
    (hold : k_old ∈ (st.inner L h2 hlt u).table.tableMeta.dom)
    (hnew : k_new ∉ (st.inner L h2 hlt u).table.tableMeta.dom.erase k_old) :
    st.replaceAtNode scheme L h2 hlt.le u wait' k_old k_new qv_new =
      st.updateInner L h2 hlt u
        { st.inner L h2 hlt u with
          wait := wait'
          table := (st.inner L h2 hlt u).table.replace k_old k_new qv_new hold hnew } := by
  dsimp only [replaceAtNode]
  rw [dite_eq_left hlt]
  dsimp only [replaceInnerAt]
  rw [dite_eq_left ⟨hold, hnew⟩]

/-- At the leaf level `P.depth`, `replaceAtNode` on a present `k_old` and fresh `k_new` reduces to
`updateLeaf` with `LeafNode.replace`. -/
theorem replaceAtNode_depth_of_mem
    (scheme : DynamicMatching.Scheme (2 ^ P.idBits P.depth) (P.nLow P.depth))
    (st : P.TreeState) (u : Fin (P.numNodes P.depth))
    (wait' : WaitingList (P.idBits P.depth) (P.idBits (P.depth - 1)) (P.waitCap P.depth))
    (k_old k_new : Fin (2 ^ P.idBits P.depth))
    (qv_new : Fin (P.quotUniv P.depth) × Fin P.valBound)
    (hold : k_old ∈ (st.leaves u).dom)
    (hnew : k_new ∉ (st.leaves u).dom.erase k_old) :
    st.replaceAtNode scheme P.depth P.two_le_depth le_rfl u wait' k_old k_new qv_new =
      st.updateLeaf u ((st.leaves u).replace scheme wait' k_old k_new qv_new hold hnew) := by
  dsimp only [replaceAtNode]
  rw [dite_eq_right (lt_irrefl P.depth)]
  dsimp only [replaceLeafAt]
  rw [dite_eq_left ⟨hold, hnew⟩]

end TreeSchedule.TreeState

end Cslib.DataStructure.Dictionary.SubconstantRedundancy
