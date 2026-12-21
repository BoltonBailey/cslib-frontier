/-
Copyright (c) 2026 Jesse Alama, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.WordRAM.Heap
public import CslibFrontier.DataStructure.BTree.WordRAM.Loops
import CslibFrontier.DataStructure.BTree.WordRAM.LeafInsert
import CslibFrontier.DataStructure.BTree.WordRAM.SplitChild
import CslibFrontier.Computability.WordRAM.Notation
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Frame
import CslibFrontier.Tactic.NatFarkas

/-!
# Proactive Top-Down Non-Full Insertion Loop (`insertLoop`)

Internal Word-RAM downward-pass loop used privately by `Insert` (never re-exported publicly by
`CslibFrontier.DataStructure.BTree.WordRAM`): starting from any non-full node `u` (`numKeys u ≤
2 * t - 2`), scans `u`, overwrites in place if `k` is already in `u`, shift-inserts if `u` is a
leaf, or proactively splits a full child `c` via `splitChildCode` before descending (`insertLoop`,
`insertLoop_spec`).
-/

public section

namespace Cslib.DataStructure.BTree.WordRAM

open Cslib.WordRAM Cslib.DataStructure
open Reg

private def insertDescendAfterSplit : Code .standard 20 := ram[
  rTmp1 ← rCur * rStride;
  rTmp1 ← rBase + rTmp1;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rOne;
  rTmp1 ← rTmp1 + rSlot;
  rTmp2 ← *rTmp1;
  if rTmp2 = rKey then [
    ⟪overwriteValCode⟫
  ] else [
    if rKey < rTmp2 then [
      rCur ← rChild
    ] else [
      rCur ← rCnt - rOne
    ]
  ] ]

private def insertDescendOrLeaf : Code .standard 20 := ram[
  rTmp1 ← rSrc - rOne;
  rTmp1 ← rTmp1 - rOne;
  rTmp2 ← *rTmp1;
  if rTmp2 = rZero then [
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rDeg;
    rTmp1 ← rTmp1 + rSlot;
    rChild ← *rTmp1;
    rTmp1 ← rChild * rStride;
    rTmp1 ← rBase + rTmp1;
    rTmp1 ← rTmp1 + rOne;
    rTmp1 ← rTmp1 + rOne;
    rTmp1 ← rTmp1 + rOne;
    rTmp2 ← *rTmp1;
    rTmp1 ← rDeg + rDeg;
    rTmp1 ← rTmp1 - rOne;
    if rTmp2 = rTmp1 then [
      ⟪splitChildCode⟫;
      ⟪insertDescendAfterSplit⟫
    ] else [
      rCur ← rChild
    ]
  ] else [
    ⟪leafInsertCode⟫
  ] ]

private def insertBranch : Code .standard 20 := ram[
  if rSlot < rNumK then [
    rTmp1 ← rSrc + rSlot;
    rTmp2 ← *rTmp1;
    if rTmp2 = rKey then [
      ⟪overwriteValCode⟫
    ] else [
      ⟪insertDescendOrLeaf⟫
    ]
  ] else [
    ⟪insertDescendOrLeaf⟫
  ] ]

private def insertStep : Code .standard 20 := ram[
  ⟪loadAndScan⟫;
  ⟪insertBranch⟫ ]

/-- Downward proactive-split insertion loop over non-full nodes (`while rZero < rActive`). -/
def insertLoop : Code .standard 20 := ram[
  while rZero < rActive do [⟪insertStep⟫] ]

private theorem insertDescendAfterSplit_spec {w base capNodes t u slot c cnt₁ k v : ℕ}
    {x : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hslot : slot < 2 * t - 1)
    (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (ho : x.regs rOne = 1) (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t) (hcur : x.regs rCur = u)
    (hslot_reg : x.regs rSlot = slot) (hchild : x.regs rChild = c) (hcnt : x.regs rCnt = cnt₁)
    (hkey : x.regs rKey = k) (hval : x.regs rVal = v) :
    ∃ y, ExecWithin w insertDescendAfterSplit x y 20 ∧
      y.Bounded w ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint x.mem y.mem ∧
      y.regs rZero = x.regs rZero ∧ y.regs rOne = 1 ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧ y.regs rStride = 6 * t ∧
      y.regs rKey = k ∧ y.regs rVal = v ∧ y.regs rCnt = cnt₁ ∧
      (if keyAt base t x.mem u slot = k then
        y.mem = memOverwriteVal base t u slot v x.mem ∧ y.regs rActive = 0
      else if k < keyAt base t x.mem u slot then
        y.mem = x.mem ∧ y.regs rCur = c ∧ y.regs rActive = x.regs rActive
      else
        y.mem = x.mem ∧ y.regs rCur = cnt₁ - 1 ∧ y.regs rActive = x.regs rActive) := by
  have hau_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  have hb_lo := base_lt_nodeAddr base t u 0
  have hfcnt : Fits w cnt₁ := hcnt ▸ hbdd.1 rCnt
  have hna_u := nodeAddr_eq_add base t u
  apply WP.exists_execWithin
  refine WP.bounded hbdd ?_
  wram_exec * (disch := nat_farkas_disch) [insertDescendAfterSplit, overwriteValCode, hna_u,
    id (by nat_farkas : nodeAddr base t u + t + t + 1 = nodeAddr base t u + (2 * t + 1))]
  all_goals refine fun hb => ⟨by nat_farkas, hb, ?_⟩
  all_goals wram_simp (disch := nat_farkas_disch)
    [ho, hbase, hdeg, hstride, hkey, hval, hcnt, Data.set_mem, Data.write_mem, keyAt]
  · exact ⟨Modifies.write_of_owns ⟨by nat_farkas, by nat_farkas⟩ v,
      by simp only [hc, ↓reduceIte, memOverwriteVal]⟩
  all_goals exact ⟨Modifies.refl _ _, by simp only [*, ↓reduceIte]⟩

/-- `insertDescendOrLeaf` at internal node `u` whose child `c` at `slot` is full: splits `c` into
fresh node `cnt`, then overwrites the median if it is `k` or moves `rCur` to the half holding `k`;
otherwise moves `rCur` to `c`. The registers of `z` are those of `x₂` except `rTmp1` and
`rTmp2`. -/
private theorem insertDescendOrLeaf_int_spec
    {w base capNodes t u m slot c cnt k v : ℕ} {mem₀ : ℕ → ℕ} {x₂ z : Data 20}
    (ht : 2 ≤ t) (hu_lt_cnt : u < cnt) (hc_lt_cnt : c < cnt) (huc : u ≠ c)
    (hcap_cnt1 : cnt + 1 ≤ capNodes) (hnonfull : m ≤ 2 * t - 2) (hslot_le : slot ≤ m)
    (hlf0 : leafFlag base t mem₀ u = 0) (hcid : childAt base t mem₀ u slot = c)
    (hfit : Fits w (base + arenaWords t capNodes))
    (hbz : z.Bounded w) (hmz : z.mem = mem₀)
    (hreg : ∀ reg : Fin 20, reg ≠ rTmp1 → reg ≠ rTmp2 → z.regs reg = x₂.regs reg)
    (hzz : x₂.regs rZero = 0) (hoz : x₂.regs rOne = 1)
    (hbaz : x₂.regs rBase = base) (hdz : x₂.regs rDeg = t) (hstz : x₂.regs rStride = 6 * t)
    (hkz : x₂.regs rKey = k) (hvz : x₂.regs rVal = v)
    (hcurz : x₂.regs rCur = u) (hcntz : x₂.regs rCnt = cnt)
    (hnkz : x₂.regs rNumK = m) (hslz : x₂.regs rSlot = slot)
    (hsrcz : x₂.regs rSrc = nodeAddr base t u + 2) (hactz : x₂.regs rActive = 1) :
    ∃ x₃, ExecWithin w insertDescendOrLeaf z x₃ (75 * t + 155) ∧
      x₃.Bounded w ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint mem₀ x₃.mem ∧
      x₃.regs rZero = 0 ∧ x₃.regs rOne = 1 ∧
      x₃.regs rBase = base ∧ x₃.regs rDeg = t ∧ x₃.regs rStride = 6 * t ∧
      x₃.regs rKey = k ∧ x₃.regs rVal = v ∧
      (if numKeys base t mem₀ c = 2 * t - 1 then
        let mem₁ := memSplitChild base t u m slot c cnt mem₀
        x₃.regs rCnt = cnt + 1 ∧
        (if keyAt base t mem₁ u slot = k then
          x₃.mem = memOverwriteVal base t u slot v mem₁ ∧ x₃.regs rActive = 0
        else if k < keyAt base t mem₁ u slot then
          x₃.mem = mem₁ ∧ x₃.regs rCur = c ∧ x₃.regs rActive = 1
        else
          x₃.mem = mem₁ ∧ x₃.regs rCur = cnt ∧ x₃.regs rActive = 1)
      else
        x₃.mem = mem₀ ∧ x₃.regs rCur = c ∧ x₃.regs rCnt = cnt ∧ x₃.regs rActive = 1) := by
  have ⟨hu_cap, hc_cap⟩ : u < capNodes ∧ c < capNodes := ⟨by nat_farkas, by nat_farkas⟩
  have hau_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  have hac_le := nodeAddr_add_le_arena (base := base) hc_cap (o := 6 * t) le_rfl
  have hna_c := nodeAddr_eq_add base t c
  set au := nodeAddr base t u
  have hlfz : z.mem au = 0 := hmz ▸ hlf0
  have hcidz : z.mem (au + 4 * t + slot) = c := hmz ▸ hcid
  have hnkc : z.mem (nodeAddr base t c + 1) = numKeys base t mem₀ c := hmz ▸ rfl
  apply WP.exists_execWithin
  refine WP.bounded hbz ?_
  wram_exec * (disch := nat_farkas_disch) [insertDescendOrLeaf, hreg, hzz, hoz, hbaz, hdz, hstz,
    hslz, hsrcz, hna_c, id (by nat_farkas : au + 2 - 1 - 1 = au),
    id (by nat_farkas : au + t + t + t + t = au + 4 * t),
    id (by nat_farkas : t + t - 1 = 2 * t - 1)]
  · wram_call (splitChildCode_spec (capNodes := capNodes) (c := c) ht hu_lt_cnt hc_lt_cnt huc
      hcap_cnt1 hnonfull hslot_le) [hreg] with z₂ ⟨hbz₂, hmem₂, hmod₂, hz₂, ho₂, hb₂, hd₂, hst₂,
        hk₂, hv₂, hact₂, hcur₂, hsl₂, hch₂, -, hcnt₂⟩
    case hbdd => have := hcidz ▸ hbz.2 _; have := hnkc ▸ hbz.2 _; wram_bounded <;> nat_farkas
    simp only [Data.set_mem, hmz] at hmem₂ hmod₂
    wram_simp (disch := nat_farkas_disch) [hreg, hkz, hvz, hactz] at hk₂ hv₂ hact₂
    have hslot_lt : slot < 2 * t - 1 := by nat_farkas
    wram_call (insertDescendAfterSplit_spec (capNodes := capNodes) ht hu_cap hslot_lt
      hbz₂ hfit ho₂ hb₂ hd₂ hst₂ hcur₂ hsl₂ hch₂ hcnt₂ hk₂ hv₂)
      with x₃ ⟨hbx₃, hmod₃, hz₃, ho₃, hb₃, hd₃, hst₃, hk₃, hv₃, hcnt₃, hbr⟩
    rw [hmem₂, hact₂, Nat.add_sub_cancel] at hbr
    simp only [hc, ↓reduceIte]
    exact fun _ => ⟨by nat_farkas, hbx₃, by simpa only [Finset.union_self] using hmod₂.trans hmod₃,
      hz₃.trans hz₂, ho₃, hb₃, hd₃, hst₃, hk₃, hv₃, hcnt₃, hbr⟩
  · intro hb
    wram_simp (disch := nat_farkas_disch)
      [hreg, hzz, hoz, hbaz, hdz, hstz, hkz, hvz, hcntz, hactz, hc]
    exact ⟨hb, hmz ▸ Modifies.refl _ _, hmz⟩

/-- `insertDescendOrLeaf` at leaf `u`: shift-inserts `(k, v)` at `slot` and stops the loop. -/
private theorem insertDescendOrLeaf_leaf_spec
    {w base capNodes t u m slot k v : ℕ} {mem₀ : ℕ → ℕ} {x₂ z : Data 20}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hnonfull : m ≤ 2 * t - 2) (hslot_le : slot ≤ m)
    (hlf1 : leafFlag base t mem₀ u = 1) (hfit : Fits w (base + arenaWords t capNodes))
    (hbz : z.Bounded w) (hmz : z.mem = mem₀)
    (hreg : ∀ reg : Fin 20, reg ≠ rTmp1 → reg ≠ rTmp2 → z.regs reg = x₂.regs reg)
    (hzz : x₂.regs rZero = 0) (hoz : x₂.regs rOne = 1)
    (hbaz : x₂.regs rBase = base) (hdz : x₂.regs rDeg = t)
    (hkz : x₂.regs rKey = k) (hvz : x₂.regs rVal = v)
    (hnkz : x₂.regs rNumK = m) (hslz : x₂.regs rSlot = slot)
    (hsrcz : x₂.regs rSrc = nodeAddr base t u + 2) :
    ∃ y, ExecWithin w insertDescendOrLeaf z y (36 * t + 28) ∧
      y.mem = memInsertLeaf base t u m slot k v mem₀ ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint mem₀ y.mem ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧ y.regs rZero = 0 ∧ y.regs rActive = 0 := by
  have hau_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  have hsub2 : nodeAddr base t u + 2 - 1 - 1 = nodeAddr base t u := by nat_farkas
  have hlfz : z.mem (nodeAddr base t u) = 1 := hmz ▸ hlf1
  wram_exec * (disch := nat_farkas_disch) [insertDescendOrLeaf, hreg, hzz, hoz, hsrcz, hsub2]
  wram_call (leafInsertCode_spec (capNodes := capNodes) ht hu_cap hnonfull hslot_le) [hreg]
    with y ⟨-, hym, hmod, hby, hdy, hzy, hacty⟩
  case hbdd => wram_bounded <;> nat_farkas
  simp only [Data.set_mem, hmz] at hym hmod
  wram_simp (disch := nat_farkas_disch) [hreg, hzz] at hzy
  exact ⟨by nat_farkas, hym, hmod, hby, hdy, hzy, hacty⟩

/-- Shared non-hit `insertBranch` wrapper: whether `slot < m` (with `keyAt u slot ≠ k`) or
`slot = m`, `insertBranch` dispatches to `insertDescendOrLeaf` in `T + 7` steps, clobbering at most
`rTmp1` and `rTmp2` beforehand. -/
private theorem insertBranch_of_not_hit {w base capNodes t u m slot k T : ℕ} {mem₀ : ℕ → ℕ}
    {x₂ : Data 20} {P : Data 20 → Prop}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hm_le : m ≤ 2 * t - 2) (_ : slot ≤ m)
    (hfit : Fits w (base + arenaWords t capNodes))
    (hb₂ : x₂.Bounded w) (hmem₂ : x₂.mem = mem₀)
    (hk₂ : x₂.regs rKey = k) (hnk₂ : x₂.regs rNumK = m)
    (hslot₂ : x₂.regs rSlot = slot) (hsrc₂ : x₂.regs rSrc = nodeAddr base t u + 2)
    (hhit : ¬(slot < m ∧ keyAt base t mem₀ u slot = k))
    (hbody : ∀ z : Data 20, z.Bounded w → z.mem = mem₀ →
      (∀ reg : Fin 20, reg ≠ rTmp1 → reg ≠ rTmp2 → z.regs reg = x₂.regs reg) →
      ∃ y, ExecWithin w insertDescendOrLeaf z y T ∧ P y) :
    ∃ y, ExecWithin w insertBranch x₂ y (T + 7) ∧ P y := by
  have hau_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  have hks : x₂.mem (nodeAddr base t u + 2 + slot) = keyAt base t mem₀ u slot := congrFun hmem₂ _
  have := hks ▸ hb₂.2 _
  have : Fits w (nodeAddr base t u + 2 + slot) := by nat_farkas
  wram_exec * (disch := nat_farkas_disch) [insertBranch, hks]
  all_goals
    wram_call (hbody _ (by wram_bounded) hmem₂
        (fun _ _ _ => by wram_simp (disch := nat_farkas_disch)))
      with y hP
    exact ⟨by nat_farkas, hP⟩

/-- The memory effect of inserting `(k, v)` below node `u` of height `l`, allocating the nodes
`cnt, …, cnt' - 1`: everything `insertLoop_spec` states about the memory, except the bound on
`cnt'`. -/
private def InsertEffect (l base t capNodes u cnt k v : ℕ)
    (mem mem' : ℕ → ℕ) (cnt' : ℕ) : Prop :=
  cnt ≤ cnt' ∧ mem' base = mem base ∧ mem' (base + 1) = cnt' ∧
    Modifies (Block.mk base (arenaWords t capNodes)).footprint mem mem' ∧
    (∀ w_id, w_id ∉ readNodeSet l base t mem u ∪ Finset.Ico cnt cnt' →
      ∀ o < nodeStride t, mem' (nodeAddr base t w_id + o) = mem (nodeAddr base t w_id + o)) ∧
    ValidNode l base t mem' u ∧ SortedNode l base t mem' u ∧
    numKeys base t mem u ≤ numKeys base t mem' u ∧
    readNodeSet l base t mem' u ⊆ readNodeSet l base t mem u ∪ Finset.Ico cnt cnt' ∧
    (readTree l base t mem' u).toList =
      Cslib.SortedAssoc.insert k v (readTree l base t mem u).toList

/-- An insertion that rewrites node `u` in place and allocates nothing. -/
private theorem InsertEffect.of_node {l base t capNodes u cnt k v : ℕ} {mem mem' : ℕ → ℕ}
    (hu_cap : u < capNodes) (hcnt : mem (base + 1) = cnt)
    (hout : ∀ a, a < nodeAddr base t u ∨ nodeAddr base t u + nodeStride t ≤ a → mem' a = mem a)
    (hv : ValidNode l base t mem' u) (hs : SortedNode l base t mem' u)
    (hnk : numKeys base t mem u ≤ numKeys base t mem' u)
    (hsub : readNodeSet l base t mem' u ⊆ readNodeSet l base t mem u)
    (htr : (readTree l base t mem' u).toList =
      Cslib.SortedAssoc.insert k v (readTree l base t mem u).toList) :
    InsertEffect l base t capNodes u cnt k v mem mem' cnt := by
  have hau_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
  have hb_lo := base_lt_nodeAddr base t u 0
  have hst : nodeStride t = 6 * t := rfl
  exact ⟨le_rfl, hout _ (Or.inl (by nat_farkas)), (hout _ (Or.inl (by nat_farkas))).trans hcnt,
    Modifies.block_iff.mpr fun a ha => hout a ((show a < base ∨ base + arenaWords t capNodes ≤ a
      from ha).imp (fun _ => by nat_farkas) fun _ => by nat_farkas),
    fun w_id hw o ho => hout _ ((nodeAddr_sep base t fun h : w_id = u => hw (Finset.mem_union_left _
      (h ▸ self_mem_readNodeSet l base t mem u))).imp (fun _ => by nat_farkas) fun _ => by
      nat_farkas),
    hv, hs, hnk, hsub.trans Finset.subset_union_left, htr⟩

/-- Overwriting the value of key `k` at `slot` of `u`. -/
private theorem InsertEffect.overwrite {l base t capNodes u cnt k v slot : ℕ} {mem : ℕ → ℕ}
    (ht : 2 ≤ t) (hu_cap : u < capNodes) (hv : ValidNode l base t mem u)
    (hs : SortedNode l base t mem u) (hslot : slot < numKeys base t mem u)
    (hk : keyAt base t mem u slot = k) (hcnt : mem (base + 1) = cnt) :
    InsertEffect l base t capNodes u cnt k v mem (memOverwriteVal base t u slot v mem) cnt := by
  obtain ⟨hv', hs', hset', htr'⟩ := memOverwriteVal_spec (v := v) ht hv hs hslot hk
  have hm := hv.numKeys_le
  have hst : nodeStride t = 6 * t := rfl
  have hout : ∀ a, a ≠ nodeAddr base t u + (2 * t + 1) + slot →
      memOverwriteVal base t u slot v mem a = mem a := fun _ h => Function.update_of_ne h _ _
  exact InsertEffect.of_node hu_cap hcnt
    (fun a ha => hout a (by rcases ha with _ | _ <;> nat_farkas))
    hv' hs' (hout _ (by nat_farkas)).ge hset'.subset htr'

/-- Descending into child `s` of `u`: an insertion into that child's subtree is one into `u`'s. -/
private theorem InsertEffect.descend {l base t capNodes u cnt k v s cnt' : ℕ}
    {mem mem' : ℕ → ℕ} (ht : 2 ≤ t)
    (hv : ValidNode (l + 1) base t mem u) (hs : SortedNode (l + 1) base t mem u)
    (hslot : s ≤ numKeys base t mem u) (hlt : ∀ i < s, keyAt base t mem u i < k)
    (hgt : ∀ i, s ≤ i → i < numKeys base t mem u → k < keyAt base t mem u i)
    (hrange : readNodeSet (l + 1) base t mem u ⊆ Finset.range cnt)
    (h : InsertEffect l base t capNodes (childAt base t mem u s) cnt k v mem mem' cnt') :
    InsertEffect (l + 1) base t capNodes u cnt k v mem mem' cnt' := by
  obtain ⟨hle, hb0, hb1, hmod, hfr, hvc, hsc, hnkc, hsubc, htrc⟩ := h
  have hs1 : s < numKeys base t mem u + 1 := Nat.lt_succ_of_le hslot
  obtain ⟨hv_u, hs_u, hnk_u, hsub_u, htr_u⟩ := childInsert_spec ht hv hs hslot hlt hgt hrange
    hfr hvc hsc ((hv.child_numKeys_ge hs1).trans hnkc) hsubc htrc
  exact ⟨hle, hb0, hb1, hmod, fun w_id hw => hfr w_id fun hin =>
      hw (Finset.union_subset_union (child_subset_readNodeSet l base t mem u s hs1) subset_rfl hin),
    hv_u, hs_u, hnk_u.ge, hsub_u, htr_u⟩

/-- Splitting the full child `slot` of `u` into fresh node `cnt` first: an insertion into `u` after
the split is one into `u` before it. -/
private theorem InsertEffect.split {l base t capNodes u cnt k v slot cnt' : ℕ} {mem mem' : ℕ → ℕ}
    (ht : 2 ≤ t) (hv : ValidNode (l + 1) base t mem u) (hs : SortedNode (l + 1) base t mem u)
    (hnonfull : numKeys base t mem u ≤ 2 * t - 2) (hslot : slot ≤ numKeys base t mem u)
    (hfull : numKeys base t mem (childAt base t mem u slot) = 2 * t - 1)
    (hrange : readNodeSet (l + 1) base t mem u ⊆ Finset.range cnt)
    (hmod : Modifies (Block.mk base (arenaWords t capNodes)).footprint mem mem')
    (h : InsertEffect (l + 1) base t capNodes u (cnt + 1) k v
      (memSplitChild base t u (numKeys base t mem u) slot (childAt base t mem u slot) cnt mem)
      mem' cnt') :
    InsertEffect (l + 1) base t capNodes u cnt k v mem mem' cnt' := by
  obtain ⟨hle, hb0, hb1, -, hfr, hv', hs', hnk', hsub', htr'⟩ := h
  have hcnt_fresh : cnt ∉ readNodeSet (l + 1) base t mem u := fun hin =>
    Nat.lt_irrefl cnt (Finset.mem_range.mp (hrange hin))
  obtain ⟨hm1_b1, hm1_b0, -, -, hnk_u1, -, -, -, -, -, -, hsub_u1, htr_u1⟩ :=
    memSplitChild_spec ht hv hs hnonfull hslot hfull hcnt_fresh
  set c := childAt base t mem u slot
  have hu_in := self_mem_readNodeSet (l + 1) base t mem u
  have hc_in : c ∈ readNodeSet (l + 1) base t mem u :=
    child_subset_readNodeSet l base t mem u slot (Nat.lt_succ_of_le hslot)
      (self_mem_readNodeSet l base t mem c)
  have hsub_mid :
      readNodeSet (l + 1) base t (memSplitChild base t u (numKeys base t mem u) slot c cnt mem) u ∪
        Finset.Ico (cnt + 1) cnt' ⊆ readNodeSet (l + 1) base t mem u ∪ Finset.Ico cnt cnt' := by
    intro w_id hw
    simp only [Finset.mem_union, Finset.mem_Ico] at hw ⊢
    rcases hw with hw | hw
    · exact (Finset.mem_insert.mp (hsub_u1 hw)).elim
        (fun he => Or.inr ⟨he.ge, by nat_farkas⟩) Or.inl
    · exact Or.inr ⟨by nat_farkas, hw.2⟩
  refine ⟨by nat_farkas, hb0.trans hm1_b0, hb1, hmod, fun w_id hw o ho => ?_,
    hv', hs', by nat_farkas, hsub'.trans hsub_mid, htr'.trans (by rw [htr_u1])⟩
  rw [hfr w_id (fun hin => hw (hsub_mid hin)) o ho]
  simp only [Finset.mem_union, Finset.mem_Ico, not_or] at hw
  have := base_lt_nodeAddr base t w_id o
  have hout {v} (h : w_id ≠ v) := (nodeAddr_sep base t h).imp
    (Nat.lt_of_lt_of_le (Nat.add_lt_add_left ho _)) (·.trans (Nat.le_add_right _ o))
  exact memSplitChild_outside ht hnonfull hslot mem _ (by nat_farkas)
    (hout fun he => hw.1 (he ▸ hu_in)) (hout fun he => hw.1 (he ▸ hc_in))
    (hout fun he => hw.2 ⟨he.ge, by nat_farkas⟩)

/-- One iteration of `insertLoop` (scan, then branch) followed by the rest of the loop. -/
private theorem insertLoop_iter {w t l m T : ℕ} {x x₂ y z : Data 20} (ht : 2 ≤ t)
    (hcond : (Cond.lt rZero rActive).Holds x) (hm : m ≤ 2 * t - 2)
    (h12 : ExecWithin w loadAndScan x x₂ (8 * m + 12)) (h3 : ExecWithin w insertBranch x₂ y T)
    (hT : T ≤ 75 * t + 162) (hrest : ExecWithin w insertLoop y z ((91 * t + 160) * l + 2)) :
    ExecWithin w insertLoop x z ((91 * t + 160) * (l + 1) + 2) :=
  ((h12.seq h3).loop_iter hcond hrest).mono (by rw [Nat.mul_succ]; nat_farkas)

/-- The loop exits once `rActive = 0`. -/
private theorem insertLoop_exit {w t l : ℕ} {y : Data 20} (hz : y.regs rZero = 0)
    (hact : y.regs rActive = 0) : ExecWithin w insertLoop y y ((91 * t + 160) * l + 2) :=
  (ExecWithin.loop_exit (by simp only [Cond.holds_lt, hz, hact, Nat.lt_irrefl,
    not_false_eq_true])).mono (by nat_farkas)

/-- `insertLoop_spec` with its memory postcondition bundled as `InsertEffect`, by induction on the
height: each case runs one `insertStep` and composes the `InsertEffect` lemmas. -/
private theorem insertLoop_spec_aux {l w base capNodes t u cnt k v : ℕ} {x : Data 20}
    (ht : 2 ≤ t) (hbdd : x.Bounded w) (hfit : Fits w (base + arenaWords t capNodes))
    (hv : ValidNode l base t x.mem u) (hs : SortedNode l base t x.mem u)
    (hnonfull : numKeys base t x.mem u ≤ 2 * t - 2)
    (hrange : readNodeSet l base t x.mem u ⊆ Finset.range cnt)
    (hcap : cnt + l ≤ capNodes) (hcnt_mem : x.mem (base + 1) = cnt)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t) (hstride : x.regs rStride = 6 * t)
    (hkey : x.regs rKey = k) (hval : x.regs rVal = v)
    (hcur : x.regs rCur = u) (hcnt_reg : x.regs rCnt = cnt) (hact : x.regs rActive = 1) :
    ∃ y cnt', ExecWithin w insertLoop x y ((91 * t + 160) * (l + 1) + 2) ∧ y.Bounded w ∧
      y.regs rBase = base ∧ y.regs rDeg = t ∧ cnt' ≤ cnt + l ∧
      InsertEffect l base t capNodes u cnt k v x.mem y.mem cnt' := by
  induction l generalizing u cnt x
  all_goals
    have hu_lt_cnt : u < cnt :=
      Finset.mem_range.mp (hrange (self_mem_readNodeSet _ base t x.mem u))
    have hu_cap : u < capNodes := by nat_farkas
    set m := numKeys base t x.mem u
    have hau_le := nodeAddr_add_le_arena (base := base) hu_cap (o := 6 * t) le_rfl
    obtain ⟨x₂, h12, hb₂, hmem₂, hz₂, ho₂, hb₂_reg, hd₂, hst₂, hk₂, hcur₂, hsrc₂, hnk₂,
        hslot₂, hreg₂⟩ :=
      loadAndScan_spec ht hu_cap hv.numKeys_le hbdd hfit hz ho hbase hdeg hstride hkey hcur
    have hv₂ : x₂.regs rVal = v := (hreg₂ rVal (by decide)).trans hval
    set slot := slotCount base t x.mem u k m
    have hsc := slotCount_spec (k := k) (fun _ _ => hs.keys_strict) m le_rfl
    have hcond : (Cond.lt rZero rActive).Holds x := by
      simp only [Cond.holds_lt, hz, hact, Nat.zero_lt_one]
    by_cases hhit : slot < m ∧ keyAt base t x.mem u slot = k
    · -- `k` is a key of `u`: overwrite its value and stop.
      have hks : x₂.mem (nodeAddr base t u + 2 + slot) = k := hmem₂ ▸ hhit.2
      have := hk₂ ▸ hb₂.1 rKey
      obtain ⟨y, h3, hby, hym, hzy, hby_reg, hdy, hacty⟩ :
          ∃ y, ExecWithin w insertBranch x₂ y 15 ∧ y.Bounded w ∧
            y.mem = memOverwriteVal base t u slot v x.mem ∧ y.regs rZero = 0 ∧
            y.regs rBase = base ∧ y.regs rDeg = t ∧ y.regs rActive = 0 := by
        wram_exec * (disch := nat_farkas_disch) [insertBranch, hhit.1]
        have hslot_lt : slot < 2 * t - 1 := by nat_farkas
        wram_call (overwriteValCode_spec (capNodes := capNodes) ht hu_cap hslot_lt)
          with y ⟨hby, hym, -, hzy, hby_reg, hdy, hacty⟩
        case hbdd => wram_bounded; nat_farkas
        simp only [Data.set_mem, hmem₂] at hym
        wram_simp (disch := nat_farkas_disch) [hz₂] at hzy
        exact ⟨by nat_farkas, hby, hym, hzy, hby_reg, hdy, hacty⟩
      exact ⟨y, cnt, insertLoop_iter ht hcond hnonfull h12 h3 (by nat_farkas)
        (insertLoop_exit hzy hacty), hby, hby_reg, hdy, by nat_farkas,
        hym.symm ▸ InsertEffect.overwrite ht hu_cap hv hs hhit.1 hhit.2 hcnt_mem⟩
    have hgt_all : ∀ i, slot ≤ i → i < m → k < keyAt base t x.mem u i :=
      keyAt_gt_of_slotCount_not_hit (fun _ _ => hs.keys_strict) hhit
  · -- Leaf: shift-insert `(k, v)` at `slot` and stop.
    obtain ⟨y, h3, hym, hmod, hby_reg, hdy, hzy, hacty⟩ :=
      insertBranch_of_not_hit ht hu_cap hnonfull hsc.1 hfit hb₂ hmem₂ hk₂ hnk₂ hslot₂ hsrc₂ hhit
        fun z hbz hmz hreg => insertDescendOrLeaf_leaf_spec ht hu_cap hnonfull hsc.1
          hv.leafFlag_eq hfit hbz hmz hreg hz₂ ho₂ hb₂_reg hd₂ hk₂ hv₂ hnk₂ hslot₂ hsrc₂
    have he := insertLoop_iter (l := 0) ht hcond hnonfull h12 h3 (by nat_farkas)
      (insertLoop_exit hzy hacty)
    obtain ⟨hv', hs', hnk', htr'⟩ := memInsertLeaf_spec ht hv hs hnonfull hsc.1 hsc.2.1 hgt_all
    exact ⟨y, cnt, he, he.bounded hbdd, hby_reg, hdy, le_rfl,
      hym.symm ▸ InsertEffect.of_node hu_cap hcnt_mem
        (memInsertLeaf_outside ht hnonfull hsc.1 x.mem) hv' hs'
        ((Nat.le_succ _).trans_eq hnk'.symm) (by simp only [readNodeSet_zero, subset_refl]) htr'⟩
  · -- Internal node: split child `c` first if it is full, then descend (or overwrite the median).
    rename_i l ih
    have hcnt₂ : x₂.regs rCnt = cnt := (hreg₂ rCnt (by decide)).trans hcnt_reg
    have hact₂ : x₂.regs rActive = 1 := (hreg₂ rActive (by decide)).trans hact
    obtain ⟨c, hc_def⟩ : ∃ c, childAt base t x.mem u slot = c := ⟨_, rfl⟩
    have hslot1 : slot < m + 1 := Nat.lt_succ_of_le hsc.1
    have hv_c : ValidNode l base t x.mem c := hc_def ▸ hv.child_valid hslot1
    have hrange_c : readNodeSet l base t x.mem c ⊆ Finset.range cnt :=
      (hc_def ▸ child_subset_readNodeSet l base t x.mem u slot hslot1).trans hrange
    have hc_lt_cnt : c < cnt :=
      Finset.mem_range.mp (hrange_c (self_mem_readNodeSet l base t x.mem c))
    have huc : u ≠ c := fun heq => hc_def ▸ hv.not_mem_child_readNodeSet hslot1 <|
      heq ▸ self_mem_readNodeSet l base t x.mem c
    obtain ⟨x₃, h3, hbx₃, hmod₃, hz₃, ho₃, hb₃, hd₃, hst₃, hk₃, hv₃, hbr₃⟩ :=
      insertBranch_of_not_hit ht hu_cap hnonfull hsc.1 hfit hb₂ hmem₂ hk₂ hnk₂ hslot₂ hsrc₂ hhit
        fun z hbz hmz hreg => insertDescendOrLeaf_int_spec (slot := slot) ht hu_lt_cnt hc_lt_cnt
          huc (by nat_farkas) hnonfull hsc.1 hv.leafFlag_eq hc_def hfit hbz hmz hreg hz₂ ho₂
          hb₂_reg hd₂ hst₂ hk₂ hv₂ hcur₂ hcnt₂ hnk₂ hslot₂ hsrc₂ hact₂
    have hiter {z} := insertLoop_iter (z := z) (l := l + 1) ht hcond hnonfull h12 h3 (by nat_farkas)
    split_ifs at hbr₃ with hfull_c
    · obtain ⟨hcnt₃, hbr₃⟩ := hbr₃
      have hfull : numKeys base t x.mem (childAt base t x.mem u slot) = 2 * t - 1 :=
        hc_def.symm ▸ hfull_c
      have hcnt_fresh : cnt ∉ readNodeSet (l + 1) base t x.mem u := fun hin =>
        Nat.lt_irrefl cnt (Finset.mem_range.mp (hrange hin))
      have hmsc := memSplitChild_spec ht hv hs hnonfull hsc.1 hfull hcnt_fresh
      have hsplit := fun {mem' : ℕ → ℕ} {cnt' : ℕ} =>
        InsertEffect.split (capNodes := capNodes) (k := k) (v := v) (mem' := mem') (cnt' := cnt')
          ht hv hs hnonfull hsc.1 hfull hrange
      dsimp only at hmsc
      rw [hc_def] at hmsc hsplit
      generalize hmem₁ : memSplitChild base t u m slot c cnt x.mem = mem₁ at hbr₃ hmsc hsplit
      obtain ⟨hm1_b1, -, hv_u1, hs_u1, hnk_u1, -, -, hc_s1, hc_s11, hnk_c1, hnk_z1, hsub_u1, -⟩ :=
        hmsc
      have hrange_u1 : readNodeSet (l + 1) base t mem₁ u ⊆ Finset.range (cnt + 1) := fun w_id hw =>
        Finset.mem_range.mpr <| (Finset.mem_insert.mp (hsub_u1 hw)).elim (· ▸ Nat.lt_succ_self _)
          fun hw => Nat.lt_succ_of_lt (Finset.mem_range.mp (hrange hw))
      by_cases heq_med : keyAt base t mem₁ u slot = k
      · simp only [heq_med, ↓reduceIte] at hbr₃
        exact ⟨x₃, cnt + 1, hiter (insertLoop_exit hz₃ hbr₃.2), hbx₃, hb₃, hd₃, by nat_farkas,
          hsplit hmod₃ (hbr₃.1.symm ▸ InsertEffect.overwrite ht (by nat_farkas) hv_u1 hs_u1
            (by nat_farkas) heq_med hm1_b1)⟩
      simp only [heq_med, ↓reduceIte] at hbr₃
      obtain ⟨s, d, hs, hcd, hlt_s, hgt_s, hnk_d, hmem₃, hcur₃, hact₃⟩ :
          ∃ s d, s ≤ numKeys base t mem₁ u ∧ childAt base t mem₁ u s = d ∧
            (∀ i < s, keyAt base t mem₁ u i < k) ∧
            (∀ i, s ≤ i → i < numKeys base t mem₁ u → k < keyAt base t mem₁ u i) ∧
            numKeys base t mem₁ d = t - 1 ∧
            x₃.mem = mem₁ ∧ x₃.regs rCur = d ∧ x₃.regs rActive = 1 := by
        by_cases hlt_med : k < keyAt base t mem₁ u slot
        · simp only [hlt_med, ↓reduceIte] at hbr₃
          exact ⟨slot, c, by nat_farkas, hc_s1,
            fun i hi => (hmem₁ ▸ keyAt_memSplitChild_lt ht hnonfull hsc.1 huc (by nat_farkas) hi) ▸
              hsc.2.1 i hi,
            fun i hge hi => (eq_or_lt_of_le hge).elim (fun h => h ▸ hlt_med)
              fun h => hlt_med.trans (hs_u1.keys_strict h hi),
            hnk_c1, hbr₃⟩
        · simp only [hlt_med, ↓reduceIte] at hbr₃
          have hmed_lt_k : keyAt base t mem₁ u slot < k := by nat_farkas
          exact ⟨slot + 1, cnt, by nat_farkas, hc_s11,
            fun i hi => (eq_or_lt_of_le (Nat.le_of_lt_succ hi)).elim (fun h => h ▸ hmed_lt_k)
              fun h => (hs_u1.keys_strict h (by nat_farkas)).trans hmed_lt_k,
            fun i hge hi =>
              (hmem₁ ▸ keyAt_memSplitChild_gt ht hnonfull hsc.1 huc (by nat_farkas) hge
                (hnk_u1 ▸ hi)) ▸ hgt_all (i - 1) (by nat_farkas) (by nat_farkas),
            hnk_z1, hbr₃⟩
      have hs1 : s < numKeys base t mem₁ u + 1 := Nat.lt_succ_of_le hs
      rw [hmem₃] at hmod₃
      obtain ⟨y, cnt', hy, hby, hby_reg, hdy, hcnt', heff⟩ :=
        ih hbx₃ (hmem₃ ▸ hcd ▸ hv_u1.child_valid hs1) (hmem₃ ▸ hcd ▸ hs_u1.child_sorted hs1)
          (by rw [hmem₃, hnk_d]; nat_farkas)
          (hmem₃ ▸ (hcd ▸ child_subset_readNodeSet l base t mem₁ u s hs1).trans hrange_u1)
          (by nat_farkas) (hmem₃ ▸ hm1_b1) hz₃ ho₃ hb₃ hd₃ hst₃ hk₃ hv₃ hcur₃ hcnt₃ hact₃
      rw [hmem₃] at heff
      exact ⟨y, cnt', hiter hy, hby, hby_reg, hdy, by nat_farkas,
        hsplit (by simpa only [Finset.union_self] using hmod₃.trans heff.2.2.2.1)
          (InsertEffect.descend ht hv_u1 hs_u1 hs hlt_s hgt_s hrange_u1 (hcd ▸ heff))⟩
    · obtain ⟨hmem₃, hcur₃, hcnt₃, hact₃⟩ := hbr₃
      obtain ⟨y, cnt', hy, hby, hby_reg, hdy, hcnt', heff⟩ :=
        ih hbx₃ (hmem₃ ▸ hv_c) (hmem₃ ▸ hc_def ▸ hs.child_sorted hslot1)
          (by rw [hmem₃]; have := hv_c.numKeys_le; nat_farkas) (hmem₃ ▸ hrange_c) (by nat_farkas)
          (hmem₃ ▸ hcnt_mem) hz₃ ho₃ hb₃ hd₃ hst₃ hk₃ hv₃ hcur₃ hcnt₃ hact₃
      rw [hmem₃] at heff
      exact ⟨y, cnt', hiter hy, hby, hby_reg, hdy, by nat_farkas,
        InsertEffect.descend ht hv hs hsc.1 hsc.2.1 hgt_all hrange (hc_def ▸ heff)⟩

/-- Specification of `insertLoop` starting from non-full node `u` of height `l`: runs in at most
`(91 * t + 160) * (l + 1) + 2` instructions, allocating at most `l` nodes while preserving
`ValidNode`/`SortedNode` and realizing `Cslib.SortedAssoc.insert k v`. -/
theorem insertLoop_spec {l w base capNodes t u cnt k v : ℕ} {x : Data 20}
    (ht : 2 ≤ t)
    (hbdd : x.Bounded w)
    (hfit : Fits w (base + arenaWords t capNodes))
    (hv : ValidNode l base t x.mem u)
    (hs : SortedNode l base t x.mem u)
    (hnonfull : numKeys base t x.mem u ≤ 2 * t - 2)
    (hrange : readNodeSet l base t x.mem u ⊆ Finset.range cnt)
    (hcap : cnt + l ≤ capNodes)
    (hcnt_mem : x.mem (base + 1) = cnt)
    (hz : x.regs rZero = 0) (ho : x.regs rOne = 1)
    (hbase : x.regs rBase = base) (hdeg : x.regs rDeg = t)
    (hstride : x.regs rStride = 6 * t)
    (hkey : x.regs rKey = k) (hval : x.regs rVal = v)
    (hcur : x.regs rCur = u) (hcnt_reg : x.regs rCnt = cnt)
    (hact : x.regs rActive = 1) :
    ∃ y cnt',
      ExecWithin w insertLoop x y ((91 * t + 160) * (l + 1) + 2) ∧
      y.Bounded w ∧
      cnt ≤ cnt' ∧ cnt' ≤ cnt + l ∧
      y.mem base = x.mem base ∧
      y.mem (base + 1) = cnt' ∧
      y.regs rBase = base ∧
      y.regs rDeg = t ∧
      Modifies (Block.mk base (arenaWords t capNodes)).footprint x.mem y.mem ∧
      (∀ w_id, w_id ∉ readNodeSet l base t x.mem u ∪ Finset.Ico cnt cnt' →
        ∀ o < nodeStride t, y.mem (nodeAddr base t w_id + o) = x.mem (nodeAddr base t w_id + o)) ∧
      ValidNode l base t y.mem u ∧
      SortedNode l base t y.mem u ∧
      numKeys base t x.mem u ≤ numKeys base t y.mem u ∧
      readNodeSet l base t y.mem u ⊆ readNodeSet l base t x.mem u ∪ Finset.Ico cnt cnt' ∧
      (readTree l base t y.mem u).toList =
        Cslib.SortedAssoc.insert k v (readTree l base t x.mem u).toList := by
  obtain ⟨y, cnt', he, hby, hby_reg, hdy, hcnt', hle, hb0, hb1, hrest⟩ :=
    insertLoop_spec_aux ht hbdd hfit hv hs hnonfull hrange hcap hcnt_mem hz ho hbase hdeg
      hstride hkey hval hcur hcnt_reg hact
  exact ⟨y, cnt', he, hby, hle, hcnt', hb0, hb1, hby_reg, hdy, hrest⟩

theorem not_readsWidth_insertLoop : ¬insertLoop.ReadsWidth := by
  simp [insertLoop, insertStep, insertBranch, insertDescendOrLeaf, insertDescendAfterSplit,
    Code.ReadsWidth, Op.ReadsWidth, Op.bin, not_readsWidth_loadAndScan,
    not_readsWidth_overwriteValCode, not_readsWidth_splitChildCode, not_readsWidth_leafInsertCode]

theorem isRandFree_insertLoop : insertLoop.IsRandFree := by
  simp [insertLoop, insertStep, insertBranch, insertDescendOrLeaf, insertDescendAfterSplit,
    Code.IsRandFree, isRandFree_loadAndScan, isRandFree_overwriteValCode,
    isRandFree_splitChildCode, isRandFree_leafInsertCode]

end Cslib.DataStructure.BTree.WordRAM
