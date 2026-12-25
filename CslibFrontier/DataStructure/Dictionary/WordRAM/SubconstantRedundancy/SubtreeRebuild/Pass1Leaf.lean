/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.PairRadix.Env
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest.CoordStep
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm.SlotDecode
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtablesBuild
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest.SlotDecode
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Base
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.LeafRank
import CslibFrontier.Tactic.StrideOmega

/-!
# Pass-1 Leaf-Group Finalization and Upward Waiting-List Push for Subtree Rebuilding

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Algorithm 4 (`Rehash`) in Section 5.5, with leaf `subsetEquiv` indices stored at `leafSubBitOff`
supporting the level-3 DFS layout of Section 5.6). Provides three `TreeMemRep`-free canonical
Word-RAM building blocks for Pass 1 of subtree rebuilding (and `stepAndPushWaitProg` for Pass-3
ancestor walks), each paired with a uniform parameter-free `Realizes .exact` certificate
(`work = 0`) and a `Memory.FramedTriple` specification under the weak word-width bound `U ≤ 2 ^ w`
(no `V ≤ 2 ^ w`):

1. `chooseTabOffProg`: recovers `chooseTabOffOf P` from `(leafN P, canonicalMinimapReplaceLayout P)`
   in `0` memory calls without widening `TreeLayout`.
2. `leafFinishGroupProg`: sorts a leaf's `leafN P` placed `(id, itemIdx)` pairs in place and
   computes its `subsetEquiv` rank via `SubtreeRebuild.leafSortRankProg`, writes the rank into
   `leafSubBitOff`, and assigns each placed item's packed `DynamicMatching.matching` slot code into
   item-buffer field `f1` via `SubtreeRebuild.leafAssignLoopProg` in at most
   `278 * P.nFloor P.depth + 4` memory calls.
3. `stepAndPushWaitProg`: inverts a level-`(m + 1)` coordinate to level `m` (`1 ≤ m < depth`) via
   `stepGlobalCoordInvGenProg` and pushes `(id_{m+1}, id_m)` onto the node's waiting list.

## Main definitions

* `SubtreeRebuild.chooseTabOffProg`, `SubtreeRebuild.ChooseTabOffPre`: `0`-call recovery of
  `chooseTabOffOf P` from `(nLeaf, MinimapReplaceLayout)` and its non-exposed safety domain.
* `SubtreeRebuild.LeafGroupEnv`, `SubtreeRebuild.encLeafGroupEnv`,
  `SubtreeRebuild.canonicalLeafGroupEnv`: `32`-word leaf-group finalization environment, its
  faithful register encoding, and its canonical projection.
* `SubtreeRebuild.leafFinishGroupProg`, `SubtreeRebuild.LeafFinishGroupPre`,
  `SubtreeRebuild.LeafFinishGroupPost`: leaf-group sort, rank-write, and slot-assignment program,
  its non-exposed safety domain, and its postcondition record.
* `SubtreeRebuild.StepWaitCtx`, `SubtreeRebuild.encStepWaitCtx`, `SubtreeRebuild.stepWaitCtxOf`:
  `10`-word `(de, depth)` context for upward step and waiting-list push, its faithful register
  encoding, and its `TreeLayout` projection.
* `SubtreeRebuild.StepAndPushWaitArgs`, `SubtreeRebuild.encStepAndPushWaitArgs`: `14`-word argument
  record `(sw, level, coord)` and its faithful register encoding.
* `SubtreeRebuild.stepAndPushWaitProg`, `SubtreeRebuild.StepAndPushWaitPre`,
  `SubtreeRebuild.StepAndPushWaitPost`: upward inverse-step and waiting-list push program, its
  non-exposed safety domain, and its postcondition record (extending `SeedsCoordPost`).

## Main results

* `SubtreeRebuild.realizes_chooseTabOff`, `SubtreeRebuild.chooseTabOff_canonical_spec`: exact
  realization and cost-`0` canonical `Memory.FramedTriple` for `chooseTabOffProg`.
* `SubtreeRebuild.realizes_leafFinishGroup`, `SubtreeRebuild.leafFinishGroup_raw_spec`: exact
  realization and `TreeMemRep`-free `Memory.FramedTriple` (`≤ 278 * P.nFloor P.depth + 4` calls)
  for `leafFinishGroupProg`.
* `SubtreeRebuild.realizes_stepAndPushWait`, `SubtreeRebuild.one_le_memoryCost_stepAndPushWait`,
  `SubtreeRebuild.stepAndPushWait_seeds_spec`: exact realization, positive memory-cost lower bound,
  and `SeedsAndDescReady`-based `Memory.FramedTriple` for `stepAndPushWaitProg`.

## Implementation notes

`StepWaitCtx` omits a separate `WaitEnvParams` copy because `DescLookupEnv` already carries
`streamBase`, `w`, `descBaseOff`, and `descFieldBits`. `LeafGroupEnv` stores `idBits` explicitly
because `P.idBits P.depth` is not cached in `MinimapEnv` or `TreeDepthLayout`, so callers read it
from the level-`depth` descriptor. Two closing unconditional `private example`s at the weak boundary
`U = 2 ^ w` (built from `SubtreeHarvest.exists_canonical_desc_witness`, without `TreeMemRep`)
exercise all three exported safety domains and framed specifications, including
`one_le_memoryCost_stepAndPushWait` and both the minimum (`m = 1`, level `2`) and maximum
(`m = P.depth - 1`, level `P.depth`) boundaries of `stepAndPushWait_seeds_spec`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.InnerStorageWait
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimapReplace
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.PrimStepCoordProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

/-! ## Shared Framing Helpers -/

private theorem ready_of_preForest_mod {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s s' : Memory.State}
    (hsd : SeedsAndDescReady h w base seeds s.mem) (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hmod : Memory.Modifies
      (Set.Ico (canonicalTreeLayout h w base).mm.streamBase
        ((canonicalTreeLayout h w base).mm.streamBase +
          packedWords (forestBitOffOf (canonicalSchedule h)) 1 w)) s s')
    (hframe : ∀ off width, off + width ≤ altSeedRegionOffOf (canonicalSchedule h) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s'.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s.mem) :
    SeedsAndDescReady h w base seeds s'.mem := by
  refine hsd.of_modifies hU hfr hmod (Set.disjoint_left.mpr fun a ha1 ha2 => ?_) hframe
  have hsb : (canonicalTreeLayout h w base).mm.streamBase =
      (canonicalTreeLayout h w base).dfs.sc.clmulBase + clmulWords (canonicalSchedule h) w := rfl
  exact Nat.not_lt_of_ge (hsb.symm.le.trans ha1.1) ha2.2

private theorem readBitsAt_eq_of_below_stream {α : Type} {w c lo hi sb : ℕ}
    {s : Memory.State} {p : Memory.Prog α} {Q : α → Memory.State → Prop}
    (hft : Memory.FramedTriple w s p c (Set.Ico lo hi) Q) (hhi : hi ≤ sb)
    (hfr : ((Memory.spec w).clientState s p).frontier = s.frontier) :
    ∀ off wd, readBitsAt sb off wd w ((Memory.spec w).clientState s p).mem =
      readBitsAt sb off wd w s.mem :=
  fun _ _ => readBitsAt_congr_ge fun a ha =>
    hft.mem_eq_of_frontier_eq hfr a fun hS => Nat.not_lt_of_ge (hhi.trans ha) hS.2

/-! ## Section 1: `chooseTabOff` Recovery -/

/-- Recover `mmTablesEndOff` (canonically `chooseTabOffOf P`) from `(nLeaf, l)` using the cached
`transSubOff`, `transMetaOff`, and `relocOff` offsets (`0` memory calls). -/
def chooseTabOffProg : ℕ × MinimapReplaceLayout → Memory.Prog ℕ
  | (nLeaf, l) =>
    let nTrans := (l.transMetaOff - l.transSubOff) / l.subBits
    pure (l.relocOff + nTrans * (2 * nLeaf) * (2 + 2 * l.slotBits))

/-- Non-exposed safety domain for `chooseTabOffProg`, discharged by
`chooseTabOff_canonical_spec`. -/
def ChooseTabOffPre (w : ℕ) : ℕ × MinimapReplaceLayout → Memory.State → Prop
  | (nLeaf, l), _ =>
    let nTrans := (l.transMetaOff - l.transSubOff) / l.subBits
    l.transSubOff ≤ l.transMetaOff ∧ l.subBits ≠ 0 ∧
    Fits w (2 * nLeaf) ∧ Fits w (2 + 2 * l.slotBits) ∧
    Fits w (nTrans * (2 * nLeaf)) ∧
    Fits w (l.relocOff + nTrans * (2 * nLeaf) * (2 + 2 * l.slotBits))

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for `chooseTabOffProg`. -/
theorem realizes_chooseTabOff :
    Realizes .exact chooseTabOffProg WordEncoding.encode WordEncoding.encode
      ChooseTabOffPre (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨nLeaf, l⟩
    obtain ⟨hle, hne, h2n, h2s, hnt, hout⟩ := h
    have h2 : Fits w 2 := by fits
    assumption

/-- Cost-`0` canonical `Memory.FramedTriple` specification for `chooseTabOffProg` on
`(leafN P, canonicalMinimapReplaceLayout P)` (definitionally `(tl.mm.nLeaf, tl.mmRep)` for any
`canonicalTreeLayout h w base`), returning `chooseTabOffOf P` under `U ≤ 2 ^ w`. -/
theorem chooseTabOff_canonical_spec {U V n R p_min q_min p_max q_max w : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    (hU : U ≤ 2 ^ w) (s : Memory.State) :
    let P := canonicalSchedule h
    let arg := (leafN P, canonicalMinimapReplaceLayout P)
    ChooseTabOffPre w arg s ∧
    Memory.FramedTriple w s (chooseTabOffProg arg) 0 ∅ fun r t =>
      r = chooseTabOffOf P ∧ t = s := by
  intro P _
  let l := canonicalMinimapReplaceLayout P
  have hctx := canonical_preForest_ctx h hU
  have hn_pos : 1 ≤ leafN P := P.nLow_pos le_rfl
  have hn_u : leafN P ≤ leafU P := (P.nLow_le (Nat.one_le_of_lt P.two_le_depth) le_rfl).2
  have hcu_pos : 1 ≤ leafChooseUn P := Nat.choose_pos hn_u
  have hsb_pos : 0 < leafSubBitsOf P :=
    (Nat.lt_clog_iff_pow_lt Nat.one_lt_two).mpr (by omega)
  let nT := leafChooseUn P * leafN P * leafU P
  have hnT_pos : 0 < nT := Nat.mul_pos (Nat.mul_pos hcu_pos hn_pos) (hn_pos.trans hn_u)
  have hdiv : (l.transMetaOff - l.transSubOff) / l.subBits = nT := by
    dsimp only [l, canonicalMinimapReplaceLayout, canonicalMinimapEnv, mmTransMetaOff, nT,
      leafChooseUn]
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel _ hsb_pos]
  have hch_eq : l.relocOff + nT * (2 * leafN P) * (2 + 2 * l.slotBits) = chooseTabOffOf P := rfl
  have hch_fit : Fits w (chooseTabOffOf P) := hctx.fit_fbo.of_le
    ((Nat.le_add_right _ _).trans (hctx.elem_le_arr.trans
      (hctx.arr_le_items.trans ((Nat.le_add_right _ _).trans hctx.bc_le_fbo))))
  have hprod_le : nT * (2 * leafN P) * (2 + 2 * l.slotBits) ≤ chooseTabOffOf P :=
    hch_eq ▸ Nat.le_add_left _ _
  have hnt2_pos : 0 < nT * (2 * leafN P) := Nat.mul_pos hnT_pos (by omega)
  have hnt2_le : nT * (2 * leafN P) ≤ chooseTabOffOf P :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < 2 + 2 * l.slotBits)).trans hprod_le
  refine ⟨?_, ?_⟩
  · change ChooseTabOffPre w (leafN P, l) s
    dsimp only [ChooseTabOffPre]
    rw [hdiv]
    exact ⟨Nat.le_add_right _ _, hsb_pos.ne',
      hch_fit.of_le ((Nat.le_mul_of_pos_left _ hnT_pos).trans hnt2_le),
      hch_fit.of_le ((Nat.le_mul_of_pos_left _ hnt2_pos).trans hprod_le),
      hch_fit.of_le hnt2_le, hch_eq.symm ▸ hch_fit⟩
  · change Memory.FramedTriple w s (chooseTabOffProg (leafN P, l)) 0 ∅ _
    dsimp only [chooseTabOffProg]
    rw [hdiv]
    exact Memory.FramedTriple.pure ⟨hch_eq, rfl⟩

/-! ## Section 2: Leaf-Group Finalization -/

/-- `32`-word runtime environment for `leafFinishGroupProg`, bundling `LeafStageEnv` with the
`chooseTab` offset, radix-sort and item-buffer workspace offsets, field widths, and subtree leaf
base index. -/
structure LeafGroupEnv where
  /-- Split-leaf staging environment (`22` words). -/
  ls : LeafStageEnv
  /-- Bit offset of the persistent `chooseTab` Pascal table inside `ls.mm.streamBase`. -/
  chooseOff : ℕ
  /-- Bit offset of the primary radix-sort pair array (`workRadixArrOffOf`). -/
  arrBitOff : ℕ
  /-- Bit offset of the ping-pong radix-sort pair array (`workRadixTmpOffOf`). -/
  tmpBitOff : ℕ
  /-- Bit offset of the radix-sort bucket counter array (`workRadixCntOffOf`). -/
  cntBitOff : ℕ
  /-- Bit offset of the packed subtree-item buffer (`workSubtreeItemsOffOf`). -/
  itemsBitOff : ℕ
  /-- Uniform item-buffer and descriptor field bit width (`descFieldBits`). -/
  descFieldBits : ℕ
  /-- Pointer and radix-counter bit width (`ptrBitsOf`). -/
  ptrBits : ℕ
  /-- Leaf compressed-ID bit width (`P.idBits P.depth`). -/
  idBits : ℕ
  /-- Per-component slot-code shift width (`P.idBits lvl0 / 4`). -/
  qB : ℕ
  /-- First leaf index of the rebuilt subtree (`subtreeBase P lvl0 subRoot P.depth`). -/
  baseU : ℕ
  deriving DecidableEq

/-- Faithful `32`-word register encoding of `LeafGroupEnv`. -/
word_enc_structure encLeafGroupEnv : LeafGroupEnv where
  ls : encLeafStageEnv, chooseOff : wordWords, arrBitOff : wordWords, tmpBitOff : wordWords,
  cntBitOff : wordWords, itemsBitOff : wordWords, descFieldBits : wordWords, ptrBits : wordWords,
  idBits : wordWords, qB : wordWords, baseU : wordWords

instance : WordEncoding LeafGroupEnv := ⟨32, encLeafGroupEnv⟩

/-- Canonical `LeafGroupEnv` for rebuilding the subtree rooted at `(lvl0, subRoot)` inside
`canonicalTreeLayout h w base`. -/
@[expose] def canonicalLeafGroupEnv {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot : ℕ) :
    LeafGroupEnv :=
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w base
  { ls := tl.leafStageEnv
    chooseOff := chooseTabOffOf P
    arrBitOff := tl.wl.workRadixArrOff
    tmpBitOff := tl.wl.workRadixTmpOff
    cntBitOff := tl.wl.workRadixCntOff
    itemsBitOff := tl.wl.workSubtreeItemsOff
    descFieldBits := tl.dfs.descFieldBits
    ptrBits := ptrBitsOf P
    idBits := P.idBits P.depth
    qB := P.idBits lvl0 / 4
    baseU := subtreeBase P lvl0 subRoot P.depth }

private abbrev LeafGroupEnv.sortRankEnv (e : LeafGroupEnv) : LeafSortRankEnv :=
  ⟨⟨e.ls.mm.w, e.ls.mm.streamBase, e.ls.mm.nLeaf, e.idBits, e.ptrBits,
    (e.idBits + 3) / 4, e.ptrBits, e.arrBitOff, e.tmpBitOff, e.cntBitOff⟩,
   e.ls.mm.uLeaf, e.ls.subBits, e.chooseOff⟩

private abbrev LeafGroupEnv.assignEnv (e : LeafGroupEnv) (rLeaf subIdx : ℕ) : LeafAssignEnv :=
  ⟨⟨e.ls.mm.w, e.ls.mm.streamBase, e.itemsBitOff, e.descFieldBits, 6 * e.descFieldBits + 1⟩,
    e.ls.mm.uLeaf, e.ls.mm.nLeaf, e.ls.mm.subEntryBits, e.ls.mm.subTabOff,
    e.arrBitOff, e.idBits, e.ptrBits, e.qB, e.ls.depth, rLeaf, subIdx⟩

/-- Finalize leaf `e.baseU + rLeaf` during Pass 1: sort its `e.ls.mm.nLeaf` packed `(id, itemIdx)`
pairs at `e.arrBitOff` and compute their `subsetEquiv` rank via `leafSortRankProg`, write the rank
to `leafSubBitOff e.ls (e.baseU + rLeaf)`, and write each placed item's packed
`DynamicMatching.matching` slot code into field `f1` via `leafAssignLoopProg`. -/
def leafFinishGroupProg : LeafGroupEnv × ℕ → Memory.Prog Unit
  | (e, rLeaf) => do
    let sr : LeafSortRankEnv :=
      ⟨⟨e.ls.mm.w, e.ls.mm.streamBase, e.ls.mm.nLeaf, e.idBits, e.ptrBits,
        (e.idBits + 3) / 4, e.ptrBits, e.arrBitOff, e.tmpBitOff, e.cntBitOff⟩,
       e.ls.mm.uLeaf, e.ls.subBits, e.chooseOff⟩
    let subIdx ← leafSortRankProg sr
    let subOff ← leafSubBitOffGenProg (e.ls, e.baseU + rLeaf)
    writeBitsAtGenProg (⟨e.ls.mm.streamBase, subOff, e.ls.subBits, e.ls.mm.w⟩, subIdx)
    let ae : LeafAssignEnv :=
      ⟨⟨e.ls.mm.w, e.ls.mm.streamBase, e.itemsBitOff, e.descFieldBits, 6 * e.descFieldBits + 1⟩,
        e.ls.mm.uLeaf, e.ls.mm.nLeaf, e.ls.mm.subEntryBits, e.ls.mm.subTabOff,
        e.arrBitOff, e.idBits, e.ptrBits, e.qB, e.ls.depth, rLeaf, subIdx⟩
    leafAssignLoopProg ae

private def LeafFinishGroupPreBody (w : ℕ) (e : LeafGroupEnv) (rLeaf : ℕ)
    (s : Memory.State) : Prop :=
  let s₁ := (Memory.spec 0).clientState s (leafSortRankProg e.sortRankEnv)
  let subIdx := (Memory.spec 0).clientResult s (leafSortRankProg e.sortRankEnv)
  let subOff := leafSubBitOff e.ls (e.baseU + rLeaf)
  let s₂ := (Memory.spec 0).clientState s₁
    (writeBitsAtGenProg (⟨e.ls.mm.streamBase, subOff, e.ls.subBits, e.ls.mm.w⟩, subIdx))
  1 ≤ e.descFieldBits ∧ Fits w (e.idBits + 3) ∧ Fits w (6 * e.descFieldBits + 1) ∧
  Fits w (e.baseU + rLeaf) ∧
  LeafSortRankPre w e.sortRankEnv s ∧
  LeafSubBitOffPre w (e.ls, e.baseU + rLeaf) s₁ ∧
  BitAccessPre w ⟨e.ls.mm.streamBase, subOff, e.ls.subBits, e.ls.mm.w⟩ s₁ ∧
  LeafAssignLoopPre w (e.assignEnv rLeaf subIdx) s₂

/-- Non-exposed safety domain for `leafFinishGroupProg`, discharged by
`leafFinishGroup_raw_spec`. -/
def LeafFinishGroupPre (w : ℕ) : LeafGroupEnv × ℕ → Memory.State → Prop
  | (e, rLeaf), s => LeafFinishGroupPreBody w e rLeaf s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`leafFinishGroupProg`. -/
theorem realizes_leafFinishGroup :
    Realizes .exact leafFinishGroupProg WordEncoding.encode WordEncoding.encode
      LeafFinishGroupPre (fun _ _ => 0) := by
  realize [realizes_leafSortRank, realizes_leafSubBitOffGen, realizes_writeBitsAtGen,
    realizes_leafAssignLoop]
  all_goals
    rcases d with ⟨e, rLeaf⟩
    obtain ⟨hfb_pos, hid3, hst, hbu, hsr, hls, hwb, hasg⟩ := h
    try rw [clientState_leafSubBitOffGenProg, clientResult_leafSubBitOffGenProg]
    have h6 : Fits w 6 := by fits
    have h4 : Fits w 4 := by fits
    have h4ne : (4 : ℕ) ≠ 0 := by decide
    assumption

private structure CanonicalLeafFinishCtx {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot rLeaf : ℕ)
    (s : Memory.State) : Prop where
  rv :
    let P := canonicalSchedule h
    PairRadixValid w (forestBitOffOf P)
      ⟨w, (canonicalTreeLayout h w base).mm.streamBase, leafN P, P.idBits P.depth, ptrBitsOf P,
        (P.idBits P.depth + 3) / 4, ptrBitsOf P,
        workRadixArrOffOf P, workRadixTmpOffOf P, workRadixCntOffOf P⟩ s
  cnt_it :
    let P := canonicalSchedule h
    workRadixCntOffOf P + 2 ^ ((P.idBits P.depth + 3) / 4) * ptrBitsOf P ≤ workSubtreeItemsOffOf P
  arr_end_it :
    let P := canonicalSchedule h
    workRadixArrOffOf P + leafN P * (P.idBits P.depth + ptrBitsOf P) ≤ workSubtreeItemsOffOf P
  elem_fbo : elemTabOffOf (canonicalSchedule h) ≤ forestBitOffOf (canonicalSchedule h)
  n_wm : leafN (canonicalSchedule h) ≤ workMaxSubtreeItems (canonicalSchedule h)
  sb_w : leafSubBitsOf (canonicalSchedule h) ≤ w
  id3_fit : Fits w ((canonicalSchedule h).idBits (canonicalSchedule h).depth + 3)
  u_lt :
    let P := canonicalSchedule h
    subtreeBase P lvl0 subRoot P.depth + rLeaf < P.numNodes P.depth
  u_fit :
    let P := canonicalSchedule h
    Fits w (subtreeBase P lvl0 subRoot P.depth + rLeaf)
  sub_arr :
    let P := canonicalSchedule h
    leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv
      (subtreeBase P lvl0 subRoot P.depth + rLeaf) + leafSubBitsOf P ≤ workRadixArrOffOf P
  lkp_sub :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    mmLookupEndOff tl.mm ≤ leafSubBitOff tl.leafStageEnv
      (subtreeBase P lvl0 subRoot P.depth + rLeaf)
  lkp_arr :
    mmLookupEndOff (canonicalTreeLayout h w base).mm ≤ workRadixArrOffOf (canonicalSchedule h)
  sub_it :
    let P := canonicalSchedule h
    leafSubBitOff (canonicalTreeLayout h w base).leafStageEnv
      (subtreeBase P lvl0 subRoot P.depth + rLeaf) + leafSubBitsOf P ≤ workSubtreeItemsOffOf P
  code_lt :
    let P := canonicalSchedule h
    ∀ sl < leafN P, packSlotCode (P.idBits lvl0 / 4) P.depth rLeaf sl < 2 ^ descFieldBits P
  cost_le :
    let P := canonicalSchedule h
    40 * 2 ^ ((P.idBits P.depth + 3) / 4) + 108 * leafN P + (4 + 10 * leafN P) ≤
      278 * P.nFloor P.depth + 4

private theorem canonical_leaf_finish_ctx
    {U V n R p_min q_min p_max q_max w base lvl0 subRoot rLeaf : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w)
    (hctx : CanonicalPreForestCtx h w) {s : Memory.State}
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hlvl0_1 : 1 ≤ lvl0) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (hu₀ : subRoot < (canonicalSchedule h).numNodes lvl0)
    (hrLeaf : rLeaf < subtreeCount (canonicalSchedule h) lvl0 (canonicalSchedule h).depth) :
    CanonicalLeafFinishCtx h w base lvl0 subRoot rLeaf s := by
  let P := canonicalSchedule h
  have h1d : 1 ≤ (canonicalSchedule h).depth := Nat.one_le_of_lt P.two_le_depth
  have hid_fb := (canonical_idBits_le_descFieldBits h h1d le_rfl).2
  obtain ⟨hpb_pos, hpb_w⟩ := canonical_ptrBits_bounds h hU
  have hn_wm : leafN P ≤ workMaxSubtreeItems P :=
    (P.nLow_le_nHigh P.depth).trans (nHigh_le_workMax P h1d le_rfl)
  obtain ⟨h4r, hat, htc, hcnt_it⟩ := canonical_leaf_radix_workspace h hn_wm
  have hit_fbo : workSubtreeItemsOffOf P ≤ forestBitOffOf P :=
    (Nat.le_add_right _ _).trans hctx.bc_le_fbo
  have ro := canonical_region_order h
  let uF : Fin (P.numNodes P.depth) := ⟨subtreeBase P lvl0 subRoot P.depth + rLeaf,
    (Nat.add_lt_add_left hrLeaf _).trans_le (subtreeBase_add_count_le P hlvl0_d ⟨_, hu₀⟩)⟩
  obtain ⟨hsub_lo, hsub_hi, -⟩ := leaf_hdr_bounds (w := w) (base := base) h uF
  have hparts := canonical_slotCode_parts_lt_shiftBits h hlvl0_1 hlvl0_d
  have hrad := (canonical_idBits_depth_le_one h).two_pow_radBits_le
  have hn_nf : leafN (canonicalSchedule h) ≤
      (canonicalSchedule h).nFloor (canonicalSchedule h).depth := (P.nLow_le h1d le_rfl).1
  have hsub_arr := hsub_hi.trans (ro.lsh_lt_wth.le.trans hctx.wth_le_arr)
  have hlkp_sub := ro.lkp_alt.trans (ro.alt_w.trans (ro.w_m.trans (ro.m_s3.trans hsub_lo)))
  exact ⟨⟨rfl, hid_fb.trans hctx.fb_le_w, hpb_w, h4r, hpb_pos, hpb_w,
      hn_wm.trans_lt (canonical_workMax_lt_two_pow_ptrBits h), hat, htc,
      hcnt_it.trans hit_fbo, hctx.fit_fbo, hfr⟩,
    hcnt_it, hat.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)),
    hctx.elem_le_arr.trans (hctx.arr_le_items.trans hit_fbo), hn_wm,
    (canonicalMinimapReplaceLayout_valid h hU 0).subBits_le_w,
    by fits [hctx.fits_stride, hctx.fb_pos], uF.isLt,
    (hctx.numNodes_fit P.depth le_rfl).of_le uF.isLt.le, hsub_arr, hlkp_sub,
    hlkp_sub.trans ((Nat.le_add_right _ _).trans hsub_arr), hsub_arr.trans hctx.arr_le_items,
    fun _ hsl => canonical_packSlotCode_lt h hlvl0_1 hlvl0_d
      (Nat.lt_of_succ_lt hparts.depth_succ_lt)
      (hrLeaf.trans (hparts.subtreeCount_lt P.depth hlvl0_d le_rfl)) (hsl.trans hparts.leafN_lt),
    by omega⟩

/-- Postcondition of `leafFinishGroup_raw_spec` after finalizing leaf
`subtreeBase P lvl0 subRoot P.depth + rLeaf` with placed item subset `LP : Finset (Fin len)`. -/
structure LeafFinishGroupPost {U V n R p_min q_min p_max q_max len : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base lvl0 subRoot rLeaf : ℕ)
    (scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h)))
    (LP : Finset (Fin len)) (idOf : Fin len → Fin (leafU (canonicalSchedule h)))
    (s₀ s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s₀`. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- The image `LP.image idOf` has exact cardinality `leafN P`. -/
  card_eq : (LP.image idOf).card = leafN (canonicalSchedule h)
  /-- Leaf `u`'s `leafSubBitOff` slice stores the `subsetEquiv` rank of `LP.image idOf`. -/
  subIdx_eq :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let uVal := subtreeBase P lvl0 subRoot P.depth + rLeaf
    readBitsAt tl.mm.streamBase (leafSubBitOff tl.leafStageEnv uVal) (leafSubBitsOf P) w s'.mem =
      (Cslib.BitString.subsetEquiv (leafU P) (leafN P) ⟨LP.image idOf, card_eq⟩).val
  /-- Every placed item `k ∈ LP` has field `f1` updated to its packed `DynamicMatching.matching`
  slot code and all other five fields unchanged. -/
  placed_eq :
    let P := canonicalSchedule h
    let buf := canonicalItemBuf h w base
    ∀ (k : Fin len) (hk : k ∈ LP),
      let b := DynamicMatching.matching scheme (LP.image idOf) card_eq.le
        ⟨idOf k, Finset.mem_image_of_mem idOf hk⟩
      readItemTuple buf s'.mem k.val =
        { readItemTuple buf s₀.mem k.val with
          f1 := packSlotCode (P.idBits lvl0 / 4) P.depth rLeaf b.val }
  /-- Every unplaced item `k ∉ LP` in `[0, len)` is unchanged. -/
  unplaced_eq :
    let buf := canonicalItemBuf h w base
    ∀ k : Fin len, k ∉ LP → readItemTuple buf s'.mem k.val = readItemTuple buf s₀.mem k.val
  /-- Every bitstream slice disjoint from both leaf `u`'s `leafSubBitOff` slice and the combined
  radix-plus-items span `[workRadixArrOffOf P, workSubtreeItemsOffOf P + len * stride)` is
  unchanged from `s₀.mem`. -/
  outside_eq :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let subOff := leafSubBitOff tl.leafStageEnv (subtreeBase P lvl0 subRoot P.depth + rLeaf)
    ∀ off width,
      (off + width ≤ subOff ∨ subOff + leafSubBitsOf P ≤ off) →
      (off + width ≤ workRadixArrOffOf P ∨
        workSubtreeItemsOffOf P + len * (6 * descFieldBits P + 1) ≤ off) →
      readBitsAt tl.mm.streamBase off width w s'.mem =
        readBitsAt tl.mm.streamBase off width w s₀.mem

/-- Raw canonical specification for `leafFinishGroupProg`: given `MinimapTablesRep`,
`ChooseTabRep`, and `leafN P` packed `(idOf k, k)` pairs for `k ∈ LP` in `workRadixArrOffOf P`,
establishes `LeafFinishGroupPre` and a `Memory.FramedTriple` of cost at most
`278 * P.nFloor P.depth + 4` over the pre-forest bitstream (no `TreeMemRep`, `SeedsAndDescReady`,
`LevelDescTableRep`, `ClmulTabRep`, or `V ≤ 2 ^ w`). -/
theorem leafFinishGroup_raw_spec
    {U V n R p_min q_min p_max q_max w base lvl0 subRoot len rLeaf : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme (leafU (canonicalSchedule h)) (leafN (canonicalSchedule h))}
    {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀)
    (htab : MinimapTablesRep (canonicalTreeLayout h w base).mm
      (leafX (canonicalSchedule h)) scheme s₀.mem)
    (hch : ChooseTabRep (canonicalTreeLayout h w base).mm (canonicalTreeLayout h w base).mmRep
      (chooseTabOffOf (canonicalSchedule h)) s₀.mem)
    (hlvl0_1 : 1 ≤ lvl0) (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (hu₀ : subRoot < (canonicalSchedule h).numNodes lvl0)
    (hlen : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hrLeaf : rLeaf < subtreeCount (canonicalSchedule h) lvl0 (canonicalSchedule h).depth)
    {LP : Finset (Fin len)} {idOf : Fin len → Fin (leafU (canonicalSchedule h))}
    (hLP_card : LP.card = leafN (canonicalSchedule h))
    (hid_inj : Set.InjOn idOf LP)
    (harr_init : ∀ c : Fin (leafN (canonicalSchedule h)),
      let k := LP.orderEmbOfFin hLP_card c
      readPairAt (canonicalTreeLayout h w base).mm.streamBase
        (workRadixArrOffOf (canonicalSchedule h))
        ((canonicalSchedule h).idBits (canonicalSchedule h).depth)
        (ptrBitsOf (canonicalSchedule h)) w s₀.mem c.val = ((idOf k).val, k.val)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let env := canonicalLeafGroupEnv h w base lvl0 subRoot
    LeafFinishGroupPre w (env, rLeaf) s₀ ∧
    Memory.FramedTriple w s₀ (leafFinishGroupProg (env, rLeaf)) (278 * P.nFloor P.depth + 4)
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      fun _ s' => LeafFinishGroupPost h w base lvl0 subRoot rLeaf scheme LP idOf s₀ s' := by
  intro P tl env
  have hctx := canonical_preForest_ctx h hU
  have hfc := canonical_leaf_finish_ctx (base := base) h hU hctx hfr hlvl0_1 hlvl0_d hu₀ hrLeaf
  have hSu : (LP.image idOf).card = leafN P := (Finset.card_image_of_injOn hid_inj).trans hLP_card
  let subF := Cslib.BitString.subsetEquiv (leafU P) (leafN P) ⟨LP.image idOf, hSu⟩
  let emb := LP.orderEmbOfFin hLP_card
  obtain ⟨hsr_pre, hsr_ft⟩ := leafSortRank_spec (w := w) (env := env.sortRankEnv)
    (mm := tl.mm) (l := tl.mmRep) hSu hfc.rv hwf₀ rfl rfl rfl rfl rfl hfc.sb_w hch
    hfc.elem_fbo (Or.inl hctx.elem_le_arr) (fun c => idOf (emb c)) (fun c => (emb c).val)
    (fun a b he => emb.injective (hid_inj (LP.orderEmbOfFin_mem _ a) (LP.orderEmbOfFin_mem _ b) he))
    (fun c => Finset.mem_image_of_mem idOf (LP.orderEmbOfFin_mem hLP_card c)) harr_init
  obtain ⟨subIdx, s₁, hr₁, hs₁, hsr_eq, -, hsub_eq, hp₁⟩ := hsr_ft.exists_eq
  change subIdx = subF.val at hsub_eq
  subst hsub_eq
  have hfr₁ := hfr.trans_eq hp₁.frontier_eq.symm
  obtain ⟨-, hse, -, -, hls⟩ := canonical_leaf_stage_bounds (base := base) h hU s₁ ⟨_, hfc.u_lt⟩
  have hsub_lt := (Nat.le_add_right _ _).trans_lt hse
  obtain ⟨⟨⟩, s₂, -, hs₂, hwr_eq, -, hs₂_def⟩ := (writeBitsAtGenProg_framedTriple (w := w)
    (totalBits := forestBitOffOf P) (a := ⟨env.ls.mm.streamBase,
      leafSubBitOff env.ls (env.baseU + rLeaf), env.ls.subBits, env.ls.mm.w⟩)
    (val := subF.val) rfl hfc.sb_w hsub_lt hp₁.wf hfr₁).exists_eq
  have hfr₂ : s₂.frontier = s₁.frontier := by rw [hs₂_def]
  have hwr_d (off wd : ℕ) (hd : leafSubBitOff env.ls (env.baseU + rLeaf) + leafSubBitsOf P ≤ off ∨
      off + wd ≤ leafSubBitOff env.ls (env.baseU + rLeaf)) :
      readBitsAt tl.mm.streamBase off wd w s₂.mem = readBitsAt tl.mm.streamBase off wd w s₁.mem :=
    hs₂_def ▸ readBitsAt_writeBitsAt_of_disjoint hctx.w_pos hd _ _
  have htab₂ := htab.congr fun _ _ _ hhi => (hwr_d _ _ (Or.inr (hhi.trans hfc.lkp_sub))).trans
    (hp₁.outside_eq _ _ (Or.inl (hhi.trans hfc.lkp_arr)))
  obtain ⟨τ, hmem₁, -⟩ := hp₁.perm_sorted
  let buf := (env.assignEnv rLeaf subF.val).buf
  obtain ⟨hasg_pre, hasg_ft⟩ := leafAssignLoop_spec (w := w) (buf := buf) (mm := tl.mm)
    (hctx.itemBuf_valid (hfr₁.trans_eq hfr₂.symm) hlen) (hs₂_def ▸ hp₁.wf.writeBitsAt hfc.sb_w _)
    rfl rfl htab₂ hfc.rv.keyBits_le hfc.rv.valBits_le hfc.arr_end_it
    (hfc.lkp_arr.trans hctx.arr_le_items) hLP_card hSu τ
    (fun i => Prod.ext ((hwr_d _ _ (Or.inl (hfc.sub_arr.trans (Nat.le_add_right _ _)))).trans
        (congrArg Prod.fst (hmem₁ i)))
      ((hwr_d _ _ (Or.inl (hfc.sub_arr.trans ((Nat.le_add_right _ _).trans
        (Nat.le_add_right _ _))))).trans (congrArg Prod.snd (hmem₁ i)))) hfc.code_lt
  have hitem₂ (k : Fin len) : readItemTuple buf s₂.mem k.val = readItemTuple buf s₀.mem k.val :=
    readItemTuple_congr fun _ _ hlo _ =>
      (hwr_d _ _ (Or.inl (hfc.sub_it.trans ((Nat.le_add_right _ _).trans hlo)))).trans
        (hp₁.outside_eq _ _ (Or.inr (hfc.cnt_it.trans ((Nat.le_add_right _ _).trans hlo))))
  refine ⟨?_, ?_⟩
  · dsimp only [LeafFinishGroupPre, LeafFinishGroupPreBody]
    rw [hs₁, hr₁, hs₂]
    exact ⟨hctx.fb_pos, hfc.id3_fit, hctx.fits_stride, hfc.u_fit, hsr_pre, hls,
      ⟨forestBitOffOf P, rfl, hctx.w_pos, hfc.sb_w, hsub_lt, hfr₁⟩, hasg_pre⟩
  · simp only [leafFinishGroupProg, leafSubBitOffGenProg_eq_pure, pure_bind]
    refine Memory.FramedTriple.mono
      (hsr_eq.call_eq subset_rfl (hwr_eq.call_eq subset_rfl hasg_ft)) hfc.cost_le
      fun _ _ hp₃ => ⟨hp₃.frontier_eq.trans (hfr₂.trans hp₁.frontier_eq), hp₃.wf, hSu,
        (hp₃.outside_eq _ _ (Or.inl hfc.sub_it)).trans (hs₂_def ▸ readBitsAt_writeBitsAt_self _ _ _
          _ _ (subF.isLt.trans_le ((Nat.le_succ _).trans (Nat.le_pow_clog Nat.one_lt_two _)))),
        fun k hk => (hp₃.placed_eq k hk).trans (hitem₂ k ▸ rfl),
        fun k hk => (hp₃.unplaced_eq k hk).trans (hitem₂ k),
        fun o d hs hw => (hp₃.outside_eq o d (hw.imp (·.trans hctx.arr_le_items) id)).trans
          ((hwr_d o d hs.symm).trans (hp₁.outside_eq o d
            (hw.imp id fun h2 => hfc.cnt_it.trans ((Nat.le_add_right _ _).trans h2))))⟩

/-! ## Section 3: Upward Coordinate Step and Waiting-List Push -/

/-- Compact `10`-word runtime context `(de, depth)` for `stepAndPushWaitProg` (reusing
`de.sc.streamBase`, `de.sc.w`, `de.descBaseOff`, and `de.descFieldBits` to construct
`WaitEnvParams` without storing duplicate words). -/
structure StepWaitCtx where
  /-- Descriptor-table lookup environment (`9` words). -/
  de : DescLookupEnv
  /-- Tree depth `P.depth`. -/
  depth : ℕ
  deriving DecidableEq

/-- Faithful `10`-word register encoding of `StepWaitCtx`. -/
word_enc_structure encStepWaitCtx : StepWaitCtx where
  de : encDescLookupEnv, depth : wordWords

instance : WordEncoding StepWaitCtx := ⟨10, encStepWaitCtx⟩

/-- Project the `10`-word `StepWaitCtx` from `tl : TreeLayout`. -/
@[expose] def stepWaitCtxOf (tl : TreeLayout) : StepWaitCtx :=
  ⟨descEnvOf tl, tl.dfs.depth⟩

/-- `14`-word runtime argument record `(sw, level, coord)` for `stepAndPushWaitProg`. -/
structure StepAndPushWaitArgs where
  /-- Upward-step and waiting-list context (`10` words). -/
  sw : StepWaitCtx
  /-- Current child level `j` (`2 ≤ j ≤ sw.depth`). -/
  level : ℕ
  /-- Current level-`j` coordinate (`3` words). -/
  coord : LevelCoordWord
  deriving DecidableEq

/-- Faithful `14`-word register encoding of `StepAndPushWaitArgs`. -/
word_enc_structure encStepAndPushWaitArgs : StepAndPushWaitArgs where
  sw : encStepWaitCtx, level : wordWords, coord : encLevelCoordWord

instance : WordEncoding StepAndPushWaitArgs := ⟨14, encStepAndPushWaitArgs⟩

/-- Invert `a.coord` from level `a.level` up to `a.level - 1` via `stepGlobalCoordInvGenProg`,
push `(a.coord.id, r.id)` onto the waiting list of node `(a.level, a.coord.node)`, and return the
parent coordinate `r`. -/
def stepAndPushWaitProg (a : StepAndPushWaitArgs) : Memory.Prog LevelCoordWord := do
  let r ← stepGlobalCoordInvGenProg ⟨a.sw.de, a.level - 1, a.coord⟩
  let wp : WaitEnvParams :=
    ⟨a.sw.de.sc.streamBase, a.sw.de.sc.w, a.sw.de.descBaseOff, a.sw.de.descFieldBits, a.sw.depth⟩
  let we ← buildNodeWaitEnvGenProg ((wp, a.level), a.coord.node)
  waitPushGenProg (we, (a.coord.id, r.id))
  pure r

/-- Non-exposed safety domain for `stepAndPushWaitProg` (enforcing `2 ≤ a.level ≤ a.sw.depth`),
discharged by `stepAndPushWait_seeds_spec`. -/
def StepAndPushWaitPre (w : ℕ) (a : StepAndPushWaitArgs) (s : Memory.State) : Prop :=
  let eArg : EdgeStepArg := ⟨a.sw.de, a.level - 1, a.coord⟩
  let s₁ := (Memory.spec 0).clientState s (stepGlobalCoordInvGenProg eArg)
  let r := (Memory.spec 0).clientResult s (stepGlobalCoordInvGenProg eArg)
  let wp : WaitEnvParams :=
    ⟨a.sw.de.sc.streamBase, a.sw.de.sc.w, a.sw.de.descBaseOff, a.sw.de.descFieldBits, a.sw.depth⟩
  let s₂ := (Memory.spec 0).clientState s₁ (buildNodeWaitEnvGenProg ((wp, a.level), a.coord.node))
  let we := (Memory.spec 0).clientResult s₁ (buildNodeWaitEnvGenProg ((wp, a.level), a.coord.node))
  2 ≤ a.level ∧ a.level ≤ a.sw.depth ∧
  StepGlobalCoordInvPre w eArg s ∧
  BuildNodeWaitEnvPre w ((wp, a.level), a.coord.node) s₁ ∧
  WaitPushPre w (we, (a.coord.id, r.id)) s₂

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`stepAndPushWaitProg`. -/
theorem realizes_stepAndPushWait :
    Realizes .exact stepAndPushWaitProg WordEncoding.encode WordEncoding.encode
      StepAndPushWaitPre (fun _ _ => 0) := by
  realize [realizes_stepGlobalCoordInvGen, realizes_buildNodeWaitEnvGen, realizes_waitPushGen]
  all_goals
    obtain ⟨h2, -, hsi, hbw, hwp⟩ := h
    have h1 : 1 ≤ d.level := Nat.le_of_succ_le h2
    assumption

/-- Every execution of `stepAndPushWaitProg` performs at least one memory operation. -/
theorem one_le_memoryCost_stepAndPushWait (a : StepAndPushWaitArgs) (s : Memory.State) :
    1 ≤ memoryCost (stepAndPushWaitProg a) s := by
  dsimp only [stepAndPushWaitProg]
  rw [memoryCost_bind']
  exact (memoryCost_stepGlobalCoordInv_pos _ s).trans (Nat.le_add_right _ _)

/-- Postcondition of `stepAndPushWait_seeds_spec`, extending `SeedsCoordPost` with the updated
waiting-list representation `wl'` at `(m + 1, cnext.node)` and disjoint-bitstream preservation. -/
structure StepAndPushWaitPost {U V n R p_min q_min p_max q_max m : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (seeds : (canonicalSchedule h).SeedAssignment)
    (cnext : (canonicalSchedule h).LevelCoord (m + 1))
    (cm : (canonicalSchedule h).LevelCoord m)
    (wl' : WaitingList ((canonicalSchedule h).idBits (m + 1))
      ((canonicalSchedule h).idBits m) ((canonicalSchedule h).waitCap (m + 1)))
    (s : Memory.State) (res : LevelCoordWord) (s' : Memory.State) : Prop extends
    SeedsCoordPost h w base seeds s ⟨cm.node.val, cm.id.val, cm.quot.val⟩ res s' where
  /-- Waiting list of `(m + 1, cnext.node)` represents `wl'`. -/
  wait_rep :
    WaitingListRep
      (nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase
        (m + 1) cnext.node.val) wl' s'.mem
  /-- Every bitstream slice disjoint from `(m + 1, cnext.node)`'s waiting-list slice is unchanged
  from `s.mem`. -/
  outside_eq :
    let we := nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase
      (m + 1) cnext.node.val
    ∀ off width, (off + width ≤ we.waitBitOff ∨ we.waitBitOff + waitSliceBits we ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s'.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s.mem

/-- Seed-only `Memory.FramedTriple` specification for `stepAndPushWaitProg` at child level `m + 1`
(`1 ≤ m < depth`), inverting `cnext` to `cm = (seeds.stepCoordEquiv h1 hm).symm cnext` and pushing
`(cnext.id, cm.id)` onto `wl` under `U ≤ 2 ^ w` and `SeedsAndDescReady` (no `TreeMemRep` or
`V ≤ 2 ^ w`). -/
theorem stepAndPushWait_seeds_spec
    {U V n R p_min q_min p_max q_max w base m : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hsd : SeedsAndDescReady h w base seeds s.mem)
    (h1 : 1 ≤ m) (hm : m < (canonicalSchedule h).depth)
    (cnext : (canonicalSchedule h).LevelCoord (m + 1))
    {wl : WaitingList ((canonicalSchedule h).idBits (m + 1))
      ((canonicalSchedule h).idBits m) ((canonicalSchedule h).waitCap (m + 1))}
    (hwl : WaitingListRep
      (nodeWaitEnv (canonicalSchedule h) w (canonicalTreeLayout h w base).mm.streamBase
        (m + 1) cnext.node.val) wl s.mem)
    (hwl_len : wl.entries.length + 1 ≤ (canonicalSchedule h).waitCap (m + 1))
    (hwl_fresh : cnext.id ∉ wl.dom) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let arg : StepAndPushWaitArgs :=
      ⟨stepWaitCtxOf tl, m + 1, ⟨cnext.node.val, cnext.id.val, cnext.quot.val⟩⟩
    let cm := (seeds.stepCoordEquiv h1 hm).symm cnext
    StepAndPushWaitPre w arg s ∧
    Memory.FramedTriple w s (stepAndPushWaitProg arg)
      (258 + (idCompressorCostBound P (m + 1) P.cap + routerRoundCostBound P m P.cap))
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (StepAndPushWaitPost h w base seeds cnext cm
        (wl.push cnext.id cm.id hwl_len hwl_fresh) s) := by
  intro P tl arg cm
  have hctx := canonical_preForest_ctx h hU
  have ro := canonical_region_order h
  have h2 : 2 ≤ m + 1 := Nat.succ_le_succ h1
  obtain ⟨hsi_pre, hsi_ft⟩ := stepGlobalCoordInv_seeds_spec hU hfr hwf hsd h1 hm cnext
  obtain ⟨r₁, s₁, hr₁, hs₁, hsi_eq, -, hp₁⟩ := hsi_ft.exists_eq
  have hr₁_eq : r₁ = ⟨cm.node.val, cm.id.val, cm.quot.val⟩ := hp₁.result_eq
  subst hr₁_eq
  have hsw_eq : (Memory.spec w).clientState s
      (stepGlobalCoordInvGenProg ⟨descEnvOf tl, m, ⟨cnext.node.val, cnext.id.val, cnext.quot.val⟩⟩)
      = s₁ := (clientState_width w _ s).trans hs₁
  have hst₁ : ∀ off wd, readBitsAt tl.mm.streamBase off wd w s₁.mem =
      readBitsAt tl.mm.streamBase off wd w s.mem :=
    hsw_eq ▸ readBitsAt_eq_of_below_stream hsi_ft (Nat.le_add_right _ _)
      ((congrArg Memory.State.frontier hsw_eq).trans hp₁.frontier_eq)
  have hfr₁ := hfr.trans_eq hp₁.frontier_eq.symm
  have hfr₁_f := canonical_forest_frontier hfr₁
  obtain ⟨hbw_pre, hbw_ft, hwe_wth⟩ :=
    buildNodeWaitEnv_raw_spec hU hfr₁_f hp₁.ready.descRep h2 hm cnext.node
  obtain ⟨we₁, s₂, hr₂, hs₂, -, -, hwe_eq, hs₂_eq⟩ := hbw_ft.exists_eq
  let we := nodeWaitEnv P w tl.mm.streamBase (m + 1) cnext.node.val
  have hwe_fbo : we.waitBitOff + waitSliceBits we < forestBitOffOf P :=
    hwe_wth.trans hctx.wth_lt_fbo
  have hwl₁ : WaitingListRep we wl s₁.mem := hwl.congr fun _ _ _ _ => hst₁ _ _
  obtain ⟨⟨⟩, s₃, -, -, hpush_eq, hmod₃, ⟨hfr₃, hwl₃, hout₃⟩, hwf₃⟩ :=
    (Memory.FramedTriple.wellFormed hp₁.wf
      (waitPush_framedTriple (w := w) (totalBits := forestBitOffOf P) (e := we)
        rfl hp₁.wf hwl₁ hwe_fbo hfr₁_f cnext.id cm.id hwl_len hwl_fresh)).exists_eq
  have halt_we : altSeedRegionOffOf P ≤ we.waitBitOff :=
    ro.alt_w.trans (waitSlice_bounds_canonical P w tl.mm.streamBase (m + 1) h2 hm cnext.node).1
  have hsd₃ := ready_of_preForest_mod hp₁.ready hU hfr₁ hmod₃ fun _ _ hhi =>
    hout₃ _ _ (Or.inl (hhi.trans halt_we))
  have hwp_def : (⟨(descEnvOf tl).sc.streamBase, (descEnvOf tl).sc.w, (descEnvOf tl).descBaseOff,
      (descEnvOf tl).descFieldBits, tl.dfs.depth⟩ : WaitEnvParams) = waitParamsOf tl := rfl
  refine ⟨?_, ?_⟩
  · dsimp only [StepAndPushWaitPre, arg, stepWaitCtxOf]
    rw [Nat.add_sub_cancel, hwp_def]
    dsimp only [tl]
    rw [hs₁, hr₁, hs₂, hs₂_eq, hr₂, hwe_eq]
    exact ⟨h2, hm, hsi_pre, hbw_pre, forestBitOffOf P, wl, rfl, cnext.id.isLt, cm.id.isLt,
      hwl_len, hwl₁, hwe_fbo, hctx.fit_fbo, hfr₁_f⟩
  · dsimp only [stepAndPushWaitProg, arg, stepWaitCtxOf]
    rw [Nat.add_sub_cancel, hwp_def]
    refine Memory.FramedTriple.mono
      (c := 96 + (idCompressorCostBound P (m + 1) P.cap + routerRoundCostBound P m P.cap) +
        (144 + (18 + 0))) ?_ (by omega) (fun _ _ => id)
    refine hsi_eq.call_eq Set.subset_union_left (hbw_ft.call_eq (Set.empty_subset _) ?_)
    refine hpush_eq.call_eq Set.subset_union_right (Memory.FramedTriple.pure ?_)
    exact ⟨⟨rfl, hfr₃.trans hp₁.frontier_eq, hwf₃, hsd₃⟩, hwl₃,
      fun off wd hd => (hout₃ off wd hd).trans (hst₁ off wd)⟩

/-! ## Section 4: Non-Vacuity Witnesses -/

private theorem exists_filled_strided {w sb off₀ k stride : ℕ} (hw : 0 < w)
    (hkw : k ≤ w) (hks : k ≤ stride) (s : Memory.State) (hwf : Memory.WellFormed w s)
    (f : ℕ → ℕ) (n : ℕ) (hf : ∀ i < n, f i < 2 ^ k) :
    ∃ t : Memory.State, t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      (∀ i < n, readBitsAt sb (off₀ + i * stride) k w t.mem = f i) ∧
      (∀ off wd, (∀ i < n, off₀ + i * stride + k ≤ off ∨ off + wd ≤ off₀ + i * stride) →
        readBitsAt sb off wd w t.mem = readBitsAt sb off wd w s.mem) := by
  induction n with
  | zero => exact ⟨s, rfl, hwf, fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
  | succ m ih =>
    obtain ⟨t, hfr, hwft, hrd, hout⟩ := ih fun i hi => hf i (Nat.lt_succ_of_lt hi)
    refine ⟨{ t with mem := writeBitsAt sb (off₀ + m * stride) k w t.mem (f m) },
      hfr, hwft.writeBitsAt hkw (f m), fun i hi => ?_, fun off wd hd => ?_⟩
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hlt | rfl
      · exact (readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by stride_omega)) _ _).trans
          (hrd i hlt)
      · exact readBitsAt_writeBitsAt_self _ _ _ _ _ (hf i (Nat.lt_succ_self i))
    · exact (readBitsAt_writeBitsAt_of_disjoint hw (hd m (Nat.lt_succ_self m)) _ _).trans
        (hout off wd fun i hi => hd i (Nat.lt_succ_of_lt hi))

private theorem exists_canonical_minimap_tables {U V n R p_min q_min p_max q_max w sb : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀)
    (hfr : sb + packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s₀.frontier) :
    let P := canonicalSchedule h
    let mm := canonicalMinimapEnv P w sb
    ∃ s : Memory.State, s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
      MinimapTablesRep mm (leafX P) (fun _ => Equiv.refl _) s.mem ∧
      ChooseTabRep mm (canonicalMinimapReplaceLayout P) (chooseTabOffOf P) s.mem := by
  intro P _
  have hctx := canonical_preForest_ctx h hU
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hn_u : leafN P ≤ leafU P := (P.nLow_le h1d le_rfl).2
  have h2id := (canonical_idBits_le_descFieldBits h h1d le_rfl).1.trans_le hU
  have hid1_w : P.idBits P.depth + 1 ≤ w :=
    ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp ((Nat.pow_succ' ..).symm ▸ h2id)).le
  let m := leafU P + leafN P
  have hm_pos : 0 < m := Nat.add_pos_left (Nat.two_pow_pos _) _
  have hm_le : m ≤ 2 ^ (P.idBits P.depth + 1) := by
    dsimp only [m, leafU] at hn_u ⊢
    rw [Nat.pow_succ']
    omega
  obtain ⟨s₁, hfr₁, hwf₁, hsch_rd, -⟩ := exists_filled_strided (sb := sb)
    (off₀ := schemeBitOffOf P) hctx.w_pos hid1_w le_rfl
    s₀ hwf₀ (fun idx => idx % m) (leafU P * m) (fun idx _ => (Nat.mod_lt idx hm_pos).trans_le hm_le)
  have hfr_d := (Nat.add_le_add_left (packedWords_mono
    ((Nat.le_add_right _ _).trans hctx.desc_le_fbo) le_rfl) _).trans (hfr.trans_eq hfr₁.symm)
  obtain ⟨_, s₂, -, -, -, -, hwf₂, hfr₂, htab₂, hch₂, -, -⟩ :=
    (initBaseSubtablesGenProg_ft (scheme := fun _ => Equiv.refl _)
      (canonicalMinimapBaseSubEnv_valid h hU hfr_d) hwf₁ fun i k => by
        have hi : i.val < leafU P := i.isLt
        have hk : k.val < m := k.isLt
        have heq := hsch_rd (i.val * m + k.val) (by stride_omega)
        rw [Nat.add_mul, Nat.mul_assoc, ← Nat.add_assoc, Nat.mul_add_mod_self_right,
          Nat.mod_eq_of_lt hk] at heq
        exact heq).exists_eq
  exact ⟨s₂, hfr₂.trans hfr₁, hwf₂, htab₂, hch₂⟩

/-- Unconditional closed witness at `U = 2 ^ (2 * L)` exercising `chooseTabOff_canonical_spec` and
`leafFinishGroup_raw_spec` (both safety domains and `Memory.FramedTriple`s) on identity-permutation
minimap tables and reverse-sorted leaf pairs `(leafN P - 1 - c, c)`, without `TreeMemRep`. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s : Memory.State)
      (idOf : Fin (leafN (canonicalSchedule h)) → Fin (leafU (canonicalSchedule h))),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let scheme : DynamicMatching.Scheme (leafU P) (leafN P) := fun _ => Equiv.refl _
      let cArg := (leafN P, canonicalMinimapReplaceLayout P)
      let env := canonicalLeafGroupEnv h w 0 1 0
      ChooseTabOffPre w cArg s ∧
      Memory.FramedTriple w s (chooseTabOffProg cArg) 0 ∅
        (fun r t => r = chooseTabOffOf P ∧ t = s) ∧
      LeafFinishGroupPre w (env, 0) s ∧
      Memory.FramedTriple w s (leafFinishGroupProg (env, 0)) (278 * P.nFloor P.depth + 4)
        (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
        (fun _ s' => LeafFinishGroupPost h w 0 1 0 0 scheme Finset.univ idOf s s') := by
  obtain ⟨L, h, s₀, -, -, hfr₀, hwf₀, -, -⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have hfr_f := canonical_forest_frontier hfr₀
  obtain ⟨s₂, hfr₂, hwf₂, htab₂, hch₂⟩ :=
    exists_canonical_minimap_tables (w := w) h le_rfl hwf₀ hfr_f
  have hfr₂_f := hfr_f.trans_eq hfr₂.symm
  have hctx := canonical_preForest_ctx (w := w) h le_rfl
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hfc := canonical_leaf_finish_ctx (w := w) (base := 0) (lvl0 := 1) (subRoot := 0)
    (rLeaf := 0) h le_rfl hctx hfr₂_f le_rfl h1d (P.numNodes_pos 1) (Nat.two_pow_pos _)
  have hn_u : leafN P ≤ leafU P := (P.nLow_le h1d le_rfl).2
  let idB := P.idBits P.depth
  let pb := ptrBitsOf P
  let nL := leafN P
  obtain ⟨s₃, hfr₃, hwf₃, hk_rd, hk_out⟩ := exists_filled_strided (sb := tl.mm.streamBase)
    (off₀ := workRadixArrOffOf P) (k := idB) (stride := idB + pb) hctx.w_pos hfc.rv.keyBits_le
    (Nat.le_add_right _ _) s₂ hwf₂ (fun c => nL - 1 - c) nL
    (fun c hc => lt_of_lt_of_le (by omega) hn_u)
  obtain ⟨s₄, hfr₄, hwf₄, hv_rd, hv_out⟩ := exists_filled_strided (sb := tl.mm.streamBase)
    (off₀ := workRadixArrOffOf P + idB) (k := pb) (stride := idB + pb) hctx.w_pos
    hfc.rv.valBits_le (Nat.le_add_left _ _) s₃ hwf₃ id nL (fun c hc => hc.trans hfc.rv.len_lt)
  have hpre : ∀ off wd, off + wd ≤ workRadixArrOffOf P →
      readBitsAt tl.mm.streamBase off wd w s₄.mem = readBitsAt tl.mm.streamBase off wd w s₂.mem :=
    fun _ _ hhi => (hv_out _ _ fun _ _ => Or.inr (hhi.trans
      ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))).trans
      (hk_out _ _ fun _ _ => Or.inr (hhi.trans (Nat.le_add_right _ _)))
  let idOf : Fin nL → Fin (leafU P) := fun c =>
    ⟨nL - 1 - c.val, (Nat.lt_of_le_of_lt (Nat.sub_le _ _)
      (Nat.sub_lt (Nat.zero_lt_of_lt c.isLt) Nat.one_pos)).trans_le hn_u⟩
  have hemb : (id : Fin nL → Fin nL) = Finset.univ.orderEmbOfFin (Finset.card_fin nL) :=
    Finset.orderEmbOfFin_unique _ (fun _ => Finset.mem_univ _) strictMono_id
  obtain ⟨hcp, hcf⟩ := chooseTabOff_canonical_spec (h := h) (w := w) le_rfl s₄
  obtain ⟨hfp, hff⟩ := leafFinishGroup_raw_spec (h := h) (w := w) (base := 0) (lvl0 := 1)
    (subRoot := 0) (rLeaf := 0) (LP := Finset.univ) (idOf := idOf) le_rfl
    (hfr₂_f.trans_eq (hfr₄.trans hfr₃).symm) hwf₄
    (htab₂.congr fun _ _ _ hhi => hpre _ _ (hhi.trans hfc.lkp_arr))
    (hch₂.congr fun _ _ _ hhi => hpre _ _ (hhi.trans hctx.elem_le_arr)) le_rfl h1d
    (P.numNodes_pos 1) hfc.n_wm (Nat.two_pow_pos _) (Finset.card_fin nL)
    (fun a _ b _ hab => Fin.ext (by
      have hv := congrArg Fin.val hab
      change nL - 1 - a.val = nL - 1 - b.val at hv
      have ha : a.val < nL := a.isLt
      have hb : b.val < nL := b.isLt
      omega))
    (fun c => by
      dsimp only [readPairAt]
      rw [← congrFun hemb c]
      refine Prod.ext ((hv_out (workRadixArrOffOf P + c.val * (idB + pb)) idB
        fun i _ => ?_).trans (hk_rd c.val c.isLt)) ?_
      · rcases Nat.lt_or_ge i c.val with hlt | hge
        · exact Or.inl (by stride_omega)
        · exact Or.inr (by stride_omega)
      · dsimp only
        rw [Nat.add_right_comm]
        exact hv_rd c.val c.isLt)
  exact ⟨L, h, s₄, idOf, hcp, hcf, hfp, hff⟩

/-- Unconditional closed witness at `U = 2 ^ (2 * L)` exercising `stepAndPushWait_seeds_spec` and
`one_le_memoryCost_stepAndPushWait` at every valid parent level `1 ≤ m < P.depth` (with
`4 ≤ P.depth`, covering both `m = 1` and `m = P.depth - 1`), without `TreeMemRep`. -/
private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (seeds : (canonicalSchedule h).SeedAssignment)
      (x : Fin (canonicalSchedule h).paddedUniv),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      4 ≤ P.depth ∧ ∀ (m : ℕ) (h1 : 1 ≤ m) (hm : m < P.depth),
        ∃ (s : Memory.State)
          (wl' : WaitingList (P.idBits (m + 1)) (P.idBits m) (P.waitCap (m + 1))),
          let cnext := seeds.levelCoordEquiv (m + 1) (Nat.succ_pos m) hm x
          let cm := (seeds.stepCoordEquiv h1 hm).symm cnext
          let arg : StepAndPushWaitArgs :=
            ⟨stepWaitCtxOf tl, m + 1, ⟨cnext.node.val, cnext.id.val, cnext.quot.val⟩⟩
          wl'.entries = [(cnext.id, cm.id)] ∧
          StepAndPushWaitPre w arg s ∧ 1 ≤ memoryCost (stepAndPushWaitProg arg) s ∧
          Memory.FramedTriple w s (stepAndPushWaitProg arg)
            (258 + (idCompressorCostBound P (m + 1) P.cap + routerRoundCostBound P m P.cap))
            (Set.Ico 0 (0 + scratchWords P w) ∪
              Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
            (StepAndPushWaitPost h w 0 seeds cnext cm wl' s) := by
  obtain ⟨L, h, s₀, hd4, -, hfr₀, hwf₀, hdesc₀, -⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have hinit := initClmulTabGenProg_framedTriple (w := w) (clmulBase := tl.dfs.sc.clmulBase)
    (b_tri := clmulChunkBits P.cap) hwf₀
    ((Nat.le_add_right _ _).trans (canonical_forest_frontier hfr₀))
  obtain ⟨hfr₁, hwf₁, hcl₁⟩ := hinit.post
  let s₁ := (Memory.spec w).clientState s₀ (initClmulTabGenProg (clmulChunkBits P.cap,
    clmulLayout tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w))
  have hdesc₁ := hdesc₀.congr fun _ _ _ =>
    readBitsAt_eq_of_below_stream hinit le_rfl hfr₁ _ _
  let seeds := extractAllSeeds P 0 tl.mm.streamBase P.cap w s₁.mem
  have hsd₁ : SeedsAndDescReady h w 0 seeds s₁.mem := ⟨hcl₁, hdesc₁, rfl⟩
  have hfr₁_t := hfr₀.trans_eq hfr₁.symm
  let x : Fin P.paddedUniv :=
    ⟨0, Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) P.quotOne_pos⟩
  refine ⟨L, h, seeds, x, hd4, fun m h1 hm => ?_⟩
  have h2 : 2 ≤ m + 1 := Nat.succ_le_succ h1
  let cnext := seeds.levelCoordEquiv (m + 1) (Nat.succ_pos m) hm x
  obtain ⟨-, hcw_ft⟩ := clearWaitRange_raw_spec (w := w) (baseU := cnext.node.val) (cnt := 1)
    le_rfl (canonical_forest_frontier hfr₁_t) hwf₁ hdesc₁ h2 hm cnext.node.isLt
  obtain ⟨⟨⟩, s₂, -, -, -, hmod₂, hp₂⟩ := hcw_ft.exists_eq
  have halt_we : altSeedRegionOffOf P ≤
      (nodeWaitEnv P w tl.mm.streamBase (m + 1) cnext.node.val).waitBitOff :=
    (canonical_region_order h).alt_w.trans
      (waitSlice_bounds_canonical P w tl.mm.streamBase (m + 1) h2 hm cnext.node).1
  have hsd₂ := ready_of_preForest_mod hsd₁ le_rfl hfr₁_t hmod₂ fun _ _ hhi =>
    hp₂.outside_eq _ _ (Or.inl (hhi.trans halt_we))
  let wl := WaitingList.empty (P.idBits (m + 1)) (P.idBits m) (P.waitCap (m + 1))
  have hwl_nil := wl.entries_eq_nil_iff_dom_empty.mpr WaitingList.dom_empty
  have hwl_len : wl.entries.length + 1 ≤ P.waitCap (m + 1) := by
    have hd : 1 ≤ P.delta (m + 1) := delta_pos_of_le_depth h hm
    rw [hwl_nil, List.length_nil]
    dsimp only [TreeSchedule.waitCap]
    omega
  have hwl_fr : cnext.id ∉ wl.dom := WaitingList.dom_empty ▸ Finset.notMem_empty _
  obtain ⟨hpre, hft⟩ := stepAndPushWait_seeds_spec (w := w) (wl := wl) le_rfl
    (hfr₁_t.trans_eq hp₂.frontier_eq.symm) hp₂.wf hsd₂ h1 hm cnext
    (hp₂.cleared 0 Nat.one_pos) hwl_len hwl_fr
  exact ⟨s₂, wl.push cnext.id ((seeds.stepCoordEquiv h1 hm).symm cnext).id hwl_len hwl_fr,
    by rw [WaitingList.entries_push, hwl_nil], hpre,
    one_le_memoryCost_stepAndPushWait _ s₂, hft⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild

end
