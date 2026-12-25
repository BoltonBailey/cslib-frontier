/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DeleteOps.NodeOps
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest.CoordStep
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest.SlotDecode
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild.Base
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout.Bounds
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopDensity
import CslibFrontier.Tactic.StrideOmega

/-!
# Subtree-Rehash Pre-Pass Primitives and Invariants (`SubtreePrePass.Base`)

Original formalization infrastructure toward `#5349` ([LiLiangYuZhou2024], `arXiv:2310.20536v1`,
Section 5.5, Algorithm 4). Provides the shared workspace-ordering bounds, narrow Word-RAM
primitives, coordinate-to-item emitter, emitted-prefix invariants, and static-region transport
lemmas used by the subtree-rehash pre-pass:

1. **Workspace ordering, item-buffer validity, and slot-code bounds**: bundles the seven canonical
   workspace and strict region-end inequalities complementing `Ops.RegionOrder` into
   `PrePassWorkOrder`, proves `ItemBufValid` for `SubtreeSample.canonicalItemBuf` under the
   pre-forest frontier, and derives descriptor-width and `w`-bit fit for canonical
   `ValPerm.packSlotCode` values (discharging `SubtreeRebuild.realizes_packSlotCodeGen`).
2. **External strict-ancestor table writer**: defines the non-exposed `writeExtEntryGenProg`
   (`cost ≤ 16`) writing a `SubtreeRebuild.ExtEntry` into `dec.extTabBitOff`, alongside
   `readExtEntry_congr`, `WriteExtEntryPre`, `realizes_writeExtEntryGen`, and
   `writeExtEntry_canonical_spec`.
3. **Narrow pre-pass helpers**: defines the non-exposed `checkDelMatchProg` (`cost ≤ 0`, 5-word
   `DelMatchArgs`), `stageLowValBitsProg` (`cost ≤ 4`, guarded write of `val &&& maskLv` into a
   leaf spillover slot's `valLowBitsOf h`-bit prefix), and `readWorkPathNarrowProg` (`cost ≤ 2`,
   6-word reader matching `DeleteOps.workPathBitOff`).
4. **Coordinate-to-item emitter and prefix invariants**: defines `EmitCoordEnv` (17 words),
   `EmitCoordArg` (5 words), `canonicalEmitCoordEnv`, and the non-exposed `emitCoordItemGenProg`
   (`cost ≤ 120 + idCompressorCostBound P ℓ₀ P.cap`), composing
   `SubtreeHarvest.coordToPrimAtGenProg` with `SubtreeSample.writeItemTupleGenProg`, together with
   `EmittedItemAt`, `EmittedRec`, and `EmitPrefixOk`.
5. **Static-region agreement and base-state transport**: defines `AgreesStaticWith` (preserving
   frontier, `Memory.WellFormed`, slices below `waitRegionOffOf P`, and slices in
   `[metaRegionOffOf P, workTmpHdrOffOf P)`), and transports `Ops.buildNodeInnerEnvGenProg`
   (`cost ≤ 48`) and `Layout.stageLeafHdrGenProg` (`cost ≤ 10`) from a `TreeMemRep` base state.

## Main definitions

* `SubtreePrePass.PrePassWorkOrder`: seven canonical workspace and strict region-end inequalities
  complementing `Ops.RegionOrder`.
* `SubtreePrePass.writeExtEntryGenProg`, `SubtreePrePass.WriteExtEntryPre`,
  `SubtreePrePass.WriteExtEntryPost`: non-exposed external-table record writer, its three-field
  safety precondition, and its framed postcondition.
* `SubtreePrePass.DelMatchArgs`, `SubtreePrePass.encDelMatchArgs`,
  `SubtreePrePass.checkDelMatchProg`: 5-word deletion-target comparison record, faithful register
  encoding, and non-exposed pure comparison program.
* `SubtreePrePass.stageLowValBitsProg`, `SubtreePrePass.StageLowValBitsPost`: non-exposed guarded
  low-value-bit writer and its framed postcondition.
* `SubtreePrePass.readWorkPathNarrowProg`, `SubtreePrePass.ReadWorkPathNarrowPre`: non-exposed
  6-word path-stack field reader and its four-field safety precondition.
* `SubtreePrePass.EmitCoordEnv`, `SubtreePrePass.encEmitCoordEnv`,
  `SubtreePrePass.EmitCoordArg`, `SubtreePrePass.encEmitCoordArg`,
  `SubtreePrePass.canonicalEmitCoordEnv`: 17-word emitter environment, 5-word per-item argument,
  their faithful register encodings, and canonical environment constructor.
* `SubtreePrePass.emitCoordItemGenProg`, `SubtreePrePass.EmitCoordItemPre`,
  `SubtreePrePass.EmittedItemAt`, `SubtreePrePass.EmitCoordItemPost`: non-exposed
  coordinate-to-item emitter, its two-field safety precondition, per-slot emitted-tuple invariant,
  and framed postcondition.
* `SubtreePrePass.EmittedRec`, `SubtreePrePass.EmitPrefixOk`: pure harvested-item record and
  prefix invariant over `SubtreeSample.canonicalItemBuf`.
* `SubtreePrePass.AgreesStaticWith`, `SubtreePrePass.StageLeafHdrPost`: static-region agreement
  relation relative to a base memory state and framed postcondition for `stageLeafHdr_of_base`.

## Main results

* `canonical_prePassWorkOrder`, `canonicalItemBuf_valid`, `packSlotCode_canonical_bounds`:
  canonical workspace ordering, pre-forest `ItemBufValid` certificate for `canonicalItemBuf`, and
  descriptor-width and word-fit bounds for `packSlotCode`.
* `readExtEntry_congr`, `realizes_writeExtEntryGen`, `writeExtEntry_canonical_spec`: slice
  congruence for `SubtreeRebuild.readExtEntry`, `Realizes .exact` (`work = 0`), and canonical
  pre-forest `Memory.FramedTriple` (`cost ≤ 16`) for `writeExtEntryGenProg`.
* `checkDelMatchProg_eq_pure`, `checkDelMatch_framedTriple`, `realizes_checkDelMatch`: pure
  equation, read-only `Memory.FramedTriple` (`cost ≤ 0`), and `Realizes .exact` (`work = 0`) for
  `checkDelMatchProg`.
* `clientState_stageLowValBitsProg`, `realizes_stageLowValBits`,
  `stageLowValBits_canonical_spec`: exact state equation, `Realizes .exact` (`work = 0`), and
  canonical full-bitstream `Memory.FramedTriple` (`cost ≤ 4`) for `stageLowValBitsProg`.
* `realizes_readWorkPathNarrow`, `readWorkPathNarrow_state_and_cost`,
  `readWorkPathNarrow_canonical_spec`: `Realizes .exact` (`work = 0`), exact `Memory.spec 0`
  state/cost/result equations, and canonical read-only `Memory.FramedTriple` (`cost ≤ 2`) for
  `readWorkPathNarrowProg`.
* `realizes_emitCoordItemGen`, `EmittedItemAt.congr`, `emitCoordItem_canonical_spec`:
  `Realizes .exact` (`work = 0`), per-slot slice congruence, and canonical `Memory.FramedTriple`
  (`cost ≤ 120 + idCompressorCostBound P ℓ₀ P.cap`) for `emitCoordItemGenProg`.
* `EmitPrefixOk.nil`, `EmitPrefixOk.congr`, `EmitPrefixOk.snoc`: empty-prefix, slice-congruence,
  and append rules for `EmitPrefixOk`.
* `AgreesStaticWith.refl`, `AgreesStaticWith.trans`, `buildNodeInnerEnv_of_base`,
  `stageLeafHdr_of_base`: reflexivity and transitivity of `AgreesStaticWith`, and transported
  `Memory.FramedTriple` specs for `buildNodeInnerEnvGenProg` (`cost ≤ 48`, read-only `∅`) and
  `stageLeafHdrGenProg` (`cost ≤ 10`, pre-forest frame).

## Implementation notes

* `SubtreeRebuild.ReadExtEntryPre` is non-exposed, so `writeExtEntryGenProg` states its own
  three-field `WriteExtEntryPre` reusing `Bitstream.BitAccessPre` on the fourth field.
* `readWorkPathNarrowProg` takes a `6`-word `BitAccess × (ℕ × ℕ)` instead of the `35`-word
  `DeleteOps.WorkPathFieldArgs` so pre-pass loops need not keep `NodeSubEnv` live in registers;
  `readWorkPathNarrow_canonical_spec` delegates its arithmetic directly to
  `DeleteOps.readWorkPathField_spec`.
* `EmittedItemAt` fixes `f2 = 0` at `ℓ₀ = 1` (stronger than `SubtreeSample.PrimTupAt`, which
  leaves `f2` unconstrained at `ℓ₀ = 1`) and avoids importing `SubtreeSample.ExecInv`.
* `emitCoordItem_canonical_spec` requires no `V ≤ 2 ^ w` bound (exact right shift is
  unconditionally bounded by its left operand, and `val_high_lt_descFieldBits` holds for all
  `val < V`). `stageLowValBits_canonical_spec` requires no `U ≤ 2 ^ w` or `val < V` bound.
* Section 6 records two unconditional closed `private example` witnesses built from
  `SubtreeHarvest.exists_canonical_desc_witness` (and
  `ClmulTabProg.initClmulTabGenProg_framedTriple` for `SeedsAndDescReady`, without assuming
  `TreeMemRep`), exercising Sections 1–4 and `AgreesStaticWith.refl`/`.trans` at both `ℓ₀ = 1` and
  `ℓ₀ = 2`. The transport theorems `buildNodeInnerEnv_of_base` and `stageLeafHdr_of_base` take a
  `TreeMemRep` hypothesis on `s_base` and are not instantiated by those witnesses.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ClmulTabProg
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DeleteOps
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsLevelDesc
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafMinimap
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootStorage
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeHarvest
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeRebuild
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.UpdateOps
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.ValPerm

/-! ## Section 1: Workspace Region Order, Item-Buffer Validity, and Slot-Code Bounds -/

private theorem readBitsAt_congr_ge {sb off width w : ℕ} {mem' mem : ℕ → ℕ}
    (heq : ∀ a, sb ≤ a → mem' a = mem a) :
    readBitsAt sb off width w mem' = readBitsAt sb off width w mem :=
  readBitSlice_congr (heq _ (Nat.le_add_right _ _))
    (heq _ ((Nat.le_add_right _ _).trans (Nat.le_succ _)))

private theorem wait_le_workTmpHdr {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    waitRegionOffOf (canonicalSchedule h) ≤ workTmpHdrOffOf (canonicalSchedule h) :=
  let r := canonical_region_order h
  r.w_m.trans (r.m_s3.trans (r.s3_l2.trans (r.l2_lsh.trans r.lsh_lt_wth.le)))

/-- Canonical workspace and strict region-end inequalities complementing `Ops.RegionOrder`
(which covers `mmLookupEndOff` through `workTmpHdrOffOf + leafHdrBits < forestBitOffOf`,
`forestBitOffOf ≤ payloadBaseOffOf ≤ leafSlotsBaseOffOf < layoutTotalBits`; note also that
`workTmpHdrOffOf P + leafHdrBits P = workPathOffOf P` holds definitionally). -/
structure PrePassWorkOrder {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : Prop where
  /-- Path-descriptor scratch stack ends at or before the primary radix-sort array. -/
  path_radix :
    workPathOffOf (canonicalSchedule h) +
      ((canonicalSchedule h).depth + 1) * (4 * descFieldBits (canonicalSchedule h)) ≤
      workRadixArrOffOf (canonicalSchedule h)
  /-- Primary radix-sort array starts at or before the packed subtree-items buffer. -/
  radix_items :
    workRadixArrOffOf (canonicalSchedule h) ≤ workSubtreeItemsOffOf (canonicalSchedule h)
  /-- Full packed subtree-items buffer ends at or before the bucket-count array. -/
  items_bucket :
    workSubtreeItemsOffOf (canonicalSchedule h) +
      workMaxSubtreeItems (canonicalSchedule h) * (6 * descFieldBits (canonicalSchedule h) + 1) ≤
      workBucketCntOffOf (canonicalSchedule h)
  /-- Bucket-count array starts at or before the external strict-ancestor slot table. -/
  bucket_ext :
    workBucketCntOffOf (canonicalSchedule h) ≤
      workRootOverflowSlotsOffOf (canonicalSchedule h)
  /-- External strict-ancestor slot table ends at or before the level-1 root forest. -/
  ext_forest :
    workRootOverflowSlotsOffOf (canonicalSchedule h) +
      workMaxSubtreeItems (canonicalSchedule h) * (4 * descFieldBits (canonicalSchedule h)) ≤
      forestBitOffOf (canonicalSchedule h)
  /-- Level-1 root forest starts strictly before the inner-node payload region. -/
  forest_lt_pay : forestBitOffOf (canonicalSchedule h) < payloadBaseOffOf h
  /-- Full leaf spillover-slot array ends strictly before `layoutTotalBits h`. -/
  leafSlots_lt_tb :
    leafSlotsBaseOffOf h +
      (canonicalSchedule h).numNodes (canonicalSchedule h).depth *
        (leafN (canonicalSchedule h) *
          Spillover.memBits (leafX (canonicalSchedule h)) (leafN (canonicalSchedule h))) <
      layoutTotalBits h

/-- Every `ValidRegime` satisfies `PrePassWorkOrder h`. -/
theorem canonical_prePassWorkOrder {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : PrePassWorkOrder h := by
  let P := canonicalSchedule h
  obtain ⟨hat, htc, -⟩ := workRadixArr_le_forest P
  have hpb_pos : 0 < Nat.clog 2 (P.cap + 2) := Nat.clog_pos Nat.one_lt_two (by omega)
  have hhdr_pos : 0 < 2 * P.numNodes 1 * Nat.clog 2 (P.cap + 2) :=
    Nat.mul_pos (Nat.mul_pos Nat.two_pos (P.numNodes_pos 1)) hpb_pos
  have hrf_pos : 0 < rootForestBits (canonicalRootForestEnv h 0 0 (forestBitOffOf P)) := by
    dsimp only [P] at hhdr_pos
    dsimp only [rootForestBits, rootForestMetaBits, rootHdrBits, canonicalRootForestEnv]
    omega
  exact
    { path_radix := le_rfl
      radix_items := hat.trans (htc.trans (Nat.le_add_right _ _))
      items_bucket := workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P le_rfl
      bucket_ext := by
        dsimp only [workRootOverflowSlotsOffOf, workRootOverflowCntOffOf, workBridgeSeedOffOf,
          workRootPrefOffOf]
        omega
      ext_forest := canonical_extTab_end_le_forest h
      forest_lt_pay := Nat.lt_add_of_pos_right hrf_pos
      leafSlots_lt_tb := Nat.lt_succ_self _ }

/-- `SubtreeSample.canonicalItemBuf` satisfies `ItemBufValid` inside the pre-forest prefix
`forestBitOffOf P` for every `cap ≤ workMaxSubtreeItems P` (no `V` bound required). -/
theorem canonicalItemBuf_valid {U V n R p_min q_min p_max q_max w base cap : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hcap : cap ≤ workMaxSubtreeItems (canonicalSchedule h)) :
    ItemBufValid w (forestBitOffOf (canonicalSchedule h)) cap (canonicalItemBuf h w base) s := by
  let P := canonicalSchedule h
  obtain ⟨hfb1, hfb_w⟩ := canonical_descFieldBits_bounds h hU
  obtain ⟨-, -, hfbo_U⟩ := forestBitOff_slack_and_lt h
  have hwo := canonical_prePassWorkOrder h
  have hbd : workSubtreeItemsOffOf P + cap * (6 * descFieldBits P + 1) ≤ forestBitOffOf P :=
    (workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P hcap).trans
      (hwo.bucket_ext.trans ((Nat.le_add_right _ _).trans hwo.ext_forest))
  exact ⟨rfl, hfb1, hfb_w, rfl, hbd, hfbo_U.trans_le hU, hfr⟩

/-- At any level `1 ≤ ℓ₀ ≤ depth`, a compact slot code with components below
`2 ^ (P.idBits ℓ₀ / 4)` fits in both a `descFieldBits P`-bit item field and a `w`-bit word
(discharging `SubtreeRebuild.realizes_packSlotCodeGen`). -/
theorem packSlotCode_canonical_bounds {U V n R p_min q_min p_max q_max w ℓ₀ ℓ r sl : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (hU : U ≤ 2 ^ w)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (hℓ : ℓ < 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4))
    (hr : r < 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4))
    (hsl : sl < 2 ^ ((canonicalSchedule h).idBits ℓ₀ / 4)) :
    let qB := (canonicalSchedule h).idBits ℓ₀ / 4
    packSlotCode qB ℓ r sl < 2 ^ descFieldBits (canonicalSchedule h) ∧
      Fits w (packSlotCode qB ℓ r sl) := by
  intro qB
  have hid := (canonical_idBits_le_descFieldBits h h1₀ hℓ₀).2
  have hfb_w := (canonical_descFieldBits_bounds h hU).2
  have h3 : 3 * qB ≤ descFieldBits (canonicalSchedule h) := by
    dsimp only [qB]
    omega
  have hlt_fb : packSlotCode qB ℓ r sl < 2 ^ descFieldBits (canonicalSchedule h) :=
    (packSlotCode_lt hℓ hr hsl).trans_le (Nat.pow_le_pow_right Nat.two_pos h3)
  exact ⟨hlt_fb, hlt_fb.trans_le (Nat.pow_le_pow_right Nat.two_pos hfb_w)⟩

/-! ## Section 2: External Strict-Ancestor Table Writer (`writeExtEntryGenProg`) -/

/-- Slice congruence for `SubtreeRebuild.readExtEntry` when all slices inside record `idx`'s
`4 * dec.descFieldBits`-bit span agree. -/
theorem readExtEntry_congr {dec : SlotDecodeCfg} {mem mem' : ℕ → ℕ} {idx : ℕ}
    (hframe : ∀ off width,
      dec.extTabBitOff + idx * (4 * dec.descFieldBits) ≤ off →
      off + width ≤ dec.extTabBitOff + (idx + 1) * (4 * dec.descFieldBits) →
      readBitsAt dec.streamBase off width dec.w mem' =
        readBitsAt dec.streamBase off width dec.w mem) :
    readExtEntry dec mem' idx = readExtEntry dec mem idx := by
  dsimp only [readExtEntry, readExtSlotLvl, readExtSlotIdx]
  have hsucc : (idx + 1) * (4 * dec.descFieldBits) =
      idx * (4 * dec.descFieldBits) + 4 * dec.descFieldBits := Nat.succ_mul idx _
  congr 1 <;> exact hframe _ _ (by omega) (by omega)

/-- Non-exposed parameter-free `Memory.Prog` writing `e : ExtEntry` into entry `idx` of `dec`'s
external strict-ancestor table (`cost ≤ 16`). -/
def writeExtEntryGenProg : (SlotDecodeCfg × ℕ) × ExtEntry → Memory.Prog Unit
  | ((dec, idx), e) => do
    let fb := dec.descFieldBits
    let b := dec.extTabBitOff + idx * (4 * fb)
    writeBitsAtGenProg (⟨dec.streamBase, b, fb, dec.w⟩, e.jExt)
    writeBitsAtGenProg (⟨dec.streamBase, b + fb, fb, dec.w⟩, e.sExt)
    writeBitsAtGenProg (⟨dec.streamBase, b + 2 * fb, fb, dec.w⟩, e.hasOld)
    writeBitsAtGenProg (⟨dec.streamBase, b + 3 * fb, fb, dec.w⟩, e.oldId1)

/-- Safety precondition for `writeExtEntryGenProg` (distinct from the non-exposed
`SubtreeRebuild.ReadExtEntryPre`, reusing `Bitstream.BitAccessPre` on the fourth field). -/
structure WriteExtEntryPre (w : ℕ) (dec : SlotDecodeCfg) (idx : ℕ) (s : Memory.State) : Prop where
  /-- Descriptor field width is positive, so `4 ≤ 4 * dec.descFieldBits`. -/
  fieldBits_pos : 1 ≤ dec.descFieldBits
  /-- Exclusive end offset of record `idx` fits in a `w`-bit word. -/
  fit_end : Fits w (dec.extTabBitOff + (idx + 1) * (4 * dec.descFieldBits))
  /-- Underlying bitstream access precondition on the fourth field of record `idx`. -/
  access : BitAccessPre w
    ⟨dec.streamBase, dec.extTabBitOff + idx * (4 * dec.descFieldBits) + 3 * dec.descFieldBits,
      dec.descFieldBits, dec.w⟩ s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`writeExtEntryGenProg`. -/
theorem realizes_writeExtEntryGen :
    Realizes .exact writeExtEntryGenProg WordEncoding.encode WordEncoding.encode
      (fun w ((dec, idx), _) s => WriteExtEntryPre w dec idx s) (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  all_goals
    rcases d with ⟨⟨dec, idx⟩, _⟩
    obtain ⟨hfb_pos, hfit, totalBits, hw_eq, hw_pos, hfb_w, hpos3, hfr⟩ := h
    rw [Nat.succ_mul] at hfit
    dsimp only at hw_eq hfb_w hpos3 hfr ⊢
    repeat rw [clientState_writeBitsAtGenProg]
    first
    | wram_omega
    | (dsimp only [BitAccessPre]
       exact ⟨totalBits, hw_eq, hw_pos, hfb_w, by omega, hfr⟩)

/-- Postcondition of `writeExtEntry_canonical_spec` after writing `e` into external-table entry
`idx`. -/
structure WriteExtEntryPost (w : ℕ) (dec : SlotDecodeCfg) (idx : ℕ) (e : ExtEntry)
    (s t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s`. -/
  frontier_eq : t.frontier = s.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- Entry `idx` reads back as `e`. -/
  read_eq : readExtEntry dec t.mem idx = e
  /-- Every bitstream slice disjoint from record `idx`'s `4 * dec.descFieldBits`-bit span is
  unchanged. -/
  outside_eq : ∀ off width,
    (off + width ≤ dec.extTabBitOff + idx * (4 * dec.descFieldBits) ∨
      dec.extTabBitOff + (idx + 1) * (4 * dec.descFieldBits) ≤ off) →
    readBitsAt dec.streamBase off width w t.mem = readBitsAt dec.streamBase off width w s.mem

private theorem writeExtEntry_framedTriple {w totalBits idx : ℕ} {dec : SlotDecodeCfg}
    {e : ExtEntry} {s : Memory.State}
    (hw_eq : dec.w = w) (hfb_w : dec.descFieldBits ≤ w)
    (hpos3 : dec.extTabBitOff + idx * (4 * dec.descFieldBits) + 3 * dec.descFieldBits < totalBits)
    (hwf : Memory.WellFormed w s)
    (hfr : dec.streamBase + packedWords totalBits 1 w ≤ s.frontier)
    (hj : e.jExt < 2 ^ dec.descFieldBits) (hs : e.sExt < 2 ^ dec.descFieldBits)
    (hho : e.hasOld < 2 ^ dec.descFieldBits) (hid : e.oldId1 < 2 ^ dec.descFieldBits) :
    Memory.FramedTriple w s (writeExtEntryGenProg ((dec, idx), e)) 16
      (Set.Ico dec.streamBase (dec.streamBase + packedWords totalBits 1 w))
      (fun _ t => WriteExtEntryPost w dec idx e s t) := by
  have hw : 0 < w := pos_of_packedWords_le hwf hfr
  subst hw_eq
  dsimp only [writeExtEntryGenProg]
  set sb := dec.streamBase
  set fb := dec.descFieldBits
  set b := dec.extTabBitOff + idx * (4 * fb)
  change b + 3 * fb < totalBits at hpos3
  have hwf1 := hwf.writeBitsAt (base := sb) (bitPos := b) hfb_w e.jExt
  have hwf2 := hwf1.writeBitsAt (base := sb) (bitPos := b + fb) hfb_w e.sExt
  have hwf3 := hwf2.writeBitsAt (base := sb) (bitPos := b + 2 * fb) hfb_w e.hasOld
  have h0 := writeBitsAtGenProg_framedTriple_unit (base := sb) (bitPos := b)
    (val := e.jExt) hfb_w (by omega) hwf hfr
  have h1 := writeBitsAtGenProg_framedTriple_unit (base := sb) (bitPos := b + fb)
    (val := e.sExt) hfb_w (by omega) hwf1 hfr
  have h2 := writeBitsAtGenProg_framedTriple_unit (base := sb) (bitPos := b + 2 * fb)
    (val := e.hasOld) hfb_w (by omega) hwf2 hfr
  have h3 := writeBitsAtGenProg_framedTriple_unit (base := sb) (bitPos := b + 3 * fb)
    (val := e.oldId1) hfb_w hpos3 hwf3 hfr
  framed_triple
  refine ⟨rfl, hwf3.writeBitsAt hfb_w e.oldId1, ?_, fun off wd hd => ?_⟩
  · dsimp only [readExtEntry, readExtSlotLvl, readExtSlotIdx]
    change ExtEntry.mk
      (readBitsAt sb b fb dec.w _) (readBitsAt sb (b + fb) fb dec.w _)
      (readBitsAt sb (b + 2 * fb) fb dec.w _) (readBitsAt sb (b + 3 * fb) fb dec.w _) = e
    cases e
    congr 1
    · iterate 3 rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega))]
      exact readBitsAt_writeBitsAt_self _ _ _ _ _ hj
    · iterate 2 rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega))]
      exact readBitsAt_writeBitsAt_self _ _ _ _ _ hs
    · rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega))]
      exact readBitsAt_writeBitsAt_self _ _ _ _ _ hho
    · exact readBitsAt_writeBitsAt_self _ _ _ _ _ hid
  · rw [Nat.succ_mul idx, ← Nat.add_assoc] at hd
    change off + wd ≤ b ∨ b + 4 * fb ≤ off at hd
    dsimp only
    change readBitsAt sb off wd dec.w _ = readBitsAt sb off wd dec.w s.mem
    iterate 4 rw [readBitsAt_writeBitsAt_of_disjoint hw (by omega)]

/-- Canonical specification for `writeExtEntryGenProg` on `mkCanonicalSlotDecodeCfg` (no `V` bound
or `SeedsAndDescReady` required): establishes `WriteExtEntryPre` and a pre-forest
`Memory.FramedTriple` (`cost ≤ 16`). Callers recover `SeedsAndDescReady` via
`SeedsAndDescReady.congr` and `UpdateOps.clmul_of_stream_modifies`. -/
theorem writeExtEntry_canonical_spec
    {U V n R p_min q_min p_max q_max w base ℓ₀ rootU1 subRoot idx : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hidx : idx < workMaxSubtreeItems (canonicalSchedule h))
    (e : ExtEntry)
    (hj : e.jExt < 2 ^ descFieldBits (canonicalSchedule h))
    (hs : e.sExt < 2 ^ descFieldBits (canonicalSchedule h))
    (hho : e.hasOld < 2 ^ descFieldBits (canonicalSchedule h))
    (hid : e.oldId1 < 2 ^ descFieldBits (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let dec := mkCanonicalSlotDecodeCfg h w base ℓ₀ rootU1 subRoot
    WriteExtEntryPre w dec idx s ∧
    Memory.FramedTriple w s (writeExtEntryGenProg ((dec, idx), e)) 16
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (fun _ t => WriteExtEntryPost w dec idx e s t) := by
  intro P tl dec
  obtain ⟨hfb1, hfb_w⟩ := canonical_descFieldBits_bounds h hU
  obtain ⟨-, -, hfbo_U⟩ := forestBitOff_slack_and_lt h
  have hmax : workRootOverflowSlotsOffOf P + workMaxSubtreeItems P * (4 * descFieldBits P) ≤
      forestBitOffOf P := canonical_extTab_end_le_forest h
  have hend : workRootOverflowSlotsOffOf P + (idx + 1) * (4 * descFieldBits P) ≤
      forestBitOffOf P := by stride_omega
  have hpos3 : workRootOverflowSlotsOffOf P + idx * (4 * descFieldBits P) + 3 * descFieldBits P <
      forestBitOffOf P := by
    rw [Nat.succ_mul idx] at hend
    change 1 ≤ descFieldBits P at hfb1
    omega
  exact ⟨⟨hfb1, hend.trans_lt (hfbo_U.trans_le hU),
      ⟨forestBitOffOf P, rfl, lt_of_lt_of_le hfb1 hfb_w, hfb_w, hpos3, hfr⟩⟩,
    writeExtEntry_framedTriple (w := w) (totalBits := forestBitOffOf P) (idx := idx) (dec := dec)
      (e := e) rfl hfb_w hpos3 hwf hfr hj hs hho hid⟩

/-! ## Section 3: Narrow Pre-Pass Helpers -/

/-- Five-word argument record for testing whether a scanned item matches the active-key deletion
target (`opMode = 2 ∧ node = delNode ∧ idVal = delId`). -/
structure DelMatchArgs where
  /-- Pre-pass operation mode (`2` indicates active-key deletion). -/
  opMode : ℕ
  /-- Node index of the scanned item. -/
  node : ℕ
  /-- Node index of the deletion target at the same level. -/
  delNode : ℕ
  /-- Key ID of the scanned item. -/
  idVal : ℕ
  /-- Key ID of the deletion target at the same level. -/
  delId : ℕ
  deriving DecidableEq

/-- Faithful `5`-word register encoding of `DelMatchArgs`. -/
word_enc_structure encDelMatchArgs : DelMatchArgs where
  opMode : wordWords, node : wordWords, delNode : wordWords, idVal : wordWords, delId : wordWords

instance : WordEncoding DelMatchArgs := ⟨5, encDelMatchArgs⟩

/-- Non-exposed pure `Memory.Prog` returning `1` when
`a.opMode = 2 ∧ a.node = a.delNode ∧ a.idVal = a.delId` and `0` otherwise (`cost ≤ 0`). -/
def checkDelMatchProg (a : DelMatchArgs) : Memory.Prog ℕ :=
  if a.opMode = 2 then
    if a.node = a.delNode then
      if a.idVal = a.delId then pure 1 else pure 0
    else pure 0
  else pure 0

/-- `checkDelMatchProg` reduces to a single `pure` indicator of the three-way deletion match. -/
theorem checkDelMatchProg_eq_pure (a : DelMatchArgs) :
    checkDelMatchProg a =
      pure (if a.opMode = 2 ∧ a.node = a.delNode ∧ a.idVal = a.delId then 1 else 0) := by
  dsimp only [checkDelMatchProg]
  by_cases hm : a.opMode = 2 <;> by_cases hn : a.node = a.delNode <;>
    by_cases hi : a.idVal = a.delId <;>
    simp only [hm, hn, hi, and_self, and_false, false_and, ↓reduceIte]

/-- Read-only `Memory.FramedTriple` specification (`cost ≤ 0`) for `checkDelMatchProg`. -/
theorem checkDelMatch_framedTriple {w : ℕ} (a : DelMatchArgs) (s : Memory.State) :
    Memory.FramedTriple w s (checkDelMatchProg a) 0 ∅ fun r t =>
      r = (if a.opMode = 2 ∧ a.node = a.delNode ∧ a.idVal = a.delId then 1 else 0) ∧ t = s := by
  rw [checkDelMatchProg_eq_pure]
  exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for `checkDelMatchProg`
whenever `2 ≤ w`. -/
theorem realizes_checkDelMatch :
    Realizes .exact checkDelMatchProg WordEncoding.encode WordEncoding.encode
      (fun w _ _ => 2 ≤ w) (fun _ _ => 0) := by
  realize
  all_goals
    have h4 : 4 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos h
    wram_omega

/-- Non-exposed parameter-free `Memory.Prog` writing `val &&& maskLv` into `a` when `a.width ≠ 0`,
and acting as a no-op when `a.width = 0` (`cost ≤ 4`). -/
def stageLowValBitsProg : BitAccess × (ℕ × ℕ) → Memory.Prog Unit
  | (a, (val, maskLv)) =>
    if a.width = 0 then pure ()
    else writeBitsAtGenProg (a, val &&& maskLv)

/-- Exact `Memory.spec 0` state equation for `stageLowValBitsProg`. -/
theorem clientState_stageLowValBitsProg (a : BitAccess) (val maskLv : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (stageLowValBitsProg (a, (val, maskLv))) =
      if a.width = 0 then s
      else { mem := writeBitsAt a.base a.bitPos a.width a.wordBits s.mem (val &&& maskLv),
             frontier := s.frontier } := by
  dsimp only [stageLowValBitsProg]
  by_cases h0 : a.width = 0
  · rw [ite_eq_left h0, ite_eq_left h0, StateTransitionSpec.clientState_pure]
  · rw [ite_eq_right h0, ite_eq_right h0, clientState_writeBitsAtGenProg]

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`stageLowValBitsProg`. -/
theorem realizes_stageLowValBits :
    Realizes .exact stageLowValBitsProg WordEncoding.encode WordEncoding.encode
      (fun w (a, _) s => a.width ≠ 0 → BitAccessPre w a s) (fun _ _ => 0) := by
  realize [realizes_writeBitsAtGen]
  rcases d with ⟨a, _, _⟩
  dsimp only at h ⊢
  exact h (by assumption)

/-- Postcondition of `stageLowValBits_canonical_spec` after staging the low `lv` bits of `val` at
`slotOff`. -/
structure StageLowValBitsPost (w streamBase slotOff lv val : ℕ)
    (s t : Memory.State) : Prop where
  /-- Memory frontier is unchanged from `s`. -/
  frontier_eq : t.frontier = s.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w t
  /-- The `lv`-bit prefix at `slotOff` reads back as `val % 2 ^ lv`. -/
  read_eq : readBitsAt streamBase slotOff lv w t.mem = val % 2 ^ lv
  /-- Every bitstream slice disjoint from `[slotOff, slotOff + lv)` is unchanged. -/
  outside_eq : ∀ off width,
    (off + width ≤ slotOff ∨ slotOff + lv ≤ off) →
    readBitsAt streamBase off width w t.mem = readBitsAt streamBase off width w s.mem

/-- Canonical specification for `stageLowValBitsProg` writing the low `valLowBitsOf h` bits of
`val` (masked with `2 ^ valLowBitsOf h - 1`) into leaf spillover slot `(leafIdx, bU)` (no
`U ≤ 2 ^ w`, `val < V`, or `SeedsAndDescReady` required): establishes `BitAccessPre` (hence the
guarded precondition of `realizes_stageLowValBits`) and a full-bitstream `Memory.FramedTriple`
(`cost ≤ 4`). -/
theorem stageLowValBits_canonical_spec
    {U V n R p_min q_min p_max q_max w base leafIdx bU : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s.frontier)
    (hwf : Memory.WellFormed w s)
    (hleaf : leafIdx < (canonicalSchedule h).numNodes (canonicalSchedule h).depth)
    (hbU : bU < leafN (canonicalSchedule h))
    (val : ℕ) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let slotOff := leafSlotsBaseOffOf h +
      (leafIdx * leafN P + bU) * Spillover.memBits (leafX P) (leafN P)
    let lv := valLowBitsOf h
    let a : BitAccess := ⟨tl.mm.streamBase, slotOff, lv, w⟩
    BitAccessPre w a s ∧
    Memory.FramedTriple w s (stageLowValBitsProg (a, (val, 2 ^ lv - 1))) 4
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
      (fun _ t => StageLowValBitsPost w tl.mm.streamBase slotOff lv val s t) := by
  intro P tl slotOff lv a
  have hfr_st : tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w ≤ s.frontier :=
    (canonical_streamBase_add_eq h).trans_le hfr
  have hw_pos : 0 < w := pos_of_packedWords_le hwf hfr_st
  have hlv_w : lv ≤ w := valLowBitsOf_le_w h hV
  have hslot_lt : slotOff < layoutTotalBits h :=
    (Nat.le_add_right _ _).trans_lt (leafSlot_bounds h hleaf hbU).2
  refine ⟨⟨layoutTotalBits h, rfl, hw_pos, hlv_w, hslot_lt, hfr_st⟩, ?_⟩
  dsimp only [stageLowValBitsProg]
  refine Memory.FramedTriple.ite (fun h0 => ?_) (fun _ => ?_)
  · have hlv0 : lv = 0 := h0
    refine Memory.FramedTriple.pure ⟨rfl, hwf, ?_, fun _ _ _ => rfl⟩
    have hlt := readBitsAt_lt tl.mm.streamBase slotOff 0 w s.mem
    rw [pow_zero] at hlt
    rw [hlv0, pow_zero, Nat.mod_one]
    omega
  · refine (writeBitsAtGenProg_framedTriple (totalBits := layoutTotalBits h) (a := a)
      (val := val &&& (2 ^ lv - 1)) rfl hlv_w hslot_lt hwf hfr_st).mono le_rfl ?_
    rintro ⟨⟩ t rfl
    refine ⟨rfl, hwf.writeBitsAt hlv_w _, ?_,
      fun _ _ hd => readBitsAt_writeBitsAt_of_disjoint hw_pos hd.symm _ _⟩
    dsimp only [a]
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.mod_lt _ (Nat.two_pow_pos _))

/-- Non-exposed `6`-word path-stack field reader: reads `a.width` bits at
`a.bitPos + (ℓ * 4 + fld) * a.width` without carrying the `35`-word
`DeleteOps.WorkPathFieldArgs` (`cost ≤ 2`). -/
def readWorkPathNarrowProg : BitAccess × (ℕ × ℕ) → Memory.Prog ℕ
  | (a, (ℓ, fld)) =>
    readBitsAtGenProg ⟨a.base, a.bitPos + (ℓ * 4 + fld) * a.width, a.width, a.wordBits⟩

/-- Safety precondition for `readWorkPathNarrowProg`. -/
structure ReadWorkPathNarrowPre (w : ℕ) (a : BitAccess) (ℓ fld : ℕ) (s : Memory.State) : Prop where
  /-- Word width holds the stride constant `4` (`4 < 2 ^ w`). -/
  three_le_w : 3 ≤ w
  /-- Field width is positive, bounding `ℓ * 4 + fld` by the computed bit offset. -/
  width_pos : 0 < a.width
  /-- Computed field bit offset fits in a `w`-bit word. -/
  fit_off : Fits w (a.bitPos + (ℓ * 4 + fld) * a.width)
  /-- Underlying bitstream access precondition on the addressed field. -/
  access : BitAccessPre w ⟨a.base, a.bitPos + (ℓ * 4 + fld) * a.width, a.width, a.wordBits⟩ s

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`readWorkPathNarrowProg`. -/
theorem realizes_readWorkPathNarrow :
    Realizes .exact readWorkPathNarrowProg WordEncoding.encode WordEncoding.encode
      (fun w (a, (ℓ, fld)) s => ReadWorkPathNarrowPre w a ℓ fld s) (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen]
  all_goals
    rcases d with ⟨a, ℓ, fld⟩
    obtain ⟨hw3, hwp, hfit, hacc⟩ := h
    have h8 : 8 ≤ 2 ^ w := Nat.pow_le_pow_right Nat.two_pos hw3
    have hidx : ℓ * 4 + fld ≤ (ℓ * 4 + fld) * a.width := Nat.le_mul_of_pos_right _ hwp
    first
    | exact hacc
    | wram_omega

/-- Exact `Memory.spec 0` state, `memoryCost`, and result equations for
`readWorkPathNarrowProg`. -/
theorem readWorkPathNarrow_state_and_cost (a : BitAccess) (ℓ fld : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (readWorkPathNarrowProg (a, (ℓ, fld))) = s ∧
    memoryCost (readWorkPathNarrowProg (a, (ℓ, fld))) s = 2 ∧
    (Memory.spec 0).clientResult s (readWorkPathNarrowProg (a, (ℓ, fld))) =
      readBitsAt a.base (a.bitPos + (ℓ * 4 + fld) * a.width) a.width a.wordBits s.mem :=
  ⟨clientState_readBitsAtGenProg _ s, memoryCost_readBitsAtGenProg _ s,
    clientResult_readBitsAtGenProg _ s⟩

/-- Canonical specification for `readWorkPathNarrowProg` (no `TreeMemRep` or `V` bound required),
reusing `DeleteOps.readWorkPathField_spec`: establishes `ReadWorkPathNarrowPre` and a read-only
`Memory.FramedTriple` (`cost ≤ 2`) returning the field at
`DeleteOps.workPathBitOff (nodeSubEnvOf tl) ℓ fld`. -/
theorem readWorkPathNarrow_canonical_spec {U V n R p_min q_min p_max q_max w base ℓ fld : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s.frontier)
    (hℓ : ℓ ≤ (canonicalSchedule h).depth) (hfld : fld < 4) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let wpHdr : BitAccess := ⟨tl.mm.streamBase, workPathOffOf P, tl.dfs.descFieldBits, w⟩
    ReadWorkPathNarrowPre w wpHdr ℓ fld s ∧
    Memory.FramedTriple w s (readWorkPathNarrowProg (wpHdr, (ℓ, fld))) 2 ∅ fun r t =>
      r = readBitsAt tl.mm.streamBase (workPathBitOff (nodeSubEnvOf tl) ℓ fld)
        (descFieldBits P) w s.mem ∧ t = s := by
  intro P tl wpHdr
  have hpre := (readWorkPathField_spec hU hfr hℓ hfld).1
  obtain ⟨totalBits, _, hw_pos, _, hlt, hfr'⟩ := hpre.access
  exact ⟨⟨hpre.three_le_w, hpre.fieldBits_pos, hpre.fit_off, hpre.access⟩,
    readBitsAtGenProg_framedTriple (w := w) (totalBits := totalBits)
      (a := ⟨tl.mm.streamBase, workPathOffOf P + (ℓ * 4 + fld) * tl.dfs.descFieldBits,
        tl.dfs.descFieldBits, w⟩) rfl hw_pos hlt hfr'⟩

/-! ## Section 4: Coordinate-to-Item Emitter and Prefix Invariants -/

/-- `17`-word runtime environment for `emitCoordItemGenProg` (`DescLookupEnv` [9] + `ItemBufEnv`
[5] + `lvl0`, `subRoot`, `valLowBits`). -/
structure EmitCoordEnv where
  /-- Level-descriptor and seed-evaluation environment (`descEnvOf tl`). -/
  de : DescLookupEnv
  /-- Packed subtree item-buffer environment (`canonicalItemBuf h w base`). -/
  buf : ItemBufEnv
  /-- Subtree root level `1 ≤ lvl0 ≤ depth`. -/
  lvl0 : ℕ
  /-- Subtree root node index `u₀.val`. -/
  subRoot : ℕ
  /-- Low-value bit width `valLowBitsOf h`. -/
  valLowBits : ℕ
  deriving DecidableEq

/-- Faithful `17`-word register encoding of `EmitCoordEnv`. -/
word_enc_structure encEmitCoordEnv : EmitCoordEnv where
  de : encDescLookupEnv,
  buf : encItemBufEnv,
  lvl0 : wordWords,
  subRoot : wordWords,
  valLowBits : wordWords

instance : WordEncoding EmitCoordEnv := ⟨17, encEmitCoordEnv⟩

/-- `5`-word per-item argument record for `emitCoordItemGenProg`. -/
structure EmitCoordArg where
  /-- Target record index in `buf` (`< workMaxSubtreeItems P`). -/
  emitIdx : ℕ
  /-- Level-`lvl0` key ID of the item. -/
  id0 : ℕ
  /-- Level-`lvl0` quotient of the item. -/
  quot0 : ℕ
  /-- Compact old slot code (`0` for fresh/popped sentinel, positive for an active slot). -/
  oldCode : ℕ
  /-- Full dictionary value of the item (`< V` in canonical calls). -/
  fullVal : ℕ
  deriving DecidableEq

/-- Faithful `5`-word register encoding of `EmitCoordArg`. -/
word_enc_structure encEmitCoordArg : EmitCoordArg where
  emitIdx : wordWords, id0 : wordWords, quot0 : wordWords, oldCode : wordWords, fullVal : wordWords

instance : WordEncoding EmitCoordArg := ⟨5, encEmitCoordArg⟩

/-- Canonical `EmitCoordEnv` for subtree `(ℓ₀, subRoot)` on `canonicalTreeLayout h w base`. -/
@[expose] def canonicalEmitCoordEnv {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ subRoot : ℕ) : EmitCoordEnv :=
  ⟨descEnvOf (canonicalTreeLayout h w base), canonicalItemBuf h w base, ℓ₀, subRoot,
    valLowBitsOf h⟩

/-- Non-exposed parameter-free `Memory.Prog` uncompressing a level-`env.lvl0` coordinate via
`SubtreeHarvest.coordToPrimAtGenProg`, writing the 6-field primitive item tuple
`⟨primL, primR, quotPrev, env.subRoot, a.oldCode, a.fullVal >>> env.valLowBits⟩` into record
`a.emitIdx` of `env.buf`, and returning `a.emitIdx + 1`
(`cost ≤ 120 + idCompressorCostBound P ℓ₀ P.cap` canonically). -/
def emitCoordItemGenProg : EmitCoordEnv × EmitCoordArg → Memory.Prog ℕ
  | (env, a) => do
    let pc ← coordToPrimAtGenProg ⟨env.de, env.lvl0, ⟨env.subRoot, a.id0, a.quot0⟩⟩
    writeItemTupleGenProg
      ((env.buf, a.emitIdx),
        ⟨pc.primL, pc.primR, pc.quotPrev, env.subRoot, a.oldCode, a.fullVal >>> env.valLowBits⟩)
    pure (a.emitIdx + 1)

/-- Safety precondition for `emitCoordItemGenProg`. Word-fit of `a.emitIdx + 1` follows from
`write_pre`, and exact right shift requires no bound on `env.valLowBits`. -/
structure EmitCoordItemPre (w : ℕ) (env : EmitCoordEnv) (a : EmitCoordArg)
    (s : Memory.State) : Prop where
  /-- Precondition for uncompressing the level-`env.lvl0` coordinate. -/
  coord_pre : CoordToPrimAtPre w ⟨env.de, env.lvl0, ⟨env.subRoot, a.id0, a.quot0⟩⟩ s
  /-- Item-buffer write precondition at `a.emitIdx` after `coordToPrimAtGenProg`. -/
  write_pre : ReadItemTuplePre w (env.buf, a.emitIdx)
    ((Memory.spec 0).clientState s
      (coordToPrimAtGenProg ⟨env.de, env.lvl0, ⟨env.subRoot, a.id0, a.quot0⟩⟩))

/-- Uniform parameter-free `Realizes .exact` certificate (`work = 0`) for
`emitCoordItemGenProg`. -/
theorem realizes_emitCoordItemGen :
    Realizes .exact emitCoordItemGenProg WordEncoding.encode WordEncoding.encode
      (fun w (env, a) s => EmitCoordItemPre w env a s) (fun _ _ => 0) := by
  realize [realizes_coordToPrimAtGen, realizes_writeItemTupleGen]
  all_goals
    rcases d with ⟨env, a⟩
    obtain ⟨hcp, hwr⟩ := h
    first
    | exact hcp
    | exact hwr
    | (obtain ⟨_, _, _, _, hst, hbd, hfit, _⟩ := hwr
       dsimp only at hst hbd
       have hle : a.emitIdx + 1 ≤ (a.emitIdx + 1) * env.buf.stride :=
         Nat.le_mul_of_pos_right _ (by omega)
       wram_omega)

/-- Per-slot invariant asserting that key `x` routes to `u₀` at level `ℓ₀` and record `idx` of
`canonicalItemBuf h w base` stores its 6-field primitive tuple with tag pair
`(code, val.val >>> valLowBitsOf h)`. Fixes `f2 = 0` at `ℓ₀ = 1` (stronger than
`SubtreeSample.PrimTupAt`, which leaves `f2` unconstrained when `¬ 1 < ℓ₀`). -/
structure EmittedItemAt {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (seeds : (canonicalSchedule h).SeedAssignment)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (mem : ℕ → ℕ) (idx : ℕ)
    (x : Fin (canonicalSchedule h).paddedUniv) (code : ℕ)
    (val : Fin (canonicalSchedule h).valBound) : Prop where
  /-- Key `x` routes to `u₀` at level `ℓ₀` under `seeds`. -/
  node_eq : seeds.nodeAt ℓ₀ hℓ₀ x = u₀
  /-- Record `idx` stores the exact 6-field primitive tuple for `(x, code, val)`. -/
  tuple_eq :
    readItemTuple (canonicalItemBuf h w base) mem idx =
      ⟨primXL (seeds.primCoordAt ℓ₀ hℓ₀ x).2,
        primXR (seeds.primCoordAt ℓ₀ hℓ₀ x).2,
        if h1lt : 1 < ℓ₀ then
          (seeds.quotAt (ℓ₀ - 1) (Nat.le_sub_one_of_lt h1lt) ((Nat.sub_le ℓ₀ 1).trans hℓ₀) x).val
        else 0,
        u₀.val, code, val.val >>> valLowBitsOf h⟩

/-- Slice congruence for `EmittedItemAt` when all slices in
`[itemSlotBitOff buf idx, itemDoneBitOff buf idx)` agree. -/
theorem EmittedItemAt.congr
    {U V n R p_min q_min p_max q_max w base ℓ₀ idx code : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {mem mem' : ℕ → ℕ} {x : Fin (canonicalSchedule h).paddedUniv}
    {val : Fin (canonicalSchedule h).valBound}
    (hem : EmittedItemAt h w base ℓ₀ hℓ₀ seeds u₀ mem idx x code val)
    (hframe : ∀ off width,
      let buf := canonicalItemBuf h w base
      itemSlotBitOff buf idx ≤ off → off + width ≤ itemDoneBitOff buf idx →
      readBitsAt buf.streamBase off width w mem' = readBitsAt buf.streamBase off width w mem) :
    EmittedItemAt h w base ℓ₀ hℓ₀ seeds u₀ mem' idx x code val :=
  ⟨hem.node_eq, (readItemTuple_congr hframe).trans hem.tuple_eq⟩

private theorem emittedTuple_ltPow {U V n R p_min q_min p_max q_max ℓ₀ code : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment}
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (x : Fin (canonicalSchedule h).paddedUniv)
    (val : Fin (canonicalSchedule h).valBound)
    (hcode_fb : code < 2 ^ descFieldBits (canonicalSchedule h)) :
    let p := (seeds.primCoordAt ℓ₀ hℓ₀ x).2
    let qPrev := if h1lt : 1 < ℓ₀ then
      (seeds.quotAt (ℓ₀ - 1) (Nat.le_sub_one_of_lt h1lt) ((Nat.sub_le ℓ₀ 1).trans hℓ₀) x).val
    else 0
    ItemTuple.ltPow ⟨primXL p, primXR p, qPrev, u₀.val, code, val.val >>> valLowBitsOf h⟩
      (descFieldBits (canonicalSchedule h)) := by
  intro p qPrev
  let P := canonicalSchedule h
  have hU_pow : U ≤ 2 ^ descFieldBits P :=
    (canonicalSchedule_univ h).symm.trans_le (Nat.le_pow_clog Nat.one_lt_two P.univ)
  obtain ⟨_, hxR_bd⟩ := canonical_quot_and_xR_bounds h hU_pow h1₀ hℓ₀
  refine ⟨?_, (hxR_bd ⟨primXR p, primXR_lt h1₀ p⟩).1, ?_, ?_, hcode_fb,
    val_high_lt_descFieldBits h (val.isLt.trans_eq (canonicalSchedule_valBound h))⟩
  · exact (primXL_lt h1₀ p).trans_le
      (Nat.pow_le_pow_right Nat.two_pos (canonical_idBits_le_descFieldBits h h1₀ hℓ₀).2)
  · dsimp only [qPrev]
    split_ifs with h1lt
    · obtain ⟨hq_bd, _⟩ := canonical_quot_and_xR_bounds h hU_pow
        (Nat.le_sub_one_of_lt h1lt) ((Nat.sub_le ℓ₀ 1).trans hℓ₀)
      exact (hq_bd _).1
    · exact Nat.two_pow_pos _
  · have hu_n : u₀.val < n :=
      (u₀.isLt.trans_le (P.numNodes_le_cap hℓ₀)).trans_eq (canonicalSchedule_cap h)
    exact (hu_n.trans_le ((Nat.le_mul_of_pos_left n Nat.two_pos).trans
      h.two_mul_n_le_univ)).trans_le hU_pow

/-- Postcondition of `emitCoordItem_canonical_spec` after emitting `(x, code, val)` into item
record `emitIdx`. -/
structure EmitCoordItemPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (seeds : (canonicalSchedule h).SeedAssignment)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (s₀ : Memory.State) (emitIdx : ℕ)
    (x : Fin (canonicalSchedule h).paddedUniv) (code : ℕ)
    (val : Fin (canonicalSchedule h).valBound)
    (res : ℕ) (s' : Memory.State) : Prop where
  /-- Returned index is `emitIdx + 1`, frontier and `Memory.WellFormed w` hold, and
  `SeedsAndDescReady` is preserved. -/
  coord : SeedsCoordPost h w base seeds s₀ (emitIdx + 1) res s'
  /-- Item record `emitIdx` stores the encoded primitive tuple for `(x, code, val)`. -/
  emitted : EmittedItemAt h w base ℓ₀ hℓ₀ seeds u₀ s'.mem emitIdx x code val
  /-- Every bitstream slice disjoint from `[itemSlotBitOff buf emitIdx, itemDoneBitOff buf emitIdx)`
  is unchanged from `s₀`. -/
  outside_eq : ∀ off width,
    let buf := canonicalItemBuf h w base
    (off + width ≤ itemSlotBitOff buf emitIdx ∨ itemDoneBitOff buf emitIdx ≤ off) →
    readBitsAt buf.streamBase off width w s'.mem = readBitsAt buf.streamBase off width w s₀.mem

/-- Canonical specification for `emitCoordItemGenProg` (no `TreeMemRep` or `V ≤ 2 ^ w` bound
required): establishes `EmitCoordItemPre` and a `Memory.FramedTriple`
(`cost ≤ 120 + idCompressorCostBound P ℓ₀ P.cap`) confined to the scratch block union the
pre-forest bitstream block. -/
theorem emitCoordItem_canonical_spec
    {U V n R p_min q_min p_max q_max w base ℓ₀ emitIdx code : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {seeds : (canonicalSchedule h).SeedAssignment} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀)
    (hsd₀ : SeedsAndDescReady h w base seeds s₀.mem)
    (h1₀ : 1 ≤ ℓ₀) (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {x : Fin (canonicalSchedule h).paddedUniv} (hx_node : seeds.nodeAt ℓ₀ hℓ₀ x = u₀)
    (val : Fin (canonicalSchedule h).valBound)
    (hcode_fb : code < 2 ^ descFieldBits (canonicalSchedule h))
    (hemit : emitIdx < workMaxSubtreeItems (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let emitEnv := canonicalEmitCoordEnv h w base ℓ₀ u₀.val
    let c0 := seeds.levelCoordEquiv ℓ₀ h1₀ hℓ₀ x
    let arg : EmitCoordArg := ⟨emitIdx, c0.id.val, c0.quot.val, code, val.val⟩
    EmitCoordItemPre w emitEnv arg s₀ ∧
    Memory.FramedTriple w s₀ (emitCoordItemGenProg (emitEnv, arg))
      (120 + idCompressorCostBound P ℓ₀ P.cap)
      (Set.Ico base (base + scratchWords P w) ∪
        Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (EmitCoordItemPost h w base ℓ₀ hℓ₀ seeds u₀ s₀ emitIdx x code val) := by
  intro P tl emitEnv c0 arg
  let buf := canonicalItemBuf h w base
  have hnode : (seeds.levelCoordEquiv ℓ₀ h1₀ hℓ₀ x).node.val = u₀.val :=
    congrArg Fin.val ((seeds.levelCoordEquiv_node h1₀ hℓ₀ x).trans hx_node)
  obtain ⟨hcp_pre, hcp_ft⟩ := coordToPrimAt_seeds_spec hU hfr hwf₀ hsd₀ h1₀ hℓ₀ x
  rw [hnode] at hcp_pre hcp_ft
  let p_cp := coordToPrimAtGenProg ⟨descEnvOf tl, ℓ₀, ⟨u₀.val, c0.id.val, c0.quot.val⟩⟩
  obtain ⟨r₁, s₁, _, hs₁, hcp_eq, _, hpost₁⟩ := hcp_ft.exists_eq
  have hs₁_w : (Memory.spec w).clientState s₀ p_cp = s₁ := (clientState_width w p_cp s₀).trans hs₁
  have hfr₁ : base + totalSpaceWords h w ≤ s₁.frontier := hfr.trans_eq hpost₁.frontier_eq.symm
  have hfr₁_f := canonical_forest_frontier hfr₁
  have hv₁ := canonicalItemBuf_valid (cap := emitIdx + 1) hU hfr₁_f hemit
  have ⟨hew, _, hfb_w, hst, hbd, _, _⟩ := hv₁
  have hlt := emittedTuple_ltPow (seeds := seeds) h1₀ hℓ₀ u₀ x val hcode_fb
  have hwr_ft := writeItemTupleGenProg_framedTriple hew hfb_w hst hbd hpost₁.wf hfr₁_f hlt
  obtain ⟨⟨⟩, s₂, _, _, hwr_eq, hmod₂, _, hfr₂, hwf₂, hrd₂, hout₂⟩ := hwr_ft.exists_eq
  have hsb_ge : base + scratchWords P w ≤ tl.mm.streamBase := Nat.le_add_right _ _
  have hmem₁ : ∀ a, tl.mm.streamBase ≤ a → s₁.mem a = s₀.mem a := fun a ha => by
    rw [← hs₁_w]
    exact hcp_ft.mem_eq_of_frontier_eq hcp_ft.post.frontier_eq a fun haS =>
      Nat.not_le.mpr ((Set.mem_Ico.mp haS).2.trans_le hsb_ge) ha
  have hout : ∀ off wd,
      (off + wd ≤ itemSlotBitOff buf emitIdx ∨ itemDoneBitOff buf emitIdx ≤ off) →
      readBitsAt buf.streamBase off wd w s₂.mem = readBitsAt buf.streamBase off wd w s₀.mem :=
    fun off wd hd => (hout₂ off wd hd).trans (readBitsAt_congr_ge hmem₁)
  obtain ⟨-, -, haw, hwa⟩ := seedRegion_le_waitRegion P
  have halt_slot : altSeedRegionOffOf P ≤ itemSlotBitOff buf emitIdx :=
    haw.trans (hwa.trans ((canonical_prePassWorkOrder h).radix_items.trans (Nat.le_add_right _ _)))
  have hsd₂ : SeedsAndDescReady h w base seeds s₂.mem :=
    hpost₁.ready.congr hU (clmul_of_stream_modifies hU hfr₁ hpost₁.ready.clmulRep hmod₂)
      fun off wd hhi => hout₂ off wd (Or.inl (hhi.trans halt_slot))
  refine ⟨⟨hcp_pre, ?_⟩, ?_⟩
  · change ReadItemTuplePre w (buf, emitIdx) ((Memory.spec 0).clientState s₀ p_cp)
    rw [← clientState_width w p_cp s₀, hs₁_w]
    exact ⟨forestBitOffOf P, hv₁⟩
  · let S := Set.Ico base (base + scratchWords P w) ∪
      Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w)
    have hcp_S := hcp_eq.frame_mono (S' := S) Set.subset_union_left
    have hwr_S := hwr_eq.frame_mono (S' := S) Set.subset_union_right
    clear hcp_eq hwr_eq hcp_ft hwr_ft
    rw [hpost₁.result_eq] at hcp_S
    dsimp only [emitCoordItemGenProg, emitEnv, canonicalEmitCoordEnv, arg, P, tl, c0]
    framed_triple
    exact ⟨⟨rfl, hfr₂.trans hpost₁.frontier_eq, hwf₂, hsd₂⟩, ⟨hx_node, hrd₂⟩, hout⟩

/-- Pure record describing one harvested item appended to the subtree item buffer. -/
structure EmittedRec (P : TreeSchedule) where
  /-- Harvested key in `Fin P.paddedUniv`. -/
  key : Fin P.paddedUniv
  /-- Packed old value-slot code. -/
  code : ℕ
  /-- Full dictionary value in `Fin P.valBound`. -/
  val : Fin P.valBound
  deriving DecidableEq

/-- Prefix invariant asserting that slots `0, …, acc.length - 1` of `canonicalItemBuf h w base`
satisfy `EmittedItemAt` for the corresponding entries of `acc`. -/
@[expose] def EmitPrefixOk {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base ℓ₀ : ℕ)
    (hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth)
    (seeds : (canonicalSchedule h).SeedAssignment)
    (u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀))
    (mem : ℕ → ℕ) (acc : List (EmittedRec (canonicalSchedule h))) : Prop :=
  ∀ i (hi : i < acc.length),
    EmittedItemAt h w base ℓ₀ hℓ₀ seeds u₀ mem i
      (acc[i]'hi).key (acc[i]'hi).code (acc[i]'hi).val

/-- The empty list satisfies `EmitPrefixOk` in every memory. -/
theorem EmitPrefixOk.nil {U V n R p_min q_min p_max q_max w base ℓ₀ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)} {mem : ℕ → ℕ} :
    EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ mem [] :=
  fun _ hi => nomatch hi

/-- Slice congruence for `EmitPrefixOk` when all slices in
`[buf.itemsBitOff, itemSlotBitOff buf acc.length)` agree. -/
theorem EmitPrefixOk.congr {U V n R p_min q_min p_max q_max w base ℓ₀ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {mem mem' : ℕ → ℕ} {acc : List (EmittedRec (canonicalSchedule h))}
    (hok : EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ mem acc)
    (hframe : ∀ off width,
      let buf := canonicalItemBuf h w base
      buf.itemsBitOff ≤ off → off + width ≤ itemSlotBitOff buf acc.length →
      readBitsAt buf.streamBase off width w mem' = readBitsAt buf.streamBase off width w mem) :
    EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ mem' acc := by
  intro i hi
  refine (hok i hi).congr fun off width hlo hhi => hframe off width ?_ ?_
  · exact (Nat.le_add_right _ _).trans hlo
  · dsimp only [itemDoneBitOff, itemSlotBitOff, canonicalItemBuf] at hhi ⊢
    stride_omega

/-- Append rule for `EmitPrefixOk`: preserving the existing prefix
`[buf.itemsBitOff, itemSlotBitOff buf acc.length)` and establishing `EmittedItemAt` for `r` at
`acc.length` yields `EmitPrefixOk` for `acc ++ [r]`. -/
theorem EmitPrefixOk.snoc {U V n R p_min q_min p_max q_max w base ℓ₀ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {hℓ₀ : ℓ₀ ≤ (canonicalSchedule h).depth}
    {seeds : (canonicalSchedule h).SeedAssignment}
    {u₀ : Fin ((canonicalSchedule h).numNodes ℓ₀)}
    {mem mem' : ℕ → ℕ} {acc : List (EmittedRec (canonicalSchedule h))}
    {r : EmittedRec (canonicalSchedule h)}
    (hok : EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ mem acc)
    (hframe : ∀ off width,
      let buf := canonicalItemBuf h w base
      buf.itemsBitOff ≤ off → off + width ≤ itemSlotBitOff buf acc.length →
      readBitsAt buf.streamBase off width w mem' = readBitsAt buf.streamBase off width w mem)
    (hlast : EmittedItemAt h w base ℓ₀ hℓ₀ seeds u₀ mem' acc.length r.key r.code r.val) :
    EmitPrefixOk h w base ℓ₀ hℓ₀ seeds u₀ mem' (acc ++ [r]) := by
  intro i hi
  by_cases hlt : i < acc.length
  · simp only [List.getElem_append_left hlt]
    exact hok.congr hframe i hlt
  · have heq : i = acc.length := by
      rw [List.length_append, List.length_singleton] at hi
      omega
    subst heq
    simpa only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero] using hlast

/-! ## Section 5: Static-Region Agreement and Base-State Transport -/

/-- Agreement of a well-formed pre-pass state `s` with a base state `s_base` on frontier, all
bitstream slices below `waitRegionOffOf P`, and all metadata/leaf-header slices in
`[metaRegionOffOf P, workTmpHdrOffOf P)` (leaving waiting lists, workspace, and post-forest
storage free to evolve). -/
structure AgreesStaticWith {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (s_base s : Memory.State) : Prop where
  /-- Frontier matches `s_base.frontier`. -/
  fr_eq : s.frontier = s_base.frontier
  /-- Current state `s` is `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s
  /-- Every bitstream slice ending at or before `waitRegionOffOf P` matches `s_base.mem`. -/
  low_bits : ∀ off width, off + width ≤ waitRegionOffOf (canonicalSchedule h) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s_base.mem
  /-- Every bitstream slice inside `[metaRegionOffOf P, workTmpHdrOffOf P)` matches `s_base.mem`. -/
  mid_bits : ∀ off width, metaRegionOffOf (canonicalSchedule h) ≤ off →
    off + width ≤ workTmpHdrOffOf (canonicalSchedule h) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s_base.mem

/-- Every `w`-bit well-formed state satisfies `AgreesStaticWith` with itself. -/
theorem AgreesStaticWith.refl {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s : Memory.State}
    (hwf : Memory.WellFormed w s) : AgreesStaticWith h w base s s :=
  ⟨rfl, hwf, fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-- `AgreesStaticWith` is transitive. -/
theorem AgreesStaticWith.trans {U V n R p_min q_min p_max q_max w base : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s₀ s₁ s₂ : Memory.State}
    (h₁ : AgreesStaticWith h w base s₀ s₁) (h₂ : AgreesStaticWith h w base s₁ s₂) :
    AgreesStaticWith h w base s₀ s₂ :=
  ⟨h₂.fr_eq.trans h₁.fr_eq, h₂.wf,
    fun off wd hhi => (h₂.low_bits off wd hhi).trans (h₁.low_bits off wd hhi),
    fun off wd hlo hhi => (h₂.mid_bits off wd hlo hhi).trans (h₁.mid_bits off wd hlo hhi)⟩

/-- Transport `Ops.buildNodeInnerEnv_canonical_spec` from a `TreeMemRep` base state `s_base` to any
state `s` satisfying `AgreesStaticWith h w base s_base s` (no separate `SeedsAndDescReady`
required): establishes `BuildNodeInnerEnvPre` and a read-only `Memory.FramedTriple`
(`cost ≤ 48`). -/
theorem buildNodeInnerEnv_of_base
    {U V n R p_min q_min p_max q_max w base padCard ℓ : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st_base : (canonicalSchedule h).TreeState} {s_base s : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s_base.frontier)
    (hrep_base : TreeMemRep h w base scheme st_base padCard s_base.mem)
    (hst : AgreesStaticWith h w base s_base s)
    (h2 : 2 ≤ ℓ) (hlt : ℓ < (canonicalSchedule h).depth)
    (u : Fin ((canonicalSchedule h).numNodes ℓ)) :
    let tl := canonicalTreeLayout h w base
    let ip := innerParamsOf tl
    BuildNodeInnerEnvPre w ((ip, ℓ), u.val) s ∧
    Memory.FramedTriple w s (buildNodeInnerEnvGenProg ((ip, ℓ), u.val)) 48 ∅ fun ie t =>
      ie = nodeInnerTableEnv h w tl.mm.streamBase ℓ u.val ∧ t = s := by
  intro tl ip
  let loc : LevelDescLoc := ⟨ip.streamBase, ip.descBaseOff, ip.descFieldBits, ip.w, ℓ⟩
  obtain ⟨hpre_b, _, _, _, hres_b, _, _⟩ :=
    buildNodeInnerEnv_canonical_spec hU hV hfr hrep_base h2 hlt u
  obtain ⟨hds, hsa, haw, _⟩ := seedRegion_le_waitRegion (canonicalSchedule h)
  have hdesc_s := hrep_base.descRep.congr fun off _ hhi =>
    hst.low_bits off _ (hhi.trans (hds.trans (hsa.trans haw)))
  have hpure : readLevelDescPure loc s.mem = readLevelDescPure loc s_base.mem :=
    (hdesc_s ℓ hlt.le).trans (hrep_base.descRep ℓ hlt.le).symm
  obtain ⟨_, _, hrd_s⟩ := readLevelDesc_state_and_cost loc s
  obtain ⟨_, _, hrd_b⟩ := readLevelDesc_state_and_cost loc s_base
  have hd_eq : (Memory.spec 0).clientResult s (readLevelDescGenProg loc) =
      (Memory.spec 0).clientResult s_base (readLevelDescGenProg loc) :=
    hrd_s.trans (hpure.trans hrd_b.symm)
  obtain ⟨⟨totalBits, hw_eq, hfb_pos, hfb_w, hbd, hfit, hfr_b⟩, hfits⟩ := hpre_b
  have hfr_s : ip.streamBase + packedWords totalBits 1 w ≤ s.frontier :=
    hfr_b.trans_eq hst.fr_eq.symm
  have hpre_s : BuildNodeInnerEnvPre w ((ip, ℓ), u.val) s := by
    refine ⟨⟨totalBits, hw_eq, hfb_pos, hfb_w, hbd, hfit, hfr_s⟩, ?_⟩
    dsimp only [loc] at hd_eq
    dsimp only
    rw [hd_eq]
    exact hfits
  obtain ⟨_, _, hsc_b⟩ := buildNodeInnerEnv_state_and_cost ip ℓ u.val s_base
  have hft := buildNodeInnerEnvGenProg_framedTriple (totalBits := totalBits) (ip := ip)
    (ℓ := ℓ) (u := u.val) hw_eq hfb_pos hbd (lt_of_lt_of_le hfb_pos hfb_w) hfr_s
  refine ⟨hpre_s, hft.mono le_rfl fun ie t ⟨hie, ht⟩ => ⟨?_, ht⟩⟩
  exact hie.trans ((congrArg (innerEnvOfDesc ip u.val) (hpure.trans hrd_b.symm)).trans
    (hsc_b.symm.trans hres_b))

/-- Postcondition of `stageLeafHdr_of_base` after staging leaf `u`'s packed minimap header into
`[workTmpHdrOffOf P, workPathOffOf P)`. -/
structure StageLeafHdrPost {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base : ℕ)
    (st_base : (canonicalSchedule h).TreeState)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth))
    (s_base s t : Memory.State) : Prop where
  /-- Static-region agreement with `s_base` (including frontier equality and `Memory.WellFormed w`)
  is preserved. -/
  agrees : AgreesStaticWith h w base s_base t
  /-- Staged header slot at `workTmpHdrOff` holds leaf `u`'s packed minimap header. -/
  hdr_eq :
    let tl := canonicalTreeLayout h w base
    readBitsAt tl.mm.streamBase tl.wl.workTmpHdrOff tl.mm.hdrBits w t.mem =
      (st_base.leaves u).toFixedEncoded.header.val
  /-- Every bitstream slice disjoint from `[workTmpHdrOffOf P, workPathOffOf P)` matches `s`. -/
  outside_eq : ∀ off width,
    (off + width ≤ workTmpHdrOffOf (canonicalSchedule h) ∨
      workPathOffOf (canonicalSchedule h) ≤ off) →
    readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w t.mem =
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off width w s.mem

/-- Stage leaf `u`'s packed minimap header from any state `s` satisfying
`AgreesStaticWith h w base s_base s` against a `TreeMemRep` base state `s_base` (no `V` bound,
`Memory.WellFormed w s_base`, or `SeedsAndDescReady` required): establishes `StageLeafHdrPre` and
a pre-forest `Memory.FramedTriple` (`cost ≤ 10`). -/
theorem stageLeafHdr_of_base
    {U V n R p_min q_min p_max q_max w base padCard : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {scheme : DynamicMatching.Scheme
      (2 ^ (canonicalSchedule h).idBits (canonicalSchedule h).depth)
      ((canonicalSchedule h).nLow (canonicalSchedule h).depth)}
    {st_base : (canonicalSchedule h).TreeState} {s_base s : Memory.State}
    (hU : U ≤ 2 ^ w)
    (hfr : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (forestBitOffOf (canonicalSchedule h)) 1 w ≤ s_base.frontier)
    (hrep_base : TreeMemRep h w base scheme st_base padCard s_base.mem)
    (hst : AgreesStaticWith h w base s_base s)
    (u : Fin ((canonicalSchedule h).numNodes (canonicalSchedule h).depth)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    StageLeafHdrPre w (tl.leafStageEnv, u.val) s ∧
    Memory.FramedTriple w s (stageLeafHdrGenProg (tl.leafStageEnv, u.val)) 10
      (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (forestBitOffOf P) 1 w))
      (fun _ t => StageLeafHdrPost h w base st_base u s_base s t) := by
  intro P tl
  let ls := tl.leafStageEnv
  let enc := (st_base.leaves u).toFixedEncoded
  have hfr_s := hfr.trans_eq hst.fr_eq.symm
  have hw_pos : 0 < w := pos_of_packedWords_le hst.wf hfr_s
  have hro := canonical_region_order h
  obtain ⟨-, -, hfbo_U⟩ := forestBitOff_slack_and_lt h
  obtain ⟨hsp_w, hsub_end, hsp_end, htab_end, hl_pre⟩ :=
    canonical_leaf_stage_bounds (base := base) h hU s u
  obtain ⟨hsub_lo, hsub_hi, hsp_hi⟩ := leaf_hdr_bounds (w := w) (base := base) h u
  have htab_le : tl.mm.mmTabBitOff + tl.mm.nLeaf * tl.mm.hdrBits + tl.mm.hdrBits ≤
      waitRegionOffOf P := by
    rw [Nat.add_assoc, ← Nat.succ_mul]
    change mmSubTabOff (canonicalMinimapEnv P 0 0) ≤ waitRegionOffOf P
    exact (Nat.le_add_right _ _).trans (hro.lkp_alt.trans hro.alt_w)
  have hsp_eq : readBitsAt ls.mm.streamBase (leafSpillHdrBitOff ls u.val)
      ls.leafSpillHdrBits w s.mem = enc.header.val % tl.mm.spillRadix ^ tl.mm.nLeaf :=
    (hst.mid_bits _ _ (hro.m_s3.trans (hro.s3_l2.trans (hro.l2_lsh.trans (Nat.le_add_right _ _))))
      hsp_hi).trans (hrep_base.leavesRep u).spill_eq
  have hsub_eq : readBitsAt ls.mm.streamBase (leafSubBitOff ls u.val)
      ls.subBits w s.mem = enc.header.val / tl.mm.spillRadix ^ tl.mm.nLeaf :=
    (hst.mid_bits _ _ (hro.m_s3.trans hsub_lo) (hsub_hi.trans hro.lsh_lt_wth.le)).trans
      (hrep_base.leavesRep u).sub_eq
  have hpk_eq : readBitsAt ls.mm.streamBase (ls.mm.mmTabBitOff + ls.mm.nLeaf * ls.mm.hdrBits)
      ls.mm.hdrBits w s.mem = tl.mm.spillRadix ^ tl.mm.nLeaf :=
    (hst.low_bits _ _ htab_le).trans (hrep_base.mmTabRep.powK_eq tl.mm.nLeaf le_rfl)
  have hhdr_eq :
      readBitsAt ls.mm.streamBase (leafSpillHdrBitOff ls u.val) ls.leafSpillHdrBits w s.mem +
        readBitsAt ls.mm.streamBase (ls.mm.mmTabBitOff + ls.mm.nLeaf * ls.mm.hdrBits)
          ls.mm.hdrBits w s.mem *
          readBitsAt ls.mm.streamBase (leafSubBitOff ls u.val) ls.subBits w s.mem =
      enc.header.val := by rw [hsp_eq, hpk_eq, hsub_eq, Nat.mod_add_div]
  have hhb_w : tl.mm.hdrBits ≤ w := hrep_base.mmTabRep.hdrBits_le_w
  have hhdr_lt : enc.header.val < 2 ^ tl.mm.hdrBits :=
    enc.header.isLt.trans_le hrep_base.mmTabRep.hdrUniv_le_pow
  refine ⟨⟨forestBitOffOf P, rfl,
      (canonicalMinimapReplaceLayout_valid h hU tl.mm.streamBase).subBits_le_w,
      hsp_w, hhb_w, hl_pre, hsub_end, hsp_end, htab_end, hro.wth_fbo,
      lt_of_eq_of_lt hhdr_eq (hhdr_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hhb_w)),
      hfbo_U.trans_le hU, hfr_s⟩, ?_⟩
  refine (stageLeafHdrGenProg_framedTriple (w := w) (totalBitsR := forestBitOffOf P)
    (totalBitsW := forestBitOffOf P) (ls := ls) (u := u.val) rfl hst.wf hhb_w
    ((Nat.le_add_right _ _).trans_lt hsub_end) ((Nat.le_add_right _ _).trans_lt hsp_end)
    ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _).trans_lt htab_end)
    ((Nat.le_add_right _ _).trans_lt hro.wth_fbo) hfr_s hfr_s).mono le_rfl ?_
  rintro ⟨⟩ t rfl
  rw [hhdr_eq]
  exact ⟨hst.trans ⟨rfl, hst.wf.writeBitsAt hhb_w _,
      fun _ _ hhi => readBitsAt_writeBitsAt_of_disjoint hw_pos
        (Or.inr (hhi.trans (wait_le_workTmpHdr h))) _ _,
      fun _ _ _ hhi => readBitsAt_writeBitsAt_of_disjoint hw_pos (Or.inr hhi) _ _⟩,
    readBitsAt_writeBitsAt_self _ _ _ _ _ hhdr_lt,
    fun _ _ hd => readBitsAt_writeBitsAt_of_disjoint hw_pos hd.symm _ _⟩

/-! ## Section 6: Closed Non-Vacuity Witnesses -/

private theorem workMax_pos (P : TreeSchedule) : 0 < workMaxSubtreeItems P := by
  have hnf := P.nFloor_pos 1 (Nat.one_le_of_lt P.two_le_depth)
  dsimp only [workMaxSubtreeItems, TreeSchedule.nHigh]
  rw [ite_eq_right Nat.one_ne_zero]
  omega

private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s s_ext s_st : Memory.State),
      let w := 2 * L
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w 0
      let dec := mkCanonicalSlotDecodeCfg h w 0 1 0 0
      let wpHdr : BitAccess := ⟨tl.mm.streamBase, workPathOffOf P, tl.dfs.descFieldBits, w⟩
      PrePassWorkOrder h ∧
      ItemBufValid w (forestBitOffOf P) 1 (canonicalItemBuf h w 0) s ∧
      Fits w (packSlotCode (P.idBits 1 / 4) 0 0 0) ∧
      ReadWorkPathNarrowPre w wpHdr 0 0 s ∧
      WriteExtEntryPre w dec 0 s ∧
      readExtEntry dec s_ext.mem 0 = ⟨1, 0, 1, 0⟩ ∧
      readExtEntry dec s_ext.mem 1 = readExtEntry dec s.mem 1 ∧
      1 ≤ valLowBitsOf h ∧
      readBitsAt tl.mm.streamBase (leafSlotsBaseOffOf h) (valLowBitsOf h) w s_st.mem =
        3 % 2 ^ valLowBitsOf h ∧
      (Memory.spec 0).clientState s (stageLowValBitsProg (⟨0, 0, 0, w⟩, (3, 0))) = s ∧
      (Memory.spec w).clientResult s (checkDelMatchProg ⟨2, 5, 5, 7, 7⟩) = 1 ∧
      (Memory.spec w).clientResult s (checkDelMatchProg ⟨2, 5, 5, 7, 8⟩) = 0 := by
  obtain ⟨L, h, s, hd4, hlv1, hfr, hwf, _, _⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  have hfr_f := canonical_forest_frontier hfr
  have hwm : 0 < workMaxSubtreeItems P := workMax_pos P
  have h1_fb : 1 < 2 ^ descFieldBits P :=
    Nat.one_lt_two_pow (Nat.ne_of_gt (canonical_descFieldBits_bounds h le_rfl).1)
  have h0_fb : 0 < 2 ^ descFieldBits P := Nat.two_pow_pos _
  have h0_q : 0 < 2 ^ (P.idBits 1 / 4) := Nat.two_pow_pos _
  obtain ⟨hw_pre, hw_ft⟩ := writeExtEntry_canonical_spec (ℓ₀ := 1) (rootU1 := 0) (subRoot := 0)
    (idx := 0) le_rfl hfr_f hwf hwm ⟨1, 0, 1, 0⟩ h1_fb h0_fb h1_fb h0_fb
  have hln : 0 < leafN P := by
    have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
    have hdl := P.delta_lt_nFloor P.depth h1d le_rfl
    dsimp only [leafN, TreeSchedule.nLow]
    rw [ite_eq_right (Nat.ne_of_gt h1d)]
    omega
  obtain ⟨_, hst_ft⟩ := stageLowValBits_canonical_spec (leafIdx := 0) (bU := 0)
    le_rfl hfr hwf (P.numNodes_pos P.depth) hln 3
  have hst_rd := hst_ft.post.read_eq
  simp only [Nat.zero_mul, Nat.add_zero] at hst_rd
  have hhit := (checkDelMatch_framedTriple (w := w) ⟨2, 5, 5, 7, 7⟩ s).post.1
  have hmiss := (checkDelMatch_framedTriple (w := w) ⟨2, 5, 5, 7, 8⟩ s).post.1
  exact ⟨L, h, s, _, _, canonical_prePassWorkOrder h,
    canonicalItemBuf_valid le_rfl hfr_f hwm,
    (packSlotCode_canonical_bounds h le_rfl le_rfl (by omega) h0_q h0_q h0_q).2,
    (readWorkPathNarrow_canonical_spec le_rfl hfr_f (Nat.zero_le _) (by decide)).1,
    hw_pre, hw_ft.post.read_eq,
    readExtEntry_congr fun off wd hlo _ => hw_ft.post.outside_eq off wd (Or.inr hlo),
    hlv1, hst_rd, clientState_stageLowValBitsProg ⟨0, 0, 0, w⟩ 3 0 s, hhit, hmiss⟩

private example :
    ∃ (L : ℕ) (h : ValidRegime (2 ^ (2 * L)) (2 ^ (2 * L)) (2 ^ L) (2 ^ L) 1 1 1 1)
      (s s₁ s₂ : Memory.State) (seeds : (canonicalSchedule h).SeedAssignment)
      (x : Fin (canonicalSchedule h).paddedUniv) (val : Fin (canonicalSchedule h).valBound)
      (h1 : 1 ≤ (canonicalSchedule h).depth) (h2 : 2 ≤ (canonicalSchedule h).depth),
      let w := 2 * L
      let u₁ := seeds.nodeAt 1 h1 x
      let u₂ := seeds.nodeAt 2 h2 x
      let c1 := seeds.levelCoordEquiv 1 le_rfl h1 x
      let c2 := seeds.levelCoordEquiv 2 (by decide) h2 x
      EmitCoordItemPre w (canonicalEmitCoordEnv h w 0 1 u₁.val)
        ⟨0, c1.id.val, c1.quot.val, 0, val.val⟩ s ∧
      EmitPrefixOk h w 0 1 h1 seeds u₁ s₁.mem [⟨x, 0, val⟩] ∧
      AgreesStaticWith h w 0 s s₁ ∧
      SeedsAndDescReady h w 0 seeds s₁.mem ∧
      EmitCoordItemPre w (canonicalEmitCoordEnv h w 0 2 u₂.val)
        ⟨0, c2.id.val, c2.quot.val, 0, val.val⟩ s ∧
      EmittedItemAt h w 0 2 h2 seeds u₂ s₂.mem 0 x 0 val := by
  obtain ⟨L, h, s₀, _, _, hfr₀, hwf₀, hdesc₀, _⟩ := exists_canonical_desc_witness
  let w := 2 * L
  let P := canonicalSchedule h
  let tl := canonicalTreeLayout h w 0
  have hsb_fr : tl.mm.streamBase ≤ s₀.frontier :=
    (Nat.le_add_right _ _).trans ((canonical_streamBase_add_eq h).trans_le hfr₀)
  have hinit := initClmulTabGenProg_framedTriple (w := w) (clmulBase := tl.dfs.sc.clmulBase)
    (b_tri := clmulChunkBits P.cap) (s₀ := s₀) hwf₀ hsb_fr
  obtain ⟨hfr₁, hwf₁, hcl₁⟩ := hinit.post
  let s := (Memory.spec w).clientState s₀ (initClmulTabGenProg (clmulChunkBits P.cap,
    clmulLayout tl.dfs.sc.clmulBase (clmulChunkBits P.cap) w))
  have hdesc₁ := hdesc₀.congr fun _ _ _ => readBitsAt_congr_ge fun a ha =>
    hinit.mem_eq_of_frontier_eq hfr₁ a fun haS =>
      Nat.not_le.mpr (show a < tl.mm.streamBase from (Set.mem_Ico.mp haS).2) ha
  let seeds := extractAllSeeds P 0 tl.mm.streamBase P.cap w s.mem
  have hsd : SeedsAndDescReady h w 0 seeds s.mem := ⟨hcl₁, hdesc₁, rfl⟩
  have hfr : 0 + totalSpaceWords h w ≤ s.frontier := hfr₀.trans_eq hfr₁.symm
  let x : Fin P.paddedUniv :=
    ⟨0, Nat.mul_pos (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)) P.quotOne_pos⟩
  let val : Fin P.valBound := ⟨0, P.val_pos⟩
  have h1 : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have h2 : 2 ≤ P.depth := P.two_le_depth
  have hwm : 0 < workMaxSubtreeItems P := workMax_pos P
  obtain ⟨he1_pre, he1_ft⟩ := emitCoordItem_canonical_spec (emitIdx := 0) (code := 0)
    (u₀ := seeds.nodeAt 1 h1 x) (x := x)
    le_rfl hfr hwf₁ hsd le_rfl h1 rfl val (Nat.two_pow_pos _) hwm
  obtain ⟨he2_pre, he2_ft⟩ := emitCoordItem_canonical_spec (emitIdx := 0) (code := 0)
    (u₀ := seeds.nodeAt 2 h2 x) (x := x)
    le_rfl hfr hwf₁ hsd (by decide) h2 rfl val (Nat.two_pow_pos _) hwm
  have hwo := canonical_prePassWorkOrder h
  have hwth_it : workTmpHdrOffOf P ≤ itemSlotBitOff (canonicalItemBuf h w 0) 0 :=
    (Nat.le_add_right _ _).trans (((Nat.le_add_right _ _).trans hwo.path_radix).trans
      (hwo.radix_items.trans (Nat.le_add_right _ _)))
  have hpref := EmitPrefixOk.nil.snoc (mem := s.mem) (r := ⟨x, 0, val⟩)
    (fun off wd _ hhi => he1_ft.post.outside_eq off wd (Or.inl hhi)) he1_ft.post.emitted
  have hagr := (AgreesStaticWith.refl (h := h) (base := 0) hwf₁).trans
    ⟨he1_ft.post.coord.frontier_eq, he1_ft.post.coord.wf,
      fun off wd hhi => he1_ft.post.outside_eq off wd
        (Or.inl (hhi.trans ((wait_le_workTmpHdr h).trans hwth_it))),
      fun off wd _ hhi => he1_ft.post.outside_eq off wd (Or.inl (hhi.trans hwth_it))⟩
  exact ⟨L, h, s, _, _, seeds, x, val, h1, h2, he1_pre, hpref, hagr,
    he1_ft.post.coord.ready, he2_pre, he2_ft.post.emitted⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreePrePass

end
