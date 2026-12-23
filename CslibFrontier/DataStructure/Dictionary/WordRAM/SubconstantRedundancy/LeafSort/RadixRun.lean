/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.ItemBuf
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Computability.WordRAM.Realization.LoopFrame
import CslibFrontier.Computability.WordRAM.Realization.NatLog
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.PairRadix
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.PairRadix.Env
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops.Ready
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopGeom
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# In-Place Leaf-ID Radix Sorter (`sortLeavesByIdGenProg`)

Original packed Word-RAM implementation of the in-place per-leaf compressed-ID sorter used toward
subtree reconstruction in `#5349` ([LiLiangYuZhou2024], Section 5.5; Algorithm 4 in the paper
specifies the reconstruction steps and aggregate cost without fixing this radix sorter). Given a
contiguous `ItemBufEnv` buffer slice ordered nondecreasingly by leaf index `f3 = nodeAt depth`,
`sortLeavesByIdGenProg (tl, len)` scans maximal runs sharing the same leaf `f3` and sorts each run
of length `> 1` in place by compressed leaf ID `f0 = idAt depth`:

1. **In-place single-slice sorter (`§1`)**: packs `(f0, k)` pairs into the scratch bitstream,
   sorts them via `pairRadixSortProg`, inverts the index permutation into packed target pointers,
   and permutes the item slice in place via `cyclePermItemsGenProg`
   (`cost ≤ 40 * 2 ^ radBits + 250 * segLen`).
2. **Multi-run buffer scanner (`§2`)**: scans the `len`-item buffer in a single pass, flushing
   each maximal constant-`f3` run through the slice sorter for total cost
   `≤ 252 * len + |image nodeOf (range len)| * (40 * 2 ^ radBits)`.
3. **Canonical `TreeLayout` driver (`§3`)**: exports `sortLeavesByIdGenProg`, `SortLeavesByIdPre`,
   and `SortLeavesByIdPost`. Recovers `P.idBits P.depth = Nat.log 2 tl.mm.uLeaf` with zero memory
   accesses via `natLog2Prog`, delegates to the multi-run sorter, certifies `Realizes .exact`
   (`¬ReadsWidth`, register work `Nat.log 2 tl.mm.uLeaf + 2`), and proves `sortLeavesById_spec`
   with lexicographic `(nodeAt, idAt)` ordering and deterministic `memoryCost ≤ 1130 * S_sum`.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.sortLeavesByIdGenProg`:
  parameter-free (`¬ReadsWidth`) Word-RAM program sorting every leaf run in `workSubtreeItemsOff`
  in place by compressed leaf ID `f0`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.SortLeavesByIdPre`,
  `SortLeavesByIdPost`: safety domain and postcondition record for `sortLeavesByIdGenProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.realizes_sortLeavesByIdGen`
  — exact realization certificate (`¬ReadsWidth`, register work `Nat.log 2 tl.mm.uLeaf + 2`).
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.sortLeavesById_spec`:
  end-to-end `canonicalTreeLayout h w base` correctness, bitstream frame, and `1130 * S_sum`
  cost bound.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.SubconstantRedundancy
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Layout
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Ops
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.DfsCoordSpec
  (subtreeCount subtreeBase)
open Finset

/-! ## Section 1: In-Place Leaf Slice Permutation (`sortLeafSliceGenProg`) -/

/-- Runtime parameter record for sorting a contiguous leaf slice `[lo, lo + segLen)` in `buf` by
its compressed leaf-ID field `f0` of width `idBits`. -/
private structure LeafSortSliceEnv where
  /-- Packed item-tuple buffer descriptor. -/
  buf : ItemBufEnv
  /-- Primary pair-array bit offset inside `buf.streamBase`. -/
  arrBitOff : ℕ
  /-- Ping-pong pair-array and inverse-target bit offset inside `buf.streamBase`. -/
  tmpBitOff : ℕ
  /-- Radix bucket-counter bit offset inside `buf.streamBase`. -/
  cntBitOff : ℕ
  /-- Bit width of compressed leaf IDs (`f0`). -/
  idBits : ℕ
  /-- Radix digit bit width (`idBits ≤ 4 * radBits`). -/
  radBits : ℕ
  /-- Pointer and counter bit width (`segLen < 2 ^ ptrBits`). -/
  ptrBits : ℕ
  /-- Starting record index of the slice `[lo, lo + segLen)`. -/
  lo : ℕ
  /-- Number of records in the slice `[lo, lo + segLen)`. -/
  segLen : ℕ
  deriving DecidableEq

/-- Faithful `13`-word register encoding of `LeafSortSliceEnv`. -/
private word_enc_structure encLeafSortSliceEnv : LeafSortSliceEnv where
  buf : encItemBufEnv, arrBitOff : wordWords, tmpBitOff : wordWords, cntBitOff : wordWords,
  idBits : wordWords, radBits : wordWords, ptrBits : wordWords, lo : wordWords,
  segLen : wordWords

private instance : WordEncoding LeafSortSliceEnv := ⟨13, encLeafSortSliceEnv⟩

/-- Project `LeafSortSliceEnv` to the `PairRadixEnv` used by `pairRadixSortProg`. -/
private def LeafSortSliceEnv.toRadix (e : LeafSortSliceEnv) : PairRadixEnv :=
  ⟨e.buf.w, e.buf.streamBase, e.segLen, e.idBits, e.ptrBits, e.radBits, e.ptrBits,
    e.arrBitOff, e.tmpBitOff, e.cntBitOff⟩

private def packLeafPairStepProg : LeafSortSliceEnv × ℕ → Memory.Prog Unit
  | (e, k) => do
    let id ← readBitsAtGenProg ⟨e.buf.streamBase, itemSlotBitOff e.buf (e.lo + k),
      e.buf.fieldBits, e.buf.w⟩
    let b := e.arrBitOff + k * (e.idBits + e.ptrBits)
    writeBitsAtGenProg (⟨e.buf.streamBase, b, e.idBits, e.buf.w⟩, id)
    writeBitsAtGenProg (⟨e.buf.streamBase, b + e.idBits, e.ptrBits, e.buf.w⟩, k)

private def PackLeafPairStepPre (w : ℕ) : LeafSortSliceEnv × ℕ → Memory.State → Prop
  | (e, k), s =>
    ∃ totalBits cap,
      ItemBufValid w totalBits cap e.buf s ∧
      PairRadixValid w totalBits e.toRadix s ∧
      e.lo + e.segLen ≤ cap ∧ k < e.segLen ∧
      e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ e.buf.itemsBitOff ∧
      Fits w e.segLen

private theorem packLeafStep_bounds {w totalBits cap k : ℕ} {e : LeafSortSliceEnv}
    {s : Memory.State} (hbuf : ItemBufValid w totalBits cap e.buf s)
    (hrv : PairRadixValid w totalBits e.toRadix s) (hlo_cap : e.lo + e.segLen ≤ cap)
    (hk_lt : k < e.segLen) :
    e.buf.w = w ∧ 0 < w ∧ e.buf.fieldBits ≤ w ∧ e.idBits ≤ w ∧ e.ptrBits ≤ w ∧
    itemSlotBitOff e.buf (e.lo + k) < totalBits ∧
    e.arrBitOff + k * (e.idBits + e.ptrBits) < totalBits ∧
    e.arrBitOff + k * (e.idBits + e.ptrBits) + e.idBits < totalBits ∧
    e.buf.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
    Fits w (e.lo + k) ∧ Fits w ((e.lo + k) * e.buf.stride) ∧
    Fits w (itemSlotBitOff e.buf (e.lo + k)) ∧
    Fits w (e.idBits + e.ptrBits) ∧ Fits w (k * (e.idBits + e.ptrBits)) ∧
    Fits w (e.arrBitOff + k * (e.idBits + e.ptrBits)) ∧
    Fits w (e.arrBitOff + k * (e.idBits + e.ptrBits) + e.idBits) := by
  obtain ⟨rfl, hfb1, hfbw, hst, hibd, hfit_tb, hfr⟩ := hbuf
  have hikw := hrv.keyBits_le
  have hip1 := hrv.cntBits_pos
  have hipw := hrv.cntBits_le
  have hat := hrv.arr_le_tmp
  have htc := hrv.tmp_le_cnt
  have hctb := hrv.cnt_le_totalBits
  dsimp only [LeafSortSliceEnv.toRadix] at hikw hip1 hipw hat htc hctb
  have hcnt_lt : e.cntBitOff < totalBits := by
    have h1 : 1 ≤ 2 ^ e.radBits * e.ptrBits := Nat.mul_pos (Nat.two_pow_pos _) hip1
    omega
  have hslot_end : itemSlotBitOff e.buf (e.lo + k) + e.buf.fieldBits ≤ totalBits := by
    dsimp only [itemSlotBitOff]
    stride_omega
  have hpair_end : e.arrBitOff + k * (e.idBits + e.ptrBits) + e.idBits + e.ptrBits ≤
      e.tmpBitOff := by stride_omega
  have hlk_le : e.lo + k ≤ itemSlotBitOff e.buf (e.lo + k) :=
    (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_left _ _)
  have hlks_le : (e.lo + k) * e.buf.stride ≤ itemSlotBitOff e.buf (e.lo + k) := Nat.le_add_left _ _
  have hip_le : e.idBits + e.ptrBits ≤ (k + 1) * (e.idBits + e.ptrBits) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hkip_le : k * (e.idBits + e.ptrBits) ≤ (k + 1) * (e.idBits + e.ptrBits) :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨rfl, by omega, hfbw, hikw, hipw, by omega, by omega, by omega, hfr,
    hfit_tb.of_le (by omega), hfit_tb.of_le (by omega), hfit_tb.of_le (by omega),
    hfit_tb.of_le (by omega), hfit_tb.of_le (by omega),
    hfit_tb.of_le (by omega), hfit_tb.of_le (by omega)⟩

private theorem realizes_packLeafPairStep :
    Realizes .exact packLeafPairStepProg
      (WordEncoding.encode (α := LeafSortSliceEnv × ℕ))
      (WordEncoding.encode (α := Unit)) PackLeafPairStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen] cases ⟨e, k⟩
  all_goals (
    obtain ⟨tb, cap, hbuf, hrv, hlo_cap, hk_lt, _, hfit_sl⟩ := h
    obtain ⟨rfl, hw, hfbw, hikw, hipw, hslot, hb, hbid, hfr, hfit_lk, hfit_lks, hfit_slot,
      hfit_ip, hfit_kip, hfit_b, hfit_bid⟩ := packLeafStep_bounds hbuf hrv hlo_cap hk_lt
    have hid_lt_w : readBitsAt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + k))
        e.buf.fieldBits e.buf.w s.mem < 2 ^ e.buf.w :=
      (readBitsAt_lt _ _ _ _ _).trans_le (Nat.pow_le_pow_right Nat.two_pos hfbw)
    have hfit_k : Fits e.buf.w k := hfit_sl.of_le hk_lt.le
    repeat rw [clientState_writeBitsAtGenProg] at *
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    first
      | assumption
      | exact ⟨tb, rfl, hw, hfbw, hslot, hfr⟩
      | exact ⟨tb, rfl, hw, hikw, hb, hfr⟩
      | exact ⟨tb, rfl, hw, hipw, hbid, hfr⟩)

/-- Pack `(f0, k)` pairs for `k = 0 .. n - 1` from `e.buf[e.lo + k]` into `e.arrBitOff`. -/
private def packLeafPairsLoopProg : LeafSortSliceEnv × ℕ → Memory.Prog Unit
  | (e, n) => forRangeProg packLeafPairStepProg e n

/-- Safety domain for `packLeafPairsLoopProg`. -/
private def PackLeafPairsLoopPre (w : ℕ) : LeafSortSliceEnv × ℕ → Memory.State → Prop
  | (e, n), s => forRangeSafe packLeafPairStepProg PackLeafPairStepPre w e n s

/-- Postcondition of `packLeafPairsLoopProg (e, e.segLen)`. -/
private structure PackLeafPairsPost (w : ℕ) (e : LeafSortSliceEnv) (s₀ s' : Memory.State) :
    Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Packed pair `i` holds `(f0 of slot e.lo + i, i)`. -/
  pair_eq :
    ∀ i : Fin e.segLen,
      readPairAt e.buf.streamBase e.arrBitOff e.idBits e.ptrBits w s'.mem i.val =
        (readBitsAt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + i.val))
          e.buf.fieldBits w s₀.mem, i.val)
  /-- Bitstream regions outside `[e.arrBitOff, e.arrBitOff + e.segLen * (e.idBits + e.ptrBits))`
  are preserved. -/
  outside_eq :
    ∀ off wd,
      (off + wd ≤ e.arrBitOff ∨ e.arrBitOff + e.segLen * (e.idBits + e.ptrBits) ≤ off) →
      readBitsAt e.buf.streamBase off wd w s'.mem = readBitsAt e.buf.streamBase off wd w s₀.mem

/-- Parameter-free (`¬ReadsWidth`, `work = 0`) `Realizes .exact` certificate for
`packLeafPairsLoopProg`. -/
private theorem realizes_packLeafPairsLoop :
    Realizes .exact packLeafPairsLoopProg WordEncoding.encode WordEncoding.encode
      PackLeafPairsLoopPre (fun _ _ => 0) :=
  realizes_forRangeProg realizes_packLeafPairStep fun ⟨_, _⟩ _ => by
    dsimp only [packLeafPairStepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega

/-- Framed specification for `packLeafPairsLoopProg (e, e.segLen)` (`cost ≤ 10 * e.segLen`). -/
private theorem packLeafPairsLoop_spec {w tb cap : ℕ} {e : LeafSortSliceEnv} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (hbuf : ItemBufValid w tb cap e.buf s₀)
    (hrv : PairRadixValid w tb e.toRadix s₀) (hlo_cap : e.lo + e.segLen ≤ cap)
    (hcnt_buf : e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ e.buf.itemsBitOff)
    (hfit_sl : Fits w e.segLen)
    (hid_lt : ∀ i : Fin e.segLen,
      readBitsAt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + i.val)) e.buf.fieldBits w s₀.mem <
        2 ^ e.idBits) :
    let S := Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)
    PackLeafPairsLoopPre w (e, e.segLen) s₀ ∧
    Memory.FramedTriple w s₀ (packLeafPairsLoopProg (e, e.segLen)) (10 * e.segLen) S
      fun () s' => PackLeafPairsPost w e s₀ s' := by
  have hat := hrv.arr_le_tmp
  have htc := hrv.tmp_le_cnt
  dsimp only [LeafSortSliceEnv.toRadix] at hat htc
  have hdisj_ba : e.arrBitOff + e.segLen * (e.idBits + e.ptrBits) ≤ e.buf.itemsBitOff := by omega
  let inv (m : ℕ) (s : Memory.State) : Prop :=
    s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
    (∀ i : Fin e.segLen, i.val < m →
      readPairAt e.buf.streamBase e.arrBitOff e.idBits e.ptrBits w s.mem i.val =
        (readBitsAt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + i.val))
          e.buf.fieldBits w s₀.mem, i.val)) ∧
    (∀ off wd, (off + wd ≤ e.arrBitOff ∨ e.arrBitOff + e.segLen * (e.idBits + e.ptrBits) ≤ off) →
      readBitsAt e.buf.streamBase off wd w s.mem = readBitsAt e.buf.streamBase off wd w s₀.mem)
  refine forRangeProg_framed inv
    ⟨rfl, hwf₀, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk s ⟨hfr_s, hwf_s, hdone, hout⟩ _ => by
      have hbuf_s := hbuf.of_frontier hfr_s.symm.le
      have hrv_s := hrv.of_frontier hfr_s.symm.le
      obtain ⟨rfl, hw, _, hikw, hipw, hslot, hb, hbid, hfr, _⟩ :=
        packLeafStep_bounds hbuf_s hrv_s hlo_cap hk
      refine ⟨⟨tb, cap, hbuf_s, hrv_s, hlo_cap, hk, hcnt_buf, hfit_sl⟩, ?_⟩
      unfold packLeafPairStepProg
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 8) hw e.buf.streamBase _ _ hslot hfr ?_
      let idVal := readBitsAt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + k))
        e.buf.fieldBits e.buf.w s.mem
      have hwt1 := writeBitsAtGenProg_framedTriple_unit (endBit := tb) hikw hb hwf_s hfr
        (val := idVal)
      have hwf1 := hwf_s.writeBitsAt (base := e.buf.streamBase)
        (bitPos := e.arrBitOff + k * (e.idBits + e.ptrBits)) hikw idVal
      have hwt2 := writeBitsAtGenProg_framedTriple_unit (endBit := tb) hipw hbid hwf1 hfr
        (val := k)
      refine hwt1.seq (c₂ := 4) subset_rfl ?_
      rw [clientState_writeBitsAtGenProg]
      refine hwt2.mono le_rfl fun () t ⟨_, ht⟩ => ?_
      subst ht
      have hid_s : idVal = readBitsAt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + k))
          e.buf.fieldBits e.buf.w s₀.mem :=
        hout _ _ (Or.inr (hdisj_ba.trans (Nat.le_add_right _ _)))
      refine ⟨hfr_s, hwf1.writeBitsAt hipw k, fun i hi => ?_, fun off wd hob => ?_⟩
      · dsimp only [readPairAt]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · have hdi : i.val * (e.idBits + e.ptrBits) + (e.idBits + e.ptrBits) ≤
              k * (e.idBits + e.ptrBits) := by stride_omega
          rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)),
            readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)),
            readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)),
            readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega))]
          exact hdone i hlt
        · rw [hid_s, readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)),
            readBitsAt_writeBitsAt_self _ _ _ _ _ (hid_lt i),
            readBitsAt_writeBitsAt_self _ _ _ _ _
              (show i.val < 2 ^ e.ptrBits from i.isLt.trans hrv.len_lt)]
      · have hkb : k * (e.idBits + e.ptrBits) + (e.idBits + e.ptrBits) ≤
            e.segLen * (e.idBits + e.ptrBits) := by stride_omega
        rw [readBitsAt_writeBitsAt_of_disjoint hw (by omega),
          readBitsAt_writeBitsAt_of_disjoint hw (by omega)]
        exact hout off wd hob)
    fun _ ⟨hfr_s, hwf_s, hdone, hout⟩ _ =>
      { frontier_eq := hfr_s, wf := hwf_s, pair_eq := fun i => hdone i i.isLt, outside_eq := hout }

private def writeInvTgtStepProg : LeafSortSliceEnv × ℕ → Memory.Prog Unit
  | (e, j) => do
    let val ← readBitsAtGenProg ⟨e.buf.streamBase,
      e.arrBitOff + j * (e.idBits + e.ptrBits) + e.idBits, e.ptrBits, e.buf.w⟩
    writeBitsAtGenProg (⟨e.buf.streamBase, e.tmpBitOff + val * e.ptrBits, e.ptrBits, e.buf.w⟩, j)

private def WriteInvTgtStepPre (w : ℕ) : LeafSortSliceEnv × ℕ → Memory.State → Prop
  | (e, j), s =>
    ∃ totalBits,
      PairRadixValid w totalBits e.toRadix s ∧ j < e.segLen ∧
      readBitsAt e.buf.streamBase (e.arrBitOff + j * (e.idBits + e.ptrBits) + e.idBits)
        e.ptrBits w s.mem < e.segLen ∧ Fits w e.segLen

private theorem writeInvTgtStep_bounds {w totalBits j val : ℕ} {e : LeafSortSliceEnv}
    {s : Memory.State} (hrv : PairRadixValid w totalBits e.toRadix s) (hj : j < e.segLen)
    (hval : val < e.segLen) :
    e.buf.w = w ∧ 0 < w ∧ e.ptrBits ≤ w ∧
    e.arrBitOff + j * (e.idBits + e.ptrBits) + e.idBits < totalBits ∧
    e.tmpBitOff + val * e.ptrBits < totalBits ∧
    e.buf.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
    Fits w (e.idBits + e.ptrBits) ∧ Fits w (j * (e.idBits + e.ptrBits)) ∧
    Fits w (e.arrBitOff + j * (e.idBits + e.ptrBits)) ∧
    Fits w (e.arrBitOff + j * (e.idBits + e.ptrBits) + e.idBits) ∧
    Fits w (val * e.ptrBits) ∧
    Fits w (e.tmpBitOff + val * e.ptrBits) := by
  have hew := hrv.w_eq
  have hip1 := hrv.cntBits_pos
  have hipw := hrv.cntBits_le
  have hat := hrv.arr_le_tmp
  have htc := hrv.tmp_le_cnt
  have hctb := hrv.cnt_le_totalBits
  have hfit_tb := hrv.fits_totalBits
  have hfr := hrv.stream_le_frontier
  dsimp only [LeafSortSliceEnv.toRadix] at hew hip1 hipw hat htc hctb hfr
  have hcnt_lt : e.cntBitOff < totalBits := by
    have h1 : 1 ≤ 2 ^ e.radBits * e.ptrBits := Nat.mul_pos (Nat.two_pow_pos _) hip1
    omega
  have h1 : e.arrBitOff + j * (e.idBits + e.ptrBits) + e.idBits + e.ptrBits ≤ e.tmpBitOff := by
    stride_omega
  have h2 : e.tmpBitOff + val * e.ptrBits + e.ptrBits ≤ e.cntBitOff := by
    have hm1 : val * e.ptrBits + e.ptrBits ≤ e.segLen * e.ptrBits := by stride_omega
    have hm2 : e.segLen * e.ptrBits ≤ e.segLen * (e.idBits + e.ptrBits) :=
      Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
    omega
  have hip_le : e.idBits + e.ptrBits ≤ (j + 1) * (e.idBits + e.ptrBits) :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hjip_le : j * (e.idBits + e.ptrBits) ≤ (j + 1) * (e.idBits + e.ptrBits) :=
    Nat.mul_le_mul_right _ (Nat.le_succ _)
  refine ⟨hew, by omega, hipw, by omega, by omega, hfr, hfit_tb.of_le (by omega),
    hfit_tb.of_le (by omega), hfit_tb.of_le (by omega), hfit_tb.of_le (by omega),
    hfit_tb.of_le (by omega), hfit_tb.of_le (by omega)⟩

private theorem realizes_writeInvTgtStep :
    Realizes .exact writeInvTgtStepProg
      (WordEncoding.encode (α := LeafSortSliceEnv × ℕ))
      (WordEncoding.encode (α := Unit)) WriteInvTgtStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen] cases ⟨e, j⟩
  all_goals (
    obtain ⟨tb, hrv, hj, hval, hfit_sl⟩ := h
    obtain ⟨rfl, hw, hipw, harr, htmp, hfr, hfit_ip, hfit_jip, hfit_arr0, hfit_arr,
      hfit_vp, hfit_tmp⟩ := writeInvTgtStep_bounds hrv hj hval
    have hfit_j : Fits e.buf.w j := hfit_sl.of_le hj.le
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    first
      | assumption
      | exact ⟨tb, rfl, hw, hipw, harr, hfr⟩
      | exact ⟨tb, rfl, hw, hipw, htmp, hfr⟩)

/-- Invert the value lane of `e.arrBitOff[0 .. n - 1]` into packed targets at `e.tmpBitOff`. -/
private def writeInvTgtLoopProg : LeafSortSliceEnv × ℕ → Memory.Prog Unit
  | (e, n) => forRangeProg writeInvTgtStepProg e n

/-- Safety domain for `writeInvTgtLoopProg`. -/
private def WriteInvTgtLoopPre (w : ℕ) : LeafSortSliceEnv × ℕ → Memory.State → Prop
  | (e, n), s => forRangeSafe writeInvTgtStepProg WriteInvTgtStepPre w e n s

/-- Postcondition of `writeInvTgtLoopProg (e, e.segLen)`. -/
private structure WriteInvTgtPost (w : ℕ) (e : LeafSortSliceEnv) (τ : Equiv.Perm (Fin e.segLen))
    (s₀ s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Target entry `i` holds `(τ.symm i).val`. -/
  tgt_eq :
    ∀ i : Fin e.segLen,
      readBitsAt e.buf.streamBase (e.tmpBitOff + i.val * e.ptrBits) e.ptrBits w s'.mem =
        (τ.symm i).val
  /-- Bitstream regions outside `[e.tmpBitOff, e.tmpBitOff + e.segLen * e.ptrBits)` are
  preserved. -/
  outside_eq :
    ∀ off wd, (off + wd ≤ e.tmpBitOff ∨ e.tmpBitOff + e.segLen * e.ptrBits ≤ off) →
      readBitsAt e.buf.streamBase off wd w s'.mem = readBitsAt e.buf.streamBase off wd w s₀.mem

/-- Parameter-free (`¬ReadsWidth`, `work = 0`) `Realizes .exact` certificate for
`writeInvTgtLoopProg`. -/
private theorem realizes_writeInvTgtLoop :
    Realizes .exact writeInvTgtLoopProg WordEncoding.encode WordEncoding.encode
      WriteInvTgtLoopPre (fun _ _ => 0) :=
  realizes_forRangeProg realizes_writeInvTgtStep fun ⟨_, _⟩ _ => by
    dsimp only [writeInvTgtStepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega

/-- Framed specification for `writeInvTgtLoopProg (e, e.segLen)` (`cost ≤ 6 * e.segLen`). -/
private theorem writeInvTgtLoop_spec {w tb : ℕ} {e : LeafSortSliceEnv} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (hrv : PairRadixValid w tb e.toRadix s₀)
    (hfit_sl : Fits w e.segLen) (τ : Equiv.Perm (Fin e.segLen))
    (hval_eq : ∀ j : Fin e.segLen,
      readBitsAt e.buf.streamBase (e.arrBitOff + j.val * (e.idBits + e.ptrBits) + e.idBits)
        e.ptrBits w s₀.mem = (τ j).val) :
    let S := Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)
    WriteInvTgtLoopPre w (e, e.segLen) s₀ ∧
    Memory.FramedTriple w s₀ (writeInvTgtLoopProg (e, e.segLen)) (6 * e.segLen) S
      fun () s' => WriteInvTgtPost w e τ s₀ s' := by
  have hat := hrv.arr_le_tmp
  dsimp only [LeafSortSliceEnv.toRadix] at hat
  let inv (m : ℕ) (s : Memory.State) : Prop :=
    s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
    (∀ j : Fin e.segLen, j.val < m →
      readBitsAt e.buf.streamBase (e.tmpBitOff + (τ j).val * e.ptrBits) e.ptrBits w s.mem = j.val) ∧
    (∀ off wd, (off + wd ≤ e.tmpBitOff ∨ e.tmpBitOff + e.segLen * e.ptrBits ≤ off) →
      readBitsAt e.buf.streamBase off wd w s.mem = readBitsAt e.buf.streamBase off wd w s₀.mem)
  refine forRangeProg_framed inv
    ⟨rfl, hwf₀, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk s ⟨hfr_s, hwf_s, hdone, hout⟩ _ => by
      have hrv_s := hrv.of_frontier hfr_s.symm.le
      have hval_s : readBitsAt e.buf.streamBase (e.arrBitOff + k * (e.idBits + e.ptrBits) +
          e.idBits) e.ptrBits w s.mem = (τ ⟨k, hk⟩).val :=
        (hout _ _ (Or.inl (by stride_omega))).trans (hval_eq ⟨k, hk⟩)
      obtain ⟨rfl, hw, hipw, harr, htmp, hfr, _⟩ :=
        writeInvTgtStep_bounds hrv_s hk (hval_s ▸ (τ ⟨k, hk⟩).isLt)
      refine ⟨⟨tb, hrv_s, hk, hval_s ▸ (τ ⟨k, hk⟩).isLt, hfit_sl⟩, ?_⟩
      unfold writeInvTgtStepProg
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hw e.buf.streamBase _ _ harr hfr ?_
      refine (writeBitsAtGenProg_framedTriple_unit (endBit := tb) hipw htmp hwf_s hfr
        (val := k)).mono le_rfl fun () t ⟨_, ht⟩ => ?_
      subst ht
      refine ⟨hfr_s, hwf_s.writeBitsAt hipw k, fun j hj => ?_, fun off wd hob => ?_⟩
      · rw [hval_s]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
        · have hne : (τ j).val ≠ (τ ⟨k, hk⟩).val :=
            Fin.val_ne_of_ne (τ.injective.ne (Fin.ne_of_val_ne hlt.ne))
          have hdisj : e.tmpBitOff + (τ ⟨k, hk⟩).val * e.ptrBits + e.ptrBits ≤
                e.tmpBitOff + (τ j).val * e.ptrBits ∨
              e.tmpBitOff + (τ j).val * e.ptrBits + e.ptrBits ≤
                e.tmpBitOff + (τ ⟨k, hk⟩).val * e.ptrBits :=
            (lt_or_gt_of_ne hne).elim (fun h => Or.inr (by stride_omega))
              fun h => Or.inl (by stride_omega)
          rw [readBitsAt_writeBitsAt_of_disjoint hw hdisj]
          exact hdone j hlt
        · exact readBitsAt_writeBitsAt_self _ _ _ _ _ (hk.trans hrv.len_lt)
      · rw [hval_s, readBitsAt_writeBitsAt_of_disjoint hw
          (hob.elim (fun h1 => Or.inr (by stride_omega)) (fun h2 => Or.inl (by stride_omega)))]
        exact hout off wd hob)
    fun _ ⟨hfr_s, hwf_s, hdone, hout⟩ _ =>
      { frontier_eq := hfr_s, wf := hwf_s
        tgt_eq := fun i => by
          simpa only [Equiv.apply_symm_apply] using hdone (τ.symm i) (τ.symm i).isLt
        outside_eq := hout }

/-- Parameter-free program sorting slice `[e.lo, e.lo + e.segLen)` of `e.buf` in place by
compressed leaf ID `f0`. -/
private def sortLeafSliceGenProg (e : LeafSortSliceEnv) : Memory.Prog Unit :=
    if 1 < e.segLen then do
      packLeafPairsLoopProg (e, e.segLen)
      let rs : PairRadixEnv :=
        { w := e.buf.w, streamBase := e.buf.streamBase, len := e.segLen, keyBits := e.idBits,
          valBits := e.ptrBits, radBits := e.radBits, cntBits := e.ptrBits,
          arrBitOff := e.arrBitOff, tmpBitOff := e.tmpBitOff, cntBitOff := e.cntBitOff }
      pairRadixSortProg rs
      writeInvTgtLoopProg (e, e.segLen)
      let cp : CyclePermEnv :=
        { buf := e.buf, lo := e.lo, len := e.segLen, tgtBitOff := e.tmpBitOff,
          ptrBits := e.ptrBits }
      cyclePermItemsGenProg cp
    else pure ()

private structure SortLeafSliceBranchPre (w : ℕ) (e : LeafSortSliceEnv)
    (s₀ : Memory.State) : Prop where
  pack_pre : PackLeafPairsLoopPre w (e, e.segLen) s₀
  radix_pre :
    PairRadixSortPre w e.toRadix
      ((Memory.spec 0).clientState s₀ (packLeafPairsLoopProg (e, e.segLen)))
  inv_pre :
    WriteInvTgtLoopPre w (e, e.segLen)
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s₀ (packLeafPairsLoopProg (e, e.segLen)))
        (pairRadixSortProg e.toRadix))
  cycle_pre :
    CyclePermItemsPre w
      { buf := e.buf, lo := e.lo, len := e.segLen, tgtBitOff := e.tmpBitOff, ptrBits := e.ptrBits }
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s₀ (packLeafPairsLoopProg (e, e.segLen)))
          (pairRadixSortProg e.toRadix))
        (writeInvTgtLoopProg (e, e.segLen)))

private structure SortLeafSlicePreBody (w : ℕ) (e : LeafSortSliceEnv)
    (s₀ : Memory.State) : Prop where
  one_lt_two_pow : 1 < 2 ^ w
  if_gt : 1 < e.segLen → SortLeafSliceBranchPre w e s₀

/-- Safety domain for `sortLeafSliceGenProg`. -/
private def SortLeafSlicePre (w : ℕ) (e : LeafSortSliceEnv) (s₀ : Memory.State) : Prop :=
  SortLeafSlicePreBody w e s₀

/-- Postcondition of `sortLeafSliceGenProg e`. -/
private structure SortLeafSlicePost (w : ℕ) (e : LeafSortSliceEnv) (s₀ s' : Memory.State) :
    Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Bitstream regions outside the radix scratch and target slice are preserved. -/
  outside_eq :
    ∀ off wd,
      (off + wd ≤ e.arrBitOff ∨
        (e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ off ∧
          off + wd ≤ itemSlotBitOff e.buf e.lo) ∨
        itemSlotBitOff e.buf (e.lo + e.segLen) ≤ off) →
      readBitsAt e.buf.streamBase off wd w s'.mem = readBitsAt e.buf.streamBase off wd w s₀.mem
  /-- Existence of a sorting permutation `τ` of `[e.lo, e.lo + e.segLen)` ordered by `f0`. -/
  perm_sorted :
    ∃ τ : Equiv.Perm (Fin e.segLen),
      (∀ i : Fin e.segLen,
        readItemTuple e.buf s'.mem (e.lo + i.val) =
          readItemTuple e.buf s₀.mem (e.lo + (τ i).val)) ∧
      (∀ i₁ i₂ : Fin e.segLen, i₁.val ≤ i₂.val →
        (readItemTuple e.buf s₀.mem (e.lo + (τ i₁).val)).f0 ≤
          (readItemTuple e.buf s₀.mem (e.lo + (τ i₂).val)).f0)

/-- Parameter-free (`¬ReadsWidth`, `work = 0`) `Realizes .exact` certificate for
`sortLeafSliceGenProg`. -/
private theorem realizes_sortLeafSliceGen :
    Realizes .exact sortLeafSliceGenProg WordEncoding.encode WordEncoding.encode
      SortLeafSlicePre (fun _ _ => 0) := by
  realize [realizes_packLeafPairsLoop, realizes_pairRadixSort, realizes_writeInvTgtLoop,
    realizes_cyclePermItemsGen]
  all_goals (
    try rw [clientState_width] at *
    dsimp only [SortLeafSlicePre, LeafSortSliceEnv.toRadix, Fits] at *
    first
      | exact h.one_lt_two_pow
      | exact (h.if_gt ‹_›).pack_pre
      | exact (h.if_gt ‹_›).radix_pre
      | exact (h.if_gt ‹_›).inv_pre
      | exact (h.if_gt ‹_›).cycle_pre)

private theorem sortLeafSlice_disj_chain {w : ℕ} {e : LeafSortSliceEnv}
    {s₀ s₁ s₂ s₃ s' : Memory.State}
    (hat : e.arrBitOff + e.segLen * (e.idBits + e.ptrBits) ≤ e.tmpBitOff)
    (htc : e.tmpBitOff + e.segLen * (e.idBits + e.ptrBits) ≤ e.cntBitOff)
    (hcnt_buf : e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ e.buf.itemsBitOff)
    (hlo_end : itemSlotBitOff e.buf e.lo ≤ itemSlotBitOff e.buf (e.lo + e.segLen))
    (hout₁ : ∀ off wd, (off + wd ≤ e.arrBitOff ∨
        e.arrBitOff + e.segLen * (e.idBits + e.ptrBits) ≤ off) →
      readBitsAt e.buf.streamBase off wd w s₁.mem = readBitsAt e.buf.streamBase off wd w s₀.mem)
    (hout₂ : ∀ off wd, (off + wd ≤ e.arrBitOff ∨ e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ off) →
      readBitsAt e.buf.streamBase off wd w s₂.mem = readBitsAt e.buf.streamBase off wd w s₁.mem)
    (hout₃ : ∀ off wd, (off + wd ≤ e.tmpBitOff ∨ e.tmpBitOff + e.segLen * e.ptrBits ≤ off) →
      readBitsAt e.buf.streamBase off wd w s₃.mem = readBitsAt e.buf.streamBase off wd w s₂.mem)
    (hdisj' : ∀ off wd, (off + wd ≤ itemSlotBitOff e.buf e.lo ∨
        itemSlotBitOff e.buf (e.lo + e.segLen) ≤ off) →
      readBitsAt e.buf.streamBase off wd w s'.mem = readBitsAt e.buf.streamBase off wd w s₃.mem) :
    ∀ off wd, (off + wd ≤ e.arrBitOff ∨
        (e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ off ∧
          off + wd ≤ itemSlotBitOff e.buf e.lo) ∨
        itemSlotBitOff e.buf (e.lo + e.segLen) ≤ off) →
      readBitsAt e.buf.streamBase off wd w s'.mem =
        readBitsAt e.buf.streamBase off wd w s₀.mem := by
  intro off wd hd
  have h_ib : e.buf.itemsBitOff ≤ itemSlotBitOff e.buf e.lo := Nat.le_add_right _ _
  have h_tp : e.segLen * e.ptrBits ≤ e.segLen * (e.idBits + e.ptrBits) :=
    Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
  exact (hdisj' off wd (by omega)).trans ((hout₃ off wd (by omega)).trans
    ((hout₂ off wd (by omega)).trans (hout₁ off wd (by omega))))

/-- Framed specification for `sortLeafSliceGenProg e`
(`cost ≤ 40 * 2 ^ e.radBits + 250 * e.segLen`). -/
private theorem sortLeafSlice_spec {w tb cap : ℕ} {e : LeafSortSliceEnv} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (hbuf : ItemBufValid w tb cap e.buf s₀)
    (hrv : PairRadixValid w tb e.toRadix s₀) (hlo_cap : e.lo + e.segLen ≤ cap)
    (hcnt_buf : e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ e.buf.itemsBitOff)
    (hfit_sl : Fits w e.segLen)
    (hid_lt : ∀ i : Fin e.segLen,
      (readItemTuple e.buf s₀.mem (e.lo + i.val)).f0 < 2 ^ e.idBits) :
    let prog := sortLeafSliceGenProg e
    let S := Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)
    SortLeafSlicePre w e s₀ ∧
    Memory.FramedTriple w s₀ prog (40 * 2 ^ e.radBits + 250 * e.segLen) S fun () s' =>
      SortLeafSlicePost w e s₀ s' := by
  have h1w : 1 < 2 ^ w :=
    Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le hrv.cntBits_pos hrv.cntBits_le))
  by_cases hgt : 1 < e.segLen
  · have hat : e.arrBitOff + e.segLen * (e.idBits + e.ptrBits) ≤ e.tmpBitOff := hrv.arr_le_tmp
    have htc : e.tmpBitOff + e.segLen * (e.idBits + e.ptrBits) ≤ e.cntBitOff := hrv.tmp_le_cnt
    obtain ⟨hp_pre, hp_ft⟩ := packLeafPairsLoop_spec hwf₀ hbuf hrv hlo_cap hcnt_buf hfit_sl
      fun i => hbuf.1 ▸ hid_lt i
    obtain ⟨⟨⟩, s₁, -, hs₁_eq, -, -, hpost₁⟩ := hp_ft.exists_eq
    have hrv₁ := hrv.of_frontier hpost₁.frontier_eq.symm.le
    obtain ⟨hr_pre, hr_ft⟩ := pairRadixSort_spec hrv₁ hpost₁.wf
      (fun i => ((readItemTuple e.buf s₀.mem (e.lo + i.val)).f0, i.val)) fun i => by
        simpa only [readItemTuple, LeafSortSliceEnv.toRadix, hbuf.1] using hpost₁.pair_eq i
    obtain ⟨⟨⟩, s₂, -, hs₂_eq, -, -, hpost₂⟩ := hr_ft.exists_eq
    obtain ⟨τ, hpa₂, hsort₂⟩ := hpost₂.perm_sorted
    obtain ⟨hw_pre, hw_ft⟩ := writeInvTgtLoop_spec hpost₂.wf
      (hrv₁.of_frontier hpost₂.frontier_eq.symm.le) hfit_sl τ fun j => congrArg Prod.snd (hpa₂ j)
    obtain ⟨⟨⟩, s₃, -, hs₃_eq, -, -, hpost₃⟩ := hw_ft.exists_eq
    have hfr₃ := hpost₃.frontier_eq.trans (hpost₂.frontier_eq.trans hpost₁.frontier_eq)
    have h_tp := Nat.mul_le_mul_left e.segLen (Nat.le_add_left e.ptrBits e.idBits)
    have htmp_end : e.tmpBitOff + e.segLen * e.ptrBits ≤ itemSlotBitOff e.buf e.lo :=
      (Nat.le_add_right _ _).trans' (by omega)
    have ⟨hew, _, _, _, hibd, _, _⟩ := hbuf
    have hslot : itemSlotBitOff e.buf e.lo ≤ itemSlotBitOff e.buf (e.lo + e.segLen) ∧
        itemSlotBitOff e.buf e.lo ≤ tb := by
      dsimp only [itemSlotBitOff]
      exact ⟨by stride_omega, by stride_omega⟩
    obtain ⟨hc_pre, hc_ft⟩ := cyclePermItemsGenProg_framedTriple
      (e := ⟨e.buf, e.tmpBitOff, e.ptrBits, e.lo, e.segLen⟩) (hbuf.of_frontier hfr₃.symm.le)
      hpost₃.wf hlo_cap hrv.cntBits_pos hrv.cntBits_le (htmp_end.trans hslot.2) (Or.inl htmp_end)
      τ.symm hpost₃.tgt_eq
    have hout₂ := hpost₂.outside_eq
    dsimp only [LeafSortSliceEnv.toRadix] at hout₂ hr_ft hs₂_eq
    have hitem₃ (j : ℕ) :
        readItemTuple e.buf s₃.mem (e.lo + j) = readItemTuple e.buf s₀.mem (e.lo + j) :=
      readItemTuple_congr fun off wd hlo_w _ => by
        rw [hew]
        have hlo_b : e.buf.itemsBitOff ≤ off := (Nat.le_add_right _ _).trans hlo_w
        exact (hpost₃.outside_eq off wd (Or.inr (by omega))).trans
          ((hout₂ off wd (Or.inr (by omega))).trans (hpost₁.outside_eq off wd (Or.inr (by omega))))
    refine ⟨⟨h1w, fun _ => ⟨hp_pre, hs₁_eq.symm ▸ hr_pre,
      hs₁_eq.symm ▸ hs₂_eq.symm ▸ hw_pre, hs₁_eq.symm ▸ hs₂_eq.symm ▸ hs₃_eq.symm ▸ hc_pre⟩⟩, ?_⟩
    rw [sortLeafSliceGenProg, ite_eq_left hgt]
    refine Memory.FramedTriple.mono (c := 10 * e.segLen + ((40 * 2 ^ e.radBits + 104 * e.segLen) +
      (6 * e.segLen + 130 * e.segLen))) ?_ (by omega) fun _ _ => id
    exact hp_ft.seq subset_rfl (hs₁_eq.symm ▸ hr_ft.seq subset_rfl
      (hs₂_eq.symm ▸ hw_ft.seq subset_rfl (hs₃_eq.symm ▸ hc_ft.mono le_rfl
        fun _ s' ⟨hfr', hwf', htup', hdisj'⟩ =>
          { frontier_eq := hfr'.trans hfr₃, wf := hwf'
            outside_eq := sortLeafSlice_disj_chain hat htc hcnt_buf hslot.1 hpost₁.outside_eq
              hout₂ hpost₃.outside_eq hdisj'
            perm_sorted := ⟨τ, fun i =>
              (Equiv.symm_apply_apply τ i ▸ htup' (τ i)).trans (hitem₃ (τ i).val), hsort₂⟩ })))
  · refine ⟨⟨h1w, fun h => absurd h hgt⟩, ?_⟩
    rw [sortLeafSliceGenProg, ite_eq_right hgt]
    exact Memory.FramedTriple.pure
      { frontier_eq := rfl, wf := hwf₀, outside_eq := fun _ _ _ => rfl
        perm_sorted := ⟨Equiv.refl _, fun _ => rfl, fun i₁ i₂ _ => le_of_eq
          (congrArg (fun i : Fin e.segLen => (readItemTuple e.buf s₀.mem (e.lo + i.val)).f0)
            (Fin.ext ((Nat.lt_one_iff.mp (lt_of_lt_of_le i₁.isLt (Nat.not_lt.mp hgt))).trans
              (Nat.lt_one_iff.mp (lt_of_lt_of_le i₂.isLt (Nat.not_lt.mp hgt))).symm)))⟩ }

/-! ## Section 2: Full-Buffer Multi-Run Scanner (`sortLeafRunsGenProg`) -/

/-- Runtime parameter record for scanning an entire `len`-item buffer ordered monotonically by leaf
index `f3` and sorting every constant-`f3` run in place by `f0`. -/
private structure LeafSortEnv where
  /-- Packed item-tuple buffer descriptor. -/
  buf : ItemBufEnv
  /-- Primary pair-array bit offset inside `buf.streamBase`. -/
  arrBitOff : ℕ
  /-- Ping-pong pair-array and inverse-target bit offset inside `buf.streamBase`. -/
  tmpBitOff : ℕ
  /-- Radix bucket-counter bit offset inside `buf.streamBase`. -/
  cntBitOff : ℕ
  /-- Bit width of compressed leaf IDs (`f0`). -/
  idBits : ℕ
  /-- Radix digit bit width (`idBits ≤ 4 * radBits`). -/
  radBits : ℕ
  /-- Pointer and counter bit width (`len < 2 ^ ptrBits`). -/
  ptrBits : ℕ
  /-- Total number of item records in the buffer. -/
  len : ℕ
  deriving DecidableEq

/-- Faithful `12`-word register encoding of `LeafSortEnv`. -/
private word_enc_structure encLeafSortEnv : LeafSortEnv where
  buf : encItemBufEnv, arrBitOff : wordWords, tmpBitOff : wordWords, cntBitOff : wordWords,
  idBits : wordWords, radBits : wordWords, ptrBits : wordWords, len : wordWords

private instance : WordEncoding LeafSortEnv := ⟨12, encLeafSortEnv⟩

/-- Specialize `LeafSortEnv` to the slice `[lo, lo + segLen)`. -/
private def LeafSortEnv.slice (e : LeafSortEnv) (lo segLen : ℕ) : LeafSortSliceEnv :=
  { buf := e.buf, arrBitOff := e.arrBitOff, tmpBitOff := e.tmpBitOff, cntBitOff := e.cntBitOff,
    idBits := e.idBits, radBits := e.radBits, ptrBits := e.ptrBits, lo := lo, segLen := segLen }

/-- Loop state of the monotonic-`f3` run scanner (`3`-word `WordEncoding`). -/
private structure LeafScanState where
  /-- Current scan index `k`. -/
  k : ℕ
  /-- Start index `lo` of the active constant-`f3` run. -/
  lo : ℕ
  /-- Leaf index `uCur` of the active run. -/
  uCur : ℕ
  deriving DecidableEq

/-- Faithful `3`-word register encoding of `LeafScanState`. -/
private word_enc_structure encLeafScanState : LeafScanState where
  k : wordWords, lo : wordWords, uCur : wordWords

private instance : WordEncoding LeafScanState := ⟨3, encLeafScanState⟩

private def leafSortScanStepProg : LeafSortEnv × LeafScanState → Memory.Prog LeafScanState
  | (e, st) => do
    let off := e.buf.itemsBitOff + st.k * e.buf.stride + 3 * e.buf.fieldBits
    let uK ← readBitsAtGenProg ⟨e.buf.streamBase, off, e.buf.fieldBits, e.buf.w⟩
    if st.k = 0 then
      pure ⟨1, 0, uK⟩
    else if uK = st.uCur then
      pure ⟨st.k + 1, st.lo, st.uCur⟩
    else do
      let sl : LeafSortSliceEnv :=
        { buf := e.buf, arrBitOff := e.arrBitOff, tmpBitOff := e.tmpBitOff,
          cntBitOff := e.cntBitOff, idBits := e.idBits, radBits := e.radBits,
          ptrBits := e.ptrBits, lo := st.lo, segLen := st.k - st.lo }
      sortLeafSliceGenProg sl
      pure ⟨st.k + 1, st.k, uK⟩

private def LeafSortScanStepPre (w : ℕ) : LeafSortEnv × LeafScanState → Memory.State → Prop
  | (e, st), s =>
    ∃ totalBits cap,
      ItemBufValid w totalBits cap e.buf s ∧
      e.len ≤ cap ∧ st.k < e.len ∧ st.lo ≤ st.k ∧ Fits w e.len ∧ 3 < 2 ^ w ∧
      (let uK := readBitsAt e.buf.streamBase
          (e.buf.itemsBitOff + st.k * e.buf.stride + 3 * e.buf.fieldBits)
          e.buf.fieldBits e.buf.w s.mem
       0 < st.k → uK ≠ st.uCur → SortLeafSlicePre w (e.slice st.lo (st.k - st.lo)) s)

private theorem realizes_leafSortScanStep :
    Realizes .exact leafSortScanStepProg WordEncoding.encode WordEncoding.encode
      LeafSortScanStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_sortLeafSliceGen] cases ⟨e, st⟩
  all_goals (
    obtain ⟨tb, cap, hbuf_v, hlen_cap, hk_lt, hlo_k, hfit_len, h3w, hslice⟩ := h
    obtain ⟨hew, hfb1, hfbw, hst, hibd, hfit_tb, hfr⟩ := hbuf_v
    have hw : 0 < w := by
      by_contra h0
      rw [Nat.eq_zero_of_not_pos h0, pow_zero] at h3w
      omega
    have hmul : (st.k + 1) * e.buf.stride ≤ cap * e.buf.stride := Nat.mul_le_mul_right _ (by omega)
    have hcap1 : 1 ≤ cap := by omega
    have hoff_lt : e.buf.itemsBitOff + st.k * e.buf.stride + 3 * e.buf.fieldBits < tb := by
      stride_omega
    have hfit_off : Fits w (e.buf.itemsBitOff + st.k * e.buf.stride + 3 * e.buf.fieldBits) :=
      hfit_tb.of_le hoff_lt.le
    have hfit_3fb : Fits w (3 * e.buf.fieldBits) := hfit_tb.of_le (by stride_omega)
    have hfit_ks : Fits w (st.k * e.buf.stride) := hfit_tb.of_le (by stride_omega)
    have hfit_k1 : Fits w (st.k + 1) := hfit_len.of_le hk_lt
    have hfit_klo : Fits w (st.k - st.lo) := hfit_len.of_le (by omega)
    have hfit_lo : Fits w st.lo := hfit_len.of_le (by omega)
    have hfit_3 : Fits w 3 := h3w
    have hfit_1 : Fits w 1 := by
      dsimp only [Fits]
      omega
    have hfit_0 : Fits w 0 := by
      dsimp only [Fits]
      omega
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    dsimp only at *
    rw [hew] at *
    dsimp only [LeafSortEnv.slice] at hslice
    first
      | assumption
      | exact ⟨tb, rfl, hw, hfbw, hoff_lt, hfr⟩
      | exact hslice (Nat.pos_of_ne_zero (by assumption)) (by assumption))

/-- Iterated run-scanning loop executing `fuel` steps of `leafSortScanStepProg`. -/
private def leafSortScanLoopProg : (LeafSortEnv × LeafScanState) × ℕ → Memory.Prog LeafScanState
  | ((e, st), fuel) => iterate leafSortScanStepProg e fuel st

/-- Safety domain for `leafSortScanLoopProg`. -/
private def LeafSortScanLoopPre (w : ℕ) : (LeafSortEnv × LeafScanState) × ℕ → Memory.State → Prop
  | ((e, st), fuel), s => iterationSafe leafSortScanStepProg LeafSortScanStepPre w e fuel st s

/-- Parameter-free (`¬ReadsWidth`, `work = 0`) `Realizes .exact` certificate for
`leafSortScanLoopProg`. -/
private theorem realizes_leafSortScanLoop :
    Realizes .exact leafSortScanLoopProg WordEncoding.encode WordEncoding.encode
      LeafSortScanLoopPre (fun _ _ => 0) :=
  Realizes.iterate₀ WordEncoding.encode WordEncoding.encode realizes_leafSortScanStep
    fun ⟨_, _⟩ _ => by
      dsimp only [leafSortScanStepProg]
      rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
      omega

private def sliceRangeEquiv {len lo hi : ℕ} (hhi : hi ≤ len) :
    Fin (hi - lo) ≃ {k : Fin len // lo ≤ k.val ∧ k.val < hi} where
  toFun j := ⟨⟨lo + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' j.isLt) hhi⟩,
    Nat.le_add_right _ _, Nat.add_lt_of_lt_sub' j.isLt⟩
  invFun k := ⟨k.val.val - lo, Nat.sub_lt_sub_right k.property.1 k.property.2⟩
  left_inv j := Fin.ext (Nat.add_sub_cancel_left lo j.val)
  right_inv k := Subtype.ext (Fin.ext (Nat.add_sub_of_le k.property.1))

private theorem card_image_range_run {nodeOf : ℕ → ℕ} {lo hi uCur : ℕ} (hlo : lo < hi)
    (hrun : ∀ i, lo ≤ i → i < hi → nodeOf i = uCur)
    (hprev : 0 < lo → ∀ i, i < lo → nodeOf i < uCur) :
    ((Finset.range hi).image nodeOf).card = ((Finset.range lo).image nodeOf).card + 1 := by
  have himg : (Finset.range hi).image nodeOf = insert uCur ((Finset.range lo).image nodeOf) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert]
    exact ⟨fun ⟨i, hi_lt, hvi⟩ =>
        (lt_or_ge i lo).elim (fun h => Or.inr ⟨i, h, hvi⟩)
          fun h => Or.inl (hvi.symm.trans (hrun i h hi_lt)),
      fun h => h.elim (fun hv => ⟨lo, hlo, (hrun lo le_rfl hlo).trans hv.symm⟩)
        fun ⟨i, h, hvi⟩ => ⟨i, h.trans hlo, hvi⟩⟩
  have hnot : uCur ∉ (Finset.range lo).image nodeOf := fun hm => by
    rcases Finset.mem_image.mp hm with ⟨i, hi_lt, heq⟩
    have hi_lo := Finset.mem_range.mp hi_lt
    exact absurd heq (hprev ((Nat.zero_le _).trans_lt hi_lo) i hi_lo).ne
  rw [himg, Finset.card_insert_of_notMem hnot]

private theorem slice_flush_perm_props {len lo hi uCur : ℕ} {orig : Fin len → ItemTuple}
    {nodeOf : ℕ → ℕ} (hlo : lo < hi) (hhi : hi ≤ len)
    (hrun : ∀ i : Fin len, lo ≤ i.val → i.val < hi → nodeOf i.val = uCur)
    (hprev : 0 < lo → ∀ i : Fin len, i.val < lo → nodeOf i.val < uCur)
    {τ : Equiv.Perm (Fin len)} (hτ_fix : ∀ i : Fin len, lo ≤ i.val → τ i = i)
    (hτ_node : ∀ i : Fin len, nodeOf (τ i).val = nodeOf i.val)
    (hτ_sort : ∀ i₁ i₂ : Fin len, i₁.val ≤ i₂.val → i₂.val < lo →
      nodeOf i₁.val = nodeOf i₂.val → (orig (τ i₁)).f0 ≤ (orig (τ i₂)).f0)
    (σ : Equiv.Perm (Fin (hi - lo)))
    (hσ_sort : ∀ j₁ j₂ : Fin (hi - lo), j₁.val ≤ j₂.val →
      (orig ⟨lo + (σ j₁).val, by omega⟩).f0 ≤ (orig ⟨lo + (σ j₂).val, by omega⟩).f0) :
    let ρ := σ.extendDomain (sliceRangeEquiv hhi)
    let τ' : Equiv.Perm (Fin len) := ρ.trans τ
    (∀ i : Fin len, hi ≤ i.val → τ' i = i) ∧
    (∀ i : Fin len, nodeOf (τ' i).val = nodeOf i.val) ∧
    (∀ i₁ i₂ : Fin len, i₁.val ≤ i₂.val → i₂.val < hi →
      nodeOf i₁.val = nodeOf i₂.val → (orig (τ' i₁)).f0 ≤ (orig (τ' i₂)).f0) := by
  intro ρ τ'
  let eR := sliceRangeEquiv (lo := lo) hhi
  have hρ_in (i : Fin len) (h : lo ≤ i.val ∧ i.val < hi) : ρ i = (eR (σ (eR.symm ⟨i, h⟩))).val :=
    σ.extendDomain_apply_subtype eR h
  have hρ_out (i : Fin len) (h : ¬(lo ≤ i.val ∧ i.val < hi)) : ρ i = i :=
    σ.extendDomain_apply_not_subtype eR h
  have hτ'_in (i : Fin len) (h : lo ≤ i.val ∧ i.val < hi) : τ' i = ρ i :=
    hτ_fix (ρ i)
      ((eR (σ (eR.symm ⟨i, h⟩))).property.1.trans_eq (congrArg Fin.val (hρ_in i h).symm))
  have hτ'_out (i : Fin len) (h : ¬(lo ≤ i.val ∧ i.val < hi)) : τ' i = τ i :=
    congrArg τ (hρ_out i h)
  refine ⟨fun i hi_ge => by rw [hτ'_out i (by omega), hτ_fix i (by omega)], fun i => ?_,
    fun i₁ i₂ h12 h2_hi heq => ?_⟩
  · by_cases h : lo ≤ i.val ∧ i.val < hi
    · have hp := (eR (σ (eR.symm ⟨i, h⟩))).property
      rw [hτ'_in i h, hρ_in i h, hrun _ hp.1 hp.2, hrun i h.1 h.2]
    · rw [hτ'_out i h, hτ_node i]
  · by_cases h1 : lo ≤ i₁.val
    · have hi1 : lo ≤ i₁.val ∧ i₁.val < hi := ⟨h1, by omega⟩
      have hi2 : lo ≤ i₂.val ∧ i₂.val < hi := ⟨by omega, h2_hi⟩
      rw [hτ'_in i₁ hi1, hτ'_in i₂ hi2, hρ_in i₁ hi1, hρ_in i₂ hi2]
      exact hσ_sort (eR.symm ⟨i₁, hi1⟩) (eR.symm ⟨i₂, hi2⟩) (Nat.sub_le_sub_right h12 _)
    · have h2_lt : i₂.val < lo := by
        by_contra hge
        have := hprev (by omega) i₁ (by omega)
        have := hrun i₂ (by omega) h2_hi
        omega
      rw [hτ'_out i₁ (by omega), hτ'_out i₂ (by omega)]
      exact hτ_sort i₁ i₂ h12 h2_lt heq

private structure SliceFlushPost (w : ℕ) (e : LeafSortEnv) (orig : Fin e.len → ItemTuple)
    (nodeOf : ℕ → ℕ) (lo hi : ℕ) (s s' : Memory.State) : Prop where
  card_eq : ((Finset.range hi).image nodeOf).card = ((Finset.range lo).image nodeOf).card + 1
  frontier_eq : s'.frontier = s.frontier
  wf : Memory.WellFormed w s'
  outside_eq :
    ∀ off wd, (off + wd ≤ e.arrBitOff ∨ e.buf.itemsBitOff + e.len * e.buf.stride ≤ off) →
      readBitsAt e.buf.streamBase off wd w s'.mem = readBitsAt e.buf.streamBase off wd w s.mem
  perm_ok :
    ∃ τ' : Equiv.Perm (Fin e.len),
      (∀ i : Fin e.len, hi ≤ i.val → τ' i = i) ∧
      (∀ i : Fin e.len, nodeOf (τ' i).val = nodeOf i.val) ∧
      (∀ i : Fin e.len, readItemTuple e.buf s'.mem i.val = orig (τ' i)) ∧
      (∀ i₁ i₂ : Fin e.len, i₁.val ≤ i₂.val → i₂.val < hi →
        nodeOf i₁.val = nodeOf i₂.val → (orig (τ' i₁)).f0 ≤ (orig (τ' i₂)).f0)

private theorem slice_flush_step {w tb cap : ℕ} {e : LeafSortEnv}
    {orig : Fin e.len → ItemTuple} {nodeOf : ℕ → ℕ} {s : Memory.State}
    (hwf : Memory.WellFormed w s) (hbuf : ItemBufValid w tb cap e.buf s)
    (hfits : ∀ sl, sl ≤ e.len → PairRadixValid w tb (e.slice 0 sl).toRadix s)
    (hlen_cap : e.len ≤ cap)
    (hcnt_buf : e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ e.buf.itemsBitOff)
    (hfit_len : Fits w e.len) (hid_lt : ∀ i : Fin e.len, (orig i).f0 < 2 ^ e.idBits)
    {lo hi uCur : ℕ} (hlo_lt : lo < hi) (hhi_le : hi ≤ e.len)
    (hrun : ∀ i : Fin e.len, lo ≤ i.val → i.val < hi → nodeOf i.val = uCur)
    (hprev : 0 < lo → ∀ i : Fin e.len, i.val < lo → nodeOf i.val < uCur)
    {τ : Equiv.Perm (Fin e.len)}
    (hτ_fix : ∀ i : Fin e.len, lo ≤ i.val → τ i = i)
    (hτ_node : ∀ i : Fin e.len, nodeOf (τ i).val = nodeOf i.val)
    (hτ_mem : ∀ i : Fin e.len, readItemTuple e.buf s.mem i.val = orig (τ i))
    (hτ_sort : ∀ i₁ i₂ : Fin e.len, i₁.val ≤ i₂.val → i₂.val < lo →
      nodeOf i₁.val = nodeOf i₂.val → (orig (τ i₁)).f0 ≤ (orig (τ i₂)).f0) :
    SortLeafSlicePre w (e.slice lo (hi - lo)) s ∧
    Memory.FramedTriple w s (sortLeafSliceGenProg (e.slice lo (hi - lo)))
      (40 * 2 ^ e.radBits + 250 * (hi - lo))
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w))
      fun () s' => SliceFlushPost w e orig nodeOf lo hi s s' := by
  have hid_sl : ∀ j : Fin (e.slice lo (hi - lo)).segLen,
      (readItemTuple e.buf s.mem (lo + j.val)).f0 < 2 ^ e.idBits := fun j =>
    (congrArg ItemTuple.f0 (hτ_mem
      ⟨lo + j.val, Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' (a := lo) (c := hi) j.isLt)
        hhi_le⟩)).symm ▸ hid_lt _
  have hlo_cap : lo + (hi - lo) ≤ cap := (Nat.add_sub_of_le hlo_lt.le).symm ▸ hhi_le.trans hlen_cap
  have hseg_le : hi - lo ≤ e.len := (Nat.sub_le hi lo).trans hhi_le
  have hrv_sl : PairRadixValid w tb (e.slice lo (hi - lo)).toRadix s := hfits (hi - lo) hseg_le
  obtain ⟨hpre, hft⟩ := sortLeafSlice_spec (e := e.slice lo (hi - lo)) hwf hbuf hrv_sl hlo_cap
    hcnt_buf (hfit_len.of_le hseg_le) hid_sl
  obtain ⟨hew, _, _, hst, _, _, _⟩ := hbuf
  refine ⟨hpre, hft.mono le_rfl fun () s' ⟨hfr', hwf', hout', σ, hσ_mem, hσ_sort⟩ => ?_⟩
  clear hpre hft
  dsimp only [LeafSortEnv.slice] at hout' σ hσ_mem hσ_sort
  have hfix (j : Fin (hi - lo)) : readItemTuple e.buf s.mem (lo + (σ j).val) =
      orig ⟨lo + (σ j).val, Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' (σ j).isLt) hhi_le⟩ :=
    let idx : Fin e.len :=
      ⟨lo + (σ j).val, Nat.lt_of_lt_of_le (Nat.add_lt_of_lt_sub' (σ j).isLt) hhi_le⟩
    (hτ_mem idx).trans (congrArg orig (hτ_fix idx (Nat.le_add_right _ _)))
  obtain ⟨hfix', hnode', hsort'⟩ := slice_flush_perm_props hlo_lt hhi_le hrun hprev hτ_fix hτ_node
    hτ_sort σ fun j₁ j₂ h12 => (le_of_eq (congrArg ItemTuple.f0 (hfix j₁)).symm).trans
      ((hσ_sort j₁ j₂ h12).trans (le_of_eq (congrArg ItemTuple.f0 (hfix j₂))))
  let eR := sliceRangeEquiv (lo := lo) hhi_le
  refine ⟨card_image_range_run hlo_lt (fun i hi1 hi2 => hrun ⟨i, hi2.trans_le hhi_le⟩ hi1 hi2)
      (fun h i hi_lt => hprev h ⟨i, hi_lt.trans (hlo_lt.trans_le hhi_le)⟩ hi_lt),
    hfr', hwf', fun off wd hd => hout' off wd (hd.elim Or.inl fun h2 => Or.inr (Or.inr
      ((Nat.add_le_add_left (Nat.mul_le_mul_right e.buf.stride
        ((Nat.add_sub_of_le hlo_lt.le).symm ▸ hhi_le)) _).trans h2))),
    (σ.extendDomain eR).trans τ, hfix', hnode', fun i => ?_, hsort'⟩
  by_cases h : lo ≤ i.val ∧ i.val < hi
  · let j : Fin (hi - lo) := eR.symm ⟨i, h⟩
    have hρ_i : σ.extendDomain eR i = (eR (σ j)).val := σ.extendDomain_apply_subtype eR h
    rw [show (σ.extendDomain eR).trans τ i = σ.extendDomain eR i from
      hτ_fix (σ.extendDomain eR i)
        ((eR (σ j)).property.1.trans_eq (congrArg Fin.val hρ_i.symm)), hρ_i]
    have hj_val : lo + j.val = i.val := Nat.add_sub_of_le h.1
    have hs := (hσ_mem j).trans (hfix j)
    rw [hj_val] at hs
    exact hs
  · rw [show (σ.extendDomain eR).trans τ i = τ i from
      congrArg τ (σ.extendDomain_apply_not_subtype eR h), ← hτ_mem i]
    refine readItemTuple_congr fun off wd hlo_w hhi_w => by
      rw [hew]
      refine hout' off wd ?_
      rcases Nat.lt_or_ge i.val lo with hlt | hge
      · refine Or.inr (Or.inl ⟨hcnt_buf.trans ((Nat.le_add_right _ _).trans hlo_w), ?_⟩)
        have hm1 : i.val * e.buf.stride + e.buf.stride ≤ lo * e.buf.stride :=
          (Nat.succ_mul i.val e.buf.stride).symm.le.trans (Nat.mul_le_mul_right e.buf.stride hlt)
        dsimp only [itemDoneBitOff, itemSlotBitOff] at hhi_w ⊢
        omega
      · exact Or.inr (Or.inr ((Nat.add_le_add_left (Nat.mul_le_mul_right e.buf.stride
          ((Nat.add_sub_of_le hlo_lt.le).symm ▸ (Nat.le_of_not_lt fun hlt => h ⟨hge, hlt⟩)))
          _).trans hlo_w))

/-- Loop invariant maintained across steps of `leafSortScanLoopProg`. -/
private structure LeafScanInv (w : ℕ) (e : LeafSortEnv) (orig : Fin e.len → ItemTuple)
    (nodeOf : ℕ → ℕ) (s₀ : Memory.State) (k : ℕ) (st : LeafScanState) (s : Memory.State) : Prop
    where
  /-- Scan cursor equals `k`. -/
  k_eq : st.k = k
  /-- Active run start `lo` does not exceed `k`. -/
  lo_le : st.lo ≤ k
  /-- Once `k > 0`, the active run is non-empty (`lo < k`). -/
  lo_lt : 0 < k → st.lo < k
  /-- Every index in `[lo, k)` belongs to leaf `uCur`. -/
  run_eq : 0 < k → ∀ i : Fin e.len, st.lo ≤ i.val → i.val < k → nodeOf i.val = st.uCur
  /-- Every index strictly before `lo` has leaf strictly below `uCur`. -/
  prev_lt : 0 < st.lo → ∀ i : Fin e.len, i.val < st.lo → nodeOf i.val < st.uCur
  /-- Memory frontier is unchanged. -/
  frontier_eq : s.frontier = s₀.frontier
  /-- State remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s
  /-- Words strictly below `e.buf.streamBase` are untouched. -/
  low_addr_eq : ∀ a < e.buf.streamBase, s.mem a = s₀.mem a
  /-- Bitstream regions outside `[e.arrBitOff, e.buf.itemsBitOff + e.len * e.buf.stride)` are
  preserved. -/
  outside_eq :
    ∀ off wd, (off + wd ≤ e.arrBitOff ∨ e.buf.itemsBitOff + e.len * e.buf.stride ≤ off) →
      readBitsAt e.buf.streamBase off wd w s.mem = readBitsAt e.buf.streamBase off wd w s₀.mem
  /-- All completed runs before `lo` are sorted by `f0`, while `[lo, len)` is still fixed. -/
  perm_ok :
    ∃ τ : Equiv.Perm (Fin e.len),
      (∀ i : Fin e.len, st.lo ≤ i.val → τ i = i) ∧
      (∀ i : Fin e.len, nodeOf (τ i).val = nodeOf i.val) ∧
      (∀ i : Fin e.len, readItemTuple e.buf s.mem i.val = orig (τ i)) ∧
      (∀ i₁ i₂ : Fin e.len, i₁.val ≤ i₂.val → i₂.val < st.lo →
        nodeOf i₁.val = nodeOf i₂.val → (orig (τ i₁)).f0 ≤ (orig (τ i₂)).f0)

private theorem leafScanRead_bounds {w tb cap k : ℕ} {e : LeafSortEnv} {s : Memory.State}
    (hbuf : ItemBufValid w tb cap e.buf s) (hlen_cap : e.len ≤ cap) (hk : k < e.len)
    (h3w : 3 < 2 ^ w) :
    0 < w ∧ e.buf.itemsBitOff + k * e.buf.stride + 3 * e.buf.fieldBits < tb ∧
    e.buf.streamBase + packedWords tb 1 w ≤ s.frontier ∧
    readBitsAtGenProg ⟨e.buf.streamBase,
      e.buf.itemsBitOff + k * e.buf.stride + 3 * e.buf.fieldBits, e.buf.fieldBits, e.buf.w⟩ =
    readBitsAtGenProg ⟨e.buf.streamBase,
      e.buf.itemsBitOff + k * e.buf.stride + 3 * e.buf.fieldBits, e.buf.fieldBits, w⟩ := by
  obtain ⟨hew, hfb1, _, hst, hibd, _, hfr⟩ := hbuf
  have hw : 0 < w := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, pow_zero] at h3w
    omega
  have hmul : (k + 1) * e.buf.stride ≤ cap * e.buf.stride := Nat.mul_le_mul_right _ (by omega)
  exact ⟨hw, by stride_omega, hfr, by rw [hew]⟩

private theorem LeafScanInv.stepSame {w tb k lo uCur u' : ℕ} {e : LeafSortEnv}
    {orig : Fin e.len → ItemTuple} {nodeOf : ℕ → ℕ} {s₀ s : Memory.State}
    (hinv : LeafScanInv w e orig nodeOf s₀ k ⟨k, lo, uCur⟩ s) (hlo_lt : lo < k + 1)
    (hrun : ∀ i : Fin e.len, lo ≤ i.val → i.val < k + 1 → nodeOf i.val = u')
    (hprev : 0 < lo → ∀ i : Fin e.len, i.val < lo → nodeOf i.val < u') :
    Memory.FramedTriple w s (pure ⟨k + 1, lo, u'⟩) 0
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)) fun r t =>
      ((Finset.range lo).image nodeOf).card * (40 * 2 ^ e.radBits) + 250 * lo + (2 + 0) ≤
        2 + ((Finset.range r.lo).image nodeOf).card * (40 * 2 ^ e.radBits) + 250 * r.lo ∧
      LeafScanInv w e orig nodeOf s₀ (k + 1) r t := by
  refine Memory.FramedTriple.pure ⟨?_,
    { k_eq := rfl, lo_le := hlo_lt.le, lo_lt := fun _ => hlo_lt, run_eq := fun _ => hrun
      prev_lt := hprev, frontier_eq := hinv.frontier_eq, wf := hinv.wf
      low_addr_eq := hinv.low_addr_eq, outside_eq := hinv.outside_eq, perm_ok := hinv.perm_ok }⟩
  dsimp only
  omega

private theorem leafSortScanStep_spec {w tb cap k lo uCur : ℕ} {e : LeafSortEnv}
    {orig : Fin e.len → ItemTuple} {nodeOf : ℕ → ℕ} {s₀ s : Memory.State}
    (hnode_eq : ∀ i : Fin e.len, (orig i).f3 = nodeOf i.val)
    (hnode_mono : ∀ i₁ i₂ : Fin e.len, i₁.val ≤ i₂.val → nodeOf i₁.val ≤ nodeOf i₂.val)
    (hfits : ∀ sl, sl ≤ e.len → PairRadixValid w tb (e.slice 0 sl).toRadix s)
    (hbuf : ItemBufValid w tb cap e.buf s) (hlen_cap : e.len ≤ cap)
    (hcnt_buf : e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ e.buf.itemsBitOff)
    (hfit_len : Fits w e.len) (h3w : 3 < 2 ^ w)
    (hid_lt : ∀ i : Fin e.len, (orig i).f0 < 2 ^ e.idBits) (hk : k < e.len)
    (hinv : LeafScanInv w e orig nodeOf s₀ k ⟨k, lo, uCur⟩ s) :
    let prog := leafSortScanStepProg (e, ⟨k, lo, uCur⟩)
    let r₁ := (Memory.spec 0).clientResult s prog
    let s₁ := (Memory.spec 0).clientState s prog
    LeafSortScanStepPre w (e, ⟨k, lo, uCur⟩) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    ((Finset.range lo).image nodeOf).card * (40 * 2 ^ e.radBits) + 250 * lo + memoryCost prog s ≤
      2 + ((Finset.range r₁.lo).image nodeOf).card * (40 * 2 ^ e.radBits) + 250 * r₁.lo ∧
    Memory.Modifies (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)) s s₁ ∧
    LeafScanInv w e orig nodeOf s₀ (k + 1) r₁ s₁ := by
  intro prog r₁ s₁
  obtain ⟨hw, hoff_lt, hfr, hprog_w⟩ := leafScanRead_bounds hbuf hlen_cap hk h3w
  obtain ⟨τ, hfix, hnode, hmem, hsort⟩ := hinv.perm_ok
  have hk_val : readBitsAt e.buf.streamBase (e.buf.itemsBitOff + k * e.buf.stride +
      3 * e.buf.fieldBits) e.buf.fieldBits w s.mem = nodeOf k := by
    have hm := congrArg ItemTuple.f3 (hmem ⟨k, hk⟩)
    rw [hfix ⟨k, hk⟩ hinv.lo_le, hnode_eq ⟨k, hk⟩] at hm
    simpa only [readItemTuple, itemSlotBitOff, hbuf.1] using hm
  let c := if k = 0 ∨ nodeOf k = uCur then 0 else 40 * 2 ^ e.radBits + 250 * (k - lo)
  have hft : Memory.FramedTriple w s prog (2 + c)
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)) fun r t =>
      ((Finset.range lo).image nodeOf).card * (40 * 2 ^ e.radBits) + 250 * lo + (2 + c) ≤
        2 + ((Finset.range r.lo).image nodeOf).card * (40 * 2 ^ e.radBits) + 250 * r.lo ∧
      LeafScanInv w e orig nodeOf s₀ (k + 1) r t := by
    dsimp only [prog, leafSortScanStepProg]
    rw [hprog_w]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := c) hw _ _ _ hoff_lt hfr ?_
    rw [hk_val]
    by_cases hk0 : k = 0
    · subst hk0
      obtain rfl : lo = 0 := Nat.eq_zero_of_le_zero hinv.lo_le
      rw [ite_eq_left rfl, show c = 0 from ite_eq_left (Or.inl rfl)]
      exact hinv.stepSame Nat.one_pos (fun i _ hi2 => congrArg nodeOf (Nat.lt_one_iff.mp hi2))
        fun h => absurd h (Nat.lt_irrefl 0)
    · by_cases heq : nodeOf k = uCur
      · rw [ite_eq_right hk0, ite_eq_left heq, show c = 0 from ite_eq_left (Or.inr heq)]
        exact hinv.stepSame (Nat.lt_succ_of_le hinv.lo_le) (fun i hi1 hi2 =>
          (Nat.lt_succ_iff_lt_or_eq.mp hi2).elim (fun hlt => hinv.run_eq (by omega) i hi1 hlt)
            fun heqk => heqk ▸ heq) hinv.prev_lt
      · have hlo_lt : lo < k := hinv.lo_lt (Nat.pos_of_ne_zero hk0)
        obtain ⟨_, hft_sl⟩ := slice_flush_step hinv.wf hbuf hfits hlen_cap hcnt_buf hfit_len hid_lt
          hlo_lt hk.le (hinv.run_eq (by omega)) hinv.prev_lt hfix hnode hmem hsort
        rw [ite_eq_right hk0, ite_eq_right heq,
          show c = 40 * 2 ^ e.radBits + 250 * (k - lo) from ite_eq_right fun h => h.elim hk0 heq]
        obtain ⟨⟨⟩, s', -, hs'_eq, -, hmod_sl, hpost⟩ := hft_sl.exists_eq
        refine (hft_sl.seq (c₂ := 0) subset_rfl (hs'_eq.symm ▸ Memory.FramedTriple.pure ⟨?_,
          { k_eq := rfl, lo_le := Nat.le_succ k, lo_lt := fun _ => Nat.lt_succ_self k
            run_eq := fun _ i hi1 hi2 => congrArg nodeOf (le_antisymm (Nat.lt_succ_iff.mp hi2) hi1)
            prev_lt := fun _ i hi => by
              have h1 := hinv.run_eq (Nat.pos_of_ne_zero hk0) ⟨lo, hlo_lt.trans hk⟩ le_rfl hlo_lt
              have h2 := hnode_mono ⟨lo, hlo_lt.trans hk⟩ ⟨k, hk⟩ hlo_lt.le
              exact (lt_or_ge i.val lo).elim
                (fun hlt => (hinv.prev_lt ((Nat.zero_le _).trans_lt hlt) i hlt).trans_le (h1 ▸ h2))
                fun hge => (hinv.run_eq (Nat.pos_of_ne_zero hk0) i hge hi).symm ▸
                  lt_of_le_of_ne (h1.symm ▸ h2) (Ne.symm heq)
            frontier_eq := hpost.frontier_eq.trans hinv.frontier_eq, wf := hpost.wf
            low_addr_eq := fun a ha => (hmod_sl.2 a (ha.trans_le ((Nat.le_add_right _ _).trans hfr))
              fun m => absurd (Set.mem_Ico.mp m).1 (not_le_of_gt ha)).trans (hinv.low_addr_eq a ha)
            outside_eq := fun o d h => (hpost.outside_eq o d h).trans (hinv.outside_eq o d h)
            perm_ok := hpost.perm_ok }⟩)).mono (by omega) fun _ _ h => h
        simp only [hpost.card_eq, Nat.add_mul, Nat.one_mul]
        omega
  obtain ⟨hvh, hcost, hmod, hpot, hinv₁⟩ := framedTriple_iff_realization.mp hft
  exact ⟨⟨tb, cap, hbuf, hlen_cap, hk, hinv.lo_le, hfit_len, h3w, fun h0 _ =>
      (slice_flush_step hinv.wf hbuf hfits hlen_cap hcnt_buf hfit_len hid_lt (hinv.lo_lt h0) hk.le
        (hinv.run_eq h0) hinv.prev_lt hfix hnode hmem hsort).1⟩, hvh,
    (Nat.add_le_add_left hcost _).trans hpot, hmod, hinv₁⟩

/-- Potential-based specification for `leafSortScanLoopProg` via `iterate_potential_spec`:
establishes `LeafSortScanLoopPre`, `ValidHistory`, amortized run-count cost bound, and
`LeafScanInv` after scanning all `e.len` items. -/
private theorem leafSortScanLoop_spec {w tb cap : ℕ} {e : LeafSortEnv}
    {orig : Fin e.len → ItemTuple} {nodeOf : ℕ → ℕ}
    (hnode_eq : ∀ i : Fin e.len, (orig i).f3 = nodeOf i.val)
    (hnode_mono : ∀ i₁ i₂ : Fin e.len, i₁.val ≤ i₂.val → nodeOf i₁.val ≤ nodeOf i₂.val)
    (h3w : 3 < 2 ^ w) (hlen_cap : e.len ≤ cap)
    (hcnt_buf : e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ e.buf.itemsBitOff)
    (hfit_len : Fits w e.len) (hid_lt : ∀ i : Fin e.len, (orig i).f0 < 2 ^ e.idBits)
    (s₀ : Memory.State) (hwf₀ : Memory.WellFormed w s₀) (hbuf₀ : ItemBufValid w tb cap e.buf s₀)
    (horig : ∀ i : Fin e.len, readItemTuple e.buf s₀.mem i.val = orig i)
    (hfits : ∀ s_t : Memory.State, s_t.frontier = s₀.frontier →
      ∀ sl, sl ≤ e.len → PairRadixValid w tb (e.slice 0 sl).toRadix s_t) :
    let prog := leafSortScanLoopProg ((e, ⟨0, 0, 0⟩), e.len)
    LeafSortScanLoopPre w ((e, ⟨0, 0, 0⟩), e.len) s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
    memoryCost prog s₀ ≤
      2 * e.len + ((Finset.range ((Memory.spec 0).clientResult s₀ prog).lo).image nodeOf).card *
        (40 * 2 ^ e.radBits) + 250 * ((Memory.spec 0).clientResult s₀ prog).lo ∧
    LeafScanInv w e orig nodeOf s₀ e.len ((Memory.spec 0).clientResult s₀ prog)
      ((Memory.spec 0).clientState s₀ prog) := by
  let totalPot :=
    ((Finset.range e.len).image nodeOf).card * (40 * 2 ^ e.radBits) + 250 * e.len
  let prefPot (lo : ℕ) :=
    ((Finset.range lo).image nodeOf).card * (40 * 2 ^ e.radBits) + 250 * lo
  have hpref_le {lo : ℕ} (hlo : lo ≤ e.len) : prefPot lo ≤ totalPot :=
    Nat.add_le_add (Nat.mul_le_mul_right _
      (Finset.card_le_card (Finset.image_subset_image (Finset.range_mono hlo))))
      (Nat.mul_le_mul_left 250 hlo)
  obtain ⟨hsafe, hvh, hpot, _, hinv₁⟩ := iterate_potential_spec
    leafSortScanStepProg LeafSortScanStepPre w e 2 e.len
    (fun k st s => LeafScanInv w e orig nodeOf s₀ k st s)
    (fun _ st _ => totalPot - prefPot st.lo)
    (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w))
    (fun k hk st s hinv => by
      rcases st with ⟨sk, lo, uCur⟩
      obtain rfl : sk = k := hinv.k_eq
      obtain ⟨hpre, hvh_s, hcost_s, hmod_s, hinv'⟩ := leafSortScanStep_spec hnode_eq hnode_mono
        (hfits s hinv.frontier_eq) (hbuf₀.of_frontier hinv.frontier_eq.symm.le) hlen_cap hcnt_buf
        hfit_len h3w hid_lt hk hinv
      have hp0 := hpref_le (hinv.lo_le.trans hk.le)
      have hp1 := hpref_le (hinv'.lo_le.trans hk)
      dsimp only [prefPot] at hp0 hp1 ⊢
      exact ⟨hpre, hvh_s, by omega, hmod_s, hinv'⟩)
    ⟨0, 0, 0⟩ s₀
    { k_eq := rfl, lo_le := le_rfl, lo_lt := fun h => absurd h (Nat.lt_irrefl 0)
      run_eq := fun h => absurd h (Nat.lt_irrefl 0)
      prev_lt := fun h => absurd h (Nat.lt_irrefl 0)
      frontier_eq := rfl, wf := hwf₀, low_addr_eq := fun _ _ => rfl
      outside_eq := fun _ _ _ => rfl, perm_ok := ⟨Equiv.refl _, fun _ _ => rfl, fun _ => rfl,
        horig, fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩ }
  have hp_end := hpref_le hinv₁.lo_le
  have hp_zero : prefPot 0 = 0 := by
    simp only [prefPot, Finset.range_zero, Finset.image_empty, Finset.card_empty, Nat.zero_mul,
      Nat.mul_zero, Nat.add_zero]
  rw [hp_zero, Nat.sub_zero] at hpot
  dsimp only [leafSortScanLoopProg, LeafSortScanLoopPre]
  dsimp only [prefPot] at hp_end hpot
  exact ⟨hsafe, hvh, by omega, hinv₁⟩

/-- Parameter-free program scanning an entire `e.len`-item monotonic-`f3` buffer in `e.buf` and
sorting every constant-`f3` run in place by compressed leaf ID `f0`. -/
private def sortLeafRunsGenProg (e : LeafSortEnv) : Memory.Prog Unit :=
    if 1 < e.len then do
      let st ← leafSortScanLoopProg ((e, ⟨0, 0, 0⟩), e.len)
      let sl : LeafSortSliceEnv :=
        { buf := e.buf, arrBitOff := e.arrBitOff, tmpBitOff := e.tmpBitOff,
          cntBitOff := e.cntBitOff, idBits := e.idBits, radBits := e.radBits,
          ptrBits := e.ptrBits, lo := st.lo, segLen := e.len - st.lo }
      sortLeafSliceGenProg sl
    else pure ()

private structure SortLeafRunsBranchPre (w : ℕ) (e : LeafSortEnv) (s₀ : Memory.State) : Prop where
  fits_len : Fits w e.len
  scan_safe : LeafSortScanLoopPre w ((e, ⟨0, 0, 0⟩), e.len) s₀
  lo_le :
    ((Memory.spec 0).clientResult s₀ (leafSortScanLoopProg ((e, ⟨0, 0, 0⟩), e.len))).lo ≤ e.len
  flush_pre :
    let st := (Memory.spec 0).clientResult s₀ (leafSortScanLoopProg ((e, ⟨0, 0, 0⟩), e.len))
    let s₁ := (Memory.spec 0).clientState s₀ (leafSortScanLoopProg ((e, ⟨0, 0, 0⟩), e.len))
    SortLeafSlicePre w (e.slice st.lo (e.len - st.lo)) s₁

private structure SortLeafRunsPreBody (w : ℕ) (e : LeafSortEnv) (s₀ : Memory.State) : Prop where
  one_lt_two_pow : 1 < 2 ^ w
  if_gt : 1 < e.len → SortLeafRunsBranchPre w e s₀

/-- Safety domain for `sortLeafRunsGenProg`. -/
private def SortLeafRunsPre (w : ℕ) (e : LeafSortEnv) (s₀ : Memory.State) : Prop :=
  SortLeafRunsPreBody w e s₀

/-- Postcondition of `sortLeafRunsGenProg e`. -/
private structure SortLeafRunsPost (w : ℕ) (e : LeafSortEnv) (nodeOf : ℕ → ℕ)
    (s₀ s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Words strictly below `e.buf.streamBase` are untouched. -/
  low_addr_eq : ∀ a < e.buf.streamBase, s'.mem a = s₀.mem a
  /-- Bitstream regions outside `[e.arrBitOff, e.buf.itemsBitOff + e.len * e.buf.stride)` are
  preserved. -/
  outside_eq :
    ∀ off wd, (off + wd ≤ e.arrBitOff ∨ e.buf.itemsBitOff + e.len * e.buf.stride ≤ off) →
      readBitsAt e.buf.streamBase off wd w s'.mem = readBitsAt e.buf.streamBase off wd w s₀.mem
  /-- Existence of a run-preserving permutation `τ` sorting each constant-`nodeOf` run by `f0`. -/
  perm_sorted :
    ∃ τ : Equiv.Perm (Fin e.len),
      (∀ i : Fin e.len, nodeOf (τ i).val = nodeOf i.val) ∧
      (∀ i : Fin e.len, readItemTuple e.buf s'.mem i.val = readItemTuple e.buf s₀.mem (τ i).val) ∧
      (∀ i₁ i₂ : Fin e.len, i₁.val ≤ i₂.val → nodeOf i₁.val = nodeOf i₂.val →
        (readItemTuple e.buf s₀.mem (τ i₁).val).f0 ≤ (readItemTuple e.buf s₀.mem (τ i₂).val).f0)

/-- Parameter-free (`¬ReadsWidth`, `work = 0`) `Realizes .exact` certificate for
`sortLeafRunsGenProg`. -/
private theorem realizes_sortLeafRunsGen :
    Realizes .exact sortLeafRunsGenProg WordEncoding.encode WordEncoding.encode
      SortLeafRunsPre (fun _ _ => 0) := by
  realize [realizes_leafSortScanLoop, realizes_sortLeafSliceGen]
  all_goals (
    try rw [clientState_width] at *
    try rw [clientResult_width] at *
    dsimp only [SortLeafRunsPre, LeafSortEnv.slice, Fits] at *
    first
      | exact h.one_lt_two_pow
      | exact (h.if_gt ‹_›).scan_safe
      | exact (h.if_gt ‹_›).flush_pre
      | (have := h.one_lt_two_pow
         have := (h.if_gt ‹_›).fits_len
         have := (h.if_gt ‹_›).lo_le
         dsimp only [Fits] at *
         omega))

/-- Run-count-parameterized specification for `sortLeafRunsGenProg e`. -/
private theorem sortLeafRuns_spec {w tb cap : ℕ} {e : LeafSortEnv} {nodeOf : ℕ → ℕ}
    {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (hbuf₀ : ItemBufValid w tb cap e.buf s₀)
    (hfits : ∀ s_t : Memory.State, s_t.frontier = s₀.frontier →
      ∀ sl, sl ≤ e.len → PairRadixValid w tb (e.slice 0 sl).toRadix s_t)
    (h3w : 3 < 2 ^ w) (hlen_cap : e.len ≤ cap)
    (hcnt_buf : e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ e.buf.itemsBitOff)
    (hfit_len : Fits w e.len)
    (hid_lt : ∀ i : Fin e.len, (readItemTuple e.buf s₀.mem i.val).f0 < 2 ^ e.idBits)
    (hnode_eq : ∀ i : Fin e.len, (readItemTuple e.buf s₀.mem i.val).f3 = nodeOf i.val)
    (hnode_mono : ∀ i₁ i₂ : Fin e.len, i₁.val ≤ i₂.val → nodeOf i₁.val ≤ nodeOf i₂.val) :
    let prog := sortLeafRunsGenProg e
    let s' := (Memory.spec 0).clientState s₀ prog
    SortLeafRunsPre w e s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
    memoryCost prog s₀ ≤
      252 * e.len + ((Finset.range e.len).image nodeOf).card * (40 * 2 ^ e.radBits) ∧
    SortLeafRunsPost w e nodeOf s₀ s' := by
  intro prog s'
  by_cases hgt : 1 < e.len
  · obtain ⟨hlp_is, hlp_vh, hlp_mc, hinv₁⟩ :=
      leafSortScanLoop_spec hnode_eq hnode_mono h3w hlen_cap hcnt_buf hfit_len hid_lt s₀ hwf₀
        hbuf₀ (fun _ => rfl) hfits
    set s₁ := (Memory.spec 0).clientState s₀ (leafSortScanLoopProg ((e, ⟨0, 0, 0⟩), e.len))
    obtain ⟨τ₁, hτ1_fix, hτ1_node, hτ1_mem, hτ1_sort⟩ := hinv₁.perm_ok
    obtain ⟨hfl_pre, hfl_ft⟩ := slice_flush_step hinv₁.wf
      (hbuf₀.of_frontier hinv₁.frontier_eq.symm.le) (hfits s₁ hinv₁.frontier_eq) hlen_cap hcnt_buf
      hfit_len hid_lt (hinv₁.lo_lt (by omega)) le_rfl (hinv₁.run_eq (by omega)) hinv₁.prev_lt
      hτ1_fix hτ1_node hτ1_mem hτ1_sort
    obtain ⟨hfl_vh, hfl_cost, hfl_mod, _⟩ := framedTriple_iff_realization.mp hfl_ft
    obtain ⟨⟨⟩, s_end, -, hsend_eq, -, -, hpost⟩ := hfl_ft.exists_eq
    obtain ⟨τ₀, _, hτ_node, hτ_mem, hτ_sort⟩ := hpost.perm_ok
    obtain ⟨_, _, _, _, _, _, hfr₀⟩ := hbuf₀
    have hprog_eq : prog = (leafSortScanLoopProg ((e, ⟨0, 0, 0⟩), e.len) >>= fun st' =>
        sortLeafSliceGenProg (e.slice st'.lo (e.len - st'.lo))) := by
      dsimp only [prog, sortLeafRunsGenProg, LeafSortEnv.slice]
      rw [ite_eq_left hgt]
    have hs'_eq : s' = s_end :=
      (congrArg (fun p => (Memory.spec 0).clientState s₀ p) hprog_eq).trans
        ((StateTransitionSpec.clientState_bind _ _ _).trans hsend_eq)
    refine ⟨⟨by omega, fun _ => ⟨hfit_len, hlp_is, hinv₁.lo_le, hfl_pre⟩⟩, ?_, ?_,
      { frontier_eq := hs'_eq ▸ hpost.frontier_eq.trans hinv₁.frontier_eq, wf := hs'_eq ▸ hpost.wf
        low_addr_eq := fun a ha => hs'_eq ▸
          ((congrArg (fun st' : Memory.State => st'.mem a) hsend_eq).symm.trans
            (hfl_mod.2 a (ha.trans_le ((Nat.le_add_right _ _).trans (hinv₁.frontier_eq ▸ hfr₀)))
              fun hm => absurd (Set.mem_Ico.mp hm).1 (not_le_of_gt ha))).trans
            (hinv₁.low_addr_eq a ha)
        outside_eq := fun off wd hd =>
          hs'_eq ▸ (hpost.outside_eq off wd hd).trans (hinv₁.outside_eq off wd hd)
        perm_sorted := ⟨τ₀, hτ_node, fun i => hs'_eq ▸ hτ_mem i,
          fun i₁ i₂ h12 heq => hτ_sort i₁ i₂ h12 i₂.isLt heq⟩ }⟩
    · rw [hprog_eq, validHistory_bind', clientState_width, clientResult_width]
      exact ⟨hlp_vh, hfl_vh⟩
    · rw [hprog_eq, memoryCost_bind', hpost.card_eq, Nat.add_mul, Nat.one_mul]
      dsimp only [s₁] at hfl_cost
      have := hinv₁.lo_le
      omega
  · have hprog_p : prog = pure () := by
      dsimp only [prog, sortLeafRunsGenProg]
      rw [ite_eq_right hgt]
    have hs'_eq : s' = s₀ := congrArg (fun p => (Memory.spec 0).clientState s₀ p) hprog_p
    refine ⟨⟨by omega, fun h => absurd h hgt⟩, hprog_p ▸ trivial,
      hprog_p ▸ (memoryCost_pure () s₀).symm ▸ Nat.zero_le _,
      { frontier_eq := hs'_eq ▸ rfl, wf := hs'_eq ▸ hwf₀, low_addr_eq := fun _ _ => hs'_eq ▸ rfl
        outside_eq := fun _ _ _ => hs'_eq ▸ rfl
        perm_sorted := ⟨Equiv.refl _, fun _ => rfl, fun _ => hs'_eq ▸ rfl, fun i₁ i₂ _ _ =>
          le_of_eq (congrArg (fun i : Fin e.len => (readItemTuple e.buf s₀.mem i.val).f0) (Fin.ext
            ((Nat.lt_one_iff.mp (lt_of_lt_of_le i₁.isLt (Nat.not_lt.mp hgt))).trans
              (Nat.lt_one_iff.mp (lt_of_lt_of_le i₂.isLt (Nat.not_lt.mp hgt))).symm)))⟩ }⟩

/-! ## Section 3: Canonical `TreeLayout` Driver and Specification -/

private def mkLeafSortEnv (tl : TreeLayout) (len : ℕ) : LeafSortEnv :=
  let fb := tl.dfs.descFieldBits
  let ib := Nat.log 2 tl.mm.uLeaf
  let buf : ItemBufEnv :=
    { w := tl.mm.w, streamBase := tl.mm.streamBase,
      itemsBitOff := tl.wl.workSubtreeItemsOff, fieldBits := fb, stride := 6 * fb + 1 }
  { buf := buf, arrBitOff := tl.wl.workRadixArrOff, tmpBitOff := tl.wl.workRadixTmpOff,
    cntBitOff := tl.wl.workRadixCntOff, idBits := ib, radBits := (ib + 3) / 4,
    ptrBits := tl.fe.ptrBits, len := len }

/-- Parameter-free (`¬ReadsWidth`) Word-RAM program sorting every leaf run in
`workSubtreeItemsOff[0 .. len - 1]` in place by compressed leaf ID `f0`. -/
def sortLeavesByIdGenProg : TreeLayout × ℕ → Memory.Prog Unit
  | (tl, len) =>
    if 1 < len then do
      let ib ← natLog2Prog tl.mm.uLeaf
      let fb := tl.dfs.descFieldBits
      let buf : ItemBufEnv :=
        { w := tl.mm.w, streamBase := tl.mm.streamBase,
          itemsBitOff := tl.wl.workSubtreeItemsOff, fieldBits := fb, stride := 6 * fb + 1 }
      let e : LeafSortEnv :=
        { buf := buf, arrBitOff := tl.wl.workRadixArrOff, tmpBitOff := tl.wl.workRadixTmpOff,
          cntBitOff := tl.wl.workRadixCntOff, idBits := ib, radBits := (ib + 3) / 4,
          ptrBits := tl.fe.ptrBits, len := len }
      sortLeafRunsGenProg e
    else pure ()

private structure SortLeavesByIdBranchPre (w : ℕ) (tl : TreeLayout) (len : ℕ)
    (s₀ : Memory.State) : Prop where
  six_lt_two_pow : 6 < 2 ^ w
  fits_stride : Fits w (6 * tl.dfs.descFieldBits + 1)
  fits_idBits_add_three : Fits w (Nat.log 2 tl.mm.uLeaf + 3)
  runs_pre : SortLeafRunsPre w (mkLeafSortEnv tl len) s₀

private structure SortLeavesByIdPreBody (w : ℕ) (tl : TreeLayout) (len : ℕ)
    (s₀ : Memory.State) : Prop where
  one_lt_two_pow : 1 < 2 ^ w
  if_gt : 1 < len → SortLeavesByIdBranchPre w tl len s₀

/-- Safety domain for `sortLeavesByIdGenProg`. -/
def SortLeavesByIdPre (w : ℕ) : TreeLayout × ℕ → Memory.State → Prop
  | (tl, len), s₀ => SortLeavesByIdPreBody w tl len s₀

/-- Postcondition of `sortLeavesByIdGenProg (canonicalTreeLayout h w base, len)`. -/
structure SortLeavesByIdPost
    {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max)
    (w base len : ℕ) (g : (canonicalSchedule h).SeedAssignment)
    (xk : Fin len → Fin (canonicalSchedule h).paddedUniv)
    (s₀ s' : Memory.State) : Prop where
  /-- Memory frontier is unchanged. -/
  frontier_eq : s'.frontier = s₀.frontier
  /-- Post-state remains `w`-bit word well-formed. -/
  wf : Memory.WellFormed w s'
  /-- Words below `streamBase` are untouched. -/
  low_addr_eq : ∀ a < (canonicalTreeLayout h w base).mm.streamBase, s'.mem a = s₀.mem a
  /-- Words at or above `s₀.frontier` are untouched. -/
  high_addr_eq : ∀ a, s₀.frontier ≤ a → s'.mem a = s₀.mem a
  /-- Bitstream regions outside `[workRadixArrOffOf P, workBucketCntOffOf P)` are preserved. -/
  outside_eq :
    ∀ off wd,
      (off + wd ≤ workRadixArrOffOf (canonicalSchedule h) ∨
        workBucketCntOffOf (canonicalSchedule h) ≤ off) →
      readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s'.mem =
        readBitsAt (canonicalTreeLayout h w base).mm.streamBase off wd w s₀.mem
  /-- Existence of a permutation `τ` sorting the item buffer lexicographically by
  `(nodeAt depth, idAt depth)`. -/
  perm_sorted :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let buf : ItemBufEnv :=
      { w := w, streamBase := tl.mm.streamBase,
        itemsBitOff := workSubtreeItemsOffOf P,
        fieldBits := descFieldBits P, stride := 6 * descFieldBits P + 1 }
    ∃ τ : Equiv.Perm (Fin len),
      (∀ k : Fin len, readItemTuple buf s'.mem k.val = readItemTuple buf s₀.mem (τ k).val) ∧
      (∀ k₁ k₂ : Fin len, k₁.val ≤ k₂.val →
        (g.nodeAt P.depth le_rfl (xk (τ k₁))).val <
          (g.nodeAt P.depth le_rfl (xk (τ k₂))).val ∨
        ((g.nodeAt P.depth le_rfl (xk (τ k₁))).val =
          (g.nodeAt P.depth le_rfl (xk (τ k₂))).val ∧
          (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk (τ k₁))).val ≤
            (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk (τ k₂))).val))

/-- Parameter-free (`¬ReadsWidth`) `Realizes .exact` certificate for `sortLeavesByIdGenProg`
(register work `Nat.log 2 tl.mm.uLeaf + 2`, `memoryCost` untouched). -/
theorem realizes_sortLeavesByIdGen :
    Realizes .exact sortLeavesByIdGenProg WordEncoding.encode WordEncoding.encode
      SortLeavesByIdPre (fun (tl, _) _ => Nat.log 2 tl.mm.uLeaf + 2) := by
  realize [realizes_natLog2Prog, realizes_sortLeafRunsGen] cases ⟨tl, len⟩
  all_goals (
    have hns := natLog2Prog_spec w tl.mm.uLeaf s
    obtain ⟨_, _, _, hst, hres⟩ := framedTriple_iff_realization.mp hns
    rw [clientState_width] at *
    rw [clientResult_width] at *
    rw [hst] at *
    rw [hres] at *
    dsimp only [SortLeavesByIdPre, mkLeafSortEnv, Fits] at *
    try split_ifs at *
    all_goals (
      first
        | exact (h.if_gt (by omega)).runs_pre
        | (have h1 := h.one_lt_two_pow
           try (
             have hb := h.if_gt (by omega)
             have := hb.six_lt_two_pow
             have := hb.fits_stride
             have := hb.fits_idBits_add_three
             dsimp only [Fits] at *)
           omega)))

private structure CanonicalIdBitsBounds {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) : Prop where
  idBits_le : (canonicalSchedule h).idBits (canonicalSchedule h).depth ≤
    (canonicalSchedule h).idBits 1
  radBits_le : ((canonicalSchedule h).idBits (canonicalSchedule h).depth + 3) / 4 ≤
    maxRadBitsOf (canonicalSchedule h)
  two_pow_radBits_le : 2 ^ (((canonicalSchedule h).idBits (canonicalSchedule h).depth + 3) / 4) ≤
    4 * (canonicalSchedule h).nFloor (canonicalSchedule h).depth

private theorem canonical_idBits_depth_le_one {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) :
    CanonicalIdBitsBounds h := by
  let P := canonicalSchedule h
  have h1d : 1 ≤ P.depth := Nat.one_le_of_lt P.two_le_depth
  have hid_le : P.idBits P.depth ≤ P.idBits 1 := idBits_anti_of_le P le_rfl h1d le_rfl
  have hrad_le : (P.idBits P.depth + 3) / 4 ≤ maxRadBitsOf P := by
    dsimp only [maxRadBitsOf]
    omega
  have hnf6 : 6 ≤ P.nFloor P.depth :=
    (canonicalSchedule_concentrationReady h).six_le_nFloor P.depth le_rfl
  set c := Nat.clog 2 (2 * max (P.nFloor P.depth) 1)
  have hrad_eq : (P.idBits P.depth + 3) / 4 = c := by
    rw [canonicalSchedule_idBits_eq h P.depth]
    dsimp only [idBits]
    rw [← canonicalSchedule_nFloor_eq h P.depth]
    change (4 * c + 3) / 4 = c
    omega
  have h2c : 2 ^ c ≤ 4 * P.nFloor P.depth := by
    have hpow : 2 ^ c ≤ 2 * (2 * max (P.nFloor P.depth) 1) :=
      Nat.pow_clog_le_mul Nat.one_lt_two (by omega)
    rw [max_eq_left (by omega : 1 ≤ P.nFloor P.depth)] at hpow
    omega
  exact ⟨hid_le, hrad_le, hrad_eq ▸ h2c⟩

private structure CanonicalLeafSortBounds
    {U V n R p_min q_min p_max q_max : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (w base s_fr : ℕ) : Prop where
  six_lt_two_pow : 6 < 2 ^ w
  idBits_lt_w : (canonicalSchedule h).idBits (canonicalSchedule h).depth < w
  fits_stride : Fits w (6 * descFieldBits (canonicalSchedule h) + 1)
  fits_idBits_add_three : Fits w ((canonicalSchedule h).idBits (canonicalSchedule h).depth + 3)
  descFieldBits_pos : 1 ≤ descFieldBits (canonicalSchedule h)
  descFieldBits_le : descFieldBits (canonicalSchedule h) ≤ w
  ptrBits_pos : 1 ≤ ptrBitsOf (canonicalSchedule h)
  ptrBits_le : ptrBitsOf (canonicalSchedule h) ≤ w
  workMax_lt : workMaxSubtreeItems (canonicalSchedule h) < 2 ^ ptrBitsOf (canonicalSchedule h)
  workBucketCnt_lt : workBucketCntOffOf (canonicalSchedule h) < layoutTotalBits h
  fits_totalBits : Fits w (layoutTotalBits h)
  stream_le_frontier :
    (canonicalTreeLayout h w base).mm.streamBase + packedWords (layoutTotalBits h) 1 w ≤ s_fr

private theorem canonical_leafSort_bounds {U V n R p_min q_min p_max q_max w base s_fr : ℕ}
    (h : ValidRegime U V n R p_min q_min p_max q_max) (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s_fr) :
    CanonicalLeafSortBounds h w base s_fr := by
  let P := canonicalSchedule h
  have hw300 : 301 ≤ w := by
    have hlog_pos : 0 < Nat.log 2 n := lt_of_lt_of_le (by decide) h.four_le_log
    have h301 : 301 ≤ Nat.log 2 n :=
      Nat.lt_of_le_of_lt h.three_hundred_le_log_log (Nat.log_lt_self _ hlog_pos.ne')
    have h2n := h.two_le_n
    have h2U := h.two_mul_n_le_univ
    have hpow : 2 ^ Nat.log 2 n < 2 ^ w :=
      (Nat.pow_log_le_self 2 (by omega)).trans_lt (by omega)
    exact Nat.lt_of_lt_of_le h301
      (Nat.le_of_lt ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hpow))
  have hid_lt_w : P.idBits P.depth < w := by
    have h2 := two_mul_two_pow_idBits_lt_univ h (Nat.one_le_of_lt P.two_le_depth) le_rfl
    by_contra hge
    have hlt_U : 2 ^ P.idBits P.depth < U := by
      dsimp only [P] at h2 ⊢
      omega
    exact absurd ((Nat.pow_le_pow_right Nat.two_pos (by omega : w ≤ P.idBits P.depth)).trans_lt
      hlt_U) (not_lt_of_ge hU)
  have h6m (m : ℕ) (hm : 13 ≤ m) : 6 * m + 1 < 2 ^ m := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm13 : m = 12
      · subst hm13
        decide
      · have := ih (by omega)
        rw [pow_succ]
        omega
  obtain ⟨hfb1, hfbw⟩ := canonical_descFieldBits_bounds h hU
  obtain ⟨hpb1, hpbw⟩ := canonical_ptrBits_bounds h hU
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h hU hV
  have hwm_lt := workRadixArr_le_forest P
  have hf_lt := forestBitOff_lt_layoutTotalBits h
  have hwbc_lt : workBucketCntOffOf P < layoutTotalBits h := by
    have : workBucketCntOffOf P ≤ workRootPrefOffOf P := Nat.le_add_right _ _
    dsimp only [P] at hwm_lt hf_lt this ⊢
    omega
  dsimp only [P] at hid_lt_w
  exact
    { six_lt_two_pow := lt_of_lt_of_le (by decide : 6 < 2 ^ 13)
        (Nat.pow_le_pow_right Nat.two_pos (by omega))
      idBits_lt_w := hid_lt_w
      fits_stride := lt_of_le_of_lt (by omega) (h6m w (by omega))
      fits_idBits_add_three := lt_of_le_of_lt (by omega) (h6m w (by omega))
      descFieldBits_pos := hfb1, descFieldBits_le := hfbw
      ptrBits_pos := hpb1, ptrBits_le := hpbw
      workMax_lt := canonical_workMax_lt_two_pow_ptrBits h
      workBucketCnt_lt := hwbc_lt, fits_totalBits := hfit_tb
      stream_le_frontier := canonical_streamBase_add_eq h ▸ hfr }

private theorem card_image_le_subtreeCount {P : TreeSchedule} {g : P.SeedAssignment}
    {lvl0 subRoot len : ℕ} (hlvl0_d : lvl0 ≤ P.depth) (hu₀ : subRoot < P.numNodes lvl0)
    {xk : Fin len → Fin P.paddedUniv}
    (hxk_node : ∀ k : Fin len, g.nodeAt lvl0 hlvl0_d (xk k) = ⟨subRoot, hu₀⟩)
    (nodeOf : ℕ → ℕ)
    (hnode : ∀ i : Fin len, nodeOf i.val = (g.nodeAt P.depth le_rfl (xk i)).val) :
    ((Finset.range len).image nodeOf).card ≤ subtreeCount P lvl0 P.depth := by
  refine (Finset.card_le_card (t := Finset.Ico (subtreeBase P lvl0 subRoot P.depth)
      (subtreeBase P lvl0 subRoot P.depth + subtreeCount P lvl0 P.depth)) fun v hv => by
    rcases Finset.mem_image.mp hv with ⟨i, hi, rfl⟩
    rw [hnode ⟨i, Finset.mem_range.mp hi⟩]
    exact Finset.mem_Ico.mpr ((inSubtree_iff_range P ⟨subRoot, hu₀⟩ _).mp ⟨hlvl0_d,
      (g.ancestorAt_nodeAt hlvl0_d le_rfl _).trans
        (hxk_node ⟨i, Finset.mem_range.mp hi⟩)⟩).2).trans_eq
    (by rw [Nat.card_Ico, Nat.add_sub_cancel_left])

private theorem sortLeavesById_mk_env_valid {U V n R p_min q_min p_max q_max w base len : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hlen_wm : len ≤ workMaxSubtreeItems (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let e := mkLeafSortEnv tl len
    e.idBits = P.idBits P.depth ∧ e.radBits = (P.idBits P.depth + 3) / 4 ∧
    e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ e.buf.itemsBitOff ∧
    Fits w len ∧ ItemBufValid w (layoutTotalBits h) (workMaxSubtreeItems P) e.buf s₀ ∧
    (∀ s_t : Memory.State, s_t.frontier = s₀.frontier →
      ∀ sl, sl ≤ len → PairRadixValid w (layoutTotalBits h) (e.slice 0 sl).toRadix s_t) := by
  intro P tl e
  have hb := canonical_leafSort_bounds h hU hV hfr
  obtain ⟨hid_le, hrad_le, _⟩ := canonical_idBits_depth_le_one h
  have hib_eq : e.idBits = P.idBits P.depth := Nat.log_pow Nat.one_lt_two _
  have hrb_eq : e.radBits = (P.idBits P.depth + 3) / 4 := congrArg (fun x => (x + 3) / 4) hib_eq
  have hcnt_buf : e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ e.buf.itemsBitOff :=
    hrb_eq.symm ▸
      Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right Nat.two_pos hrad_le)) _
  refine ⟨hib_eq, hrb_eq, hcnt_buf, hb.fits_totalBits.of_le ((hlen_wm.trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _))).trans
      hb.workBucketCnt_lt.le), ⟨rfl, hb.descFieldBits_pos, hb.descFieldBits_le, rfl,
      hb.workBucketCnt_lt.le, hb.fits_totalBits, hb.stream_le_frontier⟩, fun s_t hfr_t sl hsl => ?_⟩
  dsimp only [LeafSortEnv.slice, LeafSortSliceEnv.toRadix]
  have hm_pair : sl * (e.idBits + e.ptrBits) ≤
      workMaxSubtreeItems P * (P.idBits 1 + ptrBitsOf P) :=
    hib_eq.symm ▸ Nat.mul_le_mul (hsl.trans hlen_wm) (Nat.add_le_add_right hid_le _)
  exact ⟨rfl, hib_eq.symm ▸ hb.idBits_lt_w.le, hb.ptrBits_le,
    show Nat.log 2 tl.mm.uLeaf ≤ 4 * ((Nat.log 2 tl.mm.uLeaf + 3) / 4) by omega,
    hb.ptrBits_pos, hb.ptrBits_le, (hsl.trans hlen_wm).trans_lt hb.workMax_lt,
    Nat.add_le_add_left hm_pair _, Nat.add_le_add_left hm_pair _,
    hcnt_buf.trans ((Nat.le_add_right _ _).trans hb.workBucketCnt_lt.le),
    hb.fits_totalBits, hfr_t ▸ hb.stream_le_frontier⟩

private theorem sortLeavesById_cost_le {P : TreeSchedule} {lvl0 len radBits cost : ℕ}
    {nodeOf : ℕ → ℕ} (hlvl0_d : lvl0 ≤ P.depth) (hlen_hi : len ≤ 2 * P.nFloor lvl0)
    (hcard_le : ((Finset.range len).image nodeOf).card ≤ subtreeCount P lvl0 P.depth)
    (h2rad_le : 2 ^ radBits ≤ 4 * P.nFloor P.depth)
    (hcost : cost ≤ 252 * len + ((Finset.range len).image nodeOf).card * (40 * 2 ^ radBits)) :
    cost ≤ 1130 * ∑ j ∈ Finset.Icc lvl0 P.depth, subtreeCount P lvl0 j * P.nFloor j := by
  have h1 : subtreeCount P lvl0 lvl0 = 1 := by
    simp only [subtreeCount, DfsCoordSpec.cumBranchFrom, Nat.sub_self, pow_zero]
  have hnf_le := ((Nat.one_mul (P.nFloor lvl0)).symm.trans
    (congrArg (· * P.nFloor lvl0) h1.symm)).trans_le
    (Finset.single_le_sum (f := fun j => subtreeCount P lvl0 j * P.nFloor j)
      (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hlvl0_d⟩))
  have hleaf_le := Finset.single_le_sum (f := fun j => subtreeCount P lvl0 j * P.nFloor j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨hlvl0_d, le_rfl⟩)
  have hmul : ((Finset.range len).image nodeOf).card * (40 * 2 ^ radBits) ≤
      160 * (subtreeCount P lvl0 P.depth * P.nFloor P.depth) :=
    (Nat.mul_le_mul hcard_le (by omega : 40 * 2 ^ radBits ≤ 160 * P.nFloor P.depth)).trans_eq
      (Nat.mul_left_comm _ _ _)
  omega

/-- End-to-end specification of `sortLeavesByIdGenProg` on `canonicalTreeLayout h w base`:
establishes `SortLeavesByIdPre`, `ValidHistory`, `memoryCost ≤ 1130 * S_sum`, and
`SortLeavesByIdPost`. -/
theorem sortLeavesById_spec
    {U V n R p_min q_min p_max q_max w base lvl0 subRoot len : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max}
    {g : (canonicalSchedule h).SeedAssignment}
    {xk : Fin len → Fin (canonicalSchedule h).paddedUniv}
    {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w)
    (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hwf₀ : Memory.WellFormed w s₀)
    (hlvl0_d : lvl0 ≤ (canonicalSchedule h).depth)
    (hu₀ : subRoot < (canonicalSchedule h).numNodes lvl0)
    (hlen_wm : len ≤ workMaxSubtreeItems (canonicalSchedule h))
    (hlen_hi : len ≤ 2 * (canonicalSchedule h).nFloor lvl0)
    (hxk_node : ∀ k : Fin len,
      g.nodeAt lvl0 hlvl0_d (xk k) = ⟨subRoot, hu₀⟩)
    (hxk_mono : ∀ k₁ k₂ : Fin len, k₁.val ≤ k₂.val →
      (g.nodeAt (canonicalSchedule h).depth le_rfl (xk k₁)).val ≤
        (g.nodeAt (canonicalSchedule h).depth le_rfl (xk k₂)).val)
    (hbuf₀ :
      let P := canonicalSchedule h
      let tl := canonicalTreeLayout h w base
      let buf : ItemBufEnv :=
        { w := w, streamBase := tl.mm.streamBase,
          itemsBitOff := workSubtreeItemsOffOf P,
          fieldBits := descFieldBits P, stride := 6 * descFieldBits P + 1 }
      ∀ k : Fin len,
        (readItemTuple buf s₀.mem k.val).f0 =
          (g.idAt P.depth (Nat.one_le_of_lt P.two_le_depth) le_rfl (xk k)).val ∧
        (readItemTuple buf s₀.mem k.val).f3 =
          (g.nodeAt P.depth le_rfl (xk k)).val) :
    let P := canonicalSchedule h
    let tl := canonicalTreeLayout h w base
    let prog := sortLeavesByIdGenProg (tl, len)
    let s' := (Memory.spec 0).clientState s₀ prog
    let S_sum := ∑ j ∈ Finset.Icc lvl0 P.depth, subtreeCount P lvl0 j * P.nFloor j
    SortLeavesByIdPre w (tl, len) s₀ ∧
    (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) ∧
    memoryCost prog s₀ ≤ 1130 * S_sum ∧
    SortLeavesByIdPost h w base len g xk s₀ s' := by
  intro P tl prog s' S_sum
  have hb := canonical_leafSort_bounds h hU hV hfr
  by_cases hgt : 1 < len
  · obtain ⟨hib_eq, hrb_eq, hcnt_buf, hfit_len, hbuf_v, hfits_fn⟩ :=
      sortLeavesById_mk_env_valid hU hV hfr hlen_wm
    let e := mkLeafSortEnv tl len
    let nodeOf (i : ℕ) := if hi : i < len then (g.nodeAt P.depth le_rfl (xk ⟨i, hi⟩)).val else 0
    have hnv (i : Fin len) : nodeOf i.val = (g.nodeAt _ le_rfl (xk i)).val := dite_eq_left i.isLt
    obtain ⟨hr_pre, hr_vh, hr_cost, hr_post⟩ := sortLeafRuns_spec (e := e) hwf₀ hbuf_v hfits_fn
      (lt_trans (by decide : 3 < 6) hb.six_lt_two_pow) hlen_wm hcnt_buf hfit_len
      (fun i => hib_eq.symm ▸ (hbuf₀ i).1.symm ▸ (g.idAt P.depth _ le_rfl (xk i)).isLt)
      (fun i => (hbuf₀ i).2.trans (hnv i).symm)
      fun i₁ i₂ h12 => (hnv i₁).symm ▸ (hnv i₂).symm ▸ hxk_mono i₁ i₂ h12
    obtain ⟨hns_vh, hns_cost, _, hns_st, hns_res⟩ :=
      framedTriple_iff_realization.mp (natLog2Prog_spec w tl.mm.uLeaf s₀)
    have hprog_eq : prog = (natLog2Prog tl.mm.uLeaf >>= fun ib =>
        sortLeafRunsGenProg { e with idBits := ib, radBits := (ib + 3) / 4 }) := by
      simp only [prog, sortLeavesByIdGenProg, e, mkLeafSortEnv, ite_eq_left hgt]
    have hst_eq : s' = (Memory.spec 0).clientState s₀ (sortLeafRunsGenProg e) := by
      simp only [s', hprog_eq, StateTransitionSpec.clientState_bind, hns_st, hns_res, e,
        mkLeafSortEnv]
    have hvh_all : (Memory.spec w).ValidHistory s₀ ((Memory.spec w).clientHistory s₀ prog) := by
      rw [hprog_eq, validHistory_bind', clientState_width, clientResult_width, hns_st, hns_res]
      exact ⟨hns_vh, hr_vh⟩
    have hfr_all : s'.frontier = s₀.frontier := hst_eq ▸ hr_post.frontier_eq
    obtain ⟨τ, hτ_node, hτ_mem, hτ_sort⟩ := hr_post.perm_sorted
    dsimp only [e, mkLeafSortEnv] at τ hτ_node hτ_mem hτ_sort
    refine ⟨⟨lt_trans (by decide : 1 < 6) hb.six_lt_two_pow, fun _ => ⟨hb.six_lt_two_pow,
        hb.fits_stride, (hib_eq.symm ▸ hb.fits_idBits_add_three : Fits w (e.idBits + 3)), hr_pre⟩⟩,
      hvh_all, ?_,
      { frontier_eq := hfr_all, wf := hst_eq ▸ hr_post.wf
        low_addr_eq := fun a ha => hst_eq ▸ hr_post.low_addr_eq a ha
        high_addr_eq := fun a ha =>
          (congrArg (fun t : Memory.State => t.mem a) (clientState_width w prog s₀)).symm.trans
            (mem_clientState_of_frontier_le s₀ prog hvh_all
              (clientState_width w prog s₀ ▸ hfr_all.symm ▸ ha))
        outside_eq := fun o d hd => hst_eq ▸ hr_post.outside_eq o d (hd.elim Or.inl fun h2 =>
          Or.inr ((Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen_wm) _).trans h2))
        perm_sorted := ⟨τ, fun k => hst_eq ▸ hτ_mem k, fun k₁ k₂ h12 => by
          rw [(hnv (τ k₁)).symm.trans (hτ_node k₁), (hnv (τ k₂)).symm.trans (hτ_node k₂)]
          exact (lt_or_eq_of_le ((hnv k₁).symm ▸ (hnv k₂).symm ▸ hxk_mono k₁ k₂ h12)).elim Or.inl
            fun heq => Or.inr ⟨heq, (hbuf₀ (τ k₁)).1 ▸ (hbuf₀ (τ k₂)).1 ▸ hτ_sort k₁ k₂ h12 heq⟩⟩}⟩
    rw [hprog_eq, memoryCost_bind', hns_st, hns_res, Nat.le_zero.mp hns_cost, Nat.zero_add]
    exact sortLeavesById_cost_le (radBits := e.radBits) hlvl0_d hlen_hi
      (card_image_le_subtreeCount hlvl0_d hu₀ hxk_node nodeOf hnv)
      (hrb_eq.symm ▸ (canonical_idBits_depth_le_one h).two_pow_radBits_le) hr_cost
  · have hprog_p : prog = pure () := by simp only [prog, sortLeavesByIdGenProg, ite_eq_right hgt]
    have hs'_eq : s' = s₀ := congrArg (fun p => (Memory.spec 0).clientState s₀ p) hprog_p
    refine ⟨⟨lt_trans (by decide : 1 < 6) hb.six_lt_two_pow, fun h => absurd h hgt⟩,
      hprog_p ▸ trivial, hprog_p ▸ (memoryCost_pure () s₀).symm ▸ Nat.zero_le _,
      { frontier_eq := hs'_eq ▸ rfl, wf := hs'_eq ▸ hwf₀, low_addr_eq := fun _ _ => hs'_eq ▸ rfl
        high_addr_eq := fun _ _ => hs'_eq ▸ rfl, outside_eq := fun _ _ _ => hs'_eq ▸ rfl
        perm_sorted := ⟨Equiv.refl _, fun _ => hs'_eq ▸ rfl, fun k₁ k₂ _ =>
          (Fin.ext ((Nat.lt_one_iff.mp (lt_of_lt_of_le k₁.isLt (Nat.not_lt.mp hgt))).trans
            (Nat.lt_one_iff.mp (lt_of_lt_of_le k₂.isLt (Nat.not_lt.mp hgt))).symm) : k₁ = k₂) ▸
            Or.inr ⟨rfl, le_rfl⟩⟩ }⟩

/-! ## Section 4: Non-Vacuity Witness -/

private example :
    let e : LeafSortEnv := ⟨⟨8, 0, 24, 1, 7⟩, 0, 9, 18, 1, 1, 2, 3⟩
    let s₀ : Memory.State :=
      ⟨fun a => if a = 3 then 1 else if a = 4 then 64 else if a = 5 then 2 else 0, 8⟩
    ∃ s₁ : Memory.State,
      Realizes .exact sortLeavesByIdGenProg WordEncoding.encode WordEncoding.encode
        SortLeavesByIdPre (fun (tl, _) _ => Nat.log 2 tl.mm.uLeaf + 2) ∧
      SortLeafRunsPre 8 e s₀ ∧
      s₁ = (Memory.spec 0).clientState s₀ (sortLeafRunsGenProg e) ∧
      (readItemTuple e.buf s₁.mem 0).f0 = 0 ∧ (readItemTuple e.buf s₁.mem 0).f3 = 0 ∧
      (readItemTuple e.buf s₁.mem 1).f0 = 1 ∧ (readItemTuple e.buf s₁.mem 1).f3 = 0 ∧
      (readItemTuple e.buf s₁.mem 2).f0 = 1 ∧ (readItemTuple e.buf s₁.mem 2).f3 = 1 := by
  intro e s₀
  let nodeOf (i : ℕ) : ℕ := if i < 2 then 0 else 1
  have hwf : Memory.WellFormed 8 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀]
    split_ifs <;> decide⟩
  have hfr₀ : 0 + packedWords 48 1 8 ≤ s₀.frontier := by decide
  have hbuf : ItemBufValid 8 48 3 e.buf s₀ :=
    ⟨rfl, by decide, by decide, rfl, by decide, by decide, hfr₀⟩
  have hfits : ∀ s_t : Memory.State, s_t.frontier = s₀.frontier →
      ∀ sl, sl ≤ 3 → PairRadixValid 8 48 (e.slice 0 sl).toRadix s_t := fun s_t hfr sl hsl => by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide, hfr.symm ▸ hfr₀⟩
    all_goals
      dsimp only [LeafSortEnv.slice, LeafSortSliceEnv.toRadix, e]
      omega
  have ⟨hf0_0, hf3_0, hf0_1, hf3_1, hf0_2, hf3_2⟩ :
      (readItemTuple e.buf s₀.mem 0).f0 = 1 ∧ (readItemTuple e.buf s₀.mem 0).f3 = 0 ∧
      (readItemTuple e.buf s₀.mem 1).f0 = 0 ∧ (readItemTuple e.buf s₀.mem 1).f3 = 0 ∧
      (readItemTuple e.buf s₀.mem 2).f0 = 1 ∧ (readItemTuple e.buf s₀.mem 2).f3 = 1 := by
    unfold readItemTuple itemSlotBitOff readBitsAt readBitSlice
    decide
  have ⟨hpre, s₁, hs₁, hpost⟩ : SortLeafRunsPre 8 e s₀ ∧
      ∃ s₁ : Memory.State, s₁ = (Memory.spec 0).clientState s₀ (sortLeafRunsGenProg e) ∧
        SortLeafRunsPost 8 e nodeOf s₀ s₁ := by
    obtain ⟨hp, _, _, hpo⟩ := sortLeafRuns_spec (nodeOf := nodeOf) hwf hbuf hfits (by decide)
      le_rfl (by decide) (by decide)
      (fun i => readBitsAt_lt 0 (itemSlotBitOff e.buf i.val) 1 8 s₀.mem)
      (fun ⟨i, hi⟩ => match i, hi with
        | 0, _ => hf3_0 | 1, _ => hf3_1 | 2, _ => hf3_2
        | _ + 3, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 _)))
      (fun _ _ _ => by
        dsimp only [nodeOf]
        split_ifs <;> omega)
    exact ⟨hp, (Memory.spec 0).clientState s₀ (sortLeafRunsGenProg e), rfl, hpo⟩
  obtain ⟨τ, hτ_node, hτ_mem, hτ_sort⟩ := hpost.perm_sorted
  have hτ_bds : (τ ⟨2, by decide⟩).val = 2 ∧ (τ ⟨0, by decide⟩).val < 2 ∧
      (τ ⟨1, by decide⟩).val < 2 := by
    obtain ⟨hn0, hn1, hn2, h2lt⟩ : _ ∧ _ ∧ _ ∧ _ :=
      ⟨hτ_node ⟨0, by decide⟩, hτ_node ⟨1, by decide⟩, hτ_node ⟨2, by decide⟩,
        (τ ⟨2, by decide⟩).isLt⟩
    dsimp only [nodeOf, e] at hn0 hn1 hn2 h2lt
    split_ifs at hn0 hn1 hn2 <;> omega
  have hne : (τ ⟨0, by decide⟩).val ≠ (τ ⟨1, by decide⟩).val :=
    Fin.val_ne_of_ne (τ.injective.ne (by decide))
  have hord := hτ_sort ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) rfl
  have h01 : (τ ⟨0, by decide⟩).val = 1 ∧ (τ ⟨1, by decide⟩).val = 0 := by
    by_contra h
    have ⟨h0, h1⟩ : (τ ⟨0, by decide⟩).val = 0 ∧ (τ ⟨1, by decide⟩).val = 1 := by omega
    rw [h0, h1, hf0_0, hf0_1] at hord
    omega
  have hm0 : readItemTuple e.buf s₁.mem 0 = readItemTuple e.buf s₀.mem 1 :=
    (hτ_mem ⟨0, by decide⟩).trans (congrArg (readItemTuple e.buf s₀.mem) h01.1)
  have hm1 : readItemTuple e.buf s₁.mem 1 = readItemTuple e.buf s₀.mem 0 :=
    (hτ_mem ⟨1, by decide⟩).trans (congrArg (readItemTuple e.buf s₀.mem) h01.2)
  have hm2 : readItemTuple e.buf s₁.mem 2 = readItemTuple e.buf s₀.mem 2 :=
    (hτ_mem ⟨2, by decide⟩).trans (congrArg (readItemTuple e.buf s₀.mem) hτ_bds.1)
  exact ⟨s₁, realizes_sortLeavesByIdGen, hpre, hs₁,
    (congrArg ItemTuple.f0 hm0).trans hf0_1, (congrArg ItemTuple.f3 hm0).trans hf3_1,
    (congrArg ItemTuple.f0 hm1).trans hf0_0, (congrArg ItemTuple.f3 hm1).trans hf3_0,
    (congrArg ItemTuple.f0 hm2).trans hf0_2, (congrArg ItemTuple.f3 hm2).trans hf3_2⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort

end
