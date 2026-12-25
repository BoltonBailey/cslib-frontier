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
import CslibFrontier.Computability.WordRAM.Realization.NatLog
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.PairRadix
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.LoopGeom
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

private abbrev LeafOutsideBits (buf : ItemBufEnv) (w lo hi : ℕ) (mem' mem : ℕ → ℕ) : Prop :=
  ∀ off wd, (off + wd ≤ lo ∨ hi ≤ off) →
    readBitsAt buf.streamBase off wd w mem' = readBitsAt buf.streamBase off wd w mem

private theorem slice_radix_bounds {w tb k val : ℕ} {e : LeafSortSliceEnv} {s : Memory.State}
    (hrv : PairRadixValid w tb e.toRadix s) (hk : k < e.segLen) (hval : val < e.segLen) :
    e.buf.w = w ∧ 0 < w ∧ e.idBits ≤ w ∧ e.ptrBits ≤ w ∧
    e.arrBitOff + k * (e.idBits + e.ptrBits) + e.idBits + e.ptrBits ≤ e.tmpBitOff ∧
    e.tmpBitOff + val * e.ptrBits + e.ptrBits ≤ e.cntBitOff ∧
    e.cntBitOff < tb ∧ Fits w tb ∧ Fits w e.segLen ∧
    e.buf.streamBase + packedWords tb 1 w ≤ s.frontier := by
  obtain ⟨hew, hikw, _, _, hip1, hipw, hlen, hat, htc, hctb, hfit_tb, hfr⟩ := hrv
  dsimp only [LeafSortSliceEnv.toRadix] at hew hikw hip1 hipw hlen hat htc hctb hfr
  have h1 : 1 ≤ 2 ^ e.radBits * e.ptrBits := Nat.mul_pos (Nat.two_pow_pos _) hip1
  have hm1 : val * e.ptrBits + e.ptrBits ≤ e.segLen * e.ptrBits := by stride_omega
  have hm2 := Nat.mul_le_mul_left e.segLen (Nat.le_add_left e.ptrBits e.idBits)
  exact ⟨hew, by omega, hikw, hipw, by stride_omega, by omega, by omega, hfit_tb,
    hlen.trans_le (Nat.pow_le_pow_right Nat.two_pos hipw), hfr⟩

private theorem item_f3_lt {w tb cap idx : ℕ} {buf : ItemBufEnv} {s : Memory.State}
    (hbuf : ItemBufValid w tb cap buf s) (hidx : idx < cap) :
    buf.w = w ∧ 0 < w ∧ buf.fieldBits ≤ w ∧ idx ≤ idx * buf.stride ∧
    buf.itemsBitOff + idx * buf.stride + 3 * buf.fieldBits < tb ∧
    Fits w tb ∧ buf.streamBase + packedWords tb 1 w ≤ s.frontier := by
  obtain ⟨hew, hfb1, hfbw, hst, hibd, hfit_tb, hfr⟩ := hbuf
  exact ⟨hew, by omega, hfbw, Nat.le_mul_of_pos_right _ (by omega), by stride_omega, hfit_tb, hfr⟩

private def PackLeafPairStepPre (w : ℕ) : LeafSortSliceEnv × ℕ → Memory.State → Prop
  | (e, k), s =>
    ∃ totalBits cap,
      ItemBufValid w totalBits cap e.buf s ∧
      PairRadixValid w totalBits e.toRadix s ∧
      e.lo + e.segLen ≤ cap ∧ k < e.segLen

private theorem realizes_packLeafPairStep :
    Realizes .exact packLeafPairStepProg
      (WordEncoding.encode (α := LeafSortSliceEnv × ℕ))
      (WordEncoding.encode (α := Unit)) PackLeafPairStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen] cases ⟨e, k⟩
  all_goals (
    obtain ⟨tb, cap, hbuf, hrv, hlo_cap, hk_lt⟩ := h
    obtain ⟨rfl, hw, hikw, hipw, harr, htmp, hcnt, hfit_tb, _, hfr⟩ :=
      slice_radix_bounds hrv hk_lt hk_lt
    obtain ⟨_, _, hfbw, hlk, hslot, _, _⟩ := item_f3_lt hbuf (by omega : e.lo + k < cap)
    have := (readBitsAt_lt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + k))
      e.buf.fieldBits e.buf.w s.mem).trans_le (Nat.pow_le_pow_right Nat.two_pos hfbw)
    repeat rw [clientState_writeBitsAtGenProg] at *
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, itemSlotBitOff] at *
    first
      | exact ⟨tb, rfl, hw, by assumption, by omega, hfr⟩
      | fits)

/-- Pack `(f0, k)` pairs for `k = 0 .. n - 1` from `e.buf[e.lo + k]` into `e.arrBitOff`. -/
private def packLeafPairsLoopProg : LeafSortSliceEnv × ℕ → Memory.Prog Unit
  | (e, n) => forRangeProg packLeafPairStepProg e n

/-- Parameter-free (`¬ReadsWidth`, `work = 0`) `Realizes .exact` certificate for
`packLeafPairsLoopProg`. -/
private theorem realizes_packLeafPairsLoop :
    Realizes .exact packLeafPairsLoopProg WordEncoding.encode WordEncoding.encode
      (fun w (e, n) s => forRangeSafe packLeafPairStepProg PackLeafPairStepPre w e n s)
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_packLeafPairStep fun ⟨_, _⟩ _ => by
    dsimp only [packLeafPairStepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega

/-- Framed specification for `packLeafPairsLoopProg (e, e.segLen)` (`cost ≤ 10 * e.segLen`). -/
private theorem packLeafPairsLoop_spec {w tb cap : ℕ} {e : LeafSortSliceEnv} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (hbuf : ItemBufValid w tb cap e.buf s₀)
    (hrv : PairRadixValid w tb e.toRadix s₀) (hlo_cap : e.lo + e.segLen ≤ cap)
    (hcnt_buf : e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ e.buf.itemsBitOff)
    (hid_lt : ∀ i : Fin e.segLen,
      readBitsAt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + i.val)) e.buf.fieldBits w s₀.mem <
        2 ^ e.idBits) :
    forRangeSafe packLeafPairStepProg PackLeafPairStepPre w e e.segLen s₀ ∧
    Memory.FramedTriple w s₀ (packLeafPairsLoopProg (e, e.segLen)) (10 * e.segLen)
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)) fun () s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      (∀ i : Fin e.segLen,
        readPairAt e.buf.streamBase e.arrBitOff e.idBits e.ptrBits w s'.mem i.val =
          (readBitsAt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + i.val))
            e.buf.fieldBits w s₀.mem, i.val)) ∧
      LeafOutsideBits e.buf w e.arrBitOff (e.arrBitOff + e.segLen * (e.idBits + e.ptrBits))
        s'.mem s₀.mem := by
  have hat : e.arrBitOff + e.segLen * (e.idBits + e.ptrBits) ≤ e.tmpBitOff := hrv.arr_le_tmp
  have htc : e.tmpBitOff + e.segLen * (e.idBits + e.ptrBits) ≤ e.cntBitOff := hrv.tmp_le_cnt
  refine forRangeProg_framed (fun m s => s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
      (∀ i : Fin e.segLen, i.val < m →
        readPairAt e.buf.streamBase e.arrBitOff e.idBits e.ptrBits w s.mem i.val =
          (readBitsAt e.buf.streamBase (itemSlotBitOff e.buf (e.lo + i.val))
            e.buf.fieldBits w s₀.mem, i.val)) ∧
      LeafOutsideBits e.buf w e.arrBitOff (e.arrBitOff + e.segLen * (e.idBits + e.ptrBits))
        s.mem s₀.mem)
    ⟨rfl, hwf₀, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk s ⟨hfr_s, hwf_s, hdone, hout⟩ _ => by
      have hbuf_s := hbuf.of_frontier hfr_s.symm.le
      have hrv_s := hrv.of_frontier hfr_s.symm.le
      obtain ⟨rfl, hw, hikw, hipw, harr, htmp, hcnt, _, _, hfr⟩ := slice_radix_bounds hrv_s hk hk
      obtain ⟨_, _, _, _, hslot, _, _⟩ := item_f3_lt hbuf_s (by omega : e.lo + k < cap)
      have hid_s := hout (itemSlotBitOff e.buf (e.lo + k)) e.buf.fieldBits
        (Or.inr ((Nat.le_add_right _ _).trans' (by omega)))
      refine ⟨⟨tb, cap, hbuf_s, hrv_s, hlo_cap, hk⟩, ?_⟩
      unfold packLeafPairStepProg
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 8) hw _ _ _
        ((Nat.le_add_right _ _).trans_lt hslot) hfr ?_
      rw [hid_s]
      exact (writePairAt_framedTriple hikw hipw (by omega) (hid_lt ⟨k, hk⟩)
        (hk.trans hrv.len_lt) hwf_s hfr).mono le_rfl fun () _ ⟨hfr', hwf', hself, hne, hout'⟩ =>
        ⟨hfr'.trans hfr_s, hwf', fun i hi => (Nat.lt_succ_iff_lt_or_eq.mp hi).elim
            (fun hlt => (hne i.val hlt.ne).trans (hdone i hlt)) fun heq => by rwa [heq],
          fun o wd hob => (hout' o wd (hob.elim (fun _ => Or.inl (by omega))
            fun _ => Or.inr (by stride_omega))).trans (hout o wd hob)⟩)
    fun _ ⟨hfr_s, hwf_s, hdone, hout⟩ _ => ⟨hfr_s, hwf_s, fun i => hdone i i.isLt, hout⟩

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
        e.ptrBits w s.mem < e.segLen

private theorem realizes_writeInvTgtStep :
    Realizes .exact writeInvTgtStepProg
      (WordEncoding.encode (α := LeafSortSliceEnv × ℕ))
      (WordEncoding.encode (α := Unit)) WriteInvTgtStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen] cases ⟨e, j⟩
  all_goals (
    obtain ⟨tb, hrv, hj, hval⟩ := h
    obtain ⟨rfl, hw, _, hipw, harr, htmp, hcnt, hfit_tb, hfit_sl, hfr⟩ :=
      slice_radix_bounds hrv hj hval
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    try dsimp only [BitAccessPre]
    first
      | exact ⟨tb, rfl, hw, hipw, by omega, hfr⟩
      | fits)

/-- Invert the value lane of `e.arrBitOff[0 .. n - 1]` into packed targets at `e.tmpBitOff`. -/
private def writeInvTgtLoopProg : LeafSortSliceEnv × ℕ → Memory.Prog Unit
  | (e, n) => forRangeProg writeInvTgtStepProg e n

/-- Parameter-free (`¬ReadsWidth`, `work = 0`) `Realizes .exact` certificate for
`writeInvTgtLoopProg`. -/
private theorem realizes_writeInvTgtLoop :
    Realizes .exact writeInvTgtLoopProg WordEncoding.encode WordEncoding.encode
      (fun w (e, n) s => forRangeSafe writeInvTgtStepProg WriteInvTgtStepPre w e n s)
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_writeInvTgtStep fun ⟨_, _⟩ _ => by
    dsimp only [writeInvTgtStepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega

/-- Framed specification for `writeInvTgtLoopProg (e, e.segLen)` (`cost ≤ 6 * e.segLen`). -/
private theorem writeInvTgtLoop_spec {w tb : ℕ} {e : LeafSortSliceEnv} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (hrv : PairRadixValid w tb e.toRadix s₀)
    (τ : Equiv.Perm (Fin e.segLen))
    (hval_eq : ∀ j : Fin e.segLen,
      readBitsAt e.buf.streamBase (e.arrBitOff + j.val * (e.idBits + e.ptrBits) + e.idBits)
        e.ptrBits w s₀.mem = (τ j).val) :
    forRangeSafe writeInvTgtStepProg WriteInvTgtStepPre w e e.segLen s₀ ∧
    Memory.FramedTriple w s₀ (writeInvTgtLoopProg (e, e.segLen)) (6 * e.segLen)
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)) fun () s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      (∀ i : Fin e.segLen,
        readBitsAt e.buf.streamBase (e.tmpBitOff + i.val * e.ptrBits) e.ptrBits w s'.mem =
          (τ.symm i).val) ∧
      LeafOutsideBits e.buf w e.tmpBitOff (e.tmpBitOff + e.segLen * e.ptrBits) s'.mem s₀.mem := by
  refine forRangeProg_framed (fun m s => s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
      (∀ j : Fin e.segLen, j.val < m →
        readBitsAt e.buf.streamBase (e.tmpBitOff + (τ j).val * e.ptrBits) e.ptrBits w s.mem =
          j.val) ∧
      LeafOutsideBits e.buf w e.tmpBitOff (e.tmpBitOff + e.segLen * e.ptrBits) s.mem s₀.mem)
    ⟨rfl, hwf₀, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl⟩
    (fun k hk s ⟨hfr_s, hwf_s, hdone, hout⟩ _ => by
      have hrv_s := hrv.of_frontier hfr_s.symm.le
      obtain ⟨rfl, hw, _, hipw, harr, htmp, hcnt, _, _, hfr⟩ :=
        slice_radix_bounds hrv_s hk (τ ⟨k, hk⟩).isLt
      have hval_s := (hout (e.arrBitOff + k * (e.idBits + e.ptrBits) + e.idBits) e.ptrBits
        (Or.inl harr)).trans (hval_eq ⟨k, hk⟩)
      refine ⟨⟨tb, hrv_s, hk, hval_s.symm ▸ (τ ⟨k, hk⟩).isLt⟩, ?_⟩
      unfold writeInvTgtStepProg
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hw _ _ _ (by omega) hfr ?_
      rw [hval_s]
      refine (writeBitsAtGenProg_framedTriple_unit (endBit := tb) hipw
        (by omega : e.tmpBitOff + (τ ⟨k, hk⟩).val * e.ptrBits < tb) hwf_s hfr).mono le_rfl
        fun () t ⟨_, ht⟩ => ?_
      subst ht
      refine ⟨hfr_s, hwf_s.writeBitsAt hipw k, fun j hj => ?_, fun o wd hob =>
        (readBitsAt_writeBitsAt_of_disjoint hw (hob.elim (fun _ => Or.inr (by omega))
          fun _ => Or.inl (by stride_omega)) _ _).trans (hout o wd hob)⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · have hne : (τ j).val ≠ (τ ⟨k, hk⟩).val :=
          Fin.val_ne_of_ne (τ.injective.ne (Fin.ne_of_val_ne hlt.ne))
        exact (readBitsAt_writeBitsAt_of_disjoint hw ((lt_or_gt_of_ne hne).elim
          (fun _ => Or.inr (by stride_omega)) fun _ => Or.inl (by stride_omega)) _ _).trans
          (hdone j hlt)
      · exact readBitsAt_writeBitsAt_self _ _ _ _ _ (hk.trans hrv.len_lt))
    fun _ ⟨hfr_s, hwf_s, hdone, hout⟩ _ => ⟨hfr_s, hwf_s, fun i => by
      simpa only [Equiv.apply_symm_apply] using hdone (τ.symm i) (τ.symm i).isLt, hout⟩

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
  pack_pre : forRangeSafe packLeafPairStepProg PackLeafPairStepPre w e e.segLen s₀
  radix_pre :
    PairRadixSortPre w e.toRadix
      ((Memory.spec 0).clientState s₀ (packLeafPairsLoopProg (e, e.segLen)))
  inv_pre :
    forRangeSafe writeInvTgtStepProg WriteInvTgtStepPre w e e.segLen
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

/-- Safety domain for `sortLeafSliceGenProg`. -/
private structure SortLeafSlicePre (w : ℕ) (e : LeafSortSliceEnv) (s₀ : Memory.State) : Prop where
  one_lt_two_pow : 1 < 2 ^ w
  if_gt : 1 < e.segLen → SortLeafSliceBranchPre w e s₀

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
    first
      | exact h.one_lt_two_pow
      | exact (h.if_gt ‹_›).pack_pre
      | exact (h.if_gt ‹_›).radix_pre
      | exact (h.if_gt ‹_›).inv_pre
      | exact (h.if_gt ‹_›).cycle_pre)

/-- Framed specification for `sortLeafSliceGenProg e`
(`cost ≤ 40 * 2 ^ e.radBits + 250 * e.segLen`). -/
private theorem sortLeafSlice_spec {w tb cap : ℕ} {e : LeafSortSliceEnv} {s₀ : Memory.State}
    (hwf₀ : Memory.WellFormed w s₀) (hbuf : ItemBufValid w tb cap e.buf s₀)
    (hrv : PairRadixValid w tb e.toRadix s₀) (hlo_cap : e.lo + e.segLen ≤ cap)
    (hcnt_buf : e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ e.buf.itemsBitOff)
    (hid_lt : ∀ i : Fin e.segLen,
      (readItemTuple e.buf s₀.mem (e.lo + i.val)).f0 < 2 ^ e.idBits) :
    SortLeafSlicePre w e s₀ ∧
    Memory.FramedTriple w s₀ (sortLeafSliceGenProg e) (40 * 2 ^ e.radBits + 250 * e.segLen)
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)) fun () s' =>
      SortLeafSlicePost w e s₀ s' := by
  have h1w : 1 < 2 ^ w :=
    Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le hrv.cntBits_pos hrv.cntBits_le))
  by_cases hgt : 1 < e.segLen
  · have hat : e.arrBitOff + e.segLen * (e.idBits + e.ptrBits) ≤ e.tmpBitOff := hrv.arr_le_tmp
    have htc : e.tmpBitOff + e.segLen * (e.idBits + e.ptrBits) ≤ e.cntBitOff := hrv.tmp_le_cnt
    have h_tp := Nat.mul_le_mul_left e.segLen (Nat.le_add_left e.ptrBits e.idBits)
    have ⟨hew, _, _, _, hibd, _, _⟩ := hbuf
    obtain ⟨hp_pre, hp_ft⟩ := packLeafPairsLoop_spec hwf₀ hbuf hrv hlo_cap hcnt_buf
      fun i => hew ▸ hid_lt i
    obtain ⟨⟨⟩, s₁, -, hs₁, hp_eq, -, hfr₁, hwf₁, hpair₁, hout₁⟩ := hp_ft.exists_eq
    have hrv₁ := hrv.of_frontier hfr₁.symm.le
    obtain ⟨hr_pre, hr_ft⟩ := pairRadixSort_spec hrv₁ hwf₁
      (fun i => ((readItemTuple e.buf s₀.mem (e.lo + i.val)).f0, i.val)) fun i => by
        simpa only [readItemTuple, LeafSortSliceEnv.toRadix, hew] using hpair₁ i
    obtain ⟨⟨⟩, s₂, -, hs₂, hr_eq, -, hfr₂, hwf₂, ⟨τ, hpa₂, hsort₂⟩, hout₂⟩ := hr_ft.exists_eq
    obtain ⟨hw_pre, hw_ft⟩ := writeInvTgtLoop_spec hwf₂ (hrv₁.of_frontier hfr₂.symm.le) τ
      fun j => congrArg Prod.snd (hpa₂ j)
    obtain ⟨⟨⟩, s₃, -, hs₃, hw_eq, -, hfr₃', hwf₃, htgt₃, hout₃⟩ := hw_ft.exists_eq
    have hfr₃ := hfr₃'.trans (hfr₂.trans hfr₁)
    have h_ib : e.buf.itemsBitOff ≤ itemSlotBitOff e.buf e.lo := Nat.le_add_right _ _
    have htmp_lo : e.tmpBitOff + e.segLen * e.ptrBits ≤ itemSlotBitOff e.buf e.lo := by omega
    have hslot : itemSlotBitOff e.buf e.lo ≤ itemSlotBitOff e.buf (e.lo + e.segLen) ∧
        itemSlotBitOff e.buf e.lo ≤ tb := by
      dsimp only [itemSlotBitOff]
      exact ⟨by stride_omega, by stride_omega⟩
    obtain ⟨hc_pre, hc_ft⟩ := cyclePermItemsGenProg_framedTriple
      (e := ⟨e.buf, e.tmpBitOff, e.ptrBits, e.lo, e.segLen⟩) (hbuf.of_frontier hfr₃.symm.le)
      hwf₃ hlo_cap hrv.cntBits_pos hrv.cntBits_le (htmp_lo.trans hslot.2) (Or.inl htmp_lo)
      τ.symm htgt₃
    obtain ⟨⟨⟩, s₄, -, -, hc_eq, -, hfr₄, hwf₄, htup₄, hdisj₄⟩ := hc_ft.exists_eq
    clear hp_ft hr_ft hw_ft hc_ft
    dsimp only [LeafSortSliceEnv.toRadix] at hout₂ hr_eq hs₂ hc_eq hdisj₄
    refine ⟨⟨h1w, fun _ => ⟨hp_pre, hs₁.symm ▸ hr_pre, hs₁.symm ▸ hs₂.symm ▸ hw_pre,
      hs₁.symm ▸ hs₂.symm ▸ hs₃.symm ▸ hc_pre⟩⟩, ?_⟩
    rw [sortLeafSliceGenProg, ite_eq_left hgt]
    framed_walk
    have hout₃₀ : LeafOutsideBits e.buf w e.arrBitOff (e.cntBitOff + 2 ^ e.radBits * e.ptrBits)
        s₃.mem s₀.mem := fun o wd hd => (hout₃ o wd (by omega)).trans
      ((hout₂ o wd hd).trans (hout₁ o wd (by omega)))
    exact ⟨hfr₄.trans hfr₃, hwf₄,
      fun o wd hd => (hdisj₄ o wd (by omega)).trans (hout₃₀ o wd (by omega)),
      τ, fun i => (Equiv.symm_apply_apply τ i ▸ htup₄ (τ i)).trans
        (readItemTuple_congr fun o wd hlo_w _ => hew.symm ▸ hout₃₀ o wd
          (Or.inr (hcnt_buf.trans ((Nat.le_add_right _ _).trans hlo_w)))), hsort₂⟩
  · refine ⟨⟨h1w, fun h => absurd h hgt⟩, ?_⟩
    rw [sortLeafSliceGenProg, ite_eq_right hgt]
    exact Memory.FramedTriple.pure ⟨rfl, hwf₀, fun _ _ _ => rfl, Equiv.refl _, fun _ => rfl,
      fun i₁ i₂ _ => by rw [show i₁ = i₂ from Fin.ext (by omega)]⟩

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
    obtain ⟨hew, hw, hfbw, _, hoff_lt, hfit_tb, hfr⟩ :=
      item_f3_lt hbuf_v (hk_lt.trans_le hlen_cap)
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre] at *
    rw [hew] at *
    first
      | exact ⟨tb, rfl, hw, hfbw, hoff_lt, hfr⟩
      | exact hslice (Nat.pos_of_ne_zero (by assumption)) (by assumption)
      | exact hlo_k
      | fits)

/-- Iterated run-scanning loop executing `fuel` steps of `leafSortScanStepProg`. -/
private def leafSortScanLoopProg : (LeafSortEnv × LeafScanState) × ℕ → Memory.Prog LeafScanState
  | ((e, st), fuel) => iterate leafSortScanStepProg e fuel st

/-- Parameter-free (`¬ReadsWidth`, `work = 0`) `Realizes .exact` certificate for
`leafSortScanLoopProg`. -/
private theorem realizes_leafSortScanLoop :
    Realizes .exact leafSortScanLoopProg WordEncoding.encode WordEncoding.encode
      (fun w ((e, st), fuel) s =>
        iterationSafe leafSortScanStepProg LeafSortScanStepPre w e fuel st s)
      (fun _ _ => 0) :=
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

private abbrev leafRunPot (e : LeafSortEnv) (nodeOf : ℕ → ℕ) (lo : ℕ) : ℕ :=
  ((Finset.range lo).image nodeOf).card * (40 * 2 ^ e.radBits) + 250 * lo

private def PrefixSortedPerm (e : LeafSortEnv) (nodeOf : ℕ → ℕ) (s₀ : Memory.State)
    (lo : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∃ τ : Equiv.Perm (Fin e.len),
    (∀ i : Fin e.len, lo ≤ i.val → τ i = i) ∧
    (∀ i : Fin e.len, nodeOf (τ i).val = nodeOf i.val) ∧
    (∀ i : Fin e.len, readItemTuple e.buf mem i.val = readItemTuple e.buf s₀.mem (τ i).val) ∧
    (∀ i₁ i₂ : Fin e.len, i₁.val ≤ i₂.val → i₂.val < lo →
      nodeOf i₁.val = nodeOf i₂.val →
      (readItemTuple e.buf s₀.mem (τ i₁).val).f0 ≤ (readItemTuple e.buf s₀.mem (τ i₂).val).f0)

private abbrev LeafRunsPost (w : ℕ) (e : LeafSortEnv) (nodeOf : ℕ → ℕ) (s₀ : Memory.State)
    (hi : ℕ) (s' : Memory.State) : Prop :=
  s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
  LeafOutsideBits e.buf w e.arrBitOff (e.buf.itemsBitOff + e.len * e.buf.stride) s'.mem s₀.mem ∧
  PrefixSortedPerm e nodeOf s₀ hi s'.mem

private structure LeafSortCtx (w tb cap : ℕ) (e : LeafSortEnv) (nodeOf : ℕ → ℕ)
    (s₀ : Memory.State) : Prop where
  wf : Memory.WellFormed w s₀
  buf : ItemBufValid w tb cap e.buf s₀
  rv : PairRadixValid w tb (e.slice 0 e.len).toRadix s₀
  three_lt : 3 < 2 ^ w
  len_le_cap : e.len ≤ cap
  cnt_le_buf : e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ e.buf.itemsBitOff
  id_lt : ∀ i : Fin e.len, (readItemTuple e.buf s₀.mem i.val).f0 < 2 ^ e.idBits
  node_eq : ∀ i : Fin e.len, (readItemTuple e.buf s₀.mem i.val).f3 = nodeOf i.val
  node_mono : ∀ i₁ i₂ : Fin e.len, i₁.val ≤ i₂.val → nodeOf i₁.val ≤ nodeOf i₂.val

private theorem LeafSortCtx.leaf_fits_len {w tb cap : ℕ} {e : LeafSortEnv} {nodeOf : ℕ → ℕ}
    {s₀ : Memory.State} (hctx : LeafSortCtx w tb cap e nodeOf s₀) : Fits w e.len :=
  hctx.rv.len_lt.trans_le (Nat.pow_le_pow_right Nat.two_pos hctx.rv.cntBits_le)

private theorem LeafSortCtx.leaf_slice_valid {w tb cap lo sl : ℕ} {e : LeafSortEnv}
    {nodeOf : ℕ → ℕ} {s₀ s : Memory.State} (hctx : LeafSortCtx w tb cap e nodeOf s₀)
    (hfr : s.frontier = s₀.frontier) (hsl : sl ≤ e.len) :
    PairRadixValid w tb (e.slice lo sl).toRadix s := by
  obtain ⟨hew, hkw, hvw, h4r, hc1, hcw, hlen, hat, htc, hctb, hfit, hfr₀⟩ := hctx.rv
  dsimp only [LeafSortEnv.slice, LeafSortSliceEnv.toRadix] at *
  have hle : sl * (e.idBits + e.ptrBits) ≤ e.len * (e.idBits + e.ptrBits) := by stride_omega
  exact ⟨hew, hkw, hvw, h4r, hc1, hcw, hsl.trans_lt hlen, (Nat.add_le_add_left hle _).trans hat,
    (Nat.add_le_add_left hle _).trans htc, hctb, hfit, hfr.symm ▸ hfr₀⟩

/-- Loop invariant maintained across steps of `leafSortScanLoopProg`. -/
private structure LeafScanInv (w : ℕ) (e : LeafSortEnv) (nodeOf : ℕ → ℕ)
    (s₀ : Memory.State) (k : ℕ) (st : LeafScanState) (s : Memory.State) : Prop where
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
  /-- Bitstream regions outside `[e.arrBitOff, e.buf.itemsBitOff + e.len * e.buf.stride)` are
  preserved. -/
  outside_eq :
    LeafOutsideBits e.buf w e.arrBitOff (e.buf.itemsBitOff + e.len * e.buf.stride) s.mem s₀.mem
  /-- All completed runs before `lo` are sorted by `f0`, while `[lo, len)` is still fixed. -/
  perm_ok : PrefixSortedPerm e nodeOf s₀ st.lo s.mem

private theorem card_image_range_run {nodeOf : ℕ → ℕ} {lo hi uCur : ℕ} (hlo : lo < hi)
    (hrun : ∀ i, lo ≤ i → i < hi → nodeOf i = uCur)
    (hprev : 0 < lo → ∀ i, i < lo → nodeOf i < uCur) :
    ((Finset.range hi).image nodeOf).card = ((Finset.range lo).image nodeOf).card + 1 := by
  have himg : (Finset.range hi).image nodeOf = insert uCur ((Finset.range lo).image nodeOf) := by
    ext v
    simp only [Finset.mem_image, Finset.mem_range, Finset.mem_insert]
    exact ⟨fun ⟨i, hi_lt, hvi⟩ => (lt_or_ge i lo).elim (fun h => Or.inr ⟨i, h, hvi⟩)
        fun h => Or.inl (hvi.symm.trans (hrun i h hi_lt)),
      fun h => h.elim (fun hv => ⟨lo, hlo, (hrun lo le_rfl hlo).trans hv.symm⟩)
        fun ⟨i, h, hvi⟩ => ⟨i, h.trans hlo, hvi⟩⟩
  rw [himg, Finset.card_insert_of_notMem fun hm => by
    rcases Finset.mem_image.mp hm with ⟨i, hi_lt, heq⟩
    have hi_lo := Finset.mem_range.mp hi_lt
    exact (hprev (Nat.zero_lt_of_lt hi_lo) i hi_lo).ne heq]

private theorem slice_flush_perm_props {e : LeafSortEnv} {nodeOf : ℕ → ℕ} {s₀ : Memory.State}
    {mem mem' : ℕ → ℕ} {lo hi uCur : ℕ} (hlo : lo < hi) (hhi : hi ≤ e.len)
    (hrun : ∀ i : Fin e.len, lo ≤ i.val → i.val < hi → nodeOf i.val = uCur)
    (hprev : 0 < lo → ∀ i : Fin e.len, i.val < lo → nodeOf i.val < uCur)
    (hperm : PrefixSortedPerm e nodeOf s₀ lo mem) (σ : Equiv.Perm (Fin (hi - lo)))
    (hσ_mem : ∀ j : Fin (hi - lo),
      readItemTuple e.buf mem' (lo + j.val) = readItemTuple e.buf mem (lo + (σ j).val))
    (hσ_sort : ∀ j₁ j₂ : Fin (hi - lo), j₁.val ≤ j₂.val →
      (readItemTuple e.buf mem (lo + (σ j₁).val)).f0 ≤
        (readItemTuple e.buf mem (lo + (σ j₂).val)).f0)
    (hout : ∀ i : Fin e.len, ¬(lo ≤ i.val ∧ i.val < hi) →
      readItemTuple e.buf mem' i.val = readItemTuple e.buf mem i.val) :
    PrefixSortedPerm e nodeOf s₀ hi mem' := by
  obtain ⟨τ, hτ_fix, hτ_node, hτ_mem, hτ_sort⟩ := hperm
  let eR := sliceRangeEquiv (lo := lo) hhi
  let τ' : Equiv.Perm (Fin e.len) := (σ.extendDomain eR).trans τ
  have hin (i : Fin e.len) (h : lo ≤ i.val ∧ i.val < hi) : τ' i = (eR (σ (eR.symm ⟨i, h⟩))).val :=
    (congrArg τ (σ.extendDomain_apply_subtype eR h)).trans (hτ_fix _ (Nat.le_add_right _ _))
  have hout_τ (i : Fin e.len) (h : ¬(lo ≤ i.val ∧ i.val < hi)) : τ' i = τ i :=
    congrArg τ (σ.extendDomain_apply_not_subtype eR h)
  have hfix (j : Fin (hi - lo)) :
      readItemTuple e.buf mem (lo + (σ j).val) = readItemTuple e.buf s₀.mem (lo + (σ j).val) :=
    (hτ_mem (eR (σ j)).val).trans (congrArg (fun x => readItemTuple e.buf s₀.mem x.val)
      (hτ_fix _ (Nat.le_add_right _ _)))
  refine ⟨τ', fun i _ => by rw [hout_τ i (by omega), hτ_fix i (by omega)], fun i => ?_,
    fun i => ?_, fun i₁ i₂ h12 h2_hi heq => ?_⟩
  · by_cases h : lo ≤ i.val ∧ i.val < hi
    · rw [hin i h, hrun _ (eR _).property.1 (eR _).property.2, hrun i h.1 h.2]
    · rw [hout_τ i h, hτ_node i]
  · by_cases h : lo ≤ i.val ∧ i.val < hi
    · rw [hin i h]
      simpa only [eR, sliceRangeEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
        Nat.add_sub_of_le h.1] using (hσ_mem (eR.symm ⟨i, h⟩)).trans (hfix (eR.symm ⟨i, h⟩))
    · rw [hout_τ i h, hout i h, hτ_mem i]
  · by_cases h1 : lo ≤ i₁.val
    · rw [hin i₁ ⟨h1, by omega⟩, hin i₂ ⟨by omega, h2_hi⟩]
      simpa only [hfix, eR, sliceRangeEquiv, Equiv.coe_fn_mk] using
        hσ_sort (eR.symm ⟨i₁, h1, by omega⟩) (eR.symm ⟨i₂, by omega, h2_hi⟩)
          (Nat.sub_le_sub_right h12 _)
    · have h2_lt : i₂.val < lo := Nat.lt_of_not_ge fun hge =>
        (hprev (by omega) i₁ (by omega)).ne (heq.trans (hrun i₂ hge h2_hi))
      rw [hout_τ i₁ (by omega), hout_τ i₂ (by omega)]
      exact hτ_sort i₁ i₂ h12 h2_lt heq

private theorem slice_flush_step {w tb cap hi : ℕ} {e : LeafSortEnv} {nodeOf : ℕ → ℕ}
    {s₀ s : Memory.State} {st : LeafScanState} (hctx : LeafSortCtx w tb cap e nodeOf s₀)
    (hinv : LeafScanInv w e nodeOf s₀ hi st s) (hpos : 0 < hi) (hhi : hi ≤ e.len) :
    SortLeafSlicePre w (e.slice st.lo (hi - st.lo)) s ∧
    leafRunPot e nodeOf st.lo + (40 * 2 ^ e.radBits + 250 * (hi - st.lo)) =
      leafRunPot e nodeOf hi ∧
    Memory.FramedTriple w s (sortLeafSliceGenProg (e.slice st.lo (hi - st.lo)))
      (40 * 2 ^ e.radBits + 250 * (hi - st.lo))
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)) fun () s' =>
      LeafRunsPost w e nodeOf s₀ hi s' := by
  have hlo_lt : st.lo < hi := hinv.lo_lt hpos
  have hbuf := hctx.buf.of_frontier hinv.frontier_eq.symm.le
  have ⟨hew, _, _, hst, _, _, _⟩ := hbuf
  obtain ⟨_, _, _, hτ_mem, _⟩ := hinv.perm_ok
  have hlen_cap := hctx.len_le_cap
  have hcnt_buf := hctx.cnt_le_buf
  obtain ⟨hpre, hft⟩ := sortLeafSlice_spec (e := e.slice st.lo (hi - st.lo)) hinv.wf hbuf
    (hctx.leaf_slice_valid hinv.frontier_eq (by omega)) (show st.lo + (hi - st.lo) ≤ cap by omega)
    hcnt_buf fun j =>
      (congrArg ItemTuple.f0 (hτ_mem (sliceRangeEquiv (lo := st.lo) hhi j).val)).symm ▸
        hctx.id_lt _
  have hcard := card_image_range_run hlo_lt
    (fun i h1 h2 => hinv.run_eq hpos ⟨i, h2.trans_le hhi⟩ h1 h2)
    (fun h i h1 => hinv.prev_lt h ⟨i, h1.trans (hlo_lt.trans_le hhi)⟩ h1)
  refine ⟨hpre, ?_, hft.mono le_rfl fun () s' ⟨hfr', hwf', hout', σ, hσ_mem, hσ_sort⟩ => ?_⟩
  · simp only [leafRunPot, hcard, Nat.add_mul, Nat.one_mul]
    omega
  dsimp only [LeafSortEnv.slice, itemSlotBitOff] at hout' σ hσ_mem hσ_sort
  refine ⟨hfr'.trans hinv.frontier_eq, hwf', fun o wd hd => (hout' o wd (hd.elim Or.inl
      fun _ => Or.inr (Or.inr (by stride_omega)))).trans (hinv.outside_eq o wd hd),
    slice_flush_perm_props hlo_lt hhi (hinv.run_eq hpos) hinv.prev_lt hinv.perm_ok σ hσ_mem
      hσ_sort fun i h => readItemTuple_congr fun o wd hlo_w hhi_w => ?_⟩
  dsimp only [itemDoneBitOff, itemSlotBitOff] at hlo_w hhi_w
  rw [hew]
  exact hout' o wd ((Nat.lt_or_ge i.val st.lo).elim
    (fun _ => Or.inr (Or.inl ⟨by omega, by stride_omega⟩))
    fun _ => Or.inr (Or.inr (by stride_omega)))

private theorem LeafScanInv.stepSame {w tb k lo uCur u' : ℕ} {e : LeafSortEnv}
    {nodeOf : ℕ → ℕ} {s₀ s : Memory.State}
    (hinv : LeafScanInv w e nodeOf s₀ k ⟨k, lo, uCur⟩ s) (hlo_lt : lo < k + 1)
    (hrun : ∀ i : Fin e.len, lo ≤ i.val → i.val < k + 1 → nodeOf i.val = u')
    (hprev : 0 < lo → ∀ i : Fin e.len, i.val < lo → nodeOf i.val < u') :
    Memory.FramedTriple w s (pure ⟨k + 1, lo, u'⟩) 0
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)) fun r t =>
      leafRunPot e nodeOf lo + (2 + 0) ≤ 2 + leafRunPot e nodeOf r.lo ∧
      LeafScanInv w e nodeOf s₀ (k + 1) r t :=
  Memory.FramedTriple.pure ⟨(Nat.add_comm _ 2).le, rfl, hlo_lt.le, fun _ => hlo_lt,
    fun _ => hrun, hprev, hinv.frontier_eq, hinv.wf, hinv.outside_eq, hinv.perm_ok⟩

private theorem leafSortScanStep_spec {w tb cap k lo uCur : ℕ} {e : LeafSortEnv}
    {nodeOf : ℕ → ℕ} {s₀ s : Memory.State} (hctx : LeafSortCtx w tb cap e nodeOf s₀)
    (hk : k < e.len) (hinv : LeafScanInv w e nodeOf s₀ k ⟨k, lo, uCur⟩ s) :
    let prog := leafSortScanStepProg (e, ⟨k, lo, uCur⟩)
    let r₁ := (Memory.spec 0).clientResult s prog
    let s₁ := (Memory.spec 0).clientState s prog
    LeafSortScanStepPre w (e, ⟨k, lo, uCur⟩) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    leafRunPot e nodeOf lo + memoryCost prog s ≤ 2 + leafRunPot e nodeOf r₁.lo ∧
    Memory.Modifies (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)) s s₁ ∧
    LeafScanInv w e nodeOf s₀ (k + 1) r₁ s₁ := by
  intro prog r₁ s₁
  have hbuf := hctx.buf.of_frontier hinv.frontier_eq.symm.le
  obtain ⟨hew, hw, _, _, hoff_lt, _, hfr⟩ := item_f3_lt hbuf (hk.trans_le hctx.len_le_cap)
  obtain ⟨_, hfix, _, hmem, _⟩ := hinv.perm_ok
  have hk_val : readBitsAt e.buf.streamBase (e.buf.itemsBitOff + k * e.buf.stride +
      3 * e.buf.fieldBits) e.buf.fieldBits w s.mem = nodeOf k := by
    have hm := congrArg ItemTuple.f3 (hmem ⟨k, hk⟩)
    rw [hfix ⟨k, hk⟩ hinv.lo_le, hctx.node_eq ⟨k, hk⟩] at hm
    simpa only [readItemTuple, itemSlotBitOff, hew] using hm
  let c := if k = 0 ∨ nodeOf k = uCur then 0 else 40 * 2 ^ e.radBits + 250 * (k - lo)
  have hft : Memory.FramedTriple w s prog (2 + c)
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)) fun r t =>
      leafRunPot e nodeOf lo + (2 + c) ≤ 2 + leafRunPot e nodeOf r.lo ∧
      LeafScanInv w e nodeOf s₀ (k + 1) r t := by
    dsimp only [prog, leafSortScanStepProg]
    rw [hew]
    refine readBitsAtGenProg_framedTriple_bind (c₂ := c) hw _ _ _ hoff_lt hfr ?_
    rw [hk_val]
    by_cases hk0 : k = 0
    · subst hk0
      obtain rfl : lo = 0 := Nat.eq_zero_of_le_zero hinv.lo_le
      rw [ite_eq_left rfl, show c = 0 from ite_eq_left (Or.inl rfl)]
      exact hinv.stepSame Nat.one_pos (fun i _ h2 => congrArg nodeOf (Nat.lt_one_iff.mp h2))
        fun h => absurd h (Nat.lt_irrefl 0)
    · by_cases heq : nodeOf k = uCur
      · rw [ite_eq_right hk0, ite_eq_left heq, show c = 0 from ite_eq_left (Or.inr heq)]
        exact hinv.stepSame (Nat.lt_succ_of_le hinv.lo_le) (fun i h1 h2 =>
          (Nat.lt_succ_iff_lt_or_eq.mp h2).elim (hinv.run_eq (by omega) i h1)
            fun heqk => by rwa [heqk]) hinv.prev_lt
      · have hkpos := Nat.pos_of_ne_zero hk0
        obtain ⟨_, hpot, hft_sl⟩ := slice_flush_step hctx hinv hkpos hk.le
        rw [ite_eq_right hk0, ite_eq_right heq,
          show c = 40 * 2 ^ e.radBits + 250 * (k - lo) from ite_eq_right (·.elim hk0 heq)]
        refine hft_sl.call (c₂ := 0) subset_rfl fun () _ ⟨hfr', hwf', hout', hperm'⟩ _ =>
          Memory.FramedTriple.pure ⟨?_, rfl, Nat.le_succ k, fun _ => Nat.lt_succ_self k,
            fun _ i h1 h2 => congrArg nodeOf (le_antisymm (Nat.lt_succ_iff.mp h2) h1),
            fun _ i hi => ?_, hfr', hwf', hout', hperm'⟩
        · dsimp only at hpot ⊢
          omega
        · have h1 : nodeOf (k - 1) = uCur := hinv.run_eq hkpos ⟨k - 1, by omega⟩
            (Nat.le_sub_one_of_lt (hinv.lo_lt hkpos)) (Nat.sub_lt hkpos Nat.one_pos)
          have h2 : nodeOf i.val ≤ nodeOf (k - 1) :=
            hctx.node_mono i ⟨k - 1, by omega⟩ (Nat.le_sub_one_of_lt hi)
          have h3 : nodeOf (k - 1) ≤ nodeOf k :=
            hctx.node_mono ⟨k - 1, by omega⟩ ⟨k, hk⟩ (Nat.sub_le k 1)
          exact lt_of_le_of_lt h2 (lt_of_le_of_ne h3 (h1.symm ▸ Ne.symm heq))
  obtain ⟨hvh, hcost, hmod, hpot, hinv₁⟩ := framedTriple_iff_realization.mp hft
  exact ⟨⟨tb, cap, hbuf, hctx.len_le_cap, hk, hinv.lo_le, hctx.leaf_fits_len, hctx.three_lt,
    fun h0 _ => (slice_flush_step hctx hinv h0 hk.le).1⟩, hvh,
    (Nat.add_le_add_left hcost _).trans hpot, hmod, hinv₁⟩

/-- Potential-based specification for `leafSortScanLoopProg` via `iterate_potential_spec`:
establishes `iterationSafe`, a framed triple with amortized run-count cost bound, and
`LeafScanInv` after scanning all `e.len` items. -/
private theorem leafSortScanLoop_spec {w tb cap : ℕ} {e : LeafSortEnv} {nodeOf : ℕ → ℕ}
    {s₀ : Memory.State} (hctx : LeafSortCtx w tb cap e nodeOf s₀) :
    let prog := leafSortScanLoopProg ((e, ⟨0, 0, 0⟩), e.len)
    let st := (Memory.spec 0).clientResult s₀ prog
    let s₁ := (Memory.spec 0).clientState s₀ prog
    iterationSafe leafSortScanStepProg LeafSortScanStepPre w e e.len ⟨0, 0, 0⟩ s₀ ∧
    Memory.FramedTriple w s₀ prog (2 * e.len + leafRunPot e nodeOf st.lo)
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)) (fun _ _ => True) ∧
    LeafScanInv w e nodeOf s₀ e.len st s₁ := by
  have hpot_le {lo : ℕ} (hlo : lo ≤ e.len) :
      leafRunPot e nodeOf lo ≤ leafRunPot e nodeOf e.len :=
    Nat.add_le_add (Nat.mul_le_mul_right _
      (Finset.card_le_card (Finset.image_subset_image (Finset.range_mono hlo))))
      (Nat.mul_le_mul_left 250 hlo)
  obtain ⟨hsafe, hvh, hpot, hmod, hinv₁⟩ := iterate_potential_spec
    leafSortScanStepProg LeafSortScanStepPre w e 2 e.len (LeafScanInv w e nodeOf s₀)
    (fun _ st _ => leafRunPot e nodeOf e.len - leafRunPot e nodeOf st.lo)
    (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w))
    (fun k hk ⟨sk, lo, uCur⟩ s hinv => by
      obtain rfl : sk = k := hinv.k_eq
      obtain ⟨hpre, hvh_s, hcost_s, hmod_s, hinv'⟩ := leafSortScanStep_spec hctx hk hinv
      have hp0 := hpot_le (hinv.lo_le.trans hk.le)
      have hp1 := hpot_le (hinv'.lo_le.trans hk)
      dsimp only at hp0 hp1 ⊢
      exact ⟨hpre, hvh_s, by omega, hmod_s, hinv'⟩)
    ⟨0, 0, 0⟩ s₀
    ⟨rfl, le_rfl, fun h => absurd h (Nat.lt_irrefl 0), fun h => absurd h (Nat.lt_irrefl 0),
      fun h => absurd h (Nat.lt_irrefl 0), rfl, hctx.wf, fun _ _ _ => rfl,
      Equiv.refl _, fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  have hp_end := hpot_le hinv₁.lo_le
  have hp0 : leafRunPot e nodeOf 0 = 0 := by
    simp only [leafRunPot, Finset.range_zero, Finset.image_empty, Finset.card_empty,
      Nat.zero_mul, Nat.mul_zero, Nat.add_zero]
  rw [hp0, Nat.sub_zero] at hpot
  dsimp only [leafSortScanLoopProg]
  exact ⟨hsafe, framedTriple_iff_realization.mpr ⟨hvh, by omega, hmod, trivial⟩, hinv₁⟩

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
  scan_safe : iterationSafe leafSortScanStepProg LeafSortScanStepPre w e e.len ⟨0, 0, 0⟩ s₀
  lo_le :
    ((Memory.spec 0).clientResult s₀ (leafSortScanLoopProg ((e, ⟨0, 0, 0⟩), e.len))).lo ≤ e.len
  flush_pre :
    let st := (Memory.spec 0).clientResult s₀ (leafSortScanLoopProg ((e, ⟨0, 0, 0⟩), e.len))
    let s₁ := (Memory.spec 0).clientState s₀ (leafSortScanLoopProg ((e, ⟨0, 0, 0⟩), e.len))
    SortLeafSlicePre w (e.slice st.lo (e.len - st.lo)) s₁

/-- Safety domain for `sortLeafRunsGenProg`. -/
private structure SortLeafRunsPre (w : ℕ) (e : LeafSortEnv) (s₀ : Memory.State) : Prop where
  one_lt_two_pow : 1 < 2 ^ w
  if_gt : 1 < e.len → SortLeafRunsBranchPre w e s₀

/-- Parameter-free (`¬ReadsWidth`, `work = 0`) `Realizes .exact` certificate for
`sortLeafRunsGenProg`. -/
private theorem realizes_sortLeafRunsGen :
    Realizes .exact sortLeafRunsGenProg WordEncoding.encode WordEncoding.encode
      SortLeafRunsPre (fun _ _ => 0) := by
  realize [realizes_leafSortScanLoop, realizes_sortLeafSliceGen]
  all_goals (
    try rw [clientState_width] at *
    try rw [clientResult_width] at *
    first
      | exact h.one_lt_two_pow
      | exact (h.if_gt ‹_›).scan_safe
      | exact (h.if_gt ‹_›).lo_le
      | exact (h.if_gt ‹_›).flush_pre)

/-- Run-count-parameterized framed specification for `sortLeafRunsGenProg e`. -/
private theorem sortLeafRuns_spec {w tb cap : ℕ} {e : LeafSortEnv} {nodeOf : ℕ → ℕ}
    {s₀ : Memory.State} (hctx : LeafSortCtx w tb cap e nodeOf s₀) :
    SortLeafRunsPre w e s₀ ∧
    Memory.FramedTriple w s₀ (sortLeafRunsGenProg e) (2 * e.len + leafRunPot e nodeOf e.len)
      (Set.Ico e.buf.streamBase (e.buf.streamBase + packedWords tb 1 w)) fun () s' =>
      LeafRunsPost w e nodeOf s₀ e.len s' := by
  have h1w : 1 < 2 ^ w := lt_trans (by decide) hctx.three_lt
  by_cases hgt : 1 < e.len
  · obtain ⟨hlp_safe, hlp_ft, hinv₁⟩ := leafSortScanLoop_spec hctx
    obtain ⟨hfl_pre, hpot, hfl_ft⟩ := slice_flush_step hctx hinv₁ (by omega) le_rfl
    refine ⟨⟨h1w, fun _ => ⟨hlp_safe, hinv₁.lo_le, hfl_pre⟩⟩, ?_⟩
    rw [sortLeafRunsGenProg, ite_eq_left hgt]
    exact (hlp_ft.seq subset_rfl hfl_ft).mono (by omega) fun _ _ => id
  · refine ⟨⟨h1w, fun h => absurd h hgt⟩, ?_⟩
    rw [sortLeafRunsGenProg, ite_eq_right hgt]
    exact Memory.FramedTriple.pure ⟨rfl, hctx.wf, fun _ _ _ => rfl, Equiv.refl _,
      fun _ _ => rfl, fun _ => rfl, fun _ => rfl,
      fun i₁ i₂ _ _ _ => by rw [show i₁ = i₂ from Fin.ext (by omega)]⟩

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
    obtain ⟨_, _, _, hst, hres⟩ :=
      framedTriple_iff_realization.mp (natLog2Prog_spec w tl.mm.uLeaf s)
    rw [clientState_width, clientResult_width, hst, hres] at *
    dsimp only [SortLeavesByIdPre, mkLeafSortEnv] at *
    try split_ifs at *
    all_goals (
      first
        | exact (h.if_gt (by omega)).runs_pre
        | (have := h.one_lt_two_pow
           try (
             have hb := h.if_gt (by omega)
             obtain ⟨h6, hfs, hfi, _⟩ := hb)
           first | fits | omega)))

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

private theorem sortLeavesById_env_valid {U V n R p_min q_min p_max q_max w base len : ℕ}
    {h : ValidRegime U V n R p_min q_min p_max q_max} {s₀ : Memory.State}
    (hU : U ≤ 2 ^ w) (hV : V ≤ 2 ^ w) (hfr : base + totalSpaceWords h w ≤ s₀.frontier)
    (hlen_wm : len ≤ workMaxSubtreeItems (canonicalSchedule h)) :
    let P := canonicalSchedule h
    let e := mkLeafSortEnv (canonicalTreeLayout h w base) len
    6 < 2 ^ w ∧ Fits w (6 * descFieldBits P + 1) ∧ Fits w (e.idBits + 3) ∧
    e.idBits = P.idBits P.depth ∧ e.radBits = (P.idBits P.depth + 3) / 4 ∧
    e.cntBitOff + 2 ^ e.radBits * e.ptrBits ≤ e.buf.itemsBitOff ∧
    ItemBufValid w (layoutTotalBits h) (workMaxSubtreeItems P) e.buf s₀ ∧
    PairRadixValid w (layoutTotalBits h) (e.slice 0 e.len).toRadix s₀ := by
  intro P e
  obtain ⟨hfb1, hfbw⟩ := canonical_descFieldBits_bounds h hU
  obtain ⟨hpb1, hpbw⟩ := canonical_ptrBits_bounds h hU
  have hid_fb := (canonical_idBits_le_descFieldBits h (Nat.one_le_of_lt P.two_le_depth) le_rfl).2
  have h16w : 16 * w < 2 ^ w :=
    (Nat.mul_le_mul_right w (Nat.mul_le_mul_left 8 h.two_le_n)).trans_lt
      (validRegime_eight_mul_n_mul_w_lt_two_pow h hU)
  obtain ⟨_, hfit_tb, _⟩ := fits_layoutTotalBits_and_space h hU hV
  obtain ⟨_, _, hrp_f⟩ := workRadixArr_le_forest P
  have hwbc_le : workBucketCntOffOf P ≤ layoutTotalBits h :=
    ((Nat.le_add_right _ _).trans hrp_f).trans (forestBitOff_lt_layoutTotalBits h).le
  have hfr_s : (canonicalTreeLayout h w base).mm.streamBase +
      packedWords (layoutTotalBits h) 1 w ≤ s₀.frontier :=
    (canonical_streamBase_add_eq h).trans_le hfr
  have hib : e.idBits = P.idBits P.depth := Nat.log_pow Nat.one_lt_two _
  have hrb : e.radBits = (P.idBits P.depth + 3) / 4 := congrArg (fun x => (x + 3) / 4) hib
  obtain ⟨h4r, hat, htc, hcnt_it⟩ := canonical_leaf_radix_workspace h hlen_wm
  dsimp only [P] at hid_fb hib ⊢
  refine ⟨by omega, by fits, by fits, hib, hrb, hrb.symm ▸ hcnt_it,
    ⟨rfl, hfb1, hfbw, rfl, hwbc_le, hfit_tb, hfr_s⟩, ?_⟩
  dsimp only [LeafSortEnv.slice, LeafSortSliceEnv.toRadix]
  rw [hib, hrb]
  exact ⟨rfl, hid_fb.trans hfbw, hpbw, h4r, hpb1, hpbw,
    hlen_wm.trans_lt (canonical_workMax_lt_two_pow_ptrBits h), hat, htc,
    hcnt_it.trans ((Nat.le_add_right _ _).trans hwbc_le), hfit_tb, hfr_s⟩

private theorem sortLeavesById_cost_le {P : TreeSchedule} {lvl0 len radBits cost : ℕ}
    {nodeOf : ℕ → ℕ} (hlvl0_d : lvl0 ≤ P.depth) (hlen_hi : len ≤ 2 * P.nFloor lvl0)
    (hcard_le : ((Finset.range len).image nodeOf).card ≤ subtreeCount P lvl0 P.depth)
    (h2rad_le : 2 ^ radBits ≤ 4 * P.nFloor P.depth)
    (hcost : cost ≤ 2 * len +
      (((Finset.range len).image nodeOf).card * (40 * 2 ^ radBits) + 250 * len)) :
    cost ≤ 1130 * ∑ j ∈ Finset.Icc lvl0 P.depth, subtreeCount P lvl0 j * P.nFloor j := by
  have hnf_le := Finset.single_le_sum (f := fun j => subtreeCount P lvl0 j * P.nFloor j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, hlvl0_d⟩)
  rw [show subtreeCount P lvl0 lvl0 = 1 by
    simp only [subtreeCount, DfsCoordSpec.cumBranchFrom, Nat.sub_self, pow_zero],
    Nat.one_mul] at hnf_le
  have hleaf_le := subtreeCount_mul_nFloor_le P hlvl0_d le_rfl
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
  obtain ⟨h6w, hfit_st, hfit_ib, hib, hrb, hcnt_buf, hbuf_v, hrv⟩ :=
    sortLeavesById_env_valid hU hV hfr hlen_wm
  let e := mkLeafSortEnv tl len
  by_cases hgt : 1 < len
  · let nodeOf (i : ℕ) := if hi : i < len then (g.nodeAt P.depth le_rfl (xk ⟨i, hi⟩)).val else 0
    have hnv (i : Fin len) : nodeOf i.val = (g.nodeAt _ le_rfl (xk i)).val := dite_eq_left i.isLt
    obtain ⟨hr_pre, hr_ft⟩ := sortLeafRuns_spec (e := e) (nodeOf := nodeOf)
      ⟨hwf₀, hbuf_v, hrv, lt_trans (by decide) h6w, hlen_wm, hcnt_buf,
        fun i => hib.symm ▸ (hbuf₀ i).1.symm ▸ (g.idAt P.depth _ le_rfl (xk i)).isLt,
        fun i => (hbuf₀ i).2.trans (hnv i).symm,
        fun i₁ i₂ h12 => (hnv i₁).symm ▸ (hnv i₂).symm ▸ hxk_mono i₁ i₂ h12⟩
    have hft : Memory.FramedTriple w s₀ prog (2 * len + leafRunPot e nodeOf len)
        (Set.Ico tl.mm.streamBase (tl.mm.streamBase + packedWords (layoutTotalBits h) 1 w))
        fun () t => LeafRunsPost w e nodeOf s₀ e.len t := by
      dsimp only [prog, sortLeavesByIdGenProg]
      rw [ite_eq_left hgt, ← Nat.zero_add (2 * len + leafRunPot e nodeOf len)]
      exact (natLog2Prog_spec w tl.mm.uLeaf s₀).call (Set.empty_subset _)
        fun _ _ ⟨hst, hres⟩ _ => hst.symm ▸ hres.symm ▸ hr_ft
    obtain ⟨hvh, hcost, hfr', hchg, hwf', hout', τ, _, hτ_node, hτ_mem, hτ_sort⟩ :=
      hft.realization_of_frontier_eq
    dsimp only [e, mkLeafSortEnv] at τ hτ_node hτ_mem hτ_sort
    refine ⟨⟨lt_trans (by decide) h6w, fun _ => ⟨h6w, hfit_st, hfit_ib, hr_pre⟩⟩, hvh,
      sortLeavesById_cost_le (radBits := e.radBits) hlvl0_d hlen_hi
        (card_image_le_subtreeCount hlvl0_d hu₀ hxk_node nodeOf hnv)
        (hrb.symm ▸ (canonical_idBits_depth_le_one h).two_pow_radBits_le) hcost,
      hfr', hwf', fun a ha => by_contra fun hn => absurd (hchg a hn).1 (not_le_of_gt ha),
      fun a ha => by_contra fun hn =>
        absurd ((hchg a hn).2.trans_le hrv.stream_le_frontier) (not_lt_of_ge ha),
      fun o d hd => hout' o d (hd.elim Or.inl fun h2 =>
        Or.inr ((workSubtreeItemsOffOf_add_mul_le_workBucketCntOffOf P hlen_wm).trans h2)),
      τ, hτ_mem, fun k₁ k₂ h12 => ?_⟩
    rw [(hnv (τ k₁)).symm.trans (hτ_node k₁), (hnv (τ k₂)).symm.trans (hτ_node k₂)]
    exact (lt_or_eq_of_le ((hnv k₁).symm ▸ (hnv k₂).symm ▸ hxk_mono k₁ k₂ h12)).elim Or.inl
      fun heq => Or.inr ⟨heq, (hbuf₀ (τ k₁)).1 ▸ (hbuf₀ (τ k₂)).1 ▸
        hτ_sort k₁ k₂ h12 k₂.isLt heq⟩
  · have hprog_p : prog = pure () := by simp only [prog, sortLeavesByIdGenProg, ite_eq_right hgt]
    have hs' : s' = s₀ := congrArg (fun p => (Memory.spec 0).clientState s₀ p) hprog_p
    exact ⟨⟨lt_trans (by decide) h6w, fun h => absurd h hgt⟩, hprog_p ▸ trivial,
      hprog_p ▸ (memoryCost_pure () s₀).symm ▸ Nat.zero_le _, hs' ▸ rfl, hs' ▸ hwf₀,
      fun _ _ => hs' ▸ rfl, fun _ _ => hs' ▸ rfl, fun _ _ _ => hs' ▸ rfl,
      Equiv.refl _, fun _ => hs' ▸ rfl, fun k₁ k₂ _ =>
        (show k₁ = k₂ from Fin.ext (by omega)) ▸ Or.inr ⟨rfl, le_rfl⟩⟩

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
  have hrv : PairRadixValid 8 48 (e.slice 0 e.len).toRadix s₀ :=
    ⟨rfl, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, hfr₀⟩
  have ⟨hf0_0, hf3_0, hf0_1, hf3_1, hf0_2, hf3_2⟩ :
      (readItemTuple e.buf s₀.mem 0).f0 = 1 ∧ (readItemTuple e.buf s₀.mem 0).f3 = 0 ∧
      (readItemTuple e.buf s₀.mem 1).f0 = 0 ∧ (readItemTuple e.buf s₀.mem 1).f3 = 0 ∧
      (readItemTuple e.buf s₀.mem 2).f0 = 1 ∧ (readItemTuple e.buf s₀.mem 2).f3 = 1 := by
    unfold readItemTuple itemSlotBitOff readBitsAt readBitSlice
    decide
  obtain ⟨hpre, hft⟩ := sortLeafRuns_spec (nodeOf := nodeOf)
    ⟨hwf, hbuf, hrv, by decide, le_rfl, by decide,
      fun i => readBitsAt_lt 0 (itemSlotBitOff e.buf i.val) 1 8 s₀.mem,
      fun ⟨i, hi⟩ => match i, hi with
        | 0, _ => hf3_0 | 1, _ => hf3_1 | 2, _ => hf3_2
        | _ + 3, h => absurd h (Nat.not_lt_of_ge (Nat.le_add_left 3 _)),
      fun _ _ _ => by
        dsimp only [nodeOf]
        split_ifs <;> omega⟩
  obtain ⟨⟨⟩, s₁, -, hs₁, -, -, _, _, _, τ, _, hτ_node, hτ_mem, hτ_sort⟩ := hft.exists_eq
  have hτ_bds : (τ ⟨2, by decide⟩).val = 2 ∧ (τ ⟨0, by decide⟩).val < 2 ∧
      (τ ⟨1, by decide⟩).val < 2 := by
    obtain ⟨hn0, hn1, hn2, h2lt⟩ : _ ∧ _ ∧ _ ∧ _ :=
      ⟨hτ_node ⟨0, by decide⟩, hτ_node ⟨1, by decide⟩, hτ_node ⟨2, by decide⟩,
        (τ ⟨2, by decide⟩).isLt⟩
    dsimp only [nodeOf, e] at hn0 hn1 hn2 h2lt
    split_ifs at hn0 hn1 hn2 <;> omega
  have hne : (τ ⟨0, by decide⟩).val ≠ (τ ⟨1, by decide⟩).val :=
    Fin.val_ne_of_ne (τ.injective.ne (by decide))
  have hord := hτ_sort ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) (by decide) rfl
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
  exact ⟨s₁, realizes_sortLeavesByIdGen, hpre, hs₁.symm,
    (congrArg ItemTuple.f0 hm0).trans hf0_1, (congrArg ItemTuple.f3 hm0).trans hf3_1,
    (congrArg ItemTuple.f0 hm1).trans hf0_0, (congrArg ItemTuple.f3 hm1).trans hf3_0,
    (congrArg ItemTuple.f0 hm2).trans hf0_2, (congrArg ItemTuple.f3 hm2).trans hf3_2⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort

end
