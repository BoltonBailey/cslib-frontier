/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.PairRadix.Env
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.BucketRank
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega

/-!
# Bitstream-Offset 4-Pass Ping-Pong Pair Radix Sort

Implements and certifies a parameter-free (`¬ReadsWidth`, `work = 0`) 4-pass LSD ping-pong radix
sort (`pairRadixSortProg`) for packed `(key, val)` pairs stored at arbitrary non-word-aligned bit
offsets inside a single `Memory` bitstream block (`streamBase`), supporting leaf-slice sorting over
`SubconstantRedundancy`'s scratch layout.

Unlike `CslibFrontier/DataStructure/Dictionary/WordRAM/RadixSortProg.lean`, which sorts keys and
values held in five separate word-aligned `BitPackedArray` base addresses (`keysBase`, `valsBase`,
`tmpKeysBase`, `tmpValsBase`, `cntBase`), `SubconstantRedundancy`'s workspace packs the primary
pair array, ping-pong scratch array, and bucket-count array consecutively at arbitrary bit offsets
(`arrBitOff`, `tmpBitOff`, `cntBitOff`) within one shared `Bitstream` block. This module therefore
operates directly on interleaved `(key, val)` bitfields via `Bitstream.readBitsAtGenProg` and
`Bitstream.writeBitsAtGenProg`:

1. **Single counting pass (`§1`)**: defines the internal single-digit counting pass (`pairPassProg`)
   combining `SeedSampleBase.zeroBucketLoopProg`, frequency tallying,
   `SubtreeSample.prefixSumLoopProg`, and stable scattering along `SubtreeSample.bucketRankPerm`
   (`cost ≤ 10 * 2 ^ radBits + 26 * len`).
2. **4-pass ping-pong driver and specification (`§2`)**: runs four passes with digit shifts
   `0, radBits, 2 * radBits, 3 * radBits` alternating `arrBitOff ↔ tmpBitOff` so the sorted pairs
   land back in `arrBitOff` without a final copy loop (`cost ≤ 40 * 2 ^ radBits + 104 * len`),
   certified by `realizes_pairRadixSort` (`Realizes .exact`, `¬ReadsWidth`, `work = 0`) and
   `pairRadixSort_spec` (`Memory.FramedTriple` over `LeafSort.PairRadix.Env`'s `PairRadixValid`
   and `PairRadixSortPost`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.pairRadixSortProg`:
  parameter-free 4-pass ping-pong LSD pair radix sort program over bitstream offsets.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.PairRadixSortPre`:
  safety domain for `pairRadixSortProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.realizes_pairRadixSort`:
  exact parameter-free (`¬ReadsWidth`, `work = 0`) Word-RAM realization certificate for
  `pairRadixSortProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.pairRadixSort_spec`:
  `Memory.FramedTriple` specification (`cost ≤ 40 * 2 ^ e.radBits + 104 * e.len`) establishing
  `PairRadixSortPre` and `PairRadixSortPost` (frontier preservation, `Memory.WellFormed`, existence
  of a key-sorting permutation of `arrBitOff[0 .. e.len)`, and bitstream preservation outside
  `[e.arrBitOff, e.cntBitOff + 2 ^ e.radBits * e.cntBits)`).

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SeedSampleBase
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample

/-! ## Section 1: Single Counting Pass (`pairPassProg`) -/

private structure PairPassEnv where
  w : ℕ
  streamBase : ℕ
  len : ℕ
  keyBits : ℕ
  valBits : ℕ
  radBits : ℕ
  cntBits : ℕ
  srcBitOff : ℕ
  dstBitOff : ℕ
  cntBitOff : ℕ
  shift : ℕ
  deriving DecidableEq

private word_enc_structure encPairPassEnv : PairPassEnv where
  w : wordWords, streamBase : wordWords, len : wordWords, keyBits : wordWords,
  valBits : wordWords, radBits : wordWords, cntBits : wordWords, srcBitOff : wordWords,
  dstBitOff : wordWords, cntBitOff : wordWords, shift : wordWords

private instance : WordEncoding PairPassEnv := ⟨11, encPairPassEnv⟩

private abbrev PairPassEnv.pairW (p : PairPassEnv) : ℕ :=
  p.keyBits + p.valBits

private def PairPassEnv.toBucketCnt (p : PairPassEnv) : BucketCntEnv :=
  { w := p.w, streamBase := p.streamBase, cntBitOff := p.cntBitOff,
    numBuckets := 2 ^ p.radBits, cntBits := p.cntBits }

private def PairRadixEnv.pass (e : PairRadixEnv) (srcOff dstOff shift : ℕ) : PairPassEnv :=
  ⟨e.w, e.streamBase, e.len, e.keyBits, e.valBits, e.radBits, e.cntBits, srcOff, dstOff,
    e.cntBitOff, shift⟩

private structure PairPassValid (w totalBits : ℕ) (p : PairPassEnv) (s : Memory.State) : Prop where
  w_eq : p.w = w
  keyBits_le : p.keyBits ≤ w
  valBits_le : p.valBits ≤ w
  cntBits_pos : 1 ≤ p.cntBits
  cntBits_le : p.cntBits ≤ w
  len_lt : p.len < 2 ^ p.cntBits
  src_disj_dst :
    p.srcBitOff + p.len * p.pairW ≤ p.dstBitOff ∨
    p.dstBitOff + p.len * p.pairW ≤ p.srcBitOff
  src_le_cnt : p.srcBitOff + p.len * p.pairW ≤ p.cntBitOff
  dst_le_cnt : p.dstBitOff + p.len * p.pairW ≤ p.cntBitOff
  cnt_le_totalBits : p.cntBitOff + 2 ^ p.radBits * p.cntBits ≤ totalBits
  fits_totalBits : Fits w totalBits
  stream_le_frontier : p.streamBase + packedWords totalBits 1 w ≤ s.frontier

private theorem PairPassValid.of_frontier {w totalBits : ℕ} {p : PairPassEnv} {s t : Memory.State}
    (hv : PairPassValid w totalBits p s) (hfr : s.frontier ≤ t.frontier) :
    PairPassValid w totalBits p t :=
  { hv with stream_le_frontier := hv.stream_le_frontier.trans hfr }

private theorem PairPassValid.bucketCnt {w totalBits : ℕ} {p : PairPassEnv} {s : Memory.State}
    (hv : PairPassValid w totalBits p s) : BucketCntValid w totalBits p.toBucketCnt s :=
  ⟨hv.w_eq, hv.cntBits_pos, hv.cntBits_le, hv.fits_totalBits, hv.cnt_le_totalBits,
    hv.stream_le_frontier⟩

private theorem PairPassValid.radBits_lt {w totalBits : ℕ} {p : PairPassEnv} {s : Memory.State}
    (hv : PairPassValid w totalBits p s) : p.radBits < w := by
  have h1 : 2 ^ p.radBits ≤ 2 ^ p.radBits * p.cntBits :=
    Nat.le_mul_of_pos_right _ hv.cntBits_pos
  have h2 := hv.cnt_le_totalBits
  exact (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    (lt_of_le_of_lt (by omega : 2 ^ p.radBits ≤ totalBits) hv.fits_totalBits)

private theorem PairPassValid.cntBitOff_lt {w totalBits : ℕ} {p : PairPassEnv} {s : Memory.State}
    (hv : PairPassValid w totalBits p s) : p.cntBitOff < totalBits := by
  have h1 : 1 ≤ 2 ^ p.radBits * p.cntBits :=
    Nat.mul_pos (Nat.two_pow_pos _) hv.cntBits_pos
  have h2 := hv.cnt_le_totalBits
  omega

private theorem PairPassValid.step_bounds {w totalBits i d : ℕ} {p : PairPassEnv}
    {s : Memory.State} (hv : PairPassValid w totalBits p s) (hi : i < p.len)
    (hd : d < 2 ^ p.radBits) :
    let bSrc := p.srcBitOff + i * p.pairW
    let bCnt := p.cntBitOff + d * p.cntBits
    p.w = w ∧ 0 < w ∧ p.keyBits ≤ w ∧ p.valBits ≤ w ∧ p.radBits < w ∧ p.cntBits ≤ w ∧
    bSrc < totalBits ∧ bSrc + p.keyBits < totalBits ∧ bCnt < totalBits ∧
    p.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
    Fits w bSrc ∧ Fits w (bSrc + p.keyBits) ∧ Fits w bCnt ∧ Fits w (1 <<< p.radBits) ∧
    Fits w p.pairW := by
  have hrbw := hv.radBits_lt
  have hclt := hv.cntBitOff_lt
  have h1w : 1 <<< p.radBits < 2 ^ w := by
    rw [Nat.one_shiftLeft]
    exact Nat.pow_lt_pow_right Nat.one_lt_two hrbw
  have hsrc := hv.src_le_cnt
  have hcnt := hv.cnt_le_totalBits
  have hcb1 := hv.cntBits_pos
  dsimp only [PairPassEnv.pairW] at hsrc ⊢
  have hbSrc_end : p.srcBitOff + i * (p.keyBits + p.valBits) + p.keyBits + p.valBits ≤
      p.cntBitOff := by stride_omega
  have hbCnt_end : p.cntBitOff + d * p.cntBits + p.cntBits ≤ totalBits := by stride_omega
  have hpw_le : p.keyBits + p.valBits ≤ p.len * (p.keyBits + p.valBits) :=
    Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨hv.w_eq, by omega, hv.keyBits_le, hv.valBits_le, hrbw, hv.cntBits_le,
    by omega, by omega, by omega, hv.stream_le_frontier,
    hv.fits_totalBits.of_le (by omega), hv.fits_totalBits.of_le (by omega),
    hv.fits_totalBits.of_le (by omega), h1w, hv.fits_totalBits.of_le (by omega)⟩

private theorem PairPassValid.dst_bounds {w totalBits pos : ℕ} {p : PairPassEnv}
    {s : Memory.State} (hv : PairPassValid w totalBits p s) (hpos : pos < p.len) :
    p.dstBitOff + pos * p.pairW < totalBits ∧
    p.dstBitOff + pos * p.pairW + p.keyBits < totalBits ∧
    Fits w (p.dstBitOff + pos * p.pairW) ∧
    Fits w (p.dstBitOff + pos * p.pairW + p.keyBits) := by
  have hclt := hv.cntBitOff_lt
  have hdst := hv.dst_le_cnt
  dsimp only [PairPassEnv.pairW] at hdst ⊢
  have h1 : p.dstBitOff + pos * (p.keyBits + p.valBits) + p.keyBits + p.valBits ≤ p.cntBitOff := by
    stride_omega
  exact ⟨by omega, by omega, hv.fits_totalBits.of_le (by omega),
    hv.fits_totalBits.of_le (by omega)⟩

private theorem pairDigit_lt {k shift radBits : ℕ} :
    (k >>> shift) &&& ((1 <<< radBits) - 1) < 2 ^ radBits := by
  rw [Nat.one_shiftLeft]
  exact Nat.and_two_pow_sub_one_lt _ _

private theorem pairDigit_eq_div_mod (k shift radBits : ℕ) :
    (k >>> shift) &&& ((1 <<< radBits) - 1) = (k / 2 ^ shift) % 2 ^ radBits := by
  rw [Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

private theorem PairPassValid.readPairAt_eq_of_disj {w totalBits : ℕ} {p : PairPassEnv}
    {s₀ s : Memory.State} (hv : PairPassValid w totalBits p s₀)
    (src : Fin p.len → ℕ × ℕ)
    (hsrc : ∀ i : Fin p.len,
      readPairAt p.streamBase p.srcBitOff p.keyBits p.valBits w s₀.mem i.val = src i)
    (hout : ∀ off wd,
      (off + wd ≤ p.cntBitOff ∨ p.cntBitOff + 2 ^ p.radBits * p.cntBits ≤ off) →
      readBitsAt p.streamBase off wd w s.mem = readBitsAt p.streamBase off wd w s₀.mem) :
    ∀ i : Fin p.len,
      readPairAt p.streamBase p.srcBitOff p.keyBits p.valBits w s.mem i.val = src i := by
  have hsc := hv.src_le_cnt
  dsimp only [PairPassEnv.pairW] at hsc
  intro i
  dsimp only [readPairAt]
  rw [hout _ _ (Or.inl (by stride_omega)), hout _ _ (Or.inl (by stride_omega))]
  exact hsrc i

private def countPairStepProg : PairPassEnv × ℕ → Memory.Prog Unit
  | (p, i) => do
    let k ← readBitsAtGenProg ⟨p.streamBase, p.srcBitOff + i * p.pairW, p.keyBits, p.w⟩
    let d := (k >>> p.shift) &&& ((1 <<< p.radBits) - 1)
    let c ← readBitsAtGenProg ⟨p.streamBase, p.cntBitOff + d * p.cntBits, p.cntBits, p.w⟩
    writeBitsAtGenProg (⟨p.streamBase, p.cntBitOff + d * p.cntBits, p.cntBits, p.w⟩, c + 1)

private def CountPairStepPre (w : ℕ) : PairPassEnv × ℕ → Memory.State → Prop
  | (p, i), s =>
    ∃ totalBits,
      PairPassValid w totalBits p s ∧ i < p.len ∧
      let k := readBitsAt p.streamBase (p.srcBitOff + i * p.pairW) p.keyBits w s.mem
      let d := (k >>> p.shift) &&& ((1 <<< p.radBits) - 1)
      readBitsAt p.streamBase (p.cntBitOff + d * p.cntBits) p.cntBits w s.mem + 1 < 2 ^ p.cntBits

private theorem realizes_countPairStep :
    Realizes .exact countPairStepProg
      (WordEncoding.encode (α := PairPassEnv × ℕ))
      (WordEncoding.encode (α := Unit)) CountPairStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen] cases ⟨p, i⟩
  all_goals (
    obtain ⟨totalBits, hv, hi, hc⟩ := h
    have hd : (readBitsAt p.streamBase (p.srcBitOff + i * p.pairW) p.keyBits w s.mem >>>
        p.shift) &&& ((1 <<< p.radBits) - 1) < 2 ^ p.radBits := pairDigit_lt
    obtain ⟨rfl, hw, hkw, _, _, hcbw, hs_lt, _, hc_lt, hfr, hfit_s, _, hfit_c, hfit_1,
      hfit_pw⟩ := hv.step_bounds hi hd
    have hc_le : readBitsAt p.streamBase _ p.cntBits p.w s.mem + 1 < 2 ^ p.w :=
      hc.trans_le (Nat.pow_le_pow_right Nat.two_pos hcbw)
    have hpow : 1 ≤ 1 <<< p.radBits := (Nat.one_shiftLeft _).symm ▸ Nat.one_le_two_pow
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    first
      | assumption
      | exact ⟨totalBits, rfl, hw, hkw, hs_lt, hfr⟩
      | exact ⟨totalBits, rfl, hw, hcbw, hc_lt, hfr⟩)

private def countPairLoopProg : PairPassEnv × ℕ → Memory.Prog Unit
  | (p, n) => forRangeProg countPairStepProg p n

private theorem realizes_countPairLoop :
    Realizes .exact countPairLoopProg WordEncoding.encode WordEncoding.encode
      (fun w (p, n) s => forRangeSafe countPairStepProg CountPairStepPre w p n s)
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_countPairStep fun ⟨_, _⟩ _ => by
    dsimp only [countPairStepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega

private theorem countPairStep_ft {w totalBits i : ℕ} {p : PairPassEnv} {s : Memory.State}
    (hv : PairPassValid w totalBits p s) (hi : i < p.len) (hwf : Memory.WellFormed w s) :
    let k := readBitsAt p.streamBase (p.srcBitOff + i * p.pairW) p.keyBits w s.mem
    let d := (k >>> p.shift) &&& ((1 <<< p.radBits) - 1)
    let c := readBitsAt p.streamBase (p.cntBitOff + d * p.cntBits) p.cntBits w s.mem
    Memory.FramedTriple w s (countPairStepProg (p, i)) 8
      (Set.Ico p.streamBase (p.streamBase + packedWords totalBits 1 w)) fun () t =>
      t = { mem := writeBitsAt p.streamBase (p.cntBitOff + d * p.cntBits) p.cntBits w s.mem (c + 1),
            frontier := s.frontier } := by
  have hd : (readBitsAt p.streamBase (p.srcBitOff + i * p.pairW) p.keyBits w s.mem >>>
      p.shift) &&& ((1 <<< p.radBits) - 1) < 2 ^ p.radBits := pairDigit_lt
  obtain ⟨rfl, hw, _, _, _, hcbw, hs_lt, _, hc_lt, hfr, _⟩ := hv.step_bounds hi hd
  unfold countPairStepProg
  let k := readBitsAt p.streamBase (p.srcBitOff + i * p.pairW) p.keyBits p.w s.mem
  let d := (k >>> p.shift) &&& ((1 <<< p.radBits) - 1)
  let c := readBitsAt p.streamBase (p.cntBitOff + d * p.cntBits) p.cntBits p.w s.mem
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 6) hw _ _ _ hs_lt hfr ?_
  dsimp only
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hw _ _ _ hc_lt hfr ?_
  exact (writeBitsAtGenProg_framedTriple_unit (val := c + 1) hcbw hc_lt hwf hfr).mono
    le_rfl fun () _ h => h.2

private theorem countPairLoop_spec {w totalBits : ℕ} {p : PairPassEnv} {s₀ : Memory.State}
    (hv : PairPassValid w totalBits p s₀) (hwf₀ : Memory.WellFormed w s₀)
    (bkt : Fin p.len → Fin (2 ^ p.radBits))
    (hbkt : ∀ i : Fin p.len,
      (bkt i).val = ((readPairAt p.streamBase p.srcBitOff p.keyBits p.valBits w s₀.mem i.val).1 >>>
        p.shift) &&& ((1 <<< p.radBits) - 1))
    (hzero : ∀ b < 2 ^ p.radBits,
      readBitsAt p.streamBase (p.cntBitOff + b * p.cntBits) p.cntBits w s₀.mem = 0) :
    let S := Set.Ico p.streamBase (p.streamBase + packedWords totalBits 1 w)
    forRangeSafe countPairStepProg CountPairStepPre w p p.len s₀ ∧
    Memory.FramedTriple w s₀ (countPairLoopProg (p, p.len)) (8 * p.len) S fun () s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      (∀ b : Fin (2 ^ p.radBits),
        readBitsAt p.streamBase (p.cntBitOff + b.val * p.cntBits) p.cntBits w s'.mem =
          bucketCount bkt b) ∧
      (∀ off wd, (off + wd ≤ p.cntBitOff ∨ p.cntBitOff + 2 ^ p.radBits * p.cntBits ≤ off) →
        readBitsAt p.streamBase off wd w s'.mem = readBitsAt p.streamBase off wd w s₀.mem) := by
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) hv.radBits_lt
  have hsc := hv.src_le_cnt
  dsimp only [PairPassEnv.pairW] at hsc
  let inv (m : ℕ) (s : Memory.State) : Prop :=
    s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
    (∀ b : Fin (2 ^ p.radBits),
      readBitsAt p.streamBase (p.cntBitOff + b.val * p.cntBits) p.cntBits w s.mem =
        bucketSeen bkt m b) ∧
    (∀ off wd, (off + wd ≤ p.cntBitOff ∨ p.cntBitOff + 2 ^ p.radBits * p.cntBits ≤ off) →
      readBitsAt p.streamBase off wd w s.mem = readBitsAt p.streamBase off wd w s₀.mem)
  refine forRangeProg_framed inv
    ⟨rfl, hwf₀, fun b => by rw [bucketSeen_zero, hzero b.val b.isLt], fun _ _ _ => rfl⟩
    (fun k hk s ⟨hfr_s, hwf_s, hcnt_s, hout_s⟩ _ => by
      have hv_s := hv.of_frontier hfr_s.symm.le
      have hk_eq : readBitsAt p.streamBase (p.srcBitOff + k * p.pairW) p.keyBits w s.mem =
          readBitsAt p.streamBase (p.srcBitOff + k * p.pairW) p.keyBits w s₀.mem := by
        dsimp only [PairPassEnv.pairW]
        exact hout_s _ _ (Or.inl (by stride_omega))
      have hd_eq : ((readBitsAt p.streamBase (p.srcBitOff + k * p.pairW) p.keyBits w s.mem >>>
          p.shift) &&& ((1 <<< p.radBits) - 1)) = (bkt ⟨k, hk⟩).val := by
        have hb := hbkt ⟨k, hk⟩
        dsimp only [readPairAt] at hb
        rw [hk_eq, ← hb]
      have hc_s := hcnt_s (bkt ⟨k, hk⟩)
      have hseen_le : bucketSeen bkt k (bkt ⟨k, hk⟩) ≤ k :=
        (Finset.card_le_card_of_injOn Fin.val
          (fun _ hi => by
            obtain ⟨_, hlt, _⟩ := Finset.mem_filter.mp hi
            exact Finset.mem_range.mpr hlt)
          (fun _ _ _ _ h => Fin.ext h)).trans_eq (Finset.card_range k)
      have hlen_lt := hv.len_lt
      refine ⟨⟨totalBits, hv_s, hk, ?_⟩,
        (countPairStep_ft hv_s hk hwf_s).mono le_rfl fun () t ht => ?_⟩
      · dsimp only
        rw [hd_eq, hc_s]
        omega
      subst t
      refine ⟨hfr_s, hwf_s.writeBitsAt hv.cntBits_le _, fun b => ?_, fun off wd hob => ?_⟩
      · rw [hd_eq, bucketSeen_succ bkt hk b]
        by_cases hcb : bkt ⟨k, hk⟩ = b
        · subst hcb
          rw [ite_eq_left rfl, ← hc_s]
          exact readBitsAt_writeBitsAt_self _ _ _ _ _ (by omega)
        · rw [ite_eq_right hcb, Nat.add_zero]
          have hne : b.val ≠ (bkt ⟨k, hk⟩).val := fun h => hcb (Fin.ext h.symm)
          rw [readBitsAt_writeBitsAt_of_disjoint hw
            (by rcases lt_or_gt_of_ne hne with h | h <;> [right; left] <;> stride_omega)]
          exact hcnt_s b
      · rw [readBitsAt_writeBitsAt_of_disjoint hw
          (hob.elim (fun h1 => Or.inr (by stride_omega)) (fun h2 => Or.inl (by stride_omega)))]
        exact hout_s off wd hob)
    fun s ⟨hfr_s, hwf_s, hcnt_s, hout_s⟩ _ =>
      ⟨hfr_s, hwf_s, fun b => by rw [hcnt_s b, bucketSeen_eq_bucketCount], hout_s⟩

private def scatterPairStepProg : PairPassEnv × ℕ → Memory.Prog Unit
  | (p, i) => do
    let k ← readBitsAtGenProg ⟨p.streamBase, p.srcBitOff + i * p.pairW, p.keyBits, p.w⟩
    let v ← readBitsAtGenProg
      ⟨p.streamBase, p.srcBitOff + i * p.pairW + p.keyBits, p.valBits, p.w⟩
    let d := (k >>> p.shift) &&& ((1 <<< p.radBits) - 1)
    let pos ← readBitsAtGenProg ⟨p.streamBase, p.cntBitOff + d * p.cntBits, p.cntBits, p.w⟩
    writeBitsAtGenProg (⟨p.streamBase, p.cntBitOff + d * p.cntBits, p.cntBits, p.w⟩, pos + 1)
    writeBitsAtGenProg (⟨p.streamBase, p.dstBitOff + pos * p.pairW, p.keyBits, p.w⟩, k)
    writeBitsAtGenProg
      (⟨p.streamBase, p.dstBitOff + pos * p.pairW + p.keyBits, p.valBits, p.w⟩, v)

private def ScatterPairStepPre (w : ℕ) : PairPassEnv × ℕ → Memory.State → Prop
  | (p, i), s =>
    ∃ totalBits,
      PairPassValid w totalBits p s ∧ i < p.len ∧
      let k := readBitsAt p.streamBase (p.srcBitOff + i * p.pairW) p.keyBits w s.mem
      let d := (k >>> p.shift) &&& ((1 <<< p.radBits) - 1)
      readBitsAt p.streamBase (p.cntBitOff + d * p.cntBits) p.cntBits w s.mem < p.len

private theorem realizes_scatterPairStep :
    Realizes .exact scatterPairStepProg
      (WordEncoding.encode (α := PairPassEnv × ℕ))
      (WordEncoding.encode (α := Unit)) ScatterPairStepPre (fun _ _ => 0) := by
  realize [realizes_readBitsAtGen, realizes_writeBitsAtGen] cases ⟨p, i⟩
  all_goals (
    obtain ⟨totalBits, hv, hi, hpos⟩ := h
    have hd : (readBitsAt p.streamBase (p.srcBitOff + i * p.pairW) p.keyBits w s.mem >>>
        p.shift) &&& ((1 <<< p.radBits) - 1) < 2 ^ p.radBits := pairDigit_lt
    obtain ⟨rfl, hw, hkw, hvw, _, hcbw, hs_lt, hv_lt, hc_lt, hfr, hfit_s, hfit_v, hfit_c,
      hfit_1, hfit_pw⟩ := hv.step_bounds hi hd
    obtain ⟨hdst_k, hdst_v, hfit_dk, hfit_dv⟩ := hv.dst_bounds hpos
    let k := readBitsAt p.streamBase (p.srcBitOff + i * p.pairW) p.keyBits p.w s.mem
    let d := (k >>> p.shift) &&& ((1 <<< p.radBits) - 1)
    have hlen_lt := hv.len_lt
    have hpos_c : readBitsAt p.streamBase (p.cntBitOff + d * p.cntBits) p.cntBits p.w s.mem + 1 <
        2 ^ p.w := by
      have hc_lt_len : readBitsAt p.streamBase (p.cntBitOff + d * p.cntBits) p.cntBits p.w s.mem <
          p.len := hpos
      exact (by omega : _ < 2 ^ p.cntBits).trans_le (Nat.pow_le_pow_right Nat.two_pos hcbw)
    have hpow : 1 ≤ 1 <<< p.radBits := (Nat.one_shiftLeft _).symm ▸ Nat.one_le_two_pow
    repeat rw [clientState_writeBitsAtGenProg] at *
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    first
      | assumption
      | exact ⟨totalBits, rfl, hw, hkw, hs_lt, hfr⟩
      | exact ⟨totalBits, rfl, hw, hvw, hv_lt, hfr⟩
      | exact ⟨totalBits, rfl, hw, hcbw, hc_lt, hfr⟩
      | exact ⟨totalBits, rfl, hw, hkw, hdst_k, hfr⟩
      | exact ⟨totalBits, rfl, hw, hvw, hdst_v, hfr⟩)

private def scatterPairLoopProg : PairPassEnv × ℕ → Memory.Prog Unit
  | (p, n) => forRangeProg scatterPairStepProg p n

private theorem realizes_scatterPairLoop :
    Realizes .exact scatterPairLoopProg WordEncoding.encode WordEncoding.encode
      (fun w (p, n) s => forRangeSafe scatterPairStepProg ScatterPairStepPre w p n s)
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_scatterPairStep fun ⟨_, _⟩ _ => by
    dsimp only [scatterPairStepProg]
    rw [memoryCost_bind', memoryCost_readBitsAtGenProg]
    omega

private theorem scatterPairStep_ft {w totalBits i : ℕ} {p : PairPassEnv} {s : Memory.State}
    (hv : PairPassValid w totalBits p s) (hi : i < p.len) (hwf : Memory.WellFormed w s)
    (hpos : readBitsAt p.streamBase (p.cntBitOff + (((readBitsAt p.streamBase
      (p.srcBitOff + i * p.pairW) p.keyBits w s.mem >>> p.shift) &&&
      ((1 <<< p.radBits) - 1)) * p.cntBits)) p.cntBits w s.mem < p.len) :
    let k := readBitsAt p.streamBase (p.srcBitOff + i * p.pairW) p.keyBits w s.mem
    let v := readBitsAt p.streamBase (p.srcBitOff + i * p.pairW + p.keyBits) p.valBits w s.mem
    let d := (k >>> p.shift) &&& ((1 <<< p.radBits) - 1)
    let pos := readBitsAt p.streamBase (p.cntBitOff + d * p.cntBits) p.cntBits w s.mem
    let mem1 := writeBitsAt p.streamBase (p.cntBitOff + d * p.cntBits) p.cntBits w s.mem (pos + 1)
    let mem2 := writeBitsAt p.streamBase (p.dstBitOff + pos * p.pairW) p.keyBits w mem1 k
    let mem3 := writeBitsAt p.streamBase (p.dstBitOff + pos * p.pairW + p.keyBits) p.valBits
      w mem2 v
    Memory.FramedTriple w s (scatterPairStepProg (p, i)) 18
      (Set.Ico p.streamBase (p.streamBase + packedWords totalBits 1 w)) fun () t =>
      t = { mem := mem3, frontier := s.frontier } := by
  let k := readBitsAt p.streamBase (p.srcBitOff + i * p.pairW) p.keyBits w s.mem
  let v := readBitsAt p.streamBase (p.srcBitOff + i * p.pairW + p.keyBits) p.valBits w s.mem
  let d := (k >>> p.shift) &&& ((1 <<< p.radBits) - 1)
  let pos := readBitsAt p.streamBase (p.cntBitOff + d * p.cntBits) p.cntBits w s.mem
  have hd : d < 2 ^ p.radBits := pairDigit_lt
  obtain ⟨rfl, hw, hkw, hvw, _, hcbw, hs_lt, hv_lt, hc_lt, hfr, _⟩ := hv.step_bounds hi hd
  obtain ⟨hdst_k, hdst_v, _⟩ := hv.dst_bounds hpos
  unfold scatterPairStepProg
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 16) hw _ _ _ hs_lt hfr ?_
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 14) hw _ _ _ hv_lt hfr ?_
  dsimp only
  refine readBitsAtGenProg_framedTriple_bind (c₂ := 12) hw _ _ _ hc_lt hfr ?_
  have hwt1 := writeBitsAtGenProg_framedTriple_unit (w := p.w) (base := p.streamBase)
    (endBit := totalBits) (bitPos := p.cntBitOff + d * p.cntBits) (width := p.cntBits)
    (val := pos + 1) hcbw hc_lt hwf hfr
  have hwf1 := hwf.writeBitsAt (base := p.streamBase)
    (bitPos := p.cntBitOff + d * p.cntBits) hcbw (pos + 1)
  have hwt2 := writeBitsAtGenProg_framedTriple_unit (w := p.w) (base := p.streamBase)
    (endBit := totalBits) (bitPos := p.dstBitOff + pos * p.pairW) (width := p.keyBits)
    (val := k) hkw hdst_k hwf1 hfr
  have hwf2 := hwf1.writeBitsAt (base := p.streamBase)
    (bitPos := p.dstBitOff + pos * p.pairW) hkw k
  have hwt3 := writeBitsAtGenProg_framedTriple_unit (w := p.w) (base := p.streamBase)
    (endBit := totalBits) (bitPos := p.dstBitOff + pos * p.pairW + p.keyBits) (width := p.valBits)
    (val := v) hvw hdst_v hwf2 hfr
  framed_triple

private theorem scatterPairStep_dst_eq {w base dOff kB vB cOff cB numB len k pos b : ℕ}
    {mem : ℕ → ℕ} {src : Fin len → ℕ × ℕ} {bkt : Fin len → Fin numB} (hw : 0 < w)
    (hsrc : ∀ i, (src i).1 < 2 ^ kB ∧ (src i).2 < 2 ^ vB)
    (hdc : dOff + len * (kB + vB) ≤ cOff)
    (hdst : ∀ j : Fin len, j.val < k →
      readPairAt base dOff kB vB w mem ((bucketRankPerm bkt j).val) = src j)
    (j : Fin len) (hj : j.val < k + 1) (hk : k < len)
    (hpk : pos = (bucketRankPerm bkt ⟨k, hk⟩).val)
    (kVal vVal : ℕ) (hkv : (kVal, vVal) = src ⟨k, hk⟩) :
    let mem1 := writeBitsAt base (cOff + b * cB) cB w mem (pos + 1)
    let mem2 := writeBitsAt base (dOff + pos * (kB + vB)) kB w mem1 kVal
    let mem3 := writeBitsAt base (dOff + pos * (kB + vB) + kB) vB w mem2 vVal
    readPairAt base dOff kB vB w mem3 ((bucketRankPerm bkt j).val) = src j := by
  dsimp only [readPairAt]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
  · have hne : (bucketRankPerm bkt j).val ≠ pos :=
      hpk ▸ Fin.val_ne_of_ne ((bucketRankPerm bkt).injective.ne (Fin.ne_of_val_ne hlt.ne))
    have hlt_j := (bucketRankPerm bkt j).isLt
    rw [readBitsAt_writeBitsAt_of_disjoint hw
        (by rcases lt_or_gt_of_ne hne with h | h <;> [right; left] <;> stride_omega),
      readBitsAt_writeBitsAt_of_disjoint hw
        (by rcases lt_or_gt_of_ne hne with h | h <;> [right; left] <;> stride_omega),
      readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by stride_omega)),
      readBitsAt_writeBitsAt_of_disjoint hw
        (by rcases lt_or_gt_of_ne hne with h | h <;> [right; left] <;> stride_omega),
      readBitsAt_writeBitsAt_of_disjoint hw
        (by rcases lt_or_gt_of_ne hne with h | h <;> [right; left] <;> stride_omega),
      readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by stride_omega))]
    exact hdst j hlt
  · have hjeq : (⟨j.val, hk⟩ : Fin len) = j := Fin.ext rfl
    rw [hjeq] at hpk hkv
    have hlt_j := hsrc j
    rw [← hkv] at hlt_j
    rw [← hpk, ← hkv]
    refine Prod.ext ?_ (readBitsAt_writeBitsAt_self _ _ _ _ _ hlt_j.2)
    rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)),
      readBitsAt_writeBitsAt_self _ _ _ _ _ hlt_j.1]

private theorem scatterPairStep_cnt_eq {w base dOff kB vB cOff cB numB len k pos : ℕ}
    {mem : ℕ → ℕ} (bkt : Fin len → Fin numB) (hk : k < len) (hw : 0 < w)
    (hpos1 : pos + 1 < 2 ^ cB) (hdc : dOff + len * (kB + vB) ≤ cOff) (hpos : pos < len)
    (hcnt : ∀ c : Fin numB,
      readBitsAt base (cOff + c.val * cB) cB w mem = bucketPrefix bkt c + bucketSeen bkt k c)
    (hp : pos = bucketPrefix bkt (bkt ⟨k, hk⟩) + bucketSeen bkt k (bkt ⟨k, hk⟩))
    (kVal vVal : ℕ) (c : Fin numB) :
    let mem1 := writeBitsAt base (cOff + (bkt ⟨k, hk⟩).val * cB) cB w mem (pos + 1)
    let mem2 := writeBitsAt base (dOff + pos * (kB + vB)) kB w mem1 kVal
    let mem3 := writeBitsAt base (dOff + pos * (kB + vB) + kB) vB w mem2 vVal
    readBitsAt base (cOff + c.val * cB) cB w mem3 =
      bucketPrefix bkt c + bucketSeen bkt (k + 1) c := by
  dsimp only
  rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inl (by stride_omega)),
    readBitsAt_writeBitsAt_of_disjoint hw (Or.inl (by stride_omega)),
    bucketSeen_succ bkt hk c]
  by_cases hcb : bkt ⟨k, hk⟩ = c
  · subst hcb
    rw [ite_eq_left rfl, ← Nat.add_assoc, ← hp]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ hpos1
  · rw [ite_eq_right hcb, Nat.add_zero]
    have hne : c.val ≠ (bkt ⟨k, hk⟩).val := fun h => hcb (Fin.ext h.symm)
    rw [readBitsAt_writeBitsAt_of_disjoint hw
      (by rcases lt_or_gt_of_ne hne with h | h <;> [right; left] <;> stride_omega)]
    exact hcnt c

private theorem scatterPairLoop_spec {w totalBits : ℕ} {p : PairPassEnv} {s₀ : Memory.State}
    (hv : PairPassValid w totalBits p s₀) (hwf₀ : Memory.WellFormed w s₀)
    (src : Fin p.len → ℕ × ℕ)
    (hsrc_mem : ∀ i : Fin p.len,
      readPairAt p.streamBase p.srcBitOff p.keyBits p.valBits w s₀.mem i.val = src i)
    (hsrc_lt : ∀ i : Fin p.len, (src i).1 < 2 ^ p.keyBits ∧ (src i).2 < 2 ^ p.valBits)
    (bkt : Fin p.len → Fin (2 ^ p.radBits))
    (hbkt : ∀ i : Fin p.len,
      (bkt i).val = ((src i).1 >>> p.shift) &&& ((1 <<< p.radBits) - 1))
    (hpref₀ : ∀ b : Fin (2 ^ p.radBits),
      readBitsAt p.streamBase (p.cntBitOff + b.val * p.cntBits) p.cntBits w s₀.mem =
        bucketPrefix bkt b) :
    let S := Set.Ico p.streamBase (p.streamBase + packedWords totalBits 1 w)
    forRangeSafe scatterPairStepProg ScatterPairStepPre w p p.len s₀ ∧
    Memory.FramedTriple w s₀ (scatterPairLoopProg (p, p.len)) (18 * p.len) S fun () s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      (∀ q : Fin p.len,
        readPairAt p.streamBase p.dstBitOff p.keyBits p.valBits w s'.mem q.val =
          src ((bucketRankPerm bkt).symm q)) ∧
      (∀ off wd,
        (off + wd ≤ p.dstBitOff ∨ p.dstBitOff + p.len * p.pairW ≤ off) →
        (off + wd ≤ p.cntBitOff ∨ p.cntBitOff + 2 ^ p.radBits * p.cntBits ≤ off) →
        readBitsAt p.streamBase off wd w s'.mem = readBitsAt p.streamBase off wd w s₀.mem) := by
  have hw : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) hv.radBits_lt
  have ⟨_, _, _, _, _, _, hsd, hsc, hdc, _, _, _⟩ := hv
  dsimp only [PairPassEnv.pairW] at hsd hsc hdc
  let inv (m : ℕ) (s : Memory.State) : Prop :=
    s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
    (∀ j : Fin p.len, j.val < m →
      readPairAt p.streamBase p.dstBitOff p.keyBits p.valBits w s.mem
        ((bucketRankPerm bkt j).val) = src j) ∧
    (∀ b : Fin (2 ^ p.radBits), readBitsAt p.streamBase (p.cntBitOff + b.val * p.cntBits)
      p.cntBits w s.mem = bucketPrefix bkt b + bucketSeen bkt m b) ∧
    (∀ off wd, (off + wd ≤ p.dstBitOff ∨ p.dstBitOff + p.len * (p.keyBits + p.valBits) ≤ off) →
      (off + wd ≤ p.cntBitOff ∨ p.cntBitOff + 2 ^ p.radBits * p.cntBits ≤ off) →
      readBitsAt p.streamBase off wd w s.mem = readBitsAt p.streamBase off wd w s₀.mem)
  refine forRangeProg_framed inv
    ⟨rfl, hwf₀, fun _ h => absurd h (Nat.not_lt_zero _),
      fun b => by rw [bucketSeen_zero, Nat.add_zero, hpref₀ b], fun _ _ _ _ => rfl⟩
    (fun k hk s ⟨hfr_s, hwf_s, hdst_s, hcnt_s, hout_s⟩ _ => by
      have hv_s := hv.of_frontier hfr_s.symm.le
      let iF : Fin p.len := ⟨k, hk⟩
      set pos := bucketPrefix bkt (bkt iF) + bucketSeen bkt k (bkt iF)
      have hpos_lt : pos < p.len := (bucketRankPerm bkt iF).isLt
      have hpk_eq : pos = (bucketRankPerm bkt iF).val := rfl
      have hsrc_k : readPairAt p.streamBase p.srcBitOff p.keyBits p.valBits w s.mem k = src iF := by
        dsimp only [readPairAt]
        have hkb : k * (p.keyBits + p.valBits) + (p.keyBits + p.valBits) ≤
            p.len * (p.keyBits + p.valBits) := by stride_omega
        rw [hout_s _ _ (by omega) (by omega), hout_s _ _ (by omega) (by omega)]
        exact hsrc_mem iF
      have hd_eq : (readBitsAt p.streamBase (p.srcBitOff + k * (p.keyBits + p.valBits)) p.keyBits w
          s.mem >>> p.shift) &&& ((1 <<< p.radBits) - 1) = (bkt iF).val := by
        rw [show readBitsAt p.streamBase (p.srcBitOff + k * (p.keyBits + p.valBits)) p.keyBits w
          s.mem = (src iF).1 from congrArg Prod.fst hsrc_k, ← hbkt iF]
      have hc_eq : readBitsAt p.streamBase (p.cntBitOff + (bkt iF).val * p.cntBits) p.cntBits w
          s.mem = pos := hcnt_s (bkt iF)
      have hpos_s : readBitsAt p.streamBase (p.cntBitOff + ((readBitsAt p.streamBase
          (p.srcBitOff + k * (p.keyBits + p.valBits)) p.keyBits w s.mem >>> p.shift) &&&
          ((1 <<< p.radBits) - 1)) * p.cntBits) p.cntBits w s.mem < p.len := by
        rw [hd_eq, hc_eq]
        exact hpos_lt
      refine ⟨⟨totalBits, hv_s, hk, hpos_s⟩,
        (scatterPairStep_ft hv_s hk hwf_s hpos_s).mono le_rfl fun () t ht => ?_⟩
      subst t
      dsimp only [PairPassEnv.pairW]
      refine ⟨hfr_s, ((hwf_s.writeBitsAt hv.cntBits_le _).writeBitsAt hv.keyBits_le _).writeBitsAt
          hv.valBits_le _, fun j hj => ?_, fun c => ?_, fun off wd hod hoc => ?_⟩
      · rw [hd_eq, hc_eq]
        exact scatterPairStep_dst_eq hw hsrc_lt hdc hdst_s j hj hk hpk_eq _ _ hsrc_k
      · rw [hd_eq, hc_eq]
        exact scatterPairStep_cnt_eq bkt hk hw (Nat.lt_of_le_of_lt hpos_lt hv.len_lt)
          hdc hpos_lt hcnt_s rfl _ _ c
      · rw [hd_eq, hc_eq]
        have hpo : pos * (p.keyBits + p.valBits) + (p.keyBits + p.valBits) ≤
            p.len * (p.keyBits + p.valBits) := by stride_omega
        rw [readBitsAt_writeBitsAt_of_disjoint hw (by omega),
          readBitsAt_writeBitsAt_of_disjoint hw (by omega),
          readBitsAt_writeBitsAt_of_disjoint hw
            (hoc.elim (fun h1 => Or.inr (by stride_omega)) (fun h2 => Or.inl (by stride_omega)))]
        exact hout_s off wd hod hoc)
    fun _ ⟨hfr_s, hwf_s, hdst_s, _, hout_s⟩ _ => ⟨hfr_s, hwf_s, fun q => by
      simpa only [Equiv.apply_symm_apply] using hdst_s _ ((bucketRankPerm bkt).symm q).isLt, hout_s⟩

private def pairPassProg (p : PairPassEnv) : Memory.Prog Unit := do
    let _ ← zeroBucketLoopProg
      (({ w := p.w, streamBase := p.streamBase, cntBitOff := p.cntBitOff,
          numBuckets := 1 <<< p.radBits, cntBits := p.cntBits }, 0), 1 <<< p.radBits)
    countPairLoopProg (p, p.len)
    let _ ← prefixSumLoopProg
      (({ w := p.w, streamBase := p.streamBase, cntBitOff := p.cntBitOff,
          numBuckets := 1 <<< p.radBits, cntBits := p.cntBits }, (0, 0)), 1 <<< p.radBits)
    scatterPairLoopProg (p, p.len)

private structure PairPassPre (w : ℕ) (p : PairPassEnv) (s : Memory.State) : Prop where
  radBits_lt : p.radBits < w
  zero_pre : ZeroBucketLoopPre w ((p.toBucketCnt, 0), 2 ^ p.radBits) s
  count_pre :
    forRangeSafe countPairStepProg CountPairStepPre w p p.len
      ((Memory.spec 0).clientState s (zeroBucketLoopProg ((p.toBucketCnt, 0), 2 ^ p.radBits)))
  prefix_pre :
    PrefixSumLoopPre w ((p.toBucketCnt, (0, 0)), 2 ^ p.radBits)
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s (zeroBucketLoopProg ((p.toBucketCnt, 0), 2 ^ p.radBits)))
        (countPairLoopProg (p, p.len)))
  scatter_pre :
    forRangeSafe scatterPairStepProg ScatterPairStepPre w p p.len
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s (zeroBucketLoopProg ((p.toBucketCnt, 0), 2 ^ p.radBits)))
          (countPairLoopProg (p, p.len)))
        (prefixSumLoopProg ((p.toBucketCnt, (0, 0)), 2 ^ p.radBits)))

private theorem realizes_pairPass :
    Realizes .exact pairPassProg WordEncoding.encode WordEncoding.encode
      PairPassPre (fun _ _ => 0) := by
  realize [realizes_zeroBucketLoop, realizes_countPairLoop, realizes_prefixSumLoop,
    realizes_scatterPairLoop]
  all_goals (
    obtain ⟨hrb, hz, hc, hp, hs⟩ := h
    have h1sh : 1 <<< d.radBits = 2 ^ d.radBits := Nat.one_shiftLeft _
    dsimp only [PairPassEnv.toBucketCnt, Fits] at *
    rw [h1sh] at *
    first
      | exact Nat.pow_lt_pow_right Nat.one_lt_two hrb
      | exact hz
      | exact hc
      | exact hp
      | exact hs)

private theorem bucketRankPerm_mono_mod {len radBits shift : ℕ} {key : Fin len → ℕ}
    (hsorted : ∀ i₁ i₂ : Fin len, i₁.val ≤ i₂.val →
      key i₁ % 2 ^ shift ≤ key i₂ % 2 ^ shift)
    (bkt : Fin len → Fin (2 ^ radBits))
    (hbkt : ∀ i : Fin len, (bkt i).val = (key i / 2 ^ shift) % 2 ^ radBits) :
    let σ := (bucketRankPerm bkt).symm
    ∀ q₁ q₂ : Fin len, q₁.val ≤ q₂.val →
      key (σ q₁) % 2 ^ (shift + radBits) ≤ key (σ q₂) % 2 ^ (shift + radBits) := by
  intro σ q₁ q₂ hq
  have hle : (bucketRankPerm bkt (σ q₁)).val ≤ (bucketRankPerm bkt (σ q₂)).val := by
    simpa only [σ, Equiv.apply_symm_apply] using hq
  have hsplit (i : Fin len) :
      key i % 2 ^ (shift + radBits) = key i % 2 ^ shift + 2 ^ shift * (bkt i).val := by
    rw [hbkt i, Nat.pow_add, Nat.mod_mul]
  rw [hsplit (σ q₁), hsplit (σ q₂)]
  rcases lt_or_eq_of_le (bucketRankPerm_bkt_mono bkt hle) with hlt | heq
  · have hm := Nat.mul_le_mul_left (2 ^ shift) hlt
    have := Nat.mod_lt (key (σ q₁)) (Nat.two_pow_pos shift)
    rw [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at hm
    omega
  · have hb : bkt (σ q₁) = bkt (σ q₂) := Fin.ext heq
    have hi : (σ q₁).val ≤ (σ q₂).val := by
      by_contra hlt
      have hr : bucketRank bkt (σ q₂) < bucketRank bkt (σ q₁) :=
        Finset.card_lt_card (Finset.ssubset_iff_of_subset
          (fun l hl => by
            obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hl
            exact Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, h1.trans (by omega), h2.trans hb.symm⟩) |>.mpr
          ⟨σ q₂, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hb.symm⟩, fun hm => by
            obtain ⟨_, hlt', _⟩ := Finset.mem_filter.mp hm
            exact Nat.lt_irrefl _ hlt'⟩)
      change bucketPrefix bkt (bkt (σ q₁)) + bucketRank bkt (σ q₁) ≤
        bucketPrefix bkt (bkt (σ q₂)) + bucketRank bkt (σ q₂) at hle
      rw [hb] at hle
      omega
    have := hsorted (σ q₁) (σ q₂) hi
    rw [heq]
    omega

private structure PairPassPost (w : ℕ) (p : PairPassEnv) (s₀ : Memory.State)
    (src : Fin p.len → ℕ × ℕ) (s' : Memory.State) : Prop where
  frontier_eq : s'.frontier = s₀.frontier
  wf : Memory.WellFormed w s'
  perm_sorted :
    ∃ σ : Equiv.Perm (Fin p.len),
      (∀ q : Fin p.len,
        readPairAt p.streamBase p.dstBitOff p.keyBits p.valBits w s'.mem q.val = src (σ q)) ∧
      (∀ q₁ q₂ : Fin p.len, q₁.val ≤ q₂.val →
        (src (σ q₁)).1 % 2 ^ (p.shift + p.radBits) ≤
          (src (σ q₂)).1 % 2 ^ (p.shift + p.radBits))
  outside_eq :
    ∀ off wd,
      (off + wd ≤ p.dstBitOff ∨ p.dstBitOff + p.len * p.pairW ≤ off) →
      (off + wd ≤ p.cntBitOff ∨ p.cntBitOff + 2 ^ p.radBits * p.cntBits ≤ off) →
      readBitsAt p.streamBase off wd w s'.mem = readBitsAt p.streamBase off wd w s₀.mem

private theorem pairPass_spec {w totalBits : ℕ} {p : PairPassEnv} {s₀ : Memory.State}
    (hv : PairPassValid w totalBits p s₀) (hwf₀ : Memory.WellFormed w s₀)
    (src : Fin p.len → ℕ × ℕ)
    (hsrc_mem : ∀ i : Fin p.len,
      readPairAt p.streamBase p.srcBitOff p.keyBits p.valBits w s₀.mem i.val = src i)
    (hsrc_sorted : ∀ i₁ i₂ : Fin p.len, i₁.val ≤ i₂.val →
      (src i₁).1 % 2 ^ p.shift ≤ (src i₂).1 % 2 ^ p.shift) :
    let S := Set.Ico p.streamBase (p.streamBase + packedWords totalBits 1 w)
    PairPassPre w p s₀ ∧
    Memory.FramedTriple w s₀ (pairPassProg p) (10 * 2 ^ p.radBits + 26 * p.len) S fun () s' =>
      PairPassPost w p s₀ src s' := by
  have hsrc_lt : ∀ i : Fin p.len, (src i).1 < 2 ^ p.keyBits ∧ (src i).2 < 2 ^ p.valBits :=
    fun i => ⟨hsrc_mem i ▸ readBitsAt_lt _ _ _ _ _, hsrc_mem i ▸ readBitsAt_lt _ _ _ _ _⟩
  let bkt : Fin p.len → Fin (2 ^ p.radBits) := fun i =>
    ⟨((src i).1 >>> p.shift) &&& ((1 <<< p.radBits) - 1), pairDigit_lt⟩
  obtain ⟨hz_pre, hz_ft⟩ := zeroBucketLoop_spec hv.bucketCnt hwf₀
  dsimp only [PairPassEnv.toBucketCnt] at hz_ft
  obtain ⟨_, s₁, -, hs₁_eq, -, -, hfr₁, hwf₁, hz₁, hout₁⟩ := hz_ft.exists_eq
  have hv₁ := hv.of_frontier hfr₁.symm.le
  have hsrc₁ := hv.readPairAt_eq_of_disj src hsrc_mem hout₁
  obtain ⟨hc_pre, hc_ft⟩ := countPairLoop_spec hv₁ hwf₁ bkt (fun i => by rw [hsrc₁ i]) hz₁
  obtain ⟨⟨⟩, s₂, -, hs₂_eq, -, -, hfr₂, hwf₂, hcnt₂, hout₂⟩ := hc_ft.exists_eq
  have hv₂ := hv₁.of_frontier hfr₂.symm.le
  have htot_lt : ∑ c : Fin (2 ^ p.radBits), bucketCount bkt c < 2 ^ p.cntBits := by
    rw [sum_bucketCount_eq]
    exact hv.len_lt
  obtain ⟨hp_pre, hp_ft⟩ := prefixSumLoop_spec hv₂.bucketCnt hwf₂ (bucketCount bkt) hcnt₂ htot_lt
  dsimp only [PairPassEnv.toBucketCnt] at hp_ft
  obtain ⟨_, s₃, -, hs₃_eq, -, -, hfr₃, hwf₃, hpref₃, hout₃⟩ := hp_ft.exists_eq
  have hv₃ := hv₂.of_frontier hfr₃.symm.le
  have hsrc₃ := hv₂.readPairAt_eq_of_disj src (hv₁.readPairAt_eq_of_disj src hsrc₁ hout₂) hout₃
  obtain ⟨hs_pre, hs_ft⟩ :=
    scatterPairLoop_spec hv₃ hwf₃ src hsrc₃ hsrc_lt bkt (fun _ => rfl) (fun b => hpref₃ b)
  refine ⟨⟨hv.radBits_lt, hz_pre, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [PairPassEnv.toBucketCnt, hs₁_eq] using hc_pre
  · simpa only [PairPassEnv.toBucketCnt, hs₁_eq, hs₂_eq] using hp_pre
  · simpa only [PairPassEnv.toBucketCnt, hs₁_eq, hs₂_eq, hs₃_eq] using hs_pre
  unfold pairPassProg
  rw [show 1 <<< p.radBits = 2 ^ p.radBits from Nat.one_shiftLeft _]
  refine Memory.FramedTriple.mono
    (c := 4 * 2 ^ p.radBits + (8 * p.len + (6 * 2 ^ p.radBits + 18 * p.len)))
    ?_ (by omega) fun _ _ => id
  exact hz_ft.seq subset_rfl (hs₁_eq ▸ hc_ft.seq subset_rfl (hs₂_eq ▸ hp_ft.seq subset_rfl
    (hs₃_eq ▸ hs_ft.mono le_rfl fun () s' ⟨hfr', hwf', hdst', hout'⟩ =>
      { frontier_eq := hfr'.trans (hfr₃.trans (hfr₂.trans hfr₁))
        wf := hwf'
        perm_sorted := ⟨(bucketRankPerm bkt).symm, hdst', bucketRankPerm_mono_mod hsrc_sorted bkt
          fun i => pairDigit_eq_div_mod (src i).1 p.shift p.radBits⟩
        outside_eq := fun off wd hod hoc => (hout' off wd hod hoc).trans
          ((hout₃ off wd hoc).trans ((hout₂ off wd hoc).trans (hout₁ off wd hoc))) })))

/-! ## Section 2: 4-Pass Ping-Pong Driver and Specification -/

/-- Parameter-free 4-pass ping-pong LSD pair radix sort over bitstream offsets (`arrBitOff` ↔
`tmpBitOff`). -/
def pairRadixSortProg (e : PairRadixEnv) : Memory.Prog Unit := do
    pairPassProg
      { w := e.w, streamBase := e.streamBase, len := e.len, keyBits := e.keyBits,
        valBits := e.valBits, radBits := e.radBits, cntBits := e.cntBits, srcBitOff := e.arrBitOff,
        dstBitOff := e.tmpBitOff, cntBitOff := e.cntBitOff, shift := 0 }
    pairPassProg
      { w := e.w, streamBase := e.streamBase, len := e.len, keyBits := e.keyBits,
        valBits := e.valBits, radBits := e.radBits, cntBits := e.cntBits, srcBitOff := e.tmpBitOff,
        dstBitOff := e.arrBitOff, cntBitOff := e.cntBitOff, shift := e.radBits }
    pairPassProg
      { w := e.w, streamBase := e.streamBase, len := e.len, keyBits := e.keyBits,
        valBits := e.valBits, radBits := e.radBits, cntBits := e.cntBits, srcBitOff := e.arrBitOff,
        dstBitOff := e.tmpBitOff, cntBitOff := e.cntBitOff, shift := 2 * e.radBits }
    pairPassProg
      { w := e.w, streamBase := e.streamBase, len := e.len, keyBits := e.keyBits,
        valBits := e.valBits, radBits := e.radBits, cntBits := e.cntBits, srcBitOff := e.tmpBitOff,
        dstBitOff := e.arrBitOff, cntBitOff := e.cntBitOff, shift := 3 * e.radBits }

private structure PairRadixSortPreBody (w : ℕ) (e : PairRadixEnv) (s₀ : Memory.State) : Prop where
  fits_two_rad : Fits w (2 * e.radBits)
  fits_three_rad : Fits w (3 * e.radBits)
  pass0 : PairPassPre w (e.pass e.arrBitOff e.tmpBitOff 0) s₀
  pass1 :
    PairPassPre w (e.pass e.tmpBitOff e.arrBitOff e.radBits)
      ((Memory.spec 0).clientState s₀ (pairPassProg (e.pass e.arrBitOff e.tmpBitOff 0)))
  pass2 :
    PairPassPre w (e.pass e.arrBitOff e.tmpBitOff (2 * e.radBits))
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState s₀ (pairPassProg (e.pass e.arrBitOff e.tmpBitOff 0)))
        (pairPassProg (e.pass e.tmpBitOff e.arrBitOff e.radBits)))
  pass3 :
    PairPassPre w (e.pass e.tmpBitOff e.arrBitOff (3 * e.radBits))
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s₀ (pairPassProg (e.pass e.arrBitOff e.tmpBitOff 0)))
          (pairPassProg (e.pass e.tmpBitOff e.arrBitOff e.radBits)))
        (pairPassProg (e.pass e.arrBitOff e.tmpBitOff (2 * e.radBits))))

/-- Safety domain for `pairRadixSortProg`. -/
def PairRadixSortPre (w : ℕ) (e : PairRadixEnv) (s₀ : Memory.State) : Prop :=
  PairRadixSortPreBody w e s₀

/-- Parameter-free (`¬ReadsWidth`, `work = 0`) `Realizes .exact` certificate for
`pairRadixSortProg`. -/
theorem realizes_pairRadixSort :
    Realizes .exact pairRadixSortProg WordEncoding.encode WordEncoding.encode
      PairRadixSortPre (fun _ _ => 0) := by
  realize [realizes_pairPass]
  all_goals (
    dsimp only [PairRadixSortPre] at h
    obtain ⟨h2r, h3r, hp0, hp1, hp2, hp3⟩ := h
    dsimp only [PairRadixEnv.pass, Fits] at *
    first
      | exact h2r
      | exact h3r
      | exact hp0
      | exact hp1
      | exact hp2
      | exact hp3)

private theorem three_mul_lt_two_pow {r w : ℕ} (h : r < w) : 3 * r < 2 ^ w := by
  have hbase : ∀ n, 3 * n < 2 ^ (n + 1) := by
    intro n
    induction n with
    | zero => decide
    | succ n ih =>
      rw [Nat.pow_succ]
      rcases n with _ | n
      · decide
      · have h4 : 4 ≤ 2 ^ (n + 2) :=
          (show 4 = 2 ^ 2 by decide) ▸ Nat.pow_le_pow_right Nat.two_pos (by omega)
        omega
  exact (hbase r).trans_le (Nat.pow_le_pow_right Nat.two_pos h)

private theorem PairRadixValid.pass_valid {w totalBits : ℕ} {e : PairRadixEnv}
    {s : Memory.State} (hv : PairRadixValid w totalBits e s) (shift : ℕ) :
    PairPassValid w totalBits (e.pass e.arrBitOff e.tmpBitOff shift) s ∧
    PairPassValid w totalBits (e.pass e.tmpBitOff e.arrBitOff shift) s := by
  have hat := hv.arr_le_tmp
  have htc := hv.tmp_le_cnt
  have hac : e.arrBitOff + e.len * (e.keyBits + e.valBits) ≤ e.cntBitOff := by omega
  exact ⟨⟨hv.w_eq, hv.keyBits_le, hv.valBits_le, hv.cntBits_pos, hv.cntBits_le, hv.len_lt,
      Or.inl hat, hac, htc, hv.cnt_le_totalBits, hv.fits_totalBits, hv.stream_le_frontier⟩,
    ⟨hv.w_eq, hv.keyBits_le, hv.valBits_le, hv.cntBits_pos, hv.cntBits_le, hv.len_lt,
      Or.inr hat, htc, hac, hv.cnt_le_totalBits, hv.fits_totalBits, hv.stream_le_frontier⟩⟩

/-- Framed specification for `pairRadixSortProg`: sorts `arrBitOff[0 .. e.len)` in nondecreasing
key order (`cost ≤ 40 * 2 ^ e.radBits + 104 * e.len`), establishing `PairRadixSortPre` and
`PairRadixSortPost`. -/
theorem pairRadixSort_spec {w totalBits : ℕ} {e : PairRadixEnv} {s₀ : Memory.State}
    (hv : PairRadixValid w totalBits e s₀) (hwf₀ : Memory.WellFormed w s₀)
    (orig : Fin e.len → ℕ × ℕ)
    (horig : ∀ i : Fin e.len,
      readPairAt e.streamBase e.arrBitOff e.keyBits e.valBits w s₀.mem i.val = orig i) :
    let S := Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)
    PairRadixSortPre w e s₀ ∧
    Memory.FramedTriple w s₀ (pairRadixSortProg e) (40 * 2 ^ e.radBits + 104 * e.len) S
      fun () s' => PairRadixSortPost w e s₀ orig s' := by
  have hat := hv.arr_le_tmp
  have htc := hv.tmp_le_cnt
  obtain ⟨hp0, hft0⟩ := pairPass_spec (hv.pass_valid 0).1 hwf₀ orig horig fun _ _ _ => by
    simp only [PairRadixEnv.pass, pow_zero, Nat.mod_one, le_refl]
  obtain ⟨⟨⟩, s₁, -, hs₁_eq, -, -, hpost₁⟩ := hft0.exists_eq
  obtain ⟨σ₀, hmem₁, hsort₁⟩ := hpost₁.perm_sorted
  have hv₁ := hv.of_frontier hpost₁.frontier_eq.symm.le
  obtain ⟨hp1, hft1⟩ := pairPass_spec (hv₁.pass_valid e.radBits).2 hpost₁.wf
    (fun i => orig (σ₀ i)) hmem₁ fun q₁ q₂ h12 => by
      simpa only [PairRadixEnv.pass, Nat.zero_add] using hsort₁ q₁ q₂ h12
  obtain ⟨⟨⟩, s₂, -, hs₂_eq, -, -, hpost₂⟩ := hft1.exists_eq
  obtain ⟨σ₁, hmem₂, hsort₂⟩ := hpost₂.perm_sorted
  have hv₂ := hv₁.of_frontier hpost₂.frontier_eq.symm.le
  obtain ⟨hp2, hft2⟩ := pairPass_spec (hv₂.pass_valid (2 * e.radBits)).1 hpost₂.wf
    (fun i => orig (σ₀ (σ₁ i))) hmem₂ fun q₁ q₂ h12 => by
      simpa only [PairRadixEnv.pass, two_mul] using hsort₂ q₁ q₂ h12
  obtain ⟨⟨⟩, s₃, -, hs₃_eq, -, -, hpost₃⟩ := hft2.exists_eq
  obtain ⟨σ₂, hmem₃, hsort₃⟩ := hpost₃.perm_sorted
  have hv₃ := hv₂.of_frontier hpost₃.frontier_eq.symm.le
  obtain ⟨hp3, hft3⟩ := pairPass_spec (hv₃.pass_valid (3 * e.radBits)).2 hpost₃.wf
    (fun i => orig (σ₀ (σ₁ (σ₂ i)))) hmem₃ fun q₁ q₂ h12 => by
      simpa only [PairRadixEnv.pass,
        show 2 * e.radBits + e.radBits = 3 * e.radBits by omega] using hsort₃ q₁ q₂ h12
  have h3r : Fits w (3 * e.radBits) := three_mul_lt_two_pow (hv.pass_valid 0).1.radBits_lt
  refine ⟨⟨h3r.of_le (by omega), h3r, hp0, ?_, ?_, ?_⟩, ?_⟩
  · simpa only [hs₁_eq] using hp1
  · simpa only [hs₁_eq, hs₂_eq] using hp2
  · simpa only [hs₁_eq, hs₂_eq, hs₃_eq] using hp3
  unfold pairRadixSortProg
  dsimp only [PairRadixEnv.pass] at hft0 hft1 hft2 hft3 hs₁_eq hs₂_eq hs₃_eq
  have hkb4 := hv.keyBits_le_four_rad
  let c1 := 10 * 2 ^ e.radBits + 26 * e.len
  refine Memory.FramedTriple.mono (c := c1 + (c1 + (c1 + c1))) ?_ (by omega) fun _ _ => id
  exact hft0.seq subset_rfl (hs₁_eq ▸ hft1.seq subset_rfl (hs₂_eq ▸ hft2.seq subset_rfl
    (hs₃_eq ▸ hft3.mono le_rfl fun () s' hpost₄ =>
      let ⟨σ₃, hmem₄, hsort₄⟩ := hpost₄.perm_sorted
      let τ : Equiv.Perm (Fin e.len) := ((σ₃.trans σ₂).trans σ₁).trans σ₀
      have hlt4 : ∀ i : Fin e.len, (orig i).1 < 2 ^ (3 * e.radBits + e.radBits) := fun i =>
        ((horig i ▸ readBitsAt_lt _ _ _ _ _ : (orig i).1 < 2 ^ e.keyBits)).trans_le
          (Nat.pow_le_pow_right Nat.two_pos (by omega))
      { frontier_eq := hpost₄.frontier_eq.trans
          (hpost₃.frontier_eq.trans (hpost₂.frontier_eq.trans hpost₁.frontier_eq))
        wf := hpost₄.wf
        perm_sorted := ⟨τ, fun q => hmem₄ q, fun q₁ q₂ h12 => by
          have hm := hsort₄ q₁ q₂ h12
          change (orig (τ q₁)).1 % 2 ^ (3 * e.radBits + e.radBits) ≤
            (orig (τ q₂)).1 % 2 ^ (3 * e.radBits + e.radBits) at hm
          rwa [Nat.mod_eq_of_lt (hlt4 (τ q₁)), Nat.mod_eq_of_lt (hlt4 (τ q₂))] at hm⟩
        outside_eq := fun off wd h => by
          have ha : off + wd ≤ e.arrBitOff ∨ e.arrBitOff + e.len * (e.keyBits + e.valBits) ≤ off :=
            h.elim Or.inl fun h2 => Or.inr (by omega)
          have ht : off + wd ≤ e.tmpBitOff ∨ e.tmpBitOff + e.len * (e.keyBits + e.valBits) ≤ off :=
            h.elim (fun h1 => Or.inl (by omega)) fun h2 => Or.inr (by omega)
          have hc : off + wd ≤ e.cntBitOff ∨ e.cntBitOff + 2 ^ e.radBits * e.cntBits ≤ off :=
            h.elim (fun h1 => Or.inl (by omega)) Or.inr
          exact (hpost₄.outside_eq off wd ha hc).trans ((hpost₃.outside_eq off wd ht hc).trans
            ((hpost₂.outside_eq off wd ha hc).trans (hpost₁.outside_eq off wd ht hc))) })))

private example :
    let e : PairRadixEnv := ⟨8, 0, 2, 2, 1, 1, 2, 0, 6, 12⟩
    let s₀ : Memory.State := { mem := fun a => if a = 0 then 2 + 8 + 32 else 0, frontier := 4 }
    Realizes .exact pairRadixSortProg WordEncoding.encode WordEncoding.encode
      PairRadixSortPre (fun _ _ => 0) ∧
    PairRadixSortPre 8 e s₀ ∧
    readPairAt 0 0 2 1 8 ((Memory.spec 0).clientState s₀ (pairRadixSortProg e)).mem 0 = (1, 1) ∧
    readPairAt 0 0 2 1 8 ((Memory.spec 0).clientState s₀ (pairRadixSortProg e)).mem 1 = (2, 0) := by
  intro e s₀
  have hv : PairRadixValid 8 16 e s₀ :=
    { w_eq := rfl
      keyBits_le := by decide
      valBits_le := by decide
      keyBits_le_four_rad := by decide
      cntBits_pos := by decide
      cntBits_le := by decide
      len_lt := by decide
      arr_le_tmp := by decide
      tmp_le_cnt := by decide
      cnt_le_totalBits := by decide
      fits_totalBits := by decide
      stream_le_frontier := by decide }
  have hwf : Memory.WellFormed 8 s₀ := ⟨by decide, fun a => by
    dsimp only [s₀]
    split_ifs <;> decide⟩
  obtain ⟨hpre, hft⟩ := pairRadixSort_spec hv hwf
    (fun i => readPairAt 0 0 2 1 8 s₀.mem i.val) (fun _ => rfl)
  obtain ⟨⟨⟩, s', -, hs', -, -, hpost⟩ := hft.exists_eq
  obtain ⟨τ, hmem', hsort'⟩ := hpost.perm_sorted
  have h01 : readPairAt 0 0 2 1 8 s₀.mem 0 = (2, 0) ∧
      readPairAt 0 0 2 1 8 s₀.mem 1 = (1, 1) := by
    unfold readPairAt readBitsAt readBitSlice
    decide
  have hord := hsort' ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
  have hne : τ ⟨0, by decide⟩ ≠ τ ⟨1, by decide⟩ := τ.injective.ne (by decide)
  have ha : (τ ⟨0, by decide⟩).val = 0 ∨ (τ ⟨0, by decide⟩).val = 1 := by
    have hlt0 : (τ ⟨0, by decide⟩).val < 2 := (τ ⟨0, by decide⟩).isLt
    omega
  have hb : (τ ⟨1, by decide⟩).val = 0 ∨ (τ ⟨1, by decide⟩).val = 1 := by
    have hlt1 : (τ ⟨1, by decide⟩).val < 2 := (τ ⟨1, by decide⟩).isLt
    omega
  have hvals : readPairAt 0 0 2 1 8 s₀.mem (τ ⟨0, by decide⟩).val = (1, 1) ∧
      readPairAt 0 0 2 1 8 s₀.mem (τ ⟨1, by decide⟩).val = (2, 0) := by
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact absurd (Fin.ext (ha.trans hb.symm)) hne
    · rw [ha, hb, h01.1, h01.2] at hord
      omega
    · rw [ha, hb]
      exact ⟨h01.2, h01.1⟩
    · exact absurd (Fin.ext (ha.trans hb.symm)) hne
  refine ⟨realizes_pairRadixSort, hpre, ?_, ?_⟩
  · rw [hs']
    exact (hmem' ⟨0, by decide⟩).trans hvals.1
  · rw [hs']
    exact (hmem' ⟨1, by decide⟩).trans hvals.2

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort

end
