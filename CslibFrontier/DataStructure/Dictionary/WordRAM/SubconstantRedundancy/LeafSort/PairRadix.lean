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
import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.SubtreeSample.BucketRank
import CslibFrontier.Foundations.Data.Nat.Power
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

* `Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.LeafSort.writePairAt_framedTriple`:
  `Memory.FramedTriple` specification (`cost ≤ 8`) for writing one packed `(key, val)` pair slot.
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

private theorem readPairAt_congr {base off kB vB w idx : ℕ} {mem' mem : ℕ → ℕ}
    (h : ∀ o wd, off + idx * (kB + vB) ≤ o → o + wd ≤ off + idx * (kB + vB) + (kB + vB) →
      readBitsAt base o wd w mem' = readBitsAt base o wd w mem) :
    readPairAt base off kB vB w mem' idx = readPairAt base off kB vB w mem idx := by
  dsimp only [readPairAt]
  rw [h _ _ (by omega) (by omega), h _ _ (by omega) (by omega)]

/-- Framed specification for writing packed `(key, val)` pair `idx` at bitstream offset `off`
(`cost ≤ 8`), using `writeBitsAtGenProg_framedTriple`'s padded-block access bound on the second
field (`off + idx * (keyBits + valBits) + keyBits < totalBits`). -/
theorem writePairAt_framedTriple
    {w base totalBits off keyBits valBits idx kVal vVal : ℕ} {s : Memory.State}
    (hkw : keyBits ≤ w) (hvw : valBits ≤ w)
    (hpos : off + idx * (keyBits + valBits) + keyBits < totalBits)
    (hk : kVal < 2 ^ keyBits) (hv : vVal < 2 ^ valBits)
    (hwf : Memory.WellFormed w s)
    (hfr : base + packedWords totalBits 1 w ≤ s.frontier) :
    let b := off + idx * (keyBits + valBits)
    Memory.FramedTriple w s
      (do writeBitsAtGenProg (⟨base, b, keyBits, w⟩, kVal)
          writeBitsAtGenProg (⟨base, b + keyBits, valBits, w⟩, vVal))
      8 (Set.Ico base (base + packedWords totalBits 1 w)) fun () t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      readPairAt base off keyBits valBits w t.mem idx = (kVal, vVal) ∧
      (∀ j, j ≠ idx →
        readPairAt base off keyBits valBits w t.mem j =
          readPairAt base off keyBits valBits w s.mem j) ∧
      (∀ o wd, (o + wd ≤ b ∨ b + (keyBits + valBits) ≤ o) →
        readBitsAt base o wd w t.mem = readBitsAt base o wd w s.mem) := by
  intro b
  have hw : 0 < w := pos_of_packedWords_le hwf hfr
  have hwt1 := writeBitsAtGenProg_framedTriple_unit (val := kVal) hkw (by omega : b < totalBits)
    hwf hfr
  have hwf1 := hwf.writeBitsAt (base := base) (bitPos := b) hkw kVal
  have hwt2 := writeBitsAtGenProg_framedTriple_unit (val := vVal) hvw
    (hpos : b + keyBits < totalBits) hwf1 hfr
  framed_walk
  have hout : ∀ o wd, (o + wd ≤ b ∨ b + (keyBits + valBits) ≤ o) →
      readBitsAt base o wd w
        (writeBitsAt base (b + keyBits) valBits w (writeBitsAt base b keyBits w s.mem kVal) vVal) =
      readBitsAt base o wd w s.mem := fun o wd hd => by
    rw [readBitsAt_writeBitsAt_of_disjoint hw (by omega),
      readBitsAt_writeBitsAt_of_disjoint hw (by omega)]
  refine ⟨rfl, hwf1.writeBitsAt hvw vVal, Prod.ext ?_ (readBitsAt_writeBitsAt_self _ _ _ _ _ hv),
    fun j hne => readPairAt_congr fun o wd hlo hhi => hout o wd ?_, hout⟩
  · dsimp only [readPairAt]
    rw [readBitsAt_writeBitsAt_of_disjoint hw (Or.inr (by omega)),
      readBitsAt_writeBitsAt_self _ _ _ _ _ hk]
  · dsimp only [b]
    exact (lt_or_gt_of_ne hne).elim (fun _ => Or.inl (by stride_omega))
      fun _ => Or.inr (by stride_omega)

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

private abbrev pairDigit (k shift radBits : ℕ) : ℕ :=
  (k >>> shift) &&& ((1 <<< radBits) - 1)

private abbrev PairCntEq (w : ℕ) (p : PairPassEnv) (mem : ℕ → ℕ)
    (f : Fin (2 ^ p.radBits) → ℕ) : Prop :=
  ∀ b : Fin (2 ^ p.radBits),
    readBitsAt p.streamBase (p.cntBitOff + b.val * p.cntBits) p.cntBits w mem = f b

private abbrev PairCntOutside (w : ℕ) (p : PairPassEnv) (mem' mem : ℕ → ℕ) : Prop :=
  ∀ off wd, (off + wd ≤ p.cntBitOff ∨ p.cntBitOff + 2 ^ p.radBits * p.cntBits ≤ off) →
    readBitsAt p.streamBase off wd w mem' = readBitsAt p.streamBase off wd w mem

private abbrev PairOutsideTwo (w : ℕ) (p : PairPassEnv) (mem' mem : ℕ → ℕ) : Prop :=
  ∀ off wd, (off + wd ≤ p.dstBitOff ∨ p.dstBitOff + p.len * (p.keyBits + p.valBits) ≤ off) →
    (off + wd ≤ p.cntBitOff ∨ p.cntBitOff + 2 ^ p.radBits * p.cntBits ≤ off) →
    readBitsAt p.streamBase off wd w mem' = readBitsAt p.streamBase off wd w mem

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

private theorem PairPassValid.pair_slot_lt {w totalBits off i : ℕ} {p : PairPassEnv}
    {s : Memory.State} (hv : PairPassValid w totalBits p s)
    (hoff : off + p.len * p.pairW ≤ p.cntBitOff) (hi : i < p.len) :
    off + i * (p.keyBits + p.valBits) + p.keyBits + p.valBits < totalBits := by
  have h1 : 1 ≤ 2 ^ p.radBits * p.cntBits := Nat.mul_pos (Nat.two_pow_pos _) hv.cntBits_pos
  have hcnt := hv.cnt_le_totalBits
  dsimp only [PairPassEnv.pairW] at hoff
  stride_omega

private theorem PairPassValid.pair_step_bounds {w totalBits d : ℕ} {p : PairPassEnv}
    {s : Memory.State} (hv : PairPassValid w totalBits p s) (hd : d < 2 ^ p.radBits) :
    p.w = w ∧ 0 < w ∧ p.keyBits ≤ w ∧ p.valBits ≤ w ∧ p.cntBits ≤ w ∧
    p.cntBitOff + d * p.cntBits < totalBits ∧
    p.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
    Fits w totalBits ∧ Fits w (1 <<< p.radBits) ∧ 1 ≤ 1 <<< p.radBits := by
  obtain ⟨hew, hw, hcbw, hc_lt, hfr, _, _⟩ := hv.bucketCnt.step_bounds hd
  have h1 : 1 <<< p.radBits = 2 ^ p.radBits := Nat.one_shiftLeft _
  exact ⟨hew, hw, hv.keyBits_le, hv.valBits_le, hcbw, hc_lt, hfr, hv.fits_totalBits,
    h1.symm ▸ Nat.pow_lt_pow_right Nat.one_lt_two hv.radBits_lt,
    h1.symm ▸ Nat.one_le_two_pow⟩

private theorem pairDigit_eq_div_mod (k shift radBits : ℕ) :
    pairDigit k shift radBits = (k / 2 ^ shift) % 2 ^ radBits := by
  rw [pairDigit, Nat.one_shiftLeft, Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod]

private theorem pairDigit_lt {k shift radBits : ℕ} :
    pairDigit k shift radBits < 2 ^ radBits :=
  (pairDigit_eq_div_mod k shift radBits).trans_lt (Nat.mod_lt _ (Nat.two_pow_pos _))

private theorem PairPassValid.readPairAt_eq_of_disj {w totalBits : ℕ} {p : PairPassEnv}
    {s₀ s : Memory.State} (hv : PairPassValid w totalBits p s₀)
    (src : Fin p.len → ℕ × ℕ)
    (hsrc : ∀ i : Fin p.len,
      readPairAt p.streamBase p.srcBitOff p.keyBits p.valBits w s₀.mem i.val = src i)
    (hout : PairCntOutside w p s.mem s₀.mem) :
    ∀ i : Fin p.len,
      readPairAt p.streamBase p.srcBitOff p.keyBits p.valBits w s.mem i.val = src i := by
  have hsc : p.srcBitOff + p.len * (p.keyBits + p.valBits) ≤ p.cntBitOff := hv.src_le_cnt
  exact fun i => (readPairAt_congr fun _ _ _ _ => hout _ _ (Or.inl (by stride_omega))).trans
    (hsrc i)

private theorem PairPassValid.pair_inc_cnt_ft {w totalBits k : ℕ} {p : PairPassEnv}
    {s : Memory.State} (hv : PairPassValid w totalBits p s) (hwf : Memory.WellFormed w s)
    {kv : ℕ × ℕ} {bkt : Fin p.len → Fin (2 ^ p.radBits)}
    {base : Fin (2 ^ p.radBits) → ℕ} (hk : k < p.len)
    (hsrc_k : readPairAt p.streamBase p.srcBitOff p.keyBits p.valBits w s.mem k = kv)
    (hbkt : (bkt ⟨k, hk⟩).val = pairDigit kv.1 p.shift p.radBits)
    (hcnt : PairCntEq w p s.mem fun b => base b + bucketSeen bkt k b)
    (hlt : base (bkt ⟨k, hk⟩) + bucketSeen bkt k (bkt ⟨k, hk⟩) < p.len) :
    let d := (readBitsAt p.streamBase (p.srcBitOff + k * (p.keyBits + p.valBits)) p.keyBits w
      s.mem >>> p.shift) &&& ((1 <<< p.radBits) - 1)
    let c := base (bkt ⟨k, hk⟩) + bucketSeen bkt k (bkt ⟨k, hk⟩)
    p.w = w ∧ 0 < w ∧
    p.srcBitOff + k * (p.keyBits + p.valBits) + p.keyBits + p.valBits < totalBits ∧
    p.cntBitOff + d * p.cntBits < totalBits ∧
    p.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
    readBitsAt p.streamBase (p.cntBitOff + d * p.cntBits) p.cntBits w s.mem = c ∧
    Memory.FramedTriple w s
      (writeBitsAtGenProg (⟨p.streamBase, p.cntBitOff + d * p.cntBits, p.cntBits, p.w⟩, c + 1))
      4 (Set.Ico p.streamBase (p.streamBase + packedWords totalBits 1 w)) fun () t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      PairCntEq w p t.mem (fun b => base b + bucketSeen bkt (k + 1) b) ∧
      PairCntOutside w p t.mem s.mem := by
  intro d c
  have hd : d = (bkt ⟨k, hk⟩).val :=
    (congrArg (fun x => pairDigit x.1 p.shift p.radBits) hsrc_k).trans hbkt.symm
  rw [hd]
  obtain ⟨hew, hw, _, _, hcbw, hc_lt, hfr, _⟩ := hv.pair_step_bounds (bkt ⟨k, hk⟩).isLt
  refine ⟨hew, hw, hv.pair_slot_lt hv.src_le_cnt hk, hc_lt, hfr, hcnt (bkt ⟨k, hk⟩),
    (writeBitsAtGenProg_framedTriple hew hcbw hc_lt hwf hfr).mono le_rfl fun () t ht => ?_⟩
  subst ht
  dsimp only
  refine ⟨rfl, hwf.writeBitsAt hcbw _, fun b => ?_, fun off wd hob =>
    readBitsAt_writeBitsAt_of_disjoint hw (hob.elim (fun _ => Or.inr (by omega))
      fun _ => Or.inl (by stride_omega)) _ _⟩
  simp only [bucketSeen_succ bkt hk b]
  by_cases hcb : bkt ⟨k, hk⟩ = b
  · subst hcb
    rw [ite_eq_left rfl, ← Nat.add_assoc]
    exact readBitsAt_writeBitsAt_self _ _ _ _ _ (Nat.lt_of_le_of_lt hlt hv.len_lt)
  · have hne : b.val ≠ (bkt ⟨k, hk⟩).val := fun h => hcb (Fin.ext h.symm)
    rw [ite_eq_right hcb, Nat.add_zero, readBitsAt_writeBitsAt_of_disjoint hw
      ((lt_or_gt_of_ne hne).elim (fun _ => Or.inr (by stride_omega))
        fun _ => Or.inl (by stride_omega))]
    exact hcnt b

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
    have hs := hv.pair_slot_lt hv.src_le_cnt hi
    obtain ⟨rfl, hw, hkw, _, hcbw, hc_lt, hfr, hfit_tb, hfit_1, hpow⟩ :=
      hv.pair_step_bounds (pairDigit_lt (k := readBitsAt p.streamBase
        (p.srcBitOff + i * p.pairW) p.keyBits w s.mem) (shift := p.shift))
    have hc_w := hc.trans_le (Nat.pow_le_pow_right Nat.two_pos hcbw)
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, PairPassEnv.pairW, pairDigit] at *
    first
      | exact ⟨totalBits, rfl, hw, by assumption, by omega, hfr⟩
      | assumption
      | fits)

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

private theorem countPairLoop_spec {w totalBits : ℕ} {p : PairPassEnv} {s₀ : Memory.State}
    (hv : PairPassValid w totalBits p s₀) (hwf₀ : Memory.WellFormed w s₀)
    (bkt : Fin p.len → Fin (2 ^ p.radBits))
    (hbkt : ∀ i : Fin p.len,
      (bkt i).val = pairDigit
        (readPairAt p.streamBase p.srcBitOff p.keyBits p.valBits w s₀.mem i.val).1
        p.shift p.radBits)
    (hzero : ∀ b < 2 ^ p.radBits,
      readBitsAt p.streamBase (p.cntBitOff + b * p.cntBits) p.cntBits w s₀.mem = 0) :
    forRangeSafe countPairStepProg CountPairStepPre w p p.len s₀ ∧
    Memory.FramedTriple w s₀ (countPairLoopProg (p, p.len)) (8 * p.len)
      (Set.Ico p.streamBase (p.streamBase + packedWords totalBits 1 w)) fun () s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      PairCntEq w p s'.mem (bucketCount bkt) ∧ PairCntOutside w p s'.mem s₀.mem := by
  refine forRangeProg_framed (fun m s => s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
      PairCntEq w p s.mem (fun b => 0 + bucketSeen bkt m b) ∧ PairCntOutside w p s.mem s₀.mem)
    ⟨rfl, hwf₀, fun b => by simp only [bucketSeen_zero, hzero b.val b.isLt], fun _ _ _ => rfl⟩
    (fun k hk s ⟨hfr_s, hwf_s, hcnt_s, hout_s⟩ _ => by
      have hv_s := hv.of_frontier hfr_s.symm.le
      have hlt : 0 + bucketSeen bkt k (bkt ⟨k, hk⟩) < p.len := (Nat.zero_add _).trans_lt
        ((Nat.le_add_left _ _).trans_lt (bucketRankPerm bkt ⟨k, hk⟩).isLt)
      obtain ⟨rfl, hw, hs, hc_lt, hfr, hc_eq, hinc⟩ := hv_s.pair_inc_cnt_ft hwf_s hk
        (hv.readPairAt_eq_of_disj _ (fun _ => rfl) hout_s ⟨k, hk⟩) (hbkt ⟨k, hk⟩) hcnt_s hlt
      refine ⟨⟨totalBits, hv_s, hk, Nat.lt_of_le_of_lt (hc_eq.trans_lt hlt) hv.len_lt⟩, ?_⟩
      dsimp only [countPairStepProg, PairPassEnv.pairW]
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 6) hw _ _ _ (by omega) hfr ?_
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 4) hw _ _ _ hc_lt hfr ?_
      rw [hc_eq]
      exact hinc.mono le_rfl fun () _ ⟨hfr', hwf', hcnt', hout'⟩ =>
        ⟨hfr'.trans hfr_s, hwf', hcnt', fun o wd h => (hout' o wd h).trans (hout_s o wd h)⟩)
    fun _ ⟨hfr_s, hwf_s, hcnt_s, hout_s⟩ _ => ⟨hfr_s, hwf_s,
      fun b => by simp only [hcnt_s b, Nat.zero_add, bucketSeen_eq_bucketCount], hout_s⟩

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
    have hs := hv.pair_slot_lt hv.src_le_cnt hi
    have hdst := hv.pair_slot_lt hv.dst_le_cnt hpos
    obtain ⟨rfl, hw, hkw, hvw, hcbw, hc_lt, hfr, hfit_tb, hfit_1, hpow⟩ :=
      hv.pair_step_bounds (pairDigit_lt (k := readBitsAt p.streamBase
        (p.srcBitOff + i * p.pairW) p.keyBits w s.mem) (shift := p.shift))
    have hpos_w := (Nat.lt_of_le_of_lt hpos hv.len_lt).trans_le
      (Nat.pow_le_pow_right Nat.two_pos hcbw)
    repeat rw [clientState_writeBitsAtGenProg] at *
    repeat rw [clientState_readBitsAtGenProg] at *
    repeat rw [clientResult_readBitsAtGenProg] at *
    dsimp only [BitAccessPre, PairPassEnv.pairW, pairDigit] at *
    first
      | exact ⟨totalBits, rfl, hw, by assumption, by omega, hfr⟩
      | assumption
      | fits)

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

private theorem scatterPairLoop_spec {w totalBits : ℕ} {p : PairPassEnv} {s₀ : Memory.State}
    (hv : PairPassValid w totalBits p s₀) (hwf₀ : Memory.WellFormed w s₀)
    (src : Fin p.len → ℕ × ℕ)
    (hsrc_mem : ∀ i : Fin p.len,
      readPairAt p.streamBase p.srcBitOff p.keyBits p.valBits w s₀.mem i.val = src i)
    (bkt : Fin p.len → Fin (2 ^ p.radBits))
    (hbkt : ∀ i : Fin p.len, (bkt i).val = pairDigit (src i).1 p.shift p.radBits)
    (hpref₀ : PairCntEq w p s₀.mem (bucketPrefix bkt)) :
    forRangeSafe scatterPairStepProg ScatterPairStepPre w p p.len s₀ ∧
    Memory.FramedTriple w s₀ (scatterPairLoopProg (p, p.len)) (18 * p.len)
      (Set.Ico p.streamBase (p.streamBase + packedWords totalBits 1 w)) fun () s' =>
      s'.frontier = s₀.frontier ∧ Memory.WellFormed w s' ∧
      (∀ q : Fin p.len,
        readPairAt p.streamBase p.dstBitOff p.keyBits p.valBits w s'.mem q.val =
          src ((bucketRankPerm bkt).symm q)) ∧
      PairOutsideTwo w p s'.mem s₀.mem := by
  have ⟨_, _, _, _, _, _, hsd, hsc, hdc, _, _, _⟩ := hv
  dsimp only [PairPassEnv.pairW] at hsd hsc hdc
  refine forRangeProg_framed (fun m s => s.frontier = s₀.frontier ∧ Memory.WellFormed w s ∧
      (∀ j : Fin p.len, j.val < m → readPairAt p.streamBase p.dstBitOff p.keyBits p.valBits w s.mem
        (bucketRankPerm bkt j).val = src j) ∧
      PairCntEq w p s.mem (fun b => bucketPrefix bkt b + bucketSeen bkt m b) ∧
      PairOutsideTwo w p s.mem s₀.mem)
    ⟨rfl, hwf₀, fun _ h => absurd h (Nat.not_lt_zero _),
      fun b => by simp only [bucketSeen_zero, Nat.add_zero, hpref₀ b], fun _ _ _ _ => rfl⟩
    (fun k hk s ⟨hfr_s, hwf_s, hdst_s, hcnt_s, hout_s⟩ _ => by
      have hv_s := hv.of_frontier hfr_s.symm.le
      have hpos_lt : bucketPrefix bkt (bkt ⟨k, hk⟩) + bucketSeen bkt k (bkt ⟨k, hk⟩) < p.len :=
        (bucketRankPerm bkt ⟨k, hk⟩).isLt
      have hdst := hv_s.pair_slot_lt hv_s.dst_le_cnt hpos_lt
      have hsrc_k := (readPairAt_congr (mem' := s.mem) fun _ _ _ _ => hout_s _ _
        (hsd.elim (fun _ => Or.inl (by stride_omega)) fun _ => Or.inr (by omega))
        (Or.inl (by stride_omega))).trans (hsrc_mem ⟨k, hk⟩)
      obtain ⟨rfl, hw, hs, hc_lt, hfr, hc_eq, hinc⟩ :=
        hv_s.pair_inc_cnt_ft hwf_s hk hsrc_k (hbkt ⟨k, hk⟩) hcnt_s hpos_lt
      refine ⟨⟨totalBits, hv_s, hk, hc_eq.trans_lt hpos_lt⟩, ?_⟩
      dsimp only [scatterPairStepProg, PairPassEnv.pairW]
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 16) hw _ _ _ (by omega) hfr ?_
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 14) hw _ _ _ (by omega) hfr ?_
      refine readBitsAtGenProg_framedTriple_bind (c₂ := 12) hw _ _ _ hc_lt hfr ?_
      rw [hc_eq]
      refine hinc.call (c₂ := 8) subset_rfl fun () _ ⟨hfr₁, hwf₁, hcnt₁, hout₁⟩ _ => ?_
      refine (writePairAt_framedTriple hv.keyBits_le hv.valBits_le
        ((Nat.le_add_right _ _).trans_lt hdst) (readBitsAt_lt _ _ _ _ _) (readBitsAt_lt _ _ _ _ _)
        hwf₁ (hfr₁.symm ▸ hfr)).mono le_rfl fun () _ ⟨hfr₂, hwf₂, hself, hne, hout₂⟩ =>
        ⟨hfr₂.trans (hfr₁.trans hfr_s), hwf₂, fun j hj => ?_,
          fun c => (hout₂ _ _ (Or.inr (by stride_omega))).trans (hcnt₁ c),
          fun o wd hod hoc => (hout₂ o wd (hod.elim (fun _ => Or.inl (by omega)) fun _ =>
            Or.inr (by stride_omega))).trans ((hout₁ o wd hoc).trans (hout_s o wd hod hoc))⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact (hne _ (Fin.val_ne_of_ne ((bucketRankPerm bkt).injective.ne
          (Fin.ne_of_val_ne hlt.ne)))).trans ((readPairAt_congr fun _ _ _ _ =>
            hout₁ _ _ (Or.inl (by stride_omega))).trans (hdst_s j hlt))
      · exact hself.trans hsrc_k)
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
    dsimp only [PairPassEnv.toBucketCnt] at *
    rw [Nat.one_shiftLeft] at *
    first
      | exact Nat.pow_lt_pow_right Nat.one_lt_two hrb
      | assumption)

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
  rw [Nat.pow_add, Nat.mod_mul, Nat.mod_mul, ← hbkt (σ q₁), ← hbkt (σ q₂),
    Nat.mul_comm (2 ^ shift), Nat.mul_comm (2 ^ shift) (bkt (σ q₂)).val]
  rcases lt_or_eq_of_le (bucketRankPerm_bkt_mono bkt hle) with hlt | heq
  · have := Nat.mod_lt (key (σ q₁)) (Nat.two_pow_pos shift)
    stride_omega
  · have hb : bkt (σ q₁) = bkt (σ q₂) := Fin.ext heq
    have hle' : bucketPrefix bkt (bkt (σ q₁)) + bucketRank bkt (σ q₁) ≤
        bucketPrefix bkt (bkt (σ q₂)) + bucketRank bkt (σ q₂) := hle
    have hi : (σ q₁).val ≤ (σ q₂).val := Nat.le_of_not_lt fun hlt =>
      Nat.not_lt_of_le (Nat.le_of_add_le_add_left (hb ▸ hle')) (bucketRank_lt_of_lt bkt hlt hb.symm)
    exact heq ▸ Nat.add_le_add_right (hsorted (σ q₁) (σ q₂) hi) _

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
  outside_eq : PairOutsideTwo w p s'.mem s₀.mem

private theorem pairPass_spec {w totalBits : ℕ} {p : PairPassEnv} {s₀ : Memory.State}
    (hv : PairPassValid w totalBits p s₀) (hwf₀ : Memory.WellFormed w s₀)
    (src : Fin p.len → ℕ × ℕ)
    (hsrc_mem : ∀ i : Fin p.len,
      readPairAt p.streamBase p.srcBitOff p.keyBits p.valBits w s₀.mem i.val = src i)
    (hsrc_sorted : ∀ i₁ i₂ : Fin p.len, i₁.val ≤ i₂.val →
      (src i₁).1 % 2 ^ p.shift ≤ (src i₂).1 % 2 ^ p.shift) :
    PairPassPre w p s₀ ∧
    Memory.FramedTriple w s₀ (pairPassProg p) (10 * 2 ^ p.radBits + 26 * p.len)
      (Set.Ico p.streamBase (p.streamBase + packedWords totalBits 1 w)) fun () s' =>
      PairPassPost w p s₀ src s' := by
  let bkt : Fin p.len → Fin _ := fun i => ⟨pairDigit (src i).1 p.shift p.radBits, pairDigit_lt⟩
  obtain ⟨hz_pre, hz_ft⟩ := zeroBucketLoop_spec hv.bucketCnt hwf₀
  obtain ⟨_, s₁, -, hs₁, hz_eq, -, hfr₁, hwf₁, hz₁, hout₁⟩ := hz_ft.exists_eq
  have hv₁ := hv.of_frontier hfr₁.symm.le
  have hsrc₁ := hv.readPairAt_eq_of_disj src hsrc_mem hout₁
  obtain ⟨hc_pre, hc_ft⟩ := countPairLoop_spec hv₁ hwf₁ bkt (fun i => by rw [hsrc₁ i]) hz₁
  obtain ⟨⟨⟩, s₂, -, hs₂, hc_eq, -, hfr₂, hwf₂, hcnt₂, hout₂⟩ := hc_ft.exists_eq
  have hv₂ := hv₁.of_frontier hfr₂.symm.le
  obtain ⟨hp_pre, hp_ft⟩ := prefixSumLoop_spec hv₂.bucketCnt hwf₂ (bucketCount bkt) hcnt₂
    ((sum_bucketCount_eq bkt).trans_lt hv.len_lt)
  obtain ⟨_, s₃, -, hs₃, hp_eq, -, hfr₃, hwf₃, hpref₃, hout₃⟩ := hp_ft.exists_eq
  have hsrc₃ := hv₂.readPairAt_eq_of_disj src (hv₁.readPairAt_eq_of_disj src hsrc₁ hout₂) hout₃
  obtain ⟨hs_pre, hs_ft⟩ := scatterPairLoop_spec (hv₂.of_frontier hfr₃.symm.le) hwf₃ src hsrc₃
    bkt (fun _ => rfl) hpref₃
  obtain ⟨⟨⟩, s₄, -, -, hs_eq, -, hfr₄, hwf₄, hdst₄, hout₄⟩ := hs_ft.exists_eq
  clear hz_ft hc_ft hp_ft hs_ft
  refine ⟨⟨hv.radBits_lt, hz_pre, hs₁.symm ▸ hc_pre, hs₁.symm ▸ hs₂.symm ▸ hp_pre,
    hs₁.symm ▸ hs₂.symm ▸ hs₃.symm ▸ hs_pre⟩, ?_⟩
  rw [pairPassProg, Nat.one_shiftLeft]
  dsimp only [PairPassEnv.toBucketCnt] at hz_eq hp_eq
  framed_walk
  exact ⟨hfr₄.trans (hfr₃.trans (hfr₂.trans hfr₁)), hwf₄,
    ⟨(bucketRankPerm bkt).symm, hdst₄, bucketRankPerm_mono_mod hsrc_sorted bkt
      fun i => pairDigit_eq_div_mod (src i).1 p.shift p.radBits⟩,
    fun o wd hod hoc => (hout₄ o wd hod hoc).trans
      ((hout₃ o wd hoc).trans ((hout₂ o wd hoc).trans (hout₁ o wd hoc)))⟩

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
    obtain ⟨h2r, h3r, hp0, hp1, hp2, hp3⟩ := h
    dsimp only [PairRadixEnv.pass] at *
    assumption)

private theorem three_mul_lt_two_pow {r w : ℕ} (h : r < w) : 3 * r < 2 ^ w :=
  lt_of_lt_of_le (b := 2 ^ (r + 1)) (match r with
    | 0 | 1 | 2 => by decide
    | k + 3 => by
      have := Nat.two_mul_lt_two_pow (Nat.le_add_left 3 k)
      rw [Nat.pow_succ]
      omega) (Nat.pow_le_pow_right Nat.two_pos h)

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
  obtain ⟨⟨⟩, s₁, -, hs₁, heq0, -, hfr₁, hwf₁, ⟨σ₀, hm₁, hso₁⟩, ho₁⟩ := hft0.exists_eq
  have hv₁ := hv.of_frontier hfr₁.symm.le
  obtain ⟨hp1, hft1⟩ := pairPass_spec (hv₁.pass_valid e.radBits).2 hwf₁ (fun i => orig (σ₀ i)) hm₁
    fun q₁ q₂ h => by simpa only [PairRadixEnv.pass, Nat.zero_add] using hso₁ q₁ q₂ h
  obtain ⟨⟨⟩, s₂, -, hs₂, heq1, -, hfr₂, hwf₂, ⟨σ₁, hm₂, hso₂⟩, ho₂⟩ := hft1.exists_eq
  have hv₂ := hv₁.of_frontier hfr₂.symm.le
  obtain ⟨hp2, hft2⟩ := pairPass_spec (hv₂.pass_valid (2 * e.radBits)).1 hwf₂
    (fun i => orig (σ₀ (σ₁ i))) hm₂ fun q₁ q₂ h => by
      simpa only [PairRadixEnv.pass, Nat.two_mul] using hso₂ q₁ q₂ h
  obtain ⟨⟨⟩, s₃, -, hs₃, heq2, -, hfr₃, hwf₃, ⟨σ₂, hm₃, hso₃⟩, ho₃⟩ := hft2.exists_eq
  obtain ⟨hp3, hft3⟩ := pairPass_spec ((hv₂.of_frontier hfr₃.symm.le).pass_valid
    (3 * e.radBits)).2 hwf₃ (fun i => orig (σ₀ (σ₁ (σ₂ i)))) hm₃ fun q₁ q₂ h => by
      simpa only [PairRadixEnv.pass, show 2 * e.radBits + e.radBits = 3 * e.radBits by omega]
        using hso₃ q₁ q₂ h
  obtain ⟨⟨⟩, s₄, -, -, heq3, -, hfr₄, hwf₄, ⟨σ₃, hm₄, hso₄⟩, ho₄⟩ := hft3.exists_eq
  clear hft0 hft1 hft2 hft3
  have h3r : Fits w (3 * e.radBits) := three_mul_lt_two_pow (hv.pass_valid 0).1.radBits_lt
  refine ⟨⟨by fits, h3r, hp0, hs₁.symm ▸ hp1, hs₁.symm ▸ hs₂.symm ▸ hp2,
    hs₁.symm ▸ hs₂.symm ▸ hs₃.symm ▸ hp3⟩, ?_⟩
  unfold pairRadixSortProg
  dsimp only [PairOutsideTwo, PairRadixEnv.pass] at heq0 heq1 heq2 heq3 ho₁ ho₂ ho₃ ho₄
  framed_walk
  have hkb4 := hv.keyBits_le_four_rad
  have hlt4 (i : Fin e.len) : (orig i).1 < 2 ^ (3 * e.radBits + e.radBits) :=
    (horig i ▸ readBitsAt_lt _ _ _ _ _ : (orig i).1 < 2 ^ e.keyBits).trans_le
      (Nat.pow_le_pow_right Nat.two_pos (by omega))
  let τ : Equiv.Perm (Fin e.len) := ((σ₃.trans σ₂).trans σ₁).trans σ₀
  refine ⟨hfr₄.trans (hfr₃.trans (hfr₂.trans hfr₁)), hwf₄, ⟨τ, hm₄, fun q₁ q₂ h => ?_⟩,
    fun o wd h => (ho₄ o wd (by omega) (by omega)).trans ((ho₃ o wd (by omega) (by omega)).trans
      ((ho₂ o wd (by omega) (by omega)).trans (ho₁ o wd (by omega) (by omega))))⟩
  have hm : (orig (τ q₁)).1 % 2 ^ (3 * e.radBits + e.radBits) ≤
      (orig (τ q₂)).1 % 2 ^ (3 * e.radBits + e.radBits) := hso₄ q₁ q₂ h
  rwa [Nat.mod_eq_of_lt (hlt4 _), Nat.mod_eq_of_lt (hlt4 _)] at hm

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
