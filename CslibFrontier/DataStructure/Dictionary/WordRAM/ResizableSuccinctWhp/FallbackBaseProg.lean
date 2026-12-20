/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.SuccinctWhpProb
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeMetaProg
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.SmallEpochProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Deterministic `1 · OPT` Fallback Pool State, Layout, and Linear Scan (`FallbackBaseProg`)

This module is an intermediate certified-execution building block toward the `#3167` and `#5356`
resizable succinct dictionary realizations ([BenderFarachColtonKuszmaulKuszmaul2024]), providing
the foundational state model, Word-RAM layout coupling, owner lookup, and linear scan for the
deterministic `1 · OPT` fallback pool (`fallbackMode = 1`). Full fallback maintenance, in-place
transition from `BlockPoolState`, and dictionary operations consume these primitives under `#3167`
and `#5356`.

1. **Pure `FallbackState` model and pigeonhole `K`-block promotion (`FallbackState`):**
   Models an `nSide`-slot prefix partitioned into `fullBlocks` single-bucket `K`-item blocks
   (`ownerBlk`) and `tailLen ≤ maxT` individual tail slots (`ownerTail`), together with
   `FallbackState.appendTail` and the pigeonhole promotion lemma
   `FallbackState.exists_heavy_tail_bkt`.
2. **In-place `BlockPoolSysLayout` coupling (`extractFallback`, `FallbackLayout`):**
   Couples `FallbackState` to the packed metadata regions of `BlockPoolLayout` (`hdrBase` for
   `nSide`, `hdrBase + 1` for `fullBlocks`, `blkReg` lane `1` for `ownerBlk`, `tailOwnerReg` even
   lanes for `ownerTail`), pairs `BlockPoolSysLayout` with the 2-word epoch header `[metaBase,
   metaBase + 2)` and bucket double-tabulation seed region `bktHashReg`, and exposes
   `FallbackLayout.StateInv`, `FallbackLayout.feistelLayout`, and frame congruence.
3. **Read-only Word-RAM lookup and linear scan (`fbOwnerOfProg`, `fbScanProg`):**
   Certifies `¬ReadsWidth` `RealizesBounded .exact` and read-only `Memory.FramedTriple` specs for
   `O(1)` owner lookup (`fbOwnerOfProg`) and `[0, nSide)` bucket/quotient linear scan (`fbScanProg`,
   `cost ≤ 22 * nSide + 1`) returning a 3-word `FallbackScanResult` (`found`, `pos`, `val`) and
   connecting to `PoolItemsRefines` via `fbScanProg_spec`, alongside the shared 2-word
   `EpochQueryResult` wire record used by large-epoch and fallback query programs.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackState`,
  `FallbackState.tailLen`, `FallbackState.owner`, `FallbackState.ValidWith`, `FallbackState.Valid`,
  `FallbackState.appendTail`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.extractFallback`, `FallbackLayout`,
  `encFallbackLayout`, `FallbackLayout.N`, `FallbackLayout.hdrReg`, `FallbackLayout.bktHashReg`,
  `FallbackLayout.OwnsAddr`, `FallbackLayout.inFrontier`, `FallbackLayout.Valid`,
  `FallbackLayout.feistelLayout`, `FallbackLayout.StateInv`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fbOwnerOfProg`, `FbOwnerOfPre`,
  `EpochQueryResult`, `encEpochQueryResult`, `FallbackScanResult`, `encFallbackScanResult`,
  `fbScanProg`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackState.exists_heavy_tail_bkt`:
  pigeonhole witness of a bucket with `≥ K` occurrences whenever `M * K ≤ tailLen`.
* `FallbackState.Valid.appendTail`, `FallbackState.owner_appendTail_self`,
  `FallbackState.owner_appendTail_lt`: pure tail-append preservation lemmas.
* `extractFallback_congr`, `extractFallback_writeNSide`, `extractFallback_writeFullBlocks`,
  `extractFallback_writeOwnerBlk`, `extractFallback_writeOwnerTail`, `extractFallback_appendTail`,
  `tail_two_mul_lt`: extraction congruence, update equations, and tail bounds.
* `FallbackLayout.inFrontier.mem_owned_lt`, `FallbackLayout.Valid.not_owns_seeds`,
  `FallbackLayout.StateInv.mono_slack`, `FallbackLayout.congr_of_outside`: layout frontier and
  outside-footprint congruence lemmas.
* `clientState_fbOwnerOfProg`, `fbOwnerOfProg_framedTriple`, `realizesBounded_fbOwnerOf`,
  `clientState_fbScanProg`, `fbScanProg_framedTriple`, `realizesBounded_fbScan`, `fbScanProg_spec`:
  certified read-only state preservation, `Memory.FramedTriple`, and `RealizesBounded .exact`
  specifications for fallback owner lookup and `FallbackScanResult` linear scan.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

open scoped BigOperators

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.HashFamily.WordRAM
open Finset

/-! ## Section 1: Pure `FallbackState` Model and Pigeonhole `K`-Block Promotion -/

/-- Pure state of the deterministic `1 · OPT` fallback pool (`fallbackMode = 1`) for a large epoch:
`[0, fullBlocks * K)` is partitioned into `fullBlocks` single-bucket `K`-item blocks (`ownerBlk`),
while `[fullBlocks * K, nSide)` holds `tailLen ≤ 6 * M * K` individual tail items (`ownerTail`). -/
structure FallbackState where
  /-- Number of buckets `M = numBucketsWhp N`. -/
  M : ℕ
  /-- Slab size `K = slabSize N`. -/
  K : ℕ
  /-- Total live slots `nSide ≤ N`. -/
  nSide : ℕ
  /-- Number of full single-bucket `K`-item blocks at `[0, fullBlocks * K)`. -/
  fullBlocks : ℕ
  /-- Bucket owner `< M` of each full block `blk < fullBlocks`. -/
  ownerBlk : ℕ → ℕ
  /-- Bucket owner `< M` of each tail offset `t < nSide - fullBlocks * K`. -/
  ownerTail : ℕ → ℕ

namespace FallbackState

/-- Number of tail items `nSide - fullBlocks * K`. -/
@[expose] def tailLen (fb : FallbackState) : ℕ :=
  fb.nSide - fb.fullBlocks * fb.K

/-- Bucket owner `< M` of virtual slot `p < nSide`. -/
@[expose] def owner (fb : FallbackState) (p : ℕ) : ℕ :=
  if p < fb.fullBlocks * fb.K then
    fb.ownerBlk (p / fb.K)
  else
    fb.ownerTail (p - fb.fullBlocks * fb.K)

/-- Structural validity invariant of `FallbackState` with configurable tail bound `maxT`. -/
structure ValidWith (fb : FallbackState) (maxT : ℕ) : Prop where
  /-- Full blocks do not exceed `nSide`. -/
  blocks_le : fb.fullBlocks * fb.K ≤ fb.nSide
  /-- Remaining tail slots stay within `maxT`. -/
  tail_le : fb.tailLen ≤ maxT
  /-- Each full block has a valid bucket owner `< M`. -/
  blk_lt : ∀ blk < fb.fullBlocks, fb.ownerBlk blk < fb.M
  /-- Each tail item has a valid bucket owner `< M`. -/
  tail_lt : ∀ t < fb.tailLen, fb.ownerTail t < fb.M

/-- Resting `FallbackState` validity (`tailLen ≤ 6 * M * K`). -/
abbrev Valid (fb : FallbackState) : Prop :=
  fb.ValidWith (6 * fb.M * fb.K)

/-- Pigeonhole principle for tail promotion: whenever `M * K ≤ tailLen` and every
`ownerTail t < M` (`t < tailLen`), some bucket `b < M` occurs at least `K` times in
`[0, tailLen)`. -/
theorem exists_heavy_tail_bkt {M K tailLen : ℕ} {ownerTail : ℕ → ℕ}
    (hM : 1 ≤ M) (hlen : M * K ≤ tailLen)
    (hown : ∀ t < tailLen, ownerTail t < M) :
    ∃ b < M, K ≤ ((Finset.range tailLen).filter (fun t => ownerTail t = b)).card := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · exact ⟨0, hM, Nat.zero_le _⟩
  by_contra hall
  push Not at hall
  have hsum : tailLen ≤ M * (K - 1) := by
    simpa only [card_range, sum_const, smul_eq_mul] using
      (card_eq_sum_card_fiberwise (f := ownerTail) (s := Finset.range tailLen)
        (t := Finset.range M) fun t ht => mem_range.mpr (hown t (mem_range.mp ht))).trans_le
        (Finset.sum_le_sum fun b hb => Nat.le_sub_one_of_lt (hall b (mem_range.mp hb)))
  have hlt_mk : M * (K - 1) < M * K := Nat.mul_lt_mul_of_pos_left (by omega) hM
  omega

/-- Append a slot owned by bucket `bkt` at the end of the tail segment (`nSide ↦ nSide + 1`,
`ownerTail[tailLen] ↦ bkt`). -/
@[expose] def appendTail (fb : FallbackState) (bkt : ℕ) : FallbackState :=
  ⟨fb.M, fb.K, fb.nSide + 1, fb.fullBlocks, fb.ownerBlk,
    Function.update fb.ownerTail fb.tailLen bkt⟩

/-- Appending one tail item preserves `FallbackState.Valid` whenever
`fb.tailLen + 1 ≤ 6 * fb.M * fb.K` and `bkt < fb.M`. -/
theorem Valid.appendTail {fb : FallbackState} {bkt : ℕ} (h : fb.Valid)
    (htl : fb.tailLen + 1 ≤ 6 * fb.M * fb.K) (hbkt : bkt < fb.M) :
    (fb.appendTail bkt).Valid where
  blocks_le := Nat.le_add_right_of_le h.blocks_le
  tail_le := (show (fb.appendTail bkt).tailLen = fb.tailLen + 1 from
    Nat.sub_add_comm h.blocks_le).trans_le htl
  blk_lt := h.blk_lt
  tail_lt t ht := by
    rw [show (fb.appendTail bkt).tailLen = fb.tailLen + 1 from
      Nat.sub_add_comm h.blocks_le] at ht
    dsimp only [FallbackState.appendTail]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
    · rw [Function.update_of_ne ht'.ne]
      exact h.tail_lt t ht'
    · rw [Function.update_self]
      exact hbkt

/-- Appending a tail item assigns bucket `bkt` to the newly added slot `fb.nSide`. -/
theorem owner_appendTail_self {fb : FallbackState} (hbl : fb.fullBlocks * fb.K ≤ fb.nSide)
    (bkt : ℕ) : (fb.appendTail bkt).owner fb.nSide = bkt := by
  simp only [owner, FallbackState.appendTail, ite_eq_right (not_lt.mpr hbl), tailLen,
    Function.update_self]

/-- Appending a tail item preserves owners of all earlier slots `p < fb.nSide`. -/
theorem owner_appendTail_lt {fb : FallbackState} {p bkt : ℕ} (hp : p < fb.nSide) :
    (fb.appendTail bkt).owner p = fb.owner p := by
  by_cases hplo : p < fb.fullBlocks * fb.K
  · simp only [owner, FallbackState.appendTail, hplo, ↓reduceIte]
  · simp only [owner, FallbackState.appendTail, tailLen, hplo, ↓reduceIte]
    exact Function.update_of_ne (by omega) _ _

end FallbackState

/-! ## Section 2: `BlockPoolLayout` Memory Extraction and Field-Update Equations -/

/-- Extract pure `FallbackState` from `mp : BlockPoolLayout` (`nSide` at `hdrBase`,
`fullBlocks` at `hdrBase + 1`, `ownerBlk` in `blkReg` lane `1`, `ownerTail` in `tailOwnerReg`
even lanes). -/
@[expose] def extractFallback (mp : BlockPoolLayout) (mem : ℕ → ℕ) : FallbackState where
  M := mp.M
  K := mp.K
  nSide := mem mp.hdrBase
  fullBlocks := mem (mp.hdrBase + 1)
  ownerBlk := fun blk =>
    if blk < mp.maxBlks then mp.rdBlkMeta1 mem blk else 0
  ownerTail := fun t =>
    if t < 8 * mp.M * mp.K then mp.rdTailOwnerBkt mem t else 0

private theorem readPacked_ite_congr {base k w M N : ℕ} {f : ℕ → ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (hw : 0 < w) (hbound : ∀ x < N, f x < M)
    (heq : ∀ a ∈ Set.Ico base (base + packedWords M k w), mem₁ a = mem₂ a) :
    (fun x => if x < N then readPacked base k w mem₁ (f x) else 0) =
      (fun x => if x < N then readPacked base k w mem₂ (f x) else 0) := by
  funext x
  split_ifs with hx
  · exact readPacked_congr hw heq (hbound x hx)
  · rfl

private theorem readPacked_ite_write {base k w N idx val : ℕ} {f : ℕ → ℕ} {mem : ℕ → ℕ}
    (hw : 0 < w) (hinj : Function.Injective f) (hidx : idx < N) (hval : val < 2 ^ k) :
    (fun x => if x < N then readPacked base k w
        (writePacked base k w mem (f idx) val) (f x) else 0) =
      Function.update (fun x => if x < N then readPacked base k w mem (f x) else 0) idx val := by
  funext x
  by_cases hx : x = idx
  · subst hx
    rw [ite_eq_left hidx, Function.update_self, readPacked_writePacked_self _ _ _ _ _ hval]
  · rw [Function.update_of_ne hx]
    split_ifs
    · exact readPacked_writePacked_of_ne hw mem (hinj.ne hx) val
    · rfl

/-- Double a tail-slot bound `t < 8 * mp.M * mp.K` into the packed lane bound
`2 * t < 16 * mp.M * mp.K`. -/
theorem tail_two_mul_lt {mp : BlockPoolLayout} {t : ℕ} (ht : t < 8 * mp.M * mp.K) :
    2 * t < 16 * mp.M * mp.K :=
  ((Nat.mul_lt_mul_left (by decide : 0 < 2)).mpr ht).trans_eq
    (by rw [← Nat.mul_assoc, ← Nat.mul_assoc])

/-- `extractFallback` depends only on `mp.footprint`. -/
theorem extractFallback_congr {mp : BlockPoolLayout} {mem₁ mem₂ : ℕ → ℕ} (hw : 0 < mp.w)
    (heq : ∀ a ∈ mp.footprint, mem₁ a = mem₂ a) :
    extractFallback mp mem₁ = extractFallback mp mem₂ := by
  obtain ⟨hhdr, _, _, _, hblk, htail⟩ := mp.reg_sub_fp
  unfold extractFallback BlockPoolLayout.rdBlkMeta1 BlockPoolLayout.rdTailOwnerBkt
  rw [heq _ (hhdr ⟨le_rfl, by omega⟩), heq _ (hhdr ⟨by omega, by omega⟩),
    readPacked_ite_congr hw (fun _ h => by omega) (fun a ha => heq a (hblk ha)),
    readPacked_ite_congr hw (fun _ => tail_two_mul_lt) (fun a ha => heq a (htail ha))]

private theorem extractFallback_writeHdr {mp : BlockPoolLayout} {w j val : ℕ} {mem : ℕ → ℕ}
    (hval : mp.Valid w) (hj : j < 8) :
    extractFallback mp (Function.update mem (mp.hdrBase + j) val) =
      { extractFallback mp mem with
        nSide := if j = 0 then val else (extractFallback mp mem).nSide,
        fullBlocks := if j = 1 then val else (extractFallback mp mem).fullBlocks } := by
  obtain ⟨⟨_, _, _, hhb, hht⟩, _⟩ := hval.disj_pairs
  have hmem : mp.hdrBase + j ∈ mp.hdrReg := ⟨Nat.le_add_right _ _, by omega⟩
  have hne : ∀ R, Disjoint mp.hdrReg R → ∀ a ∈ R,
      Function.update mem (mp.hdrBase + j) val a = mem a := fun R hd a ha =>
    Function.update_of_ne (fun h : a = mp.hdrBase + j => Set.disjoint_right.mp hd ha (h ▸ hmem)) ..
  dsimp only [extractFallback, BlockPoolLayout.rdBlkMeta1, BlockPoolLayout.rdTailOwnerBkt]
  rw [readPacked_ite_congr hval.w_pos (fun _ h => by omega) (hne _ hhb),
    readPacked_ite_congr hval.w_pos (fun _ => tail_two_mul_lt) (hne _ hht)]
  congr 1 <;> split_ifs <;> simp only [Function.update_apply] <;> split_ifs <;> omega

/-- Writing `nSide` at `mp.hdrBase` updates only `(extractFallback mp mem).nSide`. -/
theorem extractFallback_writeNSide {mp : BlockPoolLayout} {w val : ℕ} {mem : ℕ → ℕ}
    (hval : mp.Valid w) :
    extractFallback mp (Function.update mem mp.hdrBase val) =
      { extractFallback mp mem with nSide := val } := by
  simpa only [Nat.add_zero, ↓reduceIte, Nat.zero_ne_one] using
    extractFallback_writeHdr (j := 0) (val := val) (mem := mem) hval (by decide)

/-- Writing `fullBlocks` at `mp.hdrBase + 1` updates only `(extractFallback mp mem).fullBlocks`. -/
theorem extractFallback_writeFullBlocks {mp : BlockPoolLayout} {w val : ℕ} {mem : ℕ → ℕ}
    (hval : mp.Valid w) :
    extractFallback mp (Function.update mem (mp.hdrBase + 1) val) =
      { extractFallback mp mem with fullBlocks := val } :=
  extractFallback_writeHdr (j := 1) (val := val) (mem := mem) hval (by decide)

/-- Writing packed block-owner lane `4 * blk + 1` in `blkReg` updates only
`(extractFallback mp mem).ownerBlk blk`. -/
theorem extractFallback_writeOwnerBlk {mp : BlockPoolLayout} {w blk val : ℕ} {mem : ℕ → ℕ}
    (hval : mp.Valid w) (hblk : blk < mp.maxBlks) (hval_lt : val < 2 ^ mp.ptrBits) :
    extractFallback mp (writePacked mp.blkBase mp.ptrBits mp.w mem (4 * blk + 1) val) =
      { extractFallback mp mem with
        ownerBlk := Function.update (extractFallback mp mem).ownerBlk blk val } := by
  obtain ⟨⟨_, _, _, hhb, _⟩, _, _, _, hbt⟩ := hval.disj_pairs
  have hwb : ∀ a, a ∉ mp.blkReg →
      writePacked mp.blkBase mp.ptrBits mp.w mem (4 * blk + 1) val a = mem a := fun a ha =>
    writePacked_outside hval.w_pos mem (N := 4 * mp.maxBlks) (by omega) val ha
  dsimp only [extractFallback, BlockPoolLayout.rdBlkMeta1, BlockPoolLayout.rdTailOwnerBkt]
  rw [hwb _ (Set.disjoint_left.mp hhb ⟨le_rfl, by omega⟩),
    hwb _ (Set.disjoint_left.mp hhb ⟨by omega, by omega⟩),
    readPacked_ite_write (f := fun x => 4 * x + 1) hval.w_pos
      (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)) hblk hval_lt,
    readPacked_ite_congr hval.w_pos (fun _ => tail_two_mul_lt)
      (fun a ha => hwb a (Set.disjoint_right.mp hbt ha))]

/-- Writing packed tail-owner lane `2 * t` in `tailOwnerReg` updates only
`(extractFallback mp mem).ownerTail t`. -/
theorem extractFallback_writeOwnerTail {mp : BlockPoolLayout} {w t val : ℕ} {mem : ℕ → ℕ}
    (hval : mp.Valid w) (ht : t < 8 * mp.M * mp.K) (hval_lt : val < 2 ^ mp.ptrBits) :
    extractFallback mp (writePacked mp.tailOwnerBase mp.ptrBits mp.w mem (2 * t) val) =
      { extractFallback mp mem with
        ownerTail := Function.update (extractFallback mp mem).ownerTail t val } := by
  obtain ⟨⟨_, _, _, _, hht⟩, _, _, _, hbt⟩ := hval.disj_pairs
  have hwt : ∀ a, a ∉ mp.tailOwnerReg →
      writePacked mp.tailOwnerBase mp.ptrBits mp.w mem (2 * t) val a = mem a := fun a ha =>
    writePacked_outside hval.w_pos mem (N := 16 * mp.M * mp.K) (tail_two_mul_lt ht) val ha
  dsimp only [extractFallback, BlockPoolLayout.rdBlkMeta1, BlockPoolLayout.rdTailOwnerBkt]
  rw [hwt _ (Set.disjoint_left.mp hht ⟨le_rfl, by omega⟩),
    hwt _ (Set.disjoint_left.mp hht ⟨by omega, by omega⟩),
    readPacked_ite_congr hval.w_pos (fun _ h => by omega)
      (fun a ha => hwt a (Set.disjoint_left.mp hbt ha)),
    readPacked_ite_write (f := fun x => 2 * x) hval.w_pos
      (fun _ _ h => Nat.eq_of_mul_eq_mul_left (by decide) h) ht hval_lt]

/-- Writing packed tail-owner lane `2 * (extractFallback mp mem).tailLen` with `bkt` followed by
incrementing `nSide` at `mp.hdrBase` yields `(extractFallback mp mem).appendTail bkt`. -/
theorem extractFallback_appendTail {mp : BlockPoolLayout} {w bkt : ℕ} {mem : ℕ → ℕ}
    (hval : mp.Valid w) (ht : (extractFallback mp mem).tailLen < 8 * mp.M * mp.K)
    (hbkt : bkt < mp.M) :
    extractFallback mp
      (Function.update (writePacked mp.tailOwnerBase mp.ptrBits mp.w mem
        (2 * (extractFallback mp mem).tailLen) bkt)
        mp.hdrBase ((extractFallback mp mem).nSide + 1)) =
      (extractFallback mp mem).appendTail bkt := by
  rw [extractFallback_writeNSide hval,
    extractFallback_writeOwnerTail hval ht (hbkt.trans_le (ptr_bounds hval).2.1)]
  rfl

/-! ## Section 3: `FallbackLayout`, `Valid`, `StateInv`, and Frame Congruence -/

/-- Named memory layout descriptor for the deterministic `1 · OPT` `FallbackPool`
(`fallbackMode = 1`) of a large epoch `(c, U, V, N)` built atop `BlockPoolSysLayout`
(`metaBase + 0` holds `N`, `metaBase + 1` holds `fallbackMode`, `bktHashBase` holds the bucket
double-tabulation seed). -/
structure FallbackLayout where
  /-- Failure probability exponent `c`. -/
  c : ℕ
  /-- Key universe `U`. -/
  U : ℕ
  /-- Value universe `V`. -/
  V : ℕ
  /-- Base word address of the 2-word epoch header (`+0` capacity `N`, `+1` `fallbackMode`). -/
  metaBase : ℕ
  /-- Base word address of the bucket double-tabulation seed table. -/
  bktHashBase : ℕ
  /-- Underlying `BlockPoolSysLayout` (`27` words). -/
  sysL : BlockPoolSysLayout
  deriving DecidableEq

/-- Faithful 32-word register encoding of `FallbackLayout`. -/
word_enc_structure encFallbackLayout : FallbackLayout where
  c : wordWords, U : wordWords, V : wordWords, metaBase : wordWords,
  bktHashBase : wordWords, sysL : encBlockPoolSysLayout

instance : WordEncoding FallbackLayout := ⟨32, encFallbackLayout⟩

namespace FallbackLayout

/-- Epoch capacity `N = sysL.io.pgL.nCap`. -/
abbrev N (fl : FallbackLayout) : ℕ :=
  fl.sysL.io.pgL.nCap

/-- Two-word epoch header interval `[metaBase, metaBase + 2)`. -/
@[expose] def hdrReg (fl : FallbackLayout) : Set ℕ :=
  Set.Ico fl.metaBase (fl.metaBase + 2)

/-- Bucket double-tabulation seed interval `[bktHashBase, bktHashBase + space ...)`. -/
@[expose] def bktHashReg (fl : FallbackLayout) : Set ℕ :=
  Set.Ico fl.bktHashBase
    (fl.bktHashBase + BitPackedDoubleTabulation.space fl.sysL.mp.w
      (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N))

/-- Word-address footprint modified by `FallbackPool` operations (`metaBase + 1` and
`sysL.OwnsAddr`, leaving `metaBase` and `bktHashReg` immutable). -/
@[expose] def OwnsAddr (fl : FallbackLayout) : Set ℕ :=
  {fl.metaBase + 1} ∪ fl.sysL.OwnsAddr

/-- Frontier upper-bound predicate covering `hdrReg`, `bktHashReg`, and `sysL`. -/
@[expose] def inFrontier (fl : FallbackLayout) (fr : ℕ) : Prop :=
  fl.metaBase + 2 ≤ fr ∧
  fl.bktHashBase + BitPackedDoubleTabulation.space fl.sysL.mp.w
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) ≤ fr ∧
  fl.sysL.inFrontier fr

/-- Every word address in `fl.OwnsAddr` lies strictly below `fr` under `fl.inFrontier fr`. -/
theorem inFrontier.mem_owned_lt {fl : FallbackLayout} {fr a : ℕ}
    (hfr : fl.inFrontier fr) (ha : a ∈ fl.OwnsAddr) : a < fr :=
  ha.elim (fun h => h ▸ Nat.lt_of_succ_le hfr.1) hfr.2.2.mem_owned_lt

/-- Static parameter, capacity, and disjointness validity for `FallbackLayout` at word width `w`. -/
structure Valid (fl : FallbackLayout) (w : ℕ) : Prop where
  /-- Underlying `BlockPoolSysLayout` is valid at word width `w`. -/
  sys_valid : fl.sysL.Valid w
  /-- Capacity `N` meets the WHP cutoff. -/
  thresh_le : whpThreshold fl.c ≤ fl.N
  /-- Capacity `N` fits within key universe `U`. -/
  N_le_U : fl.N ≤ fl.U
  /-- Bucket count matches `numBucketsWhp N`. -/
  M_eq : fl.sysL.mp.M = numBucketsWhp fl.N
  /-- Slab size matches `slabSize N`. -/
  K_eq : fl.sysL.mp.K = slabSize fl.N
  /-- Block table covers all full blocks up to capacity `N`. -/
  N_lt_maxBlks_K : fl.N < fl.sysL.mp.maxBlks * fl.sysL.mp.K
  /-- Key universe `U` fits in `w` bits. -/
  fits_U : Fits w fl.U
  /-- Value universe `V ≤ 2 ^ w`. -/
  V_le_pow : fl.V ≤ 2 ^ w
  /-- Stored quotient bits accommodate `quotBitsWhp U N`. -/
  qBits_le : quotBitsWhp fl.U fl.N ≤ fl.sysL.io.pgL.qBits
  /-- Stored value bits match `valBits V`. -/
  vBits_eq : fl.sysL.io.pgL.vBits = valBits fl.V
  /-- Epoch header `[metaBase, metaBase + 2)` is disjoint from `sysL.OwnsAddr`. -/
  disjoint_hdr_sys : Disjoint fl.hdrReg fl.sysL.OwnsAddr
  /-- Bucket hash seed region is disjoint from `sysL.OwnsAddr`. -/
  disjoint_hash_sys : Disjoint fl.bktHashReg fl.sysL.OwnsAddr
  /-- Epoch header `[metaBase, metaBase + 2)` is disjoint from `bktHashReg`. -/
  disjoint_hdr_hash : Disjoint fl.hdrReg fl.bktHashReg

/-- No mutable `FallbackPool` address lies in `fl.bktHashReg`. -/
theorem Valid.not_owns_seeds {fl : FallbackLayout} {w a : ℕ}
    (hv : fl.Valid w) (ha : a ∈ fl.bktHashReg) : a ∉ fl.OwnsAddr := by
  rintro (rfl | hs)
  · exact Set.disjoint_left.mp hv.disjoint_hdr_hash ⟨by omega, by omega⟩ ha
  · exact Set.disjoint_left.mp hv.disjoint_hash_sys ha hs

/-- Construct the 9-word `FeistelHashLayout` for `fl.bktHashBase`. -/
@[expose] def feistelLayout (fl : FallbackLayout) : FeistelHashLayout where
  hashBase := fl.bktHashBase
  offBot := BitPackedDoubleTabulation.offBot fl.sysL.mp.w
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N)
  w := fl.sysL.mp.w
  w₀ := w0Whp fl.U
  rBits := rRedWhp fl.c fl.N
  cTab := cTabWhp fl.c
  dTab := dTabWhp fl.c
  bChar := bCharWhp fl.N
  bBits := bWhp fl.N

/-- Dynamic state invariant of `FallbackPool` (`fallbackMode = 1`). -/
structure StateInv (fl : FallbackLayout) (slack : ℕ)
    (θ_bkt : BktSeed fl.c fl.U fl.N) (mem : ℕ → ℕ)
    (s_abs : Fin fl.U → Option (Fin fl.V)) : Prop where
  /-- Epoch header `+0` stores capacity `N`. -/
  hdr_N : mem fl.metaBase = fl.N
  /-- Epoch header `+1` stores `fallbackMode = 1`. -/
  mode_eq : mem (fl.metaBase + 1) = 1
  /-- Bucket hash seed representation in `fl.bktHashReg`. -/
  seed_bkt : BitPackedDoubleTabulation.SeedRep fl.bktHashBase fl.sysL.mp.w (w0Whp fl.U)
    (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) θ_bkt mem
  /-- Extracted `FallbackState` satisfies resting validity (`tailLen ≤ 6 * M * K`). -/
  fb_valid : (extractFallback fl.sysL.mp mem).Valid
  /-- Total live slots stay within `N`. -/
  nSide_le : (extractFallback fl.sysL.mp mem).nSide ≤ fl.N
  /-- Backing pair-array `SlotIoLayout` holds `[0, nSide)` with page drift `slack`. -/
  io_inv : fl.sysL.io.StateInvWithSlack mem (extractFallback fl.sysL.mp mem).nSide slack
  /-- Abstract dictionary refinement via `PoolItemsRefines`. -/
  refines : PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
    (extractFallback fl.sysL.mp mem).nSide (extractFallback fl.sysL.mp mem).owner
    (slotIoPairAt fl.sysL.io mem) s_abs

/-- Enlarging the `PageUnpermState` drift slack preserves `FallbackLayout.StateInv`. -/
theorem StateInv.mono_slack {fl : FallbackLayout} {s₁ s₂ : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {mem : ℕ → ℕ} {s_abs : Fin fl.U → Option (Fin fl.V)}
    (h : fl.StateInv s₁ θ_bkt mem s_abs) (hle : s₁ ≤ s₂) (hs₂ : s₂ ≤ 24) :
    fl.StateInv s₂ θ_bkt mem s_abs :=
  { h with io_inv := h.io_inv.mono hle hs₂ }

/-- Memories agreeing on `metaBase`, `bktHashReg`, and `fl.OwnsAddr` preserve `StateInv`. -/
theorem congr_of_outside {fl : FallbackLayout} {w slack : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {mem₁ mem₂ : ℕ → ℕ}
    {s_abs : Fin fl.U → Option (Fin fl.V)}
    (hv : fl.Valid w) (hinv : fl.StateInv slack θ_bkt mem₁ s_abs)
    (hN_eq : mem₂ fl.metaBase = mem₁ fl.metaBase)
    (hseed : ∀ a ∈ fl.bktHashReg, mem₂ a = mem₁ a)
    (hout : ∀ a ∈ fl.OwnsAddr, mem₂ a = mem₁ a) :
    fl.StateInv slack θ_bkt mem₂ s_abs := by
  have hw := hv.sys_valid.mp_valid.w_pos
  have hwIo : 0 < fl.sysL.io.pgL.w := hv.sys_valid.io_valid.hwEq ▸ hv.sys_valid.io_valid.hw
  have hex := extractFallback_congr hw (mem₁ := mem₂) (mem₂ := mem₁)
    fun a ha => hout a (Or.inr (Or.inl ha))
  obtain ⟨hio₂, harr₂⟩ := fl.sysL.io.congr_of_outside hwIo hinv.io_inv
    fun a ha => hout a (Or.inr (Or.inr ha))
  exact ⟨hN_eq.trans hinv.hdr_N, (hout _ (Or.inl rfl)).trans hinv.mode_eq,
    hinv.seed_bkt.congr_on hw fun a h1 h2 => hseed a ⟨h1, h2⟩,
    hex ▸ hinv.fb_valid, hex ▸ hinv.nSide_le, hex ▸ hio₂,
    hex ▸ hinv.refines.congr (fun _ _ => rfl) harr₂⟩

end FallbackLayout

/-! ## Section 4: Read-Only Owner Lookup (`fbOwnerOfProg`) and Linear Scan (`fbScanProg`) -/

/-- Read `(extractFallback mp mem).owner p` in `O(1)` time (`¬ReadsWidth`, cost `≤ 3`). -/
def fbOwnerOfProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (mp, p) => do
    let fb ← Memory.read (mp.hdrBase + 1)
    let blk := p / mp.K
    if blk < fb then
      if blk < mp.maxBlks then rdBlkArrProg (mp, 4 * blk + 1) else pure 0
    else
      let t := p - fb * mp.K
      if t < 8 * mp.M * mp.K then rdTailOwnerProg (mp, 2 * t) else pure 0

/-- Safety precondition for `fbOwnerOfProg` realization. -/
@[expose] def FbOwnerOfPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (mp, _), s => mp.Valid w ∧ mp.inFrontier s.frontier

/-- `fbOwnerOfProg` is read-only and leaves any memory state `s` unchanged. -/
theorem clientState_fbOwnerOfProg (x : BlockPoolLayout × ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (fbOwnerOfProg x) = s := by
  rcases x with ⟨mp, p⟩
  unfold fbOwnerOfProg
  rw [StateTransitionSpec.clientState_bind, clientState_read]
  dsimp only
  split_ifs <;> first
    | exact clientState_rdBlkArrProg _ _ s
    | exact clientState_rdTailOwnerProg _ _ s
    | rfl

/-- Read-only `Memory.FramedTriple` specification for `fbOwnerOfProg` (`cost ≤ 3`, `S = ∅`). -/
theorem fbOwnerOfProg_framedTriple {mp : BlockPoolLayout} {w p : ℕ} {s₀ : Memory.State}
    (hv : mp.Valid w) (hfr : mp.inFrontier s₀.frontier) :
    Memory.FramedTriple w s₀ (fbOwnerOfProg (mp, p)) 3 ∅ fun r t =>
      r = (extractFallback mp s₀.mem).owner p ∧ t = s₀ := by
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hlt_iff : p / mp.K < s₀.mem (mp.hdrBase + 1) ↔ p < s₀.mem (mp.hdrBase + 1) * mp.K :=
    Nat.div_lt_iff_lt_mul hv.K_pos
  unfold fbOwnerOfProg FallbackState.owner extractFallback
  refine (Memory.FramedTriple.read_bind (c := 2) (by omega) ?_).mono (by decide) fun _ _ h => h
  dsimp only
  simp only [← hlt_iff]
  split_ifs with h1 h2 h3
  · exact ft_rdBlk hv hfr (by omega)
  · exact Memory.FramedTriple.pure ⟨rfl, rfl⟩
  · exact ft_rdTailOwner hv hfr (tail_two_mul_lt h3)
  · exact Memory.FramedTriple.pure ⟨rfl, rfl⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `fbOwnerOfProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fbOwnerOf :
    RealizesBounded .exact fbOwnerOfProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      FbOwnerOfPre (fun _ _ => 0) := by
  realize [realizesBounded_rdBlkArr, realizesBounded_rdTailOwner] cases ⟨mp, p⟩
  all_goals
    obtain ⟨hv, hfr⟩ := h
    have := hv.eleven_le_w
    have := hv.bounds_for_omega
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have := hmem.frontier_fits
    have := hmem.mem_fits (mp.hdrBase + 1)
    have : p / mp.K ≤ p := Nat.div_le_self p mp.K
    have : p < 2 ^ w := hwords 13
    have : 2 * (8 * mp.M * mp.K) = 16 * mp.M * mp.K := by rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    have : 8 * mp.M ≤ 8 * mp.M * mp.K := Nat.le_mul_of_pos_right _ hv.K_pos
    dsimp only [Fits] at *
    first | exact hv.K_pos.ne' | omega |
      (have := (Nat.le_div_iff_mul_le hv.K_pos).mp (Nat.le_of_not_lt ‹_›)
       omega)

/-- Shared 2-word dictionary lookup result `(found, val)` returned by `fastQueryProg` and
`fallbackQueryProg` (`⟨0, 0⟩` on miss, `⟨1, v⟩` on hit). -/
structure EpochQueryResult where
  /-- Membership flag (`0` = `none`, `1` = `some val`). -/
  found : ℕ
  /-- Stored value word (`0` when `found = 0`). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful 2-word register encoding of `EpochQueryResult`. -/
word_enc_structure encEpochQueryResult : EpochQueryResult where
  found : wordWords, val : wordWords

instance : WordEncoding EpochQueryResult := ⟨2, encEpochQueryResult⟩

/-- 3-word result returned by `fbScanProg` (`found = 0`, `pos = 0`, `val = 0` on miss;
`found = 1` with matching slot index `pos < nSide` and stored payload `val` on hit). -/
structure FallbackScanResult where
  /-- Match indicator (`1` if a matching slot was found, `0` otherwise). -/
  found : ℕ
  /-- Virtual slot index `< nSide` of the first matching entry (`0` on miss). -/
  pos : ℕ
  /-- Stored payload value at `pos` (`0` on miss). -/
  val : ℕ
  deriving DecidableEq

/-- Faithful 3-word register encoding of `FallbackScanResult`. -/
word_enc_structure encFallbackScanResult : FallbackScanResult where
  found : wordWords, pos : wordWords, val : wordWords

instance : WordEncoding FallbackScanResult := ⟨3, encFallbackScanResult⟩

/-- Read-only 30-word loop context for `fbScanStepProg`. -/
private structure FbScanCtx where
  sysL : BlockPoolSysLayout
  nSide : ℕ
  bkt : ℕ
  qU : ℕ

private word_enc_structure encFbScanCtx : FbScanCtx where
  sysL : encBlockPoolSysLayout, nSide : wordWords, bkt : wordWords, qU : wordWords

private instance : WordEncoding FbScanCtx := ⟨30, encFbScanCtx⟩

/-- 4-word loop accumulator for `fbScanStepProg`. -/
private structure FbScanAcc where
  cur : ℕ
  found : ℕ
  pos : ℕ
  val : ℕ

private word_enc_structure encFbScanAcc : FbScanAcc where
  cur : wordWords, found : wordWords, pos : wordWords, val : wordWords

private instance : WordEncoding FbScanAcc := ⟨4, encFbScanAcc⟩

private def fbScanStepProg : FbScanCtx × FbScanAcc → Memory.Prog FbScanAcc
  | (⟨L, nSide, bkt, qU⟩, ⟨cur, found, pos, val⟩) => do
    -- Unconditional read ensures `1 ≤ memoryCost` on both branches for `RealizesBounded.iterate₀`.
    let _ ← Memory.read L.mp.hdrBase
    if cur < nSide then do
      let bCur ← fbOwnerOfProg (L.mp, cur)
      let qv ← slotIoReadProg (L.io, cur)
      if found = 0 ∧ bCur = bkt ∧ qv.1 = qU then
        pure ⟨cur + 1, 1, cur, qv.2⟩
      else
        pure ⟨cur + 1, found, pos, val⟩
    else
      pure ⟨cur, found, pos, val⟩

private def FbScanStepPre (w : ℕ) : FbScanCtx × FbScanAcc → Memory.State → Prop
  | (ctx, acc), s =>
    ctx.sysL.Valid w ∧ ctx.sysL.inFrontier s.frontier ∧ acc.cur ≤ ctx.nSide ∧ Fits w ctx.nSide

private theorem clientState_fbScanStepProg {ctx : FbScanCtx} {acc : FbScanAcc} {s : Memory.State}
    (hw : 0 < ctx.sysL.io.pgL.w) :
    (Memory.spec 0).clientState s (fbScanStepProg (ctx, acc)) = s := by
  rcases ctx with ⟨L, nSide, bkt, qU⟩
  rcases acc with ⟨cur, found, pos, val⟩
  have hcs := (rwConfined_slotIoReadProg (idx := cur) (R := L.io.ownedSet) (s := s)
    hw Set.Subset.rfl).clientState_eq_of_empty (w := 0)
  simp only [fbScanStepProg, client_simps, clientState_fbOwnerOfProg]
  split_ifs <;> simp only [client_simps, hcs]

private theorem clientResult_cur_fbScanStepProg (ctx : FbScanCtx) (acc : FbScanAcc)
    (s : Memory.State) :
    ((Memory.spec 0).clientResult s (fbScanStepProg (ctx, acc))).cur ≤ acc.cur + 1 := by
  rcases ctx with ⟨L, nSide, bkt, qU⟩
  rcases acc with ⟨cur, found, pos, val⟩
  simp only [fbScanStepProg, client_simps, clientState_fbOwnerOfProg]
  split_ifs <;> simp only [client_simps] <;> omega

private theorem realizesBounded_fbScanStep :
    RealizesBounded .exact fbScanStepProg
      (WordEncoding.encode (α := FbScanCtx × FbScanAcc))
      (WordEncoding.encode (α := FbScanAcc))
      FbScanStepPre (fun _ _ => 0) := by
  realize [realizesBounded_fbOwnerOf, realizesBounded_slotIoRead]
    cases ⟨⟨L, nSide, bkt, qU⟩, ⟨cur, found, pos, val⟩⟩
  all_goals
    obtain ⟨hv, hfr, hcur, hns⟩ := h
    dsimp only [Fits, FbScanStepPre, FbOwnerOfPre] at *
    have := (BlockPoolLayout.inFrontier_bounds hfr.1).1
    have := hmem.frontier_fits
    try rw [clientState_fbOwnerOfProg] at *
    first | exact ⟨hv.mp_valid, hfr.1⟩ | exact hv.io_valid | exact hfr.2 | fits

private theorem fbScanLoop_framed {L : BlockPoolSysLayout} {w slack bkt qU : ℕ}
    {s₀ : Memory.State} (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hio : L.io.StateInvWithSlack s₀.mem (extractFallback L.mp s₀.mem).nSide slack) :
    let fb := extractFallback L.mp s₀.mem
    let ctx : FbScanCtx := ⟨L, fb.nSide, bkt, qU⟩
    Memory.FramedTriple w s₀ (iterate fbScanStepProg ctx fb.nSide ⟨0, 0, 0, 0⟩)
      (22 * fb.nSide) ∅ fun r t =>
      t = s₀ ∧
      ((r.found = 0 ∧ r.pos = 0 ∧ r.val = 0 ∧
          ∀ p < fb.nSide, ¬(fb.owner p = bkt ∧ (slotIoPairAt L.io s₀.mem p).1 = qU)) ∨
       (r.found = 1 ∧ r.pos < fb.nSide ∧ fb.owner r.pos = bkt ∧
          slotIoPairAt L.io s₀.mem r.pos = (qU, r.val))) := by
  dsimp only
  set fb := extractFallback L.mp s₀.mem
  refine (Memory.FramedTriple.iterate (safe := fun _ _ _ => True) (c := 22) (S := ∅)
    (fun k (r : FbScanAcc) t => t = s₀ ∧ r.cur = k ∧
      ((r.found = 0 ∧ r.pos = 0 ∧ r.val = 0 ∧
          ∀ p < k, ¬(fb.owner p = bkt ∧ (slotIoPairAt L.io s₀.mem p).1 = qU)) ∨
       (r.found = 1 ∧ r.pos < k ∧ fb.owner r.pos = bkt ∧
          slotIoPairAt L.io s₀.mem r.pos = (qU, r.val))))
    ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl, fun _ hp => absurd hp (Nat.not_lt_zero _)⟩⟩
    (fun k hk ⟨cur, found, pos, val⟩ t ⟨ht_s, hcur, hacc⟩ _ => ?_)
    fun _ t ⟨ht_s, _, hacc⟩ _ => ⟨ht_s, hacc⟩).2
  dsimp only at hcur hacc
  subst hcur ht_s
  refine ⟨trivial, ?_⟩
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr.1).1
  have hown := fbOwnerOfProg_framedTriple (p := cur) hv.mp_valid hfr.1
  have hio_ft := hv.io_valid.hwEq ▸ slotIoReadProg_framedTriple
    (hv.io_valid.hwEq ▸ hv.io_valid) hfr.2 hio hk
  unfold fbScanStepProg
  framed_triple [ite_eq_left hk]
  · rename_i hhit
    exact ⟨rfl, rfl, Or.inr ⟨rfl, Nat.lt_succ_self _, hhit.2.1, Prod.ext hhit.2.2 rfl⟩⟩
  · rename_i hhit
    refine ⟨rfl, rfl, hacc.imp (fun ⟨hf0, hp0, hv0, hall⟩ => ⟨hf0, hp0, hv0, fun p hp => ?_⟩)
      fun ⟨hf1, hlt, how, hpair⟩ => ⟨hf1, Nat.lt_succ_of_lt hlt, how, hpair⟩⟩
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hp) with rfl | hlt_p
    · exact fun h => hhit ⟨hf0, h.1, h.2⟩
    · exact hall p hlt_p

/-- Fallback linear scan over `[0, nSide)` matching `(bkt, qU)` (`¬ReadsWidth`,
cost `≤ 22 * nSide + 1`), returning a 3-word `FallbackScanResult`. -/
def fbScanProg : BlockPoolSysLayout × (ℕ × ℕ) → Memory.Prog FallbackScanResult
  | (L, (bkt, qU)) => do
    let nSide ← Memory.read L.mp.hdrBase
    let res ← iterate fbScanStepProg ⟨L, nSide, bkt, qU⟩ nSide ⟨0, 0, 0, 0⟩
    pure ⟨res.found, res.pos, res.val⟩

/-- `fbScanProg` is read-only and leaves any memory state `s` unchanged when `0 < io.pgL.w`. -/
theorem clientState_fbScanProg (x : BlockPoolSysLayout × (ℕ × ℕ)) (s : Memory.State)
    (hw : 0 < x.1.io.pgL.w) :
    (Memory.spec 0).clientState s (fbScanProg x) = s := by
  rcases x with ⟨L, bkt, qU⟩
  simp only [fbScanProg, client_simps]
  exact clientState_iterate_eq_of fbScanStepProg ⟨L, s.mem L.mp.hdrBase, bkt, qU⟩
    (fun _ _ => clientState_fbScanStepProg hw) (s.mem L.mp.hdrBase) ⟨0, 0, 0, 0⟩ s

/-- Parameter-free `RealizesBounded .exact` certificate for `fbScanProg` (`¬ReadsWidth`). -/
theorem realizesBounded_fbScan :
    RealizesBounded .exact fbScanProg
      (WordEncoding.encode (α := BlockPoolSysLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := FallbackScanResult))
      (fun w (L, _) s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize [realizesBounded_fbScanStep] cases ⟨L, ⟨bkt, qU⟩⟩
  exact iterationSafe_of_stepInv fbScanStepProg FbScanStepPre w ⟨L, s.mem L.mp.hdrBase, bkt, qU⟩
    (fun rem acc t => L.Valid w ∧ L.inFrontier t.frontier ∧ acc.cur + rem ≤ s.mem L.mp.hdrBase ∧
      Fits w (s.mem L.mp.hdrBase))
    (fun rem acc t ⟨hv', hfr', hsum, hns⟩ => by
      have := clientResult_cur_fbScanStepProg ⟨L, s.mem L.mp.hdrBase, bkt, qU⟩ acc t
      rw [clientState_fbScanStepProg (hv'.io_valid.hwEq ▸ hv'.io_valid.hw)]
      exact ⟨⟨hv', hfr', Nat.le_of_add_right_le (Nat.le_of_succ_le hsum), hns⟩,
        hv', hfr', by omega, hns⟩)
    ⟨h.1, h.2, Nat.zero_add _ ▸ le_rfl, hmem.mem_fits _⟩

/-- Read-only `Memory.FramedTriple` specification for `fbScanProg` (`cost ≤ 22 * nSide + 1`,
`S = ∅`). -/
theorem fbScanProg_framedTriple {L : BlockPoolSysLayout} {w slack bkt qU : ℕ}
    {s₀ : Memory.State} (hv : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hio : L.io.StateInvWithSlack s₀.mem (extractFallback L.mp s₀.mem).nSide slack) :
    let fb := extractFallback L.mp s₀.mem
    Memory.FramedTriple w s₀ (fbScanProg (L, (bkt, qU))) (22 * fb.nSide + 1) ∅ fun r t =>
      t = s₀ ∧
      ((r = ⟨0, 0, 0⟩ ∧
          ∀ p < fb.nSide, ¬(fb.owner p = bkt ∧ (slotIoPairAt L.io s₀.mem p).1 = qU)) ∨
       (r.found = 1 ∧ r.pos < fb.nSide ∧ fb.owner r.pos = bkt ∧
          slotIoPairAt L.io s₀.mem r.pos = (qU, r.val))) := by
  have hhb := (BlockPoolLayout.inFrontier_bounds hfr.1).1
  unfold fbScanProg
  refine (Memory.FramedTriple.read_bind (c := 22 * (extractFallback L.mp s₀.mem).nSide)
    (by omega) ?_).mono le_rfl fun _ _ h => h
  refine (fbScanLoop_framed (bkt := bkt) (qU := qU) hv hfr hio).call (c₂ := 0) (Set.empty_subset _)
    fun ⟨_, found, pos, val⟩ t ⟨ht, hres⟩ _ => Memory.FramedTriple.pure
      ⟨ht, hres.imp_left fun ⟨hf0, hp0, hv0, hall⟩ =>
        ⟨by rw [show found = 0 from hf0, show pos = 0 from hp0, show val = 0 from hv0], hall⟩⟩

/-- Functional dictionary specification of `fbScanProg` under `FallbackLayout.StateInv`
(`cost ≤ 22 * fb.nSide + 1`, `S = ∅`). -/
theorem fbScanProg_spec {fl : FallbackLayout} {w slack : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {s₀ : Memory.State} (hv : fl.Valid w) (hfr : fl.inFrontier s₀.frontier)
    (hinv : fl.StateInv slack θ_bkt s₀.mem s_abs) (u : Fin fl.U) :
    let bkt := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
    let qU := keyQuotient (bWhp fl.N) u.val
    let fb := extractFallback fl.sysL.mp s₀.mem
    Memory.FramedTriple w s₀ (fbScanProg (fl.sysL, (bkt, qU))) (22 * fb.nSide + 1) ∅
      fun r t => t = s₀ ∧
        match s_abs u with
        | none => r = ⟨0, 0, 0⟩
        | some v =>
          r.found = 1 ∧ r.pos < fb.nSide ∧ r.val = v.val ∧
          fb.owner r.pos = bkt ∧ slotIoPairAt fl.sysL.io s₀.mem r.pos = (qU, v.val) := by
  dsimp only
  set bkt := feistelBucket (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt) u.val
  set qU := keyQuotient (bWhp fl.N) u.val
  refine (fbScanProg_framedTriple (bkt := bkt) (qU := qU) hv.sys_valid hfr.2.2 hinv.io_inv).mono
    le_rfl fun r t ⟨ht, hres⟩ => ⟨ht, ?_⟩
  rcases hres with ⟨hr0, hall⟩ | ⟨hf1, hlt, how, hpair⟩
  · rw [hinv.refines.lookup_eq_none hall]
    exact hr0
  · have hfst := congrArg Prod.fst hpair
    rw [hinv.refines.lookup_eq_some hlt how hfst]
    exact ⟨hf1, hlt, (congrArg Prod.snd hpair).symm, how, Prod.ext hfst rfl⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
