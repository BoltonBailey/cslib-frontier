/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.MiniArraySlice
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.FourRussiansProg.Init
import CslibFrontier.Foundations.Data.Nat.Bitwise.Mask
import CslibFrontier.Tactic.Realize

/-!
# `O(1)` Sub-Array Slice Extraction from Nibble-Packed `MiniArray`s

This module implements pure sub-array restriction (`subMiniArray`), pure bitwise sub-array
extraction (`extractSubArrayPacked`, returning `packCombined4 (subMiniArray A subStart bS h)`), and
the `O(1)` width-free Word-RAM program `extractSubArrayPackedGenProg` using at most two
`lookupSelect1Prog` queries (`FourRussiansProg`), as an intermediate building block toward
[BenderFarachColtonKuszmaulKuszmaulLiu2022] (`#5186`).

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.subMiniArray`: contiguous slice
  `MiniArray α bS` starting at `subStart` inside `A : MiniArray α G` (`subStart + bS ≤ G`).
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.extractSubArrayPacked`: pure `O(1)` bitwise
  extraction of `packCombined4 (subMiniArray A subStart bS h)` from `(packDelim4 A, packData4 A)`
  via two `select1Entry` lookups.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.ExtractSubArrayInput`,
  `Cslib.DataStructure.Dictionary.WordRAM.KickTree.extractSubArrayInputWords`,
  `Cslib.DataStructure.Dictionary.WordRAM.KickTree.ExtractSubArrayPre`: 12-word input descriptor,
  flat `word_enc_structure` encoding, and parameter-free Word-RAM safety precondition.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.extractSubArrayPackedGenProg`: `O(1)` Word-RAM
  sub-array extractor returning `packCombined4 (subMiniArray A subStart bS h)`.

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.nibblePref_subMiniArray`: prefix nibble-width
  decomposition for `subMiniArray`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.packDelim4_subMiniArray_eq`,
  `Cslib.DataStructure.Dictionary.WordRAM.KickTree.packData4_subMiniArray_eq`,
  `Cslib.DataStructure.Dictionary.WordRAM.KickTree.extractSubArrayPacked_eq`: bitwise slice
  identities and exact equivalence between
  `extractSubArrayPacked b (packDelim4 A) (packData4 A) subStart bS` and
  `packCombined4 (subMiniArray A subStart bS h)`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.realizes_extractSubArrayPackedGen`:
  frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate under `ExtractSubArrayPre`.
* `Cslib.DataStructure.Dictionary.WordRAM.KickTree.extractSubArrayPackedGenProg_framedTriple`:
  read-only (`∅`-frame) `Memory.FramedTriple` specification (`cost ≤ 4`) under `FRTablesRep`.

## Implementation notes

* `extractSubArrayPacked_eq` combines `packDelim4_subMiniArray_eq` and
  `packData4_subMiniArray_eq`, mirroring `packDelim4_splice_eq` and `packData4_splice_eq` in
  `MiniArraySlice`.
* `extractSubArrayPackedGenProg` reuses `MiniArraySlice.subChunkPrevPosProg` (with
  `realizesBounded_subChunkPrevPos` and `framedTriple_subChunkPrevPos`) for the two-branch
  `pStart` query before joining the shared `pLast` select1 call and post-state arithmetic.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, W. Kuszmaul, and M. Liu,
  *On the Optimal Time/Space Tradeoff for Hash Tables*][BenderFarachColtonKuszmaulKuszmaulLiu2022],
  STOC 2022, pp. 1284–1297 (`arXiv:2111.00602v2`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.KickTree

open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure
open Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.KickTree
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.FourRussians
open Cslib.DataStructure.Dictionary.WordRAM.MiniArraySlice

/-! ## Section 1: Pure `subMiniArray` and `extractSubArrayPacked` -/

/-- Contiguous sub-array `MiniArray α bS` of length `bS` starting at offset `subStart` inside
`A : MiniArray α G` (`subStart + bS ≤ G`). -/
@[expose] def subMiniArray {α : Type*} {G : ℕ} (A : MiniArray α G) (subStart bS : ℕ)
    (h : subStart + bS ≤ G) : MiniArray α bS where
  data j := A.data ⟨subStart + j.val, (Nat.add_lt_add_left j.isLt _).trans_le h⟩

/-- Element access on `subMiniArray A subStart bS h` reads `A` at `subStart + j.val`. -/
@[simp] theorem read_subMiniArray {α : Type*} {G : ℕ} (A : MiniArray α G) (subStart bS : ℕ)
    (h : subStart + bS ≤ G) (j : Fin bS) :
    (subMiniArray A subStart bS h).read j =
      A.read ⟨subStart + j.val, (Nat.add_lt_add_left j.isLt _).trans_le h⟩ := rfl

/-- Prefix nibble-width decomposition `nibblePref A (subStart + m)` along `subMiniArray`. -/
theorem nibblePref_subMiniArray {G : ℕ} (A : MiniArray ℕ G) (subStart bS : ℕ)
    (h : subStart + bS ≤ G) :
    ∀ m ≤ bS,
      nibblePref A (subStart + m) =
        nibblePref A subStart + nibblePref (subMiniArray A subStart bS h) m
  | 0, _ => by rw [Nat.add_zero, nibblePref_zero, Nat.add_zero]
  | m + 1, hm => by
    have hm_lt : m < bS := hm
    have hsm_lt : subStart + m < G := (Nat.add_lt_add_left hm_lt _).trans_le h
    rw [show subStart + (m + 1) = (subStart + m) + 1 by omega,
      nibblePref_succ A ⟨subStart + m, hsm_lt⟩,
      nibblePref_subMiniArray A subStart bS h m hm_lt.le,
      nibblePref_succ (subMiniArray A subStart bS h) ⟨m, hm_lt⟩]
    dsimp only [subMiniArray]
    omega

/-- Pure `O(1)` extraction of `packCombined4 (subMiniArray A subStart bS h)` from
`(delimWord, dataWord)` via two `select1Entry` lookups. -/
@[expose] def extractSubArrayPacked (b delimWord dataWord subStart bS : ℕ) : ℕ :=
  if bS = 0 then 0
  else
    let pStart := if subStart = 0 then 0 else select1Entry b delimWord (subStart - 1) + 1
    let pEnd := select1Entry b delimWord (subStart + bS - 1) + 1
    let lSub := pEnd - pStart
    let nibStart := pStart - subStart
    let nibLen := lSub - bS
    let delimSub := (delimWord >>> pStart) &&& (2 ^ lSub - 1)
    let dataSub := (dataWord >>> (4 * nibStart)) &&& (2 ^ (4 * nibLen) - 1)
    delimSub ||| (dataSub <<< lSub)

/-- Bitwise delimiter slice of `packDelim4 A` at `[subStart, subStart + bS)` equals
`packDelim4 (subMiniArray A subStart bS h)`. -/
theorem packDelim4_subMiniArray_eq {G : ℕ} (A : MiniArray ℕ G) (subStart bS : ℕ)
    (h : subStart + bS ≤ G) :
    let subArr := subMiniArray A subStart bS h
    (packDelim4 A >>> (subStart + nibblePref A subStart)) &&&
        (2 ^ (bS + nibblePref subArr bS) - 1) =
      packDelim4 subArr := by
  intro subArr
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases ht : t < bS + nibblePref subArr bS
  · simp only [decide_eq_true ht, Bool.and_true]
    have hpref_end := nibblePref_subMiniArray A subStart bS h bS le_rfl
    change _ = nibblePref A subStart + nibblePref subArr bS at hpref_end
    apply Bool.eq_iff_iff.mpr
    rw [testBit_packDelim4, testBit_packDelim4]
    constructor
    · rintro ⟨k, hk_eq⟩
      have hk_ge : subStart ≤ k.val := by
        by_contra hlt
        have hm := nibblePref_mono A (by omega : k.val + 1 ≤ subStart)
        omega
      have hk_lt_end : k.val < subStart + bS := by
        by_contra hge
        have hm := nibblePref_mono A (by omega : subStart + bS ≤ k.val + 1)
        omega
      refine ⟨⟨k.val - subStart, by omega⟩, ?_⟩
      dsimp only
      have hpr := nibblePref_subMiniArray A subStart bS h (k.val - subStart + 1) (by omega)
      rw [show subStart + (k.val - subStart + 1) = k.val + 1 by omega] at hpr
      change _ = nibblePref A subStart + nibblePref subArr (k.val - subStart + 1) at hpr
      omega
    · rintro ⟨j, rfl⟩
      refine ⟨⟨subStart + j.val, (Nat.add_lt_add_left j.isLt _).trans_le h⟩, ?_⟩
      dsimp only
      have hpr := nibblePref_subMiniArray A subStart bS h (j.val + 1) j.isLt
      rw [show subStart + (j.val + 1) = subStart + j.val + 1 by omega] at hpr
      change _ = nibblePref A subStart + nibblePref subArr (j.val + 1) at hpr
      omega
  · simp only [decide_eq_false ht, Bool.and_false]
    exact (Nat.testBit_lt_two_pow
      ((packDelim4_lt subArr).trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp ht)))).symm

/-- Bitwise payload slice of `packData4 A` at `[subStart, subStart + bS)` equals
`packData4 (subMiniArray A subStart bS h)`. -/
theorem packData4_subMiniArray_eq {G : ℕ} (A : MiniArray ℕ G) (subStart bS : ℕ)
    (h : subStart + bS ≤ G) :
    let subArr := subMiniArray A subStart bS h
    (packData4 A >>> (4 * nibblePref A subStart)) &&& (2 ^ (4 * nibblePref subArr bS) - 1) =
      packData4 subArr := by
  intro subArr
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight]
  by_cases ht : t < 4 * nibblePref subArr bS
  · simp only [decide_eq_true ht, Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    rw [testBit_packData4_iff, testBit_packData4_iff]
    constructor
    · rintro ⟨k, hge, hlt_k, hbit⟩
      have hk_ge : subStart ≤ k.val := by
        by_contra hlt
        have hm := nibblePref_mono A (by omega : k.val + 1 ≤ subStart)
        have hs_k := nibblePref_succ A k
        omega
      have hk_lt_end : k.val < subStart + bS := by
        by_contra hge_e
        have hm := nibblePref_mono A (not_lt.mp hge_e)
        have hpr_e := nibblePref_subMiniArray A subStart bS h bS le_rfl
        change _ = nibblePref A subStart + nibblePref subArr bS at hpr_e
        omega
      let j : Fin bS := ⟨k.val - subStart, by omega⟩
      have hpr := nibblePref_subMiniArray A subStart bS h j.val j.isLt.le
      have hsub_eq : subStart + j.val = k.val := by
        dsimp only [j]
        omega
      rw [hsub_eq] at hpr
      change _ = nibblePref A subStart + nibblePref subArr j.val at hpr
      have hdata_j : subArr.data j = A.data k := by
        dsimp only [subArr, subMiniArray, j]
        congr 1
        exact Fin.ext (by
          dsimp only
          omega)
      refine ⟨j, by omega, by
        rw [hdata_j]
        omega, ?_⟩
      rw [hdata_j, show t - 4 * nibblePref subArr j.val =
        4 * nibblePref A subStart + t - 4 * nibblePref A k.val by omega]
      exact hbit
    · rintro ⟨j, hge, hlt_j, hbit⟩
      let k : Fin G := ⟨subStart + j.val, (Nat.add_lt_add_left j.isLt _).trans_le h⟩
      have hpr := nibblePref_subMiniArray A subStart bS h j.val j.isLt.le
      change nibblePref A k.val = nibblePref A subStart + nibblePref subArr j.val at hpr
      have hdata_k : A.data k = subArr.data j := rfl
      refine ⟨k, by omega, by
        rw [hdata_k]
        omega, ?_⟩
      rw [hdata_k, show 4 * nibblePref A subStart + t - 4 * nibblePref A k.val =
        t - 4 * nibblePref subArr j.val by omega]
      exact hbit
  · simp only [decide_eq_false ht, Bool.and_false]
    exact (Nat.testBit_lt_two_pow
      ((packData4_lt subArr).trans_le (Nat.pow_le_pow_right two_pos (not_lt.mp ht)))).symm

private theorem select1_subStart_eq {b G : ℕ} (A : MiniArray ℕ G) (hfit : G + nibblePref A G ≤ b)
    {subStart : ℕ} (hsub : subStart ≤ G) :
    (if subStart = 0 then 0 else select1Entry b (packDelim4 A) (subStart - 1) + 1) =
      subStart + nibblePref A subStart := by
  split_ifs with hs0
  · rw [hs0, nibblePref_zero, Nat.add_zero]
  · have hs := select1_packDelim4_eq (b := b) A hfit ⟨subStart - 1, by omega⟩
    dsimp only at hs
    rw [hs, show subStart - 1 + 1 = subStart by omega]
    omega

private theorem packCombined4_zero (B : MiniArray ℕ 0) : packCombined4 B = 0 := by
  unfold packCombined4 packDelim4 packData4
  simp only [List.finRange_zero, List.foldr_nil, Nat.zero_shiftLeft, Nat.or_zero]

/-- **Exact bit-slice theorem**: extracting length `bS` at `subStart` (`subStart + bS ≤ G`)
from `(packDelim4 A, packData4 A)` when `G + nibblePref A G ≤ b` produces
`packCombined4 (subMiniArray A subStart bS h)`. -/
theorem extractSubArrayPacked_eq {b G : ℕ} (A : MiniArray ℕ G)
    (hfit : G + nibblePref A G ≤ b) {subStart bS : ℕ} (h : subStart + bS ≤ G) :
    extractSubArrayPacked b (packDelim4 A) (packData4 A) subStart bS =
      packCombined4 (subMiniArray A subStart bS h) := by
  by_cases hbS0 : bS = 0
  · subst hbS0
    rw [packCombined4_zero]
    unfold extractSubArrayPacked
    simp only [↓reduceIte]
  · let subArr := subMiniArray A subStart bS h
    change extractSubArrayPacked b (packDelim4 A) (packData4 A) subStart bS = packCombined4 subArr
    have hpEnd : select1Entry b (packDelim4 A) (subStart + bS - 1) + 1 =
        (subStart + bS) + nibblePref A (subStart + bS) := by
      have hs := select1_packDelim4_eq (b := b) A hfit ⟨subStart + bS - 1, by omega⟩
      dsimp only at hs
      rw [hs, show subStart + bS - 1 + 1 = subStart + bS by omega]
      omega
    have hpref_end := nibblePref_subMiniArray A subStart bS h bS le_rfl
    change _ = nibblePref A subStart + nibblePref subArr bS at hpref_end
    unfold extractSubArrayPacked packCombined4
    simp only [hbS0, ↓reduceIte, select1_subStart_eq A hfit (subStart := subStart) (by omega),
      hpEnd]
    have hlSub_eq : ((subStart + bS) + nibblePref A (subStart + bS)) -
        (subStart + nibblePref A subStart) = bS + nibblePref subArr bS := by omega
    have hnibStart_eq : (subStart + nibblePref A subStart) - subStart = nibblePref A subStart := by
      omega
    have hnibLen_eq : (bS + nibblePref subArr bS) - bS = nibblePref subArr bS := by omega
    rw [hlSub_eq, hnibStart_eq, hnibLen_eq,
      packDelim4_subMiniArray_eq A subStart bS h,
      packData4_subMiniArray_eq A subStart bS h]

/-! ## Section 2: `O(1)` Word-RAM Extractor Program and Verification -/

/-- Twelve-word input record for `extractSubArrayPackedGenProg`. -/
structure ExtractSubArrayInput where
  /-- Four-Russians table parameters. -/
  frp : FRTablesParams
  /-- Sub-chunk delimiter word `< frp.powB`. -/
  delimWord : ℕ
  /-- Sub-chunk payload word. -/
  dataWord : ℕ
  /-- Intra-sub-chunk start offset `subStart`. -/
  subStart : ℕ
  /-- Sub-array length `bS`. -/
  bS : ℕ
deriving Repr, DecidableEq

/-- Explicit 12-word balanced encoding of `ExtractSubArrayInput`. -/
word_enc_structure extractSubArrayInputWords : ExtractSubArrayInput where
  frp : frTablesParamsWords,
  delimWord : wordWords,
  dataWord : wordWords,
  subStart : wordWords,
  bS : wordWords

/-- Parameter-free Word-RAM safety precondition for `extractSubArrayPackedGenProg`. -/
@[expose] def ExtractSubArrayPre (w : ℕ) (d : ExtractSubArrayInput) (s : Memory.State) : Prop :=
  d.frp.w = w ∧ d.frp.Valid s.frontier

/-- `O(1)` Word-RAM subroutine slicing `packCombined4 (subMiniArray A subStart bS h)` out of
`(d.delimWord, d.dataWord)` via at most two `lookupSelect1Prog` queries. -/
def extractSubArrayPackedGenProg (d : ExtractSubArrayInput) : Memory.Prog ℕ := do
  let frp := d.frp
  let maskB ← pure ((1 <<< frp.b) - 1)
  let delimM ← pure (d.delimWord &&& maskB)
  if d.bS = 0 then
    pure 0
  else if d.subStart < frp.b then
    let remB ← pure (frp.b - d.subStart)
    if d.bS ≤ remB then
      let endIdx ← pure (d.subStart + d.bS - 1)
      let pStart ← subChunkPrevPosProg (frp, (delimM, d.subStart))
      let pLast ← lookupSelect1Prog (frp, (delimM, endIdx))
      if pLast < frp.b then
        let pEnd ← pure (pLast + 1)
        if d.subStart ≤ pStart then
          if pStart ≤ pEnd then
            let lSub ← pure (pEnd - pStart)
            if d.bS ≤ lSub then
              let nibStart ← pure (pStart - d.subStart)
              let nibLen ← pure (lSub - d.bS)
              if lSub + 4 * nibLen ≤ frp.b then
                let maskL ← pure ((1 <<< lSub) - 1)
                let shData ← pure (4 * nibStart)
                let lenData ← pure (4 * nibLen)
                let maskD ← pure ((1 <<< lenData) - 1)
                let delimSub ← pure ((delimM >>> pStart) &&& maskL)
                let dataSub ← pure ((d.dataWord >>> shData) &&& maskD)
                let dataSh ← pure (dataSub <<< lSub)
                pure (delimSub ||| dataSh)
              else pure 0
            else pure 0
          else pure 0
        else pure 0
      else pure 0
    else pure 0
  else pure 0

private theorem shiftLeft_and_mask_lt_two_pow_of_add_le {y k m B w : ℕ}
    (hB : k + m ≤ B) (hBw : B < w) : ((y &&& ((1 <<< k) - 1)) <<< m) < 2 ^ w := by
  have hy : y &&& ((1 <<< k) - 1) < 2 ^ k := by
    rw [Nat.one_shiftLeft]
    exact Nat.and_two_pow_sub_one_lt y k
  exact (shiftLeft_lt_two_pow_of_lt hy (by omega : k + m ≤ B)).trans
    (Nat.pow_lt_pow_right Nat.one_lt_two hBw)

private theorem five_mul_lt_two_pow_four_mul {b : ℕ} (hb : 2 ≤ b) : 5 * b < 2 ^ (4 * b) := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ k _ ih =>
    have hk : 1 ≤ 2 ^ (4 * k) := Nat.one_le_two_pow
    rw [show 4 * (k + 1) = 4 * k + 4 by omega, Nat.pow_add]
    omega

/-- Frontier-bounded `RealizesBounded .exact` (`¬ReadsWidth`) certificate for
`extractSubArrayPackedGenProg`. -/
theorem realizes_extractSubArrayPackedGen :
    RealizesBounded .exact extractSubArrayPackedGenProg
      extractSubArrayInputWords (WordEncoding.encode (α := ℕ))
      ExtractSubArrayPre (fun _ _ => 0) := by
  unfold extractSubArrayPackedGenProg
  realize [realizesBounded_subChunkPrevPos, realizesBounded_lookupSelect1]
  all_goals (
    dsimp only at *
    obtain ⟨hwEq, hv⟩ := h
    subst hwEq
    have := hv.b_pos
    have := hv.four_b_lt_w
    have := hv.two_pow_b_lt_two_pow_w
    have h5b : 5 * d.frp.b < 2 ^ d.frp.w :=
      (five_mul_lt_two_pow_four_mul hv.two_le_b).trans
        (Nat.pow_lt_pow_right Nat.one_lt_two hv.four_b_lt_w)
    have := @Nat.lt_two_pow_self d.frp.w
    have h1b : (1 <<< d.frp.b) = 2 ^ d.frp.b := Nat.one_shiftLeft d.frp.b
    have hdm_b : ∀ x, x &&& (1 <<< d.frp.b - 1) < d.frp.powB := fun x => by
      rw [h1b, hv.powB_eq]
      exact Nat.and_two_pow_sub_one_lt x d.frp.b
    unfold Fits at *)
  all_goals first
    | exact hv
    | exact hv.mono (Memory.frontier_le_clientState (w := 0) _ _)
    | exact hdm_b _
    | (rw [h1b]
       exact Nat.one_le_two_pow)
    | (rw [Nat.one_shiftLeft]
       exact Nat.one_le_two_pow)
    | (rw [Nat.one_shiftLeft]
       exact Nat.pow_lt_pow_right Nat.one_lt_two (by omega))
    | exact shiftLeft_and_mask_lt_two_pow_of_add_le (B := d.frp.b) (by omega) (by omega)
    | exact Nat.or_lt_two_pow
        (shiftLeft_and_mask_lt_two_pow_of_add_le (m := 0) (B := d.frp.b) (by omega) (by omega))
        (shiftLeft_and_mask_lt_two_pow_of_add_le (B := d.frp.b) (by omega) (by omega))
    | omega

/-- Read-only (`∅`-frame) `Memory.FramedTriple` specification of `extractSubArrayPackedGenProg`:
when `G + nibblePref A G ≤ frp.b`, `h : subStart + bS ≤ G`, and
`bS + 5 * nibblePref (subMiniArray A subStart bS h) bS ≤ frp.b`, computes
`packCombined4 (subMiniArray A subStart bS h)` in at most `4` memory operations without modifying
memory. -/
theorem extractSubArrayPackedGenProg_framedTriple {frp : FRTablesParams} {s : Memory.State} {G : ℕ}
    (hv : frp.Valid s.frontier) (hrep : FRTablesRep frp s.mem)
    (A : MiniArray ℕ G) (hfit : G + nibblePref A G ≤ frp.b)
    {subStart bS : ℕ} (h : subStart + bS ≤ G)
    (hfit_sub : bS + 5 * nibblePref (subMiniArray A subStart bS h) bS ≤ frp.b) :
    Memory.FramedTriple frp.w s
      (extractSubArrayPackedGenProg ⟨frp, packDelim4 A, packData4 A, subStart, bS⟩) 4 ∅
      fun res t => t = s ∧ res = packCombined4 (subMiniArray A subStart bS h) := by
  by_cases hbS0 : bS = 0
  · subst hbS0
    unfold extractSubArrayPackedGenProg
    dsimp only
    rw [pure_bind, pure_bind, ite_eq_left rfl]
    exact Memory.FramedTriple.pure (c := 4) ⟨rfl, (packCombined4_zero _).symm⟩
  · have hd_pow : packDelim4 A < 2 ^ frp.b :=
      (packDelim4_lt A).trans_le (Nat.pow_le_pow_right two_pos hfit)
    have hmask_eq : packDelim4 A &&& (1 <<< frp.b - 1) = packDelim4 A := by
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hd_pow]
    have hend_G : subStart + bS - 1 < G := by omega
    have hsel_last : select1Entry frp.b (packDelim4 A) (subStart + bS - 1) =
        (subStart + bS - 1) + nibblePref A (subStart + bS) := by
      have hs := select1_packDelim4_eq (b := frp.b) A hfit ⟨subStart + bS - 1, hend_G⟩
      dsimp only at hs
      rwa [show subStart + bS - 1 + 1 = subStart + bS by omega] at hs
    have hpLast_lt : (subStart + bS - 1) + nibblePref A (subStart + bS) < frp.b := by
      have hm := nibblePref_mono A h
      omega
    have hpStart_ft := (framedTriple_subChunkPrevPos hv hrep A hfit ⟨subStart, by omega⟩).mono
      (Q' := fun res t => res = subStart + nibblePref A subStart ∧ t = s)
      le_rfl fun _ _ ⟨ht, hr⟩ => ⟨hr, ht⟩
    have hpLast_ft := (framedTriple_lookupSelect1 hv hrep (hv.powB_eq ▸ hd_pow)
      (hend_G.trans_le ((Nat.le_add_right _ _).trans hfit))).mono
      (Q' := fun res t => res = (subStart + bS - 1) + nibblePref A (subStart + bS) ∧ t = s)
      le_rfl fun _ _ ⟨ht, hr⟩ => ⟨hr.trans hsel_last, ht⟩
    have hpref_end := nibblePref_subMiniArray A subStart bS h bS le_rfl
    change _ = nibblePref A subStart + nibblePref (subMiniArray A subStart bS h) bS at hpref_end
    have hm_sub : nibblePref A subStart ≤ nibblePref A (subStart + bS) :=
      nibblePref_mono A (Nat.le_add_right _ _)
    have hex := extractSubArrayPacked_eq (b := frp.b) A hfit h
    unfold extractSubArrayPacked at hex
    simp only [hbS0, ↓reduceIte, select1_subStart_eq A hfit (subStart := subStart) (by omega),
      hsel_last] at hex
    unfold extractSubArrayPackedGenProg
    dsimp only
    rw [pure_bind, pure_bind, hmask_eq, ite_eq_right hbS0,
      ite_eq_left ((by omega : subStart < G).trans_le ((Nat.le_add_right _ _).trans hfit)),
      pure_bind, ite_eq_left (by omega : bS ≤ frp.b - subStart), pure_bind]
    refine Memory.FramedTriple.call_eq hpStart_ft (Set.empty_subset _) (c₂ := 2) ?_
    refine Memory.FramedTriple.call_eq hpLast_ft (Set.empty_subset _) (c₂ := 0) ?_
    framed_triple [hpLast_lt, (by omega : subStart ≤ subStart + nibblePref A subStart),
      (by omega : subStart + nibblePref A subStart ≤
        (subStart + bS - 1) + nibblePref A (subStart + bS) + 1),
      (by omega : bS ≤ ((subStart + bS - 1) + nibblePref A (subStart + bS) + 1) -
        (subStart + nibblePref A subStart)),
      (by omega : (((subStart + bS - 1) + nibblePref A (subStart + bS) + 1) -
        (subStart + nibblePref A subStart)) + 4 * ((((subStart + bS - 1) +
        nibblePref A (subStart + bS) + 1) - (subStart + nibblePref A subStart)) - bS) ≤ frp.b)]
    rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
    refine ⟨rfl, ?_⟩
    simpa only [show (subStart + bS - 1 + nibblePref A (subStart + bS) + 1) -
        (subStart + nibblePref A subStart) =
        bS + nibblePref (subMiniArray A subStart bS h) bS by omega,
      show subStart + nibblePref A subStart - subStart = nibblePref A subStart by omega,
      show bS + nibblePref (subMiniArray A subStart bS h) bS - bS =
        nibblePref (subMiniArray A subStart bS h) bS by omega] using hex

/-! ## Section 3: Non-Vacuity Example -/

/-- Closed non-vacuity check instantiating `ExtractSubArrayPre` and
`extractSubArrayPackedGenProg_framedTriple` on a 3-entry `MiniArray` slice (`[5, 0]` at
`subStart = 1`). -/
private example :
    let frp : FRTablesParams := ⟨10, 0, 34, 292, 8, 256, 16, 64⟩
    let A : MiniArray ℕ 3 := (MiniArray.init 0 : MiniArray ℕ 3).write 1 5
    have h : 1 + 2 ≤ 3 := by decide
    ∃ t : Memory.State,
      ExtractSubArrayPre 64 ⟨frp, packDelim4 A, packData4 A, 1, 2⟩ t ∧
      Memory.FramedTriple frp.w t
        (extractSubArrayPackedGenProg ⟨frp, packDelim4 A, packData4 A, 1, 2⟩) 4 ∅
        fun res s' => s' = t ∧ res = packCombined4 (subMiniArray A 1 2 h) := by
  let frp : FRTablesParams := ⟨10, 0, 34, 292, 8, 256, 16, 64⟩
  let s0 : Memory.State := ⟨fun _ => 0, 500⟩
  have hwf0 : Memory.WellFormed 64 s0 := ⟨by decide, fun _ => Nat.two_pow_pos 64⟩
  have hv0 : frp.Valid s0.frontier :=
    ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      Or.inl (by decide), Or.inl (by decide), Or.inl (by decide)⟩
  obtain ⟨_, t, _, _, _, _, hpost⟩ := (framedTriple_initFRTablesGen frp s0 hwf0 hv0).exists_eq
  have hvt : frp.Valid t.frontier := hpost.frontier_eq ▸ hv0
  let A : MiniArray ℕ 3 := (MiniArray.init 0 : MiniArray ℕ 3).write 1 5
  have hsub : 1 + 2 ≤ 3 := by decide
  have hn0 : nibbleSize (A.data ⟨0, by decide⟩) = 0 := by
    dsimp only [A, MiniArray.write, MiniArray.init, Function.update, nibbleSize]
    decide
  have hn1 : nibbleSize (A.data ⟨1, by decide⟩) = 1 := by
    dsimp only [A, MiniArray.write, MiniArray.init, Function.update, nibbleSize]
    decide
  have hn2 : nibbleSize (A.data ⟨2, by decide⟩) = 0 := by
    dsimp only [A, MiniArray.write, MiniArray.init, Function.update, nibbleSize]
    decide
  have hpref1 : nibblePref A 1 = 0 := by
    rw [nibblePref_succ A ⟨0, by decide⟩, nibblePref_zero, hn0]
  have hpref3 : nibblePref A 3 = 1 := by
    rw [nibblePref_succ A ⟨2, by decide⟩, nibblePref_succ A ⟨1, by decide⟩, hpref1, hn1, hn2]
  have hfit : 3 + nibblePref A 3 ≤ frp.b := by
    rw [hpref3]
    decide
  have hpref_sub := nibblePref_subMiniArray A 1 2 hsub 2 le_rfl
  rw [hpref1, hpref3] at hpref_sub
  have hfit_sub : 2 + 5 * nibblePref (subMiniArray A 1 2 hsub) 2 ≤ frp.b := by
    change 2 + 5 * nibblePref (subMiniArray A 1 2 hsub) 2 ≤ 8
    omega
  exact ⟨t, ⟨rfl, hvt⟩,
    extractSubArrayPackedGenProg_framedTriple hvt hpost.rep A hfit hsub hfit_sub⟩

end Cslib.DataStructure.Dictionary.WordRAM.KickTree

end
