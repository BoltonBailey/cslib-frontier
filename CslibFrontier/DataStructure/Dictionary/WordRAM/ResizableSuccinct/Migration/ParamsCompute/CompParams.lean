/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.ParamsCompute.Primitives
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinct.Migration.ParamsCompute.Scales
import CslibFrontier.Tactic.StrideOmega

/-!
# Runtime 36-Word `CompParams` Writer (`writeCompParamsSubProg`)

Implements overflow-free `packedWords` evaluation (`compPackedWordsProg`), metadata word-count
computation (`computeMetaWordsProg`), and the 36-word `mkCompParams U V w N` block writer
(`writeCompParamsSubProg`) at `[dstMetaBase + 27, dstMetaBase + 63)`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.ParamsComputeAux

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.Succinct
open Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct

private abbrev Tup3 := ℕ × (ℕ × ℕ)
private abbrev Tup4 := (ℕ × ℕ) × (ℕ × ℕ)

/-! ## Overflow-Free `packedWords` and `computeMetaWordsProg` -/

private theorem packedWords_eq_wordOffset_add {len k w : ℕ} (hw : 0 < w) :
    packedWords len k w =
      wordOffset k w len + (if bitOffset k w len = 0 then 2 else 3) := by
  unfold packedWords
  have hb_lt : bitOffset k w len < w := bitOffset_lt hw
  rw [← wordOffset_mul_add_bitOffset (k := k) (w := w) (idx := len)]
  split_ifs <;>
    stride_omega [Nat.add_one_mul (wordOffset k w len) w,
      Nat.mul_comm w ((wordOffset k w len * w + bitOffset k w len + w - 1) / w)]

private def compPackedWordsProg : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((len, k), wVal) => do
    let prodMod := (len % wVal) * k
    let wOff := (len / wVal) * k + prodMod / wVal
    let bOff := prodMod % wVal
    let z0 ← pure 0
    if bOff = z0 then pure (wOff + 2) else pure (wOff + 3)

private theorem compPackedWordsProg_ft {w len k : ℕ} (hw : 0 < w) (s : Memory.State) :
    FramedTriple w s (compPackedWordsProg ((len, k), w)) 0 ∅
      fun r t => r = packedWords len k w ∧ t = s := by
  rw [packedWords_eq_wordOffset_add hw]
  simp only [compPackedWordsProg, wordOffset, bitOffset, pure_bind, Nat.mod_mul_mod]
  split_ifs <;> exact .pure ⟨rfl, rfl⟩

private def CompPackedWordsPre (w : ℕ) : (ℕ × ℕ) × ℕ → Memory.State → Prop
  | ((len, k), wVal), _s =>
    0 < w ∧ wVal = w ∧ k ≤ w ∧ Fits w len ∧ Fits w (packedWords len k w) ∧ Fits w 3

private theorem realizesBounded_compPackedWords :
    RealizesBounded .exact compPackedWordsProg
      (WordEncoding.encode (α := (ℕ × ℕ) × ℕ)) (WordEncoding.encode (α := ℕ))
      CompPackedWordsPre (fun _ _ => 0) := by
  realize
  all_goals
    rcases d with ⟨⟨len, k⟩, wVal⟩
    obtain ⟨hw, rfl, hkw, _, hpw, _⟩ := h
    rw [packedWords_eq_wordOffset_add hw] at hpw
    simp only [wordOffset, bitOffset, Nat.mod_mul_mod] at *
    first
    | exact hw.ne'
    | exact mod_mul_lt_two_pow hw hkw len
    | split_ifs at hpw
      fits

private def maxSlabsProg : ℕ × (ℕ × ℕ) → Memory.Prog ℕ
  | (bBits, (N, sSize)) => do
    let z0 ← pure 0
    if bBits = z0 then pure 0 else pure (N / sSize)

private theorem maxSlabsProg_ft {w : ℕ} (N : ℕ) (s : Memory.State) :
    FramedTriple w s (maxSlabsProg (bucketBits N, (N, slabSize N))) 0 ∅
      fun r t => r = maxFullSlabs N ∧ t = s := by
  simp only [maxSlabsProg, maxFullSlabs, pure_bind]
  split_ifs <;> exact .pure ⟨rfl, rfl⟩

private def MaxSlabsPre (_w : ℕ) : ℕ × (ℕ × ℕ) → Memory.State → Prop
  | (bBits, (_N, sSize)), _ => bBits ≠ 0 → 0 < sSize

private theorem realizesBounded_maxSlabs :
    RealizesBounded .exact maxSlabsProg
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      MaxSlabsPre (fun _ _ => 0) := by
  realize
  exact (h hc).ne'

private def computeMetaWordsProg : (Tup4 × Tup4) → Memory.Prog Tup3
  | (((wVal, N), (bBits, lmBits)), ((logN, sSize), (maxTail, gmSlabMeta))) => do
    let maxSlabs ← maxSlabsProg (bBits, (N, sSize))
    let gmLen ← ifEqZeroProg (bBits, (4, gmSlabMeta + maxSlabs * 4))
    let lmSubW ← compPackedWordsProg ((1 <<< logN, lmBits), wVal)
    let gmWords ← compPackedWordsProg ((gmLen, logN + 1), wVal)
    let tailWords ← compPackedWordsProg ((maxTail, logN + 1), wVal)
    pure (lmSubW, (gmWords, tailWords))

private def ComputeMetaWordsPre (w : ℕ) : (Tup4 × Tup4) → Memory.State → Prop
  | (((wVal, N), (bBits, lmBits)), ((logN, sSize), (maxTail, gmSlabMeta))), _s =>
    ∃ U dstMetaBase,
      0 < w ∧ 1 ≤ N ∧ N ≤ U ∧ Fits w U ∧
      wVal = w ∧ bBits = bucketBits N ∧ lmBits = effBucketPosBits N ∧
      logN = Nat.log 2 N ∧ sSize = slabSize N ∧ maxTail = maxTailItems N ∧
      gmSlabMeta = gmSlabMetaBase N ∧
      Fits w (dstMetaBase + offCompItems U w N)

private theorem computeMetaWordsProg_ft {w N : ℕ} {s : Memory.State}
    (hw : 0 < w) (hN : 1 ≤ N) :
    let d := (((w, N), (bucketBits N, effBucketPosBits N)),
      ((Nat.log 2 N, slabSize N), (maxTailItems N, gmSlabMetaBase N)))
    FramedTriple w s (computeMetaWordsProg d) 0 ∅ fun r t =>
      r = (lmSubWords N w,
        (packedWords (globalMetaLen N) (globalPtrBits N) w,
          packedWords (maxTailItems N) (globalPtrBits N) w)) ∧ t = s := by
  have hms := maxSlabsProg_ft (w := w) N s
  have hif : FramedTriple w s
      (ifEqZeroProg (bucketBits N, (4, gmSlabMetaBase N + maxFullSlabs N * 4))) 0 ∅
      fun r t => r = globalMetaLen N ∧ t = s :=
    .of_readOnly (validHistory_ifEqZeroProg _ _) (clientState_ifEqZeroProg _ _)
      (by rw [clientResult_ifEqZeroProg, globalMetaLen_cond_eq]) (by simp)
  have hpw1 := compPackedWordsProg_ft (len := totalMicroBuckets N) (k := effBucketPosBits N) hw s
  have hpw2 := compPackedWordsProg_ft (len := globalMetaLen N) (k := globalPtrBits N) hw s
  have hpw3 := compPackedWordsProg_ft (len := maxTailItems N) (k := globalPtrBits N) hw s
  dsimp only [computeMetaWordsProg]
  rw [show (1 <<< Nat.log 2 N) = totalMicroBuckets N by
        rw [Nat.one_shiftLeft, totalMicroBuckets, totalMicroBits_eq_log],
    (clog2_succ_eq_log2_add_one hN).symm]
  framed_triple

private theorem realizesBounded_computeMetaWords :
    RealizesBounded .exact computeMetaWordsProg
      (WordEncoding.encode (α := Tup4 × Tup4))
      (WordEncoding.encode (α := Tup3))
      ComputeMetaWordsPre (fun _ _ => 0) := by
  realize [realizesBounded_maxSlabs, realizesBounded_ifEqZero, realizesBounded_compPackedWords]
  all_goals
    rcases d with ⟨⟨⟨wVal, N⟩, ⟨bBits, lmBits⟩⟩, ⟨⟨logN, sSize⟩, ⟨maxTail, gmSlabMeta⟩⟩⟩
    obtain ⟨U, dstMetaBase, hw, hN, hNU, hU, hwVal, rfl, rfl, rfl, rfl, rfl, rfl, hfit_dst⟩ := h
    subst wVal
    have h225 := fits_const_of_offCompItems hfit_dst le_rfl
    have hmax_fit := max_n_one_lt_two_pow_w hw hNU hU
    have hgmLen_fit := (computeGmBasesProg_spec (s := s) hw hN hNU hU hfit_dst).1
    have hgm_sum : Fits w (gmSlabMetaBase N + maxFullSlabs N * 4) := by
      by_cases hb0 : bucketBits N = 0
      · simp only [gmSlabMetaBase, gmTailOwnerBase, gmTailPtrBase, gmSlabDirBase, maxTailItems,
          tailCapPerBucket, dirSlabsPerBucket, maxFullSlabs, numBuckets, hb0, ↓reduceIte,
          pow_zero, mul_zero, add_zero]; fits
      · simpa only [← globalMetaLen_cond_eq N, hb0, ↓reduceIte] using hgmLen_fit
    have hlogN_lt := (computeLogScales_arith hN hNU hU h225).1
    have hms := framedTriple_iff_realization.mp (maxSlabsProg_ft (w := w) N s)
    simp only [hms.2.2.2.1, hms.2.2.2.2, compPackedWordsProg, client_simps,
      clientState_ifEqZeroProg, clientResult_ifEqZeroProg, globalMetaLen_cond_eq,
      (clog2_succ_eq_log2_add_one hN).symm, show (1 <<< Nat.log 2 N) = totalMicroBuckets N by
        rw [Nat.one_shiftLeft, totalMicroBuckets, totalMicroBits_eq_log]] at *
    first
    | exact fun _ => Nat.two_pow_pos _
    | fits [hgm_sum, show Nat.clog 2 (N + 1) ≤ w from globalPtrBits_le_of_lt_pow hNU hU,
        totalMicroBuckets_le N, Nat.lt_two_pow_self (n := w)]
    | refine ⟨hw, rfl, ?_, by fits [hgmLen_fit, totalMicroBuckets_le N, maxTailItems_le N],
        by stride_omega, by fits⟩
      first | exact effBucketPosBits_le_of_lt_pow hNU hU | exact globalPtrBits_le_of_lt_pow hNU hU

/-! ## Sub-Block Writers (`SubA`..`SubE`, `writeCompScalesGmDProg`, `writeCompABProg`) -/

private def writeCompSubAProg : Tup4 × Tup3 → Memory.Prog ℕ
  | (((cpBase, wVal), (N, qBitsVal)), (vBits, (hSpace, lmSubW))) => do
    let off0 := 225 + hSpace
    writeBlock4Prog (cpBase, ((wVal, N), (N - 1, qBitsVal)))
    writeBlock4Prog (cpBase + 4, ((vBits, off0), (off0 + lmSubW, off0 + lmSubW * 2)))
    pure (off0 + lmSubW * 3)

private def WriteCompSubAPre (w : ℕ) : Tup4 × Tup3 → Memory.State → Prop
  | (((cpBase, _wVal), (N, _qBitsVal)), (_vBits, (hSpace, lmSubW))), s =>
    1 ≤ N ∧ cpBase + 8 ≤ s.frontier ∧ Fits w (cpBase + 7) ∧ Fits w (225 + hSpace + lmSubW * 3)

private theorem realizesBounded_writeCompSubA :
    RealizesBounded .exact writeCompSubAProg
      (WordEncoding.encode (α := Tup4 × Tup3)) (WordEncoding.encode (α := ℕ))
      WriteCompSubAPre (fun _ _ => 0) := by
  realize [realizesBounded_writeBlock4]
  all_goals
    rcases d with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨_, ⟨_, _⟩⟩⟩
    obtain ⟨hN, _, _, _⟩ := h
    try simp only [WriteBlock4Pre, writeBlock4Prog, client_simps] at *
    first | fits | exact hN

private def writeCompSubBProg : Tup4 → Memory.Prog ℕ
  | ((cpBase, off3), (lmSubW, lmBits)) => do
    writeBlock4Prog (cpBase + 8,
      ((off3, off3 + lmSubW), (off3 + lmSubW * 2, off3 + lmSubW * 3)))
    writeBlock4Prog (cpBase + 12,
      ((off3 + lmSubW * 4, off3 + lmSubW * 5), (lmBits, off3 + lmSubW * 6)))
    pure (off3 + lmSubW * 6)

private def WriteCompSubBPre (w : ℕ) : Tup4 → Memory.State → Prop
  | ((cpBase, off3), (lmSubW, _lmBits)), s =>
    cpBase + 16 ≤ s.frontier ∧ Fits w (cpBase + 15) ∧ Fits w (off3 + lmSubW * 6)

private theorem realizesBounded_writeCompSubB :
    RealizesBounded .exact writeCompSubBProg
      (WordEncoding.encode (α := Tup4)) (WordEncoding.encode (α := ℕ))
      WriteCompSubBPre (fun _ _ => 0) := by
  realize [realizesBounded_writeBlock4]
  all_goals
    rcases d with ⟨⟨_, _⟩, ⟨_, _⟩⟩
    obtain ⟨_, _, _⟩ := h
    try simp only [WriteBlock4Pre, writeBlock4Prog, client_simps] at *
    fits

private def writeCompSubCProg : Tup4 × Tup4 → Memory.Prog ℕ
  | (((cpBase, offGM), (gmWords, tailWords)), ((logN, maxTail), (bBits, sSize))) => do
    let offTD := offGM + gmWords
    let offDT := offTD + tailWords
    writeBlock4Prog (cpBase + 16, ((logN + 1, offTD), (offDT, maxTail)))
    writeBlock4Prog (cpBase + 20, ((bBits, (1 <<< bBits) - 1), (sSize, sSize - 1)))
    pure (offDT + tailWords)

private def WriteCompSubCPre (w : ℕ) : Tup4 × Tup4 → Memory.State → Prop
  | (((cpBase, offGM), (gmWords, tailWords)), ((logN, _maxTail), (bBits, sSize))), s =>
    cpBase + 24 ≤ s.frontier ∧ Fits w (cpBase + 23) ∧
    Fits w (offGM + gmWords + tailWords + tailWords) ∧
    Fits w (logN + 1) ∧ bBits < w ∧ Fits w (2 ^ bBits) ∧ 1 ≤ sSize

private theorem realizesBounded_writeCompSubC :
    RealizesBounded .exact writeCompSubCProg
      (WordEncoding.encode (α := Tup4 × Tup4)) (WordEncoding.encode (α := ℕ))
      WriteCompSubCPre (fun _ _ => 0) := by
  realize [realizesBounded_writeBlock4]
  all_goals
    rcases d with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    obtain ⟨_, _, _, _, _, _, hs⟩ := h
    simp only [WriteBlock4Pre, writeBlock4Prog, client_simps, Nat.one_shiftLeft] at *
    first | fits | exact hs | exact Nat.one_le_two_pow

private def writeCompSubDProg : Tup4 × Tup4 → Memory.Prog Unit
  | (((cpBase, sSize), (dirSlabs, tailCap)), ((gmDirBase, gmTailPtr), (gmTailOwn, gmSlabMeta))) =>
    do
      let dirSlabsSub1 ← subSatProg (dirSlabs, 1)
      writeBlock4Prog (cpBase + 24, ((sSize + sSize, dirSlabs), (dirSlabsSub1, tailCap)))
      writeBlock4Prog (cpBase + 28, ((gmDirBase, gmTailPtr), (gmTailOwn, gmSlabMeta)))

private def WriteCompSubDPre (w : ℕ) : Tup4 × Tup4 → Memory.State → Prop
  | (((cpBase, sSize), _), _), s =>
    cpBase + 32 ≤ s.frontier ∧ Fits w (cpBase + 31) ∧ Fits w (sSize + sSize)

private theorem realizesBounded_writeCompSubD :
    RealizesBounded .exact writeCompSubDProg
      (WordEncoding.encode (α := Tup4 × Tup4)) (WordEncoding.encode (α := Unit))
      WriteCompSubDPre (fun _ _ => 0) := by
  realize [realizesBounded_subSat, realizesBounded_writeBlock4]
  all_goals
    rcases d with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    obtain ⟨_, _, _⟩ := h
    try simp only [WriteBlock4Pre, clientState_subSatProg, clientResult_subSatProg,
      writeBlock4Prog, client_simps] at *
    fits

private def writeCompSubEProg : ℕ × Tup4 → Memory.Prog Unit
  | (cpBase, ((numMicro, minCap), (offItemsVal, hSpace))) =>
    writeBlock4Prog (cpBase + 32, ((numMicro, minCap), (offItemsVal, hSpace)))

private def WriteCompSubEPre (w : ℕ) : ℕ × Tup4 → Memory.State → Prop
  | (cpBase, _), s => cpBase + 36 ≤ s.frontier ∧ Fits w (cpBase + 35)

private theorem realizesBounded_writeCompSubE :
    RealizesBounded .exact writeCompSubEProg
      (WordEncoding.encode (α := ℕ × Tup4)) (WordEncoding.encode (α := Unit))
      WriteCompSubEPre (fun _ _ => 0) := by
  realize [realizesBounded_writeBlock4]
  all_goals
    rcases d with ⟨_, _⟩
    simp only [WriteBlock4Pre] at *
    fits [h.1, h.2]

private def writeCompScalesGmDProg :
    Tup4 → Memory.Prog ((ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))))
  | ((dstMetaBase, N), (logN, llf)) => do
    let ((bBits, lmBits), ((numMicro, minCap), (sSize, (dirSlabs, tailCap)))) ←
      computeCompScalesProg ((dstMetaBase, N), (logN, llf))
    let (maxTail, ((gmDirBase, gmTailPtr), (gmTailOwn, gmSlabMeta))) ←
      computeGmBasesProg (bBits, (dirSlabs, tailCap))
    writeCompSubDProg
      (((dstMetaBase + 27, sSize), (dirSlabs, tailCap)),
       ((gmDirBase, gmTailPtr), (gmTailOwn, gmSlabMeta)))
    pure ((bBits, lmBits), ((numMicro, minCap), (sSize, (maxTail, gmSlabMeta))))

private def WriteCompScalesGmDPre (w : ℕ) : Tup4 → Memory.State → Prop
  | ((dstMetaBase, N), (logN, llf)), s =>
    ∃ U,
      0 < w ∧ 1 ≤ N ∧ N ≤ U ∧ Fits w U ∧
      logN = Nat.log 2 N ∧ llf = Dynamic.logLogFactor N ∧
      dstMetaBase + 63 ≤ s.frontier ∧ Fits w (dstMetaBase + offCompItems U w N)

private theorem realizesBounded_writeCompScalesGmD :
    RealizesBounded .exact writeCompScalesGmDProg
      (WordEncoding.encode (α := Tup4))
      (WordEncoding.encode (α := (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))))
      WriteCompScalesGmDPre (fun _ _ => 0) := by
  realize [realizesBounded_computeCompScales, realizesBounded_computeGmBases,
    realizesBounded_writeCompSubD]
  all_goals
    rcases d with ⟨⟨dstMetaBase, N⟩, ⟨logN, llf⟩⟩
    obtain ⟨U, hw, hN, hNU, hU, rfl, rfl, h63, hfit_dst⟩ := h
    have h225 := fits_const_of_offCompItems hfit_dst le_rfl
    have hfit63 := fits_add_of_fits_offCompItems hfit_dst (k := 63) (by decide)
    obtain ⟨_, hst_sc, hres_sc, _⟩ :=
      computeCompScalesProg_exec (s := s) (dstMetaBase := dstMetaBase) hw hN hNU hU (by omega) h225
    obtain ⟨_, _, hst_gm, hres_gm, _⟩ := computeGmBasesProg_spec (s := s) hw hN hNU hU hfit_dst
    simp only [hst_sc, hres_sc, hst_gm, hres_gm] at *
    first
    | fits
    | exact ⟨U, hw, hN, hNU, hU, rfl, rfl, by omega, h225⟩
    | exact ⟨U, dstMetaBase, N, hw, hN, hNU, hU, rfl, rfl, rfl, hfit_dst⟩
    | exact ⟨by omega, by fits, by fits [(computeCompScales_arith hw hN hNU hU h225).2.2.2.2]⟩

private def writeCompABProg : Tup4 × Tup4 → Memory.Prog ℕ
  | (((cpBase, wVal), (N, qBitsVal)), ((vBits, hSpace), (lmSubW, lmBits))) => do
    let off3 ← writeCompSubAProg (((cpBase, wVal), (N, qBitsVal)), (vBits, (hSpace, lmSubW)))
    writeCompSubBProg ((cpBase, off3), (lmSubW, lmBits))

private def WriteCompABPre (w : ℕ) : Tup4 × Tup4 → Memory.State → Prop
  | (((cpBase, _wVal), (N, _qBitsVal)), ((_vBits, hSpace), (lmSubW, _lmBits))), s =>
    1 ≤ N ∧ cpBase + 16 ≤ s.frontier ∧ Fits w (cpBase + 15) ∧
    Fits w (225 + hSpace + lmSubW * 9)

private theorem realizesBounded_writeCompAB :
    RealizesBounded .exact writeCompABProg
      (WordEncoding.encode (α := Tup4 × Tup4)) (WordEncoding.encode (α := ℕ))
      WriteCompABPre (fun _ _ => 0) := by
  realize [realizesBounded_writeCompSubA, realizesBounded_writeCompSubB]
  all_goals
    rcases d with ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, ⟨⟨_, _⟩, ⟨_, _⟩⟩⟩
    obtain ⟨hN, hfr, hfit, hoff⟩ := h
    simp only [writeCompSubAProg, writeBlock4Prog, client_simps] at *
    first | exact ⟨hN, by omega, by fits, by fits⟩ | exact ⟨hfr, hfit, by fits⟩

/-! ## Combined 36-Word `CompParams` Writer (`writeCompParamsSubProg`) -/

private theorem writeCompBlock4_step {w U V dstMetaBase N fr off c v0 v1 v2 v3 : ℕ} {α : Type}
    {s : Memory.State} {P : Fin 36 → Prop} {k : Unit → Memory.Prog α}
    {Q : α → Memory.State → Prop}
    (hoff : off + 4 ≤ 36) (hfr_eq : s.frontier = fr) (h63 : dstMetaBase + 63 ≤ fr)
    (hfit63 : Fits w (dstMetaBase + 63)) (hcp : ∀ i : Fin 36, Fits w (mkCompParams U V w N i))
    (hP : ∀ i, P i → s.mem (dstMetaBase + 27 + i.val) = mkCompParams U V w N i)
    (hv0 : v0 = mkCompParams U V w N ⟨off, by omega⟩ := by
      first
      | rfl
      | simp only [mkCompParams, Nat.reduceAdd]
        first | omega | wram_omega)
    (hv1 : v1 = mkCompParams U V w N ⟨off + 1, by omega⟩ := by
      first
      | rfl
      | simp only [mkCompParams, Nat.reduceAdd]
        first | omega | wram_omega)
    (hv2 : v2 = mkCompParams U V w N ⟨off + 2, by omega⟩ := by
      first
      | rfl
      | simp only [mkCompParams, Nat.reduceAdd]
        first | omega | wram_omega)
    (hv3 : v3 = mkCompParams U V w N ⟨off + 3, by omega⟩ := by
      first
      | rfl
      | simp only [mkCompParams, Nat.reduceAdd]
        first | omega | wram_omega)
    (hk : ∀ t, t.frontier = fr →
      (∀ i, (P i ∨ (off ≤ i.val ∧ i.val < off + 4)) →
        t.mem (dstMetaBase + 27 + i.val) = mkCompParams U V w N i) →
      FramedTriple w t (k ()) c (Set.Ico (dstMetaBase + 27) (dstMetaBase + 63)) Q) :
    FramedTriple w s
      (writeBlock4Prog (dstMetaBase + 27 + off, ((v0, v1), (v2, v3))) >>= k)
      (4 + c) (Set.Ico (dstMetaBase + 27) (dstMetaBase + 63)) Q := by
  subst hv0 hv1 hv2 hv3
  obtain ⟨_, hv, hfr, ⟨m0, m1, m2, m3⟩, hframe, hc⟩ :=
    writeBlock4Prog_spec (dstMetaBase + 27 + off) _ _ _ _ (s := s) (by omega) (by fits)
      (hcp _) (hcp _) (hcp _) (hcp _)
  refine (framedTriple_iff_realization (S := Set.Ico (dstMetaBase + 27 + off)
      (dstMetaBase + 27 + off + 4)).mpr
    ⟨hv, hc.le, ⟨hfr.ge, fun a _ ha => hframe a ha⟩, rfl, rfl⟩).call_eq
    (fun a ⟨_, _⟩ => ⟨by omega, by omega⟩) (hk _ (hfr.trans hfr_eq) fun i hi => ?_)
  by_cases hmem : off ≤ i.val ∧ i.val < off + 4
  · rcases (show i = ⟨off, by omega⟩ ∨ i = ⟨off + 1, by omega⟩ ∨
        i = ⟨off + 2, by omega⟩ ∨ i = ⟨off + 3, by omega⟩ by
      simp only [Fin.ext_iff]; omega) with hi | hi | hi | hi <;> rw [hi]
    exacts [m0, m1, m2, m3]
  · exact (hframe _ (by omega)).trans (hP i (hi.resolve_right hmem))

/-- Compute and write the 36-word `mkCompParams U V w N` block at `[dstMetaBase + 27, +36)`,
returning `offCompItems U w N`. -/
def writeCompParamsSubProg :
    (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) → Memory.Prog ℕ
  | ((dstMetaBase, (wVal, N)), ((qBitsVal, vBits), (logN, (llf, hSpace)))) => do
    let ((bBits, lmBits), ((numMicro, minCap), (sSize, (maxTail, gmSlabMeta)))) ←
      writeCompScalesGmDProg ((dstMetaBase, N), (logN, llf))
    let (lmSubW, (gmWords, tailWords)) ←
      computeMetaWordsProg
        (((wVal, N), (bBits, lmBits)), ((logN, sSize), (maxTail, gmSlabMeta)))
    let cpBase := dstMetaBase + 27
    let offGM ← writeCompABProg
      (((cpBase, wVal), (N, qBitsVal)), ((vBits, hSpace), (lmSubW, lmBits)))
    let offItemsVal ← writeCompSubCProg
      (((cpBase, offGM), (gmWords, tailWords)), ((logN, maxTail), (bBits, sSize)))
    writeCompSubEProg (cpBase, ((numMicro, minCap), (offItemsVal, hSpace)))
    pure offItemsVal

/-- Precondition for `writeCompParamsSubProg`. -/
@[expose] def WriteCompParamsSubPre (w : ℕ) :
    (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ))) → Memory.State → Prop
  | ((dstMetaBase, (wVal, N)), ((qBitsVal, vBits), (logN, (llf, hSpace)))), s =>
    ∃ U V,
      0 < w ∧ 1 ≤ N ∧ N ≤ U ∧ Fits w U ∧ V ≤ 2 ^ w ∧
      wVal = w ∧ qBitsVal = quotientBits U N ∧ vBits = valBits V ∧
      logN = Nat.log 2 N ∧ llf = Dynamic.logLogFactor N ∧
      hSpace = epochHashSpace U w N ∧
      dstMetaBase + 63 ≤ s.frontier ∧
      Fits w (dstMetaBase + offCompItems U w N)

/-- Functional specification and `≤ N + 40` cost bound for `writeCompParamsSubProg`. -/
theorem writeCompParamsSubProg_props {w U V dstMetaBase N : ℕ} {s : Memory.State}
    (hw : 0 < w) (hN : 1 ≤ N) (hNU : N ≤ U) (hU : Fits w U) (hV : V ≤ 2 ^ w)
    (h63 : dstMetaBase + 63 ≤ s.frontier)
    (hfit_dst : Fits w (dstMetaBase + offCompItems U w N)) :
    let d := ((dstMetaBase, (w, N)), ((quotientBits U N, valBits V),
      (Nat.log 2 N, (Dynamic.logLogFactor N, epochHashSpace U w N))))
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s (writeCompParamsSubProg d)) ∧
    (Memory.spec 0).clientResult s (writeCompParamsSubProg d) = offCompItems U w N ∧
    ((Memory.spec 0).clientState s (writeCompParamsSubProg d)).frontier = s.frontier ∧
    (∀ i : Fin 36,
      ((Memory.spec 0).clientState s (writeCompParamsSubProg d)).mem
        (dstMetaBase + offCompParams + i.val) = mkCompParams U V w N i) ∧
    (∀ a, ¬(dstMetaBase + offCompParams ≤ a ∧ a < dstMetaBase + offScratch) →
      ((Memory.spec 0).clientState s (writeCompParamsSubProg d)).mem a = s.mem a) ∧
    memoryCost (writeCompParamsSubProg d) s ≤ N + 40 := by
  intro d
  have hfit63 := fits_add_of_fits_offCompItems hfit_dst (k := 63) (by decide)
  have hcp := fits_mkCompParams (V := V) hw hNU hU hV hfit_dst
  obtain ⟨hv_sc, hst_sc, hres_sc, hc_sc⟩ := computeCompScalesProg_exec (s := s)
    (dstMetaBase := dstMetaBase) hw hN hNU hU (by omega)
    (fits_const_of_offCompItems hfit_dst le_rfl)
  obtain ⟨_, hv_gm, hst_gm, hres_gm, hc_gm⟩ :=
    computeGmBasesProg_spec (s := s) hw hN hNU hU hfit_dst
  obtain ⟨hv, hc, hfr, hS, hres, hmem⟩ := FramedTriple.realization_of_frontier_eq (w := w) (s := s)
    (c := N + 40) (p := writeCompParamsSubProg d)
    (S := Set.Ico (dstMetaBase + 27) (dstMetaBase + 63))
    (Q := fun r t => r = offCompItems U w N ∧
      ∀ i : Fin 36, t.mem (dstMetaBase + 27 + i.val) = mkCompParams U V w N i) (by
    refine FramedTriple.mono ?_ (show N + (0 + (0 + (4 + (4 + (0 + (4 + (4 + (4 + (4 +
      (4 + (4 + (4 + 0)))))))))))) ≤ N + 40 by omega) fun _ _ => id
    simp only [d, writeCompParamsSubProg, writeCompScalesGmDProg, writeCompABProg,
      writeCompSubAProg, writeCompSubBProg, writeCompSubCProg, writeCompSubDProg,
      writeCompSubEProg, bind_assoc, pure_bind]
    refine FramedTriple.call_eq (.of_readOnly hv_sc hst_sc hres_sc hc_sc) (Set.empty_subset _) ?_
    dsimp only
    refine FramedTriple.call_eq (.of_readOnly hv_gm hst_gm hres_gm hc_gm.le) (Set.empty_subset _) ?_
    dsimp only
    refine FramedTriple.call_eq (.of_readOnly (validHistory_subSatProg _ _)
      (clientState_subSatProg _ _) (clientResult_subSatProg _ _ _) (by simp))
      (Set.empty_subset _) ?_
    obtain ⟨hfr0, hP0⟩ : s.frontier = s.frontier ∧
        ∀ i : Fin 36, False → s.mem (dstMetaBase + 27 + i.val) = mkCompParams U V w N i :=
      ⟨rfl, fun _ h => h.elim⟩
    repeat
      refine writeCompBlock4_step (by omega) hfr0 h63 hfit63 hcp hP0
        (hk := fun _ hfr0 hP0 => ?_)
    refine FramedTriple.call_eq (computeMetaWordsProg_ft hw hN) (Set.empty_subset _) ?_
    dsimp only
    rw [show dstMetaBase + 27 = dstMetaBase + 27 + 0 by omega,
      ← clog2_succ_eq_log2_add_one hN, Nat.one_shiftLeft]
    repeat
      refine writeCompBlock4_step (by omega) hfr0 h63 hfit63 hcp hP0
        (hk := fun _ hfr0 hP0 => ?_)
    exact .pure ⟨hfr0, by wram_omega, fun i => hP0 i (by omega)⟩)
  exact ⟨hv, hres, hfr, hmem, fun a ha => by_contra fun h => ha (hS a h), hc⟩

/-- `writeCompParamsSubProg` compiles via `RealizesBounded .exact`. -/
theorem realizesBounded_writeCompParamsSub :
    RealizesBounded .exact writeCompParamsSubProg
      (WordEncoding.encode (α := (ℕ × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × (ℕ × ℕ)))))
      (WordEncoding.encode (α := ℕ))
      WriteCompParamsSubPre (fun _ _ => 0) := by
  realize [realizesBounded_writeCompScalesGmD, realizesBounded_computeMetaWords,
    realizesBounded_writeCompAB, realizesBounded_writeCompSubC, realizesBounded_writeCompSubE]
  all_goals
    rcases d with ⟨⟨dstMetaBase, ⟨wVal, N⟩⟩, ⟨⟨qBitsVal, vBits⟩, ⟨logN, ⟨llf, hSpace⟩⟩⟩⟩
    obtain ⟨U, V, hw, hN, hNU, hU, hV, hwVal, rfl, rfl, rfl, rfl, rfl, h63, hfit_dst⟩ := h
    subst wVal
    have h225 := fits_const_of_offCompItems hfit_dst le_rfl
    have hfit63 := fits_add_of_fits_offCompItems hfit_dst (k := 63) (by decide)
    obtain ⟨_, hst_sc, hres_sc, _⟩ :=
      computeCompScalesProg_exec (s := s) (dstMetaBase := dstMetaBase) hw hN hNU hU (by omega) h225
    obtain ⟨_, _, hst_gm, hres_gm, _⟩ := computeGmBasesProg_spec (s := s) hw hN hNU hU hfit_dst
    have hmw (t) := framedTriple_iff_realization.mp (computeMetaWordsProg_ft (s := t) hw hN)
    simp only [WriteCompABPre, WriteCompSubCPre, WriteCompSubEPre, writeCompScalesGmDProg,
      writeCompSubDProg, writeCompABProg, writeCompSubAProg, writeCompSubBProg, writeCompSubCProg,
      writeBlock4Prog, client_simps, clientState_subSatProg, clientResult_subSatProg,
      hst_sc, hres_sc, hst_gm, hres_gm, fun t => (hmw t).2.2.2.1, fun t => (hmw t).2.2.2.2] at *
    first
    | fits
    | exact ⟨U, hw, hN, hNU, hU, rfl, rfl, h63, hfit_dst⟩
    | exact ⟨U, dstMetaBase, hw, hN, hNU, hU, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hfit_dst⟩
    | exact ⟨hN, by omega, by fits, by wram_omega⟩
    | have := (computeLogScales_arith hN hNU hU h225).1
      have := (Nat.pow_le_pow_right two_pos (bucketBits_le_totalMicroBits N)).trans
        (totalMicroBuckets_le N)
      exact ⟨by omega, by fits, by wram_omega, by fits [Nat.lt_two_pow_self (n := w)],
        by wram_omega, by fits [max_n_one_lt_two_pow_w hw hNU hU], slabSize_pos N⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinct.ParamsComputeAux
