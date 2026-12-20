/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Layout
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.ActStep
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Queries

/-!
# Top-Boundary Cleaning Metadata Program for `BlockPoolState`

Implements `topCleanOneMetaProg`, compiling `BlockPoolState.topCleanOne` (`Memory.Prog` memory
cost `≤ 98`, returning an `encOptSwap` optional swap descriptor) with
`topCleanOneMetaProg_framedTriple` and `realizesBounded_topCleanOneMeta` (`work = 0`).
Intermediate Word-RAM realization building block supporting the external hash-table dictionary
targets (`#3167`, `#5356`), adapting `BlockPoolState` to `BlockPoolLayout`.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure.Memory (FramedTriple)
open Function (update_apply update_of_ne)
open BlockPoolCell (updIf updIf_of_ne)
open BlockPoolLayout (inFrontier_bounds bktMeta_idx_lt bktMeta_idx_fit bktMeta_idx_inj
  bktMeta_slot_ne_other slabOf_idx_lt slabOf_idx_inj tailRing_slot_ne_tb tb_idx_lt cellReg
  BktMetaOtherFrame rdBlkTag rdBlkMeta1 rdBlkMeta2 rdUnresStack)
open BlockPoolState (hdrVal bktMetaVal actCur_of_eq commitTopSwap topSwapStepOne topCleanOne
  LiveTail actCur bFull)
open scoped BlockPoolCell

private def findTopSwapIdxProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (bFull, ulen)) => do
    let p0 ← rdBlkArrProg (L, 3)
    if 0 < ulen ∧ 3 ≤ bFull ∧ p0 ≤ bFull - 3 then pure 0
    else
      let p1 ← rdBlkArrProg (L, 7)
      if 1 < ulen ∧ 3 ≤ bFull ∧ p1 ≤ bFull - 3 then pure 1 else pure 2

private theorem ft_rdBlk_eq {w idx v : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) (hi : idx < 4 * L.maxBlks)
    (hv : readPacked L.blkBase L.ptrBits L.w s₀.mem idx = v) :
    Memory.FramedTriple w s₀ (rdBlkArrProg (L, idx)) 2 ∅ fun r t => r = v ∧ t = s₀ :=
  hv ▸ ft_rdBlk hval hfr hi

private theorem findTopSwapIdxProg_framedTriple {w : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (h3 : 3 ≤ bp.unresLen) :
    Memory.FramedTriple w s₀ (findTopSwapIdxProg (L, (bp.bFull, bp.unresLen))) 4 ∅ fun r t =>
      r = bp.findTopSwapIdx ∧ t = s₀ := by
  have hle : 3 ≤ L.maxBlks :=
    (h3.trans hcv.unresLen_le_bFull).trans (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)).le
  have hr0 := ft_rdBlk_eq hval hfr (by omega) (hrep.unresStack 0 (by omega))
  have hr1 := ft_rdBlk_eq hval hfr (by omega) (hrep.unresStack 1 (by omega))
  unfold findTopSwapIdxProg
  framed_triple
  · exact ⟨(bp.findTopSwapIdx_eq_of_first (by decide) (by omega) (by omega)).symm, rfl⟩
  · exact ⟨(bp.findTopSwapIdx_eq_of_first (by decide) (by omega) (by grind)).symm, rfl⟩
  · by_cases h2 : 2 < bp.unresLen ∧ bp.unresStack 2 + 3 ≤ bp.bFull
    · exact ⟨(bp.findTopSwapIdx_eq_of_first (by decide) h2 (by grind)).symm, rfl⟩
    · exact ⟨(bp.findTopSwapIdx_eq_fallback (by grind)).symm, rfl⟩

private theorem realizesBounded_findTopSwapIdx :
    RealizesBounded .exact findTopSwapIdxProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, (bFull, ulen)) _ => L.Valid w ∧ 3 ≤ L.maxBlks ∧ Fits w bFull ∧ Fits w ulen)
      (fun _ _ => 0) := by
  realize [realizesBounded_rdBlkArr]
  all_goals
    rcases d with ⟨L, ⟨bFull, ulen⟩⟩
    dsimp only at *
    obtain ⟨hval, h3, hbf, hu⟩ := h
    have := And.intro hval.realize_bounds (And.intro
      (hval.fits_readPacked_ptr (base := L.blkBase) (m := s.mem) (idx := 3))
      (hval.fits_readPacked_ptr (base := L.blkBase) (m := s.mem) (idx := 7)))
    try simp only [client_simps] at *
    first | exact hval | omega | fits

private def startTopSwapProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (S, D)) => do
    Memory.write (L.hdrBase + 4) 1
    Memory.write (L.hdrBase + 5) S
    Memory.write (L.hdrBase + 6) D
    Memory.write (L.hdrBase + 7) 0

private theorem startTopSwapProg_framedTriple {w S D : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hS : S < L.maxBlks) (hD : D < L.maxBlks) :
    Memory.FramedTriple w s₀ (startTopSwapProg (L, (S, D))) 4 L.hdrReg fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.startTopSwap S D) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hb := (inFrontier_bounds hfr).1
  have := hval.realize_bounds
  have hm : Memory.Modifies L.hdrReg s₀ ⟨Function.update (Function.update (Function.update
      (Function.update s₀.mem (L.hdrBase + 4) 1) (L.hdrBase + 5) S) (L.hdrBase + 6) D)
      (L.hdrBase + 7) 0, s₀.frontier⟩ :=
    ⟨le_rfl, fun a _ ha => by grind [update_apply]⟩
  unfold startTopSwapProg
  exact FramedTriple.write_bind_of_mem (by omega) (by fits) ⟨by omega, by omega⟩
    (FramedTriple.write_bind_of_mem (by omega : L.hdrBase + 5 < s₀.frontier) (by fits)
      ⟨by omega, by omega⟩ (FramedTriple.write_bind_of_mem (by omega : L.hdrBase + 6 < s₀.frontier)
        (by fits) ⟨by omega, by omega⟩ (FramedTriple.write (by omega : L.hdrBase + 7 < s₀.frontier)
          (by fits) ⟨by omega, by omega⟩
          ⟨rfl, rfl, ⟨hwf.frontier_fits, fun a => by
              grind [update_apply, hwf.mem_fits, show Fits w 1 by fits,
                show Fits w S by fits, show Fits w D by fits, show Fits w 0 by fits]⟩,
            BlockPoolRep.of_nonHdr_abs hval hcv hrep (fun _ _ => by grind [update_apply])
              (by grind [update_apply]) (by grind [update_apply]) (by grind [update_apply])
              (by grind [update_apply]) fun c _ _ => L.abs_eq_of_modifies_disj hval hfr hm
                (by cases c <;> simp_all [cellReg, hval.disj_pairs]),
            BktMetaOtherFrame.of_modifies_disj hval hfr hval.disj_pairs.1.1 hm⟩)))

private theorem realizesBounded_startTopSwap :
    RealizesBounded .exact startTopSwapProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (S, D)) s => L.Valid w ∧ L.inFrontier s.frontier ∧ Fits w S ∧ Fits w D)
      (fun _ _ => 0) := by
  realize cases ⟨L, ⟨S, D⟩⟩
  all_goals
    obtain ⟨hval, hfr, hS, hD⟩ := h
    have := And.intro (inFrontier_bounds hfr).1 hval.realize_bounds
    first | omega | fits

private structure CommitTopSwapArgs where
  src : ℕ
  dst : ℕ
  tagS : ℕ
  m1S : ℕ
  m2S : ℕ
  posD : ℕ
  tbD : ℕ
  deriving DecidableEq

private word_enc_structure commitTopSwapArgsWords : CommitTopSwapArgs where
  src : wordWords, dst : wordWords, tagS : wordWords, m1S : wordWords,
  m2S : wordWords, posD : wordWords, tbD : wordWords

private instance : WordEncoding CommitTopSwapArgs := ⟨7, commitTopSwapArgsWords⟩

private def commitTopSwapBlk6Prog : BlockPoolLayout × CommitTopSwapArgs → Memory.Prog Unit
  | (L, a) => do
    (do wrBlkArrProg (L, (4 * a.dst, a.tagS))
        wrBlkArrProg (L, (4 * a.src, 0)))
    (do wrBlkArrProg (L, (4 * a.dst + 1, a.m1S))
        wrBlkArrProg (L, (4 * a.src + 1, a.posD)))
    (do wrBlkArrProg (L, (4 * a.dst + 2, a.m2S))
        wrBlkArrProg (L, (4 * a.src + 2, a.tbD)))

private theorem realizesBounded_commitTopSwapBlk6 :
    RealizesBounded .exact commitTopSwapBlk6Prog
      (WordEncoding.encode (α := BlockPoolLayout × CommitTopSwapArgs))
      (WordEncoding.encode (α := Unit))
      (fun w (L, a) _ =>
        L.Valid w ∧ a.dst < L.maxBlks ∧ a.src < L.maxBlks ∧ Fits w a.tagS ∧ Fits w a.m1S ∧
        Fits w a.m2S ∧ Fits w a.posD ∧ Fits w a.tbD) (fun _ _ => 0) := by
  realize [realizesBounded_wrBlkArr] cases ⟨L, a⟩
  all_goals
    obtain ⟨hval, hD, hS, htg, hm1, hm2, hpD, htbD⟩ := h
    have := hval.realize_bounds
    first | omega | fits

private def commitTopSwapBranchProg : BlockPoolLayout × CommitTopSwapArgs → Memory.Prog Unit
  | (L, a) => do
    (if a.tagS = 0 then wrBlkArrProg (L, (4 * a.m1S + 3, a.dst))
     else if a.tagS = 1 then wrSlabOfIdxProg (L, (a.m1S * L.maxSlabs + a.m2S, a.dst))
     else wrBktMetaProg (L, (L.bktStride * a.m1S + 4, a.dst)))
    wrBlkArrProg (L, (4 * a.posD + 3, a.src))
    wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * a.tbD + 1, a.src))
    if a.tagS ≠ 1 then wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * a.m2S + 1, a.dst))
    else pure ()

private theorem realizesBounded_commitTopSwapBranch :
    RealizesBounded .exact commitTopSwapBranchProg
      (WordEncoding.encode (α := BlockPoolLayout × CommitTopSwapArgs))
      (WordEncoding.encode (α := Unit))
      (fun w (L, a) _ =>
        L.Valid w ∧ Fits w a.src ∧ Fits w a.dst ∧ a.posD < L.maxBlks ∧ a.tbD < 8 * L.M ∧
        (a.tagS = 0 → a.m1S < L.maxBlks ∧ a.m2S < 8 * L.M) ∧
        (a.tagS = 1 → a.m1S < L.M ∧ a.m2S < L.maxSlabs) ∧
        (a.tagS ≠ 0 → a.tagS ≠ 1 → a.m1S < L.M ∧ a.m2S < 8 * L.M)) (fun _ _ => 0) := by
  realize [realizesBounded_wrBlkArr, realizesBounded_wrSlabOfIdx,
    realizesBounded_wrBktMeta, realizesBounded_wrTailRingIdx] cases ⟨L, a⟩
  all_goals
    obtain ⟨hval, hS, hD, hpD, htbD, ht0, ht1, ht2⟩ := h
    have := hval.realize_bounds
    try have h0 := ht0 (by assumption)
    try have h1' := ht1 (by assumption)
    try have h2' := ht2 (by assumption) (by assumption)
    try have : a.m2S < 8 * L.M := if h0 : a.tagS = 0 then (ht0 h0).2 else (ht2 h0 (by assumption)).2
    dsimp only [BlockPoolLayout.tailRingCap] at *
    first
    | exact slabOf_idx_lt h1'.1 h1'.2 | exact (slabOf_idx_lt h1'.1 h1'.2).trans hval.hfitSlabOf
    | exact bktMeta_idx_lt hval h2'.1 (by omega) | exact bktMeta_idx_fit hval h2'.1 (by omega)
    | omega | fits

private def commitTopSwapAtProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (S, D)) => do
    let tagS ← rdBlkArrProg (L, 4 * S)
    let m1S ← rdBlkArrProg (L, 4 * S + 1)
    let m2S ← rdBlkArrProg (L, 4 * S + 2)
    let posD ← rdBlkArrProg (L, 4 * D + 1)
    let tbD ← rdBlkArrProg (L, 4 * D + 2)
    Memory.write (L.hdrBase + 4) 0
    Memory.write (L.hdrBase + 7) 0
    let args : CommitTopSwapArgs := ⟨S, D, tagS, m1S, m2S, posD, tbD⟩
    commitTopSwapBlk6Prog (L, args)
    commitTopSwapBranchProg (L, args)

private def commitTopSwapAbs (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (bp : BlockPoolState) : BlockPoolCell → ℕ
  | .hdr j => Function.update (Function.update (fun i => g₀ (.hdr i)) 4 0) 7 0 j
  | .bktMeta idx => updIf (bp.blkTag bp.topSwapSrc ≠ 0 ∧ bp.blkTag bp.topSwapSrc ≠ 1)
      (fun i => g₀ (.bktMeta i)) (L.bktStride * bp.blkMeta1 bp.topSwapSrc + 4) bp.topSwapDst idx
  | .slabOf idx => updIf (bp.blkTag bp.topSwapSrc = 1) (fun i => g₀ (.slabOf i))
      (bp.blkMeta1 bp.topSwapSrc * L.maxSlabs + bp.blkMeta2 bp.topSwapSrc) bp.topSwapDst idx
  | .tailRing idx => updIf (bp.blkTag bp.topSwapSrc ≠ 1)
      (Function.update (fun i => g₀ (.tailRing i))
        (6 * L.M * L.K + 2 * bp.blkMeta2 bp.topSwapDst + 1) bp.topSwapSrc)
      (6 * L.M * L.K + 2 * bp.blkMeta2 bp.topSwapSrc + 1) bp.topSwapDst idx
  | .blk idx =>
    let f := Function.update (Function.update (fun i => g₀ (.blk i)) (4 * bp.topSwapDst + 0)
      (bp.blkTag bp.topSwapSrc)) (4 * bp.topSwapSrc + 0) 0
    let f := Function.update (Function.update f (4 * bp.topSwapDst + 1)
      (bp.blkMeta1 bp.topSwapSrc)) (4 * bp.topSwapSrc + 1) (bp.blkMeta1 bp.topSwapDst)
    let f := Function.update (Function.update f (4 * bp.topSwapDst + 2)
      (bp.blkMeta2 bp.topSwapSrc)) (4 * bp.topSwapSrc + 2) (bp.blkMeta2 bp.topSwapDst)
    Function.update (updIf (bp.blkTag bp.topSwapSrc = 0) f (4 * bp.blkMeta1 bp.topSwapSrc + 3)
      bp.topSwapDst) (4 * bp.blkMeta1 bp.topSwapDst + 3) bp.topSwapSrc idx
  | .tailOwner idx => g₀ (.tailOwner idx)

private theorem commitTopSwap_branch_pre {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) :
    let S := bp.topSwapSrc
    let D := bp.topSwapDst
    L.Valid w ∧ Fits w S ∧ Fits w D ∧ bp.blkMeta1 D < L.maxBlks ∧ bp.blkMeta2 D < 8 * L.M ∧
    (bp.blkTag S = 0 → bp.blkMeta1 S < L.maxBlks ∧ bp.blkMeta2 S < 8 * L.M) ∧
    (bp.blkTag S = 1 → bp.blkMeta1 S < L.M ∧ bp.blkMeta2 S < L.maxSlabs) ∧
    (bp.blkTag S ≠ 0 → bp.blkTag S ≠ 1 → bp.blkMeta1 S < L.M ∧ bp.blkMeta2 S < 8 * L.M) := by
  have htv := hcv.topSwap_valid ha1
  have hBf := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have htb {P} (hP : P ≤ bp.bFull) (ht : bp.blkTag P = 0 ∨ bp.blkTag P = 2) :
      bp.blkMeta2 P < 8 * L.M :=
    hrep.M_eq ▸ (hcv.tbAlloc.tb_fwd _ hP ht).1.trans_le hcv.tbAlloc.tbHighWater_le_max
  have hur {P} (hP : P < bp.bFull) (ht : bp.blkTag P = 0) : bp.blkMeta1 P < L.maxBlks :=
    (hcv.unres_bwd _ hP ht).1.trans_le (hcv.unresLen_le_bFull.trans hBf.le)
  exact ⟨hval, (htv.2.1.trans hBf).trans hval.fits_maxBlks,
    (htv.2.2.1.trans hBf).trans hval.fits_maxBlks, hur htv.2.2.1 htv.2.2.2.1,
    htb htv.2.2.1.le (Or.inl htv.2.2.2.1),
    fun ht0 => ⟨hur htv.2.1 ht0, htb htv.2.1.le (Or.inl ht0)⟩,
    fun ht1 => let hs := hcv.slab_bwd _ htv.2.1 ht1
      ⟨hrep.M_eq ▸ hs.1, hrep.maxSlabs_eq ▸ hs.2.1.trans_le (hcv.bkt_bounds _ hs.1).1⟩,
    fun hn0 hn1 => let ht2 : bp.blkTag _ = 2 := by grind [hcv.blkTag_lt _ htv.2.1]
      ⟨hrep.M_eq ▸ (hcv.act_bwd _ htv.2.1 ht2).1, htb htv.2.1.le (Or.inr ht2)⟩⟩

private theorem commitTopSwap_rep_of_abs {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hwf₁ : Memory.WellFormed w t) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hcv' : bp.commitTopSwap.CoreValid) (ha1 : bp.topSwapAct = 1)
    (habs : (L.packedLayout hval).abs t.mem =
      commitTopSwapAbs L ((L.packedLayout hval).abs s₀.mem) bp) :
    BlockPoolRep L bp.commitTopSwap t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hf := hcv.commitTopSwap_fields_and_unres ha1
  have htv := hcv.topSwap_valid ha1
  have a₀ := hrep.to_absRep hval hwf₀ hcv
  have hne_pos (ht0 : bp.blkTag bp.topSwapSrc = 0)
      (heq : bp.blkMeta1 bp.topSwapSrc = bp.blkMeta1 bp.topSwapDst) :=
    htv.2.2.2.2 ((hcv.unres_bwd _ htv.2.1 ht0).2.symm.trans
      ((congrArg bp.unresStack heq).trans (hcv.unres_bwd _ htv.2.2.1 htv.2.2.2.1).2))
  have hBf : bp.commitTopSwap.bFull = bp.bFull := congrArg₂ Nat.div hf.nSide hf.K
  have hlive {u} (hu : bp.commitTopSwap.LiveTail u) : bp.LiveTail u := by
    simpa only [hf.M, hf.K, hf.r, hf.head, hf.tailRing, hf.actCode, LiveTail, actCur] using hu
  refine ⟨BlockPoolRep.of_absRep hval hwf₁ hcv' (hf.M.trans hrep.M_eq) (hf.K.trans hrep.K_eq)
      (hf.maxSlabs.trans hrep.maxSlabs_eq) (hf.nSide ▸ hrep.nSide_lt) (habs ▸ ?_),
    BktMetaOtherFrame.of_abs hval fun _ _ _ hs5 hslt => by
      rw [habs, commitTopSwapAbs, updIf_of_ne (bktMeta_slot_ne_other (by decide) hs5 hslt)]⟩
  constructor
  · intro j hj
    match j, hj, a₀.hdr j hj with
    | 0, _, h0 | 1, _, h0 | 2, _, h0 | 3, _, h0 | 4, _, h0 | 5, _, h0 | 6, _, h0 | 7, _, h0 =>
      dsimp only [commitTopSwapAbs, commitTopSwap, hdrVal] at h0 ⊢
      split_ifs <;> simp only [update_apply] <;> grind
  · intro b hb j hj h4
    have h0 := a₀.bktMeta b hb j hj fun h => congrFun hf.actCode b ▸ h4 h
    have (hn : ¬(b = bp.blkMeta1 bp.topSwapSrc ∧ j = 4)) :=
      bktMeta_idx_inj hval (by decide) hj (not_and_or.mp hn)
    match j, hj, h0, this with
    | 0, _, h0, _ | 1, _, h0, _ | 2, _, h0, _ | 3, _, h0, _ | 4, _, h0, _ =>
      dsimp only [commitTopSwapAbs, updIf, commitTopSwap, bktMetaVal] at h0 ⊢
      split_ifs <;> simp only [update_apply] <;> grind
  · intro b hb vp hvp
    have hvp0 : vp < bp.q b := congrFun hf.q b ▸ hvp
    have := a₀.bkt_slabOf b hb vp hvp0
    have (ht1 : bp.blkTag bp.topSwapSrc = 1)
        (hn : ¬(b = bp.blkMeta1 bp.topSwapSrc ∧ vp = bp.blkMeta2 bp.topSwapSrc)) :=
      let hs := hcv.slab_bwd _ htv.2.1 ht1
      slabOf_idx_inj (hrep.maxSlabs_eq ▸ hvp0.trans_le (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1)
        (hrep.maxSlabs_eq ▸ hs.2.1.trans_le (hcv.bkt_bounds _ hs.1).1) (not_and_or.mp hn)
    dsimp only [commitTopSwapAbs, updIf, commitTopSwap]
    split_ifs <;> simp only [update_apply] <;> grind
  · intro b hb k hk1 hk2
    have hmod := Nat.mod_lt (bp.head b + k) (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
    rw [congrFun hf.head b, congrFun hf.tailRing b, commitTopSwapAbs, Nat.add_assoc, Nat.add_assoc,
      updIf_of_ne (tailRing_slot_ne_tb hb hmod).symm,
      update_of_ne (tailRing_slot_ne_tb hb hmod).symm]
    exact a₀.bkt_tailRing b hb k
      (actCur_of_eq hf.K (congrFun hf.actCode b) ▸ hk1) (congrFun hf.r b ▸ hk2)
  all_goals
    intro x hx
    try have := a₀.tailOwnerBkt x (hlive hx)
    try have := a₀.tailOwnerRing x (hlive hx)
    try have := a₀.blkTag x (hBf ▸ hx)
    try have := a₀.blkMeta1 x (hBf ▸ hx)
    try have := a₀.blkMeta2 x (hBf ▸ hx)
    try have := a₀.unresStack x (hf.unresLen ▸ hx)
    try have := a₀.freeTbStack x (hf.freeTbTop ▸ hx)
    try (intro ht
         have h0 := (hf.blkMeta2 x).symm ▸ a₀.tbPhysBlk _ (by grind [htv.2.1, htv.2.2.1])
           (hf.blkTag x ▸ ht)
         generalize bp.commitTopSwap.blkMeta2 x = y at h0 ⊢)
    dsimp only [commitTopSwapAbs, updIf, commitTopSwap]
    split_ifs <;> simp only [update_apply] <;> grind

private theorem commitTopSwapAtProg_framedTriple {w S D : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hcv' : bp.commitTopSwap.CoreValid) (ha1 : bp.topSwapAct = 1)
    (hS : S = bp.topSwapSrc) (hD : D = bp.topSwapDst) :
    Memory.FramedTriple w s₀ (commitTopSwapAtProg (L, (S, D))) 52 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L bp.commitTopSwap t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  subst hS hD
  let S := bp.topSwapSrc
  let D := bp.topSwapDst
  have htv := hcv.topSwap_valid ha1
  have hBf := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  obtain ⟨h3p, _, _, h8Mp, _, _, hmaxp, _, _⟩ := ptr_bounds hval
  obtain ⟨_, _, _, hposD, htbD, ht0, ht1, ht2⟩ := commitTopSwap_branch_pre hval hrep hcv ha1
  have hposD' : bp.blkMeta1 D < L.maxBlks := hposD
  have hS_lt := (htv.2.1.trans hBf).trans_le hmaxp
  have hD_lt := (htv.2.2.1.trans hBf).trans_le hmaxp
  have rb {c₂ i v P} {p : ℕ → Memory.Prog Unit} (hi : i < 4 * L.maxBlks)
      (hv : readPacked L.blkBase L.ptrBits L.w s₀.mem i = v)
      (k : FramedTriple w s₀ (p v) c₂ L.footprint P) :=
    FramedTriple.call_eq (ft_rdBlk_eq hval hfr hi hv) (Set.empty_subset _) k
  have w1 {s S₁ cell v p f'} (h₁ : FramedTriple w s p 4 S₁ (WriteAbsPost L hval s cell v))
      (hS₁ : S₁ ⊆ _) (he : Function.update ((L.packedLayout hval).abs s.mem) cell v = f') :
      FramedTriple w s p 4 L.footprint (AbsPost L hval s f') :=
    (h₁.frame_mono hS₁).mono le_rfl fun _ _ ⟨r, f, hw, g⟩ => ⟨r, f, hw, g.trans he⟩
  have wblk {s c₂ i v p f f₂} (hf : L.inFrontier s.frontier) (hw : Memory.WellFormed w s)
      (g : (L.packedLayout hval).abs s.mem = f) (hi : i < 4 * L.maxBlks) (hv : v < 2 ^ L.ptrBits)
      (k : ∀ s', L.inFrontier s'.frontier → Memory.WellFormed w s' →
        (L.packedLayout hval).abs s'.mem = Function.update f (.blk i) v →
        FramedTriple w s' p c₂ L.footprint (AbsPost L hval s' f₂)) :=
    ft_abs_wr (ft_wrBlk_abs hval hw hf hi hv) g L.reg_sub_fp.2.2.2.2.1 .rfl fun _ f => k _ (f ▸ hf)
  have h0f := hval.arith_bounds.2.2.2.2.2.2.1
  simp only [commitTopSwapAtProg, commitTopSwapBlk6Prog, commitTopSwapBranchProg, bind_assoc]
  exact (rb (by omega) (hrep.blkTag S htv.2.1.le) <| rb (by omega) (hrep.blkMeta1 S htv.2.1) <|
    rb (by omega) (hrep.blkMeta2 S htv.2.1.le) <| rb (by omega) (hrep.blkMeta1 D htv.2.2.1) <|
    rb (by omega) (hrep.blkMeta2 D htv.2.2.1.le) <|
    ft_abs_wr (ft_wrHdr_abs hval hwf hfr (by decide) h0f) rfl L.reg_sub_fp.1 .rfl fun _ f₁ w₁ g₁ =>
    ft_abs_wr (ft_wrHdr_abs hval w₁ (f₁ ▸ hfr) (by decide) h0f) g₁ L.reg_sub_fp.1 .rfl
      fun _ f₂ w₂ g₂ =>
    wblk (f₂ ▸ f₁ ▸ hfr) w₂ g₂ (by omega) ((hcv.blkTag_lt _ htv.2.1).trans_le h3p) fun _ f₃ w₃ g₃ =>
    wblk f₃ w₃ g₃ (by omega) (Nat.two_pow_pos _) fun _ f₄ w₄ g₄ =>
    wblk f₄ w₄ g₄ (by omega) ((hrep.blkMeta1 _ htv.2.1).symm.trans_lt (readPacked_lt ..))
      fun _ f₅ w₅ g₅ =>
    wblk f₅ w₅ g₅ (by omega) (hposD.trans_le hmaxp) fun _ f₆ w₆ g₆ =>
    wblk f₆ w₆ g₆ (by omega) ((hrep.blkMeta2 _ htv.2.1.le).symm.trans_lt (readPacked_lt ..))
      fun _ f₇ w₇ g₇ =>
    wblk f₇ w₇ g₇ (by omega) (htbD.trans_le h8Mp) fun s₈ f₈ w₈ g₈ =>
    ft_abs_seq (f₁ := updIf (bp.blkTag S ≠ 0 ∧ bp.blkTag S ≠ 1) (updIf (bp.blkTag S = 1)
      (updIf (bp.blkTag S = 0) ((L.packedLayout hval).abs s₈.mem) (.blk (4 * bp.blkMeta1 S + 3)) D)
      (.slabOf (bp.blkMeta1 S * L.maxSlabs + bp.blkMeta2 S)) D)
      (.bktMeta (L.bktStride * bp.blkMeta1 S + 4)) D) (by
        split_ifs with h0 h1
        · have : bp.blkMeta1 S < L.maxBlks := (ht0 h0).1
          exact w1 (ft_wrBlk_abs hval w₈ f₈ (by omega) hD_lt) L.reg_sub_fp.2.2.2.2.1
            (by simp [updIf, h0, D])
        · exact w1 (ft_wrSlabOf_abs hval w₈ f₈ (slabOf_idx_lt (ht1 h1).1 (ht1 h1).2) hD_lt)
            L.reg_sub_fp.2.2.1 (by simp [updIf, h1, D])
        · exact w1 (ft_wrBktMeta_abs hval w₈ f₈ (bktMeta_idx_lt hval (ht2 h0 h1).1 (by decide))
            hD_lt) L.reg_sub_fp.2.1 (by simp [updIf, h0, h1, D]))
      .rfl .rfl fun _ f₉ w₉ g₉ =>
    wblk (f₉ ▸ f₈) w₉ g₉ (by omega) hS_lt fun _ f₁₀ w₁₀ g₁₀ =>
    ft_abs_wr (ft_wrTailRing_abs hval w₁₀ f₁₀ (tb_idx_lt htbD).2 hS_lt) g₁₀
      L.reg_sub_fp.2.2.2.1 .rfl fun s₁₁ f₁₁ w₁₁ g₁₁ => by
      have hfin {m} (hm : m = updIf (bp.blkTag S ≠ 1) ((L.packedLayout hval).abs s₁₁.mem)
          (.tailRing (6 * L.M * L.K + 2 * bp.blkMeta2 S + 1)) D) :
          m = commitTopSwapAbs L ((L.packedLayout hval).abs s₀.mem) bp :=
        funext fun c => by cases c <;> simp [hm, g₁₁, g₈, commitTopSwapAbs, S, D]
      split_ifs with hnt1
      · exact w1 (ft_wrTailRing_abs hval w₁₁ (f₁₁ ▸ f₁₀) (tb_idx_lt
          (if h0 : bp.blkTag S = 0 then (ht0 h0).2 else (ht2 h0 hnt1).2)).2 hD_lt)
          L.reg_sub_fp.2.2.2.1 (hfin (by simp [updIf, hnt1, D]))
      · exact FramedTriple.pure ⟨rfl, rfl, w₁₁, hfin (by simp [updIf, hnt1])⟩).mono (by decide)
    fun _ _ ⟨_, ft, hwt, habs⟩ =>
      ⟨trivial, ft, hwt, commitTopSwap_rep_of_abs hval hwf hwt hrep hcv hcv' ha1 habs⟩

private theorem realizesBounded_commitTopSwapAt :
    RealizesBounded .exact commitTopSwapAtProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := Unit))
      (fun w (L, (S, D)) s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧
        BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧ bp.topSwapAct = 1 ∧
        S = bp.topSwapSrc ∧ D = bp.topSwapDst) (fun _ _ => 0) := by
  realize [realizesBounded_rdBlkArr, realizesBounded_commitTopSwapBlk6,
    realizesBounded_commitTopSwapBranch] cases ⟨L, ⟨S, D⟩⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, ha1, rfl, rfl⟩ := h
    have htv := hcv.topSwap_valid ha1
    have : _ ∧ _ ∧ _ ∧ _ := ⟨hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt), hval.realize_bounds,
      (inFrontier_bounds hfr).1, hcv.blkTag_lt _ htv.2.1⟩
    obtain ⟨_, _, _, hposD, htbD, ht0, ht1, ht2⟩ := commitTopSwap_branch_pre hval hrep hcv ha1
    obtain ⟨h1, h2, h3, h4, h5⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ :=
      ⟨hrep.blkTag _ htv.2.1.le, hrep.blkMeta1 _ htv.2.1, hrep.blkMeta2 _ htv.2.1.le,
        hrep.blkMeta1 _ htv.2.2.1, hrep.blkMeta2 _ htv.2.2.1.le⟩
    dsimp only [rdBlkTag, rdBlkMeta1, rdBlkMeta2] at h1 h2 h3 h4 h5
    simp only [client_simps, h1, h2, h3, h4, h5] at *
    first | assumption | omega | fits

private def topSwapStepOneAtProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, (src, dst)) => do
    let cur ← Memory.read (L.hdrBase + 7)
    let sw := (src * L.K + cur, dst * L.K + cur)
    if cur + 1 < L.K then
      Memory.write (L.hdrBase + 7) (cur + 1)
      pure (1, sw)
    else
      commitTopSwapAtProg (L, (src, dst))
      pure (1, sw)

private theorem topSwapStepOneAtProg_framedTriple {w src dst : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) (hsrc : src = bp.topSwapSrc) (hdst : dst = bp.topSwapDst) :
    Memory.FramedTriple w s₀ (topSwapStepOneAtProg (L, (src, dst))) 53 L.footprint fun r t =>
      r = encOptSwap bp.topSwapStepOne.2 ∧ t.frontier = s₀.frontier ∧
      Memory.WellFormed w t ∧ BlockPoolRep L bp.topSwapStepOne.1 t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  subst hsrc hdst
  have hK := hrep.K_eq
  have hb := (inFrontier_bounds hfr).1
  unfold topSwapStepOneAtProg
  refine FramedTriple.read_bind (c := 52) (by omega) ?_
  rw [hrep.hdr_topSwapCur]
  dsimp only
  split_ifs with hmid
  · have hfit : Fits w (bp.topSwapCur + 1) := hmid.trans hval.fits_K
    have hm : Memory.Modifies L.hdrReg s₀
        ⟨Function.update s₀.mem (L.hdrBase + 7) (bp.topSwapCur + 1), s₀.frontier⟩ :=
      (Memory.Modifies.write ..).mono (Set.singleton_subset_iff.mpr ⟨by omega, by omega⟩)
    unfold topSwapStepOne
    rw [ite_eq_right (by omega : bp.topSwapAct ≠ 0), ite_eq_left (hK.symm ▸ hmid)]
    exact FramedTriple.write_bind_of_mem (c := 51) (by omega) hfit
      (L.reg_sub_fp.1 ⟨by omega, by omega⟩)
      (FramedTriple.pure ⟨by simp [encOptSwap, hK], rfl,
        ⟨hwf.frontier_fits, fun a => by grind [update_apply, hwf.mem_fits]⟩,
        BlockPoolRep.of_nonHdr_abs hval hcv hrep (fun _ _ => by grind [update_apply])
          (by grind [update_apply, hrep.hdr_topSwapAct])
          (by grind [update_apply, hrep.hdr_topSwapSrc])
          (by grind [update_apply, hrep.hdr_topSwapDst]) (by grind [update_apply])
          (fun c _ _ => L.abs_eq_of_modifies_disj hval hfr hm
            (by cases c <;> simp_all [cellReg, hval.disj_pairs])),
        BktMetaOtherFrame.of_modifies_disj hval hfr hval.disj_pairs.1.1 hm⟩)
  · unfold topSwapStepOne
    rw [ite_eq_right (by omega : bp.topSwapAct ≠ 0), ite_eq_right (fun h => hmid (hK ▸ h))]
    exact FramedTriple.call (commitTopSwapAtProg_framedTriple hval hwf hfr hrep hcv (by
      simpa only [topSwapStepOne, ite_eq_right (by omega : bp.topSwapAct ≠ 0),
        ite_eq_right (fun hm => hmid (hK ▸ hm))] using hcv.topSwapStepOne_spec.{0}.coreValid)
      ha1 rfl rfl) .rfl fun _ _ ⟨_, ft, hwt, hrep', hbmo⟩ _ =>
        FramedTriple.pure (c := 0) ⟨by simp [encOptSwap, hK], ft, hwt, hrep', hbmo⟩

private theorem realizesBounded_topSwapStepOneAt :
    RealizesBounded .exact topSwapStepOneAtProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w (L, (src, dst)) s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧
        BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧ bp.topSwapAct = 1 ∧
        src = bp.topSwapSrc ∧ dst = bp.topSwapDst) (fun _ _ => 0) := by
  realize [realizesBounded_commitTopSwapAt] cases ⟨L, ⟨src, dst⟩⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, ha1, rfl, rfl⟩ := h
    have htv := hcv.topSwap_valid ha1
    have : _ ∧ _ ∧ _ ∧ _ :=
      ⟨hval.realize_bounds, (inFrontier_bounds hfr).1, hrep.K_eq ▸ htv.1, bp.nSide_eq⟩
    try rw [hrep.hdr_topSwapCur] at *
    have hlt {x} (hx : x < bp.bFull) : x * L.K + bp.topSwapCur < 2 ^ w :=
      (hrep.K_eq ▸ (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hx htv.1).trans_le
        (by omega : bp.bFull * bp.K ≤ bp.nSide)).trans (hval.hwEq ▸ hrep.nSide_fits)
    first | exact hlt htv.2.1 | exact hlt htv.2.2.1 | omega | fits

private def topCleanActiveBranchProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, (P, tagP)) => do
    let src ← Memory.read (L.hdrBase + 5)
    let dst ← Memory.read (L.hdrBase + 6)
    if src = P ∨ dst = P ∨ tagP ≠ 0 then
      topSwapStepOneAtProg (L, (src, dst))
    else
      pure (0, (0, 0))

private def topCleanStartBranchProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, bFull) => do
    let P := bFull - 2
    let ulen ← Memory.read (L.hdrBase + 1)
    if 3 ≤ ulen then
      let idx ← findTopSwapIdxProg (L, (bFull, ulen))
      let D ← rdBlkArrProg (L, 4 * idx + 3)
      startTopSwapProg (L, (P, D))
      topSwapStepOneAtProg (L, (P, D))
    else
      pure (0, (0, 0))

private def topCleanBodyProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, bFull) => do
    let P := bFull - 2
    let act ← Memory.read (L.hdrBase + 4)
    let tagP ← rdBlkArrProg (L, 4 * P)
    if act = 1 then
      topCleanActiveBranchProg (L, (P, tagP))
    else if tagP = 0 then
      pure (0, (0, 0))
    else if tagP = 2 then
      let m1P ← rdBlkArrProg (L, 4 * P + 1)
      actStepOneProg (L, m1P)
    else
      topCleanStartBranchProg (L, bFull)

/-- Compiled metadata program for `BlockPoolState.topCleanOne` (`≤ 1` physical swap). -/
def topCleanOneMetaProg : BlockPoolLayout → Memory.Prog (ℕ × (ℕ × ℕ))
  | L => do
    let nSide ← readNSideProg L
    let bFull := nSide / L.K
    if bFull < 2 then
      pure (0, (0, 0))
    else
      topCleanBodyProg (L, bFull)

/-- WordRAM precondition for `realizesBounded_topCleanOneMeta`. -/
@[expose] def TopCleanOneMetaPre (w : ℕ) : BlockPoolLayout → Memory.State → Prop
  | L, s =>
    ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ ∀ b < bp.M, bp.bktCount b ≤ bp.maxSlabs * bp.K

/-- Framed triple for `topCleanOneMetaProg` (`Memory.Prog` memory cost `≤ 98`, frame
`L.footprint`). -/
theorem topCleanOneMetaProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hcap : ∀ b < bp.M, bp.bktCount b ≤ bp.maxSlabs * bp.K) :
    Memory.FramedTriple w s₀ (topCleanOneMetaProg L) 98 L.footprint fun r t' =>
      r = encOptSwap bp.topCleanOne.2 ∧ t'.frontier = s₀.frontier ∧
      Memory.WellFormed w t' ∧ BlockPoolRep L bp.topCleanOne.1 t'.mem ∧
      L.BktMetaOtherFrame s₀.mem t'.mem := by
  have hK := hrep.K_eq
  have hb := (inFrontier_bounds hfr).1
  have hnoop {c} (h : bp.topCleanOne = (bp, none)) :
      FramedTriple w s₀ (pure (0, (0, 0))) c L.footprint fun r t' =>
        r = encOptSwap bp.topCleanOne.2 ∧ t'.frontier = s₀.frontier ∧ Memory.WellFormed w t' ∧
        BlockPoolRep L bp.topCleanOne.1 t'.mem ∧ L.BktMetaOtherFrame s₀.mem t'.mem :=
    h ▸ FramedTriple.pure ⟨rfl, rfl, hwf, hrep, BktMetaOtherFrame.refl L _⟩
  unfold topCleanOneMetaProg
  refine FramedTriple.call_eq (c₂ := 97)
    (readNSideProg_framedTriple (s₀ := s₀) (L := L) (w := w) (by omega)) (Set.empty_subset _) ?_
  simp only [hrep.hdr_nSide₀, show bp.nSide / L.K = bp.bFull by rw [bFull, hK]]
  split_ifs with hlt2
  · exact hnoop (by simp only [topCleanOne, hlt2, ↓reduceIte])
  have hBf := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  set P := bp.bFull - 2
  unfold topCleanBodyProg
  refine FramedTriple.read_bind (c := 96) (by omega) ?_
  rw [hrep.hdr_topSwapAct]
  refine FramedTriple.call_eq (c₂ := 94) (ft_rdBlk_eq hval hfr (by omega)
    (hrep.blkTag P (by omega))) (Set.empty_subset _) ?_
  split_ifs with ha1 ht0 ht2
  · unfold topCleanActiveBranchProg
    refine FramedTriple.read_bind (c := 93) (by omega)
      (FramedTriple.read_bind (c := 92) (by omega) ?_)
    rw [hrep.hdr_topSwapSrc, hrep.hdr_topSwapDst]
    split_ifs with hc
    · exact (topSwapStepOneAtProg_framedTriple hval hwf hfr hrep hcv ha1 rfl rfl).mono (by decide)
        fun _ _ h => by simpa only [topCleanOne, P, hlt2, ha1, hc, ↓reduceIte] using h
    · exact hnoop (by simp only [topCleanOne, P, hlt2, ha1, hc, ↓reduceIte])
  · exact hnoop (by simp only [topCleanOne, P, hlt2, ha1, ht0, ↓reduceIte])
  · have hac := hcv.act_bwd P (by omega) ht2
    exact FramedTriple.call_eq (c₂ := 92) (ft_rdBlk_eq hval hfr (by omega)
      (hrep.blkMeta1 P (by omega))) (Set.empty_subset _)
      ((actStepOneProg_framedTriple hval hwf hfr hrep hcv (hrep.M_eq ▸ hac.1) fun hcK =>
          hrep.maxSlabs_eq ▸ hcv.prom_q_lt_of_bktCount_le hac.1 (hcap _ hac.1)
            (Or.inr (hK ▸ hcK))).mono le_rfl
        fun _ _ h => by simpa [topCleanOne, P, hlt2, ha1, ht0, ht2] using h)
  · unfold topCleanStartBranchProg
    refine FramedTriple.read_bind (c := 93) (by omega) ?_
    rw [hrep.hdr_unresLen]
    split_ifs with h3
    · have hs := hcv.topClean_startSwap_spec (by omega) ha1 ht0 ht2 h3
      have := hs.idx_lt.trans_le (hcv.unresLen_le_bFull.trans hBf.le)
      exact FramedTriple.call_eq (c₂ := 89) (findTopSwapIdxProg_framedTriple hval hfr hrep hcv h3)
        (Set.empty_subset _) (FramedTriple.call_eq (c₂ := 87) (ft_rdBlk_eq hval hfr (by omega)
          (hrep.unresStack _ hs.idx_lt)) (Set.empty_subset _)
          (FramedTriple.call (c₂ := 83) (startTopSwapProg_framedTriple hval hwf hfr hrep hcv
            (by omega) (hs.dst_lt.trans hBf)) L.reg_sub_fp.1
            fun _ _ ⟨_, f₁, hw₁, hrep₁, hbmo₁⟩ _ =>
            (topSwapStepOneAtProg_framedTriple hval hw₁ (f₁ ▸ hfr) hrep₁ hs.coreValid rfl rfl
              rfl).mono (by decide) fun _ _ ⟨hr, ft, hwt, hrep₂, hbmo₂⟩ =>
                hs.topCleanOne_eq ▸ ⟨hr, ft.trans f₁, hwt, hrep₂, hbmo₁.trans hbmo₂⟩))
    · exact hnoop (by simp only [topCleanOne, P, hlt2, ha1, ht0, ht2, h3, ↓reduceIte])

private theorem realizesBounded_topCleanActiveBranch :
    RealizesBounded .exact topCleanActiveBranchProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w (L, (P, tagP)) s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧
        BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧ bp.topSwapAct = 1 ∧
        P = bp.bFull - 2 ∧ tagP = bp.blkTag P ∧ ¬bp.bFull < 2)
      (fun _ _ => 0) := by
  realize [realizesBounded_topSwapStepOneAt] cases ⟨L, ⟨P, tagP⟩⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, ha1, rfl, rfl, hge2⟩ := h
    have := And.intro hval.realize_bounds (inFrontier_bounds hfr).1
    try simp only [hrep.hdr_topSwapSrc, hrep.hdr_topSwapDst] at *
    first | exact ⟨bp, hval, hfr, hrep, hcv, ha1, rfl, rfl⟩ | omega | fits

private theorem realizesBounded_topCleanStartBranch :
    RealizesBounded .exact topCleanStartBranchProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w (L, bFull) s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧
        BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧ ¬bp.bFull < 2 ∧ bp.topSwapAct ≠ 1 ∧
        bp.blkTag (bp.bFull - 2) ≠ 0 ∧ bp.blkTag (bp.bFull - 2) ≠ 2 ∧ bFull = bp.bFull)
      (fun _ _ => 0) := by
  realize [realizesBounded_findTopSwapIdx, realizesBounded_rdBlkArr,
    realizesBounded_startTopSwap, realizesBounded_topSwapStepOneAt] cases ⟨L, bFull⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hge2, ha1, ht0, ht2, rfl⟩ := h
    have hBf := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
    have := And.intro hval.realize_bounds (inFrontier_bounds hfr).1
    try simp only [hrep.hdr_unresLen] at *
    first
    | exact hval | omega | fits | exact hrep.hdr_unresLen ▸ hmem.mem_fits _
    | (have hs := hcv.topClean_startSwap_spec (by omega) ha1 ht0 ht2 (by omega)
       obtain ⟨_, _, _, hidx_r, hidx_s⟩ := framedTriple_iff_realization.mp
         (findTopSwapIdxProg_framedTriple hval hfr hrep hcv (by omega))
       have hD := hrep.unresStack _ hs.idx_lt
       dsimp only [rdUnresStack] at hD
       simp only [client_simps, hidx_s, hidx_r, hD] at *
       have : _ ∧ _ ∧ _ := ⟨hcv.unresLen_le_bFull, hs.idx_lt, hs.dst_lt⟩
       first
       | omega | fits
       | (have hft := framedTriple_iff_realization.mp (startTopSwapProg_framedTriple hval hmem hfr
            hrep hcv (by omega : bp.bFull - 2 < L.maxBlks) (hs.dst_lt.trans hBf))
          exact ⟨_, hval, hft.2.2.2.2.1 ▸ hfr, hft.2.2.2.2.2.2.1, hs.coreValid, rfl, rfl, rfl⟩))

private theorem realizesBounded_topCleanBody :
    RealizesBounded .exact topCleanBodyProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w (L, bFull) s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧
        BlockPoolRep L bp s.mem ∧ bp.CoreValid ∧
        (∀ b < bp.M, bp.bktCount b ≤ bp.maxSlabs * bp.K) ∧ bFull = bp.bFull ∧ ¬bp.bFull < 2)
      (fun _ _ => 0) := by
  realize [realizesBounded_rdBlkArr, realizesBounded_topCleanActiveBranch,
    realizesBounded_actStepOne, realizesBounded_topCleanStartBranch] cases ⟨L, bFull⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hcap, rfl, hge2⟩ := h
    have hK := hrep.K_eq
    have : _ ∧ _ ∧ _ := ⟨hval.realize_bounds, (inFrontier_bounds hfr).1,
      hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)⟩
    have hP_lt : bp.bFull - 2 < bp.bFull := by omega
    obtain ⟨h1, h2⟩ : _ ∧ _ := ⟨hrep.blkTag _ hP_lt.le, hrep.blkMeta1 _ hP_lt⟩
    dsimp only [rdBlkTag, rdBlkMeta1] at h1 h2
    simp only [client_simps, hrep.hdr_topSwapAct, h1, h2] at *
    first
    | exact hval | omega | fits
    | exact ⟨bp, hval, hfr, hrep, hcv, ‹_›, rfl, rfl, hge2⟩
    | exact ⟨bp, hval, hfr, hrep, hcv, hge2, ‹_›, ‹_›, ‹_›, rfl⟩
    | (have hac := hcv.act_bwd _ hP_lt ‹_›
       exact ⟨bp, hval, hfr, hrep, hcv, hrep.M_eq ▸ hac.1, fun hcK =>
         hrep.maxSlabs_eq ▸ hcv.prom_q_lt_of_bktCount_le hac.1 (hcap _ hac.1) (Or.inr (hK ▸ hcK))⟩)

/-- Exact bounded realization for `topCleanOneMetaProg`. -/
theorem realizesBounded_topCleanOneMeta :
    RealizesBounded .exact topCleanOneMetaProg
      (WordEncoding.encode (α := BlockPoolLayout))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      TopCleanOneMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_readNSide, realizesBounded_topCleanBody]
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hcap⟩ := h
    have hK := hrep.K_eq
    obtain ⟨_, _, _, hns_r, hns_s⟩ := framedTriple_iff_realization.mp (readNSideProg_framedTriple
      (w := 0) ((by omega : d.hdrBase < d.hdrBase + 8).trans_le (inFrontier_bounds hfr).1))
    simp only [hns_s, hns_r, hrep.hdr_nSide₀] at *
    have : _ ∧ _ := ⟨hval.realize_bounds, (show bp.nSide / d.K = bp.bFull by rw [bFull, hK]) ▸
      hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)⟩
    first
    | omega | fits
    | exact ⟨bp, hval, hfr, hrep, hcv, hcap, by rw [bFull, hK],
        by simpa only [bFull, ← hK] using ‹¬bp.nSide / d.K < 2›⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
