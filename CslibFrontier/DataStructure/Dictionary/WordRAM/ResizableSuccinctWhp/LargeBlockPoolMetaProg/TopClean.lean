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
import CslibFrontier.Foundations.Logic.Function.UpdateKernel
import CslibFrontier.Tactic.WramOmega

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
open BlockPoolCell (updIf)
open scoped BlockPoolCell

private theorem findTopSwapIdx_of_cases (bp : BlockPoolState) :
    let g := fun i => i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull
    (if g 0 then 0 else if g 1 then 1 else 2) = bp.findTopSwapIdx := by
  intro g
  split_ifs with h0 h1
  · exact (bp.findTopSwapIdx_eq_of_first (by decide) h0 (by omega)).symm
  · exact (bp.findTopSwapIdx_eq_of_first (by decide) h1 fun j hj =>
      match j, hj with | 0, _ => h0).symm
  · by_cases h2 : g 2
    · exact (bp.findTopSwapIdx_eq_of_first (by decide) h2 fun j hj =>
        match j, hj with | 0, _ => h0 | 1, _ => h1).symm
    · exact (bp.findTopSwapIdx_eq_fallback fun j hj =>
        match j, hj with | 0, _ => h0 | 1, _ => h1 | 2, _ => h2).symm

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
  have hiff : ∀ i, (i < bp.unresLen ∧ 3 ≤ bp.bFull ∧ bp.unresStack i ≤ bp.bFull - 3) ↔
      (i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull) := fun _ => by omega
  unfold findTopSwapIdxProg
  framed_triple
  · rename_i h0
    exact ⟨by rw [← findTopSwapIdx_of_cases bp, ite_eq_left ((hiff 0).mp h0)], rfl⟩
  · rename_i h0 h1
    exact ⟨by rw [← findTopSwapIdx_of_cases bp, ite_eq_right (mt (hiff 0).mpr h0),
      ite_eq_left ((hiff 1).mp h1)], rfl⟩
  · rename_i h0 h1
    exact ⟨by rw [← findTopSwapIdx_of_cases bp, ite_eq_right (mt (hiff 0).mpr h0),
      ite_eq_right (mt (hiff 1).mpr h1)], rfl⟩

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
    have := hval.bounds_for_omega
    have := hval.arith_bounds
    try simp only [client_simps] at *
    have h0 : Fits w (readPacked L.blkBase L.ptrBits L.w s.mem 3) := hval.fits_readPacked_ptr
    have h1 : Fits w (readPacked L.blkBase L.ptrBits L.w s.mem 7) := hval.fits_readPacked_ptr
    have := hval.hfitBlk
    first | exact hval | omega | wram_omega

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
  unfold startTopSwapProg
  refine (ft_abs_wr (c₂ := 3) (ft_wrHdr_abs hval hwf hfr (by decide)
      hval.arith_bounds.2.2.2.2.2.2.2) rfl Set.Subset.rfl Set.Subset.rfl fun _ f₁ hw₁ g₁ =>
    ft_abs_wr (c₂ := 2) (ft_wrHdr_abs hval hw₁ (f₁ ▸ hfr) (by decide) (hS.trans hval.fits_maxBlks))
      g₁ Set.Subset.rfl Set.Subset.rfl fun _ f₂ hw₂ g₂ =>
    ft_abs_wr (c₂ := 1) (ft_wrHdr_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr) (by decide)
      (hD.trans hval.fits_maxBlks)) g₂ Set.Subset.rfl Set.Subset.rfl fun _ f₃ hw₃ g₃ =>
    ft_wr_on (ft_wrHdr_abs hval hw₃ (f₃ ▸ f₂ ▸ f₁ ▸ hfr) (by decide)
      hval.arith_bounds.2.2.2.2.2.2.1) g₃).mono le_rfl fun _ t ⟨_, ft, hwt, habs⟩ => by
    have hh : ∀ j < 8, t.mem (L.hdrBase + j) = (L.packedLayout hval).abs t.mem (.hdr j) :=
      fun j hj => (L.abs_hdr hval hj (hval.hwEq ▸ hwt.mem_fits _)).symm
    exact ⟨rfl, ft, hwt,
      BlockPoolRep.of_nonHdr_abs hval hcv hrep
        (fun j hj => by
          simp [hh j (by omega), habs, show j ≠ 4 by omega, show j ≠ 5 by omega,
            show j ≠ 6 by omega, show j ≠ 7 by omega,
            L.abs_hdr (j := j) hval (by omega) (hval.hwEq ▸ hwf.mem_fits _)])
        (by simp [hh 4 (by decide), habs]) (by simp [hh 5 (by decide), habs])
        (by simp [hh 6 (by decide), habs]) (by simp [hh 7 (by decide), habs])
        (fun c hc _ => by simp [habs, hc 4, hc 5, hc 6, hc 7]),
      BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun _ _ _ _ _ => by simp [habs]⟩

private theorem realizesBounded_startTopSwap :
    RealizesBounded .exact startTopSwapProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (S, D)) s => L.Valid w ∧ L.inFrontier s.frontier ∧ Fits w S ∧ Fits w D)
      (fun _ _ => 0) := by
  realize cases ⟨L, ⟨S, D⟩⟩
  all_goals
    obtain ⟨hval, hfr, hS, hD⟩ := h
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have := hval.realize_bounds
    wram_omega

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

private theorem update_map_eq {α : Type} [DecidableEq α] {f : ℕ → ℕ} {g : α → ℕ}
    {c : ℕ → α} (hc : Function.Injective c) {a v x : ℕ} (h : x ≠ a → g (c x) = f x) :
    Function.update g (c a) v (c x) = Function.update f a v x := by
  by_cases hx : x = a
  · simp [hx]
  · rw [Function.update_of_ne (fun e => hx (hc e)), Function.update_of_ne hx, h hx]

private theorem updIf_map_eq {α : Type} [DecidableEq α] {p : Prop} [Decidable p]
    {f : ℕ → ℕ} {g : α → ℕ} {c : ℕ → α} (hc : Function.Injective c) {a v x : ℕ}
    (h : (p → x ≠ a) → g (c x) = f x) : updIf p g (c a) v (c x) = updIf p f a v x := by
  unfold updIf
  split_ifs with hp
  · exact update_map_eq hc fun hne => h fun _ => hne
  · exact h fun h' => absurd h' hp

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
    have := hval.bounds_for_omega
    have := hval.arith_bounds
    first | omega | wram_omega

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
    have := hval.bounds_for_omega
    have := hval.arith_bounds
    have htc := hval.fits_tailRingCap
    have hm2_of_ne1 : a.tagS ≠ 1 → a.m2S < 8 * L.M := fun h1 =>
      if h0 : a.tagS = 0 then (ht0 h0).2 else (ht2 h0 h1).2
    try (have h0 := ht0 (by assumption))
    try (have h1' := ht1 (by assumption))
    try (have h2' := ht2 (by assumption) (by assumption))
    first
    | exact BlockPoolLayout.slabOf_idx_lt h1'.1 h1'.2
    | exact (BlockPoolLayout.slabOf_idx_lt h1'.1 h1'.2).trans hval.hfitSlabOf
    | exact BlockPoolLayout.bktMeta_idx_lt hval h2'.1 (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval h2'.1 (by omega)
    | exact (BlockPoolLayout.tb_idx_lt htbD).2
    | exact (BlockPoolLayout.tb_idx_lt htbD).2.trans htc
    | exact (BlockPoolLayout.tb_idx_lt (hm2_of_ne1 (by assumption))).2
    | exact (BlockPoolLayout.tb_idx_lt (hm2_of_ne1 (by assumption))).2.trans htc
    | omega | wram_omega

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
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have htb : ∀ {P}, P ≤ bp.bFull → (bp.blkTag P = 0 ∨ bp.blkTag P = 2) → bp.blkMeta2 P < 8 * L.M :=
    fun hP ht => hrep.M_eq ▸ (hcv.tbAlloc.tb_fwd _ hP ht).1.trans_le hcv.tbAlloc.tbHighWater_le_max
  have hur : ∀ {P}, P < bp.bFull → bp.blkTag P = 0 → bp.blkMeta1 P < L.maxBlks := fun hP ht =>
    (hcv.unres_bwd _ hP ht).1.trans_le (hcv.unresLen_le_bFull.trans hBf_lt.le)
  refine ⟨hval, (htv.2.1.trans hBf_lt).trans hval.fits_maxBlks,
    (htv.2.2.1.trans hBf_lt).trans hval.fits_maxBlks, hur htv.2.2.1 htv.2.2.2.1,
    htb htv.2.2.1.le (Or.inl htv.2.2.2.1),
    fun ht0 => ⟨hur htv.2.1 ht0, htb htv.2.1.le (Or.inl ht0)⟩,
    fun ht1 => let hs := hcv.slab_bwd _ htv.2.1 ht1
      ⟨hrep.M_eq ▸ hs.1, hrep.maxSlabs_eq ▸ hs.2.1.trans_le (hcv.bkt_bounds _ hs.1).1⟩,
    fun hn0 hn1 =>
      let ht2 : bp.blkTag bp.topSwapSrc = 2 := by
        have := hcv.blkTag_lt _ htv.2.1
        omega
      ⟨hrep.M_eq ▸ (hcv.act_bwd _ htv.2.1 ht2).1, htb htv.2.1.le (Or.inr ht2)⟩⟩

private theorem commitTopSwap_rep_of_abs {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hwf₁ : Memory.WellFormed w t) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1)
    (habs : (L.packedLayout hval).abs t.mem =
      commitTopSwapAbs L ((L.packedLayout hval).abs s₀.mem) bp) :
    BlockPoolRep L bp.commitTopSwap t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  let S := bp.topSwapSrc
  let D := bp.topSwapDst
  have hf := hcv.commitTopSwap_fields_and_unres ha1
  have htv := hcv.topSwap_valid ha1
  have a₀ := hrep.to_absRep hval hwf₀ hcv
  have hne_pos : bp.blkTag S = 0 → bp.blkMeta1 S ≠ bp.blkMeta1 D := fun ht0 heq =>
    htv.2.2.2.2 ((hcv.unres_bwd _ htv.2.1 ht0).2.symm.trans
      ((congrArg bp.unresStack heq).trans (hcv.unres_bwd _ htv.2.2.1 htv.2.2.2.1).2))
  obtain ⟨hSrc', hDst', hCur', hAct', hUnres', hTb', hSlab'⟩ :
      bp.commitTopSwap.topSwapSrc = S ∧ bp.commitTopSwap.topSwapDst = D ∧
      bp.commitTopSwap.topSwapCur = 0 ∧
      bp.commitTopSwap.actBlk = updIf (bp.blkTag S ≠ 0 ∧ bp.blkTag S ≠ 1) bp.actBlk
        (bp.blkMeta1 S) D ∧
      bp.commitTopSwap.unresStack = Function.update
        (updIf (bp.blkTag S = 0) bp.unresStack (bp.blkMeta1 S) D) (bp.blkMeta1 D) S ∧
      bp.commitTopSwap.tbPhysBlk = updIf (bp.blkTag S ≠ 1)
        (Function.update bp.tbPhysBlk (bp.blkMeta2 D) S) (bp.blkMeta2 S) D ∧
      bp.commitTopSwap.slabOf = (if bp.blkTag S = 1 then Function.update bp.slabOf (bp.blkMeta1 S)
        (Function.update (bp.slabOf (bp.blkMeta1 S)) (bp.blkMeta2 S) D) else bp.slabOf) := by
    dsimp only [BlockPoolState.commitTopSwap, updIf]
    by_cases h0 : bp.blkTag S = 0
    · simp [S, D, h0, Function.update_comm (hne_pos h0).symm]
    · by_cases h1 : bp.blkTag S = 1
      · simp [S, D, h1]
      · simp [S, D, h0, h1]
  have swapUpd {g : ℕ → ℕ} (f : ℕ → ℕ) (h : ∀ P, g P = f (Equiv.swap S D P)) :
      g = Function.update (Function.update f D (f S)) S (f D) :=
    funext fun P => (h P).trans (congrFun (Equiv.comp_swap_eq_update S D f) P)
  have hTag' := htv.2.2.2.1 ▸ swapUpd bp.blkTag hf.blkTag
  have hM1' := swapUpd bp.blkMeta1 hf.blkMeta1
  have hM2' := swapUpd bp.blkMeta2 hf.blkMeta2
  have hinj4 (o : ℕ) : Function.Injective (fun P => 4 * P + o) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_right_cancel h)
  have hinjTb : Function.Injective (fun x => 6 * L.M * L.K + 2 * x + 1) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left (by decide) (Nat.add_left_cancel (Nat.add_right_cancel h))
  have hBf : bp.commitTopSwap.bFull = bp.bFull := congrArg₂ Nat.div hf.nSide hf.K
  have hinjBm : Function.Injective (fun b => L.bktStride * b + 4) := fun _ _ h =>
    Nat.eq_of_mul_eq_mul_left (lt_of_lt_of_le (by decide) hval.hbktStride) (Nat.add_right_cancel h)
  have skip2 {f : ℕ → ℕ} {a b v₁ v₂ x o₁ o₂} (h : o₁ < 4 ∧ o₂ < 4 ∧ o₁ ≠ o₂ := by decide) :
      Function.update (Function.update f (4 * a + o₂) v₁) (4 * b + o₂) v₂ (4 * x + o₁) =
        f (4 * x + o₁) := by
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  have skip3 {p} [Decidable p] {f : ℕ → ℕ} {a b v₁ v₂ x o} (h : o < 3 := by decide) :
      Function.update (updIf p f (4 * a + 3) v₁) (4 * b + 3) v₂ (4 * x + o) = f (4 * x + o) := by
    rw [Function.update_of_ne (by omega), BlockPoolCell.updIf_of_ne (by omega)]
  have hcur : ∀ b', bp.commitTopSwap.actCur b' = bp.actCur b' := fun b' =>
    BlockPoolState.actCur_of_eq hf.K (congrFun hf.actCode b')
  have hlive : ∀ {u}, bp.commitTopSwap.LiveTail u → bp.LiveTail u := fun hu => by
    simpa only [hf.M, hf.K, hf.r, hf.head, hf.tailRing, hf.actCode,
      BlockPoolState.LiveTail, BlockPoolState.actCur] using hu
  refine ⟨BlockPoolRep.of_absRep hval hwf₁ (hcv.commitTopSwap_coreValid ha1)
      (hf.M.trans hrep.M_eq) (hf.K.trans hrep.K_eq) (hf.maxSlabs.trans hrep.maxSlabs_eq)
      (hf.nSide ▸ hrep.nSide_lt)
      { hdr := fun j hj => match j, hj, a₀.hdr j hj with
          | 4, _, _ => by simp [habs, commitTopSwapAbs, BlockPoolState.hdrVal, hf.topSwapAct]
          | 7, _, _ => by simp [habs, commitTopSwapAbs, BlockPoolState.hdrVal, hCur']
          | 0, _, h0 | 1, _, h0 | 2, _, h0 | 3, _, h0 | 5, _, h0 | 6, _, h0 => by
            simpa [habs, commitTopSwapAbs, BlockPoolState.hdrVal, hf.nSide, hf.unresLen,
              hf.tbHighWater, hf.freeTbTop, hSrc', hDst'] using h0
        bktMeta := fun b hb j hj h4 => by
          rw [habs, commitTopSwapAbs]
          match j, hj, h4 with
          | 4, _, hac =>
            rw [BlockPoolState.bktMetaVal, hAct']
            exact updIf_map_eq hinjBm fun _ => a₀.bktMeta b hb 4 (by decide)
              fun _ => (congrFun hf.actCode b) ▸ hac rfl
          | 0, _, _ | 1, _, _ | 2, _, _ | 3, _, _ =>
            rw [BlockPoolCell.updIf_of_ne (BlockPoolLayout.bktMeta_idx_inj hval (j := 4)
              (by decide) (by decide) (Or.inr (by decide)))]
            exact (a₀.bktMeta b hb _ (by decide) (fun h => absurd h (by decide))).trans
              (by simp only [BlockPoolState.bktMetaVal, hf.q, hf.r, hf.head, hf.actCode])
        bkt_slabOf := fun b hb vp hvp => by
          have hvp0 : vp < bp.q b := (congrFun hf.q b) ▸ hvp
          have hvpm := hrep.maxSlabs_eq ▸ hvp0.trans_le (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1
          rw [habs, commitTopSwapAbs, hSlab']
          by_cases ht1 : bp.blkTag S = 1
          · have hm2p := hrep.maxSlabs_eq ▸ (hcv.slab_bwd _ htv.2.1 ht1).2.1.trans_le
              (hcv.bkt_bounds _ (hcv.slab_bwd _ htv.2.1 ht1).1).1
            by_cases hm : b = bp.blkMeta1 S ∧ vp = bp.blkMeta2 S
            · simp [S, D, updIf, ht1, hm.1, hm.2]
            · rw [updIf, ite_eq_left ht1, ite_eq_left ht1,
                Function.update_of_ne (BlockPoolLayout.slabOf_idx_inj hvpm hm2p (not_and_or.mp hm)),
                a₀.bkt_slabOf b hb vp hvp0, Function.update_update_apply_of_ne hm]
          · simp [S, updIf, ht1, a₀.bkt_slabOf b hb vp hvp0]
        bkt_tailRing := fun b hb k hk1 hk2 => by
          have hne : ∀ x, b * (6 * L.K) + (bp.head b + k) % (6 * L.K) ≠ 6 * L.M * L.K + 2 * x + 1 :=
            fun x h => BlockPoolLayout.tailRing_slot_ne_tb (i := 2 * x + 1) hb
              (Nat.mod_lt _ (Nat.mul_pos (by decide : 0 < 6) hval.K_pos))
              ((Nat.add_assoc ..).symm.trans h.symm)
          rw [habs, commitTopSwapAbs, congrFun hf.head b, BlockPoolCell.updIf_of_ne (hne _),
            Function.update_of_ne (hne _), congrFun hf.tailRing b]
          exact a₀.bkt_tailRing b hb k (hcur b ▸ hk1) ((congrFun hf.r b) ▸ hk2)
        blkTag := fun P hP => by
          rw [habs, ← Nat.add_zero (4 * P), commitTopSwapAbs, hTag', skip3, skip2, skip2]
          exact update_map_eq (hinj4 0) fun _ => update_map_eq (hinj4 0) fun _ =>
            a₀.blkTag P (hBf ▸ hP)
        blkMeta1 := fun P hPlt => by
          rw [habs, commitTopSwapAbs, hM1', skip3, skip2]
          exact update_map_eq (hinj4 1) fun _ => update_map_eq (hinj4 1) fun _ =>
            Eq.trans skip2 (a₀.blkMeta1 P (hBf ▸ hPlt))
        blkMeta2 := fun P hP => by
          rw [habs, commitTopSwapAbs, hM2', skip3]
          exact update_map_eq (hinj4 2) fun _ => update_map_eq (hinj4 2) fun _ =>
            Eq.trans skip2 (Eq.trans skip2 (a₀.blkMeta2 P (hBf ▸ hP)))
        unresStack := fun i hi => by
          rw [habs, commitTopSwapAbs, hUnres']
          exact update_map_eq (hinj4 3) fun _ => updIf_map_eq (hinj4 3) fun _ =>
            Eq.trans skip2 (Eq.trans skip2 (Eq.trans skip2 (a₀.unresStack i (hf.unresLen ▸ hi))))
        freeTbStack := fun i hi => by
          rw [habs, commitTopSwapAbs, BlockPoolCell.updIf_of_ne (by omega),
            Function.update_of_ne (by omega), congrFun hf.freeTbStack i]
          exact a₀.freeTbStack i (hf.freeTbTop ▸ hi)
        tbPhysBlk := fun P hP ht => by
          have hQ_le : Equiv.swap S D P ≤ bp.bFull := by
            rw [Equiv.swap_apply_def]
            split_ifs <;> first | exact htv.2.1.le | exact htv.2.2.1.le | exact hBf ▸ hP
          rw [habs, commitTopSwapAbs, hTb']
          exact updIf_map_eq hinjTb fun _ => update_map_eq hinjTb fun _ =>
            (hf.blkMeta2 P).symm ▸ a₀.tbPhysBlk _ hQ_le (hf.blkTag P ▸ ht)
        tailOwnerBkt := fun u hu =>
          (congrFun habs (.tailOwner (2 * u))).trans
            ((a₀.tailOwnerBkt u (hlive hu)).trans (congrFun hf.tailOwnerBkt u).symm)
        tailOwnerRing := fun u hu =>
          (congrFun habs (.tailOwner (2 * u + 1))).trans
            ((a₀.tailOwnerRing u (hlive hu)).trans (congrFun hf.tailOwnerRing u).symm) },
    BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun _ _ _ hs5 hslt => by
      rw [habs, commitTopSwapAbs,
        BlockPoolCell.updIf_of_ne (BlockPoolLayout.bktMeta_slot_ne_other (by decide) hs5 hslt)]⟩

private theorem commitTopSwapAtProg_framedTriple {w S D : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (ha1 : bp.topSwapAct = 1) (hS : S = bp.topSwapSrc) (hD : D = bp.topSwapDst) :
    Memory.FramedTriple w s₀ (commitTopSwapAtProg (L, (S, D))) 52 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L bp.commitTopSwap t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have htv := hcv.topSwap_valid ha1
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  obtain ⟨h3p, _, _, h8Mp, _, _, hmaxp, _, _⟩ := ptr_bounds hval
  obtain ⟨_, _, _, hposD, htbD, ht0, ht1, ht2⟩ := commitTopSwap_branch_pre hval hrep hcv ha1
  simp only [← hS, ← hD] at htv hposD htbD ht0 ht1 ht2
  have hS_lt := (htv.2.1.trans hBf_lt).trans_le hmaxp
  have hD_lt := (htv.2.2.1.trans hBf_lt).trans_le hmaxp
  have hr1 := ft_rdBlk_eq hval hfr (by omega) (hrep.blkTag S htv.2.1.le)
  have hr2 := ft_rdBlk_eq hval hfr (by omega) (hrep.blkMeta1 S htv.2.1)
  have hr3 := ft_rdBlk_eq hval hfr (by omega) (hrep.blkMeta2 S htv.2.1.le)
  have hr4 := ft_rdBlk_eq hval hfr (by omega) (hrep.blkMeta1 D htv.2.2.1)
  have hr5 := ft_rdBlk_eq hval hfr (by omega) (hrep.blkMeta2 D htv.2.2.1.le)
  have wr2 {s i₁ i₂ v₁ v₂} (hws : Memory.WellFormed w s) (hfs : L.inFrontier s.frontier)
      (hi₁ : i₁ < 4 * L.maxBlks) (hi₂ : i₂ < 4 * L.maxBlks)
      (hv₁ : v₁ < 2 ^ L.ptrBits) (hv₂ : v₂ < 2 ^ L.ptrBits) :=
    ft_abs_wr (ft_wrBlk_abs hval hws hfs hi₁ hv₁) rfl Set.Subset.rfl Set.Subset.rfl
      fun _ f₁ hw₁ g₁ => ft_wr_on (ft_wrBlk_abs hval hw₁ (f₁ ▸ hfs) hi₂ hv₂) g₁
  unfold commitTopSwapAtProg commitTopSwapBlk6Prog
  refine Memory.FramedTriple.mono (c := 2 + (2 + (2 + (2 + (2 + (1 + (1 + (24 + 16)))))))) ?_
    (by decide) fun _ _ h => h
  iterate 5 framed_triple_step
  dsimp only
  refine (ft_abs_wr (ft_wrHdr_abs hval hwf hfr (by decide) hval.arith_bounds.2.2.2.2.2.2.1)
      rfl L.reg_sub_fp.1 Set.Subset.rfl fun _ f₁ hw₁ g₁ =>
    ft_abs_wr (ft_wrHdr_abs hval hw₁ (f₁ ▸ hfr) (by decide) hval.arith_bounds.2.2.2.2.2.2.1)
      g₁ L.reg_sub_fp.1 Set.Subset.rfl fun _ f₂ hw₂ g₂ =>
    ft_abs_seq (c₂ := 16) (S₁ := L.blkReg)
      (ft_abs_seq (c₂ := 16) (wr2 hw₂ (f₂ ▸ f₁ ▸ hfr) (by omega) (by omega)
          ((hcv.blkTag_lt _ htv.2.1).trans_le h3p) (Nat.two_pow_pos _))
          Set.Subset.rfl Set.Subset.rfl fun _ f₃ hw₃ ga =>
        ft_abs_seq (c₂ := 8) (wr2 hw₃ (f₃ ▸ f₂ ▸ f₁ ▸ hfr) (by omega) (by omega)
          ((hrep.blkMeta1 _ htv.2.1).symm.trans_lt (readPacked_lt ..))
          (hposD.trans_le hmaxp)) Set.Subset.rfl Set.Subset.rfl fun _ f₄ hw₄ gb =>
        (wr2 hw₄ (f₄ ▸ f₃ ▸ f₂ ▸ f₁ ▸ hfr) (by omega) (by omega)
          ((hrep.blkMeta2 _ htv.2.1.le).symm.trans_lt (readPacked_lt ..))
          (htbD.trans_le h8Mp)).mono le_rfl fun _ _ ⟨r, f, hw, gc⟩ =>
          ⟨r, f, hw, by rw [gc, gb, ga]⟩)
      L.reg_sub_fp.2.2.2.2.1 Set.Subset.rfl fun s₅ f₅ hw₅ g₅ => ?_).mono le_rfl
    fun _ t ⟨hr, ft, hwt, habs⟩ =>
      let ⟨hrep', hbmo⟩ := commitTopSwap_rep_of_abs hval hwf hwt hrep hcv ha1 habs
      ⟨hr, ft, hwt, hrep', hbmo⟩
  have hfr₅ : L.inFrontier s₅.frontier := f₅ ▸ f₂ ▸ f₁ ▸ hfr
  refine ft_abs_seq (c₂ := 12) (f₁ :=
      updIf (bp.blkTag S ≠ 0 ∧ bp.blkTag S ≠ 1) (updIf (bp.blkTag S = 1)
        (updIf (bp.blkTag S = 0) ((L.packedLayout hval).abs s₅.mem)
          (.blk (4 * bp.blkMeta1 S + 3)) D)
        (.slabOf (bp.blkMeta1 S * L.maxSlabs + bp.blkMeta2 S)) D)
      (.bktMeta (L.bktStride * bp.blkMeta1 S + 4)) D) ?_ Set.Subset.rfl Set.Subset.rfl
    fun _ f₆ hw₆ g₆ => ?_
  · dsimp only [commitTopSwapBranchProg]
    split_ifs with h0 h1
    · have hm1 := (ht0 h0).1
      exact (ft_wrBlk_abs hval hw₅ hfr₅ (by omega) hD_lt).frame_mono L.reg_sub_fp.2.2.2.2.1
        |>.mono le_rfl fun _ _ ⟨r, f, w', g⟩ => ⟨r, f, w', by simp [g, updIf, h0]⟩
    · exact (ft_wrSlabOf_abs hval hw₅ hfr₅ (BlockPoolLayout.slabOf_idx_lt (ht1 h1).1 (ht1 h1).2)
        hD_lt).frame_mono L.reg_sub_fp.2.2.1 |>.mono le_rfl fun _ _ ⟨r, f, w', g⟩ =>
        ⟨r, f, w', by simp [g, updIf, h1]⟩
    · exact (ft_wrBktMeta_abs hval hw₅ hfr₅
        (BlockPoolLayout.bktMeta_idx_lt hval (ht2 h0 h1).1 (by decide))
        hD_lt).frame_mono L.reg_sub_fp.2.1 |>.mono le_rfl fun _ _ ⟨r, f, w', g⟩ =>
        ⟨r, f, w', by simp [g, updIf, h0, h1]⟩
  dsimp only
  refine ft_abs_wr (c₂ := 8) (ft_wrBlk_abs hval hw₆ (f₆ ▸ hfr₅) (by omega) hS_lt) g₆
      L.reg_sub_fp.2.2.2.2.1 Set.Subset.rfl fun _ f₇ hw₇ g₇ =>
    ft_abs_wr (c₂ := 4)
      (ft_wrTailRing_abs hval hw₇ (f₇ ▸ f₆ ▸ hfr₅) (BlockPoolLayout.tb_idx_lt htbD).2 hS_lt)
      g₇ L.reg_sub_fp.2.2.2.1 Set.Subset.rfl fun _ f₈ hw₈ g₈ => ?_
  have hfin : ∀ m, m = updIf (bp.blkTag S ≠ 1) ((L.packedLayout hval).abs _ )
      (.tailRing (6 * L.M * L.K + 2 * bp.blkMeta2 S + 1)) D →
      m = commitTopSwapAbs L ((L.packedLayout hval).abs s₀.mem) bp := fun _ hm => by
    rw [hm, g₈, g₅, g₂, hS, hD]
    funext c
    cases c <;> simp [commitTopSwapAbs]
  by_cases hnt1 : bp.blkTag S ≠ 1
  · rw [ite_eq_left hnt1]
    have hm2 : bp.blkMeta2 S < 8 * L.M :=
      if h0 : bp.blkTag S = 0 then (ht0 h0).2 else (ht2 h0 hnt1).2
    exact (ft_wrTailRing_abs hval hw₈ (f₈ ▸ f₇ ▸ f₆ ▸ hfr₅) (BlockPoolLayout.tb_idx_lt hm2).2
      hD_lt).frame_mono L.reg_sub_fp.2.2.2.1 |>.mono le_rfl fun _ _ ⟨_, f₉, hwt, g₉⟩ =>
      ⟨rfl, f₉, hwt, hfin _ (by simp [g₉, updIf, hnt1])⟩
  · rw [ite_eq_right hnt1]
    exact Memory.FramedTriple.pure ⟨rfl, rfl, hw₈, hfin _ (by simp [updIf, hnt1])⟩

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
    have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
    have := hval.realize_bounds
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have htg_eq := hrep.blkTag _ htv.2.1.le
    have hm1S_eq := hrep.blkMeta1 _ htv.2.1
    have hm2S_eq := hrep.blkMeta2 _ htv.2.1.le
    have hpD_eq := hrep.blkMeta1 _ htv.2.2.1
    have htbD_eq := hrep.blkMeta2 _ htv.2.2.1.le
    simp only [client_simps, BlockPoolLayout.rdBlkTag, BlockPoolLayout.rdBlkMeta1,
      BlockPoolLayout.rdBlkMeta2] at htg_eq hm1S_eq hm2S_eq hpD_eq htbD_eq ⊢
    simp only [htg_eq, hm1S_eq, hm2S_eq, hpD_eq, htbD_eq] at *
    have hbp := commitTopSwap_branch_pre hval hrep hcv ha1
    have := hcv.blkTag_lt _ htv.2.1
    first
    | exact hval | exact hbp.2.2.2.1 | exact hbp.2.2.2.2.1 | exact hbp.2.2.2.2.2.1
    | exact hbp.2.2.2.2.2.2.1 | exact hbp.2.2.2.2.2.2.2 | omega | wram_omega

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
  have ha0 : bp.topSwapAct ≠ 0 := by omega
  have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
  unfold topSwapStepOneAtProg
  by_cases hmid : bp.topSwapCur + 1 < L.K
  · refine (Memory.FramedTriple.read_bind (c := 1) (by omega) ?_).mono (by decide) fun _ _ h => h
    rw [hrep.hdr_topSwapCur, ite_eq_left hmid]
    refine Memory.FramedTriple.call (c₂ := 0)
      (ft_wrHdr_abs hval hwf hfr (by decide : 7 < 8) (hmid.trans hval.fits_K)) L.reg_sub_fp.1
      fun _ t ⟨_, ft, hwt, habs⟩ _ => Memory.FramedTriple.pure ?_
    unfold BlockPoolState.topSwapStepOne
    rw [ite_eq_right ha0, ite_eq_left (hK.symm ▸ hmid)]
    have hpre : ∀ j < 7, t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j) := fun j hj => by
      simp [← L.abs_hdr (j := j) hval (by omega) (hval.hwEq ▸ hwt.mem_fits _), habs,
        show j ≠ 7 by omega, L.abs_hdr (j := j) hval (by omega) (hval.hwEq ▸ hwf.mem_fits _)]
    exact ⟨by simp [encOptSwap, hK], ft, hwt,
      BlockPoolRep.of_nonHdr_abs hval hcv hrep (fun j hj => hpre j (by omega))
        ((hpre 4 (by decide)).trans hrep.hdr_topSwapAct)
        ((hpre 5 (by decide)).trans hrep.hdr_topSwapSrc)
        ((hpre 6 (by decide)).trans hrep.hdr_topSwapDst)
        (by simp [← L.abs_hdr (j := 7) hval (by decide) (hval.hwEq ▸ hwt.mem_fits _), habs])
        (fun c hc _ => by simp [habs, hc 7]),
      BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun _ _ _ _ _ => by simp [habs]⟩
  · obtain ⟨_, t, -, -, hcm, -, -, ft, hwt, hrep', hbmo⟩ :=
      (commitTopSwapAtProg_framedTriple hval hwf hfr hrep hcv ha1 rfl rfl).exists_eq
    framed_triple [hrep.hdr_topSwapCur, hmid]
    unfold BlockPoolState.topSwapStepOne
    rw [ite_eq_right ha0, ite_eq_right (fun h => hmid (hK ▸ h))]
    exact ⟨by simp [encOptSwap, hK], ft, hwt, hrep', hbmo⟩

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
    have := hval.realize_bounds
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    try rw [hrep.hdr_topSwapCur] at *
    have htv := hcv.topSwap_valid ha1
    have := hrep.K_eq ▸ htv.1
    have hlt : ∀ {x}, x < bp.bFull → x * L.K + bp.topSwapCur < 2 ^ w := fun {x} hx =>
      (hrep.K_eq ▸ (Nat.mul_comm _ _ ▸ Nat.mul_add_lt_mul_of_lt_of_lt hx htv.1).trans_le
        (by have := bp.nSide_eq; omega : bp.bFull * bp.K ≤ bp.nSide)).trans
          (hval.hwEq ▸ hrep.nSide_fits)
    first
    | exact hlt htv.2.1 | exact hlt htv.2.2.1 | omega | wram_omega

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
  have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hrns := readNSideProg_framedTriple (s₀ := s₀) (L := L) (w := w) (by omega)
  have hbf_eq : bp.nSide / L.K = bp.bFull := by simp only [BlockPoolState.bFull, hK]
  have hnoop : (0, (0, 0)) = encOptSwap none ∧ s₀.frontier = s₀.frontier ∧
      Memory.WellFormed w s₀ ∧ BlockPoolRep L bp s₀.mem ∧ L.BktMetaOtherFrame s₀.mem s₀.mem :=
    ⟨rfl, rfl, hwf, hrep, BlockPoolLayout.BktMetaOtherFrame.refl L _⟩
  unfold topCleanOneMetaProg
  refine Memory.FramedTriple.call (c₂ := 97) hrns (Set.empty_subset _) fun _ s₁ ⟨hr, hs⟩ _ => ?_
  rw [hs, hr, hrep.hdr_nSide₀, hbf_eq]
  by_cases hlt2 : bp.bFull < 2
  · rw [ite_eq_left hlt2]
    exact Memory.FramedTriple.pure
      (by simpa only [BlockPoolState.topCleanOne, hlt2, ↓reduceIte] using hnoop)
  rw [ite_eq_right hlt2]
  have hBf_lt := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  set P := bp.bFull - 2
  have hrtg := ft_rdBlk_eq hval hfr (by omega : 4 * P < 4 * L.maxBlks) (hrep.blkTag P (by omega))
  unfold topCleanBodyProg
  refine Memory.FramedTriple.read_bind (c := 96) (by omega) ?_
  rw [hrep.hdr_topSwapAct]
  refine Memory.FramedTriple.call (c₂ := 94) hrtg (Set.empty_subset _) fun _ s₂ ⟨hr₂, hs₂⟩ _ => ?_
  rw [hs₂, hr₂]
  split_ifs with ha1 ht0 ht2
  · unfold topCleanActiveBranchProg
    by_cases hc : bp.topSwapSrc = P ∨ bp.topSwapDst = P ∨ bp.blkTag P ≠ 0
    · obtain ⟨r, t, -, -, hst, -, hpost⟩ :=
        (topSwapStepOneAtProg_framedTriple hval hwf hfr hrep hcv ha1 rfl rfl).exists_eq
      framed_triple [hrep.hdr_topSwapSrc, hrep.hdr_topSwapDst, hc]
      simpa only [BlockPoolState.topCleanOne, P, hlt2, ha1, hc, ↓reduceIte] using hpost
    · framed_triple [hrep.hdr_topSwapSrc, hrep.hdr_topSwapDst, hc]
      simpa only [BlockPoolState.topCleanOne, P, hlt2, ha1, hc, ↓reduceIte] using hnoop
  · exact Memory.FramedTriple.pure
      (by simpa only [BlockPoolState.topCleanOne, P, hlt2, ha1, ht0, ↓reduceIte] using hnoop)
  · have hac := hcv.act_bwd P (by omega) ht2
    have hrb := ft_rdBlk_eq hval hfr (by omega : 4 * P + 1 < 4 * L.maxBlks)
      (hrep.blkMeta1 P (by omega))
    obtain ⟨r, t, -, -, hact, -, hpost⟩ := (actStepOneProg_framedTriple hval hwf hfr hrep hcv
      (hrep.M_eq ▸ hac.1) fun hcK => hrep.maxSlabs_eq ▸
        hcv.prom_q_lt_of_bktCount_le hac.1 (hcap _ hac.1) (Or.inr (hK ▸ hcK))).exists_eq
    framed_triple
    simpa [BlockPoolState.topCleanOne, P, hlt2, ha1, ht0, ht2] using hpost
  · unfold topCleanStartBranchProg
    by_cases h3 : 3 ≤ bp.unresLen
    · have hs := hcv.topClean_startSwap_spec (by omega) ha1 ht0 ht2 h3
      have hfidx := findTopSwapIdxProg_framedTriple hval hfr hrep hcv h3
      have hu_le := hcv.unresLen_le_bFull.trans hBf_lt.le
      have hidx_lt := hs.idx_lt
      have hrb := ft_rdBlk_eq hval hfr (by omega : 4 * bp.findTopSwapIdx + 3 < 4 * L.maxBlks)
        (hrep.unresStack _ hidx_lt)
      obtain ⟨_, s₁, -, -, hst, -, -, f₁, hw₁, hrep₁, hbmo₁⟩ :=
        (startTopSwapProg_framedTriple hval hwf hfr hrep hcv (by omega : P < L.maxBlks)
          (hs.dst_lt.trans hBf_lt)).exists_eq
      have hst' := hst.frame_mono L.reg_sub_fp.1
      obtain ⟨r, t, -, -, hstep, -, hr, ft, hwt, hrep₂, hbmo₂⟩ :=
        (topSwapStepOneAtProg_framedTriple hval hw₁ (f₁ ▸ hfr) hrep₁ hs.coreValid
          rfl rfl rfl).exists_eq
      framed_triple [hrep.hdr_unresLen, h3]
      rw [hs.topCleanOne_eq]
      exact ⟨hr, ft.trans f₁, hwt, hrep₂, hbmo₁.trans hbmo₂⟩
    · framed_triple [hrep.hdr_unresLen, h3]
      simpa only [BlockPoolState.topCleanOne, P, hlt2, ha1, ht0, ht2, h3, ↓reduceIte]
        using hnoop

private theorem topClean_start_realize_obligs {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hval : L.Valid w) (hm : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hrep : BlockPoolRep L bp s.mem) (hcv : bp.CoreValid)
    (hge2 : ¬bp.bFull < 2) (ha1 : bp.topSwapAct ≠ 1) (ht0 : bp.blkTag (bp.bFull - 2) ≠ 0)
    (ht2 : bp.blkTag (bp.bFull - 2) ≠ 2) (h3 : 3 ≤ bp.unresLen) :
    let P := bp.bFull - 2
    let s₁ := (Memory.spec 0).clientState s (findTopSwapIdxProg (L, (bp.bFull, bp.unresLen)))
    let idx := (Memory.spec 0).clientResult s (findTopSwapIdxProg (L, (bp.bFull, bp.unresLen)))
    let D := readPacked L.blkBase L.ptrBits L.w s₁.mem (4 * idx + 3)
    4 * idx + 3 < 4 * L.maxBlks ∧ Fits w (4 * idx + 3) ∧
    (L.Valid w ∧ L.inFrontier s₁.frontier ∧ Fits w P ∧ Fits w D) ∧
    ∃ bp', L.Valid w ∧
      L.inFrontier ((Memory.spec 0).clientState s₁ (startTopSwapProg (L, (P, D)))).frontier ∧
      BlockPoolRep L bp'
        ((Memory.spec 0).clientState s₁ (startTopSwapProg (L, (P, D)))).mem ∧
      bp'.CoreValid ∧ bp'.topSwapAct = 1 ∧ P = bp'.topSwapSrc ∧ D = bp'.topSwapDst := by
  have hs := hcv.topClean_startSwap_spec (by omega) ha1 ht0 ht2 h3
  have hBf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  obtain ⟨_, _, _, hidx_r, hidx_s⟩ := framedTriple_iff_realization.mp
    (findTopSwapIdxProg_framedTriple hval hfr hrep hcv h3)
  dsimp only at *
  have hur : readPacked L.blkBase L.ptrBits L.w s.mem (4 * bp.findTopSwapIdx + 3) =
      bp.unresStack bp.findTopSwapIdx := by
    simpa only [BlockPoolLayout.rdUnresStack] using hrep.unresStack _ hs.idx_lt
  rw [hidx_s, hidx_r, hur]
  have hft := framedTriple_iff_realization.mp (startTopSwapProg_framedTriple hval hm hfr hrep hcv
    (by omega : bp.bFull - 2 < L.maxBlks) (hs.dst_lt.trans hBf_lt))
  have := hcv.unresLen_le_bFull
  have hidx_lt := hs.idx_lt
  exact ⟨by omega, (by omega : 4 * bp.findTopSwapIdx + 3 < 4 * L.maxBlks).trans hval.hfitBlk,
    ⟨hval, hfr, (by omega : bp.bFull - 2 < L.maxBlks).trans hval.fits_maxBlks,
      (hs.dst_lt.trans hBf_lt).trans hval.fits_maxBlks⟩,
    bp.startTopSwap (bp.bFull - 2) (bp.unresStack bp.findTopSwapIdx),
      hval, hft.2.2.2.2.1 ▸ hfr, hft.2.2.2.2.2.2.1, hs.coreValid, rfl, rfl, rfl⟩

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
    have := hval.realize_bounds
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    try simp only [hrep.hdr_topSwapSrc, hrep.hdr_topSwapDst] at *
    first | exact ⟨bp, hval, hfr, hrep, hcv, ha1, rfl, rfl⟩ | omega | wram_omega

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
    have := hval.realize_bounds
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
    try simp only [hrep.hdr_unresLen] at *
    first
    | exact hval | omega | wram_omega | exact hrep.hdr_unresLen ▸ hmem.mem_fits _
    | (have hob := topClean_start_realize_obligs hval hmem hfr hrep hcv hge2 ha1 ht0 ht2
           (by omega)
       first | exact hob.1 | exact hob.2.1 | exact hob.2.2.1.2.1
             | exact hob.2.2.1.2.2.2 | exact hob.2.2.2)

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
    have := hval.realize_bounds
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have hK := hrep.K_eq
    have := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
    have hP_lt : bp.bFull - 2 < bp.bFull := by omega
    try simp only [client_simps, hrep.hdr_topSwapAct] at *
    first
    | exact hval | omega | wram_omega
    | (have htg_eq : readPacked L.blkBase L.ptrBits L.w s.mem (4 * (bp.bFull - 2)) =
           bp.blkTag (bp.bFull - 2) := hrep.blkTag (bp.bFull - 2) hP_lt.le
       simp only [htg_eq] at *
       first
       | exact ⟨bp, hval, hfr, hrep, hcv, by assumption, rfl, rfl, hge2⟩
       | (have hac_bwd := hcv.act_bwd (bp.bFull - 2) hP_lt (by assumption)
          rw [show readPacked L.blkBase L.ptrBits L.w s.mem (4 * (bp.bFull - 2) + 1) =
            bp.blkMeta1 (bp.bFull - 2) from hrep.blkMeta1 (bp.bFull - 2) hP_lt]
          exact ⟨bp, hval, hfr, hrep, hcv, hrep.M_eq ▸ hac_bwd.1, fun hcK =>
            hrep.maxSlabs_eq ▸ hcv.prom_q_lt_of_bktCount_le hac_bwd.1 (hcap _ hac_bwd.1)
              (Or.inr (hK ▸ hcK))⟩)
       | exact ⟨bp, hval, hfr, hrep, hcv, hge2, by assumption, by assumption, by assumption, rfl⟩)

/-- Exact bounded realization for `topCleanOneMetaProg`. -/
theorem realizesBounded_topCleanOneMeta :
    RealizesBounded .exact topCleanOneMetaProg
      (WordEncoding.encode (α := BlockPoolLayout))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      TopCleanOneMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_readNSide, realizesBounded_topCleanBody]
  all_goals
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hcap⟩ := h
    have hb : d.hdrBase < s.frontier := Nat.lt_of_lt_of_le (by omega)
      (BlockPoolLayout.inFrontier_bounds hfr).1
    obtain ⟨_, _, _, hns_r, hns_s⟩ :=
      framedTriple_iff_realization.mp (readNSideProg_framedTriple (w := 0) hb)
    simp only [hns_s, hns_r, hrep.hdr_nSide₀] at *
    have hK := hrep.K_eq
    have : bp.nSide / d.K < d.maxBlks := by
      simpa only [BlockPoolState.bFull, hK] using hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
    have := hval.realize_bounds
    first
    | omega | wram_omega
    | exact ⟨bp, hval, hfr, hrep, hcv, hcap, by rw [BlockPoolState.bFull, hK],
        by simpa only [BlockPoolState.bFull, ← hK] using ‹¬bp.nSide / d.K < 2›⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
