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
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.PopBack
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import CslibFrontier.Tactic.ValidProg
import Mathlib.Tactic.Ring

/-!
# Bucket-Tick Metadata Program for `BlockPoolState`

Implements `bktTickOneMetaProg`, compiling `BlockPoolState.bktTickOne` (`maybeStartBktJob`
followed by `actStepOne`) into Word-RAM metadata operations over `BlockPoolLayout` (`cost ≤ 156`),
together with `Memory.FramedTriple` (`bktTickOneMetaProg_framedTriple`, preserving
`BktMetaOtherFrame`) and parameter-free `RealizesBounded .exact` (`work = 0`) certificates
(`realizesBounded_bktTickOneMeta`).

This module is an intermediate Word-RAM realization building block supporting the external
hash-table dictionary targets (`#3167`, `#5356`), adapting the abstract `BlockPoolState`
specification directly to the packed six-region `BlockPoolLayout` representation.

## Main definitions & results

- `bktTickOneMetaProg`: compiles `BlockPoolState.bktTickOne` (`cost ≤ 156`).
- `memoryCost_bktTickOneMetaProg`: unconditional lower bound `1 ≤ memoryCost`.
- `BktTickOneMetaPre`: safety precondition for `bktTickOneMetaProg` realization.
- `bktTickOneMetaProg_framedTriple`: `Memory.FramedTriple` preserving `BktMetaOtherFrame`.
- `realizesBounded_bktTickOneMeta`: parameter-free `RealizesBounded .exact` certificate.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open scoped BlockPoolCell

private theorem findPromoteIdx_of_cases (bp : BlockPoolState) :
    let g := fun i => i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull ∧
      (bp.topSwapAct = 0 ∨
        (bp.unresStack i ≠ bp.topSwapDst ∧ bp.unresStack i ≠ bp.topSwapSrc))
    (if g 0 then 0 else if g 1 then 1 else if g 2 then 2 else if g 3 then 3 else 4) =
      bp.findPromoteIdx := by
  intro g
  split_ifs with h0 h1 h2 h3
  · exact (bp.findPromoteIdx_eq_of_first (by decide) h0 (by omega)).symm
  · exact (bp.findPromoteIdx_eq_of_first (by decide) h1 fun j hj =>
      match j, hj with | 0, _ => h0).symm
  · exact (bp.findPromoteIdx_eq_of_first (by decide) h2 fun j hj =>
      match j, hj with | 0, _ => h0 | 1, _ => h1).symm
  · exact (bp.findPromoteIdx_eq_of_first (by decide) h3 fun j hj =>
      match j, hj with | 0, _ => h0 | 1, _ => h1 | 2, _ => h2).symm
  · by_cases h4 : g 4
    · exact (bp.findPromoteIdx_eq_of_first (by decide) h4 fun j hj =>
        match j, hj with | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3).symm
    · exact (bp.findPromoteIdx_eq_fallback fun j hj =>
        match j, hj with
        | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | 4, _ => h4).symm

private def findPromoteHdrProg : BlockPoolLayout → Memory.Prog (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))
  | L => do
    let nSide ← Memory.read (L.hdrBase + 0)
    let ulen ← Memory.read (L.hdrBase + 1)
    let tsAct ← Memory.read (L.hdrBase + 4)
    let tsSrc ← Memory.read (L.hdrBase + 5)
    let tsDst ← Memory.read (L.hdrBase + 6)
    pure (nSide / L.K, (ulen, (tsAct, (tsSrc, tsDst))))

private def findPromoteCandProg :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))) → Memory.Prog ℕ
  | (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, i)))))) => do
    let p ← rdBlkArrProg (L, 4 * i + 3)
    if i < ulen ∧ (3 ≤ bFull ∧ p ≤ bFull - 3) ∧
        (tsAct = 0 ∨ (p ≠ tsDst ∧ p ≠ tsSrc)) then
      pure 1
    else
      pure 0

private def findPromoteTail23Prog :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog ℕ
  | (L, (bFull, (ulen, (tsAct, (tsSrc, tsDst))))) => do
    let c2 ← findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, 2))))))
    if c2 = 1 then pure 2
    else
      let c3 ← findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, 3))))))
      if c3 = 1 then pure 3 else pure 4

private def findPromoteBodyProg :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog ℕ
  | (L, (bFull, (ulen, (tsAct, (tsSrc, tsDst))))) => do
    let c0 ← findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, 0))))))
    if c0 = 1 then pure 0
    else
      let c1 ← findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, 1))))))
      if c1 = 1 then pure 1 else findPromoteTail23Prog (L, (bFull, (ulen, (tsAct, (tsSrc, tsDst)))))

private def findPromoteIdxProg : BlockPoolLayout → Memory.Prog ℕ
  | L => do
    let st ← findPromoteHdrProg L
    findPromoteBodyProg (L, st)

private theorem findPromoteCand_ft {w bFull ulen tsAct tsSrc tsDst i : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hi : 4 * i + 3 < 4 * L.maxBlks) :
    Memory.FramedTriple w s₀
      (findPromoteCandProg (L, (bFull, (ulen, (tsAct, (tsSrc, (tsDst, i))))))) 2 ∅ fun r t =>
      r = (if i < ulen ∧ L.rdUnresStack s₀.mem i + 3 ≤ bFull ∧
        (tsAct = 0 ∨ (L.rdUnresStack s₀.mem i ≠ tsDst ∧ L.rdUnresStack s₀.mem i ≠ tsSrc))
        then 1 else 0) ∧ t = s₀ := by
  have hrd := ft_rdBlk hval hfr hi
  unfold findPromoteCandProg
  framed_triple
  · exact ⟨(ite_eq_left (by
      dsimp only [BlockPoolLayout.rdUnresStack]
      grind)).symm, rfl⟩
  · exact ⟨(ite_eq_right (by
      dsimp only [BlockPoolLayout.rdUnresStack]
      grind)).symm, rfl⟩

private theorem findPromoteCand_guard_ft {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) {i : ℕ} (hi_u : i < bp.unresLen)
    (hi_m : 4 * i + 3 < 4 * L.maxBlks) :
    Memory.FramedTriple w s₀
      (findPromoteCandProg (L, (bp.bFull, (bp.unresLen,
        (bp.topSwapAct, (bp.topSwapSrc, (bp.topSwapDst, i))))))) 2 ∅ fun r t =>
      r = (if i < bp.unresLen ∧ bp.unresStack i + 3 ≤ bp.bFull ∧
        (bp.topSwapAct = 0 ∨ (bp.unresStack i ≠ bp.topSwapDst ∧ bp.unresStack i ≠ bp.topSwapSrc))
        then 1 else 0) ∧ t = s₀ := by
  simpa only [hrep.unresStack i hi_u] using findPromoteCand_ft hval hfr hi_m

private theorem findPromoteHdr_ft {w : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (_hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) :
    Memory.FramedTriple w s₀ (findPromoteHdrProg L) 5 ∅ fun r t =>
      r = (s₀.mem (L.hdrBase + 0) / L.K, (s₀.mem (L.hdrBase + 1),
        (s₀.mem (L.hdrBase + 4), (s₀.mem (L.hdrBase + 5), s₀.mem (L.hdrBase + 6))))) ∧
      t = s₀ := by
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  unfold findPromoteHdrProg
  framed_triple

private theorem findPromoteIdxProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (h5 : 5 ≤ bp.unresLen) :
    Memory.FramedTriple w s₀ (findPromoteIdxProg L) 13 ∅ fun r t =>
      r = bp.findPromoteIdx ∧ t = s₀ := by
  have hle : 5 ≤ L.maxBlks :=
    (h5.trans hcv.unresLen_le_bFull).trans (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)).le
  have hbf : s₀.mem (L.hdrBase + 0) / L.K = bp.bFull := by
    rw [hrep.hdr_nSide, ← hrep.K_eq, BlockPoolState.bFull]
  have hhdr := findPromoteHdr_ft hval hfr
  have hc0 := findPromoteCand_guard_ft hval hfr hrep (i := 0) (by omega) (by omega)
  have hc1 := findPromoteCand_guard_ft hval hfr hrep (i := 1) (by omega) (by omega)
  have hc2 := findPromoteCand_guard_ft hval hfr hrep (i := 2) (by omega) (by omega)
  have hc3 := findPromoteCand_guard_ft hval hfr hrep (i := 3) (by omega) (by omega)
  have hpos {P : Prop} [Decidable P] (h : (if P then 1 else 0) = 1) : P := by
    by_contra hc
    rw [ite_eq_right hc] at h
    exact absurd h (by decide)
  have hneg {P : Prop} [Decidable P] (h : ¬(if P then 1 else 0) = 1) : ¬P :=
    fun hp => h (ite_eq_left hp)
  unfold findPromoteIdxProg findPromoteBodyProg findPromoteTail23Prog
  framed_triple [hbf, hrep.hdr_unresLen, hrep.hdr_topSwapAct, hrep.hdr_topSwapSrc,
    hrep.hdr_topSwapDst]
  all_goals
    refine ⟨?_, rfl⟩
    rw [← findPromoteIdx_of_cases bp]
    repeat first | rw [ite_eq_left (hpos ‹_›)] | rw [ite_eq_right (hneg ‹_›)]

private theorem realizesBounded_findPromoteHdr :
    RealizesBounded .exact findPromoteHdrProg
      (WordEncoding.encode (α := BlockPoolLayout))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hval, hfr⟩ := h
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have := hval.realize_bounds
    first | omega | fits

private theorem realizesBounded_findPromoteCand :
    RealizesBounded .exact findPromoteCandProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, (bFull, (_, (_, (_, (_, i)))))) _ =>
        L.Valid w ∧ 4 * i + 3 < 4 * L.maxBlks ∧ Fits w bFull)
      (fun _ _ => 0) := by
  realize [realizesBounded_rdBlkArr] cases ⟨L, ⟨bFull, ⟨ulen, ⟨tsAct, ⟨tsSrc, ⟨tsDst, i⟩⟩⟩⟩⟩⟩
  all_goals
    obtain ⟨hval, hi, hbf_fit⟩ := h
    have := hval.bounds_for_omega
    first | omega | fits

private theorem realizesBounded_findPromoteTail23 :
    RealizesBounded .exact findPromoteTail23Prog
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, (bFull, _)) _ => L.Valid w ∧ 4 ≤ L.maxBlks ∧ Fits w bFull) (fun _ _ => 0) := by
  realize [realizesBounded_findPromoteCand] cases ⟨L, ⟨bFull, ⟨ulen, ⟨tsAct, ⟨tsSrc, tsDst⟩⟩⟩⟩⟩
  all_goals
    obtain ⟨hval, h4, hbf_fit⟩ := h
    have := hval.arith_bounds
    first | omega | fits

private theorem realizesBounded_findPromoteBody :
    RealizesBounded .exact findPromoteBodyProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, (bFull, _)) _ => L.Valid w ∧ 4 ≤ L.maxBlks ∧ Fits w bFull) (fun _ _ => 0) := by
  realize [realizesBounded_findPromoteCand, realizesBounded_findPromoteTail23] cases
    ⟨L, ⟨bFull, ⟨ulen, ⟨tsAct, ⟨tsSrc, tsDst⟩⟩⟩⟩⟩
  all_goals
    obtain ⟨hval, h4, hbf_fit⟩ := h
    have := hval.arith_bounds
    first | omega | fits

private def FindPromoteIdxMetaPre (w : ℕ) : BlockPoolLayout → Memory.State → Prop
  | L, s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ 5 ≤ bp.unresLen

private theorem findPromoteHdr_res {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s.frontier)
    (hrep : BlockPoolRep L bp s.mem) :
    Fits w ((Memory.spec 0).clientResult s (findPromoteHdrProg L)).1 := by
  have hhd := (framedTriple_iff_realization.mp (findPromoteHdr_ft hval hfr)).2.2.2.1
  exact hhd ▸ hrep.hdr_nSide ▸ ((Nat.div_le_self bp.nSide L.K).trans_lt
    (hrep.nSide_fits.trans_eq (by rw [hval.hwEq])))

private theorem realizesBounded_findPromoteIdx :
    RealizesBounded .exact findPromoteIdxProg
      (WordEncoding.encode (α := BlockPoolLayout))
      (WordEncoding.encode (α := ℕ)) FindPromoteIdxMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_findPromoteHdr, realizesBounded_findPromoteBody]
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, h5⟩ := h
    have : 5 ≤ d.maxBlks :=
      (h5.trans hcv.unresLen_le_bFull).trans (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)).le
    first | exact hval | exact hfr | omega | exact findPromoteHdr_res hval hfr hrep

private def startJobWrBkt2Prog : BlockPoolLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (b, (pAct, code))) => do
    wrBktMetaProg (L, (L.bktStride * b + 4, pAct))
    wrBktMetaProg (L, (L.bktStride * b + 3, code))

private def maybeStartPromoteWritesProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog Unit
  | (L, (b, pAct)) => do
    wrBlkArrProg (L, (4 * pAct + 0, 2))
    wrBlkArrProg (L, (4 * pAct + 1, b))
    startJobWrBkt2Prog (L, (b, (pAct, 1)))

private def maybeStartPromoteProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    let idx ← findPromoteIdxProg L
    let pAct ← rdBlkArrProg (L, 4 * idx + 3)
    unresRemoveAtProg (L, idx)
    maybeStartPromoteWritesProg (L, (b, pAct))

@[local simp] private abbrev startJobWrBlk2Upd (g : BlockPoolCell → ℕ) (b pAct : ℕ) :
    BlockPoolCell → ℕ :=
  Function.update (Function.update g (.blk (4 * pAct)) 2) (.blk (4 * pAct + 1)) b

@[local simp] private abbrev startJobWrBkt2Upd (L : BlockPoolLayout) (g : BlockPoolCell → ℕ)
    (b pAct code : ℕ) : BlockPoolCell → ℕ :=
  Function.update (Function.update g (.bktMeta (L.bktStride * b + 4)) pAct)
    (.bktMeta (L.bktStride * b + 3)) code

@[local simp] private abbrev maybeStartPromoteUpd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (bp : BlockPoolState) (b : ℕ) : BlockPoolCell → ℕ :=
  let idx := bp.findPromoteIdx
  let pAct := bp.unresStack idx
  let lastIdx := bp.unresLen - 1
  let pLast := bp.unresStack lastIdx
  let g₂ := Function.update (Function.update g₀ (.hdr 1) lastIdx) (.blk (4 * idx + 3)) pLast
  let g₃ := BlockPoolCell.updIf (idx < lastIdx) g₂ (.blk (4 * pLast + 1)) idx
  startJobWrBkt2Upd L (startJobWrBlk2Upd g₃ b pAct) b pAct 1

private theorem startJob_wrBlk2_abs {w b pAct : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hb : b < L.M) (hP : pAct < L.maxBlks) :
    Memory.FramedTriple w s₀
      (do wrBlkArrProg (L, (4 * pAct, 2))
          wrBlkArrProg (L, (4 * pAct + 1, b)))
      8 L.blkReg
      (AbsPost L hval s₀ (startJobWrBlk2Upd ((L.packedLayout hval).abs s₀.mem) b pAct)) :=
  have hpb := ptr_bounds hval
  ft_abs_wr (ft_wrBlk_abs hval hwf hfr (by omega : 4 * pAct < 4 * L.maxBlks)
      ((by decide : (2 : ℕ) < 3).trans_le hpb.1)) rfl Set.Subset.rfl Set.Subset.rfl
    fun _ f₁ hw₁ g₁ =>
    ft_wr_on (ft_wrBlk_abs hval hw₁ (f₁ ▸ hfr) (by omega : 4 * pAct + 1 < 4 * L.maxBlks)
      (hb.trans_le hpb.2.1)) g₁

private theorem startJob_wrBkt2_abs {w b pAct code : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hb : b < L.M) (hP : pAct < L.maxBlks) (hc : code < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀ (startJobWrBkt2Prog (L, (b, (pAct, code)))) 8 L.bktMetaReg
      (AbsPost L hval s₀ (startJobWrBkt2Upd L ((L.packedLayout hval).abs s₀.mem) b pAct code)) :=
  ft_abs_wr (ft_wrBktMeta_abs hval hwf hfr (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 4)
      (by decide)) (hP.trans_le (ptr_bounds hval).2.2.2.2.2.2.1)) rfl
      Set.Subset.rfl Set.Subset.rfl fun _ f₁ hw₁ g₁ =>
    ft_wr_on (ft_wrBktMeta_abs hval hw₁ (f₁ ▸ hfr) (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3)
      (by decide)) hc) g₁

private theorem maybeStartPromote_writes_abs {w b pAct : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hb : b < L.M) (hP : pAct < L.maxBlks) :
    Memory.FramedTriple w s₀ (maybeStartPromoteWritesProg (L, (b, pAct)))
      16 (L.blkReg ∪ L.bktMetaReg)
      (AbsPost L hval s₀
        (startJobWrBkt2Upd L (startJobWrBlk2Upd ((L.packedLayout hval).abs s₀.mem) b pAct)
          b pAct 1)) := by
  dsimp only [maybeStartPromoteWritesProg]
  rw [← bind_assoc]
  exact ft_abs_seq (startJob_wrBlk2_abs hval hwf hfr hb hP) Set.subset_union_left
    Set.subset_union_right fun _ f₁ hw₁ g₁ =>
    (startJob_wrBkt2_abs hval hw₁ (f₁ ▸ hfr) hb hP
      ((by decide : (1 : ℕ) < 3).trans_le (ptr_bounds hval).1)).mono le_rfl
      fun _ _ ⟨hr, ft, hwt, habs⟩ => ⟨hr, ft, hwt, by simpa only [g₁] using habs⟩

private theorem maybeStartPromote_upd_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hval : L.Valid w) (hb : b < L.M) (a₀ : BlockPoolAbsRep L bp g₀)
    (hg : g = maybeStartPromoteUpd L g₀ bp b) :
    let bp' := BlockPoolState.maybeStartPromoteState bp b
    (∀ j < 8, g (.hdr j) = bp'.hdrVal j) ∧
    (∀ b' < L.M, ∀ j < 5, (j = 4 → bp'.actCode b' ≠ 0) →
      g (.bktMeta (L.bktStride * b' + j)) = bp'.bktMetaVal b' j) ∧
    (∀ P ≤ bp'.bFull, g (.blk (4 * P)) = bp'.blkTag P ∧
      (P < bp'.bFull → g (.blk (4 * P + 1)) = bp'.blkMeta1 P) ∧
      g (.blk (4 * P + 2)) = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, g (.blk (4 * i + 3)) = bp'.unresStack i) := by
  set idx := bp.findPromoteIdx
  set pAct := bp.unresStack idx
  set pLast := bp.unresStack (bp.unresLen - 1)
  have hblk : ∀ ix, g (.blk ix) =
      Function.update (Function.update
        (BlockPoolCell.updIf (idx < bp.unresLen - 1)
          (Function.update (fun i => g₀ (.blk i)) (4 * idx + 3) pLast) (4 * pLast + 1) idx)
        (4 * pAct) 2) (4 * pAct + 1) b ix := fun _ => by
      simp only [hg, maybeStartPromoteUpd, startJobWrBlk2Upd, startJobWrBkt2Upd,
        Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        BlockPoolCell.update_blk, BlockPoolCell.updIf_blk]
      rfl
  refine ⟨fun j hj => match j, hj, a₀.hdr j hj with
      | 1, _, _ => by
        simp [hg, BlockPoolState.hdrVal, BlockPoolState.maybeStartPromoteState,
          BlockPoolState.unresRemoveAt]
      | 0, _, h0 | 2, _, h0 | 3, _, h0 | 4, _, h0 | 5, _, h0 | 6, _, h0 | 7, _, h0 => by
        simpa [hg, BlockPoolState.hdrVal, BlockPoolState.maybeStartPromoteState,
          BlockPoolState.unresRemoveAt] using h0,
    a₀.bktMeta_single hval hb (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ h => Function.update_of_ne h ..) (fun _ h => Function.update_of_ne h ..)
      (fun _ _ hne => by simp [hg, hne])
      (fun h => by
        simpa [hg, BlockPoolState.maybeStartPromoteState, BlockPoolState.unresRemoveAt] using h)
      (fun h => by
        simpa [hg, BlockPoolState.maybeStartPromoteState, BlockPoolState.unresRemoveAt] using h)
      (fun h => by
        simpa [hg, BlockPoolState.maybeStartPromoteState, BlockPoolState.unresRemoveAt] using h)
      (fun _ => by simp [hg, BlockPoolState.maybeStartPromoteState])
      (fun _ _ => by simp [hg, BlockPoolState.maybeStartPromoteState]),
    fun P hP => ⟨?_, fun hPlt => ?_, ?_⟩, fun i hi => ?_⟩
  · dsimp only [BlockPoolState.maybeStartPromoteState, BlockPoolState.unresRemoveAt]
    rw [hblk]
    rcases eq_or_ne P pAct with rfl | hne
    · update_simp
    · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        BlockPoolCell.updIf_of_ne (by omega)]
      update_simp using a₀.blkTag P hP
  · dsimp only [BlockPoolState.maybeStartPromoteState, BlockPoolState.unresRemoveAt]
    rw [hblk]
    rcases eq_or_ne P pAct with rfl | hne
    · update_simp
    · unfold BlockPoolCell.updIf
      split_ifs with hlt
      · rcases eq_or_ne P pLast with rfl | hneL <;>
          first | update_simp using a₀.blkMeta1 P hPlt | update_simp
      · update_simp using a₀.blkMeta1 P hPlt
  · rw [hblk, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      BlockPoolCell.updIf_of_ne (by omega)]
    update_simp using a₀.blkMeta2 P hP
  · dsimp only [BlockPoolState.maybeStartPromoteState, BlockPoolState.unresRemoveAt] at hi ⊢
    rw [hblk, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      BlockPoolCell.updIf_of_ne (by omega)]
    rcases eq_or_ne i idx with rfl | hne
    · update_simp
    · update_simp using a₀.unresStack i (by omega)

private theorem maybeStartPromote_rep_of_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hwt : Memory.WellFormed w t) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hcv' : (BlockPoolState.maybeStartPromoteState bp b).CoreValid) (hb : b < L.M)
    (hc0 : bp.actCode b = 0) (h5 : 5 ≤ bp.unresLen)
    (habs : (L.packedLayout hval).abs t.mem =
      maybeStartPromoteUpd L ((L.packedLayout hval).abs s₀.mem) bp b) :
    BlockPoolRep L (BlockPoolState.maybeStartPromoteState bp b) t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  have hcv_m := (hcv.maybeStartPromote_frame hc0 h5).actCur
  have a₀ := hrep.to_absRep hval hwf₀ hcv
  have hupd := maybeStartPromote_upd_abs hval hb a₀ habs
  have htag_old : ∀ P, (BlockPoolState.maybeStartPromoteState bp b).blkTag P = 0 ∨
      (BlockPoolState.maybeStartPromoteState bp b).blkTag P = 2 →
      bp.blkTag P = 0 ∨ bp.blkTag P = 2 := fun P ht =>
    if hPe : P = bp.unresStack bp.findPromoteIdx then
      Or.inl (hPe ▸ (hcv.unres_fwd _ (hcv.findPromoteIdx_spec h5).2.1).2.1)
    else by simpa only [BlockPoolState.maybeStartPromoteState, BlockPoolState.unresRemoveAt,
      Function.update_of_ne hPe] using ht
  have hlive_old : ∀ u, (BlockPoolState.maybeStartPromoteState bp b).LiveTail u → bp.LiveTail u :=
    fun _ ⟨b', hb', k, hge, hlt, htr⟩ => ⟨b', hb', k, hcv_m b' ▸ hge, hlt, htr⟩
  have hso : ∀ ix, (L.packedLayout hval).abs t.mem (.slabOf ix) =
      (L.packedLayout hval).abs s₀.mem (.slabOf ix) := fun _ => by simp [habs]
  have htr : ∀ ix, (L.packedLayout hval).abs t.mem (.tailRing ix) =
      (L.packedLayout hval).abs s₀.mem (.tailRing ix) := fun _ => by simp [habs]
  have hto : ∀ ix, (L.packedLayout hval).abs t.mem (.tailOwner ix) =
      (L.packedLayout hval).abs s₀.mem (.tailOwner ix) := fun _ => by simp [habs]
  refine ⟨BlockPoolRep.of_absRep hval hwt hcv' hrep.M_eq hrep.K_eq hrep.maxSlabs_eq hrep.nSide_lt
      { hdr := hupd.1, bktMeta := hupd.2.1
        bkt_slabOf := fun b' hb' vp hvp => (hso _).trans (a₀.bkt_slabOf b' hb' vp hvp)
        bkt_tailRing := fun b' hb' k hge hlt =>
          (htr _).trans (a₀.bkt_tailRing b' hb' k (hcv_m b' ▸ hge) hlt)
        blkTag := fun P hP => (hupd.2.2.1 P hP).1
        blkMeta1 := fun P hP => (hupd.2.2.1 P hP.le).2.1 hP
        blkMeta2 := fun P hP => (hupd.2.2.1 P hP).2.2, unresStack := hupd.2.2.2
        freeTbStack := fun i hi => (htr _).trans (a₀.freeTbStack i hi)
        tbPhysBlk := fun P hP ht => (htr _).trans (a₀.tbPhysBlk P hP (htag_old P ht))
        tailOwnerBkt := fun u hu => (hto _).trans (a₀.tailOwnerBkt u (hlive_old u hu))
        tailOwnerRing := fun u hu => (hto _).trans (a₀.tailOwnerRing u (hlive_old u hu)) },
    BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun b' _ s hs5 hslt => by
      simp [habs,
        BlockPoolLayout.bktMeta_slot_ne_other (b' := b') (b := b) (j := 3) (by decide) hs5 hslt,
        BlockPoolLayout.bktMeta_slot_ne_other (b' := b') (b := b) (j := 4) (by decide) hs5 hslt]⟩

private theorem maybeStartPromoteProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hcv' : (BlockPoolState.maybeStartPromoteState bp b).CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b = 0) (h5 : 5 ≤ bp.unresLen) :
    Memory.FramedTriple w s₀ (maybeStartPromoteProg (L, b)) 45 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (BlockPoolState.maybeStartPromoteState bp b) t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  have hidx := hcv.findPromoteIdx_spec h5
  have hbf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hule : bp.unresLen ≤ L.maxBlks := hcv.unresLen_le_bFull.trans hbf_lt.le
  have hp_lt : bp.unresStack bp.findPromoteIdx < L.maxBlks :=
    (hcv.unres_fwd _ hidx.2.1).1.trans hbf_lt
  have hpl_lt : bp.unresStack (bp.unresLen - 1) < L.maxBlks :=
    (hcv.unres_fwd _ (by omega)).1.trans hbf_lt
  have hfp := findPromoteIdxProg_framedTriple hval hfr hrep hcv h5
  have hrd := (show readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * bp.findPromoteIdx + 3) =
      bp.unresStack bp.findPromoteIdx from hrep.unresStack bp.findPromoteIdx hidx.2.1) ▸
    ft_rdBlk hval hfr (by omega : 4 * bp.findPromoteIdx + 3 < 4 * L.maxBlks)
  have hur_ft := unresRemoveAtProg_framedTriple_abs hval hwf hfr
    (hrep.hdr_unresLen ▸ hule) (hrep.hdr_unresLen ▸ hidx.2.1) (by
      rw [hrep.hdr_unresLen, hrep.unresStack _ (by omega)]
      exact hpl_lt)
  have hchain : Memory.FramedTriple w s₀
      (do unresRemoveAtProg (L, bp.findPromoteIdx)
          maybeStartPromoteWritesProg (L, (b, bp.unresStack bp.findPromoteIdx)))
      30 L.footprint
      (AbsPost L hval s₀ (maybeStartPromoteUpd L ((L.packedLayout hval).abs s₀.mem) bp b)) :=
    ft_abs_seq hur_ft (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1)
      (Set.union_subset L.reg_sub_fp.2.2.2.2.1 L.reg_sub_fp.2.1) fun _ f₁ hw₁ g₁ =>
      (maybeStartPromote_writes_abs hval hw₁ (f₁ ▸ hfr) hb hp_lt).mono le_rfl
        fun _ _ ⟨hr, ft, hwt, habs⟩ => ⟨hr, ft, hwt, by
          rw [habs, g₁, hrep.hdr_unresLen, hrep.unresStack _ (by omega)]
          rfl⟩
  dsimp only [maybeStartPromoteProg]
  exact Memory.FramedTriple.call_eq (c₂ := 32) hfp (Set.empty_subset _)
    (Memory.FramedTriple.call_eq (c₂ := 30) hrd (Set.empty_subset _)
      (hchain.mono le_rfl fun _ t ⟨hr, f, hw, habs⟩ =>
        let ⟨hrep', hbmo⟩ := maybeStartPromote_rep_of_abs hval hwf hw hrep hcv hcv' hb hc0 h5 habs
        ⟨hr, f, hw, hrep', hbmo⟩))

private def MaybeStartPromoteMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ b < L.M ∧ bp.actCode b = 0 ∧ 5 ≤ bp.unresLen

private theorem realizesBounded_startJobWrBkt2 :
    RealizesBounded .exact startJobWrBkt2Prog
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (pAct, code))) _ =>
        L.Valid w ∧ b < L.M ∧ pAct < L.maxBlks ∧ code < 2 ^ L.ptrBits) (fun _ _ => 0) := by
  realize [realizesBounded_wrBktMeta] cases ⟨L, ⟨b, ⟨pAct, code⟩⟩⟩
  all_goals
    obtain ⟨hval, hb, hP, hc⟩ := h
    have := hval.realize_bounds
    first
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega) | omega | fits

private theorem realizesBounded_maybeStartPromoteWrites :
    RealizesBounded .exact maybeStartPromoteWritesProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, pAct)) _ => L.Valid w ∧ b < L.M ∧ pAct < L.maxBlks) (fun _ _ => 0) := by
  realize [realizesBounded_wrBlkArr, realizesBounded_startJobWrBkt2] cases ⟨L, ⟨b, pAct⟩⟩
  all_goals
    obtain ⟨hval, hb, hP⟩ := h
    have := hval.realize_bounds
    first | exact (by decide : (1 : ℕ) < 3).trans_le (ptr_bounds hval).1 | omega | fits

private theorem realizesBounded_maybeStartPromote :
    RealizesBounded .exact maybeStartPromoteProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := Unit)) MaybeStartPromoteMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_findPromoteIdx, realizesBounded_rdBlkArr,
    realizesBounded_unresRemoveAt, realizesBounded_maybeStartPromoteWrites] cases ⟨L, b⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hc0, h5⟩ := h
    first
    | exact ⟨bp, hval, hfr, hrep, hcv, h5⟩ | exact hval | exact hb
    | (have hfp := (framedTriple_iff_realization.mp
         (findPromoteIdxProg_framedTriple hval hfr hrep hcv h5)).2.2.2
       have hidx := hcv.findPromoteIdx_spec h5
       have hbf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
       have hule : bp.unresLen ≤ L.maxBlks := hcv.unresLen_le_bFull.trans hbf_lt.le
       have hp_lt := (hcv.unres_fwd bp.findPromoteIdx hidx.2.1).1.trans hbf_lt
       have hpl_lt := (hcv.unres_fwd (bp.unresLen - 1) (by omega)).1.trans hbf_lt
       have := hval.bounds_for_omega
       simp only [client_simps, hfp.2, hfp.1, hrep.hdr_unresLen] at *
       first
       | exact hfr | exact hule | exact hidx.2.1
       | exact (hrep.unresStack (bp.unresLen - 1) (by omega)).symm ▸ hpl_lt
       | exact (show readPacked L.blkBase L.ptrBits L.w s.mem (4 * bp.findPromoteIdx + 3) =
           bp.unresStack bp.findPromoteIdx from hrep.unresStack bp.findPromoteIdx hidx.2.1).symm ▸
             hp_lt
       | omega | fits)

private def maybeStartDemoteReadProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × (ℕ × ℕ)))
  | (L, b) => do
    let q_b ← rdBktMetaProg (L, L.bktStride * b + 0)
    let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
    let hd_b ← rdBktMetaProg (L, L.bktStride * b + 2)
    let pAct ← rdSlabOfIdxProg (L, b * L.maxSlabs + (q_b - 1))
    pure (q_b, (r_b, (hd_b, pAct)))

private def maybeStartDemoteWrBkt5Prog :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog Unit
  | (L, (b, (q_b, (r_b, (hd_b, pAct))))) => do
    wrBktMetaProg (L, (L.bktStride * b + 0, q_b - 1))
    wrBktMetaProg (L, (L.bktStride * b + 1, r_b + L.K))
    wrBktMetaProg (L, (L.bktStride * b + 2, (hd_b + 5 * L.K) % (6 * L.K)))
    startJobWrBkt2Prog (L, (b, (pAct, 2 * L.K)))

private def maybeStartDemoteWritesProg :
    BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))) → Memory.Prog Unit
  | (L, (b, (q_b, (r_b, (hd_b, pAct))))) => do
    maybeStartDemoteWrBkt5Prog (L, (b, (q_b, (r_b, (hd_b, pAct)))))
    wrBlkArrProg (L, (4 * pAct, 2))
    wrBlkArrProg (L, (4 * pAct + 1, b))

private def maybeStartDemoteProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    let st ← maybeStartDemoteReadProg (L, b)
    allocTbForProg (L, st.2.2.2)
    maybeStartDemoteWritesProg (L, (b, st))

@[local simp] private abbrev maybeStartDemoteBkt5Upd (L : BlockPoolLayout) (g : BlockPoolCell → ℕ)
    (b q_b r_b hd_b pAct : ℕ) : BlockPoolCell → ℕ :=
  startJobWrBkt2Upd L (Function.update (Function.update (Function.update g
    (.bktMeta (L.bktStride * b + 0)) (q_b - 1))
    (.bktMeta (L.bktStride * b + 1)) (r_b + L.K))
    (.bktMeta (L.bktStride * b + 2)) ((hd_b + 5 * L.K) % (6 * L.K))) b pAct (2 * L.K)

@[local simp] private abbrev maybeStartDemoteWrUpd (L : BlockPoolLayout) (g : BlockPoolCell → ℕ)
    (b q_b r_b hd_b pAct : ℕ) : BlockPoolCell → ℕ :=
  startJobWrBlk2Upd (maybeStartDemoteBkt5Upd L g b q_b r_b hd_b pAct) b pAct

@[local simp] private abbrev maybeStartDemoteUpd (L : BlockPoolLayout) (g : BlockPoolCell → ℕ)
    (bp : BlockPoolState) (b : ℕ) : BlockPoolCell → ℕ :=
  let P := bp.slabOf b (bp.q b - 1)
  let tb := if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater
  let g₁ := if 0 < bp.freeTbTop then Function.update g (.hdr 3) (bp.freeTbTop - 1)
    else Function.update g (.hdr 2) (bp.tbHighWater + 1)
  let g₂ := Function.update (Function.update g₁ (.blk (4 * P + 2)) tb)
    (.tailRing (6 * L.M * L.K + 2 * tb + 1)) P
  maybeStartDemoteWrUpd L g₂ b (bp.q b) (bp.r b) (bp.head b) P

private theorem maybeStartDemote_writes_abs {w b q_b r_b hd_b pAct : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hb : b < L.M) (hP : pAct < L.maxBlks)
    (hq : q_b - 1 < 2 ^ L.ptrBits) (hr : r_b + L.K < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀
      (maybeStartDemoteWritesProg (L, (b, (q_b, (r_b, (hd_b, pAct))))))
      28 (L.bktMetaReg ∪ L.blkReg)
      (AbsPost L hval s₀
        (maybeStartDemoteWrUpd L ((L.packedLayout hval).abs s₀.mem) b q_b r_b hd_b pAct)) := by
  have hpb := ptr_bounds hval
  have hK := hval.hK
  have h2K : 2 * L.K < 2 ^ L.ptrBits := (by omega : 2 * L.K < 6 * L.K).trans_le hpb.2.2.1
  have hhd_ptr : (hd_b + 5 * L.K) % (6 * L.K) < 2 ^ L.ptrBits :=
    (Nat.mod_lt _ (by omega : 0 < 6 * L.K)).trans_le hpb.2.2.1
  dsimp only [maybeStartDemoteWritesProg]
  exact ft_abs_seq (c₂ := 8)
    (by
      dsimp only [maybeStartDemoteWrBkt5Prog]
      exact ft_abs_wr (c₂ := 16) (ft_wrBktMeta_abs hval hwf hfr
          (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by decide)) hq) rfl
          Set.Subset.rfl Set.Subset.rfl fun _ f₁ hw₁ g₁ =>
        ft_abs_wr (c₂ := 12) (ft_wrBktMeta_abs hval hw₁ (f₁ ▸ hfr)
            (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by decide)) hr) g₁
          Set.Subset.rfl Set.Subset.rfl fun _ f₂ hw₂ g₂ =>
          ft_abs_wr (c₂ := 8) (ft_wrBktMeta_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr)
              (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by decide)) hhd_ptr) g₂
            Set.Subset.rfl Set.Subset.rfl fun _ f₃ hw₃ g₃ =>
            (startJob_wrBkt2_abs hval hw₃ (f₃ ▸ f₂ ▸ f₁ ▸ hfr) hb hP h2K).mono le_rfl
              fun _ _ ⟨hr', ft, hwt, habs⟩ => ⟨hr', ft, hwt, by simpa only [g₃] using habs⟩)
    Set.subset_union_left Set.subset_union_right fun _ f₄ hw₄ g₄ =>
    (startJob_wrBlk2_abs hval hw₄ (f₄ ▸ hfr) hb hP).mono le_rfl
      fun _ _ ⟨hr', ft, hwt, habs⟩ => ⟨hr', ft, hwt, by simpa only [g₄] using habs⟩

private theorem maybeStartDemote_bFull (bp : BlockPoolState) (b : ℕ) :
    (BlockPoolState.maybeStartDemoteState bp b).bFull = bp.bFull := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  unfold BlockPoolState.bFull BlockPoolState.maybeStartDemoteState
  rw [hf.nSide, hf.K]

private theorem maybeStartDemote_actCur {bp : BlockPoolState} (hv : bp.CoreValid) {b b' : ℕ} :
    (BlockPoolState.maybeStartDemoteState bp b).actCur b' =
      if b' = b then bp.K else bp.actCur b' := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hK := hv.K_pos
  by_cases he : b' = b
  · subst he
    rw [ite_eq_left rfl, BlockPoolState.actCur_of_val (Function.update_self ..)]
    have hKm : (BlockPoolState.maybeStartDemoteState bp b').K = bp.K := hf.K
    simp only [hKm, ite_eq_right (by omega : 2 * bp.K ≠ 0),
      ite_eq_right (by omega : ¬ 2 * bp.K ≤ bp.K)]
    omega
  · rw [ite_eq_right he]
    exact BlockPoolState.actCur_of_eq hf.K
      ((Function.update_of_ne he ..).trans (congrFun hf.actCode b'))

private theorem maybeStartDemote_ring_back {bp : BlockPoolState} (hv : bp.CoreValid) {b b' k : ℕ}
    (hc0 : bp.actCode b = 0) (hge : (BlockPoolState.maybeStartDemoteState bp b).actCur b' ≤ k)
    (hlt : k < (BlockPoolState.maybeStartDemoteState bp b).r b') :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    ∃ k', bp.actCur b' ≤ k' ∧ k' < bp.r b' ∧
      (bp'.head b' + k) % (6 * bp.K) = (bp.head b' + k') % (6 * bp.K) ∧
      bp'.tailRing b' ((bp'.head b' + k) % (6 * bp.K)) =
        bp.tailRing b' ((bp.head b' + k') % (6 * bp.K)) := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hKpos := hv.K_pos
  rw [maybeStartDemote_actCur hv] at hge
  by_cases he : b' = b
  · subst he
    rw [ite_eq_left rfl] at hge
    have hcur0 : bp.actCur b' = 0 := by rw [BlockPoolState.actCur_of_val hc0, ite_eq_left rfl]
    have hlt' : k < bp.r b' + bp.K :=
      (Function.update_self .. : (BlockPoolState.maybeStartDemoteState bp b').r b' = _) ▸ hlt
    have hidx : ((BlockPoolState.maybeStartDemoteState bp b').head b' + k) % (6 * bp.K) =
        (bp.head b' + (k - bp.K)) % (6 * bp.K) := by
      dsimp only [BlockPoolState.maybeStartDemoteState]
      rw [Function.update_self, Nat.mod_add_mod,
        show bp.head b' + 5 * bp.K + k = 6 * bp.K + (bp.head b' + (k - bp.K)) by omega,
        Nat.add_mod_left]
    exact ⟨k - bp.K, hcur0 ▸ Nat.zero_le _, by omega, hidx, by
      rw [hidx]
      exact congrFun (congrFun hf.tailRing b') _⟩
  · rw [ite_eq_right he] at hge
    have hr_o : (BlockPoolState.maybeStartDemoteState bp b).r b' = bp.r b' :=
      (Function.update_of_ne he ..).trans (congrFun hf.r b')
    have hhd_o : (BlockPoolState.maybeStartDemoteState bp b).head b' = bp.head b' :=
      (Function.update_of_ne he ..).trans (congrFun hf.head b')
    exact ⟨k, hge, hr_o ▸ hlt, by rw [hhd_o], by
      rw [hhd_o]
      exact congrFun (congrFun hf.tailRing b') _⟩

private theorem maybeStartDemote_liveTail {bp : BlockPoolState} (hv : bp.CoreValid) {b u : ℕ}
    (hc0 : bp.actCode b = 0) (hu : (BlockPoolState.maybeStartDemoteState bp b).LiveTail u) :
    bp.LiveTail u := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  obtain ⟨b', hb', k, hge, hlt, htr⟩ := hu
  obtain ⟨k', hge', hlt', _, htr'⟩ := maybeStartDemote_ring_back hv hc0 hge hlt
  exact ⟨b', hf.M ▸ hb', k', hge', hlt', htr'.symm.trans (hf.K ▸ htr)⟩

private theorem maybeStartDemote_hdr_blk_abs {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (a₀ : BlockPoolAbsRep L bp g₀)
    (hg : g = maybeStartDemoteUpd L g₀ bp b) :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    (∀ j < 8, g (.hdr j) = bp'.hdrVal j) ∧
    (∀ P ≤ bp'.bFull, g (.blk (4 * P)) = bp'.blkTag P ∧
      (P < bp'.bFull → g (.blk (4 * P + 1)) = bp'.blkMeta1 P) ∧
      g (.blk (4 * P + 2)) = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, g (.blk (4 * i + 3)) = bp'.unresStack i) := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hbf := maybeStartDemote_bFull bp b
  let tb := if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater
  have hblk : ∀ ix, g (.blk ix) =
      Function.update (Function.update (Function.update (fun i => g₀ (.blk i))
        (4 * bp.slabOf b (bp.q b - 1) + 2) tb) (4 * bp.slabOf b (bp.q b - 1)) 2)
        (4 * bp.slabOf b (bp.q b - 1) + 1) b ix := fun _ => by
      simp only [hg, maybeStartDemoteUpd, maybeStartDemoteWrUpd, maybeStartDemoteBkt5Upd,
        startJobWrBlk2Upd, startJobWrBkt2Upd, Function.update_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true, ite_apply, ite_self, BlockPoolCell.update_blk]
      rfl
  refine ⟨fun j hj => match j, hj, a₀.hdr j hj with
      | 2, _, h0 => by
        dsimp only [BlockPoolState.hdrVal, BlockPoolState.maybeStartDemoteState]
        unfold BlockPoolState.allocTbFor
        split_ifs with hp
        · simpa [hg, hp, BlockPoolState.hdrVal] using h0
        · simp [hg, hp]
      | 3, _, h0 => by
        dsimp only [BlockPoolState.hdrVal, BlockPoolState.maybeStartDemoteState]
        unfold BlockPoolState.allocTbFor
        split_ifs with hp
        · simp [hg, hp]
        · simpa [hg, hp, BlockPoolState.hdrVal] using h0
      | 0, _, h0 | 1, _, h0 | 4, _, h0 | 5, _, h0 | 6, _, h0 | 7, _, h0 => by
        simpa [hg, ite_apply, BlockPoolState.hdrVal, BlockPoolState.maybeStartDemoteState,
          hf.nSide, hf.unresLen, hf.topSwapAct, hf.topSwapSrc, hf.topSwapDst, hf.topSwapCur]
          using h0,
    fun P hP => by
      rw [hbf] at hP
      rw [hblk, hblk, hblk]
      rcases eq_or_ne P (bp.slabOf b (bp.q b - 1)) with rfl | hne
      · exact ⟨by simp [BlockPoolState.maybeStartDemoteState],
          fun _ => by simp [BlockPoolState.maybeStartDemoteState],
          by update_simp using (bp.allocTbFor_meta2_top _).1.symm⟩
      · exact ⟨by
            dsimp only [BlockPoolState.maybeStartDemoteState]
            rw [Function.update_of_ne hne, hf.blkTag]
            update_simp using a₀.blkTag P hP,
          fun hPlt => by
            dsimp only [BlockPoolState.maybeStartDemoteState]
            rw [Function.update_of_ne hne, hf.blkMeta1]
            update_simp using a₀.blkMeta1 P (hbf ▸ hPlt),
          (hf.blkMeta2_ne P hne).symm ▸ by update_simp using a₀.blkMeta2 P hP⟩,
    fun i hi => by
      rw [hblk]
      rw [show (BlockPoolState.maybeStartDemoteState bp b).unresLen = bp.unresLen from hf.unresLen]
        at hi
      rw [show (BlockPoolState.maybeStartDemoteState bp b).unresStack = bp.unresStack from
        hf.unresStack]
      update_simp using a₀.unresStack i hi⟩

private theorem maybeStartDemote_bkt_tr_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hval : L.Valid w) (hK : bp.K = L.K) (hcv : bp.CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b = 0) (a₀ : BlockPoolAbsRep L bp g₀)
    (hg : g = maybeStartDemoteUpd L g₀ bp b) :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    (∀ b' < L.M, ∀ j < 5, (j = 4 → bp'.actCode b' ≠ 0) →
      g (.bktMeta (L.bktStride * b' + j)) = bp'.bktMetaVal b' j) ∧
    (∀ b' < L.M, ∀ k, bp'.actCur b' ≤ k → k < bp'.r b' →
      g (.tailRing (b' * (6 * L.K) + (bp'.head b' + k) % (6 * L.K))) =
        bp'.tailRing b' ((bp'.head b' + k) % (6 * L.K))) ∧
    (∀ i < bp'.freeTbTop,
      g (.tailRing (6 * L.M * L.K + 2 * i)) = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      g (.tailRing (6 * L.M * L.K + 2 * bp'.blkMeta2 P + 1)) =
        bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have htop := bp.allocTbFor_meta2_top (bp.slabOf b (bp.q b - 1))
  let tb := if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater
  have htr : ∀ ix, g (.tailRing ix) =
      Function.update (fun i => g₀ (.tailRing i)) (6 * L.M * L.K + 2 * tb + 1)
        (bp.slabOf b (bp.q b - 1)) ix := fun _ => by
    by_cases hp : 0 < bp.freeTbTop <;> simp [hg, tb, hp]
  refine ⟨a₀.bktMeta_single hval hb
      (fun b' h => (Function.update_of_ne h ..).trans (congrFun hf.q b'))
      (fun b' h => (Function.update_of_ne h ..).trans (congrFun hf.r b'))
      (fun b' h => (Function.update_of_ne h ..).trans (congrFun hf.head b'))
      (fun b' h => (Function.update_of_ne h ..).trans (congrFun hf.actCode b'))
      (fun b' h => (Function.update_of_ne h ..).trans (congrFun hf.actBlk b'))
      (fun _ _ hne => by
        have h0 : _ ≠ L.bktStride * b := hne 0 (by decide)
        simp [hg, ite_apply, hne, h0])
      (fun _ => by simp [hg, BlockPoolState.maybeStartDemoteState])
      (fun _ => by simp [hg, BlockPoolState.maybeStartDemoteState, hK])
      (fun _ => by simp [hg, BlockPoolState.maybeStartDemoteState, hK])
      (fun _ => by simp [hg, BlockPoolState.maybeStartDemoteState, hK])
      (fun _ _ => by simp [hg, BlockPoolState.maybeStartDemoteState]),
    fun b' hb' k hge hlt => by
      rw [htr, Function.update_of_ne (Nat.add_assoc .. ▸
        (BlockPoolLayout.tailRing_slot_ne_tb hb'
          (Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos))).symm)]
      obtain ⟨k', hge', hlt', hidx, htr'⟩ := maybeStartDemote_ring_back hcv hc0 hge hlt
      rw [← hK, htr', hidx, hK]
      exact a₀.bkt_tailRing b' hb' k' hge' hlt',
    fun i hi => by
      rw [htr]
      dsimp only [BlockPoolState.maybeStartDemoteState] at hi ⊢
      update_simp using (a₀.freeTbStack i (hi.trans_le htop.2.2.1)).trans
        (congrFun htop.2.2.2 i).symm,
    fun P hP ht => by
      rw [htr]
      rw [maybeStartDemote_bFull] at hP
      rcases eq_or_ne P (bp.slabOf b (bp.q b - 1)) with rfl | hne
      · rw [show (BlockPoolState.maybeStartDemoteState bp b).blkMeta2 (bp.slabOf b (bp.q b - 1)) =
              tb from htop.1,
          show (BlockPoolState.maybeStartDemoteState bp b).tbPhysBlk tb = _ from htop.2.1]
        update_simp
      · have ht_old : bp.blkTag P = 0 ∨ bp.blkTag P = 2 := by
          simpa only [BlockPoolState.maybeStartDemoteState, Function.update_of_ne hne, hf.blkTag]
            using ht
        have hne_tb := (hcv.allocTbFor_tb_ne hP ht_old).symm
        rw [show (BlockPoolState.maybeStartDemoteState bp b).blkMeta2 P = bp.blkMeta2 P from
          hf.blkMeta2_ne P hne]
        refine (Function.update_of_ne (by omega) _ _).trans ((a₀.tbPhysBlk P hP ht_old).trans ?_)
        dsimp only [BlockPoolState.maybeStartDemoteState]
        unfold BlockPoolState.allocTbFor
        split_ifs at hne_tb ⊢ <;> exact (Function.update_of_ne hne_tb ..).symm⟩

private theorem maybeStartDemote_rep_of_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hwt : Memory.WellFormed w t) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hcv' : (BlockPoolState.maybeStartDemoteState bp b).CoreValid) (hb : b < L.M)
    (hc0 : bp.actCode b = 0)
    (habs : (L.packedLayout hval).abs t.mem =
      maybeStartDemoteUpd L ((L.packedLayout hval).abs s₀.mem) bp b) :
    BlockPoolRep L (BlockPoolState.maybeStartDemoteState bp b) t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have a₀ := hrep.to_absRep hval hwf₀ hcv
  have hhb := maybeStartDemote_hdr_blk_abs a₀ habs
  have hbt := maybeStartDemote_bkt_tr_abs hval hrep.K_eq hcv hb hc0 a₀ habs
  have hto : ∀ ix, (L.packedLayout hval).abs t.mem (.tailOwner ix) =
      (L.packedLayout hval).abs s₀.mem (.tailOwner ix) := fun _ => by simp [habs, ite_apply]
  refine ⟨BlockPoolRep.of_absRep hval hwt hcv' (hf.M.trans hrep.M_eq) (hf.K.trans hrep.K_eq)
      (hf.maxSlabs.trans hrep.maxSlabs_eq) (hf.nSide ▸ hrep.nSide_lt)
      { hdr := hhb.1, bktMeta := hbt.1
        bkt_slabOf := fun b' hb' vp hvp => by
          have hvp0 : vp < bp.q b' := by
            by_cases he : b' = b
            · subst he
              have : (BlockPoolState.maybeStartDemoteState bp b').q b' = bp.q b' - 1 :=
                Function.update_self ..
              omega
            · exact ((Function.update_of_ne he ..).trans (congrFun hf.q b')) ▸ hvp
          simpa [habs, ite_apply, BlockPoolState.maybeStartDemoteState] using
            (a₀.bkt_slabOf b' hb' vp hvp0).trans (congrFun (congrFun hf.slabOf b') vp).symm
        bkt_tailRing := hbt.2.1, blkTag := fun P hP => (hhb.2.1 P hP).1
        blkMeta1 := fun P hP => (hhb.2.1 P hP.le).2.1 hP, blkMeta2 := fun P hP => (hhb.2.1 P hP).2.2
        unresStack := hhb.2.2, freeTbStack := hbt.2.2.1, tbPhysBlk := hbt.2.2.2
        tailOwnerBkt := fun u hu => (hto _).trans
          ((a₀.tailOwnerBkt u (maybeStartDemote_liveTail hcv hc0 hu)).trans
            (congrFun hf.tailOwnerBkt u).symm)
        tailOwnerRing := fun u hu => (hto _).trans
          ((a₀.tailOwnerRing u (maybeStartDemote_liveTail hcv hc0 hu)).trans
            (congrFun hf.tailOwnerRing u).symm) },
    BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun b' _ s hs5 hslt => by
      have hne := fun j hj =>
        BlockPoolLayout.bktMeta_slot_ne_other (b' := b') (b := b) (j := j) hj hs5 hslt
      have h0 : L.bktStride * b' + s ≠ L.bktStride * b := hne 0 (by decide)
      simp [habs, ite_apply, hne, h0]⟩

private theorem maybeStartDemote_setup {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hq_pos : 0 < bp.q b) :
    bp.slabOf b (bp.q b - 1) < L.maxBlks ∧ s₀.mem (L.hdrBase + 3) ≤ 8 * L.M ∧
    (0 < s₀.mem (L.hdrBase + 3) →
      L.rdFreeTbStack s₀.mem (s₀.mem (L.hdrBase + 3) - 1) < 8 * L.M) ∧
    (s₀.mem (L.hdrBase + 3) = 0 → s₀.mem (L.hdrBase + 2) < 8 * L.M) ∧
    bp.q b - 1 < 2 ^ L.ptrBits ∧ bp.r b + L.K < 2 ^ L.ptrBits := by
  have hM := hrep.M_eq
  have hK := hrep.K_eq
  have hpb := ptr_bounds hval
  have hvp_lt : bp.q b - 1 < bp.q b := Nat.sub_lt hq_pos Nat.one_pos
  have hbf_lt := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  have hP_lt : bp.slabOf b (bp.q b - 1) < L.maxBlks :=
    (hcv.slab_fwd b (hM ▸ hb) (bp.q b - 1) hvp_lt).1.trans hbf_lt
  have hr_lt : bp.r b < 6 * L.K := hK ▸ (hcv.bkt_bounds b (hM ▸ hb)).2.1
  refine ⟨hP_lt, hrep.hdr_freeTbTop ▸ hM ▸ hcv.freeTbTop_le_max,
    fun hp => by
      rw [hrep.hdr_freeTbTop] at hp ⊢
      rw [hrep.freeTbStack _ (by omega)]
      exact hM ▸ hcv.freeTbStack_top_lt hp,
    fun hz => by
      rw [hrep.hdr_freeTbTop] at hz
      rw [hrep.hdr_tbHighWater, ← hM]
      exact hcv.tbHighWater_lt_of_freeTbTop_zero hz,
    (hvp_lt.trans_le (hcv.bkt_bounds b (hM ▸ hb)).1).trans (hrep.maxSlabs_eq ▸ hpb.2.2.2.2.2.1),
    (by omega : bp.r b + L.K < 8 * L.K).trans_le ((Nat.le_mul_of_pos_left _ hval.hM).trans (by
      rw [show 8 * L.M * L.K = L.M * (8 * L.K) by ring] at hpb
      exact hpb.2.2.2.2.1))⟩

private theorem maybeStartDemoteRead_ft {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M) (hq_pos : 0 < bp.q b) :
    Memory.FramedTriple w s₀ (maybeStartDemoteReadProg (L, b)) 8 ∅ fun r t =>
      r = (bp.q b, (bp.r b, (bp.head b, bp.slabOf b (bp.q b - 1)))) ∧ t = s₀ := by
  have hvp_lt : bp.q b - 1 < bp.q b := Nat.sub_lt hq_pos Nat.one_pos
  have hq_le : bp.q b ≤ L.maxSlabs := hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1
  have hso : Memory.FramedTriple w s₀ (rdSlabOfIdxProg (L, b * L.maxSlabs + (bp.q b - 1))) 2 ∅
      fun r t => r = bp.slabOf b (bp.q b - 1) ∧ t = s₀ :=
    (ft_rdSlabOf hval hfr (BlockPoolLayout.slabOf_idx_lt hb (hvp_lt.trans_le hq_le))).mono le_rfl
      fun _ _ h => ⟨h.1.trans (hrep.bkt_slabOf b hb (bp.q b - 1) hvp_lt), h.2⟩
  have hq_rd := hrep.bkt_q b hb ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega))
  have hr_rd := hrep.bkt_r b hb ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega))
  have hhd_rd := hrep.bkt_head b hb ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega))
  unfold maybeStartDemoteReadProg
  framed_triple

private theorem maybeStartDemoteProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hcv' : (BlockPoolState.maybeStartDemoteState bp b).CoreValid)
    (hb : b < L.M) (hc0 : bp.actCode b = 0) (hq_pos : 0 < bp.q b) :
    Memory.FramedTriple w s₀ (maybeStartDemoteProg (L, b)) 48 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (BlockPoolState.maybeStartDemoteState bp b) t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  obtain ⟨hP_lt, hft_le, hpop, hnew, hq_fit, hr_fit⟩ :=
    maybeStartDemote_setup hval hrep hcv hb hq_pos
  have hrd := maybeStartDemoteRead_ft hval hfr hrep hcv hb hq_pos
  have htb_mem : (if 0 < s₀.mem (L.hdrBase + 3) then
      L.rdFreeTbStack s₀.mem (s₀.mem (L.hdrBase + 3) - 1) else s₀.mem (L.hdrBase + 2)) =
      if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater := by
    rw [hrep.hdr_freeTbTop, hrep.hdr_tbHighWater]
    split_ifs with hp
    · exact hrep.freeTbStack _ (Nat.sub_lt hp Nat.one_pos)
    · rfl
  have hchain : Memory.FramedTriple w s₀
      (do allocTbForProg (L, bp.slabOf b (bp.q b - 1))
          maybeStartDemoteWritesProg
            (L, (b, (bp.q b, (bp.r b, (bp.head b, bp.slabOf b (bp.q b - 1)))))))
      40 L.footprint
      (AbsPost L hval s₀ (maybeStartDemoteUpd L ((L.packedLayout hval).abs s₀.mem) bp b)) :=
    ft_abs_seq (allocTbForProg_framedTriple_abs hval hwf hfr hP_lt hft_le hpop hnew)
      (Set.union_subset (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1)
        L.reg_sub_fp.2.2.2.1)
      (Set.union_subset L.reg_sub_fp.2.1 L.reg_sub_fp.2.2.2.2.1) fun _ f₁ hw₁ g₁ =>
      (maybeStartDemote_writes_abs hval hw₁ (f₁ ▸ hfr) hb hP_lt hq_fit hr_fit).mono le_rfl
        fun _ _ ⟨hr, ft, hwt, habs⟩ => ⟨hr, ft, hwt, by
          rw [habs, g₁, htb_mem, hrep.hdr_freeTbTop, hrep.hdr_tbHighWater]⟩
  dsimp only [maybeStartDemoteProg]
  exact Memory.FramedTriple.call_eq (c₂ := 40) hrd (Set.empty_subset _)
    (hchain.mono le_rfl fun _ t ⟨hr, f, hw, habs⟩ =>
      let ⟨hrep', hbmo⟩ := maybeStartDemote_rep_of_abs hval hwf hw hrep hcv hcv' hb hc0 habs
      ⟨hr, f, hw, hrep', hbmo⟩)

private def MaybeStartDemoteMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ b < L.M ∧ bp.actCode b = 0 ∧ 0 < bp.q b

private theorem realizesBounded_maybeStartDemoteRead :
    RealizesBounded .exact maybeStartDemoteReadProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ)))) MaybeStartDemoteMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_rdBktMeta, realizesBounded_rdSlabOfIdx] cases ⟨L, b⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hc0, hq_pos⟩ := h
    have hvp_lt := Nat.sub_lt hq_pos Nat.one_pos
    have hq_le : bp.q b ≤ L.maxSlabs := hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1
    have := hval.realize_bounds
    try simp only [client_simps, hrep.bkt_q₀ b hb] at *
  all_goals first
    | exact hval | exact BlockPoolLayout.bktMeta_base_lt hval hb
    | exact BlockPoolLayout.bktMeta_base_fit hval hb
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | exact BlockPoolLayout.slabOf_idx_lt hb (hvp_lt.trans_le hq_le)
    | (have : b * L.maxSlabs + L.maxSlabs ≤ L.M * L.maxSlabs := by stride_omega
       first | omega | fits)

private theorem realizesBounded_maybeStartDemoteWrBkt5 :
    RealizesBounded .exact maybeStartDemoteWrBkt5Prog
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (q_b, (r_b, (hd_b, pAct))))) _ =>
        L.Valid w ∧ b < L.M ∧ pAct < L.maxBlks ∧ 1 ≤ q_b ∧
        q_b - 1 < 2 ^ L.ptrBits ∧ r_b + L.K < 2 ^ L.ptrBits ∧ hd_b < 6 * L.K ∧ Fits w (6 * L.K))
      (fun _ _ => 0) := by
  realize [realizesBounded_wrBktMeta, realizesBounded_startJobWrBkt2] cases
    ⟨L, ⟨b, ⟨q_b, ⟨r_b, ⟨hd_b, pAct⟩⟩⟩⟩⟩
  all_goals
    obtain ⟨hval, hb, hP, hq1, hq_f, hr_f, hhd_lt, h6K_f⟩ := h
    have hpb := ptr_bounds hval
    have := hval.realize_bounds
    first
    | exact BlockPoolLayout.bktMeta_base_lt hval hb
    | exact BlockPoolLayout.bktMeta_base_fit hval hb
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | exact (by omega : 2 * L.K < 6 * L.K).trans_le hpb.2.2.1 | omega | fits

private theorem realizesBounded_maybeStartDemoteWrites :
    RealizesBounded .exact maybeStartDemoteWritesProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (q_b, (r_b, (hd_b, pAct))))) _ =>
        L.Valid w ∧ b < L.M ∧ pAct < L.maxBlks ∧ 1 ≤ q_b ∧
        q_b - 1 < 2 ^ L.ptrBits ∧ r_b + L.K < 2 ^ L.ptrBits ∧ hd_b < 6 * L.K ∧ Fits w (6 * L.K))
      (fun _ _ => 0) := by
  realize [realizesBounded_maybeStartDemoteWrBkt5, realizesBounded_wrBlkArr] cases
    ⟨L, ⟨b, ⟨q_b, ⟨r_b, ⟨hd_b, pAct⟩⟩⟩⟩⟩
  all_goals
    obtain ⟨hval, hb, hP, hq1, hq_f, hr_f, hhd_lt, h6K_f⟩ := h
    have := hval.realize_bounds
    first | omega | fits

private theorem realizesBounded_maybeStartDemote :
    RealizesBounded .exact maybeStartDemoteProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := Unit)) MaybeStartDemoteMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_maybeStartDemoteRead, realizesBounded_allocTbFor,
    realizesBounded_maybeStartDemoteWrites] cases ⟨L, b⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hc0, hq_pos⟩ := h
    first
    | exact hval | exact hb
    | (obtain ⟨hP_lt, hft_le, hpop, hnew, hq_fit, hr_fit⟩ :=
         maybeStartDemote_setup hval hrep hcv hb hq_pos
       obtain ⟨hrd_res, hrd_st⟩ := (framedTriple_iff_realization.mp
         (maybeStartDemoteRead_ft hval hfr hrep hcv hb hq_pos)).2.2.2
       try simp only [hrd_st, hrd_res]
       have := hrep.K_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.2.1
       have := hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1
       have := hrep.K_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
       have := hval.bounds_for_omega
       first | assumption | omega | fits)

private def maybeStartBktJobProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    let c ← rdBktMetaProg (L, L.bktStride * b + 3)
    if c ≠ 0 then
      pure ()
    else
      let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
      let q_b ← rdBktMetaProg (L, L.bktStride * b)
      let ulen ← Memory.read (L.hdrBase + 1)
      if 5 * L.K ≤ r_b ∧ q_b < L.maxSlabs ∧ 5 ≤ ulen then
        maybeStartPromoteProg (L, b)
      else if 0 < q_b ∧ 2 * r_b ≤ 7 * L.K then
        maybeStartDemoteProg (L, b)
      else
        pure ()

private theorem maybeStartBktJobProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) :
    Memory.FramedTriple w s₀ (maybeStartBktJobProg (L, b)) 55 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.maybeStartBktJob b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hK := hrep.K_eq
  have hms := hrep.maxSlabs_eq
  have hrc := hrep.bkt_actCode b hb ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega))
  unfold maybeStartBktJobProg
  by_cases hc : bp.actCode b ≠ 0
  · unfold BlockPoolState.maybeStartBktJob
    rw [ite_eq_left hc]
    framed_triple [ite_eq_left hc]
    exact ⟨rfl, rfl, hwf, hrep, BlockPoolLayout.BktMetaOtherFrame.refl L _⟩
  · have hc0 : bp.actCode b = 0 := not_not.mp hc
    have hrr := hrep.bkt_r b hb ▸ ft_rdBktMeta hval hfr
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega))
    have hrq := hrep.bkt_q b hb ▸ ft_rdBktMeta hval hfr
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega))
    by_cases hp : 5 * L.K ≤ bp.r b ∧ bp.q b < L.maxSlabs ∧ 5 ≤ bp.unresLen
    · have hcv' := (hcv.maybeStartBktJob_spec (hrep.M_eq ▸ hb)).coreValid
      unfold BlockPoolState.maybeStartBktJob at hcv' ⊢
      rw [ite_eq_right hc, ite_eq_left (by rwa [hK, hms])] at hcv' ⊢
      obtain ⟨_, _, -, -, hmp, -, hpost⟩ :=
        (maybeStartPromoteProg_framedTriple hval hwf hfr hrep hcv hcv' hb hc0 hp.2.2).exists_eq
      framed_triple [hc, hrep.hdr_unresLen, hp]
    · by_cases hd : 0 < bp.q b ∧ 2 * bp.r b ≤ 7 * L.K
      · have hcv' := (hcv.maybeStartBktJob_spec (hrep.M_eq ▸ hb)).coreValid
        unfold BlockPoolState.maybeStartBktJob at hcv' ⊢
        rw [ite_eq_right hc, ite_eq_right (by rwa [hK, hms]), ite_eq_left (by rwa [hK])] at hcv' ⊢
        obtain ⟨_, _, -, -, hmd, -, hpost⟩ :=
          (maybeStartDemoteProg_framedTriple hval hwf hfr hrep hcv hcv' hb hc0 hd.1).exists_eq
        framed_triple [hc, hrep.hdr_unresLen, hp, hd]
      · unfold BlockPoolState.maybeStartBktJob
        rw [ite_eq_right hc, ite_eq_right (by rwa [hK, hms]), ite_eq_right (by rwa [hK])]
        framed_triple [hc, hrep.hdr_unresLen, hp, hd]
        exact ⟨rfl, rfl, hwf, hrep, BlockPoolLayout.BktMetaOtherFrame.refl L _⟩

private def MaybeStartBktJobMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ b < L.M

private theorem realizesBounded_maybeStartBktJob :
    RealizesBounded .exact maybeStartBktJobProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := Unit)) MaybeStartBktJobMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_rdBktMeta, realizesBounded_maybeStartPromote,
    realizesBounded_maybeStartDemote]
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, hb⟩ := h
    have := hval.bounds_for_omega
    try simp only [client_simps, hrep.bkt_actCode b hb, hrep.bkt_r b hb, hrep.bkt_q₀ b hb,
      hrep.hdr_unresLen] at *
  all_goals first
    | exact hval | exact BlockPoolLayout.bktMeta_base_lt hval hb
    | exact BlockPoolLayout.bktMeta_base_fit hval hb
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | (have := (BlockPoolLayout.inFrontier_bounds hfr).1
       have := hval.realize_bounds
       have := hrep.K_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
       have : 12 * L.K ≤ 16 * L.M * L.K :=
         Nat.mul_le_mul_right L.K (Nat.le_trans (by decide) (Nat.le_mul_of_pos_right 16 hval.hM))
       first
       | exact ⟨by omega, by omega⟩ | exact ⟨bp, hval, hfr, hrep, hcv, hb, by omega, by omega⟩
       | omega | fits)

private theorem bktTickOne_prom_q_lt {w b t : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    (hval : L.Valid w) (hM : bp.M = L.M) (hK : bp.K = L.K) (hms : bp.maxSlabs = L.maxSlabs)
    (hsi : bp.StepInv b t) (hb : b < L.M)
    (hcK : (bp.maybeStartBktJob b).actCode b = L.K) :
    (bp.maybeStartBktJob b).q b < L.maxSlabs := by
  unfold BlockPoolState.maybeStartBktJob at hcK ⊢
  by_cases hc0 : bp.actCode b ≠ 0
  · rw [ite_eq_left hc0] at hcK ⊢
    exact hms ▸ hsi.core.prom_q_lt_of_bktCount_le (hM ▸ hb) (hsi.bktCount_le _ (hM ▸ hb))
      (Or.inr (hK ▸ hcK))
  · rw [ite_eq_right hc0] at hcK ⊢
    have hK64 := hval.hK
    split_ifs at hcK
    · have h1 : (1 : ℕ) = L.K := by simpa [BlockPoolState.maybeStartPromoteState] using hcK
      omega
    · have h2 : 2 * L.K = L.K := by simpa [BlockPoolState.maybeStartDemoteState, hK] using hcK
      omega
    · rw [not_not.mp hc0] at hcK
      omega

/-- Compiled metadata program for `BlockPoolState.bktTickOne`, returning the encoded optional
physical-swap descriptor (`encOptSwap`). -/
def bktTickOneMetaProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, b) => do
    maybeStartBktJobProg (L, b)
    actStepOneProg (L, b)

/-- Unconditional nonzero cost lower bound for `bktTickOneMetaProg`. -/
theorem memoryCost_bktTickOneMetaProg (x : BlockPoolLayout × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (bktTickOneMetaProg x) s := by
  rcases x with ⟨L, b⟩
  prog_cost [bktTickOneMetaProg, maybeStartBktJobProg, rdBktMetaProg, readPackedGenProg,
    memoryCost_readPackedProg]

/-- WordRAM precondition for `realizesBounded_bktTickOneMeta`. -/
@[expose] def BktTickOneMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s =>
    ∃ bp t, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.StepInv b t ∧ b < L.M

/-- Framed triple for `bktTickOneMetaProg` with cost `156` and frame `L.footprint`. -/
theorem bktTickOneMetaProg_framedTriple {w b t : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem)
    (hsi : bp.StepInv b t) (hb : b < L.M) :
    Memory.FramedTriple w s₀ (bktTickOneMetaProg (L, b)) 156 L.footprint fun r t' =>
      r = encOptSwap (bp.bktTickOne b).2 ∧ t'.frontier = s₀.frontier ∧
      Memory.WellFormed w t' ∧ BlockPoolRep L (bp.bktTickOne b).1 t'.mem ∧
      L.BktMetaOtherFrame s₀.mem t'.mem := by
  have hbm := hsi.core.maybeStartBktJob_spec (hrep.M_eq ▸ hb)
  have hprom_q := bktTickOne_prom_q_lt hval hrep.M_eq hrep.K_eq hrep.maxSlabs_eq hsi hb
  unfold bktTickOneMetaProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (55 + 92) L.footprint _ from ?_).mono
    (by decide) fun _ _ h => h
  refine Memory.FramedTriple.call (maybeStartBktJobProg_framedTriple hval hwf hfr hrep hsi.core hb)
    le_rfl fun _ t₁ ⟨_, ft₁, hw₁, hrep₁, hbmo₁⟩ _ => ?_
  have hfr₁ : L.inFrontier t₁.frontier := ft₁ ▸ hfr
  refine (actStepOneProg_framedTriple hval hw₁ hfr₁ hrep₁ hbm.coreValid hb hprom_q).weaken le_rfl
    fun r t₂ ⟨hr, ft₂, hw₂, hrep₂, hbmo₂⟩ _ => ?_
  exact ⟨hr, ft₂.trans ft₁, hw₂, hrep₂, hbmo₁.trans hbmo₂⟩

/-- Exact bounded realization for `bktTickOneMetaProg`. -/
theorem realizesBounded_bktTickOneMeta :
    RealizesBounded .exact bktTickOneMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ))) BktTickOneMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_maybeStartBktJob, realizesBounded_actStepOne] cases ⟨L, b⟩
  all_goals
    obtain ⟨bp, t, hval, hfr, hrep, hsi, hb⟩ := h
    first
    | exact ⟨bp, hval, hfr, hrep, hsi.core, hb⟩
    | (have hms := (framedTriple_iff_realization.mp
         (maybeStartBktJobProg_framedTriple hval hmem hfr hrep hsi.core hb)).2.2.2
       exact ⟨bp.maybeStartBktJob b, hval, hms.2.1 ▸ hfr, hms.2.2.2.1,
         (hsi.core.maybeStartBktJob_spec (hrep.M_eq ▸ hb)).coreValid, hb,
         bktTickOne_prom_q_lt hval hrep.M_eq hrep.K_eq hrep.maxSlabs_eq hsi hb⟩)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
