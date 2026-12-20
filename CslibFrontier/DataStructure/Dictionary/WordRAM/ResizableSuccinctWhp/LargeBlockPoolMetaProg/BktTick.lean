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
open Cslib.DataStructure.Memory (FramedTriple)
open Function (update_apply update_self update_of_ne)
open BlockPoolLayout (inFrontier_bounds bktMeta_base_lt bktMeta_base_fit bktMeta_idx_lt
  bktMeta_idx_fit bktMeta_slot_ne_other slabOf_idx_lt tailRing_slot_ne_tb BktMetaOtherFrame
  rdUnresStack)
open BlockPoolState (hdrVal actCur maybeStartPromoteState unresRemoveAt maybeStartDemoteState
  allocTbFor maybeStartBktJob bFull)
open scoped BlockPoolCell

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
  all_goals
    refine ⟨?_, rfl⟩
    dsimp only [BlockPoolLayout.rdUnresStack]
    grind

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
  have hbf : s₀.mem (L.hdrBase + 0) / L.K = bp.bFull := by rw [hrep.hdr_nSide, ← hrep.K_eq, bFull]
  have hhdr := findPromoteHdr_ft hval hfr
  have hc0 := findPromoteCand_guard_ft hval hfr hrep (i := 0) (by omega) (by omega)
  have hc1 := findPromoteCand_guard_ft hval hfr hrep (i := 1) (by omega) (by omega)
  have hc2 := findPromoteCand_guard_ft hval hfr hrep (i := 2) (by omega) (by omega)
  have hc3 := findPromoteCand_guard_ft hval hfr hrep (i := 3) (by omega) (by omega)
  unfold findPromoteIdxProg findPromoteBodyProg findPromoteTail23Prog
  framed_triple [hbf, hrep.hdr_unresLen, hrep.hdr_topSwapAct, hrep.hdr_topSwapSrc,
    hrep.hdr_topSwapDst]
  all_goals
    first
    | exact ⟨(bp.findPromoteIdx_eq_of_first (by decide) (by grind) (by grind)).symm, rfl⟩
    | by_cases h4 : 4 < bp.unresLen ∧ bp.unresStack 4 + 3 ≤ bp.bFull ∧
          (bp.topSwapAct = 0 ∨ (bp.unresStack 4 ≠ bp.topSwapDst ∧ bp.unresStack 4 ≠ bp.topSwapSrc))
      · exact ⟨(bp.findPromoteIdx_eq_of_first (by decide) h4 (by grind)).symm, rfl⟩
      · exact ⟨(bp.findPromoteIdx_eq_fallback fun i hi => by
          match i, hi with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => grind).symm, rfl⟩

private theorem realizesBounded_findPromoteHdr :
    RealizesBounded .exact findPromoteHdrProg
      (WordEncoding.encode (α := BlockPoolLayout))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))
      (fun w L s => L.Valid w ∧ L.inFrontier s.frontier) (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hval, hfr⟩ := h
    have := And.intro (inFrontier_bounds hfr).1 hval.realize_bounds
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
  realize [realizesBounded_findPromoteCand, realizesBounded_findPromoteTail23] cases ⟨L, ⟨bFull, _⟩⟩
  all_goals
    obtain ⟨hval, h4, hbf_fit⟩ := h
    have := hval.arith_bounds
    first | omega | fits

private def FindPromoteIdxMetaPre (w : ℕ) : BlockPoolLayout → Memory.State → Prop
  | L, s => ∃ bp, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ 5 ≤ bp.unresLen

private theorem realizesBounded_findPromoteIdx :
    RealizesBounded .exact findPromoteIdxProg
      (WordEncoding.encode (α := BlockPoolLayout))
      (WordEncoding.encode (α := ℕ)) FindPromoteIdxMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_findPromoteHdr, realizesBounded_findPromoteBody]
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, h5⟩ := h
    have : 5 ≤ d.maxBlks :=
      (h5.trans hcv.unresLen_le_bFull).trans (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)).le
    first
    | exact hval | exact hfr | omega
    | exact (framedTriple_iff_realization.mp (findPromoteHdr_ft hval hfr)).2.2.2.1 ▸
        hrep.hdr_nSide ▸ (Nat.div_le_self bp.nSide d.K).trans_lt (hval.hwEq ▸ hrep.nSide_fits)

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
  refine ⟨BlockPoolRep.of_absRep hval hwt hcv' hrep.M_eq hrep.K_eq hrep.maxSlabs_eq hrep.nSide_lt
      (habs ▸ ?_),
    BktMetaOtherFrame.of_abs hval fun b' _ _ hs5 hslt => by
      simp [habs, bktMeta_slot_ne_other (b' := b') (b := b) (j := 3) (by decide) hs5 hslt,
        bktMeta_slot_ne_other (b' := b') (b := b) (j := 4) (by decide) hs5 hslt]⟩
  dsimp only [maybeStartPromoteState, unresRemoveAt] at hcv_m ⊢
  constructor
  · intro j hj
    match j, hj, a₀.hdr j hj with
    | 1, _, _ => simp [hdrVal]
    | 0, _, h0 | 2, _, h0 | 3, _, h0 | 4, _, h0 | 5, _, h0 | 6, _, h0 | 7, _, h0 =>
      simpa [hdrVal] using h0
  · exact a₀.bktMeta_single hval hb (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ h => update_of_ne h ..) (fun _ h => update_of_ne h ..)
      (fun _ _ hne => by simp [hne]) (fun h => by simpa using h) (fun h => by simpa using h)
      (fun h => by simpa using h) (fun _ => by simp) (fun _ _ => by simp)
  · exact fun b' hb' vp hvp => by simpa using a₀.bkt_slabOf b' hb' vp hvp
  · exact fun b' hb' k hge hlt => by simpa using a₀.bkt_tailRing b' hb' k (hcv_m b' ▸ hge) hlt
  all_goals
    intro x hx
    try have := a₀.blkTag x hx
    try have := a₀.blkMeta1 x hx
    try have := a₀.blkMeta2 x hx
    try have := a₀.unresStack x (by grind)
    try have := a₀.freeTbStack x hx
    try (intro ht
         dsimp only at ht
         have := a₀.tbPhysBlk x hx ((if hPe : x = bp.unresStack bp.findPromoteIdx then
           Or.inl (hPe ▸ (hcv.unres_fwd _ (hcv.findPromoteIdx_spec h5).2.1).2.1)
           else by simpa only [update_of_ne hPe] using ht) : bp.blkTag x = 0 ∨ bp.blkTag x = 2))
    try (rcases hx with ⟨b', hb', k, hge, hlt, htr⟩
         have := a₀.tailOwnerBkt x ⟨b', hb', k, hcv_m b' ▸ hge, hlt, htr⟩
         have := a₀.tailOwnerRing x ⟨b', hb', k, hcv_m b' ▸ hge, hlt, htr⟩)
    dsimp only [maybeStartPromoteUpd, startJobWrBkt2Upd, startJobWrBlk2Upd, BlockPoolCell.updIf]
    split_ifs <;> simp only [update_apply] <;> grind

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
  have hbf := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hule : bp.unresLen ≤ L.maxBlks := hcv.unresLen_le_bFull.trans hbf.le
  dsimp only [maybeStartPromoteProg]
  exact FramedTriple.call_eq (c₂ := 32) (findPromoteIdxProg_framedTriple hval hfr hrep hcv h5)
    (Set.empty_subset _) (FramedTriple.call_eq (c₂ := 30)
      ((show readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * bp.findPromoteIdx + 3) = _ from
        hrep.unresStack bp.findPromoteIdx hidx.2.1) ▸ ft_rdBlk hval hfr (by omega))
      (Set.empty_subset _) ((ft_abs_seq (unresRemoveAtProg_framedTriple_abs hval hwf hfr
          (hrep.hdr_unresLen ▸ hule) (hrep.hdr_unresLen ▸ hidx.2.1) (by
            rw [hrep.hdr_unresLen, hrep.unresStack _ (by omega)]
            exact (hcv.unres_fwd _ (by omega)).1.trans hbf))
          (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1)
          (Set.union_subset L.reg_sub_fp.2.2.2.2.1 L.reg_sub_fp.2.1) fun _ f₁ hw₁ g₁ =>
          (maybeStartPromote_writes_abs hval hw₁ (f₁ ▸ hfr) hb
            ((hcv.unres_fwd _ hidx.2.1).1.trans hbf)).mono le_rfl
            fun _ _ ⟨hr, ft, hwt, habs⟩ => ⟨hr, ft, hwt, by
              rw [habs, g₁, hrep.hdr_unresLen, hrep.unresStack _ (by omega)]
              rfl⟩).mono le_rfl fun _ _ ⟨hr, f, hw, habs⟩ =>
        ⟨hr, f, hw, maybeStartPromote_rep_of_abs hval hwf hw hrep hcv hcv' hb hc0 h5 habs⟩))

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
    | exact bktMeta_idx_lt hval hb (by omega) | exact bktMeta_idx_fit hval hb (by omega)
    | omega | fits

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
       have hbf := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
       have hule : bp.unresLen ≤ L.maxBlks := hcv.unresLen_le_bFull.trans hbf.le
       have := hval.bounds_for_omega
       have hup := hrep.unresStack _ hidx.2.1
       dsimp only [rdUnresStack] at hup
       simp only [client_simps, hfp.2, hfp.1, hrep.hdr_unresLen, hup,
         hrep.unresStack (bp.unresLen - 1) (by omega)] at *
       first
       | exact hfr | exact hule | exact hidx.2.1
       | exact (hcv.unres_fwd _ (by omega)).1.trans hbf | omega | fits)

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
  have hidx := fun j hj => bktMeta_idx_lt hval hb (j := j) hj
  have hpb := (ptr_bounds hval).2.2.1
  have := hval.hK
  dsimp only [maybeStartDemoteWritesProg, maybeStartDemoteWrBkt5Prog]
  exact ft_abs_seq (c₂ := 8)
    (ft_abs_wr (c₂ := 16) (ft_wrBktMeta_abs hval hwf hfr (hidx 0 (by decide)) hq) rfl .rfl .rfl
      fun _ f₁ hw₁ g₁ =>
      ft_abs_wr (c₂ := 12) (ft_wrBktMeta_abs hval hw₁ (f₁ ▸ hfr) (hidx 1 (by decide)) hr) g₁ .rfl
        .rfl fun _ f₂ hw₂ g₂ =>
        ft_abs_wr (c₂ := 8) (ft_wrBktMeta_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr) (hidx 2 (by decide))
            ((Nat.mod_lt _ (by omega : 0 < 6 * L.K)).trans_le hpb)) g₂ .rfl .rfl
          fun _ f₃ hw₃ g₃ =>
          (startJob_wrBkt2_abs hval hw₃ (f₃ ▸ f₂ ▸ f₁ ▸ hfr) hb hP
            ((by omega : 2 * L.K < 6 * L.K).trans_le hpb)).mono le_rfl
            fun _ _ ⟨hr', ft, hwt, habs⟩ => ⟨hr', ft, hwt, by simpa only [g₃] using habs⟩)
    Set.subset_union_left Set.subset_union_right fun _ f₄ hw₄ g₄ =>
    (startJob_wrBlk2_abs hval hw₄ (f₄ ▸ hfr) hb hP).mono le_rfl
      fun _ _ ⟨hr', ft, hwt, habs⟩ => ⟨hr', ft, hwt, by simpa only [g₄] using habs⟩

private theorem maybeStartDemote_actCur {bp : BlockPoolState} (hv : bp.CoreValid) {b b' : ℕ} :
    (BlockPoolState.maybeStartDemoteState bp b).actCur b' =
      if b' = b then bp.K else bp.actCur b' := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have := hv.K_pos
  dsimp only [BlockPoolState.actCur, BlockPoolState.maybeStartDemoteState]
  rw [hf.K, hf.actCode]
  grind [Function.update_apply]

private theorem maybeStartDemote_ring_back {bp : BlockPoolState} (hv : bp.CoreValid) {b b' k : ℕ}
    (hc0 : bp.actCode b = 0) (hge : (BlockPoolState.maybeStartDemoteState bp b).actCur b' ≤ k)
    (hlt : k < (BlockPoolState.maybeStartDemoteState bp b).r b') :
    let bp' := BlockPoolState.maybeStartDemoteState bp b
    ∃ k', bp.actCur b' ≤ k' ∧ k' < bp.r b' ∧
      (bp'.head b' + k) % (6 * bp.K) = (bp.head b' + k') % (6 * bp.K) ∧
      bp'.tailRing b' ((bp'.head b' + k) % (6 * bp.K)) =
        bp.tailRing b' ((bp.head b' + k') % (6 * bp.K)) := by
  have hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  have hK := hv.K_pos
  rw [maybeStartDemote_actCur hv] at hge
  by_cases he : b' = b
  · subst he
    have : k < bp.r b' + bp.K := by simpa [BlockPoolState.maybeStartDemoteState] using hlt
    have hidx : ((BlockPoolState.maybeStartDemoteState bp b').head b' + k) % (6 * bp.K) =
        (bp.head b' + (k - bp.K)) % (6 * bp.K) := by
      dsimp only [maybeStartDemoteState]
      rw [update_self, Nat.mod_add_mod,
        show bp.head b' + 5 * bp.K + k = 6 * bp.K + (bp.head b' + (k - bp.K)) by grind,
        Nat.add_mod_left]
    exact ⟨k - bp.K, by simp [actCur, hc0], by grind, hidx,
      hidx ▸ congrFun (congrFun hf.tailRing b') _⟩
  · have hhd : (maybeStartDemoteState bp b).head b' = bp.head b' :=
      (update_of_ne he ..).trans (congrFun hf.head b')
    exact ⟨k, by grind, ((update_of_ne he ..).trans (congrFun hf.r b')) ▸ hlt,
      by rw [hhd], hhd ▸ congrFun (congrFun hf.tailRing b') _⟩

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
  have htop := bp.allocTbFor_meta2_top (bp.slabOf b (bp.q b - 1))
  have hbf : (maybeStartDemoteState bp b).bFull = bp.bFull := congrArg₂ Nat.div hf.nSide hf.K
  have a₀ := hrep.to_absRep hval hwf₀ hcv
  have hlive {u} (hu : (maybeStartDemoteState bp b).LiveTail u) : bp.LiveTail u :=
    let ⟨b', hb', k, hge, hlt, htr⟩ := hu
    let ⟨k', hge', hlt', _, htr'⟩ := maybeStartDemote_ring_back hcv hc0 hge hlt
    ⟨b', hf.M ▸ hb', k', hge', hlt', htr'.symm.trans (hf.K ▸ htr)⟩
  refine ⟨BlockPoolRep.of_absRep hval hwt hcv' (hf.M.trans hrep.M_eq) (hf.K.trans hrep.K_eq)
      (hf.maxSlabs.trans hrep.maxSlabs_eq) (hf.nSide ▸ hrep.nSide_lt) (habs ▸ ?_),
    BktMetaOtherFrame.of_abs hval fun b' _ _ hs5 hslt => by
      have hne := fun j hj => bktMeta_slot_ne_other (b' := b') (b := b) (j := j) hj hs5 hslt
      simp [habs, ite_apply, hne, show _ ≠ L.bktStride * b from hne 0 (by decide)]⟩
  have hu {f g : ℕ → ℕ} {v} (e : f = g) x (h : x ≠ b) := (update_of_ne h v f).trans (congrFun e x)
  dsimp only [maybeStartDemoteState] at hlive ⊢
  constructor
  case bktMeta =>
    exact a₀.bktMeta_single hval hb (hu hf.q) (hu hf.r) (hu hf.head) (hu hf.actCode) (hu hf.actBlk)
      (fun _ _ hne => by simp [ite_apply, hne, show _ ≠ L.bktStride * b from hne 0 (by decide)])
      (fun _ => by simp) (fun _ => by simp [hf.r, hrep.K_eq])
      (fun _ => by simp [hf.head, hrep.K_eq])
      (fun _ => by simp [hrep.K_eq]) (fun _ _ => by simp)
  case bkt_slabOf =>
    exact fun b' hb' vp hvp => by
      simpa [ite_apply] using (a₀.bkt_slabOf b' hb' vp (by grind [update_apply, hf.q])).trans
        (congrFun (congrFun hf.slabOf b') vp).symm
  case bkt_tailRing =>
    intro b' hb' k hge hlt
    obtain ⟨k', hge', hlt', hidx, htr'⟩ := maybeStartDemote_ring_back hcv hc0 hge hlt
    dsimp only [maybeStartDemoteState] at hidx htr'
    have hne := tailRing_slot_ne_tb (i := (if 0 < bp.freeTbTop then
      2 * bp.freeTbStack (bp.freeTbTop - 1) else 2 * bp.tbHighWater) + 1) hb'
      (Nat.mod_lt (bp.head b' + k') (Nat.mul_pos (by decide : 0 < 6) hval.K_pos))
    rw [← hrep.K_eq] at hne ⊢
    simpa [ite_apply, Nat.add_assoc, hne.symm, ← hrep.K_eq, htr', hidx, hf.tailRing] using
      a₀.bkt_tailRing b' hb' k' hge' hlt'
  case hdr =>
    intro j hj
    match j, hj, a₀.hdr j hj with
    | 0, _, h0 | 1, _, h0 | 2, _, h0 | 3, _, h0 | 4, _, h0 | 5, _, h0 | 6, _, h0 | 7, _, h0 =>
      simp only [maybeStartDemoteUpd, maybeStartDemoteWrUpd, maybeStartDemoteBkt5Upd,
        startJobWrBlk2Upd, startJobWrBkt2Upd, hdrVal, allocTbFor, update_apply] at h0 ⊢
      grind
  all_goals
    intro x hx
    try have := a₀.tailOwnerBkt x (hlive hx)
    try have := a₀.tailOwnerRing x (hlive hx)
    try have := a₀.blkTag x (hbf ▸ hx)
    try have := a₀.blkMeta1 x (hbf ▸ hx)
    try have := a₀.blkMeta2 x (hbf ▸ hx)
    try have := a₀.unresStack x (hf.unresLen ▸ hx)
    try have := a₀.freeTbStack x (hx.trans_le htop.2.2.1)
    try (intro ht
         have (hPe : x ≠ bp.slabOf b (bp.q b - 1)) :=
           let hto : bp.blkTag x = 0 ∨ bp.blkTag x = 2 := by
             simpa only [update_of_ne hPe, hf.blkTag] using ht
           And.intro (hcv.allocTbFor_tb_ne (hbf ▸ hx) hto) (a₀.tbPhysBlk x (hbf ▸ hx) hto))
    dsimp only [maybeStartDemoteUpd, maybeStartDemoteWrUpd, maybeStartDemoteBkt5Upd,
      startJobWrBlk2Upd, startJobWrBkt2Upd, allocTbFor]
    split_ifs <;> simp only [update_apply] <;> grind

private theorem maybeStartDemote_setup {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hb : b < L.M) (hq_pos : 0 < bp.q b) :
    bp.slabOf b (bp.q b - 1) < L.maxBlks ∧ s₀.mem (L.hdrBase + 3) ≤ 8 * L.M ∧
    (0 < s₀.mem (L.hdrBase + 3) →
      L.rdFreeTbStack s₀.mem (s₀.mem (L.hdrBase + 3) - 1) < 8 * L.M) ∧
    (s₀.mem (L.hdrBase + 3) = 0 → s₀.mem (L.hdrBase + 2) < 8 * L.M) ∧
    bp.q b - 1 < 2 ^ L.ptrBits ∧ bp.r b + L.K < 2 ^ L.ptrBits := by
  have hpb := ptr_bounds hval
  have hvp_lt := Nat.sub_lt hq_pos Nat.one_pos
  have := hrep.K_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
  refine ⟨(hcv.slab_fwd b (hrep.M_eq ▸ hb) _ hvp_lt).1.trans
      (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)),
    hrep.hdr_freeTbTop ▸ hrep.M_eq ▸ hcv.freeTbTop_le_max, fun hp => by
      rw [hrep.hdr_freeTbTop] at hp ⊢
      exact (hrep.freeTbStack (bp.freeTbTop - 1) (by omega)).symm ▸ hrep.M_eq ▸
        hcv.freeTbStack_top_lt hp,
    fun hz => hrep.hdr_tbHighWater.symm ▸ hrep.M_eq ▸
      hcv.tbHighWater_lt_of_freeTbTop_zero (hrep.hdr_freeTbTop ▸ hz),
    (hvp_lt.trans_le (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1).trans
      (hrep.maxSlabs_eq ▸ hpb.2.2.2.2.2.1),
    (by omega : bp.r b + L.K < 8 * L.K).trans_le
      ((Nat.mul_le_mul_right L.K (Nat.le_mul_of_pos_right 8 hval.hM)).trans hpb.2.2.2.2.1)⟩

private theorem maybeStartDemoteRead_ft {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M) (hq_pos : 0 < bp.q b) :
    Memory.FramedTriple w s₀ (maybeStartDemoteReadProg (L, b)) 8 ∅ fun r t =>
      r = (bp.q b, (bp.r b, (bp.head b, bp.slabOf b (bp.q b - 1)))) ∧ t = s₀ := by
  have hvp_lt := Nat.sub_lt hq_pos Nat.one_pos
  have hso := (show readPacked L.slabOfBase L.ptrBits L.w s₀.mem _ = _ from
      hrep.bkt_slabOf b hb _ hvp_lt) ▸
    ft_rdSlabOf hval hfr (slabOf_idx_lt hb (hvp_lt.trans_le
      (hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1)))
  have hq_rd := hrep.bkt_q b hb ▸ ft_rdBktMeta hval hfr (bktMeta_idx_lt hval hb (by decide))
  have hr_rd := hrep.bkt_r b hb ▸ ft_rdBktMeta hval hfr (bktMeta_idx_lt hval hb (by decide))
  have hhd_rd := hrep.bkt_head b hb ▸ ft_rdBktMeta hval hfr (bktMeta_idx_lt hval hb (by decide))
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
  have htb_mem : (if 0 < s₀.mem (L.hdrBase + 3) then
      L.rdFreeTbStack s₀.mem (s₀.mem (L.hdrBase + 3) - 1) else s₀.mem (L.hdrBase + 2)) =
      if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater := by
    rw [hrep.hdr_freeTbTop, hrep.hdr_tbHighWater]
    split_ifs with hp <;> first | exact hrep.freeTbStack _ (by omega) | rfl
  dsimp only [maybeStartDemoteProg]
  exact FramedTriple.call_eq (c₂ := 40) (maybeStartDemoteRead_ft hval hfr hrep hcv hb hq_pos)
    (Set.empty_subset _) ((ft_abs_seq (allocTbForProg_framedTriple_abs hval hwf hfr hP_lt hft_le
        hpop hnew) (Set.union_subset (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1)
          L.reg_sub_fp.2.2.2.1) (Set.union_subset L.reg_sub_fp.2.1 L.reg_sub_fp.2.2.2.2.1)
        fun _ f₁ hw₁ g₁ =>
        (maybeStartDemote_writes_abs hval hw₁ (f₁ ▸ hfr) hb hP_lt hq_fit hr_fit).mono le_rfl
          fun _ _ ⟨hr, ft, hwt, habs⟩ => ⟨hr, ft, hwt, by
            rw [habs, g₁, htb_mem, hrep.hdr_freeTbTop, hrep.hdr_tbHighWater]⟩).mono le_rfl
      fun _ _ ⟨hr, f, hw, habs⟩ =>
        ⟨hr, f, hw, maybeStartDemote_rep_of_abs hval hwf hw hrep hcv hcv' hb hc0 habs⟩)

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
    have := And.intro hval.realize_bounds (slabOf_idx_lt hb
      (Nat.sub_lt hq_pos Nat.one_pos |>.trans_le
        (hrep.maxSlabs_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1)))
    try simp only [client_simps, hrep.bkt_q₀ b hb] at *
    first
    | exact hval | exact bktMeta_base_lt hval hb | exact bktMeta_base_fit hval hb
    | exact bktMeta_idx_lt hval hb (by omega) | exact bktMeta_idx_fit hval hb (by omega)
    | omega | fits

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
    have := hval.realize_bounds
    first
    | exact bktMeta_base_lt hval hb | exact bktMeta_base_fit hval hb
    | exact bktMeta_idx_lt hval hb (by omega) | exact bktMeta_idx_fit hval hb (by omega)
    | exact (by omega : 2 * L.K < 6 * L.K).trans_le (ptr_bounds hval).2.2.1 | omega | fits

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
       obtain ⟨_, _, _, _⟩ := hcv.bkt_bounds b (hrep.M_eq ▸ hb)
       have := hval.bounds_for_omega
       simp only [hrd_st, hrd_res, hrep.K_eq, hrep.maxSlabs_eq] at *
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
  have hcv' := (hcv.maybeStartBktJob_spec (hrep.M_eq ▸ hb)).coreValid
  unfold maybeStartBktJobProg
  unfold maybeStartBktJob at hcv' ⊢
  refine FramedTriple.call_eq (c₂ := 53)
    (hrep.bkt_actCode b hb ▸ ft_rdBktMeta hval hfr (bktMeta_idx_lt hval hb (by decide)))
    (Set.empty_subset _) ?_
  by_cases hc : bp.actCode b ≠ 0
  · rw [ite_eq_left hc] at hcv' ⊢
    exact FramedTriple.pure ⟨rfl, rfl, hwf, ite_eq_left hc ▸ hrep, BktMetaOtherFrame.refl L _⟩
  · rw [ite_eq_right hc] at hcv' ⊢
    have hb_hdr := (inFrontier_bounds hfr).1
    refine FramedTriple.call_eq (c₂ := 51)
      (hrep.bkt_r b hb ▸ ft_rdBktMeta hval hfr (bktMeta_idx_lt hval hb (by decide)))
      (Set.empty_subset _) (FramedTriple.call_eq (c₂ := 49)
        (hrep.bkt_q b hb ▸ ft_rdBktMeta hval hfr (bktMeta_idx_lt hval hb (by decide)))
        (Set.empty_subset _) (FramedTriple.read_bind (c := 48) (by omega) ?_))
    rw [hrep.hdr_unresLen]
    rw [hrep.K_eq, hrep.maxSlabs_eq] at hcv' ⊢
    split_ifs at hcv' ⊢ with hp hd
    · exact (maybeStartPromoteProg_framedTriple hval hwf hfr hrep hcv hcv' hb (not_not.mp hc)
        hp.2.2).mono (by decide) fun _ _ h => h
    · exact maybeStartDemoteProg_framedTriple hval hwf hfr hrep hcv hcv' hb (not_not.mp hc) hd.1
    · exact FramedTriple.pure ⟨rfl, rfl, hwf, hrep, BktMetaOtherFrame.refl L _⟩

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
    first
    | exact hval | exact bktMeta_base_lt hval hb | exact bktMeta_base_fit hval hb
    | exact bktMeta_idx_lt hval hb (by omega) | exact bktMeta_idx_fit hval hb (by omega)
    | (have : _ ∧ _ ∧ _ ∧ _ := ⟨(inFrontier_bounds hfr).1, hval.realize_bounds,
         hrep.K_eq ▸ (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).2.1,
         (Nat.mul_le_mul_right L.K (Nat.le_trans (by decide)
           (Nat.le_mul_of_pos_right 16 hval.hM)) : 12 * L.K ≤ 16 * L.M * L.K)⟩
       first
       | exact ⟨by omega, by omega⟩ | exact ⟨bp, hval, hfr, hrep, hcv, hb, by omega, by omega⟩
       | omega | fits)

private theorem bktTickOne_prom_q_lt {w b t : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    (hval : L.Valid w) (hM : bp.M = L.M) (hK : bp.K = L.K) (hms : bp.maxSlabs = L.maxSlabs)
    (hsi : bp.StepInv b t) (hb : b < L.M)
    (hcK : (bp.maybeStartBktJob b).actCode b = L.K) :
    (bp.maybeStartBktJob b).q b < L.maxSlabs := by
  have := hval.hK
  unfold maybeStartBktJob at hcK ⊢
  split_ifs at hcK ⊢ with hc0
  · exact hms ▸ hsi.core.prom_q_lt_of_bktCount_le (hM ▸ hb) (hsi.bktCount_le _ (hM ▸ hb))
      (Or.inr (hK ▸ hcK))
  · exact absurd (by simpa [maybeStartPromoteState] using hcK) (by omega)
  · exact absurd (by simpa [maybeStartDemoteState, (bp.allocTbFor_unchanged _).K, hK] using hcK)
      (by omega)
  · omega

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
  unfold bktTickOneMetaProg maybeStartBktJobProg rdBktMetaProg readPackedGenProg
  rw [memoryCost_bind', memoryCost_bind', memoryCost_readPackedProg]
  omega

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
  unfold bktTickOneMetaProg
  exact (Memory.FramedTriple.call (maybeStartBktJobProg_framedTriple hval hwf hfr hrep hsi.core hb)
      le_rfl fun _ _ ⟨_, ft₁, hw₁, hrep₁, hbmo₁⟩ _ =>
      (actStepOneProg_framedTriple hval hw₁ (ft₁ ▸ hfr) hrep₁ hbm.coreValid hb
        (bktTickOne_prom_q_lt hval hrep.M_eq hrep.K_eq hrep.maxSlabs_eq hsi hb)).mono le_rfl
        fun _ _ ⟨hr, ft₂, hw₂, hrep₂, hbmo₂⟩ =>
        ⟨hr, ft₂.trans ft₁, hw₂, hrep₂, hbmo₁.trans hbmo₂⟩).mono (by decide) fun _ _ h => h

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
