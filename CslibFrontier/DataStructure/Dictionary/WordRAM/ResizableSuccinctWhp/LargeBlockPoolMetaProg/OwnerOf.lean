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
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Queries
import CslibFrontier.Tactic.StrideOmega

/-!
# Owner-Lookup Metadata Program for `BlockPoolState`

Implements the read-only inverse lookup `ownerOfProg`, mapping a physical slot `p < bp.nSide`
back to its logical `(b, loc) = bp.ownerOf p` coordinate over `BlockPoolLayout` (`Memory.Prog`
memory cost `≤ 20`), together with `Memory.FramedTriple` (`ownerOfProg_framedTriple`) and
parameter-free `RealizesBounded .exact` (`work = 0`) certificates (`realizesBounded_ownerOf`).

This module is an intermediate Word-RAM realization building block supporting the external
hash-table dictionary targets (`#3167`, `#5356`), adapting the abstract `BlockPoolState`
specification directly to the packed six-region `BlockPoolLayout` representation.

## Main definitions & results

- `ownerOfProg`: compiles `BlockPoolState.ownerOf` (`Memory.Prog` memory cost `≤ 20`, read-only).
- `OwnerOfPre`: safety precondition for `ownerOfProg` realization.
- `ownerOfProg_framedTriple`: read-only `Memory.FramedTriple` (`t = s₀`, frame `∅`).
- `realizesBounded_ownerOf`: parameter-free `RealizesBounded .exact` certificate.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.WordRAM
open Cslib.WordRAM.Realization

private def ownerOfTailProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × ℕ)
  | (L, tIdx) => do
    let b ← rdTailOwnerProg (L, 2 * tIdx)
    let rk ← rdTailOwnerProg (L, 2 * tIdx + 1)
    let q ← rdBktMetaProg (L, L.bktStride * b)
    let hd ← rdBktMetaProg (L, L.bktStride * b + 2)
    let cyc := (rk + 6 * L.K - hd % (6 * L.K)) % (6 * L.K)
    pure (b, q * L.K + cyc)

private def ownerOfActProg : BlockPoolLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog (ℕ × ℕ)
  | (L, (P, (m2, off))) => do
    let m1 ← rdBlkArrProg (L, 4 * P + 1)
    let actCode ← rdBktMetaProg (L, L.bktStride * m1 + 3)
    let actCur := if actCode = 0 then 0 else if actCode ≤ L.K then actCode - 1 else actCode - L.K
    if off < actCur then
      let q ← rdBktMetaProg (L, L.bktStride * m1)
      pure (m1, q * L.K + off)
    else
      ownerOfTailProg (L, m2 * L.K + off)

/-- Inverse lookup mapping physical slot `p` to `(b, loc) = bp.ownerOf p`. -/
def ownerOfProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × ℕ)
  | (L, p) => do
    let off := p % L.K
    let P ← effBlkProg (L, (p / L.K, off))
    let tag ← rdBlkArrProg (L, 4 * P)
    let m2 ← rdBlkArrProg (L, 4 * P + 2)
    if tag = 1 then
      let m1 ← rdBlkArrProg (L, 4 * P + 1)
      pure (m1, m2 * L.K + off)
    else if tag = 2 then
      ownerOfActProg (L, (P, (m2, off)))
    else
      ownerOfTailProg (L, m2 * L.K + off)

/-- Safety precondition for `ownerOfProg` realization. -/
@[expose] def OwnerOfPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, p), s =>
    ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ p < bp.nSide

private theorem ownerOf_p_top_bounds {bp : BlockPoolState} (hcv : bp.CoreValid) {p : ℕ}
    (hp : p < bp.nSide) :
    let P := bp.effBlk (p / bp.K) (p % bp.K)
    P ≤ bp.bFull ∧ (P < bp.bFull ∨ p % bp.K < bp.rem) := by
  have hK_pos := hcv.K_pos
  have hns := bp.nSide_eq
  unfold BlockPoolState.rem at hns
  have hrem := Nat.mod_lt bp.nSide hK_pos
  have hp_lt_mul : p < (bp.bFull + 1) * bp.K := by stride_omega
  have hdiv_le : p / bp.K ≤ bp.bFull := by
    have : p / bp.K < bp.bFull + 1 := by stride_omega
    omega
  rcases lt_or_eq_of_le hdiv_le with hlt | heq
  · have hlt' := hcv.effBlk_lt_bFull hlt (p % bp.K)
    exact ⟨hlt'.le, Or.inl hlt'⟩
  · have hmod_rem : p % bp.K < bp.rem := by
      unfold BlockPoolState.rem
      stride_omega [Nat.mul_comm bp.K (p / bp.K)]
    rw [heq, hcv.effBlk_bFull]
    exact ⟨le_rfl, Or.inr hmod_rem⟩

private theorem ownerOf_tail_case {p : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid) (hp : p < bp.nSide)
    (htag : bp.blkTag (bp.effBlk (p / bp.K) (p % bp.K)) = 0 ∨
      (bp.blkTag (bp.effBlk (p / bp.K) (p % bp.K)) = 2 ∧
        bp.actCur (bp.blkMeta1 (bp.effBlk (p / bp.K) (p % bp.K))) ≤ p % bp.K)) :
    let P := bp.effBlk (p / bp.K) (p % bp.K)
    bp.blkMeta2 P < 8 * L.M ∧ bp.LiveTail (bp.blkMeta2 P * bp.K + p % bp.K) := by
  have hP_top := ownerOf_p_top_bounds hcv hp
  set P := bp.effBlk (p / bp.K) (p % bp.K)
  have htb_lt := (hcv.tbAlloc.tb_fwd P hP_top.1 (htag.imp id And.left)).1.trans_le
    hcv.tbAlloc.tbHighWater_le_max
  have htb := hcv.tail_bwd P hP_top.1 (p % bp.K) (Nat.mod_lt p hcv.K_pos) hP_top.2 htag
  dsimp only at htb
  exact ⟨hrep.M_eq ▸ htb_lt, ⟨_, htb.1, _, htb.2.2.1, htb.2.2.2.1,
    by rw [add_circOffset_mod htb.2.1, htb.2.2.2.2]⟩⟩

private theorem ownerOf_bounds {p : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid) (hp : p < bp.nSide) :
    let P := bp.effBlk (p / bp.K) (p % bp.K)
    P ≤ bp.bFull ∧ P < L.maxBlks ∧ (P < bp.bFull ∨ p % bp.K < bp.rem) ∧
    (bp.blkTag P = 1 → P < bp.bFull ∧
      bp.blkMeta1 P < L.M ∧ bp.blkMeta2 P * bp.K + p % bp.K < bp.bktCount (bp.blkMeta1 P)) ∧
    (bp.blkTag P = 2 → P < bp.bFull ∧ bp.blkMeta1 P < L.M ∧ bp.actCode (bp.blkMeta1 P) ≠ 0 ∧
      bp.blkMeta2 P < 8 * L.M ∧
      (p % bp.K < bp.actCur (bp.blkMeta1 P) →
        bp.q (bp.blkMeta1 P) * bp.K + p % bp.K < bp.bktCount (bp.blkMeta1 P)) ∧
      (¬p % bp.K < bp.actCur (bp.blkMeta1 P) →
        bp.LiveTail (bp.blkMeta2 P * bp.K + p % bp.K))) ∧
    (bp.blkTag P ≠ 1 → bp.blkTag P ≠ 2 → bp.blkTag P = 0 ∧
      bp.blkMeta2 P < 8 * L.M ∧ bp.LiveTail (bp.blkMeta2 P * bp.K + p % bp.K)) := by
  have hP_top := ownerOf_p_top_bounds hcv hp
  set P := bp.effBlk (p / bp.K) (p % bp.K)
  have hlt_top : bp.blkTag P ≠ 0 → P < bp.bFull := fun hne =>
    lt_of_le_of_ne hP_top.1 fun heq => hne (heq ▸ hcv.blkTag_top)
  refine ⟨hP_top.1, hP_top.1.trans_lt (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)),
    hP_top.2, fun ht1 => ?_, fun ht2 => ?_, fun hn1 hn2 => ?_⟩
  · have hP_lt := hlt_top (by omega)
    have hsb := hcv.slab_bwd P hP_lt ht1
    have := hcv.K_pos
    refine ⟨hP_lt, hrep.M_eq ▸ hsb.1, ?_⟩
    unfold BlockPoolState.bktCount
    stride_omega
  · have hP_lt := hlt_top (by omega)
    have hac := hcv.act_bwd P hP_lt ht2
    have hcur_le := (hcv.bkt_bounds (bp.blkMeta1 P) hac.1).2.2.2.2
    refine ⟨hP_lt, hrep.M_eq ▸ hac.1, hac.2.1,
      hrep.M_eq ▸ (hcv.tbAlloc.tb_fwd P hP_top.1 (Or.inr ht2)).1.trans_le
        hcv.tbAlloc.tbHighWater_le_max, fun hlt => ?_,
      fun hge => (ownerOf_tail_case hrep hcv hp (Or.inr ⟨ht2, not_lt.mp hge⟩)).2⟩
    unfold BlockPoolState.bktCount
    omega
  · have ht0 : bp.blkTag P = 0 := by
      rcases lt_or_eq_of_le hP_top.1 with hlt | heq
      · have := hcv.blkTag_lt P hlt
        omega
      · exact heq ▸ hcv.blkTag_top
    exact ⟨ht0, ownerOf_tail_case hrep hcv hp (Or.inl ht0)⟩

private theorem ownerOfTail_spec {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid) {tIdx : ℕ}
    (ht : bp.LiveTail tIdx) :
    let b := bp.tailOwnerBkt tIdx
    let rk := bp.tailOwnerRing tIdx
    tIdx < 8 * L.M * L.K ∧ b < L.M ∧ rk < 6 * L.K ∧
    L.rdTailOwnerBkt m tIdx = b ∧ L.rdTailOwnerRing m tIdx = rk ∧
    bp.q b * bp.K + circOffset (6 * bp.K) (bp.head b) rk < bp.bktCount b ∧
    bp.ownerOfTail tIdx = (b, bp.q b * L.K + circOffset (6 * bp.K) (bp.head b) rk) := by
  have hto_b := hrep.tailOwnerBkt tIdx ht
  have hto_r := hrep.tailOwnerRing tIdx ht
  obtain ⟨b₀, hb₀, k₀, hk₀_ge, hk₀_lt, htr⟩ := ht
  have htf := hcv.tail_fwd b₀ hb₀ k₀ hk₀_ge hk₀_lt
  dsimp only at htf
  rw [htr] at htf
  have h6K_pos : 0 < 6 * bp.K := by
    have := hcv.K_pos
    omega
  dsimp only
  unfold BlockPoolState.ownerOfTail
  rw [← hrep.K_eq]
  refine ⟨hrep.M_eq ▸ htf.1, ?_, ?_, hto_b, hto_r, ?_, rfl⟩
  · rw [htf.2.2.2.2.1]
    exact hrep.M_eq ▸ hb₀
  · rw [htf.2.2.2.2.2]
    exact Nat.mod_lt _ h6K_pos
  · rw [htf.2.2.2.2.1, htf.2.2.2.2.2,
      circOffset_add_mod (hk₀_lt.trans (hcv.bkt_bounds b₀ hb₀).2.1)]
    unfold BlockPoolState.bktCount
    omega

private theorem ownerOfTailProg_framedTriple {w tIdx : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (ht : bp.LiveTail tIdx) :
    Memory.FramedTriple w s₀ (ownerOfTailProg (L, tIdx)) 8 ∅ fun r t =>
      r = bp.ownerOfTail tIdx ∧ t = s₀ := by
  have hspec := ownerOfTail_spec hrep hcv ht
  dsimp only at hspec
  have hidx := BlockPoolLayout.tailOwner_idx_lt hspec.1
  have hb_lt := hspec.2.1
  have hr_b := (show readPacked L.tailOwnerBase L.ptrBits L.w s₀.mem (2 * tIdx) =
      bp.tailOwnerBkt tIdx from hspec.2.2.2.1) ▸ ft_rdTailOwner hval hfr hidx.1
  have hr_rk := (show readPacked L.tailOwnerBase L.ptrBits L.w s₀.mem (2 * tIdx + 1) =
      bp.tailOwnerRing tIdx from hspec.2.2.2.2.1) ▸ ft_rdTailOwner hval hfr hidx.2
  have hr_q := hrep.bkt_q₀ _ hb_lt ▸
    ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_base_lt hval hb_lt)
  have hr_hd := hrep.bkt_head _ hb_lt ▸
    ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_idx_lt hval hb_lt (by decide))
  have hK := hrep.K_eq
  unfold ownerOfTailProg
  framed_triple
  refine ⟨?_, rfl⟩
  rw [hspec.2.2.2.2.2.2, ← hK]
  unfold circOffset
  rw [ite_eq_right (Nat.mul_pos (by decide) hcv.K_pos).ne']

private theorem ownerOfActProg_framedTriple {w p : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hp : p < bp.nSide)
    (ht1 : bp.blkTag (bp.effBlk (p / bp.K) (p % bp.K)) ≠ 1)
    (ht2 : bp.blkTag (bp.effBlk (p / bp.K) (p % bp.K)) = 2)
    (hbd := ownerOf_bounds hrep hcv hp) :
    Memory.FramedTriple w s₀
      (ownerOfActProg (L, (bp.effBlk (p / bp.K) (p % bp.K),
        (bp.blkMeta2 (bp.effBlk (p / bp.K) (p % bp.K)), p % L.K))))
      12 ∅ fun r t => r = bp.ownerOf p ∧ t = s₀ := by
  set P := bp.effBlk (p / bp.K) (p % bp.K)
  have hK := hrep.K_eq
  have h2 := hbd.2.2.2.2.1 ht2
  have hP_lt_max := hbd.2.1
  have hr_m1 := (show readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * P + 1) = bp.blkMeta1 P from
      hrep.blkMeta1 P h2.1) ▸ ft_rdBlk hval hfr (show 4 * P + 1 < 4 * L.maxBlks by omega)
  have hr3 := hrep.bkt_actCode _ h2.2.1 ▸
    ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_idx_lt hval h2.2.1 (by decide))
  have hr0 := hrep.bkt_q₀ _ h2.2.1 ▸
    ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_base_lt hval h2.2.1)
  unfold ownerOfActProg
  refine (Memory.FramedTriple.mono (c := 2 + (2 + 8)) ?_ (by decide) fun _ _ => id)
  iterate 2 framed_triple_step
  refine Memory.FramedTriple.ite (fun hlt => ?_) (fun hge => ?_)
  · have hlt' : p % bp.K < bp.actCur (bp.blkMeta1 P) := by
      simpa only [BlockPoolState.actCode, BlockPoolState.actCur, ← hK] using hlt
    framed_triple
    exact ⟨by
      unfold BlockPoolState.ownerOf
      rw [ite_eq_right ht1, ite_eq_left ht2, ite_eq_left hlt', ← hK], rfl⟩
  · have hge' : ¬p % bp.K < bp.actCur (bp.blkMeta1 P) := by
      simpa only [BlockPoolState.actCode, BlockPoolState.actCur, ← hK] using hge
    rw [← hK]
    exact (ownerOfTailProg_framedTriple hval hfr hrep hcv (h2.2.2.2.2.2 hge')).mono
      le_rfl fun r s ⟨hr, hs⟩ => ⟨by
        unfold BlockPoolState.ownerOf
        rw [ite_eq_right ht1, ite_eq_left ht2, ite_eq_right hge']
        exact hr, hs⟩

/-- Read-only `FramedTriple` for `ownerOfProg`. -/
theorem ownerOfProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) {p : ℕ} (hp : p < bp.nSide) :
    Memory.FramedTriple w s₀ (ownerOfProg (L, p)) 20 ∅ fun r t =>
      r = bp.ownerOf p ∧ t = s₀ := by
  have hK := hrep.K_eq
  have hbd := ownerOf_bounds hrep hcv hp
  dsimp only at hbd
  set P := bp.effBlk (p / bp.K) (p % bp.K)
  have hP_lt_max := hbd.2.1
  have heff' : Memory.FramedTriple w s₀ (effBlkProg (L, (p / L.K, p % L.K))) 4 ∅
      fun r t => r = P ∧ t = s₀ :=
    (effBlkProg_framedTriple hfr hrep (p / L.K) (p % L.K)).mono le_rfl
      fun _ _ ⟨hr, ht⟩ => ⟨by rw [hr, ← hK], ht⟩
  have hr_tag := (show readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * P) = bp.blkTag P from
      hrep.blkTag P hbd.1) ▸ ft_rdBlk hval hfr (show 4 * P < 4 * L.maxBlks by omega)
  have hr_m2 := (show readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * P + 2) = bp.blkMeta2 P from
      hrep.blkMeta2 P hbd.1) ▸ ft_rdBlk hval hfr (show 4 * P + 2 < 4 * L.maxBlks by omega)
  have hr_m1 := ft_rdBlk hval hfr (show 4 * P + 1 < 4 * L.maxBlks by omega)
  unfold ownerOfProg
  refine (Memory.FramedTriple.mono (c := 4 + (2 + (2 + 12))) ?_ (by decide) fun _ _ => id)
  iterate 3 framed_triple_step
  refine Memory.FramedTriple.ite (fun ht1 => ?_) fun ht1 =>
    Memory.FramedTriple.ite (fun ht2 => ?_) fun ht2 => ?_
  · have hm1_eq : readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * P + 1) = bp.blkMeta1 P :=
      hrep.blkMeta1 P (hbd.2.2.2.1 ht1).1
    rw [hm1_eq] at hr_m1
    framed_triple
    exact ⟨by
      unfold BlockPoolState.ownerOf
      rw [ite_eq_left ht1, ← hK], rfl⟩
  · exact ownerOfActProg_framedTriple hval hfr hrep hcv hp ht1 ht2 hbd
  · rw [← hK]
    exact (ownerOfTailProg_framedTriple hval hfr hrep hcv (hbd.2.2.2.2.2 ht1 ht2).2.2).mono
      (by decide) fun r s ⟨hr, hs⟩ => ⟨by
        unfold BlockPoolState.ownerOf
        rw [ite_eq_right ht1, ite_eq_right ht2]
        exact hr, hs⟩

private theorem realizesBounded_ownerOfTail :
    RealizesBounded .exact ownerOfTailProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (L, tIdx) s =>
        ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
          bp.CoreValid ∧ bp.LiveTail tIdx)
      (fun _ _ => 0) := by
  realize [realizesBounded_rdTailOwner, realizesBounded_rdBktMeta] cases ⟨L, tIdx⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, ht⟩ := h
    have hsp := ownerOfTail_spec hrep hcv ht
    have hidx := BlockPoolLayout.tailOwner_idx_lt hsp.1
    set b := bp.tailOwnerBkt tIdx
    have hsp_lt := hsp.2.2.2.2.2.1
    unfold circOffset at hsp_lt
    rw [ite_eq_right (Nat.mul_pos (by decide) hcv.K_pos).ne'] at hsp_lt
    have hcyc_fit : Fits w (bp.q b * L.K +
        (bp.tailOwnerRing tIdx + 6 * L.K - bp.head b % (6 * L.K)) % (6 * L.K)) :=
      (lt_of_lt_of_le (hrep.K_eq ▸ hsp_lt) (hrep.bktCount_le_nSide hcv hsp.2.1)).trans
        (hval.hwEq ▸ hrep.nSide_fits)
    have := Nat.le_mul_of_pos_right (bp.q b) hval.K_pos
    simp only [client_simps, show readPacked L.tailOwnerBase L.ptrBits L.w s.mem (2 * tIdx) = b
      from hsp.2.2.2.1, show readPacked L.tailOwnerBase L.ptrBits L.w s.mem (2 * tIdx + 1) =
      bp.tailOwnerRing tIdx from hsp.2.2.2.2.1, hrep.bkt_q₀ b hsp.2.1, hrep.bkt_head b hsp.2.1] at *
  all_goals first
    | exact hval | exact hidx.1 | exact hidx.1.trans hval.fit_tailOwner
    | exact hidx.2 | exact hidx.2.trans hval.fit_tailOwner | exact hcyc_fit
    | exact BlockPoolLayout.bktMeta_base_lt hval hsp.2.1
    | exact BlockPoolLayout.bktMeta_base_fit hval hsp.2.1
    | exact BlockPoolLayout.bktMeta_idx_lt hval hsp.2.1 (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hsp.2.1 (by omega)
    | exact (Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)).le.trans (by omega)
    | (have := hval.realize_bounds
       have := hsp.2.2.1
       unfold Fits at *
       omega)

private theorem ownerOf_hm2_fit {w p : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid)
    (hp : p < bp.nSide) :
    let P := bp.effBlk (p / bp.K) (p % bp.K)
    Fits w (readPacked L.blkBase L.ptrBits L.w m (4 * P + 2) * L.K + p % L.K) := by
  dsimp only
  have hK := hrep.K_eq
  have hns_fit : Fits w bp.nSide := hval.hwEq ▸ hrep.nSide_fits
  have hbd := ownerOf_bounds hrep hcv hp
  dsimp only at hbd
  set P := bp.effBlk (p / bp.K) (p % bp.K)
  have hblk_m2 : readPacked L.blkBase L.ptrBits L.w m (4 * P + 2) = bp.blkMeta2 P :=
    hrep.blkMeta2 P hbd.1
  rw [hblk_m2]
  by_cases ht1 : bp.blkTag P = 1
  · have h1 := hbd.2.2.2.1 ht1
    rw [← hK]
    exact (lt_of_lt_of_le h1.2.2 (hrep.bktCount_le_nSide hcv h1.2.1)).trans hns_fit
  · have ht_lt : bp.blkMeta2 P < 8 * L.M :=
      if ht2 : bp.blkTag P = 2 then (hbd.2.2.2.2.1 ht2).2.2.2.1
      else (hbd.2.2.2.2.2 ht1 ht2).2.1
    have hmul : bp.blkMeta2 P * bp.K + p % bp.K < 8 * L.M * bp.K := by
      rw [Nat.mul_comm (bp.blkMeta2 P)]
      exact Nat.mul_add_lt_mul_of_lt_of_lt ht_lt (Nat.mod_lt _ hcv.K_pos)
    exact ((hK ▸ hmul).trans_le hval.arith_bounds.2.2.2.2.1).trans hval.fit_tailOwner

private theorem ownerOf_act_args {w p : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid)
    (hp : p < bp.nSide)
    (ht2 : bp.blkTag (bp.effBlk (p / bp.K) (p % bp.K)) = 2)
    (hlt : p % L.K < bp.actCur (bp.blkMeta1 (bp.effBlk (p / bp.K) (p % bp.K)))) :
    Fits w (bp.q (bp.blkMeta1 (bp.effBlk (p / bp.K) (p % bp.K))) * L.K + p % L.K) := by
  have hK := hrep.K_eq
  have hns_fit : Fits w bp.nSide := hval.hwEq ▸ hrep.nSide_fits
  have h2 := (ownerOf_bounds hrep hcv hp).2.2.2.2.1 ht2
  have hbc := hrep.bktCount_le_nSide hcv h2.2.1
  rw [← hK]
  exact (lt_of_lt_of_le (h2.2.2.2.2.1 (hK ▸ hlt)) hbc).trans hns_fit

private theorem realizesBounded_ownerOfAct :
    RealizesBounded .exact ownerOfActProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ × ℕ))
      (fun w (L, (P, (m2, off))) s =>
        ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
          bp.CoreValid ∧ ∃ p : ℕ, p < bp.nSide ∧ P = bp.effBlk (p / L.K) (p % L.K) ∧
          m2 = bp.blkMeta2 P ∧ off = p % L.K ∧ bp.blkTag P = 2)
      (fun _ _ => 0) := by
  realize [realizesBounded_rdBlkArr, realizesBounded_rdBktMeta,
    realizesBounded_ownerOfTail] cases ⟨L, ⟨P, ⟨m2, off⟩⟩⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, p, hp, rfl, rfl, rfl, ht2⟩ := h
    have hK := hrep.K_eq
    have hbd := ownerOf_bounds hrep hcv hp
    set Q := bp.effBlk (p / bp.K) (p % bp.K)
    have hQ_K : bp.effBlk (p / L.K) (p % L.K) = Q := by simp only [Q, hK]
    have ht2' : bp.blkTag Q = 2 := by simpa only [← hK] using ht2
    have h2 := hbd.2.2.2.2.1 ht2'
    have hQ_lt : Q < L.maxBlks := hbd.2.1
    have hm1 : readPacked L.blkBase L.ptrBits L.w s.mem (4 * Q + 1) = bp.blkMeta1 Q :=
      hrep.blkMeta1 Q h2.1
    have hm2_eq : readPacked L.blkBase L.ptrBits L.w s.mem (4 * Q + 2) = bp.blkMeta2 Q :=
      hrep.blkMeta2 Q hbd.1
    have hm2_fit : Fits w (bp.blkMeta2 Q * L.K + p % L.K) :=
      hm2_eq ▸ ownerOf_hm2_fit hval hrep hcv hp
    have := hval.bounds_for_omega
    have := Nat.mod_lt p hval.K_pos
    simp only [client_simps, hQ_K, hm1, hm2_eq, hrep.bkt_actCode (bp.blkMeta1 Q) h2.2.1,
      hrep.bkt_q₀ (bp.blkMeta1 Q) h2.2.1, BlockPoolState.actCur_of_K hK] at *
  all_goals first
    | exact hval | exact (by simpa only [← hK] using hm2_fit) | omega
    | exact BlockPoolLayout.bktMeta_base_lt hval h2.2.1
    | exact BlockPoolLayout.bktMeta_base_fit hval h2.2.1
    | exact (by omega : 4 * Q + 1 < 4 * L.maxBlks).trans hval.hfitBlk
    | exact BlockPoolLayout.bktMeta_idx_lt hval h2.2.1 (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval h2.2.1 (by omega)
    | (by_cases hlt : p % L.K < bp.actCur (bp.blkMeta1 Q)
       · first | contradiction | exact ownerOf_act_args hval hrep hcv hp ht2' hlt
       · first | contradiction
               | exact ⟨bp, hval, hfr, hrep, hcv,
                   by simpa only [← hK] using h2.2.2.2.2.2 (hK ▸ hlt)⟩)

/-- Parameter-free `RealizesBounded .exact` certificate for `ownerOfProg`. -/
theorem realizesBounded_ownerOf :
    RealizesBounded .exact ownerOfProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ × ℕ))
      OwnerOfPre (fun _ _ => 0) := by
  realize [realizesBounded_effBlk, realizesBounded_rdBlkArr, realizesBounded_ownerOfAct,
    realizesBounded_ownerOfTail] cases ⟨L, p⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hp⟩ := h
    have hK := hrep.K_eq
    have hp_fit : Fits w p := hp.trans (hval.hwEq ▸ hrep.nSide_fits)
    have hbd := ownerOf_bounds hrep hcv hp
    set P := bp.effBlk (p / bp.K) (p % bp.K)
    have hP_lt_max := hbd.2.1
    have htg_eq : readPacked L.blkBase L.ptrBits L.w s.mem (4 * P) = bp.blkTag P :=
      hrep.blkTag P hbd.1
    have hm2_eq : readPacked L.blkBase L.ptrBits L.w s.mem (4 * P + 2) = bp.blkMeta2 P :=
      hrep.blkMeta2 P hbd.1
    have hm2_fit : Fits w (bp.blkMeta2 P * L.K + p % L.K) :=
      hm2_eq ▸ ownerOf_hm2_fit hval hrep hcv hp
    have := Nat.le_mul_of_pos_right (bp.blkMeta2 P) hval.K_pos
    have hP_K : bp.effBlk (p / L.K) (p % L.K) = P := by simp only [P, hK]
    simp only [client_simps, clientResult_effBlkProg hrep, hP_K, htg_eq, hm2_eq] at *
  all_goals first
    | exact hval | exact hm2_fit | exact hval.K_pos.ne'
    | exact ⟨hval, hfr, (Nat.div_le_self _ _).trans_lt hp_fit, (Nat.mod_le _ _).trans_lt hp_fit⟩
    | exact (by omega : 4 * P < 4 * L.maxBlks).trans hval.hfitBlk
    | exact (by omega : 4 * P + 2 < 4 * L.maxBlks).trans hval.hfitBlk
    | exact (by omega : 4 * P + 1 < 4 * L.maxBlks).trans hval.hfitBlk
    | exact ⟨bp, hval, hfr, hrep, hcv, p, hp, by simp only [← hK, P], rfl, rfl, by assumption⟩
    | (have := hval.arith_bounds.1
       unfold Fits at *
       omega)
    | (rcases eq_or_ne (bp.blkTag P) 1 with _ | hn1
       · contradiction
       · rcases eq_or_ne (bp.blkTag P) 2 with _ | hn2
         · contradiction
         · exact ⟨bp, hval, hfr, hrep, hcv,
             by simpa only [← hK] using (hbd.2.2.2.2.2 hn1 hn2).2.2⟩)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
