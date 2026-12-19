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
import CslibFrontier.Tactic.Fits
import CslibFrontier.Tactic.Realize
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Ring

/-!
# Post-Append Metadata Transition Program for `BlockPoolState`

Implements `rawPostAppendMetaProg`, compiling `BlockPoolState.rawPostAppend` into Word-RAM metadata
operations (`cost ≤ 60`) over `BlockPoolLayout`, together with `Memory.FramedTriple`
(`rawPostAppendMetaProg_framedTriple`, preserving `BktMetaOtherFrame`) and parameter-free
`RealizesBounded .exact` (`work = 0`) certificates (`realizesBounded_rawPostAppendMeta`).
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.WordRAM
open Cslib.WordRAM.Realization

private theorem tailRing_slot_ne_add {L : BlockPoolLayout} {bp : BlockPoolState}
    (hv : bp.CoreValid) (hM : L.M = bp.M) (hK : L.K = bp.K) {b : ℕ} (hb : b < L.M)
    {k l : ℕ} (hk : k ≤ bp.r b) (hl : l ≤ bp.r b) (hne : k ≠ l) :
    (bp.head b + k) % (6 * L.K) ≠ (bp.head b + l) % (6 * L.K) := by
  have hrb := (hv.bkt_bounds b (hM.symm ▸ hb)).2.1
  rw [← hK] at hrb
  intro heq
  exact hne (Nat.add_left_cancel (mod_inj_of_range
    (Nat.le_add_right _ _) (by omega) (Nat.le_add_right _ _) (by omega) heq))

private theorem bFull_succ_lt_of_not_mid {L : BlockPoolLayout} {bp : BlockPoolState}
    (hv : bp.CoreValid) (hK : bp.K = L.K) (hnfull : ¬ bp.rem + 1 < L.K)
    (hn_max : bp.nSide + 1 < L.maxBlks * L.K) : bp.bFull + 1 < L.maxBlks := by
  refine Nat.lt_of_mul_lt_mul_right (show (bp.bFull + 1) * bp.K < L.maxBlks * bp.K from ?_)
  rw [← hv.nSide_succ_of_last_slot (hK ▸ hnfull), hK]
  exact hn_max

/-- Bind tail ring entry `(b, rk)` to tail coordinate `tIdx` and update `tailOwner`. -/
@[expose] def bindTailSlotProg : BlockPoolLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog Unit
  | (L, (b, (rk, tIdx))) => do
    wrTailRingIdxProg (L, (b * (6 * L.K) + rk, tIdx))
    wrTailOwnerProg (L, (2 * tIdx, b))
    wrTailOwnerProg (L, (2 * tIdx + 1, rk))

/-- `AbsPost` framed triple (`cost = 12`, `L.tailRingReg ∪ L.tailOwnerReg`) for
`bindTailSlotProg`. -/
theorem bindTailSlotProg_framedTriple_abs {w b rk tIdx : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hb : b < L.M) (hrk : rk < 6 * L.K)
    (ht : tIdx < 8 * L.M * L.K) :
    Memory.FramedTriple w s₀ (bindTailSlotProg (L, (b, (rk, tIdx)))) 12
      (L.tailRingReg ∪ L.tailOwnerReg)
      (AbsPost L hval s₀
        (Function.update (Function.update (Function.update ((L.packedLayout hval).abs s₀.mem)
          (.tailRing (b * (6 * L.K) + rk)) tIdx) (.tailOwner (2 * tIdx)) b)
          (.tailOwner (2 * tIdx + 1)) rk)) := by
  have hpb := ptr_bounds hval
  have hto := BlockPoolLayout.tailOwner_idx_lt ht
  exact ft_abs_wr (ft_wrTailRing_abs hval hwf hfr (BlockPoolLayout.tailRing_idx_lt hb hrk)
      (ht.trans_le hpb.2.2.2.2.1)) rfl Set.subset_union_left Set.subset_union_right
    fun _ f₁ hw₁ g₁ =>
    ft_abs_wr (ft_wrTailOwner_abs hval hw₁ (f₁ ▸ hfr) hto.1 (hb.trans_le hpb.2.1)) g₁
      Set.Subset.rfl Set.Subset.rfl fun _ f₂ hw₂ g₂ =>
      ft_wr_on (ft_wrTailOwner_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr) hto.2 (hrk.trans_le hpb.2.2.1)) g₂

/-- `RealizesBounded .exact` (`work = 0`) certificate for `bindTailSlotProg`. -/
theorem realizesBounded_bindTailSlot :
    RealizesBounded .exact bindTailSlotProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (rk, tIdx))) _ =>
        L.Valid w ∧ b < L.M ∧ rk < 6 * L.K ∧ tIdx < 8 * L.M * L.K)
      (fun _ _ => 0) := by
  have htr := realizesBounded_wrTailRingIdx
  have hto := realizesBounded_wrTailOwner
  realize
  all_goals
    rcases d with ⟨L, ⟨b, ⟨rk, tIdx⟩⟩⟩
    obtain ⟨hval, hb, hrk, ht⟩ := h
    proj_nf at *
    have := hval.bounds_for_omega
    have hmul : b * (6 * L.K) + rk < L.tailRingCap := BlockPoolLayout.tailRing_idx_lt hb hrk
    have := Nat.lt_trans hmul hval.fits_tailRingCap
  all_goals
    have h16 : 16 * L.M * L.K = 2 * (8 * L.M * L.K) := by ring
    first | fits | omega

/-- Push physical block `P` onto the unreserved-block stack in `blkReg` / `hdrReg`. -/
@[expose] def unresPushProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, P) => do
    let ulen ← Memory.read (L.hdrBase + 1)
    wrBlkArrProg (L, (4 * P, 0))
    wrBlkArrProg (L, (4 * P + 1, ulen))
    wrBlkArrProg (L, (4 * ulen + 3, P))
    Memory.write (L.hdrBase + 1) (ulen + 1)

/-- `AbsPost` framed triple (`cost ≤ 14`, `L.hdrReg ∪ L.blkReg`) for `unresPushProg`. -/
theorem unresPushProg_framedTriple_abs {w P : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hP : P < L.maxBlks) (hu : s₀.mem (L.hdrBase + 1) < L.maxBlks) :
    let u := s₀.mem (L.hdrBase + 1)
    Memory.FramedTriple w s₀ (unresPushProg (L, P)) 14 (L.hdrReg ∪ L.blkReg)
      (AbsPost L hval s₀
        (Function.update (Function.update (Function.update (Function.update
          ((L.packedLayout hval).abs s₀.mem) (.blk (4 * P)) 0) (.blk (4 * P + 1)) u)
          (.blk (4 * u + 3)) P) (.hdr 1) (u + 1))) := by
  have hpb := ptr_bounds hval
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hu_fit : Fits w (s₀.mem (L.hdrBase + 1) + 1) :=
    (by omega : s₀.mem (L.hdrBase + 1) + 1 ≤ L.maxBlks).trans_lt hval.fits_maxBlks
  unfold unresPushProg
  refine Memory.FramedTriple.read_bind (by omega) ?_
  exact ft_abs_wr (ft_wrBlk_abs hval hwf hfr (by omega : 4 * P < 4 * L.maxBlks)
      (Nat.two_pow_pos _)) rfl Set.subset_union_right Set.Subset.rfl fun _ f₁ hw₁ g₁ =>
    ft_abs_wr (ft_wrBlk_abs hval hw₁ (f₁ ▸ hfr) (by omega : 4 * P + 1 < 4 * L.maxBlks)
        (hu.trans_le hpb.2.2.2.2.2.2.1)) g₁ Set.subset_union_right Set.Subset.rfl
      fun _ f₂ hw₂ g₂ =>
      ft_abs_wr (ft_wrBlk_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr)
          (by omega : 4 * s₀.mem (L.hdrBase + 1) + 3 < 4 * L.maxBlks)
          (hP.trans_le hpb.2.2.2.2.2.2.1)) g₂ Set.subset_union_right Set.subset_union_left
        fun _ f₃ hw₃ g₃ =>
        ft_wr_on (ft_wrHdr_abs hval hw₃ (f₃ ▸ f₂ ▸ f₁ ▸ hfr) (j := 1) (by decide) hu_fit) g₃

/-- Bounded realization for `unresPushProg`. -/
theorem realizesBounded_unresPush :
    RealizesBounded .exact unresPushProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, P) s => L.Valid w ∧ L.inFrontier s.frontier ∧ P < L.maxBlks ∧
        s.mem (L.hdrBase + 1) < L.maxBlks) (fun _ _ => 0) := by
  have hbk := realizesBounded_wrBlkArr
  realize
  all_goals
    rcases d with ⟨L, P⟩
    obtain ⟨hval, hfr, hP, hu⟩ := h
    proj_nf at *
    have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have h11 := hval.eleven_le_w
    have hf : L.hdrBase + 8 < 2 ^ w := hval.hwEq ▸ hval.hfitRegs.1
    have := hval.bounds_for_omega
  all_goals first | fits | omega

/-- Allocate a tail-block ID (popping `freeTbStack` or advancing `tbHighWater`) for `P`
(`cost ≤ 12`). -/
@[expose] def allocTbForProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, P) => do
    let ft ← Memory.read (L.hdrBase + 3)
    if 0 < ft then
      let tb ← rdTailRingIdxProg (L, 6 * L.M * L.K + 2 * (ft - 1))
      Memory.write (L.hdrBase + 3) (ft - 1)
      wrBlkArrProg (L, (4 * P + 2, tb))
      wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * tb + 1, P))
    else
      let tb ← Memory.read (L.hdrBase + 2)
      Memory.write (L.hdrBase + 2) (tb + 1)
      wrBlkArrProg (L, (4 * P + 2, tb))
      wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * tb + 1, P))

private theorem allocTb_fit_8M {w : ℕ} {L : BlockPoolLayout} (hval : L.Valid w) :
    ∀ x, x ≤ 8 * L.M → Fits w x := fun x hx => by
  stride_omega [hval.fit_tailOwner, Nat.le_mul_of_pos_right (8 * L.M) hval.K_pos]

private theorem allocTb_tail_abs {w P tb j v : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hP : P < L.maxBlks) (htb : tb < 8 * L.M) (hj : j < 8) (hv : Fits w v) :
    Memory.FramedTriple w s₀
      (do Memory.write (L.hdrBase + j) v
          wrBlkArrProg (L, (4 * P + 2, tb))
          wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * tb + 1, P)))
      9 (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg)
      (AbsPost L hval s₀
        (Function.update (Function.update (Function.update ((L.packedLayout hval).abs s₀.mem)
          (.hdr j) v) (.blk (4 * P + 2)) tb) (.tailRing (6 * L.M * L.K + 2 * tb + 1)) P)) := by
  have hpb := ptr_bounds hval
  exact ft_abs_wr (ft_wrHdr_abs hval hwf hfr hj hv) rfl
    (Set.subset_union_left.trans Set.subset_union_left) Set.Subset.rfl fun _ f₁ hw₁ g₁ =>
    ft_abs_wr (ft_wrBlk_abs hval hw₁ (f₁ ▸ hfr) (by omega : 4 * P + 2 < 4 * L.maxBlks)
        (htb.trans_le hpb.2.2.2.1)) g₁
      (Set.subset_union_right.trans Set.subset_union_left) Set.subset_union_right
      fun _ f₂ hw₂ g₂ =>
      ft_wr_on (ft_wrTailRing_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr) (BlockPoolLayout.tb_idx_lt htb).2
        (hP.trans_le hpb.2.2.2.2.2.2.1)) g₂

/-- `AbsPost` framed triple (`cost ≤ 12`, `L.hdrReg ∪ L.blkReg ∪ L.tailRingReg`) for
`allocTbForProg`. -/
theorem allocTbForProg_framedTriple_abs {w P : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hP : P < L.maxBlks) (hft : s₀.mem (L.hdrBase + 3) ≤ 8 * L.M)
    (hpop : 0 < s₀.mem (L.hdrBase + 3) →
      L.rdFreeTbStack s₀.mem (s₀.mem (L.hdrBase + 3) - 1) < 8 * L.M)
    (hnew : s₀.mem (L.hdrBase + 3) = 0 → s₀.mem (L.hdrBase + 2) < 8 * L.M) :
    let ft := s₀.mem (L.hdrBase + 3)
    let thw := s₀.mem (L.hdrBase + 2)
    let tb := if 0 < ft then L.rdFreeTbStack s₀.mem (ft - 1) else thw
    let g₁ := if 0 < ft then Function.update ((L.packedLayout hval).abs s₀.mem) (.hdr 3) (ft - 1)
      else Function.update ((L.packedLayout hval).abs s₀.mem) (.hdr 2) (thw + 1)
    Memory.FramedTriple w s₀ (allocTbForProg (L, P)) 12
      (L.hdrReg ∪ L.blkReg ∪ L.tailRingReg)
      (AbsPost L hval s₀
        (Function.update (Function.update g₁ (.blk (4 * P + 2)) tb)
          (.tailRing (6 * L.M * L.K + 2 * tb + 1)) P)) := by
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  unfold allocTbForProg
  framed_triple_step
  by_cases hpos : 0 < s₀.mem (L.hdrBase + 3)
  · rw [ite_eq_left hpos]
    have hrd := ft_rdTailRing hval hfr
      (BlockPoolLayout.tb_idx_lt (by omega : s₀.mem (L.hdrBase + 3) - 1 < 8 * L.M)).1
    apply Memory.FramedTriple.call_eq (c₂ := 9) hrd (Set.empty_subset _)
    simpa only [ite_eq_left hpos, BlockPoolLayout.rdFreeTbStack] using allocTb_tail_abs (j := 3)
      (v := s₀.mem (L.hdrBase + 3) - 1) hval hwf hfr hP (hpop hpos) (by decide)
      (allocTb_fit_8M hval _ (by omega))
  · rw [ite_eq_right hpos]
    framed_triple_step
    simpa only [ite_eq_right hpos] using (allocTb_tail_abs (j := 2)
      (v := s₀.mem (L.hdrBase + 2) + 1) hval hwf hfr hP (hnew (by omega)) (by decide)
      (allocTb_fit_8M hval _ (by omega))).mono (by decide) fun _ _ h => h

attribute [local wram_arith] BlockPoolLayout.tailRingCap

/-- Parameter-free `RealizesBounded .exact` certificate for `allocTbForProg`. -/
theorem realizesBounded_allocTbFor :
    RealizesBounded .exact allocTbForProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, P) s => L.Valid w ∧ L.inFrontier s.frontier ∧ P < L.maxBlks ∧
        s.mem (L.hdrBase + 3) ≤ 8 * L.M ∧
        (0 < s.mem (L.hdrBase + 3) → L.rdFreeTbStack s.mem (s.mem (L.hdrBase + 3) - 1) < 8 * L.M) ∧
        (s.mem (L.hdrBase + 3) = 0 → s.mem (L.hdrBase + 2) < 8 * L.M)) (fun _ _ => 0) := by
  have htr_r := realizesBounded_rdTailRingIdx
  have hbk_w := realizesBounded_wrBlkArr
  have htr_w := realizesBounded_wrTailRingIdx
  realize
  all_goals try exact h.1
  all_goals
    rcases d with ⟨L, P⟩
    obtain ⟨hval, hfr, hP, hft, hpop, hnew⟩ := h
    have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have h11 := hval.eleven_le_w
    have hf : L.hdrBase + 8 < 2 ^ w := hval.hwEq ▸ hval.hfitRegs.1
    have := hval.bounds_for_omega
    have htr_w : L.tailRingCap < 2 ^ w := hval.hwEq ▸ hval.fits_tailRingCap
    have h8M_w : 8 * L.M < 2 ^ w :=
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos two_pos hval.K_pos)).trans_lt
        (show 8 * L.M * (2 * L.K) < 2 ^ w by
          rw [show 8 * L.M * (2 * L.K) = 16 * L.M * L.K by ring]
          exact hval.hwEq ▸ hval.fit_tailOwner)
  all_goals
    simp only [clientResult_rdTailRingIdxProg] at *
    dsimp only [BlockPoolLayout.rdFreeTbStack] at *
    proj_nf at *
    first
      | (by_cases hpos : 0 < s.mem (L.hdrBase + 3)
         · have hp := hpop hpos
           stride_omega
         · contradiction)
      | (have hn := hnew (by omega)
         stride_omega)
      | stride_omega

private structure RawPostAppendCommon (bp bp' : BlockPoolState) (b : ℕ) : Prop where
  M : bp'.M = bp.M
  K : bp'.K = bp.K
  maxSlabs : bp'.maxSlabs = bp.maxSlabs
  nSide : bp'.nSide = bp.nSide + 1
  q : bp'.q = bp.q
  r : bp'.r = Function.update bp.r b (bp.r b + 1)
  head : bp'.head = bp.head
  actCode : bp'.actCode = bp.actCode
  actBlk : bp'.actBlk = bp.actBlk
  slabOf : bp'.slabOf = bp.slabOf
  tailRing : bp'.tailRing = Function.update bp.tailRing b
    (Function.update (bp.tailRing b) ((bp.head b + bp.r b) % (6 * bp.K))
      (bp.blkMeta2 bp.bFull * bp.K + bp.rem))
  tailOwnerBkt : bp'.tailOwnerBkt =
    Function.update bp.tailOwnerBkt (bp.blkMeta2 bp.bFull * bp.K + bp.rem) b
  tailOwnerRing : bp'.tailOwnerRing =
    Function.update bp.tailOwnerRing (bp.blkMeta2 bp.bFull * bp.K + bp.rem)
      ((bp.head b + bp.r b) % (6 * bp.K))
  hdr47 : ∀ j, 4 ≤ j → j < 8 → bp'.hdrVal j = bp.hdrVal j

private theorem rawPostAppend_common_loc (bp : BlockPoolState) (b : ℕ) :
    RawPostAppendCommon bp (bp.rawPostAppend b) b := by
  dsimp only [BlockPoolState.rawPostAppend, BlockPoolState.allocTbFor,
    BlockPoolState.unresPush, BlockPoolState.bindTailSlot]
  split_ifs <;>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun j hj4 hj8 => by match j, hj4, hj8 with | 4, _, _ | 5, _, _ | 6, _, _ | 7, _, _ => rfl⟩

private abbrev rawAppendWrite3Upd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (b rk_new t_new n_new r_new : ℕ) : BlockPoolCell → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update g₀
    (.tailRing (b * (6 * L.K) + rk_new)) t_new) (.tailOwner (2 * t_new)) b)
    (.tailOwner (2 * t_new + 1)) rk_new) (.hdr 0) n_new) (.bktMeta (L.bktStride * b + 1)) r_new

private abbrev rawAppendRollUpd (L : BlockPoolLayout) (g₁ : BlockPoolCell → ℕ)
    (bp : BlockPoolState) (tb : ℕ) : BlockPoolCell → ℕ :=
  let g₂ := Function.update (Function.update (Function.update (Function.update g₁
    (.blk (4 * bp.bFull)) 0) (.blk (4 * bp.bFull + 1)) bp.unresLen)
    (.blk (4 * bp.unresLen + 3)) bp.bFull) (.hdr 1) (bp.unresLen + 1)
  let g₃ := if 0 < bp.freeTbTop then Function.update g₂ (.hdr 3) (bp.freeTbTop - 1)
    else Function.update g₂ (.hdr 2) (bp.tbHighWater + 1)
  Function.update (Function.update (Function.update g₃ (.blk (4 * (bp.bFull + 1) + 2)) tb)
    (.tailRing (6 * L.M * L.K + 2 * tb + 1)) (bp.bFull + 1)) (.blk (4 * (bp.bFull + 1))) 0

private theorem rawAppend_write3_abs {w b rk_new t_new n_new r_new : ℕ}
    {L : BlockPoolLayout} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hb : b < L.M) (hrk : rk_new < 6 * L.K)
    (ht : t_new < 8 * L.M * L.K) (hn_fit : Fits w n_new) (hr_lt : r_new < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₀
      (do bindTailSlotProg (L, (b, (rk_new, t_new)))
          Memory.write (L.hdrBase + 0) n_new
          wrBktMetaProg (L, (L.bktStride * b + 1, r_new)))
      17 L.footprint
      (AbsPost L hval s₀ (rawAppendWrite3Upd L ((L.packedLayout hval).abs s₀.mem)
        b rk_new t_new n_new r_new)) :=
  ft_abs_seq (bindTailSlotProg_framedTriple_abs hval hwf hfr hb hrk ht)
    (Set.union_subset L.reg_sub_fp.2.2.2.1 L.reg_sub_fp.2.2.2.2.2) Set.Subset.rfl
    fun _ f₁ hw₁ g₁ =>
    ft_abs_wr (ft_wrHdr_abs hval hw₁ (f₁ ▸ hfr) (j := 0) (by decide) hn_fit) g₁
      L.reg_sub_fp.1 L.reg_sub_fp.2.1 fun _ f₂ hw₂ g₂ =>
      ft_wr_on (ft_wrBktMeta_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr)
        (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by decide)) hr_lt) g₂

private abbrev rawPostAppendUpd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (bp : BlockPoolState) (b : ℕ) : BlockPoolCell → ℕ :=
  let g₁ := rawAppendWrite3Upd L g₀ b ((bp.head b + bp.r b) % (6 * L.K))
    (bp.blkMeta2 bp.bFull * L.K + bp.rem) (bp.nSide + 1) (bp.r b + 1)
  if bp.rem + 1 < L.K then g₁
  else rawAppendRollUpd L g₁ bp
    (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater)

private theorem rawPostAppend_bkt_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hval : L.Valid w) (hM : bp.M = L.M) (hK : bp.K = L.K)
    (hv : bp.CoreValid) (hb : b < L.M) (a₀ : BlockPoolAbsRep L bp g₀)
    (hg : g = rawPostAppendUpd L g₀ bp b) :
    let bp' := bp.rawPostAppend b
    (∀ b' < L.M, ∀ j < 5, (j = 4 → bp'.actCode b' ≠ 0) →
      g (.bktMeta (L.bktStride * b' + j)) = bp'.bktMetaVal b' j) ∧
    (∀ b' < L.M, ∀ vp < bp'.q b', g (.slabOf (b' * L.maxSlabs + vp)) = bp'.slabOf b' vp) ∧
    (∀ b' < L.M, ∀ k, bp'.actCur b' ≤ k → k < bp'.r b' →
      g (.tailRing (b' * (6 * L.K) + (bp'.head b' + k) % (6 * L.K))) =
        bp'.tailRing b' ((bp'.head b' + k) % (6 * L.K))) := by
  have hc := rawPostAppend_common_loc bp b
  refine ⟨fun b' hb' j hj h4 => ?_,
    fun b' hb' vp hvp => by
      simp only [hg, rawPostAppendUpd, rawAppendRollUpd, rawAppendWrite3Upd, ite_apply,
        Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_self]
      exact hc.slabOf ▸ a₀.bkt_slabOf b' hb' vp (hc.q ▸ hvp),
    fun b' hb' k hk1 hk2 => ?_⟩
  · simp only [hg, rawPostAppendUpd, rawAppendRollUpd, rawAppendWrite3Upd, ite_apply,
      Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_self,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.bktMeta.inj)]
    by_cases hbj : b' = b ∧ j = 1
    · rcases hbj with ⟨rfl, rfl⟩
      rw [BlockPoolState.bktMetaVal, hc.r]
      update_simp
    · have hne : b' ≠ b ∨ j ≠ 1 := not_and_or.mp hbj
      rw [Function.update_of_ne (BlockPoolLayout.bktMeta_idx_inj hval (j := 1) (by decide) hj hne)]
      refine (a₀.bktMeta b' hb' j hj (hc.actCode ▸ h4)).trans ?_
      match j, hj, hne with
      | 0, _, _ => exact congrFun hc.q.symm b'
      | 1, _, h =>
        rw [BlockPoolState.bktMetaVal, BlockPoolState.bktMetaVal, hc.r,
          Function.update_of_ne (h.resolve_right (by decide))]
      | 2, _, _ => exact congrFun hc.head.symm b'
      | 3, _, _ => exact congrFun hc.actCode.symm b'
      | 4, _, _ => exact congrFun hc.actBlk.symm b'
  · rw [BlockPoolState.actCur_of_eq hc.K (congrFun hc.actCode b')] at hk1
    have hrk_lt := Nat.mod_lt (bp.head b' + k) (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
    have hrk_b := Nat.mod_lt (bp.head b + bp.r b) (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
    have hne_tb : b' * (6 * L.K) + (bp.head b' + k) % (6 * L.K) ≠
        6 * L.M * L.K + 2 * (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1)
          else bp.tbHighWater) + 1 :=
      Nat.add_assoc .. ▸ (BlockPoolLayout.tailRing_slot_ne_tb hb' hrk_lt).symm
    rw [hc.head, hc.tailRing]
    simp only [hg, rawPostAppendUpd, rawAppendRollUpd, rawAppendWrite3Upd, ite_apply,
      Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_self,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.tailRing.inj), hne_tb]
    by_cases he : b' = b
    · subst he
      rw [hc.r, Function.update_self] at hk2
      rcases eq_or_ne k (bp.r b') with rfl | hkl
      · rw [Function.update_self, Function.update_self, ← hK, Function.update_self]
      · have hrk_ne := tailRing_slot_ne_add hv hM.symm hK.symm hb' (by omega) le_rfl hkl
        have hsl := BlockPoolLayout.tailRing_slot_inj (b₁ := b') (b₂ := b') hrk_lt hrk_b
          (Or.inr hrk_ne)
        rw [Function.update_of_ne hsl, Function.update_self, hK, Function.update_of_ne hrk_ne]
        exact a₀.bkt_tailRing b' hb' k hk1 (by omega)
    · rw [hc.r, Function.update_of_ne he] at hk2
      have hsl := BlockPoolLayout.tailRing_slot_inj hrk_lt hrk_b (Or.inl he)
      rw [Function.update_of_ne hsl, Function.update_of_ne he]
      exact a₀.bkt_tailRing b' hb' k hk1 hk2

private theorem rawPostAppend_tailOwner_abs {b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {g₀ g : BlockPoolCell → ℕ}
    (hM : bp.M = L.M) (hK : bp.K = L.K) (hv : bp.CoreValid) (a₀ : BlockPoolAbsRep L bp g₀)
    (hg : g = rawPostAppendUpd L g₀ bp b) :
    let bp' := bp.rawPostAppend b
    ∀ u, bp'.LiveTail u →
      g (.tailOwner (2 * u)) = bp'.tailOwnerBkt u ∧
      g (.tailOwner (2 * u + 1)) = bp'.tailOwnerRing u := by
  have hc := rawPostAppend_common_loc bp b
  dsimp only
  intro u hu
  rw [hc.tailOwnerBkt, hc.tailOwnerRing]
  simp only [hg, rawPostAppendUpd, rawAppendRollUpd, rawAppendWrite3Upd, ite_apply,
    Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_self,
    Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.tailOwner.inj)]
  rcases eq_or_ne u (bp.blkMeta2 bp.bFull * bp.K + bp.rem) with rfl | hne
  · rw [← hK]
    exact ⟨by update_simp, by update_simp⟩
  · obtain ⟨b', hb', k, hk1, hk2, htr'⟩ := hu
    rw [hc.M] at hb'
    rw [BlockPoolState.actCur_of_eq hc.K (congrFun hc.actCode b')] at hk1
    rw [hc.r] at hk2
    rw [hc.head, hc.K, hc.tailRing] at htr'
    have hx0 : bp.LiveTail u := by
      by_cases he : b' = b
      · subst he
        rw [Function.update_self] at hk2 htr'
        rcases eq_or_ne k (bp.r b') with rfl | hkl
        · rw [Function.update_self] at htr'
          exact absurd htr'.symm hne
        · have hrk_ne := hK ▸ tailRing_slot_ne_add hv hM.symm hK.symm (hM ▸ hb')
            (by omega) le_rfl hkl
          rw [Function.update_of_ne hrk_ne] at htr'
          exact ⟨b', hb', k, hk1, by omega, htr'⟩
      · rw [Function.update_of_ne he] at hk2 htr'
        exact ⟨b', hb', k, hk1, hk2, htr'⟩
    have hneL : u ≠ bp.blkMeta2 bp.bFull * L.K + bp.rem := hK ▸ hne
    exact ⟨by update_simp using a₀.tailOwnerBkt u hx0,
      by update_simp using a₀.tailOwnerRing u hx0⟩

private theorem rawPostAppend_else_fields {bp : BlockPoolState} (hv : bp.CoreValid) (b : ℕ)
    (hmid : ¬ bp.rem + 1 < bp.K) :
    let bp' := bp.rawPostAppend b
    bp'.bFull = bp.bFull + 1 ∧
    bp'.blkTag = Function.update bp.blkTag (bp.bFull + 1) 0 ∧
    bp'.blkMeta1 = Function.update bp.blkMeta1 bp.bFull bp.unresLen ∧
    bp'.unresLen = bp.unresLen + 1 ∧
    bp'.unresStack = Function.update bp.unresStack bp.unresLen bp.bFull ∧
    bp'.tbHighWater = (if 0 < bp.freeTbTop then bp.tbHighWater else bp.tbHighWater + 1) ∧
    bp'.freeTbTop = (if 0 < bp.freeTbTop then bp.freeTbTop - 1 else bp.freeTbTop) ∧
    bp'.freeTbStack = bp.freeTbStack ∧
    bp'.tbPhysBlk = (bp.allocTbFor (bp.bFull + 1)).tbPhysBlk ∧
    bp'.blkMeta2 = (bp.allocTbFor (bp.bFull + 1)).blkMeta2 := by
  have hc := rawPostAppend_common_loc bp b
  have hbf : (bp.rawPostAppend b).bFull = bp.bFull + 1 := by
    rw [BlockPoolState.bFull, hc.nSide, hc.K, hv.nSide_succ_of_last_slot hmid,
      Nat.mul_div_cancel _ hv.K_pos]
  refine ⟨hbf, ?_⟩
  unfold BlockPoolState.rawPostAppend
  rw [ite_eq_right hmid]
  unfold BlockPoolState.allocTbFor BlockPoolState.unresPush BlockPoolState.bindTailSlot
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · split_ifs <;> simp [show Function.update bp.blkTag bp.bFull 0 = bp.blkTag from
        Function.update_eq_self_iff.mpr hv.blkTag_top.symm]
  all_goals split_ifs <;> rfl

private theorem rawPostAppend_else_blk_tb_abs {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hv : bp.CoreValid) (hK : bp.K = L.K) (hKpos : 0 < L.K)
    (hb : b < L.M) (hnfull : ¬ bp.rem + 1 < L.K) (a₀ : BlockPoolAbsRep L bp g₀)
    (hg : g = rawPostAppendUpd L g₀ bp b) :
    let bp' := bp.rawPostAppend b
    (∀ P ≤ bp'.bFull, g (.blk (4 * P)) = bp'.blkTag P ∧
      (P < bp'.bFull → g (.blk (4 * P + 1)) = bp'.blkMeta1 P) ∧
      g (.blk (4 * P + 2)) = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, g (.blk (4 * i + 3)) = bp'.unresStack i) ∧
    (∀ i < bp'.freeTbTop, g (.tailRing (6 * L.M * L.K + 2 * i)) = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      g (.tailRing (6 * L.M * L.K + 2 * bp'.blkMeta2 P + 1)) =
        bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  rw [rawPostAppendUpd, ite_eq_right hnfull] at hg
  obtain ⟨hbf, hbtg, hbm1, hul, hus, _, hft, hfts, htbp, hbm2⟩ :=
    rawPostAppend_else_fields hv b (hK ▸ hnfull)
  have h_al := bp.allocTbFor_unchanged (bp.bFull + 1)
  have h_top := bp.allocTbFor_meta2_top (bp.bFull + 1)
  let tb := if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater
  have htr_ne : ∀ i, 6 * L.M * L.K + i ≠ b * (6 * L.K) + (bp.head b + bp.r b) % (6 * L.K) :=
    fun _ => BlockPoolLayout.tailRing_slot_ne_tb hb (Nat.mod_lt _ (Nat.mul_pos (by decide) hKpos))
  have hblk : ∀ ix, g (.blk ix) =
      Function.update (Function.update (Function.update (Function.update (Function.update
        (fun i => g₀ (.blk i)) (4 * bp.bFull) 0) (4 * bp.bFull + 1) bp.unresLen)
        (4 * bp.unresLen + 3) bp.bFull) (4 * (bp.bFull + 1) + 2) tb) (4 * (bp.bFull + 1)) 0 ix :=
    fun _ => by
      simp only [hg, rawAppendRollUpd, rawAppendWrite3Upd, ite_apply, Function.update_of_ne, ne_eq,
        reduceCtorEq, not_false_eq_true, ite_self,
        Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.blk.inj),
        tb]
  have htr : ∀ ix, g (.tailRing ix) =
      Function.update (Function.update (fun i => g₀ (.tailRing i))
        (b * (6 * L.K) + (bp.head b + bp.r b) % (6 * L.K)) (bp.blkMeta2 bp.bFull * L.K + bp.rem))
        (6 * L.M * L.K + 2 * tb + 1) (bp.bFull + 1) ix := fun _ => by
    simp only [hg, rawAppendRollUpd, rawAppendWrite3Upd, ite_apply, Function.update_of_ne, ne_eq,
      reduceCtorEq, not_false_eq_true, ite_self,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.tailRing.inj), tb]
  refine ⟨fun P hP => ?_, fun i hi => ?_, fun i hi => ?_, fun P hP ht => ?_⟩
  · rw [hbf] at hP
    rw [hbtg, hbm1, hbm2, hbf, hblk, hblk, hblk]
    rcases eq_or_ne P (bp.bFull + 1) with rfl | hne1
    · exact ⟨by update_simp, fun h => absurd rfl (ne_of_lt h), by
        rw [h_top.1]
        update_simp⟩
    · have hPle : P ≤ bp.bFull := by omega
      rw [Function.update_of_ne hne1, h_al.blkMeta2_ne P hne1]
      rcases eq_or_ne P bp.bFull with rfl | hne0
      · exact ⟨by update_simp using hv.blkTag_top.symm, fun _ => by update_simp,
          by update_simp using a₀.blkMeta2 bp.bFull hPle⟩
      · exact ⟨by update_simp using a₀.blkTag P hPle,
          fun _ => by update_simp using a₀.blkMeta1 P (by omega),
          by update_simp using a₀.blkMeta2 P hPle⟩
  · rw [hul] at hi
    rw [hus, hblk]
    rcases eq_or_ne i bp.unresLen with rfl | hne
    · update_simp
    · update_simp using a₀.unresStack i (by omega)
  · rw [hft] at hi
    rw [hfts, htr]
    have := htr_ne (2 * i)
    update_simp using a₀.freeTbStack i (by split_ifs at hi <;> omega)
  · rw [hbf] at hP
    rw [hbtg] at ht
    rw [hbm2, htbp, htr]
    rcases eq_or_ne P (bp.bFull + 1) with rfl | hne
    · rw [h_top.1, h_top.2.1]
      update_simp
    · have hPle : P ≤ bp.bFull := by omega
      rw [Function.update_of_ne hne] at ht
      have hne_tb := hv.allocTbFor_tb_ne hPle ht
      have htr_p := Nat.add_assoc .. ▸ htr_ne (2 * bp.blkMeta2 P + 1)
      rw [h_al.blkMeta2_ne P hne]
      update_simp using (a₀.tbPhysBlk P hPle ht).trans
        ((hv.tbAlloc.tb_fwd P hPle ht).2.trans (hv.allocTbFor_tbPhysBlk_pres hPle ht).symm)

private theorem rawPostAppend_hdr_blk_abs {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hv : bp.CoreValid) (hK : bp.K = L.K) (hKpos : 0 < L.K)
    (hb : b < L.M) (a₀ : BlockPoolAbsRep L bp g₀) (hg : g = rawPostAppendUpd L g₀ bp b) :
    let bp' := bp.rawPostAppend b
    (∀ j < 8, g (.hdr j) = bp'.hdrVal j) ∧
    (∀ P ≤ bp'.bFull, g (.blk (4 * P)) = bp'.blkTag P ∧
      (P < bp'.bFull → g (.blk (4 * P + 1)) = bp'.blkMeta1 P) ∧
      g (.blk (4 * P + 2)) = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, g (.blk (4 * i + 3)) = bp'.unresStack i) ∧
    (∀ i < bp'.freeTbTop, g (.tailRing (6 * L.M * L.K + 2 * i)) = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      g (.tailRing (6 * L.M * L.K + 2 * bp'.blkMeta2 P + 1)) =
        bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  have hc := rawPostAppend_common_loc bp b
  by_cases hmid : bp.rem + 1 < L.K
  · have hbf : (bp.rawPostAppend b).bFull = bp.bFull := by
      have hdiv : (bp.nSide + 1) / bp.K = bp.bFull := by
        stride_omega [bp.nSide_eq, hv.K_pos, hK ▸ hmid,
          Nat.mul_comm bp.K ((bp.nSide + 1) / bp.K)]
      simpa only [BlockPoolState.bFull, hc.nSide, hc.K] using hdiv
    have htr_ne : ∀ i, 6 * L.M * L.K + i ≠ b * (6 * L.K) + (bp.head b + bp.r b) % (6 * L.K) :=
      fun _ => BlockPoolLayout.tailRing_slot_ne_tb hb (Nat.mod_lt _ (Nat.mul_pos (by decide) hKpos))
    have hblk : ∀ ix, g (.blk ix) = g₀ (.blk ix) := fun _ => by
      simp only [hg, rawPostAppendUpd, ite_eq_left hmid, rawAppendWrite3Upd,
        Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
    have htr : ∀ i, g (.tailRing (6 * L.M * L.K + i)) = g₀ (.tailRing (6 * L.M * L.K + i)) :=
      fun i => by
        simp only [hg, rawPostAppendUpd, ite_eq_left hmid, rawAppendWrite3Upd,
          Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, htr_ne i,
          Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.tailRing.inj)]
    dsimp only
    unfold BlockPoolState.rawPostAppend at hbf ⊢
    rw [ite_eq_left (hK ▸ hmid)] at hbf ⊢
    dsimp only [BlockPoolState.bindTailSlot] at hbf ⊢
    refine ⟨fun j hj => ?_,
      fun P hP => ⟨(hblk _).trans (a₀.blkTag P (hbf ▸ hP)),
        fun hP' => (hblk _).trans (a₀.blkMeta1 P (hbf ▸ hP')),
        (hblk _).trans (a₀.blkMeta2 P (hbf ▸ hP))⟩,
      fun i hi => (hblk _).trans (a₀.unresStack i hi),
      fun i hi => (htr (2 * i)).trans (a₀.freeTbStack i hi),
      fun P hP ht => (Nat.add_assoc .. ▸ htr (2 * bp.blkMeta2 P + 1)).trans
        (a₀.tbPhysBlk P (hbf ▸ hP) ht)⟩
    simp only [hg, rawPostAppendUpd, ite_eq_left hmid, rawAppendWrite3Upd, Function.update_of_ne,
      ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.hdr.inj)]
    match j, hj with
    | 0, _ => update_simp
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => update_simp using a₀.hdr _ (by decide)
  · refine ⟨fun j hj => ?_, rawPostAppend_else_blk_tb_abs hv hK hKpos hb hmid a₀ hg⟩
    obtain ⟨_, _, _, hul, _, hthw, hft, _, _, _⟩ := rawPostAppend_else_fields hv b (hK ▸ hmid)
    simp only [hg, rawPostAppendUpd, ite_eq_right hmid, rawAppendRollUpd, rawAppendWrite3Upd,
      ite_apply, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.hdr.inj)]
    match j, hj with
    | 0, _ =>
      rw [BlockPoolState.hdrVal, hc.nSide]
      split_ifs <;> update_simp
    | 1, _ =>
      rw [BlockPoolState.hdrVal, hul]
      split_ifs <;> update_simp
    | 2, _ =>
      rw [BlockPoolState.hdrVal, hthw]
      split_ifs
      · update_simp using a₀.hdr 2 (by decide)
      · update_simp
    | 3, _ =>
      rw [BlockPoolState.hdrVal, hft]
      split_ifs
      · update_simp
      · update_simp using a₀.hdr 3 (by decide)
    | 4, _ | 5, _ | 6, _ | 7, _ =>
      rw [hc.hdr47 _ (by decide) (by decide)]
      split_ifs <;> update_simp using a₀.hdr _ (by decide)

private theorem rawPostAppend_rep_of_abs {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ t : Memory.State} (hval : L.Valid w)
    (hwf₀ : Memory.WellFormed w s₀) (hwt : Memory.WellFormed w t)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced) (hb : b < L.M)
    (hcap : bp.bktCount b < L.maxSlabs * L.K) (hn_max : bp.nSide + 1 < L.maxBlks * L.K)
    (habs : (L.packedLayout hval).abs t.mem =
      rawPostAppendUpd L ((L.packedLayout hval).abs s₀.mem) bp b) :
    BlockPoolRep L (bp.rawPostAppend b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hstep := hbal.rawPostAppend_spec (hrep.M_eq ▸ hb) (hrep.maxSlabs_eq ▸ hrep.K_eq ▸ hcap)
  have hc := rawPostAppend_common_loc bp b
  have a₀ := hrep.to_absRep hval hwf₀ hbal.core
  have hbkt := rawPostAppend_bkt_abs hval hrep.M_eq hrep.K_eq hbal.core hb a₀ habs
  have hto := rawPostAppend_tailOwner_abs hrep.M_eq hrep.K_eq hbal.core a₀ habs
  have hhb := rawPostAppend_hdr_blk_abs hbal.core hrep.K_eq hval.K_pos hb a₀ habs
  refine ⟨BlockPoolRep.of_absRep hval hwt hstep.1.core (hc.M.trans hrep.M_eq)
      (hc.K.trans hrep.K_eq) (hc.maxSlabs.trans hrep.maxSlabs_eq) (hc.nSide ▸ hn_max)
      { hdr := hhb.1
        bktMeta := hbkt.1
        bkt_slabOf := hbkt.2.1
        bkt_tailRing := hbkt.2.2
        blkTag := fun P hP => (hhb.2.1 P hP).1
        blkMeta1 := fun P hP => (hhb.2.1 P hP.le).2.1 hP
        blkMeta2 := fun P hP => (hhb.2.1 P hP).2.2
        unresStack := hhb.2.2.1
        freeTbStack := hhb.2.2.2.1
        tbPhysBlk := hhb.2.2.2.2
        tailOwnerBkt := fun u hu => (hto u hu).1
        tailOwnerRing := fun u hu => (hto u hu).2 },
    BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun b' _ s hs5 hslt => by
      have := BlockPoolLayout.bktMeta_slot_ne_other (b' := b') (b := b) (j := 1)
        (by decide) hs5 hslt
      simp only [habs, rawPostAppendUpd, rawAppendRollUpd, rawAppendWrite3Upd, ite_apply,
        Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_self,
        Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.bktMeta.inj)]
      update_simp⟩

private def rawPostAppendReadProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × (ℕ × ℕ)))
  | (L, b) => do
    let nSide ← Memory.read (L.hdrBase + 0)
    let tbTop ← rdBlkArrProg (L, 4 * (nSide / L.K) + 2)
    let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
    let hd_b ← rdBktMetaProg (L, L.bktStride * b + 2)
    pure (nSide, (tbTop, (r_b, hd_b)))

private def rawPostAppendRollProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, bFull) => do
    unresPushProg (L, bFull)
    allocTbForProg (L, bFull + 1)
    wrBlkArrProg (L, (4 * (bFull + 1), 0))

/-- Compile `bp.rawPostAppend b` into Word-RAM metadata operations (`cost ≤ 60`). -/
def rawPostAppendMetaProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    let (nSide, (tbTop, (r_b, hd_b))) ← rawPostAppendReadProg (L, b)
    let bFull := nSide / L.K
    let rem := nSide % L.K
    let t_new := tbTop * L.K + rem
    let rk_new := (hd_b + r_b) % (6 * L.K)
    bindTailSlotProg (L, (b, (rk_new, t_new)))
    Memory.write (L.hdrBase + 0) (nSide + 1)
    wrBktMetaProg (L, (L.bktStride * b + 1, r_b + 1))
    if rem + 1 < L.K then
      pure ()
    else
      rawPostAppendRollProg (L, bFull)

/-- Defining equation for `rawPostAppendMetaProg` in terms of public layout primitives. -/
theorem rawPostAppendMetaProg_eq (L : BlockPoolLayout) (b : ℕ) :
    rawPostAppendMetaProg (L, b) =
      (do
        let nSide ← Memory.read (L.hdrBase + 0)
        let tbTop ← rdBlkArrProg (L, 4 * (nSide / L.K) + 2)
        let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
        let hd_b ← rdBktMetaProg (L, L.bktStride * b + 2)
        let bFull := nSide / L.K
        let rem := nSide % L.K
        let t_new := tbTop * L.K + rem
        let rk_new := (hd_b + r_b) % (6 * L.K)
        bindTailSlotProg (L, (b, (rk_new, t_new)))
        Memory.write (L.hdrBase + 0) (nSide + 1)
        wrBktMetaProg (L, (L.bktStride * b + 1, r_b + 1))
        if rem + 1 < L.K then
          pure ()
        else do
          unresPushProg (L, bFull)
          allocTbForProg (L, bFull + 1)
          wrBlkArrProg (L, (4 * (bFull + 1), 0))) := by
  simp only [rawPostAppendMetaProg, rawPostAppendReadProg, rawPostAppendRollProg,
    bind_assoc, pure_bind]

/-- Safety precondition for `rawPostAppendMetaProg` realization. -/
@[expose] def RawPostAppendMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s =>
    ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.Balanced ∧ b < L.M ∧ bp.nSide + 1 < L.maxBlks * L.K ∧ Fits w (bp.nSide + 1)

private theorem rawPostAppend_s1_hdr1 {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hw1 : Memory.WellFormed w s₁) (hrep : BlockPoolRep L bp s₀.mem) (hv : bp.CoreValid)
    (g₁ : (L.packedLayout hval).abs s₁.mem =
      rawAppendWrite3Upd L ((L.packedLayout hval).abs s₀.mem) b
        ((bp.head b + bp.r b) % (6 * L.K)) (bp.blkMeta2 bp.bFull * L.K + bp.rem)
        (bp.nSide + 1) (bp.r b + 1)) :
    s₁.mem (L.hdrBase + 1) = bp.unresLen :=
  L.hdr_eq_of_abs hval hw1 (by decide) (by
    simp only [g₁, rawAppendWrite3Upd, Function.update_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.hdr.inj)]
    update_simp using (hrep.to_absRep hval hwf₀ hv).hdr 1 (by decide))

private theorem rawPostAppend_s2_facts {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ s₂ : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hw₂ : Memory.WellFormed w s₂) (hrep : BlockPoolRep L bp s₀.mem) (hv : bp.CoreValid)
    (hb : b < L.M)
    (g₁ : (L.packedLayout hval).abs s₁.mem =
      rawAppendWrite3Upd L ((L.packedLayout hval).abs s₀.mem) b
        ((bp.head b + bp.r b) % (6 * L.K)) (bp.blkMeta2 bp.bFull * L.K + bp.rem)
        (bp.nSide + 1) (bp.r b + 1))
    (g₂ : (L.packedLayout hval).abs s₂.mem =
      Function.update (Function.update (Function.update (Function.update
        ((L.packedLayout hval).abs s₁.mem) (.blk (4 * bp.bFull)) 0)
        (.blk (4 * bp.bFull + 1)) (s₁.mem (L.hdrBase + 1)))
        (.blk (4 * s₁.mem (L.hdrBase + 1) + 3)) bp.bFull)
        (.hdr 1) (s₁.mem (L.hdrBase + 1) + 1)) :
    s₂.mem (L.hdrBase + 2) = bp.tbHighWater ∧ s₂.mem (L.hdrBase + 3) = bp.freeTbTop ∧
      (∀ i < bp.freeTbTop, L.rdFreeTbStack s₂.mem i = bp.freeTbStack i) ∧
      (0 < s₂.mem (L.hdrBase + 3) →
        L.rdFreeTbStack s₂.mem (s₂.mem (L.hdrBase + 3) - 1) < 8 * L.M) ∧
      (s₂.mem (L.hdrBase + 3) = 0 → s₂.mem (L.hdrBase + 2) < 8 * L.M) := by
  have a₀ := hrep.to_absRep hval hwf₀ hv
  have h2 : s₂.mem (L.hdrBase + 2) = bp.tbHighWater :=
    L.hdr_eq_of_abs hval hw₂ (by decide) (by
      simp only [g₂, g₁, rawAppendWrite3Upd, Function.update_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true,
        Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.hdr.inj)]
      update_simp using a₀.hdr 2 (by decide))
  have h3 : s₂.mem (L.hdrBase + 3) = bp.freeTbTop :=
    L.hdr_eq_of_abs hval hw₂ (by decide) (by
      simp only [g₂, g₁, rawAppendWrite3Upd, Function.update_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true,
        Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.hdr.inj)]
      update_simp using a₀.hdr 3 (by decide))
  have hftb : ∀ i < bp.freeTbTop, L.rdFreeTbStack s₂.mem i = bp.freeTbStack i := fun i hi => by
    have hti := (BlockPoolLayout.tb_idx_lt (hrep.M_eq ▸ hi.trans_le hv.freeTbTop_le_max)).1
    have hne := BlockPoolLayout.tailRing_slot_ne_tb (i := 2 * i) hb
      (Nat.mod_lt (bp.head b + bp.r b) (Nat.mul_pos (by decide : 0 < 6) hval.K_pos))
    rw [BlockPoolLayout.rdFreeTbStack, ← L.abs_tailRing hval hti]
    simp only [g₂, g₁, rawAppendWrite3Upd, Function.update_of_ne, ne_eq, reduceCtorEq, hne,
      not_false_eq_true,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.tailRing.inj)]
    exact a₀.freeTbStack i hi
  exact ⟨h2, h3, hftb, fun hp => by
      rw [h3] at hp ⊢
      rw [hftb _ (by omega)]
      exact hrep.M_eq ▸ hv.freeTbStack_top_lt hp,
    fun hz => h2 ▸ hrep.M_eq ▸ hv.tbHighWater_lt_of_freeTbTop_zero (h3 ▸ hz)⟩

private theorem rawPostAppend_roll_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hw1 : Memory.WellFormed w s₁) (hfr1 : L.inFrontier s₁.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hv : bp.CoreValid) (hb : b < L.M)
    (hbf1 : bp.bFull + 1 < L.maxBlks)
    (g₁ : (L.packedLayout hval).abs s₁.mem =
      rawAppendWrite3Upd L ((L.packedLayout hval).abs s₀.mem) b
        ((bp.head b + bp.r b) % (6 * L.K)) (bp.blkMeta2 bp.bFull * L.K + bp.rem)
        (bp.nSide + 1) (bp.r b + 1)) :
    Memory.FramedTriple w s₁ (rawPostAppendRollProg (L, bp.bFull)) 30 L.footprint
      (AbsPost L hval s₁ (rawAppendRollUpd L ((L.packedLayout hval).abs s₁.mem) bp
        (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater))) := by
  have hu1 := rawPostAppend_s1_hdr1 hval hwf₀ hw1 hrep hv g₁
  have hu_lt : bp.unresLen < L.maxBlks := hv.unresLen_le_bFull.trans_lt (by omega)
  have hsub1 : L.hdrReg ∪ L.blkReg ⊆ L.footprint :=
    Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1
  have hsub2 : L.hdrReg ∪ L.blkReg ∪ L.tailRingReg ⊆ L.footprint :=
    Set.union_subset hsub1 L.reg_sub_fp.2.2.2.1
  dsimp only [rawPostAppendRollProg]
  refine ft_abs_seq (c₂ := 16) (unresPushProg_framedTriple_abs hval hw1 hfr1 (P := bp.bFull)
      (by omega) (hu1 ▸ hu_lt)) hsub1 Set.Subset.rfl fun s₂ f₂ hw₂ g₂ => ?_
  obtain ⟨h2, h3, hftb2, hpop, hnew⟩ := rawPostAppend_s2_facts hval hwf₀ hw₂ hrep hv hb g₁ g₂
  have htb_eq : (if 0 < s₂.mem (L.hdrBase + 3) then
      L.rdFreeTbStack s₂.mem (s₂.mem (L.hdrBase + 3) - 1) else s₂.mem (L.hdrBase + 2)) =
      if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater := by
    rw [h3, h2]
    by_cases hp : 0 < bp.freeTbTop
    · rw [ite_eq_left hp, ite_eq_left hp, hftb2 _ (by omega)]
    · rw [ite_eq_right hp, ite_eq_right hp]
  have h_al := allocTbForProg_framedTriple_abs hval hw₂ (f₂ ▸ hfr1) hbf1
    (h3 ▸ hrep.M_eq ▸ hv.freeTbTop_le_max) hpop hnew
  refine ft_abs_seq h_al hsub2 L.reg_sub_fp.2.2.2.2.1 fun s₃ f₃ hw₃ g₃ =>
    (ft_wr_on (ft_wrBlk_abs hval hw₃ (f₃ ▸ f₂ ▸ hfr1) (by omega) (Nat.two_pow_pos _)) g₃).mono
      le_rfl fun _ _ ⟨hr, ft, hwt, habs⟩ => ⟨hr, ft, hwt, by
        rw [htb_eq, g₂, hu1, h3, h2] at habs
        exact habs⟩

private theorem rawPostAppend_reads_ft {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hv : bp.CoreValid) (hb : b < L.M)
    {k : ℕ → ℕ → ℕ → ℕ → Memory.Prog Unit} {c : ℕ} {S : Set ℕ}
    {Q : Unit → Memory.State → Prop}
    (hk : Memory.FramedTriple w s₀
      (k bp.nSide (bp.blkMeta2 bp.bFull) (bp.r b) (bp.head b)) c S Q) :
    Memory.FramedTriple w s₀
      (do let nSide ← Memory.read (L.hdrBase + 0)
          let tbTop ← rdBlkArrProg (L, 4 * (nSide / L.K) + 2)
          let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
          let hd_b ← rdBktMetaProg (L, L.bktStride * b + 2)
          k nSide tbTop r_b hd_b)
      (7 + c) S Q := by
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hK := hrep.K_eq
  have hBf_lt := hv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  have h0_lt := hrep.hdr_nSide
  have h_bf_m2 := hrep.blkMeta2 bp.bFull le_rfl
  have h_bf2 : readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * (bp.nSide / L.K) + 2) =
      bp.blkMeta2 bp.bFull := by
    simpa only [BlockPoolState.bFull, ← hK, BlockPoolLayout.rdBlkMeta2] using h_bf_m2
  have hrd1 := h_bf2 ▸ ft_rdBlk hval hfr (by
    rw [show bp.nSide / L.K = bp.bFull by rw [← hK, BlockPoolState.bFull]]
    omega)
  have hrd2 := hrep.bkt_r b hb ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega))
  have hrd3 := hrep.bkt_head b hb ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega))
  obtain ⟨_, _, -, -, hk_eq, -, hpost⟩ := hk.exists_eq
  framed_triple [h0_lt]

/-- `FramedTriple` specification for `rawPostAppendMetaProg` (`cost ≤ 60`). -/
theorem rawPostAppendMetaProg_framedTriple {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcap : bp.bktCount b < L.maxSlabs * L.K)
    (hn_max : bp.nSide + 1 < L.maxBlks * L.K) (hn_fit : Fits w (bp.nSide + 1)) :
    Memory.FramedTriple w s₀ (rawPostAppendMetaProg (L, b)) 60 L.footprint fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
      BlockPoolRep L (bp.rawPostAppend b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hcf := hbal.rawAppend_bounds (hrep.M_eq ▸ hb)
  have hrb_lt : bp.r b + 1 < 2 ^ L.ptrBits := by
    obtain ⟨_, _, h6K, _⟩ := ptr_bounds hval
    exact hcf.1.trans_le (hrep.K_eq ▸ h6K)
  have c12 := rawAppend_write3_abs hval hwf hfr hb
    (Nat.mod_lt (bp.head b + bp.r b) (Nat.mul_pos (by decide) hval.K_pos))
    (hrep.M_eq ▸ hrep.K_eq ▸ hcf.2) hn_fit hrb_lt
  unfold rawPostAppendMetaProg rawPostAppendReadProg
  simp only [bind_assoc, pure_bind]
  refine (rawPostAppend_reads_ft hval hfr hrep hbal.core hb
    (k := fun nSide tbTop r_b hd_b => do
      bindTailSlotProg (L, (b, ((hd_b + r_b) % (6 * L.K), tbTop * L.K + nSide % L.K)))
      Memory.write (L.hdrBase + 0) (nSide + 1)
      wrBktMetaProg (L, (L.bktStride * b + 1, r_b + 1))
      if nSide % L.K + 1 < L.K then pure () else rawPostAppendRollProg (L, nSide / L.K))
    (c := 47) (S := L.footprint) (Q := _) ?_).mono (c' := 60) (by decide) fun _ _ h => h
  rw [show bp.nSide % L.K = bp.rem from hrep.K_eq ▸ rfl,
    show bp.nSide / L.K = bp.bFull from hrep.K_eq ▸ rfl,
    ← bind_assoc, ← bind_assoc, bind_assoc (bindTailSlotProg _)]
  refine Memory.FramedTriple.call (c₂ := 30) c12 Set.Subset.rfl fun _ s₁ ⟨_, f₁, hw₁, g₁⟩ _ => ?_
  by_cases hmid : bp.rem + 1 < L.K
  · rw [ite_eq_left hmid]
    have ⟨hrep', hbmo⟩ := rawPostAppend_rep_of_abs hval hwf hw₁ hrep hbal hb hcap hn_max
      (by
        rw [rawPostAppendUpd, ite_eq_left hmid]
        exact g₁)
    exact (Memory.FramedTriple.pure ⟨hw₁, f₁, hrep', hbmo⟩).mono (Nat.zero_le _) fun _ _ h => h
  · rw [ite_eq_right hmid]
    have hbf1 := bFull_succ_lt_of_not_mid hbal.core hrep.K_eq hmid hn_max
    exact (rawPostAppend_roll_abs hval hwf hw₁ (f₁ ▸ hfr) hrep hbal.core hb hbf1 g₁).mono le_rfl
      fun _ t ⟨_, f₂, hwt, g₂⟩ =>
        let ⟨hrep', hbmo⟩ := rawPostAppend_rep_of_abs hval hwf hwt hrep hbal hb hcap hn_max
          (by
            rw [rawPostAppendUpd, ite_eq_right hmid]
            exact g₂.trans (congrArg (rawAppendRollUpd L · bp _) g₁))
        ⟨hwt, f₂.trans f₁, hrep', hbmo⟩

private def RawPostAppendRollPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, bf), s =>
    let s2 := (Memory.spec 0).clientState s (unresPushProg (L, bf))
    L.Valid w ∧ L.inFrontier s.frontier ∧ s.mem (L.hdrBase + 1) < L.maxBlks ∧
      bf < L.maxBlks ∧ bf + 1 < L.maxBlks ∧ L.inFrontier s2.frontier ∧
      s2.mem (L.hdrBase + 3) ≤ 8 * L.M ∧
      (0 < s2.mem (L.hdrBase + 3) →
        L.rdFreeTbStack s2.mem (s2.mem (L.hdrBase + 3) - 1) < 8 * L.M) ∧
      (s2.mem (L.hdrBase + 3) = 0 → s2.mem (L.hdrBase + 2) < 8 * L.M)

private theorem rawPostAppend_realize_roll_aux {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s : Memory.State} (hval : L.Valid w) (hmem : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hrep : BlockPoolRep L bp s.mem) (hv : bp.CoreValid)
    (hb : b < L.M) (hn_max : bp.nSide + 1 < L.maxBlks * L.K) (hn_fit : Fits w (bp.nSide + 1))
    (hrk : (bp.head b + bp.r b) % (6 * L.K) < 6 * L.K)
    (ht : bp.blkMeta2 bp.bFull * L.K + bp.rem < 8 * L.M * L.K)
    (hr_lt : bp.r b + 1 < 2 ^ L.ptrBits) (hnfull : ¬ bp.nSide % L.K + 1 < L.K) :
    RawPostAppendRollPre w (L, bp.nSide / L.K)
      ((Memory.spec 0).clientState
        ((Memory.spec 0).clientState
          ((Memory.spec 0).clientState s
            (bindTailSlotProg (L, (b, ((bp.head b + bp.r b) % (6 * L.K),
              bp.blkMeta2 bp.bFull * L.K + bp.nSide % L.K)))))
          (Memory.write (L.hdrBase + 0) (bp.nSide + 1)))
        (wrBktMetaProg (L, (L.bktStride * b + 1, bp.r b + 1)))) := by
  have hBf_lt := hv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have cr := framedTriple_iff_realization.mp
    (rawAppend_write3_abs hval hmem hfr hb hrk ht hn_fit hr_lt)
  rw [StateTransitionSpec.clientState_bind, StateTransitionSpec.clientState_bind] at cr
  obtain ⟨_, f₁, hw₁, g₁⟩ := cr.2.2.2
  have hfr₁ : L.inFrontier _ := f₁.symm ▸ hfr
  have hu_lt : bp.unresLen < L.maxBlks := hv.unresLen_le_bFull.trans_lt hBf_lt
  have h1_eq := rawPostAppend_s1_hdr1 hval hmem hw₁ hrep hv g₁
  obtain ⟨_, f₂, hw₂, g₂⟩ := (framedTriple_iff_realization.mp
    (unresPushProg_framedTriple_abs hval hw₁ hfr₁ hBf_lt (h1_eq ▸ hu_lt))).2.2.2
  have hbf : bp.nSide / L.K = bp.bFull := by rw [← hrep.K_eq, BlockPoolState.bFull]
  have hbf1 := bFull_succ_lt_of_not_mid hv hrep.K_eq
    (by simpa only [BlockPoolState.rem, hrep.K_eq] using hnfull) hn_max
  obtain ⟨_, h3_eq, _, hpop, hnew⟩ := rawPostAppend_s2_facts hval hmem hw₂ hrep hv hb g₁ g₂
  have hrem : bp.nSide % L.K = bp.rem := by rw [BlockPoolState.rem, hrep.K_eq]
  dsimp only [RawPostAppendRollPre]
  rw [hrem, hbf]
  exact ⟨hval, hfr₁, h1_eq ▸ hu_lt, hBf_lt, hbf1, f₂.symm ▸ hfr₁,
    h3_eq ▸ hrep.M_eq ▸ hv.freeTbTop_le_max, hpop, hnew⟩

private structure RawPostAppendPre (L : BlockPoolLayout) (bp : BlockPoolState) (s : Memory.State)
    (b : ℕ) : Prop where
  bm2 : readPacked L.blkBase L.ptrBits L.w s.mem (4 * bp.bFull + 2) = bp.blkMeta2 bp.bFull
  rb : readPacked L.bktMetaBase L.ptrBits L.w s.mem (L.bktStride * b + 1) = bp.r b
  hdb : readPacked L.bktMetaBase L.ptrBits L.w s.mem (L.bktStride * b + 2) = bp.head b
  nSide : s.mem L.hdrBase = bp.nSide
  rb_fit : bp.r b + 1 < 2 ^ L.ptrBits
  bf2 : 4 * bp.bFull + 2 < 4 * L.maxBlks
  t_lt : bp.blkMeta2 bp.bFull * L.K + bp.rem < 8 * L.M * L.K
  rk_lt : (bp.head b + bp.r b) % (6 * L.K) < 6 * L.K

private theorem rawPostAppend_realize_pre {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hval : L.Valid w)
    (hrep : BlockPoolRep L bp s.mem) (hbal : bp.Balanced) (hb : b < L.M) :
    RawPostAppendPre L bp s b := by
  have hK := hrep.K_eq
  have hBf_lt := hbal.core.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  have hcf := hbal.rawAppend_bounds (hrep.M_eq ▸ hb)
  rw [hK] at hcf
  have h_bf2 : readPacked L.blkBase L.ptrBits L.w s.mem (4 * bp.bFull + 2) = bp.blkMeta2 bp.bFull :=
    hrep.blkMeta2 bp.bFull le_rfl
  obtain ⟨_, _, h6K, _⟩ := ptr_bounds hval
  exact ⟨h_bf2, hrep.bkt_r b hb, hrep.bkt_head b hb, hrep.hdr_nSide,
    hcf.1.trans_le h6K, by omega, hrep.M_eq ▸ hcf.2,
    Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)⟩

private theorem clientState_rawPostAppendRead (L : BlockPoolLayout) (b : ℕ) (s : Memory.State) :
    (Memory.spec 0).clientState s (rawPostAppendReadProg (L, b)) = s :=
  rfl

private theorem clientResult_rawPostAppendRead {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hval : L.Valid w)
    (hrep : BlockPoolRep L bp s.mem) (hbal : bp.Balanced) (hb : b < L.M) :
    (Memory.spec 0).clientResult s (rawPostAppendReadProg (L, b)) =
      (bp.nSide, (bp.blkMeta2 bp.bFull, (bp.r b, bp.head b))) := by
  have hp := rawPostAppend_realize_pre hval hrep hbal hb
  unfold rawPostAppendReadProg
  dsimp only
  have h_rd0 : (Memory.spec 0).clientResult s (Memory.read (L.hdrBase + 0)) = s.mem L.hdrBase := rfl
  rw [StateTransitionSpec.clientResult_bind, clientState_read, h_rd0]
  have hbf : s.mem L.hdrBase / L.K = bp.bFull := by
    rw [hp.nSide, ← hrep.K_eq, BlockPoolState.bFull]
  rw [StateTransitionSpec.clientResult_bind, clientState_rdBlkArrProg,
    clientResult_rdBlkArrProg, hbf, hp.bm2]
  rw [StateTransitionSpec.clientResult_bind, clientState_rdBktMetaProg,
    clientResult_rdBktMetaProg]
  rw [StateTransitionSpec.clientResult_bind, clientState_rdBktMetaProg,
    clientResult_rdBktMetaProg]
  unfold BlockPoolLayout.rdBktMeta
  rw [hp.rb, hp.hdb, hp.nSide]
  rfl

private theorem realizesBounded_rawPostAppendRead :
    RealizesBounded .exact rawPostAppendReadProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ))))
      RawPostAppendMetaPre (fun _ _ => 0) := by
  have hbk_r := realizesBounded_rdBlkArr
  have hbm_r := realizesBounded_rdBktMeta
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hbal, hb, hn_max, hn_fit⟩ := h
    have hp := rawPostAppend_realize_pre hval hrep hbal hb
    have := hval.bounds_for_omega
    have hK := hrep.K_eq
    have hbf_eq : bp.nSide / L.K = bp.bFull := by rw [← hK, BlockPoolState.bFull]
    simp only [hp.nSide, hbf_eq] at *
  all_goals first
    | exact hval | exact hp.bf2
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 2) (by omega)
    | (have := hval.hwEq ▸ hrep.nSide_fits
       have := hp.bf2
       first | fits | omega)

private theorem realizesBounded_rawPostAppendRoll :
    RealizesBounded .exact rawPostAppendRollProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      RawPostAppendRollPre (fun _ _ => 0) := by
  have hup := realizesBounded_unresPush
  have hat := realizesBounded_allocTbFor
  have hbk_w := realizesBounded_wrBlkArr
  realize
  all_goals
    rcases d with ⟨L, bf⟩
    dsimp only at *
    obtain ⟨hval, hfr, hu, hbf, hbf1, hfr2, h3_le, h3_pos, h3_zero⟩ := h
    have := hval.bounds_for_omega
  all_goals first
    | exact hval | exact hfr | exact hu | exact hbf | exact hbf1
    | exact h3_le | exact h3_pos | exact h3_zero
    | exact (Nat.two_pow_pos _ : Fits w 0)
    | fits | omega

/-- Parameter-free `RealizesBounded .exact` certificate for `rawPostAppendMetaProg`. -/
theorem realizesBounded_rawPostAppendMeta :
    RealizesBounded .exact rawPostAppendMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      RawPostAppendMetaPre (fun _ _ => 0) := by
  have hrd := realizesBounded_rawPostAppendRead
  have hbd := realizesBounded_bindTailSlot
  have hrl := realizesBounded_rawPostAppendRoll
  have hbm_w := realizesBounded_wrBktMeta
  realize
  all_goals try exact h
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hbal, hb, hn_max, hn_fit⟩ := h
    first
      | exact hval | exact hb
      | exact hval.K_pos.ne' | exact (Nat.mul_ne_zero (by decide) hval.K_pos.ne')
      | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)
      | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 1) (by omega)
      | (have hp := rawPostAppend_realize_pre hval hrep hbal hb
         have hb_bd := BlockPoolLayout.inFrontier_bounds hfr
         have := hval.bounds_for_omega
         have hK := hrep.K_eq
         have h_t_lt : bp.blkMeta2 bp.bFull * L.K + bp.nSide % L.K < 8 * L.M * L.K := by
           simpa only [BlockPoolState.rem, hK] using hp.t_lt
         try rw [clientState_rawPostAppendRead L b s] at *
         try simp only [clientResult_rawPostAppendRead hval hrep hbal hb] at *
         first
           | exact hp.rk_lt | exact h_t_lt
           | (have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hval.hptrBits
              have := hp.rb_fit
              have := hval.hwEq ▸ hrep.nSide_fits
              have := h_t_lt
              have := hK
              have : 8 * L.M * L.K ≤ 16 * L.M * L.K := Nat.mul_le_mul_right L.K (by omega)
              have : 12 * L.K ≤ 16 * L.M * L.K := Nat.mul_le_mul_right L.K (by omega)
              have := hK.symm ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
              have := hK.symm ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.2.1
              have := hval.hfitRegs.1
              unfold Fits at *
              omega)
           | (by_cases hnfull : bp.nSide % L.K + 1 < L.K
              · contradiction
              · exact rawPostAppend_realize_roll_aux hval hmem hfr hrep hbal.core hb hn_max
                  hn_fit hp.rk_lt hp.t_lt hp.rb_fit hnfull))

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
