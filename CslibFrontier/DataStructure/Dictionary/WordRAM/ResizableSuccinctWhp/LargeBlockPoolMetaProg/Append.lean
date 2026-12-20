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
open Cslib.DataStructure.Memory (FramedTriple)
open Function (update_apply update_self update_of_ne)
open BlockPoolLayout (bktMeta_idx_lt bktMeta_idx_fit bktMeta_idx_inj bktMeta_slot_ne_other
  tailRing_idx_lt tailRing_slot_inj tailRing_slot_ne_tb tb_idx_lt tailOwner_idx_lt
  inFrontier_bounds BktMetaOtherFrame)
open BlockPoolState (hdrVal bktMetaVal bindTailSlot unresPush allocTbFor rawPostAppend
  actCur_of_eq bFull)
open scoped BlockPoolCell

private theorem tailRing_slot_ne_add {L : BlockPoolLayout} {bp : BlockPoolState}
    (hv : bp.CoreValid) (hM : L.M = bp.M) (hK : L.K = bp.K) {b : ℕ} (hb : b < L.M)
    {k l : ℕ} (hk : k ≤ bp.r b) (hl : l ≤ bp.r b) (hne : k ≠ l) :
    (bp.head b + k) % (6 * L.K) ≠ (bp.head b + l) % (6 * L.K) :=
  have hrb : bp.r b < 6 * L.K := hK ▸ (hv.bkt_bounds b (hM.symm ▸ hb)).2.1
  fun heq => hne ((circOffset_add_mod (hk.trans_lt hrb)).symm.trans
    (heq ▸ circOffset_add_mod (hl.trans_lt hrb)))

private theorem bFull_succ_lt_of_not_mid {L : BlockPoolLayout} {bp : BlockPoolState}
    (hv : bp.CoreValid) (hK : bp.K = L.K) (hnfull : ¬ bp.rem + 1 < L.K)
    (hn_max : bp.nSide + 1 < L.maxBlks * L.K) : bp.bFull + 1 < L.maxBlks :=
  Nat.lt_of_mul_lt_mul_right (a := bp.K) (by rwa [← hv.nSide_succ_of_last_slot (hK ▸ hnfull), hK])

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
  have hto := tailOwner_idx_lt ht
  exact ft_abs_wr (ft_wrTailRing_abs hval hwf hfr (tailRing_idx_lt hb hrk)
      (ht.trans_le hpb.2.2.2.2.1)) rfl Set.subset_union_left Set.subset_union_right
    fun _ f₁ hw₁ g₁ =>
    ft_abs_wr (ft_wrTailOwner_abs hval hw₁ (f₁ ▸ hfr) hto.1 (hb.trans_le hpb.2.1)) g₁ .rfl .rfl
      fun _ f₂ hw₂ g₂ =>
      ft_wr_on (ft_wrTailOwner_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr) hto.2 (hrk.trans_le hpb.2.2.1)) g₂

/-- `RealizesBounded .exact` (`work = 0`) certificate for `bindTailSlotProg`. -/
theorem realizesBounded_bindTailSlot :
    RealizesBounded .exact bindTailSlotProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := Unit))
      (fun w (L, (b, (rk, tIdx))) _ =>
        L.Valid w ∧ b < L.M ∧ rk < 6 * L.K ∧ tIdx < 8 * L.M * L.K)
      (fun _ _ => 0) := by
  realize [realizesBounded_wrTailRingIdx, realizesBounded_wrTailOwner] cases ⟨L, ⟨b, ⟨rk, tIdx⟩⟩⟩
  all_goals
    obtain ⟨hval, hb, hrk, ht⟩ := h
    have := hval.bounds_for_omega
    have := hval.fits_tailRingCap
    have := tailRing_idx_lt hb hrk
    have := tailOwner_idx_lt ht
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
  have hb_hdr := (inFrontier_bounds hfr).1
  have hpb := (ptr_bounds hval).2.2.2.2.2.2.1
  refine FramedTriple.read_bind (by omega)
    (ft_abs_wr (ft_wrBlk_abs hval hwf hfr (by omega) (Nat.two_pow_pos _)) rfl
      Set.subset_union_right .rfl fun _ f₁ hw₁ g₁ =>
    ft_abs_wr (ft_wrBlk_abs hval hw₁ (f₁ ▸ hfr) (by omega) (hu.trans_le hpb)) g₁
      Set.subset_union_right .rfl fun _ f₂ hw₂ g₂ =>
    ft_abs_wr (ft_wrBlk_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr) (by omega) (hP.trans_le hpb)) g₂
      Set.subset_union_right Set.subset_union_left fun _ f₃ hw₃ g₃ =>
    ft_wr_on (ft_wrHdr_abs hval hw₃ (f₃ ▸ f₂ ▸ f₁ ▸ hfr) (j := 1) (by decide)
      ((by omega : _ ≤ L.maxBlks).trans_lt hval.fits_maxBlks)) g₃)

/-- Bounded realization for `unresPushProg`. -/
theorem realizesBounded_unresPush :
    RealizesBounded .exact unresPushProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, P) s => L.Valid w ∧ L.inFrontier s.frontier ∧ P < L.maxBlks ∧
        s.mem (L.hdrBase + 1) < L.maxBlks) (fun _ _ => 0) := by
  realize [realizesBounded_wrBlkArr] cases ⟨L, P⟩
  all_goals
    obtain ⟨hval, hfr, hP, hu⟩ := h
    have := (inFrontier_bounds hfr).1
    have := hval.realize_bounds
    first | fits | omega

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
    (Set.subset_union_left.trans Set.subset_union_left) .rfl fun _ f₁ hw₁ g₁ =>
    ft_abs_wr (ft_wrBlk_abs hval hw₁ (f₁ ▸ hfr) (by omega) (htb.trans_le hpb.2.2.2.1)) g₁
      (Set.subset_union_right.trans Set.subset_union_left) Set.subset_union_right
      fun _ f₂ hw₂ g₂ =>
      ft_wr_on (ft_wrTailRing_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr) (tb_idx_lt htb).2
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
  have hb_hdr := (inFrontier_bounds hfr).1
  have := hval.realize_bounds
  unfold allocTbForProg
  framed_triple_step
  by_cases hpos : 0 < s₀.mem (L.hdrBase + 3)
  · rw [ite_eq_left hpos]
    refine FramedTriple.call_eq (c₂ := 9) (ft_rdTailRing hval hfr (tb_idx_lt (by omega)).1)
      (Set.empty_subset _) ?_
    simpa only [ite_eq_left hpos, BlockPoolLayout.rdFreeTbStack] using allocTb_tail_abs (j := 3)
      (v := s₀.mem (L.hdrBase + 3) - 1) hval hwf hfr hP (hpop hpos) (by decide) (by fits)
  · rw [ite_eq_right hpos]
    framed_triple_step
    simpa only [ite_eq_right hpos] using (allocTb_tail_abs (j := 2)
      (v := s₀.mem (L.hdrBase + 2) + 1) hval hwf hfr hP (hnew (by omega)) (by decide)
      (by fits)).mono (by decide) fun _ _ => id

/-- Parameter-free `RealizesBounded .exact` certificate for `allocTbForProg`. -/
theorem realizesBounded_allocTbFor :
    RealizesBounded .exact allocTbForProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, P) s => L.Valid w ∧ L.inFrontier s.frontier ∧ P < L.maxBlks ∧
        s.mem (L.hdrBase + 3) ≤ 8 * L.M ∧
        (0 < s.mem (L.hdrBase + 3) → L.rdFreeTbStack s.mem (s.mem (L.hdrBase + 3) - 1) < 8 * L.M) ∧
        (s.mem (L.hdrBase + 3) = 0 → s.mem (L.hdrBase + 2) < 8 * L.M)) (fun _ _ => 0) := by
  realize [realizesBounded_rdTailRingIdx, realizesBounded_wrBlkArr,
    realizesBounded_wrTailRingIdx] cases ⟨L, P⟩
  all_goals
    obtain ⟨hval, hfr, hP, hft, hpop, hnew⟩ := h
    have := (inFrontier_bounds hfr).1
    have := hval.realize_bounds
    have := (tb_idx_lt (by omega : s.mem (L.hdrBase + 3) - 1 < 8 * L.M)).1
    try simp only [clientResult_rdTailRingIdxProg] at *
    dsimp only [BlockPoolLayout.rdFreeTbStack] at *
    try have := (tb_idx_lt (hpop ‹_›)).2
    try have := (tb_idx_lt (hnew (by omega))).2
    first | fits | omega

@[local simp] private abbrev rawAppendWrite3Upd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (b rk_new t_new n_new r_new : ℕ) : BlockPoolCell → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update g₀
    (.tailRing (b * (6 * L.K) + rk_new)) t_new) (.tailOwner (2 * t_new)) b)
    (.tailOwner (2 * t_new + 1)) rk_new) (.hdr 0) n_new) (.bktMeta (L.bktStride * b + 1)) r_new

@[local simp] private abbrev rawAppendRollUpd (L : BlockPoolLayout) (g₁ : BlockPoolCell → ℕ)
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
    (Set.union_subset L.reg_sub_fp.2.2.2.1 L.reg_sub_fp.2.2.2.2.2) .rfl fun _ f₁ hw₁ g₁ =>
    ft_abs_wr (ft_wrHdr_abs hval hw₁ (f₁ ▸ hfr) (j := 0) (by decide) hn_fit) g₁
      L.reg_sub_fp.1 L.reg_sub_fp.2.1 fun _ f₂ hw₂ g₂ =>
      ft_wr_on (ft_wrBktMeta_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr)
        (bktMeta_idx_lt hval hb (j := 1) (by decide)) hr_lt) g₂

@[local simp] private abbrev rawPostAppendUpd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (bp : BlockPoolState) (b : ℕ) : BlockPoolCell → ℕ :=
  let g₁ := rawAppendWrite3Upd L g₀ b ((bp.head b + bp.r b) % (6 * L.K))
    (bp.blkMeta2 bp.bFull * L.K + bp.rem) (bp.nSide + 1) (bp.r b + 1)
  if bp.rem + 1 < L.K then g₁
  else rawAppendRollUpd L g₁ bp
    (if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater)

private theorem rawPostAppend_rep_of_abs {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ t : Memory.State} (hval : L.Valid w)
    (hwf₀ : Memory.WellFormed w s₀) (hwt : Memory.WellFormed w t)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced) (hb : b < L.M)
    (hcap : bp.bktCount b < L.maxSlabs * L.K) (hn_max : bp.nSide + 1 < L.maxBlks * L.K)
    (habs : (L.packedLayout hval).abs t.mem =
      rawPostAppendUpd L ((L.packedLayout hval).abs s₀.mem) bp b) :
    BlockPoolRep L (bp.rawPostAppend b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hK := hrep.K_eq
  have a₀ := hrep.to_absRep hval hwf₀ hbal.core
  set bp' := bp.rawPostAppend b
  have h6 : 0 < 6 * L.K := Nat.mul_pos (by decide) hval.K_pos
  obtain ⟨hM', hK', hms', hns', hq', hr', hhd', hac', hab', hsl', htr'⟩ :
      bp'.M = bp.M ∧ bp'.K = bp.K ∧ bp'.maxSlabs = bp.maxSlabs ∧ bp'.nSide = bp.nSide + 1 ∧
      bp'.q = bp.q ∧ bp'.r = Function.update bp.r b (bp.r b + 1) ∧ bp'.head = bp.head ∧
      bp'.actCode = bp.actCode ∧ bp'.actBlk = bp.actBlk ∧ bp'.slabOf = bp.slabOf ∧
      bp'.tailRing = (bp.bindTailSlot b ((bp.head b + bp.r b) % (6 * bp.K))
        (bp.blkMeta2 bp.bFull * bp.K + bp.rem)).tailRing := by
    dsimp only [bp', rawPostAppend, allocTbFor, unresPush, bindTailSlot]
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hbf : bp'.bFull = if bp.rem + 1 < L.K then bp.bFull else bp.bFull + 1 := by
    rw [bFull, hns', hK']
    split_ifs with hmid
    · exact Nat.div_eq_of_lt_le (by grind [bp.nSide_eq]) (by grind [bp.nSide_eq])
    · exact (congrArg (· / bp.K) (hbal.core.nSide_succ_of_last_slot (hK ▸ hmid))).trans
        (Nat.mul_div_cancel _ hbal.core.K_pos)
  have hlive : ∀ u, bp'.LiveTail u → u ≠ bp.blkMeta2 bp.bFull * L.K + bp.rem → bp.LiveTail u :=
    fun u ⟨b', hb', k, hk1, hk2, htr⟩ hu => by
      have h1 := actCur_of_eq hK' (congrFun hac' b') ▸ hk1
      simp only [hM', hK', hr', hhd', htr', bindTailSlot] at hb' hk2 htr
      rcases eq_or_ne b' b with rfl | hbe
      · have hkne : k ≠ bp.r b' := fun hk => hu (by simpa [hk, hK] using htr.symm)
        have hne := hK ▸ tailRing_slot_ne_add hbal.core hrep.M_eq.symm hK.symm hb
          (by grind [update_apply]) le_rfl hkne
        exact ⟨b', hb', k, h1, by grind [update_apply], by simpa [hne] using htr⟩
      · exact ⟨b', hb', k, h1, by grind [update_apply], by simpa [hbe] using htr⟩
  refine ⟨BlockPoolRep.of_absRep hval hwt
      (hbal.rawPostAppend_spec (hrep.M_eq ▸ hb) (hrep.maxSlabs_eq ▸ hK ▸ hcap)).1.core
      (hM'.trans hrep.M_eq) (hK'.trans hK) (hms'.trans hrep.maxSlabs_eq)
      (hns' ▸ hn_max) (habs ▸ ?_),
    BktMetaOtherFrame.of_abs hval fun b' _ s hs5 hslt => by
      simp [habs, ite_apply, bktMeta_slot_ne_other (b' := b') (b := b) (j := 1) (by decide)
        hs5 hslt]⟩
  constructor
  case hdr =>
    intro j hj
    match j, hj, a₀.hdr j hj with
    | 0, _, h0 | 1, _, h0 | 2, _, h0 | 3, _, h0 | 4, _, h0 | 5, _, h0 | 6, _, h0 | 7, _, h0 =>
      dsimp only [bp', rawPostAppendUpd, rawAppendWrite3Upd, rawAppendRollUpd, rawPostAppend,
        allocTbFor, unresPush, bindTailSlot, hdrVal] at h0 ⊢
      rw [hK] at *
      split_ifs <;> simp [h0]
  case bktMeta =>
    intro b' hb' j hj h4
    have := fun h => bktMeta_idx_inj hval (b := b) (b' := b') (by decide : 1 < 5) hj h
    match j, hj, a₀.bktMeta b' hb' j hj (hac' ▸ h4) with
    | 0, _, h0 | 1, _, h0 | 2, _, h0 | 3, _, h0 | 4, _, h0 =>
      simp only [hq', hr', hhd', hac', hab', bktMetaVal, rawPostAppendUpd, rawAppendRollUpd,
        rawAppendWrite3Upd, ite_apply, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        ite_self, update_apply] at h0 ⊢
      grind
  case bkt_slabOf =>
    exact fun b' hb' vp hvp => by simpa [ite_apply, hsl'] using a₀.bkt_slabOf b' hb' vp (hq' ▸ hvp)
  case bkt_tailRing =>
    intro b' hb' k hk1 hk2
    have hmod := Nat.mod_lt (bp.head b' + k) h6
    have hntb {tb} := tailRing_slot_ne_tb (i := 2 * tb + 1) hb' hmod
    have (hbe : b' ≠ b) := tailRing_slot_inj (b₁ := b') (b₂ := b)
      hmod (Nat.mod_lt (bp.head b + bp.r b) h6) (Or.inl hbe)
    have (hke : k ≠ bp.r b) (hle : k ≤ bp.r b) :=
      tailRing_slot_ne_add hbal.core hrep.M_eq.symm hK.symm hb hle le_rfl hke
    have := a₀.bkt_tailRing b' hb' k (actCur_of_eq hK' (congrFun hac' b') ▸ hk1)
    simp only [hr', hhd', htr', rawPostAppendUpd, rawAppendWrite3Upd, rawAppendRollUpd,
      bindTailSlot, ite_apply, update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true] at hk2 ⊢
    rw [hK] at *
    split_ifs <;> simp only [update_apply] at hk2 ⊢ <;>
      grind [hntb (tb := bp.freeTbStack (bp.freeTbTop - 1)), hntb (tb := bp.tbHighWater)]
  all_goals
    intro x hx
    have htr_ne := fun i => tailRing_slot_ne_tb (i := i) hb (Nat.mod_lt (bp.head b + bp.r b) h6)
    try (intro ht
         have := htr_ne (2 * bp.blkMeta2 x + 1)
         have := a₀.tbPhysBlk x
         have := hbal.core.allocTbFor_tb_ne (P := x)
         revert ht)
    try (have (h : x ≠ bp.blkMeta2 bp.bFull * L.K + bp.rem) := a₀.tailOwnerBkt x (hlive x hx h)
         have (h : x ≠ bp.blkMeta2 bp.bFull * L.K + bp.rem) := a₀.tailOwnerRing x (hlive x hx h))
    try rw [hbf] at hx
    dsimp only [bp', rawPostAppendUpd, rawAppendWrite3Upd, rawAppendRollUpd, rawPostAppend,
      allocTbFor, unresPush, bindTailSlot] at hx ⊢
    rw [hK] at *
    split_ifs at hx ⊢ <;> simp only [update_apply] <;>
      grind [a₀.blkTag x, a₀.blkMeta1 x, a₀.blkMeta2 x, a₀.unresStack x, a₀.freeTbStack x,
        hbal.core.blkTag_top, htr_ne (2 * x)]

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
    simpa [g₁, rawAppendWrite3Upd, BlockPoolState.hdrVal] using
      (hrep.to_absRep hval hwf₀ hv).hdr 1 (by decide))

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
    L.hdr_eq_of_abs hval hw₂ (by decide) (by simpa [g₂, g₁, hdrVal] using a₀.hdr 2 (by decide))
  have h3 : s₂.mem (L.hdrBase + 3) = bp.freeTbTop :=
    L.hdr_eq_of_abs hval hw₂ (by decide) (by simpa [g₂, g₁, hdrVal] using a₀.hdr 3 (by decide))
  have hftb : ∀ i < bp.freeTbTop, L.rdFreeTbStack s₂.mem i = bp.freeTbStack i := fun i hi =>
    (L.abs_tailRing hval (tb_idx_lt (hrep.M_eq ▸ hi.trans_le hv.freeTbTop_le_max)).1).symm.trans (by
      simpa [g₂, g₁, tailRing_slot_ne_tb (i := 2 * i) hb
        (Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos))] using a₀.freeTbStack i hi)
  exact ⟨h2, h3, hftb,
    fun hp => h3 ▸ hftb (bp.freeTbTop - 1) (by omega) ▸ hrep.M_eq ▸ hv.freeTbStack_top_lt (h3 ▸ hp),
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
  have hsub1 : L.hdrReg ∪ L.blkReg ⊆ L.footprint :=
    Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1
  refine ft_abs_seq (c₂ := 16) (unresPushProg_framedTriple_abs hval hw1 hfr1 (P := bp.bFull)
      (by omega) (hu1 ▸ hv.unresLen_le_bFull.trans_lt (by omega))) hsub1 .rfl fun s₂ f₂ hw₂ g₂ => ?_
  obtain ⟨h2, h3, hftb2, hpop, hnew⟩ := rawPostAppend_s2_facts hval hwf₀ hw₂ hrep hv hb g₁ g₂
  have htb_eq : (if 0 < s₂.mem (L.hdrBase + 3) then
      L.rdFreeTbStack s₂.mem (s₂.mem (L.hdrBase + 3) - 1) else s₂.mem (L.hdrBase + 2)) =
      if 0 < bp.freeTbTop then bp.freeTbStack (bp.freeTbTop - 1) else bp.tbHighWater := by
    rw [h3, h2]
    split_ifs <;> first | exact hftb2 _ (by omega) | rfl
  refine ft_abs_seq (allocTbForProg_framedTriple_abs hval hw₂ (f₂ ▸ hfr1) hbf1
      (h3 ▸ hrep.M_eq ▸ hv.freeTbTop_le_max) hpop hnew)
    (Set.union_subset hsub1 L.reg_sub_fp.2.2.2.1) L.reg_sub_fp.2.2.2.2.1 fun _ f₃ hw₃ g₃ =>
    (ft_wr_on (ft_wrBlk_abs hval hw₃ (f₃ ▸ f₂ ▸ hfr1) (by omega) (Nat.two_pow_pos _)) g₃).mono
      le_rfl fun _ _ ⟨hr, ft, hwt, habs⟩ => ⟨hr, ft, hwt, by rwa [htb_eq, g₂, hu1, h3, h2] at habs⟩

/-- `FramedTriple` specification for `rawPostAppendMetaProg` (`cost ≤ 60`). -/
theorem rawPostAppendMetaProg_framedTriple {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hwf : Memory.WellFormed w s₀) (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcap : bp.bktCount b < L.maxSlabs * L.K)
    (hn_max : bp.nSide + 1 < L.maxBlks * L.K) (hn_fit : Fits w (bp.nSide + 1)) :
    Memory.FramedTriple w s₀ (rawPostAppendMetaProg (L, b)) 60 L.footprint fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
      BlockPoolRep L (bp.rawPostAppend b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hb_hdr := (inFrontier_bounds hfr).1
  have hK := hrep.K_eq
  have hBf_lt := hbal.core.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  have hcf := hbal.rawAppend_bounds (hrep.M_eq ▸ hb)
  unfold rawPostAppendMetaProg rawPostAppendReadProg
  simp only [bind_assoc, pure_bind]
  refine (FramedTriple.read_bind (c := 53) (by omega) ?_).mono (by decide) fun _ _ => id
  rw [hrep.hdr_nSide, show bp.nSide / L.K = bp.bFull from hK ▸ rfl,
    show bp.nSide % L.K = bp.rem from hK ▸ rfl]
  refine FramedTriple.call_eq (c₂ := 51)
      ((show readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * bp.bFull + 2) = _ from
        hrep.blkMeta2 bp.bFull le_rfl) ▸ ft_rdBlk hval hfr (by omega)) (Set.empty_subset _)
    (FramedTriple.call_eq (c₂ := 49) (hrep.bkt_r b hb ▸
        ft_rdBktMeta hval hfr (bktMeta_idx_lt hval hb (by decide))) (Set.empty_subset _)
      (FramedTriple.call_eq (c₂ := 47) (hrep.bkt_head b hb ▸
          ft_rdBktMeta hval hfr (bktMeta_idx_lt hval hb (by decide))) (Set.empty_subset _) ?_))
  rw [← bind_assoc, ← bind_assoc, bind_assoc (bindTailSlotProg _)]
  refine FramedTriple.call (c₂ := 30) (rawAppend_write3_abs hval hwf hfr hb
      (Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)) (hrep.M_eq ▸ hK ▸ hcf.2) hn_fit
      (hcf.1.trans_le (hK ▸ (ptr_bounds hval).2.2.1))) .rfl
    fun _ s₁ ⟨_, f₁, hw₁, g₁⟩ _ =>
      (show FramedTriple w s₁ _ 30 L.footprint
          (AbsPost L hval s₀ (rawPostAppendUpd L ((L.packedLayout hval).abs s₀.mem) bp b)) from
        FramedTriple.ite
          (fun hmid => (FramedTriple.pure ⟨rfl, f₁, hw₁, by
              simpa only [rawPostAppendUpd, ite_eq_left hmid] using g₁⟩).mono
            (Nat.zero_le _) fun _ _ => id)
          fun hmid => (rawPostAppend_roll_abs hval hwf hw₁ (f₁ ▸ hfr) hrep hbal.core hb
              (bFull_succ_lt_of_not_mid hbal.core hK hmid hn_max) g₁).mono le_rfl
            fun _ t ⟨_, f₂, hwt, g₂⟩ => ⟨rfl, f₂.trans f₁, hwt, by
              simpa only [rawPostAppendUpd, ite_eq_right hmid] using
                g₂.trans (congrArg (rawAppendRollUpd L · bp _) g₁)⟩).mono le_rfl
        fun _ t ⟨_, ft, hwt, habs⟩ =>
          ⟨hwt, ft, rawPostAppend_rep_of_abs hval hwf hwt hrep hbal hb hcap hn_max habs⟩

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
  have hu_lt := hv.unresLen_le_bFull.trans_lt hBf_lt
  have h1_eq := rawPostAppend_s1_hdr1 hval hmem hw₁ hrep hv g₁
  obtain ⟨_, f₂, hw₂, g₂⟩ := (framedTriple_iff_realization.mp
    (unresPushProg_framedTriple_abs hval hw₁ (f₁.symm ▸ hfr) hBf_lt (h1_eq ▸ hu_lt))).2.2.2
  obtain ⟨_, h3_eq, _, hpop, hnew⟩ := rawPostAppend_s2_facts hval hmem hw₂ hrep hv hb g₁ g₂
  rw [show bp.nSide % L.K = bp.rem from hrep.K_eq ▸ rfl,
    show bp.nSide / L.K = bp.bFull from hrep.K_eq ▸ rfl]
  exact ⟨hval, f₁.symm ▸ hfr, h1_eq ▸ hu_lt, hBf_lt,
    bFull_succ_lt_of_not_mid hv hrep.K_eq (hrep.K_eq ▸ hnfull) hn_max,
    f₂.symm ▸ f₁.symm ▸ hfr, h3_eq ▸ hrep.M_eq ▸ hv.freeTbTop_le_max, hpop, hnew⟩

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
  have hBf_lt := hbal.core.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hcf := hrep.K_eq ▸ hbal.rawAppend_bounds (hrep.M_eq ▸ hb)
  exact ⟨hrep.blkMeta2 bp.bFull le_rfl, hrep.bkt_r b hb, hrep.bkt_head b hb, hrep.hdr_nSide,
    hcf.1.trans_le (ptr_bounds hval).2.2.1, by omega, hrep.M_eq ▸ hcf.2,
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
  simp only [rawPostAppendReadProg, client_simps, Nat.add_zero, hp.nSide,
    show bp.nSide / L.K = bp.bFull from hrep.K_eq ▸ rfl, hp.bm2, BlockPoolLayout.rdBktMeta,
    hp.rb, hp.hdb]

private theorem realizesBounded_rawPostAppendRead :
    RealizesBounded .exact rawPostAppendReadProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × ℕ))))
      RawPostAppendMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_rdBlkArr, realizesBounded_rdBktMeta] cases ⟨L, b⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hbal, hb, hn_max, hn_fit⟩ := h
    have hp := rawPostAppend_realize_pre hval hrep hbal hb
    have hbf_eq : bp.nSide / L.K = bp.bFull := hrep.K_eq ▸ rfl
    have := hval.bounds_for_omega
    have := hval.hwEq ▸ hrep.nSide_fits
    have := hp.bf2
    simp only [hp.nSide, hbf_eq] at *
    first
    | exact hval | exact bktMeta_idx_lt hval hb (by omega)
    | exact bktMeta_idx_fit hval hb (by omega) | fits | omega

private theorem realizesBounded_rawPostAppendRoll :
    RealizesBounded .exact rawPostAppendRollProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      RawPostAppendRollPre (fun _ _ => 0) := by
  realize [realizesBounded_unresPush, realizesBounded_allocTbFor,
    realizesBounded_wrBlkArr] cases ⟨L, bf⟩
  all_goals
    obtain ⟨hval, hfr, hu, hbf, hbf1, hfr2, h3_le, h3_pos, h3_zero⟩ := h
    have := hval.bounds_for_omega
    first | exact (Nat.two_pow_pos _ : Fits w 0) | fits | omega

/-- Parameter-free `RealizesBounded .exact` certificate for `rawPostAppendMetaProg`. -/
theorem realizesBounded_rawPostAppendMeta :
    RealizesBounded .exact rawPostAppendMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      RawPostAppendMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_rawPostAppendRead, realizesBounded_bindTailSlot,
    realizesBounded_rawPostAppendRoll, realizesBounded_wrBktMeta] cases ⟨L, b⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hbal, hb, hn_max, hn_fit⟩ := h
    have hp := rawPostAppend_realize_pre hval hrep hbal hb
    have hK := hrep.K_eq
    have h_t_lt : bp.blkMeta2 bp.bFull * L.K + bp.nSide % L.K < 8 * L.M * L.K := hK ▸ hp.t_lt
    have := inFrontier_bounds hfr
    have := hval.realize_bounds
    have := hp.rb_fit
    have := hval.hwEq ▸ hrep.nSide_fits
    have := hK.symm ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
    have := hK.symm ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.2.1
    try rw [clientState_rawPostAppendRead L b s] at *
    try simp only [clientResult_rawPostAppendRead hval hrep hbal hb] at *
    first
    | exact hval | exact hb | exact hval.K_pos.ne' | exact hp.rk_lt | exact h_t_lt
    | exact Nat.mul_ne_zero (by decide) hval.K_pos.ne'
    | exact bktMeta_idx_lt hval hb (by decide) | exact bktMeta_idx_fit hval hb (by decide)
    | exact rawPostAppend_realize_roll_aux hval hmem hfr hrep hbal.core hb hn_max hn_fit
        hp.rk_lt hp.t_lt hp.rb_fit ‹_›
    | fits

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
