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
import Mathlib.Tactic.IntervalCases

/-!
# Query and Initialization Metadata Programs for `BlockPoolState`

Implements the read-only query programs (`readNSideProg`, `readBktCountProg`, `toPhysProg`) and
the `BlockPoolState.empty` initializer `initMetaProg` over `BlockPoolLayout`, with both
`Memory.FramedTriple` and `RealizesBounded .exact` (`work = 0`, `¬ReadsWidth`) certificates.
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.WordRAM
open Cslib.WordRAM.Realization
open Cslib.DataStructure.Memory (FramedTriple)
open scoped BlockPoolCell

/-- Read `nSide` from `L.hdrBase`. -/
def readNSideProg (L : BlockPoolLayout) : Memory.Prog ℕ :=
  Memory.read L.hdrBase

/-- Read-only `FramedTriple` for `readNSideProg` requiring only `L.hdrBase < s₀.frontier`. -/
theorem readNSideProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hfr : L.hdrBase < s₀.frontier) :
    Memory.FramedTriple w s₀ (readNSideProg L) 1 ∅ fun r t => r = s₀.mem L.hdrBase ∧ t = s₀ := by
  unfold readNSideProg
  framed_triple

/-- Parameter-free `RealizesBounded .exact` certificate for `readNSideProg`. -/
theorem realizesBounded_readNSide :
    RealizesBounded .exact readNSideProg
      (WordEncoding.encode (α := BlockPoolLayout)) (WordEncoding.encode (α := ℕ))
      (fun _ _ _ => True) (fun _ _ => 0) := by
  realize

/-- Resolve top-swap indirection for physical block `P` at intra-block offset `off`. -/
@[expose] def effBlkProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (P, off)) => do
    let act ← Memory.read (L.hdrBase + 4)
    if act = 1 then
      let cur ← Memory.read (L.hdrBase + 7)
      if off < cur then
        let src ← Memory.read (L.hdrBase + 5)
        let dst ← Memory.read (L.hdrBase + 6)
        if P = src then pure dst else if P = dst then pure src else pure P
      else pure P
    else pure P

/-- Read-only `FramedTriple` for `effBlkProg` (`cost = 4`). -/
theorem effBlkProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (P off : ℕ) :
    Memory.FramedTriple w s₀ (effBlkProg (L, (P, off))) 4 ∅ fun r t =>
      r = bp.effBlk P off ∧ t = s₀ := by
  have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
  unfold effBlkProg BlockPoolState.effBlk
  framed_walk
  all_goals
    rw [Equiv.swap_apply_def]
    split_ifs
    all_goals simp_all [hrep.hdr_topSwapAct, hrep.hdr_topSwapSrc, hrep.hdr_topSwapDst,
      hrep.hdr_topSwapCur]

/-- Safety precondition for `effBlkProg` realization. -/
@[expose] def EffBlkPre (w : ℕ) : BlockPoolLayout × (ℕ × ℕ) → Memory.State → Prop
  | (L, (P, off)), s =>
    L.Valid w ∧ L.inFrontier s.frontier ∧ Fits w P ∧ Fits w off

/-- Parameter-free `RealizesBounded .exact` certificate for `effBlkProg`. -/
theorem realizesBounded_effBlk :
    RealizesBounded .exact effBlkProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      EffBlkPre (fun _ _ => 0) := by
  realize cases ⟨L, ⟨P, off⟩⟩
  all_goals
    obtain ⟨hval, hfr, hP, hoff⟩ := h
    have := hval.realize_bounds
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have := hval.fits_encode
    fits

/-- State preservation of `effBlkProg`. -/
@[client_simps] theorem clientState_effBlkProg (p : BlockPoolLayout × (ℕ × ℕ)) (s : Memory.State) :
    (Memory.spec 0).clientState s (effBlkProg p) = s := by
  rcases p with ⟨L, ⟨P, off⟩⟩
  unfold effBlkProg
  simp only [client_simps]
  split_ifs <;> simp only [client_simps]

/-- Result characterization of `effBlkProg` against `bp.effBlk`. -/
theorem clientResult_effBlkProg {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hrep : BlockPoolRep L bp s.mem) (P off : ℕ) :
    (Memory.spec 0).clientResult s (effBlkProg (L, (P, off))) = bp.effBlk P off := by
  unfold effBlkProg BlockPoolState.effBlk
  simp only [client_simps, hrep.hdr_topSwapAct]
  by_cases h1 : bp.topSwapAct = 1 <;> by_cases h2 : off < bp.topSwapCur <;>
    simp [h1, h2, client_simps, hrep.hdr_topSwapCur, hrep.hdr_topSwapSrc, hrep.hdr_topSwapDst,
      Equiv.swap_apply_def]

/-- Read `bp.bktCount b` in `4` memory operations. -/
def readBktCountProg : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (L, b) => do
    let q ← rdBktMetaProg (L, L.bktStride * b)
    let r ← rdBktMetaProg (L, L.bktStride * b + 1)
    pure (q * L.K + r)

/-- Read-only `FramedTriple` for `readBktCountProg`. -/
theorem readBktCountProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) {b : ℕ} (hb : b < L.M) :
    Memory.FramedTriple w s₀ (readBktCountProg (L, b)) 4 ∅ fun r t =>
      r = bp.bktCount b ∧ t = s₀ := by
  have hr0 := hrep.bkt_q₀ b hb ▸ ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_base_lt hval hb)
  have hr1 := hrep.bkt_r b hb ▸
    ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_idx_lt hval hb (by decide))
  unfold readBktCountProg BlockPoolState.bktCount
  framed_triple
  exact ⟨hrep.K_eq ▸ rfl, rfl⟩

/-- Safety precondition for `readBktCountProg` realization. -/
@[expose] def ReadBktCountPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s =>
    ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ b < L.M

/-- Parameter-free `RealizesBounded .exact` certificate for `readBktCountProg`. -/
theorem realizesBounded_readBktCount :
    RealizesBounded .exact readBktCountProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      ReadBktCountPre (fun _ _ => 0) := by
  realize [realizesBounded_rdBktMeta] cases ⟨L, b⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hb⟩ := h
    try simp only [client_simps, hrep.bkt_q₀ b hb, hrep.bkt_r b hb]
    first
    | exact hval | exact BlockPoolLayout.bktMeta_base_lt hval hb
    | exact BlockPoolLayout.bktMeta_base_fit hval hb
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by decide)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by decide)
    | exact hrep.K_eq ▸ (hrep.bktCount_le_nSide hcv hb).trans_lt (hval.hwEq ▸ hrep.nSide_fits)

private def toPhysTailProg : BlockPoolLayout × (ℕ × (ℕ × ℕ)) → Memory.Prog ℕ
  | (L, (b, (q, loc))) => do
    let k := loc - q * L.K
    let head ← rdBktMetaProg (L, L.bktStride * b + 2)
    let rk := (head + k) % (6 * L.K)
    let tIdx ← rdTailRingIdxProg (L, b * (6 * L.K) + rk)
    let P0 ← rdTailRingIdxProg (L, 6 * L.M * L.K + 2 * (tIdx / L.K) + 1)
    let eff ← effBlkProg (L, (P0, tIdx % L.K))
    pure (eff * L.K + tIdx % L.K)

/-- Translate logical bucket coordinates `(b, loc)` to physical slot `bp.toPhys b loc`. -/
def toPhysProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog ℕ
  | (L, (b, loc)) => do
    let q ← rdBktMetaProg (L, L.bktStride * b)
    if loc < q * L.K then
      let P0 ← rdSlabOfIdxProg (L, b * L.maxSlabs + loc / L.K)
      let eff ← effBlkProg (L, (P0, loc % L.K))
      pure (eff * L.K + loc % L.K)
    else
      let k := loc - q * L.K
      let actCode ← rdBktMetaProg (L, L.bktStride * b + 3)
      let actCur := if actCode = 0 then 0 else if actCode ≤ L.K then actCode - 1 else actCode - L.K
      if k < actCur then
        let P_act ← rdBktMetaProg (L, L.bktStride * b + 4)
        let eff ← effBlkProg (L, (P_act, k))
        pure (eff * L.K + k)
      else
        toPhysTailProg (L, (b, (q, loc)))

/-- Safety precondition for `toPhysProg` realization. -/
@[expose] def ToPhysPre (w : ℕ) : BlockPoolLayout × (ℕ × ℕ) → Memory.State → Prop
  | (L, (b, loc)), s =>
    ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.CoreValid ∧ b < L.M ∧ loc < bp.bktCount b

private theorem toPhys_slab_act_ctx {w b loc : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid)
    (hb : b < L.M) (hloc : loc < bp.bktCount b) :
    Fits w (bp.toPhys b loc) ∧
    (loc < bp.q b * L.K →
      b * L.maxSlabs + loc / L.K < L.M * L.maxSlabs ∧
      readPacked L.slabOfBase L.ptrBits L.w m (b * L.maxSlabs + loc / L.K) =
        bp.slabOf b (loc / L.K) ∧
      bp.effBlk (bp.slabOf b (loc / L.K)) (loc % L.K) * L.K + loc % L.K = bp.toPhys b loc) ∧
    (¬loc < bp.q b * L.K → loc - bp.q b * L.K < bp.actCur b →
      bp.actCode b ≠ 0 ∧
      bp.effBlk (bp.actBlk b) (loc - bp.q b * L.K) * L.K + (loc - bp.q b * L.K) =
        bp.toPhys b loc) := by
  have hK := hrep.K_eq
  refine ⟨(hcv.toPhys_lt (hrep.M_eq ▸ hb) hloc).trans (hval.hwEq ▸ hrep.nSide_fits),
    fun hsl => ?_, fun hnsl hka => ?_⟩
  · have hdv : loc / L.K < bp.q b := (Nat.div_lt_iff_lt_mul hval.K_pos).mpr hsl
    refine ⟨BlockPoolLayout.slabOf_idx_lt hb
        (hrep.maxSlabs_eq ▸ hdv.trans_le (hcv.bkt_bounds b (hrep.M_eq ▸ hb)).1),
      hrep.bkt_slabOf b hb _ hdv, ?_⟩
    simp only [BlockPoolState.toPhys, hK, hsl, ↓reduceIte]
  · refine ⟨BlockPoolState.actCode_ne_zero_of_lt_actCur hka, ?_⟩
    simp only [BlockPoolState.toPhys, hK, hnsl, hka, ↓reduceIte]

private theorem toPhysTail_ctx {w b loc : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid)
    (hb : b < L.M) (hloc : loc < bp.bktCount b) (hnsl : ¬loc < bp.q b * L.K)
    (hnka : ¬loc - bp.q b * L.K < bp.actCur b) :
    let k := loc - bp.q b * L.K
    let idx := (bp.head b + k) % (6 * L.K)
    let tb := bp.tailRing b idx
    Fits w (bp.head b + k) ∧
    b * (6 * L.K) + idx < L.tailRingCap ∧
    6 * L.M * L.K + 2 * (tb / L.K) + 1 < L.tailRingCap ∧
    readPacked L.tailRingBase L.ptrBits L.w m (b * (6 * L.K) + idx) = tb ∧
    readPacked L.tailRingBase L.ptrBits L.w m (6 * L.M * L.K + 2 * (tb / L.K) + 1) =
      bp.tbPhysBlk (tb / L.K) ∧
    bp.effBlk (bp.tbPhysBlk (tb / L.K)) (tb % L.K) * L.K + tb % L.K = bp.toPhys b loc ∧
    Fits w (bp.toPhys b loc) := by
  have hb_bp : b < bp.M := hrep.M_eq.symm ▸ hb
  have hK := hrep.K_eq
  have hk_r : loc - bp.q b * L.K < bp.r b :=
    hK ▸ Nat.sub_lt_left_of_lt_add (hK ▸ not_lt.mp hnsl) hloc
  have ⟨_, hr_lt, hhd_lt, _, _⟩ := hcv.bkt_bounds b hb_bp
  have htf := hcv.tail_fwd b hb_bp _ (not_lt.mp hnka) hk_r
  have htb_phys := hrep.tbPhysBlk _ htf.2.1 (htf.2.2.2.1.imp And.left (·.2.1))
  rw [htf.2.2.1] at htb_phys
  have hsum : bp.head b + (loc - bp.q b * L.K) < 16 * L.M * L.K := by
    have := hval.arith_bounds.2.2.2.2.2.1
    rw [hK] at hhd_lt hr_lt
    omega
  refine ⟨hsum.trans hval.fit_tailOwner,
    BlockPoolLayout.tailRing_idx_lt hb (Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)),
    (BlockPoolLayout.tb_idx_lt ((Nat.div_lt_iff_lt_mul hval.K_pos).mpr
      (by simpa only [hrep.M_eq, hK] using htf.1))).2,
    hrep.bkt_tailRing b hb _ (not_lt.mp hnka) hk_r,
    by simpa only [BlockPoolLayout.rdTbPhysBlk, hK] using htb_phys,
    ?_, (hcv.toPhys_lt hb_bp hloc).trans (hval.hwEq ▸ hrep.nSide_fits)⟩
  have hloc' : bp.q b * bp.K + (loc - bp.q b * bp.K) = loc :=
    Nat.add_sub_of_le (hK ▸ not_lt.mp hnsl)
  rw [← hloc', bp.toPhys_tailRing (hK ▸ not_lt.mp hnka)]
  simp only [BlockPoolState.physOfTail, hK, Nat.add_sub_cancel_left]

private theorem toPhysTailProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) {b loc : ℕ} (hb : b < L.M)
    (hloc : loc < bp.bktCount b) (hnsl : ¬loc < bp.q b * L.K)
    (hnka : ¬loc - bp.q b * L.K < bp.actCur b) :
    Memory.FramedTriple w s₀ (toPhysTailProg (L, (b, (bp.q b, loc)))) 10 ∅ fun r t =>
      r = bp.toPhys b loc ∧ t = s₀ := by
  obtain ⟨_, hrk_lt, htb_lt2, htr_eq, htp_eq, heq, _⟩ :=
    toPhysTail_ctx hval hrep hcv hb hloc hnsl hnka
  have hr2 := hrep.bkt_head b hb ▸
    ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_idx_lt hval hb (by decide))
  have hr_tr := htr_eq ▸ ft_rdTailRing hval hfr hrk_lt
  have hr_tp := htp_eq ▸ ft_rdTailRing hval hfr htb_lt2
  have heff := effBlkProg_framedTriple (w := w) hfr hrep
    (bp.tbPhysBlk (bp.tailRing b ((bp.head b + (loc - bp.q b * L.K)) % (6 * L.K)) / L.K))
    (bp.tailRing b ((bp.head b + (loc - bp.q b * L.K)) % (6 * L.K)) % L.K)
  unfold toPhysTailProg
  framed_triple

/-- Read-only `FramedTriple` for `toPhysProg`. -/
theorem toPhysProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    {b loc : ℕ} (hb : b < L.M) (hloc : loc < bp.bktCount b) :
    Memory.FramedTriple w s₀ (toPhysProg (L, (b, loc))) 14 ∅ fun r t =>
      r = bp.toPhys b loc ∧ t = s₀ := by
  obtain ⟨_, hslab, hact⟩ := toPhys_slab_act_ctx hval hrep hcv hb hloc
  have hrq := hrep.bkt_q₀ b hb ▸ ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_base_lt hval hb)
  unfold toPhysProg
  dsimp only
  refine Memory.FramedTriple.call_eq (c₂ := 12) hrq (Set.empty_subset _)
    (Memory.FramedTriple.ite (fun hlt => ?_) fun hlt => ?_)
  · obtain ⟨hsl_lt, hsl_eq, heq⟩ := hslab hlt
    have hrsl := hsl_eq ▸ ft_rdSlabOf hval hfr hsl_lt
    have heff := effBlkProg_framedTriple (w := w) hfr hrep (bp.slabOf b (loc / L.K)) (loc % L.K)
    framed_triple
  · have hrc := hrep.bkt_actCode b hb ▸
      ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_idx_lt hval hb (by decide))
    refine Memory.FramedTriple.call_eq (c₂ := 10) hrc (Set.empty_subset _)
      (Memory.FramedTriple.ite (fun hka => ?_) fun hka =>
        toPhysTailProg_framedTriple hval hfr hrep hcv hb hloc hlt
          (BlockPoolState.actCur_of_K hrep.K_eq ▸ hka))
    obtain ⟨hne0, heq⟩ := hact hlt (BlockPoolState.actCur_of_K hrep.K_eq ▸ hka)
    have hra := hrep.bkt_actBlk b hb hne0 ▸
      ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_idx_lt hval hb (by decide))
    have heff := effBlkProg_framedTriple (w := w) hfr hrep (bp.actBlk b) (loc - bp.q b * L.K)
    framed_triple

private theorem realizesBounded_toPhysTail :
    RealizesBounded .exact toPhysTailProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × (ℕ × ℕ))))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, (b, (q, loc))) s =>
        ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
          bp.CoreValid ∧ b < L.M ∧ loc < bp.bktCount b ∧ q = bp.q b ∧
          ¬loc < bp.q b * L.K ∧ ¬loc - bp.q b * L.K < bp.actCur b)
      (fun _ _ => 0) := by
  realize [realizesBounded_rdBktMeta, realizesBounded_rdTailRingIdx,
    realizesBounded_effBlk] cases ⟨L, ⟨b, ⟨q, loc⟩⟩⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hloc, rfl, hnsl, hnka⟩ := h
    obtain ⟨hhead_fit, hrk_lt, htb_lt2, htr_res, htp_eq, heq, htp_fit⟩ :=
      toPhysTail_ctx hval hrep hcv hb hloc hnsl hnka
    have htb_w : Fits w (bp.tailRing b ((bp.head b + (loc - bp.q b * L.K)) % (6 * L.K))) :=
      htr_res ▸ hval.fits_readPacked_ptr
    have htp_w : Fits w (bp.tbPhysBlk
        (bp.tailRing b ((bp.head b + (loc - bp.q b * L.K)) % (6 * L.K)) / L.K)) :=
      htp_eq ▸ hval.fits_readPacked_ptr
    have := hval.K_pos
    simp only [client_simps, clientResult_effBlkProg hrep, hrep.bkt_head b hb, htr_res, htp_eq,
      heq] at *
    set idx := (bp.head b + (loc - bp.q b * L.K)) % (6 * L.K)
    set tb := bp.tailRing b idx
  all_goals first
    | exact hval | exact hrk_lt | exact htb_lt2
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by decide)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by decide)
    | exact hrk_lt.trans hval.fits_tailRingCap | exact htb_lt2.trans hval.fits_tailRingCap
    | exact hval.fits_6K | exact hhead_fit | exact htp_fit
    | exact ⟨hval, hfr, htp_w, (Nat.mod_lt tb hval.K_pos).trans hval.fits_K⟩
    | (have := hval.realize_bounds
       have : 6 * L.M * L.K ≤ L.tailRingCap := Nat.le_add_right _ _
       have := Nat.le_add_right (b * (6 * L.K)) idx
       have := Nat.le_mul_of_pos_right (bp.effBlk (bp.tbPhysBlk (tb / L.K)) (tb % L.K)) hval.K_pos
       first | fits | omega)

/-- Parameter-free `RealizesBounded .exact` certificate for `toPhysProg`. -/
theorem realizesBounded_toPhys :
    RealizesBounded .exact toPhysProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      ToPhysPre (fun _ _ => 0) := by
  realize [realizesBounded_rdBktMeta, realizesBounded_rdSlabOfIdx, realizesBounded_effBlk,
    realizesBounded_toPhysTail] cases ⟨L, ⟨b, loc⟩⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hloc⟩ := h
    obtain ⟨htp_f, hslab, hact⟩ := toPhys_slab_act_ctx hval hrep hcv hb hloc
    have hbc_f : Fits w (bp.bktCount b) :=
      (hrep.bktCount_le_nSide hcv hb).trans_lt (hval.hwEq ▸ hrep.nSide_fits)
    have hqK_le : bp.q b * L.K ≤ bp.bktCount b := hrep.K_eq ▸ Nat.le_add_right _ _
    have := hval.bounds_for_omega
    try simp only [client_simps, clientResult_effBlkProg hrep, hrep.bkt_q₀ b hb,
      hrep.bkt_actCode b hb, BlockPoolState.actCur_of_K hrep.K_eq] at *
  all_goals first
    | exact hval | exact hval.K_pos.ne'
    | exact BlockPoolLayout.bktMeta_base_lt hval hb | exact BlockPoolLayout.bktMeta_base_fit hval hb
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | fits | omega
    | (obtain ⟨hsl_lt, hsl_val, heq⟩ := hslab ‹_›
       have hsb_f : Fits w (bp.slabOf b (loc / L.K)) := hsl_val ▸ hval.fits_readPacked_ptr
       have := Nat.le_add_right (b * L.maxSlabs) (loc / L.K)
       have := Nat.le_mul_of_pos_right (bp.effBlk (bp.slabOf b (loc / L.K)) (loc % L.K)) hval.K_pos
       simp only [hsl_val, heq] at *
       first | exact ⟨hval, hfr, hsb_f, by fits⟩ | fits | omega)
    | (obtain ⟨hne0, heq⟩ := hact ‹_› ‹_›
       have hact_f : Fits w (bp.actBlk b) := hrep.bkt_actBlk b hb hne0 ▸ hval.fits_readPacked_ptr
       have := Nat.le_mul_of_pos_right (bp.effBlk (bp.actBlk b) (loc - bp.q b * L.K)) hval.K_pos
       simp only [hrep.bkt_actBlk b hb hne0, heq] at *
       first | exact ⟨hval, hfr, hact_f, by fits⟩ | fits | omega)
    | exact ⟨bp, hval, hfr, hrep, hcv, hb, hloc, rfl, ‹_›, ‹_›⟩

private def initHdrProg (L : BlockPoolLayout) : Memory.Prog Unit := do
  Memory.write (L.hdrBase + 0) 0
  Memory.write (L.hdrBase + 1) 0
  Memory.write (L.hdrBase + 2) 1
  Memory.write (L.hdrBase + 3) 0
  Memory.write (L.hdrBase + 4) 0
  Memory.write (L.hdrBase + 5) 0
  Memory.write (L.hdrBase + 6) 0
  Memory.write (L.hdrBase + 7) 0

private theorem initHdrProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) :
    Memory.FramedTriple w s₀ (initHdrProg L) 8 L.hdrReg fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      ∀ j < 8, t.mem (L.hdrBase + j) = if j = 2 then 1 else 0 := by
  have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
  have ⟨_, _, _, _, _, _, hf0, hf1⟩ := hval.arith_bounds
  refine ((show Memory.FramedTriple w s₀ (initHdrProg L) 8 L.hdrReg
      fun r t => r = () ∧ t.frontier = s₀.frontier ∧
        ∀ j < 8, t.mem (L.hdrBase + j) = if j = 2 then 1 else 0 from ?_).wellFormed hwf).mono
    le_rfl fun _ _ ⟨⟨hr, hf, hh⟩, hwt⟩ => ⟨hr, hf, hwt, hh⟩
  unfold initHdrProg
  framed_triple
  exact ⟨rfl, rfl, fun j hj => by interval_cases j <;> simp⟩

private theorem realizesBounded_initHdr :
    RealizesBounded .exact initHdrProg (WordEncoding.encode (α := BlockPoolLayout))
      (WordEncoding.encode (α := Unit)) (fun w L s => L.Valid w ∧ L.inFrontier s.frontier)
      (fun _ _ => 0) := by
  realize
  all_goals
    obtain ⟨hval, hfr⟩ := h
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have := hval.realize_bounds
    fits

private def initBktBody : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (L, b) => do
    wrBktMetaProg (L, (L.bktStride * b + 0, 0))
    wrBktMetaProg (L, (L.bktStride * b + 1, 0))
    wrBktMetaProg (L, (L.bktStride * b + 2, 0))
    wrBktMetaProg (L, (L.bktStride * b + 3, 0))
    pure (b + 1)

private theorem initBktBody_query (x : BlockPoolLayout × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (initBktBody x) s := by
  rcases x with ⟨L, b⟩
  unfold initBktBody
  rw [memoryCost_bind']
  exact Nat.le_trans (by decide) (Nat.le_trans (memoryCost_wrBktMetaProg L _ 0 s)
    (Nat.le_add_right _ _))

private theorem realizesBounded_initBktBody :
    RealizesBounded .exact initBktBody (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w (L, b) s => L.Valid w ∧ L.inFrontier s.frontier ∧ b < L.M) (fun _ _ => 0) := by
  realize [realizesBounded_wrBktMeta] cases ⟨L, b⟩
  all_goals
    obtain ⟨hval, hfr, hb⟩ := h
    have := hval.bounds_for_omega
    have := BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by decide)
    have := Nat.le_add_right (L.bktStride * b) 3
    first
    | exact BlockPoolLayout.bktMeta_base_lt hval hb
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | fits

private theorem initBktBody_framedTriple {w k : ℕ} {L : BlockPoolLayout} {s₁ t : Memory.State}
    (hval : L.Valid w) (f_t : t.frontier = s₁.frontier) (hfr_t : L.inFrontier t.frontier)
    (hwt : Memory.WellFormed w t) (hk : k < L.M)
    (hdone : ∀ b' < k, ∀ j < 4, L.rdBktMeta t.mem (L.bktStride * b' + j) = 0)
    (ho : L.BktMetaOtherFrame s₁.mem t.mem) :
    Memory.FramedTriple w t (initBktBody (L, k)) 16 L.bktMetaReg fun b' t' =>
      b' = k + 1 ∧ t'.frontier = s₁.frontier ∧ Memory.WellFormed w t' ∧
      (∀ b'' < k + 1, ∀ j < 4, L.rdBktMeta t'.mem (L.bktStride * b'' + j) = 0) ∧
      L.BktMetaOtherFrame s₁.mem t'.mem := by
  have p0 := Nat.two_pow_pos L.ptrBits
  have ilt := fun j hj => BlockPoolLayout.bktMeta_idx_lt hval hk (j := j) hj
  unfold initBktBody
  refine FramedTriple.call (c₂ := 12) (ft_wrBktMeta_abs hval hwt hfr_t (ilt 0 (by decide)) p0)
    .rfl (fun _ _ ⟨_, f1, hw1, g1⟩ _ =>
    FramedTriple.call (c₂ := 8) (ft_wrBktMeta_abs hval hw1 (f1 ▸ hfr_t) (ilt 1 (by decide)) p0)
    .rfl (fun _ _ ⟨_, f2, hw2, g2⟩ _ =>
    FramedTriple.call (c₂ := 4)
      (ft_wrBktMeta_abs hval hw2 (f2 ▸ f1 ▸ hfr_t) (ilt 2 (by decide)) p0)
    .rfl (fun _ _ ⟨_, f3, hw3, g3⟩ _ =>
    FramedTriple.call (c₂ := 0)
      (ft_wrBktMeta_abs hval hw3 (f3 ▸ f2 ▸ f1 ▸ hfr_t) (ilt 3 (by decide)) p0)
    .rfl (fun _ t' ⟨_, f4, hwt', g4⟩ _ =>
      FramedTriple.pure ⟨rfl, f4.trans (f3.trans (f2.trans (f1.trans f_t))), hwt',
        fun b' hb' j hj => ?_,
        ho.trans (BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun b' _ s hs5 hs => ?_)⟩))))
  · have hidx := BlockPoolLayout.bktMeta_idx_lt hval (hb'.trans_le hk) (j := j) (by omega)
    rw [← L.abs_bktMeta hval hidx, g4, g3, g2, g1]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hlt | rfl
    · have hne := fun m hm => BlockPoolLayout.bktMeta_idx_inj hval (by omega) (by omega)
        (b := k) (b' := b') (j := m) (j' := j) (Or.inl hlt.ne)
      simp [by simpa using hne 0 (by decide), hne 1 (by decide), hne 2 (by decide),
        hne 3 (by decide), L.abs_bktMeta hval hidx, hdone b' hlt j hj]
    · interval_cases j <;> simp
  · have hne := fun j hj => BlockPoolLayout.bktMeta_slot_ne_other (L := L) (b := k) (b' := b')
      (j := j) hj hs5 hs
    simp [g4, g3, g2, g1, by simpa using hne 0 (by decide), hne 1 (by decide), hne 2 (by decide),
      hne 3 (by decide)]

private theorem initBktLoop_spec {w : ℕ} {L : BlockPoolLayout} {s₁ : Memory.State}
    (hval : L.Valid w) (hw1 : Memory.WellFormed w s₁) (hfr1 : L.inFrontier s₁.frontier) :
    Realization.iterationSafe initBktBody
        (fun w' (L, b) s => L.Valid w' ∧ L.inFrontier s.frontier ∧ b < L.M) w L L.M 0 s₁ ∧
      Memory.FramedTriple w s₁ (Realization.iterate initBktBody L L.M 0) (16 * L.M)
        L.bktMetaReg fun _ t =>
        t.frontier = s₁.frontier ∧ Memory.WellFormed w t ∧
        (∀ b < L.M, ∀ j < 4, L.rdBktMeta t.mem (L.bktStride * b + j) = 0) ∧
        L.BktMetaOtherFrame s₁.mem t.mem :=
  Memory.FramedTriple.iterate
    (fun k b t => b = k ∧ t.frontier = s₁.frontier ∧ Memory.WellFormed w t ∧
      (∀ b' < k, ∀ j < 4, L.rdBktMeta t.mem (L.bktStride * b' + j) = 0) ∧
      L.BktMetaOtherFrame s₁.mem t.mem)
    ⟨rfl, rfl, hw1, fun _ h => absurd h (Nat.not_lt_zero _),
      BlockPoolLayout.BktMetaOtherFrame.refl L s₁.mem⟩
    (fun _ hk _ _ ⟨hb, f_t, hwt, hdone, ho⟩ _ =>
      hb.symm ▸ ⟨⟨hval, f_t ▸ hfr1, hk⟩,
        initBktBody_framedTriple hval f_t (f_t ▸ hfr1) hwt hk hdone ho⟩)
    (fun _ _ ⟨_, ft, hwt, hdone, ho⟩ _ => ⟨ft, hwt, hdone, ho⟩)

/-- Initialize metadata for `BlockPoolState.empty L.M L.K L.maxSlabs` in `20 + 16 * L.M` memory
operations while preserving `BktMetaOtherFrame`. -/
def initMetaProg (L : BlockPoolLayout) : Memory.Prog Unit := do
  initHdrProg L
  let _ ← Realization.iterate initBktBody L L.M 0
  wrBlkArrProg (L, (0, 0))
  wrBlkArrProg (L, (2, 0))
  wrTailRingIdxProg (L, (6 * L.M * L.K + 1, 0))

/-- Safety precondition for `initMetaProg` realization. -/
@[expose] def InitMetaPre (w : ℕ) : BlockPoolLayout → Memory.State → Prop
  | L, s => L.Valid w ∧ L.inFrontier s.frontier

/-- `FramedTriple` specification for `initMetaProg` (`cost ≤ 20 + 16 * L.M`). -/
theorem initMetaProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier) :
    Memory.FramedTriple w s₀ (initMetaProg L) (20 + 16 * L.M) L.footprint fun _ t =>
      Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧
      BlockPoolRep L (BlockPoolState.empty L.M L.K L.maxSlabs) t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  have hd := hval.disj_pairs
  have hp0 : 0 < 2 ^ L.ptrBits := Nat.two_pow_pos _
  have htr : 6 * L.M * L.K + 1 < L.tailRingCap :=
    (BlockPoolLayout.tb_idx_lt (tb := 0) (Nat.mul_pos (by decide) hval.hM)).2
  have hmb : 0 < 4 * L.maxBlks ∧ 2 < 4 * L.maxBlks := by
    have := hval.hmaxBlksPos
    omega
  obtain ⟨hsub1, hsub2, _, hsub4, hsub5, _⟩ := L.reg_sub_fp
  unfold initMetaProg
  refine (Memory.FramedTriple.call (c₂ := 16 * L.M + 12)
    (initHdrProg_framedTriple hwf hval hfr) hsub1 fun _ s₁ ⟨_, f1, hw1, hh1⟩ hm1 =>
    Memory.FramedTriple.call (c₂ := 12) (initBktLoop_spec hval hw1 (f1 ▸ hfr)).2 hsub2
      fun _ s₂ ⟨f2, hw2, hbm, ho2⟩ hm2 => ?_).mono (by omega) fun _ _ => id
  have hfr2 : L.inFrontier s₂.frontier := f2 ▸ f1 ▸ hfr
  refine (ft_abs_wr (ft_wrBlk_abs hval hw2 hfr2 hmb.1 hp0) rfl hsub5 .rfl fun _ f3 hw3 g3 =>
    ft_abs_wr (ft_wrBlk_abs hval hw3 (f3 ▸ hfr2) hmb.2 hp0) g3 hsub5 hsub4 fun _ f4 hw4 g4 =>
    ft_wr_on (ft_wrTailRing_abs hval hw4 (f4 ▸ f3 ▸ hfr2) htr hp0) g4).mono (by decide)
    fun _ t ⟨_, ft, hwt, gt⟩ =>
    ⟨hwt, ft.trans (f2.trans f1), BlockPoolRep.of_empty_fields hval
      (fun j hj => L.hdr_eq_of_abs hval hwt hj (by
        simpa [gt, L.abs_hdr hval hj (hval.hwEq ▸ hw2.mem_fits _)] using
          (hdr_eq_of_modifies_disj (f1 ▸ hfr) hj hd.1.1.symm hm2).trans (hh1 j hj)))
      (fun b hb j hj =>
        have hidx := BlockPoolLayout.bktMeta_idx_lt hval hb (j := j) (by omega)
        (L.abs_bktMeta (m := t.mem) hval hidx).symm.trans
          (by simp [gt, L.abs_bktMeta (m := s₂.mem) hval hidx, hbm b hb j hj]))
      ((L.abs_blk hval hmb.1).symm.trans (by simp [gt]))
      ((L.abs_blk hval hmb.2).symm.trans (by simp [gt]))
      ((L.abs_tailRing hval htr).symm.trans (by simp [gt])),
      (BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr hd.1.1 hm1).trans
        (ho2.trans (BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun _ _ _ _ _ => by simp [gt]))⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `initMetaProg`. -/
theorem realizesBounded_initMeta :
    RealizesBounded .exact initMetaProg
      (WordEncoding.encode (α := BlockPoolLayout)) (WordEncoding.encode (α := Unit))
      InitMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_initHdr, RealizesBounded.iterate₀
    (WordEncoding.encode (α := BlockPoolLayout)) (WordEncoding.encode (α := ℕ))
    realizesBounded_initBktBody initBktBody_query,
    realizesBounded_wrBlkArr, realizesBounded_wrTailRingIdx]
  all_goals
    obtain ⟨hval, hfr⟩ := h
    have hhd_r := framedTriple_iff_realization.mp (initHdrProg_framedTriple hmem hval hfr)
    have htr := (BlockPoolLayout.tb_idx_lt (tb := 0) (Nat.mul_pos (by decide) hval.hM)).2
    have := hval.realize_bounds
    have : 6 * d.M * d.K ≤ d.tailRingCap := Nat.le_add_right _ _
    have := hval.hmaxBlksPos
    first
    | exact hval | exact hfr | exact htr
    | exact (initBktLoop_spec hval hhd_r.2.2.2.2.2.1 (hhd_r.2.2.2.2.1 ▸ hfr)).1
    | fits | omega

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
