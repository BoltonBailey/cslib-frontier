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
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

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
  have h4 := hrep.hdr_topSwapAct
  have h5 := hrep.hdr_topSwapSrc
  have h6 := hrep.hdr_topSwapDst
  have h7 := hrep.hdr_topSwapCur
  unfold effBlkProg BlockPoolState.effBlk
  framed_walk
  all_goals
    rw [Equiv.swap_apply_def]
    split_ifs
    all_goals simp_all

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
  split_ifs
  all_goals simp only [client_simps]

/-- Result characterization of `effBlkProg` against `bp.effBlk`. -/
theorem clientResult_effBlkProg {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hrep : BlockPoolRep L bp s.mem) (P off : ℕ) :
    (Memory.spec 0).clientResult s (effBlkProg (L, (P, off))) = bp.effBlk P off := by
  unfold effBlkProg BlockPoolState.effBlk
  simp only [client_simps, hrep.hdr_topSwapAct]
  by_cases h1 : bp.topSwapAct = 1
  · simp only [h1, ↓reduceIte, client_simps, hrep.hdr_topSwapCur, true_and]
    by_cases h2 : off < bp.topSwapCur
    · simp only [h2, ↓reduceIte, client_simps, hrep.hdr_topSwapSrc, hrep.hdr_topSwapDst,
        Equiv.swap_apply_def]
    · simp only [h2, ↓reduceIte, client_simps]
  · simp only [h1, ↓reduceIte, false_and, client_simps]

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
  have hbnd := (BlockPoolLayout.inFrontier_bounds hfr).2.1
  have hr0 := ft_rdPacked hval hbnd (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 0) (by omega))
  have hr1 := ft_rdPacked hval hbnd (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega))
  have hq := hrep.bkt_q b hb
  have hr := hrep.bkt_r b hb
  unfold BlockPoolLayout.rdBktMeta at hq hr
  unfold readBktCountProg rdBktMetaProg BlockPoolState.bktCount
  framed_triple
  exact ⟨by rw [hq, hr, hrep.K_eq], rfl⟩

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

private theorem toPhysProg_bounds {b loc : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid)
    (hb : b < L.M) (hloc : loc < bp.bktCount b) :
    let q := bp.q b
    let k := loc - q * L.K
    let actCur := bp.actCur b
    (loc < q * L.K → loc / bp.K < bp.maxSlabs ∧
      bp.effBlk (bp.slabOf b (loc / bp.K)) (loc % bp.K) * bp.K + loc % bp.K < bp.nSide) ∧
    (¬(loc < q * L.K) → k < actCur →
      bp.actCode b ≠ 0 ∧ bp.effBlk (bp.actBlk b) k * bp.K + k < bp.nSide) ∧
    (¬(loc < q * L.K) → ¬(k < actCur) →
      let tIdx := bp.tailRing b ((bp.head b + k) % (6 * bp.K))
      tIdx / bp.K < 8 * bp.M ∧ bp.physOfTail tIdx < bp.nSide) := by
  have hb_bp : b < bp.M := hrep.M_eq.symm ▸ hb
  have hK := hrep.K_eq
  have htp : bp.toPhys b loc < bp.nSide := hcv.toPhys_lt hb_bp hloc
  refine ⟨fun hsl => ?_, fun hnsl hka => ?_, fun hnsl hnka => ?_⟩
  · have hsl' : loc < bp.q b * bp.K := hK ▸ hsl
    have hdv : loc / bp.K < bp.q b := (Nat.div_lt_iff_lt_mul hcv.K_pos).mpr hsl'
    refine ⟨hdv.trans_le (hcv.bkt_bounds b hb_bp).1, ?_⟩
    simpa only [BlockPoolState.toPhys, ite_eq_left hsl'] using htp
  · have hnsl' : ¬loc < bp.q b * bp.K := fun h => hnsl (hK ▸ h)
    have hka' : loc - bp.q b * bp.K < bp.actCur b := hK ▸ hka
    refine ⟨BlockPoolState.actCode_ne_zero_of_lt_actCur hka', ?_⟩
    simpa only [BlockPoolState.toPhys, ite_eq_right hnsl', ite_eq_left hka', ← hK] using htp
  · have hnsl' : ¬loc < bp.q b * bp.K := fun h => hnsl (hK ▸ h)
    have hnka' : ¬loc - bp.q b * bp.K < bp.actCur b := fun h => hnka (hK ▸ h)
    have hk_lt_r : loc - bp.q b * bp.K < bp.r b := by
      unfold BlockPoolState.bktCount at hloc
      omega
    have htf := hcv.tail_fwd b hb_bp (loc - bp.q b * bp.K) (not_lt.mp hnka') hk_lt_r
    dsimp only at htf
    refine ⟨(Nat.div_lt_iff_lt_mul hcv.K_pos).mpr (hK ▸ htf.1), ?_⟩
    have hloc' : bp.q b * bp.K + (loc - bp.q b * bp.K) = loc := by omega
    have htp' : bp.toPhys b (bp.q b * bp.K + (loc - bp.q b * bp.K)) < bp.nSide := hloc'.symm ▸ htp
    rw [bp.toPhys_tailRing (not_lt.mp hnka')] at htp'
    exact hK ▸ htp'

private theorem toPhysTail_ctx {w b loc : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid)
    (hb : b < L.M) (hloc : loc < bp.bktCount b) (hnsl : ¬(loc < bp.q b * L.K))
    (hnka : ¬(loc - bp.q b * L.K < bp.actCur b)) :
    let k := loc - bp.q b * L.K
    let idx := (bp.head b + k) % (6 * L.K)
    let tb := bp.tailRing b idx
    Fits w (bp.head b + k) ∧
    b * (6 * L.K) + idx < L.tailRingCap ∧
    6 * L.M * L.K + 2 * (tb / L.K) + 1 < L.tailRingCap ∧
    readPacked L.tailRingBase L.ptrBits L.w m (b * (6 * L.K) + idx) = tb ∧
    readPacked L.tailRingBase L.ptrBits L.w m (6 * L.M * L.K + 2 * (tb / L.K) + 1) =
      bp.tbPhysBlk (tb / L.K) ∧
    Fits w (bp.tbPhysBlk (tb / L.K)) ∧ Fits w tb ∧
    bp.effBlk (bp.tbPhysBlk (tb / L.K)) (tb % L.K) * L.K + tb % L.K < 2 ^ w := by
  have hb_bp : b < bp.M := hrep.M_eq.symm ▸ hb
  have hK := hrep.K_eq
  set k := loc - bp.q b * L.K
  set idx := (bp.head b + k) % (6 * L.K)
  set tb := bp.tailRing b idx
  have hk_r : k < bp.r b := by
    dsimp only [k]
    rw [← hK]
    exact Nat.sub_lt_left_of_lt_add (hK ▸ not_lt.mp hnsl) hloc
  have hhd_lt := (hcv.bkt_bounds b hb_bp).2.2.1
  have hr_lt := (hcv.bkt_bounds b hb_bp).2.1
  have hsum : bp.head b + k < 16 * L.M * L.K := by
    have := hval.arith_bounds.2.2.2.2.2.1
    rw [hK] at hhd_lt hr_lt
    omega
  have hrk := BlockPoolLayout.tailRing_idx_lt hb
    (Nat.mod_lt (bp.head b + k) (Nat.mul_pos (by decide) hval.K_pos))
  have htr_res : readPacked L.tailRingBase L.ptrBits L.w m (b * (6 * L.K) + idx) = tb := by
    simpa only [BlockPoolLayout.rdTailRing] using hrep.bkt_tailRing b hb k (not_lt.mp hnka) hk_r
  have htf := hcv.tail_fwd b hb_bp k (not_lt.mp hnka) hk_r
  have htb_phys := hrep.tbPhysBlk _ htf.2.1 (htf.2.2.2.1.imp And.left (fun h => h.2.1))
  unfold BlockPoolLayout.rdTbPhysBlk at htb_phys
  have htb_eq : tb = bp.tailRing b ((bp.head b + k) % (6 * bp.K)) := by simp only [tb, idx, hK]
  have htm2 : bp.blkMeta2 (bp.tbPhysBlk (tb / bp.K)) = tb / bp.K := htb_eq ▸ htf.2.2.1
  have htp_eq : readPacked L.tailRingBase L.ptrBits L.w m
      (6 * L.M * L.K + 2 * (tb / L.K) + 1) = bp.tbPhysBlk (tb / L.K) := by
    rw [← htb_eq, htm2] at htb_phys
    simpa only [← hK] using htb_phys
  have htb_fit : Fits w (bp.tbPhysBlk (tb / L.K)) :=
    ((by simpa only [← hK] using (htb_eq ▸ htf.2.1) :
      bp.tbPhysBlk (tb / L.K) ≤ bp.bFull).trans_lt
      (hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt))).trans hval.fits_maxBlks
  have htb_bd := (toPhysProg_bounds hrep hcv hb hloc).2.2 hnsl hnka
  have htb_lt2 : 6 * L.M * L.K + 2 * (tb / L.K) + 1 < L.tailRingCap :=
    (BlockPoolLayout.tb_idx_lt (by simpa only [← hK, ← hrep.M_eq, tb, idx, k] using htb_bd.1)).2
  have htp : bp.physOfTail tb < 2 ^ w :=
    Nat.lt_trans (by simpa only [← hK, tb, idx, k] using htb_bd.2) (hval.hwEq ▸ hrep.nSide_fits)
  exact ⟨hsum.trans hval.fit_tailOwner, hrk, htb_lt2, htr_res, htp_eq, htb_fit,
    (htr_res ▸ hval.fits_readPacked_ptr : Fits w tb),
    by simpa only [BlockPoolState.physOfTail, ← hK, tb, idx, k] using htp⟩

private theorem toPhysTailProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) {b loc : ℕ} (hb : b < L.M)
    (hloc : loc < bp.bktCount b) (hnsl : ¬loc < bp.q b * L.K)
    (hnka : ¬loc - bp.q b * L.K < bp.actCur b) :
    Memory.FramedTriple w s₀ (toPhysTailProg (L, (b, (bp.q b, loc)))) 10 ∅ fun r t =>
      r = bp.toPhys b loc ∧ t = s₀ := by
  have hK := hrep.K_eq
  obtain ⟨_, hrk_lt, htb_lt2, htr_eq, htp_eq, _⟩ :=
    toPhysTail_ctx hval hrep hcv hb hloc hnsl hnka
  have hr2 := ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega))
  have hr_tr := ft_rdTailRing hval hfr hrk_lt
  have hr_tp := ft_rdTailRing hval hfr htb_lt2
  have heff := effBlkProg_framedTriple (w := w) hfr hrep
    (bp.tbPhysBlk (bp.tailRing b ((bp.head b + (loc - bp.q b * L.K)) % (6 * L.K)) / L.K))
    (bp.tailRing b ((bp.head b + (loc - bp.q b * L.K)) % (6 * L.K)) % L.K)
  rw [hrep.bkt_head b hb] at hr2
  rw [htr_eq] at hr_tr
  rw [htp_eq] at hr_tp
  unfold toPhysTailProg
  framed_triple
  refine ⟨?_, rfl⟩
  have hloc' : bp.q b * bp.K + (loc - bp.q b * bp.K) = loc := by
    rw [← hK] at hnsl
    omega
  rw [← hloc', bp.toPhys_tailRing (hK ▸ not_lt.mp hnka)]
  simp only [BlockPoolState.physOfTail, ← hK, Nat.add_sub_cancel_left]

private theorem toPhysProg_framed_slab {w b loc : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (hb : b < L.M)
    (hloc : loc < bp.bktCount b) (hlt : loc < bp.q b * L.K) :
    Memory.FramedTriple w s₀
      (do let P0 ← rdSlabOfIdxProg (L, b * L.maxSlabs + loc / L.K)
          let eff ← effBlkProg (L, (P0, loc % L.K))
          pure (eff * L.K + loc % L.K)) 6 ∅ fun r t => r = bp.toPhys b loc ∧ t = s₀ := by
  have hK := hrep.K_eq
  have hsl_lt := (toPhysProg_bounds hrep hcv hb hloc).1 hlt
  have hrsl := ft_rdSlabOf hval hfr
    (BlockPoolLayout.slabOf_idx_lt hb (hrep.maxSlabs_eq ▸ hK ▸ hsl_lt.1))
  have hsl' := hrep.bkt_slabOf b hb (loc / L.K) ((Nat.div_lt_iff_lt_mul (hK ▸ hcv.K_pos)).mpr hlt)
  unfold BlockPoolLayout.rdSlabOf at hsl'
  rw [hsl'] at hrsl
  have heff := effBlkProg_framedTriple (w := w) hfr hrep (bp.slabOf b (loc / L.K)) (loc % L.K)
  framed_triple
  exact ⟨by
    unfold BlockPoolState.toPhys
    rw [ite_eq_left (hK ▸ hlt), hK], rfl⟩

/-- Read-only `FramedTriple` for `toPhysProg`. -/
theorem toPhysProg_framedTriple {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    {b loc : ℕ} (hb : b < L.M) (hloc : loc < bp.bktCount b) :
    Memory.FramedTriple w s₀ (toPhysProg (L, (b, loc))) 14 ∅ fun r t =>
      r = bp.toPhys b loc ∧ t = s₀ := by
  have hK := hrep.K_eq
  have htb_bd := toPhysProg_bounds hrep hcv hb hloc
  have hrq := hrep.bkt_q₀ b hb ▸ ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_base_lt hval hb)
  have hrc := hrep.bkt_actCode b hb ▸
    ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_idx_lt hval hb (by decide))
  have hra := ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 4) (by decide))
  unfold toPhysProg
  dsimp only
  refine (show Memory.FramedTriple w s₀ _ (2 + 12) ∅ _ from ?_).mono (by decide) fun _ _ h => h
  framed_triple_step
  refine show Memory.FramedTriple w s₀ _ 12 ∅ _ from
    Memory.FramedTriple.ite (fun hlt => (toPhysProg_framed_slab hval hfr hrep hcv hb hloc hlt).mono
      (by decide) fun _ _ h => h) fun hlt => ?_
  refine (show Memory.FramedTriple w s₀ _ (2 + 10) ∅ _ from ?_).mono (by decide) fun _ _ h => h
  framed_triple_step
  refine show Memory.FramedTriple w s₀ _ 10 ∅ _ from Memory.FramedTriple.ite (fun hka => ?_)
    fun hka => toPhysTailProg_framedTriple hval hfr hrep hcv hb hloc hlt
      (by simpa only [BlockPoolState.actCode, BlockPoolState.actCur, ← hK] using hka)
  have hka' : loc - bp.q b * L.K < bp.actCur b := by
    simpa only [BlockPoolState.actCode, BlockPoolState.actCur, ← hK] using hka
  have heff := effBlkProg_framedTriple (w := w) hfr hrep (bp.actBlk b) (loc - bp.q b * L.K)
  rw [hrep.bkt_actBlk b hb (htb_bd.2.1 hlt hka').1] at hra
  framed_triple
  exact ⟨by
    unfold BlockPoolState.toPhys
    rw [ite_eq_right (hK ▸ hlt), ite_eq_left (hK ▸ hka'), hK], rfl⟩

private theorem toPhysProg_realize_slab_act {w b loc : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m)
    (hcv : bp.CoreValid) (hb : b < L.M) (hloc : loc < bp.bktCount b) :
    Fits w loc ∧ Fits w (bp.q b * L.K) ∧
    (loc < bp.q b * L.K →
      b * L.maxSlabs + loc / L.K < L.M * L.maxSlabs ∧
      Fits w (b * L.maxSlabs + loc / L.K) ∧
      readPacked L.slabOfBase L.ptrBits L.w m (b * L.maxSlabs + loc / L.K) =
        bp.slabOf b (loc / L.K) ∧
      bp.effBlk (bp.slabOf b (loc / L.K)) (loc % L.K) * L.K + loc % L.K < 2 ^ w ∧
      bp.effBlk (bp.slabOf b (loc / L.K)) (loc % L.K) ≤
        bp.effBlk (bp.slabOf b (loc / L.K)) (loc % L.K) * L.K) ∧
    (¬(loc < bp.q b * L.K) → loc - bp.q b * L.K < bp.actCur b →
      bp.actCode b ≠ 0 ∧ Fits w (bp.actBlk b) ∧
      bp.effBlk (bp.actBlk b) (loc - bp.q b * L.K) * L.K + (loc - bp.q b * L.K) < 2 ^ w ∧
      bp.effBlk (bp.actBlk b) (loc - bp.q b * L.K) ≤
        bp.effBlk (bp.actBlk b) (loc - bp.q b * L.K) * L.K) := by
  have hb_bp : b < bp.M := hrep.M_eq.symm ▸ hb
  have hK := hrep.K_eq
  have hns_lt : bp.nSide < 2 ^ w := hval.hwEq ▸ hrep.nSide_fits
  have hbc_le := hrep.bktCount_le_nSide hcv hb
  have hq_le : bp.q b * bp.K ≤ bp.bktCount b := by
    unfold BlockPoolState.bktCount
    omega
  have htb_all := toPhysProg_bounds hrep hcv hb hloc
  refine ⟨Nat.lt_trans (Nat.lt_of_lt_of_le hloc hbc_le) hns_lt,
    hK ▸ (hq_le.trans hbc_le).trans_lt hns_lt, fun hsl_h => ?_, fun hnsl hka => ?_⟩
  · have hb1 := htb_all.1 hsl_h
    have hsb_lt := BlockPoolLayout.slabOf_idx_lt hb
      (hrep.maxSlabs_eq ▸ (hK ▸ hb1.1 : loc / L.K < bp.maxSlabs))
    have hsl_val := hrep.bkt_slabOf b hb _ ((Nat.div_lt_iff_lt_mul hval.K_pos).mpr hsl_h)
    unfold BlockPoolLayout.rdSlabOf at hsl_val
    exact ⟨hsb_lt, Nat.lt_trans hsb_lt hval.hfitSlabOf, hsl_val,
      hK ▸ Nat.lt_trans hb1.2 hns_lt, Nat.le_mul_of_pos_right _ hval.K_pos⟩
  · have hb2 := htb_all.2.1 hnsl hka
    have hactBlk_fit : Fits w (bp.actBlk b) := Nat.lt_trans
      ((hcv.act_fwd b hb_bp hb2.1).1.trans (hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)))
      hval.fits_maxBlks
    exact ⟨hb2.1, hactBlk_fit, hK ▸ Nat.lt_trans (by simpa only [← hK] using hb2.2) hns_lt,
      Nat.le_mul_of_pos_right _ hval.K_pos⟩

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
    obtain ⟨hhead_fit, hrk_lt, htb_lt2, htr_res, htp_eq, htb_fit, htb_w, heff_lt⟩ :=
      toPhysTail_ctx hval hrep hcv hb hloc hnsl hnka
    set k := loc - bp.q b * L.K
    set idx := (bp.head b + k) % (6 * L.K)
    set tb := bp.tailRing b idx
    dsimp only [tb, idx, k] at htr_res htp_eq ⊢
    simp only [client_simps, clientResult_effBlkProg hrep, hrep.bkt_head b hb, htr_res, htp_eq] at *
  all_goals first
    | exact hval | exact hval.fits_6K | exact hhead_fit | exact hrk_lt | exact htb_lt2
    | exact hrk_lt.trans hval.fits_tailRingCap | exact htb_lt2.trans hval.fits_tailRingCap
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by decide)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by decide)
    | exact ⟨hval, hfr, htb_fit, (Nat.mod_lt tb hval.K_pos).trans hval.fits_K⟩
    | (have := Nat.le_mul_of_pos_right (bp.effBlk (bp.tbPhysBlk (tb / L.K)) (tb % L.K)) hval.K_pos
       have := hval.realize_bounds
       have : 6 * L.M * L.K ≤ L.tailRingCap := Nat.le_add_right _ _
       have := Nat.le_add_right (b * (6 * L.K)) idx
       unfold Fits at *
       omega)

/-- Parameter-free `RealizesBounded .exact` certificate for `toPhysProg`. -/
theorem realizesBounded_toPhys :
    RealizesBounded .exact toPhysProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ))) (WordEncoding.encode (α := ℕ))
      ToPhysPre (fun _ _ => 0) := by
  realize [realizesBounded_rdBktMeta, realizesBounded_rdSlabOfIdx, realizesBounded_effBlk,
    realizesBounded_toPhysTail] cases ⟨L, ⟨b, loc⟩⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, hb, hloc⟩ := h
    have ⟨h_loc_f, h_qK_f, h_b1, h_b2⟩ := toPhysProg_realize_slab_act hval hrep hcv hb hloc
    have := hval.bounds_for_omega
    try simp only [client_simps, clientResult_effBlkProg hrep, hrep.bkt_q₀ b hb,
      hrep.bkt_actCode b hb, BlockPoolState.actCur_of_K hrep.K_eq] at *
    try unfold Fits at h_loc_f h_qK_f ⊢
  all_goals first
    | exact hval | exact h_qK_f | exact hval.K_pos.ne'
    | exact BlockPoolLayout.bktMeta_base_lt hval hb | exact BlockPoolLayout.bktMeta_base_fit hval hb
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | (by_cases hlt : loc < bp.q b * L.K
       · first
         | contradiction
         | (obtain ⟨_, hsb_fit, hsl_val, heff_lt, _⟩ := h_b1 hlt
            have hsb_f : Fits w (bp.slabOf b (loc / L.K)) := hsl_val ▸ hval.fits_readPacked_ptr
            simp only [hsl_val] at *
            try unfold Fits at hsb_f ⊢
            first | exact hsb_fit | exact heff_lt
                  | exact ⟨hval, hfr, hsb_f, (Nat.mod_le _ _).trans_lt h_loc_f⟩ | omega)
       · first
         | contradiction
         | (by_cases hka : loc - bp.q b * L.K < bp.actCur b
            · first
              | contradiction
              | (obtain ⟨hne0, hact_f, heff_lt, _⟩ := h_b2 hlt hka
                 try simp only [hrep.bkt_actBlk b hb hne0] at *
                 have h_kf : Fits w (loc - bp.q b * L.K) := (Nat.sub_le _ _).trans_lt h_loc_f
                 try unfold Fits at hact_f h_kf ⊢
                 first | exact heff_lt | exact ⟨hval, hfr, hact_f, h_kf⟩ | omega)
            · first
              | contradiction
              | exact ⟨bp, hval, hfr, hrep, hcv, hb, hloc, rfl, hlt, hka⟩))
    | omega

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
  have hft : Memory.FramedTriple w s₀ (initHdrProg L) 8 L.hdrReg fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧
      ∀ j < 8, t.mem (L.hdrBase + j) = if j = 2 then 1 else 0 := by
    unfold initHdrProg
    framed_triple
    refine ⟨rfl, rfl, fun j hj => ?_⟩
    interval_cases j
    all_goals simp
  exact (hft.wellFormed hwf).mono le_rfl fun _ _ ⟨⟨hr, hf, hh⟩, hwt⟩ => ⟨hr, hf, hwt, hh⟩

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
    have := BlockPoolLayout.bktMeta_idx_lt hval hb (j := 3) (by omega)
    have := Nat.le_add_right (L.bktStride * b) 3
    first
    | exact hval.hwEq ▸ Nat.two_pow_pos _ | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | exact (Nat.mul_le_mul_left L.bktStride hb.le).trans_lt hval.hfitBktMeta
    | (unfold Fits at *
       omega)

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
  have h4 :=
    ft_abs_wr (ft_wrBktMeta_abs hval hwt hfr_t (ilt 0 (by omega)) p0) rfl .rfl .rfl
      fun _ f1 hw1 g1 =>
    ft_abs_wr (ft_wrBktMeta_abs hval hw1 (f1 ▸ hfr_t) (ilt 1 (by omega)) p0) g1 .rfl .rfl
      fun _ f2 hw2 g2 =>
    ft_abs_wr (ft_wrBktMeta_abs hval hw2 (f2 ▸ f1 ▸ hfr_t) (ilt 2 (by omega)) p0) g2 .rfl .rfl
      fun _ f3 hw3 g3 =>
    ft_wr_on (ft_wrBktMeta_abs hval hw3 (f3 ▸ f2 ▸ f1 ▸ hfr_t) (ilt 3 (by omega)) p0) g3
  rw [show initBktBody (L, k) =
      (do (do wrBktMetaProg (L, (L.bktStride * k + 0, 0))
              wrBktMetaProg (L, (L.bktStride * k + 1, 0))
              wrBktMetaProg (L, (L.bktStride * k + 2, 0))
              wrBktMetaProg (L, (L.bktStride * k + 3, 0)))
          pure (k + 1)) by simp only [initBktBody, bind_assoc]]
  refine (Memory.FramedTriple.call (c₂ := 0) h4 .rfl fun _ t' ⟨_, ft', hwt', g'⟩ _ =>
    Memory.FramedTriple.pure ⟨rfl, ft'.trans f_t, hwt', fun b' hb' j hj => ?_,
      ho.trans (BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun b' _ s hs5 hs => ?_)⟩).mono
    (by decide) fun _ _ => id
  · have hidx := BlockPoolLayout.bktMeta_idx_lt hval (hb'.trans_le hk) (j := j) (by omega)
    rw [← L.abs_bktMeta hval hidx, g']
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb' with hlt | rfl
    · have hne : ∀ m < 4, L.bktStride * b' + j ≠ L.bktStride * k + m := fun m hm heq => by
        nlinarith [Nat.mul_le_mul_right L.bktStride hlt, hval.hbktStride]
      simp [by simpa using hne 0 (by decide), hne 1 (by decide), hne 2 (by decide),
        hne 3 (by decide), L.abs_bktMeta hval hidx, hdone b' hlt j hj]
    · interval_cases j
      all_goals simp
  · have hne := fun j hj => BlockPoolLayout.bktMeta_slot_ne_other (L := L) (b := k) (b' := b')
      (j := j) (by omega) hs5 hs
    rw [g']
    simp [by simpa using hne 0 (by decide), hne 1 (by decide), hne 2 (by decide),
      hne 3 (by decide)]

private theorem initBktLoop_spec {w : ℕ} {L : BlockPoolLayout} {s₁ : Memory.State}
    (hval : L.Valid w) (hw1 : Memory.WellFormed w s₁) (hfr1 : L.inFrontier s₁.frontier) :
    Realization.iterationSafe initBktBody
        (fun w' (L, b) s => L.Valid w' ∧ L.inFrontier s.frontier ∧ b < L.M) w L L.M 0 s₁ ∧
      Memory.FramedTriple w s₁ (Realization.iterate initBktBody L L.M 0) (16 * L.M)
        L.bktMetaReg fun _ t =>
        t.frontier = s₁.frontier ∧ Memory.WellFormed w t ∧
        (∀ b < L.M, ∀ j < 4, L.rdBktMeta t.mem (L.bktStride * b + j) = 0) ∧
        L.BktMetaOtherFrame s₁.mem t.mem := by
  refine Memory.FramedTriple.iterate (S := L.bktMetaReg) (c := 16)
    (safe := fun w' (L, b) s => L.Valid w' ∧ L.inFrontier s.frontier ∧ b < L.M)
    (d := L) (n := L.M) (a₀ := 0)
    (Q := fun _ t => t.frontier = s₁.frontier ∧ Memory.WellFormed w t ∧
      (∀ b < L.M, ∀ j < 4, L.rdBktMeta t.mem (L.bktStride * b + j) = 0) ∧
      L.BktMetaOtherFrame s₁.mem t.mem)
    (fun k b t => b = k ∧ t.frontier = s₁.frontier ∧ Memory.WellFormed w t ∧
      (∀ b' < k, ∀ j < 4, L.rdBktMeta t.mem (L.bktStride * b' + j) = 0) ∧
      L.BktMetaOtherFrame s₁.mem t.mem)
    ⟨rfl, rfl, hw1, fun _ h => absurd h (Nat.not_lt_zero _),
      BlockPoolLayout.BktMetaOtherFrame.refl L s₁.mem⟩
    (fun k hk b t ⟨hb, f_t, hwt, hdone, ho⟩ _ => by
      subst b
      exact ⟨⟨hval, f_t ▸ hfr1, hk⟩,
        initBktBody_framedTriple hval f_t (f_t ▸ hfr1) hwt hk hdone ho⟩)
    (fun _ t ⟨_, ft, hwt, hdone, ho⟩ _ => ⟨ft, hwt, hdone, ho⟩)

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
  have hmb : 0 < 4 * L.maxBlks ∧ 2 < 4 * L.maxBlks :=
    ⟨by linarith [hval.hmaxBlksPos], by linarith [hval.hmaxBlksPos]⟩
  obtain ⟨hsub1, hsub2, _, hsub4, hsub5, _⟩ := L.reg_sub_fp
  unfold initMetaProg
  refine (Memory.FramedTriple.call (c₂ := 16 * L.M + 12)
    (initHdrProg_framedTriple hwf hval hfr) hsub1 fun _ s₁ ⟨_, f1, hw1, hh1⟩ hm1 => ?_).mono
    (by omega) fun _ _ => id
  have hfr1 : L.inFrontier s₁.frontier := f1 ▸ hfr
  refine Memory.FramedTriple.call (c₂ := 12) (initBktLoop_spec hval hw1 hfr1).2 hsub2
    fun _ s₂ ⟨f2, hw2, hbm, ho2⟩ hm2 => ?_
  have hfr2 : L.inFrontier s₂.frontier := f2 ▸ hfr1
  have h3 :=
    ft_abs_wr (ft_wrBlk_abs hval hw2 hfr2 hmb.1 hp0) rfl hsub5 .rfl fun _ f3 hw3 g3 =>
    ft_abs_wr (ft_wrBlk_abs hval hw3 (f3 ▸ hfr2) hmb.2 hp0) g3 hsub5 hsub4 fun _ f4 hw4 g4 =>
    ft_wr_on (ft_wrTailRing_abs hval hw4 (f4 ▸ f3 ▸ hfr2) htr hp0) g4
  refine h3.mono (by decide) fun _ t ⟨_, ft, hwt, gt⟩ =>
    ⟨hwt, ft.trans (f2.trans f1), BlockPoolRep.of_empty_fields hval
      (fun j hj => L.hdr_eq_of_abs hval hwt hj (by
        rw [gt]
        simpa [L.abs_hdr hval hj (hval.hwEq ▸ hw2.mem_fits _)] using
          (hdr_eq_of_modifies_disj hfr1 hj hd.1.1.symm hm2).trans (hh1 j hj)))
      (fun b hb j hj => by
        have hidx := BlockPoolLayout.bktMeta_idx_lt hval hb (j := j) (by omega)
        rw [← L.abs_bktMeta hval hidx, gt]
        simp [L.abs_bktMeta hval hidx, hbm b hb j hj])
      (by rw [← L.abs_blk hval hmb.1, gt]
          simp)
      (by rw [← L.abs_blk hval hmb.2, gt]
          simp)
      (by rw [← L.abs_tailRing hval htr, gt]
          simp),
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
    have := hval.hM
    have := hval.realize_bounds
    have hhd_r := framedTriple_iff_realization.mp (initHdrProg_framedTriple hmem hval hfr)
    have hfr1 := hhd_r.2.2.2.2.1 ▸ hfr
    first
    | exact hval | exact hfr | exact hval.hwEq ▸ Nat.two_pow_pos _
    | exact (initBktLoop_spec hval hhd_r.2.2.2.2.2.1 hfr1).1
    | exact (by linarith [hval.hmaxBlksPos] : 0 < 4 * d.maxBlks)
    | exact (by linarith [hval.hmaxBlksPos] : 2 < 4 * d.maxBlks)
    | exact (BlockPoolLayout.tb_idx_lt (tb := 0) (Nat.mul_pos (by decide) hval.hM)).2
    | (unfold BlockPoolLayout.tailRingCap Fits at *
       omega)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
