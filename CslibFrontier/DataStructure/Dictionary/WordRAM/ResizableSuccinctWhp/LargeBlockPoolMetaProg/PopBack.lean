/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Realization.Basic
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Append
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Layout
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolMetaProg.Queries
public import CslibFrontier.DataStructure.Memory.TripleFrame
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop

/-!
# Pop-Back Metadata Programs for `BlockPoolState`

Implements the two-stage pop-back metadata transition (`prepPopBktBackMetaProg` and
`commitPopBktBackMetaProg`) over `BlockPoolLayout`, together with `Memory.FramedTriple`
specifications (preserving `BktMetaOtherFrame`) and parameter-free `RealizesBounded .exact`
(`work = 0`) certificates.

## Main definitions & results

- `swapTailCoordsProg`, `swapTailCoordsProg_framedTriple`, `realizesBounded_swapTailCoords`:
  swap two live tail coordinates in `tailRingReg` / `tailOwnerReg` (`cost ≤ 44`).
- `freeTbProg`, `freeTbProg_framedTriple`, `realizesBounded_freeTb`: push a tail-block ID
  back onto `freeTbStack` (`cost ≤ 6`).
- `prepPopBktBackMetaProg`: compiles `BlockPoolState.prepPopBktBack` (`cost ≤ 56`).
- `memoryCost_prepPopBktBackMetaProg`: unconditional lower bound `1 ≤ memoryCost`.
- `PrepPopBktBackMetaPre`: safety precondition for `prepPopBktBackMetaProg` realization.
- `prepPopBktBackMetaProg_framedTriple`: `Memory.FramedTriple` preserving `BktMetaOtherFrame`.
- `realizesBounded_prepPopBktBackMeta`: parameter-free `RealizesBounded .exact` certificate.
- `commitPopBktBackMetaProg`: compiles `BlockPoolState.commitPopBktBack` (`cost ≤ 32`).
- `CommitPopBktBackMetaPre`: safety precondition for `commitPopBktBackMetaProg` realization.
- `commitPopBktBackMetaProg_framedTriple`: `Memory.FramedTriple` preserving `BktMetaOtherFrame`.
- `realizesBounded_commitPopBktBackMeta`: parameter-free `RealizesBounded .exact` certificate.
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
  inFrontier_bounds BktMetaOtherFrame rdBktMeta rdBlkMeta1 rdTbPhysBlk rdUnresStack)
open BlockPoolState (hdrVal bktMetaVal commitPopBktBack freeTb unresRemoveAt actCur_of_eq
  popTopCoord rem physOfTail bFull)
open BlockPoolCell (updIf)
open scoped BlockPoolCell

/-- Read both tail coordinates and owner entries before swapping `(t₁, t₂)`. -/
@[expose] def swapTailReadProg :
    BlockPoolLayout × (ℕ × ℕ) → Memory.Prog (ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ)))))
  | (L, (t₁, t₂)) => do
    let b₁ ← rdTailOwnerProg (L, 2 * t₁)
    let rk₁ ← rdTailOwnerProg (L, 2 * t₁ + 1)
    let b₂ ← rdTailOwnerProg (L, 2 * t₂)
    let rk₂ ← rdTailOwnerProg (L, 2 * t₂ + 1)
    let P₁ ← rdTailRingIdxProg (L, 6 * L.M * L.K + 2 * (t₁ / L.K) + 1)
    let P₂ ← rdTailRingIdxProg (L, 6 * L.M * L.K + 2 * (t₂ / L.K) + 1)
    let ep₁ ← effBlkProg (L, (P₁, t₁ % L.K))
    let ep₂ ← effBlkProg (L, (P₂, t₂ % L.K))
    pure (b₁, (rk₁, (b₂, (rk₂, (ep₁ * L.K + t₁ % L.K, ep₂ * L.K + t₂ % L.K)))))

/-- Swap two live tail-slot coordinates `(t₁, t₂)` in `tailRingReg` and `tailOwnerReg`. -/
@[expose] def swapTailCoordsProg : BlockPoolLayout × (ℕ × ℕ) → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, (t₁, t₂)) => do
    if t₁ = t₂ then
      pure (0, (0, 0))
    else
      let (b₁, (rk₁, (b₂, (rk₂, ps)))) ← swapTailReadProg (L, (t₁, t₂))
      bindTailSlotProg (L, (b₁, (rk₁, t₂)))
      bindTailSlotProg (L, (b₂, (rk₂, t₁)))
      pure (1, ps)

private structure LiveTailInfo (L : BlockPoolLayout) (bp : BlockPoolState) (m : ℕ → ℕ)
    (w t : ℕ) : Prop where
  t_lt : t < 8 * L.M * L.K
  b_lt : bp.tailOwnerBkt t < L.M
  rk_lt : bp.tailOwnerRing t < 6 * L.K
  tob : readPacked L.tailOwnerBase L.ptrBits L.w m (2 * t) = bp.tailOwnerBkt t
  tor : readPacked L.tailOwnerBase L.ptrBits L.w m (2 * t + 1) = bp.tailOwnerRing t
  tb : readPacked L.tailRingBase L.ptrBits L.w m (6 * L.M * L.K + 2 * (t / L.K) + 1) =
    bp.tbPhysBlk (t / bp.K)
  idx_lt : 6 * L.M * L.K + 2 * (t / L.K) + 1 < L.tailRingCap
  p_fit : Fits w (bp.tbPhysBlk (t / bp.K))
  eff_fit : Fits w (bp.effBlk (bp.tbPhysBlk (t / bp.K)) (t % L.K) * L.K + t % L.K)

private theorem liveTail_coords_aux {w t : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hcv : bp.CoreValid)
    (ht : bp.LiveTail t) : LiveTailInfo L bp m w t := by
  have ⟨b, hb, k, hk1, hk2, htr⟩ := ht
  have htf := hcv.tail_fwd b hb k hk1 hk2
  dsimp only at htf
  rw [htr] at htf
  have htb_p0 := hrep.tbPhysBlk _ htf.2.1 (htf.2.2.2.1.imp And.left (·.2.1))
  rw [BlockPoolLayout.rdTbPhysBlk, htf.2.2.1] at htb_p0
  have ht_lt : t < 8 * L.M * L.K := hrep.M_eq ▸ hrep.K_eq ▸ htf.1
  exact ⟨ht_lt, hrep.M_eq ▸ htf.2.2.2.2.1 ▸ hb,
    hrep.K_eq ▸ htf.2.2.2.2.2 ▸ Nat.mod_lt _ (Nat.mul_pos (by decide) hcv.K_pos),
    hrep.tailOwnerBkt t ht, hrep.tailOwnerRing t ht, by simpa only [← hrep.K_eq] using htb_p0,
    (BlockPoolLayout.tb_idx_lt ((Nat.div_lt_iff_lt_mul hval.K_pos).mpr ht_lt)).2,
    (htf.2.1.trans_lt (hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt))).trans hval.fits_maxBlks,
    by simpa only [Fits, physOfTail, hrep.K_eq] using
      (show bp.physOfTail t < bp.nSide from by
        simpa only [bp.toPhys_tailRing hk1, htr] using
          hcv.toPhys_lt hb (Nat.add_lt_add_left hk2 _)).trans (hval.hwEq ▸ hrep.nSide_fits)⟩

@[local simp] private abbrev swapTailUpd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (b₁ rk₁ b₂ rk₂ t₁ t₂ : ℕ) : BlockPoolCell → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update g₀
      (.tailRing (b₁ * (6 * L.K) + rk₁)) t₂)
      (.tailOwner (2 * t₂)) b₁)
      (.tailOwner (2 * t₂ + 1)) rk₁)
    (.tailRing (b₂ * (6 * L.K) + rk₂)) t₁)
    (.tailOwner (2 * t₁)) b₂)
    (.tailOwner (2 * t₁ + 1)) rk₂

private theorem swapTail_rep_of_abs {w t₁ t₂ : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hwt : Memory.WellFormed w t) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (ht₁ : bp.LiveTail t₁) (ht₂ : bp.LiveTail t₂) (hne : t₁ ≠ t₂)
    (hb₁ : bp.tailOwnerBkt t₁ < L.M) (hrk₁ : bp.tailOwnerRing t₁ < 6 * L.K)
    (hb₂ : bp.tailOwnerBkt t₂ < L.M) (hrk₂ : bp.tailOwnerRing t₂ < 6 * L.K)
    (habs : (L.packedLayout hval).abs t.mem =
      swapTailUpd L ((L.packedLayout hval).abs s₀.mem) (bp.tailOwnerBkt t₁) (bp.tailOwnerRing t₁)
        (bp.tailOwnerBkt t₂) (bp.tailOwnerRing t₂) t₁ t₂) :
    BlockPoolRep L (bp.swapTailCoords t₁ t₂).1 t.mem := by
  have huf := bp.swapTailCoords_unchanged t₁ t₂
  obtain ⟨hcv', htr_live, hob', hor'⟩ := hcv.swapTailCoords_coreValid ht₁ ht₂
  have a₀ := hrep.to_absRep hval hwf₀ hcv
  have hbf : (bp.swapTailCoords t₁ t₂).1.bFull = bp.bFull := congrArg₂ Nat.div huf.nSide huf.K
  have hlive : ∀ x, (bp.swapTailCoords t₁ t₂).1.LiveTail x → x ≠ t₁ → x ≠ t₂ → bp.LiveTail x :=
    fun x ⟨b, hb, k, hk1, hk2, htr_x⟩ hx1 hx2 => by
      have hk1' := BlockPoolState.actCur_of_eq huf.K (congrFun huf.actCode b) ▸ hk1
      have hr_eq := htr_live b (huf.M ▸ hb) k hk1' (huf.r ▸ hk2)
      rw [huf.K, huf.head] at htr_x
      rw [htr_x, Equiv.swap_apply_def] at hr_eq
      exact ⟨b, huf.M ▸ hb, k, hk1', huf.r ▸ hk2, by grind⟩
  refine BlockPoolRep.of_absRep hval hwt hcv' (huf.M.trans hrep.M_eq) (huf.K.trans hrep.K_eq)
    (huf.maxSlabs.trans hrep.maxSlabs_eq) (huf.nSide ▸ hrep.nSide_lt) (habs ▸ ?_)
  refine
    { hdr := fun j hj => by
        simpa [hdrVal, huf.nSide, huf.unresLen, huf.tbHighWater, huf.freeTbTop, huf.topSwapAct,
          huf.topSwapSrc, huf.topSwapDst, huf.topSwapCur] using a₀.hdr j hj
      bktMeta := fun b hb j hj h4 => by
        simpa [bktMetaVal, huf.q, huf.r, huf.head, huf.actCode, huf.actBlk] using
          a₀.bktMeta b hb j hj (huf.actCode ▸ h4)
      bkt_slabOf := fun b hb vp hvp => by
        simpa [huf.slabOf] using a₀.bkt_slabOf b hb vp (huf.q ▸ hvp)
      bkt_tailRing := fun b hb k hk1 hk2 => by
        have hrk_lt := Nat.mod_lt (bp.head b + k) (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
        have hk1' := actCur_of_eq huf.K (congrFun huf.actCode b) ▸ hk1
        have := hcv.tail_fwd b (hrep.M_eq ▸ hb) k hk1' (huf.r ▸ hk2)
        have := And.intro (hcv.liveTail_owner_ring_eq ht₁) (hcv.liveTail_owner_ring_eq ht₂)
        have := fun h => tailRing_slot_inj (b₁ := b) (b₂ := bp.tailOwnerBkt t₁) hrk_lt hrk₁ h
        have := fun h => tailRing_slot_inj (b₁ := b) (b₂ := bp.tailOwnerBkt t₂) hrk_lt hrk₂ h
        have := a₀.bkt_tailRing b hb k hk1' (huf.r ▸ hk2)
        rw [huf.head, ← hrep.K_eq, htr_live b (hrep.M_eq ▸ hb) k hk1' (huf.r ▸ hk2),
          Equiv.swap_apply_def]
        dsimp only [swapTailUpd]
        simp only [update_apply]
        grind [hrep.K_eq]
      blkTag := fun P hP => by simpa [huf.blkTag] using a₀.blkTag P (hbf ▸ hP)
      blkMeta1 := fun P hP => by simpa [huf.blkMeta1] using a₀.blkMeta1 P (hbf ▸ hP)
      blkMeta2 := fun P hP => by simpa [huf.blkMeta2] using a₀.blkMeta2 P (hbf ▸ hP)
      unresStack := fun i hi => by simpa [huf.unresStack] using a₀.unresStack i (huf.unresLen ▸ hi)
      freeTbStack := fun i hi => by
        simpa [huf.freeTbStack, tailRing_slot_ne_tb (i := 2 * i) hb₁ hrk₁,
          tailRing_slot_ne_tb (i := 2 * i) hb₂ hrk₂] using a₀.freeTbStack i (huf.freeTbTop ▸ hi)
      tbPhysBlk := fun P hP ht => by
        simpa [huf.blkMeta2, huf.tbPhysBlk, Nat.add_assoc,
          tailRing_slot_ne_tb (i := 2 * bp.blkMeta2 P + 1) hb₁ hrk₁,
          tailRing_slot_ne_tb (i := 2 * bp.blkMeta2 P + 1) hb₂ hrk₂] using
          a₀.tbPhysBlk P (hbf ▸ hP) (huf.blkTag ▸ ht)
      tailOwnerBkt := ?_, tailOwnerRing := ?_ }
  all_goals
    intro x hx
    have := fun h1 h2 =>
      And.intro (a₀.tailOwnerBkt x (hlive x hx h1 h2)) (a₀.tailOwnerRing x (hlive x hx h1 h2))
    try rw [hob']
    try rw [hor']
    rw [Equiv.swap_apply_def]
    dsimp only [swapTailUpd]
    simp only [update_apply]
    grind

private theorem swapTailRead_ft {w t₁ t₂ : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (ht₁ : bp.LiveTail t₁) (ht₂ : bp.LiveTail t₂) :
    Memory.FramedTriple w s₀ (swapTailReadProg (L, (t₁, t₂))) 20 ∅ fun r t =>
      r = (bp.tailOwnerBkt t₁, (bp.tailOwnerRing t₁, (bp.tailOwnerBkt t₂, (bp.tailOwnerRing t₂,
        (bp.physOfTail t₁, bp.physOfTail t₂))))) ∧ t = s₀ := by
  obtain ⟨ht1, _, _, htob1, htor1, htb1, hidx1, _, _⟩ := liveTail_coords_aux hval hrep hcv ht₁
  obtain ⟨ht2, _, _, htob2, htor2, htb2, hidx2, _, _⟩ := liveTail_coords_aux hval hrep hcv ht₂
  have r1 := htob1 ▸ ft_rdTailOwner hval hfr (BlockPoolLayout.tailOwner_idx_lt ht1).1
  have r2 := htor1 ▸ ft_rdTailOwner hval hfr (BlockPoolLayout.tailOwner_idx_lt ht1).2
  have r3 := htob2 ▸ ft_rdTailOwner hval hfr (BlockPoolLayout.tailOwner_idx_lt ht2).1
  have r4 := htor2 ▸ ft_rdTailOwner hval hfr (BlockPoolLayout.tailOwner_idx_lt ht2).2
  have r5 := htb1 ▸ ft_rdTailRing hval hfr hidx1
  have r6 := htb2 ▸ ft_rdTailRing hval hfr hidx2
  have he1 := effBlkProg_framedTriple (w := w) hfr hrep (bp.tbPhysBlk (t₁ / bp.K)) (t₁ % L.K)
  have he2 := effBlkProg_framedTriple (w := w) hfr hrep (bp.tbPhysBlk (t₂ / bp.K)) (t₂ % L.K)
  unfold swapTailReadProg
  framed_triple
  exact ⟨by simp only [BlockPoolState.physOfTail, ← hrep.K_eq], rfl⟩

/-- `FramedTriple` specification for `swapTailCoordsProg` (`cost ≤ 44`). -/
theorem swapTailCoordsProg_framedTriple {w t₁ t₂ : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w)
    (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid) (ht₁ : bp.LiveTail t₁)
    (ht₂ : bp.LiveTail t₂) :
    Memory.FramedTriple w s₀ (swapTailCoordsProg (L, (t₁, t₂))) 44
      (L.tailRingReg ∪ L.tailOwnerReg) fun r t =>
      r = encOptSwap (bp.swapTailCoords t₁ t₂).2 ∧ t.frontier = s₀.frontier ∧
      Memory.WellFormed w t ∧ BlockPoolRep L (bp.swapTailCoords t₁ t₂).1 t.mem := by
  have c1 := liveTail_coords_aux hval hrep hcv ht₁
  have c2 := liveTail_coords_aux hval hrep hcv ht₂
  unfold swapTailCoordsProg
  by_cases heq : t₁ = t₂
  · subst heq
    rw [bp.swapTailCoords_self]
    framed_triple
  · rw [bp.swapTailCoords_snd, ite_eq_right heq]
    have hrd := swapTailRead_ft hval hfr hrep hcv ht₁ ht₂
    obtain ⟨_, s1, -, -, hb1, -, _, f1, hw1, g1⟩ :=
      (bindTailSlotProg_framedTriple_abs hval hwf hfr c1.b_lt c1.rk_lt c2.t_lt).exists_eq
    obtain ⟨_, t, -, -, hb2, -, _, ft, hwt, g2⟩ :=
      (bindTailSlotProg_framedTriple_abs hval hw1 (f1 ▸ hfr) c2.b_lt c2.rk_lt c1.t_lt).exists_eq
    framed_triple [heq]
    exact ⟨rfl, ft.trans f1, hwt,
      swapTail_rep_of_abs hval hwf hwt hrep hcv ht₁ ht₂ heq c1.b_lt c1.rk_lt c2.b_lt c2.rk_lt
        (g2.trans (by rw [g1]))⟩

private theorem realizesBounded_swapTailRead :
    RealizesBounded .exact swapTailReadProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × (ℕ × (ℕ × (ℕ × ℕ))))))
      (fun w (L, (t₁, t₂)) s =>
        ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
          bp.CoreValid ∧ bp.LiveTail t₁ ∧ bp.LiveTail t₂)
      (fun _ _ => 0) := by
  realize [realizesBounded_rdTailOwner, realizesBounded_rdTailRingIdx,
    realizesBounded_effBlk] cases ⟨L, ⟨t₁, t₂⟩⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, ht₁, ht₂⟩ := h
    obtain ⟨ht1, _, _, _, _, htb1, hidx1, hp1, heff1⟩ := liveTail_coords_aux hval hrep hcv ht₁
    obtain ⟨ht2, _, _, _, _, htb2, hidx2, hp2, heff2⟩ := liveTail_coords_aux hval hrep hcv ht₂
    have := BlockPoolLayout.tailOwner_idx_lt ht1
    have := BlockPoolLayout.tailOwner_idx_lt ht2
    have := hval.realize_bounds
    have := Nat.mod_lt t₁ hval.K_pos
    have := Nat.mod_lt t₂ hval.K_pos
    have := Nat.div_le_self t₁ L.K
    have := Nat.div_le_self t₂ L.K
    have := Nat.le_mul_of_pos_right (bp.effBlk (bp.tbPhysBlk (t₁ / bp.K)) (t₁ % L.K)) hval.K_pos
    have := Nat.le_mul_of_pos_right (bp.effBlk (bp.tbPhysBlk (t₂ / bp.K)) (t₂ % L.K)) hval.K_pos
    simp only [client_simps, clientResult_effBlkProg hrep, htb1, htb2] at *
    first
    | exact hval | exact hidx1 | exact hidx2 | exact heff1 | exact heff2
    | exact ⟨hval, hfr, hp1, (Nat.mod_lt _ hval.K_pos).trans hval.fits_K⟩
    | exact ⟨hval, hfr, hp2, (Nat.mod_lt _ hval.K_pos).trans hval.fits_K⟩
    | fits | omega

/-- Bounded realization for `swapTailCoordsProg`. -/
theorem realizesBounded_swapTailCoords :
    RealizesBounded .exact swapTailCoordsProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w (L, (t₁, t₂)) s =>
        ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
          bp.CoreValid ∧ bp.LiveTail t₁ ∧ bp.LiveTail t₂)
      (fun _ _ => 0) := by
  realize [realizesBounded_swapTailRead, realizesBounded_bindTailSlot] cases ⟨L, ⟨t₁, t₂⟩⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hcv, ht₁, ht₂⟩ := h
    obtain ⟨ht1, hb1, hrk1, _, _, _, _, _, heff1⟩ := liveTail_coords_aux hval hrep hcv ht₁
    obtain ⟨ht2, hb2, hrk2, _, _, _, _, _, heff2⟩ := liveTail_coords_aux hval hrep hcv ht₂
    have hres := (framedTriple_iff_realization.mp
      (swapTailRead_ft hval hfr hrep hcv ht₁ ht₂)).2.2.2.1
    simp only [hres, BlockPoolState.physOfTail, hrep.K_eq] at *
  all_goals first
    | exact hval | exact hval.arith_bounds.2.2.2.2.2.2.2
    | (have := hval.realize_bounds
       omega)

/-- Remove index `idx` from `unresStack` via swap-with-last (`cost ≤ 14`). -/
@[expose] def unresRemoveAtProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, idx) => do
    let ulen ← Memory.read (L.hdrBase + 1)
    let lastIdx := ulen - 1
    let P_last ← rdBlkArrProg (L, 4 * lastIdx + 3)
    Memory.write (L.hdrBase + 1) lastIdx
    wrBlkArrProg (L, (4 * idx + 3, P_last))
    if idx < lastIdx then
      wrBlkArrProg (L, (4 * P_last + 1, idx))
    else
      pure ()

/-- `AbsPost` framed triple (`cost ≤ 14`, `L.hdrReg ∪ L.blkReg`) for `unresRemoveAtProg`. -/
theorem unresRemoveAtProg_framedTriple_abs {w idx : ℕ} {L : BlockPoolLayout}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier)
    (hu_le : s₀.mem (L.hdrBase + 1) ≤ L.maxBlks) (hidx : idx < s₀.mem (L.hdrBase + 1))
    (hPl : L.rdUnresStack s₀.mem (s₀.mem (L.hdrBase + 1) - 1) < L.maxBlks) :
    let lastIdx := s₀.mem (L.hdrBase + 1) - 1
    let P_last := L.rdUnresStack s₀.mem lastIdx
    let g₂ := Function.update (Function.update ((L.packedLayout hval).abs s₀.mem)
      (.hdr 1) lastIdx) (.blk (4 * idx + 3)) P_last
    Memory.FramedTriple w s₀ (unresRemoveAtProg (L, idx)) 14 (L.hdrReg ∪ L.blkReg)
      (AbsPost L hval s₀
        (if idx < lastIdx then Function.update g₂ (.blk (4 * P_last + 1)) idx else g₂)) := by
  have hb_hdr := (inFrontier_bounds hfr).1
  unfold rdUnresStack at hPl
  unfold unresRemoveAtProg
  framed_triple_step
  refine FramedTriple.call_eq (c₂ := 11) (ft_rdBlk hval hfr (by omega)) (Set.empty_subset _)
    ((ft_abs_wr (c₂ := 8) (ft_wrHdr_abs hval hwf hfr (j := 1) (by decide)
        (lt_trans (by omega) hval.fits_maxBlks)) rfl Set.subset_union_left .rfl fun _ f₁ hw₁ g₁ =>
      ft_abs_wr (c₂ := 4) (ft_wrBlk_abs hval hw₁ (f₁ ▸ hfr) (by omega)
          (hPl.trans_le (ptr_bounds hval).2.2.2.2.2.2.1)) g₁ Set.subset_union_right .rfl
        fun _ f₂ hw₂ g₂ =>
        FramedTriple.ite
          (fun hlt => (ite_eq_left hlt).symm ▸ (ft_wr_on (ft_wrBlk_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr)
            (by omega) ((hidx.trans_le hu_le).trans_le (ptr_bounds hval).2.2.2.2.2.2.1))
            g₂).frame_mono Set.subset_union_right)
          (fun hnl => (ite_eq_right hnl).symm ▸
            (FramedTriple.pure ⟨rfl, rfl, hw₂, g₂⟩).mono (Nat.zero_le _) fun _ _ => id)).mono
      (by decide) fun _ _ => id)

/-- Parameter-free `RealizesBounded .exact` certificate for `unresRemoveAtProg`. -/
theorem realizesBounded_unresRemoveAt :
    RealizesBounded .exact unresRemoveAtProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, idx) s => L.Valid w ∧ L.inFrontier s.frontier ∧ 0 < s.mem (L.hdrBase + 1) ∧
        s.mem (L.hdrBase + 1) ≤ L.maxBlks ∧ idx < s.mem (L.hdrBase + 1) ∧
        L.rdUnresStack s.mem (s.mem (L.hdrBase + 1) - 1) < L.maxBlks) (fun _ _ => 0) := by
  realize [realizesBounded_rdBlkArr, realizesBounded_wrBlkArr] cases ⟨L, idx⟩
  all_goals
    obtain ⟨hval, hfr, hu0, hu_le, hidx, hPl⟩ := h
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have := hval.realize_bounds
    have : Fits w (L.rdUnresStack s.mem (s.mem (L.hdrBase + 1) - 1)) := hPl.trans hval.fits_maxBlks
    simp only [client_simps, BlockPoolLayout.rdUnresStack] at *
    first | fits | omega

/-- Push tail-block ID `tb` back onto `freeTbStack` (`cost ≤ 6`). -/
@[expose] def freeTbProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, tb) => do
    let ft ← Memory.read (L.hdrBase + 3)
    wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * ft, tb))
    Memory.write (L.hdrBase + 3) (ft + 1)

/-- `AbsPost` framed triple (`cost ≤ 6`, `L.hdrReg ∪ L.tailRingReg`) for `freeTbProg`. -/
theorem freeTbProg_framedTriple_abs {w tb : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (htb : tb < 8 * L.M) (hft : s₀.mem (L.hdrBase + 3) < 8 * L.M) :
    let ft := s₀.mem (L.hdrBase + 3)
    Memory.FramedTriple w s₀ (freeTbProg (L, tb)) 6 (L.hdrReg ∪ L.tailRingReg)
      (AbsPost L hval s₀
        (Function.update (Function.update ((L.packedLayout hval).abs s₀.mem)
          (.tailRing (6 * L.M * L.K + 2 * ft)) tb) (.hdr 3) (ft + 1))) := by
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  unfold freeTbProg
  refine Memory.FramedTriple.read_bind (c := 5) (by omega) ?_
  exact ft_abs_wr (ft_wrTailRing_abs hval hwf hfr (BlockPoolLayout.tb_idx_lt hft).1
      (htb.trans_le (ptr_bounds hval).2.2.2.1)) rfl Set.subset_union_right Set.subset_union_left
    fun _ f₁ hw₁ g₁ =>
    ft_wr_on (ft_wrHdr_abs hval hw₁ (f₁ ▸ hfr) (j := 3) (by decide)
      (by
        have := hval.realize_bounds
        fits)) g₁

/-- `FramedTriple` specification for `freeTbProg` (`cost ≤ 6`). -/
theorem freeTbProg_framedTriple {w tb : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (htb : tb < 8 * L.M) (hft : s₀.mem (L.hdrBase + 3) < 8 * L.M) :
    let ft := s₀.mem (L.hdrBase + 3)
    Memory.FramedTriple w s₀ (freeTbProg (L, tb)) 6 (L.hdrReg ∪ L.tailRingReg) fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      t.mem (L.hdrBase + 3) = ft + 1 ∧
      (∀ j < 8, j ≠ 3 → t.mem (L.hdrBase + j) = s₀.mem (L.hdrBase + j)) ∧
      L.rdFreeTbStack t.mem ft = tb ∧
      (∀ i < 8 * L.M, i ≠ ft → L.rdFreeTbStack t.mem i = L.rdFreeTbStack s₀.mem i) ∧
      (∀ b < L.M, ∀ rk < 6 * L.K, L.rdTailRing t.mem b rk = L.rdTailRing s₀.mem b rk) ∧
      (∀ tb' < 8 * L.M, L.rdTbPhysBlk t.mem tb' = L.rdTbPhysBlk s₀.mem tb') :=
  (freeTbProg_framedTriple_abs hval hwf hfr htb hft).mono le_rfl fun _ t ⟨hr, fr, hwt, habs⟩ =>
    let htr {ix} (hix : ix < L.tailRingCap)
        (hne : ix ≠ 6 * L.M * L.K + 2 * s₀.mem (L.hdrBase + 3)) :
        readPacked L.tailRingBase L.ptrBits L.w t.mem ix =
          readPacked L.tailRingBase L.ptrBits L.w s₀.mem ix :=
      (L.abs_tailRing (m := t.mem) hval hix).symm.trans
        (by simp [habs, hne, L.abs_tailRing (m := s₀.mem) hval hix])
    ⟨hr, fr, hwt, L.hdr_eq_of_abs hval hwt (by decide) (by rw [habs, update_self]),
      fun j hj hne => L.hdr_eq_of_abs hval hwt hj
        (by simp [habs, hne, L.abs_hdr hval hj (hval.hwEq ▸ hwf.mem_fits _)]),
      (L.abs_tailRing (m := t.mem) hval (tb_idx_lt hft).1).symm.trans (by simp [habs]),
      fun i hi _ => htr (tb_idx_lt hi).1 (by omega),
      fun b hb rk hrk => htr (tailRing_idx_lt hb hrk) (tailRing_slot_ne_tb hb hrk).symm,
      fun tb' htb' => htr (tb_idx_lt htb').2 (by omega)⟩

/-- Bounded realization for `freeTbProg`. -/
theorem realizesBounded_freeTb :
    RealizesBounded .exact freeTbProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, tb) s => L.Valid w ∧ L.inFrontier s.frontier ∧ tb < 8 * L.M ∧
        s.mem (L.hdrBase + 3) < 8 * L.M) (fun _ _ => 0) := by
  realize [realizesBounded_wrTailRingIdx] cases ⟨L, tb⟩
  all_goals
    obtain ⟨hval, hfr, htb, hft⟩ := h
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have := hval.realize_bounds
    have := (BlockPoolLayout.tb_idx_lt hft).1
    first | fits | omega

/-- Read the global tail-slot coordinate to swap with the bucket-back coordinate. -/
@[expose] def prepPopT2Prog : BlockPoolLayout × ℕ → Memory.Prog ℕ
  | (L, nSide) =>
    let bFull := nSide / L.K
    let rem := nSide % L.K
    if 0 < rem then do
      let tb ← rdBlkArrProg (L, 4 * bFull + 2)
      pure (tb * L.K + (rem - 1))
    else do
      let tb ← rdBlkArrProg (L, 4 * (bFull - 1) + 2)
      pure (tb * L.K + (L.K - 1))

/-- Compile `bp.prepPopBktBack b` into Word-RAM metadata operations (`cost ≤ 56`). -/
@[expose] def prepPopBktBackMetaProg : BlockPoolLayout × ℕ → Memory.Prog (ℕ × (ℕ × ℕ))
  | (L, b) => do
    let nSide ← Memory.read (L.hdrBase + 0)
    let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
    let hd_b ← rdBktMetaProg (L, L.bktStride * b + 2)
    let rk := (hd_b + (r_b - 1)) % (6 * L.K)
    let t₁ ← rdTailRingIdxProg (L, b * (6 * L.K) + rk)
    let t₂ ← prepPopT2Prog (L, nSide)
    swapTailCoordsProg (L, (t₁, t₂))

/-- Unconditional query-cost lower bound `1 ≤ memoryCost` for `prepPopBktBackMetaProg`. -/
theorem memoryCost_prepPopBktBackMetaProg (x : BlockPoolLayout × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (prepPopBktBackMetaProg x) s := by
  rcases x with ⟨L, b⟩
  unfold prepPopBktBackMetaProg
  rw [memoryCost_bind']
  exact Nat.le_add_right 1 _

/-- Safety precondition for `prepPopBktBackMetaProg` realization. -/
@[expose] def PrepPopBktBackMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s =>
    ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.Balanced ∧ b < L.M ∧ 0 < bp.bktCount b

private theorem popEnd_live_facts {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) :
    1 ≤ bp.r b ∧ bp.actCur b ≤ bp.r b - 1 ∧
    bp.LiveTail (bp.popEndCoord b) ∧ 0 < bp.nSide ∧
    bp.bktCount b ≤ bp.nSide ∧
    b * (6 * L.K) + (bp.head b + (bp.r b - 1)) % (6 * L.K) < L.tailRingCap ∧
    L.rdTailRing m b ((bp.head b + (bp.r b - 1)) % (6 * L.K)) = bp.popEndCoord b := by
  obtain ⟨hr_pos, hcur_le⟩ := (hbal.hyst b (hrep.M_eq ▸ hb)).pos_r_and_actCur_lt hcnt
  have hrm1 : bp.r b - 1 < bp.r b := Nat.sub_lt hr_pos Nat.one_pos
  have hbc_le := hrep.bktCount_le_nSide hbal.core hb
  exact ⟨hr_pos, hcur_le, ⟨b, hrep.M_eq ▸ hb, bp.r b - 1, hcur_le, hrm1, rfl⟩,
    lt_of_lt_of_le hcnt hbc_le, hbc_le,
    BlockPoolLayout.tailRing_idx_lt hb (Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos)),
    by simpa only [BlockPoolState.popEndCoord, hrep.K_eq] using
      hrep.bkt_tailRing b hb (bp.r b - 1) hcur_le hrm1⟩

private theorem prepPop_read_t2_ft {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced) :
    Memory.FramedTriple w s₀ (prepPopT2Prog (L, bp.nSide)) 2 ∅ fun r t =>
      r = bp.popTopCoord ∧ t = s₀ := by
  have hbf_lt : bp.bFull < L.maxBlks := hbal.core.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  unfold prepPopT2Prog
  dsimp only
  rw [show bp.nSide / L.K = bp.bFull from hrep.K_eq ▸ rfl]
  by_cases hr : 0 < bp.nSide % L.K
  · have hft := (show readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * bp.bFull + 2) = _ from
      hrep.blkMeta2 bp.bFull le_rfl) ▸ ft_rdBlk hval hfr (by omega)
    framed_triple [hr]
    exact ⟨by simp only [BlockPoolState.popTopCoord, BlockPoolState.rem, hrep.K_eq, hr, ↓reduceIte],
      rfl⟩
  · have hft := (show readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * (bp.bFull - 1) + 2) = _ from
      hrep.blkMeta2 (bp.bFull - 1) (Nat.sub_le ..)) ▸ ft_rdBlk hval hfr (by omega)
    framed_triple [hr]
    exact ⟨by simp only [BlockPoolState.popTopCoord, BlockPoolState.rem, hrep.K_eq, hr, ↓reduceIte],
      rfl⟩

/-- Framed correctness-and-cost triple for `prepPopBktBackMetaProg` (`cost ≤ 56`). -/
theorem prepPopBktBackMetaProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) :
    Memory.FramedTriple w s₀ (prepPopBktBackMetaProg (L, b)) 56 L.footprint fun r t =>
      r = encOptSwap (bp.prepPopBktBack b).2 ∧ t.frontier = s₀.frontier ∧
      Memory.WellFormed w t ∧ BlockPoolRep L (bp.prepPopBktBack b).1 t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  have hpe := popEnd_live_facts hval hrep hbal hb hcnt
  have hpt := hbal.popTopCoord_live_and_phys hpe.2.2.2.1
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hrd1 := hrep.bkt_r b hb ▸
    ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_idx_lt hval hb (by decide))
  have hrd2 := hrep.bkt_head b hb ▸
    ft_rdBktMeta hval hfr (BlockPoolLayout.bktMeta_idx_lt hval hb (by decide))
  have htr_e : readPacked L.tailRingBase L.ptrBits L.w s₀.mem
      (b * (6 * L.K) + (bp.head b + (bp.r b - 1)) % (6 * L.K)) = bp.popEndCoord b :=
    hpe.2.2.2.2.2.2
  have hrd3 := htr_e ▸ ft_rdTailRing hval hfr hpe.2.2.2.2.2.1
  have ht2 := prepPop_read_t2_ft hval hfr hrep hbal
  obtain ⟨_, _, -, -, hsw, hm, h1, h2, h3, h4⟩ :=
    (swapTailCoordsProg_framedTriple hval hwf hfr hrep hbal.core hpe.2.2.1 hpt.1).exists_eq
  unfold prepPopBktBackMetaProg
  framed_triple [hrep.hdr_nSide]
  · exact Set.union_subset L.reg_sub_fp.2.2.2.1 L.reg_sub_fp.2.2.2.2.2
  · exact ⟨h1, h2, h3, h4, BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr
      (Disjoint.union_left hval.disj_pairs.2.1.2.1.symm hval.disj_pairs.2.1.2.2.2.symm) hm⟩

private theorem realizesBounded_prepPopT2 :
    RealizesBounded .exact prepPopT2Prog
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, nSide) s => ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧
        BlockPoolRep L bp s.mem ∧ bp.Balanced ∧ nSide = bp.nSide ∧ 0 < bp.nSide)
      (fun _ _ => 0) := by
  realize [realizesBounded_rdBlkArr] cases ⟨L, nSide⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hbal, rfl, hn_pos⟩ := h
    have hK := hrep.K_eq
    have hbf_eq : bp.nSide / L.K = bp.bFull := hK ▸ rfl
    have hm1 : readPacked L.blkBase L.ptrBits L.w s.mem (4 * bp.bFull + 2) = bp.blkMeta2 bp.bFull :=
      hrep.blkMeta2 bp.bFull le_rfl
    have hm2 : readPacked L.blkBase L.ptrBits L.w s.mem (4 * (bp.bFull - 1) + 2) =
        bp.blkMeta2 (bp.bFull - 1) := hrep.blkMeta2 (bp.bFull - 1) (Nat.sub_le ..)
    have htop : bp.popTopCoord < 8 * L.M * L.K :=
      hrep.M_eq ▸ hK ▸ hbal.core.liveTail_lt (hbal.popTopCoord_live_and_phys hn_pos).1
    unfold BlockPoolState.popTopCoord BlockPoolState.rem at htop
    rw [hK] at htop
    have := hval.realize_bounds
    have := hbal.core.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
    have := hval.hwEq ▸ hrep.nSide_fits
    have := Nat.mod_lt bp.nSide hval.K_pos
    try have := (hbal.rem_zero_top_block hn_pos
      (Nat.eq_zero_of_not_pos ((hK ▸ rfl : bp.nSide % L.K = bp.rem) ▸ ‹_›))).1
    simp only [client_simps, hbf_eq, hm1, hm2] at *
    split_ifs at htop <;> first | exact hval | exact hval.K_pos.ne' | fits | omega

/-- Parameter-free `RealizesBounded .exact` certificate for `prepPopBktBackMetaProg`. -/
theorem realizesBounded_prepPopBktBackMeta :
    RealizesBounded .exact prepPopBktBackMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      PrepPopBktBackMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_rdBktMeta, realizesBounded_rdTailRingIdx, realizesBounded_prepPopT2,
    realizesBounded_swapTailCoords] cases ⟨L, b⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hbal, hb, hcnt⟩ := h
    have hK := hrep.K_eq
    have hpe := popEnd_live_facts hval hrep hbal hb hcnt
    have hpe_r : readPacked L.tailRingBase L.ptrBits L.w s.mem (b * (6 * L.K) +
        (bp.head b + (bp.r b - 1)) % (6 * L.K)) = bp.popEndCoord b := hpe.2.2.2.2.2.2
    obtain ⟨ht2_res, ht2_st⟩ :=
      (framedTriple_iff_realization.mp (prepPop_read_t2_ft hval hfr hrep hbal)).2.2.2
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have := hval.realize_bounds
    have := hK.symm ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
    have := hK.symm ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.2.1
    have := hpe.1
    have := hpe.2.2.2.2.2.1
    have : Fits w bp.nSide := hval.hwEq ▸ hrep.nSide_fits
    simp only [client_simps, hrep.hdr_nSide₀, ht2_st, ht2_res, hrep.bkt_r b hb, hrep.bkt_head b hb,
      hpe_r] at *
    first
    | exact hval | exact hpe.2.2.2.2.2.1.trans hval.fits_tailRingCap
    | exact (Nat.mul_ne_zero (by decide) hval.K_pos.ne')
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | exact ⟨bp, hval, hfr, hrep, hbal, rfl, hpe.2.2.2.1⟩
    | exact ⟨bp, hval, hfr, hrep, hbal.core, hpe.2.2.1,
        (hbal.popTopCoord_live_and_phys hpe.2.2.2.1).1⟩
    | fits | omega

/-- Compile `bp.commitPopBktBack b` into Word-RAM metadata operations (`cost ≤ 32`). -/
@[expose] def commitPopBktBackMetaProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, b) => do
    let nSide ← Memory.read (L.hdrBase + 0)
    let r_b ← rdBktMetaProg (L, L.bktStride * b + 1)
    if 0 < nSide % L.K then
      Memory.write (L.hdrBase + 0) (nSide - 1)
      wrBktMetaProg (L, (L.bktStride * b + 1, r_b - 1))
    else
      let bFull := nSide / L.K
      let tb ← rdBlkArrProg (L, 4 * bFull + 2)
      freeTbProg (L, tb)
      let pos ← rdBlkArrProg (L, 4 * (bFull - 1) + 1)
      unresRemoveAtProg (L, pos)
      Memory.write (L.hdrBase + 0) (nSide - 1)
      wrBktMetaProg (L, (L.bktStride * b + 1, r_b - 1))

/-- Safety precondition for `commitPopBktBackMetaProg` realization. -/
@[expose] def CommitPopBktBackMetaPre (w : ℕ) : BlockPoolLayout × ℕ → Memory.State → Prop
  | (L, b), s =>
    ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
      bp.Balanced ∧ b < L.M ∧ 0 < bp.bktCount b

private theorem commitPop_pre_facts {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hrep : BlockPoolRep L bp m) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) :
    1 ≤ bp.r b ∧ 0 < bp.nSide ∧
    (0 < bp.rem → (bp.commitPopBktBack b).bFull = bp.bFull) ∧
    (bp.rem = 0 → 1 ≤ bp.bFull ∧ bp.blkTag (bp.bFull - 1) = 0 ∧
      bp.blkMeta1 (bp.bFull - 1) < bp.unresLen ∧ 0 < bp.unresLen ∧
      bp.unresLen ≤ L.maxBlks ∧ bp.unresStack (bp.unresLen - 1) < L.maxBlks ∧
      bp.blkMeta2 bp.bFull < 8 * L.M ∧ bp.freeTbTop < 8 * L.M ∧
      (bp.commitPopBktBack b).bFull = bp.bFull - 1) := by
  have hcv := hbal.core
  obtain ⟨hr_pos, _⟩ := (hbal.hyst b (hrep.M_eq ▸ hb)).pos_r_and_actCur_lt hcnt
  have hn_pos : 0 < bp.nSide := lt_of_lt_of_le hcnt (hrep.bktCount_le_nSide hcv hb)
  have hbf_lt : bp.bFull < L.maxBlks := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  refine ⟨hr_pos, hn_pos, fun hr => ?_, fun hr0 => ?_⟩
  · have := bp.nSide_eq
    have := Nat.add_one_mul bp.bFull bp.K
    have : bp.rem < bp.K := Nat.mod_lt bp.nSide hcv.K_pos
    rw [BlockPoolState.bFull, BlockPoolState.commitPopBktBack, ite_eq_left hr]
    dsimp only
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  · obtain ⟨hBf, ht0, _, hlast⟩ := hbal.rem_zero_top_block hn_pos hr0
    have hpos := (hcv.unres_bwd (bp.bFull - 1) (by omega) ht0).1
    exact ⟨hBf, ht0, hpos, Nat.lt_of_le_of_lt (Nat.zero_le _) hpos,
      hcv.unresLen_le_bFull.trans hbf_lt.le, (hcv.unres_fwd _ (by omega)).1.trans hbf_lt,
      hrep.M_eq ▸ ((hcv.tbAlloc.tb_fwd bp.bFull le_rfl (Or.inl hcv.blkTag_top)).1.trans_le
        hcv.tbAlloc.tbHighWater_le_max),
      hrep.M_eq ▸ hcv.freeTb_push_lt le_rfl (Or.inl hcv.blkTag_top), by
        have hsub : bp.bFull - 1 + 1 = bp.bFull := Nat.sub_add_cancel hBf
        have hmul := Nat.add_one_mul (bp.bFull - 1) bp.K
        rw [hsub] at hmul
        have := hcv.K_pos
        rw [BlockPoolState.bFull, BlockPoolState.commitPopBktBack,
          ite_eq_right (by omega : ¬ 0 < bp.rem)]
        dsimp only [BlockPoolState.freeTb, BlockPoolState.unresRemoveAt]
        exact Nat.div_eq_of_lt_le (by omega) (hsub.symm ▸ by omega)⟩

@[local simp] private abbrev commitPopWrite2Upd (L : BlockPoolLayout) (g : BlockPoolCell → ℕ)
    (b n_new r_new : ℕ) : BlockPoolCell → ℕ :=
  Function.update (Function.update g (.hdr 0) n_new) (.bktMeta (L.bktStride * b + 1)) r_new

@[local simp] private abbrev commitPopElsePreUpd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (bp : BlockPoolState) : BlockPoolCell → ℕ :=
  let g₁ := Function.update (Function.update g₀
    (.tailRing (6 * L.M * L.K + 2 * bp.freeTbTop)) (bp.blkMeta2 bp.bFull))
    (.hdr 3) (bp.freeTbTop + 1)
  let pos := bp.blkMeta1 (bp.bFull - 1)
  let lastIdx := bp.unresLen - 1
  let P_last := bp.unresStack lastIdx
  let g₂ := Function.update (Function.update g₁ (.hdr 1) lastIdx) (.blk (4 * pos + 3)) P_last
  BlockPoolCell.updIf (pos < lastIdx) g₂ (.blk (4 * P_last + 1)) pos

@[local simp] private abbrev commitPopUpd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (bp : BlockPoolState) (b : ℕ) : BlockPoolCell → ℕ :=
  commitPopWrite2Upd L (if 0 < bp.rem then g₀ else commitPopElsePreUpd L g₀ bp)
    b (bp.nSide - 1) (bp.r b - 1)

private theorem commitPop_write2_abs {w b n_new r_new : ℕ} {L : BlockPoolLayout}
    {s₁ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₁)
    (hfr : L.inFrontier s₁.frontier) (hb : b < L.M)
    (hn : Fits w n_new) (hr : r_new < 2 ^ L.ptrBits) :
    Memory.FramedTriple w s₁
      (do Memory.write (L.hdrBase + 0) n_new
          wrBktMetaProg (L, (L.bktStride * b + 1, r_new)))
      5 (L.hdrReg ∪ L.bktMetaReg)
      (AbsPost L hval s₁ (commitPopWrite2Upd L ((L.packedLayout hval).abs s₁.mem) b n_new r_new)) :=
  ft_abs_wr (ft_wrHdr_abs hval hwf hfr (j := 0) (by decide) hn) rfl
    Set.subset_union_left Set.subset_union_right fun _ f₂ hw₂ g₂ =>
    ft_wr_on (ft_wrBktMeta_abs hval hw₂ (f₂ ▸ hfr)
      (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by decide)) hr) g₂

private theorem commitPop_rep_of_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ t : Memory.State} (hval : L.Valid w) (hwf₀ : Memory.WellFormed w s₀)
    (hwt : Memory.WellFormed w t) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b)
    (habs : (L.packedLayout hval).abs t.mem =
      commitPopUpd L ((L.packedLayout hval).abs s₀.mem) bp b) :
    BlockPoolRep L (bp.commitPopBktBack b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hpf := commitPop_pre_facts hrep hbal hb hcnt
  have hbf_lt := hbal.core.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have a₀ := hrep.to_absRep hval hwf₀ hbal.core
  set bp' := bp.commitPopBktBack b
  have hlive : ∀ u, bp'.LiveTail u → bp.LiveTail u := fun u ⟨b', hb', k, hk1, hk2, htr⟩ => by
    dsimp only [bp', commitPopBktBack, freeTb, unresRemoveAt] at hb' hk1 hk2 htr
    split_ifs at hb' hk1 hk2 htr <;>
      exact ⟨b', hb', k, actCur_of_eq rfl rfl ▸ hk1, by grind [update_apply], htr⟩
  obtain ⟨hM, hK, hms, hns, hq, hac, hbt, hbm2, hu_le, hft_le, hbf⟩ :
      bp'.M = L.M ∧ bp'.K = L.K ∧ bp'.maxSlabs = L.maxSlabs ∧ bp'.nSide = bp.nSide - 1 ∧
      bp'.q = bp.q ∧ bp'.actCode = bp.actCode ∧ bp'.blkTag = bp.blkTag ∧
      bp'.blkMeta2 = bp.blkMeta2 ∧ bp'.unresLen ≤ L.maxBlks ∧ bp'.freeTbTop ≤ 8 * L.M ∧
      bp'.bFull ≤ bp.bFull := by
    by_cases hr : 0 < bp.rem
    · have := (hpf.2.2.1 hr).le
      dsimp only [bp', commitPopBktBack] at this ⊢
      rw [ite_eq_left hr] at this ⊢
      exact ⟨hrep.M_eq, hrep.K_eq, hrep.maxSlabs_eq, rfl, rfl, rfl, rfl, rfl,
        hbal.core.unresLen_le_bFull.trans hbf_lt.le, hrep.M_eq ▸ hbal.core.freeTbTop_le_max, this⟩
    · have h2 := (hpf.2.2.2 (Nat.eq_zero_of_not_pos hr)).2.2.2.2.2.2.2
      have hbf2 : bp'.bFull ≤ bp.bFull := h2.2 ▸ Nat.sub_le _ _
      dsimp only [bp', commitPopBktBack] at hbf2 ⊢
      rw [ite_eq_right hr] at hbf2 ⊢
      dsimp only [freeTb, unresRemoveAt] at hbf2 ⊢
      exact ⟨hrep.M_eq, hrep.K_eq, hrep.maxSlabs_eq, rfl, rfl, rfl, rfl, rfl,
        (Nat.sub_le ..).trans (hbal.core.unresLen_le_bFull.trans hbf_lt.le), by omega, hbf2⟩
  refine ⟨BlockPoolRep.of_absRep_bounds hval hwt hM hK hms
      (hns ▸ (Nat.sub_le _ _).trans_lt hrep.nSide_lt)
      (fun b' hb' => hq ▸ hrep.maxSlabs_eq ▸ (hbal.core.bkt_bounds b' (hrep.M_eq ▸ hb')).1)
      hu_le hft_le (fun P hP ht => hbm2 ▸ hrep.M_eq ▸
        (hbal.core.tbAlloc.tb_fwd P (hP.trans hbf) (hbt ▸ ht)).1.trans_le
          hbal.core.tbAlloc.tbHighWater_le_max)
      (fun u hu' => (hbal.core.liveTail_lt (hlive u hu')).trans_eq (by rw [hrep.M_eq, hrep.K_eq]))
      (habs ▸ ?_),
    BktMetaOtherFrame.of_abs hval fun b' _ s hs5 hslt => by
      simp [habs, ite_apply, bktMeta_slot_ne_other (b' := b') (b := b) (j := 1) (by decide)
        hs5 hslt]⟩
  constructor
  case hdr =>
    intro j hj
    match j, hj, a₀.hdr j hj with
    | 0, _, h0 | 1, _, h0 | 2, _, h0 | 3, _, h0 | 4, _, h0 | 5, _, h0 | 6, _, h0 | 7, _, h0 =>
      dsimp only [bp', commitPopUpd, commitPopWrite2Upd, commitPopElsePreUpd, updIf,
        commitPopBktBack, freeTb, unresRemoveAt, hdrVal] at h0 ⊢
      split_ifs <;> simp only [update_apply] <;> grind
  case bktMeta =>
    intro b' hb' j hj h4
    have := fun h => bktMeta_idx_inj hval (b := b) (b' := b') (by decide : 1 < 5) hj h
    match j, hj, a₀.bktMeta b' hb' j hj (hac ▸ h4) with
    | 0, _, h0 | 1, _, h0 | 2, _, h0 | 3, _, h0 | 4, _, h0 =>
      dsimp only [bp', commitPopUpd, commitPopWrite2Upd, commitPopElsePreUpd, updIf,
        commitPopBktBack, freeTb, unresRemoveAt, bktMetaVal] at h0 ⊢
      split_ifs <;> simp only [update_apply] <;> grind
  case bkt_slabOf =>
    exact fun b' hb' vp hvp => by
      dsimp only [bp', commitPopBktBack, freeTb, unresRemoveAt]
      split_ifs <;> simpa [ite_apply] using a₀.bkt_slabOf b' hb' vp (hq ▸ hvp)
  case bkt_tailRing =>
    intro b' hb' k hk1 hk2
    dsimp only [bp', commitPopBktBack, freeTb, unresRemoveAt] at hk1 hk2 ⊢
    split_ifs at hk1 hk2 ⊢ <;> simpa [ite_apply, (tailRing_slot_ne_tb
      (i := 2 * bp.freeTbTop) hb' (Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos))).symm] using
      a₀.bkt_tailRing b' hb' k (actCur_of_eq rfl rfl ▸ hk1) (by grind [update_apply])
  all_goals
    intro x hx
    try have := a₀.blkTag x (hx.trans hbf)
    try have := a₀.blkMeta1 x (lt_of_lt_of_le hx hbf)
    try have := a₀.blkMeta2 x (hx.trans hbf)
    have (_ : x < bp.unresLen) := a₀.unresStack x
    have (_ : x < bp.freeTbTop) := a₀.freeTbStack x
    try (intro ht
         have := a₀.tbPhysBlk x (hx.trans hbf) (hbt ▸ ht))
    try have := And.intro (a₀.tailOwnerBkt x (hlive x hx)) (a₀.tailOwnerRing x (hlive x hx))
    dsimp only [bp', commitPopUpd, commitPopWrite2Upd, commitPopElsePreUpd, updIf,
      commitPopBktBack, freeTb, unresRemoveAt] at hx ⊢
    split_ifs <;> simp only [update_apply] <;> grind

private theorem commitPop_after_freeTb {w tb : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ s₁ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hw₁ : Memory.WellFormed w s₁) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (hBf : 1 ≤ bp.bFull) (hu_pos : 0 < bp.unresLen)
    (g₁ : (L.packedLayout hval).abs s₁.mem =
      Function.update (Function.update ((L.packedLayout hval).abs s₀.mem)
        (.tailRing (6 * L.M * L.K + 2 * s₀.mem (L.hdrBase + 3))) tb)
        (.hdr 3) (s₀.mem (L.hdrBase + 3) + 1)) :
    s₁.mem (L.hdrBase + 1) = bp.unresLen ∧
    L.rdBlkMeta1 s₁.mem (bp.bFull - 1) = bp.blkMeta1 (bp.bFull - 1) ∧
    L.rdUnresStack s₁.mem (bp.unresLen - 1) = bp.unresStack (bp.unresLen - 1) := by
  have hbf_lt := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hu_le := hcv.unresLen_le_bFull.trans hbf_lt.le
  have a₀ := hrep.to_absRep hval hwf hcv
  have hblk1 {ix} (hix : ix < 4 * L.maxBlks) :
      readPacked L.blkBase L.ptrBits L.w s₁.mem ix = (L.packedLayout hval).abs s₀.mem (.blk ix) :=
    (L.abs_blk (m := s₁.mem) hval hix).symm.trans (by simp [g₁])
  exact ⟨L.hdr_eq_of_abs hval hw₁ (by decide)
      (by simpa [g₁, BlockPoolState.hdrVal] using a₀.hdr 1 (by decide)),
    (hblk1 (by omega)).trans (a₀.blkMeta1 (bp.bFull - 1) (by omega)),
    (hblk1 (by omega)).trans (a₀.unresStack _ (by omega))⟩

private theorem commitPop_else_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) (hr0 : bp.rem = 0)
    (hns_f : Fits w (bp.nSide - 1)) (hr_lt : bp.r b - 1 < 2 ^ L.ptrBits) :
    let prog : Memory.Prog Unit := do
      let tb ← rdBlkArrProg (L, 4 * bp.bFull + 2)
      freeTbProg (L, tb)
      let pos ← rdBlkArrProg (L, 4 * (bp.bFull - 1) + 1)
      unresRemoveAtProg (L, pos)
      Memory.write (L.hdrBase + 0) (bp.nSide - 1)
      wrBktMetaProg (L, (L.bktStride * b + 1, bp.r b - 1))
    Memory.FramedTriple w s₀ prog 29 L.footprint
      (AbsPost L hval s₀ (commitPopUpd L ((L.packedLayout hval).abs s₀.mem) bp b)) := by
  obtain ⟨hBf, _, hpos, hu_pos, hu_le, hPl, htb_lt, hft_lt, _⟩ :=
    (commitPop_pre_facts hrep hbal hb hcnt).2.2.2 hr0
  have hbf_lt := hbal.core.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  refine Memory.FramedTriple.call_eq (c₂ := 27)
    (hrep.blkMeta2 bp.bFull le_rfl ▸ ft_rdBlk hval hfr (by omega)) (Set.empty_subset _)
    (ft_abs_seq (c₂ := 21) (freeTbProg_framedTriple_abs hval hwf hfr htb_lt
        (hrep.hdr_freeTbTop ▸ hft_lt)) (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.1)
      Set.Subset.rfl fun _ f₁ hw₁ g₁ =>
      let ⟨hs1_u, hs1_b1, hs1_us⟩ :=
        commitPop_after_freeTb hval hwf hw₁ hrep hbal.core hBf hu_pos g₁
      Memory.FramedTriple.call_eq (c₂ := 19)
        ((hs1_b1 : readPacked L.blkBase L.ptrBits L.w _ _ = _) ▸
          ft_rdBlk hval (f₁ ▸ hfr) (by omega)) (Set.empty_subset _)
        (ft_abs_seq (c₂ := 5) (unresRemoveAtProg_framedTriple_abs hval hw₁ (f₁ ▸ hfr)
            (hs1_u ▸ hu_le) (hs1_u ▸ hpos) (hs1_u ▸ hs1_us ▸ hPl))
          (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1)
          (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.1) fun _ f₂ hw₂ g₂ =>
          (commitPop_write2_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr) hb hns_f hr_lt).mono le_rfl
            fun _ _ ⟨hr_u, ft, hwt, habs⟩ => ⟨hr_u, ft, hwt, by
              rw [habs, g₂, g₁, hrep.hdr_freeTbTop, hs1_u, hs1_us, commitPopUpd,
                ite_eq_right (by omega : ¬ 0 < bp.rem)]
              rfl⟩))

/-- Framed correctness-and-cost triple for `commitPopBktBackMetaProg` (`cost ≤ 32`). -/
theorem commitPopBktBackMetaProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) :
    Memory.FramedTriple w s₀ (commitPopBktBackMetaProg (L, b)) 32 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.commitPopBktBack b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hrem : bp.nSide % L.K = bp.rem := hrep.K_eq ▸ rfl
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hns_f : Fits w (bp.nSide - 1) := (Nat.sub_le _ _).trans_lt (hval.hwEq ▸ hrep.nSide_fits)
  have hr_lt : bp.r b - 1 < 2 ^ L.ptrBits :=
    ((Nat.sub_le _ _).trans_lt (hrep.K_eq ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.1)).trans_le
      (ptr_bounds hval).2.2.1
  unfold commitPopBktBackMetaProg
  refine FramedTriple.read_bind (c := 31) (by omega) ?_
  rw [hrep.hdr_nSide]
  refine FramedTriple.call_eq (c₂ := 29) (hrep.bkt_r b hb ▸
      ft_rdBktMeta hval hfr (bktMeta_idx_lt hval hb (by decide))) (Set.empty_subset _)
    ((FramedTriple.ite
      (fun hr => ((commitPop_write2_abs hval hwf hfr hb hns_f hr_lt).frame_mono
          (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.1)).mono (by decide)
        fun _ _ ⟨hr_u, ft, hwt, habs⟩ =>
        ⟨hr_u, ft, hwt, by simpa only [commitPopUpd, ite_eq_left (hrem ▸ hr : 0 < bp.rem)] using
          habs⟩)
      fun hr => (show bp.nSide / L.K = bp.bFull from hrep.K_eq ▸ rfl) ▸
        commitPop_else_abs hval hwf hfr hrep hbal hb hcnt
          (Nat.eq_zero_of_not_pos (hrem ▸ hr)) hns_f hr_lt).mono
      le_rfl fun _ _ ⟨hr_u, ft, hwt, habs⟩ =>
        let ⟨hrep', hbmo⟩ := commitPop_rep_of_abs hval hwf hwt hrep hbal hb hcnt habs
        ⟨hr_u, ft, hwt, hrep', hbmo⟩)

private theorem commitPop_else_realize_aux {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s)
    (hfr : L.inFrontier s.frontier) (hrep : BlockPoolRep L bp s.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) (hr0 : bp.rem = 0) :
    let s1 := (Memory.spec 0).clientState s (freeTbProg (L, bp.blkMeta2 bp.bFull))
    let s2 := (Memory.spec 0).clientState s1 (unresRemoveAtProg (L, bp.blkMeta1 (bp.bFull - 1)))
    L.inFrontier s1.frontier ∧ s1.mem (L.hdrBase + 1) = bp.unresLen ∧
    L.rdBlkMeta1 s1.mem (bp.bFull - 1) = bp.blkMeta1 (bp.bFull - 1) ∧
    L.rdUnresStack s1.mem (bp.unresLen - 1) = bp.unresStack (bp.unresLen - 1) ∧
    L.inFrontier s2.frontier ∧ s2.frontier = s.frontier := by
  obtain ⟨hBf, _, hpos, hu_pos, hu_le, hPl, htb_lt, hft_lt, _⟩ :=
    (commitPop_pre_facts hrep hbal hb hcnt).2.2.2 hr0
  obtain ⟨_, f1, hw1, g1⟩ := (framedTriple_iff_realization.mp
    (freeTbProg_framedTriple_abs hval hwf hfr htb_lt (hrep.hdr_freeTbTop ▸ hft_lt))).2.2.2
  have hfr1 : L.inFrontier _ := f1.symm ▸ hfr
  obtain ⟨h_u1, hs1_b1, hs1_ust⟩ :=
    commitPop_after_freeTb hval hwf hw1 hrep hbal.core hBf hu_pos g1
  obtain ⟨_, f2, _, _⟩ := (framedTriple_iff_realization.mp (unresRemoveAtProg_framedTriple_abs hval
    hw1 hfr1 (idx := bp.blkMeta1 (bp.bFull - 1)) (h_u1 ▸ hu_le) (h_u1 ▸ hpos)
    (h_u1 ▸ hs1_ust ▸ hPl))).2.2.2
  exact ⟨hfr1, h_u1, hs1_b1, hs1_ust, (f2.trans f1) ▸ hfr, f2.trans f1⟩

/-- Parameter-free `RealizesBounded .exact` certificate for `commitPopBktBackMetaProg`. -/
theorem realizesBounded_commitPopBktBackMeta :
    RealizesBounded .exact commitPopBktBackMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      CommitPopBktBackMetaPre (fun _ _ => 0) := by
  realize [realizesBounded_rdBktMeta, realizesBounded_wrBktMeta, realizesBounded_rdBlkArr,
    realizesBounded_freeTb, realizesBounded_unresRemoveAt] cases ⟨L, b⟩
  all_goals
    obtain ⟨bp, hval, hfr, hrep, hbal, hb, hcnt⟩ := h
    have hK := hrep.K_eq
    have hpf := commitPop_pre_facts hrep hbal hb hcnt
    have hr_b : readPacked L.bktMetaBase L.ptrBits L.w s.mem (L.bktStride * b + 1) = bp.r b :=
      hrep.bkt_r b hb
    have : Fits w (bp.r b) := hr_b ▸ hval.fits_readPacked_ptr
    have := hval.realize_bounds
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have hbf_lt : bp.bFull < L.maxBlks := hbal.core.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
    simp only [client_simps, BlockPoolLayout.rdBktMeta, hr_b, hrep.hdr_nSide₀] at *
    first
    | exact hval | exact hfr | exact hval.K_pos.ne'
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega) | fits | omega
    | (have hr0 : bp.rem = 0 := Nat.eq_zero_of_not_pos ((hK ▸ rfl : bp.nSide % L.K = bp.rem) ▸ ‹_›)
       obtain ⟨_, _, _, _, _, _, htb_lt, hft_lt, _⟩ := hpf.2.2.2 hr0
       have hbf_eq : bp.nSide / L.K = bp.bFull := hK ▸ rfl
       have hblk_bf : readPacked L.blkBase L.ptrBits L.w s.mem (4 * bp.bFull + 2) =
           bp.blkMeta2 bp.bFull := hrep.blkMeta2 bp.bFull le_rfl
       have hax := commitPop_else_realize_aux hval hmem hfr hrep hbal hb hcnt hr0
       have hb1 : readPacked L.blkBase L.ptrBits L.w _ (4 * (bp.bFull - 1) + 1) =
           bp.blkMeta1 (bp.bFull - 1) := hax.2.2.1
       simp only [client_simps, BlockPoolLayout.rdBlkMeta1, hbf_eq, hblk_bf, hb1, hax.2.1,
         hax.2.2.2.1, hax.2.2.2.2.2, hrep.hdr_freeTbTop] at *
       first | omega | fits)

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
