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
import CslibFrontier.Computability.WordRAM.Realization.BoundedTactic
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.Ring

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
  have hK := hrep.K_eq
  have hM := hrep.M_eq
  obtain ⟨b, hb, k, hk1, hk2, htr⟩ := ht
  have htf := hcv.tail_fwd b hb k hk1 hk2
  dsimp only at htf
  rw [htr] at htf
  have htb_p0 := hrep.tbPhysBlk _ htf.2.1 (htf.2.2.2.1.imp And.left (fun h => h.2.1))
  unfold BlockPoolLayout.rdTbPhysBlk at htb_p0
  rw [htf.2.2.1] at htb_p0
  have ht_lt : t < 8 * L.M * L.K := hM ▸ hK ▸ htf.1
  have hdiv_lt : t / L.K < 8 * L.M := (Nat.div_lt_iff_lt_mul hval.K_pos).mpr ht_lt
  have hphys_lt : bp.physOfTail t < 2 ^ w := by
    have hp := hcv.toPhys_lt hb (by
      unfold BlockPoolState.bktCount
      omega : bp.q b * bp.K + k < bp.bktCount b)
    rw [bp.toPhys_tailRing hk1, htr] at hp
    exact hp.trans (hval.hwEq ▸ hrep.nSide_fits)
  exact
    { t_lt := ht_lt
      b_lt := hM ▸ htf.2.2.2.2.1 ▸ hb
      rk_lt := hK ▸ htf.2.2.2.2.2 ▸ Nat.mod_lt _ (Nat.mul_pos (by decide) hcv.K_pos)
      tob := hrep.tailOwnerBkt t ⟨b, hb, k, hk1, hk2, htr⟩
      tor := hrep.tailOwnerRing t ⟨b, hb, k, hk1, hk2, htr⟩
      tb := by simpa only [← hK] using htb_p0
      idx_lt := (BlockPoolLayout.tb_idx_lt hdiv_lt).2
      p_fit :=
        (htf.2.1.trans_lt (hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt))).trans hval.fits_maxBlks
      eff_fit := by
        unfold Fits
        simpa only [BlockPoolState.physOfTail, hK] using hphys_lt }

private abbrev swapTailUpd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (b₁ rk₁ b₂ rk₂ t₁ t₂ : ℕ) : BlockPoolCell → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update g₀
      (.tailRing (b₁ * (6 * L.K) + rk₁)) t₂)
      (.tailOwner (2 * t₂)) b₁)
      (.tailOwner (2 * t₂ + 1)) rk₁)
    (.tailRing (b₂ * (6 * L.K) + rk₂)) t₁)
    (.tailOwner (2 * t₁)) b₂)
    (.tailOwner (2 * t₁ + 1)) rk₂

private theorem swapTail_tailRing_abs {w t₁ t₂ : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {g₀ g : BlockPoolCell → ℕ} (hval : L.Valid w)
    (hM : bp.M = L.M) (hK : bp.K = L.K) (hcv : bp.CoreValid)
    (ht₁ : bp.LiveTail t₁) (ht₂ : bp.LiveTail t₂) (hne : t₁ ≠ t₂)
    (hb₁ : bp.tailOwnerBkt t₁ < L.M) (hrk₁ : bp.tailOwnerRing t₁ < 6 * L.K)
    (hb₂ : bp.tailOwnerBkt t₂ < L.M) (hrk₂ : bp.tailOwnerRing t₂ < 6 * L.K)
    (a₀ : BlockPoolAbsRep L bp g₀)
    (hg : g = swapTailUpd L g₀ (bp.tailOwnerBkt t₁) (bp.tailOwnerRing t₁)
      (bp.tailOwnerBkt t₂) (bp.tailOwnerRing t₂) t₁ t₂) :
    let bp' := (bp.swapTailCoords t₁ t₂).1
    (∀ b < L.M, ∀ k, bp'.actCur b ≤ k → k < bp'.r b →
      g (.tailRing (b * (6 * L.K) + (bp'.head b + k) % (6 * L.K))) =
        bp'.tailRing b ((bp'.head b + k) % (6 * L.K))) ∧
    (∀ i < bp'.freeTbTop, g (.tailRing (6 * L.M * L.K + 2 * i)) = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      g (.tailRing (6 * L.M * L.K + 2 * bp'.blkMeta2 P + 1)) =
        bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  have huf := bp.swapTailCoords_unchanged t₁ t₂
  obtain ⟨_, htr_live, _, _⟩ := hcv.swapTailCoords_coreValid ht₁ ht₂
  have htr : ∀ ix, g (.tailRing ix) =
      Function.update (Function.update (fun i => g₀ (.tailRing i))
        (bp.tailOwnerBkt t₁ * (6 * L.K) + bp.tailOwnerRing t₁) t₂)
        (bp.tailOwnerBkt t₂ * (6 * L.K) + bp.tailOwnerRing t₂) t₁ ix := fun _ => by
    simp only [hg, swapTailUpd, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.tailRing.inj)]
  refine ⟨fun b hb k hk1 hk2 => ?_, fun i hi => ?_, fun P hP ht => ?_⟩
  · rw [huf.r] at hk2
    rw [BlockPoolState.actCur_of_eq huf.K (congrFun huf.actCode b)] at hk1
    rw [huf.head, htr, ← hK, htr_live b (hM ▸ hb) k hk1 hk2, Equiv.swap_apply_def]
    have hrk_lt := Nat.mod_lt (bp.head b + k) (Nat.mul_pos (by decide : 0 < 6) hval.K_pos)
    have htf := hcv.tail_fwd b (hM ▸ hb) k hk1 hk2
    dsimp only at htf
    by_cases h2 : b = bp.tailOwnerBkt t₂ ∧ (bp.head b + k) % (6 * bp.K) = bp.tailOwnerRing t₂
    · have heq : bp.tailRing b ((bp.head b + k) % (6 * bp.K)) = t₂ :=
        h2.2 ▸ h2.1 ▸ hcv.liveTail_owner_ring_eq ht₂
      rw [heq, h2.2, h2.1, Function.update_self, ite_eq_right hne.symm, ite_eq_left rfl]
    · have hs2 := hK ▸ BlockPoolLayout.tailRing_slot_inj hrk_lt hrk₂ (not_and_or.mp (hK ▸ h2))
      rw [Function.update_of_ne hs2]
      by_cases h1 : b = bp.tailOwnerBkt t₁ ∧ (bp.head b + k) % (6 * bp.K) = bp.tailOwnerRing t₁
      · have heq : bp.tailRing b ((bp.head b + k) % (6 * bp.K)) = t₁ :=
          h1.2 ▸ h1.1 ▸ hcv.liveTail_owner_ring_eq ht₁
        rw [heq, h1.2, h1.1, Function.update_self, ite_eq_left rfl]
      · have hs1 := hK ▸ BlockPoolLayout.tailRing_slot_inj hrk_lt hrk₁ (not_and_or.mp (hK ▸ h1))
        have hne1 : bp.tailRing b ((bp.head b + k) % (6 * bp.K)) ≠ t₁ := fun hs =>
          h1 ⟨(hs ▸ htf.2.2.2.2.1).symm, (hs ▸ htf.2.2.2.2.2).symm⟩
        have hne2 : bp.tailRing b ((bp.head b + k) % (6 * bp.K)) ≠ t₂ := fun hs =>
          h2 ⟨(hs ▸ htf.2.2.2.2.1).symm, (hs ▸ htf.2.2.2.2.2).symm⟩
        rw [Function.update_of_ne hs1, ite_eq_right hne1, ite_eq_right hne2]
        simpa only [hK] using a₀.bkt_tailRing b hb k hk1 hk2
  · rw [htr, huf.freeTbStack]
    have := BlockPoolLayout.tailRing_slot_ne_tb (i := 2 * i) hb₂ hrk₂
    have := BlockPoolLayout.tailRing_slot_ne_tb (i := 2 * i) hb₁ hrk₁
    update_simp using a₀.freeTbStack i (huf.freeTbTop ▸ hi)
  · have hP' : P ≤ bp.bFull := by simpa only [BlockPoolState.bFull, huf.nSide, huf.K] using hP
    have ht' : bp.blkTag P = 0 ∨ bp.blkTag P = 2 := huf.blkTag ▸ ht
    rw [htr, huf.blkMeta2, huf.tbPhysBlk]
    have := Nat.add_assoc .. ▸ BlockPoolLayout.tailRing_slot_ne_tb (i := 2 * bp.blkMeta2 P + 1)
      hb₂ hrk₂
    have := Nat.add_assoc .. ▸ BlockPoolLayout.tailRing_slot_ne_tb (i := 2 * bp.blkMeta2 P + 1)
      hb₁ hrk₁
    update_simp using a₀.tbPhysBlk P hP' ht'

private theorem swapTail_tailOwner_abs {t₁ t₂ : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hcv : bp.CoreValid) (ht₁ : bp.LiveTail t₁) (ht₂ : bp.LiveTail t₂)
    (hne : t₁ ≠ t₂) (a₀ : BlockPoolAbsRep L bp g₀)
    (hg : g = swapTailUpd L g₀ (bp.tailOwnerBkt t₁) (bp.tailOwnerRing t₁)
      (bp.tailOwnerBkt t₂) (bp.tailOwnerRing t₂) t₁ t₂) :
    let bp' := (bp.swapTailCoords t₁ t₂).1
    ∀ x, bp'.LiveTail x →
      g (.tailOwner (2 * x)) = bp'.tailOwnerBkt x ∧
      g (.tailOwner (2 * x + 1)) = bp'.tailOwnerRing x := by
  have huf := bp.swapTailCoords_unchanged t₁ t₂
  obtain ⟨_, htr_live, hob', hor'⟩ := hcv.swapTailCoords_coreValid ht₁ ht₂
  have hto : ∀ ix, g (.tailOwner ix) =
      Function.update (Function.update (Function.update (Function.update
        (fun i => g₀ (.tailOwner i)) (2 * t₂) (bp.tailOwnerBkt t₁))
        (2 * t₂ + 1) (bp.tailOwnerRing t₁)) (2 * t₁) (bp.tailOwnerBkt t₂))
        (2 * t₁ + 1) (bp.tailOwnerRing t₂) ix := fun _ => by
    simp only [hg, swapTailUpd, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.tailOwner.inj)]
  dsimp only
  intro x hx
  rw [hto, hto, hob', hor', Equiv.swap_apply_def]
  split_ifs with hx1 hx2
  · subst hx1
    exact ⟨by update_simp, by update_simp⟩
  · subst hx2
    exact ⟨by update_simp, by update_simp⟩
  · have hx0 : bp.LiveTail x := by
      obtain ⟨b, hb, k, hk1, hk2, htr_x⟩ := hx
      rw [huf.M] at hb
      rw [huf.r] at hk2
      rw [BlockPoolState.actCur_of_eq huf.K (congrFun huf.actCode b)] at hk1
      have hr_eq := htr_live b hb k hk1 hk2
      rw [huf.K, huf.head] at htr_x
      rw [htr_x, Equiv.swap_apply_def] at hr_eq
      split_ifs at hr_eq
      · exact absurd hr_eq hx2
      · exact absurd hr_eq hx1
      · exact ⟨b, hb, k, hk1, hk2, hr_eq.symm⟩
    exact ⟨by update_simp using a₀.tailOwnerBkt x hx0,
      by update_simp using a₀.tailOwnerRing x hx0⟩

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
  have hcv' := (hcv.swapTailCoords_coreValid ht₁ ht₂).1
  have a₀ := hrep.to_absRep hval hwf₀ hcv
  have htr := swapTail_tailRing_abs hval hrep.M_eq hrep.K_eq hcv ht₁ ht₂ hne
    hb₁ hrk₁ hb₂ hrk₂ a₀ habs
  have hto := swapTail_tailOwner_abs hcv ht₁ ht₂ hne a₀ habs
  have hbf : (bp.swapTailCoords t₁ t₂).1.bFull = bp.bFull := by
    simp only [BlockPoolState.bFull, huf.nSide, huf.K]
  have hsame : ∀ {c : BlockPoolCell}, (∀ i, c ≠ .tailRing i) → (∀ i, c ≠ .tailOwner i) →
      (L.packedLayout hval).abs t.mem c = (L.packedLayout hval).abs s₀.mem c := fun h1 h2 => by
    simp only [habs, swapTailUpd, Function.update_of_ne (h2 _), Function.update_of_ne (h1 _)]
  exact BlockPoolRep.of_absRep hval hwt hcv' (huf.M.trans hrep.M_eq) (huf.K.trans hrep.K_eq)
    (huf.maxSlabs.trans hrep.maxSlabs_eq) (huf.nSide ▸ hrep.nSide_lt)
    { hdr := fun j hj => (hsame (by simp) (by simp)).trans ((a₀.hdr j hj).trans (match j, hj with
        | 0, _ => huf.nSide.symm | 1, _ => huf.unresLen.symm | 2, _ => huf.tbHighWater.symm
        | 3, _ => huf.freeTbTop.symm | 4, _ => huf.topSwapAct.symm | 5, _ => huf.topSwapSrc.symm
        | 6, _ => huf.topSwapDst.symm | 7, _ => huf.topSwapCur.symm))
      bktMeta := fun b hb j hj h4 => (hsame (by simp) (by simp)).trans
        ((a₀.bktMeta b hb j hj (huf.actCode ▸ h4)).trans (match j, hj with
        | 0, _ => congrFun huf.q.symm b | 1, _ => congrFun huf.r.symm b
        | 2, _ => congrFun huf.head.symm b | 3, _ => congrFun huf.actCode.symm b
        | 4, _ => congrFun huf.actBlk.symm b))
      bkt_slabOf := fun b hb vp hvp => (hsame (by simp) (by simp)).trans
        ((a₀.bkt_slabOf b hb vp (huf.q ▸ hvp)).trans (congrFun (congrFun huf.slabOf.symm b) vp))
      bkt_tailRing := htr.1
      blkTag := fun P hP => (hsame (by simp) (by simp)).trans
        ((a₀.blkTag P (hbf ▸ hP)).trans (congrFun huf.blkTag.symm P))
      blkMeta1 := fun P hP => (hsame (by simp) (by simp)).trans
        ((a₀.blkMeta1 P (hbf ▸ hP)).trans (congrFun huf.blkMeta1.symm P))
      blkMeta2 := fun P hP => (hsame (by simp) (by simp)).trans
        ((a₀.blkMeta2 P (hbf ▸ hP)).trans (congrFun huf.blkMeta2.symm P))
      unresStack := fun i hi => (hsame (by simp) (by simp)).trans
        ((a₀.unresStack i (huf.unresLen ▸ hi)).trans (congrFun huf.unresStack.symm i))
      freeTbStack := htr.2.1
      tbPhysBlk := htr.2.2
      tailOwnerBkt := fun x hx => (hto x hx).1
      tailOwnerRing := fun x hx => (hto x hx).2 }

private theorem swapTailRead_ft {w t₁ t₂ : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hcv : bp.CoreValid)
    (ht₁ : bp.LiveTail t₁) (ht₂ : bp.LiveTail t₂) :
    Memory.FramedTriple w s₀ (swapTailReadProg (L, (t₁, t₂))) 20 ∅ fun r t =>
      r = (bp.tailOwnerBkt t₁, (bp.tailOwnerRing t₁, (bp.tailOwnerBkt t₂, (bp.tailOwnerRing t₂,
        (bp.physOfTail t₁, bp.physOfTail t₂))))) ∧ t = s₀ := by
  have hK := hrep.K_eq
  have c1 := liveTail_coords_aux hval hrep hcv ht₁
  have c2 := liveTail_coords_aux hval hrep hcv ht₂
  have hb_tr := (BlockPoolLayout.inFrontier_bounds hfr).2.2.2.1
  have h_16 : 16 * L.M * L.K = 2 * (8 * L.M * L.K) := by ring
  have := c1.t_lt
  have := c2.t_lt
  have r1 := c1.tob ▸ ft_rdTailOwner hval hfr (by omega : 2 * t₁ < 16 * L.M * L.K)
  have r2 := c1.tor ▸ ft_rdTailOwner hval hfr (by omega : 2 * t₁ + 1 < 16 * L.M * L.K)
  have r3 := c2.tob ▸ ft_rdTailOwner hval hfr (by omega : 2 * t₂ < 16 * L.M * L.K)
  have r4 := c2.tor ▸ ft_rdTailOwner hval hfr (by omega : 2 * t₂ + 1 < 16 * L.M * L.K)
  have r5 := c1.tb ▸ ft_rdPacked hval hb_tr c1.idx_lt
  have r6 := c2.tb ▸ ft_rdPacked hval hb_tr c2.idx_lt
  have he1 := effBlkProg_framedTriple (w := w) hfr hrep (bp.tbPhysBlk (t₁ / bp.K)) (t₁ % L.K)
  have he2 := effBlkProg_framedTriple (w := w) hfr hrep (bp.tbPhysBlk (t₂ / bp.K)) (t₂ % L.K)
  unfold swapTailReadProg
  framed_triple
  exact ⟨by simp only [BlockPoolState.physOfTail, ← hK], rfl⟩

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
  have hto := realizesBounded_rdTailOwner
  have htr := realizesBounded_rdTailRingIdx
  have heff := realizesBounded_effBlk
  realize
  all_goals
    rcases d with ⟨L, ⟨t₁, t₂⟩⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, ht₁, ht₂⟩ := h
    have c1 := liveTail_coords_aux hval hrep hcv ht₁
    have c2 := liveTail_coords_aux hval hrep hcv ht₂
    repeat first | rw [clientState_rdTailOwnerProg] at * | rw [clientState_rdTailRingIdxProg] at * |
      rw [clientState_effBlkProg] at *
    try simp only [clientResult_rdTailRingIdxProg, clientResult_effBlkProg hrep, c1.tb, c2.tb]
  all_goals first
    | exact hval | exact c1.idx_lt | exact c2.idx_lt | exact c1.eff_fit | exact c2.eff_fit
    | exact ⟨hval, hfr, c1.p_fit, (Nat.mod_lt _ hval.K_pos).trans hval.fits_K⟩
    | exact ⟨hval, hfr, c2.p_fit, (Nat.mod_lt _ hval.K_pos).trans hval.fits_K⟩
    | (have := hval.bounds_for_omega
       have := hval.fit_tailOwner
       have := hval.fits_tailRingCap
       have : 8 * L.M * L.K * 2 = 16 * L.M * L.K := by ring
       have := c1.t_lt
       have := c2.t_lt
       have := c1.idx_lt
       have := c2.idx_lt
       have := Nat.mod_lt t₁ hval.K_pos
       have := Nat.mod_lt t₂ hval.K_pos
       have := Nat.div_le_self t₁ L.K
       have := Nat.div_le_self t₂ L.K
       have := c1.eff_fit
       have := c2.eff_fit
       have := Nat.le_mul_of_pos_right (bp.effBlk (bp.tbPhysBlk (t₁ / bp.K)) (t₁ % L.K)) hval.K_pos
       have := Nat.le_mul_of_pos_right (bp.effBlk (bp.tbPhysBlk (t₂ / bp.K)) (t₂ % L.K)) hval.K_pos
       unfold Fits at *
       omega)

/-- Bounded realization for `swapTailCoordsProg`. -/
theorem realizesBounded_swapTailCoords :
    RealizesBounded .exact swapTailCoordsProg
      (WordEncoding.encode (α := BlockPoolLayout × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      (fun w (L, (t₁, t₂)) s =>
        ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧ BlockPoolRep L bp s.mem ∧
          bp.CoreValid ∧ bp.LiveTail t₁ ∧ bp.LiveTail t₂)
      (fun _ _ => 0) := by
  have hrd := realizesBounded_swapTailRead
  have hbd := realizesBounded_bindTailSlot
  realize
  all_goals
    rcases d with ⟨L, ⟨t₁, t₂⟩⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hcv, ht₁, ht₂⟩ := h
    have c1 := liveTail_coords_aux hval hrep hcv ht₁
    have c2 := liveTail_coords_aux hval hrep hcv ht₂
    have hres := (framedTriple_iff_realization.mp
      (swapTailRead_ft hval hfr hrep hcv ht₁ ht₂)).2.2.2.1
    simp only [hres, BlockPoolState.physOfTail, hrep.K_eq] at *
  all_goals first
    | exact ⟨bp, hval, hfr, hrep, hcv, ht₁, ht₂⟩
    | exact hval
    | exact Nat.one_lt_two_pow (Nat.ne_of_gt (lt_of_lt_of_le (by decide : 0 < 11) hval.eleven_le_w))
    | (have := hval.bounds_for_omega
       have := hval.fits_tailRingCap
       have := c1.b_lt
       have := c2.b_lt
       have := c1.t_lt
       have := c2.t_lt
       have := c1.rk_lt
       have := c2.rk_lt
       have := c1.eff_fit
       have := c2.eff_fit
       unfold Fits at *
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
  have hpb := ptr_bounds hval
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  set lastIdx := s₀.mem (L.hdrBase + 1) - 1
  have hfit_last : Fits w lastIdx := lt_trans (by omega : lastIdx < L.maxBlks) hval.fits_maxBlks
  have r1 := ft_rdBlk hval hfr (by omega : 4 * lastIdx + 3 < 4 * L.maxBlks)
  unfold unresRemoveAtProg
  framed_triple_step
  refine Memory.FramedTriple.call_eq (c₂ := 11) r1 (Set.empty_subset _) ?_
  refine (ft_abs_wr (c₂ := 8) (ft_wrHdr_abs hval hwf hfr (j := 1) (by decide) hfit_last) rfl
    Set.subset_union_left Set.Subset.rfl fun _ f₁ hw₁ g₁ =>
    ft_abs_wr (c₂ := 4) (ft_wrBlk_abs hval hw₁ (f₁ ▸ hfr) (by omega : 4 * idx + 3 < 4 * L.maxBlks)
        (hPl.trans_le hpb.2.2.2.2.2.2.1)) g₁ Set.subset_union_right Set.Subset.rfl
      fun _ f₂ hw₂ g₂ =>
      Memory.FramedTriple.ite
        (fun hlt => by
          rw [ite_eq_left hlt]
          exact (ft_wr_on (ft_wrBlk_abs hval hw₂ (f₂ ▸ f₁ ▸ hfr)
            (by omega : 4 * L.rdUnresStack s₀.mem lastIdx + 1 < 4 * L.maxBlks)
            ((hidx.trans_le hu_le).trans_le hpb.2.2.2.2.2.2.1)) g₂).frame_mono
            Set.subset_union_right)
        (fun hnl => by
          rw [ite_eq_right hnl]
          exact (Memory.FramedTriple.pure ⟨rfl, rfl, hw₂, g₂⟩).mono (Nat.zero_le _)
            fun _ _ h => h)).mono (by decide) fun _ _ h => h

/-- Parameter-free `RealizesBounded .exact` certificate for `unresRemoveAtProg`. -/
theorem realizesBounded_unresRemoveAt :
    RealizesBounded .exact unresRemoveAtProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, idx) s => L.Valid w ∧ L.inFrontier s.frontier ∧ 0 < s.mem (L.hdrBase + 1) ∧
        s.mem (L.hdrBase + 1) ≤ L.maxBlks ∧ idx < s.mem (L.hdrBase + 1) ∧
        L.rdUnresStack s.mem (s.mem (L.hdrBase + 1) - 1) < L.maxBlks) (fun _ _ => 0) := by
  have hbk_r := realizesBounded_rdBlkArr
  have hbk_w := realizesBounded_wrBlkArr
  realize
  all_goals
    rcases d with ⟨L, idx⟩
    obtain ⟨hval, hfr, hu0, hu_le, hidx, hPl⟩ := h
    have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have h11 := hval.eleven_le_w
    have hf : L.hdrBase + 8 < 2 ^ w := hval.hwEq ▸ hval.hfitRegs.1
    have := hval.bounds_for_omega
    have hP_fit : Fits w (L.rdUnresStack s.mem (s.mem (L.hdrBase + 1) - 1)) :=
      hPl.trans hval.fits_maxBlks
    simp only [clientResult_rdBlkArrProg] at *
    dsimp only [BlockPoolLayout.rdUnresStack] at *
  all_goals
    have h16 : 16 * L.M * L.K = 2 * (8 * L.M * L.K) := by ring
    unfold Fits at *
    omega

/-- Push tail-block ID `tb` back onto `freeTbStack` (`cost ≤ 6`). -/
@[expose] def freeTbProg : BlockPoolLayout × ℕ → Memory.Prog Unit
  | (L, tb) => do
    let ft ← Memory.read (L.hdrBase + 3)
    wrTailRingIdxProg (L, (6 * L.M * L.K + 2 * ft, tb))
    Memory.write (L.hdrBase + 3) (ft + 1)

private theorem freeTbProg_framedTriple_abs {w tb : ℕ} {L : BlockPoolLayout} {s₀ : Memory.State}
    (hval : L.Valid w) (hwf : Memory.WellFormed w s₀) (hfr : L.inFrontier s₀.frontier)
    (htb : tb < 8 * L.M) (hft : s₀.mem (L.hdrBase + 3) < 8 * L.M) :
    let ft := s₀.mem (L.hdrBase + 3)
    Memory.FramedTriple w s₀ (freeTbProg (L, tb)) 6 (L.hdrReg ∪ L.tailRingReg)
      (AbsPost L hval s₀
        (Function.update (Function.update ((L.packedLayout hval).abs s₀.mem)
          (.tailRing (6 * L.M * L.K + 2 * ft)) tb) (.hdr 3) (ft + 1))) := by
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hft_fit : Fits w (s₀.mem (L.hdrBase + 3) + 1) :=
    lt_of_le_of_lt hft
      ((Nat.le_mul_of_pos_right (8 * L.M) hval.K_pos).trans_lt
        ((Nat.mul_le_mul_right L.K (by omega : 8 * L.M ≤ 16 * L.M)).trans_lt hval.fit_tailOwner))
  unfold freeTbProg
  refine Memory.FramedTriple.read_bind (c := 5) (by omega) ?_
  exact ft_abs_wr (ft_wrTailRing_abs hval hwf hfr (BlockPoolLayout.tb_idx_lt hft).1
      (htb.trans_le (ptr_bounds hval).2.2.2.1)) rfl Set.subset_union_right Set.subset_union_left
    fun _ f₁ hw₁ g₁ =>
    ft_wr_on (ft_wrHdr_abs hval hw₁ (f₁ ▸ hfr) (j := 3) (by decide) hft_fit) g₁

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
  (freeTbProg_framedTriple_abs hval hwf hfr htb hft).mono le_rfl
    fun _ t ⟨hr, fr, hwt, habs⟩ => by
      have htr : ∀ {ix}, ix < L.tailRingCap → ix ≠ 6 * L.M * L.K + 2 * s₀.mem (L.hdrBase + 3) →
          readPacked L.tailRingBase L.ptrBits L.w t.mem ix =
            readPacked L.tailRingBase L.ptrBits L.w s₀.mem ix := fun hix _ => by
        rw [← L.abs_tailRing hval hix, habs]
        simp only [Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
          Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.tailRing.inj)]
        update_simp using L.abs_tailRing hval hix
      refine ⟨hr, fr, hwt,
        L.hdr_eq_of_abs hval hwt (by decide) (by rw [habs, Function.update_self]),
        fun j hj _ => L.hdr_eq_of_abs hval hwt hj (by
          rw [habs]
          simp only [Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
            Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.hdr.inj)]
          update_simp using L.abs_hdr hval hj (hval.hwEq ▸ hwf.mem_fits _)),
        by
          rw [BlockPoolLayout.rdFreeTbStack,
            ← L.abs_tailRing hval (BlockPoolLayout.tb_idx_lt hft).1, habs]
          simp only [Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
            Function.update_self],
        fun i hi _ => htr (BlockPoolLayout.tb_idx_lt hi).1 (by omega),
        fun b hb rk hrk => htr (BlockPoolLayout.tailRing_idx_lt hb hrk)
          (BlockPoolLayout.tailRing_slot_ne_tb hb hrk).symm,
        fun tb' htb' => htr (BlockPoolLayout.tb_idx_lt htb').2 (by omega)⟩

/-- Bounded realization for `freeTbProg`. -/
theorem realizesBounded_freeTb :
    RealizesBounded .exact freeTbProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := Unit))
      (fun w (L, tb) s => L.Valid w ∧ L.inFrontier s.frontier ∧ tb < 8 * L.M ∧
        s.mem (L.hdrBase + 3) < 8 * L.M) (fun _ _ => 0) := by
  have htr := realizesBounded_wrTailRingIdx
  realize
  all_goals
    rcases d with ⟨L, tb⟩
    obtain ⟨hval, hfr, htb, hft⟩ := h
    have hb := (BlockPoolLayout.inFrontier_bounds hfr).1
    have h11 := hval.eleven_le_w
    have hf : L.hdrBase + 8 < 2 ^ w := hval.hwEq ▸ hval.hfitRegs.1
    have := hval.bounds_for_omega
    have := hval.fits_tailRingCap
    have htr_lt := (BlockPoolLayout.tb_idx_lt hft).1
    dsimp only at *
  all_goals
    have h8M : 8 * L.M < 2 ^ w :=
      (Nat.le_mul_of_pos_right (8 * L.M) hval.K_pos).trans_lt
        ((Nat.mul_le_mul_right L.K (by omega : 8 * L.M ≤ 16 * L.M)).trans_lt hval.fit_tailOwner)
    have htr_fit := htr_lt.trans hval.fits_tailRingCap
    unfold Fits at *
    omega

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
  have hcv := hbal.core
  have hK := hrep.K_eq
  have hb_bp : b < bp.M := hrep.M_eq ▸ hb
  obtain ⟨hr_pos, hcur_le⟩ := (hbal.hyst b hb_bp).pos_r_and_actCur_lt hcnt
  have hrm1 : bp.r b - 1 < bp.r b := Nat.sub_lt hr_pos Nat.one_pos
  have hlive : bp.LiveTail (bp.popEndCoord b) := ⟨b, hb_bp, bp.r b - 1, hcur_le, hrm1, rfl⟩
  have hbc_le := hrep.bktCount_le_nSide hcv hb
  have hn_pos : 0 < bp.nSide := lt_of_lt_of_le hcnt hbc_le
  have hrk := BlockPoolLayout.tailRing_idx_lt hb
    (rk := (bp.head b + (bp.r b - 1)) % (6 * L.K))
    (Nat.mod_lt _ (Nat.mul_pos (by decide) hval.K_pos))
  have htr := hrep.bkt_tailRing b hb (bp.r b - 1) hcur_le hrm1
  refine ⟨hr_pos, hcur_le, hlive, hn_pos, hbc_le, hrk, ?_⟩
  simpa only [BlockPoolState.popEndCoord, hK] using htr

private theorem popTop_read_aux {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {m : ℕ → ℕ} (hval : L.Valid w) (hrep : BlockPoolRep L bp m) (hbal : bp.Balanced)
    (hn : 0 < bp.nSide) :
    (0 < bp.rem → 4 * bp.bFull + 2 < 4 * L.maxBlks ∧ Fits w (4 * bp.bFull + 2) ∧
      readPacked L.blkBase L.ptrBits L.w m (4 * bp.bFull + 2) = bp.blkMeta2 bp.bFull ∧
      bp.blkMeta2 bp.bFull * L.K + (bp.rem - 1) < 2 ^ w ∧
      Fits w (bp.blkMeta2 bp.bFull)) ∧
    (bp.rem = 0 → 1 ≤ bp.bFull ∧ 4 * (bp.bFull - 1) + 2 < 4 * L.maxBlks ∧
      Fits w (4 * (bp.bFull - 1) + 2) ∧
      readPacked L.blkBase L.ptrBits L.w m (4 * (bp.bFull - 1) + 2) = bp.blkMeta2 (bp.bFull - 1) ∧
      bp.blkMeta2 (bp.bFull - 1) * L.K + (L.K - 1) < 2 ^ w ∧
      Fits w (bp.blkMeta2 (bp.bFull - 1))) := by
  have hK := hrep.K_eq
  have hcv := hbal.core
  have hbf_lt : bp.bFull < L.maxBlks := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  have mk : ∀ P off, P ≤ bp.bFull → (bp.blkTag P = 0 ∨ bp.blkTag P = 2) → off < bp.K →
      4 * P + 2 < 4 * L.maxBlks ∧ Fits w (4 * P + 2) ∧
      readPacked L.blkBase L.ptrBits L.w m (4 * P + 2) = bp.blkMeta2 P ∧
      bp.blkMeta2 P * L.K + off < 2 ^ w ∧ Fits w (bp.blkMeta2 P) := fun P off hP ht hoff => by
    have hm2 : readPacked L.blkBase L.ptrBits L.w m (4 * P + 2) = bp.blkMeta2 P :=
      hrep.blkMeta2 P hP
    have htb_lt := (hcv.tbAlloc.tb_fwd P hP ht).1.trans_le hcv.tbAlloc.tbHighWater_le_max
    have h_le : bp.blkMeta2 P * bp.K + off < 8 * bp.M * bp.K := by
      rw [Nat.mul_comm (bp.blkMeta2 P)]
      exact Nat.mul_add_lt_mul_of_lt_of_lt htb_lt hoff
    have h8_16 : 8 * bp.M * bp.K ≤ 16 * L.M * L.K := by
      rw [hrep.M_eq, hK]
      exact Nat.mul_le_mul_right L.K (by omega)
    exact ⟨by omega, (by omega : 4 * P + 2 < 4 * L.maxBlks).trans hval.hfitBlk, hm2, by
      rw [← hK]
      exact (h_le.trans_le h8_16).trans (hval.hwEq ▸ hval.fit_tailOwner),
      hm2 ▸ hval.fits_readPacked_ptr⟩
  refine ⟨fun _ => mk _ _ le_rfl (Or.inl hcv.blkTag_top)
      (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt bp.nSide hcv.K_pos)),
    fun hr0 => ?_⟩
  have htop := hbal.rem_zero_top_block hn hr0
  exact ⟨htop.1, hK ▸ mk _ _ (Nat.sub_le ..) (Or.inl htop.2.1) (Nat.sub_lt hcv.K_pos Nat.one_pos)⟩

private theorem prepPop_read_t2_ft {w : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {s₀ : Memory.State} (hval : L.Valid w) (hfr : L.inFrontier s₀.frontier)
    (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced) (hn : 0 < bp.nSide) :
    Memory.FramedTriple w s₀ (prepPopT2Prog (L, bp.nSide)) 2 ∅ fun r t =>
      r = bp.popTopCoord ∧ t = s₀ := by
  have hK := hrep.K_eq
  have hax := popTop_read_aux hval hrep hbal hn
  have hbf_eq : bp.nSide / L.K = bp.bFull := by rw [← hK, BlockPoolState.bFull]
  unfold prepPopT2Prog
  dsimp only
  rw [hbf_eq]
  by_cases hr : 0 < bp.nSide % L.K
  · have hr' : 0 < bp.rem := by simpa only [BlockPoolState.rem, hK] using hr
    obtain ⟨hlt, _, hrd, _, _⟩ := hax.1 hr'
    have hft := hrd ▸ ft_rdBlk hval hfr hlt
    framed_triple [hr]
    refine ⟨?_, rfl⟩
    unfold BlockPoolState.popTopCoord BlockPoolState.rem
    rw [ite_eq_left (hK ▸ hr), hK]
  · have hr0 : bp.rem = 0 := by
      have : bp.rem = bp.nSide % L.K := by rw [BlockPoolState.rem, hK]
      omega
    obtain ⟨_, hlt, _, hrd, _, _⟩ := hax.2 hr0
    have hft := hrd ▸ ft_rdBlk hval hfr hlt
    framed_triple [hr]
    refine ⟨?_, rfl⟩
    unfold BlockPoolState.popTopCoord BlockPoolState.rem
    rw [ite_eq_right (hK ▸ hr), hK]

/-- Framed correctness-and-cost triple for `prepPopBktBackMetaProg` (`cost ≤ 56`). -/
theorem prepPopBktBackMetaProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) :
    Memory.FramedTriple w s₀ (prepPopBktBackMetaProg (L, b)) 56 L.footprint fun r t =>
      r = encOptSwap (bp.prepPopBktBack b).2 ∧ t.frontier = s₀.frontier ∧
      Memory.WellFormed w t ∧ BlockPoolRep L (bp.prepPopBktBack b).1 t.mem ∧
      L.BktMetaOtherFrame s₀.mem t.mem := by
  have hd := hval.disj_pairs
  have hpe := popEnd_live_facts hval hrep hbal hb hcnt
  have hpt := hbal.popTopCoord_live_and_phys hpe.2.2.2.1
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hrd1 := (hrep.bkt_r b hb) ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega))
  have hrd2 := (hrep.bkt_head b hb) ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 2) (by omega))
  have htr_e : readPacked L.tailRingBase L.ptrBits L.w s₀.mem
      (b * (6 * L.K) + (bp.head b + (bp.r b - 1)) % (6 * L.K)) = bp.popEndCoord b :=
    hpe.2.2.2.2.2.2
  have hrd3 := htr_e ▸ ft_rdTailRing hval hfr hpe.2.2.2.2.2.1
  have ht2 := prepPop_read_t2_ft hval hfr hrep hbal hpe.2.2.2.1
  obtain ⟨_, _, -, -, hsw, hm, h1, h2, h3, h4⟩ :=
    (swapTailCoordsProg_framedTriple hval hwf hfr hrep hbal.core hpe.2.2.1 hpt.1).exists_eq
  unfold prepPopBktBackMetaProg
  framed_triple [hrep.hdr_nSide]
  · exact Set.union_subset L.reg_sub_fp.2.2.2.1 L.reg_sub_fp.2.2.2.2.2
  · exact ⟨h1, h2, h3, h4, BlockPoolLayout.BktMetaOtherFrame.of_modifies_disj hval hfr
      (Disjoint.union_left hd.2.1.2.1.symm hd.2.1.2.2.2.symm) hm⟩

private theorem realizesBounded_prepPopT2 :
    RealizesBounded .exact prepPopT2Prog
      (WordEncoding.encode (α := BlockPoolLayout × ℕ)) (WordEncoding.encode (α := ℕ))
      (fun w (L, nSide) s => ∃ bp : BlockPoolState, L.Valid w ∧ L.inFrontier s.frontier ∧
        BlockPoolRep L bp s.mem ∧ bp.Balanced ∧ nSide = bp.nSide ∧ 0 < bp.nSide)
      (fun _ _ => 0) := by
  have hbk := realizesBounded_rdBlkArr
  realize
  all_goals
    rcases d with ⟨L, nSide⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hbal, rfl, hn_pos⟩ := h
    have hK := hrep.K_eq
    have hax := popTop_read_aux hval hrep hbal hn_pos
    have hbf_eq : bp.nSide / L.K = bp.bFull := by rw [← hK, BlockPoolState.bFull]
    have hns_f : Fits w bp.nSide := hval.hwEq ▸ hrep.nSide_fits
    have := hval.bounds_for_omega
    try simp only [clientResult_rdBlkArrProg] at *
    rw [hbf_eq] at *
  all_goals first
    | exact hval | exact hval.K_pos.ne'
    | (unfold Fits at *
       omega)
    | (have hrem : 0 < bp.rem := by simpa only [BlockPoolState.rem, hK] using hc
       obtain ⟨hlt, _, hrd, hlt_w, _⟩ := hax.1 hrem
       rw [BlockPoolState.rem, hK] at hlt_w
       rw [hrd] at *
       unfold Fits at *
       omega)
    | (have hr0 : bp.rem = 0 := by
         rw [BlockPoolState.rem, hK]
         omega
       obtain ⟨_, hlt, _, hrd, hlt_w, _⟩ := hax.2 hr0
       rw [hrd] at *
       unfold Fits at *
       omega)

/-- Parameter-free `RealizesBounded .exact` certificate for `prepPopBktBackMetaProg`. -/
theorem realizesBounded_prepPopBktBackMeta :
    RealizesBounded .exact prepPopBktBackMetaProg
      (WordEncoding.encode (α := BlockPoolLayout × ℕ))
      (WordEncoding.encode (α := ℕ × (ℕ × ℕ)))
      PrepPopBktBackMetaPre (fun _ _ => 0) := by
  have hbm := realizesBounded_rdBktMeta
  have htr := realizesBounded_rdTailRingIdx
  have ht2 := realizesBounded_prepPopT2
  have hsw := realizesBounded_swapTailCoords
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hbal, hb, hcnt⟩ := h
    have hK := hrep.K_eq
    have hpe := popEnd_live_facts hval hrep hbal hb hcnt
    have hpe_r : readPacked L.tailRingBase L.ptrBits L.w s.mem (b * (6 * L.K) +
        (bp.head b + (bp.r b - 1)) % (6 * L.K)) = bp.popEndCoord b := hpe.2.2.2.2.2.2
    obtain ⟨ht2_res, ht2_st⟩ :=
      (framedTriple_iff_realization.mp (prepPop_read_t2_ft hval hfr hrep hbal hpe.2.2.2.1)).2.2.2
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have : L.hdrBase + 8 < 2 ^ w := hval.hwEq ▸ hval.hfitRegs.1
    have := hval.bounds_for_omega
    have := hK.symm ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.1
    have := hK.symm ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.2.1
    have : 12 * L.K ≤ 16 * L.M * L.K := Nat.mul_le_mul_right L.K (by omega)
    repeat rw [clientState_rdBktMetaProg] at *
    repeat rw [clientState_rdTailRingIdxProg] at *
    try simp only [clientResult_rdBktMetaProg, clientResult_rdTailRingIdxProg] at *
    try rw [show s.mem L.hdrBase = bp.nSide from by
      simpa only [Nat.add_zero] using hrep.hdr_nSide] at *
    rw [ht2_st] at *
    rw [ht2_res] at *
    try rw [hrep.bkt_r b hb] at *
    try rw [hrep.bkt_head b hb] at *
    rw [hpe_r] at *
  all_goals first
    | exact hval | exact hval.fits_6K | exact (Nat.mul_ne_zero (by decide) hval.K_pos.ne')
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (by omega)
    | exact hpe.2.2.2.2.2.1 | exact hpe.2.2.2.2.2.1.trans hval.fits_tailRingCap
    | exact ⟨bp, hval, hfr, hrep, hbal, rfl, hpe.2.2.2.1⟩
    | exact ⟨bp, hval, hfr, hrep, hbal.core, hpe.2.2.1,
        (hbal.popTopCoord_live_and_phys hpe.2.2.2.1).1⟩
    | (have := hval.fit_tailOwner
       have := hpe.1
       have : Fits w (bp.r b) := hrep.bkt_r b hb ▸ hval.fits_readPacked_ptr
       have : Fits w (bp.head b) := hrep.bkt_head b hb ▸ hval.fits_readPacked_ptr
       have := hpe.2.2.2.2.2.1.trans hval.fits_tailRingCap
       have : Fits w bp.nSide := hval.hwEq ▸ hrep.nSide_fits
       unfold Fits at *
       omega)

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

private theorem commitPop_liveTail_back {bp : BlockPoolState} (b t' : ℕ)
    (ht : (bp.commitPopBktBack b).LiveTail t') : bp.LiveTail t' := by
  rcases ht with ⟨b', hb', k', hk1, hk2, htr⟩
  unfold BlockPoolState.commitPopBktBack at hb' hk1 hk2 htr
  split_ifs at hb' hk1 hk2 htr <;>
    (dsimp only at hb' hk1 hk2 htr
     rw [BlockPoolState.actCur_of_eq rfl rfl] at hk1
     by_cases he : b' = b
     · subst he
       rw [Function.update_self] at hk2
       exact ⟨b', hb', k', hk1, by omega, htr⟩
     · rw [Function.update_of_ne he] at hk2
       exact ⟨b', hb', k', hk1, hk2, htr⟩)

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
  have hK := hrep.K_eq
  have hb_bp : b < bp.M := hrep.M_eq ▸ hb
  obtain ⟨hr_pos, _⟩ := (hbal.hyst b hb_bp).pos_r_and_actCur_lt hcnt
  have hn_pos : 0 < bp.nSide := lt_of_lt_of_le hcnt (hrep.bktCount_le_nSide hcv hb)
  have hbf_lt : bp.bFull < L.maxBlks := hcv.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
  refine ⟨hr_pos, hn_pos, ?_, ?_⟩
  · intro hr
    unfold BlockPoolState.commitPopBktBack
    rw [ite_eq_left hr]
    change (bp.nSide - 1) / bp.K = bp.bFull
    have hsub : bp.nSide - 1 = bp.rem - 1 + bp.bFull * bp.K := by
      have := bp.nSide_eq
      omega
    have hlt : bp.rem - 1 < bp.K := by
      have : bp.rem < bp.K := Nat.mod_lt bp.nSide hcv.K_pos
      omega
    rw [hsub, Nat.add_mul_div_right _ _ hcv.K_pos, Nat.div_eq_of_lt hlt, Nat.zero_add]
  · intro hr0
    obtain ⟨hBf, ht0, _, hlast⟩ := hbal.rem_zero_top_block hn_pos hr0
    have hpos := (hcv.unres_bwd (bp.bFull - 1) (by omega) ht0).1
    have hu_le : bp.unresLen ≤ L.maxBlks := hcv.unresLen_le_bFull.trans hbf_lt.le
    have hPl : bp.unresStack (bp.unresLen - 1) < L.maxBlks :=
      (hcv.unres_fwd _ (Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hpos) Nat.one_pos)).1.trans
        hbf_lt
    have htb_lt : bp.blkMeta2 bp.bFull < 8 * L.M :=
      hrep.M_eq ▸ ((hcv.tbAlloc.tb_fwd bp.bFull le_rfl (Or.inl hcv.blkTag_top)).1.trans_le
        hcv.tbAlloc.tbHighWater_le_max)
    have hft_lt : bp.freeTbTop < 8 * L.M :=
      hrep.M_eq ▸ hcv.freeTb_push_lt le_rfl (Or.inl hcv.blkTag_top)
    have hbf' : (bp.commitPopBktBack b).bFull = bp.bFull - 1 := by
      unfold BlockPoolState.commitPopBktBack
      rw [ite_eq_right (by omega : ¬ 0 < bp.rem)]
      change (bp.nSide - 1) / bp.K = bp.bFull - 1
      rw [hlast, Nat.mul_add_div_of_lt _ (Nat.sub_lt hcv.K_pos Nat.one_pos)]
    exact ⟨hBf, ht0, hpos, Nat.lt_of_le_of_lt (Nat.zero_le _) hpos, hu_le, hPl, htb_lt,
      hft_lt, hbf'⟩

private abbrev commitPopWrite2Upd (L : BlockPoolLayout) (g : BlockPoolCell → ℕ)
    (b n_new r_new : ℕ) : BlockPoolCell → ℕ :=
  Function.update (Function.update g (.hdr 0) n_new) (.bktMeta (L.bktStride * b + 1)) r_new

private abbrev commitPopElsePreUpd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
    (bp : BlockPoolState) : BlockPoolCell → ℕ :=
  let g₁ := Function.update (Function.update g₀
    (.tailRing (6 * L.M * L.K + 2 * bp.freeTbTop)) (bp.blkMeta2 bp.bFull))
    (.hdr 3) (bp.freeTbTop + 1)
  let pos := bp.blkMeta1 (bp.bFull - 1)
  let lastIdx := bp.unresLen - 1
  let P_last := bp.unresStack lastIdx
  let g₂ := Function.update (Function.update g₁ (.hdr 1) lastIdx) (.blk (4 * pos + 3)) P_last
  if pos < lastIdx then Function.update g₂ (.blk (4 * P_last + 1)) pos else g₂

private abbrev commitPopUpd (L : BlockPoolLayout) (g₀ : BlockPoolCell → ℕ)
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

private theorem commitPop_bkt_abs {w b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hval : L.Valid w) (a₀ : BlockPoolAbsRep L bp g₀)
    (hg : g = commitPopUpd L g₀ bp b) :
    let bp' := bp.commitPopBktBack b
    (∀ b' < L.M, ∀ j < 5, (j = 4 → bp'.actCode b' ≠ 0) →
      g (.bktMeta (L.bktStride * b' + j)) = bp'.bktMetaVal b' j) ∧
    (∀ b' < L.M, ∀ vp < bp'.q b', g (.slabOf (b' * L.maxSlabs + vp)) = bp'.slabOf b' vp) ∧
    (∀ b' < L.M, ∀ k, bp'.actCur b' ≤ k → k < bp'.r b' →
      g (.tailRing (b' * (6 * L.K) + (bp'.head b' + k) % (6 * L.K))) =
        bp'.tailRing b' ((bp'.head b' + k) % (6 * L.K))) ∧
    (∀ u, bp'.LiveTail u →
      g (.tailOwner (2 * u)) = bp'.tailOwnerBkt u ∧
      g (.tailOwner (2 * u + 1)) = bp'.tailOwnerRing u) := by
  have hf : (bp.commitPopBktBack b).q = bp.q ∧
      (bp.commitPopBktBack b).r = Function.update bp.r b (bp.r b - 1) ∧
      (bp.commitPopBktBack b).head = bp.head ∧ (bp.commitPopBktBack b).actCode = bp.actCode ∧
      (bp.commitPopBktBack b).actBlk = bp.actBlk ∧ (bp.commitPopBktBack b).slabOf = bp.slabOf ∧
      (bp.commitPopBktBack b).tailRing = bp.tailRing ∧
      (bp.commitPopBktBack b).tailOwnerBkt = bp.tailOwnerBkt ∧
      (bp.commitPopBktBack b).tailOwnerRing = bp.tailOwnerRing ∧
      (∀ b', (bp.commitPopBktBack b).actCur b' = bp.actCur b') := by
    unfold BlockPoolState.commitPopBktBack
    split_ifs <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      fun _ => BlockPoolState.actCur_of_eq rfl rfl⟩
  refine ⟨fun b' hb' j hj h4 => ?_, fun b' hb' vp hvp => ?_, fun b' hb' k hk1 hk2 => ?_,
    fun u hu => ?_⟩
  · simp only [hg, commitPopUpd, commitPopWrite2Upd, commitPopElsePreUpd, ite_apply,
      Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_self,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.bktMeta.inj)]
    by_cases he : b' = b
    · subst he
      match j, hj with
      | 1, _ =>
        rw [BlockPoolState.bktMetaVal, hf.2.1]
        update_simp
      | 0, _ | 2, _ | 3, _ | 4, _ =>
        update_simp using (a₀.bktMeta b' hb' _ (by decide) (hf.2.2.2.1 ▸ h4)).trans
          (by simp [BlockPoolState.bktMetaVal, hf.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1])
    · have := hval.hbktStride
      update_simp using (a₀.bktMeta b' hb' j hj (hf.2.2.2.1 ▸ h4)).trans (by
        match j, hj with
        | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ =>
          simp [BlockPoolState.bktMetaVal, hf.1, hf.2.1, hf.2.2.1, hf.2.2.2.1, hf.2.2.2.2.1, he])
  · simp only [hg, commitPopUpd, commitPopWrite2Upd, commitPopElsePreUpd, ite_apply,
      Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_self]
    exact hf.2.2.2.2.2.1 ▸ a₀.bkt_slabOf b' hb' vp (hf.1 ▸ hvp)
  · have hne_tb := (BlockPoolLayout.tailRing_slot_ne_tb (i := 2 * bp.freeTbTop) hb'
      (Nat.mod_lt ((bp.commitPopBktBack b).head b' + k)
        (Nat.mul_pos (by decide : 0 < 6) hval.K_pos))).symm
    simp only [hg, commitPopUpd, commitPopWrite2Upd, commitPopElsePreUpd, ite_apply,
      Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_self,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.tailRing.inj), hne_tb]
    rw [hf.2.2.1, hf.2.2.2.2.2.2.1]
    rw [hf.2.2.2.2.2.2.2.2.2 b'] at hk1
    rw [hf.2.1] at hk2
    have hlt : k < bp.r b' := by
      by_cases he : b' = b
      · subst he
        rw [Function.update_self] at hk2
        omega
      · rw [Function.update_of_ne he] at hk2
        exact hk2
    exact a₀.bkt_tailRing b' hb' k hk1 hlt
  · simp only [hg, commitPopUpd, commitPopWrite2Upd, commitPopElsePreUpd, ite_apply,
      Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_self]
    have hlive := commitPop_liveTail_back b u hu
    exact ⟨hf.2.2.2.2.2.2.2.1 ▸ a₀.tailOwnerBkt u hlive,
      hf.2.2.2.2.2.2.2.2.1 ▸ a₀.tailOwnerRing u hlive⟩

private theorem commitPop_else_hdr_blk_tb_abs {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hr : ¬ 0 < bp.rem)
    (hbf : (bp.commitPopBktBack b).bFull = bp.bFull - 1)
    (a₀ : BlockPoolAbsRep L bp g₀) (hg : g = commitPopUpd L g₀ bp b) :
    let bp' := bp.commitPopBktBack b
    (∀ j < 8, g (.hdr j) = bp'.hdrVal j) ∧
    (∀ P ≤ bp'.bFull, g (.blk (4 * P)) = bp'.blkTag P ∧
      (P < bp'.bFull → g (.blk (4 * P + 1)) = bp'.blkMeta1 P) ∧
      g (.blk (4 * P + 2)) = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, g (.blk (4 * i + 3)) = bp'.unresStack i) ∧
    (∀ i < bp'.freeTbTop, g (.tailRing (6 * L.M * L.K + 2 * i)) = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      g (.tailRing (6 * L.M * L.K + 2 * bp'.blkMeta2 P + 1)) =
        bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  rw [commitPopUpd, ite_eq_right hr] at hg
  dsimp only
  unfold BlockPoolState.commitPopBktBack at hbf ⊢
  rw [ite_eq_right hr] at hbf ⊢
  dsimp only [BlockPoolState.freeTb, BlockPoolState.unresRemoveAt] at hbf ⊢
  have hblk : ∀ ix, g (.blk ix) =
      if bp.blkMeta1 (bp.bFull - 1) < bp.unresLen - 1 then
        Function.update (Function.update (fun i => g₀ (.blk i))
          (4 * bp.blkMeta1 (bp.bFull - 1) + 3) (bp.unresStack (bp.unresLen - 1)))
          (4 * bp.unresStack (bp.unresLen - 1) + 1) (bp.blkMeta1 (bp.bFull - 1)) ix
      else
        Function.update (fun i => g₀ (.blk i)) (4 * bp.blkMeta1 (bp.bFull - 1) + 3)
          (bp.unresStack (bp.unresLen - 1)) ix := fun _ => by
    simp only [hg, commitPopWrite2Upd, commitPopElsePreUpd, ite_apply, Function.update_of_ne, ne_eq,
      reduceCtorEq, not_false_eq_true,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.blk.inj)]
  have htr : ∀ ix, g (.tailRing ix) = Function.update (fun i => g₀ (.tailRing i))
      (6 * L.M * L.K + 2 * bp.freeTbTop) (bp.blkMeta2 bp.bFull) ix := fun _ => by
    simp only [hg, commitPopWrite2Upd, commitPopElsePreUpd, ite_apply, Function.update_of_ne,
      ne_eq, reduceCtorEq, not_false_eq_true, ite_self,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.tailRing.inj)]
  refine ⟨fun j hj => ?_, fun P hP => ?_, fun i hi => ?_, fun i hi => ?_, fun P hP ht => ?_⟩
  · simp only [hg, commitPopWrite2Upd, commitPopElsePreUpd, ite_apply, Function.update_of_ne,
      ne_eq, reduceCtorEq, not_false_eq_true, ite_self,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.hdr.inj)]
    match j, hj with
    | 0, _ | 1, _ | 3, _ => update_simp
    | 2, _ | 4, _ | 5, _ | 6, _ | 7, _ => update_simp using a₀.hdr _ (by decide)
  · rw [hbf] at hP
    rw [hblk, hblk, hblk]
    refine ⟨by split_ifs <;> update_simp using a₀.blkTag P (by omega),
      fun hPlt => by
        rw [hbf] at hPlt
        split_ifs with hlt
        · rcases eq_or_ne P (bp.unresStack (bp.unresLen - 1)) with rfl | hne <;>
            first | update_simp using a₀.blkMeta1 P (by omega) | update_simp
        · update_simp using a₀.blkMeta1 P (by omega),
      by split_ifs <;> update_simp using a₀.blkMeta2 P (by omega)⟩
  · rw [hblk]
    rcases eq_or_ne i (bp.blkMeta1 (bp.bFull - 1)) with rfl | hne
    · rw [ite_eq_left hi]
      update_simp
    · split_ifs <;> update_simp using a₀.unresStack i (by omega)
  · rw [htr]
    rcases eq_or_ne i bp.freeTbTop with rfl | hne
    · update_simp
    · update_simp using a₀.freeTbStack i (by omega)
  · rw [hbf] at hP
    rw [htr]
    update_simp using a₀.tbPhysBlk P (by omega) ht

private theorem commitPop_hdr_blk_tb_abs {b : ℕ} {L : BlockPoolLayout} {bp : BlockPoolState}
    {g₀ g : BlockPoolCell → ℕ} (hbf_then : 0 < bp.rem → (bp.commitPopBktBack b).bFull = bp.bFull)
    (hbf_else : bp.rem = 0 → (bp.commitPopBktBack b).bFull = bp.bFull - 1)
    (a₀ : BlockPoolAbsRep L bp g₀) (hg : g = commitPopUpd L g₀ bp b) :
    let bp' := bp.commitPopBktBack b
    (∀ j < 8, g (.hdr j) = bp'.hdrVal j) ∧
    (∀ P ≤ bp'.bFull, g (.blk (4 * P)) = bp'.blkTag P ∧
      (P < bp'.bFull → g (.blk (4 * P + 1)) = bp'.blkMeta1 P) ∧
      g (.blk (4 * P + 2)) = bp'.blkMeta2 P) ∧
    (∀ i < bp'.unresLen, g (.blk (4 * i + 3)) = bp'.unresStack i) ∧
    (∀ i < bp'.freeTbTop, g (.tailRing (6 * L.M * L.K + 2 * i)) = bp'.freeTbStack i) ∧
    (∀ P ≤ bp'.bFull, (bp'.blkTag P = 0 ∨ bp'.blkTag P = 2) →
      g (.tailRing (6 * L.M * L.K + 2 * bp'.blkMeta2 P + 1)) =
        bp'.tbPhysBlk (bp'.blkMeta2 P)) := by
  by_cases hr : 0 < bp.rem
  · have hbf := hbf_then hr
    rw [commitPopUpd, ite_eq_left hr] at hg
    dsimp only
    unfold BlockPoolState.commitPopBktBack at hbf ⊢
    rw [ite_eq_left hr] at hbf ⊢
    have hblk : ∀ ix, g (.blk ix) = g₀ (.blk ix) := fun _ => by
      simp only [hg, commitPopWrite2Upd, Function.update_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]
    have htr : ∀ ix, g (.tailRing ix) = g₀ (.tailRing ix) := fun _ => by
      simp only [hg, commitPopWrite2Upd, Function.update_of_ne, ne_eq, reduceCtorEq,
        not_false_eq_true]
    refine ⟨fun j hj => ?_,
      fun P hP => ⟨(hblk _).trans (a₀.blkTag P (hbf ▸ hP)),
        fun hP' => (hblk _).trans (a₀.blkMeta1 P (hbf ▸ hP')),
        (hblk _).trans (a₀.blkMeta2 P (hbf ▸ hP))⟩,
      fun i hi => (hblk _).trans (a₀.unresStack i hi),
      fun i hi => (htr _).trans (a₀.freeTbStack i hi),
      fun P hP ht => (htr _).trans (a₀.tbPhysBlk P (hbf ▸ hP) ht)⟩
    simp only [hg, commitPopWrite2Upd, Function.update_of_ne, ne_eq, reduceCtorEq,
      not_false_eq_true,
      Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.hdr.inj)]
    match j, hj with
    | 0, _ => update_simp
    | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => update_simp using a₀.hdr _ (by decide)
  · exact commitPop_else_hdr_blk_tb_abs hr (hbf_else (Nat.eq_zero_of_not_pos hr)) a₀ hg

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
  have hbkt := commitPop_bkt_abs hval a₀ habs
  have hhb := commitPop_hdr_blk_tb_abs hpf.2.2.1
    (fun hr0 => (hpf.2.2.2 hr0).2.2.2.2.2.2.2.2) a₀ habs
  have hbf_le : (bp.commitPopBktBack b).bFull ≤ bp.bFull := by
    by_cases hr : 0 < bp.rem
    · exact (hpf.2.2.1 hr).le
    · exact (hpf.2.2.2 (Nat.eq_zero_of_not_pos hr)).2.2.2.2.2.2.2.2 ▸ Nat.sub_le _ _
  have hstatic : (bp.commitPopBktBack b).M = L.M ∧ (bp.commitPopBktBack b).K = L.K ∧
      (bp.commitPopBktBack b).maxSlabs = L.maxSlabs ∧
      (bp.commitPopBktBack b).nSide = bp.nSide - 1 ∧
      (bp.commitPopBktBack b).q = bp.q ∧ (bp.commitPopBktBack b).unresLen ≤ bp.unresLen ∧
      (bp.commitPopBktBack b).freeTbTop ≤ 8 * L.M ∧
      (bp.commitPopBktBack b).blkTag = bp.blkTag ∧
      (bp.commitPopBktBack b).blkMeta2 = bp.blkMeta2 := by
    unfold BlockPoolState.commitPopBktBack
    split_ifs with hr
    · exact ⟨hrep.M_eq, hrep.K_eq, hrep.maxSlabs_eq, rfl, rfl, le_rfl,
        hrep.M_eq ▸ hbal.core.freeTbTop_le_max, rfl, rfl⟩
    · have hft := (hpf.2.2.2 (Nat.eq_zero_of_not_pos hr)).2.2.2.2.2.2.2.1
      dsimp only [BlockPoolState.freeTb, BlockPoolState.unresRemoveAt]
      exact ⟨hrep.M_eq, hrep.K_eq, hrep.maxSlabs_eq, rfl, rfl, Nat.sub_le _ _, by omega, rfl, rfl⟩
  refine ⟨BlockPoolRep.of_absRep_bounds hval hwt hstatic.1 hstatic.2.1 hstatic.2.2.1
      (hstatic.2.2.2.1 ▸ (Nat.sub_le _ _).trans_lt hrep.nSide_lt)
      (fun b' hb' => hstatic.2.2.2.2.1 ▸ hrep.maxSlabs_eq ▸
        (hbal.core.bkt_bounds b' (hrep.M_eq ▸ hb')).1)
      (hstatic.2.2.2.2.2.1.trans (hbal.core.unresLen_le_bFull.trans hbf_lt.le))
      hstatic.2.2.2.2.2.2.1
      (fun P hP ht => hstatic.2.2.2.2.2.2.2.2 ▸ hrep.M_eq ▸
        (hbal.core.tbAlloc.tb_fwd P (hP.trans hbf_le)
          (hstatic.2.2.2.2.2.2.2.1 ▸ ht)).1.trans_le hbal.core.tbAlloc.tbHighWater_le_max)
      (fun u hu => (hbal.core.liveTail_lt (commitPop_liveTail_back b u hu)).trans_eq
        (by rw [hrep.M_eq, hrep.K_eq]))
      { hdr := hhb.1
        bktMeta := hbkt.1
        bkt_slabOf := hbkt.2.1
        bkt_tailRing := hbkt.2.2.1
        blkTag := fun P hP => (hhb.2.1 P hP).1
        blkMeta1 := fun P hP => (hhb.2.1 P hP.le).2.1 hP
        blkMeta2 := fun P hP => (hhb.2.1 P hP).2.2
        unresStack := hhb.2.2.1
        freeTbStack := hhb.2.2.2.1
        tbPhysBlk := hhb.2.2.2.2
        tailOwnerBkt := fun u hu => (hbkt.2.2.2 u hu).1
        tailOwnerRing := fun u hu => (hbkt.2.2.2 u hu).2 },
    BlockPoolLayout.BktMetaOtherFrame.of_abs hval fun b' _ s hs5 hslt => by
      have := hval.hbktStride
      simp only [habs, commitPopUpd, commitPopWrite2Upd, commitPopElsePreUpd, ite_apply,
        Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true, ite_self,
        Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.bktMeta.inj)]
      update_simp⟩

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
  have hbf_lt : bp.bFull < L.maxBlks := hcv.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hu_le : bp.unresLen ≤ L.maxBlks := hcv.unresLen_le_bFull.trans hbf_lt.le
  have a₀ := hrep.to_absRep hval hwf hcv
  have hblk1 : ∀ {ix}, ix < 4 * L.maxBlks →
      readPacked L.blkBase L.ptrBits L.w s₁.mem ix = (L.packedLayout hval).abs s₀.mem (.blk ix) :=
    fun hix => by
      rw [← L.abs_blk hval hix, g₁]
      simp only [Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  exact ⟨L.hdr_eq_of_abs hval hw₁ (by decide) (by
      rw [g₁]
      simp only [Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true,
        Function.update_apply_of_injective (hf := fun _ _ => BlockPoolCell.hdr.inj)]
      update_simp using a₀.hdr 1 (by decide)),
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
  have hpf := commitPop_pre_facts hrep hbal hb hcnt
  obtain ⟨hBf, _, hpos, hu_pos, hu_le, hPl, htb_lt, hft_lt, _⟩ := hpf.2.2.2 hr0
  have hbf_lt : bp.bFull < L.maxBlks := hbal.core.bFull_lt_maxBlks (hrep.K_eq ▸ hrep.nSide_lt)
  have hrd1 := (show readPacked L.blkBase L.ptrBits L.w s₀.mem (4 * bp.bFull + 2) =
      bp.blkMeta2 bp.bFull from hrep.blkMeta2 bp.bFull le_rfl) ▸
    ft_rdBlk hval hfr (by omega : 4 * bp.bFull + 2 < 4 * L.maxBlks)
  refine Memory.FramedTriple.call_eq (c₂ := 27) hrd1 (Set.empty_subset _) ?_
  refine ft_abs_seq (c₂ := 21) (freeTbProg_framedTriple_abs hval hwf hfr htb_lt
      (hrep.hdr_freeTbTop ▸ hft_lt)) (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.1)
      Set.Subset.rfl fun s₁ f₁ hw₁ g₁ => ?_
  have hfr₁ : L.inFrontier s₁.frontier := f₁ ▸ hfr
  obtain ⟨hs1_u, hs1_b1, hs1_us⟩ :=
    commitPop_after_freeTb hval hwf hw₁ hrep hbal.core hBf hu_pos g₁
  refine Memory.FramedTriple.call_eq (c₂ := 19)
    ((show readPacked L.blkBase L.ptrBits L.w s₁.mem (4 * (bp.bFull - 1) + 1) =
        bp.blkMeta1 (bp.bFull - 1) from hs1_b1) ▸
      ft_rdBlk hval hfr₁ (by omega : 4 * (bp.bFull - 1) + 1 < 4 * L.maxBlks))
    (Set.empty_subset _) ?_
  refine ft_abs_seq (c₂ := 5) (unresRemoveAtProg_framedTriple_abs hval hw₁ hfr₁
      (hs1_u ▸ hu_le) (hs1_u ▸ hpos) (hs1_u ▸ hs1_us ▸ hPl))
      (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.2.2.2.1)
      (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.1) fun s₂ f₂ hw₂ g₂ =>
    (commitPop_write2_abs hval hw₂ (f₂ ▸ hfr₁) hb hns_f hr_lt).mono le_rfl
      fun _ _ ⟨hr_u, ft, hwt, habs⟩ => ⟨hr_u, ft, hwt, by
        rw [habs, g₂, g₁, hrep.hdr_freeTbTop, hs1_u, hs1_us, commitPopUpd,
          ite_eq_right (by omega : ¬ 0 < bp.rem)]⟩

/-- Framed correctness-and-cost triple for `commitPopBktBackMetaProg` (`cost ≤ 32`). -/
theorem commitPopBktBackMetaProg_framedTriple {w b : ℕ} {L : BlockPoolLayout}
    {bp : BlockPoolState} {s₀ : Memory.State} (hval : L.Valid w) (hwf : Memory.WellFormed w s₀)
    (hfr : L.inFrontier s₀.frontier) (hrep : BlockPoolRep L bp s₀.mem) (hbal : bp.Balanced)
    (hb : b < L.M) (hcnt : 0 < bp.bktCount b) :
    Memory.FramedTriple w s₀ (commitPopBktBackMetaProg (L, b)) 32 L.footprint fun r t =>
      r = () ∧ t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
      BlockPoolRep L (bp.commitPopBktBack b) t.mem ∧ L.BktMetaOtherFrame s₀.mem t.mem := by
  have hK := hrep.K_eq
  have hb_hdr := (BlockPoolLayout.inFrontier_bounds hfr).1
  have hns_f : Fits w (bp.nSide - 1) :=
    (Nat.sub_le _ _).trans_lt (hval.hwEq ▸ hrep.nSide_fits)
  have hr_lt : bp.r b - 1 < 2 ^ L.ptrBits :=
    ((Nat.sub_le _ _).trans_lt (hK ▸ (hbal.core.bkt_bounds b (hrep.M_eq ▸ hb)).2.1)).trans_le
      (ptr_bounds hval).2.2.1
  have hrd1 := (hrep.bkt_r b hb) ▸ ft_rdBktMeta hval hfr
    (BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega))
  unfold commitPopBktBackMetaProg
  refine Memory.FramedTriple.read_bind (c := 31) (by omega) ?_
  rw [hrep.hdr_nSide]
  refine Memory.FramedTriple.call_eq (c₂ := 29) hrd1 (Set.empty_subset _) ?_
  by_cases hr : 0 < bp.nSide % L.K
  · have hr' : 0 < bp.rem := by simpa only [BlockPoolState.rem, hK] using hr
    rw [ite_eq_left hr]
    exact ((commitPop_write2_abs hval hwf hfr hb hns_f hr_lt).frame_mono
        (Set.union_subset L.reg_sub_fp.1 L.reg_sub_fp.2.1)).mono (by decide)
      fun _ t ⟨hr_u, ft, hwt, habs⟩ =>
        let ⟨hrep', hbmo⟩ := commitPop_rep_of_abs hval hwf hwt hrep hbal hb hcnt (by
          rw [commitPopUpd, ite_eq_left hr']
          exact habs)
        ⟨hr_u, ft, hwt, hrep', hbmo⟩
  · have hr0 : bp.rem = 0 := by
      rw [BlockPoolState.rem, hK]
      omega
    rw [ite_eq_right hr, show bp.nSide / L.K = bp.bFull by rw [← hK, BlockPoolState.bFull]]
    exact (commitPop_else_abs hval hwf hfr hrep hbal hb hcnt hr0 hns_f hr_lt).mono le_rfl
      fun _ t ⟨hr_u, ft, hwt, habs⟩ =>
        let ⟨hrep', hbmo⟩ := commitPop_rep_of_abs hval hwf hwt hrep hbal hb hcnt habs
        ⟨hr_u, ft, hwt, hrep', hbmo⟩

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
  have hbm_r := realizesBounded_rdBktMeta
  have hbm_w := realizesBounded_wrBktMeta
  have hbk := realizesBounded_rdBlkArr
  have hftb := realizesBounded_freeTb
  have hurm := realizesBounded_unresRemoveAt
  realize
  all_goals
    rcases d with ⟨L, b⟩
    dsimp only at *
    obtain ⟨bp, hval, hfr, hrep, hbal, hb, hcnt⟩ := h
    have hK := hrep.K_eq
    have hpf := commitPop_pre_facts hrep hbal hb hcnt
    have : Fits w bp.bFull := (Nat.div_le_self bp.nSide bp.K).trans_lt (hval.hwEq ▸ hrep.nSide_fits)
    have hr_b := hrep.bkt_r b hb
    unfold BlockPoolLayout.rdBktMeta at hr_b
    have : Fits w (bp.r b) := hr_b ▸ hval.fits_readPacked_ptr
    have := hval.bounds_for_omega
    have := (BlockPoolLayout.inFrontier_bounds hfr).1
    have hbf_lt : bp.bFull < L.maxBlks := hbal.core.bFull_lt_maxBlks (hK ▸ hrep.nSide_lt)
    repeat rw [clientState_rdBktMetaProg] at *
    simp only [clientResult_rdBktMetaProg, BlockPoolLayout.rdBktMeta, hr_b] at *
    try simp only [show s.mem L.hdrBase = bp.nSide from by
      simpa only [Nat.add_zero] using hrep.hdr_nSide] at *
  all_goals first
    | exact hval | exact hfr | exact hval.K_pos.ne'
    | exact BlockPoolLayout.bktMeta_idx_lt hval hb (j := 1) (by omega)
    | exact BlockPoolLayout.bktMeta_idx_fit hval hb (j := 1) (by omega)
    | (unfold Fits at *
       omega)
    | (by_cases hr : 0 < bp.nSide % L.K
       · exact absurd (by simpa only [← hrep.hdr_nSide, Nat.add_zero] using hr) hc
       · have hr0 : bp.rem = 0 := by
           rw [BlockPoolState.rem, hK]
           omega
         obtain ⟨_, _, _, _, _, _, htb_lt, hft_lt, _⟩ := hpf.2.2.2 hr0
         have hbf_eq : bp.nSide / L.K = bp.bFull := by rw [← hK, BlockPoolState.bFull]
         have hblk_bf := hrep.blkMeta2 bp.bFull le_rfl
         have hax := commitPop_else_realize_aux hval hmem hfr hrep hbal hb hcnt hr0
         have hb1 := hax.2.2.1
         unfold BlockPoolLayout.rdBlkMeta1 at hb1
         unfold BlockPoolLayout.rdBlkMeta2 at hblk_bf
         repeat rw [clientState_rdBlkArrProg] at *
         repeat rw [clientResult_rdBlkArrProg] at *
         simp only [hbf_eq, hblk_bf, hb1, hax.2.1, hax.2.2.2.1] at *
         first
         | exact (by omega : 4 * bp.bFull + 2 < 4 * L.maxBlks)
         | exact (by omega : 4 * bp.bFull + 2 < 4 * L.maxBlks).trans hval.hfitBlk
         | exact (by omega : 4 * (bp.bFull - 1) + 1 < 4 * L.maxBlks)
         | exact (by omega : 4 * (bp.bFull - 1) + 1 < 4 * L.maxBlks).trans hval.hfitBlk
         | (rw [hax.2.2.2.2.2] at *
            simp only [hrep.hdr_freeTbTop] at *
            unfold Fits at *
            omega))

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
