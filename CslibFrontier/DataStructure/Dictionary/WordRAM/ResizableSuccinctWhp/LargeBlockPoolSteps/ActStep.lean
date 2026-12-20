/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps.Frame
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Foundations.Logic.Function.UpdateKernel

/-!
# Active-Job Step Preservation for `BlockPoolState`

All definitions and theorems in this module are **original**. They prove `CoreValid` and live
logical-coordinate lookup preservation across `BlockPoolState.actStepOne`, covering both
promotion steps (mid-promotion cursor advance and final slab commit) and demotion steps
(mid-demotion cursor retreat and final block release back onto `unresStack`).

## Main results

* `BlockPoolState.CoreValid.actStepOne_spec`: advancing an active promotion or demotion job
  (assuming `actCode b = K → q b < maxSlabs`) satisfies `StepPreserves`, preserving `CoreValid`,
  `nSide`, `bktCount`, swap bounds `< nSide`, and every live lookup across `applySwaps osw.toList`.

## Implementation notes

The proof splits along the active job mode of bucket `b`:

* Promotion (`1 ≤ actCode b ≤ K`) first aligns the current ring item with slot `cur` of `actBlk b`
  via `swapTailCoords`, then either increments `actCode b` (`promoteMidState`) or commits
  `actBlk b` as a pure slab and frees its tail-block ID (`promoteCommitState`).
* Demotion (`K < actCode b ≤ 2 * K`) binds the retreating active-prefix slot `(actBlk b, cur')`
  into bucket `b`'s tail ring without moving any physical data (`osw = none`), then either
  decrements `actCode b` or pushes `actBlk b` back onto `unresStack`.

Internal helpers used only for active-job stepping remain `private` to keep the public interface
limited to `CoreValid.actStepOne_spec`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure
open Cslib.DataStructure.WordRAM.Resizable
open Function (update_apply update_self update_of_ne update_update_apply_of_ne)

namespace BlockPoolState

section ActStepHelpers

variable {bp bp' : BlockPoolState}

private theorem CoreValid.retag_act_same (hv : bp.CoreValid) (bp' : BlockPoolState) {b : ℕ}
    (hc0 : bp.actCode b ≠ 0) (hc0' : bp'.actCode b ≠ 0)
    (hac_ne : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b')
    (hM : bp'.M = bp.M := by rfl) (hBf : bp'.bFull = bp.bFull := by rfl)
    (hab : bp'.actBlk = bp.actBlk := by rfl) (hbt : bp'.blkTag = bp.blkTag := by rfl)
    (hm1 : bp'.blkMeta1 = bp.blkMeta1 := by rfl) :
    (∀ b' < bp'.M, bp'.actCode b' ≠ 0 →
      bp'.actBlk b' < bp'.bFull ∧ bp'.blkTag (bp'.actBlk b') = 2 ∧
      bp'.blkMeta1 (bp'.actBlk b') = b') ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 2 →
      bp'.blkMeta1 P < bp'.M ∧ bp'.actCode (bp'.blkMeta1 P) ≠ 0 ∧
      bp'.actBlk (bp'.blkMeta1 P) = P) :=
  ⟨fun b' hb' hne => by
    have := hv.act_fwd b' (hM ▸ hb') (by grind)
    grind,
   fun P hP ht2 => by
    have := hv.act_bwd P (hBf ▸ hP) (hbt ▸ ht2)
    grind⟩

private theorem CoreValid.retag_act_remove (hv : bp.CoreValid) (bp' : BlockPoolState)
    {b P_act : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b ≠ 0)
    (hac_b : bp'.actCode b = 0) (hac_ne : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b')
    (hbt_P : bp'.blkTag P_act ≠ 2) (hbt_ne : ∀ P ≠ P_act, bp'.blkTag P = bp.blkTag P)
    (hm1_ne : ∀ P ≠ P_act, bp'.blkMeta1 P = bp.blkMeta1 P)
    (hPa : bp.actBlk b = P_act := by rfl) (hM : bp'.M = bp.M := by rfl)
    (hBf : bp'.bFull = bp.bFull := by rfl) (hab : bp'.actBlk = bp.actBlk := by rfl) :
    (∀ b' < bp'.M, bp'.actCode b' ≠ 0 →
      bp'.actBlk b' < bp'.bFull ∧ bp'.blkTag (bp'.actBlk b') = 2 ∧
      bp'.blkMeta1 (bp'.actBlk b') = b') ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 2 →
      bp'.blkMeta1 P < bp'.M ∧ bp'.actCode (bp'.blkMeta1 P) ≠ 0 ∧
      bp'.actBlk (bp'.blkMeta1 P) = P) :=
  have hP_m1 : bp.blkMeta1 P_act = b := hPa ▸ (hv.act_fwd b hb hc0).2.2
  ⟨fun b' hb' hne => by
    have hbe : b' ≠ b := by grind
    grind [hv.act_fwd b' (hM ▸ hb') (hac_ne b' hbe ▸ hne)],
   fun P hP ht2 => by
    have hneP : P ≠ P_act := by grind
    grind [hv.act_bwd P (hBf ▸ hP) (hbt_ne P hneP ▸ ht2)]⟩

private theorem CoreValid.tailRing_inj_live (hv : bp.CoreValid)
    {b₁ k₁ b₂ k₂ : ℕ} (hb₁ : b₁ < bp.M) (hge₁ : bp.actCur b₁ ≤ k₁) (hlt₁ : k₁ < bp.r b₁)
    (hb₂ : b₂ < bp.M) (hge₂ : bp.actCur b₂ ≤ k₂) (hlt₂ : k₂ < bp.r b₂)
    (heq : bp.tailRing b₁ ((bp.head b₁ + k₁) % (6 * bp.K)) =
      bp.tailRing b₂ ((bp.head b₂ + k₂) % (6 * bp.K))) :
    b₁ = b₂ ∧ k₁ = k₂ :=
  let ⟨rfl, hloc⟩ := hv.toPhys_inj hb₁ (Nat.add_lt_add_left hlt₁ _) hb₂ (Nat.add_lt_add_left hlt₂ _)
    (by rw [bp.toPhys_tailRing hge₁, bp.toPhys_tailRing hge₂, heq])
  ⟨rfl, Nat.add_left_cancel hloc⟩

private theorem CoreValid.blkMeta1_ne_of_ne_actBlk (hv : bp.CoreValid)
    {b P : ℕ} (hP : P ≤ bp.bFull) (ht2 : bp.blkTag P = 2) (hne : P ≠ bp.actBlk b) :
    bp.blkMeta1 P ≠ b :=
  fun h => hne ((hv.act_bwd P (lt_of_le_of_ne hP (by grind [hv.blkTag_top])) ht2).2.2.symm.trans
    (h ▸ rfl))

private theorem CoreValid.tb_slot_inj (hv : bp.CoreValid)
    {P₁ off₁ P₂ off₂ : ℕ} (hP₁ : P₁ ≤ bp.bFull) (hP₂ : P₂ ≤ bp.bFull)
    (hoff₁ : off₁ < bp.K) (hoff₂ : off₂ < bp.K)
    (ht₁ : bp.blkTag P₁ = 0 ∨ bp.blkTag P₁ = 2) (ht₂ : bp.blkTag P₂ = 0 ∨ bp.blkTag P₂ = 2)
    (heq : bp.blkMeta2 P₁ * bp.K + off₁ = bp.blkMeta2 P₂ * bp.K + off₂) :
    P₁ = P₂ ∧ off₁ = off₂ :=
  let ⟨hd, ho⟩ := Nat.mul_add_inj_right hoff₁ hoff₂ heq
  ⟨(hv.tbAlloc.tb_fwd P₁ hP₁ ht₁).2.symm.trans (hd ▸ (hv.tbAlloc.tb_fwd P₂ hP₂ ht₂).2), ho⟩

end ActStepHelpers

section PromoteStep

variable {bp₁ : BlockPoolState}

private theorem CoreValid.physOfTail_promote_cur (hv₁ : bp₁.CoreValid)
    {b cur : ℕ} (hb : b < bp₁.M) (hc0 : bp₁.actCode b ≠ 0) (hcur_K : cur < bp₁.K)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + cur) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + cur) :
    bp₁.physOfTail (bp₁.tailRing b ((bp₁.head b + cur) % (6 * bp₁.K))) =
      bp₁.effBlk (bp₁.actBlk b) cur * bp₁.K + cur := by
  obtain ⟨hP_lt, hP_tag, _⟩ := hv₁.act_fwd b hb hc0
  rw [htr_cur, physOfTail, Nat.mul_add_div_of_lt _ hcur_K, Nat.mul_add_mod_of_lt hcur_K,
    (hv₁.tbAlloc.tb_fwd _ hP_lt.le (Or.inr hP_tag)).2]

private theorem CoreValid.eq_actBlk_of_promote_cur (hv₁ : bp₁.CoreValid)
    {b cur P off : ℕ} (hb : b < bp₁.M) (hc0 : bp₁.actCode b ≠ 0) (hcur_K : cur < bp₁.K)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + cur) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + cur)
    (hP : P ≤ bp₁.bFull) (hoff : off < bp₁.K) (h02 : bp₁.blkTag P = 0 ∨ bp₁.blkTag P = 2)
    (hrko : bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off) < 6 * bp₁.K)
    (htr : bp₁.tailRing b (bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off)) =
      bp₁.blkMeta2 P * bp₁.K + off)
    (hce : circOffset (6 * bp₁.K) (bp₁.head b)
      (bp₁.tailOwnerRing (bp₁.blkMeta2 P * bp₁.K + off)) = cur) :
    P = bp₁.actBlk b ∧ off = cur := by
  obtain ⟨hP_lt, hP_tag, _⟩ := hv₁.act_fwd b hb hc0
  rw [← add_circOffset_mod hrko, hce, htr_cur] at htr
  exact hv₁.tb_slot_inj hP hP_lt.le hoff hcur_K h02 (Or.inr hP_tag) htr.symm

private theorem promoteMid_actCur {b : ℕ}
    (hc0 : bp₁.actCode b ≠ 0) (hcK : bp₁.actCode b < bp₁.K) :
    bp₁.actCur b = bp₁.actCode b - 1 ∧
    (promoteMidState bp₁ b).actCur b = bp₁.actCode b - 1 + 1 ∧
    (∀ b' ≠ b, (promoteMidState bp₁ b).actCur b' = bp₁.actCur b') :=
  ⟨by grind [actCur],
   by
     simp only [actCur, promoteMidState, Function.update_self]
     split_ifs <;> omega,
   fun _ hne => actCur_of_eq rfl (Function.update_of_ne hne ..)⟩

private theorem CoreValid.promote_mid_coreValid (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hc0 : bp₁.actCode b ≠ 0) (hcK : bp₁.actCode b < bp₁.K)
    (hcur_r : bp₁.actCode b - 1 < bp₁.r b)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.actCode b - 1)) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.actCode b - 1)) :
    (promoteMidState bp₁ b).CoreValid := by
  set cur := bp₁.actCode b - 1
  set bp' := promoteMidState bp₁ b
  obtain ⟨_, hP_tag, hP_m1⟩ := hv₁.act_fwd b hb hc0
  obtain ⟨hcur_eq, hac_b, hac_ne⟩ := promoteMid_actCur hc0 hcK
  obtain ⟨hq_le, hr_lt, hhd_lt, _, _⟩ := hv₁.bkt_bounds b hb
  have hc'_b : bp'.actCode b = bp₁.actCode b + 1 := Function.update_self ..
  have hact := hv₁.retag_act_same bp' hc0 (by omega) (fun _ hne => Function.update_of_ne hne ..)
  refine { hv₁ with
    bkt_bounds := hv₁.bkt_bounds_of_single_bkt bp'
      ⟨hq_le, hr_lt, hhd_lt, show bp'.actCode b ≤ 2 * bp₁.K by omega, hac_b ▸ hcur_r⟩
      (fun _ hne => Function.update_of_ne hne ..)
    act_fwd := hact.1, act_bwd := hact.2, tbAlloc := { hv₁.tbAlloc with }
    tail_fwd := fun b' hb' k hk_ge hk_lt => ?_
    tail_bwd := fun P hP off hoff hlt hor => ?_ }
  · have hk_ge₁ : bp₁.actCur b' ≤ k := by grind
    obtain ⟨ht_lt, hP_le, hm2, hkind, hob, hor_eq⟩ := hv₁.tail_fwd b' hb' k hk_ge₁ hk_lt
    refine ⟨ht_lt, hP_le, hm2, hkind.imp id fun ⟨hPl, ht2, hge_o⟩ => ⟨hPl, ht2, ?_⟩, hob, hor_eq⟩
    set tIdx := bp₁.tailRing b' ((bp₁.head b' + k) % (6 * bp₁.K))
    change bp'.actCur (bp₁.blkMeta1 (bp₁.tbPhysBlk (tIdx / bp₁.K))) ≤ tIdx % bp₁.K
    by_cases hbm : bp₁.blkMeta1 (bp₁.tbPhysBlk (tIdx / bp₁.K)) = b
    · have hP_eq := (hv₁.act_bwd _ hPl ht2).2.2.symm.trans (congrArg bp₁.actBlk hbm)
      have := fun (hce : tIdx % bp₁.K = cur) => hv₁.tailRing_inj_live hb' hk_ge₁ hk_lt hb
        hcur_eq.le hcur_r (by rw [htr_cur, ← hce, ← hP_eq, hm2, Nat.div_add_mod'])
      grind
    · rwa [hac_ne _ hbm]
  · have hor₁ : bp₁.blkTag P = 0 ∨ (bp₁.blkTag P = 2 ∧ bp₁.actCur (bp₁.blkMeta1 P) ≤ off) :=
      hor.imp id fun ⟨h2, hge⟩ => ⟨h2, by grind [show bp'.actCur (bp₁.blkMeta1 P) ≤ off from hge]⟩
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv₁.tail_bwd P hP off hoff hlt hor₁
    refine ⟨hbo, hrko, ?_, hlt', htr⟩
    set t := bp₁.blkMeta2 P * bp₁.K + off
    change bp'.actCur (bp₁.tailOwnerBkt t) ≤
      circOffset (6 * bp₁.K) (bp₁.head (bp₁.tailOwnerBkt t)) (bp₁.tailOwnerRing t)
    by_cases hbe : bp₁.tailOwnerBkt t = b
    · have : circOffset (6 * bp₁.K) (bp₁.head b) (bp₁.tailOwnerRing t) ≠ cur := fun hce => by
        obtain ⟨rfl, rfl⟩ := hv₁.eq_actBlk_of_promote_cur hb hc0 (by omega) htr_cur
          hP hoff (hor₁.imp id And.left) hrko (hbe ▸ htr) hce
        change bp₁.blkTag _ = 0 ∨ (bp₁.blkTag _ = 2 ∧ bp'.actCur (bp₁.blkMeta1 _) ≤ _) at hor
        grind
      grind
    · rwa [hac_ne _ hbe]

private theorem CoreValid.promote_mid_toPhys (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hc0 : bp₁.actCode b ≠ 0) (hcK : bp₁.actCode b < bp₁.K)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.actCode b - 1)) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.actCode b - 1)) (b' loc' : ℕ) :
    (promoteMidState bp₁ b).toPhys b' loc' = bp₁.toPhys b' loc' := by
  obtain ⟨hcur₁, hac_b, hac_ne⟩ := promoteMid_actCur hc0 hcK
  by_cases hbe : b' = b
  · subst hbe
    have hphys_cur := hv₁.physOfTail_promote_cur hb hc0 (by omega) htr_cur
    unfold toPhys
    rw [hac_b, hcur₁, show (promoteMidState bp₁ b').effBlk = bp₁.effBlk from rfl,
      show (promoteMidState bp₁ b').physOfTail = bp₁.physOfTail from rfl]
    dsimp only [promoteMidState]
    split_ifs <;> grind
  · exact toPhys_eq_of_same_layout (hac_ne b' hbe) (fun _ => rfl)

private theorem CoreValid.promoteCommit_setup (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hcK : bp₁.actCode b = bp₁.K) :
    bp₁.actCur b = bp₁.K - 1 ∧
    bp₁.actBlk b < bp₁.bFull ∧ bp₁.blkTag (bp₁.actBlk b) = 2 ∧
    (promoteCommitState bp₁ b).actCur b = 0 ∧
    (∀ b' ≠ b, (promoteCommitState bp₁ b).actCur b' = bp₁.actCur b') := by
  have hK := hv₁.K_pos
  obtain ⟨hP_lt, hP_tag, _⟩ := hv₁.act_fwd b hb (by omega)
  exact ⟨by grind [actCur], hP_lt, hP_tag,
    by simp only [actCur, promoteCommitState, freeTb, Function.update_self, ↓reduceIte],
    fun _ hne => actCur_of_eq rfl (Function.update_of_ne hne ..)⟩

private theorem CoreValid.promote_commit_tailInv (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hcK : bp₁.actCode b = bp₁.K) (hcur_r : bp₁.K - 1 < bp₁.r b)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.K - 1)) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.K - 1)) :
    TailInv (promoteCommitState bp₁ b) := by
  have hK := hv₁.K_pos
  set P_act := bp₁.actBlk b
  set bp' := promoteCommitState bp₁ b
  obtain ⟨_, hP_tag, hP_m1⟩ := hv₁.act_fwd b hb (by omega)
  obtain ⟨hcur_eq, _, _, hac_b, hac_ne⟩ := hv₁.promoteCommit_setup hb hcK
  obtain ⟨_, hr_lt_b, _, _, _⟩ := hv₁.bkt_bounds b hb
  refine ⟨fun b' hb' k hge hlt => ?_, fun P hP off hoff hdom hor => ?_⟩
  · have ⟨k₀, hge₀, hlt₀, hrk_eq, hnot_cur⟩ : ∃ k₀, bp₁.actCur b' ≤ k₀ ∧ k₀ < bp₁.r b' ∧
        (bp'.head b' + k) % (6 * bp₁.K) = (bp₁.head b' + k₀) % (6 * bp₁.K) ∧
        ¬(b' = b ∧ k₀ = bp₁.K - 1) := by
      dsimp only [bp', promoteCommitState, freeTb] at hlt ⊢
      rcases eq_or_ne b' b with rfl | he
      · rw [Function.update_self] at hlt ⊢
        exact ⟨bp₁.K + k, by omega, by omega, by rw [Nat.mod_add_mod, Nat.add_assoc], by omega⟩
      · rw [Function.update_of_ne he] at hlt ⊢
        exact ⟨k, hac_ne b' he ▸ hge, hlt, rfl, fun h => he h.1⟩
    obtain ⟨ht_lt, hP_le, hm2, hkind, hob, hor_eq⟩ := hv₁.tail_fwd b' hb' k₀ hge₀ hlt₀
    have hneP :
        bp₁.tbPhysBlk (bp₁.tailRing b' ((bp₁.head b' + k₀) % (6 * bp₁.K)) / bp₁.K) ≠ P_act :=
      fun hPe => hkind.elim (fun h => absurd (hPe ▸ h.1) (hP_tag ▸ by decide)) fun ⟨_, _, hgo⟩ =>
        hnot_cur (hv₁.tailRing_inj_live hb' hge₀ hlt₀ hb hcur_eq.le hcur_r (by
          have := Nat.mod_lt (bp₁.tailRing b' ((bp₁.head b' + k₀) % (6 * bp₁.K))) hK
          rw [hPe, hP_m1, hcur_eq] at hgo
          rw [htr_cur, show bp₁.K - 1 =
            bp₁.tailRing b' ((bp₁.head b' + k₀) % (6 * bp₁.K)) % bp₁.K by omega,
            ← hPe, hm2, Nat.div_add_mod']))
    rw [show bp'.K = bp₁.K from rfl, hrk_eq]
    refine ⟨ht_lt, hP_le, (Function.update_of_ne hneP ..).trans hm2,
      hkind.imp (fun ⟨h0, hd⟩ => ⟨(Function.update_of_ne hneP ..).trans h0, hd⟩)
        fun ⟨hPl, ht2, hgo⟩ => ⟨hPl, (Function.update_of_ne hneP ..).trans ht2,
          (hac_ne _ (hv₁.blkMeta1_ne_of_ne_actBlk hPl.le ht2 hneP)).symm ▸ hgo⟩, hob, hor_eq⟩
  · have hneP : P ≠ P_act := fun h => by
      have : bp'.blkTag P_act = 1 := Function.update_self ..
      grind
    have htagP : bp'.blkTag P = bp₁.blkTag P := Function.update_of_ne hneP ..
    have hor₁ : bp₁.blkTag P = 0 ∨ (bp₁.blkTag P = 2 ∧ bp₁.actCur (bp₁.blkMeta1 P) ≤ off) :=
      hor.imp (htagP.symm.trans ·) fun ⟨h2, hge⟩ =>
        ⟨htagP ▸ h2, (hac_ne _ (hv₁.blkMeta1_ne_of_ne_actBlk hP (htagP ▸ h2) hneP)) ▸ hge⟩
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv₁.tail_bwd P hP off hoff hdom hor₁
    set t := bp₁.blkMeta2 P * bp₁.K + off
    change bp'.tailOwnerBkt (bp'.blkMeta2 P * bp'.K + off) < bp'.M ∧ _
    rw [show bp'.K = bp₁.K from rfl,
      show bp'.blkMeta2 P = bp₁.blkMeta2 P from update_of_ne hneP ..]
    rcases eq_or_ne (bp₁.tailOwnerBkt t) b with hbe | hbe
    · set k₀ := circOffset (6 * bp₁.K) (bp₁.head b) (bp₁.tailOwnerRing t)
      have hne_k : k₀ ≠ bp₁.K - 1 := fun hce => hneP (hv₁.eq_actBlk_of_promote_cur hb (by omega)
        (by omega) htr_cur hP hoff (hor₁.imp id And.left) hrko (hbe ▸ htr) hce).1
      rw [hbe] at hge hlt'
      rw [show bp'.tailOwnerBkt t = b from hbe, hac_b]
      dsimp only [bp', promoteCommitState, freeTb]
      rw [Function.update_self, Function.update_self,
        circOffset_add_shift (k' := k₀ - bp₁.K) hrko (by omega)
          (by rw [show bp₁.head b + bp₁.K + (k₀ - bp₁.K) = bp₁.head b + k₀ by omega]) rfl]
      exact ⟨hb, hrko, Nat.zero_le _, by omega, hbe ▸ htr⟩
    · rw [show bp'.tailOwnerBkt t = bp₁.tailOwnerBkt t from rfl, hac_ne _ hbe]
      dsimp only [bp', promoteCommitState, freeTb]
      rw [Function.update_of_ne hbe, Function.update_of_ne hbe]
      exact ⟨hbo, hrko, hge, hlt', htr⟩

private theorem CoreValid.promote_commit_coreValid (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hcK : bp₁.actCode b = bp₁.K) (hcur_r : bp₁.K - 1 < bp₁.r b)
    (hq_lt : bp₁.q b < bp₁.maxSlabs)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.K - 1)) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.K - 1)) :
    (promoteCommitState bp₁ b).CoreValid := by
  have hK := hv₁.K_pos
  set P_act := bp₁.actBlk b
  set bp' := promoteCommitState bp₁ b
  obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hv₁.act_fwd b hb (by omega)
  have htag_P : bp'.blkTag P_act = 1 := Function.update_self ..
  have htag_ne : ∀ P ≠ P_act, bp'.blkTag P = bp₁.blkTag P := fun _ h => Function.update_of_ne h ..
  have hdom_tb := retag_dom_remove (bp := bp₁) (bp' := bp') (P₀ := P_act)
    (bnd := fun s P => P ≤ s.bFull) (pred := fun t => t = 0 ∨ t = 2)
    (fun _ => Iff.rfl) (htag_P ▸ by decide) htag_ne
  have hu := hv₁.retag_preserves_unres bp' (P₀ := P_act) (hP_tag ▸ by decide)
    (htag_P ▸ by decide) rfl rfl rfl htag_ne (fun _ _ => rfl)
  have ha := hv₁.retag_act_remove bp' hb (by omega) (Function.update_self ..)
    (fun _ h => Function.update_of_ne h ..) (htag_P ▸ by decide) htag_ne (fun _ _ => rfl)
  have hbt := hv₁.blkTag_lt_top_of_retag bp' hP_lt (htag_P ▸ by decide) htag_ne
  have ht := hv₁.promote_commit_tailInv hb hcK hcur_r htr_cur
  refine { hv₁ with
    blkTag_lt := hbt.1, blkTag_top := hbt.2, unres_fwd := hu.1, unres_bwd := hu.2,
    act_fwd := ha.1, act_bwd := ha.2, tail_fwd := ht.1, tail_bwd := ht.2,
    bkt_bounds := hv₁.bkt_bounds_of_single_bkt bp' (by
      have := (hv₁.bkt_bounds b hb).2.1
      rw [(hv₁.promoteCommit_setup hb hcK).2.2.2.1]
      dsimp only [bp', promoteCommitState, freeTb]
      simp only [Function.update_self]
      exact ⟨hq_lt, by omega, Nat.mod_lt _ (by omega), Nat.zero_le _, Nat.zero_le _⟩)
      (fun _ h => Function.update_of_ne h ..) (hq_ne := fun _ h => Function.update_of_ne h ..)
      (hr_ne := fun _ h => Function.update_of_ne h ..)
      (hhd_ne := fun _ h => Function.update_of_ne h ..),
    tbAlloc := hv₁.freeTb_inv (bp' := bp') hP_lt.le (Or.inr hP_tag) rfl rfl rfl rfl rfl
      (fun P hP ht => Function.update_of_ne ((hdom_tb P).mp ⟨hP, ht⟩).2.2 ..) hdom_tb,
    topSwap_valid := hv₁.retag_preserves_topSwap bp' (P₀ := P_act) (hP_tag ▸ by decide) htag_ne,
    slab_fwd := fun b' hb' v hv_lt => ?_, slab_bwd := fun P hP ht1 => ?_ }
  · dsimp only [bp', promoteCommitState, freeTb] at hv_lt ⊢
    by_cases hpair : b' = b ∧ v = bp₁.q b
    · obtain ⟨rfl, rfl⟩ := hpair
      simpa [P_act] using ⟨hP_lt, hP_m1⟩
    · rw [update_update_apply_of_ne hpair]
      obtain ⟨h1, h2, h3, h4⟩ := hv₁.slab_fwd b' hb' v (by grind [update_apply])
      have hne : bp₁.slabOf b' v ≠ P_act := by grind
      exact ⟨h1, (update_of_ne hne ..).trans h2, h3, (update_of_ne hne ..).trans h4⟩
  · dsimp only [bp', promoteCommitState, freeTb] at ht1 ⊢
    rcases eq_or_ne P P_act with rfl | hPe
    · simpa [P_act, hP_m1] using hb
    · rw [Function.update_of_ne hPe] at ht1 ⊢
      obtain ⟨h1, h2, h3⟩ := hv₁.slab_bwd P hP ht1
      rw [Function.update_update_apply_of_ne (by grind)]
      exact ⟨h1, by grind [Function.update_apply], h3⟩

private theorem CoreValid.promote_commit_toPhys (hv₁ : bp₁.CoreValid)
    {b : ℕ} (hb : b < bp₁.M) (hcK : bp₁.actCode b = bp₁.K)
    (htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.K - 1)) % (6 * bp₁.K)) =
      bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.K - 1)) (b' loc' : ℕ) :
    (promoteCommitState bp₁ b).toPhys b' loc' = bp₁.toPhys b' loc' := by
  have hK := hv₁.K_pos
  obtain ⟨hcur_eq, _, _, hac_b, hac_ne⟩ := hv₁.promoteCommit_setup hb hcK
  rcases eq_or_ne b' b with rfl | he
  · have hphys_cur := hv₁.physOfTail_promote_cur hb (by omega) (by omega) htr_cur
    have hmul := Nat.add_one_mul (bp₁.q b') bp₁.K
    unfold toPhys
    rw [hac_b, hcur_eq, show (promoteCommitState bp₁ b').effBlk = bp₁.effBlk from rfl,
      show (promoteCommitState bp₁ b').physOfTail = bp₁.physOfTail from rfl]
    simp only [promoteCommitState, freeTb, Function.update_self]
    by_cases h1 : loc' < bp₁.q b' * bp₁.K
    · rw [ite_eq_left (by omega), ite_eq_left h1,
        Function.update_of_ne ((Nat.div_lt_iff_lt_mul hK).mpr h1).ne]
    · by_cases h2 : loc' < (bp₁.q b' + 1) * bp₁.K
      · have hdv := Nat.div_eq_of_lt_le (Nat.le_of_not_lt h1) h2
        rw [ite_eq_left h2, ite_eq_right h1, hdv, Function.update_self, Nat.mod_eq_sub_div_mul, hdv]
        split_ifs <;>
          first | rfl | rw [show loc' - bp₁.q b' * bp₁.K = bp₁.K - 1 by omega, hphys_cur]
      · rw [ite_eq_right h2, ite_eq_right h1, ite_eq_right (Nat.not_lt_zero _),
          ite_eq_right (by omega), Nat.mod_add_mod, Nat.add_assoc,
          show bp₁.K + (loc' - (bp₁.q b' + 1) * bp₁.K) = loc' - bp₁.q b' * bp₁.K by omega]
  · exact toPhys_eq_of_bkt_eq (hq := Function.update_of_ne he ..) (hact := hac_ne b' he)
      (hsl := fun _ => congrFun (Function.update_of_ne he ..) _)
      (htail := fun _ _ => congrArg bp₁.physOfTail (congrArg (bp₁.tailRing b')
        (by simp [promoteCommitState, freeTb, he])))

end PromoteStep

section DemoteStep

variable {bp bp' : BlockPoolState}

/-- Bundled pre-step structural facts for a single demotion step on bucket `b`. -/
private structure DemoteStepSetup (bp : BlockPoolState) (b : ℕ) : Prop where
  r_lt : bp.r b < 6 * bp.K
  blk_lt : bp.actBlk b < bp.bFull
  blkTag : bp.blkTag (bp.actBlk b) = 2
  blkMeta1 : bp.blkMeta1 (bp.actBlk b) = b
  tb_lt : bp.blkMeta2 (bp.actBlk b) < bp.tbHighWater
  tbPhysBlk : bp.tbPhysBlk (bp.blkMeta2 (bp.actBlk b)) = bp.actBlk b
  actCur : bp.actCur b = bp.actCode b - bp.K
  cur'_lt_K : bp.actCode b - bp.K - 1 < bp.K
  cur'_lt_r : bp.actCode b - bp.K - 1 < bp.r b

private theorem CoreValid.demote_step_setup (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b) :
    DemoteStepSetup bp b := by
  obtain ⟨_, hr_lt, _, hc_le, hcur_le_r⟩ := hv.bkt_bounds b hb
  obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hv.act_fwd b hb (by omega)
  obtain ⟨htb_lt, htb_P⟩ := hv.tbAlloc.tb_fwd (bp.actBlk b) hP_lt.le (Or.inr hP_tag)
  have hcur_eq : bp.actCur b = bp.actCode b - bp.K := by grind [actCur]
  exact ⟨hr_lt, hP_lt, hP_tag, hP_m1, htb_lt, htb_P, hcur_eq, by omega, by omega⟩

private theorem CoreValid.demote_tail_fwd (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b)
    (hac_b : bp'.actCur b = bp.actCode b - bp.K - 1)
    (hac_ne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b')
    (htag_ne : ∀ P ≠ bp.actBlk b, bp'.blkTag P = bp.blkTag P)
    (hm1_ne : ∀ P ≠ bp.actBlk b, bp'.blkMeta1 P = bp.blkMeta1 P)
    (hP_ok : bp'.blkTag (bp.actBlk b) = 0 ∨
      (bp'.blkTag (bp.actBlk b) = 2 ∧ bp'.blkMeta1 (bp.actBlk b) = b))
    (hM : bp'.M = bp.M := by rfl) (hK' : bp'.K = bp.K := by rfl)
    (hBf : bp'.bFull = bp.bFull := by rfl) (hrem : bp'.rem = bp.rem := by rfl)
    (hr : bp'.r = bp.r := by rfl) (hhd : bp'.head = bp.head := by rfl)
    (hm2 : bp'.blkMeta2 = bp.blkMeta2 := by rfl) (htb : bp'.tbPhysBlk = bp.tbPhysBlk := by rfl)
    (htr : bp'.tailRing = (demoteStepBase bp b).tailRing := by rfl)
    (hob : bp'.tailOwnerBkt = (demoteStepBase bp b).tailOwnerBkt := by rfl)
    (hor : bp'.tailOwnerRing = (demoteStepBase bp b).tailOwnerRing := by rfl) :
    TailFwdInv bp' := by
  have hs := hv.demote_step_setup hb hc_gt
  set cur' := bp.actCode b - bp.K - 1
  set P_act := bp.actBlk b
  have hP_cond : ∀ off, cur' ≤ off →
      (bp'.blkTag P_act = 0 ∧ (P_act < bp.bFull ∨ off < bp.rem)) ∨
        (P_act < bp.bFull ∧ bp'.blkTag P_act = 2 ∧ bp'.actCur (bp'.blkMeta1 P_act) ≤ off) :=
    fun _ ho => hP_ok.elim (fun h0 => Or.inl ⟨h0, Or.inl hs.blk_lt⟩)
      fun ⟨h2, hm⟩ => Or.inr ⟨hs.blk_lt, h2, hm.symm ▸ hac_b.symm ▸ ho⟩
  intro b' hb' k hge hlt
  simp only [hM, hK', hBf, hrem, hr, hhd, hm2, htb, htr, hob, hor, demoteStepBase,
    bindTailSlot] at hb' hlt ⊢
  by_cases hnew : b' = b ∧ k = cur'
  · obtain ⟨rfl, rfl⟩ := hnew
    rw [Function.update_self, Function.update_self, Nat.mul_add_div_of_lt _ hs.cur'_lt_K,
      Nat.mul_add_mod_of_lt hs.cur'_lt_K, hs.tbPhysBlk, Function.update_self, Function.update_self]
    exact ⟨Nat.mul_comm (bp.blkMeta2 P_act) bp.K ▸
        Nat.mul_add_lt_mul_of_lt_of_lt (hs.tb_lt.trans_le hv.tbAlloc.tbHighWater_le_max)
          hs.cur'_lt_K,
      hs.blk_lt.le, rfl, hP_cond cur' le_rfl, rfl, rfl⟩
  · have hge₁ : bp.actCur b' ≤ k := by grind [hs.actCur]
    have hne_pair : ¬(b' = b ∧ (bp.head b' + k) % (6 * bp.K) = (bp.head b + cur') % (6 * bp.K)) :=
      fun ⟨he, hrke⟩ => hnew ⟨he, (circOffset_add_mod (hlt.trans (he ▸ hs.r_lt))).symm.trans
        ((he ▸ hrke) ▸ circOffset_add_mod (hs.cur'_lt_r.trans hs.r_lt))⟩
    rw [Function.update_update_apply_of_ne hne_pair]
    obtain ⟨ht_lt, hP_le, hm2_eq, hkind, hob_eq, hor_eq⟩ := hv.tail_fwd b' hb' k hge₁ hlt
    have hne_t : bp.tailRing b' ((bp.head b' + k) % (6 * bp.K)) ≠ bp.blkMeta2 P_act * bp.K + cur' :=
      fun heq => by
        rw [heq, Nat.mul_add_div_of_lt _ hs.cur'_lt_K, Nat.mul_add_mod_of_lt hs.cur'_lt_K,
          hs.tbPhysBlk] at hkind
        grind [hs.blkTag, hs.blkMeta1, hs.actCur]
    rw [Function.update_of_ne hne_t, Function.update_of_ne hne_t]
    refine ⟨ht_lt, hP_le, hm2_eq, ?_, hob_eq, hor_eq⟩
    rcases eq_or_ne (bp.tbPhysBlk (bp.tailRing b' ((bp.head b' + k) % (6 * bp.K)) / bp.K)) P_act
      with hPe | hPe
    · exact hPe ▸ hP_cond _ (by grind [hs.blkTag, hs.blkMeta1, hs.actCur])
    · rw [htag_ne _ hPe, hm1_ne _ hPe]
      exact hkind.imp id fun ⟨hPl, ht2, hgo⟩ =>
        ⟨hPl, ht2, (hac_ne _ (hv.blkMeta1_ne_of_ne_actBlk hPl.le ht2 hPe)).symm ▸ hgo⟩

private theorem CoreValid.demote_tail_bwd (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b)
    (hac_b : bp'.actCur b = bp.actCode b - bp.K - 1)
    (hac_ne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b')
    (htag_ne : ∀ P ≠ bp.actBlk b, bp'.blkTag P = bp.blkTag P)
    (hm1_ne : ∀ P ≠ bp.actBlk b, bp'.blkMeta1 P = bp.blkMeta1 P)
    (hP_ok : (bp'.blkTag (bp.actBlk b) = 0 ∧ bp.actCode b - bp.K - 1 = 0) ∨
      (bp'.blkTag (bp.actBlk b) = 2 ∧ bp'.blkMeta1 (bp.actBlk b) = b))
    (hM : bp'.M = bp.M := by rfl) (hK' : bp'.K = bp.K := by rfl)
    (hBf : bp'.bFull = bp.bFull := by rfl) (hrem : bp'.rem = bp.rem := by rfl)
    (hr : bp'.r = bp.r := by rfl) (hhd : bp'.head = bp.head := by rfl)
    (hm2 : bp'.blkMeta2 = bp.blkMeta2 := by rfl)
    (htr : bp'.tailRing = (demoteStepBase bp b).tailRing := by rfl)
    (hob : bp'.tailOwnerBkt = (demoteStepBase bp b).tailOwnerBkt := by rfl)
    (hor : bp'.tailOwnerRing = (demoteStepBase bp b).tailOwnerRing := by rfl) :
    TailBwdInv bp' := by
  have hs := hv.demote_step_setup hb hc_gt
  set cur' := bp.actCode b - bp.K - 1
  set P_act := bp.actBlk b
  intro P hP off hoff hdom hor'
  simp only [hM, hK', hBf, hrem, hr, hhd, hm2, htr, hob, hor, demoteStepBase,
    bindTailSlot] at hP hoff hdom ⊢
  by_cases hnew : P = P_act ∧ off = cur'
  · obtain ⟨rfl, rfl⟩ := hnew
    rw [Function.update_self, Function.update_self, Function.update_self, Function.update_self,
      circOffset_add_mod (hs.cur'_lt_r.trans hs.r_lt), hac_b]
    exact ⟨hb, Nat.mod_lt _ (Nat.mul_pos (by decide) hv.K_pos), le_rfl, hs.cur'_lt_r, rfl⟩
  · have hne_t : bp.blkMeta2 P * bp.K + off ≠ bp.blkMeta2 P_act * bp.K + cur' := fun heq =>
      hnew (hv.tb_slot_inj hP hs.blk_lt.le hoff hs.cur'_lt_K
        (if hPe : P = P_act then hPe ▸ Or.inr hs.blkTag
          else (htag_ne P hPe ▸ hor').imp id And.left)
        (Or.inr hs.blkTag) heq)
    have hor₁ : bp.blkTag P = 0 ∨ (bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ off) := by
      rcases eq_or_ne P P_act with rfl | hPe
      · exact Or.inr ⟨hs.blkTag, by grind [hs.blkMeta1, hs.actCur]⟩
      · rw [htag_ne P hPe, hm1_ne P hPe] at hor'
        exact hor'.imp id fun ⟨h2, hgo⟩ =>
          ⟨h2, (hac_ne _ (hv.blkMeta1_ne_of_ne_actBlk hP h2 hPe)) ▸ hgo⟩
    obtain ⟨hbo, hrko, hge, hlt', htro⟩ := hv.tail_bwd P hP off hoff hdom hor₁
    have hne_pair : ¬(bp.tailOwnerBkt (bp.blkMeta2 P * bp.K + off) = b ∧
        bp.tailOwnerRing (bp.blkMeta2 P * bp.K + off) = (bp.head b + cur') % (6 * bp.K)) :=
      fun ⟨he, hrke⟩ => by
        rw [he, hrke, circOffset_add_mod (hs.cur'_lt_r.trans hs.r_lt), hs.actCur] at hge
        omega
    rw [Function.update_of_ne hne_t, Function.update_of_ne hne_t,
      Function.update_update_apply_of_ne hne_pair]
    exact ⟨hbo, hrko, by grind [hs.actCur], hlt', htro⟩

private theorem CoreValid.demote_toPhys (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b)
    (hac_b : bp'.actCur b = bp.actCode b - bp.K - 1)
    (hac_ne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b')
    (hK' : bp'.K = bp.K := by rfl) (hq : bp'.q = bp.q := by rfl)
    (hhd : bp'.head = bp.head := by rfl) (hab : bp'.actBlk = bp.actBlk := by rfl)
    (hsl : bp'.slabOf = bp.slabOf := by rfl) (htb : bp'.tbPhysBlk = bp.tbPhysBlk := by rfl)
    (htr : bp'.tailRing = (demoteStepBase bp b).tailRing := by rfl)
    (htsa : bp'.topSwapAct = bp.topSwapAct := by rfl)
    (htss : bp'.topSwapSrc = bp.topSwapSrc := by rfl)
    (htsd : bp'.topSwapDst = bp.topSwapDst := by rfl)
    (htsc : bp'.topSwapCur = bp.topSwapCur := by rfl) :
    ∀ b' < bp.M, ∀ loc' < bp.bktCount b', bp'.toPhys b' loc' = bp.toPhys b' loc' := by
  have hs := hv.demote_step_setup hb hc_gt
  have heff' : ∀ P o, bp'.effBlk P o = bp.effBlk P o := fun _ _ => by
    simp only [effBlk, htsa, htsc, htss, htsd]
  have hpot' : ∀ t, bp'.physOfTail t = bp.physOfTail t := fun _ => by
    simp only [physOfTail, htb, hK', heff']
  intro b' _ loc' hloc'
  rcases eq_or_ne b' b with rfl | hbe
  · simp only [toPhys, hq, hK', hsl, hab, hhd, htr, heff', hpot', hac_b, hs.actCur,
      demoteStepBase, bindTailSlot]
    split_ifs with h1 h2 h3 h4 <;> first
      | rfl | omega
      | rw [show loc' - bp.q b' * bp.K = bp.actCode b' - bp.K - 1 by omega, Function.update_self,
          Function.update_self, physOfTail, Nat.mul_add_div_of_lt _ hs.cur'_lt_K,
          Nat.mul_add_mod_of_lt hs.cur'_lt_K, hs.tbPhysBlk]
      | exact congrArg _ (Function.update_update_apply_of_ne fun h => by
          have := (circOffset_add_mod ((Nat.sub_lt_left_of_lt_add (not_lt.mp h1) hloc').trans
            hs.r_lt)).symm.trans (h.2 ▸ circOffset_add_mod (hs.cur'_lt_r.trans hs.r_lt))
          omega)
  · exact toPhys_eq_of_bkt_eq hK' (congrFun hq b') (hac_ne b' hbe)
      (fun _ => congrFun (congrFun hsl b') _) (fun _ _ => congrFun hab b') heff'
      (fun _ _ => (hpot' _).trans (htr ▸ hhd ▸
        congrArg _ (Function.update_update_apply_of_ne (fun h => hbe h.1))))

private theorem CoreValid.demote_step_spec.{u} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc_gt : bp.K < bp.actCode b) :
    StepPreserves.{u} bp (bp.actStepOne b).1 (bp.actStepOne b).2 := by
  have hc0 : bp.actCode b ≠ 0 := by omega
  set P₀ := bp.actBlk b
  obtain ⟨hq_le, hr_lt, hhd_lt, hc_le, _⟩ := hv.bkt_bounds b hb
  have hs := hv.demote_step_setup hb hc_gt
  rw [actStepOne, ite_eq_right hc0, ite_eq_right (not_le.mpr hc_gt)]
  dsimp only
  by_cases h1 : 1 < bp.actCode b - bp.K
  · rw [ite_eq_left h1]
    set bp' : BlockPoolState := { bp.demoteStepBase b with
      actCode := Function.update (bp.demoteStepBase b).actCode b (bp.actCode b - 1) }
    have hcne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b' :=
      fun _ h => actCur_of_eq rfl (update_of_ne h ..)
    have hcb : bp'.actCur b = bp.actCode b - bp.K - 1 := by
      grind [actCur, demoteStepBase, bindTailSlot, update_apply]
    have ha := hv.retag_act_same bp' hc0 (by grind [demoteStepBase, bindTailSlot, update_apply])
      (fun _ h => update_of_ne h ..)
    exact PureStepPreserves.toStepPreserves
      { coreValid := { hv with
          act_fwd := ha.1, act_bwd := ha.2, tbAlloc := { hv.tbAlloc with }
          bkt_bounds := hv.bkt_bounds_of_single_bkt bp'
            ⟨hq_le, hr_lt, hhd_lt, by grind [demoteStepBase, bindTailSlot, update_apply],
              hcb.symm ▸ hs.cur'_lt_r.le⟩ (fun _ h => update_of_ne h ..)
          tail_fwd := hv.demote_tail_fwd hb hc_gt hcb hcne (fun _ _ => rfl) (fun _ _ => rfl)
            (Or.inr ⟨hs.blkTag, hs.blkMeta1⟩)
          tail_bwd := hv.demote_tail_bwd hb hc_gt hcb hcne (fun _ _ => rfl) (fun _ _ => rfl)
            (Or.inr ⟨hs.blkTag, hs.blkMeta1⟩) }
        nSide := rfl, bktCount := fun _ => rfl, toPhys := hv.demote_toPhys hb hc_gt hcb hcne }
  · rw [ite_eq_right h1]
    set bp' : BlockPoolState := { (bp.demoteStepBase b).unresPush P₀ with
      actCode := Function.update ((bp.demoteStepBase b).unresPush P₀).actCode b 0 }
    have hcne : ∀ b' ≠ b, bp'.actCur b' = bp.actCur b' :=
      fun _ h => actCur_of_eq rfl (update_of_ne h ..)
    have hcb : bp'.actCur b = bp.actCode b - bp.K - 1 := by
      grind [actCur, demoteStepBase, bindTailSlot, unresPush, update_apply]
    have htP : bp'.blkTag P₀ = 0 := update_self ..
    have htne : ∀ P ≠ P₀, bp'.blkTag P = bp.blkTag P := fun _ h => update_of_ne h ..
    have hmne : ∀ P ≠ P₀, bp'.blkMeta1 P = bp.blkMeta1 P := fun _ h => update_of_ne h ..
    have hu := hv.unresPush_unres (bp' := bp') (P_add := P₀)
      (fun h => absurd (hs.blkTag.symm.trans h.2) (by decide)) rfl rfl (fun _ _ _ => rfl)
      (retag_dom_add (bnd := fun s P => P < s.bFull) (pred := fun t => t = 0)
        (fun _ => Iff.rfl) ⟨hs.blk_lt, htP⟩ htne)
    have hsl := hv.retag_preserves_slab bp' (P₀ := P₀) (hs.blkTag ▸ by decide) (htP ▸ by decide)
      htne fun P _ _ => hmne P (by grind [hs.blkTag])
    have ha := hv.retag_act_remove bp' hb hc0 (update_self ..) (fun _ h => update_of_ne h ..)
      (htP ▸ by decide) htne hmne
    have hbt := hv.blkTag_lt_top_of_retag bp' hs.blk_lt (htP ▸ by decide) htne
    exact PureStepPreserves.toStepPreserves
      { coreValid := { hv with
          blkTag_lt := hbt.1, blkTag_top := hbt.2, unres_fwd := hu.1, unres_bwd := hu.2,
          slab_fwd := hsl.1, slab_bwd := hsl.2, act_fwd := ha.1, act_bwd := ha.2,
          bkt_bounds := hv.bkt_bounds_of_single_bkt bp'
            ⟨hq_le, hr_lt, hhd_lt, (show bp'.actCode b = 0 from update_self ..) ▸ Nat.zero_le _,
              by grind⟩ (fun _ h => update_of_ne h ..),
          tbAlloc := hv.tb_inv_of_same_tag02 (bp' := bp') rfl rfl rfl rfl rfl rfl rfl
            fun P _ => by grind [hs.blkTag],
          topSwap_valid := hv.retag_preserves_topSwap bp' (P₀ := P₀) (hs.blkTag ▸ by decide) htne,
          tail_fwd := hv.demote_tail_fwd hb hc_gt hcb hcne htne hmne (Or.inl htP),
          tail_bwd := hv.demote_tail_bwd hb hc_gt hcb hcne htne hmne (Or.inl ⟨htP, by omega⟩) }
        nSide := rfl, bktCount := fun _ => rfl, toPhys := hv.demote_toPhys hb hc_gt hcb hcne }

end DemoteStep

section ActStepMain

variable {bp : BlockPoolState}

private theorem CoreValid.promote_step_spec.{u} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b ≠ 0) (hcK : bp.actCode b ≤ bp.K)
    (hprom_q : bp.actCode b = bp.K → bp.q b < bp.maxSlabs) :
    StepPreserves.{u} bp (bp.actStepOne b).1 (bp.actStepOne b).2 := by
  rw [actStepOne, ite_eq_right hc0, ite_eq_left hcK]
  set cur := bp.actCode b - 1
  have hcur_eq : bp.actCur b = cur := by grind [actCur]
  by_cases hr_le : bp.r b ≤ cur
  · exact ite_eq_left hr_le ▸ .refl hv
  · rw [ite_eq_right hr_le]
    dsimp only
    have hcur_r : cur < bp.r b := Nat.lt_of_not_le hr_le
    obtain ⟨hP_lt, hP_tag, hP_m1⟩ := hv.act_fwd b hb hc0
    set t_cur := bp.tailRing b ((bp.head b + cur) % (6 * bp.K))
    have hl_cur : bp.LiveTail t_cur := ⟨b, hb, cur, hcur_eq.le, hcur_r, rfl⟩
    have hl_act : bp.LiveTail (bp.blkMeta2 (bp.actBlk b) * bp.K + cur) :=
      let ⟨hbo, hrko, hge, hlt', htr⟩ := hv.tail_bwd (bp.actBlk b) hP_lt.le cur (by omega)
        (Or.inl hP_lt) (Or.inr ⟨hP_tag, hP_m1.symm ▸ hcur_eq.le⟩)
      ⟨_, hbo, _, hge, hlt', by rwa [add_circOffset_mod hrko]⟩
    obtain ⟨hv₁, htr_live, _, _⟩ := hv.swapTailCoords_coreValid hl_cur hl_act
    have hsw_spec := hv.swapTailCoords_spec hl_cur hl_act
    have huf := bp.swapTailCoords_unchanged t_cur (bp.blkMeta2 (bp.actBlk b) * bp.K + cur)
    rcases hsw : bp.swapTailCoords t_cur (bp.blkMeta2 (bp.actBlk b) * bp.K + cur) with ⟨bp₁, osw⟩
    rw [hsw] at hv₁ htr_live hsw_spec huf
    dsimp only at hv₁ htr_live huf
    obtain ⟨_, hsw_lt, harr₁⟩ := hsw_spec
    have htr_cur : bp₁.tailRing b ((bp₁.head b + (bp₁.actCode b - 1)) % (6 * bp₁.K)) =
        bp₁.blkMeta2 (bp₁.actBlk b) * bp₁.K + (bp₁.actCode b - 1) := by
      rw [huf.head, huf.actCode, huf.K, huf.blkMeta2, huf.actBlk]
      simpa only [t_cur, Equiv.swap_apply_left] using htr_live b hb cur hcur_eq.le hcur_r
    have mk {bp₂ : BlockPoolState} (hcv₂ : bp₂.CoreValid) (hn₂ : bp₂.nSide = bp₁.nSide)
        (hbc₂ : ∀ b', bp₂.bktCount b' = bp₁.bktCount b')
        (htp₂ : ∀ b' loc', bp₂.toPhys b' loc' = bp₁.toPhys b' loc') :
        StepPreserves.{u} bp bp₂ osw :=
      { coreValid := hcv₂, nSide := hn₂.trans huf.nSide, swap_lt := hsw_lt
        bktCount := fun b' => (hbc₂ b').trans (by simp only [bktCount, huf.q, huf.K, huf.r])
        toPhys_applySwaps := fun arr b' loc' hb' hloc' =>
          (congrArg _ (htp₂ b' loc')).trans (harr₁ arr b' loc' hb' hloc') }
    by_cases hmid : cur + 1 < bp.K
    · have hc0₁ : bp₁.actCode b ≠ 0 := huf.actCode.symm ▸ hc0
      have hcK₁ : bp₁.actCode b < bp₁.K := huf.actCode.symm ▸ huf.K.symm ▸ (by omega)
      exact ite_eq_left hmid ▸ mk (hv₁.promote_mid_coreValid (huf.M.symm ▸ hb) hc0₁ hcK₁
          (huf.actCode.symm ▸ huf.r.symm ▸ hcur_r) htr_cur)
        rfl (fun _ => rfl) (hv₁.promote_mid_toPhys (huf.M.symm ▸ hb) hc0₁ hcK₁ htr_cur)
    · have hcK₁ : bp₁.actCode b = bp₁.K :=
        (congrFun huf.actCode b).trans ((show bp.actCode b = bp.K by omega).trans huf.K.symm)
      have hr₁_gt : bp₁.K - 1 < bp₁.r b := huf.K.symm ▸ huf.r.symm ▸ (by omega)
      exact ite_eq_right hmid ▸ mk (hv₁.promote_commit_coreValid (huf.M.symm ▸ hb) hcK₁ hr₁_gt
          (huf.q.symm ▸ huf.maxSlabs.symm ▸ hprom_q (by omega)) (hcK₁ ▸ htr_cur)) rfl
        (fun b' => by
          dsimp only [bktCount, promoteCommitState, freeTb]
          have := Nat.add_one_mul (bp₁.q b) bp₁.K
          grind [update_apply])
        (hv₁.promote_commit_toPhys (huf.M.symm ▸ hb) hcK₁ (hcK₁ ▸ htr_cur))

/-- `actStepOne` preserves `CoreValid`, `nSide`, `bktCount`, swap index bounds `< nSide`, and
every live `(b', loc')` lookup across `applySwaps osw.toList`. -/
theorem CoreValid.actStepOne_spec.{u} (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hprom_q : bp.actCode b = bp.K → bp.q b < bp.maxSlabs) :
    StepPreserves.{u} bp (bp.actStepOne b).1 (bp.actStepOne b).2 := by
  by_cases hc0 : bp.actCode b = 0
  · unfold actStepOne
    rw [ite_eq_left hc0]
    exact .refl hv
  · exact if hcK : bp.actCode b ≤ bp.K then hv.promote_step_spec hb hc0 hcK hprom_q
      else hv.demote_step_spec hb (lt_of_not_ge hcK)

end ActStepMain

end BlockPoolState

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
