/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeBlockPoolSteps.Frame

/-!
# Job-Startup Preservation for `BlockPoolState`

All definitions and theorems in this module are **original**. They prove `CoreValid` and live
`toPhys` preservation when `BlockPoolState.maybeStartBktJob` starts a promotion or demotion job
on an idle bucket (performing zero physical swaps).

## Main definitions

* `BlockPoolState.MaybeStartPromoteFrame`: named metadata-frame facts when starting a promotion
  job on an idle bucket via `maybeStartPromoteState`.

## Main results

* `BlockPoolState.CoreValid.maybeStartPromote_frame`: shared metadata-frame facts when starting a
  promotion job on an idle bucket (`unresStack findPromoteIdx` lies at least three blocks below
  `bFull`, avoids active top-swap endpoints, and is the sole retagged block).
* `BlockPoolState.CoreValid.maybeStartBktJob_spec`: starting a promotion or demotion job on an
  idle bucket satisfies `PureStepPreserves`, preserving `CoreValid`, `nSide`, `bktCount`, and
  every live `toPhys` coordinate with zero swaps.

## Implementation notes

Packaging promotion startup metadata as `MaybeStartPromoteFrame` and the top-level specification as
`PureStepPreserves` replaces positional conjunction projection chains in downstream metadata-program
and hysteresis proofs with named field projections. Demotion startup reuses `AllocTbForFrame` and
`CoreValid.allocTbFor_tbPhysBlk_pres_at` directly without duplicating field-preservation records.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.DataStructure

namespace BlockPoolState

/-- Shared metadata-frame facts for `maybeStartPromoteState bp b`: `findPromoteIdx` selects an
unreserved block `P_act = bp.unresStack bp.findPromoteIdx` with `P_act + 3 ≤ bp.bFull`, avoids
active top-swap endpoints, retags only `P_act` from `0` to `2`, preserves `blkMeta1` on all
non-unreserved blocks, and preserves `actCur`. -/
structure MaybeStartPromoteFrame (bp : BlockPoolState) (b : ℕ) : Prop where
  /-- The selected unreserved-stack index lies below `bp.unresLen`. -/
  idx_lt : bp.findPromoteIdx < bp.unresLen
  /-- The selected physical block is a full block `< bp.bFull`. -/
  blk_lt : bp.unresStack bp.findPromoteIdx < bp.bFull
  /-- The selected block stays at least three blocks below `bp.bFull`. -/
  blk_add_three_le : bp.unresStack bp.findPromoteIdx + 3 ≤ bp.bFull
  /-- The selected block is initially unreserved (`blkTag = 0`). -/
  blkTag_old : bp.blkTag (bp.unresStack bp.findPromoteIdx) = 0
  /-- The selected block avoids active top-swap endpoints. -/
  avoids_topSwap : bp.topSwapAct = 0 ∨
    (bp.unresStack bp.findPromoteIdx ≠ bp.topSwapDst ∧
      bp.unresStack bp.findPromoteIdx ≠ bp.topSwapSrc)
  /-- The selected block is retagged to active (`2`). -/
  blkTag_new : (maybeStartPromoteState bp b).blkTag (bp.unresStack bp.findPromoteIdx) = 2
  /-- Every other block keeps its original tag. -/
  blkTag_ne : ∀ P ≠ bp.unresStack bp.findPromoteIdx,
    (maybeStartPromoteState bp b).blkTag P = bp.blkTag P
  /-- Every non-unreserved block keeps its original `blkMeta1`. -/
  blkMeta1_ne_zero : ∀ P, bp.blkTag P ≠ 0 →
    (maybeStartPromoteState bp b).blkMeta1 P = bp.blkMeta1 P
  /-- Every bucket keeps its original `actCur`. -/
  actCur : ∀ b', (maybeStartPromoteState bp b).actCur b' = bp.actCur b'

section MaybeStartHelpers

variable {bp bp' : BlockPoolState}

private theorem CoreValid.retag_act_add (hv : bp.CoreValid) (bp' : BlockPoolState)
    {b P_act : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0)
    (hP_lt : P_act < bp.bFull) (hP_ne2 : bp.blkTag P_act ≠ 2)
    (hM : bp'.M = bp.M) (hBf : bp'.bFull = bp.bFull)
    (hab_b : bp'.actBlk b = P_act) (hab_ne : ∀ b' ≠ b, bp'.actBlk b' = bp.actBlk b')
    (hac_b : bp'.actCode b ≠ 0) (hac_ne : ∀ b' ≠ b, bp'.actCode b' = bp.actCode b')
    (hbt_P : bp'.blkTag P_act = 2) (hbt_ne : ∀ P ≠ P_act, bp'.blkTag P = bp.blkTag P)
    (hm1_P : bp'.blkMeta1 P_act = b)
    (hm1_2 : ∀ P < bp.bFull, bp.blkTag P = 2 → bp'.blkMeta1 P = bp.blkMeta1 P) :
    (∀ b' < bp'.M, bp'.actCode b' ≠ 0 →
      bp'.actBlk b' < bp'.bFull ∧ bp'.blkTag (bp'.actBlk b') = 2 ∧
      bp'.blkMeta1 (bp'.actBlk b') = b') ∧
    (∀ P < bp'.bFull, bp'.blkTag P = 2 →
      bp'.blkMeta1 P < bp'.M ∧ bp'.actCode (bp'.blkMeta1 P) ≠ 0 ∧
      bp'.actBlk (bp'.blkMeta1 P) = P) := by
  refine ⟨fun b' hb' hne => ?_, fun P hP ht2 => ?_⟩
  · rw [hBf]
    by_cases he : b' = b
    · subst he
      exact ⟨hab_b.symm ▸ hP_lt, hab_b.symm ▸ hbt_P, hab_b.symm ▸ hm1_P⟩
    · obtain ⟨hP_lt', ht2', hm1'⟩ := hv.act_fwd b' (hM ▸ hb') (hac_ne b' he ▸ hne)
      have hneP : bp.actBlk b' ≠ P_act := fun h => hP_ne2 (h ▸ ht2')
      rw [hab_ne b' he, hbt_ne _ hneP, hm1_2 _ hP_lt' ht2']
      exact ⟨hP_lt', ht2', hm1'⟩
  · rw [hM]
    by_cases hPe : P = P_act
    · subst hPe
      exact ⟨hm1_P.symm ▸ hb, hm1_P.symm ▸ hac_b, hm1_P.symm ▸ hab_b⟩
    · obtain ⟨hb_lt, hact_ne, hab_eq⟩ := hv.act_bwd P (hBf ▸ hP) (hbt_ne P hPe ▸ ht2)
      have hbm : bp.blkMeta1 P ≠ b := fun h => hact_ne (h ▸ hc0)
      rw [hm1_2 P (hBf ▸ hP) (hbt_ne P hPe ▸ ht2), hac_ne _ hbm, hab_ne _ hbm]
      exact ⟨hb_lt, hact_ne, hab_eq⟩

private theorem CoreValid.blkMeta1_ne_of_idle (hv : bp.CoreValid)
    {b P : ℕ} (hP : P ≤ bp.bFull) (ht2 : bp.blkTag P = 2) (hc0 : bp.actCode b = 0) :
    bp.blkMeta1 P ≠ b := by
  have hPl : P < bp.bFull := lt_of_le_of_ne hP fun he => by
    rw [he, hv.blkTag_top] at ht2
    omega
  exact fun h => (hv.act_bwd P hPl ht2).2.1 (h ▸ hc0)

end MaybeStartHelpers

section MaybeStartPromote

variable {bp : BlockPoolState}

/-- Shared metadata-frame facts for `maybeStartPromoteState bp b`: retags only
`P_act = unresStack findPromoteIdx` from `0` to `2` with `P_act + 3 ≤ bFull`, avoids active
top-swap endpoints, preserves `blkMeta1` on all non-unreserved blocks, and preserves `actCur`. -/
theorem CoreValid.maybeStartPromote_frame (hv : bp.CoreValid)
    {b : ℕ} (hc0 : bp.actCode b = 0) (h5 : 5 ≤ bp.unresLen) :
    MaybeStartPromoteFrame bp b := by
  have hK := hv.K_pos
  obtain ⟨_, hidx_lt, hP_add3, hP_avoids⟩ := hv.findPromoteIdx_spec h5
  obtain ⟨hP_lt, hP_tag0, _⟩ := hv.unres_fwd bp.findPromoteIdx hidx_lt
  exact
    { idx_lt := hidx_lt, blk_lt := hP_lt, blk_add_three_le := hP_add3
      blkTag_old := hP_tag0, avoids_topSwap := hP_avoids
      blkTag_new := Function.update_self ..
      blkTag_ne := fun _ h => Function.update_of_ne h ..
      blkMeta1_ne_zero := fun P ht =>
        (Function.update_of_ne (fun (h : P = _) => ht (h ▸ hP_tag0)) ..).trans
          (hv.unresRemoveAt_blkMeta1_ne0 ht)
      actCur := fun b' => by
        by_cases he : b' = b
        · subst he
          simp only [actCur, maybeStartPromoteState, unresRemoveAt, Function.update_self, hc0]
          split_ifs <;> omega
        · exact actCur_of_eq rfl (Function.update_of_ne he ..) }

private theorem CoreValid.maybeStart_promote_spec (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (h5 : 5 ≤ bp.unresLen) :
    PureStepPreserves bp (maybeStartPromoteState bp b) := by
  have hK := hv.K_pos
  have hpf := hv.maybeStartPromote_frame hc0 h5
  let P_act := bp.unresStack bp.findPromoteIdx
  let bp' := maybeStartPromoteState bp b
  have hc'_b : bp'.actCode b = 1 := Function.update_self ..
  have hdom_u := retag_dom_remove (bp := bp) (bp' := bp') (P₀ := P_act)
    (bnd := fun s P => P < s.bFull) (pred := fun t => t = 0)
    (fun _ => Iff.rfl) (hpf.blkTag_new ▸ by decide) hpf.blkTag_ne
  obtain ⟨hu_f, hu_b⟩ := hv.unresRemoveAt_unres (bp' := bp') hpf.idx_lt rfl rfl
    (fun P hP ht0 => by
      obtain ⟨_, _, hneP⟩ := (hdom_u P).mp ⟨hP, ht0⟩
      exact Function.update_of_ne hneP ..) hdom_u
  obtain ⟨hs_f, hs_b⟩ := hv.retag_preserves_slab bp' (P₀ := P_act) (hpf.blkTag_old ▸ by decide)
    (hpf.blkTag_new ▸ by decide) hpf.blkTag_ne (fun P _ ht1 => hpf.blkMeta1_ne_zero P (by omega))
  obtain ⟨ha_f, ha_b⟩ := hv.retag_act_add bp' hb hc0 hpf.blk_lt (hpf.blkTag_old ▸ by decide) rfl rfl
    (Function.update_self ..) (fun _ h => Function.update_of_ne h ..)
    (hc'_b ▸ by decide) (fun _ h => Function.update_of_ne h ..) hpf.blkTag_new hpf.blkTag_ne
    (Function.update_self ..) (fun P _ ht2 => hpf.blkMeta1_ne_zero P (by omega))
  obtain ⟨hbt_lt, hbt_top⟩ :=
    hv.blkTag_lt_top_of_retag bp' hpf.blk_lt (hpf.blkTag_new ▸ by decide) hpf.blkTag_ne
  obtain ⟨hq_le, hr_lt, hhd_lt, _, hcur_le_r⟩ := hv.bkt_bounds b hb
  -- Assemble `PureStepPreserves`, leaving only the tail-ring forward/backward checks.
  refine
    { coreValid :=
        { hv with
          blkTag_lt := hbt_lt, blkTag_top := hbt_top, unres_fwd := hu_f, unres_bwd := hu_b,
          slab_fwd := hs_f, slab_bwd := hs_b, act_fwd := ha_f, act_bwd := ha_b,
          bkt_bounds := hv.bkt_bounds_of_single_bkt bp'
            ⟨hq_le, hr_lt, hhd_lt, by rw [show bp'.K = bp.K from rfl, hc'_b]; omega,
              hpf.actCur b ▸ hcur_le_r⟩
            (fun _ h => Function.update_of_ne h ..),
          tbAlloc := hv.tb_inv_of_same_tag02 (bp' := bp') rfl rfl rfl rfl rfl rfl rfl fun P _ =>
            if hPe : P = P_act then
              hPe ▸ ⟨fun _ => Or.inl hpf.blkTag_old, fun _ => Or.inr hpf.blkTag_new⟩
            else by rw [hpf.blkTag_ne P hPe],
          topSwap_valid := fun ha => by
            change bp.topSwapAct = 1 at ha
            obtain ⟨hcur, hsrc, hdst, hdst0, hsd⟩ := hv.topSwap_valid ha
            have hne : bp.topSwapDst ≠ P_act :=
              hpf.avoids_topSwap.elim (fun h0 => by omega) (fun h => h.1.symm)
            exact ⟨hcur, hsrc, hdst, (hpf.blkTag_ne _ hne).trans hdst0, hsd⟩,
          tail_fwd := fun b' hb' k hge hlt => ?_,
          tail_bwd := fun P hP off hoff hdom hor => ?_ }
      nSide := rfl
      bktCount := fun _ => rfl
      toPhys := fun b' _ loc' _ => toPhys_eq_of_same_layout (hpf.actCur b') fun h2 =>
        Function.update_of_ne (fun (h : b' = b) => actCode_ne_zero_of_lt_actCur h2 (h ▸ hc0)) .. }
  · obtain ⟨ht_lt, hP_le, hm2, hkind, hob, hor_eq⟩ := hv.tail_fwd b' hb' k (hpf.actCur b' ▸ hge) hlt
    refine ⟨ht_lt, hP_le, hm2, ?_, hob, hor_eq⟩
    set P := bp.tbPhysBlk (bp.tailRing b' ((bp.head b' + k) % (6 * bp.K)) / bp.K)
    change (bp'.blkTag P = 0 ∧ _) ∨ (P < _ ∧ bp'.blkTag P = 2 ∧ bp'.actCur (bp'.blkMeta1 P) ≤ _)
    by_cases hPe : P = P_act
    · refine Or.inr ⟨hPe ▸ hpf.blk_lt, hPe ▸ hpf.blkTag_new, ?_⟩
      rw [hPe, show bp'.blkMeta1 P_act = b from Function.update_self .., hpf.actCur,
        actCur_of_val hc0, ite_eq_left rfl]
      exact Nat.zero_le _
    · rw [hpf.blkTag_ne P hPe]
      exact hkind.imp id fun ⟨hPl, ht2, hgo⟩ =>
        ⟨hPl, ht2, by rw [hpf.blkMeta1_ne_zero P (by omega), hpf.actCur]; exact hgo⟩
  · have hor₁ : bp.blkTag P = 0 ∨ (bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ off) :=
      if hPe : P = P_act then Or.inl (hPe ▸ hpf.blkTag_old)
      else hor.imp (fun h0 => (hpf.blkTag_ne P hPe).symm.trans h0) fun ⟨h2, hgo⟩ =>
        have h2' := (hpf.blkTag_ne P hPe).symm.trans h2
        ⟨h2', by rwa [hpf.blkMeta1_ne_zero P (by omega), hpf.actCur] at hgo⟩
    have htb := hv.tail_bwd P hP off hoff hdom hor₁
    change _ ∧ _ ∧ bp'.actCur _ ≤ _ ∧ _
    rwa [hpf.actCur]

end MaybeStartPromote

section MaybeStartDemote

variable {bp : BlockPoolState}

private structure MaybeStartDemoteFrame (bp : BlockPoolState) (b : ℕ) : Prop where
  M : (maybeStartDemoteState bp b).M = bp.M
  K : (maybeStartDemoteState bp b).K = bp.K
  maxSlabs : (maybeStartDemoteState bp b).maxSlabs = bp.maxSlabs
  nSide : (maybeStartDemoteState bp b).nSide = bp.nSide
  bFull : (maybeStartDemoteState bp b).bFull = bp.bFull
  rem : (maybeStartDemoteState bp b).rem = bp.rem
  effBlk : ∀ P o, (maybeStartDemoteState bp b).effBlk P o = bp.effBlk P o
  unresLen : (maybeStartDemoteState bp b).unresLen = bp.unresLen
  unresStack : (maybeStartDemoteState bp b).unresStack = bp.unresStack
  slabOf : (maybeStartDemoteState bp b).slabOf = bp.slabOf
  tailRing : (maybeStartDemoteState bp b).tailRing = bp.tailRing
  tailOwnerBkt : (maybeStartDemoteState bp b).tailOwnerBkt = bp.tailOwnerBkt
  tailOwnerRing : (maybeStartDemoteState bp b).tailOwnerRing = bp.tailOwnerRing
  topSwapAct : (maybeStartDemoteState bp b).topSwapAct = bp.topSwapAct
  topSwapSrc : (maybeStartDemoteState bp b).topSwapSrc = bp.topSwapSrc
  topSwapDst : (maybeStartDemoteState bp b).topSwapDst = bp.topSwapDst
  topSwapCur : (maybeStartDemoteState bp b).topSwapCur = bp.topSwapCur
  q_b : (maybeStartDemoteState bp b).q b = bp.q b - 1
  q_ne : ∀ b' ≠ b, (maybeStartDemoteState bp b).q b' = bp.q b'
  r_b : (maybeStartDemoteState bp b).r b = bp.r b + bp.K
  r_ne : ∀ b' ≠ b, (maybeStartDemoteState bp b).r b' = bp.r b'
  head_b : (maybeStartDemoteState bp b).head b = (bp.head b + 5 * bp.K) % (6 * bp.K)
  head_ne : ∀ b' ≠ b, (maybeStartDemoteState bp b).head b' = bp.head b'
  actCode_b : (maybeStartDemoteState bp b).actCode b = 2 * bp.K
  actCode_ne : ∀ b' ≠ b, (maybeStartDemoteState bp b).actCode b' = bp.actCode b'
  actBlk_b : (maybeStartDemoteState bp b).actBlk b = bp.slabOf b (bp.q b - 1)
  actBlk_ne : ∀ b' ≠ b, (maybeStartDemoteState bp b).actBlk b' = bp.actBlk b'
  actCur_b : (maybeStartDemoteState bp b).actCur b = bp.K
  actCur_ne : ∀ b' ≠ b, (maybeStartDemoteState bp b).actCur b' = bp.actCur b'
  blkTag_P : (maybeStartDemoteState bp b).blkTag (bp.slabOf b (bp.q b - 1)) = 2
  blkTag_ne : ∀ P ≠ bp.slabOf b (bp.q b - 1), (maybeStartDemoteState bp b).blkTag P = bp.blkTag P
  blkMeta1_P : (maybeStartDemoteState bp b).blkMeta1 (bp.slabOf b (bp.q b - 1)) = b
  blkMeta1_ne : ∀ P ≠ bp.slabOf b (bp.q b - 1),
    (maybeStartDemoteState bp b).blkMeta1 P = bp.blkMeta1 P
  blkMeta2_ne : ∀ P ≠ bp.slabOf b (bp.q b - 1),
    (maybeStartDemoteState bp b).blkMeta2 P = bp.blkMeta2 P

private theorem maybeStart_demote_frame (hK : 0 < bp.K) (b : ℕ) :
    MaybeStartDemoteFrame bp b :=
  let hf := bp.allocTbFor_unchanged (bp.slabOf b (bp.q b - 1))
  { M := hf.M, K := hf.K, maxSlabs := hf.maxSlabs, nSide := hf.nSide
    bFull := congrArg₂ Nat.div hf.nSide hf.K
    rem := congrArg₂ Nat.mod hf.nSide hf.K
    effBlk := fun P o => by
      simp only [effBlk,
        show (maybeStartDemoteState bp b).topSwapAct = bp.topSwapAct from hf.topSwapAct,
        show (maybeStartDemoteState bp b).topSwapCur = bp.topSwapCur from hf.topSwapCur,
        show (maybeStartDemoteState bp b).topSwapSrc = bp.topSwapSrc from hf.topSwapSrc,
        show (maybeStartDemoteState bp b).topSwapDst = bp.topSwapDst from hf.topSwapDst]
    unresLen := hf.unresLen, unresStack := hf.unresStack, slabOf := hf.slabOf
    tailRing := hf.tailRing, tailOwnerBkt := hf.tailOwnerBkt, tailOwnerRing := hf.tailOwnerRing
    topSwapAct := hf.topSwapAct, topSwapSrc := hf.topSwapSrc, topSwapDst := hf.topSwapDst
    topSwapCur := hf.topSwapCur, q_b := Function.update_self ..
    q_ne := fun b' h => (Function.update_of_ne h ..).trans (congrFun hf.q b')
    r_b := Function.update_self ..
    r_ne := fun b' h => (Function.update_of_ne h ..).trans (congrFun hf.r b')
    head_b := Function.update_self ..
    head_ne := fun b' h => (Function.update_of_ne h ..).trans (congrFun hf.head b')
    actCode_b := Function.update_self ..
    actCode_ne := fun b' h => (Function.update_of_ne h ..).trans (congrFun hf.actCode b')
    actBlk_b := Function.update_self ..
    actBlk_ne := fun b' h => (Function.update_of_ne h ..).trans (congrFun hf.actBlk b')
    actCur_b := by
      have hK' : (maybeStartDemoteState bp b).K = bp.K := hf.K
      rw [actCur_of_val (Function.update_self ..), hK']
      split_ifs <;> omega
    actCur_ne := fun b' h =>
      actCur_of_eq hf.K ((Function.update_of_ne h ..).trans (congrFun hf.actCode b'))
    blkTag_P := Function.update_self ..
    blkTag_ne := fun P h => (Function.update_of_ne h ..).trans (congrFun hf.blkTag P)
    blkMeta1_P := Function.update_self ..
    blkMeta1_ne := fun P h => (Function.update_of_ne h ..).trans (congrFun hf.blkMeta1 P)
    blkMeta2_ne := hf.blkMeta2_ne }

private theorem CoreValid.maybeStart_demote_tailInv (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (hq_pos : 0 < bp.q b)
    (hr_le : 2 * bp.r b ≤ 7 * bp.K) :
    TailInv (maybeStartDemoteState bp b) := by
  set P_act := bp.slabOf b (bp.q b - 1)
  obtain ⟨_, hP_tag1, _, _⟩ := hv.slab_fwd b hb (bp.q b - 1) (by omega)
  have hd := maybeStart_demote_frame hv.K_pos b
  have hcur0 : bp.actCur b = 0 := by rw [actCur_of_val hc0, ite_eq_left rfl]
  refine ⟨fun b' hb' k hge hlt => ?_, fun P hP off hoff hdom hor => ?_⟩
  · rw [hd.M] at hb'
    have ⟨k₀, hge₀, hlt₀, hrk_eq⟩ : ∃ k₀, bp.actCur b' ≤ k₀ ∧ k₀ < bp.r b' ∧
        ((maybeStartDemoteState bp b).head b' + k) % (6 * bp.K) =
          (bp.head b' + k₀) % (6 * bp.K) := by
      by_cases he : b' = b
      · obtain rfl := he
        rw [hd.r_b] at hlt
        rw [hd.actCur_b] at hge
        refine ⟨k - bp.K, hcur0.symm ▸ Nat.zero_le _, by omega, ?_⟩
        rw [hd.head_b, Nat.mod_add_mod, Nat.add_assoc,
          show bp.head b' + (5 * bp.K + k) = 6 * bp.K + (bp.head b' + (k - bp.K)) by omega,
          Nat.add_mod_left]
      · exact ⟨k, hd.actCur_ne b' he ▸ hge, hd.r_ne b' he ▸ hlt, by rw [hd.head_ne b' he]⟩
    obtain ⟨ht_lt, hP_le, hm2_eq, hkind, hob_eq, hor_eq⟩ := hv.tail_fwd b' hb' k₀ hge₀ hlt₀
    have hP02 := hkind.imp And.left fun ⟨_, ht2, _⟩ => ht2
    have hneP : bp.tbPhysBlk (bp.tailRing b' ((bp.head b' + k₀) % (6 * bp.K)) / bp.K) ≠ P_act :=
      fun h => hP02.elim (fun h0 => absurd ((h ▸ h0).symm.trans hP_tag1) (by decide))
        (fun h2 => absurd ((h ▸ h2).symm.trans hP_tag1) (by decide))
    have htb_e : (maybeStartDemoteState bp b).tbPhysBlk
        (bp.tailRing b' ((bp.head b' + k₀) % (6 * bp.K)) / bp.K) =
        bp.tbPhysBlk (bp.tailRing b' ((bp.head b' + k₀) % (6 * bp.K)) / bp.K) := by
      have h := hv.allocTbFor_tbPhysBlk_pres_at P_act hP_le hP02
      rwa [hm2_eq] at h
    dsimp only
    rw [hd.M, hd.K, hd.bFull, hd.rem, hd.tailRing, hd.tailOwnerBkt, hd.tailOwnerRing, hrk_eq,
      htb_e, hd.blkMeta2_ne _ hneP, hd.blkTag_ne _ hneP, hd.blkMeta1_ne _ hneP]
    exact ⟨ht_lt, hP_le, hm2_eq, hkind.imp id fun ⟨hPl, ht2, hgo⟩ =>
      ⟨hPl, ht2, (hd.actCur_ne _ (hv.blkMeta1_ne_of_idle hPl.le ht2 hc0)).symm ▸ hgo⟩,
      hob_eq, hor_eq⟩
  · rw [hd.bFull, hd.rem] at hdom
    rw [hd.bFull] at hP
    rw [hd.K] at hoff
    have hneP : P ≠ P_act := fun h => by
      subst h
      rw [hd.blkTag_P, hd.blkMeta1_P, hd.actCur_b] at hor
      omega
    rw [hd.blkTag_ne P hneP, hd.blkMeta1_ne P hneP] at hor
    have hor₁ : bp.blkTag P = 0 ∨ (bp.blkTag P = 2 ∧ bp.actCur (bp.blkMeta1 P) ≤ off) :=
      hor.imp id fun ⟨h2, hgo⟩ =>
        ⟨h2, (hd.actCur_ne _ (hv.blkMeta1_ne_of_idle hP h2 hc0)) ▸ hgo⟩
    obtain ⟨hbo, hrko, hge, hlt', htr⟩ := hv.tail_bwd P hP off hoff hdom hor₁
    dsimp only
    rw [hd.M, hd.K, hd.tailRing, hd.tailOwnerBkt, hd.tailOwnerRing, hd.blkMeta2_ne P hneP]
    set t := bp.blkMeta2 P * bp.K + off
    by_cases hbe : bp.tailOwnerBkt t = b
    · rw [hbe] at hlt'
      have hco := circOffset_add_shift (hd := bp.head b) (shift := 5 * bp.K) hrko
        (by omega : bp.K + circOffset (6 * bp.K) (bp.head b) (bp.tailOwnerRing t) < 6 * bp.K)
        (by rw [show bp.head b + 5 * bp.K + (bp.K + circOffset (6 * bp.K) (bp.head b)
            (bp.tailOwnerRing t)) = 6 * bp.K + (bp.head b + circOffset (6 * bp.K) (bp.head b)
            (bp.tailOwnerRing t)) by omega, Nat.add_mod_left]) rfl
      rw [hbe, hd.head_b, hd.r_b, hd.actCur_b, hco]
      exact ⟨hb, hrko, by omega, by omega, hbe ▸ htr⟩
    · rw [hd.head_ne _ hbe, hd.r_ne _ hbe, hd.actCur_ne _ hbe]
      exact ⟨hbo, hrko, hge, hlt', htr⟩

private theorem CoreValid.maybeStart_demote_coreValid (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (hq_pos : 0 < bp.q b)
    (hr_le : 2 * bp.r b ≤ 7 * bp.K) :
    (maybeStartDemoteState bp b).CoreValid := by
  have hK := hv.K_pos
  set vp := bp.q b - 1
  set P_act := bp.slabOf b vp
  set bp' := maybeStartDemoteState bp b
  obtain ⟨hP_lt, hP_tag1, hP_m1, hP_m2⟩ := hv.slab_fwd b hb vp (by omega)
  have hd := maybeStart_demote_frame hK b
  have hP_ne0 : bp.blkTag P_act ≠ 0 := hP_tag1 ▸ by decide
  obtain ⟨hu_f, hu_b⟩ := hv.retag_preserves_unres bp' (P₀ := P_act) hP_ne0
    (hd.blkTag_P ▸ by decide) hd.bFull hd.unresLen hd.unresStack hd.blkTag_ne hd.blkMeta1_ne
  obtain ⟨ha_f, ha_b⟩ := hv.retag_act_add bp' hb hc0 hP_lt (hP_tag1 ▸ by decide) hd.M hd.bFull
    hd.actBlk_b hd.actBlk_ne (hd.actCode_b ▸ by omega) hd.actCode_ne hd.blkTag_P hd.blkTag_ne
    hd.blkMeta1_P (fun P _ ht2 => hd.blkMeta1_ne P fun h =>
      absurd (hP_tag1.symm.trans (h ▸ ht2)) (by decide))
  obtain ⟨hbt_lt, hbt_top⟩ :=
    hv.blkTag_lt_top_of_retag bp' hP_lt (hd.blkTag_P ▸ by decide) hd.blkTag_ne hd.bFull
  obtain ⟨htf, htb⟩ := hv.maybeStart_demote_tailInv hb hc0 hq_pos hr_le
  obtain ⟨hq_le, _, _, _, _⟩ := hv.bkt_bounds b hb
  refine
    { M_pos := hd.M.symm ▸ hv.M_pos, K_ge := hd.K.symm ▸ hv.K_ge,
      blkTag_lt := hbt_lt, blkTag_top := hbt_top, unres_fwd := hu_f, unres_bwd := hu_b,
      act_fwd := ha_f, act_bwd := ha_b,
      tbAlloc := hv.allocTbFor_inv (bp' := bp') (P_in := P_act)
        (fun ⟨_, h⟩ => h.elim (fun h0 => absurd (hP_tag1.symm.trans h0) (by decide))
          (fun h2 => absurd (hP_tag1.symm.trans h2) (by decide)))
        hd.M rfl rfl rfl rfl (fun _ _ _ => rfl)
        (retag_dom_add (bnd := fun s P => P ≤ s.bFull) (pred := fun t => t = 0 ∨ t = 2)
          (fun _ => by rw [hd.bFull]) ⟨hd.bFull.symm ▸ hP_lt.le, Or.inr hd.blkTag_P⟩ hd.blkTag_ne),
      topSwap_act_le := hd.topSwapAct.symm ▸ hv.topSwap_act_le,
      tail_fwd := htf, tail_bwd := htb,
      bkt_bounds := hv.bkt_bounds_of_single_bkt bp'
        ⟨hd.maxSlabs.symm ▸ hd.q_b.symm ▸ (by omega),
          hd.K.symm ▸ hd.r_b.symm ▸ (by omega),
          hd.K.symm ▸ hd.head_b.symm ▸ Nat.mod_lt _ (by omega),
          hd.K.symm ▸ hd.actCode_b.symm ▸ le_rfl,
          hd.r_b.symm ▸ hd.actCur_b.symm ▸ Nat.le_add_left _ _⟩
        hd.actCode_ne hd.M hd.K hd.maxSlabs hd.q_ne hd.r_ne hd.head_ne,
      topSwap_valid := hv.retag_preserves_topSwap bp' (P₀ := P_act) hP_ne0
        hd.blkTag_ne hd.K hd.bFull hd.topSwapAct hd.topSwapSrc hd.topSwapDst hd.topSwapCur,
      slab_fwd := fun b' hb' v hv_lt => ?_,
      slab_bwd := fun P hP ht1 => ?_ }
  · rw [hd.M] at hb'
    have hv_lt' : v < bp.q b' ∧ ¬(b' = b ∧ v = vp) := by
      by_cases he : b' = b
      · subst he
        rw [hd.q_b] at hv_lt
        omega
      · rw [hd.q_ne b' he] at hv_lt
        exact ⟨hv_lt, fun h => he h.1⟩
    obtain ⟨hP_lt', ht1', hm1', hm2'⟩ := hv.slab_fwd b' hb' v hv_lt'.1
    have hne : bp.slabOf b' v ≠ P_act :=
      fun h => hv_lt'.2 ⟨hm1'.symm.trans (h ▸ hP_m1), hm2'.symm.trans (h ▸ hP_m2)⟩
    rw [hd.slabOf, hd.bFull, hd.blkTag_ne _ hne, hd.blkMeta1_ne _ hne, hd.blkMeta2_ne _ hne]
    exact ⟨hP_lt', ht1', hm1', hm2'⟩
  · rw [hd.bFull] at hP
    have hne : P ≠ P_act := fun h => absurd (hd.blkTag_P.symm.trans (h ▸ ht1)) (by decide)
    obtain ⟨hb_lt', hvp_lt', hsl_eq⟩ := hv.slab_bwd P hP (hd.blkTag_ne P hne ▸ ht1)
    rw [hd.M, hd.slabOf, hd.blkMeta1_ne P hne, hd.blkMeta2_ne P hne]
    refine ⟨hb_lt', ?_, hsl_eq⟩
    by_cases he : bp.blkMeta1 P = b
    · rw [he, hd.q_b]
      rw [he] at hvp_lt'
      have hvne : bp.blkMeta2 P ≠ vp := fun h => hne (hsl_eq.symm.trans (by rw [he, h]))
      omega
    · rwa [hd.q_ne _ he]

private theorem CoreValid.maybeStart_demote_spec (hv : bp.CoreValid)
    {b : ℕ} (hb : b < bp.M) (hc0 : bp.actCode b = 0) (hq_pos : 0 < bp.q b)
    (hr_le : 2 * bp.r b ≤ 7 * bp.K) :
    PureStepPreserves bp (maybeStartDemoteState bp b) := by
  set vp := bp.q b - 1
  set P_act := bp.slabOf b vp
  have hd := maybeStart_demote_frame hv.K_pos b
  have hcur0 : bp.actCur b = 0 := by rw [actCur_of_val hc0, ite_eq_left rfl]
  have hpot_old : ∀ bi ki, bi < bp.M → bp.actCur bi ≤ ki → ki < bp.r bi →
      (maybeStartDemoteState bp b).physOfTail
        (bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K))) =
        bp.physOfTail (bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K))) :=
    fun bi ki hbi hge hlt => by
      obtain ⟨_, hP_le, hm2_eq, hkind, _, _⟩ := hv.tail_fwd bi hbi ki hge hlt
      have htb_e : (maybeStartDemoteState bp b).tbPhysBlk
          (bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K)) / bp.K) =
          bp.tbPhysBlk (bp.tailRing bi ((bp.head bi + ki) % (6 * bp.K)) / bp.K) := by
        have h := hv.allocTbFor_tbPhysBlk_pres_at P_act hP_le (hkind.imp And.left fun h => h.2.1)
        rwa [hm2_eq] at h
      unfold physOfTail
      rw [hd.K, hd.effBlk, htb_e]
  have hq_eq : vp * bp.K + bp.K = bp.q b * bp.K := by
    rw [← Nat.add_one_mul, Nat.sub_add_cancel hq_pos]
  refine
    { coreValid := hv.maybeStart_demote_coreValid hb hc0 hq_pos hr_le
      nSide := hd.nSide
      bktCount := fun b' => ?_
      toPhys := fun b' hb' loc' hloc' => ?_ }
  · unfold bktCount
    rw [hd.K]
    by_cases he : b' = b
    · subst he
      rw [hd.q_b, hd.r_b]
      change vp * bp.K + (bp.r b' + bp.K) = _
      omega
    · rw [hd.q_ne b' he, hd.r_ne b' he]
  · by_cases he : b' = b
    · subst he
      unfold toPhys
      dsimp only
      rw [hd.K, hd.slabOf, hd.tailRing, hd.q_b, hd.head_b, hd.actBlk_b, hd.actCur_b, hcur0]
      by_cases h1 : loc' < vp * bp.K
      · rw [ite_eq_left h1, ite_eq_left (by omega : loc' < bp.q b' * bp.K), hd.effBlk]
      · by_cases h2 : loc' < bp.q b' * bp.K
        · have hdv : loc' / bp.K = vp :=
            Nat.div_eq_of_lt_le (Nat.le_of_not_lt h1) (by
              rw [Nat.add_one_mul]
              omega)
          have hmd : loc' % bp.K = loc' - vp * bp.K := by rw [Nat.mod_eq_sub_div_mul, hdv]
          rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega : loc' - vp * bp.K < bp.K),
            hdv, hmd, hd.effBlk]
        · rw [ite_eq_right h1, ite_eq_right h2,
            ite_eq_right (by omega : ¬(loc' - vp * bp.K < bp.K)), ite_eq_right (Nat.not_lt_zero _),
            Nat.mod_add_mod, Nat.add_assoc,
            show bp.head b' + (5 * bp.K + (loc' - vp * bp.K)) =
              6 * bp.K + (bp.head b' + (loc' - bp.q b' * bp.K)) by omega, Nat.add_mod_left]
          exact hpot_old b' _ hb' (hcur0.symm ▸ Nat.zero_le _) (by grind [bktCount])
    · exact toPhys_eq_of_bkt_eq hd.K (hd.q_ne b' he) (hd.actCur_ne b' he)
        (fun _ => congrFun (congrFun hd.slabOf b') _) (fun _ _ => hd.actBlk_ne b' he) hd.effBlk
        (fun _ h2 => by
          rw [hd.tailRing, hd.head_ne b' he]
          exact hpot_old b' _ hb' (Nat.le_of_not_lt h2) (by grind [bktCount]))

end MaybeStartDemote

section MaybeStartMain

variable {bp : BlockPoolState}

/-- `maybeStartBktJob` preserves `CoreValid`, `nSide`, `bktCount`, and every live `toPhys`
coordinate (`0` physical swaps). -/
theorem CoreValid.maybeStartBktJob_spec (hv : bp.CoreValid) {b : ℕ} (hb : b < bp.M) :
    PureStepPreserves bp (bp.maybeStartBktJob b) := by
  unfold maybeStartBktJob
  split_ifs with hc hp hd
  · exact .refl hv
  · exact hv.maybeStart_promote_spec hb (not_ne_iff.mp hc) hp.2.2
  · exact hv.maybeStart_demote_spec hb (not_ne_iff.mp hc) hd.1 hd.2
  · exact .refl hv

end MaybeStartMain

end BlockPoolState

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp
