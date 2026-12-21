/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool.Promote
import CslibFrontier.Computability.WordRAM.Realization.ForRange
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.StrideOmega

/-!
# Shared Root Value Pool: Conditional Top-Slab Swap (`demoteSwapIfLtGenProg`)

Implements the conditional slab-swap stage of collision-free root-pool slab demotion
([LiLiangYuZhou2024], Sections 5.2, 5.3, and 5.6, `arXiv:2310.20536v1`, built atop
`RootPool.Promote`), leaving the `(K - 1)`-step feed loop and amortized pop-back to follow-up
slices:
* Swaps the `K` physical value slots between `sRem = dirRootSlab[u₁, qPrev]` and `sTop = sUsed - 1`
  via `forRangeProg` when `sRem < sTop`.
* Rewires the three slab-directory owner fields via private `swapSlabHdrGenProg` (`cost = 16`),
  preserving the `[0, sTop)` slab bijection and `PoolRawTailRep` above `(sTop + 1) * K` (via
  `PoolRawTailRep.congr`).
* Exposes `demoteSwapIfLtGenProg` (`cost ≤ 12 * e.slabSize + 20`, `¬ReadsWidth`) certified by
  `demoteSwapIfLt_framedTriple` (`Memory.FramedTriple`) and `realizes_demoteSwapIfLtGen`
  (`Realizes .exact`).

## Main definitions

* `demoteSwapIfLtGenProg`, `DemoteSwapIfLtPre`: parameter-free (`¬ReadsWidth`) conditional slab-swap
  program and admissibility domain.

## Main results

* `demoteSwapIfLt_framedTriple`, `realizes_demoteSwapIfLtGen`: `Memory.FramedTriple`
  (`cost ≤ 12 * e.slabSize + 20`) and `Realizes .exact` certificates for `demoteSwapIfLtGenProg`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.Bitstream
open Finset

attribute [local wram_arith] tailDirCap poolDirFields dirTailOwnerOrdOff dirTailOwnerRootOff
  dirRootTailPosOff dirSlabOwnerOrdOff dirSlabOwnerRootOff dirRootSlabOff dirSUsedIdx dirTUsedIdx
  dirSlabCntIdx dirSlabCntOff dirRootSlabIdx dirRootTailPosIdx dirSlabOwnerRootIdx
  dirSlabOwnerOrdIdx dirTailOwnerRootIdx dirTailOwnerOrdIdx

/-! ## Section 1: Bounds and `RootPoolRep` Preservation for Slab Swap -/

private structure DemoteDirBounds (e : RootPoolEnv) (u j s : ℕ) : Prop where
  j_lt_mrs : j < maxRootSlabs e
  s_lt_mps : s < maxPoolSlabs e
  rs_lt_sor : dirRootSlabIdx e u j < dirSlabOwnerRootOff e
  mrs_lt : maxRootSlabs e < poolDirFields e

private theorem demote_dir_eq {e : RootPoolEnv} (hs : 1 ≤ e.slabSize) :
    e.tableCap1 / e.slabSize + 1 = maxRootSlabs e ∧
    e.poolCap / e.slabSize + 1 = maxPoolSlabs e ∧
    (∀ u j, dirRootSlabIdx e u j = 2 + e.numRoots + u * (e.tableCap1 / e.slabSize + 1) + j) ∧
    (∀ s, dirSlabOwnerRootIdx e s =
      2 + e.numRoots + e.numRoots * (e.tableCap1 / e.slabSize + 1) + s) ∧
    (∀ s, dirSlabOwnerOrdIdx e s =
      2 + e.numRoots + e.numRoots * (e.tableCap1 / e.slabSize + 1) +
        (e.poolCap / e.slabSize + 1) + s) := by
  refine ⟨?_, ?_, fun u j => ?_, fun s => ?_, fun s => ?_⟩
  all_goals
    dsimp only [dirRootSlabIdx, dirSlabOwnerRootIdx, dirSlabOwnerOrdIdx, dirSlabOwnerOrdOff,
      dirSlabOwnerRootOff, dirRootSlabOff, maxRootSlabs, maxPoolSlabs]
    rw [max_eq_left hs]

private theorem demote_dir_bounds {e : RootPoolEnv} (hs : 1 ≤ e.slabSize) {u : ℕ}
    (hu : u < e.numRoots) (j s : ℕ) (hj : (j + 1) * e.slabSize ≤ e.tableCap1)
    (hs_le : (s + 1) * e.slabSize ≤ e.poolCap) : DemoteDirBounds e u j s := by
  obtain ⟨hmrs, hmps, _, _, _⟩ := demote_dir_eq hs
  have hjm : j < maxRootSlabs e := hmrs ▸ (show j < e.tableCap1 / e.slabSize + 1 by stride_omega)
  have hsm : s < maxPoolSlabs e := hmps ▸ (show s < e.poolCap / e.slabSize + 1 by stride_omega)
  have : u * maxRootSlabs e + j < e.numRoots * maxRootSlabs e := by stride_omega
  have : maxRootSlabs e ≤ e.numRoots * maxRootSlabs e := Nat.le_mul_of_pos_left _ (by omega)
  exact ⟨hjm, hsm, by wram_omega, by wram_omega⟩

private theorem demote_swap_rs_old {V u₁ qPrev sRem sTop u j : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem' : ℕ → ℕ} (hs : 1 ≤ e.slabSize)
    (hrep : RootPoolRep V e counts vals mem₀) (hu : u₁ < e.numRoots)
    (hq_lt : qPrev < readDirField e mem₀ (dirSlabCntIdx u₁))
    (hsTop_def : sTop + 1 = readDirField e mem₀ dirSUsedIdx)
    (hsRem_def : sRem = readDirField e mem₀ (dirRootSlabIdx e u₁ qPrev)) (hlt : sRem < sTop)
    (hu' : u < e.numRoots) (hj : j < readDirField e mem₀ (dirSlabCntIdx u))
    (hne : ¬(u = u₁ ∧ j = qPrev))
    (htop : ¬(u = readDirField e mem₀ (dirSlabOwnerRootIdx e sTop) ∧
      j = readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)))
    (hd_oth : ∀ fidx, fidx ≠ dirRootSlabIdx e (readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
        (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)) →
      fidx ≠ dirSlabOwnerRootIdx e sRem → fidx ≠ dirSlabOwnerOrdIdx e sRem →
      fidx < poolDirFields e → readDirField e mem' fidx = readDirField e mem₀ fidx) :
    readDirField e mem' (dirRootSlabIdx e u j) = readDirField e mem₀ (dirRootSlabIdx e u j) ∧
    readDirField e mem₀ (dirRootSlabIdx e u j) < sTop ∧
    readDirField e mem₀ (dirRootSlabIdx e u j) ≠ sRem := by
  obtain ⟨hsb_lt, hsr, hso, _⟩ := hrep.slab_fwd u hu' j hj
  obtain ⟨hcap_u, hqK_u, _, _⟩ := hrep.root_bounds u hu'
  have hsu_le : (sTop + 1) * e.slabSize ≤ e.poolCap :=
    hsTop_def ▸ (Nat.le_add_right _ _).trans (hrep.st_eq.le.trans hrep.sum_le)
  have ⟨_, _, _, _⟩ := demote_dir_bounds hs hu' j sRem (by stride_omega) (by stride_omega)
  refine ⟨hd_oth _ (fun he => htop ?_) (by wram_omega) (by wram_omega) (by wram_omega),
    Nat.lt_of_le_of_ne (Nat.lt_add_one_iff.mp (hsTop_def ▸ hsb_lt)) fun he =>
      htop ⟨(he ▸ hsr).symm, (he ▸ hso).symm⟩, fun he =>
        let ⟨_, hsrR, hsoR, _⟩ := hrep.slab_fwd u₁ hu qPrev hq_lt
        hne ⟨hsr.symm.trans (he ▸ hsRem_def ▸ hsrR), hso.symm.trans (he ▸ hsRem_def ▸ hsoR)⟩⟩
  have h1 := (congrArg (readDirField e mem₀) he).trans
    (hrep.slab_bwd sTop (hsTop_def ▸ Nat.lt_succ_self sTop)).2.2
  exact ⟨(h1 ▸ hsr).symm, (h1 ▸ hso).symm⟩

private theorem demote_swap_owners_eq {e : RootPoolEnv} {mem₀ mem' : ℕ → ℕ} {sb sRem sTop : ℕ}
    (hs : 1 ≤ e.slabSize) (hsb : sb < sTop) (hlt : sRem < sTop)
    (hsbR : sb ≠ sRem) (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap)
    (huT : readDirField e mem₀ (dirSlabOwnerRootIdx e sTop) < e.numRoots)
    (hjT : (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop) + 1) * e.slabSize ≤ e.tableCap1)
    (hd_oth : ∀ fidx, fidx ≠ dirRootSlabIdx e (readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
        (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)) →
      fidx ≠ dirSlabOwnerRootIdx e sRem → fidx ≠ dirSlabOwnerOrdIdx e sRem →
      fidx < poolDirFields e → readDirField e mem' fidx = readDirField e mem₀ fidx) :
    readDirField e mem' (dirSlabOwnerRootIdx e sb) =
      readDirField e mem₀ (dirSlabOwnerRootIdx e sb) ∧
    readDirField e mem' (dirSlabOwnerOrdIdx e sb) =
      readDirField e mem₀ (dirSlabOwnerOrdIdx e sb) := by
  have ⟨_, _, _, _⟩ := demote_dir_bounds hs huT _ sb hjT (by stride_omega)
  have ⟨_, _, _, _⟩ := demote_dir_bounds hs huT _ sRem hjT (by stride_omega)
  exact ⟨hd_oth _ (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega),
    hd_oth _ (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)⟩

private theorem demote_swap_bwd {V u₁ qPrev sRem sTop : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem' : ℕ → ℕ} (hs : 1 ≤ e.slabSize)
    (hrep : RootPoolRep V e counts vals mem₀)
    (hsTop_def : sTop + 1 = readDirField e mem₀ dirSUsedIdx)
    (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap)
    (hsRem_def : sRem = readDirField e mem₀ (dirRootSlabIdx e u₁ qPrev)) (hlt : sRem < sTop)
    (hrs_new : readDirField e mem'
      (dirRootSlabIdx e (readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
        (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop))) = sRem)
    (hsr_new : readDirField e mem' (dirSlabOwnerRootIdx e sRem) =
      readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
    (hso_new : readDirField e mem' (dirSlabOwnerOrdIdx e sRem) =
      readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop))
    (hd_oth : ∀ fidx, fidx ≠ dirRootSlabIdx e (readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
        (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)) →
      fidx ≠ dirSlabOwnerRootIdx e sRem → fidx ≠ dirSlabOwnerOrdIdx e sRem →
      fidx < poolDirFields e → readDirField e mem' fidx = readDirField e mem₀ fidx) :
    ∀ sb < sTop,
      let u := readDirField e mem' (dirSlabOwnerRootIdx e sb)
      let j := readDirField e mem' (dirSlabOwnerOrdIdx e sb)
      u < e.numRoots ∧ j < readDirField e mem₀ (dirSlabCntIdx u) ∧
      ¬(u = u₁ ∧ j = qPrev) ∧ readDirField e mem' (dirRootSlabIdx e u j) = sb := by
  intro sb hsb
  obtain ⟨huT, hjT, hrsT⟩ := hrep.slab_bwd sTop (hsTop_def ▸ Nat.lt_succ_self sTop)
  by_cases hsbR : sb = sRem
  · subst sb
    dsimp only
    rw [hsr_new, hso_new, hrs_new]
    exact ⟨huT, hjT, fun ⟨hr, ho⟩ => Nat.ne_of_lt hlt (hsRem_def ▸ hr ▸ ho ▸ hrsT), rfl⟩
  · obtain ⟨hu_b, hj_b, hrs_b⟩ := hrep.slab_bwd sb (hsb.trans (hsTop_def ▸ Nat.lt_succ_self sTop))
    obtain ⟨hc_b, hqK_b, _, _⟩ := hrep.root_bounds _ hu_b
    obtain ⟨hc_T, hqK_T, _, _⟩ := hrep.root_bounds _ huT
    have ⟨_, _, _, _⟩ :=
      demote_dir_bounds hs hu_b (readDirField e mem₀ (dirSlabOwnerOrdIdx e sb)) sb
        (by stride_omega) (by stride_omega)
    have how := demote_swap_owners_eq hs hsb hlt hsbR hsK huT (by stride_omega) hd_oth
    have hrs_eq := hd_oth (dirRootSlabIdx e _ _)
      (fun he => absurd (hrs_b.symm.trans ((congrArg (readDirField e mem₀) he).trans hrsT))
        (Nat.ne_of_lt hsb))
      (by wram_omega) (by wram_omega) (by wram_omega)
    exact ⟨how.1 ▸ hu_b, how.1 ▸ how.2 ▸ hj_b,
      fun ⟨hr, ho⟩ => hsbR (hrs_b.symm.trans ((how.1 ▸ hr) ▸ (how.2 ▸ ho) ▸ hsRem_def.symm)),
      by rw [how.1, how.2, hrs_eq, hrs_b]⟩

private theorem demote_swap_slabs {V u₁ qPrev sRem sTop : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {mem₀ mem' : ℕ → ℕ} (hs : 1 ≤ e.slabSize)
    (hrep : RootPoolRep V e counts vals mem₀) (hu : u₁ < e.numRoots)
    (hq_lt : qPrev < readDirField e mem₀ (dirSlabCntIdx u₁))
    (hsTop_def : sTop + 1 = readDirField e mem₀ dirSUsedIdx)
    (hsRem_def : sRem = readDirField e mem₀ (dirRootSlabIdx e u₁ qPrev)) (hlt : sRem < sTop)
    (hrs_new : readDirField e mem'
      (dirRootSlabIdx e (readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
        (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop))) = sRem)
    (hsr_new : readDirField e mem' (dirSlabOwnerRootIdx e sRem) =
      readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
    (hso_new : readDirField e mem' (dirSlabOwnerOrdIdx e sRem) =
      readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop))
    (hd_oth : ∀ fidx, fidx ≠ dirRootSlabIdx e (readDirField e mem₀ (dirSlabOwnerRootIdx e sTop))
        (readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)) →
      fidx ≠ dirSlabOwnerRootIdx e sRem → fidx ≠ dirSlabOwnerOrdIdx e sRem →
      fidx < poolDirFields e → readDirField e mem' fidx = readDirField e mem₀ fidx)
    (hp_rem : ∀ off < e.slabSize,
      readPoolSlot e mem' (sRem * e.slabSize + off) =
        readPoolSlot e mem₀ (sTop * e.slabSize + off))
    (hp_oth : ∀ p < e.poolCap,
      (∀ off < e.slabSize, p ≠ sRem * e.slabSize + off ∧ p ≠ sTop * e.slabSize + off) →
      readPoolSlot e mem' p = readPoolSlot e mem₀ p) :
    (∀ u < e.numRoots, ∀ j < readDirField e mem₀ (dirSlabCntIdx u),
      ¬(u = u₁ ∧ j = qPrev) →
      let sb := readDirField e mem' (dirRootSlabIdx e u j)
      sb < sTop ∧
      readDirField e mem' (dirSlabOwnerRootIdx e sb) = u ∧
      readDirField e mem' (dirSlabOwnerOrdIdx e sb) = j ∧
      ∀ off < e.slabSize,
        readPoolSlot e mem' (sb * e.slabSize + off) = vals u (j * e.slabSize + off)) ∧
    (∀ sb < sTop,
      let u := readDirField e mem' (dirSlabOwnerRootIdx e sb)
      let j := readDirField e mem' (dirSlabOwnerOrdIdx e sb)
      u < e.numRoots ∧ j < readDirField e mem₀ (dirSlabCntIdx u) ∧
      ¬(u = u₁ ∧ j = qPrev) ∧ readDirField e mem' (dirRootSlabIdx e u j) = sb) := by
  have hsK : (sTop + 1) * e.slabSize ≤ e.poolCap :=
    hsTop_def ▸ (Nat.le_add_right _ _).trans (hrep.st_eq.le.trans hrep.sum_le)
  refine ⟨fun u hu' j hj hne => ?_,
    demote_swap_bwd hs hrep hsTop_def hsK hsRem_def hlt hrs_new hsr_new hso_new hd_oth⟩
  obtain ⟨huT, hjT, hrsT⟩ := hrep.slab_bwd sTop (hsTop_def ▸ Nat.lt_succ_self sTop)
  obtain ⟨_, _, _, hpT_eq⟩ := hrep.slab_fwd _ huT _ hjT
  by_cases htop : u = readDirField e mem₀ (dirSlabOwnerRootIdx e sTop) ∧
      j = readDirField e mem₀ (dirSlabOwnerOrdIdx e sTop)
  · rcases htop with ⟨rfl, rfl⟩
    dsimp only
    rw [hrs_new, hsr_new, hso_new]
    exact ⟨hlt, rfl, rfl, fun off hoff => by rw [hp_rem off hoff, ← hpT_eq off hoff, hrsT]⟩
  · obtain ⟨_, hsr, hso, hps⟩ := hrep.slab_fwd u hu' j hj
    obtain ⟨hrs_old, hsb_ltT, hsb_neR⟩ :=
      demote_swap_rs_old hs hrep hu hq_lt hsTop_def hsRem_def hlt hu' hj hne htop hd_oth
    obtain ⟨hc_T, hqK_T, _, _⟩ := hrep.root_bounds _ huT
    have how := demote_swap_owners_eq hs hsb_ltT hlt hsb_neR hsK huT (by stride_omega) hd_oth
    rw [hrs_old]
    exact ⟨hsb_ltT, how.1 ▸ hsr, how.2 ▸ hso, fun off hoff =>
      (hp_oth _ (by stride_omega) fun off' hoff' =>
        ⟨fun he => hsb_neR (Nat.mul_add_inj_right hoff hoff' he).1, fun _ => by stride_omega⟩).trans
        (hps off hoff)⟩

/-! ## Section 2: Slab-Slot Swap Loop, Header Swap, and `demoteSwapIfLtGenProg` -/

private def swapSlabSlotStepGenProg : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.Prog Unit
  | ((e, (sRem, sTop)), off) => do
    let vRem ← readPoolSlotGenProg (e, sRem * e.slabSize + off)
    let vTop ← readPoolSlotGenProg (e, sTop * e.slabSize + off)
    writePoolSlotGenProg (e, (sRem * e.slabSize + off, vTop))
    writePoolSlotGenProg (e, (sTop * e.slabSize + off, vRem))

private def SwapSlabSlotStepPre (w : ℕ) : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.State → Prop
  | ((e, (sRem, sTop)), off), s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      sRem < sTop ∧
      (sTop + 1) * e.slabSize ≤ e.poolCap ∧
      off < e.slabSize ∧
      readPoolSlot e s.mem (sRem * e.slabSize + off) < V ∧
      readPoolSlot e s.mem (sTop * e.slabSize + off) < V

private theorem swapSlabSlotStep_cost (x : (RootPoolEnv × (ℕ × ℕ)) × ℕ) (t : Memory.State) :
    1 ≤ memoryCost (swapSlabSlotStepGenProg x) t := by
  rcases x with ⟨⟨e, ⟨sRem, sTop⟩⟩, off⟩
  dsimp only [swapSlabSlotStepGenProg]
  rw [memoryCost_bind', memoryCost_bind', memoryCost_bind', memoryCost_writePoolSlotGenProg]
  omega

private theorem realizes_swapSlabSlotStepGen :
    Realizes .exact swapSlabSlotStepGenProg WordEncoding.encode WordEncoding.encode
      SwapSlabSlotStepPre (fun _ _ => 0) := by
  realize [realizes_readPoolSlotGen, realizes_writePoolSlotGen]
  all_goals
    rcases d with ⟨⟨e, ⟨sRem, sTop⟩⟩, off⟩
    obtain ⟨totalBits, V, hv, hfr, hlt, hsK, hoff, hvR, hvT⟩ := h
    have hpc_w : e.poolCap < 2 ^ w := by
      have hk6 := rootPool_coord_fit_left hwords 6
      rwa [encRootPoolEnv_coord_6] at hk6
    obtain ⟨_, _, ht_pc, hr_pc⟩ : V ≤ 2 ^ w ∧ e.slabSize < 2 ^ w ∧
        sTop * e.slabSize + off < e.poolCap ∧ sRem * e.slabSize + off < e.poolCap :=
      ⟨hv.hV_vb.trans (Nat.pow_le_pow_right Nat.two_pos hv.hval_w), by stride_omega,
        by stride_omega, by stride_omega⟩
    have hfr1 := (readPoolSlot_framedTriple hv hfr hr_pc).post
    have hfr2 := (readPoolSlot_framedTriple hv hfr ht_pc).post
    obtain ⟨hfr_w1, _, _, _, _⟩ := (writePoolSlot_framedTriple hv hmem hfr hr_pc hvT).post
    simp only [← clientState_width w, ← clientResult_width w, hfr1.2, hfr2.2, hfr1.1, hfr2.1]
    first
    | exact ⟨totalBits, V, hv, hfr, by assumption⟩
    | exact ⟨totalBits, V, hv, by first | exact hfr | exact hfr_w1 ▸ hfr,
        by assumption, by assumption⟩
    | omega
    | wram_omega

private abbrev SwapSlabInv (e : RootPoolEnv) (w sRem sTop : ℕ) (s₀ : Memory.State)
    (k : ℕ) (t : Memory.State) : Prop :=
  t.frontier = s₀.frontier ∧ Memory.WellFormed w t ∧
  (∀ fidx < poolDirFields e, readDirField e t.mem fidx = readDirField e s₀.mem fidx) ∧
  (∀ off < k,
    readPoolSlot e t.mem (sRem * e.slabSize + off) =
      readPoolSlot e s₀.mem (sTop * e.slabSize + off) ∧
    readPoolSlot e t.mem (sTop * e.slabSize + off) =
      readPoolSlot e s₀.mem (sRem * e.slabSize + off)) ∧
  (∀ p < e.poolCap,
    (∀ off < k, p ≠ sRem * e.slabSize + off ∧ p ≠ sTop * e.slabSize + off) →
    readPoolSlot e t.mem p = readPoolSlot e s₀.mem p) ∧
  (∀ off width,
    (off + width ≤ e.valPoolBitOff ∨ e.valPoolBitOff + poolValBits e ≤ off) →
    readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s₀.mem)

private theorem swapSlabSlotStep_framed {w totalBits V sRem sTop k : ℕ} {e : RootPoolEnv}
    {s₀ t : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s₀.frontier)
    (hlt : sRem < sTop) (hk : k < e.slabSize) (hinv : SwapSlabInv e w sRem sTop s₀ k t)
    (hvR : readPoolSlot e s₀.mem (sRem * e.slabSize + k) < V)
    (hvT : readPoolSlot e s₀.mem (sTop * e.slabSize + k) < V)
    (hr_pc : sRem * e.slabSize + k < e.poolCap) (ht_pc : sTop * e.slabSize + k < e.poolCap)
    (hr_eq : readPoolSlot e t.mem (sRem * e.slabSize + k) =
      readPoolSlot e s₀.mem (sRem * e.slabSize + k))
    (ht_eq : readPoolSlot e t.mem (sTop * e.slabSize + k) =
      readPoolSlot e s₀.mem (sTop * e.slabSize + k)) :
    Memory.FramedTriple w t (swapSlabSlotStepGenProg ((e, (sRem, sTop)), k)) 12
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t' =>
      SwapSlabInv e w sRem sTop s₀ (k + 1) t' := by
  obtain ⟨ht_fr, hwf_t, hd_t, hsw_t, hp_oth_t, hdis_t⟩ := hinv
  have hr1 := (readPoolSlot_framedTriple hv (ht_fr ▸ hfr) hr_pc).mono le_rfl
    fun _ _ h => And.intro (h.1.trans hr_eq) h.2
  have hr2 := (readPoolSlot_framedTriple hv (ht_fr ▸ hfr) ht_pc).mono le_rfl
    fun _ _ h => And.intro (h.1.trans ht_eq) h.2
  obtain ⟨_, t₁, _, _, hft₁, _, ⟨hfr₁, hR₁, hp₁, hd₁, hdis₁⟩, hwf₁⟩ :=
    ((writePoolSlot_framedTriple hv hwf_t (ht_fr ▸ hfr) hr_pc hvT).wellFormed hwf_t).exists_eq
  obtain ⟨_, t₂, _, _, hft₂, _, ⟨hfr₂, hT₂, hp₂, hd₂, hdis₂⟩, hwf₂⟩ :=
    ((writePoolSlot_framedTriple hv hwf₁ (hfr₁ ▸ ht_fr ▸ hfr) ht_pc hvR).wellFormed hwf₁).exists_eq
  unfold swapSlabSlotStepGenProg
  framed_walk
  refine ⟨hfr₂.trans (hfr₁.trans ht_fr), hwf₂,
    fun fidx hf => (hd₂ fidx hf).trans ((hd₁ fidx hf).trans (hd_t fidx hf)), fun off hoff => ?_,
    fun p hp hne => (hp₂ p (hne k (Nat.lt_succ_self k)).2).trans
      ((hp₁ p (hne k (Nat.lt_succ_self k)).1).trans
        (hp_oth_t p hp fun off hoff => hne off (Nat.lt_succ_of_lt hoff))),
    fun off width hd => (hdis₂ off width hd).trans ((hdis₁ off width hd).trans
      (hdis_t off width hd))⟩
  rcases (Nat.lt_add_one_iff.mp hoff).eq_or_lt with rfl | hoff_lt
  · exact ⟨(hp₂ _ (by stride_omega)).trans hR₁, hT₂⟩
  · exact ⟨(hp₂ _ (by stride_omega)).trans ((hp₁ _ (by stride_omega)).trans (hsw_t _ hoff_lt).1),
      (hp₂ _ (by stride_omega)).trans ((hp₁ _ (by stride_omega)).trans (hsw_t _ hoff_lt).2)⟩

private def swapSlabSlotLoopProg : (RootPoolEnv × (ℕ × ℕ)) × ℕ → Memory.Prog Unit :=
  fun (env, n) => forRangeProg swapSlabSlotStepGenProg env n

private theorem realizes_swapSlabSlotLoop :
    Realizes .exact swapSlabSlotLoopProg WordEncoding.encode WordEncoding.encode
      (fun w (env, n) s => forRangeSafe swapSlabSlotStepGenProg SwapSlabSlotStepPre w env n s)
      (fun _ _ => 0) :=
  realizes_forRangeProg realizes_swapSlabSlotStepGen swapSlabSlotStep_cost

private theorem swapSlabSlotLoop_framed {w totalBits V sRem sTop : ℕ} {e : RootPoolEnv}
    {s₀ : Memory.State} (hv : RootPoolEnvValid w totalBits V e)
    (hwf₀ : Memory.WellFormed w s₀) (hfr : e.streamBase + packedWords totalBits 1 w ≤ s₀.frontier)
    (hlt : sRem < sTop)
    (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap)
    (hvR₀ : ∀ off < e.slabSize, readPoolSlot e s₀.mem (sRem * e.slabSize + off) < V)
    (hvT₀ : ∀ off < e.slabSize, readPoolSlot e s₀.mem (sTop * e.slabSize + off) < V) :
    forRangeSafe swapSlabSlotStepGenProg SwapSlabSlotStepPre w (e, (sRem, sTop)) e.slabSize s₀ ∧
      Memory.FramedTriple w s₀ (swapSlabSlotLoopProg ((e, (sRem, sTop)), e.slabSize))
        (12 * e.slabSize) (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w))
        fun () t => SwapSlabInv e w sRem sTop s₀ e.slabSize t :=
  forRangeProg_framed (body := swapSlabSlotStepGenProg) (bodySafe := SwapSlabSlotStepPre)
    (c := 12) (SwapSlabInv e w sRem sTop s₀)
    ⟨rfl, hwf₀, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩
    (fun k hk t hinv _ => by
      have hr_pc : sRem * e.slabSize + k < e.poolCap := by stride_omega
      have ht_pc : sTop * e.slabSize + k < e.poolCap := by stride_omega
      have hr_eq := hinv.2.2.2.2.1 _ hr_pc fun off hoff =>
        ⟨fun h => Nat.ne_of_gt hk (by stride_omega), by stride_omega⟩
      have ht_eq := hinv.2.2.2.2.1 _ ht_pc fun off hoff =>
        ⟨by stride_omega, fun h => Nat.ne_of_gt hk (by stride_omega)⟩
      exact ⟨⟨totalBits, V, hv, hinv.1 ▸ hfr, hlt, hsK, hk, hr_eq ▸ hvR₀ k hk, ht_eq ▸ hvT₀ k hk⟩,
        swapSlabSlotStep_framed hv hfr hlt hk hinv (hvR₀ k hk) (hvT₀ k hk) hr_pc ht_pc hr_eq ht_eq⟩)
    fun _ h _ => h

private def swapSlabHdrGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog Unit
  | (e, (sRem, sTop)) => do
    let mrs ← pure (e.tableCap1 / e.slabSize + 1)
    let mps ← pure (e.poolCap / e.slabSize + 1)
    let offSR ← pure (2 + e.numRoots + e.numRoots * mrs)
    let uTop ← readDirFieldGenProg (e, offSR + sTop)
    let jTop ← readDirFieldGenProg (e, offSR + mps + sTop)
    writeDirFieldGenProg (e, (2 + e.numRoots + uTop * mrs + jTop, sRem))
    writeDirFieldGenProg (e, (offSR + sRem, uTop))
    writeDirFieldGenProg (e, (offSR + mps + sRem, jTop))

private def SwapSlabHdrPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (sRem, sTop)), s =>
    ∃ totalBits V,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      sRem < sTop ∧
      (sTop + 1) * e.slabSize ≤ e.poolCap ∧
      readDirField e s.mem (dirSlabOwnerRootIdx e sTop) < e.numRoots ∧
      (readDirField e s.mem (dirSlabOwnerOrdIdx e sTop) + 1) * e.slabSize ≤ e.tableCap1

private theorem swapSlabHdr_ptr_bounds {e : RootPoolEnv} {sRem sTop uTop jTop : ℕ}
    (hslab : 1 ≤ e.slabSize) (hptr : RootPoolPtrBounds e) (hlt : sRem < sTop)
    (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap) (hu_top : uTop < e.numRoots)
    (hjK_top : (jTop + 1) * e.slabSize ≤ e.tableCap1) :
    DemoteDirBounds e uTop jTop sTop ∧ DemoteDirBounds e uTop jTop sRem ∧
      sRem < 2 ^ e.ptrBits ∧ uTop < 2 ^ e.ptrBits ∧ jTop < 2 ^ e.ptrBits := by
  have hbd_top := demote_dir_bounds hslab hu_top jTop sTop hjK_top hsK
  have hbd_rem := demote_dir_bounds hslab hu_top jTop sRem hjK_top (by stride_omega)
  have h2nr : e.numRoots ≤ tailDirCap e := by
    dsimp only [tailDirCap]
    stride_omega
  exact ⟨hbd_top, hbd_rem, hbd_rem.s_lt_mps.trans_le hptr.maxPoolSlabs_le,
    hu_top.trans_le (h2nr.trans hptr.tailDir_le),
    hbd_top.j_lt_mrs.trans_le hptr.maxRootSlabs_le⟩

private theorem realizes_swapSlabHdrGen :
    Realizes .exact swapSlabHdrGenProg WordEncoding.encode WordEncoding.encode
      SwapSlabHdrPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_writeDirFieldGen]
  all_goals
    rcases d with ⟨e, ⟨sRem, sTop⟩⟩
    obtain ⟨totalBits, V, hv, hfr, hptr, hlt, hsK, hu_top, hjK_top⟩ := h
    have := rootPool_dirFields_lt_pow hv
    obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, hsR_ptr, hu_ptr, hj_ptr⟩ :=
      swapSlabHdr_ptr_bounds hv.hslab hptr hlt hsK hu_top hjK_top
    obtain ⟨hmrs, hmps, h_rs, h_sor, h_soo⟩ := demote_dir_eq hv.hslab
    repeat (rw [clientState_readDirFieldGenProg] at *)
    simp only [clientResult_readDirFieldGenProg, h_rs, h_sor, h_soo, hmrs, hmps] at *
    first
    | exact ⟨totalBits, V, hv, hfr, by first | omega | wram_omega⟩
    | exact ⟨totalBits, V, hv, by repeat (first | exact hfr |
        refine Nat.le_trans ?_ (frontier_le_clientState (w := 0) _ _)),
        by first | omega | wram_omega, by assumption⟩
    | omega
    | wram_omega [hv.hslab]

private theorem swapSlabHdr_framedTriple {w totalBits V sRem sTop : ℕ} {e : RootPoolEnv}
    {s : Memory.State} (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hlt : sRem < sTop) (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap)
    (hu_top : readDirField e s.mem (dirSlabOwnerRootIdx e sTop) < e.numRoots)
    (hjK_top : (readDirField e s.mem (dirSlabOwnerOrdIdx e sTop) + 1) * e.slabSize ≤ e.tableCap1) :
    let uTop := readDirField e s.mem (dirSlabOwnerRootIdx e sTop)
    let jTop := readDirField e s.mem (dirSlabOwnerOrdIdx e sTop)
    Memory.FramedTriple w s (swapSlabHdrGenProg (e, (sRem, sTop))) 16
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun () t =>
      t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      readDirField e t.mem (dirRootSlabIdx e uTop jTop) = sRem ∧
      readDirField e t.mem (dirSlabOwnerRootIdx e sRem) = uTop ∧
      readDirField e t.mem (dirSlabOwnerOrdIdx e sRem) = jTop ∧
      (∀ fidx, fidx ≠ dirRootSlabIdx e uTop jTop → fidx ≠ dirSlabOwnerRootIdx e sRem →
        fidx ≠ dirSlabOwnerOrdIdx e sRem → readDirField e t.mem fidx = readDirField e s.mem fidx) ∧
      (∀ p < e.poolCap, readPoolSlot e t.mem p = readPoolSlot e s.mem p) ∧
      (∀ off width, (off + width ≤ e.dirBitOff ∨ e.dirBitOff + poolDirBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  intro uTop jTop
  obtain ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, hsR_ptr, hu_ptr, hj_ptr⟩ :=
    swapSlabHdr_ptr_bounds hv.hslab hptr hlt hsK hu_top hjK_top
  obtain ⟨hmrs, hmps, _, _, _⟩ := demote_dir_eq hv.hslab
  have hr1 := readDirField_framedTriple hv hfr (idx := dirSlabOwnerRootIdx e sTop) (by wram_omega)
  have hr2 := readDirField_framedTriple hv hfr (idx := dirSlabOwnerOrdIdx e sTop) (by wram_omega)
  obtain ⟨_, t₁, _, _, hft₁, _, ⟨hfr₁, hrd₁, hd₁, hp₁, hdis₁⟩, hwf₁⟩ :=
    ((writeDirField_framedTriple hv hwf hfr (idx := dirRootSlabIdx e uTop jTop) (by wram_omega)
      hsR_ptr).wellFormed hwf).exists_eq
  obtain ⟨_, t₂, _, _, hft₂, _, ⟨hfr₂, hrd₂, hd₂, hp₂, hdis₂⟩, hwf₂⟩ :=
    ((writeDirField_framedTriple hv hwf₁ (hfr₁ ▸ hfr) (idx := dirSlabOwnerRootIdx e sRem)
      (by wram_omega) hu_ptr).wellFormed hwf₁).exists_eq
  obtain ⟨_, t₃, _, _, hft₃, _, ⟨hfr₃, hrd₃, hd₃, hp₃, hdis₃⟩, hwf₃⟩ :=
    ((writeDirField_framedTriple hv hwf₂ (hfr₂ ▸ hfr₁ ▸ hfr) (idx := dirSlabOwnerOrdIdx e sRem)
      (by wram_omega) hj_ptr).wellFormed hwf₂).exists_eq
  unfold swapSlabHdrGenProg
  framed_walk [pure_bind, hmrs, hmps]
  exact ⟨hfr₃.trans (hfr₂.trans hfr₁), hwf₃,
    (hd₃ _ (by wram_omega)).trans ((hd₂ _ (by wram_omega)).trans hrd₁),
    (hd₃ _ (by wram_omega)).trans hrd₂, hrd₃,
    fun f h1 h2 h3 => (hd₃ f h3).trans ((hd₂ f h2).trans (hd₁ f h1)),
    fun p hp => (hp₃ p hp).trans ((hp₂ p hp).trans (hp₁ p hp)),
    fun o wd hd => (hdis₃ o wd hd).trans ((hdis₂ o wd hd).trans (hdis₁ o wd hd))⟩

/-- Parameter-free `Memory.Prog` conditionally swapping physical slab
`sRem = dirRootSlab[u₁, qPrev]` with `sTop = sUsed - 1` when `sRem < sTop`, returning `sTop`. -/
def demoteSwapIfLtGenProg : RootPoolEnv × (ℕ × ℕ) → Memory.Prog ℕ
  | (e, (u₁, qPrev)) => do
    let sUsed ← readDirFieldGenProg (e, 0)
    let sTop ← pure (sUsed - 1)
    let mrs ← pure (e.tableCap1 / e.slabSize + 1)
    let sRem ← readDirFieldGenProg (e, 2 + e.numRoots + u₁ * mrs + qPrev)
    if sRem < sTop then
      swapSlabSlotLoopProg ((e, (sRem, sTop)), e.slabSize)
      swapSlabHdrGenProg (e, (sRem, sTop))
      pure sTop
    else
      pure sTop

/-- Admissibility domain for `demoteSwapIfLtGenProg`. -/
@[expose] def DemoteSwapIfLtPre (w : ℕ) : RootPoolEnv × (ℕ × ℕ) → Memory.State → Prop
  | (e, (u₁, qPrev)), s =>
    ∃ totalBits V counts vals,
      RootPoolEnvValid w totalBits V e ∧
      e.streamBase + packedWords totalBits 1 w ≤ s.frontier ∧
      RootPoolPtrBounds e ∧
      RootPoolRep V e counts vals s.mem ∧
      u₁ < e.numRoots ∧
      qPrev < readDirField e s.mem (dirSlabCntIdx u₁)

private theorem demoteSwapIfLt_stages {w totalBits V u₁ qPrev : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hq_lt : qPrev < readDirField e s.mem (dirSlabCntIdx u₁)) :
    let sUsed := readDirField e s.mem dirSUsedIdx
    let sTop := sUsed - 1
    let sRem := readDirField e s.mem (dirRootSlabIdx e u₁ qPrev)
    (sTop + 1) * e.slabSize ≤ e.poolCap ∧
    (sRem < sTop →
      let s1 := (Memory.spec 0).clientState s (swapSlabSlotLoopProg ((e, (sRem, sTop)), e.slabSize))
      forRangeSafe swapSlabSlotStepGenProg SwapSlabSlotStepPre w (e, (sRem, sTop)) e.slabSize s ∧
      SwapSlabHdrPre w (e, (sRem, sTop)) s1) := by
  intro sUsed sTop sRem
  obtain ⟨hsR_lt, _, _, hvR_sl⟩ := hrep.slab_fwd u₁ hu qPrev hq_lt
  have hsu_eq : sTop + 1 = sUsed :=
    Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hsR_lt)
  have hsK : (sTop + 1) * e.slabSize ≤ e.poolCap :=
    hsu_eq.symm ▸ (Nat.le_add_right _ _).trans (hrep.st_eq.le.trans hrep.sum_le)
  refine ⟨hsK, fun hlt => ?_⟩
  obtain ⟨huT, hjT, hrsT⟩ := hrep.slab_bwd sTop (Nat.lt_of_lt_of_eq (Nat.lt_succ_self sTop) hsu_eq)
  obtain ⟨⟨_, _, _, hvT_sl⟩, ⟨_, hqK_u, _, hv_u⟩, ⟨hcT, hqK_T, _, hv_T⟩⟩ : _ ∧ _ ∧ _ :=
    ⟨hrep.slab_fwd _ huT _ hjT, hrep.root_bounds u₁ hu, hrep.root_bounds _ huT⟩
  have hsw := swapSlabSlotLoop_framed hv hwf hfr hlt hsK
    (fun off hoff => hvR_sl off hoff ▸ hv_u _ (by stride_omega))
    (fun off hoff => (hrsT ▸ hvT_sl) off hoff ▸ hv_T _ (by stride_omega))
  obtain ⟨hfr1, _, hd1, _, _, _⟩ := hsw.2.post
  have hjK_T : (readDirField e s.mem (dirSlabOwnerOrdIdx e sTop) + 1) * e.slabSize ≤ e.tableCap1 :=
    by stride_omega
  have := (demote_dir_bounds hv.hslab huT (readDirField e s.mem (dirSlabOwnerOrdIdx e sTop))
    sTop hjK_T hsK).s_lt_mps
  have hcw := clientState_width w (swapSlabSlotLoopProg ((e, (sRem, sTop)), e.slabSize)) s
  exact ⟨hsw.1, totalBits, V, hv, hcw ▸ hfr1 ▸ hfr, hptr, hlt, hsK,
    hcw ▸ hd1 (dirSlabOwnerRootIdx e sTop) (by wram_omega) ▸ huT,
    hcw ▸ hd1 (dirSlabOwnerOrdIdx e sTop) (by wram_omega) ▸ hjK_T⟩

/-- Uniform parameter-free `Realizes .exact` certificate for `demoteSwapIfLtGenProg`. -/
theorem realizes_demoteSwapIfLtGen :
    Realizes .exact demoteSwapIfLtGenProg WordEncoding.encode WordEncoding.encode
      DemoteSwapIfLtPre (fun _ _ => 0) := by
  realize [realizes_readDirFieldGen, realizes_swapSlabSlotLoop, realizes_swapSlabHdrGen]
  all_goals
    rcases d with ⟨e, ⟨u₁, qPrev⟩⟩
    obtain ⟨totalBits, V, counts, vals, hv, hfr, hptr, hrep, hu, hq_lt⟩ := h
    obtain ⟨hst1, hst2⟩ := demoteSwapIfLt_stages hv hmem hfr hptr hrep hu hq_lt
    obtain ⟨hc_u, hqK_u, _, _⟩ := hrep.root_bounds u₁ hu
    have ⟨_, _, _, hmrs_lt⟩ := demote_dir_bounds hv.hslab hu qPrev 0 (by stride_omega)
      (by stride_omega)
    obtain ⟨hmrs, _, h_rs, _, _⟩ := demote_dir_eq hv.hslab
    obtain ⟨_, _, _⟩ : _ ∧ _ ∧ _ := ⟨rootPool_dirFields_lt_pow hv,
      hmrs ▸ hmrs_lt.trans (rootPool_dirFields_lt_pow hv),
      Nat.lt_of_le_of_lt (Nat.zero_le _) (hrep.slab_fwd u₁ hu qPrev hq_lt).1⟩
    repeat (rw [clientState_readDirFieldGenProg] at *)
    simp only [clientResult_readDirFieldGenProg, h_rs, dirSUsedIdx] at *
    first
    | exact ⟨totalBits, V, hv, hfr, by first | omega | wram_omega⟩
    | exact (hst2 (by assumption)).1 | exact (hst2 (by assumption)).2
    | omega
    | wram_omega [hv.hslab]

private theorem demoteSwap_lt_framed {w totalBits V u₁ qPrev sTop sRem : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hq_lt : qPrev < readDirField e s.mem (dirSlabCntIdx u₁))
    (hsu_eq : sTop + 1 = readDirField e s.mem dirSUsedIdx)
    (hsK : (sTop + 1) * e.slabSize ≤ e.poolCap)
    (hsRem_def : sRem = readDirField e s.mem (dirRootSlabIdx e u₁ qPrev)) (hlt : sRem < sTop)
    (hvR_sl : ∀ off < e.slabSize,
      readPoolSlot e s.mem (sRem * e.slabSize + off) = vals u₁ (qPrev * e.slabSize + off))
    (hraw0 : PoolRawTailRep V e ((sTop + 1) * e.slabSize)
      (fun u o => u < e.numRoots ∧ o < counts u - readDirField e s.mem (dirSlabCntIdx u) *
        e.slabSize)
      (fun u o => vals u (readDirField e s.mem (dirSlabCntIdx u) * e.slabSize + o)) s.mem)
    (hbd : DemoteDirBounds e u₁ qPrev sRem) :
    Memory.FramedTriple w s
      (do
        swapSlabSlotLoopProg ((e, (sRem, sTop)), e.slabSize)
        swapSlabHdrGenProg (e, (sRem, sTop))
        pure sTop)
      (12 * e.slabSize + 16)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = sTop ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      (sTop + 1) * e.slabSize ≤ e.poolCap ∧
      readDirField e t.mem dirSUsedIdx = sTop + 1 ∧
      readDirField e t.mem dirTUsedIdx = readDirField e s.mem dirTUsedIdx ∧
      (∀ u < e.numRoots,
        readDirField e t.mem (dirSlabCntIdx u) = readDirField e s.mem (dirSlabCntIdx u)) ∧
      (∀ off < e.slabSize,
        readPoolSlot e t.mem (sTop * e.slabSize + off) = vals u₁ (qPrev * e.slabSize + off)) ∧
      (∀ u < e.numRoots, ∀ j < readDirField e s.mem (dirSlabCntIdx u), ¬(u = u₁ ∧ j = qPrev) →
        let sb := readDirField e t.mem (dirRootSlabIdx e u j)
        sb < sTop ∧ readDirField e t.mem (dirSlabOwnerRootIdx e sb) = u ∧
        readDirField e t.mem (dirSlabOwnerOrdIdx e sb) = j ∧
        ∀ off < e.slabSize,
          readPoolSlot e t.mem (sb * e.slabSize + off) = vals u (j * e.slabSize + off)) ∧
      (∀ sb < sTop,
        let u := readDirField e t.mem (dirSlabOwnerRootIdx e sb)
        let j := readDirField e t.mem (dirSlabOwnerOrdIdx e sb)
        u < e.numRoots ∧ j < readDirField e s.mem (dirSlabCntIdx u) ∧
        ¬(u = u₁ ∧ j = qPrev) ∧ readDirField e t.mem (dirRootSlabIdx e u j) = sb) ∧
      PoolRawTailRep V e ((sTop + 1) * e.slabSize)
        (fun u o => u < e.numRoots ∧ o < counts u - readDirField e s.mem (dirSlabCntIdx u) *
          e.slabSize)
        (fun u o => vals u (readDirField e s.mem (dirSlabCntIdx u) * e.slabSize + o)) t.mem ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  obtain ⟨huT, hjT, hrsT⟩ := hrep.slab_bwd sTop (Nat.lt_of_lt_of_eq (Nat.lt_succ_self sTop) hsu_eq)
  obtain ⟨⟨_, _, _, hvT_sl⟩, ⟨hc_u, hqK_u, _, hv_u⟩, ⟨hc_T, hqK_T, _, hv_T⟩⟩ : _ ∧ _ ∧ _ :=
    ⟨hrep.slab_fwd _ huT _ hjT, hrep.root_bounds u₁ hu, hrep.root_bounds _ huT⟩
  obtain ⟨_, t₁, _, _, hsw_ft, _, hfr₁, hwf₁, hd₁, hsw₁, hp_oth₁, hdis₁⟩ :=
    (swapSlabSlotLoop_framed hv hwf hfr hlt hsK
      (fun off hoff => (hvR_sl off hoff).symm ▸ hv_u _ (by stride_omega))
      (fun off hoff => (hrsT ▸ hvT_sl) off hoff ▸ hv_T _ (by stride_omega))).2.exists_eq
  have ⟨_, _, _, _⟩ := demote_dir_bounds hv.hslab huT
    (readDirField e s.mem (dirSlabOwnerOrdIdx e sTop)) sTop (by stride_omega) hsK
  have ⟨_, _, _, _⟩ := hbd
  have hsr_eq1 := hd₁ (dirSlabOwnerRootIdx e sTop) (by wram_omega)
  have hso_eq1 := hd₁ (dirSlabOwnerOrdIdx e sTop) (by wram_omega)
  obtain ⟨_, t₂, _, _, hhdr_ft, _, hfr₂, hwf₂, hrs₂, hsr₂, hso₂, hd₂, hp₂, hdis₂⟩ :=
    (swapSlabHdr_framedTriple hv hwf₁ (hfr₁ ▸ hfr) hptr hlt hsK (hsr_eq1 ▸ huT)
      (hso_eq1 ▸ by stride_omega)).exists_eq
  framed_walk
  have hd20 {f} (h1 : f ≠ dirRootSlabIdx e (readDirField e s.mem (dirSlabOwnerRootIdx e sTop))
      (readDirField e s.mem (dirSlabOwnerOrdIdx e sTop)))
      (h2 : f ≠ dirSlabOwnerRootIdx e sRem) (h3 : f ≠ dirSlabOwnerOrdIdx e sRem)
      (hf : f < poolDirFields e) := (hd₂ f (hsr_eq1 ▸ hso_eq1 ▸ h1) h2 h3).trans (hd₁ f hf)
  have h_slabs := demote_swap_slabs hv.hslab hrep hu hq_lt hsu_eq hsRem_def hlt
    (hsr_eq1 ▸ hso_eq1 ▸ hrs₂) (hsr_eq1 ▸ hsr₂) (hso_eq1 ▸ hso₂) (fun _ => hd20)
    (fun off hoff => (hp₂ _ (by stride_omega)).trans (hsw₁ off hoff).1)
    (fun p hp hne => (hp₂ p hp).trans (hp_oth₁ p hp hne))
  have htu2 :=
    hd20 (f := dirTUsedIdx) (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)
  have := hv.hdir_val
  exact ⟨rfl, hfr₂.trans hfr₁, hwf₂, hsK,
    (hd20 (f := dirSUsedIdx) (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)).trans
      hsu_eq.symm, htu2,
    fun u hu' => hd20 (f := dirSlabCntIdx u) (by wram_omega) (by wram_omega) (by wram_omega)
      (by wram_omega),
    fun off hoff => (hp₂ _ (by stride_omega)).trans ((hsw₁ off hoff).2.trans
      (hsRem_def ▸ hvR_sl off hoff)), h_slabs.1, h_slabs.2,
    hraw0.congr htu2 (fun f hge hf => hd20 (by wram_omega) (by wram_omega) (by wram_omega) hf)
      (fun p hp_ge hp => (hp₂ p hp).trans (hp_oth₁ p hp fun off hoff =>
        ⟨fun _ => by stride_omega, fun _ => by stride_omega⟩)),
    fun off width hd => (hdis₂ _ _ (by omega)).trans (hdis₁ _ _ (by omega))⟩

/-- `Memory.FramedTriple` specification for `demoteSwapIfLtGenProg`
(`cost ≤ 12 * e.slabSize + 20`). -/
theorem demoteSwapIfLt_framedTriple {w totalBits V u₁ qPrev : ℕ} {e : RootPoolEnv}
    {counts : ℕ → ℕ} {vals : ℕ → ℕ → ℕ} {s : Memory.State}
    (hv : RootPoolEnvValid w totalBits V e) (hwf : Memory.WellFormed w s)
    (hfr : e.streamBase + packedWords totalBits 1 w ≤ s.frontier) (hptr : RootPoolPtrBounds e)
    (hrep : RootPoolRep V e counts vals s.mem) (hu : u₁ < e.numRoots)
    (hq_lt : qPrev < readDirField e s.mem (dirSlabCntIdx u₁)) :
    let sTop := readDirField e s.mem dirSUsedIdx - 1
    Memory.FramedTriple w s (demoteSwapIfLtGenProg (e, (u₁, qPrev))) (12 * e.slabSize + 20)
      (Set.Ico e.streamBase (e.streamBase + packedWords totalBits 1 w)) fun r t =>
      r = sTop ∧ t.frontier = s.frontier ∧ Memory.WellFormed w t ∧
      (sTop + 1) * e.slabSize ≤ e.poolCap ∧
      readDirField e t.mem dirSUsedIdx = sTop + 1 ∧
      readDirField e t.mem dirTUsedIdx = readDirField e s.mem dirTUsedIdx ∧
      (∀ u < e.numRoots,
        readDirField e t.mem (dirSlabCntIdx u) = readDirField e s.mem (dirSlabCntIdx u)) ∧
      (∀ off < e.slabSize,
        readPoolSlot e t.mem (sTop * e.slabSize + off) = vals u₁ (qPrev * e.slabSize + off)) ∧
      (∀ u < e.numRoots, ∀ j < readDirField e s.mem (dirSlabCntIdx u), ¬(u = u₁ ∧ j = qPrev) →
        let sb := readDirField e t.mem (dirRootSlabIdx e u j)
        sb < sTop ∧ readDirField e t.mem (dirSlabOwnerRootIdx e sb) = u ∧
        readDirField e t.mem (dirSlabOwnerOrdIdx e sb) = j ∧
        ∀ off < e.slabSize,
          readPoolSlot e t.mem (sb * e.slabSize + off) = vals u (j * e.slabSize + off)) ∧
      (∀ sb < sTop,
        let u := readDirField e t.mem (dirSlabOwnerRootIdx e sb)
        let j := readDirField e t.mem (dirSlabOwnerOrdIdx e sb)
        u < e.numRoots ∧ j < readDirField e s.mem (dirSlabCntIdx u) ∧
        ¬(u = u₁ ∧ j = qPrev) ∧ readDirField e t.mem (dirRootSlabIdx e u j) = sb) ∧
      PoolRawTailRep V e ((sTop + 1) * e.slabSize)
        (fun u o => u < e.numRoots ∧ o < counts u - readDirField e s.mem (dirSlabCntIdx u) *
          e.slabSize)
        (fun u o => vals u (readDirField e s.mem (dirSlabCntIdx u) * e.slabSize + o)) t.mem ∧
      (∀ off width,
        (off + width ≤ e.dirBitOff ∨
          (e.dirBitOff + poolDirBits e ≤ off ∧ off + width ≤ e.valPoolBitOff) ∨
          e.valPoolBitOff + poolValBits e ≤ off) →
        readBitsAt e.streamBase off width w t.mem = readBitsAt e.streamBase off width w s.mem) := by
  intro sTop
  obtain ⟨hsR_lt, hsrR, hsoR, hvR_sl⟩ := hrep.slab_fwd u₁ hu qPrev hq_lt
  have hsu_eq : sTop + 1 = readDirField e s.mem dirSUsedIdx :=
    Nat.sub_add_cancel (Nat.lt_of_le_of_lt (Nat.zero_le _) hsR_lt)
  have hsK : (sTop + 1) * e.slabSize ≤ e.poolCap :=
    hsu_eq.symm ▸ (Nat.le_add_right _ _).trans (hrep.st_eq.le.trans hrep.sum_le)
  have hraw0 := hrep.toPoolRawTailRep (extraSlack := 0) (Nat.add_zero _ ▸ hrep.sum_le)
  rw [Nat.add_zero, ← hsu_eq] at hraw0
  obtain ⟨hc_u, hqK_u, _, _⟩ := hrep.root_bounds u₁ hu
  have hbd := demote_dir_bounds hv.hslab hu qPrev (readDirField e s.mem (dirRootSlabIdx e u₁ qPrev))
    (by stride_omega) (by stride_omega)
  obtain ⟨hmrs, _, _, _, _⟩ := demote_dir_eq hv.hslab
  have hr1 := readDirField_framedTriple hv hfr (idx := dirSUsedIdx) (by wram_omega)
  have hr2 := readDirField_framedTriple hv hfr (idx := dirRootSlabIdx e u₁ qPrev)
    (by wram_omega [hbd.rs_lt_sor])
  set sRem := readDirField e s.mem (dirRootSlabIdx e u₁ qPrev)
  unfold demoteSwapIfLtGenProg
  by_cases hlt : sRem < readDirField e s.mem dirSUsedIdx - 1
  · obtain ⟨r, t, _, _, hlt_ft, _, hpost⟩ :=
      (demoteSwap_lt_framed hv hwf hfr hptr hrep hu hq_lt hsu_eq hsK rfl hlt hvR_sl hraw0
        hbd).exists_eq
    framed_walk [pure_bind, hmrs, ite_eq_left hlt]
    exact hpost
  · framed_walk [pure_bind, hmrs, ite_eq_right hlt]
    have hsRem_eq : sRem = sTop :=
      Nat.le_antisymm (Nat.lt_add_one_iff.mp (hsu_eq ▸ hsR_lt)) (Nat.not_lt.mp hlt)
    refine ⟨rfl, rfl, hwf, hsK, hsu_eq.symm, rfl, fun _ _ => rfl,
      fun off hoff => hsRem_eq ▸ hvR_sl off hoff, fun u hu' j hj hne =>
        let ⟨hsb_lt, hsr, hso, hps⟩ := hrep.slab_fwd u hu' j hj
        ⟨Nat.lt_of_le_of_ne (Nat.lt_add_one_iff.mp (hsu_eq ▸ hsb_lt)) fun he =>
          hne ⟨(he ▸ hsr).symm.trans (hsRem_eq ▸ hsrR), (he ▸ hso).symm.trans (hsRem_eq ▸ hsoR)⟩,
          hsr, hso, hps⟩,
      fun sb hsb =>
        let ⟨hu_b, hj_b, hrs_b⟩ := hrep.slab_bwd sb (hsu_eq ▸ Nat.lt_succ_of_lt hsb)
        ⟨hu_b, hj_b, fun ⟨hr, ho⟩ =>
          absurd (hrs_b.symm.trans (hr ▸ ho ▸ hsRem_eq)) (Nat.ne_of_lt hsb), hrs_b⟩,
      hraw0, fun _ _ _ => rfl⟩

/-! ## Section 3: Inline Non-Vacuity Witness -/

private def sampleDemoteEnv : RootPoolEnv :=
  { w := 64, streamBase := 0, dirBitOff := 0, valPoolBitOff := 140,
    numRoots := 1, tableCap1 := 4, poolCap := 4, slabSize := 2, ptrBits := 5, valBits := 4 }

private def sampleDemoteVals : ℕ → ℕ → ℕ
  | 0, 0 => 5
  | 0, 1 => 6
  | 0, 2 => 11
  | 0, 3 => 12
  | _, _ => 0

private def sampleDemoteMem (a : ℕ) : ℕ :=
  if a = 0 then 2 + (2 <<< 10) + (1 <<< 20) + (1 <<< 50)
  else if a = 2 then (5 <<< 12) + (6 <<< 16) + (11 <<< 20) + (12 <<< 24)
  else if a = 12 then 77
  else 0

private theorem sampleDemote_rep :
    RootPoolRep 16 sampleDemoteEnv (fun _ => 4) sampleDemoteVals sampleDemoteMem := by
  obtain ⟨hsu, htu, hq0⟩ :
      readDirField sampleDemoteEnv sampleDemoteMem dirSUsedIdx = 2 ∧
      readDirField sampleDemoteEnv sampleDemoteMem dirTUsedIdx = 0 ∧
      readDirField sampleDemoteEnv sampleDemoteMem (dirSlabCntIdx 0) = 2 :=
    ⟨by decide, by decide, by decide⟩
  refine RootPoolRep.of_rawTail (lowBound := 4) (by decide) (by decide) (fun u hu => ?_)
    (fun u hu j hj => ?_) (fun sb hsb => by
      rw [hsu] at hsb
      rcases sb with _ | _ | _ <;> first | exact ⟨by decide, by decide, by decide⟩ | omega)
    ⟨by decide,
      fun _ _ hao => absurd (hq0 ▸ Nat.lt_one_iff.mp hao.1 ▸ hao.2) (Nat.not_lt_zero _),
      fun _ _ hao => absurd (hq0 ▸ Nat.lt_one_iff.mp hao.1 ▸ hao.2) (Nat.not_lt_zero _),
      fun _ ht => absurd (htu ▸ ht) (Nat.not_lt_zero _)⟩
  · rw [Nat.lt_one_iff.mp hu, hq0]
    exact ⟨by decide, by decide, by decide, fun idx hidx => by
      rcases idx with _ | _ | _ | _ | _ <;> first | decide | omega⟩
  · rcases Nat.lt_one_iff.mp hu with rfl
    rw [hq0] at hj
    rcases j with _ | _ | _ <;> first
      | exact ⟨by decide, by decide, by decide, fun off hoff => by
          dsimp only [sampleDemoteEnv] at hoff
          rcases off with _ | _ | _ <;> first | decide | omega⟩
      | omega

private example :
    ∃ (e : RootPoolEnv) (s1 : Memory.State),
      DemoteSwapIfLtPre 64 (e, (0, 0)) s1 ∧
      Memory.WellFormed 64 s1 ∧
      let r := (Memory.spec 64).clientResult s1 (demoteSwapIfLtGenProg (e, (0, 0)))
      let s2 := (Memory.spec 64).clientState s1 (demoteSwapIfLtGenProg (e, (0, 0)))
      r = 1 ∧ s2.mem ≠ s1.mem ∧ s2.mem 12 = 77 ∧
      readDirField e s2.mem dirSUsedIdx = 2 ∧
      readDirField e s2.mem (dirRootSlabIdx e 0 1) = 0 ∧
      readDirField e s2.mem (dirSlabOwnerRootIdx e 0) = 0 ∧
      readDirField e s2.mem (dirSlabOwnerOrdIdx e 0) = 1 ∧
      readPoolSlot e s2.mem 0 = 11 ∧ readPoolSlot e s2.mem 1 = 12 ∧
      readPoolSlot e s2.mem 2 = 5 ∧ readPoolSlot e s2.mem 3 = 6 := by
  let s1 : Memory.State := { mem := sampleDemoteMem, frontier := 10 }
  have hwf1 : Memory.WellFormed 64 s1 := ⟨by decide, fun a => by
    dsimp only [s1, sampleDemoteMem]
    split_ifs <;> decide⟩
  have hv0 : RootPoolEnvValid 64 156 16 sampleDemoteEnv := by
    refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals decide
  have fSwap := demoteSwapIfLt_framedTriple hv0 hwf1 (by decide) ⟨by decide, by decide, by decide⟩
    sampleDemote_rep (u₁ := 0) (qPrev := 0) (by decide) (by decide)
  obtain ⟨hr2, hfr2, _, _, hsu2, _, _, htop2, hfwd2, _, _, _⟩ := fSwap.post
  obtain ⟨hlt1, hsr01, hso01, hp01⟩ := hfwd2 0 (by decide) 1 (by decide) fun ⟨_, h⟩ =>
    Nat.noConfusion h
  have hsu1 : readDirField sampleDemoteEnv s1.mem dirSUsedIdx = 2 := by decide
  have hrs01 : readDirField sampleDemoteEnv _ (dirRootSlabIdx sampleDemoteEnv 0 1) = 0 :=
    Nat.lt_one_iff.mp (hsu1 ▸ hlt1)
  rw [hrs01] at hsr01 hso01 hp01
  rw [hsu1] at htop2
  refine ⟨sampleDemoteEnv, s1, ⟨156, 16, (fun _ => 4), sampleDemoteVals, hv0, by decide,
      ⟨by decide, by decide, by decide⟩, sampleDemote_rep, by decide, by decide⟩, hwf1,
    hr2.trans (by rw [hsu1]),
    fun hm => absurd ((congrArg (fun m => readPoolSlot sampleDemoteEnv m 0)
      hm).symm.trans (hp01 0 (by decide))) (by decide),
    (Memory.FramedTriple.mem_eq_of_frontier_eq fSwap hfr2 12 (by decide)).trans rfl,
    hsu2.trans (by rw [hsu1]), hrs01, hsr01, hso01, hp01 0 (by decide), hp01 1 (by decide),
    htop2 0 (by decide), htop2 1 (by decide)⟩

end Cslib.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.RootPool

end
