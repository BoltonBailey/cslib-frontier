/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochTierProg
import CslibFrontier.Computability.WordRAM.Realization.FramedLoop
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.FallbackEnterProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBpOpsProg
import CslibFrontier.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.LargeEpochBufOpsProg
import CslibFrontier.Tactic.UpdateSimp

/-!
# Large-Epoch Fallback Entry and Zeroed Initialization (`LargeEpochInitProg`)

Intermediate Word-RAM realization layer ([BenderFarachColtonKuszmaulKuszmaul2024], Sections 4–6)
built on `LargeEpochTierProg`, `FallbackEnterProg`, `LargeEpochBpOpsProg`, and
`LargeEpochBufOpsProg`. Provides the `pBase`-addressed large-epoch fallback-mode transition
(`fastEnterFallbackProg`) and zeroed-region initialization (`fastInitZeroedProg`) with
`Memory.FramedTriple` specs, parameter-free `RealizesBounded .exact` certificates (`¬ReadsWidth`),
and an end-to-end non-vacuity witness chaining initialization into fallback entry.

## Main definitions

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastEnterFallbackProg`: in-place
  transition from any `CoreValid` `BlockPoolState` into `FallbackLayout.StateInv` via `pBase`
  (`S = fl.fbL.OwnsAddr`).
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastInitZeroedProg`: `O(1)`
  initializer for `BlockPool` and both `BufTrie` headers on a zeroed metadata region
  (`memoryCost ≤ 26`,
  `S = {fl.metaBase + 12} ∪ (fl.trieL.toBufRt 0).hdrSet ∪ (fl.trieL.toBufRt 1).hdrSet`).

## Main results

* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastEnterFallbackProg_framedTriple`,
  `realizesBounded_fastEnterFallback`: `Memory.FramedTriple` (`FallbackLayout.StateInv`) and
  `RealizesBounded .exact` certificates for `fastEnterFallbackProg`.
* `Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp.fastInitZeroedProg_framedTriple`,
  `realizesBounded_fastInitZeroed`: `Memory.FramedTriple` (`FastEpochInv` at `slack = 0`) and
  `RealizesBounded .exact` certificates for `fastInitZeroedProg`.

## Implementation notes

Supporting capacity-equality bridge `fastFbN_eq` aligns `fl.fbL.N` with `fl.N` in the
`FallbackLayout.StateInv` postcondition of `fastEnterFallbackProg_framedTriple`.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*,
  Sections 4–6][BenderFarachColtonKuszmaulKuszmaul2024]
-/

public section

namespace Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

open Cslib.WordRAM Cslib.WordRAM.Realization
open Cslib.DataStructure Cslib.DataStructure.Memory
open Cslib.DataStructure.Dictionary
open Cslib.DataStructure.Dictionary.FeistelQuotient
open Cslib.DataStructure.Dictionary.SuccinctBucket
open Cslib.DataStructure.Dictionary.SuccinctWhp
open Cslib.DataStructure.Dictionary.WordRAM.BitPackedArray
open Cslib.DataStructure.Dictionary.WordRAM.SuccinctWhp
open Cslib.DataStructure.HashFamily Cslib.DataStructure.HashFamily.WordRAM

/-! ## Section 1: In-Place Fallback Transition (`fastEnterFallbackProg`) -/

/-- Transition in-place from any `CoreValid` `BlockPoolState` into `FallbackLayout`
(`metaBase + 1 := 1`, `tailLen ≤ 6 * M * K`) via `pBase` (`S = fl.fbL.OwnsAddr`,
`¬ReadsWidth`). -/
@[irreducible] def fastEnterFallbackProg (pBase : ℕ) : Memory.Prog Unit := do
  let sys ← loadBlockPoolSysCtxProg pBase
  let mb ← Memory.read (pBase + 1)
  enterFallbackSysProg (sys, mb + 1)

/-- Aligns `fl.fbL.N` (`fl.io.pgL.nCap`) with `fl.N` under `FastEpochLayout.Valid`. -/
theorem fastFbN_eq {fl : FastEpochLayout} {w fr : ℕ} (hv : fl.Valid w fr) :
    fl.fbL.N = fl.N :=
  hv.nCap_eq

private theorem bktSeedRep_cast {c U N₁ N₂ : ℕ} (h : N₁ = N₂)
    {hb w : ℕ} {θ : BktSeed c U N₂} {mem : ℕ → ℕ}
    (hs : BitPackedDoubleTabulation.SeedRep hb w (w0Whp U) (cTabWhp c) (dTabWhp c)
      (bCharWhp N₂) (bWhp N₂) θ mem) :
    BitPackedDoubleTabulation.SeedRep hb w (w0Whp U) (cTabWhp c) (dTabWhp c)
      (bCharWhp N₁) (bWhp N₁) (h ▸ θ) mem := by
  subst h
  exact hs

private theorem poolRefines_cast {c U V N₁ N₂ : ℕ} (h : N₁ = N₂)
    {θ : BktSeed c U N₂} {nSide : ℕ} {owner : ℕ → ℕ}
    {pairs : ℕ → ℕ × ℕ} {s_abs : Fin U → Option (Fin V)}
    (hr : PoolItemsRefines U V (bWhp N₂) (bktHash c U N₂ θ) nSide owner pairs s_abs) :
    PoolItemsRefines U V (bWhp N₁) (bktHash c U N₁ (h ▸ θ)) nSide owner pairs s_abs := by
  subst h
  exact hr

/-- `Memory.FramedTriple` spec for `fastEnterFallbackProg` (frame `fl.fbL.OwnsAddr`), preserving
`FastLayoutReady` and establishing `fl.fbL.StateInv`. -/
theorem fastEnterFallbackProg_framedTriple {fl : FastEpochLayout} {w slack : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {s_abs : Fin fl.U → Option (Fin fl.V)}
    {bp : BlockPoolState} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hN : s₀.mem fl.metaBase = fl.N)
    (hseed : FastBktSeedRep fl θ_bkt s₀.mem)
    (hcv : bp.CoreValid) (hrep : BlockPoolRep fl.mp bp s₀.mem)
    (hio : fl.io.StateInvWithSlack s₀.mem bp.nSide slack)
    (href : PoolItemsRefines fl.U fl.V (bWhp fl.N) (bktHash fl.c fl.U fl.N θ_bkt)
      bp.nSide (fun p => (bp.ownerOf p).1) (slotIoPairAt fl.io s₀.mem) s_abs) :
    Memory.FramedTriple w s₀ (fastEnterFallbackProg fl.pBase)
      ((if bp.topSwapAct = 1 then 81 * bp.topSwapCur + 6 else 1) +
        (81 * fl.mp.K + 39) * bp.bFull + 22 * bp.nSide + 31)
      fl.fbL.OwnsAddr fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        (extractFallback fl.mp t.mem).nSide = bp.nSide ∧
        fl.fbL.StateInv slack (fastFbN_eq hr.1 ▸ θ_bkt) t.mem s_abs ∧
        (fl.io.usePaged ≠ 0 →
          extractPageUnperm fl.io.pgL t.mem = extractPageUnperm fl.io.pgL s₀.mem ∧
          ∀ idx < (extractPagePair fl.io.pgL s₀.mem).virtLen fl.io.partner.side,
            slotIoPairAt fl.io.partner t.mem idx = slotIoPairAt fl.io.partner s₀.mem idx) := by
  have hv := hr.1
  have hp1_lt : fl.pBase + 1 < s₀.frontier :=
    lt_of_lt_of_le (by omega) (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
  have hp1_eq : s₀.mem (fl.pBase + 1) = fl.metaBase := hr.2.1 1 (by decide)
  have hm_fr : fl.metaBase + 1 < s₀.frontier :=
    lt_of_lt_of_le (by omega) (meta_add_le_frontier hv (by omega : 2 ≤ 36)).1
  have hdisj_hdr := Set.disjoint_left.mp hv.fb_valid.disjoint_hdr_sys
  dsimp only [FallbackLayout.hdrReg, FastEpochLayout.fbL, FastEpochLayout.sysL] at hdisj_hdr
  have hef := enterFallbackSysProg_framedTriple (modeAddr := fl.metaBase + 1) hwf hv.sys_valid
    hv.sys_inFrontier hm_fr (hdisj_hdr ⟨by omega, by omega⟩) hcv hrep hio href
  obtain ⟨_, _, _, _, _, _, _, _, _, hbkt_fr, _⟩ := hv.hash_bounds
  have hfb_owns : ∀ a ∈ fl.fbL.OwnsAddr, fl.OwnsFastAddr a := fun a ha => by
    dsimp only [FallbackLayout.OwnsAddr, FastEpochLayout.fbL] at ha
    rcases ha with ha | hs
    · rw [Set.mem_singleton_iff.mp ha]
      exact Or.inl ⟨by omega, by omega⟩
    · exact hv.sys_owns hs
  unfold fastEnterFallbackProg
  refine fast_load_call_ready hr (loadBlockPoolSysCtxProg_framedTriple hr)
    (fun sys => do
      let mb ← Memory.read (fl.pBase + 1)
      enterFallbackSysProg (sys, mb + 1))
    (c₂ := (if bp.topSwapAct = 1 then 81 * bp.topSwapCur + 6 else 1) +
      (81 * fl.mp.K + 39) * bp.bFull + 22 * bp.nSide + 5) ?_ hfb_owns ?_
  · refine Memory.FramedTriple.read_bind hp1_lt ?_
    rw [hp1_eq]
    exact Memory.FramedTriple.weaken hef Set.Subset.rfl
      fun _ t ⟨hwf', hfr', hmode, hns, hval, hio', href', hpg⟩ hm =>
      ⟨hwf', hfr', hns,
        { hdr_N := (fastFbN_eq hv).symm ▸ (hm.2 fl.metaBase (by omega) fun h => h.elim
            (fun he => absurd (Set.mem_singleton_iff.mp he) (by omega))
            (hdisj_hdr ⟨le_rfl, by omega⟩)).trans hN
          mode_eq := hmode
          seed_bkt := bktSeedRep_cast (fastFbN_eq hr.1)
            (hseed.congr_on hv.sys_valid.mp_valid.w_pos fun a h1 h2 =>
              hm.2 a (by omega) (hv.fb_valid.not_owns_seeds ⟨h1, fastFbN_eq hv ▸ h2⟩))
          fb_valid := hval
          nSide_le := hns.trans_le hio.len_le_nCap
          io_inv := hns.symm ▸ hio'
          refines := poolRefines_cast (fastFbN_eq hr.1) (hns.symm ▸ href') }, hpg⟩
  · omega

/-- Parameter-free `RealizesBounded .exact` certificate for `fastEnterFallbackProg`
(`¬ReadsWidth`). -/
theorem realizesBounded_fastEnterFallback :
    RealizesBounded .exact fastEnterFallbackProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := Unit)) FastProgPre (fun _ _ => 0) := by
  unfold fastEnterFallbackProg
  realize [realizesBounded_loadBlockPoolSysCtx, realizesBounded_enterFallbackSys]
  all_goals
    obtain ⟨fl, rfl, hr⟩ := h
    have hv := hr.1
    obtain ⟨hl_res, hl_st⟩ := client_of_load_framedTriple (loadBlockPoolSysCtxProg_framedTriple hr)
    simp only [StateTransitionSpec.clientResult, hl_st, hl_res] at *
    have hp_fr := (FastProgPre.pBase_bound ⟨fl, rfl, hr⟩).2
    have hm2 := meta_add_le_frontier hv (by omega : 2 ≤ 36)
    try rw [hr.2.1 1 (by decide)] at *
    try simp only [FastEpochLayout.paramWord] at *
    first
    | exact ⟨fl, rfl, hr⟩
    | exact hmem.fits_of_lt_frontier (by omega)
    | exact hv.sys_valid
    | exact hv.sys_inFrontier
    | exact hm2.1

/-! ## Section 2: Zeroed-Region Fast-Epoch Initializer (`fastInitZeroedProg`) -/

/-- Initialize empty `BlockPool` (`metaBase + 12 := 1`) and both `BufTrie` headers (`role ∈ {0, 1}`,
`hdrNA := 1`, `hdrIA := 0`) on a zeroed metadata region via `pBase` (`memoryCost ≤ 26`,
`S = {fl.metaBase + 12} ∪ (fl.trieL.toBufRt 0).hdrSet ∪ (fl.trieL.toBufRt 1).hdrSet`,
`¬ReadsWidth`). -/
@[irreducible] def fastInitZeroedProg (pBase : ℕ) : Memory.Prog Unit := do
  fastBpInitProg pBase
  fastBufInitEmptyProg (pBase, 0)
  fastBufInitEmptyProg (pBase, 1)

/-- `Memory.FramedTriple` for `fastInitZeroedProg` (`memoryCost ≤ 26`,
`S = {fl.metaBase + 12} ∪ (fl.trieL.toBufRt 0).hdrSet ∪ (fl.trieL.toBufRt 1).hdrSet`),
preserving `FastLayoutReady` and establishing `FastEpochInv ... 0 ... (fun _ => none)`. -/
theorem fastInitZeroedProg_framedTriple {fl : FastEpochLayout} {w : ℕ}
    {θ_bkt : BktSeed fl.c fl.U fl.N} {θ_fp : FpSeed fl.c fl.U fl.N} {s₀ : Memory.State}
    (hwf : Memory.WellFormed w s₀) (hr : FastLayoutReady w fl s₀)
    (hN : s₀.mem fl.metaBase = fl.N)
    (hsb : FastBktSeedRep fl θ_bkt s₀.mem) (hsf : FastFpSeedRep fl θ_fp s₀.mem)
    (hzero_hdr : ∀ j, 1 ≤ j → j < 18 → s₀.mem (fl.metaBase + j) = 0)
    (hzero_tab : ∀ addr, fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ addr →
      addr < fl.metaBase + offPageDir fl.c fl.w fl.N → s₀.mem addr = 0)
    (hio : fl.io.StateInvWithSlack s₀.mem 0 0) :
    Memory.FramedTriple w s₀ (fastInitZeroedProg fl.pBase) 26
      ({fl.metaBase + 12} ∪ (fl.trieL.toBufRt 0).hdrSet ∪ (fl.trieL.toBufRt 1).hdrSet) fun _ t =>
        Memory.WellFormed w t ∧ t.frontier = s₀.frontier ∧ FastLayoutReady w fl t ∧
        FastEpochInv fl (BlockPoolState.empty fl.mp.M fl.mp.K fl.mp.maxSlabs) 0 θ_bkt θ_fp
          t.mem (fun _ => none) := by
  unfold fastInitZeroedProg
  refine (fastBpInitProg_framedTriple hwf hr).call (c₂ := 24)
    (fun _ h => Or.inl (Or.inl h)) fun _ _ ⟨hwf₁, hfr₁, hr₁, hs₁⟩ _ => ?_
  refine (fastBufInitEmptyProg_writes_framedTriple hwf₁ hr₁ (by decide : 0 < 2)).call (c₂ := 12)
    (fun _ h => Or.inl (Or.inr h)) fun _ _ ⟨hwf₂, hfr₂, hr₂, hs₂⟩ _ => ?_
  refine (fastBufInitEmptyProg_writes_framedTriple hwf₂ hr₂ (by decide : 1 < 2)).weaken
    Set.subset_union_right fun _ t ⟨hwf₃, hfr₃, hr₃, ht⟩ _ =>
      ⟨hwf₃, hfr₃.trans (hfr₂.trans hfr₁), hr₃, ?_⟩
  obtain ⟨hv, hpt, _⟩ := hr₃
  rw [hs₂, hs₁] at ht
  change t.mem = Function.update (Function.update (Function.update (Function.update
    (Function.update s₀.mem (fl.metaBase + 12) 1) (fl.metaBase + 32) 1) (fl.metaBase + 33) 0)
    (fl.metaBase + 34) 1) (fl.metaBase + 35) 0 at ht
  have hm_ne {a : ℕ} (h12 : a ≠ fl.metaBase + 12)
      (h32 : a < fl.metaBase + 32 ∨ fl.metaBase + 36 ≤ a) : t.mem a = s₀.mem a := by
    rw [ht]
    update_simp
  have hio_ne (a : ℕ) (ha : a ∈ fl.io.ownedSet) : t.mem a = s₀.mem a :=
    hm_ne (fun h => hv.disj_fast_io a (.inl ⟨by omega, by omega⟩) ha)
      (Classical.byContradiction fun h => hv.disj_fast_io a (.inr ⟨by omega, by wram_omega⟩) ha)
  have h36 : 36 ≤ offBktMeta fl.c fl.w fl.N := by wram_omega
  have hw_fl : 0 < fl.w := hv.w_eq ▸ hv.io_valid.hw
  have hm_ge (a : ℕ) (h1 : fl.metaBase + offBktMeta fl.c fl.w fl.N ≤ a)
      (h2 : a < fl.metaBase + offPageDir fl.c fl.w fl.N) : t.mem a = 0 :=
    (hm_ne (by omega) (by omega)).trans (hzero_tab a h1 h2)
  refine FastEpochInv.of_zero hv hpt
    (hsb.congr_on hw_fl fun _ _ _ => hm_ne (by wram_omega) (.inr (by wram_omega)))
    (hsf.congr_on hw_fl fun _ _ _ => hm_ne (by wram_omega) (.inr (by wram_omega)))
    ((hm_ne (by omega) (by omega)).trans hN)
    (fun j hj1 hj10 => (hm_ne (by omega) (by omega)).trans (hzero_hdr j hj1 (by omega)))
    (by
      change t.mem (fl.metaBase + 12) = 1
      rw [ht]
      update_simp)
    (fun a ha hne => (hv.mp_footprint_bounds ha).elim
      (fun _ => (hm_ne hne (by omega)).trans
        ((show a = fl.metaBase + (a - fl.metaBase) by omega) ▸ hzero_hdr _ (by omega) (by omega)))
      (fun ⟨hbm, _⟩ => hm_ge a hbm (by wram_omega)))
    ?_ ?_ ?_ ?_ hm_ge (fl.io.congr_of_outside (hv.io_valid.hwEq ▸ hv.io_valid.hw) hio hio_ne).1
  all_goals
    rw [ht]
    update_simp

/-- Parameter-free `RealizesBounded .exact` certificate for `fastInitZeroedProg`
(`¬ReadsWidth`). -/
theorem realizesBounded_fastInitZeroed :
    RealizesBounded .exact fastInitZeroedProg (WordEncoding.encode (α := ℕ))
      (WordEncoding.encode (α := Unit)) FastProgPre (fun _ _ => 0) := by
  unfold fastInitZeroedProg
  realize [realizesBounded_fastBpInit, realizesBounded_fastBufInitEmpty]
  all_goals
    obtain ⟨fl, rfl, hr⟩ := h
    obtain ⟨_, _, _, hs₁_st, _, _, hwf₁, _, hr₁, _⟩ :=
      Memory.FramedTriple.exists_eq (fastBpInitProg_framedTriple hmem hr)
    obtain ⟨_, _, _, hs₂_st, _, _, _, _, hr₂, _⟩ :=
      Memory.FramedTriple.exists_eq (fastBufInitEmptyProg_writes_framedTriple
        (hs₁_st ▸ hwf₁) (hs₁_st ▸ hr₁) (by decide : 0 < 2))
    first
    | exact hr.1.fits_of_lt_2048 (by decide)
    | exact ⟨fl, rfl, hr⟩
    | exact ⟨fl, rfl, hs₁_st ▸ hr₁⟩
    | exact ⟨fl, rfl, hs₂_st ▸ hr₂⟩

/-! ## Section 3: Unconditional Non-Vacuity Init → Fallback Witness -/

private example :
    ∃ (w : ℕ) (fl : FastEpochLayout) (θ_bkt : BktSeed fl.fbL.c fl.fbL.U fl.fbL.N)
      (s₀ : Memory.State),
      Memory.FramedTriple w s₀ (fastInitZeroedProg fl.pBase) 26
        ({fl.metaBase + 12} ∪ (fl.trieL.toBufRt 0).hdrSet ∪ (fl.trieL.toBufRt 1).hdrSet)
        fun _ s₁ =>
          Memory.WellFormed w s₁ ∧ FastLayoutReady w fl s₁ ∧
          Memory.FramedTriple w s₁ (fastEnterFallbackProg fl.pBase) 32 fl.fbL.OwnsAddr fun _ t =>
            Memory.WellFormed w t ∧ t.frontier = s₁.frontier ∧ FastLayoutReady w fl t ∧
            fl.fbL.StateInv 0 θ_bkt t.mem (fun _ => none) := by
  obtain ⟨w, fl, s₀, _, hmb, hup, hwf₀, hr₀, hm64, _⟩ :=
    FastEpochLayout.exists_ready_wellFormed_witness
  obtain ⟨hv₀, hpt₀, hbkt₀, hfp₀⟩ := hr₀
  let s₁ : Memory.State := ⟨Function.update s₀.mem fl.metaBase fl.N, s₀.frontier⟩
  have hne {a : ℕ} (h : a ≠ fl.metaBase) : s₁.mem a = s₀.mem a := Function.update_of_ne h _ _
  have hz {a : ℕ} (h : fl.metaBase < a) : s₁.mem a = 0 := (hne (by omega)).trans (hm64 a (by omega))
  have hwf₁ : Memory.WellFormed w s₁ := ⟨hwf₀.frontier_fits, fun a => by
    by_cases he : a = fl.metaBase
    · subst a
      exact (Function.update_self fl.metaBase fl.N s₀.mem).trans_lt (hv₀.N_le_U.trans_lt hv₀.fits_U)
    · exact (hne he).trans_lt (hwf₀.mem_fits a)⟩
  have hr₁ : FastLayoutReady w fl s₁ := ⟨hv₀,
    fun k hk => (hne (by omega)).trans (hpt₀ k hk),
    (hne (by wram_omega)).trans_lt hbkt₀, (hne (by wram_omega)).trans_lt hfp₀⟩
  let θ_bkt : BktSeed fl.c fl.U fl.N := BitPackedDoubleTabulation.extractSeed fl.bktHashBase
    fl.w (w0Whp fl.U) (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (bWhp fl.N) s₁.mem
  let θ_fp : FpSeed fl.c fl.U fl.N := BitPackedDoubleTabulation.extractSeed fl.fpHashBase
    fl.w (w0Whp fl.U) (cTabWhp fl.c) (dTabWhp fl.c) (bCharWhp fl.N) (fpBitsWhp fl.N) s₁.mem
  have hiz := fastInitZeroedProg_framedTriple (θ_bkt := θ_bkt) (θ_fp := θ_fp) hwf₁ hr₁
    (Function.update_self _ _ _)
    (BitPackedDoubleTabulation.seedRep_extractSeed
      ((hz (by wram_omega)).trans_lt (Nat.two_pow_pos _)))
    (BitPackedDoubleTabulation.seedRep_extractSeed
      ((hz (by wram_omega)).trans_lt (Nat.two_pow_pos _)))
    (fun _ _ _ => hz (by omega)) (fun _ _ _ => hz (by wram_omega))
    (by simpa only [SlotIoLayout.StateInvWithSlack, hup, ↓reduceIte] using Nat.zero_le _)
  refine ⟨w, fl, fastFbN_eq hv₀ ▸ θ_bkt, s₁, Memory.FramedTriple.mono hiz
    le_rfl fun _ s₂ ⟨hwf₂, _, hr₂, hinv₂⟩ =>
    ⟨hwf₂, hr₂, Memory.FramedTriple.mono
      (fastEnterFallbackProg_framedTriple hwf₂ hr₂ hinv₂.hdr_N hinv₂.seed_bkt
        hinv₂.bp_inv.2.1.core hinv₂.bp_inv.1 hinv₂.bp_inv.2.2 hinv₂.refines)
      (by simp only [BlockPoolState.empty, BlockPoolState.bFull, Nat.zero_div, mul_zero,
            Nat.zero_ne_one, ↓reduceIte]
          omega)
      fun _ t ⟨hwf₃, hfr₃, hr₃, _, hfb₃, _⟩ => ⟨hwf₃, hfr₃, hr₃, hfb₃⟩⟩⟩

end Cslib.DataStructure.Dictionary.WordRAM.ResizableSuccinctWhp

end
