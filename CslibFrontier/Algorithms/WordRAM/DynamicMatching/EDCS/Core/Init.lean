/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Invariants

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.UpdateSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Memory Span Allocation and Fresh Initialization for Dynamic EDCS

This module defines the `O(1)` Word-RAM memory-span allocator (`allocSpanCode`) and header
initializer (`initSetupCode`) for the deterministic lazy-scan EDCS dynamic matching structure, and
proves that `initSetupCode` establishes `Rep P w base (initState P) y` with zero potential in
`≤ 260` `Basis.standard` instructions on a zero-initialized `[base, base + P.space)` block.

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.allocSpanCode`: `17`-step Word-RAM routine
  advancing `rFrontier` by `P.space` and latching `rBase`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.initSetupCode`: `≤ 260`-step Word-RAM routine
  populating the `58`-word header (parameters `0..7` and array base pointers `21..57`).

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_allocSpanCode`: execution certificate for
  `allocSpanCode`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_initSetupCode`: full initialization
  certificate establishing `Rep P w base (initState P) y`, `memPot P base y.mem ≤ 0`, and
  `Modifies (Block.mk base P.space).footprint x.mem y.mem`.

## Implementation notes

The pointer-table initialization loop (`initPtrRunCode`) uses a private `PtrRunInv` structure
instead of a flat conjunction, and the zero-memory quiescence certificate is factored into private
`zero_mem_quiescent` separately from the Word-RAM header-setup trace (`exec_initSetup_raw`).
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM
open Cslib.DataStructure

local macro "edcs_addr" : tactic =>
  `(tactic| (
    dsimp only [sNL, sNR, sMaxE, sBeta, sBetaScan, sGamma, sPhasesK, sEpochR,
      sBump, sFreeTop, sNumG, sNumH, sActLCnt, sActRCnt, sOvLLen, sOvRLen,
      sScLLen, sScRLen, sMatchCard, sEpochRem, sEpochTau,
      pUEnd, pVEnd, pAlive, pInH, pPrevL, pNextL, pPrevR, pNextR,
      pPosHL, pPosHR, pInM, pPosM, pMatchEdges, pFreeStack,
      pHeadL, pDegHL, pScanDegL, pActL, pActLPos, pMatchL, pOvStackL, pInOvL, pScStackL, pInScL,
      pHeadR, pDegHR, pScanDegR, pActR, pActRPos, pMatchR, pOvStackR, pInOvR, pScStackR, pInScR,
      pAdjHL, pAdjHR, pHK,
      aUEnd, aVEnd, aAlive, aInH, aPrevL, aNextL, aPrevR, aNextR,
      aPosHL, aPosHR, aInM, aPosM, aMatchEdges, aFreeStack,
      aHeadL, aDegHL, aScanDegL, aActL, aActLPos, aMatchL, aOvStackL, aInOvL, aScStackL, aInScL,
      aHeadR, aDegHR, aScanDegR, aActR, aActRPos, aMatchR, aOvStackR, aInOvR, aScStackR, aInScR,
      aAdjHL, aAdjHR, aHK, aRightBase, aLeftBase, Params.space, Params.wordBound]
    omega))

/-! ## Allocation Span and Initialization Routines -/

/-- `O(1)` Word-RAM routine latching `rBase ← rFrontier` and advancing `rFrontier` by `P.space`. -/
def allocSpanCode : Code .standard 48 := ram[
  rBase ← rFrontier;
  rVal ← #80; rFrontier ← rFrontier + rVal;
  rVal ← #14; rVal ← rVal * rP2; rFrontier ← rFrontier + rVal;
  rVal ← #17; rVal ← rVal * rP0; rFrontier ← rFrontier + rVal;
  rVal ← #15; rVal ← rVal * rP1; rFrontier ← rFrontier + rVal;
  rVal ← rP0 * rP4; rVal ← rVal + rVal; rFrontier ← rFrontier + rVal;
  rVal ← rP1 * rP4; rFrontier ← rFrontier + rVal ]

private structure ParamRegs (P : Params) (x : Data 48) : Prop where
  p0 : x.regs rP0 = P.nL
  p1 : x.regs rP1 = P.nR
  p2 : x.regs rP2 = P.maxEdges
  p3 : x.regs rP3 = P.beta
  p4 : x.regs rP4 = P.betaScan
  p5 : x.regs rP5 = P.gamma
  p6 : x.regs rP6 = P.phasesK
  p7 : x.regs rP7 = P.epochR

private theorem initParamMap_regs {P : Params} {x : Data 48}
    (hpar : ∀ j : Fin 8, x.regs (initParamMap j) = encodeParams P j) :
    ParamRegs P x :=
  ⟨by simpa [initParamMap, encodeParams] using hpar ⟨0, by decide⟩,
   by simpa [initParamMap, encodeParams] using hpar ⟨1, by decide⟩,
   by simpa [initParamMap, encodeParams] using hpar ⟨2, by decide⟩,
   by simpa [initParamMap, encodeParams] using hpar ⟨3, by decide⟩,
   by simpa [initParamMap, encodeParams] using hpar ⟨4, by decide⟩,
   by simpa [initParamMap, encodeParams] using hpar ⟨5, by decide⟩,
   by simpa [initParamMap, encodeParams] using hpar ⟨6, by decide⟩,
   by simpa [initParamMap, encodeParams] using hpar ⟨7, by decide⟩⟩

/-- Execution certificate for `allocSpanCode` (`17` `Basis.standard` steps). -/
theorem exec_allocSpanCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hfr : x.regs rFrontier = base)
    (hpar : ∀ j : Fin 8, x.regs (initParamMap j) = encodeParams P j) :
    ∃ x₁, ExecWithin w allocSpanCode x x₁ 17 ∧ x₁.mem = x.mem ∧
      x₁.regs rBase = base ∧ x₁.regs rFrontier = base + P.space ∧
      (∀ j : Fin 8, x₁.regs (initParamMap j) = encodeParams P j) := by
  have hp := initParamMap_regs hpar
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by
    unfold Params.wordBound
    omega)
  have hsp : P.space = 80 + 14 * P.maxEdges + 17 * P.nL + 15 * P.nR +
      (P.nL * P.betaScan + P.nL * P.betaScan) + P.nR * P.betaScan := by
    unfold Params.space
    ring
  have hfit_80 : Fits w 80 := by fits
  have hfit_14 : Fits w 14 := by fits
  have hfit_17 : Fits w 17 := by fits
  have hfit_15 : Fits w 15 := by fits
  have hfit_b80 : Fits w (base + 80) := by fits
  have hfit_14m : Fits w (14 * P.maxEdges) := by fits
  have hfit_s1 : Fits w (base + 80 + 14 * P.maxEdges) := by fits
  have hfit_17l : Fits w (17 * P.nL) := by fits
  have hfit_s2 : Fits w (base + 80 + 14 * P.maxEdges + 17 * P.nL) := by fits
  have hfit_15r : Fits w (15 * P.nR) := by fits
  have hfit_s3 : Fits w (base + 80 + 14 * P.maxEdges + 17 * P.nL + 15 * P.nR) := by fits
  have hfit_lb : Fits w (P.nL * P.betaScan) := by fits
  have hfit_2lb : Fits w (P.nL * P.betaScan + P.nL * P.betaScan) := by fits
  have hfit_s4 : Fits w (base + 80 + 14 * P.maxEdges + 17 * P.nL + 15 * P.nR +
      (P.nL * P.betaScan + P.nL * P.betaScan)) := by fits
  have hfit_rb : Fits w (P.nR * P.betaScan) := by fits
  have hfit_s5 : Fits w (base + 80 + 14 * P.maxEdges + 17 * P.nL + 15 * P.nR +
      (P.nL * P.betaScan + P.nL * P.betaScan) + P.nR * P.betaScan) := by fits
  refine WP.exists_execWithin ?_
  wram_exec [allocSpanCode, hfr, hp.p0, hp.p1, hp.p2, hp.p4, hfit_80, hfit_14, hfit_17, hfit_15,
    hfit_b80, hfit_14m, hfit_s1, hfit_17l, hfit_s2, hfit_15r, hfit_s3, hfit_lb, hfit_2lb,
    hfit_s4, hfit_rb, hfit_s5]
  refine ⟨rfl, by wram_simp, by
    wram_simp
    omega, ?_⟩
  intro j
  have h1 : initParamMap j ≠ rBase := by fin_cases j <;> decide
  have h2 : initParamMap j ≠ rFrontier := by fin_cases j <;> decide
  have h3 : initParamMap j ≠ rVal := by fin_cases j <;> decide
  update_simp
  exact hpar j

private def initHdrParamsCode : Code .standard 48 :=
  .seq (storeHdr sNL rP0) (.seq (storeHdr sNR rP1) (.seq (storeHdr sMaxE rP2)
  (.seq (storeHdr sBeta rP3) (.seq (storeHdr sBetaScan rP4) (.seq (storeHdr sGamma rP5)
  (.seq (storeHdr sPhasesK rP6) (storeHdr sEpochR rP7)))))))

private def initPtrRunBody (strideReg : Fin 48) : Code .standard 48 := ram[
  rPtr ← rBase + rIdx; *rPtr ← rVal; rVal ← rVal + strideReg; rIdx ← rIdx + rOne ]

private def initPtrRunCode (startSlot count : ℕ) (strideReg : Fin 48) : Code .standard 48 :=
  .seq (ram[ rIdx ← #startSlot; rLim ← #(startSlot + count) ])
    (.loop (.lt rIdx rLim) (initPtrRunBody strideReg))

private def initAdjHKPtrsCode : Code .standard 48 :=
  .seq (storeHdr pAdjHL rVal)
  (.seq (ram[ rVal2 ← rP0 * rP4; rVal ← rVal + rVal2 ])
  (.seq (storeHdr pAdjHR rVal)
  (.seq (ram[ rVal2 ← rP1 * rP4; rVal ← rVal + rVal2 ])
  (storeHdr pHK rVal))))

/-- Word-RAM initialization routine populating the 58-word EDCS header (`≤ 260` steps) on a
zero-initialized memory block `[base, base + P.space)`. -/
def initSetupCode : Code .standard 48 :=
  .seq (ram[ rZero ← #0; rOne ← #1 ])
  (.seq initHdrParamsCode
  (.seq (ram[ rVal ← #64; rVal ← rBase + rVal ])
  (.seq (initPtrRunCode 21 14 rP2)
  (.seq (initPtrRunCode 35 10 rP0)
  (.seq (initPtrRunCode 45 10 rP1) initAdjHKPtrsCode)))))

/-! ## Header Pointer-Run Loop Certificate -/

private structure PtrRunInv (base startSlot count startVal stride : ℕ) (strideReg : Fin 48)
    (x : Data 48) (rem : ℕ) (z : Data 48) : Prop where
  rem_le : rem ≤ count
  base_eq : z.regs rBase = base
  one_eq : z.regs rOne = 1
  lim_eq : z.regs rLim = startSlot + count
  idx_eq : z.regs rIdx = startSlot + (count - rem)
  val_eq : z.regs rVal = startVal + (count - rem) * stride
  stride_eq : z.regs strideReg = stride
  regs_keep : ∀ i : Fin 48, i ≠ rIdx → i ≠ rLim → i ≠ rPtr → i ≠ rVal → z.regs i = x.regs i
  mem_written : ∀ k < count - rem, z.mem (base + (startSlot + k)) = startVal + k * stride
  mem_frame : ∀ a, ¬(base + startSlot ≤ a ∧ a < base + (startSlot + (count - rem))) →
    z.mem a = x.mem a

private theorem exec_initPtrRunCode {w base startSlot count startVal stride : ℕ}
    {strideReg : Fin 48}
    (hs_ne : strideReg ∉ [rIdx, rLim, rPtr, rVal])
    {x : Data 48}
    (hb : x.regs rBase = base) (h1 : x.regs rOne = 1)
    (hval : x.regs rVal = startVal) (hstr : x.regs strideReg = stride)
    (hfit_slot : Fits w (base + (startSlot + count)))
    (hfit_val : Fits w (startVal + count * stride)) :
    ∃ y, ExecWithin w (initPtrRunCode startSlot count strideReg) x y (6 * count + 4) ∧
      PtrRunInv base startSlot count startVal stride strideReg x 0 y := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs_ne
  obtain ⟨hs_idx, hs_lim, hs_ptr, hs_val⟩ := hs_ne
  have hfit_s : Fits w startSlot := by fits
  have hfit_sc : Fits w (startSlot + count) := by fits
  let x₀ := (x.set rIdx startSlot).set rLim (startSlot + count)
  have hpre : ExecWithin w (ram[ rIdx ← #startSlot; rLim ← #(startSlot + count) ] :
      Code .standard 48) x x₀ 2 := by
    refine WP.execWithin ?_
    wram_exec [hfit_s, hfit_sc]
    rfl
  -- Prove the loop invariant by induction on remaining iterations `rem`.
  have hloop : ∀ rem z, PtrRunInv base startSlot count startVal stride strideReg x rem z →
      ∃ y, ExecWithin w (.loop (.lt rIdx rLim) (initPtrRunBody strideReg)) z y (6 * rem + 2) ∧
        PtrRunInv base startSlot count startVal stride strideReg x 0 y := by
    intro rem
    induction rem with
    | zero =>
      intro z hz
      have hnc : ¬(Cond.lt rIdx rLim).Holds z := by
        rw [Cond.holds_lt, hz.idx_eq, hz.lim_eq]
        omega
      exact ⟨z, ExecWithin.loop_exit hnc, hz⟩
    | succ rem ih =>
      intro z hz
      have hc : (Cond.lt rIdx rLim).Holds z := by
        rw [Cond.holds_lt, hz.idx_eq, hz.lim_eq]
        have := hz.rem_le
        omega
      set j := count - (rem + 1) with hj_def
      have hrem_le := hz.rem_le
      have hj_lt : j < count := by omega
      have hfit_a : Fits w (base + (startSlot + j)) := by fits
      have hfit_v : Fits w (startVal + j * stride + stride) := by
        have : (j + 1) * stride ≤ count * stride := Nat.mul_le_mul_right stride (by omega)
        have hr : (j + 1) * stride = j * stride + stride := by ring
        fits
      have hfit_i : Fits w (startSlot + j + 1) := by fits
      let z₁ := (((z.set rPtr (base + (startSlot + j))).write (base + (startSlot + j))
        (startVal + j * stride)).set rVal (startVal + j * stride + stride)).set rIdx
        (startSlot + j + 1)
      have hbody : ExecWithin w (initPtrRunBody strideReg) z z₁ 4 := by
        refine WP.execWithin ?_
        wram_exec [initPtrRunBody, hz.base_eq, hz.one_eq, hz.idx_eq, hz.val_eq, hz.stride_eq,
          hfit_a, hfit_v, hfit_i, hs_idx, hs_lim, hs_ptr, hs_val]
        rfl
      have hInv₁ : PtrRunInv base startSlot count startVal stride strideReg x rem z₁ := by
        have hsub : count - rem = j + 1 := by omega
        refine ⟨by omega, by wram_simp [z₁, hz.base_eq], by wram_simp [z₁, hz.one_eq],
          by wram_simp [z₁, hz.lim_eq], by
            wram_simp [z₁]
            omega,
          by
            wram_simp [z₁, hsub]
            ring,
          by simp [z₁, Data.set, Data.write, hz.stride_eq, hs_idx, hs_ptr, hs_val],
          ?_, ?_, ?_⟩
        · intro i hi1 hi2 hi3 hi4
          dsimp only [z₁]
          update_simp
          exact hz.regs_keep i hi1 hi2 hi3 hi4
        · intro k hk
          dsimp only [z₁, Data.set, Data.write]
          by_cases hkj : k = j
          · subst hkj
            simp
          · rw [Function.update_of_ne (by omega)]
            exact hz.mem_written k (by omega)
        · intro a ha
          dsimp only [z₁, Data.set, Data.write]
          rw [Function.update_of_ne (by omega)]
          exact hz.mem_frame a (by omega)
      obtain ⟨y, hy, hInv0⟩ := ih z₁ hInv₁
      exact ⟨y, (ExecWithin.loop_iter hc hbody hy).mono (by omega), hInv0⟩
  have hInv_init : PtrRunInv base startSlot count startVal stride strideReg x count x₀ := by
    refine ⟨le_rfl, by wram_simp [x₀, hb], by wram_simp [x₀, h1], by wram_simp [x₀],
      by wram_simp [x₀], by
        rw [Nat.sub_self, Nat.zero_mul, Nat.add_zero]
        wram_simp [x₀, hval],
      by simp [x₀, Data.set, hstr, hs_idx, hs_lim], ?_,
      fun k hk => by omega, fun a _ => rfl⟩
    intro i hi1 hi2 _ _
    simp [x₀, Data.set, hi1, hi2]
  obtain ⟨y, hy, hInv0⟩ := hloop count x₀ hInv_init
  exact ⟨y, (hpre.seq hy).mono (by omega), hInv0⟩

/-! ## Zero-Memory Quiescence Certificate -/

private theorem zero_mem_quiescent {P : Params} {base : ℕ} {mem : ℕ → ℕ}
    (hhdr : HdrInv P base mem)
    (hz_mut : ∀ s, 8 ≤ s → s ≤ 20 → mem (base + s) = 0)
    (hz_arr : ∀ a, base + 64 ≤ a → a < base + P.space → mem a = 0) :
    QuiescentInv P base mem ∧
      memGraph P base mem = (initState P).graph ∧
      memHandleEdge P base mem = (initState P).handleEdge ∧
      memMatching P base mem = (initState P).matching ∧
      memPot P base mem = 0 := by
  have hz_fin (off cap : ℕ) (h1 : base + 64 ≤ off) (h2 : off + cap ≤ base + P.space)
      (i : Fin cap) : mem (off + i.val) = 0 :=
    hz_arr _ (by omega) (Nat.lt_of_lt_of_le (Nat.add_lt_add_left i.isLt off) h2)
  have hal0 := hz_fin (aAlive P base) P.maxEdges (by edcs_addr) (by edcs_addr)
  have hinH0 := hz_fin (aInH P base) P.maxEdges (by edcs_addr) (by edcs_addr)
  have hinM0 := hz_fin (aInM P base) P.maxEdges (by edcs_addr) (by edcs_addr)
  have hdL0 := hz_fin (aDegHL P base) P.nL (by edcs_addr) (by edcs_addr)
  have hdR0 := hz_fin (aDegHR P base) P.nR (by edcs_addr) (by edcs_addr)
  have hsL0 := hz_fin (aScanDegL P base) P.nL (by edcs_addr) (by edcs_addr)
  have hsR0 := hz_fin (aScanDegR P base) P.nR (by edcs_addr) (by edcs_addr)
  have hmL0 := hz_fin (aMatchL P base) P.nL (by edcs_addr) (by edcs_addr)
  have hmR0 := hz_fin (aMatchR P base) P.nR (by edcs_addr) (by edcs_addr)
  have hcard0 (f : Fin P.maxEdges → ℕ) (hf : ∀ h, f h = 0) :
      (Finset.univ.filter fun h : Fin P.maxEdges => f h = 1).card = 0 := by
    simp [hf]
  have hzf {flag len : ℕ} {S : ℕ → ℕ} {v : ℕ} (hf : flag = 0) (hl : len = 0) :
      (flag = 0 ∨ flag = 1) ∧ (flag = 1 ↔ ∃ i < len, S i = v) :=
    ⟨Or.inl hf, hf.symm ▸ hl.symm ▸ by simp⟩
  have hnil_list {head : ℕ} {prev next : ℕ → ℕ} {aEnd target : ℕ} (h0 : head = 0) :
      ∃ xs, DLChain head prev next xs ∧
        ∀ k, k ∈ xs ↔ ∃ h : Fin P.maxEdges, h.val = k ∧ mem (aAlive P base + h.val) = 1 ∧
          mem (aEnd + h.val) = target :=
    ⟨[], ⟨List.nodup_nil, h0, fun _ hi => absurd hi (Nat.not_lt_zero _),
      fun _ hi => absurd hi (Nat.not_lt_zero _)⟩, fun _ =>
      ⟨fun hm => absurd hm List.not_mem_nil, fun ⟨h, _, ha, _⟩ => absurd (hal0 h ▸ ha) (by decide)⟩⟩
  have hne1 {n : ℕ} (h0 : n = 0) (h1 : n = 1) : False := Nat.zero_ne_one (h0.symm.trans h1)
  have hs0 (s : ℕ) (h1 : 8 ≤ s := by decide) (h2 : s ≤ 20 := by decide) : mem (base + s) = 0 :=
    hz_mut s h1 h2
  have hlt0 {s i : ℕ} (h1 : 8 ≤ s := by decide) (h2 : s ≤ 20 := by decide)
      (hi : i < mem (base + s)) : False := absurd (hs0 s h1 h2 ▸ hi) (Nat.not_lt_zero _)
  have hpool : PoolInv P base mem :=
    ⟨(hs0 sBump).symm ▸ Nat.zero_le _, (hs0 sFreeTop).symm ▸ Nat.zero_le _,
     fun _ hi => absurd hi hlt0, fun _ _ hi => absurd hi hlt0,
     fun h => Or.inl (hal0 h), fun h ha => absurd ha (hne1 (hal0 h)),
     fun _ hi => absurd hi hlt0, fun h ha => absurd ha (hne1 (hal0 h)),
     fun h₁ _ ha => absurd ha (hne1 (hal0 h₁)), (hs0 sNumG).trans (hcard0 _ hal0).symm,
     fun u => hnil_list (hz_fin (aHeadL P base) P.nL (by edcs_addr) (by edcs_addr) u),
     fun v => hnil_list (hz_fin (aHeadR P base) P.nR (by edcs_addr) (by edcs_addr) v)⟩
  have hsub : SubgraphInv P base mem :=
    ⟨fun h => Or.inl (hinH0 h), fun h ha => absurd ha (hne1 (hinH0 h)),
     (hs0 sNumH).trans (hcard0 _ hinH0).symm,
     fun u => (hdL0 u).symm ▸ Nat.zero_le _, fun v => (hdR0 v).symm ▸ Nat.zero_le _,
     fun u => (hdL0 u).symm ▸ Nat.zero_le _, fun u => (hsL0 u).symm ▸ Nat.zero_le _,
     fun v => (hdR0 v).symm ▸ Nat.zero_le _, fun v => (hsR0 v).symm ▸ Nat.zero_le _,
     fun u _ hp => absurd ((hdL0 u) ▸ hp) (Nat.not_lt_zero _),
     fun h ha => absurd ha (hne1 (hinH0 h)),
     fun v _ hp => absurd ((hdR0 v) ▸ hp) (Nat.not_lt_zero _),
     fun h ha => absurd ha (hne1 (hinH0 h)),
     (hs0 sActLCnt).symm ▸ Nat.zero_le _, fun _ hi => absurd hi hlt0,
     fun u => ⟨fun _ => hz_fin (aActLPos P base) P.nL (by edcs_addr) (by edcs_addr) u,
       fun hpos => absurd ((hdL0 u) ▸ hpos) (Nat.not_lt_zero _)⟩,
     (hs0 sActRCnt).symm ▸ Nat.zero_le _, fun _ hj => absurd hj hlt0,
     fun v => ⟨fun _ => hz_fin (aActRPos P base) P.nR (by edcs_addr) (by edcs_addr) v,
       fun hpos => absurd ((hdR0 v) ▸ hpos) (Nat.not_lt_zero _)⟩,
     (hs0 sOvLLen).symm ▸ Nat.zero_le _, fun _ hi => absurd hi hlt0, fun _ _ hi => absurd hi hlt0,
     fun u => hzf (hz_fin (aInOvL P base) P.nL (by edcs_addr) (by edcs_addr) u) (hs0 sOvLLen),
     (hs0 sOvRLen).symm ▸ Nat.zero_le _, fun _ hi => absurd hi hlt0, fun _ _ hi => absurd hi hlt0,
     fun v => hzf (hz_fin (aInOvR P base) P.nR (by edcs_addr) (by edcs_addr) v) (hs0 sOvRLen),
     (hs0 sScLLen).symm ▸ Nat.zero_le _, fun _ hi => absurd hi hlt0, fun _ _ hi => absurd hi hlt0,
     fun u => hzf (hz_fin (aInScL P base) P.nL (by edcs_addr) (by edcs_addr) u) (hs0 sScLLen),
     (hs0 sScRLen).symm ▸ Nat.zero_le _, fun _ hi => absurd hi hlt0, fun _ _ hi => absurd hi hlt0,
     fun v => hzf (hz_fin (aInScR P base) P.nR (by edcs_addr) (by edcs_addr) v) (hs0 sScRLen)⟩
  have hmaint : EDCSMaintInv P base mem :=
    ⟨fun h ha => absurd ha (hne1 (hal0 h)),
     fun u hgt => absurd (hsL0 u ▸ hgt) (by simp),
     fun v hgt => absurd (hsR0 v ▸ hgt) (by simp),
     fun h ha => absurd ha (hne1 (hal0 h))⟩
  have hmatch : MatchInv P base mem :=
    ⟨fun h => Or.inl (hinM0 h), fun h ha => absurd ha (hne1 (hinM0 h)),
     (hs0 sMatchCard).symm ▸ Nat.zero_le _,
     fun _ hi => absurd hi hlt0, fun h ha => absurd ha (hne1 (hinM0 h)),
     fun u _ => ⟨fun h => absurd ((hmL0 u) ▸ h) (Nat.succ_ne_zero _).symm,
       fun ⟨h, ha, _⟩ => absurd ha (hne1 (hinM0 h))⟩,
     fun u => (hmL0 u).symm ▸ Nat.zero_le _,
     fun _ v => ⟨fun h => absurd ((hmR0 v) ▸ h) (Nat.succ_ne_zero _).symm,
       fun ⟨h, ha, _⟩ => absurd ha (hne1 (hinM0 h))⟩,
     fun v => (hmR0 v).symm ▸ Nat.zero_le _,
     fun h₁ _ ha => absurd ha (hne1 (hinM0 h₁)),
     fun h₁ _ ha => absurd ha (hne1 (hinM0 h₁))⟩
  have hhe_empty : memHandleEdge P base mem = fun _ => none :=
    funext fun h => by simp [memHandleEdge, hal0 h]
  have hgr_empty : memGraph P base mem = fun _ => false :=
    funext fun _ => by simp [memGraph, hhe_empty]
  have hmt_empty : memMatching P base mem = ∅ := by
    ext ⟨u, v⟩
    simp [memMatching, hmL0 u]
  have hepoch : EpochInv P base mem :=
    ⟨(hs0 sEpochRem).symm ▸ Nat.zero_le _,
     ⟨fun _ => false, ∅, by simp [hs0 sEpochTau], (initState P).isMatching,
      fun M' hM' => by
        simp [Finset.eq_empty_iff_forall_notMem.mpr fun e he => by simpa using hM'.1 e he],
      by simp [hmt_empty], by simp, by simp [hgr_empty]⟩⟩
  have hpot0 : memPot P base mem = 0 := by
    unfold memPot memPotMaint memPotEpoch
    simp [hs0 sNumG, hs0 sNumH, hs0 sOvLLen, hs0 sOvRLen, hs0 sScLLen, hs0 sScRLen, hs0 sEpochTau,
      hs0 sEpochRem, hdL0, hdR0, hsL0, hsR0]
  exact ⟨⟨hhdr, hpool, hsub, hmaint, hmatch, hepoch, hs0 sOvLLen, hs0 sOvRLen, hs0 sScLLen,
    hs0 sScRLen⟩, hgr_empty, hhe_empty, hmt_empty, hpot0⟩

/-! ## Header Initialization Certificates -/

private structure InitHdrParamsRes (P : Params) (w base : ℕ) (x y : Data 48) : Prop where
  exec : ExecWithin w initHdrParamsCode x y 24
  regs : ∀ i : Fin 48, i ≠ rPtr → y.regs i = x.regs i
  m0 : y.mem (base + 0) = P.nL
  m1 : y.mem (base + 1) = P.nR
  m2 : y.mem (base + 2) = P.maxEdges
  m3 : y.mem (base + 3) = P.beta
  m4 : y.mem (base + 4) = P.betaScan
  m5 : y.mem (base + 5) = P.gamma
  m6 : y.mem (base + 6) = P.phasesK
  m7 : y.mem (base + 7) = P.epochR
  frame : ∀ a, ¬(base ≤ a ∧ a < base + 8) → y.mem a = x.mem a

private theorem exec_initHdrParamsCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base) (hp : ParamRegs P x) :
    ∃ y, InitHdrParamsRes P w base x y := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  have hfit8 (s : ℕ) (hs : s < 8 := by decide) : Fits w (base + s) := hfit_sp.of_le (by edcs_addr)
  let step (s : ℕ) (src : Fin 48) (z : Data 48) : Data 48 :=
    (z.set rPtr (base + s)).write (base + s) (z.regs src)
  have hreg (s : ℕ) (src : Fin 48) (z : Data 48) (i : Fin 48) (hi : i ≠ rPtr) :
      (step s src z).regs i = z.regs i := by simp [step, Data.write, Data.set, hi]
  have hrb (s : ℕ) (src : Fin 48) (z : Data 48) : (step s src z).regs rBase = z.regs rBase :=
    hreg s src z rBase (by decide)
  have hfr (s : ℕ) (src : Fin 48) (z : Data 48) {a : ℕ} (ha : a ≠ base + s) :
      (step s src z).mem a = z.mem a := by
    simp [step, Data.write, Data.set, ha]
  let y0 := step 0 rP0 x
  let y1 := step 1 rP1 y0
  let y2 := step 2 rP2 y1
  let y3 := step 3 rP3 y2
  let y4 := step 4 rP4 y3
  let y5 := step 5 rP5 y4
  let y6 := step 6 rP6 y5
  let y7 := step 7 rP7 y6
  have hr (i : Fin 48) (hi : i ≠ rPtr) : y7.regs i = x.regs i := by
    simp only [y7, y6, y5, y4, y3, y2, y1, y0, hreg _ _ _ i hi]
  have e0 : ExecWithin w (storeHdr sNL rP0) x y0 3 :=
    exec_storeHdr (by decide) hb (hfit8 0 (by decide))
  have e1 : ExecWithin w (storeHdr sNR rP1) y0 y1 3 :=
    exec_storeHdr (by decide) (by simp only [y0, hrb, hb]) (hfit8 1 (by decide))
  have e2 : ExecWithin w (storeHdr sMaxE rP2) y1 y2 3 :=
    exec_storeHdr (by decide) (by simp only [y1, y0, hrb, hb]) (hfit8 2 (by decide))
  have e3 : ExecWithin w (storeHdr sBeta rP3) y2 y3 3 :=
    exec_storeHdr (by decide) (by simp only [y2, y1, y0, hrb, hb]) (hfit8 3 (by decide))
  have e4 : ExecWithin w (storeHdr sBetaScan rP4) y3 y4 3 :=
    exec_storeHdr (by decide) (by simp only [y3, y2, y1, y0, hrb, hb]) (hfit8 4 (by decide))
  have e5 : ExecWithin w (storeHdr sGamma rP5) y4 y5 3 :=
    exec_storeHdr (by decide) (by simp only [y4, y3, y2, y1, y0, hrb, hb]) (hfit8 5 (by decide))
  have e6 : ExecWithin w (storeHdr sPhasesK rP6) y5 y6 3 :=
    exec_storeHdr (by decide) (by simp only [y5, y4, y3, y2, y1, y0, hrb, hb]) (hfit8 6 (by decide))
  have e7 : ExecWithin w (storeHdr sEpochR rP7) y6 y7 3 :=
    exec_storeHdr (by decide) (by simp only [y6, y5, y4, y3, y2, y1, y0, hrb, hb]) (hfit8 7)
  refine ⟨y7, ⟨e0.seq (e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7)))))), hr,
    by wram_simp [y7, y6, y5, y4, y3, y2, y1, y0, step, hp.p0],
    by wram_simp [y7, y6, y5, y4, y3, y2, y1, y0, step, hp.p1],
    by wram_simp [y7, y6, y5, y4, y3, y2, y1, y0, step, hp.p2],
    by wram_simp [y7, y6, y5, y4, y3, y2, y1, y0, step, hp.p3],
    by wram_simp [y7, y6, y5, y4, y3, y2, y1, y0, step, hp.p4],
    by wram_simp [y7, y6, y5, y4, y3, y2, y1, y0, step, hp.p5],
    by wram_simp [y7, y6, y5, y4, y3, y2, y1, y0, step, hp.p6],
    by wram_simp [y7, y6, y5, y4, y3, y2, y1, y0, step, hp.p7],
    fun a ha => by
      rw [hfr _ _ _ (by omega), hfr _ _ _ (by omega), hfr _ _ _ (by omega), hfr _ _ _ (by omega),
        hfr _ _ _ (by omega), hfr _ _ _ (by omega), hfr _ _ _ (by omega),
        hfr _ _ _ (by omega)]⟩⟩

private structure InitAdjHKPtrsRes (P : Params) (w base : ℕ) (x y : Data 48) : Prop where
  exec : ExecWithin w initAdjHKPtrsCode x y 13
  base_eq : y.regs rBase = base
  fr_eq : y.regs rFrontier = base + P.space
  m55 : y.mem (base + 55) = aAdjHL P base
  m56 : y.mem (base + 56) = aAdjHR P base
  m57 : y.mem (base + 57) = aHK P base
  frame : ∀ a, a ≠ base + 55 → a ≠ base + 56 → a ≠ base + 57 → y.mem a = x.mem a

private theorem exec_initAdjHKPtrsCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base) (hfr : x.regs rFrontier = base + P.space)
    (hp0 : x.regs rP0 = P.nL) (hp1 : x.regs rP1 = P.nR) (hp4 : x.regs rP4 = P.betaScan)
    (hval : x.regs rVal = aAdjHL P base) :
    ∃ y, InitAdjHKPtrsRes P w base x y := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  have h2lb : P.nL * P.betaScan ≤ 2 * P.nL * P.betaScan := by nlinarith
  have hfit_nlb : Fits w (P.nL * P.betaScan) := hfit_sp.of_le (by edcs_addr)
  have hfit_adjHR : Fits w (aAdjHL P base + P.nL * P.betaScan) := hfit_sp.of_le (by edcs_addr)
  have hfit_nrb : Fits w (P.nR * P.betaScan) := hfit_sp.of_le (by edcs_addr)
  have hfit_aHK : Fits w (aAdjHR P base + P.nR * P.betaScan) := hfit_sp.of_le (by edcs_addr)
  have hfit58 : ∀ s < 58, Fits w (base + s) := fun s hs => hfit_sp.of_le (by edcs_addr)
  -- Store `pAdjHL`, advance by `nL * betaScan`, store `pAdjHR`, advance, then store `pHK`.
  let x1 := (x.set rPtr (base + 55)).write (base + 55) (x.regs rVal)
  have s1 : ExecWithin w (storeHdr 55 rVal) x x1 3 :=
    exec_storeHdr (by decide) hb (hfit58 55 (by decide))
  let x2 := (x1.set rVal2 (P.nL * P.betaScan)).set rVal (aAdjHR P base)
  have s2 : ExecWithin w (ram[ rVal2 ← rP0 * rP4; rVal ← rVal + rVal2 ] : Code .standard 48)
      x1 x2 2 := by
    refine WP.execWithin ?_
    wram_exec [x1, hp0, hp4, hval, hfit_nlb, hfit_adjHR]
    rfl
  let x3 := (x2.set rPtr (base + 56)).write (base + 56) (x2.regs rVal)
  have s3 : ExecWithin w (storeHdr 56 rVal) x2 x3 3 :=
    exec_storeHdr (by decide) (by wram_simp [x2, x1, hb]) (hfit58 56 (by decide))
  let x4 := (x3.set rVal2 (P.nR * P.betaScan)).set rVal (aHK P base)
  have s4 : ExecWithin w (ram[ rVal2 ← rP1 * rP4; rVal ← rVal + rVal2 ] : Code .standard 48)
      x3 x4 2 := by
    refine WP.execWithin ?_
    wram_exec [x3, x2, x1, hp1, hp4, hfit_nrb, hfit_aHK]
    rfl
  let y := (x4.set rPtr (base + 57)).write (base + 57) (x4.regs rVal)
  have s5 : ExecWithin w (storeHdr 57 rVal) x4 y 3 :=
    exec_storeHdr (by decide) (by wram_simp [x4, x3, x2, x1, hb]) (hfit58 57 (by decide))
  exact ⟨y, ⟨(s1.seq (s2.seq (s3.seq (s4.seq s5)))).mono (by omega),
    by wram_simp [y, x4, x3, x2, x1, hb], by wram_simp [y, x4, x3, x2, x1, hfr],
    by simp [y, x4, x3, x2, x1, Data.write, Data.set, hval],
    by simp [y, x4, x3, x2, Data.write, Data.set],
    by simp [y, x4, Data.write, Data.set],
    fun a h55 h56 h57 => by simp [y, x4, x3, x2, x1, Data.write, Data.set, h55, h56, h57]⟩⟩

private theorem initSetup_build_hdr {P : Params} {base : ℕ} {mem x2mem : ℕ → ℕ}
    (hm0 : x2mem (base + 0) = P.nL) (hm1 : x2mem (base + 1) = P.nR)
    (hm2 : x2mem (base + 2) = P.maxEdges) (hm3 : x2mem (base + 3) = P.beta)
    (hm4 : x2mem (base + 4) = P.betaScan) (hm5 : x2mem (base + 5) = P.gamma)
    (hm6 : x2mem (base + 6) = P.phasesK) (hm7 : x2mem (base + 7) = P.epochR)
    (hlo : ∀ s < 8, mem (base + s) = x2mem (base + s))
    (h4 : ∀ s, 21 ≤ s → s < 35 → mem (base + s) = base + 64 + (s - 21) * P.maxEdges)
    (h5 : ∀ s, 35 ≤ s → s < 45 → mem (base + s) = aLeftBase P base + (s - 35) * P.nL)
    (h6 : ∀ s, 45 ≤ s → s < 55 → mem (base + s) = aRightBase P base + (s - 45) * P.nR)
    (hm55 : mem (base + 55) = aAdjHL P base)
    (hm56 : mem (base + 56) = aAdjHR P base)
    (hm57 : mem (base + 57) = aHK P base) :
    HdrInv P base mem := by
  refine ⟨(hlo 0 (by omega)).trans hm0, (hlo 1 (by omega)).trans hm1,
    (hlo 2 (by omega)).trans hm2, (hlo 3 (by omega)).trans hm3,
    (hlo 4 (by omega)).trans hm4, (hlo 5 (by omega)).trans hm5,
    (hlo 6 (by omega)).trans hm6, (hlo 7 (by omega)).trans hm7, ?_⟩
  intro s hs1 hs2
  by_cases h55 : s < 55
  · by_cases h35 : s < 35
    · exact (h4 s hs1 h35).trans (ptrSlotVal_edge P base hs1 h35)
    · by_cases h45 : s < 45
      · exact (h5 s (by omega) h45).trans (ptrSlotVal_left P base (by omega) h45)
      · exact (h6 s (by omega) h55).trans (ptrSlotVal_right P base (by omega) h55)
  · interval_cases s
    · exact hm55
    · exact hm56
    · exact hm57

private structure InitSetupRawRes (P : Params) (w base : ℕ) (x y : Data 48) : Prop where
  exec : ExecWithin w initSetupCode x y 260
  base_eq : y.regs rBase = base
  fr_eq : y.regs rFrontier = base + P.space
  hdr : HdrInv P base y.mem
  frame : ∀ a, ¬(base ≤ a ∧ a < base + 8) → ¬(base + 21 ≤ a ∧ a < base + 58) →
    y.mem a = x.mem a

private theorem exec_initSetup_raw {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base)
    (hfr : x.regs rFrontier = base + P.space)
    (hpar : ∀ j : Fin 8, x.regs (initParamMap j) = encodeParams P j) :
    ∃ y, InitSetupRawRes P w base x y := by
  have hfit_sp : Fits w (base + P.space) := hw.of_le (by edcs_addr)
  have hp := initParamMap_regs hpar
  -- Phase 1: Initialize constant registers `rZero`, `rOne` and header parameter slots `0..7`.
  let x1 := (x.set rZero 0).set rOne 1
  have he1 : ExecWithin w (ram[ rZero ← #0; rOne ← #1 ] : Code .standard 48) x x1 2 := by
    refine WP.execWithin ?_
    have h0 : Fits w 0 := fits_zero w
    have h1 : Fits w 1 := hfit_sp.of_le (by edcs_addr)
    wram_exec [h0, h1]
    rfl
  have hp1 : ParamRegs P x1 :=
    ⟨by wram_simp [x1, hp.p0], by wram_simp [x1, hp.p1], by wram_simp [x1, hp.p2],
     by wram_simp [x1, hp.p3], by wram_simp [x1, hp.p4], by wram_simp [x1, hp.p5],
     by wram_simp [x1, hp.p6], by wram_simp [x1, hp.p7]⟩
  obtain ⟨x2, sp⟩ := exec_initHdrParamsCode hw (x := x1) (by wram_simp [x1, hb]) hp1
  have hb2 : x2.regs rBase = base := (sp.regs rBase (by decide)).trans (by wram_simp [x1, hb])
  have h12 : x2.regs rOne = 1 := (sp.regs rOne (by decide)).trans (by wram_simp [x1])
  -- Phase 2: Populate array base pointers in slots `21..54` via three pointer-run loops.
  have he3 : ExecWithin w (ram[ rVal ← #64; rVal ← rBase + rVal ] : Code .standard 48) x2
      (x2.set rVal (base + 64)) 2 := by
    refine WP.execWithin ?_
    wram_exec [hb2, hfit_sp.of_le (by edcs_addr : 64 ≤ base + P.space),
      hfit_sp.of_le (by edcs_addr : base + 64 ≤ base + P.space)]
    ext i
    · simp [Data.set]
    · rfl
  have hrun {startSlot count startVal stride : ℕ} {strideReg : Fin 48} {z : Data 48}
      (hs_ne : strideReg ∉ [rIdx, rLim, rPtr, rVal])
      (hb' : z.regs rBase = base) (h1' : z.regs rOne = 1)
      (hv' : z.regs rVal = startVal) (hst' : z.regs strideReg = stride)
      (hfs : base + (startSlot + count) ≤ base + P.space)
      (hfv : startVal + count * stride ≤ base + P.space) :=
    exec_initPtrRunCode (w := w) (base := base) (startSlot := startSlot) (count := count)
      (startVal := startVal) (stride := stride) (strideReg := strideReg) hs_ne hb' h1' hv' hst'
      (hfit_sp.of_le hfs) (hfit_sp.of_le hfv)
  obtain ⟨x4, he4, h4⟩ :=
    hrun (startSlot := 21) (count := 14) (startVal := base + 64) (stride := P.maxEdges)
      (strideReg := rP2) (z := x2.set rVal (base + 64)) (by decide)
      (by wram_simp [hb2]) (by wram_simp [h12]) (by wram_simp)
      (by wram_simp [(sp.regs rP2 (by decide)).trans hp1.p2]) (by edcs_addr) (by edcs_addr)
  obtain ⟨x5, he5, h5⟩ :=
    hrun (startSlot := 35) (count := 10) (startVal := aLeftBase P base) (stride := P.nL)
      (strideReg := rP0) (by decide) h4.base_eq h4.one_eq h4.val_eq
      ((h4.regs_keep rP0 (by decide) (by decide) (by decide) (by decide)).trans
        (by wram_simp [(sp.regs rP0 (by decide)).trans hp1.p0])) (by edcs_addr) (by edcs_addr)
  obtain ⟨x6, he6, h6⟩ :=
    hrun (startSlot := 45) (count := 10) (startVal := aRightBase P base) (stride := P.nR)
      (strideReg := rP1) (by decide) h5.base_eq h5.one_eq h5.val_eq
      ((h5.regs_keep rP1 (by decide) (by decide) (by decide) (by decide)).trans
        ((h4.regs_keep rP1 (by decide) (by decide) (by decide) (by decide)).trans
          (by wram_simp [(sp.regs rP1 (by decide)).trans hp1.p1]))) (by edcs_addr) (by edcs_addr)
  -- Phase 3: Populate `pAdjHL`, `pAdjHR`, `pHK` (`55..57`) and assemble `HdrInv`.
  have hreg6 (r : Fin 48) (h1 : r ≠ rIdx := by decide) (h2 : r ≠ rLim := by decide)
      (h3 : r ≠ rPtr := by decide) (h4' : r ≠ rVal := by decide) : x6.regs r = x1.regs r :=
    (h6.regs_keep r h1 h2 h3 h4').trans ((h5.regs_keep r h1 h2 h3 h4').trans
      ((h4.regs_keep r h1 h2 h3 h4').trans (by
        update_simp
        exact sp.regs r h3)))
  obtain ⟨y, s7⟩ := exec_initAdjHKPtrsCode hw h6.base_eq
    ((hreg6 rFrontier).trans (by wram_simp [x1, hfr])) ((hreg6 rP0).trans hp1.p0)
    ((hreg6 rP1).trans hp1.p1) ((hreg6 rP4).trans hp1.p4) h6.val_eq
  have he_full : ExecWithin w initSetupCode x y 260 :=
    (he1.seq (sp.exec.seq (he3.seq (he4.seq (he5.seq (he6.seq s7.exec)))))).mono (by omega)
  have hkeep : ∀ a, ¬(base ≤ a ∧ a < base + 8) → ¬(base + 21 ≤ a ∧ a < base + 58) →
      y.mem a = x.mem a := fun a h1 h2 =>
    (s7.frame a (fun _ => h2 ⟨by omega, by omega⟩) (fun _ => h2 ⟨by omega, by omega⟩)
      (fun _ => h2 ⟨by omega, by omega⟩)).trans
    ((h6.mem_frame a (fun ⟨_, _⟩ => h2 ⟨by omega, by omega⟩)).trans
    ((h5.mem_frame a (fun ⟨_, _⟩ => h2 ⟨by omega, by omega⟩)).trans
    ((h4.mem_frame a (fun ⟨_, _⟩ => h2 ⟨by omega, by omega⟩)).trans (sp.frame a h1))))
  have hhdr : HdrInv P base y.mem := initSetup_build_hdr sp.m0 sp.m1 sp.m2 sp.m3 sp.m4 sp.m5 sp.m6
    sp.m7
    (fun s hs =>
      (s7.frame (base + s) (by omega) (by omega) (by omega)).trans
      ((h6.mem_frame (base + s) (by omega)).trans
      ((h5.mem_frame (base + s) (by omega)).trans (h4.mem_frame (base + s) (by omega)))))
    (fun s hs1 hs2 => by
      have h1 := (s7.frame (base + s) (by omega) (by omega) (by omega)).trans
        ((h6.mem_frame (base + s) (by omega)).trans (h5.mem_frame (base + s) (by omega)))
      have hk : base + s = base + (21 + (s - 21)) := by omega
      exact h1.trans (hk ▸ h4.mem_written (s - 21) (by omega)))
    (fun s hs1 hs2 => by
      have h1 := (s7.frame (base + s) (by omega) (by omega) (by omega)).trans
        (h6.mem_frame (base + s) (by omega))
      have hk : base + s = base + (35 + (s - 35)) := by omega
      exact h1.trans (hk ▸ h5.mem_written (s - 35) (by omega)))
    (fun s hs1 hs2 => by
      have h1 := s7.frame (base + s) (by omega) (by omega) (by omega)
      have hk : base + s = base + (45 + (s - 45)) := by omega
      exact h1.trans (hk ▸ h6.mem_written (s - 45) (by omega)))
    s7.m55 s7.m56 s7.m57
  exact ⟨y, ⟨he_full, s7.base_eq, s7.fr_eq, hhdr, hkeep⟩⟩

/-- Execution certificate for `initSetupCode`: on a zeroed `[base, base + P.space)` block with
encoded parameters in `0..7`, `initSetupCode` establishes `Rep P w base (initState P) y` with
zero potential in `≤ 260` `Basis.standard` Word-RAM steps. -/
theorem exec_initSetupCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hbdd : x.Bounded w) (hb : x.regs rBase = base)
    (hfr : x.regs rFrontier = base + P.space)
    (hpar : ∀ j : Fin 8, x.regs (initParamMap j) = encodeParams P j)
    (hzero : ∀ a ∈ (Block.mk base P.space).footprint, x.mem a = 0) :
    ∃ y, ExecWithin w initSetupCode x y 260 ∧
      y.regs rFrontier = base + P.space ∧
      Rep P w base (initState P) y ∧
      memPot P base y.mem ≤ 0 ∧
      Modifies (Block.mk base P.space).footprint x.mem y.mem := by
  obtain ⟨y, sraw⟩ := exec_initSetup_raw hw hb hfr hpar
  have hsp_ge : 80 ≤ P.space := by
    unfold Params.space
    omega
  have hzero_rest : ∀ a, (base + 8 ≤ a ∧ a < base + 21) ∨
      (base + 58 ≤ a ∧ a < base + P.space) → y.mem a = 0 := by
    intro a ha
    have hsp_lo : base ≤ a ∧ a < base + P.space := by
      rcases ha with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by omega, by omega⟩
    have hnot1 : ¬(base ≤ a ∧ a < base + 8) := by
      rcases ha with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
    have hnot2 : ¬(base + 21 ≤ a ∧ a < base + 58) := by
      rcases ha with ⟨_, h2⟩ | ⟨h1, _⟩ <;> omega
    exact (sraw.frame a hnot1 hnot2).trans (hzero a (Block.mem_footprint.mpr hsp_lo))
  obtain ⟨hq, hgr, hhe, hmt, hpot0⟩ := zero_mem_quiescent sraw.hdr
    (fun s h1 h2 => hzero_rest _ (Or.inl ⟨by omega, by omega⟩))
    (fun a h1 h2 => hzero_rest _ (Or.inr ⟨by omega, by omega⟩))
  refine ⟨y, sraw.exec, sraw.fr_eq,
    ⟨sraw.exec.bounded hbdd, sraw.base_eq, hq, hgr.symm, hhe.symm, hmt.symm⟩,
    by omega, fun a ha => sraw.frame a
      (fun ⟨h1, h2⟩ => ha (Block.mem_footprint.mpr ⟨h1, by
        dsimp only
        omega⟩))
      (fun ⟨h1, h2⟩ => ha (Block.mem_footprint.mpr ⟨by
        dsimp only
        omega, by
        dsimp only
        omega⟩))⟩

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
