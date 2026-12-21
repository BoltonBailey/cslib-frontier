/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Invariants
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Maintenance.EdgeUpdate

import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Maintenance.AdjH
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Shared Work-Stack Pop and Degree-Sum Helpers for EDCS Maintenance Scans

This module provides the constant-register bundle (`MaintRegs`), the guarded EDCS work-stack pop
subroutine (`popWorkStackCode`), the shared endpoint degree-sum loader (`exec_loadDegSum_step`),
and the EDCS work-stack pop wrapper (`exec_edcs_popWorkStack`) shared by both `OverfullScan` and
`ScanGEdges`.

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.MaintRegs`: invariant bundling the six constant
  registers (`rBase`, `rZero`, `rOne`, `rBeta`, `rBetaScan`, `rGamma`) threaded through maintenance
  loops.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.popWorkStackCode`: pops the top vertex into `rTmp2`
  from one of the four guarded EDCS work stacks and clears its membership flag.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.stackLenSlot`: header length-slot selector for
  the four EDCS work stacks.

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.MaintRegs.of_eq`: transport `MaintRegs` across
  register-preserving transitions.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.subgraphInv_edge_eq`: transport the `inH` boolean,
  alive-inclusion, and `numH` cardinality fields of `SubgraphInv`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_loadDegSum_step`: loads both endpoints of an
  alive edge and sums their `H`-degrees into `rVal`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_edcs_popWorkStack`: executes
  `popWorkStackCode` on any of the four EDCS work stacks while preserving `MaintRegs`,
  `MaintFrame`, `SubgraphInv`, `l2_scan`, and dropping `memPotMaint` by `P.cOv` or `80`.
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM

attribute [local wram_arith] Params.space Params.wordBound
  sBeta sBetaScan sGamma sBump sFreeTop sNumG sNumH
  sActLCnt sActRCnt sOvLLen sOvRLen sScLLen sScRLen
  pUEnd pVEnd pInH pNextL pNextR pPosHL pPosHR
  pHeadL pDegHL pScanDegL pActL pActLPos pOvStackL pInOvL pScStackL pInScL
  pHeadR pDegHR pScanDegR pActR pActRPos pOvStackR pInOvR pScStackR pInScR pAdjHL pAdjHR
  aUEnd aVEnd aAlive aInH aPrevL aNextL aPrevR aNextR aFreeStack aPosHL aPosHR aInM aLeftBase
  aHeadL aDegHL aScanDegL aActL aActLPos aMatchL aOvStackL aInOvL aScStackL aInScL aRightBase
  aHeadR aDegHR aScanDegR aActR aActRPos aMatchR aOvStackR aInOvR aScStackR aInScR
  aAdjHL aAdjHR aHK MaintMod

/-- Constant register invariant threaded through EDCS maintenance scan loops. -/
structure MaintRegs (P : Params) (base : ℕ) (s : Data 48) : Prop where
  /-- `rBase` holds the EDCS memory block base address. -/
  hb : s.regs rBase = base
  /-- `rZero` holds `0`. -/
  h0 : s.regs rZero = 0
  /-- `rOne` holds `1`. -/
  h1 : s.regs rOne = 1
  /-- `rBeta` holds `P.beta`. -/
  hbt : s.regs rBeta = P.beta
  /-- `rBetaScan` holds `P.betaScan`. -/
  hbs : s.regs rBetaScan = P.betaScan
  /-- `rGamma` holds `P.gamma`. -/
  hg : s.regs rGamma = P.gamma

/-- Transport `MaintRegs` across any transition preserving `rZero`, `rOne`, `rBeta`, `rBetaScan`,
and `rGamma`. -/
theorem MaintRegs.of_eq {P : Params} {base : ℕ} {s t : Data 48}
    (h : MaintRegs P base s) (hb : t.regs rBase = base)
    (heq : ∀ i : Fin 48, i = rZero ∨ i = rOne ∨ i = rBeta ∨ i = rBetaScan ∨ i = rGamma →
      t.regs i = s.regs i) : MaintRegs P base t where
  hb := hb
  h0 := (heq rZero (Or.inl rfl)).trans h.h0
  h1 := (heq rOne (Or.inr (Or.inl rfl))).trans h.h1
  hbt := (heq rBeta (Or.inr (Or.inr (Or.inl rfl)))).trans h.hbt
  hbs := (heq rBetaScan (Or.inr (Or.inr (Or.inr (Or.inl rfl))))).trans h.hbs
  hg := (heq rGamma (Or.inr (Or.inr (Or.inr (Or.inr rfl))))).trans h.hg

/-- Pop top element from a `StackInv` stack into `dst` and clear its membership flag (`18` insts).
-/
private def popStackCode (flagPtr stackPtr lenSlot : ℕ) (dst : Fin 48) : Code .standard 48 :=
  .seq (loadHdr rVal lenSlot)
    (.seq (ram[ rVal ← rVal - rOne ])
      (.seq (storeHdr lenSlot rVal)
        (.seq (loadArr dst stackPtr rVal) (storeArr flagPtr dst rZero))))

/-- Header length slot for each of the four EDCS work stacks. -/
@[expose] def stackLenSlot (isOv isLeft : Bool) : ℕ :=
  match isOv, isLeft with
  | true, true => sOvLLen
  | true, false => sOvRLen
  | false, true => sScLLen
  | false, false => sScRLen

/-- Pop the top vertex into `rTmp2` from one of the four guarded EDCS work stacks (`ovStackL/R`
when `isOv = true`, `scStackL/R` when `isOv = false`) and clear its membership flag (`18` insts).
-/
def popWorkStackCode (isOv isLeft : Bool) : Code .standard 48 :=
  popStackCode
    (if isOv then (if isLeft then pInOvL else pInOvR) else (if isLeft then pInScL else pInScR))
    (if isOv then (if isLeft then pOvStackL else pOvStackR)
      else (if isLeft then pScStackL else pScStackR))
    (stackLenSlot isOv isLeft) rTmp2

/-- Membership-flag array base address for each of the four EDCS work stacks. -/
private def stackFlagBase (P : Params) (base : ℕ) (isOv isLeft : Bool) : ℕ :=
  match isOv, isLeft with
  | true, true => aInOvL P base
  | true, false => aInOvR P base
  | false, true => aInScL P base
  | false, false => aInScR P base

/-- Load endpoints `(rU, rV)` of alive handle `rH` and compute `rVal := degH[rU] + degH[rV]`. -/
theorem exec_loadDegSum_step {P : Params} {w base h : ℕ}
    (hw : Fits w (P.wordBound base)) {x : Data 48}
    (hb : x.regs rBase = base) (hh : x.regs rH = h)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hh_lt : h < P.maxEdges) (hal : x.mem (aAlive P base + h) = 1) :
    ∃ x' : Data 48,
      (∀ {cTail : Code .standard 48} {z : Data 48} {Tb : ℕ}, ExecWithin w cTail x' z Tb →
        ExecWithin w (.seq (loadArr rU pUEnd rH) (.seq (loadArr rV pVEnd rH)
          (.seq (loadArr rVal pDegHL rU) (.seq (loadArr rVal2 pDegHR rV)
            (.seq (ram[ rVal ← rVal + rVal2 ]) cTail))))) x z (21 + Tb)) ∧
      x'.mem = x.mem ∧
      x'.regs rBase = base ∧
      x'.regs rU = x.mem (aUEnd P base + h) ∧
      x'.regs rV = x.mem (aVEnd P base + h) ∧
      x'.regs rVal = x.mem (aDegHL P base + x.mem (aUEnd P base + h)) +
        x.mem (aDegHR P base + x.mem (aVEnd P base + h)) ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rU → i ≠ rV →
        x'.regs i = x.regs i) := by
  have hfk := fits_aHK hw
  have hbeta := P.hBeta
  set u := x.mem (aUEnd P base + h)
  set v := x.mem (aVEnd P base + h)
  have hu_lt : u < P.nL := (hp.ends_lt ⟨h, hh_lt⟩ hal).1
  have hv_lt : v < P.nR := (hp.ends_lt ⟨h, hh_lt⟩ hal).2
  have hpU : x.mem (base + pUEnd) = aUEnd P base := hhdr.ptr_eq (by decide) (by decide) rfl
  have hpV : x.mem (base + pVEnd) = aVEnd P base := hhdr.ptr_eq (by decide) (by decide) rfl
  obtain ⟨x4, e4, m4, hrest4⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := pUEnd) (idxVal := h) (dst := rU) (idx := rH) (x := x)
    (by decide) (by decide) hb hh (by wram_omega) (hpU.symm ▸ by wram_omega)
  obtain ⟨b4, rv4, rr4⟩ := hrest4
  rw [hpU] at rv4
  obtain ⟨x5, e5, m5, hrest5⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := pVEnd) (idxVal := h) (dst := rV) (idx := rH) (x := x4)
    (by decide) (by decide) b4 ((rr4 rH (by decide) (by decide)).trans hh)
    (by wram_omega) ((m4 ▸ hpV).symm ▸ by wram_omega)
  obtain ⟨b5, rv5, rr5⟩ := hrest5
  rw [m4, hpV] at rv5
  have hm5 : x5.mem = x.mem := m5.trans m4
  have hpDL5 : x5.mem (base + pDegHL) = aDegHL P base :=
    hm5 ▸ hhdr.ptr_eq (by decide) (by decide) rfl
  have hpDR5 : x5.mem (base + pDegHR) = aDegHR P base :=
    hm5 ▸ hhdr.ptr_eq (by decide) (by decide) rfl
  obtain ⟨x6, e6, m6, hrest6⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := pDegHL) (idxVal := u) (dst := rVal) (idx := rU) (x := x5)
    (by decide) (by decide) b5 ((rr5 rU (by decide) (by decide)).trans rv4)
    (by wram_omega) (hpDL5.symm ▸ by wram_omega)
  obtain ⟨b6, rv6, rr6⟩ := hrest6
  rw [hpDL5, hm5] at rv6
  obtain ⟨x7, e7, m7, hrest7⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := pDegHR) (idxVal := v) (dst := rVal2) (idx := rV) (x := x6)
    (by decide) (by decide) b6 ((rr6 rV (by decide) (by decide)).trans rv5)
    (by wram_omega) ((m6 ▸ hpDR5).symm ▸ by wram_omega)
  obtain ⟨b7, rv7, rr7⟩ := hrest7
  rw [m6, hpDR5, hm5] at rv7
  let x8 := x7.set rVal (x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v))
  have e8 : ExecWithin w (ram[ rVal ← rVal + rVal2 ] : Code .standard 48) x7 x8 1 := by
    refine WP.execWithin ?_
    have := hs.degHL_le ⟨u, hu_lt⟩
    have := hs.degHR_le ⟨v, hv_lt⟩
    wram_exec [(rr7 rVal (by decide) (by decide)).trans rv6, rv7,
      (by wram_omega : Fits w (x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v)))]
    rfl
  exact ⟨x8, fun hbr => (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq hbr))))).mono (by omega),
    m7.trans (m6.trans hm5), by wram_simp [x8, b7],
    (by wram_simp [x8] : x8.regs rU = x7.regs rU).trans
      ((rr7 rU (by decide) (by decide)).trans ((rr6 rU (by decide) (by decide)).trans
        ((rr5 rU (by decide) (by decide)).trans rv4))),
    (by wram_simp [x8] : x8.regs rV = x7.regs rV).trans
      ((rr7 rV (by decide) (by decide)).trans ((rr6 rV (by decide) (by decide)).trans rv5)),
    by wram_simp [x8], fun i h1' h2' h3' h4' h5' =>
      (by wram_simp [x8, h2'] : x8.regs i = x7.regs i).trans
        ((rr7 i h1' h3').trans ((rr6 i h1' h2').trans ((rr5 i h1' h5').trans (rr4 i h1' h4'))))⟩

/-- Transport the `inH` boolean, alive-inclusion, and `numH` cardinality fields of `SubgraphInv`
across equal edge arrays. -/
theorem subgraphInv_edge_eq {P : Params} {base : ℕ} {m1 m2 : ℕ → ℕ}
    (hs : SubgraphInv P base m2)
    (hnum : m1 (base + sNumH) = m2 (base + sNumH))
    (halive : ∀ k < P.maxEdges, m1 (aAlive P base + k) = m2 (aAlive P base + k))
    (hinH : ∀ k < P.maxEdges, m1 (aInH P base + k) = m2 (aInH P base + k)) :
    (∀ k : Fin P.maxEdges, m1 (aInH P base + k.val) = 0 ∨ m1 (aInH P base + k.val) = 1) ∧
      (∀ k : Fin P.maxEdges, m1 (aInH P base + k.val) = 1 → m1 (aAlive P base + k.val) = 1) ∧
      m1 (base + sNumH) = (Finset.univ.filter fun k : Fin P.maxEdges =>
        m1 (aInH P base + k.val) = 1).card := by
  refine ⟨fun k => ?_, fun k hk => ?_, ?_⟩
  · rw [hinH k.val k.isLt]
    exact hs.inH_bool k
  · rw [hinH k.val k.isLt] at hk
    rw [halive k.val k.isLt]
    exact hs.inH_alive k hk
  · rw [hnum, hs.numH_eq]
    exact congrArg Finset.card (Finset.filter_congr fun k _ => by rw [hinH k.val k.isLt])

private structure PopStackRes (w base flagPtr stackPtr lenSlot cap sB fB : ℕ) (dst : Fin 48)
    (x y : Data 48) : Prop where
  exec : ExecWithin w (popStackCode flagPtr stackPtr lenSlot dst) x y 18
  base_eq : y.regs rBase = base
  regs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ dst → y.regs i = x.regs i
  dst_lt : y.regs dst < cap
  len_eq : y.mem (base + lenSlot) = x.mem (base + lenSlot) - 1
  stack : StackInv cap (y.mem (base + lenSlot)) (fun i => y.mem (sB + i)) (fun u => y.mem (fB + u))
  frame : ∀ a, a ≠ base + lenSlot → a ≠ fB + y.regs dst → y.mem a = x.mem a

private theorem exec_popStackCode {w base flagPtr stackPtr lenSlot cap sB fB : ℕ} {dst : Fin 48}
    (hdst : dst ≠ rPtr ∧ dst ≠ rVal ∧ dst ≠ rBase ∧ dst ≠ rZero ∧ dst ≠ rOne)
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hlen_pos : 0 < x.mem (base + lenSlot))
    (hsB : x.mem (base + stackPtr) = sB) (hfB : x.mem (base + flagPtr) = fB)
    (hdisj_sf : ∀ a b, a < cap → b < cap → sB + a ≠ fB + b)
    (hdisj_len : ∀ a < cap, base + lenSlot ≠ sB + a ∧ base + lenSlot ≠ fB + a)
    (hdisj_ptrs : ∀ a < cap, base + flagPtr ≠ sB + a ∧ base + flagPtr ≠ fB + a ∧
      base + lenSlot ≠ base + flagPtr ∧ base + lenSlot ≠ base + stackPtr)
    (hs : StackInv cap (x.mem (base + lenSlot)) (fun i => x.mem (sB + i))
      (fun u => x.mem (fB + u)))
    (hfit_s : Fits w (base + flagPtr) ∧ Fits w (base + stackPtr) ∧ Fits w (base + lenSlot))
    (hfit_a : Fits w (fB + cap) ∧ Fits w (sB + cap)) :
    ∃ y : Data 48, PopStackRes w base flagPtr stackPtr lenSlot cap sB fB dst x y := by
  obtain ⟨hdst_p, -, hdst_b, hdst_0, -⟩ := hdst
  obtain ⟨hf_flag, hf_stack, hf_len⟩ := hfit_s
  set len' := x.mem (base + lenSlot) - 1 with hlen'_def
  have hlen'_lt : len' < x.mem (base + lenSlot) := by omega
  have hlen'_cap : len' < cap := lt_of_lt_of_le hlen'_lt hs.len_le
  set v := x.mem (sB + len') with hv_def
  have hv_lt : v < cap := (hs.mem_valid len' hlen'_lt).1
  obtain ⟨-, -, hlen_ne_flag, hlen_ne_stack⟩ := hdisj_ptrs v hv_lt
  obtain ⟨x1, e1, m1, hrest1⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := lenSlot) (dst := rVal) (by decide) hb hf_len
  obtain ⟨b1, rv1, rr1⟩ := hrest1
  have h1_1 : x1.regs rOne = 1 := (rr1 rOne (by decide) (by decide)).trans h1
  have e2 : ExecWithin w (ram[ rVal ← rVal - rOne ] : Code .standard 48) x1
      (x1.set rVal len') 1 := exec_subOne_step rv1 h1_1 (by fits)
  obtain ⟨x3, e3, rr3, ml3, fm3⟩ := exec_storeHdr_step (w := w) (base := base)
    (slot := lenSlot) (val := len') (src := rVal) (x := x1.set rVal len')
    (by decide) (by wram_simp [b1]) (by wram_simp) hf_len
  have b3 : x3.regs rBase = base := (rr3 rBase (by decide)).trans (by wram_simp [b1])
  rw [Data.set_mem, m1] at fm3
  have hps3 : x3.mem (base + stackPtr) = sB := (fm3 _ hlen_ne_stack.symm).trans hsB
  have hrv3 : x3.regs rVal = len' := (rr3 rVal (by decide)).trans (by wram_simp)
  obtain ⟨x4, e4, m4, hrest4⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := stackPtr) (idxVal := len') (dst := dst) (idx := rVal)
    hdst_b (by decide) b3 hrv3 hf_stack (hps3.symm ▸ by fits)
  obtain ⟨b4, rv4, rr4⟩ := hrest4
  rw [hps3, fm3 _ (hdisj_len len' hlen'_cap).1.symm] at rv4
  have hpf4 : x4.mem (base + flagPtr) = fB :=
    (congrFun m4 _).trans ((fm3 _ hlen_ne_flag.symm).trans hfB)
  have h0_4 : x4.regs rZero = 0 := (rr4 rZero (by decide) hdst_0.symm).trans
    ((rr3 rZero (by decide)).trans ((by wram_simp : (x1.set rVal len').regs rZero =
      x1.regs rZero).trans ((rr1 rZero (by decide) (by decide)).trans h0)))
  obtain ⟨y, e5, by_, hrest5⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := flagPtr) (idxVal := v) (val := 0) (idx := dst) (src := rZero)
    hdst_p (by decide) b4 rv4 h0_4 hf_flag (hpf4.symm ▸ by fits)
  obtain ⟨rry, mf5, fm5⟩ := hrest5
  rw [hpf4] at mf5 fm5
  have hfm : ∀ a, a ≠ base + lenSlot → a ≠ fB + v → y.mem a = x.mem a := fun a h1' h2' =>
    (fm5 a h2').trans ((congrFun m4 a).trans (fm3 a h1'))
  have hlen_y : y.mem (base + lenSlot) = len' :=
    (fm5 _ (hdisj_len v hv_lt).2).trans ((congrFun m4 _).trans ml3)
  have hst_y : StackInv cap (y.mem (base + lenSlot)) (fun i => y.mem (sB + i))
      (fun u => y.mem (fB + u)) := by
    rw [hlen_y]
    have hs_eq : ∀ i < cap, y.mem (sB + i) = x.mem (sB + i) := fun i hi =>
      hfm _ (hdisj_len i hi).1.symm (hdisj_sf i v hi hv_lt)
    exact {
      len_le := by omega
      mem_valid := fun i hi => by
        have hm := hs.mem_valid i (lt_trans hi hlen'_lt)
        have hne : x.mem (sB + i) ≠ v := fun heq =>
          absurd (hs.nodup i len' (lt_trans hi hlen'_lt) hlen'_lt heq) (by omega)
        rw [hs_eq i (lt_of_lt_of_le hi (by omega)), hfm _ (hdisj_len _ hm.1).2.symm (by omega)]
        exact hm
      nodup := fun i j hi hj => by
        rw [hs_eq i (lt_of_lt_of_le hi (by omega)), hs_eq j (lt_of_lt_of_le hj (by omega))]
        exact hs.nodup i j (lt_trans hi hlen'_lt) (lt_trans hj hlen'_lt)
      flag_iff := fun u hu => by
        by_cases huv : u = v
        · subst huv
          rw [mf5]
          exact ⟨Or.inl rfl, ⟨fun hc => by omega, fun ⟨i, hi, heq⟩ => by
            rw [hs_eq i (lt_of_lt_of_le hi (by omega))] at heq
            exact absurd (hs.nodup i len' (lt_trans hi hlen'_lt) hlen'_lt heq) (by omega)⟩⟩
        · rw [hfm _ (hdisj_len u hu).2.symm (by omega)]
          refine ⟨(hs.flag_iff u hu).1, (hs.flag_iff u hu).2.trans ⟨?_, ?_⟩⟩
          · rintro ⟨i, hi, heq⟩
            have hil : i ≠ len' := fun h' => huv (by rw [← heq, h'])
            exact ⟨i, by omega, (hs_eq i (lt_of_lt_of_le hi hs.len_le)).trans heq⟩
          · rintro ⟨i, hi, heq⟩
            rw [hs_eq i (lt_of_lt_of_le hi (by omega))] at heq
            exact ⟨i, lt_trans hi hlen'_lt, heq⟩
    }
  have hdst_y : y.regs dst = v := (rry dst hdst_p).trans rv4
  exact ⟨y, ⟨(e1.seq (e2.seq (e3.seq (e4.seq e5)))).mono (by omega), by_,
    fun i h1' h2' h3' => (rry i h1').trans ((rr4 i h1' h3').trans ((rr3 i h1').trans
      ((by wram_simp [h2'] : (x1.set rVal len').regs i = x1.regs i).trans (rr1 i h1' h2')))),
    hdst_y.symm ▸ hv_lt, hlen_y, hst_y, fun a h1' h2' => hfm a h1' (hdst_y ▸ h2')⟩⟩

private theorem memPotMaint_stackPop {P : Params} {base v : ℕ} (isOv isLeft : Bool)
    {m1 m2 : ℕ → ℕ} (hv : v < if isLeft then P.nL else P.nR)
    (hpos : 0 < m2 (base + stackLenSlot isOv isLeft))
    (hlen : m1 (base + stackLenSlot isOv isLeft) = m2 (base + stackLenSlot isOv isLeft) - 1)
    (fm : ∀ a, a ≠ base + stackLenSlot isOv isLeft → a ≠ stackFlagBase P base isOv isLeft + v →
      m1 a = m2 a) :
    memPotMaint P base m1 + (if isOv then P.cOv else 80) = memPotMaint P base m2 := by
  have hkeep : ∀ a, (a = base + sNumG ∨ a = base + sNumH ∨
      (aDegHL P base ≤ a ∧ a < aActL P base) ∨ (aDegHR P base ≤ a ∧ a < aActR P base)) →
      m1 a = m2 a := fun a ha =>
    fm a (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> wram_omega)
      (by cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> wram_omega)
  unfold memPotMaint
  rw [hkeep (base + sNumG) (by wram_omega), hkeep (base + sNumH) (by wram_omega)]
  have hEq (arr cap : ℕ)
      (hrng : aDegHL P base ≤ arr ∧ arr + cap ≤ aActL P base ∨
        aDegHR P base ≤ arr ∧ arr + cap ≤ aActR P base) (i : Fin cap) :
      m1 (arr + i.val) = m2 (arr + i.val) :=
    hkeep (arr + i.val) (by
      have := i.isLt
      wram_omega)
  simp only [hEq (aDegHL P base) P.nL (by wram_omega), hEq (aDegHR P base) P.nR (by wram_omega),
    hEq (aScanDegL P base) P.nL (by wram_omega), hEq (aScanDegR P base) P.nR (by wram_omega)]
  cases isOv <;> cases isLeft <;>
    simp only [stackLenSlot, stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv hpos hlen fm ⊢
  · rw [fm (base + sOvLLen) (by wram_omega) (by wram_omega),
      fm (base + sOvRLen) (by wram_omega) (by wram_omega),
      fm (base + sScLLen) (by wram_omega) (by wram_omega), hlen]
    omega
  · rw [fm (base + sOvLLen) (by wram_omega) (by wram_omega),
      fm (base + sOvRLen) (by wram_omega) (by wram_omega),
      fm (base + sScRLen) (by wram_omega) (by wram_omega), hlen]
    omega
  · rw [fm (base + sOvLLen) (by wram_omega) (by wram_omega),
      fm (base + sScLLen) (by wram_omega) (by wram_omega),
      fm (base + sScRLen) (by wram_omega) (by wram_omega), hlen]
    have : P.cOv * (m2 (base + sOvLLen) + (m2 (base + sOvRLen) - 1)) + P.cOv =
        P.cOv * (m2 (base + sOvLLen) + m2 (base + sOvRLen)) := by
      rw [← Nat.mul_add_one, show (m2 (base + sOvLLen) + (m2 (base + sOvRLen) - 1)) + 1 =
        m2 (base + sOvLLen) + m2 (base + sOvRLen) by omega]
    omega
  · rw [fm (base + sOvRLen) (by wram_omega) (by wram_omega),
      fm (base + sScLLen) (by wram_omega) (by wram_omega),
      fm (base + sScRLen) (by wram_omega) (by wram_omega), hlen]
    have : P.cOv * ((m2 (base + sOvLLen) - 1) + m2 (base + sOvRLen)) + P.cOv =
        P.cOv * (m2 (base + sOvLLen) + m2 (base + sOvRLen)) := by
      rw [← Nat.mul_add_one, show ((m2 (base + sOvLLen) - 1) + m2 (base + sOvRLen)) + 1 =
        m2 (base + sOvLLen) + m2 (base + sOvRLen) by omega]
    omega

private theorem subgraphInv_stackPop {P : Params} {base v : ℕ} (isOv isLeft : Bool)
    {m1 m2 : ℕ → ℕ} (hp : PoolInv P base m2) (hs : SubgraphInv P base m2)
    (hv : v < if isLeft then P.nL else P.nR)
    (fm : ∀ a, a ≠ base + stackLenSlot isOv isLeft → a ≠ stackFlagBase P base isOv isLeft + v →
      m1 a = m2 a)
    (hst : StackInv (if isLeft then P.nL else P.nR) (m1 (base + stackLenSlot isOv isLeft))
      (fun i => m1 ((if isOv then (if isLeft then aOvStackL P base else aOvStackR P base)
        else (if isLeft then aScStackL P base else aScStackR P base)) + i))
      (fun u => m1 (stackFlagBase P base isOv isLeft + u))) :
    SubgraphInv P base m1 := by
  have hneq : ∀ a, (a < base + sOvLLen ∨ (aUEnd P base ≤ a ∧ a < aOvStackL P base) ∨
      (aRightBase P base ≤ a ∧ a < aOvStackR P base) ∨
      (aAdjHL P base ≤ a ∧ a < aHK P base)) → m1 a = m2 a := fun a ha =>
    fm a (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> wram_omega)
      (by cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> wram_omega)
  obtain ⟨hinB, hinA, hnumE⟩ := subgraphInv_edge_eq hs (hneq _ (by wram_omega))
    (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega))
  obtain ⟨_, _, _, _⟩ :=
    And.intro hs.ovLLen_le (And.intro hs.ovRLen_le (And.intro hs.scLLen_le hs.scRLen_le))
  refine SubgraphInv.of_parts hinB hinA hnumE
    (AdjSideInv.of_eq (cap := P.nL) (hs.adjSide true hp) (fun _ _ => hneq _ (by wram_omega))
      (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega))
      (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega))
      (fun _ _ => hneq _ (by wram_omega)))
    (AdjSideInv.of_eq (cap := P.nR) (hs.adjSide false hp) (fun _ _ => hneq _ (by wram_omega))
      (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega))
      (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega))
      (fun _ _ => hneq _ (by wram_omega)))
    (hs.actLeft.of_eq (hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega [hs.actLCnt_le]))
      (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega)))
    (hs.actRight.of_eq (hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega [hs.actRCnt_le]))
      (fun _ _ => hneq _ (by wram_omega)) (fun _ _ => hneq _ (by wram_omega)))
    ?_ ?_ ?_ ?_
  all_goals
    cases isOv <;> cases isLeft <;>
      simp only [stackLenSlot, stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv fm hst ⊢
    all_goals first
      | exact hst
      | exact StackInv.of_eq
          (by first | exact hs.ovLStack | exact hs.ovRStack | exact hs.scLStack | exact hs.scRStack)
          (fm _ (by wram_omega) (by wram_omega))
          (fun _ _ => fm _ (by wram_omega) (by wram_omega))
          (fun _ _ => fm _ (by wram_omega) (by wram_omega))

private theorem stackPop_keep_edge {P : Params} {base v : ℕ} (isOv isLeft : Bool)
    {m1 m2 : ℕ → ℕ} (hv : v < if isLeft then P.nL else P.nR)
    (fm : ∀ a, a ≠ base + stackLenSlot isOv isLeft → a ≠ stackFlagBase P base isOv isLeft + v →
      m1 a = m2 a)
    {a : ℕ} (ha : (aUEnd P base ≤ a ∧ a < aPrevL P base) ∨
      (aDegHL P base ≤ a ∧ a < aActL P base) ∨ (aDegHR P base ≤ a ∧ a < aActR P base)) :
    m1 a = m2 a :=
  fm a (by cases isOv <;> cases isLeft <;> dsimp only [stackLenSlot] <;> wram_omega)
    (by
      cases isOv <;> cases isLeft <;>
        simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv ⊢ <;> wram_omega)

private theorem edcs_l2_scan_stackPop {P : Params} {base v : ℕ} (isOv isLeft : Bool)
    {m1 m2 : ℕ → ℕ} (hp : PoolInv P base m2) (hmaint : EDCSMaintInv P base m2)
    (hv : v < if isLeft then P.nL else P.nR)
    (fm : ∀ a, a ≠ base + stackLenSlot isOv isLeft → a ≠ stackFlagBase P base isOv isLeft + v →
      m1 a = m2 a) :
    ∀ h : Fin P.maxEdges, m1 (aAlive P base + h.val) = 1 → m1 (aInH P base + h.val) = 0 →
      P.betaScan ≤ m1 (aScanDegL P base + m1 (aUEnd P base + h.val)) +
        m1 (aScanDegR P base + m1 (aVEnd P base + h.val)) := by
  intro h hal hin
  have hkeep := fun a ha => stackPop_keep_edge isOv isLeft hv fm (a := a) ha
  have hh := h.isLt
  have hal' : m2 (aAlive P base + h.val) = 1 := by rwa [hkeep _ (by wram_omega)] at hal
  have hin' : m2 (aInH P base + h.val) = 0 := by rwa [hkeep _ (by wram_omega)] at hin
  have hu0 : m2 (aUEnd P base + h.val) < P.nL := (hp.ends_lt h hal').1
  have hv0 : m2 (aVEnd P base + h.val) < P.nR := (hp.ends_lt h hal').2
  rw [hkeep (aUEnd P base + h.val) (by wram_omega), hkeep (aVEnd P base + h.val) (by wram_omega),
    hkeep (aScanDegL P base + _) (by wram_omega), hkeep (aScanDegR P base + _) (by wram_omega)]
  exact hmaint.l2_scan h hal' hin'

/-- Extract pre-pop endpoint bounds and `p1_queued` witness for an overfull edge after a stack pop.
-/
private theorem edcs_p1_prep_stackPop {P : Params} {base v : ℕ} (isOv isLeft : Bool)
    {m1 m2 : ℕ → ℕ} (hp : PoolInv P base m2) (hmaint : EDCSMaintInv P base m2)
    (hv : v < if isLeft then P.nL else P.nR)
    (fm : ∀ a, a ≠ base + stackLenSlot isOv isLeft → a ≠ stackFlagBase P base isOv isLeft + v →
      m1 a = m2 a)
    (h : Fin P.maxEdges) (hal : m1 (aAlive P base + h.val) = 1)
    (hin : m1 (aInH P base + h.val) = 1)
    (hgt : P.beta < m1 (aDegHL P base + m1 (aUEnd P base + h.val)) +
      m1 (aDegHR P base + m1 (aVEnd P base + h.val))) :
    m1 (aUEnd P base + h.val) = m2 (aUEnd P base + h.val) ∧
    m1 (aVEnd P base + h.val) = m2 (aVEnd P base + h.val) ∧
    m2 (aUEnd P base + h.val) < P.nL ∧
    m2 (aVEnd P base + h.val) < P.nR ∧
    (m2 (aInOvL P base + m2 (aUEnd P base + h.val)) = 1 ∨
      m2 (aInOvR P base + m2 (aVEnd P base + h.val)) = 1) := by
  have hkeep := fun a ha => stackPop_keep_edge isOv isLeft hv fm (a := a) ha
  have hh := h.isLt
  have hal' : m2 (aAlive P base + h.val) = 1 := by rwa [hkeep _ (by wram_omega)] at hal
  have hin' : m2 (aInH P base + h.val) = 1 := by rwa [hkeep _ (by wram_omega)] at hin
  have hu' : m1 (aUEnd P base + h.val) = m2 (aUEnd P base + h.val) := hkeep _ (by wram_omega)
  have hv' : m1 (aVEnd P base + h.val) = m2 (aVEnd P base + h.val) := hkeep _ (by wram_omega)
  have hu0 : m2 (aUEnd P base + h.val) < P.nL := (hp.ends_lt h hal').1
  have hv0 : m2 (aVEnd P base + h.val) < P.nR := (hp.ends_lt h hal').2
  rw [hu', hv', hkeep (aDegHL P base + _) (by wram_omega),
    hkeep (aDegHR P base + _) (by wram_omega)] at hgt
  exact ⟨hu', hv', hu0, hv0, hmaint.p1_queued h hal' hin' hgt⟩

/-- Pop one vertex into `rTmp2` from any of the four EDCS work stacks while preserving
`MaintRegs`, `MaintFrame`, `SubgraphInv`, `p1_queued` (up to the popped overfull vertex),
`l1_queued` (for all unpopped vertices), and `l2_scan`, and dropping `memPotMaint` by `P.cOv`
(for overfull stacks) or `80` (for lazy-scan stacks). -/
theorem exec_edcs_popWorkStack (isOv isLeft : Bool) {P : Params} {w base : ℕ}
    (hw : Fits w (P.wordBound base)) {x : Data 48}
    (hregs : MaintRegs P base x)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hmaint : EDCSMaintInv P base x.mem)
    (hpos : 0 < x.mem (base + stackLenSlot isOv isLeft)) :
    ∃ x1 : Data 48,
      ExecWithin w (popWorkStackCode isOv isLeft) x x1 18 ∧
      MaintRegs P base x1 ∧
      x1.regs rTmp2 < (if isLeft then P.nL else P.nR) ∧
      MaintFrame P base x.mem x1.mem ∧
      SubgraphInv P base x1.mem ∧
      memPotMaint P base x1.mem + (if isOv then P.cOv else 80) = memPotMaint P base x.mem ∧
      (∀ h : Fin P.maxEdges, x1.mem (aAlive P base + h.val) = 1 →
        x1.mem (aInH P base + h.val) = 1 →
        P.beta < x1.mem (aDegHL P base + x1.mem (aUEnd P base + h.val)) +
          x1.mem (aDegHR P base + x1.mem (aVEnd P base + h.val)) →
        x1.mem (aInOvL P base + x1.mem (aUEnd P base + h.val)) = 1 ∨
        x1.mem (aInOvR P base + x1.mem (aVEnd P base + h.val)) = 1 ∨
        (isOv = true ∧
          x1.mem ((if isLeft then aUEnd P base else aVEnd P base) + h.val) = x1.regs rTmp2)) ∧
      (∀ (sideLeft : Bool) (u : Fin (if sideLeft then P.nL else P.nR)),
        (isOv = false → isLeft = sideLeft → u.val ≠ x1.regs rTmp2) →
        P.gamma < x1.mem ((if sideLeft then aScanDegL P base else aScanDegR P base) + u.val) -
          x1.mem ((if sideLeft then aDegHL P base else aDegHR P base) + u.val) →
        x1.mem ((if sideLeft then aInScL P base else aInScR P base) + u.val) = 1) ∧
      (∀ h : Fin P.maxEdges, x1.mem (aAlive P base + h.val) = 1 →
        x1.mem (aInH P base + h.val) = 0 →
        P.betaScan ≤ x1.mem (aScanDegL P base + x1.mem (aUEnd P base + h.val)) +
          x1.mem (aScanDegR P base + x1.mem (aVEnd P base + h.val))) := by
  obtain ⟨hsf, hlen_d, hptrs⟩ := edcs_workStack_disj isOv isLeft P base
  have hfk := fits_aHK hw
  have hlen_eq : stackLenSlot isOv isLeft = if isOv then (if isLeft then sOvLLen else sOvRLen)
      else (if isLeft then sScLLen else sScRLen) := by cases isOv <;> cases isLeft <;> rfl
  have hflag_eq : stackFlagBase P base isOv isLeft =
      if isOv then (if isLeft then aInOvL P base else aInOvR P base)
      else (if isLeft then aInScL P base else aInScR P base) := by
    cases isOv <;> cases isLeft <;> rfl
  obtain ⟨x1, sp⟩ := exec_popStackCode (w := w) (base := base)
    (flagPtr := if isOv then (if isLeft then pInOvL else pInOvR)
      else (if isLeft then pInScL else pInScR))
    (stackPtr := if isOv then (if isLeft then pOvStackL else pOvStackR)
      else (if isLeft then pScStackL else pScStackR))
    (lenSlot := if isOv then (if isLeft then sOvLLen else sOvRLen)
      else (if isLeft then sScLLen else sScRLen))
    (cap := if isLeft then P.nL else P.nR)
    (sB := if isOv then (if isLeft then aOvStackL P base else aOvStackR P base)
      else (if isLeft then aScStackL P base else aScStackR P base))
    (fB := if isOv then (if isLeft then aInOvL P base else aInOvR P base)
      else (if isLeft then aInScL P base else aInScR P base))
    (dst := rTmp2) (by decide) hregs.hb hregs.h0 hregs.h1 (hlen_eq ▸ hpos)
    (by cases isOv <;> cases isLeft <;> exact hhdr.ptr_eq (by decide) (by decide) rfl)
    (by cases isOv <;> cases isLeft <;> exact hhdr.ptr_eq (by decide) (by decide) rfl)
    hsf hlen_d
    (fun a ha => by
      obtain ⟨h1, -, h3, hrest⟩ := hptrs a ha
      obtain ⟨-, h5, h6⟩ := hrest
      exact ⟨h3, h1, h5, h6⟩)
    (by cases isOv <;> cases isLeft <;>
      first | exact hs.scRStack | exact hs.scLStack | exact hs.ovRStack | exact hs.ovLStack)
    ⟨fits_hdr hw (by cases isOv <;> cases isLeft <;> decide),
     fits_hdr hw (by cases isOv <;> cases isLeft <;> decide),
     fits_hdr hw (by cases isOv <;> cases isLeft <;> decide)⟩
    (by cases isOv <;> cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by wram_omega, by wram_omega⟩)
  have hv_lt := sp.dst_lt
  have fm1 : ∀ a, a ≠ base + stackLenSlot isOv isLeft →
      a ≠ stackFlagBase P base isOv isLeft + x1.regs rTmp2 → x1.mem a = x.mem a :=
    hlen_eq.symm ▸ hflag_eq.symm ▸ sp.frame
  have hmf1 : MaintFrame P base x.mem x1.mem := fun a ha =>
    sp.frame a (by cases isOv <;> cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        wram_omega)
      (by cases isOv <;> cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;>
        wram_omega)
  refine ⟨x1, show ExecWithin w (popStackCode _ _ (stackLenSlot isOv isLeft) rTmp2) x x1 18 from
      hlen_eq.symm ▸ sp.exec,
    hregs.of_eq sp.base_eq fun i hi => by
      rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact sp.regs _ (by decide) (by decide)
        (by decide),
    hv_lt, hmf1,
    subgraphInv_stackPop isOv isLeft hp hs hv_lt fm1 (hlen_eq.symm ▸ hflag_eq.symm ▸ sp.stack),
    memPotMaint_stackPop isOv isLeft hv_lt hpos (hlen_eq.symm ▸ sp.len_eq) fm1,
    fun h hal hin hgt => ?_, fun sideLeft u hne hu => ?_,
    edcs_l2_scan_stackPop isOv isLeft hp hmaint hv_lt fm1⟩
  · obtain ⟨hu', hv', hu0, hv0, hp1⟩ :=
      edcs_p1_prep_stackPop isOv isLeft hp hmaint hv_lt fm1 h hal hin hgt
    rw [hu', hv']
    rcases hp1 with hL | hR
    · by_cases hc : isOv = true ∧ isLeft = true ∧ x.mem (aUEnd P base + h.val) = x1.regs rTmp2
      · obtain ⟨rfl, rfl, heq⟩ := hc
        exact Or.inr (Or.inr ⟨rfl, hu'.trans heq⟩)
      · exact Or.inl ((fm1 (aInOvL P base + x.mem (aUEnd P base + h.val))
          (by cases isOv <;> cases isLeft <;> simp only [stackLenSlot] <;> wram_omega)
          (by cases isOv <;> cases isLeft <;>
            simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte, true_and] at hv_lt hc ⊢ <;>
            wram_omega)).symm ▸ hL)
    · by_cases hc : isOv = true ∧ isLeft = false ∧ x.mem (aVEnd P base + h.val) = x1.regs rTmp2
      · obtain ⟨rfl, rfl, heq⟩ := hc
        exact Or.inr (Or.inr ⟨rfl, hv'.trans heq⟩)
      · exact Or.inr (Or.inl ((fm1 (aInOvR P base + x.mem (aVEnd P base + h.val))
          (by cases isOv <;> cases isLeft <;> simp only [stackLenSlot] <;> wram_omega)
          (by cases isOv <;> cases isLeft <;>
            simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte, true_and] at hv_lt hc ⊢ <;>
            wram_omega)).symm ▸ hR))
  · have hu_lt := u.isLt
    have hkeep := fun a ha => stackPop_keep_edge isOv isLeft hv_lt fm1 (a := a) ha
    rw [hkeep _ (by cases sideLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu_lt ⊢ <;>
        wram_omega),
      hkeep _ (by cases sideLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hu_lt ⊢ <;>
        wram_omega)] at hu
    rw [fm1 _ (by cases isOv <;> cases isLeft <;> cases sideLeft <;>
        simp only [stackLenSlot, Bool.false_eq_true, ↓reduceIte] at hu_lt ⊢ <;> wram_omega)
      (by
        cases isOv <;> cases isLeft <;> cases sideLeft <;>
          simp only [stackFlagBase, Bool.false_eq_true, ↓reduceIte] at hv_lt hu_lt ⊢ <;>
          first | exact fun hc => hne rfl rfl (Nat.add_left_cancel hc) | wram_omega)]
    cases sideLeft <;> first | exact hmaint.l1_queuedR u hu | exact hmaint.l1_queuedL u hu

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
