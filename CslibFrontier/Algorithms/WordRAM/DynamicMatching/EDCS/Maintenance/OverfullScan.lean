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
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Maintenance.ScanStack

import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.StrideOmega

/-!
# Overfull-Vertex Queue Drain for Dynamic EDCS Maintenance

This module implements and verifies `overfullScanSideCode`, which pops a vertex from `ovStackL` or
`ovStackR` and scans its incident `H`-adjacency list, removing every overfull edge
(`degH(u) + degH(v) > P.beta`) via `removeFromHCode` while restoring `EDCSMaintInv` and charging
the scan cost against `memPotMaint`.

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.overfullScanSideCode`: pops one vertex from
  `ovStackL` or `ovStackR` and removes all overfull incident `H`-edges.

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_overfullScanSideCode`: execution, frame,
  invariant restoration, and potential-drop certificate for `overfullScanSideCode`.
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

/-- Inner loop body of `overfullScanSideCode`: inspects `adjH[rTmp2 * betaScan + rIdx]`. -/
private def overfullScanBody (adjPtr : ℕ) : Code .standard 48 :=
  .seq (ram[ rVal ← rTmp2 * rBetaScan; rVal ← rVal + rIdx ])
    (.seq (loadArr rH adjPtr rVal)
      (.seq (ram[ rH ← rH - rOne ])
        (.seq (loadArr rU pUEnd rH)
          (.seq (loadArr rV pVEnd rH)
            (.seq (loadArr rVal pDegHL rU)
              (.seq (loadArr rVal2 pDegHR rV)
                (.seq (ram[ rVal ← rVal + rVal2 ])
                  (.branch (.lt rBeta rVal)
                    (.seq removeFromHCode (ram[ rLim ← rLim - rOne ]))
                    (ram[ rIdx ← rIdx + rOne ])))))))))

/-- Pop one vertex from `ovStackL/R` and remove any overfull incident `H`-edges. -/
def overfullScanSideCode (isLeft : Bool) : Code .standard 48 :=
  let (degPtr, adjPtr) := if isLeft then (pDegHL, pAdjHL) else (pDegHR, pAdjHR)
  .seq (popWorkStackCode true isLeft)
    (.seq (ram[ rIdx ← rZero ])
      (.seq (loadArr rLim degPtr rTmp2)
        (.loop (.lt rIdx rLim) (overfullScanBody adjPtr))))

private structure OverfullLoopInv (isLeft : Bool) (P : Params) (base xV idx : ℕ)
    (mem : ℕ → ℕ) : Prop where
  prefix_le : ∀ q < idx, ∀ h : Fin P.maxEdges,
    mem ((if isLeft then aAdjHL P base else aAdjHR P base) + xV * P.betaScan + q) = h.val + 1 →
    mem (aDegHL P base + mem (aUEnd P base + h.val)) +
      mem (aDegHR P base + mem (aVEnd P base + h.val)) ≤ P.beta
  p1 : ∀ h : Fin P.maxEdges, mem (aAlive P base + h.val) = 1 → mem (aInH P base + h.val) = 1 →
    P.beta < mem (aDegHL P base + mem (aUEnd P base + h.val)) +
      mem (aDegHR P base + mem (aVEnd P base + h.val)) →
    mem (aInOvL P base + mem (aUEnd P base + h.val)) = 1 ∨
      mem (aInOvR P base + mem (aVEnd P base + h.val)) = 1 ∨
      (mem ((if isLeft then aUEnd P base else aVEnd P base) + h.val) = xV ∧
        idx ≤ mem ((if isLeft then aPosHL P base else aPosHR P base) + h.val))
  l1L : ∀ u : Fin P.nL, P.gamma < mem (aScanDegL P base + u.val) - mem (aDegHL P base + u.val) →
    mem (aInScL P base + u.val) = 1
  l1R : ∀ v : Fin P.nR, P.gamma < mem (aScanDegR P base + v.val) - mem (aDegHR P base + v.val) →
    mem (aInScR P base + v.val) = 1
  l2 : ∀ h : Fin P.maxEdges, mem (aAlive P base + h.val) = 1 → mem (aInH P base + h.val) = 0 →
    P.betaScan ≤ mem (aScanDegL P base + mem (aUEnd P base + h.val)) +
      mem (aScanDegR P base + mem (aVEnd P base + h.val))

private structure OverfullStepInv (isLeft : Bool) (P : Params) (base xV : ℕ)
    (x₀ s : Data 48) : Prop where
  regs : MaintRegs P base s
  xV_eq : s.regs rTmp2 = xV
  lim_eq : s.regs rLim = s.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV)
  idx_le : s.regs rIdx ≤ s.regs rLim
  frame : MaintFrame P base x₀.mem s.mem
  sub : SubgraphInv P base s.mem
  inv : OverfullLoopInv isLeft P base xV (s.regs rIdx) s.mem

private structure OverfullLoopRes (isLeft : Bool) (P : Params) (w base : ℕ)
    (x₀ y : Data 48) (T : ℕ) : Prop where
  exec : ExecWithin w
    (.loop (.lt rIdx rLim) (overfullScanBody (if isLeft then pAdjHL else pAdjHR))) x₀ y T
  regs : MaintRegs P base y
  frame : MaintFrame P base x₀.mem y.mem
  sub : SubgraphInv P base y.mem
  maint : EDCSMaintInv P base y.mem
  pot : T + memPotMaint P base y.mem ≤
    35 * (x₀.regs rLim - x₀.regs rIdx) + 2 + memPotMaint P base x₀.mem

private theorem subgraphInv_adj_side (isLeft : Bool) {P : Params} {base xV q : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) (hxV : xV < if isLeft then P.nL else P.nR)
    (hq : q < mem ((if isLeft then aDegHL P base else aDegHR P base) + xV)) :
    ∃ h : Fin P.maxEdges,
      mem ((if isLeft then aAdjHL P base else aAdjHR P base) + xV * P.betaScan + q) = h.val + 1 ∧
      mem (aInH P base + h.val) = 1 ∧
      mem ((if isLeft then aUEnd P base else aVEnd P base) + h.val) = xV ∧
      mem ((if isLeft then aPosHL P base else aPosHR P base) + h.val) = q := by
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxV hq ⊢
  · exact hs.adjHR_valid ⟨xV, hxV⟩ q hq
  · exact hs.adjHL_valid ⟨xV, hxV⟩ q hq

private theorem subgraphInv_pos_adj_side (isLeft : Bool) {P : Params} {base xV : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) (k : Fin P.maxEdges) (hin : mem (aInH P base + k.val) = 1)
    (hend : mem ((if isLeft then aUEnd P base else aVEnd P base) + k.val) = xV) :
    mem ((if isLeft then aPosHL P base else aPosHR P base) + k.val) <
        mem ((if isLeft then aDegHL P base else aDegHR P base) + xV) ∧
      mem ((if isLeft then aAdjHL P base else aAdjHR P base) + xV * P.betaScan +
        mem ((if isLeft then aPosHL P base else aPosHR P base) + k.val)) = k.val + 1 := by
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hend ⊢
  · have hpv := hs.posHR_valid k hin
    rwa [hend] at hpv
  · have hpv := hs.posHL_valid k hin
    rwa [hend] at hpv

private theorem subgraphInv_deg_side (isLeft : Bool) {P : Params} {base xV : ℕ} {mem : ℕ → ℕ}
    (hs : SubgraphInv P base mem) (hxV : xV < if isLeft then P.nL else P.nR) :
    mem ((if isLeft then aDegHL P base else aDegHR P base) + xV) ≤ P.betaScan := by
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxV ⊢
  · exact hs.degHR_le ⟨xV, hxV⟩
  · exact hs.degHL_le ⟨xV, hxV⟩

private theorem exec_overfullScanLoop {isLeft : Bool} {P : Params} {w base xV : ℕ}
    (hw : Fits w (P.wordBound base)) (hxV_lt : xV < if isLeft then P.nL else P.nR)
    {x₀ : Data 48} (hregs₀ : MaintRegs P base x₀) (hxV₀ : x₀.regs rTmp2 = xV)
    (hlim₀ : x₀.regs rLim = x₀.mem ((if isLeft then aDegHL P base else aDegHR P base) + xV))
    (hle₀ : x₀.regs rIdx ≤ x₀.regs rLim)
    (hhdr₀ : HdrInv P base x₀.mem) (hp₀ : PoolInv P base x₀.mem) (hs₀ : SubgraphInv P base x₀.mem)
    (hinv₀ : OverfullLoopInv isLeft P base xV (x₀.regs rIdx) x₀.mem) :
    ∃ y T, OverfullLoopRes isLeft P w base x₀ y T := by
  have hfk := fits_aHK hw
  have hbeta := P.hBeta
  let I : Data 48 → Prop := OverfullStepInv isLeft P base xV x₀
  let Φ : Data 48 → ℕ := fun s => 35 * (s.regs rLim - s.regs rIdx) + memPotMaint P base s.mem
  have hbody : ∀ x, I x → (Cond.lt rIdx rLim).Holds x →
      ∃ y T, ExecWithin w (overfullScanBody (if isLeft then pAdjHL else pAdjHR)) x y T ∧
        I y ∧ T + 2 + Φ y ≤ Φ x := by
    intro x hx hc_loop
    have hhdr := hx.frame.hdr hhdr₀
    have hp := hx.frame.pool hp₀
    rw [Cond.holds_lt] at hc_loop
    set idx := x.regs rIdx with hidx_def
    have hd := hx.lim_eq ▸ hc_loop
    have hdeg_le := subgraphInv_deg_side isLeft hx.sub hxV_lt
    have hslot_lt : xV * P.betaScan + idx < (if isLeft then P.nL else P.nR) * P.betaScan := by
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hxV_lt ⊢ <;> stride_omega
    obtain ⟨hEdge, hadj_eq, hin_h, hend_h, hpos_h⟩ := subgraphInv_adj_side isLeft hx.sub hxV_lt hd
    have hal_h : x.mem (aAlive P base + hEdge.val) = 1 := hx.sub.inH_alive hEdge hin_h
    set u := x.mem (aUEnd P base + hEdge.val) with hu_def
    set v := x.mem (aVEnd P base + hEdge.val) with hv_def
    obtain ⟨hu_lt, hv_lt⟩ := hp.ends_lt hEdge hal_h
    let x1 := (x.set rVal (xV * P.betaScan)).set rVal (xV * P.betaScan + idx)
    have hslot_fit : Fits w ((if isLeft then aAdjHL P base else aAdjHR P base) +
        (xV * P.betaScan + idx)) := by
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hslot_lt ⊢ <;> wram_omega
    have e1 := exec_mulAdd_step (w := w) (dst1 := rVal) (dst2 := rVal)
      hx.xV_eq hx.regs.hbs hidx_def.symm (by decide) (by fits)
    have hpadj : x1.mem (base + if isLeft then pAdjHL else pAdjHR) =
        if isLeft then aAdjHL P base else aAdjHR P base := by
      cases isLeft <;> exact hhdr.ptr_eq (by decide) (by decide) rfl
    obtain ⟨x2, e2, m2, hrest2⟩ := exec_loadArr_step (w := w) (base := base)
      (ptrSlot := if isLeft then pAdjHL else pAdjHR) (idxVal := xV * P.betaScan + idx)
      (dst := rH) (idx := rVal) (x := x1) (by decide) (by decide) (by wram_simp [x1, hx.regs.hb])
      (by wram_simp [x1]) (fits_hdr hw (by cases isLeft <;> decide)) (hpadj.symm ▸ hslot_fit)
    obtain ⟨b2, rv2, rr2⟩ := hrest2
    rw [hpadj, ← Nat.add_assoc] at rv2
    let x3 := x2.set rH hEdge.val
    have e3 := exec_subOne_step (w := w) (dst := rH) (rv2.trans hadj_eq)
      ((rr2 rOne (by decide) (by decide)).trans (by wram_simp [x1, hx.regs.h1]))
      (by wram_omega [hEdge.isLt])
    obtain ⟨x8, he_lds, hm8', b8, hrest8⟩ :=
      exec_loadDegSum_step hw (x := x3) (by wram_simp [x3, b2]) (by wram_simp [x3])
        (m2 ▸ hhdr) (m2 ▸ hp) (m2 ▸ hx.sub) hEdge.isLt (m2 ▸ hal_h)
    obtain ⟨hu8, hv8, hrVal8, hrr8'⟩ := hrest8
    have hm8 : x8.mem = x.mem := hm8'.trans m2
    rw [show x3.mem = x.mem from m2] at hu8 hv8 hrVal8
    have hr8 (i : Fin 48) (h1' : i ≠ rPtr := by decide) (h2' : i ≠ rVal := by decide)
        (h3' : i ≠ rVal2 := by decide) (h4' : i ≠ rH := by decide) (h5' : i ≠ rU := by decide)
        (h6' : i ≠ rV := by decide) : x8.regs i = x.regs i := by
      rw [hrr8' i h1' h2' h3' h5' h6', show x3.regs i = x2.regs i by wram_simp [x3, h4'],
        rr2 i h1' h4']
      wram_simp [x1, h2']
    by_cases hgt : P.beta < x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v)
    · have hc_br : (Cond.lt rBeta rVal).Holds x8 := by
        rwa [Cond.holds_lt, hr8 rBeta, hx.regs.hbt, hrVal8]
      have hrem := exec_removeFromHCode (u := u) (v := v) hw b8 ((hr8 rZero).trans hx.regs.h0)
        ((hr8 rOne).trans hx.regs.h1)
        ((hrr8' rH (by decide) (by decide) (by decide) (by decide) (by decide)).trans
          (by wram_simp [x3]))
        hu8 hv8 ((hr8 rBetaScan).trans hx.regs.hbs) ((hr8 rGamma).trans hx.regs.hg)
        (hm8 ▸ hhdr) (hm8 ▸ hp) (hm8 ▸ hx.sub) hEdge.isLt (hm8 ▸ hin_h) (hm8 ▸ rfl) (hm8 ▸ rfl)
      rw [hm8] at hrem
      obtain ⟨x9, e9, b9, rr9, r1⟩ := hrem
      obtain ⟨hmf9, hsub9, hin0_9, hinOth9, r2⟩ := r1
      obtain ⟨-, -, hdu9, hdv9, r3⟩ := r2
      obtain ⟨hdLO9, hdRO9, hscL9, hscR9, r4⟩ := r3
      obtain ⟨hovL9, hovR9, hscLu9, hscRv9, r5⟩ := r4
      obtain ⟨hscLm9, hscRm9, hpot9, r6⟩ := r5
      obtain ⟨-, -, hadjL9, hadjR9⟩ := r6
      have hr9 (i : Fin 48) (h1' : i ≠ rPtr := by decide) (h2' : i ≠ rVal := by decide)
          (h3' : i ≠ rVal2 := by decide) (h4' : i ≠ rVal3 := by decide)
          (h5' : i ≠ rVal4 := by decide) (h6' : i ≠ rTmp1 := by decide) (h7' : i ≠ rH := by decide)
          (h8' : i ≠ rU := by decide) (h9' : i ≠ rV := by decide) : x9.regs i = x.regs i :=
        (rr9 i h1' h2' h3' h4' h5' h6').trans (hr8 i h1' h2' h3' h7' h8' h9')
      let x10 := x9.set rLim (x.regs rLim - 1)
      have e10 := exec_subOne_step (w := w) (dst := rLim) (hr9 rLim)
        ((hr9 rOne).trans hx.regs.h1) (by wram_omega [hx.lim_eq])
      have hdegL_le u' (hu' : u' < P.nL) :=
        if h' : u' = u then (h' ▸ hdu9).trans_le (Nat.sub_le _ _) else (hdLO9 u' hu' h').le
      have hdegR_le v' (hv' : v' < P.nR) :=
        if h' : v' = v then (h' ▸ hdv9).trans_le (Nat.sub_le _ _) else (hdRO9 v' hv' h').le
      have hclause1 q (hq : q < idx) (k : Fin P.maxEdges)
          (hk : x9.mem ((if isLeft then aAdjHL P base else aAdjHR P base) + xV * P.betaScan + q) =
            k.val + 1) :
          x9.mem (aDegHL P base + x9.mem (aUEnd P base + k.val)) +
            x9.mem (aDegHR P base + x9.mem (aVEnd P base + k.val)) ≤ P.beta := by
        have hq_eq : x9.mem ((if isLeft then aAdjHL P base else aAdjHR P base) + xV * P.betaScan +
            q) = x.mem ((if isLeft then aAdjHL P base else aAdjHR P base) + xV * P.betaScan + q) :=
          by cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hend_h hpos_h ⊢ <;>
             simpa only [← hend_h, Nat.add_assoc] using
               (by first | exact hadjR9 q (by omega) | exact hadjL9 q (by omega))
        obtain ⟨k', h1', h2', -, -⟩ := subgraphInv_adj_side isLeft hx.sub hxV_lt (lt_trans hq hd)
        have hal_k := (Fin.ext (by omega) : k = k') ▸ hx.sub.inH_alive k' h2'
        obtain ⟨-, hku, hkv⟩ := hmf9.keep_edge k.isLt
        exact hku ▸ hkv ▸ le_trans (Nat.add_le_add (hdegL_le _ (hp.ends_lt k hal_k).1)
          (hdegR_le _ (hp.ends_lt k hal_k).2)) (hx.inv.prefix_le q hq k (hq_eq ▸ hk))
      have hinv10 : OverfullLoopInv isLeft P base xV idx x9.mem := by
        refine ⟨hclause1, fun k hal_k hin_k hgt_k => ?_,
          fun u' hgt' => if h' : u'.val = u then h' ▸ hscLu9 (h' ▸ hgt')
            else hscLm9 u'.val u'.isLt
              (hx.inv.l1L u' (by rwa [hscL9 _ u'.isLt, hdLO9 _ u'.isLt h'] at hgt')),
          fun v' hgt' => if h' : v'.val = v then h' ▸ hscRv9 (h' ▸ hgt')
            else hscRm9 v'.val v'.isLt
              (hx.inv.l1R v' (by rwa [hscR9 _ v'.isLt, hdRO9 _ v'.isLt h'] at hgt')),
          fun k hal_k hin0_k => ?_⟩
        · obtain ⟨hal_eq, hku, hkv⟩ := hmf9.keep_edge k.isLt
          have hal_old := hal_eq.symm.trans hal_k
          have hne_h : k.val ≠ hEdge.val :=
            fun heq => Nat.zero_ne_one (hin0_9.symm.trans (heq ▸ hin_k))
          have hgt_old := lt_of_lt_of_le (hku ▸ hkv ▸ hgt_k)
            (Nat.add_le_add (hdegL_le _ (hp.ends_lt k hal_old).1)
              (hdegR_le _ (hp.ends_lt k hal_old).2))
          rcases hx.inv.p1 k hal_old (hinOth9 k.val k.isLt hne_h ▸ hin_k) hgt_old with
            hL | hR | ⟨hend_k, _⟩
          · exact Or.inl (hku ▸ hovL9 _ (hp.ends_lt k hal_old).1 ▸ hL)
          · exact Or.inr (Or.inl (hkv ▸ hovR9 _ (hp.ends_lt k hal_old).2 ▸ hR))
          · have hend_k9 : x9.mem ((if isLeft then aUEnd P base else aVEnd P base) + k.val) = xV :=
              by cases isLeft <;> simpa [hku, hkv] using hend_k
            exact Or.inr (Or.inr ⟨hend_k9, not_lt.mp fun hlt_p => not_le.mpr hgt_k
              (hclause1 _ hlt_p k (subgraphInv_pos_adj_side isLeft hsub9 k hin_k hend_k9).2)⟩)
        · obtain ⟨hal_eq, hku, hkv⟩ := hmf9.keep_edge k.isLt
          have hal_old := hal_eq.symm.trans hal_k
          rw [hku, hkv, hscL9 _ (hp.ends_lt k hal_old).1, hscR9 _ (hp.ends_lt k hal_old).2]
          exact if hkh : k.val = hEdge.val then
            hkh ▸ hu_def ▸ hv_def ▸ le_trans
              (show P.betaScan ≤ x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v) by omega)
              (Nat.add_le_add (hx.sub.scanDegL_ge ⟨u, hu_lt⟩) (hx.sub.scanDegR_ge ⟨v, hv_lt⟩))
          else hx.inv.l2 k hal_old (hinOth9 k.val k.isLt hkh ▸ hin0_k)
      have := hpot9 hgt
      have hidx10 : x10.regs rIdx = idx := (by wram_simp [x10] : x10.regs rIdx = _).trans (hr9 rIdx)
      exact ⟨x10, 286, (e1.seq (e2.seq (e3.seq (he_lds ((e9.seq e10).branch_pos hc_br))))).mono
          (by omega),
        ⟨hx.regs.of_eq (by wram_simp [x10, b9]) fun i hi => by
          rcases hi with rfl | rfl | rfl | rfl | rfl <;>
            exact (by wram_simp [x10] : x10.regs _ = _).trans (hr9 _),
         (by wram_simp [x10] : x10.regs rTmp2 = _).trans ((hr9 rTmp2).trans hx.xV_eq),
         by
           rw [show x10.regs rLim = x.regs rLim - 1 by wram_simp [x10], hx.lim_eq]
           cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hend_h ⊢ <;>
             first | exact hend_h ▸ hdv9.symm | exact hend_h ▸ hdu9.symm,
         by
           wram_simp [x10, hidx10]
           omega, hx.frame.trans hmf9, hsub9, hidx10 ▸ hinv10⟩,
        by
          dsimp only [Φ, x10, Data.set_mem]
          rw [show (x9.set rLim (x.regs rLim - 1)).regs rLim = x.regs rLim - 1 by wram_simp, hidx10]
          omega⟩
    · let x9 := x8.set rIdx (idx + 1)
      have e9 := exec_addOne_step (w := w) (dst := rIdx) (hr8 rIdx)
        ((hr8 rOne).trans hx.regs.h1) (by wram_omega)
      have hinv9 : OverfullLoopInv isLeft P base xV (idx + 1) x.mem :=
        ⟨fun q hq k hk => by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hq) with hql | rfl
          · exact hx.inv.prefix_le q hql k hk
          · obtain rfl : k = hEdge := Fin.ext (by omega)
            rw [← hu_def, ← hv_def]
            omega,
         fun k hal_k hin_k hgt_k => (hx.inv.p1 k hal_k hin_k hgt_k).imp_right
           (Or.imp_right fun ⟨he, hpos_k⟩ => ⟨he, lt_of_le_of_ne hpos_k fun hpe => by
             have hk_adj := hpe.symm ▸ (subgraphInv_pos_adj_side isLeft hx.sub k hin_k he).2
             obtain rfl : k = hEdge := Fin.ext (Nat.succ.inj (hk_adj.symm.trans hadj_eq))
             rw [← hu_def, ← hv_def] at hgt_k
             omega⟩),
         hx.inv.l1L, hx.inv.l1R, hx.inv.l2⟩
      have hlim9 : x9.regs rLim = x.regs rLim :=
        (by wram_simp [x9] : x9.regs rLim = _).trans (hr8 rLim)
      have hidx9 : x9.regs rIdx = idx + 1 := by wram_simp [x9]
      exact ⟨x9, 32, (e1.seq (e2.seq (e3.seq (he_lds (e9.branch_neg
          (by rwa [Cond.holds_lt, hr8 rBeta, hx.regs.hbt, hrVal8])))))).mono (by omega),
        ⟨hx.regs.of_eq (by wram_simp [x9, b8]) fun i hi => by
          rcases hi with rfl | rfl | rfl | rfl | rfl <;>
            exact (by wram_simp [x9] : x9.regs _ = _).trans (hr8 _),
         (by wram_simp [x9] : x9.regs rTmp2 = _).trans ((hr8 rTmp2).trans hx.xV_eq),
         by rw [show x9.mem = x.mem from hm8, hlim9, hx.lim_eq], by omega,
         hm8.symm ▸ hx.frame, hm8 ▸ hx.sub, hidx9.symm ▸ hm8 ▸ hinv9⟩,
        by
          dsimp only [Φ, x9, Data.set_mem]
          rw [hm8, hlim9, hidx9]
          omega⟩
  obtain ⟨y, T, he_loop, hrest⟩ := ExecWithin.loop_potential_retain I Φ hbody
    ⟨hregs₀, hxV₀, hlim₀, hle₀, MaintFrame.refl, hs₀, hinv₀⟩
  obtain ⟨hy, hnc, hΦ⟩ := hrest
  rw [Cond.holds_lt] at hnc
  have := hy.lim_eq
  exact ⟨y, T, ⟨he_loop, hy.regs, hy.frame, hy.sub,
    ⟨fun h hal hin hgt => (hy.inv.p1 h hal hin hgt).imp_right fun hr =>
      hr.elim id fun ⟨he, _⟩ => by
        have := (subgraphInv_pos_adj_side isLeft hy.sub h hin he).1
        omega, hy.inv.l1L, hy.inv.l1R, hy.inv.l2⟩,
    by
      dsimp only [Φ] at hΦ
      omega⟩⟩

/-- Execution, frame, invariant restoration, and potential-drop certificate for
`overfullScanSideCode`. -/
theorem exec_overfullScanSideCode {isLeft : Bool} {P : Params} {w base : ℕ}
    (hw : Fits w (P.wordBound base)) {x : Data 48} (hregs : MaintRegs P base x)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hmaint : EDCSMaintInv P base x.mem)
    (hpos : 0 < x.mem (base + stackLenSlot true isLeft)) :
    ∃ y T, ExecWithin w (overfullScanSideCode isLeft) x y T ∧
      MaintRegs P base y ∧ MaintFrame P base x.mem y.mem ∧ SubgraphInv P base y.mem ∧
      EDCSMaintInv P base y.mem ∧
      T + 35 + memPotMaint P base y.mem ≤ memPotMaint P base x.mem := by
  have hfk := fits_aHK hw
  obtain ⟨x1, e1, hregs1, hv_lt, hrest1⟩ :=
    exec_edcs_popWorkStack true isLeft hw hregs hhdr hp hs hmaint hpos
  obtain ⟨hmf1, hsub1, hpot1, hrest2⟩ := hrest1
  obtain ⟨hp1, hl1, hl2⟩ := hrest2
  simp only [↓reduceIte] at hpot1
  have hinv1 : OverfullLoopInv isLeft P base (x1.regs rTmp2) 0 x1.mem :=
    ⟨fun _ hq => by omega,
     fun h hal hin hgt => (hp1 h hal hin hgt).imp_right
       (Or.imp_right fun ⟨_, he⟩ => ⟨he, by omega⟩),
     fun u hu => hl1 true u (by simp) hu, fun w' hw' => hl1 false w' (by simp) hw', hl2⟩
  let x2 := x1.set rIdx 0
  have e2 : ExecWithin w (ram[ rIdx ← rZero ] : Code .standard 48) x1 x2 1 := WP.execWithin (by
    wram_exec [hregs1.h0]
    rfl)
  have hhdr1 := hmf1.hdr hhdr
  have hpdeg : x2.mem (base + if isLeft then pDegHL else pDegHR) =
      if isLeft then aDegHL P base else aDegHR P base := by
    cases isLeft <;> exact hhdr1.ptr_eq (by decide) (by decide) rfl
  obtain ⟨x3, e3, m3, hrest3⟩ := exec_loadArr_step (w := w) (base := base)
    (ptrSlot := if isLeft then pDegHL else pDegHR) (idxVal := x1.regs rTmp2) (dst := rLim)
    (idx := rTmp2) (x := x2) (by decide) (by decide) (by wram_simp [x2, hregs1.hb])
    (by wram_simp [x2]) (fits_hdr hw (by cases isLeft <;> decide))
    (hpdeg.symm ▸ by cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hv_lt ⊢ <;>
      wram_omega)
  obtain ⟨b3, rv3, rr3⟩ := hrest3
  rw [hpdeg] at rv3
  have hdeg_le : x3.regs rLim ≤ P.betaScan := rv3 ▸ subgraphInv_deg_side isLeft hsub1 hv_lt
  have hr3 (i : Fin 48) (h1' : i ≠ rPtr := by decide) (h2' : i ≠ rLim := by decide)
      (h3' : i ≠ rIdx := by decide) : x3.regs i = x1.regs i :=
    (rr3 i h1' h2').trans (Function.update_of_ne h3' _ _)
  have hidx3 : x3.regs rIdx = 0 := (rr3 rIdx (by decide) (by decide)).trans (by wram_simp [x2])
  obtain ⟨y, T, s4⟩ := exec_overfullScanLoop (isLeft := isLeft) (xV := x1.regs rTmp2) hw hv_lt
    (hregs1.of_eq b3 fun i hi => by rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact hr3 _)
    (hr3 rTmp2) (m3.symm ▸ rv3) (hidx3.symm ▸ Nat.zero_le _)
    (m3 ▸ hhdr1) (m3 ▸ hmf1.pool hp) (m3 ▸ hsub1) (hidx3.symm ▸ m3 ▸ hinv1)
  have hpot4 : T + memPotMaint P base y.mem ≤
      35 * (x3.regs rLim - x3.regs rIdx) + 2 + memPotMaint P base x1.mem := m3 ▸ s4.pot
  have hcOv : P.cOv = 80 * P.betaScan + 90 := rfl
  refine ⟨y, 18 + (1 + (5 + T)), ?_, s4.regs, hmf1.trans (m3 ▸ s4.frame), s4.sub, s4.maint,
    by omega⟩
  cases isLeft <;> exact e1.seq (e2.seq (e3.seq s4.exec))

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
