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

import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Maintenance.OverfullScan
import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Maintenance.ScanGEdges
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Tactic.UpdateSimp

/-!
# Lazy-Scan EDCS Maintenance Subroutines on the Word RAM

This module assembles the outer lazy-scan Edge-Degree Constrained Subgraph (EDCS) maintenance loop
(`maintainCode`) on top of the modular Word-RAM maintenance subroutines and re-exports the edge
update surface (`MaintMod`, `MaintFrame`, `addToHCode`, `exec_addToHCode`, `removeFromHCode`,
`exec_removeFromHCode`) with exact integer potential accounting against `memPotMaint`.

## Submodules

* `EDCS.Maintenance.AdjH`: fixed-stride `H`-adjacency insertion/deletion and conditional lazy-scan
  queueing (`AdjSideInv`, `adjHAddSideCode`, `adjHRemSideCode`, `maybePushScCode`).
* `EDCS.Maintenance.EdgeUpdate`: `MaintMod`, `MaintFrame`, `addToHCode`, `removeFromHCode`, and
  their execution and potential certificates (`exec_addToHCode`, `exec_removeFromHCode`).
* `EDCS.Maintenance.ScanStack`: shared work-stack pop (`popWorkStackCode`), register bundle
  (`MaintRegs`), endpoint degree-sum load, and `EDCSMaintInv` transport across stack pops.
* `EDCS.Maintenance.OverfullScan`: overfull-vertex queue drain (`overfullScanSideCode`).
* `EDCS.Maintenance.ScanGEdges`: lazy `G`-incident edge scan (`scanGEdgesSideCode`).

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.maintainCode`: outer lazy-scan EDCS maintenance
  loop draining all four work stacks.

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_maintainCode`: termination, invariant
  restoration, empty-stack postcondition, and amortized potential bound for `maintainCode`.
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM

attribute [local wram_arith] Params.space Params.wordBound
  sOvLLen sOvRLen sScLLen sScRLen aLeftBase aRightBase aAdjHL aAdjHR aHK

/-- Compute `rWork := ovLLen + ovRLen + scLLen + scRLen` (`15` insts). -/
private def calcWorkCode : Code .standard 48 :=
  .seq (loadHdr rWork sOvLLen)
    (.seq (loadHdr rVal sOvRLen)
      (.seq (ram[ rWork ← rWork + rVal ])
        (.seq (loadHdr rVal sScLLen)
          (.seq (ram[ rWork ← rWork + rVal ])
            (.seq (loadHdr rVal sScRLen)
              (ram[ rWork ← rWork + rVal ]))))))

private def maintainBody : Code .standard 48 :=
  .seq (loadHdr rVal sOvLLen)
    (.seq (.branch (.lt rZero rVal) (overfullScanSideCode true)
      (.seq (loadHdr rVal sOvRLen)
        (.branch (.lt rZero rVal) (overfullScanSideCode false)
          (.seq (loadHdr rVal sScLLen)
            (.branch (.lt rZero rVal) (scanGEdgesSideCode true)
              (scanGEdgesSideCode false))))))
      calcWorkCode)

/-- Full lazy-scan EDCS maintenance loop draining all four work stacks. -/
def maintainCode : Code .standard 48 :=
  .seq (loadHdr rBeta sBeta)
    (.seq (loadHdr rBetaScan sBetaScan)
      (.seq (loadHdr rGamma sGamma)
        (.seq calcWorkCode
          (.loop (.lt rZero rWork) maintainBody))))

private theorem exec_calcWorkCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base) (hs : SubgraphInv P base x.mem) :
    ∃ y, ExecWithin w calcWorkCode x y 15 ∧ y.mem = x.mem ∧ y.regs rBase = base ∧
      y.regs rWork = x.mem (base + sOvLLen) + x.mem (base + sOvRLen) +
        x.mem (base + sScLLen) + x.mem (base + sScRLen) ∧
      ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rWork → y.regs i = x.regs i := by
  have h1 := hs.ovLLen_le
  have h2 := hs.ovRLen_le
  have h3 := hs.scLLen_le
  have h4 := hs.scRLen_le
  have hfk := fits_aHK hw
  have hfit_sum : Fits w (x.mem (base + sOvLLen) + x.mem (base + sOvRLen) +
      x.mem (base + sScLLen) + x.mem (base + sScRLen)) := by wram_omega
  have hadd (slot acc : ℕ) (s : Data 48) (hsb : s.regs rBase = base) (hsw : s.regs rWork = acc)
      (hsm : s.mem = x.mem) (hslot : slot < 64)
      (hfit_acc : Fits w (acc + x.mem (base + slot))) :
      ∃ s2, (ExecWithin w (.seq (loadHdr rVal slot) (ram[ rWork ← rWork + rVal ])) s s2 4 ∧
          ∀ {cTail z T}, ExecWithin w cTail s2 z T →
            ExecWithin w (.seq (loadHdr rVal slot) (.seq (ram[ rWork ← rWork + rVal ]) cTail))
              s z (4 + T)) ∧
        s2.mem = x.mem ∧ s2.regs rBase = base ∧ s2.regs rWork = acc + x.mem (base + slot) ∧
        ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rWork → s2.regs i = s.regs i := by
    obtain ⟨s1, e1, m1, hrest1⟩ :=
      exec_loadHdr_step (dst := rVal) (slot := slot) (by decide) hsb (fits_hdr hw hslot)
    obtain ⟨b1, rv1, rr1⟩ := hrest1
    have rv1' : s1.regs rVal = x.mem (base + slot) := rv1.trans (congrFun hsm _)
    have e2 : ExecWithin w (ram[ rWork ← rWork + rVal ] : Code .standard 48) s1
        (s1.set rWork (acc + x.mem (base + slot))) 1 := by
      refine WP.execWithin ?_
      have hrw : s1.regs rWork = acc := (rr1 rWork (by decide) (by decide)).trans hsw
      wram_exec [hrw, rv1', hfit_acc]
      rfl
    refine ⟨_, ⟨e1.seq e2, fun ht => (e1.seq (e2.seq ht)).mono (by omega)⟩, m1.trans hsm,
      by wram_simp [b1], by wram_simp, fun i h1' h2' h3' => ?_⟩
    simp only [Data.set]
    update_simp
    exact rr1 i h1' h2'
  obtain ⟨x1, e1, m1, hrest1⟩ :=
    exec_loadHdr_step (dst := rWork) (slot := sOvLLen) (by decide) hb (fits_hdr hw (by decide))
  obtain ⟨b1, rv1, rr1⟩ := hrest1
  obtain ⟨x3, ⟨_, es3⟩, m3, hrest3⟩ := hadd sOvRLen _ x1 b1 rv1 m1 (by decide) (by fits)
  obtain ⟨b3, wk3, rr3⟩ := hrest3
  obtain ⟨x5, ⟨_, es5⟩, m5, hrest5⟩ := hadd sScLLen _ x3 b3 wk3 m3 (by decide) (by fits)
  obtain ⟨b5, wk5, rr5⟩ := hrest5
  obtain ⟨x7, ⟨e7, _⟩, m7, hrest7⟩ := hadd sScRLen _ x5 b5 wk5 m5 (by decide) hfit_sum
  obtain ⟨b7, wk7, rr7⟩ := hrest7
  exact ⟨x7, e1.seq (es3 (es5 e7)), m7, b7, wk7, fun i h1' h2' h3' =>
    (rr7 i h1' h2' h3').trans ((rr5 i h1' h2' h3').trans
      ((rr3 i h1' h2' h3').trans (rr1 i h1' h3')))⟩

private theorem exec_maintainLoop {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x₀ : Data 48} (hregs₀ : MaintRegs P base x₀)
    (hwk₀ : x₀.regs rWork = x₀.mem (base + sOvLLen) + x₀.mem (base + sOvRLen) +
      x₀.mem (base + sScLLen) + x₀.mem (base + sScRLen))
    (hhdr₀ : HdrInv P base x₀.mem) (hp₀ : PoolInv P base x₀.mem) (hs₀ : SubgraphInv P base x₀.mem)
    (hm₀ : EDCSMaintInv P base x₀.mem) :
    ∃ y T, ExecWithin w (.loop (.lt rZero rWork) maintainBody) x₀ y T ∧
      MaintRegs P base y ∧ MaintFrame P base x₀.mem y.mem ∧
      SubgraphInv P base y.mem ∧ EDCSMaintInv P base y.mem ∧
      y.mem (base + sOvLLen) = 0 ∧ y.mem (base + sOvRLen) = 0 ∧
      y.mem (base + sScLLen) = 0 ∧ y.mem (base + sScRLen) = 0 ∧
      T + memPotMaint P base y.mem ≤ memPotMaint P base x₀.mem + 2 := by
  let I : Data 48 → Prop := fun s =>
    MaintRegs P base s ∧
    s.regs rWork = s.mem (base + sOvLLen) + s.mem (base + sOvRLen) +
      s.mem (base + sScLLen) + s.mem (base + sScRLen) ∧
    MaintFrame P base x₀.mem s.mem ∧ SubgraphInv P base s.mem ∧ EDCSMaintInv P base s.mem
  have hbody : ∀ x, I x → (Cond.lt rZero rWork).Holds x →
      ∃ y T, ExecWithin w maintainBody x y T ∧ I y ∧
        T + 2 + memPotMaint P base y.mem ≤ memPotMaint P base x.mem := by
    intro x ⟨hregs, hwk, hmf₀, hs, hm⟩ hc_loop
    rw [Cond.holds_lt, hregs.h0] at hc_loop
    let Post (z : Data 48) : Prop :=
      MaintRegs P base z ∧ MaintFrame P base x.mem z.mem ∧ SubgraphInv P base z.mem ∧
      EDCSMaintInv P base z.mem
    let Good (s : Data 48) : Prop :=
      s.mem = x.mem ∧ s.regs rBase = base ∧
      ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → s.regs i = x.regs i
    let Runs (c : Code .standard 48) (s : Data 48) (b : ℕ) : Prop :=
      ∃ z Tz, ExecWithin w c s z Tz ∧ Post z ∧
        Tz + b + memPotMaint P base z.mem ≤ memPotMaint P base x.mem
    have hdisp (isOv isLeft : Bool) (b : ℕ) (hb_le : b ≤ 35) {s : Data 48}
        (hg : Good s) (hpos : 0 < x.mem (base + stackLenSlot isOv isLeft)) :
        Runs (if isOv then overfullScanSideCode isLeft else scanGEdgesSideCode isLeft) s b := by
      obtain ⟨hms, hbs', hrrs⟩ := hg
      have hrs := hregs.of_eq hbs' fun i hi => by
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact hrrs _ (by decide) (by decide)
      cases isOv
      · obtain ⟨z, Tz, ez, hrz, hrest⟩ := exec_scanGEdgesSideCode (isLeft := isLeft) hw hrs
          (hms ▸ hmf₀.hdr hhdr₀) (hms ▸ hmf₀.pool hp₀) (hms ▸ hs) (hms ▸ hm) (hms ▸ hpos)
        obtain ⟨hmfz, hsz, hmz, hpotz⟩ := hrest
        exact ⟨z, Tz, ez, ⟨hrz, hms ▸ hmfz, hsz, hmz⟩,
          le_trans (Nat.add_le_add_right (Nat.add_le_add_left hb_le _) _) (hms ▸ hpotz)⟩
      · obtain ⟨z, Tz, ez, hrz, hrest⟩ := exec_overfullScanSideCode (isLeft := isLeft) hw hrs
          (hms ▸ hmf₀.hdr hhdr₀) (hms ▸ hmf₀.pool hp₀) (hms ▸ hs) (hms ▸ hm) (hms ▸ hpos)
        obtain ⟨hmfz, hsz, hmz, hpotz⟩ := hrest
        exact ⟨z, Tz, ez, ⟨hrz, hms ▸ hmfz, hsz, hmz⟩,
          le_trans (Nat.add_le_add_right (Nat.add_le_add_left hb_le _) _) (hms ▸ hpotz)⟩
    have hbranch (isOv isLeft : Bool) (b : ℕ) (hb_le : b + 1 ≤ 35) {s : Data 48}
        {cElse : Code .standard 48} (hg : Good s)
        (hrv : s.regs rVal = x.mem (base + stackLenSlot isOv isLeft))
        (helse : ¬0 < x.mem (base + stackLenSlot isOv isLeft) → Runs cElse s (b + 2)) :
        Runs (.branch (.lt rZero rVal)
          (if isOv then overfullScanSideCode isLeft else scanGEdgesSideCode isLeft) cElse) s b := by
      obtain ⟨hms, hbs', hrrs⟩ := hg
      have h0s : s.regs rZero = 0 := (hrrs rZero (by decide) (by decide)).trans hregs.h0
      by_cases hp' : 0 < x.mem (base + stackLenSlot isOv isLeft)
      · obtain ⟨z, Tz, ez, hpz, hpotz⟩ := hdisp isOv isLeft (b + 1) hb_le ⟨hms, hbs', hrrs⟩ hp'
        exact ⟨z, Tz + 1, ez.branch_pos ((Cond.holds_lt ..).mpr (h0s.symm ▸ hrv.symm ▸ hp')),
          hpz, by omega⟩
      · obtain ⟨z, Tz, ez, hpz, hpotz⟩ := helse hp'
        exact ⟨z, Tz + 2, ez.branch_neg (mt (Cond.holds_lt ..).mp (h0s.symm ▸ hrv.symm ▸ hp')),
          hpz, by omega⟩
    have hstep (isOv isLeft : Bool) (b : ℕ) (hb_le : b + 4 ≤ 35) {s : Data 48}
        {cElse : Code .standard 48} (hg : Good s)
        (helse : ¬0 < x.mem (base + stackLenSlot isOv isLeft) →
          ∀ {s'}, Good s' → Runs cElse s' (b + 5)) :
        Runs (.seq (loadHdr rVal (stackLenSlot isOv isLeft)) (.branch (.lt rZero rVal)
          (if isOv then overfullScanSideCode isLeft else scanGEdgesSideCode isLeft) cElse))
          s b := by
      obtain ⟨hms, hbs', hrrs⟩ := hg
      obtain ⟨s', es', ms', hrest'⟩ := exec_loadHdr_step (dst := rVal)
        (slot := stackLenSlot isOv isLeft) (by decide) hbs'
        (fits_hdr hw (by cases isOv <;> cases isLeft <;> decide))
      obtain ⟨bs', rvs', rrs'⟩ := hrest'
      have hg' : Good s' :=
        ⟨ms'.trans hms, bs', fun i h1' h2' => (rrs' i h1' h2').trans (hrrs i h1' h2')⟩
      obtain ⟨z, Tz, ez, hpz, hpotz⟩ :=
        hbranch isOv isLeft (b + 3) (by omega) hg' (hms ▸ rvs') fun hnp => helse hnp hg'
      exact ⟨z, 3 + Tz, es'.seq ez, hpz, by omega⟩
    obtain ⟨x1, e1, m1, hrest1⟩ := exec_loadHdr_step (dst := rVal) (slot := sOvLLen)
      (by decide) hregs.hb (fits_hdr hw (by decide))
    obtain ⟨b1, rv1, rr1⟩ := hrest1
    obtain ⟨x2, T2, e2, hpost2, hpot2⟩ :=
      hbranch true true 20 (by omega) ⟨m1, b1, rr1⟩ rv1 fun h1p =>
        hstep true false 22 (by omega) ⟨m1, b1, rr1⟩ fun h2p {_} hg2 =>
          hstep false true 27 (by omega) hg2 fun h3p {_} hg3 =>
            hdisp false false 32 (by omega) hg3 (by
              dsimp only [stackLenSlot] at h1p h2p h3p ⊢
              rw [hwk] at hc_loop
              omega)
    obtain ⟨hregs2, hmf2, hs2, hm2⟩ := hpost2
    obtain ⟨x3, ecw3, mcw3, hrest3⟩ := exec_calcWorkCode hw hregs2.hb hs2
    obtain ⟨bcw3, wkcw3, rrcw3⟩ := hrest3
    exact ⟨x3, 3 + (T2 + 15), e1.seq (e2.seq ecw3),
      ⟨hregs2.of_eq bcw3 fun i hi => by
         rcases hi with rfl | rfl | rfl | rfl | rfl <;> exact rrcw3 _ (by decide) (by decide)
           (by decide),
       mcw3.symm ▸ wkcw3, mcw3.symm ▸ hmf₀.trans hmf2, mcw3 ▸ hs2, mcw3 ▸ hm2⟩,
      mcw3.symm ▸ by omega⟩
  obtain ⟨y, T, he_loop, hrest⟩ :=
    ExecWithin.loop_potential_retain I (fun s => memPotMaint P base s.mem) hbody
      ⟨hregs₀, hwk₀, MaintFrame.refl, hs₀, hm₀⟩
  obtain ⟨hI, hnc, hΦ⟩ := hrest
  obtain ⟨hyregs, hywk, hymf, hys, hym⟩ := hI
  rw [Cond.holds_lt, hyregs.h0] at hnc
  exact ⟨y, T, he_loop, hyregs, hymf, hys, hym,
    by omega, by omega, by omega, by omega, by omega⟩

/-- Execution certificate for `maintainCode`: terminates and drains all four lazy-scan maintenance
work stacks (`ovStackL/R`, `scStackL/R`) while preserving `MaintFrame`, `SubgraphInv`, and
`EDCSMaintInv`, with total step count `T` satisfying
`T + memPotMaint P base y.mem ≤ memPotMaint P base x.mem + 26`. -/
theorem exec_maintainCode {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base))
    {x : Data 48} (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hm : EDCSMaintInv P base x.mem) :
    ∃ y T, ExecWithin w maintainCode x y T ∧
      y.regs rBase = base ∧ y.regs rZero = 0 ∧ y.regs rOne = 1 ∧
      MaintFrame P base x.mem y.mem ∧ SubgraphInv P base y.mem ∧ EDCSMaintInv P base y.mem ∧
      y.mem (base + sOvLLen) = 0 ∧ y.mem (base + sOvRLen) = 0 ∧
      y.mem (base + sScLLen) = 0 ∧ y.mem (base + sScRLen) = 0 ∧
      T + memPotMaint P base y.mem ≤ memPotMaint P base x.mem + 26 := by
  obtain ⟨x1, e1, m1, hrest1⟩ :=
    exec_loadHdr_step (slot := sBeta) (dst := rBeta) (by decide) hb (fits_hdr hw (by decide))
  obtain ⟨b1, rv1, rr1⟩ := hrest1
  obtain ⟨x2, e2, m2, hrest2⟩ :=
    exec_loadHdr_step (slot := sBetaScan) (dst := rBetaScan) (by decide) b1
      (fits_hdr hw (by decide))
  obtain ⟨b2, rv2, rr2⟩ := hrest2
  obtain ⟨x3, e3, m3, hrest3⟩ :=
    exec_loadHdr_step (slot := sGamma) (dst := rGamma) (by decide) b2 (fits_hdr hw (by decide))
  obtain ⟨b3, rv3, rr3⟩ := hrest3
  have hm3 : x3.mem = x.mem := m3.trans (m2.trans m1)
  obtain ⟨x4, ecw4, mcw4, hrest4⟩ := exec_calcWorkCode hw b3 (hm3 ▸ hs)
  obtain ⟨bcw4, wkcw4, rrcw4⟩ := hrest4
  have hm4 : x4.mem = x.mem := mcw4.trans hm3
  have hrr (i : Fin 48) (h1' : i ≠ rPtr := by decide) (h2' : i ≠ rVal := by decide)
      (h3' : i ≠ rWork := by decide) (h4' : i ≠ rBeta := by decide)
      (h5' : i ≠ rBetaScan := by decide) (h6' : i ≠ rGamma := by decide) : x4.regs i = x.regs i :=
    (rrcw4 i h1' h2' h3').trans ((rr3 i h1' h6').trans ((rr2 i h1' h5').trans (rr1 i h1' h4')))
  have hregs4 : MaintRegs P base x4 :=
    { hb := bcw4, h0 := (hrr rZero).trans h0, h1 := (hrr rOne).trans h1
      hbt := (rrcw4 rBeta (by decide) (by decide) (by decide)).trans
        ((rr3 rBeta (by decide) (by decide)).trans
          ((rr2 rBeta (by decide) (by decide)).trans (rv1.trans hhdr.hBeta)))
      hbs := (rrcw4 rBetaScan (by decide) (by decide) (by decide)).trans
        ((rr3 rBetaScan (by decide) (by decide)).trans (rv2.trans (m1.symm ▸ hhdr.hBetaScan)))
      hg := (rrcw4 rGamma (by decide) (by decide) (by decide)).trans
        (rv3.trans ((m2.trans m1).symm ▸ hhdr.hGamma)) }
  obtain ⟨y, T, el, hry, hrest⟩ := exec_maintainLoop hw hregs4 (mcw4.symm ▸ wkcw4)
    (hm4 ▸ hhdr) (hm4 ▸ hp) (hm4 ▸ hs) (hm4 ▸ hm)
  obtain ⟨hmfy', hsy, hmy, hrest2⟩ := hrest
  obtain ⟨hovL0, hovR0, hscL0, hscR0, hpoty'⟩ := hrest2
  have hmfy : MaintFrame P base x.mem y.mem := hm4 ▸ hmfy'
  have hpoty : T + memPotMaint P base y.mem ≤ memPotMaint P base x.mem + 2 := hm4 ▸ hpoty'
  exact ⟨y, 3 + (3 + (3 + (15 + T))), e1.seq (e2.seq (e3.seq (ecw4.seq el))),
    hry.hb, hry.h0, hry.h1, hmfy, hsy, hmy, hovL0, hovR0, hscL0, hscR0, by omega⟩

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
