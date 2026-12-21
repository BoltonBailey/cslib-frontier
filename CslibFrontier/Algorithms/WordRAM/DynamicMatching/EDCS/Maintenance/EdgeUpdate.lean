/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Core.Invariants

import CslibFrontier.Algorithms.WordRAM.DynamicMatching.EDCS.Maintenance.AdjH
import CslibFrontier.Foundations.Data.Finset.Update
import CslibFrontier.Tactic.StrideOmega
import CslibFrontier.Tactic.WramOmega
import Mathlib.Tactic.Ring

/-!
# Edge Insertions and Removals in Dynamic EDCS Maintenance

This module defines the maintenance memory footprint (`MaintMod`) and frame preservation predicate
(`MaintFrame`), shared layout-bound and work-stack disjointness lemmas (`fits_aHK`, `fits_hdr`,
`edcs_workStack_disj`, `MaintFrame.keep_edge`), and the Word-RAM edge-update subroutines
`addToHCode` and `removeFromHCode` together with their execution, invariant-preservation, and
exact integer potential certificates (`exec_addToHCode`, `exec_removeFromHCode`).

## Main definitions

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.MaintMod`, `MaintFrame`: memory footprint and
  frame preservation predicate for EDCS subgraph maintenance routines.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.addToHCode`: Word-RAM routine inserting an alive
  edge into `H` and queuing both endpoints onto the overfull stacks.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.removeFromHCode`: Word-RAM routine removing an
  edge from `H` and conditionally queuing endpoints onto the lazy-scan stacks.

## Main results

* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_addToHCode`: execution, frame, invariant,
  and potential bound for `addToHCode`.
* `Cslib.Algorithms.WordRAM.DynamicMatching.EDCS.exec_removeFromHCode`: execution, frame,
  invariant, and potential bound for `removeFromHCode`.
-/

public section

namespace Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

open Cslib.WordRAM
open Cslib.DataStructure

attribute [local wram_arith] Params.space Params.wordBound
  sBeta sBetaScan sGamma sBump sFreeTop sNumG sNumH
  sActLCnt sActRCnt sOvLLen sOvRLen sScLLen sScRLen
  pUEnd pVEnd pInH pNextL pNextR pPosHL pPosHR
  pHeadL pDegHL pScanDegL pActL pActLPos pOvStackL pInOvL pScStackL pInScL
  pHeadR pDegHR pScanDegR pActR pActRPos pOvStackR pInOvR pScStackR pInScR pAdjHL pAdjHR
  aUEnd aVEnd aAlive aInH aPrevL aNextL aPrevR aNextR aFreeStack aPosHL aPosHR aInM aLeftBase
  aHeadL aDegHL aScanDegL aActL aActLPos aMatchL aOvStackL aInOvL aScStackL aInScL aRightBase
  aHeadR aDegHR aScanDegR aActR aActRPos aMatchR aOvStackR aInOvR aScStackR aInScR
  aAdjHL aAdjHR aHK

/-- Union of memory intervals writable by EDCS subgraph maintenance routines. -/
@[expose] def MaintMod (P : Params) (base a : ℕ) : Prop :=
  (base + 11 ≤ a ∧ a ≤ base + 17) ∨
  (aInH P base ≤ a ∧ a < aInH P base + P.maxEdges) ∨
  (aPosHL P base ≤ a ∧ a < aPosHR P base + P.maxEdges) ∨
  (aDegHL P base ≤ a ∧ a < aMatchL P base) ∨
  (aOvStackL P base ≤ a ∧ a < aRightBase P base) ∨
  (aDegHR P base ≤ a ∧ a < aMatchR P base) ∨
  (aOvStackR P base ≤ a ∧ a < aHK P base)

attribute [local wram_arith] MaintMod

/-- Frame predicate: every address outside `MaintMod` is unchanged. -/
@[expose] def MaintFrame (P : Params) (base : ℕ) (mem mem' : ℕ → ℕ) : Prop :=
  ∀ a, ¬MaintMod P base a → mem' a = mem a

/-- Reflexivity of `MaintFrame`. -/
theorem MaintFrame.refl {P : Params} {base : ℕ} {mem : ℕ → ℕ} :
    MaintFrame P base mem mem := fun _ _ => rfl

/-- Transitivity of `MaintFrame`. -/
theorem MaintFrame.trans {P : Params} {base : ℕ} {m1 m2 m3 : ℕ → ℕ}
    (h1 : MaintFrame P base m1 m2) (h2 : MaintFrame P base m2 m3) :
    MaintFrame P base m1 m3 := fun a ha => (h2 a ha).trans (h1 a ha)

/-- `MaintFrame` preserves the immutable header invariant `HdrInv`. -/
theorem MaintFrame.hdr {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (hf : MaintFrame P base mem mem') (hh : HdrInv P base mem) : HdrInv P base mem' := by
  have heq : ∀ s, (s < 8 ∨ (21 ≤ s ∧ s ≤ 57)) → mem' (base + s) = mem (base + s) :=
    fun s hs => hf _ (by wram_omega)
  exact ⟨(heq 0 (by omega)).trans hh.hNL, (heq 1 (by omega)).trans hh.hNR,
    (heq 2 (by omega)).trans hh.hMaxE, (heq 3 (by omega)).trans hh.hBeta,
    (heq 4 (by omega)).trans hh.hBetaScan, (heq 5 (by omega)).trans hh.hGamma,
    (heq 6 (by omega)).trans hh.hPhasesK, (heq 7 (by omega)).trans hh.hEpochR,
    fun s h1 h2 => (heq s (Or.inr ⟨h1, h2⟩)).trans (hh.hPtr s h1 h2)⟩

/-- `MaintFrame` preserves the graph handle-pool and adjacency-list invariant `PoolInv`. -/
theorem MaintFrame.pool {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (hf : MaintFrame P base mem mem') (hp : PoolInv P base mem) : PoolInv P base mem' := by
  refine hp.of_eq ⟨hf _ (by wram_omega), hf _ (by wram_omega), hf _ (by wram_omega)⟩ (fun h => ?_)
    (fun u => ?_) (fun v => ?_)
  · have hh := h.isLt
    exact ⟨hf _ (by wram_omega), hf _ (by wram_omega), hf _ (by wram_omega), hf _ (by wram_omega),
      hf _ (by wram_omega), hf _ (by wram_omega), hf _ (by wram_omega), hf _ (by wram_omega)⟩
  · have := u.isLt
    exact hf _ (by wram_omega)
  · have := v.isLt
    exact hf _ (by wram_omega)

/-- `MaintFrame` leaves all memory addresses outside the allocated block `[base, base + P.space)`
unchanged. -/
theorem MaintFrame.outside {P : Params} {base : ℕ} {mem mem' : ℕ → ℕ}
    (hf : MaintFrame P base mem mem') {a : ℕ}
    (ha : ¬Block.Owns { base := base, length := P.space } a) : mem' a = mem a := by
  refine hf a fun hm => ha ?_
  have h2lb : 2 * P.nL * P.betaScan = 2 * (P.nL * P.betaScan) := Nat.mul_assoc 2 P.nL P.betaScan
  simp only [Block.Owns]
  wram_omega

/-- `MaintFrame` preserves the alive flag and both endpoint fields of any handle `k < P.maxEdges`.
-/
theorem MaintFrame.keep_edge {P : Params} {base k : ℕ} {mem mem' : ℕ → ℕ}
    (hf : MaintFrame P base mem mem') (hk : k < P.maxEdges) :
    mem' (aAlive P base + k) = mem (aAlive P base + k) ∧
    mem' (aUEnd P base + k) = mem (aUEnd P base + k) ∧
    mem' (aVEnd P base + k) = mem (aVEnd P base + k) :=
  ⟨hf _ (by wram_omega), hf _ (by wram_omega), hf _ (by wram_omega)⟩

/-- End address `aHK P base` fits in a `w`-bit word whenever `P.wordBound base` does. -/
theorem fits_aHK {P : Params} {w base : ℕ} (hw : Fits w (P.wordBound base)) :
    Fits w (aHK P base) := by
  have h2lb : 2 * P.nL * P.betaScan = 2 * (P.nL * P.betaScan) := Nat.mul_assoc 2 P.nL P.betaScan
  wram_omega

/-- Every header slot address `base + s` (`s < 64`) fits in a `w`-bit word. -/
theorem fits_hdr {P : Params} {w base s : ℕ} (hw : Fits w (P.wordBound base))
    (hs : s < 64) : Fits w (base + s) := by
  wram_omega

/-- Pairwise address disjointness for any of the four EDCS maintenance work stacks (`ovStackL/R`
when `isOv = true`, `scStackL/R` when `isOv = false`). -/
theorem edcs_workStack_disj (isOv isLeft : Bool) (P : Params) (base : ℕ) :
    let cap := if isLeft then P.nL else P.nR
    let lenSlot := if isOv then (if isLeft then sOvLLen else sOvRLen)
      else (if isLeft then sScLLen else sScRLen)
    let flagPtr := if isOv then (if isLeft then pInOvL else pInOvR)
      else (if isLeft then pInScL else pInScR)
    let stackPtr := if isOv then (if isLeft then pOvStackL else pOvStackR)
      else (if isLeft then pScStackL else pScStackR)
    let sB := if isOv then (if isLeft then aOvStackL P base else aOvStackR P base)
      else (if isLeft then aScStackL P base else aScStackR P base)
    let fB := if isOv then (if isLeft then aInOvL P base else aInOvR P base)
      else (if isLeft then aInScL P base else aInScR P base)
    (∀ a b, a < cap → b < cap → sB + a ≠ fB + b) ∧
    (∀ a < cap, base + lenSlot ≠ sB + a ∧ base + lenSlot ≠ fB + a) ∧
    (∀ a < cap, base + flagPtr ≠ fB + a ∧ base + stackPtr ≠ fB + a ∧
      base + flagPtr ≠ sB + a ∧ base + stackPtr ≠ sB + a ∧
      base + lenSlot ≠ base + flagPtr ∧ base + lenSlot ≠ base + stackPtr) := by
  have mk : ∀ {cap lenSlot flagPtr stackPtr sB fB : ℕ},
      lenSlot < 64 → flagPtr < 64 → stackPtr < 64 → lenSlot ≠ flagPtr → lenSlot ≠ stackPtr →
      base + 64 ≤ sB → sB + cap ≤ fB →
      (∀ a b, a < cap → b < cap → sB + a ≠ fB + b) ∧
      (∀ a < cap, base + lenSlot ≠ sB + a ∧ base + lenSlot ≠ fB + a) ∧
      (∀ a < cap, base + flagPtr ≠ fB + a ∧ base + stackPtr ≠ fB + a ∧
        base + flagPtr ≠ sB + a ∧ base + stackPtr ≠ sB + a ∧
        base + lenSlot ≠ base + flagPtr ∧ base + lenSlot ≠ base + stackPtr) :=
    fun h1 h2 h3 h4 h5 h6 h7 =>
      ⟨fun _ _ _ _ => by omega, fun _ _ => ⟨by omega, by omega⟩,
       fun _ _ => ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
  cases isOv <;> cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact mk (by decide) (by decide) (by decide) (by decide) (by decide)
      (by wram_omega) (by wram_omega)

/-- Add alive non-`H` edge `rH` with endpoints `(rU, rV)` to `H` and push `rU, rV` onto
`ovStackL/R` (`≤ 200` insts). -/
def addToHCode : Code .standard 48 :=
  .seq (storeArr pInH rH rOne)
    (.seq (loadHdr rVal sNumH)
      (.seq (ram[ rVal ← rVal + rOne ])
        (.seq (storeHdr sNumH rVal)
          (.seq (adjHAddSideCode pDegHL pPosHL pAdjHL pActL pActLPos sActLCnt pScanDegL rU)
            (.seq (adjHAddSideCode pDegHR pPosHR pAdjHR pActR pActRPos sActRCnt pScanDegR rV)
              (.seq (pushStackCode pInOvL pOvStackL sOvLLen rU)
                (pushStackCode pInOvR pOvStackR sOvRLen rV)))))))

/-- Remove alive `H`-edge `rH` with endpoints `(rU, rV)` from `H` and conditionally push `rU, rV`
onto `scStackL/R` (`≤ 255` insts). -/
def removeFromHCode : Code .standard 48 :=
  .seq (storeArr pInH rH rZero)
    (.seq (loadHdr rVal sNumH)
      (.seq (ram[ rVal ← rVal - rOne ])
        (.seq (storeHdr sNumH rVal)
          (.seq (adjHRemSideCode pDegHL pPosHL pAdjHL pActL pActLPos sActLCnt rU)
            (.seq (adjHRemSideCode pDegHR pPosHR pAdjHR pActR pActRPos sActRCnt rV)
              (.seq (maybePushScCode pScanDegL pDegHL pInScL pScStackL sScLLen rU)
                (maybePushScCode pScanDegR pDegHR pInScR pScStackR sScRLen rV)))))))

private theorem kFlip_mul_deltaGap_ge (P : Params) :
    320 + 2 * P.cOv ≤ P.kFlip * P.deltaGap ∧
      320 + 2 * P.cSc + 160 ≤ P.kFlip * P.deltaGap := by
  have hd : 0 < P.deltaGap := P.deltaGap_pos
  unfold Params.kFlip
  have hlt := Nat.lt_div_mul_add
    (a := max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + P.deltaGap - 1) (b := P.deltaGap) hd
  have hr : ((max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + P.deltaGap - 1) / P.deltaGap + 1) *
      P.deltaGap =
      (max (320 + 2 * P.cOv) (320 + 2 * P.cSc + 160) + P.deltaGap - 1) / P.deltaGap * P.deltaGap +
        P.deltaGap := by ring
  omega

private theorem sum_deg_sq_inc {n a v : ℕ} {mx my : ℕ → ℕ}
    (hv : v < n) (hdv : my (a + v) = mx (a + v) + 1)
    (hdo : ∀ i < n, i ≠ v → my (a + i) = mx (a + i)) :
    ∑ i : Fin n, (my (a + i.val)) ^ 2 =
      (∑ i : Fin n, (mx (a + i.val)) ^ 2) + (2 * mx (a + v) + 1) := by
  have heq : (∑ i : Fin n, (my (a + i.val)) ^ 2) =
      ∑ i : Fin n, (if i = ⟨v, hv⟩ then mx (a + v) + 1 else mx (a + i.val)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      by_cases h' : i = ⟨v, hv⟩
      · subst h'
        simp [hdv]
      · simp [h', hdo i.val i.isLt (fun hc => h' (Fin.ext hc))]
  rw [heq]
  exact sum_update_inc_sq (fun i : Fin n => mx (a + i.val)) ⟨v, hv⟩

private theorem sum_deg_sq_dec {n a v : ℕ} {mx my : ℕ → ℕ}
    (hv : v < n) (hd_pos : 1 ≤ mx (a + v)) (hdv : my (a + v) = mx (a + v) - 1)
    (hdo : ∀ i < n, i ≠ v → my (a + i) = mx (a + i)) :
    (∑ i : Fin n, (my (a + i.val)) ^ 2) + (2 * mx (a + v) - 1) =
      ∑ i : Fin n, (mx (a + i.val)) ^ 2 := by
  have heq : (∑ i : Fin n, (my (a + i.val)) ^ 2) =
      ∑ i : Fin n, (if i = ⟨v, hv⟩ then mx (a + v) - 1 else mx (a + i.val)) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by
      by_cases h' : i = ⟨v, hv⟩
      · subst h'
        simp [hdv]
      · simp [h', hdo i.val i.isLt (fun hc => h' (Fin.ext hc))]
  rw [heq]
  exact sum_update_dec_sq (fun i : Fin n => mx (a + i.val)) ⟨v, hv⟩ hd_pos

private theorem sum_scan_diff_dec {n aSc aD v : ℕ} {mx my : ℕ → ℕ}
    (hv : v < n) (hdv : my (aD + v) = mx (aD + v) - 1)
    (hdo : ∀ i < n, i ≠ v → my (aD + i) = mx (aD + i))
    (hsc : ∀ i < n, my (aSc + i) = mx (aSc + i)) :
    ∑ i : Fin n, (my (aSc + i.val) - my (aD + i.val)) ≤
      (∑ i : Fin n, (mx (aSc + i.val) - mx (aD + i.val))) + 1 := by
  have hsat := Finset.sum_apply_update_add_of_mem (Finset.mem_univ (⟨v, hv⟩ : Fin n))
    (fun j d => mx (aSc + j.val) - d) (fun j => mx (aD + j.val)) (mx (aD + v) - 1)
  have hcongr : ∑ i : Fin n, (my (aSc + i.val) - my (aD + i.val)) =
      ∑ i : Fin n, (mx (aSc + i.val) -
        Function.update (fun j : Fin n => mx (aD + j.val)) ⟨v, hv⟩ (mx (aD + v) - 1) i) :=
    Finset.sum_congr rfl fun i _ => by
      rw [hsc i.val i.isLt]
      rcases eq_or_ne i ⟨v, hv⟩ with rfl | hi
      · simp [hdv]
      · simp [hi, hdo i.val i.isLt (fun hc => hi (Fin.ext hc))]
  rw [← hcongr] at hsat
  dsimp only at hsat
  omega

private def phiMaint (P : Params) (base : ℕ) (m : ℕ → ℕ) : ℕ :=
  (P.beta + P.betaScan) * (m (base + sNumG) - m (base + sNumH)) +
    (∑ u' : Fin P.nL, (m (aDegHL P base + u'.val)) ^ 2) +
    (∑ v' : Fin P.nR, (m (aDegHR P base + v'.val)) ^ 2)

private def scanDiffSum (P : Params) (base : ℕ) (m : ℕ → ℕ) : ℕ :=
  (∑ u' : Fin P.nL, (m (aScanDegL P base + u'.val) - m (aDegHL P base + u'.val))) +
    (∑ v' : Fin P.nR, (m (aScanDegR P base + v'.val) - m (aDegHR P base + v'.val)))

private theorem memPotMaint_eq (P : Params) (base : ℕ) (m : ℕ → ℕ) :
    memPotMaint P base m =
      P.kFlip * phiMaint P base m + P.cSc * scanDiffSum P base m +
      P.cOv * (m (base + sOvLLen) + m (base + sOvRLen)) +
      80 * (m (base + sScLLen) + m (base + sScRLen)) := rfl

private theorem memPotMaint_drop_of_phi {P : Params} {base dSc dOv dQ : ℕ} {mx my : ℕ → ℕ}
    (hphi : phiMaint P base my + P.deltaGap ≤ phiMaint P base mx)
    (hsc : P.cSc * scanDiffSum P base my ≤ P.cSc * scanDiffSum P base mx + dSc)
    (hov : P.cOv * (my (base + sOvLLen) + my (base + sOvRLen)) ≤
      P.cOv * (mx (base + sOvLLen) + mx (base + sOvRLen)) + dOv)
    (hq : 80 * (my (base + sScLLen) + my (base + sScRLen)) ≤
      80 * (mx (base + sScLLen) + mx (base + sScRLen)) + dQ)
    (hk : 320 + dSc + dOv + dQ ≤ P.kFlip * P.deltaGap) :
    320 + memPotMaint P base my ≤ memPotMaint P base mx := by
  have hk_drop := Nat.mul_le_mul_left P.kFlip hphi
  rw [Nat.mul_add] at hk_drop
  rw [memPotMaint_eq, memPotMaint_eq]
  omega

private theorem potMaint_addToH {P : Params} {base u v : ℕ} {mx my : ℕ → ℕ}
    (hu : u < P.nL) (hv : v < P.nR)
    (hnumG : my (base + sNumG) = mx (base + sNumG))
    (hnumH : my (base + sNumH) = mx (base + sNumH) + 1)
    (hnumH_lt : mx (base + sNumH) < mx (base + sNumG))
    (hdu : my (aDegHL P base + u) = mx (aDegHL P base + u) + 1)
    (hdv : my (aDegHR P base + v) = mx (aDegHR P base + v) + 1)
    (hdLo : ∀ u' < P.nL, u' ≠ u → my (aDegHL P base + u') = mx (aDegHL P base + u'))
    (hdRo : ∀ v' < P.nR, v' ≠ v → my (aDegHR P base + v') = mx (aDegHR P base + v'))
    (hscL : ∀ u' < P.nL, my (aScanDegL P base + u') - my (aDegHL P base + u') ≤
      mx (aScanDegL P base + u') - mx (aDegHL P base + u'))
    (hscR : ∀ v' < P.nR, my (aScanDegR P base + v') - my (aDegHR P base + v') ≤
      mx (aScanDegR P base + v') - mx (aDegHR P base + v'))
    (hovL : my (base + sOvLLen) ≤ mx (base + sOvLLen) + 1)
    (hovR : my (base + sOvRLen) ≤ mx (base + sOvRLen) + 1)
    (hscLL : my (base + sScLLen) = mx (base + sScLLen))
    (hscRL : my (base + sScRLen) = mx (base + sScRLen))
    (hsum_lt : mx (aDegHL P base + u) + mx (aDegHR P base + v) < P.betaScan) :
    320 + memPotMaint P base my ≤ memPotMaint P base mx := by
  have hsumL_sq := sum_deg_sq_inc hu hdu hdLo
  have hsumR_sq := sum_deg_sq_inc hv hdv hdRo
  have hphi : phiMaint P base my + P.deltaGap ≤ phiMaint P base mx := by
    unfold phiMaint
    rw [hnumG, hnumH, hsumL_sq, hsumR_sq]
    have hsub : mx (base + sNumG) - mx (base + sNumH) =
        (mx (base + sNumG) - (mx (base + sNumH) + 1)) + 1 := by omega
    rw [hsub, Nat.mul_add, Nat.mul_one]
    have hdg : P.deltaGap = P.beta - P.betaScan := rfl
    have := P.hBeta
    omega
  have hsc : P.cSc * scanDiffSum P base my ≤ P.cSc * scanDiffSum P base mx + 0 := by
    rw [Nat.add_zero]
    exact Nat.mul_le_mul_left P.cSc (Nat.add_le_add
      (Finset.sum_le_sum fun u' _ => hscL u'.val u'.isLt)
      (Finset.sum_le_sum fun v' _ => hscR v'.val v'.isLt))
  have hov : P.cOv * (my (base + sOvLLen) + my (base + sOvRLen)) ≤
      P.cOv * (mx (base + sOvLLen) + mx (base + sOvRLen)) + 2 * P.cOv := by
    calc P.cOv * (my (base + sOvLLen) + my (base + sOvRLen))
        ≤ P.cOv * (mx (base + sOvLLen) + mx (base + sOvRLen) + 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = P.cOv * (mx (base + sOvLLen) + mx (base + sOvRLen)) + 2 * P.cOv := by ring
  have hk := (kFlip_mul_deltaGap_ge P).1
  exact memPotMaint_drop_of_phi (dQ := 0) hphi hsc hov (by
    rw [hscLL, hscRL]
    omega) (by omega)

private theorem potMaint_removeFromH {P : Params} {base u v : ℕ} {mx my : ℕ → ℕ}
    (hu : u < P.nL) (hv : v < P.nR)
    (hnumG : my (base + sNumG) = mx (base + sNumG))
    (hnumH : my (base + sNumH) = mx (base + sNumH) - 1)
    (hnumH_pos : 1 ≤ mx (base + sNumH)) (hnumH_le_g : mx (base + sNumH) ≤ mx (base + sNumG))
    (hdu_pos : 1 ≤ mx (aDegHL P base + u)) (hdv_pos : 1 ≤ mx (aDegHR P base + v))
    (hdu : my (aDegHL P base + u) = mx (aDegHL P base + u) - 1)
    (hdv : my (aDegHR P base + v) = mx (aDegHR P base + v) - 1)
    (hdLo : ∀ u' < P.nL, u' ≠ u → my (aDegHL P base + u') = mx (aDegHL P base + u'))
    (hdRo : ∀ v' < P.nR, v' ≠ v → my (aDegHR P base + v') = mx (aDegHR P base + v'))
    (hscL : ∀ u' < P.nL, my (aScanDegL P base + u') = mx (aScanDegL P base + u'))
    (hscR : ∀ v' < P.nR, my (aScanDegR P base + v') = mx (aScanDegR P base + v'))
    (hovL : my (base + sOvLLen) = mx (base + sOvLLen))
    (hovR : my (base + sOvRLen) = mx (base + sOvRLen))
    (hscLL : my (base + sScLLen) ≤ mx (base + sScLLen) + 1)
    (hscRL : my (base + sScRLen) ≤ mx (base + sScRLen) + 1) :
    (P.beta < mx (aDegHL P base + u) + mx (aDegHR P base + v) →
      320 + memPotMaint P base my ≤ memPotMaint P base mx) ∧
    (memPotMaint P base my ≤ memPotMaint P base mx +
      P.kFlip * (P.beta + P.betaScan) + 2 * P.cSc + 160) := by
  have hsumL_sq := sum_deg_sq_dec hu hdu_pos hdu hdLo
  have hsumR_sq := sum_deg_sq_dec hv hdv_pos hdv hdRo
  have hscL_sum := sum_scan_diff_dec hu hdu hdLo hscL
  have hscR_sum := sum_scan_diff_dec hv hdv hdRo hscR
  have hsc_inc : P.cSc * scanDiffSum P base my ≤ P.cSc * scanDiffSum P base mx + 2 * P.cSc := by
    calc P.cSc * scanDiffSum P base my
        ≤ P.cSc * (scanDiffSum P base mx + 2) := Nat.mul_le_mul_left _ (by
          unfold scanDiffSum
          omega)
      _ = P.cSc * scanDiffSum P base mx + 2 * P.cSc := by ring
  have hq_inc : 80 * (my (base + sScLLen) + my (base + sScRLen)) ≤
      80 * (mx (base + sScLLen) + mx (base + sScRLen)) + 160 := by omega
  have hsub : mx (base + sNumG) - (mx (base + sNumH) - 1) =
      (mx (base + sNumG) - mx (base + sNumH)) + 1 := by omega
  constructor
  · intro hsum_gt
    have hphi : phiMaint P base my + P.deltaGap ≤ phiMaint P base mx := by
      unfold phiMaint
      rw [hnumG, hnumH, hsub, Nat.mul_add, Nat.mul_one]
      have hdg : P.deltaGap = P.beta - P.betaScan := rfl
      have := P.hBeta
      omega
    have hk := (kFlip_mul_deltaGap_ge P).2
    exact memPotMaint_drop_of_phi (dOv := 0) hphi hsc_inc (by
      rw [hovL, hovR]
      omega) hq_inc (by omega)
  · have hphi_le : phiMaint P base my ≤ phiMaint P base mx + (P.beta + P.betaScan) := by
      unfold phiMaint
      rw [hnumG, hnumH, hsub, Nat.mul_add, Nat.mul_one]
      omega
    have hk_le := Nat.mul_le_mul_left P.kFlip hphi_le
    rw [Nat.mul_add P.kFlip _ (P.beta + P.betaScan)] at hk_le
    rw [memPotMaint_eq, memPotMaint_eq, hovL, hovR]
    omega

private theorem edcs_adjMemSpec (isLeft : Bool) {P : Params} {w base : ℕ}
    (hw : Fits w (P.wordBound base)) {m : ℕ → ℕ} (hhdr : HdrInv P base m) :
    AdjMemSpec w base
      (if isLeft then pDegHL else pDegHR) (if isLeft then pPosHL else pPosHR)
      (if isLeft then pAdjHL else pAdjHR) (if isLeft then pActL else pActR)
      (if isLeft then pActLPos else pActRPos) (if isLeft then sActLCnt else sActRCnt)
      (if isLeft then P.nL else P.nR) P.maxEdges P.betaScan
      (if isLeft then aDegHL P base else aDegHR P base)
      (if isLeft then aPosHL P base else aPosHR P base)
      (if isLeft then aAdjHL P base else aAdjHR P base)
      (if isLeft then aActL P base else aActR P base)
      (if isLeft then aActLPos P base else aActRPos P base)
      (if isLeft then aScanDegL P base else aScanDegR P base) m := by
  have hfk := fits_aHK hw
  have hbeta := P.hBeta
  cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact {
      ptrs := ⟨hhdr.ptr_eq (by decide) (by decide) rfl, hhdr.ptr_eq (by decide) (by decide) rfl,
        hhdr.ptr_eq (by decide) (by decide) rfl, hhdr.ptr_eq (by decide) (by decide) rfl,
        hhdr.ptr_eq (by decide) (by decide) rfl⟩
      disj_hdr := fun s hs' => by
        have hs_le : s ≤ 57 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
          wram_omega
        dsimp only [aDegHL, aDegHR, aPosHL, aPosHR, aAdjHL, aAdjHR, aActL, aActR, aActLPos,
          aActRPos, aScanDegL, aScanDegR, aLeftBase, aRightBase]
        exact ⟨fun u' hu' => ⟨by omega, by omega, by omega, by omega⟩,
          fun k hk => by omega, fun t ht => by omega⟩
      cnt_ne_ptrs := fun s hs' => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
        wram_omega
      disj_arr := by
        dsimp only [aDegHL, aDegHR, aPosHL, aPosHR, aAdjHL, aAdjHR, aActL, aActR, aActLPos,
          aActRPos, aScanDegL, aScanDegR, aLeftBase, aRightBase]
        exact ⟨fun u' hu' k hk => ⟨by omega, by omega, by omega, by omega⟩,
          fun u' hu' t ht => ⟨by omega, by omega, by omega, by omega⟩,
          fun k hk t ht => by omega,
          fun u1 hu1 u2 hu2 => ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩⟩
      fit_s := fun s hs' => fits_hdr hw (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs'
        wram_omega)
      fit_a := by
        dsimp only [Fits, Params.wordBound, Params.space, aDegHL, aDegHR, aPosHL, aPosHR, aAdjHL,
          aAdjHR, aActL, aActR, aActLPos, aActRPos, aScanDegL, aScanDegR, aLeftBase, aRightBase,
          aHK] at hw hfk ⊢
        exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    }

private theorem edcs_adjAct_of_eq (isLeft : Bool) {P : Params} {base : ℕ} {mx ms : ℕ → ℕ}
    (hp : PoolInv P base mx) (hs : SubgraphInv P base mx)
    (hreg_eq : ∀ a, (base + (if isLeft then sActLCnt else sActRCnt) = a ∨
      ((if isLeft then aPosHL P base else aPosHR P base) ≤ a ∧
        a < (if isLeft then aPosHR P base else aInM P base)) ∨
      ((if isLeft then aDegHL P base else aDegHR P base) ≤ a ∧
        a < (if isLeft then aMatchL P base else aMatchR P base)) ∨
      ((if isLeft then aAdjHL P base else aAdjHR P base) ≤ a ∧
        a < (if isLeft then aAdjHR P base else aHK P base))) → ms a = mx a) :
    AdjSideInv (if isLeft then P.nL else P.nR) P.maxEdges P.betaScan
      (fun t => ms ((if isLeft then aAdjHL P base else aAdjHR P base) + t))
      (fun k => ms ((if isLeft then aPosHL P base else aPosHR P base) + k))
      (fun w' => ms ((if isLeft then aDegHL P base else aDegHR P base) + w'))
      (fun w' => ms ((if isLeft then aScanDegL P base else aScanDegR P base) + w'))
      (fun k => mx ((if isLeft then aUEnd P base else aVEnd P base) + k))
      (fun k => mx (aInH P base + k)) ∧
    ActInv (if isLeft then P.nL else P.nR)
      (ms (base + if isLeft then sActLCnt else sActRCnt))
      (fun i => ms ((if isLeft then aActL P base else aActR P base) + i))
      (fun w' => ms ((if isLeft then aActLPos P base else aActRPos P base) + w'))
      (fun w' => ms ((if isLeft then aDegHL P base else aDegHR P base) + w')) := by
  exact ⟨(hs.adjSide isLeft hp).of_eq
      (fun _ hi => hreg_eq _ (by
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> wram_omega))
      (fun _ hi => hreg_eq _ (by
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> wram_omega))
      (fun _ hi => hreg_eq _ (by
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> wram_omega))
      (fun _ hi => hreg_eq _ (by
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hi ⊢ <;> wram_omega))
      (fun _ _ => rfl) (fun _ _ => rfl),
    by
      have _ := hs.actLCnt_le
      have _ := hs.actRCnt_le
      cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreg_eq ⊢
      · exact hs.actRight.of_eq (hreg_eq _ (Or.inl rfl)) (fun _ _ => hreg_eq _ (by wram_omega))
          (fun _ _ => hreg_eq _ (by wram_omega)) (fun _ _ => hreg_eq _ (by wram_omega))
      · exact hs.actLeft.of_eq (hreg_eq _ (Or.inl rfl)) (fun _ _ => hreg_eq _ (by wram_omega))
          (fun _ _ => hreg_eq _ (by wram_omega)) (fun _ _ => hreg_eq _ (by wram_omega))⟩

private theorem edcs_edgeOp_region_frame (isAdd : Bool) {P : Params} {base u v : ℕ}
    {m4 m5 m6 m7 my mx : ℕ → ℕ} (hu_lt : u < P.nL) (hv_lt : v < P.nR)
    (hfy7 : ∀ a, a ≠ base + (if isAdd then sOvRLen else sScRLen) →
      a ≠ (if isAdd then aInOvR P base else aInScR P base) + v →
      (a < (if isAdd then aOvStackR P base else aScStackR P base) ∨
        (if isAdd then aInOvR P base else aInScR P base) ≤ a) → my a = m7 a)
    (hf76 : ∀ a, a ≠ base + (if isAdd then sOvLLen else sScLLen) →
      a ≠ (if isAdd then aInOvL P base else aInScL P base) + u →
      (a < (if isAdd then aOvStackL P base else aScStackL P base) ∨
        (if isAdd then aInOvL P base else aInScL P base) ≤ a) → m7 a = m6 a)
    (hf65 : ∀ a, a ≠ base + sActRCnt → (a < aPosHR P base ∨ aInM P base ≤ a) →
      (a < aDegHR P base ∨ aMatchR P base ≤ a) →
      (a < aAdjHR P base ∨ aHK P base ≤ a) → m6 a = m5 a)
    (hf54 : ∀ a, a ≠ base + sActLCnt → (a < aPosHL P base ∨ aPosHR P base ≤ a) →
      (a < aDegHL P base ∨ aMatchL P base ≤ a) →
      (a < aAdjHL P base ∨ aAdjHR P base ≤ a) → m5 a = m4 a)
    (hfm_st6 : ∀ a, (base + sOvLLen = a ∨ base + sOvRLen = a ∨ base + sScLLen = a ∨
      base + sScRLen = a ∨ (aOvStackL P base ≤ a ∧ a < aRightBase P base) ∨
      (aOvStackR P base ≤ a ∧ a < aAdjHL P base)) → m6 a = mx a) :
    (∀ a, (a = base + sNumH ∨ (aInH P base ≤ a ∧ a < aPosHL P base)) → my a = m4 a) ∧
    (∀ a, (base + sActLCnt = a ∨ (aPosHL P base ≤ a ∧ a < aPosHR P base) ∨
      (aDegHL P base ≤ a ∧ a < aMatchL P base) ∨ (aAdjHL P base ≤ a ∧ a < aAdjHR P base)) →
        my a = m5 a) ∧
    (∀ a, (base + sActRCnt = a ∨ (aPosHR P base ≤ a ∧ a < aInM P base) ∨
      (aDegHR P base ≤ a ∧ a < aMatchR P base) ∨ (aAdjHR P base ≤ a ∧ a < aHK P base)) →
        my a = m6 a) ∧
    (∀ a, (base + (if isAdd then sScLLen else sOvLLen) = a ∨
      base + (if isAdd then sScRLen else sOvRLen) = a ∨
      ((if isAdd then aScStackL P base else aOvStackL P base) ≤ a ∧
        a < (if isAdd then aRightBase P base else aScStackL P base)) ∨
      ((if isAdd then aScStackR P base else aOvStackR P base) ≤ a ∧
        a < (if isAdd then aAdjHL P base else aScStackR P base))) → my a = mx a) := by
  have hy6 : ∀ a, (a = base + sNumH ∨ (aInH P base ≤ a ∧ a < aPosHL P base) ∨
      base + sActLCnt = a ∨ base + sActRCnt = a ∨
      (aPosHL P base ≤ a ∧ a < aInM P base) ∨
      (aDegHL P base ≤ a ∧ a < aMatchL P base) ∨ (aDegHR P base ≤ a ∧ a < aMatchR P base) ∨
      (aAdjHL P base ≤ a ∧ a < aHK P base)) → my a = m6 a := fun a ha => by
    cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfy7 hf76 <;>
      exact (hfy7 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
        (hf76 a (by wram_omega) (by wram_omega) (by wram_omega))
  refine ⟨fun a ha => (hy6 a (by wram_omega)).trans
      ((hf65 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)).trans
        (hf54 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega))),
    fun a ha => (hy6 a (by wram_omega)).trans
      (hf65 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)),
    fun a ha => hy6 a (by wram_omega), fun a ha => ?_⟩
  cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hfy7 hf76 ha <;>
    exact (hfy7 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
      ((hf76 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
        (hfm_st6 a (by wram_omega)))

private theorem edcs_edgeOp_stack_frame {P : Params} {base h : ℕ} {mx m4 m5 m6 : ℕ → ℕ}
    (hh_lt : h < P.maxEdges)
    (hf65 : ∀ a, a ≠ base + sActRCnt → (a < aPosHR P base ∨ aInM P base ≤ a) →
      (a < aDegHR P base ∨ aMatchR P base ≤ a) → (a < aAdjHR P base ∨ aHK P base ≤ a) →
      m6 a = m5 a)
    (hf54 : ∀ a, a ≠ base + sActLCnt → (a < aPosHL P base ∨ aPosHR P base ≤ a) →
      (a < aDegHL P base ∨ aMatchL P base ≤ a) → (a < aAdjHL P base ∨ aAdjHR P base ≤ a) →
      m5 a = m4 a)
    (hm4 : ∀ a, a ≠ aInH P base + h → a ≠ base + sNumH → m4 a = mx a) :
    ∀ a, (base + sOvLLen = a ∨ base + sOvRLen = a ∨ base + sScLLen = a ∨ base + sScRLen = a ∨
      (aOvStackL P base ≤ a ∧ a < aRightBase P base) ∨
      (aOvStackR P base ≤ a ∧ a < aAdjHL P base)) → m6 a = mx a := fun a ha =>
  (hf65 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)).trans
    ((hf54 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)).trans
      (hm4 a (by wram_omega) (by wram_omega)))

private theorem edcs_inH_numH_update (isAdd : Bool) {P : Params} {base h : ℕ} {mx m4 my : ℕ → ℕ}
    (hs : SubgraphInv P base mx) (hh_lt : h < P.maxEdges)
    (hin_old : mx (aInH P base + h) = if isAdd then 0 else 1)
    (hy4 : ∀ a, (a = base + sNumH ∨ (aInH P base ≤ a ∧ a < aPosHL P base)) → my a = m4 a)
    (mnum4 : m4 (base + sNumH) = if isAdd then mx (base + sNumH) + 1 else mx (base + sNumH) - 1)
    (hfm4_ite : ∀ a, a ≠ base + sNumH →
      m4 a = if a = aInH P base + h then (if isAdd then 1 else 0) else mx a) :
    (∀ k < P.maxEdges, my (aInH P base + k) =
      Function.update (fun k => mx (aInH P base + k)) h (if isAdd then 1 else 0) k) ∧
    my (base + sNumH) = (if isAdd then mx (base + sNumH) + 1 else mx (base + sNumH) - 1) ∧
    my (base + sNumH) = (Finset.univ.filter fun k : Fin P.maxEdges =>
      my (aInH P base + k.val) = 1).card := by
  have hinH_y : ∀ k < P.maxEdges, my (aInH P base + k) =
      Function.update (fun k => mx (aInH P base + k)) h (if isAdd then 1 else 0) k := fun k hk => by
    rw [hy4 _ (by wram_omega), hfm4_ite _ (by wram_omega)]
    by_cases hkh : k = h <;> simp [hkh]
  have hnumH_y : my (base + sNumH) =
      (if isAdd then mx (base + sNumH) + 1 else mx (base + sNumH) - 1) :=
    (hy4 _ (Or.inl rfl)).trans mnum4
  refine ⟨hinH_y, hnumH_y, ?_⟩
  rw [hnumH_y, hs.numH_eq]
  cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hin_old hinH_y ⊢
  · have hset : (Finset.univ.filter fun k : Fin P.maxEdges => my (aInH P base + k.val) = 1) =
        (Finset.univ.filter fun k : Fin P.maxEdges => mx (aInH P base + k.val) = 1).erase
          ⟨h, hh_lt⟩ := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq,
        Fin.ext_iff, hinH_y k.val k.isLt]
      by_cases hkh : k.val = h <;> simp [hkh]
    rw [hset, Finset.card_erase_of_mem (by simp [hin_old])]
  · have hset : (Finset.univ.filter fun k : Fin P.maxEdges => my (aInH P base + k.val) = 1) =
        insert ⟨h, hh_lt⟩ (Finset.univ.filter fun k : Fin P.maxEdges =>
          mx (aInH P base + k.val) = 1) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, hinH_y k.val k.isLt]
      by_cases hkh : k.val = h <;> simp [hkh]
    rw [hset, Finset.card_insert_of_notMem (by simp [hin_old])]

private theorem edcs_sub_from_steps {P : Params} {base h val : ℕ} {mx m5 m6 my : ℕ → ℕ}
    (hs : SubgraphInv P base mx)
    (hinH_y : ∀ k < P.maxEdges, my (aInH P base + k) =
      Function.update (fun k => mx (aInH P base + k)) h val k)
    (hval_bool : val = 0 ∨ val = 1)
    (hval_alive : val = 1 → mx (aAlive P base + h) = 1)
    (hnumH_card : my (base + sNumH) =
      (Finset.univ.filter fun k : Fin P.maxEdges => my (aInH P base + k.val) = 1).card)
    (hmfy : MaintFrame P base mx my)
    (hL_y5 : ∀ a, (base + sActLCnt = a ∨ (aPosHL P base ≤ a ∧ a < aPosHR P base) ∨
      (aDegHL P base ≤ a ∧ a < aMatchL P base) ∨ (aAdjHL P base ≤ a ∧ a < aAdjHR P base)) →
        my a = m5 a)
    (hR_y6 : ∀ a, (base + sActRCnt = a ∨ (aPosHR P base ≤ a ∧ a < aInM P base) ∨
      (aDegHR P base ≤ a ∧ a < aMatchR P base) ∨ (aAdjHR P base ≤ a ∧ a < aHK P base)) →
        my a = m6 a)
    (hadjL5 : AdjSideInv P.nL P.maxEdges P.betaScan (fun t => m5 (aAdjHL P base + t))
      (fun k => m5 (aPosHL P base + k)) (fun u' => m5 (aDegHL P base + u'))
      (fun u' => m5 (aScanDegL P base + u')) (fun k => mx (aUEnd P base + k))
      (Function.update (fun k => mx (aInH P base + k)) h val))
    (hadjR6 : AdjSideInv P.nR P.maxEdges P.betaScan (fun t => m6 (aAdjHR P base + t))
      (fun k => m6 (aPosHR P base + k)) (fun v' => m6 (aDegHR P base + v'))
      (fun v' => m6 (aScanDegR P base + v')) (fun k => mx (aVEnd P base + k))
      (Function.update (fun k => mx (aInH P base + k)) h val))
    (hactL5 : ActInv P.nL (m5 (base + sActLCnt)) (fun i => m5 (aActL P base + i))
      (fun u' => m5 (aActLPos P base + u')) (fun u' => m5 (aDegHL P base + u')))
    (hactR6 : ActInv P.nR (m6 (base + sActRCnt)) (fun i => m6 (aActR P base + i))
      (fun v' => m6 (aActRPos P base + v')) (fun v' => m6 (aDegHR P base + v')))
    (hoL : StackInv P.nL (my (base + sOvLLen)) (fun i => my (aOvStackL P base + i)) (fun u' =>
      my (aInOvL P base + u')))
    (hoR : StackInv P.nR (my (base + sOvRLen)) (fun i => my (aOvStackR P base + i)) (fun v' =>
      my (aInOvR P base + v')))
    (hsL : StackInv P.nL (my (base + sScLLen)) (fun i => my (aScStackL P base + i)) (fun u' =>
      my (aInScL P base + u')))
    (hsR : StackInv P.nR (my (base + sScRLen)) (fun i => my (aScStackR P base + i)) (fun v' =>
      my (aInScR P base + v'))) :
    SubgraphInv P base my := by
  have _ := hactL5.cnt_le
  have _ := hactR6.cnt_le
  exact SubgraphInv.of_parts
    (fun k => by
      rw [hinH_y k.val k.isLt]
      by_cases hkh : k.val = h <;> simp [hkh, hval_bool, hs.inH_bool k])
    (fun k hk => by
      rw [hinH_y k.val k.isLt] at hk
      have := k.isLt
      rw [hmfy _ (by wram_omega)]
      by_cases hkh : k.val = h
      · rw [hkh]
        simp only [hkh, Function.update_self] at hk
        exact hval_alive hk
      · simp only [Function.update_of_ne hkh] at hk
        exact hs.inH_alive k hk)
    hnumH_card
    (hadjL5.of_eq (fun t ht => hL_y5 _ (by wram_omega)) (fun k hk => hL_y5 _ (by wram_omega))
      (fun u' hu' => hL_y5 _ (by wram_omega)) (fun u' hu' => hL_y5 _ (by wram_omega))
      (fun k hk => hmfy _ (by wram_omega)) hinH_y)
    (hadjR6.of_eq (fun t ht => hR_y6 _ (by wram_omega)) (fun k hk => hR_y6 _ (by wram_omega))
      (fun v' hv' => hR_y6 _ (by wram_omega)) (fun v' hv' => hR_y6 _ (by wram_omega))
      (fun k hk => hmfy _ (by wram_omega)) hinH_y)
    (hactL5.of_eq (hL_y5 _ (Or.inl rfl)) (fun i hi => hL_y5 _ (by wram_omega))
      (fun u' hu' => hL_y5 _ (by wram_omega)) (fun u' hu' => hL_y5 _ (by wram_omega)))
    (hactR6.of_eq (hR_y6 _ (Or.inl rfl)) (fun i hi => hR_y6 _ (by wram_omega))
      (fun v' hv' => hR_y6 _ (by wram_omega)) (fun v' hv' => hR_y6 _ (by wram_omega)))
    hoL hoR hsL hsR

private structure UpdateInHNumHRes (P : Params) (w base h : ℕ) (isAdd : Bool)
    (x x4 : Data 48) : Prop where
  exec : ∀ {cTail : Code .standard 48} {y : Data 48} {T : ℕ}, ExecWithin w cTail x4 y T →
    ExecWithin w
      (.seq (storeArr pInH rH (if isAdd then rOne else rZero))
        (.seq (loadHdr rVal sNumH)
          (.seq (if isAdd then ram[ rVal ← rVal + rOne ] else ram[ rVal ← rVal - rOne ])
            (.seq (storeHdr sNumH rVal) cTail)))) x y (12 + T)
  base_eq : x4.regs rBase = base
  frame : MaintFrame P base x.mem x4.mem
  regs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → x4.regs i = x.regs i
  numH : x4.mem (base + sNumH) =
    (if isAdd then x.mem (base + sNumH) + 1 else x.mem (base + sNumH) - 1)
  mem_frame : ∀ a, a ≠ aInH P base + h → a ≠ base + sNumH → x4.mem a = x.mem a
  mem_ite : ∀ a, a ≠ base + sNumH →
    x4.mem a = if a = aInH P base + h then (if isAdd then 1 else 0) else x.mem a

private theorem exec_updateInH_numH_step {P : Params} {w base h : ℕ} (isAdd : Bool)
    (hw : Fits w (P.wordBound base)) {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hh_reg : x.regs rH = h) (hhdr : HdrInv P base x.mem) (hh_lt : h < P.maxEdges)
    (hnumH_fit : Fits w (if isAdd then x.mem (base + sNumH) + 1 else x.mem (base + sNumH) - 1)) :
    ∃ x4 : Data 48, UpdateInHNumHRes P w base h isAdd x x4 := by
  have hpinH : x.mem (base + pInH) = aInH P base := hhdr.ptr_eq (by decide) (by decide) rfl
  obtain ⟨x1, e1, b1, hrest1⟩ := exec_storeArr_step (w := w) (base := base)
    (ptrSlot := pInH) (idxVal := h) (val := if isAdd then 1 else 0) (idx := rH)
    (src := if isAdd then rOne else rZero) (by decide) (by cases isAdd <;> decide)
    hb hh_reg (by cases isAdd <;> simpa) (fits_hdr hw (by decide)) (hpinH.symm ▸ by wram_omega)
  obtain ⟨rr1, minH1, fm1⟩ := hrest1
  rw [hpinH] at minH1 fm1
  have hmf1 : MaintFrame P base x.mem x1.mem := fun a ha => fm1 a (by wram_omega)
  obtain ⟨x2, e2, m2, hrest2⟩ := exec_loadHdr_step (w := w) (base := base)
    (slot := sNumH) (dst := rVal) (by decide) b1 (fits_hdr hw (by decide))
  obtain ⟨b2, rv2, rr2⟩ := hrest2
  rw [fm1 _ (by wram_omega)] at rv2
  have h1_2 : x2.regs rOne = 1 :=
    (rr2 rOne (by decide) (by decide)).trans ((rr1 rOne (by decide)).trans h1)
  have h34 : ∃ x4,
      (∃ x3, ExecWithin w (if isAdd then ram[ rVal ← rVal + rOne ] else ram[ rVal ← rVal - rOne ])
        x2 x3 1 ∧ ExecWithin w (storeHdr sNumH rVal) x3 x4 3) ∧
      x4.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → x4.regs i = x2.regs i) ∧
      x4.mem (base + sNumH) =
        (if isAdd then x.mem (base + sNumH) + 1 else x.mem (base + sNumH) - 1) ∧
      (∀ a, a ≠ base + sNumH → x4.mem a = x2.mem a) := by
    cases isAdd <;> simp only [Bool.false_eq_true, ↓reduceIte] at hnumH_fit ⊢
    · obtain ⟨x3, x4, e3, e4, hrest⟩ := exec_subOne_storeHdr_step (w := w)
        (base := base) (slot := sNumH) (dst := rVal) (src := rVal) (by decide) (by decide) b2 rv2
        h1_2 hnumH_fit (fits_hdr hw (by decide))
      obtain ⟨b4, -, rr34, m4, fm4⟩ := hrest
      exact ⟨x4, ⟨x3, e3, e4⟩, b4, rr34, m4, fm4⟩
    · obtain ⟨x3, x4, e3, e4, hrest⟩ := exec_addOne_storeHdr_step (w := w)
        (base := base) (slot := sNumH) (dst := rVal) (src := rVal) (by decide) (by decide) b2 rv2
        h1_2 hnumH_fit (fits_hdr hw (by decide))
      obtain ⟨b4, -, rr34, m4, fm4⟩ := hrest
      exact ⟨x4, ⟨x3, e3, e4⟩, b4, rr34, m4, fm4⟩
  obtain ⟨x4, ⟨_, e3, e4⟩, b4, hrest4⟩ := h34
  obtain ⟨rr34, mnum4, fm4⟩ := hrest4
  have hmf4 : MaintFrame P base x.mem x4.mem :=
    hmf1.trans fun a ha => (fm4 a (by wram_omega)).trans (congrFun m2 a)
  have hrr4 : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → x4.regs i = x.regs i :=
    fun i h1' h2' => (rr34 i h1' h2').trans ((rr2 i h1' h2').trans (rr1 i h1'))
  have hfm14 : ∀ a, a ≠ aInH P base + h → a ≠ base + sNumH → x4.mem a = x.mem a :=
    fun a ha1 ha2 => (fm4 a ha2).trans ((congrFun m2 a).trans (fm1 a ha1))
  have hfm4_ite : ∀ a, a ≠ base + sNumH →
      x4.mem a = if a = aInH P base + h then (if isAdd then 1 else 0) else x.mem a := by
    intro a ha
    rw [fm4 a ha, congrFun m2 a]
    by_cases h' : a = aInH P base + h
    · subst h'
      simp [minH1]
    · simp [h', fm1 a h']
  exact ⟨x4, ⟨fun htail => (e1.seq (e2.seq (e3.seq (e4.seq htail)))).mono (by omega),
    b4, hmf4, hrr4, mnum4, hfm14, hfm4_ite⟩⟩

private structure EdcsAdjHAddRes (isLeft : Bool) (P : Params) (w base h u v : ℕ)
    (x s s' : Data 48) : Prop where
  exec : ExecWithin w (adjHAddSideCode
    (if isLeft then pDegHL else pDegHR) (if isLeft then pPosHL else pPosHR)
    (if isLeft then pAdjHL else pAdjHR) (if isLeft then pActL else pActR)
    (if isLeft then pActLPos else pActRPos) (if isLeft then sActLCnt else sActRCnt)
    (if isLeft then pScanDegL else pScanDegR) (if isLeft then rU else rV)) s s' 68
  base_eq : s'.regs rBase = base
  regs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → s'.regs i = x.regs i
  frame : MaintFrame P base x.mem s'.mem
  adj : AdjSideInv (if isLeft then P.nL else P.nR) P.maxEdges P.betaScan
    (fun t => s'.mem ((if isLeft then aAdjHL P base else aAdjHR P base) + t))
    (fun k => s'.mem ((if isLeft then aPosHL P base else aPosHR P base) + k))
    (fun w' => s'.mem ((if isLeft then aDegHL P base else aDegHR P base) + w'))
    (fun w' => s'.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + w'))
    (fun k => x.mem ((if isLeft then aUEnd P base else aVEnd P base) + k))
    (Function.update (fun k => x.mem (aInH P base + k)) h 1)
  act : ActInv (if isLeft then P.nL else P.nR)
    (s'.mem (base + if isLeft then sActLCnt else sActRCnt))
    (fun i => s'.mem ((if isLeft then aActL P base else aActR P base) + i))
    (fun w' => s'.mem ((if isLeft then aActLPos P base else aActRPos P base) + w'))
    (fun w' => s'.mem ((if isLeft then aDegHL P base else aDegHR P base) + w'))
  deg_v : s'.mem ((if isLeft then aDegHL P base else aDegHR P base) + (if isLeft then u else v)) =
    x.mem ((if isLeft then aDegHL P base else aDegHR P base) + (if isLeft then u else v)) + 1
  scan_v : s'.mem ((if isLeft then aScanDegL P base else aScanDegR P base) +
    (if isLeft then u else v)) = max
    (x.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + (if isLeft then u else v)))
    (x.mem ((if isLeft then aDegHL P base else aDegHR P base) + (if isLeft then u else v)) + 1)
  deg_other : ∀ w' < (if isLeft then P.nL else P.nR), w' ≠ (if isLeft then u else v) →
    s'.mem ((if isLeft then aDegHL P base else aDegHR P base) + w') =
      x.mem ((if isLeft then aDegHL P base else aDegHR P base) + w') ∧
    s'.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + w') =
      x.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + w')
  step_frame : ∀ a, a ≠ base + (if isLeft then sActLCnt else sActRCnt) →
    (a < (if isLeft then aPosHL P base else aPosHR P base) ∨
      (if isLeft then aPosHR P base else aInM P base) ≤ a) →
    (a < (if isLeft then aDegHL P base else aDegHR P base) ∨
      (if isLeft then aMatchL P base else aMatchR P base) ≤ a) →
    (a < (if isLeft then aAdjHL P base else aAdjHR P base) ∨
      (if isLeft then aAdjHR P base else aHK P base) ≤ a) → s'.mem a = s.mem a

private theorem exec_edcs_adjHAddSide (isLeft : Bool) {P : Params} {w base h u v : ℕ}
    (hw : Fits w (P.wordBound base)) {x s : Data 48}
    (h1 : x.regs rOne = 1) (hh_reg : x.regs rH = h) (hu_reg : x.regs rU = u)
    (hv_reg : x.regs rV = v) (hbs_reg : x.regs rBetaScan = P.betaScan)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hh_lt : h < P.maxEdges) (hu_lt : u < P.nL) (hv_lt : v < P.nR)
    (hin0 : x.mem (aInH P base + h) = 0)
    (hu_eq : x.mem (aUEnd P base + h) = u) (hv_eq : x.mem (aVEnd P base + h) = v)
    (bs : s.regs rBase = base)
    (hrrs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → s.regs i = x.regs i)
    (hmfs : MaintFrame P base x.mem s.mem)
    (hreg_eq : ∀ a, (base + (if isLeft then sActLCnt else sActRCnt) = a ∨
      ((if isLeft then aPosHL P base else aPosHR P base) ≤ a ∧
        a < (if isLeft then aPosHR P base else aInM P base)) ∨
      ((if isLeft then aDegHL P base else aDegHR P base) ≤ a ∧
        a < (if isLeft then aMatchL P base else aMatchR P base)) ∨
      ((if isLeft then aAdjHL P base else aAdjHR P base) ≤ a ∧
        a < (if isLeft then aAdjHR P base else aHK P base))) → s.mem a = x.mem a)
    (hd_lt : x.mem ((if isLeft then aDegHL P base else aDegHR P base) +
      (if isLeft then u else v)) < P.betaScan) :
    ∃ s' : Data 48, EdcsAdjHAddRes isLeft P w base h u v x s s' := by
  obtain ⟨hadj_s, hact_s⟩ := edcs_adjAct_of_eq isLeft hp hs hreg_eq
  have hd_eq : s.mem ((if isLeft then aDegHL P base else aDegHR P base) +
      (if isLeft then u else v)) = x.mem ((if isLeft then aDegHL P base else aDegHR P base) +
      (if isLeft then u else v)) := by
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreg_eq ⊢ <;>
      exact hreg_eq _ (by wram_omega)
  have hsc_eq : s.mem ((if isLeft then aScanDegL P base else aScanDegR P base) +
      (if isLeft then u else v)) = x.mem ((if isLeft then aScanDegL P base else aScanDegR P base) +
      (if isLeft then u else v)) := by
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreg_eq ⊢ <;>
      exact hreg_eq _ (by wram_omega)
  obtain ⟨s', e', bs', rrs', hrest1⟩ :=
    exec_adjHAddSideCode (w := w) (scanPtr := if isLeft then pScanDegL else pScanDegR)
      (v := if isLeft then u else v)
      (vReg := if isLeft then rU else rV) (by cases isLeft <;> decide) bs
      ((hrrs rOne (by decide) (by decide) (by decide) (by decide)).trans h1)
      (by
        cases isLeft
        · exact (hrrs rV (by decide) (by decide) (by decide) (by decide)).trans hv_reg
        · exact (hrrs rU (by decide) (by decide) (by decide) (by decide)).trans hu_reg)
      ((hrrs rH (by decide) (by decide) (by decide) (by decide)).trans hh_reg)
      ((hrrs rBetaScan (by decide) (by decide) (by decide) (by decide)).trans hbs_reg)
      (by cases isLeft <;> assumption) hh_lt (hd_eq.symm ▸ hd_lt)
      (by cases isLeft <;> assumption) hin0 (edcs_adjMemSpec isLeft hw (hmfs.hdr hhdr))
      (by cases isLeft <;> exact (hmfs.hdr hhdr).ptr_eq (by decide) (by decide) rfl)
      (by
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          exact ⟨by wram_omega, fun _ _ => ⟨by wram_omega, by wram_omega, by wram_omega⟩,
            fun _ _ => by wram_omega, fun _ _ => by wram_omega⟩)
      ⟨fits_hdr hw (by cases isLeft <;> decide), by
        have hfk := fits_aHK hw
        cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> wram_omega⟩
      hadj_s hact_s
  obtain ⟨hadj', hact', hdv', hrest2⟩ := hrest1
  obtain ⟨hscv', hd_oth', fm'⟩ := hrest2
  have hslot : (if isLeft then u else v) * P.betaScan +
      s.mem ((if isLeft then aDegHL P base else aDegHR P base) + (if isLeft then u else v)) <
      (if isLeft then P.nL else P.nR) * P.betaScan := by
    rw [hd_eq]
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hd_lt ⊢ <;> stride_omega
  refine ⟨s', ⟨e', bs', fun i h1' h2' h3' h4' => (rrs' i h1' h2' h3' h4').trans
      (hrrs i h1' h2' h3' h4'), hmfs.trans fun a ha => ?_, hadj', hact',
    hdv'.trans (by rw [hd_eq]), hscv'.trans (by rw [hd_eq, hsc_eq]), fun w' hw' hne => ?_,
    fun a h1' h2' h3' h4' => ?_⟩⟩
  · cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hslot fm' <;>
      exact fm' a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)
        (fun _ _ => by wram_omega) (fun _ _ => by wram_omega)
  · obtain ⟨h1', h2'⟩ := hd_oth' w' hw' hne
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreg_eq hw' h1' h2' ⊢ <;>
      exact ⟨h1'.trans (hreg_eq _ (by wram_omega)), h2'.trans (hreg_eq _ (by wram_omega))⟩
  · cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' h4' hslot fm' <;>
      exact fm' a h1' (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)
        (fun _ _ => by wram_omega) (fun _ _ => by wram_omega)

private structure EdcsPushOvRes (isLeft : Bool) (P : Params) (w base u v : ℕ)
    (x s s' : Data 48) : Prop where
  exec : ExecWithin w (pushStackCode
    (if isLeft then pInOvL else pInOvR) (if isLeft then pOvStackL else pOvStackR)
    (if isLeft then sOvLLen else sOvRLen) (if isLeft then rU else rV)) s s' 26
  base_eq : s'.regs rBase = base
  regs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → s'.regs i = x.regs i
  frame : MaintFrame P base x.mem s'.mem
  stack : StackInv (if isLeft then P.nL else P.nR)
    (s'.mem (base + if isLeft then sOvLLen else sOvRLen))
    (fun i => s'.mem ((if isLeft then aOvStackL P base else aOvStackR P base) + i))
    (fun w' => s'.mem ((if isLeft then aInOvL P base else aInOvR P base) + w'))
  flag_one : s'.mem ((if isLeft then aInOvL P base else aInOvR P base) +
    (if isLeft then u else v)) = 1
  len_le : s'.mem (base + if isLeft then sOvLLen else sOvRLen) ≤
    x.mem (base + if isLeft then sOvLLen else sOvRLen) + 1
  step_frame : ∀ a, a ≠ base + (if isLeft then sOvLLen else sOvRLen) →
    a ≠ (if isLeft then aInOvL P base else aInOvR P base) + (if isLeft then u else v) →
    (a < (if isLeft then aOvStackL P base else aOvStackR P base) ∨
      (if isLeft then aInOvL P base else aInOvR P base) ≤ a) → s'.mem a = s.mem a

private theorem exec_edcs_pushOvSide (isLeft : Bool) {P : Params} {w base u v : ℕ}
    (hw : Fits w (P.wordBound base)) {x s : Data 48}
    (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hu_reg : x.regs rU = u) (hv_reg : x.regs rV = v)
    (hhdr : HdrInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hu_lt : u < P.nL) (hv_lt : v < P.nR)
    (bs : s.regs rBase = base)
    (hrrs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → s.regs i = x.regs i)
    (hmfs : MaintFrame P base x.mem s.mem)
    (hreg_eq : ∀ a, (base + (if isLeft then sOvLLen else sOvRLen) = a ∨
      ((if isLeft then aOvStackL P base else aOvStackR P base) ≤ a ∧
        a < (if isLeft then aScStackL P base else aScStackR P base))) → s.mem a = x.mem a) :
    ∃ s' : Data 48, EdcsPushOvRes isLeft P w base u v x s s' := by
  have hfk := fits_aHK hw
  have hhdrs := hmfs.hdr hhdr
  have hov_s := edcs_stackInv_of_eq true isLeft hs (by simpa only [↓reduceIte] using hreg_eq)
  simp only [↓reduceIte] at hov_s
  obtain ⟨hsf, hlen_d, hptrs⟩ := edcs_workStack_disj true isLeft P base
  simp only [↓reduceIte] at hsf hlen_d hptrs
  obtain ⟨s', e', bs', rrs', hrest⟩ := exec_pushStackCode (w := w)
    (base := base) (flagPtrSlot := if isLeft then pInOvL else pInOvR)
    (stackPtrSlot := if isLeft then pOvStackL else pOvStackR)
    (lenSlot := if isLeft then sOvLLen else sOvRLen) (cap := if isLeft then P.nL else P.nR)
    (v := if isLeft then u else v)
    (sBase := if isLeft then aOvStackL P base else aOvStackR P base)
    (fBase := if isLeft then aInOvL P base else aInOvR P base)
    (vReg := if isLeft then rU else rV) (by cases isLeft <;> decide) bs
    ((hrrs rZero (by decide) (by decide) (by decide) (by decide)).trans h0)
    ((hrrs rOne (by decide) (by decide) (by decide) (by decide)).trans h1)
    (by
      cases isLeft
      · exact (hrrs rV (by decide) (by decide) (by decide) (by decide)).trans hv_reg
      · exact (hrrs rU (by decide) (by decide) (by decide) (by decide)).trans hu_reg)
    (by cases isLeft <;> assumption)
    (by cases isLeft <;> exact hhdrs.ptr_eq (by decide) (by decide) rfl)
    (by cases isLeft <;> exact hhdrs.ptr_eq (by decide) (by decide) rfl)
    hsf hlen_d hptrs
    hov_s ⟨fits_hdr hw (by cases isLeft <;> decide), fits_hdr hw (by cases isLeft <;> decide),
      fits_hdr hw (by cases isLeft <;> decide)⟩
    (by cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by wram_omega, by wram_omega⟩)
  obtain ⟨hst', hflag', hlen', fm'⟩ := hrest
  rw [hreg_eq _ (Or.inl rfl)] at hlen'
  refine ⟨s', ⟨e', bs', fun i h1' h2' h3' h4' => (rrs' i h1' h2').trans (hrrs i h1' h2' h3' h4'),
    hmfs.trans fun a ha => ?_, hst', hflag', hlen', fun a h1' h2' h3' => ?_⟩⟩
  · cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at fm' <;>
      exact fm' a (by wram_omega) (by wram_omega) (fun _ _ => by wram_omega)
  · cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' fm' <;>
      exact fm' a h1' h2' (fun _ _ => by wram_omega)

/-- Execution certificate for `addToHCode`: inserts alive non-`H` edge `h = (u, v)` into `H`,
pushes `u` and `v` onto the overfull stacks in `≤ 200` `Basis.standard` steps while preserving
`MaintFrame` and `SubgraphInv`, and drops `memPotMaint` by at least `320` whenever
`degH(u) + degH(v) < P.betaScan`. -/
theorem exec_addToHCode {P : Params} {w base h u v : ℕ}
    (hw : Fits w (P.wordBound base)) {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hh_reg : x.regs rH = h) (hu_reg : x.regs rU = u) (hv_reg : x.regs rV = v)
    (hbs_reg : x.regs rBetaScan = P.betaScan)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hh_lt : h < P.maxEdges) (hal : x.mem (aAlive P base + h) = 1)
    (hin0 : x.mem (aInH P base + h) = 0)
    (hu_eq : x.mem (aUEnd P base + h) = u) (hv_eq : x.mem (aVEnd P base + h) = v)
    (hdu_lt : x.mem (aDegHL P base + u) < P.betaScan)
    (hdv_lt : x.mem (aDegHR P base + v) < P.betaScan) :
    ∃ y : Data 48, ExecWithin w addToHCode x y 200 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → y.regs i = x.regs i) ∧
      MaintFrame P base x.mem y.mem ∧
      SubgraphInv P base y.mem ∧
      y.mem (aInH P base + h) = 1 ∧
      (∀ k < P.maxEdges, k ≠ h → y.mem (aInH P base + k) = x.mem (aInH P base + k)) ∧
      y.mem (aDegHL P base + u) = x.mem (aDegHL P base + u) + 1 ∧
      y.mem (aDegHR P base + v) = x.mem (aDegHR P base + v) + 1 ∧
      (∀ u' < P.nL, u' ≠ u → y.mem (aDegHL P base + u') = x.mem (aDegHL P base + u')) ∧
      (∀ v' < P.nR, v' ≠ v → y.mem (aDegHR P base + v') = x.mem (aDegHR P base + v')) ∧
      (∀ u' < P.nL, x.mem (aScanDegL P base + u') ≤ y.mem (aScanDegL P base + u') ∧
        y.mem (aScanDegL P base + u') - y.mem (aDegHL P base + u') ≤
          x.mem (aScanDegL P base + u') - x.mem (aDegHL P base + u')) ∧
      (∀ v' < P.nR, x.mem (aScanDegR P base + v') ≤ y.mem (aScanDegR P base + v') ∧
        y.mem (aScanDegR P base + v') - y.mem (aDegHR P base + v') ≤
          x.mem (aScanDegR P base + v') - x.mem (aDegHR P base + v')) ∧
      y.mem (aInOvL P base + u) = 1 ∧ y.mem (aInOvR P base + v) = 1 ∧
      (∀ u' < P.nL, x.mem (aInOvL P base + u') = 1 → y.mem (aInOvL P base + u') = 1) ∧
      (∀ v' < P.nR, x.mem (aInOvR P base + v') = 1 → y.mem (aInOvR P base + v') = 1) ∧
      (∀ u' < P.nL, y.mem (aInScL P base + u') = x.mem (aInScL P base + u')) ∧
      (∀ v' < P.nR, y.mem (aInScR P base + v') = x.mem (aInScR P base + v')) ∧
      (x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v) < P.betaScan →
        320 + memPotMaint P base y.mem ≤ memPotMaint P base x.mem) := by
  have hfk := fits_aHK hw
  have hu_lt : u < P.nL := hu_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).1
  have hv_lt : v < P.nR := hv_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).2
  have hnumH_lt : x.mem (base + sNumH) < x.mem (base + sNumG) := by
    rw [hs.numH_eq, hp.numG_eq]
    exact Finset.card_lt_card ⟨fun k hk => Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hs.inH_alive k (Finset.mem_filter.mp hk).2⟩,
      fun hsub => Nat.zero_ne_one (hin0.symm.trans
        (Finset.mem_filter.mp (hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ ⟨h, hh_lt⟩, hal⟩))).2)⟩
  have hnumH_le_m : x.mem (base + sNumH) < P.maxEdges :=
    lt_of_lt_of_le hnumH_lt (hp.numG_eq ▸ (Finset.card_le_univ _).trans_eq (by simp))
  obtain ⟨x4, s4⟩ := exec_updateInH_numH_step true hw hb h0 h1 hh_reg hhdr hh_lt (by
    simp only [↓reduceIte]
    wram_omega)
  obtain ⟨x5, s5⟩ := exec_edcs_adjHAddSide true hw h1 hh_reg hu_reg hv_reg hbs_reg hhdr hp hs hh_lt
    hu_lt hv_lt hin0 hu_eq hv_eq s4.base_eq (fun i h1' h2' _ _ => s4.regs i h1' h2') s4.frame
    (fun a ha => by
      simp only [↓reduceIte] at ha
      exact s4.mem_frame a (by wram_omega) (by wram_omega)) hdu_lt
  have hf54 := s5.step_frame
  simp only [↓reduceIte] at hf54
  obtain ⟨x6, s6⟩ := exec_edcs_adjHAddSide false hw h1 hh_reg hu_reg hv_reg hbs_reg hhdr hp hs hh_lt
    hu_lt hv_lt hin0 hu_eq hv_eq s5.base_eq s5.regs s5.frame
    (fun a ha => by
      simp only [Bool.false_eq_true, ↓reduceIte] at ha
      exact (hf54 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)).trans
        (s4.mem_frame a (by wram_omega) (by wram_omega))) hdv_lt
  have hf65 := s6.step_frame
  simp only [Bool.false_eq_true, ↓reduceIte] at hf65
  have hfm_st6 := edcs_edgeOp_stack_frame hh_lt hf65 hf54 s4.mem_frame
  obtain ⟨x7, s7⟩ := exec_edcs_pushOvSide true hw h0 h1 hu_reg hv_reg hhdr hs hu_lt hv_lt s6.base_eq
    s6.regs s6.frame (fun a ha => by
      simp only [↓reduceIte] at ha
      exact hfm_st6 a (by wram_omega))
  have hf76 := s7.step_frame
  simp only [↓reduceIte] at hf76
  obtain ⟨y, s8⟩ := exec_edcs_pushOvSide false hw h0 h1 hu_reg hv_reg hhdr hs hu_lt hv_lt s7.base_eq
    s7.regs s7.frame (fun a ha => by
      simp only [Bool.false_eq_true, ↓reduceIte] at ha
      exact (hf76 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
        (hfm_st6 a (by wram_omega)))
  have hfy7 := s8.step_frame
  simp only [Bool.false_eq_true, ↓reduceIte] at hfy7
  have he_exec : ExecWithin w addToHCode x y 200 :=
    (s4.exec (s5.exec.seq (s6.exec.seq (s7.exec.seq s8.exec)))).mono (by omega)
  obtain ⟨hy4, hL_y5, hR_y6, hsc_eq⟩ :=
    edcs_edgeOp_region_frame true hu_lt hv_lt hfy7 hf76 hf65 hf54 hfm_st6
  obtain ⟨hinH_y, hnumH_y, hnumH_card⟩ := edcs_inH_numH_update true hs hh_lt hin0 hy4 s4.numH
    s4.mem_ite
  simp only [↓reduceIte] at hinH_y hnumH_y hsc_eq
  have hst7 : StackInv P.nL (x7.mem (base + sOvLLen))
      (fun i => x7.mem (aOvStackL P base + i)) (fun w' => x7.mem (aInOvL P base + w')) := s7.stack
  have _ := hst7.len_le
  have _ := hs.scLLen_le
  have _ := hs.scRLen_le
  have hsub_y : SubgraphInv P base y.mem := edcs_sub_from_steps hs hinH_y (Or.inr rfl)
    (fun _ => hal) hnumH_card s8.frame hL_y5 hR_y6 s5.adj s6.adj s5.act s6.act
    (hst7.of_eq (hfy7 _ (by wram_omega) (by wram_omega) (by wram_omega))
      (fun _ _ => hfy7 _ (by wram_omega) (by wram_omega) (by wram_omega))
      (fun _ _ => hfy7 _ (by wram_omega) (by wram_omega) (by wram_omega)))
    s8.stack
    (hs.scLStack.of_eq (hsc_eq _ (Or.inl rfl))
      (fun _ _ => hsc_eq _ (by wram_omega)) (fun _ _ => hsc_eq _ (by wram_omega)))
    (hs.scRStack.of_eq (hsc_eq _ (Or.inr (Or.inl rfl)))
      (fun _ _ => hsc_eq _ (by wram_omega)) (fun _ _ => hsc_eq _ (by wram_omega)))
  have hdu_y : y.mem (aDegHL P base + u) = x.mem (aDegHL P base + u) + 1 :=
    (hL_y5 _ (by wram_omega)).trans s5.deg_v
  have hdv_y : y.mem (aDegHR P base + v) = x.mem (aDegHR P base + v) + 1 :=
    (hR_y6 _ (by wram_omega)).trans s6.deg_v
  have hdL_oth_y : ∀ u' < P.nL, u' ≠ u → y.mem (aDegHL P base + u') = x.mem (aDegHL P base + u') :=
    fun u' hu' hne => (hL_y5 _ (by wram_omega)).trans (s5.deg_other u' hu' hne).1
  have hdR_oth_y : ∀ v' < P.nR, v' ≠ v → y.mem (aDegHR P base + v') = x.mem (aDegHR P base + v') :=
    fun v' hv' hne => (hR_y6 _ (by wram_omega)).trans (s6.deg_other v' hv' hne).1
  have hsc_y {cap v0 dB scB : ℕ} (hge : x.mem (dB + v0) ≤ x.mem (scB + v0))
      (hd0 : y.mem (dB + v0) = x.mem (dB + v0) + 1)
      (hsc0 : y.mem (scB + v0) = max (x.mem (scB + v0)) (x.mem (dB + v0) + 1))
      (hoth : ∀ w' < cap, w' ≠ v0 →
        y.mem (dB + w') = x.mem (dB + w') ∧ y.mem (scB + w') = x.mem (scB + w')) w'
      (hw' : w' < cap) :
      x.mem (scB + w') ≤ y.mem (scB + w') ∧
        y.mem (scB + w') - y.mem (dB + w') ≤ x.mem (scB + w') - x.mem (dB + w') :=
    if heq : w' = v0 then heq ▸ ⟨by omega, by omega⟩
    else match hoth w' hw' heq with | ⟨h1', h2'⟩ => h1'.symm ▸ h2'.symm ▸ ⟨le_rfl, le_rfl⟩
  have hscL_y := hsc_y (hs.scanDegL_ge ⟨u, hu_lt⟩) hdu_y ((hL_y5 _ (by wram_omega)).trans s5.scan_v)
    fun u' hu' hne =>
      ⟨hdL_oth_y u' hu' hne, (hL_y5 _ (by wram_omega)).trans (s5.deg_other u' hu' hne).2⟩
  have hscR_y := hsc_y (hs.scanDegR_ge ⟨v, hv_lt⟩) hdv_y ((hR_y6 _ (by wram_omega)).trans s6.scan_v)
    fun v' hv' hne =>
      ⟨hdR_oth_y v' hv' hne, (hR_y6 _ (by wram_omega)).trans (s6.deg_other v' hv' hne).2⟩
  have hinOvL_uy : y.mem (aInOvL P base + u) = 1 :=
    (hfy7 _ (by wram_omega) (by wram_omega) (by wram_omega)).trans s7.flag_one
  refine ⟨y, he_exec, s8.base_eq, s8.regs, s8.frame, hsub_y, by simp [hinH_y h hh_lt],
    fun k hk hne => by simp [hinH_y k hk, hne], hdu_y, hdv_y, hdL_oth_y, hdR_oth_y, hscL_y, hscR_y,
    hinOvL_uy, s8.flag_one,
    fun u' hu' h1' => if heq : u' = u then heq ▸ hinOvL_uy else
      ((hfy7 _ (by wram_omega) (by wram_omega) (by wram_omega)).trans
        ((hf76 _ (by wram_omega) (by omega) (by wram_omega)).trans
          (hfm_st6 _ (by wram_omega)))).trans h1',
    fun v' hv' h1' => if heq : v' = v then heq ▸ s8.flag_one else
      ((hfy7 _ (by wram_omega) (by omega) (by wram_omega)).trans
        ((hf76 _ (by wram_omega) (by wram_omega) (by wram_omega)).trans
          (hfm_st6 _ (by wram_omega)))).trans h1',
    fun _ _ => hsc_eq _ (by wram_omega), fun _ _ => hsc_eq _ (by wram_omega), fun hsum_lt =>
      potMaint_addToH hu_lt hv_lt (s8.frame _ (by wram_omega)) hnumH_y hnumH_lt hdu_y hdv_y
        hdL_oth_y hdR_oth_y (fun u' hu' => (hscL_y u' hu').2) (fun v' hv' => (hscR_y v' hv').2)
        ((hfy7 _ (by wram_omega) (by wram_omega) (by wram_omega)).trans_le s7.len_le) s8.len_le
        (hsc_eq _ (Or.inl rfl)) (hsc_eq _ (Or.inr (Or.inl rfl))) hsum_lt⟩

private structure EdcsAdjHRemRes (isLeft : Bool) (P : Params) (w base h u v : ℕ)
    (x s s' : Data 48) : Prop where
  exec : ExecWithin w (adjHRemSideCode
    (if isLeft then pDegHL else pDegHR) (if isLeft then pPosHL else pPosHR)
    (if isLeft then pAdjHL else pAdjHR) (if isLeft then pActL else pActR)
    (if isLeft then pActLPos else pActRPos) (if isLeft then sActLCnt else sActRCnt)
    (if isLeft then rU else rV)) s s' 78
  base_eq : s'.regs rBase = base
  regs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
    i ≠ rTmp1 → s'.regs i = x.regs i
  frame : MaintFrame P base x.mem s'.mem
  adj : AdjSideInv (if isLeft then P.nL else P.nR) P.maxEdges P.betaScan
    (fun t => s'.mem ((if isLeft then aAdjHL P base else aAdjHR P base) + t))
    (fun k => s'.mem ((if isLeft then aPosHL P base else aPosHR P base) + k))
    (fun w' => s'.mem ((if isLeft then aDegHL P base else aDegHR P base) + w'))
    (fun w' => s'.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + w'))
    (fun k => x.mem ((if isLeft then aUEnd P base else aVEnd P base) + k))
    (Function.update (fun k => x.mem (aInH P base + k)) h 0)
  act : ActInv (if isLeft then P.nL else P.nR)
    (s'.mem (base + if isLeft then sActLCnt else sActRCnt))
    (fun i => s'.mem ((if isLeft then aActL P base else aActR P base) + i))
    (fun w' => s'.mem ((if isLeft then aActLPos P base else aActRPos P base) + w'))
    (fun w' => s'.mem ((if isLeft then aDegHL P base else aDegHR P base) + w'))
  deg_pos : 1 ≤ x.mem ((if isLeft then aDegHL P base else aDegHR P base) +
    (if isLeft then u else v))
  deg_v : s'.mem ((if isLeft then aDegHL P base else aDegHR P base) + (if isLeft then u else v)) =
    x.mem ((if isLeft then aDegHL P base else aDegHR P base) + (if isLeft then u else v)) - 1
  deg_other : ∀ w' < (if isLeft then P.nL else P.nR), w' ≠ (if isLeft then u else v) →
    s'.mem ((if isLeft then aDegHL P base else aDegHR P base) + w') =
      x.mem ((if isLeft then aDegHL P base else aDegHR P base) + w')
  scan_eq : ∀ w' < (if isLeft then P.nL else P.nR),
    s'.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + w') =
      x.mem ((if isLeft then aScanDegL P base else aScanDegR P base) + w')
  adj_pre : ∀ q < x.mem ((if isLeft then aPosHL P base else aPosHR P base) + h),
    s'.mem ((if isLeft then aAdjHL P base else aAdjHR P base) +
      ((if isLeft then u else v) * P.betaScan + q)) =
    x.mem ((if isLeft then aAdjHL P base else aAdjHR P base) +
      ((if isLeft then u else v) * P.betaScan + q))
  step_frame : ∀ a, a ≠ base + (if isLeft then sActLCnt else sActRCnt) →
    (a < (if isLeft then aPosHL P base else aPosHR P base) ∨
      (if isLeft then aPosHR P base else aInM P base) ≤ a) →
    (a < (if isLeft then aDegHL P base else aDegHR P base) ∨
      (if isLeft then aMatchL P base else aMatchR P base) ≤ a) →
    (a < (if isLeft then aAdjHL P base else aAdjHR P base) ∨
      (if isLeft then aAdjHR P base else aHK P base) ≤ a) → s'.mem a = s.mem a

private theorem exec_edcs_adjHRemSide (isLeft : Bool) {P : Params} {w base h u v : ℕ}
    (hw : Fits w (P.wordBound base)) {x s : Data 48}
    (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1) (hh_reg : x.regs rH = h)
    (hu_reg : x.regs rU = u) (hv_reg : x.regs rV = v) (hbs_reg : x.regs rBetaScan = P.betaScan)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hh_lt : h < P.maxEdges) (hu_lt : u < P.nL) (hv_lt : v < P.nR)
    (hin1 : x.mem (aInH P base + h) = 1)
    (hu_eq : x.mem (aUEnd P base + h) = u) (hv_eq : x.mem (aVEnd P base + h) = v)
    (bs : s.regs rBase = base)
    (hrrs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
      i ≠ rTmp1 → s.regs i = x.regs i)
    (hmfs : MaintFrame P base x.mem s.mem)
    (hreg_eq : ∀ a, (base + (if isLeft then sActLCnt else sActRCnt) = a ∨
      ((if isLeft then aPosHL P base else aPosHR P base) ≤ a ∧
        a < (if isLeft then aPosHR P base else aInM P base)) ∨
      ((if isLeft then aDegHL P base else aDegHR P base) ≤ a ∧
        a < (if isLeft then aMatchL P base else aMatchR P base)) ∨
      ((if isLeft then aAdjHL P base else aAdjHR P base) ≤ a ∧
        a < (if isLeft then aAdjHR P base else aHK P base))) → s.mem a = x.mem a) :
    ∃ s' : Data 48, EdcsAdjHRemRes isLeft P w base h u v x s s' := by
  obtain ⟨hadj_s, hact_s⟩ := edcs_adjAct_of_eq isLeft hp hs hreg_eq
  obtain ⟨s', e', bs', rrs', hrest1⟩ :=
    exec_adjHRemSideCode (w := w) (v := if isLeft then u else v)
      (vReg := if isLeft then rU else rV) (by cases isLeft <;> decide) bs
      ((hrrs rZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        h0)
      ((hrrs rOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h1)
      (by
        cases isLeft
        · exact (hrrs rV (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hv_reg
        · exact (hrrs rU (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide)).trans hu_reg)
      ((hrrs rH (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hh_reg)
      ((hrrs rBetaScan (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide)).trans hbs_reg)
      hh_lt (by cases isLeft <;> assumption) hin1
      (edcs_adjMemSpec isLeft hw (hmfs.hdr hhdr)) hadj_s hact_s
  obtain ⟨hadj', hact', hd_pos', hrest2⟩ := hrest1
  obtain ⟨hdv', hd_oth', hadj_pre', fm'⟩ := hrest2
  have hd_eq : s.mem ((if isLeft then aDegHL P base else aDegHR P base) +
      (if isLeft then u else v)) = x.mem ((if isLeft then aDegHL P base else aDegHR P base) +
      (if isLeft then u else v)) := by
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreg_eq ⊢ <;>
      exact hreg_eq _ (by wram_omega)
  refine ⟨s', ⟨e', bs', fun i h1' h2' h3' h4' h5' h6' => (rrs' i h1' h2' h3' h4' h5' h6').trans
      (hrrs i h1' h2' h3' h4' h5' h6'), hmfs.trans fun a ha => ?_, hadj', hact',
    hd_eq ▸ hd_pos', hdv'.trans (by rw [hd_eq]), fun w' hw' hne => ?_, fun w' hw' => ?_,
    fun q hq => ?_, fun a h1' h2' h3' h4' => ?_⟩⟩
  · cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at fm' <;>
      exact fm' a (by wram_omega) (by wram_omega) (fun _ _ => by wram_omega)
        (fun _ _ => by wram_omega) (fun _ _ => by wram_omega) (fun _ _ => by wram_omega)
  · cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreg_eq hw' hd_oth' ⊢ <;>
      exact (hd_oth' w' hw' hne).trans (hreg_eq _ (by wram_omega))
  · cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreg_eq hw' fm' ⊢ <;>
      exact (fm' _ (by wram_omega) (by wram_omega) (fun _ _ => by wram_omega)
        (fun _ _ => by wram_omega) (fun _ _ => by wram_omega) (fun _ _ => by wram_omega)).trans
        (hreg_eq _ (by wram_omega))
  · cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreg_eq hq hadj_pre' ⊢
    · have hp_lt : x.mem (aPosHR P base + h) < x.mem (aDegHR P base + v) :=
        hv_eq ▸ (hs.posHR_valid ⟨h, hh_lt⟩ hin1).1
      have hdeg_le := hs.degHR_le ⟨v, hv_lt⟩
      have hq_lt : v * P.betaScan + q < P.nR * P.betaScan := by stride_omega
      exact (hadj_pre' q (by rwa [hreg_eq _ (by wram_omega)])).trans (hreg_eq _ (by wram_omega))
    · have hp_lt : x.mem (aPosHL P base + h) < x.mem (aDegHL P base + u) :=
        hu_eq ▸ (hs.posHL_valid ⟨h, hh_lt⟩ hin1).1
      have hdeg_le := hs.degHL_le ⟨u, hu_lt⟩
      have hq_lt : u * P.betaScan + q < P.nL * P.betaScan := by stride_omega
      exact (hadj_pre' q (by rwa [hreg_eq _ (by wram_omega)])).trans (hreg_eq _ (by wram_omega))
  · cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' h4' fm' <;>
      exact fm' a h1' (by wram_omega) (fun _ _ => by wram_omega) (fun _ _ => by wram_omega)
        (fun _ _ => by wram_omega) (fun _ _ => by wram_omega)

private structure EdcsMaybePushScRes (isLeft : Bool) (P : Params) (w base u v : ℕ)
    (x s s' : Data 48) : Prop where
  exec : ExecWithin w (maybePushScCode
    (if isLeft then pScanDegL else pScanDegR) (if isLeft then pDegHL else pDegHR)
    (if isLeft then pInScL else pInScR) (if isLeft then pScStackL else pScStackR)
    (if isLeft then sScLLen else sScRLen) (if isLeft then rU else rV)) s s' 40
  base_eq : s'.regs rBase = base
  regs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
    i ≠ rTmp1 → s'.regs i = x.regs i
  frame : MaintFrame P base x.mem s'.mem
  stack : StackInv (if isLeft then P.nL else P.nR)
    (s'.mem (base + if isLeft then sScLLen else sScRLen))
    (fun i => s'.mem ((if isLeft then aScStackL P base else aScStackR P base) + i))
    (fun w' => s'.mem ((if isLeft then aInScL P base else aInScR P base) + w'))
  queued_of_gt : P.gamma < s.mem ((if isLeft then aScanDegL P base else aScanDegR P base) +
    (if isLeft then u else v)) - s.mem ((if isLeft then aDegHL P base else aDegHR P base) +
    (if isLeft then u else v)) →
    s'.mem ((if isLeft then aInScL P base else aInScR P base) + (if isLeft then u else v)) = 1
  mono_flag : x.mem ((if isLeft then aInScL P base else aInScR P base) +
    (if isLeft then u else v)) = 1 →
    s'.mem ((if isLeft then aInScL P base else aInScR P base) + (if isLeft then u else v)) = 1
  len_le : s'.mem (base + if isLeft then sScLLen else sScRLen) ≤
    x.mem (base + if isLeft then sScLLen else sScRLen) + 1
  step_frame : ∀ a, a ≠ base + (if isLeft then sScLLen else sScRLen) →
    a ≠ (if isLeft then aInScL P base else aInScR P base) + (if isLeft then u else v) →
    (a < (if isLeft then aScStackL P base else aScStackR P base) ∨
      (if isLeft then aInScL P base else aInScR P base) ≤ a) → s'.mem a = s.mem a

private theorem exec_edcs_maybePushScSide (isLeft : Bool) {P : Params} {w base u v : ℕ}
    (hw : Fits w (P.wordBound base)) {x s : Data 48}
    (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hu_reg : x.regs rU = u) (hv_reg : x.regs rV = v) (hg_reg : x.regs rGamma = P.gamma)
    (hhdr : HdrInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hu_lt : u < P.nL) (hv_lt : v < P.nR)
    (bs : s.regs rBase = base)
    (hrrs : ∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
      i ≠ rTmp1 → s.regs i = x.regs i)
    (hmfs : MaintFrame P base x.mem s.mem)
    (hreg_eq : ∀ a, (base + (if isLeft then sScLLen else sScRLen) = a ∨
      ((if isLeft then aScStackL P base else aScStackR P base) ≤ a ∧
        a < (if isLeft then aRightBase P base else aAdjHL P base))) → s.mem a = x.mem a)
    (hsc_eq : s.mem ((if isLeft then aScanDegL P base else aScanDegR P base) +
      (if isLeft then u else v)) = x.mem ((if isLeft then aScanDegL P base else aScanDegR P base) +
      (if isLeft then u else v))) :
    ∃ s' : Data 48, EdcsMaybePushScRes isLeft P w base u v x s s' := by
  have hfk := fits_aHK hw
  have hbeta := P.hBeta
  have hhdrs := hmfs.hdr hhdr
  have hsc_s := edcs_stackInv_of_eq false isLeft hs
    (by simpa only [Bool.false_eq_true, ↓reduceIte] using hreg_eq)
  simp only [Bool.false_eq_true, ↓reduceIte] at hsc_s
  obtain ⟨hsf, hlen_d, hptrs⟩ := edcs_workStack_disj false isLeft P base
  simp only [Bool.false_eq_true, ↓reduceIte] at hsf hlen_d hptrs
  have hfit_diff : Fits w (s.mem ((if isLeft then aScanDegL P base else aScanDegR P base) +
      (if isLeft then u else v)) - s.mem ((if isLeft then aDegHL P base else aDegHR P base) +
      (if isLeft then u else v))) := by
    rw [hsc_eq]
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · have := hs.scanDegR_le ⟨v, hv_lt⟩
      wram_omega
    · have := hs.scanDegL_le ⟨u, hu_lt⟩
      wram_omega
  have hrr (i : Fin 48) (h1' : i ≠ rPtr := by decide) (h2' : i ≠ rVal := by decide)
      (h3' : i ≠ rVal2 := by decide) (h4' : i ≠ rVal3 := by decide)
      (h5' : i ≠ rVal4 := by decide) (h6' : i ≠ rTmp1 := by decide) : s.regs i = x.regs i :=
    hrrs i h1' h2' h3' h4' h5' h6'
  obtain ⟨s', e', bs', rrs', hrest⟩ := exec_maybePushScCode (w := w)
    (scanPtr := if isLeft then pScanDegL else pScanDegR)
    (degPtr := if isLeft then pDegHL else pDegHR)
    (vReg := if isLeft then rU else rV) (by cases isLeft <;> decide) bs
    ((hrr rZero).trans h0) ((hrr rOne).trans h1)
    (by
      cases isLeft
      · exact (hrr rV).trans hv_reg
      · exact (hrr rU).trans hu_reg)
    ((hrr rGamma).trans hg_reg) (by cases isLeft <;> assumption)
    ⟨by cases isLeft <;> exact hhdrs.ptr_eq (by decide) (by decide) rfl,
     by cases isLeft <;> exact hhdrs.ptr_eq (by decide) (by decide) rfl,
     by cases isLeft <;> exact hhdrs.ptr_eq (by decide) (by decide) rfl,
     by cases isLeft <;> exact hhdrs.ptr_eq (by decide) (by decide) rfl⟩
    hsf hlen_d hptrs hsc_s
    ⟨fits_hdr hw (by cases isLeft <;> decide), fits_hdr hw (by cases isLeft <;> decide),
     fits_hdr hw (by cases isLeft <;> decide), fits_hdr hw (by cases isLeft <;> decide),
     fits_hdr hw (by cases isLeft <;> decide)⟩
    (by cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by wram_omega, by wram_omega, by wram_omega, by wram_omega⟩)
    hfit_diff
  obtain ⟨hst', hgt', hmono', hlen', fm'⟩ := hrest
  rw [hreg_eq _ (Or.inl rfl)] at hlen'
  clear hfk hbeta hhdrs hsc_s hsf hlen_d hptrs hfit_diff hrr
  have hflag_eq : s.mem ((if isLeft then aInScL P base else aInScR P base) +
      (if isLeft then u else v)) = x.mem ((if isLeft then aInScL P base else aInScR P base) +
      (if isLeft then u else v)) := by
    cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at hreg_eq ⊢ <;>
      exact hreg_eq _ (by wram_omega)
  refine ⟨s', ⟨e', bs', fun i h1' h2' h3' h4' h5' h6' =>
      (rrs' i h1' h2' h3').trans (hrrs i h1' h2' h3' h4' h5' h6'),
    hmfs.trans fun a ha => ?_, hst', hgt', fun h1' => hmono' (hflag_eq.trans h1'), hlen',
    fun a h1' h2' h3' => ?_⟩⟩
  · cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at fm' <;>
      exact fm' a (by wram_omega) (by wram_omega) (fun _ _ => by wram_omega)
  · cases isLeft <;> simp only [Bool.false_eq_true, ↓reduceIte] at h1' h2' h3' fm' <;>
      exact fm' a h1' h2' (fun _ _ => by wram_omega)

/-- Execution certificate for `removeFromHCode`: removes alive `H`-edge `h = (u, v)` from `H`,
conditionally queues `u` and `v` onto the lazy-scan stacks in `≤ 255` `Basis.standard` steps while
preserving `MaintFrame` and `SubgraphInv`, drops `memPotMaint` by at least `320` whenever
`degH(u) + degH(v) > P.beta`, and otherwise increases `memPotMaint` by at most
`P.kFlip * (P.beta + P.betaScan) + 2 * P.cSc + 160`. -/
theorem exec_removeFromHCode {P : Params} {w base h u v : ℕ}
    (hw : Fits w (P.wordBound base)) {x : Data 48}
    (hb : x.regs rBase = base) (h0 : x.regs rZero = 0) (h1 : x.regs rOne = 1)
    (hh_reg : x.regs rH = h) (hu_reg : x.regs rU = u) (hv_reg : x.regs rV = v)
    (hbs_reg : x.regs rBetaScan = P.betaScan) (hg_reg : x.regs rGamma = P.gamma)
    (hhdr : HdrInv P base x.mem) (hp : PoolInv P base x.mem) (hs : SubgraphInv P base x.mem)
    (hh_lt : h < P.maxEdges) (hin1 : x.mem (aInH P base + h) = 1)
    (hu_eq : x.mem (aUEnd P base + h) = u) (hv_eq : x.mem (aVEnd P base + h) = v) :
    ∃ y : Data 48, ExecWithin w removeFromHCode x y 255 ∧
      y.regs rBase = base ∧
      (∀ i : Fin 48, i ≠ rPtr → i ≠ rVal → i ≠ rVal2 → i ≠ rVal3 → i ≠ rVal4 →
        i ≠ rTmp1 → y.regs i = x.regs i) ∧
      MaintFrame P base x.mem y.mem ∧
      SubgraphInv P base y.mem ∧
      y.mem (aInH P base + h) = 0 ∧
      (∀ k < P.maxEdges, k ≠ h → y.mem (aInH P base + k) = x.mem (aInH P base + k)) ∧
      1 ≤ x.mem (aDegHL P base + u) ∧ 1 ≤ x.mem (aDegHR P base + v) ∧
      y.mem (aDegHL P base + u) = x.mem (aDegHL P base + u) - 1 ∧
      y.mem (aDegHR P base + v) = x.mem (aDegHR P base + v) - 1 ∧
      (∀ u' < P.nL, u' ≠ u → y.mem (aDegHL P base + u') = x.mem (aDegHL P base + u')) ∧
      (∀ v' < P.nR, v' ≠ v → y.mem (aDegHR P base + v') = x.mem (aDegHR P base + v')) ∧
      (∀ u' < P.nL, y.mem (aScanDegL P base + u') = x.mem (aScanDegL P base + u')) ∧
      (∀ v' < P.nR, y.mem (aScanDegR P base + v') = x.mem (aScanDegR P base + v')) ∧
      (∀ u' < P.nL, y.mem (aInOvL P base + u') = x.mem (aInOvL P base + u')) ∧
      (∀ v' < P.nR, y.mem (aInOvR P base + v') = x.mem (aInOvR P base + v')) ∧
      (P.gamma < y.mem (aScanDegL P base + u) - y.mem (aDegHL P base + u) →
        y.mem (aInScL P base + u) = 1) ∧
      (P.gamma < y.mem (aScanDegR P base + v) - y.mem (aDegHR P base + v) →
        y.mem (aInScR P base + v) = 1) ∧
      (∀ u' < P.nL, x.mem (aInScL P base + u') = 1 → y.mem (aInScL P base + u') = 1) ∧
      (∀ v' < P.nR, x.mem (aInScR P base + v') = 1 → y.mem (aInScR P base + v') = 1) ∧
      (P.beta < x.mem (aDegHL P base + u) + x.mem (aDegHR P base + v) →
        320 + memPotMaint P base y.mem ≤ memPotMaint P base x.mem) ∧
      (memPotMaint P base y.mem ≤ memPotMaint P base x.mem +
        P.kFlip * (P.beta + P.betaScan) + 2 * P.cSc + 160) ∧
      (y.mem (base + sNumH) = x.mem (base + sNumH) - 1 ∧ 1 ≤ x.mem (base + sNumH)) ∧
      (∀ q < x.mem (aPosHL P base + h),
        y.mem (aAdjHL P base + (u * P.betaScan + q)) =
          x.mem (aAdjHL P base + (u * P.betaScan + q))) ∧
      (∀ q < x.mem (aPosHR P base + h),
        y.mem (aAdjHR P base + (v * P.betaScan + q)) =
          x.mem (aAdjHR P base + (v * P.betaScan + q))) := by
  have hfk := fits_aHK hw
  have hal := hs.inH_alive ⟨h, hh_lt⟩ hin1
  have hu_lt : u < P.nL := hu_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).1
  have hv_lt : v < P.nR := hv_eq ▸ (hp.ends_lt ⟨h, hh_lt⟩ hal).2
  have hnumH_pos : 1 ≤ x.mem (base + sNumH) := by
    rw [hs.numH_eq]
    exact Finset.card_pos.mpr ⟨⟨h, hh_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hin1⟩⟩
  have hnumH_le_g : x.mem (base + sNumH) ≤ x.mem (base + sNumG) := by
    rw [hs.numH_eq, hp.numG_eq]
    exact Finset.card_le_card fun k hk => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      exact hs.inH_alive k hk
  have hnumH_le_m : x.mem (base + sNumH) ≤ P.maxEdges := by
    rw [hs.numH_eq]
    exact (Finset.card_le_univ _).trans_eq (by simp)
  obtain ⟨x4, s4⟩ := exec_updateInH_numH_step false hw hb h0 h1 hh_reg hhdr hh_lt (by
    simp only [Bool.false_eq_true, ↓reduceIte]
    wram_omega)
  obtain ⟨x5, s5⟩ := exec_edcs_adjHRemSide true hw h0 h1 hh_reg hu_reg hv_reg hbs_reg hhdr hp hs
    hh_lt hu_lt hv_lt hin1 hu_eq hv_eq s4.base_eq (fun i h1' h2' _ _ _ _ => s4.regs i h1' h2')
    s4.frame (fun a ha => by
      simp only [↓reduceIte] at ha
      exact s4.mem_frame a (by wram_omega) (by wram_omega))
  have hf54 := s5.step_frame
  simp only [↓reduceIte] at hf54
  obtain ⟨x6, s6⟩ := exec_edcs_adjHRemSide false hw h0 h1 hh_reg hu_reg hv_reg hbs_reg hhdr hp hs
    hh_lt hu_lt hv_lt hin1 hu_eq hv_eq s5.base_eq s5.regs s5.frame (fun a ha => by
      simp only [Bool.false_eq_true, ↓reduceIte] at ha
      exact (hf54 a (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)).trans
        (s4.mem_frame a (by wram_omega) (by wram_omega)))
  have hf65 := s6.step_frame
  simp only [Bool.false_eq_true, ↓reduceIte] at hf65
  have hfm_st6 := edcs_edgeOp_stack_frame hh_lt hf65 hf54 s4.mem_frame
  obtain ⟨x7, s7⟩ := exec_edcs_maybePushScSide true hw h0 h1 hu_reg hv_reg hg_reg hhdr hs hu_lt
    hv_lt s6.base_eq s6.regs s6.frame
    (fun a ha => by
      simp only [↓reduceIte] at ha
      exact hfm_st6 a (by wram_omega))
    (by
      simp only [↓reduceIte]
      exact (hf65 _ (by wram_omega) (by wram_omega) (by wram_omega) (by wram_omega)).trans
        (s5.scan_eq u hu_lt))
  have hf76 := s7.step_frame
  simp only [↓reduceIte] at hf76
  obtain ⟨y, s8⟩ := exec_edcs_maybePushScSide false hw h0 h1 hu_reg hv_reg hg_reg hhdr hs hu_lt
    hv_lt s7.base_eq s7.regs s7.frame
    (fun a ha => by
      simp only [Bool.false_eq_true, ↓reduceIte] at ha
      exact (hf76 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
        (hfm_st6 a (by wram_omega)))
    (by
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact (hf76 _ (by wram_omega) (by wram_omega) (by wram_omega)).trans (s6.scan_eq v hv_lt))
  have hfy7 := s8.step_frame
  simp only [Bool.false_eq_true, ↓reduceIte] at hfy7
  have he_exec : ExecWithin w removeFromHCode x y 255 :=
    (s4.exec (s5.exec.seq (s6.exec.seq (s7.exec.seq s8.exec)))).mono (by omega)
  obtain ⟨hy4, hL_y5, hR_y6, hov_eq⟩ :=
    edcs_edgeOp_region_frame false hu_lt hv_lt hfy7 hf76 hf65 hf54 hfm_st6
  obtain ⟨hinH_y, hnumH_y, hnumH_card⟩ :=
    edcs_inH_numH_update false hs hh_lt hin1 hy4 s4.numH s4.mem_ite
  simp only [Bool.false_eq_true, ↓reduceIte] at hinH_y hnumH_y hov_eq
  have _ := hs.ovLLen_le
  have _ := hs.ovRLen_le
  have hst7 : StackInv P.nL (x7.mem (base + sScLLen))
      (fun i => x7.mem (aScStackL P base + i)) (fun w' => x7.mem (aInScL P base + w')) := s7.stack
  have _ := hst7.len_le
  have hsub_y : SubgraphInv P base y.mem := edcs_sub_from_steps hs hinH_y (Or.inl rfl)
    (fun hc => by omega) hnumH_card s8.frame hL_y5 hR_y6 s5.adj s6.adj s5.act s6.act
    (hs.ovLStack.of_eq (hov_eq _ (Or.inl rfl))
      (fun _ _ => hov_eq _ (by wram_omega)) (fun _ _ => hov_eq _ (by wram_omega)))
    (hs.ovRStack.of_eq (hov_eq _ (Or.inr (Or.inl rfl)))
      (fun _ _ => hov_eq _ (by wram_omega)) (fun _ _ => hov_eq _ (by wram_omega)))
    (hst7.of_eq (hfy7 _ (by wram_omega) (by wram_omega) (by wram_omega))
      (fun _ _ => hfy7 _ (by wram_omega) (by wram_omega) (by wram_omega))
      (fun _ _ => hfy7 _ (by wram_omega) (by wram_omega) (by wram_omega)))
    s8.stack
  have hdu_y : y.mem (aDegHL P base + u) = x.mem (aDegHL P base + u) - 1 :=
    (hL_y5 _ (by wram_omega)).trans s5.deg_v
  have hdv_y : y.mem (aDegHR P base + v) = x.mem (aDegHR P base + v) - 1 :=
    (hR_y6 _ (by wram_omega)).trans s6.deg_v
  have hdL_oth : ∀ u' < P.nL, u' ≠ u → y.mem (aDegHL P base + u') = x.mem (aDegHL P base + u') :=
    fun u' hu' hne => (hL_y5 _ (by wram_omega)).trans (s5.deg_other u' hu' hne)
  have hdR_oth : ∀ v' < P.nR, v' ≠ v → y.mem (aDegHR P base + v') = x.mem (aDegHR P base + v') :=
    fun v' hv' hne => (hR_y6 _ (by wram_omega)).trans (s6.deg_other v' hv' hne)
  have hscL_eq : ∀ u' < P.nL, y.mem (aScanDegL P base + u') = x.mem (aScanDegL P base + u') :=
    fun u' hu' => (hL_y5 _ (by wram_omega)).trans (s5.scan_eq u' hu')
  have hscR_eq : ∀ v' < P.nR, y.mem (aScanDegR P base + v') = x.mem (aScanDegR P base + v') :=
    fun v' hv' => (hR_y6 _ (by wram_omega)).trans (s6.scan_eq v' hv')
  have hy6_L (a : ℕ) (_ : aDegHL P base ≤ a ∧ a < aActL P base) : y.mem a = x6.mem a :=
    (hfy7 a (by wram_omega) (by wram_omega) (by wram_omega)).trans
      (hf76 a (by wram_omega) (by wram_omega) (by wram_omega))
  have hpot_pair := potMaint_removeFromH hu_lt hv_lt (s8.frame _ (by wram_omega)) hnumH_y hnumH_pos
    hnumH_le_g s5.deg_pos s6.deg_pos hdu_y hdv_y hdL_oth hdR_oth hscL_eq hscR_eq
    (hov_eq _ (Or.inl rfl)) (hov_eq _ (Or.inr (Or.inl rfl)))
    ((hfy7 _ (by wram_omega) (by wram_omega) (by wram_omega)).trans_le s7.len_le) s8.len_le
  refine ⟨y, he_exec, s8.base_eq, s8.regs, s8.frame, hsub_y, by simp [hinH_y h hh_lt],
    fun k hk hne => by simp [hinH_y k hk, hne], s5.deg_pos, s6.deg_pos, hdu_y, hdv_y, hdL_oth,
    hdR_oth, hscL_eq, hscR_eq, fun _ _ => hov_eq _ (by wram_omega),
    fun _ _ => hov_eq _ (by wram_omega),
    fun hgt => (hfy7 _ (by wram_omega) (by wram_omega) (by wram_omega)).trans (s7.queued_of_gt (by
      simp only [↓reduceIte]
      rwa [← hy6_L (aScanDegL P base + u) (by wram_omega),
        ← hy6_L (aDegHL P base + u) (by wram_omega)])),
    fun hgt => s8.queued_of_gt (by
      simp only [Bool.false_eq_true, ↓reduceIte]
      rwa [← hfy7 (aScanDegR P base + v) (by wram_omega) (by wram_omega) (by wram_omega),
        ← hfy7 (aDegHR P base + v) (by wram_omega) (by wram_omega) (by wram_omega)]),
    fun u' hu' h1' => (hfy7 _ (by wram_omega) (by wram_omega) (by wram_omega)).trans
      (if heq : u' = u then heq ▸ s7.mono_flag (heq ▸ h1')
       else ((hf76 _ (by wram_omega) (by omega) (by wram_omega)).trans
         (hfm_st6 _ (by wram_omega))).trans h1'),
    fun v' hv' h1' => if heq : v' = v then heq ▸ s8.mono_flag (heq ▸ h1')
      else ((hfy7 _ (by wram_omega) (by omega) (by wram_omega)).trans
        ((hf76 _ (by wram_omega) (by wram_omega) (by wram_omega)).trans
          (hfm_st6 _ (by wram_omega)))).trans h1',
    hpot_pair.1, hpot_pair.2, ⟨hnumH_y, hnumH_pos⟩,
    fun q hq => by
      have hp_lt : x.mem (aPosHL P base + h) < x.mem (aDegHL P base + u) :=
        hu_eq ▸ (hs.posHL_valid ⟨h, hh_lt⟩ hin1).1
      have hdeg_le := hs.degHL_le ⟨u, hu_lt⟩
      have hq_lt : u * P.betaScan + q < P.nL * P.betaScan := by stride_omega
      exact (hL_y5 _ (by wram_omega)).trans (s5.adj_pre q hq),
    fun q hq => by
      have hp_lt : x.mem (aPosHR P base + h) < x.mem (aDegHR P base + v) :=
        hv_eq ▸ (hs.posHR_valid ⟨h, hh_lt⟩ hin1).1
      have hdeg_le := hs.degHR_le ⟨v, hv_lt⟩
      have hq_lt : v * P.betaScan + q < P.nR * P.betaScan := by stride_omega
      exact (hR_y6 _ (by wram_omega)).trans (s6.adj_pre q hq)⟩

end Cslib.Algorithms.WordRAM.DynamicMatching.EDCS

end
