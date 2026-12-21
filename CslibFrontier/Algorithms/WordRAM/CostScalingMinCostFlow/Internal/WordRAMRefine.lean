/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMSaturate
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Refine
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMStep
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Word-RAM discharge, topological shift, and `refine(ε)` phase specifications

Proves the full execution specification `refineCode_spec` showing that `refineCode` implements
one Goldberg–Tarjan relabel-to-front `refine(ε)` phase (`refineLoop` starting from
`initRefineState (scaledNetwork M) (ofFlow f₀) π₀`) within `1800 * N³ + 20` instructions:
* `dischargeCode_spec`: discharges active vertex `u` via `dischargeSlotCode` and `relabelStepCode`,
  bounded by the local potential drop `uWork u`.
* `shiftOrderCode_spec`: performs the `moveToFront` shift in `ord` after a relabel.
* `refineLoopCode_spec` and `refineCode_spec`: bound the outer relabel-to-front loop via the
  potential `outerPot st = 99 * totalWork st + 125 * refineRank st + (8 * N + 12) * remRel st`.

## Implementation notes

* `dischargeBody_spec` factors one iteration of the `discharge` loop out of `dischargeLoop_spec`,
  and `outerPot_initRefineState_le` factors the `O(N³)` initial potential bound out of
  `refineCode_spec`.
* `refineCode_spec` is phrased directly in terms of `refineLoop` and `initRefineState` so it aligns
  definitionally with `costScaleLoop` in `Internal.Scaling` and `refinePhase` in `Solver`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
open Cslib.WordRAM

/-! ### Discharge subroutine (`dischargeCode`) -/

section Discharge

/-- Registers potentially modified by `dischargeSlotCode`. -/
private abbrev dischargeSlotDirty : List (Fin 38) :=
  rV :: rIdx :: rAddr :: rAddr2 :: rRc :: rEx :: rCur :: rDelta :: signedScratchRegs

/-- Registers potentially modified by `dischargeCode` (preserves `rN`, `rTwoN`, `rEps`, `rEpsEnc`,
`rPos`, `rU`). -/
private abbrev dischargeDirty : List (Fin 38) :=
  rRel :: dischargeSlotDirty

variable (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ) {w : ℕ}

private theorem dischargeSlotCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} {ord : List (Fin N)} (u : Fin N) (r : DischargeResult (scaledNetwork M))
    (hc : r.cur u < 2 * N) (hact : 0 < r.flow.excess u)
    (hne_adm : r.flow.IsAdmissible r.pi (slotArc u (r.cur u) hc) →
      (slotArc u (r.cur u) hc).src ≠ (slotArc u (r.cur u) hc).dst)
    (hpi_abs : ∀ z, (r.pi z).natAbs ≤ 6 * N * maxScaledCost M)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M r.flow r.pi r.cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = r.cur u)
    (hrDel : x.regs rDelta = (r.flow.excess u).toNat) :
    ∃ y, ExecWithin w dischargeSlotCode x y 95 ∧
      CtxInv inst y ∧ RegFrame dischargeSlotDirty x y ∧
      y.regs rCur = (discharge (scaledNetwork M) ε u 1 r).cur u ∧
      y.regs rDelta = ((discharge (scaledNetwork M) ε u 1 r).flow.excess u).toNat ∧
      RefineMemRep inst.n N M (discharge (scaledNetwork M) ε u 1 r).flow
        (discharge (scaledNetwork M) ε u 1 r).pi (discharge (scaledNetwork M) ε u 1 r).cur
        ord y.mem := by
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_fr, hx₁_v, hx₁_idx, hx₁_rc, hx₁_exr⟩ :=
    loadSlotCode_spec inst M hw hctx hpi_abs u hc hx hrep hrN hrU hrCur
  have hx₁_u : x₁.regs rU = u.val := (hx₁_fr.apply rU (notMem rfl)).trans hrU
  have hx₁_cur : x₁.regs rCur = r.cur u := (hx₁_fr.apply rCur (notMem rfl)).trans hrCur
  by_cases hadm : 0 < r.flow.resCap (slotArc u (r.cur u) hc) ∧
      resReducedCost (scaledNetwork M) r.pi (slotArc u (r.cur u) hc) < 0
  · obtain ⟨y, hy_ex, hy_c, hy_fr, hy_cur, hy_del, hy_rep⟩ :=
      pushStepCode_spec inst M hw hctx u hc rfl hact (hne_adm hadm) hx₁_c (hx₁_mem.symm ▸ hrep)
        ((hx₁_fr.apply rN (notMem rfl)).trans hrN) hx₁_u hx₁_cur
        ((hx₁_fr.apply rDelta (notMem rfl)).trans hrDel) hx₁_v hx₁_idx hx₁_rc
    simp only [discharge, ite_eq_left hact, dite_eq_left hc, ite_eq_left hadm]
    exact ⟨y, (hx₁_ex.seq (ExecWithin.branch_pos (cond := .eq rEx cOne) (neg := advanceCurCode)
        (by simp [Cond.holds_eq, hx₁_exr, ite_eq_left hadm, hx₁_c.hcOne]) hy_ex)).mono
        (Nat.le_of_ble_eq_true rfl),
      hy_c, (hx₁_fr.mono (subMem rfl)).trans (hy_fr.mono (subMem rfl)), hy_cur, hy_del, hy_rep⟩
  · obtain ⟨y, hy_ex, hy_c, hy_fr, hy_cur, hy_rep⟩ :=
      advanceCurCode_spec inst M hw hctx u hc hx₁_c (hx₁_mem.symm ▸ hrep) hx₁_u hx₁_cur
    simp only [discharge, ite_eq_left hact, dite_eq_left hc, ite_eq_right hadm]
    exact ⟨y, (hx₁_ex.seq (ExecWithin.branch_neg (cond := .eq rEx cOne) (pos := pushStepCode)
        (by simp [Cond.holds_eq, hx₁_exr, ite_eq_right hadm, hx₁_c.hcOne]) hy_ex)).mono
        (Nat.le_of_ble_eq_true rfl),
      hy_c, (hx₁_fr.mono (subMem rfl)).trans (hy_fr.mono (subMem rfl)),
      by simpa only [Function.update_self] using hy_cur,
      (hy_fr.apply rDelta (notMem rfl)).trans ((hx₁_fr.apply rDelta (notMem rfl)).trans hrDel),
      hy_rep⟩

private theorem dischargeInitCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem) (hrU : x.regs rU = u.val) :
    ∃ y, ExecWithin w dischargeInitCode x y 10 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧
      RegFrame [rRel, rAddr, rCur, rEx, rAddr2, rDelta] x y ∧
      y.regs rRel = 0 ∧ y.regs rCur = cur u ∧ y.regs rDelta = (f.excess u).toNat := by
  have hf_curu := fits_curAddr_add hw (u.isLt.le.trans hctx.hN_le)
  have hf_exu := fits_exAddr_add hw (u.isLt.le.trans hctx.hN_le)
  have hf_mod : Fits w (if f.excess u < 0 then 1 else 0) := by
    split_ifs <;> exact fits_addr hw
      ((Nat.le_of_ble_eq_true rfl : _ ≤ 32).trans (Nat.le_add_left 32 _))
  unfold dischargeInitCode
  by_cases hneg : f.excess u < 0
  · have hf_1 : Fits w 1 := by simpa only [hneg, ↓reduceIte] using hf_mod
    wram_exec (disch := first | assumption | exact Nat.le_refl _ | exact Nat.le_of_ble_eq_true rfl)
      [hx.hcZero, hx.hbaseCur, hrU, hrep.hcur u, hx.hbaseEx, hrep.hex u, hx.hcTwo,
        Signed.encode_mod_two, hneg, hf_curu, hf_exu, hf_1]
    exact ⟨by ctxPreserve, rfl, by regFrame, by wram_simp, by wram_simp,
      by wram_simp [(Int.toNat_of_nonpos hneg.le).symm]⟩
  · have hf_0 : Fits w 0 := by simpa only [hneg, ↓reduceIte] using hf_mod
    wram_exec (disch := first | assumption | exact Nat.le_refl _ | exact Nat.le_of_ble_eq_true rfl)
      [hx.hcZero, hx.hbaseCur, hrU, hrep.hcur u, hx.hbaseEx, hrep.hex u, hx.hcTwo,
        Signed.encode_mod_two, Signed.encode_div_two, hneg, hf_curu, hf_exu, hf_0,
        fits_val_of_ex_bound hw ((hctx.hex_bound f u).trans ((Nat.mul_le_mul_right _
          (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl : 2 ≤ 4))).trans
          (Nat.le_add_right _ 2)))]
    exact ⟨by ctxPreserve, rfl, by regFrame, by wram_simp, by wram_simp,
      by wram_simp [Int.ofNat.inj ((Int.natAbs_of_nonneg (not_lt.mp hneg)).trans
        (Int.toNat_of_nonneg (not_lt.mp hneg)).symm)]⟩

private theorem dischargeBody_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M)
    {ord₀ : List (Fin N)} {pos₀ : ℕ} {u : Fin N} {rel₀ : Fin N → ℕ} {nsp₀ : ℕ}
    {r : DischargeResult (scaledNetwork M)}
    (hinv : DischargeInv (scaledNetwork M) ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r)
    (hact : 0 < r.flow.excess u) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M r.flow r.pi r.cur ord₀ x.mem)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrEE : x.regs rEpsEnc = Signed.encode (ε : ℤ))
    (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = r.cur u)
    (hrDel : x.regs rDelta = (r.flow.excess u).toNat)
    (hrRel : x.regs rRel = if r.didRelabel then 1 else 0) :
    ∃ x₁, ExecWithin w dischargeBody x x₁ 97 ∧
      CtxInv inst x₁ ∧ RegFrame dischargeDirty x x₁ ∧
      x₁.regs rCur = (discharge (scaledNetwork M) ε u 1 r).cur u ∧
      x₁.regs rDelta = ((discharge (scaledNetwork M) ε u 1 r).flow.excess u).toNat ∧
      x₁.regs rRel = (if (discharge (scaledNetwork M) ε u 1 r).didRelabel then 1 else 0) ∧
      RefineMemRep inst.n N M (discharge (scaledNetwork M) ε u 1 r).flow
        (discharge (scaledNetwork M) ε u 1 r).pi (discharge (scaledNetwork M) ε u 1 r).cur
        ord₀ x₁.mem := by
  have hpi_abs : ∀ z, (r.pi z).natAbs ≤ 6 * N * maxScaledCost M := fun z => by
    rw [hinv.piTrack z]
    have h2 : ((r.relCount z : ℤ) * (ε : ℤ)).natAbs = r.relCount z * ε := by
      rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
    exact (Int.natAbs_sub_le _ _).trans
      ((Nat.add_le_add_left (h2 ▸ Nat.mul_le_mul_right ε (hinv.relBound z)) _).trans
        (hpi0_bound z))
  by_cases hlt : r.cur u < 2 * N
  · obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_fr, hx₁_cur, hx₁_del, hx₁_rep⟩ :=
      dischargeSlotCode_spec inst M hw hctx (ε := ε) u r hlt hact
        (fun hadm => admissible_ne_endpoints hinv.ordOk hadm) hpi_abs hx hrep hrN hrU hrCur hrDel
    have hdid_eq : (discharge (scaledNetwork M) ε u 1 r).didRelabel = r.didRelabel := by
      simp only [discharge, hact, hlt, ↓reduceIte, ↓reduceDIte]
      split_ifs <;> rfl
    exact ⟨x₁, (ExecWithin.branch_neg (cond := .eq rCur rTwoN) (pos := relabelStepCode)
        (by simpa only [Cond.holds_eq, hrCur, hr2N] using Nat.ne_of_lt hlt) hx₁_ex).mono
        (Nat.le_of_ble_eq_true rfl),
      hx₁_c, hx₁_fr.mono (subMem rfl), hx₁_cur, hx₁_del,
      (hx₁_fr.apply rRel (notMem rfl)).trans (by rw [hrRel, hdid_eq]), hx₁_rep⟩
  · have hcur_eq : r.cur u = 2 * N := le_antisymm (hinv.curLe u) (not_lt.mp hlt)
    obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_fr, hx₁_cur, hx₁_rel, hx₁_rep⟩ :=
      relabelStepCode_spec inst M hw hctx hε_le hpi_abs u hx hrep hrU hrEE
    simp only [discharge, hact, hlt, ↓reduceIte, ↓reduceDIte]
    exact ⟨x₁, (ExecWithin.branch_pos (cond := .eq rCur rTwoN) (neg := dischargeSlotCode)
        (by simp only [Cond.holds_eq, hrCur, hr2N, hcur_eq]) hx₁_ex).mono
        (Nat.le_of_ble_eq_true rfl),
      hx₁_c, hx₁_fr.mono (subMem rfl), by simpa only [Function.update_self] using hx₁_cur,
      (hx₁_fr.apply rDelta (notMem rfl)).trans hrDel, hx₁_rel, hx₁_rep⟩

private theorem dischargeLoop_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M)
    {ord₀ : List (Fin N)} {pos₀ : ℕ} {u : Fin N} (hget : ord₀[pos₀]? = some u)
    {rel₀ : Fin N → ℕ} {nsp₀ : ℕ} :
    ∀ (fuel : ℕ) (r : DischargeResult (scaledNetwork M)) (x : Data 38),
      DischargeInv (scaledNetwork M) ε f₀ π₀ ord₀ pos₀ u rel₀ nsp₀ r →
      dischargeRank u r ≤ fuel →
      CtxInv inst x → RefineMemRep inst.n N M r.flow r.pi r.cur ord₀ x.mem →
      x.regs rN = N → x.regs rTwoN = 2 * N → x.regs rEpsEnc = Signed.encode (ε : ℤ) →
      x.regs rU = u.val → x.regs rCur = r.cur u → x.regs rDelta = (r.flow.excess u).toNat →
      x.regs rRel = (if r.didRelabel then 1 else 0) →
      ∃ y, ExecWithin w (Code.loop (.lt cZero rDelta) dischargeBody) x y
          (99 * (uWork u r - uWork u (discharge (scaledNetwork M) ε u fuel r)) + 101) ∧
        CtxInv inst y ∧ RegFrame dischargeDirty x y ∧
        y.regs rRel = (if (discharge (scaledNetwork M) ε u fuel r).didRelabel then 1 else 0) ∧
        RefineMemRep inst.n N M (discharge (scaledNetwork M) ε u fuel r).flow
          (discharge (scaledNetwork M) ε u fuel r).pi
          (discharge (scaledNetwork M) ε u fuel r).cur ord₀ y.mem
  | 0, r, x, _, hrank, hx, hrep, _, _, _, _, _, hrDel, hrRel => by
    have hnot : ¬ 0 < r.flow.excess u := fun hpos => by simp [dischargeRank, hpos] at hrank
    have hdel0 : x.regs rDelta = 0 := hrDel.trans (Int.toNat_of_nonpos (not_lt.mp hnot))
    exact ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hx.hcZero, hdel0])).mono
      ((Nat.le_of_ble_eq_true rfl : 2 ≤ 101).trans (Nat.le_add_left _ _)),
      hx, RegFrame.refl x, hrRel, hrep⟩
  | fuel + 1, r, x, hinv, hrank, hx, hrep, hrN, hr2N, hrEE, hrU, hrCur, hrDel, hrRel => by
    rw [discharge_succ_eq]
    by_cases hact : 0 < r.flow.excess u
    · have hcond : Cond.Holds (.lt cZero rDelta) x := by
        simpa only [Cond.holds_lt, hx.hcZero, hrDel] using Int.lt_toNat.mpr hact
      obtain ⟨hinv₁, hrank₁, hdrop_or_done, _, _⟩ :=
        discharge_step_inv hε hopt₀ hget r hinv hact
      obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_fr, hx₁_cur, hx₁_del, hx₁_rel, hx₁_rep⟩ :=
        dischargeBody_spec inst M hw hctx hε_le hpi0_bound hinv hact hx hrep hrN hr2N hrEE hrU
          hrCur hrDel hrRel
      set r₁ := discharge (scaledNetwork M) ε u 1 r
      rcases hdrop_or_done with hle0 | hdrop
      · rw [discharge_of_not_pos (scaledNetwork M) ε u r₁ (not_lt.mpr hle0) fuel]
        have hdel0 : x₁.regs rDelta = 0 := hx₁_del.trans (Int.toNat_of_nonpos hle0)
        exact ⟨x₁, (ExecWithin.loop_iter hcond hx₁_ex (ExecWithin.loop_exit
            (by simp [Cond.holds_lt, hx₁_c.hcZero, hdel0]))).mono (Nat.le_add_left 101 _),
          hx₁_c, hx₁_fr, hx₁_rel, hx₁_rep⟩
      · obtain ⟨y, hy_ex, hy_c, hy_fr, hy_rel, hy_rep⟩ :=
          dischargeLoop_spec hw hctx hε hε_le hopt₀ hpi0_bound hget fuel r₁ x₁ hinv₁
            (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hrank₁ hrank)) hx₁_c hx₁_rep
            ((hx₁_fr.apply rN (notMem rfl)).trans hrN)
            ((hx₁_fr.apply rTwoN (notMem rfl)).trans hr2N)
            ((hx₁_fr.apply rEpsEnc (notMem rfl)).trans hrEE)
            ((hx₁_fr.apply rU (notMem rfl)).trans hrU) hx₁_cur hx₁_del hx₁_rel
        have huw_end : uWork u (discharge (scaledNetwork M) ε u fuel r₁) ≤ uWork u r₁ :=
          (discharge_cur_other_and_uWork hε hopt₀ hget fuel r₁ hinv₁).1
        refine ⟨y, (ExecWithin.loop_iter hcond hx₁_ex hy_ex).mono ?_,
          hy_c, hx₁_fr.trans hy_fr, hy_rel, hy_rep⟩
        have hmul := Nat.mul_le_mul_left 99
          (Nat.sub_add_comm huw_end ▸ Nat.sub_le_sub_right hdrop _)
        rw [Nat.mul_add, Nat.mul_one] at hmul
        omega
    · rw [discharge_of_not_pos (scaledNetwork M) ε u r hact 1,
        discharge_of_not_pos (scaledNetwork M) ε u r hact fuel]
      have hdel0 : x.regs rDelta = 0 := hrDel.trans (Int.toNat_of_nonpos (not_lt.mp hact))
      exact ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hx.hcZero, hdel0])).mono
        ((Nat.le_of_ble_eq_true rfl : 2 ≤ 101).trans (Nat.le_add_left _ _)),
        hx, RegFrame.refl x, hrRel, hrep⟩

private theorem dischargeCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M)
    {st : RefineState (scaledNetwork M)} (hinv : RefineInv (scaledNetwork M) ε f₀ π₀ st)
    {u : Fin N} (hget : st.ord[st.pos]? = some u) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M st.flow st.pi st.cur st.ord x.mem)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrEE : x.regs rEpsEnc = Signed.encode (ε : ℤ)) (hrU : x.regs rU = u.val) :
    ∃ y, ExecWithin w dischargeCode x y
        (99 * (uWork u (initDischarge st) -
            uWork u (discharge (scaledNetwork M) ε u ((3 * N + 1) * (2 * N + 1) + 2)
              (initDischarge st))) + 112) ∧
      CtxInv inst y ∧ RegFrame dischargeDirty x y ∧
      y.regs rRel =
        (if (discharge (scaledNetwork M) ε u ((3 * N + 1) * (2 * N + 1) + 2)
            (initDischarge st)).didRelabel then 1 else 0) ∧
      RefineMemRep inst.n N M
        (discharge (scaledNetwork M) ε u ((3 * N + 1) * (2 * N + 1) + 2) (initDischarge st)).flow
        (discharge (scaledNetwork M) ε u ((3 * N + 1) * (2 * N + 1) + 2) (initDischarge st)).pi
        (discharge (scaledNetwork M) ε u ((3 * N + 1) * (2 * N + 1) + 2) (initDischarge st)).cur
        st.ord y.mem := by
  obtain ⟨hr₀_inv, hr₀_rank⟩ := refineInv_to_dischargeInit hinv u
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_fr, hx₁_rel, hx₁_cur, hx₁_del⟩ :=
    dischargeInitCode_spec inst M hw hctx u hx hrep hrU
  obtain ⟨y, hy_ex, hy_c, hy_fr, hy_rel, hy_rep⟩ :=
    dischargeLoop_spec inst M hw hctx hε hε_le hopt₀ hpi0_bound hget
      ((3 * N + 1) * (2 * N + 1) + 2) (initDischarge st) x₁ hr₀_inv hr₀_rank hx₁_c
      (hx₁_mem.symm ▸ hrep) ((hx₁_fr.apply rN (notMem rfl)).trans hrN)
      ((hx₁_fr.apply rTwoN (notMem rfl)).trans hr2N)
      ((hx₁_fr.apply rEpsEnc (notMem rfl)).trans hrEE)
      ((hx₁_fr.apply rU (notMem rfl)).trans hrU) hx₁_cur hx₁_del
      (by simpa using hx₁_rel)
  refine ⟨y, (hx₁_ex.seq hy_ex).mono ?_, hy_c,
    (hx₁_fr.mono (subMem rfl)).trans hy_fr, hy_rel, hy_rep⟩
  rw [Nat.add_comm 10, Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl) _

end Discharge

/-! ### Topological order shift (`shiftOrderCode`) and outer `refineCode` loop -/

section RefineOuter

private theorem moveToFront_getElem? {α : Type*} {ord : List α} {pos : ℕ} {u : α}
    (hget : ord[pos]? = some u) (i : ℕ) :
    (moveToFront ord pos)[i]? =
      if i = 0 then some u else if i ≤ pos then ord[i - 1]? else ord[i]? := by
  have hpos_lt : pos < ord.length := (List.getElem?_eq_some_iff.mp hget).1
  rw [moveToFront_eq_cons hget]
  cases i with
  | zero => rfl
  | succ j =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, List.getElem?_cons_succ, Nat.add_sub_cancel]
    have hlen_take : (ord.take pos).length = pos := List.length_take_of_le hpos_lt.le
    by_cases hj : j < pos
    · rw [ite_eq_left (Nat.succ_le_of_lt hj), List.getElem?_append_left (hlen_take.symm ▸ hj),
        List.getElem?_take_of_lt hj]
    · rw [ite_eq_right (fun h => hj (Nat.lt_of_succ_le h)),
        List.getElem?_append_right (hlen_take.symm ▸ not_lt.mp hj), hlen_take, List.getElem?_drop]
      congr 1
      rw [Nat.add_right_comm, Nat.add_sub_of_le (not_lt.mp hj)]

variable (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ) {w : ℕ}

private theorem shiftOrderLoop_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ord : List (Fin N)} (hlen : ord.length = N) {pos : ℕ} (hpos : pos < N)
    {m0 : ℕ → ℕ} :
    ∀ (k : ℕ), k ≤ pos → ∀ (x : Data 38),
      CtxInv inst x → x.regs rIdx = k →
      (∀ a, a < ordAddr inst.n ∨ ordAddr inst.n + N ≤ a → x.mem a = m0 a) →
      (∀ (i : ℕ), i < k → ∀ (z : Fin N), ord[i]? = some z → x.mem (ordAddr inst.n + i) = z.val) →
      (∀ (i : ℕ), k < i → i ≤ pos → ∀ (z : Fin N),
        ord[i - 1]? = some z → x.mem (ordAddr inst.n + i) = z.val) →
      (∀ (i : ℕ), pos < i → i < N → ∀ (z : Fin N),
        ord[i]? = some z → x.mem (ordAddr inst.n + i) = z.val) →
      ∃ y, ExecWithin w (Code.loop (.lt cZero rIdx) shiftOrderBody) x y (8 * k + 2) ∧
        CtxInv inst y ∧ RegFrame [rIdx, rAddr, rAddr2, rEx] x y ∧
        (∀ a, a < ordAddr inst.n ∨ ordAddr inst.n + N ≤ a → y.mem a = m0 a) ∧
        (∀ (i : ℕ), 0 < i → i ≤ pos → ∀ (z : Fin N),
          ord[i - 1]? = some z → y.mem (ordAddr inst.n + i) = z.val) ∧
        (∀ (i : ℕ), pos < i → i < N → ∀ (z : Fin N),
          ord[i]? = some z → y.mem (ordAddr inst.n + i) = z.val)
  | 0, _, x, hx, hidx, hout, _, hmid, hhi =>
    ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hx.hcZero, hidx])).mono
      (Nat.le_of_ble_eq_true rfl), hx, RegFrame.refl x, hout, hmid, hhi⟩
  | k + 1, hk, x, hx, hidx, hout, hlo, hmid, hhi => by
    have hk_N : k + 1 < N := Nat.lt_of_le_of_lt hk hpos
    have hlt_k : k < ord.length := hlen.symm ▸ Nat.lt_of_succ_lt hk_N
    set z0 := ord[k]'hlt_k
    have hget_k : ord[k]? = some z0 := List.getElem?_eq_getElem hlt_k
    have hmk : x.mem (ordAddr inst.n + k) = z0.val := hlo k (Nat.lt_succ_self k) z0 hget_k
    have hstep : ∃ x₁, ExecWithin w shiftOrderBody x x₁ 6 ∧ CtxInv inst x₁ ∧
        RegFrame [rIdx, rAddr, rAddr2, rEx] x x₁ ∧ x₁.regs rIdx = k ∧
        x₁.mem = Function.update x.mem (ordAddr inst.n + (k + 1)) z0.val := by
      have hk1_le : k + 1 ≤ inst.n + 1 := hk_N.le.trans hctx.hN_le
      have hge_ord := capAddr_le_ordAddr inst.n (k + 1)
      wram_exec (disch := first | assumption | exact Nat.le_refl _)
        [shiftOrderBody, hidx, hx.hcOne, Nat.add_sub_cancel k 1, hx.hbaseOrd, hmk, Nat.succ_pos k,
          fits_of_le_succ_n hw ((Nat.le_succ k).trans hk1_le),
          fits_ordAddr_add hw ((Nat.le_succ k).trans hk1_le), fits_ordAddr_add hw hk1_le]
      exact ⟨by ctxPreserve, by regFrame, by wram_simp, rfl⟩
    obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_fr, hx₁_idx, hx₁_mem⟩ := hstep
    obtain ⟨y, hy_ex, hy_c, hy_fr, hy_out, hy_mid, hy_hi⟩ :=
      shiftOrderLoop_spec hw hctx hlen hpos (m0 := m0) k (Nat.le_of_succ_le hk) x₁ hx₁_c hx₁_idx
        (fun a ha => (hx₁_mem ▸ Function.update_of_ne (ha.elim
          (fun hlt => Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)))
          (fun hge => Nat.ne_of_gt (Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left hk_N _) hge))) _ _).trans
          (hout a ha))
        (fun i hi z hg => (hx₁_mem ▸ Function.update_of_ne
          (Nat.ne_of_lt (Nat.add_lt_add_left (Nat.lt_succ_of_lt hi) _)) _ _).trans
          (hlo i (Nat.lt_succ_of_lt hi) z hg))
        (fun i hi1 hi2 z hg => by
          rw [hx₁_mem]
          by_cases heq : i = k + 1
          · subst heq
            simp only [Nat.add_sub_cancel, hget_k, Option.some.injEq] at hg
            rw [Function.update_self, hg]
          · rw [Function.update_of_ne (fun h => heq (Nat.add_left_cancel h))]
            exact hmid i (Nat.lt_of_le_of_ne (Nat.succ_le_of_lt hi1) (Ne.symm heq)) hi2 z hg)
        (fun i hi1 hi2 z hg => (hx₁_mem ▸ Function.update_of_ne
          (Nat.ne_of_gt (Nat.add_lt_add_left (Nat.lt_of_le_of_lt hk hi1) _)) _ _).trans
          (hhi i hi1 hi2 z hg))
    refine ⟨y, (ExecWithin.loop_iter (by simp [Cond.holds_lt, hx.hcZero, hidx]) hx₁_ex hy_ex).mono
      ?_, hy_c, hx₁_fr.trans hy_fr, hy_out, hy_mid, hy_hi⟩
    rw [Nat.mul_succ]
    omega

private theorem shiftOrderCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hlen : ord.length = N) {pos : ℕ} (hpos : pos < N) (u : Fin N) (hget : ord[pos]? = some u)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrPos : x.regs rPos = pos) (hrU : x.regs rU = u.val) :
    ∃ y, ExecWithin w shiftOrderCode x y (8 * pos + 6) ∧
      CtxInv inst y ∧ RegFrame [rIdx, rAddr, rAddr2, rEx, rPos] x y ∧ y.regs rPos = 1 ∧
      RefineMemRep inst.n N M f π cur (moveToFront ord pos) y.mem := by
  have hN1 := hctx.hN_le
  have hcopy : ExecWithin (B := .standard) w (ram[ rIdx ← rPos ]) x (x.set rIdx pos) 1 := by
    simpa only [hrPos] using ExecWithin.copy (B := .standard) (w := w) (x := x) (d := rIdx)
      (s := rPos)
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_fr, hx₁_out, hx₁_mid, hx₁_hi⟩ :=
    shiftOrderLoop_spec inst M hw hctx hlen hpos pos le_rfl (x.set rIdx pos)
      (by ctxPreserve) (by simp) (fun _ _ => rfl)
      (fun i hi z hg => hrep.hord i (hi.trans hpos) z hg)
      (fun _ hi1 hi2 _ _ => absurd hi1 (not_lt_of_ge hi2))
      (fun i _ hi2 z hg => hrep.hord i hi2 z hg)
  have hx₁_u : x₁.regs rU = u.val := by
    rw [hx₁_fr.apply rU (notMem rfl)]
    wram_simp [hrU]
  have hst : ExecWithin (B := .standard) w (ram[ *baseOrd ← rU ]) x₁
      (x₁.write (ordAddr inst.n) u.val) 1 := by
    simpa only [hx₁_c.hbaseOrd, hx₁_u] using
      ExecWithin.store (B := .standard) (w := w) (x := x₁) (a := baseOrd) (s := rU)
  let x₂ := x₁.write (ordAddr inst.n) u.val
  have hge_ord0 : capAddr inst.n ≤ ordAddr inst.n := capAddr_le_ordAddr inst.n
  have hx₂_c : CtxInv inst x₂ := by ctxPreserve
  have hp1 : ExecWithin (B := .standard) w (ram[ rPos ← cOne ]) x₂ (x₂.set rPos 1) 1 := by
    simpa only [hx₂_c.hcOne] using
      ExecWithin.copy (B := .standard) (w := w) (x := x₂) (d := rPos) (s := cOne)
  refine ⟨x₂.set rPos 1, (hcopy.seq (hx₁_ex.seq (hst.seq hp1))).mono (by omega),
    by ctxPreserve, fun r hr => by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
      rw [Data.set_regs_of_ne hr.2.2.2.2, Data.write_regs,
        hx₁_fr r (by simp [hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1]), Data.set_regs_of_ne hr.1],
    by wram_simp, ?_⟩
  have hmem_eq : ∀ a < ordAddr inst.n, (x₂.set rPos 1).mem a = x.mem a := fun a ha => by
    rw [Data.set_mem, Data.write_mem_of_ne (Nat.ne_of_lt ha)]
    exact hx₁_out a (Or.inl ha)
  refine hrep.of_agree_lt_pi hN1
    (fun a ha => hmem_eq a (Nat.lt_of_lt_of_le ha (piAddr_le_ordAddr inst.n)))
    (fun z => (hmem_eq _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (z.isLt.trans_le hN1) _)
      (curAddr_le_ordAddr inst.n))).trans (hrep.hpi z))
    (fun z => (hmem_eq _ (Nat.add_lt_add_left (z.isLt.trans_le hN1) _)).trans (hrep.hcur z))
    (fun i hi z hg => ?_)
  rw [moveToFront_getElem? hget i] at hg
  by_cases hi0 : i = 0
  · subst hi0
    simp only [↓reduceIte, Option.some.injEq] at hg
    rw [Nat.add_zero, Data.set_mem, Data.write_mem_self, hg]
  · rw [Data.set_mem, Data.write_mem_of_ne
      (Nat.ne_of_gt (Nat.lt_add_of_pos_right (Nat.pos_of_ne_zero hi0)))]
    by_cases hle : i ≤ pos
    · simp only [hi0, hle, ↓reduceIte] at hg
      exact hx₁_mid i (Nat.pos_of_ne_zero hi0) hle z hg
    · simp only [hi0, hle, ↓reduceIte] at hg
      exact hx₁_hi i (not_le.mp hle) hi z hg

private def outerPot {N : ℕ} {M : CostNetwork (Fin N) ℤ} (st : RefineState M) : ℕ :=
  99 * totalWork st + 125 * refineRank st + (8 * N + 12) * remRel st

private theorem outerRefineBody_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M)
    {st : RefineState (scaledNetwork M)} (hinv : RefineInv (scaledNetwork M) ε f₀ π₀ st)
    (hpos : st.pos < N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M st.flow st.pi st.cur st.ord x.mem)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrEE : x.regs rEpsEnc = Signed.encode (ε : ℤ)) (hrPos : x.regs rPos = st.pos) :
    ∃ y T, ExecWithin w outerRefineBody x y T ∧
      T + 2 + outerPot (refineLoop (scaledNetwork M) ε 1 st) ≤ outerPot st ∧
      CtxInv inst y ∧ RegFrame (rU :: rPos :: dischargeDirty) x y ∧
      y.regs rPos = (refineLoop (scaledNetwork M) ε 1 st).pos ∧
      RefineMemRep inst.n N M (refineLoop (scaledNetwork M) ε 1 st).flow
        (refineLoop (scaledNetwork M) ε 1 st).pi (refineLoop (scaledNetwork M) ε 1 st).cur
        (refineLoop (scaledNetwork M) ε 1 st).ord y.mem := by
  have hN1 := hctx.hN_le
  have hlen : st.ord.length = N := admissibleOrdered_length_eq hinv.ordOk
  set u := st.ord[st.pos]'(hlen.symm ▸ hpos)
  have hget : st.ord[st.pos]? = some u := List.getElem?_eq_getElem _
  -- Phase 1: load `u := ord[pos]` and run `dischargeCode`.
  let x₀ := x.set rAddr (ordAddr inst.n + st.pos)
  let x₁ := x₀.set rU u.val
  have h1 : ExecWithin (B := .standard) w (ram[ rAddr ← baseOrd + rPos ]) x x₀ 1 := by
    have h := ExecWithin.bin (w := w) (x := x) (f := .add) (d := rAddr) (i := baseOrd) (j := rPos)
      (by simpa only [BinOp.eval, hx.hbaseOrd, hrPos] using fits_ordAddr_add hw (hpos.le.trans hN1))
    simpa only [x₀, BinOp.eval, hx.hbaseOrd, hrPos] using h
  have h2 : ExecWithin (B := .standard) w (ram[ rU ← *rAddr ]) x₀ x₁ 1 := by
    simpa only [x₁, x₀, Data.set_regs_self, Data.set_mem, hrep.hord st.pos hpos u hget] using
      ExecWithin.load (B := .standard) (w := w) (x := x₀) (d := rU) (a := rAddr)
  have hx₁_fr : RegFrame [rAddr, rU] x x₁ := by
    dsimp only [x₁, x₀]
    regFrame
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_fr, hx₂_rel, hx₂_rep⟩ :=
    dischargeCode_spec inst M hw hctx hε hε_le hopt₀ hpi0_bound hinv hget (by ctxPreserve)
      (by simpa only [x₁, x₀, Data.set_mem] using hrep)
      ((hx₁_fr.apply rN (notMem rfl)).trans hrN) ((hx₁_fr.apply rTwoN (notMem rfl)).trans hr2N)
      ((hx₁_fr.apply rEpsEnc (notMem rfl)).trans hrEE) (by simp [x₁])
  have hfr₀₂ : RegFrame (rU :: dischargeDirty) x x₂ :=
    (hx₁_fr.mono (subMem rfl)).trans (hx₂_fr.mono (subMem rfl))
  have hx₂_pos : x₂.regs rPos = st.pos := (hfr₀₂.apply rPos (notMem rfl)).trans hrPos
  have hstep := refine_step_inv hε hopt₀ st hinv hpos hget
  have hrem_step := hstep.remRel_step
  set res := discharge (scaledNetwork M) ε u ((3 * N + 1) * (2 * N + 1) + 2) (initDischarge st)
  have hst1_eq : refineLoop (scaledNetwork M) ε 1 st = refineNext st res :=
    refineLoop_one_eq (M := scaledNetwork M) (ε := ε) hpos hget
  have htw99 : 99 * (uWork u (initDischarge st) - uWork u res) +
      99 * totalWork (refineLoop (scaledNetwork M) ε 1 st) = 99 * totalWork st := by
    rw [← hstep.totalWork_diff, ← Nat.mul_add, Nat.sub_add_cancel hstep.totalWork_le]
  cases hdid : res.didRelabel
  · simp only [hdid, Bool.false_eq_true, ↓reduceIte, refineNext] at hrem_step hst1_eq hx₂_rel
    have hinc := exec_inc_reg hx₂_c rPos hx₂_pos
      (fits_of_le_succ_n hw ((Nat.succ_le_of_lt hpos).trans hN1))
    have hfr₀₂' : RegFrame (rU :: rPos :: dischargeDirty) x x₂ := hfr₀₂.mono (subMem rfl)
    refine ⟨x₂.set rPos (st.pos + 1), 99 * (uWork u (initDischarge st) - uWork u res) + 117,
      (h1.seq (h2.seq (hx₂_ex.seq (ExecWithin.branch_neg (cond := .eq rRel cOne)
        (pos := shiftOrderCode) (by simp [Cond.holds_eq, hx₂_rel, hx₂_c.hcOne]) hinc)))).mono
        (by omega), ?_, by ctxPreserve, by regFrame,
      by rw [hst1_eq]
         wram_simp,
      by rw [hst1_eq]
         simpa only [Data.set_mem] using hx₂_rep⟩
    have hrank_lt := hstep.rank_lt
    unfold outerPot
    rw [hrem_step]
    omega
  · simp only [hdid, ↓reduceIte, refineNext] at hrem_step hst1_eq hx₂_rel
    obtain ⟨y, hy_ex, hy_c, hy_fr, hy_pos, hy_rep⟩ :=
      shiftOrderCode_spec inst M hw hctx hlen hpos u hget hx₂_c hx₂_rep hx₂_pos
        ((hx₂_fr.apply rU (notMem rfl)).trans (by simp [x₁]))
    refine ⟨y, 99 * (uWork u (initDischarge st) - uWork u res) + 8 * st.pos + 121,
      (h1.seq (h2.seq (hx₂_ex.seq (ExecWithin.branch_pos (cond := .eq rRel cOne)
        (neg := ram[ rPos ← rPos + cOne ]) (by simp [Cond.holds_eq, hx₂_rel, hx₂_c.hcOne])
        hy_ex)))).mono (by omega), ?_,
      hy_c, (hfr₀₂.mono (subMem rfl)).trans (hy_fr.mono (subMem rfl)),
      hst1_eq ▸ hy_pos, hst1_eq ▸ hy_rep⟩
    have hrank_lt := hstep.rank_lt
    unfold outerPot
    have hmul : (8 * N + 12) * remRel (refineLoop (scaledNetwork M) ε 1 st) + (8 * N + 12) ≤
        (8 * N + 12) * remRel st := by
      simpa only [Nat.mul_add, mul_one] using Nat.mul_le_mul_left (8 * N + 12) hrem_step
    omega

private theorem refineLoopCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M) :
    ∀ (fuel : ℕ) (st : RefineState (scaledNetwork M)) (x : Data 38),
      RefineInv (scaledNetwork M) ε f₀ π₀ st → refineRank st ≤ fuel →
      CtxInv inst x → RefineMemRep inst.n N M st.flow st.pi st.cur st.ord x.mem →
      x.regs rN = N → x.regs rTwoN = 2 * N → x.regs rEpsEnc = Signed.encode (ε : ℤ) →
      x.regs rPos = st.pos →
      ∃ y, ExecWithin w (Code.loop (.lt rPos rN) outerRefineBody) x y (outerPot st + 2) ∧
        CtxInv inst y ∧ RegFrame (rU :: rPos :: dischargeDirty) x y ∧
        RefineMemRep inst.n N M (refineLoop (scaledNetwork M) ε fuel st).flow
          (refineLoop (scaledNetwork M) ε fuel st).pi
          (refineLoop (scaledNetwork M) ε fuel st).cur
          (refineLoop (scaledNetwork M) ε fuel st).ord y.mem
  | 0, st, x, hinv, hrank, hx, hrep, hrN, _, _, hrPos => by
    unfold refineRank at hrank
    exact ⟨x, (ExecWithin.loop_exit (by
      simpa only [Cond.holds_lt, hrPos, hrN] using not_lt.mpr (Nat.sub_eq_zero_iff_le.mp
        (Nat.eq_zero_of_le_zero (Nat.le_of_add_left_le hrank))))).mono (Nat.le_add_left 2 _),
      hx, RegFrame.refl x, hrep⟩
  | fuel + 1, st, x, hinv, hrank, hx, hrep, hrN, hr2N, hrEE, hrPos => by
    rw [refineLoop_succ_eq]
    by_cases hpos : st.pos < N
    · have hstep := refine_step_inv hε hopt₀ st hinv hpos
        (List.getElem?_eq_getElem ((admissibleOrdered_length_eq hinv.ordOk).symm ▸ hpos))
      obtain ⟨x₁, T, hx₁_ex, hpot, hx₁_c, hx₁_fr, hx₁_pos, hx₁_rep⟩ :=
        outerRefineBody_spec inst M hw hctx hε hε_le hopt₀ hpi0_bound hinv hpos hx hrep hrN hr2N
          hrEE hrPos
      obtain ⟨y, hy_ex, hy_c, hy_fr, hy_rep⟩ :=
        refineLoopCode_spec hw hctx hε hε_le hopt₀ hpi0_bound fuel
          (refineLoop (scaledNetwork M) ε 1 st) x₁ hstep.inv
          (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le hstep.rank_lt hrank)) hx₁_c hx₁_rep
          ((hx₁_fr.apply rN (notMem rfl)).trans hrN)
          ((hx₁_fr.apply rTwoN (notMem rfl)).trans hr2N)
          ((hx₁_fr.apply rEpsEnc (notMem rfl)).trans hrEE) hx₁_pos
      exact ⟨y, (ExecWithin.loop_iter (by simpa only [Cond.holds_lt, hrPos, hrN] using hpos)
          hx₁_ex hy_ex).mono (by omega), hy_c, hx₁_fr.trans hy_fr, hy_rep⟩
    · rw [refineLoop_of_not_lt (scaledNetwork M) ε st hpos 1,
        refineLoop_of_not_lt (scaledNetwork M) ε st hpos fuel]
      exact ⟨x, (ExecWithin.loop_exit (by simpa only [Cond.holds_lt, hrPos, hrN] using hpos)).mono
        (Nat.le_add_left 2 _), hx, RegFrame.refl x, hrep⟩

private theorem outerPot_initRefineState_le {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    (f₀ : Pseudoflow M) (π₀ : Fin N → ℤ) :
    outerPot (initRefineState M f₀ π₀) ≤ 993 * N * N * N + 531 * N * N + 125 * N := by
  unfold outerPot totalWork refineRank remRel
  simp only [Finset.sum_const_zero, Nat.sub_zero, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have h1 : 3 * (N - 1) ≤ 3 * N := Nat.mul_le_mul_left 3 (Nat.sub_le N 1)
  have h3 : N * (3 * (N - 1) * (2 * N + 1) + 2 * N) ≤ 6 * (N * (N * N)) + 5 * (N * N) := by
    refine (Nat.mul_le_mul_left N
      (Nat.add_le_add_right (Nat.mul_le_mul_right (2 * N + 1) h1) (2 * N))).trans ?_
    rw [Nat.mul_add (3 * N), Nat.mul_one, Nat.mul_assoc 3 N (2 * N), Nat.mul_left_comm N 2 N,
      ← Nat.mul_assoc 3 2, Nat.mul_add N, Nat.mul_add N, Nat.mul_left_comm N (3 * 2),
      Nat.mul_left_comm N 3, Nat.mul_left_comm N 2]
    omega
  have h4 : 3 * N * (N - 1) ≤ 3 * (N * N) :=
    (Nat.mul_le_mul_left (3 * N) (Nat.sub_le N 1)).trans (Nat.mul_assoc 3 N N).le
  have h5 : 3 * N * (N - 1) * N ≤ 3 * (N * (N * N)) :=
    (Nat.mul_le_mul_right N h4).trans (by rw [Nat.mul_comm _ N, Nat.mul_left_comm N 3])
  have h6 : (8 * N + 12) * (3 * N * (N - 1)) ≤ 24 * (N * (N * N)) + 36 * (N * N) := by
    refine (Nat.mul_le_mul_left (8 * N + 12) h4).trans ?_
    rw [Nat.add_mul, Nat.mul_assoc 8 N, Nat.mul_left_comm N 3, ← Nat.mul_assoc 8 3,
      ← Nat.mul_assoc 12 3]
  simp only [Nat.mul_assoc] at h3 h5 h6 ⊢
  omega

theorem refineCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {ε : ℕ} (hε : 0 < ε) (hε_le : ε ≤ maxScaledCost M)
    {f₀ : (scaledNetwork M).Flow} {π₀ : Fin N → ℤ}
    (hopt₀ : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * (ε : ℤ)))
    (hpi0_bound : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * ε ≤ 6 * N * maxScaledCost M)
    {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrEE : x.regs rEpsEnc = Signed.encode (ε : ℤ))
    (hrep : WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ x.mem)
    (hpi : ∀ v : Fin N, x.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) :
    ∃ y, ExecWithin w refineCode x y (1800 * N * N * N + 20) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = x.regs rEps ∧ y.regs rEpsEnc = Signed.encode (ε : ℤ) ∧
      WorkRep inst.n N M
        ⟨(refineLoop (scaledNetwork M) ε (3 * N * N * N + N + 1)
            (initRefineState (scaledNetwork M) (ofFlow f₀) π₀)).flow.toFun,
         (refineLoop (scaledNetwork M) ε (3 * N * N * N + N + 1)
            (initRefineState (scaledNetwork M) (ofFlow f₀) π₀)).flow.le_cap⟩ y.mem ∧
      (∀ v : Fin N, y.mem (piAddr inst.n + v.val) =
        Signed.encode ((refineLoop (scaledNetwork M) ε (3 * N * N * N + N + 1)
          (initRefineState (scaledNetwork M) (ofFlow f₀) π₀)).pi v)) := by
  have hN_pos := hctx.hN_pos
  have hpi_abs₀ : ∀ z, (π₀ z).natAbs ≤ 6 * N * maxScaledCost M := fun z =>
    (Nat.le_add_right _ _).trans (hpi0_bound z)
  -- Phase 1: saturate negative-reduced-cost arcs and reset `rPos := 0`.
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee, hx₁_rep⟩ :=
    saturateCode_spec inst M hw hctx hpi_abs₀ hx hrN hr2N hrep hpi
  have hpos0 := exec_zero_reg w hx₁_c rPos
  -- Phase 2: run the outer relabel-to-front loop from `initRefineState`.
  obtain ⟨hinv₀, hrank₀⟩ :=
    initRefineState_inv (M := scaledNetwork M) (ε := ε) (f₀ := f₀) (π₀ := π₀)
  obtain ⟨y, hy_ex, hy_c, hy_fr, hy_rep⟩ :=
    refineLoopCode_spec inst M hw hctx hε hε_le hopt₀ hpi0_bound (3 * N * N * N + N + 1)
      (initRefineState (scaledNetwork M) (ofFlow f₀) π₀)
      (x₁.set rPos 0) hinv₀ hrank₀ (by ctxPreserve)
      (by simpa only [Data.set_mem] using hx₁_rep) (by wram_simp [hx₁_n]) (by wram_simp [hx₁_2n])
      (by wram_simp [hx₁_ee, hrEE]) (by simp)
  have hpot_bound := outerPot_initRefineState_le (scaledNetwork M) (ofFlow f₀) π₀
  have hN2 : N * N ≤ N * N * N := Nat.le_mul_of_pos_right _ hN_pos
  have hN1_le : N ≤ N * N * N := (Nat.le_mul_of_pos_right _ hN_pos).trans hN2
  refine ⟨y, (hx₁_ex.seq (hpos0.seq hy_ex)).mono ?_,
    hy_c, (hy_fr.apply rN (notMem rfl)).trans (by wram_simp [hx₁_n]),
    (hy_fr.apply rTwoN (notMem rfl)).trans (by wram_simp [hx₁_2n]),
    (hy_fr.apply rEps (notMem rfl)).trans (by wram_simp [hx₁_e]),
    (hy_fr.apply rEpsEnc (notMem rfl)).trans (by wram_simp [hx₁_ee, hrEE]),
    ⟨hy_rep.hcap, hy_rep.hcost, hy_rep.hflow⟩, hy_rep.hpi⟩
  simp only [Nat.mul_assoc] at hpot_bound hN2 hN1_le ⊢
  omega

end RefineOuter

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
