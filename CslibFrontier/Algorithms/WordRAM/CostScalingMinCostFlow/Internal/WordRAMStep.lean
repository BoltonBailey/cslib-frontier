/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMSaturate
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.List.RowMajor

/-!
# Word-RAM slot lookup, push, and relabel subroutine specifications

Proves the per-operation execution specs used inside `discharge`:
* `loadSlotCode_spec`: inspects slot `c < 2 * N` leaving vertex `u`, computing its residual
  capacity `f.resCap (slotArc u c hc)` and admissibility bit.
* `advanceCurCode_spec`: increments `cur[u]` by one in both `rCur` and memory.
* `pushStepCode_spec`: executes a saturating or nonsaturating push of
  `pushDelta f u (slotArc u c hc)` units along an admissible slot, updating `flow`, `ex`, and
  `cur` while preserving `RefineMemRep`.
* `relabelStepCode_spec`: lowers `π u` by `ε` (`relabelPi π u ε`) and resets `cur u := 0` while
  preserving `RefineMemRep`.

## Implementation notes

* Helper definitions `slotArcIdx`, `pushDelta`, `pushSlotFlow`, and `pushNextCur` factor repeated
  expressions out of theorem statements so no theorem carries inline `let` bindings.
* `loadSlot_pos_spec` and `loadSlot_zero_post` share the common positive- and zero-residual-capacity
  postconditions across the forward (`c < N`) and backward (`N ≤ c < 2 * N`) slot-loading paths.
* Destination-excess updates delegate directly to `exec_exCellSignedOp` (from `WordRAMSaturate`),
  and saturating cursor updates reuse `advanceCurCode_spec`.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
open Cslib.WordRAM

/-! ### Helper definitions for slot indexing, push updates, and register frames -/

/-- Row-major flat index of the underlying directed arc for residual arc `a` leaving `u`. -/
@[expose] def slotArcIdx {N : ℕ} (u : Fin N) (a : ResArc (Fin N)) : ℕ :=
  if a.isFwd then u.val * N + a.dst.val else a.dst.val * N + u.val

/-- Push amount `min (f.excess u).toNat (f.resCap a)` along residual arc `a` out of `u`. -/
@[expose] def pushDelta {N : ℕ} {M : CostNetwork (Fin N) ℤ} (f : Pseudoflow M)
    (u : Fin N) (a : ResArc (Fin N)) : ℕ :=
  min (f.excess u).toNat (f.resCap a)

/-- Pseudoflow obtained by pushing `pushDelta` units along `slotArc u c hc`. -/
@[expose] def pushSlotFlow {N : ℕ} {M : CostNetwork (Fin N) ℤ} (f : Pseudoflow M)
    (u : Fin N) (c : ℕ) (hc : c < 2 * N) : Pseudoflow M :=
  pushArc f (slotArc u c hc) (pushDelta f u (slotArc u c hc)) (Nat.min_le_right _ _)

/-- Updated current-arc table after a push of `δ` units on an arc of residual capacity `rcCap`. -/
@[expose] def pushNextCur {N : ℕ} (cur : Fin N → ℕ) (u : Fin N) (c δ rcCap : ℕ) : Fin N → ℕ :=
  if δ = rcCap then Function.update cur u (c + 1) else cur

/-- Flow value stored at the underlying directed arc of `a` leaving `u`. -/
private def slotArcFlowVal {N : ℕ} {M : CostNetwork (Fin N) ℤ} (f : Pseudoflow M)
    (u : Fin N) (a : ResArc (Fin N)) : ℕ :=
  if a.isFwd then f.toFun u a.dst else f.toFun a.dst u

/-- Registers potentially modified by `loadSlotCode`. -/
@[expose] def loadSlotDirty : List (Fin 38) :=
  rV :: rIdx :: rAddr :: rAddr2 :: rRc :: rEx :: signedScratchRegs

/-- Registers potentially modified by `pushStepCode`. -/
@[expose] def pushStepDirty : List (Fin 38) :=
  rAddr :: rAddr2 :: rCur :: rDelta :: rEx :: signedScratchRegs

/-- Registers potentially modified by `relabelStepCode`. -/
@[expose] def relabelStepDirty : List (Fin 38) :=
  rAddr :: rCur :: rRel :: signedScratchRegs

private theorem fits_val_of_two_ex_bound {inst : CostFlowInstance} {w k : ℕ}
    (hw : Fits w inst.wordBound) (hk : k ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap) :
    Fits w k :=
  fits_val_of_ex_bound hw (hk.trans
    ((Nat.mul_le_mul_right inst.maxCap
      (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl))).trans (Nat.le_add_right _ 2)))

private theorem fits_val_of_two_ex_double {inst : CostFlowInstance} {w k : ℕ}
    (hw : Fits w inst.wordBound) (hk : k ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap) :
    Fits w (k + k) := fits_val_of_ex_bound hw (by
  have h1 := Nat.add_le_add hk hk
  rw [← Nat.add_mul, ← Nat.add_mul] at h1
  exact h1.trans (Nat.le_add_right _ 2))

/-! ### Slot inspection (`loadSlotCode`) -/

section LoadSlot

variable (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ) {w : ℕ}

private theorem loadSlot_pos_spec (hw : Fits w inst.wordBound)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {v : Fin N} {a : ResArc (Fin N)}
    {op : Code .standard 38} {k : ℕ} {P : ℕ → ℕ → Prop} {x x₁ : Data 38} {r1 : ℤ} {idx_val : ℕ}
    (hx : CtxInv inst x) (hx₁_mem : x₁.mem = x.mem) (hfr₁ : RegFrame loadSlotDirty x x₁)
    (hx₁_v : x₁.regs rV = v.val) (hx₁_idx : x₁.regs rIdx = idx_val)
    (hx₁_rc : x₁.regs rRc = f.resCap a)
    (hop : ∃ y₁, ExecWithin w op x₁ y₁ k ∧
      y₁.regs Signed.result = Signed.encode r1 ∧ Signed.Frame x₁ y₁)
    (hf_piv : Fits w (piAddr inst.n + v.val))
    (hr1_sf : GenericRAM.Signed.Fits (w - 2) r1) (hpv_sf : GenericRAM.Signed.Fits (w - 2) (π v))
    (hpv_m : x.mem (piAddr inst.n + v.val) = Signed.encode (π v))
    (hpos : 0 < f.resCap a) (hrc_eq : resReducedCost (scaledNetwork M) π a = r1 - π v)
    (hbud : P k 21) :
    WP w op x₁ fun y₁ T₁ => WP w subPiVMod2Code y₁ fun y₂ T₂ =>
      P T₁ T₂ ∧ CtxInv inst y₂ ∧ y₂.mem = x.mem ∧ RegFrame loadSlotDirty x y₂ ∧
      y₂.regs rV = v.val ∧ y₂.regs rIdx = idx_val ∧ y₂.regs rRc = f.resCap a ∧
      y₂.regs rEx =
        if 0 < f.resCap a ∧ resReducedCost (scaledNetwork M) π a < 0 then 1 else 0 := by
  have hx₁_ctx : CtxInv inst x₁ :=
    hfr₁.ctxInv hx (fun addr _ => congrFun hx₁_mem addr) (disjCtx rfl)
  obtain ⟨y₁, hy₁_ex, hy₁_res, hy₁_fr⟩ := hop
  obtain ⟨hy₁_ctx, hy₁_m, hfr_y₁⟩ := signedOp_ctx_frame hx₁_ctx hy₁_fr
  have hy₁_mem : y₁.mem = x.mem := hy₁_m.trans hx₁_mem
  obtain ⟨y₂, hy₂_ex, hy₂_ctx, hy₂_mem, hfr₂, _, hy₂_exr⟩ :=
    exec_signedSub_pi_mod2 inst hw hy₁_ctx ((hfr_y₁.apply rV (notMem rfl)).trans hx₁_v)
      hf_piv hr1_sf hpv_sf hy₁_res (hy₁_mem ▸ hpv_m)
  have hfr_tail : RegFrame (rAddr :: rEx :: signedScratchRegs) x₁ y₂ :=
    (hfr_y₁.mono (subMem rfl)).trans hfr₂
  exact WP.of_execWithin hy₁_ex (WP.of_execWithin hy₂_ex ⟨hbud, hy₂_ctx, hy₂_mem.trans hy₁_mem,
    hfr₁.trans (hfr_tail.mono (subMem rfl)),
    (hfr_tail.apply rV (notMem rfl)).trans hx₁_v,
    (hfr_tail.apply rIdx (notMem rfl)).trans hx₁_idx,
    (hfr_tail.apply rRc (notMem rfl)).trans hx₁_rc, by simp only [hy₂_exr, hrc_eq, hpos, true_and]⟩)

private theorem loadSlot_zero_post {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ}
    {v : Fin N} {a : ResArc (Fin N)} {x y : Data 38} {idx_val : ℕ}
    (hx : CtxInv inst x) (hy_mem : y.mem = x.mem) (hfr : RegFrame loadSlotDirty x y)
    (hy_v : y.regs rV = v.val) (hy_idx : y.regs rIdx = idx_val)
    (hy_rc : y.regs rRc = f.resCap a) (hy_ex : y.regs rEx = 0) (hnot : ¬ 0 < f.resCap a) :
    CtxInv inst y ∧ y.mem = x.mem ∧ RegFrame loadSlotDirty x y ∧
      y.regs rV = v.val ∧ y.regs rIdx = idx_val ∧ y.regs rRc = f.resCap a ∧
      y.regs rEx =
        if 0 < f.resCap a ∧ resReducedCost (scaledNetwork M) π a < 0 then 1 else 0 :=
  ⟨hfr.ctxInv hx (fun addr _ => congrFun hy_mem addr) (disjCtx rfl), hy_mem, hfr,
    hy_v, hy_idx, hy_rc, by simp only [hy_ex, hnot, false_and, ↓reduceIte]⟩

private theorem loadSlotFwdCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u v : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = v.val) :
    ∃ y, ExecWithin w loadSlotFwdCode x y 49 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧ RegFrame loadSlotDirty x y ∧
      y.regs rV = v.val ∧ y.regs rIdx = u.val * N + v.val ∧
      y.regs rRc = f.resCap ⟨u, v, true⟩ ∧
      y.regs rEx =
        if 0 < f.resCap ⟨u, v, true⟩ ∧ resReducedCost (scaledNetwork M) π ⟨u, v, true⟩ < 0
        then 1 else 0 := by
  obtain ⟨hf1, hf2, hf3, hf5, hf4, hf6, hf7⟩ := fits_arc_addrs inst hw hctx u v
  have hf_rc : Fits w (M.cap u v - f.toFun u v) :=
    fits_val_of_two_ex_bound hw ((Nat.sub_le _ _).trans (hctx.hcap_bound u v))
  have hle_fl : f.toFun u v ≤ M.cap u v := f.le_cap u v
  unfold loadSlotFwdCode
  by_cases hpos : 0 < M.cap u v - f.toFun u v
  · obtain ⟨hc_sf, hpu_sf, hsum_sf, -, hpv_sf⟩ := signed_fits_arc_rc_parts hw hctx hpi_abs u v u v
    wram_exec (disch := first | assumption | exact Nat.le_refl _ | exact Nat.le_of_ble_eq_true rfl)
      [hrCur, hrU, hrN, hx.hbaseCap, hrep.hcap u v, hx.hbaseFlow,
      hrep.hflow u v, hx.hcZero, hpos, hx.hbaseScCost, hrep.hcost u v, hx.hbasePi, hrep.hpi u,
      hf1, hf2, hf3, hf4, hf_rc, hf5, hf6]
    refine WP.name fun x₁ hx₁ => loadSlot_pos_spec inst M hw (a := ⟨u, v, true⟩)
      (idx_val := u.val * N + v.val) hx (hx₁ ▸ rfl) (hx₁ ▸ by regFrame)
      (hx₁ ▸ by wram_simp) (hx₁ ▸ by wram_simp)
      (hx₁ ▸ by wram_simp [Pseudoflow.resCap, scaledNetwork])
      (exec_signedAdd_w hw hc_sf hpu_sf x₁ (hx₁ ▸ by wram_simp) (hx₁ ▸ by wram_simp))
      hf7 hsum_sf hpv_sf (hrep.hpi v) hpos rfl ?_
    exact Nat.le_of_ble_eq_true rfl
  · wram_exec (disch := first | assumption | exact Nat.le_refl _ | exact Nat.le_of_ble_eq_true rfl)
      [hrCur, hrU, hrN, hx.hbaseCap, hrep.hcap u v, hx.hbaseFlow,
      hrep.hflow u v, hx.hcZero, hpos, hf1, hf2, hf3, hf4, hf_rc]
    exact loadSlot_zero_post inst M (a := ⟨u, v, true⟩) hx rfl (by regFrame)
      (by wram_simp) (by wram_simp) (by wram_simp [Pseudoflow.resCap, scaledNetwork])
      (by wram_simp) hpos

private theorem loadSlotBwdCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u v : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = N + v.val) :
    ∃ y, ExecWithin w loadSlotBwdCode x y 49 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧ RegFrame loadSlotDirty x y ∧
      y.regs rV = v.val ∧ y.regs rIdx = v.val * N + u.val ∧
      y.regs rRc = f.resCap ⟨u, v, false⟩ ∧
      y.regs rEx =
        if 0 < f.resCap ⟨u, v, false⟩ ∧ resReducedCost (scaledNetwork M) π ⟨u, v, false⟩ < 0
        then 1 else 0 := by
  have hsub : N + v.val - N = v.val := Nat.add_sub_cancel_left N v.val
  have hle_N : N ≤ N + v.val := Nat.le_add_right N v.val
  have hf0 : Fits w v.val := fits_of_le_succ_n hw (v.isLt.le.trans hctx.hN_le)
  obtain ⟨hf1, hf2, -, hf5, hf3, hf6, hf4⟩ := fits_arc_addrs inst hw hctx v u
  have hcost_eq : resReducedCost (scaledNetwork M) π ⟨u, v, false⟩ =
      π u - (scaledNetwork M).cost v u - π v := by
    simp only [resReducedCost, CostNetwork.resCost, Bool.false_eq_true, ↓reduceIte,
      neg_add_eq_sub]
  unfold loadSlotBwdCode
  by_cases hpos : 0 < f.toFun v u
  · obtain ⟨hc_sf, hpu_sf, -, hdiff_sf, hpv_sf⟩ := signed_fits_arc_rc_parts hw hctx hpi_abs v u u v
    wram_exec (disch := first | assumption | exact Nat.le_refl _ | exact Nat.le_of_ble_eq_true rfl)
      [hrCur, hrN, hsub, hrU, hx.hbaseFlow, hrep.hflow v u,
      hx.hcZero, hpos, hx.hbasePi, hrep.hpi u, hx.hbaseScCost, hrep.hcost v u,
      hf0, hf1, hf2, hf3, hf4, hf5]
    refine WP.name fun x₁ hx₁ => loadSlot_pos_spec inst M hw (a := ⟨u, v, false⟩)
      (idx_val := v.val * N + u.val) hx (hx₁ ▸ rfl) (hx₁ ▸ by regFrame)
      (hx₁ ▸ by wram_simp) (hx₁ ▸ by wram_simp)
      (hx₁ ▸ by wram_simp [Pseudoflow.resCap, scaledNetwork, Bool.false_eq_true, ↓reduceIte])
      (exec_signedSub_w hw hpu_sf hc_sf x₁ (hx₁ ▸ by wram_simp) (hx₁ ▸ by wram_simp))
      hf6 hdiff_sf hpv_sf (hrep.hpi v) hpos hcost_eq ?_
    exact Nat.le_of_ble_eq_true rfl
  · wram_exec (disch := first | assumption | exact Nat.le_refl _ | exact Nat.le_of_ble_eq_true rfl)
      [hrCur, hrN, hsub, hrU, hx.hbaseFlow, hrep.hflow v u,
      hx.hcZero, hpos, hf0, hf1, hf2, hf3]
    exact loadSlot_zero_post inst M (a := ⟨u, v, false⟩) hx rfl (by regFrame)
      (by wram_simp) (by wram_simp)
      (by wram_simp [Pseudoflow.resCap, scaledNetwork, Bool.false_eq_true, ↓reduceIte])
      (by wram_simp) hpos

theorem loadSlotCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c) :
    ∃ y, ExecWithin w loadSlotCode x y 51 ∧
      CtxInv inst y ∧ y.mem = x.mem ∧ RegFrame loadSlotDirty x y ∧
      y.regs rV = (slotArc u c hc).dst.val ∧
      y.regs rIdx = slotArcIdx u (slotArc u c hc) ∧
      y.regs rRc = f.resCap (slotArc u c hc) ∧
      y.regs rEx =
        if 0 < f.resCap (slotArc u c hc) ∧
            resReducedCost (scaledNetwork M) π (slotArc u c hc) < 0
        then 1 else 0 := by
  by_cases hlt : c < N
  · obtain ⟨y, hy_ex, hrest⟩ :=
      loadSlotFwdCode_spec inst M hw hctx hpi_abs u ⟨c, hlt⟩ hx hrep hrN hrU hrCur
    exact ⟨y, (ExecWithin.branch_pos (cond := .lt rCur rN) (neg := loadSlotBwdCode)
        (by simpa only [Cond.holds_lt, hrCur, hrN] using hlt) hy_ex).mono
        (Nat.le_of_ble_eq_true rfl),
      by simpa only [slotArc, slotArcIdx, dite_eq_left hlt, ↓reduceIte] using hrest⟩
  · have hge : N ≤ c := not_lt.mp hlt
    let v : Fin N := ⟨c - N, Nat.sub_lt_left_of_lt_add hge (Nat.two_mul N ▸ hc)⟩
    obtain ⟨y, hy_ex, hrest⟩ := loadSlotBwdCode_spec inst M hw hctx hpi_abs u v hx hrep hrN hrU
      (hrCur.trans (Nat.add_sub_of_le hge).symm)
    exact ⟨y, (ExecWithin.branch_neg (cond := .lt rCur rN) (pos := loadSlotFwdCode)
        (by simpa only [Cond.holds_lt, hrCur, hrN] using hlt) hy_ex).mono
        (Nat.le_of_ble_eq_true rfl),
      by simpa only [slotArc, slotArcIdx, dite_eq_right hlt, Bool.false_eq_true, ↓reduceIte]
        using hrest⟩

end LoadSlot

/-! ### Cursor advance, push, and relabel operations -/

section PushAndRelabel

theorem advanceCurCode_spec (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ)
    {w : ℕ} (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c) :
    ∃ y, ExecWithin w advanceCurCode x y 3 ∧
      CtxInv inst y ∧ RegFrame [rCur, rAddr] x y ∧ y.regs rCur = c + 1 ∧
      RefineMemRep inst.n N M f π (Function.update cur u (c + 1)) ord y.mem := by
  have hN1 := hctx.hN_le
  have hf_c1 : Fits w (c + 1) := fits_addr_of_le_2n hw
    ((Nat.succ_le_of_lt hc).trans (Nat.mul_le_mul_left 2 hN1 |>.trans
      (Nat.mul_add 2 inst.n 1 ▸ Nat.le_refl _)))
  obtain ⟨hf_curu, hge_curu⟩ := curAddr_fits_ge inst hw hctx u
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [advanceCurCode, hrCur, hx.hcOne, hx.hbaseCur, hrU, hf_c1, hf_curu]
  refine ⟨by ctxPreserve, by regFrame, by wram_simp, ?_⟩
  simpa only [Data.write_mem, Data.set_mem] using hrep.update_cur hN1 u (c + 1)

private theorem pushMinCode_spec (inst : CostFlowInstance) {w exNat rcCap : ℕ}
    {x : Data 38} (hx : CtxInv inst x) (hrDel : x.regs rDelta = exNat) (hrRc : x.regs rRc = rcCap) :
    ∃ x₁, ExecWithin w pushMinCode x x₁ 3 ∧
      CtxInv inst x₁ ∧ x₁.mem = x.mem ∧ RegFrame [rAddr2] x x₁ ∧
      x₁.regs rAddr2 = min exNat rcCap := by
  by_cases hlt : exNat < rcCap
  · exact ⟨x.set rAddr2 (x.regs rDelta),
      (ExecWithin.branch_pos (x := x) (cond := .lt rDelta rRc)
        (by simpa only [Cond.holds_lt, hrDel, hrRc] using hlt)
        (ExecWithin.copy (d := rAddr2) (s := rDelta))).mono (Nat.le_of_ble_eq_true rfl),
      by ctxPreserve, rfl, fun r hr => Data.set_regs_of_ne (by simpa using hr) _,
      by simp [hrDel, Nat.min_eq_left hlt.le]⟩
  · exact ⟨x.set rAddr2 (x.regs rRc),
      (ExecWithin.branch_neg (x := x) (cond := .lt rDelta rRc)
        (by simpa only [Cond.holds_lt, hrDel, hrRc] using hlt)
        (ExecWithin.copy (d := rAddr2) (s := rRc))).mono (Nat.le_of_ble_eq_true rfl),
      by ctxPreserve, rfl, fun r hr => Data.set_regs_of_ne (by simpa using hr) _,
      by simp [hrRc, Nat.min_eq_right (not_lt.mp hlt)]⟩

private theorem pushFlowLoadCode_spec (inst : CostFlowInstance) {w idx flVal : ℕ}
    (hf_fl : Fits w (flowAddr inst.n + idx)) {x : Data 38} (hx : CtxInv inst x)
    (hrIdx : x.regs rIdx = idx) (hm : x.mem (flowAddr inst.n + idx) = flVal) :
    ∃ x₁, ExecWithin w pushFlowLoadCode x x₁ 2 ∧ CtxInv inst x₁ ∧ x₁.mem = x.mem ∧
      RegFrame [rAddr, rEx] x x₁ ∧
      x₁.regs rAddr = flowAddr inst.n + idx ∧ x₁.regs rEx = flVal := by
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [pushFlowLoadCode, hx.hbaseFlow, hrIdx, hm, hf_fl]
  exact ⟨by ctxPreserve, rfl, by regFrame, by wram_simp, by wram_simp⟩

private theorem pushFlowDeltaCode_spec (inst : CostFlowInstance) {w c N flVal δ : ℕ}
    (hf_new : Fits w (if c < N then flVal + δ else flVal - δ)) {x : Data 38} (hx : CtxInv inst x)
    (hrCur : x.regs rCur = c) (hrN : x.regs rN = N) (hrEx : x.regs rEx = flVal)
    (hrA2 : x.regs rAddr2 = δ) :
    ∃ x₁, ExecWithin w pushFlowDeltaCode x x₁ 3 ∧ CtxInv inst x₁ ∧ x₁.mem = x.mem ∧
      RegFrame [rEx] x x₁ ∧ x₁.regs rEx = if c < N then flVal + δ else flVal - δ := by
  by_cases hlt : c < N
  · simp only [hlt, ↓reduceIte] at hf_new ⊢
    have hbin : ExecWithin w (ram[ rEx ← rEx + rAddr2 ]) x (x.set rEx (flVal + δ)) 1 := by
      simpa only [BinOp.eval, hrEx, hrA2] using ExecWithin.bin (w := w) (x := x) (f := .add)
        (d := rEx) (i := rEx) (j := rAddr2) (by simpa only [BinOp.eval, hrEx, hrA2] using hf_new)
    exact ⟨x.set rEx (flVal + δ), (ExecWithin.branch_pos (cond := .lt rCur rN)
        (by simpa only [Cond.holds_lt, hrCur, hrN] using hlt) hbin).mono
        (Nat.le_of_ble_eq_true rfl),
      by ctxPreserve, rfl, fun r hr => Data.set_regs_of_ne (by simpa using hr) _, by simp⟩
  · simp only [hlt, ↓reduceIte] at hf_new ⊢
    have hbin : ExecWithin w (ram[ rEx ← rEx - rAddr2 ]) x (x.set rEx (flVal - δ)) 1 := by
      simpa only [BinOp.eval, hrEx, hrA2] using ExecWithin.bin (w := w) (x := x) (f := .sub)
        (d := rEx) (i := rEx) (j := rAddr2) (by simpa only [BinOp.eval, hrEx, hrA2] using hf_new)
    exact ⟨x.set rEx (flVal - δ), (ExecWithin.branch_neg (cond := .lt rCur rN)
        (by simpa only [Cond.holds_lt, hrCur, hrN] using hlt) hbin).mono
        (Nat.le_of_ble_eq_true rfl),
      by ctxPreserve, rfl, fun r hr => Data.set_regs_of_ne (by simpa using hr) _, by simp⟩

private theorem pushFlowExUTail_spec (inst : CostFlowInstance) {w idx flNew exNat δ uVal : ℕ}
    (hge_fl : capAddr inst.n ≤ flowAddr inst.n + idx)
    (hge_exu : capAddr inst.n ≤ exAddr inst.n + uVal)
    (hf_sub : Fits w (exNat - δ)) (hf_2exu : Fits w ((exNat - δ) + (exNat - δ)))
    (hf_exu : Fits w (exAddr inst.n + uVal)) {x : Data 38} (hx : CtxInv inst x)
    (hrAddr : x.regs rAddr = flowAddr inst.n + idx) (hrEx : x.regs rEx = flNew)
    (hrDel : x.regs rDelta = exNat) (hrA2 : x.regs rAddr2 = δ) (hrU : x.regs rU = uVal) :
    ∃ x₁, ExecWithin w pushFlowExUTail x x₁ 5 ∧ CtxInv inst x₁ ∧
      RegFrame [rAddr, rEx, rDelta] x x₁ ∧ x₁.regs rDelta = exNat - δ ∧
      x₁.mem = Function.update (Function.update x.mem (flowAddr inst.n + idx) flNew)
        (exAddr inst.n + uVal) ((exNat - δ) + (exNat - δ)) := by
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [pushFlowExUTail, hrAddr, hrEx, hrDel, hrA2, hx.hbaseEx, hrU,
    hf_sub, hf_2exu, hf_exu]
  exact ⟨by ctxPreserve, by regFrame, by wram_simp, rfl⟩

private theorem slotArc_push_basic {N : ℕ} {M : CostNetwork (Fin N) ℤ}
    (f : Pseudoflow M) (u : Fin N) {c : ℕ} (hc : c < 2 * N)
    (hne : (slotArc u c hc).src ≠ (slotArc u c hc).dst)
    (δ : ℕ) (hδ : δ ≤ f.resCap (slotArc u c hc)) :
    (slotArc u c hc).src = u ∧ u ≠ (slotArc u c hc).dst ∧
    (pushArc f (slotArc u c hc) δ hδ).excess u = f.excess u - (δ : ℤ) ∧
    slotArcIdx u (slotArc u c hc) < N * N := by
  set a := slotArc u c hc
  have ha_src : a.src = u := by
    simp only [a, slotArc]
    split_ifs <;> rfl
  have huv : u ≠ a.dst := ha_src ▸ hne
  refine ⟨ha_src, huv, ?_, ?_⟩
  · have h := pseudoflow_excess_pushArc f hne δ hδ u
    simp only [ha_src, huv, ↓reduceIte, add_zero] at h
    exact h
  · unfold slotArcIdx
    split_ifs
    · exact List.mul_add_lt_sq u.isLt a.dst.isLt
    · exact List.mul_add_lt_sq a.dst.isLt u.isLt

private theorem slotArcFlowVal_pushArc {N : ℕ} {M : CostNetwork (Fin N) ℤ}
    (f : Pseudoflow M) (u : Fin N) {c : ℕ} (hc : c < 2 * N)
    (δ : ℕ) (hδ : δ ≤ f.resCap (slotArc u c hc)) :
    (if c < N then slotArcFlowVal f u (slotArc u c hc) + δ
      else slotArcFlowVal f u (slotArc u c hc) - δ) =
      slotArcFlowVal (pushArc f (slotArc u c hc) δ hδ) u (slotArc u c hc) := by
  unfold slotArcFlowVal pushArc
  dsimp only
  by_cases hlt : c < N <;> simp [slotArc, hlt]

private theorem slotArc_push_flow_fits {inst : CostFlowInstance} {N : ℕ}
    {M : CostNetwork (Fin N) ℤ} {w : ℕ} (hw : Fits w inst.wordBound)
    (hctx : ScalingCtx inst N M) (f : Pseudoflow (scaledNetwork M)) (u : Fin N)
    {c : ℕ} (hc : c < 2 * N) {δ : ℕ} (hδ : δ ≤ f.resCap (slotArc u c hc)) :
    Fits w (if c < N then slotArcFlowVal f u (slotArc u c hc) + δ
      else slotArcFlowVal f u (slotArc u c hc) - δ) := by
  set a := slotArc u c hc
  have hfwd_iff : c < N ↔ a.isFwd = true := by
    simp only [a, slotArc]
    split_ifs with h <;> simp [h]
  by_cases hlt : c < N
  · have hf_t : a.isFwd = true := hfwd_iff.mp hlt
    have ha_src : a.src = u := by simp [a, slotArc, hlt]
    simp only [hlt, hf_t, slotArcFlowVal, ↓reduceIte]
    have hrc' : f.resCap a = M.cap u a.dst - f.toFun u a.dst := by
      simp only [Pseudoflow.resCap, hf_t, ↓reduceIte, ha_src, scaledNetwork]
    have hle : f.toFun u a.dst + δ ≤ M.cap u a.dst :=
      (Nat.add_le_add_left (hrc' ▸ hδ) _).trans (Nat.add_sub_of_le (f.le_cap u a.dst)).le
    exact fits_val_of_two_ex_bound hw (hle.trans (hctx.hcap_bound u a.dst))
  · have hf_f : a.isFwd = false := Bool.eq_false_iff.mpr fun h => hlt (hfwd_iff.mpr h)
    simp only [hlt, hf_f, slotArcFlowVal, Bool.false_eq_true, ↓reduceIte]
    exact fits_val_of_two_ex_bound hw
      ((Nat.sub_le _ _).trans ((f.le_cap a.dst u).trans (hctx.hcap_bound a.dst u)))

variable (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ) {w : ℕ}

private theorem pushFlowExUBody_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N)
    (hact : 0 < f.excess u) (hne : (slotArc u c hc).src ≠ (slotArc u c hc).dst)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c)
    (hrDel : x.regs rDelta = (f.excess u).toNat)
    (hrIdx : x.regs rIdx = slotArcIdx u (slotArc u c hc))
    (hrA2 : x.regs rAddr2 = pushDelta f u (slotArc u c hc)) :
    ∃ x₁, ExecWithin w pushFlowExUBody x x₁ 11 ∧
      CtxInv inst x₁ ∧ RegFrame [rAddr, rEx, rDelta] x x₁ ∧
      x₁.regs rDelta = (f.excess u).toNat - pushDelta f u (slotArc u c hc) ∧
      x₁.mem = Function.update
        (Function.update x.mem (flowAddr inst.n + slotArcIdx u (slotArc u c hc))
          (slotArcFlowVal (pushSlotFlow f u c hc) u (slotArc u c hc)))
        (exAddr inst.n + u.val) (Signed.encode ((pushSlotFlow f u c hc).excess u)) := by
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hctx.hN_le hctx.hN_le
  set a := slotArc u c hc
  set exNat := (f.excess u).toNat
  set δ := pushDelta f u a
  set f' := pushSlotFlow f u c hc
  set idx := slotArcIdx u a
  obtain ⟨_, _, hex_u_eq, hidx_lt⟩ := slotArc_push_basic f u hc hne δ (Nat.min_le_right _ _)
  have hexNat_eq : exNat = (f.excess u).natAbs :=
    Int.ofNat.inj ((Int.toNat_of_nonneg hact.le).trans (Int.natAbs_of_nonneg hact.le).symm)
  have hexNat_bound : exNat ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap :=
    hexNat_eq ▸ hctx.hex_bound f u
  have hnew_exu_enc : (exNat - δ) + (exNat - δ) = Signed.encode (f'.excess u) := by
    have hEq : f'.excess u = ((exNat - δ : ℕ) : ℤ) := by
      dsimp only [f', pushSlotFlow]
      rw [hex_u_eq, Int.ofNat_sub (show δ ≤ exNat from Nat.min_le_left _ _),
        Int.toNat_of_nonneg hact.le]
    rw [hEq, Signed.encode_natCast_eq_add_self]
  have hfl_val : x.mem (flowAddr inst.n + idx) = slotArcFlowVal f u a := by
    dsimp only [idx, slotArcIdx, slotArcFlowVal]
    split_ifs
    · exact hrep.hflow u a.dst
    · exact hrep.hflow a.dst u
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_fr, hx₁_addr, hx₁_exr⟩ :=
    pushFlowLoadCode_spec inst (fits_flowAddr_add hw (hidx_lt.le.trans hsq)) hx hrIdx hfl_val
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_mem, hx₂_fr, hx₂_exr⟩ :=
    pushFlowDeltaCode_spec inst (δ := δ)
      (slotArc_push_flow_fits hw hctx f u hc (Nat.min_le_right _ _)) hx₁_c
      ((hx₁_fr.apply rCur (notMem rfl)).trans hrCur) ((hx₁_fr.apply rN (notMem rfl)).trans hrN)
      hx₁_exr ((hx₁_fr.apply rAddr2 (notMem rfl)).trans hrA2)
  obtain ⟨x₃, hx₃_ex, hx₃_c, hx₃_fr, hx₃_del, hx₃_mem⟩ :=
    pushFlowExUTail_spec inst (capAddr_le_flowAddr inst.n _) (capAddr_le_exAddr inst.n u.val)
      (fits_val_of_two_ex_bound hw ((Nat.sub_le _ _).trans hexNat_bound))
      (fits_val_of_two_ex_double hw ((Nat.sub_le _ _).trans hexNat_bound))
      (fits_exAddr_add hw (u.isLt.le.trans hctx.hN_le)) hx₂_c
      ((hx₂_fr.apply rAddr (notMem rfl)).trans hx₁_addr) hx₂_exr
      ((hx₂_fr.apply rDelta (notMem rfl)).trans ((hx₁_fr.apply rDelta (notMem rfl)).trans hrDel))
      ((hx₂_fr.apply rAddr2 (notMem rfl)).trans ((hx₁_fr.apply rAddr2 (notMem rfl)).trans hrA2))
      ((hx₂_fr.apply rU (notMem rfl)).trans ((hx₁_fr.apply rU (notMem rfl)).trans hrU))
  exact ⟨x₃, (hx₁_ex.seq (hx₂_ex.seq hx₃_ex)).mono (Nat.le_of_ble_eq_true rfl), hx₃_c,
    ((hx₁_fr.mono (subMem rfl)).trans (hx₂_fr.mono (subMem rfl))).trans hx₃_fr, hx₃_del, by
      rw [hx₃_mem, hx₂_mem, hx₁_mem,
        slotArcFlowVal_pushArc f u hc δ (Nat.min_le_right _ _), hnew_exu_enc]
      rfl⟩

private theorem refineMemRep_after_push (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) (hne : (slotArc u c hc).src ≠ (slotArc u c hc).dst)
    (δ : ℕ) (hδ : δ ≤ f.resCap (slotArc u c hc))
    {m0 : ℕ → ℕ} (hrep : RefineMemRep inst.n N M f π cur ord m0) :
    RefineMemRep inst.n N M (pushArc f (slotArc u c hc) δ hδ) π cur ord
      (Function.update
        (Function.update
          (Function.update m0 (flowAddr inst.n + slotArcIdx u (slotArc u c hc))
            (slotArcFlowVal (pushArc f (slotArc u c hc) δ hδ) u (slotArc u c hc)))
          (exAddr inst.n + u.val) (Signed.encode ((pushArc f (slotArc u c hc) δ hδ).excess u)))
        (exAddr inst.n + (slotArc u c hc).dst.val)
        (Signed.encode (f.excess (slotArc u c hc).dst + (δ : ℤ)))) := by
  have hN1 := hctx.hN_le
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hN1 hN1
  set a := slotArc u c hc
  set v := a.dst
  set f' := pushArc f a δ hδ
  set idx := slotArcIdx u a
  obtain ⟨ha_src, huv, _, hidx_lt⟩ := slotArc_push_basic f u hc hne δ hδ
  have hidx_sq : idx < (inst.n + 1) * (inst.n + 1) := hidx_lt.trans_le hsq
  have hex_v_eq : f'.excess v = f.excess v + (δ : ℤ) := by
    have h := pseudoflow_excess_pushArc f hne δ hδ v
    simpa only [v, a, ha_src, huv.symm, ↓reduceIte, sub_zero] using h
  have hother : ∀ addr, addr < flowAddr inst.n ∨ piAddr inst.n ≤ addr →
      Function.update (Function.update (Function.update m0 (flowAddr inst.n + idx)
        (slotArcFlowVal f' u a))
        (exAddr inst.n + u.val) (Signed.encode (f'.excess u)))
        (exAddr inst.n + v.val) (Signed.encode (f.excess v + (δ : ℤ))) addr = m0 addr := by
    intro addr h
    have hne_ex : ∀ z : Fin N, addr ≠ exAddr inst.n + z.val := fun z => h.elim
      (fun hlt => Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (flowAddr_le_exAddr inst.n z.val)))
      (fun hge => Nat.ne_of_gt
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (z.isLt.trans_le hN1) (exAddr inst.n)) hge))
    have hne_fl : addr ≠ flowAddr inst.n + idx := h.elim
      (fun hlt => Nat.ne_of_lt (Nat.lt_of_lt_of_le hlt (Nat.le_add_right _ _)))
      (fun hge => Nat.ne_of_gt (Nat.lt_of_lt_of_le
        (Nat.add_lt_add_left hidx_sq (flowAddr inst.n)) ((Nat.le_add_right _ _).trans hge)))
    rw [Function.update_of_ne (hne_ex v), Function.update_of_ne (hne_ex u),
      Function.update_of_ne hne_fl]
  refine ⟨fun p q => (hother _ (Or.inl (Nat.lt_of_lt_of_le (Nat.add_lt_add_left
        ((List.mul_add_lt_sq p.isLt q.isLt).trans_le hsq) (capAddr inst.n))
        (Nat.le_add_right _ _)))).trans (hrep.hcap p q),
    fun p q => (hother _ (Or.inl (Nat.add_lt_add_left
        ((List.mul_add_lt_sq p.isLt q.isLt).trans_le hsq) (scCostAddr inst.n)))).trans
      (hrep.hcost p q),
    fun p q => ?_, fun z => ?_,
    fun z => (hother _ (Or.inr (Nat.le_add_right _ _))).trans (hrep.hpi z),
    fun z => (hother _ (Or.inr ((Nat.le_add_right _ _).trans (Nat.le_add_right _ z.val)))).trans
      (hrep.hcur z),
    fun i hi z hget => (hother _ (Or.inr (((Nat.le_add_right _ _).trans
      (Nat.le_add_right _ _)).trans (Nat.le_add_right _ i)))).trans (hrep.hord i hi z hget)⟩
  · have hlt_pq := (List.mul_add_lt_sq p.isLt q.isLt).trans_le hsq
    rw [Function.update_of_ne (flow_ne_ex hlt_pq), Function.update_of_ne (flow_ne_ex hlt_pq)]
    by_cases hpq : p.val * N + q.val = idx
    · rw [hpq, Function.update_self]
      dsimp only [idx, slotArcIdx] at hpq
      dsimp only [slotArcFlowVal]
      cases hf : a.isFwd <;> simp only [hf, Bool.false_eq_true, ↓reduceIte] at hpq ⊢ <;>
        obtain ⟨rfl, rfl⟩ := List.fin_mul_add_inj.mp hpq <;> rfl
    · rw [Function.update_of_ne (fun h => hpq (Nat.add_left_cancel h)), hrep.hflow p q]
      dsimp only [f', pushArc]
      cases hf : a.isFwd <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
        rw [ha_src, ite_eq_right fun ⟨h1, h2⟩ => hpq (by
          rw [h1, h2]
          simp [idx, slotArcIdx, hf])]
  · by_cases hzv : z = v
    · subst hzv
      rw [Function.update_self, hex_v_eq]
    · rw [Function.update_of_ne (fun h => hzv (Fin.ext (Nat.add_left_cancel h)))]
      by_cases hzu : z = u
      · subst hzu
        rw [Function.update_self]
      · have h := pseudoflow_excess_pushArc f hne δ hδ z
        have hzv' : z ≠ (slotArc u c hc).dst := hzv
        dsimp only [a] at h
        simp only [ha_src, hzu, hzv', ↓reduceIte, sub_zero, add_zero] at h
        rw [Function.update_of_ne (fun h => hzu (Fin.ext (Nat.add_left_cancel h))),
          Function.update_of_ne (Ne.symm (flow_ne_ex hidx_sq)), h]
        exact hrep.hex z

private theorem pushCurUpdateCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f' : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) (hcur_u : cur u = c) (δ rcCap : ℕ)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f' π cur ord x.mem)
    (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c)
    (hrA2 : x.regs rAddr2 = δ) (hrRc : x.regs rRc = rcCap) :
    ∃ y, ExecWithin w pushCurUpdateCode x y 5 ∧
      CtxInv inst y ∧ RegFrame [rCur, rAddr, rEx] x y ∧
      y.regs rCur = pushNextCur cur u c δ rcCap u ∧
      RefineMemRep inst.n N M f' π (pushNextCur cur u c δ rcCap) ord y.mem := by
  by_cases hsat : δ = rcCap
  · obtain ⟨y, hy_ex, hy_c, hy_fr, hy_cur, hy_rep⟩ :=
      advanceCurCode_spec inst M hw hctx u hc hx hrep hrU hrCur
    refine ⟨y, (ExecWithin.branch_pos (cond := .eq rAddr2 rRc)
        (by simp [Cond.holds_eq, hrA2, hrRc, hsat]) hy_ex).mono (Nat.le_of_ble_eq_true rfl),
      hy_c, hy_fr.mono (subMem rfl), by simp [pushNextCur, hsat, hy_cur], ?_⟩
    simpa only [pushNextCur, hsat, ↓reduceIte] using hy_rep
  · refine ⟨x.set rEx (x.regs rEx),
      (ExecWithin.branch_neg (x := x) (cond := .eq rAddr2 rRc)
        (by simp [Cond.holds_eq, hrA2, hrRc, hsat])
        (ExecWithin.copy (d := rEx) (s := rEx))).mono (Nat.le_of_ble_eq_true rfl),
      by ctxPreserve, by regFrame,
      by simp [pushNextCur, hsat, hcur_u, hrCur],
      by simpa only [pushNextCur, ite_eq_right hsat, Data.set_mem] using hrep⟩

theorem pushStepCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    (u : Fin N) {c : ℕ} (hc : c < 2 * N) (hcur_u : cur u = c)
    (hact : 0 < f.excess u) (hne : (slotArc u c hc).src ≠ (slotArc u c hc).dst)
    {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrN : x.regs rN = N) (hrU : x.regs rU = u.val) (hrCur : x.regs rCur = c)
    (hrDel : x.regs rDelta = (f.excess u).toNat)
    (hrV : x.regs rV = (slotArc u c hc).dst.val)
    (hrIdx : x.regs rIdx = slotArcIdx u (slotArc u c hc))
    (hrRc : x.regs rRc = f.resCap (slotArc u c hc)) :
    ∃ y, ExecWithin w pushStepCode x y 41 ∧
      CtxInv inst y ∧ RegFrame pushStepDirty x y ∧
      y.regs rCur =
        pushNextCur cur u c (pushDelta f u (slotArc u c hc)) (f.resCap (slotArc u c hc)) u ∧
      y.regs rDelta = ((pushSlotFlow f u c hc).excess u).toNat ∧
      RefineMemRep inst.n N M (pushSlotFlow f u c hc) π
        (pushNextCur cur u c (pushDelta f u (slotArc u c hc)) (f.resCap (slotArc u c hc)))
        ord y.mem := by
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hctx.hN_le hctx.hN_le
  set a := slotArc u c hc
  set v := a.dst
  set rcCap := f.resCap a
  set exNat := (f.excess u).toNat
  set δ := pushDelta f u a
  set f' := pushSlotFlow f u c hc
  obtain ⟨_, huv, hex_u_eq, hidx_lt⟩ := slotArc_push_basic f u hc hne δ (Nat.min_le_right _ _)
  have hexNat_eq : exNat = (f.excess u).natAbs :=
    Int.ofNat.inj ((Int.toNat_of_nonneg hact.le).trans (Int.natAbs_of_nonneg hact.le).symm)
  have hδ_b : δ ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap :=
    (Nat.min_le_left exNat rcCap).trans (by
      rw [hexNat_eq]
      exact hctx.hex_bound f u)
  have hnew_del : exNat - δ = (f'.excess u).toNat := by
    have hEq : f'.excess u = ((exNat - δ : ℕ) : ℤ) := by
      dsimp only [f', pushSlotFlow]
      rw [hex_u_eq, Int.ofNat_sub (show δ ≤ exNat from Nat.min_le_left _ _),
        Int.toNat_of_nonneg hact.le]
    rw [hEq, Int.toNat_natCast]
  -- Phase 1: compute `δ := min (excess u) (resCap a)` and update `flow` and `excess u`.
  obtain ⟨x₀, hx₀_ex, hx₀_c, hx₀_mem, hx₀_fr, hx₀_a2⟩ := pushMinCode_spec inst hx hrDel hrRc
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_fr, hx₁_del, hx₁_mem⟩ :=
    pushFlowExUBody_spec inst M hw hctx u hc hact hne hx₀_c (hx₀_mem.symm ▸ hrep)
      ((hx₀_fr.apply rN (notMem rfl)).trans hrN) ((hx₀_fr.apply rU (notMem rfl)).trans hrU)
      ((hx₀_fr.apply rCur (notMem rfl)).trans hrCur)
      ((hx₀_fr.apply rDelta (notMem rfl)).trans hrDel)
      ((hx₀_fr.apply rIdx (notMem rfl)).trans hrIdx) hx₀_a2
  have hfr₀₁ : RegFrame [rAddr, rAddr2, rEx, rDelta] x x₁ :=
    (hx₀_fr.mono (subMem rfl)).trans (hx₁_fr.mono (subMem rfl))
  -- Phase 2: add `δ` to `excess v` via `exec_exCellSignedOp` and advance `cur u` on saturation.
  have hmv : x₁.mem (exAddr inst.n + v.val) = Signed.encode (f.excess v) := by
    rw [hx₁_mem, Function.update_of_ne (fun h => huv (Fin.ext (Nat.add_left_cancel h)).symm),
      Function.update_of_ne (Ne.symm (flow_ne_ex (hidx_lt.trans_le hsq)))]
    exact hx₀_mem ▸ hrep.hex v
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_fr, hx₂_mem⟩ := exec_exCellSignedOp inst (δ := δ) hx₁_c
    ((hfr₀₁.apply rV (notMem rfl)).trans hrV) ((hx₁_fr.apply rAddr2 (notMem rfl)).trans hx₀_a2)
    hmv (fits_exAddr_add hw (v.isLt.le.trans hctx.hN_le)) (fits_val_of_two_ex_double hw hδ_b)
    (Fin.ne_of_val_ne (Nat.ne_of_beq_eq_false rfl))
    (Fin.ne_of_val_ne (Nat.ne_of_beq_eq_false rfl))
    (fun s hl hr => exec_signedAdd_w hw (signed_fits_ex_bound hw (hctx.hex_bound f v))
      (signed_fits_ex_bound hw (by simpa only [Int.natAbs_natCast] using hδ_b)) s hl hr)
  have hx₂_rep : RefineMemRep inst.n N M f' π cur ord x₂.mem := by
    rw [hx₂_mem, hx₁_mem, hx₀_mem]
    exact refineMemRep_after_push inst M hctx u hc hne δ (Nat.min_le_right _ _) hrep
  obtain ⟨y, hy_ex, hy_c, hy_fr, hy_cur, hy_rep⟩ :=
    pushCurUpdateCode_spec inst M hw hctx u hc hcur_u δ rcCap hx₂_c hx₂_rep
      ((hx₂_fr.apply rU (notMem rfl)).trans ((hfr₀₁.apply rU (notMem rfl)).trans hrU))
      ((hx₂_fr.apply rCur (notMem rfl)).trans ((hfr₀₁.apply rCur (notMem rfl)).trans hrCur))
      ((hx₂_fr.apply rAddr2 (notMem rfl)).trans
        ((hx₁_fr.apply rAddr2 (notMem rfl)).trans hx₀_a2))
      ((hx₂_fr.apply rRc (notMem rfl)).trans ((hfr₀₁.apply rRc (notMem rfl)).trans hrRc))
  have hfr₂y : RegFrame (rCur :: rAddr :: rEx :: signedScratchRegs) x₁ y :=
    (hx₂_fr.mono (subMem rfl)).trans (hy_fr.mono (subMem rfl))
  exact ⟨y, ((hx₀_ex.seq hx₁_ex).seq (hx₂_ex.seq hy_ex)).mono (Nat.le_of_ble_eq_true rfl), hy_c,
    (hfr₀₁.mono (subMem rfl)).trans (hfr₂y.mono (subMem rfl)), hy_cur,
    ((hfr₂y.apply rDelta (notMem rfl)).trans hx₁_del).trans hnew_del, hy_rep⟩

theorem relabelStepCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f : Pseudoflow (scaledNetwork M)} {π : Fin N → ℤ} {cur : Fin N → ℕ} {ord : List (Fin N)}
    {ε : ℕ} (hε_le : ε ≤ maxScaledCost M)
    (hpi_abs : ∀ z, (π z).natAbs ≤ 6 * N * maxScaledCost M)
    (u : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrep : RefineMemRep inst.n N M f π cur ord x.mem)
    (hrU : x.regs rU = u.val) (hrEpsEnc : x.regs rEpsEnc = Signed.encode (ε : ℤ)) :
    ∃ y, ExecWithin w relabelStepCode x y 26 ∧
      CtxInv inst y ∧ RegFrame relabelStepDirty x y ∧
      y.regs rCur = 0 ∧ y.regs rRel = 1 ∧
      RefineMemRep inst.n N M f (relabelPi π u ε) (Function.update cur u 0) ord y.mem := by
  have hN1 := hctx.hN_le
  have hu1 : u.val < inst.n + 1 := u.isLt.trans_le hN1
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [relabelStepCode, hx.hbasePi, hrU, hrep.hpi u, hrEpsEnc, fits_piAddr_add hw hu1.le]
  refine WP.name fun x₁ hx₁ => ?_
  have hx₁_l : x₁.regs Signed.left = Signed.encode (π u) := hx₁ ▸ by wram_simp
  have hx₁_r : x₁.regs Signed.right = Signed.encode (ε : ℤ) := hx₁ ▸ by wram_simp
  have hx₁_a : x₁.regs rAddr = piAddr inst.n + u.val := hx₁ ▸ by wram_simp
  obtain ⟨y₁, hy₁_ex, hy₁_ctx, hy₁_mem, hy₁_res, hf₁⟩ := exec_signedSub_ctx_3set hw hx
    (Or.inr (Nat.le_of_ble_eq_true rfl)) (Or.inl (Nat.le_of_ble_eq_true rfl))
    (Or.inl (Nat.le_of_ble_eq_true rfl))
    (signed_fits_of_scaling_cost hw hctx ((hpi_abs u).trans (Nat.le_add_right _ _)))
    (signed_fits_of_scaling_cost hw hctx (z := (ε : ℤ))
      (by simpa only [Int.natAbs_natCast] using hε_le.trans (Nat.le_add_left _ _)))
    x₁ hx₁ hx₁_l hx₁_r
  have hfr_x₁ : RegFrame (rAddr :: signedScratchRegs) x x₁ := hx₁ ▸ by regFrame
  have hy₁_a : y₁.regs rAddr = piAddr inst.n + u.val := (hf₁.apply rAddr (notMem rfl)).trans hx₁_a
  refine WP.of_execWithin hy₁_ex ?_
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [hy₁_a, hy₁_res, hy₁_ctx.hcZero, hy₁_ctx.hbaseCur,
      (hf₁.apply rU (notMem rfl)).trans ((hfr_x₁.apply rU (notMem rfl)).trans hrU),
      hy₁_ctx.hcOne, fits_curAddr_add hw hu1.le]
  have hfr_y₁ : RegFrame relabelStepDirty x y₁ :=
    (hfr_x₁.mono (subMem rfl)).trans (hf₁.mono (subMem rfl))
  have hge_piu := capAddr_le_piAddr inst.n u.val
  have hge_curu := capAddr_le_curAddr inst.n u.val
  exact ⟨by ctxPreserve, by regFrame, by wram_simp, by wram_simp,
    hrep.of_agree_lt_pi hN1 (fun a ha => by
      simp only [Data.set_mem,
        Data.write_mem_of_ne
          (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (piAddr_le_curAddr inst.n u.val))),
        Data.write_mem_of_ne (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ u.val))),
        hy₁_mem])
    (fun z => by
      simp only [Data.set_mem, Data.write_mem_of_ne (pi_ne_cur (z.isLt.trans_le hN1))]
      by_cases hzu : z = u
      · subst hzu
        simp [relabelPi, Data.write_mem_self]
      · rw [Data.write_mem_of_ne (fun h => hzu (Fin.ext (Nat.add_left_cancel h))), hy₁_mem,
          relabelPi, Function.update_of_ne hzu]
        exact hrep.hpi z)
    (fun z => by
      by_cases hzu : z = u
      · subst hzu
        simp [Data.set_mem, Data.write_mem_self]
      · simp only [Data.set_mem,
          Data.write_mem_of_ne (fun h => hzu (Fin.ext (Nat.add_left_cancel h))),
          Data.write_mem_of_ne (Ne.symm (pi_ne_cur hu1)), hy₁_mem, Function.update_of_ne hzu]
        exact hrep.hcur z)
    (fun i hi z hget => by
      simp only [Data.set_mem, Data.write_mem_of_ne (Ne.symm (cur_ne_ord hu1)),
        Data.write_mem_of_ne (Ne.symm (pi_ne_ord hu1)), hy₁_mem]
      exact hrep.hord i hi z hget)⟩

end PushAndRelabel

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
