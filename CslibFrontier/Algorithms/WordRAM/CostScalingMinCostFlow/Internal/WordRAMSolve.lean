/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMLayout
public import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Scaling
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.Refine
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMPrep
import CslibFrontier.Algorithms.WordRAM.CostScalingMinCostFlow.Internal.WordRAMRefine
import CslibFrontier.Computability.WordRAM.SymbolicExec
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Foundations.Data.List.RowMajorFinRange
import Mathlib.Data.Nat.Size

/-!
# Word-RAM cost-scaling loop, output serialization, and full two-phase solver specification

Proves the execution specs for output serialization, the outer cost-scaling loop, and the
two-phase non-empty solver:
* `writeOutCode_spec`: serializes the optimal `(flow, π)` answer to `outBase` using the single
  generic `copyRangeCode_spec`.
* `initScaleCode_spec`: zeros the potential array and computes
  `initScale M = 2 ^ (maxScaledCost M).size`.
* `costScaleCode_spec`: proves `costScaleCode` executes `costScaleLoop` in
  `O(N³ * (maxScaledCost M).size)` instructions while preserving `WorkRep` and signed potentials.
* `scalingCtx_phase1` and `scalingCtx_phase2`: instantiate `ScalingCtx` for Phase I and Phase II.
* `solveNonZeroCode_spec`: assembles `balCheckCode`, Phase-I preparation/scaling/saturation check,
  and Phase-II compaction/scaling/output serialization, proving the `O(n³ log(n(C + 1) + 2))`
  instruction bound for `0 < inst.n`.

## Implementation notes

* `solveNonZeroOutput` captures the exact serialized word list produced by the two-phase solver
  for `0 < inst.n`; `Solver.lean` proves `inst.answerWords = solveNonZeroOutput inst` directly.
* `pi_abs_bound_step` factors the potential-magnitude step out of `costScaleLoopCode_spec`, and
  `maxScaledCost_phase1_le`/`maxScaledCost_phase2_le` are shared between the `ScalingCtx` proofs
  and the logarithmic iteration-count bounds.
-/

public section

namespace Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Lean.MaxFlow.CostNetwork
open Cslib.Algorithms.WordRAM.CostScalingMinCostFlow
open Cslib.WordRAM

/-! ### Output buffer serialization (`writeOutCode`) -/

section WriteOutput

private theorem outputList_eq_flowPi (n base : ℕ) (f : Fin n → Fin n → ℕ) (π : Fin n → ℤ)
    (mem : ℕ → ℕ) (hlen : mem base = 1 + n * n + n) (hflag : mem (base + 1) = 1)
    (hflow : ∀ u v : Fin n, mem (base + 2 + (u.val * n + v.val)) = f u v)
    (hpi : ∀ v : Fin n, mem (base + 2 + n * n + v.val) = Signed.encode (π v)) :
    outputList mem base =
      1 :: (((List.finRange n).flatMap fun u => (List.finRange n).map fun v => f u v) ++
        ((List.finRange n).map fun v => Signed.encode (π v))) := by
  set L := 1 :: (((List.finRange n).flatMap fun u => (List.finRange n).map fun v => f u v) ++
    ((List.finRange n).map fun v => Signed.encode (π v)))
  have hL_len : L.length = 1 + n * n + n := by
    simp only [L, List.length_cons, List.length_append, List.length_flatMap_finRange,
      List.length_map, List.length_finRange, Nat.add_comm _ 1, Nat.add_assoc]
  rw [outputList_eq_iff]
  refine ⟨hlen.trans hL_len.symm, fun ⟨iv, hi⟩ => ?_⟩
  change mem (base + 1 + iv) = L[iv]'hi
  rcases Nat.eq_zero_or_pos iv with rfl | hpos
  · rw [Nat.add_zero, hflag]
    rfl
  · have hil : iv < 1 + n * n + n := hL_len ▸ hi
    have hj : iv = (iv - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    have hbase2 : base + 1 + iv = base + 2 + (iv - 1) := by
      conv_lhs => rw [hj, Nat.add_comm (iv - 1) 1, ← Nat.add_assoc]
    by_cases hlt_fl : iv - 1 < n * n
    · have hn : 0 < n := Nat.pos_of_ne_zero fun hn0 => by simp [hn0] at hlt_fl
      let u : Fin n := ⟨(iv - 1) / n, Nat.div_lt_of_lt_mul hlt_fl⟩
      let v : Fin n := ⟨(iv - 1) % n, Nat.mod_lt _ hn⟩
      have hk_eq : u.val * n + v.val = iv - 1 :=
        Nat.mul_comm n ((iv - 1) / n) ▸ Nat.div_add_mod (iv - 1) n
      rw [hbase2, ← hk_eq, hflow u v, getElem_congr_idx hj]
      simp only [L, List.getElem_cons_succ]
      rw [List.getElem_append_left (by simp [hlt_fl])]
      simpa only [← hk_eq] using (List.getElem_flatMap_finRange f u v
        ((List.length_flatMap_finRange _).symm ▸ (hk_eq.symm ▸ hlt_fl))).symm
    · have hge_nn : n * n ≤ iv - 1 := not_lt.mp hlt_fl
      let v : Fin n := ⟨iv - 1 - n * n, Nat.sub_lt_left_of_lt_add hge_nn
        (Nat.sub_lt_left_of_lt_add hpos (by rwa [Nat.add_assoc 1] at hil))⟩
      rw [hbase2, ← Nat.add_sub_of_le hge_nn, ← Nat.add_assoc (base + 2), hpi v,
        getElem_congr_idx hj]
      simp only [L, List.getElem_cons_succ]
      rw [List.getElem_append_right ((List.length_flatMap_finRange _).symm ▸ hge_nn)]
      simp only [List.length_flatMap_finRange, List.getElem_map, List.getElem_finRange]
      rfl

variable (inst : CostFlowInstance) {w : ℕ}

private theorem copyRangeCode_spec {rSrc rLim : Fin 38} {srcBase dstBase len : ℕ}
    (hsrc_lt : srcBase + len ≤ dstBase) (hge_dst : capAddr inst.n ≤ dstBase)
    (hf_src : ∀ k < len, Fits w (srcBase + k)) (hf_dst : ∀ k < len, Fits w (dstBase + k))
    (hf_len : Fits w len) {x : Data 38} (hx : CtxInv inst x)
    (hrSrc : x.regs rSrc = srcBase) (hrPos : x.regs rPos = dstBase) (hrLim : x.regs rLim = len)
    (hsrc_fr : List.elem rSrc [rIdx, rAddr, rAddr2] = false)
    (hlim_fr : List.elem rLim [rIdx, rAddr, rAddr2] = false) :
    ∃ y, ExecWithin w (copyRangeCode rSrc rLim) x y (7 * len + 3) ∧
      CtxInv inst y ∧ RegFrame [rIdx, rAddr, rAddr2] x y ∧
      (∀ a < dstBase, y.mem a = x.mem a) ∧
      (∀ k < len, y.mem (dstBase + k) = x.mem (srcBase + k)) := by
  have hidx0 := exec_zero_reg w hx rIdx
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ RegFrame [rIdx, rAddr, rAddr2] x s ∧
    (∀ a < dstBase, s.mem a = x.mem a) ∧ (∀ i < k, s.mem (dstBase + i) = x.mem (srcBase + i))
  obtain ⟨y, hy_ex, hy_c, hy_fr, hy_low, hy_copied⟩ :=
    exec_loop_count_zero w (copyRangeBody rSrc) rIdx 5 P
      (fun _ _ h => (h.2.1.apply rLim (notMem hlim_fr)).trans hrLim)
      (fun k s hlt hk ⟨hsc, hsfr, hslow, hscop⟩ => by
        have hdst_k : capAddr inst.n ≤ dstBase + k := hge_dst.trans (Nat.le_add_right _ _)
        wram_exec (disch := first | assumption | exact Nat.le_refl _)
          [copyRangeBody, (hsfr.apply rSrc (notMem hsrc_fr)).trans hrSrc, hk,
            hslow _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt srcBase) hsrc_lt),
            (hsfr.apply rPos (notMem rfl)).trans hrPos, hsc.hcOne,
            hf_src k hlt, hf_dst k hlt, hf_len.of_le (Nat.succ_le_of_lt hlt)]
        refine ⟨⟨by ctxPreserve, by regFrame,
          fun a ha => by
            rw [Data.set_mem, Data.write_mem_of_ne
              (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (Nat.le_add_right _ _)))]
            simpa only [Data.set_mem] using hslow a ha,
          fun i hi => by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
            · rw [Data.set_mem, Data.write_mem_of_ne
                (Nat.ne_of_lt (Nat.add_lt_add_left hi' dstBase))]
              simpa only [Data.set_mem] using hscop i hi'
            · rw [Data.set_mem, Data.write_mem_self]⟩, by wram_simp⟩)
      (x := x.set rIdx 0) (by simp)
      ⟨by ctxPreserve, by regFrame, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨y, (hidx0.seq hy_ex).mono
      (by rw [Nat.mul_comm len (5 + 2), Nat.add_comm 1, Nat.add_assoc]),
    hy_c, hy_fr, hy_low, hy_copied⟩

private theorem writeOutHdr_spec (hw : Fits w inst.wordBound) {x : Data 38} (hx : CtxInv inst x) :
    ∃ x₁, ExecWithin w writeOutHdr x x₁ 7 ∧ CtxInv inst x₁ ∧
      x₁.regs rRc = inst.n * inst.n ∧ x₁.regs rPos = outAddr inst.n + 2 ∧
      x₁.mem (outAddr inst.n) = 1 + inst.n * inst.n + inst.n ∧
      x₁.mem (outAddr inst.n + 1) = 1 ∧ (∀ a < outAddr inst.n, x₁.mem a = x.mem a) := by
  have hf_tot : Fits w (inst.n * inst.n + inst.n + 1) :=
    (fits_outAddr_add hw (Nat.add_le_add_left (Nat.le_of_ble_eq_true rfl : 1 ≤ 4) _)).of_le
      (Nat.le_add_left _ _)
  have hge0 : capAddr inst.n ≤ outAddr inst.n := capAddr_le_outAddr inst.n
  have hge1 := capAddr_le_outAddr inst.n 1
  wram_exec (disch := first | assumption | exact Nat.le_refl _)
    [writeOutHdr, hx.hrNOrig, hx.hcOne, hx.houtBase, hx.hcTwo,
      fits_addr_of_le_sq hw (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)),
      hf_tot.of_le (Nat.le_succ _), hf_tot,
      fits_outAddr_add hw ((Nat.le_of_ble_eq_true rfl : 1 ≤ 4).trans (Nat.le_add_left 4 _)),
      fits_outAddr_add hw ((Nat.le_of_ble_eq_true rfl : 2 ≤ 4).trans (Nat.le_add_left 4 _))]
  exact ⟨by ctxPreserve, by wram_simp, by wram_simp,
    by rw [Data.set_mem, Data.write_mem_of_ne (Nat.ne_of_lt (Nat.lt_succ_self _)),
      Data.set_mem, Data.write_mem_self, Nat.add_comm _ 1, Nat.add_assoc],
    by simp [Data.set_mem, Data.write_mem_self],
    fun a ha => by simp [Data.set_mem, Data.write_mem_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_lt ha)),
      Data.write_mem_of_ne (Nat.ne_of_lt ha)]⟩

private theorem writeOutCode_spec (hw : Fits w inst.wordBound)
    {f : Fin inst.n → Fin inst.n → ℕ} {π : Fin inst.n → ℤ}
    {x : Data 38} (hx : CtxInv inst x)
    (hflow : ∀ u v : Fin inst.n, x.mem (flowAddr inst.n + (u.val * inst.n + v.val)) = f u v)
    (hpi : ∀ v : Fin inst.n, x.mem (piAddr inst.n + v.val) = Signed.encode (π v)) :
    ∃ y, ExecWithin w writeOutCode x y (9 * inst.n * inst.n + 10 * inst.n + 15) ∧
      CtxInv inst y ∧
      outputList y.mem (y.regs outBase) =
        1 :: (((List.finRange inst.n).flatMap fun u => (List.finRange inst.n).map fun v => f u v) ++
          ((List.finRange inst.n).map fun v => Signed.encode (π v))) := by
  have hsq : inst.n * inst.n ≤ (inst.n + 1) * (inst.n + 1) :=
    Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have hfl_out : flowAddr inst.n + inst.n * inst.n ≤ outAddr inst.n :=
    (Nat.add_le_add_left hsq (flowAddr inst.n)).trans (exAddr_le_outAddr inst.n)
  have hpi_out : piAddr inst.n + inst.n ≤ outAddr inst.n :=
    (Nat.add_le_add_left (Nat.le_succ _) (piAddr inst.n)).trans (curAddr_le_outAddr inst.n)
  have hfit_out (a : ℕ) (ha : a ≤ inst.n * inst.n + inst.n + 2) :
      Fits w (outAddr inst.n + 2 + a) :=
    Nat.add_assoc (outAddr inst.n) 2 a ▸ fits_outAddr_add hw (by omega)
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_rc, hx₁_pos, hx₁_m0, hx₁_m1, hx₁_low⟩ :=
    writeOutHdr_spec inst hw hx
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_fr, hx₂_low, hx₂_fl⟩ :=
    copyRangeCode_spec inst (rSrc := baseFlow) (rLim := rRc)
      (srcBase := flowAddr inst.n) (dstBase := outAddr inst.n + 2) (len := inst.n * inst.n)
      (hfl_out.trans (Nat.le_add_right _ 2)) (capAddr_le_outAddr inst.n 2)
      (fun k hk => fits_flowAddr_add hw (hk.le.trans hsq))
      (fun k hk => hfit_out k (hk.le.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2))))
      (fits_addr_of_le_sq hw hsq) hx₁_c hx₁_c.hbaseFlow hx₁_pos hx₁_rc rfl rfl
  have hadd_pos : ExecWithin (B := .standard) w (ram[ rPos ← rPos + rRc ]) x₂
      (x₂.set rPos (outAddr inst.n + 2 + inst.n * inst.n)) 1 := by
    have hpos := (hx₂_fr.apply rPos (notMem rfl)).trans hx₁_pos
    have hrc := (hx₂_fr.apply rRc (notMem rfl)).trans hx₁_rc
    simpa only [BinOp.eval, hpos, hrc] using ExecWithin.bin (w := w) (x := x₂) (f := .add)
      (d := rPos) (i := rPos) (j := rRc) (by
        simpa only [BinOp.eval, hpos, hrc] using
          hfit_out (inst.n * inst.n) ((Nat.le_add_right _ _).trans (Nat.le_add_right _ 2)))
  obtain ⟨y, hy_ex, hy_c, _, hy_low, hy_pi⟩ :=
    copyRangeCode_spec inst (rSrc := basePi) (rLim := rNOrig)
      (srcBase := piAddr inst.n) (dstBase := outAddr inst.n + 2 + inst.n * inst.n) (len := inst.n)
      (hpi_out.trans ((Nat.le_add_right _ 2).trans (Nat.le_add_right _ _)))
      ((capAddr_le_outAddr inst.n 2).trans (Nat.le_add_right _ _))
      (fun k hk => fits_piAddr_add hw (hk.le.trans (Nat.le_succ _)))
      (fun k hk => Nat.add_assoc (outAddr inst.n + 2) (inst.n * inst.n) k ▸
        hfit_out _ ((Nat.add_le_add_left hk.le _).trans (Nat.le_add_right _ 2)))
      (fits_of_le_succ_n hw (Nat.le_succ _))
      (x := x₂.set rPos (outAddr inst.n + 2 + inst.n * inst.n)) (by ctxPreserve)
      (by wram_simp [hx₂_c.hbasePi]) (by simp) (by wram_simp [hx₂_c.hrNOrig]) rfl rfl
  refine ⟨y, (hx₁_ex.seq (hx₂_ex.seq (hadd_pos.seq hy_ex))).mono (by
      rw [Nat.mul_assoc 9]
      omega), hy_c, ?_⟩
  rw [hy_c.houtBase]
  refine outputList_eq_flowPi inst.n (outAddr inst.n) f π y.mem
    (by rw [hy_low _ (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos 1))
          (Nat.le_add_right _ _)), Data.set_mem,
        hx₂_low _ (Nat.lt_add_of_pos_right (Nat.succ_pos 1)), hx₁_m0])
    (by rw [hy_low _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_add_right _ _)),
        Data.set_mem, hx₂_low _ (Nat.lt_succ_self _), hx₁_m1])
    (fun u v => by
      have hlt := List.mul_add_lt_sq u.isLt v.isLt
      rw [hy_low _ (Nat.add_lt_add_left hlt (outAddr inst.n + 2)), Data.set_mem, hx₂_fl _ hlt,
        hx₁_low _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt (flowAddr inst.n)) hfl_out),
        hflow u v])
    (fun v => by
      have hlt_pi := Nat.lt_of_lt_of_le (Nat.add_lt_add_left v.isLt (piAddr inst.n)) hpi_out
      rw [hy_pi v.val v.isLt, Data.set_mem,
        hx₂_low _ (Nat.lt_of_lt_of_le hlt_pi (Nat.le_add_right _ 2)), hx₁_low _ hlt_pi, hpi v])

end WriteOutput

/-! ### Initial scale computation and outer `costScaleCode` loop -/

section CostScaleCode

variable (inst : CostFlowInstance) {N : ℕ} (M : CostNetwork (Fin N) ℤ) {w : ℕ}

private theorem pow_loop_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M) :
    ∀ (d j : ℕ), j + d = (maxScaledCost M).size → ∀ (x : Data 38),
      CtxInv inst x → x.regs rEps = 2 ^ j → x.regs rDelta = maxScaledCost M + 1 →
      ∃ y, ExecWithin w (Code.loop (.lt rEps rDelta) (ram[ rEps ← rEps + rEps ])) x y
          (3 * d + 2) ∧
        CtxInv inst y ∧ y.mem = x.mem ∧ RegFrame [rEps] x y ∧
        y.regs rEps = 2 ^ (maxScaledCost M).size
  | 0, j, hd, x, hx, hrE, hrD => by
    have hj : j = (maxScaledCost M).size := (Nat.add_zero j).symm.trans hd
    exact ⟨x, (ExecWithin.loop_exit (by
      simpa only [Cond.holds_lt, hrE, hrD] using
        not_lt.mpr (Nat.succ_le_of_lt (hj ▸ Nat.lt_size_self (maxScaledCost M))))).mono
      (Nat.le_of_ble_eq_true rfl), hx, rfl, RegFrame.refl x, by rw [hrE, hj]⟩
  | d + 1, j, hd, x, hx, hrE, hrD => by
    have h2j_le : 2 ^ j ≤ maxScaledCost M := Nat.le_of_not_lt
      (mt Nat.size_le.mpr (not_le_of_gt (hd ▸ Nat.lt_add_of_pos_right (Nat.succ_pos d))))
    have hstep : ExecWithin (B := .standard) w (ram[ rEps ← rEps + rEps ]) x
        (x.set rEps (2 ^ (j + 1))) 1 := by
      have hpow : 2 ^ j + 2 ^ j = 2 ^ (j + 1) := by rw [pow_succ, Nat.mul_two]
      simpa only [BinOp.eval, hrE, hpow] using ExecWithin.bin (w := w) (x := x) (f := .add)
        (d := rEps) (i := rEps) (j := rEps) (by
          simpa only [BinOp.eval, hrE] using fits_of_le_two_maxScaledCost hw hctx
            ((Nat.two_mul (2 ^ j) ▸ Nat.mul_le_mul_left 2 h2j_le).trans (Nat.le_succ _)))
    obtain ⟨y, hy_ex, hy_c, hy_mem, hy_fr, hy_e⟩ :=
      pow_loop_spec hw hctx d (j + 1) (by rwa [Nat.add_assoc, Nat.add_comm 1 d])
        (x.set rEps (2 ^ (j + 1))) (by ctxPreserve) (by simp) (by wram_simp [hrD])
    exact ⟨y, (ExecWithin.loop_iter (by
        simpa only [Cond.holds_lt, hrE, hrD] using Nat.lt_succ_of_le h2j_le) hstep hy_ex).mono
      (by
        rw [Nat.mul_succ]
        omega), hy_c, hy_mem,
      fun r hr => (hy_fr r hr).trans (Data.set_regs_of_ne (by simpa using hr) _), hy_e⟩

private theorem zeroPiLoop_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f₀ : Pseudoflow M} {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N) (hrIdx : x.regs rIdx = 0)
    (hrep : WorkRep inst.n N M f₀ x.mem) :
    ∃ x₁, ExecWithin w (Code.loop (.lt rIdx rN) zeroPiBody) x x₁ (5 * N + 2) ∧
      CtxInv inst x₁ ∧ x₁.regs rN = N ∧ x₁.regs rTwoN = 2 * N ∧
      WorkRep inst.n N M f₀ x₁.mem ∧ ∀ i < N, x₁.mem (piAddr inst.n + i) = 0 := by
  have hN1 := hctx.hN_le
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.regs rN = N ∧ s.regs rTwoN = 2 * N ∧
    WorkRep inst.n N M f₀ s.mem ∧ ∀ i < k, s.mem (piAddr inst.n + i) = 0
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_rep, hx₁_pi⟩ :=
    exec_loop_count_zero w zeroPiBody rIdx 3 P (fun _ _ h => h.2.1)
      (fun k s hlt hk ⟨hsc, hsn, hs2n, hsrep, hspi⟩ => by
        have hge_pi := capAddr_le_piAddr inst.n k
        wram_exec (disch := first | assumption | exact Nat.le_refl _)
          [zeroPiBody, hsc.hbasePi, hk, hsc.hcZero, hsc.hcOne,
            fits_piAddr_add hw (hlt.le.trans hN1),
            fits_of_le_succ_n hw ((Nat.succ_le_of_lt hlt).trans hN1)]
        refine ⟨⟨by ctxPreserve, by wram_simp [hsn], by wram_simp [hs2n],
          hsrep.of_agree_lt_ex hN1 fun _ ha => by
            simp only [Data.set_mem, Data.write_mem_of_ne
              (Nat.ne_of_lt (Nat.lt_of_lt_of_le ha (exAddr_le_piAddr inst.n k)))],
          fun i hi => by
            rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi' | rfl
            · simpa only [Data.set_mem,
                Data.write_mem_of_ne (Nat.ne_of_lt (Nat.add_lt_add_left hi' _))] using hspi i hi'
            · rw [Data.set_mem, Data.write_mem_self]⟩, by wram_simp⟩)
      hrIdx ⟨hx, hrN, hr2N, hrep, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  exact ⟨x₁, hx₁_ex.mono (Nat.mul_comm N 5 ▸ Nat.le_refl _),
    hx₁_c, hx₁_n, hx₁_2n, hx₁_rep, hx₁_pi⟩

private theorem maxScCostBody_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    (u v : Fin N) {x : Data 38} (hx : CtxInv inst x)
    (hrIdx : x.regs rIdx = u.val * N + v.val)
    (hcost : ∀ a b : Fin N,
      x.mem (scCostAddr inst.n + (a.val * N + b.val)) =
        Signed.encode ((scaledNetwork M).cost a b)) :
    ∃ y, ExecWithin w maxScCostBody x y 8 ∧ CtxInv inst y ∧ y.mem = x.mem ∧
      RegFrame [rAddr, rAddr2, rEx, rDelta, rIdx] x y ∧
      y.regs rDelta = max (x.regs rDelta) ((scaledNetwork M).cost u v).natAbs ∧
      y.regs rIdx = u.val * N + v.val + 1 := by
  have hsq : N * N ≤ (inst.n + 1) * (inst.n + 1) := Nat.mul_le_mul hctx.hN_le hctx.hN_le
  have hlt : u.val * N + v.val < N * N := List.mul_add_lt_sq u.isLt v.isLt
  have hload : ∃ x₁, ExecWithin w maxScCostLoad x x₁ 3 ∧ CtxInv inst x₁ ∧ x₁.mem = x.mem ∧
      RegFrame [rAddr, rAddr2, rEx] x x₁ ∧ x₁.regs rEx = ((scaledNetwork M).cost u v).natAbs := by
    wram_exec (disch := first | assumption | exact Nat.le_refl _)
      [maxScCostLoad, hx.hbaseScCost, hrIdx, hcost u v, hx.hcTwo, Signed.encode_div_two,
        fits_scCostAddr_add hw (hlt.le.trans hsq), fits_of_le_two_maxScaledCost hw hctx
          ((scaledCost_natAbs_le_maxScaledCost M u v).trans
            ((Nat.le_mul_of_pos_left _ (Nat.succ_pos 1)).trans (Nat.le_succ _)))]
    exact ⟨by ctxPreserve, rfl, by regFrame, by wram_simp⟩
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_fr, hx₁_exr⟩ := hload
  have hx₁_del : x₁.regs rDelta = x.regs rDelta := hx₁_fr.apply rDelta (notMem rfl)
  have hcmp : ∃ x₂, ExecWithin w maxScCostCmp x₁ x₂ 3 ∧ CtxInv inst x₂ ∧ x₂.mem = x.mem ∧
      RegFrame [rDelta, rEx] x₁ x₂ ∧
      x₂.regs rDelta = max (x.regs rDelta) ((scaledNetwork M).cost u v).natAbs := by
    by_cases hlt_d : x.regs rDelta < ((scaledNetwork M).cost u v).natAbs
    · exact ⟨x₁.set rDelta (x₁.regs rEx),
        (ExecWithin.branch_pos (x := x₁) (cond := .lt rDelta rEx)
          (by simpa only [Cond.holds_lt, hx₁_del, hx₁_exr] using hlt_d)
          (ExecWithin.copy (d := rDelta) (s := rEx))).mono (Nat.le_of_ble_eq_true rfl),
        by ctxPreserve, hx₁_mem, by regFrame, by simp [hx₁_exr, Nat.max_eq_right hlt_d.le]⟩
    · exact ⟨x₁.set rEx (x₁.regs rEx),
        (ExecWithin.branch_neg (x := x₁) (cond := .lt rDelta rEx)
          (by simpa only [Cond.holds_lt, hx₁_del, hx₁_exr] using hlt_d)
          (ExecWithin.copy (d := rEx) (s := rEx))).mono (Nat.le_of_ble_eq_true rfl),
        by ctxPreserve, hx₁_mem, by regFrame,
        by wram_simp [hx₁_del, Nat.max_eq_left (not_lt.mp hlt_d)]⟩
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_mem, hx₂_fr, hx₂_del⟩ := hcmp
  have hfr₀₂ : RegFrame [rAddr, rAddr2, rEx, rDelta] x x₂ :=
    (hx₁_fr.mono (subMem rfl)).trans (hx₂_fr.mono (subMem rfl))
  exact ⟨x₂.set rIdx (u.val * N + v.val + 1),
    (hx₁_ex.seq (hx₂_ex.seq (exec_inc_reg hx₂_c rIdx ((hfr₀₂.apply rIdx (notMem rfl)).trans hrIdx)
      (fits_addr_of_le_sq hw ((Nat.succ_le_of_lt hlt).trans hsq))))).mono
      (Nat.le_of_ble_eq_true rfl),
    by ctxPreserve, hx₂_mem, (hfr₀₂.mono (subMem rfl)).set (List.mem_of_elem_eq_true rfl) _,
    by wram_simp [hx₂_del], by simp⟩

private theorem maxScCostLoop_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {x : Data 38} (hx : CtxInv inst x)
    (hrRc : x.regs rRc = N * N) (hrDel : x.regs rDelta = 0) (hrIdx : x.regs rIdx = 0)
    (hcost : ∀ a b : Fin N,
      x.mem (scCostAddr inst.n + (a.val * N + b.val)) =
        Signed.encode ((scaledNetwork M).cost a b)) :
    ∃ y, ExecWithin w (Code.loop (.lt rIdx rRc) maxScCostBody) x y (10 * N * N + 2) ∧
      CtxInv inst y ∧ y.mem = x.mem ∧ RegFrame [rAddr, rAddr2, rEx, rDelta, rIdx] x y ∧
      y.regs rDelta = maxScaledCost M := by
  let P (k : ℕ) (s : Data 38) : Prop :=
    CtxInv inst s ∧ s.mem = x.mem ∧ RegFrame [rAddr, rAddr2, rEx, rDelta, rIdx] x s ∧
    s.regs rDelta =
      (Finset.univ.filter fun p : Fin N × Fin N => p.fst.val * N + p.snd.val < k).sup
        fun p => ((scaledNetwork M).cost p.fst p.snd).natAbs
  obtain ⟨y, hy_ex, hy_c, hy_mem, hy_fr, hy_del⟩ :=
    exec_loop_count_zero w maxScCostBody rIdx 8 P
      (fun _ _ h => (h.2.2.1.apply rRc (notMem rfl)).trans hrRc)
      (fun k s hlt hk ⟨hsc, hsmem, hsfr, hsdel⟩ => by
        let u : Fin N := ⟨k / N, Nat.div_lt_of_lt_mul hlt⟩
        let v : Fin N := ⟨k % N, Nat.mod_lt _ hctx.hN_pos⟩
        have hk_eq : u.val * N + v.val = k := Nat.mul_comm N (k / N) ▸ Nat.div_add_mod k N
        have hfilt :
            (Finset.univ.filter fun p : Fin N × Fin N => p.fst.val * N + p.snd.val < k + 1) =
            insert (u, v)
              (Finset.univ.filter fun p : Fin N × Fin N => p.fst.val * N + p.snd.val < k) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Prod.mk.injEq]
          exact ⟨fun h => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h)).elim Or.inr
              fun heq => Or.inl (List.fin_mul_add_inj.mp (heq.trans hk_eq.symm)),
            fun h => h.elim (fun ⟨h1, h2⟩ => by
                rw [h1, h2, hk_eq]
                exact Nat.lt_succ_self k)
              Nat.lt_succ_of_lt⟩
        obtain ⟨s', hs'_ex, hs'_c, hs'_mem, hs'_fr, hs'_del, hs'_idx⟩ :=
          maxScCostBody_spec inst M hw hctx u v hsc (hk.trans hk_eq.symm)
            (fun a b => hsmem.symm ▸ hcost a b)
        refine ⟨s', hs'_ex, ⟨hs'_c, hs'_mem.trans hsmem, hsfr.trans hs'_fr, ?_⟩,
          hs'_idx.trans (congrArg (· + 1) hk_eq)⟩
        rw [hfilt, Finset.sup_insert, ← hsdel, max_comm]
        exact hs'_del)
      hrIdx ⟨hx, rfl, RegFrame.refl x, by simp [hrDel]⟩
  have hfilt_all :
      (Finset.univ.filter fun p : Fin N × Fin N => p.fst.val * N + p.snd.val < N * N) =
        Finset.univ := Finset.filter_true_of_mem fun p _ => List.mul_add_lt_sq p.1.isLt p.2.isLt
  exact ⟨y, hy_ex.mono (by rw [Nat.mul_comm (N * N) (8 + 2), ← Nat.mul_assoc]),
    hy_c, hy_mem, hy_fr,
    hy_del.trans (congrArg (fun s => s.sup fun p => ((scaledNetwork M).cost p.fst p.snd).natAbs)
      hfilt_all)⟩

private theorem initScaleCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    {f₀ : Pseudoflow M} {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrep : WorkRep inst.n N M f₀ x.mem) :
    ∃ y, ExecWithin w initScaleCode x y
        (10 * N * N + 5 * N + 3 * (maxScaledCost M).size + 14) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      y.regs rEps = 2 ^ (maxScaledCost M).size ∧
      WorkRep inst.n N M f₀ y.mem ∧
      (∀ v : Fin N, y.mem (piAddr inst.n + v.val) = Signed.encode 0) := by
  -- Phase 1: zero `pi[0 .. N - 1]`.
  have hidx0 := exec_zero_reg w hx rIdx
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_rep, hx₁_pi⟩ :=
    zeroPiLoop_spec inst M hw hctx (x := x.set rIdx 0) (by ctxPreserve)
      (by wram_simp [hrN]) (by wram_simp [hr2N]) (by simp)
      (by simpa only [Data.set_mem] using hrep)
  -- Phase 2: scan `scCost` to find `maxScaledCost M`.
  have hmid : ∃ x₂, ExecWithin w initScaleMid x₁ x₂ 3 ∧ CtxInv inst x₂ ∧ x₂.mem = x₁.mem ∧
      x₂.regs rN = N ∧ x₂.regs rTwoN = 2 * N ∧ x₂.regs rRc = N * N ∧ x₂.regs rDelta = 0 ∧
      x₂.regs rIdx = 0 := by
    wram_exec (disch := first | assumption | exact Nat.le_refl _)
      [initScaleMid, hx₁_n, hx₁_c.hcZero,
        fits_addr_of_le_sq hw (Nat.mul_le_mul hctx.hN_le hctx.hN_le)]
    exact ⟨by ctxPreserve, rfl, by wram_simp [hx₁_n], by wram_simp [hx₁_2n],
      by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_mem, hx₂_n, hx₂_2n, hx₂_rc, hx₂_del, hx₂_idx⟩ := hmid
  obtain ⟨x₃, hx₃_ex, hx₃_c, hx₃_mem, hx₃_fr, hx₃_del⟩ :=
    maxScCostLoop_spec inst M hw hctx hx₂_c hx₂_rc hx₂_del hx₂_idx
      (fun a b => hx₂_mem.symm ▸ hx₁_rep.hcost a b)
  have htail : ∃ x₄, ExecWithin w initScaleTail x₃ x₄ 2 ∧ CtxInv inst x₄ ∧ x₄.mem = x₁.mem ∧
      x₄.regs rN = N ∧ x₄.regs rTwoN = 2 * N ∧ x₄.regs rDelta = maxScaledCost M + 1 ∧
      x₄.regs rEps = 1 := by
    wram_exec (disch := first | assumption | exact Nat.le_refl _)
      [initScaleTail, hx₃_del, hx₃_c.hcOne, fits_of_le_two_maxScaledCost hw hctx
        (Nat.add_le_add_right (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1)) 1)]
    exact ⟨by ctxPreserve, hx₃_mem.trans hx₂_mem,
      by wram_simp [(hx₃_fr.apply rN (notMem rfl)).trans hx₂_n],
      by wram_simp [(hx₃_fr.apply rTwoN (notMem rfl)).trans hx₂_2n], by wram_simp, by wram_simp⟩
  obtain ⟨x₄, hx₄_ex, hx₄_c, hx₄_mem, hx₄_n, hx₄_2n, hx₄_del, hx₄_eps⟩ := htail
  obtain ⟨y, hy_ex, hy_c, hy_mem, hy_fr, hy_e⟩ :=
    pow_loop_spec inst M hw hctx (maxScaledCost M).size 0 (Nat.zero_add _) x₄ hx₄_c
      (by simpa using hx₄_eps) hx₄_del
  exact ⟨y, (hidx0.seq (hx₁_ex.seq (hx₂_ex.seq (hx₃_ex.seq (hx₄_ex.seq hy_ex))))).mono (by omega),
    hy_c, (hy_fr.apply rN (notMem rfl)).trans hx₄_n,
    (hy_fr.apply rTwoN (notMem rfl)).trans hx₄_2n, hy_e,
    (hy_mem.trans hx₄_mem).symm ▸ hx₁_rep, fun v => (hy_mem.trans hx₄_mem) ▸ hx₁_pi v.val v.isLt⟩

private theorem pi_abs_bound_step {N k B : ℕ} {p0 p1 : ℤ}
    (hprev : p0.natAbs + 3 * (N - 1) * (2 ^ (k + 1) - 1) ≤ B)
    (hlo : 0 ≤ p0 - p1) (hhi : p0 - p1 ≤ (3 * (N - 1) : ℕ) * ((2 ^ k : ℕ) : ℤ)) :
    p1.natAbs + 3 * (N - 1) * (2 ^ k - 1) ≤ B := by
  have hpow_sub : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by
    rw [pow_succ, Nat.mul_two, Nat.add_sub_assoc Nat.one_le_two_pow]
  have hdiff_abs : (p0 - p1).natAbs ≤ 3 * (N - 1) * 2 ^ k := by
    rw [← Int.natAbs_of_nonneg hlo, ← Nat.cast_mul] at hhi
    exact Int.ofNat_le.mp hhi
  have htri : p1.natAbs ≤ p0.natAbs + (p0 - p1).natAbs := by
    simpa only [sub_sub_cancel] using Int.natAbs_sub_le p0 (p0 - p1)
  rw [hpow_sub, Nat.mul_add, ← Nat.add_assoc] at hprev
  exact (Nat.add_le_add_right htri _).trans
    ((Nat.add_le_add_right (Nat.add_le_add_left hdiff_abs _) _).trans hprev)

private theorem costScaleLoopCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M) :
    ∀ (k : ℕ), k ≤ (maxScaledCost M).size →
      ∀ (f₀ : (scaledNetwork M).Flow) (π₀ : Fin N → ℤ),
      IsEpsOptimal (scaledNetwork M) f₀ π₀ ((2 ^ k : ℕ) : ℤ) →
      (∀ z, (π₀ z).natAbs + 3 * (N - 1) * (2 ^ k - 1) ≤ 6 * N * maxScaledCost M) →
      ∀ (x : Data 38),
      CtxInv inst x → x.regs rN = N → x.regs rTwoN = 2 * N → x.regs rEps = 2 ^ k →
      WorkRep inst.n N M ⟨f₀.toFun, f₀.le_cap⟩ x.mem →
      (∀ v : Fin N, x.mem (piAddr inst.n + v.val) = Signed.encode (π₀ v)) →
      ∃ y, ExecWithin w (Code.loop (.lt cOne rEps) costScaleBody) x y
          (k * (1800 * N * N * N + 26) + 2) ∧
        CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
        WorkRep inst.n N M
          ⟨(costScaleLoop (scaledNetwork M) k (2 ^ k) (ofFlow f₀) π₀).fst.toFun,
           (costScaleLoop (scaledNetwork M) k (2 ^ k) (ofFlow f₀) π₀).fst.le_cap⟩ y.mem ∧
        (∀ v : Fin N, y.mem (piAddr inst.n + v.val) =
          Signed.encode ((costScaleLoop (scaledNetwork M) k (2 ^ k) (ofFlow f₀) π₀).snd v))
  | 0, _, f₀, π₀, _, _, x, hx, hrN, hr2N, hrEps, hrep, hpi =>
    ⟨x, (ExecWithin.loop_exit (by simp [Cond.holds_lt, hx.hcOne, hrEps])).mono
      (Nat.le_of_ble_eq_true rfl), hx, hrN, hr2N, hrep, hpi⟩
  | k + 1, hk, f₀, π₀, hopt, hpi_inv, x, hx, hrN, hr2N, hrEps, hrep, hpi => by
    have hgt1 : 1 < 2 ^ (k + 1) := by
      rw [pow_succ, Nat.mul_two]
      exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.two_pow_pos k))
        (Nat.add_le_add_right Nat.one_le_two_pow _)
    have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by
      rw [pow_succ, Nat.mul_div_cancel _ (Nat.succ_pos 1)]
    have h2k_le : 2 ^ k ≤ maxScaledCost M := Nat.le_of_not_lt
      (mt Nat.size_le.mpr (not_le_of_gt (Nat.lt_of_succ_le hk)))
    have hpre : ∃ x₁, ExecWithin w (ram[ rEps ← rEps / cTwo; rEpsEnc ← rEps + rEps ]) x x₁ 2 ∧
        CtxInv inst x₁ ∧ x₁.mem = x.mem ∧ x₁.regs rN = N ∧ x₁.regs rTwoN = 2 * N ∧
        x₁.regs rEps = 2 ^ k ∧ x₁.regs rEpsEnc = Signed.encode ((2 ^ k : ℕ) : ℤ) := by
      wram_exec (disch := first | assumption | exact Nat.le_refl _)
        [hrEps, hx.hcTwo, hdiv, fits_of_le_two_maxScaledCost hw hctx
          (h2k_le.trans ((Nat.le_mul_of_pos_left _ (Nat.succ_pos 1)).trans (Nat.le_succ _))),
          fits_of_le_two_maxScaledCost hw hctx
            ((Nat.two_mul (2 ^ k) ▸ Nat.mul_le_mul_left 2 h2k_le).trans (Nat.le_succ _))]
      exact ⟨by ctxPreserve, rfl, by wram_simp [hrN], by wram_simp [hr2N],
        by wram_simp, by wram_simp [Signed.encode_natCast_eq_add_self]⟩
    obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_mem, hx₁_n, hx₁_2n, hx₁_e, hx₁_ee⟩ := hpre
    have hopt2 : IsEpsOptimal (scaledNetwork M) f₀ π₀ (2 * ((2 ^ k : ℕ) : ℤ)) := fun a ha => by
      simpa only [pow_succ', Nat.cast_mul, Nat.cast_ofNat] using hopt a ha
    have hpi0_b : ∀ z, (π₀ z).natAbs + 3 * (N - 1) * 2 ^ k ≤ 6 * N * maxScaledCost M := fun z => by
      have h := hpi_inv z
      rw [pow_succ, Nat.mul_two, Nat.add_sub_assoc Nat.one_le_two_pow, Nat.mul_add,
        ← Nat.add_assoc] at h
      exact (Nat.le_add_right _ _).trans h
    obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_e, _, hx₂_rep, hx₂_pi⟩ :=
      refineCode_spec inst M hw hctx (Nat.two_pow_pos k) h2k_le hopt2 hpi0_b hx₁_c hx₁_n hx₁_2n
        hx₁_ee (hx₁_mem.symm ▸ hrep) (fun v => hx₁_mem.symm ▸ hpi v)
    obtain ⟨hex1, hopt1, _, _, _, hpi1⟩ := refinePhase_core_bounds (Nat.two_pow_pos k) hopt2
    let st := refineLoop (scaledNetwork M) (2 ^ k) (3 * N * N * N + N + 1)
      (initRefineState (scaledNetwork M) (ofFlow f₀) π₀)
    let f₁ : (scaledNetwork M).Flow := pseudoflowToFlow st.flow hex1
    obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_rep, hy_pi⟩ :=
      costScaleLoopCode_spec hw hctx k (Nat.le_of_succ_le hk) f₁ st.pi (fun a ha => hopt1 a ha)
        (fun z => pi_abs_bound_step (hpi_inv z) (hpi1 z).1 (hpi1 z).2) x₂
        hx₂_c hx₂_n hx₂_2n (hx₂_e.trans hx₁_e) hx₂_rep hx₂_pi
    have hloop_eq : costScaleLoop (scaledNetwork M) (k + 1) (2 ^ (k + 1)) (ofFlow f₀) π₀ =
        costScaleLoop (scaledNetwork M) k (2 ^ k) (ofFlow f₁) st.pi := by
      simp only [costScaleLoop, hgt1, ↓reduceIte, hdiv]
      rfl
    exact ⟨y, (ExecWithin.loop_iter (by simp [Cond.holds_lt, hx.hcOne, hrEps, hgt1])
        (hx₁_ex.seq hx₂_ex) hy_ex).mono (by
          rw [Nat.succ_mul k]
          omega),
      hy_c, hy_n, hy_2n, hloop_eq.symm ▸ hy_rep, fun v => hloop_eq.symm ▸ hy_pi v⟩

private theorem costScaleCode_spec (hw : Fits w inst.wordBound) (hctx : ScalingCtx inst N M)
    (f₀ : M.Flow) {x : Data 38} (hx : CtxInv inst x)
    (hrN : x.regs rN = N) (hr2N : x.regs rTwoN = 2 * N)
    (hrep : WorkRep inst.n N M (ofFlow f₀) x.mem) :
    ∃ y, ExecWithin w costScaleCode x y
        (1900 * N * N * N * (maxScaledCost M).size + 15 * N * N + 10 * N + 20) ∧
      CtxInv inst y ∧ y.regs rN = N ∧ y.regs rTwoN = 2 * N ∧
      WorkRep inst.n N M
        ⟨(costScaleLoop (scaledNetwork M) (maxScaledCost M).size (initScale M)
            ⟨f₀.toFun, f₀.le_cap⟩ (fun _ => 0)).fst.toFun,
         (costScaleLoop (scaledNetwork M) (maxScaledCost M).size (initScale M)
            ⟨f₀.toFun, f₀.le_cap⟩ (fun _ => 0)).fst.le_cap⟩ y.mem ∧
      (∀ v : Fin N, y.mem (piAddr inst.n + v.val) =
        Signed.encode ((costScaleLoop (scaledNetwork M) (maxScaledCost M).size (initScale M)
          ⟨f₀.toFun, f₀.le_cap⟩ (fun _ => 0)).snd v)) := by
  have hN_pos := hctx.hN_pos
  obtain ⟨x₁, hx₁_ex, hx₁_c, hx₁_n, hx₁_2n, hx₁_e, hx₁_rep, hx₁_pi⟩ :=
    initScaleCode_spec inst M hw hctx hx hrN hr2N hrep
  let Msc := scaledNetwork M
  let f₀Sc : Msc.Flow := ⟨f₀.toFun, f₀.le_cap, f₀.balance_eq⟩
  have hpi_inv0 : ∀ z : Fin N, (0 : ℤ).natAbs + 3 * (N - 1) * (2 ^ (maxScaledCost M).size - 1) ≤
      6 * N * maxScaledCost M := fun _ => by
    simp only [Int.natAbs_zero, zero_add]
    have h1 := Nat.mul_le_mul (Nat.mul_le_mul_left 3 (Nat.sub_le N 1))
      (two_pow_size_sub_one_le (maxScaledCost M))
    rwa [← Nat.mul_assoc, Nat.mul_comm (3 * N) 2, ← Nat.mul_assoc] at h1
  obtain ⟨y, hy_ex, hy_c, hy_n, hy_2n, hy_rep, hy_pi⟩ :=
    costScaleLoopCode_spec inst M hw hctx (maxScaledCost M).size le_rfl f₀Sc (fun _ => 0)
      (isEpsOptimal_init_zero_pi M f₀Sc) hpi_inv0 x₁ hx₁_c hx₁_n hx₁_2n hx₁_e hx₁_rep hx₁_pi
  have h1 : 1 ≤ N * N * N := Nat.mul_pos (Nat.mul_pos hN_pos hN_pos) hN_pos
  have h2 : (maxScaledCost M).size * (1800 * N * N * N + 26) + 3 * (maxScaledCost M).size ≤
      1900 * N * N * N * (maxScaledCost M).size := by
    have hcoeff : 1800 * N * N * N + 29 ≤ 1900 * N * N * N := by
      have h29 : 29 ≤ 100 * (N * N * N) :=
        (Nat.le_of_ble_eq_true rfl : 29 ≤ 100).trans (Nat.le_mul_of_pos_right 100 h1)
      rw [Nat.mul_assoc 1800, Nat.mul_assoc 1800, Nat.mul_assoc 1900, Nat.mul_assoc 1900]
      omega
    rw [Nat.mul_comm 3, ← Nat.mul_add, Nat.add_assoc _ 26 3,
      Nat.mul_comm (1900 * N * N * N)]
    exact Nat.mul_le_mul_left _ hcoeff
  have h10 : 10 * N * N ≤ 15 * N * N :=
    Nat.mul_le_mul_right N (Nat.mul_le_mul_right N (Nat.le_of_ble_eq_true rfl))
  exact ⟨y, (hx₁_ex.seq hy_ex).mono (by omega), hy_c, hy_n, hy_2n, hy_rep, hy_pi⟩

end CostScaleCode

/-! ### Phase-I / Phase-II `ScalingCtx` instances and full two-phase non-empty solver -/

section TwoPhaseSolve

private theorem balance_natAbs_le_of_balanceCheck (inst : CostFlowInstance)
    (hbc : balanceCheck inst = true) (v : Fin inst.n) :
    (inst.balance v).natAbs ≤ inst.n * inst.maxCap := by
  have h := (decide_eq_true_eq.mp hbc).2 v
  by_cases hnn : 0 ≤ inst.balance v
  · exact Int.ofNat_le.mp ((Int.natAbs_of_nonneg hnn ▸ h.1 hnn).trans
      (sum_fin_natCast_le_mul (fun w => inst.cap v w) inst.maxCap (inst.cap_le_maxCap v)))
  · have hlt : inst.balance v < 0 := not_le.mp hnn
    exact Int.ofNat_le.mp ((Int.ofNat_natAbs_of_nonpos hlt.le ▸ h.2 hlt).trans
      (sum_fin_natCast_le_mul (fun u => inst.cap u v) inst.maxCap
        (fun u => inst.cap_le_maxCap u v)))

private theorem maxScaledCost_phase1_le (inst : CostFlowInstance) :
    maxScaledCost (phase1Network inst) ≤ inst.n + 2 :=
  Finset.sup_le fun p _ => by
    simp only [scaledNetwork, Fintype.card_fin, Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul_left _ (phase1_cost_le_one inst p.fst p.snd)).trans (Nat.mul_one _).le

private theorem maxScaledCost_phase2_le (inst : CostFlowInstance) :
    maxScaledCost inst.toCostNetwork ≤ (inst.n + 1) * inst.maxAbsCost :=
  Finset.sup_le fun p _ => by
    simp only [scaledNetwork, Fintype.card_fin, CostFlowInstance.toCostNetwork,
      Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_le_mul_left _ (inst.cost_natAbs_le_maxAbsCost p.fst p.snd)

private theorem size_le_log_mcf_bound (inst : CostFlowInstance) {m : ℕ}
    (hm : m ≤ (inst.n + 1) * (inst.maxAbsCost + 1) + 1) :
    m.size ≤ Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1 := by
  have hsize : m.size ≤ Nat.log 2 (m + 1) + 1 := Nat.size_le.mpr
    (lt_of_lt_of_le (Nat.lt_succ_self m)
      (Nat.lt_pow_succ_log_self (Nat.le_of_ble_eq_true rfl) (m + 1)).le)
  exact hsize.trans (Nat.add_le_add_right (Nat.log_mono_right (Nat.add_le_add_right hm 1)) 1)

private theorem pi_envelope_of_maxSc_le {n N m C k : ℕ} (hN : N ≤ n + 1)
    (hm : m ≤ (n + 2) * (C + 1)) (hk : k ≤ 6 * N * m) :
    k + m ≤ (12 * n + 14) * (n + 2) * (C + 1) := by
  have h1 : k + m ≤ (6 * N + 1) * m := by
    rw [Nat.succ_mul]
    exact Nat.add_le_add_right hk m
  have h6 : 6 * N + 1 ≤ 12 * n + 14 := by
    have := Nat.mul_le_mul_left 6 hN
    omega
  rw [Nat.mul_assoc (12 * n + 14)]
  exact h1.trans (Nat.mul_le_mul h6 hm)

private theorem scalingCtx_phase1 (inst : CostFlowInstance) (hn : 0 < inst.n)
    (hbc : balanceCheck inst = true) :
    ScalingCtx inst (inst.n + 1) (phase1Network inst) := by
  have hm : maxScaledCost (phase1Network inst) ≤ (inst.n + 2) * (inst.maxAbsCost + 1) :=
    (maxScaledCost_phase1_le inst).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hcap_le : ∀ u v : Fin (inst.n + 1), (phase1Network inst).cap u v ≤ inst.n * inst.maxCap := by
    intro u v
    unfold phase1Network
    dsimp only
    by_cases hu : u.val < inst.n <;> by_cases hv : v.val < inst.n <;>
      simp only [hu, hv, ↓reduceDIte]
    · exact (inst.cap_le_maxCap ⟨u.val, hu⟩ ⟨v.val, hv⟩).trans (Nat.le_mul_of_pos_left _ hn)
    · split_ifs with hneg
      · have htoNat : (-inst.balance ⟨u.val, hu⟩).toNat = (inst.balance ⟨u.val, hu⟩).natAbs :=
          Int.ofNat.inj ((Int.toNat_of_nonneg (Int.neg_nonneg_of_nonpos hneg.le)).trans
            (Int.ofNat_natAbs_of_nonpos hneg.le).symm)
        exact htoNat ▸ balance_natAbs_le_of_balanceCheck inst hbc ⟨u.val, hu⟩
      · exact Nat.zero_le _
    · split_ifs with hpos
      · have htoNat : (inst.balance ⟨v.val, hv⟩).toNat = (inst.balance ⟨v.val, hv⟩).natAbs :=
          Int.ofNat.inj ((Int.toNat_of_nonneg hpos.le).trans (Int.natAbs_of_nonneg hpos.le).symm)
        exact htoNat ▸ balance_natAbs_le_of_balanceCheck inst hbc ⟨v.val, hv⟩
      · exact Nat.zero_le _
    · exact Nat.zero_le _
  refine ⟨hn, Nat.succ_pos _, le_rfl, hm, fun _ hk => pi_envelope_of_maxSc_le le_rfl hm hk,
    fun u v => (hcap_le u v).trans (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans
      (((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.pow_two (inst.n + 1)).symm.le).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1))))),
    fun f v => ?_⟩
  unfold Pseudoflow.excess
  have hbal0 : (scaledNetwork (phase1Network inst)).balance v = 0 := rfl
  rw [hbal0, zero_add]
  have hin := sum_fin_natCast_le_mul (fun u => f.toFun u v) (inst.n * inst.maxCap)
    fun u => (f.le_cap u v).trans (hcap_le u v)
  have hout := sum_fin_natCast_le_mul (fun w => f.toFun v w) (inst.n * inst.maxCap)
    fun w => (f.le_cap v w).trans (hcap_le v w)
  have hnn1 : (0 : ℤ) ≤ ∑ u : Fin (inst.n + 1), (f.toFun u v : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hnn2 : (0 : ℤ) ≤ ∑ w : Fin (inst.n + 1), (f.toFun v w : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hsq : (inst.n + 1) * (inst.n * inst.maxCap) ≤ 2 * (inst.n + 1) ^ 2 * inst.maxCap := by
    rw [← Nat.mul_assoc, Nat.pow_two, ← Nat.mul_assoc 2]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.le_mul_of_pos_left _ (Nat.succ_pos 1))
      (Nat.le_succ _))
  exact (show (∑ u : Fin (inst.n + 1), (f.toFun u v : ℤ) -
      ∑ w : Fin (inst.n + 1), (f.toFun v w : ℤ)).natAbs ≤
      (inst.n + 1) * (inst.n * inst.maxCap) by omega).trans hsq

private theorem scalingCtx_phase2 (inst : CostFlowInstance) (hn : 0 < inst.n)
    (hbc : balanceCheck inst = true) :
    ScalingCtx inst inst.n inst.toCostNetwork := by
  have hm_le : maxScaledCost inst.toCostNetwork ≤ (inst.n + 2) * (inst.maxAbsCost + 1) :=
    (maxScaledCost_phase2_le inst).trans (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
  refine ⟨hn, hn, Nat.le_succ _, hm_le,
    fun _ hk => pi_envelope_of_maxSc_le (Nat.le_succ _) hm_le hk,
    fun u v => (inst.cap_le_maxCap u v).trans (Nat.le_mul_of_pos_left _
      (Nat.mul_pos (Nat.succ_pos 1) (Nat.pow_pos (Nat.succ_pos _)))),
    fun f v => ?_⟩
  unfold Pseudoflow.excess
  have hb := balance_natAbs_le_of_balanceCheck inst hbc v
  have hin := sum_fin_natCast_le_mul (fun u => f.toFun u v) inst.maxCap
    fun u => (f.le_cap u v).trans (inst.cap_le_maxCap u v)
  have hout := sum_fin_natCast_le_mul (fun w => f.toFun v w) inst.maxCap
    fun w => (f.le_cap v w).trans (inst.cap_le_maxCap v w)
  have hnn1 : (0 : ℤ) ≤ ∑ u : Fin inst.n, (f.toFun u v : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hnn2 : (0 : ℤ) ≤ ∑ w : Fin inst.n, (f.toFun v w : ℤ) :=
    Finset.sum_nonneg fun _ _ => Int.natCast_nonneg _
  have hbal_eq : (scaledNetwork inst.toCostNetwork).balance v = inst.balance v := rfl
  rw [hbal_eq]
  have habs : (inst.balance v + ∑ u : Fin inst.n, (f.toFun u v : ℤ) -
      ∑ w : Fin inst.n, (f.toFun v w : ℤ)).natAbs ≤ 2 * (inst.n * inst.maxCap) := by
    rcases Int.natAbs_eq (inst.balance v) with h | h <;> omega
  refine habs.trans ?_
  rw [← Nat.mul_assoc, Nat.pow_two]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2
    ((Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))

/-- Output word list produced by the two-phase solver for a positive-size instance `inst`. -/
@[expose] def solveNonZeroOutput (inst : CostFlowInstance) : List ℕ :=
  if balanceCheck inst = true then
    let res₁ := costScaleLoop (scaledNetwork (phase1Network inst))
      (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
      ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ (fun _ => 0)
    if decide (Phase1Saturated inst res₁.fst.toFun) then
      let f₀ := restrictPhase1Pseudoflow inst ⟨res₁.fst.toFun, res₁.fst.le_cap⟩
      let res₂ := costScaleLoop (scaledNetwork inst.toCostNetwork)
        (maxScaledCost inst.toCostNetwork).size (initScale inst.toCostNetwork)
        ⟨f₀.toFun, f₀.le_cap⟩ (fun _ => 0)
      1 :: (((List.finRange inst.n).flatMap fun u =>
              (List.finRange inst.n).map fun v => res₂.fst.toFun u v) ++
            ((List.finRange inst.n).map fun v => Signed.encode (res₂.snd v)))
    else []
  else []

private theorem phase2SolveCode_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hn : 0 < inst.n) (hbc : balanceCheck inst = true)
    (hsat : Phase1Saturated inst
      (costScaleLoop (scaledNetwork (phase1Network inst))
        (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
        ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ (fun _ => 0)).fst.toFun)
    {x : Data 38} (hx : CtxInv inst x) (hrN : x.regs rN = inst.n + 1)
    (hrep : WorkRep inst.n (inst.n + 1) (phase1Network inst)
      ⟨(costScaleLoop (scaledNetwork (phase1Network inst))
          (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
          ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ (fun _ => 0)).fst.toFun,
        (costScaleLoop (scaledNetwork (phase1Network inst))
          (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
          ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ (fun _ => 0)).fst.le_cap⟩ x.mem) :
    ∃ y, ExecWithin w (phase2PrepCode.seq (costScaleCode.seq writeOutCode)) x y
        (1900 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
          50 * inst.n * inst.n + 30 * inst.n + 43) ∧
      CtxInv inst y ∧ outputList y.mem (y.regs outBase) = solveNonZeroOutput inst := by
  let fz1 : (scaledNetwork (phase1Network inst)).Flow :=
    ⟨(phase1WitnessFlow inst).toFun, (phase1WitnessFlow inst).le_cap,
      (phase1WitnessFlow inst).balance_eq⟩
  let res₁ := costScaleLoop (scaledNetwork (phase1Network inst))
    (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
    (ofFlow fz1) (fun _ => 0)
  obtain ⟨x₅, hx₅_ex, hx₅_c, hx₅_n, hx₅_2n, hx₅_rep⟩ := phase2PrepCode_spec inst hw hn hx hrN hrep
  obtain ⟨hex₁, _, _⟩ :=
    costScaleLoop_spec (maxScaledCost (phase1Network inst)).size fz1 (fun _ => 0)
      (isEpsOptimal_init_zero_pi (phase1Network inst) fz1)
  let g₁Sc := pseudoflowToFlow res₁.fst hex₁
  let f₀Flow : inst.toCostNetwork.Flow :=
    restrictPhase1Flow inst ⟨g₁Sc.toFun, g₁Sc.le_cap, g₁Sc.balance_eq⟩ hsat
  obtain ⟨x₆, hx₆_ex, hx₆_c, _, _, hx₆_rep, hx₆_pi⟩ :=
    costScaleCode_spec inst inst.toCostNetwork hw (scalingCtx_phase2 inst hn hbc) f₀Flow hx₅_c
      hx₅_n hx₅_2n hx₅_rep
  obtain ⟨y, hy_ex, hy_c, hy_out⟩ := writeOutCode_spec inst hw hx₆_c hx₆_rep.hflow hx₆_pi
  have hans : solveNonZeroOutput inst =
      1 :: (((List.finRange inst.n).flatMap fun u =>
              (List.finRange inst.n).map fun v =>
                (costScaleLoop (scaledNetwork inst.toCostNetwork)
                  (maxScaledCost inst.toCostNetwork).size (initScale inst.toCostNetwork)
                  ⟨f₀Flow.toFun, f₀Flow.le_cap⟩ (fun _ => 0)).fst.toFun u v) ++
            ((List.finRange inst.n).map fun v =>
              Signed.encode ((costScaleLoop (scaledNetwork inst.toCostNetwork)
                (maxScaledCost inst.toCostNetwork).size (initScale inst.toCostNetwork)
                ⟨f₀Flow.toFun, f₀Flow.le_cap⟩ (fun _ => 0)).snd v))) := by
    unfold solveNonZeroOutput
    simp only [hbc, ↓reduceIte]
    rw [decide_eq_true hsat]
    rfl
  have hK2 := size_le_log_mcf_bound inst (m := maxScaledCost inst.toCostNetwork)
    ((maxScaledCost_phase2_le inst).trans
      ((Nat.mul_le_mul_left _ (Nat.le_succ _)).trans (Nat.le_succ _)))
  have hn3 : inst.n * inst.n * inst.n ≤ (inst.n + 1) ^ 3 := by
    rw [pow_succ, Nat.pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)) (Nat.le_succ _)
  have hmul2 : 1900 * inst.n * inst.n * inst.n * (maxScaledCost inst.toCostNetwork).size ≤
      1900 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) := by
    rw [Nat.mul_assoc 1900, Nat.mul_assoc 1900]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 1900 hn3) hK2
  refine ⟨y, (hx₅_ex.seq (hx₆_ex.seq hy_ex)).mono ?_, hy_c, hy_out.trans hans.symm⟩
  simp only [Nat.mul_assoc] at hmul2 ⊢
  omega

private theorem phase2Branch_spec (inst : CostFlowInstance) {w : ℕ}
    (hw : Fits w inst.wordBound) (hn : 0 < inst.n) (hbc : balanceCheck inst = true)
    {x : Data 38} (hx : CtxInv inst x) (hrN : x.regs rN = inst.n + 1)
    (hrep : WorkRep inst.n (inst.n + 1) (phase1Network inst)
      ⟨(costScaleLoop (scaledNetwork (phase1Network inst))
          (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
          ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ (fun _ => 0)).fst.toFun,
        (costScaleLoop (scaledNetwork (phase1Network inst))
          (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
          ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ (fun _ => 0)).fst.le_cap⟩ x.mem)
    (hrRel : x.regs rRel =
      if Phase1Saturated inst
          (costScaleLoop (scaledNetwork (phase1Network inst))
            (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
            ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ (fun _ => 0)).fst.toFun
      then 1 else 0) :
    ∃ y, ExecWithin w
        (Code.branch (.eq rRel cOne) (phase2PrepCode.seq (costScaleCode.seq writeOutCode))
          infeasOutCode) x y
        (1900 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
          50 * inst.n * inst.n + 30 * inst.n + 45) ∧
      CtxInv inst y ∧ outputList y.mem (y.regs outBase) = solveNonZeroOutput inst := by
  by_cases hsat : Phase1Saturated inst
      (costScaleLoop (scaledNetwork (phase1Network inst))
        (maxScaledCost (phase1Network inst)).size (initScale (phase1Network inst))
        ⟨fun _ _ => 0, fun _ _ => Nat.zero_le _⟩ (fun _ => 0)).fst.toFun
  · rw [ite_eq_left hsat] at hrRel
    obtain ⟨y, hy_ex, hy_c, hy_out⟩ := phase2SolveCode_spec inst hw hn hbc hsat hx hrN hrep
    exact ⟨y, (ExecWithin.branch_pos (by simp [Cond.holds_eq, hrRel, hx.hcOne]) hy_ex).mono
      (by omega), hy_c, hy_out⟩
  · rw [ite_eq_right hsat] at hrRel
    obtain ⟨y, hy_ex, hy_c, hy_out⟩ := infeasOutCode_spec inst hx
    have hans : solveNonZeroOutput inst = [] := by
      unfold solveNonZeroOutput
      simp only [hbc, ↓reduceIte]
      rw [decide_eq_false hsat]
      rfl
    exact ⟨y, (ExecWithin.branch_neg (by simp [Cond.holds_eq, hrRel, hx.hcOne]) hy_ex).mono
      ((Nat.le_of_ble_eq_true rfl : 1 + 2 ≤ 45).trans (Nat.le_add_left _ _)),
      hy_c, hy_out.trans hans.symm⟩

private theorem solveNonZero_time_budget_le (inst : CostFlowInstance) :
    (10 * inst.n * inst.n + 24 * inst.n + 12) +
      (25 * (inst.n + 1) * (inst.n + 1) + 30 * (inst.n + 1) + 20) +
      (1900 * (inst.n + 1) * (inst.n + 1) * (inst.n + 1) *
        (maxScaledCost (phase1Network inst)).size +
        15 * (inst.n + 1) * (inst.n + 1) + 10 * (inst.n + 1) + 20) +
      (24 * inst.n + 6) +
      (1900 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
        50 * inst.n * inst.n + 30 * inst.n + 45) + 10 ≤
    4000 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
      500 * (inst.n + 1) ^ 3 := by
  have hK1 := size_le_log_mcf_bound inst (m := maxScaledCost (phase1Network inst))
    ((maxScaledCost_phase1_le inst).trans (Nat.add_le_add_right
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) 1))
  have hcub_eq : (inst.n + 1) * (inst.n + 1) * (inst.n + 1) = (inst.n + 1) ^ 3 := by
    rw [pow_succ, Nat.pow_two]
  have hmul1 : 1900 * (inst.n + 1) * (inst.n + 1) * (inst.n + 1) *
      (maxScaledCost (phase1Network inst)).size ≤
      1900 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) := by
    rw [Nat.mul_assoc 1900, Nat.mul_assoc 1900, hcub_eq]
    exact Nat.mul_le_mul_left _ hK1
  have h1 : 1 ≤ (inst.n + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
  have h2 : (inst.n + 1) * (inst.n + 1) ≤ (inst.n + 1) ^ 3 :=
    hcub_eq ▸ Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have h3 : inst.n * inst.n ≤ (inst.n + 1) ^ 3 :=
    (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)).trans h2
  have h4 : inst.n + 1 ≤ (inst.n + 1) ^ 3 :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans h2
  have h5 : inst.n ≤ (inst.n + 1) ^ 3 := (Nat.le_succ _).trans h4
  have h4k : 1900 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
      1900 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) ≤
      4000 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) := by
    rw [← Nat.add_mul, ← Nat.add_mul]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_ble_eq_true rfl))
  simp only [Nat.mul_assoc] at hmul1 h4k ⊢
  omega

theorem solveNonZeroCode_spec (inst : CostFlowInstance) {w : ℕ} (hw : Fits w inst.wordBound)
    (hin : InputFits w inst.encode) (hn : 0 < inst.n)
    {x : Data 38} (hx : CtxInv inst x) :
    ∃ y, ExecWithin w solveNonZeroCode x y
        (4000 * (inst.n + 1) ^ 3 * (Nat.log 2 ((inst.n + 1) * (inst.maxAbsCost + 1) + 2) + 1) +
          500 * (inst.n + 1) ^ 3) ∧
      CtxInv inst y ∧ outputList y.mem (y.regs outBase) = solveNonZeroOutput inst := by
  -- Phase 1: run linear-time balance check; exit early if infeasible.
  obtain ⟨x₁, hx₁_ex, hx₁_c, _, hx₁_rel⟩ := balCheckCode_spec inst hw hin hx
  cases hbc : balanceCheck inst
  · simp only [hbc, Bool.false_eq_true, ↓reduceIte] at hx₁_rel
    obtain ⟨y, hy_ex, hy_c, hy_out⟩ := infeasOutCode_spec inst hx₁_c
    have hbr := ExecWithin.branch_neg (cond := .eq rRel cOne) (pos :=
        phase1PrepCode.seq (costScaleCode.seq (phase1SatCheckCode.seq
          (Code.branch (.eq rRel cOne)
            (phase2PrepCode.seq (costScaleCode.seq writeOutCode)) infeasOutCode))))
      (by simp [Cond.holds_eq, hx₁_rel, hx₁_c.hcOne]) hy_ex
    have hans : solveNonZeroOutput inst = [] := by simp [solveNonZeroOutput, hbc]
    refine ⟨y, (hx₁_ex.seq hbr).mono ?_, hy_c, hy_out.trans hans.symm⟩
    have h1 : 1 ≤ (inst.n + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
    have h2 : inst.n * inst.n ≤ (inst.n + 1) ^ 3 := by
      rw [pow_succ, Nat.pow_two]
      exact (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)).trans
        (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
    have h3 : inst.n ≤ (inst.n + 1) ^ 3 :=
      (Nat.le_succ _).trans ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (by
        rw [pow_succ, Nat.pow_two]
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
    rw [Nat.mul_assoc 10]
    omega
  · -- Phase 2: prepare and solve the `(n + 1)`-vertex Phase-I network, then branch to Phase II.
    simp only [hbc, ↓reduceIte] at hx₁_rel
    obtain ⟨x₂, hx₂_ex, hx₂_c, hx₂_n, hx₂_2n, hx₂_rep⟩ := phase1PrepCode_spec inst hw hin hx₁_c
    obtain ⟨x₃, hx₃_ex, hx₃_c, hx₃_n, _, hx₃_rep, _⟩ :=
      costScaleCode_spec inst (phase1Network inst) hw (scalingCtx_phase1 inst hn hbc)
        (phase1WitnessFlow inst) hx₂_c hx₂_n hx₂_2n hx₂_rep
    obtain ⟨x₄, hx₄_ex, hx₄_c, hx₄_mem, hx₄_n, hx₄_rel⟩ :=
      phase1SatCheckCode_spec inst hw hx₃_c hx₃_n hx₃_rep
    obtain ⟨y, hbr2, hy_c, hy_out⟩ :=
      phase2Branch_spec inst hw hn hbc hx₄_c hx₄_n (hx₄_mem.symm ▸ hx₃_rep) hx₄_rel
    have hbr1 := ExecWithin.branch_pos (cond := .eq rRel cOne) (neg := infeasOutCode)
      (by simp [Cond.holds_eq, hx₁_rel, hx₁_c.hcOne])
      (hx₂_ex.seq (hx₃_ex.seq (hx₄_ex.seq hbr2)))
    have hbud := solveNonZero_time_budget_le inst
    exact ⟨y, (hx₁_ex.seq hbr1).mono (by omega), hy_c, hy_out⟩

end TwoPhaseSolve

end Cslib.Algorithms.WordRAM.CostScalingMinCostFlow.Internal
