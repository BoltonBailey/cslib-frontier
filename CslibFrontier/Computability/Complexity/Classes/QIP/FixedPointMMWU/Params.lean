/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.QIP.MMWUGapSolver
public import Mathlib.Data.Nat.Log
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogTwoPow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Computable Parameters and Bit-Precision Bounds for the Fixed-Point `QIP(3)` MMWU Solver

Computable integer parameters (`qip3FpGapInv`, `qip3FpRounds`, `qip3FpRadius`, `qip3FpExpOrder`,
`qip3FpSignIters`, `qip3FpShrinkBits`, `qip3FpPrecision`) for the finite-precision Gaussian-dyadic
`QIP(3)` MMWU SDP gap solver in
`CslibFrontier.Computability.Complexity.Classes.QIP.FixedPointMMWU`, together with their
domination over the real-valued parameters of `MMWUGapSolver`, explicit polynomial upper bounds,
and precision-sufficiency inequalities.

## Main definitions

* `Cslib.Quantum.qip3FpGapInv`, `Cslib.Quantum.qip3FpRounds`, `Cslib.Quantum.qip3FpRadius`,
  `Cslib.Quantum.qip3FpExpOrder`, `Cslib.Quantum.qip3FpSignIters`,
  `Cslib.Quantum.qip3FpShrinkBits`, `Cslib.Quantum.qip3FpPrecision`: computable `ℕ` solver
  parameters (no `Real.log`, `Real.exp`, or `Nat.ceil` on `ℝ`).

## Main results

* `Cslib.Quantum.qip3FpGapInv_bounds`: lower and reciprocal-plus-one upper bounds on
  `qip3FpGapInv c s` for `s < c`.
* `Cslib.Quantum.qip3GapRounds_le_qip3FpRounds`, `Cslib.Quantum.expTruncOrder_le_qip3FpExpOrder`,
  `Cslib.Quantum.qip3GapSignIters_add_seven_le_qip3FpSignIters`: domination over the real-valued
  `MMWUGapSolver` horizon, Taylor order, and Newton–Schulz iteration count.
* `Cslib.Quantum.qip3FpRounds_le`, `Cslib.Quantum.qip3FpExpOrder_le`,
  `Cslib.Quantum.qip3FpSignIters_le`, `Cslib.Quantum.qip3FpPrecision_le`: explicit polynomial
  upper bounds in `log (|VReg| * |MReg|²)` and `1 / (c - s)` for `0 < c - s ≤ 1`.
* `Cslib.Quantum.qip3FpPrecision_exp_bounds`, `Cslib.Quantum.qip3FpPrecision_sign_bounds`,
  `Cslib.Quantum.qip3FpPrecision_readout_bounds`: bit-precision sufficiency inequalities consumed
  by `FixedPointMMWU`.
-/

public section

open Cslib.Matrix.MMWU

namespace Cslib.Quantum

/-- Computable integer upper bound on `1 / (c - s)` for rational thresholds `s < c`. -/
@[expose] def qip3FpGapInv (c s : ℚ) : ℕ :=
  (c - s).den / (c - s).num.natAbs + 1

private theorem nat_div_bounds_rat (a b : ℕ) :
    ((a / b : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) ∧ (a : ℚ) / (b : ℚ) < ((a / b + 1 : ℕ) : ℚ) := by
  have h := (Nat.floor_eq_iff (by positivity : (0 : ℚ) ≤ (a : ℚ) / (b : ℚ))).mp
    (Rat.natFloor_natCast_div_natCast a b)
  exact ⟨h.1, by simpa only [Nat.cast_add, Nat.cast_one] using h.2⟩

/-- Lower and reciprocal-plus-one upper bounds on `qip3FpGapInv c s` for rational thresholds
`s < c`. -/
theorem qip3FpGapInv_bounds {c s : ℚ} (hsc : s < c) :
    1 / (c - s) ≤ (qip3FpGapInv c s : ℚ) ∧
      (qip3FpGapInv c s : ℚ) ≤ 1 / (c - s) + 1 := by
  have hnum : 0 < (c - s).num := Rat.num_pos.mpr (sub_pos.mpr hsc)
  have hna : ((c - s).num.natAbs : ℚ) = ((c - s).num : ℚ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hnum]
  have hdiv : 1 / (c - s) = ((c - s).den : ℚ) / ((c - s).num.natAbs : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den (c - s)]
    rw [one_div_div, hna]
  obtain ⟨hlo, hhi⟩ := nat_div_bounds_rat (c - s).den (c - s).num.natAbs
  have hcast : (qip3FpGapInv c s : ℚ) = (((c - s).den / (c - s).num.natAbs : ℕ) : ℚ) + 1 := by
    simp [qip3FpGapInv]
  rw [hdiv, hcast]
  have hhi' : ((c - s).den : ℚ) / ((c - s).num.natAbs : ℚ) ≤
      (((c - s).den / (c - s).num.natAbs : ℕ) : ℚ) + 1 := by
    simpa only [Nat.cast_add, Nat.cast_one] using hhi.le
  exact ⟨hhi', by linarith⟩

/-- Computable MMWU round horizon `T` dominating `qip3GapRounds VReg MReg c s`. -/
@[expose] def qip3FpRounds (VReg MReg : Type*) [Fintype VReg] [Fintype MReg] (c s : ℚ) : ℕ :=
  1048576 * Nat.clog 2 (Fintype.card VReg * Fintype.card MReg ^ 2) * qip3FpGapInv c s ^ 4 + 1

/-- Computable integer upper bound `R` on `((c - s)² / 2048) * qip3FpRounds VReg MReg c s`. -/
@[expose] def qip3FpRadius (VReg MReg : Type*) [Fintype VReg] [Fintype MReg] (c s : ℚ) : ℕ :=
  let r : ℚ := ((c - s) ^ 2 / 2048) * (qip3FpRounds VReg MReg c s : ℚ)
  r.num.natAbs / r.den + 1

/-- Computable Taylor truncation order `K` dominating `expTruncOrder (ε * T) (η_T / 2)`. -/
@[expose] def qip3FpExpOrder (VReg MReg : Type*) [Fintype VReg] [Fintype MReg] (c s : ℚ) : ℕ :=
  let R := qip3FpRadius VReg MReg c s
  let bEta := 14 + 2 * Nat.clog 2 (qip3FpGapInv c s) + 2 * R
  4 * R + 2 * bEta + 2

/-- Computable Newton–Schulz iteration count `m'` dominating `qip3GapSignIters VReg c s + 7`. -/
@[expose] def qip3FpSignIters (VReg : Type*) [Fintype VReg] (c s : ℚ) : ℕ :=
  5 * Nat.clog 2 (Fintype.card VReg + 1) + 18 * Nat.clog 2 (qip3FpGapInv c s) + 97

/-- Computable dyadic contraction shift `sShr` ensuring `2 ^ (-sShr) ≤ (c - s)² / 4096`. -/
@[expose] def qip3FpShrinkBits (c s : ℚ) : ℕ :=
  12 + 2 * Nat.clog 2 (qip3FpGapInv c s)

/-- Computable fractional bit precision `p` sufficient for all fixed-point matrix operations,
Taylor truncations, Newton–Schulz iterations, and scalar readouts. -/
@[expose] def qip3FpPrecision (VReg MReg : Type*) [Fintype VReg] [Fintype MReg] (c s : ℚ) : ℕ :=
  let lBits := Nat.clog 2 (Fintype.card VReg * Fintype.card MReg ^ 2)
  let lVM := Nat.clog 2 (Fintype.card VReg * Fintype.card MReg + 1)
  let lG := Nat.clog 2 (qip3FpGapInv c s)
  let R := qip3FpRadius VReg MReg c s
  let bEta := 14 + 2 * lG + 2 * R
  let K := qip3FpExpOrder VReg MReg c s
  let m' := qip3FpSignIters VReg c s
  let sShr := qip3FpShrinkBits c s
  max (3 * m' + lBits + sShr + 7)
    (max (bEta + 2 * R + lVM + Nat.clog 2 (K + 4 * R + 1) + 4)
         (2 * lVM + 2 * lG + 13))

private theorem nat_div_bounds {a b : ℕ} (_hb : 0 < b) :
    ((a / b : ℕ) : ℝ) ≤ (a : ℝ) / (b : ℝ) ∧ (a : ℝ) / (b : ℝ) ≤ ((a / b + 1 : ℕ) : ℝ) := by
  obtain ⟨hlo, hhi⟩ := nat_div_bounds_rat a b
  exact ⟨by simpa using Rat.cast_le (K := ℝ).mpr hlo,
    by simpa using Rat.cast_le (K := ℝ).mpr hhi.le⟩

private theorem inv_gap_le_gapInv {c s : ℚ} (hsc : s < c) :
    1 / ((c : ℝ) - (s : ℝ)) ≤ (qip3FpGapInv c s : ℝ) := by
  simpa using Rat.cast_le (K := ℝ).mpr (qip3FpGapInv_bounds hsc).1

private theorem gapInv_le_two_div_gap {c s : ℚ} (hsc : s < c) (hg1 : c - s ≤ 1) :
    (qip3FpGapInv c s : ℝ) ≤ 2 / ((c : ℝ) - (s : ℝ)) := by
  have hg0 : 0 < (c : ℝ) - (s : ℝ) := by exact_mod_cast sub_pos.mpr hsc
  have hup : (qip3FpGapInv c s : ℝ) ≤ 1 / ((c : ℝ) - (s : ℝ)) + 1 := by
    simpa using Rat.cast_le (K := ℝ).mpr (qip3FpGapInv_bounds hsc).2
  have h2 : (1 : ℝ) ≤ 1 / ((c : ℝ) - (s : ℝ)) := (one_le_div hg0).mpr (by exact_mod_cast hg1)
  have htwo : 2 / ((c : ℝ) - (s : ℝ)) = 1 / ((c : ℝ) - (s : ℝ)) + 1 / ((c : ℝ) - (s : ℝ)) := by
    ring
  linarith

private theorem clog_two_le_four_mul_log {n : ℕ} (hn : 1 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ 4 * Real.log (n : ℝ) := by
  by_cases h1 : n = 1
  · subst h1
    simp
  · have h2 : 2 ≤ n := by omega
    have hpos : 0 < Nat.clog 2 n := Nat.clog_pos one_lt_two (by omega)
    have hlt : 2 ^ (Nat.clog 2 n - 1) < n :=
      (Nat.lt_clog_iff_pow_lt one_lt_two).mp (Nat.sub_lt hpos one_pos)
    have hlog := Real.log_le_log (by positivity)
      (by exact_mod_cast hlt.le : (2 : ℝ) ^ (Nat.clog 2 n - 1) ≤ (n : ℝ))
    rw [Real.log_pow, Nat.cast_sub (R := ℝ) hpos, Nat.cast_one] at hlog
    have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlogn_lo : (1 / 2 : ℝ) ≤ Real.log (n : ℝ) :=
      hlog2_lo.le.trans (Real.log_le_log two_pos (by exact_mod_cast h2))
    nlinarith

private theorem clog_two_gapInv_le {c s : ℚ} (hsc : s < c) (hg1 : c - s ≤ 1) :
    (Nat.clog 2 (qip3FpGapInv c s) : ℝ) ≤ 2 * Real.log (1 / ((c : ℝ) - (s : ℝ))) + 3 := by
  have hg0 : 0 < (c : ℝ) - (s : ℝ) := by exact_mod_cast sub_pos.mpr hsc
  have hgi_pos : 1 ≤ qip3FpGapInv c s := Nat.succ_pos _
  by_cases h1 : qip3FpGapInv c s = 1
  · rw [h1, Nat.clog_one_right, Nat.cast_zero]
    have hlog0 : 0 ≤ Real.log (1 / ((c : ℝ) - (s : ℝ))) :=
      Real.log_nonneg ((one_le_div hg0).mpr (by exact_mod_cast hg1))
    linarith
  · have hpos : 0 < Nat.clog 2 (qip3FpGapInv c s) := Nat.clog_pos one_lt_two (by omega)
    have hn1 : (1 : ℝ) ≤ (Nat.clog 2 (qip3FpGapInv c s) : ℝ) := by exact_mod_cast hpos
    have hlt : 2 ^ (Nat.clog 2 (qip3FpGapInv c s) - 1) < qip3FpGapInv c s :=
      (Nat.lt_clog_iff_pow_lt one_lt_two).mp (Nat.sub_lt hpos one_pos)
    have hle : (2 : ℝ) ^ (Nat.clog 2 (qip3FpGapInv c s) - 1) ≤ 2 / ((c : ℝ) - (s : ℝ)) :=
      (by exact_mod_cast hlt.le : _ ≤ (qip3FpGapInv c s : ℝ)).trans (gapInv_le_two_div_gap hsc hg1)
    have hlog := Real.log_le_log (by positivity) hle
    rw [Real.log_pow, Nat.cast_sub (R := ℝ) hpos, Nat.cast_one,
      show 2 / ((c : ℝ) - (s : ℝ)) = 2 * (1 / ((c : ℝ) - (s : ℝ))) by ring,
      Real.log_mul two_ne_zero (one_div_pos.mpr hg0).ne'] at hlog
    have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    have hlog2_hi : Real.log 2 < 1 := Real.log_two_lt_one
    nlinarith

/-- Lower and upper bounds relating `qip3FpRadius` to `((c - s)² / 2048) * qip3FpRounds`. -/
theorem qip3FpRadius_bounds (VReg MReg : Type*) [Fintype VReg] [Fintype MReg] (c s : ℚ) :
    ((c : ℝ) - (s : ℝ)) ^ 2 / 2048 * (qip3FpRounds VReg MReg c s : ℝ) ≤
        (qip3FpRadius VReg MReg c s : ℝ) ∧
      (qip3FpRadius VReg MReg c s : ℝ) ≤
        ((c : ℝ) - (s : ℝ)) ^ 2 / 2048 * (qip3FpRounds VReg MReg c s : ℝ) + 1 := by
  set r : ℚ := ((c - s) ^ 2 / 2048) * (qip3FpRounds VReg MReg c s : ℚ)
  have hr0 : 0 ≤ r := by
    dsimp only [r]
    positivity
  have hna : (r.num.natAbs : ℝ) = (r.num : ℝ) := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_nonneg (Rat.num_nonneg.mpr hr0)]
  have hrR : ((c : ℝ) - (s : ℝ)) ^ 2 / 2048 * (qip3FpRounds VReg MReg c s : ℝ) =
      (r.num.natAbs : ℝ) / (r.den : ℝ) := by
    rw [hna, ← Rat.cast_def]
    dsimp only [r]
    push_cast
    rfl
  obtain ⟨hlo, hhi⟩ := nat_div_bounds (a := r.num.natAbs) r.pos
  have hcast : (qip3FpRadius VReg MReg c s : ℝ) = ((r.num.natAbs / r.den : ℕ) : ℝ) + 1 := by
    simp [qip3FpRadius, r]
  have hhi' : (r.num.natAbs : ℝ) / (r.den : ℝ) ≤ ((r.num.natAbs / r.den : ℕ) : ℝ) + 1 := by
    simpa [Nat.cast_add, Nat.cast_one] using hhi
  rw [hrR, hcast]
  exact ⟨hhi', by linarith⟩

/-- `qip3FpRounds` dominates the real-valued `qip3GapRounds` horizon. -/
theorem qip3GapRounds_le_qip3FpRounds (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    [Nonempty VReg] [Nonempty MReg] {c s : ℚ} (hsc : s < c) :
    qip3GapRounds VReg MReg (c : ℝ) (s : ℝ) ≤ qip3FpRounds VReg MReg c s := by
  have hg0 : 0 < (c : ℝ) - (s : ℝ) := by exact_mod_cast sub_pos.mpr hsc
  have hv : (1 : ℝ) ≤ Fintype.card VReg := by exact_mod_cast Fintype.card_pos (α := VReg)
  have hm : (1 : ℝ) ≤ Fintype.card MReg := by exact_mod_cast Fintype.card_pos (α := MReg)
  have hcard : 0 < (Fintype.card VReg * Fintype.card MReg ^ 2 : ℝ) := by positivity
  have hlog : Real.log (Fintype.card VReg * Fintype.card MReg ^ 2 : ℝ) ≤
      (Nat.clog 2 (Fintype.card VReg * Fintype.card MReg ^ 2) : ℝ) :=
    Real.log_le_of_le_two_pow hcard (by exact_mod_cast Nat.le_pow_clog one_lt_two _)
  have hlog0 : 0 ≤ Real.log (Fintype.card VReg * Fintype.card MReg ^ 2 : ℝ) :=
    Real.log_nonneg (by nlinarith)
  have hinv4 : 1 / ((c : ℝ) - (s : ℝ)) ^ 4 ≤ (qip3FpGapInv c s : ℝ) ^ 4 := by
    rw [← _root_.one_div_pow]
    exact pow_le_pow_left₀ (by positivity) (inv_gap_le_gapInv hsc) 4
  have hceil : Nat.ceil (1048576 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) /
      ((c : ℝ) - (s : ℝ)) ^ 4) ≤
      1048576 * Nat.clog 2 (Fintype.card VReg * Fintype.card MReg ^ 2) * qip3FpGapInv c s ^ 4 := by
    refine Nat.ceil_le.mpr ?_
    rw [div_eq_mul_one_div, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hlog (by norm_num)) hinv4
      (by positivity) (by positivity)
  exact Nat.add_le_add_right hceil 1

private theorem expTol_inv_le_two_pow (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    {c s : ℚ} (hsc : s < c) :
    let T := qip3FpRounds VReg MReg c s
    let R := qip3FpRadius VReg MReg c s
    let bEta := 14 + 2 * Nat.clog 2 (qip3FpGapInv c s) + 2 * R
    let ηT := (((c : ℝ) - (s : ℝ)) ^ 2 / 6144) *
      Real.exp (-(((c : ℝ) - (s : ℝ)) ^ 2 / 2048 * T))
    2 / ηT ≤ (2 : ℝ) ^ bEta := by
  intro T R bEta ηT
  have hg0 : 0 < (c : ℝ) - (s : ℝ) := by exact_mod_cast sub_pos.mpr hsc
  have hinv2 : (1 / ((c : ℝ) - (s : ℝ))) ^ 2 ≤ ((2 : ℝ) ^ Nat.clog 2 (qip3FpGapInv c s)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) ((inv_gap_le_gapInv hsc).trans
      (by exact_mod_cast Nat.le_pow_clog one_lt_two _)) 2
  have hexpR : Real.exp (((c : ℝ) - (s : ℝ)) ^ 2 / 2048 * T) ≤ (2 : ℝ) ^ (2 * R) := by
    have h1 := Real.exp_le_exp.mpr (qip3FpRadius_bounds VReg MReg c s).1
    have h2 : Real.exp (R : ℝ) ≤ (4 : ℝ) ^ R := by
      rw [show (R : ℝ) = (R : ℝ) * 1 by ring, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_three.le.trans (by norm_num)) R
    have h4 : (4 : ℝ) ^ R = (2 : ℝ) ^ (2 * R) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    exact h1.trans (h2.trans_eq h4)
  have hrew : 2 / ηT = 12288 * (1 / ((c : ℝ) - (s : ℝ))) ^ 2 *
      Real.exp (((c : ℝ) - (s : ℝ)) ^ 2 / 2048 * T) := by
    dsimp only [ηT]
    rw [Real.exp_neg]
    field_simp [hg0.ne', (Real.exp_pos _).ne']
    ring
  rw [hrew, show (2 : ℝ) ^ bEta =
    (2 : ℝ) ^ 14 * ((2 : ℝ) ^ Nat.clog 2 (qip3FpGapInv c s)) ^ 2 * (2 : ℝ) ^ (2 * R) by
    dsimp only [bEta]
    rw [pow_add, pow_add, pow_mul']]
  have h12 : (12288 : ℝ) ≤ (2 : ℝ) ^ 14 := by norm_num
  gcongr

/-- `qip3FpExpOrder` dominates the real-valued `expTruncOrder` at horizon `qip3FpRounds`. -/
theorem expTruncOrder_le_qip3FpExpOrder (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    {c s : ℚ} (hsc : s < c) :
    let T := qip3FpRounds VReg MReg c s
    let ηT := (((c : ℝ) - (s : ℝ)) ^ 2 / 6144) *
      Real.exp (-(((c : ℝ) - (s : ℝ)) ^ 2 / 2048 * T))
    expTruncOrder (((c : ℝ) - (s : ℝ)) ^ 2 / 2048 * T) (ηT / 2) ≤
      qip3FpExpOrder VReg MReg c s := by
  intro T ηT
  set R := qip3FpRadius VReg MReg c s
  set bEta := 14 + 2 * Nat.clog 2 (qip3FpGapInv c s) + 2 * R
  have hg0 : 0 < (c : ℝ) - (s : ℝ) := by exact_mod_cast sub_pos.mpr hsc
  have hη0 : 0 < ηT := mul_pos (by positivity) (Real.exp_pos _)
  have hrad := (qip3FpRadius_bounds VReg MReg c s).1
  have hc1 : Nat.ceil (2 * (((c : ℝ) - (s : ℝ)) ^ 2 / 2048 * T)) ≤ 2 * R := by
    refine Nat.ceil_le.mpr ?_
    rw [Nat.cast_mul, Nat.cast_ofNat]
    linarith
  have h4 : 2 / (ηT / 2) ≤ (2 : ℝ) ^ (bEta + 1) := by
    rw [pow_succ, div_div_eq_mul_div, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (expTol_inv_le_two_pow VReg MReg hsc) zero_le_two
  have hlog : Real.log (2 / (ηT / 2)) ≤ ((bEta + 1 : ℕ) : ℝ) :=
    Real.log_le_of_le_two_pow (by positivity) h4
  have hlog2_lo : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hc2 : Nat.ceil ((((c : ℝ) - (s : ℝ)) ^ 2 / 2048 * T + Real.log (2 / (ηT / 2))) /
      Real.log 2) ≤ 2 * R + 2 * bEta + 2 := by
    refine Nat.ceil_le.mpr ?_
    rw [div_le_iff₀ (by linarith)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at hlog ⊢
    nlinarith
  change Nat.ceil _ + Nat.ceil _ ≤ 4 * R + 2 * bEta + 2
  omega

/-- `qip3FpSignIters` dominates `qip3GapSignIters VReg c s + 7`. -/
theorem qip3GapSignIters_add_seven_le_qip3FpSignIters (VReg : Type*) [Fintype VReg]
    {c s : ℚ} (hsc : s < c) :
    qip3GapSignIters VReg (c : ℝ) (s : ℝ) + 7 ≤ qip3FpSignIters VReg c s := by
  have hg0 : 0 < (c : ℝ) - (s : ℝ) := by exact_mod_cast sub_pos.mpr hsc
  set lV := Nat.clog 2 (Fintype.card VReg + 1)
  set lG := Nat.clog 2 (qip3FpGapInv c s)
  have hV : (Fintype.card VReg + 1 : ℝ) ≤ (2 : ℝ) ^ lV := by
    exact_mod_cast Nat.le_pow_clog one_lt_two (Fintype.card VReg + 1)
  have hG2 : 1 / ((c : ℝ) - (s : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (2 * lG) := by
    rw [← _root_.one_div_pow, pow_mul']
    exact pow_le_pow_left₀ (by positivity)
      ((inv_gap_le_gapInv hsc).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)) 2
  have ha_le : 1024 * (Fintype.card VReg + 1 : ℝ) / ((c : ℝ) - (s : ℝ)) ^ 2 ≤
      (2 : ℝ) ^ (10 + lV + 2 * lG) := by
    rw [div_eq_mul_one_div, pow_add, pow_add, show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num]
    gcongr
  have hb_le : 1024 / ((c : ℝ) - (s : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (10 + 2 * lG) := by
    rw [div_eq_mul_one_div, pow_add, show (1024 : ℝ) = (2 : ℝ) ^ 10 by norm_num]
    gcongr
  have hc1 : Nat.ceil (5 * Real.log (1024 * (Fintype.card VReg + 1 : ℝ) /
      ((c : ℝ) - (s : ℝ)) ^ 2)) ≤ 5 * (10 + lV + 2 * lG) := by
    refine Nat.ceil_le.mpr ?_
    have hlog := Real.log_le_of_le_two_pow (by positivity) ha_le
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hlog ⊢
    linarith
  have hc2 : Nat.ceil (4 * Real.log (1024 / ((c : ℝ) - (s : ℝ)) ^ 2)) ≤ 4 * (10 + 2 * lG) := by
    refine Nat.ceil_le.mpr ?_
    have hlog := Real.log_le_of_le_two_pow (by positivity) hb_le
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hlog ⊢
    linarith
  change Nat.ceil _ + Nat.ceil _ + 7 ≤ 5 * lV + 18 * lG + 97
  omega

/-- The computable round horizon `qip3FpRounds` scales as
`O(log (|VReg| * |MReg|²) / (c - s)⁴)` for `0 < c - s ≤ 1`. -/
theorem qip3FpRounds_le (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    [Nonempty VReg] [Nonempty MReg] {c s : ℚ} (hsc : s < c) (hg1 : c - s ≤ 1) :
    (qip3FpRounds VReg MReg c s : ℝ) ≤
      67108864 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) /
        ((c : ℝ) - (s : ℝ)) ^ 4 + 1 := by
  have hg0 : 0 < (c : ℝ) - (s : ℝ) := by exact_mod_cast sub_pos.mpr hsc
  have hv : (1 : ℝ) ≤ Fintype.card VReg := by exact_mod_cast Fintype.card_pos (α := VReg)
  have hm : (1 : ℝ) ≤ Fintype.card MReg := by exact_mod_cast Fintype.card_pos (α := MReg)
  have hlog0 : 0 ≤ Real.log (Fintype.card VReg * Fintype.card MReg ^ 2 : ℝ) :=
    Real.log_nonneg (by nlinarith)
  have hcl : (Nat.clog 2 (Fintype.card VReg * Fintype.card MReg ^ 2) : ℝ) ≤
      4 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2 : ℝ) := by
    have h := clog_two_le_four_mul_log
      (Nat.mul_pos (Fintype.card_pos (α := VReg)) (pow_pos (Fintype.card_pos (α := MReg)) 2))
    simpa [Nat.cast_mul, Nat.cast_pow] using h
  have hg4 : (qip3FpGapInv c s : ℝ) ^ 4 ≤ (2 / ((c : ℝ) - (s : ℝ))) ^ 4 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) (gapInv_le_two_div_gap hsc hg1) 4
  have hmul : (1048576 : ℝ) * (Nat.clog 2 (Fintype.card VReg * Fintype.card MReg ^ 2) : ℝ) *
      (qip3FpGapInv c s : ℝ) ^ 4 ≤
      1048576 * (4 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2 : ℝ)) *
        (2 / ((c : ℝ) - (s : ℝ))) ^ 4 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hcl (by norm_num)) hg4 (by positivity) (by positivity)
  have hrhs : 1048576 * (4 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2 : ℝ)) *
      (2 / ((c : ℝ) - (s : ℝ))) ^ 4 =
      67108864 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) /
        ((c : ℝ) - (s : ℝ)) ^ 4 := by
    field_simp [hg0.ne']
    ring
  simp only [qip3FpRounds, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  linarith

private theorem qip3FpRadius_le (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    [Nonempty VReg] [Nonempty MReg] {c s : ℚ} (hsc : s < c) (hg1 : c - s ≤ 1) :
    (qip3FpRadius VReg MReg c s : ℝ) ≤
      32768 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) /
        ((c : ℝ) - (s : ℝ)) ^ 2 + 2 := by
  have hg0 : 0 < (c : ℝ) - (s : ℝ) := by exact_mod_cast sub_pos.mpr hsc
  have hg1R : (c : ℝ) - (s : ℝ) ≤ 1 := by exact_mod_cast hg1
  have hmul := mul_le_mul_of_nonneg_left (qip3FpRounds_le VReg MReg hsc hg1)
    (by positivity : 0 ≤ ((c : ℝ) - (s : ℝ)) ^ 2 / 2048)
  have heq : ((c : ℝ) - (s : ℝ)) ^ 2 / 2048 *
      (67108864 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) /
        ((c : ℝ) - (s : ℝ)) ^ 4 + 1) =
      32768 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) /
        ((c : ℝ) - (s : ℝ)) ^ 2 + ((c : ℝ) - (s : ℝ)) ^ 2 / 2048 := by
    field_simp [hg0.ne']
    ring
  have hsq : ((c : ℝ) - (s : ℝ)) ^ 2 ≤ 1 := by nlinarith
  linarith [(qip3FpRadius_bounds VReg MReg c s).2]

/-- The computable Taylor truncation order `qip3FpExpOrder` scales as
`O(log (|VReg| * |MReg|²) / (c - s)² + log (1 / (c - s)))` for `0 < c - s ≤ 1`. -/
theorem qip3FpExpOrder_le (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    [Nonempty VReg] [Nonempty MReg] {c s : ℚ} (hsc : s < c) (hg1 : c - s ≤ 1) :
    (qip3FpExpOrder VReg MReg c s : ℝ) ≤
      262144 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) /
        ((c : ℝ) - (s : ℝ)) ^ 2 + 8 * Real.log (1 / ((c : ℝ) - (s : ℝ))) + 58 := by
  have hR := qip3FpRadius_le VReg MReg hsc hg1
  have hG := clog_two_gapInv_le hsc hg1
  have hcast : (qip3FpExpOrder VReg MReg c s : ℝ) =
      8 * (qip3FpRadius VReg MReg c s : ℝ) +
        4 * (Nat.clog 2 (qip3FpGapInv c s) : ℝ) + 30 := by
    simp only [qip3FpExpOrder, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hmul : 8 * (32768 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) /
      ((c : ℝ) - (s : ℝ)) ^ 2) =
      262144 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) /
        ((c : ℝ) - (s : ℝ)) ^ 2 := by ring
  linarith

/-- The computable Newton–Schulz iteration count `qip3FpSignIters` scales as
`O(log (|VReg| + 1) + log (1 / (c - s)))` for `0 < c - s ≤ 1`. -/
theorem qip3FpSignIters_le (VReg : Type*) [Fintype VReg] {c s : ℚ}
    (hsc : s < c) (hg1 : c - s ≤ 1) :
    (qip3FpSignIters VReg c s : ℝ) ≤
      20 * Real.log (Fintype.card VReg + 1 : ℝ) +
        36 * Real.log (1 / ((c : ℝ) - (s : ℝ))) + 151 := by
  have hV : (Nat.clog 2 (Fintype.card VReg + 1) : ℝ) ≤
      4 * Real.log (Fintype.card VReg + 1 : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      clog_two_le_four_mul_log (Nat.succ_pos (Fintype.card VReg))
  have hG := clog_two_gapInv_le hsc hg1
  have hcast : (qip3FpSignIters VReg c s : ℝ) =
      5 * (Nat.clog 2 (Fintype.card VReg + 1) : ℝ) +
        18 * (Nat.clog 2 (qip3FpGapInv c s) : ℝ) + 97 := by
    simp [qip3FpSignIters]
  linarith

/-- Explicit polynomial precision bound: `qip3FpPrecision` scales as
`O(log (|VReg| * |MReg|²) / (c - s)² + log (1 / (c - s)))` for `0 < c - s ≤ 1`. -/
theorem qip3FpPrecision_le (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    [Nonempty VReg] [Nonempty MReg] {c s : ℚ} (hsc : s < c) (hg1 : c - s ≤ 1) :
    (qip3FpPrecision VReg MReg c s : ℝ) ≤
      524292 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) /
        ((c : ℝ) - (s : ℝ)) ^ 2 + 112 * Real.log (1 / ((c : ℝ) - (s : ℝ))) + 493 := by
  have hg0 : 0 < (c : ℝ) - (s : ℝ) := by exact_mod_cast sub_pos.mpr hsc
  have hg1R : (c : ℝ) - (s : ℝ) ≤ 1 := by exact_mod_cast hg1
  have hsq : ((c : ℝ) - (s : ℝ)) ^ 2 ≤ 1 := by nlinarith
  have hv1 : (1 : ℝ) ≤ Fintype.card VReg := by exact_mod_cast Fintype.card_pos (α := VReg)
  have hm1 : (1 : ℝ) ≤ Fintype.card MReg := by exact_mod_cast Fintype.card_pos (α := MReg)
  have hL0 : 0 ≤ Real.log (Fintype.card VReg * Fintype.card MReg ^ 2 : ℝ) :=
    Real.log_nonneg (by nlinarith)
  have hL_le : Real.log (Fintype.card VReg * Fintype.card MReg ^ 2 : ℝ) ≤
      Real.log (Fintype.card VReg * Fintype.card MReg ^ 2 : ℝ) / ((c : ℝ) - (s : ℝ)) ^ 2 :=
    (le_div_iff₀ (sq_pos_of_pos hg0)).mpr (by nlinarith)
  have hlogG0 : 0 ≤ Real.log (1 / ((c : ℝ) - (s : ℝ))) :=
    Real.log_nonneg ((one_le_div hg0).mpr hg1R)
  have hlBits : (Nat.clog 2 (Fintype.card VReg * Fintype.card MReg ^ 2) : ℝ) ≤
      4 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2 : ℝ) := by
    have h := clog_two_le_four_mul_log
      (Nat.mul_pos (Fintype.card_pos (α := VReg)) (pow_pos (Fintype.card_pos (α := MReg)) 2))
    simpa [Nat.cast_mul, Nat.cast_pow] using h
  have hlVM : (Nat.clog 2 (Fintype.card VReg * Fintype.card MReg + 1) : ℝ) ≤
      4 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2 : ℝ) + 1 := by
    have h1 : 1 ≤ Fintype.card VReg * Fintype.card MReg :=
      Nat.mul_pos Fintype.card_pos Fintype.card_pos
    have h2 : Fintype.card VReg * Fintype.card MReg ≤
        Fintype.card VReg * Fintype.card MReg ^ 2 := by
      rw [sq, ← mul_assoc]
      exact Nat.le_mul_of_pos_right _ Fintype.card_pos
    have hvm : Fintype.card VReg * Fintype.card MReg + 1 ≤
        2 * (Fintype.card VReg * Fintype.card MReg ^ 2) := by omega
    have hcl : Nat.clog 2 (Fintype.card VReg * Fintype.card MReg + 1) ≤
        Nat.clog 2 (Fintype.card VReg * Fintype.card MReg ^ 2) + 1 := by
      refine (Nat.clog_mono_right 2 hvm).trans ?_
      rw [Nat.clog_le_iff_le_pow one_lt_two, pow_succ' 2]
      exact Nat.mul_le_mul_left 2 (Nat.le_pow_clog one_lt_two _)
    have hclR : (Nat.clog 2 (Fintype.card VReg * Fintype.card MReg + 1) : ℝ) ≤
        (Nat.clog 2 (Fintype.card VReg * Fintype.card MReg ^ 2) : ℝ) + 1 := by exact_mod_cast hcl
    linarith
  have hlV : (Nat.clog 2 (Fintype.card VReg + 1) : ℝ) ≤
      4 * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2 : ℝ) + 1 := by
    have hle : (Nat.clog 2 (Fintype.card VReg + 1) : ℝ) ≤
        (Nat.clog 2 (Fintype.card VReg * Fintype.card MReg + 1) : ℝ) := by
      exact_mod_cast Nat.clog_mono_right 2
        (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ Fintype.card_pos) 1)
    linarith
  have hlG := clog_two_gapInv_le hsc hg1
  have hR := qip3FpRadius_le VReg MReg hsc hg1
  have hK := qip3FpExpOrder_le VReg MReg hsc hg1
  have hclogK : (Nat.clog 2 (qip3FpExpOrder VReg MReg c s +
      4 * qip3FpRadius VReg MReg c s + 1) : ℝ) ≤
      (qip3FpExpOrder VReg MReg c s : ℝ) + 4 * (qip3FpRadius VReg MReg c s : ℝ) + 1 := by
    exact_mod_cast (Nat.clog_le_iff_le_pow one_lt_two).mpr Nat.lt_two_pow_self.le
  set D : ℝ := Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) / ((c : ℝ) - (s : ℝ)) ^ 2
  have hD (k : ℝ) : k * Real.log (Fintype.card VReg * Fintype.card MReg ^ 2) /
      ((c : ℝ) - (s : ℝ)) ^ 2 = k * D := by
    dsimp only [D]
    ring
  rw [hD 32768] at hR
  rw [hD 262144] at hK
  rw [hD 524292]
  dsimp only [qip3FpPrecision, qip3FpShrinkBits, qip3FpSignIters]
  simp only [Nat.cast_max, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, max_le_iff]
  refine ⟨by linarith, by linarith, by linarith⟩

/-- Exponential-precision sufficiency bounds satisfied by `qip3FpPrecision`. -/
theorem qip3FpPrecision_exp_bounds (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    {c s : ℚ} (hsc : s < c) :
    let p := qip3FpPrecision VReg MReg c s
    let T := qip3FpRounds VReg MReg c s
    let R := qip3FpRadius VReg MReg c s
    let K := qip3FpExpOrder VReg MReg c s
    let δV : ℝ := 2 * (Fintype.card VReg * Fintype.card MReg : ℝ) / (2 : ℝ) ^ p
    let ηT : ℝ := (((c : ℝ) - (s : ℝ)) ^ 2 / 6144) *
      Real.exp (-(((c : ℝ) - (s : ℝ)) ^ 2 / 2048 * T))
    δV ≤ 1 ∧ ((K : ℝ) + 6 * (R : ℝ) + 1) * δV ≤ 1 ∧
      ((K : ℝ) + 6 * (R : ℝ) + 1) * δV * Real.exp ((R : ℝ) + 1) ≤ ηT / 2 ∧
      Real.exp ((R : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * R + 2) := by
  intro p T R K δV ηT
  set lVM := Nat.clog 2 (Fintype.card VReg * Fintype.card MReg + 1)
  set lG := Nat.clog 2 (qip3FpGapInv c s)
  set bEta := 14 + 2 * lG + 2 * R
  have hg0 : 0 < (c : ℝ) - (s : ℝ) := by exact_mod_cast sub_pos.mpr hsc
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hp2 : bEta + 2 * R + lVM + Nat.clog 2 (K + 4 * R + 1) + 4 ≤ p :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hdVM : (Fintype.card VReg * Fintype.card MReg : ℝ) ≤ (2 : ℝ) ^ lVM := by
    exact_mod_cast (Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _)
  have hK4R : (K : ℝ) + 6 * (R : ℝ) + 1 ≤ 2 * (2 : ℝ) ^ Nat.clog 2 (K + 4 * R + 1) := by
    have h1 : (K : ℝ) + 6 * (R : ℝ) + 1 ≤ 2 * ((K + 4 * R + 1 : ℕ) : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith
    have h2 : ((K + 4 * R + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (K + 4 * R + 1) := by
      exact_mod_cast Nat.le_pow_clog one_lt_two _
    linarith
  have hexpR1 : Real.exp ((R : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * R + 2) := by
    have h1 : Real.exp ((R + 1 : ℕ) : ℝ) ≤ (4 : ℝ) ^ (R + 1) := by
      rw [show ((R + 1 : ℕ) : ℝ) = ((R + 1 : ℕ) : ℝ) * 1 by ring, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (Real.exp_pos 1).le
        (Real.exp_one_lt_three.le.trans (by norm_num)) (R + 1)
    have h4 : (4 : ℝ) ^ (R + 1) = (2 : ℝ) ^ (2 * R + 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      congr 1
    simpa [Nat.cast_add, Nat.cast_one] using h1.trans_eq h4
  have hinv_bEta : ((2 : ℝ) ^ bEta)⁻¹ ≤ ηT / 2 := by
    have h := expTol_inv_le_two_pow VReg MReg hsc
    have hη0 : 0 < ηT := mul_pos (by positivity) (Real.exp_pos _)
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right h (half_pos hη0).le
    rwa [show 2 / ηT * (ηT / 2) = 1 by field_simp [hη0.ne'], mul_comm] at hmul
  have hpow {a b : ℕ} (hab : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ one_le_two hab
  refine ⟨?_, ?_, ?_, hexpR1⟩
  · rw [div_le_one h2p]
    exact (show 2 * (Fintype.card VReg * Fintype.card MReg : ℝ) ≤ (2 : ℝ) ^ (lVM + 1) by
      rw [pow_succ']
      linarith).trans (hpow (by omega))
  · rw [mul_div_assoc', div_le_one h2p]
    have h1 : ((K : ℝ) + 6 * (R : ℝ) + 1) * (2 * (Fintype.card VReg * Fintype.card MReg : ℝ)) ≤
        (2 * (2 : ℝ) ^ Nat.clog 2 (K + 4 * R + 1)) * (2 * (2 : ℝ) ^ lVM) := by gcongr
    refine h1.trans (le_trans (le_of_eq ?_) (hpow (by omega :
      Nat.clog 2 (K + 4 * R + 1) + lVM + 2 ≤ p)))
    rw [pow_add, pow_add]
    ring
  · refine le_trans ?_ hinv_bEta
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ h2p,
      show ((2 : ℝ) ^ bEta)⁻¹ * (2 : ℝ) ^ p = (2 : ℝ) ^ p / (2 : ℝ) ^ bEta by ring,
      le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ bEta)]
    have h1 : ((K : ℝ) + 6 * (R : ℝ) + 1) * (2 * (Fintype.card VReg * Fintype.card MReg : ℝ)) *
        Real.exp ((R : ℝ) + 1) * (2 : ℝ) ^ bEta ≤
        (2 * (2 : ℝ) ^ Nat.clog 2 (K + 4 * R + 1)) * (2 * (2 : ℝ) ^ lVM) *
          (2 : ℝ) ^ (2 * R + 2) * (2 : ℝ) ^ bEta := by gcongr
    refine h1.trans (le_trans (le_of_eq ?_) (hpow (by omega :
      bEta + 2 * R + lVM + Nat.clog 2 (K + 4 * R + 1) + 4 ≤ p)))
    simp only [pow_add]
    ring

private theorem inv_two_pow_clog_gapInv_sq {c s : ℚ} (hsc : s < c) :
    ((2 : ℝ) ^ (2 * Nat.clog 2 (qip3FpGapInv c s)))⁻¹ ≤ ((c : ℝ) - (s : ℝ)) ^ 2 := by
  have hg0 : 0 < (c : ℝ) - (s : ℝ) := by exact_mod_cast sub_pos.mpr hsc
  have h1 : 1 / ((c : ℝ) - (s : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (2 * Nat.clog 2 (qip3FpGapInv c s)) := by
    rw [← _root_.one_div_pow, pow_mul']
    exact pow_le_pow_left₀ (by positivity)
      ((inv_gap_le_gapInv hsc).trans (by exact_mod_cast Nat.le_pow_clog one_lt_two _)) 2
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right h1 (sq_pos_of_pos hg0).le
  rwa [one_div_mul_cancel (sq_pos_of_pos hg0).ne', mul_comm] at hmul

/-- Matrix-sign and contraction precision sufficiency bounds satisfied by `qip3FpPrecision`. -/
theorem qip3FpPrecision_sign_bounds (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    {c s : ℚ} (hsc : s < c) :
    let p := qip3FpPrecision VReg MReg c s
    let m' := qip3FpSignIters VReg c s
    let sShr := qip3FpShrinkBits c s
    2 * (Fintype.card VReg : ℝ) / (2 : ℝ) ^ p ≤ ((2 : ℝ) ^ sShr)⁻¹ / 4 ∧
      2 * (5 : ℝ) ^ m' *
        (12 * (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2 / (2 : ℝ) ^ p) ≤
        ((2 : ℝ) ^ sShr)⁻¹ / 4 ∧
      ((2 : ℝ) ^ sShr)⁻¹ ≤ ((c : ℝ) - (s : ℝ)) ^ 2 / 4096 := by
  intro p m' sShr
  set lBits := Nat.clog 2 (Fintype.card VReg * Fintype.card MReg ^ 2)
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hp1 : 3 * m' + lBits + sShr + 7 ≤ p := le_max_left _ _
  have hdBits : (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2 ≤ (2 : ℝ) ^ lBits := by
    exact_mod_cast Nat.le_pow_clog one_lt_two (Fintype.card VReg * Fintype.card MReg ^ 2)
  have hlV : Nat.clog 2 (Fintype.card VReg + 1) ≤ 3 * m' := by
    change _ ≤ 3 * qip3FpSignIters VReg c s
    unfold qip3FpSignIters
    omega
  have hdV_le : (Fintype.card VReg : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (Fintype.card VReg + 1) := by
    exact_mod_cast (Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _)
  have hpow {a b : ℕ} (hab : a ≤ b) : (2 : ℝ) ^ a ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ one_le_two hab
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_iff₀ h2p,
      show ((2 : ℝ) ^ sShr)⁻¹ / 4 * (2 : ℝ) ^ p = (2 : ℝ) ^ p / ((2 : ℝ) ^ sShr * 4) by ring,
      le_div_iff₀ (by positivity)]
    exact (show 2 * (Fintype.card VReg : ℝ) * ((2 : ℝ) ^ sShr * 4) ≤
      (2 : ℝ) ^ (Nat.clog 2 (Fintype.card VReg + 1) + sShr + 3) by
        rw [pow_add, pow_add]
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) sShr]).trans (hpow (by omega))
  · rw [mul_div_assoc', div_le_iff₀ h2p,
      show ((2 : ℝ) ^ sShr)⁻¹ / 4 * (2 : ℝ) ^ p = (2 : ℝ) ^ p / ((2 : ℝ) ^ sShr * 4) by ring,
      le_div_iff₀ (by positivity)]
    have h5 : (5 : ℝ) ^ m' ≤ (2 : ℝ) ^ (3 * m') := by
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) (by norm_num : (5 : ℝ) ≤ (2 : ℝ) ^ 3) m'
    have hm := mul_le_mul h5 hdBits (by positivity) (by positivity)
    have hpe : (2 : ℝ) ^ (3 * m' + lBits + sShr + 7) =
        (2 : ℝ) ^ 7 * (2 : ℝ) ^ (3 * m') * (2 : ℝ) ^ lBits * (2 : ℝ) ^ sShr := by
      simp only [pow_add]
      ring
    have hlhs : 2 * (5 : ℝ) ^ m' *
        (12 * (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2) * ((2 : ℝ) ^ sShr * 4) =
        96 * ((5 : ℝ) ^ m' * ((Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2)) *
          (2 : ℝ) ^ sShr := by ring
    exact (show 2 * (5 : ℝ) ^ m' *
      (12 * (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ^ 2) * ((2 : ℝ) ^ sShr * 4) ≤
      (2 : ℝ) ^ (3 * m' + lBits + sShr + 7) by
        rw [hlhs, hpe]
        nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) sShr,
          show (0 : ℝ) ≤ (2 : ℝ) ^ (3 * m') * (2 : ℝ) ^ lBits by positivity]).trans (hpow hp1)
  · simp only [sShr, qip3FpShrinkBits, pow_add, mul_inv]
    rw [show ((2 : ℝ) ^ 12)⁻¹ = 1 / 4096 by norm_num, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (inv_two_pow_clog_gapInv_sq hsc) (by norm_num)

/-- Scalar readout precision sufficiency bound satisfied by `qip3FpPrecision`. -/
theorem qip3FpPrecision_readout_bounds (VReg MReg : Type*) [Fintype VReg] [Fintype MReg]
    {c s : ℚ} (hsc : s < c) :
    let p := qip3FpPrecision VReg MReg c s
    (26 * ((Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ)) ^ 2 + 1) / (2 : ℝ) ^ p ≤
      ((c : ℝ) - (s : ℝ)) ^ 2 / 256 := by
  intro p
  set lVM := Nat.clog 2 (Fintype.card VReg * Fintype.card MReg + 1)
  set lG := Nat.clog 2 (qip3FpGapInv c s)
  have h2p : (0 : ℝ) < (2 : ℝ) ^ p := by positivity
  have hp3 : 2 * lVM + 2 * lG + 13 ≤ p := (le_max_right _ _).trans (le_max_right _ _)
  have hdVM : (Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ) ≤ (2 : ℝ) ^ lVM := by
    exact_mod_cast (Nat.le_succ _).trans (Nat.le_pow_clog one_lt_two _)
  have h1 : (26 * ((Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ)) ^ 2 + 1) / (2 : ℝ) ^ p ≤
      ((2 : ℝ) ^ (8 + 2 * lG))⁻¹ := by
    rw [div_le_iff₀ h2p,
      show ((2 : ℝ) ^ (8 + 2 * lG))⁻¹ * (2 : ℝ) ^ p = (2 : ℝ) ^ p / (2 : ℝ) ^ (8 + 2 * lG) by ring,
      le_div_iff₀ (by positivity)]
    have hsq : ((Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ)) ^ 2 ≤ (2 : ℝ) ^ (2 * lVM) := by
      rw [pow_mul']
      exact pow_le_pow_left₀ (by positivity) hdVM 2
    have hnum : 26 * ((Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ)) ^ 2 + 1 ≤
        (2 : ℝ) ^ (2 * lVM + 5) := by
      rw [pow_add]
      have h19 : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * lVM) := one_le_pow₀ one_le_two
      linarith [show (2 : ℝ) ^ 5 = 32 by norm_num]
    have hprod : (26 * ((Fintype.card VReg : ℝ) * (Fintype.card MReg : ℝ)) ^ 2 + 1) *
        (2 : ℝ) ^ (8 + 2 * lG) ≤ (2 : ℝ) ^ (2 * lVM + 2 * lG + 13) := by
      have hexp : (2 : ℝ) ^ (2 * lVM + 2 * lG + 13) =
          (2 : ℝ) ^ (2 * lVM + 5) * (2 : ℝ) ^ (8 + 2 * lG) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hexp]
      exact mul_le_mul_of_nonneg_right hnum (by positivity)
    exact hprod.trans (pow_le_pow_right₀ one_le_two hp3)
  refine h1.trans ?_
  rw [pow_add, mul_inv, show ((2 : ℝ) ^ 8)⁻¹ = 1 / 256 by norm_num, one_div_mul_eq_div]
  exact div_le_div_of_nonneg_right (inv_two_pow_clog_gapInv_sq hsc) (by norm_num)

end Cslib.Quantum
