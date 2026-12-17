/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import CslibFrontier.Foundations.Analysis.Normed.Ring.PowSub
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Exponential Positivity, Reindexing, and the Lie–Trotter Product Formula

Positive semidefiniteness of `NormedSpace.exp` for Hermitian complex matrices, compatibility of
`NormedSpace.exp` with `Matrix.reindex`, the Lie–Trotter matrix product formula
[Forrester and Thompson, Section 2.2, equation (2.8)][ForresterThompson2014], and the exponential
of a square-zero matrix.

## Main results

* `Matrix.IsHermitian.posSemidef_exp`: positive semidefiniteness of `NormedSpace.exp H` for
  Hermitian complex `H`.
* `Matrix.reindex_exp`: `reindex e e (NormedSpace.exp M) = NormedSpace.exp (reindex e e M)`.
* `Matrix.tendsto_lieTrotter`: the Lie–Trotter matrix product formula
  `(exp ((m : ℝ)⁻¹ • A) * exp ((m : ℝ)⁻¹ • B)) ^ m → exp (A + B)` as `m → ∞`
  [ForresterThompson2014, Section 2.2, equation (2.8)].
* `Matrix.exp_eq_one_add_of_mul_self_eq_zero`: `exp N = 1 + N` for a real `N` with `N * N = 0`.

## References

* [P. J. Forrester, C. J. Thompson, *The Golden–Thompson inequality — historical aspects and
  random matrix applications*][ForresterThompson2014]
-/

public section

namespace Matrix

open Finset Filter Topology
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The matrix exponential of a Hermitian complex matrix is positive semidefinite. -/
theorem IsHermitian.posSemidef_exp {H : Matrix ι ι ℂ} (hH : H.IsHermitian) :
    (NormedSpace.exp H).PosSemidef :=
  nonneg_iff_posSemidef.mp hH.isSelfAdjoint.exp_nonneg

/-- Reindexing a square complex matrix commutes with `NormedSpace.exp`. -/
theorem reindex_exp {κ : Type*} [Fintype κ] [DecidableEq κ]
    (e : ι ≃ κ) (M : Matrix ι ι ℂ) :
    reindex e e (NormedSpace.exp M) = NormedSpace.exp (reindex e e M) :=
  NormedSpace.map_exp_of_mem_ball (𝕂 := ℂ) (reindexAlgEquiv ℂ ℂ e)
    (continuous_id.matrix_reindex e e) M
    ((NormedSpace.expSeries_radius_eq_top ℂ (Matrix ι ι ℂ)).symm ▸ edist_lt_top _ _)

/-! ### Lie–Trotter matrix product formula -/

private theorem l2_opNorm_exp_le (W : Matrix ι ι ℂ) :
    ‖NormedSpace.exp W‖ ≤ Real.exp ‖W‖ := by
  have hpow (n : ℕ) : ‖W ^ n‖ ≤ ‖W‖ ^ n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simpa using (IsStarProjection.one (R := Matrix ι ι ℂ)).norm_le
    · exact norm_pow_le' W hn
  have hsumm := NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) W
  rw [NormedSpace.exp_eq_tsum ℂ, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
  refine (norm_tsum_le_tsum_norm hsumm).trans
    ((Summable.tsum_le_tsum (fun n => ?_) hsumm (Real.summable_pow_div_factorial ‖W‖)).trans_eq ?_)
  · simp only [norm_smul, norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_comm (‖W‖ ^ n)]
    gcongr
    exact hpow n
  · exact tsum_congr fun n => by rw [smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- Second-order exponential remainder bound under a norm bound `‖X‖ ≤ b ≤ B`. -/
private theorem l2_opNorm_exp_sub_one_sub_le_of_le {X : Matrix ι ι ℂ} {b B : ℝ}
    (hX : ‖X‖ ≤ b) (hbB : b ≤ B) :
    ‖NormedSpace.exp X - (1 + X)‖ ≤ b ^ 2 * Real.exp B := by
  have hsum : HasSum (fun n : ℕ => (((n.factorial : ℝ)⁻¹ : ℂ) • X ^ n)) (NormedSpace.exp X) := by
    rw [NormedSpace.exp_eq_tsum ℂ]
    convert (NormedSpace.expSeries_summable' (𝕂 := ℂ) X).hasSum using 1
  rw [← hasSum_nat_add_iff' (k := 2)] at hsum
  have hsplit : (∑ i ∈ range 2, (((i.factorial : ℝ)⁻¹ : ℂ) • X ^ i)) = 1 + X := by
    simp [sum_range_succ]
  rw [hsplit] at hsum
  have hterm (k : ℕ) :
      ‖(((Nat.factorial (k + 2) : ℝ)⁻¹ : ℂ) • X ^ (k + 2))‖ ≤
        ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ)) := by
    have hinv : ((k + 2).factorial : ℝ)⁻¹ ≤ (k.factorial : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.factorial_le (Nat.le_add_right k 2))
    calc ‖((((k + 2).factorial : ℝ)⁻¹ : ℂ) • X ^ (k + 2))‖
        = ((k + 2).factorial : ℝ)⁻¹ * ‖X ^ (k + 2)‖ := by simp [norm_smul, norm_inv]
      _ ≤ (k.factorial : ℝ)⁻¹ * ‖X‖ ^ (k + 2) := by
          gcongr; exact norm_pow_le' X (Nat.succ_pos _)
      _ = ‖X‖ ^ 2 * (‖X‖ ^ k / (k.factorial : ℝ)) := by rw [pow_add, div_eq_mul_inv]; ring
  have hmaj := (Real.summable_pow_div_factorial ‖X‖).mul_left (‖X‖ ^ 2)
  have hns : Summable fun k : ℕ => ‖((((k + 2).factorial : ℝ)⁻¹ : ℂ) • X ^ (k + 2))‖ :=
    .of_nonneg_of_le (fun _ => norm_nonneg _) hterm hmaj
  have hle := norm_tsum_le_tsum_norm hns
  rw [hsum.tsum_eq] at hle
  have hraw : ‖NormedSpace.exp X - (1 + X)‖ ≤ ‖X‖ ^ 2 * Real.exp ‖X‖ :=
    hle.trans <| (hns.tsum_le_tsum hterm hmaj).trans_eq <| by
      rw [tsum_mul_left, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
      exact congrArg (‖X‖ ^ 2 * ·)
        (tsum_congr fun k => by rw [smul_eq_mul, div_eq_mul_inv, mul_comm])
  have hb : 0 ≤ b := (norm_nonneg X).trans hX
  exact hraw.trans (mul_le_mul (pow_le_pow_left₀ (norm_nonneg X) hX 2)
    (Real.exp_le_exp.mpr (hX.trans hbB)) (Real.exp_pos _).le (sq_nonneg b))

/-- Single-step Lie–Trotter error bound: for `‖Am‖, ‖Bm‖ ≤ M / m` with `1 ≤ M` and `1 ≤ m`,
`‖exp Am * exp Bm - exp (Am + Bm)‖ ≤ (2 * M + 6) * M ^ 2 * exp (2 * M) / m ^ 2`. -/
private theorem l2_opNorm_exp_mul_exp_sub_exp_add_le {Am Bm : Matrix ι ι ℂ} {M : ℝ} {m : ℕ}
    (hM : 1 ≤ M) (hm : 1 ≤ m) (hAm : ‖Am‖ ≤ M / m) (hBm : ‖Bm‖ ≤ M / m) :
    ‖NormedSpace.exp Am * NormedSpace.exp Bm - NormedSpace.exp (Am + Bm)‖ ≤
      (2 * M + 6) * M ^ 2 * Real.exp (2 * M) / m ^ 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hMm : M / m ≤ M := div_le_self (by linarith) hm1
  have hABm : ‖Am + Bm‖ ≤ 2 * M / m :=
    (norm_add_le _ _).trans ((add_le_add hAm hBm).trans_eq (by ring))
  let RX := NormedSpace.exp Am - (1 + Am)
  let RY := NormedSpace.exp Bm - (1 + Bm)
  let RZ := NormedSpace.exp (Am + Bm) - (1 + (Am + Bm))
  have hRX : ‖RX‖ ≤ (M / m) ^ 2 * Real.exp M := l2_opNorm_exp_sub_one_sub_le_of_le hAm hMm
  have hRY : ‖RY‖ ≤ (M / m) ^ 2 * Real.exp M := l2_opNorm_exp_sub_one_sub_le_of_le hBm hMm
  have hRZ : ‖RZ‖ ≤ (2 * M / m) ^ 2 * Real.exp (2 * M) :=
    l2_opNorm_exp_sub_one_sub_le_of_le hABm (div_le_self (by linarith) hm1)
  have hid : NormedSpace.exp Am * NormedSpace.exp Bm - NormedSpace.exp (Am + Bm) =
      (1 + Am) * RY + RX * NormedSpace.exp Bm + Am * Bm - RZ := by
    have hX : NormedSpace.exp Am = 1 + Am + RX := by simp [RX]
    have hY : NormedSpace.exp Bm = 1 + Bm + RY := by simp [RY]
    have hZ : NormedSpace.exp (Am + Bm) = 1 + (Am + Bm) + RZ := by simp [RZ]
    rw [hX, hY, hZ]
    noncomm_ring
  have h1_le : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := (IsStarProjection.one (R := Matrix ι ι ℂ)).norm_le
  have h1Am : ‖(1 : Matrix ι ι ℂ) + Am‖ ≤ 2 * M :=
    (norm_add_le _ _).trans
      ((add_le_add (h1_le.trans hM) (hAm.trans hMm)).trans_eq (two_mul M).symm)
  have h1 : ‖(1 + Am) * RY‖ ≤ 2 * M ^ 3 * Real.exp (2 * M) / m ^ 2 :=
    ((norm_mul_le _ _).trans (mul_le_mul h1Am hRY (norm_nonneg _) (by positivity))).trans <| by
      rw [show 2 * M * ((M / m) ^ 2 * Real.exp M) = 2 * M ^ 3 * Real.exp M / m ^ 2 by ring]
      gcongr; linarith
  have hY : ‖NormedSpace.exp Bm‖ ≤ Real.exp M :=
    (l2_opNorm_exp_le Bm).trans (Real.exp_le_exp.mpr (hBm.trans hMm))
  have h2 : ‖RX * NormedSpace.exp Bm‖ ≤ M ^ 2 * Real.exp (2 * M) / m ^ 2 :=
    ((norm_mul_le _ _).trans (mul_le_mul hRX hY (norm_nonneg _) (by positivity))).trans_eq <| by
      rw [mul_assoc, ← Real.exp_add, ← two_mul]; ring
  have h3 : ‖Am * Bm‖ ≤ M ^ 2 * Real.exp (2 * M) / m ^ 2 :=
    ((norm_mul_le _ _).trans (mul_le_mul hAm hBm (norm_nonneg _) (by positivity))).trans <| by
      rw [← sq, div_pow]
      exact div_le_div_of_nonneg_right
        (le_mul_of_one_le_right (sq_nonneg M) (Real.one_le_exp (by positivity))) (by positivity)
  have h4 : ‖RZ‖ ≤ 4 * M ^ 2 * Real.exp (2 * M) / m ^ 2 := hRZ.trans_eq (by ring)
  rw [hid]
  calc ‖(1 + Am) * RY + RX * NormedSpace.exp Bm + Am * Bm - RZ‖
      ≤ ‖(1 + Am) * RY‖ + ‖RX * NormedSpace.exp Bm‖ + ‖Am * Bm‖ + ‖RZ‖ :=
        (norm_sub_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
    _ ≤ 2 * M ^ 3 * Real.exp (2 * M) / m ^ 2 + M ^ 2 * Real.exp (2 * M) / m ^ 2 +
          M ^ 2 * Real.exp (2 * M) / m ^ 2 + 4 * M ^ 2 * Real.exp (2 * M) / m ^ 2 := by
        linarith
    _ = (2 * M + 6) * M ^ 2 * Real.exp (2 * M) / m ^ 2 := by ring

/-- **Lie–Trotter matrix product formula**
[Forrester and Thompson, Section 2.2, equation (2.8)][ForresterThompson2014]: for any square
complex matrices `A` and `B`, `(exp ((m : ℝ)⁻¹ • A) * exp ((m : ℝ)⁻¹ • B)) ^ m` converges to
`exp (A + B)` as `m → ∞`. -/
theorem tendsto_lieTrotter (A B : Matrix ι ι ℂ) :
    Tendsto (fun m : ℕ =>
      (NormedSpace.exp ((m : ℝ)⁻¹ • A) * NormedSpace.exp ((m : ℝ)⁻¹ • B)) ^ m)
      atTop (𝓝 (NormedSpace.exp (A + B))) := by
  let M : ℝ := ‖A‖ + ‖B‖ + 1
  have hM : 1 ≤ M := by dsimp only [M]; linarith [norm_nonneg A, norm_nonneg B]
  let Cstep : ℝ := (2 * M + 6) * M ^ 2 * Real.exp (2 * M)
  let C : ℝ := Real.exp (2 * M) * Cstep
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' (a := fun m : ℕ => C / m)
    ((eventually_ge_atTop 1).mono fun m hm1 => ?_)
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
  let Am : Matrix ι ι ℂ := (m : ℝ)⁻¹ • A
  let Bm : Matrix ι ι ℂ := (m : ℝ)⁻¹ • B
  have hscale {W : Matrix ι ι ℂ} (hW : ‖W‖ ≤ M) : ‖(m : ℝ)⁻¹ • W‖ ≤ M / m := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hm_pos.le), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right hW hm_pos.le
  have hAm : ‖Am‖ ≤ M / m := hscale (by dsimp only [M]; linarith [norm_nonneg B])
  have hBm : ‖Bm‖ ≤ M / m := hscale (by dsimp only [M]; linarith [norm_nonneg A])
  let X := NormedSpace.exp Am
  let Y := NormedSpace.exp Bm
  let Z := NormedSpace.exp (Am + Bm)
  let r : ℝ := Real.exp (-(2 * M / m))
  have hcontr {W : Matrix ι ι ℂ} (hW : ‖W‖ ≤ Real.exp (2 * M / m)) : ‖r • W‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact (mul_le_mul_of_nonneg_left hW (Real.exp_nonneg _)).trans_eq (by simp [← Real.exp_add])
  have hXY : ‖X * Y‖ ≤ Real.exp (2 * M / m) :=
    ((norm_mul_le _ _).trans (mul_le_mul
      ((l2_opNorm_exp_le Am).trans (Real.exp_le_exp.mpr hAm))
      ((l2_opNorm_exp_le Bm).trans (Real.exp_le_exp.mpr hBm))
      (norm_nonneg _) (Real.exp_nonneg _))).trans_eq (by rw [← Real.exp_add]; ring_nf)
  have hZ : ‖Z‖ ≤ Real.exp (2 * M / m) :=
    (l2_opNorm_exp_le _).trans (Real.exp_le_exp.mpr
      ((norm_add_le _ _).trans ((add_le_add hAm hBm).trans_eq (by ring))))
  have hpow := norm_pow_sub_pow_le_of_norm_le_one (hcontr hXY) (hcontr hZ) m
  have hr_pow : r ^ m = Real.exp (-(2 * M)) := by
    simp only [r, ← Real.exp_natCast_mul]; congr 1; field_simp [hm_pos.ne']
  rw [smul_pow, smul_pow, ← smul_sub, ← smul_sub, norm_smul, norm_smul,
    Real.norm_of_nonneg (pow_nonneg (Real.exp_nonneg _) m),
    Real.norm_of_nonneg (Real.exp_nonneg _), hr_pow] at hpow
  have hZm : Z ^ m = NormedSpace.exp (A + B) := by
    simp only [Z, Am, Bm, ← smul_add, ← Matrix.exp_nsmul, ← Nat.cast_smul_eq_nsmul ℝ m,
      smul_smul, mul_inv_cancel₀ hm_pos.ne', one_smul]
  have hstep := l2_opNorm_exp_mul_exp_sub_exp_add_le hM hm1 hAm hBm
  have hr1 : r ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  rw [norm_norm, ← hZm]
  calc ‖(X * Y) ^ m - Z ^ m‖
      = Real.exp (2 * M) * (Real.exp (-(2 * M)) * ‖(X * Y) ^ m - Z ^ m‖) := by
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (2 * M) * (m * (1 * (Cstep / m ^ 2))) :=
        (mul_le_mul_of_nonneg_left hpow (Real.exp_nonneg _)).trans (by gcongr)
    _ = C / m := by dsimp only [C]; field_simp [hm_pos.ne']

end Matrix

/-! ### Square-zero matrices -/

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The exponential of a square-zero matrix.** If `N * N = 0`, the exponential series stops after
two terms: `exp N = 1 + N`. -/
theorem exp_eq_one_add_of_mul_self_eq_zero {N : Matrix ι ι ℝ} (h : N * N = 0) :
    NormedSpace.exp N = 1 + N := by
  have h2 : ∀ k, 2 ≤ k → N ^ k = 0 := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, sq, h, zero_mul]
  rw [NormedSpace.exp_eq_tsum ℝ]
  dsimp only
  rw [tsum_eq_sum (s := Finset.range 2) fun k hk => by
    rw [h2 k (not_lt.1 (Finset.mem_range.not.1 hk)), smul_zero]]
  simp [Finset.sum_range_succ]

end Matrix
