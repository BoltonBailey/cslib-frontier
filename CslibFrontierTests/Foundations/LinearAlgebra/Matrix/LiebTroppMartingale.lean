/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.LinearAlgebra.Matrix.LiebTroppMartingale
import CslibFrontier.Foundations.LinearAlgebra.Matrix.TraceExpConcavity
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

set_option linter.privateModule false

/-!
# Tests for Real Trace-Exponential Concavity and Lieb–Tropp Matrix Martingales

Exercises:

* `2 × 2` non-commuting witnesses for Klein's inequality, 3-point weighted Lieb concavity,
  midpoint Lieb concavity, trace-exponential monotonicity, and the log-cosh matrix inequality;
* a `1 × 1` scalar boundary witness for `MartingaleSchedule.ncard_exceed_lam_le`;
* a 4-step non-commuting adaptive `2 × 2` schedule verifying one-step supermartingale decay,
  the uniform-Rademacher Matrix Azuma tail count bound, failure of naive all-`false` signs
  (`4 ≥ 3`), and deterministic success of `greedySigns` (`< 3`).
-/

namespace CslibFrontierTests.Foundations.LinearAlgebra.Matrix.LiebTroppMartingale

open _root_.Matrix Cslib.ForMathlib.Matrix Cslib.BitString
open scoped MatrixOrder Matrix.Norms.L2Operator

/-- Non-commuting `2 × 2` witnesses for Klein's inequality, 3-point weighted Lieb concavity,
midpoint Lieb concavity, matrix log-cosh, and trace-exponential Loewner monotonicity. -/
example :
    let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, -1]
    let B₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
    let B₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
    let B₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 5]
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
    (B₀ * (H - CFC.log B₀ + 1)).trace ≤ (NormedSpace.exp H).trace ∧
      (∑ k : Fin 3, (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) k *
        (NormedSpace.exp (H +
          CFC.log ((![B₀, B₁, B₂] : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) k))).trace ≤
      (NormedSpace.exp (H + CFC.log (∑ k : Fin 3,
        (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ) k •
          (![B₀, B₁, B₂] : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ) k))).trace) ∧
      (1 / 2 : ℝ) * ((NormedSpace.exp (H + CFC.log B₀)).trace +
        (NormedSpace.exp (H + CFC.log B₁)).trace) ≤
      (NormedSpace.exp (H + CFC.log ((1 / 2 : ℝ) • (B₀ + B₁)))).trace ∧
      CFC.log ((1 / 2 : ℝ) • (NormedSpace.exp H + NormedSpace.exp (-H))) ≤ (1 / 2 : ℝ) • H ^ 2 ∧
      (NormedSpace.exp H).trace ≤ (NormedSpace.exp (H + P)).trace := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := !![1, 2; 2, -1]
  let B₀ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1, 2]
  let B₁ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![3, 1]
  let B₂ : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![2, 5]
  let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 1]
  have hH : H.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [H]
  have hd (u : Fin 2 → ℝ) (hu : ∀ i, 0 < u i) : (diagonal u).PosDef := posDef_diagonal_iff.mpr hu
  have hB₀ : B₀.PosDef := hd ![1, 2] fun i => by fin_cases i <;> norm_num
  have hB₁ : B₁.PosDef := hd ![3, 1] fun i => by fin_cases i <;> norm_num
  have hB₂ : B₂.PosDef := hd ![2, 5] fun i => by fin_cases i <;> norm_num
  have hP : P.PosSemidef := PosSemidef.of_dotProduct_mulVec_nonneg
    (by ext i j; fin_cases i <;> fin_cases j <;> norm_num [P]) fun x => by
    simp only [dotProduct, mulVec, P, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.star_apply,
      star_trivial]
    nlinarith [sq_nonneg (x 0 + x 1)]
  have h3 := trace_exp_add_log_sum_le hH (![1 / 2, 1 / 4, 1 / 4] : Fin 3 → ℝ)
    (fun k => by fin_cases k <;> norm_num)
    (by rw [Fin.sum_univ_three]; norm_num)
    (![B₀, B₁, B₂] : Fin 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (fun k => by fin_cases k <;> assumption)
  exact ⟨trace_mul_sub_log_add_one_le_trace_exp hB₀ hH, h3,
    trace_exp_add_log_midpoint_le hH hB₀ hB₁, (log_midpoint_exp_neg_le_sq_div_two hH).2,
    trace_exp_mono_of_le hH (Matrix.le_iff.mpr (by simpa using hP))⟩

/-- `1 × 1` scalar boundary check: a 1-step `±1` schedule satisfies the Matrix Azuma tail count
bound `ncard_exceed_lam_le`. -/
example :
    ∃ S : MartingaleSchedule 1 1,
      ({b : Fin 1 → Bool |
          ∃ v : Fin 1 → ℝ, v ≠ 0 ∧ S.lam * dotProduct v v ≤ dotProduct v (S.sumA b *ᵥ v)}.ncard :
        ℝ) ≤ 2 * Real.exp (-(1 / 2 : ℝ)) := by
  let S : MartingaleSchedule 1 1 :=
    { θ := 1, lam := 1, σ := 1, hθ := zero_lt_one
      V := fun _ => 1, V_psd := fun _ => Matrix.PosSemidef.one
      sum_V_le := by simp
      A := fun _ _ => 1, A_symm := fun _ _ => Matrix.isHermitian_one
      A_sq_le := fun _ _ => by simp }
  refine ⟨S, ?_⟩
  have h := S.ncard_exceed_lam_le
  have hexp : S.θ ^ 2 * S.σ ^ 2 / 2 - S.θ * S.lam = -(1 / 2 : ℝ) := by norm_num [S]
  rw [hexp] at h
  simpa [S] using h

/-- Concrete 4-step non-commuting adaptive `2 × 2` schedule verifying one-step supermartingale
decay, the uniform-Rademacher Matrix Azuma count bound, failure of naive all-`false` signs
(`4 ≥ 3`), and greedy sign success (`< 3`). -/
example :
    let A0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]
    let A1 : (Fin 1 → Bool) → Matrix (Fin 2) (Fin 2) ℝ := fun p =>
      if p 0 then !![0, 1; 1, 0] else !![1, 0; 0, -1]
    let sumAt (b : Fin 4 → Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
      signVal (b 0) • A0 + signVal (b 1) • A1 (fun _ => b 0) +
        signVal (b 2) • A0 + signVal (b 3) • A0
    (3 * dotProduct ![1, 0] ![1, 0] ≤ dotProduct ![1, 0] (sumAt (fun _ => false) *ᵥ ![1, 0])) ∧
      ∃ b : Fin 4 → Bool, ∀ v : Fin 2 → ℝ, v ≠ 0 →
        dotProduct v (sumAt b *ᵥ v) < 3 * dotProduct v v := by
  intro A0 A1 sumAt
  have hA0s : A0.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A0]
  have hA0sq : A0 ^ 2 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq, A0, Matrix.mul_apply, Fin.sum_univ_two]
  have hA1s (p : Fin 1 → Bool) : (A1 p).IsHermitian := by
    by_cases hp : p 0 <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [A1, hp]
  have hA1sq (p : Fin 1 → Bool) : A1 p ^ 2 = 1 := by
    by_cases hp : p 0 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [sq, A1, hp, Matrix.mul_apply, Fin.sum_univ_two]
  let S : MartingaleSchedule 2 4 :=
    { θ := 3 / 4, lam := 3, σ := 2, hθ := by norm_num
      V := fun _ => 1, V_psd := fun _ => Matrix.PosSemidef.one
      sum_V_le := by
        rw [Fin.sum_univ_four, Matrix.le_iff,
          show ((2 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - (1 + 1 + 1 + 1) = 0 by
            ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num]
        exact Matrix.PosSemidef.zero
      A := fun s p => match s with | ⟨1, _⟩ => A1 p | _ => A0
      A_symm := fun s p => by
        fin_cases s
        exacts [hA0s, hA1s p, hA0s, hA0s]
      A_sq_le := fun s p => by
        fin_cases s
        exacts [le_of_eq hA0sq, le_of_eq (hA1sq p), le_of_eq hA0sq, le_of_eq hA0sq] }
  have hpow := pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9] : (2.7 : ℝ) < Real.exp 1)
    (by norm_num) (by decide : 9 ≠ 0)
  rw [← Real.exp_natCast_mul] at hpow
  norm_num at hpow
  have hexp : (2 : ℝ) < Real.exp (9 / 8 : ℝ) := lt_of_pow_lt_pow_left₀ 8 (Real.exp_pos _).le (by
    rw [← Real.exp_natCast_mul]
    norm_num
    linarith [show (256 : ℝ) < (2.7 : ℝ) ^ 9 by norm_num])
  have hinit : ∑ _α : Fin 1, S.potential (Nat.zero_le 4) Fin.elim0 < 1 := by
    have h0 := S.potential_zero_le
    rw [show S.θ ^ 2 * S.σ ^ 2 / 2 - S.θ * S.lam = -(9 / 8 : ℝ) by norm_num [S],
      Real.exp_neg] at h0
    have hlt : (2 : ℝ) * (Real.exp (9 / 8 : ℝ))⁻¹ < 1 := by
      rw [mul_inv_lt_iff₀ (Real.exp_pos _)]
      linarith
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_nsmul, Nat.cast_ofNat]
      at h0 ⊢
    linarith
  have hbad : 3 * dotProduct ![1, 0] ![1, 0] ≤
      dotProduct ![1, 0] (sumAt (fun _ => false) *ᵥ ![1, 0]) := by
    simp [sumAt, A0, A1, dotProduct, mulVec, Fin.sum_univ_two]
    norm_num
  let b := greedySigns (fun _ : Fin 1 => S)
  refine ⟨hbad, b, fun v hv => ?_⟩
  have hq := S.dotProduct_sumA_lt (greedySigns_potential_lt_one (fun _ : Fin 1 => S) hinit 0) hv
  have hsumEq : S.sumA b = sumAt b := by
    rw [MartingaleSchedule.sumA, MartingaleSchedule.prefixSumA, Fin.sum_univ_four]
    dsimp only [S, sumAt]
    rw [show prefixRestrict (Fin.mk 1 (by decide : 1 < 4)).isLt.le b = fun _ => b 0 from by
      ext i; fin_cases i; rfl]
    abel
  rwa [hsumEq] at hq

end CslibFrontierTests.Foundations.LinearAlgebra.Matrix.LiebTroppMartingale
