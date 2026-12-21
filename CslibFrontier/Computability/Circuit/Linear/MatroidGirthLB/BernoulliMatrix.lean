/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Circuit.Linear.MatroidGirthLB.Defs
public import CslibFrontier.Foundations.Probability.FinDist
import CslibFrontier.Foundations.Data.ZMod.Two
import CslibFrontier.Foundations.Data.ZMod.TwoSum
import CslibFrontier.Tactic.RealLog

/-!
# Bernoulli Distributions on `ZMod 2` and Random Binary Matrices

Defines the Bernoulli(`p`) distribution on `ZMod 2`, i.i.d. Bernoulli row vectors
(`bernoulliVecDist`), and i.i.d. Bernoulli binary matrices (`bernoulliMatrixDist`), and proves
their exact sparsity expectation, Fourier character bias `E[(-1)^{r ⋅ b}] = (1 - 2 p)^{wt(b)}`,
shifted Hamming-weight exponential tail bound (Primitives 1 & 2), and point-mass bias bound used
in the Gilbert–Varshamov depth-2 and depth-3 circuit barriers.

## Main results

* `bernoulliVecDist_expect_zmodSign_dotProduct`: exact Fourier bias `(1 - 2 p)^{wt(b)}`.
* `bernoulliMatrixDist_expect_nnz`: expected sparsity `m k p`.
* `bernoulliMatrixDist_prob_weight_le`: tail bound `Pr[wt(A b + v₀) ≤ a] ≤ exp(a log 2 - m q / 2)`.
* `bernoulliMatrixDist_prob_eq_vec`: point-mass bias `Pr[A b + v₀ = y] ≤ ((1 + (1 - 2 p)^w)/2)^m`.
-/

public section

open scoped BigOperators

namespace Cslib.Circuits.Linear.MatroidGirthLB

open Cslib.Probability (FinDist)

/-- Elementary bias decay bound `(1 - 2 p)^w ≤ exp(-2 p w)` for `p ≤ 1 / 2`. -/
theorem one_sub_two_mul_pow_le_exp {p : ℝ} (hp1 : p ≤ 1 / 2) (w : ℕ) :
    (1 - 2 * p) ^ w ≤ Real.exp (-2 * p * (w : ℝ)) := by
  rw [show -2 * p * (w : ℝ) = (w : ℝ) * (-2 * p) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-2 * p)]) w

/-- Additive character `ZMod 2 → {±1}` (`0 ↦ 1`, `1 ↦ -1`). -/
@[expose] def zmodSign (x : ZMod 2) : ℝ :=
  if x = 0 then 1 else -1

theorem zmodSign_add (x y : ZMod 2) : zmodSign (x + y) = zmodSign x * zmodSign y := by
  rcases ZMod.eq_zero_or_one x with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one y with rfl | rfl <;>
    simp [zmodSign, show (1 : ZMod 2) + 1 = 0 by decide]

theorem zmodSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmodSign (∑ i ∈ s, f i) = ∏ i ∈ s, zmodSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zmodSign]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zmodSign_add, ih]

/-- Bernoulli(`p`) distribution on `ZMod 2`. -/
@[expose] def bernoulliDist (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : FinDist ℝ (ZMod 2) where
  pmf := fun x => if x = 0 then 1 - p else p
  nonneg := fun x => by
    rcases ZMod.eq_zero_or_one x with rfl | rfl
    · simp only [↓reduceIte]
      linarith
    · have h10 : (1 : ZMod 2) ≠ 0 := by decide
      simp only [h10, ↓reduceIte]
      exact hp0
  sum_eq_one := by
    have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    simp only [↓reduceIte, h10, sub_add_cancel]

/-- Expectation of any function under `bernoulliDist p`. -/
theorem bernoulliDist_expect (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ZMod 2 → ℝ) :
    (bernoulliDist p hp0 hp1).expect f = (1 - p) * f 0 + p * f 1 := by
  dsimp only [FinDist.expect, bernoulliDist]
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} by decide,
    Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [↓reduceIte, one_ne_zero]

theorem bernoulliDist_expect_ne_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliDist p hp0 hp1).expect (fun x => if x ≠ 0 then (1 : ℝ) else 0) = p := by
  simp [bernoulliDist_expect]

theorem bernoulliDist_expect_zmodSign (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliDist p hp0 hp1).expect zmodSign = 1 - 2 * p := by
  simp only [bernoulliDist_expect, zmodSign, ↓reduceIte, one_ne_zero]
  ring

/-- i.i.d. Bernoulli(`p`) row vector on `Fin k → ZMod 2`. -/
@[expose] def bernoulliVecDist (k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FinDist ℝ (Fin k → ZMod 2) :=
  FinDist.pi (fun _ : Fin k => bernoulliDist p hp0 hp1)

/-- i.i.d. Bernoulli(`p`) matrix on `Matrix (Fin m) (Fin k) (ZMod 2)`. -/
@[expose] def bernoulliMatrixDist (m k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    FinDist ℝ (Matrix (Fin m) (Fin k) (ZMod 2)) :=
  FinDist.pi (fun _ : Fin m => bernoulliVecDist k p hp0 hp1)

/-- Exact Fourier character bias of a Bernoulli(`p`) dot product:
`E[zmodSign (r ⋅ b)] = (1 - 2 p)^{wt(b)}`. -/
theorem bernoulliVecDist_expect_zmodSign_dotProduct {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Fin k → ZMod 2) :
    (bernoulliVecDist k p hp0 hp1).expect (fun r => zmodSign (dotProduct r b)) =
      (1 - 2 * p) ^ (hammingWeight b) := by
  have hEq : ∀ r : Fin k → ZMod 2,
      zmodSign (dotProduct r b) = ∏ j : Fin k, if b j ≠ 0 then zmodSign (r j) else 1 :=
    fun r => by rw [ForMathlib.dotProduct_zmodTwo_eq_sum_filter, zmodSign_sum, Finset.prod_filter]
  rw [FinDist.expect_congr _ hEq, bernoulliVecDist,
    FinDist.expect_pi_prod (fun _ : Fin k => bernoulliDist p hp0 hp1)
      (fun j x => if b j ≠ 0 then zmodSign x else 1)]
  have hterm (j : Fin k) :
      (bernoulliDist p hp0 hp1).expect (fun x => if b j ≠ 0 then zmodSign x else 1) =
        if b j ≠ 0 then 1 - 2 * p else 1 := by
    split_ifs
    · exact bernoulliDist_expect_zmodSign p hp0 hp1
    · exact FinDist.expect_const _ _
  simp_rw [hterm, ← Finset.prod_filter, Finset.prod_const, hammingWeight_eq_card_filter]

theorem bernoulliVecDist_prob_dotProduct_ne_zero {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Fin k → ZMod 2) :
    (bernoulliVecDist k p hp0 hp1).prob (fun r => dotProduct r b ≠ 0) =
      (1 - (1 - 2 * p) ^ (hammingWeight b)) / 2 := by
  have h1 : ∀ r : Fin k → ZMod 2,
      (if dotProduct r b ≠ 0 then (1 : ℝ) else 0) =
        (1 / 2 : ℝ) * ((1 : ℝ) + (-1 : ℝ) * zmodSign (dotProduct r b)) := fun r => by
    by_cases h : dotProduct r b = 0
    · simp [zmodSign, h]
    · simp only [zmodSign, h, ne_eq, not_false_eq_true, ↓reduceIte]
      norm_num
  rw [FinDist.prob_eq_expect_ite, FinDist.expect_congr _ h1, FinDist.expect_const_mul,
    FinDist.expect_add, FinDist.expect_const, FinDist.expect_const_mul,
    bernoulliVecDist_expect_zmodSign_dotProduct]
  ring

theorem bernoulliVecDist_prob_dotProduct_eq {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (b : Fin k → ZMod 2) (c y : ZMod 2) :
    (bernoulliVecDist k p hp0 (by linarith)).prob (fun r => dotProduct r b + c = y) ≤
      (1 + (1 - 2 * p) ^ (hammingWeight b)) / 2 := by
  set μ := bernoulliVecDist k p hp0 (by linarith : p ≤ 1)
  have hq := bernoulliVecDist_prob_dotProduct_ne_zero hp0 (by linarith : p ≤ 1) b
  have hnonneg : 0 ≤ (1 - 2 * p) ^ (hammingWeight b) := pow_nonneg (by linarith) _
  rcases ZMod.eq_zero_or_one (y - c) with hyc | hyc
  · have hcompl := μ.prob_compl (fun r => dotProduct r b ≠ 0)
    rw [μ.prob_congr (Q := fun r => ¬ dotProduct r b ≠ 0) fun r => by
      rw [← eq_sub_iff_add_eq, hyc, not_not]]
    linarith
  · rw [μ.prob_congr (Q := fun r => dotProduct r b ≠ 0) fun r => by
      rw [← eq_sub_iff_add_eq, hyc, Cslib.ForMathlib.ZMod.ne_zero_iff_eq_one]]
    linarith

/-- Expected number of nonzero entries of a Bernoulli(`p`) `m × k` matrix equals `m * k * p`. -/
theorem bernoulliMatrixDist_expect_nnz {m k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliMatrixDist m k p hp0 hp1).expect (fun A => (matrixNNZ A : ℝ)) =
      (m : ℝ) * (k : ℝ) * p := by
  have hnnz (A : Matrix (Fin m) (Fin k) (ZMod 2)) :
      (matrixNNZ A : ℝ) = ∑ i : Fin m, ∑ j : Fin k, if A i j ≠ 0 then (1 : ℝ) else 0 := by
    simp only [matrixNNZ_eq_card_filter, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [FinDist.expect_congr _ hnnz, FinDist.expect_sum]
  have hrow (i : Fin m) :
      (bernoulliMatrixDist m k p hp0 hp1).expect
          (fun A => ∑ j : Fin k, if A i j ≠ 0 then (1 : ℝ) else 0) = (k : ℝ) * p := by
    have heval : (bernoulliMatrixDist m k p hp0 hp1).expect
          (fun A => ∑ j : Fin k, if A i j ≠ 0 then (1 : ℝ) else 0) =
        (bernoulliVecDist k p hp0 hp1).expect
          (fun r => ∑ j : Fin k, if r j ≠ 0 then (1 : ℝ) else 0) :=
      FinDist.expect_pi_eval (fun _ : Fin m => bernoulliVecDist k p hp0 hp1) i
        (fun r : Fin k → ZMod 2 => ∑ j : Fin k, if r j ≠ 0 then (1 : ℝ) else 0)
    rw [heval, FinDist.expect_sum]
    simp_rw [bernoulliVecDist,
      FinDist.expect_pi_eval (fun _ : Fin k => bernoulliDist p hp0 hp1) _
        (fun x => if x ≠ 0 then (1 : ℝ) else 0),
      bernoulliDist_expect_ne_zero]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Combined Primitive 1 + Primitive 2: exponential tail bound for shifted Hamming weight
`wt(A b + v₀)` under `bernoulliMatrixDist`. -/
theorem bernoulliMatrixDist_prob_weight_le {m k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (b : Fin k → ZMod 2) (v₀ : Fin m → ZMod 2) (a : ℝ) :
    let q := (1 - (1 - 2 * p) ^ (hammingWeight b)) / 2
    (bernoulliMatrixDist m k p hp0 (by linarith)).prob
        (fun A => (hammingWeight (A.mulVec b + v₀) : ℝ) ≤ a) ≤
      Real.exp (a * Real.log 2 - (m : ℝ) * q / 2) := by
  intro q
  set μM := bernoulliMatrixDist m k p hp0 (by linarith : p ≤ 1)
  let μV := bernoulliVecDist k p hp0 (by linarith : p ≤ 1)
  let f : Matrix (Fin m) (Fin k) (ZMod 2) → ℝ :=
    fun A => ∏ i : Fin m, if (A.mulVec b + v₀) i ≠ 0 then (1 / 2 : ℝ) else 1
  have hf_eq (A : Matrix (Fin m) (Fin k) (ZMod 2)) :
      f A = Real.exp (-(hammingWeight (A.mulVec b + v₀) : ℝ) * Real.log 2) := by
    simp only [f, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
      ← hammingWeight_eq_card_filter]
    real_log
  have hmarkov : μM.prob (fun A => (hammingWeight (A.mulVec b + v₀) : ℝ) ≤ a) ≤
      μM.expect f / Real.exp (-a * Real.log 2) := by
    refine le_trans (FinDist.prob_mono _ fun A hA => ?_)
      (μM.markov_le (g := f)
        (fun _ => Finset.prod_nonneg fun _ _ => by split_ifs <;> norm_num) (Real.exp_pos _))
    rw [hf_eq]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)])
  have hfactor (i : Fin m) :
      μV.expect (fun r => if dotProduct r b + v₀ i ≠ 0 then (1 / 2 : ℝ) else 1) ≤
        Real.exp (-q / 2) := by
    have hterm : ∀ r : Fin k → ZMod 2,
        (if dotProduct r b + v₀ i ≠ 0 then (1 / 2 : ℝ) else 1) =
          1 + (-(1 / 2) : ℝ) * (if dotProduct r b + v₀ i ≠ 0 then (1 : ℝ) else 0) :=
      fun _ => by split_ifs <;> norm_num
    rw [FinDist.expect_congr _ hterm, FinDist.expect_add, FinDist.expect_const,
      FinDist.expect_const_mul, ← FinDist.prob_eq_expect_ite]
    have hle : μV.prob (fun r => dotProduct r b + v₀ i = 0) ≤ 1 - q := by
      have h := bernoulliVecDist_prob_dotProduct_eq hp0 hp1 b (v₀ i) 0
      dsimp only [μV, q]
      linarith
    have hcompl := μV.prob_compl (fun r => dotProduct r b + v₀ i = 0)
    simp only [← ne_eq] at hcompl
    linarith [Real.add_one_le_exp (-q / 2)]
  have hexpect : μM.expect f ≤ Real.exp (-(m : ℝ) * q / 2) := by
    have hprod : μM.expect f =
        ∏ i : Fin m, μV.expect (fun r => if dotProduct r b + v₀ i ≠ 0 then (1 / 2 : ℝ) else 1) :=
      FinDist.expect_pi_prod (fun _ : Fin m => μV)
        (fun i r => if dotProduct r b + v₀ i ≠ 0 then (1 / 2 : ℝ) else 1)
    rw [hprod]
    calc _ ≤ ∏ _i : Fin m, Real.exp (-q / 2) :=
          Finset.prod_le_prod₀
            (fun _ _ => FinDist.expect_nonneg _ fun _ => by split_ifs <;> norm_num)
            (fun i _ => hfactor i)
      _ = Real.exp (-q / 2) ^ m := by rw [Finset.prod_const, Finset.card_fin]
      _ = Real.exp (-(m : ℝ) * q / 2) := by real_log
  calc μM.prob (fun A => (hammingWeight (A.mulVec b + v₀) : ℝ) ≤ a)
      ≤ Real.exp (-(m : ℝ) * q / 2) / Real.exp (-a * Real.log 2) :=
        le_trans hmarkov (div_le_div_of_nonneg_right hexpect (Real.exp_pos _).le)
    _ = Real.exp (a * Real.log 2 - (m : ℝ) * q / 2) := by real_log

/-- Point-mass bias bound for GV theorems: `Pr[A b + v₀ = y] ≤ ((1 + (1 - 2 p)^w) / 2)^m`. -/
theorem bernoulliMatrixDist_prob_eq_vec {m k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (b : Fin k → ZMod 2) (v₀ y : Fin m → ZMod 2) :
    (bernoulliMatrixDist m k p hp0 (by linarith)).prob (fun A => A.mulVec b + v₀ = y) ≤
      ((1 + (1 - 2 * p) ^ (hammingWeight b)) / 2) ^ m := by
  set μM := bernoulliMatrixDist m k p hp0 (by linarith : p ≤ 1)
  let μV := bernoulliVecDist k p hp0 (by linarith : p ≤ 1)
  have hEq (A : Matrix (Fin m) (Fin k) (ZMod 2)) :
      (if A.mulVec b + v₀ = y then (1 : ℝ) else 0) =
        ∏ i : Fin m, if dotProduct (A i) b + v₀ i = y i then (1 : ℝ) else 0 := by
    rw [Finset.prod_boole]
    simp only [Finset.mem_univ, forall_const, funext_iff, Pi.add_apply, Matrix.mulVec]
  have hprod : μM.expect
      (fun A => ∏ i : Fin m, if dotProduct (A i) b + v₀ i = y i then (1 : ℝ) else 0) =
      ∏ i : Fin m, μV.expect (fun r => if dotProduct r b + v₀ i = y i then (1 : ℝ) else 0) :=
    FinDist.expect_pi_prod (fun _ : Fin m => μV)
      (fun i r => if dotProduct r b + v₀ i = y i then (1 : ℝ) else 0)
  rw [FinDist.prob_eq_expect_ite, FinDist.expect_congr _ hEq, hprod]
  calc _ ≤ ∏ _i : Fin m, ((1 + (1 - 2 * p) ^ (hammingWeight b)) / 2) :=
        Finset.prod_le_prod₀
          (fun _ _ => FinDist.expect_nonneg _ fun _ => by split_ifs <;> norm_num)
          (fun i _ => by
            rw [← FinDist.prob_eq_expect_ite]
            exact bernoulliVecDist_prob_dotProduct_eq hp0 hp1 b (v₀ i) (y i))
    _ = ((1 + (1 - 2 * p) ^ (hammingWeight b)) / 2) ^ m := by
        rw [Finset.prod_const, Finset.card_fin]

end Cslib.Circuits.Linear.MatroidGirthLB

end
