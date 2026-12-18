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
import Mathlib.Analysis.Complex.ExponentialBounds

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
  have h1 : 1 - 2 * p ≤ Real.exp (-2 * p) := by linarith [Real.add_one_le_exp (-2 * p)]
  calc
    (1 - 2 * p) ^ w ≤ (Real.exp (-2 * p)) ^ w := pow_le_pow_left₀ (by linarith) h1 w
    _ = Real.exp (-2 * p * (w : ℝ)) := by
          rw [← Real.exp_natCast_mul]
          congr 1
          ring

/-- Additive character `ZMod 2 → {±1}` (`0 ↦ 1`, `1 ↦ -1`). -/
@[expose] def zmodSign (x : ZMod 2) : ℝ :=
  if x = 0 then 1 else -1

theorem zmodSign_add (x y : ZMod 2) : zmodSign (x + y) = zmodSign x * zmodSign y := by
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  rcases ZMod.eq_zero_or_one x with rfl | rfl <;>
    rcases ZMod.eq_zero_or_one y with rfl | rfl <;>
    simp only [zmodSign, add_zero, zero_add, h11, h10, ↓reduceIte, mul_one, mul_neg, neg_neg]

theorem zmodSign_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    zmodSign (∑ i ∈ s, f i) = ∏ i ∈ s, zmodSign (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, Finset.prod_empty, zmodSign, ↓reduceIte]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, zmodSign_add, ih]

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
  unfold FinDist.expect bernoulliDist
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [↓reduceIte, h10]

theorem bernoulliDist_expect_ne_zero (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliDist p hp0 hp1).expect (fun x => if x ≠ 0 then (1 : ℝ) else 0) = p := by
  rw [bernoulliDist_expect]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, h10, not_false_eq_true, mul_zero, mul_one,
    zero_add]

theorem bernoulliDist_expect_zmodSign (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliDist p hp0 hp1).expect zmodSign = 1 - 2 * p := by
  rw [bernoulliDist_expect]
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  simp only [zmodSign, ↓reduceIte, h10]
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
  let S : Finset (Fin k) := Finset.univ.filter (fun j => b j ≠ 0)
  let g : Fin k → ZMod 2 → ℝ := fun j x => if j ∈ S then zmodSign x else 1
  have hEq : (fun r : Fin k → ZMod 2 => zmodSign (dotProduct r b)) =
      (fun r => ∏ j : Fin k, g j (r j)) := by
    funext r
    rw [ForMathlib.dotProduct_zmodTwo_eq_sum_filter, zmodSign_sum]
    dsimp only [g]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    congr 1
    ext j
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hEq]
  unfold bernoulliVecDist
  rw [FinDist.expect_pi_prod (fun _ : Fin k => bernoulliDist p hp0 hp1) g]
  have hterm : ∀ j : Fin k,
      (bernoulliDist p hp0 hp1).expect (g j) = if j ∈ S then 1 - 2 * p else 1 := by
    intro j
    by_cases hj : j ∈ S
    · simp only [g, hj, ↓reduceIte, bernoulliDist_expect_zmodSign]
    · simp only [g, hj, ↓reduceIte, FinDist.expect_const]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    hammingWeight_eq_card_filter]
  congr 2
  ext j
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]

theorem bernoulliVecDist_prob_dotProduct_ne_zero {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Fin k → ZMod 2) :
    (bernoulliVecDist k p hp0 hp1).prob (fun r => dotProduct r b ≠ 0) =
      (1 - (1 - 2 * p) ^ (hammingWeight b)) / 2 := by
  have h1 : ∀ r : Fin k → ZMod 2,
      (if dotProduct r b ≠ 0 then (1 : ℝ) else 0) = (1 - zmodSign (dotProduct r b)) / 2 := by
    intro r
    unfold zmodSign
    by_cases hr : dotProduct r b = 0
    · simp only [hr, ne_eq, not_true_eq_false, ↓reduceIte, sub_self, zero_div]
    · simp only [hr, ne_eq, not_false_eq_true, ↓reduceIte]
      norm_num
  rw [FinDist.prob_eq_expect_ite, FinDist.expect_congr _ h1]
  have hlin : (bernoulliVecDist k p hp0 hp1).expect
      (fun r => (1 - zmodSign (dotProduct r b)) / 2) =
      (1 - (bernoulliVecDist k p hp0 hp1).expect (fun r => zmodSign (dotProduct r b))) / 2 := by
    have hrew : ∀ r : Fin k → ZMod 2, (1 - zmodSign (dotProduct r b)) / 2 =
        (1 / 2 : ℝ) * ((1 : ℝ) + (-1 : ℝ) * zmodSign (dotProduct r b)) := fun _ => by ring
    rw [FinDist.expect_congr _ hrew, FinDist.expect_const_mul, FinDist.expect_add,
      FinDist.expect_const, FinDist.expect_const_mul]
    ring
  rw [hlin, bernoulliVecDist_expect_zmodSign_dotProduct]

theorem bernoulliVecDist_prob_dotProduct_eq {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (b : Fin k → ZMod 2) (c y : ZMod 2) :
    (bernoulliVecDist k p hp0 (by linarith)).prob (fun r => dotProduct r b + c = y) ≤
      (1 + (1 - 2 * p) ^ (hammingWeight b)) / 2 := by
  let μ := bernoulliVecDist k p hp0 (by linarith : p ≤ 1)
  have hq : μ.prob (fun r => dotProduct r b ≠ 0) = (1 - (1 - 2 * p) ^ (hammingWeight b)) / 2 :=
    bernoulliVecDist_prob_dotProduct_ne_zero hp0 (by linarith : p ≤ 1) b
  have hnonneg : 0 ≤ (1 - 2 * p) ^ (hammingWeight b) := pow_nonneg (by linarith) _
  change μ.prob (fun r => dotProduct r b + c = y) ≤ _
  by_cases hyc : y - c = 0
  · have hcy : c = y := (sub_eq_zero.mp hyc).symm
    have hsum : μ.prob (fun r => dotProduct r b + c = y) +
        μ.prob (fun r => dotProduct r b ≠ 0) = 1 := by
      rw [μ.prob_congr (Q := fun r => ¬ dotProduct r b ≠ 0) (fun r => by
        subst hcy
        simp only [add_eq_right, ne_eq, not_not]), add_comm]
      exact μ.prob_add_prob_not _
    linarith
  · have hyc1 : y - c = 1 := ZMod.eq_one_of_ne_zero hyc
    have hprob : μ.prob (fun r => dotProduct r b + c = y) =
        μ.prob (fun r => dotProduct r b ≠ 0) := by
      refine μ.prob_congr fun r => ⟨fun h => ?_, fun h => ?_⟩
      · have hsub : dotProduct r b = 1 := by
          rw [← hyc1]
          exact eq_sub_of_add_eq h
        rw [hsub]
        decide
      · exact add_eq_of_eq_sub ((ZMod.eq_one_of_ne_zero h).trans hyc1.symm)
    rw [hprob, hq]
    linarith

/-- Expected number of nonzero entries of a Bernoulli(`p`) `m × k` matrix equals `m * k * p`. -/
theorem bernoulliMatrixDist_expect_nnz {m k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bernoulliMatrixDist m k p hp0 hp1).expect (fun A => (matrixNNZ A : ℝ)) =
      (m : ℝ) * (k : ℝ) * p := by
  have hnnz : ∀ A : Matrix (Fin m) (Fin k) (ZMod 2),
      (matrixNNZ A : ℝ) = ∑ i : Fin m, ∑ j : Fin k, if A i j ≠ 0 then (1 : ℝ) else 0 := by
    intro A
    rw [matrixNNZ_eq_card_filter, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]
  rw [FinDist.expect_congr _ hnnz, FinDist.expect_sum]
  have hrow : ∀ i : Fin m,
      (bernoulliMatrixDist m k p hp0 hp1).expect
          (fun A => ∑ j : Fin k, if A i j ≠ 0 then (1 : ℝ) else 0) = (k : ℝ) * p := by
    intro i
    change (FinDist.pi (fun _ : Fin m => bernoulliVecDist k p hp0 hp1)).expect
        (fun A : Fin m → Fin k → ZMod 2 => ∑ j : Fin k, if A i j ≠ 0 then (1 : ℝ) else 0) = _
    rw [FinDist.expect_pi_eval (fun _ : Fin m => bernoulliVecDist k p hp0 hp1) i
      (fun r : Fin k → ZMod 2 => ∑ j : Fin k, if r j ≠ 0 then (1 : ℝ) else 0),
      FinDist.expect_sum]
    have hcol : ∀ j : Fin k,
        (bernoulliVecDist k p hp0 hp1).expect (fun r => if r j ≠ 0 then (1 : ℝ) else 0) = p := by
      intro j
      unfold bernoulliVecDist
      rw [FinDist.expect_pi_eval (fun _ : Fin k => bernoulliDist p hp0 hp1) j
        (fun x => if x ≠ 0 then (1 : ℝ) else 0)]
      exact bernoulliDist_expect_ne_zero p hp0 hp1
    simp_rw [hcol]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hrow]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- Combined Primitive 1 + Primitive 2: exponential tail bound for shifted Hamming weight
`wt(A b + v₀)` under `bernoulliMatrixDist`. -/
theorem bernoulliMatrixDist_prob_weight_le {m k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (b : Fin k → ZMod 2) (v₀ : Fin m → ZMod 2) (a : ℝ) :
    let q := (1 - (1 - 2 * p) ^ (hammingWeight b)) / 2
    (bernoulliMatrixDist m k p hp0 (by linarith)).prob
        (fun A => (hammingWeight (A.mulVec b + v₀) : ℝ) ≤ a) ≤
      Real.exp (a * Real.log 2 - (m : ℝ) * q / 2) := by
  intro q
  have hq1 : q ≤ 1 / 2 := by
    have hpow : 0 ≤ (1 - 2 * p) ^ (hammingWeight b) := pow_nonneg (by linarith) _
    dsimp only [q]
    linarith
  let μM := bernoulliMatrixDist m k p hp0 (by linarith : p ≤ 1)
  let μV := bernoulliVecDist k p hp0 (by linarith : p ≤ 1)
  let f : Matrix (Fin m) (Fin k) (ZMod 2) → ℝ :=
    fun A => ∏ i : Fin m, if (A.mulVec b + v₀) i ≠ 0 then (1 / 2 : ℝ) else 1
  have hf_nonneg : ∀ A, 0 ≤ f A := fun A =>
    Finset.prod_nonneg (fun _ _ => by split_ifs <;> norm_num)
  have hf_eq : ∀ A, f A = Real.exp (-(hammingWeight (A.mulVec b + v₀) : ℝ) * Real.log 2) := by
    intro A
    dsimp only [f]
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hcard : (Finset.univ.filter (fun i : Fin m => (A.mulVec b + v₀) i ≠ 0)).card =
        hammingWeight (A.mulVec b + v₀) := (hammingWeight_eq_card_filter _).symm
    rw [hcard]
    real_log
  have hmarkov : μM.prob (fun A => (hammingWeight (A.mulVec b + v₀) : ℝ) ≤ a) ≤
      μM.expect f / Real.exp (-a * Real.log 2) := by
    refine le_trans (FinDist.prob_mono _ ?_) (μM.markov_le hf_nonneg (Real.exp_pos _))
    intro A hA
    rw [hf_eq]
    apply Real.exp_le_exp.mpr
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    nlinarith
  have hexpect : μM.expect f ≤ Real.exp (-(m : ℝ) * q / 2) := by
    have hprod : μM.expect f =
        ∏ i : Fin m, μV.expect (fun r => if dotProduct r b + v₀ i ≠ 0 then (1 / 2 : ℝ) else 1) :=
      FinDist.expect_pi_prod (fun _ : Fin m => μV)
        (fun i r => if dotProduct r b + v₀ i ≠ 0 then (1 / 2 : ℝ) else 1)
    rw [hprod]
    have hfactor : ∀ i : Fin m,
        μV.expect (fun r => if dotProduct r b + v₀ i ≠ 0 then (1 / 2 : ℝ) else 1) ≤
          Real.exp (-q / 2) := by
      intro i
      have hterm_eq : ∀ r : Fin k → ZMod 2,
          (if dotProduct r b + v₀ i ≠ 0 then (1 / 2 : ℝ) else 1) =
            (1 : ℝ) + (-(1 / 2) : ℝ) * (if dotProduct r b + v₀ i ≠ 0 then (1 : ℝ) else 0) :=
        fun _ => by split_ifs <;> norm_num
      rw [FinDist.expect_congr _ hterm_eq, FinDist.expect_add, FinDist.expect_const,
        FinDist.expect_const_mul, ← FinDist.prob_eq_expect_ite]
      have hprob_ge : q ≤ μV.prob (fun r => dotProduct r b + v₀ i ≠ 0) := by
        have hqeq : μV.prob (fun r => dotProduct r b ≠ 0) = q :=
          bernoulliVecDist_prob_dotProduct_ne_zero hp0 (by linarith : p ≤ 1) b
        rcases ZMod.eq_zero_or_one (v₀ i) with hv | hv
        · simp only [hv, add_zero, hqeq, le_refl]
        · have hsum1 : μV.prob (fun r => dotProduct r b + v₀ i ≠ 0) +
              μV.prob (fun r => dotProduct r b ≠ 0) = 1 := by
            rw [μV.prob_congr (Q := fun r => ¬ dotProduct r b ≠ 0) (fun r => by
              rw [hv]
              have h10 : (1 : ZMod 2) ≠ 0 := by decide
              have h11 : (1 : ZMod 2) + 1 = 0 := by decide
              rcases ZMod.eq_zero_or_one (dotProduct r b) with hr | hr <;>
                simp only [hr, zero_add, h11, h10, ne_eq, not_false_eq_true, not_true_eq_false]),
              add_comm]
            exact μV.prob_add_prob_not _
          linarith
      calc 1 + -(1 / 2) * μV.prob (fun r => dotProduct r b + v₀ i ≠ 0)
          ≤ 1 - q / 2 := by linarith
        _ = -q / 2 + 1 := by ring
        _ ≤ Real.exp (-q / 2) := Real.add_one_le_exp (-q / 2)
    have hnonneg : ∀ i : Fin m,
        0 ≤ μV.expect (fun r => if dotProduct r b + v₀ i ≠ 0 then (1 / 2 : ℝ) else 1) :=
      fun _ => FinDist.expect_nonneg _ (fun _ => by split_ifs <;> norm_num)
    calc ∏ i : Fin m, μV.expect (fun r => if dotProduct r b + v₀ i ≠ 0 then (1 / 2 : ℝ) else 1)
        ≤ ∏ _i : Fin m, Real.exp (-q / 2) :=
          Finset.prod_le_prod₀ (fun i _ => hnonneg i) (fun i _ => hfactor i)
      _ = Real.exp (-q / 2) ^ m := by rw [Finset.prod_const, Finset.card_fin]
      _ = Real.exp (-(m : ℝ) * q / 2) := by real_log
  change μM.prob (fun A => (hammingWeight (A.mulVec b + v₀) : ℝ) ≤ a) ≤ _
  calc μM.prob (fun A => (hammingWeight (A.mulVec b + v₀) : ℝ) ≤ a)
      ≤ Real.exp (-(m : ℝ) * q / 2) / Real.exp (-a * Real.log 2) :=
        le_trans hmarkov (div_le_div_of_nonneg_right hexpect (Real.exp_pos _).le)
    _ = Real.exp (a * Real.log 2 - (m : ℝ) * q / 2) := by real_log

/-- Point-mass bias bound for GV theorems: `Pr[A b + v₀ = y] ≤ ((1 + (1 - 2 p)^w) / 2)^m`. -/
theorem bernoulliMatrixDist_prob_eq_vec {m k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2)
    (b : Fin k → ZMod 2) (v₀ y : Fin m → ZMod 2) :
    (bernoulliMatrixDist m k p hp0 (by linarith)).prob (fun A => A.mulVec b + v₀ = y) ≤
      ((1 + (1 - 2 * p) ^ (hammingWeight b)) / 2) ^ m := by
  let μM := bernoulliMatrixDist m k p hp0 (by linarith : p ≤ 1)
  let μV := bernoulliVecDist k p hp0 (by linarith : p ≤ 1)
  change μM.prob (fun A => A.mulVec b + v₀ = y) ≤ _
  rw [FinDist.prob_eq_expect_ite]
  have hEq : ∀ A : Matrix (Fin m) (Fin k) (ZMod 2),
      (if A.mulVec b + v₀ = y then (1 : ℝ) else 0) =
        ∏ i : Fin m, if dotProduct (A i) b + v₀ i = y i then (1 : ℝ) else 0 := by
    intro A
    by_cases h : A.mulVec b + v₀ = y
    · simp only [h, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      have hi := congrFun h i
      simp only [Pi.add_apply, Matrix.mulVec] at hi
      simp only [hi, ↓reduceIte]
    · simp only [h, ↓reduceIte]
      have hex : ∃ i, dotProduct (A i) b + v₀ i ≠ y i := by
        by_contra hall
        push Not at hall
        apply h
        ext i
        exact hall i
      obtain ⟨i, hi⟩ := hex
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp only [hi, ↓reduceIte])
  rw [FinDist.expect_congr _ hEq]
  have hprod : μM.expect
      (fun A => ∏ i : Fin m, if dotProduct (A i) b + v₀ i = y i then (1 : ℝ) else 0) =
      ∏ i : Fin m, μV.expect (fun r => if dotProduct r b + v₀ i = y i then (1 : ℝ) else 0) :=
    FinDist.expect_pi_prod (fun _ : Fin m => μV)
      (fun i r => if dotProduct r b + v₀ i = y i then (1 : ℝ) else 0)
  rw [hprod]
  have hfactor : ∀ i : Fin m,
      μV.expect (fun r => if dotProduct r b + v₀ i = y i then (1 : ℝ) else 0) ≤
        (1 + (1 - 2 * p) ^ (hammingWeight b)) / 2 := by
    intro i
    rw [← FinDist.prob_eq_expect_ite]
    exact bernoulliVecDist_prob_dotProduct_eq hp0 hp1 b (v₀ i) (y i)
  calc ∏ i : Fin m, μV.expect (fun r => if dotProduct r b + v₀ i = y i then (1 : ℝ) else 0)
      ≤ ∏ _i : Fin m, ((1 + (1 - 2 * p) ^ (hammingWeight b)) / 2) :=
        Finset.prod_le_prod₀
          (fun _ _ => FinDist.expect_nonneg _ (fun _ => by split_ifs <;> norm_num))
          (fun i _ => hfactor i)
    _ = ((1 + (1 - 2 * p) ^ (hammingWeight b)) / 2) ^ m := by
        rw [Finset.prod_const, Finset.card_fin]

end Cslib.Circuits.Linear.MatroidGirthLB

end
