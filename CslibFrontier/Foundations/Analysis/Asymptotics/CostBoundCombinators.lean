/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log

import CslibFrontier.Foundations.Analysis.Asymptotics.Eventually
import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import Mathlib.Tactic.Linarith

/-!
# Compositional combinators and linearithmic bounds for `Cslib.CostIsBigO`

Extends `CslibFrontier.Foundations.Analysis.Asymptotics.CostBound` (`Cslib.CostIsBigO`) with
constant, additive, scalar-multiple, and multiplicative composition combinators together with
ceiling-logarithm bounds (`Nat.clog 2 n ≤ n`, `(Nat.clog 2 n : ℝ) ≤ (2 / Real.log 2) * Real.log n`)
and linearithmic / quadratic comparison lemmas (`n * Real.log n =O[atTop] n ^ 2`).

## Main results

* `Cslib.CostIsBigO.const`: bounded constant operation counts satisfy `CostIsBigO`.
* `Cslib.CostIsBigO.add`, `Cslib.CostIsBigO.add_of_isBigO`: sequential sum of
  `CostIsBigO` bounds.
* `Cslib.CostIsBigO.const_mul`, `Cslib.CostIsBigO.mul`: constant-multiple and
  product composition of `CostIsBigO` bounds.
* `Cslib.CostIsBigO.clog_two_le_self`,
  `Cslib.CostIsBigO.cast_clog_two_le_mul_log`: binary ceiling-logarithm bounds.
* `Cslib.CostIsBigO.of_le_linear_add_mul_clog`: operation counts bounded by
  `a + b * size x + c * (size x * Nat.clog 2 (size x))` are `O(n * Real.log n)`.
* `Cslib.CostIsBigO.isBigO_mul_log_sq`: `n * Real.log n =O[atTop] n ^ 2`.
-/

public section

open Asymptotics Cslib Cslib.ForMathlib.Asymptotics Filter

namespace Cslib.CostIsBigO

section Combinators

variable {α ι : Type*} [Preorder ι] {l : Filter ι} {size : α → ι}

/-- A cost uniformly bounded by a constant `c : ℕ` is `O(1)` along any filter `l`. -/
theorem const {cost : α → ℕ} (c : ℕ) (hc : ∀ x, cost x ≤ c) :
    CostIsBigO l (fun _ ↦ (1 : ℝ)) size cost :=
  CostIsBigO.of_le_nat (F := fun _ ↦ c) monotone_const
    (IsBigO.of_eventually_le_mul (c : ℝ) (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
      (Eventually.of_forall fun _ ↦ by rw [mul_one])) hc

/-- Sequential sum of two costs sharing the same asymptotic bound `g`. -/
theorem add {g : ι → ℝ} {cost₁ cost₂ : α → ℕ}
    (h₁ : CostIsBigO l g size cost₁) (h₂ : CostIsBigO l g size cost₂) :
    CostIsBigO l g size (fun x ↦ cost₁ x + cost₂ x) := by
  obtain ⟨f₁, hf₁_mono, hf₁_nn, hf₁_O, hb₁⟩ := h₁
  obtain ⟨f₂, hf₂_mono, hf₂_nn, hf₂_O, hb₂⟩ := h₂
  exact ⟨fun i ↦ f₁ i + f₂ i, hf₁_mono.add hf₂_mono, add_nonneg hf₁_nn hf₂_nn, hf₁_O.add hf₂_O,
    fun x ↦ by
      push_cast
      exact add_le_add (hb₁ x) (hb₂ x)⟩

/-- Sequential sum of two costs whose respective bounds `g₁, g₂` are each `O(g)`. -/
theorem add_of_isBigO {g₁ g₂ g : ι → ℝ} {cost₁ cost₂ : α → ℕ}
    (h₁ : CostIsBigO l g₁ size cost₁) (h₂ : CostIsBigO l g₂ size cost₂)
    (hg₁ : g₁ =O[l] g) (hg₂ : g₂ =O[l] g) :
    CostIsBigO l g size (fun x ↦ cost₁ x + cost₂ x) :=
  add (h₁.trans_isBigO hg₁) (h₂.trans_isBigO hg₂)

/-- Scaling an operation count by a constant `c : ℕ` preserves `CostIsBigO`. -/
theorem const_mul {g : ι → ℝ} {cost : α → ℕ} (c : ℕ)
    (h : CostIsBigO l g size cost) :
    CostIsBigO l g size (fun x ↦ c * cost x) := by
  obtain ⟨f, hf_mono, hf_nn, hf_O, hb⟩ := h
  exact ⟨fun i ↦ (c : ℝ) * f i, hf_mono.const_mul (Nat.cast_nonneg c),
    fun i ↦ mul_nonneg (Nat.cast_nonneg c) (hf_nn i), hf_O.const_mul_left (c : ℝ),
    fun x ↦ by
      push_cast
      exact mul_le_mul_of_nonneg_left (hb x) (Nat.cast_nonneg c)⟩

/-- Product of two `CostIsBigO` bounds yields a `CostIsBigO` bound for `fun i ↦ g₁ i * g₂ i`. -/
theorem mul {g₁ g₂ : ι → ℝ} {cost₁ cost₂ : α → ℕ}
    (h₁ : CostIsBigO l g₁ size cost₁) (h₂ : CostIsBigO l g₂ size cost₂) :
    CostIsBigO l (fun i ↦ g₁ i * g₂ i) size (fun x ↦ cost₁ x * cost₂ x) := by
  obtain ⟨f₁, hf₁_mono, hf₁_nn, hf₁_O, hb₁⟩ := h₁
  obtain ⟨f₂, hf₂_mono, hf₂_nn, hf₂_O, hb₂⟩ := h₂
  exact ⟨fun i ↦ f₁ i * f₂ i, hf₁_mono.mul hf₂_mono hf₁_nn hf₂_nn,
    fun i ↦ mul_nonneg (hf₁_nn i) (hf₂_nn i), hf₁_O.mul hf₂_O,
    fun x ↦ by
      push_cast
      exact mul_le_mul (hb₁ x) (hb₂ x) (Nat.cast_nonneg _) (hf₁_nn (size x))⟩

end Combinators

section Logarithmic

/-- The binary ceiling logarithm satisfies `Nat.clog 2 n ≤ n` for every `n : ℕ`. -/
theorem clog_two_le_self (n : ℕ) : Nat.clog 2 n ≤ n := by
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  exact Nat.lt_two_pow_self.le

/-- For `n ≥ 2`, `(Nat.clog 2 n : ℝ) ≤ (2 / Real.log 2) * Real.log n`. -/
theorem cast_clog_two_le_mul_log {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 n : ℝ) ≤ (2 / Real.log 2) * Real.log n := by
  have h := Nat.clog_le_two_mul_logb one_lt_two hn
  rw [Real.logb, mul_div_left_comm, mul_comm] at h
  simpa using h

/-- Any operation count bounded by `a + b * size x + c * (size x * Nat.clog 2 (size x))` satisfies
`Cslib.CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) * Real.log n) size cost`. -/
theorem of_le_linear_add_mul_clog {α : Type*} {size : α → ℕ} {cost : α → ℕ}
    (a b c : ℕ)
    (h : ∀ x, cost x ≤ a + b * size x + c * (size x * Nat.clog 2 (size x))) :
    CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) * Real.log n) size cost := by
  have h1log : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] (fun n : ℕ ↦ Real.log n) :=
    IsBigO.of_eventually_le_mul (Real.log 2)⁻¹ (Eventually.of_forall fun _ ↦ zero_le_one) <|
      (eventually_ge_atTop 2).mono fun n hn ↦ by
        rw [inv_mul_eq_div, le_div_iff₀' (Real.log_pos one_lt_two), mul_one]
        exact Real.log_le_log zero_lt_two (by exact_mod_cast hn)
  have hnO : (fun n : ℕ ↦ (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
    simpa only [mul_one] using (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).mul h1log
  have hclog : CostIsBigO atTop (fun n : ℕ ↦ Real.log n) size (fun x ↦ Nat.clog 2 (size x)) :=
    CostIsBigO.of_le_nat (F := Nat.clog 2) (fun _ _ hmn ↦ Nat.clog_mono_right 2 hmn)
      (IsBigO.of_eventually_le_mul (2 / Real.log 2) (Eventually.of_forall fun _ ↦ Nat.cast_nonneg _)
        ((eventually_ge_atTop 2).mono fun _ ↦ cast_clog_two_le_mul_log)) fun _ ↦ le_rfl
  exact (((CostIsBigO.of_le_add_mul a b fun _ ↦ le_rfl).trans_isBigO hnO).add
    ((CostIsBigO.id.mul hclog).const_mul c)).mono h

/-- Linearithmic growth `n * Real.log n` is dominated by quadratic growth `n ^ 2` as `n → ∞`. -/
theorem isBigO_mul_log_sq :
    (fun n : ℕ ↦ (n : ℝ) * Real.log n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) :=
  IsBigO.of_eventually_le
    ((eventually_ge_atTop 1).mono fun n hn ↦
      mul_nonneg (Nat.cast_nonneg n) (Real.log_nonneg (by exact_mod_cast hn)))
    ((eventually_ge_atTop 1).mono fun n hn ↦ by
      rw [sq]
      exact mul_le_mul_of_nonneg_left
        (by linarith [Real.log_le_sub_one_of_pos (by exact_mod_cast hn : (0 : ℝ) < n)])
        (Nat.cast_nonneg n))

end Logarithmic

end Cslib.CostIsBigO
