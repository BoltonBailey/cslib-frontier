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

import CslibFrontier.Foundations.Data.Nat.LogTwoRpow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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

open Asymptotics Cslib Filter

namespace Cslib.CostIsBigO

section Combinators

variable {α ι : Type*} [Preorder ι] {l : Filter ι} {size : α → ι}

/-- A cost uniformly bounded by a constant `c : ℕ` is `O(1)` along any filter `l`. -/
theorem const {cost : α → ℕ} (c : ℕ) (hc : ∀ x, cost x ≤ c) :
    CostIsBigO l (fun _ ↦ (1 : ℝ)) size cost := by
  refine CostIsBigO.of_le_nat (F := fun _ ↦ c) monotone_const ?_ hc
  refine IsBigO.of_bound (c : ℝ) (Eventually.of_forall fun _ ↦ ?_)
  simp

/-- Sequential sum of two costs sharing the same asymptotic bound `g`. -/
theorem add {g : ι → ℝ} {cost₁ cost₂ : α → ℕ}
    (h₁ : CostIsBigO l g size cost₁) (h₂ : CostIsBigO l g size cost₂) :
    CostIsBigO l g size (fun x ↦ cost₁ x + cost₂ x) := by
  obtain ⟨f₁, hf₁_mono, hf₁_nn, hf₁_O, hb₁⟩ := h₁
  obtain ⟨f₂, hf₂_mono, hf₂_nn, hf₂_O, hb₂⟩ := h₂
  refine ⟨fun i ↦ f₁ i + f₂ i, hf₁_mono.add hf₂_mono, add_nonneg hf₁_nn hf₂_nn, hf₁_O.add hf₂_O,
    fun x ↦ ?_⟩
  push_cast
  exact add_le_add (hb₁ x) (hb₂ x)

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
  refine ⟨fun i ↦ (c : ℝ) * f i, hf_mono.const_mul (Nat.cast_nonneg c),
    fun i ↦ mul_nonneg (Nat.cast_nonneg c) (hf_nn i), hf_O.const_mul_left (c : ℝ), fun x ↦ ?_⟩
  push_cast
  exact mul_le_mul_of_nonneg_left (hb x) (Nat.cast_nonneg c)

/-- Product of two `CostIsBigO` bounds yields a `CostIsBigO` bound for `fun i ↦ g₁ i * g₂ i`. -/
theorem mul {g₁ g₂ : ι → ℝ} {cost₁ cost₂ : α → ℕ}
    (h₁ : CostIsBigO l g₁ size cost₁) (h₂ : CostIsBigO l g₂ size cost₂) :
    CostIsBigO l (fun i ↦ g₁ i * g₂ i) size (fun x ↦ cost₁ x * cost₂ x) := by
  obtain ⟨f₁, hf₁_mono, hf₁_nn, hf₁_O, hb₁⟩ := h₁
  obtain ⟨f₂, hf₂_mono, hf₂_nn, hf₂_O, hb₂⟩ := h₂
  refine ⟨fun i ↦ f₁ i * f₂ i, hf₁_mono.mul hf₂_mono hf₁_nn hf₂_nn,
    fun i ↦ mul_nonneg (hf₁_nn i) (hf₂_nn i), hf₁_O.mul hf₂_O, fun x ↦ ?_⟩
  push_cast
  exact mul_le_mul (hb₁ x) (hb₂ x) (Nat.cast_nonneg _) (hf₁_nn (size x))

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
  have hlog_ge : ∀ {n : ℕ}, 2 ≤ n → Real.log 2 ≤ Real.log n := fun hn ↦
    Real.log_le_log zero_lt_two (by exact_mod_cast hn)
  have hconst : CostIsBigO atTop (fun _ : ℕ ↦ (1 : ℝ)) size (fun _ ↦ a) :=
    CostIsBigO.const a (fun _ ↦ le_rfl)
  have hlin : CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ)) size (fun x ↦ b * size x) :=
    (CostIsBigO.of_le_nat (F := id) monotone_id (isBigO_refl _ _) (fun _ ↦ le_rfl)).const_mul b
  have hclog : CostIsBigO atTop (fun n : ℕ ↦ Real.log n) size (fun x ↦ Nat.clog 2 (size x)) := by
    refine CostIsBigO.of_le_nat (F := Nat.clog 2) (fun _ _ hmn ↦ Nat.clog_mono_right 2 hmn) ?_
      (fun _ ↦ le_rfl)
    refine IsBigO.of_bound (2 / Real.log 2) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlogn_nn : 0 ≤ Real.log n := le_trans (Real.log_pos one_lt_two).le (hlog_ge hn)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hlogn_nn]
    exact cast_clog_two_le_mul_log hn
  have hterm : CostIsBigO atTop (fun n : ℕ ↦ (n : ℝ) * Real.log n) size
      (fun x ↦ c * (size x * Nat.clog 2 (size x))) :=
    ((CostIsBigO.of_le_nat (F := id) monotone_id (isBigO_refl _ _) (fun _ ↦ le_rfl)).mul
      hclog).const_mul c
  have h1O : (fun _ : ℕ ↦ (1 : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
    refine IsBigO.of_bound (1 / Real.log 2) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hlogn_nn : 0 ≤ Real.log n := le_trans hlog2.le (hlog_ge hn)
    rw [Real.norm_of_nonneg zero_le_one, Real.norm_of_nonneg (by positivity),
      one_div_mul_eq_div, le_div_iff₀ hlog2, one_mul]
    exact (hlog_ge hn).trans (le_mul_of_one_le_left hlogn_nn hn1)
  have hnO : (fun n : ℕ ↦ (n : ℝ)) =O[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
    refine IsBigO.of_bound (1 / Real.log 2) ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlogn_nn : 0 ≤ Real.log n := le_trans hlog2.le (hlog_ge hn)
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      one_div_mul_eq_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left (hlog_ge hn) (Nat.cast_nonneg n)
  obtain ⟨f, hmono, hnn, hO, hle⟩ :=
    CostIsBigO.add (CostIsBigO.add_of_isBigO hconst hlin h1O hnO) hterm
  exact ⟨f, hmono, hnn, hO, fun x ↦ le_trans (Nat.cast_le.mpr (h x)) (hle x)⟩

/-- Linearithmic growth `n * Real.log n` is dominated by quadratic growth `n ^ 2` as `n → ∞`. -/
theorem isBigO_mul_log_sq :
    (fun n : ℕ ↦ (n : ℝ) * Real.log n) =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hlog_le : Real.log n ≤ (n : ℝ) := by
    have hsub := Real.log_le_sub_one_of_pos hn_pos
    linarith
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul, sq]
  exact mul_le_mul_of_nonneg_left hlog_le hn_pos.le

end Logarithmic

end Cslib.CostIsBigO
