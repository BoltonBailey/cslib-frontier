/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.ProductError
public import CslibFrontier.Foundations.Data.Finset.KthLargest
import CslibFrontier.Foundations.Data.Finset.KthLargest.Moment
import CslibFrontier.Foundations.Data.Finset.KthLargest.Stability
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The root error of a gated table

A table is multiplied by a gate that depends on the terminal vertex only. If both gated tables
have few nonzero entries in every column, the error of the gate is counted a bounded number of
times per terminal. The weight of the source changes from `u` to the weight `f` of the gate.

## Main results

* `Cslib.rootDistPow_mul_gate_le`: the root error of a gated table.
* `Cslib.vertexNormPow_gate_le`: the error of a gate that is a function of the `k`-th largest entry
  of a column.
-/

public section

open Finset
open scoped BigOperators

namespace Cslib

variable {Ω V : Type*} [Fintype Ω] [Fintype V] {s : ℕ} {N u f : ℝ} {X Y : Ω → V → Prop}
  [∀ σ x, Decidable (X σ x)] [∀ σ y, Decidable (Y σ y)]

/-- **The root error of a gated table.** The gates have values in `[0, 1]`, the second table is
bounded by `C`, and both gated tables have at most `K` nonzero entries in every column. -/
theorem rootDistPow_mul_gate_le (hs : s ≠ 0) (hN : 0 < N) (hu : 0 < u) (hf : 0 < f) {C : ℝ}
    {K : ℕ} {A A' : Ω → V → V → ℝ} {w w' : Ω → V → ℝ} (hA : ∀ σ x y, 0 ≤ A σ x y)
    (hA' : ∀ σ x y, A' σ x y ∈ Set.Icc 0 C) (hw : ∀ σ y, w σ y ∈ Set.Icc 0 1)
    (hw' : ∀ σ y, w' σ y ∈ Set.Icc 0 1)
    (hcol : ∀ σ y, Y σ y → #{x ∈ ({x | X σ x} : Finset V) | A σ x y * w σ y ≠ 0} ≤ K)
    (hcol' : ∀ σ y, Y σ y → #{x ∈ ({x | X σ x} : Finset V) | A' σ x y * w' σ y ≠ 0} ≤ K) :
    rootDistPow s N u X Y (fun σ x y => A σ x y * w σ y) (fun σ x y => A' σ x y * w' σ y) ≤
      2 ^ (s - 1) * (rootDistPow s N u X Y A A' + C * (2 * K * (f / u) *
        vertexNormPow s N f Y fun σ y => w σ y ^ (s⁻¹ : ℝ) - w' σ y ^ (s⁻¹ : ℝ))) := by
  classical
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨σ₀⟩⟩
  · simp [rootDistPow, rowNormPow, vertexNormPow]
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v₀⟩⟩
  · simp [rootDistPow, rowNormPow, vertexNormPow]
  have hC : 0 ≤ C := (hA' σ₀ v₀ v₀).1.trans (hA' σ₀ v₀ v₀).2
  let E (σ : Ω) (x y : V) : Prop := A σ x y * w σ y ≠ 0 ∨ A' σ x y * w' σ y ≠ 0
  let v (σ : Ω) (y : V) : ℝ := w σ y ^ (s⁻¹ : ℝ) - w' σ y ^ (s⁻¹ : ℝ)
  have hs' : (0 : ℝ) < (s⁻¹ : ℝ) := by positivity
  have hpoint (σ : Ω) (x y : V) :
      |(A σ x y * w σ y) ^ (s⁻¹ : ℝ) - (A' σ x y * w' σ y) ^ (s⁻¹ : ℝ)| ^ s ≤
        2 ^ (s - 1) * (|A σ x y ^ (s⁻¹ : ℝ) - A' σ x y ^ (s⁻¹ : ℝ)| ^ s +
          C * if E σ x y then |v σ y| ^ s else 0) := by
    by_cases hE : E σ x y
    · rw [ite_eq_left hE]
      refine (root_mul_sub_pow_le hs (hA σ x y) (hA' σ x y).1 (hw σ y).1 (hw' σ y).1).trans ?_
      refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
      · exact mul_le_of_le_one_left (by positivity) (hw σ y).2
      · exact mul_le_mul_of_nonneg_right (hA' σ x y).2 (by positivity)
    · obtain ⟨h₁, h₂⟩ := not_or.1 hE
      rw [ite_eq_right hE, mul_zero, add_zero, not_not.1 h₁, not_not.1 h₂, sub_self, abs_zero,
        zero_pow hs]
      positivity
  have hrelease := sourceRelease_le_vertexNormPow (X := X) (Z := Y) (s := s) (K := 2 * K) hN hu hf E
    (fun σ y hy => by
      rw [filter_or]
      exact (card_union_le _ _).trans (by have := hcol σ y hy; have := hcol' σ y hy; omega)) v
  calc rootDistPow s N u X Y (fun σ x y => A σ x y * w σ y) (fun σ x y => A' σ x y * w' σ y)
      ≤ (N * u)⁻¹ * 𝔼 σ, ∑ x ∈ ({x | X σ x} : Finset V), ∑ y ∈ ({y | Y σ y} : Finset V),
        2 ^ (s - 1) * (|A σ x y ^ (s⁻¹ : ℝ) - A' σ x y ^ (s⁻¹ : ℝ)| ^ s +
          C * if E σ x y then |v σ y| ^ s else 0) :=
        mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => sum_le_sum fun x _ =>
          sum_le_sum fun y _ => hpoint σ x y) (by positivity)
    _ = 2 ^ (s - 1) * (rootDistPow s N u X Y A A' + C * ((N * u)⁻¹ * 𝔼 σ,
        ∑ x ∈ ({x | X σ x} : Finset V), ∑ y ∈ ({y | Y σ y} : Finset V) with E σ x y,
          |v σ y| ^ s)) := by
        simp only [rootDistPow, rowNormPow, sum_add_distrib, expect_add_distrib, ← mul_sum,
          ← mul_expect, sum_filter (E _ _)]
        ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left (add_le_add_right
          (mul_le_mul_of_nonneg_left ?_ hC) _) (by positivity)
        exact_mod_cast hrelease

/-- **The error of a rank gate.** If the root of the gate is a Lipschitz function of the `k`-th
largest entry of the column, its error is bounded by the error of the entries. -/
theorem vertexNormPow_gate_le (hs : s ≠ 0) (hN : 0 < N) (hu : 0 < u) (hf : 0 < f) {k : ℕ}
    (hk : 0 < k) {L : ℝ} (hL : 0 ≤ L) {τ : ℝ → ℝ} (hτ : ∀ a b, |τ a - τ b| ≤ L * |a - b|)
    (I I' : Ω → V → V → ℝ) :
    (f / u) * vertexNormPow s N f Y (fun σ y =>
        τ (kthLargest k {x | X σ x} fun x => I σ x y) -
          τ (kthLargest k {x | X σ x} fun x => I' σ x y)) ≤
      L ^ s * rowNormPow s N u X Y fun σ x y => I σ x y - I' σ x y := by
  have hpoint (σ : Ω) (y : V) :
      |τ (kthLargest k {x | X σ x} fun x => I σ x y) -
        τ (kthLargest k {x | X σ x} fun x => I' σ x y)| ^ s ≤
        L ^ s * ∑ x ∈ ({x | X σ x} : Finset V), |I σ x y - I' σ x y| ^ s := by
    calc _ ≤ (L * kthLargest 1 {x | X σ x} fun x => |I σ x y - I' σ x y|) ^ s :=
          pow_le_pow_left₀ (abs_nonneg _) ((hτ _ _).trans
            (mul_le_mul_of_nonneg_left (abs_kthLargest_sub_le_kthLargest_one hk _ _ _) hL)) s
      _ ≤ _ := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h := abs_kthLargest_pow_le_sum ({x | X σ x} : Finset V)
            (fun x => I σ x y - I' σ x y) hs
          rwa [abs_of_nonneg kthLargest_nonneg] at h
  calc _ = (N * u)⁻¹ * 𝔼 σ, ∑ y ∈ ({y | Y σ y} : Finset V),
        |τ (kthLargest k {x | X σ x} fun x => I σ x y) -
          τ (kthLargest k {x | X σ x} fun x => I' σ x y)| ^ s := by
        rw [vertexNormPow]; field_simp
    _ ≤ (N * u)⁻¹ * 𝔼 σ, ∑ y ∈ ({y | Y σ y} : Finset V),
        L ^ s * ∑ x ∈ ({x | X σ x} : Finset V), |I σ x y - I' σ x y| ^ s :=
      mul_le_mul_of_nonneg_left (expect_le_expect fun σ _ => sum_le_sum fun y _ => hpoint σ y)
        (by positivity)
    _ = _ := by
      simp only [rowNormPow, ← mul_sum, ← mul_expect]
      rw [mul_left_comm]
      congr 3
      funext σ
      exact sum_comm

end Cslib
