/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.LogSpaceDerandomization.Estimator.LineError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Payment of the errors of the children

The allowance of a task decreases with its budget and increases with its rates and its rank. A child
of smaller rank, read at a smaller budget, pays for the change of the scale and of the source.

## Main definitions

* `allowance`: the allowed error of a task, up to a constant.

## Main results

* `pays_allowance`: the payment by a child.
* `one_le_allowance`: a task whose precision is not positive may have any bounded error.

## References

* [OpenAI, *Exact Derandomization of Logarithmic Space: L = RL = BPL*][OpenAI2026LogSpace],
  (7.8)–(7.10) (preprint, not peer reviewed), there with eighth powers.
-/

public section

namespace Matrix.HierarchyParams.H4RankEnvironment

open Cslib.LogSpaceEstimation

/-- The allowance of a task of rank `r`, terminal exponent `a` and source exponent `u`, at budget
`M`. -/
@[expose] noncomputable def allowance (A M r a u : ℕ) : ℝ :=
  (2 : ℝ) ^ (-precision 16 A M r (rate a) (rate u))

theorem allowance_pos (A M r a u : ℕ) : 0 < allowance A M r a u := by
  unfold allowance; positivity

private theorem precision_rate (A M r a u : ℕ) :
    precision 16 A M r (rate a) (rate u) = M / 16 - 2 * a - 2 * u - A * r := by
  rw [precision, logb_rate, logb_rate]
  ring

theorem allowance_eq (A M r a u : ℕ) :
    allowance A M r a u = (2 : ℝ) ^ (2 * (a : ℝ) + 2 * u + A * r - M / 16) := by
  rw [allowance, precision_rate]
  congr 1
  ring

/-- A task is open if its precision is positive. -/
@[expose] def Open (A M r a u : ℕ) : Prop := 16 * (2 * a + 2 * u + A * r) < M

instance (A M r a u : ℕ) : Decidable (Open A M r a u) :=
  inferInstanceAs (Decidable (_ < _))

/-- A closed task may have a constant error. -/
theorem one_le_allowance {A M r a u : ℕ} (h : ¬Open A M r a u) : 1 ≤ allowance A M r a u := by
  rw [allowance_eq]
  refine Real.one_le_rpow (by norm_num) ?_
  have h' : (M : ℝ) ≤ 16 * (2 * a + 2 * u + A * r) := by
    exact_mod_cast not_lt.1 h
  linarith

/-- The cost of a smaller source exponent, in norms. -/
theorem rate_div_rpow (u u' : ℕ) : (rate u' / rate u) ^ (4⁻¹ : ℝ) = (2 : ℝ) ^ ((u : ℝ) - u') := by
  rw [rate_div_eq, ← Real.rpow_mul (by norm_num)]
  congr 1
  simp only [lineOffset]
  push_cast
  ring

/-- **The payment by a child.** The child has a smaller rank, a source that is not narrower and a
terminal that is narrower than the scale by at most `pad`. Its error includes the cost of the change
of the source. -/
theorem pays_allowance {A M r r' a a' k u u' pad : ℕ} (hr : r' + 1 ≤ r) (hu : u' ≤ u)
    (ha : a' ≤ k + pad) : Pays M (lineOffset a k) (4 ^ pad * (2 ^ A)⁻¹ * allowance A M r a u)
      fun m => (2 : ℝ) ^ ((u : ℝ) - u') * allowance A m r' a' u' := by
  intro m _
  have ha0 := rate_pos a
  have hu0 := rate_pos u
  have hpad : rate (k + pad) = rate pad * rate k := by
    rw [rate, rate, rate, pow_add, mul_inv, mul_pow, mul_comm]
  have hoff : Real.logb 2 (rate k / rate a) = ((lineOffset a k : ℤ) : ℝ) := by
    rw [rate_div_eq, Real.logb_rpow (by norm_num) (by norm_num)]
  have h := child_cost_mul_accuracy_le_of_rate_le (s := 4) (K := 16) (A := A) (by norm_num)
    (Nat.cast_nonneg A) M m r r' hr ha0 (rate_pos k) (rate_pos pad) (hpad ▸ rate_antitone ha) hu0
    (rate_antitone hu)
  rw [hoff, scaleMargin_four, logb_rate] at h
  have hcost : (2 : ℝ) ^ (Real.logb 2 (rate u' / rate u) / 4) = (2 : ℝ) ^ ((u : ℝ) - u') := by
    rw [Real.logb_div (rate_pos _).ne' hu0.ne', logb_rate, logb_rate]
    congr 1
    ring
  have h4 : (4 : ℝ) ^ pad = (2 : ℝ) ^ (-(-(4 * (pad : ℝ))) / 2) := by
    rw [show -(-(4 * (pad : ℝ))) / 2 = 2 * (pad : ℝ) by ring, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
    norm_num
  have hAinv : ((2 : ℝ) ^ A)⁻¹ = (2 : ℝ) ^ (-(A : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [hcost] at h
  dsimp only
  rw [← mul_assoc, allowance, allowance, h4, hAinv]
  refine h.trans_eq ?_
  simp only [← Real.rpow_add two_pos]
  congr 1
  ring

/-- The allowance of a child of the same scale, for an error that is not scheduled. -/
theorem allowance_le {A M r r' a a' u u' pad : ℕ} (hr : r' + 1 ≤ r) (hu : u' ≤ u)
    (ha : a' ≤ a + pad) (m : ℕ) (hm : M ≤ m + 16) : (2 : ℝ) ^ ((u : ℝ) - u') *
      allowance A m r' a' u' ≤ 2 * (4 ^ pad * (2 ^ A)⁻¹ * allowance A M r a u) := by
  have hu' : (u' : ℝ) ≤ u := by exact_mod_cast hu
  have ha' : (a' : ℝ) ≤ a + pad := by exact_mod_cast ha
  have hr' : (r' : ℝ) + 1 ≤ r := by exact_mod_cast hr
  have hm' : (M : ℝ) ≤ m + 16 := by exact_mod_cast hm
  have hA : (0 : ℝ) ≤ A := Nat.cast_nonneg A
  have hrA : (A : ℝ) * r' + A ≤ A * r := by nlinarith
  have h4 : (4 : ℝ) ^ pad = (2 : ℝ) ^ (2 * (pad : ℝ)) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
    norm_num
  have hAinv : ((2 : ℝ) ^ A)⁻¹ = (2 : ℝ) ^ (-(A : ℝ)) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
  rw [allowance_eq, allowance_eq, h4, hAinv, ← Real.rpow_add (by norm_num),
    ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
  have h2 (x : ℝ) : 2 * (2 : ℝ) ^ x = (2 : ℝ) ^ (1 + x) := by
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  rw [h2]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  linarith

end Matrix.HierarchyParams.H4RankEnvironment
