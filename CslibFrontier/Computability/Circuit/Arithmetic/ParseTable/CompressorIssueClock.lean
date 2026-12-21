/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import Cslib.Foundations.Data.Nat.PolynomialBound
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BorderClock
import CslibFrontier.Foundations.Analysis.Asymptotics.PowerAbsorption
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Rpow

/-!
# Public issue costs at the two border clocks

In Section 14 the gap exponent is positive. The three charges are for the compressed
position records, surviving shared bits and original description. The first two
terms save powers of the input length against the larger clock. These savings dominate
the clock gap and any fixed polynomial in the hardware word width, even after rounding
both clocks.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 14, compressing the larger clock][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable
open Filter Real

/-- Every constant multiple of the charged public issue cost eventually fits underneath
the rounded shorter clock, at the literal width and reservation of the border machine. -/
abbrev IssueCostFits (b a z ρ : ℝ) (cost : ℕ → ℕ) : Prop :=
  ∀ C : ℕ, ∀ᶠ n : ℕ in atTop,
      let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
      let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
      let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
      let T := ⌊(R : ℝ) * (n : ℝ) ^ (1 - b)⌋₊
      ∀ ticks : ℕ, (ticks : ℝ) ≤
        ((U : ℝ) * ((n : ℝ) ^ (-(3 * a / 4)) + (n : ℝ) ^ (-z)) + R) * cost w →
        C * ticks ≤ T

/-- Every fixed multiple of the issue bound eventually fits the shorter clock.
The reservation exponent can be chosen before the constant. The three summands charge
compressed position records, surviving arc bits and description words. -/
theorem exists_issue_cost_threshold {b a z : ℝ} (hb : b < 1)
    (ha : 2 * b < 3 * a / 4) (hz : 2 * b < z) {cost : ℕ → ℕ}
    (hcost : PolynomiallyBounded cost) :
    ∃ η : ℝ, 0 < η ∧ ∀ ρ : ℝ, 0 < ρ → ρ < η → IssueCostFits b a z ρ cost := by
  let d := min (3 * a / 4) (min z (1 + b))
  have hd : 2 * b < d := lt_min ha (lt_min hz (by linarith))
  have hd₁ : d ≤ 3 * a / 4 := min_le_left ..
  have hd₂ : d ≤ z := (min_le_right ..).trans (min_le_left ..)
  have hd₃ : d ≤ 1 + b := (min_le_right ..).trans (min_le_right ..)
  let γ := (d - 2 * b) / 2
  have hγ : 0 < γ := by dsimp [γ]; linarith
  have hgap : 1 + b - d + γ < 1 - b := by dsimp [γ]; linarith
  obtain ⟨η, hη, H⟩ := exists_word_cost_threshold hγ hcost
  refine ⟨η, hη, fun ρ hρ hρη C => ?_⟩
  have growth := (show PolynomiallyBounded (fun n => n ^ ⌈-(1 + b)⌉₊) by
    fun_prop).eventually_le_two_pow_ceil_rpow hρ
  filter_upwards [H ρ hρ hρη, eventually_mul_rpow_le_rpow hgap (5 * C),
    growth, eventually_ge_atTop 1] with n H hsave grow hn
  let R : ℕ := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
  let w := ⌈20 * logb 2 ((n : ℝ) * R)⌉₊
  let U := ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊
  have hw : (cost w : ℝ) ≤ (n : ℝ) ^ γ := H
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have hu₁ : (1 : ℝ) ≤ (R : ℝ) * (n : ℝ) ^ (1 + b) := by
    rw [← div_le_iff₀ (by positivity : 0 < (n : ℝ) ^ (1 + b)), one_div, ← rpow_neg hn₀.le]
    refine (rpow_le_rpow_of_exponent_le hn₁ (Nat.le_ceil _)).trans ?_
    rw [rpow_natCast]
    exact_mod_cast grow
  have hu : (U : ℝ) ≤ 2 * ((R : ℝ) * (n : ℝ) ^ (1 + b)) := by
    have := Nat.ceil_lt_add_one (by positivity : 0 ≤ (R : ℝ) * (n : ℝ) ^ (1 + b))
    dsimp [U]
    linarith
  have hα : (n : ℝ) ^ (-(3 * a / 4)) ≤ (n : ℝ) ^ (-d) :=
    rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  have hζ : (n : ℝ) ^ (-z) ≤ (n : ℝ) ^ (-d) := rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  have hpow : (n : ℝ) ^ (1 + b - d) = (n : ℝ) ^ (1 + b) * (n : ℝ) ^ (-d) := by
    rw [sub_eq_add_neg, rpow_add hn₀]
  have hcopy : (R : ℝ) ≤ R * (n : ℝ) ^ (1 + b - d) :=
    le_mul_of_one_le_right (by positivity) (one_le_rpow hn₁ (by linarith))
  have htotal : (U : ℝ) * ((n : ℝ) ^ (-(3 * a / 4)) + (n : ℝ) ^ (-z)) + R ≤
      5 * (R : ℝ) * (n : ℝ) ^ (1 + b - d) := by
    have hrun := mul_le_mul hu (add_le_add hα hζ) (by positivity) (by positivity)
    rw [hpow] at hcopy ⊢
    linarith only [hrun, hcopy]
  change ∀ ticks : ℕ, (ticks : ℝ) ≤ _ * cost w → C * ticks ≤ _
  intro ticks ht
  apply Nat.le_floor
  rw [Nat.cast_mul]
  change (C : ℝ) * ticks ≤ (R : ℝ) * (n : ℝ) ^ (1 - b)
  calc
    (C : ℝ) * ticks ≤ C * ((5 * (R : ℝ) * (n : ℝ) ^ (1 + b - d)) * (n : ℝ) ^ γ) :=
      mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul htotal hw (by positivity) (by positivity)))
        (by positivity)
    _ = R * ((5 * C) * (n : ℝ) ^ (1 + b - d + γ)) := by rw [rpow_add hn₀]; ring
    _ ≤ R * (n : ℝ) ^ (1 - b) := mul_le_mul_of_nonneg_left hsave (by positivity)

end Cslib.Circuits.Arithmetic.ParseTable
