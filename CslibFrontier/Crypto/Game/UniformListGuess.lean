/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.BitString
import CslibFrontier.Crypto.Negligible.InversePolynomial
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Guessing and non-indistinguishability bounds for uniform bit lists

Exact success-probability and asymptotic non-indistinguishability helpers for games where an
adversary checks equality between an independent uniform `n`-bit word (`BitString.uniformList n`)
and a length-`n` target drawn from an auxiliary distribution.

## Main results

* `Cslib.Crypto.Game.succProbability_bind_uniformList_beq`: comparing a uniform `n`-bit word
  against a length-`n` target drawn from `μ` accepts with exact probability `(2 ^ n : ℝ≥0)⁻¹`.
* `Cslib.Crypto.Game.succProbability_uniformList_beq_le_half`: a uniform `m`-bit word equals any
  fixed target word with probability at most `1 / 2` whenever `1 ≤ m`.
* `Cslib.Crypto.Game.not_negligible_one_sub_inv_two_pow`: `1 - (2 ^ n : ℝ≥0)⁻¹` is not negligible.
* `Cslib.Crypto.Game.not_indistinguishable_of_pure_true_uniformList`: any admissible adversary
  that outputs `true` with certainty in `real` while testing equality with an independent uniform
  `n`-bit word in `ideal` refutes `Game.Indistinguishable`.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped ENNReal NNReal

/-- Comparing an independent uniform `n`-bit word against a length-`n` target `target x` drawn
from `μ` accepts with exact probability `(2 ^ n : ℝ≥0)⁻¹`. -/
theorem succProbability_bind_uniformList_beq {α : Type*} (μ : PMF α) (n : ℕ)
    (target : α → List Bool) (htarget : ∀ x ∈ μ.support, (target x).length = n) :
    succProbability (μ.bind fun x => (BitString.uniformList n).bind fun y =>
      PMF.pure (target x == y)) = (2 ^ n : ℝ≥0)⁻¹ := by
  rw [succProbability, PMF.bind_apply]
  have hcongr (x : α) :
      μ x * ((BitString.uniformList n).bind fun y => PMF.pure (target x == y)) true =
        μ x * (((2 ^ n : ℝ≥0)⁻¹ : ℝ≥0) : ENNReal) := by
    by_cases hx : x ∈ μ.support
    · have hbeq : (fun y : List Bool => PMF.pure (target x == y)) =
          (fun y : List Bool => PMF.pure (decide (target x = y))) :=
        funext fun y => congrArg PMF.pure (Bool.eq_iff_iff.mpr (by simp))
      rw [hbeq, Probability.PMF.bind_pure_decide_eq_apply_true, BitString.uniformList_apply,
        ite_eq_left (htarget x hx)]
      simp [ENNReal.coe_inv]
    · rw [(PMF.apply_eq_zero_iff μ x).mpr hx, zero_mul, zero_mul]
  simp_rw [hcongr]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toNNReal_coe]

/-- A uniform `m`-bit string equals any fixed target word with probability at most `1 / 2` whenever
`1 ≤ m`. -/
theorem succProbability_uniformList_beq_le_half {m : ℕ} (hm : 1 ≤ m) (target : List Bool) :
    succProbability ((BitString.uniformList m).bind fun k => PMF.pure (target == k)) ≤ 1 / 2 := by
  rw [succProbability, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]
  have hbeq : (fun k : List Bool => PMF.pure (target == k)) =
      (fun k : List Bool => PMF.pure (decide (target = k))) :=
    funext fun k => congrArg PMF.pure (Bool.eq_iff_iff.mpr (by simp))
  rw [hbeq, Probability.PMF.bind_pure_decide_eq_apply_true]
  refine (BitString.uniformList_apply_le m target).trans ?_
  have h2le : (2 : ℝ≥0∞) ≤ 2 ^ m := by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2) hm
  simpa only [one_div, ENNReal.coe_inv (by norm_num : (2 : ℝ≥0) ≠ 0),
    ENNReal.coe_ofNat] using ENNReal.inv_le_inv.mpr h2le

/-- Any sequence equal to `1 - (2 ^ n : ℝ≥0)⁻¹` is not negligible (`≥ 1 / 2` for all `n ≥ 1`). -/
theorem not_negligible_one_sub_inv_two_pow {f : ℕ → ℝ≥0}
    (hf : ∀ n, f n = 1 - (2 ^ n : ℝ≥0)⁻¹) : ¬ Negligible f := by
  refine not_negligible_of_eventually_ge (c := (1 / 2 : ℝ≥0)) (by norm_num) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hinv : (2 ^ n : ℝ≥0)⁻¹ ≤ (1 / 2 : ℝ≥0) := by
    rw [one_div]
    exact inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_self_pow (by omega : n ≠ 0) 2)
  rw [hf n]
  exact le_tsub_of_add_le_right ((add_le_add le_rfl hinv).trans_eq (by norm_num))

/-- If an admissible adversary `A` outputs `true` with certainty in `real` while in `ideal` it
tests equality between a length-`n` target drawn from `μ n` and an independent uniform `n`-bit
word, then `real` and `ideal` are not computationally indistinguishable. -/
theorem not_indistinguishable_of_pure_true_uniformList {Adv : Type*}
    {admissible : Adv → Prop} {real ideal : Adv → ℕ → Game} {A : Adv}
    (hA : admissible A) {α : ℕ → Type*} (μ : ∀ n, PMF (α n))
    (target : ∀ n, α n → List Bool)
    (htarget : ∀ n x, x ∈ (μ n).support → (target n x).length = n)
    (hreal : ∀ n, real A n = PMF.pure true)
    (hideal : ∀ n, ideal A n = (μ n).bind fun x =>
      (BitString.uniformList n).bind fun y => PMF.pure (target n x == y)) :
    ¬ Game.Indistinguishable real ideal admissible := fun hsec =>
  not_negligible_one_sub_inv_two_pow (fun n => by
    rw [hreal n, hideal n, Game.advantage_pure_true_left, Game.failProbability_eq,
      succProbability_bind_uniformList_beq (μ n) n (target n) (htarget n)]) (hsec A hA)

end Cslib.Crypto.Game
