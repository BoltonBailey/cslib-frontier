/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.AcceptCount
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Machine.Nondeterministic

/-!
# Accepting choice strings of a fair-coin table

A closed fair-coin table `Turing.MultiTapePTM k Bool State` is the binary-choice normal form of a
machine: a run is a deterministic replay of a list of choice bits, one bit per live step. When
both branches of an instruction agree, its bit is ignored, and a halted configuration ignores all
further bits (`Turing.MultiTapePTM.stepCoins`). So every run on `τ` bits is padded to exactly `τ`
steps. A nondeterministic machine with finitely many states and a binary alphabet is put in this
form by its choice table `Turing.MultiTapeNTM.choiceTable`, which encodes each choice in binary and
rejects at a stuck configuration.

The *accepting count* `Turing.MultiTapePTM.acceptCount machine input τ` is the number of bit
strings `y ∈ {0,1}^τ` on which the table emits `[true]` on `input`: the count `A_M(x)` of the
counting simulations of nondeterministic and probabilistic time. It is the generic count
`Cslib.Complexity.acceptCount` of the replay predicate, so the elementary lemmas about that count
(`Cslib.Complexity.acceptCount_le_two_pow`, `Cslib.Complexity.acceptCount_pos_iff`, …) apply
to it directly. Its fraction of all `2 ^ τ`
strings is exactly the probability that the closed fair-coin run outputs `[true]`
(`Turing.MultiTapePTM.eval_runClosed_apply_eq_acceptCount`). The membership characterizations
for nondeterministic and bounded-error deciders are in
`CslibFrontier.Computability.Complexity.Classes.Time.AcceptCount`.

## Main definitions

* `Turing.MultiTapePTM.acceptCount`: the number of accepting choice strings of a given length.

## Main results

* `Turing.MultiTapePTM.eval_runClosed_apply_eq_acceptCount`: the probability of output `[true]`
  is the accepting count divided by `2 ^ τ`.
* `Turing.MultiTapePTM.half_lt_eval_runClosed_apply_iff`: strict majority acceptance, as an
  integer comparison `2 ^ τ < 2 * acceptCount`.
* `Turing.MultiTapePTM.eval_runClosed_apply_ne_inv`: no closed fair-coin run emits any word with
  probability `m⁻¹` when `m` is divisible by an odd prime.
* `Turing.MultiTapePTM.runClosedCoins_eq_output_stepCoins`: the replay on upstream
  configurations.
-/

public section

namespace Turing.MultiTapePTM

open Cslib Cslib.Probability
open scoped ENNReal

variable {k : ℕ} {State : Type} (machine : MultiTapePTM k Bool State) (input : List Bool)
  (τ : ℕ)

/-- **The accepting count** `A_M(x)`: the number of choice strings `y ∈ {0,1}^τ` replaying
which the closed fair-coin table emits `[true]` on `input`. -/
abbrev acceptCount : ℕ :=
  Complexity.acceptCount
    (fun p : List Bool × List Bool => decide (machine.runClosedCoins p.2 p.1 = [true])) input τ

/-- **Acceptance probability is the accepting fraction.** The closed fair-coin run with clock
`τ` outputs `[true]` with probability `acceptCount / 2 ^ τ`. -/
theorem eval_runClosed_apply_eq_acceptCount :
    ProbComp.eval (machine.runClosed τ input) [true] =
      (machine.acceptCount input τ : ℝ≥0∞) / 2 ^ τ := by
  rw [eval_runClosed_eq_map_coins, BitString.uniformList_map_apply]
  simp only [Complexity.acceptCount, decide_eq_true_eq]

/-- **Strict majority acceptance** is the integer comparison `2 ^ τ < 2 * acceptCount`. -/
theorem half_lt_eval_runClosed_apply_iff :
    2⁻¹ < ProbComp.eval (machine.runClosed τ input) [true] ↔
      2 ^ τ < 2 * machine.acceptCount input τ := by
  rw [eval_runClosed_apply_eq_acceptCount, ENNReal.lt_div_iff_mul_lt (by simp) (by simp),
    ← ENNReal.div_eq_inv_mul, ENNReal.div_lt_iff (by simp) (by simp), mul_comm]
  exact_mod_cast Iff.rfl

/-- **Non-dyadic point masses are unreachable.** No closed fair-coin run emits any word `w` with
probability `m⁻¹` when `m` is divisible by an odd prime `p`. -/
theorem eval_runClosed_apply_ne_inv (w : List Bool) {m p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hpm : p ∣ m) :
    ProbComp.eval (machine.runClosed τ input) w ≠ (m : ℝ≥0∞)⁻¹ := by
  intro heq
  rw [eval_runClosed_eq_map_coins, BitString.uniformList_map_apply] at heq
  set c := (Finset.univ.filter fun r : Fin τ → Bool =>
    machine.runClosedCoins (List.ofFn r) input = w).card
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Nat.cast_zero, ENNReal.inv_zero] at heq
    exact ENNReal.div_ne_top (ENNReal.natCast_ne_top c) (by simp) heq
  have h1 : (2 : ℝ≥0∞) ^ τ * (m : ℝ≥0∞)⁻¹ = (c : ℝ≥0∞) :=
    (ENNReal.eq_div_iff (by simp) (ENNReal.pow_ne_top ENNReal.ofNat_ne_top)).mp heq.symm
  have h2 : (2 : ℝ≥0∞) ^ τ = (m : ℝ≥0∞) * (c : ℝ≥0∞) := by
    rw [← h1, mul_comm ((2 : ℝ≥0∞) ^ τ), ← mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hm0) (ENNReal.natCast_ne_top m), one_mul]
  have hnat : 2 ^ τ = m * c := by exact_mod_cast h2
  have hdvd : p ∣ 2 ^ τ := hpm.trans ⟨c, hnat⟩
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hdvd))

/-- The replay on the configurations of the shared interpreter is the replay on upstream
configurations, by deterministic steps under each coin. -/
theorem runClosedCoins_eq_output_stepCoins (coins : List Bool) :
    machine.runClosedCoins coins input =
      (machine.stepCoins coins (Cfg.init machine.initial input)).output := by
  rw [runClosedCoins, tapes_runClosedConfigFromCoins]
  rfl

end Turing.MultiTapePTM
