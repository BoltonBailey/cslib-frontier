/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordInput
public import CslibFrontier.Computability.WordRAM.Randomized.GuessFrame.PackedWords
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.BorderClock
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure

/-!
# The public-slot coefficient evaluator fits the larger border clock

The processor scan includes all native draws, all verification passes and the final halt.
The separate dense parameter pass is polynomial in the auxiliary input size.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 16 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier

open Cslib.WordRAM Cslib.WordRAM.GuessFrame

/-- Generate six words per record, verify the entire input and halt. -/
@[expose] def pathTicks (w s n k p : ℕ) : ℕ :=
  PackedWords.ticks w (p * k * 6) + ticks s n k p + 1

/-- Generating every bit and checking the entire certificate costs at most a linear scan
of its processor words plus the dense parameter pass. -/
theorem pathTicks_parse_le (w s n p : ℕ) (hn : 0 < n) :
    pathTicks w s n (2 * n - 1) p ≤
      p * n * (84 * w + 398) + 14 * counterSpan (n * 2) s n + 19 := by
  have ht := ticks_parse_le s n p
  have hlen : p * (2 * n - 1) * 6 ≤ p * (2 * n) * 6 := by
    gcongr
    omega
  have hg := Nat.mul_le_mul_left (7 * w + 9) hlen
  have hp := Nat.mul_le_mul_left (60 * p) (show 1 ≤ n from hn)
  unfold pathTicks PackedWords.ticks
  nlinarith only [ht, hg, hp]

open Filter Real in
/-- In the border reservation, any number of processors bounded by `R` times a fixed polynomial
in the native word width admits the actual larger-clock coefficient evaluator, including
every public guess and halt. The choice of the reservation exponent is uniform in the
smaller border exponent and in any additional polynomial auxiliary work. -/
theorem exists_large_clock {b : ℝ} (hb : 0 < b) (processors : ℕ → ℕ)
    (hp : PolynomiallyBounded processors) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < b ∧
      ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ aux : ℕ → ℕ, PolynomiallyBounded aux →
        ∀ᶠ n : ℕ in atTop,
          let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
          let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
          let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
          ∀ p ≤ R * processors w, pathTicks w s n (2 * n - 1) p + aux (s + n + w) ≤
            ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ := by
  let cost (w : ℕ) := processors w * (84 * w + 398)
  have hcost : PolynomiallyBounded cost := by
    dsimp [cost]
    fun_prop
  obtain ⟨ρ, pos, small, cap⟩ := exists_border_scan_large_clock hb hcost
  refine ⟨ρ, pos, small, fun σ hσ hσρ aux haux => ?_⟩
  let work (M : ℕ) := 14 * counterSpan (M * 2) M M + 19 + aux M
  have hwork : PolynomiallyBounded work := by
    dsimp [work, counterSpan]
    fun_prop
  filter_upwards [cap σ hσ hσρ work hwork, eventually_ge_atTop 1] with n hclock hn
  let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
  let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
  let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
  let M := s + n + w
  change R * n * cost w + work M ≤ _ at hclock
  change ∀ p ≤ R * processors w, pathTicks w s n (2 * n - 1) p + aux M ≤ _
  intro p hproc
  have hsM : s ≤ M := by omega
  have hnM : n ≤ M := by omega
  have span : counterSpan (n * 2) s n ≤ counterSpan (M * 2) M M := by
    unfold counterSpan
    gcongr
  have ht := pathTicks_parse_le w s n p hn
  have hc : p * n * (84 * w + 398) ≤ R * n * cost w := by
    calc
      _ ≤ (R * processors w) * n * (84 * w + 398) := by gcongr
      _ = _ := by
        unfold cost
        ring
  refine le_trans ?_ hclock
  unfold work
  omega

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeVerifier
