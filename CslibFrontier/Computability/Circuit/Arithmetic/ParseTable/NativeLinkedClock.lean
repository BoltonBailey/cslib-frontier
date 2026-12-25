/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeLinkedRecordPath
import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeRecordWidth

/-!
# The linked coefficient evaluator at the border's clock and word width

The public program samples the whole matching and its record arrays. One reservation
exponent suffices both for all its instructions and for every workspace address, processor
count, stride and degree-bounded exponent in the packed input. The estimate leaves room
for any fixed polynomial auxiliary cost in the border parameters.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Sections 16 and 19][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked

open Cslib.WordRAM Cslib.WordRAM.RegisterTrace.Compiler Cslib.WordRAM.GuessFrame
open NativeVerifier Filter Real

/-- Each endpoint record, including a repeated site, fits the doubled-processor budget
when at most one record is used per slot. -/
private theorem linked_ticks_le {p n links : ℕ} (count : links ≤ p * n) (w s k : ℕ) :
    pathTicks w s n k p links ≤ NativeVerifier.pathTicks w s n k (2 * p) + 2 := by
  have hl := Nat.mul_le_mul_left 20 count
  unfold pathTicks LinkerWords.ticks NativeVerifier.pathTicks PackedWords.ticks
  rw [ticks_eq, ticks_eq]
  linarith only [hl, Nat.zero_le ((7 * w + 9) * (p * k * 6)), Nat.zero_le (104 * k * p),
    Nat.zero_le (2 * n * p), Nat.zero_le (60 * p)]

/-- With at most one link per slot, the linker pass and the full certificate check take at most
`84 * w + 418` ticks per slot, plus 14 ticks per dense parameter and 21 fixed ticks. -/
theorem pathTicks_le_of_links_le (w s : ℕ) {n p links : ℕ} (hn : 0 < n) (count : links ≤ p * n) :
    pathTicks w s n (2 * n - 1) p links ≤
      p * n * (84 * w + 418) + 14 * counterSpan (n * 2) s n + 21 := by
  have h := NativeVerifier.pathTicks_parse_le w s n p hn
  have hl := Nat.mul_le_mul_left 20 count
  unfold pathTicks LinkerWords.ticks
  rw [show p * n * (84 * w + 418) = p * n * (84 * w + 398) + 20 * (p * n) by ring]
  omega

/-- One reservation exponent covers every link count up to the number of slots. -/
theorem exists_large_clock_of_links_le {b : ℝ} (hb : 0 < b) (processors : ℕ → ℕ)
    (hp : PolynomiallyBounded processors) : ∃ ρ : ℝ, 0 < ρ ∧ ρ < b ∧
      ∀ σ : ℝ, 0 < σ → σ < ρ → ∀ aux : ℕ → ℕ, PolynomiallyBounded aux →
        ∀ᶠ n : ℕ in atTop,
          let R := 2 ^ ⌈(n : ℝ) ^ ρ⌉₊
          let w := ⌈20 * logb 2 ((n : ℝ) * (R : ℕ))⌉₊
          let s := ⌊(2 : ℝ) ^ ((n : ℝ) ^ σ)⌋₊
          let k := 2 * n - 1
          ∀ p ≤ R * processors w, ∀ links ≤ p * n,
            pathTicks w s n k p links + aux (s + n + w) ≤ ⌈(R : ℝ) * (n : ℝ) ^ (1 + b)⌉₊ ∧
            Fits w (space s n k p + p * k + p + 6 * (k + 1) + s + 2 * n + 2) := by
  obtain ⟨ρ, pos, small, H⟩ :=
    exists_large_clock_with_width hb (fun x => 2 * processors x) (by fun_prop)
  refine ⟨ρ, pos, small, fun σ hs hσ aux haux => ?_⟩
  filter_upwards [H σ hs hσ (fun M => aux M + 2) (by fun_prop)] with n ht
  intro R w s k p hproc links count
  have twice : 2 * p ≤ R * (2 * processors w) := by
    rw [Nat.mul_left_comm R]
    exact Nat.mul_le_mul_left 2 hproc
  obtain ⟨hc, hw⟩ := ht (2 * p) twice
  refine ⟨?_, hw.of_le ?_⟩
  · apply le_trans _ hc
    rw [Nat.add_comm _ 2, ← Nat.add_assoc]
    exact Nat.add_le_add_right (linked_ticks_le count w s k) _
  · simp only [space_eq]
    gcongr <;> omega

end Cslib.Circuits.Arithmetic.ParseTable.RecordWords.NativeLinked
