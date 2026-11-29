/-
Copyright (c) 2026 Samuel Schlesinger, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.EasyWitness.ExactLengthVerifier
import CslibFrontier.Computability.Complexity.Problems.NEXPBoundedAcceptance
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.SuccPow

/-!
# Verifiers with exponentially long witnesses: membership in `NE`

A verifier for a language in `NE = ⋃ₖ NTIME (2 ^ (k n))`
(`Cslib.Complexity.EasyWitness.NEVerifier`) is a verifier with witnesses of an exact computable
length (`Cslib.Complexity.EasyWitness.ExactLengthVerifier`) whose witness length is at most
`2 ^ O(|x|)` and which runs in time `2 ^ O(|x|)` on witnesses of the right length. Its language
is in `NE` (`Cslib.Complexity.EasyWitness.NEVerifier.language_mem_NE`). This is the shape of
`Cslib.Complexity.NEXPBoundedAcceptance.mem_NE`, with the bounds as fields instead of being read
off an instance.

## Main definitions

* `Cslib.Complexity.EasyWitness.NEVerifier`: a verifier with its bounds.

## Main results

* `Cslib.Complexity.EasyWitness.NEVerifier.language_mem_NE`: the language is in `NE`.
-/

open Turing Turing.MultiTapeTM

public section

namespace Cslib.Complexity.EasyWitness

/-- **A verifier for a language in `NE`.** A verifier with witnesses of an exact computable length,
with `witnessLen x < 2 ^ (B (|x| + 1))` for some `B` and `time (x, y) ≤ C 2 ^ (k |x|)` on the
witnesses `y` of length `witnessLen x`, for some `C` and `k`. -/
structure NEVerifier extends ExactLengthVerifier where
  /-- The witnesses are exponentially long. -/
  witnessLen_lt : ∃ B, ∀ x, witnessLen x + 1 ≤ 2 ^ (B * (x.length + 1))
  /-- The verifier runs in exponential time on witnesses of the right length. -/
  time_le : ∃ C k, ∀ x y, y.length = witnessLen x → time (x, y) ≤ C * 2 ^ (k * x.length)

namespace NEVerifier

variable (V : NEVerifier)

/-- **Guess and verify in time `2 ^ O(n)`**: the language of a verifier is in `NE`. -/
theorem language_mem_NE : V.language ∈ NE encBits := by
  obtain ⟨B, hB⟩ := V.witnessLen_lt
  obtain ⟨C₂, k₂, hT⟩ := V.time_le
  obtain ⟨dC, hNTIME⟩ := V.exists_language_mem_NTIME
  rw [NE, Set.mem_iUnion]
  refine ⟨dC + B + k₂ + 1, hNTIME _ (3 + 2 ^ B + C₂) fun w c hc => ?_⟩
  set n := w.length with hn
  set P := 2 ^ ((dC + B + k₂ + 1) * n) with hP
  have hk : ∀ e, e ≤ dC + B + k₂ + 1 → 2 ^ (e * n) ≤ P := fun e he =>
    Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right n he)
  have hn1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have e1 : n + 1 ≤ P := hn1.trans (by simpa using hk 1 (by omega))
  have e2 : (n + 1) ^ dC ≤ P := (Nat.succ_pow_le_two_pow_mul n dC).trans (hk dC (by omega))
  have e3 : V.witnessLen w ≤ 2 ^ B * P :=
    calc V.witnessLen w ≤ 2 ^ (B * (n + 1)) := by
          have hBw : V.witnessLen w + 1 ≤ 2 ^ (B * (n + 1)) := hB w
          omega
      _ = 2 ^ B * 2 ^ (B * n) := by rw [mul_add, mul_one, pow_add, mul_comm]
      _ ≤ 2 ^ B * P := Nat.mul_le_mul_left _ (hk B (by omega))
  have e4 : V.time (w, c) ≤ C₂ * P :=
    (hT w c hc).trans (Nat.mul_le_mul_left _ (hk k₂ (by omega)))
  change n + ((n + 1) ^ dC + V.witnessLen w) + V.time (w, c) ≤
    (3 + 2 ^ B + C₂) * P + (3 + 2 ^ B + C₂)
  nlinarith

end NEVerifier

end Cslib.Complexity.EasyWitness
