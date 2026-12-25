/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LogSpace.CounterProgram.WithCallsDigits

/-!
# The Horner value of the codes of a digit prefix

A scan that reads the digits `x 0, …, x (n - 1)` of a signed-digit stream receives their codes
`code (x t) = x t + 6 ∈ [0, 12]` (`Turing.CounterProgram.WithCalls.Digits.code`). By Horner's rule
it accumulates the natural number `codeHorner x n = ∑_{t < n} code (x t) * 2 ^ (n - 1 - t)`. This is
the window of the prefix shifted by six in every digit, below `12 * 2 ^ n`, and so the integer
prefix `intPrefix x K` follows from `codeHorner x (K + 1)` by subtracting `6 * (2 ^ (K + 1) - 1)`.
A scan that keeps the value modulo `m` keeps `codeHorner x n % m`.

## Main definitions

* `Turing.CounterProgram.WithCalls.Digits.codeHorner`: the Horner value of the codes.

## Main results

* `Turing.CounterProgram.WithCalls.Digits.codeHorner_cast`: the window shifted by the codes.
* `Turing.CounterProgram.WithCalls.Digits.codeHorner_add_le`: the bound `12 * 2 ^ n`.
* `Turing.CounterProgram.WithCalls.Digits.intPrefix_eq_codeHorner`: the integer prefix.
* `Turing.CounterProgram.WithCalls.Digits.codeHorner_succ_mod`: one step of Horner's rule modulo
  `m`.
-/

public section

namespace Turing.CounterProgram.WithCalls.Digits

open Cslib.SignedDigitStream

/-- The Horner value `∑_{i < n} code (x i) * 2 ^ (n - 1 - i)` of the codes of the first `n`
digits. -/
@[expose] def codeHorner (x : ℕ → ℤ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 * codeHorner x n + code (x n)

/-- The Horner value of the codes is the window of the prefix shifted by six in every digit. -/
theorem codeHorner_cast {x : ℕ → ℤ} (hx : IsSignedStream x) (n : ℕ) :
    (codeHorner x n : ℤ) = windowVal x 0 n + 6 * (2 ^ n - 1) := by
  induction n with
  | zero => simp [codeHorner, windowVal]
  | succ n ih =>
    rw [codeHorner, windowVal, Nat.cast_add, Nat.cast_mul, ih, code_cast (hx n), pow_succ]
    simp only [Nat.cast_ofNat, zero_add]
    ring

/-- The Horner value of `n` codes is below `12 * 2 ^ n`, with room for one more code. -/
theorem codeHorner_add_le {x : ℕ → ℤ} (hx : IsSignedStream x) (n : ℕ) :
    codeHorner x n + 12 ≤ 12 * 2 ^ n := by
  induction n with
  | zero => simp [codeHorner]
  | succ n ih =>
    have := code_le (hx n)
    rw [codeHorner, pow_succ]
    omega

/-- The integer prefix `intPrefix x K` from the Horner value of the codes. -/
theorem intPrefix_eq_codeHorner {x : ℕ → ℤ} (hx : IsSignedStream x) (K : ℕ) :
    intPrefix x K = (codeHorner x (K + 1) : ℤ) + 6 - 6 * 2 ^ (K + 1) := by
  rw [codeHorner_cast hx, intPrefix_eq_windowVal]
  ring

/-- One step of Horner's rule modulo `m` keeps the Horner value modulo `m`. -/
theorem codeHorner_succ_mod (x : ℕ → ℤ) (m n : ℕ) :
    (2 * (codeHorner x n % m) + code (x n)) % m = codeHorner x (n + 1) % m := by
  rw [codeHorner, Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

end Turing.CounterProgram.WithCalls.Digits
