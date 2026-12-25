/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

-- Narrow `import all` solely to verify that the private `enc_structure` encodings match the former
-- nested-pair tuple encodings bit-for-bit.
import all CslibFrontier.Computability.PolyTime.FixedPointExp

/-!
# Encoding-preservation and clamping tests for `Computability.PolyTime.FixedPointExp`

Checked equalities confirming that `encArctanState`, `encExpNegParam`, and `encExpNegState` produce
the exact same bitstrings as the former nested-pair tuple encodings, alongside concrete witnesses
separating in-range (`zFp ≤ 2 ^ qBits`) evaluation from `min zFp (2 ^ qBits)` clamping at
`zFp > 2 ^ qBits` for `expNegSeries` and `expNegPow`.
-/

open Cslib.FixedPointExp Turing.MultiTapeTM

example (idx powTerm acc : ℕ) :
    encArctanState ⟨idx, powTerm, acc⟩ =
      encProd encNat (encProd encNat encNat) (idx, (powTerm, acc)) :=
  rfl

example (scale zFp : ℕ) :
    encExpNegParam ⟨scale, zFp⟩ = encProd encNat encNat (scale, zFp) :=
  rfl

example (idx term acc : ℕ) :
    encExpNegState ⟨idx, term, acc⟩ =
      encProd encNat (encProd encNat encNat) (idx, (term, acc)) :=
  rfl

-- In-range (`zFp = 8 ≤ 2 ^ 4 = 16`) vs. boundary (`zFp = 16`) vs. clamped (`zFp = 25 > 16`)
-- witnesses for `expNegSeries` and `expNegPow` (including the `2 ^ qBits` scale factor at `K = 0`).
example :
    expNegSeries 4 8 = 10 ∧
      expNegSeries 4 16 = 6 ∧
      expNegSeries 4 25 = expNegSeries 4 16 ∧
      expNegPow 4 8 0 = 2 ^ 4 ∧
      expNegPow 4 8 2 = 6 ∧
      expNegPow 4 16 2 = 2 ∧
      expNegPow 4 25 2 = expNegPow 4 16 2 := by
  decide

-- Any `zFp ≥ 2 ^ qBits` clamps identically to `zFp = 2 ^ qBits` in both `expNegSeries` and
-- `expNegPow`.
example (qBits zFp K : ℕ) (h : 2 ^ qBits ≤ zFp) :
    expNegSeries qBits zFp = expNegSeries qBits (2 ^ qBits) ∧
      expNegPow qBits zFp K = expNegPow qBits (2 ^ qBits) K := by
  have hs : expNegSeries qBits zFp = expNegSeries qBits (2 ^ qBits) := by
    simp only [expNegSeries, Nat.min_eq_right h, Nat.min_self]
  exact ⟨hs, by simp only [expNegPow, hs]⟩
