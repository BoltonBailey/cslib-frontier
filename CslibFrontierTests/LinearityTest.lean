/-
Copyright (c) 2026 Christian Reitwiessner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Foundations.Quantum.Algebra.LinearityTest
import CslibFrontier.Foundations.Quantum.LinearityRounding
import CslibFrontier.Foundations.Quantum.PauliTwirl

/-! # Linearity from the linearity and consistency tests

Concrete instance: the commuting phase flips `Z^a`, used both as the single-query observables and
as the pair observables, pass the tests with `ε = η₁ = η₂ = 0` in every state, so the bound
certifies their exact linearity in that state.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.LinearityTest

open Matrix Cslib Cslib.Quantum Finset
open scoped MatrixOrder ComplexOrder BigOperators

/-- **Concrete instance.** The phase flips `Z^a`, as single-query and as pair observables, pass the
tests with no error in every state, so the bound gives exact average linearity. -/
example {n : Type} [Fintype n] [DecidableEq n] (φ : AlgState (Matrix (n → Bool) (n → Bool) ℂ)) :
    1 ≤ 𝔼 a, 𝔼 b, (φ (pauliZPow a * pauliZPow b * pauliZPow (a + b))).re := by
  have hZ : ∀ a, pauliZPow a ∈ unitary (Matrix (n → Bool) (n → Bool) ℂ) :=
    pauliZPow_mem_unitaryGroup
  have hcomm : ∀ a b, Commute (pauliZPow (ι := n) a) (pauliZPow b) := fun a b => by
    rw [Commute, SemiconjBy, pauliZPow_mul, pauliZPow_mul, add_comm]
  have hcontract (a : n → Bool) : star (pauliZPow a) * pauliZPow a ≤ 1 :=
    (Unitary.star_mul_self_of_mem (hZ a)).le
  have h := one_sub_le_expect_re_apply_mul_mul (ε := 0) (η₁ := 0) (η₂ := 0) φ pauliZPow
    (fun a _ => pauliZPow a) (fun _ b => pauliZPow b) hcontract (fun a _ => hcontract a)
    (fun a _ c => hcomm a c) (fun _ b c => hcomm b c)
    (by simp only [pauliZPow_mul, BitString.add_self, pauliZPow_zero, φ.map_one, Complex.one_re,
      Fintype.expect_const, sub_zero, le_refl])
    (by simp [AlgState.norm_zero])
    (by simp [AlgState.norm_zero])
  simpa using h

end CslibFrontierTests.LinearityTest
