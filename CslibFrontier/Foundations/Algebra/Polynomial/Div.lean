/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Algebra/Polynomial/Div.lean`)

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Div

/-!
# Iterated Monic Polynomial Remainder Reduction

Supplementary lemma for `Polynomial.modByMonic` (`%ₘ`): reducing a polynomial modulo `q` and then
modulo a monic left divisor `q₁ ∣ q` agrees with reducing directly modulo `q₁` over any ring `R`.

## Main results

* `Cslib.ForMathlib.Polynomial.modByMonic_modByMonic_of_dvd`: `(p %ₘ q) %ₘ q₁ = p %ₘ q₁` whenever
  `q₁.Monic` and `q₁ ∣ q`.
-/

public section

open Polynomial

namespace Cslib.ForMathlib.Polynomial

/-- Reducing `p` modulo `q` and then modulo a monic divisor `q₁ ∣ q` equals reducing `p` directly
modulo `q₁`, over any ring `R`. -/
theorem modByMonic_modByMonic_of_dvd {R : Type*} [Ring R] (p : R[X]) {q₁ q : R[X]}
    (hq₁ : q₁.Monic) (hdvd : q₁ ∣ q) : (p %ₘ q) %ₘ q₁ = p %ₘ q₁ := by
  nontriviality R
  obtain ⟨f, hf⟩ := hdvd.trans (dvd_modByMonic_sub p q)
  refine (div_modByMonic_unique (p /ₘ q₁ + f) (p %ₘ q₁) hq₁ ⟨?_, degree_modByMonic_lt _ hq₁⟩).2
  rw [sub_eq_iff_eq_add.mp hf, mul_add, ← add_assoc, modByMonic_add_div, add_comm]

end Cslib.ForMathlib.Polynomial
