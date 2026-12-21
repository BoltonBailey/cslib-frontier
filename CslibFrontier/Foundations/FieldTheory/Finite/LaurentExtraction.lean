/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Counting binary guesses for projected Laurent coefficients

## Main definitions

`Cslib.ForMathlib.FiniteField.torusWeight` applies a linear projection to a weighted character
summand.

## Main results

`Cslib.ForMathlib.FiniteField.coeff_eq_card_torus_guesses` expresses the projected coefficient
modulo a nonzero modulus as the number of pairs of a torus point and a binary guess below its
weight. The coefficient extraction itself is
`Cslib.ForMathlib.FiniteField.coeff_eq_sum_torusEval_of_box`.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 18,
  matrix entry counts][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.ForMathlib.FiniteField

variable {k ι : Type*} [Field k] [Fintype k] [DecidableEq k] [Fintype ι] [DecidableEq ι]

/-- A summand in the normalized coefficient extraction, weighted and projected to one
coordinate in `ZMod p`. -/
@[expose] noncomputable def torusWeight (p : ℕ) [Algebra (ZMod p) k]
    (π : k →ₗ[ZMod p] ZMod p) (a : k) (V : (ι → ℤ) →₀ k) (j : ι → ℤ) (z : ι → kˣ) :
    ZMod p :=
  π (a * ((-1) ^ Fintype.card ι * (torusEval V z * torusMonomial z (-j))))

/-- A modular projection of a weighted Laurent coefficient counts accepted choices modulo
`p`: guess a torus point and a final binary word of length `⌈log₂ p⌉`, accepting precisely
the words smaller than the representative of that point's projected contribution. -/
theorem coeff_eq_card_torus_guesses (p : ℕ) [NeZero p] [Algebra (ZMod p) k]
    (π : k →ₗ[ZMod p] ZMod p) (a : k) (V : (ι → ℤ) →₀ k) (j : ι → ℤ)
    (hbox : ∀ m ∈ V.support, ∀ i, (m i - j i).natAbs < Fintype.card kˣ) :
    π (a * V j) = (Fintype.card (Σ z : ι → kˣ,
      {r : Fin (2 ^ Nat.clog 2 p) // r.val < (torusWeight p π a V j z).val}) : ZMod p) := by
  have h (z : ι → kˣ) :
      Fintype.card {r : Fin (2 ^ Nat.clog 2 p) // r.val < (torusWeight p π a V j z).val} =
        (torusWeight p π a V j z).val := by
    exact Fintype.card_fin_lt_of_le <|
      (ZMod.val_lt _).le.trans (Nat.le_pow_clog (by decide) p)
  rw [Fintype.card_sigma]
  simp_rw [h, Nat.cast_sum, ZMod.natCast_zmod_val]
  rw [coeff_eq_sum_torusEval_of_box V j hbox, Finset.mul_sum, Finset.mul_sum, map_sum]
  rfl

end Cslib.ForMathlib.FiniteField
