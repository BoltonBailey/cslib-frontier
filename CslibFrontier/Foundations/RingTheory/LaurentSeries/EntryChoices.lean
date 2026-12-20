/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.RingTheory.LaurentSeries.BoundaryMatrix
public import CslibFrontier.Foundations.FieldTheory.Finite.LaurentGuesses

/-!
# Counting entries of a Cartier boundary matrix

A transition entry reads one coefficient of a shifted power of the equation product.
The exponent width of that power determines a single auxiliary field for all entries.
Count torus points and binary words using the target basis coordinate. If this
coordinate is invariant under the iterated Frobenius, the count modulo the
characteristic gives the corresponding unit-coefficient transition entry.

## Main results

* `MatrixEntryChoices` specifies the accepted guesses for one matrix entry.
* `card_matrixEntryChoices` identifies their cardinality modulo the characteristic.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 18,
  evaluation field and entry counts][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.CartierRow

open AddMonoidAlgebra Cslib.ForMathlib.FiniteField.Laurent

variable {k ι β : Type*} [Field k] [Finite k] {p : ℕ} [Fact p.Prime] [CharP k p]
  [Algebra (ZMod p) k] [Fintype ι] [DecidableEq ι]

/-- Torus points and binary words accepted for one unit-coefficient boundary matrix entry. -/
abbrev MatrixEntryChoices (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (G : AddMonoidAlgebra k (Option ι → ℤ)) (μ : Option ι → ℤ) (i j : Index ι β H) :=
  Guesses ((p ^ u - 1) * S) (B.coord j.2) 1
    (single i.1.val (B i.2) * G ^ (p ^ u - 1)).coeff i.1.val
    (readExponent (p ^ u) (j.1.val - μ))

/-- Counting guesses recovers the entry whenever the target coordinate is fixed by the
iterated Frobenius. This holds in particular if the iterate fixes the whole field. -/
theorem card_matrixEntryChoices (B : Module.Basis β (ZMod p) k) (u S H : ℕ)
    (G : AddMonoidAlgebra k (Option ι → ℤ)) (μ : Option ι → ℤ) (i j : Index ι β H)
    (hG : ∀ m ∈ G.coeff.support, ∀ t, 0 ≤ m t ∧ m t ≤ S)
    (hfix : ∀ v : k, B.coord j.2 (v ^ p ^ u) = B.coord j.2 v) :
    (Nat.card (MatrixEntryChoices B u S H G μ i j) : ZMod p) =
      transition B u H 1 μ G i j := by
  rw [MatrixEntryChoices, card_guesses]
  · simp only [transition, coeff_row, one_mul]
    have h (x : k) : B.coord j.2 x = B.coord j.2 ((iterateFrobeniusEquiv k p u).symm x) := by
      rw [← hfix ((iterateFrobeniusEquiv k p u).symm x), ← iterateFrobeniusEquiv_def,
        RingEquiv.apply_symm_apply]
    exact h _
  · intro m hm t
    simpa only [Nat.cast_mul] using support_shift_pow_bounds (B i.2) i.1.val G S
      (p ^ u - 1) hG hm t

end Cslib.CartierRow
