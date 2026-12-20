/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.FieldTheory.Finite.LaurentExtraction
public import Mathlib.FieldTheory.Finite.Extension

/-!
# Counting Laurent coefficients over small finite fields

For an exponent box of width `w`, the base field may have too few units to separate
the exponents. Choose a single extension with more than `w` units, independent of the
coefficient queried. Extend the base-field projection linearly and count accepted
torus points and binary guesses in this field. An out-of-box query accepts no guesses.

## Main definitions

* `Cslib.ForMathlib.FiniteField.Laurent.EvaluationField` is the extension of degree
  `1 + ⌊log_|k| (w + 1)⌋`.
* `Cslib.ForMathlib.FiniteField.Laurent.InTranslatedBox` tests each exponent against the support
  bounds.
* `Cslib.ForMathlib.FiniteField.Laurent.Guesses` pairs a torus point with a final binary word below
  its projected weight.

## Main results

* `Cslib.ForMathlib.FiniteField.Laurent.evaluationField_card_bounds` controls both the number of
  units and the field size.
* `Cslib.ForMathlib.FiniteField.Laurent.card_guesses` counts accepted pairs modulo the
  characteristic.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 18,
  evaluation field and entry counts][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.ForMathlib.FiniteField.Laurent

variable (k : Type*) [Field k] [Finite k] (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The evaluation extension for an exponent width `w`. -/
abbrev EvaluationField (w : ℕ) :=
  FiniteField.Extension k p ((Nat.log (Nat.card k) (w + 1)).succ)

/-- There are more than `w` units in the evaluation field, whose size is at most
`|k| * (w + 1)`. -/
theorem evaluationField_card_bounds (w : ℕ) :
    w < Nat.card (EvaluationField k p w) - 1 ∧
      Nat.card (EvaluationField k p w) ≤ Nat.card k * (w + 1) := by
  rw [EvaluationField, FiniteField.natCard_extension]
  have h := Nat.lt_pow_succ_log_self (Finite.one_lt_card (α := k)) (w + 1)
  refine ⟨by omega, ?_⟩
  rw [pow_succ']
  exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))

variable {k p} [Algebra (ZMod p) k] {ι : Type*} [Fintype ι]

/-- A base-field projection extended linearly to the evaluation field. -/
noncomputable def extendCoordinate (w : ℕ) (π : k →ₗ[ZMod p] ZMod p) :
    EvaluationField k p w →ₗ[ZMod p] ZMod p :=
  π.comp (IsScalarTower.toAlgHom (ZMod p) k (EvaluationField k p w)).toLinearMap.leftInverse

theorem extendCoordinate_algebraMap (w : ℕ) (π : k →ₗ[ZMod p] ZMod p) (v : k) :
    extendCoordinate w π (algebraMap k (EvaluationField k p w) v) = π v := by
  let f := IsScalarTower.toAlgHom (ZMod p) k (EvaluationField k p w)
  exact congrArg π (f.toLinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr f.injective) v)

/-- Extend the coefficient family to the Fourier evaluation field. -/
@[expose] noncomputable def extendCoeffs (w : ℕ) (V : (ι → ℤ) →₀ k) :
    (ι → ℤ) →₀ EvaluationField k p w :=
  V.mapRange (algebraMap k (EvaluationField k p w)) (map_zero _)

/-- The exponent vector `j` lies in the closed box of width `w` based at `f`. -/
abbrev InTranslatedBox (w : ℕ) (f j : ι → ℤ) : Prop :=
  ∀ i, f i ≤ j i ∧ j i ≤ f i + w

/-- Accepted choices for a coefficient in a translated box of width `w`. The threshold for
the final binary word is zero when the query misses the box. -/
abbrev Guesses (w : ℕ) (π : k →ₗ[ZMod p] ZMod p) (a : k)
    (V : (ι → ℤ) →₀ k) (f j : ι → ℤ) : Type _ :=
  Σ z : ι → (EvaluationField k p w)ˣ, {r : Fin (2 ^ Nat.clog 2 p) //
    r.val < if InTranslatedBox w f j then
      (FiniteField.torusWeight p (extendCoordinate w π) (algebraMap k _ a)
        (extendCoeffs (p := p) w V) j z).val else 0}

/-- The cardinality modulo `p` is the projected coefficient, even for an out-of-range query
or when the base field itself is smaller than the support width. -/
theorem card_guesses (w : ℕ) (π : k →ₗ[ZMod p] ZMod p) (a : k)
    (V : (ι → ℤ) →₀ k) (f j : ι → ℤ)
    (hbox : ∀ m ∈ V.support, InTranslatedBox w f m) :
    (Nat.card (Guesses w π a V f j) : ZMod p) = π (a * V j) := by
  let := Fintype.ofFinite (EvaluationField k p w)
  classical
  by_cases hj : InTranslatedBox w f j
  · let F := EvaluationField k p w
    have hwidth : w < Fintype.card Fˣ := by
      rw [Fintype.card_units, Fintype.card_eq_nat_card]
      exact (evaluationField_card_bounds k p w).1
    have hd (m) (hm : m ∈ (extendCoeffs (p := p) w V).support) (i : ι) :
        (m i - j i).natAbs < Fintype.card Fˣ := by
      have h₁ := hbox m (Finsupp.support_mapRange hm) i
      have h₂ := hj i
      omega
    have h := FiniteField.coeff_eq_card_torus_guesses p (extendCoordinate w π)
      (algebraMap k F a) (extendCoeffs (p := p) w V) j hd
    have hs : (extendCoeffs (p := p) w V) j = algebraMap k F (V j) := rfl
    rw [hs, ← map_mul, extendCoordinate_algebraMap] at h
    rw [← Nat.card_eq_fintype_card] at h
    simpa [Guesses, ite_eq_left hj, F] using h.symm
  · have hz : V j = 0 := by
      by_contra h
      exact hj (hbox j (Finsupp.mem_support_iff.mpr h))
    simp [Guesses, ite_eq_right hj, hz]

end Cslib.ForMathlib.FiniteField.Laurent
