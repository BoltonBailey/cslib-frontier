/-
Copyright (c) 2026 Samuel Schlesinger, Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Vincent Liew
-/

module
-- upstream: candidate (Mathlib.FieldTheory.Finite.Basic)

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Finite fields, groups with zero, and torus Laurent extraction

Basic results about powers and inverses in finite groups with zero and finite fields, together
with orthogonality of characters on a finite torus `ι → kˣ` and coefficient extraction for
finitely supported Laurent families `V : (ι → ℤ) →₀ k`.

## Main definitions

* `Cslib.ForMathlib.FiniteField.torusMonomial`: the Laurent monomial `∏ i, z i ^ m i` at a torus
  point.
* `Cslib.ForMathlib.FiniteField.torusEval`: the evaluation of a Laurent coefficient family at a
  torus point.

## Main results

* `Cslib.ForMathlib.FiniteField.pow_card_sub_two_eq_inv`: in a finite group with zero `K`,
  `a ^ (q - 2) = a⁻¹` for `a ≠ 0`.
* `Cslib.ForMathlib.ZMod.pow_card_sub_two_eq_inv`: Fermat's inverse identity `a ^ (p - 2) = a⁻¹` in
  `ZMod p`.
* `Cslib.ForMathlib.FiniteField.sum_zpow_units`, `Cslib.ForMathlib.FiniteField.sum_torusMonomial`:
  character orthogonality on `kˣ` and `ι → kˣ`.
* `Cslib.ForMathlib.FiniteField.coeff_eq_sum_torusEval_of_box`: coefficient extraction from torus
  evaluations.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*, Section 18.3,
  proof of Lemma 18.1][OpenAI2026HamiltonianPermanent]
-/

@[expose] public section

namespace Cslib.ForMathlib.FiniteField

open _root_.FiniteField

section GroupWithZero

variable {K : Type*} [GroupWithZero K] [Fintype K]

local notation "q" => Fintype.card K

/-- In a finite group with zero, the `q - 2`-nd power of a nonzero element is its inverse. -/
theorem pow_card_sub_two_eq_inv (a : K) (ha : a ≠ 0) : a ^ (q - 2) = a⁻¹ := by
  have : 2 ≤ q := Fintype.one_lt_card
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, show q - 2 + 1 = q - 1 by omega, pow_card_sub_one_eq_one a ha]

end GroupWithZero

/-- In `ZMod p`, the `p - 2`-nd power of a nonzero residue is its inverse. -/
theorem _root_.Cslib.ForMathlib.ZMod.pow_card_sub_two_eq_inv {p : ℕ} [Fact p.Prime] {a : ZMod p}
    (ha : a ≠ 0) : a ^ (p - 2) = a⁻¹ := by
  have := Cslib.ForMathlib.FiniteField.pow_card_sub_two_eq_inv a ha
  rwa [ZMod.card] at this

section LaurentExtraction

variable {k ι : Type*} [Field k] [Fintype k] [DecidableEq k] [Fintype ι] [DecidableEq ι]

/-- Orthogonality of all integer powers of units of a finite field. -/
theorem sum_zpow_units (d : ℤ) :
    (∑ x : kˣ, ((x ^ d : kˣ) : k)) = if (Fintype.card kˣ : ℤ) ∣ d then -1 else 0 := by
  classical
  let χ : kˣ →* k := (Units.coeHom k).comp (zpowGroupHom d)
  have hχ : χ = 1 ↔ (Fintype.card kˣ : ℤ) ∣ d := by
    rw [← Nat.card_eq_fintype_card, ← IsCyclic.exponent_eq_card,
      Group.exponent_dvd_iff_forall_zpow_eq_one, DFunLike.ext_iff]
    simp [χ, Units.ext_iff]
  change (∑ x, χ x) = _
  rw [sum_hom_units, hχ]
  split_ifs
  · simp [Fintype.card_units, Nat.cast_sub Fintype.card_pos]
  · simp

/-- The Laurent monomial of exponent `m` evaluated at a tuple of units. -/
def torusMonomial (z : ι → kˣ) (m : ι → ℤ) : k := ∏ i, ((z i ^ m i : kˣ) : k)

omit [Fintype k] [DecidableEq k] [DecidableEq ι] in
/-- Adding Laurent exponents multiplies their values at a torus point. -/
theorem torusMonomial_add (z : ι → kˣ) (a b : ι → ℤ) :
    torusMonomial z (a + b) = torusMonomial z a * torusMonomial z b := by
  simp only [torusMonomial, Pi.add_apply, zpow_add, Units.val_mul, Finset.prod_mul_distrib]

/-- The character sum on a finite torus splits into one-dimensional character sums. -/
theorem sum_torusMonomial (m : ι → ℤ) [Decidable (∀ i, (Fintype.card kˣ : ℤ) ∣ m i)] :
    (∑ z : ι → kˣ, torusMonomial z m) =
      if ∀ i, (Fintype.card kˣ : ℤ) ∣ m i then (-1) ^ Fintype.card ι else 0 := by
  classical
  unfold torusMonomial
  rw [← Fintype.prod_sum (fun i (x : kˣ) => ((x ^ m i : kˣ) : k))]
  simp_rw [sum_zpow_units]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

/-- The evaluation at a torus point of a finitely supported multivariate Laurent coefficient
family. -/
noncomputable def torusEval (V : (ι → ℤ) →₀ k) (z : ι → kˣ) : k :=
  ∑ m ∈ V.support, V m * torusMonomial z m

/-- Coefficient extraction on a finite torus: if every exponent in the support of `V` differs
from `j` by less than `|kˣ|` in each coordinate, the evaluations of `V` weighted by the inverse
character for `j` sum to `(-1) ^ |ι|` times the coefficient at `j`. -/
theorem coeff_eq_sum_torusEval_of_box (V : (ι → ℤ) →₀ k) (j : ι → ℤ)
    (hbox : ∀ m ∈ V.support, ∀ i, (m i - j i).natAbs < Fintype.card kˣ) :
    V j = (-1) ^ Fintype.card ι * ∑ z : ι → kˣ, torusEval V z * torusMonomial z (-j) := by
  classical
  have hdiag (m) (hm : m ∈ V.support) : (∀ i, (Fintype.card kˣ : ℤ) ∣ (m - j) i) ↔ m = j :=
    ⟨fun h => funext fun i =>
      sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h i) (hbox m hm i)),
     by rintro rfl; simp⟩
  simp only [torusEval, Finset.sum_mul, mul_assoc, ← torusMonomial_add, ← sub_eq_add_neg]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_torusMonomial]
  rw [Finset.sum_congr rfl fun m hm => by rw [if_congr (hdiag m hm) rfl rfl]]
  by_cases hj : j ∈ V.support
  · rw [Finset.sum_eq_single_of_mem j hj fun m _ hm => by simp [hm], ite_eq_left rfl,
      mul_left_comm, ← mul_pow]
    simp
  · simp_all

end LaurentExtraction

end Cslib.ForMathlib.FiniteField
