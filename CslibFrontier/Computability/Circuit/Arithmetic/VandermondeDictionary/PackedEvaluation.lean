/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.Polynomial.CoeffList.BinomialProduct
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackedVandermonde

/-!
# Executable signed coefficients of the packed exterior tensor

Enumerating the occupied pairs followed by truncated coefficient multiplication
computes the univariate coefficient used by the binary tensor
[OpenAI2026HamiltonianPermanent, Theorem 11.2].

## Main definitions

* `factors` lists the occupied pairs. `evaluate` computes the requested integer coefficient.

## Main results

* `length_factors_le` bounds the list length. `kronecker_eq_prod_factors` and
  `evaluate_eq_coeff` justify the computation.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits.PackedCoefficient

open Cslib.ForMathlib.Polynomial.CoeffList

variable {n b : ℕ}

/-- The substitution exponents for all occupied pairs, in copy-major order. -/
@[expose] def factors (a : Fin n → ℕ) (x : Fin n → Fin b → Bool) : List (ℕ × ℕ) :=
  (List.finRange (b * (n * n))).filterMap fun k =>
    let (e, p) := finProdFinEquiv.symm k
    let (i, j) := finProdFinEquiv.symm p
    if i < j ∧ x i e = true ∧ x j e = true then some (a j, a i) else none

theorem length_factors_le (a : Fin n → ℕ) (x : Fin n → Fin b → Bool) :
    (factors a x).length ≤ b * n ^ 2 := by
  simpa [factors, pow_two] using List.length_filterMap_le (l := List.finRange (b * (n * n)))
    (f := fun k =>
      let (e, p) := finProdFinEquiv.symm k
      let (i, j) := finProdFinEquiv.symm p
      if i < j ∧ x i e = true ∧ x j e = true then some (a j, a i) else none)

private theorem prod_map_filterMap {α β M : Type} [Monoid M] (l : List α)
    (f : α → Option β) (g : β → M) :
    ((l.filterMap f).map g).prod = (l.map fun i => (f i).elim 1 g).prod := by
  induction l with
  | nil => rfl
  | cons x xs ih => cases h : f x <;> simp [h, ih]

/-- The ascending-pair list produces exactly the substituted polynomial. -/
theorem kronecker_eq_prod_factors (a : Fin n → ℕ) (x : Fin n → Fin b → Bool) :
    kronecker a (packedVandermondePolynomial x) =
      Polynomial.C (packedExteriorSign x) * ((factors a x).map binomialFactor).prod := by
  rw [kronecker_packedVandermondePolynomial, factors, prod_map_filterMap, ← Fin.prod_univ_def]
  congr 1
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro e _
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  apply Finset.prod_congr rfl
  intro j _
  simp only [Equiv.symm_apply_apply]
  split <;> simp [binomialFactor]

/-- Signed coefficient at the requested exponent, with all table entries of larger
degree discarded throughout multiplication. -/
@[expose] def evaluate (a : Fin n → ℕ) (x : Fin n → Fin b → Bool) (k : ℕ) : ℤ :=
  packedExteriorSign x * (binomialProductTrunc k (factors a x)).getD k 0

theorem evaluate_eq_coeff (a : Fin n → ℕ) (x : Fin n → Fin b → Bool) (k : ℕ) :
    evaluate a x k = (kronecker a (packedVandermondePolynomial x)).coeff k := by
  rw [evaluate, getD_binomialProductTrunc _ le_rfl, kronecker_eq_prod_factors,
    Polynomial.coeff_C_mul]

end Cslib.Circuits.PackedCoefficient
