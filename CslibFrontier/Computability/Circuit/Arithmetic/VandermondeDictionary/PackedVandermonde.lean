/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.PackedEncoding
public import CslibFrontier.Computability.Circuit.Arithmetic.VandermondeDictionary.Packing
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Weighted
import CslibFrontier.Computability.Circuit.Boolean.IncidenceCNF.Vandermonde
import CslibFrontier.Foundations.Data.Polynomial.CoeffNorm1

/-!
# A binary tensor for the packed Vandermonde family

The symbolic entries are signed products of at most `D = b n²` differences of two variables.
Substituting powers of one variable gives degree at most `D²` and coefficients of absolute
value at most `2^D` [OpenAI2026HamiltonianPermanent, Theorem 11.2].

## Main results

* `packedVandermonde_le_binary` restricts one binary tensor to every choice of nodes
  over an infinite field.
* `packedVandermondeBinary_binary` and `card_packedVandermondeBinary` give its entries
  and the exact row alphabet size.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Section 11][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.Circuits

open Finset Matrix
open Cslib.ForMathlib.Matrix (exteriorForm exteriorForm_eq_neg_one_pow_mul_prod)

variable {n b : ℕ}

private abbrev PairFactor (n b : ℕ) := Fin b × {p : Fin n × Fin n // p.1 < p.2}

private theorem card_pairFactor : Fintype.card (PairFactor n b) ≤ b * n ^ 2 := by
  rw [Fintype.card_prod, Fintype.card_fin]
  apply Nat.mul_le_mul_left
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using
    Fintype.card_subtype_le (fun p : Fin n × Fin n => p.1 < p.2)

/-- The shuffle sign, or zero if some copy has the wrong number of occupied slots. -/
@[expose] def packedExteriorSign (x : Fin n → Fin b → Bool) : ℤ :=
  if ∀ e, (univ.filter fun j => x j e = true).card = n / 2 then
    (-1) ^ (copyInversions x).card else 0

private theorem natAbs_packedExteriorSign (x : Fin n → Fin b → Bool) :
    (packedExteriorSign x).natAbs ≤ 1 := by
  unfold packedExteriorSign
  split <;> simp

private noncomputable def pairFactor (x : Fin n → Fin b → Bool) (s : PairFactor n b) :
    MvPolynomial (Fin n) ℤ :=
  if x s.2.val.1 s.1 = true ∧ x s.2.val.2 s.1 = true then
    MvPolynomial.X s.2.val.2 - MvPolynomial.X s.2.val.1 else 1

/-- The integral polynomial for one packed exterior entry, including its shuffle sign. -/
noncomputable def packedVandermondePolynomial (x : Fin n → Fin b → Bool) :
    MvPolynomial (Fin n) ℤ :=
  MvPolynomial.C (packedExteriorSign x) * ∏ s : PairFactor n b, pairFactor x s

/-- Specializing a symbolic packed entry gives its exterior coefficient. -/
private theorem eval_packedVandermondePolynomial {K : Type*} [Field K] (ξ : Fin n → K)
    (x : Fin n → Fin b → Bool) :
    MvPolynomial.eval ξ ((packedVandermondePolynomial x).map (Int.castRingHom K)) =
      exteriorForm (rectVandermonde ξ 1 (n / 2)).transpose b x := by
  rw [exteriorForm_eq_neg_one_pow_mul_prod]
  simp only [packedVandermondePolynomial, map_mul, map_prod, MvPolynomial.map_C,
    MvPolynomial.eval_C, Int.coe_castRingHom]
  by_cases h : ∀ e, (univ.filter fun j => x j e = true).card = n / 2
  · simp only [packedExteriorSign, ite_eq_left h, Int.cast_pow, Int.cast_neg, Int.cast_one,
      Fintype.prod_prod_type, minorTable_rectVandermonde _ _ (h _)]
    congr 1
    exact prod_congr rfl fun e _ => prod_congr rfl fun s _ => by
      unfold pairFactor
      split <;> simp
  · obtain ⟨e, he⟩ := not_forall.mp h
    rw [show packedExteriorSign x = 0 by simp [packedExteriorSign, h], Int.cast_zero, zero_mul,
      prod_eq_zero (mem_univ e) (minorTable_of_card_ne _ he), mul_zero]

/-- Substitution gives an ordinary product over the selected ordered pairs in each copy. -/
theorem kronecker_packedVandermondePolynomial (a : Fin n → ℕ) (x : Fin n → Fin b → Bool) :
    kronecker a (packedVandermondePolynomial x) = Polynomial.C (packedExteriorSign x) *
      ∏ e, ∏ i, ∏ j, if i < j ∧ x i e = true ∧ x j e = true then
        (Polynomial.X : Polynomial ℤ) ^ a j - Polynomial.X ^ a i else 1 := by
  let f := MvPolynomial.aeval (R := ℤ) (fun j => (Polynomial.X : Polynomial ℤ) ^ a j)
  change f _ = _
  rw [packedVandermondePolynomial, map_mul, map_prod, Fintype.prod_prod_type]
  have hC : f (MvPolynomial.C (packedExteriorSign x)) = Polynomial.C (packedExteriorSign x) := by
    simp [f]
  rw [hC]
  congr 1
  apply prod_congr rfl
  intro e _
  let g (p : Fin n × Fin n) : Polynomial ℤ := if x p.1 e = true ∧ x p.2 e = true then
    Polynomial.X ^ a p.2 - Polynomial.X ^ a p.1 else 1
  have hp (p : {p : Fin n × Fin n // p.1 < p.2}) : f (pairFactor x (e, p)) = g p := by
    unfold pairFactor g
    split <;> simp [f]
  simp only [hp]
  let s := univ.filter fun p : Fin n × Fin n => p.1 < p.2
  rw [← prod_subtype s (fun p => by simp [s]) g, show s = _ from rfl, prod_filter]
  rw [Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  apply prod_congr rfl
  intro j _
  by_cases h : i < j <;> simp [g, h]

private theorem degreeOf_packedVandermondePolynomial (x : Fin n → Fin b → Bool) (j : Fin n) :
    (packedVandermondePolynomial x).degreeOf j ≤ b * n ^ 2 := by
  refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
  rw [MvPolynomial.degreeOf_C, zero_add]
  refine (MvPolynomial.degreeOf_prod_le _ _ _).trans ((sum_le_sum (g := fun _ => 1) ?_).trans ?_)
  · intro s _
    change (pairFactor x s).degreeOf j ≤ 1
    unfold pairFactor
    split
    · refine (MvPolynomial.degreeOf_sub_le _ _ _).trans ?_
      simp only [MvPolynomial.degreeOf_X]
      split_ifs <;> decide
    · simp
  · simpa using (card_pairFactor (n := n) (b := b))

private theorem natDegree_kronecker_packedVandermondePolynomial (x : Fin n → Fin b → Bool)
    {D : ℕ} (a : Fin n → Fin (D + 1)) :
    (kronecker (fun j => (a j : ℕ)) (packedVandermondePolynomial x)).natDegree ≤
      b * n ^ 2 * D := by
  let f := MvPolynomial.aeval (R := ℤ) (fun j => (Polynomial.X : Polynomial ℤ) ^ (a j : ℕ))
  change (f _).natDegree ≤ _
  rw [packedVandermondePolynomial, map_mul, map_prod]
  refine (Polynomial.natDegree_mul_le.trans ?_)
  rw [show f (MvPolynomial.C (packedExteriorSign x)) = Polynomial.C (packedExteriorSign x) by
    simp [f],
    Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le ..).trans ((sum_le_sum (g := fun _ => D) ?_).trans ?_)
  · intro s _
    change (f (pairFactor x s)).natDegree ≤ D
    unfold pairFactor
    split
    · simpa [f] using
        (Polynomial.natDegree_sub_le ((Polynomial.X : Polynomial ℤ) ^ (a s.2.val.2 : ℕ))
          (Polynomial.X ^ (a s.2.val.1 : ℕ))).trans (by simp [Fin.is_le])
    · simp [f]
  · simpa using Nat.mul_le_mul_right D (card_pairFactor (n := n) (b := b))

private theorem natAbs_coeff_kronecker_packedVandermondePolynomial (x : Fin n → Fin b → Bool)
    (a : Fin n → ℕ) (s : ℕ) :
    ((kronecker a (packedVandermondePolynomial x)).coeff s).natAbs ≤ 2 ^ (b * n ^ 2) := by
  let f := MvPolynomial.aeval (R := ℤ) (fun j => (Polynomial.X : Polynomial ℤ) ^ a j)
  refine (Polynomial.natAbs_coeff_le_coeffNorm1 _ s).trans ?_
  change (f _).coeffNorm1 ≤ _
  rw [packedVandermondePolynomial, map_mul, map_prod]
  refine (Polynomial.coeffNorm1_mul_le _ _).trans ?_
  rw [show f (MvPolynomial.C (packedExteriorSign x)) = Polynomial.C (packedExteriorSign x) by
    simp [f],
    Polynomial.coeffNorm1_C]
  refine (Nat.mul_le_mul (natAbs_packedExteriorSign x) (Polynomial.coeffNorm1_prod_le _ _)).trans ?_
  rw [one_mul]
  refine (prod_le_prod (g := fun _ => 2) ?_).trans ?_
  · intro t _
    change (f (pairFactor x t)).coeffNorm1 ≤ 2
    unfold pairFactor
    split
    · simp only [map_sub, MvPolynomial.aeval_X, f]
      refine (Polynomial.coeffNorm1_sub_le _ _).trans ?_
      have h (m : ℕ) : ((Polynomial.X : Polynomial ℤ) ^ m).coeffNorm1 ≤ 1 := by
        simpa using Polynomial.coeffNorm1_pow_le Polynomial.X m
      exact Nat.add_le_add (h _) (h _)
    · simp [f]
  · simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (card_pairFactor (n := n) (b := b))

variable {K : Type*} {d q : ℕ}

open Cslib.PartyTensor

/-- The integral polynomial for a tuple of retained row letters. -/
@[expose] noncomputable def rowVandermondePolynomial
    (V : Fin d → Finset (Fin q → Fin b → Bool)) (v : ∀ i, V i) :
    MvPolynomial (Fin (d * q)) ℤ :=
  packedVandermondePolynomial fun j =>
    (v (finProdFinEquiv.symm j).1).val (finProdFinEquiv.symm j).2

/-- The same signed bit table for every Vandermonde matrix and every field. -/
@[expose] noncomputable def packedVandermondeBinary [Zero K] [One K] (i₀ : Fin d)
    (V : Fin d → Finset (Fin q → Fin b → Bool)) : PartyTensor K (Fin d) :=
  let D := b * (d * q) ^ 2
  signedBinaryTensor i₀ (coefficientArray i₀ (rowVandermondePolynomial V) D (D ^ 2)) D

/-- Every packed Vandermonde tensor on the retained alphabets restricts from a single
binary tensor over every infinite field. -/
theorem packedVandermonde_le_binary [Field K] [Infinite K] (i₀ : Fin d)
    (ξ : Fin (d * q) → K)
    (V : Fin d → Finset (Fin q → Fin b → Bool)) :
    (packedExterior (rectVandermonde ξ 1 (d * q / 2)).transpose b).restrictIndex V ≤
      packedVandermondeBinary i₀ V := by
  let D := b * (d * q) ^ 2
  let P := rowVandermondePolynomial V
  have hD (v) (j) : (P v).degreeOf j ≤ D := degreeOf_packedVandermondePolynomial _ _
  have hS (v) (a : Fin (d * q) → Fin (D + 1)) :
      (kronecker (fun j => (a j : ℕ)) (P v)).natDegree ≤ D ^ 2 := by
    rw [pow_two]
    exact natDegree_kronecker_packedVandermondePolynomial
      (fun j => (v (finProdFinEquiv.symm j).1).val (finProdFinEquiv.symm j).2) a
  have hB (v) : (coefficientArray i₀ P D (D ^ 2) v).natAbs < 2 ^ (D + 1) :=
    (natAbs_coeff_kronecker_packedVandermondePolynomial ..).trans_lt
      (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self D))
  refine le_trans ?_ (specialization_le_signedBinaryTensor i₀ P hD hS D hB ξ)
  exact le_of_entry_eq (fun _ a => a) fun v => (eval_packedVandermondePolynomial ξ _).symm

/-- Each entry of the universal packed tensor is zero or one. -/
theorem packedVandermondeBinary_binary [Zero K] [One K] (i₀ : Fin d)
    (V : Fin d → Finset (Fin q → Fin b → Bool))
    (v : ∀ i, (packedVandermondeBinary (K := K) i₀ V).Index i) :
    (packedVandermondeBinary i₀ V).entry v = (0 : K) ∨
      (packedVandermondeBinary i₀ V).entry v = (1 : K) :=
  signedBinaryTensor_binary ..

/-- The precise number of labels at any row, including the exponent and signed bit tags. -/
theorem card_packedVandermondeBinary [Zero K] [One K] (i₀ i : Fin d)
    (V : Fin d → Finset (Fin q → Fin b → Bool)) :
    let D := b * (d * q) ^ 2
    Fintype.card ((packedVandermondeBinary (K := K) i₀ V).Index i) =
      ((V i).card * ((D + 1) ^ q * (D ^ 2 + 1))) * (2 * (D + 1)) := by
  let D := b * (d * q) ^ 2
  let A := ((V i) × ((Fin q → Fin (D + 1)) × Fin (D ^ 2 + 1))) × (Bool × Fin (D + 1))
  change _ = (V i).card * ((D + 1) ^ q * (D ^ 2 + 1)) * (2 * (D + 1))
  calc _ = Fintype.card A := Fintype.card_congr (Equiv.refl A)
       _ = _ := by simp [A, Fintype.card_prod]

end Cslib.Circuits
