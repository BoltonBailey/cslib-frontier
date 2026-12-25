/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Lagrange
import CslibFrontier.Computability.PolyTime.BinaryFieldInterpolation
import CslibFrontier.Foundations.Data.MvPolynomial.PolynomialDegree
import Mathlib.Data.List.GetD

/-!
# Binary alphabet membership constraints

An alphabet supplied as coordinate words gives a polynomial that vanishes precisely on its
decoded symbols. Each entry contributes one factor, including entries that decode to the same
symbol. When the decoded symbols are distinct, it gives the monic alphabet polynomial
$P_{\hat\Sigma}(y_1)$ used at translated vertices in [BenSassonSudan2008], §5.2, equation (5.5),
p. 583, with the alphabet cardinality bounding the degree. The local predicates and their
assembly with the address selectors remain open under #8457.

## Main definitions

* `Cslib.PCP.alphabetMembershipTerms`: compile an alphabet into the affine verifier's term
  format for one chosen answer variable.

## Main results

* `Cslib.PCP.polynomialOfTerms_alphabetMembershipTerms`: the compiled polynomial is the
  indexed nodal polynomial and retains each symbol's multiplicity.
* `Cslib.PCP.eval_polynomialOfTerms_alphabetMembershipTerms`: the compiled polynomial
  vanishes exactly on symbols in the decoded alphabet.
* `Cslib.PCP.degreeOf_alphabetMembershipTerms_le`: the compiled polynomial has degree at
  most the alphabet length in the chosen slot and zero in every other slot.
* `Cslib.PCP.polynomialOfTerms_alphabetMembershipTerms_of_nodup`: for distinct decoded symbols,
  the compiler gives the monic nodal polynomial of their finite set in the chosen slot.
* `Cslib.PCP.degreeOf_alphabetMembershipTerms_of_nodup`: the same distinctness condition gives
  the alphabet cardinality bound in the chosen slot and degree zero in every other slot.
* `Cslib.PCP.computableInPolyTime_alphabetMembershipTerms`: the compiler takes polynomial
  time in the explicit input words and the binary variable index.
-/

public section

namespace Cslib.PCP

open BinaryField Turing.MultiTapeTM
open Cslib.ForMathlib.MvPolynomial (degreeOf_toMvPolynomial_le)

/-- The terms for membership of one answer in an explicit alphabet. The modulus tail omits
its leading one, and alphabet words are read at the modulus width. -/
def alphabetMembershipTerms (tail : List Bool) (alphabet : List (List Bool))
    (index : ℕ) : List PolynomialTerm :=
  PolynomialTerm.ofCoefficients index (nodalWords tail alphabet)

/-- Each term of the alphabet test is a power of the designated variable, of degree at most
the alphabet length. -/
theorem factors_of_mem_alphabetMembershipTerms {tail : List Bool} {alphabet : List (List Bool)}
    {index : ℕ} {term : PolynomialTerm}
    (hterm : term ∈ alphabetMembershipTerms tail alphabet index) :
    ∃ degree ≤ alphabet.length, term.factors = List.replicate degree index := by
  obtain ⟨d, hd, hfac⟩ := PolynomialTerm.factors_of_mem_ofCoefficients hterm
  rw [length_nodalWords] at hd
  exact ⟨d, Nat.le_of_lt_succ hd, hfac⟩

/-- The compiled polynomial places one linear factor per alphabet entry in the chosen slot. -/
theorem polynomialOfTerms_alphabetMembershipTerms (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (alphabet : List (List Bool))
    (index : ℕ) :
    let decode := fieldOfBits (modulusBasis tail)
    polynomialOfTerms (modulusBasis tail) (alphabetMembershipTerms tail alphabet index) =
      (Lagrange.nodal (Finset.range alphabet.length)
        (fun j => decode (alphabet.getD j []))).toMvPolynomial index := by
  intro decode
  change _ = Polynomial.aeval (MvPolynomial.X index) _
  rw [alphabetMembershipTerms, polynomialOfTerms_ofCoefficients, ofCoeffList_nodalWords]

/-- The terms vanish exactly when the chosen variable belongs to the decoded alphabet. -/
theorem eval_polynomialOfTerms_alphabetMembershipTerms (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (alphabet : List (List Bool))
    (index : ℕ) (x : ℕ → AdjoinRoot (polyOfBits (tail ++ [true]))) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail)
      (alphabetMembershipTerms tail alphabet index)) = 0 ↔
      x index ∈ alphabet.map (fieldOfBits (modulusBasis tail)) := by
  rw [polynomialOfTerms_alphabetMembershipTerms, MvPolynomial.eval_toMvPolynomial,
    ← ofCoeffList_nodalWords tail alphabet]
  exact eval_nodalWords_eq_zero_iff tail alphabet (x index)

/-- The compiled polynomial has degree at most the alphabet length in the chosen slot and
degree zero in every other slot. -/
theorem degreeOf_alphabetMembershipTerms_le (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (alphabet : List (List Bool))
    (index j : ℕ) :
    (polynomialOfTerms (modulusBasis tail)
      (alphabetMembershipTerms tail alphabet index)).degreeOf j ≤
      if j = index then alphabet.length else 0 := by
  rw [polynomialOfTerms_alphabetMembershipTerms]
  refine (degreeOf_toMvPolynomial_le _ index j).trans ?_
  split_ifs with hj
  · subst j
    simp [Lagrange.natDegree_nodal]
  · simp

/-- With distinct decoded symbols, the compiled polynomial is the monic nodal polynomial of
their finite set placed in the chosen variable. -/
theorem polynomialOfTerms_alphabetMembershipTerms_of_nodup (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))]
    [DecidableEq (AdjoinRoot (polyOfBits (tail ++ [true])))]
    (alphabet : List (List Bool)) (index : ℕ) :
    let decoded := alphabet.map (fieldOfBits (modulusBasis tail))
    decoded.Nodup →
      polynomialOfTerms (modulusBasis tail) (alphabetMembershipTerms tail alphabet index) =
        (Lagrange.nodal decoded.toFinset id).toMvPolynomial index := by
  intro decoded hnodup
  have hlen : decoded.length = alphabet.length := List.length_map _
  rw [polynomialOfTerms_alphabetMembershipTerms, Lagrange.nodal_eq, Lagrange.nodal_eq]
  apply congrArg (Polynomial.toMvPolynomial index)
  rw [List.prod_toFinset _ hnodup, ← Fin.prod_univ_fun_getElem, ← hlen, Finset.prod_range]
  apply Finset.prod_congr rfl
  intro i _
  have hi : i.val < alphabet.length := i.isLt.trans_eq hlen
  simp only [List.getD_eq_getElem _ _ hi, decoded, List.getElem_map, id_eq]

/-- The number of distinct alphabet symbols bounds the degree when every decoded symbol occurs
once. All variables other than the chosen slot have degree zero. -/
theorem degreeOf_alphabetMembershipTerms_of_nodup (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))]
    [DecidableEq (AdjoinRoot (polyOfBits (tail ++ [true])))]
    (alphabet : List (List Bool)) (index j : ℕ) :
    let decoded := alphabet.map (fieldOfBits (modulusBasis tail))
    decoded.Nodup →
      (polynomialOfTerms (modulusBasis tail) (alphabetMembershipTerms tail alphabet index)).degreeOf
        j ≤ if j = index then decoded.toFinset.card else 0 := by
  intro decoded hnodup
  rw [polynomialOfTerms_alphabetMembershipTerms_of_nodup tail alphabet index hnodup]
  simpa only [Lagrange.natDegree_nodal] using
    degreeOf_toMvPolynomial_le (Lagrange.nodal decoded.toFinset id) index j

/-- Compiling the terms takes polynomial time in the modulus tail, explicitly framed alphabet,
and binary variable index. -/
@[fun_prop]
theorem computableInPolyTime_alphabetMembershipTerms {I : Type} {enc : I ↪ List Bool}
    {tail : I → List Bool} {alphabet : I → List (List Bool)} {index : I → ℕ}
    (htail : ComputableInPolyTime tail enc encBits)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hindex : ComputableInPolyTime index enc encNat) :
    ComputableInPolyTime (fun a => alphabetMembershipTerms (tail a) (alphabet a) (index a))
      enc (encList PolynomialTerm.enc) :=
  computableInPolyTime_ofCoefficients hindex (computableInPolyTime_nodalWords htail halphabet)

end Cslib.PCP
