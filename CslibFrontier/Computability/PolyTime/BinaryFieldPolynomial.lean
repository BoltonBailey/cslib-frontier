/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Computability.PolyTime.BinaryField
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.CoeffList
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Evaluation of multivariate polynomials in binary field coordinates

A term carries a coefficient word and the list of its factor indices. Repeated indices
give powers, so the encoded size charges for each factor. The evaluator takes an explicit
multiplication table and variable words. Missing variables have value zero.
The intended client is the constraint comparison in `Cslib.PCP.affineProximityOracleCheck`,
which evaluates the constraint on the ordered labeling replies followed by the sampled point.
See #12028 for the underlying affine verifier.

## Main results

* `Cslib.BinaryField.fieldOfBits_evalPolynomialWords`: evaluation agrees with the represented
  multivariate polynomial.
* `Cslib.BinaryField.computableInPolyTime_evalPolynomialWords`: evaluation takes polynomial
  time in the explicit table, term list and variable words.
* `Cslib.BinaryField.polynomialOfTerms_ofCoefficients`: converting constant-first coefficients
  to terms represents the corresponding polynomial in one chosen variable.
* `Cslib.BinaryField.polynomialOfTerms_mulTerms`: multiplying two lists of terms represents the
  product in the same basis.
-/

public section

namespace Cslib.BinaryField

open BitString Module Turing.MultiTapeTM ComputableInPolyTime

/-- One coefficient and the variable indices of its factors, with multiplicity. -/
structure PolynomialTerm where
  /-- The coefficient in binary basis order. -/
  coefficient : List Bool
  /-- One binary-encoded variable index per factor occurrence. -/
  factors : List ℕ

namespace PolynomialTerm

/-- A delimited coefficient word followed by the concatenation of individually delimited
variable index words, each in least-significant-bit-first binary. The index words occupy
the rest of the encoding. -/
enc_structure enc : PolynomialTerm where
  coefficient : encBits, factors : (encList encNat)

/-- Evaluate one term in the supplied multiplication table, multiplying its coefficient word by
the coordinate words at its factor indices. Out-of-range variable indices evaluate to zero. -/
@[expose] def evalWord (table : List (List (List Bool))) (values : List (List Bool))
    (term : PolynomialTerm) : List Bool :=
  term.factors.foldl (fun acc i => fieldMul table acc (values.getD i []))
    (listXor table.length [term.coefficient])

/-- Evaluating one term returns one bit per row of the multiplication table. -/
theorem length_evalWord (table : List (List (List Bool))) (values : List (List Bool))
    (term : PolynomialTerm) : (evalWord table values term).length = table.length := by
  unfold evalWord
  apply List.foldlRecOn (motive := fun acc : List Bool => acc.length = table.length)
  · exact length_listXor _ _
  · exact fun _ _ _ _ => length_fieldMul _ _ _

private theorem polyTime_evalWord {α : Type} {input : α ↪ List Bool}
    {table : α → List (List (List Bool))} {values : α → List (List Bool)}
    {term : α → PolynomialTerm}
    (htable : ComputableInPolyTime table input encTable)
    (hvalues : ComputableInPolyTime values input (encList encBits))
    (hterm : ComputableInPolyTime term input enc) :
    ComputableInPolyTime (fun a => evalWord (table a) (values a) (term a)) input encBits := by
  unfold evalWord
  have hwidth := (length_list (encList encBits)).comp htable
  have hstep : ComputableInPolyTime
      (fun p : ((List (List (List Bool)) × List (List Bool)) × List Bool) × ℕ =>
        fieldMul p.1.1.1 p.1.2 (p.1.1.2.getD p.2 []))
      (encProd (encProd (encProd encTable (encList encBits)) encBits) encNat) encBits :=
    computableInPolyTime_fieldMul' (by polytime) (by polytime)
      (listGetD_binary [] (by polytime) (by polytime))
  refine foldlWith_inv (step := fun p acc i => fieldMul p.1 acc (p.2.getD i []))
    (htable.prod hvalues) (enc_factors_polyTime hterm)
    (by polytime : ComputableInPolyTime
      (fun a => listXor (table a).length [(term a).coefficient]) input encBits) hstep
    (fun a word => word.length = (table a).length)
    (fun a => length_listXor _ _) (fun a _ i _ _ => length_fieldMul _ _ _)
    hwidth.polyBounded_length fun a word hword => ?_
  simp only [encBits_apply, hword, Function.comp_apply, encUnary_apply, List.length_replicate,
    le_refl]

end PolynomialTerm

attribute [local fun_prop] PolynomialTerm.enc_mk_polyTime PolynomialTerm.enc_coefficient_polyTime
  PolynomialTerm.enc_factors_polyTime PolynomialTerm.polyTime_evalWord

/-- Evaluate the list of terms using the supplied multiplication table. Replies and coefficients
are interpreted as basis coordinates, with missing bits treated as zero. -/
@[expose] def evalPolynomialWords (table : List (List (List Bool))) (terms : List PolynomialTerm)
    (values : List (List Bool)) : List Bool :=
  listXor table.length (terms.map (PolynomialTerm.evalWord table values))

/-- The evaluator returns one bit per row of the multiplication table. -/
theorem length_evalPolynomialWords (table : List (List (List Bool))) (terms : List PolynomialTerm)
    (values : List (List Bool)) : (evalPolynomialWords table terms values).length = table.length :=
  length_listXor _ _

/-- The polynomial represented by the term list in the supplied ordered basis. -/
noncomputable def polynomialOfTerms {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Basis (Fin n) (ZMod 2) F) (terms : List PolynomialTerm) : MvPolynomial ℕ F :=
  (terms.map fun term =>
    MvPolynomial.C (fieldOfBits B term.coefficient) * (term.factors.map MvPolynomial.X).prod).sum

/-- Identify the polynomial of a term list by its decoded coefficients and factor indices. -/
theorem polynomialOfTerms_eq_sum {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Basis (Fin n) (ZMod 2) F) (terms : List PolynomialTerm) :
    polynomialOfTerms B terms =
      (terms.map fun term =>
        MvPolynomial.C (fieldOfBits B term.coefficient) *
          (term.factors.map MvPolynomial.X).prod).sum := by
  simp only [polynomialOfTerms]

/-- Concatenating term lists represents the sum of their polynomials. -/
theorem polynomialOfTerms_flatMap {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Basis (Fin n) (ZMod 2) F) {α : Type*} (rows : List α) (terms : α → List PolynomialTerm) :
    polynomialOfTerms B (rows.flatMap terms) =
      (rows.map fun row => polynomialOfTerms B (terms row)).sum := by
  simp only [polynomialOfTerms_eq_sum, List.sum_map_flatMap]

/-- Turn constant-first coefficients into terms in one variable. The term for degree `i`
contains `i` copies of the binary variable index. -/
@[expose] def PolynomialTerm.ofCoefficients (index : ℕ) (coefficients : List (List Bool)) :
    List PolynomialTerm :=
  coefficients.zipIdx.map fun (coefficient, degree) =>
    ⟨coefficient, List.replicate degree index⟩

/-- Converting a coefficient list preserves its length, producing one term per degree. -/
theorem PolynomialTerm.length_ofCoefficients (index : ℕ) (coefficients : List (List Bool)) :
    (PolynomialTerm.ofCoefficients index coefficients).length = coefficients.length := by
  simp [PolynomialTerm.ofCoefficients]

/-- Each emitted factor list repeats the designated index once per degree. -/
theorem PolynomialTerm.factors_of_mem_ofCoefficients {index : ℕ}
    {coefficients : List (List Bool)} {term : PolynomialTerm}
    (hterm : term ∈ PolynomialTerm.ofCoefficients index coefficients) :
    ∃ degree < coefficients.length, term.factors = List.replicate degree index := by
  obtain ⟨⟨word, degree⟩, hdeg, rfl⟩ := List.mem_map.mp hterm
  exact ⟨degree, List.snd_lt_of_mem_zipIdx hdeg, rfl⟩

/-- The converted terms represent the coefficient-list polynomial in the chosen variable. -/
theorem polynomialOfTerms_ofCoefficients {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Basis (Fin n) (ZMod 2) F) (index : ℕ) (coefficients : List (List Bool)) :
    polynomialOfTerms B (PolynomialTerm.ofCoefficients index coefficients) =
      Polynomial.aeval (MvPolynomial.X index)
        (Polynomial.ofCoeffList (coefficients.map (fieldOfBits B))) := by
  let X : MvPolynomial ℕ F := MvPolynomial.X index
  have hsum (offset : ℕ) :
      ((coefficients.zipIdx offset).map fun (word, degree) =>
        MvPolynomial.C (fieldOfBits B word) * X ^ degree).sum =
      X ^ offset * Polynomial.aeval X
        (Polynomial.ofCoeffList (coefficients.map (fieldOfBits B))) := by
    induction coefficients generalizing offset with
    | nil => simp
    | cons word rest ih =>
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih, List.map_cons,
        Polynomial.ofCoeffList_cons, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
      simp only [MvPolynomial.algebraMap_eq, pow_succ]
      ring
  rw [polynomialOfTerms_eq_sum]
  simpa only [PolynomialTerm.ofCoefficients, List.map_map, Function.comp_def, List.map_replicate,
    List.prod_replicate, pow_zero, one_mul, X] using hsum 0

/-- Expanding the powers into repeated variable indices takes polynomial time in the input
coefficient list and the binary variable index. -/
theorem computableInPolyTime_ofCoefficients {I : Type} {enc : I ↪ List Bool}
    {index : I → ℕ} {coefficients : I → List (List Bool)}
    (hindex : ComputableInPolyTime index enc encNat)
    (hcoefficients : ComputableInPolyTime coefficients enc (encList encBits)) :
    ComputableInPolyTime (fun a => PolynomialTerm.ofCoefficients (index a) (coefficients a))
      enc (encList PolynomialTerm.enc) := by
  have := zipIdx encBits
  polytime [PolynomialTerm.ofCoefficients]

/-- Multiply two term lists in the supplied multiplication table. One term is emitted per
pair, with multiplied coefficients and concatenated factor lists. -/
@[expose] def mulTerms (table : List (List (List Bool))) (left right : List PolynomialTerm) :
    List PolynomialTerm :=
  left.flatMap fun a => right.map fun b =>
    ⟨fieldMul table a.coefficient b.coefficient, a.factors ++ b.factors⟩

/-- Multiplying two term lists emits one term per pair of input terms. -/
theorem length_mulTerms (table : List (List (List Bool))) (left right : List PolynomialTerm) :
    (mulTerms table left right).length = left.length * right.length := by
  simp [mulTerms, List.length_flatMap, List.map_const', List.sum_replicate]

/-- Every coefficient word produced by `mulTerms` has one bit per row of the table. -/
theorem length_coefficient_of_mem_mulTerms {table : List (List (List Bool))}
    {left right : List PolynomialTerm} {term : PolynomialTerm}
    (hterm : term ∈ mulTerms table left right) : term.coefficient.length = table.length := by
  simp only [mulTerms, List.mem_flatMap, List.mem_map] at hterm
  obtain ⟨_, _, _, _, rfl⟩ := hterm
  exact length_fieldMul _ _ _

/-- In the basis represented by the table, the output represents the product of the inputs. -/
theorem polynomialOfTerms_mulTerms {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    {B : Basis (Fin n) (ZMod 2) F} {table : List (List (List Bool))}
    (htable : IsMulTable B table) (left right : List PolynomialTerm) :
    polynomialOfTerms B (mulTerms table left right) =
      polynomialOfTerms B left * polynomialOfTerms B right := by
  rw [mulTerms, polynomialOfTerms_flatMap]
  simp only [polynomialOfTerms_eq_sum, List.map_map, Function.comp_def]
  rw [← List.sum_map_mul_right]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro b _
  simp only [fieldOfBits_fieldMul htable, List.map_append, List.prod_append, map_mul]
  ac_rfl

/-- Pairwise multiplication is polynomial-time in the explicit table and both framed lists. -/
@[fun_prop]
theorem computableInPolyTime_mulTerms {I : Type} {enc : I ↪ List Bool}
    {table : I → List (List (List Bool))} {left right : I → List PolynomialTerm}
    (htable : ComputableInPolyTime table enc encTable)
    (hleft : ComputableInPolyTime left enc (encList PolynomialTerm.enc))
    (hright : ComputableInPolyTime right enc (encList PolynomialTerm.enc)) :
    ComputableInPolyTime (fun a => mulTerms (table a) (left a) (right a))
      enc (encList PolynomialTerm.enc) := by
  polytime [mulTerms]

/-- Under the multiplication-table specification, the evaluator computes the represented
multivariate polynomial on the decoded inputs. An out-of-range variable has value zero. -/
theorem fieldOfBits_evalPolynomialWords {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    {B : Basis (Fin n) (ZMod 2) F} {table : List (List (List Bool))}
    (htable : IsMulTable B table) (terms : List PolynomialTerm) (values : List (List Bool)) :
    fieldOfBits B (evalPolynomialWords table terms values) =
      MvPolynomial.eval (fun i => fieldOfBits B (values.getD i []))
        (polynomialOfTerms B terms) := by
  rw [evalPolynomialWords, htable.1, fieldOfBits_listXor, polynomialOfTerms_eq_sum, map_list_sum]
  simp only [List.map_map, Function.comp_def]
  apply congrArg List.sum
  apply List.map_congr_left
  intro term _
  rw [PolynomialTerm.evalWord, fieldOfBits_foldl_fieldMul htable, htable.1, fieldOfBits_listXor,
    map_mul, MvPolynomial.eval_C, map_list_prod, List.map_map]
  simp only [List.map_singleton, List.sum_singleton, Function.comp_def, MvPolynomial.eval_X]

/-- The evaluator's word computation takes polynomial time in the explicit inputs. The clock
charges for each factor occurrence and for reading each binary index. -/
theorem computableInPolyTime_evalPolynomialWords {α : Type} {input : α ↪ List Bool}
    {table : α → List (List (List Bool))} {terms : α → List PolynomialTerm}
    {values : α → List (List Bool)}
    (htable : ComputableInPolyTime table input encTable)
    (hterms : ComputableInPolyTime terms input (encList PolynomialTerm.enc))
    (hvalues : ComputableInPolyTime values input (encList encBits)) :
    ComputableInPolyTime (fun a => evalPolynomialWords (table a) (terms a) (values a))
      input encBits := by
  polytime [evalPolynomialWords]

end Cslib.BinaryField
