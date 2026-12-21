/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PolyTime.BinaryFieldInterpolation
public import CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.MvPolynomial.PolynomialDegree
import CslibFrontier.Tactic.PolyTime

/-!
# Addressed interpolation of binary-field polynomial terms

An address variable can select one of a list of polynomials at the supplied nodes. Multiply
each polynomial by its univariate Lagrange indicator and sum in the existing term format.
This implements the address interpolation step of [BenSassonSudan2008], §5.2, p. 583,
equation (5.5). The decoded node list gives the paper's address set `H`. The slices supply
either a local constraint or an alphabet check, and the numeric address slot specifies the
variable corresponding to `x`. The caller supplies the nodes and the compiled slices.

## Main definitions

* `Cslib.BinaryField.indicatorTerms`: compile a node indicator in one variable.
* `Cslib.BinaryField.addressedTerms`: assemble the polynomial term lists at the supplied nodes.

## Main results

* `Cslib.BinaryField.polynomialOfTerms_indicatorTerms`,
  `Cslib.BinaryField.polynomialOfTerms_addressedTerms`: decoded polynomial expansions.
* `Cslib.BinaryField.eval_indicatorTerms`: the indicator selects its prescribed node.
* `Cslib.BinaryField.eval_addressedTerms`: evaluation at an address selects its polynomial.
* `Cslib.BinaryField.degreeOf_addressedTerms_le`: individual degree bounds add the
  interpolation contribution only in the address variable.
* `Cslib.BinaryField.computableInPolyTime_addressedTerms`: assembly is polynomial-time
  in the explicit framed lists.
-/

public section

namespace Cslib.BinaryField

open Turing.MultiTapeTM ComputableInPolyTime
open Cslib.ForMathlib.MvPolynomial (degreeOf_toMvPolynomial_le)

/-- Interpolate the indicator for one index in the supplied node list and place it in one variable.
An out-of-range index gives zero at every node. -/
@[expose] def indicatorTerms (tail : List Bool) (nodes : List (List Bool)) (slot index : ℕ) :
    List PolynomialTerm :=
  let values := (List.range nodes.length).map fun i => if index == i then [true] else []
  PolynomialTerm.ofCoefficients slot (interpolateWords tail nodes values)

/-- The decoded polynomial of `indicatorTerms` is the univariate interpolated indicator embedded
into variable `slot`. -/
theorem polynomialOfTerms_indicatorTerms (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (nodes : List (List Bool))
    (slot index : ℕ) :
    polynomialOfTerms (modulusBasis tail) (indicatorTerms tail nodes slot index) =
      Polynomial.toMvPolynomial slot
        (Polynomial.ofCoeffList ((interpolateWords tail nodes
          ((List.range nodes.length).map fun i => if index == i then [true] else [])).map
            (fieldOfBits (modulusBasis tail)))) := by
  rw [indicatorTerms, polynomialOfTerms_ofCoefficients]
  rfl

/-- At a decoded node, the indicator is one at the prescribed index and zero elsewhere. -/
theorem eval_indicatorTerms (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (nodes : List (List Bool))
    (slot index : ℕ) (sample : Fin nodes.length)
    (x : ℕ → AdjoinRoot (polyOfBits (tail ++ [true])))
    (hdistinct : Function.Injective fun i : Fin nodes.length =>
      fieldOfBits (modulusBasis tail) (nodes.getD i []))
    (hx : x slot = fieldOfBits (modulusBasis tail) (nodes.getD sample [])) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail)
      (indicatorTerms tail nodes slot index)) = if sample.val = index then 1 else 0 := by
  rw [polynomialOfTerms_indicatorTerms, MvPolynomial.eval_toMvPolynomial, hx,
    eval_interpolateWords tail nodes _ hdistinct sample, List.getD_map_range _ _ sample.isLt]
  simp only [beq_iff_eq]
  by_cases h : sample.val = index
  · simp [h, fieldOfBits_modulusBasis_one]
  · simp [h, Ne.symm h, fieldOfBits_nil]

/-- Compiling the indicator is polynomial-time with a unary node index and binary variable index. -/
@[fun_prop]
theorem computableInPolyTime_indicatorTerms {I : Type} {enc : I ↪ List Bool}
    {tail : I → List Bool} {nodes : I → List (List Bool)} {slot index : I → ℕ}
    (htail : ComputableInPolyTime tail enc encBits)
    (hnodes : ComputableInPolyTime nodes enc (encList encBits))
    (hslot : ComputableInPolyTime slot enc encNat)
    (hindex : ComputableInPolyTime index enc encUnary) :
    ComputableInPolyTime (fun x => indicatorTerms (tail x) (nodes x) (slot x) (index x))
      enc (encList PolynomialTerm.enc) := by
  have := @computableInPolyTime_ofCoefficients
  polytime [indicatorTerms]

/-- The indicator contributes degree at most the node count minus one in its variable,
and zero in every other variable. -/
theorem degreeOf_indicatorTerms_le (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (nodes : List (List Bool))
    (slot index j : ℕ) :
    (polynomialOfTerms (modulusBasis tail) (indicatorTerms tail nodes slot index)).degreeOf j
      ≤ if j = slot then nodes.length - 1 else 0 := by
  rw [polynomialOfTerms_indicatorTerms]
  refine (degreeOf_toMvPolynomial_le _ slot j).trans ?_
  split_ifs
  · exact Polynomial.natDegree_le_pred_of_degree_lt (degree_interpolateWords_lt _ _ _)
  · exact Nat.zero_le _

/-- Assemble terms for an address-indexed list of polynomials. Each node selects the slice
at its list index. Missing slices are zero and extra slices are ignored. -/
@[expose] def addressedTerms (tail : List Bool) (nodes : List (List Bool)) (address : ℕ)
    (slices : List (List PolynomialTerm)) : List PolynomialTerm :=
  let table := powerMulTable (tail ++ [true])
  (List.range nodes.length).flatMap fun i =>
    mulTerms table (indicatorTerms tail nodes address i) (slices.getD i [])

/-- The decoded polynomial of `addressedTerms` is the sum over node indices of each slice
multiplied by its address indicator. -/
theorem polynomialOfTerms_addressedTerms (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (nodes : List (List Bool)) (address : ℕ)
    (slices : List (List PolynomialTerm)) :
    polynomialOfTerms (modulusBasis tail) (addressedTerms tail nodes address slices) =
      ∑ i : Fin nodes.length,
        polynomialOfTerms (modulusBasis tail) (indicatorTerms tail nodes address i) *
          polynomialOfTerms (modulusBasis tail) (slices.getD i []) := by
  rw [addressedTerms, polynomialOfTerms_flatMap, ← Fin.sum_univ_fun_getElem]
  simp only [List.getElem_range, polynomialOfTerms_mulTerms (isMulTable_modulusBasis tail)]
  exact Fintype.sum_equiv (finCongr List.length_range) _ _ fun _ => rfl

/-- At a distinct decoded address, the assembled terms evaluate to the corresponding slice.
The valuation supplies the address as well as any variables used by that slice. -/
theorem eval_addressedTerms (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (nodes : List (List Bool)) (address : ℕ)
    (slices : List (List PolynomialTerm)) (sample : Fin nodes.length)
    (x : ℕ → AdjoinRoot (polyOfBits (tail ++ [true])))
    (hdistinct : Function.Injective fun i : Fin nodes.length =>
      fieldOfBits (modulusBasis tail) (nodes.getD i []))
    (hx : x address = fieldOfBits (modulusBasis tail) (nodes.getD sample [])) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail)
      (addressedTerms tail nodes address slices)) =
      MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail) (slices.getD sample [])) := by
  simp only [polynomialOfTerms_addressedTerms, map_sum, map_mul,
    eval_indicatorTerms tail nodes address _ sample x hdistinct hx, Fin.val_inj,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Assembly adds at most the number of nodes minus one to the slice degree in the address
variable. Every other variable keeps its slice bound. -/
theorem degreeOf_addressedTerms_le (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (nodes : List (List Bool)) (address : ℕ)
    (slices : List (List PolynomialTerm)) (j bound : ℕ)
    (hbound : ∀ i : Fin nodes.length,
      (polynomialOfTerms (modulusBasis tail) (slices.getD i [])).degreeOf j ≤ bound) :
    (polynomialOfTerms (modulusBasis tail) (addressedTerms tail nodes address slices)).degreeOf j ≤
      (if j = address then nodes.length - 1 else 0) + bound := by
  rw [polynomialOfTerms_addressedTerms]
  refine (MvPolynomial.degreeOf_sum_le j _ _).trans (Finset.sup_le fun i _ => ?_)
  exact (MvPolynomial.degreeOf_mul_le j _ _).trans
    (Nat.add_le_add (degreeOf_indicatorTerms_le tail nodes address i j) (hbound i))

/-- Address assembly is polynomial-time in the modulus, node words, binary address slot,
and framed slices. -/
@[fun_prop]
theorem computableInPolyTime_addressedTerms {I : Type} {enc : I ↪ List Bool}
    {tail : I → List Bool} {nodes : I → List (List Bool)} {address : I → ℕ}
    {slices : I → List (List PolynomialTerm)}
    (htail : ComputableInPolyTime tail enc encBits)
    (hnodes : ComputableInPolyTime nodes enc (encList encBits))
    (haddress : ComputableInPolyTime address enc encNat)
    (hslices : ComputableInPolyTime slices enc (encList (encList PolynomialTerm.enc))) :
    ComputableInPolyTime (fun a => addressedTerms (tail a) (nodes a) (address a) (slices a))
      enc (encList PolynomialTerm.enc) := by
  let params := encProd encTable
    (encProd (encProd encBits (encList encBits))
      (encProd encNat (encList (encList PolynomialTerm.enc))))
  refine flatMapWith (encP := params) (encA := encUnary)
    (f := fun ((table, (tail, nodes), (address, slices)), i) =>
      mulTerms table (indicatorTerms tail nodes address i) (slices.getD i []))
    (par := fun a => (powerMulTable (tail a ++ [true]), (tail a, nodes a), (address a, slices a)))
    (list := fun a => List.range (nodes a).length) ?_ ?_ (by polytime)
  all_goals polytime [params]

end Cslib.BinaryField
