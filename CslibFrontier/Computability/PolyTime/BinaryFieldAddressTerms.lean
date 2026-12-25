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
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Data.List.Filter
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
* `Cslib.BinaryField.addressedTermsAt`: evaluate the address indicators at a fixed word
  before multiplying them into the slices.

## Main results

* `Cslib.BinaryField.polynomialOfTerms_indicatorTerms`,
  `Cslib.BinaryField.polynomialOfTerms_addressedTerms`: decoded polynomial expansions.
* `Cslib.BinaryField.eval_indicatorTerms`: the indicator selects its prescribed node.
* `Cslib.BinaryField.eval_addressedTerms`: evaluation at an address selects its polynomial.
* `Cslib.BinaryField.eval_addressedTermsAt`: specializing the address indicators preserves
  evaluation at that address.
* `Cslib.BinaryField.degreeOf_addressedTerms_le`: individual degree bounds add the
  interpolation contribution only in the address variable.
* `Cslib.BinaryField.computableInPolyTime_addressedTerms`: assembly is polynomial-time
  in the explicit framed lists.
-/

public section

namespace Cslib.BinaryField

open BitString Turing.MultiTapeTM ComputableInPolyTime
open Cslib.ForMathlib.MvPolynomial (degreeOf_toMvPolynomial_le)

private def indicatorCoefficients (tail : List Bool) (nodes : List (List Bool))
    (index : ℕ) : List (List Bool) :=
  interpolateWords tail nodes ((List.range nodes.length).map fun i =>
    if index == i then [true] else [])

/-- Interpolate the indicator for one index in the supplied node list and place it in one variable.
An out-of-range index gives zero at every node. -/
def indicatorTerms (tail : List Bool) (nodes : List (List Bool)) (slot index : ℕ) :
    List PolynomialTerm :=
  PolynomialTerm.ofCoefficients slot (indicatorCoefficients tail nodes index)

/-- Each indicator term is a power of the designated variable, of degree below the node count. -/
theorem factors_of_mem_indicatorTerms {tail : List Bool} {nodes : List (List Bool)}
    {slot index : ℕ} {term : PolynomialTerm}
    (hterm : term ∈ indicatorTerms tail nodes slot index) :
    ∃ degree < nodes.length, term.factors = List.replicate degree slot := by
  simpa only [indicatorCoefficients, length_interpolateWords] using
    PolynomialTerm.factors_of_mem_ofCoefficients hterm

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
  polytime [indicatorTerms, indicatorCoefficients]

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

/-- Evaluate each address indicator at `point` and multiply its scalar into the corresponding
slice. The output has the factor lists of the slices, with no factors from the indicators. -/
def addressedTermsAt (tail : List Bool) (nodes : List (List Bool)) (point : List Bool)
    (slices : List (List PolynomialTerm)) : List PolynomialTerm :=
  let table := powerMulTable (tail ++ [true])
  (List.range nodes.length).flatMap fun i =>
    let weight := evalCoefficientWords tail (indicatorCoefficients tail nodes i) point
    mulTerms table [⟨weight, []⟩] (slices.getD i [])

/-- Specialization leaves every factor list unchanged from its source slice. -/
theorem exists_slice_of_mem_addressedTermsAt {tail point : List Bool}
    {nodes : List (List Bool)} {slices : List (List PolynomialTerm)} {term : PolynomialTerm}
    (hterm : term ∈ addressedTermsAt tail nodes point slices) :
    ∃ i < nodes.length, ∃ source ∈ slices.getD i [], term.factors = source.factors := by
  simp only [addressedTermsAt, mulTerms, List.mem_flatMap, List.mem_range,
    List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_map,
    List.nil_append] at hterm
  obtain ⟨i, hi, source, hsource, rfl⟩ := hterm
  exact ⟨i, hi, source, hsource, rfl⟩

/-- Evaluating the specialized list gives the original evaluation when the address variable
decodes to the fixed point. This equality also holds for slices that use the address. -/
theorem eval_addressedTermsAt (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (nodes : List (List Bool))
    (address : ℕ) (point : List Bool) (slices : List (List PolynomialTerm))
    (x : ℕ → AdjoinRoot (polyOfBits (tail ++ [true])))
    (hx : x address = fieldOfBits (modulusBasis tail) point) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail)
      (addressedTermsAt tail nodes point slices)) =
      MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail)
        (addressedTerms tail nodes address slices)) := by
  rw [addressedTermsAt, addressedTerms, polynomialOfTerms_flatMap, polynomialOfTerms_flatMap,
    map_list_sum, map_list_sum]
  simp only [List.map_map, Function.comp_def, map_mul,
    polynomialOfTerms_mulTerms (isMulTable_modulusBasis tail)]
  congr 1
  apply List.map_congr_left
  intro i _
  congr 1
  rw [polynomialOfTerms_indicatorTerms, MvPolynomial.eval_toMvPolynomial, hx]
  simp only [polynomialOfTerms_eq_sum, List.map_singleton, List.sum_singleton, List.map_nil,
    List.prod_nil, mul_one, MvPolynomial.eval_C, fieldOfBits_evalCoefficientWords]
  rfl

/-- The specialized address assembly takes polynomial time in the framed inputs. -/
@[fun_prop]
theorem computableInPolyTime_addressedTermsAt {I : Type} {enc : I ↪ List Bool}
    {tail point : I → List Bool} {nodes : I → List (List Bool)}
    {slices : I → List (List PolynomialTerm)}
    (htail : ComputableInPolyTime tail enc encBits)
    (hnodes : ComputableInPolyTime nodes enc (encList encBits))
    (hpoint : ComputableInPolyTime point enc encBits)
    (hslices : ComputableInPolyTime slices enc (encList (encList PolynomialTerm.enc))) :
    ComputableInPolyTime (fun a => addressedTermsAt (tail a) (nodes a) (point a) (slices a))
      enc (encList PolynomialTerm.enc) := by
  let params := encProd (encProd encBits (encList encBits))
    (encProd encBits (encList (encList PolynomialTerm.enc)))
  have := @PolynomialTerm.enc_mk_polyTime
  refine flatMapWith (encP := params) (encA := encUnary)
    (f := fun (((tail, nodes), (point, slices)), i) =>
      mulTerms (powerMulTable (tail ++ [true]))
        [⟨evalCoefficientWords tail (indicatorCoefficients tail nodes i) point, []⟩]
        (slices.getD i []))
    (par := fun a => ((tail a, nodes a), (point a, slices a)))
    (list := fun a => List.range (nodes a).length) ?_ ?_ (by polytime)
  · polytime [params, indicatorCoefficients]
  · exact (htail.prod hnodes).prod (hpoint.prod hslices)

/-- Sum the coefficients of terms with identical ordered factor lists. Each distinct list
occurs once in the output, with a coefficient padded to the supplied width. -/
def collectTerms (width : ℕ) (terms : List PolynomialTerm) : List PolynomialTerm :=
  (terms.map PolynomialTerm.factors).dedup.map fun factors =>
    ⟨listXor width ((terms.filter fun term => term.factors == factors).map
      PolynomialTerm.coefficient), factors⟩

/-- All collected coefficients have the output width. The collected factor lists are distinct
and come from the input. -/
theorem collectTerms_spec (width : ℕ) (terms : List PolynomialTerm) :
    ((collectTerms width terms).map PolynomialTerm.factors).Nodup ∧
      ∀ term ∈ collectTerms width terms, term.coefficient.length = width ∧
        ∃ source ∈ terms, term.factors = source.factors := by
  constructor
  · rw [collectTerms, List.map_map]
    change (List.map id (terms.map PolynomialTerm.factors).dedup).Nodup
    rw [List.map_id_fun]
    exact List.nodup_dedup _
  · intro term hterm
    obtain ⟨key, hkey, rfl⟩ := List.mem_map.mp hterm
    obtain ⟨source, hsource, rfl⟩ := List.mem_map.mp (List.mem_dedup.mp hkey)
    exact ⟨length_listXor _ _, source, hsource, rfl⟩

private theorem sum_filter_factor_eq {R : Type*} [AddCommMonoid R]
    (terms : List PolynomialTerm) (f : PolynomialTerm → R) (factors : List ℕ) :
    ((terms.filter (fun term => term.factors == factors)).map f).sum =
      ∑ i ∈ (Finset.univ : Finset (Fin terms.length)).filter
        (fun i => terms[i].factors = factors), f terms[i] := by
  rw [Finset.sum_filter, List.sum_map_filter]
  simp only [beq_iff_eq]
  exact (Fin.sum_univ_fun_getElem _ _).symm

/-- Collecting identical factor lists preserves the decoded polynomial. -/
theorem polynomialOfTerms_collectTerms {F : Type*} [Field F] [Algebra (ZMod 2) F] {n : ℕ}
    (B : Module.Basis (Fin n) (ZMod 2) F) (terms : List PolynomialTerm) :
    polynomialOfTerms B (collectTerms n terms) = polynomialOfTerms B terms := by
  let factors := terms.map PolynomialTerm.factors
  let contribution := fun term : PolynomialTerm =>
    MvPolynomial.C (fieldOfBits B term.coefficient) *
      (term.factors.map (MvPolynomial.X : ℕ → MvPolynomial ℕ F)).prod
  rw [polynomialOfTerms_eq_sum B terms]
  change polynomialOfTerms B (collectTerms n terms) = (terms.map contribution).sum
  rw [collectTerms, polynomialOfTerms_eq_sum, List.map_map,
    ← List.sum_toFinset _ (List.nodup_dedup factors), ← Fin.sum_univ_fun_getElem]
  have hm (i : Fin terms.length) : terms[i].factors ∈ factors.dedup.toFinset := by
    exact List.mem_toFinset.mpr (List.mem_dedup.mpr
      (List.mem_map_of_mem (List.getElem_mem i.isLt)))
  refine Eq.trans ?_ (Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (g := fun i : Fin terms.length => terms[i].factors) (fun i _ => hm i)
    (fun i : Fin terms.length => contribution terms[i]))
  refine Finset.sum_congr rfl fun key _ => ?_
  simp only [Function.comp_apply, fieldOfBits_listXor, List.map_map, map_list_sum,
    ← List.sum_map_mul_right]
  rw [← sum_filter_factor_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro term hterm
  have heq : term.factors = key := beq_iff_eq.mp (List.mem_filter.mp hterm).2
  simp only [contribution, heq]

/-- Collecting factors is polynomial-time in the framed term list and the unary field width. -/
@[fun_prop]
theorem computableInPolyTime_collectTerms {I : Type} {enc : I ↪ List Bool}
    {width : I → ℕ} {terms : I → List PolynomialTerm}
    (hwidth : ComputableInPolyTime width enc encUnary)
    (hterms : ComputableInPolyTime terms enc (encList PolynomialTerm.enc)) :
    ComputableInPolyTime (fun a => collectTerms (width a) (terms a))
      enc (encList PolynomialTerm.enc) := by
  let params := encProd encUnary (encList PolynomialTerm.enc)
  let key := encList encNat
  let input := encProd params key
  have hkeys : ComputableInPolyTime (fun a => (terms a).map PolynomialTerm.factors)
      enc (encList key) :=
    (map (PolynomialTerm.enc_factors_polyTime id')).comp hterms
  unfold collectTerms
  refine mapWith (encP := params) (encA := key) (encB := PolynomialTerm.enc)
    (f := fun p : (ℕ × List PolynomialTerm) × List ℕ =>
      ⟨listXor p.1.1 ((p.1.2.filter fun term => term.factors == p.2).map
        PolynomialTerm.coefficient), p.2⟩)
    (par := fun a => (width a, terms a)) ?_ (hwidth.prod hterms) (dedup hkeys)
  have htest : ComputableInPolyTime
      (fun p : ((ℕ × List PolynomialTerm) × List ℕ) × PolynomialTerm =>
        p.2.factors == p.1.2)
      (encProd input PolynomialTerm.enc) encBool := by
    have heq := decide_eq'
      (PolynomialTerm.enc_factors_polyTime (snd input PolynomialTerm.enc))
      ((snd params key).comp (fst input PolynomialTerm.enc))
    exact heq.of_enc_eq fun _ => by simp only [beq_eq_decide, Function.comp_apply]
  have hfilter : ComputableInPolyTime
      (fun p : (ℕ × List PolynomialTerm) × List ℕ =>
        p.1.2.filter fun term => term.factors == p.2)
      input (encList PolynomialTerm.enc) :=
    filterWithInput ((snd encUnary (encList PolynomialTerm.enc)).comp (fst params key)) htest
  exact PolynomialTerm.enc_mk_polyTime
    (bitsXorWithInput ((fst encUnary (encList PolynomialTerm.enc)).comp (fst params key))
      ((map (PolynomialTerm.enc_coefficient_polyTime id')).comp hfilter))
    (snd params key)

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
