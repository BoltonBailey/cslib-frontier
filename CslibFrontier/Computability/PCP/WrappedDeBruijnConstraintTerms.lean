/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.PCP.BinaryAlphabetConstraint
public import CslibFrontier.Computability.PCP.WrappedDeBruijnVertexTerms
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.Last
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.FoldBounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Quantitative
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.PolyTime.BinaryFieldAddressTerms
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Last
import CslibFrontier.Tactic.PolyTime
import Mathlib.Data.List.GetD

/-!
# Address interpolation for wrapped coloring constraints

The final bit of each root word selects the original vertex slice or the translated alphabet
slice. The original slice uses the remaining packed vertex, while the translated slice tests
alphabet membership in slot one. Address interpolation places both types in one term list with
the address variable in slot eighteen. This implements the assembly in [BenSassonSudan2008],
§5.2, pp. 582–583, equation (5.5), for supplied root words and a decoded alphabet.

## Main definitions

* `Cslib.PCP.wrappedDeBruijnConstraintTerms` assembles the term list.
* `Cslib.PCP.wrappedDeBruijnConstraintTermsAt` specializes the address at a fixed point
  and collects repeated factor lists.

## Main results

* `Cslib.PCP.eval_wrappedDeBruijnConstraintTerms` recovers the corresponding polynomial on
  each supplied root ending in a tag bit, provided the decoded roots are distinct.
* `Cslib.PCP.degreeOf_wrappedDeBruijnConstraintTerms_le` bounds the answer and address degrees.
* `Cslib.PCP.eval_wrappedDeBruijnConstraintTermsAt` identifies the specialized evaluation
  with the original constraint evaluated at the fixed address.
* `Cslib.PCP.encodedLength_wrappedDeBruijnConstraintTermsAt_le` bounds the encoded collected
  terms for a binary alphabet linearly in field width, independently of the root list.
* `Cslib.PCP.computableInPolyTime_wrappedDeBruijnConstraintTerms` certifies assembly on
  explicitly encoded roots and alphabet words with a polynomial-time predicate.
-/

public section

namespace Cslib.PCP

open BinaryField Polynomial Turing.MultiTapeTM ComputableInPolyTime

private def constraintSlices (clockTail modulusTail : List Bool) (order : ℕ)
    (alphabet roots : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool) :
    List (List PolynomialTerm) :=
  let alphabetTerms := alphabetMembershipTerms modulusTail alphabet 1
  roots.map fun word =>
    if word.getLastD false then alphabetTerms
    else wrappedDeBruijnVertexTerms clockTail modulusTail order alphabet word.dropLast accepts

/-- Interpolate the local constraint slices at the supplied root words. A final zero selects
the predicate at the packed vertex in the prefix, and a final one selects alphabet membership
in slot one. The address is read in slot eighteen. -/
def wrappedDeBruijnConstraintTerms (clockTail modulusTail : List Bool) (order : ℕ)
    (alphabet roots : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool) :
    List PolynomialTerm :=
  addressedTerms modulusTail roots 18
    (constraintSlices clockTail modulusTail order alphabet roots accepts)

/-- Compile the constraint at one fixed address and collect coefficients of common factor
lists. The address variable contributes to the coefficients, leaving the answer slots free. -/
def wrappedDeBruijnConstraintTermsAt (clockTail modulusTail : List Bool) (order : ℕ)
    (alphabet roots : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (point : List Bool) : List PolynomialTerm :=
  collectTerms modulusTail.length
    (addressedTermsAt modulusTail roots point
      (constraintSlices clockTail modulusTail order alphabet roots accepts))

/-- At the fixed address, the collected terms have the same value as the interpolated terms. -/
theorem eval_wrappedDeBruijnConstraintTermsAt (clockTail modulusTail : List Bool)
    [Fact (Irreducible (polyOfBits (modulusTail ++ [true])))] (order : ℕ)
    (alphabet roots : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (point : List Bool) (x : ℕ → AdjoinRoot (polyOfBits (modulusTail ++ [true])))
    (hx : x 18 = fieldOfBits (modulusBasis modulusTail) point) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis modulusTail)
      (wrappedDeBruijnConstraintTermsAt clockTail modulusTail order alphabet roots accepts point)) =
      MvPolynomial.eval x (polynomialOfTerms (modulusBasis modulusTail)
        (wrappedDeBruijnConstraintTerms clockTail modulusTail order alphabet roots accepts)) := by
  rw [wrappedDeBruijnConstraintTermsAt, polynomialOfTerms_collectTerms]
  exact eval_addressedTermsAt modulusTail roots 18 point _ x hx

/-- With eighteen label words followed by the point, the specialized evaluator returns
the same field coordinates as the original evaluator. -/
theorem evalPolynomialWords_wrappedDeBruijnConstraintTermsAt (clockTail modulusTail : List Bool)
    [Fact (Irreducible (polyOfBits (modulusTail ++ [true])))] (order : ℕ)
    (alphabet roots : List (List Bool)) (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (point : List Bool) (labels : List (List Bool)) (hlen : labels.length = 18) :
    let table := powerMulTable (modulusTail ++ [true])
    evalPolynomialWords table
      (wrappedDeBruijnConstraintTermsAt clockTail modulusTail order alphabet roots accepts point)
      (labels ++ [point]) =
      evalPolynomialWords table
        (wrappedDeBruijnConstraintTerms clockTail modulusTail order alphabet roots accepts)
        (labels ++ [point]) := by
  let B := modulusBasis modulusTail
  let values := labels ++ [point]
  intro table
  have htable := isMulTable_modulusBasis modulusTail
  apply (fieldOfBits_eq_iff_of_length B
    ((length_evalPolynomialWords _ _ _).trans htable.1)
    ((length_evalPolynomialWords _ _ _).trans htable.1)).mp
  rw [fieldOfBits_evalPolynomialWords htable, fieldOfBits_evalPolynomialWords htable]
  have hpoint : values.getD 18 [] = point := by
    change (labels ++ [point]).getD 18 [] = point
    rw [List.getD_append_right _ _ _ _ hlen.le, hlen, Nat.sub_self]
    rfl
  exact eval_wrappedDeBruijnConstraintTermsAt clockTail modulusTail order alphabet roots
    accepts point _ (congrArg (fieldOfBits B) hpoint)

private theorem factors_of_mem_constraintSlices {clockTail modulusTail : List Bool}
    {order : ℕ} {alphabet roots : List (List Bool)} {accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool}
    {i : ℕ} (hi : i < roots.length) {term : PolynomialTerm}
    (ht : term ∈ (constraintSlices clockTail modulusTail order alphabet roots accepts).getD i []) :
    term.factors.length ≤ max alphabet.length (3 * (alphabet.length - 1)) ∧
      ∀ j ∈ term.factors, j < 18 := by
  simp only [constraintSlices, List.getD_map_of_lt _ _ [] [] hi] at ht
  split at ht
  · obtain ⟨d, hd, hfac⟩ := factors_of_mem_alphabetMembershipTerms ht
    rw [hfac]
    refine ⟨?_, ?_⟩
    · rw [List.length_replicate]
      exact hd.trans (le_max_left _ _)
    · intro j hj
      rw [(List.mem_replicate.mp hj).2]
      decide
  · obtain ⟨hlen, hslots⟩ := factors_of_mem_wrappedDeBruijnVertexTerms ht
    exact ⟨hlen.trans (le_max_right _ _), hslots⟩

/-- The specialized coefficients have the field width. Each term mentions at most three
answer factors when the input alphabet has at most two symbols. -/
theorem factors_of_mem_wrappedDeBruijnConstraintTermsAt {clockTail modulusTail point : List Bool}
    {order : ℕ} {alphabet roots : List (List Bool)} {accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool}
    (ha : alphabet.length ≤ 2) {term : PolynomialTerm}
    (ht : term ∈ wrappedDeBruijnConstraintTermsAt clockTail modulusTail order alphabet roots
      accepts point) :
    term.coefficient.length = modulusTail.length ∧ term.factors.length ≤ 3 ∧
      ∀ j ∈ term.factors, j < 18 := by
  obtain ⟨hwidth, weighted, hweighted, hfac⟩ := (collectTerms_spec _ _).2 term ht
  obtain ⟨i, hi, source, hsource, hwfac⟩ := exists_slice_of_mem_addressedTermsAt hweighted
  rw [hfac, hwfac]
  obtain ⟨hlen, hslots⟩ := factors_of_mem_constraintSlices hi hsource
  exact ⟨hwidth, hlen.trans (max_le (by omega) (by omega)), hslots⟩

private theorem length_nodup_answerFactors_le (keys : List (List ℕ)) (hd : keys.Nodup)
    (hkey : ∀ key ∈ keys, key.length ≤ 3 ∧ ∀ j ∈ key, j < 18) : keys.length ≤ 6175 := by
  let slots := List.range 18
  let allowed := [[]] ++ slots.map (fun i => [i]) ++
    slots.flatMap (fun i => slots.map (fun j => [i, j])) ++
    slots.flatMap (fun i => slots.flatMap (fun j => slots.map (fun k => [i, j, k])))
  have hm (key : List ℕ) (hk : key ∈ keys) : key ∈ allowed := by
    obtain ⟨hlen, hall⟩ := hkey key hk
    rcases key with _ | ⟨i, _ | ⟨j, _ | ⟨k, _ | ⟨l, rest⟩⟩⟩⟩
    · simp [allowed]
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map_of_mem (List.mem_range.mpr (hall i List.mem_cons_self)))))
    · refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨i, List.mem_range.mpr (hall i List.mem_cons_self), ?_⟩))
      exact List.mem_map_of_mem (List.mem_range.mpr (hall j (by simp)))
    · refine List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨i, List.mem_range.mpr (hall i List.mem_cons_self), ?_⟩)
      exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (hall j (by simp)),
        List.mem_map_of_mem (List.mem_range.mpr (hall k (by simp)))⟩
    · simp only [List.length_cons] at hlen
      omega
  have hlen : allowed.length = 6175 := by
    simp [allowed, slots, List.length_flatMap, List.map_const']
  exact (hd.length_le_of_subset hm).trans_eq hlen

/-- When there are at most two alphabet symbols, the collected term count is bounded by
the number of lists of at most three answer indices from eighteen slots. -/
theorem length_wrappedDeBruijnConstraintTermsAt_le (clockTail modulusTail : List Bool)
    (order : ℕ) (alphabet roots : List (List Bool))
    (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool) (point : List Bool)
    (ha : alphabet.length ≤ 2) :
    (wrappedDeBruijnConstraintTermsAt clockTail modulusTail order alphabet roots
      accepts point).length ≤ 6175 := by
  rw [← List.length_map (f := PolynomialTerm.factors)]
  refine length_nodup_answerFactors_le _ (collectTerms_spec _ _).1 ?_
  intro key hk
  obtain ⟨term, ht, rfl⟩ := List.mem_map.mp hk
  exact (factors_of_mem_wrappedDeBruijnConstraintTermsAt ha ht).2

/-- The encoded constraint specializes to linear size in field width for a binary alphabet. -/
theorem encodedLength_wrappedDeBruijnConstraintTermsAt_le (clockTail modulusTail : List Bool)
    (order : ℕ) (alphabet roots : List (List Bool))
    (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool) (point : List Bool)
    (ha : alphabet.length ≤ 2) :
    (encList PolynomialTerm.enc (wrappedDeBruijnConstraintTermsAt clockTail modulusTail order
      alphabet roots accepts point)).length ≤ 6175 * (4 * modulusTail.length + 69) := by
  refine (length_encList_le_mul PolynomialTerm.enc
    (length_wrappedDeBruijnConstraintTermsAt_le clockTail modulusTail order alphabet roots
      accepts point ha) (b := 2 * modulusTail.length + 34) ?_).trans_eq (by ring)
  intro term ht
  obtain ⟨hwidth, hlen, hslots⟩ := factors_of_mem_wrappedDeBruijnConstraintTermsAt ha ht
  have hfac := length_encList_le_mul encNat hlen (fun j hj =>
    length_encNat_le_of_lt_two_pow (p := 5) ((hslots j hj).trans_le (by decide)))
  rw [PolynomialTerm.enc_apply, PolynomialTerm.encFields, length_encProd, encBits_apply, hwidth]
  change 2 * modulusTail.length + 1 + (encList encNat term.factors).length ≤ _
  omega

/-- At a supplied root, the interpolated polynomial equals the slice selected by its final bit.
Both the roots and the alphabet use the ordered basis of the supplied modulus. -/
theorem eval_wrappedDeBruijnConstraintTerms (clockTail modulusTail : List Bool)
    [Fact (Irreducible (polyOfBits (modulusTail ++ [true])))]
    (order : ℕ) (alphabet roots : List (List Bool))
    (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool)
    (packed : List Bool) (translated : Bool) (hmem : packed ++ [translated] ∈ roots)
    (x : ℕ → AdjoinRoot (polyOfBits (modulusTail ++ [true])))
    (hdistinct : Function.Injective fun i : Fin roots.length =>
      fieldOfBits (modulusBasis modulusTail) (roots.getD i []))
    (hx : x 18 = fieldOfBits (modulusBasis modulusTail) (packed ++ [translated])) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis modulusTail)
      (wrappedDeBruijnConstraintTerms clockTail modulusTail order alphabet roots accepts)) =
      MvPolynomial.eval x (polynomialOfTerms (modulusBasis modulusTail)
        (if translated then alphabetMembershipTerms modulusTail alphabet 1
          else
            wrappedDeBruijnVertexTerms clockTail modulusTail order alphabet packed accepts)) := by
  obtain ⟨i, hi, hroot⟩ := List.getElem_of_mem hmem
  have hword : roots.getD i [] = packed ++ [translated] :=
    (List.getD_eq_getElem _ _ hi).trans hroot
  rw [wrappedDeBruijnConstraintTerms, eval_addressedTerms modulusTail roots 18 _
    ⟨i, hi⟩ x hdistinct (hword ▸ hx)]
  simp only [constraintSlices, List.getD_map_of_lt _ _ [] [] hi, hword,
    List.getLastD_append, List.getLastD_cons, List.getLastD_nil, List.dropLast_concat]

/-- The address degree is at most the number of roots minus one. Each answer degree is at most
the alphabet size, and variables beyond the address have degree zero. -/
theorem degreeOf_wrappedDeBruijnConstraintTerms_le (clockTail modulusTail : List Bool)
    [Fact (Irreducible (polyOfBits (modulusTail ++ [true])))]
    (order : ℕ) (alphabet roots : List (List Bool))
    (accepts : ℕ → List Bool → (Fin 3 → ℕ) → Bool) (j : ℕ) :
    (polynomialOfTerms (modulusBasis modulusTail)
      (wrappedDeBruijnConstraintTerms clockTail modulusTail order alphabet roots accepts)).degreeOf
      j
      ≤ if j = 18 then roots.length - 1 else if j < 18 then alphabet.length else 0 := by
  have hbound (i : Fin roots.length) :
      (polynomialOfTerms (modulusBasis modulusTail)
        ((constraintSlices clockTail modulusTail order alphabet roots accepts).getD i [])).degreeOf
        j ≤ if j < 18 then alphabet.length else 0 := by
    simp only [constraintSlices, List.getD_map_of_lt _ _ [] [] i.isLt]
    by_cases htag : (roots.getD i []).getLastD false = true
    · rw [ite_eq_left htag]
      exact (degreeOf_alphabetMembershipTerms_le modulusTail alphabet 1 j).trans
        (by split_ifs <;> omega)
    · rw [ite_eq_right htag]
      exact (degreeOf_wrappedDeBruijnVertexTerms_le clockTail modulusTail order alphabet _ _
        j).trans (by split_ifs <;> omega)
  refine (degreeOf_addressedTerms_le modulusTail roots 18 _ j _ hbound).trans_eq ?_
  split_ifs <;> omega

private theorem computableInPolyTime_constraintSlices {I : Type}
    {enc : I ↪ List Bool} {clockTail modulusTail : I → List Bool} {order : I → ℕ}
    {alphabet roots : I → List (List Bool)}
    {accepts : I → ℕ → List Bool → (Fin 3 → ℕ) → Bool}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hmodulus : ComputableInPolyTime modulusTail enc encBits)
    (horder : ComputableInPolyTime order enc encUnary)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hroots : ComputableInPolyTime roots enc (encList encBits))
    (haccepts : ComputableInPolyTime
      (fun (((a, layer), payload), colors) => accepts a layer payload colors)
      (encProd (encProd (encProd enc encUnary) encBits) (encPi encUnary)) encBool) :
    ComputableInPolyTime (fun a => constraintSlices (clockTail a) (modulusTail a)
      (order a) (alphabet a) (roots a) (accepts a)) enc (encList (encList PolynomialTerm.enc)) := by
  unfold constraintSlices
  let params := encProd enc (encList PolynomialTerm.enc)
  let input := encProd params encBits
  have ha := (fst enc (encList PolynomialTerm.enc)).comp (fst params encBits)
  have hw := snd params encBits
  have htag := (bitsGetLastD false).comp hw
  have hp : ComputableInPolyTime
      (fun (((p, layer), payload), colors) => accepts p.1.1 layer payload colors)
      (encProd (encProd (encProd input encUnary) encBits) (encPi encUnary)) encBool := by
    refine (haccepts.comp (by
      dsimp only [input, params]
      polytime : ComputableInPolyTime
        (fun (((((a, _), _), layer), payload), colors) => (((a, layer), payload), colors))
        (encProd (encProd (encProd input encUnary) encBits) (encPi encUnary))
        (encProd (encProd (encProd enc encUnary) encBits) (encPi encUnary)))).of_enc_eq ?_
    rintro ⟨⟨⟨⟨⟨a, _⟩, _⟩, _⟩, _⟩, _⟩
    rfl
  refine mapWith (encP := params)
    (par := fun a => (a, alphabetMembershipTerms (modulusTail a) (alphabet a) 1))
    (ComputableInPolyTime.ite htag
      ((snd enc (encList PolynomialTerm.enc)).comp (fst params encBits))
      (computableInPolyTime_wrappedDeBruijnVertexTerms
        (accepts := fun p => accepts p.1.1) (hclock.comp ha) (hmodulus.comp ha)
        (ComputableInDegree.bitsDropLast.computableInPolyTime.comp hw)
        (horder.comp ha) (halphabet.comp ha) hp)) ?_ hroots
  exact id'.prod (computableInPolyTime_alphabetMembershipTerms hmodulus halphabet (const 1))

/-- Assembly takes polynomial time in the supplied root list, alphabet, modulus words and unary
clock order, given a uniform polynomial-time callback on the unary layer and color indices and
the raw payload. The alphabet membership terms are constructed once for the entire root list. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnConstraintTerms {I : Type}
    {enc : I ↪ List Bool} {clockTail modulusTail : I → List Bool} {order : I → ℕ}
    {alphabet roots : I → List (List Bool)}
    {accepts : I → ℕ → List Bool → (Fin 3 → ℕ) → Bool}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hmodulus : ComputableInPolyTime modulusTail enc encBits)
    (horder : ComputableInPolyTime order enc encUnary)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hroots : ComputableInPolyTime roots enc (encList encBits))
    (haccepts : ComputableInPolyTime
      (fun (((a, layer), payload), colors) => accepts a layer payload colors)
      (encProd (encProd (encProd enc encUnary) encBits) (encPi encUnary)) encBool) :
    ComputableInPolyTime (fun a => wrappedDeBruijnConstraintTerms (clockTail a) (modulusTail a)
      (order a) (alphabet a) (roots a) (accepts a)) enc (encList PolynomialTerm.enc) :=
  computableInPolyTime_addressedTerms hmodulus hroots (const 18)
    (computableInPolyTime_constraintSlices hclock hmodulus horder halphabet hroots haccepts)

/-- Specializing at an input point and collecting common terms takes polynomial time in the
explicit roots, alphabet, modulus words, point and unary clock order. -/
@[fun_prop]
theorem computableInPolyTime_wrappedDeBruijnConstraintTermsAt {I : Type}
    {enc : I ↪ List Bool} {clockTail modulusTail point : I → List Bool} {order : I → ℕ}
    {alphabet roots : I → List (List Bool)}
    {accepts : I → ℕ → List Bool → (Fin 3 → ℕ) → Bool}
    (hclock : ComputableInPolyTime clockTail enc encBits)
    (hmodulus : ComputableInPolyTime modulusTail enc encBits)
    (horder : ComputableInPolyTime order enc encUnary)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hroots : ComputableInPolyTime roots enc (encList encBits))
    (hpoint : ComputableInPolyTime point enc encBits)
    (haccepts : ComputableInPolyTime
      (fun (((a, layer), payload), colors) => accepts a layer payload colors)
      (encProd (encProd (encProd enc encUnary) encBits) (encPi encUnary)) encBool) :
    ComputableInPolyTime (fun a => wrappedDeBruijnConstraintTermsAt (clockTail a) (modulusTail a)
      (order a) (alphabet a) (roots a) (accepts a) (point a)) enc (encList PolynomialTerm.enc) :=
  computableInPolyTime_collectTerms ((length_bits).comp hmodulus)
    (computableInPolyTime_addressedTermsAt hmodulus hroots hpoint
      (computableInPolyTime_constraintSlices hclock hmodulus horder halphabet hroots haccepts))

end Cslib.PCP
