/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pi
public import CslibFrontier.Computability.PolyTime.BinaryFieldPolynomial
public import Mathlib.Algebra.MvPolynomial.Degrees
import CslibFrontier.Computability.PolyTime.BinaryFieldAddressTerms
import CslibFrontier.Tactic.PolyTime

/-!
# Ternary indicators in binary field coordinates

Three univariate Lagrange indicators give a polynomial for one specified tuple of alphabet
symbols. The compiler sums these indicators over the rejecting tuples and places the factors
in the requested answer slots. For distinct slots each occupied variable has the individual
degree bound of the three formal variables in [BenSassonSudan2008], §5.2, pp. 582–583,
equation (5.5). For repeated slots the bound counts each factor placed in that slot. The
source-specific constraint extraction and verifier assembly remain open under #8457.

## Main definitions

* `Cslib.PCP.ternaryPredicateTerms`: compile a local predicate from its rejecting tuples.

## Main results

* `Cslib.PCP.eval_polynomialOfTerms_ternaryPredicateTerms`: evaluation on the alphabet grid
  returns one exactly on the rejecting tuples and zero elsewhere.
* `Cslib.PCP.degreeOf_ternaryPredicateTerms_le`: bounds each answer degree in the compiled
  predicate by the slot multiplicity times the univariate degree bound.
* `Cslib.PCP.degreeOf_ternaryPredicateTerms_le_of_injective`: for distinct answer slots,
  each individual degree is at most the alphabet size minus one.
* `Cslib.PCP.computableInPolyTime_ternaryPredicateTerms`: the predicate compiler takes
  polynomial time in the framed inputs.
-/

public section

namespace Cslib.PCP

open BinaryField Turing.MultiTapeTM ComputableInPolyTime

/-- Compile an indicator of one ternary tuple. The three slots are binary indices, and each
symbol is a unary index into the explicit alphabet. -/
private def ternaryIndicatorTerms (table : List (List (List Bool))) (tail : List Bool)
    (alphabet : List (List Bool))
    (slots symbols : Fin 3 → ℕ) : List PolynomialTerm :=
  let factor := fun i => indicatorTerms tail alphabet (slots i) (symbols i)
  mulTerms table (mulTerms table (factor 0) (factor 1)) (factor 2)

/-- At a tuple of decoded alphabet symbols, evaluation is the indicator of the compiled tuple. -/
private theorem eval_polynomialOfTerms_ternaryIndicatorTerms (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (alphabet : List (List Bool))
    (slots symbols : Fin 3 → ℕ) (sample : Fin 3 → Fin alphabet.length)
    (x : ℕ → AdjoinRoot (polyOfBits (tail ++ [true])))
    (hdistinct : Function.Injective fun i : Fin alphabet.length =>
      fieldOfBits (modulusBasis tail) (alphabet.getD i []))
    (hx : ∀ i, x (slots i) = fieldOfBits (modulusBasis tail) (alphabet.getD (sample i) [])) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail)
      (ternaryIndicatorTerms (powerMulTable (tail ++ [true])) tail alphabet slots symbols)) =
      if ∀ i, (sample i).val = symbols i then 1 else 0 := by
  have heval (i : Fin 3) := eval_indicatorTerms tail alphabet (slots i) (symbols i) (sample i)
    x hdistinct (hx i)
  simp only [ternaryIndicatorTerms, polynomialOfTerms_mulTerms (isMulTable_modulusBasis tail),
    map_mul, heval]
  have hprod := Fintype.prod_boole (M₀ := AdjoinRoot (polyOfBits (tail ++ [true])))
    (p := fun i : Fin 3 => (sample i).val = symbols i)
  rw [Fin.prod_univ_three] at hprod
  exact hprod.trans (by split_ifs <;> rfl)

/-- Compiling the ternary indicator takes polynomial time in the framed inputs. -/
private theorem computableInPolyTime_ternaryIndicatorTerms {I : Type} {enc : I ↪ List Bool}
    {table : I → List (List (List Bool))}
    {tail : I → List Bool} {alphabet : I → List (List Bool)} {slots symbols : I → Fin 3 → ℕ}
    (htable : ComputableInPolyTime table enc encTable)
    (htail : ComputableInPolyTime tail enc encBits)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hslots : ComputableInPolyTime slots enc (encPi encNat))
    (hsymbols : ComputableInPolyTime symbols enc (encPi encUnary)) :
    ComputableInPolyTime
      (fun x => ternaryIndicatorTerms (table x) (tail x) (alphabet x) (slots x) (symbols x))
      enc (encList PolynomialTerm.enc) := by
  have hfactor (i : Fin 3) := computableInPolyTime_indicatorTerms htail halphabet
    ((pi_apply encNat i).comp hslots) ((pi_apply encUnary i).comp hsymbols)
  exact computableInPolyTime_mulTerms htable
    (computableInPolyTime_mulTerms htable (hfactor 0) (hfactor 1)) (hfactor 2)

/-- Compile the sum of the indicators for the listed rejecting tuples. The tuple coordinates
are indices into the alphabet. Each rejecting tuple should be listed once. Rows with an index
outside the alphabet have no effect at tuples drawn from the alphabet. -/
def ternaryPredicateTerms (tail : List Bool) (alphabet : List (List Bool))
    (slots : Fin 3 → ℕ) (rejecting : List (Fin 3 → ℕ)) : List PolynomialTerm :=
  let table := powerMulTable (tail ++ [true])
  rejecting.flatMap (ternaryIndicatorTerms table tail alphabet slots)

/-- Each emitted term uses only the three supplied slots, with at most one less than the
alphabet size many factors from each slot's indicator. -/
theorem factors_of_mem_ternaryPredicateTerms {tail : List Bool} {alphabet : List (List Bool)}
    {slots : Fin 3 → ℕ} {rejecting : List (Fin 3 → ℕ)} {term : PolynomialTerm}
    (hterm : term ∈ ternaryPredicateTerms tail alphabet slots rejecting) :
    term.factors.length ≤ 3 * (alphabet.length - 1) ∧
      ∀ j ∈ term.factors, j ∈ Set.range slots := by
  simp only [ternaryPredicateTerms, ternaryIndicatorTerms, mulTerms, List.mem_flatMap,
    List.mem_map] at hterm
  obtain ⟨symbols, _, _, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩ := hterm
  obtain ⟨da, hda, hfa⟩ := factors_of_mem_indicatorTerms ha
  obtain ⟨db, hdb, hfb⟩ := factors_of_mem_indicatorTerms hb
  obtain ⟨dc, hdc, hfc⟩ := factors_of_mem_indicatorTerms hc
  change (a.factors ++ b.factors ++ c.factors).length ≤ _ ∧
    ∀ j ∈ a.factors ++ b.factors ++ c.factors, j ∈ Set.range slots
  rw [hfa, hfb, hfc]
  refine ⟨?_, ?_⟩
  · simp only [List.length_append, List.length_replicate]
    omega
  · intro j hj
    simp only [List.mem_append, List.mem_replicate] at hj
    rcases hj with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]

/-- For distinct rejecting tuples, the polynomial is one on the listed tuples and zero on
every other tuple of decoded alphabet symbols. -/
theorem eval_polynomialOfTerms_ternaryPredicateTerms (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (alphabet : List (List Bool))
    (slots : Fin 3 → ℕ) (rejecting : List (Fin 3 → ℕ)) (hnodup : rejecting.Nodup)
    (sample : Fin 3 → Fin alphabet.length) (x : ℕ → AdjoinRoot (polyOfBits (tail ++ [true])))
    (hdistinct : Function.Injective fun i : Fin alphabet.length =>
      fieldOfBits (modulusBasis tail) (alphabet.getD i []))
    (hx : ∀ i, x (slots i) = fieldOfBits (modulusBasis tail) (alphabet.getD (sample i) [])) :
    MvPolynomial.eval x (polynomialOfTerms (modulusBasis tail)
      (ternaryPredicateTerms tail alphabet slots rejecting)) =
      if (fun i => (sample i).val) ∈ rejecting then 1 else 0 := by
  classical
  rw [ternaryPredicateTerms, polynomialOfTerms_flatMap, ← List.sum_toFinset _ hnodup, map_sum]
  simp only [eval_polynomialOfTerms_ternaryIndicatorTerms tail alphabet slots _ sample x
    hdistinct hx, ← funext_iff, Finset.sum_ite_eq, List.mem_toFinset]

/-- Each occurrence of slot `j` contributes at most the alphabet size minus one to its degree. -/
theorem degreeOf_ternaryPredicateTerms_le (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (alphabet : List (List Bool))
    (slots : Fin 3 → ℕ) (rejecting : List (Fin 3 → ℕ)) (j : ℕ) :
    (polynomialOfTerms (modulusBasis tail)
      (ternaryPredicateTerms tail alphabet slots rejecting)).degreeOf j ≤
      (Finset.univ.filter (fun i => j = slots i)).card * (alphabet.length - 1) := by
  have hfactor := fun slot index => degreeOf_indicatorTerms_le tail alphabet slot index j
  have hbudget :
      (∑ i : Fin 3, if j = slots i then alphabet.length - 1 else 0) =
        (Finset.univ.filter (fun i => j = slots i)).card * (alphabet.length - 1) := by
    rw [← Finset.sum_filter, Finset.sum_const, Nat.nsmul_eq_mul]
  have hrow (symbols : Fin 3 → ℕ) :
      (polynomialOfTerms (modulusBasis tail) (ternaryIndicatorTerms
        (powerMulTable (tail ++ [true])) tail alphabet slots symbols)).degreeOf j ≤
        (Finset.univ.filter (fun i => j = slots i)).card * (alphabet.length - 1) := by
    simp only [ternaryIndicatorTerms, polynomialOfTerms_mulTerms (isMulTable_modulusBasis tail)]
    let factor (i : Fin 3) :=
      polynomialOfTerms (modulusBasis tail) (indicatorTerms tail alphabet (slots i) (symbols i))
    change (factor 0 * factor 1 * factor 2).degreeOf j ≤ _
    rw [← Fin.prod_univ_three factor, ← hbudget]
    exact (MvPolynomial.degreeOf_prod_le j _ factor).trans
      (Finset.sum_le_sum fun i _ => hfactor (slots i) (symbols i))
  rw [ternaryPredicateTerms, polynomialOfTerms_flatMap, ← Fin.sum_univ_fun_getElem]
  exact (MvPolynomial.degreeOf_sum_le j _ _).trans
    (Finset.sup_le fun i _ => hrow rejecting[i])

/-- Placing the three variables in distinct slots preserves the individual degree bound of the
local predicate polynomial. -/
theorem degreeOf_ternaryPredicateTerms_le_of_injective (tail : List Bool)
    [Fact (Irreducible (polyOfBits (tail ++ [true])))] (alphabet : List (List Bool))
    (slots : Fin 3 → ℕ) (hslots : Function.Injective slots)
    (rejecting : List (Fin 3 → ℕ)) (j : ℕ) :
    (polynomialOfTerms (modulusBasis tail)
      (ternaryPredicateTerms tail alphabet slots rejecting)).degreeOf j ≤ alphabet.length - 1 := by
  have hcard : (Finset.univ.filter fun i => j = slots i).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun i hi k hk => hslots ?_
    exact (Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hk).2
  exact (degreeOf_ternaryPredicateTerms_le tail alphabet slots rejecting j).trans
    ((Nat.mul_le_mul_right _ hcard).trans_eq (one_mul _))

/-- Compiling the predicate takes polynomial time in the explicit alphabet and the framed
list of rejecting tuples, with unary symbol indices and binary slots. -/
@[fun_prop]
theorem computableInPolyTime_ternaryPredicateTerms {I : Type} {enc : I ↪ List Bool}
    {tail : I → List Bool} {alphabet : I → List (List Bool)} {slots : I → Fin 3 → ℕ}
    {rejecting : I → List (Fin 3 → ℕ)}
    (htail : ComputableInPolyTime tail enc encBits)
    (halphabet : ComputableInPolyTime alphabet enc (encList encBits))
    (hslots : ComputableInPolyTime slots enc (encPi encNat))
    (hrejecting : ComputableInPolyTime rejecting enc (encList (encPi encUnary))) :
    ComputableInPolyTime
      (fun x => ternaryPredicateTerms (tail x) (alphabet x) (slots x) (rejecting x))
      enc (encList PolynomialTerm.enc) := by
  have := @computableInPolyTime_ternaryIndicatorTerms
  polytime [ternaryPredicateTerms]

end Cslib.PCP
