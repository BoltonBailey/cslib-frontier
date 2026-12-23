/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT
public import Mathlib.Algebra.Field.ZMod

/-!
# Strict-`module` tests for `Noncommutative.RazShpilkaPIT`

Exercises `basisReduce`, layered `NoncommABP` PIT/equivalence and Nisan-optimal minimization,
non-commutative formula PIT/equivalence (including non-commutativity `x₀ x₁ ≠ x₁ x₀`), `ZMod 2`
`P`-membership theorems, and layered ABP, general ABP, and non-commutative formula rational `ℚ`
`P`-membership theorems (including `0`-variable, degree-`0` / `inner = 0`, fractional cancellation,
and malformed-record boundary cases through the deciders) through the public API only.
-/

public section

namespace CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT

open FreeAlgebra Cslib.Circuits Cslib.Circuits.Arithmetic

/-- Concrete layered ABP over `ZMod 2` computing `x₀ * x₁` with widths `[1, 1, 1]`. -/
def abpX0X1 : NoncommABP (ZMod 2) (Fin 2) 2 where
  width | _ => 1
  width_zero := rfl
  width_deg := rfl
  weight
    | 0, 0 => Matrix.of fun _ _ => 1
    | 1, 1 => Matrix.of fun _ _ => 1
    | _, _ => 0

/-- Redundant layered ABP over `ZMod 2` computing `x₀ * x₁` with widths `[1, 2, 1]`. -/
def abpX0X1Redundant : NoncommABP (ZMod 2) (Fin 2) 2 where
  width
    | 0 => 1
    | 1 => 2
    | _ => 1
  width_zero := rfl
  width_deg := rfl
  weight
    | 0, 0 => Matrix.of fun _ j => if j = 0 then 1 else 0
    | 1, 1 => Matrix.of fun i _ => if i = 0 then 1 else 0
    | _, _ => 0

/-- Zero layered ABP over `ZMod 2` of degree `2`. -/
def abpZero : NoncommABP (ZMod 2) (Fin 2) 2 where
  width | _ => 1
  width_zero := rfl
  width_deg := rfl
  weight _ _ := 0

private theorem sum_fin_one {M : Type*} [AddCommMonoid M] {w : ℕ} (hw : w = 1) (f : Fin w → M) :
    ∑ i : Fin w, f i = f ⟨0, by omega⟩ := by
  refine Finset.sum_eq_single (⟨0, by omega⟩ : Fin w) ?_ (fun h => absurd (Finset.mem_univ _) h)
  intro j _ hj
  exact absurd (Fin.ext (by have := j.isLt; omega)) hj

private theorem sum_fin_two {M : Type*} [AddCommMonoid M] {w : ℕ} (hw : w = 2) (f : Fin w → M) :
    ∑ i : Fin w, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let e : Fin w ≃ Fin 2 := finCongr hw
  rw [Fintype.sum_equiv e f (fun i => f (e.symm i)) (fun i => by simp), Fin.sum_univ_two]
  rfl

private theorem abpX0X1_poly : abpX0X1.polynomial = ι (ZMod 2) 0 * ι (ZMod 2) 1 := by
  have hw2 : abpX0X1.width 2 = 1 := rfl
  have hw1 : abpX0X1.width 1 = 1 := rfl
  have hw0 : abpX0X1.width 0 = 1 := rfl
  rw [NoncommABP.polynomial, sum_fin_one hw2, NoncommABP.pre_succ, sum_fin_one hw1,
    NoncommABP.pre_succ, sum_fin_one hw0, NoncommABP.pre_zero, one_mul]
  simp [NoncommABP.edge, abpX0X1, Fin.sum_univ_two]

private theorem abpX0X1Redundant_poly :
    abpX0X1Redundant.polynomial = ι (ZMod 2) 0 * ι (ZMod 2) 1 := by
  have hw2 : abpX0X1Redundant.width 2 = 1 := rfl
  have hw1 : abpX0X1Redundant.width 1 = 2 := rfl
  have hw0 : abpX0X1Redundant.width 0 = 1 := rfl
  rw [NoncommABP.polynomial, sum_fin_one hw2, NoncommABP.pre_succ, sum_fin_two hw1,
    NoncommABP.pre_succ, NoncommABP.pre_succ, sum_fin_one hw0, sum_fin_one hw0,
    NoncommABP.pre_zero, one_mul, one_mul]
  simp [NoncommABP.edge, abpX0X1Redundant, Fin.sum_univ_two]

private theorem abpZero_poly : abpZero.polynomial = 0 := by
  have hw2 : abpZero.width 2 = 1 := rfl
  have hw1 : abpZero.width 1 = 1 := rfl
  rw [NoncommABP.polynomial, sum_fin_one hw2, NoncommABP.pre_succ, sum_fin_one hw1]
  simp [NoncommABP.edge, abpZero]

private theorem x0x1_ne_zero : ι (ZMod 2) (0 : Fin 2) * ι (ZMod 2) 1 ≠ 0 := by
  intro h
  have hc := congrArg (coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)) h
  rw [coeff_mul_mul_of_isHomogeneous _ _ _ (by simpa using isHomogeneous_ι (0 : Fin 2)),
    coeff_ι, coeff_ι, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one, map_zero] at hc
  exact one_ne_zero hc

/-- `basisReduce` extracts linearly independent pivots and exact coordinates over `ZMod 2`. -/
theorem test_basisReduce :
    basisReduce (K := ZMod 2) 2 [[1, 0], [0, 1], [1, 1]] = ([0, 1], [[1], [0, 1], [1, 1]]) := by
  have h1 : (1 : ZMod 2) ≠ 0 := by decide
  have hstep1 : basisReduceStep (K := ZMod 2) 2 ⟨[], []⟩ ([1, 0], 0) =
      ⟨[⟨0, 0, [1, 0], [1]⟩], [[1]]⟩ := by
    simp [basisReduceStep, basisReduceStepWith, fieldBasisOps, reduceOneRowWith,
      List.range_succ, h1]
  have hstep2 : basisReduceStep (K := ZMod 2) 2 ⟨[⟨0, 0, [1, 0], [1]⟩], [[1]]⟩ ([0, 1], 1) =
      ⟨[⟨0, 0, [1, 0], [1]⟩, ⟨1, 1, [0, 1], [0, 1]⟩], [[1], [0, 1]]⟩ := by
    simp [basisReduceStep, basisReduceStepWith, fieldBasisOps, reduceOneRowWith,
      reduceOneRowStepWith, vecSubScaleWith, vecAddScaleWith, List.range_succ, List.find?, h1]
  have hstep3 : basisReduceStep (K := ZMod 2) 2
      ⟨[⟨0, 0, [1, 0], [1]⟩, ⟨1, 1, [0, 1], [0, 1]⟩], [[1], [0, 1]]⟩ ([1, 1], 2) =
      ⟨[⟨0, 0, [1, 0], [1]⟩, ⟨1, 1, [0, 1], [0, 1]⟩], [[1], [0, 1], [1, 1]]⟩ := by
    simp [basisReduceStep, basisReduceStepWith, fieldBasisOps, reduceOneRowWith,
      reduceOneRowStepWith, vecSubScaleWith, vecAddScaleWith, List.range_succ, List.find?]
  have hfold : ([([1, 0], 0), ([0, 1], 1), ([1, 1], 2)] : List (List (ZMod 2) × ℕ)).foldl
      (basisReduceStep 2) ⟨[], []⟩ =
      ⟨[⟨0, 0, [1, 0], [1]⟩, ⟨1, 1, [0, 1], [0, 1]⟩], [[1], [0, 1], [1, 1]]⟩ := by
    rw [List.foldl_cons, hstep1, List.foldl_cons, hstep2, List.foldl_cons, hstep3, List.foldl_nil]
  have hzip : ([[(1 : ZMod 2), 0], [0, 1], [1, 1]]).zipIdx =
      [([1, 0], 0), ([0, 1], 1), ([1, 1], 2)] := rfl
  rw [basisReduce, basisReduceWith, hzip]
  exact congrArg (fun st : BasisState (ZMod 2) => (st.basis.map BasisVec.rowIdx, st.rowCoords))
    hfold

/-- Concrete Raz–Shpilka PIT and equivalence checks on layered `NoncommABP`s over `ZMod 2`. -/
theorem test_layered_pit_and_equiv :
    razShpilkaIsZero abpX0X1 = false ∧
      razShpilkaIsZero abpZero = true ∧
      razShpilkaEquiv abpX0X1 abpX0X1Redundant = true := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Bool.eq_false_iff, ne_eq, razShpilkaIsZero_eq_true_iff, abpX0X1_poly]
    exact x0x1_ne_zero
  · rw [razShpilkaIsZero_eq_true_iff]
    exact abpZero_poly
  · rw [razShpilkaEquiv_eq_true_iff, abpX0X1_poly, abpX0X1Redundant_poly]

/-- Constructive minimization strictly compresses `abpX0X1Redundant` from size `4` to size `3`. -/
theorem test_minimize_compresses :
    (minimizeNoncommABP abpX0X1Redundant).polynomial = abpX0X1Redundant.polynomial ∧
      (minimizeNoncommABP abpX0X1Redundant).size ≤ 3 := by
  refine ⟨minimizeNoncommABP_polynomial abpX0X1Redundant, ?_⟩
  have hleast := (minimizeNoncommABP_isLeast_size abpX0X1Redundant).2
  have hmem : abpX0X1.size ∈
      {s : ℕ | ∃ B : NoncommABP (ZMod 2) (Fin 2) 2,
        B.polynomial = abpX0X1Redundant.polynomial ∧ B.size = s} :=
    ⟨abpX0X1, abpX0X1_poly.trans abpX0X1Redundant_poly.symm, rfl⟩
  have hsz : abpX0X1.size = 3 := by simp [NoncommABP.size, abpX0X1]
  exact (hleast hmem).trans (by omega)

/-- Non-commutative formula PIT/equivalence separates `x₀ * x₁` from `x₁ * x₀` and equates
`(x₀ + x₁) * x₀` with `x₀ * x₀ + x₁ * x₀` over `ZMod 2`. -/
theorem test_formula_equiv :
    let x0 : Formula (arithSignature (ZMod 2)) 2 := .input 0
    let x1 : Formula (arithSignature (ZMod 2)) 2 := .input 1
    let f01 : Formula (arithSignature (ZMod 2)) 2 := .gate .mul ![x0, x1]
    let f10 : Formula (arithSignature (ZMod 2)) 2 := .gate .mul ![x1, x0]
    let fDistL : Formula (arithSignature (ZMod 2)) 2 := .gate .mul ![.gate .add ![x0, x1], x0]
    let fDistR : Formula (arithSignature (ZMod 2)) 2 :=
      .gate .add ![.gate .mul ![x0, x0], .gate .mul ![x1, x0]]
    razShpilkaFormulaEquiv f01 f10 = false ∧
      razShpilkaFormulaEquiv fDistL fDistR = true := by
  intro x0 x1 f01 f10 fDistL fDistR
  constructor
  · rw [Bool.eq_false_iff, ne_eq, razShpilkaFormulaEquiv_eq_true_iff]
    intro heq
    have hcoeff := congrArg (coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)) heq
    have hL : coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) f01.noncommPolynomial = 1 := by
      simp only [f01, x0, x1, Formula.noncommPolynomial_mul, Formula.noncommPolynomial_input,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [coeff_mul_mul_of_isHomogeneous _ _ _ (by simpa using isHomogeneous_ι (0 : Fin 2)),
        coeff_ι, coeff_ι, Finsupp.single_eq_same, Finsupp.single_eq_same, mul_one]
    have hR : coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1) f10.noncommPolynomial = 0 := by
      simp only [f10, x0, x1, Formula.noncommPolynomial_mul, Formula.noncommPolynomial_input,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [coeff_mul_mul_of_isHomogeneous _ _ _ (by simpa using isHomogeneous_ι (1 : Fin 2)),
        coeff_ι, Finsupp.single_eq_of_ne (fun h => by
          have := FreeMonoid.of_injective h
          exact absurd this (by decide)), zero_mul]
    rw [hL, hR] at hcoeff
    exact one_ne_zero hcoeff
  · rw [razShpilkaFormulaEquiv_eq_true_iff]
    simp only [fDistL, fDistR, x0, x1, Formula.noncommPolynomial_mul, Formula.noncommPolynomial_add,
      Formula.noncommPolynomial_input, Matrix.cons_val_zero, Matrix.cons_val_one, add_mul]

/-- Serialized layered-ABP PIT over `ZMod 2` accepts `abpZero`, rejects `abpX0X1`, and all six
serialized PIT/equivalence languages lie in `Cslib.Complexity.P`. -/
theorem test_mem_P_zmod2 :
    NoncommABPData.ofNoncommABP abpZero ∈ NoncommABPPIT 2 ∧
      NoncommABPData.ofNoncommABP abpX0X1 ∉ NoncommABPPIT 2 ∧
      NoncommABPPIT 2 ∈ Cslib.Complexity.P (encNoncommABPData 2) ∧
      NoncommABPEquiv 2 ∈ Cslib.Complexity.P (encNoncommABPPairData 2) ∧
      GeneralNoncommABPPIT 2 ∈ Cslib.Complexity.P (encGeneralNoncommABPData 2) ∧
      GeneralNoncommABPEquiv 2 ∈ Cslib.Complexity.P (encGeneralNoncommABPPairData 2) ∧
      NoncommFormulaPIT 2 ∈ Cslib.Complexity.P (encNoncommFormula 2) ∧
      NoncommFormulaEquiv 2 ∈ Cslib.Complexity.P (encNoncommFormulaPair 2) := by
  refine ⟨⟨NoncommABPData.ofNoncommABP_wellFormed abpZero, ?_⟩, fun h => ?_,
    noncommABPPIT_mem_P 2, noncommABPEquiv_mem_P 2, generalNoncommABPPIT_mem_P 2,
    generalNoncommABPEquiv_mem_P 2, noncommFormulaPIT_mem_P 2, noncommFormulaEquiv_mem_P 2⟩
  · exact (NoncommABPData.polynomial_toNoncommABP_ofNoncommABP abpZero).trans abpZero_poly
  · exact x0x1_ne_zero (by
      rw [← abpX0X1_poly, ← NoncommABPData.polynomial_toNoncommABP_ofNoncommABP]
      exact h.2)

private def ratZeroABP : NoncommABPData ℚ where
  numVars := 2
  degree := 2
  widths := [1, 2, 1]
  weights :=
    [ [ [[(1 : ℚ) / 2, -1 / 2]], [[0, 0]] ],
      [ [[0], [0]], [[1], [1]] ] ]

private def ratX0X1ABP : NoncommABPData ℚ where
  numVars := 2
  degree := 2
  widths := [1, 1, 1]
  weights := [ [ [[(1 : ℚ) / 2]], [[0]] ], [ [[0]], [[1]] ] ]

private def ratX1X0ABP : NoncommABPData ℚ where
  numVars := 2
  degree := 2
  widths := [1, 1, 1]
  weights := [ [ [[0]], [[(1 : ℚ) / 2]] ], [ [[1]], [[0]] ] ]

private def ratDeg0ABP : NoncommABPData ℚ where
  numVars := 2
  degree := 0
  widths := [1]
  weights := []

private def ratMalformedABP : NoncommABPData ℚ where
  numVars := 2
  degree := 1
  widths := [2, 1]
  weights := []

private theorem ratZeroABP_wellFormed : ratZeroABP.WellFormed :=
  ⟨rfl, rfl, rfl, rfl, fun k hk => by
    have hk2 : k < 2 := hk
    rcases k with _ | _ | k
    · decide
    · decide
    · omega⟩

private theorem ratX0X1ABP_wellFormed : ratX0X1ABP.WellFormed :=
  ⟨rfl, rfl, rfl, rfl, fun k hk => by
    have hk2 : k < 2 := hk
    rcases k with _ | _ | k
    · decide
    · decide
    · omega⟩

private theorem ratX1X0ABP_wellFormed : ratX1X0ABP.WellFormed :=
  ⟨rfl, rfl, rfl, rfl, fun k hk => by
    have hk2 : k < 2 := hk
    rcases k with _ | _ | k
    · decide
    · decide
    · omega⟩

private theorem ratX0X1_poly :
    NoncommABP.polynomial (K := ℚ) (X := Fin 2) (d := 2) ratX0X1ABP.toNoncommABP =
      ((1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1)) := by
  let A : NoncommABP ℚ (Fin 2) 2 := ratX0X1ABP.toNoncommABP
  change A.polynomial = _
  have hw2 : A.width 2 = 1 := rfl
  have hw1 : A.width 1 = 1 := rfl
  have hw0 : A.width 0 = 1 := rfl
  rw [NoncommABP.polynomial, sum_fin_one hw2, NoncommABP.pre_succ, sum_fin_one hw1,
    NoncommABP.pre_succ, sum_fin_one hw0, NoncommABP.pre_zero, one_mul]
  dsimp only [A, NoncommABP.edge, NoncommABPData.toNoncommABP, NoncommABPData.toNoncommABPWith,
    id_eq, Matrix.of_apply]
  simp [ratX0X1ABP, Fin.sum_univ_two]

private theorem ratX1X0_poly :
    NoncommABP.polynomial (K := ℚ) (X := Fin 2) (d := 2) ratX1X0ABP.toNoncommABP =
      ((1 / 2 : ℚ) • (ι ℚ (1 : Fin 2) * ι ℚ 0)) := by
  let A : NoncommABP ℚ (Fin 2) 2 := ratX1X0ABP.toNoncommABP
  change A.polynomial = _
  have hw2 : A.width 2 = 1 := rfl
  have hw1 : A.width 1 = 1 := rfl
  have hw0 : A.width 0 = 1 := rfl
  rw [NoncommABP.polynomial, sum_fin_one hw2, NoncommABP.pre_succ, sum_fin_one hw1,
    NoncommABP.pre_succ, sum_fin_one hw0, NoncommABP.pre_zero, one_mul]
  dsimp only [A, NoncommABP.edge, NoncommABPData.toNoncommABP, NoncommABPData.toNoncommABPWith,
    id_eq, Matrix.of_apply]
  simp [ratX1X0ABP, Fin.sum_univ_two]

private theorem ratZeroABP_poly : ratZeroABP.toNoncommABP.polynomial = 0 := by
  let A : NoncommABP ℚ (Fin 2) 2 := ratZeroABP.toNoncommABP
  change A.polynomial = 0
  have hw2 : A.width 2 = 1 := rfl
  have hw1 : A.width 1 = 2 := rfl
  have hw0 : A.width 0 = 1 := rfl
  rw [NoncommABP.polynomial, sum_fin_one hw2, NoncommABP.pre_succ, sum_fin_two hw1,
    NoncommABP.pre_succ, NoncommABP.pre_succ, sum_fin_one hw0, sum_fin_one hw0,
    NoncommABP.pre_zero, one_mul, one_mul]
  suffices hcancel : (1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1) +
      (-1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1) = 0 by
    dsimp only [A, NoncommABP.edge, NoncommABPData.toNoncommABP, NoncommABPData.toNoncommABPWith,
      id_eq, Matrix.of_apply]
    simpa [ratZeroABP, Fin.sum_univ_two] using hcancel
  rw [← add_smul]
  norm_num

private theorem half_x0x1_ne_zero :
    ((1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1)) ≠ 0 := by
  intro h0
  have hc := congrArg (coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)) h0
  rw [map_smul, coeff_mul_mul_of_isHomogeneous _ _ _
    (by simpa using isHomogeneous_ι (0 : Fin 2)), coeff_ι, coeff_ι, Finsupp.single_eq_same,
    Finsupp.single_eq_same, mul_one, smul_eq_mul, mul_one, map_zero] at hc
  norm_num at hc

private theorem half_x0x1_ne_half_x1x0 :
    ((1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1)) ≠ ((1 / 2 : ℚ) • (ι ℚ (1 : Fin 2) * ι ℚ 0)) := by
  intro heq
  have hc := congrArg (coeff (FreeMonoid.of (0 : Fin 2) * FreeMonoid.of 1)) heq
  rw [map_smul, map_smul,
    coeff_mul_mul_of_isHomogeneous _ _ _ (by simpa using isHomogeneous_ι (0 : Fin 2)),
    coeff_mul_mul_of_isHomogeneous _ _ _ (by simpa using isHomogeneous_ι (1 : Fin 2)),
    coeff_ι, coeff_ι, coeff_ι, Finsupp.single_eq_same, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (fun h => absurd (FreeMonoid.of_injective h) (by decide)),
    mul_one, zero_mul, smul_eq_mul, mul_one, smul_zero] at hc
  norm_num at hc

private theorem layered_pair_not_mem_of_eq {P : NoncommABPPairData ℚ}
    {L R : NoncommABPData ℚ} (hL : P.lhs = L) (hR : P.rhs = R)
    (hne : ¬ HEq L.toNoncommABP.polynomial R.toNoncommABP.polynomial) :
    P ∉ NoncommABPEquivRat := by
  intro h
  have h1 : HEq L.toNoncommABP.polynomial P.lhs.toNoncommABP.polynomial := by
    cases hL
    rfl
  have h3 : HEq P.rhs.toNoncommABP.polynomial R.toNoncommABP.polynomial := by
    cases hR
    rfl
  exact hne (h1.trans ((heq_of_eq h.2.2).trans h3))

-- Serialized layered rational ABP PIT/equivalence witnesses (degree 2 cancellation and
-- non-commutativity) and `P` membership.
example :
    (∃ A, A ∈ NoncommABPPITRat) ∧
      (∃ A, A.WellFormed ∧ A ∉ NoncommABPPITRat) ∧
      (∃ P, P ∈ NoncommABPEquivRat) ∧
      (∃ P, P.lhs.WellFormed ∧ P.rhs.WellFormed ∧ P ∉ NoncommABPEquivRat) ∧
      NoncommABPPITRat ∈ Cslib.Complexity.P encNoncommABPRatData ∧
      NoncommABPEquivRat ∈ Cslib.Complexity.P encNoncommABPRatPairData := by
  let zeroPair : NoncommABPPairData ℚ :=
    ⟨2, 2, [1, 2, 1], ratZeroABP.weights, [1, 1, 1],
      [ [ [[(0 : ℚ)]], [[0]] ], [ [[0]], [[0]] ] ]⟩
  let negLayeredPair : NoncommABPPairData ℚ :=
    ⟨2, 2, [1, 1, 1], ratX0X1ABP.weights, [1, 1, 1], ratX1X0ABP.weights⟩
  have hpairZ : zeroPair ∈ NoncommABPEquivRat := by
    refine ⟨ratZeroABP_wellFormed, ⟨rfl, rfl, rfl, rfl, fun k hk => by
        have hk2 : k < 2 := hk
        rcases k with _ | _ | k
        · decide
        · decide
        · omega⟩, ?_⟩
    change ratZeroABP.toNoncommABP.polynomial = zeroPair.rhs.toNoncommABP.polynomial
    let B : NoncommABP ℚ (Fin 2) 2 := zeroPair.rhs.toNoncommABP
    have hB : B.polynomial = 0 := by
      have hw2 : B.width 2 = 1 := rfl
      have hw1 : B.width 1 = 1 := rfl
      rw [NoncommABP.polynomial, sum_fin_one hw2, NoncommABP.pre_succ, sum_fin_one hw1]
      dsimp only [B, NoncommABP.edge, NoncommABPPairData.rhs, NoncommABPData.toNoncommABP,
        NoncommABPData.toNoncommABPWith, id_eq, Matrix.of_apply]
      simp [zeroPair]
    exact ratZeroABP_poly.trans hB.symm
  have hnegLayered : negLayeredPair ∉ NoncommABPEquivRat :=
    layered_pair_not_mem_of_eq (L := ratX0X1ABP) (R := ratX1X0ABP) rfl rfl fun h =>
      half_x0x1_ne_half_x1x0 (by
        have h2 : NoncommABP.polynomial (K := ℚ) (X := Fin 2) (d := 2) ratX0X1ABP.toNoncommABP =
            NoncommABP.polynomial (K := ℚ) (X := Fin 2) (d := 2) ratX1X0ABP.toNoncommABP :=
          eq_of_heq h
        rw [ratX0X1_poly, ratX1X0_poly] at h2
        exact h2)
  refine ⟨⟨ratZeroABP, ratZeroABP_wellFormed, ratZeroABP_poly⟩,
    ⟨ratX0X1ABP, ratX0X1ABP_wellFormed, fun h => half_x0x1_ne_zero ?_⟩,
    ⟨zeroPair, hpairZ⟩,
    ⟨negLayeredPair, ratX0X1ABP_wellFormed, ratX1X0ABP_wellFormed, hnegLayered⟩,
    noncommABPPITRat_mem_P, noncommABPEquivRat_mem_P⟩
  have h2 : NoncommABP.polynomial (K := ℚ) (X := Fin 2) (d := 2)
      ratX0X1ABP.toNoncommABP = 0 := h.2
  rw [ratX0X1_poly] at h2
  exact h2

-- Degree-0 acceptance/rejection and malformed-record rejection through the rational deciders.
example :
    razShpilkaRatDataEquiv ⟨2, 0, [1], [], [1], []⟩ = true ∧
      razShpilkaRatDataIsZero ratDeg0ABP = false ∧
      razShpilkaRatDataIsZero ratMalformedABP = false ∧
      razShpilkaRatDataEquiv ⟨2, 1, [2, 1], [], [1, 1], [[[[0]], [[0]]]]⟩ = false := by
  let deg0Pair : NoncommABPPairData ℚ := ⟨2, 0, [1], [], [1], []⟩
  let malformedPair : NoncommABPPairData ℚ := ⟨2, 1, [2, 1], [], [1, 1], [[[[0]], [[0]]]]⟩
  have hdeg0_equiv : razShpilkaRatDataEquiv deg0Pair = true := by
    rw [razShpilkaRatDataEquiv_eq_true_iff]
    exact ⟨⟨rfl, rfl, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩,
      ⟨rfl, rfl, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩, rfl⟩
  have hdeg0_pit : razShpilkaRatDataIsZero ratDeg0ABP = false := by
    rw [Bool.eq_false_iff, ne_eq, razShpilkaRatDataIsZero_eq_true_iff]
    intro h
    have h1 : ratDeg0ABP.toNoncommABP.polynomial = 1 := by
      rw [NoncommABP.polynomial_eq_pre_deg]
      exact ratDeg0ABP.toNoncommABP.pre_zero _
    have hc := congrArg (coeff (1 : FreeMonoid (Fin ratDeg0ABP.numVars))) (h1.symm.trans h.2)
    rw [FreeAlgebra.coeff_one, Finsupp.single_eq_same, map_zero] at hc
    exact one_ne_zero hc
  have hmal_pit : razShpilkaRatDataIsZero ratMalformedABP = false := by
    rw [Bool.eq_false_iff, ne_eq, razShpilkaRatDataIsZero_eq_true_iff]
    intro h
    exact absurd h.1.width_zero (by decide)
  have hmal_equiv : razShpilkaRatDataEquiv malformedPair = false := by
    rw [Bool.eq_false_iff, ne_eq, razShpilkaRatDataEquiv_eq_true_iff]
    intro h
    exact absurd h.1.width_zero (by decide)
  exact ⟨hdeg0_equiv, hdeg0_pit, hmal_pit, hmal_equiv⟩

private def ratGeneralZeroABP : GeneralNoncommABPData ℚ where
  numVars := 2
  inner := 2
  constRows := [[0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]]
  varMats :=
    [ [[0, 1 / 2, -1 / 2, 0], [0, 0, 0, 0], [0, 0, 0, 0], [0, 0, 0, 0]],
      [[0, 0, 0, 0], [0, 0, 0, 1], [0, 0, 0, 1], [0, 0, 0, 0]] ]

private def ratGeneralX0X1ABP : GeneralNoncommABPData ℚ where
  numVars := 2
  inner := 1
  constRows := [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
  varMats :=
    [ [[0, 1 / 2, 0], [0, 0, 0], [0, 0, 0]],
      [[0, 0, 0], [0, 0, 1], [0, 0, 0]] ]

private def ratGeneralX1X0ABP : GeneralNoncommABPData ℚ where
  numVars := 2
  inner := 1
  constRows := [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
  varMats :=
    [ [[0, 0, 0], [0, 0, 1], [0, 0, 0]],
      [[0, 1 / 2, 0], [0, 0, 0], [0, 0, 0]] ]

private def ratGeneralConstX0ABP : GeneralNoncommABPData ℚ where
  numVars := 2
  inner := 1
  constRows := [[0, 1 / 2, 0], [0, 0, 0], [0, 0, 0]]
  varMats :=
    [ [[0, 0, 0], [0, 0, 1], [0, 0, 0]],
      [[0, 0, 0], [0, 0, 0], [0, 0, 0]] ]

private def ratGeneralDirectX0ABP : GeneralNoncommABPData ℚ where
  numVars := 2
  inner := 0
  constRows := [[0, 0], [0, 0]]
  varMats :=
    [ [[0, 1 / 2], [0, 0]],
      [[0, 0], [0, 0]] ]

private theorem generalRat_wellFormed_of_decide (G : GeneralNoncommABPData ℚ)
    (h : G.checkWellFormed = true := by decide) : G.WellFormed :=
  G.checkWellFormed_eq_true_iff.mp h

private theorem ratGeneralZeroABP_poly : ratGeneralZeroABP.toGeneralNoncommABP.polynomial = 0 := by
  let G : GeneralNoncommABP ℚ (Fin 2) := ratGeneralZeroABP.toGeneralNoncommABP
  let E : Matrix (Fin 4) (Fin 4) (FreeAlgebra ℚ (Fin 2)) := G.edgeMatrix
  have hE : ∀ i j : Fin 4, E i j = G.edge ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ := fun _ _ => rfl
  change (∑ r ∈ Finset.range 4, E ^ r) 0 (Fin.last 3) = 0
  rw [Matrix.sum_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  suffices hcancel : (1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1) +
      (-1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1) = 0 by
    simpa [pow_succ, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_four, hE,
      GeneralNoncommABP.edge, G, ratGeneralZeroABP,
      GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABPData.toGeneralNoncommABPWith,
      Fin.sum_univ_two] using hcancel
  rw [← add_smul]
  norm_num

private theorem ratGeneralX0X1_poly :
    GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2) ratGeneralX0X1ABP.toGeneralNoncommABP =
      ((1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1)) := by
  let G : GeneralNoncommABP ℚ (Fin 2) := ratGeneralX0X1ABP.toGeneralNoncommABP
  let E : Matrix (Fin 3) (Fin 3) (FreeAlgebra ℚ (Fin 2)) := G.edgeMatrix
  have hE : ∀ i j : Fin 3, E i j = G.edge ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ := fun _ _ => rfl
  change (∑ r ∈ Finset.range 3, E ^ r) 0 (Fin.last 2) = _
  rw [Matrix.sum_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_succ, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three, hE,
    GeneralNoncommABP.edge, G, ratGeneralX0X1ABP,
    GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABPData.toGeneralNoncommABPWith,
    Fin.sum_univ_two]

private theorem ratGeneralX1X0_poly :
    GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2) ratGeneralX1X0ABP.toGeneralNoncommABP =
      ((1 / 2 : ℚ) • (ι ℚ (1 : Fin 2) * ι ℚ 0)) := by
  let G : GeneralNoncommABP ℚ (Fin 2) := ratGeneralX1X0ABP.toGeneralNoncommABP
  let E : Matrix (Fin 3) (Fin 3) (FreeAlgebra ℚ (Fin 2)) := G.edgeMatrix
  have hE : ∀ i j : Fin 3, E i j = G.edge ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ := fun _ _ => rfl
  change (∑ r ∈ Finset.range 3, E ^ r) 0 (Fin.last 2) = _
  rw [Matrix.sum_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_succ, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three, hE,
    GeneralNoncommABP.edge, G, ratGeneralX1X0ABP,
    GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABPData.toGeneralNoncommABPWith,
    Fin.sum_univ_two]

private theorem ratGeneralConstX0_poly :
    GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2) ratGeneralConstX0ABP.toGeneralNoncommABP =
      ((1 / 2 : ℚ) • ι ℚ (0 : Fin 2)) := by
  let G : GeneralNoncommABP ℚ (Fin 2) := ratGeneralConstX0ABP.toGeneralNoncommABP
  let E : Matrix (Fin 3) (Fin 3) (FreeAlgebra ℚ (Fin 2)) := G.edgeMatrix
  have hE : ∀ i j : Fin 3, E i j = G.edge ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ := fun _ _ => rfl
  change (∑ r ∈ Finset.range 3, E ^ r) 0 (Fin.last 2) = _
  rw [Matrix.sum_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_succ, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_three, hE,
    GeneralNoncommABP.edge, G, ratGeneralConstX0ABP,
    GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABPData.toGeneralNoncommABPWith,
    Algebra.smul_def, Fin.sum_univ_two]

private theorem ratGeneralDirectX0_poly :
    GeneralNoncommABP.polynomial (R := ℚ) (X := Fin 2) ratGeneralDirectX0ABP.toGeneralNoncommABP =
      ((1 / 2 : ℚ) • ι ℚ (0 : Fin 2)) := by
  let G : GeneralNoncommABP ℚ (Fin 2) := ratGeneralDirectX0ABP.toGeneralNoncommABP
  let E : Matrix (Fin 2) (Fin 2) (FreeAlgebra ℚ (Fin 2)) := G.edgeMatrix
  have hE : ∀ i j : Fin 2, E i j = G.edge ⟨i.val, i.isLt⟩ ⟨j.val, j.isLt⟩ := fun _ _ => rfl
  change (∑ r ∈ Finset.range 2, E ^ r) 0 (Fin.last 1) = _
  rw [Matrix.sum_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_succ, Matrix.one_apply, Matrix.mul_apply, Fin.sum_univ_two, hE,
    GeneralNoncommABP.edge, G, ratGeneralDirectX0ABP,
    GeneralNoncommABPData.toGeneralNoncommABP, GeneralNoncommABPData.toGeneralNoncommABPWith]

-- Serialized general rational ABP PIT/equivalence witnesses (cancellation, constant-edge closure
-- equivalence, non-commutativity, malformed-matrix rejection) and `P` membership.
example :
    (∃ G, G ∈ GeneralNoncommABPPITRat) ∧
      (∃ G, G.WellFormed ∧ G ∉ GeneralNoncommABPPITRat) ∧
      (∃ P, P ∈ GeneralNoncommABPEquivRat) ∧
      (∃ P, P.lhs.WellFormed ∧ P.rhs.WellFormed ∧ P ∉ GeneralNoncommABPEquivRat) ∧
      razShpilkaGeneralRatDataIsZero ⟨1, 0, [[1, 0], [0, 0]], [[[0, 0], [0, 0]]]⟩ = false ∧
      GeneralNoncommABPPITRat ∈ Cslib.Complexity.P encGeneralNoncommABPRatData ∧
      GeneralNoncommABPEquivRat ∈ Cslib.Complexity.P encGeneralNoncommABPRatPairData := by
  let posPair : GeneralNoncommABPPairData ℚ :=
    ⟨2, 1, ratGeneralConstX0ABP.constRows, ratGeneralConstX0ABP.varMats,
      0, ratGeneralDirectX0ABP.constRows, ratGeneralDirectX0ABP.varMats⟩
  let negPair : GeneralNoncommABPPairData ℚ :=
    ⟨2, 1, ratGeneralX0X1ABP.constRows, ratGeneralX0X1ABP.varMats,
      1, ratGeneralX1X0ABP.constRows, ratGeneralX1X0ABP.varMats⟩
  have hmal : razShpilkaGeneralRatDataIsZero ⟨1, 0, [[1, 0], [0, 0]], [[[0, 0], [0, 0]]]⟩ =
      false := by
    rw [Bool.eq_false_iff, ne_eq, razShpilkaGeneralRatDataIsZero_eq_true_iff]
    intro h
    exact absurd (h.1.constRows_upperTri.strictUpperTri 0 0 (by decide) le_rfl) (by decide)
  exact ⟨⟨ratGeneralZeroABP, generalRat_wellFormed_of_decide _, ratGeneralZeroABP_poly⟩,
    ⟨ratGeneralX0X1ABP, generalRat_wellFormed_of_decide _,
      fun h => half_x0x1_ne_zero (ratGeneralX0X1_poly.symm.trans h.2)⟩,
    ⟨posPair, generalRat_wellFormed_of_decide ratGeneralConstX0ABP,
      generalRat_wellFormed_of_decide ratGeneralDirectX0ABP,
      ratGeneralConstX0_poly.trans ratGeneralDirectX0_poly.symm⟩,
    ⟨negPair, generalRat_wellFormed_of_decide ratGeneralX0X1ABP,
      generalRat_wellFormed_of_decide ratGeneralX1X0ABP,
      fun h => half_x0x1_ne_half_x1x0
        ((ratGeneralX0X1_poly.symm.trans h.2.2).trans ratGeneralX1X0_poly)⟩,
    hmal, generalNoncommABPPITRat_mem_P, generalNoncommABPEquivRat_mem_P⟩

private def ratConst {n : ℕ} (c : ℚ) : Formula (arithSignature ℚ) n :=
  .gate (.const c) Fin.elim0

private def ratFormulaZero : Formula (arithSignature ℚ) 2 :=
  let x0 : Formula (arithSignature ℚ) 2 := .input 0
  let x1 : Formula (arithSignature ℚ) 2 := .input 1
  let prod01 : Formula (arithSignature ℚ) 2 := .gate .mul ![x0, x1]
  .gate .add ![
    .gate .mul ![.gate .add ![ratConst (1 / 3), ratConst (1 / 6)], prod01],
    .gate .mul ![ratConst (-1 / 2), prod01]]

private def ratFormulaCommutator : Formula (arithSignature ℚ) 2 :=
  let x0 : Formula (arithSignature ℚ) 2 := .input 0
  let x1 : Formula (arithSignature ℚ) 2 := .input 1
  .gate .add ![
    .gate .mul ![ratConst (1 / 2), .gate .mul ![x0, x1]],
    .gate .mul ![ratConst (-1 / 2), .gate .mul ![x1, x0]]]

private def ratFormulaDistL : Formula (arithSignature ℚ) 2 :=
  let x0 : Formula (arithSignature ℚ) 2 := .input 0
  let x1 : Formula (arithSignature ℚ) 2 := .input 1
  .gate .mul ![ratConst (1 / 2), .gate .mul ![.gate .add ![x0, x1], x0]]

private def ratFormulaDistR : Formula (arithSignature ℚ) 2 :=
  let x0 : Formula (arithSignature ℚ) 2 := .input 0
  let x1 : Formula (arithSignature ℚ) 2 := .input 1
  .gate .add ![
    .gate .mul ![ratConst (1 / 2), .gate .mul ![x0, x0]],
    .gate .mul ![ratConst (1 / 2), .gate .mul ![x1, x0]]]

private def ratFormulaX0X1 : Formula (arithSignature ℚ) 2 :=
  .gate .mul ![ratConst (1 / 2), .gate .mul ![.input 0, .input 1]]

private def ratFormulaX1X0 : Formula (arithSignature ℚ) 2 :=
  .gate .mul ![ratConst (1 / 2), .gate .mul ![.input 1, .input 0]]

private theorem ratFormulaZero_poly : ratFormulaZero.noncommPolynomial = 0 := by
  simp only [ratFormulaZero, ratConst, Formula.noncommPolynomial_add,
    Formula.noncommPolynomial_mul, Formula.noncommPolynomial_const,
    Formula.noncommPolynomial_input, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← map_add, ← add_mul]
  norm_num

private theorem ratFormulaCommutator_ne_zero : ratFormulaCommutator.noncommPolynomial ≠ 0 := by
  intro h0
  have h1 : ratFormulaCommutator.noncommPolynomial =
      ((1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1)) -
        ((1 / 2 : ℚ) • (ι ℚ (1 : Fin 2) * ι ℚ 0)) := by
    simp only [ratFormulaCommutator, ratConst, Formula.noncommPolynomial_add,
      Formula.noncommPolynomial_mul, Formula.noncommPolynomial_const,
      Formula.noncommPolynomial_input, Matrix.cons_val_zero, Matrix.cons_val_one,
      ← Algebra.smul_def, sub_eq_add_neg]
    rw [show (-1 / 2 : ℚ) = -(1 / 2) by norm_num, neg_smul]
  exact half_x0x1_ne_half_x1x0 (sub_eq_zero.mp (h1.symm.trans h0))

private theorem ratFormulaDist_eq :
    ratFormulaDistL.noncommPolynomial = ratFormulaDistR.noncommPolynomial := by
  simp only [ratFormulaDistL, ratFormulaDistR, ratConst, Formula.noncommPolynomial_add,
    Formula.noncommPolynomial_mul, Formula.noncommPolynomial_const,
    Formula.noncommPolynomial_input, Matrix.cons_val_zero, Matrix.cons_val_one,
    add_mul, mul_add]

-- Serialized rational non-commutative formula PIT/equivalence witnesses (fractional cancellation,
-- non-commutative commutator separation, 0-variable constant boundary, RPN decider checks) and
-- `P` membership.
example :
    (⟨2, ratFormulaZero⟩ ∈ NoncommFormulaPITRat) ∧
      (⟨2, ratFormulaCommutator⟩ ∉ NoncommFormulaPITRat) ∧
      ((⟨2, ratFormulaDistL, ratFormulaDistR⟩ : NoncommFormulaRatPair) ∈ NoncommFormulaEquivRat) ∧
      ((⟨2, ratFormulaX0X1, ratFormulaX1X0⟩ : NoncommFormulaRatPair) ∉ NoncommFormulaEquivRat) ∧
      (⟨0, ratConst (0 : ℚ)⟩ ∈ NoncommFormulaPITRat) ∧
      (⟨0, ratConst (1 / 2 : ℚ)⟩ ∉ NoncommFormulaPITRat) ∧
      ((⟨0, .gate .add ![ratConst (1 / 3), ratConst (1 / 6)], ratConst (1 / 2)⟩ :
        NoncommFormulaRatPair) ∈ NoncommFormulaEquivRat) ∧
      razShpilkaFormulaRatDataIsZero (2, ratFormulaZero.toRPN) = true ∧
      razShpilkaFormulaRatDataIsZero (2, ratFormulaCommutator.toRPN) = false ∧
      razShpilkaFormulaRatDataIsZero (0, (ratConst (n := 0) (1 / 2 : ℚ)).toRPN) = false ∧
      razShpilkaFormulaRatDataEquiv (2, (ratFormulaDistL.toRPN, ratFormulaDistR.toRPN)) = true ∧
      razShpilkaFormulaRatDataEquiv (2, (ratFormulaX0X1.toRPN, ratFormulaX1X0.toRPN)) = false ∧
      NoncommFormulaPITRat ∈ Cslib.Complexity.P encNoncommFormulaRat ∧
      NoncommFormulaEquivRat ∈ Cslib.Complexity.P encNoncommFormulaRatPair := by
  have hpitZ : (⟨2, ratFormulaZero⟩ : Σ n, Formula (arithSignature ℚ) n) ∈ NoncommFormulaPITRat :=
    ratFormulaZero_poly
  have hpitNZ : (⟨2, ratFormulaCommutator⟩ : Σ n, Formula (arithSignature ℚ) n) ∉
      NoncommFormulaPITRat :=
    ratFormulaCommutator_ne_zero
  have heqPos : (⟨2, ratFormulaDistL, ratFormulaDistR⟩ : NoncommFormulaRatPair) ∈
      NoncommFormulaEquivRat :=
    ratFormulaDist_eq
  have heqNeg : (⟨2, ratFormulaX0X1, ratFormulaX1X0⟩ : NoncommFormulaRatPair) ∉
      NoncommFormulaEquivRat := by
    intro h
    have hx : ((1 / 2 : ℚ) • (ι ℚ (0 : Fin 2) * ι ℚ 1)) =
        ((1 / 2 : ℚ) • (ι ℚ (1 : Fin 2) * ι ℚ 0)) := by
      simpa only [NoncommFormulaEquivRat, Set.mem_ofPred_eq, ratFormulaX0X1, ratFormulaX1X0,
        ratConst, Formula.noncommPolynomial_mul, Formula.noncommPolynomial_const,
        Formula.noncommPolynomial_input, Matrix.cons_val_zero, Matrix.cons_val_one,
        ← Algebra.smul_def] using h
    exact half_x0x1_ne_half_x1x0 hx
  have h0Z : (⟨0, ratConst (0 : ℚ)⟩ : Σ n, Formula (arithSignature ℚ) n) ∈
      NoncommFormulaPITRat := by
    simp [NoncommFormulaPITRat, ratConst]
  have h0NZ : (⟨0, ratConst (1 / 2 : ℚ)⟩ : Σ n, Formula (arithSignature ℚ) n) ∉
      NoncommFormulaPITRat := by
    intro h
    have hc := congrArg (coeff (1 : FreeMonoid (Fin 0))) h
    simp only [ratConst, Formula.noncommPolynomial_const, FreeAlgebra.coeff_algebraMap,
      Finsupp.single_eq_same, map_zero] at hc
    norm_num at hc
  have h0Eq : (⟨0, .gate .add ![ratConst (1 / 3), ratConst (1 / 6)], ratConst (1 / 2)⟩ :
      NoncommFormulaRatPair) ∈ NoncommFormulaEquivRat := by
    simp only [NoncommFormulaEquivRat, Set.mem_ofPred_eq, ratConst,
      Formula.noncommPolynomial_add, Formula.noncommPolynomial_const, Matrix.cons_val_zero,
      Matrix.cons_val_one, ← map_add]
    norm_num
  refine ⟨hpitZ, hpitNZ, heqPos, heqNeg, h0Z, h0NZ, h0Eq,
    (razShpilkaFormulaRatDataIsZero_eq_true_iff 2 ratFormulaZero).mpr hpitZ,
    Bool.eq_false_iff.mpr (mt (razShpilkaFormulaRatDataIsZero_eq_true_iff 2 _).mp hpitNZ),
    Bool.eq_false_iff.mpr (mt (razShpilkaFormulaRatDataIsZero_eq_true_iff 0 _).mp h0NZ),
    (razShpilkaFormulaRatDataEquiv_eq_true_iff ⟨2, ratFormulaDistL, ratFormulaDistR⟩).mpr heqPos,
    Bool.eq_false_iff.mpr (mt (razShpilkaFormulaRatDataEquiv_eq_true_iff ⟨2, _, _⟩).mp heqNeg),
    noncommFormulaPITRat_mem_P, noncommFormulaEquivRat_mem_P⟩

-- The rational formula-pair record encodes with the dependent-pair layout `(numVars, (lhs, rhs))`.
example :
    encNoncommFormulaRatPair ⟨2, ratFormulaDistL, ratFormulaDistR⟩ =
      encNoncommFormulaPairWith ℚ Turing.MultiTapeTM.encRat
        ⟨2, ratFormulaDistL, ratFormulaDistR⟩ :=
  encNoncommFormulaRatPair_apply _

end CslibFrontierTests.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT
