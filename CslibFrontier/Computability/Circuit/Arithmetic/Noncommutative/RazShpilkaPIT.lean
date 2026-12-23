/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.Formula
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.FormulaRatPolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.GeneralABP
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.GeneralPolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.GeneralRatPolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.Layered
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.LayeredPolyTime
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.Minimization
public import CslibFrontier.Computability.Circuit.Arithmetic.Noncommutative.RazShpilkaPIT.RatPolyTime
public import CslibFrontier.Computability.Complexity.Classes.P

/-!
# Deterministic polynomial identity testing and minimization for non-commutative ABPs

This module collects the headline theorems for **Raz and Shpilka's deterministic algorithm**
([RazShpilka2005]) for non-commutative polynomial identity testing (PIT) and equivalence testing,
multi-tape Turing-machine `P` membership for each **fixed** prime field `ZMod p` (`p` is a
parameter, not part of the input) as well as over the rational numbers `ℚ` for layered ABPs,
general ABPs, and non-commutative arithmetic formulas,
and re-exports constructive layered-ABP minimization achieving [Nisan1991NonCommutative]-optimal
widths and least size over arbitrary fields (`RazShpilkaPIT.Minimization`):

* **Encoding and complexity scope (`*_mem_P`, `ZMod p`)**: in all six finite-field serialized
  encodings (`encNoncommABPData`, `encNoncommABPPairData`, `encGeneralNoncommABPData`,
  `encGeneralNoncommABPPairData`, `encNoncommFormula`, `encNoncommFormulaPair`), structural `ℕ`
  fields (`numVars`, `degree`, `widths`, `inner`, `kind`, `varIdx`) are encoded in **unary** via
  `encUnary`, while `ZMod p` field elements are encoded in **binary** via `encZMod p`. No `P`
  theorem is stated for binary structural encodings.
* **Encoding and complexity scope (`*Rat_mem_P`, `ℚ`)**: in all six rational serialized encodings
  (`encNoncommABPRatData`, `encNoncommABPRatPairData`, `encGeneralNoncommABPRatData`,
  `encGeneralNoncommABPRatPairData`, `encNoncommFormulaRat`, `encNoncommFormulaRatPair`,
  instantiating the shared coefficient-parametric `NoncommABPData ℚ`, `NoncommABPPairData ℚ`,
  `GeneralNoncommABPData ℚ`, `GeneralNoncommABPPairData ℚ`, and RPN `NoncommFormulaToken ℚ`
  representations), structural `ℕ` fields (`numVars`, `degree`, `widths`, `lhsWidths`, `rhsWidths`,
  `inner`, `lhsInner`, `rhsInner`, `kind`, `varIdx`) are encoded in **unary** via `encUnary`, while
  rational scalars and matrix weights (`ℚ`) are encoded in **binary** via `encRat`.
  `NoncommABPEquivRat` decides equivalence for well-formed homogeneous layered rational ABP pairs
  sharing variable count and homogeneous degree, `GeneralNoncommABPEquivRat` decides equivalence
  for well-formed general (unlayered, non-homogeneous) rational ABP pairs sharing variable count,
  and `NoncommFormulaEquivRat` decides equivalence for rational non-commutative arithmetic formula
  pairs (`NoncommFormulaRatPair`: shared `numVars`, formulas `lhs` and `rhs`). These theorems
  certify `∈ Cslib.Complexity.P` without explicit polynomial arithmetic operation-count bounds from
  [RazShpilka2005] or binary structural encodings.
* **Minimization scope (`minimizeNoncommABP_*`)**: correctness and [Nisan1991NonCommutative]
  optimality are proved over arbitrary fields; no running-time or `P` complexity certificate is
  proved for minimization.

Submodule layout:

* `RazShpilkaPIT.Layered`: incremental spanning-basis row reduction (`basisReduce`), layer
  invariant (`LayerInv`, `razShpilka_inv`), and difference ABPs (`NoncommABP.sub`).
* `RazShpilkaPIT.GeneralABP`: unlayered `GeneralNoncommABP`, algebraic closure operations, and
  homogenization (`toNoncommABP`).
* `RazShpilkaPIT.Minimization`: constructive Nisan-optimal layered-ABP minimization
  (`minimizeNoncommABP`, `minimizeNoncommABP_isLeast_size`) over arbitrary fields (correctness and
  minimality only; no complexity bound).
* `RazShpilkaPIT.LayeredPolyTime`: serialized layered-ABP encodings, deciders, correctness, and
  polynomial-time bounds over `ZMod p`.
* `RazShpilkaPIT.GeneralPolyTime`: native nilpotent closure and polynomial-time general-ABP PIT
  and equivalence over `ZMod p`.
* `RazShpilkaPIT.Formula`: algebraic formula-to-ABP translation (`Formula.toGeneralNoncommABP`),
  RPN serialization (`Formula.toRPN`), and polynomial-time formula PIT and equivalence over
  `ZMod p`.
* `RazShpilkaPIT.RatModPolyTime`: denominator clearing, prime avoidance, and runtime-modulus
  `ℕ`-modular Raz–Shpilka layered engine specializing `basisReduceWith` and `ratToMod`.
* `RazShpilkaPIT.RatPolyTime`: deterministic polynomial-time layered non-commutative ABP PIT and
  equivalence over `ℚ` via prime-avoidance modular reduction.
* `RazShpilkaPIT.GeneralRatPolyTime`: deterministic polynomial-time general non-commutative ABP PIT
  and equivalence over `ℚ` via prime-avoidance modular reduction and Horner nilpotent closure.
* `RazShpilkaPIT.FormulaRatPolyTime`: deterministic polynomial-time non-commutative formula PIT and
  equivalence over `ℚ` via RPN-to-ABP translation with polynomial rational stack bit-length bounds.

## Main results

* `Cslib.Circuits.Arithmetic.razShpilkaIsZero_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaEquiv_eq_true_iff`
* `Cslib.Circuits.Arithmetic.razShpilkaGeneralIsZero_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaGeneralEquiv_eq_true_iff`
* `Cslib.Circuits.Arithmetic.razShpilkaFormulaIsZero_eq_true_iff`,
  `Cslib.Circuits.Arithmetic.razShpilkaFormulaEquiv_eq_true_iff`
* `Cslib.Circuits.Arithmetic.noncommABPPIT_mem_P`,
  `Cslib.Circuits.Arithmetic.noncommABPEquiv_mem_P`
* `Cslib.Circuits.Arithmetic.generalNoncommABPPIT_mem_P`,
  `Cslib.Circuits.Arithmetic.generalNoncommABPEquiv_mem_P`
* `Cslib.Circuits.Arithmetic.noncommFormulaPIT_mem_P`,
  `Cslib.Circuits.Arithmetic.noncommFormulaEquiv_mem_P`
* `Cslib.Circuits.Arithmetic.noncommABPPITRat_mem_P`,
  `Cslib.Circuits.Arithmetic.noncommABPEquivRat_mem_P`
* `Cslib.Circuits.Arithmetic.generalNoncommABPPITRat_mem_P`,
  `Cslib.Circuits.Arithmetic.generalNoncommABPEquivRat_mem_P`
* `Cslib.Circuits.Arithmetic.noncommFormulaPITRat_mem_P`,
  `Cslib.Circuits.Arithmetic.noncommFormulaEquivRat_mem_P`
* `Cslib.Circuits.Arithmetic.minimizeNoncommABP_polynomial`,
  `Cslib.Circuits.Arithmetic.minimizeNoncommABP_width_eq_rank`,
  `Cslib.Circuits.Arithmetic.minimizeNoncommABP_isLeast_size`: constructive Nisan-optimal
  minimization re-exported from `RazShpilkaPIT.Minimization`.

## References

* [N. Nisan, *Lower Bounds for Non-Commutative Computation*][Nisan1991NonCommutative]
* [R. Raz and A. Shpilka, *Deterministic polynomial identity testing in non-commutative
  models*][RazShpilka2005]
-/

public section

namespace Cslib.Circuits.Arithmetic

open Cslib.Circuits

/-! ### Arbitrary-field deterministic PIT and equivalence headlines -/

section ArbitraryFieldHeadlines

variable {K : Type*} [Field K] [DecidableEq K]

/-- **Raz–Shpilka PIT correctness** ([RazShpilka2005]): `razShpilkaIsZero A = true` if and only
if `A.polynomial = 0`, over every field `[Field K] [DecidableEq K]`. -/
theorem razShpilkaIsZero_eq_true_iff {n d : ℕ} (A : NoncommABP K (Fin n) d) :
    razShpilkaIsZero A = true ↔ A.polynomial = 0 :=
  (razShpilka_inv A d).pivots_isEmpty_iff_polynomial_eq_zero

/-- **Raz–Shpilka equivalence correctness**: `razShpilkaEquiv A B = true` if and only if
`A.polynomial = B.polynomial`, over every field `[Field K] [DecidableEq K]`. -/
theorem razShpilkaEquiv_eq_true_iff {n d : ℕ} (A B : NoncommABP K (Fin n) d) :
    razShpilkaEquiv A B = true ↔ A.polynomial = B.polynomial := by
  dsimp only [razShpilkaEquiv]
  by_cases hd : 1 ≤ d
  · simp only [hd, ↓reduceDIte]
    rw [razShpilkaIsZero_eq_true_iff (A.sub B hd), polynomial_sub A B hd, sub_eq_zero]
  · simp only [hd, ↓reduceDIte, true_iff]
    obtain rfl : d = 0 := by omega
    rw [A.polynomial_eq_pre_deg, B.polynomial_eq_pre_deg, A.pre_zero, B.pre_zero]

/-- **General non-commutative ABP PIT correctness**: `razShpilkaGeneralIsZero A = true` if and
only if `A.polynomial = 0`, over every field `[Field K] [DecidableEq K]`. -/
theorem razShpilkaGeneralIsZero_eq_true_iff {n : ℕ} (A : GeneralNoncommABP K (Fin n)) :
    razShpilkaGeneralIsZero A = true ↔ A.polynomial = 0 := by
  rw [A.polynomial_eq_zero_iff]
  simp [razShpilkaGeneralIsZero, razShpilkaIsZero_eq_true_iff]

/-- **General non-commutative ABP equivalence correctness**:
`razShpilkaGeneralEquiv A B = true ↔ A.polynomial = B.polynomial`. -/
theorem razShpilkaGeneralEquiv_eq_true_iff {n : ℕ} (A B : GeneralNoncommABP K (Fin n)) :
    razShpilkaGeneralEquiv A B = true ↔ A.polynomial = B.polynomial := by
  dsimp only [razShpilkaGeneralEquiv]
  rw [razShpilkaGeneralIsZero_eq_true_iff, GeneralNoncommABP.polynomial_add,
    GeneralNoncommABP.polynomial_smul, neg_one_smul, ← sub_eq_add_neg, sub_eq_zero]

/-- **Non-commutative formula PIT correctness**: `razShpilkaFormulaIsZero F = true` if and only
if `F.noncommPolynomial = 0`. -/
theorem razShpilkaFormulaIsZero_eq_true_iff {n : ℕ} (F : Formula (arithSignature K) n) :
    razShpilkaFormulaIsZero F = true ↔ F.noncommPolynomial = 0 := by
  rw [razShpilkaFormulaIsZero, razShpilkaGeneralIsZero_eq_true_iff,
    Formula.polynomial_toGeneralNoncommABP]

/-- **Non-commutative formula equivalence correctness**:
`razShpilkaFormulaEquiv F G = true ↔ F.noncommPolynomial = G.noncommPolynomial`. -/
theorem razShpilkaFormulaEquiv_eq_true_iff {n : ℕ} (F G : Formula (arithSignature K) n) :
    razShpilkaFormulaEquiv F G = true ↔ F.noncommPolynomial = G.noncommPolynomial := by
  rw [razShpilkaFormulaEquiv, razShpilkaGeneralEquiv_eq_true_iff,
    Formula.polynomial_toGeneralNoncommABP, Formula.polynomial_toGeneralNoncommABP]

end ArbitraryFieldHeadlines

/-! ### Multi-tape Turing machine `P` membership headlines over fixed `ZMod p` -/

section PolyTimeHeadlines

/-- **Complexity certification for layered non-commutative ABP PIT**: for each fixed prime field
`ZMod p` (`[Fact p.Prime]`), `NoncommABPPIT p ∈ Cslib.Complexity.P (encNoncommABPData p)`. -/
theorem noncommABPPIT_mem_P (p : ℕ) [Fact p.Prime] :
    NoncommABPPIT p ∈ Cslib.Complexity.P (encNoncommABPData p) := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨razShpilkaDataIsZero, razShpilkaDataIsZero_polyTime, fun D => ?_⟩
  exact (razShpilkaDataIsZero_eq_true_iff D).symm

/-- **Complexity certification for layered non-commutative ABP equivalence**: for each fixed prime
field `ZMod p` (`[Fact p.Prime]`),
`NoncommABPEquiv p ∈ Cslib.Complexity.P (encNoncommABPPairData p)`. -/
theorem noncommABPEquiv_mem_P (p : ℕ) [Fact p.Prime] :
    NoncommABPEquiv p ∈ Cslib.Complexity.P (encNoncommABPPairData p) := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨razShpilkaDataEquiv, razShpilkaDataEquiv_polyTime, fun P => ?_⟩
  exact (razShpilkaDataEquiv_eq_true_iff P).symm

/-- **Complexity certification for general (unlayered, non-homogeneous) non-commutative ABP PIT**:
for each fixed prime field `ZMod p` (`[Fact p.Prime]`),
`GeneralNoncommABPPIT p ∈ Cslib.Complexity.P (encGeneralNoncommABPData p)`. -/
theorem generalNoncommABPPIT_mem_P (p : ℕ) [Fact p.Prime] :
    GeneralNoncommABPPIT p ∈ Cslib.Complexity.P (encGeneralNoncommABPData p) := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨razShpilkaGeneralDataIsZero, razShpilkaGeneralDataIsZero_polyTime, fun G => ?_⟩
  exact (razShpilkaGeneralDataIsZero_eq_true_iff G).symm

/-- **Complexity certification for general non-commutative ABP equivalence**: for each fixed prime
field `ZMod p` (`[Fact p.Prime]`),
`GeneralNoncommABPEquiv p ∈ Cslib.Complexity.P (encGeneralNoncommABPPairData p)`. -/
theorem generalNoncommABPEquiv_mem_P (p : ℕ) [Fact p.Prime] :
    GeneralNoncommABPEquiv p ∈ Cslib.Complexity.P (encGeneralNoncommABPPairData p) := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨razShpilkaGeneralDataEquiv, razShpilkaGeneralDataEquiv_polyTime, fun P => ?_⟩
  exact (razShpilkaGeneralDataEquiv_eq_true_iff P).symm

/-- Deterministic polynomial-time membership of `NoncommFormulaPIT p` in
`Cslib.Complexity.P (encNoncommFormula p)` for each fixed prime field `ZMod p`. -/
theorem noncommFormulaPIT_mem_P (p : ℕ) [Fact p.Prime] :
    NoncommFormulaPIT p ∈ Cslib.Complexity.P (encNoncommFormula p) := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨fun ⟨n, f⟩ => razShpilkaFormulaDataIsZero (p := p) (n, f.toRPN),
    razShpilkaFormulaIsZero_polyTime p, fun ⟨n, f⟩ => ?_⟩
  exact (razShpilkaFormulaDataIsZero_eq_true_iff n f).symm

/-- Deterministic polynomial-time membership of `NoncommFormulaEquiv p` in
`Cslib.Complexity.P (encNoncommFormulaPair p)` for each fixed prime field `ZMod p`. -/
theorem noncommFormulaEquiv_mem_P (p : ℕ) [Fact p.Prime] :
    NoncommFormulaEquiv p ∈ Cslib.Complexity.P (encNoncommFormulaPair p) := by
  rw [Cslib.Complexity.mem_P]
  refine ⟨fun ⟨n, f, g⟩ => razShpilkaFormulaDataEquiv (p := p) (n, (f.toRPN, g.toRPN)),
    razShpilkaFormulaEquiv_polyTime p, fun ⟨n, f, g⟩ => ?_⟩
  exact (razShpilkaFormulaDataEquiv_eq_true_iff n f g).symm

end PolyTimeHeadlines

/-! ### Multi-tape Turing machine `P` membership headlines over `ℚ` -/

section RatPolyTimeHeadlines

/-- **Complexity certification for rational layered non-commutative ABP PIT**:
`NoncommABPPITRat ∈ Cslib.Complexity.P encNoncommABPRatData`, with unary structural parameters and
binary rational weights (`encRat`). -/
theorem noncommABPPITRat_mem_P :
    NoncommABPPITRat ∈ Cslib.Complexity.P encNoncommABPRatData := by
  rw [Cslib.Complexity.mem_P]
  exact ⟨razShpilkaRatDataIsZero, razShpilkaRatDataIsZero_polyTime,
    fun D => (razShpilkaRatDataIsZero_eq_true_iff D).symm⟩

/-- **Complexity certification for rational layered non-commutative ABP equivalence**:
`NoncommABPEquivRat ∈ Cslib.Complexity.P encNoncommABPRatPairData` for well-formed homogeneous
layered rational ABP pairs sharing variable count and homogeneous degree, with unary structural
parameters and binary rational weights (`encRat`). -/
theorem noncommABPEquivRat_mem_P :
    NoncommABPEquivRat ∈ Cslib.Complexity.P encNoncommABPRatPairData := by
  rw [Cslib.Complexity.mem_P]
  exact ⟨razShpilkaRatDataEquiv, razShpilkaRatDataEquiv_polyTime,
    fun P => (razShpilkaRatDataEquiv_eq_true_iff P).symm⟩

/-- **Complexity certification for rational general non-commutative ABP PIT**:
`GeneralNoncommABPPITRat ∈ Cslib.Complexity.P encGeneralNoncommABPRatData`, with unary structural
parameters and binary rational weights (`encRat`). -/
theorem generalNoncommABPPITRat_mem_P :
    GeneralNoncommABPPITRat ∈ Cslib.Complexity.P encGeneralNoncommABPRatData := by
  rw [Cslib.Complexity.mem_P]
  exact ⟨razShpilkaGeneralRatDataIsZero, razShpilkaGeneralRatDataIsZero_polyTime,
    fun G => (razShpilkaGeneralRatDataIsZero_eq_true_iff G).symm⟩

/-- **Complexity certification for rational general non-commutative ABP equivalence**:
`GeneralNoncommABPEquivRat ∈ Cslib.Complexity.P encGeneralNoncommABPRatPairData` for well-formed
general rational ABP pairs sharing variable count, with unary structural parameters and binary
rational weights (`encRat`). -/
theorem generalNoncommABPEquivRat_mem_P :
    GeneralNoncommABPEquivRat ∈ Cslib.Complexity.P encGeneralNoncommABPRatPairData := by
  rw [Cslib.Complexity.mem_P]
  exact ⟨razShpilkaGeneralRatDataEquiv, razShpilkaGeneralRatDataEquiv_polyTime,
    fun P => (razShpilkaGeneralRatDataEquiv_eq_true_iff P).symm⟩

/-- **Complexity certification for rational non-commutative formula PIT**:
`NoncommFormulaPITRat ∈ Cslib.Complexity.P encNoncommFormulaRat`, with unary variable counts and
RPN structural tags (`encUnary`) and binary rational constants (`encRat`). -/
theorem noncommFormulaPITRat_mem_P :
    NoncommFormulaPITRat ∈ Cslib.Complexity.P encNoncommFormulaRat := by
  rw [Cslib.Complexity.mem_P]
  exact ⟨fun ⟨n, f⟩ => razShpilkaFormulaRatDataIsZero (n, f.toRPN),
    razShpilkaFormulaRatIsZero_polyTime,
    fun ⟨n, f⟩ => (razShpilkaFormulaRatDataIsZero_eq_true_iff n f).symm⟩

/-- **Complexity certification for rational non-commutative formula equivalence**:
`NoncommFormulaEquivRat ∈ Cslib.Complexity.P encNoncommFormulaRatPair` for rational
non-commutative formula pairs `NoncommFormulaRatPair` sharing variable count, with unary variable
counts and RPN structural tags (`encUnary`) and binary rational constants (`encRat`). -/
theorem noncommFormulaEquivRat_mem_P :
    NoncommFormulaEquivRat ∈ Cslib.Complexity.P encNoncommFormulaRatPair := by
  rw [Cslib.Complexity.mem_P]
  exact ⟨fun x => razShpilkaFormulaRatDataEquiv (x.numVars, (x.lhs.toRPN, x.rhs.toRPN)),
    razShpilkaFormulaRatEquiv_polyTime,
    fun x => (razShpilkaFormulaRatDataEquiv_eq_true_iff x).symm⟩

end RatPolyTimeHeadlines

end Cslib.Circuits.Arithmetic
