/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.SignRounding
public import CslibFrontier.Init
public import Mathlib.Algebra.Order.Round
public import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sign-Oracle Rounding Program and Rational Orthogonal-Residual Tables

This module formalizes the computable sign-query rounding algorithm of Appendix A of
[OpenAI2026StronglyPolynomialLP]: given only an integer-linear-form sign oracle for an unknown real
vector `v : Fin p → ℝ` and any rational simultaneous-approximation selector, `roundingProgramWith`
computes a bounded-bit integer representative `z : Fin p → ℤ` preserving the exact sign (including
`0`) of every integer linear form of `ℓ₁` norm at most `M` using at most
`p * (2 * p + 1 + p * searchPrecision p M)` sign queries.

1. **Dyadic ratio bisection and sup-norm row probing** (`formValue`, `dyadicQuery`,
   `ratioDyadicSearch`, `maxAbsRow`, `matrixDenominator`, `integralRows`, `normalizedRowApprox`,
   `SignQueries`, `probeRowsQ`): approximates `P v / ‖P v‖_∞` to precision `2 ^ (-k)` via pure
   integer sign tests.
2. **Materialized rational orthogonal residual matrices** (`rationalLineComplement`,
   `rationalResidualMatrix`, `integerDirectionSpan`, `ProjectionTable`, `stepProjectionTable`,
   `materializedProjection`, `residualTableMatrix`): maintains the exact orthogonal complement
   projector `I - Π_S` over `ℚ` as integer comparison directions are accumulated.
3. **Bounded direction loop and sign-oracle rounding program** (`directionLoop`,
   `rationalDirichlet`, `selectedDirection`, `roundWithSelection`, `directionsQ`,
   `roundingProgramWith`, `oracleRoundingProgram`): combines rational residual probes with any
   Dirichlet/LLL selector to produce a `radixWidth p M * p`-bit integer sign representative.

## Main definitions

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.formValue`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.ratioDyadicSearch`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.matrixDenominator`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.integralRows`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.normalizedRowApprox`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.SignQueries`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.probeRowsQ`: sign-query tree language and
  rational matrix-image normalization.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.rationalLineComplement`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.rationalResidualMatrix`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.integerDirectionSpan`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.materializedProjection`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.residualTableMatrix`: exact rational
  orthogonal-complement projection matrices.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.directionLoop`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.rationalDirichlet`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.roundWithSelection`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.roundingProgramWith`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.oracleRoundingProgram`: parameterized
  sign-preserving rounding program.

## Main results

* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.ratioDyadicSearch_ratio_error`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.normalizedRowApprox_error`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.probeRowsQ_cost`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.probeRowsQ_none_iff`: accuracy and query
  complexity of rational residual probing.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.rationalResidualMatrix_correct`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.residualTableMatrix_eq`: exact agreement
  between the rational table projector and real orthogonal residuals.
* `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.directionLoop_correct`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.roundWithSelection_correct`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.roundingProgramWith_cost`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.roundingProgramWith_correct`,
  `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.oracleRoundingProgram_correct`:
  soundness, bit-length bound, and query-count bound of the sign-oracle rounding program.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP], Appendix A
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.Lattice.{Bisection,OracleRows,QueryTree}`,
  `OAI.Optimization.LinearProgramming.Lattice.{ProjectionMatrix,ProjectionTable,DirectionLoop}`,
  and `OAI.Optimization.LinearProgramming.Lattice.{DirichletRational,Selection,Oracle}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial

open Matrix SignType Submodule WithLp
open scoped BigOperators RealInnerProductSpace

section DyadicBisectionAndProbing

/-- Evaluate an integer linear form `a` against a hidden real vector `v`. -/
@[expose] def formValue {p : ℕ} (a : Fin p → ℤ) (v : Fin p → ℝ) : ℝ := ∑ i, (a i : ℝ) * v i

/-- Integer linear form comparing `a(v) / b(v)` against `n / 2 ^ k` when `b(v) > 0`. -/
@[expose] def dyadicQuery {p : ℕ} (a b : Fin p → ℤ) (k : ℕ) (n : ℤ) : Fin p → ℤ :=
  fun i => 2 ^ k * a i - n * b i

/-- Evaluation identity for `dyadicQuery`. -/
theorem dyadicQuery_value {p : ℕ} (a b : Fin p → ℤ) (v : Fin p → ℝ) (k : ℕ) (n : ℤ) :
    formValue (dyadicQuery a b k n) v = (2 : ℝ) ^ k * formValue a v - n * formValue b v := by
  simp only [formValue, dyadicQuery, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Output of dyadic bisection: final midpoint numerator and reverse-chronological query log. -/
structure DyadicSearchResult (p : ℕ) where
  /-- Final dyadic numerator in `(-2 ^ k, 2 ^ k)`. -/
  numerator : ℤ
  /-- Queries issued during bisection. -/
  queries : List (Fin p → ℤ)

/-- `k`-step dyadic bisection using a nonnegativity sign oracle. -/
@[expose] def ratioDyadicSearch {p : ℕ} (oracle : (Fin p → ℤ) → Bool) (a b : Fin p → ℤ) :
    ℕ → DyadicSearchResult p
  | 0 => ⟨0, []⟩
  | k + 1 =>
    let prev := ratioDyadicSearch oracle a b k
    let query := dyadicQuery a b k prev.numerator
    ⟨2 * prev.numerator + (if oracle query then 1 else -1), query :: prev.queries⟩

@[simp, scoped grind =]
theorem ratioDyadicSearch_query_count {p : ℕ} (oracle : (Fin p → ℤ) → Bool) (a b : Fin p → ℤ)
    (k : ℕ) : (ratioDyadicSearch oracle a b k).queries.length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ratioDyadicSearch, ih]

/-- Strict bound `|(ratioDyadicSearch oracle a b k).numerator| < 2 ^ k`. -/
theorem ratioDyadicSearch_numerator_lt {p : ℕ} (oracle : (Fin p → ℤ) → Bool) (a b : Fin p → ℤ)
    (k : ℕ) : |(ratioDyadicSearch oracle a b k).numerator| < (2 : ℤ) ^ k := by
  induction k with
  | zero => simp [ratioDyadicSearch]
  | succ k ih =>
    rw [abs_lt] at ih ⊢
    simp only [ratioDyadicSearch, pow_succ]
    split <;> omega

/-- Coordinate magnitude bound on `dyadicQuery`. -/
theorem dyadicQuery_coeff_le {p : ℕ} (a b : Fin p → ℤ) (k : ℕ) (n : ℤ)
    (hn : |n| ≤ 2 ^ k) (i : Fin p) :
    |dyadicQuery a b k n i| ≤ 2 ^ k * (|a i| + |b i|) :=
  ((abs_sub ..).trans <| by
    simp only [abs_mul, abs_pow, abs_of_pos (by decide : (0 : ℤ) < 2)]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hn (abs_nonneg _))).trans_eq (by ring)

/-- Every query issued by `ratioDyadicSearch` has coordinates bounded by
`2 ^ k * (|a i| + |b i|)`. -/
theorem ratioDyadicSearch_query_coeff_bound {p : ℕ} (oracle : (Fin p → ℤ) → Bool)
    (a b : Fin p → ℤ) (k : ℕ) {query : Fin p → ℤ}
    (hm : query ∈ (ratioDyadicSearch oracle a b k).queries) (i : Fin p) :
    |query i| ≤ 2 ^ k * (|a i| + |b i|) := by
  induction k with
  | zero => simp [ratioDyadicSearch] at hm
  | succ k ih =>
    have hmul := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (Nat.le_succ k))
      (add_nonneg (abs_nonneg (a i)) (abs_nonneg (b i)))
    rcases List.mem_cons.mp hm with rfl | h
    · exact (dyadicQuery_coeff_le a b k _
        (ratioDyadicSearch_numerator_lt oracle a b k).le i).trans hmul
    · exact (ih h).trans hmul

private theorem ratioDyadicSearch_scaled_error {p : ℕ} (oracle : (Fin p → ℤ) → Bool)
    (a b : Fin p → ℤ) (v : Fin p → ℝ) (hOracle : ∀ c, oracle c = true ↔ 0 ≤ formValue c v)
    (hab : |formValue a v| ≤ formValue b v) (k : ℕ) :
    |(2 : ℝ) ^ k * formValue a v - (ratioDyadicSearch oracle a b k).numerator * formValue b v| ≤
      formValue b v := by
  induction k with
  | zero => simpa [ratioDyadicSearch] using hab
  | succ k ih =>
    have hsign := dyadicQuery_value a b v k (ratioDyadicSearch oracle a b k).numerator ▸
      hOracle (dyadicQuery a b k (ratioDyadicSearch oracle a b k).numerator)
    rw [abs_le] at ih ⊢
    simp only [ratioDyadicSearch, pow_succ]
    split_ifs with h <;>
      simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_neg]
    · have := hsign.mp h
      exact ⟨by linarith, by linarith⟩
    · have := lt_of_not_ge fun h' => h (hsign.mpr h')
      exact ⟨by linarith, by linarith⟩

/-- `ratioDyadicSearch` approximates `formValue a v / formValue b v` to within `2 ^ (-k)`. -/
theorem ratioDyadicSearch_ratio_error {p : ℕ} (oracle : (Fin p → ℤ) → Bool)
    (a b : Fin p → ℤ) (v : Fin p → ℝ) (hOracle : ∀ c, oracle c = true ↔ 0 ≤ formValue c v)
    (hb : 0 < formValue b v) (hab : |formValue a v| ≤ formValue b v) (k : ℕ) :
    |formValue a v / formValue b v - (ratioDyadicSearch oracle a b k).numerator / (2 : ℝ) ^ k| ≤
      1 / (2 : ℝ) ^ k := by
  have hpow : 0 < (2 : ℝ) ^ k := by positivity
  have hs := ratioDyadicSearch_scaled_error oracle a b v hOracle hab k
  rw [div_sub_div _ _ hb.ne' hpow.ne', abs_div, abs_of_pos (mul_pos hb hpow),
    div_le_div_iff₀ (mul_pos hb hpow) hpow]
  simpa [mul_comm] using mul_le_mul_of_nonneg_right hs hpow.le

private theorem formValue_neg {p : ℕ} (a : Fin p → ℤ) (v : Fin p → ℝ) :
    formValue (-a) v = -formValue a v := by simp [formValue, Finset.sum_neg_distrib]

private theorem formValue_sub {p : ℕ} (a b : Fin p → ℤ) (v : Fin p → ℝ) :
    formValue (a - b) v = formValue a v - formValue b v := by
  simp [formValue, sub_mul, Finset.sum_sub_distrib]

/-- Output of `maxAbsRow`: oriented maximizing row and sign-query log. -/
structure MaxRowResult (p : ℕ) where
  /-- Maximizing row oriented to evaluate nonnegatively on `v`. -/
  row : Fin p → ℤ
  /-- Sign queries issued during selection. -/
  queries : List (Fin p → ℤ)

/-- Select and orient an integer row maximizing `|formValue · v|` in `2 * rows.length` queries. -/
@[expose] def maxAbsRow {p : ℕ} (oracle : (Fin p → ℤ) → Bool) :
    List (Fin p → ℤ) → MaxRowResult p
  | [] => ⟨0, []⟩
  | a :: rows =>
    let prev := maxAbsRow oracle rows
    let oriented := if oracle a then a else -a
    let difference := oriented - prev.row
    ⟨if oracle difference then oriented else prev.row, difference :: a :: prev.queries⟩

@[simp, scoped grind =]
theorem maxAbsRow_query_count {p : ℕ} (oracle : (Fin p → ℤ) → Bool) (rows : List (Fin p → ℤ)) :
    (maxAbsRow oracle rows).queries.length = 2 * rows.length := by
  induction rows with
  | nil => rfl
  | cons a rows ih => simp [maxAbsRow, ih]; omega

private theorem maxAbsRow_cons_value {p : ℕ} (oracle : (Fin p → ℤ) → Bool) (v : Fin p → ℝ)
    (hOracle : ∀ c, oracle c = true ↔ 0 ≤ formValue c v) (a : Fin p → ℤ)
    (rows : List (Fin p → ℤ)) :
    formValue (maxAbsRow oracle (a :: rows)).row v =
      max |formValue a v| (formValue (maxAbsRow oracle rows).row v) := by
  let oriented := if oracle a then a else -a
  have ho : formValue oriented v = |formValue a v| := by
    by_cases h : oracle a = true
    · simp [oriented, h, abs_of_nonneg ((hOracle _).mp h)]
    · simp [oriented, h, formValue_neg,
        abs_of_neg (lt_of_not_ge fun hh => h ((hOracle _).mpr hh))]
  change formValue (if oracle (oriented - _) then oriented else _) v = _
  rw [← ho]
  split_ifs with h
  · exact (max_eq_left (sub_nonneg.mp (formValue_sub .. ▸ (hOracle _).mp h))).symm
  · exact (max_eq_right
      (sub_neg.mp (formValue_sub .. ▸ lt_of_not_ge fun hh => h ((hOracle _).mpr hh))).le).symm

private theorem maxAbsRow_le_iff {p : ℕ} (oracle : (Fin p → ℤ) → Bool) (v : Fin p → ℝ)
    (hOracle : ∀ c, oracle c = true ↔ 0 ≤ formValue c v) (rows : List (Fin p → ℤ)) (t : ℝ) :
    formValue (maxAbsRow oracle rows).row v ≤ t ↔ 0 ≤ t ∧ ∀ a ∈ rows, |formValue a v| ≤ t := by
  induction rows with
  | nil => simp [maxAbsRow, formValue]
  | cons a rows ih =>
    simp only [maxAbsRow_cons_value oracle v hOracle, max_le_iff, ih, List.mem_cons,
      forall_eq_or_imp]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩

/-- `maxAbsRow` evaluates on `v` to the exact `ℓ_∞` norm of `(formValue (rows i) v)_i`. -/
theorem maxAbsRow_value {p n : ℕ} (oracle : (Fin p → ℤ) → Bool) (v : Fin p → ℝ)
    (hOracle : ∀ c, oracle c = true ↔ 0 ≤ formValue c v) (rows : Fin n → Fin p → ℤ) :
    formValue (maxAbsRow oracle (List.ofFn rows)).row v = ‖fun i => formValue (rows i) v‖ :=
  le_antisymm
    ((maxAbsRow_le_iff oracle v hOracle _ _).mpr ⟨norm_nonneg _, fun _ ha =>
      let ⟨i, hi⟩ := List.mem_ofFn.mp ha
      hi ▸ norm_le_pi_norm (fun j => formValue (rows j) v) i⟩)
    (let hh := (maxAbsRow_le_iff oracle v hOracle (List.ofFn rows) _).mp le_rfl
     (pi_norm_le_iff_of_nonneg hh.1).mpr fun i => hh.2 _ (List.mem_ofFn.mpr ⟨i, rfl⟩))

/-- Common positive product denominator of all entries of a rational matrix. -/
@[expose] def matrixDenominator {n p : ℕ} (P : Fin n → Fin p → ℚ) : ℕ := ∏ i, ∏ j, (P i j).den

/-- `matrixDenominator P` is strictly positive. -/
theorem matrixDenominator_pos {n p : ℕ} (P : Fin n → Fin p → ℚ) : 0 < matrixDenominator P :=
  Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => (P i j).den_pos

/-- Integer matrix obtained by scaling `P` by `matrixDenominator P`. -/
@[expose] def integralRows {n p : ℕ} (P : Fin n → Fin p → ℚ) (i : Fin n) (j : Fin p) : ℤ :=
  (matrixDenominator P / (P i j).den : ℕ) * (P i j).num

/-- Clearing all denominators scales every row evaluation uniformly by `matrixDenominator P`. -/
theorem integralRows_value {n p : ℕ} (P : Fin n → Fin p → ℚ) (v : Fin p → ℝ) (i : Fin n) :
    formValue (integralRows P i) v = matrixDenominator P * (∑ j, (P i j : ℝ) * v j) := by
  rw [Finset.mul_sum, formValue]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hdiv : (P i j).den ∣ matrixDenominator P := (Finset.dvd_prod_of_mem
    (fun j => (P i j).den) (Finset.mem_univ j)).trans (Finset.dvd_prod_of_mem
      (fun i => ∏ j, (P i j).den) (Finset.mem_univ i))
  have hprod : ((matrixDenominator P / (P i j).den : ℕ) : ℝ) * ((P i j).den : ℝ) =
      matrixDenominator P := by exact_mod_cast Nat.div_mul_cancel hdiv
  simp only [integralRows, Int.cast_mul, Int.cast_natCast, Rat.cast_def]
  rw [← hprod, mul_assoc ((matrixDenominator P / (P i j).den : ℕ) : ℝ) ((P i j).den : ℝ),
    ← mul_assoc ((P i j).den : ℝ),
    mul_div_cancel₀ _ (by exact_mod_cast (P i j).den_ne_zero : ((P i j).den : ℝ) ≠ 0),
    mul_assoc]

/-- Dyadic rational approximation to `P v / ‖P v‖_∞` computed solely from sign queries. -/
@[expose] def normalizedRowApprox {n p : ℕ} (oracle : (Fin p → ℤ) → Bool)
    (P : Fin n → Fin p → ℚ) (k : ℕ) : Fin n → ℚ :=
  let rows := integralRows P
  let d := (maxAbsRow oracle (List.ofFn rows)).row
  if oracle (-d) then 0
  else fun i => (ratioDyadicSearch oracle (rows i) d k).numerator / (2 : ℚ) ^ k

/-- Coordinatewise error bound `≤ 2 ^ (-k)` for `normalizedRowApprox`. -/
theorem normalizedRowApprox_error {n p : ℕ} (oracle : (Fin p → ℤ) → Bool) (v : Fin p → ℝ)
    (hOracle : ∀ c, oracle c = true ↔ 0 ≤ formValue c v) (P : Fin n → Fin p → ℚ) (k : ℕ) :
    let x := fun i => ∑ j, (P i j : ℝ) * v j
    ∀ i, |x i / ‖x‖ - (normalizedRowApprox oracle P k i : ℝ)| ≤ 1 / (2 : ℝ) ^ k := by
  intro x i
  let rows := integralRows P
  let d := (maxAbsRow oracle (List.ofFn rows)).row
  let D : ℝ := matrixDenominator P
  have hD : 0 < D := Nat.cast_pos.mpr (matrixDenominator_pos P)
  have hrow (j : Fin n) : formValue (rows j) v = D * x j := integralRows_value P v j
  have hnorm : formValue d v = D * ‖x‖ := by
    rw [maxAbsRow_value oracle v hOracle rows,
      show (fun j => formValue (rows j) v) = D • x from funext hrow, norm_smul,
      Real.norm_eq_abs, abs_of_pos hD]
  have htest := hOracle (-d)
  rw [formValue_neg, hnorm] at htest
  change |x i / ‖x‖ - ((if oracle (-d) then 0 else
    fun j => (ratioDyadicSearch oracle (rows j) d k).numerator / (2 : ℚ) ^ k) i : ℝ)| ≤ _
  split_ifs with ht
  · simp [show ‖x‖ = 0 by nlinarith [htest.mp ht, norm_nonneg x]]
  · have hnd : 0 < formValue d v :=
      hnorm.symm ▸ lt_of_not_ge fun h => ht (htest.mpr (neg_nonneg.mpr h))
    have hbound : |formValue (rows i) v| ≤ formValue d v :=
      maxAbsRow_value oracle v hOracle rows ▸ norm_le_pi_norm (fun j => formValue (rows j) v) i
    have h := ratioDyadicSearch_ratio_error oracle (rows i) d v hOracle hnd hbound k
    rw [hrow, hnorm, mul_div_mul_left _ _ hD.ne'] at h
    simpa using h

/-- Adaptive decision-tree language interacting with a hidden real vector only via integer sign
queries. -/
inductive SignQueries (p : ℕ) (α : Type*)
  /-- Terminate with computed output `value`. -/
  | done (value : α)
  /-- Query the sign of `row ⬝ v` and branch on nonnegativity. -/
  | ask (row : Fin p → ℤ) (next : Bool → SignQueries p α)

namespace SignQueries

/-- Execute a `SignQueries` tree against `oracle`. -/
@[expose] def run {p : ℕ} {α : Type*} (oracle : (Fin p → ℤ) → Bool) : SignQueries p α → α
  | .done x => x
  | .ask a next => run oracle (next (oracle a))

/-- Number of sign queries executed along `oracle`. -/
@[expose] def cost {p : ℕ} {α : Type*} (oracle : (Fin p → ℤ) → Bool) : SignQueries p α → ℕ
  | .done _ => 0
  | .ask a next => cost oracle (next (oracle a)) + 1

/-- Sequential composition of `SignQueries` programs. -/
@[expose] def bind {p : ℕ} {α β : Type*} (t : SignQueries p α)
    (next : α → SignQueries p β) : SignQueries p β :=
  match t with
  | .done x => next x
  | .ask a child => .ask a fun b => (child b).bind next

@[simp, scoped grind =]
theorem run_bind {p : ℕ} {α β : Type*} (oracle : (Fin p → ℤ) → Bool)
    (t : SignQueries p α) (next : α → SignQueries p β) :
    run oracle (t.bind next) = run oracle (next (run oracle t)) := by
  induction t with
  | done _ => rfl
  | ask a child ih => exact ih (oracle a)

@[simp, scoped grind =]
theorem cost_bind {p : ℕ} {α β : Type*} (oracle : (Fin p → ℤ) → Bool)
    (t : SignQueries p α) (next : α → SignQueries p β) :
    cost oracle (t.bind next) = cost oracle t + cost oracle (next (run oracle t)) := by
  induction t with
  | done _ => simp [bind, cost, run]
  | ask a child ih => simp [bind, cost, run, ih]; omega

/-- Execute a `Fin n`-indexed family of sign-query programs sequentially. -/
@[expose] def sequence {p : ℕ} {α : Type*} :
    (n : ℕ) → (Fin n → SignQueries p α) → SignQueries p (Fin n → α)
  | 0, _ => .done Fin.elim0
  | n + 1, f => (f 0).bind fun head =>
      (sequence n fun i => f i.succ).bind fun tail => .done (Fin.cons head tail)

@[simp, scoped grind =]
theorem run_sequence {p n : ℕ} {α : Type*} (oracle : (Fin p → ℤ) → Bool)
    (f : Fin n → SignQueries p α) : run oracle (sequence n f) = fun i => run oracle (f i) := by
  induction n with
  | zero => exact funext fun i => i.elim0
  | succ n ih =>
    simp only [sequence, run_bind, run, ih]
    exact funext fun i => Fin.cases rfl (fun _ => rfl) i

@[simp, scoped grind =]
theorem cost_sequence {p n : ℕ} {α : Type*} (oracle : (Fin p → ℤ) → Bool)
    (f : Fin n → SignQueries p α) : cost oracle (sequence n f) = ∑ i, cost oracle (f i) := by
  induction n with
  | zero => simp [sequence, cost]
  | succ n ih => simp [sequence, ih, cost, Fin.sum_univ_succ]

end SignQueries

/-- `SignQueries` realization of `maxAbsRow`. -/
@[expose] def maxRowQ {p : ℕ} : List (Fin p → ℤ) → SignQueries p (Fin p → ℤ)
  | [] => .done 0
  | a :: rows => (maxRowQ rows).bind fun prev => .ask a fun nonnegative =>
    let oriented := if nonnegative then a else -a
    .ask (oriented - prev) fun larger => .done (if larger then oriented else prev)

@[simp, scoped grind =]
theorem maxRowQ_run {p : ℕ} (oracle : (Fin p → ℤ) → Bool) (rows : List (Fin p → ℤ)) :
    SignQueries.run oracle (maxRowQ rows) = (maxAbsRow oracle rows).row := by
  induction rows with
  | nil => rfl
  | cons a rows ih => simp [maxRowQ, SignQueries.run, maxAbsRow, ih]

@[simp, scoped grind =]
theorem maxRowQ_cost {p : ℕ} (oracle : (Fin p → ℤ) → Bool) (rows : List (Fin p → ℤ)) :
    SignQueries.cost oracle (maxRowQ rows) = 2 * rows.length := by
  induction rows with
  | nil => rfl
  | cons a rows ih => simp [maxRowQ, SignQueries.cost, ih]; omega

/-- `SignQueries` realization of `ratioDyadicSearch`. -/
@[expose] def dyadicSearchQ {p : ℕ} (a b : Fin p → ℤ) : ℕ → SignQueries p ℤ
  | 0 => .done 0
  | k + 1 => (dyadicSearchQ a b k).bind fun prev => .ask (dyadicQuery a b k prev) fun nonneg =>
    .done (2 * prev + if nonneg then 1 else -1)

@[simp, scoped grind =]
theorem dyadicSearchQ_run {p : ℕ} (oracle : (Fin p → ℤ) → Bool) (a b : Fin p → ℤ) (k : ℕ) :
    SignQueries.run oracle (dyadicSearchQ a b k) = (ratioDyadicSearch oracle a b k).numerator := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dyadicSearchQ, SignQueries.run, ratioDyadicSearch, ih]

@[simp, scoped grind =]
theorem dyadicSearchQ_cost {p : ℕ} (oracle : (Fin p → ℤ) → Bool) (a b : Fin p → ℤ) (k : ℕ) :
    SignQueries.cost oracle (dyadicSearchQ a b k) = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [dyadicSearchQ, SignQueries.cost, ih]

/-- `SignQueries` probe returning `none` iff `P v = 0`, else `some (normalizedRowApprox P k)`. -/
@[expose] def probeRowsQ {n p : ℕ} (P : Fin n → Fin p → ℚ) (k : ℕ) :
    SignQueries p (Option (Fin n → ℚ)) :=
  let rows := integralRows P
  (maxRowQ (List.ofFn rows)).bind fun d => .ask (-d) fun zero =>
    if zero then .done none else
      (SignQueries.sequence n fun i => (dyadicSearchQ (rows i) d k).bind fun j =>
        .done ((j : ℚ) / (2 : ℚ) ^ k)).bind fun ys => .done (some ys)

/-- Evaluation of `probeRowsQ`. -/
theorem probeRowsQ_run {n p : ℕ} (oracle : (Fin p → ℤ) → Bool) (P : Fin n → Fin p → ℚ) (k : ℕ) :
    SignQueries.run oracle (probeRowsQ P k) =
      if oracle (-(maxAbsRow oracle (List.ofFn (integralRows P))).row) then none else
        some (normalizedRowApprox oracle P k) := by
  simp only [probeRowsQ, SignQueries.run_bind, maxRowQ_run, SignQueries.run]
  split <;> rename_i h
  · rfl
  · simp [SignQueries.run, normalizedRowApprox, h]

/-- Query count bound `≤ 2 * n + 1 + n * k` for `probeRowsQ`. -/
theorem probeRowsQ_cost {n p : ℕ} (oracle : (Fin p → ℤ) → Bool) (P : Fin n → Fin p → ℚ) (k : ℕ) :
    SignQueries.cost oracle (probeRowsQ P k) ≤ 2 * n + 1 + n * k := by
  simp only [probeRowsQ, SignQueries.cost_bind, maxRowQ_cost, List.length_ofFn,
    maxRowQ_run, SignQueries.cost]
  split <;> simp [SignQueries.cost]
  omega

/-- `probeRowsQ` returns `none` iff every row of `P` annihilates `v`. -/
theorem probeRowsQ_none_iff {n p : ℕ} (oracle : (Fin p → ℤ) → Bool) (v : Fin p → ℝ)
    (hOracle : ∀ c, oracle c = true ↔ 0 ≤ formValue c v) (P : Fin n → Fin p → ℚ) (k : ℕ) :
    SignQueries.run oracle (probeRowsQ P k) = none ↔ ∀ i, (∑ j, (P i j : ℝ) * v j) = 0 := by
  let rows := integralRows P
  let d := (maxAbsRow oracle (List.ofFn rows)).row
  have hzero : SignQueries.run oracle (probeRowsQ P k) = none ↔ oracle (-d) = true := by
    rw [probeRowsQ_run]; change (if oracle (-d) then _ else _) = _ ↔ _
    cases oracle (-d) <;> simp
  rw [hzero, hOracle]
  have hn : formValue (-d) v = -‖fun i => formValue (rows i) v‖ := by
    rw [← maxAbsRow_value oracle v hOracle rows]; simp [d, formValue, Finset.sum_neg_distrib]
  rw [hn, neg_nonneg, norm_le_zero_iff]
  have hD : (matrixDenominator P : ℝ) ≠ 0 := by exact_mod_cast (matrixDenominator_pos P).ne'
  simp [funext_iff, rows, integralRows_value, hD]

/-- When `probeRowsQ` returns `some ys`, `ys = normalizedRowApprox oracle P k`. -/
theorem probeRowsQ_some {n p : ℕ} (oracle : (Fin p → ℤ) → Bool) (P : Fin n → Fin p → ℚ) (k : ℕ)
    {ys : Fin n → ℚ} (h : SignQueries.run oracle (probeRowsQ P k) = some ys) :
    ys = normalizedRowApprox oracle P k := by
  rw [probeRowsQ_run] at h
  split at h <;> simp_all

end DyadicBisectionAndProbing

section RationalProjectionTables

variable {p : ℕ}

private theorem sup_span_residual (S : Submodule ℝ (EuclideanSpace ℝ (Fin p))) (z : Fin p → ℝ) :
    S ⊔ ℝ ∙ roundingResidual S z = S ⊔ ℝ ∙ toLp 2 z :=
  le_antisymm
    (sup_le le_sup_left <| (span_singleton_le_iff_mem ..).2 <|
      (S ⊔ ℝ ∙ toLp 2 z).sub_mem (mem_sup_right (mem_span_singleton_self _))
        (mem_sup_left (S.starProjection_apply_mem _)))
    (sup_le le_sup_left <| (span_singleton_le_iff_mem ..).2 <| by
      simpa only [roundingResidual, sub_add_cancel] using
        (S ⊔ ℝ ∙ roundingResidual S z).add_mem
          (mem_sup_right (mem_span_singleton_self (roundingResidual S z)))
          (mem_sup_left (S.starProjection_apply_mem (toLp 2 z))))

private theorem residual_sup_span (S : Submodule ℝ (EuclideanSpace ℝ (Fin p))) (z v : Fin p → ℝ) :
    roundingResidual (S ⊔ ℝ ∙ toLp 2 z) v =
      roundingResidual S v - (ℝ ∙ roundingResidual S z).starProjection (roundingResidual S v) := by
  let T := ℝ ∙ roundingResidual S z
  have hTS : T ≤ Sᗮ := (span_singleton_le_iff_mem ..).2 (sub_starProjection_mem_orthogonal _)
  have hproj : (S ⊔ T).starProjection (toLp 2 v) =
      S.starProjection (toLp 2 v) + T.starProjection (roundingResidual S v) :=
    eq_starProjection_of_mem_orthogonal
      ((S ⊔ T).add_mem (mem_sup_left (S.starProjection_apply_mem _))
        (mem_sup_right (T.starProjection_apply_mem _)))
      (by
        rw [← inf_orthogonal]
        change toLp 2 v - (_ + _) ∈ Sᗮ ⊓ Tᗮ
        rw [← sub_sub]
        exact ⟨Sᗮ.sub_mem (sub_starProjection_mem_orthogonal _)
          (hTS (T.starProjection_apply_mem _)), sub_starProjection_mem_orthogonal _⟩)
  rw [← sup_span_residual S z]
  change toLp 2 v - (S ⊔ T).starProjection (toLp 2 v) = roundingResidual S v - _
  rw [hproj, ← sub_sub]
  rfl

/-- Rational orthogonal complement projection `I - u uᵀ / (u ⬝ u)` onto `(ℝ ∙ u)ᗮ`. -/
@[expose] def rationalLineComplement (u : Fin p → ℚ) : Matrix (Fin p) (Fin p) ℚ :=
  if u ⬝ᵥ u = 0 then 1
  else fun i j => (1 : Matrix (Fin p) (Fin p) ℚ) i j - u i * u j / (u ⬝ᵥ u)

private theorem rationalLineComplement_apply (u : Fin p → ℚ) (i j : Fin p) :
    rationalLineComplement u i j =
      (1 : Matrix (Fin p) (Fin p) ℚ) i j - u i * u j / (u ⬝ᵥ u) := by
  by_cases h : u ⬝ᵥ u = 0 <;> simp [rationalLineComplement, h]

/-- Rational matrix projecting onto the orthogonal complement of the list `zs` of integer
directions. -/
@[expose] def rationalResidualMatrix : List (Fin p → ℤ) → Matrix (Fin p) (Fin p) ℚ
  | [] => 1
  | z :: zs =>
    let B := rationalResidualMatrix zs
    rationalLineComplement (B *ᵥ fun i => (z i : ℚ)) * B

/-- Real Euclidean span of the accumulated integer directions `zs`. -/
@[expose] def integerDirectionSpan : List (Fin p → ℤ) → Submodule ℝ (EuclideanSpace ℝ (Fin p))
  | [] => ⊥
  | z :: zs => integerDirectionSpan zs ⊔ ℝ ∙ toLp 2 (realCoordinates z)

/-- Real matrix-vector application of a rational matrix. -/
@[expose] noncomputable def realMatrixApply (A : Matrix (Fin p) (Fin p) ℚ) (v : Fin p → ℝ) :
    Fin p → ℝ :=
  (A.map (Rat.castHom ℝ)) *ᵥ v

private theorem apply_one (v : Fin p → ℝ) : realMatrixApply 1 v = v := by
  simp [realMatrixApply, Matrix.map_one]

private theorem apply_mul (A B : Matrix (Fin p) (Fin p) ℚ) (v : Fin p → ℝ) :
    realMatrixApply (A * B) v = realMatrixApply A (realMatrixApply B v) := by
  rw [realMatrixApply, ← RingHom.mapMatrix_apply, map_mul, ← Matrix.mulVec_mulVec]
  rfl

private theorem apply_integer (B : Matrix (Fin p) (Fin p) ℚ) (z : Fin p → ℤ) :
    (fun i => ((B *ᵥ fun j => (z j : ℚ)) i : ℝ)) = realMatrixApply B (realCoordinates z) := by
  ext i
  simp [realMatrixApply, Matrix.mulVec, dotProduct, realCoordinates]

private theorem real_lineComplement_apply (u : Fin p → ℚ) (v : Fin p → ℝ) :
    toLp 2 (realMatrixApply (rationalLineComplement u) v) =
      toLp 2 v - (ℝ ∙ toLp 2 (fun i => (u i : ℝ))).starProjection (toLp 2 v) := by
  let e : EuclideanSpace ℝ (Fin p) := toLp 2 (fun i => (u i : ℝ))
  have hinner : inner ℝ e (toLp 2 v) = ∑ i, (u i : ℝ) * v i := by
    simp [e, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hnorm : ‖e‖ ^ 2 = ((u ⬝ᵥ u : ℚ) : ℝ) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [e, pow_two, dotProduct, Rat.cast_sum, Rat.cast_mul]
  ext i
  change (∑ j, ((rationalLineComplement u i j : ℚ) : ℝ) * v j) =
    v i - ((ℝ ∙ e).starProjection (toLp 2 v)).ofLp i
  rw [Submodule.starProjection_singleton, hinner, hnorm]
  simp only [rationalLineComplement_apply, Rat.cast_sub, Rat.cast_div, Rat.cast_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, RCLike.ofReal_real_eq_id, id_eq, e]
  have hd : (∑ j : Fin p, (((1 : Matrix (Fin p) (Fin p) ℚ) i j : ℚ) : ℝ) * v j) = v i :=
    congrFun (apply_one v) i
  rw [hd]
  congr 1
  exact Finset.sum_congr rfl fun j _ => by ring

/-- Exact agreement between `rationalResidualMatrix zs` and the real orthogonal residual modulo
`integerDirectionSpan zs`. -/
theorem rationalResidualMatrix_correct (zs : List (Fin p → ℤ)) (v : Fin p → ℝ) :
    toLp 2 (realMatrixApply (rationalResidualMatrix zs) v) =
      roundingResidual (integerDirectionSpan zs) v := by
  induction zs generalizing v with
  | nil => simp [rationalResidualMatrix, integerDirectionSpan, apply_one, roundingResidual]
  | cons z zs ih =>
    let B := rationalResidualMatrix zs
    let S := integerDirectionSpan zs
    let u := B *ᵥ fun j => (z j : ℚ)
    have he : toLp 2 (fun i => (u i : ℝ)) = roundingResidual S (realCoordinates z) := by
      rw [show (fun i => (u i : ℝ)) = realMatrixApply B (realCoordinates z) from apply_integer B z]
      exact ih _
    change toLp 2 (realMatrixApply (rationalLineComplement u * B) v) =
      roundingResidual (S ⊔ ℝ ∙ toLp 2 (realCoordinates z)) v
    rw [apply_mul, real_lineComplement_apply, he,
      show toLp 2 (realMatrixApply B v) = _ from ih v, residual_sup_span]

private theorem foldl_add_sum {R : Type*} [AddCommMonoid R] {n : ℕ}
    (f : Fin n → R) (a : R) : Fin.foldl n (fun s i => s + f i) a = a + ∑ i, f i := by
  induction n generalizing a with
  | zero => simp
  | succ n ih => rw [Fin.foldl_succ, ih, Fin.sum_univ_succ, add_assoc]

/-- Strict left-fold dot product on `Fin p → ℚ`. -/
@[expose] def tableDot (a b : Fin p → ℚ) : ℚ := Fin.foldl p (fun s i => s + a i * b i) 0

private theorem tableDot_eq (a b : Fin p → ℚ) : tableDot a b = a ⬝ᵥ b := by
  simp [tableDot, foldl_add_sum, dotProduct]

/-- Dense nested-vector storage for a rational `p × p` projection matrix. -/
abbrev ProjectionTable (p : ℕ) := Vector (Vector ℚ p) p

/-- Read a `ProjectionTable` as a `Matrix`. -/
@[expose] def readProjectionTable (t : ProjectionTable p) : Matrix (Fin p) (Fin p) ℚ :=
  fun i j => t[i][j]

/-- Materialize a `Matrix` into a `ProjectionTable`. -/
@[expose] def writeProjectionTable (a : Matrix (Fin p) (Fin p) ℚ) : ProjectionTable p :=
  Vector.ofFn fun i => Vector.ofFn fun j => a i j

private theorem read_write_table (a : Matrix (Fin p) (Fin p) ℚ) :
    readProjectionTable (writeProjectionTable a) = a := by
  ext i j
  simp [readProjectionTable, writeProjectionTable]

/-- Rank-1 orthogonal-complement update of a `ProjectionTable` in `O(p²)` scalar operations. -/
@[expose] def stepProjectionTable (t : ProjectionTable p) (z : Fin p → ℤ) : ProjectionTable p :=
  let qz : Vector ℚ p := Vector.ofFn fun j => (z j : ℚ)
  let u : Vector ℚ p := Vector.ofFn fun i =>
    tableDot (fun (j : Fin p) => t[i][j]) (fun (j : Fin p) => qz[j])
  let d := tableDot (fun (i : Fin p) => u[i]) (fun (i : Fin p) => u[i])
  if d = 0 then t else
    let r : Vector ℚ p := Vector.ofFn fun j =>
      tableDot (fun (i : Fin p) => u[i]) (fun (i : Fin p) => t[i][j])
    let s : Vector ℚ p := Vector.ofFn fun i => u[i] / d
    writeProjectionTable fun i j => t[i][j] - s[i] * r[j]

/-- Entrywise formula for `rationalLineComplement u * P`. -/
theorem rationalLineComplement_mul_entry (P : Matrix (Fin p) (Fin p) ℚ) (u : Fin p → ℚ)
    (i j : Fin p) : (rationalLineComplement u * P) i j =
      P i j - u i / (u ⬝ᵥ u) * (u ᵥ* P) j := by
  rw [Matrix.mul_apply]
  simp_rw [rationalLineComplement_apply, sub_mul, Matrix.one_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
  congr 1
  change _ = (u i / (u ⬝ᵥ u)) * ∑ k, u k * P k j
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem read_step_table (t : ProjectionTable p) (z : Fin p → ℤ) :
    readProjectionTable (stepProjectionTable t z) =
      rationalLineComplement (readProjectionTable t *ᵥ fun i => (z i : ℚ)) *
        readProjectionTable t := by
  let P := readProjectionTable t
  let u := P *ᵥ fun i => (z i : ℚ)
  have hstep : stepProjectionTable t z = (if u ⬝ᵥ u = 0 then t else
      writeProjectionTable fun i j => P i j - u i / (u ⬝ᵥ u) * (u ᵥ* P) j) := by
    simp only [stepProjectionTable, tableDot_eq, Fin.getElem_fin, Vector.getElem_ofFn]
    rfl
  rw [hstep]
  ext i j
  rw [rationalLineComplement_mul_entry]
  by_cases h : u ⬝ᵥ u = 0
  · simp only [h, ↓reduceIte]
    change P i j = P i j - u i / (u ⬝ᵥ u) * (u ᵥ* P) j
    simp [h]
  · simpa only [h, ↓reduceIte] using congrFun (congrFun (read_write_table _) i) j

/-- Materialized `ProjectionTable` for a list of integer directions `zs`. -/
@[expose] def materializedProjection : List (Fin p → ℤ) → ProjectionTable p
  | [] => writeProjectionTable 1
  | z :: zs => stepProjectionTable (materializedProjection zs) z

/-- Matrix view of `materializedProjection`. -/
@[expose] def residualTableMatrix (zs : List (Fin p → ℤ)) : Matrix (Fin p) (Fin p) ℚ :=
  readProjectionTable (materializedProjection zs)

@[simp, scoped grind =]
theorem residualTableMatrix_eq (zs : List (Fin p → ℤ)) :
    residualTableMatrix zs = rationalResidualMatrix zs := by
  induction zs with
  | nil => exact read_write_table _
  | cons z zs ih =>
    change readProjectionTable (stepProjectionTable (materializedProjection zs) z) = _
    rw [read_step_table, show readProjectionTable (materializedProjection zs) = _ from ih]
    rfl

end RationalProjectionTables

section RoundingOracleProgram

variable {p M : ℕ}

/-- Bounded loop collecting at most `fuel` comparison directions in decreasing significance. -/
@[expose] def directionLoop (next : List (Fin p → ℤ) → Option (Fin p → ℤ)) :
    ℕ → List (Fin p → ℤ) → List (Fin p → ℤ)
  | 0, _ => []
  | fuel + 1, old =>
    match next old with
    | none => []
    | some z => z :: directionLoop next fuel (z :: old)

/-- Correctness of `directionLoop`: at most `p` bounded directions recover exact `leadingSign`
on every integer linear form of `ℓ₁` norm `≤ M`. -/
theorem directionLoop_correct (next : List (Fin p → ℤ) → Option (Fin p → ℤ))
    (v : Fin p → ℝ) (M D : ℤ)
    (hstop : ∀ old, next old = none → toLp 2 v ∈ integerDirectionSpan old)
    (hstep : ∀ old z, next old = some z → (∀ i, |z i| ≤ D) ∧
        toLp 2 (realCoordinates z) ∉ integerDirectionSpan old ∧
        ∀ a : Fin p → ℤ, (∑ i, |a i|) ≤ M →
          (∀ y ∈ integerDirectionSpan old, realCoordinates a ⬝ᵥ y.ofLp = 0) →
          a ⬝ᵥ z ≠ 0 → sign (a ⬝ᵥ z) = sign (realCoordinates a ⬝ᵥ v)) :
    (directionLoop next p []).length ≤ p ∧
      (∀ z ∈ directionLoop next p [], ∀ i, |z i| ≤ D) ∧
      ∀ a : Fin p → ℤ, (∑ i, |a i|) ≤ M →
        leadingSign ((directionLoop next p []).map (dotProduct a)) =
          sign (realCoordinates a ⬝ᵥ v) := by
  classical
  have go (k : ℕ) (old : List (Fin p → ℤ))
      (hk : p ≤ Module.finrank ℝ (integerDirectionSpan old) + k) :
      (directionLoop next k old).length ≤ k ∧
        (∀ z ∈ directionLoop next k old, ∀ i, |z i| ≤ D) ∧
        ∀ a : Fin p → ℤ, (∑ i, |a i|) ≤ M →
          (∀ y ∈ integerDirectionSpan old, realCoordinates a ⬝ᵥ y.ofLp = 0) →
          leadingSign ((directionLoop next k old).map (dotProduct a)) =
            sign (realCoordinates a ⬝ᵥ v) := by
    induction k generalizing old with
    | zero =>
      have ht := Submodule.eq_top_of_finrank_eq (le_antisymm (integerDirectionSpan old).finrank_le
        (by rw [finrank_euclideanSpace_fin]; omega))
      exact ⟨by simp [directionLoop], by simp [directionLoop], fun a _ ha => by
        simp [directionLoop, leadingSign, ha (toLp 2 v) (ht ▸ Submodule.mem_top)]⟩
    | succ k ih =>
      cases h : next old with
      | none =>
        rw [directionLoop, h]
        exact ⟨by simp, by simp, fun a _ ha => by simp [leadingSign, ha (toLp 2 v) (hstop old h)]⟩
      | some z =>
        rw [directionLoop, h]
        obtain ⟨hz, hnew, htest⟩ := hstep old z h
        have hdim : Module.finrank ℝ (integerDirectionSpan old) <
            Module.finrank ℝ (integerDirectionSpan (z :: old)) :=
          Submodule.finrank_lt_finrank_of_lt <|
            lt_of_le_of_ne (le_sup_left : integerDirectionSpan old ≤ _) fun he =>
              hnew (he.symm ▸ (le_sup_right : _ ≤ integerDirectionSpan (z :: old))
                (Submodule.subset_span (Set.mem_singleton _)))
        obtain ⟨hlen, hb, hall⟩ := ih (z :: old) (by omega)
        refine ⟨by simpa using hlen, fun x hx => (List.mem_cons.mp hx).elim (· ▸ hz) (hb x),
          fun a ha hS => ?_⟩
        simp only [List.map_cons, leadingSign]
        split_ifs with hzero
        · exact hall a ha (annihilates_span_extension _ a z hS hzero)
        · exact htest a ha hS hzero
  obtain ⟨hlen, hb, hall⟩ := go p [] (by simp [integerDirectionSpan])
  exact ⟨hlen, hb, fun a ha => hall a ha fun y hy => by
    simp only [integerDirectionSpan, Submodule.mem_bot] at hy
    simp only [hy, WithLp.ofLp_zero, dotProduct_zero]⟩

/-- Candidate common denominators in `[1, Q ^ p]` achieving `1 / Q` approximation error. -/
@[expose] def admissibleDenominators {p : ℕ} (Q : ℕ) (u : Fin p → ℚ) : Finset ℕ :=
  (Finset.Icc 1 (Q ^ p)).filter fun q =>
    ∀ i, |(q : ℚ) * u i - round ((q : ℚ) * u i)| ≤ 1 / (Q : ℚ)

/-- Exhaustive reference simultaneous rational approximator on `[1, Q ^ p]`. -/
@[expose] def rationalDirichlet {p : ℕ} (Q : ℕ) (u : Fin p → ℚ) : ℕ × (Fin p → ℤ) :=
  let candidates := admissibleDenominators Q u
  let q := if h : candidates.Nonempty then candidates.min' h else 0
  (q, fun i => round ((q : ℚ) * u i))

/-- Soundness of `rationalDirichlet` via `simultaneous_dirichlet`. -/
theorem rationalDirichlet_correct {p Q : ℕ} (hQ : 0 < Q) (u : Fin p → ℚ) :
    0 < (rationalDirichlet Q u).1 ∧ (rationalDirichlet Q u).1 ≤ Q ^ p ∧
      ∀ i, |((rationalDirichlet Q u).1 : ℚ) * u i - (rationalDirichlet Q u).2 i| ≤
        1 / (Q : ℚ) := by
  obtain ⟨q, hq, hb, z, hz⟩ := simultaneous_dirichlet hQ (fun i => (u i : ℝ))
  have hne : (admissibleDenominators Q u).Nonempty :=
    ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq, hb⟩, fun i => (round_le _ (z i)).trans <|
      (Rat.cast_le (K := ℝ)).mp (by simpa using hz i)⟩⟩
  have hmin := Finset.mem_filter.mp ((admissibleDenominators Q u).min'_mem hne)
  obtain ⟨lo, hi⟩ := Finset.mem_Icc.mp hmin.1
  simp only [rationalDirichlet, dite_eq_left hne]
  exact ⟨lo, hi, hmin.2⟩

/-- Apply `select` to the output of a normalized residual probe. -/
@[expose] def selectedDirection (probe : List (Fin p → ℤ) → Option (Fin p → ℚ))
    (select : (Fin p → ℚ) → ℕ × (Fin p → ℤ)) (old : List (Fin p → ℤ)) : Option (Fin p → ℤ) :=
  (probe old).map fun u => (select u).2

/-- Pack the comparison directions chosen by `probe` and `select` in radix `2 ^ radixWidth p M`. -/
@[expose] def roundWithSelection (M : ℕ) (probe : List (Fin p → ℤ) → Option (Fin p → ℚ))
    (select : (Fin p → ℚ) → ℕ × (Fin p → ℤ)) : Fin p → ℤ :=
  radixVector ((2 : ℤ) ^ radixWidth p M) (directionLoop (selectedDirection probe select) p [])

private theorem dyadic_lift_bound (hp : 0 < p) (hM : 0 < M) {q : ℕ}
    (hq : q ≤ searchDenominator p M ^ (p + 1)) :
    (q : ℝ) * (1 / (2 : ℝ) ^ searchPrecision p M) ≤ (1 / (4 * (p : ℝ) * M)) / 2 := by
  have hQ : (0 : ℝ) < searchDenominator p M := Nat.cast_pos.mpr (searchDenominator_pos p M)
  have hpow : (2 : ℝ) ^ searchPrecision p M = (searchDenominator p M : ℝ) ^ (p + 2) := by
    exact_mod_cast two_pow_searchPrecision p M
  have hdiv : (q : ℝ) * (1 / (2 : ℝ) ^ searchPrecision p M) ≤ 1 / (searchDenominator p M : ℝ) := by
    rw [mul_one_div, hpow, show p + 2 = (p + 1) + 1 by omega, pow_succ]
    exact (div_le_div_of_nonneg_right
      (by exact_mod_cast hq : (q : ℝ) ≤ (searchDenominator p M : ℝ) ^ (p + 1))
      (by positivity)).trans_eq (by rw [div_mul_eq_div_div, div_self (by positivity)])
  have hge : 8 * (p : ℝ) * M ≤ searchDenominator p M := by
    exact_mod_cast searchDenominator_ge p M
  exact (hdiv.trans (one_div_le_one_div_of_le (by positivity) hge)).trans_eq (by ring)

/-- One step of `selectedDirection` produces a bounded direction strictly enlarging the integer
span and preserving all newly detected bounded linear-form signs. -/
theorem selectedDirection_correct (hp : 0 < p) (hM : 0 < M) (v : Fin p → ℝ)
    (probe : List (Fin p → ℤ) → Option (Fin p → ℚ))
    (select : (Fin p → ℚ) → ℕ × (Fin p → ℤ))
    (hzero : ∀ old, probe old = none ↔ toLp 2 v ∈ integerDirectionSpan old)
    (hprobe : ∀ old u, probe old = some u → ∀ i,
      |roundingDirection (integerDirectionSpan old) v i - (u i : ℝ)| ≤
        1 / (2 : ℝ) ^ searchPrecision p M)
    (hsel : ∀ u, 0 < (select u).1 ∧ (select u).1 ≤ searchDenominator p M ^ (p + 1) ∧
      ∀ i, |((select u).1 : ℚ) * u i - (select u).2 i| ≤ 1 / (8 * (p : ℚ) * M))
    (old : List (Fin p → ℤ)) (z : Fin p → ℤ) (h : selectedDirection probe select old = some z) :
    (∀ i, |z i| ≤ ((searchDenominator p M ^ (p + 1) + 1 : ℕ) : ℤ)) ∧
    toLp 2 (realCoordinates z) ∉ integerDirectionSpan old ∧
      ∀ a : Fin p → ℤ, (∑ i, |a i|) ≤ (M : ℤ) →
      (∀ y ∈ integerDirectionSpan old, realCoordinates a ⬝ᵥ y.ofLp = 0) →
      a ⬝ᵥ z ≠ 0 → sign (a ⬝ᵥ z) = sign (realCoordinates a ⬝ᵥ v) := by
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  have hv : toLp 2 v ∉ integerDirectionSpan old := fun hv => by
    have := (hzero old).mpr hv
    simp [hu] at this
  obtain ⟨hq, hqle, hz⟩ := hsel u
  let q := (select u).1
  let z := (select u).2
  let ε := 1 / (4 * (p : ℝ) * M)
  have he : ∀ i, |(q : ℝ) * roundingDirection (integerDirectionSpan old) v i - z i| ≤ ε :=
    simultaneous_approximation_stable _ (fun i => (u i : ℝ)) z q
      (1 / (2 : ℝ) ^ searchPrecision p M) ε (hprobe old u hu) (dyadic_lift_bound hp hM hqle)
      fun i => ((by simpa [q, z] using (Rat.cast_le (K := ℝ)).mpr (hz i) :
        |(q : ℝ) * (u i : ℝ) - z i| ≤ 1 / (8 * (p : ℝ) * M))).trans_eq (by dsimp only [ε]; ring)
  refine ⟨fun i => ?_, roundingProjectionStep (integerDirectionSpan old) v hv hp hM q hq z he⟩
  have hε : ε ≤ 1 := (div_le_one (by positivity)).mpr <| by
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide : 0 < 4) hp) hM
  have habs : |(z i : ℝ)| ≤ (q : ℝ) + 1 := by
    have h := abs_sub_abs_le_abs_sub (z i : ℝ)
      ((q : ℝ) * roundingDirection (integerDirectionSpan old) v i)
    rw [abs_sub_comm, abs_mul, Nat.abs_cast] at h
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) q)
      (abs_roundingDirection_le_one (integerDirectionSpan old) v i), (he i).trans hε]
  exact (by exact_mod_cast habs : |z i| ≤ (q : ℤ) + 1).trans
    (by exact_mod_cast Nat.add_le_add_right hqle 1)

/-- Full correctness and bit-width bound of `roundWithSelection`. -/
theorem roundWithSelection_correct (hp : 0 < p) (hM : 0 < M) (v : Fin p → ℝ)
    (probe : List (Fin p → ℤ) → Option (Fin p → ℚ))
    (select : (Fin p → ℚ) → ℕ × (Fin p → ℤ))
    (hzero : ∀ old, probe old = none ↔ toLp 2 v ∈ integerDirectionSpan old)
    (hprobe : ∀ old u, probe old = some u → ∀ i,
      |roundingDirection (integerDirectionSpan old) v i - (u i : ℝ)| ≤
        1 / (2 : ℝ) ^ searchPrecision p M)
    (hsel : ∀ u, 0 < (select u).1 ∧ (select u).1 ≤ searchDenominator p M ^ (p + 1) ∧
      ∀ i, |((select u).1 : ℚ) * u i - (select u).2 i| ≤ 1 / (8 * (p : ℚ) * M)) :
    (∀ i, ((roundWithSelection M probe select i).natAbs).size ≤ radixWidth p M * p) ∧
    ∀ a : Fin p → ℤ, (∑ i, |a i|) ≤ (M : ℤ) →
      sign (dotProduct a (roundWithSelection M probe select)) =
        sign (dotProduct (realCoordinates a) v) := by
  let next := selectedDirection probe select
  let D := searchDenominator p M ^ (p + 1) + 1
  let B : ℤ := 2 ^ radixWidth p M
  obtain ⟨hlen, hz, hsign⟩ := directionLoop_correct next v M D
    (fun old h => (hzero old).mp (Option.map_eq_none_iff.mp h))
    (selectedDirection_correct hp hM v probe select hzero hprobe hsel)
  have hD : (D : ℤ) < B := by dsimp only [B, D]; exact_mod_cast (digit_bounds p M).1
  have hMD : (M : ℤ) * D < B := by dsimp only [B, D]; exact_mod_cast (digit_bounds p M).2
  refine ⟨fun i => Nat.size_le.mpr ?_, fun a ha =>
    (sign_dotProduct_radixVector (by omega) (by positivity) hMD _ hz a ha).trans (hsign a ha)⟩
  have h' : |roundWithSelection M probe select i| < (2 : ℤ) ^ (radixWidth p M * p) := by
    rw [pow_mul]
    exact (abs_radixVector_lt (by omega) _ (fun z hm j => (hz z hm j).trans_lt hD) i).trans_le
      (pow_le_pow_right₀ (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2)) hlen)
  exact_mod_cast (by simpa only [Int.natCast_natAbs, Nat.cast_pow, Nat.cast_ofNat] using h' :
    ((roundWithSelection M probe select i).natAbs : ℤ) < ((2 ^ (radixWidth p M * p) : ℕ) : ℤ))

/-- `rationalDirichlet (searchDenominator p M)` satisfies the selector contract. -/
theorem search_selector_correct (hp : 0 < p) (hM : 0 < M) (u : Fin p → ℚ) :
    let r := rationalDirichlet (searchDenominator p M) u
    0 < r.1 ∧ r.1 ≤ searchDenominator p M ^ (p + 1) ∧
      ∀ i, |(r.1 : ℚ) * u i - r.2 i| ≤ 1 / (8 * (p : ℚ) * M) := by
  obtain ⟨hq, hqle, hz⟩ := rationalDirichlet_correct (searchDenominator_pos p M) u
  refine ⟨hq, hqle.trans (Nat.pow_le_pow_right (searchDenominator_pos p M) (by omega)), fun i => ?_⟩
  exact (hz i).trans
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast searchDenominator_ge p M))

/-- `SignQueries` loop collecting ordered comparison directions via `residualTableMatrix`. -/
@[expose] def directionsQ (M : ℕ) (select : (Fin p → ℚ) → ℕ × (Fin p → ℤ)) :
    ℕ → List (Fin p → ℤ) → SignQueries p (List (Fin p → ℤ))
  | 0, _ => .done []
  | fuel + 1, old =>
    (probeRowsQ (residualTableMatrix old) (searchPrecision p M)).bind fun reply =>
      match reply with
      | none => .done []
      | some u =>
        let z := (select u).2
        (directionsQ M select fuel (z :: old)).bind fun zs => .done (z :: zs)

/-- Execution equivalence between `directionsQ` and `directionLoop`. -/
theorem run_directionsQ (M : ℕ) (select : (Fin p → ℚ) → ℕ × (Fin p → ℤ))
    (oracle : (Fin p → ℤ) → Bool) (fuel : ℕ) (old : List (Fin p → ℤ)) :
    SignQueries.run oracle (directionsQ M select fuel old) =
      directionLoop (selectedDirection (fun zs =>
        SignQueries.run oracle (probeRowsQ (rationalResidualMatrix zs) (searchPrecision p M)))
        select) fuel old := by
  induction fuel generalizing old with
  | zero => rfl
  | succ fuel ih =>
    simp only [directionsQ, residualTableMatrix_eq, SignQueries.run_bind, directionLoop,
      selectedDirection]
    cases h : SignQueries.run oracle
        (probeRowsQ (rationalResidualMatrix old) (searchPrecision p M)) with
    | none => rfl
    | some u => simp only [Option.map_some, SignQueries.run_bind, SignQueries.run, ih]

/-- Query count bound for `directionsQ`. -/
theorem cost_directionsQ (M : ℕ) (select : (Fin p → ℚ) → ℕ × (Fin p → ℤ))
    (oracle : (Fin p → ℤ) → Bool) (fuel : ℕ) (old : List (Fin p → ℤ)) :
    SignQueries.cost oracle (directionsQ M select fuel old) ≤
      fuel * (2 * p + 1 + p * searchPrecision p M) := by
  induction fuel generalizing old with
  | zero => simp [directionsQ, SignQueries.cost]
  | succ fuel ih =>
    rw [directionsQ, residualTableMatrix_eq, SignQueries.cost_bind, Nat.succ_mul]
    have hb := probeRowsQ_cost oracle (rationalResidualMatrix old) (searchPrecision p M)
    cases h : SignQueries.run oracle
        (probeRowsQ (rationalResidualMatrix old) (searchPrecision p M)) with
    | none => simp only [SignQueries.cost]; omega
    | some u =>
      have ht := ih ((select u).2 :: old)
      simp only [SignQueries.cost_bind, SignQueries.cost, Nat.add_zero]
      omega

/-- Parameterized sign-query rounding program using an arbitrary simultaneous approximator. -/
@[expose] def roundingProgramWith (M : ℕ) (select : (Fin p → ℚ) → ℕ × (Fin p → ℤ)) :
    SignQueries p (Fin p → ℤ) :=
  (directionsQ M select p []).bind fun zs => .done (radixVector ((2 : ℤ) ^ radixWidth p M) zs)

/-- Uniform query-count bound for `roundingProgramWith`. -/
theorem roundingProgramWith_cost (M : ℕ) (select : (Fin p → ℚ) → ℕ × (Fin p → ℤ))
    (oracle : (Fin p → ℤ) → Bool) :
    SignQueries.cost oracle (roundingProgramWith M select) ≤
      p * (2 * p + 1 + p * searchPrecision p M) := by
  simpa only [roundingProgramWith, SignQueries.cost_bind, SignQueries.cost, Nat.add_zero] using
    cost_directionsQ M select oracle p []

/-- Soundness of probing `rationalResidualMatrix old` at precision `searchPrecision p M`. -/
theorem residualProbe_correct {M : ℕ} (v : Fin p → ℝ) (oracle : (Fin p → ℤ) → Bool)
    (hOracle : ∀ c, oracle c = true ↔ 0 ≤ formValue c v) (old : List (Fin p → ℤ)) :
    let P := rationalResidualMatrix old
    let S := integerDirectionSpan old
    let probe := SignQueries.run oracle (probeRowsQ P (searchPrecision p M))
    (probe = none ↔ toLp 2 v ∈ S) ∧ ∀ u, probe = some u → ∀ i,
      |roundingDirection S v i - (u i : ℝ)| ≤ 1 / (2 : ℝ) ^ searchPrecision p M := by
  intro P S probe
  have he : (fun i => ∑ j, (P i j : ℝ) * v j) = (roundingResidual S v).ofLp :=
    congrArg WithLp.ofLp (rationalResidualMatrix_correct old v)
  refine ⟨?_, fun u hu i => by
    obtain rfl := probeRowsQ_some oracle P (searchPrecision p M) hu
    simpa only [roundingDirection, congrFun he i, he] using
      normalizedRowApprox_error oracle v hOracle P (searchPrecision p M) i⟩
  rw [← roundingResidual_eq_zero_iff,
    show probe = none ↔ _ from probeRowsQ_none_iff oracle v hOracle P _]
  exact ⟨fun hz => by ext i; exact (congrFun he i).symm.trans (hz i),
    fun hz i => (congrFun he i).trans (by simp [hz])⟩

/-- Full correctness and bit-width bound of `roundingProgramWith`. -/
theorem roundingProgramWith_correct {M : ℕ} (hp : 0 < p) (hM : 0 < M)
    (select : (Fin p → ℚ) → ℕ × (Fin p → ℤ))
    (hsel : ∀ u, 0 < (select u).1 ∧ (select u).1 ≤ searchDenominator p M ^ (p + 1) ∧
      ∀ i, |((select u).1 : ℚ) * u i - (select u).2 i| ≤ 1 / (8 * (p : ℚ) * M))
    (v : Fin p → ℝ) (oracle : (Fin p → ℤ) → Bool)
    (hOracle : ∀ c, oracle c = true ↔ 0 ≤ formValue c v) :
    let z := SignQueries.run oracle (roundingProgramWith M select)
    (∀ i, (z i).natAbs.size ≤ radixWidth p M * p) ∧
      ∀ a : Fin p → ℤ, (∑ i, |a i|) ≤ (M : ℤ) →
        sign (dotProduct a z) = sign (dotProduct (realCoordinates a) v) := by
  simp only [roundingProgramWith, SignQueries.run_bind, SignQueries.run, run_directionsQ]
  exact roundWithSelection_correct hp hM v _ select
    (fun old => (residualProbe_correct (M := M) v oracle hOracle old).1)
    (fun old => (residualProbe_correct (M := M) v oracle hOracle old).2) hsel

/-- Reference sign-only rounding program using `rationalDirichlet`. -/
@[expose] def oracleRoundingProgram (p M : ℕ) : SignQueries p (Fin p → ℤ) :=
  roundingProgramWith M (rationalDirichlet (searchDenominator p M))

/-- Soundness, query count, and output bit-width of `oracleRoundingProgram`. -/
theorem oracleRoundingProgram_correct {M : ℕ} (hp : 0 < p) (hM : 0 < M)
    (v : Fin p → ℝ) (oracle : (Fin p → ℤ) → SignType)
    (hOracle : ∀ c, oracle c = sign (dotProduct (realCoordinates c) v)) :
    let reply := fun c => decide (0 ≤ oracle c)
    let z := SignQueries.run reply (oracleRoundingProgram p M)
    SignQueries.cost reply (oracleRoundingProgram p M) ≤
      p * (2 * p + 1 + p * searchPrecision p M) ∧
    (∀ i, (z i).natAbs.size ≤ radixWidth p M * p) ∧
      ∀ a : Fin p → ℤ, (∑ i, |a i|) ≤ (M : ℤ) →
        sign (dotProduct a z) = sign (dotProduct (realCoordinates a) v) := by
  intro reply z
  refine ⟨roundingProgramWith_cost _ _ _, roundingProgramWith_correct hp hM _
    (search_selector_correct hp hM) v reply fun c => ?_⟩
  simp only [reply, decide_eq_true_eq, hOracle, sign_nonneg_iff]
  rfl

end RoundingOracleProgram

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial
