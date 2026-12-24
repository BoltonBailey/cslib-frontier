/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.PolynomialRecurrence
public import CslibFrontier.Algorithms.Lean.Query.Arith.BulkOps
import CslibFrontier.Algorithms.Lean.Query.Arith.MatMul
import CslibFrontier.Algorithms.Lean.Query.FreeM.LiftM
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
import CslibFrontier.Foundations.Data.Fin.ZeroPad

/-!
# Field queries for polynomial Berlekamp–Massey synthesis

We count addition, subtraction, multiplication and inversion calls to the honest
`FieldQuery` oracle. The input polynomial is given by raw coefficient arrays `ℕ → F`.
The query programs use only `[Zero F]`, `[One F]`, and `[DecidableEq F]`, routing all
field arithmetic through `FieldQuery`. Equality tests, degree scans, indexing, copying
coefficients and integer arithmetic are free in this model. The program models field
queries only and gives no machine-time bound.

## Main definitions

* `CoeffPair`: raw coefficient-array representation of a recurrence pair.
* `synthesizeQuery`: computable `FieldQuery` program for [Roth2006], Figure 6.5,
  parameterized without `[Field F]`.

## Main results

* `eval_synthesizeQuery` returns the coefficient arrays of the pair computed by
  [Roth2006], Figure 6.5 on p. 200.
* `count_synthesizeQuery_le` bounds the queries by 17 times the prefix length times
  the minimum order. This constant is original.
-/

public section

namespace Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair

open Polynomial Cslib.Query Cslib.Query.FieldQuery
open Cslib.ForMathlib.Fin (zeroPadNat zeroPadNat_of_not_lt)
open Cslib.ForMathlib.Polynomial (findGreatest_coeff_ne_zero)

/-- A candidate recurrence represented by raw coefficient arrays in ascending order. -/
@[ext] structure CoeffPair (F : Type) where
  /-- Coefficients of the connection polynomial. -/
  σ : ℕ → F
  /-- Coefficients of the evaluator polynomial. -/
  ω : ℕ → F

/-- Internal state holding the current recurrence and shifted comparison pair as raw
coefficient arrays. Maintained by `runQuery` so that after prefix `i`, both polynomials in
`current` have degree at most `i`. -/
private structure CoeffState (F : Type) where
  /-- Current recurrence pair `(σᵢ, ωᵢ)`. -/
  current : CoeffPair F
  /-- Saved comparison pair. -/
  backup : CoeffPair F

section QueryPrograms

variable {F : Type}

private def discrepancyQuery [Zero F] (p b : ℕ → F) (d i : ℕ) :
    FreeM (FieldQuery F) F :=
  ofArith (schoolbookDot (d + 1) (fun j => p j) (fun j => b (i - j)))

private def shiftCoeffs [Zero F] (p : ℕ → F) : ℕ → F
  | 0 => 0
  | j + 1 => p j

private def combineQuery [Zero F] (p q : ℕ → F) (d : F) (n : ℕ) :
    FreeM (FieldQuery F) (ℕ → F) := do
  let v ← FreeM.tabulate (n + 1) fun j => do
    doSub (p j) (← doMul d (q j))
  return zeroPadNat v

private def scaleQuery [Zero F] (p : ℕ → F) (deg : ℕ) (d : F) :
    FreeM (FieldQuery F) (ℕ → F) := do
  let v ← FreeM.tabulate (deg + 1) fun j => doMul d (p j)
  return shiftCoeffs (zeroPadNat v)

private def backupQuery [Zero F] [DecidableEq F] (P Q : CoeffPair F) (i u dσ dω : ℕ) (d : F) :
    FreeM (FieldQuery F) (CoeffPair F) := do
  if d ≠ 0 ∧ 2 * u ≤ i then
    let c ← doInv d
    return ⟨← scaleQuery P.σ dσ c, ← scaleQuery P.ω dω c⟩
  else
    return ⟨shiftCoeffs Q.σ, shiftCoeffs Q.ω⟩

/-- Internal query program for one iteration of [Roth2006], Figure 6.5. Assumes `st` is the
prefix-`i` state reached by `runQuery` (both `st.current.σ` and `st.current.ω` have degree at
most `i`, matching the scan bound `i` and truncation to the updated order; see
`eval_runQuery`). -/
private def stepQuery [Zero F] [DecidableEq F] (b : ℕ → F) (i : ℕ) (st : CoeffState F) :
    FreeM (FieldQuery F) (CoeffState F) := do
  let dσ := Nat.findGreatest (fun j => st.current.σ j ≠ 0) i
  let dω := Nat.findGreatest (fun j => st.current.ω j ≠ 0) i
  let d ← discrepancyQuery st.current.σ b dσ i
  let u := max dσ (if st.current.ω dω = 0 then 0 else dω + 1)
  let v := if d = 0 then u else max u (i + 1 - u)
  let σ ← combineQuery st.current.σ st.backup.σ d v
  let ω ← combineQuery st.current.ω st.backup.ω d v
  let backup ← backupQuery st.current st.backup i u dσ dω d
  return ⟨⟨σ, ω⟩, backup⟩

/-- Internal synthesis loop by field queries. Initialization queries `0 - 1` for the constant
coefficient of the initial shifted comparison evaluator. -/
private def runQuery [Zero F] [One F] [DecidableEq F] (b : ℕ → F) :
    ℕ → FreeM (FieldQuery F) (CoeffState F)
  | 0 => do
    let d ← doSub (0 : F) 1
    return ⟨⟨fun j => if j = 0 then 1 else 0, fun _ => 0⟩,
      ⟨fun _ => 0, fun j => if j = 0 then d else 0⟩⟩
  | i + 1 => do
    let st ← runQuery b i
    stepQuery b i st

/-- Synthesize the polynomial pair, returning the initial pair directly for an all-zero
prefix. The zero tests use no field arithmetic. -/
@[nospecialize, noinline] def synthesizeQuery [Zero F] [One F] [DecidableEq F] (b : ℕ → F) (n : ℕ) :
    FreeM (FieldQuery F) (CoeffPair F) :=
  if ∀ j : Fin n, b j = 0 then
    pure ⟨fun j => if j = 0 then 1 else 0, fun _ => 0⟩
  else CoeffState.current <$> runQuery b n

end QueryPrograms

section Correctness

variable {F : Type} [Field F] [DecidableEq F]

private abbrev coeffPair (P : RecurrencePair F) : CoeffPair F :=
  ⟨P.σ.coeff, P.ω.coeff⟩

private abbrev coeffState (st : State F) : CoeffState F :=
  ⟨coeffPair st.current, coeffPair st.backup⟩

omit [DecidableEq F] in
private theorem eval_discrepancyQuery (p b : F[X]) (i : ℕ) (h : p.natDegree ≤ i) :
    (discrepancyQuery p.coeff b.coeff p.natDegree i).eval honest = (p * b).coeff i := by
  rw [discrepancyQuery, ofArith, FreeM.eval_liftM, eval_schoolbookDot _ (fun _ _ => rfl)
    (fun _ _ => rfl), poly_coeff_mul_eq_sum_range,
    ← Finset.sum_range (fun j => p.coeff j * b.coeff (i - j))]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun j _ hj => ?_
  rw [Finset.mem_range] at hj
  rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

omit [DecidableEq F] in
private theorem count_discrepancyQuery (p b : ℕ → F) (d i : ℕ) :
    (discrepancyQuery p b d i).countQueries honest = 2 * d + 1 := by
  rw [discrepancyQuery, ofArith, FreeM.countQueries, FreeM.cost_liftM]
  convert cost_schoolbookDot (S := F) ArithQuery.honest 1 1 (d + 1)
    (fun j => p j) (fun j => b (i - j)) using 1
  · congr 1
    all_goals funext ι q
    all_goals cases q <;> rfl
  · omega

omit [DecidableEq F] in
private theorem shiftCoeffs_eq (p : F[X]) : shiftCoeffs p.coeff = (X * p).coeff := by
  funext j
  rcases j with _ | j
  · simp [shiftCoeffs]
  · simp [shiftCoeffs, coeff_X_mul]

omit [DecidableEq F] in
private theorem eval_combineQuery (p q : F[X]) (d : F) (n : ℕ)
    (h : (p - C d * q).natDegree ≤ n) :
    (combineQuery p.coeff q.coeff d n).eval honest = (p - C d * q).coeff := by
  rw [combineQuery, FreeM.eval_bind, FreeM.eval_tabulate, FreeM.eval_pure]
  funext j
  by_cases hj : j < n + 1
  · simp [hj, honest]
  · rw [zeroPadNat_of_not_lt _ hj]
    exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

omit [DecidableEq F] in
private theorem eval_scaleQuery (p : F[X]) (d : F) :
    (scaleQuery p.coeff p.natDegree d).eval honest = (X * (C d * p)).coeff := by
  rw [scaleQuery, FreeM.eval_bind, FreeM.eval_tabulate, FreeM.eval_pure, ← shiftCoeffs_eq]
  congr 1
  funext j
  by_cases hj : j < p.natDegree + 1
  · simp [hj, honest]
  · rw [zeroPadNat_of_not_lt _ hj]
    exact (coeff_eq_zero_of_natDegree_lt
      (lt_of_le_of_lt (natDegree_C_mul_le d p) (by omega))).symm

private theorem order_eq_from_coeffs (P : RecurrencePair F) :
    max P.σ.natDegree (if P.ω.coeff P.ω.natDegree = 0 then 0 else P.ω.natDegree + 1) =
      P.order := by
  by_cases h : P.ω = 0
  · simp [order, h]
  · simp [order, h, natDegree_X_mul h]

private theorem eval_backupQuery (P Q : RecurrencePair F) (i u : ℕ) (d : F) :
    (backupQuery (coeffPair P) (coeffPair Q) i u P.σ.natDegree P.ω.natDegree d).eval honest =
      coeffPair (if d ≠ 0 ∧ 2 * u ≤ i then P.shift d⁻¹ else Q.shift 1) := by
  unfold backupQuery
  split <;> simp [coeffPair, honest, eval_scaleQuery, shift, shiftCoeffs_eq]

omit [DecidableEq F] in
private theorem degree_bounds (P : RecurrencePair F) :
    P.σ.natDegree ≤ P.order ∧ P.ω.natDegree ≤ P.order := by
  refine ⟨le_max_left _ _, le_trans ?_ (le_max_right _ _)⟩
  by_cases h : P.ω = 0
  · simp [h]
  rw [natDegree_X_mul h]
  omega

private theorem order_le (b : F[X]) (i : ℕ) : (run b i).current.order ≤ i := by
  rw [(run_isMinimal b i).order_eq_length]
  exact (berlekampMasseyLFSR_generates_and_minimal _ _).1

omit [DecidableEq F] in
private theorem count_combineQuery (p q : ℕ → F) (d : F) (n : ℕ) :
    (combineQuery p q d n).countQueries honest = (n + 1) * 2 := by
  simp [combineQuery, FreeM.countQueries, FreeM.cost_tabulate]

omit [DecidableEq F] in
private theorem count_scaleQuery (p : ℕ → F) (deg : ℕ) (d : F) :
    (scaleQuery p deg d).countQueries honest = deg + 1 := by
  simp [scaleQuery, FreeM.countQueries, FreeM.cost_tabulate]

private theorem count_backupQuery_le (P Q : RecurrencePair F) (i u : ℕ) (d : F) :
    (backupQuery (coeffPair P) (coeffPair Q) i u P.σ.natDegree P.ω.natDegree d).countQueries
      honest ≤ 2 * P.order + 3 := by
  unfold backupQuery
  split
  · simp only [FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.countQueries_pure,
      count_scaleQuery]
    have := degree_bounds P
    omega
  · simp

/-- The internal query loop and polynomial recurrence agree after every prefix. -/
private theorem eval_runQuery (b : F[X]) (n : ℕ) :
    (runQuery b.coeff n).eval honest = coeffState (run b n) := by
  induction n with
  | zero =>
    simp only [runQuery, doSub, FreeM.eval_bind, FreeM.eval_lift, FreeM.eval_pure, honest,
      zero_sub, run, coeffState, coeffPair]
    congr 1 <;> ext j
    · simp [coeff_one]
    · simp
    · simp
    · simp only [coeff_neg, coeff_one]
      split_ifs <;> simp
  | succ n ih =>
    rw [runQuery, FreeM.eval_bind, ih]
    have hd := degree_bounds (run b n).current
    have ho := order_le b n
    have hσ : (run b n).current.σ.natDegree ≤ n := hd.1.trans ho
    have hω : (run b n).current.ω.natDegree ≤ n := hd.2.trans ho
    simp only [stepQuery, coeffState, coeffPair, findGreatest_coeff_ne_zero hσ,
      findGreatest_coeff_ne_zero hω, FreeM.eval_bind, FreeM.eval_pure, order_eq_from_coeffs,
      eval_discrepancyQuery _ _ _ hσ, ← run_order_succ b n]
    have hbk := eval_backupQuery (run b n).current (run b n).backup n (run b n).current.order
      (((run b n).current.σ * b).coeff n)
    obtain ⟨hs, hw⟩ := degree_bounds (run b (n + 1)).current
    rw [eval_combineQuery _ _ _ _ hs, eval_combineQuery _ _ _ _ hw]
    simpa only [coeffPair, run, update] using congrArg (CoeffState.mk _) hbk

/-- The internal synthesis loop uses at most `8 N (U_N + 1) + 1` field operations. -/
private theorem count_runQuery_le (b : F[X]) (n : ℕ) :
    (runQuery b.coeff n).countQueries honest ≤ 8 * n * ((run b n).current.order + 1) + 1 := by
  induction n with
  | zero => simp [runQuery]
  | succ n ih =>
    rw [runQuery, FreeM.countQueries_bind, eval_runQuery, Nat.mul_succ 8 n, Nat.add_mul]
    have hd := degree_bounds (run b n).current
    have ho := order_le b n
    have hσ : (run b n).current.σ.natDegree ≤ n := hd.1.trans ho
    have hω : (run b n).current.ω.natDegree ≤ n := hd.2.trans ho
    simp only [stepQuery, coeffPair, findGreatest_coeff_ne_zero hσ,
      findGreatest_coeff_ne_zero hω, FreeM.countQueries_bind, FreeM.countQueries_pure,
      order_eq_from_coeffs, count_discrepancyQuery, eval_discrepancyQuery _ _ _ hσ,
      count_combineQuery, ← run_order_succ b n]
    have hbk := count_backupQuery_le (run b n).current (run b n).backup n
      (run b n).current.order (((run b n).current.σ * b).coeff n)
    dsimp only [coeffPair] at hbk
    have hmono : (run b n).current.order ≤ (run b (n + 1)).current.order := by
      rw [run_order_succ]
      split <;> omega
    have hmul := Nat.mul_le_mul_left (8 * n) (Nat.add_le_add_right hmono 1)
    omega

private theorem current_of_zero (b : F[X]) (n : ℕ) (h : ∀ j : Fin n, b.coeff j = 0) :
    (run b n).current = ⟨1, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : b.coeff n = 0 := h ⟨n, by omega⟩
    simp [run, ih (fun j => h j.castSucc), hn, update]

/-- The zero-prefix shortcut preserves the exact output of the polynomial algorithm. -/
theorem eval_synthesizeQuery (b : F[X]) (n : ℕ) :
    (synthesizeQuery b.coeff n).eval honest =
      ⟨(run b n).current.σ.coeff, (run b n).current.ω.coeff⟩ := by
  unfold synthesizeQuery
  split
  next h =>
    rw [FreeM.eval_pure, current_of_zero b n h]
    ext j <;> simp [coeff_one]
  next => rw [FreeM.eval_map, eval_runQuery]

/-- Original bound of `17 N U_N` field queries, including zero queries for order zero. -/
theorem count_synthesizeQuery_le (b : F[X]) (n : ℕ) :
    (synthesizeQuery b.coeff n).countQueries honest ≤ 17 * n * (run b n).current.order := by
  unfold synthesizeQuery
  split
  · simp
  next h =>
    rw [FreeM.countQueries_map]
    have hn : 0 < n := by
      by_contra! h0
      exact h fun j => (Nat.not_lt_zero _ (j.isLt.trans_le h0)).elim
    have hu : 0 < (run b n).current.order := by
      by_contra! h0
      obtain ⟨hs, hw⟩ := max_le_iff.mp h0
      obtain ⟨hc, hd⟩ := (run_isMinimal b n).1
      have he := eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hs)
      have hz : (run b n).current.ω = 0 := by
        by_contra he'
        rw [natDegree_X_mul he'] at hw
        omega
      rw [he, hc, map_one, one_mul, hz, sub_zero] at hd
      exact h fun j => X_pow_dvd_iff.mp hd j j.isLt
    apply (count_runQuery_le b n).trans
    have hnle := Nat.mul_le_mul_left n hu
    rw [Nat.mul_one] at hnle
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
    omega

end Correctness

end Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair
