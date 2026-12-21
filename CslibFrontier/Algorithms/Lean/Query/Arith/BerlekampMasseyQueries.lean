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
import CslibFrontier.Foundations.Data.Code.BerlekampMasseyCyclicBCHAndForneyDecoding.CyclicCodes
import Mathlib.Algebra.Polynomial.OfFn

/-!
# Field queries for polynomial Berlekamp–Massey synthesis

We count addition, subtraction, multiplication and inversion calls to the honest
`FieldQuery` oracle. The input polynomial is given by coefficients. Equality tests,
indexing, copying coefficients and integer arithmetic are free in this model.
The noncomputable program models field queries only. It gives no machine-time bound.

## Main results

* `eval_synthesizeQuery` returns the pair computed by [Roth2006], Figure 6.5 on p. 200.
* `count_synthesizeQuery_le` bounds the queries by 17 times the prefix length times
  the minimum order. This constant is original.
-/

public section

namespace Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair

open Polynomial Cslib.Query Cslib.Query.FieldQuery

variable {F : Type} [Field F] [DecidableEq F]

private noncomputable def discrepancyQuery (p b : F[X]) (i : ℕ) :
    FreeM (FieldQuery F) F :=
  ofArith (schoolbookDot (p.natDegree + 1) (fun j => p.coeff j) (fun j => b.coeff (i - j)))

omit [DecidableEq F] in
private theorem eval_discrepancyQuery (p b : F[X]) (i : ℕ) (h : p.natDegree ≤ i) :
    (discrepancyQuery p b i).eval honest = (p * b).coeff i := by
  rw [discrepancyQuery, ofArith, FreeM.eval_liftM, eval_schoolbookDot _ (fun _ _ => rfl)
    (fun _ _ => rfl), poly_coeff_mul_eq_sum_range,
    ← Finset.sum_range (fun j => p.coeff j * b.coeff (i - j))]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h)) fun j _ hj => ?_
  rw [Finset.mem_range] at hj
  rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

omit [DecidableEq F] in
private theorem count_discrepancyQuery (p b : F[X]) (i : ℕ) :
    (discrepancyQuery p b i).countQueries honest = 2 * p.natDegree + 1 := by
  rw [discrepancyQuery, ofArith, FreeM.countQueries, FreeM.cost_liftM]
  convert cost_schoolbookDot (S := F) ArithQuery.honest 1 1 (p.natDegree + 1)
    (fun j => p.coeff j) (fun j => b.coeff (i - j)) using 1
  · congr 1
    all_goals funext ι q
    all_goals cases q <;> rfl
  · omega

private noncomputable def shiftCoeffs (p : F[X]) : F[X] :=
  ofFn (p.natDegree + 2) (Fin.cases 0 fun j => p.coeff j)

private theorem shiftCoeffs_eq (p : F[X]) : shiftCoeffs p = X * p := by
  ext j
  rcases j with _ | j
  · simp [shiftCoeffs]
  rw [coeff_X_mul]
  by_cases hj : j < p.natDegree + 1
  · rw [shiftCoeffs, ofFn_coeff_eq_val_of_lt _ (Nat.succ_lt_succ hj)]
    exact Fin.cases_succ ⟨j, hj⟩
  rw [shiftCoeffs, ofFn_coeff_eq_zero_of_ge _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

private noncomputable def combineQuery (p q : F[X]) (d : F) (n : ℕ) :
    FreeM (FieldQuery F) F[X] := do
  let v ← FreeM.tabulate (n + 1) fun j => do
    doSub (p.coeff j) (← doMul d (q.coeff j))
  return ofFn (n + 1) v

private theorem eval_combineQuery (p q : F[X]) (d : F) (n : ℕ)
    (h : (p - C d * q).natDegree ≤ n) :
    (combineQuery p q d n).eval honest = p - C d * q := by
  rw [combineQuery, FreeM.eval_bind, FreeM.eval_tabulate, FreeM.eval_pure]
  apply Eq.trans _ (ofFn_comp_toFn_eq_id_of_natDegree_lt (Nat.lt_succ_of_le h))
  congr 1
  funext j
  simp [honest, toFn]

private noncomputable def scaleQuery (p : F[X]) (d : F) : FreeM (FieldQuery F) F[X] := do
  let v ← FreeM.tabulate (p.natDegree + 1) fun j => doMul d (p.coeff j)
  return shiftCoeffs (ofFn (p.natDegree + 1) v)

private theorem eval_scaleQuery (p : F[X]) (d : F) :
    (scaleQuery p d).eval honest = X * (C d * p) := by
  rw [scaleQuery, FreeM.eval_bind, FreeM.eval_tabulate, FreeM.eval_pure, shiftCoeffs_eq]
  congr 1
  apply Eq.trans _ (ofFn_comp_toFn_eq_id_of_natDegree_lt
    (Nat.lt_succ_of_le (natDegree_C_mul_le d p)))
  congr 1
  funext j
  simp [honest, toFn]

-- Read the order without multiplying polynomials.
private noncomputable def orderFromDegrees (P : RecurrencePair F) : ℕ :=
  max P.σ.natDegree (if P.ω = 0 then 0 else P.ω.natDegree + 1)

private theorem orderFromDegrees_eq (P : RecurrencePair F) :
    orderFromDegrees P = P.order := by
  by_cases h : P.ω = 0
  · simp [orderFromDegrees, order, h]
  simp [orderFromDegrees, order, h, natDegree_X_mul h]

private noncomputable def backupQuery (P Q : RecurrencePair F) (i u : ℕ) (d : F) :
    FreeM (FieldQuery F) (RecurrencePair F) := do
  if d ≠ 0 ∧ 2 * u ≤ i then
    let c ← doInv d
    return ⟨← scaleQuery P.σ c, ← scaleQuery P.ω c⟩
  else
    return ⟨shiftCoeffs Q.σ, shiftCoeffs Q.ω⟩

private theorem eval_backupQuery (P Q : RecurrencePair F) (i u : ℕ) (d : F) :
    (backupQuery P Q i u d).eval honest =
      if d ≠ 0 ∧ 2 * u ≤ i then P.shift d⁻¹ else Q.shift 1 := by
  unfold backupQuery
  split <;> simp [honest, eval_scaleQuery, shift, shiftCoeffs_eq]

/-- Query program for one iteration of [Roth2006], Figure 6.5. Compute the discrepancy,
then use the length update to tabulate exactly the required coefficient range. -/
noncomputable def stepQuery (b : F[X]) (i : ℕ) (st : State F) :
    FreeM (FieldQuery F) (State F) := do
  let d ← discrepancyQuery st.current.σ b i
  let u := orderFromDegrees st.current
  let v := if d = 0 then u else max u (i + 1 - u)
  let σ ← combineQuery st.current.σ st.backup.σ d v
  let ω ← combineQuery st.current.ω st.backup.ω d v
  let backup ← backupQuery st.current st.backup i u d
  return ⟨⟨σ, ω⟩, backup⟩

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

/-- On the honest path the queried step reconstructs both pairs of the polynomial state. -/
theorem eval_stepQuery (b : F[X]) (i : ℕ) :
    (stepQuery b i (run b i)).eval honest = run b (i + 1) := by
  have h := (degree_bounds (run b i).current).1.trans (order_le b i)
  simp only [stepQuery, FreeM.eval_bind, FreeM.eval_pure, orderFromDegrees_eq, eval_backupQuery,
    eval_discrepancyQuery _ _ _ h, ← run_order_succ b i]
  obtain ⟨hs, hw⟩ := degree_bounds (run b (i + 1)).current
  rw [eval_combineQuery _ _ _ _ hs, eval_combineQuery _ _ _ _ hw, run]
  rfl

private theorem count_combineQuery (p q : F[X]) (d : F) (n : ℕ) :
    (combineQuery p q d n).countQueries honest = (n + 1) * 2 := by
  simp [combineQuery, FreeM.countQueries, FreeM.cost_tabulate]

private theorem count_scaleQuery (p : F[X]) (d : F) :
    (scaleQuery p d).countQueries honest = p.natDegree + 1 := by
  simp [scaleQuery, FreeM.countQueries, FreeM.cost_tabulate]

private theorem count_backupQuery_le (P Q : RecurrencePair F) (i u : ℕ) (d : F) :
    (backupQuery P Q i u d).countQueries honest ≤ 2 * P.order + 3 := by
  unfold backupQuery
  split
  · simp only [FreeM.countQueries_bind, FreeM.countQueries_lift, FreeM.countQueries_pure,
      count_scaleQuery]
    have := degree_bounds P
    omega
  · simp

private theorem order_le_succ (b : F[X]) (i : ℕ) :
    (run b i).current.order ≤ (run b (i + 1)).current.order := by
  rw [run_order_succ]
  split <;> omega

/-- One step uses at most `8 * (Uᵢ₊₁ + 1)` field operations, counting each inversion once. -/
theorem count_stepQuery_le (b : F[X]) (i : ℕ) :
    (stepQuery b i (run b i)).countQueries honest ≤ 8 * ((run b (i + 1)).current.order + 1) := by
  have hd := (degree_bounds (run b i).current).1
  simp only [stepQuery, FreeM.countQueries_bind, FreeM.countQueries_pure, orderFromDegrees_eq,
    count_discrepancyQuery, eval_discrepancyQuery _ _ _ (hd.trans (order_le b i)),
    count_combineQuery, ← run_order_succ b i]
  have := count_backupQuery_le (run b i).current (run b i).backup i (run b i).current.order
    (((run b i).current.σ * b).coeff i)
  have hmono := order_le_succ b i
  omega

/-- Synthesize a polynomial recurrence by field queries. Initialization queries `0 - 1`
for the constant coefficient of the initial shifted comparison evaluator. -/
noncomputable def runQuery (b : F[X]) : ℕ → FreeM (FieldQuery F) (State F)
  | 0 => do
    let d ← doSub (0 : F) 1
    return ⟨⟨1, 0⟩, ⟨0, C d⟩⟩
  | i + 1 => do
    let st ← runQuery b i
    stepQuery b i st

/-- The query program and polynomial recurrence agree after every prefix. -/
theorem eval_runQuery (b : F[X]) (n : ℕ) :
    (runQuery b n).eval honest = run b n := by
  induction n with
  | zero => simp [runQuery, honest, run]
  | succ n ih => rw [runQuery, FreeM.eval_bind, ih, eval_stepQuery]

/-- The entire synthesis uses at most `8 N (U_N + 1) + 1` field operations. -/
theorem count_runQuery_le (b : F[X]) (n : ℕ) :
    (runQuery b n).countQueries honest ≤ 8 * n * ((run b n).current.order + 1) + 1 := by
  induction n with
  | zero => simp [runQuery]
  | succ n ih =>
    rw [runQuery, FreeM.countQueries_bind, eval_runQuery, Nat.mul_succ 8 n, Nat.add_mul]
    have hmono := Nat.mul_le_mul_left (8 * n) (Nat.add_le_add_right (order_le_succ b n) 1)
    have := count_stepQuery_le b n
    omega

/-- Synthesize the polynomial pair, returning the initial pair directly for an all-zero
prefix. The zero tests use no field arithmetic. -/
noncomputable def synthesizeQuery (b : F[X]) (n : ℕ) :
    FreeM (FieldQuery F) (RecurrencePair F) :=
  if ∀ j : Fin n, b.coeff j = 0 then pure ⟨1, 0⟩ else State.current <$> runQuery b n

private theorem current_of_zero (b : F[X]) (n : ℕ) (h : ∀ j : Fin n, b.coeff j = 0) :
    (run b n).current = ⟨1, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn : b.coeff n = 0 := h ⟨n, by omega⟩
    simp [run, ih (fun j => h j.castSucc), hn, update]

/-- The zero-prefix shortcut preserves the exact output of the polynomial algorithm. -/
theorem eval_synthesizeQuery (b : F[X]) (n : ℕ) :
    (synthesizeQuery b n).eval honest = (run b n).current := by
  unfold synthesizeQuery
  split
  next h => exact (current_of_zero b n h).symm
  next => rw [FreeM.eval_map, eval_runQuery]

/-- Original bound of `17 N U_N` field queries, including zero queries for order zero. -/
theorem count_synthesizeQuery_le (b : F[X]) (n : ℕ) :
    (synthesizeQuery b n).countQueries honest ≤ 17 * n * (run b n).current.order := by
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

end Cslib.Code.BerlekampMasseyBCHForney.RecurrencePair
