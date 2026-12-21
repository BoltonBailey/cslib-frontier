/-
Copyright (c) 2026 Sam McGuire, Samuel Schlesinger, Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sam McGuire, Samuel Schlesinger, Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Query.Arith.EuclidDivRow
public import CslibFrontier.Foundations.Algebra.Polynomial.Euclid
public import CslibFrontier.Init
import CslibFrontier.Foundations.Algebra.Polynomial.Degree

/-!
# Field queries for the Euclidean key equation solver

## Main definitions

* `Cslib.Query.euclidKeyEquation` runs the extended Euclidean algorithm on `X ^ r`
  and the syndrome polynomial, keeping just the remainder and the coefficient of the
  syndrome. Each division updates both arrays with the same quotient coefficients.

## Main results

* `Cslib.Query.euclidKeyEquation_spec` identifies the two outputs at the first remainder
  of degree strictly below `⌈r / 2⌉`. The original query bound counts field operations
  at unit cost. Zero tests, indexing and loop control are free.

## References

* [Roth2006], §6.6, Figure 6.2, Step 2, p. 195. Here `r = d - 1`, and the outputs
  `companion` and `remainder` are the unnormalized `tₕ` and `rₕ`.
-/

public section

namespace Cslib.Query

open FieldQuery Polynomial PolynomialEuclid
open Cslib.ForMathlib.Polynomial (findGreatest_coeff_ne_zero)

variable {F : Type}

private def euclidLoop [Zero F] [DecidableEq F] (r k fuel deg : ℕ)
    (prev cur : EuclidDivRow F) : FreeM (FieldQuery F) (EuclidDivRow F) :=
  match fuel with
  | 0 => pure cur
  | fuel + 1 =>
    let m := Nat.findGreatest (fun i => cur.remainder i ≠ 0) r
    if m < k ∨ cur.remainder m = 0 then pure cur
    else do
      let next ← euclidDivRow (r + 1) (deg - m + 1) m
        prev.remainder cur.remainder prev.companion cur.companion
      euclidLoop r k fuel m cur next

/-- Run the Euclidean key equation solver with `r` parity checks and syndrome
coefficients `s` in ascending order, padded with zeros from position `r` on. -/
def euclidKeyEquation [Zero F] [One F] [DecidableEq F] (r : ℕ) (s : ℕ → F) :
    FreeM (FieldQuery F) (EuclidDivRow F) :=
  euclidLoop r ((r + 1) / 2) (r + 1) r
    ⟨fun i => if i = r then 1 else 0, fun _ => 0⟩
    ⟨s, fun i => if i = 0 then 1 else 0⟩

variable [Field F]

private abbrev coeffRow (p : Row F) : EuclidDivRow F :=
  ⟨p.r.coeff, p.t.coeff⟩

private theorem division_step {a b : F[X]} {i : ℕ} (hab : b.degree < a.degree)
    (hc : (row a b (i + 1)).r ≠ 0)
    (hlt : (row a b (i + 1)).r.degree < (row a b i).r.degree) :
    let p := row a b i
    let c := row a b (i + 1)
    (euclidDivRow (a.natDegree + 1) (p.r.natDegree - c.r.natDegree + 1)
      c.r.natDegree p.r.coeff c.r.coeff p.t.coeff c.t.coeff).eval honest =
      coeffRow (row a b (i + 2)) ∧
    (row a b (i + 2)).r.degree < c.r.degree := by
  have hp := ne_zero_of_degree_gt hlt
  have hsize := degree_drop hab hp
  have hlt' := natDegree_lt_natDegree hc hlt
  have he := (degree_identity hab hc).1
  have ht' : (row a b (i + 2)).t.degree < ↑(a.natDegree + 1) := by
    have hle := zero_le_degree_iff.mpr hc
    exact ((le_add_of_nonneg_right hle).trans_eq he).trans_lt
      (degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self _)))
  dsimp only
  rw [row] at ht' ⊢
  simp only [ite_eq_right hc, coeffRow] at ht' ⊢
  refine ⟨eval_euclidDivRow _ _ _ _ hc ?_ (by omega) ht', degree_mod_lt _ hc⟩
  rw [degree_eq_natDegree hp, Nat.cast_lt]
  omega

private theorem below_iff (p : F[X]) (k : ℕ) :
    p.natDegree < k ∨ p.coeff p.natDegree = 0 ↔ p.degree < ↑k := by
  by_cases h : p = 0
  · simp [h]
  · simp [coeff_natDegree, h, natDegree_lt_iff_degree_lt h]

variable [DecidableEq F]

private theorem euclidLoop_spec {a b : F[X]} {i k fuel : ℕ} (hab : b.degree < a.degree)
    (hk : k ≤ a.natDegree) (hf : fuel + i = a.natDegree + 1)
    (hp : ↑k ≤ (row a b i).r.degree)
    (hlt : (row a b (i + 1)).r.degree < (row a b i).r.degree) :
    let prog := euclidLoop a.natDegree k fuel (row a b i).r.natDegree
      (coeffRow (row a b i)) (coeffRow (row a b (i + 1)))
    let out := row a b (stopIndex a b k + 1)
    let past := ∑ j ∈ Finset.range i,
      ((row a b j).r.natDegree - (row a b (j + 1)).r.natDegree + 1)
    prog.eval honest = coeffRow out ∧
      past * (4 * (a.natDegree + 1) + 2) + prog.cost honest (fun _ => (1 : ℕ)) ≤
        2 * out.t.natDegree * (4 * (a.natDegree + 1) + 2) := by
  induction fuel generalizing i with
  | zero =>
    have := degree_drop hab (ne_zero_of_degree_gt hlt)
    omega
  | succ fuel ih =>
    have hprev := ne_zero_of_degree_gt hlt
    have hsize := degree_drop hab hprev
    have hc := (natDegree_le_natDegree hlt.le).trans (Nat.le_of_add_right_le hsize)
    dsimp only
    rw [euclidLoop]
    simp only [coeffRow, findGreatest_coeff_ne_zero hc, below_iff]
    split
    · rename_i h
      have hi := (existsUnique_crossing hab hk).unique (stopIndex_spec hab hk) ⟨h, hp⟩
      rw [hi, FreeM.eval_pure, FreeM.cost_pure, add_zero]
      exact ⟨rfl, Nat.mul_le_mul_right _ (sum_degree_drop_le hab hprev)⟩
    · rename_i h
      have hge := le_of_not_gt h
      obtain ⟨he, hd⟩ := division_step hab (ne_zero_of_coe_le_degree hge) hlt
      have hs := ih (i := i + 1) (by omega) hge hd
      dsimp only at he hs
      rw [Finset.sum_range_succ, add_mul, add_assoc (_ * _)] at hs
      rw [FreeM.eval_bind, FreeM.cost_bind, cost_euclidDivRow, he]
      exact hs

/-- With the honest field oracle, the returned arrays are the Euclidean remainder and the
coefficient of `S` at the first crossing. The query count is bounded by twice the degree
of that coefficient times the cost of processing one quotient position. -/
theorem euclidKeyEquation_spec {r : ℕ} {S : F[X]} (hS : S.degree < ↑r) :
    let out := row (X ^ r) S (stopIndex (X ^ r) S ((r + 1) / 2) + 1)
    (euclidKeyEquation r S.coeff).eval honest = ⟨out.r.coeff, out.t.coeff⟩ ∧
      (euclidKeyEquation r S.coeff).cost honest (fun _ => (1 : ℕ)) ≤
        2 * out.t.natDegree * (4 * (r + 1) + 2) := by
  have hab : S.degree < (X ^ r : F[X]).degree := by rwa [degree_X_pow]
  have hk : (r + 1) / 2 ≤ r := by omega
  have h := euclidLoop_spec (i := 0) (k := (r + 1) / 2) (fuel := r + 1) hab
    (by simpa using hk) (by simp) (by simpa [row] using hk) hab
  simpa only [row, coeffRow, Finset.range_zero, Finset.sum_empty, zero_mul, zero_add,
    natDegree_X_pow, euclidKeyEquation, funext (coeff_X_pow (R := F) r),
    funext (coeff_zero (R := F)), funext fun i => coeff_one (R := F) (n := i)] using h

end Cslib.Query
