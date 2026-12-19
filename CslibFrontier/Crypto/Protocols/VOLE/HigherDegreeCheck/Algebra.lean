/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.VOLE.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.TotalDegree

/-!
# Arbitrary-degree QuickSilver homogenized polynomial algebra and VOLE masks

This module defines the algebraic layer of arbitrary-degree (`d ≥ 1`) QuickSilver / VOLE-IT-MAC
polynomial constraint checks over an arbitrary commutative ring:

* `qsWirePoly`, `qsPolySum`, `qsHomogPoly`, `qsHomogVerifierValue`: homogenizing a multivariate
  constraint `F_poly` of total degree at most `d` on authenticated wires `v_i + w_i * X` produces a
  univariate polynomial of degree at most `d` whose degree-`d` coefficient is
  `MvPolynomial.eval w F_poly` (`natDegree_qsHomogPoly_le`, `coeff_qsHomogPoly_eq_eval`,
  `qsHomogVerifierValue_complete`).
* `qsMaskCoeff`, `qsMaskValue`: telescoping `(d - 1)`-coordinate VOLE masks
  ([BaumEtAl2026FAEST], Section 2.2 and `ZK.OWFProve` Figure 7.19) satisfying
  `qsPolySum_qsMaskCoeff` and `qsPolySum_qsMaskCoeff_eq_qsMaskValue`.
* `qsMulGatePoly`: degree-`2` multiplication-gate specialization matching `voleMulCrossTerm` and
  `voleMulConstTerm` (`totalDegree_qsMulGatePoly_le`, `qsHomogPoly_qsMulGatePoly`,
  `qsHomogVerifierValue_qsMulGatePoly`).

## Main definitions

* `Cslib.Crypto.Protocols.VOLE.qsWirePoly`, `qsPolySum`, `qsHomogPoly`, `qsHomogVerifierValue`,
  `qsMulGatePoly`: arbitrary-degree QuickSilver homogenized wire evaluation, verifier check,
  and degree-`2` multiplication-gate polynomial.
* `Cslib.Crypto.Protocols.VOLE.qsMaskCoeff`, `qsMaskValue`: `(d - 1)`-coordinate telescoping VOLE
  masking coefficients and verifier scalar combination.

## Main results

* `Cslib.Crypto.Protocols.VOLE.eval_qsHomogPoly`,
  `Cslib.Crypto.Protocols.VOLE.natDegree_qsHomogPoly_le`,
  `Cslib.Crypto.Protocols.VOLE.coeff_qsHomogPoly_eq_eval`,
  `Cslib.Crypto.Protocols.VOLE.qsHomogVerifierValue_eq_eval`,
  `Cslib.Crypto.Protocols.VOLE.qsHomogVerifierValue_complete`: evaluation, degree, leading term,
  and algebraic completeness of homogenized polynomial checks.
* `Cslib.Crypto.Protocols.VOLE.qsPolySum_qsMaskCoeff`,
  `Cslib.Crypto.Protocols.VOLE.qsPolySum_qsMaskCoeff_eq_qsMaskValue`: telescoping mask evaluation.
* `Cslib.Crypto.Protocols.VOLE.totalDegree_qsMulGatePoly_le`,
  `Cslib.Crypto.Protocols.VOLE.qsHomogPoly_qsMulGatePoly`,
  `Cslib.Crypto.Protocols.VOLE.qsHomogVerifierValue_qsMulGatePoly`: degree-`2`
  multiplication-gate specialization.

## References

* [YangSarkarWengWang2021] (locator not verified)
* [BaumBMRS2023Eprint]
* [BaumEtAl2026FAEST]
-/

public section

namespace Cslib.Crypto.Protocols.VOLE

open scoped BigOperators

section Algebra

variable {R : Type} [CommRing R]

/-- The degree-`1` authenticated wire polynomial `v i + w i * X` whose evaluation at `Δ` equals the
adjusted receiver tag `w i * Δ + v i`. -/
@[expose] noncomputable def qsWirePoly {n : ℕ} (w v : Fin n → R) (i : Fin n) : Polynomial R :=
  Polynomial.C (v i) + Polynomial.C (w i) * Polynomial.X

/-- Verifier evaluation of a degree-`< d` QuickSilver reply vector `a : Fin d → R` at `Δ`:
`∑ k : Fin d, a k * Δ ^ k`. -/
@[expose] def qsPolySum (d : ℕ) (a : Fin d → R) (delta : R) : R :=
  ∑ k : Fin d, a k * delta ^ (k : ℕ)

/-- Any polynomial of degree at most `d` decomposes at `delta` into `P.coeff d * delta ^ d` plus the
verifier linear combination of its `d` lower coefficients. -/
private theorem eval_eq_coeff_pow_add_qsPolySum {d : ℕ} {P : Polynomial R} (hdeg : P.natDegree ≤ d)
    (delta : R) :
    P.eval delta = P.coeff d * delta ^ d + qsPolySum d (fun k => P.coeff k) delta := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), Finset.sum_range_succ, add_comm,
    qsPolySum, ← Fin.sum_univ_eq_sum_range (fun k => P.coeff k * delta ^ k) d]

private theorem coeff_qsWirePoly_eq_one {n : ℕ} (w v : Fin n → R) (i : Fin n) :
    (qsWirePoly w v i).natDegree ≤ 1 ∧ (qsWirePoly w v i).coeff 1 = w i :=
  ⟨by nat_degree [qsWirePoly], by simp [qsWirePoly]⟩

/-- Homogenizing a multivariate polynomial `F_poly` of total degree at most `d` over `Fin n` on
authenticated wire polynomials `v i + w i * X` multiplies each monomial `m` of degree `deg ≤ d`
by `X ^ (d - deg)`. -/
@[expose] noncomputable def qsHomogPoly {n : ℕ} (d : ℕ) (F_poly : MvPolynomial (Fin n) R)
    (w v : Fin n → R) : Polynomial R :=
  F_poly.support.sum fun m =>
    Polynomial.C (F_poly.coeff m) * Polynomial.X ^ (d - m.sum fun _ e => e) *
      ∏ i : Fin n, qsWirePoly w v i ^ m i

/-- Receiver/verifier evaluation of a homogenized degree-`d` polynomial constraint from adjusted
wire tags `q' : Fin n → R` and global key `delta : R`. -/
@[expose] noncomputable def qsHomogVerifierValue {n : ℕ} (d : ℕ)
    (F_poly : MvPolynomial (Fin n) R) (delta : R) (q' : Fin n → R) : R :=
  F_poly.support.sum fun m =>
    F_poly.coeff m * delta ^ (d - m.sum fun _ e => e) * ∏ i : Fin n, q' i ^ m i

/-- Evaluating `qsHomogPoly d F_poly w v` at `delta` agrees with `qsHomogVerifierValue` on
`fun i => w i * delta + v i`, unconditionally over any commutative ring. -/
theorem eval_qsHomogPoly {n : ℕ} (d : ℕ) (F_poly : MvPolynomial (Fin n) R)
    (w v : Fin n → R) (delta : R) :
    (qsHomogPoly d F_poly w v).eval delta =
      qsHomogVerifierValue d F_poly delta (fun i => w i * delta + v i) := by
  rw [qsHomogPoly, qsHomogVerifierValue, Polynomial.eval_finsetSum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_prod, qsWirePoly, Polynomial.eval_add]
  congr 1
  exact Finset.prod_congr rfl fun i _ => by rw [add_comm, mul_comm (w i) delta]

/-- When `F_poly.totalDegree ≤ d`, the homogenized QuickSilver polynomial has degree at most `d`
and degree-`d` coefficient equal to `MvPolynomial.eval w F_poly`. -/
private theorem natDegree_and_coeff_qsHomogPoly {n : ℕ} (d : ℕ) (F_poly : MvPolynomial (Fin n) R)
    (hdeg : F_poly.totalDegree ≤ d) (w v : Fin n → R) :
    (qsHomogPoly d F_poly w v).natDegree ≤ d ∧
      (qsHomogPoly d F_poly w v).coeff d = MvPolynomial.eval w F_poly := by
  have hterm : ∀ m ∈ F_poly.support,
      (Polynomial.C (F_poly.coeff m) * Polynomial.X ^ (d - m.sum fun _ e => e) *
        ∏ i : Fin n, qsWirePoly w v i ^ m i).natDegree ≤ d ∧
      (Polynomial.C (F_poly.coeff m) * Polynomial.X ^ (d - m.sum fun _ e => e) *
        ∏ i : Fin n, qsWirePoly w v i ^ m i).coeff d =
        F_poly.coeff m * ∏ i : Fin n, w i ^ m i := by
    intro m hm
    have hm_deg : (m.sum fun _ e => e) ≤ F_poly.totalDegree := by
      simpa only [Finsupp.sum] using MvPolynomial.le_totalDegree hm
    have hm_le : (m.sum fun _ e => e) ≤ d := hm_deg.trans hdeg
    have hm_sum : (∑ i : Fin n, m i) = m.sum fun _ e => e :=
      (Finsupp.sum_fintype m (fun _ e => e) fun _ => rfl).symm
    have hwire (i : Fin n) := coeff_qsWirePoly_eq_one w v i
    have hprod := Cslib.ForMathlib.Polynomial.natDegree_prod_le_and_coeff_sum Finset.univ
      (fun i => qsWirePoly w v i ^ m i) (fun i => m i) fun i _ =>
        (Polynomial.natDegree_pow_le_of_le (m i) (hwire i).1).trans_eq (mul_one _)
    rw [hm_sum] at hprod
    have hleft : (Polynomial.C (F_poly.coeff m) *
        Polynomial.X ^ (d - m.sum fun _ e => e)).natDegree ≤ d - m.sum fun _ e => e := by
      nat_degree
    have hmul := Cslib.ForMathlib.Polynomial.natDegree_mul_le_and_coeff hleft hprod.1
    rw [Nat.sub_add_cancel hm_le] at hmul
    refine ⟨hmul.1, ?_⟩
    simp only [hmul.2, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_self, mul_one, hprod.2]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    simpa only [mul_one, (hwire i).2] using
      Polynomial.coeff_pow_of_natDegree_le (m := m i) (hwire i).1
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => (hterm m hm).1, ?_⟩
  rw [qsHomogPoly, Polynomial.finsetSum_coeff, MvPolynomial.eval_eq']
  exact Finset.sum_congr rfl fun m hm => (hterm m hm).2

/-- When `F_poly.totalDegree ≤ d`, the homogenized polynomial `qsHomogPoly d F_poly w v` has
`natDegree ≤ d`. -/
theorem natDegree_qsHomogPoly_le {n : ℕ} {d : ℕ} {F_poly : MvPolynomial (Fin n) R}
    (hdeg : F_poly.totalDegree ≤ d) (w v : Fin n → R) :
    (qsHomogPoly d F_poly w v).natDegree ≤ d :=
  (natDegree_and_coeff_qsHomogPoly d F_poly hdeg w v).1

/-- When `F_poly.totalDegree ≤ d`, the coefficient of `X ^ d` in `qsHomogPoly d F_poly w v`
equals `MvPolynomial.eval w F_poly`. -/
theorem coeff_qsHomogPoly_eq_eval {n : ℕ} {d : ℕ} {F_poly : MvPolynomial (Fin n) R}
    (hdeg : F_poly.totalDegree ≤ d) (w v : Fin n → R) :
    (qsHomogPoly d F_poly w v).coeff d = MvPolynomial.eval w F_poly :=
  (natDegree_and_coeff_qsHomogPoly d F_poly hdeg w v).2

/-- With a valid VOLE correlation `c`, the receiver's adjusted check value for `F_poly` equals
`MvPolynomial.eval w F_poly * c.delta ^ d` plus the verifier evaluation of the `d` lower
coefficients of `qsHomogPoly d F_poly w c.v`. -/
theorem qsHomogVerifierValue_eq_eval {n : ℕ} {d : ℕ} {F_poly : MvPolynomial (Fin n) R}
    (hdeg : F_poly.totalDegree ≤ d) (w : Fin n → R) (c : VOLECorrelation R n) (hc : c.Valid) :
    qsHomogVerifierValue d F_poly c.delta
        (voleAdjustReceiver c.w (voleCommitWitness w c.u) c.delta) =
      MvPolynomial.eval w F_poly * c.delta ^ d +
        qsPolySum d (fun k => (qsHomogPoly d F_poly w c.v).coeff k) c.delta := by
  have hadj : voleAdjustReceiver c.w (voleCommitWitness w c.u) c.delta =
      fun i => w i * c.delta + c.v i :=
    funext fun i => voleAdjustReceiver_voleCommitWitness hc w i
  rw [hadj, ← eval_qsHomogPoly, eval_eq_coeff_pow_add_qsPolySum
    (natDegree_qsHomogPoly_le hdeg w c.v), coeff_qsHomogPoly_eq_eval hdeg w c.v]

/-- Algebraic completeness for a vanishing degree-`≤ d` constraint: the adjusted receiver value
equals `qsPolySum` on the lower `d` coefficients. -/
theorem qsHomogVerifierValue_complete {n : ℕ} {d : ℕ} {F_poly : MvPolynomial (Fin n) R}
    (hdeg : F_poly.totalDegree ≤ d) (w : Fin n → R) (c : VOLECorrelation R n) (hc : c.Valid)
    (hzero : MvPolynomial.eval w F_poly = 0) :
    qsHomogVerifierValue d F_poly c.delta
        (voleAdjustReceiver c.w (voleCommitWitness w c.u) c.delta) =
      qsPolySum d (fun k => (qsHomogPoly d F_poly w c.v).coeff k) c.delta := by
  rw [qsHomogVerifierValue_eq_eval hdeg w c hc, hzero, zero_mul, zero_add]

/-- QuickSilver telescoping mask coefficients from `(d - 1)` extra VOLE mask pairs `(u, v)`
([BaumEtAl2026FAEST], Section 2.2 "Adding Zero-Knowledge" and `ZK.OWFProve` Figure 7.19):
`p_0 = v_0`, `p_j = v_j + u_{j-1}`, `p_{d-1} = u_{d-2}`. -/
@[expose] def qsMaskCoeff (d : ℕ) (u v : Fin (d - 1) → R) (j : Fin d) : R :=
  (if hj : j.val < d - 1 then v ⟨j.val, hj⟩ else 0) +
    (if hj0 : 0 < j.val then u ⟨j.val - 1, by omega⟩ else 0)

/-- The receiver's scalar combination of the `(d - 1)` mask tags: `∑ k, q_m k * delta ^ k`. -/
@[expose] def qsMaskValue (d : ℕ) (q_m : Fin (d - 1) → R) (delta : R) : R :=
  ∑ k : Fin (d - 1), q_m k * delta ^ (k : ℕ)

/-- Evaluating the telescoping mask coefficients `qsMaskCoeff d u v` at `delta` produces
`∑ k : Fin (d - 1), (u k * delta + v k) * delta ^ k` for all `d : ℕ`. -/
theorem qsPolySum_qsMaskCoeff (d : ℕ) (u v : Fin (d - 1) → R) (delta : R) :
    qsPolySum d (qsMaskCoeff d u v) delta =
      ∑ k : Fin (d - 1), (u k * delta + v k) * delta ^ (k : ℕ) := by
  rcases d with _ | _ | m
  · simp [qsPolySum, qsMaskCoeff]
  · simp [qsPolySum, qsMaskCoeff]
  · simp only [qsPolySum, qsMaskCoeff, add_mul, Finset.sum_add_distrib]
    rw [Fin.sum_univ_castSucc (n := m + 1), Fin.sum_univ_succ (n := m + 1)]
    simp only [Fin.val_castSucc, Fin.is_lt, Fin.val_last, Fin.val_zero, Fin.val_succ, lt_irrefl,
      Nat.succ_pos, Nat.add_sub_cancel, ↓reduceDIte, Fin.eta, zero_mul, add_zero, zero_add,
      pow_succ', ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring

/-- When `q_m k = u k * delta + v k` for all `k : Fin (d - 1)`, `qsPolySum` on `qsMaskCoeff`
equals `qsMaskValue d q_m delta`. -/
theorem qsPolySum_qsMaskCoeff_eq_qsMaskValue (d : ℕ) (u v q_m : Fin (d - 1) → R) (delta : R)
    (hvalid : ∀ k, q_m k = u k * delta + v k) :
    qsPolySum d (qsMaskCoeff d u v) delta = qsMaskValue d q_m delta := by
  rw [qsPolySum_qsMaskCoeff, qsMaskValue]
  exact Finset.sum_congr rfl fun k _ => by rw [hvalid k]

private theorem qsHomogPoly_sub {n : ℕ} (d : ℕ) (F₁ F₂ : MvPolynomial (Fin n) R)
    (w v : Fin n → R) :
    qsHomogPoly d (F₁ - F₂) w v = qsHomogPoly d F₁ w v - qsHomogPoly d F₂ w v := by
  let term (F : MvPolynomial (Fin n) R) (m : Fin n →₀ ℕ) : Polynomial R :=
    Polynomial.C (F.coeff m) * Polynomial.X ^ (d - m.sum fun _ e => e) *
      ∏ i : Fin n, qsWirePoly w v i ^ m i
  have hsub (F : MvPolynomial (Fin n) R) (s : Finset (Fin n →₀ ℕ)) (hs : F.support ⊆ s) :
      qsHomogPoly d F w v = s.sum (term F) :=
    Finset.sum_subset hs fun m _ hm => by simp [MvPolynomial.notMem_support_iff.mp hm]
  rw [hsub (F₁ - F₂) (F₁.support ∪ F₂.support) (by
      rw [sub_eq_add_neg, ← MvPolynomial.support_neg (p := F₂)]
      exact MvPolynomial.support_add),
    hsub F₁ _ Finset.subset_union_left, hsub F₂ _ Finset.subset_union_right,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [term, AddMonoidAlgebra.coeff_sub, sub_apply, map_sub]
  ring

private theorem qsHomogPoly_monomial {n : ℕ} (d : ℕ) (m : Fin n →₀ ℕ) (c : R)
    (w v : Fin n → R) :
    qsHomogPoly d (MvPolynomial.monomial m c) w v =
      Polynomial.C c * Polynomial.X ^ (d - m.sum fun _ e => e) *
        ∏ i : Fin n, qsWirePoly w v i ^ m i := by
  classical
  by_cases hc : c = 0
  · subst hc
    simp [qsHomogPoly]
  · rw [qsHomogPoly, MvPolynomial.support_monomial, ite_eq_right hc, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, ite_eq_left rfl]

private theorem prod_pow_finsupp_single {n : ℕ} {M : Type} [CommMonoid M] (g : Fin n → M)
    (a : Fin n) : (∏ j : Fin n, g j ^ (Finsupp.single a 1 : Fin n →₀ ℕ) j) = g a := by
  rw [Finset.prod_eq_single a]
  · simp
  · intro j _ hj
    simp [hj.symm]
  · simp

private theorem prod_pow_finsupp_pair {n : ℕ} {M : Type} [CommMonoid M] (g : Fin n → M)
    (a b : Fin n) :
    (∏ j : Fin n, g j ^ ((Finsupp.single a 1 + Finsupp.single b 1 : Fin n →₀ ℕ) j)) =
      g a * g b := by
  simp only [add_apply, pow_add, Finset.prod_mul_distrib, prod_pow_finsupp_single]

/-- Degree-`2` multivariate multiplication-gate constraint `X a * X b - X c` over any commutative
ring (supporting shared wire indices). -/
@[expose] noncomputable def qsMulGatePoly {n : ℕ} (a b c : Fin n) : MvPolynomial (Fin n) R :=
  MvPolynomial.X a * MvPolynomial.X b - MvPolynomial.X c

/-- Every multiplication-gate constraint `qsMulGatePoly a b c` has total degree at most `2`. -/
theorem totalDegree_qsMulGatePoly_le {n : ℕ} (a b c : Fin n) :
    (qsMulGatePoly (R := R) a b c).totalDegree ≤ 2 := by
  total_degree [qsMulGatePoly]

/-- Homogenizing `qsMulGatePoly a b c` at `d = 2` reproduces the quadratic VOLE multiplication
polynomial whose lower coefficients are `voleMulCrossTerm` and `voleMulConstTerm`. -/
theorem qsHomogPoly_qsMulGatePoly {n : ℕ} (a b c : Fin n) (w v : Fin n → R) :
    qsHomogPoly 2 (qsMulGatePoly a b c) w v =
      Polynomial.C (w a * w b - w c) * Polynomial.X ^ 2 +
        Polynomial.C (voleMulCrossTerm (w a) (v a) (w b) (v b) (v c)) * Polynomial.X +
        Polynomial.C (voleMulConstTerm (v a) (v b)) := by
  have hmul : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin n) R) =
      MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
    rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hsum : (Finsupp.single a 1 + Finsupp.single b 1 : Fin n →₀ ℕ).sum (fun _ e => e) = 2 := by
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
      Finsupp.sum_single_index rfl, Finsupp.sum_single_index rfl]
  rw [qsMulGatePoly, qsHomogPoly_sub, hmul, qsHomogPoly_monomial, hsum,
    prod_pow_finsupp_pair (qsWirePoly w v) a b, MvPolynomial.X, qsHomogPoly_monomial,
    Finsupp.sum_single_index rfl, prod_pow_finsupp_single (qsWirePoly w v) c]
  simp only [Nat.sub_self, pow_zero, map_one, one_mul, mul_one,
    show 2 - 1 = 1 by rfl, pow_one, qsWirePoly, voleMulCrossTerm, voleMulConstTerm, map_sub,
    map_add, map_mul]
  ring

/-- The degree-`2` verifier evaluation of `qsMulGatePoly a b c` is `q' a * q' b - q' c * delta`. -/
theorem qsHomogVerifierValue_qsMulGatePoly {n : ℕ} (a b c : Fin n) (delta : R) (q' : Fin n → R) :
    qsHomogVerifierValue 2 (qsMulGatePoly a b c) delta q' = q' a * q' b - q' c * delta := by
  have hev := eval_qsHomogPoly 2 (qsMulGatePoly a b c) 0 q' delta
  simp only [Pi.zero_apply, zero_mul, zero_add] at hev
  rw [← hev, qsHomogPoly_qsMulGatePoly]
  simp only [Pi.zero_apply, voleMulCrossTerm, voleMulConstTerm, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

end Algebra

end Cslib.Crypto.Protocols.VOLE
