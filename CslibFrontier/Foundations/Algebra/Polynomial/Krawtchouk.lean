/-
Copyright (c) 2026 Karn Seth, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, q-ary Krawtchouk polynomials)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Polynomial.BinomialBasis
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# `q`-ary Krawtchouk polynomials

Defines the univariate `q`-ary Krawtchouk polynomial `Polynomial.krawtchoukPoly K q n k` over a
field `K` of characteristic zero (without importing `Real` or `Complex`) via the
falling-factorial binomial basis `Polynomial.binomPoly`:
`K_k(X; n, q) = ∑_{j = 0}^k (-1)^j (q - 1)^{k - j} C(X, j) C(n - X, k - j)`.
Characteristic zero is required in the definition so the factorial denominators in `binomPoly`
never vanish (otherwise terms with `j ≥ char K` or `k - j ≥ char K` would silently drop via
`0⁻¹ = 0`).

This module establishes its exact degree and leading
coefficient (for `q ≠ 0`), evaluation at natural numbers `w ≤ n`, the Pascal shift identity, the
three-term recurrence for all `k : ℕ` (including `k > n`), the generating function, involution
orthogonality, the subset-intersection sum over `Finset.powersetCard`, and the polynomial basis
expansion [Delsarte1973] [MacWilliamsSloane1977].

## Main definitions

* `Polynomial.krawtchoukPoly`: the `k`-th `q`-ary Krawtchouk polynomial `K_k(X; n, q) ∈ K[X]`.

## Main results

* `Polynomial.map_krawtchoukPoly`: compatibility with ring homomorphisms between fields of
  characteristic zero.
* `Polynomial.natDegree_krawtchoukPoly_le`, `Polynomial.coeff_krawtchoukPoly_self`,
  `Polynomial.natDegree_krawtchoukPoly`, `Polynomial.leadingCoeff_krawtchoukPoly`,
  `Polynomial.krawtchoukPoly_ne_zero`: degree bounds, top coefficient `(-q)^k / k!`, and exact
  degree/leading coefficient/nonvanishing for `q ≠ 0`.
* `Polynomial.eval_krawtchoukPoly_natCast`, `Polynomial.eval_krawtchoukPoly_zero`: evaluation at
  `w ≤ n` and at `0`.
* `Polynomial.krawtchoukPoly_succ_sub`: shift identity
  `K_{k+1}(X; n+1, q) = K_{k+1}(X - 1; n, q) - K_k(X - 1; n, q)`.
* `Polynomial.krawtchoukPoly_three_term`: three-term recurrence valid for all `n, k : ℕ`.
* `Polynomial.krawtchoukPoly_genfun`, `Polynomial.krawtchoukPoly_genfun_eval`,
  `Polynomial.krawtchoukPoly_orth`: univariate and homogeneous bivariate generating functions,
  and involution orthogonality `∑_{k ≤ n} K_j(k; n, q) K_k(d; n, q) = q^n δ_{j, d}` for `d ≤ n`.
* `Polynomial.sum_powersetCard_eq_eval_krawtchoukPoly`: expansion of `K_k(|T|; |ι|, q)` as a sum
  over `k`-element subsets of a finite type `ι`.
* `Polynomial.exists_coeffs_eq_sum_krawtchoukPoly`: every polynomial of degree at most `d` is a
  `K`-linear combination of `K_0, …, K_d` when `q ≠ 0`.

## References

* [P. Delsarte, *An Algebraic Approach to the Association Schemes of Coding Theory*][Delsarte1973]
* [F. J. MacWilliams, N. J. A. Sloane, *The Theory of Error-Correcting Codes*]
  [MacWilliamsSloane1977]
-/

assert_not_exists Real
assert_not_exists Complex

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Polynomial

/-- The `k`-th `q`-ary Krawtchouk polynomial
`K_k(X; n, q) = ∑_{j = 0}^k (-1)^j (q - 1)^{k - j} C(X, j) C(n - X, k - j)` in `K[X]`
over a field `K` of characteristic zero [Delsarte1973] [MacWilliamsSloane1977]. -/
-- Characteristic zero prevents `binomPoly` from silently dropping terms via `0⁻¹ = 0`.
@[expose, nolint unusedArguments] noncomputable def krawtchoukPoly (K : Type*) [Field K]
    [CharZero K] (q : K) (n k : ℕ) : K[X] :=
  ∑ j ∈ Finset.range (k + 1), C ((-1 : K) ^ j * (q - 1) ^ (k - j)) *
    binomPoly K j * (binomPoly K (k - j)).comp (C (n : K) - X)

section FieldHelpers

variable {K : Type*} [Field K]

private theorem natDegree_C_sub_X (a : K) : (C a - X).natDegree = 1 := by
  rw [← neg_sub, natDegree_neg, natDegree_X_sub_C]

private theorem coeff_one_add_C_mul_X_pow (c : K) (m a : ℕ) :
    ((1 + C c * X) ^ m).coeff a = c ^ a * (m.choose a : K) := by
  rw [add_comm, add_pow, finsetSum_coeff]
  simp_rw [one_pow, mul_one, mul_pow, ← C_pow, ← C_eq_natCast, mul_right_comm _ (X ^ _),
    ← C_mul, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with ha
  · rfl
  · rw [Finset.mem_range] at ha
    rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]

end FieldHelpers

section CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- `K_0(X; n, q) = 1`. -/
@[simp] theorem krawtchoukPoly_zero (q : K) (n : ℕ) : krawtchoukPoly K q n 0 = 1 := by
  simp [krawtchoukPoly]

/-- `K_1(X; n, q) = n (q - 1) - q X`. -/
@[simp] theorem krawtchoukPoly_one (q : K) (n : ℕ) :
    krawtchoukPoly K q n 1 = C ((n : K) * (q - 1)) - C q * X := by
  simp only [krawtchoukPoly, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
    Nat.sub_zero, one_mul, pow_one, binomPoly_zero, mul_one, binomPoly_one, X_comp, Nat.sub_self,
    one_comp, map_mul, map_sub, map_one, map_neg]
  ring

/-- Mapping `krawtchoukPoly` along a ring homomorphism between fields of characteristic zero maps
the parameter `q`. -/
@[simp] theorem map_krawtchoukPoly {L : Type*} [Field L] [CharZero L] (f : K →+* L)
    (q : K) (n k : ℕ) :
    (krawtchoukPoly K q n k).map f = krawtchoukPoly L (f q) n k := by
  have hbinom (t : ℕ) : (binomPoly K t).map f = binomPoly L t := by
    simp [binomPoly, Polynomial.map_mul, map_C, map_inv₀, map_natCast, descPochhammer_map]
  rw [krawtchoukPoly, krawtchoukPoly, Polynomial.map_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [map_comp, hbinom]

/-- `krawtchoukPoly K q n k` has degree at most `k`. -/
theorem natDegree_krawtchoukPoly_le (q : K) (n k : ℕ) :
    (krawtchoukPoly K q n k).natDegree ≤ k := by
  refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine natDegree_mul_le.trans ((Nat.add_le_add
    ((natDegree_C_mul_le _ _).trans (natDegree_binomPoly_le K j))
    (natDegree_comp_le.trans ?_)).trans_eq (Nat.add_sub_cancel' hjk))
  rw [natDegree_C_sub_X, mul_one]
  exact natDegree_binomPoly_le K (k - j)

/-- The degree-`k` coefficient of `krawtchoukPoly K q n k` is `(-q) ^ k / k!`. -/
theorem coeff_krawtchoukPoly_self (q : K) (n k : ℕ) :
    (krawtchoukPoly K q n k).coeff k = (-q) ^ k / (k.factorial : K) := by
  rw [krawtchoukPoly, finsetSum_coeff, ← neg_one_mul q, mul_pow, ← div_mul_eq_mul_div,
    ← show (1 : K) + (q - 1) = q by ring, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hcoeff := coeff_mul_degree_add_degree (binomPoly K j)
    ((binomPoly K (k - j)).comp (C (n : K) - X))
  rw [natDegree_comp, natDegree_binomPoly, natDegree_binomPoly, natDegree_C_sub_X, mul_one,
    Nat.add_sub_cancel' hjk] at hcoeff
  rw [mul_assoc, coeff_C_mul, hcoeff, leadingCoeff_binomPoly,
    leadingCoeff_comp (natDegree_C_sub_X (n : K) ▸ one_ne_zero), leadingCoeff_binomPoly,
    ← neg_sub X (C (n : K)), leadingCoeff_neg, (monic_X_sub_C _).leadingCoeff,
    natDegree_binomPoly, one_pow, one_mul]
  have hch : (k.choose j : K) * j.factorial * (k - j).factorial = k.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjk
  have hfac (m : ℕ) : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp [hfac]
  rw [← hch, ← show (-1 : K) ^ j * (-1 : K) ^ (k - j) = (-1 : K) ^ k by
    rw [← pow_add, Nat.add_sub_cancel' hjk]]
  ring

/-- For `q ≠ 0`, `krawtchoukPoly K q n k` has exact degree `k`. -/
theorem natDegree_krawtchoukPoly {q : K} (hq : q ≠ 0) (n k : ℕ) :
    (krawtchoukPoly K q n k).natDegree = k := by
  refine (natDegree_krawtchoukPoly_le q n k).antisymm (le_natDegree_of_ne_zero ?_)
  rw [coeff_krawtchoukPoly_self]
  exact div_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hq))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- For `q ≠ 0`, `krawtchoukPoly K q n k` has leading coefficient `(-q) ^ k / k!`. -/
theorem leadingCoeff_krawtchoukPoly {q : K} (hq : q ≠ 0) (n k : ℕ) :
    (krawtchoukPoly K q n k).leadingCoeff = (-q) ^ k / (k.factorial : K) := by
  rw [leadingCoeff, natDegree_krawtchoukPoly hq, coeff_krawtchoukPoly_self]

/-- For `q ≠ 0`, every Krawtchouk polynomial `krawtchoukPoly K q n k` is nonzero. -/
theorem krawtchoukPoly_ne_zero {q : K} (hq : q ≠ 0) (n k : ℕ) :
    krawtchoukPoly K q n k ≠ 0 := by
  rw [← leadingCoeff_ne_zero, leadingCoeff_krawtchoukPoly hq]
  exact div_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hq))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))

/-- Evaluation of `krawtchoukPoly K q n k` at a natural number `w ≤ n`. -/
theorem eval_krawtchoukPoly_natCast (q : K) {n w : ℕ} (hw : w ≤ n) (k : ℕ) :
    (krawtchoukPoly K q n k).eval (w : K) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : K) ^ j * (q - 1) ^ (k - j) * (w.choose j : K) * ((n - w).choose (k - j) : K) := by
  simp only [krawtchoukPoly, eval_finsetSum, eval_mul, eval_C, eval_comp, eval_sub, eval_X,
    ← Nat.cast_sub hw, eval_binomPoly_natCast_of_charZero]

/-- Evaluation at `0`: `K_k(0; n, q) = C(n, k) * (q - 1) ^ k`. -/
theorem eval_krawtchoukPoly_zero (q : K) (n k : ℕ) :
    (krawtchoukPoly K q n k).eval 0 = (n.choose k : K) * (q - 1) ^ k := by
  have h := eval_krawtchoukPoly_natCast q (Nat.zero_le n) k
  rw [Nat.cast_zero] at h
  rw [h, Finset.sum_eq_single 0 (fun j _ hj => by
    simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hj)]) (by simp)]
  simp [mul_comm]

/-- Pascal shift identity for Krawtchouk polynomials:
`K_{k + 1}(X; n + 1, q) = K_{k + 1}(X - 1; n, q) - K_k(X - 1; n, q)`. -/
theorem krawtchoukPoly_succ_sub (q : K) (n k : ℕ) :
    krawtchoukPoly K q (n + 1) (k + 1) =
      (krawtchoukPoly K q n (k + 1)).comp (X - 1) -
        (krawtchoukPoly K q n k).comp (X - 1) := by
  have hshift : (C (n : K) - X).comp (X - 1) = C (((n + 1 : ℕ) : K)) - X := by
    simp only [sub_comp, C_comp, X_comp, Nat.cast_succ, map_add, map_one]
    ring
  have hpascal (j : ℕ) :
      binomPoly K (j + 1) = (binomPoly K (j + 1)).comp (X - 1) + (binomPoly K j).comp (X - 1) := by
    have h := congrArg (·.comp (X - 1)) (binomPoly_comp_add_one (K := K) j)
    have hcancel : (X + 1 : K[X]).comp (X - 1) = X := by
      simp only [add_comp, X_comp, one_comp]
      ring
    rwa [comp_assoc, hcancel, comp_X, add_comp] at h
  simp only [krawtchoukPoly, sum_comp, mul_comp, C_comp, comp_assoc, hshift]
  conv_lhs => rw [Finset.sum_range_succ']
  conv_rhs => rw [Finset.sum_range_succ']
  rw [add_sub_right_comm, ← Finset.sum_sub_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Nat.succ_sub_succ_eq_sub, pow_succ (-1 : K) j]
    conv_lhs => rw [hpascal j]
    simp only [map_mul, map_neg, map_one]
    ring
  · simp

/-- Three-term recurrence for `q`-ary Krawtchouk polynomials, valid for all `n, k : ℕ` (including
`k > n`):
`(k + 2) K_{k + 2} = ((n - (k + 1))(q - 1) + (k + 1) - q X) K_{k + 1} - (q - 1)(n - k) K_k`. -/
theorem krawtchoukPoly_three_term (q : K) (n k : ℕ) :
    C ((k : K) + 2) * krawtchoukPoly K q n (k + 2) =
      (C (((n : K) - ((k : K) + 1)) * (q - 1) + ((k : K) + 1)) - C q * X) *
        krawtchoukPoly K q n (k + 1) -
      C ((q - 1) * ((n : K) - (k : K))) * krawtchoukPoly K q n k := by
  let u (a : ℕ) : K[X] := C ((-1 : K) ^ a) * binomPoly K a
  let v (b : ℕ) : K[X] := C ((q - 1) ^ b) * (binomPoly K b).comp (C (n : K) - X)
  let S (d : ℕ) : K[X] := ∑ r ∈ Finset.range (d + 1), C (r : K) * u r * v (d - r)
  let T (d : ℕ) : K[X] := ∑ r ∈ Finset.range (d + 1), u r * (C ((d - r : ℕ) : K) * v (d - r))
  have hK (d : ℕ) : krawtchoukPoly K q n d = ∑ r ∈ Finset.range (d + 1), u r * v (d - r) :=
    Finset.sum_congr rfl fun r _ => by
      simp only [u, v, map_mul]
      ring
  have hST (d : ℕ) : S d + T d = C (d : K) * krawtchoukPoly K q n d := by
    dsimp only [S, T]
    rw [← Finset.sum_add_distrib, hK, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)), map_sub]
    ring
  have hS (d : ℕ) : S (d + 1) = S d - X * krawtchoukPoly K q n d := by
    dsimp only [S]
    rw [Finset.sum_range_succ', hK, Finset.mul_sum, ← Finset.sum_sub_distrib]
    simp only [Nat.cast_zero, map_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [u, Nat.cast_succ, pow_succ, map_mul, map_neg, map_one]
    linear_combination C ((-1 : K) ^ r) * v (d - r) * X_mul_binomPoly (K := K) r
  have hT (d : ℕ) : T (d + 1) = C (q - 1) * ((C (n : K) - X) * krawtchoukPoly K q n d - T d) := by
    dsimp only [T]
    rw [Finset.sum_range_succ, hK, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp only [Nat.sub_self, Nat.cast_zero, map_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hrm : r ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [show d + 1 - r = d - r + 1 by omega]
    have h := congrArg (·.comp (C (n : K) - X)) (X_mul_binomPoly (K := K) (d - r))
    simp only [mul_comp, add_comp, C_comp, X_comp] at h
    simp only [v, Nat.cast_succ, pow_succ, map_mul]
    linear_combination -u r * C ((q - 1) ^ (d - r)) * C (q - 1) * h
  have hST2 := hST (k + 2)
  have hST1 := hST (k + 1)
  have hST0 := hST k
  have hT1 := hT (k + 1)
  have hT0 := hT k
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, map_add, map_sub, map_mul, map_one]
    at hST2 hST1 hT1 hT0 ⊢
  linear_combination
    -hST2 + hS (k + 1) + hT1 + (1 - (C q - 1)) * hST1 - hT0 + (C q - 1) * hS k + (C q - 1) * hST0

private theorem coeff_krawtchoukPoly_genfun (q : K) {n w : ℕ} (hw : w ≤ n) (k : ℕ) :
    ((1 + C (q - 1) * X) ^ (n - w) * (1 - X) ^ w).coeff k =
      (krawtchoukPoly K q n k).eval (w : K) := by
  have hsub : (1 - X : K[X]) = 1 + C (-1 : K) * X := by
    simp [sub_eq_add_neg]
  rw [mul_comm, hsub, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    eval_krawtchoukPoly_natCast q hw k]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [coeff_one_add_C_mul_X_pow, coeff_one_add_C_mul_X_pow]
  ring

/-- Generating function for `q`-ary Krawtchouk polynomials evaluated at `w ≤ n`:
`∑_{k = 0}^n K_k(w; n, q) X^k = (1 + (q - 1) X)^{n - w} (1 - X)^w`. -/
theorem krawtchoukPoly_genfun (q : K) {n w : ℕ} (hw : w ≤ n) :
    ∑ k ∈ Finset.range (n + 1), C ((krawtchoukPoly K q n k).eval (w : K)) * X ^ k =
      (1 + C (q - 1) * X) ^ (n - w) * (1 - X) ^ w := by
  have hdeg : ((1 + C (q - 1) * X) ^ (n - w) * (1 - X) ^ w).natDegree < n + 1 := by
    have h1 : (1 + C (q - 1) * X).natDegree ≤ 1 :=
      (natDegree_add_le 1 _).trans
        (max_le (by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le))
    have h2 : (1 - X : K[X]).natDegree ≤ 1 :=
      (natDegree_sub_le 1 X).trans (max_le (by simp) natDegree_X_le)
    have hle : ((1 + C (q - 1) * X) ^ (n - w) * (1 - X) ^ w).natDegree ≤ (n - w) * 1 + w * 1 :=
      natDegree_mul_le.trans (Nat.add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left _ h1))
        (natDegree_pow_le.trans (Nat.mul_le_mul_left _ h2)))
    omega
  conv_rhs => rw [as_sum_range_C_mul_X_pow' _ hdeg]
  exact Finset.sum_congr rfl fun k _ => by rw [coeff_krawtchoukPoly_genfun q hw k]

/-- Homogeneous bivariate generating function for `q`-ary Krawtchouk polynomials evaluated at
`w ≤ n`: `∑_{k = 0}^n K_k(w; n, q) a^{n - k} b^k = (a + (q - 1) b)^{n - w} (a - b)^w`. -/
theorem krawtchoukPoly_genfun_eval (q : K) {n w : ℕ} (hw : w ≤ n) (a b : K) :
    ∑ k ∈ Finset.range (n + 1),
        (krawtchoukPoly K q n k).eval (w : K) * a ^ (n - k) * b ^ k =
      (a + (q - 1) * b) ^ (n - w) * (a - b) ^ w := by
  let P : K[X] := ∑ k ∈ Finset.range (n + 1),
    C ((krawtchoukPoly K q n k).eval (w : K) * b ^ k) * X ^ (n - k)
  let Q : K[X] := (X + C ((q - 1) * b)) ^ (n - w) * (X - C b) ^ w
  have hPQ : P = Q := Polynomial.eq_of_infinite_eval_eq P Q
    ((Set.infinite_univ.sdiff (Set.finite_singleton 0)).mono fun x hx => by
      have hx0 : x ≠ 0 := hx.2
      have h := congrArg (fun p : K[X] => x ^ n * p.eval (b / x)) (krawtchoukPoly_genfun q hw)
      simp only [Set.mem_ofPred_eq, P, Q, eval_finsetSum, eval_mul, eval_pow, eval_add, eval_sub,
        eval_C, eval_X, eval_one, Finset.mul_sum] at h ⊢
      refine (Finset.sum_congr rfl fun k hk => ?_).trans (h.trans ?_)
      · have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [div_pow, show x ^ n = x ^ (n - k) * x ^ k by rw [← pow_add, Nat.sub_add_cancel hkn]]
        field_simp
      · rw [show x ^ n = x ^ (n - w) * x ^ w by rw [← pow_add, Nat.sub_add_cancel hw],
          mul_mul_mul_comm, ← mul_pow, ← mul_pow]
        congr 2 <;> field_simp)
  have h := congrArg (eval a) hPQ
  simp only [P, Q, eval_finsetSum, eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X] at h
  simpa only [mul_right_comm] using h

/-- Involution orthogonality for `q`-ary Krawtchouk polynomials: for all `j : ℕ` and `d ≤ n`,
`∑_{k = 0}^n K_j(k; n, q) K_k(d; n, q) = if j = d then q ^ n else 0`. -/
theorem krawtchoukPoly_orth (q : K) {n d : ℕ} (j : ℕ) (hd : d ≤ n) :
    ∑ k ∈ Finset.range (n + 1),
        (krawtchoukPoly K q n j).eval (k : K) * (krawtchoukPoly K q n k).eval (d : K) =
      if j = d then q ^ n else 0 := by
  have hpoly : ∑ k ∈ Finset.range (n + 1), C ((krawtchoukPoly K q n k).eval (d : K)) *
        ((1 + C (q - 1) * X) ^ (n - k) * (1 - X) ^ k) = C (q ^ n) * X ^ d := by
    refine Polynomial.funext fun x => ?_
    simp only [eval_finsetSum, eval_mul, eval_pow, eval_add, eval_sub, eval_C, eval_X, eval_one,
      ← mul_assoc]
    rw [krawtchoukPoly_genfun_eval q hd (1 + (q - 1) * x) (1 - x),
      show 1 + (q - 1) * x + (q - 1) * (1 - x) = q by ring,
      show 1 + (q - 1) * x - (1 - x) = q * x by ring,
      mul_pow, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
  rw [← coeff_C_mul_X_pow (q ^ n) d j, ← hpoly, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [coeff_C_mul, coeff_krawtchoukPoly_genfun q (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) j,
    mul_comm]

/-- Subset-intersection sum formula: for any finite type `ι`, subset `T : Finset ι`, and `k : ℕ`,
`∑_{S ∈ powersetCard k univ} (-1)^{|T ∩ S|} (q - 1)^{k - |T ∩ S|} = K_k(|T|; |ι|, q)`. -/
theorem sum_powersetCard_eq_eval_krawtchoukPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : K) (T : Finset ι) (k : ℕ) :
    ∑ S ∈ (Finset.univ : Finset ι).powersetCard k,
        (-1 : K) ^ (T ∩ S).card * (q - 1) ^ (k - (T ∩ S).card) =
      (krawtchoukPoly K q (Fintype.card ι) k).eval (T.card : K) := by
  let f : ι → K := fun i => if i ∈ T then -1 else q - 1
  have hprod : (∏ i : ι, (1 + C (f i) * X)) =
      (1 + C (q - 1) * X) ^ (Fintype.card ι - T.card) * (1 - X) ^ T.card := by
    rw [← Finset.prod_sdiff (Finset.subset_univ T)]
    congr 1
    · rw [Finset.prod_congr rfl (g := fun _ => 1 + C (q - 1) * X) fun i hi => by
          simp only [f, (Finset.mem_sdiff.mp hi).2, ↓reduceIte],
        Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ T), Finset.card_univ]
    · rw [Finset.prod_congr rfl (g := fun _ => 1 - X) fun i hi => by
          simp only [f, hi, ↓reduceIte, map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg],
        Finset.prod_const]
  rw [← coeff_krawtchoukPoly_genfun q (Finset.card_le_univ T) k, ← hprod, Finset.prod_one_add,
    finsetSum_coeff]
  simp_rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_const, coeff_C_mul_X_pow,
    eq_comm (a := k)]
  rw [← Finset.sum_filter, ← Finset.powersetCard_eq_filter]
  refine Finset.sum_congr rfl fun S hS => ?_
  have h1 : S.filter (· ∈ T) = T ∩ S := by
    rw [Finset.filter_mem_eq_inter, Finset.inter_comm]
  have h2 : (S.filter (· ∉ T)).card = k - (T ∩ S).card := by
    have hs := Finset.card_filter_add_card_filter_not (s := S) (p := (· ∈ T))
    rw [h1, (Finset.mem_powersetCard.mp hS).2] at hs
    omega
  simp only [f, Finset.prod_ite, Finset.prod_const, h1, h2]

/-- For `q ≠ 0`, every polynomial `f : K[X]` of degree at most `d` expands as a `K`-linear
combination of `krawtchoukPoly K q n 0, …, krawtchoukPoly K q n d`. -/
theorem exists_coeffs_eq_sum_krawtchoukPoly {q : K} (hq : q ≠ 0) (n : ℕ) :
    ∀ (d : ℕ) (f : K[X]), f.natDegree ≤ d →
      ∃ c : ℕ → K, f = ∑ j ∈ Finset.range (d + 1), C (c j) * krawtchoukPoly K q n j
  | 0, f, hf => ⟨fun _ => f.coeff 0, by
      rw [Finset.sum_range_one, krawtchoukPoly_zero, mul_one]
      exact eq_C_of_natDegree_le_zero hf⟩
  | d + 1, f, hf => by
    have hlc : (krawtchoukPoly K q n (d + 1)).coeff (d + 1) ≠ 0 := by
      have h := leadingCoeff_ne_zero.mpr (krawtchoukPoly_ne_zero hq n (d + 1))
      rwa [leadingCoeff, natDegree_krawtchoukPoly hq] at h
    let a : K := f.coeff (d + 1) / (krawtchoukPoly K q n (d + 1)).coeff (d + 1)
    have hg : (f - C a * krawtchoukPoly K q n (d + 1)).natDegree ≤ d := by
      refine natDegree_le_iff_coeff_eq_zero.mpr fun r hr => ?_
      simp only [coeff_sub, coeff_C_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with rfl | hgt
      · simp only [a, div_mul_cancel₀ _ hlc, sub_self]
      · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt hgt),
          coeff_eq_zero_of_natDegree_lt ((natDegree_krawtchoukPoly_le q n (d + 1)).trans_lt hgt),
          mul_zero, sub_zero]
    obtain ⟨c', hc'⟩ := exists_coeffs_eq_sum_krawtchoukPoly hq n d _ hg
    refine ⟨fun j => if j = d + 1 then a else c' j, ?_⟩
    rw [Finset.sum_range_succ,
      Finset.sum_congr rfl (g := fun j => C (c' j) * krawtchoukPoly K q n j) fun j hj => by
        simp only [(Finset.mem_range.mp hj).ne, ↓reduceIte], ← hc']
    simp only [↓reduceIte, sub_add_cancel]

end CharZero

/-- Concrete `ℚ`-valued check verifying exact quadratic Krawtchouk polynomials
`K_2(X; 2, 2) = 2 X^2 - 4 X + 1` and `K_2(X; 2, 3) = (9/2) X^2 - (21/2) X + 4`
(with fractional leading coefficient `(-3)^2 / 2! = 9/2`) and evaluations at `0, 1`. -/
private example :
    krawtchoukPoly ℚ 2 2 2 = C 2 * X ^ 2 - C 4 * X + 1 ∧
      (krawtchoukPoly ℚ 2 2 2).eval 1 = -1 ∧
      krawtchoukPoly ℚ 3 2 2 = C (9 / 2 : ℚ) * X ^ 2 - C (21 / 2 : ℚ) * X + C 4 ∧
      (krawtchoukPoly ℚ 3 2 2).eval 0 = 4 ∧
      (krawtchoukPoly ℚ 3 2 2).eval 1 = -2 := by
  have heval : ∀ (q x : ℚ),
      (krawtchoukPoly ℚ q 2 2).eval x =
        (q - 1) ^ 2 * ((2 - x) * (1 - x) / 2) - (q - 1) * x * (2 - x) + x * (x - 1) / 2 := by
    intro q x
    simp only [krawtchoukPoly, binomPoly, Finset.sum_range_succ, Finset.sum_range_zero,
      Nat.sub_self, Nat.sub_zero, descPochhammer_succ_right, descPochhammer_zero, Nat.factorial,
      eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_one, eval_comp, zero_add,
      Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one, inv_one, mul_one, one_mul,
      sub_zero]
    ring
  have h2 : krawtchoukPoly ℚ 2 2 2 = C 2 * X ^ 2 - C 4 * X + 1 := by
    refine Polynomial.funext fun x => ?_
    rw [heval]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X, eval_one]
    ring
  have h3 : krawtchoukPoly ℚ 3 2 2 = C (9 / 2 : ℚ) * X ^ 2 - C (21 / 2 : ℚ) * X + C 4 := by
    refine Polynomial.funext fun x => ?_
    rw [heval]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_C, eval_X]
    ring
  exact ⟨h2, by norm_num [heval], h3, by norm_num [heval], by norm_num [heval]⟩

end Polynomial
