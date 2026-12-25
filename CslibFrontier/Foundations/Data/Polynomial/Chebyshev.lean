/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib)

public import CslibFrontier.Init
public import Mathlib.Basic.Real.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chebyshev Polynomial Lemmas

Properties of the Chebyshev polynomials `T_n` of the first kind (`Polynomial.Chebyshev.T`):

* **Growth beyond `1`**: for `μ ≥ 0` and every `n : ℕ`, `T_n(1 + μ) ≥ 1 + n² μ`
  (`Cslib.ForMathlib.Polynomial.Chebyshev.one_add_sq_mul_le_eval_T`), since its successive
  differences at `1 + μ` grow by at least `(2 k + 1) μ`.
* **Chebyshev-basis splitting**: `chebQuot`, `chebRem`, `chebSum`, and `chebSum_split` split any
  length-`2 * M` Chebyshev expansion over a commutative ring `R` at `T_M` via
  `Polynomial.Chebyshev.T_mul_T`.

## Main definitions

* `Cslib.ForMathlib.Polynomial.Chebyshev.chebQuot`: length-`M` quotient Chebyshev coefficient
  vector for splitting a length-`2 * M` expansion at `T_M`.
* `Cslib.ForMathlib.Polynomial.Chebyshev.chebRem`: length-`M` remainder Chebyshev coefficient
  vector for splitting a length-`2 * M` expansion at `T_M`.
* `Cslib.ForMathlib.Polynomial.Chebyshev.chebSum`: Chebyshev-basis polynomial evaluation
  `∑ i : Fin N, c i * (Polynomial.Chebyshev.T R i.val).eval x`.

## Main results

* `Cslib.ForMathlib.Polynomial.Chebyshev.one_add_sq_mul_le_eval_T`:
  `T_n(1 + μ) ≥ 1 + n² μ` for `μ ≥ 0`.
* `Cslib.ForMathlib.Polynomial.Chebyshev.eval_T_mul_T`: product-to-sum identity
  `2 * T_m(x) * T_k(x) = T_{m + k}(x) + T_{m - k}(x)` over any commutative ring.
* `Cslib.ForMathlib.Polynomial.Chebyshev.eval_T_three`: explicit cubic identity
  `(T R 3).eval x = 4 * x ^ 3 - 3 * x` over any commutative ring.
* `Cslib.ForMathlib.Polynomial.Chebyshev.chebSum_split`: exact splitting identity
  `chebSum c x = (Polynomial.Chebyshev.T R M).eval x * chebSum (chebQuot M c) x +
  chebSum (chebRem M c) x`.
-/

public section

open Polynomial Polynomial.Chebyshev

namespace Cslib.ForMathlib.Polynomial.Chebyshev

/-- **Growth of Chebyshev polynomials beyond `1`**: `T_n(1 + μ) ≥ 1 + n² μ` for `μ ≥ 0`. -/
theorem one_add_sq_mul_le_eval_T (n : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) :
    1 + n ^ 2 * μ ≤ (T ℝ n).eval (1 + μ) := by
  set a : ℕ → ℝ := fun k => (T ℝ k).eval (1 + μ)
  have hrec (k : ℕ) : a (k + 2) = 2 * (1 + μ) * a (k + 1) - a k := by
    simp only [a, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, T_add_two, eval_sub, eval_mul,
      eval_ofNat, eval_X]
  -- the increments grow: `a (k + 1) - a k ≥ (2k + 1) μ`
  suffices h : ∀ k : ℕ, 1 + k ^ 2 * μ ≤ a k ∧ (2 * k + 1) * μ ≤ a (k + 1) - a k from (h n).1
  intro k
  induction k with
  | zero => simp [a]
  | succ k ih =>
    obtain ⟨h₁, h₂⟩ := ih
    have h₃ : 1 + ((k + 1 : ℕ) : ℝ) ^ 2 * μ ≤ a (k + 1) := by cast_nlinarith
    refine ⟨h₃, ?_⟩
    have ha1 : 1 ≤ a (k + 1) := (le_add_of_nonneg_right (by positivity)).trans h₃
    have ha : μ ≤ μ * a (k + 1) := by nlinarith
    rw [hrec]
    cast_nlinarith

/-- Product-to-sum identity for evaluated Chebyshev polynomials of the first kind:
`2 * T_m(x) * T_k(x) = T_{m + k}(x) + T_{m - k}(x)`. -/
theorem eval_T_mul_T {R : Type*} [CommRing R] (m k : ℤ) (x : R) :
    2 * (T R m).eval x * (T R k).eval x = (T R (m + k)).eval x + (T R (m - k)).eval x := by
  simpa only [eval_mul, eval_add, eval_ofNat] using congrArg (eval x) (T_mul_T (R := R) m k)

/-- Explicit evaluation formula for the third Chebyshev polynomial of the first kind:
`T_3(x) = 4 * x ^ 3 - 3 * x`. -/
theorem eval_T_three {R : Type*} [CommRing R] (x : R) :
    (T R 3).eval x = 4 * x ^ 3 - 3 * x := by
  rw [show (3 : ℤ) = 1 + 2 from rfl, T_add_two, show (1 + 1 : ℤ) = 2 from rfl, T_two]
  simp only [T_one, eval_sub, eval_mul, eval_X, eval_pow, eval_ofNat, eval_one]
  ring

/-- Quotient Chebyshev coefficient vector of length `M` for splitting `c : Fin (2 * M) → R` at
`T_M`. -/
@[expose] def chebQuot {R : Type*} [CommRing R] (M : ℕ) (c : Fin (2 * M) → R) (r : Fin M) : R :=
  if r.val = 0 then c ⟨M, by have := r.isLt; omega⟩
  else (2 : R) * c ⟨M + r.val, by have := r.isLt; omega⟩

/-- Remainder Chebyshev coefficient vector of length `M` for splitting `c : Fin (2 * M) → R` at
`T_M`. -/
@[expose] def chebRem {R : Type*} [CommRing R] (M : ℕ) (c : Fin (2 * M) → R) (r : Fin M) : R :=
  if h0 : r.val = 0 then c ⟨0, by have := r.isLt; omega⟩
  else c ⟨r.val, by have := r.isLt; omega⟩ -
    c ⟨2 * M - r.val, Nat.sub_lt (by have := r.isLt; omega) (Nat.pos_of_ne_zero h0)⟩

/-- Evaluate the Chebyshev-basis expansion `∑ i : Fin N, c i * T_i(x)` in a commutative ring `R`. -/
@[expose] noncomputable def chebSum {R : Type*} [CommRing R] {N : ℕ} (c : Fin N → R) (x : R) : R :=
  ∑ i : Fin N, c i * (T R (i.val : ℤ)).eval x

/-- Exact splitting identity for a length-`2 * M` Chebyshev expansion over any commutative ring:
`chebSum c x = T_M(x) * chebSum (chebQuot M c) x + chebSum (chebRem M c) x`. -/
theorem chebSum_split {R : Type*} [CommRing R] {M : ℕ} (c : Fin (2 * M) → R) (x : R) :
    chebSum c x =
      (T R (M : ℤ)).eval x * chebSum (chebQuot M c) x + chebSum (chebRem M c) x := by
  cases M with
  | zero => simp [chebSum]
  | succ m =>
    have hsplit : chebSum c x =
        ∑ r : Fin (m + 1), c ⟨r.val, by omega⟩ * (T R (r.val : ℤ)).eval x +
        ∑ r : Fin (m + 1), c ⟨m + 1 + r.val, by omega⟩ *
          (T R ((m + 1 + r.val : ℕ) : ℤ)).eval x := by
      have hcast : ∀ f : Fin (2 * (m + 1)) → R,
          ∑ i : Fin (2 * (m + 1)), f i =
            ∑ i : Fin ((m + 1) + (m + 1)), f (Fin.cast (by omega) i) := fun f =>
        Fintype.sum_equiv (finCongr (by omega : 2 * (m + 1) = (m + 1) + (m + 1))) f
          (fun i => f (Fin.cast (by omega) i)) fun i => by simp
      rw [chebSum, hcast, Fin.sum_univ_add]
      rfl
    have hq : (T R ((m + 1 : ℕ) : ℤ)).eval x * chebSum (chebQuot (m + 1) c) x =
        c ⟨m + 1, by omega⟩ * (T R ((m + 1 : ℕ) : ℤ)).eval x +
        ∑ j : Fin m, (c ⟨m + 1 + (j.val + 1), by omega⟩ *
            (T R ((m + 1 + (j.val + 1) : ℕ) : ℤ)).eval x +
          c ⟨m + 1 + (j.val + 1), by omega⟩ *
            (T R ((m - j.val : ℕ) : ℤ)).eval x) := by
      rw [chebSum, Fin.sum_univ_succ, mul_add, Finset.mul_sum]
      simp only [chebQuot, Fin.val_zero, ↓reduceIte, Nat.cast_zero, T_zero, eval_one, mul_one,
        Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ => ?_
        have h : 2 * (T R ((m + 1 : ℕ) : ℤ)).eval x * (T R ((j.val + 1 : ℕ) : ℤ)).eval x =
            (T R ((m + 1 + (j.val + 1) : ℕ) : ℤ)).eval x + (T R ((m - j.val : ℕ) : ℤ)).eval x := by
          have hadd : ((m + 1 : ℕ) : ℤ) + ((j.val + 1 : ℕ) : ℤ) =
              ((m + 1 + (j.val + 1) : ℕ) : ℤ) := by omega
          have hsub : ((m + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ) = ((m - j.val : ℕ) : ℤ) := by
            have := j.isLt; omega
          simpa only [hadd, hsub] using eval_T_mul_T (R := R) (m + 1 : ℕ) (j.val + 1 : ℕ) x
        calc _ = c ⟨m + 1 + (j.val + 1), by omega⟩ *
              (2 * (T R ((m + 1 : ℕ) : ℤ)).eval x * (T R ((j.val + 1 : ℕ) : ℤ)).eval x) := by ring
          _ = _ := by rw [h, mul_add]
    have hr : chebSum (chebRem (m + 1) c) x =
        c ⟨0, by omega⟩ * (T R (0 : ℤ)).eval x +
        ∑ j : Fin m, (c ⟨j.val + 1, by omega⟩ * (T R ((j.val + 1 : ℕ) : ℤ)).eval x -
          c ⟨2 * (m + 1) - (j.val + 1), by omega⟩ * (T R ((j.val + 1 : ℕ) : ℤ)).eval x) := by
      rw [chebSum, Fin.sum_univ_succ]
      simp only [chebRem, Fin.val_zero, Nat.cast_zero, Fin.val_succ,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
      congr 1
      refine Finset.sum_congr rfl fun j _ => sub_mul _ _ _
    have hrev : ∑ j : Fin m, c ⟨m + 1 + (j.val + 1), by omega⟩ *
          (T R ((m - j.val : ℕ) : ℤ)).eval x =
        ∑ j : Fin m, c ⟨2 * (m + 1) - (j.val + 1), by omega⟩ *
          (T R ((j.val + 1 : ℕ) : ℤ)).eval x := by
      refine (Fintype.sum_equiv Fin.revPerm _ _ fun j => ?_).symm
      simp only [Fin.revPerm_apply, Fin.val_rev]
      have hj := j.isLt
      congr 2 <;> [congr 1; congr 1] <;> omega
    rw [hsplit, Fin.sum_univ_succ, Fin.sum_univ_succ, hq, hr, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, hrev]
    simp only [Fin.val_zero, Fin.val_succ, add_zero, Nat.cast_zero]
    ring

end Cslib.ForMathlib.Polynomial.Chebyshev
