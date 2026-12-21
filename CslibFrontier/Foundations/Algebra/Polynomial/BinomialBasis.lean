/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, binomial polynomial basis)

public import CslibFrontier.Init
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.Ring

/-!
# Falling-factorial binomial polynomial basis `C(X, t)`

Defines the univariate binomial basis polynomial
`Polynomial.binomPoly K t = C ((t.factorial : ℕ) : K)⁻¹ * descPochhammer K t` over a field `K`
together with its degree, leading coefficient, natural-number evaluation (`C(m, t)`), Pascal and
shift recurrences, and basis expansion theorem (`Polynomial.exists_coeffs_eq_sum_binomPoly`).

## Main definitions

* `Polynomial.binomPoly`: the `t`-th falling-factorial binomial basis polynomial
  `(X * (X - 1) * … * (X - t + 1)) / t!` in `K[X]`.

## Main results

* `Polynomial.natDegree_binomPoly_le`, `Polynomial.natDegree_binomPoly`: degree bounds and exact
  degree in characteristic zero.
* `Polynomial.coeff_binomPoly_self`, `Polynomial.leadingCoeff_binomPoly`: top coefficient `(t!)⁻¹`.
* `Polynomial.eval_binomPoly_natCast`, `Polynomial.eval_binomPoly_natCast_of_charZero`:
  evaluation at `m : ℕ` gives `m.choose t`.
* `Polynomial.X_mul_binomPoly`, `Polynomial.X_mul_binomPoly_comp_sub_one`,
  `Polynomial.binomPoly_comp_add_one`: shift and Pascal recurrences in characteristic zero.
* `Polynomial.exists_coeffs_eq_sum_binomPoly`: every polynomial of degree at most `s` expands in
  the binomial basis `{binomPoly K t | t ≤ s}` when `1, …, s` are nonzero in `K`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

public section

namespace Polynomial

/-- The `t`-th falling-factorial binomial basis polynomial `(X * (X - 1) * … * (X - t + 1)) / t!`
in `K[X]`. When `1, …, t` are nonzero in `K`, evaluating at `m : ℕ` yields `C(m, t)`. -/
@[expose] noncomputable def binomPoly (K : Type*) [Field K] (t : ℕ) : K[X] :=
  C ((t.factorial : ℕ) : K)⁻¹ * descPochhammer K t

@[simp] theorem binomPoly_zero (K : Type*) [Field K] : binomPoly K 0 = 1 := by
  simp [binomPoly]

@[simp] theorem binomPoly_one (K : Type*) [Field K] : binomPoly K 1 = X := by
  simp [binomPoly]

theorem natDegree_binomPoly_le (K : Type*) [Field K] (t : ℕ) :
    (binomPoly K t).natDegree ≤ t :=
  (natDegree_C_mul_le _ _).trans (descPochhammer_natDegree K t).le

theorem coeff_binomPoly_self (K : Type*) [Field K] (t : ℕ) :
    (binomPoly K t).coeff t = ((t.factorial : ℕ) : K)⁻¹ := by
  simpa only [binomPoly, coeff_C_mul, mul_one, descPochhammer_natDegree] using
    congrArg (((t.factorial : ℕ) : K)⁻¹ * ·) (monic_descPochhammer K t).coeff_natDegree

theorem natDegree_binomPoly {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    (binomPoly K t).natDegree = t := by
  rw [binomPoly, natDegree_C_mul (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero t))),
    descPochhammer_natDegree]

theorem leadingCoeff_binomPoly {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    (binomPoly K t).leadingCoeff = ((t.factorial : ℕ) : K)⁻¹ := by
  rw [leadingCoeff, natDegree_binomPoly, coeff_binomPoly_self]

theorem eval_binomPoly_zero {K : Type*} [Field K] (t : ℕ) :
    (binomPoly K t).eval 0 = if t = 0 then 1 else 0 := by
  cases t <;> simp [binomPoly]

private theorem cast_factorial_ne_zero {K : Type*} [Field K] {t : ℕ}
    (ht : ∀ j : ℕ, 0 < j → j ≤ t → (j : K) ≠ 0) :
    ((t.factorial : ℕ) : K) ≠ 0 := by
  induction t with
  | zero => simp
  | succ t ih => exact Nat.factorial_succ t ▸ Nat.cast_mul (α := K) _ _ ▸
      mul_ne_zero (ht _ (Nat.succ_pos t) le_rfl) (ih fun j hj0 hjt => ht j hj0 (by omega))

theorem eval_binomPoly_natCast {K : Type*} [Field K] {t : ℕ}
    (ht : ∀ j : ℕ, 0 < j → j ≤ t → (j : K) ≠ 0) (m : ℕ) :
    (binomPoly K t).eval (m : K) = ((m.choose t : ℕ) : K) := by
  rw [binomPoly, eval_mul, eval_C, descPochhammer_eval_eq_descFactorial,
    Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
    inv_mul_cancel_left₀ (cast_factorial_ne_zero ht)]

theorem eval_binomPoly_natCast_of_charZero {K : Type*} [Field K] [CharZero K] (t m : ℕ) :
    (binomPoly K t).eval (m : K) = ((m.choose t : ℕ) : K) :=
  eval_binomPoly_natCast (fun _ hj0 _ => Nat.cast_ne_zero.mpr hj0.ne') m

theorem eval_binomPoly_one {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    (binomPoly K t).eval 1 = if t ≤ 1 then 1 else 0 := by
  rw [← Nat.cast_one, eval_binomPoly_natCast_of_charZero]
  rcases t with _ | _ | t <;> simp [Nat.choose_eq_zero_of_lt]

private theorem factorial_inv_mul_succ {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    (((t + 1).factorial : ℕ) : K)⁻¹ * ((t : K) + 1) = ((t.factorial : ℕ) : K)⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_inv_rev,
    inv_mul_cancel_right₀ (by exact_mod_cast Nat.succ_ne_zero t : (t : K) + 1 ≠ 0)]

theorem X_mul_binomPoly {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    X * binomPoly K t =
      C ((t : K) + 1) * binomPoly K (t + 1) + C (t : K) * binomPoly K t := by
  rw [binomPoly, binomPoly, descPochhammer_succ_right, C_eq_natCast,
    ← mul_assoc (C ((t : K) + 1)), ← C_mul, mul_comm ((t : K) + 1), factorial_inv_mul_succ]
  ring

theorem X_mul_binomPoly_comp_sub_one {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    X * (binomPoly K t).comp (X - 1) = C ((t : K) + 1) * binomPoly K (t + 1) := by
  rw [binomPoly, binomPoly, mul_comp, C_comp, descPochhammer_succ_left,
    ← mul_assoc (C ((t : K) + 1)), ← C_mul, mul_comm ((t : K) + 1), factorial_inv_mul_succ]
  ring

theorem binomPoly_comp_add_one {K : Type*} [Field K] [CharZero K] (t : ℕ) :
    (binomPoly K (t + 1)).comp (X + 1) = binomPoly K (t + 1) + binomPoly K t := by
  have hsub := congrArg (·.comp (X + 1)) (descPochhammer_succ_comp_X_sub_one K t)
  simp only [comp_assoc, sub_comp, X_comp, one_comp, add_sub_cancel_right, comp_X, smul_eq_mul,
    mul_comp, add_comp, natCast_comp] at hsub
  rw [binomPoly, binomPoly, mul_comp, C_comp, eq_add_of_sub_eq hsub.symm, mul_add,
    ← C_eq_natCast, ← C_1, ← C_add, ← mul_assoc, ← C_mul, factorial_inv_mul_succ]

/-- Every polynomial `f : K[X]` of degree at most `s`, where `1, …, s` are nonzero in `K`, expands
in the binomial basis `{binomPoly K t | t ≤ s}` [FranklWilson1981] [Frankl1990]. -/
theorem exists_coeffs_eq_sum_binomPoly {K : Type*} [Field K] :
    ∀ (s : ℕ) (f : K[X]), f.natDegree ≤ s → (∀ j : ℕ, 0 < j → j ≤ s → (j : K) ≠ 0) →
      ∃ c : ℕ → K, f = ∑ t ∈ Finset.range (s + 1), C (c t) * binomPoly K t := fun s => by
  induction s with
  | zero => exact fun f hdeg _ => ⟨fun _ => f.coeff 0, by
      rw [Finset.sum_range_one, binomPoly_zero, mul_one, ← eq_C_of_natDegree_le_zero hdeg]⟩
  | succ s ih =>
    intro f hdeg hs
    let a : K := f.coeff (s + 1) * (((s + 1).factorial : ℕ) : K)
    obtain ⟨c', hc'⟩ := ih (f - C a * binomPoly K (s + 1))
      (natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hgt
      · simp only [coeff_sub, coeff_C_mul, coeff_binomPoly_self, a,
          mul_inv_cancel_right₀ (cast_factorial_ne_zero hs), sub_self]
      · simp only [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt hgt),
          coeff_eq_zero_of_natDegree_lt ((natDegree_binomPoly_le K (s + 1)).trans_lt hgt),
          mul_zero, sub_zero]) fun j hj0 hjs => hs j hj0 (Nat.le_succ_of_le hjs)
    exact ⟨Function.update c' (s + 1) a, (eq_add_of_sub_eq hc').trans <| Eq.symm <| by
      rw [Finset.sum_range_succ, Function.update_self,
        Finset.sum_congr rfl fun t ht => by rw [Function.update_of_ne (Finset.mem_range.mp ht).ne]]⟩

end Polynomial
