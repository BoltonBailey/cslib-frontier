/-
Copyright (c) 2026 Aviv Bar Natan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aviv Bar Natan
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.HittingSet.Defs
public import CslibFrontier.Foundations.RingTheory.Derivation.Wronskian
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import Mathlib.RingTheory.PowerSeries.Log
import CslibFrontier.Foundations.Data.MvPolynomial.PDerivConst
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Foundations.RingTheory.PowerSeries.Constants
import CslibFrontier.Tactic.NatDegree
import CslibFrontier.Tactic.TotalDegree
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.Finiteness.Nilpotent

/-!
# Polynomial hitting sets for small partial-derivative spaces

Over a field `F` of characteristic zero, [Bhardwaj et al.][BhardwajEtAl2026] give an explicit
hitting set of size `poly (n, d, r)` for the `n`-variate polynomials of degree at most `d` that lie
in a space of dimension at most `r` closed under all partial derivatives; in particular for those
whose space of all partial derivatives has dimension at most `r`.

The construction substitutes the power series `Pᵢ = ln (1 + (i + 1) t)` (`logSeries`) for `xᵢ`.
Clearing the common denominator `Q = ∏ᵢ (1 + (i + 1) t)` (`logDenom`) yields polynomials
`bᵢ = (i + 1) Q / (1 + (i + 1) t)` (`logCoeff`) with `Q * Pᵢ' = bᵢ`, and a derivation
`D = Q ∂ₜ + ∑ᵢ bᵢ ∂ᵢ` (`logDeriv`) on `MvPolynomial (Fin n) F[X]` lifting `Q * d/dt` along the
substitution (`aeval_logDeriv`). From this derivation:

1. The series `Pᵢ` are algebraically independent over `F[t]` (`algebraicIndependent_logSeries`).
2. For any finite-dimensional derivative-closed space `V` of dimension `r`, the `D`-Wronskian of a
   basis of `V` is a polynomial in `t` alone of degree at most `n r ^ 2` (`exists_wronskian_eq_C`).
3. Consequently, for every nonzero `f ∈ V`, the power series `f (P)` is not divisible by
   `t ^ (n r ^ 2 + r)` (`not_X_pow_dvd_aeval_logSeries`), nor is `f (G)` on the truncated curve
   `logCurve` of degree `< n r ^ 2 + r` (`not_X_pow_dvd_aeval_logCurve`, `aeval_logCurve_ne_zero`).
4. Evaluating `f (G)` at `t = 0, 1, …, d (n r ^ 2 + r)` gives `logHittingSet` of at most
   `d (n r ^ 2 + r) + 1` points (`isHittingSet_logHittingSet`, `card_logHittingSet_le`), which
   specializes to sums of `s` `d`-th powers of linear forms (`isHittingSet_sum_pow`).

## Main definitions

* `logDenom`, `logCoeff`, `logSeries`: the denominator `Q`, numerator polynomials `bᵢ`, and series
  `ln (1 + (i + 1) t)`.
* `coeffDeriv`, `logDeriv`: the coefficient derivation `∂ₜ` and the lifted curve derivation `D`.
* `logCurve`: the truncated logarithmic curve.
* `logHittingSet`: the points of the curve at `t = 0, …, d (n r ^ 2 + r)`.

## Main results

* `logDenom_mul_derivative_logSeries`, `aeval_logDeriv`: differential equation and chain rule for
  the logarithmic curve.
* `algebraicIndependent_logSeries`: the series `ln (1 + (i + 1) t)` are algebraically independent
  over `F[t]`.
* `exists_wronskian_eq_C`: the `D`-Wronskian of a basis of a derivative-closed space lies in `F[t]`
  with degree at most `n * r ^ 2`.
* `not_X_pow_dvd_aeval_logSeries`, `not_X_pow_dvd_aeval_logCurve`, `aeval_logCurve_ne_zero`:
  Theorem 4.1 and Theorem 1.1 of [BhardwajEtAl2026].
* `isHittingSet_logHittingSet`, `card_logHittingSet_le`: the hitting set and its size.
* `isHittingSet_sum_pow`: sums of powers of linear forms.

## References

* [S. Bhardwaj, F. Lakhani, P. Mukhopadhyay, R. Saptharishi, P. Shastri,
  A. K. Sinhababu, *Hitting sets from derivations: Waring rank and noncommutative
  ABPs*][BhardwajEtAl2026], §2–§4, Lemmas 2.3–2.4, Lemma 3.1, Corollary 3.5, Theorems 1.1 and 4.1
-/

/-! ## The logarithmic curve and its derivation -/

@[expose] public section

open scoped Polynomial PowerSeries

namespace Cslib.Circuits.Arithmetic

open Finset

variable (F : Type*) [Field F] [CharZero F] (n : ℕ)

/-- The common denominator `Q = ∏ᵢ (1 + (i + 1) t)` of the derivatives of the logarithms. -/
noncomputable def logDenom : F[X] :=
  ∏ i : Fin n, (1 + Polynomial.C ((i : ℕ) + 1 : F) * Polynomial.X)

/-- The numerator `bᵢ = (i + 1) ∏_{j ≠ i} (1 + (j + 1) t)` of the derivative of the `i`-th
logarithm over the common denominator. -/
noncomputable def logCoeff (i : Fin n) : F[X] :=
  Polynomial.C ((i : ℕ) + 1 : F) *
    ∏ j ∈ univ.erase i, (1 + Polynomial.C ((j : ℕ) + 1 : F) * Polynomial.X)

/-- The power series `ln (1 + (i + 1) t)`. -/
noncomputable def logSeries (i : Fin n) : F⟦X⟧ :=
  PowerSeries.rescale ((i : ℕ) + 1 : F) (PowerSeries.log F)

variable {F n}

omit [CharZero F] in
theorem logCoeff_mul (i : Fin n) :
    logCoeff F n i * (1 + Polynomial.C ((i : ℕ) + 1 : F) * Polynomial.X) =
      Polynomial.C ((i : ℕ) + 1 : F) * logDenom F n := by
  rw [logCoeff, logDenom, ← mul_prod_erase univ _ (mem_univ i)]
  ring

/-- `Q * Pᵢ' = bᵢ`. -/
theorem logDenom_mul_derivative_logSeries (i : Fin n) :
    (logDenom F n : F⟦X⟧) * d⁄dX (logSeries F n i) = (logCoeff F n i : F⟦X⟧) := by
  have h₁ : d⁄dX (logSeries F n i) *
      (1 + PowerSeries.C ((i : ℕ) + 1 : F) * PowerSeries.X) = PowerSeries.C ((i : ℕ) + 1 : F) := by
    have h := congrArg (PowerSeries.rescale ((i : ℕ) + 1 : F))
      (PowerSeries.derivative_log_mul_one_add_X (A := F))
    rw [map_mul, map_add, map_one, PowerSeries.rescale_X] at h
    rw [logSeries, Cslib.ForMathlib.PowerSeries.derivative_rescale, Algebra.smul_def, mul_assoc, h,
      mul_one]
    rfl
  have h₂ := congrArg (fun p : F[X] => (p : F⟦X⟧)) (logCoeff_mul (F := F) i)
  simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_C,
    Polynomial.coe_X] at h₂
  apply mul_right_cancel₀ (b := 1 + PowerSeries.C ((i : ℕ) + 1 : F) * PowerSeries.X)
    fun h => by simpa using congrArg PowerSeries.constantCoeff h
  rw [mul_assoc, h₁, h₂, mul_comm]

section CoeffDeriv

variable {σ : Type*}

/-- The derivative of the coefficients of a polynomial with coefficients in `F[X]`. -/
noncomputable def coeffDerivFun (g : MvPolynomial σ F[X]) : MvPolynomial σ F[X] :=
  ∑ m ∈ g.support, MvPolynomial.monomial m (Polynomial.derivative (g.coeff m))

omit [CharZero F] in
theorem coeff_coeffDerivFun (g : MvPolynomial σ F[X]) (m : σ →₀ ℕ) :
    (coeffDerivFun g).coeff m = Polynomial.derivative (g.coeff m) := by
  classical
  simp only [coeffDerivFun, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]

/-- The derivation `∂ₜ` of `MvPolynomial σ F[X]` that differentiates every coefficient. -/
noncomputable def coeffDeriv : Derivation F (MvPolynomial σ F[X]) (MvPolynomial σ F[X]) :=
  Derivation.mk'
    { toFun := coeffDerivFun
      map_add' := fun p q => MvPolynomial.ext _ _ fun m => by simp [coeff_coeffDerivFun]
      map_smul' := fun c p => MvPolynomial.ext _ _ fun m => by simp [coeff_coeffDerivFun] }
    fun p q => MvPolynomial.ext _ _ fun m => by
      classical
      change (coeffDerivFun (p * q)).coeff m = (p * coeffDerivFun q + q * coeffDerivFun p).coeff m
      have hadd : (p * coeffDerivFun q + q * coeffDerivFun p).coeff m =
          (p * coeffDerivFun q).coeff m + (coeffDerivFun p * q).coeff m := by
        rw [mul_comm q]; simp
      rw [hadd]
      simp only [coeff_coeffDerivFun, MvPolynomial.coeff_mul, map_sum, Polynomial.derivative_mul,
        sum_add_distrib]
      exact add_comm _ _

omit [CharZero F] in
@[simp]
theorem coeff_coeffDeriv (g : MvPolynomial σ F[X]) (m : σ →₀ ℕ) :
    (coeffDeriv g).coeff m = Polynomial.derivative (g.coeff m) :=
  coeff_coeffDerivFun g m

omit [CharZero F] in
theorem coeffDeriv_C (a : F[X]) :
    coeffDeriv (MvPolynomial.C a : MvPolynomial σ F[X]) =
      MvPolynomial.C (Polynomial.derivative a) := by
  classical
  ext m
  rw [coeff_coeffDeriv, MvPolynomial.coeff_C, MvPolynomial.coeff_C]
  split_ifs <;> simp

omit [CharZero F] in
theorem coeffDeriv_X (i : σ) : coeffDeriv (MvPolynomial.X i : MvPolynomial σ F[X]) = 0 := by
  classical
  ext m
  rw [coeff_coeffDeriv, MvPolynomial.coeff_X]
  split_ifs <;> simp

end CoeffDeriv

variable (F n) in
/-- The derivation `D = Q ∂ₜ + ∑ᵢ bᵢ ∂ᵢ` of `MvPolynomial (Fin n) F[X]`. -/
noncomputable def logDeriv :
    Derivation F (MvPolynomial (Fin n) F[X]) (MvPolynomial (Fin n) F[X]) :=
  (MvPolynomial.C (logDenom F n) : MvPolynomial (Fin n) F[X]) • coeffDeriv +
    ∑ i, (MvPolynomial.C (logCoeff F n i) : MvPolynomial (Fin n) F[X]) •
      (MvPolynomial.pderiv (R := F[X]) (σ := Fin n) i).restrictScalars F

omit [CharZero F] in
theorem logDeriv_apply (g : MvPolynomial (Fin n) F[X]) :
    logDeriv F n g = MvPolynomial.C (logDenom F n) * coeffDeriv g +
      ∑ i, MvPolynomial.C (logCoeff F n i) * MvPolynomial.pderiv i g := by
  classical
  rw [logDeriv, add_apply, smul_apply, smul_eq_mul]
  congr 1
  induction (univ : Finset (Fin n)) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, add_apply, ih, smul_apply, smul_eq_mul]
    rfl

omit [CharZero F] in
theorem logDeriv_C (a : F[X]) :
    logDeriv F n (MvPolynomial.C a) = MvPolynomial.C (logDenom F n * Polynomial.derivative a) := by
  simp [logDeriv_apply, coeffDeriv_C]

omit [CharZero F] in
theorem logDeriv_X (i : Fin n) :
    logDeriv F n (MvPolynomial.X i) = MvPolynomial.C (logCoeff F n i) := by
  classical
  simp [logDeriv_apply, coeffDeriv_X, MvPolynomial.pderiv_X, Pi.single_apply]

omit [CharZero F] in
/-- The coefficients of `D g`. -/
theorem coeff_logDeriv (g : MvPolynomial (Fin n) F[X]) (m : Fin n →₀ ℕ) :
    (logDeriv F n g).coeff m = logDenom F n * Polynomial.derivative (g.coeff m) +
      ∑ i, logCoeff F n i * (g.coeff (m + Finsupp.single i 1) * (m i + 1)) := by
  simp [logDeriv_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_pderiv]

omit [CharZero F] in
/-- `D` commutes with the partial derivatives in `x`. -/
theorem logDeriv_pderiv (i : Fin n) (g : MvPolynomial (Fin n) F[X]) :
    logDeriv F n (MvPolynomial.pderiv i g) = MvPolynomial.pderiv i (logDeriv F n g) := by
  refine MvPolynomial.ext _ _ fun m => ?_
  rw [coeff_logDeriv, MvPolynomial.coeff_pderiv (logDeriv F n g) m, coeff_logDeriv,
    MvPolynomial.coeff_pderiv g m, add_mul, sum_mul, Polynomial.derivative_mul,
    show Polynomial.derivative ((m i : F[X]) + 1) = 0 by simp, mul_zero, add_zero]
  refine congrArg₂ _ (by ring) (sum_congr rfl fun j _ => ?_)
  rw [MvPolynomial.coeff_pderiv, add_right_comm m (Finsupp.single j 1) (Finsupp.single i 1)]
  by_cases hij : j = i
  · subst hij
    simp only [add_apply, Finsupp.single_eq_same]
    push_cast
    ring
  · simp only [add_apply, Finsupp.single_eq_of_ne hij,
      Finsupp.single_eq_of_ne (Ne.symm hij), add_zero]
    ring

/-- The chain rule: `D` lifts `Q * d/dt` along the substitution of the logarithms. -/
theorem aeval_logDeriv (g : MvPolynomial (Fin n) F[X]) :
    MvPolynomial.aeval (logSeries F n) (logDeriv F n g) =
      (logDenom F n : F⟦X⟧) * d⁄dX (MvPolynomial.aeval (logSeries F n) g) := by
  have halg (a : F[X]) : algebraMap F[X] F⟦X⟧ a = (a : F⟦X⟧) := by
    simp [PowerSeries.algebraMap_apply']
  induction g using MvPolynomial.induction_on with
  | C => simp [logDeriv_C, halg, PowerSeries.derivative_coe]
  | add _ _ hp hq => simp [hp, hq, mul_add]
  | mul_X p i hp =>
    rw [Derivation.leibniz, map_add, smul_eq_mul, smul_eq_mul, map_mul, map_mul, hp, logDeriv_X,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X, halg, map_mul, Derivation.leibniz,
      ← logDenom_mul_derivative_logSeries]
    simp only [smul_eq_mul, MvPolynomial.aeval_X]
    ring

end Cslib.Circuits.Arithmetic

end

/-! ## Algebraic independence of the logarithms -/

public section

open scoped Polynomial PowerSeries

namespace Cslib.Circuits.Arithmetic

open Finset Polynomial

variable {F : Type*} [Field F] [CharZero F] {n : ℕ}

/-- The derivative of a rational function `γ / α` has no simple pole: if `Q = (t - a) * R` has a
simple root at `a` and `Q * (γ / α)' = S`, then `S` vanishes at `a`. -/
private theorem eval_eq_zero_of_mul_wronskian {a : F} {R α γ S : F[X]} (hR : R.eval a ≠ 0)
    (hα : α ≠ 0)
    (h : (X - C a) * R * (α * derivative γ - derivative α * γ) = α ^ 2 * S) : S.eval a = 0 := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · have hS : S = 0 := by simpa [hα] using h.symm
    rw [hS, eval_zero]
  obtain ⟨α₀, hα', hα₀⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd α hα a
  obtain ⟨γ₀, hγ', hγ₀⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd γ hγ a
  generalize rootMultiplicity a α = p at hα'
  generalize rootMultiplicity a γ = q at hγ'
  subst hα' hγ'
  rw [dvd_iff_isRoot, IsRoot] at hα₀ hγ₀
  have hL (k : ℕ) : (X - C a) * derivative ((X - C a) ^ k) = (k : F[X]) * (X - C a) ^ k := by
    cases k with
    | zero => simp
    | succ k => rw [derivative_X_sub_C_pow, Nat.add_sub_cancel, pow_succ, C_eq_natCast]; ring
  have key : R * (X - C a) ^ (p + q) * (((q : F[X]) - (p : F[X])) * (α₀ * γ₀) +
      (X - C a) * (α₀ * derivative γ₀ - derivative α₀ * γ₀)) =
      (X - C a) ^ (2 * p) * (α₀ ^ 2 * S) := by
    simp only [derivative_mul] at h
    linear_combination h - R * (X - C a) ^ p * α₀ * γ₀ * hL q + R * α₀ * (X - C a) ^ q * γ₀ * hL p
  have hX : (X - C a : F[X]) ≠ 0 := X_sub_C_ne_zero a
  rcases le_or_gt p q with hpq | hpq
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpq
    have h' := congrArg (eval a) (mul_left_cancel₀ (pow_ne_zero (2 * p) hX)
      (b := R * (X - C a) ^ k * ((k : F[X]) * (α₀ * γ₀) +
        (X - C a) * (α₀ * derivative γ₀ - derivative α₀ * γ₀))) (by
        rw [← key]; push_cast; ring))
    cases k <;> simpa [hα₀] using h'.symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hpq
    have h' := congrArg (eval a) (mul_left_cancel₀ (pow_ne_zero (2 * q + k + 1) hX)
      (b := R * (-((k : F[X]) + 1) * (α₀ * γ₀) +
        (X - C a) * (α₀ * derivative γ₀ - derivative α₀ * γ₀)))
      (c := (X - C a) ^ (k + 1) * (α₀ ^ 2 * S)) (by
        have := key
        push_cast at this
        linear_combination this))
    have hk : -((k : F) + 1) = 0 := by simpa [hR, hα₀, hγ₀] using h'
    exact (Nat.cast_add_one_ne_zero k (neg_eq_zero.1 hk)).elim

/-- `Q` has a simple root at `-1 / (i + 1)`, with cofactor `bᵢ`. -/
private theorem logDenom_eq (i : Fin n) :
    logDenom F n = (X - C (-((i : ℕ) + 1 : F)⁻¹)) * logCoeff F n i := by
  have hi : ((i : ℕ) + 1 : F) ≠ 0 := Nat.cast_add_one_ne_zero i
  have h : C ((i : ℕ) + 1 : F) * (X - C (-((i : ℕ) + 1 : F)⁻¹)) = 1 + C ((i : ℕ) + 1 : F) * X := by
    rw [mul_sub, ← C_mul, mul_neg, mul_inv_cancel₀ hi]
    simp [add_comm]
  refine mul_left_cancel₀ (C_ne_zero.2 hi) ?_
  rw [← logCoeff_mul, ← h]
  ring

/-- Among the `bⱼ`, only `bᵢ` does not vanish at `-1 / (i + 1)`. -/
private theorem eval_logCoeff_eq_zero_iff (i j : Fin n) :
    (logCoeff F n j).eval (-((i : ℕ) + 1 : F)⁻¹) = 0 ↔ j ≠ i := by
  have hi : ((i : ℕ) + 1 : F) ≠ 0 := Nat.cast_add_one_ne_zero i
  have h (k : Fin n) : 1 + ((k : ℕ) + 1 : F) * (-((i : ℕ) + 1 : F)⁻¹) = 0 ↔ k = i := by
    rw [mul_neg, ← sub_eq_add_neg, sub_eq_zero, eq_comm, mul_inv_eq_one₀ hi, add_left_inj,
      Nat.cast_inj, Fin.val_inj]
  rw [logCoeff, eval_mul, eval_C, eval_prod, mul_eq_zero, prod_eq_zero_iff]
  simp only [eval_add, eval_one, eval_mul, eval_C, eval_X, h, mem_erase, mem_univ, and_true]
  simp [Nat.cast_add_one_ne_zero, ne_comm]

/-- The inductive form of `algebraicIndependent_logSeries`: a polynomial of degree less than `d`
in `x` that vanishes at the logarithms is zero. -/
private theorem eq_zero_of_aeval_logSeries (d : ℕ) (g : MvPolynomial (Fin n) F[X])
    (hd : ∀ m, d ≤ m.degree → g.coeff m = 0)
    (hg : MvPolynomial.aeval (logSeries F n) g = 0) : g = 0 := by
  induction d generalizing g with
  | zero => exact MvPolynomial.ext _ _ fun m => hd m (Nat.zero_le _)
  | succ d ihd =>
  let topCount (g : MvPolynomial (Fin n) F[X]) := #{m ∈ g.support | m.degree = d}
  induction g using (_root_.measure topCount).wf.induction
  rename_i g ih
  by_cases htop : ∀ m, m.degree = d → g.coeff m = 0
  · exact ihd g (fun m hm => hm.eq_or_lt.elim (fun h => htop m h.symm) (hd m)) hg
  exfalso
  push Not at htop
  obtain ⟨m₀, hm₀, hα⟩ := htop
  set α := g.coeff m₀ with hαdef
  -- The coefficients of `D g` and of `α * D g - Q * α' * g` in degree at least `d`.
  have hD (m : Fin n →₀ ℕ) (hm : d ≤ m.degree) : (logDeriv F n g).coeff m =
      logDenom F n * derivative (g.coeff m) := by
    rw [coeff_logDeriv, sum_eq_zero fun i _ => ?_, add_zero]
    rw [hd _ (by rw [map_add, Finsupp.degree_single]; omega), zero_mul, mul_zero]
  have hcoeff (m : Fin n →₀ ℕ) : (MvPolynomial.C α * logDeriv F n g -
      MvPolynomial.C (logDenom F n * derivative α) * g).coeff m =
      α * (logDeriv F n g).coeff m - logDenom F n * derivative α * g.coeff m := by
    rw [AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_C_mul]
  -- By minimality, `α * D g = Q * α' * g`.
  have hmin : MvPolynomial.C α * logDeriv F n g -
      MvPolynomial.C (logDenom F n * derivative α) * g = 0 := by
    refine ih _ ?_ (fun m hm => ?_) (by simp [aeval_logDeriv, hg])
    · refine (card_le_card fun m hm => ?_).trans_lt
        (card_erase_lt_of_mem (mem_filter.2 ⟨MvPolynomial.mem_support_iff.2 hα, hm₀⟩))
      simp only [mem_filter, mem_erase, MvPolynomial.mem_support_iff, hcoeff] at hm ⊢
      obtain ⟨hm, hmd⟩ := hm
      rw [hD m hmd.ge] at hm
      refine ⟨fun h => hm ?_, fun h => hm ?_, hmd⟩
      · rw [h]; ring
      · rw [h]; simp
    · rw [hcoeff, hD m (Nat.le_of_succ_le hm), hd m hm]
      simp
  have H (m : Fin n →₀ ℕ) :
      α * (logDeriv F n g).coeff m = logDenom F n * derivative α * g.coeff m := by
    rw [← sub_eq_zero, ← hcoeff, hmin]
    simp
  have hQ : logDenom F n ≠ 0 := prod_ne_zero_iff.2 fun i _ h => by
    simpa using congrArg (eval 0) h
  -- In degree `d`, the coefficients of `g` are constant multiples of `α`.
  have hconst (m : Fin n →₀ ℕ) (hm : m.degree = d) : ∃ c : F, g.coeff m = c • α := by
    have h := H m
    rw [hD m hm.ge] at h
    have h' : α * derivative (g.coeff m) = g.coeff m * derivative α :=
      mul_left_cancel₀ hQ (by linear_combination h)
    obtain ⟨c, hc⟩ := PowerSeries.exists_eq_smul_of_mul_derivative_eq
      (a := (g.coeff m : F⟦X⟧)) (b := (α : F⟦X⟧)) (Polynomial.coe_eq_zero_iff.not.2 hα) (by
        rw [PowerSeries.derivative_coe, PowerSeries.derivative_coe, ← Polynomial.coe_mul,
          ← Polynomial.coe_mul, h'])
    exact ⟨c, Polynomial.coe_injective F (by rw [hc, Polynomial.coe_smul])⟩
  choose! c hc using hconst
  rcases eq_or_ne m₀ 0 with rfl | hne
  · -- `d = 0`: then `g = α` is a nonzero polynomial in `t`.
    rw [map_zero] at hm₀
    subst hm₀
    have hgα : g = MvPolynomial.C α := MvPolynomial.ext _ _ fun m => by
      rw [MvPolynomial.coeff_C]
      split_ifs with h
      · rw [h]
      · exact hd m (Nat.pos_of_ne_zero fun h0 => h ((Finsupp.degree_eq_zero_iff m).1 h0))
    rw [hgα, MvPolynomial.aeval_C] at hg
    exact hα (by simpa [PowerSeries.algebraMap_apply'] using hg)
  -- `d ≥ 1`: compare the coefficients at a monomial `m` of degree `d - 1` below `m₀`.
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hne
  have hm := Finsupp.sub_add_single_one_cancel hi
  set m := m₀ - Finsupp.single i 1
  have hdeg (j : Fin n) : (m + Finsupp.single j 1).degree = d := by
    rw [← hm₀, ← hm, map_add, map_add, Finsupp.degree_single, Finsupp.degree_single]
  have h := H m
  rw [coeff_logDeriv] at h
  have hsum (j : Fin n) : logCoeff F n j * (g.coeff (m + Finsupp.single j 1) * (m j + 1)) =
      α * (logCoeff F n j * C (c (m + Finsupp.single j 1) * (m j + 1))) := by
    rw [hc _ (hdeg j), smul_eq_C_mul, C_mul, C_add, C_1, C_eq_natCast]
    ring
  simp only [hsum, ← mul_sum] at h
  have h0 := eval_eq_zero_of_mul_wronskian (a := -((i : ℕ) + 1 : F)⁻¹)
    (mt (eval_logCoeff_eq_zero_iff i i).1 (by simp)) hα
    (S := -∑ j, logCoeff F n j * C (c (m + Finsupp.single j 1) * (m j + 1)))
    (γ := g.coeff m) (by rw [← logDenom_eq]; linear_combination h)
  rw [eval_neg, neg_eq_zero, eval_finsetSum, sum_eq_single i (fun j _ hj => by
    rw [eval_mul, (eval_logCoeff_eq_zero_iff i j).2 hj, zero_mul]) (by simp), hm, eval_mul,
    eval_C, mul_eq_zero, mul_eq_zero] at h0
  rcases h0 with h0 | h0 | h0
  · exact (eval_logCoeff_eq_zero_iff i i).1 h0 rfl
  · exact hα (by rw [hαdef, hc m₀ hm₀, h0, zero_smul])
  · exact Nat.cast_add_one_ne_zero _ h0

/-- Lemmas 2.3 and 2.4 of the source: the power series `ln (1 + (i + 1) t)` are algebraically
independent over `F[t]`. -/
theorem algebraicIndependent_logSeries (F : Type*) [Field F] [CharZero F] (n : ℕ) :
    AlgebraicIndependent F[X] (logSeries F n) :=
  (injective_iff_map_eq_zero _).2 fun g hg =>
    eq_zero_of_aeval_logSeries (g.totalDegree + 1) g (fun m hm =>
      by_contra fun h => (Nat.lt_of_succ_le hm).not_ge <| by
        simpa [Finsupp.degree_apply, Finsupp.sum] using
          MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 h)) hg

end Cslib.Circuits.Arithmetic

end

/-! ## The Wronskian of a derivative-closed space -/

public section

open scoped Polynomial

namespace Cslib.Circuits.Arithmetic

open Finset Matrix

variable {F : Type*} [Field F] [CharZero F] {n : ℕ}

omit [CharZero F] in
private theorem natDegree_logDenom_le : (logDenom F n).natDegree ≤ n := by
  nat_degree [logDenom]

omit [CharZero F] in
private theorem natDegree_logCoeff_le (i : Fin n) : (logCoeff F n i).natDegree ≤ n := by
  nat_degree [logCoeff]

omit [CharZero F] in
/-- `D` raises the degree in `t` of every coefficient by at most `n`. -/
private theorem natDegree_coeff_logDeriv_le {g : MvPolynomial (Fin n) F[X]} {k : ℕ}
    (h : ∀ μ, (g.coeff μ).natDegree ≤ k) (μ : Fin n →₀ ℕ) :
    ((logDeriv F n g).coeff μ).natDegree ≤ k + n := by
  have := natDegree_logDenom_le (F := F) (n := n)
  have := natDegree_logCoeff_le (F := F) (n := n)
  nat_degree [coeff_logDeriv]

omit [CharZero F] in
private theorem natDegree_coeff_iterate_logDeriv_le (p : MvPolynomial (Fin n) F) (m : ℕ)
    (μ : Fin n →₀ ℕ) :
    (((logDeriv F n)^[m] (MvPolynomial.map (algebraMap F F[X]) p)).coeff μ).natDegree ≤ m * n := by
  induction m generalizing μ with
  | zero => simp [MvPolynomial.coeff_map]
  | succ m ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    exact natDegree_coeff_logDeriv_le ih μ

omit [CharZero F] in
/-- The degree of a determinant over `F[X]` is at most the sum of the degree bounds of its
rows. -/
private theorem natDegree_det_le {r : ℕ} (N : Matrix (Fin r) (Fin r) F[X]) (b : Fin r → ℕ)
    (h : ∀ i j, (N i j).natDegree ≤ b i) : N.det.natDegree ≤ ∑ i, b i := by
  nat_degree [det_apply']
  exact (Equiv.sum_comp _ b).le

variable {V : Submodule F (MvPolynomial (Fin n) F)}
  (hV : ∀ i, ∀ p ∈ V, MvPolynomial.pderiv i p ∈ V)

/-- The restriction of a partial derivative to a closed space. -/
private noncomputable def pderivRestrict (i : Fin n) : V →ₗ[F] V :=
  (MvPolynomial.pderiv (R := F) (σ := Fin n) i).toLinearMap.restrict fun p hp => hV i p hp

omit [CharZero F] in
include hV in
private theorem trace_pderivRestrict [Module.Finite F V] (i : Fin n) :
    LinearMap.trace F V (pderivRestrict hV i) = 0 := by
  refine (LinearMap.isNilpotent_trace_of_isNilpotent ?_).eq_zero
  rw [Module.End.isNilpotent_iff_of_finite]
  intro v
  refine ⟨(v : MvPolynomial (Fin n) F).totalDegree + 1, Subtype.ext ?_⟩
  have h : Function.Semiconj (fun u : V => (u : MvPolynomial (Fin n) F))
      (pderivRestrict hV i) (MvPolynomial.pderiv i) := fun _ => rfl
  rw [pow_apply_eq_iterate, Submodule.coe_zero]
  exact (h.iterate_right _ v).trans (MvPolynomial.iterate_pderiv_eq_zero i (Nat.lt_succ_self _))

include hV in
/-- The `D`-Wronskian of a basis of a derivative-closed space is a polynomial in `t` alone, of
degree at most `n * r ^ 2`. -/
theorem exists_wronskian_eq_C [Module.Finite F V] {r : ℕ} (g : Module.Basis (Fin r) F V) :
    ∃ w : F[X], w.natDegree ≤ n * r ^ 2 ∧
      Cslib.ForMathlib.Derivation.wronskian (logDeriv F n)
        (fun j => MvPolynomial.map (algebraMap F F[X]) (g j : MvPolynomial (Fin n) F)) =
        MvPolynomial.C w := by
  classical
  set G : Fin r → MvPolynomial (Fin n) F[X] :=
    fun j => MvPolynomial.map (algebraMap F F[X]) (g j : MvPolynomial (Fin n) F) with hG
  set M := (logDeriv F n).wronskianMatrix G with hM
  -- every partial derivative kills the determinant
  have hpd (i : Fin n) : MvPolynomial.pderiv i M.det = 0 := by
    set T := LinearMap.toMatrix g g (pderivRestrict hV i) with hT
    have hcomm (m : ℕ) (x : MvPolynomial (Fin n) F[X]) :
        MvPolynomial.pderiv i ((logDeriv F n)^[m] x) =
          (logDeriv F n)^[m] (MvPolynomial.pderiv i x) := by
      induction m generalizing x with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply, ih, ← logDeriv_pderiv,
          ← Function.iterate_succ_apply]
    have hbasis (j : Fin r) : MvPolynomial.pderiv i (G j) = ∑ k, T k j • G k := by
      have h₁ : (MvPolynomial.pderiv i (g j : MvPolynomial (Fin n) F)) =
          ∑ k, T k j • (g k : MvPolynomial (Fin n) F) := by
        have h := congrArg (Subtype.val) (g.sum_repr (pderivRestrict hV i (g j)))
        simp only [Submodule.coe_sum, Submodule.coe_smul] at h
        rw [← (show ((pderivRestrict hV i (g j) : V) : MvPolynomial (Fin n) F) =
          MvPolynomial.pderiv i (g j : MvPolynomial (Fin n) F) from rfl), ← h]
        exact sum_congr rfl fun k _ => by rw [hT, LinearMap.toMatrix_apply]
      rw [hG]
      simp only [MvPolynomial.pderiv_map, h₁, map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.map_C]
      exact sum_congr rfl fun k _ => by
        rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F F[X] (MvPolynomial (Fin n) F[X]),
          MvPolynomial.algebraMap_eq]
    have hlin (m j : Fin r) : MvPolynomial.pderiv i (M m j) =
        ∑ k, (algebraMap F (MvPolynomial (Fin n) F[X]) (T k j)) • M m k := by
      have hiter : ∀ (m : ℕ) (x : MvPolynomial (Fin n) F[X]),
          ((logDeriv F n : MvPolynomial (Fin n) F[X] →ₗ[F] MvPolynomial (Fin n) F[X]) ^ m) x =
            (logDeriv F n)^[m] x := fun m x => pow_apply_eq_iterate _ m x
      change MvPolynomial.pderiv i ((logDeriv F n)^[m] (G j)) = _
      rw [hcomm, hbasis, ← hiter, map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [smul_eq_mul, map_smul, hiter, Algebra.smul_def]
      rfl
    rw [Derivation.map_det (MvPolynomial.pderiv i :
      Derivation F[X] (MvPolynomial (Fin n) F[X]) (MvPolynomial (Fin n) F[X])) M]
    have hcol (j : Fin r) : (M.updateCol j fun m => MvPolynomial.pderiv i (M m j)).det =
        algebraMap F (MvPolynomial (Fin n) F[X]) (T j j) * M.det := by
      have h := det_updateCol_sum M j fun k => algebraMap F (MvPolynomial (Fin n) F[X]) (T k j)
      rw [smul_eq_mul] at h
      rw [← h]
      exact congrArg det (congrArg (M.updateCol j) (funext fun m => hlin m j))
    rw [sum_congr rfl fun j _ => hcol j, ← sum_mul, ← map_sum]
    have htr : ∑ j, T j j = 0 := (LinearMap.trace_eq_matrix_trace F g _).symm.trans
      (trace_pderivRestrict hV i)
    rw [htr, map_zero, zero_mul]
  refine ⟨MvPolynomial.constantCoeff M.det, ?_, MvPolynomial.eq_C_of_pderiv_eq_zero hpd⟩
  -- the constant coefficient is a determinant over `F[X]`
  rw [RingHom.map_det]
  refine (natDegree_det_le _ (fun m : Fin r => (m : ℕ) * n) fun m j => ?_).trans ?_
  · exact natDegree_coeff_iterate_logDeriv_le (g j : MvPolynomial (Fin n) F) m 0
  · calc ∑ m : Fin r, (m : ℕ) * n ≤ ∑ _m : Fin r, r * n :=
          sum_le_sum fun m _ => Nat.mul_le_mul_right n m.isLt.le
      _ = n * r ^ 2 := by simp; ring

end Cslib.Circuits.Arithmetic

end

/-! ## Order of vanishing on the logarithmic curve -/

public section

open scoped Polynomial PowerSeries

namespace Cslib.Circuits.Arithmetic

open Finset Matrix

variable {F : Type*} [Field F] [CharZero F] {n : ℕ}

variable (F n) in
/-- The derivation `δ = Q * d/dt` of power series. -/
private noncomputable def logDelta : Derivation F F⟦X⟧ F⟦X⟧ :=
  (logDenom F n : F⟦X⟧) • (PowerSeries.derivative : Derivation F F⟦X⟧ F⟦X⟧)

omit [CharZero F] in
private theorem logDelta_apply (h : F⟦X⟧) : logDelta F n h = (logDenom F n : F⟦X⟧) * d⁄dX h :=
  rfl

omit [CharZero F] in
private theorem coe_logDenom_ne_zero : (logDenom F n : F⟦X⟧) ≠ 0 := by
  rw [Ne, ← Polynomial.coe_zero, Polynomial.coe_inj, logDenom, prod_eq_zero_iff]
  rintro ⟨i, -, hi⟩
  simpa using congrArg (fun p : F[X] => p.coeff 0) hi

private theorem logDelta_const (a b : F⟦X⟧) (hb : b ≠ 0)
    (h : b * logDelta F n a = a * logDelta F n b) : ∃ c : F, a = c • b := by
  refine PowerSeries.exists_eq_smul_of_mul_derivative_eq hb
    (mul_left_cancel₀ (coe_logDenom_ne_zero (F := F) (n := n)) ?_)
  rw [logDelta_apply, logDelta_apply] at h
  linear_combination h

omit [CharZero F] in
private theorem X_pow_dvd_iterate_logDelta (m : ℕ) :
    ∀ {B : ℕ} {h : F⟦X⟧}, PowerSeries.X ^ B ∣ h →
      PowerSeries.X ^ (B - m) ∣ (logDelta F n)^[m] h := by
  induction m with
  | zero => intro B h hB; simpa using hB
  | succ m ih =>
    intro B h hB
    rw [Function.iterate_succ_apply', logDelta_apply, Nat.sub_succ]
    exact Dvd.dvd.mul_left (PowerSeries.X_pow_dvd_derivative (ih hB)) _

/-- The substitution of the logarithms into a polynomial over `F` factors through polynomials
with coefficients in `F[X]`. -/
private theorem aeval_map_algebraMap (f : MvPolynomial (Fin n) F) :
    MvPolynomial.aeval (logSeries F n) (MvPolynomial.map (algebraMap F F[X]) f) =
      MvPolynomial.aeval (logSeries F n) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C,
      ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | mul_X p i hp => rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, hp]

variable {V : Submodule F (MvPolynomial (Fin n) F)}

/-- **Theorem 4.1 of the source.** For a nonzero `f` in a derivative-closed space `V` of finite
dimension `r`, the series `f (ln (1 + t), …, ln (1 + n t))` is not divisible by
`t ^ (n r ^ 2 + r)`. -/
theorem not_X_pow_dvd_aeval_logSeries (hindep : AlgebraicIndependent F[X] (logSeries F n))
    (hV : ∀ i, ∀ p ∈ V, MvPolynomial.pderiv i p ∈ V) [Module.Finite F V]
    {f : MvPolynomial (Fin n) F} (hf : f ∈ V) (hf0 : f ≠ 0) :
    ¬ PowerSeries.X ^ (n * Module.finrank F V ^ 2 + Module.finrank F V) ∣
      MvPolynomial.aeval (logSeries F n) f := by
  classical
  intro hdvd
  set r := Module.finrank F V with hr
  let g : Module.Basis (Fin r) F V := Module.finBasis F V
  obtain ⟨w, hwdeg, hW⟩ := exists_wronskian_eq_C hV g
  set Ψ : MvPolynomial (Fin n) F →ₐ[F] F⟦X⟧ := MvPolynomial.aeval (logSeries F n) with hΨ
  set h : Fin r → F⟦X⟧ := fun j => Ψ (g j : MvPolynomial (Fin n) F) with hh
  have hstep : Function.Semiconj (MvPolynomial.aeval (logSeries F n)) (logDeriv F n)
      (logDelta F n) := fun x => by rw [logDelta_apply, aeval_logDeriv]
  have hiter (m : ℕ) (x : MvPolynomial (Fin n) F[X]) :
      MvPolynomial.aeval (logSeries F n) ((logDeriv F n)^[m] x) =
        (logDelta F n)^[m] (MvPolynomial.aeval (logSeries F n) x) :=
    hstep.iterate_right m x
  -- the Wronskian of the series is the polynomial `w`
  have hWh : Cslib.ForMathlib.Derivation.wronskian (logDelta F n) h = (w : F⟦X⟧) := by
    have h₁ := congrArg (MvPolynomial.aeval (logSeries F n)) hW
    rw [MvPolynomial.aeval_C, Cslib.ForMathlib.Derivation.wronskian, AlgHom.map_det] at h₁
    rw [Cslib.ForMathlib.Derivation.wronskian,
      ← (show algebraMap F[X] F⟦X⟧ w = (w : F⟦X⟧) by
      simp [PowerSeries.algebraMap_apply']), ← h₁]
    refine congrArg det (Matrix.ext fun m j => ?_)
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Derivation.wronskianMatrix,
      Matrix.of_apply, hiter, aeval_map_algebraMap]
    rfl
  -- the series are linearly independent
  have hΨinj : Function.Injective Ψ := fun p q hpq => by
    have h₁ : MvPolynomial.aeval (logSeries F n) (MvPolynomial.map (algebraMap F F[X]) p) =
        MvPolynomial.aeval (logSeries F n) (MvPolynomial.map (algebraMap F F[X]) q) := by
      rw [aeval_map_algebraMap, aeval_map_algebraMap]; exact hpq
    exact MvPolynomial.map_injective _ (algebraMap F F[X]).injective (hindep h₁)
  have hind : LinearIndependent F h :=
    g.linearIndependent.map' (Ψ.toLinearMap ∘ₗ V.subtype)
      (LinearMap.ker_eq_bot.2 (hΨinj.comp V.injective_subtype))
  have hwne : (w : F⟦X⟧) ≠ 0 :=
    hWh ▸ Derivation.wronskian_ne_zero (logDelta F n) logDelta_const hind
  -- expand `f` in the basis
  set u := g.repr ⟨f, hf⟩ with hu
  have hfu : Ψ f = ∑ j, u j • h j := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul] using
      (congrArg (fun v : V => Ψ (v : MvPolynomial (Fin n) F)) (g.sum_repr ⟨f, hf⟩)).symm
  obtain ⟨j₀, hj₀⟩ : ∃ j, u j ≠ 0 := by
    by_contra hall
    refine hf0 (hΨinj ?_)
    rw [hfu, map_zero]
    exact sum_eq_zero fun j _ => by rw [not_not.1 fun hj => hall ⟨j, hj⟩, zero_smul]
  -- a column of the Wronskian matrix is replaced by the derivatives of `f (P)`
  set k := n * r ^ 2 + 1 with hk
  have hcol (m : Fin r) : PowerSeries.X ^ k ∣ (logDelta F n)^[m] (Ψ f) := by
    refine (pow_dvd_pow _ ?_).trans (X_pow_dvd_iterate_logDelta m hdvd)
    have := m.isLt
    omega
  choose c hc using hcol
  have hlin (m : Fin r) : (logDelta F n)^[m] (Ψ f) =
      ∑ j, algebraMap F F⟦X⟧ (u j) • (logDelta F n).wronskianMatrix h m j := by
    have hpow : ∀ x : F⟦X⟧, ((logDelta F n : F⟦X⟧ →ₗ[F] F⟦X⟧) ^ (m : ℕ)) x =
        (logDelta F n)^[m] x := fun x => pow_apply_eq_iterate _ _ x
    rw [← hpow, hfu, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, hpow, smul_eq_mul, ← Algebra.smul_def]
    rfl
  have hdet : (((logDelta F n).wronskianMatrix h).updateCol j₀
      fun m => (logDelta F n)^[m] (Ψ f)).det = algebraMap F F⟦X⟧ (u j₀) * (w : F⟦X⟧) := by
    have h₀ := det_updateCol_sum ((logDelta F n).wronskianMatrix h) j₀
      fun j => algebraMap F F⟦X⟧ (u j)
    rw [← hWh, Cslib.ForMathlib.Derivation.wronskian, ← smul_eq_mul, ← h₀]
    exact congrArg det (congrArg _ (funext hlin))
  have hdvdw : PowerSeries.X ^ k ∣ (w : F⟦X⟧) := by
    refine ((isUnit_iff_ne_zero.2 hj₀).map (algebraMap F F⟦X⟧)).dvd_mul_left.1 ?_
    rw [← hdet, show (fun m : Fin r => (logDelta F n)^[m] (Ψ f)) =
      (PowerSeries.X : F⟦X⟧) ^ k • c from
      funext fun m => by rw [hc m, Pi.smul_apply, smul_eq_mul], det_updateCol_smul]
    exact dvd_mul_right _ _
  -- but `w` is a nonzero polynomial of degree less than `k`
  refine hwne ?_
  rw [← Polynomial.coe_zero, Polynomial.coe_inj]
  ext d
  rw [Polynomial.coeff_zero]
  by_cases hd : d < k
  · simpa only [Polynomial.coeff_coe] using PowerSeries.X_pow_dvd_iff.1 hdvdw d hd
  · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end Cslib.Circuits.Arithmetic

end

/-! ## Truncated logarithmic curve and hitting sets -/

@[expose] public section

open scoped Polynomial PowerSeries

namespace Cslib.Circuits.Arithmetic

open Finset

variable (F : Type*) [Field F] [CharZero F] (n : ℕ)

/-- The logarithmic curve truncated below degree `B`. -/
noncomputable def logCurve (B : ℕ) (i : Fin n) : F[X] := PowerSeries.trunc B (logSeries F n i)

open scoped Classical in
/-- The points of the truncated logarithmic curve at `t = 0, 1, …, d * (n * r ^ 2 + r)`. -/
noncomputable def logHittingSet (r d : ℕ) : Finset (Fin n → F) :=
  (range (d * (n * r ^ 2 + r) + 1)).image fun (k : ℕ) (i : Fin n) =>
    (logCurve F n (n * r ^ 2 + r) i).eval (k : F)

variable {F n}

theorem card_logHittingSet_le (r d : ℕ) :
    (logHittingSet F n r d).card ≤ d * (n * r ^ 2 + r) + 1 := by
  classical
  exact card_image_le.trans_eq (card_range _)

/-- Truncating the curve changes `f` of the curve only by a multiple of `t ^ B`. -/
private theorem X_pow_dvd_aeval_logCurve_sub (B : ℕ) (f : MvPolynomial (Fin n) F) :
    (PowerSeries.X : F⟦X⟧) ^ B ∣
      ((MvPolynomial.aeval (logCurve F n B) f : F[X]) : F⟦X⟧) -
        MvPolynomial.aeval (logSeries F n) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq =>
    rw [map_add, map_add, Polynomial.coe_add, add_sub_add_comm]
    exact dvd_add hp hq
  | mul_X p i hp =>
    rw [map_mul, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Polynomial.coe_mul]
    have hi : (PowerSeries.X : F⟦X⟧) ^ B ∣
        ((logCurve F n B i : F[X]) : F⟦X⟧) - logSeries F n i :=
      PowerSeries.X_pow_dvd_iff.mpr fun m hm => by
        rw [map_sub, Polynomial.coeff_coe, logCurve, PowerSeries.coeff_trunc, ite_eq_left hm,
          sub_self]
    convert dvd_add (hi.mul_left ((MvPolynomial.aeval (logCurve F n B) p : F[X]) : F⟦X⟧))
      (hp.mul_right (logSeries F n i)) using 1
    ring

variable {V : Submodule F (MvPolynomial (Fin n) F)}

/-- A nonzero polynomial in a derivative-closed space of dimension at most `r` does not vanish to
order `n * r ^ 2 + r` on the logarithmic curve truncated below that degree. -/
theorem not_X_pow_dvd_aeval_logCurve (hV : ∀ i, ∀ p ∈ V, MvPolynomial.pderiv i p ∈ V)
    [Module.Finite F V] {r : ℕ} (hr : Module.finrank F V ≤ r) {f : MvPolynomial (Fin n) F}
    (hf : f ∈ V) (hf0 : f ≠ 0) :
    ¬ (Polynomial.X : F[X]) ^ (n * r ^ 2 + r) ∣
      MvPolynomial.aeval (logCurve F n (n * r ^ 2 + r)) f := by
  rintro ⟨q, hq⟩
  have h := X_pow_dvd_aeval_logCurve_sub (n * r ^ 2 + r) f
  rw [hq, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X,
    dvd_sub_right (dvd_mul_right _ _)] at h
  refine not_X_pow_dvd_aeval_logSeries (algebraicIndependent_logSeries F n) hV hf hf0
    ((pow_dvd_pow _ ?_).trans h)
  gcongr

/-- **Theorem 1.1 of the source.** A nonzero polynomial in a derivative-closed space of dimension
at most `r` does not vanish on the logarithmic curve truncated below degree `n * r ^ 2 + r`. -/
theorem aeval_logCurve_ne_zero (hV : ∀ i, ∀ p ∈ V, MvPolynomial.pderiv i p ∈ V)
    [Module.Finite F V] {r : ℕ} (hr : Module.finrank F V ≤ r) {f : MvPolynomial (Fin n) F}
    (hf : f ∈ V) (hf0 : f ≠ 0) :
    MvPolynomial.aeval (logCurve F n (n * r ^ 2 + r)) f ≠ 0 :=
  fun h0 => not_X_pow_dvd_aeval_logCurve hV hr hf hf0 (h0 ▸ dvd_zero _)

/-- The logarithmic curve truncated below degree `B` has coordinates of degree at most `B`. -/
theorem natDegree_logCurve_le (B : ℕ) (i : Fin n) : (logCurve F n B i).natDegree ≤ B := by
  rw [logCurve]
  cases B with
  | zero => simp
  | succ B => exact (PowerSeries.natDegree_trunc_lt _ B).le

/-- The points of the logarithmic curve form a hitting set for the polynomials of degree at most
`d` that lie in a derivative-closed space of dimension at most `r`. -/
theorem isHittingSet_logHittingSet (r d : ℕ) :
    IsHittingSet (logHittingSet F n r d)
      {f | f.totalDegree ≤ d ∧ ∃ V : Submodule F (MvPolynomial (Fin n) F),
        (∀ i, ∀ p ∈ V, MvPolynomial.pderiv i p ∈ V) ∧ Module.Finite F V ∧
          Module.finrank F V ≤ r ∧ f ∈ V} := by
  rintro f ⟨hd, V, hV, hfin, hr, hf⟩ hf0
  classical
  set B := n * r ^ 2 + r
  by_contra hall
  refine aeval_logCurve_ne_zero hV hr hf hf0
    (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      ((range (d * B + 1)).image fun k : ℕ => (k : F)) (fun x hx => ?_) ?_)
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
    rw [Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval]
    exact not_not.1 fun h => hall ⟨_, mem_image.2 ⟨k, hk, rfl⟩, h⟩
  · rw [card_image_of_injective _ Nat.cast_injective, card_range]
    exact Nat.lt_succ_of_le
      ((MvPolynomial.natDegree_aeval_le_mul (natDegree_logCurve_le B) f).trans
        (Nat.mul_le_mul_right _ hd))

/-- Sums of `s` `d`-th powers of linear forms in `n` variables have a hitting set of
`d * (n * (s * (d + 1)) ^ 2 + s * (d + 1)) + 1` points. -/
theorem isHittingSet_sum_pow (s d : ℕ) :
    IsHittingSet (logHittingSet F n (s * (d + 1)) d)
      {f | ∃ (c : Fin s → F) (a : Fin s → Fin n → F),
        f = ∑ k, c k • (∑ i, a k i • MvPolynomial.X i) ^ d} := by
  rintro f ⟨c, a, rfl⟩ hf0
  classical
  set ℓ : Fin s → MvPolynomial (Fin n) F := fun k => ∑ i, a k i • MvPolynomial.X i with hℓ
  set b : Fin s × Fin (d + 1) → MvPolynomial (Fin n) F := fun ke => ℓ ke.1 ^ (ke.2 : ℕ) with hb
  set V := Submodule.span F (Set.range b) with hVdef
  have hmem (k : Fin s) (e : ℕ) (he : e ≤ d) : ℓ k ^ e ∈ V :=
    Submodule.subset_span ⟨(k, ⟨e, Nat.lt_succ_of_le he⟩), rfl⟩
  have hpd (i : Fin n) (k : Fin s) : MvPolynomial.pderiv i (ℓ k) = MvPolynomial.C (a k i) := by
    simp only [hℓ, map_sum, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_C_mul,
      MvPolynomial.pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
    simp
  refine isHittingSet_logHittingSet (s * (d + 1)) d _ ⟨?_, V, ?_, ?_, ?_, ?_⟩ hf0
  · total_degree
  · intro i p hp
    refine Submodule.span_induction (p := fun q _ => MvPolynomial.pderiv i q ∈ V) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨⟨k, e⟩, rfl⟩
      simp only [hb, Derivation.leibniz_pow, hpd]
      refine V.smul_of_tower_mem _ ?_
      rw [smul_eq_mul, mul_comm, ← MvPolynomial.smul_eq_C_mul]
      exact V.smul_mem _ (hmem k _ (by have := e.isLt; omega))
    · simp
    · intro x y _ _ hx hy; rw [map_add]; exact V.add_mem hx hy
    · intro r x _ hx; rw [Derivation.map_smul]; exact V.smul_mem _ hx
  · exact Module.Finite.span_of_finite F (Set.finite_range b)
  · exact (finrank_range_le_card b).trans_eq (by simp)
  · exact V.sum_mem fun k _ => V.smul_mem _ (hmem k d le_rfl)

end Cslib.Circuits.Arithmetic

end
