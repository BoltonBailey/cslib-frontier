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
  apply mul_right_cancel₀ (b := 1 + PowerSeries.C ((i : ℕ) + 1 : F) * PowerSeries.X)
    fun h => by simpa using congrArg PowerSeries.constantCoeff h
  have h₁ := congrArg (PowerSeries.rescale ((i : ℕ) + 1 : F))
    (PowerSeries.derivative_log_mul_one_add_X (A := F))
  rw [map_mul, map_add, map_one, PowerSeries.rescale_X] at h₁
  rw [logSeries, Cslib.ForMathlib.PowerSeries.derivative_rescale, Algebra.smul_def, mul_assoc,
    mul_assoc, h₁, mul_one, mul_comm]
  change PowerSeries.C ((i : ℕ) + 1 : F) * _ = _
  simpa only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_C,
    Polynomial.coe_X] using (congrArg ((↑) : F[X] → F⟦X⟧) (logCoeff_mul (F := F) i)).symm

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
  split_ifs with h <;> simp_all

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
  simp [MvPolynomial.coeff_C, apply_ite Polynomial.derivative]

omit [CharZero F] in
theorem coeffDeriv_X (i : σ) : coeffDeriv (MvPolynomial.X i : MvPolynomial σ F[X]) = 0 := by
  classical
  ext m
  simp [MvPolynomial.coeff_X, apply_ite Polynomial.derivative]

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
  rw [logDeriv, add_apply, smul_apply, smul_eq_mul]
  exact congrArg _ ((LinearMap.congr_fun (Derivation.coe_sum_linearMap univ _) g).trans
    (by simp [LinearMap.sum_apply, smul_eq_mul]))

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
  simp only [coeff_logDeriv, MvPolynomial.coeff_pderiv, add_mul, sum_mul, Polynomial.derivative_mul,
    Polynomial.derivative_add, Polynomial.derivative_natCast, Polynomial.derivative_one, add_zero,
    mul_zero]
  refine congrArg₂ _ (by ring) (sum_congr rfl fun j _ => ?_)
  rw [add_right_comm m (Finsupp.single j 1)]
  by_cases hij : j = i <;> simp [hij, Ne.symm] <;> ring

/-- The chain rule: `D` lifts `Q * d/dt` along the substitution of the logarithms. -/
theorem aeval_logDeriv (g : MvPolynomial (Fin n) F[X]) :
    MvPolynomial.aeval (logSeries F n) (logDeriv F n g) =
      (logDenom F n : F⟦X⟧) * d⁄dX (MvPolynomial.aeval (logSeries F n) g) := by
  induction g using MvPolynomial.induction_on with
  | C => simp [logDeriv_C, PowerSeries.algebraMap_apply', PowerSeries.derivative_coe]
  | add _ _ hp hq => simp [hp, hq, mul_add]
  | mul_X p i hp =>
    simp only [Derivation.leibniz, map_add, map_mul, smul_eq_mul, hp, logDeriv_X,
      MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      show algebraMap F[X] F⟦X⟧ (logCoeff F n i) = (logCoeff F n i : F⟦X⟧) by
        simp [PowerSeries.algebraMap_apply'], ← logDenom_mul_derivative_logSeries]
    ring

end Cslib.Circuits.Arithmetic

end

/-! ## Algebraic independence of the logarithms -/

public section

open scoped Polynomial PowerSeries

namespace Cslib.Circuits.Arithmetic

open Finset Polynomial
open Cslib.ForMathlib.PowerSeries (exists_eq_smul_of_mul_derivative_eq)

variable {F : Type*} [Field F] [CharZero F] {n : ℕ}

/-- The derivative of a rational function `γ / α` has no simple pole: if `Q = (t - a) * R` has a
simple root at `a` and `Q * (γ / α)' = S`, then `S` vanishes at `a`. -/
private theorem eval_eq_zero_of_mul_wronskian {a : F} {R α γ S : F[X]} (hR : R.eval a ≠ 0)
    (hα : α ≠ 0)
    (h : (X - C a) * R * (α * derivative γ - derivative α * γ) = α ^ 2 * S) : S.eval a = 0 := by
  by_contra hS
  rcases eq_or_ne γ 0 with rfl | hγ
  · exact hS (by simp [show S = 0 by simpa [hα] using h.symm])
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
  set D := ((q : F[X]) - (p : F[X])) * (α₀ * γ₀) +
    (X - C a) * (α₀ * derivative γ₀ - derivative α₀ * γ₀)
  have key : R * (X - C a) ^ (p + q) * D = (X - C a) ^ (2 * p) * (α₀ ^ 2 * S) := by
    simp only [derivative_mul] at h
    linear_combination h - R * (X - C a) ^ p * α₀ * γ₀ * hL q + R * α₀ * (X - C a) ^ q * γ₀ * hL p
  have hRHS : (α₀ ^ 2 * S).eval a ≠ 0 := by simp [hα₀, hS]
  have hne : (X - C a) ^ (2 * p) * (α₀ ^ 2 * S) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero a)) fun h0 => hRHS (by simp [h0])
  have hrm := congrArg (rootMultiplicity a) key
  simp only [rootMultiplicity_mul (key.symm ▸ hne),
    rootMultiplicity_mul (left_ne_zero_of_mul (key.symm ▸ hne)), rootMultiplicity_mul hne,
    rootMultiplicity_X_sub_C_pow, rootMultiplicity_eq_zero hR, rootMultiplicity_eq_zero hRHS] at hrm
  have : rootMultiplicity a D = 0 ↔ p ≠ q := by
    rw [rootMultiplicity_eq_zero_iff, IsRoot]
    simp [right_ne_zero_of_mul (key.symm ▸ hne), D, hα₀, hγ₀, sub_eq_zero, eq_comm]
  grind

/-- `Q` has a simple root at `-1 / (i + 1)`, with cofactor `bᵢ`. -/
private theorem logDenom_eq (i : Fin n) :
    logDenom F n = (X - C (-((i : ℕ) + 1 : F)⁻¹)) * logCoeff F n i := by
  have hi : ((i : ℕ) + 1 : F) ≠ 0 := Nat.cast_add_one_ne_zero i
  refine mul_left_cancel₀ (C_ne_zero.2 hi) ?_
  rw [← logCoeff_mul, ← mul_assoc, mul_sub, ← C_mul, mul_neg, mul_inv_cancel₀ hi]
  simp only [C_neg, map_one, sub_neg_eq_add, add_comm]
  ring

/-- Among the `bⱼ`, only `bᵢ` does not vanish at `-1 / (i + 1)`. -/
private theorem eval_logCoeff_eq_zero_iff (i j : Fin n) :
    (logCoeff F n j).eval (-((i : ℕ) + 1 : F)⁻¹) = 0 ↔ j ≠ i := by
  have h (k : Fin n) : 1 + -(((k : ℕ) + 1 : F) * ((i : ℕ) + 1 : F)⁻¹) = 0 ↔ k = i := by
    rw [← sub_eq_add_neg, sub_eq_zero, eq_comm,
      mul_inv_eq_one₀ (Nat.cast_add_one_ne_zero i), add_left_inj, Nat.cast_inj, Fin.val_inj]
  simp [logCoeff, eval_prod, prod_eq_zero_iff, h, Nat.cast_add_one_ne_zero, ne_comm]

/-- The inductive form of `algebraicIndependent_logSeries`: a polynomial of degree less than `d`
in `x` that vanishes at the logarithms is zero. -/
private theorem eq_zero_of_aeval_logSeries (d : ℕ) (g : MvPolynomial (Fin n) F[X])
    (hd : ∀ m, d ≤ m.degree → g.coeff m = 0)
    (hg : MvPolynomial.aeval (logSeries F n) g = 0) : g = 0 := by
  induction d generalizing g with
  | zero => exact MvPolynomial.ext _ _ fun m => hd m (Nat.zero_le _)
  | succ d ihd =>
  induction g using (_root_.measure fun g : MvPolynomial (Fin n) F[X] =>
      #{m ∈ g.support | m.degree = d}).wf.induction with | h g ih =>
  by_cases htop : ∀ m, m.degree = d → g.coeff m = 0
  · exact ihd g (fun m hm => hm.eq_or_lt.elim (fun h => htop m h.symm) (hd m)) hg
  exfalso
  obtain ⟨m₀, hm₀, hα⟩ : ∃ m, m.degree = d ∧ g.coeff m ≠ 0 := by simpa using htop
  set α := g.coeff m₀ with hαdef
  have hD (m : Fin n →₀ ℕ) (hm : d ≤ m.degree) : (logDeriv F n g).coeff m =
      logDenom F n * derivative (g.coeff m) := by
    rw [coeff_logDeriv, sum_eq_zero fun i _ => by
      simp [hd (m + Finsupp.single i 1) (by rw [map_add, Finsupp.degree_single]; omega)], add_zero]
  set g' := MvPolynomial.C α * logDeriv F n g - MvPolynomial.C (logDenom F n * derivative α) * g
  have hcoeff (m : Fin n →₀ ℕ) : g'.coeff m =
      α * (logDeriv F n g).coeff m - logDenom F n * derivative α * g.coeff m := by
    simp only [g', AddMonoidAlgebra.coeff_sub_apply, MvPolynomial.coeff_C_mul]
  -- By minimality, `α * D g = Q * α' * g`.
  have hmin : g' = 0 := ih g' (card_lt_card <| (ssubset_iff_of_subset fun m hm => by
      simp only [mem_filter, MvPolynomial.mem_support_iff, hcoeff] at hm ⊢
      exact ⟨fun h => hm.1 (by simp [hD m hm.2.ge, h]), hm.2⟩).2
    ⟨m₀, by simp [hm₀, ← hαdef, hα], by simp [hcoeff, hD m₀ hm₀.ge, ← hαdef, mul_comm α]⟩)
    (fun m hm => by simp [hcoeff, hD m (Nat.le_of_succ_le hm), hd m hm])
    (by simp [g', aeval_logDeriv, hg])
  have H (m : Fin n →₀ ℕ) :
      α * (logDeriv F n g).coeff m = logDenom F n * derivative α * g.coeff m :=
    sub_eq_zero.1 (by rw [← hcoeff, hmin]; rfl)
  -- In degree `d`, the coefficients of `g` are constant multiples of `α`.
  have hconst (m : Fin n →₀ ℕ) (hm : m.degree = d) : ∃ c : F, g.coeff m = c • α := by
    obtain ⟨c, hc⟩ := exists_eq_smul_of_mul_derivative_eq
      (a := (g.coeff m : F⟦X⟧)) (b := (α : F⟦X⟧)) (Polynomial.coe_eq_zero_iff.not.2 hα) <| by
        simp only [PowerSeries.derivative_coe, ← Polynomial.coe_mul]
        exact congrArg _ (mul_left_cancel₀ (a := logDenom F n)
          (fun h => by simpa [logDenom, eval_prod] using congrArg (eval 0) h)
          (by linear_combination H m - α * hD m hm.ge))
    exact ⟨c, Polynomial.coe_injective F (by simpa [Polynomial.coe_smul] using hc)⟩
  choose! c hc using hconst
  rcases eq_or_ne m₀ 0 with rfl | hne
  · have hgα : g = MvPolynomial.C α := MvPolynomial.ext _ _ fun m => by
      by_cases hm : m = 0
      · simp [hm, MvPolynomial.coeff_C, ← hαdef]
      · simp only [MvPolynomial.coeff_C, hm, ↓reduceIte]
        exact hd m (by simp [← hm₀, Nat.one_le_iff_ne_zero, Finsupp.degree_eq_zero_iff, hm])
    exact hα (by simpa [hgα, PowerSeries.algebraMap_apply'] using hg)
  -- `d ≥ 1`: compare the coefficients at a monomial `m` of degree `d - 1` below `m₀`.
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 hne
  have hm := Finsupp.sub_add_single_one_cancel hi
  set m := m₀ - Finsupp.single i 1
  have h0 := eval_eq_zero_of_mul_wronskian (a := -((i : ℕ) + 1 : F)⁻¹)
    (mt (eval_logCoeff_eq_zero_iff i i).1 (by simp)) hα
    (S := -∑ j, logCoeff F n j * C (c (m + Finsupp.single j 1)) * (m j + 1))
    (γ := g.coeff m) <| by
      have hsum : ∑ j, logCoeff F n j * (g.coeff (m + Finsupp.single j 1) * (m j + 1)) =
          α * ∑ j, logCoeff F n j * C (c (m + Finsupp.single j 1)) * (m j + 1) := by
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by
          rw [hc _ (by simp [← hm₀, ← hm]), smul_eq_C_mul]
          ring
      rw [← logDenom_eq]
      linear_combination H m - α * coeff_logDeriv g m - α * hsum
  rw [eval_neg, neg_eq_zero, eval_finsetSum, sum_eq_single i (fun j _ hj => by
    simp [(eval_logCoeff_eq_zero_iff i j).2 hj]) (by simp), hm] at h0
  simp [eval_logCoeff_eq_zero_iff, show c m₀ ≠ 0 from fun h =>
    hα (by rw [hαdef, hc m₀ hm₀, h, zero_smul]), Nat.cast_add_one_ne_zero] at h0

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
private theorem natDegree_coeff_iterate_logDeriv_le (p : MvPolynomial (Fin n) F) (m : ℕ)
    (μ : Fin n →₀ ℕ) :
    (((logDeriv F n)^[m] (MvPolynomial.map (algebraMap F F[X]) p)).coeff μ).natDegree ≤ m * n := by
  induction m generalizing μ with
  | zero => simp [MvPolynomial.coeff_map]
  | succ m ih =>
    rw [Function.iterate_succ_apply', Nat.succ_mul]
    nat_degree [coeff_logDeriv, logDenom, logCoeff]

variable {V : Submodule F (MvPolynomial (Fin n) F)}
  (hV : ∀ i, ∀ p ∈ V, MvPolynomial.pderiv i p ∈ V)

/-- The restriction of a partial derivative to a closed space. -/
private noncomputable def pderivRestrict (i : Fin n) : V →ₗ[F] V :=
  (MvPolynomial.pderiv (R := F) (σ := Fin n) i).toLinearMap.restrict fun p hp => hV i p hp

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
    fun j => MvPolynomial.map (algebraMap F F[X]) (g j : MvPolynomial (Fin n) F)
  set M := (logDeriv F n).wronskianMatrix G
  -- every partial derivative kills the determinant
  have hpd (i : Fin n) : MvPolynomial.pderiv i M.det = 0 := by
    set T := LinearMap.toMatrix g g (pderivRestrict hV i)
    have hbasis (j : Fin r) : MvPolynomial.pderiv i (G j) = ∑ k, T k j • G k := by
      have h₁ := (congrArg Subtype.val (g.sum_repr (pderivRestrict hV i (g j)))).symm
      simp only [Submodule.coe_sum, Submodule.coe_smul] at h₁
      simp [G, MvPolynomial.pderiv_map,
        show MvPolynomial.pderiv i (g j : MvPolynomial (Fin n) F) = _ from h₁, T,
        LinearMap.toMatrix_apply, Algebra.smul_def, IsScalarTower.algebraMap_apply F F[X],
        MvPolynomial.algebraMap_eq]
    have hlin (m j : Fin r) : MvPolynomial.pderiv i (M m j) =
        ∑ k, algebraMap F (MvPolynomial (Fin n) F[X]) (T k j) • M m k := by
      change MvPolynomial.pderiv i ((logDeriv F n)^[m] (G j)) = _
      rw [Function.Commute.iterate_right (fun x => (logDeriv_pderiv i x).symm) m, hbasis]
      change (logDeriv F n).toLinearMap^[m] _ = _
      rw [← pow_apply_eq_iterate (logDeriv F n).toLinearMap, map_sum]
      simp_rw [map_smul, pow_apply_eq_iterate, M, Derivation.wronskianMatrix, Matrix.of_apply,
        smul_eq_mul, Algebra.smul_def]
      rfl
    have hnil : IsNilpotent (pderivRestrict hV i) :=
      Module.End.isNilpotent_iff_of_finite.2 fun v =>
        ⟨(v : MvPolynomial (Fin n) F).totalDegree + 1, Subtype.ext <|
          (congrArg Subtype.val (pow_apply_eq_iterate _ _ v)).trans <|
            (Function.Semiconj.iterate_right (f := Subtype.val) (fun _ => rfl) _ v).trans
              (MvPolynomial.iterate_pderiv_eq_zero i (Nat.lt_succ_self _))⟩
    rw [Derivation.map_det (MvPolynomial.pderiv i) M, sum_congr rfl fun j _ => by
        simpa [funext fun m => hlin m j] using
          det_updateCol_sum M j fun k => algebraMap F (MvPolynomial (Fin n) F[X]) (T k j),
      ← sum_mul, ← map_sum, ← map_sum, show ∑ j, T j j = Matrix.trace T from rfl,
      ← LinearMap.trace_eq_matrix_trace F g,
      (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero, map_zero, map_zero, zero_mul]
  refine ⟨MvPolynomial.constantCoeff M.det, ?_, MvPolynomial.eq_C_of_pderiv_eq_zero hpd⟩
  refine le_trans (b := ∑ m : Fin r, (m : ℕ) * n) ?_
    ((sum_le_sum fun m _ => Nat.mul_le_mul_right n m.isLt.le).trans_eq (by simp; ring))
  rw [RingHom.map_det]
  nat_degree [det_apply', M, Derivation.wronskianMatrix]
  exact (sum_le_sum fun i _ => natDegree_coeff_iterate_logDeriv_le _ _ 0).trans_eq
    (Equiv.sum_comp _ fun m : Fin r => (m : ℕ) * n)

end Cslib.Circuits.Arithmetic

end

/-! ## Order of vanishing on the logarithmic curve -/

public section

open scoped Polynomial PowerSeries

namespace Cslib.Circuits.Arithmetic

open Finset Matrix
open Cslib.ForMathlib.PowerSeries (X_pow_dvd_derivative exists_eq_smul_of_mul_derivative_eq)

variable {F : Type*} [Field F] [CharZero F] {n : ℕ}

variable (F n) in
/-- The derivation `δ = Q * d/dt` of power series. -/
private noncomputable def logDelta : Derivation F F⟦X⟧ F⟦X⟧ :=
  (logDenom F n : F⟦X⟧) • (PowerSeries.derivative : Derivation F F⟦X⟧ F⟦X⟧)

omit [CharZero F] in
private theorem X_pow_dvd_iterate_logDelta (m : ℕ) :
    ∀ {B : ℕ} {h : F⟦X⟧}, PowerSeries.X ^ B ∣ h →
      PowerSeries.X ^ (B - m) ∣ (logDelta F n)^[m] h := by
  induction m with
  | zero => intro B h hB; simpa using hB
  | succ m ih =>
    intro B h hB
    rw [Function.iterate_succ_apply', Nat.sub_succ]
    exact (X_pow_dvd_derivative (ih hB)).mul_left _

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
  set r := Module.finrank F V
  -- extend `f` to a basis `g` of `V`
  let b := Module.Basis.extend (linearIndepOn_singleton_iff (v := id) (R := F) |>.2
    (show (⟨f, hf⟩ : V) ≠ 0 by simp [hf0]))
  let := @Fintype.ofFinite _ (Module.Finite.finite_basis b)
  let e := Fintype.equivFinOfCardEq (Module.finrank_eq_card_basis b).symm
  let g : Module.Basis (Fin r) F V := b.reindex e
  let i₀ : Fin r := e ⟨⟨f, hf⟩, Module.Basis.subset_extend _ rfl⟩
  have hi₀ : (g i₀ : MvPolynomial (Fin n) F) = f := by simp [g, i₀, b]
  obtain ⟨w, hwdeg, hW⟩ := exists_wronskian_eq_C hV g
  set Ψ : MvPolynomial (Fin n) F →ₐ[F] F⟦X⟧ := MvPolynomial.aeval (logSeries F n)
  set h : Fin r → F⟦X⟧ := fun j => Ψ (g j : MvPolynomial (Fin n) F)
  have hmap (p : MvPolynomial (Fin n) F) :
      MvPolynomial.aeval (logSeries F n) (MvPolynomial.map (algebraMap F F[X]) p) = Ψ p := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
      ← IsScalarTower.algebraMap_eq F F[X] F⟦X⟧]
    rfl
  -- the Wronskian of the series is the polynomial `w`, which is nonzero
  have hWh : Cslib.ForMathlib.Derivation.wronskian (logDelta F n) h = (w : F⟦X⟧) := by
    have h₁ := congrArg (MvPolynomial.aeval (logSeries F n)) hW
    simp only [MvPolynomial.aeval_C, Cslib.ForMathlib.Derivation.wronskian, AlgHom.map_det,
      PowerSeries.algebraMap_apply', Algebra.algebraMap_self, PowerSeries.map_id, id_eq] at h₁
    rw [← h₁, Cslib.ForMathlib.Derivation.wronskian]
    exact congrArg det (Matrix.ext fun m j =>
      ((Function.Semiconj.iterate_right (gb := logDelta F n) aeval_logDeriv m _).trans
        (congrArg _ (hmap _))).symm)
  have hwne : (w : F⟦X⟧) ≠ 0 := hWh ▸ Derivation.wronskian_ne_zero (logDelta F n)
    (fun a b hb h => exists_eq_smul_of_mul_derivative_eq hb <|
      mul_left_cancel₀ (a := (logDenom F n : F⟦X⟧)) (fun h0 => by
        simpa [logDenom, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod] using
          congrArg PowerSeries.constantCoeff h0) <| by
        change b * ((logDenom F n : F⟦X⟧) * d⁄dX a) = a * ((logDenom F n : F⟦X⟧) * d⁄dX b) at h
        linear_combination h)
    (g.linearIndependent.map' (Ψ.toLinearMap ∘ₗ V.subtype) <| LinearMap.ker_eq_bot.2 fun p q hpq =>
      Subtype.ext <| MvPolynomial.map_injective _ (algebraMap F F[X]).injective <| hindep <|
        (hmap _).trans (hpq.trans (hmap _).symm))
  -- column `i₀` of the Wronskian matrix is divisible by `t ^ (n * r ^ 2 + 1)`, hence so is `w`
  have hdvdw : PowerSeries.X ^ (n * r ^ 2 + 1) ∣ (w : F⟦X⟧) := by
    rw [← hWh, Cslib.ForMathlib.Derivation.wronskian, Matrix.det_apply']
    exact Finset.dvd_sum fun σ _ => dvd_mul_of_dvd_right
      (((pow_dvd_pow _ (by omega : n * r ^ 2 + 1 ≤ n * r ^ 2 + r - σ i₀)).trans
        (X_pow_dvd_iterate_logDelta (n := n) (σ i₀) hdvd)).trans <| by
        simpa [Derivation.wronskianMatrix, h, hi₀] using
          dvd_prod_of_mem (fun j => (logDelta F n).wronskianMatrix h (σ j) j) (mem_univ i₀)) _
  -- but `w` is a nonzero polynomial of degree less than `n * r ^ 2 + 1`
  refine hwne (Polynomial.coe_eq_zero_iff.2 ?_)
  ext d
  exact if hd : d < n * r ^ 2 + 1 then by simpa using PowerSeries.X_pow_dvd_iff.1 hdvdw d hd
    else by simpa using Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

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
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
  let π := Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : F⟦X⟧) ^ B})
  change (π.comp ((Polynomial.coeToPowerSeries.ringHom (R := F)).comp
      (MvPolynomial.aeval (logCurve F n B)).toRingHom)) f =
    (π.comp (MvPolynomial.aeval (logSeries F n)).toRingHom) f
  refine RingHom.congr_fun (MvPolynomial.ringHom_ext (fun a => by simp [π]) fun i => ?_) f
  exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (PowerSeries.X_pow_dvd_iff.2 fun m hm => by
    simp [logCurve, PowerSeries.coeff_trunc, hm]))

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
  exact not_X_pow_dvd_aeval_logSeries (algebraicIndependent_logSeries F n) hV hf hf0
    ((pow_dvd_pow _ (by gcongr)).trans h)

/-- **Theorem 1.1 of the source.** A nonzero polynomial in a derivative-closed space of dimension
at most `r` does not vanish on the logarithmic curve truncated below degree `n * r ^ 2 + r`. -/
theorem aeval_logCurve_ne_zero (hV : ∀ i, ∀ p ∈ V, MvPolynomial.pderiv i p ∈ V)
    [Module.Finite F V] {r : ℕ} (hr : Module.finrank F V ≤ r) {f : MvPolynomial (Fin n) F}
    (hf : f ∈ V) (hf0 : f ≠ 0) :
    MvPolynomial.aeval (logCurve F n (n * r ^ 2 + r)) f ≠ 0 :=
  fun h0 => not_X_pow_dvd_aeval_logCurve hV hr hf hf0 (h0 ▸ dvd_zero _)

/-- The logarithmic curve truncated below degree `B` has coordinates of degree at most `B`. -/
theorem natDegree_logCurve_le (B : ℕ) (i : Fin n) : (logCurve F n B i).natDegree ≤ B := by
  cases B with
  | zero => simp [logCurve]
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
  by_contra hall
  refine aeval_logCurve_ne_zero hV hr hf hf0
    (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _
      ((range (d * (n * r ^ 2 + r) + 1)).image (Nat.cast : ℕ → F))
      (fun x hx => by
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hx
        rw [Cslib.ForMathlib.MvPolynomial.eval_polynomial_aeval]
        exact not_not.1 fun h => hall ⟨_, mem_image.2 ⟨k, hk, rfl⟩, h⟩) ?_)
  rw [card_image_of_injective _ Nat.cast_injective, card_range]
  exact Nat.lt_succ_of_le
    ((MvPolynomial.natDegree_aeval_le_mul (natDegree_logCurve_le _) f).trans (by gcongr))

/-- Sums of `s` `d`-th powers of linear forms in `n` variables have a hitting set of
`d * (n * (s * (d + 1)) ^ 2 + s * (d + 1)) + 1` points. -/
theorem isHittingSet_sum_pow (s d : ℕ) :
    IsHittingSet (logHittingSet F n (s * (d + 1)) d)
      {f | ∃ (c : Fin s → F) (a : Fin s → Fin n → F),
        f = ∑ k, c k • (∑ i, a k i • MvPolynomial.X i) ^ d} := by
  rintro f ⟨c, a, rfl⟩ hf0
  classical
  set ℓ : Fin s → MvPolynomial (Fin n) F := fun k => ∑ i, a k i • MvPolynomial.X i
  set b : Fin s × Fin (d + 1) → MvPolynomial (Fin n) F := fun ke => ℓ ke.1 ^ (ke.2 : ℕ)
  set V := Submodule.span F (Set.range b)
  have hmem (k : Fin s) (e : ℕ) (he : e ≤ d) : ℓ k ^ e ∈ V :=
    Submodule.subset_span ⟨(k, ⟨e, Nat.lt_succ_of_le he⟩), rfl⟩
  refine isHittingSet_logHittingSet (s * (d + 1)) d _ ⟨by total_degree, V, fun i =>
    (Submodule.span_le (p := V.comap (MvPolynomial.pderiv i).toLinearMap)).2 <|
      Set.range_subset_iff.2 fun ⟨k, e⟩ => by
        change MvPolynomial.pderiv i (ℓ k ^ (e : ℕ)) ∈ V
        rw [Derivation.leibniz_pow, smul_eq_mul,
          show MvPolynomial.pderiv i (ℓ k) = MvPolynomial.C (a k i) by
            simp [ℓ, MvPolynomial.smul_eq_C_mul, MvPolynomial.pderiv_X, Pi.single_apply],
          mul_comm _ (MvPolynomial.C _), ← MvPolynomial.smul_eq_C_mul]
        exact V.smul_of_tower_mem _ (V.smul_mem _ (hmem k _ (by omega))),
    Module.Finite.span_of_finite F (Set.finite_range b),
    (finrank_range_le_card b).trans_eq (by simp),
    V.sum_mem fun k _ => V.smul_mem _ (hmem k d le_rfl)⟩ hf0

end Cslib.Circuits.Arithmetic

end
