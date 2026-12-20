/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, `Mathlib/NumberTheory/LSeries/RiemannZetaHadamard.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Complex.DivisorCanonicalProduct
public import CslibFrontier.Foundations.Analysis.Complex.HadamardFactorization
public import CslibFrontier.Foundations.NumberTheory.CompletedXi
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import CslibFrontier.Foundations.Analysis.SpecialFunctions.Log.ExpGrowth
import CslibFrontier.Foundations.NumberTheory.ZetaFiniteOrder
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hadamard factorization for the completed Riemann zeta and xi functions

This module specializes finite-order Hadamard factorization (`hadamard_factorization_of_order`) to
Mathlib's entire pole-removed completed zeta function `completedRiemannZeta₀` (`Λ₀`) and Riemann's
entire `Cslib.ForMathlib.NumberTheory.riemannXi` (`ξ`), using the order-`≤ 1` bound
`completedRiemannZeta₀_order_one` from `ZetaFiniteOrder`.

Since `riemannXi 0 = 1 / 2 ≠ 0` and `completedRiemannZeta₀ 0 ≠ 0` (via `completedRiemannZeta₀_zero`
and explicit bounds `27 / 50 < γ` and `Real.log (4 * Real.pi) < 127 / 50`), both origin monomials
vanish, and for any `EntireOfOrderAtMost 1 f` with `f 0 ≠ 0` the genus-`1` canonical product
factorization identifies the exponential prefactor explicitly as
`f 0 * Complex.exp (logDeriv f 0 * z)` (avoiding existential `Polynomial.eval` witnesses and
`Classical.choose`). For `riemannXi`, `logDeriv riemannXi 0 = -completedRiemannZeta₀ 0` gives the
explicit closed form
`riemannXi z = (1 / 2 : ℂ) * Complex.exp (-completedRiemannZeta₀ 0 * z) *`
`divisorCanonicalProduct 1 riemannXi Set.univ z`
and the logarithmic-derivative series away from zeros of `riemannXi`.

In [Hadamard1893] Part III §§34–38 (pp. 210–215; citing Part II §33 p. 209), Riemann's `ξ(x)`
(`s = 1 / 2 + I * x`) is expanded in `x ^ 2` (§§34–35), bounded by §36 eq. (51) (p. 213,
implying inverse-square zero summability; §37 eq. (53) only gives the approximate counting
formula), and proved in §38 (p. 215) via the §33 coefficient-decay criterion to have genus `0` in
`x ^ 2` without an exponential factor. Working directly in `s` yields `EntireOfOrderAtMost 1` and
the genus-`1` canonical product over `DivisorZeroIndex₀` with explicit exponential factor
`Complex.exp (-completedRiemannZeta₀ 0 * z)` (connecting back to `x ^ 2` by pairing symmetric
zeros `ρ` and `1 - ρ` with `ξ`-symmetry cancellation), alongside the companion genus-`1`
factorization `completedRiemannZeta₀_hadamard_factorization` for Mathlib's `Λ₀`.

Adapted from `AlexKontorovich/PrimeNumberTheoremAnd` (commit
`471f10c8164d59ed782680c5cd5d884e632e43c9`, Apache-2.0; source modules
`PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaHadamard`,
`PrimeNumberTheoremAnd.Mathlib.NumberTheory.LSeries.RiemannZetaValues`, and
`PrimeNumberTheoremAnd.Mathlib.Analysis.Calculus.Deriv.Polynomial`), reusing Mathlib's
`completedRiemannZeta₀_zero` and `eq_X_add_C_of_degree_le_one`, consolidating the `f 0 ≠ 0`
order-`1` factorization and `logDeriv` derivation into a single shared helper, dropping redundant
`_reindex`/`_sequence`/monomial corollary grids (handled directly by `DivisorCanonicalProduct`
reindexing lemmas), and pinning down the exact exponential prefactor via `logDeriv f 0`.

## Main results

* `Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_zero_ne_zero`: `completedRiemannZeta₀ 0 ≠ 0`.
* `Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_entireOfOrderAtMost_one`: `Λ₀` has order at
  most `1`.
* `Cslib.ForMathlib.NumberTheory.riemannXi_entireOfOrderAtMost_one`: `riemannXi` has order at most
  `1`.
* `Cslib.ForMathlib.NumberTheory.summable_riemannXi_divisorZeroIndex₀_norm_inv_sq`:
  `∑ p : DivisorZeroIndex₀ riemannXi Set.univ, ‖p.val‖⁻¹ ^ 2` converges.
* `Cslib.ForMathlib.NumberTheory.riemannXi_hadamard_factorization`: explicit genus-`1` Hadamard
  factorization of `riemannXi`.
* `Cslib.ForMathlib.NumberTheory.completedRiemannZeta₀_hadamard_factorization`: explicit genus-`1`
  Hadamard factorization of `completedRiemannZeta₀`.
* `Cslib.ForMathlib.NumberTheory.logDeriv_riemannXi_eq_tsum`: logarithmic-derivative zero sum for
  `riemannXi` away from its zeros.

## References

* [J. Hadamard, *Étude sur les propriétés des fonctions entières et en particulier d'une fonction
  considérée par Riemann*, J. Math. Pures Appl. (4) 9 (1893), 171–215][Hadamard1893]
-/

public section

noncomputable section

open Complex Set
open Cslib.ForMathlib.Complex
open scoped BigOperators

namespace Cslib.ForMathlib.NumberTheory

/-! ### Nonvanishing of `completedRiemannZeta₀ 0` -/

private lemma twenty_seven_div_fifty_lt_eulerMascheroniConstant :
    (27 / 50 : ℝ) < Real.eulerMascheroniConstant := by
  have hseq : (27 / 50 : ℝ) < Real.eulerMascheroniSeq 20 := by
    have hval : Real.eulerMascheroniSeq 20 = (55835135 / 15519504 : ℝ) - Real.log 21 := by
      rw [Real.eulerMascheroniSeq]
      norm_num
    rw [hval, lt_sub_iff_add_lt, ← lt_sub_iff_add_lt',
      Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 21)]
    refine lt_of_lt_of_le ?_ (Real.sum_le_exp_of_nonneg (by norm_num) 14)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact hseq.trans (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 20)

private lemma log_four_mul_pi_lt_one_hundred_twenty_seven_div_fifty :
    Real.log (4 * Real.pi) < 127 / 50 := by
  rw [Real.log_lt_iff_lt_exp (by positivity : (0 : ℝ) < 4 * Real.pi)]
  have hpi : 4 * Real.pi < 7854 / 625 := by nlinarith [Real.pi_lt_d4]
  have hexp : (7854 / 625 : ℝ) < Real.exp (127 / 50 : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (127 / 50 : ℝ)) 12
    have hpoly : (7854 / 625 : ℝ) <
        ∑ i ∈ Finset.range 12, (127 / 50 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hpoly.trans_le hsum
  exact hpi.trans hexp

/-- The entire completed Riemann zeta function `Λ₀` is nonzero at `0`. -/
theorem completedRiemannZeta₀_zero_ne_zero : completedRiemannZeta₀ 0 ≠ 0 := by
  have hpos : 0 < (Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 + 1 := by
    linarith [twenty_seven_div_fifty_lt_eulerMascheroniConstant,
      log_four_mul_pi_lt_one_hundred_twenty_seven_div_fifty]
  have hreal : ((Real.eulerMascheroniConstant - Real.log (4 * Real.pi)) / 2 + 1 : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  rw [completedRiemannZeta₀_zero]
  simpa [Complex.ofReal_log (by positivity : (0 : ℝ) ≤ 4 * Real.pi)] using hreal

/-! ### Order at most one for `completedRiemannZeta₀` and `riemannXi` -/

/-- The completed zeta function `Λ₀` has order at most one. -/
theorem completedRiemannZeta₀_entireOfOrderAtMost_one :
    EntireOfOrderAtMost 1 completedRiemannZeta₀ :=
  (entireOfOrderAtMost_iff 1 completedRiemannZeta₀).mpr
    ⟨differentiable_completedZeta₀, completedRiemannZeta₀_order_one⟩

/-- The Riemann xi function `ξ` has order at most one. -/
theorem riemannXi_entireOfOrderAtMost_one : EntireOfOrderAtMost 1 riemannXi := by
  refine (entireOfOrderAtMost_iff 1 riemannXi).mpr ⟨differentiable_riemannXi, fun ε hε => ?_⟩
  obtain ⟨C, hCpos, hΛ⟩ := completedRiemannZeta₀_entireOfOrderAtMost_one.exists_bound hε
  let b : ℝ := 1 + ε
  have hbpos : 0 < b := by dsimp [b]; linarith
  refine ⟨C + 2 / b, by positivity, fun z => ?_⟩
  let R : ℝ := 1 + ‖z‖
  have hR1 : 1 ≤ R := by dsimp [R]; linarith [norm_nonneg z]
  have hpoly : ‖z * (z - 1)‖ ≤ R ^ 2 := by
    have hz : ‖z‖ ≤ R := by dsimp [R]; linarith
    have hz1 : ‖z - 1‖ ≤ R := (norm_sub_le z 1).trans_eq (by rw [norm_one, add_comm])
    calc
      ‖z * (z - 1)‖ = ‖z‖ * ‖z - 1‖ := norm_mul z (z - 1)
      _ ≤ R * R := mul_le_mul hz hz1 (norm_nonneg _) (by positivity)
      _ = R ^ 2 := by ring
  have hquad : R ^ 2 ≤ Real.exp (2 / b * R ^ b) :=
    Cslib.ForMathlib.Real.sq_le_exp_const_mul_rpow hbpos (by positivity)
  have hterm : ‖z * (z - 1) * completedRiemannZeta₀ z‖ ≤ Real.exp ((C + 2 / b) * R ^ b) := by
    calc
      ‖z * (z - 1) * completedRiemannZeta₀ z‖
          = ‖z * (z - 1)‖ * ‖completedRiemannZeta₀ z‖ := norm_mul _ _
      _ ≤ R ^ 2 * Real.exp (C * R ^ b) :=
          mul_le_mul hpoly (hΛ z) (norm_nonneg _) (by positivity)
      _ ≤ Real.exp (2 / b * R ^ b) * Real.exp (C * R ^ b) :=
          mul_le_mul_of_nonneg_right hquad (by positivity)
      _ = Real.exp ((C + 2 / b) * R ^ b) := by rw [← Real.exp_add]; ring_nf
  have hone : (1 : ℝ) ≤ Real.exp ((C + 2 / b) * R ^ b) := Real.one_le_exp (by positivity)
  calc
    ‖riemannXi z‖ = ‖z * (z - 1) * completedRiemannZeta₀ z + 1‖ / 2 := by
        rw [riemannXi_def, norm_div, Complex.norm_ofNat]
    _ ≤ (‖z * (z - 1) * completedRiemannZeta₀ z‖ + 1) / 2 := by
        gcongr
        exact (norm_add_le _ 1).trans_eq (by rw [norm_one])
    _ ≤ Real.exp ((C + 2 / b) * R ^ b) := by linarith

/-- The nonzero zeros of `riemannXi` satisfy the genus-one inverse-square summability condition
([Hadamard1893], Part III, §36, eq. (51), p. 213; context §§34–38, pp. 210–215). -/
theorem summable_riemannXi_divisorZeroIndex₀_norm_inv_sq :
    Summable (fun p : DivisorZeroIndex₀ riemannXi Set.univ => ‖p.val‖⁻¹ ^ (2 : ℕ)) := by
  simpa using riemannXi_entireOfOrderAtMost_one.summable_norm_inv_pow_divisorZeroIndex₀

/-! ### Shared order-one factorization for entire functions nonvanishing at `0` -/

private lemma hadamard_factorization_order_one_of_ne_zero {f : ℂ → ℂ}
    (hf : EntireOfOrderAtMost 1 f) (hf0 : f 0 ≠ 0) :
    ∀ z : ℂ, f z = f 0 * Complex.exp (logDeriv f 0 * z) *
      divisorCanonicalProduct 1 f Set.univ z := by
  obtain ⟨P, hPdeg, hfac⟩ := hadamard_factorization_of_order (ρ := 1) zero_le_one ⟨0, hf0⟩ hf
  have hord : analyticOrderNatAt f 0 = 0 := by
    by_contra h
    exact hf0 (apply_eq_zero_of_analyticOrderNatAt_ne_zero h)
  have hPdeg' : P.degree ≤ 1 := by simpa using hPdeg
  have hfac' : ∀ z : ℂ, f z = Complex.exp (P.eval z) * divisorCanonicalProduct 1 f Set.univ z := by
    intro z
    simpa [hord] using hfac z
  have hsum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (2 : ℕ)) := by
    simpa using hf.summable_norm_inv_pow_divisorZeroIndex₀
  have hΦlog : logDeriv (divisorCanonicalProduct 1 f Set.univ) 0 = 0 := by
    rw [logDeriv_divisorCanonicalProduct_one_eq_tsum hsum fun p => p.ne_zero.symm]
    have hzero : ∀ p : DivisorZeroIndex₀ f Set.univ, 1 / ((0 : ℂ) - p.val) + 1 / p.val = 0 :=
      fun p => by rw [zero_sub, div_neg, neg_add_cancel]
    simp_rw [hzero]
    exact tsum_zero
  have hexp_log :
      logDeriv (fun w : ℂ => Complex.exp (P.eval w)) 0 = P.derivative.eval 0 := by
    rw [logDeriv_fun_comp Complex.differentiable_exp.differentiableAt P.differentiableAt,
      Complex.logDeriv_exp, Pi.one_apply, one_mul, P.deriv]
  have hf_log : logDeriv f 0 = P.derivative.eval 0 := by
    rw [show f = fun w : ℂ => Complex.exp (P.eval w) * divisorCanonicalProduct 1 f Set.univ w from
      funext hfac']
    rw [logDeriv_fun_mul (f := fun w : ℂ => Complex.exp (P.eval w))
        (g := divisorCanonicalProduct 1 f Set.univ) 0 (Complex.exp_ne_zero _) (by simp)
        (by fun_prop) (differentiable_divisorCanonicalProduct hsum).differentiableAt,
      hexp_log, hΦlog, add_zero]
  have hPeq : P = Polynomial.C (P.coeff 1) * Polynomial.X + Polynomial.C (P.coeff 0) :=
    Polynomial.eq_X_add_C_of_degree_le_one hPdeg'
  have hc1 : P.coeff 1 = logDeriv f 0 := by
    have hder : P.derivative = Polynomial.C (P.coeff 1) := by
      conv_lhs => rw [hPeq]
      simp
    simpa [hder] using hf_log.symm
  have hc0 : Complex.exp (P.coeff 0) = f 0 := by
    have h0 := hfac' 0
    have hev0 : P.eval 0 = P.coeff 0 := by
      conv_lhs => rw [hPeq]
      simp
    simpa [hev0] using h0.symm
  intro z
  have hevz : P.eval z = P.coeff 0 + logDeriv f 0 * z := by
    conv_lhs => rw [hPeq]
    simp [hc1]
    ring
  rw [hfac' z, hevz, Complex.exp_add, hc0]

private lemma logDeriv_order_one_of_ne_zero {f : ℂ → ℂ}
    (hf : EntireOfOrderAtMost 1 f) (hf0 : f 0 ≠ 0)
    (hsum : Summable (fun p : DivisorZeroIndex₀ f Set.univ => ‖p.val‖⁻¹ ^ (2 : ℕ)))
    {z : ℂ} (hz : f z ≠ 0) :
    logDeriv f z = logDeriv f 0 +
      ∑' p : DivisorZeroIndex₀ f Set.univ, (1 / (z - p.val) + 1 / p.val) := by
  have hfac := hadamard_factorization_order_one_of_ne_zero hf hf0
  have hnotp : ∀ p : DivisorZeroIndex₀ f Set.univ, z ≠ p.val := by
    intro p rfl
    have h0 : f p.val = 0 := by
      rw [hfac p.val, divisorCanonicalProduct_apply_eq_zero]
      simp
    exact hz h0
  have hΦne : divisorCanonicalProduct 1 f Set.univ z ≠ 0 :=
    (divisorCanonicalProduct_eq_zero_iff hsum).not.mpr fun ⟨p, hp⟩ => hnotp p hp.symm
  have hpre : logDeriv (fun w : ℂ => f 0 * Complex.exp (logDeriv f 0 * w)) z = logDeriv f 0 := by
    rw [logDeriv_const_mul z (f 0) hf0,
      logDeriv_fun_comp Complex.differentiable_exp.differentiableAt (by fun_prop),
      Complex.logDeriv_exp, Pi.one_apply, one_mul]
    simp
  conv_lhs =>
    rw [show f = fun w : ℂ =>
        (f 0 * Complex.exp (logDeriv f 0 * w)) * divisorCanonicalProduct 1 f Set.univ w from
      funext hfac]
  rw [logDeriv_fun_mul (f := fun w : ℂ => f 0 * Complex.exp (logDeriv f 0 * w))
      (g := divisorCanonicalProduct 1 f Set.univ) z
      (mul_ne_zero hf0 (Complex.exp_ne_zero _)) hΦne (by fun_prop)
      (differentiable_divisorCanonicalProduct hsum).differentiableAt,
    hpre, logDeriv_divisorCanonicalProduct_one_eq_tsum hsum hnotp]

/-! ### Hadamard factorizations of `riemannXi` and `completedRiemannZeta₀` -/

/-- **Hadamard factorization for Riemann's entire `ξ`** (in the `s`-variable at genus `1`, after
[Hadamard1893], Part III, §38, p. 215, citing Part II, §33, p. 209; context Part III, §§34–38,
pp. 210–215):
`ξ(z) = (1 / 2) * exp (-Λ₀(0) * z) * ∏' p, E₁(z / p.val)`. -/
theorem riemannXi_hadamard_factorization (z : ℂ) :
    riemannXi z = (1 / 2 : ℂ) * Complex.exp (-completedRiemannZeta₀ 0 * z) *
      divisorCanonicalProduct 1 riemannXi Set.univ z := by
  simpa [riemannXi_zero, logDeriv_riemannXi_zero] using
    hadamard_factorization_order_one_of_ne_zero riemannXi_entireOfOrderAtMost_one (by simp) z

/-- **Hadamard factorization for the completed zeta function `Λ₀`** (at genus `1`, companion to
`riemannXi_hadamard_factorization` via the general finite-order factorization method and
`AlexKontorovich/PrimeNumberTheoremAnd`):
`Λ₀(z) = Λ₀(0) * exp (logDeriv Λ₀ 0 * z) * ∏' p, E₁(z / p.val)`. -/
theorem completedRiemannZeta₀_hadamard_factorization (z : ℂ) :
    completedRiemannZeta₀ z =
      completedRiemannZeta₀ 0 * Complex.exp (logDeriv completedRiemannZeta₀ 0 * z) *
        divisorCanonicalProduct 1 completedRiemannZeta₀ Set.univ z :=
  hadamard_factorization_order_one_of_ne_zero completedRiemannZeta₀_entireOfOrderAtMost_one
    completedRiemannZeta₀_zero_ne_zero z

/-- **Logarithmic derivative of `riemannXi` away from its zeros**:
`logDeriv riemannXi z = -completedRiemannZeta₀ 0 + ∑' p, (1 / (z - p.val) + 1 / p.val)`. -/
theorem logDeriv_riemannXi_eq_tsum {z : ℂ} (hz : riemannXi z ≠ 0) :
    logDeriv riemannXi z = -completedRiemannZeta₀ 0 +
      ∑' p : DivisorZeroIndex₀ riemannXi Set.univ, (1 / (z - p.val) + 1 / p.val) := by
  simpa [logDeriv_riemannXi_zero] using
    logDeriv_order_one_of_ne_zero riemannXi_entireOfOrderAtMost_one (by simp)
      summable_riemannXi_divisorZeroIndex₀_norm_inv_sq hz

end Cslib.ForMathlib.NumberTheory
