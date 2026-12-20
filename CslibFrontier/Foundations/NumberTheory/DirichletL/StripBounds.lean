/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Foundations.NumberTheory.PolyaVinogradov
import CslibFrontier.Foundations.NumberTheory.ZetaFiniteOrder
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LegendreSymbol.ZModChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit Strip and Critical-Line Bounds for `DirichletCharacter.LFunction`

Intermediate unregistered step module in the Dirichlet `L`-function zero-free region series
combining right-half-plane Euler–Maclaurin bounds for `LFunctionTrivChar₁` (via `ZetaFiniteOrder`),
real-axis logarithmic-derivative comparison against `riemannZeta`, and Pólya–Vinogradov Abel
partial summation to establish explicit polynomial-in-`N`, polynomial-in-`|t|` strip upper bounds
and reference-line lower bounds at `σ = 3 / 2`.

## Main results

* `Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunctionTrivChar₁_le_of_re_pos`: explicit
  right-half-plane bound for the entire pole-cleared trivial-character extension
  `LFunctionTrivChar₁ N`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.re_neg_logDeriv_LFunction_triv_le_riemannZeta`:
  `(-L'/L(σ, 1)).re ≤ (-ζ'/ζ(σ)).re` for real `1 < σ`, independent of the modulus `N`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.LFunction_eq_abelSummation`: explicit Abel summation
  continuation of `LFunction χ s` (`χ ≠ 1`) on `{s | 0 < s.re}` with cutoff `M : ℕ`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunction_le_strip`: for `χ ≠ 1` and
  `1 / 4 ≤ s.re`,
  `‖LFunction χ s‖ ≤ 18 * (Real.sqrt N * (|s.im| + 2)) ^ max (1 - s.re) 0 *`
  `Real.log (N * (|s.im| + 2))`,
  capturing convexity-grade `N ^ ((1 - s.re) / 2)` conductor growth on `[1/4, 1]`.
* `Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunction_three_halves_ge` and
  `Cslib.ForMathlib.NumberTheory.DirichletL.norm_LFunctionTrivChar₁_three_halves_ge`: uniform lower
  bounds at the reference line `σ = 3 / 2`.

## References

* H. Davenport, *Multiplicative Number Theory* [Davenport2000] (topic-level background).
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*
  [MontgomeryVaughan2007] (topic-level background).
-/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Cslib.ForMathlib.NumberTheory.DirichletL

open Complex Finset
open DirichletCharacter (LFunction LFunctionTrivChar₁)
open scoped BigOperators Topology ArithmeticFunction.Moebius

/-! ### Trivial-character right-half-plane and real-axis comparison bounds -/

section TrivialCharacter

private lemma norm_eulerProduct_triv_le (N : ℕ) [NeZero N] {s : ℂ} (hs : 0 ≤ s.re) :
    ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ N := by
  have hN_pos : 0 < N := NeZero.pos N
  calc ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖
      = ∏ p ∈ N.primeFactors, ‖1 - (p : ℂ) ^ (-s)‖ := norm_prod _ _
    _ ≤ ∏ p ∈ N.primeFactors, (p : ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
        have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
        have hpow_le : ‖(p : ℂ) ^ (-s)‖ ≤ 1 := by
          rw [Complex.norm_natCast_cpow_of_pos hp_prime.pos, Complex.neg_re]
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
        calc ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖
            ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
          _ ≤ 2 := by
            rw [norm_one]
            linarith
          _ ≤ p := hp2
    _ = ((∏ p ∈ N.primeFactors, p : ℕ) : ℝ) := by
        push_cast
        rfl
    _ ≤ N := by exact_mod_cast Nat.le_of_dvd hN_pos (Nat.prod_primeFactors_dvd N)

/-- **Pole-cleared trivial-character right-half-plane bound**: for all `s : ℂ` with `0 < s.re`,
`‖LFunctionTrivChar₁ N s‖ ≤ N * (1 + ‖s - 1‖ * (1 + ‖s‖ / s.re))`. -/
theorem norm_LFunctionTrivChar₁_le_of_re_pos (N : ℕ) [NeZero N] {s : ℂ} (hs : 0 < s.re) :
    ‖LFunctionTrivChar₁ N s‖ ≤ N * (1 + ‖s - 1‖ * (1 + ‖s‖ / s.re)) := by
  rcases eq_or_ne s 1 with rfl | hs1
  · simp only [LFunctionTrivChar₁, Function.update_self, sub_self, norm_zero, zero_mul, add_zero,
      mul_one]
    simpa only [Complex.cpow_neg_one] using
      norm_eulerProduct_triv_le N (show (0 : ℝ) ≤ (1 : ℂ).re by norm_num)
  · rw [LFunctionTrivChar₁, Function.update_of_ne hs1, norm_mul,
      DirichletCharacter.LFunctionTrivChar_eq_mul_riemannZeta hs1, norm_mul]
    have hzeta := Cslib.ForMathlib.NumberTheory.norm_riemannZeta_le_of_re_pos hs hs1
    have hmul : ‖s - 1‖ * ‖riemannZeta s‖ ≤ 1 + ‖s - 1‖ * (1 + ‖s‖ / s.re) := by
      have hsub_nz : ‖s - 1‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hs1)
      calc ‖s - 1‖ * ‖riemannZeta s‖
          ≤ ‖s - 1‖ * (1 + ‖s - 1‖⁻¹ + ‖s‖ / s.re) :=
            mul_le_mul_of_nonneg_left hzeta (norm_nonneg _)
        _ = ‖s - 1‖ * ‖s - 1‖⁻¹ + ‖s - 1‖ * (1 + ‖s‖ / s.re) := by ring
        _ = 1 + ‖s - 1‖ * (1 + ‖s‖ / s.re) := by rw [mul_inv_cancel₀ hsub_nz]
    calc ‖s - 1‖ * (‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ * ‖riemannZeta s‖)
        = ‖∏ p ∈ N.primeFactors, (1 - (p : ℂ) ^ (-s))‖ * (‖s - 1‖ * ‖riemannZeta s‖) := by ring
      _ ≤ N * (1 + ‖s - 1‖ * (1 + ‖s‖ / s.re)) :=
          mul_le_mul (norm_eulerProduct_triv_le N hs.le) hmul (by positivity) (Nat.cast_nonneg N)

section TrivLogDeriv
open scoped LSeries.notation
open ArithmeticFunction hiding log

/-- **Uniform real-axis comparison for `-L'/L(σ, 1)`**: for all real `σ > 1` and every
modulus `N ≥ 1`, `(-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ / LFunction 1 σ).re ≤
(-deriv riemannZeta σ / riemannZeta σ).re`. -/
theorem re_neg_logDeriv_LFunction_triv_le_riemannZeta (N : ℕ) [NeZero N] {σ : ℝ} (hσ : 1 < σ) :
    (-deriv (LFunction (1 : DirichletCharacter ℂ N)) σ /
        LFunction (1 : DirichletCharacter ℂ N) σ).re ≤
      (-deriv riemannZeta σ / riemannZeta σ).re := by
  have hσc : 1 < (σ : ℂ).re := by simpa using hσ
  have h1N := DirichletCharacter.LSeries_twist_vonMangoldt_eq (1 : DirichletCharacter ℂ N) hσc
  have h11 := DirichletCharacter.LSeries_twist_vonMangoldt_eq (1 : DirichletCharacter ℂ 1) hσc
  rw [← DirichletCharacter.LFunction_modOne_eq (χ := (1 : DirichletCharacter ℂ 1)),
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ hσc,
    DirichletCharacter.LFunction_eq_LSeries _ hσc, ← h1N,
    DirichletCharacter.deriv_LFunction_eq_deriv_LSeries _ hσc,
    DirichletCharacter.LFunction_eq_LSeries _ hσc, ← h11]
  have hsN := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ N) hσc
  have hs1 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (1 : DirichletCharacter ℂ 1) hσc
  unfold LSeries
  rw [Complex.re_tsum hsN, Complex.re_tsum hs1]
  refine (Complex.reCLM.summable hsN).tsum_le_tsum (fun n => ?_) (Complex.reCLM.summable hs1)
  rcases eq_or_ne n 0 with rfl | hn
  · simp [LSeries.term_zero]
  have hterm : ∀ {M : ℕ} [NeZero M],
      (LSeries.term (↗(1 : DirichletCharacter ℂ M) * ↗Λ) (σ : ℂ) n).re =
        ((1 : DirichletCharacter ℂ M) (n : ZMod M)).re * (Λ n * (n : ℝ) ^ (-σ)) :=
    fun {M} _ => by
      rw [LSeries.term_of_ne_zero hn, Pi.mul_apply, div_eq_mul_inv, ← Complex.cpow_neg,
        ← Complex.ofReal_natCast, ← Complex.ofReal_neg,
        ← Complex.ofReal_cpow (Nat.cast_nonneg n), mul_assoc, ← Complex.ofReal_mul,
        mul_comm ((1 : DirichletCharacter ℂ M) (n : ZMod M)), Complex.re_ofReal_mul, mul_comm]
  rw [hterm (M := N), hterm (M := 1), MulChar.one_apply (isUnit_of_subsingleton (n : ZMod 1)),
    Complex.one_re, one_mul]
  have hre_le : ((1 : DirichletCharacter ℂ N) (n : ZMod N)).re ≤ 1 := by
    by_cases hu : IsUnit (n : ZMod N)
    · rw [MulChar.one_apply hu, Complex.one_re]
    · rw [MulChar.map_nonunit _ hu, Complex.zero_re]
      norm_num
  exact mul_le_of_le_one_left
    (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    hre_le

end TrivLogDeriv
end TrivialCharacter

/-! ### Pólya–Vinogradov Abel summation and strip bounds for nontrivial characters -/

section PolyaVinogradovAbelSummation

private lemma norm_partialSum_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)‖ ≤ 2 * Real.sqrt N * Real.log N := by
  have himg : Finset.image (Nat.cast : ℕ → ℤ) (Finset.Icc 1 n) = Finset.Icc (1 : ℤ) n := by
    ext x
    simp only [Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun ⟨k, hk, hkx⟩ => hkx ▸ ⟨by exact_mod_cast hk.1, by exact_mod_cast hk.2⟩,
      fun ⟨h1, h2⟩ => ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩⟩
  have heq : ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N) =
      ∑ k ∈ Finset.Icc (1 : ℤ) n, χ (k : ZMod N) := by
    rw [← himg, Finset.sum_image (f := fun k : ℤ => χ (k : ZMod N))
      (fun _ _ _ _ h => Int.natCast_inj.mp h)]
    simp only [Int.cast_natCast]
  rw [heq]
  exact Cslib.ForMathlib.NumberTheory.PolyaVinogradov.norm_sum_Icc_le hχ 1 n

private lemma partial_sum_abel_identity {N : ℕ} (χ : DirichletCharacter ℂ N) (M R : ℕ)
    (hMR : M ≤ R) (s : ℂ) :
    let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)
    ∑ n ∈ Finset.Icc 1 R, χ (n : ZMod N) * (n : ℂ) ^ (-s) =
      (∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s)) -
        S M * ((M + 1 : ℕ) : ℂ) ^ (-s) + S R * ((R + 1 : ℕ) : ℂ) ^ (-s) +
        ∑ n ∈ Finset.Icc (M + 1) R,
          S n * ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)) := by
  intro S
  induction R, hMR using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ih,
      Finset.sum_Icc_succ_top (by omega : M + 1 ≤ k + 1)]
    have hdiff : χ ((k + 1 : ℕ) : ZMod N) = S (k + 1) - S k := by
      dsimp only [S]
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      ring
    rw [hdiff]
    ring

private lemma summable_add_rpow_neg_sub_one (M : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    Summable (fun k : ℕ => ((k + M + 1 : ℕ) : ℝ) ^ (-σ - 1)) := by
  have hbase : Summable (fun n : ℕ => (n : ℝ) ^ (-σ - 1)) :=
    ((Real.summable_nat_rpow_inv (p := 1 + σ)).mpr (by linarith)).congr fun n => by
      rw [inv_eq_one_div, one_div, ← Real.rpow_neg (Nat.cast_nonneg n)]
      congr 1
      ring
  exact hbase.comp_injective (add_left_injective (M + 1))

private lemma tsum_add_rpow_neg_sub_one_le {M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 0 < σ) :
    ∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) ^ (-σ - 1) ≤ (M : ℝ) ^ (-σ) / σ := by
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hanti : AntitoneOn (fun t : ℝ => t ^ (-σ - 1)) (Set.Ici (M : ℝ)) :=
    fun a ha b hb hab => Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hM0 ha) hab (by linarith)
  have hint := AntitoneOn.tsum_comp_add_le_integral M hanti
    (integrableOn_Ioi_rpow_of_lt (by linarith) hM0)
    (fun t ht => Real.rpow_nonneg (lt_trans hM0 ht).le _)
  rw [integral_Ioi_rpow_of_lt (by linarith) hM0] at hint
  refine hint.trans_eq ?_
  have hden : (-σ - 1 + 1 : ℝ) = -σ := by ring
  rw [hden]
  ring

private lemma norm_abel_term_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 0 < s.re) :
    ‖(∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)) *
        ((n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s))‖ ≤
      (2 * Real.sqrt N * Real.log N) * ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
  have hderiv : ∀ t ∈ Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ),
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t := fun t ht => by
    have ht0 : 0 < t := lt_of_lt_of_le hn0 ((Set.uIcc_of_le hle ▸ ht).left)
    exact (((hasDerivAt_id (t : ℂ)).cpow_const (Or.inl ht0)).comp_ofReal).congr_deriv (by
      simp only [id_eq, one_mul, mul_comm])
  have hcont : ContinuousOn (fun t : ℝ => -s * (t : ℂ) ^ (-s - 1))
      (Set.uIcc (n : ℝ) ((n + 1 : ℕ) : ℝ)) := by
    rw [Set.uIcc_of_le hle]
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le hn0 ht.left
    exact (continuousAt_const.mul
      (Complex.continuousAt_ofReal_cpow_const t (-s - 1) (Or.inr ht0.ne'))).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  have hsub : (n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s) =
      -∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), -s * (t : ℂ) ^ (-s - 1) := by
    rw [hftc]
    simp only [Complex.ofReal_natCast]
    ring
  have hdiff_le : ‖(n : ℂ) ^ (-s) - ((n + 1 : ℕ) : ℂ) ^ (-s)‖ ≤ ‖s‖ * (n : ℝ) ^ (-s.re - 1) := by
    rw [hsub, norm_neg]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖s‖ * (n : ℝ) ^ (-s.re - 1))
      fun t ht => ?_).trans ?_
    · rw [Set.uIoc_of_le hle] at ht
      have ht0 : 0 < t := lt_trans hn0 ht.left
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        Complex.sub_re, Complex.neg_re, Complex.one_re]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos hn0 ht.left.le (by linarith)) (norm_nonneg s)
    · have hdist : |((n + 1 : ℕ) : ℝ) - (n : ℝ)| = 1 := by
        push_cast
        rw [abs_of_nonneg (by linarith)]
        ring
      rw [hdist, mul_one]
  have hB0 : 0 ≤ 2 * Real.sqrt N * Real.log N :=
    (norm_nonneg _).trans (norm_partialSum_le hχ n)
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (norm_partialSum_le hχ n) hdiff_le (norm_nonneg _) hB0

private lemma differentiableAt_natCast_cpow_neg {n : ℕ} (hn : 0 < n) (w : ℂ) :
    DifferentiableAt ℂ (fun z : ℂ => (n : ℂ) ^ (-z)) w :=
  ((hasDerivAt_id w).neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr hn.ne'))).differentiableAt

private lemma abelSummation_differentiableOn {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (M : ℕ) :
    let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)
    DifferentiableOn ℂ (fun z =>
      ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-z) -
        S M * ((M + 1 : ℕ) : ℂ) ^ (-z) +
        ∑' k : ℕ, S (k + M + 1) * (((k + M + 1 : ℕ) : ℂ) ^ (-z) -
          ((k + M + 2 : ℕ) : ℂ) ^ (-z)))
      {z : ℂ | 0 < z.re} := by
  intro S z₀ hz₀
  set r : ℝ := z₀.re / 2
  set Rmax : ℝ := ‖z₀‖ + r + 1
  set V : Set ℂ := {w : ℂ | r < w.re} ∩ Metric.ball z₀ r
  have hr : 0 < r := half_pos hz₀
  have hV_open : IsOpen V :=
    (isOpen_lt continuous_const Complex.continuous_re).inter Metric.isOpen_ball
  have hz₀_V : z₀ ∈ V := ⟨show r < z₀.re from half_lt_self hz₀, Metric.mem_ball_self hr⟩
  have hg_le : ∀ (k : ℕ) (w : ℂ), w ∈ V →
      ‖S (k + M + 1) * (((k + M + 1 : ℕ) : ℂ) ^ (-w) - ((k + M + 2 : ℕ) : ℂ) ^ (-w))‖ ≤
        (2 * Real.sqrt N * Real.log N) * Rmax * ((k + M + 1 : ℕ) : ℝ) ^ (-r - 1) := by
    intro k w hw
    have hball : ‖w - z₀‖ < r := by simpa only [dist_eq_norm] using Metric.mem_ball.mp hw.2
    have hw_norm : ‖w‖ ≤ Rmax := by linarith [norm_sub_norm_le w z₀]
    have hB0 : 0 ≤ 2 * Real.sqrt N * Real.log N := (norm_nonneg _).trans (norm_partialSum_le hχ 0)
    have hw1 : r < w.re := hw.1
    refine (norm_abel_term_le hχ (by omega : 1 ≤ k + M + 1) (lt_trans hr hw1)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hw_norm hB0)
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ k + M + 1))
        (by linarith)) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (mul_nonneg hB0 (by linarith [norm_nonneg z₀]))
  have htail_diff : DifferentiableOn ℂ (fun w =>
      ∑' k : ℕ, S (k + M + 1) * (((k + M + 1 : ℕ) : ℂ) ^ (-w) -
        ((k + M + 2 : ℕ) : ℂ) ^ (-w))) V :=
    Complex.differentiableOn_tsum_of_summable_norm
      ((summable_add_rpow_neg_sub_one M hr).mul_left ((2 * Real.sqrt N * Real.log N) * Rmax))
      (fun k w _ => ((differentiableAt_const (S (k + M + 1))).fun_mul
        ((differentiableAt_natCast_cpow_neg (by omega : 0 < k + M + 1) w).fun_sub
          (differentiableAt_natCast_cpow_neg (by omega : 0 < k + M + 2) w))).differentiableWithinAt)
      hV_open hg_le
  have hhead_diff : DifferentiableOn ℂ (fun w =>
      ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-w) -
        S M * ((M + 1 : ℕ) : ℂ) ^ (-w)) V := fun w _ =>
    ((DifferentiableAt.fun_sum fun n hn => (differentiableAt_const _).fun_mul
      (differentiableAt_natCast_cpow_neg (Finset.mem_Icc.mp hn).1 w)).fun_sub
      ((differentiableAt_const _).fun_mul
        (differentiableAt_natCast_cpow_neg (Nat.succ_pos M) w))).differentiableWithinAt
  exact (((hhead_diff.fun_add htail_diff) z₀ hz₀_V).differentiableAt
    (hV_open.mem_nhds hz₀_V)).differentiableWithinAt

private lemma abelSummation_eq_LFunction_of_one_lt_re {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (M : ℕ) {z : ℂ} (hz : 1 < z.re) :
    let S : ℕ → ℂ := fun n => ∑ k ∈ Finset.Icc 1 n, χ (k : ZMod N)
    (∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-z) -
      S M * ((M + 1 : ℕ) : ℂ) ^ (-z) +
      ∑' k : ℕ, S (k + M + 1) * (((k + M + 1 : ℕ) : ℂ) ^ (-z) -
        ((k + M + 2 : ℕ) : ℂ) ^ (-z))) =
    LFunction χ z := by
  intro S
  have hz0 : 0 < z.re := lt_trans zero_lt_one hz
  have hlhs : Filter.Tendsto (fun R : ℕ => ∑ n ∈ Finset.Icc 1 R, χ (n : ZMod N) * (n : ℂ) ^ (-z))
      Filter.atTop (𝓝 (LFunction χ z)) := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hz]
    refine ((DirichletCharacter.LSeriesSummable_of_one_lt_re χ hz).hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_add_atTop_nat 1)).congr fun R => ?_
    rw [Function.comp_apply, Finset.sum_range_eq_add_Ico _ (Nat.succ_le_succ R.zero_le),
      LSeries.term_zero, zero_add, Nat.succ_eq_add_one, Finset.Ico_add_one_right_eq_Icc]
    exact Finset.sum_congr rfl fun n hn => by
      rw [LSeries.term_of_ne_zero (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hn).1),
        div_eq_mul_inv, ← Complex.cpow_neg]
  have hbd_rem : Filter.Tendsto (fun R : ℕ => S R * ((R + 1 : ℕ) : ℂ) ^ (-z))
      Filter.atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hreal := (((tendsto_rpow_neg_atTop hz0).comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).const_mul
      (2 * Real.sqrt N * Real.log N))
    rw [mul_zero] at hreal
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hreal
      (fun _ => norm_nonneg _) fun R => ?_
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos R), Complex.neg_re]
    exact mul_le_mul_of_nonneg_right (norm_partialSum_le hχ R)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have htail_sum : Summable (fun k : ℕ =>
      S (k + M + 1) * (((k + M + 1 : ℕ) : ℂ) ^ (-z) - ((k + M + 2 : ℕ) : ℂ) ^ (-z))) :=
    Summable.of_norm_bounded ((summable_add_rpow_neg_sub_one M hz0).mul_left
      ((2 * Real.sqrt N * Real.log N) * ‖z‖)) fun k => norm_abel_term_le hχ (by omega) hz0
  have htail_tend : Filter.Tendsto (fun R : ℕ =>
      ∑ n ∈ Finset.Icc (M + 1) R, S n * ((n : ℂ) ^ (-z) - ((n + 1 : ℕ) : ℂ) ^ (-z)))
      Filter.atTop (𝓝 (∑' k : ℕ, S (k + M + 1) *
        (((k + M + 1 : ℕ) : ℂ) ^ (-z) - ((k + M + 2 : ℕ) : ℂ) ^ (-z)))) := by
    refine (htail_sum.hasSum.tendsto_sum_nat.comp (Filter.tendsto_sub_atTop_nat M)).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop M] with R hR
    rw [Function.comp_apply, ← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range,
      show R + 1 - (M + 1) = R - M by omega]
    exact Finset.sum_congr rfl fun k _ => by
      simp only [show M + 1 + k = k + M + 1 by omega, show k + M + 1 + 1 = k + M + 2 by omega]
  have hrhs := ((tendsto_const_nhds.add hbd_rem).add htail_tend).congr'
    (by filter_upwards [Filter.eventually_ge_atTop M] with R hR
        exact (partial_sum_abel_identity χ M R hR z).symm)
  rw [add_zero] at hrhs
  exact tendsto_nhds_unique hrhs hlhs

/-- **Abel Partial-Summation Continuation of `LFunction χ s`**: for any non-principal character
`χ : DirichletCharacter ℂ N` (`χ ≠ 1`), any cutoff `M : ℕ`, and all `s : ℂ` with `0 < s.re`,
`LFunction χ s` equals the Abel-summed tail series starting at `M`. -/
theorem LFunction_eq_abelSummation {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) (M : ℕ) {s : ℂ} (hs : 0 < s.re) :
    LFunction χ s =
      ∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s) -
        (∑ k ∈ Finset.Icc 1 M, χ (k : ZMod N)) * ((M + 1 : ℕ) : ℂ) ^ (-s) +
        ∑' k : ℕ, (∑ j ∈ Finset.Icc 1 (k + M + 1), χ (j : ZMod N)) *
          (((k + M + 1 : ℕ) : ℂ) ^ (-s) - ((k + M + 2 : ℕ) : ℂ) ^ (-s)) := by
  let U : Set ℂ := {z : ℂ | 0 < z.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  refine (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    ((abelSummation_differentiableOn hχ M).analyticOnNhd hU_open)
    ((DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU_open)
    (convex_halfSpace_gt Complex.reCLM.isLinear 0).isPreconnected
    (show (0 : ℝ) < (2 : ℂ).re by norm_num) ?_ hs).symm
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
  exact abelSummation_eq_LFunction_of_one_lt_re hχ M hz

private lemma rpow_one_sub_le_max {X : ℝ} (hX : 1 ≤ X) (σ : ℝ) :
    X * X ^ (-σ) ≤ X ^ max (1 - σ) 0 := by
  calc X * X ^ (-σ) = X ^ (1 : ℝ) * X ^ (-σ) := by rw [Real.rpow_one]
    _ = X ^ (1 - σ) := by rw [← Real.rpow_add (by linarith), sub_eq_add_neg]
    _ ≤ X ^ max (1 - σ) 0 := Real.rpow_le_rpow_of_exponent_le hX (le_max_left _ _)

private lemma norm_abel_head_le {N : ℕ} {χ : DirichletCharacter ℂ N}
    {s : ℂ} (hlo : 1 / 4 ≤ s.re) (hN3 : (3 : ℝ) ≤ N) (hX1 : 1 ≤ Real.sqrt N * (|s.im| + 2))
    (hM1 : 1 ≤ Nat.ceil (Real.sqrt N * (|s.im| + 2))) :
    let t' : ℝ := |s.im| + 2
    let X : ℝ := Real.sqrt N * t'
    let M : ℕ := Nat.ceil X
    ‖∑ n ∈ Finset.Icc 1 M, χ (n : ZMod N) * (n : ℂ) ^ (-s)‖ ≤
      6 * X ^ max (1 - s.re) 0 * Real.log ((N : ℝ) * t') := by
  intro t' X M
  set e : ℝ := max (1 - s.re) 0
  have hM_le_2X : (M : ℝ) ≤ 2 * X := by linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X)]
  have hsum_le : ∑ n ∈ Finset.Icc 1 M, ‖χ (n : ZMod N) * (n : ℂ) ^ (-s)‖ ≤
      (M : ℝ) ^ e * ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨hn1, hnM⟩ := Finset.mem_Icc.mp hn
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re]
    refine (mul_le_of_le_one_left (Real.rpow_nonneg hnr.le _) (χ.norm_le_one _)).trans ?_
    rw [show (-s.re : ℝ) = (1 - s.re) + (-1) by ring, Real.rpow_add hnr, Real.rpow_neg_one]
    gcongr
    exact (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (le_max_left _ _)).trans
      (Real.rpow_le_rpow hnr.le (by exact_mod_cast hnM) (le_max_right _ _))
  have hMe : (M : ℝ) ^ e ≤ 2 * X ^ e := by
    refine (Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le_2X (le_max_right _ _)).trans ?_
    rw [Real.mul_rpow zero_le_two (by linarith)]
    simpa only [Real.rpow_one] using mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (max_le (by linarith) zero_le_one))
      (Real.rpow_nonneg (by linarith) _)
  have hlogM : (1 : ℝ) + Real.log M ≤ 3 * Real.log ((N : ℝ) * t') := by
    have hlog1 : 1 < Real.log ((N : ℝ) * t') :=
      Cslib.ForMathlib.Real.one_lt_log_of_three_le (by nlinarith [abs_nonneg s.im])
    have hsqrtN_le : Real.sqrt N ≤ N := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg N, by nlinarith⟩
    have hlog_M : Real.log (M : ℝ) ≤ Real.log 2 + Real.log ((N : ℝ) * t') :=
      (Real.log_le_log (by exact_mod_cast hM1)
        (hM_le_2X.trans (by dsimp only [X]; nlinarith [abs_nonneg s.im]))).trans_eq
        (Real.log_mul (by norm_num) (by nlinarith [abs_nonneg s.im]))
    linarith [Real.log_two_lt_d9]
  refine (norm_sum_le _ _).trans (hsum_le.trans ?_)
  rw [show 6 * X ^ e * Real.log ((N : ℝ) * t') = 2 * X ^ e * (3 * Real.log ((N : ℝ) * t')) by ring]
  exact mul_le_mul hMe ((by simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv,
    Rat.cast_natCast] using harmonic_le_one_add_log M :
    ∑ n ∈ Finset.Icc 1 M, (n : ℝ)⁻¹ ≤ 1 + Real.log M).trans hlogM)
    (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)

private lemma norm_abel_tail_le {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    (hχ : χ ≠ 1) {s : ℂ} (hlo : 1 / 4 ≤ s.re) (hN3 : (3 : ℝ) ≤ N)
    (hX1 : 1 ≤ Real.sqrt N * (|s.im| + 2)) (hM1 : 1 ≤ Nat.ceil (Real.sqrt N * (|s.im| + 2)))
    (hlogN_le : Real.log N ≤ Real.log ((N : ℝ) * (|s.im| + 2))) :
    let t' : ℝ := |s.im| + 2
    let X : ℝ := Real.sqrt N * t'
    let M : ℕ := Nat.ceil X
    ‖∑' k : ℕ, (∑ j ∈ Finset.Icc 1 (k + M + 1), χ (j : ZMod N)) *
        (((k + M + 1 : ℕ) : ℂ) ^ (-s) - ((k + M + 2 : ℕ) : ℂ) ^ (-s))‖ ≤
      10 * X ^ max (1 - s.re) 0 * Real.log ((N : ℝ) * t') := by
  intro t' X M
  have hσ_pos : 0 < s.re := by linarith
  have hnorm_s_div : ‖s‖ / s.re ≤ 5 * t' := by
    have hinv : s.re⁻¹ ≤ 4 := (inv_le_comm₀ hσ_pos (by norm_num)).mpr (by linarith)
    have hle := mul_le_mul_of_nonneg_right (Complex.norm_le_abs_re_add_abs_im s)
      (inv_nonneg.mpr hσ_pos.le)
    rw [← div_eq_mul_inv, abs_of_pos hσ_pos, add_mul, mul_inv_cancel₀ hσ_pos.ne'] at hle
    dsimp only [t']
    nlinarith [abs_nonneg s.im]
  let B : ℝ := 2 * Real.sqrt N * Real.log N
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (norm_partialSum_le hχ 0)
  have hterm_bd := fun k : ℕ => norm_abel_term_le hχ (by omega : 1 ≤ k + M + 1) hσ_pos
  have hsum_term := Summable.of_norm_bounded
    ((summable_add_rpow_neg_sub_one M hσ_pos).mul_left (B * ‖s‖)) hterm_bd
  calc ‖∑' k : ℕ, _‖
      ≤ B * ‖s‖ * ∑' k : ℕ, ((k + M + 1 : ℕ) : ℝ) ^ (-s.re - 1) := by
        rw [← tsum_mul_left]
        exact (norm_tsum_le_tsum_norm hsum_term.norm).trans (hsum_term.norm.tsum_le_tsum hterm_bd
          ((summable_add_rpow_neg_sub_one M hσ_pos).mul_left (B * ‖s‖)))
    _ ≤ B * (‖s‖ / s.re) * (M : ℝ) ^ (-s.re) :=
        (mul_le_mul_of_nonneg_left (tsum_add_rpow_neg_sub_one_le hM1 hσ_pos)
          (mul_nonneg hB0 (norm_nonneg s))).trans_eq (by ring)
    _ ≤ (2 * Real.sqrt N * Real.log N) * (5 * t') * X ^ (-s.re) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hnorm_s_div hB0)
          (Real.rpow_le_rpow_of_nonpos (by linarith) (Nat.le_ceil X) (by linarith))
          (Real.rpow_nonneg (Nat.cast_nonneg _) _) (mul_nonneg hB0 (by linarith [abs_nonneg s.im]))
    _ ≤ 10 * X ^ max (1 - s.re) 0 * Real.log ((N : ℝ) * t') := by
        rw [show (2 * Real.sqrt N * Real.log N) * (5 * t') * X ^ (-s.re) =
          10 * (X * X ^ (-s.re)) * Real.log N by dsimp only [X]; ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_left (rpow_one_sub_le_max hX1 s.re) (by norm_num))
          hlogN_le (Real.log_nonneg (by linarith)) (by positivity)

/-- **Explicit Pólya–Vinogradov Strip Bound for `LFunction χ s`**: for any non-principal character
`χ : DirichletCharacter ℂ N` (`χ ≠ 1`) and `1 / 4 ≤ s.re`,
`‖LFunction χ s‖ ≤ 18 * (Real.sqrt N * (|s.im| + 2)) ^ max (1 - s.re) 0 *
  Real.log (N * (|s.im| + 2))`.
In particular, on `[1/4, 1]` it exhibits convexity-grade `N ^ ((1 - s.re) / 2)` growth. -/
theorem norm_LFunction_le_strip {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {s : ℂ} (hlo : 1 / 4 ≤ s.re) :
    ‖LFunction χ s‖ ≤ 18 * (Real.sqrt N * (|s.im| + 2)) ^ max (1 - s.re) 0 *
      Real.log (N * (|s.im| + 2)) := by
  have hN3_r : (3 : ℝ) ≤ N := by
    exact_mod_cast PolyaVinogradov.three_le_of_dirichletCharacter_ne_one hχ
  have hσ_pos : 0 < s.re := by linarith
  set t' : ℝ := |s.im| + 2
  set X : ℝ := Real.sqrt N * t'
  set M : ℕ := Nat.ceil X
  have hX1 : 1 ≤ X := by
    dsimp only [X, t']
    nlinarith [Real.one_le_sqrt.mpr (by linarith : (1 : ℝ) ≤ N), abs_nonneg s.im]
  have hM1 : 1 ≤ M := Nat.one_le_ceil_iff.mpr (by linarith)
  have hlogN_le : Real.log N ≤ Real.log ((N : ℝ) * t') :=
    Real.log_le_log (by linarith) (by dsimp only [t']; nlinarith [abs_nonneg s.im])
  have hT2 : ‖(∑ k ∈ Finset.Icc 1 M, χ (k : ZMod N)) * ((M + 1 : ℕ) : ℂ) ^ (-s)‖ ≤
      2 * X ^ max (1 - s.re) 0 * Real.log ((N : ℝ) * t') := by
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.succ_pos M), Complex.neg_re]
    have h1 := mul_le_mul (norm_partialSum_le hχ M)
      (Real.rpow_le_rpow_of_nonpos (by linarith : 0 < X)
        ((Nat.le_ceil X).trans (by exact_mod_cast Nat.le_succ M)) (by linarith : -s.re ≤ 0))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (by positivity [Real.log_nonneg (by linarith : (1 : ℝ) ≤ N)])
    have h2 : Real.sqrt N * X ^ (-s.re) ≤ X ^ max (1 - s.re) 0 :=
      (mul_le_mul_of_nonneg_right (by dsimp only [X, t']; nlinarith [abs_nonneg s.im] :
        Real.sqrt N ≤ X) (Real.rpow_nonneg (by positivity) _)).trans
        (rpow_one_sub_le_max hX1 s.re)
    exact (h1.trans_eq (by ring)).trans (mul_le_mul (mul_le_mul_of_nonneg_left h2 zero_le_two)
      hlogN_le (Real.log_nonneg (by linarith)) (by positivity))
  rw [LFunction_eq_abelSummation hχ M hσ_pos]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    (norm_abel_head_le hlo hN3_r hX1 hM1) hT2))
    (norm_abel_tail_le hχ hlo hN3_r hX1 hM1 hlogN_le))).trans_eq (by ring)

section RefLowerBound
open scoped LSeries.notation

/-- **Uniform Reference-Line Lower Bound**: for every `χ : DirichletCharacter ℂ N` and `t : ℝ`,
`1 / 3 ≤ ‖LFunction χ (3 / 2 + t * I)‖`. -/
theorem norm_LFunction_three_halves_ge {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (t : ℝ) :
    (1 / 3 : ℝ) ≤ ‖LFunction χ ((3 / 2 : ℝ) + (t : ℂ) * I)‖ := by
  set s : ℂ := (3 / 2 : ℝ) + (t : ℂ) * I
  have hs : 1 < s.re := by
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im]
    norm_num
  have hs_eq : s.re = 3 / 2 := by simp [s]
  have hmul := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
  rw [← DirichletCharacter.LFunction_eq_LSeries χ hs] at hmul
  have hnorm1 : ‖LFunction χ s‖ * ‖LSeries (↗χ * ↗μ) s‖ = 1 := by rw [← norm_mul, hmul, norm_one]
  have hsum_mu : LSeriesSummable (↗χ * ↗μ) s :=
    DirichletCharacter.LSeriesSummable_mul χ (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs)
  have hsplit : LSeries (↗χ * ↗μ) s = LSeries.term (↗χ * ↗μ) s 1 +
      ∑' n : ℕ, LSeries.term (↗χ * ↗μ) s (n + 2) := by
    unfold LSeries
    rw [← hsum_mu.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one,
      LSeries.term_zero, zero_add]
  have hterm1 : ‖LSeries.term (↗χ * ↗μ) s 1‖ ≤ 1 := by
    simp only [LSeries.term_of_ne_zero one_ne_zero, Pi.mul_apply, Nat.cast_one, Complex.one_cpow,
      div_one, ArithmeticFunction.moebius_apply_one, Int.cast_one, mul_one]
    exact χ.norm_le_one 1
  have hbd : ∀ n : ℕ, ‖LSeries.term (↗χ * ↗μ) s (n + 2)‖ ≤
      ((n + 1 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) - 1) := fun n => by
    rw [LSeries.term_of_ne_zero (by omega), Pi.mul_apply, norm_div, norm_mul,
      Complex.norm_intCast, Complex.norm_natCast_cpow_of_pos (by omega), hs_eq,
      div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _), show -(3 / 2 : ℝ) = -(1 / 2 : ℝ) - 1 by
        norm_num]
    have hmu : |(μ (n + 2) : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n + 2)
    have hnum : ‖χ ((n + 2 : ℕ) : ZMod N)‖ * |(μ (n + 2) : ℝ)| ≤ 1 :=
      (mul_le_mul (χ.norm_le_one ((n + 2 : ℕ) : ZMod N)) hmu (abs_nonneg _) zero_le_one).trans
        (by norm_num)
    simpa only [one_mul, add_assoc] using mul_le_mul_of_nonneg_right hnum
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsum_r := summable_add_rpow_neg_sub_one 1 (by norm_num : (0 : ℝ) < 1 / 2)
  have htail_le : ‖∑' n : ℕ, LSeries.term (↗χ * ↗μ) s (n + 2)‖ ≤ 2 := calc
    ‖∑' n : ℕ, LSeries.term (↗χ * ↗μ) s (n + 2)‖
        ≤ ∑' n : ℕ, ‖LSeries.term (↗χ * ↗μ) s (n + 2)‖ :=
          norm_tsum_le_tsum_norm (Summable.of_norm_bounded hsum_r hbd).norm
    _ ≤ ∑' n : ℕ, ((n + 1 + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ) - 1) :=
        (Summable.of_norm_bounded hsum_r hbd).norm.tsum_le_tsum hbd hsum_r
    _ ≤ ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) / (1 / 2 : ℝ) :=
        tsum_add_rpow_neg_sub_one_le le_rfl (by norm_num)
    _ = 2 := by norm_num
  have hmu_le : ‖LSeries (↗χ * ↗μ) s‖ ≤ 3 := by
    rw [hsplit]
    exact (norm_add_le _ _).trans (by linarith)
  have hpos : 0 < ‖LFunction χ s‖ := norm_pos_iff.mpr (left_ne_zero_of_mul_eq_one hmul)
  nlinarith

end RefLowerBound

/-- **Uniform Reference-Line Lower Bound for `LFunctionTrivChar₁`**: for all `N ≥ 1` and `t : ℝ`,
`1 / 6 ≤ ‖LFunctionTrivChar₁ N (3 / 2 + t * I)‖`. -/
theorem norm_LFunctionTrivChar₁_three_halves_ge (N : ℕ) [NeZero N] (t : ℝ) :
    (1 / 6 : ℝ) ≤ ‖LFunctionTrivChar₁ N ((3 / 2 : ℝ) + (t : ℂ) * I)‖ := by
  set s : ℂ := (3 / 2 : ℝ) + (t : ℂ) * I
  have hs1 : s ≠ 1 := ne_of_apply_ne Complex.re (by
    simp only [s, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im]
    norm_num)
  rw [LFunctionTrivChar₁, Function.update_of_ne hs1, norm_mul]
  have hsub : (1 / 2 : ℝ) ≤ ‖s - 1‖ := by
    have hre : (s - 1).re = 1 / 2 := by
      simp only [s, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        mul_zero, Complex.ofReal_im, Complex.I_im, Complex.one_re]
      norm_num
    calc (1 / 2 : ℝ) = |(s - 1).re| := by
          rw [hre]
          norm_num
      _ ≤ ‖s - 1‖ := Complex.abs_re_le_norm (s - 1)
  have hL := norm_LFunction_three_halves_ge (1 : DirichletCharacter ℂ N) t
  exact (by norm_num : (1 / 6 : ℝ) = (1 / 2 : ℝ) * (1 / 3 : ℝ)) ▸
    mul_le_mul hsub hL (by norm_num) (by norm_num)

end PolyaVinogradovAbelSummation

/-! ### Non-vacuity check -/

private example :
    let χ₄ : DirichletCharacter ℂ 4 := ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)
    ‖LFunction χ₄ ((1 / 2 : ℝ) + (3 : ℂ) * I)‖ ≤
      18 * (Real.sqrt 4 * (|(3 : ℝ)| + 2)) ^ max (1 - (1 / 2 : ℝ)) 0 *
        Real.log (4 * (|(3 : ℝ)| + 2)) ∧
    ‖LFunction χ₄ ((3 : ℝ) + (3 : ℂ) * I)‖ ≤
      18 * (Real.sqrt 4 * (|(3 : ℝ)| + 2)) ^ max (1 - (3 : ℝ)) 0 *
        Real.log (4 * (|(3 : ℝ)| + 2)) ∧
    (1 / 3 : ℝ) ≤ ‖LFunction χ₄ ((3 / 2 : ℝ) + (3 : ℂ) * I)‖ ∧
    (1 / 6 : ℝ) ≤ ‖LFunctionTrivChar₁ 4 ((3 / 2 : ℝ) + (3 : ℂ) * I)‖ := by
  intro χ₄
  have hχ₄ : χ₄ ≠ 1 := by
    intro h
    have h3 : χ₄ (3 : ZMod 4) = 1 := h ▸ MulChar.one_apply (by decide : IsUnit (3 : ZMod 4))
    have hval : χ₄ (3 : ZMod 4) = -1 := by
      dsimp [χ₄]
      rw [MulChar.ringHomComp_apply]
      norm_num [show ZMod.χ₄ (3 : ZMod 4) = -1 by decide]
    rw [h3] at hval
    norm_num at hval
  have hre1 : ((1 / 2 : ℝ) + (3 : ℂ) * I).re = 1 / 2 := by simp
  have him1 : ((1 / 2 : ℝ) + (3 : ℂ) * I).im = 3 := by simp
  have hre2 : ((3 : ℝ) + (3 : ℂ) * I).re = 3 := by simp
  have him2 : ((3 : ℝ) + (3 : ℂ) * I).im = 3 := by simp
  have hs1 : (1 / 4 : ℝ) ≤ ((1 / 2 : ℝ) + (3 : ℂ) * I).re := by
    rw [hre1]
    norm_num
  have hs2 : (1 / 4 : ℝ) ≤ ((3 : ℝ) + (3 : ℂ) * I).re := by
    rw [hre2]
    norm_num
  refine ⟨?_, ?_, norm_LFunction_three_halves_ge χ₄ 3,
    norm_LFunctionTrivChar₁_three_halves_ge 4 3⟩
  · simpa only [hre1, him1, Nat.cast_ofNat] using norm_LFunction_le_strip hχ₄ hs1
  · simpa only [hre2, him2, Nat.cast_ofNat] using norm_LFunction_le_strip hχ₄ hs2

end Cslib.ForMathlib.NumberTheory.DirichletL
