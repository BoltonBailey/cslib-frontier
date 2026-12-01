/-
Copyright (c) 2026 Edward Lockhart, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart, Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Fourier.CyclotomicNorm
public import CslibFrontier.Foundations.Analysis.Fourier.GowersNorm
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ordinary-Import Tests for Cyclotomic Norm and Gowers Uniformity Norm Bounds

Exercises the public module interfaces of
`CslibFrontier.Foundations.Analysis.Fourier.CyclotomicNorm` and
`CslibFrontier.Foundations.Analysis.Fourier.GowersNorm` under ordinary `module` imports
(without `import all`) on concrete non-vacuous and boundary instances:

* `CyclotomicNorm`: `n = 1` boundary for `cyclotomic_roots_norm_ge_one`; prime `p = 3`
  non-vanishing equivalence via `aeval_omega_pow_ne_zero_iff`; multivariate bounds for `t = 0`
  and `p = ![2, 3]` via `multivariate_cyclotomic_roots_norm_ge_one`; sharp bounded granularity
  lower bounds for both even (`p = 2`) and odd (`p = 3`) primes via
  `norm_ge_of_isBoundedGranularZp`; and the zero boundary witness showing `v ≠ 0` is needed.
* `GowersNorm`: `iterAddDeriv` additive laws over `fwdDiff`; a mod-1 linear phase on `ZMod 2`
  whose 2-fold `iterAddDeriv` takes nonzero integer values `±1`, illustrating both
  `gowersNorm_mul_phase_eq` at `d = 2` and strict monotonicity `‖g‖_{U^1} = 0 < 1 = ‖g‖_{U^2}`;
  and the 3-AP system over `𝔽_3` (plus a proportional counterexample and the `Fin 0 → ZMod 3`
  boundary) exercising `HasFiniteComplexity`, `norm_linearFormExpectationC_le_gowersNorm`, and
  `hasComplexityAtMost_of_hasFiniteComplexity`.
-/

@[expose] public section

namespace Cslib.Fourier.Tests

open Cslib.Fourier

open scoped Polynomial

section CyclotomicNormTests

theorem cyclotomic_roots_norm_ge_one_one :
    1 ≤ ‖∏ i : (ZMod 1)ˣ, Polynomial.aeval ((1 : ℂ) ^ (i : ZMod 1).val) (Polynomial.C (2 : ℤ))‖ :=
  cyclotomic_roots_norm_ge_one (n := 1) IsPrimitiveRoot.one (Polynomial.C (2 : ℤ))
    (by rw [Polynomial.aeval_C]; norm_num)

private lemma omega_three_ne_one : omega 3 ≠ 1 := by
  intro h
  have hprim := isPrimitiveRoot_omega (n := 3) (by decide)
  have hdvd : 3 ∣ 1 := hprim.dvd_of_pow_eq_one 1 (by simpa using h)
  omega

theorem aeval_omega_pow_ne_zero_iff_three :
    Polynomial.aeval (omega 3 ^ 2) (Polynomial.X - 1 : ℤ[X]) ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hne : Polynomial.aeval (omega 3) (Polynomial.X - 1 : ℤ[X]) ≠ 0 := by
    simpa [sub_eq_zero] using omega_three_ne_one
  exact (aeval_omega_pow_ne_zero_iff (p := 3) (isPrimitiveRoot_omega (by decide))
    (Polynomial.X - 1) (i := 2) (by decide) (by decide)).mpr hne

theorem multivariate_cyclotomic_roots_norm_ge_one_zero :
    1 ≤ ‖∏ j : (∀ i : Fin 0, (ZMod (Fin.elim0 i : ℕ))ˣ),
      MvPolynomial.aeval
        (fun i : Fin 0 => omega (Fin.elim0 i) ^ (Units.val (j i)).val)
        (MvPolynomial.C (1 : ℤ))‖ := by
  have : ∀ i : Fin 0, Fact (Nat.Prime (Fin.elim0 i)) := fun i => Fin.elim0 i
  convert multivariate_cyclotomic_roots_norm_ge_one (t := 0) (p := Fin.elim0)
    (fun i => Fin.elim0 i) (MvPolynomial.C (1 : ℤ)) (by simp)

theorem multivariate_cyclotomic_roots_norm_ge_one_two_three :
    let p : Fin 2 → ℕ := ![2, 3]
    letI : ∀ i : Fin 2, Fact (p i).Prime := fun i => by fin_cases i <;> exact ⟨by decide⟩
    1 ≤ ‖∏ j : (∀ i : Fin 2, (ZMod (p i))ˣ),
      MvPolynomial.aeval (fun i => omega (p i) ^ (j i : ZMod (p i)).val)
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ)‖ := by
  intro p
  let _ : ∀ i : Fin 2, Fact (p i).Prime := fun i => by fin_cases i <;> exact ⟨by decide⟩
  have hdist : Function.Injective p := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [p] at hab ⊢
  have h2 : omega 2 = -1 := by
    rw [omega]
    have harg : (2 * Real.pi * Complex.I / ((2 : ℕ) : ℂ)) = Real.pi * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_pi_mul_I]
  have hne : MvPolynomial.aeval (fun i => omega (p i))
      (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
    simp only [map_add, MvPolynomial.aeval_X, p, Matrix.cons_val_zero, Matrix.cons_val_one, h2]
    intro h0
    apply omega_three_ne_one
    linear_combination h0
  exact multivariate_cyclotomic_roots_norm_ge_one hdist
    (MvPolynomial.X 0 + MvPolynomial.X 1) hne

theorem norm_ge_of_isBoundedGranularZp_two :
    (1 : ℝ) / ((2 : ℝ) ^ 1) ^ (2 / 2) ≤ ‖((1 : ℂ) / 2)‖ := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hv : IsBoundedGranularZp 2 1 ((1 : ℂ) / 2) :=
    ⟨1, by rw [Polynomial.coeffNorm1_one]; decide, by simp⟩
  exact norm_ge_of_isBoundedGranularZp (p := 2) (k := 1) hv (by norm_num)

theorem norm_ge_of_isBoundedGranularZp_three :
    (1 : ℝ) / ((3 : ℝ) ^ 1) ^ (3 / 2) ≤ ‖((1 + omega 3) / 3 : ℂ)‖ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpoly : (1 + Polynomial.X : ℤ[X]).coeffNorm1 ≤ 3 ^ 1 := by
    calc (1 + Polynomial.X : ℤ[X]).coeffNorm1
        ≤ (1 : ℤ[X]).coeffNorm1 + (Polynomial.X : ℤ[X]).coeffNorm1 :=
          Polynomial.coeffNorm1_add_le 1 Polynomial.X
      _ = 2 := by rw [Polynomial.coeffNorm1_one, Polynomial.coeffNorm1_X]
      _ ≤ 3 ^ 1 := by decide
  have hne : ((1 + omega 3) / 3 : ℂ) ≠ 0 := by
    intro h0
    have h1 : 1 + omega 3 = 0 := by
      have := congrArg (· * (3 : ℂ)) h0
      simpa using this
    have hneg : omega 3 = -1 := by linear_combination h1
    have hpow := (isPrimitiveRoot_omega (n := 3) (by decide)).pow_eq_one
    rw [hneg] at hpow
    norm_num at hpow
  have hv : IsBoundedGranularZp 3 1 ((1 + omega 3) / 3 : ℂ) :=
    ⟨1 + Polynomial.X, hpoly, by simp⟩
  exact norm_ge_of_isBoundedGranularZp (p := 3) (k := 1) hv hne

theorem isBoundedGranularZp_zero_boundary : IsBoundedGranularZp 3 1 0 :=
  ⟨0, by rw [Polynomial.coeffNorm1_zero]; exact Nat.zero_le _, by simp⟩

end CyclotomicNormTests

section GowersNormTests

/-- Mod-1 linear phase `x ↦ x.val / 2` on `ZMod 2`, yielding `exp(2πi P(x)) = (-1)^x`. -/
noncomputable def halfPhaseZMod2 (x : ZMod 2) : ℝ :=
  (x.val : ℝ) / 2

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

private lemma iterAddDeriv_halfPhaseZMod2_int (h : Fin 2 → ZMod 2) (x : ZMod 2) :
    ∃ k : ℤ, iterAddDeriv h halfPhaseZMod2 x = (k : ℝ) := by
  rw [iterAddDeriv_succ, iterAddDeriv_succ, iterAddDeriv_zero]
  simp only [fwdDiff]
  have hsucc : (0 : Fin 1).succ = (1 : Fin 2) := rfl
  rw [hsucc]
  rcases zmod2_eq_zero_or_one (h 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (h 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one x with rfl | rfl
  · exact ⟨0, by simp [h0, h1, halfPhaseZMod2]⟩
  · exact ⟨0, by simp [h0, h1, halfPhaseZMod2]⟩
  · exact ⟨0, by simp [h0, h1, halfPhaseZMod2]⟩
  · exact ⟨0, by simp [h0, h1, halfPhaseZMod2]⟩
  · exact ⟨0, by simp [h0, h1, halfPhaseZMod2]⟩
  · exact ⟨0, by simp [h0, h1, halfPhaseZMod2]⟩
  · refine ⟨-1, ?_⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [h0, h1, zero_add, h11, halfPhaseZMod2, ZMod.val_zero, ZMod.val_one]
    norm_num
  · refine ⟨1, ?_⟩
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    simp only [h0, h1, h11, zero_add, halfPhaseZMod2, ZMod.val_zero, ZMod.val_one]
    norm_num

private lemma cexp_halfPhaseZMod2 (x : ZMod 2) :
    Complex.exp (2 * Real.pi * Complex.I * (halfPhaseZMod2 x : ℂ)) =
      if x = 0 then 1 else -1 := by
  rcases zmod2_eq_zero_or_one x with rfl | rfl
  · simp [halfPhaseZMod2]
  · simp only [halfPhaseZMod2, ZMod.val_one, Nat.cast_one, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    have harg : 2 * Real.pi * Complex.I * (1 / 2 : ℂ) = Real.pi * Complex.I := by ring
    rw [harg, Complex.exp_pi_mul_I]
    simp

theorem gowersNorm_zmod2_phase_and_strict_mono :
    let f : ZMod 2 → ℂ := fun _ => 1
    let g : ZMod 2 → ℂ := fun x =>
      f x * Complex.exp (2 * Real.pi * Complex.I * (halfPhaseZMod2 x : ℂ))
    gowersNorm 1 f = 1 ∧ gowersNorm 1 g = 0 ∧
      gowersNorm 2 g = gowersNorm 2 f ∧ gowersNorm 2 f = 1 ∧
      gowersNorm 1 g < gowersNorm 2 g := by
  intro f g
  have hf1 : gowersNorm 1 f = 1 := by
    rw [gowersNorm_one_eq]
    simp [f]
  have hg1 : gowersNorm 1 g = 0 := by
    rw [gowersNorm_one_eq]
    have hsum : ∑ x : ZMod 2, g x = 0 := by
      have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
      rw [huniv, Finset.sum_pair (by decide)]
      simp [g, f, cexp_halfPhaseZMod2]
    rw [hsum, zero_div, norm_zero]
  have hphase : gowersNorm 2 g = gowersNorm 2 f :=
    gowersNorm_mul_phase_eq f halfPhaseZMod2 iterAddDeriv_halfPhaseZMod2_int
  have hf2 : gowersNorm 2 f = 1 := by
    rw [gowersNorm_eq, gowersNormPow_eq]
    have hiter : ∀ (h : Fin 2 → ZMod 2) (x : ZMod 2), iterMulDeriv h f x = 1 := by
      intro h x
      simp only [iterMulDeriv_succ, mulDeriv_apply, iterMulDeriv_zero, f, map_one, mul_one]
    simp_rw [hiter]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card,
      nsmul_eq_mul, mul_one]
    norm_num
  refine ⟨hf1, hg1, hphase, hf2, ?_⟩
  rw [hg1, hphase, hf2]
  norm_num

theorem iterAddDeriv_laws_smoke (h : Fin 2 → ZMod 2) :
    iterAddDeriv h (halfPhaseZMod2 + -halfPhaseZMod2) = 0 ∧
      iterAddDeriv h ((2 : ℕ) • halfPhaseZMod2) = (2 : ℕ) • iterAddDeriv h halfPhaseZMod2 ∧
      iterAddDeriv h (fun _ : ZMod 2 => (5 : ℝ)) = 0 := by
  refine ⟨?_, iterAddDeriv_const_smul 2 h halfPhaseZMod2, iterAddDeriv_const h (5 : ℝ)⟩
  rw [iterAddDeriv_add, iterAddDeriv_neg, add_neg_cancel]

/-- Three-term arithmetic progression system `x`, `x + y`, `x + 2y` over `𝔽_3`. -/
def threeAPSystem : LinearFormSystem 3 (Fin 3) 2 :=
  ![![1, 0], ![1, 1], ![1, 2]]

theorem hasFiniteComplexity_threeAP :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    HasFiniteComplexity (p := 3) threeAPSystem := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [hasFiniteComplexity_iff]
  refine ⟨fun i => ?_, fun i j hij c heq => ?_⟩
  · fin_cases i <;> intro h0
    all_goals
      have := congrFun h0 0
      simp [threeAPSystem] at this
  · fin_cases i <;> fin_cases j
    all_goals
      first
      | exact hij rfl
      | have h0 := congrFun heq 0
        have h1 := congrFun heq 1
        simp only [threeAPSystem, Pi.smul_apply, smul_eq_mul] at h0 h1
        revert c h0 h1
        decide

theorem not_hasFiniteComplexity_proportional :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    ¬ HasFiniteComplexity (p := 3) (![![1, 1], ![2, 2]] : LinearFormSystem 3 (Fin 2) 2) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [hasFiniteComplexity_iff]
  rintro ⟨_, hpair⟩
  exact hpair 0 1 (by decide) 2 (by ext k; fin_cases k <;> decide)

theorem threeAP_vonNeumann_and_analytic_control :
    letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    (∀ (f : Fin 3 → ZMod 3 → ℂ), (∀ i x, ‖f i x‖ ≤ 1) →
      ‖linearFormExpectationC threeAPSystem f‖ ≤ gowersNorm 2 (f 0)) ∧
    (∀ (f : Fin 3 → (Fin 0 → ZMod 3) → ℂ), (∀ i x, ‖f i x‖ ≤ 1) →
      ‖linearFormExpectationC threeAPSystem f‖ ≤ gowersNorm 2 (f 0)) ∧
    (∃ δ : ℝ, 0 < δ ∧
      ∀ (f : Fin 3 → (Fin 1 → ZMod 3) → ℝ),
        (∀ i x, |f i x| ≤ 1) →
        (∃ i, gowersNorm 2 (fun x => (f i x : ℂ)) ≤ δ) →
        |linearFormExpectation threeAPSystem f| ≤ (1 / 2 : ℝ)) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hfc := hasFiniteComplexity_threeAP
  have hcard : 2 ≤ Fintype.card (Fin 3) := by decide
  refine ⟨fun f hf => ?_, fun f hf => ?_, ?_⟩
  · simpa [Fintype.card_fin] using
      norm_linearFormExpectationC_le_gowersNorm (V := ZMod 3) hfc hcard f hf 0
  · simpa [Fintype.card_fin] using
      norm_linearFormExpectationC_le_gowersNorm (V := Fin 0 → ZMod 3) hfc hcard f hf 0
  · have hcomp := hasComplexityAtMost_of_hasFiniteComplexity hfc hcard
    rw [hasComplexityAtMost_iff] at hcomp
    obtain ⟨δ, hδ, hbound⟩ := hcomp (1 / 2 : ℝ) (by norm_num)
    exact ⟨δ, hδ, fun f hf hsmall => hbound 1 f hf (by simpa [Fintype.card_fin] using hsmall)⟩

end GowersNormTests

end Cslib.Fourier.Tests
