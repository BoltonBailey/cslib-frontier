/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Control
public import CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient
public import CslibFrontier.Crypto.Game.Concrete

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.Product.Resample

/-!
# Finite-control concrete bounds and parameter separations for prime-modulus LWE

Packages `CslibFrontier.Crypto.Computational.LWE.SearchToDecision.Efficient` and
`CslibFrontier.Crypto.Computational.LWE.PrimeModulus` with finite-control concrete security
predicates, quantitative search-to-decision bounds, asymptotic recovery, and parameter/noiseless
sharpness witnesses (`#4088`, `#5285`):

* **Finite-control `PrimeSearchLWE` admissibility & asymptotic recovery:**
  `WithinPrimeSearchControl` (over `encProd encUnary encBits` and `encBits`) and
  `primeSearchLWE_of_controlWithin`, together with end-to-end decision recovery
  `primeDecisionLWE_of_primeSearchLWE_controlWithin` via `primeDecisionLWE_of_primeSearchLWE`.
* **Concrete finite-sample search-to-decision bounds & `ControlProfile` extraction:**
  `searchToDecisionTVError`, the conditional algebraic helper
  `advantage_le_sqrt_log_of_search_succ_le`, and the uniform strict-PPT existential `ControlProfile`
  extractions `exists_controlProfile_advantage_le_sqrt_log_of_succWithin` and
  `exists_controlProfile_advantage_lt_inv_of_succWithin` (instantiating
  `fortyThreeEightieths_le_searchGame_reduceSearchToDecisionWord` with `searchAmpTrials` and
  `searchAmpWidth` without open reduction-time assumptions).
* **Zero-sample (`m = 0`) and small-secret separations:** `realEnsemble_m_zero_eq_uniformEnsemble`,
  `primeDecisionLWE_m_zero`, and `succProbability_searchGame_m_zero_le` prove exact zero decision
  advantage even under zero noise together with an unconditional `(q ^ n)⁻¹` search ceiling, while
  `primeZeroSecretSolver` achieves exact `(q ^ n)⁻¹` search success across all `m` and `noise`,
  refuting finite-control `SuccWithin` below `(q ^ n)⁻¹` and asymptotic `PrimeSearchLWE` whenever
  `(q ^ n)⁻¹` is non-negligible (`exists_controlProfile_not_primeSearchLWE_succWithin`,
  `not_primeSearchLWE_of_nonnegl_inv_pow`).
* **Noiseless (`PMF.pure 0`) decision and amplified-search refutations:** noncomputable
  information-theoretic `primeZeroNoiseRangeDist` (no `IsPPT` certificate) gives non-trivial
  `1 - q ^ n / q ^ m` advantage whenever `n κ < m κ`, and computable uniform strict-PPT
  `primeZeroNoiseFixedDist` achieves exact `9 / 16` decision advantage and `≥ 43 / 80` amplified
  search success at `(n, m, q) = (1, 2, 2)`, refuting finite-control and asymptotic
  `PrimeDecisionLWE`
  (`exists_controlProfile_not_primeDecisionLWE_indistinguishableWithin_fixedZeroNoise`,
  `not_primeDecisionLWE_fixedZeroNoise`) as well as finite-control `PrimeSearchLWE` on
  `searchSamples` below `43 / 80` (`fortyThreeEightieths_le_searchGame_fixedZeroNoise`,
  `exists_controlProfile_not_primeSearchLWE_fixedZeroNoise`).

## Main definitions

* `Cslib.Crypto.PrimeLWE.WithinPrimeSearchControl`: finite-control `ControlProfile` admissibility
  predicate for prime-modulus search-LWE solvers over `encProd encUnary encBits`.
* `Cslib.Crypto.PrimeLWE.searchToDecisionTVError`: concrete approximate-sampling TV error
  for `reduceSearchToDecisionWord`.
* `Cslib.Crypto.PrimeLWE.primeZeroSecretSolver`: computable uniform strict-PPT constant zero-secret
  solver achieving `(q ^ n)⁻¹` search success.
* `Cslib.Crypto.PrimeLWE.primeZeroNoiseRangeDist`, `Cslib.Crypto.PrimeLWE.primeZeroNoiseFixedDist`:
  parameterized range distinguisher and computable `(1, 2, 2)` noiseless distinguisher.

## Main results

* `Cslib.Crypto.PrimeLWE.primeSearchLWE_of_controlWithin`,
  `Cslib.Crypto.PrimeLWE.primeDecisionLWE_of_primeSearchLWE_controlWithin`: asymptotic
  `PrimeSearchLWE` and `PrimeDecisionLWE` recovery from finite-control search bounds.
* `Cslib.Crypto.PrimeLWE.advantage_le_sqrt_log_of_search_succ_le` (conditional algebraic
  inversion helper for `searchToDecisionWord`, not a standalone security theorem),
  `Cslib.Crypto.PrimeLWE.exists_controlProfile_advantage_le_sqrt_log_of_succWithin`,
  `Cslib.Crypto.PrimeLWE.exists_controlProfile_advantage_lt_inv_of_succWithin`: concrete
  search-to-decision advantage bounds and existential `ControlProfile` extractions.
* `Cslib.Crypto.PrimeLWE.primeDecisionLWE_m_zero`,
  `Cslib.Crypto.PrimeLWE.succProbability_searchGame_m_zero_le`,
  `Cslib.Crypto.PrimeLWE.succProbability_searchGame_primeZeroSecretSolver`,
  `Cslib.Crypto.PrimeLWE.exists_controlProfile_not_primeSearchLWE_succWithin`,
  `Cslib.Crypto.PrimeLWE.not_primeSearchLWE_of_nonnegl_inv_pow`: zero-sample separation and blind
  zero-secret sharpness/refutations.
* `Cslib.Crypto.PrimeLWE.one_sub_le_advantage_primeZeroNoiseRangeDist`,
  `Cslib.Crypto.PrimeLWE.advantage_primeZeroNoiseFixedDist_eq`,
  `Cslib.Crypto.PrimeLWE.not_primeDecisionLWE_fixedZeroNoise`,
  `Cslib.Crypto.PrimeLWE.fortyThreeEightieths_le_searchGame_fixedZeroNoise`,
  `Cslib.Crypto.PrimeLWE.exists_controlProfile_not_primeSearchLWE_fixedZeroNoise`: noiseless
  `PrimeDecisionLWE` and amplified-search refutations (`ControlProfile` version in
  `exists_controlProfile_not_primeDecisionLWE_indistinguishableWithin_fixedZeroNoise`).

## References

* [O. Regev, *On lattices, learning with errors, random linear codes, and cryptography*][Regev2009],
  Section 2 (p. 15) and Lemma 4.2 (p. 31), May 2, 2009 author PDF.
-/

public section

namespace Cslib.Crypto.PrimeLWE

open LWE Cslib Cslib.Probability Probability.ControlTime Turing.MultiTapeTM
open scoped NNReal ENNReal _root_.Matrix

/-! ### Finite-control admissibility and asymptotic recovery -/

/-- Finite-control admissibility predicate for prime-modulus search-LWE solvers over
`encProd encUnary encBits` and raw output bits `encBits` (`#4088`, `#5285`). -/
abbrev WithinPrimeSearchControl (_κ : ℕ) (B : ControlProfile)
    (adversary : ℕ → List Bool → ProbComp (List Bool)) : Prop :=
  WithinControlProfile (encProd encUnary encBits) encBits _κ B fun x => adversary x.1 x.2

/-- Recover asymptotic `PrimeSearchLWE` from finite-control `WithinPrimeSearchControl` success
bounds that are negligible along every polynomially bounded step profile (`#4088`, `#5285`). -/
theorem primeSearchLWE_of_controlWithin (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) {ε : ℕ → ControlProfile → ℝ≥0}
    (hconc : Game.SuccWithin
      (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
        searchGame (n κ) (m κ) (q κ) (noise κ) (A κ))
      WithinPrimeSearchControl ε)
    (hneg : ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    PrimeSearchLWE n m q noise := by
  intro adversary hadversary
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hadversary
  exact negligible_of_le (hneg B hB) fun κ => hconc κ B adversary (hw κ)

/-! ### Concrete search-to-decision advantage bounds and finite-control extraction -/

/-- Total-variation approximation error charged by `ProbComp.sampleModNat width q` across all
`N * (m * (n + 1) + n * q * (n + m))` uniform residue draws in `reduceSearchToDecisionWord`. -/
@[expose] noncomputable def searchToDecisionTVError (n m q N width : ℕ) : ℝ :=
  ((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width)

/-- Conditional algebraic inversion helper for `searchToDecisionWord` (not a standalone security
theorem): whenever `0 < N`, `reduceSearchToDecisionWord` succeeds with probability at most `s`, and
`s + searchToDecisionTVError n m q N width < 1`, the distinguishing advantage of `adversary κ` is
bounded by `Real.sqrt (8 / N * Real.log (2 * (n * q + 1) / (1 - s - TV)))`. -/
theorem advantage_le_sqrt_log_of_search_succ_le {n m q : ℕ} [Fact (Nat.Prime q)]
    {noise : PMF (ZMod q)} (κ : ℕ) (adversary : ℕ → List Bool → ProbComp Bool)
    (N width : ℕ) {s : ℝ} (hN : 0 < N)
    (hs : (Game.succProbability (searchGame n (searchSamples n q N m) q noise
      (reduceSearchToDecisionWord κ n m q N width adversary)) : ℝ) ≤ s)
    (hlt : s + searchToDecisionTVError n m q N width < 1) :
    (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
        (adversary κ))
      (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
        (adversary κ)) : ℝ) ≤
      Real.sqrt (8 / (N : ℝ) *
        Real.log (2 * ((n * q + 1 : ℕ) : ℝ) /
          (1 - s - searchToDecisionTVError n m q N width))) := by
  let adv : ℝ := Game.advantage
    (distinguishingGame (realEnsemble (fun _ => n) (fun _ => m) (fun _ => q) (fun _ => noise) 0)
      (adversary κ))
    (distinguishingGame (uniformEnsemble (fun _ => n) (fun _ => m) (fun _ => q) 0)
      (adversary κ))
  let tv : ℝ := searchToDecisionTVError n m q N width
  let A : ℝ := 2 * ((n * q + 1 : ℕ) : ℝ)
  have hbound := searchToDecisionWord (n := n) (m := m) (q := q) (noise := noise) κ adversary
    N width
  have htv_eq : ((N * (m * (n + 1) + n * q * (n + m)) : ℕ) : ℝ) * ((q : ℝ) / 2 ^ width) = tv := rfl
  have hnum : 0 < 1 - s - tv := by dsimp only [tv]; linarith
  have hA : 0 < A := by dsimp only [A]; positivity
  have hmul_le : 1 - s - tv ≤ A * Real.exp (-((N : ℝ) * adv ^ 2 / 8)) := by
    have h1 := (show (1 : ℝ) - (n * q + 1 : ℝ) * (2 * Real.exp (-(N * adv ^ 2) / 8)) - tv ≤ _ from
      by simpa only [htv_eq, adv] using hbound).trans hs
    dsimp only [A]
    push_cast
    rw [neg_div] at h1
    linarith
  have hexp_le : Real.exp ((N : ℝ) * adv ^ 2 / 8) ≤ A / (1 - s - tv) := by
    have hdiv_le := (div_le_iff₀ hA).mpr (by linarith : 1 - s - tv ≤ Real.exp _ * A)
    rw [Real.exp_neg, ← one_div] at hdiv_le
    simpa only [inv_div, one_div, inv_inv] using inv_anti₀ (div_pos hnum hA) hdiv_le
  have hlog : (N : ℝ) * adv ^ 2 / 8 ≤ Real.log (A / (1 - s - tv)) :=
    Real.log_exp ((N : ℝ) * adv ^ 2 / 8) ▸ Real.log_le_log (Real.exp_pos _) hexp_le
  refine Real.le_sqrt_of_sq_le ((le_of_eq ?_).trans
    (mul_le_mul_of_nonneg_left hlog (by positivity)))
  rw [div_mul_div_comm, mul_comm (8 : ℝ), mul_assoc,
    mul_div_mul_left _ _ (Nat.cast_pos.mpr hN).ne', mul_div_cancel_right₀ _ (by norm_num)]

/-- Uniform strict-PPT finite-control search-to-decision concrete bound: for unary polynomial-time
parameter schedules `(n, m, q, N, width)` and any uniform strict-PPT decision distinguisher
`adversary`, there exists a single polynomially bounded `ControlProfile` `B` (obtained existentially
from `IsPPT` rather than via an explicit `ControlProfile → ControlProfile` overhead map) such that
for any `noise` and any concrete `WithinPrimeSearchControl` bound `ε` on `searchSamples`, the
advantage is at most `sqrt(log(...) / N)` whenever `0 < N κ` and `ε κ B + TV < 1`. -/
theorem exists_controlProfile_advantage_le_sqrt_log_of_succWithin {n m q N width : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary)
    (hwidth : ComputableInPolyTime width encUnary encUnary)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (noise : (κ : ℕ) → PMF (ZMod (q κ))) {ε : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin
          (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
            searchGame (n κ) (searchSamples (n κ) (q κ) (N κ) (m κ)) (q κ) (noise κ) (A κ))
          WithinPrimeSearchControl ε →
        ∀ κ : ℕ, 0 < N κ →
          (ε κ B : ℝ) + searchToDecisionTVError (n κ) (m κ) (q κ) (N κ) (width κ) < 1 →
          (Game.advantage
            (distinguishingGame (realEnsemble n m q noise κ) (adversary κ))
            (distinguishingGame (uniformEnsemble n m q κ) (adversary κ)) : ℝ) ≤
            Real.sqrt (8 / (N κ : ℝ) *
              Real.log (2 * ((n κ * q κ + 1 : ℕ) : ℝ) /
                (1 - ε κ B - searchToDecisionTVError (n κ) (m κ) (q κ) (N κ) (width κ)))) := by
  let red : ℕ → List Bool → ProbComp (List Bool) := fun κ word =>
    reduceSearchToDecisionWord κ (n κ) (m κ) (q κ) (N κ) (width κ) adversary word
  have hred : IsPPT encBits red := isPPT_reduceSearchToDecisionWord hn hm hq hN hwidth hadversary
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hred
  refine ⟨B, hB, fun noise ε hconc κ hNκ hlt => ?_⟩
  have hsucc : (Game.succProbability (searchGame (n κ)
      (searchSamples (n κ) (q κ) (N κ) (m κ)) (q κ) (noise κ) (red κ)) : ℝ) ≤ ε κ B := by
    exact_mod_cast hconc κ B red (hw κ)
  simpa only [realEnsemble, uniformEnsemble] using
    advantage_le_sqrt_log_of_search_succ_le (n := n κ) (m := m κ) (q := q κ)
      (noise := noise κ) κ adversary (N κ) (width κ) hNκ hsucc hlt

/-- Amplified finite-control threshold bound: under `N κ = searchAmpTrials (n κ) (q κ) κ (C κ)`
and `width κ = searchAmpWidth (n κ) (m κ) (q κ) κ (N κ)` for unary polynomial-time `(n, m, q, C)`,
any uniform strict-PPT distinguisher `adversary` admits a single existentially extracted
polynomially bounded `ControlProfile` `B` such that for any `noise` and any concrete
`WithinPrimeSearchControl` bound `ε`, `ε κ B < 43 / 80` implies distinguishing advantage strictly
below `(C κ)⁻¹` whenever `0 < C κ`. -/
theorem exists_controlProfile_advantage_lt_inv_of_succWithin {n m q C : ℕ → ℕ}
    [∀ κ, Fact (Nat.Prime (q κ))]
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hC : ComputableInPolyTime C encUnary encUnary)
    {adversary : Distinguisher} (hadversary : IsPPT encBool adversary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (noise : (κ : ℕ) → PMF (ZMod (q κ))) {ε : ℕ → ControlProfile → ℝ≥0},
        Game.SuccWithin
          (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
            searchGame (n κ)
              (searchSamples (n κ) (q κ) (searchAmpTrials (n κ) (q κ) κ (C κ)) (m κ))
              (q κ) (noise κ) (A κ))
          WithinPrimeSearchControl ε →
        ∀ κ : ℕ, 0 < C κ → (ε κ B : ℝ) < 43 / 80 →
          (Game.advantage
            (distinguishingGame (realEnsemble n m q noise κ) (adversary κ))
            (distinguishingGame (uniformEnsemble n m q κ) (adversary κ)) : ℝ) <
            (C κ : ℝ)⁻¹ := by
  let N (κ : ℕ) : ℕ := searchAmpTrials (n κ) (q κ) κ (C κ)
  let width (κ : ℕ) : ℕ := searchAmpWidth (n κ) (m κ) (q κ) κ (N κ)
  have hN : ComputableInPolyTime N encUnary encUnary :=
    computableInPolyTime_searchAmpTrials hn hq (by fun_prop) hC
  let red : ℕ → List Bool → ProbComp (List Bool) := fun κ word =>
    reduceSearchToDecisionWord κ (n κ) (m κ) (q κ) (N κ) (width κ) adversary word
  have hred : IsPPT encBits red := isPPT_reduceSearchToDecisionWord hn hm hq hN
    (computableInPolyTime_searchAmpWidth hn hm hq (by fun_prop) hN) hadversary
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn hred
  refine ⟨B, hB, fun noise ε hconc κ hCκ hlt => ?_⟩
  by_contra! hge
  have hge' : (C κ : ℝ)⁻¹ ≤ (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => n κ) (fun _ => m κ) (fun _ => q κ)
        (fun _ => noise κ) 0) (adversary κ))
      (distinguishingGame (uniformEnsemble (fun _ => n κ) (fun _ => m κ) (fun _ => q κ) 0)
        (adversary κ)) : ℝ) := by
    simpa only [realEnsemble, uniformEnsemble] using hge
  have h43 := fortyThreeEightieths_le_searchGame_reduceSearchToDecisionWord
    (noise κ) adversary hCκ hge'
  have hsucc : (Game.succProbability (searchGame (n κ)
      (searchSamples (n κ) (q κ) (N κ) (m κ)) (q κ) (noise κ) (red κ)) : ℝ) ≤ ε κ B := by
    exact_mod_cast hconc κ B red (hw κ)
  change (43 / 80 : ℝ) ≤ Game.succProbability (searchGame (n κ)
    (searchSamples (n κ) (q κ) (N κ) (m κ)) (q κ) (noise κ) (red κ)) at h43
  linarith

/-- Recover asymptotic `PrimeDecisionLWE n m q noise` directly from finite-control
`WithinPrimeSearchControl` concrete bounds across all unary polynomial-time sample schedules `M`
(an unregistered average-case step after `[Regev2009]` Lemma 4.2, #4088, #5285). -/
theorem primeDecisionLWE_of_primeSearchLWE_controlWithin (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hsearch : ∀ M : ℕ → ℕ, ComputableInPolyTime M encUnary encUnary →
      ∃ ε : ℕ → ControlProfile → ℝ≥0,
        Game.SuccWithin
          (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
            searchGame (n κ) (M κ) (q κ) (noise κ) (A κ))
          WithinPrimeSearchControl ε ∧
        ∀ B : ControlProfile, PolynomiallyBounded B.profile → Negligible fun κ => ε κ B) :
    PrimeDecisionLWE n m q noise :=
  primeDecisionLWE_of_primeSearchLWE n m q noise hn hm hq fun M hM =>
    let ⟨_, hconc, hneg⟩ := hsearch M hM
    primeSearchLWE_of_controlWithin n M q noise hconc hneg

/-! ### Zero-sample separation and blind zero-secret sharpness -/

/-- With `m κ = 0` samples, every `0 × (n κ + 1)` matrix is unique, so `realEnsemble` equals
`uniformEnsemble` for every dimension schedule `n`, prime modulus `q`, and noise law `noise`. -/
theorem realEnsemble_m_zero_eq_uniformEnsemble (n q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) (κ : ℕ) :
    realEnsemble n (fun _ => 0) q noise κ = uniformEnsemble n (fun _ => 0) q κ := by
  let M₀ : Matrix (Fin 0) (Fin (n κ + 1)) (ZMod (q κ)) := fun i => i.elim0
  have hpure (D : PMF (Matrix (Fin 0) (Fin (n κ + 1)) (ZMod (q κ)))) :
      D.map (encMatrix 0 (n κ + 1) (q κ)) = PMF.pure (encMatrix 0 (n κ + 1) (q κ) M₀) :=
    PMF.bind_eq_pure_of_forall_mem_support fun M _ =>
      congrArg PMF.pure (congrArg _ (Matrix.ext fun i => i.elim0))
  exact (hpure _).trans (hpure _).symm

/-- At `m = 0`, `PrimeDecisionLWE n (fun _ => 0) q noise` holds unconditionally (even for zero
noise), since zero samples carry zero information. -/
theorem primeDecisionLWE_m_zero (n q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ))) :
    PrimeDecisionLWE n (fun _ => 0) q noise := by
  refine indistinguishable_of_controlWithin (ε := fun _ _ => 0) ?_ fun _ _ => negligible_zero
  intro κ _ D _
  simp only [realEnsemble_m_zero_eq_uniformEnsemble, Game.advantage_self, le_refl]

/-- Unconditional information-theoretic search ceiling at `m = 0`: every solver `solver` (even
computationally unbounded) has `searchGame n 0 q noise solver` success probability at most
`((q : ℝ≥0) ^ n)⁻¹`. -/
theorem succProbability_searchGame_m_zero_le (n q : ℕ) [Fact (Nat.Prime q)]
    (noise : PMF (ZMod q)) (solver : List Bool → ProbComp (List Bool)) :
    Game.succProbability (searchGame n 0 q noise solver) ≤ ((q : ℝ≥0) ^ n)⁻¹ := by
  classical
  let M₀ : Matrix (Fin 0) (Fin (n + 1)) (ZMod q) := fun i => i.elim0
  let word₀ : List Bool := encMatrix 0 (n + 1) q M₀
  have hgame : searchGame n 0 q noise solver =
      (ProbComp.eval (solver word₀)).bind fun guess =>
        (PMF.uniformOfFintype (Fin n → ZMod q)).bind fun s =>
          PMF.pure (decide (guess = encZModVec n q s)) := by
    simp only [searchGame, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    have hconst (A : Matrix (Fin 0) (Fin n) (ZMod q)) (s : Fin n → ZMod q)
        (e : Fin 0 → ZMod q) : encMatrix 0 (n + 1) q (publicMatrix A s e) = word₀ :=
      congrArg (encMatrix 0 (n + 1) q) (Matrix.ext fun i => i.elim0)
    simp_rw [hconst, PMF.bind_const]
    exact PMF.bind_comm _ _ _
  have hqn_ne : (q : ℝ≥0) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Nat.Prime.ne_zero Fact.out))
  refine (ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq (ENNReal.toNNReal_coe _)
  rw [hgame, PMF.bind_apply, ENNReal.coe_inv hqn_ne]
  refine (tsum_le_tsum fun guess => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  have hsub : {s : Fin n → ZMod q | decide (guess = encZModVec n q s) = true}.Subsingleton :=
    fun _ hs₁ _ hs₂ =>
      (encZModVec n q).injective ((decide_eq_true_eq.mp hs₁).symm.trans (decide_eq_true_eq.mp hs₂))
  simpa only [Fintype.card_fun, Fintype.card_fin, ZMod.card, Nat.cast_pow, ENNReal.coe_pow,
    ENNReal.coe_natCast] using PMF.uniformOfFintype_bind_pure_apply_true_le hsub

/-- Uniform constant zero-secret search solver outputting `encList encIntBin (replicate (n κ) 0)`
(equal to `encZModVec (n κ) (q κ) 0` for every modulus `q κ`). -/
@[expose] def primeZeroSecretSolver (n : ℕ → ℕ) : ℕ → List Bool → ProbComp (List Bool) :=
  fun κ _ => pure (encList encIntBin (List.replicate (n κ) (0 : ℤ)))

private theorem encList_replicate_zero_eq_encZModVec (n q : ℕ) :
    encList encIntBin (List.replicate n (0 : ℤ)) = encZModVec n q 0 := by
  dsimp only [encZModVec, Function.Embedding.coeFn_mk]
  rw [encList_eq_encList_bits_map encIntBin, encList_eq_encList_bits_map (encZMod q)]
  refine congrArg (encList encBits) ?_
  change List.map (⇑encIntBin) (List.replicate n (0 : ℤ)) =
    List.map (⇑(encZMod q)) (List.ofFn fun _ : Fin n => (0 : ZMod q))
  rw [List.ofFn_const, List.map_replicate, List.map_replicate]
  simp [encZMod]

/-- `primeZeroSecretSolver n` is uniform strict PPT (`IsPPT encBits`) whenever `n` is computable
in unary polynomial time. -/
theorem isPPT_primeZeroSecretSolver {n : ℕ → ℕ} (hn : ComputableInPolyTime n encUnary encUnary) :
    IsPPT encBits (primeZeroSecretSolver n) :=
  ((hn.comp (ComputableInPolyTime.fst encUnary encBits)).replicate
    (ComputableInPolyTime.const (0 : ℤ))).encoding_comp.isPPTOn

/-- Exact search success probability `((q κ : ℝ≥0) ^ (n κ))⁻¹` for `primeZeroSecretSolver n`,
holding across every sample schedule `m`, prime modulus `q`, and noise distribution `noise`
(tight with `succProbability_searchGame_m_zero_le` at `m = 0`). -/
theorem succProbability_searchGame_primeZeroSecretSolver (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ))) (κ : ℕ) :
    Game.succProbability
      (searchGame (n κ) (m κ) (q κ) (noise κ) (primeZeroSecretSolver n κ)) =
      ((q κ : ℝ≥0) ^ (n κ))⁻¹ := by
  classical
  have hcard : Fintype.card (Fin (n κ) → ZMod (q κ)) = q κ ^ n κ := by simp [ZMod.card]
  have hqn_ne : (q κ : ℝ≥0) ^ n κ ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Nat.Prime.ne_zero (Fact.out : Nat.Prime (q κ))))
  have hgame : searchGame (n κ) (m κ) (q κ) (noise κ) (primeZeroSecretSolver n κ) true =
      ((((q κ : ℝ≥0) ^ (n κ))⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    simp only [searchGame, primeZeroSecretSolver, ProbComp.eval_pure, PMF.monad_bind_eq_bind,
      PMF.monad_pure_eq_pure, PMF.bind_const, PMF.pure_bind]
    simp_rw [encList_replicate_zero_eq_encZModVec (n κ) (q κ),
      (encZModVec (n κ) (q κ)).injective.eq_iff]
    rw [PMF.uniformOfFintype_bind_decide_eq_apply_true, hcard, ENNReal.coe_inv hqn_ne]
    push_cast
    rfl
  change (searchGame (n κ) (m κ) (q κ) (noise κ) (primeZeroSecretSolver n κ) true).toNNReal = _
  rw [hgame, ENNReal.toNNReal_coe]

/-- Finite-control `SuccWithin` sharpness floor: for every unary polynomial-time dimension `n`,
there exists a polynomially bounded `ControlProfile` `B` refuting every concrete search bound
strictly below `((q κ : ℝ≥0) ^ (n κ))⁻¹` regardless of sample count `m` or `noise`. -/
theorem exists_controlProfile_not_primeSearchLWE_succWithin {n : ℕ → ℕ}
    (hn : ComputableInPolyTime n encUnary encUnary) :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ (m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))] (noise : (κ : ℕ) → PMF (ZMod (q κ)))
        {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ), ε κ B < ((q κ : ℝ≥0) ^ (n κ))⁻¹ →
        ¬ Game.SuccWithin
          (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
            searchGame (n κ) (m κ) (q κ) (noise κ) (A κ))
          WithinPrimeSearchControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn (isPPT_primeZeroSecretSolver hn)
  refine ⟨B, hB, fun m q _ noise ε κ hlt => ?_⟩
  refine Game.SuccWithin.not_of_lt κ B (primeZeroSecretSolver n) (hw κ) ?_
  rwa [succProbability_searchGame_primeZeroSecretSolver]

/-- Asymptotic `PrimeSearchLWE n m q noise` fails whenever `n` is computable in unary polynomial
time and `((q κ : ℝ≥0) ^ (n κ))⁻¹` is not negligible (in particular at `n = 0` or small
constant `(n, q)` for every `m` and `noise`). -/
theorem not_primeSearchLWE_of_nonnegl_inv_pow (n m q : ℕ → ℕ) [∀ κ, Fact (Nat.Prime (q κ))]
    (noise : (κ : ℕ) → PMF (ZMod (q κ)))
    (hn : ComputableInPolyTime n encUnary encUnary)
    (hnonnegl : ¬ Negligible fun κ => ((q κ : ℝ≥0) ^ (n κ))⁻¹) :
    ¬ PrimeSearchLWE n m q noise := by
  intro hsearch
  have hneg := hsearch (primeZeroSecretSolver n) (isPPT_primeZeroSecretSolver hn)
  have heq : (fun κ => Game.succProbability (searchGame (n κ) (m κ) (q κ) (noise κ)
      (primeZeroSecretSolver n κ))) = fun κ => ((q κ : ℝ≥0) ^ (n κ))⁻¹ :=
    funext (succProbability_searchGame_primeZeroSecretSolver n m q noise)
  rw [heq] at hneg
  exact hnonnegl hneg

/-! ### Noiseless (`PMF.pure 0`) decision and amplified-search refutations -/

open Classical in
/-- Information-theoretic (`noncomputable`, no `IsPPT` certificate) noiseless-LWE range
distinguisher deciding whether `word` is an encoded matrix `[A * s | A]` modulo prime `q κ`. -/
@[expose] noncomputable def primeZeroNoiseRangeDist (n m q : ℕ → ℕ) : Distinguisher :=
  fun κ word => pure (decide (∃ s : Fin (n κ) → ZMod (q κ),
    ∃ A : Matrix (Fin (m κ)) (Fin (n κ)) (ZMod (q κ)),
      word = encMatrix (m κ) (n κ + 1) (q κ) (publicMatrix A s 0)))

/-- Parameterized noiseless-LWE advantage lower bound `(1 : ℝ≥0) - q ^ n / q ^ m` for
information-theoretic `primeZeroNoiseRangeDist` over prime moduli (non-trivial whenever
`n κ < m κ`; saturating to `0` when `m κ ≤ n κ`). -/
theorem one_sub_le_advantage_primeZeroNoiseRangeDist (n m q : ℕ → ℕ)
    [∀ κ, Fact (Nat.Prime (q κ))] (κ : ℕ) :
    (1 : ℝ≥0) - (q κ : ℝ≥0) ^ (n κ) / (q κ : ℝ≥0) ^ (m κ) ≤
      Game.advantage
        (distinguishingGame (realEnsemble n m q (fun _ => PMF.pure 0) κ)
          (primeZeroNoiseRangeDist n m q κ))
        (distinguishingGame (uniformEnsemble n m q κ)
          (primeZeroNoiseRangeDist n m q κ)) := by
  classical
  have hreal : Game.succProbability
      (distinguishingGame (realEnsemble n m q (fun _ => PMF.pure 0) κ)
        (primeZeroNoiseRangeDist n m q κ)) = 1 := by
    have hpi : PMF.pi (fun _ : Fin (m κ) => PMF.pure (0 : ZMod (q κ))) = PMF.pure 0 :=
      PMF.pi_pure 0
    rw [show distinguishingGame (realEnsemble n m q (fun _ => PMF.pure 0) κ)
        (primeZeroNoiseRangeDist n m q κ) = PMF.pure true from by
      simp only [distinguishingGame_eq_bind, realEnsemble, publicMatrixLaw, hpi,
        PMF.monad_bind_eq_bind, PMF.bind_map, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def, primeZeroNoiseRangeDist, ProbComp.eval_pure]
      exact PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
        PMF.bind_eq_pure_of_forall_mem_support fun A _ =>
          congrArg PMF.pure (by
            simp only [decide_eq_true_eq]
            exact ⟨s, A, rfl⟩)]
    simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  have hqm_ne : (q κ : ℝ≥0) ^ m κ ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (Nat.Prime.ne_zero (Fact.out : Nat.Prime (q κ))))
  refine Game.tsub_le_advantage_of_le hreal.ge
    ((ENNReal.toNNReal_mono ENNReal.coe_ne_top ?_).trans_eq (ENNReal.toNNReal_coe _))
  rw [distinguishingGame_eq_bind, uniformEnsemble, PMF.monad_bind_eq_bind, PMF.bind_map,
    ← uniform_bind_publicMatrix (0 : Fin (n κ) → ZMod (q κ))]
  simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def]
  rw [PMF.bind_apply, ENNReal.coe_div hqm_ne]
  refine (tsum_le_tsum fun A => mul_le_mul_of_nonneg_left ?_ zero_le).trans_eq
    (by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul])
  let S := Finset.univ.image fun s : Fin (n κ) → ZMod (q κ) => A *ᵥ s
  have hiff (b : Fin (m κ) → ZMod (q κ)) :
      (∃ s : Fin (n κ) → ZMod (q κ), ∃ A', publicMatrix A 0 b = publicMatrix A' s 0) ↔ b ∈ S := by
    simp only [S, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨s, A', hM⟩ => ⟨s, funext fun i => ?_⟩, fun ⟨s, hs⟩ =>
      ⟨s, A, funext fun i => funext fun j =>
        Fin.cases (by simp [publicMatrix, hs]) (fun _ => by simp [publicMatrix]) j⟩⟩
    have hA : A = A' := Matrix.ext fun r c => by
      simpa [publicMatrix] using congrFun (congrFun hM r) c.succ
    subst hA
    simpa [publicMatrix] using (congrFun (congrFun hM i) 0).symm
  simp only [primeZeroNoiseRangeDist, ProbComp.eval_pure,
    (encMatrix (m κ) (n κ + 1) (q κ)).injective.eq_iff, hiff]
  rw [PMF.bind_pure_decide_apply_true, PMF.toOuterMeasure_uniformOfFintype, Fintype.card_fun,
    Fintype.card_fin, ZMod.card,
    show Finset.univ.filter (· ∈ {b : Fin (m κ) → ZMod (q κ) | b ∈ S}) = S from by ext; simp,
    ← div_eq_mul_inv]
  push_cast
  exact ENNReal.div_le_div_right
    (by exact_mod_cast Finset.card_image_le.trans (by simp [ZMod.card])) _

/-- Computable uniform strict-PPT noiseless-LWE distinguisher for `(n, m, q) = (1, 2, 2)`,
testing whether the decoded `2 × 2` matrix `[b₀, a₀; b₁, a₁]` over `ZMod 2` lies in `{A * s}`. -/
@[expose] def primeZeroNoiseFixedDist : Distinguisher := fun _ word =>
  let rows := decodeZModRows 2 word
  let b0 := (rows.getD 0 []).getD 0 1
  let a0 := (rows.getD 0 []).getD 1 1
  let b1 := (rows.getD 1 []).getD 0 1
  let a1 := (rows.getD 1 []).getD 1 1
  pure ((b0 == 0 && b1 == 0) || (b0 == a0 && b1 == a1))

/-- `primeZeroNoiseFixedDist` is uniform strict PPT (`IsPPT encBool`). -/
theorem isPPT_primeZeroNoiseFixedDist : IsPPT encBool primeZeroNoiseFixedDist := by
  open ComputableInPolyTime in
  have hrows : ComputableInPolyTime (fun x : ℕ × List Bool => decodeZModRows 2 x.2)
      (encProd encUnary encBits) (encList (encList encNat)) :=
    computableInPolyTime_decodeZModRows (const 2) (snd encUnary encBits)
  have hr0 := listGetDWithInput hrows (const 0) []
  have hr1 := listGetDWithInput hrows (const 1) []
  have hb0 := listGetDWithInput hr0 (const 0) 1
  have ha0 := listGetDWithInput hr0 (const 1) 1
  have hb1 := listGetDWithInput hr1 (const 0) 1
  have ha1 := listGetDWithInput hr1 (const 1) 1
  exact (bool_or.comp ((bool_and.comp ((beq hb0 (const 0)).prod (beq hb1 (const 0)))).prod
    (bool_and.comp ((beq hb0 ha0).prod (beq hb1 ha1))))).isPPTOn

private theorem primeZeroNoiseFixedDist_encMatrix (κ : ℕ)
    (M : Matrix (Fin 2) (Fin 2) (ZMod 2)) :
    primeZeroNoiseFixedDist κ (encMatrix 2 2 2 M) =
      pure (decide (∃ s : ZMod 2, M 0 0 = M 0 1 * s ∧ M 1 0 = M 1 1 * s)) := by
  simp only [primeZeroNoiseFixedDist, decodeZModRows_encMatrix, List.ofFn_succ, List.ofFn_zero,
    Fin.isValue, Fin.succ_zero_eq_one, List.getD_eq_getElem?_getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  refine congrArg pure (Bool.eq_iff_iff.mpr ?_)
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, ZMod.val_eq_zero,
    (ZMod.val_injective 2).eq_iff]
  constructor
  · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
    · exact ⟨0, by rw [mul_zero, h0], by rw [mul_zero, h1]⟩
    · exact ⟨1, by rw [mul_one, h0], by rw [mul_one, h1]⟩
  · rintro ⟨s, h0, h1⟩
    have hs : s = 0 ∨ s = 1 := by
      have hlt := ZMod.val_lt s
      rcases Nat.eq_zero_or_pos s.val with hz | hpos
      · exact Or.inl ((ZMod.val_eq_zero s).mp hz)
      · exact Or.inr (ZMod.val_injective 2 ((by omega : s.val = 1).trans (ZMod.val_one 2).symm))
    rcases hs with rfl | rfl
    · exact Or.inl ⟨by simpa only [mul_zero] using h0, by simpa only [mul_zero] using h1⟩
    · exact Or.inr ⟨by simpa only [mul_one] using h0, by simpa only [mul_one] using h1⟩

/-- Exact `9 / 16` distinguishing advantage of `primeZeroNoiseFixedDist` at `(1, 2, 2)` under
noiseless `PMF.pure 0`. -/
theorem advantage_primeZeroNoiseFixedDist_eq (κ : ℕ) :
    Game.advantage
        (distinguishingGame
          (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0) κ)
          (primeZeroNoiseFixedDist κ))
        (distinguishingGame
          (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) κ)
          (primeZeroNoiseFixedDist κ)) =
      (9 / 16 : ℝ≥0) := by
  have hreal : Game.succProbability (distinguishingGame
      (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0) κ)
      (primeZeroNoiseFixedDist κ)) = 1 := by
    have hpi : PMF.pi (fun _ : Fin 2 => PMF.pure (0 : ZMod 2)) = PMF.pure 0 := PMF.pi_pure 0
    rw [show distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0) κ)
        (primeZeroNoiseFixedDist κ) = PMF.pure true from by
      simp only [distinguishingGame_eq_bind, realEnsemble, publicMatrixLaw, hpi,
        PMF.monad_bind_eq_bind, PMF.bind_map, PMF.monad_pure_eq_pure, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def]
      exact PMF.bind_eq_pure_of_forall_mem_support fun s _ =>
        PMF.bind_eq_pure_of_forall_mem_support fun A _ => by
          rw [primeZeroNoiseFixedDist_encMatrix κ (publicMatrix A s 0), ProbComp.eval_pure]
          exact congrArg PMF.pure (decide_eq_true ⟨s 0, by simp [publicMatrix, Matrix.mulVec,
            dotProduct], by simp [publicMatrix, Matrix.mulVec, dotProduct]⟩)]
    simp only [Game.succProbability, PMF.pure_apply_self, ENNReal.toNNReal_one]
  have hunif_enn : distinguishingGame
      (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) κ)
      (primeZeroNoiseFixedDist κ) true = (7 / 16 : ℝ≥0∞) := by
    let e : (ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) ≃ Matrix (Fin 2) (Fin 2) (ZMod 2) :=
      { toFun := fun t i j => match i, j with
          | ⟨0, _⟩, ⟨0, _⟩ => t.1 | ⟨0, _⟩, ⟨1, _⟩ => t.2.1
          | ⟨1, _⟩, ⟨0, _⟩ => t.2.2.1 | ⟨1, _⟩, ⟨1, _⟩ => t.2.2.2
        invFun := fun M => (M 0 0, M 0 1, M 1 0, M 1 1)
        left_inv := fun _ => rfl
        right_inv := fun M => Matrix.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl }
    rw [show distinguishingGame (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) κ)
          (primeZeroNoiseFixedDist κ) =
        (PMF.uniformOfFintype _).bind fun t =>
          ProbComp.eval (primeZeroNoiseFixedDist κ (encMatrix 2 2 2 (e t))) from by
      rw [distinguishingGame_eq_bind, uniformEnsemble, PMF.monad_bind_eq_bind, PMF.bind_map]
      exact (PMF.uniformOfFintype_bind_bijective e.bijective fun _ => rfl).symm]
    simp only [primeZeroNoiseFixedDist_encMatrix, ProbComp.eval_pure, PMF.bind_apply,
      PMF.uniformOfFintype_apply, PMF.pure_apply, Fintype.card_prod, ZMod.card, tsum_fintype,
      ← Finset.mul_sum]
    have hsum_nat : (∑ t : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2,
        if true = decide (∃ s : ZMod 2, t.1 = t.2.1 * s ∧ t.2.2.1 = t.2.2.2 * s)
        then (1 : ℕ) else 0) = 7 := by decide
    refine (congrArg (((2 * (2 * (2 * 2)) : ℕ) : ℝ≥0∞)⁻¹ * ·) (show _ = ((7 : ℕ) : ℝ≥0∞) from by
      rw [← hsum_nat, Nat.cast_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact ite_congr rfl (fun _ => rfl) (fun _ => rfl))).trans ?_
    rw [div_eq_mul_inv, mul_comm]
    norm_num
  apply NNReal.coe_injective
  rw [Game.coe_advantage, hreal, Game.coe_succProbability, hunif_enn]
  norm_num

/-- Finite-control noiseless `PrimeDecisionLWE` refutation at `(1, 2, 2)`: there exists a single
polynomially bounded `ControlProfile` `B` refuting every `WithinDistinguisherControl` concrete
advantage bound strictly below `9 / 16` at every `κ`. -/
theorem exists_controlProfile_not_primeDecisionLWE_indistinguishableWithin_fixedZeroNoise :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ), ε κ B < 9 / 16 →
        ¬ Game.IndistinguishableWithin
          (fun (D : Distinguisher) κ =>
            distinguishingGame
              (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0) κ)
              (D κ))
          (fun (D : Distinguisher) κ =>
            distinguishingGame
              (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) κ)
              (D κ))
          WithinDistinguisherControl ε := by
  obtain ⟨B, hB, hw⟩ := exists_withinControlProfile_of_isPPTOn isPPT_primeZeroNoiseFixedDist
  refine ⟨B, hB, fun κ hlt => Game.IndistinguishableWithin.not_of_lt κ B _ (hw κ) ?_⟩
  rw [advantage_primeZeroNoiseFixedDist_eq]
  exact hlt

/-- Unconditional asymptotic refutation of `PrimeDecisionLWE` at `(1, 2, 2)` under noiseless
`PMF.pure 0`. -/
theorem not_primeDecisionLWE_fixedZeroNoise :
    ¬ PrimeDecisionLWE (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0) := by
  intro hdec
  have hneg := hdec primeZeroNoiseFixedDist isPPT_primeZeroNoiseFixedDist
  have heq : (fun κ => Game.advantage
      (distinguishingGame
        (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) (fun _ => PMF.pure 0) κ)
        (primeZeroNoiseFixedDist κ))
      (distinguishingGame
        (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) κ)
        (primeZeroNoiseFixedDist κ))) = fun _ => (9 / 16 : ℝ≥0) :=
    funext advantage_primeZeroNoiseFixedDist_eq
  rw [heq] at hneg
  exact not_negligible_const (by norm_num) hneg

/-- Amplified noiseless search break: feeding `primeZeroNoiseFixedDist` into
`reduceSearchToDecisionWord` at `C = 2` (`searchAmpTrials 1 2 κ 2` trials) yields search success
at least `43 / 80` (strictly exceeding the `1 / 2` blind-guess floor of `primeZeroSecretSolver`)
under noiseless `PMF.pure 0` at every `κ`. -/
theorem fortyThreeEightieths_le_searchGame_fixedZeroNoise (κ : ℕ) :
    (43 / 80 : ℝ) ≤ Game.succProbability (searchGame 1
      (searchSamples 1 2 (searchAmpTrials 1 2 κ 2) 2) 2 (PMF.pure 0)
      (reduceSearchToDecisionWord κ 1 2 2 (searchAmpTrials 1 2 κ 2)
        (searchAmpWidth 1 2 2 κ (searchAmpTrials 1 2 κ 2)) primeZeroNoiseFixedDist)) := by
  refine fortyThreeEightieths_le_searchGame_reduceSearchToDecisionWord (PMF.pure 0)
    primeZeroNoiseFixedDist (by omega) ?_
  have h9 : (Game.advantage
      (distinguishingGame (realEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2)
        (fun _ => PMF.pure 0) 0) (primeZeroNoiseFixedDist 0))
      (distinguishingGame (uniformEnsemble (fun _ => 1) (fun _ => 2) (fun _ => 2) 0)
        (primeZeroNoiseFixedDist 0)) : ℝ) = ((9 / 16 : ℝ≥0) : ℝ) :=
    congrArg ((↑) : ℝ≥0 → ℝ) (advantage_primeZeroNoiseFixedDist_eq 0)
  change (2 : ℝ)⁻¹ ≤ _
  rw [show primeZeroNoiseFixedDist κ = primeZeroNoiseFixedDist 0 from rfl, h9]
  norm_num

/-- Finite-control noiseless search refutation strictly sharper than the `1 / 2` blind-guess floor:
there exists a polynomially bounded `ControlProfile` `B` refuting every
`WithinPrimeSearchControl` bound strictly below `43 / 80` on
`searchSamples 1 2 (searchAmpTrials 1 2 κ 2) 2` under `PMF.pure 0` at every `κ`. -/
theorem exists_controlProfile_not_primeSearchLWE_fixedZeroNoise :
    ∃ B : ControlProfile, PolynomiallyBounded B.profile ∧
      ∀ {ε : ℕ → ControlProfile → ℝ≥0} (κ : ℕ), ε κ B < 43 / 80 →
        ¬ Game.SuccWithin
          (fun (A : ℕ → List Bool → ProbComp (List Bool)) κ =>
            searchGame 1 (searchSamples 1 2 (searchAmpTrials 1 2 κ 2) 2) 2 (PMF.pure 0) (A κ))
          WithinPrimeSearchControl ε := by
  obtain ⟨B, hB, hbound⟩ := exists_controlProfile_advantage_lt_inv_of_succWithin
    (ComputableInPolyTime.const 1) (ComputableInPolyTime.const 2)
    (ComputableInPolyTime.const 2) (ComputableInPolyTime.const 2) isPPT_primeZeroNoiseFixedDist
  refine ⟨B, hB, fun {ε} κ hlt hconc => ?_⟩
  have hadv_lt := hbound (fun _ => PMF.pure 0) hconc κ (by decide) (by exact_mod_cast hlt)
  rw [advantage_primeZeroNoiseFixedDist_eq] at hadv_lt
  norm_num at hadv_lt

end Cslib.Crypto.PrimeLWE
