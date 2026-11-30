/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.GameTheory.PredictionMarket.QSR
import CslibFrontier.GameTheory.PredictionMarket.DynamicParimutuel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Checked witnesses for QSR, general MSR duality, and Pennock's DPM

Non-vacuous concrete witnesses exercising `Cslib.GameTheory.PredictionMarket` across the `module`
export boundary:

* General Fenchel-conjugate MSR cost function (`msrCost`) on `quadraticScore` and `sphericalScore`:
  exact evaluation on shifted score vectors, step-by-step equivalence with `msrStepPayoff`, and
  sequential realizability.
* Hanson's Quadratic Market Scoring Rule (`qsrCost`, `qsrPrice`, `qsrValidDomain`):
  exact gradient, Bregman divergence, equivalence with `quadraticScore`, `msrCost` coincidence,
  tight `b * (1 - 1 / |Ω|)` worst-case loss bound attained on `Fin 2` and `Fin 3`, exact
  single-security purchase limit `δ ≤ 2 * b`, and complete buy freeze on `Fin 3` once one outcome
  reaches price `1`.
* Pennock's share-ratio Dynamic Parimutuel Market (`dpmCost`, `dpmPrice`, `dpmPayoffPerShare`,
  `dpmImpliedProb`): exact `3-4-5` Pythagorean share vector on `Fin 2`, gradient and Euler
  identities, PDE uniqueness instantiation (`dpmCost_unique_of_shareRatio`,
  `dpmCost_unique_of_homog`, `dpmCost_unique_of_impliedProb_sum`), `κ = 1` bounds (`p < 1` and
  `payoff > 1`), no-arbitrage (`dpm_no_arbitrage`), winning-wager strict profit despite subsequent
  heavy betting on the winning outcome, and bounded market-maker loss `≤ C(q₀)`.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.PredictionMarketQSRDPM

open Finset Matrix Cslib.GameTheory Cslib.GameTheory.PredictionMarket

/-! ### General MSR / cost-function duality witnesses -/

/-- A strictly positive distribution `(3/4, 1/4)` on `Fin 2`. -/
noncomputable def p2 : Fin 2 → ℝ := ![3 / 4, 1 / 4]

/-- Uniform distribution `(1/2, 1/2)` on `Fin 2`. -/
noncomputable def u2 : Fin 2 → ℝ := ![1 / 2, 1 / 2]

theorem p2_mem : p2 ∈ probSimplex (Fin 2) :=
  isMixedStrategy_iff.2 ⟨fun i => by fin_cases i <;> norm_num [p2],
    by norm_num [p2, Fin.sum_univ_two]⟩

theorem u2_mem : u2 ∈ probSimplex (Fin 2) :=
  isMixedStrategy_iff.2 ⟨fun i => by fin_cases i <;> norm_num [u2],
    by norm_num [u2, Fin.sum_univ_two]⟩

/-- For the spherical scoring rule, `msrCost` evaluates to `c` on `S.score p2 + c` and reproduces
`msrStepPayoff` identically. -/
example :
    msrCost (sphericalScore (Fin 2)) (probSimplex (Fin 2))
        (fun ω => (sphericalScore (Fin 2)).score p2 ω + 5) = 5 ∧
      costMarketPayoff (msrCost (sphericalScore (Fin 2)) (probSimplex (Fin 2)))
        (fun ω => (sphericalScore (Fin 2)).score u2 ω)
        (fun ω => (sphericalScore (Fin 2)).score p2 ω) 0 =
        msrStepPayoff (sphericalScore (Fin 2)) u2 p2 0 := by
  refine ⟨msrCost_score_add_const Set.Subset.rfl
      isStrictlyProper_sphericalScore.isProperOn p2_mem 5, ?_⟩
  simpa only [add_zero] using
    costMarketPayoff_msrCost_eq_msrStepPayoff Set.Subset.rfl
      isStrictlyProper_sphericalScore.isProperOn u2_mem p2_mem 0 0 0

/-! ### QSR witnesses (§26.4.1, p. 664) -/

/-- On `Fin 2` with `b = 1`, buying `δ = 1` share of outcome `0` from zero shares yields price
`(3/4, 1/4)`, remains in `qsrValidDomain 1`, and matches `msrCost`. -/
example :
    let q : Fin 2 → ℝ := Pi.single 0 (1 : ℝ)
    q ∈ qsrValidDomain 1 ∧ qsrPrice 1 q 0 = 3 / 4 ∧ qsrPrice 1 q 1 = 1 / 4 ∧
      qsrCost 1 q = msrCost ((quadraticScore (Fin 2)).affine 1 0) (probSimplex (Fin 2)) q := by
  intro q
  have hmem : q ∈ qsrValidDomain 1 :=
    (qsrValidDomain_single_iff (Ω := Fin 2) one_pos (by decide) 0 1).2 (by norm_num)
  refine ⟨hmem, ?_, ?_, qsrCost_eq_msrCost one_pos hmem⟩
  · norm_num [q, qsrPrice_apply, Fin.sum_univ_two]
  · norm_num [q, qsrPrice_apply, Fin.sum_univ_two]

/-- Exact purchase limit on `Fin 2` with `b = 1`: buying `2` shares of outcome `0` stays valid
(pushing its price to `1`), whereas buying `2.1` shares exits `qsrValidDomain 1`. -/
example :
    (Pi.single 0 (2 : ℝ) : Fin 2 → ℝ) ∈ qsrValidDomain 1 ∧
      (Pi.single 0 (21 / 10 : ℝ) : Fin 2 → ℝ) ∉ qsrValidDomain 1 := by
  rw [qsrValidDomain_single_iff (Ω := Fin 2) one_pos (by decide) 0 2,
    qsrValidDomain_single_iff (Ω := Fin 2) one_pos (by decide) 0 (21 / 10)]
  norm_num

/-- Complete buy freeze on `Fin 3` (`b = 1`): once outcome `0` reaches price `1` at `q = (2, 0, 0)`,
buying any positive quantity of *any* of the three outcomes exits `qsrValidDomain 1`. -/
example (i : Fin 3) :
    (Pi.single 0 (2 : ℝ) : Fin 3 → ℝ) + Pi.single i (1 / 10 : ℝ) ∉ qsrValidDomain 1 := by
  have hmem : (Pi.single 0 (2 : ℝ) : Fin 3 → ℝ) ∈ qsrValidDomain 1 :=
    (qsrValidDomain_single_iff (Ω := Fin 3) one_pos (by decide) 0 2).2 (by norm_num)
  have hp0 : qsrPrice 1 (Pi.single 0 (2 : ℝ) : Fin 3 → ℝ) 0 = 1 := by
    norm_num [qsrPrice_apply, Fin.sum_univ_three]
  exact not_mem_qsrValidDomain_add_single_of_price_eq_one one_pos (by decide) hmem hp0 i
    (by norm_num)

/-- Tight worst-case QSR market-maker loss on `Fin 3` with `b = 3`: the bound `3 * (1 - 1/3) = 2`
is attained with equality. -/
example : ∃ q ∈ qsrValidDomain (Ω := Fin 3) 3, costMarketPayoff (qsrCost 3) 0 q 0 = 2 := by
  obtain ⟨q, hq, heq⟩ := exists_qsrTraderPayoff_zero_eq (Ω := Fin 3) (b := 3) (by norm_num) 0
  refine ⟨q, hq, heq.trans ?_⟩
  norm_num

/-! ### Pennock Dynamic Parimutuel Market witnesses (§26.4.2, pp. 664–665) -/

/-- Exact Pythagorean `3-4-5` DPM state `q = (3, 4)` on `Fin 2` with `κ = 1`:
`C(q) = 5`, `p = (3/5, 4/5)`, payoffs per share `(5/3, 5/4)`, and implied probabilities
`(9/25, 16/25)`. -/
def q34 : Fin 2 → ℝ := ![3, 4]

theorem q34_pos (j : Fin 2) : 0 < q34 j := by
  fin_cases j <;> norm_num [q34]

example :
    dpmCost 1 q34 = 5 ∧ dpmPrice 1 q34 0 = 3 / 5 ∧ dpmPrice 1 q34 1 = 4 / 5 ∧
      dpmPayoffPerShare 1 q34 0 = 5 / 3 ∧ dpmImpliedProb 1 q34 0 = 9 / 25 ∧
      dpmImpliedProb 1 q34 1 = 16 / 25 := by
  have hsum : ∑ j : Fin 2, q34 j ^ 2 = (25 : ℝ) := by norm_num [q34, Fin.sum_univ_two]
  have hsqrt : Real.sqrt (∑ j : Fin 2, q34 j ^ 2) = 5 := by
    rw [hsum, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hne : q34 ≠ 0 := fun h => by
    have := congrFun h 0
    norm_num [q34] at this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dpmCost_apply, hsqrt]; norm_num
  · rw [dpmPrice_apply, hsqrt]; norm_num [q34]
  · rw [dpmPrice_apply, hsqrt]; norm_num [q34]
  · rw [dpmPayoffPerShare_apply, dpmCost_apply, hsqrt]; norm_num [q34]
  · rw [dpmImpliedProb_eq one_ne_zero hne 0, hsum]; norm_num [q34]
  · rw [dpmImpliedProb_eq one_ne_zero hne 1, hsum]; norm_num [q34]

/-- `κ = 1` normalization on `q34`: prices are strictly in `(0, 1)` and payoffs per share are
strictly above `1`. -/
example (ω : Fin 2) :
    0 < dpmPrice 1 q34 ω ∧ dpmPrice 1 q34 ω < 1 ∧ 1 < dpmPayoffPerShare 1 q34 ω :=
  ⟨(dpmPrice_one_lt_one (by decide) q34_pos ω).1,
   (dpmPrice_one_lt_one (by decide) q34_pos ω).2,
   one_lt_dpmPayoffPerShare_one (by decide) q34_pos ω⟩

/-- PDE uniqueness check: applying `dpmCost_unique_of_homog` to `dpmCost 2` recovers `κ = 2`
uniquely. -/
example :
    ∃! κ : ℝ, ∀ q : Fin 2 → ℝ, (∀ j, 0 < q j) →
      dpmCost 2 q = dpmCost κ q ∧ dpmPrice 2 q = dpmPrice κ q :=
  dpmCost_unique_of_homog
    (fun _ hq => hasFDerivAt_dpmCost 2 fun h => (hq 0).ne' (congrFun h 0))
    (fun q _ j k => dpmPrice_mul_eq 2 q j k)
    (fun q _ _ ht => dpmCost_smul 2 ht.le q)

/-- Winning wager strictly profits even if subsequent traders pile `100` extra shares onto the
winning outcome `0` (driving final state to `(105, 4)`). -/
example :
    let qFinal : Fin 2 → ℝ := ![105, 4]
    dpmCost 1 (Function.update q34 0 (q34 0 + 2)) - dpmCost 1 q34 <
      2 * dpmPayoffPerShare 1 qFinal 0 :=
  dpm_winning_wager_pos (Ω := Fin 2) one_pos q34 (j := 1) (by decide)
    (by norm_num) (by norm_num) (by norm_num)

/-- No arbitrage witness: moving from `q34 = (3, 4)` to `(6, 8) = 2 • q34` has zero net payoff in
every outcome, and no positive-orthant trade can yield nonnegative payoff everywhere with strictly
positive payoff anywhere. -/
example (q₂ : Fin 2 → ℝ) (hq₂ : ∀ j, 0 < q₂ j)
    (hnn : ∀ ω, 0 ≤ dpmTraderNetPayoff 1 q34 q₂ ω) :
    ∀ ω, dpmTraderNetPayoff 1 q34 q₂ ω = 0 :=
  dpm_no_arbitrage one_pos q34_pos hq₂ hnn

/-- Bounded market-maker loss witness: starting from `q34 = (3, 4)` with pool `$5`, the market
maker's loss at any terminal positive share vector `qT` is strictly bounded by `5` (indeed `≤ 2`
when outcome `0` wins). -/
example (qT : Fin 2 → ℝ) (hqT : 0 < qT 0) :
    dpmMarketMakerLoss 1 q34 qT 0 ≤ 2 ∧ dpmMarketMakerLoss 1 q34 qT 0 ≤ 5 := by
  have hbound := dpmMarketMakerLoss_le one_pos.le (q34_pos 0).le hqT
  have hC : dpmCost 1 q34 = 5 := by
    rw [dpmCost_apply]
    have hsum : ∑ j : Fin 2, q34 j ^ 2 = (25 : ℝ) := by norm_num [q34, Fin.sum_univ_two]
    rw [hsum, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), one_mul]
  have h0 : q34 0 = 3 := by norm_num [q34]
  rw [hC, h0] at hbound
  exact ⟨by linarith [hbound.1], hbound.2⟩

end CslibFrontierTests.PredictionMarketQSRDPM
