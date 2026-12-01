/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.PredictionMarket.LMSR
import CslibFrontier.GameTheory.PredictionMarket.DynamicParimutuel
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Market Scoring Rule Duality and the Quadratic Market Scoring Rule (QSR)

This module formalizes two results from [PennockSami2007, §26.4.1, pp. 663–664] and [Hanson2003]:

1. **General equivalence between cost-function market makers and sequential shared proper scoring
   rules**: given any proper scoring rule `S` on a domain `P ⊆ probSimplex Ω`, its Fenchel-conjugate
   cost function `msrCost S P q = sSup { r ⬝ᵥ q - S.expectedScore r r | r ∈ P }` evaluates exactly
   to `c` on every share vector of the form `q ω = S.score p ω + c` (`p ∈ P`), satisfies
   `q ω - msrCost S P q = S.score p ω`, obeys the first-order subgradient (no-arbitrage) inequality,
   and yields pointwise and sequential trading payoffs identical to Hanson's sequential shared
   scoring rule `msrStepPayoff S` / `msrTotalPayoff S`.
2. **Hanson's Quadratic Market Scoring Rule (QSR)** [PennockSami2007, §26.4.1, p. 664]: the cost
   function

     `qsrCost b q = (∑ j, q j) / |Ω| + (∑ j, q j ^ 2) / (4 * b)
                    - (∑ j, q j) ^ 2 / (4 * b * |Ω|) - b / |Ω|`

   has gradient `qsrPrice b q ω = 1 / |Ω| + q ω / (2 * b) - (∑ j, q j) / (2 * b * |Ω|)`, global
   convexity (via an exact squared-Euclidean Bregman divergence identity), exact equivalence with
   the `b`-scaled quadratic market scoring rule `((quadraticScore Ω).affine b 0)` (coinciding on
   `qsrValidDomain b` with `msrCost`), and tight worst-case market-maker loss `b * (1 - 1 / |Ω|)`.
   Unlike LMSR, QSR enforces finite per-security buy limits: every valid share vector satisfies
   `q k - q j ≤ 2 * b`, from zero shares at most `2 * b` units of any single security can be bought,
   and once any outcome reaches price `0` (in particular, once any security hits its upper limit
   `qsrPrice b q k = 1` when `3 ≤ |Ω|`), no positive single-security purchase of another security
   remains in the valid simplex domain [PennockSami2007, §26.4.1, p. 664].

## Main definitions

* `Cslib.GameTheory.PredictionMarket.costMarketPayoff`: net trader payoff
  `(q₂ ω - q₁ ω) - (C q₂ - C q₁)` for an arbitrary cost-function market maker `C`.
* `Cslib.GameTheory.PredictionMarket.msrCost`: Fenchel-conjugate cost function associated with a
  scoring rule `S` on a domain `P ⊆ probSimplex Ω`.
* `Cslib.GameTheory.PredictionMarket.qsrCost`: quadratic market scoring rule cost function
  [PennockSami2007, §26.4.1, p. 664].
* `Cslib.GameTheory.PredictionMarket.qsrPrice`: instantaneous linear QSR price vector.
* `Cslib.GameTheory.PredictionMarket.qsrValidDomain`: share vectors `q` whose instantaneous QSR
  prices lie in `probSimplex Ω`.

## Main results

* `Cslib.GameTheory.PredictionMarket.msrCost_score_add_const`,
  `Cslib.GameTheory.PredictionMarket.costMarketPayoff_msrCost_eq_msrStepPayoff`,
  `Cslib.GameTheory.PredictionMarket.exists_shares_costMarketPayoff_msrCost_eq`,
  `Cslib.GameTheory.PredictionMarket.msrCost_subgradient_le`: general equivalence between
  cost-function trading and sequential shared proper scoring rules
  [PennockSami2007, §26.4.1, p. 664; Hanson2003].
* `Cslib.GameTheory.PredictionMarket.hasFDerivAt_qsrCost`,
  `Cslib.GameTheory.PredictionMarket.hasDerivAt_qsrCost_update`,
  `Cslib.GameTheory.PredictionMarket.qsrCost_bregmanDivergence_eq`,
  `Cslib.GameTheory.PredictionMarket.convexOn_qsrCost`: gradient, squared-Euclidean Bregman
  identity, and global convexity of `qsrCost b`.
* `Cslib.GameTheory.PredictionMarket.sub_qsrCost_eq_mul_quadraticScore`,
  `Cslib.GameTheory.PredictionMarket.qsrTraderPayoff_eq_msrStepPayoff`,
  `Cslib.GameTheory.PredictionMarket.exists_shares_qsrTraderPayoff_eq_msrStepPayoff`,
  `Cslib.GameTheory.PredictionMarket.qsrCost_eq_msrCost`: equivalence of QSR cost-function trading
  with the quadratic market scoring rule [PennockSami2007, §26.4.1, p. 664].
* `Cslib.GameTheory.PredictionMarket.qsrTraderPayoff_zero_le`,
  `Cslib.GameTheory.PredictionMarket.exists_qsrTraderPayoff_zero_eq`: tight worst-case QSR
  market-maker loss `b * (1 - 1 / |Ω|)` starting from zero shares.
* `Cslib.GameTheory.PredictionMarket.qsrValidDomain_sub_le`,
  `Cslib.GameTheory.PredictionMarket.qsrValidDomain_single_iff`,
  `Cslib.GameTheory.PredictionMarket.not_mem_qsrValidDomain_add_single_of_price_eq_zero`,
  `Cslib.GameTheory.PredictionMarket.not_mem_qsrValidDomain_add_single_of_price_eq_one`: finite
  purchase bounds and upper-limit buy-blocking for QSR [PennockSami2007, §26.4.1, p. 664].

## References

* [R. Hanson, *Combinatorial Information Market Design*][Hanson2003]
* [D. M. Pennock, R. Sami, *Computational Aspects of Prediction Markets*, Chapter 26 of
  *Algorithmic Game Theory*, §26.4.1, pp. 663–664][PennockSami2007]
-/

public section

open Finset Matrix Set

namespace Cslib.GameTheory.PredictionMarket

section GeneralMSRDuality

variable {Ω : Type*}

/-- Net payoff `(q₂ ω - q₁ ω) - (C q₂ - C q₁)` to a trader moving a cost-function market maker `C`
from share vector `q₁` to `q₂` when outcome `ω` realizes (equally the market maker's net loss on
that trade) [PennockSami2007, §26.4.1, p. 663]. -/
def costMarketPayoff (C : (Ω → ℝ) → ℝ) (q₁ q₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  (q₂ ω - q₁ ω) - (C q₂ - C q₁)

@[simp]
theorem costMarketPayoff_apply (C : (Ω → ℝ) → ℝ) (q₁ q₂ : Ω → ℝ) (ω : Ω) :
    costMarketPayoff C q₁ q₂ ω = (q₂ ω - q₁ ω) - (C q₂ - C q₁) := by
  rfl

/-- Path independence of any cost-function market maker: cumulative net payoff across any sequence
of share updates `qs 0, …, qs T` depends only on the endpoints `qs 0` and `qs T`. -/
theorem sum_costMarketPayoff_eq_endpoints (C : (Ω → ℝ) → ℝ) (qs : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    ∑ t ∈ range T, costMarketPayoff C (qs t) (qs (t + 1)) ω =
      costMarketPayoff C (qs 0) (qs T) ω := by
  have hterm (t : ℕ) : costMarketPayoff C (qs t) (qs (t + 1)) ω =
      (qs (t + 1) ω - C (qs (t + 1))) - (qs t ω - C (qs t)) := by
    simp only [costMarketPayoff_apply]; ring
  simp only [hterm, sum_range_sub (fun t => qs t ω - C (qs t)) T, costMarketPayoff_apply]
  ring

variable [Fintype Ω]

/-- The Fenchel-conjugate cost function associated with a scoring rule `S` on a domain
`P ⊆ probSimplex Ω`: `C(q) = sup_{r ∈ P} (r ⬝ᵥ q - S.expectedScore r r)`
[Hanson2003; PennockSami2007, §26.4.1, p. 664]. -/
noncomputable def msrCost (S : ScoringRule Ω) (P : Set (Ω → ℝ)) (q : Ω → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ r ∈ P, v = r ⬝ᵥ q - S.expectedScore r r}

private theorem isGreatest_msrCost_set {S : ScoringRule Ω} {P : Set (Ω → ℝ)}
    (hP : P ⊆ probSimplex Ω) (hS : S.IsProperOn P) {p : Ω → ℝ} (hp : p ∈ P) (c : ℝ) :
    IsGreatest {v : ℝ | ∃ r ∈ P, v = r ⬝ᵥ (fun ω => S.score p ω + c) - S.expectedScore r r} c := by
  refine ⟨⟨p, hp, ?_⟩, ?_⟩
  · simp only [dotProduct, mul_add, sum_add_distrib, ← sum_mul, (hP hp).sum_eq_one, one_mul,
      ScoringRule.expectedScore_apply]
    ring
  · rintro _ ⟨r, hr, rfl⟩
    have hdot : r ⬝ᵥ (fun ω => S.score p ω + c) = S.expectedScore r p + c := by
      simp only [dotProduct, mul_add, sum_add_distrib, ← sum_mul, (hP hr).sum_eq_one, one_mul,
        ScoringRule.expectedScore_apply]
    linarith [hS.expectedScore_le hr hp]

/-- For any proper scoring rule `S` on `P ⊆ probSimplex Ω`, the dual cost function evaluates
exactly to `c` on every shifted score vector `ω ↦ S.score p ω + c` (`p ∈ P`). -/
theorem msrCost_score_add_const {S : ScoringRule Ω} {P : Set (Ω → ℝ)}
    (hP : P ⊆ probSimplex Ω) (hS : S.IsProperOn P) {p : Ω → ℝ} (hp : p ∈ P) (c : ℝ) :
    msrCost S P (fun ω => S.score p ω + c) = c :=
  (isGreatest_msrCost_set hP hS hp c).csSup_eq

/-- Subgradient (no-arbitrage) inequality for `msrCost S P` at every realized share vector
`q₁ = S.score p₁ + c₁`. -/
theorem msrCost_subgradient_le {S : ScoringRule Ω} {P : Set (Ω → ℝ)}
    (hP : P ⊆ probSimplex Ω) (hS : S.IsProperOn P) {p₁ : Ω → ℝ} (hp₁ : p₁ ∈ P) (c₁ : ℝ)
    {q₂ : Ω → ℝ} (hbdd : BddAbove {v : ℝ | ∃ r ∈ P, v = r ⬝ᵥ q₂ - S.expectedScore r r}) :
    msrCost S P (fun ω => S.score p₁ ω + c₁) +
        (q₂ - fun ω => S.score p₁ ω + c₁) ⬝ᵥ p₁ ≤ msrCost S P q₂ := by
  rw [msrCost_score_add_const hP hS hp₁ c₁]
  have hmem : p₁ ⬝ᵥ q₂ - S.expectedScore p₁ p₁ ∈
      {v : ℝ | ∃ r ∈ P, v = r ⬝ᵥ q₂ - S.expectedScore r r} := ⟨p₁, hp₁, rfl⟩
  have hle : p₁ ⬝ᵥ q₂ - S.expectedScore p₁ p₁ ≤ msrCost S P q₂ := le_csSup hbdd hmem
  have hdot : (q₂ - fun ω => S.score p₁ ω + c₁) ⬝ᵥ p₁ =
      p₁ ⬝ᵥ q₂ - S.expectedScore p₁ p₁ - c₁ := by
    simp only [dotProduct, Pi.sub_apply, sub_mul, add_mul, sum_sub_distrib, sum_add_distrib,
      ← mul_sum, (hP hp₁).sum_eq_one, mul_one, ScoringRule.expectedScore_apply]
    have hcomm : ∑ ω, q₂ ω * p₁ ω = ∑ ω, p₁ ω * q₂ ω :=
      sum_congr rfl fun ω _ => mul_comm _ _
    have hcomm2 : ∑ ω, S.score p₁ ω * p₁ ω = ∑ ω, p₁ ω * S.score p₁ ω :=
      sum_congr rfl fun ω _ => mul_comm _ _
    linarith
  linarith

/-- **General single-step cost-function / MSR equivalence** [PennockSami2007, §26.4.1, p. 664;
Hanson2003]: for any proper scoring rule `S` on `P ⊆ probSimplex Ω`, moving `msrCost S P` between
share vectors `S.score p₁ + c₁` and `S.score p₂ + c₂` yields net payoff identically equal to
`msrStepPayoff S p₁ p₂ ω`. -/
theorem costMarketPayoff_msrCost_eq_msrStepPayoff {S : ScoringRule Ω} {P : Set (Ω → ℝ)}
    (hP : P ⊆ probSimplex Ω) (hS : S.IsProperOn P) {p₁ p₂ : Ω → ℝ} (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P)
    (c₁ c₂ : ℝ) (ω : Ω) :
    costMarketPayoff (msrCost S P) (fun i => S.score p₁ i + c₁) (fun i => S.score p₂ i + c₂) ω =
      msrStepPayoff S p₁ p₂ ω := by
  rw [costMarketPayoff_apply, msrCost_score_add_const hP hS hp₁ c₁,
    msrCost_score_add_const hP hS hp₂ c₂, msrStepPayoff_apply]
  ring

/-- **General sequential realizability of any proper MSR as a cost-function market maker**
[PennockSami2007, §26.4.1, p. 664; Hanson2003]: every sequence of probability reports `ps` in `P`
is realized by share vectors `qs t = S.score (ps t)` under `msrCost S P` with identical
step-by-step and cumulative payoffs. -/
theorem exists_shares_costMarketPayoff_msrCost_eq {S : ScoringRule Ω} {P : Set (Ω → ℝ)}
    (hP : P ⊆ probSimplex Ω) (hS : S.IsProperOn P) {ps : ℕ → Ω → ℝ} (hps : ∀ t, ps t ∈ P) :
    ∃ qs : ℕ → Ω → ℝ,
      (∀ t ω, costMarketPayoff (msrCost S P) (qs t) (qs (t + 1)) ω =
        msrStepPayoff S (ps t) (ps (t + 1)) ω) ∧
      (∀ T ω, ∑ t ∈ range T, costMarketPayoff (msrCost S P) (qs t) (qs (t + 1)) ω =
        msrTotalPayoff S ps T ω) := by
  refine ⟨fun t ω => S.score (ps t) ω, fun t ω => ?_, fun T ω => ?_⟩
  · simpa only [add_zero] using
      costMarketPayoff_msrCost_eq_msrStepPayoff hP hS (hps t) (hps (t + 1)) 0 0 ω
  · rw [sum_costMarketPayoff_eq_endpoints, msrTotalPayoff_eq_sub]
    simpa only [add_zero, msrStepPayoff_apply] using
      costMarketPayoff_msrCost_eq_msrStepPayoff hP hS (hps 0) (hps T) 0 0 ω

end GeneralMSRDuality

section QSR

variable {Ω : Type*} [Fintype Ω]

/-- Hanson's **Quadratic Market Scoring Rule (QSR) cost function** with liquidity parameter `b`:
`C(q) = (∑ j, q j) / |Ω| + (∑ j, q j ^ 2) / (4 * b) - (∑ j, q j) ^ 2 / (4 * b * |Ω|) - b / |Ω|`
[PennockSami2007, §26.4.1, p. 664]. -/
noncomputable def qsrCost (b : ℝ) (q : Ω → ℝ) : ℝ :=
  (∑ j, q j) / Fintype.card Ω +
    (∑ j, q j ^ 2) / (4 * b) -
    (∑ j, q j) ^ 2 / (4 * b * Fintype.card Ω) -
    b / Fintype.card Ω

/-- Instantaneous **QSR price vector** `∂C / ∂q_ω`:
`p_ω(q) = 1 / |Ω| + q ω / (2 * b) - (∑ j, q j) / (2 * b * |Ω|)`
[PennockSami2007, §26.4.1, p. 664]. -/
noncomputable def qsrPrice (b : ℝ) (q : Ω → ℝ) (ω : Ω) : ℝ :=
  1 / Fintype.card Ω + q ω / (2 * b) - (∑ j, q j) / (2 * b * Fintype.card Ω)

/-- Valid QSR share-vector domain: share vectors `q` whose instantaneous QSR prices form a
probability distribution in `probSimplex Ω` [PennockSami2007, §26.4.1, p. 664]. -/
def qsrValidDomain (b : ℝ) : Set (Ω → ℝ) :=
  {q | qsrPrice b q ∈ probSimplex Ω}

@[simp]
theorem qsrCost_apply (b : ℝ) (q : Ω → ℝ) :
    qsrCost b q =
      (∑ j, q j) / Fintype.card Ω +
        (∑ j, q j ^ 2) / (4 * b) -
        (∑ j, q j) ^ 2 / (4 * b * Fintype.card Ω) -
        b / Fintype.card Ω := by
  rfl

@[simp]
theorem qsrPrice_apply (b : ℝ) (q : Ω → ℝ) (ω : Ω) :
    qsrPrice b q ω =
      1 / Fintype.card Ω + q ω / (2 * b) - (∑ j, q j) / (2 * b * Fintype.card Ω) := by
  rfl

@[simp]
theorem mem_qsrValidDomain {b : ℝ} {q : Ω → ℝ} :
    q ∈ qsrValidDomain b ↔ qsrPrice b q ∈ probSimplex Ω := by
  rfl

private theorem card_ne_zero [Nonempty Ω] : (Fintype.card Ω : ℝ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- Instantaneous QSR prices always sum to `1` for any `b ≠ 0` and nonempty `Ω`. -/
theorem sum_qsrPrice [Nonempty Ω] {b : ℝ} (hb : b ≠ 0) (q : Ω → ℝ) :
    ∑ ω, qsrPrice b q ω = 1 := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := card_ne_zero
  simp only [qsrPrice_apply, sum_sub_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul,
    ← sum_div]
  field_simp [hn, hb]
  ring

/-- A share vector `q` lies in `qsrValidDomain b` if and only if every instantaneous QSR price is
nonnegative. -/
theorem mem_qsrValidDomain_iff [Nonempty Ω] {b : ℝ} (hb : b ≠ 0) {q : Ω → ℝ} :
    q ∈ qsrValidDomain b ↔ ∀ ω, 0 ≤ qsrPrice b q ω :=
  ⟨fun h => h.nonneg, fun h => isMixedStrategy_iff.2 ⟨h, sum_qsrPrice hb q⟩⟩

/-- At zero shares, QSR prices are uniform over `Ω`. -/
theorem qsrPrice_zero (b : ℝ) (ω : Ω) :
    qsrPrice b (0 : Ω → ℝ) ω = (Fintype.card Ω : ℝ)⁻¹ := by
  simp only [qsrPrice_apply, Pi.zero_apply, zero_div, sum_const_zero, add_zero, sub_zero, one_div]

/-- Zero shares lie in the valid QSR domain whenever `b ≠ 0`. -/
theorem zero_mem_qsrValidDomain [Nonempty Ω] {b : ℝ} (hb : b ≠ 0) :
    (0 : Ω → ℝ) ∈ qsrValidDomain b :=
  (mem_qsrValidDomain_iff hb).2 fun ω => by
    rw [qsrPrice_zero]
    positivity

/-- At zero shares, the QSR cost equals `-b / |Ω|`. -/
theorem qsrCost_zero (b : ℝ) : qsrCost b (0 : Ω → ℝ) = -(b / Fintype.card Ω) := by
  simp only [qsrCost_apply, Pi.zero_apply, sum_const_zero, zero_pow two_ne_zero, zero_div,
    add_zero, sub_zero, zero_sub]

/-- Translation invariance of `qsrPrice`: adding a constant share bundle leaves QSR prices
unchanged. -/
theorem qsrPrice_add_const [Nonempty Ω] {b : ℝ} (hb : b ≠ 0) (q : Ω → ℝ) (c : ℝ) :
    qsrPrice b (fun ω => q ω + c) = qsrPrice b q := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := card_ne_zero
  funext ω
  simp only [qsrPrice_apply, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  field_simp [hn, hb]
  ring

/-- Translation equivariance of `qsrCost`: adding `c` shares of every outcome increases the QSR cost
by exactly `c` (no-arbitrage for risk-free constant bundles). -/
theorem qsrCost_add_const [Nonempty Ω] {b : ℝ} (hb : b ≠ 0) (q : Ω → ℝ) (c : ℝ) :
    qsrCost b (fun ω => q ω + c) = qsrCost b q + c := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := card_ne_zero
  have hsq : ∑ j : Ω, (q j + c) ^ 2 =
      (∑ j, q j ^ 2) + 2 * c * (∑ j, q j) + (Fintype.card Ω : ℝ) * c ^ 2 := by
    have h1 : ∀ j : Ω, (q j + c) ^ 2 = q j ^ 2 + 2 * c * q j + c ^ 2 := fun j => by ring
    simp only [h1, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  simp only [qsrCost_apply, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hsq]
  field_simp [hn, hb]
  ring

/-- Inversion of QSR prices: for any `p` summing to `1`, the share vector
`ω ↦ 2 * b * (p ω - 1 / |Ω|)` induces instantaneous QSR price vector `p`. -/
theorem qsrPrice_of_prob [Nonempty Ω] {b : ℝ} (hb : b ≠ 0) {p : Ω → ℝ} (hp : ∑ ω, p ω = 1) :
    qsrPrice b (fun ω => 2 * b * (p ω - 1 / Fintype.card Ω)) = p := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := card_ne_zero
  have hsum : ∑ j : Ω, 2 * b * (p j - 1 / Fintype.card Ω) = 0 := by
    simp only [← mul_sum, sum_sub_distrib, hp, sum_const, card_univ, nsmul_eq_mul]
    field_simp [hn]
    ring
  funext ω
  simp only [qsrPrice_apply, hsum, zero_div, sub_zero]
  field_simp [hn, hb]
  ring

/-! ### Gradient, Bregman identity, and global convexity of QSR -/

/-- **Gradient identity for QSR** [PennockSami2007, §26.4.1, p. 664]: the Fréchet derivative of
`qsrCost b` at `q` is `v ↦ v ⬝ᵥ qsrPrice b q`. -/
theorem hasFDerivAt_qsrCost [Nonempty Ω] {b : ℝ} (hb : b ≠ 0) (q : Ω → ℝ) :
    HasFDerivAt (qsrCost b) (dotCLM (qsrPrice b q)) q := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := card_ne_zero
  have hsum : HasFDerivAt (fun x : Ω → ℝ => ∑ j, x j) (dotCLM (fun _ => (1 : ℝ))) q := by
    refine (HasFDerivAt.fun_sum fun j _ => hasFDerivAt_apply j q).congr_fderiv ?_
    ext v
    simp only [dotCLM_apply, dotProduct, mul_one, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.proj_apply]
  have hsq : HasFDerivAt (fun x : Ω → ℝ => ∑ j, x j ^ 2) (dotCLM (fun j => 2 * q j)) q :=
    hasFDerivAt_sum_sq q
  have hsum_sq : HasFDerivAt (fun x : Ω → ℝ => (∑ j, x j) ^ 2)
      ((2 * ∑ j, q j) • dotCLM (fun _ => (1 : ℝ))) q := by
    have hc := (hasDerivAt_pow 2 (∑ j, q j)).comp_hasFDerivAt q hsum
    simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one] using hc
  have h1 : HasFDerivAt (fun x : Ω → ℝ => (∑ j, x j) / Fintype.card Ω)
      ((Fintype.card Ω : ℝ)⁻¹ • dotCLM (fun _ => (1 : ℝ))) q := by
    simpa only [div_eq_inv_mul] using hsum.const_mul (Fintype.card Ω : ℝ)⁻¹
  have h2 : HasFDerivAt (fun x : Ω → ℝ => (∑ j, x j ^ 2) / (4 * b))
      ((4 * b)⁻¹ • dotCLM (fun j => 2 * q j)) q := by
    simpa only [div_eq_inv_mul] using hsq.const_mul (4 * b)⁻¹
  have h3 : HasFDerivAt (fun x : Ω → ℝ => (∑ j, x j) ^ 2 / (4 * b * Fintype.card Ω))
      ((4 * b * Fintype.card Ω)⁻¹ • ((2 * ∑ j, q j) • dotCLM (fun _ => (1 : ℝ)))) q := by
    simpa only [div_eq_inv_mul] using hsum_sq.const_mul (4 * b * Fintype.card Ω)⁻¹
  have h4 : HasFDerivAt (fun _ : Ω → ℝ => b / Fintype.card Ω) (0 : (Ω → ℝ) →L[ℝ] ℝ) q :=
    hasFDerivAt_const (b / Fintype.card Ω) q
  unfold qsrCost
  refine (((h1.add h2).sub h3).sub h4).congr_fderiv ?_
  ext v
  simp only [dotCLM_apply, dotProduct, qsrPrice_apply, sub_apply, add_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, sub_zero, mul_one, mul_add, mul_sub,
    sum_add_distrib, sum_sub_distrib]
  have hsum_v : ∑ j : Ω, v j * ((∑ k, q k) / (2 * b * Fintype.card Ω)) =
      (∑ j, v j) * ((∑ k, q k) / (2 * b * Fintype.card Ω)) := by
    rw [sum_mul]
  have hsum_2qv : ∑ j : Ω, v j * (2 * q j) = 2 * ∑ j, v j * q j := by
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have hsum_div : ∑ j : Ω, v j * (q j / (2 * b)) = (∑ j, v j * q j) / (2 * b) := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  have hsum_one : ∑ j : Ω, v j * (1 / (Fintype.card Ω : ℝ)) = (∑ j, v j) / Fintype.card Ω := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => by ring
  rw [hsum_v, hsum_2qv, hsum_div, hsum_one]
  field_simp [hn, hb]
  ring

/-- Coordinate partial derivative of `qsrCost b`: `∂C / ∂q_ω = qsrPrice b q ω`
[PennockSami2007, §26.4.1, p. 664]. -/
theorem hasDerivAt_qsrCost_update [Nonempty Ω] [DecidableEq Ω] {b : ℝ} (hb : b ≠ 0)
    (q : Ω → ℝ) (ω : Ω) :
    HasDerivAt (fun t : ℝ => qsrCost b (Function.update q ω t)) (qsrPrice b q ω) (q ω) :=
  hasDerivAt_update_of_hasFDerivAt_dotCLM (hasFDerivAt_qsrCost hb q) ω

/-- Fundamental QSR identity: `q ω - C(q) = b * (quadraticScore Ω).score (qsrPrice b q) ω`
[PennockSami2007, §26.4.1, p. 664]. -/
theorem sub_qsrCost_eq_mul_quadraticScore [Nonempty Ω] {b : ℝ} (hb : b ≠ 0) (q : Ω → ℝ) (ω : Ω) :
    q ω - qsrCost b q = b * (quadraticScore Ω).score (qsrPrice b q) ω := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := card_ne_zero
  set n : ℝ := (Fintype.card Ω : ℝ)
  set S : ℝ := ∑ j, q j
  set Q : ℝ := ∑ j, q j ^ 2
  have hpsq : ∑ j : Ω, qsrPrice b q j ^ 2 =
      1 / n + Q / (4 * b ^ 2) - S ^ 2 / (4 * b ^ 2 * n) := by
    have hexp (j : Ω) : qsrPrice b q j ^ 2 =
        (1 / n - S / (2 * b * n)) ^ 2 +
          2 * (1 / n - S / (2 * b * n)) * (q j / (2 * b)) + (q j / (2 * b)) ^ 2 := by
      simp only [qsrPrice_apply]; ring
    simp only [hexp, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, div_pow,
      ← sum_div]
    change n * (1 / n - S / (2 * b * n)) ^ 2 +
        2 * (1 / n - S / (2 * b * n)) * (S / (2 * b)) + Q / (2 * b) ^ 2 = _
    field_simp [hn, hb]
    ring
  rw [qsrCost_apply, quadraticScore_score, hpsq, qsrPrice_apply]
  change q ω - (S / n + Q / (4 * b) - S ^ 2 / (4 * b * n) - b / n) =
    b * (2 * (1 / n + q ω / (2 * b) - S / (2 * b * n)) -
      (1 / n + Q / (4 * b ^ 2) - S ^ 2 / (4 * b ^ 2 * n)))
  field_simp [hn, hb]
  ring

/-- Exact Bregman divergence identity for QSR (original mathematical companion): the Bregman
divergence `bregmanDivergence (qsrCost b) (qsrPrice b) q₂ q₁` equals `b` times the squared
Euclidean distance between the induced QSR price vectors `qsrPrice b q₂` and `qsrPrice b q₁`. -/
theorem qsrCost_bregmanDivergence_eq [Nonempty Ω] {b : ℝ} (hb : b ≠ 0) (q₁ q₂ : Ω → ℝ) :
    bregmanDivergence (qsrCost b) (qsrPrice b) q₂ q₁ =
      b * ∑ ω, (qsrPrice b q₂ ω - qsrPrice b q₁ ω) ^ 2 := by
  have hcomm : ∑ ω, (qsrPrice b q₂ ω - qsrPrice b q₁ ω) ^ 2 =
      ∑ ω, (qsrPrice b q₁ ω - qsrPrice b q₂ ω) ^ 2 :=
    sum_congr rfl fun ω _ => by ring
  rw [bregmanDivergence_apply, ← one_mul (qsrCost b q₂ - qsrCost b q₁), ← sum_qsrPrice hb q₁,
    sum_mul, hcomm, ← quadraticScore_expectedScore_sub (sum_qsrPrice hb q₁)]
  simp only [dotProduct, Pi.sub_apply, ScoringRule.expectedScore_apply, mul_sub, mul_sum,
    ← sum_sub_distrib]
  exact sum_congr rfl fun ω _ => by
    have h1 := sub_qsrCost_eq_mul_quadraticScore hb q₁ ω
    have h2 := sub_qsrCost_eq_mul_quadraticScore hb q₂ ω
    have h2' : qsrCost b q₂ =
        qsrCost b q₁ + (q₂ ω - q₁ ω) + b * (quadraticScore Ω).score (qsrPrice b q₁) ω -
          b * (quadraticScore Ω).score (qsrPrice b q₂) ω := by
      linarith
    rw [h2']
    ring

/-- First-order subgradient inequality for `qsrCost b`: every trade costs at least its
instantaneous price valuation `(q₂ - q₁) ⬝ᵥ qsrPrice b q₁`. -/
theorem qsrCost_subgradient_le [Nonempty Ω] {b : ℝ} (hb : 0 < b) (q₁ q₂ : Ω → ℝ) :
    qsrCost b q₁ + (q₂ - q₁) ⬝ᵥ qsrPrice b q₁ ≤ qsrCost b q₂ := by
  have hbreg := qsrCost_bregmanDivergence_eq hb.ne' q₁ q₂
  rw [bregmanDivergence_apply] at hbreg
  have hnn : 0 ≤ b * ∑ ω, (qsrPrice b q₂ ω - qsrPrice b q₁ ω) ^ 2 :=
    mul_nonneg hb.le (sum_nonneg fun ω _ => sq_nonneg _)
  linarith

/-- Global convexity of `qsrCost b` on `ℝ^Ω` (original mathematical companion deduced from
`qsrCost_subgradient_le` and `convexOn_of_forall_add_le`). -/
theorem convexOn_qsrCost [Nonempty Ω] {b : ℝ} (hb : 0 < b) :
    ConvexOn ℝ (Set.univ : Set (Ω → ℝ)) (qsrCost b) :=
  convexOn_of_forall_add_le (g := fun q : Ω → ℝ => dotCLM (qsrPrice b q)) convex_univ
    fun q₁ _ q₂ _ => by
      simpa only [dotCLM_apply] using qsrCost_subgradient_le hb q₁ q₂

/-! ### Equivalence with the quadratic market scoring rule and worst-case loss -/

/-- **Single-step QSR / MSR equivalence** [PennockSami2007, §26.4.1, p. 664]: the net payoff of
moving `qsrCost b` from `q₁` to `q₂` equals the payoff of updating the `b`-scaled quadratic market
scoring rule from `qsrPrice b q₁` to `qsrPrice b q₂`. -/
theorem qsrTraderPayoff_eq_msrStepPayoff [Nonempty Ω] {b : ℝ} (hb : b ≠ 0)
    (q₁ q₂ : Ω → ℝ) (ω : Ω) :
    costMarketPayoff (qsrCost b) q₁ q₂ ω =
      msrStepPayoff ((quadraticScore Ω).affine b 0) (qsrPrice b q₁) (qsrPrice b q₂) ω := by
  simp only [costMarketPayoff_apply, msrStepPayoff_apply, ScoringRule.affine_score,
    Pi.zero_apply, add_zero]
  linarith [sub_qsrCost_eq_mul_quadraticScore hb q₁ ω, sub_qsrCost_eq_mul_quadraticScore hb q₂ ω]

/-- **Sequential QSR / MSR equivalence** [PennockSami2007, §26.4.1, p. 664]: across any finite
sequence of share updates `qs 0, …, qs T`, cumulative QSR trading payoffs equal cumulative
quadratic MSR payoffs. -/
theorem sum_qsrTraderPayoff_eq_msrTotalPayoff [Nonempty Ω] {b : ℝ} (hb : b ≠ 0)
    (qs : ℕ → Ω → ℝ) (T : ℕ) (ω : Ω) :
    ∑ t ∈ range T, costMarketPayoff (qsrCost b) (qs t) (qs (t + 1)) ω =
      msrTotalPayoff ((quadraticScore Ω).affine b 0) (fun t => qsrPrice b (qs t)) T ω := by
  rw [sum_costMarketPayoff_eq_endpoints, msrTotalPayoff_eq_sub, qsrTraderPayoff_eq_msrStepPayoff hb,
    msrStepPayoff_apply]

/-- **Realizability of any sequential quadratic MSR trajectory on the closed simplex**
[PennockSami2007, §26.4.1, p. 664]: every sequence of probability distributions `ps` in
`probSimplex Ω` is realized by explicit share vectors in `qsrValidDomain b` with identical prices
and identical step-by-step payoffs. -/
theorem exists_shares_qsrTraderPayoff_eq_msrStepPayoff [Nonempty Ω] {b : ℝ} (hb : b ≠ 0)
    {ps : ℕ → Ω → ℝ} (hps : ∀ t, ps t ∈ probSimplex Ω) :
    ∃ qs : ℕ → Ω → ℝ, (∀ t, qs t ∈ qsrValidDomain b ∧ qsrPrice b (qs t) = ps t) ∧
      ∀ t ω, costMarketPayoff (qsrCost b) (qs t) (qs (t + 1)) ω =
        msrStepPayoff ((quadraticScore Ω).affine b 0) (ps t) (ps (t + 1)) ω := by
  refine ⟨fun t ω => 2 * b * (ps t ω - 1 / Fintype.card Ω), fun t => ?_, fun t ω => ?_⟩
  · have hp := qsrPrice_of_prob hb (hps t).sum_eq_one
    exact ⟨by rw [mem_qsrValidDomain, hp]; exact hps t, hp⟩
  · rw [qsrTraderPayoff_eq_msrStepPayoff hb, qsrPrice_of_prob hb (hps t).sum_eq_one,
      qsrPrice_of_prob hb (hps (t + 1)).sum_eq_one]

/-- On `qsrValidDomain b`, the explicit quadratic cost function `qsrCost b q` coincides identically
with the Fenchel-conjugate cost function `msrCost ((quadraticScore Ω).affine b 0) (probSimplex Ω)`
[PennockSami2007, §26.4.1, p. 664]. -/
theorem qsrCost_eq_msrCost [Nonempty Ω] {b : ℝ} (hb : 0 < b) {q : Ω → ℝ}
    (hq : q ∈ qsrValidDomain b) :
    qsrCost b q = msrCost ((quadraticScore Ω).affine b 0) (probSimplex Ω) q := by
  have hproper : ((quadraticScore Ω).affine b 0).IsProperOn (probSimplex Ω) :=
    (isStrictlyProper_quadraticScore.isProperOn).affine hb.le 0
  have hrep : q = fun ω =>
      ((quadraticScore Ω).affine b 0).score (qsrPrice b q) ω + qsrCost b q := by
    funext ω
    simp only [ScoringRule.affine_score, Pi.zero_apply, add_zero]
    linarith [sub_qsrCost_eq_mul_quadraticScore hb.ne' q ω]
  conv_rhs => rw [hrep]
  exact (msrCost_score_add_const Subset.rfl hproper hq (qsrCost b q)).symm

/-- **Worst-case QSR market-maker loss bound** [PennockSami2007, §26.4.1, p. 664]: starting from
zero shares (`q₀ = 0`, uniform initial prices), for every valid final share vector
`q ∈ qsrValidDomain b` and every outcome `ω`, the market maker loses at most
`b * (1 - 1 / |Ω|)`. -/
theorem qsrTraderPayoff_zero_le [Nonempty Ω] {b : ℝ} (hb : 0 < b) {q : Ω → ℝ}
    (hq : q ∈ qsrValidDomain b) (ω : Ω) :
    costMarketPayoff (qsrCost b) 0 q ω ≤ b * (1 - 1 / Fintype.card Ω) := by
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := card_ne_zero
  rw [qsrTraderPayoff_eq_msrStepPayoff hb.ne']
  simp only [msrStepPayoff_apply, ScoringRule.affine_score, Pi.zero_apply, add_zero]
  have h0 : (quadraticScore Ω).score (qsrPrice b 0) ω = 1 / Fintype.card Ω := by
    simp only [quadraticScore_score, qsrPrice_zero, sum_const, card_univ, nsmul_eq_mul]
    field_simp [hn]
    ring
  rw [h0]
  have hle : (quadraticScore Ω).score (qsrPrice b q) ω ≤ 1 := (quadraticScore_bounds hq ω).2
  nlinarith

/-- **Tightness of the QSR worst-case loss bound**: for every outcome `ω`, the bound
`b * (1 - 1 / |Ω|)` is attained with equality by a valid share vector `q ∈ qsrValidDomain b`. -/
theorem exists_qsrTraderPayoff_zero_eq [Nonempty Ω] {b : ℝ} (hb : 0 < b) (ω : Ω) :
    ∃ q ∈ qsrValidDomain b,
      costMarketPayoff (qsrCost b) 0 q ω = b * (1 - 1 / Fintype.card Ω) := by
  classical
  have hn : (Fintype.card Ω : ℝ) ≠ 0 := card_ne_zero
  let e : Ω → ℝ := Pi.single ω (1 : ℝ)
  have he_sum : ∑ i, e i = 1 := by simp [e]
  have he_mem : e ∈ probSimplex Ω := isMixedStrategy_iff.2 ⟨fun i => by
    by_cases h : i = ω <;> simp [e, h], he_sum⟩
  let q : Ω → ℝ := fun i => 2 * b * (e i - 1 / Fintype.card Ω)
  have hprice : qsrPrice b q = e := qsrPrice_of_prob hb.ne' he_sum
  refine ⟨q, by rw [mem_qsrValidDomain, hprice]; exact he_mem, ?_⟩
  rw [qsrTraderPayoff_eq_msrStepPayoff hb.ne', hprice]
  simp only [msrStepPayoff_apply, ScoringRule.affine_score, Pi.zero_apply, add_zero]
  have h1 : (quadraticScore Ω).score e ω = 1 := by
    simp only [quadraticScore_score]
    have hself : e ω = 1 := by simp [e]
    have hsq : ∑ i : Ω, e i ^ 2 = 1 := by
      have : ∀ i : Ω, e i ^ 2 = e i := fun i => by
        by_cases h : i = ω <;> simp [e, h]
      simp [this, he_sum]
    linarith
  have h0 : (quadraticScore Ω).score (qsrPrice b 0) ω = 1 / Fintype.card Ω := by
    simp only [quadraticScore_score, qsrPrice_zero, sum_const, card_univ, nsmul_eq_mul]
    field_simp [hn]
    ring
  rw [h1, h0]
  ring

/-! ### Finite purchase bounds and buy-limit saturation (§26.4.1, p. 664) -/

/-- **Bounded share spread in QSR** [PennockSami2007, §26.4.1, p. 664]: for any valid QSR share
vector `q ∈ qsrValidDomain b` (`0 < b`), no outcome can exceed any other outcome's share count by
more than `2 * b`. -/
theorem qsrValidDomain_sub_le {b : ℝ} (hb : 0 < b) {q : Ω → ℝ}
    (hq : q ∈ qsrValidDomain b) (j k : Ω) :
    q k - q j ≤ 2 * b := by
  have hdiff : qsrPrice b q k - qsrPrice b q j = (q k - q j) / (2 * b) := by
    simp only [qsrPrice_apply]
    ring
  have hpk : qsrPrice b q k ≤ 1 :=
    (single_le_sum (fun i _ => hq.nonneg i) (mem_univ k)).trans_eq hq.sum_eq_one
  have hpj : 0 ≤ qsrPrice b q j := hq.nonneg j
  have hle : (q k - q j) / (2 * b) ≤ 1 := by linarith
  exact (div_le_one (by positivity)).mp hle

/-- **Exact single-security purchase limit from zero shares** [PennockSami2007, §26.4.1, p. 664]:
when `2 ≤ |Ω|` and `0 < b`, buying `δ` shares of a single outcome `ω` starting from `q = 0`
remains in `qsrValidDomain b` if and only if `-2 * b / (|Ω| - 1) ≤ δ ≤ 2 * b`. -/
theorem qsrValidDomain_single_iff [DecidableEq Ω] {b : ℝ} (hb : 0 < b)
    (hcard : 2 ≤ Fintype.card Ω) (ω : Ω) (δ : ℝ) :
    Pi.single ω δ ∈ qsrValidDomain b ↔
      -(2 * b / ((Fintype.card Ω : ℝ) - 1)) ≤ δ ∧ δ ≤ 2 * b := by
  have : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  have hn_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card Ω := Nat.ofNat_le_cast.mpr hcard
    linarith
  have hsum : ∑ j : Ω, Pi.single ω δ j = δ := by simp
  have hself : qsrPrice b (Pi.single ω δ) ω =
      (2 * b + ((Fintype.card Ω : ℝ) - 1) * δ) / (2 * b * Fintype.card Ω) := by
    simp only [qsrPrice_apply, Pi.single_eq_same, hsum]
    field_simp [hn_pos.ne', hb.ne']
    ring
  have hother {j : Ω} (hj : j ≠ ω) : qsrPrice b (Pi.single ω δ) j =
      (2 * b - δ) / (2 * b * Fintype.card Ω) := by
    simp only [qsrPrice_apply, Pi.single_eq_of_ne hj, zero_div, add_zero, hsum]
    field_simp [hn_pos.ne', hb.ne']
  rw [mem_qsrValidDomain_iff hb.ne']
  constructor
  · intro h
    have hω := h ω
    rw [hself] at hω
    have hnum1 : 0 ≤ 2 * b + ((Fintype.card Ω : ℝ) - 1) * δ :=
      (div_nonneg_iff.mp hω).resolve_right (by
        push Not; exact fun _ => by positivity) |>.1
    have hex : ∃ j : Ω, j ≠ ω := by
      by_contra! hall
      have hsub : (univ : Finset Ω) ⊆ {ω} := fun j _ => mem_singleton.mpr (hall j)
      have hle1 : Fintype.card Ω ≤ 1 :=
        (Finset.card_le_card hsub).trans_eq (Finset.card_singleton ω)
      omega
    obtain ⟨j, hj⟩ := hex
    have hj_nn := h j
    rw [hother hj] at hj_nn
    have hnum2 : 0 ≤ 2 * b - δ :=
      (div_nonneg_iff.mp hj_nn).resolve_right (by
        push Not; exact fun _ => by positivity) |>.1
    refine ⟨?_, by linarith⟩
    rw [neg_le, le_div_iff₀ hn1_pos]
    linarith
  · rintro ⟨hlo, hhi⟩ j
    by_cases hj : j = ω
    · subst hj
      rw [hself]
      refine div_nonneg ?_ (by positivity)
      have := (le_div_iff₀ hn1_pos).mp (neg_le.mp hlo)
      linarith
    · rw [hother hj]
      exact div_nonneg (by linarith) (by positivity)

/-- **Upper-limit buy-blocking in QSR** [PennockSami2007, §26.4.1, p. 664]: whenever any outcome
`j` has reached zero price `qsrPrice b q j = 0`, buying any positive quantity `δ > 0` of any other
outcome `i ≠ j` pushes outcome `j`'s price strictly below zero and exits `qsrValidDomain b`. -/
theorem not_mem_qsrValidDomain_add_single_of_price_eq_zero [Nonempty Ω] [DecidableEq Ω]
    {b : ℝ} (hb : 0 < b) {q : Ω → ℝ} {i j : Ω} (hij : j ≠ i) (hpj : qsrPrice b q j = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    q + Pi.single i δ ∉ qsrValidDomain b := by
  have hn_pos : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  intro hmem
  have hnn : 0 ≤ qsrPrice b (q + Pi.single i δ) j := hmem.nonneg j
  have hsum : ∑ k : Ω, (q k + (Pi.single i δ : Ω → ℝ) k) = (∑ k, q k) + δ := by
    rw [sum_add_distrib]
    simp
  have hprice : qsrPrice b (q + Pi.single i δ) j =
      qsrPrice b q j - δ / (2 * b * Fintype.card Ω) := by
    simp only [qsrPrice_apply, Pi.add_apply, Pi.single_eq_of_ne hij, add_zero, hsum]
    field_simp [hn_pos.ne', hb.ne']
    ring
  rw [hprice, hpj, zero_sub] at hnn
  have hpos : 0 < δ / (2 * b * Fintype.card Ω) := by positivity
  linarith

/-- **Complete buy freeze at an upper limit for `|Ω| ≥ 3`** [PennockSami2007, §26.4.1, p. 664]:
once any security `k` reaches price `1` (so every other security has price `0`), the QSR market
maker cannot accept a positive single-security purchase of *any* security `i : Ω`. -/
theorem not_mem_qsrValidDomain_add_single_of_price_eq_one [DecidableEq Ω]
    {b : ℝ} (hb : 0 < b) (hcard : 3 ≤ Fintype.card Ω) {q : Ω → ℝ}
    (hq : q ∈ qsrValidDomain b) {k : Ω} (hpk : qsrPrice b q k = 1) (i : Ω)
    {δ : ℝ} (hδ : 0 < δ) :
    q + Pi.single i δ ∉ qsrValidDomain b := by
  have : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  have hother_zero : ∀ j : Ω, j ≠ k → qsrPrice b q j = 0 := by
    intro j hjk
    have hsum_erase : ∑ r ∈ univ.erase k, qsrPrice b q r = 0 := by
      have h := Finset.add_sum_erase univ (qsrPrice b q) (mem_univ k)
      rw [hq.sum_eq_one, hpk] at h
      linarith
    exact (sum_eq_zero_iff_of_nonneg fun r _ => hq.nonneg r).mp hsum_erase j
      (mem_erase.mpr ⟨hjk, mem_univ j⟩)
  have hex : ∃ j : Ω, j ≠ i ∧ j ≠ k := by
    by_contra! hall
    have hsub : (univ : Finset Ω) ⊆ {i, k} := fun j _ => by
      by_cases hji : j = i
      · simp [hji]
      · simp [hall j hji]
    have hle2 : Fintype.card Ω ≤ 2 :=
      (Finset.card_le_card hsub).trans (card_le_two)
    omega
  obtain ⟨j, hji, hjk⟩ := hex
  exact not_mem_qsrValidDomain_add_single_of_price_eq_zero hb hji (hother_zero j hjk) hδ

end QSR

end Cslib.GameTheory.PredictionMarket
