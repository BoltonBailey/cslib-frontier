/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.MixedStrategy
public import CslibFrontier.GameTheory.Reputation.RepeatedPD
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fintype.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Whitewashing, Random-Matching Reputation, and Pay-Your-Dues Welfare Optimality

Extends `CslibFrontier.GameTheory.Reputation.RepeatedPD` with full infinite-horizon strategic
foundations and welfare optimality results for Sections 27.2–27.3.1 and Exercises 27.4–27.5 of
Eric Friedman, Paul Resnick, and Rahul Sami, *"Manipulation-Resistant Reputation Systems"*,
Chapter 27 of *Algorithmic Game Theory* [FriedmanResnickSami2007, pp. 680–683, 697], following
[FriedmanResnick2001].

## Model and source mapping

* **Finite-period punishment (`grimK`, `isSPNE_grimK_iff`, §27.2, p. 681):** on the two-player
  public-history repeated Prisoner's Dilemma of `RepeatedPD`, `k`-period `(D, D)` punishment
  followed by return to `(C, C)` is an SPNE if and only if `1 + δ ^ (k + 1) ≤ 2 * δ` (never
  possible for `k ≤ 1`, and strictly more demanding than Grim's `1 / 2 ≤ δ` for every finite `k`).
* **Finite-state stationary Markov repeated-game framework (`StationaryMDP`, `mdpContPayoff`,
  `IsOptimalPolicy`, `isOptimalPolicy_iff_noOneShotDev`):** models a player facing an i.i.d.
  partner-type distribution with bounded stage payoffs and Markov state transitions against all
  history-dependent policies, proved equivalent to absence of profitable one-shot deviations via
  geometric discounting contraction at rate `δ < 1`.
* **Random-matching population games (§27.2, p. 681; Exercise 27.5, p. 697):**
  * **Reputational-Grim (`repGrimMDP`, `isOptimalPolicy_repGrim_iff`):** with shared reputations,
    optimal over all history-dependent policies if and only if `1 / 2 ≤ δ`.
  * **Personalized-Grim (`persGrimMDP`, `isOptimalPolicy_persGrim_iff`):** in a population of
    `N + 1` players (`N ≥ 1` potential partners, uniform `1 / N` matching per period), optimal over
    all history-dependent policies in each pairwise game if and only if `N / (N + 1) ≤ δ`.
* **Infinite-horizon whitewashing games (§27.3–27.3.1, pp. 682–683; Exercise 27.4, p. 697):**
  * **Free whitewashing breaks Reputational-Grim (`not_isOptimalPolicy_freeWhitewashGrim`):** with
    zero registration fee, Reputational-Grim fails for every `0 ≤ δ < 1`.
  * **Entry-fee Reputational-Grim (`entryFeeMDP`, `isOptimalPolicy_entryFee_iff`):** optimal over
    all history-dependent whitewashing policies if and only if `1 / 2 ≤ δ ∧ 1 / δ ≤ f`.
  * **Static-model exclusion flaw (`excludePostInitialMDP`,
    `isOptimalPolicy_excludePostInitial_iff`, §27.3.1, p. 683):** without exogenous arrivals,
    permanently defecting against post-initial newcomers sustains full welfare `2` for `1 / 2 ≤ δ`.
  * **Dynamic turnover and execution-noise Pay-Your-Dues (`pydDynamicMDP`,
    `isOptimalPolicy_pydDynamic_iff`, §27.3–27.3.1, pp. 682–683):** with stationary newcomer
    fraction `q ∈ [0, 1)` and accidental-defection probability `ε ∈ [0, 1)`, deriving continuation
    values from the strategy yields exact SPNE threshold `1 ≤ δ * (2 - q - 2 * ε + 2 * q * ε)`,
    specializing to `1 / 2 ≤ δ` at `q = 0, ε = 0`.
* **Social cost of cheap pseudonyms and Pay-Your-Dues welfare optimality (§27.3–27.3.1,
  pp. 682–683; [FriedmanResnick2001]):**
  * **Transition-consistent stationary newcomer share (`pydDynamicMDP_nextNewcomerProb`,
    `stationaryNewcomerShare`, `stationaryNewcomerShare_bounds_and_eq`,
    `eq_stationaryNewcomerShare_of_balance`):** under `pydDynamicMDP`'s transition kernel with
    exogenous turnover `α ∈ [0, 1)` and execution noise `ε ∈ [0, 1)`, a surviving good veteran
    slips to newcomer only when matched with another good veteran, giving exact stationary balance
    `q = α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε)` with unique solution
    `stationaryNewcomerShare α ε ∈ [0, 1)` bounded above by `α + (1 - α) * ε`.
  * **Dynamic MDP to 1-round probation bridge
    (`isOptimalPolicy_pydDynamic_zero_iff_isWhitewashIC`):**
    at zero noise (`ε = 0`), `pydDynamicMDP` optimality holds iff
    `(1 - δ) / δ ≤ pydVetValue δ q 0 - pydNewValue δ q 0` iff `AnonymousNewcomerNorm.purePYD`
    satisfies `IsWhitewashIC q δ`.
  * **Mixed-norm welfare-loss identity and upper bound
    (`AnonymousNewcomerNorm.welfare_loss_identity`,
    `AnonymousNewcomerNorm.socialWelfare_le_of_isWhitewashIC`,
    `AnonymousNewcomerNorm.socialWelfare_eq_bound_iff`,
    `AnonymousNewcomerNorm.partialPYD_attains_welfare_bound`):** every whitewashing-deterrent
    1-round stationary anonymous-newcomer norm with newcomer fraction `q ∈ (0, 1)` satisfies
    `W ≤ 2 - 2 * q * (1 - q) / ((2 - q) * δ)`, with equality iff `(vet, vet)` and `(new, new)`
    achieve full cooperation `2` and `(new, vet)` puts zero mass on `(D, C)` and `(D, D)`.
  * **Unique optimality of pure Pay-Your-Dues
    (`PureAnonymousNewcomerNorm.socialWelfare_le_pyd_and_eq_iff`):** for `0 < q < 1` and
    `1 / (2 - q) ≤ δ < 1`, pure PYD uniquely maximizes social welfare among all pure 1-round
    anonymous-newcomer norms deterring whitewashing, attaining `2 - 2 * q * (1 - q)`.

## Main definitions

* `Cslib.GameTheory.Reputation.grimKState`, `grimK`
* `Cslib.GameTheory.Reputation.StationaryMDP`, `MDPPolicy`, `StationaryMDP.mdpContPayoff`,
  `StationaryMDP.IsOptimalPolicy`, `StationaryMDP.NoOneShotDevMDP`
* `Cslib.GameTheory.Reputation.repGrimMDP`, `persGrimMDP`, `entryFeeMDP`,
  `excludePostInitialMDP`, `pydDynamicMDP`
* `Cslib.GameTheory.Reputation.stationaryNewcomerShare`, `pydSocialWelfare`,
  `AnonymousNewcomerNorm`, `PureAnonymousNewcomerNorm`

## Main results

* `Cslib.GameTheory.Reputation.isSPNE_grimK_iff`: finite `k`-period punishment SPNE threshold
  `1 + δ ^ (k + 1) ≤ 2 * δ`.
* `Cslib.GameTheory.Reputation.StationaryMDP.isOptimalPolicy_iff_noOneShotDev`: one-shot
  deviation principle for finite-state stationary Markov repeated games.
* `Cslib.GameTheory.Reputation.isOptimalPolicy_repGrim_iff` and
  `isOptimalPolicy_persGrim_iff`: random-matching Reputational-Grim (`1 / 2 ≤ δ`) and
  Personalized-Grim (`N / (N + 1) ≤ δ`) SPNE characterizations.
* `Cslib.GameTheory.Reputation.not_isOptimalPolicy_freeWhitewashGrim` and
  `isOptimalPolicy_entryFee_iff`: free whitewashing breakdown and entry-fee SPNE threshold
  `1 / 2 ≤ δ ∧ 1 / δ ≤ f`.
* `Cslib.GameTheory.Reputation.isOptimalPolicy_pydDynamic_iff`: Pay-Your-Dues SPNE threshold
  `1 ≤ δ * (2 - q - 2 * ε + 2 * q * ε)` with turnover `q` and execution noise `ε`.
* `Cslib.GameTheory.Reputation.pydDynamicMDP_nextNewcomerProb`,
  `stationaryNewcomerShare_bounds_and_eq`, `eq_stationaryNewcomerShare_of_balance`:
  exact stationary newcomer-share fixed point of `pydDynamicMDP`'s transition dynamics.
* `Cslib.GameTheory.Reputation.isOptimalPolicy_pydDynamic_zero_iff_isWhitewashIC`,
  `AnonymousNewcomerNorm.socialWelfare_le_of_isWhitewashIC`, and
  `PureAnonymousNewcomerNorm.socialWelfare_le_pyd_and_eq_iff`: MDP-to-probation bridge and
  social-welfare optimality of Pay-Your-Dues among 1-round stationary anonymous-newcomer norms.

## References

* [E. Friedman, P. Resnick, and R. Sami, *Manipulation-Resistant Reputation
  Systems*][FriedmanResnickSami2007]
* [E. J. Friedman and P. Resnick, *The Social Cost of Cheap Pseudonyms*][FriedmanResnick2001]
-/

public section

open Finset

namespace Cslib.GameTheory.Reputation

open Cslib.GameTheory

/-! ### Finite-period punishment (`grimK`, §27.2, p. 681) -/

/-- Remaining punishment rounds after public history `h` under `k`-period punishment
[FriedmanResnickSami2007, §27.2, p. 681]. State `0` is the cooperative phase; any defection in
state `0` triggers `k` rounds of `(D, D)` punishment (`k, k - 1, ..., 1`), after which cooperation
resumes. -/
def grimKState (k : ℕ) (h : PDHistory) : ℕ :=
  h.foldl (fun m r =>
    match m with
    | 0 => if r.act₁ = .cooperate ∧ r.act₂ = .cooperate then 0 else k
    | m' + 1 => m') 0

/-- **`k`-period punishment strategy** ("less grim" trigger, [FriedmanResnickSami2007, §27.2,
p. 681]): cooperate in state `0` and defect during the `k` punishment rounds. -/
def grimK (k : ℕ) : PDStrategy :=
  fun h => if grimKState k h = 0 then .cooperate else .defect

private theorem grimKState_snoc (k : ℕ) (h : PDHistory) (r : PDRound) :
    grimKState k (h ++ [r]) =
      match grimKState k h with
      | 0 => if r.act₁ = .cooperate ∧ r.act₂ = .cooperate then 0 else k
      | m' + 1 => m' := by
  simp [grimKState, List.foldl_append]

private theorem grimKState_map_swap (k : ℕ) (h : PDHistory) :
    grimKState k (h.map PDRound.swap) = grimKState k h := by
  induction h using List.reverseRecOn with
  | nil => rfl
  | append_singleton h r ih =>
    rw [List.map_append, List.map_singleton, grimKState_snoc, grimKState_snoc, ih]
    cases grimKState k h with
    | zero =>
      rcases r with ⟨a₁, a₂⟩
      cases a₁ <;> cases a₂ <;> simp [PDRound.swap]
    | succ m => rfl

private theorem contPayoff_grimK_of_bellman {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (k : ℕ)
    (F : PDHistory → ℝ)
    (hbdd : ∀ h', |F h'| ≤ 2)
    (hbell : ∀ h', F h' = (1 - δ) * pdPayoff (grimK k h') (grimK k h') +
      δ * F (h' ++ [⟨grimK k h', grimK k h'⟩]))
    (h : PDHistory) : F h = δ ^ grimKState k h := by
  have hbd (n : ℕ) : ∀ h' : PDHistory, |F h' - δ ^ grimKState k h'| ≤ 3 * δ ^ n := by
    induction n with
    | zero =>
      intro h'
      have h1 := hbdd h'
      have h2 : |δ ^ grimKState k h'| ≤ 1 := by
        rw [abs_of_nonneg (pow_nonneg hδ₀ _)]
        exact pow_le_one₀ hδ₀ hδ₁.le
      have htri := abs_sub (F h') (δ ^ grimKState k h')
      simp only [pow_zero, mul_one]
      linarith
    | succ n ih =>
      intro h'
      rw [hbell h', pow_succ']
      have hrew : (1 - δ) * pdPayoff (grimK k h') (grimK k h') +
          δ * F (h' ++ [⟨grimK k h', grimK k h'⟩]) - δ ^ grimKState k h' =
          δ * (F (h' ++ [⟨grimK k h', grimK k h'⟩]) -
            δ ^ grimKState k (h' ++ [⟨grimK k h', grimK k h'⟩])) := by
        cases hm : grimKState k h' with
        | zero =>
          have hact : grimK k h' = .cooperate := by simp [grimK, hm]
          have hnext : grimKState k (h' ++ [⟨grimK k h', grimK k h'⟩]) = 0 := by
            rw [grimKState_snoc, hm, hact]; simp
          rw [hnext, hact, pdPayoff, pow_zero]; ring
        | succ m =>
          have hact : grimK k h' = .defect := by simp [grimK, hm]
          have hnext : grimKState k (h' ++ [⟨grimK k h', grimK k h'⟩]) = m := by
            rw [grimKState_snoc, hm]
          rw [hnext, hact, pdPayoff, pow_succ']; ring
      rw [hrew, abs_mul, abs_of_nonneg hδ₀]
      nlinarith [ih (h' ++ [⟨grimK k h', grimK k h'⟩])]
  have hlim : Filter.Tendsto (fun n : ℕ => 3 * δ ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ₀ hδ₁).const_mul 3
  exact sub_eq_zero.mp (abs_nonpos_iff.mp
    (le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => hbd n h))

private theorem contPayoff₁_grimK {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (k : ℕ) (h : PDHistory) :
    contPayoff₁ δ (grimK k) (grimK k) h = δ ^ grimKState k h :=
  contPayoff_grimK_of_bellman hδ₀ hδ₁ k (contPayoff₁ δ (grimK k) (grimK k))
    (abs_contPayoff₁_le_two hδ₀ hδ₁ (grimK k) (grimK k))
    (contPayoff₁_bellman hδ₀ hδ₁ (grimK k) (grimK k)) h

private theorem contPayoff₂_grimK {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (k : ℕ) (h : PDHistory) :
    contPayoff₂ δ (grimK k) (grimK k) h = δ ^ grimKState k h :=
  contPayoff_grimK_of_bellman hδ₀ hδ₁ k (contPayoff₂ δ (grimK k) (grimK k))
    (abs_contPayoff₂_le_two hδ₀ hδ₁ (grimK k) (grimK k))
    (contPayoff₂_bellman hδ₀ hδ₁ (grimK k) (grimK k)) h

/-- **`k`-period punishment SPNE characterization** ([FriedmanResnickSami2007, §27.2, p. 681]):
for `0 ≤ δ < 1`, `(grimK k, grimK k)` is an SPNE if and only if `1 + δ ^ (k + 1) ≤ 2 * δ`. -/
theorem isSPNE_grimK_iff {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (k : ℕ) :
    IsSPNE δ (grimK k) (grimK k) ↔ 1 + δ ^ (k + 1) ≤ 2 * δ := by
  rw [isSPNE_iff_noOneShotDev hδ₀ hδ₁]
  refine ⟨fun h => ?_, fun hδ => ?_⟩
  · have hosd := h.1 [] .defect
    rw [contPayoff₁_grimK hδ₀ hδ₁, contPayoff₁_grimK hδ₀ hδ₁, grimKState_snoc] at hosd
    simp only [grimK, grimKState, List.foldl_nil, ↓reduceIte, reduceCtorEq, false_and,
      pdPayoff, pow_zero] at hosd
    rw [pow_succ']
    linarith
  · have hone (h : PDHistory) (a : PDAction) :
        (1 - δ) * pdPayoff a (grimK k h) +
            δ * contPayoff₁ δ (grimK k) (grimK k) (h ++ [⟨a, grimK k h⟩]) ≤
          contPayoff₁ δ (grimK k) (grimK k) h := by
      rw [contPayoff₁_grimK hδ₀ hδ₁, contPayoff₁_grimK hδ₀ hδ₁, grimKState_snoc]
      cases hm : grimKState k h with
      | zero =>
        cases a
        · simp [grimK, hm, pdPayoff]
        · simp only [grimK, hm, ↓reduceIte, reduceCtorEq, false_and, pdPayoff, pow_zero]
          rw [← pow_succ']
          linarith
      | succ m =>
        cases a <;>
          simp only [grimK, hm, Nat.succ_ne_zero, ↓reduceIte, pdPayoff, pow_succ'] <;>
          linarith
    refine ⟨hone, fun h b => ?_⟩
    have hsym := hone (h.map PDRound.swap) b
    have hact : grimK k (h.map PDRound.swap) = grimK k h := by
      simp [grimK, grimKState_map_swap]
    have hswap_hist :
        grimKState k (h.map PDRound.swap ++ [⟨b, grimK k h⟩]) =
          grimKState k (h ++ [⟨grimK k h, b⟩]) := by
      rw [grimKState_snoc, grimKState_snoc, grimKState_map_swap]
      cases grimKState k h with
      | zero => cases b <;> cases grimK k h <;> rfl
      | succ m => rfl
    rw [contPayoff₂_grimK hδ₀ hδ₁, contPayoff₂_grimK hδ₀ hδ₁]
    rw [contPayoff₁_grimK hδ₀ hδ₁, contPayoff₁_grimK hδ₀ hδ₁, hact, hswap_hist,
      grimKState_map_swap] at hsym
    exact hsym

/-- Any finite punishment length `k` requires a strictly higher discount factor than Grim's
`1 / 2` ([FriedmanResnickSami2007, §27.2, p. 681]). -/
theorem half_lt_of_isSPNE_grimK {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) {k : ℕ}
    (h : IsSPNE δ (grimK k) (grimK k)) : 1 / 2 < δ := by
  have hle := (isSPNE_grimK_iff hδ₀ hδ₁ k).mp h
  have hpos : 0 < δ := by
    by_contra hle0
    have h0 : δ = 0 := le_antisymm (not_lt.mp hle0) hδ₀
    subst h0
    simp only [zero_pow (Nat.succ_ne_zero k), add_zero, mul_zero] at hle
    linarith
  have hpow : 0 < δ ^ (k + 1) := pow_pos hpos (k + 1)
  linarith

/-- One-period punishment (`k = 1`) is never an SPNE for any `0 ≤ δ < 1` on NRTV's payoffs. -/
theorem not_isSPNE_grimK_one {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    ¬ IsSPNE δ (grimK 1) (grimK 1) := by
  rw [isSPNE_grimK_iff hδ₀ hδ₁]
  simp only [Nat.reduceAdd]
  nlinarith [sq_pos_of_pos (sub_pos.mpr hδ₁)]

/-! ### Finite-state stationary Markov repeated-game framework -/

/-- Stationary Markov repeated-game environment faced by a player against a population profile:
at state `s : S`, a partner type `p : P` is drawn i.i.d. from `partnerDist`, the player chooses
action `a : A`, collects bounded expected stage payoff `stagePayoff s p a`, and transitions to
the next state according to `nextDist s p a`. -/
structure StationaryMDP (S P A : Type*) [Fintype S] [Fintype P] where
  /-- Partner-type distribution drawn independently each period. -/
  partnerDist : P → ℝ
  /-- `partnerDist` is a probability vector on `P`. -/
  isMixedStrategy_partnerDist : IsMixedStrategy partnerDist
  /-- Expected stage payoff at state `s`, partner `p`, and action `a`. -/
  stagePayoff : S → P → A → ℝ
  /-- Uniform stage-payoff bound ensuring summability of discounted streams. -/
  payoffBound : ℝ
  /-- Every stage payoff is bounded in absolute value by `payoffBound`. -/
  abs_stagePayoff_le : ∀ s p a, |stagePayoff s p a| ≤ payoffBound
  /-- Next-state transition distribution `nextDist s p a s'`. -/
  nextDist : S → P → A → S → ℝ
  /-- Every transition distribution is a probability vector on `S`. -/
  isMixedStrategy_nextDist : ∀ s p a, IsMixedStrategy (nextDist s p a)

/-- History-dependent policy mapping past `(state, partner)` history, current state, and current
partner to an action. -/
abbrev MDPPolicy (S P A : Type*) := List (S × P) → S → P → A

/-- Lift a stationary Markov decision rule `act : S → P → A` to a history-independent policy. -/
def stationaryPolicy {S P A : Type*} (act : S → P → A) : MDPPolicy S P A :=
  fun _ s p => act s p

namespace StationaryMDP

variable {S P A : Type*} [Fintype S] [Fintype P] (M : StationaryMDP S P A)

/-- Expected stage payoff `t` rounds after `(h, s)` under policy `π`. -/
def expectedStagePayoff (π : MDPPolicy S P A) : ℕ → List (S × P) → S → ℝ
  | 0, h, s => ∑ p : P, M.partnerDist p * M.stagePayoff s p (π h s p)
  | t + 1, h, s =>
    ∑ p : P, M.partnerDist p *
      ∑ s' : S, M.nextDist s p (π h s p) s' * expectedStagePayoff π t (h ++ [(s, p)]) s'

theorem abs_expectedStagePayoff_le (π : MDPPolicy S P A) (t : ℕ) (h : List (S × P)) (s : S) :
    |M.expectedStagePayoff π t h s| ≤ M.payoffBound := by
  induction t generalizing h s with
  | zero =>
    calc |∑ p : P, M.partnerDist p * M.stagePayoff s p (π h s p)|
        ≤ ∑ p : P, |M.partnerDist p * M.stagePayoff s p (π h s p)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : P, M.partnerDist p * M.payoffBound := by
          refine sum_le_sum fun p _ => ?_
          rw [abs_mul, abs_of_nonneg (M.isMixedStrategy_partnerDist.nonneg p)]
          exact mul_le_mul_of_nonneg_left (M.abs_stagePayoff_le s p _)
            (M.isMixedStrategy_partnerDist.nonneg p)
      _ = M.payoffBound := by rw [← sum_mul, M.isMixedStrategy_partnerDist.sum_eq_one, one_mul]
  | succ t ih =>
    calc |∑ p : P, M.partnerDist p *
            ∑ s' : S, M.nextDist s p (π h s p) s' * M.expectedStagePayoff π t (h ++ [(s, p)]) s'|
        ≤ ∑ p : P, |M.partnerDist p *
            ∑ s' : S, M.nextDist s p (π h s p) s' * M.expectedStagePayoff π t (h ++ [(s, p)]) s'| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ p : P, M.partnerDist p * M.payoffBound := by
          refine sum_le_sum fun p _ => ?_
          rw [abs_mul, abs_of_nonneg (M.isMixedStrategy_partnerDist.nonneg p)]
          refine mul_le_mul_of_nonneg_left ?_ (M.isMixedStrategy_partnerDist.nonneg p)
          calc |∑ s' : S, M.nextDist s p (π h s p) s' *
                  M.expectedStagePayoff π t (h ++ [(s, p)]) s'|
              ≤ ∑ s' : S, |M.nextDist s p (π h s p) s' *
                  M.expectedStagePayoff π t (h ++ [(s, p)]) s'| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ s' : S, M.nextDist s p (π h s p) s' * M.payoffBound := by
                refine sum_le_sum fun s' _ => ?_
                rw [abs_mul, abs_of_nonneg ((M.isMixedStrategy_nextDist s p _).nonneg s')]
                exact mul_le_mul_of_nonneg_left (ih _ s')
                  ((M.isMixedStrategy_nextDist s p _).nonneg s')
            _ = M.payoffBound := by
                rw [← sum_mul, (M.isMixedStrategy_nextDist s p _).sum_eq_one, one_mul]
      _ = M.payoffBound := by rw [← sum_mul, M.isMixedStrategy_partnerDist.sum_eq_one, one_mul]

/-- Normalized discounted expected continuation payoff from history `h` and state `s`. -/
noncomputable def mdpContPayoff (δ : ℝ) (π : MDPPolicy S P A) (h : List (S × P)) (s : S) : ℝ :=
  discountedPayoff δ fun t => M.expectedStagePayoff π t h s

theorem abs_mdpContPayoff_le {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (π : MDPPolicy S P A)
    (h : List (S × P)) (s : S) :
    |M.mdpContPayoff δ π h s| ≤ M.payoffBound :=
  abs_discountedPayoff_le hδ₀ hδ₁ fun t => M.abs_expectedStagePayoff_le π t h s

private theorem discountedPayoff_linear_comb {ι : Type*} [Fintype ι] {δ B : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (c : ι → ℝ) (u : ι → ℕ → ℝ) (hu : ∀ i t, |u i t| ≤ B) :
    discountedPayoff δ (fun t => ∑ i : ι, c i * u i t) =
      ∑ i : ι, c i * discountedPayoff δ (u i) := by
  let B' : ℝ := max 0 B
  have hu' : ∀ i t, |u i t| ≤ B' := fun i t => (hu i t).trans (le_max_right 0 B)
  have hcomb : ∀ k (t : ℕ), |∑ i : ι, c i * u i (t + k)| ≤ (∑ i : ι, |c i|) * B' := fun k t =>
    (abs_sum_le_sum_abs _ _).trans <|
      (sum_le_sum fun i _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hu' i (t + k)) (abs_nonneg _)).trans_eq
      (sum_mul _ _ _).symm
  have hbd (n : ℕ) : ∀ k : ℕ,
      |discountedPayoff δ (fun t => ∑ i : ι, c i * u i (t + k)) -
        ∑ i : ι, c i * discountedPayoff δ (fun t => u i (t + k))| ≤
        (2 * (∑ i : ι, |c i|) * B') * δ ^ n := by
    induction n with
    | zero =>
      intro k
      have h1 := abs_discountedPayoff_le hδ₀ hδ₁ (hcomb k)
      have h2 : |∑ i : ι, c i * discountedPayoff δ (fun t => u i (t + k))| ≤
          (∑ i : ι, |c i|) * B' :=
        (abs_sum_le_sum_abs _ _).trans <|
          (sum_le_sum fun i _ => by
            rw [abs_mul]
            exact mul_le_mul_of_nonneg_left
              (abs_discountedPayoff_le hδ₀ hδ₁ fun t => hu' i (t + k)) (abs_nonneg _)).trans_eq
          (sum_mul _ _ _).symm
      have htri := abs_sub (discountedPayoff δ (fun t => ∑ i : ι, c i * u i (t + k)))
        (∑ i : ι, c i * discountedPayoff δ (fun t => u i (t + k)))
      simp only [pow_zero, mul_one]
      linarith
    | succ n ih =>
      intro k
      have hconsL := discountedPayoff_cons hδ₀ hδ₁ (hcomb k)
      have hconsR : ∑ i : ι, c i * discountedPayoff δ (fun t => u i (t + k)) =
          (1 - δ) * (∑ i : ι, c i * u i (0 + k)) +
            δ * ∑ i : ι, c i * discountedPayoff δ (fun t => u i (t + (k + 1))) := by
        have hstep (i : ι) :
            c i * discountedPayoff δ (fun t => u i (t + k)) =
              (1 - δ) * (c i * u i (0 + k)) +
                δ * (c i * discountedPayoff δ (fun t => u i (t + (k + 1)))) := by
          rw [discountedPayoff_cons hδ₀ hδ₁ (fun t => hu' i (t + k))]
          have heq : (fun t : ℕ => u i (t + 1 + k)) = fun t => u i (t + (k + 1)) := by
            ext t; congr 1; omega
          rw [heq]; ring
        simp_rw [hstep, sum_add_distrib, ← mul_sum]
      have hshift : (fun t : ℕ => ∑ i : ι, c i * u i (t + 1 + k)) =
          fun t => ∑ i : ι, c i * u i (t + (k + 1)) := by
        ext t; refine sum_congr rfl fun i _ => ?_; congr 2; omega
      rw [hconsL, hconsR, hshift, pow_succ']
      have hrew :
          (1 - δ) * (∑ i : ι, c i * u i (0 + k)) +
            δ * discountedPayoff δ (fun t => ∑ i : ι, c i * u i (t + (k + 1))) -
          ((1 - δ) * (∑ i : ι, c i * u i (0 + k)) +
            δ * ∑ i : ι, c i * discountedPayoff δ (fun t => u i (t + (k + 1)))) =
          δ * (discountedPayoff δ (fun t => ∑ i : ι, c i * u i (t + (k + 1))) -
            ∑ i : ι, c i * discountedPayoff δ (fun t => u i (t + (k + 1)))) := by ring
      rw [hrew, abs_mul, abs_of_nonneg hδ₀]
      have hstep := ih (k + 1)
      nlinarith
  have hlim : Filter.Tendsto (fun n : ℕ => (2 * (∑ i : ι, |c i|) * B') * δ ^ n)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ₀ hδ₁).const_mul
      (2 * (∑ i : ι, |c i|) * B')
  have h0 := le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => hbd n 0
  simpa only [add_zero] using sub_eq_zero.mp (abs_nonpos_iff.mp h0)

/-- Exact one-step Bellman decomposition for `mdpContPayoff`. -/
theorem mdpContPayoff_bellman {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) (π : MDPPolicy S P A)
    (h : List (S × P)) (s : S) :
    M.mdpContPayoff δ π h s =
      ∑ p : P, M.partnerDist p *
        ((1 - δ) * M.stagePayoff s p (π h s p) +
          δ * ∑ s' : S, M.nextDist s p (π h s p) s' *
            M.mdpContPayoff δ π (h ++ [(s, p)]) s') := by
  have hcons := discountedPayoff_cons hδ₀ hδ₁ (fun t => M.abs_expectedStagePayoff_le π t h s)
  have htail :
      discountedPayoff δ (fun t => M.expectedStagePayoff π (t + 1) h s) =
        ∑ p : P, M.partnerDist p *
          ∑ s' : S, M.nextDist s p (π h s p) s' * M.mdpContPayoff δ π (h ++ [(s, p)]) s' := by
    let c : P × S → ℝ := fun ps => M.partnerDist ps.1 * M.nextDist s ps.1 (π h s ps.1) ps.2
    let u : P × S → ℕ → ℝ := fun ps t => M.expectedStagePayoff π t (h ++ [(s, ps.1)]) ps.2
    have hfun : (fun t : ℕ => M.expectedStagePayoff π (t + 1) h s) =
        fun t => ∑ ps : P × S, c ps * u ps t := by
      ext t
      simp only [expectedStagePayoff, Fintype.sum_prod_type, mul_sum, mul_assoc, c, u]
    rw [hfun, discountedPayoff_linear_comb hδ₀ hδ₁ c u
      (fun ps t => M.abs_expectedStagePayoff_le π t (h ++ [(s, ps.1)]) ps.2)]
    simp only [Fintype.sum_prod_type, mdpContPayoff, mul_sum, mul_assoc, c, u]
  change discountedPayoff δ (fun t => M.expectedStagePayoff π t h s) = _
  rw [hcons, htail, expectedStagePayoff, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  ring

/-- A policy `π` is **optimal (subgame-perfect)** against the stationary environment if no
history-dependent policy `π'` strictly improves continuation payoff after any finite history `h`
and state `s`. -/
def IsOptimalPolicy (δ : ℝ) (π : MDPPolicy S P A) : Prop :=
  ∀ (h : List (S × P)) (s : S) (π' : MDPPolicy S P A),
    M.mdpContPayoff δ π' h s ≤ M.mdpContPayoff δ π h s

/-- Absence of profitable one-shot deviations at every history `h`, state `s`, and
positive-probability partner type `p`. -/
def NoOneShotDevMDP (δ : ℝ) (π : MDPPolicy S P A) : Prop :=
  ∀ (h : List (S × P)) (s : S) (p : P) (a : A), 0 < M.partnerDist p →
    (1 - δ) * M.stagePayoff s p a +
        δ * ∑ s' : S, M.nextDist s p a s' * M.mdpContPayoff δ π (h ++ [(s, p)]) s' ≤
      (1 - δ) * M.stagePayoff s p (π h s p) +
        δ * ∑ s' : S, M.nextDist s p (π h s p) s' * M.mdpContPayoff δ π (h ++ [(s, p)]) s'

private theorem expectedStagePayoff_congr_of_gt {π π' : MDPPolicy S P A} {n : ℕ}
    (hgt : ∀ h', n < h'.length → π' h' = π h') :
    ∀ t (h : List (S × P)) (s : S), n < h.length →
      M.expectedStagePayoff π' t h s = M.expectedStagePayoff π t h s
  | 0, h, s, hn => by
    simp only [expectedStagePayoff, hgt h hn]
  | t + 1, h, s, hn => by
    simp only [expectedStagePayoff, hgt h hn]
    refine sum_congr rfl fun p _ => congrArg _ <| sum_congr rfl fun s' _ => congrArg _ ?_
    exact expectedStagePayoff_congr_of_gt hgt t _ s' (by simp [List.length_append]; omega)

/-- **One-shot deviation principle** for finite-state stationary Markov repeated games:
for `0 ≤ δ < 1`, a policy `π` is optimal against all history-dependent policies if and only if
no one-shot deviation is profitable at any positive-probability partner encounter. -/
theorem isOptimalPolicy_iff_noOneShotDev {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    (π : MDPPolicy S P A) :
    M.IsOptimalPolicy δ π ↔ M.NoOneShotDevMDP δ π := by
  classical
  refine ⟨fun hopt h s p a hp => ?_, fun hosd h s π' => ?_⟩
  · let π' : MDPPolicy S P A := fun h' s' p' =>
      if h' = h ∧ s' = s ∧ p' = p then a else π h' s' p'
    have hgt (h' : List (S × P)) (hlen : h.length < h'.length) : π' h' = π h' := by
      ext s' p'
      exact ite_eq_right fun hc => Nat.lt_irrefl _ (hc.1 ▸ hlen)
    have htail (p' : P) (s' : S) :
        M.mdpContPayoff δ π' (h ++ [(s, p')]) s' = M.mdpContPayoff δ π (h ++ [(s, p')]) s' :=
      congrArg (discountedPayoff δ) (funext fun t =>
        expectedStagePayoff_congr_of_gt (M := M) hgt t _ s' (by simp))
    have hle := hopt h s π'
    rw [M.mdpContPayoff_bellman hδ₀ hδ₁ π' h s, M.mdpContPayoff_bellman hδ₀ hδ₁ π h s] at hle
    have hsub :
        ∑ p' : P, M.partnerDist p' *
          (((1 - δ) * M.stagePayoff s p' (π' h s p') +
              δ * ∑ s' : S, M.nextDist s p' (π' h s p') s' *
                M.mdpContPayoff δ π' (h ++ [(s, p')]) s') -
           ((1 - δ) * M.stagePayoff s p' (π h s p') +
              δ * ∑ s' : S, M.nextDist s p' (π h s p') s' *
                M.mdpContPayoff δ π (h ++ [(s, p')]) s')) ≤ 0 := by
      simpa only [mul_sub, sum_sub_distrib, sub_nonpos] using hle
    have hsingle :
        ∑ p' : P, M.partnerDist p' *
          (((1 - δ) * M.stagePayoff s p' (π' h s p') +
              δ * ∑ s' : S, M.nextDist s p' (π' h s p') s' *
                M.mdpContPayoff δ π' (h ++ [(s, p')]) s') -
           ((1 - δ) * M.stagePayoff s p' (π h s p') +
              δ * ∑ s' : S, M.nextDist s p' (π h s p') s' *
                M.mdpContPayoff δ π (h ++ [(s, p')]) s')) =
        M.partnerDist p *
          (((1 - δ) * M.stagePayoff s p a +
              δ * ∑ s' : S, M.nextDist s p a s' * M.mdpContPayoff δ π (h ++ [(s, p)]) s') -
           ((1 - δ) * M.stagePayoff s p (π h s p) +
              δ * ∑ s' : S, M.nextDist s p (π h s p) s' *
                M.mdpContPayoff δ π (h ++ [(s, p)]) s')) := by
      rw [sum_eq_single p]
      · simp only [π', true_and, ↓reduceIte, htail]
      · intro p' _ hp'
        simp only [π', hp', and_false, ↓reduceIte, htail, sub_self, mul_zero]
      · intro hnot; exact absurd (mem_univ p) hnot
    rw [hsingle] at hsub
    have hdiff : ((1 - δ) * M.stagePayoff s p a +
        δ * ∑ s' : S, M.nextDist s p a s' * M.mdpContPayoff δ π (h ++ [(s, p)]) s') -
        ((1 - δ) * M.stagePayoff s p (π h s p) +
        δ * ∑ s' : S, M.nextDist s p (π h s p) s' * M.mdpContPayoff δ π (h ++ [(s, p)]) s') ≤ 0 :=
      nonpos_of_mul_nonpos_right hsub hp
    linarith
  · have hbd (n : ℕ) : ∀ (h' : List (S × P)) (s' : S),
        M.mdpContPayoff δ π' h' s' - M.mdpContPayoff δ π h' s' ≤
          (2 * M.payoffBound) * δ ^ n := by
      induction n with
      | zero =>
        intro h' s'
        linarith [(abs_le.mp (M.abs_mdpContPayoff_le hδ₀ hδ₁ π' h' s')).2,
          (abs_le.mp (M.abs_mdpContPayoff_le hδ₀ hδ₁ π h' s')).1, pow_zero δ]
      | succ n ih =>
        intro h' s'
        rw [M.mdpContPayoff_bellman hδ₀ hδ₁ π' h' s', M.mdpContPayoff_bellman hδ₀ hδ₁ π h' s',
          ← sum_sub_distrib, pow_succ']
        calc ∑ p : P, (M.partnerDist p *
                ((1 - δ) * M.stagePayoff s' p (π' h' s' p) +
                  δ * ∑ t : S, M.nextDist s' p (π' h' s' p) t *
                    M.mdpContPayoff δ π' (h' ++ [(s', p)]) t) -
              M.partnerDist p *
                ((1 - δ) * M.stagePayoff s' p (π h' s' p) +
                  δ * ∑ t : S, M.nextDist s' p (π h' s' p) t *
                    M.mdpContPayoff δ π (h' ++ [(s', p)]) t))
            ≤ ∑ p : P, M.partnerDist p * (δ * (2 * M.payoffBound * δ ^ n)) := by
              refine sum_le_sum fun p _ => ?_
              rcases (M.isMixedStrategy_partnerDist.nonneg p).eq_or_lt with hp0 | hp_pos
              · simp [← hp0]
              · rw [← mul_sub]
                refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
                have hstep := hosd h' s' p (π' h' s' p) hp_pos
                have hcont :
                    ∑ t : S, M.nextDist s' p (π' h' s' p) t *
                      M.mdpContPayoff δ π' (h' ++ [(s', p)]) t -
                    ∑ t : S, M.nextDist s' p (π' h' s' p) t *
                      M.mdpContPayoff δ π (h' ++ [(s', p)]) t ≤ 2 * M.payoffBound * δ ^ n := by
                  rw [← sum_sub_distrib]
                  calc ∑ t : S, (M.nextDist s' p (π' h' s' p) t *
                          M.mdpContPayoff δ π' (h' ++ [(s', p)]) t -
                        M.nextDist s' p (π' h' s' p) t *
                          M.mdpContPayoff δ π (h' ++ [(s', p)]) t)
                      ≤ ∑ t : S, M.nextDist s' p (π' h' s' p) t * (2 * M.payoffBound * δ ^ n) := by
                        refine sum_le_sum fun t _ => ?_
                        rw [← mul_sub]
                        exact mul_le_mul_of_nonneg_left (ih _ t)
                          ((M.isMixedStrategy_nextDist s' p _).nonneg t)
                    _ = 2 * M.payoffBound * δ ^ n := by
                        rw [← sum_mul, (M.isMixedStrategy_nextDist s' p _).sum_eq_one, one_mul]
                nlinarith
          _ = 2 * M.payoffBound * (δ * δ ^ n) := by
              rw [← sum_mul, M.isMixedStrategy_partnerDist.sum_eq_one, one_mul]; ring
    have hlim : Filter.Tendsto (fun n : ℕ => (2 * M.payoffBound) * δ ^ n)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ₀ hδ₁).const_mul (2 * M.payoffBound)
    linarith [le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => hbd n h s]

/-- Uniqueness of the stationary Bellman value function: if `V : S → ℝ` satisfies the stationary
Bellman equation for `act`, then `M.mdpContPayoff δ (stationaryPolicy act) h s = V s` for every
history `h` and state `s`. -/
theorem mdpContPayoff_stationary_eq [Nonempty S] {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1)
    {act : S → P → A} {V : S → ℝ}
    (hV : ∀ s : S, V s = ∑ p : P, M.partnerDist p *
      ((1 - δ) * M.stagePayoff s p (act s p) +
        δ * ∑ s' : S, M.nextDist s p (act s p) s' * V s'))
    (h : List (S × P)) (s : S) :
    M.mdpContPayoff δ (stationaryPolicy act) h s = V s := by
  let B : ℝ := M.payoffBound + univ.sup' univ_nonempty (fun x : S => |V x|)
  have hbd (n : ℕ) : ∀ (h' : List (S × P)) (s' : S),
      |M.mdpContPayoff δ (stationaryPolicy act) h' s' - V s'| ≤ B * δ ^ n := by
    induction n with
    | zero =>
      intro h' s'
      have h1 := M.abs_mdpContPayoff_le hδ₀ hδ₁ (stationaryPolicy act) h' s'
      have h2 : |V s'| ≤ univ.sup' univ_nonempty (fun x : S => |V x|) :=
        le_sup' (fun x : S => |V x|) (mem_univ s')
      have htri := abs_sub (M.mdpContPayoff δ (stationaryPolicy act) h' s') (V s')
      simp only [pow_zero, mul_one, B]
      linarith
    | succ n ih =>
      intro h' s'
      rw [M.mdpContPayoff_bellman hδ₀ hδ₁ (stationaryPolicy act) h' s', hV s', ← sum_sub_distrib,
        pow_succ']
      calc |∑ p : P, (M.partnerDist p *
              ((1 - δ) * M.stagePayoff s' p (act s' p) +
                δ * ∑ t : S, M.nextDist s' p (act s' p) t *
                  M.mdpContPayoff δ (stationaryPolicy act) (h' ++ [(s', p)]) t) -
            M.partnerDist p *
              ((1 - δ) * M.stagePayoff s' p (act s' p) +
                δ * ∑ t : S, M.nextDist s' p (act s' p) t * V t))|
          ≤ ∑ p : P, |M.partnerDist p *
              (δ * ∑ t : S, M.nextDist s' p (act s' p) t *
                (M.mdpContPayoff δ (stationaryPolicy act) (h' ++ [(s', p)]) t - V t))| := by
            refine (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun p _ => ?_)
            congr 1
            simp only [mul_sub, sum_sub_distrib]
            ring
        _ ≤ ∑ p : P, M.partnerDist p * (δ * (B * δ ^ n)) := by
            refine sum_le_sum fun p _ => ?_
            rw [abs_mul, abs_of_nonneg (M.isMixedStrategy_partnerDist.nonneg p), abs_mul,
              abs_of_nonneg hδ₀]
            refine mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left ?_ hδ₀) (M.isMixedStrategy_partnerDist.nonneg p)
            calc |∑ t : S, M.nextDist s' p (act s' p) t *
                    (M.mdpContPayoff δ (stationaryPolicy act) (h' ++ [(s', p)]) t - V t)|
                ≤ ∑ t : S, |M.nextDist s' p (act s' p) t *
                    (M.mdpContPayoff δ (stationaryPolicy act) (h' ++ [(s', p)]) t - V t)| :=
                  abs_sum_le_sum_abs _ _
              _ ≤ ∑ t : S, M.nextDist s' p (act s' p) t * (B * δ ^ n) := by
                  refine sum_le_sum fun t _ => ?_
                  rw [abs_mul, abs_of_nonneg ((M.isMixedStrategy_nextDist s' p _).nonneg t)]
                  exact mul_le_mul_of_nonneg_left (ih _ t)
                    ((M.isMixedStrategy_nextDist s' p _).nonneg t)
              _ = B * δ ^ n := by
                  rw [← sum_mul, (M.isMixedStrategy_nextDist s' p _).sum_eq_one, one_mul]
        _ = B * (δ * δ ^ n) := by
            rw [← sum_mul, M.isMixedStrategy_partnerDist.sum_eq_one, one_mul]; ring
  have hlim : Filter.Tendsto (fun n : ℕ => B * δ ^ n) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ₀ hδ₁).const_mul B
  have hle0 : |M.mdpContPayoff δ (stationaryPolicy act) h s - V s| ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds hlim fun n => hbd n h s
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)

/-- Stationary one-shot optimality criterion: when `V` is the stationary Bellman value of `act`,
`stationaryPolicy act` is optimal over all history-dependent policies iff no stage action `a`
improves on `act s p` at any state `s` and positive-probability partner `p`. -/
theorem isOptimalPolicy_stationary_iff [Nonempty S]
    {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) {act : S → P → A} {V : S → ℝ}
    (hV : ∀ s : S, V s = ∑ p : P, M.partnerDist p *
      ((1 - δ) * M.stagePayoff s p (act s p) +
        δ * ∑ s' : S, M.nextDist s p (act s p) s' * V s')) :
    M.IsOptimalPolicy δ (stationaryPolicy act) ↔
      ∀ (s : S) (p : P) (a : A), 0 < M.partnerDist p →
        (1 - δ) * M.stagePayoff s p a + δ * ∑ s' : S, M.nextDist s p a s' * V s' ≤
          (1 - δ) * M.stagePayoff s p (act s p) +
            δ * ∑ s' : S, M.nextDist s p (act s p) s' * V s' := by
  rw [M.isOptimalPolicy_iff_noOneShotDev hδ₀ hδ₁]
  simp only [NoOneShotDevMDP, stationaryPolicy, M.mdpContPayoff_stationary_eq hδ₀ hδ₁ hV]
  exact ⟨fun h s p a hp => h [] s p a hp, fun h _ s p a hp => h s p a hp⟩

end StationaryMDP

private theorem isMixedStrategy_single {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) :
    IsMixedStrategy (fun x : X => if x = x₀ then (1 : ℝ) else 0) :=
  isMixedStrategy_iff.mpr ⟨fun x => by split_ifs <;> norm_num, by simp⟩

/-! ### Random-matching population games: Reputational-Grim and Personalized-Grim -/

/-- Random-matching population environment for **Reputational-Grim**
([FriedmanResnickSami2007, §27.2, p. 681]): `s : Bool` records whether the player's public
reputation is good (`true`) or bad (`false`); partners (all good on the equilibrium path) play `C`
against good reputations and `D` against bad ones. -/
def repGrimMDP : StationaryMDP Bool Unit PDAction where
  partnerDist _ := 1
  isMixedStrategy_partnerDist := isMixedStrategy_iff.mpr ⟨fun _ => zero_le_one, by simp⟩
  stagePayoff s _ a := pdPayoff a (if s then .cooperate else .defect)
  payoffBound := 2
  abs_stagePayoff_le _ _ _ := abs_pdPayoff_le_two _ _
  nextDist s _ a s' := if s' = (s && decide (a = .cooperate)) then 1 else 0
  isMixedStrategy_nextDist s _ a := isMixedStrategy_single _

/-- Reputational-Grim stationary rule: cooperate while in good standing (`true`), defect when bad
(`false`) [FriedmanResnickSami2007, §27.2, p. 681]. -/
@[expose] def repGrimAct : Bool → Unit → PDAction
  | true, () => .cooperate
  | false, () => .defect

/-- **Reputational-Grim SPNE characterization** ([FriedmanResnickSami2007, §27.2, p. 681]):
in the random-matching population game, Reputational-Grim is optimal over all history-dependent
policies if and only if `1 / 2 ≤ δ`, independently of population size. -/
theorem isOptimalPolicy_repGrim_iff {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    repGrimMDP.IsOptimalPolicy δ (stationaryPolicy repGrimAct) ↔ 1 / 2 ≤ δ := by
  let V : Bool → ℝ := fun s => if s then 1 else 0
  have hV : ∀ s : Bool, V s = ∑ p : Unit, repGrimMDP.partnerDist p *
      ((1 - δ) * repGrimMDP.stagePayoff s p (repGrimAct s p) +
        δ * ∑ s' : Bool, repGrimMDP.nextDist s p (repGrimAct s p) s' * V s') := by
    intro s; cases s <;> simp [V, repGrimMDP, repGrimAct, pdPayoff]
  rw [repGrimMDP.isOptimalPolicy_stationary_iff hδ₀ hδ₁ hV]
  refine ⟨fun h => ?_, fun hδ s p a _ => ?_⟩
  · have hdev := h true () .defect (by simp [repGrimMDP])
    simp only [repGrimMDP, repGrimAct, V, pdPayoff, Fintype.sum_bool] at hdev
    norm_num at hdev
    linarith
  · cases s <;> cases a <;>
      simp only [repGrimMDP, repGrimAct, V, pdPayoff, Fintype.sum_bool] <;>
      norm_num <;> linarith

/-- Pairwise random-matching environment for **Personalized-Grim** in a population of `N + 1`
players (`N ≥ 1` potential partners, [FriedmanResnickSami2007, §27.2, p. 681; Exercise 27.5,
p. 697]): in each round, the focal opponent `j` is matched with probability `1 / N` (`p = true`),
while another cooperative opponent is matched with probability `(N - 1) / N` (`p = false`).
State `s : Bool` records whether the private `j`-game is still cooperative (`true`) or in
permanent punishment (`false`). -/
noncomputable def persGrimMDP {N : ℕ} (hN : 1 ≤ N) : StationaryMDP Bool Bool PDAction where
  partnerDist
    | true => 1 / (N : ℝ)
    | false => ((N : ℝ) - 1) / (N : ℝ)
  isMixedStrategy_partnerDist := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hN1 : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
    refine isMixedStrategy_iff.mpr ⟨fun p => ?_, ?_⟩
    · cases p
      · exact div_nonneg (by linarith) hNpos.le
      · positivity
    · rw [Fintype.sum_bool]
      field_simp [hNpos.ne']
      ring
  stagePayoff s p a := if p then pdPayoff a (if s then .cooperate else .defect) else 1
  payoffBound := 2
  abs_stagePayoff_le s p a := by
    cases p
    · norm_num
    · exact abs_pdPayoff_le_two _ _
  nextDist s p a s' :=
    if s' = (if p then s && decide (a = .cooperate) else s) then 1 else 0
  isMixedStrategy_nextDist _ _ _ := isMixedStrategy_single _

/-- Personalized-Grim stationary rule in the pairwise `j`-subgame: cooperate when meeting `j` in
good standing (`s = true`), defect against `j` once broken (`s = false`). -/
@[expose] def persGrimAct : Bool → Bool → PDAction
  | true, _ => .cooperate
  | false, _ => .defect

/-- **Exercise 27.5 (infinite-horizon random-matching SPNE)** ([FriedmanResnickSami2007, §27.2,
p. 681; Exercise 27.5, p. 697]): in a population of `N + 1` players (`1 ≤ N`), Personalized-Grim
is optimal over all history-dependent policies if and only if `(N : ℝ) / (N + 1) ≤ δ`. -/
theorem isOptimalPolicy_persGrim_iff {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) {N : ℕ} (hN : 1 ≤ N) :
    (persGrimMDP hN).IsOptimalPolicy δ (stationaryPolicy persGrimAct) ↔
      (N : ℝ) / ((N : ℝ) + 1) ≤ δ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let V : Bool → ℝ := fun s => if s then 1 else ((N : ℝ) - 1) / (N : ℝ)
  have hV : ∀ s : Bool, V s = ∑ p : Bool, (persGrimMDP hN).partnerDist p *
      ((1 - δ) * (persGrimMDP hN).stagePayoff s p (persGrimAct s p) +
        δ * ∑ s' : Bool, (persGrimMDP hN).nextDist s p (persGrimAct s p) s' * V s') := by
    intro s
    cases s <;> simp only [V, persGrimMDP, persGrimAct, pdPayoff, Fintype.sum_bool, ↓reduceIte,
      Bool.false_eq_true, Bool.true_and, Bool.false_and, decide_true, decide_false, reduceCtorEq,
      zero_mul, one_mul, add_zero, zero_add] <;>
      field_simp [hNpos.ne'] <;> ring
  rw [(persGrimMDP hN).isOptimalPolicy_stationary_iff hδ₀ hδ₁ hV]
  refine ⟨fun h => ?_, fun hδ s p a _ => ?_⟩
  · have hdev := h true true .defect (by simp [persGrimMDP, hNpos])
    simp only [persGrimMDP, persGrimAct, V, pdPayoff, Fintype.sum_bool, ↓reduceIte,
      Bool.false_eq_true, Bool.true_and, decide_true, decide_false, reduceCtorEq,
      zero_mul, one_mul, add_zero, zero_add] at hdev
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hdev hNpos.le
    field_simp [hNpos.ne'] at hmul
    nlinarith
  · cases p with
    | false =>
      cases s <;> cases a <;> simp [persGrimMDP, persGrimAct, V]
    | true =>
      cases s with
      | false =>
        cases a with
        | cooperate =>
          simp only [persGrimMDP, persGrimAct, V, pdPayoff, Fintype.sum_bool, ↓reduceIte,
            Bool.false_eq_true, Bool.false_and, one_mul]
          linarith
        | defect => exact le_rfl
      | true =>
        cases a with
        | cooperate => exact le_rfl
        | defect =>
          simp only [persGrimMDP, persGrimAct, V, pdPayoff, Fintype.sum_bool, ↓reduceIte,
            Bool.false_eq_true, Bool.true_and, decide_true, decide_false, reduceCtorEq,
            zero_mul, one_mul, add_zero, zero_add]
          rw [div_le_iff₀ (by positivity)] at hδ
          rw [← sub_nonneg]
          have hrew : (1 - δ) * 1 + δ * 1 - ((1 - δ) * 2 + δ * (((N : ℝ) - 1) / (N : ℝ))) =
              (δ * ((N : ℝ) + 1) - (N : ℝ)) / (N : ℝ) := by
            field_simp [hNpos.ne']; ring
          rw [hrew]
          exact div_nonneg (by linarith) hNpos.le

/-! ### Infinite-horizon whitewashing repeated games: Entry Fees & Static Flaw (§27.3–27.3.1) -/

/-- State of a player in the entry-fee Reputational-Grim game [FriedmanResnickSami2007, §27.3,
p. 682]: `entering` (paying upfront registration fee `f` this period, treated as good), `good`
(veteran in good standing), and `bad` (defector). -/
inductive EntryStanding : Type
  | entering
  | good
  | bad
  deriving DecidableEq, Repr

instance : Nonempty EntryStanding := ⟨.entering⟩

instance : Fintype EntryStanding where
  elems := {.entering, .good, .bad}
  complete := fun x => by cases x <;> simp

/-- Action in a whitewashing repeated game: stage Prisoner's Dilemma action together with a choice
`whitewash : Bool` to discard the current pseudonym and re-register for next period. -/
structure WhitewashAction where
  /-- Stage-game Prisoner's Dilemma action. -/
  act : PDAction
  /-- Whether to whitewash (re-register as a fresh identity) at the end of the round. -/
  whitewash : Bool
  deriving DecidableEq, Repr

/-- Whitewashing repeated game with registration fee `f` under Reputational-Grim
([FriedmanResnickSami2007, §27.3, p. 682]): an `entering` player pays `f` and faces `C`, a `good`
player pays `0` and faces `C`, a `bad` player faces `D`, and setting `whitewash = true` transitions
to `entering` next period. -/
def entryFeeMDP (f : ℝ) : StationaryMDP EntryStanding Unit WhitewashAction where
  partnerDist _ := 1
  isMixedStrategy_partnerDist := isMixedStrategy_iff.mpr ⟨fun _ => zero_le_one, by simp⟩
  stagePayoff s _ a :=
    match s with
    | .entering => pdPayoff a.act .cooperate - f
    | .good => pdPayoff a.act .cooperate
    | .bad => pdPayoff a.act .defect
  payoffBound := 2 + |f|
  abs_stagePayoff_le s _ a := by
    cases s
    · calc |pdPayoff a.act .cooperate - f| ≤ |pdPayoff a.act .cooperate| + |f| := abs_sub _ _
        _ ≤ 2 + |f| := add_le_add (abs_pdPayoff_le_two _ _) le_rfl
    · linarith [abs_pdPayoff_le_two a.act .cooperate, abs_nonneg f]
    · linarith [abs_pdPayoff_le_two a.act .defect, abs_nonneg f]
  nextDist s _ a s' :=
    let next : EntryStanding :=
      if a.whitewash then .entering
      else if s ≠ .bad ∧ a.act = .cooperate then .good
      else .bad
    if s' = next then 1 else 0
  isMixedStrategy_nextDist _ _ _ := isMixedStrategy_single _

/-- Reputational-Grim policy with optimal bad-standing whitewashing choice under registration fee
`f` and discount factor `δ`: cooperate without whitewashing at `entering` and `good`; at `bad`,
defect and whitewash iff re-entry value `1 - (1 - δ) * f` is positive. -/
noncomputable def entryFeeAct (δ f : ℝ) : EntryStanding → Unit → WhitewashAction
  | .entering, () => ⟨.cooperate, false⟩
  | .good, () => ⟨.cooperate, false⟩
  | .bad, () => ⟨.defect, decide (0 < 1 - (1 - δ) * f)⟩

/-- **Whitewashing breaks Reputational-Grim without fees** ([FriedmanResnickSami2007, §27.3,
p. 682]): when `f = 0`, Reputational-Grim fails optimality for every `0 ≤ δ < 1`. -/
theorem not_isOptimalPolicy_freeWhitewashGrim {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    ¬ (entryFeeMDP 0).IsOptimalPolicy δ (stationaryPolicy (entryFeeAct δ 0)) := by
  let V : EntryStanding → ℝ := fun
    | .entering => 1
    | .good => 1
    | .bad => δ
  have hV : ∀ s : EntryStanding, V s = ∑ p : Unit, (entryFeeMDP 0).partnerDist p *
      ((1 - δ) * (entryFeeMDP 0).stagePayoff s p (entryFeeAct δ 0 s p) +
        δ * ∑ s' : EntryStanding,
          (entryFeeMDP 0).nextDist s p (entryFeeAct δ 0 s p) s' * V s') := by
    intro s
    have hsum : ∀ x : EntryStanding,
        (∑ s' : EntryStanding, (if s' = x then (1 : ℝ) else 0) * V s') = V x := fun x => by
      simp
    cases s with
    | entering =>
      simp only [entryFeeMDP, entryFeeAct, hsum, Fintype.sum_unique, one_mul, pdPayoff, sub_zero,
        Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, and_self, V]
      ring
    | good =>
      simp only [entryFeeMDP, entryFeeAct, hsum, Fintype.sum_unique, one_mul, pdPayoff,
        Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, and_self, V]
      ring
    | bad =>
      simp only [entryFeeMDP, entryFeeAct, hsum, Fintype.sum_unique, one_mul, pdPayoff, mul_zero,
        sub_zero, zero_lt_one, decide_true, ↓reduceIte, V]
      ring
  rw [(entryFeeMDP 0).isOptimalPolicy_stationary_iff hδ₀ hδ₁ hV]
  intro h
  have hdev := h .good () ⟨.defect, true⟩ (by simp [entryFeeMDP])
  have hsum : ∀ x : EntryStanding,
      (∑ s' : EntryStanding, (if s' = x then (1 : ℝ) else 0) * V s') = V x := fun x => by simp
  simp only [entryFeeMDP, entryFeeAct, hsum, pdPayoff, ↓reduceIte, Bool.false_eq_true, ne_eq,
    reduceCtorEq, not_false_eq_true, and_self, V] at hdev
  linarith

/-- **Entry-fee whitewashing SPNE characterization** ([FriedmanResnickSami2007, §27.3, p. 682];
[FriedmanResnick2001]): for `0 < δ < 1`, Reputational-Grim with registration fee `f` is optimal
over all history-dependent whitewashing policies if and only if `1 / 2 ≤ δ ∧ 1 / δ ≤ f`. -/
theorem isOptimalPolicy_entryFee_iff {δ f : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) :
    (entryFeeMDP f).IsOptimalPolicy δ (stationaryPolicy (entryFeeAct δ f)) ↔
      1 / 2 ≤ δ ∧ 1 / δ ≤ f := by
  let vEnt : ℝ := 1 - (1 - δ) * f
  let V : EntryStanding → ℝ := fun
    | .entering => vEnt
    | .good => 1
    | .bad => δ * max 0 vEnt
  have hsum : ∀ x : EntryStanding,
      (∑ s' : EntryStanding, (if s' = x then (1 : ℝ) else 0) * V s') = V x := fun x => by simp
  have hV : ∀ s : EntryStanding, V s = ∑ p : Unit, (entryFeeMDP f).partnerDist p *
      ((1 - δ) * (entryFeeMDP f).stagePayoff s p (entryFeeAct δ f s p) +
        δ * ∑ s' : EntryStanding,
          (entryFeeMDP f).nextDist s p (entryFeeAct δ f s p) s' * V s') := by
    intro s
    cases s with
    | entering =>
      simp only [entryFeeMDP, entryFeeAct, hsum, Fintype.sum_unique, one_mul, pdPayoff,
        Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, and_self, V, vEnt]
      ring
    | good =>
      simp only [entryFeeMDP, entryFeeAct, hsum, Fintype.sum_unique, one_mul, pdPayoff,
        Bool.false_eq_true, ↓reduceIte, ne_eq, reduceCtorEq, not_false_eq_true, and_self, V]
      ring
    | bad =>
      simp only [entryFeeMDP, entryFeeAct, hsum, Fintype.sum_unique, one_mul, pdPayoff, mul_zero,
        zero_add, V]
      by_cases hpos : 0 < vEnt
      · simp only [vEnt] at hpos
        simp [hpos, vEnt, max_eq_right hpos.le]
      · simp only [vEnt] at hpos
        simp [hpos, vEnt, max_eq_left (not_lt.mp hpos)]
  rw [(entryFeeMDP f).isOptimalPolicy_stationary_iff hδ₀.le hδ₁ hV]
  refine ⟨fun h => ⟨?_, ?_⟩, fun ⟨hδ, hf⟩ s _ ⟨act, w⟩ _ => ?_⟩
  · have hnoWW := h .good () ⟨.defect, false⟩ (by simp [entryFeeMDP])
    simp only [entryFeeMDP, entryFeeAct, hsum, pdPayoff, ↓reduceIte, Bool.false_eq_true, ne_eq,
      reduceCtorEq, not_false_eq_true, and_self, and_false, V, vEnt] at hnoWW
    have hmax_nonneg : 0 ≤ δ * (δ * max 0 (1 - (1 - δ) * f)) := by
      have h0 : 0 ≤ max 0 (1 - (1 - δ) * f) := le_max_left _ _
      positivity
    linarith
  · have hWW := h .good () ⟨.defect, true⟩ (by simp [entryFeeMDP])
    simp only [entryFeeMDP, entryFeeAct, hsum, pdPayoff, ↓reduceIte, Bool.false_eq_true, ne_eq,
      reduceCtorEq, not_false_eq_true, and_self, V, vEnt] at hWW
    rw [div_le_iff₀ hδ₀]
    nlinarith
  · have hδf : 1 ≤ f * δ := (div_le_iff₀ hδ₀).mp hf
    have hvEnt_bound : δ * vEnt ≤ 2 * δ - 1 := by
      simp only [vEnt]; nlinarith
    have hnoWW_bound : (1 - δ) * 2 + δ * (δ * max 0 (1 - (1 - δ) * f)) ≤ (1 - δ) * 1 + δ * 1 := by
      have hmax : δ * (δ * max 0 (1 - (1 - δ) * f)) ≤ max 0 (δ * (2 * δ - 1)) := by
        rcases le_total 0 (1 - (1 - δ) * f) with h0 | h0
        · rw [max_eq_right h0]
          exact le_trans (by nlinarith [hvEnt_bound]) (le_max_right _ _)
        · rw [max_eq_left h0]
          simp
      rcases le_total 0 (δ * (2 * δ - 1)) with hm | hm
      · rw [max_eq_right hm] at hmax; nlinarith
      · rw [max_eq_left hm] at hmax; nlinarith
    cases s with
    | entering | good =>
      cases act <;> cases w <;>
        simp only [entryFeeMDP, entryFeeAct, hsum, pdPayoff, ↓reduceIte, Bool.false_eq_true,
          ne_eq, reduceCtorEq, not_false_eq_true, and_self, and_false, V, vEnt]
      · exact le_rfl
      · nlinarith
      · linarith
      · nlinarith
    | bad =>
      cases act <;> cases w <;>
        simp only [entryFeeMDP, entryFeeAct, hsum, pdPayoff, ↓reduceIte, Bool.false_eq_true,
          ne_eq, reduceCtorEq, not_true_eq_false, false_and, and_false, V, vEnt]
      all_goals
        by_cases hpos : 0 < 1 - (1 - δ) * f
        · simp only [hpos, decide_true, ↓reduceIte, max_eq_right hpos.le]
          have hmul : δ * (δ * (1 - (1 - δ) * f)) ≤ δ * (1 - (1 - δ) * f) :=
            mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hpos.le hδ₁.le) hδ₀.le
          linarith
        · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte,
            max_eq_left (not_lt.mp hpos)]
          nlinarith

/-- Static-model flaw of §27.3.1 ([FriedmanResnickSami2007, §27.3.1, p. 683]): without exogenous
arrivals, any newcomer after period `0` is provably a whitewasher, so permanently defecting
against post-period-`0` arrivals (`s = false`) while cooperating among original compliant players
(`s = true`) deters both defection and whitewashing with zero welfare loss. -/
def excludePostInitialMDP : StationaryMDP Bool Unit WhitewashAction where
  partnerDist _ := 1
  isMixedStrategy_partnerDist := isMixedStrategy_iff.mpr ⟨fun _ => zero_le_one, by simp⟩
  stagePayoff s _ a := pdPayoff a.act (if s then .cooperate else .defect)
  payoffBound := 2
  abs_stagePayoff_le _ _ _ := abs_pdPayoff_le_two _ _
  nextDist s _ a s' :=
    if s' = (!a.whitewash && s && decide (a.act = .cooperate)) then 1 else 0
  isMixedStrategy_nextDist _ _ _ := isMixedStrategy_single _

/-- Stationary policy for the static post-initial exclusion norm: cooperate without whitewashing
when original and compliant (`true`), defect when excluded (`false`). -/
@[expose] def excludePostInitialAct : Bool → Unit → WhitewashAction
  | true, () => ⟨.cooperate, false⟩
  | false, () => ⟨.defect, false⟩

/-- **Static-model flaw** ([FriedmanResnickSami2007, §27.3.1, p. 683]): without exogenous
newcomers, permanent exclusion of post-initial arrivals is optimal over all history-dependent
whitewashing policies iff `1 / 2 ≤ δ`, and achieves full cooperative payoff `1` (welfare `2`) on
the equilibrium path. -/
theorem isOptimalPolicy_excludePostInitial_iff {δ : ℝ} (hδ₀ : 0 ≤ δ) (hδ₁ : δ < 1) :
    excludePostInitialMDP.IsOptimalPolicy δ (stationaryPolicy excludePostInitialAct) ↔
      1 / 2 ≤ δ := by
  let V : Bool → ℝ := fun s => if s then 1 else 0
  have hV : ∀ s : Bool, V s = ∑ p : Unit, excludePostInitialMDP.partnerDist p *
      ((1 - δ) * excludePostInitialMDP.stagePayoff s p (excludePostInitialAct s p) +
        δ * ∑ s' : Bool,
          excludePostInitialMDP.nextDist s p (excludePostInitialAct s p) s' * V s') := by
    intro s; cases s <;> simp [V, excludePostInitialMDP, excludePostInitialAct, pdPayoff]
  rw [excludePostInitialMDP.isOptimalPolicy_stationary_iff hδ₀ hδ₁ hV]
  refine ⟨fun h => ?_, fun hδ s _ ⟨act, w⟩ _ => ?_⟩
  · have hdev := h true () ⟨.defect, true⟩ (by simp [excludePostInitialMDP])
    simp only [excludePostInitialMDP, excludePostInitialAct, V, pdPayoff, Fintype.sum_bool] at hdev
    norm_num at hdev
    linarith
  · cases s <;> cases act <;> cases w <;>
      simp only [excludePostInitialMDP, excludePostInitialAct, V, pdPayoff, Fintype.sum_bool] <;>
      norm_num <;> linarith

/-! ### Dynamic turnover & accidental-defection noise Pay-Your-Dues (§27.3–27.3.1, Ex. 27.4) -/

instance : Nonempty ReputationStanding := ⟨.newcomer⟩

instance : Fintype ReputationStanding where
  elems := {.newcomer, .goodVeteran, .badVeteran}
  complete := fun s => by cases s <;> simp

/-- Dynamic turnover and execution-noise **Pay-Your-Dues (`PYD`)** repeated game
([FriedmanResnickSami2007, §27.3–27.3.1, pp. 682–683; Exercise 27.4, p. 697]):
a player meets a newcomer with probability `q ∈ [0, 1)` (`p = true`) and a good veteran with
probability `1 - q` (`p = false`). Any intended `C` accidentally slips to `D` with probability
`ε ∈ [0, 1)`, in which case the player enters the next period as a whitewashing newcomer. -/
def pydDynamicMDP {q ε : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    StationaryMDP ReputationStanding Bool WhitewashAction where
  partnerDist
    | true => q
    | false => 1 - q
  isMixedStrategy_partnerDist := isMixedStrategy_iff.mpr
    ⟨fun p => by cases p <;> linarith, by rw [Fintype.sum_bool]; ring⟩
  stagePayoff s p a :=
    let partnerCoopProb : ℝ :=
      match s, p with
      | .goodVeteran, _ => 1 - ε
      | .newcomer, true => 1 - ε
      | .newcomer, false => 0
      | .badVeteran, _ => 0
    let selfCoopProb : ℝ := if a.act = .cooperate then 1 - ε else 0
    2 * partnerCoopProb - selfCoopProb
  payoffBound := 2
  abs_stagePayoff_le s p a := by
    cases s <;> cases p <;> cases a.act <;>
      simp only [↓reduceIte, reduceCtorEq, mul_zero, sub_zero, zero_sub] <;>
      rw [abs_le] <;> constructor <;> linarith
  nextDist s p a s' :=
    let partnerStanding : ReputationStanding := if p then .newcomer else .goodVeteran
    if a.whitewash then (if s' = .newcomer then 1 else 0)
    else match s with
    | .badVeteran => if s' = .badVeteran then 1 else 0
    | .newcomer =>
      if a.act = .cooperate then
        (if s' = .goodVeteran then 1 - ε else if s' = .newcomer then ε else 0)
      else (if s' = .badVeteran then 1 else 0)
    | .goodVeteran =>
      match partnerStanding with
      | .goodVeteran =>
        if a.act = .cooperate then
          (if s' = .goodVeteran then 1 - ε else if s' = .newcomer then ε else 0)
        else (if s' = .badVeteran then 1 else 0)
      | .newcomer =>
        if a.act = .defect then (if s' = .goodVeteran then 1 else 0)
        else (if s' = .badVeteran then 1 - ε else if s' = .goodVeteran then ε else 0)
      | .badVeteran => if s' = .goodVeteran then 1 else 0
  isMixedStrategy_nextDist s p a := by
    cases a.whitewash
    · cases s
      · cases a.act
        · refine isMixedStrategy_iff.mpr
            ⟨fun s' => by cases s' <;> simp [hε₀, sub_nonneg.mpr hε₁], ?_⟩
          have : ∑ s' : ReputationStanding,
              (if s' = ReputationStanding.goodVeteran then 1 - ε
               else if s' = ReputationStanding.newcomer then ε else 0) = 1 := by
            change (ε : ℝ) + ((1 - ε) + (0 + 0)) = 1; ring
          exact this
        · exact isMixedStrategy_single ReputationStanding.badVeteran
      · cases p
        · cases a.act
          · refine isMixedStrategy_iff.mpr
              ⟨fun s' => by cases s' <;> simp [hε₀, sub_nonneg.mpr hε₁], ?_⟩
            have : ∑ s' : ReputationStanding,
                (if s' = ReputationStanding.goodVeteran then 1 - ε
                 else if s' = ReputationStanding.newcomer then ε else 0) = 1 := by
              change (ε : ℝ) + ((1 - ε) + (0 + 0)) = 1; ring
            exact this
          · exact isMixedStrategy_single ReputationStanding.badVeteran
        · cases a.act
          · refine isMixedStrategy_iff.mpr
              ⟨fun s' => by cases s' <;> simp [hε₀, sub_nonneg.mpr hε₁], ?_⟩
            have : ∑ s' : ReputationStanding,
                (if s' = ReputationStanding.badVeteran then 1 - ε
                 else if s' = ReputationStanding.goodVeteran then ε else 0) = 1 := by
              change (0 : ℝ) + (ε + ((1 - ε) + 0)) = 1; ring
            exact this
          · exact isMixedStrategy_single ReputationStanding.goodVeteran
      · exact isMixedStrategy_single ReputationStanding.badVeteran
    · exact isMixedStrategy_single ReputationStanding.newcomer

/-- Stationary Pay-Your-Dues policy with whitewashing from `.badVeteran`
([FriedmanResnickSami2007, §27.3–27.3.1, pp. 682–683]): follow `pydAction` without whitewashing
when `.newcomer` or `.goodVeteran`, and defect + whitewash when `.badVeteran`. -/
@[expose] def pydDynamicAct : ReputationStanding → Bool → WhitewashAction
  | .newcomer, _ => ⟨.cooperate, false⟩
  | .goodVeteran, true => ⟨.defect, false⟩
  | .goodVeteran, false => ⟨.cooperate, false⟩
  | .badVeteran, _ => ⟨.defect, true⟩

/-- Exact stationary `goodVeteran` continuation value under dynamic PYD with newcomer fraction `q`
and accidental-defection probability `ε`. -/
noncomputable def pydVetValue (δ q ε : ℝ) : ℝ :=
  ((1 + q) * (1 - ε) * (1 - δ * ε) + δ * (1 - q) * ε * (2 * q - 1) * (1 - ε)) /
    (1 - δ * q * ε)

/-- Exact stationary `newcomer` continuation value under dynamic PYD with newcomer fraction `q`
and accidental-defection probability `ε`. -/
noncomputable def pydNewValue (δ q ε : ℝ) : ℝ :=
  ((2 * q - 1) * (1 - ε) * (1 - δ * (1 - (1 - q) * ε)) +
    δ * (1 - ε) * (1 + q) * (1 - ε)) / (1 - δ * q * ε)

/-- Exact continuation-value gap `pydVetValue - pydNewValue` in the dynamic turnover + noise PYD
model. -/
theorem pydVetValue_sub_pydNewValue (δ q ε : ℝ) :
    pydVetValue δ q ε - pydNewValue δ q ε = (1 - δ) * (2 - q) * (1 - ε) / (1 - δ * q * ε) := by
  simp only [pydVetValue, pydNewValue, ← sub_div]
  congr 1
  ring

/-- **Dynamic turnover and noise Pay-Your-Dues SPNE characterization**
([FriedmanResnickSami2007, §27.3–27.3.1, pp. 682–683; Exercise 27.4, p. 697]):
for `0 < δ < 1`, newcomer fraction `0 ≤ q < 1`, and execution noise `0 ≤ ε < 1`, Pay-Your-Dues is
optimal over all history-dependent whitewashing policies if and only if
`1 ≤ δ * (2 - q - 2 * ε + 2 * q * ε)`. At `q = 0, ε = 0`, this reduces to `1 / 2 ≤ δ`. -/
theorem isOptimalPolicy_pydDynamic_iff {δ q ε : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hq₀ : 0 ≤ q) (hq₁ : q < 1) (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    (pydDynamicMDP hq₀ hq₁.le hε₀ hε₁.le).IsOptimalPolicy δ (stationaryPolicy pydDynamicAct) ↔
      1 ≤ δ * (2 - q - 2 * ε + 2 * q * ε) := by
  have hden_pos : 0 < 1 - δ * q * ε := by nlinarith [mul_nonneg hq₀ hε₀]
  have hden : 1 - δ * q * ε ≠ 0 := hden_pos.ne'
  have hD_vet : (1 - δ * q * ε) * pydVetValue δ q ε =
      (1 + q) * (1 - ε) * (1 - δ * ε) + δ * (1 - q) * ε * (2 * q - 1) * (1 - ε) :=
    mul_div_cancel₀ _ hden
  have hD_new : (1 - δ * q * ε) * pydNewValue δ q ε =
      (2 * q - 1) * (1 - ε) * (1 - δ * (1 - (1 - q) * ε)) + δ * (1 - ε) * (1 + q) * (1 - ε) :=
    mul_div_cancel₀ _ hden
  let V : ReputationStanding → ℝ := fun
    | .goodVeteran => pydVetValue δ q ε
    | .newcomer => pydNewValue δ q ε
    | .badVeteran => δ * pydNewValue δ q ε
  have hsum_single : ∀ x : ReputationStanding,
      (∑ s' : ReputationStanding, (if s' = x then (1 : ℝ) else 0) * V s') = V x :=
    fun x => by simp
  have hsum_ge :
      (∑ s' : ReputationStanding,
        (if s' = ReputationStanding.goodVeteran then 1 - ε
         else if s' = ReputationStanding.newcomer then ε else 0) * V s') =
        (1 - ε) * pydVetValue δ q ε + ε * pydNewValue δ q ε := by
    change ε * V .newcomer + ((1 - ε) * V .goodVeteran + (0 * V .badVeteran + 0)) = _
    simp only [V]; ring
  have hsum_bg :
      (∑ s' : ReputationStanding,
        (if s' = ReputationStanding.badVeteran then 1 - ε
         else if s' = ReputationStanding.goodVeteran then ε else 0) * V s') =
        (1 - ε) * (δ * pydNewValue δ q ε) + ε * pydVetValue δ q ε := by
    change 0 * V .newcomer + (ε * V .goodVeteran + ((1 - ε) * V .badVeteran + 0)) = _
    simp only [V]; ring
  have hV : ∀ s : ReputationStanding,
      V s = ∑ p : Bool, (pydDynamicMDP hq₀ hq₁.le hε₀ hε₁.le).partnerDist p *
        ((1 - δ) * (pydDynamicMDP hq₀ hq₁.le hε₀ hε₁.le).stagePayoff s p (pydDynamicAct s p) +
          δ * ∑ s' : ReputationStanding,
            (pydDynamicMDP hq₀ hq₁.le hε₀ hε₁.le).nextDist s p (pydDynamicAct s p) s' * V s') := by
    intro s
    cases s with
    | newcomer =>
      simp only [pydDynamicMDP, pydDynamicAct, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
      rw [hsum_ge]
      simp only [V]
      apply mul_left_cancel₀ hden
      have hlhs : (1 - δ * q * ε) *
          (q * ((1 - δ) * (2 * (1 - ε) - (1 - ε)) +
              δ * ((1 - ε) * pydVetValue δ q ε + ε * pydNewValue δ q ε)) +
            (1 - q) * ((1 - δ) * (2 * 0 - (1 - ε)) +
              δ * ((1 - ε) * pydVetValue δ q ε + ε * pydNewValue δ q ε))) =
          (1 - δ * q * ε) * (1 - δ) * ((2 * q - 1) * (1 - ε)) +
            δ * (1 - ε) * ((1 - δ * q * ε) * pydVetValue δ q ε) +
            δ * ε * ((1 - δ * q * ε) * pydNewValue δ q ε) := by ring
      rw [hlhs, hD_vet, hD_new]
      ring
    | goodVeteran =>
      simp only [pydDynamicMDP, pydDynamicAct, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
        reduceCtorEq]
      rw [hsum_single, hsum_ge]
      simp only [V]
      apply mul_left_cancel₀ hden
      have hlhs : (1 - δ * q * ε) *
          (q * ((1 - δ) * (2 * (1 - ε) - 0) + δ * pydVetValue δ q ε) +
            (1 - q) * ((1 - δ) * (2 * (1 - ε) - (1 - ε)) +
              δ * ((1 - ε) * pydVetValue δ q ε + ε * pydNewValue δ q ε))) =
          (1 - δ * q * ε) * (1 - δ) * ((1 + q) * (1 - ε)) +
            δ * (q + (1 - q) * (1 - ε)) * ((1 - δ * q * ε) * pydVetValue δ q ε) +
            δ * (1 - q) * ε * ((1 - δ * q * ε) * pydNewValue δ q ε) := by ring
      rw [hlhs, hD_vet, hD_new]
      ring
    | badVeteran =>
      simp only [pydDynamicMDP, pydDynamicAct, Fintype.sum_bool, ↓reduceIte, reduceCtorEq]
      rw [hsum_single]
      simp only [V]; ring
  rw [(pydDynamicMDP hq₀ hq₁.le hε₀ hε₁.le).isOptimalPolicy_stationary_iff hδ₀.le hδ₁ hV]
  have hgap : pydVetValue δ q ε - pydNewValue δ q ε =
      (1 - δ) * (2 - q) * (1 - ε) / (1 - δ * q * ε) := pydVetValue_sub_pydNewValue δ q ε
  have hgap_nonneg : 0 ≤ pydVetValue δ q ε - pydNewValue δ q ε := by
    rw [hgap]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hden_pos.le
  refine ⟨fun h => ?_, fun hthresh s p ⟨act, w⟩ _ => ?_⟩
  · have hdev := h .goodVeteran false ⟨.defect, true⟩ (by simp [pydDynamicMDP]; linarith)
    simp only [pydDynamicMDP, pydDynamicAct, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
      hsum_single, hsum_ge, V] at hdev
    have hmul : (1 - ε) * (1 - δ) ≤ (1 - ε) * (δ * (pydVetValue δ q ε - pydNewValue δ q ε)) := by
      linarith
    have h1 : 1 - δ ≤ δ * (pydVetValue δ q ε - pydNewValue δ q ε) :=
      le_of_mul_le_mul_left hmul (by linarith)
    rw [hgap, mul_div_assoc', le_div_iff₀ hden_pos] at h1
    nlinarith
  · have hic : 1 - δ ≤ δ * (pydVetValue δ q ε - pydNewValue δ q ε) := by
      rw [hgap, mul_div_assoc', le_div_iff₀ hden_pos]
      have : (1 - δ) * (1 - δ * q * ε) ≤ δ * ((1 - δ) * (2 - q) * (1 - ε)) ↔
          0 ≤ (1 - δ) * (δ * (2 - q - 2 * ε + 2 * q * ε) - 1) := by
        constructor <;> intro hh <;> nlinarith
      rw [this]
      exact mul_nonneg (by linarith) (by linarith)
    have hVnew_nonneg : 0 ≤ pydNewValue δ q ε := by
      have hbell : (1 - δ) * pydNewValue δ q ε =
          (1 - δ) * ((2 * q - 1) * (1 - ε)) +
            δ * (1 - ε) * (pydVetValue δ q ε - pydNewValue δ q ε) := by
        apply mul_left_cancel₀ hden
        have hl : (1 - δ * q * ε) * ((1 - δ) * pydNewValue δ q ε) =
            (1 - δ) * ((1 - δ * q * ε) * pydNewValue δ q ε) := by ring
        have hr : (1 - δ * q * ε) * ((1 - δ) * ((2 * q - 1) * (1 - ε)) +
            δ * (1 - ε) * (pydVetValue δ q ε - pydNewValue δ q ε)) =
            (1 - δ * q * ε) * (1 - δ) * ((2 * q - 1) * (1 - ε)) +
            δ * (1 - ε) * ((1 - δ * q * ε) * pydVetValue δ q ε -
              (1 - δ * q * ε) * pydNewValue δ q ε) := by ring
        rw [hl, hr, hD_vet, hD_new]
        ring
      have hge : (1 - δ) * (2 * q * (1 - ε)) ≤ (1 - δ) * pydNewValue δ q ε := by
        rw [hbell]
        nlinarith [mul_le_mul_of_nonneg_left hic (by linarith : 0 ≤ 1 - ε)]
      have hqeps : 0 ≤ (1 - δ) * (2 * q * (1 - ε)) := by positivity
      exact nonneg_of_mul_nonneg_right (hqeps.trans hge) (by linarith)
    have hbad_le_new : δ * pydNewValue δ q ε ≤ pydNewValue δ q ε := by nlinarith
    have hbad_le_vet : δ * pydNewValue δ q ε ≤ pydVetValue δ q ε := hbad_le_new.trans (by linarith)
    have h1 : (1 - ε) * (1 - δ) ≤ (1 - ε) * (δ * (pydVetValue δ q ε - pydNewValue δ q ε)) :=
      mul_le_mul_of_nonneg_left hic (by linarith)
    have h2 : δ * (δ * pydNewValue δ q ε) ≤ δ * pydNewValue δ q ε :=
      mul_le_mul_of_nonneg_left hbad_le_new hδ₀.le
    have h3 : δ * (δ * pydNewValue δ q ε) ≤ δ * pydVetValue δ q ε :=
      mul_le_mul_of_nonneg_left hbad_le_vet hδ₀.le
    have h4 : δ * ((1 - ε) * (δ * pydNewValue δ q ε)) ≤ δ * ((1 - ε) * pydVetValue δ q ε) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbad_le_vet (by linarith)) hδ₀.le
    have h5 : 0 ≤ (1 - δ) * (1 - ε) := mul_nonneg (by linarith) (by linarith)
    have h6 : 0 ≤ δ * (pydVetValue δ q ε - pydNewValue δ q ε) := mul_nonneg hδ₀.le hgap_nonneg
    have h7 : 0 ≤ δ * ((1 - ε) * (pydVetValue δ q ε - pydNewValue δ q ε)) :=
      mul_nonneg hδ₀.le (mul_nonneg (by linarith) hgap_nonneg)
    cases s with
    | newcomer =>
      cases p <;> cases act <;> cases w <;>
        simp only [pydDynamicMDP, pydDynamicAct, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
          hsum_single, hsum_ge, V] <;> linarith
    | goodVeteran =>
      cases p <;> cases act <;> cases w <;>
        simp only [pydDynamicMDP, pydDynamicAct, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
          hsum_single, hsum_ge, hsum_bg, V] <;> linarith
    | badVeteran =>
      cases p <;> cases act <;> cases w <;>
        simp only [pydDynamicMDP, pydDynamicAct, Bool.false_eq_true, ↓reduceIte, reduceCtorEq,
          hsum_single, V] <;> linarith

/-! ### Stationary newcomer share and Friedman–Resnick optimality (§27.3.1, p. 683) -/

/-- Expected newcomer-transition probability of a stationary `(q, 1 - q)` population of
`(newcomer, goodVeteran)` players under `pydDynamicMDP` and `pydDynamicAct`:
newcomers always intend `C` and slip to `.newcomer` with probability `ε`, whereas good veterans
intend `D` against newcomers (staying `.goodVeteran` with probability `1`) and intend `C` only
against good veterans (slipping with probability `(1 - q) * ε`), giving total surviving-player
newcomer rate `q * ε + (1 - q) ^ 2 * ε`. -/
theorem pydDynamicMDP_nextNewcomerProb {q ε : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1) :
    let M := pydDynamicMDP hq₀ hq₁ hε₀ hε₁
    q * (∑ p : Bool, M.partnerDist p *
        M.nextDist .newcomer p (pydDynamicAct .newcomer p) .newcomer) +
      (1 - q) * (∑ p : Bool, M.partnerDist p *
        M.nextDist .goodVeteran p (pydDynamicAct .goodVeteran p) .newcomer) =
      q * ε + (1 - q) ^ 2 * ε := by
  simp only [pydDynamicMDP, pydDynamicAct, Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte,
    reduceCtorEq]
  ring

/-- Unique stationary newcomer share `q ∈ [0, 1)` solving the transition-consistent balance
equation `q = α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε)` for exogenous arrival rate `α ∈ [0, 1)`
and execution-noise probability `ε ∈ [0, 1)` under `pydDynamicMDP`
([FriedmanResnickSami2007, §27.3.1, p. 683]). -/
noncomputable def stationaryNewcomerShare (α ε : ℝ) : ℝ :=
  let c := (1 - α) * ε
  if c = 0 then α
  else ((1 + c) - Real.sqrt ((1 - c) ^ 2 + 4 * c * (1 - α) * (1 - ε))) / (2 * c)

/-- Existence, bounds, and exact balance for `stationaryNewcomerShare α ε`: for `0 ≤ α < 1` and
`0 ≤ ε < 1`, `q = stationaryNewcomerShare α ε` lies in `[0, 1)`, satisfies the exact
`pydDynamicMDP` stationary newcomer balance `q = α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε)`, and
satisfies `q ≤ α + (1 - α) * ε`. -/
theorem stationaryNewcomerShare_bounds_and_eq {α ε : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) :
    let q := stationaryNewcomerShare α ε
    0 ≤ q ∧ q < 1 ∧
      q = α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε) ∧
      q ≤ α + (1 - α) * ε := by
  dsimp only [stationaryNewcomerShare]
  set c : ℝ := (1 - α) * ε with hc_def
  have hc₀ : 0 ≤ c := mul_nonneg (by linarith) hε₀
  have hc₁ : c < 1 := by nlinarith
  by_cases hc : c = 0
  · rw [ite_eq_left hc]
    have hε0 : ε = 0 := (mul_eq_zero.mp hc).resolve_left (by linarith)
    subst hε0
    refine ⟨hα₀, hα₁, ?_, by linarith⟩
    ring
  · rw [ite_eq_right hc]
    have hc_pos : 0 < c := lt_of_le_of_ne hc₀ (Ne.symm hc)
    set Δ : ℝ := (1 - c) ^ 2 + 4 * c * (1 - α) * (1 - ε)
    have hΔ_eq : Δ = (1 + c) ^ 2 - 4 * c * (α + c) := by
      dsimp only [Δ, c]; ring
    have hΔ_pos : 0 < Δ := by
      have h1 : 0 ≤ (1 - c) ^ 2 := sq_nonneg _
      have h2 : 0 < 4 * c * (1 - α) * (1 - ε) := by positivity
      linarith
    have hsqrt_gt : 1 - c < Real.sqrt Δ := by
      rw [Real.lt_sqrt (by linarith)]
      have h2 : 0 < 4 * c * (1 - α) * (1 - ε) := by positivity
      linarith
    have hsqrt_lt : Real.sqrt Δ < 1 + c := by
      rw [Real.sqrt_lt' (by linarith), hΔ_eq]
      have hpos : 0 < 4 * c * (α + c) := by positivity
      linarith
    set q : ℝ := ((1 + c) - Real.sqrt Δ) / (2 * c)
    have hq₀ : 0 ≤ q := div_nonneg (by linarith) (by positivity)
    have hq₁ : q < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have hq_sq : c * q ^ 2 - (1 + c) * q + (α + c) = 0 := by
      have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
      have h2c : (2 * c : ℝ) ≠ 0 := by positivity
      dsimp only [q]
      field_simp [h2c]
      have hexp :
          (1 + c - Real.sqrt Δ) * (1 + c - Real.sqrt Δ - (1 + c) * 2) + c * 2 ^ 2 * (α + c) =
            Real.sqrt Δ ^ 2 - ((1 + c) ^ 2 - 4 * c * (α + c)) := by ring
      rw [hexp, hsq, hΔ_eq]
      ring
    have hbal : q = α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε) := by
      have hr : α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε) - q =
          c * q ^ 2 - (1 + c) * q + (α + c) := by
        rw [hc_def]; ring
      linarith
    have hle : q ≤ α + (1 - α) * ε := by
      have hprod : 0 ≤ (1 - α) * (q * (1 - q) * ε) :=
        mul_nonneg (by linarith) (mul_nonneg (mul_nonneg hq₀ (by linarith)) hε₀)
      have hdiff : α + (1 - α) * ε - (α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε)) =
          (1 - α) * (q * (1 - q) * ε) := by ring
      linarith
    exact ⟨hq₀, hq₁, hbal, hle⟩

/-- Uniqueness on `(-∞, 1]` of the stationary newcomer share solving `pydDynamicMDP`'s balance
equation: any `q ≤ 1` with `q = α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε)` equals
`stationaryNewcomerShare α ε`. -/
theorem eq_stationaryNewcomerShare_of_balance {α ε q : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α < 1)
    (hε₀ : 0 ≤ ε) (hε₁ : ε < 1) (hq₁ : q ≤ 1)
    (hbal : q = α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε)) :
    q = stationaryNewcomerShare α ε := by
  obtain ⟨hq'₀, hq'₁, hbal', -⟩ := stationaryNewcomerShare_bounds_and_eq hα₀ hα₁ hε₀ hε₁
  set q' := stationaryNewcomerShare α ε
  set c : ℝ := (1 - α) * ε
  have hc₁ : c < 1 := by nlinarith
  have hfac : (q - q') * (c * (q + q') - (1 + c)) = 0 := by
    have h1 : c * q ^ 2 - (1 + c) * q + (α + c) = 0 := by
      have : α + (1 - α) * (q * ε + (1 - q) ^ 2 * ε) - q =
          c * q ^ 2 - (1 + c) * q + (α + c) := by dsimp only [c]; ring
      linarith
    have h2 : c * q' ^ 2 - (1 + c) * q' + (α + c) = 0 := by
      have : α + (1 - α) * (q' * ε + (1 - q') ^ 2 * ε) - q' =
          c * q' ^ 2 - (1 + c) * q' + (α + c) := by dsimp only [c]; ring
      linarith
    have hid : (q - q') * (c * (q + q') - (1 + c)) =
        (c * q ^ 2 - (1 + c) * q + (α + c)) - (c * q' ^ 2 - (1 + c) * q' + (α + c)) := by ring
    rw [hid, h1, h2, sub_self]
  have hneg : c * (q + q') - (1 + c) < 0 := by
    have hc₀ : 0 ≤ c := mul_nonneg (by linarith) hε₀
    nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hneg.ne)

/-- Stationary expected per-pair social welfare under Pay-Your-Dues at newcomer fraction `q` and
execution-noise probability `ε` [FriedmanResnickSami2007, §27.3–27.3.1, pp. 682–683]. -/
@[expose] def pydSocialWelfare (q ε : ℝ) : ℝ :=
  (2 - 2 * q * (1 - q)) * (1 - ε)

/-- A general mixed **1-round stationary anonymous-newcomer norm** at newcomer fraction `q ∈ (0, 1)`
([FriedmanResnickSami2007, §27.3–27.3.1, pp. 682–683]; [FriedmanResnick2001]):
* `wVV ∈ [0, 2]` and `wNN ∈ [0, 2]` are expected per-pair welfares in symmetric `(veteran, veteran)`
  and `(newcomer, newcomer)` encounters;
* `(pCC, pCD, pDC, pDD)` is a probability distribution over `(a_new, a_vet)` stage outcomes in
  `(newcomer, veteran)` encounters (`pCD` is the Pay-Your-Dues outcome where the newcomer cooperates
  and the veteran defects). -/
structure AnonymousNewcomerNorm where
  /-- Expected pair welfare in `(veteran, veteran)` interactions (`≤ 2`). -/
  wVV : ℝ
  /-- Nonnegativity of `(veteran, veteran)` welfare. -/
  wVV_nonneg : 0 ≤ wVV
  /-- Maximum feasible pair welfare `2` in `(veteran, veteran)` interactions. -/
  wVV_le_two : wVV ≤ 2
  /-- Expected pair welfare in `(newcomer, newcomer)` interactions (`≤ 2`). -/
  wNN : ℝ
  /-- Nonnegativity of `(newcomer, newcomer)` welfare. -/
  wNN_nonneg : 0 ≤ wNN
  /-- Maximum feasible pair welfare `2` in `(newcomer, newcomer)` interactions. -/
  wNN_le_two : wNN ≤ 2
  /-- Probability of `(C, C)` in a `(newcomer, veteran)` encounter. -/
  pCC : ℝ
  /-- Probability of `(C, D)` (newcomer cooperates, veteran defects: PYD) in `(newcomer, veteran)`
  encounters. -/
  pCD : ℝ
  /-- Probability of `(D, C)` (newcomer defects, veteran cooperates) in `(newcomer, veteran)`. -/
  pDC : ℝ
  /-- Probability of `(D, D)` in a `(newcomer, veteran)` encounter. -/
  pDD : ℝ
  /-- Nonnegativity of `pCC`. -/
  pCC_nonneg : 0 ≤ pCC
  /-- Nonnegativity of `pCD`. -/
  pCD_nonneg : 0 ≤ pCD
  /-- Nonnegativity of `pDC`. -/
  pDC_nonneg : 0 ≤ pDC
  /-- Nonnegativity of `pDD`. -/
  pDD_nonneg : 0 ≤ pDD
  /-- `(newcomer, veteran)` outcome probabilities sum to `1`. -/
  sum_nv_eq_one : pCC + pCD + pDC + pDD = 1

namespace AnonymousNewcomerNorm

/-- Expected stage payoff of a veteran in a `(newcomer, veteran)` encounter. -/
@[expose] def vetPayoffNV (N : AnonymousNewcomerNorm) : ℝ :=
  N.pCC + 2 * N.pCD - N.pDC

/-- Expected stage payoff of a newcomer in a `(newcomer, veteran)` encounter. -/
@[expose] def newPayoffNV (N : AnonymousNewcomerNorm) : ℝ :=
  N.pCC - N.pCD + 2 * N.pDC

/-- Expected pair welfare in a `(newcomer, veteran)` encounter. -/
@[expose] def welfareNV (N : AnonymousNewcomerNorm) : ℝ :=
  2 * N.pCC + N.pCD + N.pDC

/-- Expected per-round stage payoff of a veteran at newcomer share `q`. -/
@[expose] noncomputable def vetStagePayoff (N : AnonymousNewcomerNorm) (q : ℝ) : ℝ :=
  (1 - q) * (N.wVV / 2) + q * N.vetPayoffNV

/-- Expected per-round stage payoff of a newcomer at newcomer share `q`. -/
@[expose] noncomputable def newStagePayoff (N : AnonymousNewcomerNorm) (q : ℝ) : ℝ :=
  q * (N.wNN / 2) + (1 - q) * N.newPayoffNV

/-- Stationary expected per-pair social welfare at newcomer share `q`. -/
@[expose] def socialWelfare (N : AnonymousNewcomerNorm) (q : ℝ) : ℝ :=
  (1 - q) ^ 2 * N.wVV + q ^ 2 * N.wNN + 2 * q * (1 - q) * N.welfareNV

/-- Whitewashing deterrence condition for a 1-round probation stationary norm at discount factor
`δ` (`V_vet - V_new = (1 - δ) * (u_vet - u_new) ≥ (1 - δ) / δ ↔ 1 / δ ≤ u_vet - u_new`). -/
@[expose] def IsWhitewashIC (N : AnonymousNewcomerNorm) (q δ : ℝ) : Prop :=
  1 / δ ≤ N.vetStagePayoff q - N.newStagePayoff q

/-- Pure Pay-Your-Dues represented as a stationary anonymous-newcomer norm (`wVV = 2`, `wNN = 2`,
`pCD = 1`). -/
@[expose] def purePYD : AnonymousNewcomerNorm where
  wVV := 2
  wVV_nonneg := by norm_num
  wVV_le_two := le_rfl
  wNN := 2
  wNN_nonneg := by norm_num
  wNN_le_two := le_rfl
  pCC := 0
  pCD := 1
  pDC := 0
  pDD := 0
  pCC_nonneg := le_rfl
  pCD_nonneg := zero_le_one
  pDC_nonneg := le_rfl
  pDD_nonneg := le_rfl
  sum_nv_eq_one := by norm_num

/-- Randomized Pay-Your-Dues norm mixing `(C, D)` with probability `r ∈ [0, 1]` and `(C, C)` with
probability `1 - r` on `(newcomer, veteran)` encounters, while sustaining full cooperation `2` on
`(veteran, veteran)` and `(newcomer, newcomer)` encounters. -/
@[expose] def partialPYD {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) : AnonymousNewcomerNorm where
  wVV := 2
  wVV_nonneg := by norm_num
  wVV_le_two := le_rfl
  wNN := 2
  wNN_nonneg := by norm_num
  wNN_le_two := le_rfl
  pCC := 1 - r
  pCD := r
  pDC := 0
  pDD := 0
  pCC_nonneg := by linarith
  pCD_nonneg := hr₀
  pDC_nonneg := le_rfl
  pDD_nonneg := le_rfl
  sum_nv_eq_one := by ring

theorem purePYD_socialWelfare (q : ℝ) :
    purePYD.socialWelfare q = pydSocialWelfare q 0 := by
  simp only [socialWelfare, purePYD, welfareNV, pydSocialWelfare]
  ring

theorem purePYD_isWhitewashIC_iff {q δ : ℝ} (hδ₀ : 0 < δ) :
    purePYD.IsWhitewashIC q δ ↔ 1 ≤ δ * (2 - q) := by
  simp only [IsWhitewashIC, vetStagePayoff, newStagePayoff, vetPayoffNV, newPayoffNV, purePYD,
    div_le_iff₀ hδ₀]
  constructor <;> intro h <;> nlinarith

/-- **Bridge between dynamic `pydDynamicMDP` optimality and 1-round stationary `IsWhitewashIC`**
([FriedmanResnickSami2007, §27.3–27.3.1, pp. 682–683]; [FriedmanResnick2001]):
at zero execution noise (`ε = 0`), `pydDynamicMDP` optimality is equivalent to the continuation
value-gap lower bound `(1 - δ) / δ ≤ pydVetValue δ q 0 - pydNewValue δ q 0` and to
`AnonymousNewcomerNorm.purePYD.IsWhitewashIC q δ`. -/
theorem _root_.Cslib.GameTheory.Reputation.isOptimalPolicy_pydDynamic_zero_iff_isWhitewashIC
    {δ q : ℝ} (hδ₀ : 0 < δ) (hδ₁ : δ < 1) (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    (pydDynamicMDP hq₀ hq₁.le le_rfl zero_le_one).IsOptimalPolicy δ
      (stationaryPolicy pydDynamicAct) ↔
      ((1 - δ) / δ ≤ pydVetValue δ q 0 - pydNewValue δ q 0 ∧ purePYD.IsWhitewashIC q δ) := by
  rw [isOptimalPolicy_pydDynamic_iff hδ₀ hδ₁ hq₀ hq₁ le_rfl zero_lt_one,
    pydVetValue_sub_pydNewValue, purePYD_isWhitewashIC_iff hδ₀, div_le_iff₀ hδ₀]
  have h1 : (1 - δ) * (2 - q) * (1 - 0) / (1 - δ * q * 0) = (1 - δ) * (2 - q) := by ring
  rw [h1]
  constructor
  · intro h
    have h2 : 1 ≤ δ * (2 - q) := by linarith
    refine ⟨?_, h2⟩
    nlinarith
  · rintro ⟨_, h2⟩
    linarith

/-- **Exact Friedman–Resnick welfare-loss identity** ([FriedmanResnickSami2007, §27.3–27.3.1,
pp. 682–683]; [FriedmanResnick2001]): for every stationary anonymous-newcomer norm `N`,
`(2 - q) * (2 - W) - 2 * q * (1 - q) * (u_vet - u_new) =
  2 * (1 - q) ^ 2 * (2 - wVV) + q ^ 2 * (2 - wNN) + 6 * q * (1 - q) * (pDC + pDD)`. -/
theorem welfare_loss_identity (N : AnonymousNewcomerNorm) (q : ℝ) :
    (2 - q) * (2 - N.socialWelfare q) -
        2 * q * (1 - q) * (N.vetStagePayoff q - N.newStagePayoff q) =
      2 * (1 - q) ^ 2 * (2 - N.wVV) + q ^ 2 * (2 - N.wNN) +
        6 * q * (1 - q) * (N.pDC + N.pDD) := by
  have hp : N.pCC = 1 - N.pCD - N.pDC - N.pDD := by linarith [N.sum_nv_eq_one]
  simp only [socialWelfare, vetStagePayoff, newStagePayoff, vetPayoffNV, newPayoffNV, welfareNV, hp]
  ring

private theorem welfare_loss_terms_nonneg (N : AnonymousNewcomerNorm) {q : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) :
    0 ≤ 2 * (1 - q) ^ 2 * (2 - N.wVV) ∧
      0 ≤ q ^ 2 * (2 - N.wNN) ∧
      0 ≤ 6 * q * (1 - q) * (N.pDC + N.pDD) := by
  have hq1q : 0 < q * (1 - q) := mul_pos hq₀ (by linarith)
  exact ⟨by nlinarith [sq_nonneg (1 - q), N.wVV_le_two],
    by nlinarith [sq_nonneg q, N.wNN_le_two],
    by nlinarith [N.pDC_nonneg, N.pDD_nonneg]⟩

/-- **Mixed-norm social-welfare upper bound** ([FriedmanResnickSami2007, §27.3–27.3.1, pp. 682–683];
[FriedmanResnick2001]): every whitewashing-deterrent 1-round stationary anonymous-newcomer norm at
newcomer share `0 < q < 1` and discount factor `0 < δ` satisfies
`N.socialWelfare q ≤ 2 - 2 * q * (1 - q) / ((2 - q) * δ)`. -/
theorem socialWelfare_le_of_isWhitewashIC (N : AnonymousNewcomerNorm) {q δ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hδ₀ : 0 < δ) (hIC : N.IsWhitewashIC q δ) :
    N.socialWelfare q ≤ 2 - 2 * q * (1 - q) / ((2 - q) * δ) := by
  have h2q : 0 < 2 - q := by linarith
  have hq1q : 0 < q * (1 - q) := mul_pos hq₀ (by linarith)
  obtain ⟨h1, h2, h3⟩ := N.welfare_loss_terms_nonneg hq₀ hq₁
  have hid := N.welfare_loss_identity q
  have hloss : 2 * q * (1 - q) * (1 / δ) ≤ (2 - q) * (2 - N.socialWelfare q) := by
    have hmul : 2 * q * (1 - q) * (1 / δ) ≤
        2 * q * (1 - q) * (N.vetStagePayoff q - N.newStagePayoff q) :=
      mul_le_mul_of_nonneg_left hIC (by linarith)
    linarith
  have hdiv : 2 * q * (1 - q) / ((2 - q) * δ) ≤ 2 - N.socialWelfare q := by
    rw [div_le_iff₀ (mul_pos h2q hδ₀)]
    have hrew : 2 * q * (1 - q) * (1 / δ) * δ = 2 * q * (1 - q) := by
      field_simp [hδ₀.ne']
    have hmul := mul_le_mul_of_nonneg_right hloss hδ₀.le
    rw [hrew] at hmul
    nlinarith
  linarith

/-- **Equality characterization of the mixed-norm welfare frontier**: a whitewashing-deterrent norm
achieves the upper bound `2 - 2 * q * (1 - q) / ((2 - q) * δ)` iff `(vet, vet)` and `(new, new)`
achieve full welfare `2`, `(new, vet)` places zero mass on `(D, C)` and `(D, D)` (i.e., randomized
Pay-Your-Dues), and the whitewashing constraint binds tightly. -/
theorem socialWelfare_eq_bound_iff (N : AnonymousNewcomerNorm) {q δ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hδ₀ : 0 < δ) (hIC : N.IsWhitewashIC q δ) :
    N.socialWelfare q = 2 - 2 * q * (1 - q) / ((2 - q) * δ) ↔
      N.wVV = 2 ∧ N.wNN = 2 ∧ N.pDC = 0 ∧ N.pDD = 0 ∧
        N.vetStagePayoff q - N.newStagePayoff q = 1 / δ := by
  have h2q : 0 < 2 - q := by linarith
  have hq1q : 0 < q * (1 - q) := mul_pos hq₀ (by linarith)
  have hid := N.welfare_loss_identity q
  constructor
  · intro heq
    have hloss_eq : (2 - q) * (2 - N.socialWelfare q) = 2 * q * (1 - q) * (1 / δ) := by
      rw [heq]; field_simp [h2q.ne', hδ₀.ne']; ring
    obtain ⟨h1, h2, h3⟩ := N.welfare_loss_terms_nonneg hq₀ hq₁
    have h4 : 0 ≤ 2 * q * (1 - q) * (N.vetStagePayoff q - N.newStagePayoff q - 1 / δ) :=
      mul_nonneg (by linarith) (sub_nonneg.mpr hIC)
    have hsum0 :
        2 * (1 - q) ^ 2 * (2 - N.wVV) + q ^ 2 * (2 - N.wNN) +
          6 * q * (1 - q) * (N.pDC + N.pDD) +
          2 * q * (1 - q) * (N.vetStagePayoff q - N.newStagePayoff q - 1 / δ) = 0 := by
      linarith
    have hz1 : 2 * (1 - q) ^ 2 * (2 - N.wVV) = 0 := by linarith
    have hz2 : q ^ 2 * (2 - N.wNN) = 0 := by linarith
    have hz3 : 6 * q * (1 - q) * (N.pDC + N.pDD) = 0 := by linarith
    have hz4 : 2 * q * (1 - q) * (N.vetStagePayoff q - N.newStagePayoff q - 1 / δ) = 0 := by
      linarith
    have hwVV : N.wVV = 2 := by
      have hpos : 0 < 2 * (1 - q) ^ 2 := by positivity
      linarith [(mul_eq_zero.mp hz1).resolve_left hpos.ne']
    have hwNN : N.wNN = 2 := by
      have hpos : 0 < q ^ 2 := by positivity
      linarith [(mul_eq_zero.mp hz2).resolve_left hpos.ne']
    have hDCDD : N.pDC + N.pDD = 0 :=
      (mul_eq_zero.mp hz3).resolve_left (by nlinarith)
    have hpDC : N.pDC = 0 := by linarith [N.pDC_nonneg, N.pDD_nonneg]
    have hpDD : N.pDD = 0 := by linarith [N.pDC_nonneg, N.pDD_nonneg]
    have hgap : N.vetStagePayoff q - N.newStagePayoff q = 1 / δ := by
      linarith [(mul_eq_zero.mp hz4).resolve_left (by nlinarith)]
    exact ⟨hwVV, hwNN, hpDC, hpDD, hgap⟩
  · rintro ⟨hwVV, hwNN, hpDC, hpDD, hgap⟩
    rw [hwVV, hwNN, hpDC, hpDD, hgap] at hid
    have hloss : (2 - q) * (2 - N.socialWelfare q) = 2 * q * (1 - q) * (1 / δ) := by linarith
    have hdiv : 2 - N.socialWelfare q = 2 * q * (1 - q) / ((2 - q) * δ) := by
      rw [eq_div_iff (mul_pos h2q hδ₀).ne']
      have hmul := congrArg (· * δ) hloss
      have hrew : 2 * q * (1 - q) * (1 / δ) * δ = 2 * q * (1 - q) := by field_simp [hδ₀.ne']
      rw [hrew] at hmul
      linarith
    linarith

/-- Attainability of the mixed-norm welfare frontier: whenever `1 ≤ δ * (2 - q)`, setting
`r = 1 / (δ * (2 - q)) ∈ (0, 1]` in `partialPYD` achieves exact whitewashing IC and exact maximum
social welfare `2 - 2 * q * (1 - q) / ((2 - q) * δ)`. -/
theorem partialPYD_attains_welfare_bound {q δ : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1) (hδ₀ : 0 < δ)
    (hfeas : 1 ≤ δ * (2 - q)) :
    let r : ℝ := 1 / (δ * (2 - q))
    have hr₀ : 0 ≤ r := by positivity
    have hr₁ : r ≤ 1 := (div_le_one (by nlinarith)).mpr hfeas
    (partialPYD hr₀ hr₁).IsWhitewashIC q δ ∧
      (partialPYD hr₀ hr₁).socialWelfare q = 2 - 2 * q * (1 - q) / ((2 - q) * δ) := by
  intro r hr₀ hr₁
  have h2q : 0 < 2 - q := by linarith
  have hgap : (partialPYD hr₀ hr₁).vetStagePayoff q - (partialPYD hr₀ hr₁).newStagePayoff q =
      1 / δ := by
    simp only [partialPYD, vetStagePayoff, newStagePayoff, vetPayoffNV, newPayoffNV, r]
    field_simp [hδ₀.ne', h2q.ne']
    ring
  have hIC : (partialPYD hr₀ hr₁).IsWhitewashIC q δ := hgap.ge
  refine ⟨hIC, ((partialPYD hr₀ hr₁).socialWelfare_eq_bound_iff hq₀ hq₁ hδ₀ hIC).mpr ?_⟩
  exact ⟨rfl, rfl, rfl, rfl, hgap⟩

end AnonymousNewcomerNorm

/-- A **pure deterministic 1-round stationary anonymous-newcomer norm**, prescribing a single pure
stage action pair `(a_new, a_vet)` for `(newcomer, veteran)` encounters and symmetric pure welfares
for `(veteran, veteran)` and `(newcomer, newcomer)` encounters
[FriedmanResnickSami2007, §27.3–27.3.1, pp. 682–683]. -/
structure PureAnonymousNewcomerNorm where
  /-- Pure stage action played in symmetric `(veteran, veteran)` interactions. -/
  actVV : PDAction
  /-- Pure stage action played in symmetric `(newcomer, newcomer)` interactions. -/
  actNN : PDAction
  /-- Pure stage action played by the newcomer against a veteran. -/
  actNew : PDAction
  /-- Pure stage action played by the veteran against a newcomer. -/
  actVet : PDAction
  deriving DecidableEq, Repr

namespace PureAnonymousNewcomerNorm

/-- Pure Pay-Your-Dues norm: `(C, C)` among veterans, `(C, C)` among newcomers, and `(C, D)`
(newcomer cooperates, veteran defects) between newcomer and veteran
[FriedmanResnickSami2007, §27.3, p. 682]. -/
@[expose] def pyd : PureAnonymousNewcomerNorm :=
  ⟨.cooperate, .cooperate, .cooperate, .defect⟩

/-- Embed a pure norm into `AnonymousNewcomerNorm`. -/
@[expose] def toNorm (P : PureAnonymousNewcomerNorm) : AnonymousNewcomerNorm where
  wVV := pdWelfare P.actVV P.actVV
  wVV_nonneg := by cases P.actVV <;> norm_num [pdWelfare, pdPayoff]
  wVV_le_two := pdWelfare_le_two _ _
  wNN := pdWelfare P.actNN P.actNN
  wNN_nonneg := by cases P.actNN <;> norm_num [pdWelfare, pdPayoff]
  wNN_le_two := pdWelfare_le_two _ _
  pCC := if P.actNew = .cooperate ∧ P.actVet = .cooperate then 1 else 0
  pCD := if P.actNew = .cooperate ∧ P.actVet = .defect then 1 else 0
  pDC := if P.actNew = .defect ∧ P.actVet = .cooperate then 1 else 0
  pDD := if P.actNew = .defect ∧ P.actVet = .defect then 1 else 0
  pCC_nonneg := by split_ifs <;> norm_num
  pCD_nonneg := by split_ifs <;> norm_num
  pDC_nonneg := by split_ifs <;> norm_num
  pDD_nonneg := by split_ifs <;> norm_num
  sum_nv_eq_one := by cases P.actNew <;> cases P.actVet <;> norm_num

/-- **Unique social-welfare maximality of pure Pay-Your-Dues** ([FriedmanResnickSami2007,
§27.3–27.3.1, pp. 682–683]; [FriedmanResnick2001]): for any newcomer fraction `0 < q < 1` and
discount factor `0 < δ < 1`, every whitewashing-deterrent pure 1-round stationary norm satisfies
`P.toNorm.socialWelfare q ≤ pydSocialWelfare q 0`, with equality **if and only if** `P = pyd`. -/
theorem socialWelfare_le_pyd_and_eq_iff (P : PureAnonymousNewcomerNorm) {q δ : ℝ}
    (hq₀ : 0 < q) (hq₁ : q < 1) (hδ₀ : 0 < δ) (hδ₁ : δ < 1)
    (hIC : P.toNorm.IsWhitewashIC q δ) :
    P.toNorm.socialWelfare q ≤ pydSocialWelfare q 0 ∧
      (P.toNorm.socialWelfare q = pydSocialWelfare q 0 ↔ P = pyd) := by
  have h1gt : 1 < 1 / δ := (one_lt_div hδ₀).mpr hδ₁
  have hmust_nv : P.actNew = .cooperate ∧ P.actVet = .defect := by
    rcases P with ⟨aVV, aNN, aNew, aVet⟩
    simp only [AnonymousNewcomerNorm.IsWhitewashIC, toNorm,
      AnonymousNewcomerNorm.vetStagePayoff, AnonymousNewcomerNorm.newStagePayoff,
      AnonymousNewcomerNorm.vetPayoffNV, AnonymousNewcomerNorm.newPayoffNV] at hIC
    cases aNew <;> cases aVet
    · cases aVV <;> cases aNN <;>
        simp only [pdWelfare, pdPayoff, ↓reduceIte, and_self, and_false, false_and,
          reduceCtorEq] at hIC <;> nlinarith
    · exact ⟨rfl, rfl⟩
    · cases aVV <;> cases aNN <;>
        simp only [pdWelfare, pdPayoff, ↓reduceIte, and_self, false_and,
          reduceCtorEq] at hIC <;> nlinarith
    · cases aVV <;> cases aNN <;>
        simp only [pdWelfare, pdPayoff, ↓reduceIte, and_self, and_false, false_and,
          reduceCtorEq] at hIC <;> nlinarith
  rcases P with ⟨aVV, aNN, aNew, aVet⟩
  rcases hmust_nv with ⟨rfl, rfl⟩
  have hle : (PureAnonymousNewcomerNorm.mk aVV aNN .cooperate .defect).toNorm.socialWelfare q ≤
      pydSocialWelfare q 0 := by
    cases aVV <;> cases aNN <;>
      simp only [toNorm, AnonymousNewcomerNorm.socialWelfare, AnonymousNewcomerNorm.welfareNV,
        pydSocialWelfare, pdWelfare, pdPayoff, ↓reduceIte, and_self, and_false, false_and,
        reduceCtorEq] <;> nlinarith [sq_pos_of_pos hq₀, sq_pos_of_pos (sub_pos.mpr hq₁)]
  refine ⟨hle, ⟨fun heq => ?_, fun h => by
    rw [h]
    simp only [toNorm, AnonymousNewcomerNorm.socialWelfare, AnonymousNewcomerNorm.welfareNV,
      pydSocialWelfare, pyd, pdWelfare, pdPayoff, ↓reduceIte, and_self, and_false, false_and,
      reduceCtorEq]
    ring⟩⟩
  cases aVV <;> cases aNN <;>
    simp only [toNorm, AnonymousNewcomerNorm.socialWelfare, AnonymousNewcomerNorm.welfareNV,
      pydSocialWelfare, pdWelfare, pdPayoff, ↓reduceIte, and_self, and_false, false_and,
      reduceCtorEq] at heq
  · rfl
  all_goals nlinarith [sq_pos_of_pos hq₀, sq_pos_of_pos (sub_pos.mpr hq₁)]

end PureAnonymousNewcomerNorm

end Cslib.GameTheory.Reputation
