/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.RationalCrypto.NonCooperativeComputation
import CslibFrontier.GameTheory.Bayesian.Mediated
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Correlated Equilibrium Min-Max Bounds and Non-Cooperatively Computable Functions

Concrete finite witnesses exercising `Cslib.GameTheory.PayoffGame.correlatedMinMax` (Claim 8.4)
and `Cslib.GameTheory.RationalCrypto.IsNCC` / `IsKNCC` (Theorem 8.6 and `k-NCC`):

1. **Game of Chicken** (`[[4, 1], [5, 0]]`, [DodisRabin2007], p. 195): exact correlated min-max
   value `correlatedMinMax chicken 0 = 1`, verified on the 50–50 correlated equilibrium
   (tight at `false` with conditional payoff `1 = v_0`, strict at `true` with `5 > 1`).
2. **Concrete NCC utilities and uniform priors**: a concrete family of correctness/exclusivity
   utilities satisfying `CorrectnessExclusivity` and `HighCorrectnessPriority` for uniform priors
   on `Fin n → Bool`, checking:
   - `3`-player majority is `IsNCC`;
   - `2`-player parity is `¬ IsNCC` (via reversibility);
   - `2`-player `OR` (`threshold 2 1`) and `AND` (`threshold 2 2`) are `¬ IsNCC` (via domination and
     Footnote 8);
   - `5`-player majority is `2-NCC` and fails `3-NCC`.
3. **Boundary witnesses**:
   - Constant function `fun _ : BitString 2 => true` violates `EveryInputMatters` (and
     non-constancy), is `IsDominated`, yet IS `IsNCC` under the constant-`true` fallback (showing
     non-constancy / `EveryInputMatters` is genuinely necessary in Theorem 8.6).
   - Single-player (`Fin 1`) parity is `IsReversible`, yet IS `IsNCC` (showing `2 ≤ Fintype.card ι`
     is genuinely necessary in Theorem 8.6).
4. **Mediated and Bayesian `k`-resilience regression checks** (under ordinary `import` in this
   `module` test file):
   - unfolds `ExAnteCoalitionDev.pure`, `ExAnteCoalitionDev.toInterim`,
     `Mediator.exAnteDeviateKernel`, `Mediator.interimDeviateKernel`, `evenParityUniform`, and
     `sum_evenParityUniform_mul`;
   - verifies that strict-all-gain `2`-resilience (`IsInterimKResilientCE 2`,
     `IsExAnteKResilientCE 2`, `IsKResilientBayesianNash 2`) permits self-sacrificing pair
     deviations (where one member strictly gains while the other strictly loses), both in a
     2-player strict pure Nash equilibrium and in `parityElectionGame` on `evenParityUniformCoop`;
   - exhibits a 2-player game where `(false, false)` resists every pure pair deviation yet fails
     both `IsExAnteKResilientCE 2` and `IsKResilientBayesianNash 2` under a 50/50 randomized pair
     deviation (separating randomized from pure pair deviations).
-/

public section

namespace CslibFrontierTests.GameTheory.NonCooperativeComputation

open Cslib.GameTheory
open Cslib.GameTheory.PayoffGame
open Cslib.GameTheory.RationalCrypto

/-! ### 1. Claim 8.4 on the Game of Chicken (`[[4, 1], [5, 0]]`) -/

/-- Symmetric Game of Chicken in payoff form (`false` = Swerve, `true` = Dare):
payoff matrix `[[4, 1], [5, 0]]` for each player. -/
def chickenPayoff (i : Fin 2) (s : Fin 2 → Bool) : ℝ :=
  match s i, s (1 - i) with
  | false, false => 4
  | false, true => 1
  | true, false => 5
  | true, true => 0

def chicken : PayoffGame (Fin 2) (fun _ => Bool) := ⟨chickenPayoff⟩

/-- Player `0`'s correlated min-max value in Chicken is `1` (enforced by player `1` playing
Dare = `true`, and guaranteed to player `0` by playing Swerve = `false`). -/
theorem chicken_correlatedMinMax_zero : chicken.correlatedMinMax 0 = 1 := by
  have hval : Cslib.Probability.IsMinimaxValue
      (fun (s : ∀ j : { j : Fin 2 // j ≠ 0 }, Bool) (a : Bool) =>
        chicken.payoff 0 (insertAction 0 a s)) (1 : ℝ) := by
    refine ⟨⟨Convexity.StdSimplex.single (fun _ => true), fun a => ?_⟩,
      ⟨Convexity.StdSimplex.single false, fun s => ?_⟩⟩
    · simp only [Convexity.StdSimplex.weights_single, Finsupp.single_apply, ite_mul, one_mul,
        zero_mul]
      cases a <;> norm_num [chicken, chickenPayoff, insertAction]
    · simp only [Convexity.StdSimplex.weights_single, Finsupp.single_apply, ite_mul, one_mul,
        zero_mul]
      have h1 : (1 : Fin 2) ≠ 0 := by decide
      cases hs : s ⟨1, h1⟩ <;> norm_num [chicken, chickenPayoff, insertAction, hs]
  exact (chicken.isMinimaxValue_correlatedMinMax 0).unique hval

/-- The 50–50 correlated equilibrium of Chicken on `(Swerve, Dare)` and `(Dare, Swerve)`. -/
noncomputable def chickenHalfCE : Convexity.StdSimplex ℝ (Fin 2 → Bool) :=
  .duple ![false, true] ![true, false] (s := 1 / 2) (t := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)

private theorem chickenHalfCE_sum (f : (Fin 2 → Bool) → ℝ) :
    chickenHalfCE.weights.sum (fun s w => w * f s) =
      1 / 2 * f ![false, true] + 1 / 2 * f ![true, false] := by
  rw [chickenHalfCE, Convexity.StdSimplex.duple,
    Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    Finsupp.sum_single_index (zero_mul _), Finsupp.sum_single_index (zero_mul _)]

theorem chicken_isCorrelatedEquilibrium_half :
    chicken.toCostGame.IsCorrelatedEquilibrium chickenHalfCE := by
  intro i δ
  rw [chickenHalfCE_sum, chickenHalfCE_sum]
  fin_cases i <;> cases hT : δ true <;> cases hF : δ false <;>
    norm_num [chicken, chickenPayoff, PayoffGame.toCostGame_cost, Function.update, hT, hF]

/-- Claim 8.4 verified on Chicken's 50–50 CE: both actions have marginal weight `1 / 2 > 0`,
with conditional payoffs `1 = v_0` at `false` (tight) and `5 > 1 = v_0` at `true`. -/
example :
    marginalWeight chickenHalfCE 0 false = 1 / 2 ∧
      marginalWeight chickenHalfCE 0 true = 1 / 2 ∧
      chicken.condPayoff chickenHalfCE 0 false = 1 ∧
      chicken.correlatedMinMax 0 ≤ chicken.condPayoff chickenHalfCE 0 false ∧
      chicken.correlatedMinMax 0 ≤ chicken.condPayoff chickenHalfCE 0 true ∧
      chicken.condPayoff chickenHalfCE 0 true = 5 := by
  have hmF : marginalWeight chickenHalfCE 0 false = 1 / 2 := by
    have heq : (∑ s : Fin 2 → Bool, if s 0 = false then chickenHalfCE.weights s else 0) =
        chickenHalfCE.weights.sum (fun s w => w * if s 0 = false then (1 : ℝ) else 0) := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    rw [marginalWeight_eq, heq, chickenHalfCE_sum]
    norm_num
  have hmT : marginalWeight chickenHalfCE 0 true = 1 / 2 := by
    have heq : (∑ s : Fin 2 → Bool, if s 0 = true then chickenHalfCE.weights s else 0) =
        chickenHalfCE.weights.sum (fun s w => w * if s 0 = true then (1 : ℝ) else 0) := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    rw [marginalWeight_eq, heq, chickenHalfCE_sum]
    norm_num
  have hcondF : chicken.condPayoff chickenHalfCE 0 false = 1 := by
    have hnum : (∑ s : Fin 2 → Bool,
          if s 0 = false then chickenHalfCE.weights s * chicken.payoff 0 s else 0) =
        chickenHalfCE.weights.sum
          (fun s w => w * if s 0 = false then chicken.payoff 0 s else 0) := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    rw [condPayoff_eq, hnum, chickenHalfCE_sum, hmF]
    norm_num [chicken, chickenPayoff]
  have hcondT : chicken.condPayoff chickenHalfCE 0 true = 5 := by
    have hnum : (∑ s : Fin 2 → Bool,
          if s 0 = true then chickenHalfCE.weights s * chicken.payoff 0 s else 0) =
        chickenHalfCE.weights.sum
          (fun s w => w * if s 0 = true then chicken.payoff 0 s else 0) := by
      rw [Finsupp.sum_fintype _ _ (by simp)]
      refine Finset.sum_congr rfl fun s _ => ?_
      split_ifs <;> ring
    rw [condPayoff_eq, hnum, chickenHalfCE_sum, hmT]
    norm_num [chicken, chickenPayoff]
  exact ⟨hmF, hmT, hcondF,
    chicken.correlatedMinMax_le_condPayoff chicken_isCorrelatedEquilibrium_half 0
      (by rw [hmF]; norm_num),
    chicken.correlatedMinMax_le_condPayoff chicken_isCorrelatedEquilibrium_half 0
      (by rw [hmT]; norm_num),
    hcondT⟩

/-! ### 2. Concrete NCC utilities, Theorem 8.6, and `k-NCC` witnesses -/

/-- Concrete utility family with high correctness reward `M` and unit exclusivity bonus per wrong
opponent: `u i c = (if c i then M else 0) + #{j ≠ i | c j = false}`. -/
def nccUtil (n : ℕ) (M : ℝ) (i : Fin n) (c : Fin n → Bool) : ℝ :=
  (if c i = true then M else 0) +
    ((Finset.univ.filter fun j : Fin n => j ≠ i ∧ c j = false).card : ℝ)

theorem correctnessExclusivity_nccUtil {n : ℕ} {M : ℝ} (hM : (n : ℝ) < M) :
    CorrectnessExclusivity (nccUtil n M) where
  correctness i c c' hc hc' := by
    have hcard : ((Finset.univ.filter fun j : Fin n => j ≠ i ∧ c' j = false).card : ℝ) ≤ n := by
      exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
    have h0 : (0 : ℝ) ≤ ((Finset.univ.filter fun j : Fin n => j ≠ i ∧ c j = false).card : ℝ) :=
      Nat.cast_nonneg _
    simp only [nccUtil, hc, hc', ↓reduceIte, Bool.false_eq_true]
    linarith
  exclusivity i c c' hci hsub h := by
    obtain ⟨j₀, hj₀ne, hj₀c, hj₀c'⟩ := h
    simp only [nccUtil, hci, add_lt_add_iff_left, Nat.cast_lt]
    refine Finset.card_lt_card ⟨?_, ?_⟩
    · intro j hj
      obtain ⟨-, hjne, hjf⟩ := Finset.mem_filter.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjne, ?_⟩
      cases hcj : c j
      · rfl
      · exact absurd (hsub j hjne hcj) (by simp [hjf])
    · intro hle
      have hj0_mem : j₀ ∈ Finset.univ.filter fun j : Fin n => j ≠ i ∧ c j = false :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀ne, hj₀c⟩
      have := (Finset.mem_filter.mp (hle hj0_mem)).2.2
      simp [hj₀c'] at this

/-- Uniform prior on `BitString n`. -/
noncomputable def uniformPrior (n : ℕ) : Cslib.BitString n → ℝ :=
  fun _ => (1 : ℝ) / (2 ^ n : ℝ)

theorem isMixedStrategy_uniformPrior (n : ℕ) : IsMixedStrategy (uniformPrior n) := by
  refine isMixedStrategy_iff.mpr ⟨fun _ => by unfold uniformPrior; positivity, ?_⟩
  simp only [uniformPrior, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_one_div_cancel (by positivity)

theorem uniformPrior_pos (n : ℕ) (t : Cslib.BitString n) : 0 < uniformPrior n t := by
  unfold uniformPrior
  positivity

theorem highCorrectnessPriority_nccUtil {n : ℕ} {M : ℝ} (hM : (n : ℝ) * (2 ^ n : ℝ) < M) :
    HighCorrectnessPriority (nccUtil n M) (uniformPrior n) := by
  intro i c c' c'' _ hc hc' hc''
  have hc'card : ((Finset.univ.filter fun j : Fin n => j ≠ i ∧ c' j = false).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hc''card : ((Finset.univ.filter fun j : Fin n => j ≠ i ∧ c'' j = false).card : ℝ) ≤ n := by
    exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
  have hccard : (0 : ℝ) ≤
      ((Finset.univ.filter fun j : Fin n => j ≠ i ∧ c j = false).card : ℝ) :=
    Nat.cast_nonneg _
  have hpow : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
  have hstep : (n : ℝ) < M / (2 ^ n : ℝ) := (lt_div_iff₀ hpow).mpr hM
  simp only [nccUtil, uniformPrior, hc, hc', hc'', ↓reduceIte, Bool.false_eq_true, zero_add]
  have h1 : (1 - 1 / (2 ^ n : ℝ)) * (M + ((Finset.univ.filter
        fun j : Fin n => j ≠ i ∧ c' j = false).card : ℝ)) +
      1 / (2 ^ n : ℝ) * ((Finset.univ.filter
        fun j : Fin n => j ≠ i ∧ c'' j = false).card : ℝ) ≤
      (1 - 1 / (2 ^ n : ℝ)) * (M + n) + 1 / (2 ^ n : ℝ) * n := by
    have hnonneg : (0 : ℝ) ≤ 1 - 1 / (2 ^ n : ℝ) := by
      have : (1 : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast Nat.one_le_two_pow
      rw [sub_nonneg, div_le_one hpow]
      exact this
    nlinarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) hpow.le]
  have h2 : (1 - 1 / (2 ^ n : ℝ)) * (M + n) + 1 / (2 ^ n : ℝ) * n =
      M + n - M / (2 ^ n : ℝ) := by ring
  linarith

/-- Concrete 3-player majority is `NCC` under `nccUtil 3 100` and `uniformPrior 3`, for any
fallback rule. -/
example (fallback : Fin 3 → Bool → Bool) :
    IsNCC (Cslib.majority 3) (nccUtil 3 100) (uniformPrior 3) fallback :=
  isNCC_majority (m := 1) le_rfl
    (correctnessExclusivity_nccUtil (by norm_num))
    (isMixedStrategy_uniformPrior 3)
    (highCorrectnessPriority_nccUtil (by norm_num))

/-- Concrete 2-player parity is NOT `NCC` (via reversibility). -/
example (fallback : Fin 2 → Bool → Bool) :
    ¬ IsNCC (Cslib.parity 2) (nccUtil 2 100) (uniformPrior 2) fallback :=
  not_isNCC_parity le_rfl (correctnessExclusivity_nccUtil (by norm_num)) (uniformPrior_pos 2)

/-- Concrete 2-player `OR` (`threshold 2 1`) and `AND` (`threshold 2 2`) are NOT `NCC`
(via domination and Footnote 8). -/
example (fallback : Fin 2 → Bool → Bool) :
    ¬ IsNCC (Cslib.threshold 2 1) (nccUtil 2 100) (uniformPrior 2) fallback ∧
      ¬ IsNCC (Cslib.threshold 2 2) (nccUtil 2 100) (uniformPrior 2) fallback :=
  ⟨not_isNCC_or le_rfl (correctnessExclusivity_nccUtil (by norm_num)) (uniformPrior_pos 2),
    not_isNCC_and le_rfl (correctnessExclusivity_nccUtil (by norm_num)) (uniformPrior_pos 2)⟩

/-- Concrete 5-player majority is `2-NCC` and fails `3-NCC` (`isKNCC_majority_iff`). -/
example (fallback : Fin 5 → Bool → Bool) :
    IsKNCC (Cslib.majority 5) 2 (nccUtil 5 500) (uniformPrior 5) fallback ∧
      ¬ IsKNCC (Cslib.majority 5) 3 (nccUtil 5 500) (uniformPrior 5) fallback := by
  have hiff := fun k => isKNCC_majority_iff (m := 2) (k := k) (by omega)
    (fallback := fallback)
    (correctnessExclusivity_nccUtil (M := 500) (by norm_num))
    (isMixedStrategy_uniformPrior 5)
    (highCorrectnessPriority_nccUtil (M := 500) (by norm_num))
  exact ⟨(hiff 2).mpr le_rfl, fun h => by have := (hiff 3).mp h; omega⟩

/-! ### 3. Boundary witnesses for Theorem 8.6 hypotheses -/

/-- Boundary witness 1 (necessity of non-constancy / `EveryInputMatters`): the constant function
`fun _ : BitString 2 => true` is dominated, fails `EveryInputMatters`, and IS `IsNCC` when honest
players use the optimal fallback `fun _ _ => true`. -/
example :
    IsDominated (fun _ : Cslib.BitString 2 => true) ∧
      ¬ EveryInputMatters (fun _ : Cslib.BitString 2 => true) ∧
      IsNCC (fun _ : Cslib.BitString 2 => true) (nccUtil 2 100) (uniformPrior 2)
        (fun _ _ => true) := by
  refine ⟨⟨0, false, true, fun _ _ => rfl⟩, fun h => ?_, ?_⟩
  · obtain ⟨_, _, hne⟩ := h 0
    exact hne rfl
  · intro i dev
    have hD := isMixedStrategy_uniformPrior 2
    rw [payoff_mediatedGame_honest_eq _ _ hD, mediatedGame_payoff]
    let prof := Function.update (honestProfile fun _ _ => true) i dev
    have hle : ∀ t : Cslib.BitString 2,
        nccUtil 2 100 i (fun j =>
          decide ((prof j).interpret (t j) (mediatorReply (fun _ => true) prof t) = true)) ≤
          nccUtil 2 100 i (fun _ => true) := by
      intro t
      have hout : ∀ j, j ≠ i →
          (prof j).interpret (t j) (mediatorReply (fun _ => true) prof t) = true := by
        intro j hj
        simp only [prof]
        rw [Function.update_of_ne hj, mediatorReply_update_honest]
        cases dev.report (t i) <;> rfl
      have hcard0 : (Finset.univ.filter fun j : Fin 2 => j ≠ i ∧
          decide ((prof j).interpret (t j)
            (mediatorReply (fun _ => true) prof t) = true) = false).card = 0 := by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro j _
        rintro ⟨hj, hfalse⟩
        simp [hout j hj] at hfalse
      have hcard_hon :
          (Finset.univ.filter fun j : Fin 2 => j ≠ i ∧ (true : Bool) = false).card = 0 := by
        simp
      simp only [nccUtil, hcard0, hcard_hon, Nat.cast_zero, add_zero]
      split_ifs <;> norm_num
    calc ∑ t : Cslib.BitString 2, uniformPrior 2 t * _
        ≤ ∑ t : Cslib.BitString 2, uniformPrior 2 t * nccUtil 2 100 i (fun _ => true) :=
          Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hle t) (hD.nonneg t)
      _ = nccUtil 2 100 i (fun _ => true) := by
          rw [← Finset.sum_mul, hD.sum_eq_one, one_mul]

/-- Boundary witness 2 (necessity of `2 ≤ Fintype.card ι`): single-player parity (`n = 1`) is
reversible yet IS `IsNCC`, because there is no other player to exclude. -/
example (fallback : Fin 1 → Bool → Bool) :
    IsReversible (Cslib.parity 1) ∧
      IsNCC (Cslib.parity 1) (nccUtil 1 100) (uniformPrior 1) fallback := by
  refine ⟨isReversible_parity le_rfl, fun i dev => ?_⟩
  have hD := isMixedStrategy_uniformPrior 1
  rw [payoff_mediatedGame_honest_eq _ _ hD, mediatedGame_payoff]
  have hle : ∀ t : Cslib.BitString 1,
      nccUtil 1 100 i (fun j =>
        decide ((Function.update (honestProfile fallback) i dev j).interpret (t j)
          (mediatorReply (Cslib.parity 1) (Function.update (honestProfile fallback) i dev) t)
          = Cslib.parity 1 t)) ≤ nccUtil 1 100 i (fun _ => true) := by
    intro t
    have hempty : ∀ c : Fin 1 → Bool,
        (Finset.univ.filter fun j : Fin 1 => j ≠ i ∧ c j = false).card = 0 := fun c => by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro j _ h
      exact h.1 (Subsingleton.elim j i)
    simp only [nccUtil, hempty, Nat.cast_zero, add_zero]
    split_ifs <;> norm_num
  calc ∑ t : Cslib.BitString 1, uniformPrior 1 t * _
      ≤ ∑ t : Cslib.BitString 1, uniformPrior 1 t * nccUtil 1 100 i (fun _ => true) :=
        Finset.sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (hle t) (hD.nonneg t)
    _ = nccUtil 1 100 i (fun _ => true) := by
        rw [← Finset.sum_mul, hD.sum_eq_one, one_mul]

/-! ### 4. Mediated and Bayesian `k`-resilience checks -/

section MediatedChecks

open Cslib.GameTheory.Bayesian Cslib.Probability Cslib.Probability.PMF

/-- Under ordinary `import` in a `module` file, `ExAnteCoalitionDev.pure`,
`ExAnteCoalitionDev.toInterim`, `Mediator.exAnteDeviateKernel`, and
`Mediator.interimDeviateKernel` unfold and evaluate cleanly. -/
example :
    let dev : ExAnteCoalitionDev (fun _ => Unit) (fun _ => Bool) ({0} : Finset (Fin 2)) :=
      ExAnteCoalitionDev.pure (fun _ _ => none) (fun _ _ b => !b)
    (Mediator.ofDist (PMF.pure fun _ : Fin 2 => false)).exAnteDeviateKernel
        {0} dev (fun _ => ()) (fun j => j = 0) = 1 := by
  dsimp only
  simp only [Mediator.exAnteDeviateKernel, Mediator.interimDeviateKernel,
    ExAnteCoalitionDev.toInterim, ExAnteCoalitionDev.pure, Mediator.pureInterimKernel,
    PureExAnteDev.toInterim, Mediator.ofDist, PMF.pure_map, PMF.pure_bind, Bool.not_false,
    PMF.pure_apply]
  have hpat : patchCoalition ({0} : Finset (Fin 2)) (fun _ => true) (fun _ => false) =
      fun j : Fin 2 => decide (j = 0) := by
    ext j
    fin_cases j <;> simp [patchCoalition]
  simp [hpat]

/-- Under ordinary `import` in a `module` file, `evenParityUniform` and `sum_evenParityUniform_mul`
evaluate at both support and non-support profiles. -/
example :
    evenParityUniform (fun _ => false) = 1 / 4 ∧
    evenParityUniform (fun _ => true) = 0 ∧
    (∑ s : Fin 3 → Bool, (evenParityUniform s).toReal * if s 0 then (1 : ℝ) else 0) = 1 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [evenParityUniform, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
      Fintype.sum_prod_type]
    norm_num [funext_iff, Fin.forall_fin_succ]
  · simp only [evenParityUniform, PMF.map_apply, PMF.uniformOfFintype_apply, tsum_fintype,
      Fintype.sum_prod_type]
    norm_num [funext_iff, Fin.forall_fin_succ]
  · rw [sum_evenParityUniform_mul]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool]
    norm_num

private theorem expectedPayoff_pureFalse_med (G : PayoffGame (Fin 2) (fun _ => Bool)) (i : Fin 2) :
    (Game.ofPayoffGame G).expectedPayoff
        (Mediator.ofDist (PMF.pure fun _ : Fin 2 => false)).honestKernel i =
      G.payoff i (fun _ => false) := by
  rw [Game.ofPayoffGame_expectedPayoff, Mediator.ofDist_honestKernel,
    PMF.sum_pure_toReal_mul (Finset.mem_univ _)]

private theorem expectedPayoff_pureFalse_bn (G : PayoffGame (Fin 2) (fun _ => Bool)) (i : Fin 2) :
    (Game.ofPayoffGame G).expectedPayoff
        (behavioralKernel (pureProfileToBehavioral fun _ (_ : Unit) => false)) i =
      G.payoff i (fun _ => false) := by
  rw [show behavioralKernel (pureProfileToBehavioral fun _ (_ : Unit) => false) =
      fun _ => PMF.pure fun _ : Fin 2 => false from
    funext fun t => behavioralKernel_pureProfile (fun _ _ => false) t,
    Game.ofPayoffGame_expectedPayoff, PMF.sum_pure_toReal_mul (Finset.mem_univ _)]

private theorem patchCoalition_univ_fin2
    (f : ∀ _ : (Finset.univ : Finset (Fin 2)), Bool) (s : Fin 2 → Bool) :
    patchCoalition (Finset.univ : Finset (Fin 2)) f s = fun j => f ⟨j, Finset.mem_univ j⟩ := by
  ext j
  simp [patchCoalition]

/-- **Self-sacrificing pair deviations under strict-all-gain `2`-resilience**: in a 2-player game
where `(false, false)` gives `(0, 0)`, `(false, true)` gives `(1, -10)`, `(true, false)` gives
`(-10, 1)`, and `(true, true)` gives `(-9, -9)`, the profile `(false, false)` is a strict pure
Nash equilibrium, a strict-all-gain `2`-resilient interim CE, and a strict-all-gain `2`-resilient
Bayesian Nash equilibrium, even though a self-sacrificing pair deviation `(false, true)` gives
player `0` strictly more (`1 > 0`) while player `1` strictly loses (`-10 < 0`). -/
example :
    let G : PayoffGame (Fin 2) (fun _ => Bool) :=
      { payoff i s :=
          match s 0, s 1 with
          | false, false => 0
          | false, true => if i = 0 then 1 else -10
          | true, false => if i = 0 then -10 else 1
          | true, true => -9 }
    let β : ∀ _ : Fin 2, Unit → PMF Bool := pureProfileToBehavioral fun _ _ => false
    let dev : ExAnteCoalitionDev (fun _ : Fin 2 => Unit) (fun _ => Bool) Finset.univ :=
      ExAnteCoalitionDev.pure (fun _ _ => some ()) (fun _ j _ => decide (j.val = 1))
    let δC : (∀ _ : (Finset.univ : Finset (Fin 2)), Unit) →
        PMF (∀ _ : (Finset.univ : Finset (Fin 2)), Bool) :=
      fun _ => PMF.pure fun j => decide (j.val = 1)
    G.IsStrictPureNash (fun _ => false) ∧
    (Game.ofPayoffGame G).IsInterimKResilientCE 2
      (Mediator.ofDist (PMF.pure fun _ => false)) ∧
    (Game.ofPayoffGame G).IsKResilientBayesianNash 2 β ∧
    (Game.ofPayoffGame G).expectedPayoff
      ((Mediator.ofDist (PMF.pure fun _ => false)).exAnteDeviateKernel Finset.univ dev) 0 = 1 ∧
    (Game.ofPayoffGame G).expectedPayoff (coalitionKernel β Finset.univ δC) 0 = 1 := by
  intro G β dev δC
  have hstrict : G.IsStrictPureNash (fun _ => false) := by
    intro i a hne
    fin_cases i <;> cases a <;> simp_all [G, Function.update]
  have hpair_nonpos (K : (Fin 2 → Unit) → PMF (Fin 2 → Bool)) :
      (Game.ofPayoffGame G).expectedPayoff K 0 + (Game.ofPayoffGame G).expectedPayoff K 1 ≤ 0 := by
    rw [Game.ofPayoffGame_expectedPayoff, Game.ofPayoffGame_expectedPayoff,
      ← Finset.sum_add_distrib]
    refine Finset.sum_nonpos fun s _ => ?_
    rw [← mul_add]
    exact mul_nonpos_of_nonneg_of_nonpos ENNReal.toReal_nonneg
      (by cases h0 : s 0 <;> cases h1 : s 1 <;> simp [G, h0, h1])
  have hpair_refute {K : (Fin 2 → Unit) → PMF (Fin 2 → Bool)}
      (h : ∀ i ∈ (Finset.univ : Finset (Fin 2)), 0 < (Game.ofPayoffGame G).expectedPayoff K i) :
      False :=
    (hpair_nonpos K).not_gt (add_pos (h 0 (Finset.mem_univ _)) (h 1 (Finset.mem_univ _)))
  have hsimp : toStdSimplex (PMF.pure fun _ : Fin 2 => false) =
      Convexity.StdSimplex.single (fun _ : Fin 2 => false) := by
    ext s
    by_cases hs : s = fun _ => false <;> simp [hs, Convexity.StdSimplex.weights_single]
  have hce1 : (Game.ofPayoffGame G).IsInterimKResilientCE 1
      (Mediator.ofDist (PMF.pure fun _ => false)) := by
    rw [Game.ofPayoffGame_isInterimKResilientCE_one_iff, hsimp]
    exact ((PayoffGame.isPureNash_toCostGame_iff G).mpr hstrict.isPureNash).isCorrelatedEquilibrium
  have hbn1 : (Game.ofPayoffGame G).IsKResilientBayesianNash 1 β := by
    rw [Game.isKResilientBayesianNash_one_iff,
      Game.ofPayoffGame_isBayesianNash_pure_iff_isPureNash]
    exact hstrict.isPureNash
  refine ⟨hstrict, fun C hCne hC d hall => ?_, fun C hCne hC d hall => ?_, ?_, ?_⟩
  · have hpos := Finset.card_pos.mpr hCne
    rcases (show C.card = 1 ∨ C.card = 2 by omega) with h1 | h2
    · exact hce1 C hCne (by omega) d hall
    · obtain rfl : C = Finset.univ := Finset.eq_univ_of_card C (by simpa using h2)
      exact hpair_refute fun i hi => by simpa [expectedPayoff_pureFalse_med, G] using hall i hi
  · have hpos := Finset.card_pos.mpr hCne
    rcases (show C.card = 1 ∨ C.card = 2 by omega) with h1 | h2
    · exact hbn1 C hCne (by omega) d hall
    · obtain rfl : C = Finset.univ := Finset.eq_univ_of_card C (by simpa using h2)
      exact hpair_refute fun i hi => by simpa [β, expectedPayoff_pureFalse_bn, G] using hall i hi
  · rw [Game.ofPayoffGame_expectedPayoff, Mediator.exAnteDeviateKernel_pure,
      Mediator.pureExAnteKernel, Mediator.sum_pureInterimKernel_mul]
    simp only [Mediator.ofDist, PureExAnteDev.toInterim]
    rw [PMF.sum_pure_toReal_mul (Finset.mem_univ _), patchCoalition_univ_fin2]
    norm_num [G]
  · rw [Game.ofPayoffGame_expectedPayoff, sum_coalitionKernel_mul,
      show behavioralKernel β = fun _ => PMF.pure fun _ : Fin 2 => false from
        funext fun t => behavioralKernel_pureProfile (fun _ _ => false) t]
    simp only [δC]
    rw [PMF.sum_pure_toReal_mul (Finset.mem_univ _), PMF.sum_pure_toReal_mul (Finset.mem_univ _),
      patchCoalition_univ_fin2]
    norm_num [G]

/-- **Self-sacrificing pair deviation on `parityElectionGame`**: `evenParityUniformCoop` is a
strict-all-gain `2`-resilient ex-ante CE paying `1` to every player, even though when `{0, 1}` both
play `.elect 0 false` player `0` strictly gains (`3 / 2 > 1`) while player `1` sacrifices
(`0 < 1`). -/
example :
    let dev : ExAnteCoalitionDev (fun _ : Fin 3 => Unit) (fun _ => ParityElectionAction) {0, 1} :=
      ExAnteCoalitionDev.pure (fun _ _ => some ()) (fun _ _ _ => .elect 0 false)
    (Game.ofPayoffGame parityElectionGame).IsExAnteKResilientCE 2
      (Mediator.ofDist evenParityUniformCoop) ∧
    (Game.ofPayoffGame parityElectionGame).expectedPayoff
      ((Mediator.ofDist evenParityUniformCoop).exAnteDeviateKernel {0, 1} dev) 0 = 3 / 2 := by
  intro dev
  refine ⟨evenParityUniformCoop_isExAnte2ResilientCE, ?_⟩
  rw [Game.ofPayoffGame_expectedPayoff, Mediator.exAnteDeviateKernel_pure,
    Mediator.pureExAnteKernel, Mediator.sum_pureInterimKernel_mul]
  simp only [Mediator.ofDist, evenParityUniformCoop, PMF.sum_map_mul, sum_evenParityUniform_mul,
    PureExAnteDev.toInterim]
  have hval (a : Fin 3 → Bool) :
      parityElectionGame.payoff 0
          (patchCoalition ({0, 1} : Finset (Fin 3)) (fun _ => .elect 0 false)
            fun j => .coop (a j)) =
        if a 2 = false then (3 : ℝ) else 0 := by
    have hpat : patchCoalition ({0, 1} : Finset (Fin 3))
        (fun _ => ParityElectionAction.elect 0 false)
        (fun j => ParityElectionAction.coop (a j)) =
        fun j : Fin 3 =>
          if j = 2 then ParityElectionAction.coop (a 2)
          else ParityElectionAction.elect 0 false := by
      funext j
      fin_cases j <;> simp [patchCoalition]
    rw [hpat]
    cases a 2
    · have hw : isElectionWinner
          (fun j : Fin 3 => if j = 2 then ParityElectionAction.coop false
            else ParityElectionAction.elect 0 false) 0 = true := by
        rw [isElectionWinner, decide_eq_true_eq]
        exact ⟨2, by decide, fun m hm => by fin_cases m <;> simp_all [ParityElectionAction.bit]⟩
      simp [parityElectionGame, hw]
    · have hw : isElectionWinner
          (fun j : Fin 3 => if j = 2 then ParityElectionAction.coop true
            else ParityElectionAction.elect 0 false) 0 = false := by
        rw [isElectionWinner, decide_eq_false_iff_not]
        rintro ⟨k, hk0, hk⟩
        fin_cases k
        · exact hk0 rfl
        · exact ParityElectionAction.noConfusion (hk 2 (by decide))
        · have h0 := hk 0 (by decide)
          simp [ParityElectionAction.bit] at h0
      have hc : isEvenCoop
          (fun j : Fin 3 => if j = 2 then ParityElectionAction.coop true
            else ParityElectionAction.elect 0 false) = false := by decide
      simp [parityElectionGame, hw, hc]
  simp_rw [hval]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  norm_num

/-- **Randomized vs. pure pair deviations under strict-all-gain `2`-resilience**: in a 2-player
game with payoffs `(0, 0)`, `(2, -1)`, `(-1, 2)`, `(-5, -5)`, no pure pair deviation strictly
improves both players above `(0, 0)`, yet a 50/50 randomized pair deviation mixing `(false, true)`
and `(true, false)` gives expected payoff `(1/2, 1/2) > (0, 0)`, refuting both
`IsExAnteKResilientCE 2` and `IsKResilientBayesianNash 2`. (This separates randomized from pure
pair deviations rather than shared from independent randomness, since independent local
randomization via `ExAnteCoalitionDev.ofLocal` at probability `1 / 12` already strictly improves
both players.) -/
example :
    let H : PayoffGame (Fin 2) (fun _ => Bool) :=
      { payoff i s :=
          match s 0, s 1 with
          | false, false => 0
          | false, true => if i = 0 then 2 else -1
          | true, false => if i = 0 then -1 else 2
          | true, true => -5 }
    let β : ∀ _ : Fin 2, Unit → PMF Bool := pureProfileToBehavioral fun _ _ => false
    (∀ s : Fin 2 → Bool, ¬ (0 < H.payoff 0 s ∧ 0 < H.payoff 1 s)) ∧
    ¬ (Game.ofPayoffGame H).IsExAnteKResilientCE 2
      (Mediator.ofDist (PMF.pure fun _ => false)) ∧
    ¬ (Game.ofPayoffGame H).IsKResilientBayesianNash 2 β := by
  intro H β
  have hmix_pos (i : Fin 2) :
      (0 : ℝ) < ∑ b : Bool, ((PMF.uniformOfFintype Bool) b).toReal *
        H.payoff i (fun j => decide (j = 1) ^^ b) := by
    simp only [Fintype.sum_bool, PMF.uniformOfFintype_apply, Fintype.card_bool,
      Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
    fin_cases i <;> norm_num [H]
  refine ⟨fun s => by cases h0 : s 0 <;> cases h1 : s 1 <;> simp [H, h0, h1], ?_, ?_⟩
  · intro h2
    let dev : ExAnteCoalitionDev (fun _ : Fin 2 => Unit) (fun _ => Bool) Finset.univ :=
      { dist := fun _ =>
          (PMF.uniformOfFintype Bool).map fun b =>
            { report := fun _ => some ()
              switch := fun j _ => decide (j.val = 1) ^^ b } }
    refine h2 Finset.univ Finset.univ_nonempty (by simp) dev fun i _ => ?_
    rw [expectedPayoff_pureFalse_med]
    have hkern :
        (Mediator.ofDist (PMF.pure fun _ : Fin 2 => false)).exAnteDeviateKernel Finset.univ dev =
          fun t => (PMF.uniformOfFintype Bool).bind fun b =>
            (Mediator.ofDist (PMF.pure fun _ : Fin 2 => false)).pureExAnteKernel Finset.univ
              ⟨fun _ => some (), fun j _ => decide (j.val = 1) ^^ b⟩ t := by
      funext t
      rw [Mediator.exAnteDeviateKernel_eq_bind]
      simp only [dev, PMF.bind_map, Function.comp_def]
    rw [hkern, Game.expectedPayoff_bind]
    have hterm (b : Bool) :
        (Game.ofPayoffGame H).expectedPayoff
            ((Mediator.ofDist (PMF.pure fun _ : Fin 2 => false)).pureExAnteKernel Finset.univ
              ⟨fun _ => some (), fun j _ => decide (j.val = 1) ^^ b⟩) i =
          H.payoff i (fun j => decide (j = 1) ^^ b) := by
      rw [Game.ofPayoffGame_expectedPayoff, Mediator.pureExAnteKernel,
        Mediator.sum_pureInterimKernel_mul]
      simp only [Mediator.ofDist, PureExAnteDev.toInterim]
      rw [PMF.sum_pure_toReal_mul (Finset.mem_univ _), patchCoalition_univ_fin2]
    simpa only [H, hterm] using hmix_pos i
  · intro h2
    let δC : (∀ _ : (Finset.univ : Finset (Fin 2)), Unit) →
        PMF (∀ _ : (Finset.univ : Finset (Fin 2)), Bool) :=
      fun _ => (PMF.uniformOfFintype Bool).map fun b j => decide (j.val = 1) ^^ b
    refine h2 Finset.univ Finset.univ_nonempty (by simp) δC fun i _ => ?_
    rw [expectedPayoff_pureFalse_bn, Game.ofPayoffGame_expectedPayoff, sum_coalitionKernel_mul,
      show behavioralKernel β = fun _ => PMF.pure fun _ : Fin 2 => false from
        funext fun t => behavioralKernel_pureProfile (fun _ _ => false) t]
    simp only [δC, PMF.sum_map_mul]
    have hterm (b : Bool) :
        ∑ s : Fin 2 → Bool, ((PMF.pure fun _ : Fin 2 => false) s).toReal *
            H.payoff i (patchCoalition Finset.univ (fun j => decide (j.val = 1) ^^ b) s) =
          H.payoff i (fun j => decide (j = 1) ^^ b) := by
      rw [PMF.sum_pure_toReal_mul (Finset.mem_univ _), patchCoalition_univ_fin2]
    simpa only [H, hterm] using hmix_pos i

end MediatedChecks

end CslibFrontierTests.GameTheory.NonCooperativeComputation
