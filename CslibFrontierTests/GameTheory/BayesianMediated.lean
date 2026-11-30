/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

public import CslibFrontier.GameTheory.Bayesian.Mediated
import CslibFrontier.Probability.PMF.Expect
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for Finite Bayesian Games and Mediated Correlated Equilibria

Concrete nonvacuous witnesses exercising `CslibFrontier.GameTheory.Bayesian.Basic` and
`CslibFrontier.GameTheory.Bayesian.Mediated`:

1. **Correlated-prior Bayesian coordination game with interdependent values**: two players draw
   perfectly correlated Boolean types `t 0 = t 1` uniformly from `{false, true}` and both receive
   payoff `1` iff both match the shared type (`a 0 = t 0 ∧ a 1 = t 1`). Verifies:
   - truth-matching (`fun _ ti => ti`) is a `2`-resilient (hence `1`-resilient) Bayesian Nash
     equilibrium with expected payoff `1`;
   - constant `false` fails `IsBayesianNash`;
   - `Game.exists_isBayesianNash` produces a behavioral equilibrium.
2. **`2`-resilient ex-ante vs. interim CE separation** ([DodisRabin2007], Section 8.4.1, p. 192):
   - In `parityAntiCoordGame`, `evenParityUniform` is a `2`-resilient ex-ante CE with payoff
     `3 / 2`, while no `2`-resilient interim CE exists.
   - In `safeParityAntiCoordGame`, all-`none` is a `2`-resilient interim CE (payoff `0`), every
     `2`-resilient interim CE gives payoff `0`, and `evenParityUniform` lifted by `some` is a
     `2`-resilient ex-ante CE giving payoff `3 / 2 > 0` to every player.
-/

public section

namespace CslibFrontierTests.GameTheory.BayesianMediated

open Cslib.GameTheory Cslib.GameTheory.Bayesian Cslib.Probability

/-! ### 1. Correlated-prior interdependent-value Bayesian coordination game -/

/-- Two players with perfectly correlated uniform Boolean types `t 0 = t 1`, each receiving `1`
iff both players match the shared type. -/
noncomputable def correlatedCoordGame : Game (Fin 2) (fun _ => Bool) (fun _ => Bool) where
  prior := (PMF.uniformOfFintype Bool).map fun b _ => b
  payoff _ t s := if s 0 = t 0 ∧ s 1 = t 1 then 1 else 0

private theorem sum_correlatedCoordPrior (g : (Fin 2 → Bool) → ℝ) :
    ∑ t : Fin 2 → Bool, (correlatedCoordGame.prior t).toReal * g t =
      (1 / 2 : ℝ) * (g (fun _ => false) + g (fun _ => true)) := by
  dsimp only [correlatedCoordGame]
  rw [PMF.sum_map_mul, Fintype.sum_bool]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    Fintype.card_bool]
  ring

/-- Truth-matching is a `2`-resilient Bayesian Nash equilibrium of `correlatedCoordGame` with
expected payoff `1`. -/
theorem honest_isKResilientBayesianNash_correlatedCoordGame :
    correlatedCoordGame.IsKResilientBayesianNash 2
        (pureProfileToBehavioral fun _ b => b) ∧
      ∀ i : Fin 2, correlatedCoordGame.expectedPayoff
        (behavioralKernel (pureProfileToBehavioral fun _ b => b)) i = 1 := by
  have hhonest (i : Fin 2) :
      correlatedCoordGame.expectedPayoff
        (behavioralKernel (pureProfileToBehavioral fun _ b => b)) i = 1 := by
    rw [Game.expectedPayoff_eq, sum_correlatedCoordPrior]
    simp only [behavioralKernel_pureProfile, PMF.sum_pure_toReal_mul (Finset.mem_univ _),
      correlatedCoordGame]
    norm_num
  refine ⟨fun C _ δC i _ => ?_, hhonest⟩
  rw [hhonest i, Game.expectedPayoff_eq, sum_correlatedCoordPrior]
  have hle (b : Bool) :
      ∑ s : Fin 2 → Bool,
          (coalitionKernel (pureProfileToBehavioral fun _ x => x) C δC (fun _ => b) s).toReal *
            correlatedCoordGame.payoff i (fun _ => b) s ≤ 1 :=
    PMF.sum_mul_le _ _ 1 fun s => by
      simp only [correlatedCoordGame]; split_ifs <;> norm_num
  linarith [hle false, hle true]

/-- Constant `false` is NOT a Bayesian Nash equilibrium of `correlatedCoordGame` when the other
player matches its type: matching `true` strictly improves player `0` from `1 / 2` to `1`. -/
theorem not_isBayesianNash_constFalse_correlatedCoordGame :
    ¬ correlatedCoordGame.IsBayesianNash
        (pureProfileToBehavioral fun i b => if i = 0 then false else b) := by
  intro hbn
  have h0 := hbn 0 (fun b => PMF.pure b)
  have hupd : Function.update (pureProfileToBehavioral fun (i : Fin 2) (b : Bool) =>
        if i = 0 then false else b) 0 (fun b => PMF.pure b) =
      pureProfileToBehavioral fun _ b => b := by
    funext i b
    fin_cases i <;> rfl
  rw [hupd, honest_isKResilientBayesianNash_correlatedCoordGame.2 0] at h0
  rw [Game.expectedPayoff_eq, sum_correlatedCoordPrior] at h0
  simp only [behavioralKernel_pureProfile, PMF.sum_pure_toReal_mul (Finset.mem_univ _),
    correlatedCoordGame] at h0
  norm_num at h0

/-- Existence of a behavioral Bayesian Nash equilibrium via Harsanyi's theorem. -/
theorem exists_isBayesianNash_correlatedCoordGame :
    ∃ β : Fin 2 → Bool → PMF Bool, correlatedCoordGame.IsBayesianNash β :=
  correlatedCoordGame.exists_isBayesianNash

/-! ### 2. `2`-resilient ex-ante vs. interim CE separation witnesses -/

/-- Positive and negative `2`-resilient separation in `parityAntiCoordGame`. -/
theorem parityAntiCoord_separation_witness :
    (Game.ofPayoffGame parityAntiCoordGame).IsExAnteKResilientCE 2
        (Mediator.ofDist evenParityUniform) ∧
      (∀ i : Fin 3, (Game.ofPayoffGame parityAntiCoordGame).expectedPayoff
        (Mediator.ofDist evenParityUniform).honestKernel i = 3 / 2) ∧
      ¬ ∃ f : Mediator (Fin 3) (fun _ => Unit) (fun _ => Bool),
        (Game.ofPayoffGame parityAntiCoordGame).IsInterimKResilientCE 2 f :=
  ⟨evenParityUniform_isExAnte2ResilientCE,
    expectedPayoff_evenParityUniform_parityAntiCoordGame,
    not_exists_isInterim2ResilientCE_parityAntiCoordGame⟩

/-- Strict Pareto dominance (`3 / 2 > 0` for all 3 players) of a `2`-resilient ex-ante CE over
every `2`-resilient interim CE in `safeParityAntiCoordGame`. -/
theorem safeParityAntiCoord_strict_dominance_witness :
    (∃ f : Mediator (Fin 3) (fun _ => Unit) (fun _ => Option Bool),
        (Game.ofPayoffGame safeParityAntiCoordGame).IsInterimKResilientCE 2 f) ∧
      ∀ f : Mediator (Fin 3) (fun _ => Unit) (fun _ => Option Bool),
        (Game.ofPayoffGame safeParityAntiCoordGame).IsInterimKResilientCE 2 f →
        ∀ i : Fin 3,
          (Game.ofPayoffGame safeParityAntiCoordGame).expectedPayoff f.honestKernel i <
            (Game.ofPayoffGame safeParityAntiCoordGame).expectedPayoff
              (Mediator.ofDist (evenParityUniform.map fun a j => some (a j))).honestKernel i := by
  refine ⟨⟨Mediator.ofDist (PMF.pure fun _ => none),
      none_isInterim2ResilientCE_safeParityAntiCoordGame⟩,
    fun f hf i => ?_⟩
  rw [expectedPayoff_eq_zero_of_isInterim2ResilientCE_safeParityAntiCoordGame hf i,
    evenParityUniformSome_isExAnte2ResilientCE_safeParityAntiCoordGame.2 i]
  norm_num

end CslibFrontierTests.GameTheory.BayesianMediated
