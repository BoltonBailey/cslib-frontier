/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Mixture
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Event

/-!
# Exact, support-constant, event-measure, and failure evaluations for games

Security proofs and concrete refutations repeatedly reduce `Game.succProbability`,
`Game.failProbability`, and `Game.advantage` to exact `ℝ≥0∞` acceptance probabilities, deterministic
`PMF.pure` outcomes, constant-probability second-stage `PMF.bind` games, `PMF.toOuterMeasure` event
probabilities, or complementary failure-probability bounds.

This module packages those exact and event-measure evaluations directly on `Game`, avoiding
repeated `ENNReal.toNNReal_coe` / `PMF.apply_ne_top` / `PMF.bind_eq_pure_of_forall_mem_support` /
`PMF.toOuterMeasure_apply_singleton` / `PMF.toOuterMeasure_map_apply` boilerplate.

## Main results

* `Cslib.Crypto.Game.succProbability_eq_iff_apply_true_eq`: exact equivalence between `ℝ≥0`
  `succProbability` equality and `ℝ≥0∞` acceptance probability equality.
* `Cslib.Crypto.Game.succProbability_eq_one_iff`,
  `Cslib.Crypto.Game.succProbability_eq_zero_iff`,
  `Cslib.Crypto.Game.succProbability_pure_true`,
  `Cslib.Crypto.Game.succProbability_pure_false`: `succProbability` equals `1` (resp. `0`) iff
  the game is `PMF.pure true` (resp. `PMF.pure false`), and the matching evaluation equations.
* `Cslib.Crypto.Game.advantage_eq_zero_iff`: two Boolean games have advantage `0` iff they are
  equal distributions.
* `Cslib.Crypto.Game.succProbability_bind_eq_of_support`: a second-stage game with constant
  `succProbability` across `μ.support` preserves that value under `PMF.bind`.
* `Cslib.Crypto.Game.succProbability_map_eq_toOuterMeasure`,
  `Cslib.Crypto.Game.succProbability_map_le_iff_toOuterMeasure_le`: `succProbability` of a Boolean
  predicate mapped along `μ` equals the `toOuterMeasure` probability of `{a | f a = true}`.
* `Cslib.Crypto.Game.failProbability_le_iff_apply_false_le`,
  `Cslib.Crypto.Game.one_sub_le_succProbability_of_failProbability_le`,
  `Cslib.Crypto.Game.succProbability_le_of_toOuterMeasure_true_le`,
  `Cslib.Crypto.Game.succProbability_eq_one_of_toOuterMeasure_false_zero`: `ℝ≥0∞` characterization
  of `failProbability` upper bounds, complementary `1 - c` lower bounds on `succProbability`, and
  `toOuterMeasure` upper-bound / exact-`1` rules for `succProbability`.
* `Cslib.Crypto.Game.advantage_pure_of_ne`: distinguishing distinct deterministic outcomes
  `PMF.pure b₁` and `PMF.pure b₂` (`b₁ ≠ b₂`) has exact advantage `1`.
-/

public section

namespace Cslib.Crypto.Game

open Probability
open scoped ENNReal NNReal

/-- Exact equality `g.succProbability = c` in `ℝ≥0` is equivalent to `g true = c` in `ℝ≥0∞`. -/
theorem succProbability_eq_iff_apply_true_eq {g : Game} {c : ℝ≥0} :
    g.succProbability = c ↔ g true = (c : ℝ≥0∞) := by
  rw [← ENNReal.coe_inj, coe_succProbability_ennreal]

/-- A game succeeds with probability `1` iff it equals `PMF.pure true`. -/
theorem succProbability_eq_one_iff {g : Game} :
    g.succProbability = 1 ↔ g = PMF.pure true := by
  rw [succProbability_eq_iff_apply_true_eq, ENNReal.coe_one]
  exact ⟨fun h => Probability.PMF.ext_bool (by simpa using h), fun h => by simp [h]⟩

/-- A game succeeds with probability `0` iff it equals `PMF.pure false`. -/
theorem succProbability_eq_zero_iff {g : Game} :
    g.succProbability = 0 ↔ g = PMF.pure false := by
  rw [succProbability_eq_iff_apply_true_eq, ENNReal.coe_zero]
  exact ⟨fun h => Probability.PMF.ext_bool (by simpa using h), fun h => by simp [h]⟩

/-- The deterministic game `PMF.pure true` succeeds with probability `1`. -/
theorem succProbability_pure_true : succProbability (PMF.pure true) = 1 :=
  succProbability_eq_one_iff.mpr rfl

/-- The deterministic game `PMF.pure false` succeeds with probability `0`. -/
theorem succProbability_pure_false : succProbability (PMF.pure false) = 0 :=
  succProbability_eq_zero_iff.mpr rfl

/-- Two Boolean games have distinguishing advantage `0` iff they are equal distributions. -/
theorem advantage_eq_zero_iff {g₁ g₂ : Game} :
    advantage g₁ g₂ = 0 ↔ g₁ = g₂ := by
  refine ⟨fun h => ?_, fun h => h ▸ advantage_self g₁⟩
  have hsucc : succProbability g₁ = succProbability g₂ := nnDist_eq_zero.mp h
  exact Probability.PMF.ext_bool (by
    rw [← coe_succProbability_ennreal, ← coe_succProbability_ennreal, hsucc])

/-- If every supported second-stage game `f a` has the same `Game.succProbability = c`, then
`μ.bind f` has `Game.succProbability = c`. -/
theorem succProbability_bind_eq_of_support {α : Type*} (μ : PMF α) {f : α → Game} {c : ℝ≥0}
    (h : ∀ a ∈ μ.support, succProbability (f a) = c) :
    succProbability (μ.bind f) = c :=
  le_antisymm (succProbability_bind_le_of_support μ f fun a ha => (h a ha).le)
    (le_succProbability_bind_of_support μ f fun a ha => (h a ha).ge)

/-- The success probability of mapping a Boolean predicate `f` along `μ` is the `toOuterMeasure`
probability of `{a | f a = true}`. -/
theorem succProbability_map_eq_toOuterMeasure {α : Type*} (μ : PMF α) (f : α → Bool) :
    succProbability (μ.map f) = (μ.toOuterMeasure {a | f a = true}).toNNReal := by
  rw [succProbability, ← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

/-- Bounding `succProbability (μ.map f) ≤ c` in `ℝ≥0` is equivalent to bounding
`μ.toOuterMeasure {a | f a = true} ≤ c` in `ℝ≥0∞`. -/
theorem succProbability_map_le_iff_toOuterMeasure_le {α : Type*} {μ : PMF α} {f : α → Bool}
    {c : ℝ≥0} :
    succProbability (μ.map f) ≤ c ↔ μ.toOuterMeasure {a | f a = true} ≤ (c : ℝ≥0∞) := by
  rw [← ENNReal.coe_le_coe, succProbability_map_eq_toOuterMeasure,
    ENNReal.coe_toNNReal (Probability.PMF.toOuterMeasure_ne_top _ _)]

/-- Bounding `g.failProbability ≤ c` in `ℝ≥0` is equivalent to bounding `g false ≤ c` in `ℝ≥0∞`. -/
theorem failProbability_le_iff_apply_false_le {g : Game} {c : ℝ≥0} :
    g.failProbability ≤ c ↔ g false ≤ (c : ℝ≥0∞) := by
  rw [← ENNReal.coe_le_coe, failProbability, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]

/-- If `g.failProbability ≤ c`, then `1 - c ≤ g.succProbability`. -/
theorem one_sub_le_succProbability_of_failProbability_le {g : Game} {c : ℝ≥0}
    (h : g.failProbability ≤ c) :
    1 - c ≤ g.succProbability :=
  tsub_le_iff_right.mpr ((succProbability_add_failProbability g).symm.le.trans
    (add_le_add le_rfl h))

/-- If `g.toOuterMeasure {true} ≤ c`, then `g.succProbability ≤ c`. -/
theorem succProbability_le_of_toOuterMeasure_true_le {g : Game} {c : ℝ≥0}
    (h : g.toOuterMeasure {true} ≤ (c : ℝ≥0∞)) : g.succProbability ≤ c := by
  rw [← ENNReal.coe_le_coe, coe_succProbability_ennreal, ← PMF.toOuterMeasure_apply_singleton]
  exact h

/-- If `g.toOuterMeasure {false} ≤ 0`, then `g.succProbability = 1`. -/
theorem succProbability_eq_one_of_toOuterMeasure_false_zero {g : Game}
    (h : g.toOuterMeasure {false} ≤ 0) : g.succProbability = 1 := by
  rw [PMF.toOuterMeasure_apply_singleton] at h
  have hfail : g.failProbability ≤ 0 := failProbability_le_iff_apply_false_le.mpr h
  exact le_antisymm (succProbability_le_one g)
    (by simpa only [tsub_zero] using one_sub_le_succProbability_of_failProbability_le hfail)

/-- Distinguishing distinct deterministic outcomes `PMF.pure b₁` and `PMF.pure b₂` (`b₁ ≠ b₂`)
has exact advantage `1`. -/
theorem advantage_pure_of_ne {b₁ b₂ : Bool} (h : b₁ ≠ b₂) :
    advantage (PMF.pure b₁) (PMF.pure b₂) = 1 := by
  cases b₁ <;> cases b₂
  · exact absurd rfl h
  · rw [advantage_pure_false_left, succProbability_eq_one_iff.mpr rfl]
  · rw [advantage_pure_false, succProbability_eq_one_iff.mpr rfl]
  · exact absurd rfl h

end Cslib.Crypto.Game
