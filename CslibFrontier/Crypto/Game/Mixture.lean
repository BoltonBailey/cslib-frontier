/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game

/-!
# Expected advantage of two-stage games

`Game.advantage_bind_le` and `Game.advantage_bind_le_of_support` bound the advantage between two
games with a common first stage by a uniform bound on the advantages of the second stages. This
module gives the bound by the expectation of these advantages over the first stage, as an extended
non-negative real, the resulting step of a hybrid argument for two-stage games whose first
stages differ as well, and a pointwise lower-bound transfer for bound games.

## Main results

* `Cslib.Crypto.Game.coe_advantage_bind_le_tsum`: the advantage between two games with a common
  first stage is at most the expected advantage of the second stages.
* `Cslib.Crypto.Game.advantage_bind_uniformOfFintype_le_avg`: uniform-draw specialization of
  `coe_advantage_bind_le_tsum` in `ℝ≥0`.
* `Cslib.Crypto.Game.coe_advantage_bind_bind_le`: replacing both stages costs at most the advantage
  of replacing the first stage plus the expected advantage of replacing the second.
* `Cslib.Crypto.Game.le_succProbability_bind_of_support`,
  `Cslib.Crypto.Game.succProbability_bind_le_of_support`: pointwise lower and upper bounds on every
  supported second-stage game transfer to the bound game.
* `Cslib.Crypto.Game.negligible_advantage_bind`: averaging over a fixed finite distribution
  preserves negligible distinguishing advantage across supported branches.
* `Cslib.Crypto.Game.half_le_toOuterMeasure_advantage`: Markov averaging — joint advantage `≥ δ`
  implies conditional advantage `≥ δ / 2` on an event of probability at least `δ / 2`.
-/

public section

namespace Cslib.Crypto.Game

open scoped ENNReal NNReal

/-- The acceptance probability of a game exceeds that of another game by at most their
advantage. -/
private theorem apply_true_le_add_advantage (game1 game2 : Game) :
    game1 true ≤ game2 true + (advantage game1 game2 : ℝ≥0∞) := by
  have h : game1.succProbability ≤ game2.succProbability + advantage game1 game2 := by
    rw [advantage, NNReal.nnDist_eq]
    exact tsub_le_iff_left.mp (le_max_left _ _)
  calc game1 true = (game1.succProbability : ℝ≥0∞) :=
        (ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)).symm
    _ ≤ ((game2.succProbability + advantage game1 game2 : ℝ≥0) : ℝ≥0∞) :=
        ENNReal.coe_le_coe.mpr h
    _ = game2 true + (advantage game1 game2 : ℝ≥0∞) := by
        rw [ENNReal.coe_add, ENNReal.coe_toNNReal (PMF.apply_ne_top _ _)]

/-- **Expected advantage.** The advantage between two games with a common first stage `d` is at
most the expectation over `d` of the advantage between the second stages. -/
theorem coe_advantage_bind_le_tsum {α : Type*} (d : PMF α) (game1 game2 : α → Game) :
    (advantage (d.bind game1) (d.bind game2) : ℝ≥0∞) ≤
      ∑' a, d a * (advantage (game1 a) (game2 a) : ℝ≥0∞) := by
  have key (g1 g2 : α → Game) : (d.bind g1) true ≤
      (d.bind g2) true + ∑' a, d a * (advantage (g1 a) (g2 a) : ℝ≥0∞) := by
    simp only [PMF.bind_apply, ← tsum_add]
    exact tsum_le_tsum fun a =>
      (mul_le_mul' le_rfl (apply_true_le_add_advantage _ _)).trans_eq (mul_add _ _ _)
  have hle (a : α) : d a * (advantage (game1 a) (game2 a) : ℝ≥0∞) ≤ d a :=
    calc d a * (advantage (game1 a) (game2 a) : ℝ≥0∞) ≤ d a * 1 := by
          gcongr
          exact ENNReal.coe_le_one_iff.mpr (advantage_le_one _ _)
      _ = d a := mul_one _
  have hB : ∑' a, d a * (advantage (game1 a) (game2 a) : ℝ≥0∞) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top ((tsum_le_tsum hle).trans_eq d.tsum_coe)
  have h21 : (d.bind game2) true ≤
      (d.bind game1) true + ∑' a, d a * (advantage (game1 a) (game2 a) : ℝ≥0∞) :=
    (key game2 game1).trans_eq (congrArg _ (tsum_congr fun a => by rw [advantage_comm]))
  have h := ENNReal.ofReal_le_ofReal (advantage_le_of_apply_le hB (key game1 game2) h21)
  rwa [ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_toReal hB] at h

/-- Averaging bound for `advantage` over a uniform finite draw: the distinguishing advantage
between `(PMF.uniformOfFintype α).bind f` and `(PMF.uniformOfFintype α).bind g` is at most the
average of the pointwise advantages `advantage (f a) (g a)` (specializing
`coe_advantage_bind_le_tsum`). -/
theorem advantage_bind_uniformOfFintype_le_avg {α : Type*} [Fintype α] [Nonempty α]
    (f g : α → Game) :
    advantage ((Probability.PMF.uniformOfFintype α).bind f)
        ((Probability.PMF.uniformOfFintype α).bind g) ≤
      (∑ a : α, advantage (f a) (g a)) / Fintype.card α := by
  rw [← ENNReal.coe_le_coe]
  refine (coe_advantage_bind_le_tsum (Probability.PMF.uniformOfFintype α) f g).trans_eq ?_
  rw [tsum_fintype, ENNReal.coe_div (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), div_eq_mul_inv,
    mul_comm]
  push_cast
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [Probability.PMF.uniformOfFintype_apply]

/-- **One step of a hybrid argument for two-stage games.** Replacing the first stage `p` by `q` and
the second stage `game1` by `game2` costs at most the advantage of replacing the first stage in
front of `game1`, plus the expectation over `q` of the advantage between the second stages. -/
theorem coe_advantage_bind_bind_le {α : Type*} (p q : PMF α) (game1 game2 : α → Game) :
    (advantage (p.bind game1) (q.bind game2) : ℝ≥0∞) ≤
      advantage (p.bind game1) (q.bind game1) +
        ∑' a, q a * (advantage (game1 a) (game2 a) : ℝ≥0∞) := by
  refine (ENNReal.coe_le_coe.mpr (advantage_triangle _ (q.bind game1) _)).trans ?_
  rw [ENNReal.coe_add]
  exact add_le_add le_rfl (coe_advantage_bind_le_tsum q game1 game2)

/-- A lower bound on the success probability of a game at every supported parameter gives a lower
bound on the success probability of the bound game. -/
theorem le_succProbability_bind_of_support {P : Type*} (setup : PMF P) (step : P → Game)
    {c : ℝ≥0} (h : ∀ p ∈ setup.support, c ≤ succProbability (step p)) :
    c ≤ succProbability (setup.bind step) := by
  have hle := advantage_bind_le_of_support setup (fun _ => PMF.pure true) step (ε := 1 - c)
    fun p hp => by
      rw [advantage_pure_true_left, failProbability_eq]
      exact tsub_le_tsub_left (h p hp) 1
  obtain ⟨p₀, hp₀⟩ := setup.support_nonempty
  have hc : c ≤ 1 := (h p₀ hp₀).trans (succProbability_le_one _)
  rwa [PMF.bind_const, advantage_pure_true_left, failProbability_eq,
    tsub_le_tsub_iff_left hc] at hle

/-- An upper bound on the success probability of a game at every supported parameter gives an
upper bound on the success probability of the bound game. -/
theorem succProbability_bind_le_of_support {P : Type*} (setup : PMF P) (step : P → Game)
    {c : ℝ≥0} (h : ∀ p ∈ setup.support, succProbability (step p) ≤ c) :
    succProbability (setup.bind step) ≤ c := by
  have hle := advantage_bind_le_of_support setup step (fun _ => PMF.pure false) (ε := c)
    fun p hp => by simpa only [advantage_pure_false] using h p hp
  rwa [PMF.bind_const, advantage_pure_false] at hle

/-- Averaging over a fixed finite first-stage distribution preserves negligible distinguishing
advantage across every supported branch. -/
theorem negligible_advantage_bind {α : Type*} [Finite α] (d : PMF α) (g₁ g₂ : α → ℕ → Game)
    (h : ∀ a ∈ d.support, Negligible fun κ => advantage (g₁ a κ) (g₂ a κ)) :
    Negligible fun κ => advantage (d.bind fun a => g₁ a κ) (d.bind fun a => g₂ a κ) := by
  classical
  cases nonempty_fintype α
  refine negligible_of_le (Negligible.sum (Finset.univ.filter (· ∈ d.support)) fun a ha =>
    h a (Finset.mem_filter.mp ha).2) fun κ => ?_
  refine advantage_bind_le_of_support d _ _ fun a ha => ?_
  rw [Finset.sum_apply]
  exact Finset.single_le_sum (f := fun x => advantage (g₁ x κ) (g₂ x κ))
    (fun _ _ => bot_le) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩)

/-- **Averaging bound for two-stage games.** If two games sharing a first stage `d` have
distinguishing advantage at least `δ`, then with `d`-probability at least `δ / 2`, the conditional
advantage of the second stages is at least `δ / 2`. -/
theorem half_le_toOuterMeasure_advantage {α : Type*} (d : PMF α) (game1 game2 : α → Game)
    {δ : ℝ} (h : δ ≤ (advantage (d.bind game1) (d.bind game2) : ℝ)) :
    δ / 2 ≤ (d.toOuterMeasure {a | δ / 2 ≤ (advantage (game1 a) (game2 a) : ℝ)}).toReal := by
  let S : Set α := {a | δ / 2 ≤ (advantage (game1 a) (game2 a) : ℝ)}
  rcases le_total δ 0 with hδ | hδ
  · linarith [ENNReal.toReal_nonneg (a := d.toOuterMeasure S)]
  let r : ℝ≥0∞ := ENNReal.ofReal (δ / 2)
  have hpt (a : α) : d a * (advantage (game1 a) (game2 a) : ℝ≥0∞) ≤
      d a * r + S.indicator d a := by
    by_cases ha : a ∈ S
    · rw [Set.indicator_of_mem ha]
      calc d a * (advantage (game1 a) (game2 a) : ℝ≥0∞)
          ≤ d a * 1 := by
            gcongr
            exact ENNReal.coe_le_one_iff.mpr (advantage_le_one _ _)
        _ = d a := mul_one _
        _ ≤ d a * r + d a := le_add_self
    · rw [Set.indicator_of_notMem ha, add_zero]
      have hlt : (advantage (game1 a) (game2 a) : ℝ) < δ / 2 := not_le.mp ha
      gcongr
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal hlt.le
  have hsum : ENNReal.ofReal δ ≤ r + d.toOuterMeasure S := by
    calc ENNReal.ofReal δ
        ≤ (advantage (d.bind game1) (d.bind game2) : ℝ≥0∞) := by
          rw [← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal h
      _ ≤ ∑' a, d a * (advantage (game1 a) (game2 a) : ℝ≥0∞) :=
          coe_advantage_bind_le_tsum d game1 game2
      _ ≤ ∑' a, (d a * r + S.indicator d a) := tsum_le_tsum hpt
      _ = (∑' a, d a) * r + ∑' a, S.indicator d a := by
          rw [tsum_add, ENNReal.tsum_mul_right]
      _ = r + d.toOuterMeasure S := by
          rw [d.tsum_coe, one_mul, PMF.toOuterMeasure_apply]
  have hrr : ENNReal.ofReal δ = r + r := by
    rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves]
  have hr_le : r ≤ d.toOuterMeasure S :=
    (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp (hrr ▸ hsum)
  have hS_ne_top : d.toOuterMeasure S ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [PMF.toOuterMeasure_apply, ← d.tsum_coe]
    exact tsum_le_tsum (fun a => Set.indicator_le_self S d a)
  simpa only [r, ENNReal.toReal_ofReal (by linarith : 0 ≤ δ / 2)] using
    ENNReal.toReal_mono hS_ne_top hr_le

end Cslib.Crypto.Game
