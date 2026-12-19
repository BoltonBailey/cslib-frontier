/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Game
public import CslibFrontier.Probability.Renyi.TrapdoorLoss

/-!
# Rényi-Divergence Probability Transfer for Cryptographic Games

Thin transfer lemmas lifting `Cslib.Probability.toReal_toOuterMeasure_le_exp_renyiDiv_mul` and
`Cslib.Probability.renyiDiv_iid_le` to `Cslib.Crypto.Game.succProbability` for single-shot and
`Q`-query i.i.d. sampler replacements ([Prest2017], locator not verified; [JacksonMiller2026],
Section 2, p. 6).

## Main results

* `Cslib.Crypto.Game.succProbability_le_of_renyiDiv_le`: single-game Rényi probability transfer.
* `Cslib.Crypto.Game.succProbability_le_of_renyiDiv_queries`: `Q`-query i.i.d. sampler replacement
  on a post-processing `Game` kernel.
-/

public section

namespace Cslib.Crypto.Game

open Cslib.Probability
open scoped ENNReal

/-- **Rényi game transfer on `Cslib.Crypto.Game`**: if `PMF.renyiDiv α G₁ G₂ ≤ ENNReal.ofReal ε`,
then `Pr[G₁] ≤ exp (((α - 1) / α) * ε) * Pr[G₂] ^ (1 - 1 / α)`. -/
theorem succProbability_le_of_renyiDiv_le {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    {G₁ G₂ : Game} (hdiv : PMF.renyiDiv α G₁ G₂ ≤ ENNReal.ofReal ε) :
    (Game.succProbability G₁ : ℝ) ≤
      Real.exp (((α - 1) / α) * ε) * (Game.succProbability G₂ : ℝ) ^ (1 - 1 / α) := by
  have h := toReal_toOuterMeasure_le_exp_renyiDiv_mul hα hε hdiv {true}
  simpa only [_root_.PMF.toOuterMeasure_apply_singleton, Game.coe_succProbability] using h

/-- **`Q`-query Rényi game transfer**: if each of `Q` independent samples shifts from `q` to `p`
with Rényi divergence `≤ ε`, then any post-processing `Game` kernel `G : (Fin Q → X) → Game`
satisfies
`Pr[real] ≤ exp (((α - 1) / α) * (Q * ε)) * Pr[ideal] ^ (1 - 1 / α)`. -/
theorem succProbability_le_of_renyiDiv_queries {X : Type*} {α ε : ℝ} (hα : 1 < α) (hε : 0 ≤ ε)
    {p q : _root_.PMF X} (hdiv : PMF.renyiDiv α p q ≤ ENNReal.ofReal ε) (Q : ℕ)
    (G : (Fin Q → X) → Game) :
    (Game.succProbability ((PMF.iid p Q).bind G) : ℝ) ≤
      Real.exp (((α - 1) / α) * ((Q : ℝ) * ε)) *
        (Game.succProbability ((PMF.iid q Q).bind G) : ℝ) ^ (1 - 1 / α) := by
  have hQdiv : PMF.renyiDiv α ((PMF.iid p Q).bind G) ((PMF.iid q Q).bind G) ≤
      ENNReal.ofReal ((Q : ℝ) * ε) := by
    refine (PMF.renyiDiv_bind_le hα _ _ G).trans ((renyiDiv_iid_le hα p q Q).trans ?_)
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg Q), ENNReal.ofReal_natCast]
    exact mul_le_mul_right hdiv _
  exact succProbability_le_of_renyiDiv_le hα (mul_nonneg (Nat.cast_nonneg Q) hε) hQdiv

end Cslib.Crypto.Game
