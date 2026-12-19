/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Concrete
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Probability.PMF.Coin
import Mathlib.Tactic.Linarith

/-!
# Concrete Indistinguishability, Scaling, and Tightness under Multiplicative Game Comparisons

This module lifts two-sided multiplicative and additive comparison bounds (strengthening the
un-divided `ρ - 1 + ε` bounds of `CslibFrontier.Crypto.Game.Multiplicative`) into sharp
`(ρ - 1 + ε) / ρ` bounds, `Probability.CloseTo` bridges, resource-polymorphic
`Game.IndistinguishableWithin` transfers, sharp two-stage `/ (ρ₁ * ρ₂)` composition, `hops n`-step
hybrid bounds, asymptotic recovery, and exact Bernoulli tightness.

## Main results

* `Cslib.Crypto.Game.advantage_le_div_of_output_comparisons`,
  `Cslib.Crypto.Game.advantage_le_div_of_multiplicative_comparisons`: sharp `(ρ - 1 + ε) / ρ`
  distinguishing advantage bounds for `1 ≤ ρ` (and abort-aware `PMF (Option Bool)` experiments).
* `Cslib.Crypto.Game.closeTo_div_of_output_comparisons`,
  `Cslib.Crypto.Game.closeTo_div_of_multiplicative_comparisons`: `Probability.CloseTo` bridges
  for the sharp `(ρ - 1 + ε) / ρ` bounds.
* `Cslib.Crypto.Game.advantage_abort_map_eq`: exact abort gap
  `succProbability (ideal.map Option.isNone)` between `(· == some true)` and
  `(ideal.map (· == some false)).map Bool.not`.
* `Cslib.Crypto.Game.indistinguishableWithin_div_of_output_comparisons`,
  `Cslib.Crypto.Game.indistinguishableWithin_div_of_multiplicative_comparisons`:
  `{Resource : Type*}`- and `Within`-polymorphic sharp `Game.IndistinguishableWithin` transfers.
* `Cslib.Crypto.Game.indistinguishableWithin_div_of_output_comparisons_comp`: sharp two-stage
  `(ρ₁ * ρ₂ - 1 + (ρ₁ * ε₂ + ε₁)) / (ρ₁ * ρ₂)` composition (strictly tighter than applying
  `Game.IndistinguishableWithin.trans` to the individual `/ ρ` bounds whenever `1 < ρ₁, ρ₂`).
* `Cslib.Crypto.Game.indistinguishableWithin_hybrid_div_of_output_comparisons`,
  `Cslib.Crypto.Game.indistinguishable_div_of_output_comparisons`: `hops n`-step sharp hybrid sum
  and asymptotic `Game.Indistinguishable` bridge.
* `Cslib.Crypto.Game.exists_advantage_eq_div_of_output_comparisons`: exact Bernoulli tightness
  witness achieving `advantage real ideal = (ρ - 1 + ε) / ρ` for any `1 ≤ ρ` and `ε ≤ 1`
  (necessary since `advantage ≤ 1`).
-/

public section

namespace Cslib.Crypto.Game

open scoped ENNReal NNReal Probability

section AdvantageAndCloseTo

/-- **Sharp multiplicative advantage bound**: under two-sided `(ρ, ε)` output comparisons with
`1 ≤ ρ`, distinguishing advantage is at most `(ρ - 1 + ε) / ρ` (which is at most `ρ - 1 + ε`
since `0 ≤ advantage ≤ (ρ - 1 + ε) / ρ` forces `0 ≤ ρ - 1 + ε`). -/
theorem advantage_le_div_of_output_comparisons (real ideal : Game) {ρ ε : ℝ}
    (hρ : 1 ≤ ρ)
    (hYes : (real.succProbability : ℝ) ≤ ρ * (ideal.succProbability : ℝ) + ε)
    (hNo : (real.failProbability : ℝ) ≤ ρ * (ideal.failProbability : ℝ) + ε) :
    (advantage real ideal : ℝ) ≤ (ρ - 1 + ε) / ρ := by
  have hpos : 0 < ρ := zero_lt_one.trans_le hρ
  have totR : (real.succProbability : ℝ) + real.failProbability = 1 := by
    exact_mod_cast real.succProbability_add_failProbability
  have totI : (ideal.succProbability : ℝ) + ideal.failProbability = 1 := by
    exact_mod_cast ideal.succProbability_add_failProbability
  have r1 : (real.succProbability : ℝ) ≤ 1 := NNReal.coe_le_one.mpr real.succProbability_le_one
  have f1 : (real.failProbability : ℝ) ≤ 1 := by linarith [NNReal.coe_nonneg real.succProbability]
  rw [coe_advantage, abs_le, neg_le, le_div_iff₀ hpos, le_div_iff₀ hpos]
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left f1 (sub_nonneg.mpr hρ)],
    by nlinarith [mul_le_mul_of_nonneg_left r1 (sub_nonneg.mpr hρ)]⟩

/-- **Sharp abort-aware multiplicative advantage bound**: when the ideal `PMF (Option Bool)` can
abort (`none`), `(· == some true)` and `(· == some false)` comparisons yield `(ρ - 1 + ε) / ρ`. -/
theorem advantage_le_div_of_multiplicative_comparisons (real : Game) (ideal : PMF (Option Bool))
    {ρ ε : ℝ} (hρ : 1 ≤ ρ)
    (hYes : (real.succProbability : ℝ) ≤
      ρ * (succProbability (ideal.map (· == some true)) : ℝ) + ε)
    (hNo : (real.failProbability : ℝ) ≤
      ρ * (succProbability (ideal.map (· == some false)) : ℝ) + ε) :
    (advantage real (ideal.map (· == some true)) : ℝ) ≤ (ρ - 1 + ε) / ρ := by
  refine advantage_le_div_of_output_comparisons real _ hρ hYes (hNo.trans ?_)
  have hsub : succProbability (ideal.map (· == some false)) ≤
      failProbability (ideal.map (· == some true)) := by
    refine ENNReal.toNNReal_mono (PMF.apply_ne_top _ _) ?_
    simp only [PMF.map_apply, tsum_fintype, Fintype.sum_option, Fintype.sum_bool]
    simp
  have hsubR : (succProbability (ideal.map (· == some false)) : ℝ) ≤
      failProbability (ideal.map (· == some true)) := NNReal.coe_le_coe.mpr hsub
  have hρ0 : 0 ≤ ρ := zero_le_one.trans hρ
  gcongr

private theorem nnreal_advantage_le_div {g₁ g₂ : Game} {ρ ε : ℝ≥0} (hρ : 1 ≤ ρ)
    (h : (advantage g₁ g₂ : ℝ) ≤ ((ρ : ℝ) - 1 + (ε : ℝ)) / ρ) :
    advantage g₁ g₂ ≤ (ρ - 1 + ε) / ρ :=
  NNReal.coe_le_coe.mp (by
    simpa [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub hρ] using h)

/-- Sharp `CloseTo` version of `advantage_le_div_of_output_comparisons`. -/
theorem closeTo_div_of_output_comparisons (real ideal : Game) {ρ ε : ℝ≥0} (hρ : 1 ≤ ρ)
    (hYes : real.succProbability ≤ ρ * ideal.succProbability + ε)
    (hNo : real.failProbability ≤ ρ * ideal.failProbability + ε) :
    Probability.CloseTo real ideal (((ρ - 1 + ε) / ρ : ℝ≥0) : ℝ≥0∞) :=
  closeTo_iff_advantage_le.mpr <| nnreal_advantage_le_div hρ <|
    advantage_le_div_of_output_comparisons real ideal (NNReal.coe_le_coe.mpr hρ)
      (by exact_mod_cast hYes) (by exact_mod_cast hNo)

/-- Sharp abort-aware `CloseTo` version of `advantage_le_div_of_multiplicative_comparisons`. -/
theorem closeTo_div_of_multiplicative_comparisons (real : Game) (ideal : PMF (Option Bool))
    {ρ ε : ℝ≥0} (hρ : 1 ≤ ρ)
    (hYes : real.succProbability ≤ ρ * succProbability (ideal.map (· == some true)) + ε)
    (hNo : real.failProbability ≤ ρ * succProbability (ideal.map (· == some false)) + ε) :
    Probability.CloseTo real (ideal.map (· == some true)) (((ρ - 1 + ε) / ρ : ℝ≥0) : ℝ≥0∞) :=
  closeTo_iff_advantage_le.mpr <| nnreal_advantage_le_div hρ <|
    advantage_le_div_of_multiplicative_comparisons real ideal (NNReal.coe_le_coe.mpr hρ)
      (by exact_mod_cast hYes) (by exact_mod_cast hNo)

/-- Exact abort gap: for any `ideal : PMF (Option Bool)`, converting aborts (`none`) to rejection
(`(· == some true)`) vs accepting (`(ideal.map (· == some false)).map Bool.not`) differs in
distinguishing advantage by exactly `succProbability (ideal.map Option.isNone)` (the abort
probability). -/
theorem advantage_abort_map_eq (ideal : PMF (Option Bool)) :
    advantage (ideal.map (· == some true)) ((ideal.map (· == some false)).map Bool.not) =
      succProbability (ideal.map Option.isNone) := by
  have hsum :
      (ideal.map (· == some true)) true + (ideal.map Option.isNone) true =
        ((ideal.map (· == some false)).map Bool.not) true := by
    simp only [PMF.map_apply, tsum_fintype, Fintype.sum_option, Fintype.sum_bool]
    simp [add_comm]
  have hnn :
      succProbability (ideal.map (· == some true)) + succProbability (ideal.map Option.isNone) =
        succProbability ((ideal.map (· == some false)).map Bool.not) := by
    rw [← ENNReal.coe_inj, ENNReal.coe_add]
    simpa only [coe_succProbability_ennreal] using hsum
  apply NNReal.eq
  rw [advantage_comm, coe_advantage, ← hnn, NNReal.coe_add, add_sub_cancel_left,
    abs_of_nonneg (NNReal.coe_nonneg _)]

end AdvantageAndCloseTo

section ConcreteWithinLifts

variable {Adversary Resource : Type*}

/-- **Sharp resource-polymorphic `IndistinguishableWithin` (`(ρ - 1 + ε) / ρ`)** from two-sided
`(ρ, ε)` output comparisons for any resource type and admissibility predicate `Within`. -/
theorem indistinguishableWithin_div_of_output_comparisons
    (real ideal : Adversary → ℕ → Game) (Within : ℕ → Resource → Adversary → Prop)
    (ρ ε : ℕ → Resource → ℝ≥0)
    (hρ : ∀ n r adv, Within n r adv → 1 ≤ ρ n r)
    (hYes : ∀ n r adv, Within n r adv →
      (real adv n).succProbability ≤ ρ n r * (ideal adv n).succProbability + ε n r)
    (hNo : ∀ n r adv, Within n r adv →
      (real adv n).failProbability ≤ ρ n r * (ideal adv n).failProbability + ε n r) :
    IndistinguishableWithin real ideal Within (fun n r => (ρ n r - 1 + ε n r) / ρ n r) :=
  fun n r adv hw => nnreal_advantage_le_div (hρ n r adv hw) <|
    advantage_le_div_of_output_comparisons (real adv n) (ideal adv n)
      (NNReal.coe_le_coe.mpr (hρ n r adv hw))
      (by exact_mod_cast hYes n r adv hw)
      (by exact_mod_cast hNo n r adv hw)

/-- **Sharp abort-aware `IndistinguishableWithin` (`(ρ - 1 + ε) / ρ`)** for `PMF (Option Bool)`
ideal experiments. -/
theorem indistinguishableWithin_div_of_multiplicative_comparisons
    (real : Adversary → ℕ → Game) (ideal : Adversary → ℕ → PMF (Option Bool))
    (Within : ℕ → Resource → Adversary → Prop)
    (ρ ε : ℕ → Resource → ℝ≥0)
    (hρ : ∀ n r adv, Within n r adv → 1 ≤ ρ n r)
    (hYes : ∀ n r adv, Within n r adv →
      (real adv n).succProbability ≤
        ρ n r * succProbability ((ideal adv n).map (· == some true)) + ε n r)
    (hNo : ∀ n r adv, Within n r adv →
      (real adv n).failProbability ≤
        ρ n r * succProbability ((ideal adv n).map (· == some false)) + ε n r) :
    IndistinguishableWithin real (fun adv n => (ideal adv n).map (· == some true))
      Within (fun n r => (ρ n r - 1 + ε n r) / ρ n r) :=
  fun n r adv hw => nnreal_advantage_le_div (hρ n r adv hw) <|
    advantage_le_div_of_multiplicative_comparisons (real adv n) (ideal adv n)
      (NNReal.coe_le_coe.mpr (hρ n r adv hw))
      (by exact_mod_cast hYes n r adv hw)
      (by exact_mod_cast hNo n r adv hw)

private theorem comp_bound {a b c ρ₁ ε₁ ρ₂ ε₂ : ℝ≥0}
    (h1 : a ≤ ρ₁ * b + ε₁) (h2 : b ≤ ρ₂ * c + ε₂) :
    a ≤ ρ₁ * ρ₂ * c + (ρ₁ * ε₂ + ε₁) :=
  calc a
      ≤ ρ₁ * b + ε₁ := h1
    _ ≤ ρ₁ * (ρ₂ * c + ε₂) + ε₁ := by gcongr
    _ = ρ₁ * ρ₂ * c + (ρ₁ * ε₂ + ε₁) := by ring

/-- **Sharp two-stage multiplicative comparison composition**: chaining `(ρ₁, ε₁)` from `real` to
`mid` with `(ρ₂, ε₂)` from `mid` to `ideal` composes to
`(ρ₁ * ρ₂ - 1 + (ρ₁ * ε₂ + ε₁)) / (ρ₁ * ρ₂)` (strictly tighter than applying
`IndistinguishableWithin.trans` to the individual `/ ρ` bounds whenever `1 < ρ₁, ρ₂`). -/
theorem indistinguishableWithin_div_of_output_comparisons_comp
    (real mid ideal : Adversary → ℕ → Game)
    (Within : ℕ → Resource → Adversary → Prop)
    (ρ₁ ε₁ ρ₂ ε₂ : ℕ → Resource → ℝ≥0)
    (hρ₁ : ∀ n r adv, Within n r adv → 1 ≤ ρ₁ n r)
    (hρ₂ : ∀ n r adv, Within n r adv → 1 ≤ ρ₂ n r)
    (hYes₁ : ∀ n r adv, Within n r adv →
      (real adv n).succProbability ≤ ρ₁ n r * (mid adv n).succProbability + ε₁ n r)
    (hNo₁ : ∀ n r adv, Within n r adv →
      (real adv n).failProbability ≤ ρ₁ n r * (mid adv n).failProbability + ε₁ n r)
    (hYes₂ : ∀ n r adv, Within n r adv →
      (mid adv n).succProbability ≤ ρ₂ n r * (ideal adv n).succProbability + ε₂ n r)
    (hNo₂ : ∀ n r adv, Within n r adv →
      (mid adv n).failProbability ≤ ρ₂ n r * (ideal adv n).failProbability + ε₂ n r) :
    IndistinguishableWithin real ideal Within
      (fun n r => (ρ₁ n r * ρ₂ n r - 1 + (ρ₁ n r * ε₂ n r + ε₁ n r)) / (ρ₁ n r * ρ₂ n r)) :=
  indistinguishableWithin_div_of_output_comparisons real ideal Within
    (fun n r => ρ₁ n r * ρ₂ n r) (fun n r => ρ₁ n r * ε₂ n r + ε₁ n r)
    (fun n r adv hw => by simpa using mul_le_mul' (hρ₁ n r adv hw) (hρ₂ n r adv hw))
    (fun n r adv hw => comp_bound (hYes₁ n r adv hw) (hYes₂ n r adv hw))
    (fun n r adv hw => comp_bound (hNo₁ n r adv hw) (hNo₂ n r adv hw))

/-- **Sharp `hops n`-step hybrid multiplicative bound**: sums per-hop sharp bounds
`(ρ n r i - 1 + ε n r i) / ρ n r i` across a chain `hyb 0, …, hyb (hops n)`. -/
theorem indistinguishableWithin_hybrid_div_of_output_comparisons
    (hyb : ℕ → Adversary → ℕ → Game) (hops : ℕ → ℕ)
    (Within : ℕ → Resource → Adversary → Prop)
    (ρ ε : ℕ → Resource → ℕ → ℝ≥0)
    (hρ : ∀ n r i, i < hops n → ∀ adv, Within n r adv → 1 ≤ ρ n r i)
    (hYes : ∀ n r i, i < hops n → ∀ adv, Within n r adv →
      (hyb i adv n).succProbability ≤ ρ n r i * (hyb (i + 1) adv n).succProbability + ε n r i)
    (hNo : ∀ n r i, i < hops n → ∀ adv, Within n r adv →
      (hyb i adv n).failProbability ≤ ρ n r i * (hyb (i + 1) adv n).failProbability + ε n r i) :
    IndistinguishableWithin (hyb 0) (fun adv n => hyb (hops n) adv n) Within
      (fun n r => ∑ i ∈ Finset.range (hops n), (ρ n r i - 1 + ε n r i) / ρ n r i) :=
  IndistinguishableWithin.hybrid hyb hops fun n r i hi adv hw =>
    nnreal_advantage_le_div (hρ n r i hi adv hw) <|
      advantage_le_div_of_output_comparisons (hyb i adv n) (hyb (i + 1) adv n)
        (NNReal.coe_le_coe.mpr (hρ n r i hi adv hw))
        (by exact_mod_cast hYes n r i hi adv hw)
        (by exact_mod_cast hNo n r i hi adv hw)

/-- **Sharp asymptotic multiplicative-comparison bridge**: when every `Admissible` adversary admits
a `PolyResource` schedule and `(ρ n (r n) - 1 + ε n (r n)) / ρ n (r n)` is negligible along every
schedule, two-sided `(ρ, ε)` comparisons imply `Game.Indistinguishable`. -/
theorem indistinguishable_div_of_output_comparisons
    {real ideal : Adversary → ℕ → Game}
    {Within : ℕ → Resource → Adversary → Prop}
    {Admissible : Adversary → Prop}
    (PolyResource : (ℕ → Resource) → Prop)
    (ρ ε : ℕ → Resource → ℝ≥0)
    (hρ : ∀ n r adv, Within n r adv → 1 ≤ ρ n r)
    (hYes : ∀ n r adv, Within n r adv →
      (real adv n).succProbability ≤ ρ n r * (ideal adv n).succProbability + ε n r)
    (hNo : ∀ n r adv, Within n r adv →
      (real adv n).failProbability ≤ ρ n r * (ideal adv n).failProbability + ε n r)
    (hsched : ∀ adv, Admissible adv →
      ∃ r : ℕ → Resource, PolyResource r ∧ ∀ᶠ n in Filter.atTop, Within n (r n) adv)
    (hneg : ∀ r : ℕ → Resource, PolyResource r →
      Negligible fun n => (ρ n (r n) - 1 + ε n (r n)) / ρ n (r n)) :
    Indistinguishable real ideal Admissible :=
  (indistinguishableWithin_div_of_output_comparisons real ideal Within ρ ε hρ hYes hNo)
    |>.indistinguishable PolyResource hsched hneg

end ConcreteWithinLifts

section Tightness

/-- **Exact tightness of `(ρ - 1 + ε) / ρ`**: for any `1 ≤ ρ` and `ε ≤ 1` (necessary since
`advantage ≤ 1`), there exist two games `real` and `ideal` satisfying both `(ρ, ε)` output
comparisons whose distinguishing advantage equals `(ρ - 1 + ε) / ρ` (matching `ε = ρ - 1 + ε`
when `ρ = 1`). -/
theorem exists_advantage_eq_div_of_output_comparisons (ρ ε : ℝ≥0) (hρ : 1 ≤ ρ) (hε : ε ≤ 1) :
    ∃ real ideal : Game,
      real.succProbability ≤ ρ * ideal.succProbability + ε ∧
        real.failProbability ≤ ρ * ideal.failProbability + ε ∧
        advantage real ideal = (ρ - 1 + ε) / ρ := by
  have hpos : (0 : ℝ) < ρ := zero_lt_one.trans_le (NNReal.coe_le_coe.mpr hρ)
  have hle1 : (1 - ε) / ρ ≤ 1 := div_le_one_of_le₀ (tsub_le_self.trans hρ) zero_le
  let ideal : Game :=
    Probability.PMF.coin ⟨((1 - ε) / ρ : ℝ≥0), NNReal.coe_nonneg _, NNReal.coe_le_coe.mpr hle1⟩
  have hsucc : ideal.succProbability = (1 - ε) / ρ := by
    rw [succProbability, Probability.PMF.coin_apply, ite_eq_left rfl, ENNReal.ofReal_coe_nnreal,
      ENNReal.toNNReal_coe]
  have hmul : ρ * ((1 - ε) / ρ) + ε = 1 := by
    rw [mul_div_cancel₀ _ (zero_lt_one.trans_le hρ).ne', tsub_add_cancel_of_le hε]
  refine ⟨PMF.pure true, ideal, by rw [hsucc, hmul, succProbability_pure_true],
    by simp [failProbability], NNReal.eq ?_⟩
  rw [coe_advantage, hsucc, succProbability_pure_true, NNReal.coe_one,
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_one.mpr hle1))]
  simp only [NNReal.coe_div, NNReal.coe_add, NNReal.coe_sub hρ, NNReal.coe_sub hε, NNReal.coe_one]
  field_simp [hpos.ne']
  ring

end Tightness

end Cslib.Crypto.Game
