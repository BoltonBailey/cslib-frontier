/-
Copyright (c) 2026 Pierre Tholoniat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pierre Tholoniat
-/

module
-- upstream: candidate

public import CslibFrontier.Privacy.DifferentialPrivacy.Renyi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero-concentrated differential privacy

A randomized mechanism `M : D → PMF R` satisfies `ρ`-*zero-concentrated differential privacy*
(`ρ`-zCDP) relative to an adjacency relation `Adj` when `0 ≤ ρ` and
`D_α(M x ‖ M y) ≤ ρ * α` for every adjacent pair `(x, y)` and every finite order `1 < α`
(`ZeroConcentratedDP`, [BunSteinke2016, Definition 1.1; CanonneKamathSteinke2020, Definition 3]).
This module uses the 1-parameter `ρ`-zCDP (`(0, ρ)`-zCDP) formulation, storing `0 ≤ ρ` in the
structure so `ENNReal.ofReal` truncation cannot accept negative budgets on constant mechanisms.

Zero-concentrated differential privacy is equivalent to `(α, ρ * α)`-Rényi differential privacy
for all `1 < α` (`ZeroConcentratedDP.iff_forall_renyi`). It inherits monotonicity
(`ZeroConcentratedDP.mono`, `ZeroConcentratedDP.mono_adj`), precomposition
(`ZeroConcentratedDP.comp`), constant mechanisms (`ZeroConcentratedDP.const`), post-processing
(`ZeroConcentratedDP.bind`, `ZeroConcentratedDP.map`, [BunSteinke2016, Lemma 1.8 and Lemma 2.3]),
additive adaptive sequential composition (`ZeroConcentratedDP.bind_pair`,
`ZeroConcentratedDP.adaptiveComposition`, [BunSteinke2016, Lemma 1.7 and Lemma 2.3]),
coordinatewise parallel composition for local randomizers under Hamming adjacency
(`ZeroConcentratedDP.pi`), and quadratic group privacy (`ZeroConcentratedDP.dist_le`,
`ZeroConcentratedDP.hammingDist_le`, [BunSteinke2016, Definition 5.1, Proposition 1.9, and
Proposition 5.3 at `ξ = 0`]). Pure `(ε, 0)`-DP for a symmetric adjacency relation implies
`(ε ^ 2 / 2)`-zCDP (`DifferentiallyPrivate.zeroConcentratedDP_of_pure`,
[BunSteinke2016, Proposition 1.4 and Proposition 3.3]). Conversely, `ρ`-zCDP implies approximate
`(ρ + 2 * √(ρ * log (1 / δ)), δ)`-DP for all `0 < δ`
(`ZeroConcentratedDP.differentiallyPrivate`, [BunSteinke2016, Proposition 1.3 and Lemma 3.5]),
calibrated inversely by `zcdpBudgetOfApproxDP`
(`ZeroConcentratedDP.differentiallyPrivate_of_zcdpBudgetOfApproxDP`), as well as the sharper
Canonne–Kamath–Steinke conversion (`zcdpDelta`,
`ZeroConcentratedDP.differentiallyPrivate_sharp`,
[CanonneKamathSteinke2020, Corollary 13, eq. (15)]).

## Main definitions

* `Cslib.Privacy.ZeroConcentratedDP`: `ρ`-zero-concentrated differential privacy (`0 ≤ ρ`)
  relative to `Adj` [BunSteinke2016, Definition 1.1; CanonneKamathSteinke2020, Definition 3].
* `Cslib.Privacy.zcdpDelta`: sufficient additive slack `δ` of
  [CanonneKamathSteinke2020, Corollary 13, eq. (15)] for `ρ`-zCDP at target `ε` (infimum over
  `1 < α` of the Proposition 12 bounds; not claimed optimal).
* `Cslib.Privacy.zcdpBudgetOfApproxDP`: inverse zCDP budget `ρ` calibrated to target `(ε, δ)`
  [BunSteinke2016, Lemma 3.5].

## Main results

* `Cslib.Privacy.ZeroConcentratedDP.iff_forall_renyi`,
  `Cslib.Privacy.ZeroConcentratedDP.toRenyi`: equivalence with universal `(α, ρ * α)`-RDP.
* `Cslib.Privacy.ZeroConcentratedDP.eq_of_zero`: `0`-zCDP forces equal output distributions on
  adjacent inputs.
* `Cslib.Privacy.ZeroConcentratedDP.bind`, `Cslib.Privacy.ZeroConcentratedDP.map`:
  post-processing [BunSteinke2016, Lemma 1.8 and Lemma 2.3].
* `Cslib.Privacy.ZeroConcentratedDP.bind_pair`, `Cslib.Privacy.ZeroConcentratedDP.prod`,
  `Cslib.Privacy.ZeroConcentratedDP.adaptiveComposition`: adaptive and non-adaptive sequential
  composition [BunSteinke2016, Lemma 1.7 and Lemma 2.3].
* `Cslib.Privacy.ZeroConcentratedDP.pi`: products of local randomizers under `HammingAdjacent`.
* `Cslib.Privacy.ZeroConcentratedDP.dist_le`, `Cslib.Privacy.ZeroConcentratedDP.hammingDist_le`:
  quadratic `(k ^ 2 * ρ)`-zCDP group privacy [BunSteinke2016, Definition 5.1, Proposition 1.9,
  and Proposition 5.3 at `ξ = 0`].
* `Cslib.Privacy.DifferentiallyPrivate.zeroConcentratedDP_of_pure`: pure `(ε, 0)`-DP implies
  `(ε ^ 2 / 2)`-zCDP [BunSteinke2016, Proposition 1.4 and Proposition 3.3].
* `Cslib.Privacy.ZeroConcentratedDP.differentiallyPrivate`: conversion from `ρ`-zCDP to
  `(ρ + 2 * √(ρ * log (1 / δ)), ofReal δ)`-DP for `0 < δ`
  [BunSteinke2016, Proposition 1.3 and Lemma 3.5].
* `Cslib.Privacy.ZeroConcentratedDP.differentiallyPrivate_of_zcdpBudgetOfApproxDP`: inverse
  calibration from target `(ε, δ)` (`0 ≤ ε`, `0 < δ`) to `zcdpBudgetOfApproxDP ε δ`
  [BunSteinke2016, Lemma 3.5].
* `Cslib.Privacy.ZeroConcentratedDP.differentiallyPrivate_sharp`,
  `Cslib.Privacy.zcdpDelta_mono_left`, `Cslib.Privacy.zcdpDelta_anti_right`,
  `Cslib.Privacy.zcdpDelta_le_exp_sub_one`, `Cslib.Privacy.zcdpDelta_le_exp_sq_div`,
  `Cslib.Privacy.zcdpDelta_le_exp_sq`, `Cslib.Privacy.zcdpDelta_add_two_sqrt_le`: sharp conversion
  from `ρ`-zCDP to `(ε, zcdpDelta ρ ε)`-DP [CanonneKamathSteinke2020, Corollary 13, eq. (15);
  BunSteinke2016, Lemmas 3.5 and 3.6].

## References

* [M. Bun and T. Steinke, *Concentrated Differential Privacy: Simplifications, Extensions, and
  Lower Bounds*][BunSteinke2016]
* [C. L. Canonne, G. Kamath, and T. Steinke, *The Discrete Gaussian for Differential
  Privacy*][CanonneKamathSteinke2020]
-/

open scoped ENNReal

public section

namespace Cslib.Privacy

universe u v w

/-- A mechanism `M : D → PMF R` satisfies `ρ`-zero-concentrated differential privacy (`ρ`-zCDP)
relative to `Adj` when `0 ≤ ρ` and `renyiDiv α (M x) (M y) ≤ ofReal (ρ * α)` for all `Adj x y`
and all `1 < α` [BunSteinke2016, Definition 1.1; CanonneKamathSteinke2020, Definition 3]. -/
structure ZeroConcentratedDP {D : Type u} {R : Type v}
    (Adj : D → D → Prop) (M : D → PMF R) (ρ : ℝ) : Prop where
  /-- The privacy parameter `ρ` is nonnegative. -/
  nonneg : 0 ≤ ρ
  /-- Every adjacent pair meets the linear-in-`α` Rényi divergence bound for all `1 < α`. -/
  bound : ∀ ⦃x y⦄, Adj x y → ∀ ⦃α : ℝ⦄, 1 < α →
    Probability.PMF.renyiDiv α (M x) (M y) ≤ ENNReal.ofReal (ρ * α)

/-- The additive slack `δ` of [CanonneKamathSteinke2020, Corollary 13, eq. (15)] for `ρ`-zCDP at
target `ε`: the infimum over `1 < α` of the Proposition 12 bounds. It is sufficient, not claimed
optimal:
`⨅ (α : ℝ) (_ : 1 < α), ofReal (exp ((α - 1) * (α * ρ - ε)) / (α - 1) * (1 - 1 / α) ^ α)`. -/
noncomputable def zcdpDelta (ρ ε : ℝ) : ℝ≥0∞ :=
  ⨅ (α : ℝ) (_ : 1 < α),
    ENNReal.ofReal (Real.exp ((α - 1) * (α * ρ - ε)) / (α - 1) * (1 - 1 / α) ^ α)

/-- Evaluating `zcdpDelta ρ ε` at any order `1 < α` gives an explicit upper bound. -/
theorem zcdpDelta_le {α : ℝ} (hα : 1 < α) (ρ ε : ℝ) :
    zcdpDelta ρ ε ≤
      ENNReal.ofReal (Real.exp ((α - 1) * (α * ρ - ε)) / (α - 1) * (1 - 1 / α) ^ α) :=
  iInf₂_le α hα

/-- Lower-bound characterization of `zcdpDelta ρ ε` as the infimum over all orders `1 < α`. -/
theorem le_zcdpDelta_iff {d : ℝ≥0∞} {ρ ε : ℝ} :
    d ≤ zcdpDelta ρ ε ↔
      ∀ ⦃α : ℝ⦄, 1 < α →
        d ≤ ENNReal.ofReal
          (Real.exp ((α - 1) * (α * ρ - ε)) / (α - 1) * (1 - 1 / α) ^ α) := by
  simp only [zcdpDelta, le_iInf_iff]

/-- `zcdpDelta ρ ε` is monotone in the zCDP parameter `ρ`. -/
theorem zcdpDelta_mono_left {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) (ε : ℝ) :
    zcdpDelta ρ₁ ε ≤ zcdpDelta ρ₂ ε := by
  refine le_iInf fun α => le_iInf fun hα => (zcdpDelta_le hα ρ₁ ε).trans ?_
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1α : 0 ≤ 1 - 1 / α := sub_nonneg.mpr ((div_le_one hα0).mpr hα.le)
  have ht : 0 ≤ α - 1 := sub_nonneg.mpr hα.le
  gcongr

/-- `zcdpDelta ρ ε` is antitone in the target privacy parameter `ε`. -/
theorem zcdpDelta_anti_right (ρ : ℝ) {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    zcdpDelta ρ ε₂ ≤ zcdpDelta ρ ε₁ := by
  refine le_iInf fun α => le_iInf fun hα => (zcdpDelta_le hα ρ ε₂).trans ?_
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1α : 0 ≤ 1 - 1 / α := sub_nonneg.mpr ((div_le_one hα0).mpr hα.le)
  have ht : 0 ≤ α - 1 := sub_nonneg.mpr hα.le
  gcongr

/-- Upper bound in [CanonneKamathSteinke2020, Corollary 13, eq. (15)]:
`zcdpDelta ρ ε ≤ ⨅ (α > 1), ofReal (exp ((α - 1) * (α * ρ - ε) - 1) / (α - 1))`. -/
theorem zcdpDelta_le_exp_sub_one (ρ ε : ℝ) :
    zcdpDelta ρ ε ≤
      ⨅ (α : ℝ) (_ : 1 < α),
        ENNReal.ofReal (Real.exp ((α - 1) * (α * ρ - ε) - 1) / (α - 1)) := by
  refine le_iInf fun α => le_iInf fun hα => (zcdpDelta_le hα ρ ε).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1α : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  have hpow : (1 - 1 / α) ^ α ≤ Real.exp (-1) := by
    have hbase : 1 - 1 / α ≤ Real.exp (-1 / α) := by
      simpa only [neg_div, sub_eq_neg_add] using Real.add_one_le_exp (-(1 / α))
    calc (1 - 1 / α) ^ α ≤ (Real.exp (-1 / α)) ^ α :=
          Real.rpow_le_rpow h1α.le hbase hα0.le
      _ = Real.exp (-1) := by
          rw [← Real.exp_mul, neg_div, neg_mul, one_div_mul_cancel hα0.ne']
  calc Real.exp ((α - 1) * (α * ρ - ε)) / (α - 1) * (1 - 1 / α) ^ α
      ≤ Real.exp ((α - 1) * (α * ρ - ε)) / (α - 1) * Real.exp (-1) := by gcongr
    _ = Real.exp ((α - 1) * (α * ρ - ε) - 1) / (α - 1) := by
        rw [Real.exp_sub, Real.exp_neg, ← div_eq_mul_inv]
        ring

private theorem zcdpDelta_self_le_one {ρ : ℝ} (hρ : 0 < ρ) : zcdpDelta ρ ρ ≤ 1 := by
  set t := min (1 / (2 * ρ)) (1 / 2)
  have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
  have ht_le1 : t ≤ 1 / 2 := min_le_right _ _
  have ht_leρ : t ≤ 1 / (2 * ρ) := min_le_left _ _
  have hα : 1 < 1 + t := by linarith
  have hα0 : 0 < 1 + t := by linarith
  have h1α : 0 < 1 - 1 / (1 + t) := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  refine (zcdpDelta_le hα ρ ρ).trans (ENNReal.ofReal_le_one.mpr ?_)
  have hquad : t ^ 2 * ρ ≤ t / 2 := by
    have h1 : t * ρ ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_right ht_leρ hρ.le).trans_eq (by field_simp [hρ.ne'])
    nlinarith
  have hexp_le : Real.exp (t ^ 2 * ρ) ≤ 1 + t := by
    have hsub : 1 - t / 2 ≤ Real.exp (-(t / 2)) := by
      linarith [Real.add_one_le_exp (-(t / 2))]
    have hpos : 0 < 1 - t / 2 := by linarith
    calc Real.exp (t ^ 2 * ρ) ≤ Real.exp (t / 2) := Real.exp_le_exp.mpr hquad
      _ = (Real.exp (-(t / 2)))⁻¹ := by rw [Real.exp_neg, inv_inv]
      _ ≤ (1 - t / 2)⁻¹ := inv_anti₀ hpos hsub
      _ ≤ 1 + t := (inv_le_iff_one_le_mul₀' hpos).mpr (by nlinarith)
  have hpow : (1 - 1 / (1 + t)) ^ (1 + t) = (1 - 1 / (1 + t)) ^ t * (1 - 1 / (1 + t)) := by
    simpa only [add_comm 1 t] using Real.rpow_add_one h1α.ne' t
  have hpow_le : (1 - 1 / (1 + t)) ^ (1 + t) / t ≤ 1 / (1 + t) := by
    rw [hpow, show (1 - 1 / (1 + t)) ^ t * (1 - 1 / (1 + t)) / t =
      (1 - 1 / (1 + t)) ^ t * (1 / (1 + t)) by field_simp [ht_pos.ne', hα0.ne']; ring]
    exact mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one h1α.le (sub_le_self 1 (by positivity)) ht_pos.le)
  have harg : (1 + t - 1) * ((1 + t) * ρ - ρ) = t ^ 2 * ρ := by ring
  rw [harg, add_sub_cancel_left]
  calc Real.exp (t ^ 2 * ρ) / t * (1 - 1 / (1 + t)) ^ (1 + t)
      = Real.exp (t ^ 2 * ρ) * ((1 - 1 / (1 + t)) ^ (1 + t) / t) := by ring
    _ ≤ (1 + t) * (1 / (1 + t)) := by gcongr
    _ = 1 := mul_one_div_cancel hα0.ne'

/-- For `0 < ρ ≤ ε`, `zcdpDelta ρ ε` is bounded above by the second branch of
[BunSteinke2016, Lemma 3.6], `exp (-(ε - ρ) ^ 2 / (4 * ρ)) / (1 + (ε - ρ) / (2 * ρ))`. -/
theorem zcdpDelta_le_exp_sq_div {ρ ε : ℝ} (hρ : 0 < ρ) (hρε : ρ ≤ ε) :
    zcdpDelta ρ ε ≤
      ENNReal.ofReal (Real.exp (-((ε - ρ) ^ 2 / (4 * ρ))) / (1 + (ε - ρ) / (2 * ρ))) := by
  rcases hρε.eq_or_lt with rfl | hlt
  · simpa using zcdpDelta_self_le_one hρ
  set α := (ε + ρ) / (2 * ρ)
  have hα : 1 < α := (one_lt_div (by linarith)).mpr (by linarith)
  have ht : 0 < α - 1 := sub_pos.mpr hα
  have hα0 : 0 < α := zero_lt_one.trans hα
  have h1α : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  refine (zcdpDelta_le hα ρ ε).trans (ENNReal.ofReal_le_ofReal ?_)
  have hexp : (α - 1) * (α * ρ - ε) = -((ε - ρ) ^ 2 / (4 * ρ)) := by
    dsimp [α]; field_simp [hρ.ne']; ring
  have hα_eq : α = 1 + (ε - ρ) / (2 * ρ) := by dsimp [α]; field_simp [hρ.ne']; ring
  have hpow : (1 - 1 / α) ^ α = (1 - 1 / α) ^ (α - 1) * (1 - 1 / α) := by
    simpa only [sub_add_cancel] using Real.rpow_add_one h1α.ne' (α - 1)
  have hfac : 1 / (α - 1) * (1 - 1 / α) ^ α ≤ 1 / α := by
    rw [hpow, show 1 / (α - 1) * ((1 - 1 / α) ^ (α - 1) * (1 - 1 / α)) =
      (1 - 1 / α) ^ (α - 1) * (1 / α) by field_simp [ht.ne', hα0.ne']]
    exact mul_le_of_le_one_left (by positivity)
      (Real.rpow_le_one h1α.le (sub_le_self 1 (by positivity)) ht.le)
  rw [hexp, ← hα_eq]
  calc Real.exp (-((ε - ρ) ^ 2 / (4 * ρ))) / (α - 1) * (1 - 1 / α) ^ α
      = Real.exp (-((ε - ρ) ^ 2 / (4 * ρ))) * (1 / (α - 1) * (1 - 1 / α) ^ α) := by ring
    _ ≤ Real.exp (-((ε - ρ) ^ 2 / (4 * ρ))) * (1 / α) :=
        mul_le_mul_of_nonneg_left hfac (Real.exp_pos _).le
    _ = Real.exp (-((ε - ρ) ^ 2 / (4 * ρ))) / α := by ring

/-- For `0 < ρ ≤ ε`, `zcdpDelta ρ ε` is bounded above by (sharpens) the standard Bun–Steinke
`δ`-form `exp (-(ε - ρ) ^ 2 / (4 * ρ))` [CanonneKamathSteinke2020, eq. (16)]. -/
theorem zcdpDelta_le_exp_sq {ρ ε : ℝ} (hρ : 0 < ρ) (hρε : ρ ≤ ε) :
    zcdpDelta ρ ε ≤ ENNReal.ofReal (Real.exp (-((ε - ρ) ^ 2 / (4 * ρ)))) := by
  refine (zcdpDelta_le_exp_sq_div hρ hρε).trans (ENNReal.ofReal_le_ofReal ?_)
  have hden : 1 ≤ 1 + (ε - ρ) / (2 * ρ) := by
    linarith [div_nonneg (sub_nonneg.mpr hρε) (by positivity : (0 : ℝ) ≤ 2 * ρ)]
  exact div_le_self (Real.exp_pos _).le hden

/-- For `0 ≤ ρ` and `0 < δ`, `zcdpDelta ρ (ρ + 2 * √(ρ * log (1 / δ))) ≤ ofReal δ`
[BunSteinke2016, Proposition 1.3 and Lemma 3.5]. -/
theorem zcdpDelta_add_two_sqrt_le {ρ δ : ℝ} (hρ : 0 ≤ ρ) (hδ : 0 < δ) :
    zcdpDelta ρ (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) ≤ ENNReal.ofReal δ := by
  rcases hρ.eq_or_lt with rfl | hρ
  · set α : ℝ := 1 + 1 / δ
    have hα : 1 < α := lt_add_of_pos_right 1 (one_div_pos.mpr hδ)
    have hα0 : 0 < α := zero_lt_one.trans hα
    have h1α : 0 ≤ 1 - 1 / α := sub_nonneg.mpr ((div_le_one hα0).mpr hα.le)
    refine (zcdpDelta_le hα 0 _).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : (1 - 1 / α) ^ α ≤ 1 := Real.rpow_le_one h1α (sub_le_self 1 (by positivity)) hα0.le
    simpa only [zero_mul, Real.sqrt_zero, mul_zero, add_zero, sub_self, Real.exp_zero,
      show α - 1 = 1 / δ by dsimp [α]; ring, one_div_one_div] using
      mul_le_of_le_one_right hδ.le hpow
  refine (zcdpDelta_le_exp_sq hρ (by linarith [Real.sqrt_nonneg (ρ * Real.log (1 / δ))])).trans
    (ENNReal.ofReal_le_ofReal ((Real.le_log_iff_exp_le hδ).mp ?_))
  have hsq : ρ * Real.log (1 / δ) ≤ Real.sqrt (ρ * Real.log (1 / δ)) ^ 2 :=
    (le_total 0 (ρ * Real.log (1 / δ))).elim (fun h => (Real.sq_sqrt h).ge)
      fun h => h.trans (sq_nonneg _)
  rw [one_div, Real.log_inv] at hsq ⊢
  rw [neg_le, le_div_iff₀ (by positivity)]
  nlinarith

/-- The zCDP budget `ρ = (√(ε + log (1 / δ)) - √(log (1 / δ))) ^ 2` sufficient to guarantee
`(ε, ofReal δ)`-differential privacy for `0 ≤ ε` and `0 < δ` (and matching exact inverse
calibration on `0 < δ ≤ 1`) [BunSteinke2016, Lemma 3.5]. -/
@[expose] noncomputable def zcdpBudgetOfApproxDP (ε δ : ℝ) : ℝ :=
  (Real.sqrt (ε + Real.log (1 / δ)) - Real.sqrt (Real.log (1 / δ))) ^ 2

theorem zcdpBudgetOfApproxDP_nonneg (ε δ : ℝ) : 0 ≤ zcdpBudgetOfApproxDP ε δ :=
  sq_nonneg _

theorem zcdpBudgetOfApproxDP_pos {ε δ : ℝ} (hε : 0 < ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    0 < zcdpBudgetOfApproxDP ε δ := by
  have hL : 0 ≤ Real.log (1 / δ) := Real.log_nonneg (one_le_one_div hδ0 hδ1)
  have hlt : Real.sqrt (Real.log (1 / δ)) < Real.sqrt (ε + Real.log (1 / δ)) :=
    Real.sqrt_lt_sqrt hL (by linarith)
  exact sq_pos_of_pos (sub_pos.mpr hlt)

/-- Algebraic calibration identity for `zcdpBudgetOfApproxDP`: for `0 ≤ ε` and `0 < δ ≤ 1`,
`ρ + 2 * √(ρ * log (1 / δ)) = ε` where `ρ = zcdpBudgetOfApproxDP ε δ`
[BunSteinke2016, Lemma 3.5]. -/
theorem zcdpBudgetOfApproxDP_add_two_sqrt {ε δ : ℝ} (hε : 0 ≤ ε) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    zcdpBudgetOfApproxDP ε δ +
      2 * Real.sqrt (zcdpBudgetOfApproxDP ε δ * Real.log (1 / δ)) = ε := by
  set L := Real.log (1 / δ)
  have hL : 0 ≤ L := Real.log_nonneg (one_le_one_div hδ0 hδ1)
  set a := Real.sqrt (ε + L) - Real.sqrt L
  have ha : 0 ≤ a := sub_nonneg.mpr (Real.sqrt_le_sqrt (by linarith))
  have hsqrt : Real.sqrt (a ^ 2 * L) = a * Real.sqrt L := by
    rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]
  change a ^ 2 + 2 * Real.sqrt (a ^ 2 * L) = ε
  rw [hsqrt]
  have hsq : (a + Real.sqrt L) ^ 2 = ε + L := by
    rw [show a + Real.sqrt L = Real.sqrt (ε + L) by dsimp [a]; ring,
      Real.sq_sqrt (by linarith)]
  have hLsq : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL
  linarith

namespace ZeroConcentratedDP

section Basic

variable {D : Type u} {R : Type v} {R' : Type w} {Adj : D → D → Prop} {M : D → PMF R} {ρ : ℝ}

/-- Specializing `ρ`-zCDP to a fixed finite order `1 < α` gives `(α, ρ * α)`-RDP. -/
theorem toRenyi (h : ZeroConcentratedDP Adj M ρ) {α : ℝ} (hα : 1 < α) :
    RenyiDifferentiallyPrivate Adj M α (ρ * α) :=
  ⟨hα, mul_nonneg h.nonneg (zero_lt_one.trans hα).le, fun _ _ hxy => h.bound hxy hα⟩

/-- `ρ`-zCDP holds if and only if the mechanism is `(α, ρ * α)`-RDP for every `1 < α`. -/
theorem iff_forall_renyi :
    ZeroConcentratedDP Adj M ρ ↔
      ∀ ⦃α : ℝ⦄, 1 < α → RenyiDifferentiallyPrivate Adj M α (ρ * α) := by
  refine ⟨fun h _ hα => h.toRenyi hα, fun h => ⟨?_, fun _ _ hxy _ hα => (h hα).bound hxy⟩⟩
  have h2 := (h one_lt_two).budget
  linarith

/-- `0`-zCDP forces adjacent inputs to produce identical output distributions. -/
theorem eq_of_zero (h : ZeroConcentratedDP Adj M 0) {x y : D} (hxy : Adj x y) : M x = M y := by
  have h0 : Probability.PMF.renyiDiv 2 (M x) (M y) = 0 :=
    le_antisymm (by simpa using h.bound hxy one_lt_two) zero_le
  exact (Probability.PMF.renyiDiv_eq_zero_iff one_lt_two (M x) (M y)).mp h0

/-- Zero-concentrated differential privacy is monotone in the privacy parameter `ρ`. -/
theorem mono {ρ' : ℝ} (h : ZeroConcentratedDP Adj M ρ) (hρ : ρ ≤ ρ') :
    ZeroConcentratedDP Adj M ρ' :=
  ⟨h.nonneg.trans hρ, fun _ _ hxy _ hα =>
    (h.bound hxy hα).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hρ (zero_lt_one.trans hα).le))⟩

/-- Zero-concentrated differential privacy is antitone in the adjacency relation. -/
theorem mono_adj {Adj' : D → D → Prop} (h : ZeroConcentratedDP Adj M ρ)
    (hAdj : ∀ ⦃x y⦄, Adj' x y → Adj x y) : ZeroConcentratedDP Adj' M ρ :=
  ⟨h.nonneg, fun _ _ hxy => h.bound (hAdj hxy)⟩

/-- Precomposing a mechanism with a map sending `Adj'`-adjacent datasets to `Adj`-adjacent ones
preserves `ρ`-zCDP. -/
theorem comp {D' : Type*} {Adj' : D' → D' → Prop} (h : ZeroConcentratedDP Adj M ρ)
    (f : D' → D) (hf : ∀ ⦃x y⦄, Adj' x y → Adj (f x) (f y)) :
    ZeroConcentratedDP Adj' (M ∘ f) ρ :=
  ⟨h.nonneg, fun _ _ hxy => h.bound (hf hxy)⟩

/-- A constant mechanism satisfies `0`-zCDP relative to any adjacency relation. -/
theorem const (p : PMF R) : ZeroConcentratedDP Adj (fun _ => p) 0 :=
  ⟨le_rfl, fun _ _ _ _ _ => by simp⟩

/-- **Post-processing** [BunSteinke2016, Lemma 1.8 and Lemma 2.3]: applying a Markov kernel `K`
preserves `ρ`-zCDP. -/
theorem bind (h : ZeroConcentratedDP Adj M ρ) (K : R → PMF R') :
    ZeroConcentratedDP Adj (fun x => (M x).bind K) ρ :=
  iff_forall_renyi.mpr fun _ hα => (h.toRenyi hα).bind K

/-- Deterministic post-processing preserves `ρ`-zCDP [BunSteinke2016, Lemma 1.8]. -/
theorem map (h : ZeroConcentratedDP Adj M ρ) (f : R → R') :
    ZeroConcentratedDP Adj (fun x => (M x).map f) ρ :=
  iff_forall_renyi.mpr fun _ hα => (h.toRenyi hα).map f

end Basic

section Composition

variable {D : Type u} {R₁ R₂ R : Type v} {Adj : D → D → Prop} {ρ₁ ρ₂ : ℝ}

/-- **Adaptive sequential composition** [BunSteinke2016, Lemma 1.7 and Lemma 2.3]: running a
`ρ₁`-zCDP mechanism `M₁` followed by an adaptively chosen `ρ₂`-zCDP mechanism `M₂ r₁` (`0 ≤ ρ₂`)
and releasing both outputs is `(ρ₁ + ρ₂)`-zCDP. -/
theorem bind_pair {M₁ : D → PMF R₁} {M₂ : R₁ → D → PMF R₂}
    (hρ₂ : 0 ≤ ρ₂)
    (h₁ : ZeroConcentratedDP Adj M₁ ρ₁)
    (h₂ : ∀ r₁, ZeroConcentratedDP Adj (M₂ r₁) ρ₂) :
    ZeroConcentratedDP Adj
      (fun x => do
        let r₁ ← M₁ x
        let r₂ ← M₂ r₁ x
        return (r₁, r₂)) (ρ₁ + ρ₂) := by
  refine iff_forall_renyi.mpr fun α hα => ?_
  have hcomp := (h₁.toRenyi hα).bind_pair
    (mul_nonneg hρ₂ (zero_lt_one.trans hα).le) (fun r₁ => (h₂ r₁).toRenyi hα)
  rwa [← add_mul] at hcomp

/-- Non-adaptive composition [BunSteinke2016, Lemma 1.7]: releasing the outputs of two
independent `ρ₁`- and `ρ₂`-zCDP mechanisms is `(ρ₁ + ρ₂)`-zCDP. -/
theorem prod {M₁ : D → PMF R₁} {M₂ : D → PMF R₂}
    (h₁ : ZeroConcentratedDP Adj M₁ ρ₁) (h₂ : ZeroConcentratedDP Adj M₂ ρ₂) :
    ZeroConcentratedDP Adj
      (fun x => do
        let r₁ ← M₁ x
        let r₂ ← M₂ x
        return (r₁, r₂)) (ρ₁ + ρ₂) :=
  bind_pair (M₂ := fun _ => M₂) h₂.nonneg h₁ fun _ => h₂

/-- **`k`-fold adaptive sequential composition** [BunSteinke2016, Lemma 2.3]: if round `i < k` is
`ρ i`-zCDP (`0 ≤ ρ i`) for every history of length `i`, then the `k`-round transcript is
`(∑ i < k, ρ i)`-zCDP. -/
theorem adaptiveComposition {M : List R → D → PMF R} {ρ : ℕ → ℝ}
    (k : ℕ) (hρ : ∀ i < k, 0 ≤ ρ i)
    (h : ∀ history : List R,
      history.length < k → ZeroConcentratedDP Adj (M history) (ρ history.length)) :
    ZeroConcentratedDP Adj (Privacy.adaptiveComposition M k) (∑ i ∈ Finset.range k, ρ i) := by
  refine iff_forall_renyi.mpr fun α hα => ?_
  have hcomp := RenyiDifferentiallyPrivate.adaptiveComposition (ε := fun i => ρ i * α) hα k
    (fun i hi => mul_nonneg (hρ i hi) (zero_lt_one.trans hα).le)
    (fun history hlen => (h history hlen).toRenyi hα)
  rwa [← Finset.sum_mul] at hcomp

/-- Products of local randomizers under `HammingAdjacent`: if `0 ≤ ρ` and each coordinate
randomizer `M i` is `ρ`-zCDP against arbitrary changes of its own input, their independent
product is `ρ`-zCDP for `HammingAdjacent`. -/
theorem pi {ι X Y : Type*} [Fintype ι] [Finite Y] {M : ι → X → PMF Y} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (h : ∀ i, ZeroConcentratedDP (fun _ _ => True) (M i) ρ) :
    ZeroConcentratedDP HammingAdjacent
      (fun x => Probability.PMF.pi fun i => M i (x i)) ρ :=
  iff_forall_renyi.mpr fun _ hα =>
    RenyiDifferentiallyPrivate.pi hα (mul_nonneg hρ (zero_lt_one.trans hα).le)
      fun i => (h i).toRenyi hα

end Composition

section GroupPrivacy

variable {D : Type u} {R : Type v} {Adj : D → D → Prop} {M : D → PMF R} {ρ : ℝ}

/-- **Group privacy for `ρ`-zCDP** [BunSteinke2016, Definition 5.1, Proposition 1.9, and
Proposition 5.3 at `ξ = 0`]: for any `ℕ`-valued distance `dist` whose zero-distance pairs agree
and whose distance-`(k + 1)` pairs pass through an intermediate dataset at distance at most `k`
and `Adj`-adjacent to the target, a `ρ`-zCDP mechanism for `Adj` satisfies `(k ^ 2 * ρ)`-zCDP
for `dist x y ≤ k`. -/
theorem dist_le {dist : D → D → ℕ}
    (h0 : ∀ ⦃x y⦄, dist x y = 0 → x = y)
    (hstep : ∀ ⦃k : ℕ⦄ ⦃x y⦄, dist x y = k + 1 → ∃ z, dist x z ≤ k ∧ Adj z y)
    (h : ZeroConcentratedDP Adj M ρ) (k : ℕ) :
    ZeroConcentratedDP (fun x y => dist x y ≤ k) M ((k : ℝ) ^ 2 * ρ) := by
  induction k with
  | zero =>
    refine ⟨by simp, fun x y hxy α _ => ?_⟩
    obtain rfl := h0 (Nat.le_zero.mp hxy)
    simp
  | succ k ih =>
    have hρ : 0 ≤ ρ := h.nonneg
    refine ⟨by positivity, fun x y hxy α hα => ?_⟩
    rcases Nat.lt_or_eq_of_le hxy with hlt | heq
    · refine (ih.bound (Nat.lt_succ_iff.mp hlt) hα).trans (ENNReal.ofReal_le_ofReal ?_)
      have hsq : (k : ℝ) ^ 2 ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by
        have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
        nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq hρ)
        (zero_lt_one.trans hα).le
    · rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · obtain ⟨z, hxz, hzy⟩ := hstep heq
        obtain rfl := h0 (Nat.le_zero.mp hxz)
        simpa using h.bound hzy hα
      · have hk1 : (1 : ℝ) < (k + 1 : ℕ) := by exact_mod_cast Nat.succ_lt_succ hkpos
        obtain ⟨z, hxz, hzy⟩ := hstep heq
        set m : ℝ := ((k + 1 : ℕ) : ℝ)
        have hm_sub : m - 1 = (k : ℝ) := by dsimp [m]; push_cast; ring
        have hmα : 1 < m * α := by nlinarith
        have hmα1 : 0 < m * α - 1 := sub_pos.mpr hmα
        have hm1 : 0 < m - 1 := sub_pos.mpr hk1
        have hβ : 1 < (m * α - 1) / (m - 1) := (one_lt_div hm1).mpr (by nlinarith)
        have hcoeff : 0 ≤ m * α / (m * α - 1) := div_nonneg (by positivity) hmα1.le
        calc Probability.PMF.renyiDiv α (M x) (M y)
            ≤ ENNReal.ofReal (m * α / (m * α - 1)) *
                Probability.PMF.renyiDiv ((m * α - 1) / (m - 1)) (M x) (M z) +
                Probability.PMF.renyiDiv (m * α) (M z) (M y) :=
              Probability.PMF.renyiDiv_le_mul_renyiDiv_add hα hk1 (M x) (M y) (M z)
          _ ≤ ENNReal.ofReal (m * α / (m * α - 1)) *
                ENNReal.ofReal (((k : ℝ) ^ 2 * ρ) * ((m * α - 1) / (m - 1))) +
                ENNReal.ofReal (ρ * (m * α)) :=
              add_le_add (mul_le_mul_right (ih.bound hxz hβ) _) (h.bound hzy hmα)
          _ = ENNReal.ofReal (m ^ 2 * ρ * α) := by
              rw [← ENNReal.ofReal_mul hcoeff,
                ← ENNReal.ofReal_add (mul_nonneg hcoeff (by positivity)) (by positivity)]
              congr 1
              rw [hm_sub]
              have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hkpos.ne'
              field_simp [hmα1.ne', hk_ne]
              have hm_cast : m = (k : ℝ) + 1 := by dsimp [m]; push_cast; rfl
              rw [hm_cast]
              ring

/-- **Group privacy for `ρ`-zCDP under Hamming distance** [BunSteinke2016, Definition 5.1,
Proposition 1.9, and Proposition 5.3 at `ξ = 0`]: a `ρ`-zCDP mechanism for `HammingAdjacent`
satisfies `(k ^ 2 * ρ)`-zCDP for datasets at Hamming distance at most `k`. -/
theorem hammingDist_le {ι X : Type*} [Fintype ι] [DecidableEq X]
    {M : (ι → X) → PMF R} {ρ : ℝ}
    (h : ZeroConcentratedDP HammingAdjacent M ρ) (k : ℕ) :
    ZeroConcentratedDP (fun x y => hammingDist x y ≤ k) M ((k : ℝ) ^ 2 * ρ) :=
  h.dist_le (fun _ _ hxy => hammingDist_eq_zero.mp hxy)
    (fun _ _ _ hxy => exists_hammingDist_le_and_hammingAdjacent hxy.le) k

end GroupPrivacy

section Conversions

variable {D : Type u} {R : Type v} {Adj : D → D → Prop} {M : D → PMF R} {ρ : ℝ}

/-- **Sharp conversion from zCDP to approximate DP** [CanonneKamathSteinke2020, Corollary 13,
eq. (15)]: if `M` is `ρ`-zCDP, then for every `ε : ℝ`, `M` is `(ε, zcdpDelta ρ ε)`-differentially
private. -/
theorem differentiallyPrivate_sharp (ε : ℝ) (h : ZeroConcentratedDP Adj M ρ) :
    DifferentiallyPrivate Adj M ε (zcdpDelta ρ ε) := by
  rw [DifferentiallyPrivate.iff_hockeyStick_le]
  intro x y hxy
  refine le_iInf fun α => le_iInf fun hα => ?_
  simpa only [mul_comm ρ α] using
    DifferentiallyPrivate.iff_hockeyStick_le.mp ((h.toRenyi hα).differentiallyPrivate_sharp ε) hxy

/-- **Conversion from zCDP to approximate DP** [BunSteinke2016, Proposition 1.3 and Lemma 3.5]:
if `M` is `ρ`-zCDP, then for every `0 < δ`, `M` is
`(ρ + 2 * √(ρ * log (1 / δ)), ofReal δ)`-differentially private. -/
theorem differentiallyPrivate {δ : ℝ} (hδ : 0 < δ) (h : ZeroConcentratedDP Adj M ρ) :
    DifferentiallyPrivate Adj M (ρ + 2 * Real.sqrt (ρ * Real.log (1 / δ))) (ENNReal.ofReal δ) :=
  (h.differentiallyPrivate_sharp _).mono le_rfl (zcdpDelta_add_two_sqrt_le h.nonneg hδ)

/-- **Inverse calibration from approximate DP to zCDP** [BunSteinke2016, Lemma 3.5]: for `0 ≤ ε`
and `0 < δ`, any mechanism satisfying `zcdpBudgetOfApproxDP ε δ`-zCDP is
`(ε, ofReal δ)`-DP. -/
theorem differentiallyPrivate_of_zcdpBudgetOfApproxDP {ε δ : ℝ} (hε : 0 ≤ ε) (hδ : 0 < δ)
    (h : ZeroConcentratedDP Adj M (zcdpBudgetOfApproxDP ε δ)) :
    DifferentiallyPrivate Adj M ε (ENNReal.ofReal δ) := by
  rcases le_total δ 1 with hδ1 | h1δ
  · simpa only [zcdpBudgetOfApproxDP_add_two_sqrt hε hδ hδ1] using h.differentiallyPrivate hδ
  · exact DifferentiallyPrivate.iff_hockeyStick_le.mpr fun _ _ _ =>
      (Probability.PMF.hockeyStick_le_one _ _ _).trans (ENNReal.one_le_ofReal.mpr h1δ)

end Conversions

end ZeroConcentratedDP

section FromPureDP

variable {D : Type u} {R : Type v} {Adj : D → D → Prop} {M : D → PMF R} {ε : ℝ}

/-- **Pure-DP to zCDP conversion** [BunSteinke2016, Proposition 1.4 and Proposition 3.3]: any pure
`(ε, 0)`-differentially private mechanism for a symmetric adjacency relation satisfies
`(ε ^ 2 / 2)`-zCDP. -/
theorem DifferentiallyPrivate.zeroConcentratedDP_of_pure
    (hAdj : ∀ ⦃x y⦄, Adj x y → Adj y x)
    (h : DifferentiallyPrivate Adj M ε 0) :
    ZeroConcentratedDP Adj M (ε ^ 2 / 2) := by
  refine ⟨by positivity, fun x y hxy α hα => ?_⟩
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp ε) := by
    calc (1 : ℝ≥0∞) = ∑' r, M x r := (M x).tsum_coe.symm
      _ ≤ ∑' r, ENNReal.ofReal (Real.exp ε) * M y r :=
          tsum_le_tsum (DifferentiallyPrivate.iff_apply_le.mp h hxy)
      _ = ENNReal.ofReal (Real.exp ε) := by rw [ENNReal.tsum_mul_left, (M y).tsum_coe, mul_one]
  have hε : 0 ≤ ε :=
    Real.one_le_exp_iff.mp ((ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).mp
      (ENNReal.ofReal_one ▸ h1))
  simpa only [show ε ^ 2 / 2 * α = α * ε ^ 2 / 2 by ring] using
    (h.renyiDifferentiallyPrivate_of_pure hAdj hε hα).bound hxy

end FromPureDP

end Cslib.Privacy
