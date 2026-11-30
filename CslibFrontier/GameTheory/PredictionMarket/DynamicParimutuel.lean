/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.PredictionMarket.ScoringRules
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pennock's Dynamic Parimutuel Market (DPM)

This module formalizes the share-ratio **Dynamic Parimutuel Market (DPM)** introduced by Pennock
(2004) and presented in [PennockSami2007, §26.4.2, pp. 664–665].

Unlike market scoring rules (which pay a fixed `$1` per winning share), a dynamic parimutuel market
splits the entire wager pool `C(q)` equally among all `q ω` shares of the winning outcome `ω`,
yielding a per-share winning payout `dpmPayoffPerShare κ q ω = C(q) / q ω`. The share-ratio cost
function

  `dpmCost κ q = κ * Real.sqrt (∑ j, q j ^ 2)`

with instantaneous price vector `dpmPrice κ q ω = κ * q ω / Real.sqrt (∑ j, q j ^ 2)` satisfies:

* **Share-ratio proportionality** (`dpmPrice_mul_eq`, `dpmPrice_div_dpmPrice`):
  `p_j / p_k = q_j / q_k` for all `j, k`.
* **PDE uniqueness** (`dpmCost_unique_of_shareRatio`, `dpmCost_unique_of_homog`,
  `dpmCost_unique_of_impliedProb_sum`): `dpmCost κ` is the unique differentiable cost function on
  the positive orthant satisfying the share-ratio constraint `p_j / p_k = q_j / q_k` together with
  the parimutuel probability-sum / Euler degree-1 homogeneity condition
  `∑ j, q_j * p_j = C(q)` (equivalently `∑ j, p_j / (C(q) / q_j) = 1`).
* **Natural `κ = 1` normalization** (`dpmPrice_one_lt_one`, `one_lt_dpmPayoffPerShare_one`): when
  `κ = 1`, `2 ≤ |Ω|`, and `∀ j, 0 < q j`, every instantaneous price lies strictly in `(0, 1)` and
  every winning payoff per share is strictly greater than `1`.
* **Convexity and no arbitrage** (`dpmCost_subgradient_le`, `convexOn_dpmCost`, `dpmCost_add_le`,
  `dpm_no_arbitrage`): `dpmCost κ` is convex and subadditive, and no trade `q₁ → q₂` in the
  positive orthant can yield nonnegative net payoff in every outcome with strictly positive payoff
  in any outcome.
* **Winning wagers never lose money** (`dpm_winning_wager_nonneg`, `dpm_winning_wager_pos`):
  purchasing `δ > 0` shares of outcome `ω` costs at most `κ * δ` (`< κ * δ` if any other outcome
  has nonzero shares), while the final payoff per winning share is always at least `κ` regardless
  of arbitrary subsequent trades by other participants.
* **Bounded market-maker loss** (`dpmMarketMakerLoss_eq`, `dpmMarketMakerLoss_le`): initializing
  the pool with shares `q₀` and `C(q₀)` dollars bounds the market maker's worst-case loss strictly
  below `C(q₀)` (indeed `≤ C(q₀) - κ * q₀ ω`) across any finite sequence of trades.

## Main definitions

* `Cslib.GameTheory.PredictionMarket.dpmCost`: share-ratio cost function
  `κ * Real.sqrt (∑ j, q j ^ 2)` [PennockSami2007, §26.4.2, p. 665].
* `Cslib.GameTheory.PredictionMarket.dpmPrice`: instantaneous DPM price vector
  `κ * q ω / Real.sqrt (∑ j, q j ^ 2)` [PennockSami2007, §26.4.2, p. 665].
* `Cslib.GameTheory.PredictionMarket.dpmPayoffPerShare`: parimutuel winning payout per share
  `dpmCost κ q / q ω`.
* `Cslib.GameTheory.PredictionMarket.dpmImpliedProb`: parimutuel implied probability
  `dpmPrice κ q ω / dpmPayoffPerShare κ q ω`.
* `Cslib.GameTheory.PredictionMarket.dpmTraderNetPayoff`,
  `Cslib.GameTheory.PredictionMarket.dpmMarketMakerLoss`: net trader profit and market-maker loss
  in a dynamic parimutuel market.

## Main results

* `Cslib.GameTheory.PredictionMarket.hasFDerivAt_dpmCost`,
  `Cslib.GameTheory.PredictionMarket.hasDerivAt_dpmCost_update`: gradient and coordinate partial
  derivatives of `dpmCost κ` [PennockSami2007, §26.4.2, p. 665].
* `Cslib.GameTheory.PredictionMarket.dpmPrice_mul_eq`,
  `Cslib.GameTheory.PredictionMarket.dpmPrice_div_dpmPrice`,
  `Cslib.GameTheory.PredictionMarket.sum_mul_dpmPrice`,
  `Cslib.GameTheory.PredictionMarket.dpmImpliedProb_mem_probSimplex`: share-ratio identity, Euler
  identity, and unit-sum implied probabilities.
* `Cslib.GameTheory.PredictionMarket.dpmCost_unique_of_shareRatio`,
  `Cslib.GameTheory.PredictionMarket.dpmCost_unique_of_homog`,
  `Cslib.GameTheory.PredictionMarket.dpmCost_unique_of_impliedProb_sum`: uniqueness of the
  share-ratio DPM cost function [PennockSami2007, §26.4.2, p. 665].
* `Cslib.GameTheory.PredictionMarket.dpmPrice_one_lt_one`,
  `Cslib.GameTheory.PredictionMarket.one_lt_dpmPayoffPerShare_one`: `κ = 1` price `< 1` and
  payoff `> 1` bounds [PennockSami2007, §26.4.2, p. 665].
* `Cslib.GameTheory.PredictionMarket.dpmCost_subgradient_le`,
  `Cslib.GameTheory.PredictionMarket.convexOn_dpmCost`,
  `Cslib.GameTheory.PredictionMarket.dpmCost_add_le`,
  `Cslib.GameTheory.PredictionMarket.dpm_no_arbitrage`: convexity, subadditivity, and
  arbitrage-freeness [PennockSami2007, §26.4.2, p. 665].
* `Cslib.GameTheory.PredictionMarket.dpm_winning_wager_nonneg`,
  `Cslib.GameTheory.PredictionMarket.dpm_winning_wager_pos`: wagers on the correct outcome can
  never lose money regardless of subsequent trading [PennockSami2007, §26.4.2, p. 665].
* `Cslib.GameTheory.PredictionMarket.dpmMarketMakerLoss_eq`,
  `Cslib.GameTheory.PredictionMarket.dpmMarketMakerLoss_le`,
  `Cslib.GameTheory.PredictionMarket.dpmMarketMakerLoss_seq_le`: exact market-maker loss and
  `≤ C(q₀)` worst-case bound [PennockSami2007, §26.4.2, p. 665].

## References

* [D. M. Pennock, R. Sami, *Computational Aspects of Prediction Markets*, Chapter 26 of
  *Algorithmic Game Theory*, §26.4.2, pp. 664–665][PennockSami2007]
-/

public section

open Finset Matrix Set

namespace Cslib.GameTheory.PredictionMarket

section DPM

variable {Ω : Type*} [Fintype Ω]

/-- Pennock's **share-ratio Dynamic Parimutuel Market (DPM) cost function**:
`C(q) = κ * Real.sqrt (∑ j, q j ^ 2)` [PennockSami2007, §26.4.2, p. 665]. -/
noncomputable def dpmCost (κ : ℝ) (q : Ω → ℝ) : ℝ :=
  κ * Real.sqrt (∑ j, q j ^ 2)

/-- Instantaneous **DPM price function** `∂C / ∂q_ω`:
`p_ω(q) = κ * q ω / Real.sqrt (∑ j, q j ^ 2)` [PennockSami2007, §26.4.2, p. 665]. -/
noncomputable def dpmPrice (κ : ℝ) (q : Ω → ℝ) (ω : Ω) : ℝ :=
  κ * q ω / Real.sqrt (∑ j, q j ^ 2)

/-- Parimutuel payoff per winning share of outcome `ω` at terminal share vector `q`:
the total wager pool `dpmCost κ q` divided equally among all `q ω` winning shares
[PennockSami2007, §26.4.2, pp. 664–665]. -/
noncomputable def dpmPayoffPerShare (κ : ℝ) (q : Ω → ℝ) (ω : Ω) : ℝ :=
  dpmCost κ q / q ω

/-- Implied parimutuel probability of outcome `ω`: instantaneous price divided by winning payoff per
share, `p_ω(q) / (C(q) / q_ω)`. -/
noncomputable def dpmImpliedProb (κ : ℝ) (q : Ω → ℝ) (ω : Ω) : ℝ :=
  dpmPrice κ q ω / dpmPayoffPerShare κ q ω

/-- Net payoff to a trader moving the DPM from `q₁` to `q₂` and holding the acquired bundle
`q₂ - q₁` until outcome `ω` realizes at final pool state `q₂`. -/
noncomputable def dpmTraderNetPayoff (κ : ℝ) (q₁ q₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  (q₂ ω - q₁ ω) * dpmPayoffPerShare κ q₂ ω - (dpmCost κ q₂ - dpmCost κ q₁)

/-- Net loss of a DPM market maker who initializes the pool with share allocation `q₀` and
subsidy `C(q₀)` when trading finishes at share vector `q_T` and outcome `ω` realizes
[PennockSami2007, §26.4.2, p. 665]. -/
noncomputable def dpmMarketMakerLoss (κ : ℝ) (q₀ qT : Ω → ℝ) (ω : Ω) : ℝ :=
  (qT ω - q₀ ω) * dpmPayoffPerShare κ qT ω - (dpmCost κ qT - dpmCost κ q₀)

@[simp]
theorem dpmCost_apply (κ : ℝ) (q : Ω → ℝ) :
    dpmCost κ q = κ * Real.sqrt (∑ j, q j ^ 2) := by
  rfl

@[simp]
theorem dpmPrice_apply (κ : ℝ) (q : Ω → ℝ) (ω : Ω) :
    dpmPrice κ q ω = κ * q ω / Real.sqrt (∑ j, q j ^ 2) := by
  rfl

@[simp]
theorem dpmPayoffPerShare_apply (κ : ℝ) (q : Ω → ℝ) (ω : Ω) :
    dpmPayoffPerShare κ q ω = dpmCost κ q / q ω := by
  rfl

@[simp]
theorem dpmImpliedProb_apply (κ : ℝ) (q : Ω → ℝ) (ω : Ω) :
    dpmImpliedProb κ q ω = dpmPrice κ q ω / dpmPayoffPerShare κ q ω := by
  rfl

@[simp]
theorem dpmTraderNetPayoff_apply (κ : ℝ) (q₁ q₂ : Ω → ℝ) (ω : Ω) :
    dpmTraderNetPayoff κ q₁ q₂ ω =
      (q₂ ω - q₁ ω) * dpmPayoffPerShare κ q₂ ω - (dpmCost κ q₂ - dpmCost κ q₁) := by
  rfl

@[simp]
theorem dpmMarketMakerLoss_apply (κ : ℝ) (q₀ qT : Ω → ℝ) (ω : Ω) :
    dpmMarketMakerLoss κ q₀ qT ω =
      (qT ω - q₀ ω) * dpmPayoffPerShare κ qT ω - (dpmCost κ qT - dpmCost κ q₀) := by
  rfl

private theorem sum_sq_pos_of_ne_zero {q : Ω → ℝ} (hq : q ≠ 0) : 0 < ∑ j, q j ^ 2 := by
  obtain ⟨ω₀, hω₀⟩ := Function.ne_iff.mp hq
  exact sum_pos' (fun j _ => sq_nonneg (q j)) ⟨ω₀, mem_univ _, sq_pos_of_ne_zero hω₀⟩

private theorem sum_sq_pos_of_pos [Nonempty Ω] {q : Ω → ℝ} (hq : ∀ j, 0 < q j) :
    0 < ∑ j, q j ^ 2 :=
  sum_pos (fun j _ => sq_pos_of_pos (hq j)) univ_nonempty

private theorem cauchy_schwarz_finset (u v : Ω → ℝ) :
    (∑ j, u j * v j) ^ 2 ≤ (∑ j, u j ^ 2) * (∑ j, v j ^ 2) := by
  have hlag : 0 ≤ ∑ i : Ω, ∑ j : Ω, (u i * v j - u j * v i) ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hexpand (i : Ω) : ∑ j : Ω, (u i * v j - u j * v i) ^ 2 =
      u i ^ 2 * (∑ j, v j ^ 2) - 2 * (u i * v i) * (∑ j, u j * v j) +
        v i ^ 2 * (∑ j, u j ^ 2) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp only [hexpand, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum] at hlag
  linarith

private theorem dotProduct_le_mul_sqrt (u v : Ω → ℝ) :
    u ⬝ᵥ v ≤ Real.sqrt (∑ j, u j ^ 2) * Real.sqrt (∑ j, v j ^ 2) := by
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ => sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (cauchy_schwarz_finset u v)

/-- Positive homogeneity of degree `1`: scaling all shares by `t ≥ 0` scales `dpmCost κ` by `t`. -/
theorem dpmCost_smul (κ : ℝ) {t : ℝ} (ht : 0 ≤ t) (q : Ω → ℝ) :
    dpmCost κ (t • q) = t * dpmCost κ q := by
  simp only [dpmCost_apply, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum,
    Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]
  ring

/-- **Share-ratio proportionality** [PennockSami2007, §26.4.2, p. 665]: instantaneous DPM prices
are proportional to outstanding shares (`p_j * q_k = p_k * q_j`). -/
theorem dpmPrice_mul_eq (κ : ℝ) (q : Ω → ℝ) (j k : Ω) :
    dpmPrice κ q j * q k = dpmPrice κ q k * q j := by
  simp only [dpmPrice_apply]
  ring

/-- Ratio form of share-ratio proportionality: `p_j / p_k = q_j / q_k` whenever `κ ≠ 0`, `q ≠ 0`,
and `q k ≠ 0` [PennockSami2007, §26.4.2, p. 665]. -/
theorem dpmPrice_div_dpmPrice {κ : ℝ} (hκ : κ ≠ 0) {q : Ω → ℝ} (hq : q ≠ 0)
    (j : Ω) {k : Ω} (hk : q k ≠ 0) :
    dpmPrice κ q j / dpmPrice κ q k = q j / q k := by
  have hsqrt : Real.sqrt (∑ i, q i ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sum_sq_pos_of_ne_zero hq)).ne'
  simp only [dpmPrice_apply]
  field_simp [hκ, hk, hsqrt]

/-- **Euler degree-1 identity for DPM**: `∑ j, q j * dpmPrice κ q j = dpmCost κ q`. -/
theorem sum_mul_dpmPrice (κ : ℝ) (q : Ω → ℝ) :
    ∑ j, q j * dpmPrice κ q j = dpmCost κ q := by
  by_cases hq : q = 0
  · subst hq; simp [dpmPrice, dpmCost]
  · have hpos := sum_sq_pos_of_ne_zero hq
    have hsqrt : Real.sqrt (∑ j, q j ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [dpmPrice_apply, dpmCost_apply]
    have hrewrite : ∑ j : Ω, q j * (κ * q j / Real.sqrt (∑ i, q i ^ 2)) =
        κ * (∑ j, q j ^ 2) / Real.sqrt (∑ i, q i ^ 2) := by
      rw [mul_sum, sum_div]
      exact sum_congr rfl fun j _ => by ring
    rw [hrewrite, div_eq_iff hsqrt, mul_assoc, Real.mul_self_sqrt hpos.le]

/-- Closed-form implied probability in a share-ratio DPM: `dpmImpliedProb κ q ω = q ω ^ 2 / ∑ q²`,
independent of `κ ≠ 0`. -/
theorem dpmImpliedProb_eq {κ : ℝ} (hκ : κ ≠ 0) {q : Ω → ℝ} (hq : q ≠ 0) (ω : Ω) :
    dpmImpliedProb κ q ω = q ω ^ 2 / ∑ j, q j ^ 2 := by
  have hpos := sum_sq_pos_of_ne_zero hq
  have hsqrt : Real.sqrt (∑ j, q j ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : Real.sqrt (∑ j, q j ^ 2) * Real.sqrt (∑ j, q j ^ 2) = ∑ j, q j ^ 2 :=
    Real.mul_self_sqrt hpos.le
  simp only [dpmImpliedProb_apply, dpmPrice_apply, dpmPayoffPerShare_apply, dpmCost_apply]
  field_simp [hκ, hsqrt, hpos.ne']
  nlinarith [hsq]

/-- Implied DPM probabilities form a probability distribution in `probSimplex Ω`
(`∑ ω, p_ω / (C(q) / q_ω) = 1`). -/
theorem dpmImpliedProb_mem_probSimplex {κ : ℝ} (hκ : κ ≠ 0) {q : Ω → ℝ} (hq : q ≠ 0) :
    dpmImpliedProb κ q ∈ probSimplex Ω := by
  have hpos := sum_sq_pos_of_ne_zero hq
  refine isMixedStrategy_iff.2 ⟨fun ω => ?_, ?_⟩
  · rw [dpmImpliedProb_eq hκ hq ω]
    exact div_nonneg (sq_nonneg _) hpos.le
  · simp only [dpmImpliedProb_eq hκ hq, ← sum_div]
    exact div_self hpos.ne'

/-! ### Gradient and PDE uniqueness (§26.4.2, p. 665) -/

/-- Fréchet derivative of the squared Euclidean norm `x ↦ ∑ j, x j ^ 2` on `Ω → ℝ`. -/
theorem hasFDerivAt_sum_sq (q : Ω → ℝ) :
    HasFDerivAt (fun x : Ω → ℝ => ∑ j, x j ^ 2) (dotCLM (fun j => 2 * q j)) q := by
  have hterm (j : Ω) : HasFDerivAt (fun x : Ω → ℝ => x j ^ 2)
      ((2 * q j) • ContinuousLinearMap.proj (R := ℝ) j) q := by
    have hp : HasFDerivAt (fun x : Ω → ℝ => x j) (ContinuousLinearMap.proj (R := ℝ) j) q :=
      hasFDerivAt_apply j q
    have hc := (hasDerivAt_pow 2 (q j)).comp_hasFDerivAt q hp
    simpa only [Function.comp_def, Nat.cast_ofNat, Nat.reduceSub, pow_one] using hc
  have hfs : HasFDerivAt (fun x : Ω → ℝ => ∑ j : Ω, x j ^ 2)
      (∑ j : Ω, (2 * q j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Ω => ℝ) j) q := by
    simpa only [Finset.sum_fn] using HasFDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hterm j
  refine hfs.congr_fderiv ?_
  ext v
  simp only [dotCLM_apply, dotProduct, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  exact sum_congr rfl fun j _ => by ring

/-- Coordinate partial derivative from a `dotCLM` Fréchet derivative on `Ω → ℝ`. -/
theorem hasDerivAt_update_of_hasFDerivAt_dotCLM [DecidableEq Ω] {f : (Ω → ℝ) → ℝ} {g q : Ω → ℝ}
    (hf : HasFDerivAt f (dotCLM g) q) (ω : Ω) :
    HasDerivAt (fun t : ℝ => f (Function.update q ω t)) (g ω) (q ω) := by
  have hupd : HasDerivAt (fun t : ℝ => Function.update q ω t) (Pi.single ω (1 : ℝ)) (q ω) :=
    hasDerivAt_pi.2 fun i => by
      rcases eq_or_ne i ω with rfl | h
      · simpa only [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' (q i)
      · simpa only [Function.update_of_ne h, Pi.single_eq_of_ne h] using
          hasDerivAt_const (q ω) (q i)
  have hf' : HasFDerivAt f (dotCLM g) (Function.update q ω (q ω)) := by
    simpa only [Function.update_eq_self] using hf
  simpa only [Function.comp_def, dotCLM_apply, single_dotProduct, one_mul] using
    hf'.comp_hasDerivAt (q ω) hupd

/-- **Gradient identity for DPM** [PennockSami2007, §26.4.2, p. 665]: for `q ≠ 0`, the Fréchet
derivative of `dpmCost κ` at `q` is `v ↦ v ⬝ᵥ dpmPrice κ q`. -/
theorem hasFDerivAt_dpmCost (κ : ℝ) {q : Ω → ℝ} (hq : q ≠ 0) :
    HasFDerivAt (dpmCost κ) (dotCLM (dpmPrice κ q)) q := by
  have hpos := sum_sq_pos_of_ne_zero hq
  have hsqrt : Real.sqrt (∑ j, q j ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hroot : HasFDerivAt (fun x : Ω → ℝ => Real.sqrt (∑ j, x j ^ 2))
      ((1 / (2 * Real.sqrt (∑ j, q j ^ 2))) • dotCLM (fun j => 2 * q j)) q := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_sqrt hpos.ne').comp_hasFDerivAt q (hasFDerivAt_sum_sq q)
  refine (hroot.const_mul κ).congr_fderiv ?_
  ext v
  simp only [dotCLM_apply, dotProduct, dpmPrice_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, mul_sum]
  exact sum_congr rfl fun j _ => by field_simp [hsqrt]

/-- Coordinate partial derivative of `dpmCost κ`: `∂C / ∂q_ω = dpmPrice κ q ω` for `q ≠ 0`
[PennockSami2007, §26.4.2, p. 665]. -/
theorem hasDerivAt_dpmCost_update [DecidableEq Ω] (κ : ℝ) {q : Ω → ℝ} (hq : q ≠ 0) (ω : Ω) :
    HasDerivAt (fun t : ℝ => dpmCost κ (Function.update q ω t)) (dpmPrice κ q ω) (q ω) :=
  hasDerivAt_update_of_hasFDerivAt_dotCLM (hasFDerivAt_dpmCost κ hq) ω

/-- **Uniqueness of the share-ratio DPM cost function** [PennockSami2007, §26.4.2, p. 665]:
any differentiable cost function `C` on the positive orthant `U = {q | ∀ j, 0 < q j}` whose
gradient `p(q)` satisfies the share-ratio constraint `p_j * q_k = p_k * q_j` and the parimutuel
Euler identity `∑ j, q_j * p_j = C(q)` must equal `dpmCost κ` (with gradient `dpmPrice κ`) for a
unique constant `κ : ℝ`. -/
theorem dpmCost_unique_of_shareRatio [Nonempty Ω] {C : (Ω → ℝ) → ℝ} {p : (Ω → ℝ) → Ω → ℝ}
    (hdiff : ∀ q : Ω → ℝ, (∀ j, 0 < q j) → HasFDerivAt C (dotCLM (p q)) q)
    (hratio : ∀ q : Ω → ℝ, (∀ j, 0 < q j) → ∀ j k, p q j * q k = p q k * q j)
    (heuler : ∀ q : Ω → ℝ, (∀ j, 0 < q j) → ∑ j, q j * p q j = C q) :
    ∃! κ : ℝ, ∀ q : Ω → ℝ, (∀ j, 0 < q j) → C q = dpmCost κ q ∧ p q = dpmPrice κ q := by
  let h : (Ω → ℝ) → ℝ := fun q => C q / Real.sqrt (∑ j, q j ^ 2)
  let q₁ : Ω → ℝ := fun _ => 1
  have hq₁ : ∀ j, 0 < q₁ j := fun _ => zero_lt_one
  refine ⟨h q₁, fun q hq => ?_, fun κ' hκ' => ?_⟩
  · have hconst : h q = h q₁ := by
      let γ : ℝ → Ω → ℝ := fun t => (1 - t) • q₁ + t • q
      have hγ_pos : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, 0 < γ t j := fun t ht j => by
        simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · simpa only [sub_zero, one_mul, zero_mul, add_zero] using hq₁ j
        · exact add_pos_of_nonneg_of_pos
            (mul_nonneg (sub_nonneg.mpr ht.2) (hq₁ j).le) (mul_pos ht0 (hq j))
      have hγ_deriv (t : ℝ) : HasDerivAt γ (q - q₁) t := by
        refine hasDerivAt_pi.2 fun j => ?_
        have h1 : HasDerivAt (fun s : ℝ => (1 - s) * q₁ j) (-q₁ j) t := by
          simpa using ((hasDerivAt_id' t).const_sub 1).mul_const (q₁ j)
        have h2 : HasDerivAt (fun s : ℝ => s * q j) (q j) t := by
          simpa using (hasDerivAt_id' t).mul_const (q j)
        have hadd := h1.fun_add h2
        simpa only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
          show -q₁ j + q j = q j - q₁ j by ring] using hadd
      have hcomp_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s => h (γ s)) 0 t := fun t ht => by
        set x : Ω → ℝ := γ t
        have hx : ∀ j, 0 < x j := hγ_pos t ht
        have hxne : x ≠ 0 := fun h0 => (hx (Classical.arbitrary Ω)).ne' (congrFun h0 _)
        have hxpos := sum_sq_pos_of_pos hx
        have hxsqrt_pos : 0 < Real.sqrt (∑ j, x j ^ 2) := Real.sqrt_pos.mpr hxpos
        have hdC : HasDerivAt (fun s => C (γ s)) ((q - q₁) ⬝ᵥ p x) t := by
          simpa only [Function.comp_def, dotCLM_apply] using
            (hdiff x hx).comp_hasDerivAt t (hγ_deriv t)
        have hdN : HasDerivAt (fun s => Real.sqrt (∑ j, γ s j ^ 2))
            ((q - q₁) ⬝ᵥ dpmPrice 1 x) t := by
          have hnorm : HasFDerivAt (fun y : Ω → ℝ => Real.sqrt (∑ j, y j ^ 2))
              (dotCLM (dpmPrice 1 x)) x := by
            have := hasFDerivAt_dpmCost 1 hxne
            have hfun : dpmCost (Ω := Ω) 1 = fun y : Ω → ℝ => Real.sqrt (∑ j, y j ^ 2) := by
              funext y; simp [dpmCost]
            rwa [hfun] at this
          simpa only [Function.comp_def, dotCLM_apply] using
            hnorm.comp_hasDerivAt t (hγ_deriv t)
        refine (hdC.div hdN hxsqrt_pos.ne').congr_deriv ?_
        have hnum : ((q - q₁) ⬝ᵥ p x) * Real.sqrt (∑ k, x k ^ 2) -
            C x * ((q - q₁) ⬝ᵥ dpmPrice 1 x) = 0 := by
          simp only [dotProduct, dpmPrice_apply, one_mul, sum_mul, mul_sum, ← sum_sub_distrib]
          refine sum_eq_zero fun j _ => ?_
          have hsum_zero : p x j * (∑ k, x k ^ 2) - C x * x j = 0 := by
            rw [← heuler x hx, mul_sum, sum_mul, ← sum_sub_distrib]
            exact sum_eq_zero fun k _ => by
              have hjk := hratio x hx j k
              calc p x j * x k ^ 2 - x k * p x k * x j
                  = (p x j * x k - p x k * x j) * x k := by ring
                _ = 0 := by rw [hjk, sub_self, zero_mul]
          have hsq : Real.sqrt (∑ k, x k ^ 2) ^ 2 = ∑ k, x k ^ 2 :=
            Real.sq_sqrt hxpos.le
          field_simp [hxsqrt_pos.ne']
          rw [mul_zero, hsq, hsum_zero, mul_zero]
        rw [hnum, zero_div]
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s => h (γ s)) (fun _ => (0 : ℝ))
        zero_lt_one (fun t ht => (hcomp_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hcomp_deriv t ⟨ht.1.le, ht.2.le⟩)
      have hγ0 : γ 0 = q₁ := by simp [γ]
      have hγ1 : γ 1 = q := by simp [γ]
      rw [hγ0, hγ1, sub_zero, div_one] at hc
      linarith
    have hpos := sum_sq_pos_of_pos hq
    have hsqrt_pos : 0 < Real.sqrt (∑ j, q j ^ 2) := Real.sqrt_pos.mpr hpos
    have hCq : C q = dpmCost (h q₁) q := by
      rw [dpmCost_apply, ← hconst]
      exact (div_mul_cancel₀ (C q) hsqrt_pos.ne').symm
    refine ⟨hCq, funext fun ω => ?_⟩
    have hsum_eq : p q ω * (∑ k, q k ^ 2) = C q * q ω := by
      rw [← heuler q hq, mul_sum, sum_mul]
      exact sum_congr rfl fun k _ => by
        calc p q ω * q k ^ 2 = (p q ω * q k) * q k := by ring
          _ = (p q k * q ω) * q k := by rw [hratio q hq ω k]
          _ = q k * p q k * q ω := by ring
    rw [hCq, dpmCost_apply] at hsum_eq
    have hsq : Real.sqrt (∑ k, q k ^ 2) * Real.sqrt (∑ k, q k ^ 2) = ∑ k, q k ^ 2 :=
      Real.mul_self_sqrt hpos.le
    rw [dpmPrice_apply, eq_div_iff hsqrt_pos.ne']
    apply mul_right_cancel₀ hsqrt_pos.ne'
    calc p q ω * Real.sqrt (∑ k, q k ^ 2) * Real.sqrt (∑ k, q k ^ 2)
        = p q ω * (∑ k, q k ^ 2) := by rw [mul_assoc, hsq]
      _ = h q₁ * Real.sqrt (∑ k, q k ^ 2) * q ω := hsum_eq
      _ = h q₁ * q ω * Real.sqrt (∑ k, q k ^ 2) := by ring
  · have h1 := (hκ' q₁ hq₁).1
    have hsqrt_pos : 0 < Real.sqrt (∑ j, q₁ j ^ 2) := Real.sqrt_pos.mpr (sum_sq_pos_of_pos hq₁)
    rw [dpmCost_apply] at h1
    change κ' = C q₁ / Real.sqrt (∑ j, q₁ j ^ 2)
    rw [h1, mul_div_cancel_right₀ _ hsqrt_pos.ne']

/-- Uniqueness of the share-ratio DPM from positive homogeneity `C(t • q) = t * C(q)` and
share-ratio proportionality [PennockSami2007, §26.4.2, p. 665]. -/
theorem dpmCost_unique_of_homog [Nonempty Ω] {C : (Ω → ℝ) → ℝ} {p : (Ω → ℝ) → Ω → ℝ}
    (hdiff : ∀ q : Ω → ℝ, (∀ j, 0 < q j) → HasFDerivAt C (dotCLM (p q)) q)
    (hratio : ∀ q : Ω → ℝ, (∀ j, 0 < q j) → ∀ j k, p q j * q k = p q k * q j)
    (hhomog : ∀ q : Ω → ℝ, (∀ j, 0 < q j) → ∀ t : ℝ, 0 < t → C (t • q) = t * C q) :
    ∃! κ : ℝ, ∀ q : Ω → ℝ, (∀ j, 0 < q j) → C q = dpmCost κ q ∧ p q = dpmPrice κ q := by
  refine dpmCost_unique_of_shareRatio hdiff hratio fun q hq => ?_
  have hd_lhs : HasDerivAt (fun t : ℝ => C (t • q)) (q ⬝ᵥ p q) 1 := by
    have hsmul : HasDerivAt (fun t : ℝ => t • q) q 1 :=
      hasDerivAt_pi.2 fun j => by
        simpa only [Pi.smul_apply, smul_eq_mul, one_mul] using
          (hasDerivAt_id' (1 : ℝ)).mul_const (q j)
    have hdiff1 : HasFDerivAt C (dotCLM (p q)) ((1 : ℝ) • q) := by
      simpa only [one_smul] using hdiff q hq
    simpa only [Function.comp_def, dotCLM_apply] using hdiff1.comp_hasDerivAt 1 hsmul
  have hd_rhs : HasDerivAt (fun t : ℝ => C (t • q)) (C q) 1 := by
    have hev : (fun t : ℝ => C (t • q)) =ᶠ[nhds (1 : ℝ)] fun t : ℝ => t * C q :=
      Filter.eventually_of_mem (Ioi_mem_nhds zero_lt_one) fun t ht => hhomog q hq t ht
    have hlin : HasDerivAt (fun t : ℝ => t * C q) (C q) 1 := by
      simpa only [one_mul] using (hasDerivAt_id' (1 : ℝ)).mul_const (C q)
    exact hlin.congr_of_eventuallyEq hev
  simpa only [dotProduct] using hd_lhs.unique hd_rhs

/-- Uniqueness of the share-ratio DPM from the parimutuel implied-probability condition
`∑ j, p_j / (C(q) / q_j) = 1` and share-ratio proportionality [PennockSami2007, §26.4.2, p. 665]. -/
theorem dpmCost_unique_of_impliedProb_sum [Nonempty Ω] {C : (Ω → ℝ) → ℝ} {p : (Ω → ℝ) → Ω → ℝ}
    (hdiff : ∀ q : Ω → ℝ, (∀ j, 0 < q j) → HasFDerivAt C (dotCLM (p q)) q)
    (hratio : ∀ q : Ω → ℝ, (∀ j, 0 < q j) → ∀ j k, p q j * q k = p q k * q j)
    (hCne : ∀ q : Ω → ℝ, (∀ j, 0 < q j) → C q ≠ 0)
    (hprob : ∀ q : Ω → ℝ, (∀ j, 0 < q j) → ∑ j, p q j / (C q / q j) = 1) :
    ∃! κ : ℝ, ∀ q : Ω → ℝ, (∀ j, 0 < q j) → C q = dpmCost κ q ∧ p q = dpmPrice κ q := by
  refine dpmCost_unique_of_shareRatio hdiff hratio fun q hq => ?_
  have h1 := hprob q hq
  have hrew : ∑ j, p q j / (C q / q j) = (∑ j, q j * p q j) / C q := by
    rw [sum_div]
    exact sum_congr rfl fun j _ => by
      rw [div_div_eq_mul_div, mul_comm]
  rw [hrew, div_eq_one_iff_eq (hCne q hq)] at h1
  exact h1

/-! ### Natural `κ = 1` normalization, convexity, and no-arbitrage (§26.4.2, p. 665) -/

/-- **Natural `κ = 1` price bound** [PennockSami2007, §26.4.2, p. 665]: with `κ = 1`, `2 ≤ |Ω|`,
and strictly positive shares on every outcome, every instantaneous DPM price lies strictly in
`(0, 1)`. -/
theorem dpmPrice_one_lt_one (hcard : 2 ≤ Fintype.card Ω) {q : Ω → ℝ} (hq : ∀ j, 0 < q j) (ω : Ω) :
    0 < dpmPrice 1 q ω ∧ dpmPrice 1 q ω < 1 := by
  classical
  have : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  have hpos := sum_sq_pos_of_pos hq
  have hsqrt_pos : 0 < Real.sqrt (∑ j, q j ^ 2) := Real.sqrt_pos.mpr hpos
  obtain ⟨j, hj⟩ : ∃ j : Ω, j ≠ ω := by
    by_contra! hall
    have hsub : (univ : Finset Ω) ⊆ {ω} := fun r _ => mem_singleton.mpr (hall r)
    have hle1 : Fintype.card Ω ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_singleton ω)
    omega
  have hlt_sq : q ω ^ 2 < ∑ k, q k ^ 2 := by
    have hsum := Finset.add_sum_erase Finset.univ (fun k => q k ^ 2) (mem_univ ω)
    have hrem : 0 < ∑ k ∈ Finset.univ.erase ω, q k ^ 2 :=
      sum_pos' (fun k _ => sq_nonneg _) ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, sq_pos_of_pos (hq j)⟩
    linarith
  refine ⟨by rw [dpmPrice_apply, one_mul]; exact div_pos (hq ω) hsqrt_pos, ?_⟩
  rw [dpmPrice_apply, one_mul, div_lt_one hsqrt_pos]
  exact (Real.lt_sqrt (hq ω).le).mpr hlt_sq

/-- **Natural `κ = 1` payoff bound** [PennockSami2007, §26.4.2, p. 665]: with `κ = 1`, `2 ≤ |Ω|`,
and strictly positive shares on every outcome, the winning payoff per share of every outcome is
strictly greater than `1` (and satisfies `dpmPrice 1 q ω * dpmPayoffPerShare 1 q ω = 1`). -/
theorem one_lt_dpmPayoffPerShare_one (hcard : 2 ≤ Fintype.card Ω) {q : Ω → ℝ}
    (hq : ∀ j, 0 < q j) (ω : Ω) :
    1 < dpmPayoffPerShare 1 q ω := by
  have : Nonempty Ω := Fintype.card_pos_iff.mp (by omega)
  have hp := dpmPrice_one_lt_one hcard hq ω
  have hprod : dpmPrice 1 q ω * dpmPayoffPerShare 1 q ω = 1 := by
    have hsqrt : Real.sqrt (∑ j, q j ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (sum_sq_pos_of_pos hq)).ne'
    simp only [dpmPrice_apply, dpmPayoffPerShare_apply, dpmCost_apply, one_mul]
    field_simp [(hq ω).ne', hsqrt]
  nlinarith

/-- First-order subgradient inequality for `dpmCost κ` (`0 ≤ κ`, `q₁ ≠ 0`). -/
theorem dpmCost_subgradient_le {κ : ℝ} (hκ : 0 ≤ κ) {q₁ : Ω → ℝ} (hq₁ : q₁ ≠ 0) (q₂ : Ω → ℝ) :
    dpmCost κ q₁ + (q₂ - q₁) ⬝ᵥ dpmPrice κ q₁ ≤ dpmCost κ q₂ := by
  have hpos := sum_sq_pos_of_ne_zero hq₁
  have hsqrt : 0 < Real.sqrt (∑ j, q₁ j ^ 2) := Real.sqrt_pos.mpr hpos
  have hdot : (q₂ - q₁) ⬝ᵥ dpmPrice κ q₁ =
      κ * (q₁ ⬝ᵥ q₂) / Real.sqrt (∑ j, q₁ j ^ 2) - dpmCost κ q₁ := by
    rw [sub_dotProduct]
    have h1 : q₁ ⬝ᵥ dpmPrice κ q₁ = dpmCost κ q₁ := sum_mul_dpmPrice κ q₁
    have h2 : q₂ ⬝ᵥ dpmPrice κ q₁ = κ * (q₁ ⬝ᵥ q₂) / Real.sqrt (∑ j, q₁ j ^ 2) := by
      simp only [dotProduct, dpmPrice_apply, mul_sum, sum_div]
      exact sum_congr rfl fun j _ => by ring
    rw [h1, h2]
  rw [hdot, add_sub_cancel, dpmCost_apply]
  have hcs := dotProduct_le_mul_sqrt q₁ q₂
  have hmul : κ * (q₁ ⬝ᵥ q₂) ≤ κ * (Real.sqrt (∑ j, q₁ j ^ 2) * Real.sqrt (∑ j, q₂ j ^ 2)) :=
    mul_le_mul_of_nonneg_left hcs hκ
  rw [div_le_iff₀ hsqrt]
  linarith

/-- Subadditivity of `dpmCost κ` for `0 ≤ κ` (Euclidean triangle inequality). -/
theorem dpmCost_add_le {κ : ℝ} (hκ : 0 ≤ κ) (q₁ q₂ : Ω → ℝ) :
    dpmCost κ (q₁ + q₂) ≤ dpmCost κ q₁ + dpmCost κ q₂ := by
  simp only [dpmCost_apply, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ hκ
  have hcs := dotProduct_le_mul_sqrt q₁ q₂
  have h1 : 0 ≤ ∑ j, q₁ j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have h2 : 0 ≤ ∑ j, q₂ j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ?_⟩
  have hexp : ∑ j : Ω, (q₁ + q₂) j ^ 2 =
      (∑ j, q₁ j ^ 2) + 2 * (q₁ ⬝ᵥ q₂) + (∑ j, q₂ j ^ 2) := by
    have h : ∀ j : Ω, (q₁ + q₂) j ^ 2 = q₁ j ^ 2 + 2 * (q₁ j * q₂ j) + q₂ j ^ 2 := fun j => by
      simp only [Pi.add_apply]; ring
    simp only [h, sum_add_distrib, ← mul_sum, dotProduct]
  rw [hexp, add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2]
  linarith

/-- Global convexity of `dpmCost κ` on `ℝ^Ω` for `0 ≤ κ`. -/
theorem convexOn_dpmCost {κ : ℝ} (hκ : 0 ≤ κ) :
    ConvexOn ℝ (Set.univ : Set (Ω → ℝ)) (dpmCost κ) := by
  refine ⟨convex_univ, fun q₁ _ q₂ _ a b ha hb _ => ?_⟩
  simpa only [dpmCost_smul κ ha, dpmCost_smul κ hb, smul_eq_mul] using
    dpmCost_add_le hκ (a • q₁) (b • q₂)

/-- **Arbitrage-freeness of the share-ratio DPM** [PennockSami2007, §26.4.2, p. 665]: no trade
`q₁ → q₂` in the positive orthant can guarantee nonnegative net payoff in every outcome while
achieving strictly positive net payoff in any outcome (if every state has nonnegative net payoff,
every state has zero net payoff). -/
theorem dpm_no_arbitrage [Nonempty Ω] {κ : ℝ} (hκ : 0 < κ) {q₁ q₂ : Ω → ℝ}
    (hq₁ : ∀ j, 0 < q₁ j) (hq₂ : ∀ j, 0 < q₂ j)
    (hnn : ∀ ω, 0 ≤ dpmTraderNetPayoff κ q₁ q₂ ω) :
    ∀ ω, dpmTraderNetPayoff κ q₁ q₂ ω = 0 := by
  have hS₁ : 0 < ∑ j, q₁ j ^ 2 := sum_sq_pos_of_pos hq₁
  have hS₂ : 0 < ∑ j, q₂ j ^ 2 := sum_sq_pos_of_pos hq₂
  have hC₁ : 0 < dpmCost κ q₁ := mul_pos hκ (Real.sqrt_pos.mpr hS₁)
  have hC₂ : 0 < dpmCost κ q₂ := mul_pos hκ (Real.sqrt_pos.mpr hS₂)
  have hsimp (ω : Ω) : dpmTraderNetPayoff κ q₁ q₂ ω =
      dpmCost κ q₁ - q₁ ω * dpmCost κ q₂ / q₂ ω := by
    simp only [dpmTraderNetPayoff_apply, dpmPayoffPerShare_apply]
    field_simp [(hq₂ ω).ne']
    ring
  have hle_ratio (ω : Ω) : q₁ ω / dpmCost κ q₁ ≤ q₂ ω / dpmCost κ q₂ := by
    have h0 := hnn ω
    rw [hsimp ω] at h0
    have hmul : q₁ ω * dpmCost κ q₂ ≤ dpmCost κ q₁ * q₂ ω := by
      have := (div_le_iff₀ (hq₂ ω)).mp (sub_nonneg.mp h0)
      linarith
    exact (div_le_div_iff₀ hC₁ hC₂).mpr (by linarith)
  have hsq_le (ω : Ω) : (q₁ ω / dpmCost κ q₁) ^ 2 ≤ (q₂ ω / dpmCost κ q₂) ^ 2 :=
    sq_le_sq.mpr (by
      rw [abs_of_pos (div_pos (hq₁ ω) hC₁), abs_of_pos (div_pos (hq₂ ω) hC₂)]
      exact hle_ratio ω)
  have hsum_eq (q : Ω → ℝ) (hq : ∀ j, 0 < q j) :
      ∑ ω, (q ω / dpmCost κ q) ^ 2 = 1 / κ ^ 2 := by
    have hS : 0 < ∑ j, q j ^ 2 := sum_sq_pos_of_pos hq
    simp only [div_pow, ← sum_div, dpmCost_apply, mul_pow, Real.sq_sqrt hS.le]
    field_simp [hκ.ne', hS.ne']
  have hsum_diff : ∑ ω : Ω, ((q₂ ω / dpmCost κ q₂) ^ 2 - (q₁ ω / dpmCost κ q₁) ^ 2) = 0 := by
    rw [sum_sub_distrib, hsum_eq q₂ hq₂, hsum_eq q₁ hq₁, sub_self]
  have heq_sq := (sum_eq_zero_iff_of_nonneg fun ω _ => sub_nonneg.mpr (hsq_le ω)).mp hsum_diff
  intro ω
  have hω_sq : (q₂ ω / dpmCost κ q₂) ^ 2 = (q₁ ω / dpmCost κ q₁) ^ 2 :=
    sub_eq_zero.mp (heq_sq ω (mem_univ ω))
  have hω_ratio : q₂ ω / dpmCost κ q₂ = q₁ ω / dpmCost κ q₁ := by
    have h1 := div_pos (hq₁ ω) hC₁
    have h2 := div_pos (hq₂ ω) hC₂
    nlinarith
  rw [hsimp ω, sub_eq_zero]
  have hcross := (div_eq_div_iff hC₂.ne' hC₁.ne').mp hω_ratio
  exact (eq_div_iff (hq₂ ω).ne').mpr (by linarith)

/-! ### Non-loss for winning wagers and bounded market-maker loss (§26.4.2, p. 665) -/

/-- Buying `δ ≥ 0` additional shares of a single outcome `ω` costs at most `κ * δ`. -/
theorem dpmCost_update_sub_le [DecidableEq Ω] {κ : ℝ} (hκ : 0 ≤ κ) (q : Ω → ℝ) (ω : Ω)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    dpmCost κ (Function.update q ω (q ω + δ)) - dpmCost κ q ≤ κ * δ := by
  have hS : 0 ≤ ∑ j, q j ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hupd_sum : ∑ j : Ω, Function.update q ω (q ω + δ) j ^ 2 =
      (∑ j, q j ^ 2) + 2 * δ * q ω + δ ^ 2 := by
    rw [← Finset.add_sum_erase univ _ (mem_univ ω), ← Finset.add_sum_erase univ (fun j => q j ^ 2)
      (mem_univ ω), Function.update_self]
    have hrest : ∑ j ∈ univ.erase ω, Function.update q ω (q ω + δ) j ^ 2 =
        ∑ j ∈ univ.erase ω, q j ^ 2 :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [hrest]
    ring
  have hq_le : q ω ≤ Real.sqrt (∑ j, q j ^ 2) :=
    Real.le_sqrt_of_sq_le (single_le_sum (fun j _ => sq_nonneg (q j)) (mem_univ ω))
  have hsqrt_le : Real.sqrt (∑ j, Function.update q ω (q ω + δ) j ^ 2) ≤
      Real.sqrt (∑ j, q j ^ 2) + δ := by
    rw [hupd_sum]
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (Real.sqrt_nonneg _) hδ, ?_⟩
    rw [add_sq, Real.sq_sqrt hS]
    nlinarith
  simp only [dpmCost_apply, ← mul_sub]
  nlinarith

/-- Parimutuel winning payoff per share is always at least `κ` whenever `q_final ω > 0` and
`0 ≤ κ`. -/
theorem le_dpmPayoffPerShare {κ : ℝ} (hκ : 0 ≤ κ) {q : Ω → ℝ} {ω : Ω} (hω : 0 < q ω) :
    κ ≤ dpmPayoffPerShare κ q ω := by
  have hq_le : q ω ≤ Real.sqrt (∑ j, q j ^ 2) :=
    Real.le_sqrt_of_sq_le (single_le_sum (fun j _ => sq_nonneg (q j)) (mem_univ ω))
  rw [dpmPayoffPerShare_apply, dpmCost_apply, le_div_iff₀ hω]
  exact mul_le_mul_of_nonneg_left hq_le hκ

/-- **Wagers on the correct outcome can never lose money** [PennockSami2007, §26.4.2, p. 665]:
if a trader purchases `δ ≥ 0` shares of outcome `ω` at share vector `q` and holds to maturity, then
for *any* final pool state `qFinal` with `0 < qFinal ω` (regardless of arbitrary subsequent trades
by other participants), the winning payout `δ * dpmPayoffPerShare κ qFinal ω` is at least the
purchase cost `dpmCost κ (update q ω (q ω + δ)) - dpmCost κ q`. -/
theorem dpm_winning_wager_nonneg [DecidableEq Ω] {κ : ℝ} (hκ : 0 ≤ κ) (q : Ω → ℝ)
    {qFinal : Ω → ℝ} {ω : Ω} (hqF : 0 < qFinal ω) {δ : ℝ} (hδ : 0 ≤ δ) :
    dpmCost κ (Function.update q ω (q ω + δ)) - dpmCost κ q ≤
      δ * dpmPayoffPerShare κ qFinal ω := by
  have hcost := dpmCost_update_sub_le hκ q ω hδ
  have hpay := mul_le_mul_of_nonneg_left (le_dpmPayoffPerShare hκ hqF) hδ
  linarith

/-- Strict profit on a winning wager whenever `κ > 0`, `δ > 0`, and some other outcome `j ≠ ω`
has nonzero shares in the final pool state `qFinal` [PennockSami2007, §26.4.2, p. 665]. -/
theorem dpm_winning_wager_pos [DecidableEq Ω] {κ : ℝ} (hκ : 0 < κ) (q : Ω → ℝ)
    {qFinal : Ω → ℝ} {ω j : Ω} (hj : j ≠ ω) (hqF : 0 < qFinal ω) (hqFj : qFinal j ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    dpmCost κ (Function.update q ω (q ω + δ)) - dpmCost κ q <
      δ * dpmPayoffPerShare κ qFinal ω := by
  have hcost := dpmCost_update_sub_le hκ.le q ω hδ.le
  have hlt_sq : qFinal ω ^ 2 < ∑ k, qFinal k ^ 2 := by
    have hsum := Finset.add_sum_erase univ (fun k => qFinal k ^ 2) (mem_univ ω)
    have hrem : 0 < ∑ k ∈ univ.erase ω, qFinal k ^ 2 :=
      sum_pos' (fun k _ => sq_nonneg _)
        ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, sq_pos_of_ne_zero hqFj⟩
    linarith
  have hq_lt : qFinal ω < Real.sqrt (∑ k, qFinal k ^ 2) := (Real.lt_sqrt hqF.le).mpr hlt_sq
  have hpay_gt : κ < dpmPayoffPerShare κ qFinal ω := by
    rw [dpmPayoffPerShare_apply, dpmCost_apply, lt_div_iff₀ hqF]
    exact mul_lt_mul_of_pos_left hq_lt hκ
  have hmul : δ * κ < δ * dpmPayoffPerShare κ qFinal ω := mul_lt_mul_of_pos_left hpay_gt hδ
  linarith

/-- Exact market-maker loss identity for a DPM initialized with shares `q₀` and pool `C(q₀)`:
when trading ends at `qT` (`qT ω ≠ 0`) and outcome `ω` occurs, the market maker's net loss equals
`C(q₀) - q₀ ω * dpmPayoffPerShare κ qT ω` (the initial subsidy minus the payout on the market
maker's own initial shares) [PennockSami2007, §26.4.2, p. 665]. -/
theorem dpmMarketMakerLoss_eq (κ : ℝ) (q₀ qT : Ω → ℝ) {ω : Ω} (hω : qT ω ≠ 0) :
    dpmMarketMakerLoss κ q₀ qT ω =
      dpmCost κ q₀ - q₀ ω * dpmPayoffPerShare κ qT ω := by
  simp only [dpmMarketMakerLoss_apply, dpmPayoffPerShare_apply]
  field_simp [hω]
  ring

/-- **Worst-case DPM market-maker loss bound** [PennockSami2007, §26.4.2, p. 665]: initializing
with shares `q₀ ≥ 0` and `C(q₀)` dollars guarantees that the market maker's net loss is at most
`C(q₀) - κ * q₀ ω ≤ C(q₀)` for every terminal state `qT` with `0 < qT ω`. -/
theorem dpmMarketMakerLoss_le {κ : ℝ} (hκ : 0 ≤ κ) {q₀ qT : Ω → ℝ} {ω : Ω}
    (hq₀ : 0 ≤ q₀ ω) (hqT : 0 < qT ω) :
    dpmMarketMakerLoss κ q₀ qT ω ≤ dpmCost κ q₀ - κ * q₀ ω ∧
      dpmMarketMakerLoss κ q₀ qT ω ≤ dpmCost κ q₀ := by
  rw [dpmMarketMakerLoss_eq κ q₀ qT hqT.ne']
  have hpay := mul_le_mul_of_nonneg_left (le_dpmPayoffPerShare hκ hqT) hq₀
  have hnn : 0 ≤ κ * q₀ ω := mul_nonneg hκ hq₀
  constructor <;> linarith

/-- Sequential path-independent form of the DPM worst-case loss bound: across any `T` trades
`qs 0, …, qs T`, total trader payments telescope to `C(qs T) - C(qs 0)` and the market maker loses
at most `C(qs 0)` [PennockSami2007, §26.4.2, p. 665]. -/
theorem dpmMarketMakerLoss_seq_le {κ : ℝ} (hκ : 0 ≤ κ) (qs : ℕ → Ω → ℝ) (T : ℕ) {ω : Ω}
    (hq₀ : 0 ≤ qs 0 ω) (hqT : 0 < qs T ω) :
    (qs T ω - qs 0 ω) * dpmPayoffPerShare κ (qs T) ω -
        ∑ t ∈ range T, (dpmCost κ (qs (t + 1)) - dpmCost κ (qs t)) ≤
      dpmCost κ (qs 0) := by
  rw [sum_range_sub (fun t => dpmCost κ (qs t)) T]
  exact (dpmMarketMakerLoss_le hκ hq₀ hqT).2

end DPM

end Cslib.GameTheory.PredictionMarket
