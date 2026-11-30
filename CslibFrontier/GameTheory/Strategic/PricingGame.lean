/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Strategic.Payoff
public import Mathlib.Geometry.Convex.Set
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The two-seller discontinuous pricing game on `[0, 1]`

This module formalizes the two-seller, three-buyer discontinuous pricing game on `[0, 1]` of
[TardosVazirani2007], Section 1.3.5, Example 1.9 (Figure 1.3, pp. 13–14).

Two sellers simultaneously announce prices `p₁, p₂ ∈ [0, 1]` for identical zero-cost goods. Three
buyers `A`, `B`, and `C` each buy one unit at price at most `1`: buyer `A` has access only to
seller 1, buyer `C` only to seller 2, and buyer `B` buys from the cheaper seller (breaking ties in
favor of seller 1). Seller 1 earns `2 p₁` when `p₁ ≤ p₂` and `p₁` otherwise (`seller1Payoff`);
seller 2 earns `2 p₂` when `p₂ < p₁` and `p₂` otherwise (`seller2Payoff`).

## Main definitions

* `Cslib.GameTheory.PricingGame.seller1Payoff`, `Cslib.GameTheory.PricingGame.seller2Payoff`:
  seller revenues as functions of `(p₁, p₂)`.
* `Cslib.GameTheory.PricingGame.pricingGame`: the normal-form `PayoffGame Bool (fun _ => Icc 0 1)`.
* `Cslib.GameTheory.PricingGame.expectedPayoff₁Pure`,
  `Cslib.GameTheory.PricingGame.expectedPayoff₂Pure`,
  `Cslib.GameTheory.PricingGame.expectedPayoff₁`,
  `Cslib.GameTheory.PricingGame.expectedPayoff₂`,
  `Cslib.GameTheory.PricingGame.IsFiniteMixedNash`: finitely supported mixed strategies
  (`Convexity.StdSimplex ℝ (Set.Icc (0 : ℝ) 1)`) and finite-support mixed Nash equilibria.
* `Cslib.GameTheory.PricingGame.borelPayoff₁Pure`, `Cslib.GameTheory.PricingGame.borelPayoff₂Pure`,
  `Cslib.GameTheory.PricingGame.borelPayoff₁`, `Cslib.GameTheory.PricingGame.borelPayoff₂`,
  `Cslib.GameTheory.PricingGame.IsBorelMixedNash`: Borel probability-measure mixed strategies on
  `[0, 1]` and Borel mixed Nash equilibria.
* `Cslib.GameTheory.PricingGame.pricingEqMeasure`: the symmetric continuous probability measure on
  `[1 / 2, 1]` with CDF `F(p) = 2 - 1 / p` (density `1 / p²`), realized as the pushforward of
  Lebesgue measure on `[0, 1]` under `u ↦ (2 - u)⁻¹`.

## Main results

* `Cslib.GameTheory.PricingGame.not_exists_isPureNash`: `pricingGame` has **no pure Nash
  equilibrium** ([TardosVazirani2007], Example 1.9, p. 14).
* `Cslib.GameTheory.PricingGame.not_exists_isFiniteMixedNash`: `pricingGame` has **no finitely
  supported mixed Nash equilibrium** (for any `σ₁, σ₂ : Convexity.StdSimplex ℝ (Set.Icc 0 1)`).
* `Cslib.GameTheory.PricingGame.isBorelMixedNash_pricingEqMeasure`: over general Borel probability
  measures on `[0, 1]`, `(pricingEqMeasure, pricingEqMeasure)` **is** a symmetric mixed Nash
  equilibrium with expected payoff `1` for both sellers, establishing both pure/mixed deviation
  optimality (`IsBorelMixedNash.borelPayoff₁_le`, `IsBorelMixedNash.borelPayoff₂_le`).

## Source note

[TardosVazirani2007], Example 1.9 (p. 14) asserts that this pricing game has no Nash equilibrium
even in mixed strategies. As established here, nonexistence holds for pure strategies and for all
finitely supported mixed strategies, whereas the game does admit the continuous atomless mixed Nash
equilibrium `pricingEqMeasure` (CDF `F(p) = 2 - 1 / p` on `[1 / 2, 1]`, where ties occur with
probability `0`).

## References

* [É. Tardos and V. V. Vazirani, *Basic Solution Concepts and Computational
  Issues*][TardosVazirani2007], Section 1.3.5, Example 1.9, pp. 13–14.
-/

public section

namespace Cslib.GameTheory.PricingGame

open MeasureTheory Set

/-! ### Payoffs, normal-form game, and nonexistence of pure Nash equilibria -/

/-- Seller 1's revenue in the pricing game of [TardosVazirani2007], Example 1.9 (p. 14): buyer `A`
always buys from seller 1, and buyer `B` buys from seller 1 iff `p₁ ≤ p₂`. -/
@[expose] noncomputable def seller1Payoff (p₁ p₂ : ℝ) : ℝ :=
  if p₁ ≤ p₂ then 2 * p₁ else p₁

/-- Seller 2's revenue in the pricing game of [TardosVazirani2007], Example 1.9 (p. 14): buyer `C`
always buys from seller 2, and buyer `B` buys from seller 2 iff `p₂ < p₁`. -/
@[expose] noncomputable def seller2Payoff (p₁ p₂ : ℝ) : ℝ :=
  if p₂ < p₁ then 2 * p₂ else p₂

/-- The two-seller discontinuous pricing game on `[0, 1]` ([TardosVazirani2007], Example 1.9,
p. 14), with `false` denoting seller 1 and `true` denoting seller 2. -/
@[expose] noncomputable def pricingGame : PayoffGame Bool (fun _ => Set.Icc (0 : ℝ) 1) where
  payoff b s := match b with
    | false => seller1Payoff (s false : ℝ) (s true : ℝ)
    | true => seller2Payoff (s false : ℝ) (s true : ℝ)

/-- **Nonexistence of pure Nash equilibria** ([TardosVazirani2007], Example 1.9, p. 14): the
two-seller pricing game on `[0, 1]` admits no pure Nash equilibrium. -/
theorem not_exists_isPureNash : ¬ ∃ s : Bool → Set.Icc (0 : ℝ) 1, pricingGame.IsPureNash s := by
  rintro ⟨s, hs⟩
  set p₁ : ℝ := (s false : ℝ)
  set p₂ : ℝ := (s true : ℝ)
  have hp₁ : p₁ ∈ Icc (0 : ℝ) 1 := (s false).property
  have hp₂ : p₂ ∈ Icc (0 : ℝ) 1 := (s true).property
  have hbr₁ : ∀ x : Icc (0 : ℝ) 1, seller1Payoff (x : ℝ) p₂ ≤ seller1Payoff p₁ p₂ := fun x => by
    simpa [pricingGame, p₁, p₂] using hs false x
  have hbr₂ : ∀ y : Icc (0 : ℝ) 1, seller2Payoff p₁ (y : ℝ) ≤ seller2Payoff p₁ p₂ := fun y => by
    simpa [pricingGame, p₁, p₂] using hs true y
  by_cases hhalf : 1 / 2 < p₁
  · -- Seller 2 can undercut `p₁` to `(1 / 2 + p₁) / 2` and earn strictly more than `1`.
    let y' : Icc (0 : ℝ) 1 := ⟨(1 / 2 + p₁) / 2, by constructor <;> linarith [hp₁.1, hp₁.2]⟩
    have hy'_lt : (y' : ℝ) < p₁ := by dsimp only [y']; linarith
    have hy'_gt : 1 < seller2Payoff p₁ (y' : ℝ) := by
      simp only [seller2Payoff, hy'_lt, ↓reduceIte, y']; linarith
    have hp₂_gt : 1 < seller2Payoff p₁ p₂ := hy'_gt.trans_le (hbr₂ y')
    have hp₂_lt : p₂ < p₁ := by
      by_contra hle
      simp only [seller2Payoff, hle, ↓reduceIte] at hp₂_gt
      linarith [hp₂.2]
    have h2p₂ : 1 < 2 * p₂ := by
      simpa only [seller2Payoff, hp₂_lt, ↓reduceIte] using hp₂_gt
    -- Seller 1 currently earns `p₁ ≤ 1`, but matching `p₂` earns `2 * p₂ > 1`.
    have h1_cur : seller1Payoff p₁ p₂ = p₁ := by
      simp [seller1Payoff, not_le.2 hp₂_lt]
    have h1_dev := hbr₁ (s true)
    have h1_match : seller1Payoff p₂ p₂ = 2 * p₂ := by simp [seller1Payoff]
    change seller1Payoff p₂ p₂ ≤ seller1Payoff p₁ p₂ at h1_dev
    linarith [hp₁.2]
  · -- For `p₁ ≤ 1 / 2`, seller 2's unique best response is `p₂ = 1`, then seller 1 raises to `1`.
    push Not at hhalf
    have h2_at_one : seller2Payoff p₁ 1 = 1 := by
      simp [seller2Payoff, not_lt.2 (by linarith : p₁ ≤ 1)]
    have h2_ge_one : 1 ≤ seller2Payoff p₁ p₂ := by
      simpa [h2_at_one] using hbr₂ ⟨1, by norm_num⟩
    have hp₂_eq_one : p₂ = 1 := by
      by_cases hlt : p₂ < p₁
      · simp only [seller2Payoff, hlt, ↓reduceIte] at h2_ge_one
        linarith
      · simp only [seller2Payoff, hlt, ↓reduceIte] at h2_ge_one
        exact le_antisymm hp₂.2 h2_ge_one
    have h1_cur : seller1Payoff p₁ p₂ ≤ 1 := by
      rw [hp₂_eq_one, seller1Payoff, ite_eq_left (by linarith)]
      linarith
    have h1_one : seller1Payoff 1 p₂ = 2 := by
      rw [hp₂_eq_one, seller1Payoff, ite_eq_left le_rfl]; norm_num
    linarith [hbr₁ ⟨1, by norm_num⟩]

/-! ### Nonexistence of finitely supported mixed Nash equilibria -/

section FiniteMixed

/-- Expected revenue of seller 1 playing pure price `x ∈ [0, 1]` against a finitely supported mixed
strategy `σ₂` of seller 2. -/
noncomputable def expectedPayoff₁Pure (x : Icc (0 : ℝ) 1)
    (σ₂ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1)) : ℝ :=
  σ₂.weights.sum fun y w => w * seller1Payoff (x : ℝ) (y : ℝ)

/-- Expected revenue of seller 2 playing pure price `y ∈ [0, 1]` against a finitely supported mixed
strategy `σ₁` of seller 1. -/
noncomputable def expectedPayoff₂Pure (σ₁ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1))
    (y : Icc (0 : ℝ) 1) : ℝ :=
  σ₁.weights.sum fun x w => w * seller2Payoff (x : ℝ) (y : ℝ)

/-- Expected revenue of seller 1 under finitely supported mixed profile `(σ₁, σ₂)`. -/
noncomputable def expectedPayoff₁ (σ₁ σ₂ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1)) : ℝ :=
  σ₁.weights.sum fun x w => w * expectedPayoff₁Pure x σ₂

/-- Expected revenue of seller 2 under finitely supported mixed profile `(σ₁, σ₂)`. -/
noncomputable def expectedPayoff₂ (σ₁ σ₂ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1)) : ℝ :=
  σ₂.weights.sum fun y w => w * expectedPayoff₂Pure σ₁ y

/-- A pair `(σ₁, σ₂)` of finitely supported probability distributions on `[0, 1]` is a
**finitely supported mixed Nash equilibrium** of `pricingGame` if neither seller can strictly gain
by deviating to any pure price in `[0, 1]`. -/
@[expose] def IsFiniteMixedNash (σ₁ σ₂ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1)) : Prop :=
  (∀ x : Icc (0 : ℝ) 1, expectedPayoff₁Pure x σ₂ ≤ expectedPayoff₁ σ₁ σ₂) ∧
    ∀ y : Icc (0 : ℝ) 1, expectedPayoff₂Pure σ₁ y ≤ expectedPayoff₂ σ₁ σ₂

private theorem sum_weights_eq_one {α : Type*} (σ : Convexity.StdSimplex ℝ α) :
    ∑ a ∈ σ.weights.support, σ.weights a = 1 :=
  σ.total

private theorem sum_mul_le_of_forall_le {α : Type*} (σ : Convexity.StdSimplex ℝ α) (f : α → ℝ)
    (v : ℝ) (hle : ∀ a, f a ≤ v) : σ.weights.sum (fun a w => w * f a) ≤ v :=
  calc
    σ.weights.sum (fun a w => w * f a)
        = ∑ a ∈ σ.weights.support, σ.weights a * f a := rfl
    _ ≤ ∑ a ∈ σ.weights.support, σ.weights a * v :=
        Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hle a) (σ.weights_nonneg a)
    _ = v := by rw [← Finset.sum_mul, sum_weights_eq_one, one_mul]

/-- Pure-deviation optimality is equivalent to optimality against all finitely supported mixed
deviations. -/
theorem isFiniteMixedNash_iff_mixedDev (σ₁ σ₂ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1)) :
    IsFiniteMixedNash σ₁ σ₂ ↔
      (∀ σ₁' : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1),
          expectedPayoff₁ σ₁' σ₂ ≤ expectedPayoff₁ σ₁ σ₂) ∧
        ∀ σ₂' : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1),
          expectedPayoff₂ σ₁ σ₂' ≤ expectedPayoff₂ σ₁ σ₂ := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨fun σ₁' => sum_mul_le_of_forall_le σ₁' (fun x => expectedPayoff₁Pure x σ₂) _ h₁,
      fun σ₂' => sum_mul_le_of_forall_le σ₂' (expectedPayoff₂Pure σ₁) _ h₂⟩
  · rintro ⟨h₁, h₂⟩
    refine ⟨fun x => ?_, fun y => ?_⟩
    · simpa [expectedPayoff₁, Convexity.StdSimplex.single] using
        h₁ (Convexity.StdSimplex.single x)
    · simpa [expectedPayoff₂, Convexity.StdSimplex.single] using
        h₂ (Convexity.StdSimplex.single y)

private theorem expectedPayoff₁Pure_eq_mul (x : Icc (0 : ℝ) 1)
    (σ₂ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1)) :
    expectedPayoff₁Pure x σ₂ =
      (x : ℝ) * (1 + ∑ y ∈ σ₂.weights.support, if (x : ℝ) ≤ (y : ℝ) then σ₂.weights y else 0) := by
  classical
  have hterm (y : Icc (0 : ℝ) 1) :
      σ₂.weights y * seller1Payoff (x : ℝ) (y : ℝ) =
        (x : ℝ) * σ₂.weights y + (x : ℝ) * (if (x : ℝ) ≤ (y : ℝ) then σ₂.weights y else 0) := by
    dsimp only [seller1Payoff]
    split_ifs <;> ring
  calc
    expectedPayoff₁Pure x σ₂
        = ∑ y ∈ σ₂.weights.support, σ₂.weights y * seller1Payoff (x : ℝ) (y : ℝ) := rfl
    _ = ∑ y ∈ σ₂.weights.support,
          ((x : ℝ) * σ₂.weights y + (x : ℝ) * (if (x : ℝ) ≤ (y : ℝ) then σ₂.weights y else 0)) :=
        Finset.sum_congr rfl fun y _ => hterm y
    _ = (x : ℝ) * (∑ y ∈ σ₂.weights.support, σ₂.weights y) +
          (x : ℝ) *
            (∑ y ∈ σ₂.weights.support, if (x : ℝ) ≤ (y : ℝ) then σ₂.weights y else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (x : ℝ) *
          (1 + ∑ y ∈ σ₂.weights.support, if (x : ℝ) ≤ (y : ℝ) then σ₂.weights y else 0) := by
        rw [sum_weights_eq_one]; ring

private theorem expectedPayoff₂Pure_eq_mul (σ₁ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1))
    (y : Icc (0 : ℝ) 1) :
    expectedPayoff₂Pure σ₁ y =
      (y : ℝ) * (1 + ∑ x ∈ σ₁.weights.support, if (y : ℝ) < (x : ℝ) then σ₁.weights x else 0) := by
  classical
  have hterm (x : Icc (0 : ℝ) 1) :
      σ₁.weights x * seller2Payoff (x : ℝ) (y : ℝ) =
        (y : ℝ) * σ₁.weights x + (y : ℝ) * (if (y : ℝ) < (x : ℝ) then σ₁.weights x else 0) := by
    dsimp only [seller2Payoff]
    split_ifs <;> ring
  calc
    expectedPayoff₂Pure σ₁ y
        = ∑ x ∈ σ₁.weights.support, σ₁.weights x * seller2Payoff (x : ℝ) (y : ℝ) := rfl
    _ = ∑ x ∈ σ₁.weights.support,
          ((y : ℝ) * σ₁.weights x + (y : ℝ) * (if (y : ℝ) < (x : ℝ) then σ₁.weights x else 0)) :=
        Finset.sum_congr rfl fun x _ => hterm x
    _ = (y : ℝ) * (∑ x ∈ σ₁.weights.support, σ₁.weights x) +
          (y : ℝ) *
            (∑ x ∈ σ₁.weights.support, if (y : ℝ) < (x : ℝ) then σ₁.weights x else 0) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ = (y : ℝ) *
          (1 + ∑ x ∈ σ₁.weights.support, if (y : ℝ) < (x : ℝ) then σ₁.weights x else 0) := by
        rw [sum_weights_eq_one]; ring

private theorem eq_of_mem_support_of_le {α : Type*} (σ : Convexity.StdSimplex ℝ α) (f : α → ℝ)
    (v : ℝ) (hsum : σ.weights.sum (fun a w => w * f a) = v) (hle : ∀ a, f a ≤ v)
    {a : α} (ha : a ∈ σ.weights.support) : f a = v := by
  have hdiff : ∑ b ∈ σ.weights.support, σ.weights b * (v - f b) = 0 := by
    calc
      ∑ b ∈ σ.weights.support, σ.weights b * (v - f b)
          = (∑ b ∈ σ.weights.support, σ.weights b) * v -
              ∑ b ∈ σ.weights.support, σ.weights b * f b := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      _ = 1 * v - v := by rw [sum_weights_eq_one]; exact congrArg (1 * v - ·) hsum
      _ = 0 := by ring
  have hterm0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
    mul_nonneg (σ.weights_nonneg b) (sub_nonneg.2 (hle b))).1 hdiff a ha
  have hwa : 0 < σ.weights a := (σ.weights_nonneg a).lt_of_ne' (Finsupp.mem_support_iff.1 ha)
  rcases mul_eq_zero.1 hterm0 with h0 | hsub
  · linarith
  · linarith

private theorem exists_gap_raise {M : Icc (0 : ℝ) 1} {S : Finset (Icc (0 : ℝ) 1)}
    (h : ∃ y ∈ S, (M : ℝ) < (y : ℝ)) :
    ∃ p' : Icc (0 : ℝ) 1, (M : ℝ) < (p' : ℝ) ∧ ∀ y ∈ S, (M : ℝ) < (y : ℝ) → (p' : ℝ) < (y : ℝ) := by
  classical
  set U : Finset (Icc (0 : ℝ) 1) := S.filter fun y => (M : ℝ) < (y : ℝ)
  have hU_ne : U.Nonempty := let ⟨y, hy, hlt⟩ := h; ⟨y, Finset.mem_filter.2 ⟨hy, hlt⟩⟩
  set z := U.min' hU_ne
  have hz_gt : (M : ℝ) < (z : ℝ) := (Finset.mem_filter.1 (Finset.min'_mem U hU_ne)).2
  refine ⟨⟨((M : ℝ) + (z : ℝ)) / 2, by
      constructor <;> linarith [M.property.1, M.property.2, z.property.1, z.property.2]⟩,
    by dsimp only; linarith, fun y hy hlt => ?_⟩
  have hzy : (z : ℝ) ≤ (y : ℝ) := Finset.min'_le U y (Finset.mem_filter.2 ⟨hy, hlt⟩)
  dsimp only
  linarith

/-- **Nonexistence of finitely supported mixed Nash equilibria** ([TardosVazirani2007], Example 1.9,
p. 14, finite-support scope): no pair of finitely supported mixed strategies `(σ₁, σ₂)` on `[0, 1]`
is a mixed Nash equilibrium of `pricingGame`. -/
theorem not_exists_isFiniteMixedNash :
    ¬ ∃ σ₁ σ₂ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1), IsFiniteMixedNash σ₁ σ₂ := by
  classical
  rintro ⟨σ₁, σ₂, h₁, h₂⟩
  set S₁ := σ₁.weights.support
  set S₂ := σ₂.weights.support
  have hS₁_ne : S₁.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 := σ₁.total
    change ∑ x ∈ S₁, σ₁.weights x = 1 at h0
    rw [h, Finset.sum_empty] at h0
    norm_num at h0
  have hS₂_ne : S₂.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 := σ₂.total
    change ∑ y ∈ S₂, σ₂.weights y = 1 at h0
    rw [h, Finset.sum_empty] at h0
    norm_num at h0
  -- Both equilibrium payoffs are at least `1` (by posting price `1`).
  have hv₂_ge : 1 ≤ expectedPayoff₂ σ₁ σ₂ := by
    have hone := h₂ ⟨1, by norm_num⟩
    rw [expectedPayoff₂Pure_eq_mul] at hone
    have hnn : 0 ≤ ∑ x ∈ S₁, if (1 : ℝ) < (x : ℝ) then σ₁.weights x else 0 :=
      Finset.sum_nonneg fun x _ => by split_ifs <;> [exact σ₁.weights_nonneg x; exact le_rfl]
    dsimp only at hone
    linarith
  -- Step 1: `S₁` and `S₂` are disjoint (otherwise seller 2 profitably undercuts any common atom).
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    have hvp : expectedPayoff₂Pure σ₁ p = expectedPayoff₂ σ₁ σ₂ :=
      eq_of_mem_support_of_le σ₂ (expectedPayoff₂Pure σ₁) (expectedPayoff₂ σ₁ σ₂) rfl h₂ hp₂
    set R : ℝ := 1 + ∑ x ∈ S₁, if (p : ℝ) < (x : ℝ) then σ₁.weights x else 0
    have hR_ge : 1 ≤ R := by
      have : 0 ≤ ∑ x ∈ S₁, if (p : ℝ) < (x : ℝ) then σ₁.weights x else 0 :=
        Finset.sum_nonneg fun x _ => by split_ifs <;> [exact σ₁.weights_nonneg x; exact le_rfl]
      linarith
    have hR_le : R ≤ 2 := by
      have : ∑ x ∈ S₁, (if (p : ℝ) < (x : ℝ) then σ₁.weights x else 0) ≤
          ∑ x ∈ S₁, σ₁.weights x :=
        Finset.sum_le_sum fun x _ => by split_ifs <;> [exact le_rfl; exact σ₁.weights_nonneg x]
      have htot : ∑ x ∈ S₁, σ₁.weights x = 1 := σ₁.total
      linarith
    have hp_val : (p : ℝ) * R = expectedPayoff₂ σ₁ σ₂ := by
      rw [← hvp, expectedPayoff₂Pure_eq_mul]
    have hp_pos : 0 < (p : ℝ) := by nlinarith
    have hw_pos : 0 < σ₁.weights p :=
      (σ₁.weights_nonneg p).lt_of_ne' (Finsupp.mem_support_iff.1 hp₁)
    -- Choose `ε > 0` small enough that `p - ε ∈ [0, 1]` and `(p - ε) * (R + w₁(p)) > p * R`.
    set ε : ℝ := min ((p : ℝ) / 2) ((p : ℝ) * σ₁.weights p / (2 * (R + σ₁.weights p)))
    have hε_pos : 0 < ε := lt_min (half_pos hp_pos) (div_pos (mul_pos hp_pos hw_pos) (by linarith))
    have hε_le1 : ε ≤ (p : ℝ) / 2 := min_le_left _ _
    have hε_le2 : ε ≤ (p : ℝ) * σ₁.weights p / (2 * (R + σ₁.weights p)) := min_le_right _ _
    let y' : Icc (0 : ℝ) 1 :=
      ⟨(p : ℝ) - ε, by constructor <;> linarith [p.property.1, p.property.2]⟩
    have hsum_ge :
        R + σ₁.weights p ≤
          1 + ∑ x ∈ S₁, if (y' : ℝ) < (x : ℝ) then σ₁.weights x else 0 := by
      have hdiff_sum :
          ∑ x ∈ S₁, (if (p : ℝ) < (x : ℝ) then σ₁.weights x else 0) + σ₁.weights p ≤
            ∑ x ∈ S₁, (if (y' : ℝ) < (x : ℝ) then σ₁.weights x else 0) := by
        have hadd :
            ∑ x ∈ S₁, ((if (p : ℝ) < (x : ℝ) then σ₁.weights x else 0) +
                (if x = p then σ₁.weights x else 0)) ≤
              ∑ x ∈ S₁, (if (y' : ℝ) < (x : ℝ) then σ₁.weights x else 0) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rcases eq_or_ne x p with rfl | hxp
          · have hlt : (y' : ℝ) < (x : ℝ) := by dsimp only [y']; linarith
            simp [hlt]
          · by_cases hpx : (p : ℝ) < (x : ℝ)
            · have hlt : (y' : ℝ) < (x : ℝ) := by dsimp only [y']; linarith
              simp [hxp, hpx, hlt]
            · simp only [hxp, hpx, ↓reduceIte, add_zero]
              split_ifs
              · exact σ₁.weights_nonneg x
              · exact le_rfl
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' S₁ p σ₁.weights, ite_eq_left hp₁] at hadd
        exact hadd
      linarith
    have hdev : expectedPayoff₂ σ₁ σ₂ < expectedPayoff₂Pure σ₁ y' := by
      rw [expectedPayoff₂Pure_eq_mul, ← hp_val]
      have hy'_nn : 0 ≤ (y' : ℝ) := y'.property.1
      have hmul_ε : ε * (2 * (R + σ₁.weights p)) ≤ (p : ℝ) * σ₁.weights p :=
        (le_div_iff₀ (by linarith)).1 hε_le2
      have h1 : (y' : ℝ) * (R + σ₁.weights p) ≤
          (y' : ℝ) * (1 + ∑ x ∈ S₁, if (y' : ℝ) < (x : ℝ) then σ₁.weights x else 0) :=
        mul_le_mul_of_nonneg_left hsum_ge hy'_nn
      dsimp only [y'] at h1 ⊢
      nlinarith
    exact hdev.not_ge (h₂ y')
  -- Step 2: Compare maximum prices `M₁ = max S₁` and `M₂ = max S₂`; the strictly smaller maximum
  -- can be nudged strictly upward into the gap below the next opponent atom without losing buyer B.
  set M₁ := S₁.max' hS₁_ne
  set M₂ := S₂.max' hS₂_ne
  have hM₁_mem : M₁ ∈ S₁ := Finset.max'_mem S₁ hS₁_ne
  have hM₂_mem : M₂ ∈ S₂ := Finset.max'_mem S₂ hS₂_ne
  have hM_ne : (M₁ : ℝ) ≠ (M₂ : ℝ) := fun heq =>
    Finset.disjoint_left.1 hdisj hM₁_mem (Subtype.ext heq ▸ hM₂_mem)
  rcases lt_or_gt_of_ne hM_ne with hlt | hgt
  · -- `M₁ < M₂`: raise seller 1's price `M₁` strictly into `(M₁, min {y ∈ S₂ | M₁ < y})`.
    obtain ⟨x', hx'_gt, hx'_gap⟩ := exists_gap_raise ⟨M₂, hM₂_mem, hlt⟩
    have hsum_eq :
        ∑ y ∈ S₂, (if (x' : ℝ) ≤ (y : ℝ) then σ₂.weights y else 0) =
          ∑ y ∈ S₂, (if (M₁ : ℝ) ≤ (y : ℝ) then σ₂.weights y else 0) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hiff : (x' : ℝ) ≤ (y : ℝ) ↔ (M₁ : ℝ) ≤ (y : ℝ) := by
        refine ⟨fun h => by linarith, fun h => ?_⟩
        have hne_y : (M₁ : ℝ) ≠ (y : ℝ) := fun heq =>
          Finset.disjoint_left.1 hdisj hM₁_mem (Subtype.ext heq ▸ hy)
        exact (hx'_gap y hy (lt_of_le_of_ne h hne_y)).le
      simp only [hiff]
    have hM₁_eq : expectedPayoff₁Pure M₁ σ₂ = expectedPayoff₁ σ₁ σ₂ :=
      eq_of_mem_support_of_le σ₁ (fun x => expectedPayoff₁Pure x σ₂) (expectedPayoff₁ σ₁ σ₂) rfl
        h₁ hM₁_mem
    have hpos_fac :
        0 < 1 + ∑ y ∈ S₂, if (M₁ : ℝ) ≤ (y : ℝ) then σ₂.weights y else 0 := by
      have hnn : 0 ≤ ∑ y ∈ S₂, if (M₁ : ℝ) ≤ (y : ℝ) then σ₂.weights y else 0 :=
        Finset.sum_nonneg fun y _ => by split_ifs <;> [exact σ₂.weights_nonneg y; exact le_rfl]
      linarith
    have hstrict : expectedPayoff₁ σ₁ σ₂ < expectedPayoff₁Pure x' σ₂ := by
      rw [← hM₁_eq, expectedPayoff₁Pure_eq_mul, expectedPayoff₁Pure_eq_mul, hsum_eq]
      exact mul_lt_mul_of_pos_right hx'_gt hpos_fac
    exact hstrict.not_ge (h₁ x')
  · -- `M₂ < M₁`: raise seller 2's price `M₂` strictly into `(M₂, min {x ∈ S₁ | M₂ < x})`.
    obtain ⟨y', hy'_gt, hy'_gap⟩ := exists_gap_raise ⟨M₁, hM₁_mem, hgt⟩
    have hsum_eq :
        ∑ x ∈ S₁, (if (y' : ℝ) < (x : ℝ) then σ₁.weights x else 0) =
          ∑ x ∈ S₁, (if (M₂ : ℝ) < (x : ℝ) then σ₁.weights x else 0) := by
      refine Finset.sum_congr rfl fun x hx => ?_
      have hiff : (y' : ℝ) < (x : ℝ) ↔ (M₂ : ℝ) < (x : ℝ) :=
        ⟨fun h => by linarith, fun h => hy'_gap x hx h⟩
      simp only [hiff]
    have hM₂_eq : expectedPayoff₂Pure σ₁ M₂ = expectedPayoff₂ σ₁ σ₂ :=
      eq_of_mem_support_of_le σ₂ (expectedPayoff₂Pure σ₁) (expectedPayoff₂ σ₁ σ₂) rfl h₂ hM₂_mem
    have hpos_fac :
        0 < 1 + ∑ x ∈ S₁, if (M₂ : ℝ) < (x : ℝ) then σ₁.weights x else 0 := by
      have hnn : 0 ≤ ∑ x ∈ S₁, if (M₂ : ℝ) < (x : ℝ) then σ₁.weights x else 0 :=
        Finset.sum_nonneg fun x _ => by split_ifs <;> [exact σ₁.weights_nonneg x; exact le_rfl]
      linarith
    have hstrict : expectedPayoff₂ σ₁ σ₂ < expectedPayoff₂Pure σ₁ y' := by
      rw [← hM₂_eq, expectedPayoff₂Pure_eq_mul, expectedPayoff₂Pure_eq_mul, hsum_eq]
      exact mul_lt_mul_of_pos_right hy'_gt hpos_fac
    exact hstrict.not_ge (h₂ y')

end FiniteMixed

/-! ### Continuous Borel mixed Nash equilibrium (`F(p) = 2 - 1 / p` on `[1 / 2, 1]`) -/

section BorelMixed

/-- Expected revenue of seller 1 playing pure price `x` against Borel measure `μ₂`. -/
noncomputable def borelPayoff₁Pure (x : ℝ) (μ₂ : Measure ℝ) : ℝ :=
  ∫ y, seller1Payoff x y ∂μ₂

/-- Expected revenue of seller 2 playing pure price `y` against Borel measure `μ₁`. -/
noncomputable def borelPayoff₂Pure (μ₁ : Measure ℝ) (y : ℝ) : ℝ :=
  ∫ x, seller2Payoff x y ∂μ₁

/-- Expected revenue of seller 1 under Borel mixed profile `(μ₁, μ₂)`. -/
noncomputable def borelPayoff₁ (μ₁ μ₂ : Measure ℝ) : ℝ :=
  ∫ x, borelPayoff₁Pure x μ₂ ∂μ₁

/-- Expected revenue of seller 2 under Borel mixed profile `(μ₁, μ₂)`. -/
noncomputable def borelPayoff₂ (μ₁ μ₂ : Measure ℝ) : ℝ :=
  ∫ y, borelPayoff₂Pure μ₁ y ∂μ₂

/-- A pair `(μ₁, μ₂)` of Borel probability measures on `ℝ` is a **Borel mixed Nash equilibrium** of
`pricingGame` if both measures are supported on `[0, 1]` and neither seller can strictly gain by
deviating to any pure price in `[0, 1]`. -/
structure IsBorelMixedNash (μ₁ μ₂ : Measure ℝ) : Prop where
  /-- Seller 1's strategy is a probability measure. -/
  isProb₁ : IsProbabilityMeasure μ₁
  /-- Seller 2's strategy is a probability measure. -/
  isProb₂ : IsProbabilityMeasure μ₂
  /-- Seller 1's strategy is supported on `[0, 1]`. -/
  supp₁ : μ₁ (Icc (0 : ℝ) 1)ᶜ = 0
  /-- Seller 2's strategy is supported on `[0, 1]`. -/
  supp₂ : μ₂ (Icc (0 : ℝ) 1)ᶜ = 0
  /-- No pure price `x ∈ [0, 1]` improves on seller 1's equilibrium payoff. -/
  br₁ : ∀ x ∈ Icc (0 : ℝ) 1, borelPayoff₁Pure x μ₂ ≤ borelPayoff₁ μ₁ μ₂
  /-- No pure price `y ∈ [0, 1]` improves on seller 2's equilibrium payoff. -/
  br₂ : ∀ y ∈ Icc (0 : ℝ) 1, borelPayoff₂Pure μ₁ y ≤ borelPayoff₂ μ₁ μ₂

/-- In any Borel mixed Nash equilibrium, seller 1 cannot strictly gain by deviating to any Borel
probability measure `μ₁'` supported on `[0, 1]`. -/
theorem IsBorelMixedNash.borelPayoff₁_le {μ₁ μ₂ : Measure ℝ} (h : IsBorelMixedNash μ₁ μ₂)
    {μ₁' : Measure ℝ} [IsProbabilityMeasure μ₁'] (hsupp : μ₁' (Icc (0 : ℝ) 1)ᶜ = 0)
    (hint : Integrable (fun x => borelPayoff₁Pure x μ₂) μ₁') :
    borelPayoff₁ μ₁' μ₂ ≤ borelPayoff₁ μ₁ μ₂ := by
  have hae : ∀ᵐ x ∂μ₁', borelPayoff₁Pure x μ₂ ≤ borelPayoff₁ μ₁ μ₂ := by
    filter_upwards [ae_iff.2 hsupp] with x hx
    exact h.br₁ x hx
  calc
    borelPayoff₁ μ₁' μ₂ = ∫ x, borelPayoff₁Pure x μ₂ ∂μ₁' := rfl
    _ ≤ ∫ _x, borelPayoff₁ μ₁ μ₂ ∂μ₁' := integral_mono_ae hint (integrable_const _) hae
    _ = borelPayoff₁ μ₁ μ₂ := by simp

/-- In any Borel mixed Nash equilibrium, seller 2 cannot strictly gain by deviating to any Borel
probability measure `μ₂'` supported on `[0, 1]`. -/
theorem IsBorelMixedNash.borelPayoff₂_le {μ₁ μ₂ : Measure ℝ} (h : IsBorelMixedNash μ₁ μ₂)
    {μ₂' : Measure ℝ} [IsProbabilityMeasure μ₂'] (hsupp : μ₂' (Icc (0 : ℝ) 1)ᶜ = 0)
    (hint : Integrable (fun y => borelPayoff₂Pure μ₁ y) μ₂') :
    borelPayoff₂ μ₁ μ₂' ≤ borelPayoff₂ μ₁ μ₂ := by
  have hae : ∀ᵐ y ∂μ₂', borelPayoff₂Pure μ₁ y ≤ borelPayoff₂ μ₁ μ₂ := by
    filter_upwards [ae_iff.2 hsupp] with y hy
    exact h.br₂ y hy
  calc
    borelPayoff₂ μ₁ μ₂' = ∫ y, borelPayoff₂Pure μ₁ y ∂μ₂' := rfl
    _ ≤ ∫ _y, borelPayoff₂ μ₁ μ₂ ∂μ₂' := integral_mono_ae hint (integrable_const _) hae
    _ = borelPayoff₂ μ₁ μ₂ := by simp

/-- The continuous probability distribution on `[1 / 2, 1]` with CDF `F(p) = 2 - 1 / p` (density
`1 / p²`), realized as the pushforward of uniform Lebesgue measure on `[0, 1]` along
`u ↦ (2 - u)⁻¹`. -/
noncomputable def pricingEqMeasure : Measure ℝ :=
  Measure.map (fun u : ℝ => (2 - u)⁻¹) (volume.restrict (Icc (0 : ℝ) 1))

private theorem measurable_invSubTwo : Measurable (fun u : ℝ => (2 - u)⁻¹) :=
  (measurable_const.sub measurable_id).inv

theorem isProbabilityMeasure_pricingEqMeasure : IsProbabilityMeasure pricingEqMeasure :=
  ⟨by
    rw [pricingEqMeasure, Measure.map_apply measurable_invSubTwo MeasurableSet.univ,
      preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩

theorem pricingEqMeasure_compl_Icc_half_one :
    pricingEqMeasure (Icc (1 / 2 : ℝ) 1)ᶜ = 0 := by
  rw [pricingEqMeasure, Measure.map_apply measurable_invSubTwo measurableSet_Icc.compl,
    Measure.restrict_apply (measurable_invSubTwo measurableSet_Icc.compl)]
  have hempty : ((fun u : ℝ => (2 - u)⁻¹) ⁻¹' (Icc (1 / 2 : ℝ) 1)ᶜ) ∩ Icc (0 : ℝ) 1 = ∅ := by
    ext u
    simp only [mem_inter_iff, mem_preimage, mem_compl_iff, mem_Icc, mem_empty_iff_false, iff_false]
    rintro ⟨hnot, hu0, hu1⟩
    apply hnot
    have hpos : (0 : ℝ) < 2 - u := by linarith
    refine ⟨?_, ?_⟩
    · rw [one_div, inv_le_inv₀ two_pos hpos]; linarith
    · exact inv_le_one_of_one_le₀ (by linarith)
  rw [hempty, measure_empty]

theorem pricingEqMeasure_compl_Icc_zero_one :
    pricingEqMeasure (Icc (0 : ℝ) 1)ᶜ = 0 := by
  have hsub : (Icc (0 : ℝ) 1)ᶜ ⊆ (Icc (1 / 2 : ℝ) 1)ᶜ :=
    compl_subset_compl.2 fun _ hx => ⟨by linarith [hx.1], hx.2⟩
  exact measure_mono_null hsub pricingEqMeasure_compl_Icc_half_one

private theorem pricingEqMeasure_real_Ici {x : ℝ} (hx1 : x ≤ 1) :
    pricingEqMeasure.real (Ici x) = if x < 1 / 2 then 1 else x⁻¹ - 1 := by
  rw [measureReal_def, pricingEqMeasure, Measure.map_apply measurable_invSubTwo measurableSet_Ici,
    Measure.restrict_apply (measurable_invSubTwo measurableSet_Ici)]
  split_ifs with hhalf
  · have hset : ((fun u : ℝ => (2 - u)⁻¹) ⁻¹' Ici x) ∩ Icc (0 : ℝ) 1 = Icc 0 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Icc, and_iff_right_iff_imp]
      intro ⟨hu0, hu1⟩
      have hpos : (0 : ℝ) < 2 - u := by linarith
      have hge : (1 / 2 : ℝ) ≤ (2 - u)⁻¹ := by
        rw [one_div, inv_le_inv₀ two_pos hpos]; linarith
      linarith
    rw [hset, Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  · push Not at hhalf
    have hx_pos : 0 < x := by linarith
    have hset : ((fun u : ℝ => (2 - u)⁻¹) ⁻¹' Ici x) ∩ Icc (0 : ℝ) 1 = Icc (2 - x⁻¹) 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Icc]
      constructor
      · rintro ⟨hle, hu0, hu1⟩
        have hpos : (0 : ℝ) < 2 - u := by linarith
        have h2u : 2 - u ≤ x⁻¹ := by
          have := inv_anti₀ hx_pos hle
          rwa [inv_inv] at this
        exact ⟨by linarith, hu1⟩
      · rintro ⟨hlo, hu1⟩
        have hxinv_le : x⁻¹ ≤ 2 := by
          have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
          norm_num at this
          exact this
        have hu0 : 0 ≤ u := by linarith
        have hpos : (0 : ℝ) < 2 - u := by linarith
        refine ⟨?_, hu0, hu1⟩
        have := inv_anti₀ hpos (show 2 - u ≤ x⁻¹ by linarith)
        rwa [inv_inv] at this
    rw [hset, Real.volume_Icc]
    have hsub_nn : 0 ≤ 1 - (2 - x⁻¹) := by
      have : 1 ≤ x⁻¹ := one_le_inv₀ hx_pos |>.2 hx1
      linarith
    rw [ENNReal.toReal_ofReal hsub_nn]
    ring

private theorem pricingEqMeasure_real_Ioi {x : ℝ} (hx1 : x ≤ 1) :
    pricingEqMeasure.real (Ioi x) = if x < 1 / 2 then 1 else x⁻¹ - 1 := by
  have hsingle : pricingEqMeasure {x} = 0 := by
    rw [pricingEqMeasure, Measure.map_apply measurable_invSubTwo (measurableSet_singleton x),
      Measure.restrict_apply (measurable_invSubTwo (measurableSet_singleton x))]
    have hsub : ((fun u : ℝ => (2 - u)⁻¹) ⁻¹' {x}) ∩ Icc (0 : ℝ) 1 ⊆ {2 - x⁻¹} := by
      rintro u ⟨hu, hu0, hu1⟩
      simp only [mem_preimage, mem_singleton_iff] at hu ⊢
      have hpos : (0 : ℝ) < 2 - u := by linarith
      have : x⁻¹ = 2 - u := by rw [← hu, inv_inv]
      linarith
    exact measure_mono_null hsub (Real.volume_singleton)
  have hIci : Ici x = {x} ∪ Ioi x := by ext t; simp [le_iff_eq_or_lt]
  have hdisj : Disjoint ({x} : Set ℝ) (Ioi x) := by
    rw [Set.disjoint_left]; intro t ht ht'; simp at ht ht'; linarith
  have heq : pricingEqMeasure (Ici x) = pricingEqMeasure (Ioi x) := by
    rw [hIci, measure_union hdisj measurableSet_Ioi, hsingle, zero_add]
  rw [measureReal_def, ← heq, ← measureReal_def, pricingEqMeasure_real_Ici hx1]

/-- Seller 1's exact expected payoff against `pricingEqMeasure` for any `x ∈ [0, 1]`: `2 x` on
`[0, 1 / 2)` and identically `1` on `[1 / 2, 1]`. -/
theorem borelPayoff₁Pure_pricingEqMeasure {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    borelPayoff₁Pure x pricingEqMeasure = if x < 1 / 2 then 2 * x else 1 := by
  have := isProbabilityMeasure_pricingEqMeasure
  have huniv : pricingEqMeasure.real univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hfun : (fun y : ℝ => seller1Payoff x y) =
      fun y => x + (Ici x).indicator (fun _ => x) y := by
    ext y
    simp only [seller1Payoff, indicator_apply, mem_Ici]
    split_ifs <;> ring
  rw [borelPayoff₁Pure, hfun,
    integral_add (integrable_const x) ((integrable_const x).indicator measurableSet_Ici),
    integral_const, integral_indicator_const _ measurableSet_Ici, smul_eq_mul, smul_eq_mul,
    huniv, one_mul, pricingEqMeasure_real_Ici hx.2]
  split_ifs with hhalf
  · ring
  · have hx_pos : 0 < x := by linarith
    field_simp [hx_pos.ne']
    ring

/-- Seller 2's exact expected payoff against `pricingEqMeasure` for any `y ∈ [0, 1]`: `2 y` on
`[0, 1 / 2)` and identically `1` on `[1 / 2, 1]`. -/
theorem borelPayoff₂Pure_pricingEqMeasure {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    borelPayoff₂Pure pricingEqMeasure y = if y < 1 / 2 then 2 * y else 1 := by
  have := isProbabilityMeasure_pricingEqMeasure
  have huniv : pricingEqMeasure.real univ = 1 := by
    rw [measureReal_def, measure_univ, ENNReal.toReal_one]
  have hfun : (fun x : ℝ => seller2Payoff x y) =
      fun x => y + (Ioi y).indicator (fun _ => y) x := by
    ext x
    simp only [seller2Payoff, indicator_apply, mem_Ioi]
    split_ifs <;> ring
  rw [borelPayoff₂Pure, hfun,
    integral_add (integrable_const y) ((integrable_const y).indicator measurableSet_Ioi),
    integral_const, integral_indicator_const _ measurableSet_Ioi, smul_eq_mul, smul_eq_mul,
    huniv, one_mul, pricingEqMeasure_real_Ioi hy.2]
  split_ifs with hhalf
  · ring
  · have hy_pos : 0 < y := by linarith
    field_simp [hy_pos.ne']
    ring

theorem borelPayoff₁_pricingEqMeasure :
    borelPayoff₁ pricingEqMeasure pricingEqMeasure = 1 := by
  have := isProbabilityMeasure_pricingEqMeasure
  have hae : (fun x => borelPayoff₁Pure x pricingEqMeasure) =ᵐ[pricingEqMeasure]
      fun _ => (1 : ℝ) := by
    filter_upwards [ae_iff.2 pricingEqMeasure_compl_Icc_half_one] with x hx
    rw [borelPayoff₁Pure_pricingEqMeasure ⟨by linarith [hx.1], hx.2⟩,
      ite_eq_right (not_lt.2 hx.1)]
  rw [borelPayoff₁, integral_congr_ae hae]
  simp

theorem borelPayoff₂_pricingEqMeasure :
    borelPayoff₂ pricingEqMeasure pricingEqMeasure = 1 := by
  have := isProbabilityMeasure_pricingEqMeasure
  have hae : (fun y => borelPayoff₂Pure pricingEqMeasure y) =ᵐ[pricingEqMeasure]
      fun _ => (1 : ℝ) := by
    filter_upwards [ae_iff.2 pricingEqMeasure_compl_Icc_half_one] with y hy
    rw [borelPayoff₂Pure_pricingEqMeasure ⟨by linarith [hy.1], hy.2⟩,
      ite_eq_right (not_lt.2 hy.1)]
  rw [borelPayoff₂, integral_congr_ae hae]
  simp

/-- **Continuous Borel mixed Nash equilibrium of Example 1.9** (correcting the mixed-strategy
nonexistence claim of [TardosVazirani2007], Example 1.9, p. 14): the symmetric atomless
distribution `pricingEqMeasure` on `[1 / 2, 1]` with CDF `F(p) = 2 - 1 / p` is a Borel mixed Nash
equilibrium of `pricingGame` with expected revenue `1` for both sellers. -/
theorem isBorelMixedNash_pricingEqMeasure :
    IsBorelMixedNash pricingEqMeasure pricingEqMeasure where
  isProb₁ := isProbabilityMeasure_pricingEqMeasure
  isProb₂ := isProbabilityMeasure_pricingEqMeasure
  supp₁ := pricingEqMeasure_compl_Icc_zero_one
  supp₂ := pricingEqMeasure_compl_Icc_zero_one
  br₁ x hx := by
    rw [borelPayoff₁Pure_pricingEqMeasure hx, borelPayoff₁_pricingEqMeasure]
    split_ifs with hhalf <;> linarith
  br₂ y hy := by
    rw [borelPayoff₂Pure_pricingEqMeasure hy, borelPayoff₂_pricingEqMeasure]
    split_ifs with hhalf <;> linarith

end BorelMixed

end Cslib.GameTheory.PricingGame
