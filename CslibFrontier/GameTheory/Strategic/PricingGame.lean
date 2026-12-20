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
import CslibFrontier.Probability.Minimax
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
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
  have hbr₁ : ∀ x : Icc (0 : ℝ) 1, seller1Payoff (x : ℝ) p₂ ≤ seller1Payoff p₁ p₂ := fun x => by
    simpa [pricingGame, p₁, p₂] using hs false x
  have hbr₂ : ∀ y : Icc (0 : ℝ) 1, seller2Payoff p₁ (y : ℝ) ≤ seller2Payoff p₁ p₂ := fun y => by
    simpa [pricingGame, p₁, p₂] using hs true y
  by_cases hhalf : 1 / 2 < p₁
  · let y' : Icc (0 : ℝ) 1 :=
      ⟨(1 / 2 + p₁) / 2, by constructor <;> linarith [(s false).property.1, (s false).property.2]⟩
    have hp₂_gt : 1 < seller2Payoff p₁ p₂ :=
      (show 1 < seller2Payoff p₁ y' by
        simp only [seller2Payoff, y', ite_eq_left (by linarith : (1 / 2 + p₁) / 2 < p₁)]
        linarith).trans_le (hbr₂ y')
    have hp₂_lt : p₂ < p₁ := by_contra fun h => by
      simp only [seller2Payoff, h, ↓reduceIte] at hp₂_gt
      linarith [(s true).property.2]
    have h1 := hbr₁ (s true)
    simp only [seller1Payoff, seller2Payoff, hp₂_lt, not_le.2 hp₂_lt, le_rfl, ↓reduceIte, p₂]
      at hp₂_gt h1
    linarith [(s false).property.2]
  · have h2_ge : 1 ≤ seller2Payoff p₁ p₂ := by
      simpa [seller2Payoff, not_lt.2 (by linarith : p₁ ≤ 1)] using hbr₂ ⟨1, by norm_num⟩
    have hp₂ : p₂ = 1 := le_antisymm (s true).property.2 (by
      dsimp only [seller2Payoff] at h2_ge
      split_ifs at h2_ge <;> linarith)
    have h1 := hbr₁ ⟨1, by norm_num⟩
    simp only [seller1Payoff, hp₂, le_rfl, show p₁ ≤ 1 by linarith, ↓reduceIte] at h1
    linarith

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

/-- Pure-deviation optimality is equivalent to optimality against all finitely supported mixed
deviations. -/
theorem isFiniteMixedNash_iff_mixedDev (σ₁ σ₂ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1)) :
    IsFiniteMixedNash σ₁ σ₂ ↔
      (∀ σ₁' : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1),
          expectedPayoff₁ σ₁' σ₂ ≤ expectedPayoff₁ σ₁ σ₂) ∧
        ∀ σ₂' : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1),
          expectedPayoff₂ σ₁ σ₂' ≤ expectedPayoff₂ σ₁ σ₂ :=
  ⟨fun ⟨h₁, h₂⟩ => ⟨fun σ₁' => σ₁'.sum_mul_le_of_forall_le fun x _ => h₁ x,
      fun σ₂' => σ₂'.sum_mul_le_of_forall_le fun y _ => h₂ y⟩,
    fun ⟨h₁, h₂⟩ => ⟨fun x => by
        simpa [expectedPayoff₁, Convexity.StdSimplex.single] using
          h₁ (Convexity.StdSimplex.single x),
      fun y => by
        simpa [expectedPayoff₂, Convexity.StdSimplex.single] using
          h₂ (Convexity.StdSimplex.single y)⟩⟩

private theorem sum_ite_two_mul {α : Type*} (σ : Convexity.StdSimplex ℝ α) (r : ℝ)
    (P : α → Prop) [DecidablePred P] :
    σ.weights.sum (fun a w => w * if P a then 2 * r else r) =
      r * (1 + ∑ a ∈ σ.weights.support, if P a then σ.weights a else 0) := by
  conv_rhs => rw [← σ.total]
  simp only [Finsupp.sum]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring

private theorem expectedPayoff₁Pure_eq_mul (x : Icc (0 : ℝ) 1)
    (σ₂ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1)) :
    expectedPayoff₁Pure x σ₂ =
      (x : ℝ) * (1 + ∑ y ∈ σ₂.weights.support, if (x : ℝ) ≤ (y : ℝ) then σ₂.weights y else 0) := by
  classical
  exact sum_ite_two_mul σ₂ x (fun y => (x : ℝ) ≤ y)

private theorem expectedPayoff₂Pure_eq_mul (σ₁ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1))
    (y : Icc (0 : ℝ) 1) :
    expectedPayoff₂Pure σ₁ y =
      (y : ℝ) * (1 + ∑ x ∈ σ₁.weights.support, if (y : ℝ) < (x : ℝ) then σ₁.weights x else 0) := by
  classical
  exact sum_ite_two_mul σ₁ y (fun x => (y : ℝ) < x)

private theorem eq_of_mem_support_of_le {α : Type*} (σ : Convexity.StdSimplex ℝ α) (f : α → ℝ)
    (v : ℝ) (hsum : σ.weights.sum (fun a w => w * f a) = v) (hle : ∀ a, f a ≤ v)
    {a : α} (ha : a ∈ σ.weights.support) : f a = v := by
  have hdiff : ∑ b ∈ σ.weights.support, σ.weights b * (v - f b) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
      show ∑ b ∈ σ.weights.support, σ.weights b = 1 from σ.total, one_mul,
      show ∑ b ∈ σ.weights.support, σ.weights b * f b = v from hsum, sub_self]
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun b _ =>
    mul_nonneg (σ.weights_nonneg b) (sub_nonneg.2 (hle b))).1 hdiff a ha
  linarith [(mul_eq_zero.1 h0).resolve_left (Finsupp.mem_support_iff.1 ha)]

private theorem exists_gap_raise {M : Icc (0 : ℝ) 1} {S : Finset (Icc (0 : ℝ) 1)}
    (h : ∃ y ∈ S, (M : ℝ) < (y : ℝ)) :
    ∃ p' : Icc (0 : ℝ) 1, (M : ℝ) < (p' : ℝ) ∧ ∀ y ∈ S, (M : ℝ) < (y : ℝ) → (p' : ℝ) < (y : ℝ) := by
  classical
  set U := S.filter fun (y : Icc (0 : ℝ) 1) => (M : ℝ) < (y : ℝ)
  have hU : U.Nonempty := let ⟨y, hy, hlt⟩ := h; ⟨y, Finset.mem_filter.2 ⟨hy, hlt⟩⟩
  set z := U.min' hU
  have hz : (M : ℝ) < (z : ℝ) := (Finset.mem_filter.1 (Finset.min'_mem U hU)).2
  refine ⟨⟨((M : ℝ) + z) / 2, by
      constructor <;> linarith [M.property.1, M.property.2, z.property.1, z.property.2]⟩,
    by dsimp only; linarith, fun y hy hlt => ?_⟩
  have hzy : (z : ℝ) ≤ y := Finset.min'_le U y (Finset.mem_filter.2 ⟨hy, hlt⟩)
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
  have hne (σ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1)) : σ.weights.support.Nonempty :=
    by_contra fun h => by
      have h0 := σ.total
      rw [Finsupp.sum, Finset.not_nonempty_iff_eq_empty.1 h, Finset.sum_empty] at h0
      norm_num at h0
  have hS₁_ne : S₁.Nonempty := hne σ₁
  have hS₂_ne : S₂.Nonempty := hne σ₂
  have hsum_nn (σ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1)) (P : Icc (0 : ℝ) 1 → Prop) :
      0 ≤ ∑ x ∈ σ.weights.support, if P x then σ.weights x else 0 :=
    Finset.sum_nonneg fun x _ => by split_ifs <;> [exact σ.weights_nonneg x; exact le_rfl]
  have hv₂_ge : 1 ≤ expectedPayoff₂ σ₁ σ₂ := by
    have hone := h₂ ⟨1, by norm_num⟩
    rw [expectedPayoff₂Pure_eq_mul] at hone
    linarith [hsum_nn σ₁ fun x => (1 : ℝ) < x]
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.2 fun p hp₁ hp₂ => by
    set R : ℝ := 1 + ∑ x ∈ S₁, if (p : ℝ) < (x : ℝ) then σ₁.weights x else 0
    have hR_ge : 1 ≤ R := by linarith [hsum_nn σ₁ fun x => (p : ℝ) < x]
    have hp_val : (p : ℝ) * R = expectedPayoff₂ σ₁ σ₂ :=
      (expectedPayoff₂Pure_eq_mul σ₁ p).symm.trans
        (eq_of_mem_support_of_le σ₂ _ _ rfl h₂ hp₂)
    have hp_pos : 0 < (p : ℝ) := by nlinarith
    have hw_pos : 0 < σ₁.weights p :=
      (σ₁.weights_nonneg p).lt_of_ne' (Finsupp.mem_support_iff.1 hp₁)
    set ε : ℝ := min ((p : ℝ) / 2) ((p : ℝ) * σ₁.weights p / (2 * (R + σ₁.weights p)))
    have hε_pos : 0 < ε := lt_min (half_pos hp_pos) (div_pos (mul_pos hp_pos hw_pos) (by linarith))
    have hε_le1 : ε ≤ (p : ℝ) / 2 := min_le_left _ _
    have hmul_ε : ε * (2 * (R + σ₁.weights p)) ≤ (p : ℝ) * σ₁.weights p :=
      (le_div_iff₀ (by linarith)).1 (min_le_right _ _)
    let y' : Icc (0 : ℝ) 1 :=
      ⟨(p : ℝ) - ε, by constructor <;> linarith [p.property.1, p.property.2]⟩
    have hsum_ge : R + σ₁.weights p ≤
        1 + ∑ x ∈ S₁, if (y' : ℝ) < (x : ℝ) then σ₁.weights x else 0 := by
      have hadd : ∑ x ∈ S₁, ((if (p : ℝ) < (x : ℝ) then σ₁.weights x else 0) +
            (if x = p then σ₁.weights x else 0)) ≤
          ∑ x ∈ S₁, (if (y' : ℝ) < (x : ℝ) then σ₁.weights x else 0) :=
        Finset.sum_le_sum fun x _ => by
          rcases eq_or_ne x p with rfl | hxp
          · simp [show (y' : ℝ) < x by dsimp only [y']; linarith]
          · split_ifs with h1 h2 h2
            · simp
            · exact absurd (by dsimp only [y'] at h2; linarith) h2
            · simp [σ₁.weights_nonneg x]
            · simp
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' S₁ p σ₁.weights, ite_eq_left hp₁] at hadd
      linarith
    have hdev : expectedPayoff₂ σ₁ σ₂ < expectedPayoff₂Pure σ₁ y' := by
      rw [expectedPayoff₂Pure_eq_mul, ← hp_val]
      have h1 := mul_le_mul_of_nonneg_left hsum_ge y'.property.1
      dsimp only [y'] at h1 ⊢
      nlinarith
    exact hdev.not_ge (h₂ y')
  have hraise {M p' : Icc (0 : ℝ) 1} (hgt : (M : ℝ) < p')
      (σ : Convexity.StdSimplex ℝ (Icc (0 : ℝ) 1)) (P : Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1 → Prop)
      (hiff : ∀ y ∈ σ.weights.support, P p' y ↔ P M y) :
      (M : ℝ) * (1 + ∑ y ∈ σ.weights.support, if P M y then σ.weights y else 0) <
        (p' : ℝ) * (1 + ∑ y ∈ σ.weights.support, if P p' y then σ.weights y else 0) := by
    rw [Finset.sum_congr rfl fun y hy => if_congr (hiff y hy).symm rfl rfl]
    exact mul_lt_mul_of_pos_right hgt (by linarith [hsum_nn σ (P p')])
  set M₁ := S₁.max' hS₁_ne
  set M₂ := S₂.max' hS₂_ne
  have hM₁_mem : M₁ ∈ S₁ := Finset.max'_mem S₁ hS₁_ne
  have hM₂_mem : M₂ ∈ S₂ := Finset.max'_mem S₂ hS₂_ne
  rcases lt_or_gt_of_ne (fun heq : (M₁ : ℝ) = M₂ =>
      Finset.disjoint_left.1 hdisj hM₁_mem (Subtype.ext heq ▸ hM₂_mem)) with hlt | hgt
  · obtain ⟨x', hx'_gt, hx'_gap⟩ := exists_gap_raise ⟨M₂, hM₂_mem, hlt⟩
    have hstrict := hraise hx'_gt σ₂ (fun a b => (a : ℝ) ≤ b) fun y hy =>
      ⟨fun h => by linarith, fun h => (hx'_gap y hy (h.lt_of_ne fun heq =>
        Finset.disjoint_left.1 hdisj hM₁_mem (Subtype.ext heq ▸ hy))).le⟩
    rw [← expectedPayoff₁Pure_eq_mul, ← expectedPayoff₁Pure_eq_mul,
      eq_of_mem_support_of_le σ₁ _ _ rfl h₁ hM₁_mem] at hstrict
    exact hstrict.not_ge (h₁ x')
  · obtain ⟨y', hy'_gt, hy'_gap⟩ := exists_gap_raise ⟨M₁, hM₁_mem, hgt⟩
    have hstrict := hraise hy'_gt σ₁ (fun a b => (a : ℝ) < b) fun x hx =>
      ⟨fun h => by linarith, fun h => hy'_gap x hx h⟩
    rw [← expectedPayoff₂Pure_eq_mul, ← expectedPayoff₂Pure_eq_mul,
      eq_of_mem_support_of_le σ₂ _ _ rfl h₂ hM₂_mem] at hstrict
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
  refine (integral_mono_ae hint (integrable_const (borelPayoff₁ μ₁ μ₂)) ?_).trans_eq (by simp)
  filter_upwards [ae_iff.2 hsupp] with x hx
  exact h.br₁ x hx

/-- In any Borel mixed Nash equilibrium, seller 2 cannot strictly gain by deviating to any Borel
probability measure `μ₂'` supported on `[0, 1]`. -/
theorem IsBorelMixedNash.borelPayoff₂_le {μ₁ μ₂ : Measure ℝ} (h : IsBorelMixedNash μ₁ μ₂)
    {μ₂' : Measure ℝ} [IsProbabilityMeasure μ₂'] (hsupp : μ₂' (Icc (0 : ℝ) 1)ᶜ = 0)
    (hint : Integrable (fun y => borelPayoff₂Pure μ₁ y) μ₂') :
    borelPayoff₂ μ₁ μ₂' ≤ borelPayoff₂ μ₁ μ₂ := by
  refine (integral_mono_ae hint (integrable_const (borelPayoff₂ μ₁ μ₂)) ?_).trans_eq (by simp)
  filter_upwards [ae_iff.2 hsupp] with y hy
  exact h.br₂ y hy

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
  refine measure_mono_null (t := ∅) (fun u ⟨hnot, hu0, hu1⟩ => hnot ⟨?_, ?_⟩) measure_empty
  · rw [one_div, inv_le_inv₀ two_pos (by linarith)]
    linarith
  · exact inv_le_one_of_one_le₀ (by linarith)

theorem pricingEqMeasure_compl_Icc_zero_one :
    pricingEqMeasure (Icc (0 : ℝ) 1)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.2 (Icc_subset_Icc_left (by norm_num)))
    pricingEqMeasure_compl_Icc_half_one

private theorem pricingEqMeasure_real_Ici {x : ℝ} (hx1 : x ≤ 1) :
    pricingEqMeasure.real (Ici x) = if x < 1 / 2 then 1 else x⁻¹ - 1 := by
  rw [measureReal_def, pricingEqMeasure, Measure.map_apply measurable_invSubTwo measurableSet_Ici,
    Measure.restrict_apply (measurable_invSubTwo measurableSet_Ici)]
  split_ifs with hhalf
  · rw [inter_eq_right.2 fun u (hu : u ∈ Icc (0 : ℝ) 1) => by
        have : (1 / 2 : ℝ) ≤ (2 - u)⁻¹ := by
          rw [one_div, inv_le_inv₀ two_pos (by linarith [hu.2])]
          linarith [hu.1]
        change x ≤ (2 - u)⁻¹
        linarith,
      Real.volume_Icc, sub_zero, ENNReal.ofReal_one, ENNReal.toReal_one]
  · have hx_pos : 0 < x := by linarith
    have hset : ((fun u : ℝ => (2 - u)⁻¹) ⁻¹' Ici x) ∩ Icc (0 : ℝ) 1 = Icc (2 - x⁻¹) 1 := by
      ext u
      simp only [mem_inter_iff, mem_preimage, mem_Ici, mem_Icc]
      refine ⟨fun ⟨hle, _, hu1⟩ => ⟨by have := inv_anti₀ hx_pos hle; rw [inv_inv] at this; linarith,
          hu1⟩, fun ⟨hlo, hu1⟩ => ?_⟩
      have hxinv_le : x⁻¹ ≤ 2 := by
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) (not_lt.1 hhalf)
      have hpos : (0 : ℝ) < 2 - u := by linarith
      exact ⟨by have := inv_anti₀ hpos (show 2 - u ≤ x⁻¹ by linarith); rwa [inv_inv] at this,
        by linarith, hu1⟩
    rw [hset, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith [(one_le_inv₀ hx_pos).2 hx1])]
    ring

private theorem pricingEqMeasure_real_Ioi {x : ℝ} (hx1 : x ≤ 1) :
    pricingEqMeasure.real (Ioi x) = if x < 1 / 2 then 1 else x⁻¹ - 1 := by
  have hsingle : pricingEqMeasure {x} = 0 := by
    rw [pricingEqMeasure, Measure.map_apply measurable_invSubTwo (measurableSet_singleton x),
      Measure.restrict_apply (measurable_invSubTwo (measurableSet_singleton x))]
    exact measure_mono_null (t := {2 - x⁻¹}) (fun u ⟨hu, _, _⟩ => by
      simp only [mem_preimage, mem_singleton_iff] at hu ⊢
      linarith [show x⁻¹ = 2 - u by rw [← hu, inv_inv]]) Real.volume_singleton
  rw [measureReal_def, show Ioi x = Ici x \ {x} by ext y; simp [lt_iff_le_and_ne],
    measure_sdiff_null hsingle, ← measureReal_def, pricingEqMeasure_real_Ici hx1]

private theorem integral_ite_two_mul_pricingEqMeasure {x : ℝ} (P : ℝ → Prop) [DecidablePred P]
    (hs : MeasurableSet {y | P y})
    (hμ : pricingEqMeasure.real {y | P y} = if x < 1 / 2 then 1 else x⁻¹ - 1) :
    ∫ y, (if P y then 2 * x else x) ∂pricingEqMeasure = if x < 1 / 2 then 2 * x else 1 := by
  have := isProbabilityMeasure_pricingEqMeasure
  have hfun : (fun y => if P y then 2 * x else x) =
      fun y => x + ({y | P y}).indicator (fun _ => x) y := by
    ext y
    by_cases h : P y
    · rw [ite_eq_left h, indicator_of_mem h]
      ring
    · rw [ite_eq_right h, indicator_of_notMem h, add_zero]
  rw [hfun, integral_add (integrable_const x) ((integrable_const x).indicator hs), integral_const,
    integral_indicator_const _ hs, smul_eq_mul, smul_eq_mul, measureReal_def, measure_univ,
    ENNReal.toReal_one, one_mul, hμ]
  split_ifs with hhalf
  · ring
  · have hx_pos : (0 : ℝ) < x := by linarith
    field_simp [hx_pos.ne']
    ring

/-- Seller 1's exact expected payoff against `pricingEqMeasure` for any `x ∈ [0, 1]`: `2 x` on
`[0, 1 / 2)` and identically `1` on `[1 / 2, 1]`. -/
theorem borelPayoff₁Pure_pricingEqMeasure {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    borelPayoff₁Pure x pricingEqMeasure = if x < 1 / 2 then 2 * x else 1 :=
  integral_ite_two_mul_pricingEqMeasure (fun y => x ≤ y) measurableSet_Ici
    (pricingEqMeasure_real_Ici hx.2)

/-- Seller 2's exact expected payoff against `pricingEqMeasure` for any `y ∈ [0, 1]`: `2 y` on
`[0, 1 / 2)` and identically `1` on `[1 / 2, 1]`. -/
theorem borelPayoff₂Pure_pricingEqMeasure {y : ℝ} (hy : y ∈ Icc (0 : ℝ) 1) :
    borelPayoff₂Pure pricingEqMeasure y = if y < 1 / 2 then 2 * y else 1 :=
  integral_ite_two_mul_pricingEqMeasure (fun x => y < x) measurableSet_Ioi
    (pricingEqMeasure_real_Ioi hy.2)

theorem borelPayoff₁_pricingEqMeasure :
    borelPayoff₁ pricingEqMeasure pricingEqMeasure = 1 := by
  have := isProbabilityMeasure_pricingEqMeasure
  rw [borelPayoff₁, integral_congr_ae (by
    filter_upwards [ae_iff.2 pricingEqMeasure_compl_Icc_half_one] with x hx
    rw [borelPayoff₁Pure_pricingEqMeasure ⟨by linarith [hx.1], hx.2⟩,
      ite_eq_right (not_lt.2 hx.1)])]
  simp

theorem borelPayoff₂_pricingEqMeasure :
    borelPayoff₂ pricingEqMeasure pricingEqMeasure = 1 := by
  have := isProbabilityMeasure_pricingEqMeasure
  rw [borelPayoff₂, integral_congr_ae (by
    filter_upwards [ae_iff.2 pricingEqMeasure_compl_Icc_half_one] with y hy
    rw [borelPayoff₂Pure_pricingEqMeasure ⟨by linarith [hy.1], hy.2⟩,
      ite_eq_right (not_lt.2 hy.1)])]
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
