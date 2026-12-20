/-
Copyright (c) 2026 Swarat Chaudhuri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Swarat Chaudhuri, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Boolean.Formula.AdaptiveShrinkageCorrelation.SiblingClean
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Adaptive heavy-variable restriction tree and finite-tree supermartingales

This module formalizes the finite adaptive heavy-variable restriction process and its two
elementary supermartingales used in the Komargodski–Raz correlation bound [KomargodskiRaz2013],
entirely via finite tree induction without `MeasureTheory` or Azuma–Hoeffding filtrations:

1. **Adaptive restriction expectation (`adaptiveExpect`) and exact uniformity
   (`adaptiveExpect_finishUniform`):** starting from all `m` coordinates live, the tree repeatedly
   sibling-cleans the formula, restricts an `M`-heavy live variable (`L ≤ M * occ v`) with a fair
   coin when `2 ≤ L`, and otherwise picks a uniformly random live variable and bit, stopping once
   `live.card ≤ 2 * K_live`. Finishing the remaining live coordinates uniformly reproduces the exact
   uniform average on `BitString m`.
2. **State invariant (`AdaptiveStateInv`):** tracks dead-variable elimination, cylinder semantic
   agreement with `F₀`, exponential shrinkage under heavy steps, the `⌈M * log L₀⌉₊` heavy-step
   cap, and `2 * K_live ≤ live.card`.
3. **Shrinkage supermartingale (`shrinkPot`, `adaptiveExpect_shrinkPot_le`):**
   `L_t ^ (ε₀ * M) * (n_t + 1) ^ (-γ)` with `γ = (3 / 2) * (1 - ε₀) * (ε₀ * M)` is a
   supermartingale along the adaptive tree.
4. **Block-survival convexity supermartingale (`blockPot`, `adaptiveExpect_blockPot_le`):**
   `2 ^ (H_max - H_t) * (1 - K_live / n_t) ^ (live_t ∩ B).card` is a supermartingale for every
   target coordinate block `B`.

## Main definitions

* `Cslib.Circuits.Boolean.AdaptiveShrinkage.adaptiveExpect`: finite-tree expectation under the
  adaptive heavy-variable restriction process.
* `Cslib.Circuits.Boolean.AdaptiveShrinkage.AdaptiveStateInv`: `Prop`-valued record of invariants
  maintained along every path of the adaptive restriction tree.
* `Cslib.Circuits.Boolean.AdaptiveShrinkage.finishUniform`: uniform average of a function over
  completions of a partial assignment on `live`.
* `Cslib.Circuits.Boolean.AdaptiveShrinkage.shrinkPot`: shrinkage supermartingale potential.
* `Cslib.Circuits.Boolean.AdaptiveShrinkage.blockPot`: block-survival convexity supermartingale
  potential.

## Main results

* `Cslib.Circuits.Boolean.AdaptiveShrinkage.adaptiveExpect_finishUniform`: exact uniformity of
  the adaptive restriction tree followed by uniform completion.
* `Cslib.Circuits.Boolean.AdaptiveShrinkage.adaptiveExpect_shrinkPot_le`: shrinkage
  supermartingale inequality.
* `Cslib.Circuits.Boolean.AdaptiveShrinkage.adaptiveExpect_blockPot_le`: block-survival
  supermartingale inequality.

## Implementation notes

* `AdaptiveStateInv` is a `Prop`-valued `structure` with named fields rather than a nested
  conjunction so transition lemmas and downstream correlation proofs access invariants by field
  name (`hinv.occ_eq_zero`, `hinv.eval_eq`, `hinv.heavySteps_le`, `hinv.two_mul_le_card`).
* `adaptiveExpect`, `finishUniform`, `shrinkPot`, and `blockPot` are marked `@[expose]` where
  needed so `FiniteBound` can unfold their defining expressions under Lean's `module` system while
  keeping the elementary analytical step lemmas strictly private to this file.

## References

* [KomargodskiRaz2013]
* [Subbotovskaya1961]
-/

public section

namespace Cslib.Circuits.Boolean.AdaptiveShrinkage

open Cslib.BitString Finset Function
open Cslib.Circuits.Formula.Hastad

variable {m : ℕ}

/-! ### Elementary supermartingale step inequalities -/

/-- Truncated Subbotovskaya MGF inequality: for `0 ≤ ε₀`, `0 ≤ Y ≤ 1`, and `M * Y ≤ 2`,
`(1 - Y) ^ (ε₀ * M) ≤ 1 - (1 - ε₀) * (ε₀ * M) * Y`. -/
private theorem rpow_one_sub_le_linear {M : ℕ} {ε₀ Y : ℝ}
    (hε₀0 : 0 ≤ ε₀) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1) (hMY : (M : ℝ) * Y ≤ 2) :
    (1 - Y) ^ (ε₀ * (M : ℝ)) ≤ 1 - (1 - ε₀) * (ε₀ * (M : ℝ)) * Y := by
  have hlam : 0 ≤ ε₀ * M := mul_nonneg hε₀0 (Nat.cast_nonneg M)
  have h1 := Real.rpow_le_rpow (sub_nonneg.mpr hY1)
    (show 1 - Y ≤ Real.exp (-Y) by linarith [Real.add_one_le_exp (-Y)]) hlam
  rw [← Real.exp_mul, show -Y * (ε₀ * M) = -(ε₀ * M * Y) by ring] at h1
  have h2 := Real.exp_neg_le_one_sub_add_sq_div_two (x := ε₀ * M * Y) (mul_nonneg hlam hY0)
  have hsq : 0 ≤ ε₀ * (ε₀ * M * Y) * (2 - M * Y) :=
    mul_nonneg (mul_nonneg hε₀0 (mul_nonneg hlam hY0)) (sub_nonneg.mpr hMY)
  linarith [show 1 - (1 - ε₀) * (ε₀ * M) * Y - (1 - ε₀ * M * Y + (ε₀ * M * Y) ^ 2 / 2) =
    ε₀ * (ε₀ * M * Y) * (2 - M * Y) / 2 by ring]

/-- Deterministic drift comparison: if `c ≤ exp (-γ / n)`, `n ≥ 1`, `γ ≥ 0`, and `a ≥ 0`, then
`c * (a * n ^ (-γ)) ≤ a * (n + 1) ^ (-γ)`. -/
private theorem mul_exp_neg_div_rpow_le {n : ℕ} (hn : 1 ≤ n) {γ c a : ℝ}
    (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hc : c ≤ Real.exp (-γ / (n : ℝ))) :
    c * (a * (n : ℝ) ^ (-γ)) ≤ a * ((n + 1 : ℕ) : ℝ) ^ (-γ) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hle : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) * Real.exp (1 / (n : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (1 / (n : ℝ))) hn0.le
    rw [mul_add, mul_one_div_cancel hn0.ne', mul_one, add_comm] at h
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hdrift := Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (Nat.succ_pos n)) hle
    (neg_nonpos.mpr hγ)
  rw [Real.mul_rpow hn0.le (Real.exp_pos _).le, ← Real.exp_mul,
    show 1 / (n : ℝ) * -γ = -γ / (n : ℝ) by ring, mul_comm] at hdrift
  have h1 := mul_le_mul_of_nonneg_right hc (mul_nonneg ha (Real.rpow_nonneg hn0.le (-γ)))
  rw [mul_left_comm (Real.exp _)] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left hdrift ha)

/-- Exact one-step convexity supermartingale inequality for block survival on a non-heavy step. -/
private theorem block_convexity_step {n K A : ℕ} (hnK : 2 * K < n) :
    ((A : ℝ) / (n : ℝ)) * (1 - (K : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ (A - 1) +
      (1 - (A : ℝ) / (n : ℝ)) * (1 - (K : ℝ) / ((n - 1 : ℕ) : ℝ)) ^ A ≤
      (1 - (K : ℝ) / (n : ℝ)) ^ A := by
  by_cases h0 : A = 0 ∨ K = 0
  · rcases h0 with rfl | rfl <;> simp
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnm1 : (0 : ℝ) < (n : ℝ) - 1 := sub_pos.mpr (by exact_mod_cast (show 1 < n by omega))
  rw [Nat.cast_sub (by omega), Nat.cast_one]
  set q : ℝ := 1 - (K : ℝ) / ((n : ℝ) - 1)
  set r : ℝ := 1 - (K : ℝ) / (n : ℝ)
  have hq : 0 < q := sub_pos.mpr ((div_lt_one hnm1).mpr (by
    have hKn : (K : ℝ) + 1 < n := by exact_mod_cast (show K + 1 < n by omega)
    linarith))
  have hrq : r - q = (1 - q) / (n : ℝ) := by
    simp only [q, r, sub_sub_cancel]
    rw [sub_sub_sub_cancel_left, div_sub_div _ _ hnm1.ne' hn0.ne', div_div]
    ring
  have hnn : (0 : ℝ) ≤ (r - q) / q :=
    hrq ▸ div_nonneg (div_nonneg (sub_nonneg.mpr (sub_le_self 1
      (div_nonneg (Nat.cast_nonneg _) hnm1.le))) hn0.le) hq.le
  have hbern := mul_le_mul_of_nonneg_left
    (one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ (r - q) / q) A) (pow_nonneg hq.le A)
  rw [one_add_div hq.ne', add_sub_cancel, ← mul_pow, mul_div_cancel₀ _ hq.ne'] at hbern
  have hpow : q ^ A = q ^ (A - 1) * q :=
    Nat.sub_add_cancel (show 1 ≤ A by omega) ▸ pow_succ q (A - 1)
  refine le_trans (le_of_eq ?_) hbern
  rw [hpow, mul_add, mul_one, mul_assoc (q ^ (A - 1)), mul_left_comm q,
    mul_div_cancel₀ _ hq.ne', hrq]
  ring

/-! ### Finite adaptive heavy-variable restriction tree and state invariant -/

/-- Expectation of a terminal payoff `Φ F_T live_T y_T H_T` under the finite adaptive
heavy-variable restriction tree stopping once `live.card ≤ 2 * K_live`. -/
@[expose] noncomputable def adaptiveExpect (M K_live : ℕ)
    (Φ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) : ℝ :=
  let F' := F.siblingClean
  if live.card ≤ 2 * K_live then
    Φ F' live y H
  else if hheavy : 2 ≤ F'.leafSize ∧ ∃ v ∈ live, F'.leafSize ≤ M * F'.occ v then
    (1 / 2 : ℝ) *
      (adaptiveExpect M K_live Φ (F'.restrictSimplify (Classical.choose hheavy.2) false)
          (live.erase (Classical.choose hheavy.2))
          (Function.update y (Classical.choose hheavy.2) false) (H + 1) +
        adaptiveExpect M K_live Φ (F'.restrictSimplify (Classical.choose hheavy.2) true)
          (live.erase (Classical.choose hheavy.2))
          (Function.update y (Classical.choose hheavy.2) true) (H + 1))
  else
    (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
      (adaptiveExpect M K_live Φ (F'.restrictSimplify v.val false) (live.erase v.val)
          (Function.update y v.val false) H +
        adaptiveExpect M K_live Φ (F'.restrictSimplify v.val true) (live.erase v.val)
          (Function.update y v.val true) H)
termination_by live.card
decreasing_by
  all_goals
    first
    | exact Finset.card_erase_lt_of_mem v.property
    | exact Finset.card_erase_lt_of_mem (Classical.choose_spec hheavy.2).1

private theorem pos_of_heavy {M : ℕ} {F : DMFormula m} {v : Fin m}
    (hF2 : 2 ≤ F.leafSize) (hheavy : F.leafSize ≤ M * F.occ v) : 1 ≤ M :=
  Nat.pos_of_ne_zero fun hM => by
    rw [hM, Nat.zero_mul] at hheavy
    omega

private theorem leafSize_restrictSimplify_le_exp_of_heavy {M : ℕ}
    {F : DMFormula m} {v : Fin m} (hF2 : 2 ≤ F.leafSize) (hheavy : F.leafSize ≤ M * F.occ v)
    (b : Bool) :
    ((F.restrictSimplify v b).leafSize : ℝ) ≤
      Real.exp (-(1 / (M : ℝ))) * (F.leafSize : ℝ) := by
  have h1 : ((F.restrictSimplify v b).leafSize : ℝ) + (F.occ v : ℝ) ≤ F.leafSize := by
    exact_mod_cast DMFormula.leafSize_restrictSimplify_add_occ_le F v b
  have h2 : (F.leafSize : ℝ) / M ≤ F.occ v :=
    (div_le_iff₀' (Nat.cast_pos.mpr (pos_of_heavy hF2 hheavy))).mpr (by exact_mod_cast hheavy)
  have h3 : ((F.restrictSimplify v b).leafSize : ℝ) ≤ (1 - 1 / (M : ℝ)) * F.leafSize := by
    linarith [show (1 - 1 / (M : ℝ)) * F.leafSize = F.leafSize - F.leafSize / M by ring]
  exact h3.trans (mul_le_mul_of_nonneg_right
    (by linarith [Real.add_one_le_exp (-(1 / (M : ℝ)))]) (Nat.cast_nonneg _))

private theorem occ_restrictSimplify_eq_zero_of_not_mem_erase {F' : DMFormula m}
    {live : Finset (Fin m)} (hocc' : ∀ w, w ∉ live → F'.occ w = 0)
    (v : Fin m) (b : Bool) (w : Fin m) (hw : w ∉ live.erase v) :
    (F'.restrictSimplify v b).occ w = 0 := by
  by_cases hwv : w = v
  · exact hwv ▸ DMFormula.occ_restrictSimplify_self F' w b
  · exact Nat.eq_zero_of_le_zero ((DMFormula.occ_restrictSimplify_le F' v w b).trans_eq
      (hocc' w fun hmem => hw (mem_erase.mpr ⟨hwv, hmem⟩)))

/-- State invariant maintained along every path of the adaptive heavy-variable restriction tree. -/
structure AdaptiveStateInv (L₀ M K_live : ℕ) (F₀ : DMFormula m)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) : Prop where
  /-- Variables outside `live` no longer occur in `F`. -/
  occ_eq_zero : ∀ v, v ∉ live → F.occ v = 0
  /-- On inputs agreeing with `y` outside `live`, `F` agrees with `F₀`. -/
  eval_eq : ∀ z : BitString m, (∀ i, i ∉ live → z i = y i) → F.eval z = F₀.eval z
  /-- Heavy-variable steps shrink `F.leafSize` exponentially in `H / M`. -/
  leafSize_mul_exp_le : (F.leafSize : ℝ) * Real.exp ((H : ℝ) / (M : ℝ)) ≤ L₀
  /-- The count of heavy steps never exceeds `⌈M * log L₀⌉₊`. -/
  heavySteps_le : H ≤ ⌈(M : ℝ) * Real.log L₀⌉₊
  /-- At least `2 * K_live` variables remain live. -/
  two_mul_le_card : 2 * K_live ≤ live.card

/-- Initial root state satisfies `AdaptiveStateInv`. -/
theorem AdaptiveStateInv.init {L₀ M K_live : ℕ} (hK : 2 * K_live ≤ m)
    (F₀ : DMFormula m) (hL : F₀.leafSize ≤ L₀) :
    AdaptiveStateInv L₀ M K_live F₀ F₀ univ (fun _ => false) 0 where
  occ_eq_zero _ hv := (hv (mem_univ _)).elim
  eval_eq _ _ := rfl
  leafSize_mul_exp_le := by simpa using Nat.cast_le (α := ℝ).mpr hL
  heavySteps_le := Nat.zero_le _
  two_mul_le_card := by simpa using hK

private theorem AdaptiveStateInv.siblingClean {L₀ M K_live : ℕ} {F₀ F : DMFormula m}
    {live : Finset (Fin m)} {y : BitString m} {H : ℕ}
    (h : AdaptiveStateInv L₀ M K_live F₀ F live y H) :
    AdaptiveStateInv L₀ M K_live F₀ F.siblingClean live y H where
  occ_eq_zero v hv :=
    Nat.eq_zero_of_le_zero ((DMFormula.occ_siblingClean_le F v).trans_eq (h.occ_eq_zero v hv))
  eval_eq z hz := (DMFormula.eval_siblingClean F z).trans (h.eval_eq z hz)
  leafSize_mul_exp_le :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (DMFormula.leafSize_siblingClean_le F))
      (Real.exp_pos _).le).trans h.leafSize_mul_exp_le
  heavySteps_le := h.heavySteps_le
  two_mul_le_card := h.two_mul_le_card

private theorem AdaptiveStateInv.nonHeavyStep {L₀ M K_live : ℕ} {F₀ F : DMFormula m}
    {live : Finset (Fin m)} {y : BitString m} {H : ℕ}
    (h : AdaptiveStateInv L₀ M K_live F₀ F live y H) (hlt : 2 * K_live < live.card)
    {v : Fin m} (hv : v ∈ live) (b : Bool) :
    AdaptiveStateInv L₀ M K_live F₀ (F.restrictSimplify v b) (live.erase v)
      (Function.update y v b) H where
  occ_eq_zero := occ_restrictSimplify_eq_zero_of_not_mem_erase h.occ_eq_zero v b
  eval_eq z hz := by
    rw [DMFormula.eval_restrictSimplify,
      Function.update_eq_self_iff.mpr (by simpa using (hz v (notMem_erase v live)).symm)]
    refine h.eval_eq z fun i hi => ?_
    have hiv : i ≠ v := fun heq => hi (heq ▸ hv)
    simpa [Function.update_of_ne hiv] using hz i fun hmem => hi (mem_of_mem_erase hmem)
  leafSize_mul_exp_le :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (DMFormula.leafSize_restrictSimplify_le F v b))
      (Real.exp_pos _).le).trans h.leafSize_mul_exp_le
  heavySteps_le := h.heavySteps_le
  two_mul_le_card := card_erase_of_mem hv ▸ Nat.le_sub_one_of_lt hlt

private theorem AdaptiveStateInv.heavyStep {L₀ M K_live : ℕ}
    {F₀ F : DMFormula m} {live : Finset (Fin m)} {y : BitString m} {H : ℕ}
    (h : AdaptiveStateInv L₀ M K_live F₀ F live y H) (hlt : 2 * K_live < live.card)
    (hF2 : 2 ≤ F.leafSize) {v : Fin m} (hv : v ∈ live) (hheavy : F.leafSize ≤ M * F.occ v)
    (b : Bool) :
    AdaptiveStateInv L₀ M K_live F₀ (F.restrictSimplify v b) (live.erase v)
      (Function.update y v b) (H + 1) := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (pos_of_heavy hF2 hheavy)
  have hbase := h.nonHeavyStep hlt hv b
  have hexp_lt : Real.exp ((H : ℝ) / (M : ℝ)) < L₀ :=
    (lt_mul_of_one_lt_left (Real.exp_pos _)
      (by exact_mod_cast (show 1 < F.leafSize by omega))).trans_le h.leafSize_mul_exp_le
  refine ⟨hbase.occ_eq_zero, hbase.eval_eq, ?_,
    Nat.lt_ceil.mpr ((div_lt_iff₀' hMpos).mp
      ((Real.lt_log_iff_exp_lt ((Real.exp_pos _).trans hexp_lt)).mpr hexp_lt)),
    hbase.two_mul_le_card⟩
  have h1 := mul_le_mul_of_nonneg_right
    (leafSize_restrictSimplify_le_exp_of_heavy hF2 hheavy b)
    (Real.exp_pos (((H + 1 : ℕ) : ℝ) / (M : ℝ))).le
  rw [mul_right_comm, mul_comm _ (F.leafSize : ℝ), ← Real.exp_add,
    show -(1 / (M : ℝ)) + ((H + 1 : ℕ) : ℝ) / (M : ℝ) = (H : ℝ) / M by
      rw [Nat.cast_add, Nat.cast_one]
      ring] at h1
  exact h1.trans h.leafSize_mul_exp_le

/-! ### Linearity, monotonicity, and exact uniformity of `adaptiveExpect` -/

section AdaptiveExpectAPI

variable {M K_live : ℕ}

/-- Monotonicity of `adaptiveExpect` restricted to reachable states satisfying
`AdaptiveStateInv`. -/
theorem adaptiveExpect_mono_on {L₀ : ℕ}
    {F₀ : DMFormula m} {Φ₁ Φ₂ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ}
    (hle : ∀ F live y H, AdaptiveStateInv L₀ M K_live F₀ F live y H → live.card ≤ 2 * K_live →
      Φ₁ F live y H ≤ Φ₂ F live y H)
    {F : DMFormula m} {live : Finset (Fin m)} {y : BitString m} {H : ℕ}
    (hinv : AdaptiveStateInv L₀ M K_live F₀ F live y H) :
    adaptiveExpect M K_live Φ₁ F live y H ≤ adaptiveExpect M K_live Φ₂ F live y H := by
  induction live using Finset.strongInduction generalizing F y H with
  | H live ih =>
    rw [adaptiveExpect, adaptiveExpect]
    dsimp only
    have hinv' := hinv.siblingClean
    split_ifs with hstop hheavy
    · exact hle _ _ _ _ hinv' hstop
    · obtain ⟨hv, hh⟩ := Classical.choose_spec hheavy.2
      exact mul_le_mul_of_nonneg_left (add_le_add
        (ih _ (erase_ssubset hv) (hinv'.heavyStep (by omega) hheavy.1 hv hh false))
        (ih _ (erase_ssubset hv) (hinv'.heavyStep (by omega) hheavy.1 hv hh true)))
        (one_div_nonneg.mpr zero_le_two)
    · exact mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => add_le_add
        (ih _ (erase_ssubset v.property) (hinv'.nonHeavyStep (by omega) v.property false))
        (ih _ (erase_ssubset v.property) (hinv'.nonHeavyStep (by omega) v.property true)))
        (one_div_nonneg.mpr (mul_nonneg zero_le_two (Nat.cast_nonneg _)))

private theorem adaptiveExpect_linear (a b : ℝ)
    (Φ₁ Φ₂ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live
        (fun F' l' y' H' => a * Φ₁ F' l' y' H' + b * Φ₂ F' l' y' H') F live y H =
      a * adaptiveExpect M K_live Φ₁ F live y H + b * adaptiveExpect M K_live Φ₂ F live y H := by
  induction live using Finset.strongInduction generalizing F y H with
  | H live ih =>
    rw [adaptiveExpect, adaptiveExpect, adaptiveExpect]
    dsimp only
    split_ifs with hstop hheavy
    · rfl
    · have hv := (Classical.choose_spec hheavy.2).1
      rw [ih _ (erase_ssubset hv), ih _ (erase_ssubset hv)]
      ring
    · conv_rhs =>
        rw [mul_left_comm a, mul_left_comm b, ← mul_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine congrArg _ (sum_congr rfl fun v _ => ?_)
      rw [ih _ (erase_ssubset v.property), ih _ (erase_ssubset v.property)]
      ring

/-- Additivity of `adaptiveExpect`. -/
theorem adaptiveExpect_add
    (Φ₁ Φ₂ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live (fun F' l' y' H' => Φ₁ F' l' y' H' + Φ₂ F' l' y' H') F live y H =
      adaptiveExpect M K_live Φ₁ F live y H + adaptiveExpect M K_live Φ₂ F live y H := by
  simpa only [one_mul] using
    adaptiveExpect_linear (M := M) (K_live := K_live) 1 1 Φ₁ Φ₂ F live y H

/-- Scalar homogeneity of `adaptiveExpect`. -/
theorem adaptiveExpect_const_mul (c : ℝ)
    (Φ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live (fun F' l' y' H' => c * Φ F' l' y' H') F live y H =
      c * adaptiveExpect M K_live Φ F live y H := by
  simpa only [zero_mul, add_zero] using
    adaptiveExpect_linear (M := M) (K_live := K_live) c 0 Φ Φ F live y H

/-- General finite-tree supermartingale induction principle for `adaptiveExpect`. -/
private theorem adaptiveExpect_le_of_step
    {Inv : DMFormula m → Finset (Fin m) → BitString m → ℕ → Prop}
    (Φ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (hInvC : ∀ F live y H, Inv F live y H → Inv F.siblingClean live y H)
    (hInvH : ∀ F live y H, Inv F live y H → 2 * K_live < live.card → 2 ≤ F.leafSize →
      ∀ v ∈ live, F.leafSize ≤ M * F.occ v → ∀ b,
        Inv (F.restrictSimplify v b) (live.erase v) (Function.update y v b) (H + 1))
    (hInvN : ∀ F live y H, Inv F live y H → 2 * K_live < live.card →
      ∀ v ∈ live, ∀ b,
        Inv (F.restrictSimplify v b) (live.erase v) (Function.update y v b) H)
    (hclean : ∀ F live y H, Inv F live y H → Φ F.siblingClean live y H ≤ Φ F live y H)
    (hheavy : ∀ F live y H, Inv F live y H → F.IsSiblingClean → 2 * K_live < live.card →
      2 ≤ F.leafSize → ∀ v ∈ live, F.leafSize ≤ M * F.occ v →
        (1 / 2 : ℝ) * (Φ (F.restrictSimplify v false) (live.erase v)
            (Function.update y v false) (H + 1) +
          Φ (F.restrictSimplify v true) (live.erase v)
            (Function.update y v true) (H + 1)) ≤ Φ F live y H)
    (hnonHeavy : ∀ F live y H, Inv F live y H → F.IsSiblingClean → 2 * K_live < live.card →
      ¬ (2 ≤ F.leafSize ∧ ∃ v ∈ live, F.leafSize ≤ M * F.occ v) →
        (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
          (Φ (F.restrictSimplify v.val false) (live.erase v.val) (Function.update y v.val false) H +
            Φ (F.restrictSimplify v.val true) (live.erase v.val) (Function.update y v.val true) H) ≤
          Φ F live y H)
    {F : DMFormula m} {live : Finset (Fin m)} {y : BitString m} {H : ℕ}
    (hinv : Inv F live y H) :
    adaptiveExpect M K_live Φ F live y H ≤ Φ F live y H := by
  induction live using Finset.strongInduction generalizing F y H with
  | H live ih =>
    rw [adaptiveExpect]
    dsimp only
    refine le_trans ?_ (hclean F live y H hinv)
    have hinv' := hInvC F live y H hinv
    have hsc := DMFormula.isSiblingClean_siblingClean F
    split_ifs with hstop hhv
    · exact le_rfl
    · obtain ⟨hv, hh⟩ := Classical.choose_spec hhv.2
      exact (mul_le_mul_of_nonneg_left (add_le_add
        (ih _ (erase_ssubset hv) (hInvH _ _ _ _ hinv' (by omega) hhv.1 _ hv hh false))
        (ih _ (erase_ssubset hv) (hInvH _ _ _ _ hinv' (by omega) hhv.1 _ hv hh true)))
        (one_div_nonneg.mpr zero_le_two)).trans (hheavy _ _ _ _ hinv' hsc (by omega) hhv.1 _ hv hh)
    · exact (mul_le_mul_of_nonneg_left (sum_le_sum fun v _ => add_le_add
        (ih _ (erase_ssubset v.property) (hInvN _ _ _ _ hinv' (by omega) _ v.property false))
        (ih _ (erase_ssubset v.property) (hInvN _ _ _ _ hinv' (by omega) _ v.property true)))
        (one_div_nonneg.mpr (mul_nonneg zero_le_two (Nat.cast_nonneg _)))).trans
        (hnonHeavy _ _ _ _ hinv' hsc (by omega) hhv)

private theorem adaptiveExpect_eq_of_step
    (Φ : DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (hclean : ∀ F live y H, Φ F.siblingClean live y H = Φ F live y H)
    (hstep : ∀ F live y H, 2 * K_live < live.card → ∀ v ∈ live, ∀ dH ≤ 1,
      (1 / 2 : ℝ) * (Φ (F.restrictSimplify v false) (live.erase v)
          (Function.update y v false) (H + dH) +
        Φ (F.restrictSimplify v true) (live.erase v)
          (Function.update y v true) (H + dH)) = Φ F live y H)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live Φ F live y H = Φ F live y H := by
  have hle (s : ℝ) : s * adaptiveExpect M K_live Φ F live y H ≤ s * Φ F live y H := by
    rw [← adaptiveExpect_const_mul]
    refine adaptiveExpect_le_of_step (Inv := fun _ _ _ _ => True)
      (fun F' l' y' H' => s * Φ F' l' y' H') (fun _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ _ => trivial)
      (fun F' l' y' H' _ => (congrArg (s * ·) (hclean F' l' y' H')).le)
      (fun F' l' y' H' _ _ hlt _ v hv _ =>
        le_of_eq (by rw [← mul_add, mul_left_comm, hstep F' l' y' H' hlt v hv 1 le_rfl]))
      (fun F' l' y' H' _ _ hlt _ => le_of_eq (by
        have hpos : (l'.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [sum_congr rfl (g := fun _ => 2 * (s * Φ F' l' y' H')) fun v _ => by
            have hs := hstep F' l' y' H' hlt v.val v.property 0 (Nat.zero_le 1)
            rw [Nat.add_zero] at hs
            rw [← mul_add, ← hs, mul_left_comm, ← mul_assoc (2 : ℝ),
              mul_one_div_cancel two_ne_zero, one_mul],
          sum_const, card_attach, nsmul_eq_mul, ← mul_assoc (l'.card : ℝ),
          mul_comm (l'.card : ℝ) 2, ← mul_assoc,
          one_div_mul_cancel (mul_ne_zero two_ne_zero hpos), one_mul]))
      trivial
  linarith [hle 1, hle (-1)]

/-- Expectation of a constant payoff under `adaptiveExpect`. -/
theorem adaptiveExpect_const (c : ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live (fun _ _ _ _ => c) F live y H = c :=
  adaptiveExpect_eq_of_step _ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ => by ring) F live y H

/-- Finite linearity of `adaptiveExpect` over `Finset.sum`. -/
theorem adaptiveExpect_sum {ι : Type*} (s : Finset ι)
    (Φ : ι → DMFormula m → Finset (Fin m) → BitString m → ℕ → ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live (fun F' l' y' H' => ∑ i ∈ s, Φ i F' l' y' H') F live y H =
      ∑ i ∈ s, adaptiveExpect M K_live (Φ i) F live y H := by
  classical
  induction s using Finset.induction with
  | empty => simpa using adaptiveExpect_const (M := M) (K_live := K_live) 0 F live y H
  | insert a s ha ih =>
    simp only [sum_insert ha]
    rw [adaptiveExpect_add, ih]

/-- Average of `f` over all completions of `y` on the remaining live coordinates `live`. -/
@[expose] noncomputable def finishUniform (f : BitString m → ℝ) (live : Finset (Fin m))
    (y : BitString m) : ℝ :=
  (1 / (2 : ℝ) ^ live.card) *
    ∑ z ∈ Finset.univ.filter (fun z : BitString m => ∀ i, i ∉ live → z i = y i), f z

/-- One fair-coin coordinate split leaves `finishUniform` invariant. -/
theorem finishUniform_step (f : BitString m → ℝ) (live : Finset (Fin m))
    (y : BitString m) {v : Fin m} (hv : v ∈ live) :
    (1 / 2 : ℝ) * (finishUniform f (live.erase v) (Function.update y v false) +
      finishUniform f (live.erase v) (Function.update y v true)) = finishUniform f live y := by
  let S := Finset.univ.filter fun z : BitString m => ∀ i, i ∉ live → z i = y i
  have hSb (b : Bool) : Finset.univ.filter (fun z : BitString m =>
      ∀ i, i ∉ live.erase v → z i = Function.update y v b i) = S.filter (fun z => z v = b) := by
    ext z
    simp only [S, mem_filter, mem_univ, true_and, mem_erase, not_and_or, not_not]
    grind [Function.update_self, Function.update_of_ne]
  simp only [finishUniform, hSb]
  rw [show S.filter (fun z => z v = true) = S.filter (fun z => ¬ z v = false) by
      simp only [Bool.eq_false_iff, not_not],
    ← mul_add, sum_filter_add_sum_filter_not S (fun z => z v = false) f,
    ← card_erase_add_one hv, pow_succ]
  ring

/-- **Exact uniformity of the adaptive heavy-variable restriction tree**: finishing the remaining
live coordinates with independent fair coins reproduces the exact uniform average on
`BitString m`. -/
theorem adaptiveExpect_finishUniform (f : BitString m → ℝ)
    (F : DMFormula m) (live : Finset (Fin m)) (y : BitString m) (H : ℕ) :
    adaptiveExpect M K_live (fun _ l' y' _ => finishUniform f l' y') F live y H =
      finishUniform f live y :=
  adaptiveExpect_eq_of_step _ (fun _ _ _ _ => rfl)
    (fun _ live y _ _ _ hv _ _ => finishUniform_step f live y hv) F live y H

end AdaptiveExpectAPI

/-! ### Shrinkage supermartingale -/

private theorem natCast_rpow_nonneg (n : ℕ) (x : ℝ) : 0 ≤ (n : ℝ) ^ x :=
  Real.rpow_nonneg (Nat.cast_nonneg n) x

/-- Shrinkage supermartingale potential: `0` once `F.leafSize ≤ 1`, otherwise
`F.leafSize ^ lam * (live.card + 1) ^ (-γ)`. -/
@[expose] noncomputable def shrinkPot (lam γ : ℝ) (F : DMFormula m)
    (live : Finset (Fin m)) : ℝ :=
  if F.leafSize ≤ 1 then 0
  else (F.leafSize : ℝ) ^ lam * ((live.card + 1 : ℕ) : ℝ) ^ (-γ)

/-- `shrinkPot` is always nonnegative. -/
theorem shrinkPot_nonneg (lam γ : ℝ) (F : DMFormula m) (live : Finset (Fin m)) :
    0 ≤ shrinkPot lam γ F live := by
  unfold shrinkPot
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (natCast_rpow_nonneg _ _) (natCast_rpow_nonneg _ _)

private theorem shrinkPot_siblingClean_le {lam γ : ℝ} (hlam : 0 ≤ lam)
    (F : DMFormula m) (live : Finset (Fin m)) :
    shrinkPot lam γ F.siblingClean live ≤ shrinkPot lam γ F live := by
  have hle := DMFormula.leafSize_siblingClean_le F
  by_cases h1 : F.siblingClean.leafSize ≤ 1
  · simp only [shrinkPot, h1, ↓reduceIte]
    exact shrinkPot_nonneg lam γ F live
  · have h2 : ¬ F.leafSize ≤ 1 := by omega
    simp only [shrinkPot, h1, h2, ↓reduceIte]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hle) hlam)
      (natCast_rpow_nonneg _ _)

/-- Truncated relative leaf-size drop `(min (L - L(F ↾ v=b)) (2 * occ v)) / L`. -/
private noncomputable def truncDropFrac (F : DMFormula m) (v : Fin m) (b : Bool) : ℝ :=
  ((min (F.leafSize - (F.restrictSimplify v b).leafSize) (2 * F.occ v) : ℕ) : ℝ) /
    (F.leafSize : ℝ)

private theorem shrinkPot_heavy_step_le {M K_live : ℕ}
    {ε₀ : ℝ} (hε₀0 : 0 ≤ ε₀) (hε₀1 : ε₀ ≤ 1)
    (hheavy_cond : (3 / 2 : ℝ) * (1 - ε₀) * (M : ℝ) ≤ (2 * K_live : ℕ))
    {F' : DMFormula m} {live : Finset (Fin m)} {v : Fin m}
    (hlt : 2 * K_live < live.card) (hL2 : 2 ≤ F'.leafSize) (hv : v ∈ live)
    (hh : F'.leafSize ≤ M * F'.occ v) (b : Bool) :
    shrinkPot (ε₀ * M) ((3 / 2) * (1 - ε₀) * (ε₀ * M)) (F'.restrictSimplify v b) (live.erase v) ≤
      shrinkPot (ε₀ * M) ((3 / 2) * (1 - ε₀) * (ε₀ * M)) F' live := by
  set lam : ℝ := ε₀ * M
  set γ : ℝ := (3 / 2) * (1 - ε₀) * lam
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (pos_of_heavy hL2 hh)
  have hlam : 0 ≤ lam := mul_nonneg hε₀0 hMpos.le
  have hγ : 0 ≤ γ := mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hε₀1)) hlam
  have hnot1 : ¬ F'.leafSize ≤ 1 := by omega
  simp only [shrinkPot, hnot1, ↓reduceIte, card_erase_add_one hv]
  split_ifs with hb
  · exact mul_nonneg (natCast_rpow_nonneg _ _) (natCast_rpow_nonneg _ _)
  · have hLrpow := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (leafSize_restrictSimplify_le_exp_of_heavy hL2 hh b) hlam
    rw [Real.mul_rpow (Real.exp_pos _).le (Nat.cast_nonneg _), ← Real.exp_mul,
      show -(1 / (M : ℝ)) * lam = -ε₀ by
        rw [neg_mul, one_div, mul_left_comm, inv_mul_cancel₀ hMpos.ne', mul_one]] at hLrpow
    have hγ_le : γ ≤ ε₀ * (live.card : ℝ) := by
      simpa only [γ, lam, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_left (hheavy_cond.trans (Nat.cast_le.mpr hlt.le)) hε₀0
    have hexp_le : Real.exp (-ε₀) ≤ Real.exp (-γ / (live.card : ℝ)) :=
      Real.exp_le_exp.mpr <| neg_div (live.card : ℝ) γ ▸
        neg_le_neg ((div_le_iff₀ (Nat.cast_pos.mpr (by omega))).mpr hγ_le)
    have hstep := mul_le_mul_of_nonneg_right hLrpow (natCast_rpow_nonneg live.card (-γ))
    rw [mul_assoc] at hstep
    exact hstep.trans (mul_exp_neg_div_rpow_le (by omega) hγ (natCast_rpow_nonneg _ _) hexp_le)

private theorem shrinkPot_nonHeavy_child_le {M : ℕ}
    {ε₀ : ℝ} (hε₀0 : 0 ≤ ε₀)
    {F' : DMFormula m} {live : Finset (Fin m)} {v : Fin m}
    (hL2 : 2 ≤ F'.leafSize) (hv : v ∈ live) (hno : M * F'.occ v < F'.leafSize) (b : Bool) :
    shrinkPot (ε₀ * (M : ℝ)) ((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ)))
        (F'.restrictSimplify v b) (live.erase v) ≤
      (1 - (1 - ε₀) * (ε₀ * (M : ℝ)) * truncDropFrac F' v b) *
        ((F'.leafSize : ℝ) ^ (ε₀ * (M : ℝ)) *
          (live.card : ℝ) ^ (-((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ))))) := by
  set lam : ℝ := ε₀ * M
  set Y : ℝ := truncDropFrac F' v b
  have hLpos : (0 : ℝ) < F'.leafSize := Nat.cast_pos.mpr (by omega)
  have hlam : 0 ≤ lam := mul_nonneg hε₀0 (Nat.cast_nonneg M)
  have hY1 : Y ≤ 1 :=
    (div_le_one hLpos).mpr (Nat.cast_le.mpr ((min_le_left _ _).trans (Nat.sub_le _ _)))
  have hMY : (M : ℝ) * Y ≤ 2 := by
    simp only [Y, truncDropFrac]
    rw [mul_div_assoc', div_le_iff₀ hLpos]
    exact_mod_cast (Nat.mul_le_mul_left M (min_le_right _ _)).trans
      (mul_left_comm M 2 _ ▸ Nat.mul_le_mul_left 2 hno.le)
  have hlin := rpow_one_sub_le_linear hε₀0 (div_nonneg (Nat.cast_nonneg _) hLpos.le) hY1 hMY
  simp only [shrinkPot, card_erase_add_one hv]
  split_ifs with hb
  · exact mul_nonneg ((Real.rpow_nonneg (sub_nonneg.mpr hY1) lam).trans hlin)
      (mul_nonneg (natCast_rpow_nonneg _ _) (natCast_rpow_nonneg _ _))
  · have hsub : ((F'.restrictSimplify v b).leafSize : ℝ) +
        ((min (F'.leafSize - (F'.restrictSimplify v b).leafSize) (2 * F'.occ v) : ℕ) : ℝ) ≤
        F'.leafSize := by
      exact_mod_cast (Nat.add_le_add_left (min_le_left _ _) _).trans_eq
        (Nat.add_sub_of_le (DMFormula.leafSize_restrictSimplify_le F' v b))
    have hLle : ((F'.restrictSimplify v b).leafSize : ℝ) ≤ (1 - Y) * (F'.leafSize : ℝ) := by
      rw [sub_mul, one_mul, show Y * (F'.leafSize : ℝ) = _ from div_mul_cancel₀ _ hLpos.ne']
      linarith
    rw [← mul_assoc (1 - (1 - ε₀) * lam * Y)]
    exact mul_le_mul_of_nonneg_right
      (((Real.rpow_le_rpow (Nat.cast_nonneg _) hLle hlam).trans_eq
        (Real.mul_rpow (sub_nonneg.mpr hY1) hLpos.le)).trans
        (mul_le_mul_of_nonneg_right hlin (natCast_rpow_nonneg _ _)))
      (natCast_rpow_nonneg _ _)

private theorem sum_truncated_drop_ge_three {F' : DMFormula m} {live : Finset (Fin m)}
    (hclean : F'.IsSiblingClean) (hocc : ∀ v, v ∉ live → F'.occ v = 0) (hL2 : 2 ≤ F'.leafSize) :
    (3 : ℝ) ≤ ∑ v ∈ live, (truncDropFrac F' v false + truncDropFrac F' v true) := by
  have hLpos : (0 : ℝ) < F'.leafSize := Nat.cast_pos.mpr (by omega)
  have hocc_sum : ∑ v ∈ live, F'.occ v = F'.leafSize :=
    (sum_subset (subset_univ live) fun v _ hv => hocc v hv).trans
      (DMFormula.sum_occ_eq_leafSize F')
  have hnum : (3 * (F'.leafSize : ℝ)) ≤ ∑ v ∈ live,
      (truncDropFrac F' v false + truncDropFrac F' v true) * (F'.leafSize : ℝ) := by
    conv_lhs => rw [← hocc_sum, Nat.cast_sum, mul_sum]
    refine sum_le_sum fun v _ => ?_
    simp only [truncDropFrac, ← add_div, div_mul_cancel₀ _ hLpos.ne']
    exact_mod_cast DMFormula.min_drop_false_add_true_ge hclean hL2 v
  exact le_of_mul_le_mul_right (hnum.trans_eq (sum_mul ..).symm) hLpos

private theorem shrinkPot_nonHeavy_avg_le {M K_live : ℕ}
    {ε₀ : ℝ} (hε₀0 : 0 ≤ ε₀) (hε₀1 : ε₀ ≤ 1)
    {F' : DMFormula m} {live : Finset (Fin m)}
    (hclean : F'.IsSiblingClean) (hocc : ∀ v, v ∉ live → F'.occ v = 0)
    (hlt : 2 * K_live < live.card)
    (hnoheavy : ¬ (2 ≤ F'.leafSize ∧ ∃ v ∈ live, F'.leafSize ≤ M * F'.occ v)) :
    (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
      (shrinkPot (ε₀ * (M : ℝ)) ((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ)))
          (F'.restrictSimplify v.val false) (live.erase v.val) +
        shrinkPot (ε₀ * (M : ℝ)) ((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ)))
          (F'.restrictSimplify v.val true) (live.erase v.val)) ≤
      shrinkPot (ε₀ * (M : ℝ)) ((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ))) F' live := by
  set lam : ℝ := ε₀ * M
  set γ : ℝ := (3 / 2) * (1 - ε₀) * lam
  by_cases hsmall : F'.leafSize ≤ 1
  · rw [Finset.sum_eq_zero fun v _ => by
        simp only [shrinkPot,
          (DMFormula.leafSize_restrictSimplify_le F' v.val false).trans hsmall,
          (DMFormula.leafSize_restrictSimplify_le F' v.val true).trans hsmall,
          ↓reduceIte, add_zero],
      mul_zero]
    exact shrinkPot_nonneg lam γ F' live
  have hL2 : 2 ≤ F'.leafSize := by omega
  have hcardR : (0 : ℝ) < live.card := Nat.cast_pos.mpr (by omega)
  have hlam : 0 ≤ lam := mul_nonneg hε₀0 (Nat.cast_nonneg M)
  have h1e : 0 ≤ 1 - ε₀ := sub_nonneg.mpr hε₀1
  have hγ : 0 ≤ γ := mul_nonneg (mul_nonneg (by norm_num) h1e) hlam
  set W : ℝ := (F'.leafSize : ℝ) ^ lam * (live.card : ℝ) ^ (-γ)
  have hW : 0 ≤ W := mul_nonneg (natCast_rpow_nonneg _ _) (natCast_rpow_nonneg _ _)
  rw [show shrinkPot lam γ F' live = (F'.leafSize : ℝ) ^ lam * ((live.card + 1 : ℕ) : ℝ) ^ (-γ) by
    simp only [shrinkPot, hsmall, ↓reduceIte]]
  refine (mul_le_mul_of_nonneg_left
    (c := (2 * (live.card : ℝ) - (1 - ε₀) * lam * 3) * W) ?_
    (one_div_nonneg.mpr (mul_nonneg zero_le_two hcardR.le))).trans ?_
  · refine (sum_le_sum fun v _ => show _ ≤
        (2 - (1 - ε₀) * lam * (truncDropFrac F' v.val false + truncDropFrac F' v.val true)) * W by
      have hc := shrinkPot_nonHeavy_child_le hε₀0 hL2 v.property
        (not_le.mp fun h => hnoheavy ⟨hL2, v.val, v.property, h⟩)
      linarith [hc false, hc true]).trans ?_
    rw [sum_attach live fun v =>
        (2 - (1 - ε₀) * lam * (truncDropFrac F' v false + truncDropFrac F' v true)) * W,
      ← sum_mul, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    have hdrop := mul_le_mul_of_nonneg_left
      (sum_truncated_drop_ge_three hclean hocc hL2) (mul_nonneg h1e hlam)
    exact mul_le_mul_of_nonneg_right (by linarith) hW
  · rw [← mul_assoc,
      show (1 / (2 * (live.card : ℝ))) * (2 * (live.card : ℝ) - (1 - ε₀) * lam * 3) =
        1 - γ / (live.card : ℝ) by
          rw [one_div, mul_sub, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hcardR.ne')]
          simp only [γ, mul_inv]
          ring]
    exact mul_exp_neg_div_rpow_le (by omega) hγ (natCast_rpow_nonneg _ _)
      ((neg_div (live.card : ℝ) γ).symm ▸
        (show 1 - γ / (live.card : ℝ) ≤ Real.exp (-(γ / (live.card : ℝ))) by
          linarith [Real.add_one_le_exp (-(γ / (live.card : ℝ)))]))

/-- **Shrinkage supermartingale**: under the adaptive heavy-variable restriction tree,
`shrinkPot (ε₀ * M) ((3 / 2) * (1 - ε₀) * (ε₀ * M))` is a supermartingale. -/
theorem adaptiveExpect_shrinkPot_le {M K_live : ℕ}
    {ε₀ : ℝ} (hε₀0 : 0 ≤ ε₀) (hε₀1 : ε₀ ≤ 1)
    (hheavy_cond : (3 / 2 : ℝ) * (1 - ε₀) * (M : ℝ) ≤ (2 * K_live : ℕ))
    {F : DMFormula m} {live : Finset (Fin m)} {y : BitString m} {H : ℕ}
    (hocc : ∀ v, v ∉ live → F.occ v = 0) :
    adaptiveExpect M K_live
        (fun F' l' _ _ => shrinkPot (ε₀ * (M : ℝ)) ((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ))) F' l')
        F live y H ≤
      shrinkPot (ε₀ * (M : ℝ)) ((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ))) F live :=
  adaptiveExpect_le_of_step
    (Inv := fun F' l' _ _ => ∀ v, v ∉ l' → F'.occ v = 0)
    (fun F' l' _ _ => shrinkPot (ε₀ * (M : ℝ)) ((3 / 2) * (1 - ε₀) * (ε₀ * (M : ℝ))) F' l')
    (fun F' _ _ _ h v hv =>
      Nat.eq_zero_of_le_zero ((DMFormula.occ_siblingClean_le F' v).trans_eq (h v hv)))
    (fun _ _ _ _ h _ _ v _ _ b => occ_restrictSimplify_eq_zero_of_not_mem_erase h v b)
    (fun _ _ _ _ h _ v _ b => occ_restrictSimplify_eq_zero_of_not_mem_erase h v b)
    (fun F' l' _ _ _ => shrinkPot_siblingClean_le (mul_nonneg hε₀0 (Nat.cast_nonneg M)) F' l')
    (fun _ _ _ _ _ _ hlt hL2 _ hv hh => by
      linarith [shrinkPot_heavy_step_le hε₀0 hε₀1 hheavy_cond hlt hL2 hv hh false,
        shrinkPot_heavy_step_le hε₀0 hε₀1 hheavy_cond hlt hL2 hv hh true])
    (fun _ _ _ _ hocc' hsc hlt hno => shrinkPot_nonHeavy_avg_le hε₀0 hε₀1 hsc hocc' hlt hno)
    hocc

/-! ### Block-survival convexity supermartingale -/

/-- Block-survival convexity supermartingale potential:
`2 ^ (H_max - H) * (1 - K_live / live.card) ^ (live ∩ B).card`. -/
@[expose] noncomputable def blockPot (H_max K_live : ℕ) (B : Finset (Fin m))
    (live : Finset (Fin m)) (H : ℕ) : ℝ :=
  (2 : ℝ) ^ (H_max - H) * (1 - (K_live : ℝ) / (live.card : ℝ)) ^ (live ∩ B).card

private theorem sum_pow_card_erase_inter (B live : Finset (Fin m)) (q : ℝ) :
    ∑ v ∈ live, q ^ ((live.erase v ∩ B).card) =
      ((live ∩ B).card : ℝ) * q ^ ((live ∩ B).card - 1) +
        ((live.card - (live ∩ B).card : ℕ) : ℝ) * q ^ (live ∩ B).card := by
  have hcard : (live.filter (· ∉ B)).card = live.card - (live ∩ B).card :=
    Nat.eq_sub_of_add_eq' <| filter_mem_eq_inter (s := live) (t := B) ▸
      card_filter_add_card_filter_not (s := live) (p := (· ∈ B))
  rw [← sum_filter_add_sum_filter_not live (· ∈ B), filter_mem_eq_inter,
    sum_congr rfl (g := fun _ => q ^ ((live ∩ B).card - 1)) fun v hv => by
      rw [erase_inter, card_erase_of_mem hv],
    sum_const,
    sum_congr rfl (g := fun _ => q ^ (live ∩ B).card) fun v hv => by
      rw [erase_inter, erase_eq_of_notMem fun h => (mem_filter.mp hv).2 (mem_inter.mp h).2],
    sum_const, hcard, nsmul_eq_mul, nsmul_eq_mul]

/-- One non-heavy step of `blockPot`. -/
private theorem blockPot_nonHeavy_avg_le {H_max K_live : ℕ} {B live : Finset (Fin m)} {H : ℕ}
    (hlt : 2 * K_live < live.card) :
    (1 / (2 * (live.card : ℝ))) * ∑ v ∈ live.attach,
      (blockPot H_max K_live B (live.erase v.val) H +
        blockPot H_max K_live B (live.erase v.val) H) ≤
      blockPot H_max K_live B live H := by
  have hcard_pos : (0 : ℝ) < live.card := Nat.cast_pos.mpr (by omega)
  let A := (live ∩ B).card
  let q : ℝ := 1 - (K_live : ℝ) / ((live.card - 1 : ℕ) : ℝ)
  rw [sum_congr rfl (g := fun v => 2 * (2 : ℝ) ^ (H_max - H) * q ^ ((live.erase v.val ∩ B).card))
      fun v _ => by
        simp only [blockPot, card_erase_of_mem v.property, q]
        ring,
    ← mul_sum, sum_attach live fun v => q ^ ((live.erase v ∩ B).card), sum_pow_card_erase_inter]
  simp only [blockPot]
  refine le_trans (le_of_eq ?_)
    (mul_le_mul_of_nonneg_left (block_convexity_step (K := K_live) hlt) (pow_nonneg zero_le_two _))
  rw [Nat.cast_sub (card_le_card inter_subset_left), show 1 - (A : ℝ) / (live.card : ℝ) =
    ((live.card : ℝ) - (A : ℝ)) / (live.card : ℝ) by rw [sub_div, div_self hcard_pos.ne']]
  ring

private theorem blockPot_heavy_step_le {H_max K_live : ℕ} {B live : Finset (Fin m)} {H : ℕ}
    {v : Fin m} (hlt : 2 * K_live < live.card) (hv : v ∈ live)
    (hH1 : H + 1 ≤ H_max) :
    blockPot H_max K_live B (live.erase v) (H + 1) ≤ blockPot H_max K_live B live H := by
  rcases Nat.eq_zero_or_pos K_live with rfl | hK
  · simp only [blockPot, Nat.cast_zero, zero_div, sub_zero, one_pow, mul_one]
    exact pow_le_pow_right₀ one_le_two (by omega)
  simp only [blockPot, card_erase_of_mem hv]
  rw [show (2 : ℝ) ^ (H_max - H) = (2 : ℝ) ^ (H_max - (H + 1)) * 2 by
      rw [← pow_succ, show H_max - (H + 1) + 1 = H_max - H by omega],
    mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg zero_le_two _)
  set q : ℝ := 1 - (K_live : ℝ) / ((live.card - 1 : ℕ) : ℝ)
  set r : ℝ := 1 - (K_live : ℝ) / (live.card : ℝ)
  have hn0 : (0 : ℝ) < live.card := Nat.cast_pos.mpr (by omega)
  have hnm1 : (0 : ℝ) < ((live.card - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hq_nn : 0 ≤ q :=
    sub_nonneg.mpr ((div_le_one hnm1).mpr (Nat.cast_le.mpr (by omega)))
  have hq_le : q ≤ r :=
    sub_le_sub_left
      (div_le_div_of_nonneg_left (Nat.cast_nonneg _) hnm1 (Nat.cast_le.mpr (Nat.sub_le _ _))) 1
  have h2r : 1 ≤ 2 * r := by
    have hK2 : (2 * (K_live : ℝ)) / (live.card : ℝ) ≤ 1 :=
      (div_le_one hn0).mpr (by exact_mod_cast hlt.le)
    have hmul : 2 * r = 2 - (2 * (K_live : ℝ)) / (live.card : ℝ) := by
      rw [mul_sub, mul_one, mul_div_assoc]
    linarith
  rw [erase_inter]
  refine (pow_le_pow_left₀ hq_nn hq_le _).trans ?_
  by_cases hvB : v ∈ live ∩ B
  · rw [← card_erase_add_one hvB, pow_succ, mul_comm (r ^ _), ← mul_assoc]
    exact le_mul_of_one_le_left (pow_nonneg (hq_nn.trans hq_le) _) h2r
  · rw [erase_eq_of_notMem hvB]
    exact le_mul_of_one_le_left (pow_nonneg (hq_nn.trans hq_le) _) one_le_two

/-- **Block-survival convexity supermartingale**: for every target block `B : Finset (Fin m)`,
`blockPot ⌈M * log L₀⌉₊ K_live B` is a supermartingale along the adaptive tree. -/
theorem adaptiveExpect_blockPot_le {L₀ M K_live : ℕ}
    (B : Finset (Fin m)) {F₀ F : DMFormula m} {live : Finset (Fin m)}
    {y : BitString m} {H : ℕ} (hinv : AdaptiveStateInv L₀ M K_live F₀ F live y H) :
    adaptiveExpect M K_live
        (fun _ l' _ H' => blockPot ⌈(M : ℝ) * Real.log L₀⌉₊ K_live B l' H') F live y H ≤
      blockPot ⌈(M : ℝ) * Real.log L₀⌉₊ K_live B live H :=
  adaptiveExpect_le_of_step
    (Inv := AdaptiveStateInv L₀ M K_live F₀)
    (fun _ l' _ H' => blockPot ⌈(M : ℝ) * Real.log L₀⌉₊ K_live B l' H')
    (fun _ _ _ _ h => h.siblingClean)
    (fun _ _ _ _ h hlt hF2 _ hv hh b => h.heavyStep hlt hF2 hv hh b)
    (fun _ _ _ _ h hlt _ hv b => h.nonHeavyStep hlt hv b)
    (fun _ _ _ _ _ => le_rfl)
    (fun _ _ _ _ h _ hlt hF2 _ hv hh => by
      have hH := (h.heavyStep hlt hF2 hv hh false).heavySteps_le
      linarith [blockPot_heavy_step_le (B := B) hlt hv hH])
    (fun _ _ _ _ _ _ hlt _ => blockPot_nonHeavy_avg_le hlt)
    hinv

end Cslib.Circuits.Boolean.AdaptiveShrinkage
