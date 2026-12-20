/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Transform
public import CslibFrontier.MachineLearning.OnlineLearning.MistakeBound.Winnow
public import Mathlib.Logic.Equiv.Bool
import CslibFrontier.Tactic.LinarithCast

/-!
# WINNOW2 and attribute-transformation applications

WINNOW2 [Littlestone1988, §5, Algorithm 4] extends WINNOW1 from monotone disjunctions to
nonnegative linear-threshold separation with margin `δ ≤ 1`: on a labelled sequence `S`, every
positive example satisfies `winnowScore μ x ≥ 1` and every negative example satisfies
`winnowScore μ x ≤ 1 - δ`. Starting from all-one weights, WINNOW2 predicts with
`winnowPredict θ tie`, multiplies active weights by `α > 1` on false negatives (`winnowPromote`),
and divides active weights by `α` on false positives (`winnowDemote`).

**Littlestone's Theorem 9** [Littlestone1988, §5] bounds WINNOW2's mistakes parametrically
(`mistakes_winnow2_le`) for `α > 1`, `1 ≤ α * θ`, `α * (1 - δ) < 1`, and `δ ≤ 1`, and specializes
at `α = 1 + δ / 2`, `θ = n` to `8 / δ ^ 2 + (4 / δ + 8 / δ ^ 2 * log n) * ∑ i, μ i`
(`mistakes_winnow2_optimal_le`). Because both theorems are stated per sequence (matching
`Perceptron`), they apply to Littlestone's `ℱ(X, δ)` over every subset `X ⊆ {0, 1}^n` (`0 < δ ≤ 1`)
and compose directly with `transformLearner` (`Transform`) even when the image of an attribute
transformation is a proper subset of `{0, 1}^N`. Directly specializing WINNOW2 to `r`-of-`k`
thresholds `rOfKThreshold R r` yields `8 r ^ 2 + 4 |R| + 8 r |R| log n` mistakes
(`mistakes_winnow2_rOfK_le`) [Littlestone1988, §5].

Combining WINNOW1 and WINNOW2 with `transformLearner` (`Transform`, **Littlestone's Theorem 10**
[Littlestone1988, §6]) yields mistake bounds for monotone `k`-conjunctions via `Equiv.boolNot` and
bitwise negation (`mistakeBound_monotoneConjunctions_le`), non-monotone `k`-literal disjunctions
via the `2 * n`-literal expansion `literalExpand` (`mistakeBound_disjunctions_le`), and per-sequence
signed-weight linear thresholds (`mistakes_winnow2_signed_le`).

As in `Winnow`, weights are real numbers; no bit-cost or running-time bounds are claimed.

## Main definitions

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.winnowDemote`: WINNOW2's demotion step.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.winnow2Weight`: WINNOW2's weights.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.winnow2`: WINNOW2 as an online learner.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.literalExpand`: `2 * n`-literal expansion.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.literalDisjunctions`: `k`-literal disjunctions.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.rOfKThreshold`: `r`-of-`k` thresholds.

## Main results

* `Cslib.MachineLearning.OnlineLearning.MistakeBound.mistakes_winnow2_le`: Theorem 9 (parametric).
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.mistakes_winnow2_optimal_le`: Theorem 9
  specialized at `α = 1 + δ / 2`, `θ = n`.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.mistakeBound_disjunctions_le`: non-monotone
  `k`-literal disjunction bound.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.mistakeBound_monotoneConjunctions_le`:
  monotone `k`-conjunction bound via `Equiv.boolNot`.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.mistakes_winnow2_signed_le`: signed-weight
  linear-threshold bound.
* `Cslib.MachineLearning.OnlineLearning.MistakeBound.mistakes_winnow2_rOfK_le`: `r`-of-`k` bound.

## References

* [N. Littlestone, *Learning quickly when irrelevant attributes abound: a new linear-threshold
  algorithm*][Littlestone1988]
-/

public section

namespace Cslib.MachineLearning.OnlineLearning.MistakeBound

open PACLearning (ConceptClass)

variable {n : ℕ}

/-! ### WINNOW2 definitions -/

/-- A demotion step: divide the weights of the active variables by `α`
[Littlestone1988, §5, Algorithm 4]. -/
noncomputable def winnowDemote (α : ℝ) (w : Fin n → ℝ) (x : Fin n → Bool) : Fin n → ℝ :=
  fun i => if x i then w i / α else w i

/-- One round of WINNOW2 on `(x, y)`: keep weights on a correct prediction, promote on a false
negative, and demote on a false positive [Littlestone1988, §5, Algorithm 4]. -/
noncomputable def winnow2Step (α θ : ℝ) (tie : Bool) (w : Fin n → ℝ)
    (p : (Fin n → Bool) × Bool) : Fin n → ℝ :=
  if winnowPredict θ tie w p.1 = p.2 then w
  else if p.2 then winnowPromote α w p.1 else winnowDemote α w p.1

/-- WINNOW2's weights after the history `h`, starting from all ones. -/
noncomputable def winnow2Weight (α θ : ℝ) (tie : Bool)
    (h : List ((Fin n → Bool) × Bool)) : Fin n → ℝ :=
  h.foldl (winnow2Step α θ tie) fun _ => 1

/-- WINNOW2 [Littlestone1988, §5, Algorithm 4] with update factor `α`, threshold `θ`, and
prediction `tie` at the threshold. -/
noncomputable def winnow2 (α θ : ℝ) (tie : Bool) : OnlineLearner (Fin n → Bool) Bool :=
  fun h x => winnowPredict θ tie (winnow2Weight α θ tie h) x

/-! ### Basic facts -/

theorem winnowDemote_apply (α : ℝ) (w : Fin n → ℝ) (x : Fin n → Bool) (i : Fin n) :
    winnowDemote α w x i = if x i then w i / α else w i := by rfl

theorem winnow2Step_of_eq {α θ : ℝ} {tie : Bool} {w : Fin n → ℝ}
    {p : (Fin n → Bool) × Bool} (h : winnowPredict θ tie w p.1 = p.2) :
    winnow2Step α θ tie w p = w := ite_eq_left h

theorem winnow2Step_promote {α θ : ℝ} {tie : Bool} {w : Fin n → ℝ} {x : Fin n → Bool}
    (h : winnowPredict θ tie w x = false) :
    winnow2Step α θ tie w (x, true) = winnowPromote α w x := by
  simp [winnow2Step, h]

theorem winnow2Step_demote {α θ : ℝ} {tie : Bool} {w : Fin n → ℝ} {x : Fin n → Bool}
    (h : winnowPredict θ tie w x = true) :
    winnow2Step α θ tie w (x, false) = winnowDemote α w x := by
  simp [winnow2Step, h]

@[simp] theorem winnow2Weight_nil (α θ : ℝ) (tie : Bool) :
    winnow2Weight α θ tie ([] : List ((Fin n → Bool) × Bool)) = fun _ => 1 := by rfl

theorem winnow2Weight_append_singleton (α θ : ℝ) (tie : Bool)
    (h : List ((Fin n → Bool) × Bool)) (p : (Fin n → Bool) × Bool) :
    winnow2Weight α θ tie (h ++ [p]) = winnow2Step α θ tie (winnow2Weight α θ tie h) p := by
  unfold winnow2Weight
  simp [List.foldl_append]

theorem winnow2_apply (α θ : ℝ) (tie : Bool) (h : List ((Fin n → Bool) × Bool))
    (x : Fin n → Bool) :
    winnow2 α θ tie h x = winnowPredict θ tie (winnow2Weight α θ tie h) x := by rfl

/-! ### Invariants of WINNOW2 -/

private theorem winnow2Step_cases (α θ : ℝ) (tie : Bool) (w : Fin n → ℝ) (x : Fin n → Bool)
    (y : Bool) :
    winnowPredict θ tie w x = y ∧ winnow2Step α θ tie w (x, y) = w ∨
      y = true ∧ winnowPredict θ tie w x = false ∧
        winnow2Step α θ tie w (x, y) = winnowPromote α w x ∨
      y = false ∧ winnowPredict θ tie w x = true ∧
        winnow2Step α θ tie w (x, y) = winnowDemote α w x := by
  by_cases hc : winnowPredict θ tie w x = y
  · exact .inl ⟨hc, winnow2Step_of_eq hc⟩
  · cases y <;> simp only [Bool.not_eq_false, Bool.not_eq_true] at hc
    exacts [.inr (.inr ⟨rfl, hc, winnow2Step_demote hc⟩),
      .inr (.inl ⟨rfl, hc, winnow2Step_promote hc⟩)]

private theorem winnow2Weight_pos {α θ : ℝ} (hα : 0 < α) (tie : Bool)
    (h : List ((Fin n → Bool) × Bool)) (i : Fin n) : 0 < winnow2Weight α θ tie h i := by
  induction h using List.reverseRecOn generalizing i with
  | nil => simp
  | append_singleton h p ih =>
    rw [winnow2Weight_append_singleton]
    rcases winnow2Step_cases α θ tie (winnow2Weight α θ tie h) p.1 p.2 with
      ⟨-, hs⟩ | ⟨-, -, hs⟩ | ⟨-, -, hs⟩ <;> rw [hs]
    · exact ih i
    · rw [winnowPromote_apply]
      split_ifs <;> first | exact mul_pos hα (ih i) | exact ih i
    · rw [winnowDemote_apply]
      split_ifs <;> first | exact div_pos (ih i) hα | exact ih i

private theorem winnow2Weight_le {α θ : ℝ} (hα : 1 ≤ α) (hθ : 1 ≤ α * θ) (tie : Bool)
    (h : List ((Fin n → Bool) × Bool)) (i : Fin n) : winnow2Weight α θ tie h i ≤ α * θ := by
  induction h using List.reverseRecOn with
  | nil => simpa using hθ
  | append_singleton h p ih =>
    rw [winnow2Weight_append_singleton]
    have hw := winnow2Weight_pos (θ := θ) (zero_lt_one.trans_le hα) tie h
    rcases winnow2Step_cases α θ tie (winnow2Weight α θ tie h) p.1 p.2 with
      ⟨-, hs⟩ | ⟨-, hpred, hs⟩ | ⟨-, -, hs⟩ <;> rw [hs]
    · exact ih
    · rw [winnowPromote_apply]
      split_ifs with hx
      · exact mul_le_mul_of_nonneg_left ((le_winnowScore (fun j => (hw j).le) hx).trans
          (winnowScore_le_of_winnowPredict_eq_false hpred)) (zero_le_one.trans hα)
      · exact ih
    · rw [winnowDemote_apply]
      split_ifs
      · exact (div_le_self (hw i).le hα).trans ih
      · exact ih

private noncomputable def logPotential (α : ℝ) (μ w : Fin n → ℝ) : ℝ :=
  ∑ i, μ i * Real.logb α (w i)

private theorem logPotential_scale_active {α c : ℝ} (hc : 0 < c) {μ w : Fin n → ℝ}
    (hw : ∀ i, 0 < w i) (x : Fin n → Bool) :
    logPotential α μ (fun i => if x i then c * w i else w i) =
      logPotential α μ w + Real.logb α c * winnowScore μ x := by
  rw [logPotential, logPotential, winnowScore_def, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs
  · rw [Real.logb_mul hc.ne' (hw i).ne']
    ring
  · ring

private theorem winnow2_invariant {α θ δ : ℝ} {μ : Fin n → ℝ}
    (hα : 1 < α) (tie : Bool) (h S : List ((Fin n → Bool) × Bool))
    (hpos : ∀ p ∈ S, p.2 = true → 1 ≤ winnowScore μ p.1)
    (hneg : ∀ p ∈ S, p.2 = false → winnowScore μ p.1 ≤ 1 - δ) :
    ∃ u v : ℕ, mistakesFrom (winnow2 α θ tie) h S = u + v ∧
      ∑ i, winnow2Weight α θ tie (h ++ S) i ≤
        ∑ i, winnow2Weight α θ tie h i + (α - 1) * θ * u - (1 - 1 / α) * θ * v ∧
      logPotential α μ (winnow2Weight α θ tie h) + u - (1 - δ) * v ≤
        logPotential α μ (winnow2Weight α θ tie (h ++ S)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : 0 < 1 - 1 / α := sub_pos.mpr ((div_lt_one hα0).mpr hα)
  induction S generalizing h with
  | nil => exact ⟨0, 0, by simp⟩
  | cons p S ih =>
    obtain ⟨x, y⟩ := p
    obtain ⟨u, v, hm, hsum, hpot⟩ :=
      ih (h ++ [(x, y)]) (fun q hq => hpos q (List.mem_cons_of_mem _ hq))
        (fun q hq => hneg q (List.mem_cons_of_mem _ hq))
    rw [mistakesFrom_cons, winnow2_apply]
    rw [winnow2Weight_append_singleton, List.append_assoc, List.singleton_append] at hsum hpot
    set w := winnow2Weight α θ tie h
    have hw : ∀ i, 0 < w i := winnow2Weight_pos hα0 tie h
    rcases winnow2Step_cases α θ tie w x y with
      ⟨hc, hstep⟩ | ⟨rfl, hpred, hstep⟩ | ⟨rfl, hpred, hstep⟩ <;> rw [hstep] at hsum hpot
    · exact ⟨u, v, by simp [hc, hm], hsum, hpot⟩
    · have hp : winnowPromote α w x = fun i => if x i then α * w i else w i :=
        funext (winnowPromote_apply α w x)
      rw [hp, sum_winnowScale] at hsum
      rw [hp, logPotential_scale_active hα0 hw, Real.logb_self_eq_one hα, one_mul] at hpot
      have hsc := mul_le_mul_of_nonneg_left
        (winnowScore_le_of_winnowPredict_eq_false hpred) (sub_nonneg.mpr hα.le)
      exact ⟨u + 1, v, by grind, by cast_linarith,
        by cast_linarith [hpos (x, true) List.mem_cons_self rfl]⟩
    · have hd : winnowDemote α w x = fun i => if x i then α⁻¹ * w i else w i :=
        funext fun i => by rw [winnowDemote_apply, inv_mul_eq_div]
      rw [hd, sum_winnowScale, ← one_div] at hsum
      rw [hd, logPotential_scale_active (inv_pos.mpr hα0) hw, Real.logb_inv,
        Real.logb_self_eq_one hα] at hpot
      have hsc := mul_le_mul_of_nonneg_left
        (le_winnowScore_of_winnowPredict_eq_true hpred) hα1.le
      exact ⟨u, v + 1, by grind, by cast_linarith,
        by cast_linarith [hneg (x, false) List.mem_cons_self rfl]⟩

/-! ### Theorem 9: WINNOW2 mistake bounds -/

/-- **Littlestone's Theorem 9** [Littlestone1988, §5] (parametric form, per sequence): if the
nonnegative weights `μ` separate every example of `S` with normalized threshold `1` and margin
`δ ≤ 1` (covering every target in `ℱ(X, δ)` over any subset `X ⊆ {0, 1}^n`), and `α > 1`,
`1 ≤ α * θ`, `α * (1 - δ) < 1`, then WINNOW2 makes at most
`((α + 1) * (∑ i, μ i) * (log_α θ + 1) + (2 - δ) * (α / (α - 1)) * (n / θ)) / (1 - α * (1 - δ))`
mistakes on `S`. -/
theorem mistakes_winnow2_le {α θ δ : ℝ} {μ : Fin n → ℝ}
    (hα : 1 < α) (hθ : 1 ≤ α * θ) (hδ : α * (1 - δ) < 1) (hδ1 : δ ≤ 1)
    (hμ : ∀ i, 0 ≤ μ i) (tie : Bool) (S : List ((Fin n → Bool) × Bool))
    (hpos : ∀ p ∈ S, p.2 = true → 1 ≤ winnowScore μ p.1)
    (hneg : ∀ p ∈ S, p.2 = false → winnowScore μ p.1 ≤ 1 - δ) :
    (mistakes (winnow2 α θ tie) S : ℝ) ≤
      ((α + 1) * (∑ i, μ i) * (Real.logb α θ + 1) +
        (2 - δ) * (α / (α - 1)) * (n / θ)) / (1 - α * (1 - δ)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hθ0 : 0 < θ := pos_of_mul_pos_right (zero_lt_one.trans_le hθ) hα0.le
  obtain ⟨u, v, hm, hsum, hpot⟩ := winnow2_invariant (θ := θ) hα tie [] S hpos hneg
  simp only [List.nil_append, winnow2Weight_nil, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, logPotential, Real.logb_one, mul_zero,
    zero_add] at hsum hpot
  have hu : (u : ℝ) - (1 - δ) * v ≤ (∑ i, μ i) * (Real.logb α θ + 1) :=
    hpot.trans <| (Finset.sum_mul Finset.univ μ (Real.logb α θ + 1)).symm ▸
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (by
        linarith [Real.logb_le_logb_of_le hα (winnow2Weight_pos hα0 tie S i)
            (winnow2Weight_le hα.le hθ tie S i),
          Real.logb_mul (b := α) hα0.ne' hθ0.ne', Real.logb_self_eq_one hα]) (hμ i)
  have hv : (v : ℝ) - α * u ≤ α / (α - 1) * (n / θ) := by
    refine le_of_mul_le_mul_right ?_ (mul_pos (sub_pos.mpr ((div_lt_one hα0).mpr hα)) hθ0)
    linarith [Finset.sum_nonneg (s := Finset.univ)
        fun i _ => (winnow2Weight_pos (θ := θ) hα0 tie S i).le,
      show α / (α - 1) * (n / θ) * ((1 - 1 / α) * θ) = n by
        field_simp [hα0.ne', (sub_pos.mpr hα).ne', hθ0.ne'],
      show ((v : ℝ) - α * u) * ((1 - 1 / α) * θ) = (1 - 1 / α) * θ * v - (α - 1) * θ * u by
        field_simp [hα0.ne']]
  rw [mistakes, hm, Nat.cast_add, le_div_iff₀ (by linarith)]
  nlinarith

private theorem winnow2_optimal_const_bound {δ : ℝ} (hδ : 0 < δ) :
    (2 - δ) * ((1 + δ / 2) / (1 + δ / 2 - 1)) / (1 - (1 + δ / 2) * (1 - δ)) ≤ 8 / δ ^ 2 := by
  rw [div_le_div_iff₀ (by nlinarith) (sq_pos_of_pos hδ), mul_div_assoc', div_mul_eq_mul_div,
    div_le_iff₀ (show (0 : ℝ) < 1 + δ / 2 - 1 by linarith)]
  nlinarith

private theorem winnow2_optimal_log_bound {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) {n : ℕ}
    (hn : 1 ≤ n) :
    (1 + δ / 2 + 1) * (Real.logb (1 + δ / 2) n + 1) / (1 - (1 + δ / 2) * (1 - δ)) ≤
      4 / δ + 8 / δ ^ 2 * Real.log n := by
  have hlogb : Real.logb (1 + δ / 2) n ≤ (2 + δ) / δ * Real.log n :=
    (div_le_iff₀ (Real.log_pos (by linarith))).mpr <|
      (show Real.log n = (2 + δ) / δ * Real.log n * (1 - (1 + δ / 2)⁻¹) by
        field_simp [hδ.ne', show (2 : ℝ) + δ ≠ 0 by linarith]
        ring).trans_le
        (mul_le_mul_of_nonneg_left (Real.one_sub_inv_le_log_of_pos (by linarith)) (by positivity))
  have hpoly1 : 1 + δ / 2 + 1 ≤ 4 / δ * (1 - (1 + δ / 2) * (1 - δ)) :=
    (div_mul_eq_mul_div (4 : ℝ) δ _).symm ▸ (le_div_iff₀ hδ).mpr (by nlinarith)
  have hpoly2 : (1 + δ / 2 + 1) * ((2 + δ) / δ) ≤
      8 / δ ^ 2 * (1 - (1 + δ / 2) * (1 - δ)) := by
    rw [mul_div_assoc', div_mul_eq_mul_div, div_le_div_iff₀ hδ (sq_pos_of_pos hδ)]
    nlinarith [mul_nonneg (pow_nonneg hδ.le 3) (show (0 : ℝ) ≤ 1 - δ / 2 by linarith)]
  rw [div_le_iff₀ (by nlinarith)]
  nlinarith [mul_le_mul_of_nonneg_right hpoly2 (Real.log_nonneg (Nat.one_le_cast.mpr hn))]

/-- **Littlestone's Theorem 9** [Littlestone1988, §5] specialized to `α = 1 + δ / 2` and `θ = n`:
if the nonnegative weights `μ` separate every example of `S` with margin `0 < δ ≤ 1`, then
WINNOW2 makes at most `8 / δ ^ 2 + (4 / δ + 8 / δ ^ 2 * log n) * ∑ i, μ i` mistakes on `S`. -/
theorem mistakes_winnow2_optimal_le {δ : ℝ} {μ : Fin n → ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hn : 1 ≤ n)
    (hμ : ∀ i, 0 ≤ μ i) (tie : Bool) (S : List ((Fin n → Bool) × Bool))
    (hpos : ∀ p ∈ S, p.2 = true → 1 ≤ winnowScore μ p.1)
    (hneg : ∀ p ∈ S, p.2 = false → winnowScore μ p.1 ≤ 1 - δ) :
    (mistakes (winnow2 (1 + δ / 2) n tie) S : ℝ) ≤
      8 / δ ^ 2 + (4 / δ + 8 / δ ^ 2 * Real.log n) * ∑ i, μ i := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hmain := mistakes_winnow2_le (α := 1 + δ / 2) (θ := n) (by linarith) (by nlinarith)
    (by nlinarith) hδ1 hμ tie S hpos hneg
  rw [div_self (zero_lt_one.trans_le hn1).ne', mul_one, add_div, mul_right_comm, mul_div_right_comm]
    at hmain
  have hW : 0 ≤ ∑ i, μ i := Finset.sum_nonneg fun i _ => hμ i
  linarith [mul_le_mul_of_nonneg_right (winnow2_optimal_log_bound hδ hδ1 hn) hW,
    winnow2_optimal_const_bound hδ]

/-! ### Applications: literal expansion, disjunctions, conjunctions, signed weights, `r`-of-`k` -/

/-- Expand an `n`-bit instance `x` into the `2 * n` literals `(x₁, …, xₙ, ¬x₁, …, ¬xₙ)`
[Littlestone1988, §6]. -/
@[expose] def literalExpand (x : Fin n → Bool) : Fin (2 * n) → Bool :=
  fun i => if h : i.val < n then x ⟨i.val, h⟩ else !x ⟨i.val - n, by omega⟩

theorem literalExpand_lt (x : Fin n → Bool) (i : Fin (2 * n)) (h : i.val < n) :
    literalExpand x i = x ⟨i.val, h⟩ := dite_eq_left h

theorem literalExpand_ge (x : Fin n → Bool) (i : Fin (2 * n)) (h : ¬ i.val < n) :
    literalExpand x i = !x ⟨i.val - n, by omega⟩ := dite_eq_right h

/-- Non-monotone `k`-literal disjunctions over `n` Boolean variables, expressed via `literalExpand`
[Littlestone1988, §6]. -/
@[expose] def literalDisjunctions (n k : ℕ) : ConceptClass (Fin n → Bool) Bool :=
  {f | ∃ g ∈ monotoneDisjunctions (2 * n) k, f = g ∘ literalExpand}

theorem mem_literalDisjunctions {k : ℕ} {f : (Fin n → Bool) → Bool} :
    f ∈ literalDisjunctions n k ↔
      ∃ R : Finset (Fin (2 * n)), R.card = k ∧ monotoneDisjunction R ∘ literalExpand = f := by
  unfold literalDisjunctions
  simp only [Set.mem_ofPred_eq, mem_monotoneDisjunctions]
  exact ⟨fun ⟨_, ⟨R, hR, hRg⟩, hfg⟩ => ⟨R, hR, hRg.symm ▸ hfg.symm⟩,
    fun ⟨R, hR, hRf⟩ => ⟨monotoneDisjunction R, ⟨R, hR, rfl⟩, hRf.symm⟩⟩

/-- Mistake bound for general (non-monotone) `k`-literal disjunctions via `literalExpand` and
WINNOW1 [Littlestone1988, §6, Theorem 10]. -/
theorem mistakeBound_disjunctions_le {α θ : ℝ} (hα : 1 < α) (hθ : 1 ≤ α * θ) (tie : Bool)
    (k : ℕ) :
    mistakeBound (transformLearner literalExpand (Equiv.refl Bool) (winnow α θ tie))
      (literalDisjunctions n k) ≤ (⌊α * k * (Real.logb α θ + 1) + 2 * n / θ⌋₊ : ℕ) := by
  unfold literalDisjunctions
  simpa [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc] using
    (mistakeBound_transformLearner_le literalExpand (Equiv.refl Bool) (winnow α θ tie)
      (monotoneDisjunctions (2 * n) k)).trans (mistakeBound_winnow_le hα hθ tie k)

/-- Mistake bound for monotone `k`-conjunctions via De Morgan negation (`T x i = !x i`,
`e = Equiv.boolNot`) and WINNOW1 [Littlestone1988, §6, Theorem 10]. -/
theorem mistakeBound_monotoneConjunctions_le {α θ : ℝ} (hα : 1 < α) (hθ : 1 ≤ α * θ) (tie : Bool)
    (k : ℕ) :
    mistakeBound (transformLearner (fun (x : Fin n → Bool) i => !x i) Equiv.boolNot
      (winnow α θ tie))
      {f | ∃ R : Finset (Fin n), R.card = k ∧ f = fun x => decide (∀ i ∈ R, x i = true)} ≤
      (⌊α * k * (Real.logb α θ + 1) + n / θ⌋₊ : ℕ) := by
  have hsub :
      {f | ∃ R : Finset (Fin n), R.card = k ∧ f = fun x => decide (∀ i ∈ R, x i = true)} ⊆
        {f | ∃ g ∈ monotoneDisjunctions n k,
          f = Equiv.boolNot.symm ∘ g ∘ (fun (x : Fin n → Bool) i => !x i)} := by
    rintro f ⟨R, hR, rfl⟩
    refine ⟨monotoneDisjunction R, mem_monotoneDisjunctions.mpr ⟨R, hR, rfl⟩, funext fun x =>
      Bool.eq_iff_iff.mpr (by simp [monotoneDisjunction_eq_false])⟩
  exact (mistakeBound_mono _ hsub).trans <|
    (mistakeBound_transformLearner_le _ Equiv.boolNot (winnow α θ tie)
      (monotoneDisjunctions n k)).trans (mistakeBound_winnow_le hα hθ tie k)

private theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] (g : Fin (2 * n) → M) :
    ∑ i : Fin (2 * n), g i =
      ∑ j : Fin n, g ⟨j.val, by omega⟩ + ∑ j : Fin n, g ⟨n + j.val, by omega⟩ := by
  rw [← (finCongr (by omega : n + n = 2 * n)).sum_comp, Fin.sum_univ_add]
  rfl

private def signedExpandWeights (w : Fin n → ℝ) : Fin (2 * n) → ℝ :=
  fun i => if h : i.val < n then max (w ⟨i.val, h⟩) 0 else max (-w ⟨i.val - n, by omega⟩) 0

private theorem winnowScore_signedExpandWeights (w : Fin n → ℝ) (x : Fin n → Bool) :
    winnowScore (signedExpandWeights w) (literalExpand x) =
      winnowScore w x + ∑ j : Fin n, max (-w j) 0 := by
  rw [winnowScore_def, sum_fin_two_mul, winnowScore_def, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [signedExpandWeights, literalExpand, j.isLt,
    Nat.not_lt.mpr (Nat.le_add_right n j.val), ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  cases x j <;> grind

private theorem sum_signedExpandWeights (w : Fin n → ℝ) :
    ∑ i : Fin (2 * n), signedExpandWeights w i = ∑ j : Fin n, |w j| := by
  rw [sum_fin_two_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [signedExpandWeights, j.isLt, Nat.not_lt.mpr (Nat.le_add_right n j.val),
    ↓reduceDIte, Nat.add_sub_cancel_left, Fin.eta]
  grind

/-- Signed-weight linear-threshold mistake bound via `literalExpand` and WINNOW2
[Littlestone1988, §6, Theorem 10] (per sequence): shifting negative weights onto negated literals
converts any signed threshold `(w, t)` separating `S` with margin `0 < γ ≤ T` (where
`T = t + ∑ max (-wᵢ) 0` is the shifted threshold, automatic whenever `S` has a negative example)
into a nonnegative threshold on `2 * n` literals with margin `γ / T`. -/
theorem mistakes_winnow2_signed_le {w : Fin n → ℝ} {t γ : ℝ}
    (hn : 1 ≤ n) (hγ : 0 < γ) (hγT : γ ≤ t + ∑ i, max (-w i) 0)
    (tie : Bool) (S : List ((Fin n → Bool) × Bool))
    (hpos : ∀ p ∈ S, p.2 = true → t ≤ winnowScore w p.1)
    (hneg : ∀ p ∈ S, p.2 = false → winnowScore w p.1 ≤ t - γ) :
    (mistakes (transformLearner literalExpand (Equiv.refl Bool)
      (winnow2 (1 + γ / (2 * (t + ∑ i, max (-w i) 0))) (2 * n) tie)) S : ℝ) ≤
      8 * (t + ∑ i, max (-w i) 0) ^ 2 / γ ^ 2 +
        (4 / γ + 8 * (t + ∑ i, max (-w i) 0) / γ ^ 2 * Real.log (2 * n)) * ∑ i, |w i| := by
  set T := t + ∑ i, max (-w i) 0
  have hT : 0 < T := hγ.trans_le hγT
  let μ : Fin (2 * n) → ℝ := fun i => signedExpandWeights w i / T
  have hμ_score (z : Fin (2 * n) → Bool) :
      winnowScore μ z = winnowScore (signedExpandWeights w) z / T := by
    rw [winnowScore_def, winnowScore_def, div_eq_mul_inv, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by split <;> simp [μ, div_eq_mul_inv]
  have hneq : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by norm_cast
  rw [mistakes_transformLearner,
    show 1 + γ / (2 * T) = 1 + (γ / T) / 2 by rw [div_div, mul_comm T 2], ← hneq]
  refine (mistakes_winnow2_optimal_le (μ := μ) (div_pos hγ hT) ((div_le_one hT).mpr hγT)
    (by omega : 1 ≤ 2 * n)
    (fun i => div_nonneg (by
      unfold signedExpandWeights
      split_ifs <;> exact le_max_right _ _) hT.le)
    tie (S.map (Prod.map literalExpand (Equiv.refl Bool)))
    (fun p hp hy => by
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hp
      rw [Prod.map_apply, hμ_score, winnowScore_signedExpandWeights, one_le_div hT]
      linarith [hpos (x, y) hxy hy])
    (fun p hp hy => by
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hp
      rw [Prod.map_apply, hμ_score, winnowScore_signedExpandWeights, div_le_iff₀ hT]
      linarith [hneg (x, y) hxy hy,
        show (1 - γ / T) * T = T - γ by field_simp [hT.ne']])).trans_eq ?_
  rw [show ∑ i, μ i = (∑ j, |w j|) / T by
    simp only [μ, div_eq_mul_inv, ← Finset.sum_mul, sum_signedExpandWeights], hneq]
  field_simp [hγ.ne', hT.ne']

/-- The `r`-of-`k` threshold function over the variable set `R`: returns `true` iff at least `r`
variables in `R` are active [Littlestone1988, §5]. -/
@[expose] def rOfKThreshold (R : Finset (Fin n)) (r : ℕ) : (Fin n → Bool) → Bool :=
  fun x => decide (r ≤ (R.filter fun i => x i = true).card)

theorem rOfKThreshold_eq_true {R : Finset (Fin n)} {r : ℕ} {x : Fin n → Bool} :
    rOfKThreshold R r x = true ↔ r ≤ (R.filter fun i => x i = true).card := decide_eq_true_iff

theorem rOfKThreshold_eq_false {R : Finset (Fin n)} {r : ℕ} {x : Fin n → Bool} :
    rOfKThreshold R r x = false ↔ (R.filter fun i => x i = true).card < r :=
  decide_eq_false_iff_not.trans not_le

/-- WINNOW2 mistake bound for `r`-of-`k` threshold functions (`1 ≤ r`, `1 ≤ n`): at most
`8 r ^ 2 + 4 |R| + 8 r |R| log n` mistakes (hence `O(r |R| (1 + log n))` for `1 ≤ r ≤ |R|`)
[Littlestone1988, §5]. -/
theorem mistakes_winnow2_rOfK_le (hn : 1 ≤ n) (R : Finset (Fin n)) {r : ℕ} (hr : 1 ≤ r)
    (tie : Bool) (S : List ((Fin n → Bool) × Bool))
    (hS : ∀ p ∈ S, rOfKThreshold R r p.1 = p.2) :
    (mistakes (winnow2 (1 + 1 / (2 * (r : ℝ))) n tie) S : ℝ) ≤
      8 * (r : ℝ) ^ 2 + 4 * R.card + 8 * r * R.card * Real.log n := by
  have hr0 : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  let μ : Fin n → ℝ := fun i => if i ∈ R then (1 : ℝ) / r else 0
  have hscore (x : Fin n → Bool) :
      winnowScore μ x = ((R.filter fun i => x i = true).card : ℝ) / r := by
    simp only [μ, winnowScore_def, Finset.card_filter, Nat.cast_sum, div_eq_mul_inv]
    rw [Finset.sum_mul, ← Finset.sum_subset (Finset.subset_univ R) fun i _ hi => by
      by_cases hx : x i <;> simp [hi, hx]]
    exact Finset.sum_congr rfl fun i hi => by by_cases hx : x i <;> simp [hi, hx]
  rw [show 1 + 1 / (2 * (r : ℝ)) = 1 + (1 / (r : ℝ)) / 2 by ring]
  refine (mistakes_winnow2_optimal_le (μ := μ) (one_div_pos.mpr hr0)
    ((div_le_one hr0).mpr (Nat.one_le_cast.mpr hr)) hn
    (fun i => by
      dsimp only [μ]
      split <;> positivity) tie S
    (fun p hp hy => by
      rw [hscore, one_le_div hr0]
      exact_mod_cast rOfKThreshold_eq_true.mp ((hS p hp).trans hy))
    (fun p hp hy => by
      rw [hscore, le_sub_iff_add_le, ← add_div, div_le_one hr0]
      exact_mod_cast (rOfKThreshold_eq_false.mp ((hS p hp).trans hy) : _ + 1 ≤ r))).trans_eq ?_
  rw [show ∑ i : Fin n, μ i = (R.card : ℝ) / r by simp [μ, Finset.sum_ite_mem, div_eq_mul_inv]]
  field_simp [hr0.ne']
  ring

/-! ### Non-vacuity and boundary witnesses -/

-- Concrete 2-of-3 threshold on 10 variables: non-constant and strictly sub-exponential (`< 2^10`).
private example (S : List ((Fin 10 → Bool) × Bool))
    (hS : ∀ p ∈ S, rOfKThreshold ({0, 1, 2} : Finset (Fin 10)) 2 p.1 = p.2) :
    rOfKThreshold ({0, 1, 2} : Finset (Fin 10)) 2 (fun i => decide (i.val < 2)) = true ∧
    rOfKThreshold ({0, 1, 2} : Finset (Fin 10)) 2 (fun i => decide (i.val = 0)) = false ∧
    mistakes (winnow2 (1 + 1 / (2 * (2 : ℝ))) 10 false) S < 2 ^ 10 := by
  refine ⟨by decide, by decide, ?_⟩
  have hm := mistakes_winnow2_rOfK_le (n := 10) (by omega) {0, 1, 2} (r := 2) (by omega) false S hS
  rw [show ({0, 1, 2} : Finset (Fin 10)).card = 3 by decide] at hm
  exact_mod_cast (show (mistakes (winnow2 (1 + 1 / (2 * (2 : ℝ))) 10 false) S : ℝ) < (2 ^ 10 : ℕ) by
    push_cast
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 10)])

-- Concrete non-monotone 2-literal disjunction `x₀ ∨ ¬x₁` on 8 variables (`mistakeBound ≤ 21`).
private example :
    let R : Finset (Fin (2 * 8)) := {⟨0, by omega⟩, ⟨9, by omega⟩}
    let f : (Fin 8 → Bool) → Bool := monotoneDisjunction R ∘ literalExpand
    f ∈ literalDisjunctions 8 2 ∧ f (fun _ => false) = true ∧
    f (fun i => decide (i.val = 1)) = false ∧
    mistakeBound (transformLearner literalExpand (Equiv.refl Bool) (winnow 2 16 false))
      (literalDisjunctions 8 2) < (2 ^ 8 : ℕ) := by
  refine ⟨mem_literalDisjunctions.mpr ⟨_, by decide, rfl⟩,
    monotoneDisjunction_eq_true.mpr ⟨⟨9, by omega⟩, by decide,
      (literalExpand_ge _ _ (by decide)).trans rfl⟩,
    monotoneDisjunction_eq_false.mpr fun i hi => by
      rcases Finset.mem_insert.mp hi with rfl | h
      · exact (literalExpand_lt _ _ (by decide)).trans rfl
      · exact Finset.mem_singleton.mp h ▸ (literalExpand_ge _ _ (by decide)).trans rfl, ?_⟩
  have h := mistakeBound_disjunctions_le (n := 8) (α := 2) (θ := 16) one_lt_two
    (by norm_num) false 2
  have hlog : Real.logb 2 (16 : ℝ) = 4 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one one_lt_two]
    norm_num
  norm_num [hlog] at h
  exact h.trans_lt (by norm_num)

-- Proper-subset §6 composition witness: `T(a, b) = (a, b, a ∧ b)` with `μ = (1/5, 1/5, 7/10)` and
-- margin `δ = 3/5`. Off-domain `(false, false, true)` falls inside the margin gap `(2/5, 1)` so no
-- total `f' : (Fin 3 → Bool) → Bool` separates `Fin 3 → Bool`, yet `mistakes_transformLearner` and
-- `mistakes_winnow2_optimal_le` compose cleanly on every `a ∧ b` sequence.
private example (S : List ((Fin 2 → Bool) × Bool))
    (hS : ∀ p ∈ S, (p.1 0 && p.1 1) = p.2) :
    let T : (Fin 2 → Bool) → (Fin 3 → Bool) :=
      fun x i => if h : i.val < 2 then x ⟨i.val, h⟩ else x 0 && x 1
    let μ : Fin 3 → ℝ := fun i => if i.val < 2 then 1 / 5 else 7 / 10
    let z : Fin 3 → Bool := fun i => decide (i.val = 2)
    (1 - (3 / 5 : ℝ) < winnowScore μ z ∧ winnowScore μ z < 1) ∧
    (mistakes (transformLearner T (Equiv.refl Bool)
      (winnow2 (1 + (3 / 5 : ℝ) / 2) 3 false)) S : ℝ) ≤
      8 / (3 / 5 : ℝ) ^ 2 + (4 / (3 / 5 : ℝ) + 8 / (3 / 5 : ℝ) ^ 2 * Real.log 3) * (11 / 10) := by
  intro T μ z
  have hscore (x : Fin 3 → Bool) :
      winnowScore μ x = (if x 0 then (1 / 5 : ℝ) else 0) +
        (if x 1 then 1 / 5 else 0) + (if x 2 then 7 / 10 else 0) := by
    simp [winnowScore_def, Fin.sum_univ_three, μ]
  refine ⟨by norm_num [hscore, z], ?_⟩
  rw [mistakes_transformLearner]
  simpa only [show ∑ i : Fin 3, μ i = 11 / 10 by norm_num [Fin.sum_univ_three, μ],
      Nat.cast_ofNat] using
    mistakes_winnow2_optimal_le (μ := μ) (δ := 3 / 5) (by norm_num) (by norm_num)
      (n := 3) (by omega) (fun i => by fin_cases i <;> norm_num [μ]) false
      (S.map (Prod.map T (Equiv.refl Bool)))
      (fun p hp hy => by
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hp
        obtain ⟨h0, h1⟩ := Bool.and_eq_true_iff.mp (show (x 0 && x 1) = true from
          (hS (x, y) hxy).trans hy)
        norm_num [hscore, T, h0, h1])
      (fun p hp hy => by
        obtain ⟨⟨x, y⟩, hxy, rfl⟩ := List.mem_map.mp hp
        have hxy' : (x 0 && x 1) = false := (hS (x, y) hxy).trans hy
        rw [Prod.map_apply, hscore (T x)]
        cases h0 : x 0 <;> cases h1 : x 1 <;> simp_all [T] <;> norm_num)

-- Per-sequence signed-threshold witness: `w = (1, 1)`, `t = 2`, `γ = 2` separates
-- `[(0, 0) ↦ false, (1, 1) ↦ true]` even though off-sequence `(1, 0)` has score `1 ∈ (0, 2)`.
private example :
    let w : Fin 2 → ℝ := fun _ => 1
    let S : List ((Fin 2 → Bool) × Bool) := [(fun _ => false, false), (fun _ => true, true)]
    (0 < winnowScore w (fun i => decide (i.val = 0)) ∧
      winnowScore w (fun i => decide (i.val = 0)) < 2) ∧
    (mistakes (transformLearner literalExpand (Equiv.refl Bool)
      (winnow2 (1 + 2 / (2 * (2 + ∑ i, max (-w i) 0))) (2 * 2) false)) S : ℝ) ≤
      8 * (2 + ∑ i, max (-w i) 0) ^ 2 / 2 ^ 2 +
        (4 / 2 + 8 * (2 + ∑ i, max (-w i) 0) / 2 ^ 2 * Real.log (2 * 2)) * ∑ i, |w i| := by
  intro w S
  refine ⟨by norm_num [winnowScore_def, Fin.sum_univ_two, w],
    mistakes_winnow2_signed_le (n := 2) (by omega) (by norm_num)
      (by norm_num [Fin.sum_univ_two, w]) false S
      (fun p hp hy => by
        rcases (by simpa [S] using hp : p = _ ∨ p = _) with rfl | rfl
        · exact absurd hy (by decide)
        · simp [winnowScore_def, w])
      (fun p hp hy => by
        rcases (by simpa [S] using hp : p = _ ∨ p = _) with rfl | rfl
        · simp [winnowScore_def, w]
        · exact absurd hy (by decide))⟩

end Cslib.MachineLearning.OnlineLearning.MistakeBound
