/-
Copyright (c) 2026 Chris Wood, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Wood, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF
import CslibFrontier.Probability.PMF.UniformEval

/-!
# Pointwise finite-sum and scaled-additive `PMF.bind` bounds

Small `ℝ≥0∞` reduction-bound helpers for comparing a `PMF.bind` outcome against scaled or finite-sum
combinations of alternative continuations, together with a double-`Fin` uniform guessing inequality.

## Main results

* `Cslib.Probability.PMF.bind_apply_le_add_sum`: pointwise union bound across one primary
  continuation plus a finite family of continuations.
* `Cslib.Probability.PMF.bind_apply_le_mul_add`: pointwise scaled additive bound
  `μ.bind f b ≤ c * μ.bind g₁ b + μ.bind g₂ b`.
* `Cslib.Probability.PMF.tsum_double_fin_guard_le`: uniform guessing inequality over a pair of
  finite indices `(i : Fin k, j : Fin m)` with guarded outcomes.
* `Cslib.Probability.PMF.one_le_sum_fin_pair_ite`: single-term lower bound for a guarded double
  finite sum of indicator point masses.
* `Cslib.Probability.PMF.bind_pure_le_double_fin_guard_add`: combined guessing-plus-collision
  union bound over a distribution `dist`.
* `Cslib.Probability.PMF.pure_bool_le`: monotonicity of `PMF.pure` between Booleans `a` and `b`.
* `Cslib.Probability.PMF.pure_le_pure_add_sum_decide`: pointwise `PMF.pure` union bound splitting a
  Boolean win into a collision Boolean or a finite family of decidable leaf events.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- A Boolean point mass at `true` is bounded by `x` iff `b = true` implies `1 ≤ x`. -/
private theorem pure_apply_true_le_iff (b : Bool) (x : ℝ≥0∞) :
    (PMF.pure b) true ≤ x ↔ (b = true → 1 ≤ x) := by
  cases b <;> simp [PMF.pure_apply]

/-- Pointwise `PMF.bind` union-bound step: if `f a b ≤ g a b + ∑ u, h u a b` for all `a`, then
`(μ.bind f) b ≤ (μ.bind g) b + ∑ u, (μ.bind (h u)) b`. -/
theorem bind_apply_le_add_sum {α β ι : Type*} [Fintype ι] (μ : PMF α) (f g : α → PMF β)
    (h : ι → α → PMF β) (b : β)
    (hle : ∀ a, f a b ≤ g a b + ∑ u : ι, h u a b) :
    (μ.bind f) b ≤ (μ.bind g) b + ∑ u : ι, (μ.bind (h u)) b := by
  simp only [PMF.bind_apply, ← Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable,
    ← tsum_add]
  exact tsum_le_tsum fun a => by
    simpa only [← Finset.mul_sum, ← mul_add] using mul_le_mul_of_nonneg_left (hle a) zero_le

/-- Pointwise scaled additive `PMF.bind` bound: if `f a b ≤ c * g₁ a b + g₂ a b` for all `a`, then
`(μ.bind f) b ≤ c * (μ.bind g₁) b + (μ.bind g₂) b`. -/
theorem bind_apply_le_mul_add {α β : Type*} (μ : PMF α) (c : ℝ≥0∞) (f g₁ g₂ : α → PMF β) (b : β)
    (hle : ∀ a, f a b ≤ c * g₁ a b + g₂ a b) :
    (μ.bind f) b ≤ c * (μ.bind g₁) b + (μ.bind g₂) b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_left, ← tsum_add]
  exact tsum_le_tsum fun a => by
    simpa only [mul_add, mul_left_comm (μ a) c] using
      mul_le_mul_of_nonneg_left (hle a) (zero_le (a := μ a))

/-- Uniform guessing inequality for a pair `(i : Fin k, j : Fin m)` with guarded outcomes. -/
theorem tsum_double_fin_guard_le {α : Type*} {k m : ℕ} [Nonempty (Fin k)] [Nonempty (Fin m)]
    (dist : PMF α) (guard : Fin k → Fin m → Prop) [∀ i j, Decidable (guard i j)]
    (hit : Fin k → Fin m → α → Bool) (fallback : Fin k → Fin m → Bool) :
    ∑' r, dist r *
        ∑ i : Fin k, ∑ j : Fin m,
          (if guard i j then (PMF.pure (hit i j r)) true else 0) ≤
      ((k : ℝ≥0∞) * (m : ℝ≥0∞)) *
        ((PMF.uniformOfFintype (Fin k)).bind fun i =>
          (PMF.uniformOfFintype (Fin m)).bind fun j =>
            if guard i j then dist.bind fun r => PMF.pure (hit i j r)
            else PMF.pure (fallback i j)) true := by
  rw [show (k : ℝ≥0∞) * (m : ℝ≥0∞) = (Fintype.card (Fin m) : ℝ≥0∞) * (Fintype.card (Fin k) : ℝ≥0∞)
      by simp [mul_comm],
    mul_assoc, card_mul_uniformOfFintype_bind_apply, Finset.mul_sum]
  simp_rw [card_mul_uniformOfFintype_bind_apply, Finset.mul_sum,
    Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
    split_ifs <;> simp [PMF.bind_apply]

/-- Single-term lower bound for a guarded double `Fin` sum of Boolean point masses. -/
theorem one_le_sum_fin_pair_ite {k m : ℕ} {guard : Fin k → Fin m → Prop}
    [∀ i j, Decidable (guard i j)] {hit : Fin k → Fin m → Bool} {i₀ : Fin k} {j₀ : Fin m}
    (hg : guard i₀ j₀) (hh : hit i₀ j₀ = true) :
    (1 : ℝ≥0∞) ≤ ∑ i : Fin k, ∑ j : Fin m,
      if guard i j then (PMF.pure (hit i j)) true else 0 := by
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i₀))
  refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ j₀))
  simp [hg, hh]

/-- Combined guessing-plus-collision `PMF.bind` union bound: if every outcome `r` with
`win r = true` either satisfies a guarded pair `(i₀, j₀)` with `hit i₀ j₀ r = true` or satisfies
`col r = true`, then `Pr[win] ≤ k * m * Pr[guessed hit] + Pr[col]`. -/
theorem bind_pure_le_double_fin_guard_add {α : Type*} {k m : ℕ}
    [Nonempty (Fin k)] [Nonempty (Fin m)]
    (dist : PMF α) (win col : α → Bool)
    (guard : Fin k → Fin m → Prop) [∀ i j, Decidable (guard i j)]
    (hit : Fin k → Fin m → α → Bool) (fallback : Fin k → Fin m → Bool)
    (hsplit : ∀ r, win r = true →
      (∃ i₀ j₀, guard i₀ j₀ ∧ hit i₀ j₀ r = true) ∨ col r = true) :
    (dist.bind fun r => PMF.pure (win r)) true ≤
      ((k : ℝ≥0∞) * (m : ℝ≥0∞)) *
        ((PMF.uniformOfFintype (Fin k)).bind fun i =>
          (PMF.uniformOfFintype (Fin m)).bind fun j =>
            if guard i j then dist.bind fun r => PMF.pure (hit i j r)
            else PMF.pure (fallback i j)) true +
      (dist.bind fun r => PMF.pure (col r)) true := by
  refine le_trans ?_ (add_le_add (tsum_double_fin_guard_le dist guard hit fallback) le_rfl)
  rw [PMF.bind_apply, PMF.bind_apply, ← tsum_add]
  refine tsum_le_tsum fun r => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left ((pure_apply_true_le_iff _ _).mpr fun hw =>
      (hsplit r hw).elim (fun ⟨_, _, hg, hh⟩ => (one_le_sum_fin_pair_ite hg hh).trans le_self_add)
        fun hcol => by simp [hcol]) zero_le

/-- Monotonicity of `PMF.pure` between Booleans: `a = true → b = true` implies
`PMF.pure a true ≤ PMF.pure b true`. -/
theorem pure_bool_le {a b : Bool} (h : a = true → b = true) :
    (PMF.pure a) true ≤ (PMF.pure b) true :=
  (pure_apply_true_le_iff _ _).mpr fun ha => by simp only [h ha, PMF.pure_apply_self, le_rfl]

/-- Pointwise `PMF.pure` union bound: if `win = true` implies `col = true` or `hit u₀` for some
`u₀ : ι`, then `PMF.pure win true ≤ PMF.pure col true + ∑ u, PMF.pure (decide (hit u)) true`. -/
theorem pure_le_pure_add_sum_decide {ι : Type*} [Fintype ι] {win col : Bool}
    {hit : ι → Prop} [∀ u, Decidable (hit u)]
    (h : win = true → col = true ∨ ∃ u₀, hit u₀) :
    (PMF.pure win) true ≤ (PMF.pure col) true + ∑ u : ι, (PMF.pure (decide (hit u))) true := by
  refine (pure_apply_true_le_iff _ _).mpr fun hw =>
    (h hw).elim (fun hc => by simp [hc]) fun ⟨u₀, hu⟩ => le_trans ?_ le_add_self
  simpa [hu] using Finset.single_le_sum (f := fun u : ι => (PMF.pure (decide (hit u))) true)
    (fun _ _ => zero_le) (Finset.mem_univ u₀)

end Cslib.Probability.PMF
