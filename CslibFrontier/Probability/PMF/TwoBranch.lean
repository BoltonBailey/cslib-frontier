/-
Copyright (c) 2026 Renfei Zhou, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Tactic.ENNRealToReal

/-!
# Retained success across two probabilistic branches

A first branch may establish success; a conditional second branch may recover from its failure.
If each relevant branch hits with probability at least `1 / s` and the second retains every
first-branch success, the final hit probability is at least `2 / (s + 1)`. The continuation may
depend on the first outcome, so no independence or finite ambient type is assumed.

## Main results

* `two_branch_hit_prob_ge`: conditional recovery and retention give the two-branch recurrence.
* `one_sub_sq_one_sub_inv_ge`: its elementary extended-nonnegative arithmetic inequality.

## References

Generalized from Renfei Zhou's Karger–Stein success rule over `ProbComp`. Runtime and query
budgets are separate execution obligations.
-/

public section

namespace Cslib.Probability.PMF

open scoped ENNReal

/-- Elementary recurrence `2 / (s + 1) ≤ 1 - (1 - 1 / s) ^ 2` in `ℝ≥0∞` for `1 ≤ s`, derived from
`(2 * s - 1) * (s + 1) = 2 * s ^ 2 + s - 1 ≥ 2 * s ^ 2`. -/
theorem one_sub_sq_one_sub_inv_ge {s : ℕ} (hs : 1 ≤ s) :
    (2 : ℝ≥0∞) / ((s + 1 : ℕ) : ℝ≥0∞) ≤ 1 - (1 - (1 : ℝ≥0∞) / (s : ℝ≥0∞)) ^ 2 := by
  have h₁ : (1 : ℝ≥0∞) / s ≤ 1 := ENNReal.div_le_of_le_mul (by exact_mod_cast (one_mul s).symm ▸ hs)
  ennreal_to_real
  have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast.mpr hs
  rw [div_le_iff₀ (by positivity)]
  push_cast
  field_simp
  nlinarith

/-- If the first branch hits with probability at least `1 / s`, its hits are retained, and
conditional recovery has the same lower bound on every supported miss, the two-stage result
hits with probability at least `2 / (s + 1)`. -/
theorem two_branch_hit_prob_ge {α β γ : Type*} (m₁ : PMF α) (m₂ : α → PMF β)
    (f : α → β → γ) (hit₁ : Set α) (hit : Set γ) {s : ℕ} (hs : 1 ≤ s)
    (hb₁ : (1 : ℝ≥0∞) / (s : ℝ≥0∞) ≤ m₁.toOuterMeasure hit₁)
    (hprop₁ : ∀ a ∈ m₁.support, a ∈ hit₁ → ∀ b ∈ (m₂ a).support, f a b ∈ hit)
    (hb₂ : ∀ a ∈ m₁.support, a ∉ hit₁ →
      (1 : ℝ≥0∞) / (s : ℝ≥0∞) ≤ ((m₂ a).map (f a)).toOuterMeasure hit) :
    (2 : ℝ≥0∞) / ((s + 1 : ℕ) : ℝ≥0∞) ≤
      (m₁.bind fun a => (m₂ a).map (f a)).toOuterMeasure hit :=
  (one_sub_sq_one_sub_inv_ge hs).trans <| one_sub_le_toOuterMeasure_of_compl_le _ hit <| by
    rw [sq]
    refine toOuterMeasure_bind_le_mul_ennreal m₁ (fun a => (m₂ a).map (f a))
      hit₁ᶜ hitᶜ (toOuterMeasure_compl_le_one_sub m₁ hit₁ hb₁)
      (fun a ha h => toOuterMeasure_compl_le_one_sub _ hit (hb₂ a ha h)) fun a ha h => ?_
    rw [PMF.toOuterMeasure_map_apply]
    exact toOuterMeasure_eq_zero_of_forall_notMem_support _ fun b hb hc =>
      hc (hprop₁ a ha (not_not.mp h) b hb)

end Cslib.Probability.PMF
