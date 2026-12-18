/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyBatchConversion

/-!
# Integer comparison for the selected shrinking layout

Both retained energies have the same rational scale. In each four-wire group the integer
coefficients are 10, 20, 6, and 5 in physical supply order. The comparison includes equality,
so it computes the layout used by the weighted expansion even when both energies coincide.

## Main results

* `retainedCost_scale` expresses the rational cost as `31 / 80` times the integer score.
* `cheaperLayout_eq_score` selects the cheaper layout by comparing the two integer totals.
* `groupScore_le` bounds the score for a single group of four bounded widths.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

/-- Integer score of one retained four-wire group, equal to 80/31 times its rational cost. -/
def groupScore (a b c d : ℕ) : ℕ := 10 * a ^ 2 + 20 * b ^ 2 + 6 * c ^ 2 + 5 * d ^ 2

/-- Physical supply columns retained when the indicated layout is used. -/
def layoutScore (first : Bool) (w : Supply → ℕ) : ℕ :=
  if first then groupScore (w .bc) (w .bn) (w .cn) (w .dm)
  else groupScore (w .ac) (w .am) (w .cm) (w .dn)

/-- The same positive scalar relates the integer scan to both rational layout costs. -/
theorem retainedCost_scale {J : Type*} [Fintype J] (first : Bool) (w : J → Supply → ℕ) :
    retainedCost first w = (31 / 80 : ℚ) * (∑ i, layoutScore first (w i) : ℕ) := by
  rw [Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [sum_supply]
  cases first <;> norm_num [layoutScore, groupScore, firstGroup, supplyMass] <;> ring

/-- Integer comparison chooses the exact weighted layout with its prescribed tie break. -/
theorem cheaperLayout_eq_score {J : Type*} [Fintype J] (w : J → Supply → ℕ) :
    cheaperLayout w = decide ((∑ i, layoutScore true (w i)) ≤ ∑ i, layoutScore false (w i)) := by
  unfold cheaperLayout
  simp only [retainedCost_scale, mul_le_mul_iff_right₀ (by norm_num : (0 : ℚ) < 31 / 80),
    Nat.cast_le]

/-- A uniform old supply bound controls either retained group for a single occurrence. -/
theorem groupScore_le {a b c d W : ℕ} (ha : a ≤ W) (hb : b ≤ W) (hc : c ≤ W) (hd : d ≤ W) :
    groupScore a b c d ≤ 41 * W ^ 2 := by
  calc
    _ ≤ groupScore W W W W := by
      unfold groupScore
      gcongr
    _ = _ := by
      unfold groupScore
      ring

end Cslib.Circuits.Frontier.SixPartyLayout
