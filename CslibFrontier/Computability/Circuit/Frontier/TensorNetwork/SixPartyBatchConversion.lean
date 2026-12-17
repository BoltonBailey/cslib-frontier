/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyConversion

/-!
# One common absorption layout for a batch of six-party motifs

Each motif contributes an admitted payload to a batch. Compare the two retained energies
by exact rational arithmetic and make the same placement choice for every motif. Expanding
the product of the old demand kernels with this term-dependent placement preserves its value.
This is the absorption step in “The energy estimate for one shrinking step” of
[OpenAI2026EuclideanSpectrum].

## Main definitions

* `retainedCost` and `cheaperLayout` compute a common layout by rational comparison;
  `cheaperLayout_comp_equiv` shows that relabeling the motifs does not change it.

## Main results

* `prod_demandKernel_eq_sum_cheaperLayout` expands the batch using that layout.
* `cheaperLayout_energy_le` bounds the surviving energy of any admitted batch.
-/

@[expose] public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

open Finset

/-- Rational energy of the wires retained in the chosen absorption layout. -/
def retainedCost {J : Type*} [Fintype J] (first : Bool) (w : J → Supply → ℕ) : ℚ :=
  ∑ j, ∑ e, if firstGroup e = first then 0 else (w j e : ℚ) ^ 2 / supplyMass e

private theorem cast_retainedCost {J : Type*} [Fintype J] (first : Bool) (w : J → Supply → ℕ) :
    (retainedCost first w : ℝ) = retainedEnergy first w := by
  simp [retainedCost, retainedEnergy, apply_ite Rat.cast]

/-- The single absorption layout minimizing the retained energy of the listed motifs. -/
def cheaperLayout {J : Type*} [Fintype J] (w : J → Supply → ℕ) : Bool :=
  decide (retainedCost true w ≤ retainedCost false w)

/-- The common layout does not depend on how the motifs are labeled. -/
theorem cheaperLayout_comp_equiv {J J' : Type*} [Fintype J] [Fintype J'] (f : J' ≃ J)
    (w : J → Supply → ℕ) : cheaperLayout (w ∘ f) = cheaperLayout w := by
  have h (first : Bool) : retainedCost first (w ∘ f) = retainedCost first w :=
    Fintype.sum_equiv f _ _ fun _ => rfl
  simp only [cheaperLayout, h]

theorem cheaperLayout_le_half {J : Type*} [Fintype J] (w : J → Supply → ℕ) :
    2 * retainedEnergy (cheaperLayout w) w ≤ ∑ j, supplyEnergy (w j) := by
  obtain ⟨first, h⟩ := exists_layout_retains_half w
  change 2 * retainedEnergy first w ≤ ∑ j, supplyEnergy (w j) at h
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by norm_num)) h
  unfold cheaperLayout
  by_cases hc : retainedCost true w ≤ retainedCost false w
  · rw [decide_eq_true hc]
    cases first
    · simpa only [← cast_retainedCost, Rat.cast_le] using hc
    · exact le_rfl
  · rw [decide_eq_false hc]
    cases first
    · exact le_rfl
    · simpa only [← cast_retainedCost, Rat.cast_le] using (le_of_not_ge hc)

/-- Choose a single absorption layout for each joint term in the expansion. -/
theorem prod_demandKernel_eq_sum_cheaperLayout {R : Type*} [CommSemiring R]
    {J : Type*} [Fintype J] [DecidableEq J] {ι : J → Type*} [∀ j, Fintype (ι j)]
    (old : J → Demand → ℕ) (x : (j : J) → TargetFields (old j))
    (w : (j : J) → ι j → Supply → ℕ)
    (L : (j : J) → (k : ι j) → (p : Party) → SourceFields (w j k) p → R)
    (hold : ∀ j, demandKernel (old j) (x j) = ∑ k, contract (w j k) (L j k)) :
    (∏ j, demandKernel (old j) (x j)) = ∑ k : (j : J) → ι j,
      ∏ j, absorb (cheaperLayout (fun a => w a (k a))) (w j (k j)) (L j (k j)) := by
  simp_rw [hold]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun k _ => prod_congr rfl fun j _ => contract_eq_absorb _ _ _

/-- The retained energy of an admitted batch has rate at most half the input rate. -/
theorem cheaperLayout_energy_le {J : Type*} [Fintype J]
    (old : J → Demand → ℕ) (w : J → Supply → ℕ)
    (rate : ℚ) (A : ℕ) (hadmit : ∀ j, admitsWidths rate A (old j) (w j) = true) :
    retainedEnergy (cheaperLayout w) w ≤ (rate : ℝ) / 2 * ∑ j, demandEnergy (old j) +
      (Fintype.card J : ℝ) * A / 2 := by
  have h := cheaperLayout_le_half w
  have hsum := sum_le_sum (s := univ) fun j _ => (admitsWidths_iff _ _ _ _).mp (hadmit j)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hsum
  linarith

end Cslib.Circuits.Frontier.SixPartyLayout
