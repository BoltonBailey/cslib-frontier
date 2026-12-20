/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartyBatchConversion
public import CslibFrontier.Foundations.Data.Fin.BalancedBlocks

/-!
# Energy after splitting the surviving widths into integral slots

A parallel-slot split uses the balanced block widths. Rounding its slot count down and its
individual payload widths to adjacent integers gives the multiplicative loss and additive
rounding cost in “The energy estimate for one shrinking step” of [OpenAI2026EuclideanSpectrum].

## Main results

* `floor_slots_mass` bounds the mass retained by rounding the number of slots down.
* `cheaperLayout_slots_energy` sums the energy bound for the cheaper common layout.

## References

* [OpenAI2026EuclideanSpectrum], “The energy estimate for one shrinking step”.
-/

public section

namespace Cslib.Circuits.Frontier.SixPartyLayout

open Finset Cslib.ForMathlib.Fin

/-- The floor slot count is positive and captures the prescribed fraction of the wire mass
when one slot is small enough. Its allocated mass also stays inside the original wire mass. -/
theorem floor_slots_mass {mass slot δ : ℝ} (hm : 0 < mass) (hp : 0 < slot)
    (hδ : δ ≤ 1) (hsmall : slot ≤ δ * mass) :
    let m := ⌊mass / slot⌋₊
    0 < m ∧ (1 - δ) * mass ≤ m * slot ∧ m * slot ≤ mass := by
  let m := ⌊mass / slot⌋₊
  have hround : mass < (m + 1 : ℝ) * slot := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
  have hfit : (1 - δ) * mass < m * slot := by linarith
  have hpos : 0 < (m : ℝ) * slot := (mul_nonneg (sub_nonneg.mpr hδ) hm.le).trans_lt hfit
  refine ⟨by exact_mod_cast (pos_of_mul_pos_left hpos hp.le), hfit.le, ?_⟩
  exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg hm.le hp.le))

/-- Energy of a single surviving wire after repartition into its actual integral slots.
The additive cost is independent of the payload width. -/
private theorem balanced_slots_energy (b : ℕ) {mass slot δ : ℝ} {m : ℕ}
    (hδ : 0 < 1 - δ) (hq : 0 < mass)
    (hc : (1 - δ) * mass ≤ (m : ℝ) * slot) :
    ∑ i : Fin m, (balancedBlockSize b m i : ℝ) ^ 2 / slot ≤
      ((b : ℝ) ^ 2 / mass) / (1 - δ) + (m : ℝ) / (4 * slot) := by
  have hpos := (mul_pos hδ hq).trans_le hc
  have hp := pos_of_mul_pos_right hpos (Nat.cast_nonneg m)
  have hm : 0 < m := by exact_mod_cast pos_of_mul_pos_left hpos hp.le
  rw [← sum_div]
  calc
    _ ≤ ((b : ℝ) ^ 2 / m + (m : ℝ) / 4) / slot :=
      div_le_div_of_nonneg_right (sum_sq_balancedBlockSize (K := ℝ) b hm) hp.le
    _ = (b : ℝ) ^ 2 / (m * slot) + (m : ℝ) / (4 * slot) := by ring
    _ ≤ _ := by
      rw [div_div, mul_comm mass]
      exact add_le_add (div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos hδ hq) hc) le_rfl

/-- Summing the integral slot charges after making the common layout choice bounds the
actual retained energy. The rounding error depends on slot counts and masses alone. -/
theorem cheaperLayout_slots_energy {J : Type*} [Fintype J] (w : J → Supply → ℕ)
    {scale slot δ : ℝ} (hs : 0 < scale) (hp : 0 < slot) (hδ : δ < 1)
    (hsmall : ∀ e, slot ≤ δ * (scale * (supplyMass e : ℝ))) :
    let m (e : Supply) := ⌊scale * (supplyMass e : ℝ) / slot⌋₊
    (∑ j, ∑ e, if firstGroup e = cheaperLayout w then 0 else
      ∑ i : Fin (m e), (balancedBlockSize (w j e) (m e) i : ℝ) ^ 2 / slot) ≤
      (∑ j, supplyEnergy (w j)) / (2 * scale * (1 - δ)) +
        (Fintype.card J : ℝ) * ∑ e, (m e : ℝ) / (4 * slot) := by
  let m (e : Supply) := ⌊scale * (supplyMass e : ℝ) / slot⌋₊
  let f := cheaperLayout w
  have hden : 0 < scale * (1 - δ) := mul_pos hs (sub_pos.mpr hδ)
  have hedge (j : J) (e : Supply) :
      (if firstGroup e = f then 0 else
        ∑ i : Fin (m e), (balancedBlockSize (w j e) (m e) i : ℝ) ^ 2 / slot) ≤
        (if firstGroup e = f then 0 else (w j e : ℝ) ^ 2 / (supplyMass e : ℝ)) /
          (scale * (1 - δ)) + (m e : ℝ) / (4 * slot) := by
    have hq : 0 < (supplyMass e : ℝ) := by exact_mod_cast supplyMass_pos e
    obtain ⟨_, hmass, _⟩ := floor_slots_mass (mul_pos hs hq) hp hδ.le (hsmall e)
    by_cases h : firstGroup e = f
    · simp only [ite_eq_left h, zero_div, zero_add]
      positivity
    · simp only [ite_eq_right h]
      simpa only [div_div, mul_comm, mul_left_comm, mul_assoc] using
        balanced_slots_energy (w j e) (sub_pos.mpr hδ) (mul_pos hs hq) hmass
  have hsum := sum_le_sum (s := univ) fun j _ => sum_le_sum (s := univ) fun e _ => hedge j e
  refine hsum.trans ?_
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  apply add_le_add _ le_rfl
  have hh : retainedEnergy f w ≤ (∑ j, supplyEnergy (w j)) / 2 :=
    (le_div_iff₀' (by norm_num : (0 : ℝ) < 2)).mpr (cheaperLayout_le_half w)
  simpa only [retainedEnergy, sum_div, div_div, mul_assoc] using
    div_le_div_of_nonneg_right hh hden.le

end Cslib.Circuits.Frontier.SixPartyLayout
