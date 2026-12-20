/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.ShrinkBundleDemand

/-!
# Squared-energy decrease of a shrinking substep

Choice of one layout is made after the whole list of motif terms is known. Account for
balanced demand pieces, selector admission, and the actual balanced output slots with
their new mass. The multiplicative coefficient is independent of bundle count and degree.

## Main definitions

* `oldSquares` collects squared input widths. `survivingCost` charges the retained slots.

## Main results

* `survivingCost_le` bounds the new cost by a multiple of the old energy.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Finset SixPartyLayout Cslib.ForMathlib.Fin

variable {J : Type*} [Fintype J] {h q : ℕ}

/-- The old sum of squared raw widths before bundling. -/
@[expose] def oldSquares (thick : J → Fin h → ℕ) (thin : J → Fin q → ℕ) : ℝ :=
  ∑ a, ((∑ j, (thick a j : ℝ) ^ 2) + ∑ i, (thin a i : ℝ) ^ 2)

/-- The actual oriented supply slots retained by the cheaper common layout, including
rounding to whole bits. -/
@[expose] noncomputable def survivingCost (w : J × Fin q → Supply → ℕ) (scale slot : ℝ) : ℝ :=
  let m (e : Supply) := ⌊scale * (supplyMass e : ℝ) / slot⌋₊
  ∑ j, ∑ e, if firstGroup e = cheaperLayout w then 0 else
    ∑ i : Fin (m e), (balancedBlockSize (w j e) (m e) i : ℝ) ^ 2 / slot

/-- The energy bound for every admitted joint term, with both integer-rounding
errors explicit. Only the first term depends on the original widths. -/
theorem survivingCost_le (thick : J → Fin h → ℕ) (thin : J → Fin q → ℕ)
    (hr : 3 * h ≤ q) (w : J × Fin q → Supply → ℕ) (rate : ℚ)
    (hRate : 0 ≤ rate) (A : ℕ)
    (hadmit : ∀ j, admitsWidths rate A (pairWidth (thick j.1) (thin j.1) j.2) (w j))
    {scale slot δ : ℝ} (hs : 0 < scale) (hp : 0 < slot) (hδ : δ < 1)
    (hsmall : ∀ e, slot ≤ δ * (scale * (supplyMass e : ℝ))) :
    let m (e : Supply) := ⌊scale * (supplyMass e : ℝ) / slot⌋₊
    survivingCost w scale slot ≤
      (rate : ℝ) / (2 * (1 - δ)) * (oldSquares thick thin / scale) +
      ((rate : ℝ) * (Fintype.card J * (3 * (q : ℝ) / 4)) +
          Fintype.card (J × Fin q) * (A : ℝ)) /
        (2 * scale * (1 - δ)) +
      Fintype.card (J × Fin q) * ∑ e, (m e : ℝ) / (4 * slot) := by
  have hout := cheaperLayout_slots_energy w hs hp hδ hsmall
  have hall := sum_le_sum (s := univ) fun j _ => (admitsWidths_iff _ _ _ _).mp (hadmit j)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at hall
  have hbund := sum_le_sum (s := univ) fun j _ => pair_energy (thick j) (thin j) hr
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul] at hbund
  have hdem : (∑ j : J × Fin q, demandEnergy (pairWidth (thick j.1) (thin j.1) j.2)) ≤
      oldSquares thick thin + Fintype.card J * (3 * (q : ℝ) / 4) := by
    simpa only [Fintype.sum_prod_type, oldSquares, sum_add_distrib] using hbund
  have hR : 0 ≤ (rate : ℝ) := by exact_mod_cast hRate
  have hden : 0 < 2 * scale * (1 - δ) := by positivity [sub_pos.mpr hδ]
  apply hout.trans
  apply add_le_add _ le_rfl
  have hsum := hall.trans (add_le_add (mul_le_mul_of_nonneg_left hdem hR) le_rfl)
  rw [show (rate : ℝ) / (2 * (1 - δ)) * (oldSquares thick thin / scale) =
    rate * oldSquares thick thin / (2 * scale * (1 - δ)) by field_simp, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [hsum]) hden.le

end Cslib.Circuits.Frontier.ShrinkPacking
