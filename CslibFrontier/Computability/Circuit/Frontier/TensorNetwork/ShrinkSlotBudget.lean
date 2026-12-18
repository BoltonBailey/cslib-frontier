/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.SixPartySlotEnergy
import Mathlib.Data.Rat.Floor

/-!
# Output degree and floor slot counts of the shrinking step

The number of parallel arcs per retained occurrence depends only on the two degrees and
the packing ratio. It can be computed over the rationals before assigning any widths. Both
layouts fit in the same output degree, and sufficiently large powers of two retain the
required fraction of every supply mass.
-/

public section

namespace Cslib.Circuits.Frontier.ShrinkPacking

open Finset SixPartyLayout

/-- Parallel slots reserved per occurrence of a supply edge with mass `supplyMass e`. -/
def slotCount (K d out : ℕ) (e : Supply) : ℕ := ⌊(out : ℚ) / (K * d) * supplyMass e⌋₊

/-- No slots are reserved when the old degree `d` is zero. -/
@[simp] theorem slotCount_zero_degree (K out : ℕ) (e : Supply) : slotCount K 0 out e = 0 := by
  simp [slotCount]

/-- The rational slot count agrees with the floor of the physical mass ratio. -/
theorem slotCount_eq {K d out : ℕ} (hK : 0 < K) (hd : 0 < d) (ho : 0 < out)
    {p : ℝ} (hp : 0 < p) (e : Supply) :
    slotCount K d out e = ⌊p * (supplyMass e : ℝ) / (p * K * d / out)⌋₊ := by
  unfold slotCount
  have h : p * (supplyMass e : ℝ) / (p * K * d / out) =
      (out : ℝ) / (K * d) * supplyMass e := by field_simp
  rw [h]
  let r : ℚ := (out : ℚ) / (K * d) * supplyMass e
  have hc : (r : ℝ) = (out : ℝ) / (K * d) * supplyMass e := by simp [r]
  change ⌊r⌋₊ = _
  rw [← hc, ← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

/-- When every endpoint role occurs `d*q` times per position, both the incoming and
outgoing slot demand fit at the target degree. The deficit can be padded by zero-width arcs. -/
theorem count_le_degree {K d q : ℕ} (hq : 4 * q ≤ 3 * K)
    (out : ℕ) (first : Bool) :
    d * q * (∑ e, if firstGroup e = first then 0 else slotCount K d out e) ≤ out := by
  rcases K.eq_zero_or_pos with rfl | hK
  · simp [show q = 0 by omega]
  rcases d.eq_zero_or_pos with rfl | hd
  · simp
  let r : ℚ := out / ((K : ℚ) * d)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have retained (e : Supply) :
      ((if firstGroup e = first then 0 else slotCount K d out e : ℕ) : ℚ) ≤
        r * (if firstGroup e = !first then supplyMass e else 0) := by
    have hf := Nat.floor_le (mul_nonneg hr (supplyMass_pos e).le)
    cases first <;> cases firstGroup e <;> first | exact hf | simp
  have hs := sum_le_sum (s := univ) fun e _ => retained e
  rw [← mul_sum, supplyMass_group] at hs
  have hq' : 4 * (q : ℚ) ≤ 3 * K := by exact_mod_cast hq
  have he : (d : ℚ) * q * (r * (4 / 3)) ≤ out := by
    dsimp [r]
    field_simp
    linear_combination (out : ℚ) * hq'
  have bound := (mul_le_mul_of_nonneg_left hs (show 0 ≤ (d : ℚ) * q by positivity)).trans he
  exact_mod_cast bound

/-- A large enough output exponent is chosen before the old mass. Every larger exponent
then gives positive slot counts and meets the retained-mass hypothesis of the energy bound. -/
theorem exists_output_exponent {K d : ℕ} (hK : 0 < K) (hd : 0 < d)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ j ≥ k, ∀ p : ℝ, 0 < p → ∀ e,
      let out := 2 ^ j
      let slot := p * K * d / (out : ℕ)
      slot ≤ δ * (p * (supplyMass e : ℝ)) ∧ 0 < slotCount K d out e ∧
        (1 - δ) * (p * (supplyMass e : ℝ)) ≤ slotCount K d out e * slot := by
  let ε := min δ 1
  have hε : 0 < ε := lt_min hδ one_pos
  let threshold (e : Supply) : ℝ := (K : ℝ) * d / (ε * (supplyMass e : ℝ))
  obtain ⟨k, hk⟩ := exists_nat_gt (∑ e, threshold e)
  refine ⟨k, fun j hj p hp e => ?_⟩
  let out := 2 ^ j
  have ho : 0 < out := by dsimp [out]; positivity
  have ho' : 0 < (out : ℝ) := by exact_mod_cast ho
  have hm : 0 < (supplyMass e : ℝ) := by exact_mod_cast supplyMass_pos e
  have hthr : threshold e ≤ ∑ i, threshold i :=
    single_le_sum (fun i _ => by dsimp [threshold]; positivity [supplyMass_pos i]) (mem_univ e)
  have hquo : threshold e ≤ (out : ℝ) := hthr.trans <| hk.le.trans (by
    exact_mod_cast hj.trans (Nat.lt_two_pow_self.le))
  have hkd := (div_le_iff₀ (mul_pos hε hm)).mp hquo
  let slot : ℝ := p * K * d / out
  have hslot : 0 < slot := by dsimp [slot]; positivity
  have hsmall : slot ≤ ε * (p * (supplyMass e : ℝ)) := by
    apply (div_le_iff₀ ho').mpr
    linarith only [mul_le_mul_of_nonneg_left hkd hp.le]
  obtain ⟨hpos, hfit, _⟩ := floor_slots_mass (mul_pos hp hm) hslot (min_le_right _ _) hsmall
  rw [← slotCount_eq hK hd ho hp e] at hpos hfit
  have hle := mul_le_mul_of_nonneg_right (min_le_left δ 1) (mul_pos hp hm).le
  exact ⟨hsmall.trans hle, hpos, le_trans (by linarith only [hle]) hfit⟩

end Cslib.Circuits.Frontier.ShrinkPacking
