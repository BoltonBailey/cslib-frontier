/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.CompressorEnergyPath
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.WidthEnergyBounds

/-!
# Terminal wire length after repeated compression

One constant works for all networks and all path lengths at fixed
contraction factor and charge. A width cap is needed only at the input.
The output bound counts bits across the entire terminal network.
-/

public section

namespace Cslib.Circuits.Frontier.Compressor

open ShrinkPacking

/-- A cap on initial widths pays for the total terminal width, with a factor of two
saved per step and an additive charge proportional to the initial position count. -/
theorem exists_path_width_bound {κ c : ℝ} (hk : 2 < κ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {V E W F K : Type*} [Fintype E] [Fintype F] {src dst : E → V} {src' dst' : F → W}
        {t w : ℕ} {P R : ℝ} (N : WidthNetwork src dst K) (M : WidthNetwork src' dst' K),
        (∀ e, N.width e ≤ w) → EnergyPath κ c t P N.energy R M.energy →
        (∑ e, (M.width e : ℝ)) ≤ (Fintype.card E * (w : ℝ) + C * P) / 2 ^ t := by
  obtain ⟨C, hC, bound⟩ := exists_path_sqrt_bound (c := c) hk
  refine ⟨C, hC, ?_⟩
  intro V E W F K _ _ src dst src' dst' t w P R N M widths path
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ t), mul_comm]
  exact (mul_le_mul_of_nonneg_left M.sum_width_le_sqrt_energy (by positivity)).trans
    ((bound path).trans (add_le_add_left (N.sqrt_energy_le widths) _))

end Cslib.Circuits.Frontier.Compressor
