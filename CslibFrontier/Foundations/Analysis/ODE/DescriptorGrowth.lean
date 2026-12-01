/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate (Mathlib, with `Mathlib/Analysis/ODE/Descriptor.lean`)

public import CslibFrontier.Foundations.Analysis.ODE.Descriptor

/-!
# Growth of a descriptor system from its reduced ODE

The counterpart of `DescriptorSystem.IndexOneDecoupling.isExponentiallyStableAt` for lower
bounds: if the reduced ODE `ẋ = A x` of an index-one decoupling has a solution from `x₀` that
grows at least like `C exp (ε t)`, then the descriptor system has a solution with zero input
whose differential state relative to an equilibrium `z₀` starts at `x₀`, and every such solution
stays away from `z₀` at least like `C' exp (ε t)` in the Euclidean norm of all unknowns. The
argument is the reconstruction of the decoupling: `x t = Q₁' (z t - z₀)` solves `ẋ = A x`, so
`x t = exp (t A) x₀`, and `‖x t‖ ≤ ‖Q₁'‖ ‖z t - z₀‖`.

## Main results

* `DescriptorSystem.IndexOneDecoupling.exists_mul_exp_le_norm`.
-/

public section

open Set Matrix

namespace DescriptorSystem.IndexOneDecoupling

variable {ι m κ ρ : Type*} [Fintype ι] [Fintype m] [Fintype κ] [Fintype ρ] [DecidableEq ι]
  [DecidableEq κ] [DecidableEq ρ] {S : DescriptorSystem ι m} (D : S.IndexOneDecoupling κ ρ)

/-- **Growth of the descriptor system from the reduced ODE.** Let `z₀` be an equilibrium and let
the solution `exp (t A) x₀` of `ẋ = A x` from `x₀` satisfy `C exp (ε t) ≤ ‖exp (t A) x₀‖` for
`t ≥ 0`, with `C > 0`. Then some solution of `S` with zero input on `[0, ∞)` has the differential
state `Q₁' (z 0 - z₀) = x₀`, and every such solution satisfies `C' exp (ε t) ≤ ‖z t - z₀‖` for
`t ≥ 0`, in the Euclidean norm, with `C' > 0` (`C` divided by the norm of `Q₁'` plus one). -/
theorem exists_mul_exp_le_norm {z₀ : ι → ℝ} (hz₀ : S.IsEquilibrium z₀) {x₀ : κ → ℝ} {C ε : ℝ}
    (hC : 0 < C)
    (hx : ∀ t ≥ 0, C * Real.exp (ε * t) ≤ ‖WithLp.toLp 2 (NormedSpace.exp (t • D.A) *ᵥ x₀)‖) :
    (∃ z, S.IsSolutionOn 0 z (Ici 0) ∧ D.Q₁' *ᵥ (z 0 - z₀) = x₀) ∧
      ∃ C' : ℝ, 0 < C' ∧ ∀ z, S.IsSolutionOn 0 z (Ici 0) → D.Q₁' *ᵥ (z 0 - z₀) = x₀ →
        ∀ t ≥ 0, C' * Real.exp (ε * t) ≤ ‖WithLp.toLp 2 (z t - z₀)‖ := by
  refine ⟨?_, ?_⟩
  · obtain ⟨z, hz, h0⟩ := (D.exists_isSolutionOn_Ici_iff (u := 0) continuousOn_const
      (D.reconstruct (x₀ + D.Q₁' *ᵥ z₀) 0)).2
      (by rw [Q₁'_mulVec_reconstruct]; rfl)
    exact ⟨z, hz, by rw [h0, mulVec_sub, Q₁'_mulVec_reconstruct, add_sub_cancel_right]⟩
  · let L := (toEuclideanLin (𝕜 := ℝ) (m := κ) (n := ι)).trans LinearMap.toContinuousLinearMap
      D.Q₁'
    refine ⟨C / (‖L‖ + 1), by positivity, fun z hz h0 t ht => ?_⟩
    obtain ⟨-, hxs⟩ := (D.isSolutionOn_iff_realization (0 : Matrix Unit ι ℝ) hz₀
      (uniqueDiffOn_Ici 0)).1 hz
    have hd : ∀ τ ∈ Ici (0 : ℝ), HasDerivWithinAt (fun τ => D.Q₁' *ᵥ (z τ - z₀))
        (D.A *ᵥ (D.Q₁' *ᵥ (z τ - z₀))) (Ici 0) τ := fun τ hτ => by
      simpa [realization, LTISystem.IsSolutionOn] using hxs τ hτ
    have hxt := Matrix.eq_exp_smul_mulVec_of_hasDerivWithinAt hd ht
    rw [h0] at hxt
    have hL : ‖WithLp.toLp 2 (D.Q₁' *ᵥ (z t - z₀))‖ ≤ ‖L‖ * ‖WithLp.toLp 2 (z t - z₀)‖ :=
      L.le_opNorm (WithLp.toLp 2 (z t - z₀))
    rw [hxt] at hL
    have h := (hx t ht).trans hL
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg L, norm_nonneg (WithLp.toLp 2 (z t - z₀))]

end DescriptorSystem.IndexOneDecoupling
