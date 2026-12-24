/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Probability.StatisticalDistance.BoxSmudging

import CslibFrontier.Probability.PMF.Pointwise

/-!
# Polynomial Noise Smudging (Flooding) over `Negacyclic ℤ d`

Formalizes `d`-dimensional negacyclic polynomial noise smudging (`polyUniformPMF`) as a thin
wrapper over the shared uniform box sampler `Cslib.Probability.sampleBox`:

* `polyUniformPMF d B`: `(ProbComp.eval (sampleBox (Fin d) B)).map Negacyclic.ofCoeffs`.
* `polyUniformPMF_apply`, `mem_support_polyUniformPMF`: uniform mass on `[-B, B]^d` and support
  characterization `∀ i, |p.coeffs i| ≤ B` transported from `mem_support_eval_sampleBox_iff`.
* `polySmudging_closeTo`, `polySmudging_sub_closeTo`: shifting `polyUniformPMF d B_sm` by `± e`
  with `‖e‖_∞ ≤ B_e` incurs statistical distance `≤ ((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1)`.

## References

Background reference for noise smudging in threshold FHE (primary article PDF not locally
inspected for internal section or theorem locators):

* [G. Asharov, A. Jain, A. López-Alt, E. Tromer, V. Vaikuntanathan, and D. Wichs, *Multiparty
  Computation with Low Communication, Computation and Interaction via Threshold
  FHE*][AsharovJainLopezAltTromerVaikuntanathanWichs2012], EUROCRYPT 2012.
-/

public section

namespace Cslib.Crypto.RLWE.ThresholdFHE

open Cslib Cslib.Crypto.RLWE Cslib.Probability Cslib.Probability.PMF
open scoped ENNReal NNReal Cslib.Probability.PMF

/-- Uniform distribution on the integer polynomial box `[-B, B]^d ⊆ Negacyclic ℤ d`, wrapping
`Cslib.Probability.sampleBox (Fin d) B`. -/
@[expose] noncomputable def polyUniformPMF (d B : ℕ) : PMF (Negacyclic ℤ d) :=
  (ProbComp.eval (sampleBox (Fin d) B)).map Negacyclic.ofCoeffs

/-- Explicit pointwise probability mass of `polyUniformPMF d B`: uniform over `[-B, B]^d`. -/
theorem polyUniformPMF_apply (d B : ℕ) (p : Negacyclic ℤ d) :
    polyUniformPMF d B p =
      if ∀ i : Fin d, |p.coeffs i| ≤ (B : ℤ) then (((2 * B + 1 : ℕ) ^ d : ℕ) : ℝ≥0∞)⁻¹ else 0 := by
  rw [polyUniformPMF, PMF.map_apply_eq_of_unique _ (a₀ := p.coeffs) rfl
      (fun _ _ h => congrArg Negacyclic.coeffs h),
    eval_sampleBox_apply, Fintype.card_fin]
  split_ifs <;> rfl

/-- Support characterization of `polyUniformPMF d B`: `p ∈ supp ↔ ∀ i, |p.coeffs i| ≤ B`,
transported from `mem_support_eval_sampleBox_iff` along `Negacyclic.ofCoeffs`. -/
theorem mem_support_polyUniformPMF (d B : ℕ) (p : Negacyclic ℤ d) :
    p ∈ (polyUniformPMF d B).support ↔ ∀ i : Fin d, |p.coeffs i| ≤ (B : ℤ) := by
  simp only [polyUniformPMF, _root_.PMF.mem_support_map_iff, mem_support_eval_sampleBox_iff]
  exact ⟨fun ⟨v, hv, hp⟩ i => hp ▸ hv i, fun hp => ⟨p.coeffs, hp, Negacyclic.ofCoeffs_coeffs p⟩⟩

/-- Polynomial smudging (`CloseTo`): for any `e : Negacyclic ℤ d` with `‖e‖_∞ ≤ B_e`,
shifting `polyUniformPMF d B_sm` by `+ e` incurs statistical distance at most
`((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1)`. -/
theorem polySmudging_closeTo {d B_e B_sm : ℕ} (e : Negacyclic ℤ d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ)) :
    CloseTo (polyUniformPMF d B_sm) ((polyUniformPMF d B_sm).map (· + e))
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  have h := (smudging_closeTo B_sm e.coeffs (T := B_e) fun i => by
      have := abs_le.mp (he i)
      omega).symm.map
    Negacyclic.ofCoeffs
  have hrhs : ((ProbComp.eval (sampleBox (Fin d) B_sm)).map (· + e.coeffs)).map
      Negacyclic.ofCoeffs = (polyUniformPMF d B_sm).map (· + e) := by
    rw [polyUniformPMF, _root_.PMF.map_comp, _root_.PMF.map_comp]
    rfl
  rwa [hrhs, Fintype.card_fin] at h

/-- Polynomial smudging with subtraction (`CloseTo`): shifting `polyUniformPMF d B_sm` by `- e`
has the same statistical distance bound `((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1)`. -/
theorem polySmudging_sub_closeTo {d B_e B_sm : ℕ} (e : Negacyclic ℤ d)
    (he : ∀ i : Fin d, |e.coeffs i| ≤ (B_e : ℤ)) :
    CloseTo (polyUniformPMF d B_sm) ((polyUniformPMF d B_sm).map (· - e))
      ((((d * B_e : ℕ) : ℝ≥0) / (2 * B_sm + 1 : ℝ≥0) : ℝ≥0)) := by
  have hneg : ∀ i : Fin d, |(-e).coeffs i| ≤ (B_e : ℤ) := fun i => by
    simpa [Negacyclic.coeffs_neg, abs_neg] using he i
  have hsub : (fun x : Negacyclic ℤ d => x - e) = (fun x => x + (-e)) :=
    funext fun x => sub_eq_add_neg x e
  rw [hsub]
  exact polySmudging_closeTo (-e) hneg

end Cslib.Crypto.RLWE.ThresholdFHE
