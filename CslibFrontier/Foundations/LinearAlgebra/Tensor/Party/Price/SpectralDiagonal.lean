/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

import CslibFrontier.Foundations.Geometry.CAT0.ProdLp
public import CslibFrontier.Foundations.Geometry.DiagonalCoordinates
public import CslibFrontier.Foundations.Geometry.DiagonalRate
import CslibFrontier.Tactic.LinarithCast
public import CslibFrontier.Foundations.LinearAlgebra.Tensor.Party.Price.Exact
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The diagonal price of the lifted star placements

This conditional step toward [OpenAI2026HamiltonianPermanent, Lemma 2.2] assumes
`DiagonalRate.Axioms S.delta`. Monotonicity (`Cslib.PartyTensor.SpectralSpace.delta_mono`) holds
in every spectral space. Over an infinite field, so does submodularity
(`Cslib.PartyTensor.SpectralSpace.delta_submod_of_infinite`), and
`Cslib.PartyTensor.SpectralSpace.diagonalAxioms_of_patch` reduces the assumption to the Euclidean
patch law. The patch law, submodularity over a finite field and the sharper Gaussian constant
remain open under #8623.

On the actual finite row placement, the rate of the spectral price system is the
diagonal rate of the occupied sites. The product ball estimate on a complete CAT(0)
space with spare Hilbert coordinates bounds it by `5 √(log d)` from the copying and
Euclidean patch laws.

## Main definitions

`zeroLift` places a site at the origin of the spare Hilbert coordinates.

## Main results

`dist_zeroLift` shows that `zeroLift` preserves distances, and `isBarycenter_zeroLift` gives
the barycenter law.
`rate_zeroLift_le_of_axioms` assumes `DiagonalRate.Axioms` for the lifted space.

## References

* [OpenAI, *Circuit Lower Bounds for Hamiltonian Cycle and the Permanent*,
  Lemma 2.2][OpenAI2026HamiltonianPermanent]
-/

public section

namespace Cslib.PartyTensor.SpectralSpace

open Finset Cslib.DiagonalRate
open Cslib.ForMathlib.WithLp (prod_dist_sq_eq_add)

variable {K : Type*} [Field K] {Y : Type*}

/-- Place a site at zero in the spare Hilbert coordinates. -/
@[expose] noncomputable def zeroLift (a : Y) : WithLp 2 (Y × SpareHilbert) :=
  WithLp.toLp 2 (a, 0)

/-- Placing the spare coordinates at zero preserves distances. -/
@[simp] theorem dist_zeroLift [PseudoMetricSpace Y] (a b : Y) :
    dist (zeroLift a) (zeroLift b) = dist a b := by
  rw [zeroLift, zeroLift, WithLp.prod_dist_eq_add (by norm_num)]
  simpa [Real.sqrt_eq_rpow, one_div] using Real.sqrt_sq (@dist_nonneg Y _ a b)

variable [MetricSpace Y]

/-- Adding zero Hilbert coordinates preserves the variance inequality for a barycenter. -/
theorem isBarycenter_zeroLift {ι : Type*} [Fintype ι] {w : ι → ℝ} {u : ι → Y} {o : Y}
    (hu : CAT0.IsBarycenter w u o) : CAT0.IsBarycenter w (zeroLift ∘ u) (zeroLift o) := by
  intro z
  simp only [Function.comp_apply, prod_dist_sq_eq_add, zeroLift, dist_self,
    WithLp.toLp_fst, WithLp.toLp_snd, zero_pow (by decide : 2 ≠ 0), add_zero, mul_add,
    sum_add_distrib, ← sum_mul]
  linarith [hu z.fst]

variable [DecidableEq (WithLp 2 (Y × SpareHilbert))]

/-- Assuming the lifted spectral rate satisfies the diagonal rate axioms, a nonempty
unit star has scale at most five times the square root of the logarithm of the label
count. This conditional step assumes the axioms; of these, the patch law (and submodularity over a
finite field) remains open under #8623. -/
theorem rate_zeroLift_le_of_axioms [CompleteCAT0Space Y]
    (S : SpectralSpace K (WithLp 2 (Y × SpareHilbert)))
    (hδ : DiagonalRate.Axioms S.delta)
    {d : ℕ} (hd₁ : 1 ≤ d) (u : Fin d → Y) (o : Y) (hu : ∀ i, dist (u i) o ≤ 1) :
    S.toPricedSpace.scale (zeroLift ∘ u) ≤ 5 * √(Real.log d) := by
  classical
  by_cases hd : 3 ≤ d
  swap
  · change S.delta (univ.image (zeroLift ∘ u)) ≤ _
    match d with
    | 0 => omega
    | 1 => simp [Finset.univ_unique, S.delta_singleton]
    | 2 =>
      have he : (univ : Finset (Fin 2)) = {0, 1} := by decide
      rw [he, image_insert, image_singleton, S.delta_pair, Function.comp_apply,
        Function.comp_apply, dist_zeroLift]
      have hlog : (1 / 2 : ℝ) ≤ √(Real.log 2) :=
        (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.log_two_gt_d9])
      cast_linarith [hu 0, hu 1, dist_triangle_right (u 0) (u 1) o]
    | _ + 3 => omega
  let A := univ.image u
  have hA : A.Nonempty := ⟨u ⟨0, by omega⟩, mem_image_of_mem _ (mem_univ _)⟩
  have hc : A.card ≤ d := by simpa [A] using card_image_le (s := (univ : Finset (Fin d))) (f := u)
  have hr : ∀ a ∈ A, dist o a ≤ 1 := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    simpa only [dist_comm o] using hu i
  have h := hδ.le_of_dist_le exists_euclidean_spare exists_arclength hr (card_pos.mpr hA)
  change S.delta (univ.image (zeroLift ∘ u)) ≤ _
  rw [← image_image]
  have hlog : Real.log A.card ≤ Real.log d :=
    Real.log_le_log (by exact_mod_cast card_pos.mpr hA) (by exact_mod_cast hc)
  have hs : 1 ≤ √(Real.log d) := Real.one_le_sqrt.mpr <| le_trans
    (le_of_lt (by linarith [Real.log_three_gt_d9] : 1 < Real.log 3))
    (Real.log_le_log (by norm_num) (by exact_mod_cast hd))
  have hpi : √Real.pi ≤ 2 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  simp only [one_mul] at h
  refine h.trans ?_
  rw [Real.sqrt_mul Real.pi_pos.le]
  have hle := mul_le_mul hpi (Real.sqrt_le_sqrt hlog) (Real.sqrt_nonneg _)
    (by norm_num : (0 : ℝ) ≤ 2)
  linarith

end Cslib.PartyTensor.SpectralSpace
