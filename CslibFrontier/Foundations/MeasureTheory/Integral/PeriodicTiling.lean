/-
Copyright (c) 2026 Anthropic, PBC, Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anthropic, PBC, Abdulrahman Diaa
-/

module
-- upstream: candidate (Mathlib, periodic tiling over `(0, 1]^d`)

public import CslibFrontier.Init
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.Linarith

/-!
# Multi-dimensional `(0, 1]^d` periodic tiling integral

This file proves the `ℤ^d` periodization identity over the unit half-open hypercube `(0, 1]^d`:

`∫⁻ u in (0, 1]^d, ∑' k : Fin d → ℤ, G (fun j => k j + a j - u j) = ∫⁻ w : Fin d → ℝ, G w`.

It is used in the Extended-LWE uniform-secret reduction
(`CslibFrontier.Crypto.Computational.LWE.ExtendedLWE.UnifReduction`).
-/

public section

open MeasureTheory
open scoped ENNReal

namespace Cslib.ForMathlib.MeasureTheory

/-- Multi-dimensional torus tiling identity over `(0, 1]^ι`: summing translates `k + a - u`
for `k : ι → ℤ` over `u ∈ (0, 1]^ι` recovers the full integral over `ι → ℝ`. -/
theorem torus_tiling_pi {ι : Type*} [Fintype ι] (G : (ι → ℝ) → ENNReal) (hG : Measurable G)
    (a : ι → ℝ) :
    ∫⁻ u : ι → ℝ, (∑' k : ι → ℤ, G fun j => (k j : ℝ) + a j - u j)
        ∂(Measure.pi fun _ => volume.restrict (Set.Ioc (0 : ℝ) 1)) =
      ∫⁻ w : ι → ℝ, G w ∂volume := by
  let s : Set (ι → ℝ) := Set.univ.pi fun _ => Set.Ioc (0 : ℝ) 1
  let S (k : ι → ℤ) : Set (ι → ℝ) :=
    Set.univ.pi fun j => Set.Ico ((k j : ℝ) + a j - 1) ((k j : ℝ) + a j)
  have hs_eq : (Measure.pi fun _ : ι => volume.restrict (Set.Ioc (0 : ℝ) 1)) =
      (volume : Measure (ι → ℝ)).restrict s := by
    rw [MeasureTheory.volume_pi, ← Measure.restrict_pi_pi]
  have hS_meas (k : ι → ℤ) : MeasurableSet (S k) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hdisj : Pairwise (Function.onFun Disjoint S) := fun k₁ k₂ hne => by
    rw [Function.onFun, Set.disjoint_left]
    intro w hw₁ hw₂
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    have h1 := hw₁ j (Set.mem_univ j)
    have h2 := hw₂ j (Set.mem_univ j)
    have hk : (k₁ j : ℤ) + 1 ≤ k₂ j ∨ (k₂ j : ℤ) + 1 ≤ k₁ j := by omega
    rcases hk with hle | hle
    · have hle' : (k₁ j : ℝ) + 1 ≤ k₂ j := by simpa using (Int.cast_le (R := ℝ)).mpr hle
      linarith [h1.2, h2.1]
    · have hle' : (k₂ j : ℝ) + 1 ≤ k₁ j := by simpa using (Int.cast_le (R := ℝ)).mpr hle
      linarith [h2.2, h1.1]
  have huniv : (⋃ k : ι → ℤ, S k) = Set.univ := by
    ext w
    simp only [Set.mem_iUnion, Set.mem_univ, Set.mem_univ_pi, S, Set.mem_Ico, iff_true]
    refine ⟨fun j => ⌊w j - a j⌋ + 1, fun j => ?_⟩
    push_cast
    exact ⟨by linarith [Int.floor_le (w j - a j)], by linarith [Int.lt_floor_add_one (w j - a j)]⟩
  have htile (k : ι → ℤ) :
      ∫⁻ u : ι → ℝ, G (fun j => (k j : ℝ) + a j - u j) ∂((volume : Measure _).restrict s) =
        ∫⁻ w : ι → ℝ in S k, G w ∂volume := by
    let φ : (ι → ℝ) → (ι → ℝ) := fun u j => (k j : ℝ) + a j - u j
    have hmp : MeasurePreserving φ (volume : Measure (ι → ℝ)) volume := by
      have hneg : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
        ⟨measurable_neg, by
          simpa using Real.smul_map_volume_mul_left (show (-1 : ℝ) ≠ 0 by norm_num)⟩
      rw [MeasureTheory.volume_pi]
      refine measurePreserving_pi _ _ fun j => ?_
      rw [show HSub.hSub ((k j : ℝ) + a j) =
          (fun x : ℝ => (k j : ℝ) + a j + x) ∘ Neg.neg from
        funext fun x => sub_eq_add_neg _ _]
      exact (measurePreserving_add_left (volume : Measure ℝ) ((k j : ℝ) + a j)).comp hneg
    have hpre : φ ⁻¹' S k = s := by
      ext u
      simp only [φ, S, s, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Ico, Set.mem_Ioc]
      exact forall_congr' fun j => ⟨fun h => ⟨by linarith, by linarith⟩,
        fun h => ⟨by linarith, by linarith⟩⟩
    rw [← hmp.setLIntegral_comp_preimage (hS_meas k) hG, hpre]
  have hm (k : ι → ℤ) : Measurable fun u : ι → ℝ => G fun j => (k j : ℝ) + a j - u j :=
    hG.comp (measurable_pi_iff.mpr fun j => measurable_const.sub (measurable_pi_apply j))
  rw [hs_eq, lintegral_tsum fun k => (hm k).aemeasurable, tsum_congr htile,
    ← lintegral_iUnion hS_meas hdisj, huniv, Measure.restrict_univ]

end Cslib.ForMathlib.MeasureTheory
