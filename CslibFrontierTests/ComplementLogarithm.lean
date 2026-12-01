/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Normed.Module.Basic

/-! The logarithm criterion distinguishes the inside and outside of the unit circle. -/

open Metric Set

private theorem not_joinedIn_unitCircle_compl :
    ¬ JoinedIn (sphere (0 : ℂ) 1)ᶜ 0 2 := by
  intro hjoin
  let p := hjoin.somePath
  have hnorm : Continuous (fun t : ℝ => ‖p.extend t‖) := p.continuous_extend.norm
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hnorm.continuousOn
    (show (1 : ℝ) ∈ Icc ‖p.extend 0‖ ‖p.extend 1‖ by norm_num)
  have hmem := hjoin.somePath_mem ⟨t, ht⟩
  apply hmem
  exact mem_sphere_zero_iff_norm.mpr (by simpa only [p.extend_apply ht] using he)

example : ¬∃ g : C(↥(sphere (0 : ℂ) 1), ℂ),
    ∀ z, Complex.exp (g z) = (z : ℂ) / ((z : ℂ) - 2) := by
  have ha : (0 : ℂ) ∉ sphere (0 : ℂ) 1 := by simp
  have hb : (2 : ℂ) ∉ sphere (0 : ℂ) 1 := by norm_num [mem_sphere, dist_zero_right]
  intro hg
  exact not_joinedIn_unitCircle_compl
    ((Cslib.joinedIn_compl_iff_exists_log_ratio (isCompact_sphere (0 : ℂ) 1) ha hb).mpr
      (by simpa only [sub_zero] using hg))

-- Translating the unit circle preserves the separation of 0 and 2 and
-- transfers a join of 2 and 3 confined to the radius-four ball.
example (c : ℂ) (hc : ‖c‖ < 1) :
    let B := (fun z : ℂ => z + c) '' sphere (0 : ℂ) 1
    (¬ JoinedIn Bᶜ 0 2) ∧ JoinedIn (ball (0 : ℂ) 4 \ B) 2 3 := by
  dsimp only
  let A := sphere (0 : ℂ) 1
  let E := (Homeomorph.addRight c).isEmbedding.homeomorphImage A
  let F : C(unitInterval × ↥A, ℂ) :=
    ⟨fun p => (p.2 : ℂ) + (p.1 : ℝ) • c, by fun_prop⟩
  have hshift (t : unitInterval) : ‖(t : ℝ) • c‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (norm_nonneg c) t.property.2).trans_lt hc
  have ha (p : unitInterval × ↥A) : F p ≠ 0 := by
    intro h
    have hz : ‖(p.2 : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.property
    have he : (p.2 : ℂ) = -((p.1 : ℝ) • c) := eq_neg_of_add_eq_zero_left h
    rw [he, norm_neg] at hz
    exact (hshift p.1).ne hz
  have hF (p : unitInterval × ↥A) : ‖F p‖ < 2 := by
    have hz : ‖(p.2 : ℂ)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.property
    have hlt := (norm_add_le (p.2 : ℂ) ((p.1 : ℝ) • c)).trans_lt
      (add_lt_add_of_le_of_lt hz.le (hshift p.1))
    exact hlt.trans_le (by norm_num)
  have hfar {x : ℂ} (hx : 2 ≤ ‖x‖) (p : unitInterval × ↥A) : F p ≠ x := by
    have hlt := hF p
    exact fun he => (he ▸ hlt).not_ge hx
  have h0 (z : ↥A) : F (0, z) = z := by change (z : ℂ) + (0 : ℝ) • c = z; simp
  have h1 (z : ↥A) : F (1, z) = (E z).val := by
    change (z : ℂ) + (1 : ℝ) • c = (z : ℂ) + c
    rw [one_smul]
  refine ⟨fun h => not_joinedIn_unitCircle_compl
    ((Cslib.joinedIn_compl_iff_of_homotopy_homeomorph
      (isCompact_sphere (0 : ℂ) 1) E F h0 h1 ha (hfar (by norm_num))).mpr h), ?_⟩
  have hfixed (t : unitInterval) (z : ↥A) :
      F (t, z) = z ∨ z.val ∉ sphere (0 : ℂ) 4 ∧ F (t, z) ∉ sphere (0 : ℂ) 4 := by
    refine Or.inr ⟨fun hz => ?_, fun hz => ?_⟩
    · have h₁ := mem_sphere_zero_iff_norm.mp z.property
      have h₄ := mem_sphere_zero_iff_norm.mp hz
      linarith
    · have h₄ := mem_sphere_zero_iff_norm.mp hz
      linarith [hF (t, z)]
  have hbounded := Cslib.joinedIn_ball_sdiff_iff_of_homotopy_homeomorph
    (isCompact_sphere (0 : ℂ) 1) E F h0 h1 hfixed
    (show (2 : ℂ) ∈ ball 0 4 by norm_num [mem_ball, dist_zero_right])
    (show (3 : ℂ) ∈ ball 0 4 by norm_num [mem_ball, dist_zero_right])
    (hfar (by norm_num)) (hfar (by norm_num))
  let U := ball (0 : ℂ) 4 ∩ {z : ℂ | 2 ≤ z.re}
  have hU : Convex ℝ U :=
    (convex_ball _ _).inter ((convex_Ici (2 : ℝ)).linear_preimage Complex.reLm)
  have h2U : (2 : ℂ) ∈ U := by norm_num [U, mem_ball, dist_zero_right]
  have h3U : (3 : ℂ) ∈ U := by norm_num [U, mem_ball, dist_zero_right]
  apply hbounded.mp
  refine ((hU.isPathConnected ⟨2, h2U⟩).joinedIn _ h2U _ h3U).mono ?_
  intro z hz
  refine ⟨hz.1, fun hmem => ?_⟩
  have hre : 2 ≤ z.re := hz.2
  have hnorm := mem_sphere_zero_iff_norm.mp hmem
  linarith [Complex.re_le_norm z]
