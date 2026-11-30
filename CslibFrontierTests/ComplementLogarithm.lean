/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

import CslibFrontier.Foundations.Geometry.ComplementLogarithm
import Mathlib.Topology.Order.IntermediateValue

/-! The logarithm criterion distinguishes the inside and outside of the unit circle. -/

open Metric Set

example : ¬∃ g : C(↥(sphere (0 : ℂ) 1), ℂ),
    ∀ z, Complex.exp (g z) = (z : ℂ) / ((z : ℂ) - 2) := by
  let A := sphere (0 : ℂ) 1
  have ha : (0 : ℂ) ∉ A := by simp [A]
  have hb : (2 : ℂ) ∉ A := by norm_num [A, mem_sphere, dist_zero_right]
  intro hg
  have hjoin := (Cslib.joinedIn_compl_iff_exists_log_ratio (isCompact_sphere (0 : ℂ) 1) ha hb).mpr
    (by simpa only [sub_zero] using hg)
  let p := hjoin.somePath
  have hnorm : Continuous (fun t : ℝ => ‖p.extend t‖) := p.continuous_extend.norm
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one hnorm.continuousOn
    (show (1 : ℝ) ∈ Icc ‖p.extend 0‖ ‖p.extend 1‖ by norm_num)
  have hmem := hjoin.somePath_mem ⟨t, ht⟩
  apply hmem
  exact mem_sphere_zero_iff_norm.mpr (by simpa only [p.extend_apply ht] using he)
