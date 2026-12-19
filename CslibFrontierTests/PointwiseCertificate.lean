/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

import CslibFrontier.Foundations.Geometry.PointwiseCertificate

/-! Tests for the pointwise certificate: a tangent cone of the real line with the logarithm map
`y ↦ y - o`. -/

namespace CslibFrontierTests.PointwiseCertificate

open Cslib Cslib.CAT0 Cslib.Placement

/-- The real line as a Euclidean cone with tip `0` and dilations `z ↦ τ z`. -/
noncomputable def realCone : EuclideanCone ℝ where
  tip := 0
  dilate τ z := τ * z
  dist_dilate_sq τ _ x z := by
    simp only [pairing, Real.dist_eq, sq_abs]
    ring

-- The real line has a tangent cone at every point.
noncomputable example (o : ℝ) : Cslib.CAT0.TangentCone ℝ o where
  C := ℝ
  cone := realCone
  log y := y - o
  dist_tip_log y := by simp [realCone, Real.dist_eq]
  dist_log_le y y' := by simp [Real.dist_eq]
  centered {n} v hv w := by
    have h := hv (o + w)
    simp only [Real.dist_eq, sq_abs, one_mul, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one] at h
    have e (i : Fin n) : (o + w - v i) ^ 2 = (o - v i) ^ 2 + w ^ 2 + 2 * w * (o - v i) := by ring
    simp only [e, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, ← Finset.mul_sum] at h
    have p (i : Fin n) : pairing realCone.tip w (((fun y => y - o) ∘ v) i) = -(w * (o - v i)) := by
      simp only [pairing, realCone, Function.comp, Real.dist_eq, sq_abs]
      ring
    simp only [p, Finset.sum_neg_distrib, ← Finset.mul_sum]
    nlinarith

end CslibFrontierTests.PointwiseCertificate
