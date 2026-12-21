/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.SubspaceExpr.SupplierValue
public import Mathlib.Analysis.Normed.Module.Basic

/-!
# Affine supplier sites

`Cslib.SubspaceExpr.SiteCone.affine` equips a real normed space with the dilation and
interpolation used for both Euclidean spectral prices and tangent prices.
-/

public section

namespace Cslib.SubspaceExpr.SiteCone

/-- Scalar multiplication and affine interpolation with the origin as tip. -/
@[expose] def affine (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E] : SiteCone E where
  tip := 0
  dil c x := c • x
  dil_one x := one_smul ℝ x
  dil_zero x := zero_smul ℝ x
  dil_mul c c' x := smul_smul c c' x
  continuous_dil x := continuous_id.smul continuous_const
  geo x y t := (1 - t) • x + t • y
  geo_self x t := by rw [← add_smul, sub_add_cancel, one_smul]
  geo_tip y t := by simp

end Cslib.SubspaceExpr.SiteCone
