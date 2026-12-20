/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.CAT0.Cone
public import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Binary Euclidean products of CAT(0) spaces

The squared distance in the binary Euclidean product is the sum of the coordinate
squared distances, so the coordinate midpoints satisfy the midpoint inequality. The product
is complete when both factors are complete.

## Main definitions

* `Cslib.CAT0.EuclideanCone.withHilbert` extends a cone by real inner product coordinates.

## Main results

* `Cslib.ForMathlib.WithLp.prod_dist_sq_eq_add`: squared distances in the binary Euclidean product
  add.
* `Cslib.CompleteCAT0Space.prodLp`: the binary Euclidean product of two complete CAT(0)
  spaces is complete CAT(0).
-/

public section

/-- Squared distances add in the binary Euclidean product. -/
theorem Cslib.ForMathlib.WithLp.prod_dist_sq_eq_add {Y Z : Type*} [Dist Y] [Dist Z]
    (a b : WithLp 2 (Y × Z)) :
    dist a b ^ 2 = dist a.fst b.fst ^ 2 + dist a.snd b.snd ^ 2 := by
  rw [WithLp.prod_dist_eq_add (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

namespace Cslib

open Cslib.ForMathlib.WithLp (prod_dist_sq_eq_add)

/-- The binary Euclidean product of two complete CAT(0) spaces is complete CAT(0). -/
instance CompleteCAT0Space.prodLp {Y Z : Type*} [MetricSpace Y] [MetricSpace Z]
    [CompleteCAT0Space Y] [CompleteCAT0Space Z] : CompleteCAT0Space (WithLp 2 (Y × Z)) where
  exists_mid x v := by
    refine ⟨WithLp.toLp 2 (CAT0.mid x.fst v.fst, CAT0.mid x.snd v.snd), fun z => ?_⟩
    simp only [prod_dist_sq_eq_add, WithLp.toLp_fst, WithLp.toLp_snd]
    linarith [CAT0.dist_mid_sq_le x.fst v.fst z.fst, CAT0.dist_mid_sq_le x.snd v.snd z.snd]

namespace CAT0.EuclideanCone

variable {Y : Type*} [PseudoMetricSpace Y] (C : EuclideanCone Y)

/-- Adjoining real Hilbert coordinates preserves the Euclidean cone distance law. -/
@[expose] noncomputable def withHilbert (H : Type*) [SeminormedAddCommGroup H]
    [InnerProductSpace ℝ H] :
    EuclideanCone (WithLp 2 (Y × H)) where
  tip := WithLp.toLp 2 (C.tip, 0)
  dilate t x := WithLp.toLp 2 (C.dilate t x.fst, t • x.snd)
  dist_dilate_sq t ht x y := by
    simp only [pairing, prod_dist_sq_eq_add, WithLp.toLp_fst, WithLp.toLp_snd,
      C.dist_dilate_sq t ht, dist_zero_left]
    rw [dist_eq_norm x.snd, dist_eq_norm x.snd, norm_sub_sq_real, norm_sub_sq_real,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
    ring

end CAT0.EuclideanCone

end Cslib
