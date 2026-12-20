/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Foundations.Geometry.SegmentWidth
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex

/-! # The diagonal rate of points in a ball

The normalization of the mean width: a unit segment, in any dimension, has mean width `1`, so the
patch formula gives a two-point set the length of the segment between its points. The
hypotheses `Cslib.DiagonalRate.Axioms` are witnessed non-vacuously on `ℝ` by the diameter
`δ A = max A - min A`, with concrete checks for positivity (`δ {0, 1} = 1`), strict monotonicity,
submodularity on intersecting non-nested sets `{0, 1}` and `{1, 2}`, and the Euclidean patch
formula on a unit segment.
-/

set_option linter.privateModule false

namespace CslibFrontierTests.DiagonalRate

open Cslib.DiagonalRate Real Finset

example {k : ℕ} (u : EuclideanSpace ℝ (Fin k)) (hu : ‖u‖ = 1) : meanWidth {0, u} = 1 := by
  rw [meanWidth_pair, dist_zero_left, hu]

private noncomputable def diam (A : Finset ℝ) : ℝ :=
  if h : A.Nonempty then A.sup' h id - A.inf' h id else 0

private theorem diam_of_nonempty {A : Finset ℝ} (hA : A.Nonempty) :
    diam A = A.sup' hA id - A.inf' hA id :=
  dite_eq_left hA

private theorem diam_mono {S T : Finset ℝ} (hS : S.Nonempty) (hST : S ⊆ T) :
    diam S ≤ diam T := by
  have hT : T.Nonempty := hS.mono hST
  rw [diam_of_nonempty hS, diam_of_nonempty hT]
  have hsup : S.sup' hS id ≤ T.sup' hT id :=
    sup'_le hS id fun x hx => le_sup' (f := id) (hST hx)
  have hinf : T.inf' hT id ≤ S.inf' hS id :=
    le_inf' hS id fun x hx => inf'_le (f := id) (hST hx)
  linarith

private theorem diam_submod {S T : Finset ℝ} (hST : (S ∩ T).Nonempty) :
    diam (S ∪ T) + diam (S ∩ T) ≤ diam S + diam T := by
  have hS : S.Nonempty := hST.mono inter_subset_left
  have hT : T.Nonempty := hST.mono inter_subset_right
  have hU : (S ∪ T).Nonempty := hS.mono subset_union_left
  rw [diam_of_nonempty hU, diam_of_nonempty hST, diam_of_nonempty hS, diam_of_nonempty hT,
    sup'_union hS hT, inf'_union hS hT]
  have hsupI : (S ∩ T).sup' hST id ≤ min (S.sup' hS id) (T.sup' hT id) :=
    le_min (sup'_le hST id fun x hx => le_sup' (f := id) (inter_subset_left hx))
      (sup'_le hST id fun x hx => le_sup' (f := id) (inter_subset_right hx))
  have hinfI : max (S.inf' hS id) (T.inf' hT id) ≤ (S ∩ T).inf' hST id :=
    max_le (le_inf' hST id fun x hx => inf'_le (f := id) (inter_subset_left hx))
      (le_inf' hST id fun x hx => inf'_le (f := id) (inter_subset_right hx))
  linarith [max_add_min (S.sup' hS id) (T.sup' hT id), max_add_min (S.inf' hS id) (T.inf' hT id)]

private theorem diam_patch (k : ℕ) (C : Set (EuclideanSpace ℝ (Fin k)))
    (e : EuclideanSpace ℝ (Fin k) → ℝ) (he : ∀ x ∈ C, ∀ y ∈ C, dist (e x) (e y) = dist x y)
    (V : Finset (EuclideanSpace ℝ (Fin k))) (hV : V.Nonempty) (hVC : ↑V ⊆ C) :
    diam (V.image e) = meanWidth V := by
  have hVe : (V.image e).Nonempty := hV.image e
  obtain ⟨ya, hya, hinf⟩ := exists_mem_eq_inf' hVe id
  obtain ⟨yb, hyb, hsup⟩ := exists_mem_eq_sup' hVe id
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hya
  obtain ⟨b, hb, rfl⟩ := mem_image.1 hyb
  have hbounds (v : EuclideanSpace ℝ (Fin k)) (hv : v ∈ V) : e a ≤ e v ∧ e v ≤ e b :=
    ⟨by simpa [hinf] using inf'_le (f := id) (mem_image_of_mem e hv),
      by simpa [hsup] using le_sup' (f := id) (mem_image_of_mem e hv)⟩
  have hsegment : (V : Set _) ⊆ segment ℝ a b := by
    intro x hx
    obtain ⟨hl, hr⟩ := hbounds x hx
    rw [mem_segment_iff_wbtw, ← dist_add_dist_eq_iff, ← he a (hVC ha) x (hVC hx),
      ← he x (hVC hx) b (hVC hb), ← he a (hVC ha) b (hVC hb),
      Real.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hl),
      abs_of_nonpos (sub_nonpos.mpr hr), abs_of_nonpos (sub_nonpos.mpr (hl.trans hr))]
    ring
  rw [meanWidth_eq_dist_of_subset_segment ha hb hsegment, dist_comm, ← he b (hVC hb) a (hVC ha),
    Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hbounds b hb).1), diam_of_nonempty hVe,
    hsup, hinf]
  rfl

-- Non-vacuous witness of `Axioms` on `ℝ`: the diameter `δ A = max A - min A`.
private theorem diam_axioms : Axioms (X := ℝ) diam where
  mono _ _ hS hST := diam_mono hS hST
  submod _ _ hST := diam_submod hST
  patch k C _ e he V hV hVC := diam_patch k C e he V hV hVC

example :
    diam {0, 1} = 1 ∧
      0 < diam {0, 1} ∧
      diam {1, 2} = 1 ∧
      diam {0, 1} ≤ diam {0, 1, 2} ∧
      diam {0, 1} < diam {0, 1, 2} ∧
      diam ({0, 1} ∪ {1, 2}) + diam ({0, 1} ∩ {1, 2}) ≤ diam {0, 1} + diam {1, 2} ∧
      diam (({0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} :
        Finset (EuclideanSpace ℝ (Fin 1))).image fun x => x 0) =
        meanWidth ({0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} :
          Finset (EuclideanSpace ℝ (Fin 1))) := by
  have h01 : diam {0, 1} = 1 := by
    rw [diam_of_nonempty (by simp)]
    norm_num [sup'_insert, inf'_insert]
  have h12 : diam {1, 2} = 1 := by
    rw [diam_of_nonempty (by simp)]
    norm_num [sup'_insert, inf'_insert]
  have h012 : diam {0, 1, 2} = 2 := by
    rw [diam_of_nonempty (by simp)]
    norm_num [sup'_insert, inf'_insert]
  have hmono := diam_axioms.mono (S := ({0, 1} : Finset ℝ)) (T := {0, 1, 2}) (by simp) (by simp)
  have hsub := diam_axioms.submod (S := ({0, 1} : Finset ℝ)) (T := {1, 2}) ⟨1, by simp⟩
  have hpatch := diam_axioms.patch 1 Set.univ convex_univ
    (fun x : EuclideanSpace ℝ (Fin 1) => x 0)
    (fun x _ y _ => by simp [EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs])
    ({0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ)} : Finset (EuclideanSpace ℝ (Fin 1)))
    (by simp) (Set.subset_univ _)
  exact ⟨h01, by linarith, h12, hmono, by linarith, hsub, hpatch⟩

end CslibFrontierTests.DiagonalRate
