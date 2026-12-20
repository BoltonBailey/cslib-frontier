/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.LocalSplitOrder
public import CslibFrontier.Foundations.Geometry.Polygonal.RayParity
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Order.LeftRight

/-!
# Angular prefix colors at the endpoints of a segment arrangement

An endpoint color adds the clockwise-side angular prefix to the horizontal-ray parity
at the center. Even incidence removes the dependence on the auxiliary horizontal cut.
The endpoints remain indexed separately throughout.
`rayGermColor_ends_add_eq_crossings` computes the sum of the two endpoint colors
as the segment label plus the parity of crossings with other selected segments.

Removing the observed segment leaves endpoint jumps unchanged at every interior height.
The straight-observation intersection law counts the remaining crossings between two
interior parameters. On an isolated segment that sum vanishes. Both orders of the cut
parameters are admitted, including coincident heights with remote listed endpoints.

The local crossing contribution of a segment departing from an observation center is
determined by the two height signs and their determinant. The observations use every
sufficiently small positive real parameter; no discretization of the plane is used.

Nondegenerate segments that meet in at most one open point have distinct outgoing rays
at each common endpoint. The proof retains the indexed occurrences and both segment ends.
-/

public section

namespace Cslib.Polygonal

open Set Filter
open scoped Topology

/-- A point on a nonhorizontal segment never counts that same segment as a crossing:
the horizontal ray excludes its base point. -/
theorem not_rayCrosses_lineMap {a b : ℂ} (hab : a.im ≠ b.im) (t : ℝ) :
    ¬RayCrosses a b (AffineMap.lineMap a b t) :=
  fun h => (ne_of_lt h.2.2) (lineMap_re_eq_horizontalIntercept hab t)

open Classical in
/-- Along the interior of an observed segment, the change in ray parity equals the
weighted crossings of the intervening portion with the other segments. Their listed
endpoints avoid the observed interior, and the two observation points avoid their
closed supports. The observed segment is omitted from the crossing sum. -/
theorem rayParity_lineMap_add_eq_sum_intersections_of_even {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool) (hheight : ∀ i, (a i).im ≠ (b i).im)
    (heven : ∀ p : ℂ, (∑ i, ((if a i = p then x i else 0) +
      (if b i = p then x i else 0))) = false)
    (i : ι)
    (hnodes : ∀ j, j ≠ i → x j = true → ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      AffineMap.lineMap (a i) (b i) u ≠ a j ∧ AffineMap.lineMap (a i) (b i) u ≠ b j)
    {s t : ℝ} (hs : s ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1) (hst : s ≠ t)
    (hsAvoid : ∀ j, j ≠ i → x j = true →
      AffineMap.lineMap (a i) (b i) s ∉ segment ℝ (a j) (b j))
    (htAvoid : ∀ j, j ≠ i → x j = true →
      AffineMap.lineMap (a i) (b i) t ∉ segment ℝ (a j) (b j)) :
    rayParity a b x (AffineMap.lineMap (a i) (b i) t) +
        rayParity a b x (AffineMap.lineMap (a i) (b i) s) =
      ∑ j, (if j = i then 0 else x j) * decide
        ((openSegment ℝ (a j) (b j) ∩
          openSegment ℝ (AffineMap.lineMap (a i) (b i) s)
            (AffineMap.lineMap (a i) (b i) t)).Nonempty) := by
  classical
  let point (u : ℝ) := AffineMap.lineMap (a i) (b i) u
  let y (j : ι) : Bool := if j = i then 0 else x j
  have hremove (u : ℝ) : rayParity a b x (point u) = rayParity a b y (point u) :=
    Finset.sum_congr rfl fun j _ => by
      by_cases hj : j = i <;> simp [point, y, hj, not_rayCrosses_lineMap (hheight i)]
  have hcut (z : ℂ) (hz : z ∈ segment ℝ (point s) (point t)) :
      ∃ u ∈ Set.Ioo (0 : ℝ) 1, point u = z :=
    let ⟨u, hu, huz⟩ := image_segment ℝ (AffineMap.lineMap (a i) (b i)) s t ▸ hz
    ⟨u, (convex_Ioo (0 : ℝ) 1).segment_subset hs ht hu, huz⟩
  have hother (j : ι) (hy : y j = true) : j ≠ i ∧ x j = true :=
    if hj : j = i then by simp [y, hj, Bool.zero_eq_false] at hy
    else ⟨hj, by simpa [y, hj] using hy⟩
  have hjump (z : ℂ) (hz : z ∈ segment ℝ (point s) (point t)) :
      (∑ j, y j * (decide ((a j).im = z.im ∧ z.re < (a j).re) +
        decide ((b j).im = z.im ∧ z.re < (b j).re))) = 0 := by
    obtain ⟨u, hu, rfl⟩ := hcut z hz
    have hdiff : (b i).im - (a i).im ≠ 0 := sub_ne_zero.mpr (hheight i).symm
    have ha : (a i).im ≠ (point u).im := fun h =>
      mul_ne_zero hu.1.ne' hdiff (by linarith [lineMap_im (a i) (b i) u])
    have hb : (b i).im ≠ (point u).im := fun h =>
      mul_ne_zero (sub_ne_zero.mpr hu.2.ne') hdiff (by linarith [lineMap_im (a i) (b i) u])
    rw [← sum_rayParity_endpoint_jumps_eq_zero a b x heven (point u)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = i
    · subst j
      simp only [ha, hb, false_and, decide_false, ← Bool.zero_eq_false, add_zero, mul_zero]
    · simp only [y, hj, ↓reduceIte]
  rw [hremove s, hremove t]
  exact rayParity_endpoints_add_eq_sum_intersections_of_endpoint_jumps_eq_zero a b y
    (point s) (point t) hheight
    (fun heq => hst <| mul_right_cancel₀ (sub_ne_zero.mpr (hheight i).symm)
      (by linarith [lineMap_im (a i) (b i) s, lineMap_im (a i) (b i) t]))
    (fun j hy => hsAvoid j (hother j hy).1 (hother j hy).2)
    (fun j hy => htAvoid j (hother j hy).1 (hother j hy).2)
    (fun j hy hz => let ⟨u, hu, huz⟩ := hcut _ hz
      (hnodes j (hother j hy).1 (hother j hy).2 u hu).1 huz)
    (fun j hy hz => let ⟨u, hu, huz⟩ := hcut _ hz
      (hnodes j (hother j hy).1 (hother j hy).2 u hu).2 huz)
    hjump

/-- Ray parity on the open interior of one segment is constant if no other listed
segment meets that interior. The segment itself is omitted by the strict base-point
convention. Endpoint jumps from other segments cancel even when their heights occur
inside the observed segment's height range. -/
theorem rayParity_lineMap_eq_of_even {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool) (hheight : ∀ i, (a i).im ≠ (b i).im)
    (heven : ∀ p : ℂ, (∑ i, ((if a i = p then x i else 0) +
      (if b i = p then x i else 0))) = false)
    (i : ι) (hisolated : ∀ j, j ≠ i → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      AffineMap.lineMap (a i) (b i) t ∉ segment ℝ (a j) (b j))
    {s t : ℝ} (hs : s ∈ Set.Ioo 0 1) (ht : t ∈ Set.Ioo 0 1) :
    rayParity a b x (AffineMap.lineMap (a i) (b i) s) =
      rayParity a b x (AffineMap.lineMap (a i) (b i) t) := by
  classical
  by_cases hst : s = t
  · simp [hst]
  have h := rayParity_lineMap_add_eq_sum_intersections_of_even a b x hheight heven i
    (fun j hj _ u hu => ⟨fun he => hisolated j hj u hu (he ▸ left_mem_segment ℝ (a j) (b j)),
      fun he => hisolated j hj u hu (he ▸ right_mem_segment ℝ (a j) (b j))⟩)
    hs ht hst (fun j hj _ => hisolated j hj s hs) (fun j hj _ => hisolated j hj t ht)
  have hzero : (∑ j, (if j = i then 0 else x j) * decide
      ((openSegment ℝ (a j) (b j) ∩ openSegment ℝ
        (AffineMap.lineMap (a i) (b i) s) (AffineMap.lineMap (a i) (b i) t)).Nonempty)) = 0 :=
    Finset.sum_eq_zero fun j _ => if hj : j = i then by simp [hj] else by
      have hno : ¬(openSegment ℝ (a j) (b j) ∩ openSegment ℝ (AffineMap.lineMap (a i) (b i) s)
          (AffineMap.lineMap (a i) (b i) t)).Nonempty := fun ⟨_, hz⟩ =>
        let ⟨u, hu, he⟩ := (image_openSegment ℝ (AffineMap.lineMap (a i) (b i)) s t).symm ▸ hz.2
        hisolated j hj u ((convex_Ioo (0 : ℝ) 1).openSegment_subset hs ht hu)
          (he ▸ openSegment_subset_segment ℝ _ _ hz.1)
      simp [hj, hno, ← Bool.zero_eq_false]
  exact ((BooleanRing.add_eq_zero' _ _).mp (hzero ▸ h)).symm

open Classical in
/-- On a horizontal slice through an interior point of an isolated segment, moving
left adds that segment's label to ray parity, and moving right preserves it.
Other segments may have endpoints at the same height. -/
theorem eventually_rayParity_add_horizontal {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool)
    (hheight : ∀ j, (a j).im ≠ (b j).im) (i : ι) (t : ℝ)
    (ht : t ∈ Ioo 0 1) (z : ℂ) (hz : z = AffineMap.lineMap (a i) (b i) t)
    (hisolated : ∀ j, j ≠ i → z ∉ segment ℝ (a j) (b j)) :
    ∀ᶠ s : ℝ in 𝓝 0,
      rayParity a b x (z + s) = rayParity a b x z + if s < 0 then x i else 0 := by
  have hshift : Tendsto (fun s : ℝ => z + (s : ℂ)) (𝓝 0) (𝓝 z) := by
    simpa only [ContinuousAt, Complex.ofReal_zero, add_zero] using
      (by fun_prop : ContinuousAt (fun s : ℝ => z + (s : ℂ)) 0)
  have hterm (j : ι) :
      ∀ᶠ s : ℝ in 𝓝 0,
        (if RayCrosses (a j) (b j) (z + s) then x j else 0) =
          (if RayCrosses (a j) (b j) z then x j else 0) +
            if j = i ∧ s < 0 then x i else 0 := by
    by_cases hj : j = i
    · subst j
      subst hz
      have him : (AffineMap.lineMap (a i) (b i) t).im ∈
          Ioo (min (a i).im (b i).im) (max (a i).im (b i).im) := by
        rw [← openSegment_eq_Ioo' (hheight i)]
        exact image_openSegment ℝ Complex.imCLM.toLinearMap.toAffineMap (a i) (b i) ▸
          ⟨AffineMap.lineMap (a i) (b i) t, lineMap_mem_openSegment ℝ _ _ ht, rfl⟩
      have hr (s : ℝ) : RayCrosses (a i) (b i) (AffineMap.lineMap (a i) (b i) t + s) ↔ s < 0 := by
        rw [RayCrosses, Complex.add_im, Complex.ofReal_im, add_zero, Complex.add_re,
          Complex.ofReal_re, ← lineMap_re_eq_horizontalIntercept (hheight i) t]
        exact ⟨fun h => by linarith [h.2.2], fun h => ⟨him.1.le, him.2, by linarith⟩⟩
      exact Filter.Eventually.of_forall fun s => by
        simp only [hr, not_rayCrosses_lineMap (hheight i) t, ↓reduceIte, true_and, zero_add]
    · filter_upwards [hshift.eventually (eventually_rayCrosses_jump (a j) (b j) z
        (hheight j) (hisolated j hj))] with s hs
      simp only [Complex.add_im, Complex.ofReal_im, add_zero, le_rfl, decide_true,
        Bool.not_true, Bool.and_false, ← Bool.add_eq_xor] at hs
      rw [← Bool.zero_eq_false, BooleanRing.add_eq_zero', decide_eq_decide] at hs
      simp only [hs, hj, false_and, ↓reduceIte, add_zero]
  filter_upwards [eventually_all.mpr hterm] with s hs
  simp only [rayParity, hs, Finset.sum_add_distrib]
  congr 1
  exact (Finset.sum_eq_single i (fun j _ h => by simp [h]) (by simp)).trans (by simp)

end Cslib.Polygonal

/-! ### Ray crossing at a segment germ -/

namespace Cslib.Polygonal

/-- Germ contribution for nonhorizontal outgoing and observation vectors `u` and `v`.
Equal rays contribute zero because the horizontal ray excludes its own base point. -/
@[expose] def GermCrosses (u v : ℂ) : Prop :=
  (0 < u.im ∧ 0 < v.im ∧ 0 < u.re * v.im - u.im * v.re) ∨
    (u.im < 0 ∧ v.im < 0 ∧ u.re * v.im - u.im * v.re < 0)

/-- The half-open ray test near a genuine endpoint is the germ determinant test.
The bound on the real observation parameter is constructed by continuity. -/
theorem eventually_rayCrosses_germ (p u v : ℂ) (hu : u.im ≠ 0) (hv : v.im ≠ 0) :
    ∀ᶠ t : ℝ in nhds 0, 0 < t →
      (RayCrosses p (p + u) (p + t • v) ↔ GermCrosses u v) := by
  have hdiff (t : ℝ) :
      horizontalIntercept p (p + u) (p + t • v).im - (p + t • v).re =
        t * (u.re * v.im - u.im * v.re) / u.im := by
    simp only [horizontalIntercept, Complex.add_re, Complex.add_im, Complex.real_smul,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      add_zero]
    ring_nf
    field_simp
  have hcont : ContinuousAt (fun t : ℝ => (p + t • v).im) 0 := by fun_prop
  rcases lt_or_gt_of_ne hu with hun | hup
  · filter_upwards [continuousAt_const.eventually_lt hcont (by
      simp only [zero_smul, add_zero]
      linarith : p.im + u.im < (p + (0 : ℝ) • v).im)] with t ht htpos
    have hside : (p + t • v).re < horizontalIntercept p (p + u) (p + t • v).im ↔
        u.re * v.im - u.im * v.re < 0 := by
      rw [← sub_pos, hdiff, div_pos_iff]
      simp [hun, hun.not_gt, mul_neg_iff, htpos, htpos.not_gt]
    have hlow : (p + t • v).im < p.im ↔ v.im < 0 := by
      simp [Complex.real_smul, mul_neg_iff, htpos, htpos.not_gt]
    rw [RayCrosses, GermCrosses, Complex.add_im p u,
      min_eq_right (by linarith : p.im + u.im ≤ p.im),
      max_eq_left (by linarith : p.im + u.im ≤ p.im), hlow, hside]
    simp only [ht.le, hun, hun.not_gt, true_and, false_and, false_or]
  · filter_upwards [hcont.eventually_lt continuousAt_const (by
      simp only [zero_smul, add_zero]
      linarith : (p + (0 : ℝ) • v).im < p.im + u.im)] with t ht htpos
    have hside : (p + t • v).re < horizontalIntercept p (p + u) (p + t • v).im ↔
        0 < u.re * v.im - u.im * v.re := by
      rw [← sub_pos, hdiff, div_pos_iff]
      simp [hup, hup.not_gt, mul_pos_iff_of_pos_left htpos]
    have hlow : p.im ≤ (p + t • v).im ↔ 0 < v.im := by
      rw [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, add_zero, le_add_iff_nonneg_right, mul_nonneg_iff_of_pos_left htpos]
      exact ⟨fun h => h.lt_of_ne hv.symm, le_of_lt⟩
    rw [RayCrosses, GermCrosses, Complex.add_im p u,
      min_eq_left (by linarith : p.im ≤ p.im + u.im),
      max_eq_right (by linarith : p.im ≤ p.im + u.im), hlow, hside]
    simp only [ht, hup, hup.not_gt, true_and, false_and, or_false]

/-- In either open half-plane, the local crossing is the strict angular interval
from the cut to the observation ray, with the inequality reversed below the cut. -/
theorem germCrosses_iff_turnArg {u v : ℂ} (hu : u.im ≠ 0) (hv : v.im ≠ 0) :
    GermCrosses u v ↔
      (0 < u.im ∧ 0 < v.im ∧ turnArg u < turnArg v) ∨
        (u.im < 0 ∧ v.im < 0 ∧ turnArg v < turnArg u) := by
  rw [GermCrosses, turnArg_lt_iff hu hv, turnArg_lt_iff hv hu]
  rcases lt_or_gt_of_ne hu with hun | hup <;> rcases lt_or_gt_of_ne hv with hvn | hvp
  · simp only [hun, hvn, hun.asymm, hvn.asymm, true_and, false_and, false_or, iff_self]
    constructor <;> intro h <;> nlinarith
  · simp [hun, hun.asymm, hvp.asymm]
  · simp [hvn, hup.asymm, hvn.asymm]
  · simp [hup, hvp, hup.asymm, hvp.asymm]

open Classical in
/-- Correcting the descending observation ray itself turns the germ crossing bit into
the angular prefix bit, plus one common descending-half-plane bit. Even incidence cancels
that common bit when the contributions at a vertex are summed. -/
theorem germCrosses_prefix_identity {u v : ℂ} (hu : u.im ≠ 0) (hv : v.im ≠ 0) :
    decide (GermCrosses u v) +
        decide (turnArg u = turnArg v ∧ v.im < 0) =
      decide (turnArg u < turnArg v) + decide (v.im < 0) := by
  rw [germCrosses_iff_turnArg hu hv]
  rcases lt_or_gt_of_ne hu with hun | hup <;> rcases lt_or_gt_of_ne hv with hvn | hvp
  · rcases lt_trichotomy (turnArg u) (turnArg v) with h | h | h
    · simp [hun, hvn, hun.asymm, hvn.asymm, h, h.ne, h.asymm, Bool.add_eq_xor]
    · simp [hun, hvn, hun.asymm, hvn.asymm, h, Bool.add_eq_xor]
    · simp [hun, hvn, hun.asymm, hvn.asymm, h, h.ne', h.asymm, Bool.add_eq_xor]
  · have hgt : turnArg v < turnArg u := (turnArg_lt_iff hv hu).mpr (Or.inl ⟨hvp, hun⟩)
    simp [hun, hvp, hun.asymm, hvp.asymm, hgt.asymm]
  · have hlt : turnArg u < turnArg v := (turnArg_lt_iff hu hv).mpr (Or.inl ⟨hup, hvn⟩)
    simp [hup, hvn, hup.asymm, hvn.asymm, hlt, hlt.ne, Bool.add_eq_xor]
  · simp [hup, hvp, hup.asymm, hvp.asymm]

open Classical in
/-- The change of ray parity on leaving an arrangement endpoint along an actual ray
is the sum of its incident germ contributions. Remote segments are constant near the
center. Their endpoint heights and support are explicitly separated here. -/
theorem eventually_rayParity_germ {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool) (hheight : ∀ i, (a i).im ≠ (b i).im)
    (p v : ℂ) (hv : v.im ≠ 0)
    (hremote : ∀ i, a i ≠ p → b i ≠ p →
      p.im ≠ (a i).im ∧ p.im ≠ (b i).im ∧ p ∉ segment ℝ (a i) (b i)) :
    ∀ᶠ t : ℝ in nhds 0, 0 < t →
      rayParity a b x (p + t • v) = rayParity a b x p +
        ∑ i, ((if a i = p then (if GermCrosses (b i - p) v then x i else 0) else 0) +
          (if b i = p then (if GermCrosses (a i - p) v then x i else 0) else 0)) := by
  classical
  have hterm (i : ι) : ∀ᶠ t : ℝ in nhds 0, 0 < t →
      (if RayCrosses (a i) (b i) (p + t • v) then x i else 0) =
        (if RayCrosses (a i) (b i) p then x i else 0) +
          ((if a i = p then (if GermCrosses (b i - p) v then x i else 0) else 0) +
            (if b i = p then (if GermCrosses (a i - p) v then x i else 0) else 0)) := by
    have hend (A B : ℂ) (hAB : A.im ≠ B.im) (hA : A = p)
        (hr : ∀ z, RayCrosses (a i) (b i) z ↔ RayCrosses A B z) :
        ∀ᶠ t : ℝ in nhds 0, 0 < t →
          (if RayCrosses (a i) (b i) (p + t • v) then x i else 0) =
            (if RayCrosses (a i) (b i) p then x i else 0) +
              if GermCrosses (B - p) v then x i else 0 := by
      filter_upwards [eventually_rayCrosses_germ p (B - p) v
        (fun h => hAB (hA.symm ▸ sub_eq_zero.mp (Complex.sub_im B p ▸ h)).symm) hv] with t ht hp
      rw [show RayCrosses (a i) (b i) (p + t • v) ↔ GermCrosses (B - p) v by
          simpa only [hr, hA, add_sub_cancel] using ht hp,
        ite_eq_right (show ¬RayCrosses (a i) (b i) p by
          simpa only [hr, hA, AffineMap.lineMap_apply_zero] using not_rayCrosses_lineMap hAB 0),
        zero_add]
    by_cases ha : a i = p
    · have hb : b i ≠ p := fun hb => hheight i (by rw [ha, hb])
      filter_upwards [hend (a i) (b i) (hheight i) ha fun _ => Iff.rfl] with t ht hpos
      simpa only [ha, hb, ↓reduceIte, add_zero, zero_add] using ht hpos
    · by_cases hb : b i = p
      · filter_upwards [hend (b i) (a i) (hheight i).symm hb
            fun z => (rayCrosses_reverse (a i) (b i) z).symm] with t ht hpos
        simpa only [ha, hb, ↓reduceIte, zero_add] using ht hpos
      · obtain ⟨hpa, hpb, hp⟩ := hremote i ha hb
        filter_upwards [(show ContinuousAt (fun t : ℝ => p + t • v) 0 by fun_prop).eventually
          (by simpa only [zero_smul, add_zero] using
            eventually_rayCrosses_iff_of_not_mem_segment (a i) (b i) p hpa hpb hp)] with t ht _
        simp only [ht, ha, hb, ↓reduceIte, add_zero]
  filter_upwards [Filter.eventually_all.mpr hterm] with t ht hpos
  simp only [rayParity, fun i => ht i hpos, Finset.sum_add_distrib]

end Cslib.Polygonal

/-! ### Angular prefix colors at the endpoints of a segment arrangement -/

namespace Cslib.Polygonal

/-- An endpoint occurrence of a listed segment; `false` is its first endpoint. -/
@[expose] def rayEndpoint {ι : Type*} (a b : ι → ℂ) (e : ι × Bool) : ℂ :=
  if e.2 then b e.1 else a e.1

/-- The actual vector departing from one indexed endpoint of a segment. -/
@[expose] def rayEndVector {ι : Type*} (a b : ι → ℂ) (e : ι × Bool) : ℂ :=
  if e.2 then a e.1 - b e.1 else b e.1 - a e.1

open Classical in
/-- Angular prefix value used for the color immediately clockwise from `v` at `p`.
The sum ranges over every actual incident segment end; the theorems below identify it
with the geometric trace under their explicit arrangement hypotheses. -/
@[expose] noncomputable def rayGermColor {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool) (p v : ℂ) : Bool :=
  rayParity a b x p + ∑ e : ι × Bool, if rayEndpoint a b e = p then
    x e.1 * decide (turnArg (rayEndVector a b e) < turnArg v) else 0

/-- Nonhorizontal segments have nonhorizontal vectors at both separately indexed ends. -/
theorem rayEndVector_im_ne_zero {ι : Type*} (a b : ι → ℂ)
    (hheight : ∀ i, (a i).im ≠ (b i).im) (e : ι × Bool) :
    (rayEndVector a b e).im ≠ 0 := by
  rcases e with ⟨i, _ | _⟩ <;> simp [rayEndVector, sub_eq_zero, hheight i, (hheight i).symm]

/-- The angular prefix color is the actual right-hand trace on the selected outgoing
segment. Distinct incident rays, separation of remote endpoints and segments, and even
incidence are geometric hypotheses on the finite arrangement. -/
theorem eventually_rayParity_rightGerm {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool) (hheight : ∀ i, (a i).im ≠ (b i).im)
    (heven : ∀ p : ℂ, (∑ i, ((if a i = p then x i else 0) +
      (if b i = p then x i else 0))) = false)
    (k : ι × Bool)
    (hremote : ∀ i, a i ≠ rayEndpoint a b k → b i ≠ rayEndpoint a b k →
      (rayEndpoint a b k).im ≠ (a i).im ∧
      (rayEndpoint a b k).im ≠ (b i).im ∧
      rayEndpoint a b k ∉ segment ℝ (a i) (b i))
    (hdistinct : ∀ e : ι × Bool, rayEndpoint a b e = rayEndpoint a b k →
      turnArg (rayEndVector a b e) = turnArg (rayEndVector a b k) → e = k) :
    ∀ᶠ t : ℝ in nhds 0, 0 < t →
      rayParity a b x (rayEndpoint a b k + t • rayEndVector a b k) +
          (if (rayEndVector a b k).im < 0 then x k.1 else 0) =
        rayGermColor a b x (rayEndpoint a b k) (rayEndVector a b k) := by
  classical
  let p := rayEndpoint a b k
  let v := rayEndVector a b k
  let cross (e : ι × Bool) : Bool :=
    if rayEndpoint a b e = p then x e.1 * decide (GermCrosses (rayEndVector a b e) v) else 0
  let precolor (e : ι × Bool) : Bool :=
    if rayEndpoint a b e = p then x e.1 * decide (turnArg (rayEndVector a b e) < turnArg v)
    else 0
  let correction (e : ι × Bool) : Bool := if rayEndpoint a b e = p then
    x e.1 * decide (turnArg (rayEndVector a b e) = turnArg v ∧ v.im < 0) else 0
  have hcorrect : (∑ e, correction e) = if v.im < 0 then x k.1 else 0 :=
    (Fintype.sum_eq_single k fun e hne => if hep : rayEndpoint a b e = p then by
        simp [correction, v, mt (hdistinct e hep) hne, Bool.mul_eq_and, Bool.zero_eq_false]
      else by simp [correction, hep]).trans
      (by by_cases hv : v.im < 0 <;> simp [correction, p, v, hv, Bool.mul_eq_and,
        Bool.zero_eq_false])
  have hsum : (∑ e, cross e) + (∑ e, correction e) = ∑ e, precolor e := by
    have heven' : (∑ e : ι × Bool, if rayEndpoint a b e = p then x e.1 else 0) = 0 := by
      simpa only [Fintype.sum_prod_type, Fintype.sum_bool, rayEndpoint,
        Bool.false_eq_true, ↓reduceIte, add_comm, Bool.zero_eq_false] using heven p
    have hpoint (e : ι × Bool) : cross e + correction e =
        precolor e + (if rayEndpoint a b e = p then x e.1 else 0) * decide (v.im < 0) := by
      by_cases hep : rayEndpoint a b e = p
      · simp only [cross, correction, precolor, v, hep, ↓reduceIte, ← mul_add,
          germCrosses_prefix_identity (rayEndVector_im_ne_zero a b hheight e)
            (rayEndVector_im_ne_zero a b hheight k)]
      · simp [cross, correction, precolor, hep]
    simpa only [Finset.sum_add_distrib, ← Finset.sum_mul, heven', zero_mul, add_zero] using
      Finset.sum_congr (s₁ := Finset.univ) rfl fun e _ => hpoint e
  have hdelta : (∑ i, ((if a i = p then (if GermCrosses (b i - p) v then x i else 0) else 0) +
      (if b i = p then (if GermCrosses (a i - p) v then x i else 0) else 0))) = ∑ e, cross e :=
    (Fintype.sum_prod_type cross).symm ▸ Finset.sum_congr rfl fun i _ => by
      rw [Fintype.sum_bool]
      dsimp only [cross, rayEndpoint, rayEndVector]
      by_cases ha : a i = p
      · have hb : b i ≠ p := fun hb => hheight i (by rw [ha, hb])
        cases x i <;> simp [ha, hb, Bool.mul_eq_and, Bool.zero_eq_false, add_comm]
      · by_cases hb : b i = p <;> cases x i <;>
          simp [ha, hb, Bool.mul_eq_and, Bool.zero_eq_false, add_comm]
  filter_upwards [eventually_rayParity_germ a b x hheight p v
    (rayEndVector_im_ne_zero a b hheight k) hremote] with t ht hpos
  change _ = rayParity a b x p + ∑ e, precolor e
  rw [ht hpos, hdelta, ← hcorrect, add_assoc, hsum]

open Classical in
/-- The clockwise-side endpoint colors sum to the label of the observed segment plus
the parity of its crossings with other selected segments. Each such pair has at most
one open intersection, and listed endpoints of those segments avoid the observed
interior. The local trace hypotheses are the same as for isolated segments. -/
theorem rayGermColor_ends_add_eq_crossings {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool) (hheight : ∀ i, (a i).im ≠ (b i).im)
    (heven : ∀ p : ℂ, (∑ i, ((if a i = p then x i else 0) +
      (if b i = p then x i else 0))) = false)
    (i : ι)
    (hnodes : ∀ j, j ≠ i → x j = true → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      AffineMap.lineMap (a i) (b i) t ≠ a j ∧ AffineMap.lineMap (a i) (b i) t ≠ b j)
    (hunique : ∀ j, j ≠ i → x j = true →
      (openSegment ℝ (a j) (b j) ∩ openSegment ℝ (a i) (b i)).Subsingleton)
    (hremote : ∀ side : Bool, ∀ j,
      a j ≠ rayEndpoint a b (i, side) → b j ≠ rayEndpoint a b (i, side) →
      (rayEndpoint a b (i, side)).im ≠ (a j).im ∧
      (rayEndpoint a b (i, side)).im ≠ (b j).im ∧
      rayEndpoint a b (i, side) ∉ segment ℝ (a j) (b j))
    (hdistinct : ∀ (side : Bool) (e : ι × Bool), rayEndpoint a b e = rayEndpoint a b (i, side) →
      turnArg (rayEndVector a b e) = turnArg (rayEndVector a b (i, side)) → e = (i, side)) :
    rayGermColor a b x (a i) (b i - a i) +
      rayGermColor a b x (b i) (a i - b i) =
      x i + ∑ j, (if j = i then 0 else x j) * decide
        ((openSegment ℝ (a j) (b j) ∩ openSegment ℝ (a i) (b i)).Nonempty) := by
  classical
  let point : ℝ →ᵃ[ℝ] ℂ := AffineMap.lineMap (a i) (b i)
  let hits : Set ℝ := ⋃ j,
    {t | t ∈ Set.Ioo 0 1 ∧ j ≠ i ∧ x j = true ∧ point t ∈ openSegment ℝ (a j) (b j)}
  have hfinite : hits.Finite := Set.finite_iUnion fun j => Set.Subsingleton.finite fun s hs t ht =>
    AffineMap.lineMap_injective ℝ (fun h => hheight i (congrArg Complex.im h)) <|
      hunique j hs.2.1 hs.2.2.1 ⟨hs.2.2.2, lineMap_mem_openSegment ℝ _ _ hs.1⟩
        ⟨ht.2.2.2, lineMap_mem_openSegment ℝ _ _ ht.1⟩
  have hsmallHits : ∀ᶠ s : ℝ in nhds 0, ∀ t ∈ hits, s < t ∧ t < 1 - s :=
    hfinite.eventually_all.mpr fun _ ht => let ⟨_, hj⟩ := Set.mem_iUnion.mp ht
      Filter.mem_of_superset (Filter.inter_mem (isOpen_Iio.mem_nhds hj.1.1)
        (isOpen_Iio.mem_nhds (sub_pos.mpr hj.1.2))) fun _ ⟨hlo, hhi⟩ => ⟨hlo, lt_sub_comm.mp hhi⟩
  obtain ⟨t, htpos, ht0, ht1, htlt, hthits⟩ :=
    ((eventually_rayParity_rightGerm a b x hheight heven (i, false)
        (hremote false) (hdistinct false)).and
      ((eventually_rayParity_rightGerm a b x hheight heven (i, true)
        (hremote true) (hdistinct true)).and
      (Filter.Eventually.and (isOpen_Iio.mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
        hsmallHits))).exists_gt
  have ht : t ∈ Set.Ioo 0 1 := ⟨htpos, by linarith⟩
  have ht' : 1 - t ∈ Set.Ioo 0 1 := ⟨by linarith, by linarith⟩
  have avoid (q : ℝ) (hq : q ∈ Set.Ioo 0 1) (hqout : q ∉ hits)
      (j : ι) (hj : j ≠ i) (hx : x j = true) : point q ∉ segment ℝ (a j) (b j) := by
    rw [segment_eq_image_lineMap]
    rintro ⟨z, hz, he⟩
    obtain ⟨hna, hnb⟩ := hnodes j hj hx q hq
    exact hqout (Set.mem_iUnion.mpr ⟨j, hq, hj, hx, he ▸ lineMap_mem_openSegment ℝ _ _
      ⟨hz.1.lt_of_ne fun h => hna (by simpa [← h] using he.symm),
        hz.2.lt_of_ne fun h => hnb (by simpa [h] using he.symm)⟩⟩)
  have htrace := rayParity_lineMap_add_eq_sum_intersections_of_even a b x hheight heven i
    hnodes ht ht' (by linarith) (avoid t ht fun hm => (lt_irrefl t) (hthits t hm).1)
    (avoid (1 - t) ht' fun hm => (lt_irrefl (1 - t)) (hthits (1 - t) hm).2)
  change rayParity a b x (point (1 - t)) + rayParity a b x (point t) = _ at htrace
  have hsum : (∑ j, (if j = i then 0 else x j) * decide
      ((openSegment ℝ (a j) (b j) ∩ openSegment ℝ (point t) (point (1 - t))).Nonempty)) =
      ∑ j, (if j = i then 0 else x j) * decide
        ((openSegment ℝ (a j) (b j) ∩ openSegment ℝ (a i) (b i)).Nonempty) :=
    Finset.sum_congr rfl fun j _ => by
      by_cases hj : j = i
      · simp [hj]
      cases hx : x j
      · simp [hj, ← Bool.zero_eq_false]
      suffices (openSegment ℝ (a j) (b j) ∩ openSegment ℝ (point t) (point (1 - t))).Nonempty ↔
          (openSegment ℝ (a j) (b j) ∩ openSegment ℝ (a i) (b i)).Nonempty by simp [hj, this]
      rw [← image_openSegment ℝ point, openSegment_eq_Ioo (by linarith)]
      exact ⟨fun ⟨_, hjz, s, hs, he⟩ =>
          ⟨point s, he ▸ hjz, lineMap_mem_openSegment ℝ _ _ ⟨htpos.trans hs.1, hs.2.trans ht'.2⟩⟩,
        fun ⟨_, hjz, hz⟩ => let ⟨s, hs, hse⟩ := openSegment_eq_image_lineMap ℝ (a i) (b i) ▸ hz
          ⟨point s, hse ▸ hjz, s, hthits s (Set.mem_iUnion.mpr ⟨j, hs, hj, hx, hse ▸ hjz⟩), rfl⟩⟩
  rw [hsum] at htrace
  simp only [rayEndpoint, rayEndVector, Bool.false_eq_true, ↓reduceIte] at ht0 ht1
  have hsign : (if (b i - a i).im < 0 then x i else 0) +
      (if (a i - b i).im < 0 then x i else 0) = x i := by
    simp only [Complex.sub_im, sub_neg]
    rcases lt_or_gt_of_ne (hheight i) with h | h <;> simp [h, h.not_gt]
  rw [← ht0 htpos, ← ht1 htpos,
    show a i + t • (b i - a i) = point t by simp [point, AffineMap.lineMap_apply_module', add_comm],
    show b i + t • (a i - b i) = point (1 - t) by
      simp only [point, AffineMap.lineMap_apply_module']
      module,
    add_add_add_comm, add_comm (rayParity a b x (point t)), htrace, hsign, add_comm]

/-- Endpoint prefix colors on the opposite sides of a segment differ by its label.
All parameters are real and the open segment is isolated from every other occurrence.
The local hypotheses concern the actual finite arrangement, without any face data. -/
theorem rayGermColor_ends {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool) (hheight : ∀ i, (a i).im ≠ (b i).im)
    (heven : ∀ p : ℂ, (∑ i, ((if a i = p then x i else 0) +
      (if b i = p then x i else 0))) = false)
    (i : ι)
    (hisolated : ∀ j, j ≠ i → ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      AffineMap.lineMap (a i) (b i) t ∉ segment ℝ (a j) (b j))
    (hremote : ∀ k : ι × Bool, ∀ j,
      a j ≠ rayEndpoint a b k → b j ≠ rayEndpoint a b k →
      (rayEndpoint a b k).im ≠ (a j).im ∧
      (rayEndpoint a b k).im ≠ (b j).im ∧
      rayEndpoint a b k ∉ segment ℝ (a j) (b j))
    (hdistinct : ∀ k e : ι × Bool, rayEndpoint a b e = rayEndpoint a b k →
      turnArg (rayEndVector a b e) = turnArg (rayEndVector a b k) → e = k) :
    rayGermColor a b x (a i) (b i - a i) +
      rayGermColor a b x (b i) (a i - b i) = x i := by
  classical
  have hno (j : ι) (hj : j ≠ i) :
      ¬(openSegment ℝ (a j) (b j) ∩ openSegment ℝ (a i) (b i)).Nonempty := fun ⟨_, hzj, hz⟩ =>
    let ⟨t, ht, hte⟩ := openSegment_eq_image_lineMap ℝ (a i) (b i) ▸ hz
    hisolated j hj t ht (hte ▸ openSegment_subset_segment ℝ _ _ hzj)
  rw [rayGermColor_ends_add_eq_crossings a b x hheight heven i
    (fun j hj _ t ht => ⟨fun h => hisolated j hj t ht (h ▸ left_mem_segment ℝ (a j) (b j)),
      fun h => hisolated j hj t ht (h ▸ right_mem_segment ℝ (a j) (b j))⟩)
    (fun j hj _ _ hz _ _ => (hno j hj ⟨_, hz⟩).elim)
    (fun side => hremote (i, side)) (fun side => hdistinct (i, side))]
  exact add_eq_left.mpr (Finset.sum_eq_zero fun j _ => by
    by_cases hj : j = i <;> simp [hj, hno j, ← Bool.zero_eq_false])

/-- Angular prefix colors on the two sides of an empty counterclockwise sector differ
by the label of its first ray. Both endpoint occurrences and arbitrary degree are retained. -/
theorem rayGermColor_adjacent {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool) (hheight : ∀ i, (a i).im ≠ (b i).im)
    (p : ℂ) (heven : (∑ i, ((if a i = p then x i else 0) +
      (if b i = p then x i else 0))) = false)
    (k l : ι × Bool) (hk : rayEndpoint a b k = p) (hl : rayEndpoint a b l = p)
    (hkl : k ≠ l)
    (hinj : ∀ e f : ι × Bool, rayEndpoint a b e = p → rayEndpoint a b f = p →
      turnArg (rayEndVector a b e) = turnArg (rayEndVector a b f) → e = f)
    (hgap : ∀ e : ι × Bool, rayEndpoint a b e = p → e ≠ k → e ≠ l →
      ¬sbtw ((rayEndVector a b k).arg : Real.Angle)
        ((rayEndVector a b e).arg : Real.Angle) ((rayEndVector a b l).arg : Real.Angle)) :
    rayGermColor a b x p (rayEndVector a b k) +
      rayGermColor a b x p (rayEndVector a b l) = x k.1 := by
  classical
  let E := {e : ι × Bool // rayEndpoint a b e = p}
  have hrestrict (f : ι × Bool → Bool) :
      (∑ e, if rayEndpoint a b e = p then f e else 0) = ∑ e : E, f e.val :=
    (Finset.sum_filter _ _).symm.trans (Finset.sum_subtype _ (fun _ => by simp) f)
  have heven' : (∑ e : E, x e.val.1) = 0 := by
    simpa only [← hrestrict (fun e => x e.1), Fintype.sum_prod_type, Fintype.sum_bool,
      rayEndpoint, Bool.false_eq_true, ↓reduceIte, add_comm, Bool.zero_eq_false] using heven
  have hsum := sum_angularPrefix_adjacent
    (fun e : E => turnArg (rayEndVector a b e.val)) (fun e : E => x e.val.1)
    (fun e => turnArg_mem (rayEndVector_im_ne_zero a b hheight e.val))
    (fun e f h => Subtype.ext (hinj e.val f.val e.property f.property h))
    heven' (⟨k, hk⟩ : E) (⟨l, hl⟩ : E) (mt (congrArg Subtype.val) hkl)
    (fun e hek hel => by
      simpa only [turnArg_coe_angle] using hgap e.val e.property
        (fun h => hek (Subtype.ext h)) (fun h => hel (Subtype.ext h)))
  simpa only [rayGermColor, add_add_add_comm, BooleanRing.add_self, zero_add, hrestrict] using hsum

end Cslib.Polygonal

/-! ### Distinct endpoint rays of a segment arrangement -/

namespace Cslib.Polygonal

/-- Moving along either outgoing end vector is the actual affine segment parameter,
with the second end reversing the parameter. -/
theorem rayEndpoint_add_smul_endVector {ι : Type*} (a b : ι → ℂ)
    (e : ι × Bool) (t : ℝ) :
    rayEndpoint a b e + t • rayEndVector a b e =
      AffineMap.lineMap (a e.1) (b e.1) (if e.2 then 1 - t else t) := by
  rcases e with ⟨_, _ | _⟩ <;>
    simp only [rayEndpoint, rayEndVector, Bool.false_eq_true, ↓reduceIte,
      AffineMap.lineMap_apply_module'] <;> module

/-- Nondegenerate segments have nonzero vectors at both indexed ends. -/
theorem rayEndVector_ne_zero {ι : Type*} (a b : ι → ℂ)
    (hab : ∀ i, a i ≠ b i) (e : ι × Bool) : rayEndVector a b e ≠ 0 := by
  rcases e with ⟨i, _ | _⟩ <;> simp [rayEndVector, sub_ne_zero, hab i, (hab i).symm]

/-- A segment arrangement with at most one open intersection per pair has distinct indexed
outgoing rays at each common endpoint. Equal rays would give two interior points in common. -/
theorem rayEndVector_injective_of_open_inter_subsingleton {ι : Type*}
    (a b : ι → ℂ) (hab : ∀ i, a i ≠ b i)
    (hinter : ∀ i j, i ≠ j →
      (openSegment ℝ (a i) (b i) ∩ openSegment ℝ (a j) (b j)).Subsingleton)
    (k e : ι × Bool) (hp : rayEndpoint a b e = rayEndpoint a b k)
    (harg : turnArg (rayEndVector a b e) = turnArg (rayEndVector a b k)) : e = k := by
  obtain ⟨s, hs, t, ht, hst⟩ := exists_small_smul_eq_of_arg_eq
    (rayEndVector_ne_zero a b hab e) (rayEndVector_ne_zero a b hab k)
    (Complex.arg_coe_angle_eq_iff.mp
      (by simpa only [turnArg_coe_angle] using congrArg (fun u : ℝ => (u : Real.Angle)) harg))
    (by norm_num : (0 : ℝ) < 1 / 3)
  have hparam (tag : Bool) {u : ℝ} (hu : u ∈ Set.Ioo 0 (1 / 3)) :
      (if tag then 1 - u else u) ∈ Set.Ioo (0 : ℝ) 1 := by
    cases tag <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      exact ⟨by linarith [hu.1, hu.2], by linarith [hu.1, hu.2]⟩
  have hit {p q : ℝ} (hp' : p ∈ Set.Ioo 0 (1 / 3)) (hq : q ∈ Set.Ioo 0 (1 / 3))
      (hsame : p • rayEndVector a b e = q • rayEndVector a b k) :
      AffineMap.lineMap (a e.1) (b e.1) (if e.2 then 1 - p else p) ∈
        openSegment ℝ (a e.1) (b e.1) ∩ openSegment ℝ (a k.1) (b k.1) :=
    ⟨lineMap_mem_openSegment ℝ _ _ (hparam e.2 hp'), by
      rw [← rayEndpoint_add_smul_endVector, hp, hsame, rayEndpoint_add_smul_endVector]
      exact lineMap_mem_openSegment ℝ _ _ (hparam k.2 hq)⟩
  have hindex : e.1 = k.1 := by_contra fun hne => by
    have heq := AffineMap.lineMap_injective ℝ (hab e.1) <| hinter e.1 k.1 hne (hit hs ht hst)
      (hit (p := s / 2) (q := t / 2) ⟨by linarith [hs.1], by linarith [hs.2]⟩
        ⟨by linarith [ht.1], by linarith [ht.2]⟩
        (by simpa only [smul_smul, div_eq_inv_mul] using congrArg ((2 : ℝ)⁻¹ • ·) hst))
    cases htag : e.2 <;> simp only [htag, Bool.false_eq_true, ↓reduceIte] at heq <;> linarith [hs.1]
  rcases e with ⟨i, _ | _⟩ <;> rcases k with ⟨j, _ | _⟩ <;> cases hindex
  exacts [rfl, (hab i hp).elim, (hab i hp.symm).elim, rfl]

end Cslib.Polygonal
