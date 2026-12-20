/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Join
public import CslibFrontier.Foundations.Geometry.Polygonal.Segment
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import CslibFrontier.Foundations.Geometry.Polygonal.AngleOrder
import CslibFrontier.Foundations.Geometry.Polygonal.LocalSplitOrder
import CslibFrontier.Foundations.Geometry.SegmentSign
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating concurrent straight routes by two-piece detours

A finite family of distinct slopes through the origin admits arbitrarily small vertical
detours with the same ends. Every pair has exactly one transverse contact, in the open first
segments, and no three supports meet. An optional protected member remains literally its
original one-segment route. The other members use two segments through a perturbed middle point.

This is original finite coordinate geometry. Applying these local routes to the actual
reference drawing still requires indexed occurrence/slope injectivity, disjoint neighborhoods,
global route assembly and crossing-parity transport, tracked with placement and the
Hanani–Tutte/query objective in
[#3091](https://github.com/cslib-community/cslib-frontier/issues/3091).

The points `(x,x²)` realize strict endpoint alternation by actual straight segments in the
real plane. Four distinct endpoints give exactly one common interior point precisely when
one endpoint of the second chord lies strictly between the first chord's real coordinates.
No other parabola point lies on a chord. These are original coordinate calculations, using
Mathlib's affine images of real segments. They make no general-position claim for three chords.

## Main definitions

* `Cslib.Polygonal.Route.slopeDetour`: two segments through a prescribed middle height.
* `Cslib.Polygonal.parabolaPoint`: the real parabola as points of `ℂ`.

## Main results

* `Cslib.Polygonal.exists_slopeDetour_separation`: internally chosen heights separate a finite
  concurrent family, with an optional literal protected line and an arbitrary tube tolerance.
* `Cslib.Polygonal.mem_openChord_iff`: actual open-chord membership is the strict horizontal
  interval together with the supporting-line equation.

* `Cslib.Polygonal.parabolaChord_slope_ne_of_mem_inter`: a common interior point forces
  distinct supporting slopes for two different supporting chords.
* `Cslib.Polygonal.parabolaPoint_mem_segment_iff`: a chord contains no third parabola point.
* `Cslib.Polygonal.parabolaChord_inter_subsingleton`: distinct supporting chords have at most
  one common interior point.
* `Cslib.Polygonal.existsUnique_parabolaChord_inter_iff`: endpoint alternation is exactly one
  common interior point of two chords with four distinct endpoints.
* `Cslib.Polygonal.arg_parabolaChord_lt_iff`: rays to the right of a nonnegative parabola
  parameter have strictly increasing arguments in their other endpoint.
-/

public section

namespace Cslib.Polygonal

/-- The point with real coordinate `x` and imaginary coordinate `x²`. -/
@[expose] def parabolaPoint (x : ℝ) : ℂ := ⟨x, x ^ 2⟩

/-- Distinct real parameters name distinct parabola points. -/
theorem parabolaPoint_injective : Function.Injective parabolaPoint :=
  fun _ _ h => congrArg Complex.re h

/-- Chords leaving a nonnegative parabola parameter toward larger parameters have arguments
in increasing endpoint order. The comparison includes equal other endpoints. -/
theorem arg_parabolaChord_lt_iff {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hac : a < c) :
    (parabolaPoint b - parabolaPoint a).arg <
      (parabolaPoint c - parabolaPoint a).arg ↔ b < c := by
  have him {x : ℝ} (hx : a < x) : 0 < (parabolaPoint x - parabolaPoint a).im := by
    change 0 < x ^ 2 - a ^ 2
    nlinarith
  have hb := him hab
  have hc := him hac
  rw [arg_lt_arg_iff_det_pos hb.ne' hc.ne'
    (iff_of_false (not_lt.mpr hb.le) (not_lt.mpr hc.le))]
  have hdet :
      (parabolaPoint b - parabolaPoint a).re * (parabolaPoint c - parabolaPoint a).im -
        (parabolaPoint b - parabolaPoint a).im * (parabolaPoint c - parabolaPoint a).re =
          ((b - a) * (c - a)) * (c - b) := by
    simp only [parabolaPoint, Complex.sub_re, Complex.sub_im]
    ring
  rw [hdet, mul_pos_iff_of_pos_left (mul_pos (sub_pos.mpr hab) (sub_pos.mpr hac)), sub_pos]

private noncomputable def chordMap (a b : ℝ) : ℝ →ᵃ[ℝ] ℂ :=
  AffineMap.lineMap (⟨0, -a * b⟩ : ℂ) ⟨1, a + b - a * b⟩

private theorem chordMap_apply (a b x : ℝ) :
    chordMap a b x = ⟨x, (a + b) * x - a * b⟩ := by
  apply Complex.ext <;>
    simp [chordMap, AffineMap.lineMap_apply_module, Complex.real_smul]; ring

private theorem chordMap_left (a b : ℝ) : chordMap a b a = parabolaPoint a := by
  rw [chordMap_apply]
  apply Complex.ext <;> simp only [parabolaPoint]; ring

private theorem chordMap_right (a b : ℝ) : chordMap a b b = parabolaPoint b := by
  simpa only [chordMap_apply, add_comm b a, mul_comm b a] using chordMap_left b a

private theorem openChord_eq_image (a b : ℝ) :
    openSegment ℝ (parabolaPoint a) (parabolaPoint b) =
      chordMap a b '' openSegment ℝ a b := by
  rw [image_openSegment, chordMap_left, chordMap_right]

/-- A nondegenerate parabola chord is exactly its strict horizontal interval on its
supporting line. This characterization supplies actual horizontal cut margins and coordinates. -/
theorem mem_openChord_iff {a b : ℝ} (hab : a ≠ b) (z : ℂ) :
    z ∈ openSegment ℝ (parabolaPoint a) (parabolaPoint b) ↔
      z.re ∈ Set.Ioo (min a b) (max a b) ∧ z.im = (a + b) * z.re - a * b := by
  rw [openChord_eq_image, openSegment_eq_Ioo' hab]
  exact ⟨fun ⟨x, hx, h⟩ => h ▸ chordMap_apply a b x ▸ ⟨hx, rfl⟩,
    fun ⟨hx, hy⟩ => ⟨z.re, hx, (chordMap_apply a b z.re).trans (Complex.ext rfl hy.symm)⟩⟩

/-- A closed chord contains only its two parabola endpoints, even when they coincide. -/
theorem parabolaPoint_mem_segment_iff (a b x : ℝ) :
    parabolaPoint x ∈ segment ℝ (parabolaPoint a) (parabolaPoint b) ↔ x = a ∨ x = b := by
  constructor
  · intro hx
    rw [← chordMap_left a b, ← chordMap_right a b, ← image_segment ℝ (chordMap a b)] at hx
    obtain ⟨y, _, hy⟩ := hx
    simp only [chordMap_apply, parabolaPoint, Complex.ext_iff] at hy
    obtain ⟨rfl, him⟩ := hy
    have hprod : (y - a) * (y - b) = 0 := by linear_combination -him
    exact (mul_eq_zero.mp hprod).imp sub_eq_zero.mp sub_eq_zero.mp
  · rintro (rfl | rfl)
    exacts [left_mem_segment ℝ _ _, right_mem_segment ℝ _ _]

private noncomputable def chordResidual (a b : ℝ) : ℂ →ᵃ[ℝ] ℝ :=
  (a + b) • Complex.reCLM.toLinearMap.toAffineMap - AffineMap.const ℝ ℂ (a * b) -
    Complex.imCLM.toLinearMap.toAffineMap

private theorem residual_parabola (a b x : ℝ) :
    chordResidual a b (parabolaPoint x) = (x - a) * (b - x) := by
  change (a + b) * x - a * b - x ^ 2 = _
  ring

private theorem residual_ne_zero {a b x : ℝ} (hax : a ≠ x) (hbx : b ≠ x) :
    chordResidual a b (parabolaPoint x) ≠ 0 := by
  rw [residual_parabola]
  exact mul_ne_zero (sub_ne_zero.mpr hax.symm) (sub_ne_zero.mpr hbx)

private theorem residual_pos_iff (a b x : ℝ) :
    0 < chordResidual a b (parabolaPoint x) ↔ x ∈ Set.Ioo (min a b) (max a b) := by
  rw [residual_parabola, mul_pos_iff]
  rcases le_total a b with hab | hab <;>
    simp only [min_eq_left, min_eq_right, max_eq_left, max_eq_right, hab, sub_pos, sub_neg,
      Set.mem_Ioo] <;>
    grind

private theorem im_gt_sq_of_mem_openChord {a b : ℝ} (hab : a ≠ b) {z : ℂ}
    (hz : z ∈ openSegment ℝ (parabolaPoint a) (parabolaPoint b)) : z.re ^ 2 < z.im := by
  obtain ⟨hbetween, hline⟩ := (mem_openChord_iff hab z).mp hz
  have hpos : 0 < (a + b) * z.re - a * b - z.re ^ 2 := (residual_pos_iff a b z.re).mpr hbetween
  linarith only [hpos, hline]

private theorem openChord_inter_nonempty_iff {a b c d : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    (openSegment ℝ (parabolaPoint a) (parabolaPoint b) ∩
      openSegment ℝ (parabolaPoint c) (parabolaPoint d)).Nonempty ↔
        Xor (c ∈ Set.Ioo (min a b) (max a b)) (d ∈ Set.Ioo (min a b) (max a b)) := by
  let f := (chordResidual a b).comp (chordMap c d)
  have hc : f c = chordResidual a b (parabolaPoint c) :=
    congrArg (chordResidual a b) (chordMap_left c d)
  have hd : f d = chordResidual a b (parabolaPoint d) :=
    congrArg (chordResidual a b) (chordMap_right c d)
  rw [← residual_pos_iff, ← residual_pos_iff, ← hc, ← hd,
    ← Cslib.zero_mem_openSegment_iff_xor_pos (hc ▸ residual_ne_zero hac hbc)
      (hd ▸ residual_ne_zero had hbd),
    ← image_openSegment ℝ f]
  refine ⟨fun ⟨z, hz, hw⟩ => ?_, fun ⟨x, hx, hfx⟩ => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := openChord_eq_image c d ▸ hw
    exact ⟨x, hx, sub_eq_zero.mpr ((mem_openChord_iff hab _).mp hz).2.symm⟩
  · have hcdz : chordMap c d x ∈ openSegment ℝ (parabolaPoint c) (parabolaPoint d) :=
      openChord_eq_image c d ▸ ⟨x, hx, rfl⟩
    have hline : (chordMap c d x).im = (a + b) * (chordMap c d x).re - a * b :=
      (sub_eq_zero.mp hfx).symm
    have hpos : 0 < chordResidual a b (parabolaPoint (chordMap c d x).re) := by
      have hstrict := im_gt_sq_of_mem_openChord hcd hcdz
      change 0 < (a + b) * (chordMap c d x).re - a * b - (chordMap c d x).re ^ 2
      linarith only [hline, hstrict]
    exact ⟨_, (mem_openChord_iff hab _).mpr ⟨(residual_pos_iff a b _).mp hpos, hline⟩, hcdz⟩

/-- Supporting slopes differ when two nondegenerate parabola chords have a common open
point and the first endpoint of the second differs from both endpoints of the first. -/
theorem parabolaChord_slope_ne_of_mem_inter {a b c d : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbc : b ≠ c) {z : ℂ}
    (hz : z ∈ openSegment ℝ (parabolaPoint a) (parabolaPoint b))
    (hz' : z ∈ openSegment ℝ (parabolaPoint c) (parabolaPoint d)) :
    a + b ≠ c + d := by
  have hza := ((mem_openChord_iff hab z).mp hz).2
  have hzc := ((mem_openChord_iff hcd z).mp hz').2
  intro hsum
  have hprod : (c - a) * (c - b) = 0 := by linear_combination hza - hzc + (z.re - c) * hsum
  exact (mul_ne_zero (sub_ne_zero.mpr hac.symm) (sub_ne_zero.mpr hbc.symm)) hprod

/-- Two nondegenerate parabola chords have at most one common interior point when the
first endpoint of the second chord differs from both endpoints of the first. The other
endpoint may be shared. In particular the claim includes parallel supporting lines. -/
theorem parabolaChord_inter_subsingleton {a b c d : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (hbc : b ≠ c) :
    (openSegment ℝ (parabolaPoint a) (parabolaPoint b) ∩
      openSegment ℝ (parabolaPoint c) (parabolaPoint d)).Subsingleton := by
  intro z hz w hw
  have hza := ((mem_openChord_iff hab z).mp hz.1).2
  have hzc := ((mem_openChord_iff hcd z).mp hz.2).2
  have hwa := ((mem_openChord_iff hab w).mp hw.1).2
  have hwc := ((mem_openChord_iff hcd w).mp hw.2).2
  have hslope : a + b - (c + d) ≠ 0 := sub_ne_zero.mpr
    (parabolaChord_slope_ne_of_mem_inter hab hcd hac hbc hz.1 hz.2)
  have hprod : (a + b - (c + d)) * (z.re - w.re) = 0 := by
    linear_combination (hzc - hza) - (hwc - hwa)
  have hre : z.re = w.re := sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left hslope)
  exact Complex.ext hre (by rw [hza, hwa, hre])

/-- Four distinct parabola endpoints have exactly one common chord-interior point precisely
when the two endpoints of the second chord have different strict interval memberships.
All six endpoint inequalities are explicit; neither chord is allowed to degenerate. -/
theorem existsUnique_parabolaChord_inter_iff {a b c d : ℝ}
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) :
    (∃! z : ℂ, z ∈ openSegment ℝ (parabolaPoint a) (parabolaPoint b) ∧
      z ∈ openSegment ℝ (parabolaPoint c) (parabolaPoint d)) ↔
        Xor (c ∈ Set.Ioo (min a b) (max a b)) (d ∈ Set.Ioo (min a b) (max a b)) :=
  ⟨fun ⟨z, hz, _⟩ => (openChord_inter_nonempty_iff hab hcd hac had hbc hbd).mp ⟨z, hz⟩, fun h =>
    let ⟨z, hz⟩ := (openChord_inter_nonempty_iff hab hcd hac had hbc hbd).mpr h
    ⟨z, hz, fun _ hw => parabolaChord_inter_subsingleton hab hcd hac hbc hw hz⟩⟩

end Cslib.Polygonal

/-! ### Separating concurrent straight routes by two-piece detours -/

namespace Cslib.Polygonal

namespace Route

/-- Join the two slope-s endpoints through a middle point of height d. -/
@[expose] def slopeDetour (r s d : ℝ) : Route :=
  (line ⟨-r, -r * s⟩ ⟨0, d⟩).append ⟨r, r * s⟩

/-- The detour starts at the original left endpoint. -/
@[simp] theorem start_slopeDetour (r s d : ℝ) :
    (slopeDetour r s d).start = ⟨-r, -r * s⟩ := rfl

/-- The detour finishes at the original right endpoint. -/
@[simp] theorem finish_slopeDetour (r s d : ℝ) :
    (slopeDetour r s d).finish = ⟨r, r * s⟩ := rfl

/-- Both actual pieces retain their full real affine parameter. -/
theorem eval_slopeDetour (r s d : ℝ) (i : Fin (slopeDetour r s d).segments) (t : ℝ) :
    (slopeDetour r s d).eval i t =
      if i.val = 0 then AffineMap.lineMap ⟨-r, -r * s⟩ ⟨0, d⟩ t
      else AffineMap.lineMap ⟨0, d⟩ ⟨r, r * s⟩ t := by
  fin_cases i
  · exact eval_append_castSucc _ _ 0 t
  · exact eval_append_last _ _ t

end Route

open Route

private def member (r s d : ℝ) (keep : Bool) : Route :=
  if keep then line ⟨-r, -r * s⟩ ⟨r, r * s⟩ else slopeDetour r s d

private def height (a c μ s : ℝ) : ℝ := μ * ((s - a) ^ 2 + c * (s - a))

private theorem height_sub (a c μ s t : ℝ) :
    height a c μ s - height a c μ t = (s - t) * (μ * (s + t - 2 * a + c)) := by
  dsimp [height]; ring

private theorem member_ends (r s d : ℝ) (keep : Bool) :
    (member r s d keep).start = ⟨-r, -r * s⟩ ∧
      (member r s d keep).finish = ⟨r, r * s⟩ := by
  cases keep <;> simp [member]

private theorem member_simple {r : ℝ} (hr : 0 < r) (s d : ℝ) (keep : Bool) :
    (member r s d keep).IsSimple := by
  cases keep <;> refine isSimple_of_strictMono_re (Fin.strictMono_iff_lt_succ.mpr fun i => ?_) <;>
    fin_cases i
  exacts [show -r < (0 : ℝ) by linarith, show (0 : ℝ) < r from hr, show -r < r by linarith]

private theorem member_support {r s d : ℝ} {keep : Bool} (hr : 0 < r)
    (hkeep : keep = true → d = 0) {z : ℂ} (hz : z ∈ (member r s d keep).support) :
    z.re ∈ Set.Icc (-r) r ∧ z.im = s * z.re + d * (1 - |z.re| / r) := by
  cases keep
  · obtain ⟨i, t, ht, rfl⟩ := ((slopeDetour r s d).mem_support_iff z).mp hz
    rw [eval_slopeDetour]
    split_ifs with hi <;>
      simp only [AffineMap.lineMap_apply_module, Complex.add_re, Complex.add_im,
        Complex.smul_re, Complex.smul_im, smul_eq_mul, mul_zero, add_zero, zero_add]
    · have hx : -r ≤ (1 - t) * -r ∧ (1 - t) * -r ≤ 0 := by
        constructor <;> nlinarith only [ht.1, ht.2, hr]
      refine ⟨⟨hx.1, hx.2.trans hr.le⟩, ?_⟩
      rw [abs_of_nonpos hx.2]
      field_simp [hr.ne']; ring
    · have hx : 0 ≤ t * r ∧ t * r ≤ r := by constructor <;> nlinarith only [ht.1, ht.2, hr]
      refine ⟨⟨by linarith only [hr, hx.1], hx.2⟩, ?_⟩
      rw [abs_of_nonneg hx.1]
      field_simp [hr.ne']; ring
  · obtain ⟨i, t, ht, rfl⟩ := ((line (⟨-r, -r * s⟩ : ℂ) ⟨r, r * s⟩).mem_support_iff z).mp hz
    simp only [eval_line, AffineMap.lineMap_apply_module, Complex.add_re, Complex.add_im,
      Complex.smul_re, Complex.smul_im, smul_eq_mul, hkeep rfl, zero_mul, add_zero]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> nlinarith only [ht.1, ht.2, hr]

private theorem member_tube {r s d ε : ℝ} {keep : Bool} (hr : 0 < r)
    (hkeep : keep = true → d = 0) (hd : |d| < ε)
    {z : ℂ} (hz : z ∈ (member r s d keep).support) :
    z.re ∈ Set.Icc (-r) r ∧ |z.im - s * z.re| < ε := by
  obtain ⟨hx, hy⟩ := member_support hr hkeep hz
  have hw : 0 ≤ 1 - |z.re| / r := sub_nonneg.mpr ((div_le_one hr).mpr (abs_le.mpr hx))
  refine ⟨hx, ?_⟩
  rw [hy, add_sub_cancel_left, abs_mul, abs_of_nonneg hw]
  exact (mul_le_of_le_one_right (abs_nonneg d) (sub_le_self _ (by positivity))).trans_lt hd

private theorem member_first {r s d x : ℝ} {keep : Bool} (hr : 0 < r)
    (hkeep : keep = true → d = 0) (hx : x ∈ Set.Ioo (-r) 0) :
    ∃ t ∈ Set.Ioo (0 : ℝ) 1,
      (member r s d keep).eval 0 t = ⟨x, s * x + d * (1 + x / r)⟩ := by
  cases keep
  · refine ⟨(x + r) / r, ⟨div_pos (by linarith [hx.1]) hr,
      (div_lt_one hr).mpr (by linarith [hx.2])⟩, ?_⟩
    change (slopeDetour r s d).eval 0 _ = _
    simp only [eval_slopeDetour, Fin.val_zero, ↓reduceIte, AffineMap.lineMap_apply_module,
      Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    constructor <;> field_simp [hr.ne'] <;> ring
  · refine ⟨(x + r) / (2 * r), ⟨div_pos (by linarith [hx.1]) (mul_pos two_pos hr),
      (div_lt_one (mul_pos two_pos hr)).mpr (by linarith [hx.2])⟩, ?_⟩
    change (line ⟨-r, -r * s⟩ ⟨r, r * s⟩).eval 0 _ = _
    simp only [eval_line, hkeep rfl, zero_mul, add_zero, AffineMap.lineMap_apply_module,
      Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im,
      smul_eq_mul]
    constructor <;> field_simp [hr.ne'] <;> ring

private theorem member_first_vector (r s d : ℝ) (keep : Bool)
    (hkeep : keep = true → d = 0) :
    (member r s d keep).germ false =
      (if keep then (2 : ℝ) else 1) • (⟨r, r * s + d⟩ : ℂ) := by
  cases keep <;> apply Complex.ext <;>
    simp [member, slopeDetour, germ_append, germ_line, hkeep, Complex.real_smul, two_mul, add_comm]

private theorem contact_abscissa {r s t d e q x y : ℝ} (hr : 0 < r) (hst : s ≠ t)
    (hq : 0 < q) (hd : d - e = (s - t) * q) (hx : x ∈ Set.Icc (-r) r)
    (hs : y = s * x + d * (1 - |x| / r))
    (ht : y = t * x + e * (1 - |x| / r)) : x = -r * q / (r + q) := by
  have hprod : (s - t) * (x + q * (1 - |x| / r)) = 0 := by
    calc
      _ = (s - t) * x + (d - e) * (1 - |x| / r) := by rw [hd]; ring
      _ = 0 := by linarith
  have hzero := (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hst)
  have hneg : x < 0 := lt_of_not_ge fun hnonneg => by
    rw [abs_of_nonneg hnonneg] at hzero
    have hw : 0 ≤ 1 - x / r := sub_nonneg.mpr ((div_le_one hr).mpr hx.2)
    obtain rfl : x = 0 := by linarith only [hzero, hnonneg, mul_nonneg hq.le hw]
    simp [hq.ne'] at hzero
  rw [abs_of_neg hneg] at hzero
  apply (eq_div_iff (by linarith only [hr, hq] : r + q ≠ 0)).mpr
  field_simp [hr.ne'] at hzero
  nlinarith only [hzero]

private theorem pair_separation {r s t d e q : ℝ} (hr : 0 < r) (hst : s ≠ t)
    (hq : 0 < q) (hqr : q < r / 2) (hd : d - e = (s - t) * q)
    (keep keep' : Bool) (hk : keep = true → d = 0) (hk' : keep' = true → e = 0) :
    (∃! z : ℂ, z ∈ (member r s d keep).support ∧ z ∈ (member r t e keep').support) ∧
      (∀ z : ℂ, z ∈ (member r s d keep).support →
        z ∈ (member r t e keep').support →
        -r / 3 < z.re ∧ z.re < 0 ∧
          ∃ u v : ℝ, u ∈ Set.Ioo 0 1 ∧ v ∈ Set.Ioo 0 1 ∧
            (member r s d keep).eval 0 u = z ∧ (member r t e keep').eval 0 v = z) ∧
      ((member r s d keep).germ false).re * ((member r t e keep').germ false).im -
        ((member r s d keep).germ false).im * ((member r t e keep').germ false).re ≠ 0 := by
  let x := -r * q / (r + q)
  let z : ℂ := ⟨x, s * x + d * (1 + x / r)⟩
  have hrq : 0 < r + q := add_pos hr hq
  have hx : -r / 3 < x ∧ x < 0 := ⟨(lt_div_iff₀ hrq).mpr (by nlinarith only [hr, hqr]),
    div_neg_of_neg_of_pos (by nlinarith only [hr, hq]) hrq⟩
  have hxr : x ∈ Set.Ioo (-r) 0 := ⟨by linarith only [hr, hx.1], hx.2⟩
  have hroot : s * x + d * (1 + x / r) = t * x + e * (1 + x / r) := by
    suffices (s - t) * x + (d - e) * (1 + x / r) = 0 by linarith
    rw [hd]
    dsimp only [x]
    field_simp [hr.ne', hrq.ne']
    ring
  obtain ⟨u, hu, hue⟩ : ∃ u ∈ Set.Ioo (0 : ℝ) 1, (member r s d keep).eval 0 u = z :=
    member_first hr hk hxr
  obtain ⟨v, hv, hve⟩ := member_first (s := t) hr hk' hxr
  replace hve : (member r t e keep').eval 0 v = z := hve.trans (Complex.ext rfl hroot.symm)
  have common {w : ℂ} (hw : w ∈ (member r s d keep).support)
      (hw' : w ∈ (member r t e keep').support) : w = z := by
    obtain ⟨hwx, hwy⟩ := member_support hr hk hw
    obtain ⟨_, hwy'⟩ := member_support hr hk' hw'
    have hwre := contact_abscissa hr hst hq hd hwx hwy hwy'
    refine Complex.ext hwre ?_
    dsimp only [z]
    rw [hwy, hwre, abs_of_neg hx.2]
    ring
  refine ⟨⟨z, ⟨hue ▸ (member r s d keep).at_mem_support 0 ⟨hu.1.le, hu.2.le⟩,
      hve ▸ (member r t e keep').at_mem_support 0 ⟨hv.1.le, hv.2.le⟩⟩,
      fun _ hw => common hw.1 hw.2⟩,
    fun _ hw hw' => common hw hw' ▸ ⟨hx.1, hx.2, u, v, hu, hv, hue, hve⟩, ?_⟩
  rw [member_first_vector r s d keep hk, member_first_vector r t e keep' hk']
  simp only [Complex.smul_re, Complex.smul_im, smul_eq_mul]
  have hm (b : Bool) : (if b then (2 : ℝ) else 1) ≠ 0 := by cases b <;> norm_num
  rw [show ∀ m n : ℝ, m * r * (n * (r * t + e)) - m * (r * s + d) * (n * r) =
    m * n * r * (t - s) * (r + q) from fun m n => by linear_combination -(m * n * r) * hd]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (hm _) (hm _)) hr.ne')
    (sub_ne_zero.mpr hst.symm)) hrq.ne'

private noncomputable def lift (a c μ : ℝ) : ℂ →ᵃ[ℝ] ℂ where
  toFun z := ⟨z.re, μ * (z.im + (c - 2 * a) * z.re + a ^ 2 - c * a)⟩
  linear :=
    { toFun := fun z => ⟨z.re, μ * (z.im + (c - 2 * a) * z.re)⟩
      map_add' := by intro z w; apply Complex.ext <;> simp; ring
      map_smul' := by intro t z; apply Complex.ext <;> simp [Complex.real_smul]; ring }
  map_vadd' := by intro z w; apply Complex.ext <;> simp; ring

private theorem lift_parabola (a c μ s : ℝ) :
    lift a c μ (parabolaPoint s) = ⟨s, height a c μ s⟩ := by
  exact Complex.ext rfl (by dsimp [lift, parabolaPoint, height]; ring)

private theorem lift_injective {a c μ : ℝ} (hμ : μ ≠ 0) :
    Function.Injective (lift a c μ) := by
  intro z w h
  have hre : z.re = w.re := (congrArg Complex.re h :)
  exact Complex.ext hre (by simpa [lift, hre, hμ] using congrArg Complex.im h)

private theorem no_middle {a c μ w x y s t u : ℝ} (hμ : μ ≠ 0) (hw : w ≠ 0)
    (hst : s < t) (htu : t < u)
    (hs : y = s * x + w * height a c μ s)
    (ht : y = t * x + w * height a c μ t)
    (hu : y = u * x + w * height a c μ u) : False := by
  let v := (t - s) / (u - s)
  have hus : 0 < u - s := by linarith
  have hv : v ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨(div_pos (sub_pos.mpr hst) hus).le, ((div_lt_one hus).mpr (by linarith)).le⟩
  have hinterp : (1 - v) * s + v * u = t := by
    dsimp only [v]
    field_simp [hus.ne']; ring
  have hd : (1 - v) * height a c μ s + v * height a c μ u = height a c μ t := by
    refine mul_left_cancel₀ hw ?_
    linear_combination ht - (1 - v) * hs - v * hu - x * hinterp
  have hpoint : AffineMap.lineMap (parabolaPoint s) (parabolaPoint u) v = parabolaPoint t :=
    lift_injective hμ <| by
      rw [AffineMap.apply_lineMap, lift_parabola, lift_parabola, lift_parabola]
      exact Complex.ext (by simpa [AffineMap.lineMap_apply_module] using hinterp)
        (by simpa [AffineMap.lineMap_apply_module] using hd)
  have hmem := hpoint ▸ lineMap_mem_segment ℝ (parabolaPoint s) (parabolaPoint u) hv
  exact ((parabolaPoint_mem_segment_iff s u t).mp hmem).elim hst.ne' htu.ne

private theorem no_three {a c μ w x y s t u : ℝ} (hμ : μ ≠ 0) (hw : w ≠ 0)
    (hst : s ≠ t) (hsu : s ≠ u) (htu : t ≠ u)
    (hs : y = s * x + w * height a c μ s)
    (ht : y = t * x + w * height a c μ t)
    (hu : y = u * x + w * height a c μ u) : False := by
  wlog hst' : s < t generalizing s t u
  · exact this hst.symm htu hsu ht hs hu (lt_of_le_of_ne (not_lt.mp hst') hst.symm)
  rcases lt_or_gt_of_ne htu with htu' | hut'
  · exact no_middle hμ hw hst' htu' hs ht hu
  · rcases lt_or_gt_of_ne hsu with hsu' | hus'
    · exact no_middle hμ hw hsu' hut' hs hu ht
    · exact no_middle hμ hw hus' hst' hu hs ht

open Classical in
/-- Distinct finite slopes admit small actual detours with one transverse interior contact
per pair and no triple contact. The optional protected route remains literally one segment.
No neighborhood, placement or global parity-preservation hypothesis is supplied. -/
theorem exists_slopeDetour_separation {ι : Type*} [Finite ι]
    (s : ι → ℝ) (hs : Function.Injective s) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε)
    (fixedIndex : Option ι) :
    ∃ d : ι → ℝ,
      let R : ι → Route := fun i =>
        if fixedIndex = some i then line ⟨-r, -r * s i⟩ ⟨r, r * s i⟩
        else slopeDetour r (s i) (d i)
      (∀ i, (R i).start = ⟨-r, -r * s i⟩ ∧ (R i).finish = ⟨r, r * s i⟩ ∧
        (R i).IsSimple ∧ ∀ z ∈ (R i).support,
          z.re ∈ Set.Icc (-r) r ∧ |z.im - s i * z.re| < ε) ∧
      (∀ f, fixedIndex = some f → d f = 0 ∧
        R f = line ⟨-r, -r * s f⟩ ⟨r, r * s f⟩) ∧
      (∀ i j, i ≠ j → ∃! z : ℂ, z ∈ (R i).support ∧ z ∈ (R j).support) ∧
      (∀ i j, i ≠ j → ∀ z : ℂ, z ∈ (R i).support → z ∈ (R j).support →
        -r / 3 < z.re ∧ z.re < 0 ∧
          ∃ u v : ℝ, u ∈ Set.Ioo 0 1 ∧ v ∈ Set.Ioo 0 1 ∧
            (R i).eval 0 u = z ∧ (R j).eval 0 v = z) ∧
      (∀ i j, i ≠ j →
        ((R i).germ false).re * ((R j).germ false).im -
          ((R i).germ false).im * ((R j).germ false).re ≠ 0) ∧
      (∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ z : ℂ,
        z ∈ (R i).support → z ∈ (R j).support → z ∉ (R k).support) := by
  classical
  let := Fintype.ofFinite ι
  let a := fixedIndex.elim 0 s
  let M := ∑ i, |s i - a|
  let c := 2 * M + 1
  let B := M ^ 2 + c * M
  let Q := 4 * M + 1
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨μ, hμ, hμlt⟩ := exists_between
    (by positivity : 0 < min (ε / (B + 1)) (r / (2 * (Q + 1))))
  have hμε : μ * (B + 1) < ε := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp hμlt).1
  have hμr : μ * (2 * (Q + 1)) < r := (lt_div_iff₀ (by positivity)).mp (lt_min_iff.mp hμlt).2
  let d := fun i => height a c μ (s i)
  let keep := fun i => decide (fixedIndex = some i)
  let R := fun i => member r (s i) (d i) (keep i)
  have hM_i (i : ι) : |s i - a| ≤ M :=
    Finset.single_le_sum (fun j _ => abs_nonneg (s j - a)) (Finset.mem_univ i)
  have hd (i : ι) : |d i| < ε := by
    obtain ⟨h1, h2⟩ := abs_le.mp (hM_i i)
    have hle : |(s i - a) ^ 2 + c * (s i - a)| ≤ B := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hda : |d i| = μ * |(s i - a) ^ 2 + c * (s i - a)| := by
      simp only [d, height, abs_mul, abs_of_pos hμ]
    linarith [hda, mul_le_mul_of_nonneg_left hle hμ.le, hμ, hμε]
  have hkeep (i : ι) (hi : keep i = true) : d i = 0 := by
    simp [d, height, a, of_decide_eq_true hi]
  have hpair (i j : ι) (hij : i ≠ j) := by
    have hi := abs_le.mp (hM_i i)
    have hj := abs_le.mp (hM_i j)
    have hfac : 1 ≤ s i + s j - 2 * a + c ∧ s i + s j - 2 * a + c ≤ Q :=
      ⟨by linarith only [hi.1, hj.1, show c = 2 * M + 1 from rfl],
        by linarith only [hi.2, hj.2, show c = 2 * M + 1 from rfl, show Q = 4 * M + 1 from rfl]⟩
    exact pair_separation hr (hs.ne hij) (mul_pos hμ (by linarith only [hfac.1]))
      (by linarith only [hμ, hμr, mul_le_mul_of_nonneg_left hfac.2 hμ.le])
      (height_sub a c μ (s i) (s j)) (keep i) (keep j) (hkeep i) (hkeep j)
  refine ⟨d, ?_⟩
  rw [show (fun i => if fixedIndex = some i then line ⟨-r, -r * s i⟩ ⟨r, r * s i⟩
      else slopeDetour r (s i) (d i)) = R from funext fun i => by simp [R, member, keep]]
  refine ⟨fun i => ⟨(member_ends r (s i) (d i) (keep i)).1, (member_ends r (s i) (d i) (keep i)).2,
      member_simple hr _ _ _, fun _ hz => member_tube hr (hkeep i) (hd i) hz⟩,
    fun f hf => ⟨by simp [d, height, a, hf], by simp [R, member, keep, hf]⟩,
    fun i j hij => (hpair i j hij).1, fun i j hij => (hpair i j hij).2.1,
    fun i j hij => (hpair i j hij).2.2, fun i j k hij hik hjk z hi hj hk => ?_⟩
  obtain ⟨hx, hz0, _⟩ := (hpair i j hij).2.1 z hi hj
  have hw : 0 < 1 - |z.re| / r := by
    rw [abs_of_neg hz0, sub_pos, div_lt_one hr]
    linarith
  have hsupp {m} (hm : z ∈ (R m).support) :
      z.im = s m * z.re + (1 - |z.re| / r) * height a c μ (s m) := by
    simpa only [d, mul_comm (height a c μ (s m))] using (member_support hr (hkeep m) hm).2
  exact no_three hμ.ne' hw.ne' (hs.ne hij) (hs.ne hik) (hs.ne hjk)
    (hsupp hi) (hsupp hj) (hsupp hk)

end Cslib.Polygonal
