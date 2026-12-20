/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Ring.BooleanRing
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Segment
import CslibFrontier.Foundations.Geometry.SegmentSign
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Order.Field

/-!
# Half-open horizontal ray crossings

A segment contributes to the ray from `z` towards positive real infinity when its
intersection with the horizontal line through `z` lies strictly to the right. The lower
endpoint height is included and the upper endpoint height is excluded, independently of
the orientation of the segment. Horizontal segments contribute nothing.

The crossing test is characterized by actual real affine parameters, including crossings
at the lower endpoint. These are original finite geometric calculations. They do not
assert local constancy of a closed chain's parity or construct colors on graph faces.

For a finite indexed arrangement of nonhorizontal segments, even incidence at every actual
endpoint cancels the endpoint-height jumps of horizontal-ray parity. Consequently parity
is constant on a neighborhood of every point off the selected support, including points
at endpoint heights. Repeated occurrences and both endpoints of each segment are counted.
The same finite cancellation holds for any Boolean weight on endpoint coordinates.
The weaker criterion needs only zero total endpoint jump on the observation ray; global
even incidence supplies this premise. Segment-interior transport uses the same criterion
after removing its observed segment.

This is an original finite parity proof. It supplies no graph face colors or right-side
transport theorem.

Multiplication by a nonzero complex number makes the heights of every two distinct points
in a prescribed finite set different. The multiplier is constructed by avoiding finitely
many forbidden real slopes; no rational-coordinate or existing generic-position assumption
is used. In particular, every nondegenerate segment with ends in the set becomes
nonhorizontal. This is an original finite-avoidance argument.

This is original finite coordinate geometry. The observation and listed segments are
nonhorizontal. Observation endpoints avoid selected closed segments, and selected segment
ends avoid the closed observation. Endpoint-height jumps
are summed with occurrence multiplicity, including simultaneous events and duplicate
segments. The intended application is isolated-interior ray-parity transport.

## Main results

* `Cslib.Polygonal.rayParity_endpoints_add_eq_sum_intersections_of_endpoint_jumps_eq_zero`:
  actual open-intersection parity from endpoint ray colors and local jump cancellation.
* `Cslib.Polygonal.sum_openIntersections_eq_zero_of_even`: even parity between two even
  families of segments with reciprocal endpoint avoidance.

The global objectives of #3091 are complete: polygonal Hanani–Tutte is
`Cslib.Complexity.Graph.PolygonalDrawing.HasRegularContacts.exists_embedding_of_evenCrossings`
and the planar Boolean CSP dichotomy is `Cslib.Complexity.OrderedPolygonalCSPSAT.dichotomy`.
-/

public section

namespace Cslib.Polygonal

/-- The real coordinate where the supporting line of a nonhorizontal segment meets
height `h`. The formula is total; the horizontal case is excluded by `RayCrosses`. -/
@[expose] noncomputable def horizontalIntercept (a b : ℂ) (h : ℝ) : ℝ :=
  a.re + (h - a.im) / (b.im - a.im) * (b.re - a.re)

/-- Crossing of the positive horizontal ray with the lower endpoint height included and
the upper endpoint height excluded. The base point itself is excluded by a strict real
coordinate comparison. Horizontal and degenerate segments never contribute. -/
@[expose] def RayCrosses (a b z : ℂ) : Prop :=
  min a.im b.im ≤ z.im ∧ z.im < max a.im b.im ∧
    z.re < horizontalIntercept a b z.im

/-- A horizontal segment contributes no ray crossing, even at its own height. -/
theorem not_rayCrosses_of_im_eq {a b : ℂ} (hab : a.im = b.im) (z : ℂ) :
    ¬RayCrosses a b z :=
  fun ⟨h1, h2, _⟩ => (h1.trans_lt h2).ne (by rw [hab, min_self, max_self])

/-- A nonhorizontal supporting line has the same intercept after reversing its ends. -/
theorem horizontalIntercept_reverse {a b : ℂ} (hab : a.im ≠ b.im) (h : ℝ) :
    horizontalIntercept b a h = horizontalIntercept a b h := by
  unfold horizontalIntercept
  field_simp [sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hab]
  ring

/-- The half-open convention depends on height, not on the order of the endpoints. -/
theorem rayCrosses_reverse (a b z : ℂ) : RayCrosses b a z ↔ RayCrosses a b z := by
  by_cases hab : a.im = b.im
  · exact iff_of_false (not_rayCrosses_of_im_eq hab.symm z)
      (not_rayCrosses_of_im_eq hab z)
  · simp only [RayCrosses, min_comm b.im a.im, max_comm b.im a.im,
      horizontalIntercept_reverse hab]

/-- At the first endpoint's height, the supporting-line intercept is that endpoint. -/
@[simp] theorem horizontalIntercept_left (a b : ℂ) :
    horizontalIntercept a b a.im = a.re := by
  simp [horizontalIntercept]

/-- At the second endpoint's height, the supporting-line intercept is that endpoint. -/
theorem horizontalIntercept_right {a b : ℂ} (hab : a.im ≠ b.im) :
    horizontalIntercept a b b.im = b.re := by
  rw [← horizontalIntercept_reverse hab, horizontalIntercept_left]

/-- The imaginary coordinate along a real affine segment is affine in its parameter. -/
theorem lineMap_im (a b : ℂ) (t : ℝ) :
    (AffineMap.lineMap a b t).im = a.im + t * (b.im - a.im) := by
  simp only [AffineMap.lineMap_apply_module', Complex.add_im, Complex.real_smul,
    Complex.mul_im, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_mul, add_zero]
  ring

private theorem lineMap_re (a b : ℂ) (t : ℝ) :
    (AffineMap.lineMap a b t).re = a.re + t * (b.re - a.re) := by
  simp only [AffineMap.lineMap_apply_module', Complex.add_re, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- The real coordinate of a point on a nonhorizontal line is its horizontal intercept. -/
theorem lineMap_re_eq_horizontalIntercept {a b : ℂ} (hab : a.im ≠ b.im) (t : ℝ) :
    (AffineMap.lineMap a b t).re = horizontalIntercept a b (AffineMap.lineMap a b t).im := by
  rw [lineMap_im, lineMap_re]
  unfold horizontalIntercept
  rw [show a.im + t * (b.im - a.im) - a.im = t * (b.im - a.im) by ring,
    mul_div_cancel_right₀ t (sub_ne_zero.mpr hab.symm)]

/-- A crossing is an intersection at an actual real segment parameter. The final strict
height inequality is exactly the exclusion of the upper endpoint. No generic-position or
nonhorizontal assumption is hidden: horizontal segments make both sides false. -/
theorem rayCrosses_iff_exists (a b z : ℂ) :
    RayCrosses a b z ↔ ∃ t ∈ Set.Icc (0 : ℝ) 1,
      (AffineMap.lineMap a b t).im = z.im ∧
      z.re < (AffineMap.lineMap a b t).re ∧ z.im < max a.im b.im := by
  by_cases hab : a.im = b.im
  · refine iff_of_false (not_rayCrosses_of_im_eq hab z) fun ⟨t, _, ht, _, hz⟩ => ?_
    simp [lineMap_im, hab] at ht hz
    linarith
  wlog hab' : a.im < b.im generalizing a b
  · rw [← rayCrosses_reverse, max_comm,
      this b a (Ne.symm hab) (lt_of_le_of_ne (not_lt.mp hab') (Ne.symm hab))]
    exact ⟨fun ⟨t, ht, h⟩ => ⟨1 - t, Set.Icc.one_sub_mem ht,
        by simpa only [AffineMap.lineMap_apply_one_sub] using h⟩,
      fun ⟨t, ht, h⟩ => ⟨1 - t, Set.Icc.one_sub_mem ht,
        by simpa only [AffineMap.lineMap_apply_one_sub] using h⟩⟩
  have hden : 0 < b.im - a.im := sub_pos.mpr hab'
  simp only [RayCrosses, min_eq_left hab'.le, max_eq_right hab'.le]
  refine ⟨fun ⟨hlo, hhi, hx⟩ => ?_, fun ⟨t, ht, him, hre, hhi⟩ => ?_⟩
  · refine ⟨(z.im - a.im) / (b.im - a.im),
      ⟨div_nonneg (sub_nonneg.mpr hlo) hden.le, (div_le_one hden).mpr (by linarith)⟩,
      by simp [lineMap_im, div_mul_cancel₀ _ hden.ne'], (lineMap_re a b _).symm ▸ hx, hhi⟩
  · rw [lineMap_im] at him
    have ht' : t = (z.im - a.im) / (b.im - a.im) := (eq_div_iff hden.ne').mpr (by linarith)
    exact ⟨by nlinarith [ht.1], hhi, by simpa only [lineMap_re, ht', horizontalIntercept] using hre⟩

private theorem intercept_lineMap_left {a b : ℂ} (hab : a.im ≠ b.im)
    {t : ℝ} (ht : t ≠ 0) (h : ℝ) :
    horizontalIntercept a (AffineMap.lineMap a b t) h = horizontalIntercept a b h := by
  have hden : b.im - a.im ≠ 0 := sub_ne_zero.mpr hab.symm
  simp only [horizontalIntercept, lineMap_im, lineMap_re, add_sub_cancel_left]
  field_simp [ht, hden]

open Classical in
private theorem decide_rayCrosses_split_of_im_lt {a b : ℂ} (hab : a.im < b.im)
    (z : ℂ) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    decide (RayCrosses a (AffineMap.lineMap a b t) z) +
      decide (RayCrosses (AffineMap.lineMap a b t) b z) = decide (RayCrosses a b z) := by
  rcases ht with ⟨ht0, ht1⟩
  set m := AffineMap.lineMap a b t with hm
  have ham : a.im < m.im := by rw [hm, lineMap_im]; nlinarith
  have hmb : m.im < b.im := by rw [hm, lineMap_im]; nlinarith
  have hleft : horizontalIntercept a m z.im = horizontalIntercept a b z.im :=
    intercept_lineMap_left hab.ne (ne_of_gt ht0) z.im
  have hright : horizontalIntercept m b z.im = horizontalIntercept a b z.im := by
    rw [horizontalIntercept_reverse hmb.ne.symm, hm, ← AffineMap.lineMap_apply_one_sub b a t,
      intercept_lineMap_left hab.ne.symm (sub_ne_zero.mpr ht1.ne.symm),
      horizontalIntercept_reverse hab.ne]
  simp only [RayCrosses, min_eq_left ham.le, min_eq_left hmb.le, min_eq_left hab.le,
    max_eq_right ham.le, max_eq_right hmb.le, max_eq_right hab.le, hleft, hright]
  by_cases hz : z.im < m.im
  · simp [hz, not_le.mpr hz, hz.trans hmb, Bool.add_eq_xor]
  · simp [hz, le_of_not_gt hz, ham.le.trans (le_of_not_gt hz), Bool.add_eq_xor]

open Classical in
/-- Splitting a segment at an interior affine parameter preserves its ray-crossing
parity. If the observation is at the cut height, only the upper half contributes. -/
theorem decide_rayCrosses_split (a b z : ℂ) {t : ℝ} (ht : t ∈ Set.Ioo 0 1) :
    decide (RayCrosses a (AffineMap.lineMap a b t) z) +
      decide (RayCrosses (AffineMap.lineMap a b t) b z) = decide (RayCrosses a b z) := by
  rcases lt_trichotomy a.im b.im with hab | hab | hab
  · exact decide_rayCrosses_split_of_im_lt hab z ht
  · have hm : (AffineMap.lineMap a b t).im = a.im := by simp [lineMap_im, hab]
    simp [not_rayCrosses_of_im_eq hm.symm, not_rayCrosses_of_im_eq (hm.trans hab),
      not_rayCrosses_of_im_eq hab, Bool.add_eq_xor]
  · have ht' : 1 - t ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr ht.2, sub_lt_self _ ht.1⟩
    have h := decide_rayCrosses_split_of_im_lt hab z ht'
    rwa [AffineMap.lineMap_apply_one_sub,
      rayCrosses_reverse (AffineMap.lineMap a b t) b z,
      rayCrosses_reverse a (AffineMap.lineMap a b t) z,
      rayCrosses_reverse a b z, add_comm] at h

private theorem eventually_lt_iff_of_ne {z : ℂ} {f g : ℂ → ℝ} (hf : ContinuousAt f z)
    (hg : ContinuousAt g z) (hne : f z ≠ g z) : ∀ᶠ w in nhds z, f w < g w ↔ f z < g z := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hf.eventually_lt hg hlt).mono fun w hw => iff_of_true hw hlt
  · exact (hg.eventually_lt hf hgt).mono fun w hw => iff_of_false hw.not_gt hgt.not_gt

/-- Away from the endpoint heights and the supporting-line intercept, the ray-crossing
test is constant in a neighborhood. This is a statement about an actual open neighborhood
in the real plane, rather than finitely many test points. It does not handle cancellation
of jumps at the endpoint heights of a closed segment chain. -/
theorem eventually_rayCrosses_iff (a b z : ℂ) (ha : z.im ≠ a.im) (hb : z.im ≠ b.im)
    (hx : z.re ≠ horizontalIntercept a b z.im) :
    ∀ᶠ w in nhds z, RayCrosses a b w ↔ RayCrosses a b z := by
  have hmin : z.im ≠ min a.im b.im := by rcases min_choice a.im b.im with h | h <;> rwa [h]
  have hmax : z.im ≠ max a.im b.im := by rcases max_choice a.im b.im with h | h <;> rwa [h]
  have hcont : Continuous (fun w : ℂ => horizontalIntercept a b w.im) := by
    dsimp [horizontalIntercept]; fun_prop
  have him := Complex.continuous_im.continuousAt (x := z)
  filter_upwards [eventually_lt_iff_of_ne him continuousAt_const hmin,
    eventually_lt_iff_of_ne him continuousAt_const hmax,
    eventually_lt_iff_of_ne Complex.continuous_re.continuousAt hcont.continuousAt hx]
    with w hlo hhi hre
  simp only [RayCrosses, ← not_lt (a := w.im), ← not_lt (a := z.im), hlo, hhi, hre]

/-- At a height in the half-open vertical range, a base point off the actual segment
cannot coincide with the segment's horizontal intercept. -/
theorem intercept_ne_of_not_mem_segment (a b z : ℂ)
    (hlo : min a.im b.im ≤ z.im) (hhi : z.im < max a.im b.im)
    (hz : z ∉ segment ℝ a b) : z.re ≠ horizontalIntercept a b z.im := by
  intro hx
  have hab : a.im ≠ b.im := fun h => (hlo.trans_lt hhi).ne (by rw [h, min_self, max_self])
  obtain ⟨t, ht, him, -, -⟩ :=
    (rayCrosses_iff_exists a b ⟨z.re - 1, z.im⟩).mp ⟨hlo, hhi, (sub_one_lt z.re).trans_eq hx⟩
  have ht' : t = (z.im - a.im) / (b.im - a.im) :=
    (eq_div_iff (sub_ne_zero.mpr hab.symm)).mpr (by linarith [lineMap_im a b t, him])
  have heq : AffineMap.lineMap a b t = z :=
    Complex.ext (by simpa only [lineMap_re, ht', horizontalIntercept] using hx.symm) him
  exact hz (heq ▸ lineMap_mem_segment ℝ a b ht)

/-- Away from the endpoint heights, avoiding the actual segment is enough for local
constancy. Points on extensions of the supporting line are included. -/
theorem eventually_rayCrosses_iff_of_not_mem_segment (a b z : ℂ)
    (ha : z.im ≠ a.im) (hb : z.im ≠ b.im) (hz : z ∉ segment ℝ a b) :
    ∀ᶠ w in nhds z, RayCrosses a b w ↔ RayCrosses a b z := by
  by_cases hlo : z.im < min a.im b.im
  · exact (Complex.continuous_im.continuousAt.eventually_lt continuousAt_const hlo).mono
      fun w hw => iff_of_false (fun h => h.1.not_gt hw) (fun h => h.1.not_gt hlo)
  by_cases hhi : max a.im b.im < z.im
  · exact (continuousAt_const.eventually_lt Complex.continuous_im.continuousAt hhi).mono
      fun w hw => iff_of_false (fun h => h.2.1.not_gt hw) (fun h => h.2.1.not_gt hhi)
  have hne : z.im ≠ max a.im b.im := by rcases max_choice a.im b.im with h | h <;> rwa [h]
  exact eventually_rayCrosses_iff a b z ha hb
    (intercept_ne_of_not_mem_segment a b z (le_of_not_gt hlo)
      (lt_of_le_of_ne (le_of_not_gt hhi) hne) hz)

open Classical in
/-- At an endpoint height of a nonhorizontal segment, its ray bit changes exactly when
that endpoint is to the right of the base point and the observation point moves below the
height. This includes either segment orientation and quantifies over a whole neighborhood.
The base point differs from the endpoint, as witnessed by `hx`. -/
theorem eventually_rayCrosses_endpoint_jump (a b z : ℂ) (hab : a.im ≠ b.im)
    (hz : z.im = a.im) (hx : z.re ≠ a.re) :
    ∀ᶠ w in nhds z,
      (decide (RayCrosses a b w) ^^ decide (RayCrosses a b z)) =
        (decide (z.re < a.re) && !decide (z.im ≤ w.im)) := by
  have hcont : Continuous (fun w : ℂ => horizontalIntercept a b w.im) := by
    dsimp [horizontalIntercept]; fun_prop
  have hcompare : ∀ᶠ w in nhds z, w.re < horizontalIntercept a b w.im ↔ z.re < a.re := by
    simpa only [hz, horizontalIntercept_left] using
      eventually_lt_iff_of_ne (z := z) Complex.continuous_re.continuousAt hcont.continuousAt
        (by simpa only [hz, horizontalIntercept_left] using hx)
  rcases lt_or_gt_of_ne hab with hab | hab
  · have hz' : z.im < b.im := hz ▸ hab
    filter_upwards [hcompare,
      Complex.continuous_im.continuousAt.eventually_lt continuousAt_const hz'] with w hw hwb
    simp only [RayCrosses, hz, min_eq_left hab.le, max_eq_right hab.le, le_refl, hab,
      horizontalIntercept_left, hw, hwb, true_and]
    by_cases hw' : a.im ≤ w.im <;> by_cases hx' : z.re < a.re <;> simp [hw', hx']
  · have hz' : b.im < z.im := hz ▸ hab
    filter_upwards [hcompare,
      continuousAt_const.eventually_lt Complex.continuous_im.continuousAt hz'] with w hw hbw
    simp only [RayCrosses, hz, min_eq_right hab.le, max_eq_left hab.le, lt_irrefl,
      hbw.le, hw, true_and, false_and]
    by_cases hw' : a.im ≤ w.im <;> by_cases hx' : z.re < a.re <;> simp [hw', hx', ← not_le]

open Classical in
/-- The complete local change formula for a nonhorizontal segment off its actual support.
Only endpoints on the positive horizontal ray can contribute jumps; each contributes once,
with its actual occurrence retained. This includes observation points at endpoint heights. -/
theorem eventually_rayCrosses_jump (a b z : ℂ) (hab : a.im ≠ b.im)
    (hz : z ∉ segment ℝ a b) :
    ∀ᶠ w in nhds z,
      (decide (RayCrosses a b w) ^^ decide (RayCrosses a b z)) =
        ((decide (a.im = z.im ∧ z.re < a.re) ^^
          decide (b.im = z.im ∧ z.re < b.re)) && !decide (z.im ≤ w.im)) := by
  have hne (p : ℂ) (hp : p ∈ segment ℝ a b) (him : z.im = p.im) : z.re ≠ p.re :=
    fun hre => hz (Complex.ext hre him ▸ hp)
  by_cases ha : z.im = a.im
  · filter_upwards [eventually_rayCrosses_endpoint_jump a b z hab ha
      (hne a (left_mem_segment ℝ a b) ha)] with w hw
    simpa only [ha, Ne.symm hab, false_and, decide_false, Bool.xor_false, true_and] using hw
  by_cases hb : z.im = b.im
  · filter_upwards [eventually_rayCrosses_endpoint_jump b a z hab.symm hb
      (hne b (right_mem_segment ℝ a b) hb)] with w hw
    simpa only [rayCrosses_reverse, hb, hab, false_and, decide_false,
      Bool.false_xor, true_and] using hw
  · filter_upwards [eventually_rayCrosses_iff_of_not_mem_segment a b z ha hb hz] with w hw
    simp only [hw, Ne.symm ha, Ne.symm hb, false_and, decide_false,
      Bool.false_and, Bool.xor_self]

open Classical in
/-- Boolean parity of the selected indexed segments crossing the positive horizontal ray.
The finite index type retains repeated geometric segments as separate occurrences. -/
@[expose] noncomputable def rayParity {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool) (z : ℂ) : Bool :=
  ∑ i, if RayCrosses (a i) (b i) z then x i else 0

/-- Segment-ray parity is linear over the Boolean ring, retaining occurrence multiplicity. -/
theorem rayParity_add {ι : Type*} [Fintype ι] (a b : ι → ℂ)
    (x y : ι → Bool) (z : ℂ) :
    rayParity a b (x + y) z = (rayParity a b x z ^^ rayParity a b y z) := by
  rw [← Bool.add_eq_xor]
  simp only [rayParity, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by split_ifs <;> simp

/-- The parity of a finite arrangement is constant near any point avoiding all endpoint
heights and supporting lines. No geometry or topology provider is required. Endpoint-height
cancellation for even arrangements is a further statement, not a premise hidden here. -/
theorem eventually_rayParity_eq {ι : Type*} [Fintype ι] (a b : ι → ℂ)
    (x : ι → Bool) (z : ℂ) (ha : ∀ i, z.im ≠ (a i).im) (hb : ∀ i, z.im ≠ (b i).im)
    (hx : ∀ i, z.re ≠ horizontalIntercept (a i) (b i) z.im) :
    ∀ᶠ w in nhds z, rayParity a b x w = rayParity a b x z := by
  classical
  filter_upwards [Filter.eventually_all.mpr (fun i =>
    eventually_rayCrosses_iff (a i) (b i) z (ha i) (hb i) (hx i))] with w hw
  simp only [rayParity, hw]

end Cslib.Polygonal

/-! ### Local constancy of ray parity for even segment arrangements -/

namespace Cslib.Polygonal

open Classical in
/-- A Boolean observation summed over all selected ends of an even arrangement cancels.
Endpoints at the same coordinate are combined with their full occurrence multiplicity. -/
theorem sum_endpointWeights_eq_zero {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool)
    (heven : ∀ p : ℂ, (∑ i, ((if a i = p then x i else 0) +
      (if b i = p then x i else 0))) = false) (f : ℂ → Bool) :
    (∑ i, x i * (f (a i) + f (b i))) = 0 := by
  classical
  let endpoint (p : ι × Bool) : ℂ := if p.2 then b p.1 else a p.1
  have hfiber (p : ℂ) :
      (∑ i : ι × Bool, if endpoint i = p then x i.1 else 0) = 0 := by
    simpa only [Fintype.sum_prod_type, Fintype.sum_bool, endpoint,
      Bool.false_eq_true, ↓reduceIte, add_comm, Bool.zero_eq_false] using heven p
  have hsum : (∑ i : ι × Bool, x i.1 * f (endpoint i)) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image endpoint) (g := endpoint)
      (fun i _ => Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [Finset.sum_filter]
    conv_rhs => rw [← zero_mul (f p), ← hfiber p, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by split_ifs with h <;> simp [h]
  simpa only [Fintype.sum_prod_type, Fintype.sum_bool, endpoint,
    Bool.false_eq_true, ↓reduceIte, ← mul_add, add_comm] using hsum

open Classical in
/-- The sum of the endpoint-height jumps vanishes for an even finite arrangement.
All actual occurrences are retained, including coincident endpoints. -/
theorem sum_rayParity_endpoint_jumps_eq_zero {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool)
    (heven : ∀ p : ℂ, (∑ i, ((if a i = p then x i else 0) +
      (if b i = p then x i else 0))) = false) (z : ℂ) :
    (∑ i, x i * (decide ((a i).im = z.im ∧ z.re < (a i).re) +
      decide ((b i).im = z.im ∧ z.re < (b i).re))) = 0 :=
  sum_endpointWeights_eq_zero a b x heven (fun p => decide (p.im = z.im ∧ z.re < p.re))

open Classical in
private theorem rayParity_add_eq_sum {ι : Type*} [Fintype ι] (a b : ι → ℂ) (x : ι → Bool)
    (z w : ℂ) :
    rayParity a b x z + rayParity a b x w =
      ∑ i, x i * (decide (RayCrosses (a i) (b i) z) + decide (RayCrosses (a i) (b i) w)) := by
  classical
  simp only [rayParity, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hz : RayCrosses (a i) (b i) z <;> by_cases hw : RayCrosses (a i) (b i) w <;>
    simp [hz, hw, Bool.add_eq_xor, Bool.mul_eq_and, Bool.zero_eq_false]

open Classical in
/-- Local cancellation requires only zero total endpoint jump on the observation ray.
Unlike global evenness, this condition is preserved when a segment whose endpoint heights
are different from the observation height is removed. -/
theorem eventually_rayParity_eq_of_endpoint_jumps_eq_zero {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool) (hheight : ∀ i, (a i).im ≠ (b i).im)
    (z : ℂ) (hz : ∀ i, x i = true → z ∉ segment ℝ (a i) (b i))
    (hjump : (∑ i, x i * (decide ((a i).im = z.im ∧ z.re < (a i).re) +
      decide ((b i).im = z.im ∧ z.re < (b i).re))) = 0) :
    ∀ᶠ w in nhds z, rayParity a b x w = rayParity a b x z := by
  classical
  have hi (i : ι) : ∀ᶠ w in nhds z,
      x i * (decide (RayCrosses (a i) (b i) w) + decide (RayCrosses (a i) (b i) z)) =
        x i * (decide ((a i).im = z.im ∧ z.re < (a i).re) +
          decide ((b i).im = z.im ∧ z.re < (b i).re)) * !decide (z.im ≤ w.im) := by
    by_cases hx : x i = true
    · filter_upwards [eventually_rayCrosses_jump (a i) (b i) z (hheight i) (hz i hx)] with w hw
      simpa only [← Bool.add_eq_xor, ← Bool.mul_eq_and, mul_assoc] using congrArg (x i * ·) hw
    · exact Filter.Eventually.of_forall fun _ =>
        by simp [Bool.eq_false_iff.mpr hx, Bool.mul_eq_and]
  filter_upwards [Filter.eventually_all.mpr hi] with w hw
  apply (BooleanRing.add_eq_zero' _ _).mp
  rw [rayParity_add_eq_sum]
  simp only [hw, ← Finset.sum_mul, hjump, zero_mul]

/-- Even incidence at each actual endpoint cancels all endpoint-height jumps. The
nonhorizontal hypothesis is explicit, and the base point avoids every selected segment.
No simplicity, connectedness, degree bound or general-position condition on the endpoint
positions is required. In particular different endpoints may be the same point. -/
theorem eventually_rayParity_eq_of_even {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool) (hheight : ∀ i, (a i).im ≠ (b i).im)
    (heven : ∀ p : ℂ, (∑ i, ((if a i = p then x i else 0) +
      (if b i = p then x i else 0))) = false)
    (z : ℂ) (hz : ∀ i, x i = true → z ∉ segment ℝ (a i) (b i)) :
    ∀ᶠ w in nhds z, rayParity a b x w = rayParity a b x z :=
  eventually_rayParity_eq_of_endpoint_jumps_eq_zero a b x hheight z hz
    (sum_rayParity_endpoint_jumps_eq_zero a b x heven z)

end Cslib.Polygonal

/-! ### A generic ray direction for finite planar data -/

namespace Cslib.Polygonal

/-- A complex rotation and positive scaling separates the heights of all distinct points
of any finite set. Coincident listed occurrences require no separation and remain coincident. -/
theorem exists_mul_im_injOn (s : Finset ℂ) :
    ∃ u : ℂ, u ≠ 0 ∧ Set.InjOn (fun z => (u * z).im) (↑s : Set ℂ) := by
  classical
  let bad := (s ×ˢ s).image (fun p => (p.2.im - p.1.im) / (p.1.re - p.2.re))
  obtain ⟨m, hm⟩ := bad.exists_notMem
  refine ⟨⟨1, m⟩, fun h => one_ne_zero (congrArg Complex.re h), fun a ha b hb h => ?_⟩
  simp only [Complex.mul_im, one_mul] at h
  by_cases hre : a.re = b.re
  · exact Complex.ext hre (by rw [hre] at h; linarith)
  · refine (hm (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, ?_⟩)).elim
    exact ((eq_div_iff (sub_ne_zero.mpr hre)).mpr (by linarith)).symm

end Cslib.Polygonal

/-! ### Intersection parity along a straight observation segment -/

namespace Cslib.Polygonal

private noncomputable def heightMap (a b : ℂ) : ℝ →ᵃ[ℝ] ℂ :=
  (AffineMap.lineMap a b).comp
    ((b.im - a.im)⁻¹ • (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ a.im))

private theorem heightMap_left (a b : ℂ) : heightMap a b a.im = a := by
  simp [heightMap]

private theorem heightMap_right {a b : ℂ} (hab : a.im ≠ b.im) :
    heightMap a b b.im = b := by
  change AffineMap.lineMap a b ((b.im - a.im)⁻¹ * (b.im - a.im)) = b
  rw [inv_mul_cancel₀ (sub_ne_zero.mpr hab.symm), AffineMap.lineMap_apply_one]

private theorem heightMap_im {a b : ℂ} (hab : a.im ≠ b.im) (h : ℝ) :
    (heightMap a b h).im = h := by
  change (AffineMap.lineMap a b ((b.im - a.im)⁻¹ * (h - a.im))).im = h
  rw [lineMap_im]
  field_simp [sub_ne_zero.mpr hab.symm]; ring

private theorem heightMap_re (a b : ℂ) (h : ℝ) :
    (heightMap a b h).re = horizontalIntercept a b h := by
  change Complex.reCLM.toLinearMap.toAffineMap
    (AffineMap.lineMap a b ((b.im - a.im)⁻¹ * (h - a.im))) = _
  rw [AffineMap.apply_lineMap]
  change AffineMap.lineMap a.re b.re ((b.im - a.im)⁻¹ * (h - a.im)) = _
  rw [AffineMap.lineMap_apply_ring']
  simp only [horizontalIntercept, div_eq_mul_inv]; ring

private theorem mem_heightMap_image_iff {a b : ℂ} (hab : a.im ≠ b.im)
    (S : Set ℝ) (z : ℂ) :
    z ∈ heightMap a b '' S ↔ z.im ∈ S ∧ z.re = horizontalIntercept a b z.im := by
  refine ⟨?_, fun ⟨hz, hre⟩ =>
    ⟨z.im, hz, Complex.ext ((heightMap_re a b z.im).trans hre.symm) (heightMap_im hab _)⟩⟩
  rintro ⟨h, hh, rfl⟩
  simpa only [heightMap_im hab, heightMap_re, and_true] using hh

private theorem mem_segment_height_iff {a b : ℂ} (hab : a.im < b.im) (z : ℂ) :
    z ∈ segment ℝ a b ↔
      z.im ∈ Set.Icc a.im b.im ∧ z.re = horizontalIntercept a b z.im := by
  have himage := image_segment ℝ (heightMap a b) a.im b.im
  rw [heightMap_left, heightMap_right hab.ne] at himage
  rw [← himage, mem_heightMap_image_iff hab.ne, segment_eq_Icc hab.le]

/-- A height in the half-open range of a segment has its intercept on the closed segment. -/
theorem horizontalIntercept_mem_segment {a b : ℂ} {h : ℝ}
    (hh : h ∈ Set.Ico (min a.im b.im) (max a.im b.im)) :
    (⟨horizontalIntercept a b h, h⟩ : ℂ) ∈ segment ℝ a b := by
  have hne : a.im ≠ b.im := fun he => (hh.1.trans_lt hh.2).ne (by rw [he, min_self, max_self])
  wlog hab : a.im < b.im generalizing a b
  · rw [segment_symm, ← horizontalIntercept_reverse hne]
    exact this (by simpa only [min_comm, max_comm] using hh) hne.symm
      (lt_of_le_of_ne (not_lt.mp hab) hne.symm)
  rw [Set.mem_Ico, min_eq_left hab.le, max_eq_right hab.le] at hh
  exact (mem_segment_height_iff hab _).mpr ⟨⟨hh.1, hh.2.le⟩, rfl⟩

private theorem mem_openSegment_height_iff {a b : ℂ} (hab : a.im < b.im) (z : ℂ) :
    z ∈ openSegment ℝ a b ↔
      z.im ∈ Set.Ioo a.im b.im ∧ z.re = horizontalIntercept a b z.im := by
  have himage := image_openSegment ℝ (heightMap a b) a.im b.im
  rw [heightMap_left, heightMap_right hab.ne] at himage
  rw [← himage, mem_heightMap_image_iff hab.ne, openSegment_eq_Ioo hab]

-- The observation's height boundary is deliberately Ioc, opposite to RayCrosses' Ico.
private def Sweep (c d p : ℂ) : Prop :=
  (min c.im d.im < p.im ∧ p.im ≤ max c.im d.im) ∧
    horizontalIntercept c d p.im < p.re

private theorem sweep_reverse {c d : ℂ} (hcd : c.im ≠ d.im) (p : ℂ) :
    Sweep d c p ↔ Sweep c d p := by
  simp only [Sweep, min_comm d.im c.im, max_comm d.im c.im,
    horizontalIntercept_reverse hcd]

private theorem interval_boundary_parity (A B C D : ℝ) (hAB : A < B) (hCD : C < D)
    (f : ℝ → Bool) :
    (if A ≤ C ∧ C < B then f C else 0) +
        (if A ≤ D ∧ D < B then f D else 0) +
        (if C < A ∧ A ≤ D then f A else 0) +
        (if C < B ∧ B ≤ D then f B else 0) =
      if max A C < min B D then f (max A C) + f (min B D) else 0 := by
  simp only [Bool.add_eq_xor, Bool.zero_eq_false]
  grind

private noncomputable def differenceMap (a b c d : ℂ) : ℝ →ᵃ[ℝ] ℝ :=
  Complex.reCLM.toLinearMap.toAffineMap.comp (heightMap a b) -
    Complex.reCLM.toLinearMap.toAffineMap.comp (heightMap c d)

private theorem differenceMap_apply (a b c d : ℂ) (h : ℝ) :
    differenceMap a b c d h = horizontalIntercept a b h - horizontalIntercept c d h := by
  change (heightMap a b h).re - (heightMap c d h).re = _
  rw [heightMap_re, heightMap_re]

private theorem common_open_iff {a b c d : ℂ} (hab : a.im < b.im) (hcd : c.im < d.im) :
    (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty ↔
      ∃ h ∈ Set.Ioo (max a.im c.im) (min b.im d.im), differenceMap a b c d h = 0 := by
  simp only [Set.mem_Ioo, max_lt_iff, lt_min_iff, differenceMap_apply, sub_eq_zero]
  refine ⟨fun ⟨z, hz1, hz2⟩ => ?_, fun ⟨h, ⟨⟨ha, hc⟩, ⟨hb, hd⟩⟩, hf⟩ => ?_⟩
  · obtain ⟨⟨ha, hb⟩, hre1⟩ := (mem_openSegment_height_iff hab z).mp hz1
    obtain ⟨⟨hc, hd⟩, hre2⟩ := (mem_openSegment_height_iff hcd z).mp hz2
    exact ⟨z.im, ⟨⟨ha, hc⟩, ⟨hb, hd⟩⟩, hre1.symm.trans hre2⟩
  · have him := heightMap_im hab.ne h
    exact ⟨heightMap a b h,
      (mem_openSegment_height_iff hab _).mpr ⟨him.symm ▸ ⟨ha, hb⟩, him.symm ▸ heightMap_re a b h⟩,
      (mem_openSegment_height_iff hcd _).mpr
        ⟨him.symm ▸ ⟨hc, hd⟩, him.symm ▸ (heightMap_re a b h).trans hf⟩⟩

private theorem difference_boundary_ne_zero {a b c d : ℂ}
    (hab : a.im < b.im) (hcd : c.im < d.im)
    (ha : a ∉ segment ℝ c d) (hb : b ∉ segment ℝ c d)
    (hc : c ∉ segment ℝ a b) (hd : d ∉ segment ℝ a b)
    {h : ℝ} (hAB : h ∈ Set.Icc a.im b.im) (hCD : h ∈ Set.Icc c.im d.im)
    (hend : h = a.im ∨ h = b.im ∨ h = c.im ∨ h = d.im) :
    differenceMap a b c d h ≠ 0 := by
  intro hz
  rw [differenceMap_apply, sub_eq_zero] at hz
  have heq : heightMap a b h = heightMap c d h :=
    Complex.ext ((heightMap_re a b h).trans (hz.trans (heightMap_re c d h).symm))
      ((heightMap_im hab.ne h).trans (heightMap_im hcd.ne h).symm)
  have hmAB : heightMap a b h ∈ segment ℝ a b := by
    simpa only [mem_segment_height_iff hab, heightMap_im hab.ne, heightMap_re, and_true] using hAB
  have hmCD : heightMap a b h ∈ segment ℝ c d := by
    simpa only [mem_segment_height_iff hcd, heightMap_im hab.ne, heightMap_re] using ⟨hCD, hz⟩
  rcases hend with rfl | rfl | rfl | rfl
  exacts [ha (heightMap_left a b ▸ hmCD), hb (heightMap_right hab.ne ▸ hmCD),
    hc (heightMap_left c d ▸ heq ▸ hmAB), hd (heightMap_right hcd.ne ▸ heq ▸ hmAB)]

open Classical in
private theorem common_open_indicator {a b c d : ℂ}
    (hab : a.im < b.im) (hcd : c.im < d.im)
    (ha : a ∉ segment ℝ c d) (hb : b ∉ segment ℝ c d)
    (hc : c ∉ segment ℝ a b) (hd : d ∉ segment ℝ a b) :
    decide ((openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty) =
      if max a.im c.im < min b.im d.im then
        decide (0 < differenceMap a b c d (max a.im c.im)) +
          decide (0 < differenceMap a b c d (min b.im d.im))
      else 0 := by
  classical
  let L := max a.im c.im
  let H := min b.im d.im
  by_cases hLH : L < H
  · have hL := difference_boundary_ne_zero hab hcd ha hb hc hd
      ⟨le_max_left _ _, (hLH.trans_le (min_le_left _ _)).le⟩
      ⟨le_max_right _ _, (hLH.trans_le (min_le_right _ _)).le⟩
      ((max_choice a.im c.im).imp id (Or.inr ∘ Or.inl))
    have hH := difference_boundary_ne_zero hab hcd ha hb hc hd
      ⟨((le_max_left _ _).trans_lt hLH).le, min_le_left _ _⟩
      ⟨((le_max_right _ _).trans_lt hLH).le, min_le_right _ _⟩
      ((min_choice b.im d.im).elim (Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr))
    have hroot : (∃ h ∈ Set.Ioo L H, differenceMap a b c d h = 0) ↔
        0 ∈ openSegment ℝ (differenceMap a b c d L) (differenceMap a b c d H) := by
      simp only [← image_openSegment ℝ (differenceMap a b c d) L H, Set.mem_image,
        openSegment_eq_Ioo hLH]
    rw [common_open_iff hab hcd, hroot, Cslib.zero_mem_openSegment_iff_xor_pos hL hH,
      ite_eq_left hLH]
    by_cases hposL : 0 < differenceMap a b c d L <;>
      by_cases hposH : 0 < differenceMap a b c d H <;>
      simp [hposL, hposH, Xor, L, H, Bool.add_eq_xor]
  · simp only [show ¬(openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty from fun hz =>
        let ⟨_, hh, _⟩ := (common_open_iff hab hcd).mp hz
        hLH (hh.1.trans hh.2),
      decide_false, ite_eq_right (show ¬max a.im c.im < min b.im d.im from hLH), Bool.zero_eq_false]

open Classical in
private theorem sweep_identity_ordered {a b c d : ℂ}
    (hab : a.im < b.im) (hcd : c.im < d.im)
    (ha : a ∉ segment ℝ c d) (hb : b ∉ segment ℝ c d)
    (hc : c ∉ segment ℝ a b) (hd : d ∉ segment ℝ a b) :
    decide (RayCrosses a b d) + decide (RayCrosses a b c) =
      decide ((openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty) +
        decide (Sweep c d a) + decide (Sweep c d b) := by
  classical
  let f : ℝ → Bool := fun h => decide (0 < differenceMap a b c d h)
  have hR {z : ℂ} (hz : horizontalIntercept c d z.im = z.re) :
      decide (RayCrosses a b z) = if a.im ≤ z.im ∧ z.im < b.im then f z.im else 0 := by
    by_cases h : a.im ≤ z.im ∧ z.im < b.im <;>
      simp [RayCrosses, min_eq_left hab.le, max_eq_right hab.le, ← and_assoc,
        differenceMap_apply, hz, sub_pos, h, f, Bool.zero_eq_false]
  have hS {z : ℂ} (hz : horizontalIntercept a b z.im = z.re) :
      decide (Sweep c d z) = if c.im < z.im ∧ z.im ≤ d.im then f z.im else 0 := by
    by_cases h : c.im < z.im ∧ z.im ≤ d.im <;>
      simp [Sweep, min_eq_left hcd.le, max_eq_right hcd.le, differenceMap_apply,
        hz, sub_pos, h, f, Bool.zero_eq_false]
  have hboundary := interval_boundary_parity a.im b.im c.im d.im hab hcd f
  rw [← hR (horizontalIntercept_left c d), ← hR (horizontalIntercept_right hcd.ne),
    ← hS (horizontalIntercept_left a b), ← hS (horizontalIntercept_right hab.ne),
    ← common_open_indicator hab hcd ha hb hc hd] at hboundary
  simpa [add_assoc, add_comm, add_left_comm, BooleanRing.add_self] using
    congrArg (· + (decide (Sweep c d a) + decide (Sweep c d b))) hboundary

open Classical in
private theorem sweep_identity {a b c d : ℂ}
    (hab : a.im ≠ b.im) (hcd : c.im ≠ d.im)
    (ha : a ∉ segment ℝ c d) (hb : b ∉ segment ℝ c d)
    (hc : c ∉ segment ℝ a b) (hd : d ∉ segment ℝ a b) :
    decide (RayCrosses a b d) + decide (RayCrosses a b c) =
      decide ((openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty) +
        decide (Sweep c d a) + decide (Sweep c d b) := by
  wlog hab' : a.im < b.im generalizing a b
  · simpa [rayCrosses_reverse, openSegment_symm, add_comm, add_left_comm, add_assoc] using
      this hab.symm hb ha (segment_symm ℝ a b ▸ hc) (segment_symm ℝ a b ▸ hd)
        (lt_of_le_of_ne (not_lt.mp hab') hab.symm)
  wlog hcd' : c.im < d.im generalizing c d
  · simpa [openSegment_symm, sweep_reverse hcd.symm, add_comm] using
      this hcd.symm (segment_symm ℝ c d ▸ ha) (segment_symm ℝ c d ▸ hb) hd hc
        (lt_of_le_of_ne (not_lt.mp hcd') hcd.symm)
  exact sweep_identity_ordered hab' hcd' ha hb hc hd

open Classical in
private theorem weighted_sweeps_ordered {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool) {c d : ℂ} (hcd : c.im < d.im)
    (hjump : ∀ z ∈ segment ℝ c d,
      (∑ i, x i * (decide ((a i).im = z.im ∧ z.re < (a i).re) +
        decide ((b i).im = z.im ∧ z.re < (b i).re))) = 0) :
    (∑ i, x i * (decide (Sweep c d (a i)) + decide (Sweep c d (b i)))) = 0 := by
  classical
  let endpoint (j : ι × Bool) : ℂ := if j.2 then b j.1 else a j.1
  have hsum : (∑ j : ι × Bool, x j.1 * decide (Sweep c d (endpoint j))) = 0 := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
      (t := Finset.univ.image fun j : ι × Bool => (endpoint j).im) (g := fun j => (endpoint j).im)
      fun j _ => Finset.mem_image_of_mem _ (Finset.mem_univ j)]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [Finset.sum_filter]
    by_cases hwindow : c.im < h ∧ h ≤ d.im
    · have hJ : (∑ j : ι × Bool, x j.1 *
          decide ((endpoint j).im = h ∧ (heightMap c d h).re < (endpoint j).re)) = 0 := by
        simpa only [Fintype.sum_prod_type, Fintype.sum_bool, endpoint, Bool.false_eq_true,
          ↓reduceIte, heightMap_im hcd.ne, ← mul_add, add_comm] using hjump (heightMap c d h)
            (by simpa only [mem_segment_height_iff hcd, heightMap_im hcd.ne, heightMap_re,
              Set.mem_Icc, and_true] using ⟨hwindow.1.le, hwindow.2⟩)
      exact (Finset.sum_congr rfl fun j _ => by
        by_cases heq : (endpoint j).im = h <;>
          simp [heq, Sweep, min_eq_left hcd.le, max_eq_right hcd.le, hwindow.1, hwindow.2,
            heightMap_re, Bool.mul_eq_and, Bool.zero_eq_false]).trans hJ
    · exact Finset.sum_eq_zero fun j _ => by
        by_cases heq : (endpoint j).im = h <;>
          simp [heq, Sweep, min_eq_left hcd.le, max_eq_right hcd.le, hwindow,
            Bool.mul_eq_and, Bool.zero_eq_false]
  simpa only [Fintype.sum_prod_type, Fintype.sum_bool, endpoint,
    Bool.false_eq_true, ↓reduceIte, ← mul_add, add_comm] using hsum

open Classical in
private theorem weighted_sweeps_eq_zero {ι : Type*} [Fintype ι]
    (a b : ι → ℂ) (x : ι → Bool) {c d : ℂ} (hcd : c.im ≠ d.im)
    (hjump : ∀ z ∈ segment ℝ c d,
      (∑ i, x i * (decide ((a i).im = z.im ∧ z.re < (a i).re) +
        decide ((b i).im = z.im ∧ z.re < (b i).re))) = 0) :
    (∑ i, x i * (decide (Sweep c d (a i)) + decide (Sweep c d (b i)))) = 0 := by
  rcases lt_or_gt_of_ne hcd with hcd | hcd
  · exact weighted_sweeps_ordered a b x hcd hjump
  · simpa only [sweep_reverse hcd.ne.symm] using weighted_sweeps_ordered a b x hcd fun z hz =>
      hjump z (by simpa only [segment_symm] using hz)

open Classical in
/-- Endpoint ray-parity difference equals the indexed Boolean sum of actual open
intersections with a straight observation segment when endpoint-height jumps cancel
throughout its closed support. Occurrences are counted separately, even at simultaneous
contacts or for duplicate geometric segments. No simplicity or no-triple premise is used.
No separate determinant or generic-position premise is needed. -/
theorem rayParity_endpoints_add_eq_sum_intersections_of_endpoint_jumps_eq_zero
    {ι : Type*} [Fintype ι] (a b : ι → ℂ) (x : ι → Bool) (c d : ℂ)
    (hheight : ∀ i, (a i).im ≠ (b i).im) (hcd : c.im ≠ d.im)
    (hc : ∀ i, x i = true → c ∉ segment ℝ (a i) (b i))
    (hd : ∀ i, x i = true → d ∉ segment ℝ (a i) (b i))
    (ha : ∀ i, x i = true → a i ∉ segment ℝ c d)
    (hb : ∀ i, x i = true → b i ∉ segment ℝ c d)
    (hjump : ∀ z ∈ segment ℝ c d,
      (∑ i, x i * (decide ((a i).im = z.im ∧ z.re < (a i).re) +
        decide ((b i).im = z.im ∧ z.re < (b i).re))) = 0) :
    rayParity a b x d + rayParity a b x c =
      ∑ i, x i * decide ((openSegment ℝ (a i) (b i) ∩ openSegment ℝ c d).Nonempty) := by
  classical
  have hi (i : ι) : x i * (decide (RayCrosses (a i) (b i) d) +
        decide (RayCrosses (a i) (b i) c)) =
      x i * decide ((openSegment ℝ (a i) (b i) ∩ openSegment ℝ c d).Nonempty) +
        x i * (decide (Sweep c d (a i)) + decide (Sweep c d (b i))) := by
    by_cases hx : x i = true
    · rw [sweep_identity (hheight i) hcd (ha i hx) (hb i hx) (hc i hx) (hd i hx)]
      simp only [mul_add, add_assoc]
    · simp [Bool.eq_false_iff.mpr hx, Bool.mul_eq_and, Bool.zero_eq_false]
  rw [rayParity_add_eq_sum]
  simp only [hi, Finset.sum_add_distrib, weighted_sweeps_eq_zero a b x hcd hjump, add_zero]

open Classical in
/-- Two even nonhorizontal arrangements have even indexed open-intersection parity when
the ends of each selected segment avoid the selected closed segments of the other family.
The arrangements may have several components, repeated pieces or concurrent contacts. -/
theorem sum_openIntersections_eq_zero_of_even {ι κ : Type*} [Fintype ι] [Fintype κ]
    (a b : ι → ℂ) (c d : κ → ℂ) (x : ι → Bool) (y : κ → Bool)
    (hab : ∀ i, (a i).im ≠ (b i).im) (hcd : ∀ j, (c j).im ≠ (d j).im)
    (havoid : ∀ i j, x i = true → y j = true →
      a i ∉ segment ℝ (c j) (d j) ∧ b i ∉ segment ℝ (c j) (d j) ∧
      c j ∉ segment ℝ (a i) (b i) ∧ d j ∉ segment ℝ (a i) (b i))
    (hx : ∀ p : ℂ, (∑ i, ((if a i = p then x i else 0) +
      (if b i = p then x i else 0))) = false)
    (hy : ∀ p : ℂ, (∑ j, ((if c j = p then y j else 0) +
      (if d j = p then y j else 0))) = false) :
    (∑ j, y j * ∑ i, x i * decide ((openSegment ℝ (a i) (b i) ∩
      openSegment ℝ (c j) (d j)).Nonempty)) = 0 := by
  classical
  refine (Finset.sum_congr rfl fun j _ => ?_).trans
    (by simpa only [add_comm] using sum_endpointWeights_eq_zero c d y hy (rayParity a b x))
  by_cases hsel : y j = true
  · rw [← rayParity_endpoints_add_eq_sum_intersections_of_endpoint_jumps_eq_zero a b x _ _ hab
      (hcd j) (fun i hi => (havoid i j hi hsel).2.2.1) (fun i hi => (havoid i j hi hsel).2.2.2)
      (fun i hi => (havoid i j hi hsel).1) (fun i hi => (havoid i j hi hsel).2.1)
      (fun z _ => sum_rayParity_endpoint_jumps_eq_zero a b x hx z), add_comm]
  · rw [Bool.eq_false_iff.mpr hsel, ← Bool.zero_eq_false, zero_mul, zero_mul]

end Cslib.Polygonal
