/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.AngleOrder
public import CslibFrontier.Foundations.Geometry.Polygonal.Germs
public import CslibFrontier.Foundations.Geometry.Polygonal.Segment
public import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Circular order for moving local fan centers

Moving the center anywhere inside a circle preserves the literal circular order of its
distinct boundary ports. The proof uses local real representatives and convex connectedness
of the ball. The cut of the turn can be anywhere; no principal-argument branch or
rational-coordinate hypothesis is imposed. No ambient map or PL transport is assumed.

From any point strictly inside a real planar ball, the segments to distinct points on its
boundary meet only at that interior point. In particular their outgoing arguments are
distinct. Neither the interior point nor the circle is required to have rational coordinates.

An affine real coordinate separates two such fans and their connector when each block lies
strictly beyond its own fan center. These are direct statements about all real parameters;
they do not assert that a given circular block has such separating data.

Nonhorizontal vectors have real angular representatives strictly inside one turn.
Within either open half-plane their order is the sign of the real planar determinant.
The cut is auxiliary; the resulting circular order is the existing order on `Real.Angle`.
-/

public section

namespace Cslib.Polygonal

private theorem lineMap_mem_ball {z a b : ℂ} {ρ t : ℝ}
    (ha : a ∈ Metric.ball z ρ) (hb : b ∈ Metric.closedBall z ρ)
    (ht : t ∈ Set.Ico 0 1) : AffineMap.lineMap a b t ∈ Metric.ball z ρ := by
  have hρ : ρ ≠ 0 := ne_of_gt ((dist_nonneg : 0 ≤ dist a z).trans_lt ha)
  rw [← interior_closedBall z hρ] at ha ⊢
  rw [AffineMap.lineMap_apply_module]
  exact (convex_closedBall z ρ).combo_interior_self_mem_interior ha hb
    (sub_pos.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- A spoke from an interior point meets the cut circle only at its boundary end.
The parameter is an arbitrary real number in the full unit interval. -/
theorem lineMap_sphere_parameter {z a b : ℂ} {ρ t : ℝ}
    (ha : a ∈ Metric.ball z ρ) (hb : b ∈ Metric.sphere z ρ)
    (ht : t ∈ Set.Icc 0 1) (hp : AffineMap.lineMap a b t ∈ Metric.sphere z ρ) :
    t = 1 := by
  by_contra hne
  exact ne_of_lt (lineMap_mem_ball ha (Metric.sphere_subset_closedBall hb)
    ⟨ht.1, lt_of_le_of_ne ht.2 hne⟩) (Metric.mem_sphere.mp hp)

/-- Two different boundary ports of a round ball have spokes meeting only at their
common interior center. No bound on the angular span of the ports is needed. -/
theorem fan_contact {z a p q : ℂ} {ρ s t : ℝ}
    (ha : a ∈ Metric.ball z ρ) (hp : p ∈ Metric.sphere z ρ)
    (hq : q ∈ Metric.sphere z ρ) (hpq : p ≠ q)
    (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (heq : AffineMap.lineMap a p s = AffineMap.lineMap a q t) : s = 0 ∧ t = 0 := by
  wlog hst : s ≤ t generalizing p q s t
  · exact (this hq hp hpq.symm ht hs heq.symm (le_of_not_ge hst)).symm
  have ht0 : t = 0 := by
    by_contra ht0
    have htpos : 0 < t := lt_of_le_of_ne (hs.1.trans hst) (Ne.symm ht0)
    have hvec : s • (p - a) = t • (q - a) := by
      simpa only [AffineMap.lineMap_apply_module', add_left_inj] using heq
    have hparam : AffineMap.lineMap a p (s / t) = q := by
      rw [AffineMap.lineMap_apply_module', div_eq_inv_mul, mul_smul, hvec,
        inv_smul_smul₀ htpos.ne', sub_add_cancel]
    rw [lineMap_sphere_parameter ha hp ⟨div_nonneg hs.1 htpos.le, (div_le_one htpos).mpr hst⟩
      (hparam ▸ hq), AffineMap.lineMap_apply_one] at hparam
    exact hpq hparam
  exact ⟨le_antisymm (hst.trans ht0.le) hs.1, ht0⟩

/-- Distinct round-boundary ports have distinct actual arguments when seen from any
interior point. This is the geometric injectivity needed after moving a fan center. -/
theorem arg_sub_injective_on_sphere {z a p q : ℂ} {ρ : ℝ}
    (ha : a ∈ Metric.ball z ρ) (hp : p ∈ Metric.sphere z ρ)
    (hq : q ∈ Metric.sphere z ρ)
    (heq : ((p - a).arg : Real.Angle) = ((q - a).arg : Real.Angle)) : p = q := by
  by_contra hpq
  have hne {w : ℂ} (hw : w ∈ Metric.sphere z ρ) : w - a ≠ 0 := fun h =>
    ne_of_lt ha (Metric.mem_sphere.mp (sub_eq_zero.mp h ▸ hw))
  obtain ⟨s, hs, t, ht, hst⟩ := exists_small_smul_eq_of_arg_eq (hne hp) (hne hq)
    (Complex.arg_coe_angle_eq_iff.mp heq) zero_lt_one
  refine hs.1.ne' (fan_contact ha hp hq hpq ⟨hs.1.le, hs.2.le⟩ ⟨ht.1.le, ht.2.le⟩ ?_).1
  simpa only [AffineMap.lineMap_apply_module', add_left_inj] using hst

/-- An affine separating coordinate keeps a spoke beyond its fan center. -/
theorem fan_coordinate_le (f : ℂ →ᵃ[ℝ] ℝ) {a p : ℂ} (hp : f a < f p)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) : f a ≤ f (AffineMap.lineMap a p t) := by
  rw [f.apply_lineMap, AffineMap.lineMap_apply_ring']
  nlinarith [mul_nonneg ht.1 (sub_pos.mpr hp).le]

/-- Oppositely separated spokes cannot meet, for any real segment parameters. -/
theorem split_spokes_ne (f : ℂ →ᵃ[ℝ] ℝ) {a b p q : ℂ}
    (hab : f b < f a) (hp : f a < f p) (hq : f q < f b)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    AffineMap.lineMap a p s ≠ AffineMap.lineMap b q t := by
  intro heq
  have hleft := heq ▸ fan_coordinate_le f hp hs
  have hright : -f b ≤ -f (AffineMap.lineMap b q t) :=
    fan_coordinate_le (-f) (by simpa using hq) ht
  linarith

/-- A spoke beyond one connector end meets the connector only at that end. -/
theorem split_connector_contact (f : ℂ →ᵃ[ℝ] ℝ) {a b p : ℂ}
    (hab : f b < f a) (hp : f a < f p)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (heq : AffineMap.lineMap a p s = AffineMap.lineMap a b t) : s = 0 ∧ t = 0 := by
  have hcoord := congrArg f heq
  rw [f.apply_lineMap, f.apply_lineMap, AffineMap.lineMap_apply_ring',
    AffineMap.lineMap_apply_ring'] at hcoord
  have hs0 : s = 0 := by nlinarith [hs.1, ht.1]
  exact ⟨hs0, by nlinarith [hs0, hcoord]⟩

end Cslib.Polygonal

/-! ### Circular order for moving local fan centers -/

namespace Cslib.Polygonal

private theorem eventually_real_order {X : Type*} [TopologicalSpace X] {x : X}
    {f g : X → ℝ} (hf : ContinuousAt f x) (hg : ContinuousAt g x) (hne : f x ≠ g x) :
    ∀ᶠ y in nhds x, f y ≠ g y ∧ (f y < g y ↔ f x < g x) := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hf.eventually_lt hg hlt).mono fun _ hy => ⟨hy.ne, iff_of_true hy hlt⟩
  · exact (hg.eventually_lt hf hgt).mono fun _ hy =>
      ⟨hy.ne.symm, iff_of_false (not_lt.mpr hy.le) (not_lt.mpr hgt.le)⟩

/-- Strict order of three distinct continuously varying angles is stable in a
neighborhood. The proof chooses its own common argument cut and includes principal-branch
crossings; pairwise distinctness is required only at the point under consideration. -/
theorem eventually_sbtw_angle_iff {X : Type*} [TopologicalSpace X] {x : X}
    {f g h : X → Real.Angle} (hf : ContinuousAt f x) (hg : ContinuousAt g x)
    (hh : ContinuousAt h x) (hfg : f x ≠ g x) (hgh : g x ≠ h x) (hfh : f x ≠ h x) :
    ∀ᶠ y in nhds x, sbtw (f y) (g y) (h y) ↔ sbtw (f x) (g x) (h x) := by
  let m := min (f x).toReal (min (g x).toReal (h x).toReal)
  set cut := (-Real.pi + m) / 2 with hcut_eq
  have hm : -Real.pi < m := lt_min (Real.Angle.neg_pi_lt_toReal _)
    (lt_min (Real.Angle.neg_pi_lt_toReal _) (Real.Angle.neg_pi_lt_toReal _))
  have hcut : -Real.pi < cut := by linarith [hcut_eq, hm]
  have hmin : cut < m := by linarith [hcut_eq, hm]
  let : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let lift : Real.Angle → ℝ := fun θ => (AddCircle.equivIco (2 * Real.pi) cut θ).val
  have hlift (θ : Real.Angle) : ((lift θ : ℝ) : Real.Angle) = θ := AddCircle.coe_equivIco
  have hupper (θ : Real.Angle) : lift θ < cut + 2 * Real.pi :=
    (AddCircle.equivIco (2 * Real.pi) cut θ).property.2
  have hprep {u : X → Real.Angle} (hu : ContinuousAt u x) (hle : m ≤ (u x).toReal) :
      ContinuousAt (lift ∘ u) x ∧ cut < lift (u x) := by
    have hmem : (u x).toReal ∈ Set.Ioo cut (cut + 2 * Real.pi) :=
      ⟨hmin.trans_le hle, by linarith [Real.Angle.toReal_le_pi (u x)]⟩
    have hne : u x ≠ (cut : Real.Angle) := fun heq => hmem.1.ne' <| by
      simpa [Real.Angle.toReal_coe_eq_self_iff.mpr
        ⟨hcut, hmem.1.le.trans (Real.Angle.toReal_le_pi _)⟩] using congrArg Real.Angle.toReal heq
    have hat : lift (u x) = (u x).toReal := by
      conv_lhs => rw [← Real.Angle.coe_toReal (u x)]
      exact AddCircle.equivIco_coe_of_mem ⟨hmem.1.le, hmem.2⟩
    exact ⟨(continuousAt_subtypeVal.comp (AddCircle.continuousAt_equivIco _ _ hne)).comp hu,
      hat ▸ hmem.1⟩
  obtain ⟨hF, hFl⟩ := hprep hf (min_le_left _ _)
  obtain ⟨hG, hGl⟩ := hprep hg ((min_le_right _ _).trans (min_le_left _ _))
  obtain ⟨hH, hHl⟩ := hprep hh ((min_le_right _ _).trans (min_le_right _ _))
  have hinj {θ θ' : Real.Angle} (heq : lift θ = lift θ') : θ = θ' :=
    (hlift _).symm.trans ((congrArg (fun r : ℝ => (r : Real.Angle)) heq).trans (hlift _))
  filter_upwards [eventually_real_order hF hG (mt hinj hfg),
    eventually_real_order hG hH (mt hinj hgh),
    eventually_real_order hH hF (mt hinj hfh.symm),
    continuousAt_const.eventually_lt hF hFl, continuousAt_const.eventually_lt hG hGl,
    continuousAt_const.eventually_lt hH hHl] with y hfg' hgh' hhf' hfl hgl hhl
  have hy := sbtw_angle_iff_cyclic_lt ⟨hfl, hupper _⟩ ⟨hgl, hupper _⟩
    ⟨hhl, hupper _⟩ hfg'.1 hgh'.1 hhf'.1.symm
  have hx := sbtw_angle_iff_cyclic_lt ⟨hFl, hupper _⟩ ⟨hGl, hupper _⟩
    ⟨hHl, hupper _⟩ (mt hinj hfg) (mt hinj hgh) (mt hinj hfh)
  simp only [Function.comp_apply, hlift] at hy hx hfg' hgh' hhf'
  rw [hy, hx, hfg'.2, hgh'.2, hhf'.2]

/-- Moving a fan center anywhere inside its cut circle preserves the literal circular
order of three distinct boundary ports. This includes all argument branches and makes no
semicircle assumption about the ports. It concerns finite straight spokes, not an ambient
homeomorphism or a topological drawing theorem. -/
theorem sbtw_arg_sub_iff_of_mem_ball {z a b p q r : ℂ} {ρ : ℝ}
    (ha : a ∈ Metric.ball z ρ) (hb : b ∈ Metric.ball z ρ)
    (hp : p ∈ Metric.sphere z ρ) (hq : q ∈ Metric.sphere z ρ)
    (hr : r ∈ Metric.sphere z ρ) (hpq : p ≠ q) (hqr : q ≠ r) (hpr : p ≠ r) :
    sbtw ((p - a).arg : Real.Angle) ((q - a).arg : Real.Angle) ((r - a).arg : Real.Angle) ↔
      sbtw ((p - b).arg : Real.Angle) ((q - b).arg : Real.Angle)
        ((r - b).arg : Real.Angle) := by
  let X := {x : ℂ // x ∈ Metric.ball z ρ}
  let dir (w : ℂ) (x : X) : Real.Angle := (w - x.val).arg
  have hdir (w : ℂ) (hw : w ∈ Metric.sphere z ρ) (x : X) : ContinuousAt (dir w) x :=
    (Complex.continuousAt_arg_coe_angle fun h : w - x.val = 0 =>
      Set.disjoint_left.mp Metric.sphere_disjoint_ball hw
        ((sub_eq_zero.mp h).symm ▸ x.property)).comp (f := fun y : X => w - y.val)
      (continuousAt_const.sub continuousAt_subtypeVal)
  have hlocal : IsLocallyConstant (fun x : X => sbtw (dir p x) (dir q x) (dir r x)) :=
    (IsLocallyConstant.iff_eventually_eq _).mpr fun x =>
      (eventually_sbtw_angle_iff (hdir p hp x) (hdir q hq x) (hdir r hr x)
        (mt (arg_sub_injective_on_sphere x.property hp hq) hpq)
        (mt (arg_sub_injective_on_sphere x.property hq hr) hqr)
        (mt (arg_sub_injective_on_sphere x.property hp hr) hpr)).mono fun _ => propext
  let : PreconnectedSpace X := isPreconnected_iff_preconnectedSpace.mp
    (convex_ball z ρ).isPreconnected
  exact Iff.of_eq (hlocal.apply_eq_of_preconnectedSpace ⟨a, ha⟩ ⟨b, hb⟩)

end Cslib.Polygonal

/-! ### Ordering nonhorizontal rays from the positive horizontal cut -/

namespace Cslib.Polygonal

/-- Argument measured counterclockwise from the positive real ray in `[0,2π)`.
For a nonhorizontal vector it lies strictly between the endpoints. -/
@[expose] noncomputable def turnArg (z : ℂ) : ℝ :=
  if z.im < 0 then z.arg + 2 * Real.pi else z.arg

/-- Nonhorizontal vectors avoid the argument cut and its half-turn. -/
theorem arg_mem_half_turn {z : ℂ} (hz : z.im ≠ 0) :
    if z.im < 0 then z.arg ∈ Set.Ioo (-Real.pi) 0
    else z.arg ∈ Set.Ioo 0 Real.pi := by
  split_ifs with h
  · exact ⟨Complex.neg_pi_lt_arg z, Complex.arg_neg_iff.mpr h⟩
  · exact ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (not_lt.mp h))
      fun h0 => hz (Complex.arg_eq_zero_iff.mp h0.symm).2, Complex.arg_lt_pi_iff.mpr (.inr hz)⟩

/-- The real representative of a nonhorizontal ray lies inside one full turn. -/
theorem turnArg_mem {z : ℂ} (hz : z.im ≠ 0) :
    turnArg z ∈ Set.Ioo 0 (2 * Real.pi) := by
  have h := arg_mem_half_turn hz
  unfold turnArg
  split_ifs at h ⊢ <;> constructor <;> linarith [h.1, h.2, Real.pi_pos]

/-- Changing the cut does not change the actual direction as a circular angle. -/
@[simp] theorem turnArg_coe_angle (z : ℂ) :
    (turnArg z : Real.Angle) = z.arg := by
  unfold turnArg
  split_ifs <;> simp [Real.Angle.coe_add]

/-- In either open half-plane, argument comparison is the determinant sign. -/
theorem arg_lt_arg_iff_det_pos {u v : ℂ} (hu : u.im ≠ 0) (hv : v.im ≠ 0)
    (hsame : u.im < 0 ↔ v.im < 0) :
    u.arg < v.arg ↔ 0 < u.re * v.im - u.im * v.re := by
  have hu0 : u ≠ 0 := fun h => hu (congrArg Complex.im h)
  have hv0 : v ≠ 0 := fun h => hv (congrArg Complex.im h)
  have huarg := arg_mem_half_turn hu
  have hvarg := arg_mem_half_turn hv
  have hspan : u.arg - v.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    simp only [← hsame] at hvarg
    split_ifs at huarg hvarg <;> constructor <;> linarith [huarg.1, huarg.2, hvarg.1, hvarg.2]
  have hdiv : (u / v).arg = u.arg - v.arg := by
    have h := congrArg Real.Angle.toReal (Complex.arg_div_coe_angle hu0 hv0)
    rwa [Complex.arg_coe_angle_toReal_eq_arg, ← Real.Angle.coe_sub,
      Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hspan] at h
  rw [← sub_lt_zero, ← hdiv, Complex.arg_neg_iff, Complex.div_im, ← sub_div,
    div_lt_iff₀ (Complex.normSq_pos.mpr hv0), zero_mul, sub_lt_zero, sub_pos]

/-- Comparison from the positive horizontal cut: upper rays precede lower rays,
and within either half-plane the determinant gives the order. -/
theorem turnArg_lt_iff {u v : ℂ} (hu : u.im ≠ 0) (hv : v.im ≠ 0) :
    turnArg u < turnArg v ↔
      (0 < u.im ∧ v.im < 0) ∨
        ((u.im < 0 ↔ v.im < 0) ∧ 0 < u.re * v.im - u.im * v.re) := by
  have hua := arg_mem_half_turn hu
  have hva := arg_mem_half_turn hv
  by_cases hun : u.im < 0 <;> by_cases hvn : v.im < 0
  · simpa [turnArg, hun, hvn, not_lt_of_ge hun.le] using
      arg_lt_arg_iff_det_pos hu hv (iff_of_true hun hvn)
  · simp only [hun, hvn, ↓reduceIte] at hua hva
    simp [turnArg, hun, hvn, show ¬u.arg + 2 * Real.pi < v.arg by linarith only [hua.1, hva.2],
      not_lt_of_ge hun.le]
  · simp only [hun, hvn, ↓reduceIte] at hua hva
    simp [turnArg, hun, hvn, lt_of_le_of_ne (not_lt.mp hun) hu.symm,
      show u.arg < v.arg + 2 * Real.pi by linarith only [hua.2, hva.1]]
  · simpa [turnArg, hun, hvn] using
      arg_lt_arg_iff_det_pos hu hv (iff_of_false hun hvn)

open Classical in
/-- Prefix sums of an even labeling differ by the intervening ray label across an
empty counterclockwise sector. The wrap around the horizontal cut cancels by evenness. -/
theorem sum_angularPrefix_adjacent {ι : Type*} [Fintype ι]
    (θ : ι → ℝ) (x : ι → Bool)
    (hθ : ∀ i, θ i ∈ Set.Ioo 0 (2 * Real.pi)) (hinj : Function.Injective θ)
    (heven : (∑ i, x i) = 0) (k l : ι) (hkl : k ≠ l)
    (hgap : ∀ e, e ≠ k → e ≠ l → ¬sbtw (θ k : Real.Angle) (θ e : Real.Angle)
      (θ l : Real.Angle)) :
    (∑ e, x e * decide (θ e < θ k)) + (∑ e, x e * decide (θ e < θ l)) = x k := by
  classical
  have hθkl : θ k ≠ θ l := fun h => hkl (hinj h)
  have hbit (e : ι) :
      decide (θ e < θ k) + decide (θ e < θ l) =
        (if e = k then 1 else 0) + decide (θ l < θ k) := by
    by_cases hek : e = k
    · subst e
      rcases lt_or_gt_of_ne hθkl with h | h <;>
        simp [h, not_lt.mpr h.le, Bool.add_eq_xor, Bool.one_eq_true]
    by_cases hel : e = l
    · subst e
      simp [hek, Bool.zero_eq_false, Bool.add_eq_xor]
    have hn := hgap e hek hel
    rw [sbtw_angle_iff_cyclic_lt (cut := 0) (by simpa only [zero_add] using hθ k)
      (by simpa only [zero_add] using hθ e) (by simpa only [zero_add] using hθ l)
      (hinj.ne hek).symm (hinj.ne hel) hθkl] at hn
    by_cases h1 : θ e < θ k <;> by_cases h2 : θ e < θ l <;> by_cases h3 : θ l < θ k <;>
      simp only [hek, ↓reduceIte, h1, h2, h3, decide_true, decide_false,
        Bool.add_eq_xor, Bool.false_xor, Bool.xor_false, Bool.xor_self, Bool.zero_eq_false] <;>
      grind
  rw [← Finset.sum_add_distrib]
  simp_rw [← mul_add, hbit, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, heven, zero_mul, add_zero]
  simp [mul_ite]

/-- Circular angle order is unchanged by a common rotation. -/
theorem sbtw_angle_add_right_iff (a b c t : Real.Angle) :
    sbtw (a + t) (b + t) (c + t) ↔ sbtw a b c := by
  rw [sbtw_iff_not_btw, sbtw_iff_not_btw]
  change ¬((QuotientAddGroup.equivIcoMod Real.two_pi_pos 0 ((b + t) - (c + t)) : ℝ) ≤
    QuotientAddGroup.equivIocMod Real.two_pi_pos 0 ((a + t) - (c + t))) ↔
    ¬((QuotientAddGroup.equivIcoMod Real.two_pi_pos 0 (b - c) : ℝ) ≤
      QuotientAddGroup.equivIocMod Real.two_pi_pos 0 (a - c))
  simp only [add_sub_add_right_eq_sub]

/-- Multiplication by a nonzero complex number preserves literal circular ray order. -/
theorem sbtw_arg_mul_iff (u a b c : ℂ) (hu : u ≠ 0)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    sbtw ((u * a).arg : Real.Angle) ((u * b).arg : Real.Angle)
      ((u * c).arg : Real.Angle) ↔
    sbtw (a.arg : Real.Angle) (b.arg : Real.Angle) (c.arg : Real.Angle) := by
  rw [Complex.arg_mul_coe_angle hu ha, Complex.arg_mul_coe_angle hu hb,
    Complex.arg_mul_coe_angle hu hc]
  simpa only [add_comm] using sbtw_angle_add_right_iff
    (a.arg : Real.Angle) (b.arg : Real.Angle) (c.arg : Real.Angle) (u.arg : Real.Angle)

end Cslib.Polygonal
