/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Route
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Geometry.Euclidean.Basic
import Mathlib.LinearAlgebra.AffineSpace.Ordered
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Circular order within one real turn

Increasing real representatives whose span is less than a full turn retain their strict
circular order as angles. This graph-free fact supports horizontal ports and moving fans
without requiring the same argument cut.

The rays from the origin to `(x,1)`, for positive `x`, run clockwise as `x` increases.
The order is proved for the actual complex arguments in the fixed plane.

A scalar observation that strictly increases on each segment agrees with the strict
order of chain positions. Shared knots represent one position. Equal evaluations
therefore force equal chain positions.

Strictly increasing real coordinates of the listed nodes order the entire continuous
route by its existing chain position. Adjacent descriptions of a shared knot have equal
positions and coordinates. Parameters must belong to the closed unit interval.

A chord goes outward when the squared radial gain exceeds its squared length.
This endpoint test implies strict radial progress along the whole chord, and therefore
along a route made of outward chords. This is original geometric infrastructure.

## Main results

* `Cslib.Polygonal.Route.eval_re_lt_iff_position_lt_of_strictMono`: actual evaluation
  coordinates have exactly the strict order of their chain positions.
* `Cslib.Polygonal.Route.isSimple_of_strictMono_re`: strict real node order implies simplicity.

This original geometric criterion supports simplicity proofs for future ordered local
patch assembly. It is sufficient, not necessary: closed routes and routes with vertical
segments need not satisfy the premise. A route always has at least one segment.
The global objectives of #3091 are complete: polygonal Hanani–Tutte is
`Cslib.Complexity.Graph.PolygonalDrawing.HasRegularContacts.exists_embedding_of_evenCrossings`
and the planar Boolean CSP dichotomy is `Cslib.Complexity.OrderedPolygonalCSPSAT.dichotomy`.
-/

public section

namespace Cslib.Polygonal

/-- Increasing real representatives with span less than a full turn give the literal
counterclockwise strict angle order, without a principal-argument cut restriction. -/
theorem sbtw_angle_of_lt_of_span_lt {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hspan : c - a < 2 * Real.pi) :
    sbtw (a : Real.Angle) (b : Real.Angle) (c : Real.Angle) := by
  have hp := Real.two_pi_pos
  let : Fact ((0 : ℝ) < 2 * Real.pi) := ⟨hp⟩
  rw [sbtw_iff_not_btw]
  change ¬btw (c : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
    (b : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
    (a : ℝ ⧸ AddSubgroup.zmultiples (2 * Real.pi))
  rw [QuotientAddGroup.btw_coe_iff,
    (toIcoMod_eq_iff hp (c := b + 2 * Real.pi)).mpr
      ⟨⟨by linarith, by linarith⟩, -1, by linarith [neg_one_zsmul (2 * Real.pi)]⟩,
    (toIocMod_eq_iff hp (c := a + 2 * Real.pi)).mpr
      ⟨⟨by linarith, by linarith⟩, -1, by linarith [neg_one_zsmul (2 * Real.pi)]⟩]
  linarith

/-- Cutting before two real representatives in one turn turns their circular order
into their strict linear order. Equal representatives give no strict betweenness. -/
theorem sbtw_angle_cut_iff_lt {cut a b : ℝ}
    (ha : a ∈ Set.Ioo cut (cut + 2 * Real.pi))
    (hb : b ∈ Set.Ioo cut (cut + 2 * Real.pi)) :
    sbtw (cut : Real.Angle) (a : Real.Angle) (b : Real.Angle) ↔ a < b := by
  refine ⟨fun h => ?_, fun hab => sbtw_angle_of_lt_of_span_lt ha.1 hab (by linarith [hb.2])⟩
  by_contra hn
  rcases lt_or_eq_of_le (le_of_not_gt hn) with hba | rfl
  · exact h.not_sbtw (sbtw_angle_of_lt_of_span_lt hb.1 hba (by linarith [ha.2])).cyclic_left
  · exact sbtw_irrefl_right h

/-- Negating all three angles reverses their strict circular order. -/
theorem sbtw_angle_neg_reverse_iff (a b c : Real.Angle) :
    sbtw (-c) (-b) (-a) ↔ sbtw a b c := by
  suffices rev : ∀ a b c : Real.Angle, sbtw a b c → sbtw (-c) (-b) (-a) from
    ⟨fun h => by simpa only [neg_neg] using rev _ _ _ h, rev _ _ _⟩
  intro a b c h
  let B := toIcoMod Real.two_pi_pos a.toReal b.toReal
  let C := toIcoMod Real.two_pi_pos a.toReal c.toReal
  have hb := toIcoMod_mem_Ico Real.two_pi_pos a.toReal b.toReal
  have hc := toIcoMod_mem_Ico Real.two_pi_pos a.toReal c.toReal
  have hb' : (B : Real.Angle) = b := (Real.Angle.coe_toIcoMod _ _).trans (Real.Angle.coe_toReal _)
  have hc' : (C : Real.Angle) = c := (Real.Angle.coe_toIcoMod _ _).trans (Real.Angle.coe_toReal _)
  have h' : sbtw (a.toReal : Real.Angle) (B : Real.Angle) (C : Real.Angle) := by
    simpa only [Real.Angle.coe_toReal, hb', hc'] using h
  have hab : a.toReal < B := hb.1.lt_of_ne fun he => sbtw_irrefl_left (he ▸ h')
  have hac : a.toReal < C := hc.1.lt_of_ne fun he => sbtw_irrefl_left_right (he ▸ h')
  have hBC := (sbtw_angle_cut_iff_lt ⟨hab, hb.2⟩ ⟨hac, hc.2⟩).mp h'
  simpa only [Real.Angle.coe_neg, Real.Angle.coe_toReal, hb', hc'] using
    sbtw_angle_of_lt_of_span_lt (neg_lt_neg hBC) (neg_lt_neg hab) (by linarith [hc.2])

/-- Three distinct real representatives in any one turn have exactly their cyclic
linear order as angles. In particular the cut may cross the principal argument branch. -/
theorem sbtw_angle_iff_cyclic_lt {cut a b c : ℝ}
    (ha : a ∈ Set.Ioo cut (cut + 2 * Real.pi))
    (hb : b ∈ Set.Ioo cut (cut + 2 * Real.pi))
    (hc : c ∈ Set.Ioo cut (cut + 2 * Real.pi))
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    sbtw (a : Real.Angle) (b : Real.Angle) (c : Real.Angle) ↔
      (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := by
  have forward {a b c : ℝ} (ha : a ∈ Set.Ioo cut (cut + 2 * Real.pi))
      (hb : b ∈ Set.Ioo cut (cut + 2 * Real.pi))
      (hc : c ∈ Set.Ioo cut (cut + 2 * Real.pi))
      (h : (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b)) :
      sbtw (a : Real.Angle) (b : Real.Angle) (c : Real.Angle) := by
    rcases h with ⟨hab, hbc⟩ | ⟨hbc, hca⟩ | ⟨hca, hab⟩
    · exact sbtw_angle_of_lt_of_span_lt hab hbc (by linarith [ha.1, hc.2])
    · exact (sbtw_angle_of_lt_of_span_lt hbc hca (by linarith [hb.1, ha.2])).cyclic_right
    · exact (sbtw_angle_of_lt_of_span_lt hca hab (by linarith [hc.1, hb.2])).cyclic_left
  refine ⟨fun h => ?_, forward ha hb hc⟩
  by_contra hn
  have hrev : (c < b ∧ b < a) ∨ (b < a ∧ a < c) ∨ (a < c ∧ c < b) := by
    rcases lt_or_gt_of_ne hab with h | h <;>
      rcases lt_or_gt_of_ne hbc with k | k <;>
      rcases lt_or_gt_of_ne hac with l | l <;> tauto
  exact h.not_sbtw (forward hc hb ha hrev)

end Cslib.Polygonal

/-! ### Clockwise order of ports on a horizontal line -/

namespace Cslib.Polygonal

/-- The argument of a positive horizontal port lies in the first quadrant. -/
theorem arg_port_mem {x : ℝ} (hx : 0 < x) :
    (⟨x, 1⟩ : ℂ).arg ∈ Set.Ioo 0 (Real.pi / 2) := by
  refine ⟨?_, Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hx)⟩
  exact lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr (by norm_num)) (by
    intro h
    have htan := Complex.tan_arg (⟨x, 1⟩ : ℂ)
    rw [← h, Real.tan_zero] at htan
    exact (one_div_ne_zero (ne_of_gt hx)) htan.symm)

private theorem arg_port_eq_arctan {x : ℝ} (hx : 0 < x) :
    (⟨x, 1⟩ : ℂ).arg = Real.arctan (1 / x) := by
  have h := arg_port_mem hx
  rw [← Complex.tan_arg (⟨x, 1⟩ : ℂ), Real.arctan_tan]
  · linarith [h.1, Real.pi_pos]
  · exact h.2

/-- Moving a positive port to the right strictly decreases its actual real argument. -/
theorem arg_port_strictAnti : StrictAntiOn (fun x : ℝ => (⟨x, 1⟩ : ℂ).arg) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  rw [arg_port_eq_arctan hx, arg_port_eq_arctan hy, Real.arctan_lt_arctan_iff]
  exact one_div_lt_one_div_of_lt hx hxy

/-- Increasing real arguments within one turn have their literal counterclockwise order. -/
theorem sbtw_angle_of_lt {a b c : ℝ} (ha : 0 ≤ a) (hab : a < b) (hbc : b < c)
    (hc : c < 2 * Real.pi) : sbtw (a : Real.Angle) (b : Real.Angle) (c : Real.Angle) :=
  sbtw_angle_of_lt_of_span_lt hab hbc (by linarith)

/-- Positive ports in increasing order give the required reversed argument triple. -/
theorem clockwise_ports {a b c : ℝ} (ha : 0 < a) (hab : a < b) (hbc : b < c) :
    sbtw ((⟨c, 1⟩ : ℂ).arg : Real.Angle) ((⟨b, 1⟩ : ℂ).arg : Real.Angle)
      ((⟨a, 1⟩ : ℂ).arg : Real.Angle) := by
  have hb : 0 < b := ha.trans hab
  have hc : 0 < c := hb.trans hbc
  apply sbtw_angle_of_lt (arg_port_mem hc).1.le
    (arg_port_strictAnti hb hc hbc) (arg_port_strictAnti ha hb hab)
  linarith [(arg_port_mem ha).2, Real.pi_pos]

/-- Distinct positive ports have different geometric ray directions. -/
theorem direction_port_injective {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : ((⟨a, 1⟩ : ℂ).arg : Real.Angle) = ((⟨b, 1⟩ : ℂ).arg : Real.Angle)) :
    a = b :=
  arg_port_strictAnti.injOn ha hb (Complex.arg_coe_angle_eq_iff.mp heq)

/-- All distinct positive ports have precisely the cyclic clockwise order of their
horizontal coordinates, with no reflection or choice of a new orientation. -/
theorem clockwise_ports_iff {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    sbtw ((⟨c, 1⟩ : ℂ).arg : Real.Angle) ((⟨b, 1⟩ : ℂ).arg : Real.Angle)
      ((⟨a, 1⟩ : ℂ).arg : Real.Angle) ↔
      (a < b ∧ b < c) ∨ (b < c ∧ c < a) ∨ (c < a ∧ a < b) := by
  have hmem {x : ℝ} (hx : 0 < x) : (⟨x, 1⟩ : ℂ).arg ∈ Set.Ioo 0 (0 + 2 * Real.pi) :=
    ⟨(arg_port_mem hx).1, by linarith [(arg_port_mem hx).2, Real.pi_pos]⟩
  have hlt {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
      (⟨y, 1⟩ : ℂ).arg < (⟨x, 1⟩ : ℂ).arg ↔ x < y := arg_port_strictAnti.lt_iff_gt hy hx
  rw [sbtw_angle_iff_cyclic_lt (hmem hc) (hmem hb) (hmem ha)
    (arg_port_strictAnti.injOn.ne hc hb hbc.symm)
    (arg_port_strictAnti.injOn.ne hb ha hab.symm)
    (arg_port_strictAnti.injOn.ne hc ha hac.symm),
    hlt hb hc, hlt ha hb, hlt hc ha]
  tauto

end Cslib.Polygonal

/-! ### Segment order and simplicity of polygonal routes -/

namespace Cslib.Polygonal.Route

variable {α : Type*} [LinearOrder α] (f : ℂ → α) {p : Route}

private theorem observed_nodes_strictMono
    (h : ∀ i : Fin p.segments, StrictMonoOn (fun t => f (p.eval i t)) (Set.Icc 0 1)) :
    StrictMono (fun k => f (p.point k)) := by
  refine Fin.strictMono_iff_lt_succ.mpr fun i => ?_
  simpa only [eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
    h i (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one

private theorem observe_bounds
    (h : ∀ i : Fin p.segments, StrictMonoOn (fun t => f (p.eval i t)) (Set.Icc 0 1))
    (i : Fin p.segments) {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    f (p.point i.castSucc) ≤ f (p.eval i t) ∧
      f (p.eval i t) ≤ f (p.point i.succ) := by
  have hm := (h i).monotoneOn
  simpa only [eval, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one] using
    And.intro (hm (Set.left_mem_Icc.mpr zero_le_one) ht ht.1)
      (hm ht (Set.right_mem_Icc.mpr zero_le_one) ht.2)

private theorem observe_lt_of_position_lt
    (h : ∀ i : Fin p.segments, StrictMonoOn (fun t => f (p.eval i t)) (Set.Icc 0 1))
    (i j : Fin p.segments) {s t : ℝ} (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1)
    (hp : p.position i s < p.position j t) : f (p.eval i s) < f (p.eval j t) := by
  have hij : i ≤ j := by
    by_contra hn
    dsimp only [position] at hp
    cast_linarith [Fin.lt_def.1 (lt_of_not_ge hn), hs.1, ht.2]
  rcases eq_or_lt_of_le hij with rfl | hij
  · exact h i hs ht (by dsimp only [position] at hp; linarith)
  · have hnode : f (p.point i.succ) ≤ f (p.point j.castSucc) :=
      (observed_nodes_strictMono f h).monotone hij
    rcases lt_or_eq_of_le hs.2 with hs1 | rfl
    · exact ((by simpa only [eval_one] using h i hs ⟨zero_le_one, le_rfl⟩ hs1 :
        f (p.eval i s) < f (p.point i.succ)).trans_le (hnode.trans (observe_bounds f h j ht).1))
    · rcases eq_or_lt_of_le (show i.succ ≤ j.castSucc from hij) with hk | hgap
      · have ht0 : 0 < t := by
          dsimp only [position] at hp
          cast_linarith [show (i : ℕ) + 1 = j from congrArg Fin.val hk]
        simpa only [eval_zero, eval_one, hk] using h j ⟨le_rfl, zero_le_one⟩ ht ht0
      · simpa only [eval_one] using
          ((observed_nodes_strictMono f h) hgap).trans_le (observe_bounds f h j ht).1

/-- A scalar observation that strictly increases on each segment has exactly the
strict order of the chain positions, including adjacent knot descriptions. -/
theorem eval_lt_iff_position_lt_of_strictMonoOn (p : Route) (f : ℂ → α)
    (h : ∀ i : Fin p.segments, StrictMonoOn (fun t => f (p.eval i t)) (Set.Icc 0 1))
    (i j : Fin p.segments) (s t : ℝ) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    f (p.eval i s) < f (p.eval j t) ↔ p.position i s < p.position j t := by
  refine ⟨fun he => ?_, observe_lt_of_position_lt f h i j hs ht⟩
  rcases lt_trichotomy (p.position i s) (p.position j t) with hp | hp | hp
  · exact hp
  · exact (he.ne (congrArg f (p.eval_eq_of_position_eq i j hs ht hp))).elim
  · exact (lt_asymm he (observe_lt_of_position_lt f h j i ht hs hp)).elim

/-- A scalar observation strictly increasing on every segment certifies simplicity. -/
theorem isSimple_of_strictMonoOn_eval
    (h : ∀ i : Fin p.segments, StrictMonoOn (fun t => f (p.eval i t)) (Set.Icc 0 1)) :
    p.IsSimple := by
  have hn (i j : Fin p.segments) (s t : ℝ)
      (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) (he : p.eval i s = p.eval j t) :
      ¬p.position i s < p.position j t :=
    fun hp => (observe_lt_of_position_lt f h i j hs ht hp).ne (congrArg f he)
  exact fun i j s t hs ht he => .inl
    (le_antisymm (le_of_not_gt (hn j i t s ht hs he.symm)) (le_of_not_gt (hn i j s t hs ht he)))

end Cslib.Polygonal.Route

/-! ### Real coordinate order on polygonal routes -/

namespace Cslib.Polygonal.Route

private theorem eval_re (p : Route) (i : Fin p.segments) (t : ℝ) :
    (p.eval i t).re = AffineMap.lineMap (p.point i.castSucc).re (p.point i.succ).re t := by
  change Complex.reCLM.toLinearMap.toAffineMap
    (AffineMap.lineMap (p.point i.castSucc) (p.point i.succ) t) = _
  exact AffineMap.apply_lineMap _ _ _ _

private theorem strictMonoOn_eval_re {p : Route}
    (h : StrictMono fun k => (p.point k).re) (i : Fin p.segments) :
    StrictMonoOn (fun t => (p.eval i t).re) (Set.Icc 0 1) := by
  intro s _ t _ hst
  change (p.eval i s).re < (p.eval i t).re
  rw [eval_re, eval_re]
  exact (lineMap_lt_lineMap_iff_of_lt' ((Fin.strictMono_iff_lt_succ.mp h) i)).mpr hst

/-- Strict node real-coordinate order agrees with actual continuum chain-position order.
Both local parameters are restricted to `[0,1]`, including adjacent knot descriptions. -/
theorem eval_re_lt_iff_position_lt_of_strictMono (p : Route)
    (h : StrictMono fun k : Fin (p.bends + 2) => (p.point k).re)
    (i j : Fin p.segments) (s t : ℝ) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    (p.eval i s).re < (p.eval j t).re ↔ p.position i s < p.position j t :=
  p.eval_lt_iff_position_lt_of_strictMonoOn Complex.re (strictMonoOn_eval_re h) i j s t hs ht

/-- Strictly increasing real node coordinates imply simplicity on the closed parameter intervals. -/
theorem isSimple_of_strictMono_re {p : Route}
    (h : StrictMono fun k => (p.point k).re) : p.IsSimple :=
  isSimple_of_strictMonoOn_eval Complex.re (strictMonoOn_eval_re h)

end Cslib.Polygonal.Route

/-! ### Radial order on outward polygonal routes -/

namespace Cslib.Polygonal

open AffineMap
open scoped RealInnerProductSpace

private theorem norm_sq_lineMap_sub (z a b : ℂ) (t : ℝ) :
    ‖lineMap a b t - z‖ ^ 2 =
      (1 - t) * ‖a - z‖ ^ 2 + t * ‖b - z‖ ^ 2 - t * (1 - t) * ‖b - a‖ ^ 2 := by
  have hline (u : ℝ) :
      ‖lineMap a b u - z‖ ^ 2 =
        ‖b - a‖ ^ 2 * u * u + 2 * ⟪b - a, a - z⟫ * u + ‖a - z‖ ^ 2 := by
    simpa only [lineMap_apply, vadd_eq_add, vsub_eq_sub, dist_eq_norm,
      real_inner_self_eq_norm_sq, sq] using EuclideanGeometry.dist_smul_vadd_sq u (b - a) a z
  have hend := hline 1
  simp only [lineMap_apply_one, mul_one] at hend
  rw [hline]
  linear_combination -t * hend

/-- If the squared radial gain exceeds the squared chord length, the distance from the
center is strictly increasing on the entire chord, including its endpoints. -/
theorem strictMonoOn_norm_lineMap_sub {z a b : ℂ}
    (h : ‖b - a‖ ^ 2 < ‖b - z‖ ^ 2 - ‖a - z‖ ^ 2) :
    StrictMonoOn (fun t : ℝ => ‖lineMap a b t - z‖) (Set.Icc 0 1) := fun s hs t ht hst => by
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_lineMap_sub, norm_sq_lineMap_sub]
  nlinarith [mul_nonneg (add_nonneg hs.1 ht.1) (sq_nonneg ‖b - a‖)]

/-- On a route whose chords all go outward, radii have the strict order of chain positions. -/
theorem Route.norm_eval_lt_iff_position_lt_of_outward (p : Route) (z : ℂ)
    (h : ∀ i : Fin p.segments, ‖p.point i.succ - p.point i.castSucc‖ ^ 2 <
      ‖p.point i.succ - z‖ ^ 2 - ‖p.point i.castSucc - z‖ ^ 2)
    (i j : Fin p.segments) (s t : ℝ) (hs : s ∈ Set.Icc 0 1) (ht : t ∈ Set.Icc 0 1) :
    ‖p.eval i s - z‖ < ‖p.eval j t - z‖ ↔ p.position i s < p.position j t :=
  p.eval_lt_iff_position_lt_of_strictMonoOn (fun x => ‖x - z‖)
    (fun k => strictMonoOn_norm_lineMap_sub (h k)) i j s t hs ht

/-- A route all of whose chords go outward is simple. -/
theorem Route.isSimple_of_outward (p : Route) (z : ℂ)
    (h : ∀ i : Fin p.segments, ‖p.point i.succ - p.point i.castSucc‖ ^ 2 <
      ‖p.point i.succ - z‖ ^ 2 - ‖p.point i.castSucc - z‖ ^ 2) : p.IsSimple :=
  Route.isSimple_of_strictMonoOn_eval (fun x => ‖x - z‖)
    (fun k => strictMonoOn_norm_lineMap_sub (h k))

end Cslib.Polygonal
