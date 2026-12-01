/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.ProtectedMiddle
public import Mathlib.Topology.Homotopy.Path
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.Certificate
import CslibFrontier.Foundations.Topology.PathHomotopy
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Homotopy.Affine

/-!
# Homotopies for continuous disk cuts

Give the cut support a parametrization that preserves every middle arc at its
original times. Interpolation to the radial ends then fixes the middle arcs and
can be confined to convex neighborhoods at the endpoints.
A homotopy of the protected middle then extends to the full route by
attaching its unchanged radial ends.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing

open Set

variable {G : Graph}

-- Clamp the old path to the trimmed interval and extend it linearly at both ends.
private noncomputable def DiskCuts.radialExtend {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) (t : ℝ) : ℂ :=
  let p := (D.route e).extend
  let a := cuts.start e
  let b := cuts.finish e
  p (max a (min t b)) + (max (a - t) 0 / a) • (p 0 - p a) +
    (max (t - b) 0 / (1 - b)) • (p 1 - p b)

private theorem DiskCuts.radialExtend_of_le_start {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) {t : ℝ} (ht : t ≤ cuts.start e) :
    cuts.radialExtend e t =
      AffineMap.lineMap (cuts.contact (e, false)) (D.vertex (G.edgeEndpoint e false))
        ((cuts.start e - t) / cuts.start e) := by
  have hfinish := ht.trans (cuts.trimmedTime_lt e).le
  unfold radialExtend
  dsimp only
  rw [min_eq_left hfinish, max_eq_left ht, max_eq_left (sub_nonneg.mpr ht),
    max_eq_right (sub_nonpos.mpr hfinish), zero_div, zero_smul, add_zero, Path.extend_zero,
    AffineMap.lineMap_apply_module']
  change _ = ((cuts.start e - t) / cuts.start e) •
    (D.vertex (G.edgeEndpoint e false) - (D.route e).extend (cuts.start e)) + _
  exact add_comm _ _

private theorem DiskCuts.radialExtend_of_finish_le {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) {t : ℝ} (ht : cuts.finish e ≤ t) :
    cuts.radialExtend e t =
      AffineMap.lineMap (cuts.contact (e, true)) (D.vertex (G.edgeEndpoint e true))
        ((t - cuts.finish e) / (1 - cuts.finish e)) := by
  have hstart := (cuts.trimmedTime_lt e).le
  unfold radialExtend
  dsimp only
  rw [min_eq_right ht, max_eq_right hstart, max_eq_right (sub_nonpos.mpr (hstart.trans ht)),
    max_eq_left (sub_nonneg.mpr ht), zero_div, zero_smul, add_zero, Path.extend_one,
    AffineMap.lineMap_apply_module']
  change _ = ((t - cuts.finish e) / (1 - cuts.finish e)) •
    (D.vertex (G.edgeEndpoint e true) - (D.route e).extend (cuts.finish e)) + _
  exact add_comm _ _

private theorem DiskCuts.radialExtend_of_mem_trimmedTimes {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (e : Fin G.edges.length) {t : ℝ}
    (ht : t ∈ Icc (cuts.start e) (cuts.finish e)) :
    cuts.radialExtend e t = (D.route e).extend t := by
  unfold radialExtend
  dsimp only
  rw [min_eq_left ht.2, max_eq_right ht.1, max_eq_right (sub_nonpos.mpr ht.1),
    max_eq_right (sub_nonpos.mpr ht.2), zero_div, zero_div, zero_smul, zero_smul,
    add_zero, add_zero]

/-- Traverse the old middle arc at its original times, with straight segments
from and to the original endpoint vertices in the two remaining time intervals. -/
noncomputable def DiskCuts.routeWithRadialEnds {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) :
    Path (D.vertex (G.edgeEndpoint e false)) (D.vertex (G.edgeEndpoint e true)) :=
  Path.ofLine (f := cuts.radialExtend e)
    ((show Continuous (cuts.radialExtend e) from by
      unfold radialExtend
      fun_prop).continuousOn)
    (by rw [cuts.radialExtend_of_le_start e (cuts.start_mem e).1.le, sub_zero,
      div_self (cuts.start_mem e).1.ne', AffineMap.lineMap_apply_one])
    (by rw [cuts.radialExtend_of_finish_le e (cuts.finish_mem e).2.le,
      div_self (sub_pos.mpr (cuts.finish_mem e).2).ne', AffineMap.lineMap_apply_one])

private theorem DiskCuts.radial_subpath_eq_segment {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) (x y : unitInterval)
    (h : ((x : ℝ) ≤ cuts.start e ∧ (y : ℝ) ≤ cuts.start e) ∨
      (cuts.finish e ≤ x ∧ cuts.finish e ≤ y)) :
    let p := cuts.routeWithRadialEnds e
    p.subpath x y = Path.segment (p x) (p y) := by
  intro p
  ext t
  let z := Set.Icc.convexComb x y t
  have hz : (z : ℝ) = AffineMap.lineMap (x : ℝ) (y : ℝ) (t : ℝ) := by
    rw [Set.Icc.coe_convexComb, AffineMap.lineMap_apply_module]
    ring
  change cuts.radialExtend e z = AffineMap.lineMap (cuts.radialExtend e x)
    (cuts.radialExtend e y) (t : ℝ)
  have interpolate {S : Set ℝ} (hS : Convex ℝ S) (hx : (x : ℝ) ∈ S) (hy : (y : ℝ) ∈ S)
      {a b : ℂ} (slope origin scale : ℝ)
      (hformula : ∀ u ∈ S,
        cuts.radialExtend e u = AffineMap.lineMap a b (slope * (u - origin) / scale)) :
      cuts.radialExtend e z = AffineMap.lineMap (cuts.radialExtend e x)
        (cuts.radialExtend e y) (t : ℝ) := by
    have hzS : (z : ℝ) ∈ S := by
      rw [hz]
      exact hS.lineMap_mem hx hy t.property
    rw [hformula z hzS, hformula x hx, hformula y hy, ← AffineMap.apply_lineMap]
    congr 1
    rw [hz]
    simp only [AffineMap.lineMap_apply_module, smul_eq_mul]
    ring
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · refine interpolate (convex_Iic (cuts.start e)) hx hy
      (a := cuts.contact (e, false)) (b := D.vertex (G.edgeEndpoint e false))
      (-1) (cuts.start e) (cuts.start e) ?_
    intro u hu
    simpa only [neg_one_mul, neg_sub] using cuts.radialExtend_of_le_start e hu
  · refine interpolate (convex_Ici (cuts.finish e)) hx hy
      (a := cuts.contact (e, true)) (b := D.vertex (G.edgeEndpoint e true))
      1 (cuts.finish e) (1 - cuts.finish e) ?_
    intro u hu
    simpa only [one_mul] using cuts.radialExtend_of_finish_le e hu

/-- Replacing a protected middle path by an endpoint-fixed homotopy gives a homotopy
of the full radial route after attachment of its two inner segments. The deformation
stays in any set containing the radial route and the middle homotopy. -/
theorem DiskCuts.exists_routeHomotopy_of_middle {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length)
    {q : Path (cuts.innerContact (e, false)) (cuts.innerContact (e, true))}
    (H : (cuts.middlePath e).Homotopy q) {U : Set ℂ}
    (hroute : range (cuts.routeWithRadialEnds e) ⊆ U) (hH : ∀ st, H st ∈ U) :
    ∃ J : (cuts.routeWithRadialEnds e).Homotopy
        (((Path.segment (D.vertex (G.edgeEndpoint e false)) (cuts.innerContact (e, false))).trans
          q).trans (Path.segment (cuts.innerContact (e, true)) (D.vertex (G.edgeEndpoint e true)))),
      ∀ st, J st ∈ U := by
  let p := cuts.routeWithRadialEnds e
  have ha := (cuts.start_mem e).1
  have hb := (cuts.finish_mem e).2
  have hab := cuts.trimmedTime_lt e
  have ha₁ : cuts.start e ≤ 1 := hab.le.trans hb.le
  have hb₀ : 0 ≤ cuts.finish e := ha.le.trans hab.le
  let a : unitInterval := ⟨cuts.start e, ha.le, ha₁⟩
  let b : unitInterval := ⟨cuts.finish e, hb₀, hb.le⟩
  let c : unitInterval := ⟨cuts.start e / 4, by positivity, by linarith⟩
  let d : unitInterval := ⟨cuts.finish e + 3 * (1 - cuts.finish e) / 4,
    by linarith, by linarith⟩
  have hca : (c : ℝ) ≤ cuts.start e := by change cuts.start e / 4 ≤ _; linarith
  have hbd : cuts.finish e ≤ (d : ℝ) := by change _ ≤ cuts.finish e + _; linarith
  have hpa : p a = cuts.contact (e, false) := by
    change cuts.radialExtend e (cuts.start e) = _
    rw [cuts.radialExtend_of_mem_trimmedTimes e ⟨le_rfl, hab.le⟩]
    rfl
  have hpb : p b = cuts.contact (e, true) := by
    change cuts.radialExtend e (cuts.finish e) = _
    rw [cuts.radialExtend_of_mem_trimmedTimes e ⟨hab.le, le_rfl⟩]
    rfl
  have hpc : p c = cuts.innerContact (e, false) := by
    change cuts.radialExtend e (cuts.start e / 4) = _
    rw [cuts.radialExtend_of_le_start e hca, ContinuousDrawing.DiskCuts.innerContact]
    rw [show (cuts.start e - cuts.start e / 4) / cuts.start e = 1 - 1 / 4 by
      field_simp]
    exact AffineMap.lineMap_apply_one_sub _ _ _
  have hpd : p d = cuts.innerContact (e, true) := by
    change cuts.radialExtend e (cuts.finish e + 3 * (1 - cuts.finish e) / 4) = _
    rw [cuts.radialExtend_of_finish_le e hbd, ContinuousDrawing.DiskCuts.innerContact]
    rw [show (cuts.finish e + 3 * (1 - cuts.finish e) / 4 - cuts.finish e) /
        (1 - cuts.finish e) = 1 - 1 / 4 from by
      field_simp; ring]
    exact AffineMap.lineMap_apply_one_sub _ _ _
  have htrim : p.subpath a b = (cuts.trimmedPath e).cast hpa hpb := by
    ext t
    let z := Set.Icc.convexComb a b t
    have hz : (z : ℝ) = AffineMap.lineMap (cuts.start e) (cuts.finish e) (t : ℝ) := by
      rw [Set.Icc.coe_convexComb, AffineMap.lineMap_apply_module]
      rfl
    change cuts.radialExtend e z = (D.route e).extend
      (AffineMap.lineMap (cuts.start e) (cuts.finish e) (t : ℝ))
    rw [← hz, cuts.radialExtend_of_mem_trimmedTimes e]
    exact ⟨show a ≤ z from Set.Icc.le_convexComb hab.le t,
      show z ≤ b from Set.Icc.convexComb_le hab.le t⟩
  let L := Path.segment (D.vertex (G.edgeEndpoint e false)) (cuts.innerContact (e, false))
  let R := Path.segment (cuts.innerContact (e, true)) (D.vertex (G.edgeEndpoint e true))
  obtain ⟨M, hM⟩ := p.exists_homotopy_three_subpaths c a b d
  obtain ⟨F, hF⟩ := p.exists_homotopy_three_subpaths 0 c d 1
  let full := (((Path.Homotopy.refl (p.subpath 0 c)).hcomp M).hcomp
    (Path.Homotopy.refl (p.subpath d 1))).trans F
  let A := full.pathCast p.source.symm p.target.symm
  have hsub (x y : unitInterval) (st : unitInterval × unitInterval) :
      (Path.Homotopy.refl (p.subpath x y)) st ∈ U :=
    hroute (mem_range_self (Set.Icc.convexComb x y st.2))
  have hA (st : unitInterval × unitInterval) : A st ∈ U :=
    Path.Homotopy.trans_mem _ _
      (Path.Homotopy.hcomp_mem _ _
        (Path.Homotopy.hcomp_mem _ _ (hsub 0 c) (fun st => hroute (hM (mem_range_self st))))
        (hsub d 1))
      (fun st => hroute (hF (mem_range_self st))) st
  have castSegment (x y : unitInterval) {v w : ℂ} (hx : p x = v) (hy : p y = w)
      (ht : ((x : ℝ) ≤ cuts.start e ∧ (y : ℝ) ≤ cuts.start e) ∨
        (cuts.finish e ≤ x ∧ cuts.finish e ≤ y)) :
      (p.subpath x y).cast hx.symm hy.symm = Path.segment v w := by
    rw [cuts.radial_subpath_eq_segment e x y ht]
    ext t
    change AffineMap.lineMap (p x) (p y) (t : ℝ) = AffineMap.lineMap v w (t : ℝ)
    rw [hx, hy]
  have hL : (p.subpath 0 c).cast p.source.symm hpc.symm = L :=
    castSegment 0 c p.source hpc (Or.inl ⟨ha.le, hca⟩)
  have hR : (p.subpath d 1).cast hpd.symm p.target.symm = R :=
    castSegment d 1 hpd p.target (Or.inr ⟨hbd, hb.le⟩)
  have hleft := castSegment c a hpc hpa (Or.inl ⟨hca, le_rfl⟩)
  have hright := castSegment b d hpb hpd (Or.inr ⟨le_rfl, hbd⟩)
  have htrim' : (p.subpath a b).cast hpa.symm hpb.symm = cuts.trimmedPath e := by
    rw [htrim]
    rfl
  have hmid : (((p.subpath c a).trans (p.subpath a b)).trans (p.subpath b d)).cast
      hpc.symm hpd.symm = cuts.middlePath e := by
    rw [Path.cast_trans _ _ _ hpb.symm, Path.cast_trans _ _ _ hpa.symm, hleft, htrim', hright]
    rfl
  have hstart : (((p.subpath 0 c).trans
      (((p.subpath c a).trans (p.subpath a b)).trans (p.subpath b d))).trans
        (p.subpath d 1)).cast p.source.symm p.target.symm =
      (L.trans (cuts.middlePath e)).trans R := by
    rw [Path.cast_trans _ _ _ hpd.symm, Path.cast_trans _ _ _ hpc.symm, hL, hmid, hR]
  have hfinish : (p.subpath 0 1).cast p.source.symm p.target.symm = p := by
    rw [Path.subpath_zero_one]
    rfl
  let A' := A.cast hstart hfinish
  let B := ((Path.Homotopy.refl L).hcomp H).hcomp (Path.Homotopy.refl R)
  refine ⟨A'.symm.trans B, Path.Homotopy.trans_mem _ _ ?_ ?_⟩
  · intro st
    exact hA (unitInterval.symm st.1, st.2)
  · intro st
    apply Path.Homotopy.hcomp_mem
    · exact fun st => Path.Homotopy.hcomp_mem _ _
        (fun st => hroute ⟨Set.Icc.convexComb (0 : unitInterval) c st.2, by
          exact congrFun (congrArg DFunLike.coe hL) st.2⟩) hH st
    · intro st
      exact hroute ⟨Set.Icc.convexComb d (1 : unitInterval) st.2,
        congrFun (congrArg DFunLike.coe hR) st.2⟩

private theorem DiskCuts.radialExtend_mem_startSegment {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (e : Fin G.edges.length) {t : ℝ} (ht : t ∈ Icc 0 (cuts.start e)) :
    cuts.radialExtend e t ∈ cuts.radialSegment (e, false) := by
  rw [cuts.radialExtend_of_le_start e ht.2, radialSegment, segment_symm, segment_eq_image_lineMap]
  have ha := (cuts.start_mem e).1
  exact ⟨_, ⟨div_nonneg (sub_nonneg.mpr ht.2) ha.le,
    (div_le_one ha).2 (sub_le_self _ ht.1)⟩, rfl⟩

private theorem DiskCuts.radialExtend_mem_finishSegment {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (e : Fin G.edges.length) {t : ℝ} (ht : t ∈ Icc (cuts.finish e) 1) :
    cuts.radialExtend e t ∈ cuts.radialSegment (e, true) := by
  rw [cuts.radialExtend_of_finish_le e ht.1, radialSegment, segment_symm, segment_eq_image_lineMap]
  have hb := sub_pos.mpr (cuts.finish_mem e).2
  exact ⟨_, ⟨div_nonneg (sub_nonneg.mpr ht.1) hb.le,
    (div_le_one hb).2 (sub_le_sub_right ht.2 _)⟩, rfl⟩

/-- The path with radial ends traverses precisely the trimmed arc and its two radial segments. -/
theorem DiskCuts.range_routeWithRadialEnds {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) : range (cuts.routeWithRadialEnds e) =
      cuts.trimmed e ∪ cuts.radialSegment (e, false) ∪ cuts.radialSegment (e, true) := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    change cuts.radialExtend e t ∈ _
    by_cases ha : (t : ℝ) ≤ cuts.start e
    · exact Or.inl (Or.inr (cuts.radialExtend_mem_startSegment e ⟨t.property.1, ha⟩))
    by_cases hb : cuts.finish e ≤ (t : ℝ)
    · exact Or.inr (cuts.radialExtend_mem_finishSegment e ⟨hb, t.property.2⟩)
    have ht : (t : ℝ) ∈ Icc (cuts.start e) (cuts.finish e) :=
      ⟨(lt_of_not_ge ha).le, (lt_of_not_ge hb).le⟩
    exact Or.inl (Or.inl ⟨t, ht, (cuts.radialExtend_of_mem_trimmedTimes e ht).symm⟩)
  · rintro ((hm | ha) | hb)
    · obtain ⟨t, ht, rfl⟩ := hm
      have hunit : t ∈ Icc 0 1 :=
        ⟨(cuts.start_mem e).1.le.trans ht.1, ht.2.trans (cuts.finish_mem e).2.le⟩
      exact ⟨⟨t, hunit⟩, cuts.radialExtend_of_mem_trimmedTimes e ht⟩
    · rw [radialSegment, segment_symm, segment_eq_image_lineMap] at ha
      obtain ⟨u, hu, rfl⟩ := ha
      have ha := (cuts.start_mem e).1
      let t := cuts.start e - u * cuts.start e
      have ht₀ : 0 ≤ t := sub_nonneg.mpr (mul_le_of_le_one_left ha.le hu.2)
      have hta : t ≤ cuts.start e := sub_le_self _ (mul_nonneg hu.1 ha.le)
      have ht₁ : t ≤ 1 := hta.trans (lt_trans (cuts.start_mem e).2 (by norm_num)).le
      refine ⟨⟨t, ht₀, ht₁⟩, ?_⟩
      change cuts.radialExtend e t = _
      rw [cuts.radialExtend_of_le_start e hta]
      congr 1
      exact (div_eq_iff ha.ne').2 (by dsimp only [t]; ring)
    · rw [radialSegment, segment_symm, segment_eq_image_lineMap] at hb
      obtain ⟨u, hu, rfl⟩ := hb
      have hb := sub_pos.mpr (cuts.finish_mem e).2
      let t := cuts.finish e + u * (1 - cuts.finish e)
      have hbt : cuts.finish e ≤ t := le_add_of_nonneg_right (mul_nonneg hu.1 hb.le)
      have ht₀ : 0 ≤ t := (by linarith [(cuts.finish_mem e).1] : 0 ≤ cuts.finish e).trans hbt
      have ht₁ : t ≤ 1 := by linarith [mul_le_of_le_one_left hb.le hu.2]
      refine ⟨⟨t, ht₀, ht₁⟩, ?_⟩
      change cuts.radialExtend e t = _
      rw [cuts.radialExtend_of_finish_le e hbt]
      congr 1
      exact (div_eq_iff hb.ne').2 (by dsimp only [t]; ring)

private noncomputable def DiskCuts.timeAtRadialParameter {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (d : G.Dart) (r : ℝ) : ℝ :=
  if d.2 then cuts.finish d.1 + r * (1 - cuts.finish d.1)
  else cuts.start d.1 - r * cuts.start d.1

private theorem DiskCuts.radialExtend_open_piece {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (e : Fin G.edges.length) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (t ∈ Icc (cuts.start e) (cuts.finish e) ∧
      cuts.radialExtend e t = (D.route e).extend t) ∨
    ∃ b r, r ∈ Ioo (0 : ℝ) 1 ∧ t = cuts.timeAtRadialParameter (e, b) r ∧
      cuts.radialExtend e t =
        AffineMap.lineMap (cuts.contact (e, b)) (D.vertex (G.edgeEndpoint e b)) r := by
  by_cases hl : t < cuts.start e
  · have ha := (cuts.start_mem e).1
    refine Or.inr ⟨false, _,
      ⟨div_pos (sub_pos.mpr hl) ha, (div_lt_one ha).mpr (by linarith [ht.1])⟩,
      ?_, cuts.radialExtend_of_le_start e hl.le⟩
    change t = cuts.start e - (cuts.start e - t) / cuts.start e * cuts.start e
    rw [div_mul_cancel₀ _ ha.ne']
    ring
  by_cases hr : cuts.finish e < t
  · have hb := sub_pos.mpr (cuts.finish_mem e).2
    refine Or.inr ⟨true, _, ⟨div_pos (sub_pos.mpr hr) hb, (div_lt_one hb).mpr (by linarith [ht.2])⟩,
      ?_, cuts.radialExtend_of_finish_le e hr.le⟩
    change t = cuts.finish e + (t - cuts.finish e) / (1 - cuts.finish e) * (1 - cuts.finish e)
    rw [div_mul_cancel₀ _ hb.ne']
    ring
  exact Or.inl ⟨⟨le_of_not_gt hl, le_of_not_gt hr⟩,
    cuts.radialExtend_of_mem_trimmedTimes e ⟨le_of_not_gt hl, le_of_not_gt hr⟩⟩

private theorem DiskCuts.radialInterior {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    {d : G.Dart} (hd : d.vertex ∈ G.vertices) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    let z := AffineMap.lineMap (cuts.contact d) (D.vertex d.vertex) r
    z ∈ cuts.radialSegment d ∧ z ≠ cuts.contact d ∧ z ≠ D.vertex d.vertex := by
  dsimp only
  have hne := cuts.contact_ne_vertex d hd
  refine ⟨?_, ?_, ?_⟩
  · rw [radialSegment, segment_symm ℝ, segment_eq_image_lineMap ℝ]
    exact ⟨r, ⟨hr.1.le, hr.2.le⟩, rfl⟩
  · intro he
    exact hr.1.ne' ((AffineMap.lineMap_injective ℝ hne)
      (he.trans (AffineMap.lineMap_apply_zero _ _).symm))
  · intro he
    exact hr.2.ne ((AffineMap.lineMap_injective ℝ hne)
      (he.trans (AffineMap.lineMap_apply_one _ _).symm))

open RotationSystem in
private theorem DiskCuts.radialExtend_avoids_vertices {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (e : Fin G.edges.length) {t : ℝ} (ht : t ∈ Ioo 0 1) (v : ℕ) (hv : v ∈ G.vertices) :
    cuts.radialExtend e t ≠ D.vertex v := by
  rcases cuts.radialExtend_open_piece e ht with ⟨_, hm⟩ | ⟨b, r, hr, _, he⟩
  · rw [hm]
    exact h.vertex_contacts e t ht v hv
  · let d : G.Dart := (e, b)
    have hd := vertex_mem hG d
    obtain ⟨hseg, _, hcenter⟩ := cuts.radialInterior hd hr (d := d)
    rw [he]
    intro hc
    have hsame : d.vertex = v := by
      by_contra hne
      exact Set.disjoint_left.mp (cuts.disks_disjoint _ hd v hv hne)
        (hc ▸ cuts.radialSegment_subset_disk d hd hseg)
        (Metric.mem_closedBall_self (cuts.radius_pos v hv).le)
    exact hcenter (hc.trans (congrArg D.vertex hsame).symm)

open RotationSystem in
private theorem DiskCuts.radialExtend_eq_of_open {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {e f : Fin G.edges.length} {t u : ℝ} (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
    (heq : cuts.radialExtend e t = cuts.radialExtend f u) : e = f ∧ t = u := by
  have radial_not_mem_trimmed (d : G.Dart) {r : ℝ} (hr : r ∈ Ioo 0 1)
      (k : Fin G.edges.length) :
      AffineMap.lineMap (cuts.contact d) (D.vertex d.vertex) r ∉ cuts.trimmed k := by
    obtain ⟨hseg, hcontact, _⟩ := cuts.radialInterior (vertex_mem hG d) hr
    exact fun hmid => hcontact (cuts.eq_contact_of_mem_trimmed_radialSegment h hG hmid hseg).2
  rcases cuts.radialExtend_open_piece e ht with ⟨htm, he⟩ | ⟨b, r, hr, ht', he⟩
  · rcases cuts.radialExtend_open_piece f hu with ⟨_, hf⟩ | ⟨c, s, hs, _, hf⟩
    · have heq' := he.symm.trans (heq.trans hf)
      have he' : e = f := by
        by_contra hn
        exact h.edge_contacts e f hn t u ht hu heq'
      subst f
      exact ⟨rfl, h.simple e ht hu heq'⟩
    · exact (radial_not_mem_trimmed (f, c) hs e ⟨t, htm, he.symm.trans (heq.trans hf)⟩).elim
  · rcases cuts.radialExtend_open_piece f hu with ⟨hum, hf⟩ | ⟨c, s, hs, hu', hf⟩
    · exact (radial_not_mem_trimmed (e, b) hr f ⟨u, hum, hf.symm.trans (heq.symm.trans he)⟩).elim
    · obtain ⟨hseg, _, hcenter⟩ := cuts.radialInterior (vertex_mem hG (e, b)) hr
      obtain ⟨hseg', _, _⟩ := cuts.radialInterior (vertex_mem hG (f, c)) hs
      have heq' := he.symm.trans (heq.trans hf)
      have hends : ((e, b) : G.Dart) = (f, c) := by
        by_contra hn
        exact hcenter (cuts.eq_vertex_of_mem_radialSegments h hG hn hseg (heq'.symm ▸ hseg')).2
      have hef : e = f := congrArg Prod.fst hends
      have hbc : b = c := congrArg Prod.snd hends
      subst f
      subst c
      have hrs := (AffineMap.lineMap_injective ℝ
        (cuts.contact_ne_vertex (e, b) (vertex_mem hG (e, b)))) heq'
      exact ⟨rfl, ht'.trans (hrs.symm ▸ hu'.symm)⟩

/-- The continuous drawing obtained by replacing the ends of each path with
radial segments and keeping every original vertex. -/
@[expose] noncomputable def DiskCuts.toContinuousDrawing {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) : ContinuousDrawing G :=
  ⟨D.vertex, cuts.routeWithRadialEnds⟩

private theorem DiskCuts.toContinuousDrawing_extend {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (e : Fin G.edges.length) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (cuts.toContinuousDrawing.route e).extend t = cuts.radialExtend e t :=
  (cuts.routeWithRadialEnds e).extend_apply ⟨ht.1.le, ht.2.le⟩

/-- Radial replacement preserves the embedding, including at loops and at
vertices with several incident darts. -/
theorem DiskCuts.toContinuousDrawing_isEmbedding {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    cuts.toContinuousDrawing.IsEmbedding where
  vertices_injective := h.vertices_injective
  simple e := by
    intro t ht u hu he
    exact (cuts.radialExtend_eq_of_open h hG ht hu
      ((cuts.toContinuousDrawing_extend e ht).symm.trans
        (he.trans (cuts.toContinuousDrawing_extend e hu)))).2
  vertex_contacts e t ht v hv he :=
    cuts.radialExtend_avoids_vertices h hG e ht v hv
      ((cuts.toContinuousDrawing_extend e ht).symm.trans he)
  edge_contacts e f hne t u ht hu he :=
    hne (cuts.radialExtend_eq_of_open h hG ht hu
      ((cuts.toContinuousDrawing_extend e ht).symm.trans
        (he.trans (cuts.toContinuousDrawing_extend f hu)))).1

-- The support includes isolated vertices as well as the ranges of the radial routes.
private theorem DiskCuts.support_eq_union_routes {D : ContinuousDrawing G} (cuts : D.DiskCuts) :
    cuts.support = D.vertex '' {v | v ∈ G.vertices} ∪ ⋃ e, range (cuts.routeWithRadialEnds e) := by
  ext z
  constructor
  · rintro ((hv | hm) | hr)
    · exact Or.inl hv
    · obtain ⟨e, he⟩ := mem_iUnion.mp hm
      exact Or.inr (mem_iUnion.mpr ⟨e, (cuts.range_routeWithRadialEnds e).symm ▸
        Or.inl (Or.inl he)⟩)
    · obtain ⟨⟨e, b⟩, he⟩ := mem_iUnion.mp hr
      apply Or.inr
      refine mem_iUnion.mpr ⟨e, ?_⟩
      rw [cuts.range_routeWithRadialEnds e]
      cases b
      · exact Or.inl (Or.inr he)
      · exact Or.inr he
  · rintro (hv | hroute)
    · exact Or.inl (Or.inl hv)
    obtain ⟨e, he⟩ := mem_iUnion.mp hroute
    rw [cuts.range_routeWithRadialEnds e] at he
    rcases he with (hm | hl) | hr
    · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨e, hm⟩))
    · exact Or.inr (mem_iUnion.mpr ⟨(e, false), hl⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨(e, true), hr⟩)

/-- The parametrized continuous drawing of the radial replacement has exactly
the support of the cut drawing. -/
theorem DiskCuts.toContinuousDrawing_support {D : ContinuousDrawing G} (cuts : D.DiskCuts) :
    cuts.toContinuousDrawing.support = cuts.support := by
  rw [support_eq_union_ranges, cuts.support_eq_union_routes]
  rfl

open RotationSystem in
/-- Replacing the ends of an edge by radial segments gives a path homotopy
confined to the respective endpoint neighborhoods and fixed on the trimmed interval. -/
theorem DiskCuts.exists_routeHomotopy {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (U : ℕ → Set ℂ) (hU : ∀ v, Convex ℝ (U v))
    (hdisks : ∀ v ∈ G.vertices, Metric.closedBall (D.vertex v) (cuts.radius v) ⊆ U v)
    (e : Fin G.edges.length)
    (hstart : ∀ t ∈ Icc 0 (cuts.start e), (D.route e).extend t ∈ U (G.edgeEndpoint e false))
    (hfinish : ∀ t ∈ Icc (cuts.finish e) 1, (D.route e).extend t ∈ U (G.edgeEndpoint e true)) :
    ∃ H : (D.route e).Homotopy (cuts.routeWithRadialEnds e),
      (∀ s (t : unitInterval), (t : ℝ) ∈ Icc (cuts.start e) (cuts.finish e) →
        H (s, t) = D.route e t) ∧
      (∀ s (t : unitInterval), (t : ℝ) ≤ cuts.start e → H (s, t) ∈ U (G.edgeEndpoint e false)) ∧
      ∀ s (t : unitInterval), cuts.finish e ≤ (t : ℝ) → H (s, t) ∈ U (G.edgeEndpoint e true) := by
  let H : (D.route e).Homotopy (cuts.routeWithRadialEnds e) :=
    { toHomotopy := ContinuousMap.Homotopy.affine (D.route e).toContinuousMap
        (cuts.routeWithRadialEnds e).toContinuousMap
      prop' := by
        intro s t ht
        rcases ht with rfl | ht
        · change AffineMap.lineMap (D.route e 0) (cuts.routeWithRadialEnds e 0) (s : ℝ) = _
          simp only [Path.source, AffineMap.lineMap_same_apply]
          exact (D.route e).source.symm
        · obtain rfl := mem_singleton_iff.mp ht
          change AffineMap.lineMap (D.route e 1) (cuts.routeWithRadialEnds e 1) (s : ℝ) = _
          simp only [Path.target, AffineMap.lineMap_same_apply]
          exact (D.route e).target.symm }
  have hext (t : unitInterval) : (D.route e).extend t = D.route e t :=
    (D.route e).extend_apply t.property
  refine ⟨H, ?_, ?_, ?_⟩
  · intro s t ht
    change AffineMap.lineMap (D.route e t) (cuts.radialExtend e t) (s : ℝ) = _
    rw [cuts.radialExtend_of_mem_trimmedTimes e ht, hext, AffineMap.lineMap_same_apply]
  · intro s t ht
    change AffineMap.lineMap (D.route e t) (cuts.radialExtend e t) (s : ℝ) ∈ _
    have htime : (t : ℝ) ∈ Icc 0 (cuts.start e) := ⟨t.property.1, ht⟩
    apply (hU _).lineMap_mem _ _ s.property
    · rw [← hext t]
      exact hstart t htime
    · exact hdisks _ (vertex_mem hG (e, false)) (cuts.radialSegment_subset_disk (e, false)
        (vertex_mem hG (e, false)) (cuts.radialExtend_mem_startSegment e htime))
  · intro s t ht
    change AffineMap.lineMap (D.route e t) (cuts.radialExtend e t) (s : ℝ) ∈ _
    have htime : (t : ℝ) ∈ Icc (cuts.finish e) 1 := ⟨ht, t.property.2⟩
    apply (hU _).lineMap_mem _ _ s.property
    · rw [← hext t]
      exact hfinish t htime
    · exact hdisks _ (vertex_mem hG (e, true)) (cuts.radialSegment_subset_disk (e, true)
        (vertex_mem hG (e, true)) (cuts.radialExtend_mem_finishSegment e htime))

/-- One choice of disks makes the radial replacement of every edge homotopic to the
original edge through paths avoiding any prescribed closed set disjoint from the drawing. -/
theorem IsEmbedding.exists_diskCuts_homotopic_avoiding {D : ContinuousDrawing G}
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {K : Set ℂ} (hK : IsClosed K) (havoid : Disjoint D.support K) :
    ∃ cuts : D.DiskCuts, ∀ e : Fin G.edges.length,
      ∃ H : (D.route e).Homotopy (cuts.routeWithRadialEnds e), ∀ st, H st ∉ K := by
  have hball (v : ℕ) : ∃ r > 0, v ∈ G.vertices → Metric.ball (D.vertex v) r ⊆ Kᶜ := by
    by_cases hv : v ∈ G.vertices
    · have hcenter : D.vertex v ∈ Kᶜ :=
        Set.disjoint_left.mp havoid (Or.inl ⟨v, hv, rfl⟩)
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hK.isOpen_compl _ hcenter
      exact ⟨r, hr, fun _ => hsub⟩
    · exact ⟨1, by norm_num, fun hmem => (hv hmem).elim⟩
  choose r hr hsub using hball
  let U (v : ℕ) := Metric.ball (D.vertex v) (r v)
  obtain ⟨cuts, hdisks, hstart, hfinish⟩ := h.exists_diskCuts_within_vertex_neighborhoods hG U
    (fun _ => Metric.isOpen_ball) (fun v _ => Metric.mem_ball_self (hr v))
  refine ⟨cuts, fun e => ?_⟩
  obtain ⟨H, hmid, hleft, hright⟩ := cuts.exists_routeHomotopy hG U (fun _ => convex_ball ..)
    hdisks e (hstart e) (hfinish e)
  refine ⟨H, fun ⟨s, t⟩ => ?_⟩
  by_cases ha : (t : ℝ) ≤ cuts.start e
  · exact hsub _ (RotationSystem.vertex_mem hG (e, false)) (hleft s t ha)
  by_cases hb : cuts.finish e ≤ (t : ℝ)
  · exact hsub _ (RotationSystem.vertex_mem hG (e, true)) (hright s t hb)
  rw [hmid s t ⟨(lt_of_not_ge ha).le, (lt_of_not_ge hb).le⟩]
  apply Set.disjoint_left.mp havoid
  exact Or.inr (mem_iUnion.mpr ⟨e, ⟨t, t.property, (D.route e).extend_apply t.property⟩⟩)

end Cslib.Complexity.Graph.ContinuousDrawing
