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
import CslibFrontier.Foundations.Topology.Path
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
open Cslib.ForMathlib.Path (exists_homotopy_three_subpaths)
open Cslib.ForMathlib.Path.Homotopy (trans_mem hcomp_mem)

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
  simp [radialExtend, min_eq_left hfinish, max_eq_left ht, sub_nonneg.mpr ht,
    sub_nonpos.mpr hfinish, AffineMap.lineMap_apply_module', DiskCuts.contact, add_comm]

private theorem DiskCuts.radialExtend_of_finish_le {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) {t : ℝ} (ht : cuts.finish e ≤ t) :
    cuts.radialExtend e t =
      AffineMap.lineMap (cuts.contact (e, true)) (D.vertex (G.edgeEndpoint e true))
        ((t - cuts.finish e) / (1 - cuts.finish e)) := by
  have hstart := (cuts.trimmedTime_lt e).le
  simp [radialExtend, min_eq_right ht, max_eq_right hstart, sub_nonpos.mpr (hstart.trans ht),
    sub_nonneg.mpr ht, AffineMap.lineMap_apply_module', DiskCuts.contact, add_comm]

private theorem DiskCuts.radialExtend_of_mem_trimmedTimes {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (e : Fin G.edges.length) {t : ℝ}
    (ht : t ∈ Icc (cuts.start e) (cuts.finish e)) :
    cuts.radialExtend e t = (D.route e).extend t := by
  simp [radialExtend, min_eq_left ht.2, max_eq_right ht.1, sub_nonpos.mpr ht.1,
    sub_nonpos.mpr ht.2]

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

private noncomputable def DiskCuts.timeAtRadialParameter {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (d : G.Dart) (r : ℝ) : ℝ :=
  if d.2 then cuts.finish d.1 + r * (1 - cuts.finish d.1)
  else cuts.start d.1 - r * cuts.start d.1

private theorem DiskCuts.timeAtRadialParameter_mem {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (d : G.Dart) {r : ℝ} (hr : r ∈ Icc 0 1) :
    cuts.timeAtRadialParameter d r ∈ Icc 0 1 := by
  rcases d with ⟨e, _ | _⟩ <;> simp only [timeAtRadialParameter, Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨by nlinarith [(cuts.start_mem e).1, (cuts.finish_mem e).1, (cuts.finish_mem e).2,
        hr.1, hr.2],
      by nlinarith [(cuts.start_mem e).1, (cuts.start_mem e).2, (cuts.finish_mem e).2,
        hr.1, hr.2]⟩

private theorem DiskCuts.radialExtend_timeAtRadialParameter {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (d : G.Dart) {r : ℝ} (hr : 0 ≤ r) :
    cuts.radialExtend d.1 (cuts.timeAtRadialParameter d r) =
      AffineMap.lineMap (cuts.contact d) (D.vertex d.vertex) r := by
  rcases d with ⟨e, _ | _⟩ <;> simp only [timeAtRadialParameter, Bool.false_eq_true, ↓reduceIte]
  · rw [cuts.radialExtend_of_le_start e (by nlinarith [(cuts.start_mem e).1])]
    exact congrArg _ ((div_eq_iff (cuts.start_mem e).1.ne').2 (by ring))
  · rw [cuts.radialExtend_of_finish_le e (by nlinarith [(cuts.finish_mem e).2])]
    exact congrArg _ ((div_eq_iff (sub_pos.mpr (cuts.finish_mem e).2).ne').2 (by ring))

private theorem DiskCuts.radial_subpath_cast_eq_segment {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (d : G.Dart) {t₁ t₂ r₁ r₂ : unitInterval}
    (ht₁ : (t₁ : ℝ) = cuts.timeAtRadialParameter d r₁)
    (ht₂ : (t₂ : ℝ) = cuts.timeAtRadialParameter d r₂) {v w : ℂ}
    (hx : cuts.routeWithRadialEnds d.1 t₁ = v) (hy : cuts.routeWithRadialEnds d.1 t₂ = w) :
    ((cuts.routeWithRadialEnds d.1).subpath t₁ t₂).cast hx.symm hy.symm = Path.segment v w := by
  ext t
  have hcomb : (Set.Icc.convexComb t₁ t₂ t : ℝ) =
      cuts.timeAtRadialParameter d (AffineMap.lineMap (r₁ : ℝ) r₂ (t : ℝ)) := by
    rw [Set.Icc.coe_convexComb, ht₁, ht₂]
    rcases d with ⟨e, _ | _⟩ <;>
      simp [timeAtRadialParameter, AffineMap.lineMap_apply_module] <;> ring
  change cuts.radialExtend d.1 _ = AffineMap.lineMap v w (t : ℝ)
  rw [hcomb, cuts.radialExtend_timeAtRadialParameter d
      ((convex_Ici (0 : ℝ)).lineMap_mem r₁.property.1 r₂.property.1 t.property), ← hx, ← hy]
  change _ = AffineMap.lineMap (cuts.radialExtend d.1 t₁) (cuts.radialExtend d.1 t₂) (t : ℝ)
  rw [ht₁, ht₂, cuts.radialExtend_timeAtRadialParameter d r₁.property.1,
    cuts.radialExtend_timeAtRadialParameter d r₂.property.1, AffineMap.apply_lineMap]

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
  let r₃ : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  let pt (side : Bool) (r : unitInterval) : unitInterval :=
    ⟨cuts.timeAtRadialParameter (e, side) r, cuts.timeAtRadialParameter_mem (e, side) r.property⟩
  have hcontact (side : Bool) : p (pt side 0) = cuts.contact (e, side) :=
    (cuts.radialExtend_timeAtRadialParameter (e, side) le_rfl).trans
      (AffineMap.lineMap_apply_zero _ _)
  have hinner (side : Bool) : p (pt side r₃) = cuts.innerContact (e, side) := by
    change cuts.radialExtend e (cuts.timeAtRadialParameter (e, side) (3 / 4)) = _
    rw [cuts.radialExtend_timeAtRadialParameter (e, side) (by norm_num), DiskCuts.innerContact,
      ← AffineMap.lineMap_apply_one_sub]
    norm_num
  have htrim : (p.subpath (pt false 0) (pt true 0)).cast (hcontact false).symm
      (hcontact true).symm = cuts.trimmedPath e := by
    ext t
    change cuts.radialExtend e (Set.Icc.convexComb (pt false 0) (pt true 0) t) =
      (D.route e).extend _
    rw [show (Set.Icc.convexComb (pt false 0) (pt true 0) t : ℝ) =
        AffineMap.lineMap (cuts.start e) (cuts.finish e) (t : ℝ) by
      simp [pt, timeAtRadialParameter, Set.Icc.coe_convexComb, AffineMap.lineMap_apply_module],
      cuts.radialExtend_of_mem_trimmedTimes e
        (segment_eq_Icc (cuts.trimmedTime_lt e).le ▸ lineMap_mem_segment ℝ _ _ t.property)]
  have hseg₁ := cuts.radial_subpath_cast_eq_segment (e, false) (r₁ := 1) (r₂ := r₃)
    (by simp [timeAtRadialParameter]) rfl p.source (hinner false)
  have hseg₂ := cuts.radial_subpath_cast_eq_segment (e, true) (r₁ := r₃) (r₂ := 1)
    rfl (by simp [timeAtRadialParameter]) (hinner true) p.target
  obtain ⟨M, hM⟩ :=
    exists_homotopy_three_subpaths p (pt false r₃) (pt false 0) (pt true 0) (pt true r₃)
  obtain ⟨F, hF⟩ := exists_homotopy_three_subpaths p 0 (pt false r₃) (pt true r₃) 1
  let K := ((Path.Homotopy.refl (p.subpath 0 (pt false r₃))).hcomp M).hcomp
    (Path.Homotopy.refl (p.subpath (pt true r₃) 1))
  refine ⟨((((K.trans F).pathCast p.source.symm p.target.symm).cast ?_ (by
      ext t
      exact congrArg p (Subtype.ext (by simp)))).symm).trans
      (((Path.Homotopy.refl _).hcomp H).hcomp (Path.Homotopy.refl _)),
    trans_mem _ _
      (fun st => hroute (trans_mem K F (U := range p)
        (hcomp_mem _ _
          (hcomp_mem _ _ (fun _ => ⟨_, rfl⟩) (fun u => hM ⟨u, rfl⟩))
          (fun _ => ⟨_, rfl⟩))
        (fun u => hF ⟨u, rfl⟩) (unitInterval.symm st.1, st.2)))
      (hcomp_mem _ _
        (hcomp_mem _ _
          (fun st => hroute (congrFun (congrArg DFunLike.coe hseg₁) st.2 ▸ ⟨_, rfl⟩)) hH)
        (fun st => hroute (congrFun (congrArg DFunLike.coe hseg₂) st.2 ▸ ⟨_, rfl⟩)))⟩
  rw [Path.cast_trans _ _ _ (hinner true).symm, Path.cast_trans _ _ _ (hinner false).symm,
    Path.cast_trans _ _ _ (hcontact true).symm, Path.cast_trans _ _ _ (hcontact false).symm,
    hseg₁, hseg₂, htrim,
    cuts.radial_subpath_cast_eq_segment (e, false) rfl rfl (hinner false) (hcontact false),
    cuts.radial_subpath_cast_eq_segment (e, true) rfl rfl (hcontact true) (hinner true)]
  rfl

private theorem DiskCuts.radialExtend_mem_radialSegment {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (d : G.Dart) {t : ℝ}
    (ht : t ∈ if d.2 then Icc (cuts.finish d.1) 1 else Icc 0 (cuts.start d.1)) :
    cuts.radialExtend d.1 t ∈ cuts.radialSegment d := by
  rcases d with ⟨e, _ | _⟩
  · rw [cuts.radialExtend_of_le_start e ht.2, radialSegment, segment_symm]
    exact lineMap_mem_segment ℝ _ _ ⟨div_nonneg (sub_nonneg.mpr ht.2) (cuts.start_mem e).1.le,
      (div_le_one (cuts.start_mem e).1).2 (by linarith [ht.1])⟩
  · rw [cuts.radialExtend_of_finish_le e ht.1, radialSegment, segment_symm]
    exact lineMap_mem_segment ℝ _ _ ⟨div_nonneg (sub_nonneg.mpr ht.1)
      (sub_pos.mpr (cuts.finish_mem e).2).le,
      (div_le_one (sub_pos.mpr (cuts.finish_mem e).2)).2 (by linarith [ht.2])⟩

/-- The path with radial ends traverses precisely the trimmed arc and its two radial segments. -/
theorem DiskCuts.range_routeWithRadialEnds {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    (e : Fin G.edges.length) : range (cuts.routeWithRadialEnds e) =
      cuts.trimmed e ∪ cuts.radialSegment (e, false) ∪ cuts.radialSegment (e, true) := by
  ext z
  refine ⟨fun ⟨t, ht⟩ => ?_, ?_⟩
  · by_cases ha : (t : ℝ) ≤ cuts.start e
    · exact Or.inl (Or.inr (ht ▸ cuts.radialExtend_mem_radialSegment (e, false) ⟨t.property.1, ha⟩))
    by_cases hb : cuts.finish e ≤ (t : ℝ)
    · exact Or.inr (ht ▸ cuts.radialExtend_mem_radialSegment (e, true) ⟨hb, t.property.2⟩)
    exact Or.inl (Or.inl ⟨t, ⟨by linarith, by linarith⟩,
      (cuts.radialExtend_of_mem_trimmedTimes e ⟨by linarith, by linarith⟩).symm.trans ht⟩)
  · have hrad (b : Bool) (hz : z ∈ cuts.radialSegment (e, b)) :
        z ∈ range (cuts.routeWithRadialEnds e) := by
      rw [radialSegment, segment_symm, segment_eq_image_lineMap] at hz
      obtain ⟨u, hu, rfl⟩ := hz
      exact ⟨⟨cuts.timeAtRadialParameter (e, b) u, cuts.timeAtRadialParameter_mem (e, b) hu⟩,
        cuts.radialExtend_timeAtRadialParameter (e, b) hu.1⟩
    rintro ((⟨t, ht, rfl⟩ | ha) | hb)
    · exact ⟨⟨t, (cuts.start_mem e).1.le.trans ht.1, ht.2.trans (cuts.finish_mem e).2.le⟩,
        cuts.radialExtend_of_mem_trimmedTimes e ht⟩
    · exact hrad false ha
    · exact hrad true hb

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
      by simp [timeAtRadialParameter, div_mul_cancel₀ _ ha.ne'],
      cuts.radialExtend_of_le_start e hl.le⟩
  by_cases hr : cuts.finish e < t
  · have hb := sub_pos.mpr (cuts.finish_mem e).2
    refine Or.inr ⟨true, _, ⟨div_pos (sub_pos.mpr hr) hb, (div_lt_one hb).mpr (by linarith [ht.2])⟩,
      by simp [timeAtRadialParameter, div_mul_cancel₀ _ hb.ne'],
      cuts.radialExtend_of_finish_le e hr.le⟩
  exact Or.inl ⟨⟨le_of_not_gt hl, le_of_not_gt hr⟩,
    cuts.radialExtend_of_mem_trimmedTimes e ⟨le_of_not_gt hl, le_of_not_gt hr⟩⟩

private theorem DiskCuts.radialInterior {D : ContinuousDrawing G} (cuts : D.DiskCuts)
    {d : G.Dart} (hd : d.vertex ∈ G.vertices) {r : ℝ} (hr : r ∈ Ioo 0 1) :
    let z := AffineMap.lineMap (cuts.contact d) (D.vertex d.vertex) r
    z ∈ cuts.radialSegment d ∧ z ≠ cuts.contact d ∧ z ≠ D.vertex d.vertex :=
  have hne := cuts.contact_ne_vertex d hd
  ⟨(segment_symm ℝ (cuts.contact d) (D.vertex d.vertex) ▸
      lineMap_mem_segment ℝ _ _ ⟨hr.1.le, hr.2.le⟩ : _ ∈ segment ℝ _ _),
    fun he => hr.1.ne' (AffineMap.lineMap_injective ℝ hne (by simpa using he)),
    fun he => hr.2.ne (AffineMap.lineMap_injective ℝ hne (by simpa using he))⟩

open RotationSystem in
private theorem DiskCuts.radialExtend_avoids_vertices {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    (e : Fin G.edges.length) {t : ℝ} (ht : t ∈ Ioo 0 1) (v : ℕ) (hv : v ∈ G.vertices) :
    cuts.radialExtend e t ≠ D.vertex v := by
  rcases cuts.radialExtend_open_piece e ht with ⟨_, hm⟩ | ⟨b, r, hr, _, he⟩
  · exact hm ▸ h.vertex_contacts e t ht v hv
  · have hd := vertex_mem hG (e, b)
    obtain ⟨hseg, _, hcenter⟩ := cuts.radialInterior hd hr
    exact fun hc => hcenter ((he.symm.trans hc).trans (congrArg D.vertex (by_contra fun hne =>
      Set.disjoint_left.mp (cuts.disks_disjoint _ hd v hv hne)
        ((he.symm.trans hc) ▸ cuts.radialSegment_subset_disk (e, b) hd hseg)
        (Metric.mem_closedBall_self (cuts.radius_pos v hv).le))).symm)

open RotationSystem in
private theorem DiskCuts.radialExtend_eq_of_open {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {e f : Fin G.edges.length} {t u : ℝ} (ht : t ∈ Ioo 0 1) (hu : u ∈ Ioo 0 1)
    (heq : cuts.radialExtend e t = cuts.radialExtend f u) : e = f ∧ t = u := by
  have hnot (d : G.Dart) {r : ℝ} (hr : r ∈ Ioo 0 1) (k : Fin G.edges.length)
      (hmid : AffineMap.lineMap (cuts.contact d) (D.vertex d.vertex) r ∈ cuts.trimmed k) : False :=
    let ⟨hseg, hcontact, _⟩ := cuts.radialInterior (vertex_mem hG d) hr
    hcontact (cuts.eq_contact_of_mem_trimmed_radialSegment h hG hmid hseg).2
  rcases cuts.radialExtend_open_piece e ht with ⟨htm, he⟩ | ⟨b, r, hr, ht', he⟩ <;>
    rcases cuts.radialExtend_open_piece f hu with ⟨hum, hf⟩ | ⟨c, s, hs, hu', hf⟩
  · have heq' : (D.route e).extend t = (D.route f).extend u := he.symm.trans (heq.trans hf)
    obtain rfl : e = f := by_contra fun hn => h.edge_contacts e f hn t u ht hu heq'
    exact ⟨rfl, h.simple e ht hu heq'⟩
  · exact (hnot (f, c) hs e ⟨t, htm, he.symm.trans (heq.trans hf)⟩).elim
  · exact (hnot (e, b) hr f ⟨u, hum, hf.symm.trans (heq.symm.trans he)⟩).elim
  · have heq' := he.symm.trans (heq.trans hf)
    obtain ⟨hseg, _, hcenter⟩ := cuts.radialInterior (vertex_mem hG (e, b)) hr
    have hends : ((e, b) : G.Dart) = (f, c) := by_contra fun hn =>
      hcenter (cuts.eq_vertex_of_mem_radialSegments h hG hn hseg
        (heq'.symm ▸ (cuts.radialInterior (vertex_mem hG (f, c)) hs).1)).2
    cases hends
    exact ⟨rfl, ht'.trans ((congrArg _ (AffineMap.lineMap_injective ℝ
      (cuts.contact_ne_vertex (e, b) (vertex_mem hG (e, b))) heq')).trans hu'.symm)⟩

/-- The continuous drawing obtained by replacing the ends of each path with
radial segments and keeping every original vertex. -/
@[expose] noncomputable def DiskCuts.toContinuousDrawing {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) : ContinuousDrawing G :=
  ⟨D.vertex, cuts.routeWithRadialEnds⟩

private theorem DiskCuts.toContinuousDrawing_extend {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (e : Fin G.edges.length) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    (cuts.toContinuousDrawing.route e).extend t = cuts.radialExtend e t :=
  (cuts.routeWithRadialEnds e).extend_apply ⟨ht.1.le, ht.2.le⟩

/-- The radial replacement agrees with the original edge at every retained time. -/
theorem DiskCuts.toContinuousDrawing_extend_eq_of_mem_trimmed {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (e : Fin G.edges.length) {t : ℝ}
    (ht : t ∈ Icc (cuts.start e) (cuts.finish e)) :
    (cuts.toContinuousDrawing.route e).extend t = (D.route e).extend t :=
  ((cuts.routeWithRadialEnds e).extend_apply
    ⟨(cuts.start_mem e).1.le.trans ht.1, ht.2.trans (cuts.finish_mem e).2.le⟩).trans
    (cuts.radialExtend_of_mem_trimmedTimes e ht)

/-- A time in a replaced end interval traverses the radial segment at that end. -/
theorem DiskCuts.toContinuousDrawing_extend_mem_radialSegment {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (d : G.Dart) {t : ℝ}
    (ht : t ∈ if d.2 then Icc (cuts.finish d.1) 1 else Icc 0 (cuts.start d.1)) :
    (cuts.toContinuousDrawing.route d.1).extend t ∈ cuts.radialSegment d :=
  (cuts.routeWithRadialEnds d.1).extend_apply (by
    rcases d with ⟨e, _ | _⟩ <;>
      exact ⟨by linarith [(cuts.finish_mem e).1, ht.1], by linarith [(cuts.start_mem e).2, ht.2]⟩) ▸
    cuts.radialExtend_mem_radialSegment d ht

/-- Radial replacement preserves the embedding, including at loops and at
vertices with several incident darts. -/
theorem DiskCuts.toContinuousDrawing_isEmbedding {D : ContinuousDrawing G}
    (cuts : D.DiskCuts) (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices) :
    cuts.toContinuousDrawing.IsEmbedding where
  vertices_injective := h.vertices_injective
  simple e _ ht _ hu he := (cuts.radialExtend_eq_of_open h hG ht hu
    ((cuts.toContinuousDrawing_extend e ht).symm.trans
      (he.trans (cuts.toContinuousDrawing_extend e hu)))).2
  vertex_contacts e _ ht v hv he := cuts.radialExtend_avoids_vertices h hG e ht v hv
    ((cuts.toContinuousDrawing_extend e ht).symm.trans he)
  edge_contacts e f hne _ _ ht hu he := hne (cuts.radialExtend_eq_of_open h hG ht hu
    ((cuts.toContinuousDrawing_extend e ht).symm.trans
      (he.trans (cuts.toContinuousDrawing_extend f hu)))).1

/-- The parametrized continuous drawing of the radial replacement has exactly
the support of the cut drawing. -/
theorem DiskCuts.toContinuousDrawing_support {D : ContinuousDrawing G} (cuts : D.DiskCuts) :
    cuts.toContinuousDrawing.support = cuts.support := by
  ext z
  simp only [support_eq_union_ranges, toContinuousDrawing, DiskCuts.support,
    cuts.range_routeWithRadialEnds, mem_union, mem_iUnion, Prod.exists, Bool.exists_bool]
  grind

/-- The support of the radially cut drawing is compact. -/
theorem DiskCuts.isCompact_support {D : ContinuousDrawing G} (cuts : D.DiskCuts) :
    IsCompact cuts.support :=
  cuts.toContinuousDrawing_support ▸ cuts.toContinuousDrawing.isCompact_support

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
  refine ⟨{ toHomotopy := ContinuousMap.Homotopy.affine (D.route e).toContinuousMap
              (cuts.routeWithRadialEnds e).toContinuousMap
            prop' s t ht := by
              rcases ht with rfl | rfl <;>
                simp [ContinuousMap.Homotopy.affine, Path.source, Path.target] },
    fun s t ht => by
      change AffineMap.lineMap (D.route e t) (cuts.radialExtend e t) (s : ℝ) = _
      rw [cuts.radialExtend_of_mem_trimmedTimes e ht, (D.route e).extend_apply t.property,
        AffineMap.lineMap_same_apply],
    fun s t ht => (hU _).lineMap_mem
      ((D.route e).extend_apply t.property ▸ hstart t ⟨t.property.1, ht⟩)
      (hdisks _ (vertex_mem hG (e, false)) (cuts.radialSegment_subset_disk (e, false)
        (vertex_mem hG (e, false))
        (cuts.radialExtend_mem_radialSegment (e, false) ⟨t.property.1, ht⟩)))
      s.property,
    fun s t ht => (hU _).lineMap_mem
      ((D.route e).extend_apply t.property ▸ hfinish t ⟨ht, t.property.2⟩)
      (hdisks _ (vertex_mem hG (e, true)) (cuts.radialSegment_subset_disk (e, true)
        (vertex_mem hG (e, true))
        (cuts.radialExtend_mem_radialSegment (e, true) ⟨ht, t.property.2⟩)))
      s.property⟩

/-- One choice of disks makes the radial replacement of every edge homotopic to the
original edge through paths avoiding any prescribed closed set disjoint from the drawing. -/
theorem IsEmbedding.exists_diskCuts_homotopic_avoiding {D : ContinuousDrawing G}
    (h : D.IsEmbedding) (hG : ∀ v ∈ G.incidenceVertices, v ∈ G.vertices)
    {K : Set ℂ} (hK : IsClosed K) (havoid : Disjoint D.support K) :
    ∃ cuts : D.DiskCuts, ∀ e : Fin G.edges.length,
      ∃ H : (D.route e).Homotopy (cuts.routeWithRadialEnds e), ∀ st, H st ∉ K := by
  choose r hr hsub using fun v =>
    show ∃ r > 0, v ∈ G.vertices → Metric.ball (D.vertex v) r ⊆ Kᶜ from
      if hv : v ∈ G.vertices then
        let ⟨r, hr, hs⟩ := Metric.isOpen_iff.mp hK.isOpen_compl _
          (Set.disjoint_left.mp havoid (Or.inl ⟨v, hv, rfl⟩))
        ⟨r, hr, fun _ => hs⟩
      else ⟨1, one_pos, fun hmem => (hv hmem).elim⟩
  obtain ⟨cuts, hdisks, hstart, hfinish⟩ := h.exists_diskCuts_within_vertex_neighborhoods hG
    (fun v => Metric.ball (D.vertex v) (r v)) (fun _ => Metric.isOpen_ball)
    (fun v _ => Metric.mem_ball_self (hr v))
  refine ⟨cuts, fun e => ?_⟩
  obtain ⟨H, hmid, hleft, hright⟩ := cuts.exists_routeHomotopy hG _ (fun _ => convex_ball ..)
    hdisks e (hstart e) (hfinish e)
  exact ⟨H, fun ⟨s, t⟩ =>
    if ha : (t : ℝ) ≤ cuts.start e then
      hsub _ (RotationSystem.vertex_mem hG (e, false)) (hleft s t ha)
    else if hb : cuts.finish e ≤ (t : ℝ) then
      hsub _ (RotationSystem.vertex_mem hG (e, true)) (hright s t hb)
    else hmid s t ⟨by linarith, by linarith⟩ ▸ Set.disjoint_left.mp havoid
      (Or.inr (mem_iUnion.mpr ⟨e, t, t.property, (D.route e).extend_apply t.property⟩))⟩

end Cslib.Complexity.Graph.ContinuousDrawing
