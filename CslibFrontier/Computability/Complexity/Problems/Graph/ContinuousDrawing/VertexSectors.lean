/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.ContinuousDrawing.Rotation
import CslibFrontier.Computability.Complexity.Problems.Graph.RotationSystem.IntervalOrder
import CslibFrontier.Foundations.Geometry.Polygonal.CircleGaps
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Finset.Max

/-!
# Clockwise sectors between vertex-disk contacts

At a vertex with at least one dart, the incident rays cut the complement of their directions
into open clockwise sectors. Each direction off the rays is in exactly one sector. The
oriented face successor moves from the reversed incoming ray across the sector to its
outgoing ray. At a leaf the complement of the single ray supplies the sector.

## Main definitions

* `Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts.InVertexSector`.

## Main results

* `Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts.existsUnique_vertexSector`.
* `Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts.faceNext_eq_and_inVertexSector_iff`.
-/

public section

namespace Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts

open Cslib.Polygonal Set

variable {G : Graph} {D : ContinuousDrawing G}

/-- A point on a vertex circle with the same direction as a dart's contact is that contact. -/
theorem eq_contact_of_mem_sphere_of_direction_eq (cuts : D.DiskCuts) (d : G.Dart) {z : ℂ}
    (hz : z ∈ Metric.sphere (D.vertex d.vertex) (cuts.radius d.vertex))
    (hθ : ((z - D.vertex d.vertex).arg : Real.Angle) = cuts.direction d) : z = cuts.contact d := by
  have hd := (Metric.mem_sphere.mp hz).trans (Metric.mem_sphere.mp (cuts.contact_mem_sphere d)).symm
  rw [dist_eq_norm, dist_eq_norm] at hd
  exact sub_left_inj.mp (Complex.ext_norm_arg hd (Complex.arg_coe_angle_eq_iff.mp hθ))

/-- Distinct darts at a vertex of an embedding have distinct disk-contact directions. -/
theorem directions_injective (cuts : D.DiskCuts) (hD : D.IsEmbedding) {a b : G.Dart}
    (hv : a.vertex = b.vertex) (hθ : cuts.direction a = cuts.direction b) : a = b := by
  have hs : cuts.contact a ∈ Metric.sphere (D.vertex b.vertex) (cuts.radius b.vertex) :=
    hv ▸ cuts.contact_mem_sphere a
  have hdir : ((cuts.contact a - D.vertex b.vertex).arg : Real.Angle) = cuts.direction b := by
    simpa only [← hv, direction] using hθ
  exact cuts.contact_injective hD (cuts.eq_contact_of_mem_sphere_of_direction_eq b hs hdir)

/-- An angle lies in the open sector immediately clockwise of the given dart.
At a leaf the sector consists of every direction other than the outgoing ray. -/
@[expose] def InVertexSector (cuts : D.DiskCuts) (r : RotationSystem G) (d : G.Dart)
    (θ : Real.Angle) : Prop :=
  if r.rotate d = d then θ ≠ cuts.direction d
  else sbtw (cuts.direction (r.rotate d)) θ (cuts.direction d)

/-- Every direction away from the incident rays belongs to exactly one
open sector at a vertex with an outgoing dart. -/
theorem existsUnique_vertexSector (cuts : D.DiskCuts)
    (hD : D.IsEmbedding)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) (a : G.Dart) {θ : Real.Angle}
    (hθ : ∀ d : G.Dart, d.vertex = a.vertex → θ ≠ cuts.direction d) :
    ∃! d : G.Dart, d.vertex = a.vertex ∧ cuts.InVertexSector r d θ := by
  classical
  let V := {d : G.Dart // d.vertex = a.vertex}
  let _ : Fintype V := Fintype.ofFinite V
  let L (d : V) := toIcoMod Real.two_pi_pos θ.toReal (cuts.direction d.val).toReal
  have hLangle (d : V) : (L d : Real.Angle) = cuts.direction d.val :=
    (Real.Angle.coe_toIcoMod _ _).trans (Real.Angle.coe_toReal _)
  have hL (d : V) : L d ∈ Ioo θ.toReal (θ.toReal + 2 * Real.pi) := by
    have hm := toIcoMod_mem_Ico Real.two_pi_pos θ.toReal (cuts.direction d.val).toReal
    refine ⟨hm.1.lt_of_ne ?_, hm.2⟩
    intro he
    exact hθ d.val d.property ((Real.Angle.coe_toReal θ).symm.trans
      ((congrArg (fun s : ℝ => (s : Real.Angle)) he).trans (hLangle d)))
  have hLinj : Function.Injective L := by
    intro d e he
    have ha : cuts.direction d.val = cuts.direction e.val :=
      (hLangle d).symm.trans ((congrArg (fun s : ℝ => (s : Real.Angle)) he).trans (hLangle e))
    exact Subtype.ext (cuts.directions_injective hD (d.property.trans e.property.symm) ha)
  have hV : (Finset.univ : Finset V).Nonempty := ⟨⟨a, rfl⟩, Finset.mem_univ _⟩
  obtain ⟨lo, _, hlo⟩ := Finset.exists_min_image Finset.univ L hV
  obtain ⟨hi, _, hhi⟩ := Finset.exists_max_image Finset.univ L hV
  have hmin (d : V) : L lo ≤ L d := hlo d (Finset.mem_univ d)
  have hmax (d : V) : L d ≤ L hi := hhi d (Finset.mem_univ d)
  have hspan (d e : V) : L d - L e < 2 * Real.pi := by linarith [(hL d).2, (hL e).1]
  have hrot : r.rotate lo.val = hi.val := by
    by_cases he : lo.val = hi.val
    · let w : V := ⟨r.rotate lo.val, (r.vertex_rotate lo.val).trans lo.property⟩
      have hle : L hi ≤ L w := (congrArg L (Subtype.ext he : lo = hi)).symm.le.trans (hmin w)
      exact congrArg Subtype.val (hLinj (le_antisymm (hmax w) hle))
    · have hv := lo.property.trans hi.property.symm
      apply (r.rotate_eq_iff_no_intermediate lo.val hi.val hv he).2
      intro d hd hda hdb hmem
      let q : V := ⟨d, hd.trans lo.property⟩
      have hlt₁ : L lo < L q := (hmin q).lt_of_ne (fun h =>
        hda (congrArg Subtype.val (hLinj h).symm))
      have hlt₂ : L q < L hi := (hmax q).lt_of_ne (fun h =>
        hdb (congrArg Subtype.val (hLinj h)))
      have horder :
          sbtw (cuts.direction lo.val) (cuts.direction q.val) (cuts.direction hi.val) := by
        simpa only [hLangle] using sbtw_angle_of_lt_of_span_lt hlt₁ hlt₂ (hspan hi lo)
      exact horder.not_sbtw ((hR lo.val q.val hi.val hd.symm
        (q.property.trans hi.property.symm) hda.symm hdb he).2 hmem)
  refine ⟨lo.val, ⟨lo.property, ?_⟩, fun d hd => ?_⟩
  · by_cases he : hi.val = lo.val
    · rw [DiskCuts.InVertexSector, ite_eq_left (hrot.trans he)]
      exact hθ _ lo.property
    · rw [DiskCuts.InVertexSector, ite_eq_right (fun hh => he (hrot.symm.trans hh)), hrot]
      have ht := (hmin hi).lt_of_ne (fun hh => he (congrArg Subtype.val (hLinj hh).symm))
      have hs := ((sbtw_angle_cut_iff_lt (hL lo) (hL hi)).2 ht).cyclic_right
      -- The cut is between the largest and smallest lifts in the cyclic order.
      simpa only [hLangle, Real.Angle.coe_toReal] using hs
  · let d' : V := ⟨d, hd.1⟩
    let w : V := ⟨r.rotate d, (r.vertex_rotate d).trans hd.1⟩
    by_cases hfixed : r.rotate d = d
    · exact ((r.sameCycle_iff d lo.val).2 (hd.1.trans lo.property.symm)).eq_of_left hfixed
    · have hs := hd.2
      rw [DiskCuts.InVertexSector, ite_eq_right hfixed] at hs
      have hlt : L d' < L w := (sbtw_angle_cut_iff_lt (hL d') (hL w)).1 (by
        rw [Real.Angle.coe_toReal, hLangle, hLangle]
        exact hs.cyclic_left)
      by_contra hne
      have hlt₀ : L lo < L d' := (hmin d').lt_of_ne (fun h =>
        hne (congrArg Subtype.val (hLinj h).symm))
      have hne' : lo.val ≠ r.rotate d := fun h =>
        (hlt₀.trans hlt).ne (congrArg L (Subtype.ext h : lo = w))
      have horder :
          sbtw (cuts.direction w.val) (cuts.direction lo.val) (cuts.direction d'.val) := by
        simpa only [hLangle] using
          (sbtw_angle_of_lt_of_span_lt hlt₀ hlt (hspan w lo)).cyclic_right
      have hinter := (hR d lo.val (r.rotate d) (hd.1.trans lo.property.symm)
        (lo.property.trans w.property.symm) hne hne' (Ne.symm hfixed)).1 horder
      exact ((r.rotate_eq_iff_no_intermediate d (r.rotate d) (r.vertex_rotate d).symm
        (Ne.symm hfixed)).1 rfl lo.val (lo.property.trans hd.1.symm) (fun h => hne h.symm) hne'
          hinter)

/-- An incoming and outgoing dart form a counterclockwise facial turn when
they share their turn vertex and the gap from the reversed incoming ray to
the outgoing ray contains no other incident ray. At a leaf the walk reverses
the incoming dart and the gap makes a full turn. -/
@[expose] def IsCounterclockwiseTurn (cuts : D.DiskCuts) (a b : G.Dart) : Prop :=
  a.reverse.vertex = b.vertex ∧
    if a.reverse = b then ∀ c : G.Dart, c.vertex = b.vertex → c = b
    else ∀ c : G.Dart, c.vertex = b.vertex →
      ¬ sbtw (cuts.direction a.reverse) (cuts.direction c) (cuts.direction b)

/-- The face successor is exactly the geometric counterclockwise turn. -/
theorem faceNext_eq_iff_counterclockwiseTurn (cuts : D.DiskCuts)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r) (a b : G.Dart) :
    r.faceNext a = b ↔ cuts.IsCounterclockwiseTurn a b := by
  have hstep : r.faceNext a = b ↔ r.rotate b = a.reverse := by
    change r.rotate.symm a.reverse = b ↔ r.rotate b = a.reverse
    exact r.rotate.symm_apply_eq.trans eq_comm
  rw [hstep, IsCounterclockwiseTurn]
  by_cases hleaf : a.reverse = b
  · rw [ite_eq_left hleaf]
    constructor
    · intro hrot
      have hfixed := hrot.trans hleaf
      exact ⟨congrArg Dart.vertex hleaf, fun c hc =>
        (((r.sameCycle_iff b c).2 hc.symm).eq_of_left hfixed).symm⟩
    · rintro ⟨_, hall⟩
      exact (hall (r.rotate b) (r.vertex_rotate b)).trans hleaf.symm
  · rw [ite_eq_right hleaf]
    have hgap (hvertex : a.reverse.vertex = b.vertex) :
        r.rotate b = a.reverse ↔ ∀ c : G.Dart, c.vertex = b.vertex →
          ¬ sbtw (cuts.direction a.reverse) (cuts.direction c) (cuts.direction b) := by
      have hstep' := r.rotate_eq_iff_no_intermediate b a.reverse hvertex.symm (Ne.symm hleaf)
      have hbetween (c : G.Dart) (hc : c.vertex = b.vertex)
          (hcb : c ≠ b) (hca : c ≠ a.reverse) :=
        hR b c a.reverse hc.symm (hc.trans hvertex.symm) hcb.symm hca (Ne.symm hleaf)
      constructor
      · intro hrot c hc hangle
        have hcb : c ≠ b := fun he => sbtw_irrefl_right (he ▸ hangle)
        have hca : c ≠ a.reverse := fun he => sbtw_irrefl_left (he ▸ hangle)
        exact hstep'.1 hrot c hc hcb hca ((hbetween c hc hcb hca).1 hangle)
      · intro hangle
        exact hstep'.2 fun c hc hcb hca hm => hangle c hc ((hbetween c hc hcb hca).2 hm)
    constructor
    · intro hrot
      have hv := (congrArg Dart.vertex hrot).symm.trans (r.vertex_rotate b)
      exact ⟨hv, (hgap hv).mp hrot⟩
    · rintro ⟨hv, h⟩
      exact (hgap hv).mpr h

/-- The oriented face successor crosses the empty angular gap from the reversed
incoming ray to the outgoing ray. A turn at a leaf has one ray and a full turn
of complement directions. -/
theorem faceNext_eq_and_inVertexSector_iff (cuts : D.DiskCuts)
    {r : RotationSystem G} (hR : cuts.ClockwiseOrder r)
    {a b : G.Dart} {θ : Real.Angle} (hvertex : a.reverse.vertex = b.vertex) :
    r.faceNext a = b ∧ cuts.InVertexSector r b θ ↔
      if a.reverse = b then
        (∀ c : G.Dart, c.vertex = b.vertex → c = b) ∧ θ ≠ cuts.direction b
      else
        sbtw (cuts.direction a.reverse) θ (cuts.direction b) ∧
          ∀ c : G.Dart, c.vertex = b.vertex →
            ¬ sbtw (cuts.direction a.reverse) (cuts.direction c) (cuts.direction b) := by
  have hturn := cuts.faceNext_eq_iff_counterclockwiseTurn hR a b
  have hsector (h : r.faceNext a = b) :
      cuts.InVertexSector r b θ ↔
        if a.reverse = b then θ ≠ cuts.direction b
        else sbtw (cuts.direction a.reverse) θ (cuts.direction b) := by
    have hrot : r.rotate b = a.reverse := by
      have hh : r.rotate.symm a.reverse = b := h
      exact (r.rotate.symm_apply_eq.mp hh).symm
    rw [InVertexSector, hrot]
  by_cases hleaf : a.reverse = b
  · rw [ite_eq_left hleaf]
    constructor
    · rintro ⟨h, hs⟩
      have hgap := (hturn.mp h).2
      rw [ite_eq_left hleaf] at hgap
      exact ⟨hgap, by simpa only [ite_eq_left hleaf] using (hsector h).mp hs⟩
    · rintro ⟨hgap, hs⟩
      have h := hturn.mpr ⟨hvertex, by rwa [ite_eq_left hleaf]⟩
      exact ⟨h, (hsector h).mpr (by rwa [ite_eq_left hleaf])⟩
  · rw [ite_eq_right hleaf]
    constructor
    · rintro ⟨h, hs⟩
      have hgap := (hturn.mp h).2
      rw [ite_eq_right hleaf] at hgap
      exact ⟨by simpa only [ite_eq_right hleaf] using (hsector h).mp hs, hgap⟩
    · rintro ⟨hs, hgap⟩
      have h := hturn.mpr ⟨hvertex, by rwa [ite_eq_right hleaf]⟩
      exact ⟨h, (hsector h).mpr (by rwa [ite_eq_right hleaf])⟩

end Cslib.Complexity.Graph.ContinuousDrawing.DiskCuts
