/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Neighborhood
public import CslibFrontier.Foundations.Geometry.Polygonal.RouteIntersectionParity
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import CslibFrontier.Foundations.Geometry.FiniteLineAvoidance
import CslibFrontier.Foundations.Geometry.Polygonal.CrossingSplice
import CslibFrontier.Foundations.Geometry.Polygonal.RouteInterior
import Mathlib.Data.Set.Card

/-!
# Simplifying polygonal routes with isolated double crossings

Cut out each self-crossing in a disk avoiding a prescribed closed set. Reversing the
intervening portion joins the two chords into a single route. The set of crossing points
strictly shrinks, while traversal on the protected set retains its parity and contact data.
-/

public section

namespace Cslib.Polygonal.Route

/-- Regularity of one open route, allowing crossings only between two segment interiors
on different supporting lines. -/
structure HasRegularSelfContacts (p : Route) : Prop where
  /-- All listed points, including the outer endpoints, are distinct. -/
  points_injective : Function.Injective p.point
  /-- A listed point is never in an open segment of the route. -/
  points_avoid_open : ∀ (a : Fin (p.segments + 1)) (i : Fin p.segments),
    p.point a ∉ openSegment ℝ (p.point i.castSucc) (p.point i.succ)
  /-- Distinct open segments that meet have distinct supporting lines. -/
  lines_ne : ∀ (i j : Fin p.segments), i ≠ j → ∀ z,
    z ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ) →
    z ∈ openSegment ℝ (p.point j.castSucc) (p.point j.succ) →
    affineSpan ℝ ({p.point i.castSucc, p.point i.succ} : Set ℂ) ≠
      affineSpan ℝ ({p.point j.castSucc, p.point j.succ} : Set ℂ)
  /-- No third open segment meets a crossing. -/
  no_open_triple : ∀ (i j k : Fin p.segments), i ≠ j → k ≠ i → k ≠ j → ∀ z,
    z ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ) →
    z ∈ openSegment ℝ (p.point j.castSucc) (p.point j.succ) →
    z ∉ openSegment ℝ (p.point k.castSucc) (p.point k.succ)

/-- Contact data preserved when replacing the source route `p` by `q` on a protected set. -/
structure PreservesContactsOn (p q : Route) (K : Set ℂ) : Prop where
  /-- The two continuous supports agree on the protected set. -/
  support_eq : q.support ∩ K = p.support ∩ K
  /-- Crossing parity with any observer route in the protected set is unchanged. -/
  parity_eq : ∀ r : Route, r.support ⊆ K → q.intersectionParity r = p.intersectionParity r
  /-- Each protected visit comes from a source visit with the same interior status. -/
  visits : ∀ (i : Fin q.segments) {t : ℝ}, t ∈ Set.Icc 0 1 → q.eval i t ∈ K →
    ∃ (j : Fin p.segments) (u : ℝ), u ∈ Set.Icc 0 1 ∧ p.eval j u = q.eval i t ∧
      (t ∈ Set.Ioo 0 1 ↔ u ∈ Set.Ioo 0 1)
  /-- Open segments through each protected point inject into the source open segments
  there, retaining supporting lines. -/
  open_segments : ∀ z ∈ K,
    ∃ f : {i : Fin q.segments // z ∈ openSegment ℝ (q.point i.castSucc) (q.point i.succ)} ↪
      {j : Fin p.segments // z ∈ openSegment ℝ (p.point j.castSucc) (p.point j.succ)},
      ∀ i, affineSpan ℝ ({q.point i.val.castSucc, q.point i.val.succ} : Set ℂ) =
        affineSpan ℝ ({p.point (f i).val.castSucc, p.point (f i).val.succ} : Set ℂ)

private abbrev crossings (p : Route) : Set ℂ := openSegmentCrossings
  (fun i : Fin p.segments => p.point i.castSucc) (fun i => p.point i.succ)

private theorem HasRegularSelfContacts.open_inter_subsingleton {p : Route}
    (h : p.HasRegularSelfContacts) (i j : Fin p.segments) (hij : i ≠ j) :
    (openSegment ℝ (p.point i.castSucc) (p.point i.succ) ∩
      openSegment ℝ (p.point j.castSucc) (p.point j.succ)).Subsingleton := by
  intro w hw w' hw'
  exact (segment_inter_subsingleton_of_affineSpan_ne (h.lines_ne i j hij w hw.1 hw.2)).anti
    (Set.inter_subset_inter (openSegment_subset_segment ℝ _ _) (openSegment_subset_segment ℝ _ _))
    hw hw'

private theorem simple_of_no_crossings {p : Route} (h : p.HasRegularSelfContacts)
    (hcross : crossings p = ∅) : p.IsSimple := by
  have hne (i : Fin p.segments) : p.point i.castSucc ≠ p.point i.succ := fun he => by
    have hi := congrArg Fin.val (h.points_injective he)
    simp at hi
  have hopen (i : Fin p.segments) {s : ℝ} (hs : s ∈ Set.Ioo 0 1) :
      p.eval i s ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ) := by
    rw [openSegment_eq_image_lineMap]
    exact ⟨s, hs, rfl⟩
  intro i j s t hs ht he
  apply Or.inl
  by_cases hsi : s ∈ Set.Ioo 0 1 <;> by_cases htj : t ∈ Set.Ioo 0 1
  · have hij : i = j := by
      by_contra hn
      have hm : p.eval i s ∈ crossings p := ⟨i, j, hn, hopen i hsi, he.symm ▸ hopen j htj⟩
      rw [hcross] at hm
      exact hm
    subst j
    exact congrArg (p.position i) (AffineMap.lineMap_injective ℝ (hne i) he)
  · obtain ⟨a, ha, _⟩ := exists_point_at_end_parameter j ht htj
    exact (h.points_avoid_open a i ((he.trans ha) ▸ hopen i hsi)).elim
  · obtain ⟨a, ha, _⟩ := exists_point_at_end_parameter i hs hsi
    exact (h.points_avoid_open a j ((he.symm.trans ha) ▸ hopen j htj)).elim
  · obtain ⟨a, ha, hpa⟩ := exists_point_at_end_parameter i hs hsi
    obtain ⟨b, hb, hpb⟩ := exists_point_at_end_parameter j ht htj
    rw [hpa, hpb, h.points_injective (ha.symm.trans (he.trans hb))]

private theorem splice_smaller {p : Route} (h : p.HasRegularSelfContacts) {K : Set ℂ}
    (hK : IsClosed K) (havoid : Disjoint (crossings p) K) {z : ℂ} (hz : z ∈ crossings p) :
    ∃ q : Route, q.HasRegularSelfContacts ∧ crossings q ⊂ crossings p ∧
      q.start = p.start ∧ q.finish = p.finish ∧
      (∀ b : Bool, ∃ c : ℝ, 0 < c ∧ q.germ b = c • p.germ b) ∧
      PreservesContactsOn p q K := by
  have hAvoidPoints : Disjoint (crossings p) (Set.range p.point) := by
    refine Set.disjoint_left.mpr ?_
    rintro w ⟨i, _, _, hi, _⟩ ⟨a, rfl⟩
    exact h.points_avoid_open a i hi
  obtain ⟨_, R, hpos, _, hlocal⟩ := exists_openSegment_crossing_neighborhoods
    (fun i : Fin p.segments => p.point i.castSucc) (fun i => p.point i.succ)
    (Set.finite_range p.point) hAvoidPoints h.open_inter_subsingleton
  have hzK : z ∉ K := fun he => Set.disjoint_left.mp havoid hz he
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z hzK
  let ρ := min (R z) δ / 2
  have hmin : 0 < min (R z) δ := lt_min (hpos z hz) hδ
  have hρ : 0 < ρ := half_pos hmin
  let B := Metric.closedBall z ρ
  have hB : B ⊆ Metric.closedBall z (R z) :=
    Metric.closedBall_subset_closedBall ((half_lt_self hmin).le.trans (min_le_left _ _))
  have hBK : Disjoint B K := Set.disjoint_left.mpr fun w hw => hball
    (Metric.closedBall_subset_ball ((half_lt_self hmin).trans_le (min_le_right _ _)) hw)
  have hends (a : Fin (p.segments + 1)) : p.point a ∉ B :=
    fun ha => Set.disjoint_left.mp (hlocal z hz).1 (hB ha) (Set.mem_range_self a)
  have hordered : ∃ i j : Fin p.segments, i < j ∧
      z ∈ openSegment ℝ (p.point i.castSucc) (p.point i.succ) ∧
      z ∈ openSegment ℝ (p.point j.castSucc) (p.point j.succ) := by
    obtain ⟨i, j, hij, hi, hj⟩ := hz
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact ⟨i, j, hlt, hi, hj⟩
    · exact ⟨j, i, hlt, hj, hi⟩
  obtain ⟨i, j, hlt, hi, hj⟩ := hordered
  have hij := hlt.ne
  have honly (k : Fin p.segments) (hki : k ≠ i) (hkj : k ≠ j) :
      Disjoint (segment ℝ (p.point k.castSucc) (p.point k.succ)) B := by
    refine ((hlocal z ⟨i, j, hij, hi, hj⟩).2 k ?_).symm.mono_right hB
    intro he
    exact h.no_open_triple i j k hij hki hkj z hi hj (mem_openSegment_of_ne_left_right
      (fun hk => h.points_avoid_open k.castSucc i (hk ▸ hi))
      (fun hk => h.points_avoid_open k.succ i (hk ▸ hi)) he)
  obtain ⟨q, hs, hf, _, hout, hp, hg, hcross, _, _, _, hvisit, hinj, hpts, hspan, _⟩ :=
    p.exists_splice_of_isolated_crossing i j hlt hρ hi hj
      (segment_inter_subsingleton_of_affineSpan_ne (h.lines_ne i j hij z hi hj)) hends honly
  have exterior (w : ℂ) (a b : Fin q.segments) (hab : a ≠ b)
      (ha : w ∈ openSegment ℝ (q.point a.castSucc) (q.point a.succ))
      (hb : w ∈ openSegment ℝ (q.point b.castSucc) (q.point b.succ)) : w ∉ B :=
    (hcross ⟨a, b, hab, ha, hb⟩).2
  have hreg : q.HasRegularSelfContacts := by
    refine ⟨hinj h.points_injective, hpts h.points_avoid_open, ?_, ?_⟩
    · intro a b hab w ha hb
      obtain ⟨f, hf⟩ := hspan w (exterior w a b hab ha hb)
      rw [hf ⟨a, ha⟩, hf ⟨b, hb⟩]
      exact h.lines_ne _ _ (fun he => hab (congrArg Subtype.val (f.injective (Subtype.ext he))))
        w (f ⟨a, ha⟩).property (f ⟨b, hb⟩).property
    · intro a b c hab hca hcb w ha hb hc
      obtain ⟨f, _⟩ := hspan w (exterior w a b hab ha hb)
      have hne {a b : Fin q.segments} {ha hb} (hh : a ≠ b) :
          (f ⟨a, ha⟩).val ≠ (f ⟨b, hb⟩).val := fun he =>
        hh (congrArg Subtype.val (f.injective (Subtype.ext he)))
      exact h.no_open_triple _ _ _ (hne hab) (hne hca) (hne hcb) w
        (f ⟨a, ha⟩).property (f ⟨b, hb⟩).property (f ⟨c, hc⟩).property
  refine ⟨q, hreg, Set.ssubset_iff_exists.mpr ⟨fun _ hw => (hcross hw).1, z,
    ⟨i, j, hij, hi, hj⟩, fun hw => (hcross hw).2 (Metric.mem_closedBall_self hρ.le)⟩,
    hs, hf, hg, ⟨?_, ?_, ?_, ?_⟩⟩
  · ext w
    have houtside (hw : w ∈ K) : w ∉ B := fun he => Set.disjoint_left.mp hBK he hw
    exact ⟨fun ⟨hw, hKmem⟩ => ⟨((hout ▸ ⟨hw, houtside hKmem⟩ : w ∈ p.support \ B)).1,
      hKmem⟩, fun ⟨hw, hKmem⟩ => ⟨((hout.symm ▸ ⟨hw, houtside hKmem⟩ :
        w ∈ q.support \ B)).1, hKmem⟩⟩
  · exact fun r hr => hp r (hBK.mono_right hr)
  · exact fun i _ ht hz => hvisit i ht (fun he => Set.disjoint_left.mp hBK he hz)
  · exact fun w hw => hspan w (fun he => Set.disjoint_left.mp hBK he hw)

/-- A route with regular self-contacts has a simple replacement with the same ends and
outgoing directions. A closed set disjoint from the original crossing points retains its
continuous support, visit data and crossing parity with every observer route it contains. -/
theorem HasRegularSelfContacts.exists_simple_replacement {p : Route}
    (h : p.HasRegularSelfContacts) {K : Set ℂ} (hK : IsClosed K)
    (havoid : Disjoint (openSegmentCrossings (fun i : Fin p.segments => p.point i.castSucc)
      (fun i => p.point i.succ)) K) :
    ∃ q : Route, q.IsSimple ∧ q.HasRegularSelfContacts ∧ q.start = p.start ∧ q.finish = p.finish ∧
      (∀ b : Bool, ∃ c : ℝ, 0 < c ∧ q.germ b = c • p.germ b) ∧
      PreservesContactsOn p q K := by
  by_cases hemp : crossings p = ∅
  · refine ⟨p, simple_of_no_crossings h hemp, h, rfl, rfl, ?_, ⟨rfl, ?_, ?_, ?_⟩⟩
    · exact fun b => ⟨1, zero_lt_one, (one_smul ℝ (p.germ b)).symm⟩
    · exact fun _ _ => rfl
    · exact fun i t ht _ => ⟨i, t, ht, rfl, Iff.rfl⟩
    · exact fun _ _ => ⟨Function.Embedding.refl _, fun _ => rfl⟩
  obtain ⟨z, hz⟩ := Set.ne_empty_iff_nonempty.mp hemp
  obtain ⟨q, hq, hsubset, hstart, hfinish, hg, hpq⟩ := splice_smaller h hK havoid hz
  have hfinite : (crossings p).Finite := (exists_openSegment_crossing_neighborhoods
    (fun i : Fin p.segments => p.point i.castSucc) (fun i => p.point i.succ)
    Set.finite_empty (Set.disjoint_empty _) h.open_inter_subsingleton).1
  have hlt := Set.ncard_lt_ncard hsubset hfinite
  obtain ⟨r, hr, hrreg, hrs, hrf, hrg, hqr⟩ :=
    hq.exists_simple_replacement hK (havoid.mono_left hsubset.subset)
  refine ⟨r, hr, hrreg, hrs.trans hstart, hrf.trans hfinish, ?_, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro b
    obtain ⟨c, hc, hcr⟩ := hrg b
    obtain ⟨d, hd, hdq⟩ := hg b
    exact ⟨c * d, mul_pos hc hd, by rw [hcr, hdq, mul_smul]⟩
  · exact hqr.support_eq.trans hpq.support_eq
  · exact fun s hs => (hqr.parity_eq s hs).trans (hpq.parity_eq s hs)
  · intro i t ht hk
    obtain ⟨j, u, hu, huq, htu⟩ := hqr.visits i ht hk
    obtain ⟨k, v, hv, hvp, huv⟩ := hpq.visits j hu (by rwa [huq])
    exact ⟨k, v, hv, hvp.trans huq, htu.trans huv⟩
  · intro w hw
    obtain ⟨f, hf⟩ := hqr.open_segments w hw
    obtain ⟨g, hg⟩ := hpq.open_segments w hw
    exact ⟨f.trans g, fun i => (hf i).trans (hg (f i))⟩
termination_by (crossings p).ncard

end Cslib.Polygonal.Route
