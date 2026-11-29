/-
Copyright (c) 2026 Erik Demaine, OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Geometry.Polygonal.Route
import Mathlib.Analysis.Convex.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Tactic.FieldSimp

/-!
# Simple replacements inside polygonal support

Use a shortest walk whose hops are segments in the given support. An intersection
between nonadjacent segments would replace several hops with at most two. Adjacent
segments that overlap away from their join can be replaced by one hop. The original
support may contain coincident segments or arbitrary self-intersections.
-/

public section

namespace Cslib.Polygonal.Route

open Set

private def visibility (S : Set ℂ) : SimpleGraph ℂ where
  Adj x y := x ≠ y ∧ segment ℝ x y ⊆ S
  symm := ⟨fun x y h => ⟨h.1.symm, segment_symm ℝ x y ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private theorem shortest_span_le {V : Type} {G : SimpleGraph V} {x y : V} (p : G.Walk x y)
    (hmin : ∀ q : G.Walk x y, p.length ≤ q.length) {i j : ℕ} (hj : j ≤ p.length)
    (q : G.Walk (p.getVert i) (p.getVert j)) : j ≤ i + q.length := by
  have h := hmin ((p.take i).append (q.append (p.drop j)))
  simp only [SimpleGraph.Walk.length_append, SimpleGraph.Walk.take_length,
    SimpleGraph.Walk.drop_length] at h
  have hi : i ⊓ p.length ≤ i := inf_le_left
  omega

private theorem visible_walk {S : Set ℂ} {x y : ℂ} (h : segment ℝ x y ⊆ S) :
    ∃ p : (visibility S).Walk x y, p.length ≤ 1 := by
  rcases eq_or_ne x y with rfl | hne
  · exact ⟨.nil, Nat.zero_le _⟩
  · exact ⟨.cons ⟨hne, h⟩ .nil, le_rfl⟩

private theorem nonadjacent_shortest_visibility_segments_disjoint {S : Set ℂ} {x y : ℂ}
    (p : (visibility S).Walk x y) (hmin : ∀ q : (visibility S).Walk x y, p.length ≤ q.length)
    {i j : ℕ} (hij : i + 1 < j) (hj : j < p.length) :
    Disjoint (segment ℝ (p.getVert i) (p.getVert (i + 1)))
      (segment ℝ (p.getVert j) (p.getVert (j + 1))) := by
  have hi : i < p.length := by omega
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have hleft := (show _ ∧ _ from p.adj_getVert_succ hi).2
  have hright := (show _ ∧ _ from p.adj_getVert_succ hj).2
  obtain ⟨l, hl⟩ := visible_walk
    (((convex_segment (p.getVert i) (p.getVert (i + 1))).segment_subset
      (left_mem_segment _ _ _) hz).trans hleft)
  obtain ⟨r, hr⟩ := visible_walk
    (((convex_segment (p.getVert j) (p.getVert (j + 1))).segment_subset
      hz' (right_mem_segment _ _ _)).trans hright)
  have h := shortest_span_le p hmin (Nat.succ_le_of_lt hj) (l.append r)
  rw [SimpleGraph.Walk.length_append] at h
  omega

private theorem route_reachable_in_its_support (p : Route) :
    (visibility p.support).Reachable p.start p.finish := by
  have walkTo (i : Fin (p.bends + 2)) :
      (visibility p.support).Reachable p.start (p.point i) := by
    induction i using Fin.induction with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ i ih =>
        have hseg : segment ℝ (p.point i.castSucc) (p.point i.succ) ⊆ p.support :=
          fun _ he => Set.mem_iUnion.mpr ⟨i, he⟩
        obtain ⟨q, _⟩ := visible_walk hseg
        exact ih.trans ⟨q⟩
  exact walkTo (Fin.last p.segments)


private theorem vertex_mem_segment_of_scaled_eq {a b c : ℂ} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : 0 < t)
    (he : s • (a - b) = t • (c - b)) : c ∈ segment ℝ b a := by
  have hmul : t * (s / t) = s := by field_simp
  have hscaled : t • ((s / t) • (a - b)) = t • (c - b) := by
    rwa [smul_smul, hmul]
  have hdiff := (smul_right_inj ht.ne').mp hscaled
  have hpoint : AffineMap.lineMap b a (s / t) = c := by
    rw [AffineMap.lineMap_apply_module', hdiff, sub_add_cancel]
  exact hpoint ▸ lineMap_mem_segment ℝ b a ⟨div_nonneg hs ht.le, (div_le_one ht).mpr hst⟩

private theorem segment_subset_union_of_nontrivial_attachment {a b c z : ℂ}
    (ha : z ∈ segment ℝ b a) (hc : z ∈ segment ℝ b c) (hne : z ≠ b) :
    segment ℝ a c ⊆ segment ℝ b a ∪ segment ℝ b c := by
  rw [segment_eq_image_lineMap] at ha hc
  obtain ⟨s, hs, he⟩ := ha
  obtain ⟨t, ht, hf⟩ := hc
  have hs' : 0 < s := hs.1.lt_of_ne fun h =>
    hne (by simpa only [← h, AffineMap.lineMap_apply_zero] using he.symm)
  have ht' : 0 < t := ht.1.lt_of_ne fun h =>
    hne (by simpa only [← h, AffineMap.lineMap_apply_zero] using hf.symm)
  have hh : s • (a - b) = t • (c - b) := by
    have h := he.trans hf.symm
    simpa only [AffineMap.lineMap_apply_module', add_left_inj] using h
  rcases le_total s t with hst | hts
  · exact ((convex_segment b a).segment_subset (right_mem_segment ℝ b a)
      (vertex_mem_segment_of_scaled_eq hs.1 hst ht' hh)).trans subset_union_left
  · exact ((convex_segment b c).segment_subset
      (vertex_mem_segment_of_scaled_eq ht.1 hts hs' hh.symm)
      (right_mem_segment ℝ b c)).trans subset_union_right

/-- A route with distinct endpoints has a simple replacement with the same endpoints
and support contained in the original support. -/
theorem exists_simple_replacement_subset_support (p : Route) (hend : p.start ≠ p.finish) :
    ∃ q : Route, q.IsSimple ∧ q.start = p.start ∧ q.finish = p.finish ∧ q.support ⊆ p.support := by
  obtain ⟨w, hw⟩ := (route_reachable_in_its_support p).exists_walk_length_eq_dist
  have hmin (a : (visibility p.support).Walk p.start p.finish) : w.length ≤ a.length :=
    hw ▸ SimpleGraph.dist_le a
  have hlen : 0 < w.length := by
    by_contra h
    have hz : w.length = 0 := Nat.eq_zero_of_not_pos h
    exact hend (w.getVert_zero.symm.trans (hz ▸ w.getVert_length))
  let q : Route := ⟨w.length - 1, fun i => w.getVert i.val⟩
  have hcount : q.segments = w.length := by
    exact Nat.sub_add_cancel hlen
  have shape (i : Fin q.segments) (s : ℝ) :
      q.eval i s = AffineMap.lineMap (w.getVert i.val) (w.getVert (i.val + 1)) s := rfl
  have edge (i : Fin q.segments) :
      (visibility p.support).Adj (w.getVert i.val) (w.getVert (i.val + 1)) :=
    w.adj_getVert_succ (hcount ▸ i.isLt)
  have eval_mem (i : Fin q.segments) (s : ℝ) (hs : s ∈ Icc 0 1) :
      q.eval i s ∈ segment ℝ (w.getVert i.val) (w.getVert (i.val + 1)) := by
    rw [shape]
    exact lineMap_mem_segment ℝ _ _ hs
  have samePos (i j : Fin q.segments) (s t : ℝ) (hs : s ∈ Icc 0 1) (ht : t ∈ Icc 0 1)
      (he : q.eval i s = q.eval j t) : q.position i s = q.position j t := by
    wlog hlo : i.val ≤ j.val generalizing i j s t with H
    · exact (H j i t s ht hs he.symm (le_of_lt (lt_of_not_ge hlo))).symm
    by_cases hsame : i.val = j.val
    · obtain rfl : i = j := Fin.ext hsame
      obtain rfl : s = t := AffineMap.lineMap_injective ℝ (edge i).ne
        ((shape i s).symm.trans (he.trans (shape i t)))
      rfl
    by_cases hnext : i.val + 1 = j.val
    · have hzi := eval_mem i s hs
      have hzj := he.symm ▸ eval_mem j t ht
      have hc : q.eval i s = w.getVert j.val := by
        by_contra hne
        have hzi' : q.eval i s ∈ segment ℝ (w.getVert j.val) (w.getVert i.val) := by
          rw [segment_symm ℝ, ← hnext]
          exact hzi
        have hshort := segment_subset_union_of_nontrivial_attachment hzi' hzj hne
        have hmem : segment ℝ (w.getVert i.val) (w.getVert (j.val + 1)) ⊆ p.support :=
          hshort.trans (union_subset (by
            rw [segment_symm ℝ, ← hnext]
            exact (show _ ∧ _ from edge i).2) (show _ ∧ _ from edge j).2)
        obtain ⟨small, hsmall⟩ := visible_walk hmem
        have hj : j.val + 1 ≤ w.length := Nat.succ_le_of_lt (hcount ▸ j.isLt)
        have hh := shortest_span_le w hmin hj small
        omega
      have hs' : s = 1 := AffineMap.lineMap_injective ℝ (edge i).ne (by
        rw [AffineMap.lineMap_apply_one]
        exact (shape i s).symm.trans (hc.trans (congrArg w.getVert hnext).symm))
      have ht' : t = 0 := AffineMap.lineMap_injective ℝ (edge j).ne (by
        rw [AffineMap.lineMap_apply_zero]
        exact (shape j t).symm.trans (he.symm.trans hc))
      rw [Route.position, Route.position, hs', ht', ← hnext]
      norm_num
    have hwide : i.val + 1 < j.val := by omega
    exact (Set.disjoint_left.mp
      (nonadjacent_shortest_visibility_segments_disjoint w hmin hwide (hcount ▸ j.isLt))
      (eval_mem i s hs) (he.symm ▸ eval_mem j t ht)).elim
  refine ⟨q, fun i j s t hs ht he => Or.inl (samePos i j s t hs ht he),
    w.getVert_zero, ?_, ?_⟩
  · change w.getVert q.segments = p.finish
    rw [hcount, w.getVert_length]
  · intro z hz
    obtain ⟨i, s, hs, rfl⟩ := (q.mem_support_iff z).mp hz
    exact (show _ ∧ _ from edge i).2 (eval_mem i s hs)

end Cslib.Polygonal.Route
