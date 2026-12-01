/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine, OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Topology.Path
import CslibFrontier.Foundations.Analysis.Kakutani
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Order.ProjIcc

/-!
# Crossing paths in a rectangle and in a strip

Paths joining opposite pairs of sides of a rectangle intersect. The proof applies
Brouwer's fixed-point theorem to the two path parameters, projected to the unit
square. Extending a path along the bounding lines then rules out reversed endpoint
order for disjoint paths across a strip.
-/

public section

namespace Cslib

open Set

private theorem eq_zero_of_projIcc_add_eq {u v : ℝ}
    (hleft : u = 0 → 0 ≤ v) (hright : u = 1 → v ≤ 0)
    (hfix : (projIcc 0 1 zero_le_one (u + v) : ℝ) = u) : v = 0 := by
  by_cases hzero : u + v ≤ 0
  · rw [projIcc_eq_zero.mpr hzero] at hfix
    change (0 : ℝ) = u at hfix
    have hv := hleft hfix.symm
    linarith
  by_cases hone : 1 ≤ u + v
  · rw [projIcc_eq_one.mpr hone] at hfix
    change (1 : ℝ) = u at hfix
    have hv := hright hfix.symm
    linarith
  rw [projIcc_of_mem zero_le_one ⟨le_of_not_ge hzero, le_of_not_ge hone⟩] at hfix
  change u + v = u at hfix
  linarith

/-- Two paths in a rectangle joining opposite pairs of sides have a common point.
The first path runs from the left side to the right and the second from bottom to top. -/
theorem exists_eq_of_paths_crossing_rectangle {a b c d : ℝ × ℝ}
    (p : Path a b) (q : Path c d)
    (hp : range p ⊆ Icc a.1 b.1 ×ˢ Icc c.2 d.2)
    (hq : range q ⊆ Icc a.1 b.1 ×ˢ Icc c.2 d.2) :
    ∃ s t : unitInterval, p s = q t := by
  let S := (unitInterval : Set ℝ) ×ˢ (unitInterval : Set ℝ)
  let F (st : ℝ × ℝ) :=
    ((projIcc 0 1 zero_le_one (st.1 + ((q.extend st.2).1 - (p.extend st.1).1)) : ℝ),
      (projIcc 0 1 zero_le_one (st.2 + ((p.extend st.1).2 - (q.extend st.2).2)) : ℝ))
  have hproj : Continuous (fun t : ℝ => (projIcc 0 1 zero_le_one t : ℝ)) :=
    continuous_subtypeVal.comp continuous_projIcc
  have hp' := p.continuous_extend.comp (continuous_fst (X := ℝ) (Y := ℝ))
  have hq' := q.continuous_extend.comp (continuous_snd (X := ℝ) (Y := ℝ))
  have hF : Continuous F :=
    (hproj.comp (continuous_fst.add ((continuous_fst.comp hq').sub
      (continuous_fst.comp hp')))).prodMk
      (hproj.comp (continuous_snd.add ((continuous_snd.comp hp').sub
        (continuous_snd.comp hq'))))
  have hS : Convex ℝ S := (convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)
  have hmaps : MapsTo F S S := by
    intro st _
    exact ⟨(projIcc (0 : ℝ) 1 zero_le_one _).property, (projIcc (0 : ℝ) 1 zero_le_one _).property⟩
  obtain ⟨⟨s, t⟩, hst, hfix⟩ := Brouwer.exists_isFixedPt_of_isCompact_convex
    (show S.Nonempty from ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩⟩)
    (isCompact_Icc.prod isCompact_Icc) hS hmaps hF.continuousOn
  have hps := hp (mem_range_self (⟨s, hst.1⟩ : unitInterval))
  have hqt := hq (mem_range_self (⟨t, hst.2⟩ : unitInterval))
  have h₁ : (q.extend t).1 - (p.extend s).1 = 0 := by
    apply eq_zero_of_projIcc_add_eq (u := s)
    · intro hs
      rw [hs, p.extend_zero, q.extend_apply hst.2]
      exact sub_nonneg.mpr hqt.1.1
    · intro hs
      rw [hs, p.extend_one, q.extend_apply hst.2]
      exact sub_nonpos.mpr hqt.1.2
    · exact congrArg Prod.fst hfix
  have h₂ : (p.extend s).2 - (q.extend t).2 = 0 := by
    apply eq_zero_of_projIcc_add_eq (u := t)
    · intro ht
      rw [ht, q.extend_zero, p.extend_apply hst.1]
      exact sub_nonneg.mpr hps.2.1
    · intro ht
      rw [ht, q.extend_one, p.extend_apply hst.1]
      exact sub_nonpos.mpr hps.2.2
    · exact congrArg Prod.snd hfix
  refine ⟨⟨s, hst.1⟩, ⟨t, hst.2⟩, ?_⟩
  rw [← p.extend_apply hst.1, ← q.extend_apply hst.2]
  exact Prod.ext (sub_eq_zero.mp h₁).symm (sub_eq_zero.mp h₂)

/-- If two paths cross the same horizontal strip and their endpoints occur in
opposite horizontal orders on its two boundary lines, the paths intersect.
The first path meets the boundary lines only at its endpoints. -/
theorem exists_eq_of_paths_crossing_strip {a b c d : ℝ × ℝ}
    (p : Path a b) (q : Path c d) (hc : c.2 = a.2) (hd : d.2 = b.2)
    (hp : ∀ t : unitInterval, (p t).2 ∈ Icc a.2 b.2)
    (hq : ∀ t : unitInterval, (q t).2 ∈ Icc a.2 b.2)
    (hbottom : ∀ t : unitInterval, (p t).2 = a.2 → p t = a)
    (htop : ∀ t : unitInterval, (p t).2 = b.2 → p t = b)
    (hstart : a.1 < c.1) (hfinish : d.1 < b.1) :
    ∃ s t : unitInterval, p s = q t := by
  let X := range (fun t : unitInterval => (p t).1) ∪ range (fun t : unitInterval => (q t).1)
  have hX : IsCompact X :=
    (isCompact_range (continuous_fst.comp p.continuous)).union
      (isCompact_range (continuous_fst.comp q.continuous))
  obtain ⟨l, hl⟩ := hX.bddBelow
  obtain ⟨r, hr⟩ := hX.bddAbove
  have hpx (t : unitInterval) : (p t).1 ∈ Icc l r :=
    ⟨hl (Or.inl (mem_range_self t)), hr (Or.inl (mem_range_self t))⟩
  have hqx (t : unitInterval) : (q t).1 ∈ Icc l r :=
    ⟨hl (Or.inr (mem_range_self t)), hr (Or.inr (mem_range_self t))⟩
  have hlr : l ≤ r := (hpx 0).1.trans (hpx 0).2
  have hab : a.2 ≤ b.2 := by simpa only [p.source] using (hp 0).2
  let L : ℝ × ℝ := (l, b.2)
  let R : ℝ × ℝ := (r, a.2)
  let B := Icc l r ×ˢ Icc a.2 b.2
  have hB : Convex ℝ B := (convex_Icc l r).prod (convex_Icc a.2 b.2)
  have hL : L ∈ B := ⟨left_mem_Icc.mpr hlr, right_mem_Icc.mpr hab⟩
  have hR : R ∈ B := ⟨right_mem_Icc.mpr hlr, left_mem_Icc.mpr hab⟩
  have hpm : range p ⊆ B := by
    rintro _ ⟨t, rfl⟩
    exact ⟨hpx t, hp t⟩
  have hqm : range q ⊆ B := by
    rintro _ ⟨t, rfl⟩
    exact ⟨hqx t, hq t⟩
  have hcd : c ∈ B ∧ d ∈ B :=
    ⟨hqm ⟨0, q.source⟩, hqm ⟨1, q.target⟩⟩
  let Q := ((Path.segment L d).trans q.symm).trans (Path.segment c R)
  have hrange : range Q = (segment ℝ L d ∪ range q) ∪ segment ℝ c R := by
    rw [show Q = ((Path.segment L d).trans q.symm).trans (Path.segment c R) from rfl,
      Path.trans_range, Path.trans_range, Path.range_segment, Path.range_segment, Path.symm_range]
  have hQm : range Q ⊆ B := by
    rw [hrange]
    exact union_subset (union_subset (hB.segment_subset hL hcd.2) hqm)
      (hB.segment_subset hcd.1 hR)
  obtain ⟨u, t, he⟩ := exists_eq_of_paths_crossing_rectangle Q p hQm hpm
  have hz : p t ∈ range Q := ⟨u, he⟩
  rw [hrange] at hz
  rcases hz with (hz | hz) | hz
  · have hld : l ≤ d.1 := hcd.2.1.1
    have hsub : segment ℝ L d ⊆ Iic d.1 ×ˢ {b.2} :=
      ((convex_Iic d.1).prod (convex_singleton b.2)).segment_subset
        ⟨hld, rfl⟩ ⟨le_rfl, hd⟩
    have hm := hsub hz
    have hpt := htop t (mem_singleton_iff.mp hm.2)
    exact (hfinish.not_ge (hpt ▸ hm.1)).elim
  · obtain ⟨v, hv⟩ := hz
    exact ⟨t, v, hv.symm⟩
  · have hcr : c.1 ≤ r := hcd.1.1.2
    have hsub : segment ℝ c R ⊆ Ici c.1 ×ˢ {a.2} :=
      ((convex_Ici c.1).prod (convex_singleton a.2)).segment_subset
        ⟨le_rfl, hc⟩ ⟨hcr, rfl⟩
    have hm := hsub hz
    have hpt := hbottom t (mem_singleton_iff.mp hm.2)
    exact (hstart.not_ge (hpt ▸ hm.1)).elim

end Cslib
