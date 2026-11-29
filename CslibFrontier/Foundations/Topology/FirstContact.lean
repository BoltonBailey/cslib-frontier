/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
# First contacts of paths with closed sets

A continuous path entering a closed set has a first contact time. Its prefix
in the complement reaches every neighborhood of that contact. A continuous real
function has a last crossing of a level between a lower starting value and a
higher ending value.
-/

public section

/-- The first time on a compact interval that a continuous function reaches a closed
set, starting outside the set and ending in it. -/
theorem Continuous.exists_first_mem_closed {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) {K : Set X}
    (hK : IsClosed K) (ha : f a ∉ K) (hb : f b ∈ K) :
    ∃ s ∈ Set.Ioc a b, f s ∈ K ∧ ∀ t ∈ Set.Ico a s, f t ∉ K := by
  let T := Set.Icc a b ∩ f ⁻¹' K
  have hT : IsCompact T := isCompact_Icc.inter_right (hK.preimage hf)
  obtain ⟨s, ⟨hs, hhit⟩, hmin⟩ := hT.exists_isLeast ⟨b, ⟨hab, le_rfl⟩, hb⟩
  have hs' : a < s := hs.1.lt_of_ne fun h => ha (h.symm ▸ hhit)
  exact ⟨s, ⟨hs', hs.2⟩, hhit, fun t ht h => ht.2.not_ge
    (hmin ⟨⟨ht.1, ht.2.le.trans hs.2⟩, h⟩)⟩

open Set in
/-- The last time on a compact interval at which a continuous real function
reaches a level, starting at or below it and ending strictly above it. -/
theorem Continuous.exists_last_level_before {f : ℝ → ℝ} (hf : Continuous f) {a b r : ℝ}
    (hab : a ≤ b) (ha : f a ≤ r) (hb : r < f b) :
    ∃ t ∈ Ico a b, f t = r ∧ ∀ u ∈ Ioc t b, r < f u := by
  let sublevel := Icc a b ∩ f ⁻¹' Iic r
  have hc : IsCompact sublevel := isCompact_Icc.inter_right (isClosed_Iic.preimage hf)
  obtain ⟨t, ⟨⟨hta, htb⟩, ht⟩, greatest⟩ := hc.exists_isGreatest ⟨a, ⟨le_rfl, hab⟩, ha⟩
  have hbefore : t < b := htb.lt_of_ne (fun he => hb.not_ge (he ▸ ht))
  have hafter (u : ℝ) (hu : u ∈ Ioc t b) : r < f u := by
    exact lt_of_not_ge (fun he => hu.1.not_ge (greatest ⟨⟨hta.trans hu.1.le, hu.2⟩, he⟩))
  refine ⟨t, ⟨hta, hbefore⟩, le_antisymm ht (le_of_not_gt fun hlt => ?_), hafter⟩
  obtain ⟨u, hu, he⟩ := intermediate_value_Icc htb hf.continuousOn ⟨hlt.le, hb.le⟩
  have hut : t < u := hu.1.lt_of_ne (fun h => hlt.ne (h.symm ▸ he))
  exact (hafter u ⟨hut, hu.2⟩).ne he.symm

/-- A continuous prefix avoiding a set can reach a point in any open neighborhood
of its terminal value while still avoiding the set. -/
theorem Continuous.exists_joinedIn_near_end {X : Type*} [TopologicalSpace X]
    {f : ℝ → X} (hf : Continuous f) {a b : ℝ} (hab : a < b) {K U : Set X}
    (hprefix : ∀ t ∈ Set.Ico a b, f t ∉ K) (hU : IsOpen U) (hb : f b ∈ U) :
    ∃ w ∈ U, JoinedIn Kᶜ (f a) w := by
  have hcl : b ∈ closure (Set.Ico a b) := by
    rw [closure_Ico hab.ne]
    exact ⟨hab.le, le_rfl⟩
  obtain ⟨t, ht, htab⟩ := mem_closure_iff.mp hcl (f ⁻¹' U) (hU.preimage hf) hb
  have hp : IsPathConnected (f '' Set.Ico a b) :=
    ((convex_Ico a b).isPathConnected ⟨a, le_rfl, hab⟩).image hf
  have hj := hp.joinedIn (f a) ⟨a, ⟨le_rfl, hab⟩, rfl⟩ (f t) ⟨t, htab, rfl⟩
  exact ⟨f t, ht, hj.mono (by rintro _ ⟨u, hu, rfl⟩; exact hprefix u hu)⟩
