/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Algorithm
public import CslibFrontier.Computability.Complexity.Problems.Graph.Matching.Comparison

/-!
# Complete unweighted matching correctness

Maximum output is optimal against every actual Mathlib matching, with no supplied solver,
model or runtime hypothesis. Successful perfect search returns exactly the original edge pairs
of a perfect Mathlib subgraph; decision is equivalent to existence of a perfect matching.
All claims use the normalized existing `Graph.induced` convention on every raw graph.
-/

public section

namespace Cslib.Complexity.Graph

open Cslib.Logic.PL CSP
open Cslib.ForMathlib.SimpleGraph.Subgraph (IsMaximumMatching isMaximumMatching_iff_ncard
  IsMatching.isMaximumMatching_iff_ncard_verts)

variable {G : Graph}

/-- Minimum defect is maximum cardinality among all actual graph matchings. -/
theorem isMaximumMatching_positionsOfLabeling {f : OccurrenceLabeling G.matchingInstance Bool}
    (hf : IsOptimalLabeling Table.sem f) :
    IsMaximumMatching (G.matchingOfPositions (G.positionsOfLabeling f)) := by
  refine isMaximumMatching_iff_ncard.mpr
    ⟨isMatching_positionsOfLabeling hf.1, fun M hM => ?_⟩
  have hg := comparisonLabeling_valid G (positions M)
  have hle := hf.2 (G.comparisonLabeling (positions M)) hg
  have hid := defects_add_two_mul_positions hf.1
  have hgd := defects_add_two_mul_positions hg
  have hsub := Finset.card_le_card (positions_subset_comparison hM)
  rw [← card_positions M, ← card_positions _,
    positions_matchingOfPositions fun i hi => ((mem_positionsOfLabeling f i).mp hi).1]
  omega

/-- The executable position scan is exactly the semantic mutually selected edge set. -/
theorem matchingPositions_toFinset (G : Graph) (bits : List Bool) :
    (G.matchingPositions bits).toFinset =
      G.positionsOfLabeling (CSP.EdgeAugmenting.labeling G.matchingInstance bits) := by
  ext i
  simp only [List.mem_toFinset, mem_matchingPositions, mem_positionsOfLabeling]

/-- The total algorithm returns a Mathlib maximum matching on every raw input. -/
theorem maximumMatchingSubgraph_isMaximumMatching (G : Graph) :
    IsMaximumMatching G.maximumMatchingSubgraph := by
  obtain ⟨bits, hb, hf⟩ := matching_optimizer_spec G
  unfold maximumMatchingSubgraph maximumMatchingPositions
  rw [hb, Option.getD_some, matchingPositions_toFinset]
  exact isMaximumMatching_positionsOfLabeling hf

/-- Every returned position names an actual normalized original edge. -/
theorem maximumMatchingPositions_lt {i : ℕ} (hi : i ∈ G.maximumMatchingPositions) :
    i < G.edgeList.length := by
  exact (List.mem_filter.mp hi).1 |> List.mem_range.mp

/-- Returned canonical positions never repeat. -/
theorem nodup_maximumMatchingPositions (G : Graph) : G.maximumMatchingPositions.Nodup :=
  (List.nodup_range.filter _)

/-- Every returned edge is an original edge between distinct declared vertices. -/
theorem of_mem_maximumMatching {e : ℕ × ℕ} (he : e ∈ G.maximumMatching) :
    e ∈ G.edges ∧ e.1 ≠ e.2 ∧ e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
  exact of_mem_edgeList (getD_edgeList_mem (maximumMatchingPositions_lt hi))

/-- The public edge pairs are precisely the executable conversion of returned positions. -/
theorem maximumMatching_eq_edgesAtPositions (G : Graph) :
    G.maximumMatching = G.edgesAtPositions G.maximumMatchingPositions := rfl

/-- The number of returned original edge pairs is the actual subgraph's edge cardinality. -/
theorem length_maximumMatching (G : Graph) :
    G.maximumMatching.length = G.maximumMatchingSubgraph.edgeSet.ncard := by
  rw [maximumMatching, edgesAtPositions, List.length_map, ← card_positions,
    maximumMatchingSubgraph, positions_matchingOfPositions (fun _ hi => maximumMatchingPositions_lt
      (List.mem_toFinset.mp hi)), List.toFinset_card_of_nodup (nodup_maximumMatchingPositions G)]

/-- Maximum output is as large as every actual matching, including matchings with no extension
of the particular returned edges. -/
theorem maximumMatching_cardinality (G : Graph) (M : G.induced.Subgraph) (hM : M.IsMatching) :
    M.edgeSet.ncard ≤ G.maximumMatching.length := by
  rw [length_maximumMatching]
  exact (isMaximumMatching_iff_ncard.mp (maximumMatchingSubgraph_isMaximumMatching G)).2 M hM

/-- Covered vertices of valid position sets are exactly the endpoints of selected original edges. -/
theorem mem_verts_matchingOfPositions_iff {S : Finset ℕ}
    (hS : ∀ i ∈ S, i < G.edgeList.length) (v : ℕ) (hv : v ∈ G.vertices) :
    (⟨v, hv⟩ : {v // v ∈ G.vertices}) ∈ (G.matchingOfPositions S).verts ↔
      ∃ i ∈ S, incident (G.edgeList.getD i (0, 0)) v = true := by
  refine ⟨?_, fun ⟨i, hi, hinc⟩ =>
    mem_verts_of_incident_positions hv (by rwa [positions_matchingOfPositions hS]) hinc⟩
  rintro ⟨w, _, i, hi, he⟩
  refine ⟨i, hi, ?_⟩
  rcases he with h | h <;> rw [h] <;> simp [incident]

/-- The executable coverage scan is exactly spanning of the returned Mathlib subgraph. -/
theorem coversVertices_maximumMatching (G : Graph) :
    G.coversVertices G.maximumMatching = true ↔ G.maximumMatchingSubgraph.IsSpanning := by
  have hlt : ∀ i ∈ G.maximumMatchingPositions.toFinset, i < G.edgeList.length :=
    fun _ hi => maximumMatchingPositions_lt (List.mem_toFinset.mp hi)
  simp only [coversVertices, List.all_eq_true, mem_distinctVertices, List.any_eq_true,
    maximumMatching, edgesAtPositions, List.mem_map]
  refine ⟨fun h v => ?_, fun h v hv => ?_⟩
  · obtain ⟨_, ⟨i, hi, rfl⟩, hinc⟩ := h v.val v.property
    exact (mem_verts_matchingOfPositions_iff hlt v.val v.property).mpr
      ⟨i, List.mem_toFinset.mpr hi, hinc⟩
  · obtain ⟨i, hi, hinc⟩ := (mem_verts_matchingOfPositions_iff hlt v hv).mp (h ⟨v, hv⟩)
    exact ⟨_, ⟨i, List.mem_toFinset.mp hi, rfl⟩, hinc⟩

/-- A maximum matching spans exactly when any perfect matching exists. -/
theorem maximumMatchingSubgraph_isSpanning_iff (G : Graph) :
    G.maximumMatchingSubgraph.IsSpanning ↔ ∃ M : G.induced.Subgraph, M.IsPerfectMatching := by
  refine ⟨fun h => ⟨_, (maximumMatchingSubgraph_isMaximumMatching G).isMatching, h⟩, ?_⟩
  rintro ⟨M, hM⟩ v
  have hm := maximumMatchingSubgraph_isMaximumMatching G
  have hle := (IsMatching.isMaximumMatching_iff_ncard_verts hm.isMatching).mp hm M hM.1
  rw [hM.2.verts_eq_univ] at hle
  exact Set.eq_of_subset_of_ncard_le (Set.subset_univ _) hle (Set.toFinite _) ▸ Set.mem_univ v

/-- Complete successful perfect-search specification in the existing Mathlib subgraph model. -/
theorem perfectMatching_spec {edges : List (ℕ × ℕ)} (h : G.perfectMatching = some edges) :
    edges = G.maximumMatching ∧ G.maximumMatchingSubgraph.IsPerfectMatching := by
  unfold perfectMatching at h
  dsimp only at h
  split at h
  · next hc =>
    exact ⟨(Option.some.inj h).symm, (maximumMatchingSubgraph_isMaximumMatching G).isMatching,
      (coversVertices_maximumMatching G).mp hc⟩
  · contradiction

/-- Complete perfect decision, including normalization, empty graphs and isolates. -/
theorem decidePerfectMatching_eq_true (G : Graph) :
    G.decidePerfectMatching = true ↔ ∃ M : G.induced.Subgraph, M.IsPerfectMatching := by
  rw [← maximumMatchingSubgraph_isSpanning_iff, ← coversVertices_maximumMatching]
  unfold decidePerfectMatching perfectMatching
  dsimp only
  split <;> simp_all

/-- Search fails exactly when the actual induced graph has no perfect matching. -/
theorem perfectMatching_eq_none_iff (G : Graph) :
    G.perfectMatching = none ↔ ¬∃ M : G.induced.Subgraph, M.IsPerfectMatching := by
  rw [← decidePerfectMatching_eq_true]
  unfold decidePerfectMatching
  cases G.perfectMatching <;> simp

end Cslib.Complexity.Graph

namespace Cslib.Complexity.Graph

/-- The returned original endpoint pairs are exactly the edges of the certified subgraph. -/
theorem maximumMatchingSubgraph_adj_iff (G : Graph) (u v : {v // v ∈ G.vertices}) :
    G.maximumMatchingSubgraph.Adj u v ↔
      (u.val, v.val) ∈ G.maximumMatching ∨ (v.val, u.val) ∈ G.maximumMatching := by
  constructor
  · rintro ⟨_, i, hi, he | he⟩
    · exact Or.inl (List.mem_map.mpr ⟨i, List.mem_toFinset.mp hi, he⟩)
    · exact Or.inr (List.mem_map.mpr ⟨i, List.mem_toFinset.mp hi, he⟩)
  · rintro (h | h) <;> obtain ⟨hm, hne, _, _⟩ := of_mem_maximumMatching h <;>
      obtain ⟨i, hi, he⟩ := List.mem_map.mp h
    · exact ⟨(induced_adj.trans toSimpleGraph_adj).mpr ⟨hne, Or.inl hm⟩,
        i, List.mem_toFinset.mpr hi, Or.inl he⟩
    · exact ⟨(induced_adj.trans toSimpleGraph_adj).mpr ⟨hne.symm, Or.inr hm⟩,
        i, List.mem_toFinset.mpr hi, Or.inr he⟩

end Cslib.Complexity.Graph
