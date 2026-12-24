/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Combinatorics.Hall.Basic

/-!
# Removing a matching and a right vertex from a bipartite graph

Delete from a bipartite graph `G` the edges of a matching `M` (one edge `(u, M u)` for each left
vertex `u`) and all edges at one right vertex `v₀`; the result is `Cslib.Bipartite.dropMatching`.
Neighbourhoods and unique neighbourhoods shrink by at most `|J| + 1` for a set `J` of left
vertices (`Cslib.Bipartite.card_uniqueNeighbors_le_dropMatching`).

For a graph whose sets of at most `s` left vertices have more than `2 |S|` neighbours (`α |S|` for
some `α > 2`), every set `J` of at most `s` left vertices can still be matched into the remaining
graph (`Cslib.Bipartite.exists_injOn_dropMatching`): Hall's condition holds for the subsets `B` of
`J` because `B` has at least `2 |B| + 1` neighbours and loses at most `|B| + 1` of them.

A regular bipartite graph with equally many vertices on both sides has a perfect matching
(`Cslib.Bipartite.exists_matching_of_isBiregular`).

## Main definitions

* `Cslib.Bipartite.dropMatching`: the graph without the matching and the edges at `v₀`.

## Main results

* `Cslib.Bipartite.exists_matching_of_isBiregular`: a regular bipartite graph has a perfect
  matching.
* `Cslib.Bipartite.card_uniqueNeighbors_le_dropMatching`: the loss of unique neighbours.
* `Cslib.Bipartite.exists_injOn_dropMatching`: a small set of left vertices is matched into the
  remaining graph.

These are the graph side of the restriction of Theorem 5.7 of Mikša and Nordström
[MiksaNordstrom2024] in `CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.
SubsetCardinalityRestriction`.
-/

@[expose] public section

namespace Cslib.Bipartite

open Finset

variable {m n : ℕ}

/-- The graph `G` without the edge `(u, M u)` of each left vertex `u` and without the edges at the
right vertex `v₀`. -/
def dropMatching (G : Fin m → Fin n → Bool) (M : Fin m → Fin n) (v₀ : Fin n) :
    Fin m → Fin n → Bool :=
  fun u v => G u v && decide (v ≠ M u) && decide (v ≠ v₀)

theorem dropMatching_eq_true {G : Fin m → Fin n → Bool} {M : Fin m → Fin n} {v₀ : Fin n}
    {u : Fin m} {v : Fin n} :
    dropMatching G M v₀ u v = true ↔ G u v = true ∧ v ≠ M u ∧ v ≠ v₀ := by
  simp [dropMatching, and_assoc]

/-- A regular bipartite graph of positive degree with equally many vertices on both sides has a
perfect matching. -/
theorem exists_matching_of_isBiregular {d : ℕ} (hd : 0 < d) {G : Fin n → Fin n → Bool}
    (hG : IsBiregular (fun u v => G u v = true) d d) :
    ∃ M : Fin n → Fin n, Function.Injective M ∧ ∀ u, G u (M u) = true := by
  classical
  obtain ⟨M, hinj, hM⟩ := (all_card_le_biUnion_card_iff_exists_injective
    fun u => univ.filter fun v => G u v = true).1 fun S => by
      refine Nat.le_of_mul_le_mul_right ?_ hd
      refine card_mul_le_card_mul (fun u v => G u v = true) (fun u hu => ?_) fun v _ => ?_
      · refine (hG.1 u).ge.trans (card_le_card fun v hv => ?_)
        rw [mem_bipartiteAbove] at hv ⊢
        exact ⟨mem_biUnion.2 ⟨u, hu, by simpa using hv.2⟩, hv.2⟩
      · refine (card_le_card fun u hu => ?_).trans (hG.2 v).le
        rw [mem_bipartiteBelow] at hu ⊢
        exact ⟨mem_univ _, hu.2⟩
  exact ⟨M, hinj, fun u => by simpa using hM u⟩

variable {G : Fin m → Fin n → Bool} {M : Fin m → Fin n} {v₀ : Fin n}

/-- A neighbour of `J` in `G` is a neighbour in the remaining graph, a matching partner of a vertex
of `J`, or `v₀`. -/
private theorem neighbors_subset_dropMatching (J : Finset (Fin m)) :
    neighbors (fun u v => G u v = true) J ⊆
      neighbors (fun u v => dropMatching G M v₀ u v = true) J ∪ J.image M ∪ {v₀} := by
  intro v hv
  obtain ⟨u, hu, huv⟩ := mem_neighbors.1 hv
  simp only [mem_union, mem_singleton, mem_neighbors, mem_image]
  by_cases h1 : v = v₀
  · exact .inr h1
  by_cases h2 : ∃ u ∈ J, M u = v
  · exact .inl (.inr h2)
  refine .inl (.inl ⟨u, hu, ?_⟩)
  rw [dropMatching_eq_true]
  exact ⟨huv, fun h => h2 ⟨u, hu, h.symm⟩, h1⟩

/-- A set of left vertices loses at most `|J| + 1` neighbours. -/
private theorem card_neighbors_le_dropMatching (J : Finset (Fin m)) :
    #(neighbors (fun u v => G u v = true) J) ≤
      #(neighbors (fun u v => dropMatching G M v₀ u v = true) J) + #J + 1 := by
  classical
  have hsub := neighbors_subset_dropMatching (G := G) (M := M) (v₀ := v₀) J
  finset_card

/-- A set of left vertices loses at most `|J| + 1` unique neighbours. -/
theorem card_uniqueNeighbors_le_dropMatching (J : Finset (Fin m)) :
    #(uniqueNeighbors (fun u v => G u v = true) J) ≤
      #(uniqueNeighbors (fun u v => dropMatching G M v₀ u v = true) J) + #J + 1 := by
  classical
  have hsub : uniqueNeighbors (fun u v => G u v = true) J ⊆
      uniqueNeighbors (fun u v => dropMatching G M v₀ u v = true) J ∪ J.image M ∪ {v₀} := by
    intro v hv
    obtain ⟨u, hu, huv, huniq⟩ := mem_uniqueNeighbors_iff.1 hv
    simp only [mem_union, mem_singleton, mem_image]
    by_cases h1 : v = v₀
    · exact .inr h1
    by_cases h2 : ∃ u ∈ J, M u = v
    · exact .inl (.inr h2)
    refine .inl (.inl (mem_uniqueNeighbors_iff.2 ⟨u, hu, ?_, fun u' hu' h' => ?_⟩))
    · rw [dropMatching_eq_true]
      exact ⟨huv, fun h => h2 ⟨u, hu, h.symm⟩, h1⟩
    · rw [dropMatching_eq_true] at h'
      exact huniq u' hu' h'.1
  finset_card

/-- Hall's condition for a set `B` of left vertices of a graph in which small sets have
`α |B|` neighbours, for `α > 2`: it has at least `|B|` neighbours in the remaining graph. -/
private theorem card_le_card_neighbors_dropMatching {G : Fin n → Fin n → Bool}
    {M : Fin n → Fin n} {s : ℕ} {α : ℝ}
    (hexp : IsVertexExpander (fun u v => G u v = true) s α) (hα : 2 < α)
    {B : Finset (Fin n)} (hBs : #B ≤ s) :
    #B ≤ #(neighbors (fun u v => dropMatching G M v₀ u v = true) B) := by
  classical
  have h' := card_neighbors_le_dropMatching (G := G) (M := M) (v₀ := v₀) B
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  have hpos : (0 : ℝ) < #B := Nat.cast_pos.2 hB.card_pos
  have h2 : 2 * #B < #(neighbors (fun u v => G u v = true) B) := by
    have : (2 * #B : ℝ) < #(neighbors (fun u v => G u v = true) B) := by
      have := hexp B hBs
      nlinarith
    exact_mod_cast this
  omega

/-- A set `J` of at most `s` left vertices of a graph in which sets of at most `s` vertices have
`α |S|` neighbours, for `α > 2`, can be matched injectively into the graph without a matching and
without the edges at `v₀`. -/
theorem exists_injOn_dropMatching {G : Fin n → Fin n → Bool} {M : Fin n → Fin n} {s : ℕ}
    {α : ℝ}
    (hexp : IsVertexExpander (fun u v => G u v = true) s α) (hα : 2 < α)
    {J : Finset (Fin n)} (hJ : #J ≤ s) :
    ∃ f : Fin n → Fin n, (∀ u ∈ J, dropMatching G M v₀ u (f u) = true) ∧ Set.InjOn f J := by
  classical
  obtain ⟨f, hinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective
    fun u : J => univ.filter fun v => dropMatching G M v₀ u v = true).1 fun A => by
      have hA : #A = #(A.image Subtype.val) :=
        (card_image_of_injective _ Subtype.val_injective).symm
      have hBJ : A.image Subtype.val ⊆ J := fun u hu => by
        obtain ⟨a, -, rfl⟩ := mem_image.1 hu
        exact a.property
      rw [hA]
      refine (card_le_card_neighbors_dropMatching (M := M) (v₀ := v₀) hexp hα
        ((card_le_card hBJ).trans hJ)).trans (card_le_card fun v hv => ?_)
      obtain ⟨u, hu, huv⟩ := mem_neighbors.1 hv
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
      exact mem_biUnion.2 ⟨a, ha, mem_filter.2 ⟨mem_univ _, huv⟩⟩
  refine ⟨fun u => if h : u ∈ J then f ⟨u, h⟩ else u, fun u hu => ?_, fun a ha b hb hab => ?_⟩
  · simp only [hu, ↓reduceDIte]
    exact (mem_filter.1 (hf ⟨u, hu⟩)).2
  · simp only [Finset.mem_coe] at ha hb
    simp only [ha, hb, ↓reduceDIte] at hab
    exact congrArg Subtype.val (hinj hab)

end Cslib.Bipartite
