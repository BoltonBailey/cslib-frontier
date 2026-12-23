/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.Bipartite
import Mathlib.Tactic.Linarith

/-!
# Expansion from few common neighbours

A bipartite graph in which every left vertex has at least `δ` neighbours and two distinct left
vertices have at most `t` common neighbours expands small sets: a set of `k` left vertices has at
least `k (δ - t (k - 1) / 2)` neighbours, by inclusion–exclusion over the vertices added one at a
time. With the unique-neighbour lemma (`Cslib.Bipartite.IsVertexExpander.le_card_uniqueNeighbors`)
this gives unique-neighbour expansion when left degrees are at most `c`.

## Main results

* `Cslib.Bipartite.le_card_neighbors_of_card_common_le`: the neighbourhood bound, without
  division.
* `Cslib.Bipartite.isVertexExpander_of_card_common_le`: vertex expansion of sets of at most `k`
  vertices by `δ - t (k - 1) / 2`.
* `Cslib.Bipartite.le_card_uniqueNeighbors_of_card_common_le`: at least
  `(2 δ - t (k - 1) - c) |S|` unique neighbours.
-/

public section

namespace Cslib.Bipartite

open Finset

variable {ι κ : Type*} [Fintype κ] {G : ι → κ → Prop} [∀ i j, Decidable (G i j)]

/-- A set `S` of left vertices has at least `δ |S| - t |S| (|S| - 1) / 2` neighbours when every
left vertex has at least `δ` neighbours and two distinct left vertices have at most `t` common
neighbours (stated without division). -/
theorem le_card_neighbors_of_card_common_le {δ t : ℕ}
    (hδ : ∀ i, δ ≤ #(univ.bipartiteAbove G i))
    (ht : ∀ i i', i ≠ i' → #{j | G i j ∧ G i' j} ≤ t) (S : Finset ι) :
    2 * δ * #S + t * #S ≤ 2 * #(neighbors G S) + t * #S * #S := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have hA : neighbors G {a} = univ.bipartiteAbove G a := by
      ext w
      simp [neighbors, bipartiteAbove]
    have hN : neighbors G (insert a S) = neighbors G {a} ∪ neighbors G S := by
      ext w
      simp only [mem_neighbors, mem_insert, mem_union, mem_singleton]
      constructor
      · rintro ⟨i, rfl | hi, hiw⟩
        · exact Or.inl ⟨i, rfl, hiw⟩
        · exact Or.inr ⟨i, hi, hiw⟩
      · rintro (⟨i, rfl, hiw⟩ | ⟨i, hi, hiw⟩)
        · exact ⟨i, Or.inl rfl, hiw⟩
        · exact ⟨i, Or.inr hi, hiw⟩
    have hinter : #(neighbors G {a} ∩ neighbors G S) ≤ #S * t := by
      refine (card_le_card (t := S.biUnion fun j => {w | G a w ∧ G j w}) fun w hw => ?_).trans
        (card_biUnion_le_card_mul S _ t fun j hj => ht a j (fun h => ha (h ▸ hj)))
      obtain ⟨hw1, hw2⟩ := mem_inter.1 hw
      obtain ⟨j, hj, hjw⟩ := mem_neighbors.1 hw2
      rw [hA] at hw1
      simp only [mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨j, hj, (mem_filter.1 hw1).2, hjw⟩
    have hdeg : δ ≤ #(neighbors G {a}) := hA ▸ hδ a
    have hu := card_union_add_card_inter (neighbors G {a}) (neighbors G S)
    rw [card_insert_of_notMem ha, hN]
    nlinarith

/-- **Vertex expansion from few common neighbours.** If every left vertex has at least `δ`
neighbours and two distinct left vertices have at most `t` common neighbours, every set of at most
`k` left vertices has at least `δ - t (k - 1) / 2` neighbours per vertex. -/
theorem isVertexExpander_of_card_common_le {δ t : ℕ} (k : ℕ)
    (hδ : ∀ i, δ ≤ #(univ.bipartiteAbove G i))
    (ht : ∀ i i', i ≠ i' → #{j | G i j ∧ G i' j} ≤ t) :
    IsVertexExpander G k ((δ : ℝ) - t * (k - 1) / 2) := fun S hS => by
  have h : (2 * δ * #S + t * #S : ℝ) ≤ 2 * #(neighbors G S) + t * #S * #S := by
    exact_mod_cast le_card_neighbors_of_card_common_le hδ ht S
  have hk : (#S : ℝ) ≤ k := by exact_mod_cast hS
  have hk0 : (0 : ℝ) ≤ #S := Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  nlinarith [mul_nonneg (mul_nonneg ht0 hk0) (sub_nonneg.2 hk)]

/-- **Unique-neighbour expansion from few common neighbours.** If every left vertex has between
`δ` and `c` neighbours and two distinct left vertices have at most `t` common neighbours, a set
`S` of at most `k` left vertices has at least `(2 δ - t (k - 1) - c) |S|` unique neighbours. -/
theorem le_card_uniqueNeighbors_of_card_common_le {c δ t k : ℕ} (hc : IsLeftBounded G c)
    (hδ : ∀ i, δ ≤ #(univ.bipartiteAbove G i))
    (ht : ∀ i i', i ≠ i' → #{j | G i j ∧ G i' j} ≤ t) {S : Finset ι} (hS : #S ≤ k) :
    ((2 * δ : ℝ) - t * (k - 1) - c) * #S ≤ #(uniqueNeighbors G S) := by
  have := (isVertexExpander_of_card_common_le k hδ ht).le_card_uniqueNeighbors hc hS
  linarith

end Cslib.Bipartite
