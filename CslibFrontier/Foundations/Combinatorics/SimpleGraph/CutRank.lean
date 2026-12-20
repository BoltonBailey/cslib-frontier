/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRank
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import CslibFrontier.Foundations.LinearAlgebra.Matrix.Rank
import CslibFrontier.Foundations.LinearAlgebra.Matrix.RankSupport

/-!
# Cut rank from exterior neighbors

For a vertex set `S` of a finite simple graph, every vertex outside `S` adjacent to `S` gives a
nonzero column of the adjacency matrix across the cut. If the vertices in `S` have degree at
most `d`, the matrix support bound gives

`|{v ∉ S | ∃ u ∈ S, G.Adj u v}| ≤ cutRank(S) * d`.

This holds over every field, including characteristic two. In particular, a neighborhood
expansion estimate gives a cut-rank lower bound without extracting an induced matching.
The result is a finite graph consequence of the sparse-matrix argument in
[C. Lee, J. Lee, and S. Oum, *Rank-width of random graphs*][LeeLeeOum2012], Lemma 4.3.

## Main results

* `Cslib.ForMathlib.SimpleGraph.ncard_externalNeighbors_le_cutRank_mul`: exterior neighbors bound
  cut rank from below when degrees on the row side are bounded.
* `Cslib.ForMathlib.SimpleGraph.card_union_neighbors_le_card_add_blockRank_mul`: combining an
  arbitrary excluded set `X` with the neighborhood of `S` charges at most `|X|` plus the
  `S × Xᶜ` block rank times the degree bound.
* `Cslib.ForMathlib.SimpleGraph.card_neighbors_le_card_add_cutRank_mul`: the full neighborhood is
  bounded by the size of the set plus its cut rank times the degree bound.
* `Cslib.ForMathlib.SimpleGraph.blockRank_add_pivots_le`: `k` upper-triangular pivots in `X × Y`
  whose columns vanish on `S ⊆ X` add `k` to the residual block rank `blockRank S Y` inside
  `blockRank X Y`.

## References

* [C. Lee, J. Lee, and S. Oum, *Rank-width of random graphs*][LeeLeeOum2012]
-/

public section

open SimpleGraph Finset Matrix

namespace Cslib.ForMathlib.SimpleGraph

variable {V K : Type*} [Field K] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A sequence of `k` upper-triangular pivots `(r i, c i)` in `X × Y` whose columns vanish on
`S ⊆ X` contributes `k` to the block rank of `X × Y` on top of the residual block `S × Y`. -/
theorem blockRank_add_pivots_le [Finite V] (S X Y : Set V) (hSX : S ⊆ X)
    {k : ℕ} (r c : Fin k → V) (hr : ∀ i, r i ∈ X) (hc : ∀ i, c i ∈ Y)
    (hp : ∀ i, G.Adj (r i) (c i))
    (ht : ∀ i j, j < i → ¬ G.Adj (r i) (c j))
    (hz : ∀ v ∈ S, ∀ j, ¬ G.Adj v (c j)) :
    (G.adjMatrix K).blockRank S Y + k ≤ (G.adjMatrix K).blockRank X Y := by
  classical
  let M : Matrix X Y K := (G.adjMatrix K).submatrix Subtype.val Subtype.val
  let U : Set ↥X := {v | v.val ∈ S}
  let r' : Fin k → ↥X := fun i ↦ ⟨r i, hr i⟩
  let c' : Fin k → ↥Y := fun i ↦ ⟨c i, hc i⟩
  let B : Set ↥Y := Set.range c'
  have hzero : ∀ x ∈ U, ∀ y ∈ B, M x y = 0 := by
    rintro x hx _ ⟨i, rfl⟩
    simp only [M, submatrix_apply, adjMatrix_apply, c', hz x.val hx i, ite_false]
  have htri : (M.submatrix r' c').IsUpperTriangular := fun i j hij ↦ by
    simp only [M, submatrix_apply, adjMatrix_apply, r', c', ht i j hij, ite_false]
  have hdet : (M.submatrix r' c').det ≠ 0 := by
    rw [det_of_isUpperTriangular htri]
    simpa only [M, submatrix_apply, adjMatrix_apply, r', c', hp, ite_true,
      Finset.prod_const_one] using (one_ne_zero : (1 : K) ≠ 0)
  have hrank : (M.submatrix r' c').rank = k := by
    rw [rank_of_det_ne_zero hdet, Fintype.card_fin]
  rw [blockRank_eq_rank, blockRank_eq_rank]
  refine le_trans (Nat.add_le_add ?_ ?_) (M.rank_submatrix_add_le_of_eq_zero U B hzero)
  · exact rank_submatrix_le (M.submatrix (Subtype.val : U → ↥X) id)
      (fun v : ↥S ↦ (⟨⟨v, hSX v.property⟩, v.property⟩ : U)) id
  · rw [← hrank]
    exact rank_submatrix_le (M.submatrix id (Subtype.val : B → ↥Y)) r'
      (fun i ↦ (⟨c' i, Set.mem_range_self i⟩ : B))

variable [Fintype V]

/-- Neighbors of `S` inside a target set `T` give nonzero columns of the `S × T` adjacency
block, so bounded degrees in `S` bound their count by `blockRank S T * d`. -/
private theorem ncard_neighbors_mem_le_blockRank_mul (S T : Set V) (d : ℕ)
    (hdegree : ∀ v ∈ S, G.degree v ≤ d) :
    ({v | v ∈ T ∧ ∃ u ∈ S, G.Adj u v} : Set V).ncard ≤
      (G.adjMatrix K).blockRank S T * d := by
  classical
  let B : Matrix S T K := (G.adjMatrix K).submatrix Subtype.val Subtype.val
  have hrow (i : S) : #{j : T | B i j ≠ 0} ≤ d := by
    have hsub : (Finset.image Subtype.val {j : T | B i j ≠ 0}) ⊆ G.neighborFinset i := by
      intro v hv
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
      apply (G.mem_neighborFinset _ _).mpr
      simpa [B, adjMatrix_apply] using (mem_filter.mp hj).2
    calc
      #{j : T | B i j ≠ 0} = #(Finset.image Subtype.val {j : T | B i j ≠ 0}) :=
        (card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ #(G.neighborFinset i) := card_le_card hsub
      _ ≤ d := hdegree i i.property
  have hcols : #{j : T | ∃ i : S, B i j ≠ 0} =
      #{v : V | v ∈ T ∧ ∃ u ∈ S, G.Adj u v} := by
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr ((Equiv.subtypeSubtypeEquivSubtypeExists
      (fun v => v ∈ T) (fun j => ∃ i : S, B i j ≠ 0)).trans
      (Equiv.subtypeEquivRight fun v => ?_))
    simp only [B, Matrix.submatrix_apply, adjMatrix_apply, ne_eq, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not, Subtype.exists, exists_prop]
  have h := Cslib.ForMathlib.Matrix.card_nonzero_columns_le_rank_mul B d hrow
  rw [hcols, show B.rank = (G.adjMatrix K).blockRank S T from
    ((G.adjMatrix K).blockRank_eq_rank S T).symm] at h
  simpa only [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred] using h

/-- Exterior neighbors of `S` give nonzero columns of the cut matrix. If the degrees in `S`
are at most `d`, their number is at most the cut rank times `d`, over every field. -/
theorem ncard_externalNeighbors_le_cutRank_mul (S : Set V) (d : ℕ)
    (hdegree : ∀ v ∈ S, G.degree v ≤ d) :
    ({v | v ∉ S ∧ ∃ u ∈ S, G.Adj u v} : Set V).ncard ≤
      (G.adjMatrix K).cutRank S * d :=
  ncard_neighbors_mem_le_blockRank_mul (K := K) G S Sᶜ d hdegree

/-- Charging all vertices of `X` and a row basis for the block `S × Xᶜ` bounds the union of `X`
with the neighborhood of `S`. -/
theorem card_union_neighbors_le_card_add_blockRank_mul [DecidableEq V] (S X : Finset V) (d : ℕ)
    (hdegree : ∀ v ∈ S, G.degree v ≤ d) :
    #(X ∪ S.biUnion (fun v ↦ G.neighborFinset v)) ≤
      #X + (G.adjMatrix K).blockRank (↑S : Set V) (↑X : Set V)ᶜ * d := by
  classical
  have hext : ({v | v ∈ (↑X : Set V)ᶜ ∧ ∃ u ∈ (↑S : Set V), G.Adj u v} : Set V).toFinset =
      S.biUnion (fun v ↦ G.neighborFinset v) \ X := by
    ext v
    simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Set.mem_compl_iff, mem_coe, mem_sdiff,
      mem_biUnion, mem_neighborFinset]
    tauto
  have h := ncard_neighbors_mem_le_blockRank_mul (K := K) G
    (↑S : Set V) (↑X : Set V)ᶜ d hdegree
  rw [Set.ncard_eq_toFinset_card', hext] at h
  have hc : #(X ∪ S.biUnion (fun v ↦ G.neighborFinset v)) ≤
      #X + #(S.biUnion (fun v ↦ G.neighborFinset v) \ X) := by
    rw [← union_sdiff_self_eq_union]
    exact card_union_le X _
  omega

/-- The full neighborhood of `S` consists of at most `|S|` internal vertices and the exterior
neighbors controlled by its cut rank. -/
theorem card_neighbors_le_card_add_cutRank_mul [DecidableEq V] (S : Finset V) (d : ℕ)
    (hdegree : ∀ v ∈ S, G.degree v ≤ d) :
    #(S.biUnion (fun v ↦ G.neighborFinset v)) ≤ #S + (G.adjMatrix K).cutRank (↑S : Set V) * d :=
  (card_le_card subset_union_right).trans
    (card_union_neighbors_le_card_add_blockRank_mul (K := K) G S S d hdegree)

end Cslib.ForMathlib.SimpleGraph
