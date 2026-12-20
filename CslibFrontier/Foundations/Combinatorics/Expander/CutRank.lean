/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Expander.SimpleGraph
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CutRank
import CslibFrontier.Foundations.Combinatorics.Expander.Mixing

/-!
# Spectral expansion and cut rank

The sharp mixing lemma gives Tanner's neighborhood estimate
[Hoory, Linial, and Wigderson, Theorem 4.15][HooryLinialWigderson2006]: for a simple regular
rotation map with normalized spectral expansion `μ`, a set of `s` vertices in an `n`-vertex graph
has at least `s * n / (s + μ² * (n - s))` neighbors. A row basis of the cut matrix covers every
exterior neighbor. Combining these facts gives, over every field,

`(1 - μ²) * s * (n - s) ≤ d * cutRank(S) * (s + μ² * (n - s))`.

Both statements are expressed without division. Thus the estimates include empty sets, and
the cut-rank statement does not require choosing an induced matching. More generally, on any
regular rotation map (allowing self-loops or parallel edges), `k` upper-triangular pivots whose
columns vanish on a residual subset `S ⊆ X` add `k` to the residual block rank before spectral
expansion is applied to `S` (`Cslib.RotationMap.card_mul_card_le_cutRank_sub_pivots_mul`).
This module does not construct a near-Ramanujan family.

## Main results

* `Cslib.RotationMap.card_mul_card_le_cutRank_sub_pivots_mul`: an original additive estimate
  on any regular rotation map that credits `k` triangular pivots before applying expansion to
  the residual rows `S ⊆ X`.
* `Cslib.RotationMap.IsSimple.card_mul_card_le_card_neighbors_mul`: Tanner's neighborhood
  estimate from the sharp mixing lemma.
* `Cslib.RotationMap.mul_card_mul_card_compl_le_cutRank_mul`: the resulting quantitative
  cut-rank estimate over every field, for any regular rotation map.
* `Cslib.RotationMap.card_le_fortyOne_mul_cutRank`: a degree-seven regular rotation map with
  normalized spectral expansion at most `7 / 10` has adjacency cut rank at least `n / 41`
  across every cut whose two sides have at least `n / 3` vertices.

## References

* [S. Hoory, N. Linial, A. Wigderson, *Expander graphs and their
  applications*][HooryLinialWigderson2006]
* [C. Lee, J. Lee, and S. Oum, *Rank-width of random graphs*][LeeLeeOum2012]
-/

public section

namespace Cslib.RotationMap

open Finset Matrix
open Cslib.ForMathlib.SimpleGraph (blockRank_add_pivots_le
  card_union_neighbors_le_card_add_blockRank_mul)
open scoped BigOperators

private theorem tanner_of_mixing {s t n d μ : ℝ} (hs : 0 < s) (ht : 0 ≤ t)
    (hn : 0 < n) (hsn : s ≤ n) (htn : t ≤ n) (hd : 0 < d)
    (hmix : |d * s - d * s * t / n| ≤
      μ * d * Real.sqrt (s * (n - s) * t * (n - t)) / n) :
    s * n ≤ t * (s + μ ^ 2 * (n - s)) := by
  by_cases htn' : t < n
  · have hns : 0 ≤ n - s := sub_nonneg.mpr hsn
    have hnt : 0 < n - t := sub_pos.mpr htn'
    have hpos : 0 < s * (n - t) := mul_pos hs hnt
    rw [show d * s - d * s * t / n = d * s * (n - t) / n by field_simp [ne_of_gt hn],
      abs_of_nonneg (by positivity)] at hmix
    have hbound : s * (n - t) ≤ μ * Real.sqrt (s * (n - s) * t * (n - t)) :=
      le_of_mul_le_mul_left
        (by convert (div_le_div_iff_of_pos_right hn).mp hmix using 1 <;> ring) hd
    have hsq := pow_le_pow_left₀ hpos.le hbound 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (show 0 ≤ s * (n - s) * t * (n - t) by positivity)] at hsq
    have hcancel : s * (n - t) ≤ μ ^ 2 * t * (n - s) :=
      le_of_mul_le_mul_left (by convert hsq using 1 <;> ring) hpos
    nlinarith only [hcancel]
  · rw [le_antisymm htn (le_of_not_gt htn')]
    nlinarith [mul_nonneg hn.le (mul_nonneg (sq_nonneg μ) (sub_nonneg.mpr hsn))]

variable {V D K : Type*} [Fintype V] [Fintype D] [Nonempty D] [DecidableEq V]

private theorem card_mul_card_le_card_mul_of_interedges (G : RotationMap V D)
    (S T : Finset V) (hinter : G.interedges S T = S ×ˢ univ) :
    (#S : ℝ) * Fintype.card V ≤
      #T * (#S + G.spectralExpansion ^ 2 * (Fintype.card V - #S)) := by
  by_cases hS : S = ∅
  · simp only [hS, card_empty, Nat.cast_zero, zero_mul, zero_add, sub_zero]
    positivity
  have hSne : S.Nonempty := ne_empty_iff_nonempty.mp hS
  have : Nonempty V := ⟨hSne.choose⟩
  have hmix := G.abs_card_interedges_sub_le S T
  simp only [hinter, card_product, card_univ, Nat.cast_mul, card_compl,
    Nat.cast_sub (card_le_univ S), Nat.cast_sub (card_le_univ T),
    mul_comm (#S : ℝ) (Fintype.card D : ℝ)] at hmix
  exact tanner_of_mixing (Nat.cast_pos.mpr (card_pos.mpr hSne)) (Nat.cast_nonneg _)
    (Nat.cast_pos.mpr Fintype.card_pos) (Nat.cast_le.mpr (card_le_univ S))
    (Nat.cast_le.mpr (card_le_univ T)) (Nat.cast_pos.mpr Fintype.card_pos) hmix

/-- Original hybrid bound. A sequence of `k` upper-triangular pivots `(r i, c i)` across a cut `X`
has an edge on its diagonal, no later edge in each pivot column, and no edge from any pivot column
to the residual row set `S ⊆ X`. Spectral expansion is applied only to `S`, charging all of `X`
for internal neighbors and self-loops while bounding exterior neighbors by the degree times the
remaining rank `cutRank X - k`. This holds over every field, for any regular rotation map
(including multigraphs with self-loops or parallel edges), and includes `S = ∅` and `k = 0`. -/
theorem card_mul_card_le_cutRank_sub_pivots_mul [Field K] (G : RotationMap V D)
    (S X : Finset V) (hSX : S ⊆ X) {k : ℕ} (r c : Fin k → V)
    (hr : ∀ i, r i ∈ X) (hc : ∀ i, c i ∉ X)
    (hp : ∀ i, G.toSimpleGraph.Adj (r i) (c i))
    (ht : ∀ i j, j < i → ¬ G.toSimpleGraph.Adj (r i) (c j))
    (hz : ∀ v ∈ S, ∀ j, ¬ G.toSimpleGraph.Adj v (c j)) :
    k ≤ (G.toSimpleGraph.adjMatrix K).cutRank (↑X : Set V) ∧
      (#S : ℝ) * Fintype.card V ≤
        (#X + (((G.toSimpleGraph.adjMatrix K).cutRank (↑X : Set V) : ℝ) - k) * Fintype.card D) *
          (#S + G.spectralExpansion ^ 2 * (Fintype.card V - #S)) := by
  have hrk : (G.toSimpleGraph.adjMatrix K).blockRank (↑S : Set V) (↑X : Set V)ᶜ + k ≤
      (G.toSimpleGraph.adjMatrix K).cutRank (↑X : Set V) :=
    blockRank_add_pivots_le (K := K) G.toSimpleGraph (↑S : Set V) (↑X : Set V) (↑X : Set V)ᶜ
      (coe_subset.mpr hSX) r c hr hc hp ht hz
  have hk : k ≤ (G.toSimpleGraph.adjMatrix K).cutRank (↑X : Set V) :=
    (Nat.le_add_left _ _).trans hrk
  let T := X ∪ S.biUnion (fun v ↦ G.toSimpleGraph.neighborFinset v)
  have hinter : G.interedges S T = S ×ˢ univ := by
    ext ⟨v, i⟩
    simp only [mem_interedges, mem_product, mem_univ, and_true]
    refine ⟨And.left, fun hv ↦ ⟨hv, ?_⟩⟩
    by_cases hloop : G.neighbor v i = v
    · exact mem_union_left _ (hloop.symm ▸ hSX hv)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨v, hv,
        (G.toSimpleGraph.mem_neighborFinset _ _).mpr
          (G.toSimpleGraph_adj.mpr ⟨Ne.symm hloop, i, rfl⟩)⟩)
  have hdeg : ∀ v ∈ S, G.toSimpleGraph.degree v ≤ Fintype.card D := fun v _ ↦ by
    have hsub : G.toSimpleGraph.neighborFinset v ⊆ univ.image (G.neighbor v) := fun w hw ↦ by
      obtain ⟨_, i, hi⟩ := G.toSimpleGraph_adj.mp ((G.toSimpleGraph.mem_neighborFinset _ _).mp hw)
      exact mem_image.mpr ⟨i, mem_univ i, hi⟩
    calc
      G.toSimpleGraph.degree v = #(G.toSimpleGraph.neighborFinset v) :=
        (G.toSimpleGraph.card_neighborFinset_eq_degree v).symm
      _ ≤ #(univ.image (G.neighbor v)) := card_le_card hsub
      _ ≤ #univ := card_image_le
      _ = Fintype.card D := card_univ
  have hcover := card_union_neighbors_le_card_add_blockRank_mul (K := K) G.toSimpleGraph S X
    (Fintype.card D) hdeg
  refine ⟨hk, (card_mul_card_le_card_mul_of_interedges G S T hinter).trans ?_⟩
  apply mul_le_mul_of_nonneg_right _ (add_nonneg (Nat.cast_nonneg _)
    (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr (card_le_univ S)))))
  rw [← Nat.cast_sub hk]
  exact_mod_cast hcover.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.le_sub_of_add_le hrk)) _)

/-- **Tanner's neighborhood estimate**, in division-free form
[Hoory, Linial, and Wigderson, Theorem 4.15][HooryLinialWigderson2006]. The normalized spectral
bound controls the full neighborhood of every vertex set, including neighbors inside the set. -/
theorem IsSimple.card_mul_card_le_card_neighbors_mul {G : RotationMap V D} (hG : G.IsSimple)
    (S : Finset V) :
    (#S : ℝ) * Fintype.card V ≤
      #(S.biUnion (fun v ↦ G.toSimpleGraph.neighborFinset v)) *
        (#S + G.spectralExpansion ^ 2 * (Fintype.card V - #S)) := by
  refine card_mul_card_le_card_mul_of_interedges G S _ ?_
  ext p
  simp only [mem_interedges, mem_product, mem_univ, and_true]
  exact ⟨And.left, fun hp ↦ ⟨hp, mem_biUnion.mpr ⟨p.1, hp,
    (G.toSimpleGraph.mem_neighborFinset _ _).mpr (hG.toSimpleGraph_adj_iff.mpr ⟨p.2, rfl⟩)⟩⟩⟩

/-- Spectral neighborhood expansion gives a cut-rank lower bound over every field, for any
regular rotation map (allowing self-loops or parallel edges). Writing `s = |S|`, `n = |V|`,
`d = |D|`, and `μ = G.spectralExpansion`, this is
`(1 - μ²) s (n - s) ≤ d * cutRank(S) * (s + μ² (n - s))`. -/
theorem mul_card_mul_card_compl_le_cutRank_mul [Field K] (G : RotationMap V D)
    (S : Finset V) :
    (1 - G.spectralExpansion ^ 2) * (#S : ℝ) * (Fintype.card V - #S) ≤
      Fintype.card D * ((G.toSimpleGraph.adjMatrix K).cutRank (↑S : Set V) : ℝ) *
        (#S + G.spectralExpansion ^ 2 * (Fintype.card V - #S)) := by
  have h := (G.card_mul_card_le_cutRank_sub_pivots_mul (K := K) S S Subset.rfl
    Fin.elim0 Fin.elim0 (fun i ↦ i.elim0) (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    (fun i ↦ i.elim0) (fun _ _ i ↦ i.elim0)).2
  linarith [h, show
    (1 - G.spectralExpansion ^ 2) * (#S : ℝ) * (Fintype.card V - #S) -
      Fintype.card D * ((G.toSimpleGraph.adjMatrix K).cutRank (↑S : Set V) : ℝ) *
        (#S + G.spectralExpansion ^ 2 * (Fintype.card V - #S)) =
    (#S : ℝ) * Fintype.card V -
      (#S + (((G.toSimpleGraph.adjMatrix K).cutRank (↑S : Set V) : ℝ) - (0 : ℕ)) *
        Fintype.card D) * (#S + G.spectralExpansion ^ 2 * (Fintype.card V - #S)) by ring]

private theorem balanced_cut_rank_bound {n s r : ℝ} (hn : 0 ≤ n) (hr : 0 ≤ r)
    (hlo : n ≤ 3 * s) (hhi : 2 * s ≤ n)
    (hbound : (51 / 100 : ℝ) * s * (n - s) ≤
      7 * r * (s + (49 / 100 : ℝ) * (n - s))) : n ≤ 41 * r := by
  rcases hn.eq_or_lt with rfl | hnpos
  · positivity
  have hns : 0 ≤ n - s := by linarith
  have hden : 0 < 7 * (s + (49 / 100 : ℝ) * (n - s)) := by
    have : 0 < s := by linarith
    positivity
  have hpoly : n * (7 * (s + (49 / 100 : ℝ) * (n - s))) ≤
      41 * ((51 / 100 : ℝ) * s * (n - s)) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hlo) (sub_nonneg.mpr hhi),
      mul_nonneg hn (sub_nonneg.mpr hhi), sq_nonneg n]
  refine le_of_mul_le_mul_left ?_ hden
  convert hpoly.trans (mul_le_mul_of_nonneg_left hbound (by norm_num : (0 : ℝ) ≤ 41))
    using 1 <;> ring

omit [Nonempty D] in
/-- Every balanced cut of a degree-seven regular rotation map with normalized spectral expansion
at most `7 / 10` has adjacency cut rank at least `n / 41`, over every field. Both sides of the cut
must contain at least `n / 3` vertices. The theorem assumes the rotation map and its spectral
certificate; it does not assert the existence or explicit construction of such a graph. -/
theorem card_le_fortyOne_mul_cutRank [Field K] (G : RotationMap V D)
    (hD : Fintype.card D = 7) (hμ : G.spectralExpansion ≤ 7 / 10) (S : Finset V)
    (hlo : Fintype.card V ≤ 3 * #S) (hhi : 3 * #S ≤ 2 * Fintype.card V) :
    Fintype.card V ≤ 41 * (G.toSimpleGraph.adjMatrix K).cutRank (↑S : Set V) := by
  have : Nonempty D := Fintype.card_pos_iff.mp (by omega)
  have hσ : G.spectralExpansion ^ 2 ≤ (49 / 100 : ℝ) := calc
    G.spectralExpansion ^ 2 ≤ (7 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ G.spectralExpansion_nonneg hμ 2
    _ = 49 / 100 := by norm_num
  have hsmall (T : Finset V) (hTlo : Fintype.card V ≤ 3 * #T)
      (hThi : 2 * #T ≤ Fintype.card V) :
      Fintype.card V ≤ 41 * (G.toSimpleGraph.adjMatrix K).cutRank (↑T : Set V) := by
    have hbase := G.mul_card_mul_card_compl_le_cutRank_mul (K := K) T
    simp only [hD, Nat.cast_ofNat] at hbase
    have hns : (0 : ℝ) ≤ Fintype.card V - #T :=
      sub_nonneg.mpr (Nat.cast_le.mpr (card_le_univ T))
    have hleft : (51 / 100 : ℝ) * (#T : ℝ) * (Fintype.card V - #T) ≤
        (1 - G.spectralExpansion ^ 2) * (#T : ℝ) * (Fintype.card V - #T) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) hns
    have hright : 7 * ((G.toSimpleGraph.adjMatrix K).cutRank (↑T : Set V) : ℝ) *
        (#T + G.spectralExpansion ^ 2 * (Fintype.card V - #T)) ≤
      7 * ((G.toSimpleGraph.adjMatrix K).cutRank (↑T : Set V) : ℝ) *
        (#T + (49 / 100 : ℝ) * (Fintype.card V - #T)) := by gcongr
    exact_mod_cast balanced_cut_rank_bound (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (by exact_mod_cast hTlo) (by exact_mod_cast hThi) (hleft.trans (hbase.trans hright))
  by_cases hhalf : 2 * #S ≤ Fintype.card V
  · exact hsmall S hlo hhalf
  · have hc := card_compl_add_card S
    have h := hsmall Sᶜ (by omega) (by omega)
    rwa [coe_compl, (G.toSimpleGraph.isSymm_adjMatrix (α := K)).cutRank_compl] at h

end Cslib.RotationMap
