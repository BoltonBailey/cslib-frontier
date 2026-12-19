/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Foundations.Data.Fin.CardFilter
import CslibFrontier.Tactic.PolyTime

/-!
# Shared Bipartite Vertex-Cover Gadget for Influence Maximization Reductions

Internal helpers shared by the Independent Cascade reduction (`IndependentCascade.lean`) and the
sharp-threshold amplifier gap reduction (`GapInapprox.lean`):

* `Cslib.Complexity.InfluenceMaximization.Internal.card_filter_ge_fin`: cardinality of the tail
  `{v : Fin (a + b) | a ≤ v.val}`.
* `Cslib.Complexity.InfluenceMaximization.Internal.bipartiteEdgesUW`: directed bipartite edges
  connecting `G.distinctVertices` to `VertexCover.properEdges G`, together with membership,
  endpoint bounds, and polynomial-time computability.
* `Cslib.Complexity.InfluenceMaximization.Internal.coverSeedFinset`: embedding of a declared vertex
  cover into the first `|G.distinctVertices|` nodes of `Fin n`, with cardinality and coverage
  lemmas.
-/

public section

namespace Cslib.Complexity.InfluenceMaximization.Internal

open Turing.MultiTapeTM ComputableInPolyTime

/-- The elements of `Fin n` with index at least `a` have cardinality `b` when `n = a + b`. -/
theorem card_filter_ge_fin (n a b : ℕ) (h : n = a + b) :
    (Finset.univ.filter fun v : Fin n => a ≤ v.val).card = b := by
  simpa only [h, Nat.add_sub_cancel_left] using (Cslib.ForMathlib.Fin.card_filter_le_val (n := n) a)

/-- Bipartite directed edges `(idxOf a, m_V + j)` and `(idxOf b, m_V + j)` connecting the
distinct vertices of `G` to its proper edges. -/
@[expose] def bipartiteEdgesUW (G : Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let mV := vs.length
  (VertexCover.properEdges G).zipIdx.flatMap fun ((a, b), j) =>
    [(vs.idxOf a, mV + j), (vs.idxOf b, mV + j)]

/-- `bipartiteEdgesUW` is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_bipartiteEdgesUW :
    ComputableInPolyTime bipartiteEdgesUW encGraph encEdgeList := by
  unfold bipartiteEdgesUW
  polytime

/-- The first endpoint of a proper edge of `G` lies in `G.distinctVertices`. -/
theorem properEdge_fst_mem {G : Graph} {j : ℕ}
    (hj : j < (VertexCover.properEdges G).length) :
    (VertexCover.properEdges G)[j].1 ∈ G.distinctVertices :=
  Graph.mem_distinctVertices.2 (VertexCover.mem_properEdges.1 (List.getElem_mem hj)).2.1

/-- The second endpoint of a proper edge of `G` lies in `G.distinctVertices`. -/
theorem properEdge_snd_mem {G : Graph} {j : ℕ}
    (hj : j < (VertexCover.properEdges G).length) :
    (VertexCover.properEdges G)[j].2 ∈ G.distinctVertices :=
  Graph.mem_distinctVertices.2 (VertexCover.mem_properEdges.1 (List.getElem_mem hj)).2.2.1

/-- The index in `G.distinctVertices` of the first endpoint of a proper edge is in bounds. -/
theorem idxOf_properEdge_fst_lt {G : Graph} {j : ℕ}
    (hj : j < (VertexCover.properEdges G).length) :
    G.distinctVertices.idxOf (VertexCover.properEdges G)[j].1 < G.distinctVertices.length :=
  List.idxOf_lt_length_of_mem (properEdge_fst_mem hj)

/-- The index in `G.distinctVertices` of the second endpoint of a proper edge is in bounds. -/
theorem idxOf_properEdge_snd_lt {G : Graph} {j : ℕ}
    (hj : j < (VertexCover.properEdges G).length) :
    G.distinctVertices.idxOf (VertexCover.properEdges G)[j].2 < G.distinctVertices.length :=
  List.idxOf_lt_length_of_mem (properEdge_snd_mem hj)

/-- Membership characterization for `bipartiteEdgesUW`. -/
theorem mem_bipartiteEdgesUW_iff (G : Graph) (u v : ℕ) :
    (u, v) ∈ bipartiteEdgesUW G ↔
      ∃ j : Fin (VertexCover.properEdges G).length,
        v = G.distinctVertices.length + j.val ∧
        (u = G.distinctVertices.idxOf (VertexCover.properEdges G)[j].1 ∨
          u = G.distinctVertices.idxOf (VertexCover.properEdges G)[j].2) := by
  simp only [bipartiteEdgesUW, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨⟨⟨a, b⟩, j⟩, hmem, h⟩
    obtain ⟨hj, hget⟩ := List.mem_zipIdx' hmem
    rcases h with heq | heq
    · simp only [Prod.mk.injEq] at heq
      exact ⟨⟨j, hj⟩, heq.2,
        Or.inl (by rw [Fin.getElem_fin, ← congrArg Prod.fst hget]; exact heq.1)⟩
    · simp only [Prod.mk.injEq] at heq
      exact ⟨⟨j, hj⟩, heq.2,
        Or.inr (by rw [Fin.getElem_fin, ← congrArg Prod.snd hget]; exact heq.1)⟩
  · rintro ⟨j, hv, hu⟩
    refine ⟨((VertexCover.properEdges G)[j], j.val),
      List.mem_iff_getElem.2 ⟨j.val, by simp [j.isLt], by simp⟩, ?_⟩
    simpa [Prod.mk.injEq, hv] using hu

/-- Every edge `(u, v)` in `bipartiteEdgesUW G` goes from `[0, m_V)` to `[m_V, m_V + m_E)`. -/
theorem bipartiteEdgesUW_bounds {G : Graph} {u v : ℕ}
    (h : (u, v) ∈ bipartiteEdgesUW G) :
    u < G.distinctVertices.length ∧ G.distinctVertices.length ≤ v ∧
      v < G.distinctVertices.length + (VertexCover.properEdges G).length := by
  obtain ⟨j, rfl, hu⟩ := (mem_bipartiteEdgesUW_iff G u v).1 h
  exact ⟨hu.elim (· ▸ idxOf_properEdge_fst_lt j.isLt) (· ▸ idxOf_properEdge_snd_lt j.isLt),
    Nat.le_add_right _ _, Nat.add_lt_add_left j.isLt _⟩

/-- Embed a declared vertex subset `C` of `G` into the first `|G.distinctVertices|` nodes of
`Fin n`. -/
@[expose] def coverSeedFinset (G : Graph) (C : Finset ℕ) (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n =>
    ∃ hi : i.val < G.distinctVertices.length, G.distinctVertices[i.val]'hi ∈ C

/-- Embedding a declared vertex set `C` via `coverSeedFinset` preserves cardinality. -/
theorem card_coverSeedFinset {G : Graph} {C : Finset ℕ} {n : ℕ}
    (hn : G.distinctVertices.length ≤ n) (hCV : ∀ v ∈ C, v ∈ G.vertices) :
    (coverSeedFinset G C n).card = C.card := by
  refine Finset.card_bij
    (fun i hi => G.distinctVertices[i.val]'(Finset.mem_filter.1 hi).2.choose)
    (fun i hi => (Finset.mem_filter.1 hi).2.choose_spec)
    (fun _ _ _ _ heq => Fin.ext <|
      (List.Nodup.getElem_inj_iff (Graph.nodup_distinctVertices G)).1 heq)
    fun v hvC => ?_
  have hlt : G.distinctVertices.idxOf v < G.distinctVertices.length :=
    List.idxOf_lt_length_of_mem (Graph.mem_distinctVertices.2 (hCV v hvC))
  refine ⟨⟨G.distinctVertices.idxOf v, lt_of_lt_of_le hlt hn⟩,
    Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt, by simpa [List.getElem_idxOf hlt] using hvC⟩,
    by simp [List.getElem_idxOf hlt]⟩

private theorem idxOf_mem_coverSeedFinset {G : Graph} {C : Finset ℕ} {n : ℕ}
    {v : ℕ} (hv : v ∈ G.distinctVertices) (hvC : v ∈ C)
    (hlt : G.distinctVertices.idxOf v < n) :
    (⟨G.distinctVertices.idxOf v, hlt⟩ : Fin n) ∈ coverSeedFinset G C n := by
  have hidx := List.idxOf_lt_length_of_mem hv
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hidx,
    by simpa [List.getElem_idxOf hidx] using hvC⟩

/-- If `C` covers every proper edge of `G`, then for each proper edge `j` some endpoint index lies
in `coverSeedFinset G C n`. -/
theorem exists_mem_coverSeedFinset_of_covers {G : Graph} {C : Finset ℕ} {n : ℕ}
    (hn : G.distinctVertices.length ≤ n)
    (hcov : ∀ e ∈ VertexCover.properEdges G, e.1 ∈ C ∨ e.2 ∈ C)
    (j : Fin (VertexCover.properEdges G).length) :
    ∃ u ∈ coverSeedFinset G C n,
      u.val = G.distinctVertices.idxOf (VertexCover.properEdges G)[j].1 ∨
        u.val = G.distinctVertices.idxOf (VertexCover.properEdges G)[j].2 := by
  rcases hcov _ (List.getElem_mem j.isLt) with ha | hb
  · exact ⟨⟨_, lt_of_lt_of_le (idxOf_properEdge_fst_lt j.isLt) hn⟩,
      idxOf_mem_coverSeedFinset (properEdge_fst_mem j.isLt) ha _, Or.inl rfl⟩
  · exact ⟨⟨_, lt_of_lt_of_le (idxOf_properEdge_snd_lt j.isLt) hn⟩,
      idxOf_mem_coverSeedFinset (properEdge_snd_mem j.isLt) hb _, Or.inr rfl⟩

end Cslib.Complexity.InfluenceMaximization.Internal
