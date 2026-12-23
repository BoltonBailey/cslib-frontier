/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.Boolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.DualBoolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExpansionReduction
public import CslibFrontier.Logics.Propositional.OrderingPrinciple.Graph
import CslibFrontier.Foundations.Combinatorics.Expander.CommonNeighbors
import CslibFrontier.Foundations.Combinatorics.Hypercube
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ClauseCube
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.DualEncoding
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRProjection
import CslibFrontier.Tactic.LinarithCast

/-!
# Polynomial calculus degree lower bound for the graph ordering principle

[Mikša and Nordström, Theorem 5.3][MiksaNordstrom2024] (the degree lower bound of Galesi and Lauria
[GalesiLauria2010] in the form of the method of Section 4): if `G` is an undirected graph on `n`
vertices in which every set of at most `s` vertices has at least `c` boundary vertices per vertex
(`vertexBoundary`: the vertices outside the set with exactly one neighbour in it), then every
polynomial calculus refutation of the graph ordering principle `GOP(G)`
(`Cslib.Logic.PL.CNF.graphOrdering`) has degree about `c s / 4`.

## Proof

Following the source, the variable `x_{u,v}` ("`u < v`") lies in the two right clusters `V_u` and
`V_v` of the vertices `u` and `v`, so the clusters overlap twice
(`Cslib.Logic.PL.PC.ClusteredAxioms`, `ExpansionReduction.lean`, with `ℓ = 2`). The left cluster of
a vertex `v` is its non-minimality axiom `⋁_{u ∈ N(v)} x_{u,v}`, whose variables lie in the
clusters of `v` and its neighbours; the transitivity, asymmetry and totality axioms are the
background. Making a neighbour of `v` the minimal vertex, or `v` itself the maximal one, satisfies
the axiom of `v` and satisfies or does not touch every background axiom, so the representation is
respectful. The expansion operator of `ExpansionReduction.lean` then shows that the non-minimality
axioms have no refutation of low degree modulo the background; a polynomial calculus refutation of
`GOP(G)` is one of these.

## Main results

* `Cslib.Logic.PL.PC.graphOrderingCluster`: the clustered representation of `GOP(G)`, with its
  compatibility (`graphOrderingCluster_isCompatible`), respectfulness
  (`graphOrderingCluster_isRespectful`) and boundary expansion
  (`graphOrderingCluster_isBoundaryExpander`).
* `Cslib.Logic.PL.PC.not_refutableInDegree_graphOrdering_dual`: no polynomial calculus refutation
  of degree at most `K` when `2 (K + 1) ≤ c s / 2`, for the clauses in the encoding of the source
  (`toDualBoolPolys`, `1` means false; Theorem 5.3), and
  `Cslib.Logic.PL.PC.le_of_refutableInDegree_graphOrdering_dual`, the same as a lower bound on the
  degree of a refutation.
* `Cslib.Logic.PL.PC.not_refutableInDegree_graphOrdering` and
  `Cslib.Logic.PL.PC.le_of_refutableInDegree_graphOrdering`: the same for `toBoolPolys` (`1` means
  true), from which the statements above follow by `refutableInDegree_toDualBoolPolys_iff`, and
  their polynomial calculus resolution forms (`_pcr`).

## Implementation notes

* **One degree weaker than the source.** The source's bound is `> c s / 4`, that is, degree
  `≥ ⌊c s / 4⌋ + 1`; this one is `≥ ⌊c s / 4⌋`. It is the gap of
  `Cslib.Logic.PL.PC.ClusteredAxioms.one_notMem_cubeDerivableModulo` for overlap `2`; see the
  implementation notes of `ExpansionReduction.lean`.
* **Encoding.** The source translates clauses by its equation (2.2), in which `1` means false
  (`CNF.toDualBoolPolys`); the `_dual` statements are in that encoding and are the registered
  headlines. The statements for `CNF.toBoolPolys` (`1` means true) are the ones the `_dual`
  statements are derived from (they are registered as corollaries). The degree is the same in
  both, since `X v ↦ 1 - X v` exchanges the two systems and preserves degrees
  (`refutableInDegree_toDualBoolPolys_iff`).
* **The proof system.** The theorems are about the formal system of Definition 2.2 of the source
  (`PC.IsProof`: inputs, linear combinations, multiplication by a variable, with the Boolean axioms
  among the inputs, and degree the largest total degree of a line). From p. 37:8 the source works
  with multilinear polynomials, where degree is measured after multilinearizing. A multilinear
  refutation of degree `d` is a formal one of degree at most `d + 1`, so the two measures differ by
  at most one, and the bound here is about the formal system. The cube argument
  (`one_notMem_cubeDerivableModulo`) is carried out with functions on the cube, where degree is that
  of the multilinearization.
* **PCR.** The source covers PCR (twin variables) without a separate statement: it remarks on
  p. 37:7 that the degree of refuting a CNF formula is the same in PC and in PCR, so `Deg` of
  Theorem 5.3 applies to both. The separate `_pcr` statements are this library's.
* The source requires boundary expansion of `G` only in the form stated here; Galesi and Lauria
  assume the weaker vertex expansion `|N(J) \ J| ≥ c |J|` (as the source remarks), which this
  formalization does not cover. The source states the theorem for non-bipartite graphs; the
  statements here hold for every graph, bipartite ones included.
* The vertex `v` itself is a neighbour of its own axiom (its axiom mentions the cluster `V_v`); the
  source remarks that this particular neighbour does not contribute (p. 37:36). Respectfulness for
  it needs a neighbour of `v`, which boundary expansion of `{v}` provides.
* The background contains the asymmetry and totality clauses of `i < j` and the transitivity
  clauses of pairwise distinct triples; none of them mentions a variable `(i, i)`, which the source
  does not have (its variables are indexed by `u ≠ v`) and which occurs in no clause here.

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 5, Theorem 5.3
* [N. Galesi, M. Lauria, *Optimality of size-degree tradeoffs for polynomial
  calculus*][GalesiLauria2010]
-/

public section

namespace Cslib.Logic.PL.PC

open Finset Cslib.BitString Cslib.Bipartite Cslib.Logic.PL.CNF Cslib.Logic.PL.Algebraic

variable {n : ℕ} {𝕜 : Type*}

/-- The **boundary** `∂(J)` of a set `J` of vertices of `G`: the vertices outside `J` with exactly
one neighbour in `J` [Mikša and Nordström, Definition 5.2][MiksaNordstrom2024]. -/
@[expose] def vertexBoundary (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (J : Finset (Fin n)) : Finset (Fin n) :=
  uniqueNeighbors G.Adj J \ J

section Cluster

variable [CommRing 𝕜] (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The clustered representation of the graph ordering principle `GOP(G)`
[Mikša and Nordström, Theorem 5.3][MiksaNordstrom2024]. The left cluster of a vertex `v` is its
non-minimality axiom; the background is the asymmetry, totality and transitivity axioms; the
variable `x_{u,v}` lies in the clusters of `u` and `v`. The neighbours of the axiom of `v` are the
clusters of `v` and of its neighbours. Axioms are functions on the cube. -/
@[expose] noncomputable def graphOrderingCluster (𝕜 : Type*) [CommRing 𝕜] :
    ClusteredAxioms 𝕜 (Fin n × Fin n) (Fin n) (Fin n) where
  axioms v := {evalCubeHom _ 𝕜 ((graphOrderingNoMinClause G v).toBoolPoly 𝕜)}
  background :=
    {f | ∃ i j, i < j ∧ f = evalCubeHom _ 𝕜 ((orderingAsymClause i j).toBoolPoly 𝕜)} ∪
    {f | ∃ i j, i < j ∧ f = evalCubeHom _ 𝕜 ((orderingTotalClause i j).toBoolPoly 𝕜)} ∪
    {f | ∃ i j k, i ≠ j ∧ j ≠ k ∧ i ≠ k ∧
      f = evalCubeHom _ 𝕜 ((orderingTransClause i j k).toBoolPoly 𝕜)}
  clusters p := {p.1, p.2}
  nbrs v := insert v (univ.filter (G.Adj v))

variable {G}

@[simp] theorem mem_nbrs_graphOrderingCluster (u v : Fin n) :
    v ∈ (graphOrderingCluster G 𝕜).nbrs u ↔ v = u ∨ G.Adj u v := by
  simp [graphOrderingCluster]

@[simp] theorem mem_vars_graphOrderingCluster (v : Fin n) (p : Fin n × Fin n) :
    p ∈ (graphOrderingCluster G 𝕜).vars v ↔ v = p.1 ∨ v = p.2 := by
  simp [ClusteredAxioms.mem_vars, graphOrderingCluster]

/-- The functions of the clauses of the formula lie among the axioms and the background. -/
theorem graphOrderingCluster_subset :
    evalCubeHom _ 𝕜 '' {g | g ∈ (graphOrdering G).toBoolPolys 𝕜} ⊆
      (graphOrderingCluster G 𝕜).background ∪ ⋃ u, (graphOrderingCluster G 𝕜).axioms u := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
  rcases (mem_graphOrdering G).1 hc with ⟨v, rfl⟩ | ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩ |
    ⟨i, j, k, hij, hjk, hik, rfl⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨v, rfl⟩)
  · exact Or.inl (Or.inl (Or.inl ⟨i, j, hij, rfl⟩))
  · exact Or.inl (Or.inl (Or.inr ⟨i, j, hij, rfl⟩))
  · exact Or.inl (Or.inr ⟨i, j, k, hij, hjk, hik, rfl⟩)

/-- The non-minimality axiom of `v` depends only on the variables `(u, v)` of its neighbours. -/
theorem graphOrderingCluster_isCompatible : (graphOrderingCluster G 𝕜).IsCompatible := by
  intro v f hf x y hxy
  obtain rfl := Set.mem_singleton_iff.1 hf
  have key : ∀ u, G.Adj v u → x (u, v) = y (u, v) := fun u hu =>
    hxy (u, v) (by
      intro w hw
      simp only [graphOrderingCluster, mem_insert, mem_singleton] at hw ⊢
      rcases hw with rfl | rfl
      · exact Or.inr (by simpa using hu)
      · exact Or.inl rfl)
  have : (graphOrderingNoMinClause G v).eval x = (graphOrderingNoMinClause G v).eval y := by
    rw [Bool.eq_iff_iff, eval_graphOrderingNoMinClause, eval_graphOrderingNoMinClause]
    refine exists_congr fun u => and_congr_right fun hu => ?_
    rw [key u hu]
  rw [evalCubeHom_toBoolPoly_apply, evalCubeHom_toBoolPoly_apply, this]

/-- Every variable lies in at most two clusters. -/
theorem card_clusters_graphOrderingCluster_le (p : Fin n × Fin n) :
    #((graphOrderingCluster G 𝕜).clusters p) ≤ 2 :=
  Finset.card_le_two

/-- Boundary expansion of the graph `G` is boundary expansion of the clustered representation. -/
theorem graphOrderingCluster_isBoundaryExpander {s c : ℝ}
    (hexp : ∀ J : Finset (Fin n), (#J : ℝ) ≤ s → c * #J ≤ #(vertexBoundary G J)) :
    (graphOrderingCluster G 𝕜).IsBoundaryExpander s c := by
  intro J hJ
  refine (hexp J hJ).trans (Nat.cast_le.2 (card_le_card fun v hv => ?_))
  obtain ⟨hv, hvJ⟩ := mem_sdiff.1 hv
  obtain ⟨u, hu, hadj, huniq⟩ := mem_uniqueNeighbors_iff.1 hv
  rw [ClusteredAxioms.boundary, mem_uniqueNeighbors_iff]
  refine ⟨u, hu, by simp [hadj], fun u' hu' hadj' => ?_⟩
  have hne : v ≠ u' := fun h => hvJ (h ▸ hu')
  exact huniq u' hu' (by simpa [hne] using hadj')

/-- The background has a common zero, the assignment of the natural order of `Fin n`. -/
theorem graphOrderingCluster_one_notMem_span [Nontrivial 𝕜] :
    (1 : (Fin n × Fin n → Bool) → 𝕜) ∉ Ideal.span (graphOrderingCluster G 𝕜).background :=
  ClusteredAxioms.one_notMem_span_background (x := fun p => decide (p.1 < p.2)) fun g hg => by
    rcases hg with (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩) | ⟨i, j, k, hij, hjk, hik, rfl⟩ <;>
      rw [evalCubeHom_toBoolPoly_apply]
    · simp [hij.not_gt]
    · simp [hij]
    · have : (orderingTransClause i j k).eval (fun p : Fin n × Fin n => decide (p.1 < p.2)) =
          true := by
        rw [eval_orderingTransClause]
        simp only [decide_eq_true_eq]
        exact fun h1 h2 => h1.trans h2
      simp [this]

end Cluster

section Respectful

variable [Field 𝕜] {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- The assignment on the variables of the clusters of `v` in which `v` is the minimal (`lo`) or
the maximal (`¬lo`) vertex. -/
private def extremal (v : Fin n) (lo : Bool) (p : Fin n × Fin n) : Bool :=
  decide (if lo then p.1 = v ∧ p.2 ≠ v else p.2 = v ∧ p.1 ≠ v)

/-- An assignment `x` restricted on the variables of the clusters of `v` to `extremal v lo`. -/
private def piece (v : Fin n) (lo : Bool) (x : Fin n × Fin n → Bool) : Fin n × Fin n → Bool :=
  fun p => if p.1 = v ∨ p.2 = v then extremal v lo p else x p

private theorem piecewise_extremal (v : Fin n) (lo : Bool) (x : Fin n × Fin n → Bool) :
    ((graphOrderingCluster G 𝕜).vars v).piecewise (extremal v lo) x = piece v lo x := by
  funext p
  by_cases hp : p ∈ (graphOrderingCluster G 𝕜).vars v
  · rw [Finset.piecewise_eq_of_mem _ _ _ hp]
    have : p.1 = v ∨ p.2 = v := by
      rcases (mem_vars_graphOrderingCluster v p).1 hp with h | h <;> simp [h]
    simp [piece, this]
  · rw [Finset.piecewise_eq_of_notMem _ _ _ hp]
    have : ¬ (p.1 = v ∨ p.2 = v) := by
      rintro (h | h) <;> exact hp ((mem_vars_graphOrderingCluster v p).2 (by simp [h]))
    simp [piece, this]

/-- A restriction under which a clause always holds sends its function to `0`. -/
private theorem restrictOn_clause_eq_zero (v : Fin n) (lo : Bool) (c : Clause (Fin n × Fin n))
    (h : ∀ x, c.eval (piece v lo x) = true) :
    restrictOn 𝕜 ((graphOrderingCluster G 𝕜).vars v) (extremal v lo)
      (evalCubeHom _ 𝕜 (c.toBoolPoly 𝕜)) = 0 :=
  restrictOn_evalCubeHom_toBoolPoly_eq_zero fun x => by rw [piecewise_extremal]; exact h x

/-- A restriction under which a clause keeps its value leaves its function unchanged. -/
private theorem restrictOn_clause_eq_self (v : Fin n) (lo : Bool) (c : Clause (Fin n × Fin n))
    (h : ∀ x, c.eval (piece v lo x) = c.eval x) :
    restrictOn 𝕜 ((graphOrderingCluster G 𝕜).vars v) (extremal v lo)
      (evalCubeHom _ 𝕜 (c.toBoolPoly 𝕜)) = evalCubeHom _ 𝕜 (c.toBoolPoly 𝕜) :=
  restrictOn_evalCubeHom_toBoolPoly_eq_self fun x => by rw [piecewise_extremal]; exact h x

private theorem piece_asym {i j v : Fin n} (lo : Bool) (x : Fin n × Fin n → Bool) (hij : i ≠ j)
    (h : i = v ∨ j = v) : (orderingAsymClause i j).eval (piece v lo x) = true := by
  rw [eval_orderingAsymClause]
  rcases h with rfl | rfl <;> cases lo <;> simp [piece, extremal, hij, hij.symm]

private theorem piece_total {i j v : Fin n} (lo : Bool) (x : Fin n × Fin n → Bool) (hij : i ≠ j)
    (h : i = v ∨ j = v) : (orderingTotalClause i j).eval (piece v lo x) = true := by
  rw [eval_orderingTotalClause]
  rcases h with rfl | rfl <;> cases lo <;> simp [piece, extremal, hij, hij.symm]

private theorem piece_trans {i j k v : Fin n} (lo : Bool) (x : Fin n × Fin n → Bool)
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k) (h : i = v ∨ j = v ∨ k = v) :
    (orderingTransClause i j k).eval (piece v lo x) = true := by
  rw [eval_orderingTransClause]
  rcases h with rfl | rfl | rfl <;> cases lo <;>
    simp [piece, extremal, hij, hij.symm, hjk, hjk.symm, hik, hik.symm]

private theorem piece_eq_of_ne {i j v : Fin n} (lo : Bool) (x : Fin n × Fin n → Bool)
    (hi : i ≠ v) (hj : j ≠ v) : piece v lo x (i, j) = x (i, j) := by
  simp [piece, hi, hj]

/-- **The respectful assignments of the source**: for every vertex `u` and neighbour `v` of its
axiom, making a neighbour `v` of `u` the minimal vertex, or `u` itself the maximal one, satisfies
the non-minimality axiom of `u` and satisfies or does not touch every background axiom. Every
vertex needs a neighbour for the case `v = u`. -/
theorem graphOrderingCluster_isRespectful (hne : ∀ u, ∃ w, G.Adj u w) :
    (graphOrderingCluster G 𝕜).IsRespectful := by
  intro u v hv
  obtain hv' : v = u ∨ G.Adj u v := by simpa using hv
  have hlo : ∃ lo : Bool, ∀ x, (graphOrderingNoMinClause G u).eval (piece v lo x) = true := by
    rcases hv' with rfl | hadj
    · obtain ⟨w, hw⟩ := hne v
      refine ⟨false, fun x => (eval_graphOrderingNoMinClause G _ v).2 ⟨w, hw, ?_⟩⟩
      simp [piece, extremal, hw.ne.symm]
    · refine ⟨true, fun x => (eval_graphOrderingNoMinClause G _ u).2 ⟨v, hadj, ?_⟩⟩
      simp [piece, extremal, hadj.ne]
  obtain ⟨lo, hlo⟩ := hlo
  refine ⟨extremal v lo, ?_, ?_⟩
  · rintro f rfl
    exact restrictOn_clause_eq_zero v lo _ hlo
  · rintro g ((⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩) | ⟨i, j, k, hij, hjk, hik, rfl⟩)
    · by_cases h : i = v ∨ j = v
      · exact Or.inl (restrictOn_clause_eq_zero v lo _ fun x => piece_asym lo x hij.ne h)
      · push Not at h
        refine Or.inr (restrictOn_clause_eq_self v lo _ fun x => ?_)
        rw [Bool.eq_iff_iff, eval_orderingAsymClause, eval_orderingAsymClause,
          piece_eq_of_ne lo x h.1 h.2, piece_eq_of_ne lo x h.2 h.1]
    · by_cases h : i = v ∨ j = v
      · exact Or.inl (restrictOn_clause_eq_zero v lo _ fun x => piece_total lo x hij.ne h)
      · push Not at h
        refine Or.inr (restrictOn_clause_eq_self v lo _ fun x => ?_)
        rw [Bool.eq_iff_iff, eval_orderingTotalClause, eval_orderingTotalClause,
          piece_eq_of_ne lo x h.1 h.2, piece_eq_of_ne lo x h.2 h.1]
    · by_cases h : i = v ∨ j = v ∨ k = v
      · exact Or.inl (restrictOn_clause_eq_zero v lo _ fun x => piece_trans lo x hij hjk hik h)
      · push Not at h
        refine Or.inr (restrictOn_clause_eq_self v lo _ fun x => ?_)
        rw [Bool.eq_iff_iff, eval_orderingTransClause, eval_orderingTransClause,
          piece_eq_of_ne lo x h.1 h.2.1, piece_eq_of_ne lo x h.2.1 h.2.2,
          piece_eq_of_ne lo x h.1 h.2.2]

end Respectful

section Degree

variable [Field 𝕜] {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Boundary expansion by `c > 0` of the singletons gives every vertex a neighbour. -/
private theorem exists_adj_of_boundary {s c : ℝ}
    (hexp : ∀ J : Finset (Fin n), (#J : ℝ) ≤ s → c * #J ≤ #(vertexBoundary G J))
    (hs : 1 ≤ s) (hc : 0 < c) (u : Fin n) : ∃ w, G.Adj u w := by
  have h := hexp {u} (by simpa using hs)
  simp only [card_singleton, Nat.cast_one, mul_one] at h
  obtain ⟨v, hv⟩ := Finset.card_pos.1 (by exact_mod_cast hc.trans_le h)
  obtain ⟨hv', -⟩ := mem_sdiff.1 hv
  obtain ⟨i, hi, hadj, -⟩ := mem_uniqueNeighbors_iff.1 hv'
  obtain rfl := Finset.mem_singleton.1 hi
  exact ⟨v, hadj⟩

/-- **Theorem 5.3 of [MiksaNordstrom2024], degree, for the clauses read with `1` as true.** Let `G`
be a graph on `n` vertices in which every set `J` of at most `s ≥ 1` vertices has at least `c |J|`
boundary vertices (`vertexBoundary`). If `2 (K + 1) ≤ c s / 2`, no polynomial calculus refutation of
the graph ordering principle `GOP(G)` has degree at most `K`.

This is for `CNF.toBoolPolys` (`1` means true), which is not the encoding of the source; the
statement in the encoding of the source (`1` means false) is
`not_refutableInDegree_graphOrdering_dual`, which follows from this one.

**Deviation from the source:** the source's bound is `> c s / 4`; this one is `≥ ⌊c s / 4⌋`, one
degree weaker (the gap of `one_notMem_cubeDerivableModulo` for overlap `2`; see the module
documentation). -/
theorem not_refutableInDegree_graphOrdering {s c : ℝ} {K : ℕ}
    (hexp : ∀ J : Finset (Fin n), (#J : ℝ) ≤ s → c * #J ≤ #(vertexBoundary G J))
    (hs : 1 ≤ s) (hK : 2 * ((K : ℝ) + 1) ≤ c * s / 2) :
    ¬ RefutableInDegree
      ((graphOrdering G).toBoolPolys 𝕜 ++ boolAxioms (Fin n × Fin n) 𝕜) K := by
  intro h
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hcs : 0 < c * s := by linarith
  have hc : 0 < c := by
    by_contra hc
    push Not at hc
    nlinarith
  exact (graphOrderingCluster G 𝕜).one_notMem_cubeDerivableModulo (show 1 ≤ 2 by norm_num)
    card_clusters_graphOrderingCluster_le (graphOrderingCluster_isBoundaryExpander hexp) hs
    graphOrderingCluster_isCompatible
    (graphOrderingCluster_isRespectful (exists_adj_of_boundary hexp hs hc))
    (by simpa using hK) graphOrderingCluster_one_notMem_span
    (cubeDerivable_le_cubeDerivableModulo graphOrderingCluster_subset h.one_mem_cubeDerivable)

/-- **Theorem 5.3 of [MiksaNordstrom2024], degree, for `PCR`.** The same degree bound holds for
polynomial calculus resolution refutations of `GOP(G)` (twin variables, `CNF.toPCRPolys`). The
source covers this case without a separate statement: it remarks (p. 37:7) that the degree of
refuting a CNF formula is the same in polynomial calculus and in PCR, so its degree bound
`Deg(GOP(G))` applies to both; the separate PCR statement is this library's. As for
`not_refutableInDegree_graphOrdering`, the bound is one degree weaker than the source's. -/
theorem not_refutableInDegree_graphOrdering_pcr {s c : ℝ} {K : ℕ}
    (hexp : ∀ J : Finset (Fin n), (#J : ℝ) ≤ s → c * #J ≤ #(vertexBoundary G J))
    (hs : 1 ≤ s) (hK : 2 * ((K : ℝ) + 1) ≤ c * s / 2) :
    ¬ RefutableInDegree ((graphOrdering G).toPCRPolys 𝕜) K := fun h =>
  not_refutableInDegree_graphOrdering hexp hs hK
    (h.of_pcr fun _ hc => nodup_of_mem_graphOrdering G hc)

/-- **Theorem 5.3 of [MiksaNordstrom2024], degree, as a lower bound, for the clauses read with `1`
as true.** Under the hypotheses of `not_refutableInDegree_graphOrdering`, every polynomial calculus
refutation of `GOP(G)` has degree at least `D` when `2 D ≤ c s / 2` (one degree weaker than the
source, as there). The statement in the encoding of the source is
`le_of_refutableInDegree_graphOrdering_dual`. -/
theorem le_of_refutableInDegree_graphOrdering {s c : ℝ} {D e : ℕ}
    (hexp : ∀ J : Finset (Fin n), (#J : ℝ) ≤ s → c * #J ≤ #(vertexBoundary G J))
    (hs : 1 ≤ s) (hD : 2 * (D : ℝ) ≤ c * s / 2)
    (he : RefutableInDegree ((graphOrdering G).toBoolPolys 𝕜 ++
      boolAxioms (Fin n × Fin n) 𝕜) e) : D ≤ e := by
  by_contra! hlt
  refine not_refutableInDegree_graphOrdering hexp hs (K := e) ?_ he
  cast_linarith

/-- The lower bound of `le_of_refutableInDegree_graphOrdering` for `PCR` (a separate statement of
this library, for which the source relies on its remark that PC and PCR degrees agree on CNF
formulas; one degree weaker than the source's bound). -/
theorem le_of_refutableInDegree_graphOrdering_pcr {s c : ℝ} {D e : ℕ}
    (hexp : ∀ J : Finset (Fin n), (#J : ℝ) ≤ s → c * #J ≤ #(vertexBoundary G J))
    (hs : 1 ≤ s) (hD : 2 * (D : ℝ) ≤ c * s / 2)
    (he : RefutableInDegree ((graphOrdering G).toPCRPolys 𝕜) e) : D ≤ e :=
  le_of_refutableInDegree_graphOrdering hexp hs hD
    (he.of_pcr fun _ hc => nodup_of_mem_graphOrdering G hc)

/-- **Theorem 5.3 of [MiksaNordstrom2024], degree, for `PC` in the encoding of the source.** The
clauses of `GOP(G)` are encoded as in the source's equation `(2.2)`, with `1` read as false
(`Cslib.Logic.PL.CNF.toDualBoolPolys`), together with the Boolean axioms. The statement is that of
`not_refutableInDegree_graphOrdering`, which has `toBoolPolys`: the two systems are exchanged by
`X v ↦ 1 - X v`, which preserves degrees. As there, the bound is one degree weaker than the
source's. -/
theorem not_refutableInDegree_graphOrdering_dual {s c : ℝ} {K : ℕ}
    (hexp : ∀ J : Finset (Fin n), (#J : ℝ) ≤ s → c * #J ≤ #(vertexBoundary G J))
    (hs : 1 ≤ s) (hK : 2 * ((K : ℝ) + 1) ≤ c * s / 2) :
    ¬ RefutableInDegree
      ((graphOrdering G).toDualBoolPolys 𝕜 ++ boolAxioms (Fin n × Fin n) 𝕜) K := fun h =>
  not_refutableInDegree_graphOrdering hexp hs hK (refutableInDegree_toDualBoolPolys_iff.1 h)

/-- **Theorem 5.3 of [MiksaNordstrom2024], degree, as a lower bound, for `PC` in the encoding of
the source.** Under the hypotheses of `not_refutableInDegree_graphOrdering_dual`, every refutation
of `GOP(G)` has degree at least `D` when `2 D ≤ c s / 2` (one degree weaker than the source's
bound, as there). -/
theorem le_of_refutableInDegree_graphOrdering_dual {s c : ℝ} {D e : ℕ}
    (hexp : ∀ J : Finset (Fin n), (#J : ℝ) ≤ s → c * #J ≤ #(vertexBoundary G J))
    (hs : 1 ≤ s) (hD : 2 * (D : ℝ) ≤ c * s / 2)
    (he : RefutableInDegree ((graphOrdering G).toDualBoolPolys 𝕜 ++
      boolAxioms (Fin n × Fin n) 𝕜) e) : D ≤ e :=
  le_of_refutableInDegree_graphOrdering hexp hs hD (refutableInDegree_toDualBoolPolys_iff.1 he)

end Degree

section Examples

open Cslib.Hypercube

/-- **A checked instance of the bound with all inputs available.** The hypercube on `2 ^ 64`
vertices (`Cslib.Hypercube.graph 64`) has every vertex of degree `64`, and two distinct vertices
have at most two common neighbours, so by `le_card_uniqueNeighbors_of_card_common_le` every set
`J` of at most `5` vertices has at least `(2·64 - 2·4 - 64) |J| = 56 |J|` unique neighbours, hence
at least `55 |J|` boundary vertices. For `s = 5`, `c = 55` and `K = 64` the hypothesis
`2 (K + 1) ≤ c s / 2` holds, and `K` is the width of the non-minimality clauses, so no input of
`GOP(graph 64)` is excluded by its degree: over `ZMod 2`, in the encoding of the source, no
polynomial calculus refutation has degree at most `64`. -/
example : ¬ RefutableInDegree ((graphOrdering (graph 64)).toDualBoolPolys (ZMod 2) ++
    boolAxioms (Fin (2 ^ 64) × Fin (2 ^ 64)) (ZMod 2)) 64 := by
  refine not_refutableInDegree_graphOrdering_dual (s := 5) (c := 55) (fun J hJ => ?_)
    (by norm_num) (by norm_num)
  have hJ' : #J ≤ 5 := by exact_mod_cast hJ
  have hU := le_card_uniqueNeighbors_of_card_common_le (c := 64) (δ := 64) (t := 2) (k := 5)
    (G := (graph 64).Adj) (fun v => (card_filter_adj 64 v).le)
    (fun v => (card_filter_adj 64 v).ge) (fun u v huv => card_common_adj_le 64 u v huv) hJ'
  have hB := card_le_card_sdiff_add_card (s := uniqueNeighbors (graph 64).Adj J) (t := J)
  have hB' : (#(uniqueNeighbors (graph 64).Adj J) : ℝ) ≤ #(vertexBoundary (graph 64) J) + #J := by
    unfold vertexBoundary
    exact_mod_cast hB
  push_cast at hU
  linarith

end Examples

end Cslib.Logic.PL.PC
