/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Core Definitions for Marcus–Spielman–Srivastava Bipartite Ramanujan Graphs

Foundational definitions and basic structural lemmas shared across the Marcus–Spielman–Srivastava
construction of infinite families of `d`-regular bipartite Ramanujan graphs.

## Main definitions

* `Cslib.Ramanujan.matchingPoly`: the matching polynomial `∑_M (-1)^|M| X^{|V| - 2|M|}` of a
  finite simple graph.
* `Cslib.Ramanujan.matchingsFinset`: the finset of all matchings of a finite simple graph.
* `Cslib.Ramanujan.signedAdjMatrix`: the signed adjacency matrix `A_s` of a simple graph under an
  edge signing `s : Sym2 V → Bool` (`false ↦ +1`, `true ↦ -1`).
* `Cslib.Ramanujan.twoLift`: the 2-lift `G_s` of a simple graph `G` on `V × Fin 2` determined by an
  edge signing `s`.
* `Cslib.Ramanujan.IsRamanujanBipartite`: a `d`-regular bipartite simple graph whose adjacency
  quadratic form satisfies `|f ⬝ᵥ (A *ᵥ f)| ≤ 2 √(d - 1) * (f ⬝ᵥ f)` on the orthogonal complement
  of the two trivial bipartition eigenvectors `1` and `(-1)^{c(v)}`.

## Main results

* `Cslib.Ramanujan.mem_matchingsFinset`: membership characterization of `matchingsFinset G`.
* `Cslib.Ramanujan.image_map_mem_matchingsFinset`: pushforward of matchings along injective
  adjacency-preserving vertex maps.
* `Cslib.Ramanujan.two_mul_card_le_of_mem_matchingsFinset`: vertex-count bound
  `2 * M.card ≤ Fintype.card V` for every matching `M ∈ matchingsFinset G`.
* `Cslib.Ramanujan.signedAdjMatrix_isSymm`: symmetry of `signedAdjMatrix G s`.

## References

* [A. W. Marcus, D. A. Spielman, and N. Srivastava, *Interlacing Families I: Bipartite
  Ramanujan Graphs of All Degrees*][MarcusSpielmanSrivastava2015]
-/

namespace Cslib.Ramanujan

open Matrix Polynomial Finset
open scoped BigOperators

section Definitions

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The matching polynomial `μ_G(X) = ∑_M (-1)^|M| X^{|V| - 2|M|}` summed over all matchings
(pairwise vertex-disjoint edge subsets) `M ⊆ G.edgeFinset`. -/
@[expose] public noncomputable def matchingPoly (G : SimpleGraph V) [DecidableRel G.Adj] :
    Polynomial ℝ :=
  ∑ M ∈ G.edgeFinset.powerset.filter (fun M =>
      ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)),
    ((-1 : ℝ) ^ M.card) • Polynomial.X ^ (Fintype.card V - 2 * M.card)

/-- The signed adjacency matrix `A_s` of a simple graph `G` under an edge signing
`s : Sym2 V → Bool`, assigning `+1` when `s s(u, v) = false` and `-1` when `s s(u, v) = true`. -/
@[expose] public def signedAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Sym2 V → Bool) : Matrix V V ℝ :=
  Matrix.of fun u v => if G.Adj u v then (if s s(u, v) then (-1 : ℝ) else 1) else 0

/-- The 2-lift `G_s` of a simple graph `G` on `V × Fin 2` determined by an edge signing
`s : Sym2 V → Bool`: positive edges (`false`) lift in parallel and negative edges (`true`) cross
between the two fibers. -/
@[expose] public def twoLift (G : SimpleGraph V) (s : Sym2 V → Bool) : SimpleGraph (V × Fin 2) where
  Adj p q := G.Adj p.1 q.1 ∧ (if s s(p.1, q.1) then p.2 ≠ q.2 else p.2 = q.2)
  symm.symm p q h := by
    refine ⟨(G.adj_comm p.1 q.1).mp h.1, ?_⟩
    rw [Sym2.eq_swap]
    split_ifs at h ⊢ <;> exact h.2.symm
  loopless.irrefl p h := G.loopless.irrefl p.1 h.1

/-- A `d`-regular bipartite simple graph `G` is **Ramanujan** (`IsRamanujanBipartite G d`) if it
is `d`-regular and admits a 2-coloring `c : G.Coloring Bool` such that every vector `f : V → ℝ`
orthogonal to both trivial bipartition eigenvectors (`∑ v, f v = 0` and
`∑ v, (if c v then 1 else -1) * f v = 0`) satisfies
`|f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ 2 √(d - 1) * (f ⬝ᵥ f)`. -/
@[expose] public def IsRamanujanBipartite (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) : Prop :=
  G.IsRegularOfDegree d ∧
  ∃ c : G.Coloring Bool,
    ∀ f : V → ℝ,
      (∑ v : V, f v = 0) →
      (∑ v : V, (if c v then (1 : ℝ) else -1) * f v = 0) →
      |f ⬝ᵥ (G.adjMatrix ℝ *ᵥ f)| ≤ 2 * Real.sqrt ((d : ℝ) - 1) * (f ⬝ᵥ f)

/-- Finset of all matchings of `G`. -/
@[expose] public def matchingsFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] : Finset (Finset (Sym2 V)) :=
  G.edgeFinset.powerset.filter (fun M =>
    ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂))

end Definitions

/-- Membership characterization for `matchingsFinset G`. -/
public theorem mem_matchingsFinset {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {M : Finset (Sym2 V)} :
    M ∈ matchingsFinset G ↔
      M ⊆ G.edgeFinset ∧ ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂) := by
  simp [matchingsFinset]

/-- Pushing a matching in `matchingsFinset G₁` forward along an injective adjacency-preserving
vertex map lands in `matchingsFinset G₂`. -/
public theorem image_map_mem_matchingsFinset {V₁ V₂ : Type*} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    [DecidableRel G₁.Adj] [DecidableRel G₂.Adj]
    (f : V₁ → V₂) (hf_inj : Function.Injective f)
    (hf_adj : ∀ {a b}, G₁.Adj a b → G₂.Adj (f a) (f b))
    {M : Finset (Sym2 V₁)} (hM : M ∈ matchingsFinset G₁) :
    M.image (Sym2.map f) ∈ matchingsFinset G₂ := by
  obtain ⟨hsub, hdisj⟩ := (mem_matchingsFinset G₁).mp hM
  rw [mem_matchingsFinset]
  refine ⟨fun e he => ?_, fun e₁ he₁ e₂ he₂ hne w ⟨hw1, hw2⟩ => ?_⟩
  · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he
    induction e' using Sym2.ind with | _ a b =>
    exact SimpleGraph.mem_edgeFinset.mpr (hf_adj (SimpleGraph.mem_edgeFinset.mp (hsub he')))
  · obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨e₂', he₂', rfl⟩ := Finset.mem_image.mp he₂
    obtain ⟨w₁, hw₁, rfl⟩ := Sym2.mem_map.mp hw1
    obtain ⟨w₂, hw₂, hw2eq⟩ := Sym2.mem_map.mp hw2
    have hw12 : w₁ = w₂ := hf_inj hw2eq.symm
    subst hw12
    exact hdisj _ he₁' _ he₂' (fun h => hne (congrArg (Sym2.map f) h)) w₁ ⟨hw₁, hw₂⟩

/-- Every matching of a finite simple graph `G` covers `2 * M.card` distinct vertices, so
`2 * M.card ≤ Fintype.card V`. -/
public theorem two_mul_card_le_of_mem_matchingsFinset {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : M ∈ matchingsFinset G) :
    2 * M.card ≤ Fintype.card V := by
  obtain ⟨hsub, hdisj⟩ := (mem_matchingsFinset G).mp hM
  have h2 : ∀ e ∈ M, e.toFinset.card = 2 := fun e he =>
    Sym2.card_toFinset_of_not_isDiag e
      (G.not_isDiag_of_mem_edgeSet (SimpleGraph.mem_edgeFinset.mp (hsub he)))
  have hsum_v : ∑ e ∈ M, e.toFinset.card = 2 * M.card := by
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [← hsum_v, ← Finset.card_biUnion fun e₁ he₁ e₂ he₂ hne =>
    Finset.disjoint_left.mpr fun w hw1 hw2 =>
      hdisj e₁ he₁ e₂ he₂ hne w ⟨Sym2.mem_toFinset.mp hw1, Sym2.mem_toFinset.mp hw2⟩]
  exact Finset.card_le_univ _

/-- The signed adjacency matrix of any simple graph is symmetric (`IsSymm`). -/
public theorem signedAdjMatrix_isSymm {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Sym2 V → Bool) :
    (signedAdjMatrix G s).IsSymm := by
  ext u v
  simp only [Matrix.transpose_apply, signedAdjMatrix, Matrix.of_apply, G.adj_comm v u, Sym2.eq_swap]

end Cslib.Ramanujan
