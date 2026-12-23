/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.CNF.DualBoolean
public import CslibFrontier.Logics.Propositional.Algebraic.CNF.PCR
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.GraphPigeonholeBase
public import CslibFrontier.Logics.Propositional.Pigeonhole.GraphOnto
import CslibFrontier.Foundations.Combinatorics.Expander.CommonNeighbors
import CslibFrontier.Foundations.Combinatorics.Hypercube
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.DualEncoding
import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.PCRProjection
import Mathlib.Combinatorics.Hall.Basic

/-!
# Degree lower bounds for the graph pigeonhole principles with slack

A degree bound after Theorem 5.4 of Mikša and Nordström [MiksaNordstrom2024] (one degree weaker
than the source, see the implementation notes): for a bipartite graph `G` between pigeons and
holes in which every small set of pigeons can be matched into the holes and has at least
`c |J| - ξ` boundary holes (holes with exactly one neighbour in `J`), every polynomial calculus
refutation of the graph pigeonhole formula `PHP(G)`, and of the onto version `Onto-PHP(G)` when
no hole is isolated, has large degree. The additive slack `ξ` is the reason the method needs the
matching: with slack a small set of pigeons may have an empty boundary, and the matching shows
that the axioms of such a set, together with the background, are satisfiable.

## Proof

The clustered representation `Cslib.Logic.PL.PC.graphPigeonholeCluster` has one left cluster for
each pigeon (its pigeon axiom), the hole axioms (and the onto axioms) as the background, and the
variable `x_{u,v}` in the single right cluster `V_v` of the hole `v`. The respectful assignment
for the edge `(u, v)` puts `u` in `v` and no other pigeon: it satisfies the pigeon axiom of `u`
and the onto axiom of `v`, satisfies the hole axioms of `v` and leaves the clauses of the other
holes unchanged. The matching gives, for every set `J` of at most `s` pigeons, an assignment that
satisfies the background and the pigeon axioms of `J`: pigeons of `J` go to their matched holes
and every hole outside the matching receives one adjacent pigeon (so that the onto axioms hold; a
pigeon may thus sit in several holes, as there are no functionality axioms). The result is the
degree bound of `ClusteredAxioms.one_notMem_cubeDerivableModulo_slack`.

## Main definitions

* `Cslib.Logic.PL.PC.graphPigeonholeCluster`: the clustered representation.

## Main results

* `Cslib.Logic.PL.PC.not_refutableInDegree_graphPigeonhole_dual`,
  `Cslib.Logic.PL.PC.not_refutableInDegree_graphOntoPigeonhole_dual`: degree bounds for `PHP(G)`
  and `Onto-PHP(G)` with the clause polynomials in the encoding of the source (equation `(2.2)`,
  `1` read as false); the forms for `toBoolPolys` (`1` read as true) have the same names without
  `_dual`, and the forms for `PCR` end in `_pcr`.
* The example at the end of the module, with positive slack: the vertices of the hypercube on
  `2 ^ 64` vertices and one twin of the vertex `0` as pigeons, with every vertex but `0` as a hole,
  satisfy the hypotheses with `s = 16`, `c = 32`, `ξ = 96` and `K = 65`, the largest clause width
  (the onto clause of a hole next to `0` has `65` literals), so no refutation over `ZMod 2` has
  degree at most `65`. The slack is
  needed: the twin pigeons have the same holes, so the pair has no boundary hole, and a pair
  already forces `ξ ≥ 2 c`.

## Implementation notes

* **One degree weaker than the source (a stated deviation).** Write `B = c s / 2 - ξ`. The source
  (Theorem 5.4, via Theorem 4.11) proves that every refutation has multilinear degree `> B`. The
  multilinear degree of a refutation is at most its formal degree (reduction modulo the Boolean
  axioms does not raise degree), so on the formal scale the source gives `≥ ⌊B⌋ + 1`. Here
  `K + 1 + ξ ≤ c s / 2` excludes degree at most `K`, so refutations have formal degree `≥ ⌊B⌋`:
  one degree less, not a rounding of the same statement. It is the gap of
  `Cslib.Logic.PL.PC.ClusteredAxioms.one_notMem_cubeDerivableModulo_slack`; see the implementation
  notes of `ExpansionReduction.lean`.
* **Coverage of the cited endpoint.** Definition 4.8 counts the respectful boundary and separately
  requires every right variable set to respect the background. The hypotheses here use the
  ordinary boundary, `c |J| ≤ |∂J| + ξ` for the sets `J` of at most `s` pigeons, and the matching;
  that every edge has a respectful assignment is proved for these formulas
  (`graphPigeonholeCluster_isRespectful`), which makes the ordinary boundary the respectful one.
  The source's graph has `|U| = n` and `|V| = n - 1`; the statements here are for any graph.
* The graph `G : Fin m → Fin n → Bool` is arbitrary: the source's `|U| = n`, `|V| = n - 1` and
  absence of isolated holes only make the formula unsatisfiable and are not used by the degree
  bound, except that an isolated hole is excluded for `Onto-PHP(G)` (its onto clause would be
  empty). The matching hypothesis is Hall's condition in the form of an injective map along edges.
* The background contains each hole axiom once for every pair of distinct pigeons, not only for
  `a < a'`.
* **Encoding and proof system.** The source takes the clause polynomials of equation `(2.2)`, with
  `1` read as false, and works with multilinear polynomials from p. 37:8. The `_dual` theorems use
  that encoding; the `toBoolPolys` versions are corollaries (`refutableInDegree_toDualBoolPolys_iff`
  exchanges them by `X v ↦ 1 - X v`, which preserves degrees). The theorems are about the formal
  system of Definition 2.2 (`IsProof`); a formal refutation reduces modulo the Boolean axioms to a
  multilinear one of at most the same degree, which is how the source's bound on the multilinear
  degree compares with them (first note). The source remarks (p. 37:7)
  that the degree of refuting a CNF formula is the same in `PC` and `PCR`, so its bound covers
  both; the separate `_pcr` statements (twin variables, `toPCRPolys`) are this library's.

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 5, Theorem 5.4
-/

public section

namespace Cslib.Logic.PL.PC

open Finset Cslib.BitString Cslib.Bipartite Cslib.Logic.PL.CNF Cslib.Logic.PL.Algebraic

variable {m n : ℕ} {𝕜 : Type*}

section Cluster

variable [CommRing 𝕜]

/-- The clustered representation of the graph pigeonhole formulas of a bipartite graph `G`
[Mikša and Nordström, Theorem 5.4][MiksaNordstrom2024], with the onto axioms of the holes in `H`.
The variables are the edges of `G`. The left cluster of a pigeon `u` is its pigeon axiom; the
background is the hole axioms and the onto axioms of the holes in `H`; the variable `x_{u,v}` lies
in the single right cluster `V_v` of the hole `v`. Axioms are functions on the cube. -/
@[expose] noncomputable def graphPigeonholeCluster (G : Fin m → Fin n → Bool) (H : Finset (Fin n))
    (𝕜 : Type*) [CommRing 𝕜] :
    ClusteredAxioms 𝕜 {e : Fin m × Fin n // G e.1 e.2 = true} (Fin m) (Fin n) :=
  graphPigeonholeBase G 𝕜 (fun e => {e.val.2})
    {f | ∃ w ∈ H, f = evalCubeHom _ 𝕜 ((graphOntoClause G w).toBoolPoly 𝕜)}

variable {G : Fin m → Fin n → Bool} {H : Finset (Fin n)}

@[simp] theorem mem_nbrs_graphPigeonholeCluster (u : Fin m) (v : Fin n) :
    v ∈ (graphPigeonholeCluster G H 𝕜).nbrs u ↔ G u v = true := by
  simp [graphPigeonholeCluster]

@[simp] theorem mem_vars_graphPigeonholeCluster (v : Fin n)
    (e : {e : Fin m × Fin n // G e.1 e.2 = true}) :
    e ∈ (graphPigeonholeCluster G H 𝕜).vars v ↔ e.val.2 = v := by
  simp only [ClusteredAxioms.mem_vars, graphPigeonholeCluster, graphPigeonholeBase_clusters,
    Finset.mem_singleton]
  exact eq_comm

/-- The functions of the clauses of a formula whose clauses are those of `PHP(G)` and onto clauses
of holes in `H` lie among the axioms and the background. -/
theorem graphPigeonholeCluster_subset {φ : CNF {e : Fin m × Fin n // G e.1 e.2 = true}}
    (hφ : ∀ c ∈ φ, c ∈ graphPigeonhole G ∨ ∃ w ∈ H, c = graphOntoClause G w) :
    evalCubeHom _ 𝕜 '' {g | g ∈ φ.toBoolPolys 𝕜} ⊆
      (graphPigeonholeCluster G H 𝕜).background ∪
        ⋃ u, (graphPigeonholeCluster G H 𝕜).axioms u := by
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hg
  rcases hφ c hc with h | ⟨w, hw, rfl⟩
  · exact evalCubeHom_mem_of_mem_graphPigeonhole h
  · exact Or.inl (Or.inr ⟨w, hw, rfl⟩)

/-- The pigeon axioms depend only on the variables of their own pigeon. -/
theorem graphPigeonholeCluster_isCompatible : (graphPigeonholeCluster G H 𝕜).IsCompatible :=
  graphPigeonholeBase_isCompatible fun e v hv => by
    simpa [← Finset.mem_singleton.1 hv] using e.property

/-- Boundary expansion with slack of the graph `G` is that of the clustered representation. -/
theorem graphPigeonholeCluster_isSlackExpander {s c ξ : ℝ}
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ) :
    (graphPigeonholeCluster G H 𝕜).IsSlackExpander s c ξ := by
  intro J hJ
  have hbd : (graphPigeonholeCluster G H 𝕜).boundary J =
      uniqueNeighbors (fun u v => G u v = true) J := graphPigeonholeBase_boundary J
  rw [hbd]
  exact hexp J hJ

/-- Every variable lies in one cluster. -/
theorem card_clusters_graphPigeonholeCluster_le
    (e : {e : Fin m × Fin n // G e.1 e.2 = true}) :
    #((graphPigeonholeCluster G H 𝕜).clusters e) ≤ 1 := by
  simp [graphPigeonholeCluster]

/-- **The matching gives satisfiable small subformulas**: if a set `J` of pigeons can be matched
along edges injectively and every hole of `H` has a neighbour, the background and the pigeon axioms
of `J` have a common zero: the pigeons of `J` sit in their matched holes, and every other hole of
`H` receives one adjacent pigeon. -/
theorem graphPigeonholeCluster_one_notMem_ideal [Nontrivial 𝕜] {J : Finset (Fin m)}
    (hhole : ∀ w ∈ H, ∃ u, G u w = true) {f : Fin m → Fin n}
    (hf : ∀ u ∈ J, G u (f u) = true) (hinj : Set.InjOn f J) :
    (1 : ({e : Fin m × Fin n // G e.1 e.2 = true} → Bool) → 𝕜) ∉
      (graphPigeonholeCluster G H 𝕜).ideal J := by
  classical
  choose g hg using hhole
  let x : {e : Fin m × Fin n // G e.1 e.2 = true} → Bool := fun e =>
    decide ((e.val.1 ∈ J ∧ e.val.2 = f e.val.1) ∨
      ∃ h : e.val.2 ∈ H, e.val.2 ∉ J.image f ∧ e.val.1 = g e.val.2 h)
  have hx : ∀ (u w : _) (h : G u w = true), x ⟨(u, w), h⟩ = true ↔
      (u ∈ J ∧ w = f u) ∨ ∃ h : w ∈ H, w ∉ J.image f ∧ u = g w h := fun u w h => by
    simp [x]
  refine ClusteredAxioms.one_notMem_ideal (x := x) ?_ ?_
  · rintro _ (⟨a, a', w, ha, ha', hne, rfl⟩ | ⟨w, hw, rfl⟩) <;> rw [evalCubeHom_toBoolPoly_apply]
    · have hc : (graphHoleClause G a a' w ha ha').eval x = true :=
        (eval_graphHoleClause G x a a' w ha ha').2 (by
          by_contra hcon
          rw [not_or] at hcon
          have h1 := (hx a w ha).1 (by simpa using hcon.1)
          have h2 := (hx a' w ha').1 (by simpa using hcon.2)
          rcases h1 with ⟨ha1, hw1⟩ | ⟨hwH, hwn, hga⟩ <;>
            rcases h2 with ⟨ha2, hw2⟩ | ⟨hwH', hwn', hga'⟩
          · exact hne (hinj ha1 ha2 (hw1.symm.trans hw2))
          · exact hwn' (mem_image.2 ⟨a, ha1, hw1.symm⟩)
          · exact hwn (mem_image.2 ⟨a', ha2, hw2.symm⟩)
          · exact hne (hga.trans hga'.symm))
      simp [hc]
    · have hc : (graphOntoClause G w).eval x = true := (eval_graphOntoClause G x w).2 (by
        by_cases hw' : w ∈ J.image f
        · obtain ⟨u, hu, rfl⟩ := mem_image.1 hw'
          exact ⟨u, hf u hu, (hx u (f u) (hf u hu)).2 (Or.inl ⟨hu, rfl⟩)⟩
        · exact ⟨g w hw, hg w hw, (hx _ w (hg w hw)).2 (Or.inr ⟨hw, hw', rfl⟩)⟩)
      simp [hc]
  · rintro u hu _ rfl
    have hc : (graphPigeonClause G u).eval x = true := (eval_graphPigeonClause G x u).2
      ⟨f u, hf u hu, (hx u (f u) (hf u hu)).2 (Or.inl ⟨hu, rfl⟩)⟩
    rw [evalCubeHom_toBoolPoly_apply]
    simp [hc]

end Cluster

section Respectful

variable [Field 𝕜] {G : Fin m → Fin n → Bool} {H : Finset (Fin n)}

/-- **The respectful assignment of the source**: for every edge `(u, v)`, putting `u` in `v` and
no other pigeon in `v` satisfies the pigeon clause of `u` (its polynomial becomes zero) and
satisfies or does not touch every hole clause and onto clause. -/
theorem graphPigeonholeCluster_isRespectful : (graphPigeonholeCluster G H 𝕜).IsRespectful := by
  intro u v hv
  have hGv : G u v = true := (mem_nbrs_graphPigeonholeCluster u v).1 hv
  refine ⟨fun e => decide (e.val = (u, v)), ?_, ?_⟩
  · rintro f rfl
    refine restrictOn_evalCubeHom_toBoolPoly_eq_zero fun x => ?_
    refine (eval_graphPigeonClause G _ u).2 ⟨v, hGv, ?_⟩
    rw [Finset.piecewise_eq_of_mem _ _ _ (by simp)]
    simp
  · rintro g (⟨a, a', w, ha, ha', hne, rfl⟩ | ⟨w, hw, rfl⟩)
    · by_cases hwv : w = v
      · refine Or.inl (restrictOn_evalCubeHom_toBoolPoly_eq_zero fun x => ?_)
        refine (eval_graphHoleClause G _ a a' w ha ha').2 ?_
        subst hwv
        rw [Finset.piecewise_eq_of_mem _ _ _ (by simp), Finset.piecewise_eq_of_mem _ _ _ (by simp)]
        by_cases hau : a = u
        · exact Or.inr (by simp [hau ▸ hne.symm])
        · exact Or.inl (by simp [hau])
      · refine Or.inr (restrictOn_evalCubeHom_toBoolPoly_eq_self fun x => ?_)
        rw [Bool.eq_iff_iff, eval_graphHoleClause, eval_graphHoleClause,
          Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hwv),
          Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hwv)]
    · by_cases hwv : w = v
      · refine Or.inl (restrictOn_evalCubeHom_toBoolPoly_eq_zero fun x => ?_)
        refine (eval_graphOntoClause G _ w).2 ⟨u, hwv ▸ hGv, ?_⟩
        subst hwv
        rw [Finset.piecewise_eq_of_mem _ _ _ (by simp)]
        simp
      · refine Or.inr (restrictOn_evalCubeHom_toBoolPoly_eq_self fun x => ?_)
        rw [Bool.eq_iff_iff, eval_graphOntoClause, eval_graphOntoClause]
        refine exists_congr fun a => exists_congr fun ha => ?_
        rw [Finset.piecewise_eq_of_notMem _ _ _ (by simpa using hwv)]

end Respectful

section Degree

variable [Field 𝕜] {G : Fin m → Fin n → Bool}

/-- The degree bound for the formulas of `PHP(G)` and the onto clauses of holes in `H`. -/
private theorem not_refutableInDegree_core {H : Finset (Fin n)}
    {φ : CNF {e : Fin m × Fin n // G e.1 e.2 = true}}
    (hφ : ∀ c ∈ φ, c ∈ graphPigeonhole G ∨ ∃ w ∈ H, c = graphOntoClause G w)
    (hhole : ∀ w ∈ H, ∃ u, G u w = true) {s c ξ : ℝ} {K : ℕ}
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hK : (K : ℝ) + 1 + ξ ≤ c * s / 2) :
    ¬ RefutableInDegree (φ.toBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) K := by
  intro h
  exact (graphPigeonholeCluster G H 𝕜).one_notMem_cubeDerivableModulo_slack le_rfl
    card_clusters_graphPigeonholeCluster_le (graphPigeonholeCluster_isSlackExpander hexp) hs
    graphPigeonholeCluster_isCompatible graphPigeonholeCluster_isRespectful (by simpa using hK)
    (fun J hJ => let ⟨_, hf, hinj⟩ := hmatch J hJ
      graphPigeonholeCluster_one_notMem_ideal hhole hf hinj)
    (cubeDerivable_le_cubeDerivableModulo (graphPigeonholeCluster_subset hφ)
      h.one_mem_cubeDerivable)

/-- **A degree bound after Theorem 5.4 of [MiksaNordstrom2024], for `PHP(G)`.** Let `G` be a
bipartite graph between `m` pigeons and `n` holes such that every set `J` of at most `s ≥ 1`
pigeons can be matched into the holes (an injective map along edges) and has at least `c |J| - ξ`
boundary holes, the holes with exactly one neighbour in `J`. If `K + 1 + ξ ≤ c s / 2`, no formal
polynomial calculus refutation of `PHP(G)` has degree at most `K`.

**Comparison with the source.** The source states, for `Onto-PHP(G)`, multilinear degree
`> c s / 2 - ξ` with the respectful boundary. The multilinear degree of a refutation is at most
its formal degree, so on the formal scale that is `≥ ⌊c s / 2 - ξ⌋ + 1`; the bound here,
`≥ ⌊c s / 2 - ξ⌋`, is one degree weaker (the gap of `one_notMem_cubeDerivableModulo_slack`),
with the ordinary boundary and respectfulness of every edge proved. See the module
documentation. -/
theorem not_refutableInDegree_graphPigeonhole {s c ξ : ℝ} {K : ℕ}
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hK : (K : ℝ) + 1 + ξ ≤ c * s / 2) :
    ¬ RefutableInDegree ((graphPigeonhole G).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) K :=
  not_refutableInDegree_core (H := ∅) (fun _ hc => Or.inl hc) (by simp) hexp hmatch hs hK

/-- **A degree bound after Theorem 5.4 of [MiksaNordstrom2024], for `Onto-PHP(G)`**: the bound of
`not_refutableInDegree_graphPigeonhole` also holds for the onto version when no hole is isolated.
The same comparison with the source applies. -/
theorem not_refutableInDegree_graphOntoPigeonhole {s c ξ : ℝ} {K : ℕ}
    (hhole : ∀ w, ∃ u, G u w = true)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hK : (K : ℝ) + 1 + ξ ≤ c * s / 2) :
    ¬ RefutableInDegree ((graphOntoPigeonhole G).toBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) K :=
  not_refutableInDegree_core (H := univ)
    (fun _ hc => (mem_graphOntoPigeonhole.1 hc).imp_right fun ⟨v, hv⟩ => ⟨v, mem_univ v, hv⟩)
    (fun w _ => hhole w) hexp hmatch hs hK

/-- **A degree bound after Theorem 5.4 of [MiksaNordstrom2024], for `PHP(G)` in the encoding of the
source.** The clauses are encoded as in the source's equation `(2.2)`, with `1` read as false
(`Cslib.Logic.PL.CNF.toDualBoolPolys`), together with the Boolean axioms. The statement is that of
`not_refutableInDegree_graphPigeonhole`, which has `toBoolPolys`: the two systems are exchanged by
`X v ↦ 1 - X v`, which preserves degrees. The same comparison with the source applies; in
particular the bound is one degree weaker than the source's. -/
theorem not_refutableInDegree_graphPigeonhole_dual {s c ξ : ℝ} {K : ℕ}
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hK : (K : ℝ) + 1 + ξ ≤ c * s / 2) :
    ¬ RefutableInDegree ((graphPigeonhole G).toDualBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) K := fun h =>
  not_refutableInDegree_graphPigeonhole hexp hmatch hs hK
    (refutableInDegree_toDualBoolPolys_iff.1 h)

/-- **A degree bound after Theorem 5.4 of [MiksaNordstrom2024], for `Onto-PHP(G)` in the encoding of
the source**: the statement of `not_refutableInDegree_graphPigeonhole_dual` for the onto version
when no hole is isolated, the closest to the source's endpoint (the same comparison). -/
theorem not_refutableInDegree_graphOntoPigeonhole_dual {s c ξ : ℝ} {K : ℕ}
    (hhole : ∀ w, ∃ u, G u w = true)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hK : (K : ℝ) + 1 + ξ ≤ c * s / 2) :
    ¬ RefutableInDegree ((graphOntoPigeonhole G).toDualBoolPolys 𝕜 ++
      boolAxioms {e : Fin m × Fin n // G e.1 e.2 = true} 𝕜) K := fun h =>
  not_refutableInDegree_graphOntoPigeonhole hhole hexp hmatch hs hK
    (refutableInDegree_toDualBoolPolys_iff.1 h)

/-- **A degree bound after Theorem 5.4 of [MiksaNordstrom2024], for `PHP(G)` and `PCR`**, with the
same comparison with the source. -/
theorem not_refutableInDegree_graphPigeonhole_pcr {s c ξ : ℝ} {K : ℕ}
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hK : (K : ℝ) + 1 + ξ ≤ c * s / 2) :
    ¬ RefutableInDegree ((graphPigeonhole G).toPCRPolys 𝕜) K := fun h =>
  not_refutableInDegree_graphPigeonhole hexp hmatch hs hK
    (h.of_pcr fun _ hc => nodup_of_mem_graphPigeonhole hc)

/-- **A degree bound after Theorem 5.4 of [MiksaNordstrom2024], for `Onto-PHP(G)` and `PCR`**, with
the same comparison with the source. -/
theorem not_refutableInDegree_graphOntoPigeonhole_pcr {s c ξ : ℝ} {K : ℕ}
    (hhole : ∀ w, ∃ u, G u w = true)
    (hexp : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      c * #J ≤ #(uniqueNeighbors (fun u v => G u v = true) J) + ξ)
    (hmatch : ∀ J : Finset (Fin m), (#J : ℝ) ≤ s →
      ∃ f : Fin m → Fin n, (∀ u ∈ J, G u (f u) = true) ∧ Set.InjOn f J)
    (hs : 1 ≤ s) (hK : (K : ℝ) + 1 + ξ ≤ c * s / 2) :
    ¬ RefutableInDegree ((graphOntoPigeonhole G).toPCRPolys 𝕜) K := fun h =>
  not_refutableInDegree_graphOntoPigeonhole hhole hexp hmatch hs hK
    (h.of_pcr fun _ hc => nodup_of_mem_graphOntoPigeonhole hc)

end Degree

section Examples

open Cslib.Hypercube

/-- The hole `w` is the vertex `w + 1` of the hypercube `graph 64`; the vertex `0` has no hole. -/
private def holeVertex (w : Fin (2 ^ 64 - 1)) : Fin (2 ^ 64) := ⟨w.val + 1, by omega⟩

private theorem holeVertex_injective : Function.Injective holeVertex := fun a b h =>
  Fin.ext (by simpa [holeVertex] using congrArg Fin.val h)

/-- Pigeon `u` and hole `w` are adjacent when `u` and the vertex `holeVertex w` are adjacent in the
hypercube. -/
private def cubeGraph (u : Fin (2 ^ 64)) (w : Fin (2 ^ 64 - 1)) : Bool :=
  decide ((graph 64).Adj u (holeVertex w))

private theorem cubeGraph_iff {u : Fin (2 ^ 64)} {w : Fin (2 ^ 64 - 1)} :
    cubeGraph u w = true ↔ (graph 64).Adj u (holeVertex w) := by
  simp [cubeGraph]

private theorem card_holes_le (u : Fin (2 ^ 64)) :
    #(univ.filter fun w => cubeGraph u w = true) ≤ 64 :=
  (card_le_card_of_injOn holeVertex (fun w hw => by simpa [cubeGraph_iff] using hw)
    holeVertex_injective.injOn).trans (card_filter_adj 64 u).le

private theorem le_card_holes (u : Fin (2 ^ 64)) :
    63 ≤ #(univ.filter fun w => cubeGraph u w = true) := by
  have h : #(univ.filter ((graph 64).Adj u)) - 1 ≤
      #((univ.filter ((graph 64).Adj u)).erase (⟨0, Nat.two_pow_pos 64⟩ : Fin (2 ^ 64))) := by
    rw [card_erase_eq_ite]
    split_ifs <;> omega
  rw [card_filter_adj] at h
  refine (show 63 ≤ 64 - 1 from le_rfl).trans (h.trans ?_)
  refine (card_le_card (t := (univ.filter fun w => cubeGraph u w = true).image holeVertex)
    fun v hv => ?_).trans card_image_le
  obtain ⟨hv0, hv⟩ := mem_erase.1 hv
  have hv1 : v.val ≠ 0 := fun h0 => hv0 (Fin.ext h0)
  have hlt : v.val - 1 < 2 ^ 64 - 1 := by have := v.isLt; omega
  have hv' : holeVertex ⟨v.val - 1, hlt⟩ = v := Fin.ext (by simp [holeVertex]; omega)
  refine mem_image.2 ⟨⟨v.val - 1, hlt⟩, ?_, hv'⟩
  rw [mem_filter, cubeGraph_iff, hv']
  exact ⟨mem_univ _, by simpa using hv⟩

private theorem card_common_holes_le (u v : Fin (2 ^ 64)) (huv : u ≠ v) :
    #(univ.filter fun w => cubeGraph u w = true ∧ cubeGraph v w = true) ≤ 2 :=
  (card_le_card_of_injOn holeVertex (fun w hw => by simpa [cubeGraph_iff] using hw)
    holeVertex_injective.injOn).trans (card_common_adj_le 64 u v huv)

/-- Every nonempty set of at most sixteen pigeons of the hypercube has more neighbouring holes than
pigeons. -/
private theorem card_succ_le_card_neighbors (T : Finset (Fin (2 ^ 64))) (hT : #T ≤ 16)
    (hne : T.Nonempty) : #T + 1 ≤ #(neighbors (fun u w => cubeGraph u w = true) T) := by
  have h := le_card_neighbors_of_card_common_le (G := fun u w => cubeGraph u w = true)
    (δ := 63) (t := 2) (fun u => le_card_holes u) (fun u v huv => card_common_holes_le u v huv) T
  have h0 : 0 < #T := Finset.card_pos.2 hne
  generalize #T = k at *
  generalize #(neighbors (fun u w => cubeGraph u w = true) T) = N at *
  interval_cases k <;> omega

/-- The vertex of the hypercube of a pigeon: the pigeons are the `2 ^ 64` vertices and one more,
the last pigeon, which is a twin of the vertex `0`. -/
private def vertexOf (u : Fin (2 ^ 64 + 1)) : Fin (2 ^ 64) :=
  if h : u.val < 2 ^ 64 then ⟨u.val, h⟩ else ⟨0, Nat.two_pow_pos 64⟩

/-- The pigeon of a vertex of the hypercube. -/
private def pigeonOf (v : Fin (2 ^ 64)) : Fin (2 ^ 64 + 1) := Fin.castSucc v

/-- The graph of the twin example: a pigeon is adjacent to the holes of its vertex, so the last
pigeon and the pigeon of the vertex `0` have the same holes. -/
private def twinGraph (u : Fin (2 ^ 64 + 1)) (w : Fin (2 ^ 64 - 1)) : Bool :=
  cubeGraph (vertexOf u) w

private theorem vertexOf_val_of_lt {u : Fin (2 ^ 64 + 1)} (h : u.val < 2 ^ 64) :
    (vertexOf u).val = u.val := by
  rw [vertexOf]
  split_ifs
  rfl

private theorem vertexOf_val_of_not_lt {u : Fin (2 ^ 64 + 1)} (h : ¬ u.val < 2 ^ 64) :
    (vertexOf u).val = 0 := by
  rw [vertexOf]
  split_ifs
  rfl

private theorem vertexOf_pigeonOf (v : Fin (2 ^ 64)) : vertexOf (pigeonOf v) = v :=
  Fin.ext (vertexOf_val_of_lt v.isLt)

private theorem vertexOf_last : vertexOf (Fin.last (2 ^ 64)) = ⟨0, Nat.two_pow_pos 64⟩ :=
  Fin.ext (vertexOf_val_of_not_lt (by rw [Fin.val_last]; exact lt_irrefl _))

private theorem eq_pigeonOf {u : Fin (2 ^ 64 + 1)} {v : Fin (2 ^ 64)} (hv : v.val ≠ 0)
    (h : vertexOf u = v) : u = pigeonOf v := by
  by_cases hu : u.val < 2 ^ 64
  · refine Fin.ext ?_
    have := vertexOf_val_of_lt hu
    rw [h] at this
    exact this.symm
  · exact absurd (by have := vertexOf_val_of_not_lt hu; rwa [h] at this) hv

/-- Only the vertex `0` has two pigeons, so a set of pigeons has at most one more pigeon than
vertices. -/
private theorem card_le_card_image_vertexOf (J : Finset (Fin (2 ^ 64 + 1))) :
    #J ≤ #(J.image vertexOf) + 1 := by
  have h1 : J.erase (Fin.last _) ⊆ (J.image vertexOf).image pigeonOf := fun u hu => by
    obtain ⟨hne, huJ⟩ := mem_erase.1 hu
    refine mem_image.2 ⟨vertexOf u, mem_image_of_mem _ huJ, Fin.ext ?_⟩
    have : u.val < 2 ^ 64 := lt_of_le_of_ne (Nat.lt_succ_iff.1 u.isLt) fun h => hne (Fin.ext h)
    exact vertexOf_val_of_lt this
  have h2 := card_le_card h1
  have h3 : #((J.image vertexOf).image pigeonOf) ≤ #(J.image vertexOf) := card_image_le
  have h4 : #J - 1 ≤ #(J.erase (Fin.last (2 ^ 64))) := by
    rw [card_erase_eq_ite]
    split_ifs <;> omega
  omega

private theorem twin_hole (w : Fin (2 ^ 64 - 1)) : ∃ u, twinGraph u w = true :=
  ⟨pigeonOf (finFlip (holeVertex w) ⟨0, by norm_num⟩), by
    simpa [twinGraph, vertexOf_pigeonOf] using cubeGraph_iff.2
      ⟨⟨0, by norm_num⟩, (finFlip_finFlip (holeVertex w) ⟨0, by norm_num⟩).symm⟩⟩

/-- Every set of at most sixteen pigeons has at least `32 |J| - 96` boundary holes: the vertices
of `J` have at least `32` boundary holes each, and the twin pigeons may lose those of the vertex
`0` (at most `64`) and count twice. -/
private theorem twin_expansion (J : Finset (Fin (2 ^ 64 + 1))) (hJ : #J ≤ 16) :
    32 * #J ≤ #(uniqueNeighbors (fun u w => twinGraph u w = true) J) + 96 := by
  have hJ' : #(J.image vertexOf) ≤ 16 := card_image_le.trans hJ
  have hU := le_card_uniqueNeighbors_of_card_common_le
    (G := fun u w => cubeGraph u w = true) (c := 64) (δ := 63) (t := 2) (k := 16)
    (fun u => card_holes_le u) (fun u => le_card_holes u)
    (fun u v huv => card_common_holes_le u v huv) (S := J.image vertexOf) (by exact_mod_cast hJ')
  have hU' : 32 * #(J.image vertexOf) ≤
      #(uniqueNeighbors (fun u w => cubeGraph u w = true) (J.image vertexOf)) := by
    have : (32 : ℝ) * #(J.image vertexOf) ≤
        #(uniqueNeighbors (fun u w => cubeGraph u w = true) (J.image vertexOf)) := by
      push_cast at hU
      exact (le_of_eq (by norm_num)).trans hU
    exact_mod_cast this
  set N₀ : Finset (Fin (2 ^ 64 - 1)) :=
    univ.filter fun w => cubeGraph ⟨0, Nat.two_pow_pos 64⟩ w = true with hN₀
  have hsub : uniqueNeighbors (fun u w => cubeGraph u w = true) (J.image vertexOf) \ N₀ ⊆
      uniqueNeighbors (fun u w => twinGraph u w = true) J := fun w hw => by
    obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
    obtain ⟨v, hv, hvw, huniq⟩ := mem_uniqueNeighbors_iff.1 hw1
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    have hv0 : (vertexOf u).val ≠ 0 := fun h0 => hw2 (by
      rw [hN₀, mem_filter]
      exact ⟨mem_univ _, by
        have : vertexOf u = ⟨0, Nat.two_pow_pos 64⟩ := Fin.ext h0
        simpa [this] using hvw⟩)
    refine mem_uniqueNeighbors_iff.2 ⟨u, hu, hvw, fun u' hu' hu'w => ?_⟩
    have := huniq _ (mem_image_of_mem _ hu') hu'w
    exact (eq_pigeonOf hv0 this).trans (eq_pigeonOf hv0 rfl).symm
  have hN : #N₀ ≤ 64 := card_holes_le _
  have h1 := le_card_sdiff N₀ (uniqueNeighbors (fun u w => cubeGraph u w = true) (J.image vertexOf))
  have h2 := card_le_card hsub
  have h3 := card_le_card_image_vertexOf J
  omega

/-- Every set of at most sixteen pigeons can be matched into the holes. -/
private theorem twin_match (J : Finset (Fin (2 ^ 64 + 1))) (hJ : #J ≤ 16) :
    ∃ f : Fin (2 ^ 64 + 1) → Fin (2 ^ 64 - 1), (∀ u ∈ J, twinGraph u (f u) = true) ∧
      Set.InjOn f J := by
  classical
  obtain ⟨f, hf, hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
    (fun u : J => univ.filter fun w => twinGraph u w = true)).1 fun S => by
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    have hS16 : #S ≤ 16 := (card_le_univ S).trans (by simpa using hJ)
    set S₂ : Finset (Fin (2 ^ 64 + 1)) := S.map (Function.Embedding.subtype _) with hS₂
    have hT : S₂.image vertexOf = S.image fun u => vertexOf u.val := by
      ext v
      simp [hS₂]
    have hc := card_le_card_image_vertexOf S₂
    rw [hT, hS₂, card_map] at hc
    have hTne : (S.image fun u => vertexOf u.val).Nonempty := (hS.image _)
    have hTle : #(S.image fun u => vertexOf u.val) ≤ 16 := card_image_le.trans hS16
    have h1 := card_succ_le_card_neighbors _ hTle hTne
    refine (hc.trans h1).trans (card_le_card fun w hw => ?_)
    obtain ⟨v, hv, hvw⟩ := mem_neighbors.1 hw
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
    exact mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨mem_univ _, hvw⟩⟩
  refine ⟨fun u => if h : u ∈ J then f ⟨u, h⟩ else ⟨0, by norm_num⟩, fun u hu => ?_,
    fun a ha b hb hab => ?_⟩
  · simpa [hu] using (mem_filter.1 (hmem ⟨u, hu⟩)).2
  · have ha' : a ∈ J := ha
    have hb' : b ∈ J := hb
    simp only [ha', hb', dite_true] at hab
    exact congrArg Subtype.val (hf hab)

/-- **A checked instance of the degree bound with positive slack, at a degree equal to the largest
clause width.** The pigeons are the `2 ^ 64` vertices of the hypercube `graph 64` and one more
pigeon, a twin of the vertex `0`; the holes are the other `2 ^ 64 - 1` vertices, and a pigeon is
adjacent to the holes next to its vertex. There are two pigeons too many, so `Onto-PHP` of the graph
is unsatisfiable. Every vertex has `63` or `64` holes, every two vertices have at most two holes in
common, and every nonempty set of at most `16` vertices has more holes than vertices, so every set
of at most `16` pigeons can be matched into the holes (Hall's theorem) and has at least
`32 |J| - 96` boundary holes (`le_card_uniqueNeighbors_of_card_common_le`). Positive slack is
necessary: the two twin pigeons have the same holes, so that set of two has no boundary hole (see
the example below) and `c |J| ≤ |∂J| + ξ` forces `ξ ≥ 2 c`. For `s = 16`, `c = 32`, `ξ = 96` and
`K = 65` the hypothesis `K + 1 + ξ ≤ c s / 2` holds (`162 ≤ 256`), and every clause has at most `65`
literals (a pigeon clause has at most `64`; the onto clause of a hole next to the vertex `0` has
`64` cube neighbours and the twin, `65` literals), so no input clause is excluded by its width: over
`ZMod 2`, in the encoding of the source, no polynomial calculus refutation of the formula has degree
at most `65`. -/
example : ¬ RefutableInDegree ((graphOntoPigeonhole twinGraph).toDualBoolPolys (ZMod 2) ++
    boolAxioms {e : Fin (2 ^ 64 + 1) × Fin (2 ^ 64 - 1) // twinGraph e.1 e.2 = true}
      (ZMod 2)) 65 :=
  not_refutableInDegree_graphOntoPigeonhole_dual (s := 16) (c := 32) (ξ := 96) (K := 65)
    twin_hole (fun J hJ => by exact_mod_cast twin_expansion J (by exact_mod_cast hJ))
    (fun J hJ => twin_match J (by exact_mod_cast hJ)) (by norm_num) (by norm_num)

/-- The twin pigeons have the same holes, so no hole is adjacent to exactly one of them: the set of
the two has no boundary hole, which is why the example needs positive slack. -/
example : uniqueNeighbors (fun u w => twinGraph u w = true)
    ({pigeonOf ⟨0, Nat.two_pow_pos 64⟩, Fin.last (2 ^ 64)} : Finset (Fin (2 ^ 64 + 1))) = ∅ := by
  refine eq_empty_of_forall_notMem fun w hw => ?_
  obtain ⟨i, hi, hiw, huniq⟩ := mem_uniqueNeighbors_iff.1 hw
  have hne : pigeonOf ⟨0, Nat.two_pow_pos 64⟩ ≠ Fin.last (2 ^ 64) := fun h => by
    have := congrArg Fin.val h
    rw [Fin.val_last] at this
    exact (Nat.two_pow_pos 64).ne this
  have hsame : twinGraph (Fin.last (2 ^ 64)) w =
      twinGraph (pigeonOf ⟨0, Nat.two_pow_pos 64⟩) w := by
    rw [twinGraph, twinGraph, vertexOf_last, vertexOf_pigeonOf]
  rcases mem_insert.1 hi with rfl | hi'
  · exact hne (huniq _ (mem_insert_of_mem (mem_singleton_self _)) (hsame.trans hiw)).symm
  · obtain rfl := mem_singleton.1 hi'
    exact hne (huniq _ (mem_insert_self _ _) (hsame.symm.trans hiw))

example : ¬ (graphOntoPigeonhole twinGraph).Satisfiable :=
  not_satisfiable_graphOntoPigeonhole twinGraph (by norm_num)

end Examples

end Cslib.Logic.PL.PC
