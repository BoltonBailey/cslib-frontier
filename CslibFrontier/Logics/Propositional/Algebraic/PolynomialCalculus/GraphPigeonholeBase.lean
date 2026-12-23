/-
Copyright (c) 2026 Vincent Palma, Olivia Daniels. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Palma, Olivia Daniels
-/

module
-- upstream: candidate

public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ClauseCube
public import CslibFrontier.Logics.Propositional.Algebraic.PolynomialCalculus.ExpansionReduction
public import CslibFrontier.Logics.Propositional.Pigeonhole.Graph

/-!
# The clustered representation of the graph pigeonhole formula

The clustered representations of the graph pigeonhole formulas of
[Mikša and Nordström, Section 5][MiksaNordstrom2024] share the variables (the edges of the graph),
the left clusters (the pigeon axioms), the right neighbours of a pigeon (its holes) and the hole
axioms in the background. They differ in the right clusters of the variables (the hole of the edge
for `PHP(G)` and `Onto-PHP(G)`, the holes of the pigeon for `FPHP(G)`) and in the rest of the
background (the onto axioms, the functionality axioms). This file defines the common part
`Cslib.Logic.PL.PC.graphPigeonholeBase` and the facts about it that do not depend on those two
choices.

## Main definitions

* `Cslib.Logic.PL.PC.graphPigeonholeBase`: the clustered representation with given right clusters
  and extra background.

## Main results

* `Cslib.Logic.PL.PC.graphPigeonholeBase_isCompatible`: the pigeon axioms depend only on the
  variables of their own pigeon.
* `Cslib.Logic.PL.PC.graphPigeonholeBase_boundary`: the boundary of a set of pigeons is the set of
  its unique-neighbour holes.
* `Cslib.Logic.PL.PC.evalCubeHom_mem_of_mem_graphPigeonhole`: the function of every clause of
  `PHP(G)` is an axiom or a hole axiom.

## References

* [M. Mikša, J. Nordström, *A generalized method for proving polynomial calculus degree lower
  bounds*][MiksaNordstrom2024], Section 5
-/

@[expose] public section

namespace Cslib.Logic.PL.PC

open Finset Cslib.BitString Cslib.Bipartite Cslib.Logic.PL.CNF Cslib.Logic.PL.Algebraic

variable {m n : ℕ} {𝕜 : Type*} [CommRing 𝕜] {G : Fin m → Fin n → Bool}

/-- The clustered representation of the pigeon axioms and hole axioms of the graph `G`, with the
given right clusters of the variables (the edges of `G`) and the given extra background. The left
cluster of a pigeon `u` is its pigeon axiom, the right neighbours of `u` are its holes, and the
background is the hole axioms of every two distinct pigeons and every hole they share, together
with `extra`. Axioms are functions on the cube. -/
noncomputable def graphPigeonholeBase (G : Fin m → Fin n → Bool) (𝕜 : Type*) [CommRing 𝕜]
    (clusters : {e : Fin m × Fin n // G e.1 e.2 = true} → Finset (Fin n))
    (extra : Set (({e : Fin m × Fin n // G e.1 e.2 = true} → Bool) → 𝕜)) :
    ClusteredAxioms 𝕜 {e : Fin m × Fin n // G e.1 e.2 = true} (Fin m) (Fin n) where
  axioms u := {evalCubeHom _ 𝕜 ((graphPigeonClause G u).toBoolPoly 𝕜)}
  background :=
    {f | ∃ (a a' : Fin m) (w : Fin n) (ha : G a w = true) (ha' : G a' w = true), a ≠ a' ∧
        f = evalCubeHom _ 𝕜 ((graphHoleClause G a a' w ha ha').toBoolPoly 𝕜)} ∪ extra
  clusters := clusters
  nbrs u := {v | G u v = true}

variable {clusters : {e : Fin m × Fin n // G e.1 e.2 = true} → Finset (Fin n)}
  {extra : Set (({e : Fin m × Fin n // G e.1 e.2 = true} → Bool) → 𝕜)}

@[simp] theorem graphPigeonholeBase_clusters :
    (graphPigeonholeBase G 𝕜 clusters extra).clusters = clusters := rfl

@[simp] theorem mem_nbrs_graphPigeonholeBase (u : Fin m) (v : Fin n) :
    v ∈ (graphPigeonholeBase G 𝕜 clusters extra).nbrs u ↔ G u v = true := by
  simp [graphPigeonholeBase]

/-- The pigeon axioms depend only on the variables of their own pigeon, when every right cluster
of a variable is a neighbour of its pigeon. -/
theorem graphPigeonholeBase_isCompatible (hcl : ∀ e, ∀ v ∈ clusters e, G e.val.1 v = true) :
    (graphPigeonholeBase G 𝕜 clusters extra).IsCompatible := by
  intro u f hf x y hxy
  obtain rfl := Set.mem_singleton_iff.1 hf
  have key : ∀ v (h : G u v = true), x ⟨(u, v), h⟩ = y ⟨(u, v), h⟩ := fun v h =>
    hxy ⟨(u, v), h⟩ fun v' hv' => by simpa [graphPigeonholeBase] using hcl _ v' hv'
  have : (graphPigeonClause G u).eval x = (graphPigeonClause G u).eval y := by
    rw [Bool.eq_iff_iff, eval_graphPigeonClause, eval_graphPigeonClause]
    simp only [key]
  rw [evalCubeHom_toBoolPoly_apply, evalCubeHom_toBoolPoly_apply, this]

/-- The boundary of a set of pigeons is the set of its unique-neighbour holes. -/
theorem graphPigeonholeBase_boundary (J : Finset (Fin m)) :
    (graphPigeonholeBase G 𝕜 clusters extra).boundary J =
      uniqueNeighbors (fun u v => G u v = true) J := by
  ext v
  rw [ClusteredAxioms.boundary, mem_uniqueNeighbors_iff, mem_uniqueNeighbors_iff]
  simp

/-- The function of every clause of `PHP(G)` is an axiom or a hole axiom of the representation. -/
theorem evalCubeHom_mem_of_mem_graphPigeonhole
    {c : Clause {e : Fin m × Fin n // G e.1 e.2 = true}} (hc : c ∈ graphPigeonhole G) :
    evalCubeHom _ 𝕜 (c.toBoolPoly 𝕜) ∈ (graphPigeonholeBase G 𝕜 clusters extra).background ∪
      ⋃ u, (graphPigeonholeBase G 𝕜 clusters extra).axioms u := by
  rcases mem_graphPigeonhole.1 hc with ⟨u, rfl⟩ | ⟨u, u', v, hu, hu', hlt, rfl⟩
  · exact Or.inr (Set.mem_iUnion.2 ⟨u, rfl⟩)
  · exact Or.inl (Or.inl ⟨u, u', v, hu, hu', hlt.ne, rfl⟩)

end Cslib.Logic.PL.PC
