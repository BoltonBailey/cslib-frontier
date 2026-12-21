/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.GameTheory.Graphical.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import CslibFrontier.Foundations.Analysis.Convex.MaxEntropy
import CslibFrontier.Foundations.Analysis.Convex.StdSimplex
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.TreeSide
import CslibFrontier.GameTheory.Graphical.TreeNash
import CslibFrontier.Tactic.SumRing
import Mathlib.Geometry.Convex.ConvexSpace.Barycenter
import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Order.Compact

/-!
# Local Markov networks and tree correlated equilibria for graphical games

This module formalizes [Kearns2007], §§7.4.2–7.4.3 (Definition 7.11, Lemma 7.12, Theorems 7.13 and
7.14, pp. 172–175), characterizing correlated equilibria of graphical games via local Markov
networks and the polynomial-size local linear program on trees.

## Boundary-support subtlety for Lemma 7.12 and Theorem 7.13

In [Kearns2007], §7.4.2 (pp. 172–174), Lemma 7.12 and Theorem 7.13 are stated without a positivity
hypothesis on the joint distribution `P`. That unguarded statement is **false** at zero-support
boundary distributions on non-chordal graphs: on the 4-cycle `C₄` (`SimpleGraph.cycleGraph 4`) with
binary actions `Bool`, there is a `{0, 1}`-payoff graphical game `M` and a correlated equilibrium
`σ` (uniform on the four Hamming-weight-1 profiles) such that *every* `τ` with
`M.ExpectedPayoffEquiv τ σ` equals `σ`, yet `σ` is not representable as a local Markov network on
`C₄` even with nonnegative potentials `ψ_i ≥ 0`
(`exists_ce_not_expectedPayoffEquiv_isLocalMarkovNetwork_cycle4`,
`exists_not_localNeighborhoodEquiv_isLocalMarkovNetwork_cycle4`).

Accordingly, this module establishes all four facets faithfully:
1. **Definition 7.11 (p. 172):** `IsLocalMarkovNetwork` (nonnegative potentials `ψ_i ≥ 0`,
   partition function `Z > 0`) and its strictly positive refinement
   `IsPositiveLocalMarkovNetwork` (`ψ_i > 0`), with normalized/unnormalized equivalence and
   complete-graph universality (`isLocalMarkovNetwork_top`).
2. **Checked `C₄` counterexample:** refutes the literal unguarded forms of Lemma 7.12 and
   Theorem 7.13 at zero-support boundary distributions.
3. **Positive-support Lemma 7.12 & Theorem 7.13 and general `ε`-approximation:**
   * When `σ` admits a strictly positive local-neighborhood equivalent representative (in particular
     whenever `∀ s, 0 < σ.weights s`), maximizing Shannon entropy over
     `{τ | LocalNeighborhoodEquiv G τ σ}` yields an exact strictly positive local Markov network
     `τ` with `LocalNeighborhoodEquiv G τ σ`
     (`exists_isPositiveLocalMarkovNetwork_of_exists_pos`), and preserves correlated equilibria and
     expected payoffs (`GraphicalGame.exists_isPositiveLocalMarkovNetwork_ce_of_exists_pos`).
   * For **every** finite graphical game `M`, **every** correlated equilibrium `σ` (zeros allowed),
     and **every** `ε > 0`, mixing with the uniform distribution yields a strictly positive local
     Markov network `τ` that is an `ε`-correlated equilibrium with expected payoffs and local
     neighborhood marginals within `ε` of `σ`
     (`exists_isPositiveLocalMarkovNetwork_neighborhoodMarginal_approx`,
     `GraphicalGame.exists_isPositiveLocalMarkovNetwork_isApproxCorrelatedEquilibrium`).
4. **Unconditional tree Markov networks and exact Theorem 7.14 (pp. 174–175):**
   * On any finite tree `hT : G.IsTree` (zeros allowed, **no** positivity hypothesis), junction-tree
     lifting constructs from any locally normalized, edge-consistent marginal family `q` a global
     joint distribution `σ` that is a nonnegative local Markov network on `G` with exact marginals
     `neighborhoodMarginal G σ i u = q i u` (`treeLift_exists_isLocalMarkovNetwork`).
   * As immediate corollaries, Lemma 7.12 and Theorem 7.13 hold **unconditionally** (without
     positivity) on all finite trees (`exists_isLocalMarkovNetwork_of_isTree`,
     `GraphicalGame.exists_isLocalMarkovNetwork_ce_of_isTree`).
   * **Theorem 7.14 (p. 175):** on any finite tree graphical game `(G, M)`, the local LP constraints
     (`GraphicalGame.IsLocalCorrelatedEquilibrium`, equivalently edge-consistent local CE
     constraints) are sound and complete for global correlated equilibria, preserving every
     player's expected payoff and every local linear objective such as social welfare
     (`GraphicalGame.exists_isCorrelatedEquilibrium_of_isLocalCorrelatedEquilibrium`,
     `GraphicalGame.isLocalCorrelatedEquilibrium_iff_exists_isCorrelatedEquilibrium`), with
     `M.tableEntries ≤ Fintype.card ι * m ^ (d + 1)` variables, at most `Fintype.card ι * m ^ 2`
     local CE inequalities, and at most `2 * (Fintype.card ι - 1) * m ^ 2` directed
     edge-consistency equations (`GraphicalGame.treeLocalCE_size_bounds`). Machine LP solver
     running-time bounds remain separate.

## Main definitions

* `Cslib.GameTheory.IsLocalMarkovNetwork`, `Cslib.GameTheory.IsPositiveLocalMarkovNetwork`:
  local Markov networks on `G` ([Kearns2007], Definition 7.11, p. 172).
* `Cslib.GameTheory.edgeMarginal`, `Cslib.GameTheory.IsEdgeConsistent`,
  `Cslib.GameTheory.restrictMarginal`, `Cslib.GameTheory.IsIntersectionConsistent`,
  `Cslib.GameTheory.IsLocalDistribution`: local neighborhood marginals and consistency constraints.
* `Cslib.GameTheory.GraphicalGame.SatisfiesLocalCE`,
  `Cslib.GameTheory.GraphicalGame.IsLocalCorrelatedEquilibrium`: Kearns's local correlated
  equilibrium linear program ([Kearns2007], §7.4.3, constraints (i)–(iii), p. 175).

## Main results

* `Cslib.GameTheory.exists_ce_not_expectedPayoffEquiv_isLocalMarkovNetwork_cycle4`,
  `Cslib.GameTheory.exists_not_localNeighborhoodEquiv_isLocalMarkovNetwork_cycle4`: boundary
  counterexample on `C₄` refuting unguarded Lemma 7.12 and Theorem 7.13.
* `Cslib.GameTheory.exists_isPositiveLocalMarkovNetwork_of_exists_pos`,
  `Cslib.GameTheory.GraphicalGame.exists_isPositiveLocalMarkovNetwork_ce_of_exists_pos`:
  positive-support Lemma 7.12 and Theorem 7.13 via maximum entropy.
* `Cslib.GameTheory.exists_isPositiveLocalMarkovNetwork_neighborhoodMarginal_approx`,
  `Cslib.GameTheory.GraphicalGame.exists_isPositiveLocalMarkovNetwork_isApproxCorrelatedEquilibrium`
  (`ε`-approximate Markov network closure for arbitrary distributions and correlated equilibria).
* `Cslib.GameTheory.treeLift_exists_isLocalMarkovNetwork`,
  `Cslib.GameTheory.exists_isLocalMarkovNetwork_of_isTree`,
  `Cslib.GameTheory.GraphicalGame.exists_isLocalMarkovNetwork_ce_of_isTree`: unconditional
  junction-tree lifting and local Markov network representation on all finite trees.
* `Cslib.GameTheory.GraphicalGame.exists_isCorrelatedEquilibrium_of_isLocalCorrelatedEquilibrium`,
  `Cslib.GameTheory.GraphicalGame.isLocalCorrelatedEquilibrium_iff_exists_isCorrelatedEquilibrium`,
  `Cslib.GameTheory.GraphicalGame.treeLocalCE_size_bounds`: soundness, completeness, and
  polynomial LP size for tree correlated equilibria ([Kearns2007], Theorem 7.14, p. 175).

## References

* [M. Kearns, *Graphical Games*, Chapter 7 of *Algorithmic Game Theory*][Kearns2007]
-/

public section

namespace Cslib.GameTheory

open Finset Function
open Cslib.ForMathlib.Convexity.StdSimplex (pos_of_isMaxOn_shannonEntropy
  exists_dual_exp_of_isMaxOn_shannonEntropy_fiber)

/-! ### Private utilities on finite standard simplices -/

private theorem neighborhoodMarginal_eq_sum {ι : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] (G : SimpleGraph ι)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (i : ι)
    [DecidableEq (∀ j : ClosedNeighborhood G i, S j.val)]
    (u : ∀ j : ClosedNeighborhood G i, S j.val) :
    neighborhoodMarginal G σ i u =
      ∑ s : (∀ k, S k),
        if (fun j : ClosedNeighborhood G i => s j.val) = u then σ.weights s else 0 := by
  rw [neighborhoodMarginal_def, Finsupp.sum_fintype]
  intro s
  split_ifs <;> rfl

private theorem sum_mul_local_eq_sum_neighborhoodMarginal {ι : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (i : ι)
    (f : (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) :
    σ.weights.sum (fun s w => w * f (fun j => s j.val)) =
      ∑ u : (∀ j : ClosedNeighborhood G i, S j.val), neighborhoodMarginal G σ i u * f u := by
  classical
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  simp_rw [neighborhoodMarginal_eq_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  simp only [ite_mul, zero_mul,
    sum_ite_eq univ (fun j : ClosedNeighborhood G i => s j.val) (fun u => σ.weights s * f u),
    mem_univ, ↓reduceIte]

private theorem sum_ite_neighborhoodMarginal {ι : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (i : ι)
    (p : (∀ j : ClosedNeighborhood G i, S j.val) → Prop) [DecidablePred p] :
    (∑ u, if p u then neighborhoodMarginal G σ i u else 0) =
      ∑ s : (∀ j, S j), if p (fun j => s j.val) then σ.weights s else 0 := by
  have h := sum_mul_local_eq_sum_neighborhoodMarginal G σ i (fun u => if p u then 1 else 0)
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at h
  simpa only [mul_ite, mul_one, mul_zero] using h.symm

private theorem neighborhoodMarginal_nonneg {ι : Type*} {S : ι → Type*}
    [Finite ι] [∀ i, Finite (S i)] (G : SimpleGraph ι)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (i : ι)
    (u : ∀ j : ClosedNeighborhood G i, S j.val) :
    0 ≤ neighborhoodMarginal G σ i u := by
  classical
  have := Fintype.ofFinite ι
  have := fun k => Fintype.ofFinite (S k)
  rw [neighborhoodMarginal_eq_sum]
  exact sum_nonneg fun s _ => by split_ifs <;> [exact σ.weights_nonneg s; exact le_rfl]

private theorem sum_neighborhoodMarginal {ι : Type*} {S : ι → Type*}
    [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)] (G : SimpleGraph ι) [DecidableRel G.Adj]
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (i : ι) :
    ∑ u : (∀ j : ClosedNeighborhood G i, S j.val), neighborhoodMarginal G σ i u = 1 := by
  have h := sum_mul_local_eq_sum_neighborhoodMarginal G σ i (fun _ => (1 : ℝ))
  simp only [mul_one] at h
  rw [← h, σ.total]

private theorem neighborhoodMarginal_le_one {ι : Type*} {S : ι → Type*}
    [Finite ι] [∀ i, Finite (S i)] (G : SimpleGraph ι)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (i : ι)
    (u : ∀ j : ClosedNeighborhood G i, S j.val) :
    neighborhoodMarginal G σ i u ≤ 1 := by
  classical
  have := Fintype.ofFinite ι
  have := fun k => Fintype.ofFinite (S k)
  rw [← sum_neighborhoodMarginal G σ i]
  exact single_le_sum (fun v _ => neighborhoodMarginal_nonneg G σ i v) (mem_univ u)

private theorem neighborhoodMarginal_convexCombPair {ι : Type*} {S : ι → Type*}
    [Finite ι] [∀ i, Finite (S i)] (G : SimpleGraph ι)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (σ₁ σ₂ : Convexity.StdSimplex ℝ (∀ i, S i)) (i : ι)
    (u : ∀ j : ClosedNeighborhood G i, S j.val) :
    neighborhoodMarginal G (Convexity.convexCombPair a b ha hb hab σ₁ σ₂) i u =
      a * neighborhoodMarginal G σ₁ i u + b * neighborhoodMarginal G σ₂ i u := by
  classical
  have := Fintype.ofFinite ι
  have := fun k => Fintype.ofFinite (S k)
  sum_ring [neighborhoodMarginal_eq_sum, Convexity.StdSimplex.weights_convexCombPair,
    FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← sum_filter]

/-! ### 1. Local Markov networks ([Kearns2007], Definition 7.11, p. 172) -/

section LocalMarkovNetwork

variable {ι : Type*} {S : ι → Type*}

/-- A joint distribution `σ` is representable as a **local Markov network** with graph `G`
([Kearns2007], Definition 7.11, p. 172) if there exist nonnegative local potential functions
`ψ i : (∀ j : ClosedNeighborhood G i, S j.1) → ℝ` (`0 ≤ ψ i u`) and a positive normalization
constant `Z > 0` such that `σ.weights s = (∏ i, ψ i (fun j => s j.1)) / Z` for every profile `s`.
-/
@[expose] def IsLocalMarkovNetwork [Fintype ι] (G : SimpleGraph ι)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) : Prop :=
  ∃ (ψ : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) (Z : ℝ),
    (∀ i u, 0 ≤ ψ i u) ∧ 0 < Z ∧
      ∀ s : (∀ i, S i), σ.weights s = (∏ i : ι, ψ i (fun j => s j.val)) / Z

/-- A joint distribution `σ` is representable as a **strictly positive local Markov network** with
graph `G` if its potentials in Definition 7.11 ([Kearns2007], p. 172) are everywhere strictly
positive (`0 < ψ i u`). -/
@[expose] def IsPositiveLocalMarkovNetwork [Fintype ι] (G : SimpleGraph ι)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) : Prop :=
  ∃ (ψ : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) (Z : ℝ),
    (∀ i u, 0 < ψ i u) ∧ 0 < Z ∧
      ∀ s : (∀ i, S i), σ.weights s = (∏ i : ι, ψ i (fun j => s j.val)) / Z

theorem IsPositiveLocalMarkovNetwork.isLocalMarkovNetwork [Fintype ι] {G : SimpleGraph ι}
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)} (h : IsPositiveLocalMarkovNetwork G σ) :
    IsLocalMarkovNetwork G σ := by
  obtain ⟨ψ, Z, hpos, hZ, hfac⟩ := h
  exact ⟨ψ, Z, fun i u => (hpos i u).le, hZ, hfac⟩

theorem IsPositiveLocalMarkovNetwork.weights_pos [Fintype ι] {G : SimpleGraph ι}
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)} (h : IsPositiveLocalMarkovNetwork G σ)
    (s : ∀ i, S i) :
    0 < σ.weights s := by
  obtain ⟨ψ, Z, hpos, hZ, hfac⟩ := h
  rw [hfac s]
  exact div_pos (prod_pos fun i _ => hpos i _) hZ

/-- On finite action sets, any nonzero normalization constant `Z ≠ 0` in a product factorization
`σ.weights s = (∏ i, ψ i _) / Z` is uniquely determined as the partition function
`∑ s, ∏ i, ψ i (fun j => s j.1)` ([Kearns2007], Definition 7.11, p. 172). -/
theorem partition_eq_of_weights_eq_prod_div [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
    {G : SimpleGraph ι} {σ : Convexity.StdSimplex ℝ (∀ i, S i)}
    {ψ : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ} {Z : ℝ} (hZ : Z ≠ 0)
    (hfac : ∀ s : (∀ i, S i), σ.weights s = (∏ i : ι, ψ i (fun j => s j.val)) / Z) :
    Z = ∑ s : (∀ i, S i), ∏ i : ι, ψ i (fun j => s j.val) := by
  have hsum : (1 : ℝ) = (∑ s : (∀ i, S i), ∏ i : ι, ψ i (fun j => s j.val)) / Z := by
    rw [← σ.total_of_fintype, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun s _ => by rw [hfac s, div_eq_mul_inv]
  rwa [eq_div_iff hZ, one_mul] at hsum

private theorem exists_prod_div_iff_exists_prod [Fintype ι] {G : SimpleGraph ι}
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)} (P : ℝ → Prop)
    (hdiv : ∀ x Z, P x → 0 < Z → P (x / Z)) :
    (∃ (ψ : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) (Z : ℝ),
      (∀ i u, P (ψ i u)) ∧ 0 < Z ∧
        ∀ s : (∀ i, S i), σ.weights s = (∏ i : ι, ψ i (fun j => s j.val)) / Z) ↔
      ∃ ψ : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ,
        (∀ i u, P (ψ i u)) ∧ ∀ s : (∀ i, S i), σ.weights s = ∏ i : ι, ψ i (fun j => s j.val) := by
  classical
  constructor
  · rintro ⟨ψ, Z, hP, hZ, hfac⟩
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      refine ⟨fun i u => if i = i₀ then ψ i u / Z else ψ i u, fun i u => ?_, fun s => ?_⟩
      · dsimp only
        split_ifs
        · exact hdiv _ _ (hP i u) hZ
        · exact hP i u
      · rw [hfac s, ← mul_prod_erase univ (fun i => ψ i (fun j => s j.val)) (mem_univ i₀),
          ← mul_prod_erase univ (fun i => if i = i₀ then ψ i (fun j => s j.val) / Z
            else ψ i (fun j => s j.val)) (mem_univ i₀)]
        simp only [↓reduceIte, div_mul_eq_mul_div]
        congr 1
        refine congrArg (ψ i₀ _ * ·) (prod_congr rfl fun i hi => ?_)
        simp [ne_of_mem_erase hi]
    · have : IsEmpty ι := not_nonempty_iff.mp hι
      exact ⟨ψ, hP, fun s => by
        rw [Convexity.StdSimplex.weights_apply_eq_one, Fintype.prod_empty]⟩
  · rintro ⟨ψ, hP, hfac⟩
    exact ⟨ψ, 1, hP, zero_lt_one, fun s => by rw [hfac s, div_one]⟩

/-- Absorbing `Z⁻¹` into a single vertex's potential (or using the empty product when `ι` is empty)
yields an equivalent unnormalized factorization for `IsLocalMarkovNetwork`. -/
theorem isLocalMarkovNetwork_iff_exists_prod [Fintype ι] {G : SimpleGraph ι}
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)} :
    IsLocalMarkovNetwork G σ ↔
      ∃ ψ : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ,
        (∀ i u, 0 ≤ ψ i u) ∧ ∀ s : (∀ i, S i), σ.weights s = ∏ i : ι, ψ i (fun j => s j.val) :=
  exists_prod_div_iff_exists_prod (0 ≤ ·) fun _ _ hx hZ => div_nonneg hx hZ.le

/-- Unnormalized characterization of `IsPositiveLocalMarkovNetwork`. -/
theorem isPositiveLocalMarkovNetwork_iff_exists_prod [Fintype ι] {G : SimpleGraph ι}
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)} :
    IsPositiveLocalMarkovNetwork G σ ↔
      ∃ ψ : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ,
        (∀ i u, 0 < ψ i u) ∧ ∀ s : (∀ i, S i), σ.weights s = ∏ i : ι, ψ i (fun j => s j.val) :=
  exists_prod_div_iff_exists_prod (0 < ·) fun _ _ hx hZ => div_pos hx hZ

/-- Adding edges preserves representability as a local Markov network. -/
theorem IsLocalMarkovNetwork.mono [Fintype ι] {G H : SimpleGraph ι} (hGH : G ≤ H)
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)} (h : IsLocalMarkovNetwork G σ) :
    IsLocalMarkovNetwork H σ := by
  obtain ⟨ψ, Z, hnn, hZ, hfac⟩ := h
  refine ⟨fun i u => ψ i fun j => u ⟨j.val, j.property.imp id (fun hadj => hGH hadj)⟩, Z,
    fun i u => hnn i _, hZ, fun s => hfac s⟩

/-- Every joint distribution is representable as a local Markov network on the complete graph `⊤`
([Kearns2007], §7.4.2 remark after Definition 7.11, p. 172). -/
theorem isLocalMarkovNetwork_top [Fintype ι] (σ : Convexity.StdSimplex ℝ (∀ i, S i)) :
    IsLocalMarkovNetwork (⊤ : SimpleGraph ι) σ := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    rw [isLocalMarkovNetwork_iff_exists_prod]
    let fullOf : ∀ i (u : ∀ j : ClosedNeighborhood (⊤ : SimpleGraph ι) i, S j.val), (∀ k, S k) :=
      fun i u k => u ⟨k, if hki : k = i then Or.inl hki
        else Or.inr ((SimpleGraph.top_adj i k).mpr (Ne.symm hki))⟩
    refine ⟨fun i u => if i = i₀ then σ.weights (fullOf i u) else 1, fun i u => ?_, fun s => ?_⟩
    · dsimp only
      split_ifs
      · exact σ.weights_nonneg _
      · exact zero_le_one
    · rw [prod_eq_single i₀ (fun i _ hi => by simp [hi]) (fun h => (h (mem_univ i₀)).elim)]
      simp only [↓reduceIte]
      rfl
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    refine ⟨fun i => isEmptyElim i, 1, fun i => isEmptyElim i, zero_lt_one, fun s => ?_⟩
    rw [Convexity.StdSimplex.weights_apply_eq_one, Fintype.prod_empty, div_one]

end LocalMarkovNetwork

/-! ### 2. Boundary counterexample on `C₄` (refuting literal Lemma 7.12 & Theorem 7.13) -/

section Cycle4Counterexample

private abbrev cycle4 : SimpleGraph (Fin 4) := SimpleGraph.cycleGraph 4

private instance : DecidableRel cycle4.Adj := fun i j =>
  decidable_of_iff (i - j = 1 ∨ j - i = 1) SimpleGraph.cycleGraph_adj.symm

private def cycle4UnitPayoffNat (i : Fin 4) (s : Fin 4 → Bool) : ℕ :=
  if (univ.filter fun j : ClosedNeighborhood cycle4 i => s j.val).card = 1 then 1 else 0

private def cycle4UnitGame : GraphicalGame (Fin 4) (fun _ => Bool) where
  graph := cycle4
  localPayoff i u :=
    if (univ.filter fun j : ClosedNeighborhood cycle4 i => u j).card = 1 then 1 else 0

private def cycle4UnitProfile (k : Fin 4) : Fin 4 → Bool :=
  fun j => decide (j = k)

private def isWeightOne (s : Fin 4 → Bool) : Bool :=
  decide ((univ.filter fun j : Fin 4 => s j).card = 1)

private theorem card_isWeightOne :
    (univ.filter fun s : Fin 4 → Bool => isWeightOne s = true).card = 4 := by
  decide

private noncomputable def cycle4UnitDist : Convexity.StdSimplex ℝ (Fin 4 → Bool) :=
  .subBarycenter (univ.filter fun s => isWeightOne s = true)
    (Finset.card_pos.mp (by rw [card_isWeightOne]; decide))

private theorem cycle4UnitDist_weights (s : Fin 4 → Bool) :
    cycle4UnitDist.weights s = if isWeightOne s then 1 / 4 else 0 := by
  simp [cycle4UnitDist, Convexity.StdSimplex.subBarycenter_weights_apply, card_isWeightOne]

private theorem cycle4UnitGame_payoff_eq_cast (i : Fin 4) (s : Fin 4 → Bool) :
    cycle4UnitGame.payoff i s = (cycle4UnitPayoffNat i s : ℝ) := by
  simp only [GraphicalGame.payoff_eq_localPayoff, cycle4UnitGame, cycle4UnitPayoffNat]
  split_ifs <;> simp

private theorem cycle4UnitPayoff_sum_le :
    ∀ s : Fin 4 → Bool, (∑ i : Fin 4, cycle4UnitPayoffNat i s) ≤ 3 := by
  decide

private theorem cycle4UnitPayoff_sum_eq_three_iff :
    ∀ s : Fin 4 → Bool, (∑ i : Fin 4, cycle4UnitPayoffNat i s) = 3 ↔ isWeightOne s = true := by
  decide

private theorem cycle4UnitPayoff_ce_nat :
    ∀ (i : Fin 4) (a b : Bool),
      (∑ s ∈ univ.filter fun s => isWeightOne s = true ∧ s i = a,
          cycle4UnitPayoffNat i (update s i b)) ≤
        (∑ s ∈ univ.filter fun s => isWeightOne s = true ∧ s i = a,
          cycle4UnitPayoffNat i s) := by
  decide

private theorem cycle4UnitPayoff_sum_weightOne :
    ∀ i : Fin 4,
      (∑ s ∈ univ.filter fun s => isWeightOne s = true, cycle4UnitPayoffNat i s) = 3 := by
  decide

private theorem isWeightOne_iff_exists_unitProfile :
    ∀ s : Fin 4 → Bool, isWeightOne s = true ↔ ∃ k : Fin 4, s = cycle4UnitProfile k := by
  decide

private theorem cycle4UnitProfile_injective : Function.Injective cycle4UnitProfile := by
  intro k₁ k₂ h
  have := congrFun h k₁
  simpa [cycle4UnitProfile] using this

private theorem cycle4UnitPayoff_unitProfile :
    ∀ (i k : Fin 4), cycle4UnitPayoffNat i (cycle4UnitProfile k) = if k = i + 2 then 0 else 1 := by
  decide

private theorem cycle4UnitProfile_opp_restrict :
    ∀ (i : Fin 4) (j : ClosedNeighborhood cycle4 i),
      cycle4UnitProfile (i + 2) j.val = false := by
  decide

private theorem cycle4UnitDist_expectedPayoff (i : Fin 4) :
    cycle4UnitDist.weights.sum (fun s w => w * cycle4UnitGame.payoff i s) = 3 / 4 := by
  rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  simp only [cycle4UnitDist_weights, cycle4UnitGame_payoff_eq_cast,
    ite_mul, zero_mul,
    ← sum_filter, ← mul_sum, ← Nat.cast_sum, cycle4UnitPayoff_sum_weightOne i]
  norm_num

private theorem cycle4UnitGame_expectedPayoffEquiv_unique
    {τ : Convexity.StdSimplex ℝ (Fin 4 → Bool)}
    (hEP : cycle4UnitGame.ExpectedPayoffEquiv τ cycle4UnitDist) :
    τ = cycle4UnitDist := by
  have hpay (i : Fin 4) :
      ∑ s : Fin 4 → Bool, τ.weights s * (cycle4UnitPayoffNat i s : ℝ) = 3 / 4 := by
    have h := (hEP i).trans (cycle4UnitDist_expectedPayoff i)
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)] at h
    simpa only [cycle4UnitGame_payoff_eq_cast] using h
  -- Step 1: Total expected payoff `3` forces `τ` to be supported on weight-1 profiles.
  have hsum_pay : ∑ s : Fin 4 → Bool,
      τ.weights s * (3 - ∑ i : Fin 4, (cycle4UnitPayoffNat i s : ℝ)) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, τ.total_of_fintype, mul_sum]
    rw [sum_comm]
    simp only [hpay, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hterm0 : ∀ s : Fin 4 → Bool,
      τ.weights s * (3 - ∑ i : Fin 4, (cycle4UnitPayoffNat i s : ℝ)) = 0 := fun s =>
    (sum_eq_zero_iff_of_nonneg fun t _ => mul_nonneg (τ.weights_nonneg t) <| by
      have hle : ((∑ i : Fin 4, cycle4UnitPayoffNat i t : ℕ) : ℝ) ≤ (3 : ℕ) :=
        Nat.cast_le.mpr (cycle4UnitPayoff_sum_le t)
      simpa only [Nat.cast_sum, Nat.cast_ofNat] using sub_nonneg.mpr hle).mp hsum_pay s (mem_univ s)
  have hzero_of_not (s : Fin 4 → Bool) (hs : isWeightOne s ≠ true) : τ.weights s = 0 := by
    have hlt : ∑ i : Fin 4, cycle4UnitPayoffNat i s < 3 :=
      (cycle4UnitPayoff_sum_le s).lt_of_ne fun heq =>
        hs ((cycle4UnitPayoff_sum_eq_three_iff s).mp heq)
    have hpos : (0 : ℝ) < 3 - ∑ i : Fin 4, (cycle4UnitPayoffNat i s : ℝ) := by
      have hlt' : ((∑ i : Fin 4, cycle4UnitPayoffNat i s : ℕ) : ℝ) < (3 : ℕ) :=
        Nat.cast_lt.mpr hlt
      simpa only [Nat.cast_sum, Nat.cast_ofNat] using sub_pos.mpr hlt'
    exact (mul_eq_zero.mp (hterm0 s)).resolve_right hpos.ne'
  -- Step 2: Player `k + 2`'s payoff `3 / 4` pins `τ.weights (cycle4UnitProfile k) = 1 / 4`.
  have hunit_val (k : Fin 4) : τ.weights (cycle4UnitProfile k) = 1 / 4 := by
    have hk2 : k + 2 + 2 = k := by rw [add_assoc]; exact add_zero k
    have h1 : ∑ s : Fin 4 → Bool,
        τ.weights s * (1 - (cycle4UnitPayoffNat (k + 2) s : ℝ)) =
        τ.weights (cycle4UnitProfile k) := by
      rw [show τ.weights (cycle4UnitProfile k) =
          ∑ s : Fin 4 → Bool, if s = cycle4UnitProfile k then τ.weights s else 0 by simp]
      refine sum_congr rfl fun s _ => ?_
      by_cases hw : isWeightOne s = true
      · obtain ⟨m, rfl⟩ := (isWeightOne_iff_exists_unitProfile s).mp hw
        simp only [cycle4UnitPayoff_unitProfile (k + 2) m, hk2, cycle4UnitProfile_injective.eq_iff]
        split_ifs <;> simp
      · have hne : s ≠ cycle4UnitProfile k := fun h =>
          hw (h ▸ (isWeightOne_iff_exists_unitProfile _).mpr ⟨k, rfl⟩)
        simp [hzero_of_not s hw, hne]
    have h2 : ∑ s : Fin 4 → Bool,
        τ.weights s * (1 - (cycle4UnitPayoffNat (k + 2) s : ℝ)) = 1 / 4 := by
      simp only [mul_sub, mul_one, sum_sub_distrib, τ.total_of_fintype, hpay (k + 2)]
      norm_num
    linarith
  ext s
  by_cases hs : isWeightOne s = true
  · obtain ⟨k, rfl⟩ := (isWeightOne_iff_exists_unitProfile s).mp hs
    simp [cycle4UnitDist_weights, hs, hunit_val k]
  · simp [cycle4UnitDist_weights, hs, hzero_of_not s hs]

private theorem not_isLocalMarkovNetwork_cycle4UnitDist :
    ¬ IsLocalMarkovNetwork cycle4 cycle4UnitDist := by
  rintro ⟨ψ, Z, hnn, hZ, hfac⟩
  have hpsi_pos (i : Fin 4) : 0 < ψ i (fun _ => false) := by
    have hw : 0 < cycle4UnitDist.weights (cycle4UnitProfile (i + 2)) := by
      simp [cycle4UnitDist_weights, (isWeightOne_iff_exists_unitProfile _).mpr ⟨i + 2, rfl⟩]
    rw [hfac, div_pos_iff_of_pos_right hZ] at hw
    have hne : ψ i (fun k => cycle4UnitProfile (i + 2) k.val) ≠ 0 :=
      fun h0 => hw.ne' (prod_eq_zero (mem_univ i) h0)
    rw [show (fun k : ClosedNeighborhood cycle4 i => cycle4UnitProfile (i + 2) k.val) =
        fun _ => false from funext (cycle4UnitProfile_opp_restrict i)] at hne
    exact (hnn i _).lt_of_ne' hne
  have hall_pos : 0 < cycle4UnitDist.weights (fun _ => false) := by
    rw [hfac]
    exact div_pos (prod_pos fun i _ => hpsi_pos i) hZ
  have hall_zero : cycle4UnitDist.weights (fun _ => false) = 0 := by
    simp [cycle4UnitDist_weights, show isWeightOne (fun _ : Fin 4 => false) = false by decide]
  linarith

/-- **Boundary counterexample on `C₄` refuting literal Lemma 7.12 and Theorem 7.13**
(contrast [Kearns2007], §7.4.2, pp. 172–174): on the 4-cycle `C₄ = SimpleGraph.cycleGraph 4` with
binary actions `Bool`, there exists a `{0, 1}`-payoff graphical game `M` and a correlated
equilibrium `σ` (uniform on the four Hamming-weight-1 profiles) such that every distribution `τ`
with `M.ExpectedPayoffEquiv τ σ` equals `σ`, yet `σ` is **not** representable as a local Markov
network on `C₄` (even with nonnegative potentials `ψ_i ≥ 0`). -/
theorem exists_ce_not_expectedPayoffEquiv_isLocalMarkovNetwork_cycle4 :
    ∃ (M : GraphicalGame (Fin 4) (fun _ => Bool)) (σ : Convexity.StdSimplex ℝ (Fin 4 → Bool)),
      M.graph = SimpleGraph.cycleGraph 4 ∧
      (∀ i u, M.localPayoff i u = 0 ∨ M.localPayoff i u = 1) ∧
      M.toCostGame.IsCorrelatedEquilibrium σ ∧
      (∀ τ, M.ExpectedPayoffEquiv τ σ → τ = σ) ∧
      ¬ IsLocalMarkovNetwork (SimpleGraph.cycleGraph 4) σ := by
  refine ⟨cycle4UnitGame, cycle4UnitDist, rfl, fun i u => by
      simp only [cycle4UnitGame]; split_ifs <;> simp,
    ?_, fun _ => cycle4UnitGame_expectedPayoffEquiv_unique, not_isLocalMarkovNetwork_cycle4UnitDist⟩
  rw [CostGame.isCorrelatedEquilibrium_iff]
  intro i a b
  have hsum (f : (Fin 4 → Bool) → ℕ) :
      cycle4UnitDist.weights.sum (fun s w => w * if s i = a then -(f s : ℝ) else 0) =
      -(1 / 4 : ℝ) *
        ((∑ s ∈ univ.filter fun s => isWeightOne s = true ∧ s i = a, f s : ℕ) : ℝ) := by
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    simp only [cycle4UnitDist_weights, Nat.cast_sum, mul_sum, sum_filter]
    refine sum_congr rfl fun s _ => ?_
    by_cases hw : isWeightOne s = true <;> by_cases hsi : s i = a <;> simp [hw, hsi]
  simp only [GraphicalGame.toCostGame_cost, cycle4UnitGame_payoff_eq_cast, hsum]
  have hnat : ((∑ s ∈ univ.filter fun s => isWeightOne s = true ∧ s i = a,
        cycle4UnitPayoffNat i (update s i b) : ℕ) : ℝ) ≤
      ((∑ s ∈ univ.filter fun s => isWeightOne s = true ∧ s i = a,
        cycle4UnitPayoffNat i s : ℕ) : ℝ) :=
    Nat.cast_le.mpr (cycle4UnitPayoff_ce_nat i a b)
  linarith

/-- **Boundary counterexample on `C₄` refuting literal Lemma 7.12** ([Kearns2007], §7.4.2, p. 172):
there exists a joint distribution `σ` on `C₄` with binary actions for which no local Markov network
`τ` on `C₄` is local-neighborhood equivalent to `σ`. -/
theorem exists_not_localNeighborhoodEquiv_isLocalMarkovNetwork_cycle4 :
    ∃ σ : Convexity.StdSimplex ℝ (Fin 4 → Bool),
      ∀ τ, LocalNeighborhoodEquiv (SimpleGraph.cycleGraph 4) τ σ →
        ¬ IsLocalMarkovNetwork (SimpleGraph.cycleGraph 4) τ := by
  obtain ⟨M, σ, hG, _, _, huniq, hnot⟩ :=
    exists_ce_not_expectedPayoffEquiv_isLocalMarkovNetwork_cycle4
  refine ⟨σ, fun τ hln hmk => ?_⟩
  have hln' : LocalNeighborhoodEquiv M.graph τ σ := hG.symm ▸ hln
  have heq : τ = σ := huniq τ hln'.expectedPayoffEquiv
  exact hnot (heq ▸ hmk)

end Cycle4Counterexample

/-! ### 3. Positive-support Lemma 7.12 & Theorem 7.13 via maximum entropy -/

section MaxEntropy

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [∀ i, Finite (S i)]

/-- If the closed-neighborhood marginals of `σ` admit a strictly positive representative, they
also admit a strictly positive local Markov network on `G`. This positive-support version of
[Kearns2007], §7.4.2, Lemma 7.12 constructs the representative by maximizing Shannon entropy.
The four-cycle example `exists_not_localNeighborhoodEquiv_isLocalMarkovNetwork_cycle4` shows how
the unrestricted existence claim can fail at the boundary. -/
theorem exists_isPositiveLocalMarkovNetwork_of_exists_pos (G : SimpleGraph ι)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i))
    (hpos : ∃ τ₀ : Convexity.StdSimplex ℝ (∀ i, S i),
      LocalNeighborhoodEquiv G τ₀ σ ∧ ∀ s, 0 < τ₀.weights s) :
    ∃ τ : Convexity.StdSimplex ℝ (∀ i, S i),
      LocalNeighborhoodEquiv G τ σ ∧ IsPositiveLocalMarkovNetwork G τ := by
  classical
  have := fun i => Fintype.ofFinite (S i)
  obtain ⟨τ₀, hτ₀_ln, hτ₀_pos⟩ := hpos
  let X := ∀ i : ι, S i
  let Y := Σ i : ι, ∀ j : ClosedNeighborhood G i, S j.val
  let features (s : X) : Y → ℝ :=
    ∑ i : ι, Pi.single ⟨i, fun j : ClosedNeighborhood G i => s j.val⟩ 1
  let A : (X → ℝ) →ₗ[ℝ] (Y → ℝ) := (Pi.basisFun ℝ X).constr ℝ features
  have hA_weights (τ : Convexity.StdSimplex ℝ X) (i : ι)
      (u : ∀ j : ClosedNeighborhood G i, S j.val) :
      A τ.weights ⟨i, u⟩ = neighborhoodMarginal G τ i u := by
    rw [show A τ.weights = ∑ s : X, τ.weights s • features s from
      Module.piEquiv_apply_apply X ℝ _ features τ.weights, neighborhoodMarginal_eq_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine sum_congr rfl fun s _ => ?_
    dsimp only [features]
    rw [Finset.sum_apply, Fintype.sum_eq_single i fun k hki =>
      Pi.single_eq_of_ne (fun h => hki (congrArg Sigma.fst h).symm) _,
      Pi.single_apply, mul_ite, mul_one, mul_zero]
    exact if_congr ⟨fun h => (eq_of_heq (Sigma.mk.inj_iff.mp h).2).symm,
      fun h => congrArg (Sigma.mk i) h.symm⟩ rfl rfl
  have hmem_iff (τ : Convexity.StdSimplex ℝ X) :
      A τ.weights = A σ.weights ↔ LocalNeighborhoodEquiv G τ σ :=
    ⟨fun h i u => by rw [← hA_weights, ← hA_weights, h],
      fun h => funext fun ⟨i, u⟩ => by rw [hA_weights, hA_weights, h i u]⟩
  have hA_cont : Continuous (fun τ : Convexity.StdSimplex ℝ X => A τ.weights) := by
    refine continuous_pi fun ⟨i, u⟩ => ?_
    simp_rw [hA_weights, neighborhoodMarginal_eq_sum]
    refine continuous_finsetSum univ fun s _ => ?_
    split_ifs
    · exact Convexity.StdSimplex.continuous_weights_apply (R := ℝ) (M := X) s
    · exact continuous_const
  have hH_cont : Continuous (fun τ : Convexity.StdSimplex ℝ X =>
      ∑ s : X, Real.negMulLog (τ.weights s)) :=
    continuous_finsetSum univ fun s _ =>
      Real.continuous_negMulLog.comp
        (Convexity.StdSimplex.continuous_weights_apply (R := ℝ) (M := X) s)
  obtain ⟨τStar, hτStar_mem, hτStar_max⟩ :=
    (isClosed_eq hA_cont continuous_const).isCompact.exists_isMaxOn
      ⟨τ₀, (hmem_iff τ₀).mpr hτ₀_ln⟩ hH_cont.continuousOn
  have hτStar_pos : ∀ s : X, 0 < τStar.weights s := fun s =>
    pos_of_isMaxOn_shannonEntropy (fun a b ha hb hab => by
      change A (Convexity.convexCombPair a b ha hb hab τStar τ₀).weights = A σ.weights
      rw [Convexity.StdSimplex.weights_convexCombPair, FunLike.coe_add, FunLike.coe_smul,
        FunLike.coe_smul, map_add, map_smul, map_smul, hτStar_mem, (hmem_iff τ₀).mpr hτ₀_ln,
        ← add_smul, hab, one_smul]) hτStar_max (hτ₀_pos s)
  obtain ⟨η, Z, hZ, hfac⟩ :=
    exists_dual_exp_of_isMaxOn_shannonEntropy_fiber A hτStar_pos
      (hτStar_mem ▸ hτStar_max)
  refine ⟨τStar, (hmem_iff τStar).mp hτStar_mem,
    fun i u => Real.exp (η (Pi.single ⟨i, u⟩ 1)), Z, fun _ _ => Real.exp_pos _, hZ, fun s => ?_⟩
  have hAs : A (Pi.single s 1) = features s := by
    simpa only [A, Pi.basisFun_apply] using Module.Basis.constr_basis (Pi.basisFun ℝ X) ℝ features s
  rw [hfac s, hAs, map_sum, Real.exp_sum]

/-- Special case of `exists_isPositiveLocalMarkovNetwork_of_exists_pos` when `σ` itself has
strictly positive weights everywhere. -/
theorem exists_isPositiveLocalMarkovNetwork_of_pos (G : SimpleGraph ι)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) (hpos : ∀ s, 0 < σ.weights s) :
    ∃ τ : Convexity.StdSimplex ℝ (∀ i, S i),
      LocalNeighborhoodEquiv G τ σ ∧ IsPositiveLocalMarkovNetwork G τ :=
  exists_isPositiveLocalMarkovNetwork_of_exists_pos G σ ⟨σ, fun _ _ => rfl, hpos⟩

/-- **Positive-support Theorem 7.13** ([Kearns2007], §7.4.2, p. 174): for any finite graphical game
`M` and correlated equilibrium `σ` admitting a strictly positive local-neighborhood equivalent
distribution, there exists a strictly positive local Markov network `τ` on `M.graph` that is a
correlated equilibrium of `M.toCostGame` and is both local-neighborhood and expected-payoff
equivalent to `σ`. (The positivity hypothesis is necessary on general graphs by
`exists_ce_not_expectedPayoffEquiv_isLocalMarkovNetwork_cycle4`.) -/
theorem GraphicalGame.exists_isPositiveLocalMarkovNetwork_ce_of_exists_pos [DecidableEq ι]
    (M : GraphicalGame ι S) {σ : Convexity.StdSimplex ℝ (∀ i, S i)}
    (hce : M.toCostGame.IsCorrelatedEquilibrium σ)
    (hpos : ∃ τ₀ : Convexity.StdSimplex ℝ (∀ i, S i),
      LocalNeighborhoodEquiv M.graph τ₀ σ ∧ ∀ s, 0 < τ₀.weights s) :
    ∃ τ : Convexity.StdSimplex ℝ (∀ i, S i),
      M.toCostGame.IsCorrelatedEquilibrium τ ∧
      M.ExpectedPayoffEquiv τ σ ∧
      LocalNeighborhoodEquiv M.graph τ σ ∧
      IsPositiveLocalMarkovNetwork M.graph τ := by
  obtain ⟨τ, hln, hmk⟩ := exists_isPositiveLocalMarkovNetwork_of_exists_pos M.graph σ hpos
  exact ⟨τ, hln.isCorrelatedEquilibrium_iff.mpr hce, hln.expectedPayoffEquiv, hln, hmk⟩

end MaxEntropy

/-! ### 4. General `ε`-approximate local Markov network closure (zeros allowed) -/

section ApproxClosure

variable {ι : Type*} {S : ι → Type*} [Fintype ι] [∀ i, Finite (S i)]

private theorem exists_posMarkov_mixUniform (G : SimpleGraph ι)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1) :
    ∃ (τ : Convexity.StdSimplex ℝ (∀ i, S i)),
      IsPositiveLocalMarkovNetwork G τ ∧
      (∀ (i : ι) (u : ∀ j : ClosedNeighborhood G i, S j.val),
        |neighborhoodMarginal G τ i u - neighborhoodMarginal G σ i u| ≤ δ) ∧
      ∃ (uDist : Convexity.StdSimplex ℝ (∀ i, S i)),
        LocalNeighborhoodEquiv G τ
          (Convexity.convexCombPair (1 - δ) δ (by linarith) hδ_pos.le (by ring) σ uDist) := by
  classical
  have := fun i => Fintype.ofFinite (S i)
  have : Nonempty (∀ i, S i) := σ.nonempty
  let uniform : Convexity.StdSimplex ℝ (∀ i, S i) := .barycenter
  let σδ : Convexity.StdSimplex ℝ (∀ i, S i) :=
    Convexity.convexCombPair (1 - δ) δ (by linarith) hδ_pos.le (by ring) σ uniform
  have hσδ_pos : ∀ s, 0 < σδ.weights s := fun s => by
    simp only [σδ, Convexity.StdSimplex.weights_convexCombPair, FunLike.coe_add,
      FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : 0 ≤ (1 - δ) * σ.weights s := mul_nonneg (by linarith) (σ.weights_nonneg s)
    have h2 : 0 < δ * uniform.weights s := by
      simp only [uniform, Convexity.StdSimplex.weights_barycenter_apply]
      positivity
    linarith
  obtain ⟨τ, hln, hmk⟩ := exists_isPositiveLocalMarkovNetwork_of_pos G σδ hσδ_pos
  refine ⟨τ, hmk, fun i u => ?_, uniform, hln⟩
  rw [hln i u, neighborhoodMarginal_convexCombPair]
  have hrew : (1 - δ) * neighborhoodMarginal G σ i u + δ * neighborhoodMarginal G uniform i u -
      neighborhoodMarginal G σ i u =
      δ * (neighborhoodMarginal G uniform i u - neighborhoodMarginal G σ i u) := by ring
  rw [hrew, abs_mul, abs_of_pos hδ_pos]
  have hdiff : |neighborhoodMarginal G uniform i u - neighborhoodMarginal G σ i u| ≤ 1 := by
    rw [abs_le]
    have h1 := neighborhoodMarginal_nonneg G uniform i u
    have h2 := neighborhoodMarginal_le_one G uniform i u
    have h3 := neighborhoodMarginal_nonneg G σ i u
    have h4 := neighborhoodMarginal_le_one G σ i u
    constructor <;> linarith
  calc δ * |neighborhoodMarginal G uniform i u - neighborhoodMarginal G σ i u|
      ≤ δ * 1 := mul_le_mul_of_nonneg_left hdiff hδ_pos.le
    _ = δ := mul_one δ

/-- **Approximate closure of local Markov networks**: for any finite graph `G`, any joint
distribution `σ` (without any positivity assumption), and any `ε > 0`, there exists a strictly
positive local Markov network `τ` on `G` whose closed-neighborhood marginals approximate those of
`σ` within `ε`. -/
theorem exists_isPositiveLocalMarkovNetwork_neighborhoodMarginal_approx (G : SimpleGraph ι)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : Convexity.StdSimplex ℝ (∀ i, S i),
      IsPositiveLocalMarkovNetwork G τ ∧
      ∀ (i : ι) (u : ∀ j : ClosedNeighborhood G i, S j.val),
        |neighborhoodMarginal G τ i u - neighborhoodMarginal G σ i u| ≤ ε := by
  let δ : ℝ := min (1 / 2) ε
  have hδ_pos : 0 < δ := lt_min (by norm_num) hε
  have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  obtain ⟨τ, hmk, hmarg, _, _⟩ := exists_posMarkov_mixUniform G σ hδ_pos hδ_le_one
  exact ⟨τ, hmk, fun i u => (hmarg i u).trans (min_le_right _ _)⟩

/-- **`ε`-approximate Theorem 7.13 for arbitrary correlated equilibria (zeros allowed)**: for every
finite graphical game `M`, every correlated equilibrium `σ` of `M.toCostGame` (without any
positivity hypothesis), and every `ε > 0`, there exists a strictly positive local Markov network
`τ` on `M.graph` that is an `ε`-approximate correlated equilibrium of `M.toCostGame` whose expected
payoffs and local neighborhood marginals are within `ε` of `σ`. -/
theorem GraphicalGame.exists_isPositiveLocalMarkovNetwork_isApproxCorrelatedEquilibrium
    [DecidableEq ι] (M : GraphicalGame ι S) {σ : Convexity.StdSimplex ℝ (∀ i, S i)}
    (hce : M.toCostGame.IsCorrelatedEquilibrium σ) {ε : ℝ} (hε : 0 < ε) :
    ∃ τ : Convexity.StdSimplex ℝ (∀ i, S i),
      IsPositiveLocalMarkovNetwork M.graph τ ∧
      M.toCostGame.IsApproxCorrelatedEquilibrium (fun _ => ε) τ ∧
      (∀ i : ι, |τ.weights.sum (fun s w => w * M.payoff i s) -
          σ.weights.sum (fun s w => w * M.payoff i s)| ≤ ε) ∧
      (∀ (i : ι) (u : ∀ j : ClosedNeighborhood M.graph i, S j.val),
        |neighborhoodMarginal M.graph τ i u - neighborhoodMarginal M.graph σ i u| ≤ ε) := by
  classical
  have := fun i => Fintype.ofFinite (S i)
  let B : ℝ := 1 + ∑ i : ι, ∑ s : (∀ k, S k), |M.payoff i s|
  have hB_ge_one : 1 ≤ B := by
    have : 0 ≤ ∑ i : ι, ∑ s : (∀ k, S k), |M.payoff i s| :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
    dsimp [B]; linarith
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge_one
  have hpay_le (i : ι) (s : ∀ k, S k) : |M.payoff i s| ≤ B :=
    calc |M.payoff i s| ≤ ∑ t : (∀ k, S k), |M.payoff i t| :=
          single_le_sum (f := fun t => |M.payoff i t|) (fun _ _ => abs_nonneg _) (mem_univ s)
      _ ≤ ∑ j : ι, ∑ t : (∀ k, S k), |M.payoff j t| :=
          single_le_sum (f := fun j => ∑ t : (∀ k, S k), |M.payoff j t|)
            (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)
      _ ≤ B := by dsimp [B]; linarith
  have hexp_le (ρ : Convexity.StdSimplex ℝ (∀ k, S k)) (f : (∀ k, S k) → ℝ)
      (hf : ∀ s, |f s| ≤ B) : |ρ.weights.sum (fun s w => w * f s)| ≤ B := by
    rw [Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
    calc |∑ s, ρ.weights s * f s|
        ≤ ∑ s, |ρ.weights s * f s| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, ρ.weights s * B := sum_le_sum fun s _ => by
          rw [abs_mul, abs_of_nonneg (ρ.weights_nonneg s)]
          exact mul_le_mul_of_nonneg_left (hf s) (ρ.weights_nonneg s)
      _ = B := by rw [← sum_mul, ρ.total_of_fintype, one_mul]
  let δ : ℝ := min (1 / 2) (ε / (2 * B))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_le_one : δ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hmul_le {x : ℝ} (hx : x ≤ 2 * B) : δ * x ≤ ε :=
    calc δ * x ≤ δ * (2 * B) := mul_le_mul_of_nonneg_left hx hδ_pos.le
      _ ≤ (ε / (2 * B)) * (2 * B) := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε := div_mul_cancel₀ ε (by positivity)
  have hδ_le_ε : δ ≤ ε := by simpa only [mul_one] using hmul_le (x := 1) (by linarith)
  obtain ⟨τ, hmk, hmarg, uDist, hln⟩ := exists_posMarkov_mixUniform M.graph σ hδ_pos hδ_le_one
  refine ⟨τ, hmk, ?_, ?_, fun i u => (hmarg i u).trans hδ_le_ε⟩
  · rw [hln.isApproxCorrelatedEquilibrium_iff]
    intro i sw
    rw [CostGame.sum_convexCombPair_weights, CostGame.sum_convexCombPair_weights]
    have h1 := mul_le_mul_of_nonneg_left (hce i sw) (by linarith : 0 ≤ 1 - δ)
    have hu1 := hexp_le uDist (M.toCostGame.cost i) fun s => by
      simpa [GraphicalGame.toCostGame_cost] using hpay_le i s
    have hu2 := hexp_le uDist (fun s => M.toCostGame.cost i (update s i (sw (s i)))) fun s => by
      simpa [GraphicalGame.toCostGame_cost] using hpay_le i (update s i (sw (s i)))
    have h2 : δ * (uDist.weights.sum (fun s w => w * M.toCostGame.cost i s) -
        uDist.weights.sum (fun s w => w * M.toCostGame.cost i (update s i (sw (s i))))) ≤ ε :=
      hmul_le (by linarith [(abs_le.mp hu1).2, (abs_le.mp hu2).1])
    linarith
  · intro i
    rw [hln.expectedPayoffEquiv i, CostGame.sum_convexCombPair_weights]
    have hrew : (1 - δ) * σ.weights.sum (fun s w => w * M.payoff i s) +
        δ * uDist.weights.sum (fun s w => w * M.payoff i s) -
        σ.weights.sum (fun s w => w * M.payoff i s) =
        δ * (uDist.weights.sum (fun s w => w * M.payoff i s) -
          σ.weights.sum (fun s w => w * M.payoff i s)) := by ring
    rw [hrew, abs_mul, abs_of_pos hδ_pos]
    exact hmul_le ((abs_sub _ _).trans (by
      linarith [hexp_le uDist _ (hpay_le i), hexp_le σ _ (hpay_le i)]))

end ApproxClosure

/-! ### 5. Local marginal consistency, junction-tree lifting, and Theorem 7.14 -/

section TreeLocalCE

variable {ι : Type*} {S : ι → Type*}

/-- Marginal of a local neighborhood family `q` at vertex `i` on an arbitrary subset
`T ⊆ ClosedNeighborhood G i`. -/
noncomputable def restrictMarginal [Fintype ι] [∀ i, Fintype (S i)] (G : SimpleGraph ι)
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) (i : ι) (T : Set ι)
    (hT : ∀ k ∈ T, k = i ∨ G.Adj i k) (y : ∀ k : T, S k.val) : ℝ :=
  open Classical in
  ∑ u : (∀ j : ClosedNeighborhood G i, S j.val),
    if (fun k : T => u ⟨k.val, hT k.val k.property⟩) = y then q i u else 0

theorem restrictMarginal_def [Fintype ι] [∀ i, Fintype (S i)] (G : SimpleGraph ι)
    [DecidableRel G.Adj] [DecidableEq ι]
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) (i : ι) (T : Set ι)
    (hT : ∀ k ∈ T, k = i ∨ G.Adj i k) [DecidableEq (∀ k : T, S k.val)]
    (y : ∀ k : T, S k.val) :
    restrictMarginal G q i T hT y =
      ∑ u : (∀ j : ClosedNeighborhood G i, S j.val),
        if (fun k : T => u ⟨k.val, hT k.val k.property⟩) = y then q i u else 0 := by
  unfold restrictMarginal
  convert rfl

/-- Edge marginal induced by `q i` on `{i, j}` for an edge `G.Adj i j`. -/
noncomputable def edgeMarginal [Fintype ι] [∀ i, Fintype (S i)] (G : SimpleGraph ι)
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) (i j : ι) (hadj : G.Adj i j)
    (a : S i) (b : S j) : ℝ :=
  open Classical in
  ∑ u : (∀ k : ClosedNeighborhood G i, S k.val),
    if u ⟨i, Or.inl rfl⟩ = a ∧ u ⟨j, Or.inr hadj⟩ = b then q i u else 0

theorem edgeMarginal_def [Fintype ι] [∀ i, Fintype (S i)] (G : SimpleGraph ι)
    [DecidableRel G.Adj] [DecidableEq ι] (q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ)
    (i j : ι) (hadj : G.Adj i j) [DecidableEq (S i)] [DecidableEq (S j)] (a : S i) (b : S j) :
    edgeMarginal G q i j hadj a b =
      ∑ u : (∀ k : ClosedNeighborhood G i, S k.val),
        if u ⟨i, Or.inl rfl⟩ = a ∧ u ⟨j, Or.inr hadj⟩ = b then q i u else 0 := by
  unfold edgeMarginal
  convert rfl

/-- **Local distribution constraints** ([Kearns2007], §7.4.3, constraint (ii), p. 175): each `q i`
is nonnegative and sums to `1` over `ClosedNeighborhood G i`. -/
@[expose] def IsLocalDistribution [Fintype ι] [∀ i, Fintype (S i)] (G : SimpleGraph ι)
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) : Prop :=
  ∀ i : ι, (∀ u, 0 ≤ q i u) ∧ (open Classical in ∑ u, q i u = 1)

/-- **Edge consistency**: for every edge `G.Adj i j`, the `{i, j}`-marginals of `q i` and `q j`
agree. On trees, this is equivalent to full intersection consistency (`IsIntersectionConsistent`).
-/
@[expose] def IsEdgeConsistent [Fintype ι] [∀ i, Fintype (S i)] (G : SimpleGraph ι)
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) : Prop :=
  ∀ (i j : ι) (hadj : G.Adj i j) (a : S i) (b : S j),
    edgeMarginal G q i j hadj a b = edgeMarginal G q j i hadj.symm b a

/-- **Intersection consistency constraints** ([Kearns2007], §7.4.3, constraint (iii), p. 175):
for all players `i` and `j`, `q i` and `q j` induce the same marginal distribution on
`N_G(i) ∩ N_G(j)`. -/
@[expose] def IsIntersectionConsistent [Fintype ι] [∀ i, Fintype (S i)] (G : SimpleGraph ι)
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) : Prop :=
  ∀ (i j : ι) (y : ∀ k : ({k : ι | (k = i ∨ G.Adj i k) ∧ (k = j ∨ G.Adj j k)} : Set ι), S k.val),
    restrictMarginal G q i {k : ι | (k = i ∨ G.Adj i k) ∧ (k = j ∨ G.Adj j k)} (fun _ h => h.1) y =
      restrictMarginal G q j {k : ι | (k = i ∨ G.Adj i k) ∧ (k = j ∨ G.Adj j k)}
        (fun _ h => h.2) y

/-- **Local correlated-equilibrium incentive constraints** ([Kearns2007], §7.4.3, constraint (i),
p. 175): for every player `i`, recommended action `a`, and deviation `b`, switching from `a` to `b`
does not increase player `i`'s local expected payoff under `q i`. -/
@[expose] def GraphicalGame.SatisfiesLocalCE [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
    (M : GraphicalGame ι S)
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood M.graph i, S j.val) → ℝ) : Prop :=
  open Classical in
  ∀ (i : ι) (a b : S i),
    (∑ u : (∀ j : ClosedNeighborhood M.graph i, S j.val),
      if u ⟨i, Or.inl rfl⟩ = a then
        q i u * M.localPayoff i (update u ⟨i, Or.inl rfl⟩ b)
      else 0) ≤
    (∑ u : (∀ j : ClosedNeighborhood M.graph i, S j.val),
      if u ⟨i, Or.inl rfl⟩ = a then q i u * M.localPayoff i u else 0)

/-- **Kearns's local correlated-equilibrium linear program** ([Kearns2007], §7.4.3, constraints
(i)–(iii), p. 175): a family of local neighborhood distributions satisfying local CE incentive
constraints, simplex constraints, and pairwise neighborhood-intersection consistency. -/
@[expose] def GraphicalGame.IsLocalCorrelatedEquilibrium [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (S i)] (M : GraphicalGame ι S)
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood M.graph i, S j.val) → ℝ) : Prop :=
  M.SatisfiesLocalCE q ∧ IsLocalDistribution M.graph q ∧ IsIntersectionConsistent M.graph q

/-! #### Private junction-tree lifting construction on finite trees -/

section TreeLiftPrivate

private def override {P : ι → Prop} [DecidablePred P]
    (s₀ : ∀ i, S i) (x : ∀ z : {z : ι // P z}, S z.val) (i : ι) : S i :=
  if hi : P i then x ⟨i, hi⟩ else s₀ i

private theorem override_of_pos {P : ι → Prop} [DecidablePred P]
    (s₀ : ∀ i, S i) (x : ∀ z : {z : ι // P z}, S z.val) {i : ι} (hi : P i) :
    override s₀ x i = x ⟨i, hi⟩ :=
  dite_eq_left hi

private theorem override_of_neg {P : ι → Prop} [DecidablePred P]
    (s₀ : ∀ i, S i) (x : ∀ z : {z : ι // P z}, S z.val) {i : ι} (hi : ¬ P i) :
    override s₀ x i = s₀ i :=
  dite_eq_right hi

private noncomputable def piEquivDisjointUnion {κ : Type*} {P : ι → Prop} {R : κ → ι → Prop}
    (hsub : ∀ k z, R k z → P z) (hcov : ∀ z, P z → ∃ k, R k z)
    (hdisj : ∀ k₁ k₂ z, R k₁ z → R k₂ z → k₁ = k₂) :
    (∀ z : {z : ι // P z}, S z.val) ≃ (∀ k : κ, ∀ z : {z : ι // R k z}, S z.val) where
  toFun x k z := x ⟨z.val, hsub k z.val z.property⟩
  invFun y z :=
    let hex := hcov z.val z.property
    y (Classical.choose hex) ⟨z.val, Classical.choose_spec hex⟩
  left_inv x := by
    ext ⟨z, hz⟩
    rfl
  right_inv y := by
    ext k ⟨z, hkz⟩
    dsimp only
    have hspec := Classical.choose_spec (hcov z (hsub k z hkz))
    have hkeq : Classical.choose (hcov z (hsub k z hkz)) = k := hdisj _ k z hspec hkz
    have key : ∀ (k' : κ) (h' : R k' z), k' = k → y k' ⟨z, h'⟩ = y k ⟨z, hkz⟩ := by
      rintro _ h' rfl
      rfl
    exact key _ hspec hkeq

private noncomputable def piEquivSplit {P Q R : ι → Prop} [DecidablePred Q]
    (hsubQ : ∀ z, Q z → P z) (hsubR : ∀ z, R z → P z)
    (hcov : ∀ z, P z → Q z ∨ R z) (hdisj : ∀ z, Q z → R z → False) :
    (∀ z : {z : ι // P z}, S z.val) ≃
      (∀ z : {z : ι // Q z}, S z.val) × (∀ z : {z : ι // R z}, S z.val) where
  toFun x :=
    (fun z => x ⟨z.val, hsubQ z.val z.property⟩, fun z => x ⟨z.val, hsubR z.val z.property⟩)
  invFun y z :=
    if hq : Q z.val then y.1 ⟨z.val, hq⟩
    else y.2 ⟨z.val, (hcov z.val z.property).resolve_left hq⟩
  left_inv x := by
    ext ⟨z, hz⟩
    dsimp only
    split_ifs <;> rfl
  right_inv y := by
    ext ⟨z, hz⟩
    · simp [hz]
    · have hnq : ¬ Q z := fun hq => hdisj z hq hz
      simp [hnq]

private theorem pairwiseDisjoint_filter_treeSide [Fintype ι] {G : SimpleGraph ι} (hT : G.IsTree)
    (r v : ι) [∀ c : UpstreamNeighbors hT r v, DecidablePred (· ∈ hT.treeSide c.val v)] :
    Set.PairwiseDisjoint (Set.univ : Set (UpstreamNeighbors hT r v))
      (fun c => univ.filter (fun z => z ∈ hT.treeSide c.val v)) := by
  intro c₁ _ c₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro z hz₁ hz₂
  exact hne (upstream_unique_of_mem_treeSide (mem_filter.mp hz₁).2 (mem_filter.mp hz₂).2)

private noncomputable def nonRootEdgeEquiv {G : SimpleGraph ι} (hT : G.IsTree) (r : ι) :
    {v : ι // v ≠ r} ≃ G.edgeSet :=
  Equiv.ofBijective
    (fun v => ⟨s(v.val, hT.parent r v.val),
      (SimpleGraph.mem_edgeSet G).mpr (hT.adj_parent r v.property)⟩)
    ⟨by
      rintro ⟨u, hu⟩ ⟨v, hv⟩ heq
      have hsym : s(u, hT.parent r u) = s(v, hT.parent r v) := congrArg Subtype.val heq
      rcases Sym2.eq_iff.mp hsym with ⟨huv, _⟩ | ⟨hupv, hpuv⟩
      · exact Subtype.ext huv
      · have h1 := hT.length_pathTo_parent r hu
        have h2 := hT.length_pathTo_parent r hv
        rw [hpuv] at h1
        rw [hupv] at h1
        omega,
    by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with | _ x y =>
      have hadj : G.Adj x y := (SimpleGraph.mem_edgeSet G).mp he
      rcases (hT.adj_iff_parent r).mp hadj with ⟨hx, rfl⟩ | ⟨hy, rfl⟩
      · exact ⟨⟨x, hx⟩, rfl⟩
      · exact ⟨⟨y, hy⟩, Subtype.ext Sym2.eq_swap⟩⟩

/-- A closed neighbour `j` of `v` lying in the subtree of an upstream neighbour `c` is `c`. -/
private theorem eq_of_mem_treeSide_of_mem_closedNbhd {G : SimpleGraph ι} {hT : G.IsTree}
    {r v j : ι} (c : UpstreamNeighbors hT r v) (hj : j = v ∨ G.Adj v j)
    (hjc : j ∈ hT.treeSide c.val v) : j = c.val := by
  rcases hj with rfl | hvj
  · exact absurd hjc (hT.not_mem_treeSide_other c.adj)
  rcases (hT.adj_iff_parent r).mp hvj with ⟨hv, rfl⟩ | hj
  · exact absurd (c.treeSide_subset hv hjc) (hT.not_mem_treeSide_other (hT.adj_parent r hv))
  · exact congrArg Subtype.val (upstream_unique_of_mem_treeSide (c := ⟨j, hj⟩)
      (hT.self_mem_treeSide_of_adj (UpstreamNeighbors.adj ⟨j, hj⟩)) hjc)

/-- Summing over reassignments of a region `P = Q ⊔ R` is summing over `Q`, then over `R`. -/
private theorem sum_override_split [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
    {P Q R : ι → Prop} [DecidablePred P] [DecidablePred Q] [DecidablePred R]
    (hP : ∀ z, P z ↔ Q z ∨ R z) (hdisj : ∀ z, Q z → ¬ R z) (s₀ : ∀ i, S i)
    (F : (∀ i, S i) → ℝ) :
    ∑ x : (∀ z : {z : ι // P z}, S z.val), F (override s₀ x) =
      ∑ a : (∀ z : {z : ι // Q z}, S z.val), ∑ b : (∀ z : {z : ι // R z}, S z.val),
        F (override (override s₀ a) b) := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (piEquivSplit (S := S) (fun z h => (hP z).2 (Or.inl h))
    (fun z h => (hP z).2 (Or.inr h)) (fun z => (hP z).1) hdisj) _ _ fun x =>
      congrArg F (funext fun j => ?_)
  by_cases hr : R j
  · rw [override_of_pos _ _ ((hP j).2 (Or.inr hr)), override_of_pos _ _ hr]
    rfl
  by_cases hq : Q j
  · rw [override_of_pos _ _ ((hP j).2 (Or.inl hq)), override_of_neg _ _ hr,
      override_of_pos _ _ hq]
    simp [piEquivSplit]
  · rw [override_of_neg _ _ fun h => ((hP j).1 h).elim hq hr, override_of_neg _ _ hr,
      override_of_neg _ _ hq]

/-- Sums of products over a disjoint family of regions factor when each factor reads only its own
region and the common background. -/
private theorem sum_override_prod [Fintype ι] [DecidableEq ι] [∀ i, Fintype (S i)]
    {κ : Type*} [Fintype κ] {R : κ → ι → Prop} [∀ k, DecidablePred (R k)]
    [DecidablePred fun z => ∃ k, R k z]
    (hdisj : ∀ k₁ k₂ z, R k₁ z → R k₂ z → k₁ = k₂) (s₀ : ∀ i, S i) (F : κ → (∀ i, S i) → ℝ)
    (hF : ∀ k s s', (∀ j, R k j ∨ (∀ k', ¬ R k' j) → s j = s' j) → F k s = F k s') :
    ∑ y : (∀ z : {z : ι // ∃ k, R k z}, S z.val), ∏ k, F k (override s₀ y) =
      ∏ k, ∑ x : (∀ z : {z : ι // R k z}, S z.val), F k (override s₀ x) := by
  classical
  rw [Fintype.prod_sum]
  refine Fintype.sum_equiv (piEquivDisjointUnion (S := S) (P := fun z => ∃ k, R k z) (R := R)
    (fun k _ h => ⟨k, h⟩) (fun _ h => h) hdisj) _ _ fun y =>
      prod_congr rfl fun k _ => hF k _ _ fun j hj => ?_
  rcases hj with hj | hj
  · rw [override_of_pos _ _ ⟨k, hj⟩, override_of_pos _ _ hj]
    rfl
  · rw [override_of_neg _ _ fun ⟨k', h⟩ => hj k' h, override_of_neg _ _ (hj k)]

variable [Fintype ι] [∀ i, Fintype (S i)]

/-- Rooted tree potential `ψ_v` for junction-tree lifting: `q r` at the root `r`, and
`q v / edgeMarginal v (parent r v)` at non-root vertices `v ≠ r` (with `0 / 0 = 0`). -/
private noncomputable def treePotential {G : SimpleGraph ι} (hT : G.IsTree)
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) (r v : ι)
    (u : ∀ j : ClosedNeighborhood G v, S j.val) : ℝ :=
  open Classical in
  if hv : v = r then q v u
  else
    q v u /
      edgeMarginal G q v (hT.parent r v) (hT.adj_parent r hv)
        (u ⟨v, Or.inl rfl⟩) (u ⟨hT.parent r v, Or.inr (hT.adj_parent r hv)⟩)

private theorem treePotential_nonneg {G : SimpleGraph ι} (hT : G.IsTree)
    {q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ}
    (hnn : ∀ i u, 0 ≤ q i u) (r v : ι) (u : ∀ j : ClosedNeighborhood G v, S j.val) :
    0 ≤ treePotential hT q r v u := by
  classical
  unfold treePotential
  split_ifs with hv
  · exact hnn v u
  · refine div_nonneg (hnn v u) ?_
    rw [edgeMarginal_def]
    exact sum_nonneg fun w _ => by split_ifs <;> [exact hnn v w; exact le_rfl]

private noncomputable def treeWeight {G : SimpleGraph ι} (hT : G.IsTree)
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) (r : ι) (s : ∀ i, S i) : ℝ :=
  ∏ v : ι, treePotential hT q r v (fun j => s j.val)

private theorem treeWeight_nonneg {G : SimpleGraph ι} (hT : G.IsTree)
    {q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ}
    (hnn : ∀ i u, 0 ≤ q i u) (r : ι) (s : ∀ i, S i) :
    0 ≤ treeWeight hT q r s :=
  prod_nonneg fun v _ => treePotential_nonneg hT hnn r v _

/-- Key re-rooting invariance: under edge consistency, `treeWeight hT q r s` is completely
independent of the chosen root `r` (even when some edge marginals vanish, via `0 / 0 = 0`). -/
private theorem treeWeight_root_indep {G : SimpleGraph ι} (hT : G.IsTree)
    {q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ}
    (hedge : IsEdgeConsistent G q) (r₁ r₂ : ι) (s : ∀ i, S i) :
    treeWeight hT q r₁ s = treeWeight hT q r₂ s := by
  classical
  have hdiv (r : ι) :
      treeWeight hT q r s =
        (∏ v : ι, q v (fun j => s j.val)) /
          ∏ v : {v : ι // v ≠ r},
            edgeMarginal G q v.val (hT.parent r v.val) (hT.adj_parent r v.property)
              (s v.val) (s (hT.parent r v.val)) := by
    have hpot (v : ι) :
        treePotential hT q r v (fun j => s j.val) =
          q v (fun j => s j.val) /
            (if hv : v = r then (1 : ℝ)
              else edgeMarginal G q v (hT.parent r v) (hT.adj_parent r hv)
                (s v) (s (hT.parent r v))) := by
      unfold treePotential
      split_ifs with hv
      · rw [div_one]
      · rfl
    rw [treeWeight, prod_congr rfl fun v _ => hpot v, prod_div_distrib]
    congr 1
    rw [← mul_prod_erase univ _ (mem_univ r), dite_eq_left rfl, one_mul]
    have herase : univ.erase r = univ.filter (fun v : ι => v ≠ r) := ext fun _ => by simp
    rw [herase, prod_subtype (univ.filter fun v : ι => v ≠ r) (p := fun v => v ≠ r)
      (fun _ => mem_filter_univ _)]
    refine prod_congr rfl fun ⟨v, hv⟩ _ => by simp [hv]
  rw [hdiv r₁, hdiv r₂]
  congr 1
  let e : {v : ι // v ≠ r₁} ≃ {v : ι // v ≠ r₂} :=
    (nonRootEdgeEquiv hT r₁).trans (nonRootEdgeEquiv hT r₂).symm
  refine Fintype.prod_equiv e _ _ fun v => ?_
  have hedge_eq : s(v.val, hT.parent r₁ v.val) = s((e v).val, hT.parent r₂ (e v).val) := by
    have h1 : nonRootEdgeEquiv hT r₂ (e v) = nonRootEdgeEquiv hT r₁ v :=
      Equiv.apply_symm_apply _ _
    exact (congrArg Subtype.val h1).symm
  have key₁ : ∀ (x₁ y₁ x₂ y₂ : ι) (h₁ : G.Adj x₁ y₁) (h₂ : G.Adj x₂ y₂),
      x₁ = x₂ → y₁ = y₂ →
        edgeMarginal G q x₁ y₁ h₁ (s x₁) (s y₁) = edgeMarginal G q x₂ y₂ h₂ (s x₂) (s y₂) := by
    rintro _ _ _ _ _ _ rfl rfl
    rfl
  have key₂ : ∀ (x₁ y₁ x₂ y₂ : ι) (h₁ : G.Adj x₁ y₁) (h₂ : G.Adj x₂ y₂),
      x₁ = y₂ → y₁ = x₂ →
        edgeMarginal G q x₁ y₁ h₁ (s x₁) (s y₁) = edgeMarginal G q x₂ y₂ h₂ (s x₂) (s y₂) := by
    rintro _ _ _ _ h₁ _ rfl rfl
    exact hedge _ _ h₁ _ _
  rcases Sym2.eq_iff.mp hedge_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key₁ _ _ _ _ _ _ h1 h2
  · exact key₂ _ _ _ _ _ _ h1 h2

private theorem q_eq_zero_of_edgeMarginal_eq_zero {G : SimpleGraph ι}
    {q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ}
    (hnn : ∀ i u, 0 ≤ q i u) {i j : ι} (hadj : G.Adj i j)
    {u : ∀ k : ClosedNeighborhood G i, S k.val}
    (h0 : edgeMarginal G q i j hadj (u ⟨i, Or.inl rfl⟩) (u ⟨j, Or.inr hadj⟩) = 0) :
    q i u = 0 := by
  classical
  rw [edgeMarginal_def] at h0
  have hall := (sum_eq_zero_iff_of_nonneg fun w _ => by
    split_ifs <;> [exact hnn i w; exact le_rfl]).mp h0
  have hu := hall u (mem_univ u)
  simpa using hu

/-- Product of the tree potentials over the subtree `treeSide c v` hanging off the edge `(c, v)`. -/
private noncomputable def subtreeWeight {G : SimpleGraph ι} (hT : G.IsTree)
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) (r c v : ι) (s : ∀ i, S i) : ℝ :=
  open Classical in
  ∏ z ∈ univ.filter (· ∈ hT.treeSide c v), treePotential hT q r z (fun j => s j.val)

/-- `subtreeWeight hT q r c v s` only reads `s` on `treeSide c v` and at `v`. -/
private theorem subtreeWeight_congr {G : SimpleGraph ι} (hT : G.IsTree)
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) (r : ι) {c v : ι}
    (hcv : G.Adj c v) {s s' : ∀ i, S i} (h : ∀ j, j ∈ hT.treeSide c v ∨ j = v → s j = s' j) :
    subtreeWeight hT q r c v s = subtreeWeight hT q r c v s' := by
  classical
  refine prod_congr rfl fun z hz => congrArg _ (funext fun ⟨j, hj⟩ => h j ?_)
  have hzc := (mem_filter.mp hz).2
  by_cases hjc : j ∈ hT.treeSide c v
  · exact Or.inl hjc
  rcases hj with rfl | hzj
  · exact absurd hzc hjc
  · exact Or.inr (hT.eq_of_mem_treeSide_of_adj_notMem hcv hzc hjc hzj).2

open Classical in
/-- A product of tree potentials over `v` and its upstream subtrees splits off `v`'s factor. -/
private theorem prod_treePotential_eq_mul {G : SimpleGraph ι} (hT : G.IsTree)
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ) (r : ι) {v : ι} (A : Finset ι)
    (hA : ∀ z, z ∈ A ↔ z = v ∨ ∃ c : UpstreamNeighbors hT r v, z ∈ hT.treeSide c.val v)
    (s : ∀ i, S i) :
    ∏ z ∈ A, treePotential hT q r z (fun j => s j.val) =
      treePotential hT q r v (fun j => s j.val) *
        ∏ c : UpstreamNeighbors hT r v, subtreeWeight hT q r c.val v s := by
  have hv : v ∉ univ.biUnion fun c : UpstreamNeighbors hT r v =>
      univ.filter (· ∈ hT.treeSide c.val v) := by
    simp only [mem_biUnion, mem_univ, mem_filter, true_and, not_exists]
    exact fun c => hT.not_mem_treeSide_other c.adj
  rw [show A = insert v (univ.biUnion fun c : UpstreamNeighbors hT r v =>
      univ.filter (· ∈ hT.treeSide c.val v)) from ext fun z => by simp [hA],
    prod_insert hv, prod_biUnion (by simpa only [coe_univ] using
      pairwiseDisjoint_filter_treeSide hT r v)]
  rfl

open Classical in
/-- If an upstream edge marginal at `v` vanishes then so does `q v`, hence `treePotential v`. -/
private theorem treePotential_mul_prod_ite {G : SimpleGraph ι} (hT : G.IsTree) (r : ι)
    {q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ}
    (hnn : ∀ i u, 0 ≤ q i u) (hedge : IsEdgeConsistent G q) (v : ι) (s : ∀ i, S i) :
    treePotential hT q r v (fun j => s j.val) *
        ∏ c : UpstreamNeighbors hT r v,
          (if edgeMarginal G q c.val v c.adj (s c.val) (s v) = 0 then 0 else 1) =
      treePotential hT q r v (fun j => s j.val) := by
  by_cases hex : ∃ c : UpstreamNeighbors hT r v, edgeMarginal G q c.val v c.adj (s c.val) (s v) = 0
  · obtain ⟨c, hc0⟩ := hex
    have hq0 : q v (fun j => s j.val) = 0 :=
      q_eq_zero_of_edgeMarginal_eq_zero hnn c.adj.symm (by rwa [hedge] at hc0)
    have : treePotential hT q r v (fun j => s j.val) = 0 := by
      unfold treePotential
      split_ifs <;> simp [hq0]
    rw [this, zero_mul]
  · push Not at hex
    rw [prod_eq_one fun c _ => ite_eq_right (hex c), mul_one]

open Classical in
/-- One step of the subtree recursion: given the marginalization identity for every upstream
subtree of `v`, summing over all strict upstream subtrees leaves exactly `v`'s potential. -/
private theorem sum_children_subtreeWeight {G : SimpleGraph ι} (hT : G.IsTree)
    (r : ι) {q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ}
    (hnn : ∀ i u, 0 ≤ q i u) (hedge : IsEdgeConsistent G q) {v : ι}
    (hih : ∀ (c : UpstreamNeighbors hT r v) (s : ∀ i, S i),
      ∑ x : (∀ z : {z : ι // z ∈ hT.treeSide c.val v ∧ z ≠ c.val}, S z.val),
          subtreeWeight hT q r c.val v (override s x) =
        if edgeMarginal G q c.val v c.adj (s c.val) (s v) = 0 then 0 else 1)
    (sb : ∀ i, S i) :
    ∑ y : (∀ z : {z : ι // ∃ c : UpstreamNeighbors hT r v,
          z ∈ hT.treeSide c.val v ∧ z ≠ c.val}, S z.val),
        treePotential hT q r v (fun j => override sb y j.val) *
          ∏ c : UpstreamNeighbors hT r v, subtreeWeight hT q r c.val v (override sb y) =
      treePotential hT q r v (fun j => sb j.val) := by
  have hloc (y : ∀ z : {z : ι // ∃ c : UpstreamNeighbors hT r v,
      z ∈ hT.treeSide c.val v ∧ z ≠ c.val}, S z.val) :
      treePotential hT q r v (fun j => override sb y j.val) =
      treePotential hT q r v (fun j => sb j.val) := by
    refine congrArg (treePotential hT q r v) (funext fun ⟨j, hj⟩ => override_of_neg _ _ ?_)
    rintro ⟨c, hjc, hne⟩
    exact hne (eq_of_mem_treeSide_of_mem_closedNbhd c hj hjc)
  simp_rw [hloc, ← mul_sum]
  rw [sum_override_prod (fun c₁ c₂ _ h₁ h₂ => upstream_unique_of_mem_treeSide h₁.1 h₂.1) sb
    (fun c => subtreeWeight hT q r c.val v) fun c s s' h =>
      subtreeWeight_congr hT q r c.adj fun j hj => h j ?_]
  · simp_rw [hih]
    exact treePotential_mul_prod_ite hT r hnn hedge v sb
  rcases hj with hjc | rfl
  · by_cases hjc' : j = c.val
    · subst hjc'
      exact Or.inr fun c' h => h.2 (congrArg Subtype.val (upstream_unique_of_mem_treeSide hjc h.1))
    · exact Or.inl ⟨hjc, hjc'⟩
  · exact Or.inr fun c' h => hT.not_mem_treeSide_other c'.adj h.1

open Classical in
/-- **Exact subtree marginalization lemma** (handles zero edge marginals via `0 / 0 = 0`):
summing the upstream subtree product `subtreeWeight v (parent r v)` over all actions strictly above
`v` yields `1` if the edge marginal on `(v, parent r v)` is nonzero and `0` otherwise. -/
private theorem sum_subtree_treePotential {G : SimpleGraph ι} (hT : G.IsTree)
    (r : ι) {q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ}
    (hnn : ∀ i u, 0 ≤ q i u) (hedge : IsEdgeConsistent G q) {v p : ι} (hv : v ≠ r)
    (hp : hT.parent r v = p) (hadj : G.Adj v p) (s₀ : ∀ i, S i) :
    ∑ x : (∀ z : {z : ι // z ∈ hT.treeSide v p ∧ z ≠ v}, S z.val),
        subtreeWeight hT q r v p (override s₀ x) =
      if edgeMarginal G q v p hadj (s₀ v) (s₀ p) = 0 then 0 else 1 := by
  induction v using (_root_.measure fun v => Fintype.card ι - (hT.pathTo r v).length).wf.induction
    generalizing p s₀ with
  | h v ih =>
  subst hp
  -- `treeSide v p \ {v}` splits into the upstream neighbours `c` and their strict subtrees.
  have hsplit (z : ι) : z ∈ hT.treeSide v (hT.parent r v) ∧ z ≠ v ↔
      (z ≠ r ∧ hT.parent r z = v) ∨
        ∃ c : UpstreamNeighbors hT r v, z ∈ hT.treeSide c.val v ∧ z ≠ c.val := by
    rw [mem_treeSide_parent_iff hT hv]
    constructor
    · rintro ⟨rfl | ⟨c, hzc⟩, hzv⟩
      · exact absurd rfl hzv
      · by_cases hzc' : z = c.val
        · exact Or.inl (hzc' ▸ c.property)
        · exact Or.inr ⟨c, hzc, hzc'⟩
    · rintro (hz | ⟨c, hzc, -⟩)
      · exact ⟨Or.inr ⟨⟨z, hz⟩, hT.self_mem_treeSide_of_adj (UpstreamNeighbors.adj ⟨z, hz⟩)⟩,
          (UpstreamNeighbors.adj ⟨z, hz⟩).ne⟩
      · exact ⟨Or.inr ⟨c, hzc⟩, fun h => hT.not_mem_treeSide_other c.adj (h ▸ hzc)⟩
  rw [sum_override_split hsplit fun z hz ⟨c, hzc, hne⟩ =>
    hne (eq_of_mem_treeSide_of_mem_closedNbhd c (Or.inr (UpstreamNeighbors.adj ⟨z, hz⟩).symm) hzc)]
  simp_rw [subtreeWeight, prod_treePotential_eq_mul hT q r
    (univ.filter (· ∈ hT.treeSide v (hT.parent r v))) fun z => by
    simp only [mem_filter, mem_univ, true_and]
    exact mem_treeSide_parent_iff hT hv]
  simp_rw [sum_children_subtreeWeight hT r hnn hedge fun c s =>
    ih c.val c.card_sub_length_pathTo_lt c.property.1 c.parent_eq c.adj s]
  -- Sum `v`'s potential over the actions `a` of its upstream neighbours.
  have hsmid_v (a : ∀ c : UpstreamNeighbors hT r v, S c.val) : override s₀ a v = s₀ v :=
    override_of_neg _ _ fun h => by
      have := hT.length_pathTo_parent r h.1; rw [h.2] at this; omega
  have hsmid_p (a : ∀ c : UpstreamNeighbors hT r v, S c.val) :
      override s₀ a (hT.parent r v) = s₀ (hT.parent r v) :=
    override_of_neg _ _ fun h => by
      have h1 := hT.length_pathTo_parent r h.1
      have h2 := hT.length_pathTo_parent r hv
      rw [h.2] at h1; omega
  have hpot (a : ∀ c : UpstreamNeighbors hT r v, S c.val) :
      treePotential hT q r v (fun j => override s₀ a j.val) =
      q v (fun j => override s₀ a j.val) /
        edgeMarginal G q v (hT.parent r v) hadj (s₀ v) (s₀ (hT.parent r v)) := by
    unfold treePotential
    simp only [hv, ↓reduceDIte, hsmid_v, hsmid_p]
  -- The actions of the upstream neighbours are the closed-neighbourhood actions fixing `v`, `p`.
  let eN : (∀ c : UpstreamNeighbors hT r v, S c.val) ≃
      {u : ∀ j : ClosedNeighborhood G v, S j.val //
        u ⟨v, Or.inl rfl⟩ = s₀ v ∧ u ⟨hT.parent r v, Or.inr hadj⟩ = s₀ (hT.parent r v)} :=
    { toFun := fun a => ⟨fun j => override s₀ a j.val, hsmid_v a, hsmid_p a⟩
      invFun := fun u c => u.val ⟨c.val, Or.inr c.adj.symm⟩
      left_inv := fun a => funext fun c => override_of_pos s₀ a c.property
      right_inv := fun ⟨u, huv, hup⟩ => by
        ext ⟨j, hj⟩
        dsimp only
        rcases hj with rfl | hadj_vj
        · exact (hsmid_v _).trans huv.symm
        · by_cases hjp : j = hT.parent r v
          · subst hjp
            exact (hsmid_p _).trans hup.symm
          · exact override_of_pos s₀ _ ((upstream_neighbor_iff hT r hv).mp ⟨hadj_vj, hjp⟩) }
  have hsum_q : ∑ a : (∀ c : UpstreamNeighbors hT r v, S c.val),
      q v (fun j => override s₀ a j.val) =
        edgeMarginal G q v (hT.parent r v) hadj (s₀ v) (s₀ (hT.parent r v)) := by
    rw [edgeMarginal_def, ← sum_filter]
    refine (Fintype.sum_equiv eN _ (fun u => q v u.val) fun _ => rfl).trans ?_
    rw [← sum_subtype _ fun _ => mem_filter_univ _]
  simp_rw [hpot, div_eq_mul_inv, ← sum_mul, hsum_q, ← div_eq_mul_inv]
  split_ifs with h
  · simp [h]
  · exact div_self h

open Classical in
/-- Root marginal of `treeWeight hT q r` equals `q r u_r`. -/
private theorem sum_treeWeight_restrict_root {G : SimpleGraph ι} (hT : G.IsTree) (r : ι)
    {q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ}
    (hnn : ∀ i u, 0 ≤ q i u) (hedge : IsEdgeConsistent G q) (hne : ∀ i, Nonempty (S i))
    (u_r : ∀ j : ClosedNeighborhood G r, S j.val) :
    (∑ s : (∀ i, S i),
      if (fun j : ClosedNeighborhood G r => s j.val) = u_r then treeWeight hT q r s else 0) =
      q r u_r := by
  -- Outside `N_G[r]`, the vertices are partitioned by the strict upstream subtrees of `r`.
  have hout (z : ι) : (¬ ∃ c : UpstreamNeighbors hT r r, z ∈ hT.treeSide c.val r ∧ z ≠ c.val) ↔
      (z = r ∨ G.Adj r z) := by
    refine ⟨fun h => ?_, fun hz ⟨c, hzc, hne⟩ =>
      hne (eq_of_mem_treeSide_of_mem_closedNbhd c hz hzc)⟩
    by_contra hz
    obtain ⟨c, hzc⟩ := exists_upstream_mem_treeSide_root hT r fun h' => hz (Or.inl h')
    exact h ⟨c, hzc, fun h' => hz (Or.inr (h' ▸ c.adj.symm))⟩
  let sBase : ∀ i, S i := fun i =>
    if hi : i = r ∨ G.Adj r i then u_r ⟨i, hi⟩ else (hne i).some
  have hsBase : (fun j : ClosedNeighborhood G r => sBase j.val) = u_r := by
    ext ⟨j, hj⟩
    simp [sBase, hj]
  let eBase : (∀ z : {z : ι // ∃ c : UpstreamNeighbors hT r r,
        z ∈ hT.treeSide c.val r ∧ z ≠ c.val}, S z.val) ≃
      {s : ∀ i, S i // (fun j : ClosedNeighborhood G r => s j.val) = u_r} :=
    { toFun := fun x => ⟨override sBase x, by
        ext ⟨j, hj⟩
        rw [override_of_neg (i := j) _ _ ((hout j).2 hj)]
        exact congrFun hsBase ⟨j, hj⟩⟩
      invFun := fun s z => s.val z.val
      left_inv := fun x => funext fun ⟨z, hz⟩ => override_of_pos sBase x hz
      right_inv := fun ⟨s, hs⟩ => by
        ext i
        dsimp only
        by_cases hi : ∃ c : UpstreamNeighbors hT r r, i ∈ hT.treeSide c.val r ∧ i ≠ c.val
        · exact override_of_pos sBase _ hi
        · rw [override_of_neg sBase _ hi]
          exact (congrFun hsBase ⟨i, (hout i).1 hi⟩).trans (congrFun hs ⟨i, (hout i).1 hi⟩).symm }
  rw [← sum_filter, sum_subtype _ fun _ => mem_filter_univ _,
    ← Fintype.sum_equiv eBase (fun x => treeWeight hT q r (override sBase x)) _ fun _ => rfl]
  simp_rw [treeWeight, prod_treePotential_eq_mul hT q r univ fun z => by
    simp only [mem_univ, true_iff]
    exact (Classical.em (z = r)).imp_right (exists_upstream_mem_treeSide_root hT r)]
  rw [sum_children_subtreeWeight hT r hnn hedge fun c s =>
    sum_subtree_treePotential hT r hnn hedge c.property.1 c.parent_eq c.adj s]
  unfold treePotential
  simp only [↓reduceDIte, hsBase]

private theorem nonempty_of_isLocalDistribution {G : SimpleGraph ι}
    {q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ}
    (hloc : IsLocalDistribution G q) (i : ι) : Nonempty (S i) := by
  classical
  by_contra hne
  have : IsEmpty (S i) := not_nonempty_iff.mp hne
  have : IsEmpty (∀ j : ClosedNeighborhood G i, S j.val) :=
    ⟨fun u => isEmptyElim (u ⟨i, Or.inl rfl⟩)⟩
  have hsum := (hloc i).2
  have h0 : (∑ u : (∀ j : ClosedNeighborhood G i, S j.val), q i u) = 0 := Fintype.sum_empty (q i)
  have hsum' : (∑ u : (∀ j : ClosedNeighborhood G i, S j.val), q i u) = 1 := by
    convert hsum
  linarith

end TreeLiftPrivate

/-! #### Public junction-tree lifting, tree Markov networks, and Theorem 7.14 -/

section TreeTheorems

variable [Fintype ι] [∀ i, Fintype (S i)]

/-- **Junction-tree lifting on finite trees (zeros allowed, no positivity required)**:
given any finite tree `hT : G.IsTree` and any locally normalized, edge-consistent family `q` on
closed neighborhoods of `G`, there exists a global joint distribution `σ` that is a nonnegative
local Markov network on `G` and realizes `q` as its exact closed-neighborhood marginals. -/
theorem treeLift_exists_isLocalMarkovNetwork {G : SimpleGraph ι} (hT : G.IsTree)
    {q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ}
    (hloc : IsLocalDistribution G q) (hedge : IsEdgeConsistent G q) :
    ∃ σ : Convexity.StdSimplex ℝ (∀ i, S i),
      IsLocalMarkovNetwork G σ ∧
      ∀ (i : ι) (u : ∀ j : ClosedNeighborhood G i, S j.val),
        neighborhoodMarginal G σ i u = q i u := by
  classical
  have hnn : ∀ i u, 0 ≤ q i u := fun i => (hloc i).1
  have hne : ∀ i, Nonempty (S i) := nonempty_of_isLocalDistribution hloc
  obtain ⟨r₀⟩ := hT.connected.nonempty
  have hsum : ∑ s : (∀ i, S i), treeWeight hT q r₀ s = 1 := by
    have hpart : ∑ s : (∀ i, S i), treeWeight hT q r₀ s =
        ∑ u : (∀ j : ClosedNeighborhood G r₀, S j.val),
          ∑ s : (∀ i, S i),
            if (fun j : ClosedNeighborhood G r₀ => s j.val) = u then
              treeWeight hT q r₀ s
            else 0 := by
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      simp only [sum_ite_eq univ, mem_univ, ↓reduceIte]
    rw [hpart]
    have hinner : ∀ u : (∀ j : ClosedNeighborhood G r₀, S j.val),
        (∑ s : (∀ i, S i),
          if (fun j : ClosedNeighborhood G r₀ => s j.val) = u then treeWeight hT q r₀ s else 0) =
        q r₀ u :=
      fun u => sum_treeWeight_restrict_root hT r₀ hnn hedge hne u
    simp_rw [hinner]
    convert (hloc r₀).2
  let σ : Convexity.StdSimplex ℝ (∀ i, S i) :=
    Convexity.StdSimplex.ofFintype (treeWeight hT q r₀) (treeWeight_nonneg hT hnn r₀) hsum
  refine ⟨σ, ⟨treePotential hT q r₀, 1, treePotential_nonneg hT hnn r₀, zero_lt_one, fun s => by
      simp only [σ, Convexity.StdSimplex.weights_ofFintype, div_one, treeWeight]⟩, fun i u => ?_⟩
  rw [neighborhoodMarginal_eq_sum]
  have hrew : (∑ s : (∀ k, S k),
        if (fun j : ClosedNeighborhood G i => s j.val) = u then σ.weights s else 0) =
      ∑ s : (∀ k, S k),
        if (fun j : ClosedNeighborhood G i => s j.val) = u then treeWeight hT q i s else 0 :=
    sum_congr rfl fun s _ => by
      simp only [σ, Convexity.StdSimplex.weights_ofFintype, treeWeight_root_indep hT hedge r₀ i s]
  rw [hrew]
  exact sum_treeWeight_restrict_root hT i hnn hedge hne u

/-- Every global joint distribution induces locally normalized, edge-consistent, and
intersection-consistent neighborhood marginals on any graph `G`. -/
theorem isLocalDistribution_neighborhoodMarginal (G : SimpleGraph ι)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) :
    IsLocalDistribution G (neighborhoodMarginal G σ) := by
  classical
  intro i
  refine ⟨fun u => neighborhoodMarginal_nonneg G σ i u, ?_⟩
  convert sum_neighborhoodMarginal G σ i

theorem isEdgeConsistent_neighborhoodMarginal (G : SimpleGraph ι)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) :
    IsEdgeConsistent G (neighborhoodMarginal G σ) := by
  classical
  intro i j hadj a b
  have hside : ∀ (x y : ι) (hxy : G.Adj x y) (ax : S x) (by_ : S y),
      edgeMarginal G (neighborhoodMarginal G σ) x y hxy ax by_ =
        ∑ s : (∀ k, S k), if s x = ax ∧ s y = by_ then σ.weights s else 0 := by
    intro x y hxy ax by_
    rw [edgeMarginal_def]
    exact sum_ite_neighborhoodMarginal G σ x
      (fun u => u ⟨x, Or.inl rfl⟩ = ax ∧ u ⟨y, Or.inr hxy⟩ = by_)
  rw [hside i j hadj a b, hside j i hadj.symm b a]
  exact sum_congr rfl fun s _ => by simp only [and_comm]

theorem isIntersectionConsistent_neighborhoodMarginal (G : SimpleGraph ι)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) :
    IsIntersectionConsistent G (neighborhoodMarginal G σ) := by
  classical
  intro i j y
  let T : Set ι := {k : ι | (k = i ∨ G.Adj i k) ∧ (k = j ∨ G.Adj j k)}
  have hside : ∀ (x : ι) (hx : ∀ k ∈ T, k = x ∨ G.Adj x k),
      restrictMarginal G (neighborhoodMarginal G σ) x T hx y =
        ∑ s : (∀ k, S k), if (fun k : T => s k.val) = y then σ.weights s else 0 := by
    intro x hx
    rw [restrictMarginal_def]
    exact sum_ite_neighborhoodMarginal G σ x
      (fun u => (fun k : T => u ⟨k.val, hx k.val k.property⟩) = y)
  exact (hside i (fun _ h => h.1)).trans (hside j (fun _ h => h.2)).symm

omit [Fintype ι] in
private theorem mem_closedNbhd_inter_iff_of_adj {G : SimpleGraph ι} (hT : G.IsTree)
    {i j : ι} (hadj : G.Adj i j) (k : ι) :
    ((k = i ∨ G.Adj i k) ∧ (k = j ∨ G.Adj j k)) ↔ k = i ∨ k = j := by
  constructor
  · rintro ⟨hki | hik, hkj | hjk⟩
    · exact Or.inl hki
    · exact Or.inl hki
    · exact Or.inr hkj
    · exfalso
      have hne_ik : i ≠ k := hik.ne
      have hne_jk : j ≠ k := hjk.ne
      have hne_ij : i ≠ j := hadj.ne
      let w : G.Walk i i :=
        SimpleGraph.Walk.cons hadj
          (SimpleGraph.Walk.cons hjk (SimpleGraph.Walk.cons hik.symm .nil))
      have hcyc : w.IsCycle := by
        refine ⟨⟨⟨?_⟩, ?_⟩, ?_⟩
        · simp [w, hne_ij, hne_ik, hne_jk, Ne.symm hne_ij, Ne.symm hne_ik]
        · simp [w]
        · simp [w, hne_jk, hne_ik.symm, hne_ij.symm]
      exact hT.isAcyclic w hcyc
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, Or.inr hadj.symm⟩
    · exact ⟨Or.inr hadj, Or.inl rfl⟩

private theorem restrictMarginal_eq_edgeMarginal_of_adj {G : SimpleGraph ι} (hT : G.IsTree)
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ)
    {i j : ι} (hadj : G.Adj i j)
    (y : ∀ k : ({k : ι | (k = i ∨ G.Adj i k) ∧ (k = j ∨ G.Adj j k)} : Set ι), S k.val) :
    restrictMarginal G q i {k : ι | (k = i ∨ G.Adj i k) ∧ (k = j ∨ G.Adj j k)}
          (fun _ h => h.1) y =
        edgeMarginal G q i j hadj
          (y ⟨i, (mem_closedNbhd_inter_iff_of_adj hT hadj i).mpr (Or.inl rfl)⟩)
          (y ⟨j, (mem_closedNbhd_inter_iff_of_adj hT hadj j).mpr (Or.inr rfl)⟩) ∧
      restrictMarginal G q j {k : ι | (k = i ∨ G.Adj i k) ∧ (k = j ∨ G.Adj j k)}
          (fun _ h => h.2) y =
        edgeMarginal G q j i hadj.symm
          (y ⟨j, (mem_closedNbhd_inter_iff_of_adj hT hadj j).mpr (Or.inr rfl)⟩)
          (y ⟨i, (mem_closedNbhd_inter_iff_of_adj hT hadj i).mpr (Or.inl rfl)⟩) := by
  classical
  have hT_eq := mem_closedNbhd_inter_iff_of_adj hT hadj
  let a : S i := y ⟨i, (hT_eq i).mpr (Or.inl rfl)⟩
  let b : S j := y ⟨j, (hT_eq j).mpr (Or.inr rfl)⟩
  have hcond (x : ι) (hx : ∀ k ∈ ({k : ι | (k = i ∨ G.Adj i k) ∧ (k = j ∨ G.Adj j k)} : Set ι),
      k = x ∨ G.Adj x k) (u : ∀ k : ClosedNeighborhood G x, S k.val) :
      ((fun k : ({k : ι | (k = i ∨ G.Adj i k) ∧ (k = j ∨ G.Adj j k)} : Set ι) =>
          u ⟨k.val, hx k.val k.property⟩) = y) ↔
        u ⟨i, hx i ((hT_eq i).mpr (Or.inl rfl))⟩ = a ∧
        u ⟨j, hx j ((hT_eq j).mpr (Or.inr rfl))⟩ = b := by
    refine ⟨fun h => ⟨congrFun h ⟨i, (hT_eq i).mpr (Or.inl rfl)⟩,
        congrFun h ⟨j, (hT_eq j).mpr (Or.inr rfl)⟩⟩,
      fun ⟨ha, hb⟩ => funext fun ⟨k, hk⟩ => ?_⟩
    rcases (hT_eq k).mp hk with rfl | rfl
    · exact ha
    · exact hb
  constructor
  · rw [restrictMarginal_def, edgeMarginal_def]
    exact sum_congr rfl fun u _ => if_congr (hcond i (fun _ h => h.1) u) rfl rfl
  · rw [restrictMarginal_def, edgeMarginal_def]
    exact sum_congr rfl fun v _ =>
      if_congr ((hcond j (fun _ h => h.2) v).trans and_comm) rfl rfl

private theorem isEdgeConsistent_of_isIntersectionConsistent_of_isTree {G : SimpleGraph ι}
    (hT : G.IsTree) {q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ}
    (hint : IsIntersectionConsistent G q) :
    IsEdgeConsistent G q := by
  classical
  intro i j hadj a b
  have hT_eq := mem_closedNbhd_inter_iff_of_adj hT hadj
  let T : Set ι := {k : ι | (k = i ∨ G.Adj i k) ∧ (k = j ∨ G.Adj j k)}
  let y : ∀ k : T, S k.val := fun k =>
    if hki : k.val = i then hki ▸ a else ((hT_eq k.val).mp k.property).resolve_left hki ▸ b
  have hy_i : y ⟨i, (hT_eq i).mpr (Or.inl rfl)⟩ = a := by simp [y]
  have hy_j : y ⟨j, (hT_eq j).mpr (Or.inr rfl)⟩ = b := by simp [y, hadj.ne']
  have ⟨hi, hj⟩ := restrictMarginal_eq_edgeMarginal_of_adj hT q hadj y
  rw [hy_i, hy_j] at hi hj
  exact hi.symm.trans ((hint i j y).trans hj)

private theorem sum_edgeMarginal_right [DecidableEq ι] [∀ i, DecidableEq (S i)]
    {G : SimpleGraph ι} [DecidableRel G.Adj]
    (q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ)
    (hedge : IsEdgeConsistent G q) {x k : ι} (hxk : G.Adj x k) (c : S k) :
    (∑ u : (∀ m : ClosedNeighborhood G x, S m.val),
        if u ⟨k, Or.inr hxk⟩ = c then q x u else 0) =
      ∑ w : (∀ m : ClosedNeighborhood G k, S m.val),
        if w ⟨k, Or.inl rfl⟩ = c then q k w else 0 := by
  have hfold {y : ι} (hyx : x = y ∨ G.Adj y x) (hyk : k = y ∨ G.Adj y k) :
      (∑ a : S x, ∑ u : (∀ m : ClosedNeighborhood G y, S m.val),
          if u ⟨x, hyx⟩ = a ∧ u ⟨k, hyk⟩ = c then q y u else 0) =
        ∑ u : (∀ m : ClosedNeighborhood G y, S m.val), if u ⟨k, hyk⟩ = c then q y u else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun u _ => ?_
    by_cases huc : u ⟨k, hyk⟩ = c <;> simp [huc, sum_ite_eq]
  rw [← hfold (Or.inl rfl) (Or.inr hxk), ← hfold (Or.inr hxk.symm) (Or.inl rfl)]
  refine sum_congr rfl fun a _ => ?_
  have heq := hedge x k hxk a c
  simp only [edgeMarginal_def] at heq
  exact heq.trans (sum_congr rfl fun v _ => if_congr and_comm rfl rfl)

private theorem sum_q_eq_of_isEdgeConsistent [DecidableEq ι]
    {G : SimpleGraph ι} [DecidableRel G.Adj] (hT : G.IsTree)
    {q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ}
    (hedge : IsEdgeConsistent G q) (i j : ι) :
    (∑ u : (∀ k : ClosedNeighborhood G i, S k.val), q i u) =
      ∑ v : (∀ k : ClosedNeighborhood G j, S k.val), q j v := by
  classical
  have hadj_sum {x y : ι} (hxy : G.Adj x y) :
      (∑ u : (∀ k : ClosedNeighborhood G x, S k.val), q x u) =
        ∑ v : (∀ k : ClosedNeighborhood G y, S k.val), q y v := by
    have hpart {z : ι} (hz : y = z ∨ G.Adj z y) :
        (∑ c : S y, ∑ u : (∀ m : ClosedNeighborhood G z, S m.val),
            if u ⟨y, hz⟩ = c then q z u else 0) =
          ∑ u : (∀ m : ClosedNeighborhood G z, S m.val), q z u := by
      rw [sum_comm]
      simp only [sum_ite_eq, mem_univ, ↓reduceIte]
    rw [← hpart (Or.inr hxy), ← hpart (Or.inl rfl)]
    exact sum_congr rfl fun c _ => sum_edgeMarginal_right q hedge hxy c
  have hwalk : ∀ {x y : ι} (p : G.Walk x y),
      (∑ u : (∀ k : ClosedNeighborhood G x, S k.val), q x u) =
        ∑ v : (∀ k : ClosedNeighborhood G y, S k.val), q y v := fun p => by
    induction p with
    | nil => rfl
    | @cons _ _ _ hab _ ih => exact (hadj_sum hab).trans ih
  exact hwalk (hT.pathTo j i)

private theorem isIntersectionConsistent_of_isEdgeConsistent_of_isTree {G : SimpleGraph ι}
    (hT : G.IsTree) {q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ}
    (hedge : IsEdgeConsistent G q) :
    IsIntersectionConsistent G q := by
  classical
  intro i j y
  by_cases hij : i = j
  · subst hij; rfl
  by_cases hadj : G.Adj i j
  · have ⟨hi, hj⟩ := restrictMarginal_eq_edgeMarginal_of_adj hT q hadj y
    rw [hi, hj]; exact hedge i j hadj _ _
  let T : Set ι := {k : ι | (k = i ∨ G.Adj i k) ∧ (k = j ∨ G.Adj j k)}
  have hadj_of_mem {k : ι} (hk : k ∈ T) : G.Adj i k ∧ G.Adj j k := by
    refine ⟨hk.1.resolve_left ?_, hk.2.resolve_left ?_⟩
    · rintro rfl; exact hk.2.elim hij fun hji => hadj hji.symm
    · rintro rfl; exact hk.1.elim (Ne.symm hij) hadj
  by_cases hne : ∃ k, k ∈ T
  · obtain ⟨k₀, hk₀⟩ := hne
    have ⟨hik₀, hjk₀⟩ := hadj_of_mem hk₀
    have huniq : ∀ k ∈ T, k = k₀ := fun k hk => by
      obtain ⟨hik, hjk⟩ := hadj_of_mem hk
      have hp {m : ι} (him : G.Adj i m) (hjm : G.Adj j m) :
          (SimpleGraph.Walk.cons him (.cons hjm.symm .nil)).IsPath :=
        (SimpleGraph.Walk.IsPath.nil.cons (by simp [hjm.ne'])).cons (by simp [him.ne, hij])
      have heq := congrArg SimpleGraph.Walk.snd
        ((hT.eq_pathTo j (hp hik hjk)).trans (hT.eq_pathTo j (hp hik₀ hjk₀)).symm)
      rw [SimpleGraph.Walk.snd_cons, SimpleGraph.Walk.snd_cons] at heq
      exact heq
    have hside (x : ι) (hxk₀ : G.Adj x k₀) (hx : ∀ k ∈ T, k = x ∨ G.Adj x k) :
        restrictMarginal G q x T hx y = ∑ w : (∀ m : ClosedNeighborhood G k₀, S m.val),
            if w ⟨k₀, Or.inl rfl⟩ = y ⟨k₀, hk₀⟩ then q k₀ w else 0 := by
      rw [restrictMarginal_def, ← sum_edgeMarginal_right q hedge hxk₀ (y ⟨k₀, hk₀⟩)]
      refine sum_congr rfl fun u _ =>
        if_congr ⟨fun h => congrFun h ⟨k₀, hk₀⟩, fun h => ?_⟩ rfl rfl
      refine funext fun ⟨k, hk⟩ => ?_
      obtain rfl := huniq k hk
      exact h
    exact (hside i hik₀ fun _ h => h.1).trans (hside j hjk₀ fun _ h => h.2).symm
  · have hT_empty : IsEmpty T := ⟨fun ⟨k, hk⟩ => hne ⟨k, hk⟩⟩
    have hside (x : ι) (hx : ∀ k ∈ T, k = x ∨ G.Adj x k) :
        restrictMarginal G q x T hx y = ∑ u : (∀ k : ClosedNeighborhood G x, S k.val), q x u := by
      rw [restrictMarginal_def]
      exact sum_congr rfl fun u _ => ite_eq_left (funext fun m => hT_empty.elim m)
    rw [hside i fun _ h => h.1, hside j fun _ h => h.2]
    exact sum_q_eq_of_isEdgeConsistent hT hedge i j

/-- On any finite tree `G`, full neighborhood-intersection consistency is equivalent to edge
consistency for arbitrary real-valued families `q`. -/
theorem isIntersectionConsistent_iff_isEdgeConsistent_of_isTree {G : SimpleGraph ι}
    (hT : G.IsTree) {q : ∀ i : ι, (∀ j : ClosedNeighborhood G i, S j.val) → ℝ} :
    IsIntersectionConsistent G q ↔ IsEdgeConsistent G q :=
  ⟨isEdgeConsistent_of_isIntersectionConsistent_of_isTree hT,
    isIntersectionConsistent_of_isEdgeConsistent_of_isTree hT⟩

end TreeTheorems

section TreeMarkovNetworks

variable [Fintype ι] [∀ i, Finite (S i)]

/-- **Unconditional Lemma 7.12 on all finite trees** (no positivity hypothesis; zeros allowed):
on any finite tree `G`, every joint distribution `σ` is local-neighborhood equivalent to a
nonnegative local Markov network `τ` on `G`. -/
theorem exists_isLocalMarkovNetwork_of_isTree {G : SimpleGraph ι} (hT : G.IsTree)
    (σ : Convexity.StdSimplex ℝ (∀ i, S i)) :
    ∃ τ : Convexity.StdSimplex ℝ (∀ i, S i),
      LocalNeighborhoodEquiv G τ σ ∧ IsLocalMarkovNetwork G τ := by
  have := fun i => Fintype.ofFinite (S i)
  obtain ⟨τ, hmk, hmarg⟩ := treeLift_exists_isLocalMarkovNetwork hT
    (isLocalDistribution_neighborhoodMarginal G σ) (isEdgeConsistent_neighborhoodMarginal G σ)
  exact ⟨τ, hmarg, hmk⟩

/-- **Unconditional Theorem 7.13 on all finite trees** (no positivity hypothesis; zeros allowed):
for any finite tree graphical game `M` and any correlated equilibrium `σ` of `M.toCostGame`, there
exists a local Markov network `τ` on `M.graph` that is a correlated equilibrium of `M.toCostGame`,
local-neighborhood equivalent to `σ`, and expected-payoff equivalent to `σ`. -/
theorem GraphicalGame.exists_isLocalMarkovNetwork_ce_of_isTree [DecidableEq ι]
    (M : GraphicalGame ι S) (hT : M.graph.IsTree)
    {σ : Convexity.StdSimplex ℝ (∀ i, S i)}
    (hce : M.toCostGame.IsCorrelatedEquilibrium σ) :
    ∃ τ : Convexity.StdSimplex ℝ (∀ i, S i),
      M.toCostGame.IsCorrelatedEquilibrium τ ∧
      M.ExpectedPayoffEquiv τ σ ∧
      LocalNeighborhoodEquiv M.graph τ σ ∧
      IsLocalMarkovNetwork M.graph τ := by
  obtain ⟨τ, hln, hmk⟩ := exists_isLocalMarkovNetwork_of_isTree hT σ
  exact ⟨τ, hln.isCorrelatedEquilibrium_iff.mpr hce, hln.expectedPayoffEquiv, hln, hmk⟩

end TreeMarkovNetworks

section TreeCETheorems

variable [Fintype ι] [∀ i, Fintype (S i)]

private theorem isCorrelatedEquilibrium_iff_satisfiesLocalCE [DecidableEq ι]
    (M : GraphicalGame ι S) (σ : Convexity.StdSimplex ℝ (∀ i, S i)) :
    M.toCostGame.IsCorrelatedEquilibrium σ ↔
      M.SatisfiesLocalCE (neighborhoodMarginal M.graph σ) := by
  classical
  rw [CostGame.isCorrelatedEquilibrium_iff]
  refine forall_congr' fun i => forall_congr' fun a => forall_congr' fun b => ?_
  have hsum (g : (∀ j : ClosedNeighborhood M.graph i, S j.val) → ℝ) :
      σ.weights.sum (fun s w => w * if s i = a then -g (fun j => s j.val) else 0) =
        -(∑ u : (∀ j : ClosedNeighborhood M.graph i, S j.val),
          if u ⟨i, Or.inl rfl⟩ = a then neighborhoodMarginal M.graph σ i u * g u else 0) := by
    rw [sum_mul_local_eq_sum_neighborhoodMarginal M.graph σ i
      (fun u => if u ⟨i, Or.inl rfl⟩ = a then -g u else 0), ← sum_neg_distrib]
    exact sum_congr rfl fun u _ => by split_ifs <;> ring
  have hupd (s : ∀ k, S k) :
      M.payoff i (update s i b) =
        M.localPayoff i (update (fun j : ClosedNeighborhood M.graph i => s j.val)
          ⟨i, Or.inl rfl⟩ b) := by
    rw [GraphicalGame.payoff_eq_localPayoff]
    congr 1; ext ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji; simp
    · have hne : (⟨j, hj⟩ : ClosedNeighborhood M.graph i) ≠ ⟨i, Or.inl rfl⟩ :=
        fun h => hji (congrArg Subtype.val h)
      simp [update_of_ne hji, update_of_ne hne]
  simp only [GraphicalGame.toCostGame_cost, hupd, GraphicalGame.payoff_eq_localPayoff]
  rw [hsum (M.localPayoff i), hsum (fun u => M.localPayoff i (update u ⟨i, Or.inl rfl⟩ b)),
    neg_le_neg_iff]

/-- **Completeness of Kearns's local CE linear program** ([Kearns2007], §7.4.3, p. 175): for any
finite graphical game `M` (on an arbitrary graph) and any correlated equilibrium `σ` of
`M.toCostGame`, its closed-neighborhood marginals satisfy `M.IsLocalCorrelatedEquilibrium` (and
`IsEdgeConsistent`), and every player's expected payoff equals its local marginal expectation. -/
theorem GraphicalGame.isLocalCorrelatedEquilibrium_neighborhoodMarginal [DecidableEq ι]
    (M : GraphicalGame ι S) {σ : Convexity.StdSimplex ℝ (∀ i, S i)}
    (hce : M.toCostGame.IsCorrelatedEquilibrium σ) :
    M.IsLocalCorrelatedEquilibrium (neighborhoodMarginal M.graph σ) ∧
      IsEdgeConsistent M.graph (neighborhoodMarginal M.graph σ) ∧
      ∀ i : ι, σ.weights.sum (fun s w => w * M.payoff i s) =
        open Classical in ∑ u, neighborhoodMarginal M.graph σ i u * M.localPayoff i u := by
  classical
  refine ⟨⟨(isCorrelatedEquilibrium_iff_satisfiesLocalCE M σ).mp hce,
      isLocalDistribution_neighborhoodMarginal M.graph σ,
      isIntersectionConsistent_neighborhoodMarginal M.graph σ⟩,
    isEdgeConsistent_neighborhoodMarginal M.graph σ, fun i => ?_⟩
  simpa only [GraphicalGame.payoff_eq_localPayoff] using
    sum_mul_local_eq_sum_neighborhoodMarginal M.graph σ i (M.localPayoff i)

/-- **Soundness of edge-consistent local tree CE linear program** (sharper form of [Kearns2007],
Theorem 7.14, p. 175): on any finite tree graphical game `M` (`hT : M.graph.IsTree`), every
locally normalized, edge-consistent solution `q` to the local CE constraints lifts to a global
correlated equilibrium `σ` of `M.toCostGame` that is a nonnegative local Markov network on
`M.graph`, realizes `q` as its exact closed-neighborhood marginals, and matches every player's
expected payoff and social welfare. -/
theorem GraphicalGame.exists_isCorrelatedEquilibrium_of_edgeConsistent [DecidableEq ι]
    (M : GraphicalGame ι S) (hT : M.graph.IsTree)
    {q : ∀ i : ι, (∀ j : ClosedNeighborhood M.graph i, S j.val) → ℝ}
    (hce : M.SatisfiesLocalCE q) (hloc : IsLocalDistribution M.graph q)
    (hedge : IsEdgeConsistent M.graph q) :
    ∃ σ : Convexity.StdSimplex ℝ (∀ i, S i),
      M.toCostGame.IsCorrelatedEquilibrium σ ∧
      IsLocalMarkovNetwork M.graph σ ∧
      (∀ (i : ι) (u : ∀ j : ClosedNeighborhood M.graph i, S j.val),
        neighborhoodMarginal M.graph σ i u = q i u) ∧
      (∀ i : ι, σ.weights.sum (fun s w => w * M.payoff i s) =
        open Classical in ∑ u, q i u * M.localPayoff i u) ∧
      (∑ i : ι, σ.weights.sum (fun s w => w * M.payoff i s) =
        open Classical in ∑ i : ι, ∑ u, q i u * M.localPayoff i u) := by
  classical
  obtain ⟨σ, hmk, hmarg⟩ := treeLift_exists_isLocalMarkovNetwork hT hloc hedge
  have hq_eq : neighborhoodMarginal M.graph σ = q := funext fun i => funext fun u => hmarg i u
  have hσ_ce : M.toCostGame.IsCorrelatedEquilibrium σ :=
    (isCorrelatedEquilibrium_iff_satisfiesLocalCE M σ).mpr (hq_eq.symm ▸ hce)
  have hpay : ∀ i : ι, σ.weights.sum (fun s w => w * M.payoff i s) =
      ∑ u : (∀ j : ClosedNeighborhood M.graph i, S j.val), q i u * M.localPayoff i u := by
    intro i
    have h1 := sum_mul_local_eq_sum_neighborhoodMarginal M.graph σ i (M.localPayoff i)
    simpa only [GraphicalGame.payoff_eq_localPayoff, hmarg] using h1
  refine ⟨σ, hσ_ce, hmk, hmarg, fun i => ?_, ?_⟩
  · convert hpay i
  · convert sum_congr rfl fun i _ => hpay i

/-- **Theorem 7.14** ([Kearns2007], §7.4.3, p. 175): for any finite tree graphical game `(G, M)`,
every feasible solution `q` to Kearns's local correlated-equilibrium linear program
(`M.IsLocalCorrelatedEquilibrium q`, constraints (i)–(iii)) lifts to a global correlated
equilibrium `σ` of `M.toCostGame` (represented as a nonnegative local Markov network on `M.graph`)
with identical closed-neighborhood marginals, per-player expected payoffs, and social welfare. -/
theorem GraphicalGame.exists_isCorrelatedEquilibrium_of_isLocalCorrelatedEquilibrium
    [DecidableEq ι] (M : GraphicalGame ι S) (hT : M.graph.IsTree)
    {q : ∀ i : ι, (∀ j : ClosedNeighborhood M.graph i, S j.val) → ℝ}
    (hq : M.IsLocalCorrelatedEquilibrium q) :
    ∃ σ : Convexity.StdSimplex ℝ (∀ i, S i),
      M.toCostGame.IsCorrelatedEquilibrium σ ∧
      IsLocalMarkovNetwork M.graph σ ∧
      (∀ (i : ι) (u : ∀ j : ClosedNeighborhood M.graph i, S j.val),
        neighborhoodMarginal M.graph σ i u = q i u) ∧
      (∀ i : ι, σ.weights.sum (fun s w => w * M.payoff i s) =
        open Classical in ∑ u, q i u * M.localPayoff i u) ∧
      (∑ i : ι, σ.weights.sum (fun s w => w * M.payoff i s) =
        open Classical in ∑ i : ι, ∑ u, q i u * M.localPayoff i u) :=
  M.exists_isCorrelatedEquilibrium_of_edgeConsistent hT hq.1 hq.2.1
    (isEdgeConsistent_of_isIntersectionConsistent_of_isTree hT hq.2.2)

/-- **Exact soundness and completeness characterization on trees** ([Kearns2007], Theorem 7.14,
p. 175): on a finite tree graphical game `M`, a local marginal family `q` satisfies
`M.IsLocalCorrelatedEquilibrium q` if and only if it is the family of closed-neighborhood marginals
of some global correlated equilibrium `σ` of `M.toCostGame`. -/
theorem GraphicalGame.isLocalCorrelatedEquilibrium_iff_exists_isCorrelatedEquilibrium
    [DecidableEq ι] (M : GraphicalGame ι S) (hT : M.graph.IsTree)
    {q : ∀ i : ι, (∀ j : ClosedNeighborhood M.graph i, S j.val) → ℝ} :
    M.IsLocalCorrelatedEquilibrium q ↔
      ∃ σ : Convexity.StdSimplex ℝ (∀ i, S i),
        M.toCostGame.IsCorrelatedEquilibrium σ ∧
        ∀ (i : ι) (u : ∀ j : ClosedNeighborhood M.graph i, S j.val),
          neighborhoodMarginal M.graph σ i u = q i u := by
  constructor
  · intro hq
    obtain ⟨σ, hce, _, hmarg, _, _⟩ :=
      M.exists_isCorrelatedEquilibrium_of_isLocalCorrelatedEquilibrium hT hq
    exact ⟨σ, hce, hmarg⟩
  · rintro ⟨σ, hce, hmarg⟩
    have hq_eq : q = neighborhoodMarginal M.graph σ :=
      funext fun i => funext fun u => (hmarg i u).symm
    rw [hq_eq]
    exact (M.isLocalCorrelatedEquilibrium_neighborhoodMarginal hce).1

private theorem card_sigma_prod_le {α ι : Type*} {S : ι → Type*}
    [Fintype α] [∀ i, Fintype (S i)] {m : ℕ}
    (hm : ∀ i, Fintype.card (S i) ≤ m) (f g : α → ι) :
    Fintype.card (Σ a : α, S (f a) × S (g a)) ≤ Fintype.card α * m ^ 2 := by
  rw [Fintype.card_sigma]
  calc ∑ a : α, Fintype.card (S (f a) × S (g a))
      = ∑ a : α, Fintype.card (S (f a)) * Fintype.card (S (g a)) :=
        sum_congr rfl fun a _ => Fintype.card_prod _ _
    _ ≤ ∑ _a : α, m ^ 2 := sum_le_sum fun a _ => by
        rw [sq]
        exact Nat.mul_le_mul (hm (f a)) (hm (g a))
    _ = Fintype.card α * m ^ 2 := by rw [sum_const, card_univ, smul_eq_mul]

/-- **Polynomial size bounds for the tree local CE linear program** ([Kearns2007], §7.4.3, p. 175):
when every player has at most `m` pure strategies and degree at most `d` in a tree `M.graph`:
1. the LP has exactly `M.tableEntries ≤ |ι| * m ^ (d + 1)` variables (linear in `|ι|`, exponential
   only in `d + 1`);
2. there are at most `|ι| * m ^ 2` local CE incentive inequalities; and
3. there are at most `2 * (|ι| - 1) * m ^ 2` directed edge-consistency equations (which suffice for
   full intersection consistency on trees by
   `isIntersectionConsistent_iff_isEdgeConsistent_of_isTree`). -/
theorem GraphicalGame.treeLocalCE_size_bounds [DecidableEq ι] (M : GraphicalGame ι S)
    [DecidableRel M.graph.Adj] (hT : M.graph.IsTree) {m d : ℕ}
    (hm : ∀ i, Fintype.card (S i) ≤ m) (hd : ∀ i, M.graph.degree i ≤ d) :
    Fintype.card (Σ i : ι, ∀ j : ClosedNeighborhood M.graph i, S j.val) = M.tableEntries ∧
    M.tableEntries ≤ Fintype.card ι * m ^ (d + 1) ∧
    Fintype.card (Σ i : ι, S i × S i) ≤ Fintype.card ι * m ^ 2 ∧
    Fintype.card (Σ e : M.graph.Dart, S e.fst × S e.snd) ≤
      2 * (Fintype.card ι - 1) * m ^ 2 := by
  refine ⟨M.tableEntries_def.symm, M.tableEntries_le_card_mul_pow hm hd,
    card_sigma_prod_le hm id id, ?_⟩
  · have hcard_dart : Fintype.card M.graph.Dart = 2 * (Fintype.card ι - 1) := by
      rw [M.graph.dart_card_eq_twice_card_edges]
      have htree := hT.card_edgeFinset
      omega
    simpa only [hcard_dart] using card_sigma_prod_le hm (fun e : M.graph.Dart => e.fst)
      (fun e : M.graph.Dart => e.snd)

end TreeCETheorems

end TreeLocalCE

end Cslib.GameTheory
