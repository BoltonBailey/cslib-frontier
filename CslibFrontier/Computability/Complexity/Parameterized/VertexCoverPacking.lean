/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Parameterized.OracleProtocol
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.BussKernel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Append
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Quadratic OR-packing and sparsification lower bounds for Vertex Cover

This module constructs a polynomial-time quadratic OR-packing from `IndependentSet` into
`IndependentSet` and `VertexCover`, and establishes conditional quadratic lower bounds and matching
upper bounds for sparsification, compression, kernelization, and oracle communication protocols
([DellVanMelkebeek2014], via polynomial
equivalence relations as in [Bodlaender, Jansen, and Kratsch][BodlaenderJansenKratsch2014] and the
bounded-communication collapse to `coNP ⊆ NP/poly` and `PH = Σ₃` from
`CslibFrontier.Computability.Complexity.Parameterized.OracleProtocol`, building on
[Fortnow and Santhanam][FortnowSanthanam2011] and [Yap][Yap1983]).

## Construction

Whereas [DellVanMelkebeek2014] pack `OR(3-SAT)` into
`d`-uniform hypergraph vertex cover for all `d ≥ 2`, for ordinary graphs (`d = 2`) we pack
`IndependentSet` directly into `IndependentSet` and compose with `IndependentSet.toVertexCover`:

Two `IndependentSet` instances are related by `Cslib.Complexity.indepSetEquiv` when they have the
same number `m` of distinct declared vertices and the same capped target `q = min (m + 1) target`
(`Cslib.Complexity.isPolyEquivalence_indepSetEquiv`). Given `L` pairwise equivalent instances with
`1 ≤ q ≤ m` and `r = ⌈√L⌉` (the least integer with `L ≤ r ^ 2`), `packIndependentSet`
constructs a graph on `2 * q * r * m` vertices partitioned into `2 * q` cliques `L_0, …, L_{q-1}`
and `R_0, …, R_{q-1}` of size `r * m`:

* Vertices of `L_a` are indexed by `(i, u) ∈ Fin r × Fin m`; non-edges across distinct `L_a, L_{a'}`
  enforce a shared row `i` and distinct vertices `u_a ≠ u_{a'}`.
* Vertices of `R_b` are indexed by `(j, v) ∈ Fin r × Fin m`; non-edges across distinct `R_b, R_{b'}`
  enforce a shared column `j`.
* Between `L_a` and `R_a`, non-edges enforce `u_a = v_a`.
* Between `L_a` and `R_b` (`a ≠ b`), edges copy the adjacency relation of grid instance `(i, j)`,
  forcing `{u_0, …, u_{q-1}}` to be an independent set in instance `(i, j)`.

Applying `IndependentSet.toVertexCover` yields `packVertexCover` on `2 * q * r * m` vertices with
cover target `2 * q * r * m - 2 * q`, bounding both `|V|` and `k` by `O(r * (n + 1) ^ 2)`.

## Main definitions

* `Cslib.Complexity.indepSetEquiv`: polynomial equivalence relation equating `|V|` and capped
  target.
* `Cslib.Complexity.packIndependentSet`, `Cslib.Complexity.packVertexCover`: polynomial-time
  quadratic OR-packing into `IndependentSet` and `VertexCover`.
* `Cslib.Complexity.vertexCoverMatrixCode`: adjacency-matrix bit-string encoding of length
  `|V| ^ 2 + |V| + 3`.

## Main results

* `Cslib.Complexity.packIndependentSet_mem_iff`, `Cslib.Complexity.packVertexCover_mem_iff`,
  `Cslib.Complexity.computableInPolyTime_packIndependentSet`,
  `Cslib.Complexity.computableInPolyTime_packVertexCover`: exact OR-packing correctness and
  polynomial-time computability.
* `Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_vertices`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expCompression_VertexCover_vertices`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expKernel_VertexCover_vertices`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param`,
  `Cslib.Complexity.coNP_subset_NPPoly_of_expKernel_VertexCover_param`: for every
  real `e < 2`, any `O(|V| ^ e)` or `O(k ^ e)` oracle communication protocol, compression, or
  kernelization collapses `coNP ⊆ NP/poly` (and `PH = Σ₃` via
  `Cslib.Complexity.PH_eq_SigmaP_three_of_expOracleProtocol_VertexCover_vertices`).
* `Cslib.Complexity.VertexCover_hasExpCompression_two`,
  `Cslib.Complexity.VertexCover_hasExpOracleProtocol_two`,
  `Cslib.Complexity.VertexCover_hasExpKernel_six`: tight `O(|V| ^ 2)` compression and oracle
  protocol upper bounds (sharpness at `e = 2`) plus concrete `O(k ^ 6)` Buss kernel witness.

## References

* [H. L. Bodlaender, B. M. P. Jansen, and S. Kratsch, *Kernelization lower bounds by
  cross-composition*][BodlaenderJansenKratsch2014]
* [H. Dell and D. van Melkebeek, *Satisfiability allows no nontrivial sparsification unless the
  polynomial-time hierarchy collapses*][DellVanMelkebeek2014]
* [L. Fortnow and R. Santhanam, *Infeasibility of instance compression and succinct PCPs for
  NP*][FortnowSanthanam2011]
* [C. K. Yap, *Some consequences of non-uniform conditions on uniform classes*][Yap1983]
-/

public section

namespace Cslib.Complexity

open Turing.MultiTapeTM ComputableInPolyTime

/-! ### Ceiling `d`-th root in unary -/

namespace QuadraticPack

/-- The smallest natural number `r ≤ L` with `L ≤ r ^ d` (defaulting to `L`). -/
@[expose] def ceilRoot (d L : ℕ) : ℕ :=
  ((List.range (L + 1)).find? fun r => decide (L ≤ r ^ d)).getD L

/-- Computing `ceilRoot d` in unary is polynomial-time for any fixed degree `d`. -/
@[local fun_prop]
private theorem computableInPolyTime_ceilRoot (d : ℕ) :
    ComputableInPolyTime (ceilRoot d) encUnary encUnary := by
  have _ := unary_pow d
  polytime [ceilRoot]

/-- Upper bound `ceilRoot d L ≤ L`. -/
theorem ceilRoot_le (d L : ℕ) : ceilRoot d L ≤ L := by
  unfold ceilRoot
  cases h : (List.range (L + 1)).find? fun r => decide (L ≤ r ^ d) with
  | none => exact le_rfl
  | some r => exact Nat.le_of_lt_succ (List.mem_range.1 (List.mem_of_find?_eq_some h))

/-- Lower power bound `L ≤ (ceilRoot d L) ^ d` for `1 ≤ d`. -/
theorem le_ceilRoot_pow {d L : ℕ} (hd : 1 ≤ d) : L ≤ (ceilRoot d L) ^ d := by
  unfold ceilRoot
  cases h : (List.range (L + 1)).find? fun r => decide (L ≤ r ^ d) with
  | none => exact Nat.le_self_pow (by omega) L
  | some r => simpa only [Option.getD_some, decide_eq_true_eq] using List.find?_some h

/-- Exact ceiling `d`-th root on perfect `d`-th powers for `1 ≤ d`. -/
theorem ceilRoot_pow_eq {d s : ℕ} (hd : 1 ≤ d) : ceilRoot d (s ^ d) = s := by
  have hs : s < s ^ d + 1 := Nat.lt_succ_of_le (Nat.le_self_pow (by omega) s)
  have hfind : ((List.range (s ^ d + 1)).find? fun r => decide (s ^ d ≤ r ^ d)) = some s :=
    List.find?_eq_some_iff_getElem.2 ⟨by simp, s, by simp [hs], by simp, fun j hj => by
      simp [Nat.pow_lt_pow_left hj (by omega : d ≠ 0)]⟩
  simp [ceilRoot, hfind]

end QuadraticPack

/-! ### Polynomial equivalence relation and indexed characterization of `IndependentSet` -/

/-- Capped target `min (|V| + 1) m` of an `IndependentSet` instance, in unary. -/
@[expose] def indepSetCap (x : IndependentSetInstance) : ℕ :=
  min (x.graph.distinctVertices.length + 1) x.m

attribute [local fun_prop] Graph.computableInPolyTime_distinctVertices
  Graph.computableInPolyTime_adjBool_comp

@[local fun_prop]
private theorem computableInPolyTime_indepSetCap :
    ComputableInPolyTime indepSetCap encIndependentSetInstance encUnary := by
  polytime [indepSetCap]

/-- Polynomial-time unary key encoding `(distinctVertices.length, indepSetCap x)` injectively. -/
@[expose] def indepSetEquivKey (x : IndependentSetInstance) : ℕ :=
  x.graph.distinctVertices.length * (x.graph.distinctVertices.length + 2) + indepSetCap x

private theorem computableInPolyTime_indepSetEquivKey :
    ComputableInPolyTime indepSetEquivKey encIndependentSetInstance encUnary := by
  polytime [indepSetEquivKey]

/-- Equivalence relation on `IndependentSet` instances equating vertex count and capped target. -/
@[expose] def indepSetEquiv (p : IndependentSetInstance × IndependentSetInstance) : Bool :=
  decide (indepSetEquivKey p.1 = indepSetEquivKey p.2)

theorem isPolyEquivalence_indepSetEquiv :
    IsPolyEquivalence encIndependentSetInstance indepSetEquiv :=
  IsPolyEquivalence.of_key computableInPolyTime_indepSetEquivKey

theorem indepSetEquiv_eq_true_iff {x y : IndependentSetInstance} :
    indepSetEquiv (x, y) = true ↔
      x.graph.distinctVertices.length = y.graph.distinctVertices.length ∧
        min (x.graph.distinctVertices.length + 1) x.m =
          min (y.graph.distinctVertices.length + 1) y.m := by
  rw [indepSetEquiv, decide_eq_true_eq, indepSetEquivKey, indepSetEquivKey]
  dsimp only
  change _ ↔ _ ∧ indepSetCap x = indepSetCap y
  have hmono {a b c d : ℕ} (hab : a < b) (hc : c ≤ a + 1) : a * (a + 2) + c < b * (b + 2) + d := by
    have : a + 1 ≤ b := hab
    nlinarith
  refine ⟨fun h => ?_, fun ⟨h1, h2⟩ => by rw [h1, h2]⟩
  have hm : x.graph.distinctVertices.length = y.graph.distinctVertices.length :=
    le_antisymm (not_lt.1 fun hlt => (hmono hlt (Nat.min_le_left _ _)).ne h.symm)
      (not_lt.1 fun hlt => (hmono hlt (Nat.min_le_left _ _)).ne h)
  exact ⟨hm, Nat.add_left_cancel (hm ▸ h)⟩

/-- **Indexed characterization of `IndependentSet`.** An instance `(G, q)` is in `IndependentSet`
iff there is an embedding `f : Fin q ↪ Fin |V|` whose chosen distinct vertices are pairwise
non-adjacent under `G.adjBool`. -/
private theorem mem_IndependentSet_iff_exists_fin (x : IndependentSetInstance) :
    x ∈ IndependentSet ↔
      ∃ f : Fin x.m ↪ Fin x.graph.distinctVertices.length,
        ∀ a b, a ≠ b →
          x.graph.adjBool
            (x.graph.distinctVertices.getD (f a) 0)
            (x.graph.distinctVertices.getD (f b) 0) = false := by
  classical
  rw [IndependentSet, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨S, hInd, hCard⟩
    let e : Fin x.m ≃ S := (Fintype.equivFinOfCardEq (by simp [hCard])).symm
    refine ⟨(e.toEmbedding.trans (.subtype _)).trans x.graph.vertexEquiv.symm.toEmbedding,
      fun a b hab => ?_⟩
    simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply,
      Function.Embedding.coe_subtype, ← x.graph.vertexEquiv_apply, Equiv.apply_symm_apply,
      Graph.adjBool_eq_false_iff]
    exact hInd (e a).property (e b).property fun h => hab (e.injective (Subtype.ext h))
  · rintro ⟨f, hnonadj⟩
    refine ⟨Finset.univ.map (f.trans x.graph.vertexEquiv.toEmbedding), fun u hu v hv huv => ?_,
      by simp⟩
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hu)
    obtain ⟨b, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hv)
    simpa only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Graph.induced_adj,
      x.graph.vertexEquiv_apply, ← Graph.adjBool_eq_false_iff] using
      hnonadj a b fun h => huv (by rw [h])

/-! ### Quadratic OR-packing into `IndependentSet` and `VertexCover` -/

namespace QuadraticPack

/-- Left vertex identifier `(a, i, u) ∈ [0, q) × [0, r) × [0, m)`. -/
@[expose] def leftV (r m a i u : ℕ) : ℕ := (a * r + i) * m + u

/-- Right vertex identifier `(b, j, v) ∈ [0, q) × [0, r) × [0, m)`. -/
@[expose] def rightV (q r m b j v : ℕ) : ℕ := q * r * m + (b * r + j) * m + v

private theorem leftV_lt {q r m a i u : ℕ} (ha : a < q) (hi : i < r) (hu : u < m) :
    leftV r m a i u < q * r * m := by
  have : a * r + i + 1 ≤ q * r := by nlinarith
  unfold leftV
  nlinarith

private theorem rightV_ge (q r m b j v : ℕ) : q * r * m ≤ rightV q r m b j v := by
  unfold rightV
  omega

private theorem leftV_ne_rightV {q r m a i u b j v : ℕ} (ha : a < q) (hi : i < r) (hu : u < m) :
    leftV r m a i u ≠ rightV q r m b j v :=
  Nat.ne_of_lt ((leftV_lt ha hi hu).trans_le (rightV_ge ..))

private theorem rightV_eq (q r m b j v : ℕ) :
    rightV q r m b j v = leftV r m (q + b) j v := by
  unfold rightV leftV
  ring

private theorem leftV_inj {r m a₁ i₁ u₁ a₂ i₂ u₂ : ℕ}
    (hi₁ : i₁ < r) (hu₁ : u₁ < m) (hi₂ : i₂ < r) (hu₂ : u₂ < m)
    (h : leftV r m a₁ i₁ u₁ = leftV r m a₂ i₂ u₂) :
    a₁ = a₂ ∧ i₁ = i₂ ∧ u₁ = u₂ := by
  have hmul {k x₁ y₁ x₂ y₂ : ℕ} (hy₁ : y₁ < k) (hy₂ : y₂ < k)
      (he : x₁ * k + y₁ = x₂ * k + y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
    have hx : x₁ = x₂ :=
      le_antisymm (not_lt.1 fun _ => by nlinarith) (not_lt.1 fun _ => by nlinarith)
    exact ⟨hx, Nat.add_left_cancel (hx ▸ he)⟩
  obtain ⟨hp, hu⟩ := hmul hu₁ hu₂ h
  exact ⟨(hmul hi₁ hi₂ hp).1, (hmul hi₁ hi₂ hp).2, hu⟩

private theorem rightV_inj {q r m b₁ j₁ v₁ b₂ j₂ v₂ : ℕ}
    (hj₁ : j₁ < r) (hv₁ : v₁ < m) (hj₂ : j₂ < r) (hv₂ : v₂ < m)
    (h : rightV q r m b₁ j₁ v₁ = rightV q r m b₂ j₂ v₂) :
    b₁ = b₂ ∧ j₁ = j₂ ∧ v₁ = v₂ := by
  have := leftV_inj hj₁ hv₁ hj₂ hv₂ (by simpa only [rightV_eq] using h)
  omega

/-- Enumerate all triples `(a, (i, u))` with `a < q`, `i < r`, `u < m`. -/
@[expose] def triples (q r m : ℕ) : List (ℕ × (ℕ × ℕ)) :=
  (List.range q).flatMap fun a =>
    (List.range r).flatMap fun i =>
      (List.range m).map fun u => (a, (i, u))

private theorem mem_triples_iff {q r m a i u : ℕ} :
    (a, (i, u)) ∈ triples q r m ↔ a < q ∧ i < r ∧ u < m := by
  simp [triples]

/-- Edges among left vertices enforcing a single choice per clique, common row `i`, and distinct
vertices `u`. -/
@[expose] def leftEdges (q r m : ℕ) : List (ℕ × ℕ) :=
  (triples q r m).flatMap fun ⟨a₁, i₁, u₁⟩ =>
    ((triples q r m).filter fun ⟨a₂, i₂, u₂⟩ =>
      decide (a₁ = a₂) || decide (i₁ ≠ i₂) || decide (u₁ = u₂)).map fun ⟨a₂, i₂, u₂⟩ =>
      (leftV r m a₁ i₁ u₁, leftV r m a₂ i₂ u₂)

/-- Edges among right vertices enforcing a single choice per clique and common column `j`. -/
@[expose] def rightEdges (q r m : ℕ) : List (ℕ × ℕ) :=
  (triples q r m).flatMap fun ⟨b₁, j₁, v₁⟩ =>
    ((triples q r m).filter fun ⟨b₂, j₂, _⟩ =>
      decide (b₁ = b₂) || decide (j₁ ≠ j₂)).map fun ⟨b₂, j₂, v₂⟩ =>
      (rightV q r m b₁ j₁ v₁, rightV q r m b₂ j₂ v₂)

/-- Cross edges between left and right vertices enforcing `u_a = v_a` on matching slots and
non-adjacency in grid instance `(i, j)` across distinct slots. -/
@[expose] def crossEdges (l : List IndependentSetInstance) (q r m : ℕ) : List (ℕ × ℕ) :=
  let x₀ := l.headD default
  (triples q r m).flatMap fun ⟨a, i, u⟩ =>
    ((triples q r m).filter fun ⟨b, j, v⟩ =>
      if decide (a = b) then decide (u ≠ v)
      else
        let x := l.getD (i * r + j) x₀
        x.graph.adjBool
          (x.graph.distinctVertices.getD u 0)
          (x.graph.distinctVertices.getD v 0)).map fun ⟨b, j, v⟩ =>
      (leftV r m a i u, rightV q r m b j v)

/-- The packed `IndependentSet` graph for `l` with parameters `(q, r, m)`. -/
@[expose] def packedGraph (l : List IndependentSetInstance) (q r m : ℕ) : Graph :=
  ⟨List.range (2 * (q * r * m)), leftEdges q r m ++ rightEdges q r m ++ crossEdges l q r m⟩

private theorem mem_leftEdges_iff {q r m u v : ℕ} :
    (u, v) ∈ leftEdges q r m ↔
      ∃ a₁ i₁ u₁ a₂ i₂ u₂, a₁ < q ∧ i₁ < r ∧ u₁ < m ∧ a₂ < q ∧ i₂ < r ∧ u₂ < m ∧
        (a₁ = a₂ ∨ i₁ ≠ i₂ ∨ u₁ = u₂) ∧ leftV r m a₁ i₁ u₁ = u ∧ leftV r m a₂ i₂ u₂ = v := by
  simp only [leftEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.or_eq_true,
    decide_eq_true_eq, Prod.exists, Prod.mk.injEq, mem_triples_iff]
  grind

private theorem mem_rightEdges_iff {q r m u v : ℕ} :
    (u, v) ∈ rightEdges q r m ↔
      ∃ b₁ j₁ v₁ b₂ j₂ v₂, b₁ < q ∧ j₁ < r ∧ v₁ < m ∧ b₂ < q ∧ j₂ < r ∧ v₂ < m ∧
        (b₁ = b₂ ∨ j₁ ≠ j₂) ∧ rightV q r m b₁ j₁ v₁ = u ∧ rightV q r m b₂ j₂ v₂ = v := by
  simp only [rightEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.or_eq_true,
    decide_eq_true_eq, Prod.exists, Prod.mk.injEq, mem_triples_iff]
  grind

private theorem mem_crossEdges_iff {l : List IndependentSetInstance} {q r m u v : ℕ} :
    (u, v) ∈ crossEdges l q r m ↔
      ∃ a i u' b j v', a < q ∧ i < r ∧ u' < m ∧ b < q ∧ j < r ∧ v' < m ∧
        (if a = b then u' ≠ v'
         else
           let x := l.getD (i * r + j) (l.headD default)
           x.graph.adjBool
             (x.graph.distinctVertices.getD u' 0)
             (x.graph.distinctVertices.getD v' 0) = true) ∧
        leftV r m a i u' = u ∧ rightV q r m b j v' = v := by
  simp only [crossEdges, List.mem_flatMap, List.mem_map, List.mem_filter, Prod.exists,
    Prod.mk.injEq, mem_triples_iff, apply_ite (· = true), decide_eq_true_eq]
  grind

private theorem not_mem_leftEdges {q r m u v : ℕ} (h : q * r * m ≤ u ∨ q * r * m ≤ v) :
    (u, v) ∉ leftEdges q r m := fun he => by
  obtain ⟨_, _, _, _, _, _, ha₁, hi₁, hu₁, ha₂, hi₂, hu₂, _, rfl, rfl⟩ := mem_leftEdges_iff.1 he
  exact h.elim (Nat.not_le.2 (leftV_lt ha₁ hi₁ hu₁)) (Nat.not_le.2 (leftV_lt ha₂ hi₂ hu₂))

private theorem not_mem_rightEdges {q r m u v : ℕ} (h : u < q * r * m ∨ v < q * r * m) :
    (u, v) ∉ rightEdges q r m := fun he => by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, rfl⟩ := mem_rightEdges_iff.1 he
  exact h.elim (Nat.not_lt.2 (rightV_ge ..)) (Nat.not_lt.2 (rightV_ge ..))

private theorem not_mem_crossEdges {l : List IndependentSetInstance} {q r m u v : ℕ}
    (h : q * r * m ≤ u ∨ v < q * r * m) : (u, v) ∉ crossEdges l q r m := fun he => by
  obtain ⟨_, _, _, _, _, _, ha, hi, hu, _, _, _, _, rfl, rfl⟩ := mem_crossEdges_iff.1 he
  exact h.elim (Nat.not_le.2 (leftV_lt ha hi hu)) (Nat.not_lt.2 (rightV_ge ..))

private theorem adj_left_left {l : List IndependentSetInstance} {q r m a₁ i₁ u₁ a₂ i₂ u₂ : ℕ}
    (ha₁ : a₁ < q) (hi₁ : i₁ < r) (hu₁ : u₁ < m) (ha₂ : a₂ < q) (hi₂ : i₂ < r) (hu₂ : u₂ < m) :
    (packedGraph l q r m).toSimpleGraph.Adj (leftV r m a₁ i₁ u₁) (leftV r m a₂ i₂ u₂) ↔
      leftV r m a₁ i₁ u₁ ≠ leftV r m a₂ i₂ u₂ ∧ (a₁ = a₂ ∨ i₁ ≠ i₂ ∨ u₁ = u₂) := by
  simp only [Graph.toSimpleGraph_adj, packedGraph, List.mem_append,
    not_mem_rightEdges (Or.inl (leftV_lt ha₁ hi₁ hu₁)),
    not_mem_rightEdges (Or.inl (leftV_lt ha₂ hi₂ hu₂)),
    not_mem_crossEdges (Or.inr (leftV_lt ha₁ hi₁ hu₁)),
    not_mem_crossEdges (Or.inr (leftV_lt ha₂ hi₂ hu₂)), or_false, mem_leftEdges_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_,
    fun hc => Or.inl ⟨_, _, _, _, _, _, ha₁, hi₁, hu₁, ha₂, hi₂, hu₂, hc, rfl, rfl⟩⟩
  rcases h with ⟨_, _, _, _, _, _, _, hi₁', hu₁', _, hi₂', hu₂', hc, h1, h2⟩ |
    ⟨_, _, _, _, _, _, _, hi₂', hu₂', _, hi₁', hu₁', hc, h2, h1⟩ <;>
  · obtain ⟨rfl, rfl, rfl⟩ := leftV_inj hi₁' hu₁' hi₁ hu₁ h1
    obtain ⟨rfl, rfl, rfl⟩ := leftV_inj hi₂' hu₂' hi₂ hu₂ h2
    grind

private theorem adj_right_right {l : List IndependentSetInstance} {q r m b₁ j₁ v₁ b₂ j₂ v₂ : ℕ}
    (hb₁ : b₁ < q) (hj₁ : j₁ < r) (hv₁ : v₁ < m) (hb₂ : b₂ < q) (hj₂ : j₂ < r) (hv₂ : v₂ < m) :
    (packedGraph l q r m).toSimpleGraph.Adj
        (rightV q r m b₁ j₁ v₁) (rightV q r m b₂ j₂ v₂) ↔
      rightV q r m b₁ j₁ v₁ ≠ rightV q r m b₂ j₂ v₂ ∧ (b₁ = b₂ ∨ j₁ ≠ j₂) := by
  simp only [Graph.toSimpleGraph_adj, packedGraph, List.mem_append,
    not_mem_leftEdges (Or.inl (rightV_ge q r m b₁ j₁ v₁)),
    not_mem_leftEdges (Or.inl (rightV_ge q r m b₂ j₂ v₂)),
    not_mem_crossEdges (Or.inl (rightV_ge q r m b₁ j₁ v₁)),
    not_mem_crossEdges (Or.inl (rightV_ge q r m b₂ j₂ v₂)), or_false, false_or, mem_rightEdges_iff]
  refine and_congr_right fun _ => ⟨fun h => ?_,
    fun hc => Or.inl ⟨_, _, _, _, _, _, hb₁, hj₁, hv₁, hb₂, hj₂, hv₂, hc, rfl, rfl⟩⟩
  rcases h with ⟨_, _, _, _, _, _, _, hj₁', hv₁', _, hj₂', hv₂', hc, h1, h2⟩ |
    ⟨_, _, _, _, _, _, _, hj₂', hv₂', _, hj₁', hv₁', hc, h2, h1⟩ <;>
  · obtain ⟨rfl, rfl, rfl⟩ := rightV_inj hj₁' hv₁' hj₁ hv₁ h1
    obtain ⟨rfl, rfl, rfl⟩ := rightV_inj hj₂' hv₂' hj₂ hv₂ h2
    grind

private theorem adj_left_right {l : List IndependentSetInstance} {q r m a i u b j v : ℕ}
    (ha : a < q) (hi : i < r) (hu : u < m) (hb : b < q) (hj : j < r) (hv : v < m) :
    (packedGraph l q r m).toSimpleGraph.Adj (leftV r m a i u) (rightV q r m b j v) ↔
      (if a = b then u ≠ v
       else
         let x := l.getD (i * r + j) (l.headD default)
         x.graph.adjBool
           (x.graph.distinctVertices.getD u 0)
           (x.graph.distinctVertices.getD v 0) = true) := by
  simp only [Graph.toSimpleGraph_adj, packedGraph, List.mem_append, leftV_ne_rightV ha hi hu,
    ne_eq, not_false_eq_true, true_and, not_mem_leftEdges (Or.inr (rightV_ge q r m b j v)),
    not_mem_leftEdges (Or.inl (rightV_ge q r m b j v)),
    not_mem_rightEdges (Or.inl (leftV_lt ha hi hu)),
    not_mem_rightEdges (Or.inr (leftV_lt ha hi hu)),
    not_mem_crossEdges (Or.inl (rightV_ge q r m b j v)),
    or_false, false_or, mem_crossEdges_iff]
  refine ⟨fun ⟨_, _, _, _, _, _, _, hi', hu', _, hj', hv', hc, h1, h2⟩ => ?_,
    fun hc => ⟨_, _, _, _, _, _, ha, hi, hu, hb, hj, hv, hc, rfl, rfl⟩⟩
  obtain ⟨rfl, rfl, rfl⟩ := leftV_inj hi' hu' hi hu h1
  obtain ⟨rfl, rfl, rfl⟩ := rightV_inj hj' hv' hj hv h2
  exact hc

private theorem decode_left {r m w : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m) :
    ∃ i u, i < r ∧ u < m ∧ w = leftV r m (w / (r * m)) i u := by
  refine ⟨(w % (r * m)) / m, w % m,
    Nat.div_lt_of_lt_mul (mul_comm r m ▸ Nat.mod_lt _ (Nat.mul_pos hr hm)),
    Nat.mod_lt _ hm, ?_⟩
  conv_lhs =>
    rw [← Nat.div_add_mod w (r * m), ← Nat.div_add_mod (w % (r * m)) m,
      Nat.mod_mod_of_dvd w (dvd_mul_left m r)]
  unfold leftV
  ring

/-- An independent set of size `2 * q` in `packedGraph l q r m` chooses one vertex from each left
clique `L_a` and each right clique `R_b`. -/
private theorem exists_slot_representatives {l : List IndependentSetInstance} {q r m : ℕ}
    {S : Finset ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (hSV : ∀ w ∈ S, w ∈ (packedGraph l q r m).vertices)
    (hInd : (packedGraph l q r m).toSimpleGraph.IsIndepSet (S : Set ℕ))
    (hCard : S.card = 2 * q) :
    (∀ a < q, ∃ i u, i < r ∧ u < m ∧ leftV r m a i u ∈ S) ∧
    (∀ b < q, ∃ j v, j < r ∧ v < m ∧ rightV q r m b j v ∈ S) := by
  classical
  have hlt {w} (hw : w ∈ S) : w / (r * m) < 2 * q :=
    Nat.div_lt_of_lt_mul ((List.mem_range.1 (hSV w hw)).trans_eq (by ring))
  have hinj : Set.InjOn (· / (r * m)) S := fun w₁ hw₁ w₂ hw₂ hseq => by
    dsimp only at hseq
    by_contra hne
    obtain ⟨i₁, u₁, hi₁, hu₁, hw₁'⟩ := decode_left hr hm (w := w₁)
    obtain ⟨i₂, u₂, hi₂, hu₂, hw₂'⟩ := decode_left hr hm (w := w₂)
    by_cases hq : w₁ / (r * m) < q
    · exact hInd hw₁ hw₂ hne (hw₁' ▸ hw₂' ▸
        (adj_left_left hq hi₁ hu₁ (hseq ▸ hq) hi₂ hu₂).2 ⟨hw₁' ▸ hw₂' ▸ hne, Or.inl hseq⟩)
    · have := hlt hw₁
      rw [← hseq] at hw₂'
      rw [show w₁ / (r * m) = q + (w₁ / (r * m) - q) by omega, ← rightV_eq] at hw₁' hw₂'
      exact hInd hw₁ hw₂ hne (hw₁' ▸ hw₂' ▸
        (adj_right_right (by omega) hi₁ hu₁ (by omega) hi₂ hu₂).2 ⟨hw₁' ▸ hw₂' ▸ hne, Or.inl rfl⟩)
  have himg : S.image (· / (r * m)) = Finset.range (2 * q) :=
    Finset.eq_of_subset_of_card_le
      (Finset.image_subset_iff.2 fun _ hw => Finset.mem_range.2 (hlt hw))
      (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, hCard])
  have hrep {s} (hs : s < 2 * q) : ∃ i u, i < r ∧ u < m ∧ leftV r m s i u ∈ S := by
    obtain ⟨w, hw, hsw⟩ := Finset.mem_image.1 (himg.symm ▸ Finset.mem_range.2 hs)
    obtain ⟨i, u, hi, hu, hw'⟩ := decode_left hr hm (w := w)
    exact ⟨i, u, hi, hu, hsw ▸ hw' ▸ hw⟩
  exact ⟨fun _ _ => hrep (by omega), fun _ _ => by simpa only [rightV_eq] using hrep (by omega)⟩

/-- Soundness of `packedGraph`: a `(2 * q)`-independent set projects to a `q`-independent set in
some member of `l`. -/
private theorem exists_mem_of_packedGraph_mem {l : List IndependentSetInstance} {q r m : ℕ}
    (hl : l ≠ []) (hq : 1 ≤ q) (hqm : q ≤ m) (hr : 1 ≤ r)
    (heq : ∀ x ∈ l, x.graph.distinctVertices.length = m ∧ x.m = q)
    (hpack : (⟨packedGraph l q r m, 2 * q⟩ : IndependentSetInstance) ∈ IndependentSet) :
    ∃ x ∈ l, x ∈ IndependentSet := by
  obtain ⟨S, hSV, hInd, hCard⟩ := mem_IndependentSet_iff.1 hpack
  obtain ⟨hexL, hexR⟩ := exists_slot_representatives hr (le_trans hq hqm) hSV hInd hCard
  choose iL uL hiL huL hLS using fun a : Fin q => hexL a.val a.isLt
  choose jR vR hjR hvR hRS using fun b : Fin q => hexR b.val b.isLt
  let a0 : Fin q := ⟨0, hq⟩
  have hnoL {a b : Fin q} (hab : a ≠ b) : ¬ (iL a ≠ iL b ∨ uL a = uL b) := fun hc => by
    have hneV : leftV r m a.val (iL a) (uL a) ≠ leftV r m b.val (iL b) (uL b) := fun h =>
      hab (Fin.ext (leftV_inj (hiL a) (huL a) (hiL b) (huL b) h).1)
    exact hInd (hLS a) (hLS b) hneV
      ((adj_left_left a.isLt (hiL a) (huL a) b.isLt (hiL b) (huL b)).2 ⟨hneV, Or.inr hc⟩)
  have hi_eq (a : Fin q) : iL a = iL a0 :=
    if ha0 : a = a0 then ha0 ▸ rfl else Classical.not_not.1 fun h => hnoL ha0 (Or.inl h)
  have hu_inj : Function.Injective uL := fun a b hab =>
    Classical.byContradiction fun hne => hnoL hne (Or.inr hab)
  have hj_eq (b : Fin q) : jR b = jR a0 := Classical.byContradiction fun hne =>
    have hneV : rightV q r m b.val (jR b) (vR b) ≠ rightV q r m a0.val (jR a0) (vR a0) := fun h =>
      hne (rightV_inj (hjR b) (hvR b) (hjR a0) (hvR a0) h).2.1
    hInd (hRS b) (hRS a0) hneV ((adj_right_right b.isLt (hjR b) (hvR b)
      a0.isLt (hjR a0) (hvR a0)).2 ⟨hneV, Or.inr hne⟩)
  have huv_eq (a : Fin q) : uL a = vR a := Classical.byContradiction fun hne =>
    hInd (hLS a) (hRS a) (leftV_ne_rightV a.isLt (hiL a) (huL a))
      ((adj_left_right a.isLt (hiL a) (huL a) a.isLt (hjR a) (hvR a)).2 (by simp [hne]))
  let idx := iL a0 * r + jR a0
  have hxmem : l.getD idx (l.headD default) ∈ l := by
    by_cases h : idx < l.length
    · simp [List.getD_eq_getElem?_getD, h]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      exact match l, hl with | _ :: _, _ => List.mem_cons_self
  obtain ⟨hxm, hxq⟩ := heq _ hxmem
  let e : Fin (l.getD idx (l.headD default)).m ≃ Fin q := finCongr hxq
  refine ⟨_, hxmem, (mem_IndependentSet_iff_exists_fin _).2
    ⟨⟨fun a => ⟨uL (e a), hxm ▸ huL _⟩, fun a b h => e.injective (hu_inj (congrArg Fin.val h))⟩,
      fun a b hab => ?_⟩⟩
  have hnotAdj := mt (adj_left_right (e a).isLt (hiL _) (huL _) (e b).isLt (hjR _) (hvR _)).2
    (hInd (hLS (e a)) (hRS (e b)) (leftV_ne_rightV (e a).isLt (hiL _) (huL _)))
  simp only [show (e a).val ≠ (e b).val from fun h => hab (e.injective (Fin.ext h)), ↓reduceIte,
    hi_eq (e a), hj_eq (e b), ← huv_eq (e b)] at hnotAdj
  exact Bool.eq_false_iff.2 hnotAdj

/-- Completeness of `packedGraph`: a `q`-independent set in any member of `l` lifts to a
`(2 * q)`-independent set in `packedGraph l q r m`. -/
private theorem packedGraph_mem_of_exists_mem {l : List IndependentSetInstance} {q r m : ℕ}
    (hr : 1 ≤ r) (hLr : l.length ≤ r ^ 2)
    (heq : ∀ x ∈ l, x.graph.distinctVertices.length = m ∧ x.m = q)
    (hex : ∃ x ∈ l, x ∈ IndependentSet) :
    (⟨packedGraph l q r m, 2 * q⟩ : IndependentSetInstance) ∈ IndependentSet := by
  classical
  obtain ⟨x, hxl, hxInd⟩ := hex
  obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 hxl
  have hi0 : idx / r < r := Nat.div_lt_of_lt_mul (by nlinarith)
  have hj0 : idx % r < r := Nat.mod_lt idx hr
  have hxget : l.getD (idx / r * r + idx % r) (l.headD default) = x := by
    rw [mul_comm (idx / r) r, Nat.div_add_mod]
    simp [List.getD_eq_getElem?_getD, hidx_lt, hidx_eq]
  obtain ⟨hxm, hxq⟩ := heq x hxl
  obtain ⟨f, hnonadj⟩ := (mem_IndependentSet_iff_exists_fin x).1 hxInd
  let u : Fin q ↪ Fin m :=
    (finCongr hxq.symm).toEmbedding.trans (f.trans (finCongr hxm).toEmbedding)
  let φ : Fin q ⊕ Fin q ↪ ℕ :=
    ⟨Sum.elim (fun a => leftV r m a.val (idx / r) (u a))
      (fun b => rightV q r m b.val (idx % r) (u b)), by
      rintro (a | b) (a' | b') h
      · exact congrArg Sum.inl (Fin.ext (leftV_inj hi0 (u a).isLt hi0 (u a').isLt h).1)
      · exact absurd h (leftV_ne_rightV a.isLt hi0 (u a).isLt)
      · exact absurd h.symm (leftV_ne_rightV a'.isLt hi0 (u a').isLt)
      · exact congrArg Sum.inr (Fin.ext (rightV_inj hj0 (u b).isLt hj0 (u b').isLt h).1)⟩
  have hnoCross (a b : Fin q) : ¬ (packedGraph l q r m).toSimpleGraph.Adj
      (leftV r m a.val (idx / r) (u a)) (rightV q r m b.val (idx % r) (u b)) := by
    rw [adj_left_right a.isLt hi0 (u a).isLt b.isLt hj0 (u b).isLt]
    split_ifs with hab
    · simp [Fin.ext hab]
    · rw [hxget]
      simpa [u] using Bool.eq_false_iff.1 (hnonadj (finCongr hxq.symm a)
        (finCongr hxq.symm b) fun h => hab (congrArg Fin.val ((finCongr hxq.symm).injective h)))
  refine mem_IndependentSet_iff.2 ⟨Finset.univ.map φ, fun w hw => ?_,
    fun w₁ hw₁ w₂ hw₂ hne => ?_, by simp [two_mul]⟩
  · obtain ⟨a | b, -, rfl⟩ := Finset.mem_map.1 hw
    · exact List.mem_range.2 ((leftV_lt a.isLt hi0 (u a).isLt).trans_le (by omega))
    · exact List.mem_range.2 ((rightV_eq ..).le.trans_lt
        ((leftV_lt (show q + b.val < 2 * q by omega) hj0 (u b).isLt).trans_eq (by ring)))
  · obtain ⟨a | b, -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hw₁) <;>
      obtain ⟨a' | b', -, rfl⟩ := Finset.mem_map.1 (Finset.mem_coe.1 hw₂)
    · exact fun hadj =>
        ((adj_left_left a.isLt hi0 (u a).isLt a'.isLt hi0 (u a').isLt).1 hadj).2.elim
          (fun h => hne (congrArg (φ ∘ Sum.inl) (Fin.ext h)))
          (·.elim (· rfl) fun h => hne (congrArg (φ ∘ Sum.inl) (u.injective (Fin.ext h))))
    · exact hnoCross a b'
    · exact fun h => hnoCross a' b h.symm
    · exact fun hadj =>
        ((adj_right_right b.isLt hj0 (u b).isLt b'.isLt hj0 (u b').isLt).1 hadj).2.elim
          (fun h => hne (congrArg (φ ∘ Sum.inr) (Fin.ext h))) (· rfl)

end QuadraticPack

/-- **Quadratic OR-packing of `IndependentSet` into `IndependentSet`.**
On a nonempty list of equivalent instances with common `(m, q)`:
- if `q = 0`, outputs the trivial yes-instance `(⟨[], []⟩, 0)`;
- if `q > m`, outputs the trivial no-instance `(⟨[], []⟩, 1)`;
- if `1 ≤ q ≤ m`, outputs `(packedGraph l q (QuadraticPack.ceilRoot 2 l.length) m, 2 * q)`. -/
@[expose] def packIndependentSet (l : List IndependentSetInstance) : IndependentSetInstance :=
  let x₀ := l.headD default
  let m := x₀.graph.distinctVertices.length
  let q := indepSetCap x₀
  if q = 0 then ⟨⟨[], []⟩, 0⟩
  else if m < q then ⟨⟨[], []⟩, 1⟩
  else ⟨QuadraticPack.packedGraph l q (QuadraticPack.ceilRoot 2 l.length) m, 2 * q⟩

/-- **Quadratic OR-packing of `IndependentSet` into `VertexCover`.** -/
@[expose] def packVertexCover (l : List IndependentSetInstance) : VertexCoverInstance :=
  IndependentSet.toVertexCover (packIndependentSet l)

/-- Correctness of `packIndependentSet` on nonempty lists of `indepSetEquiv`-related instances. -/
theorem packIndependentSet_mem_iff {l : List IndependentSetInstance} (hl : l ≠ [])
    (hrel : ∀ x ∈ l, ∀ y ∈ l, indepSetEquiv (x, y) = true) :
    packIndependentSet l ∈ IndependentSet ↔ ∃ x ∈ l, x ∈ IndependentSet := by
  have hx₀ : l.headD default ∈ l := match l, hl with | _ :: _, _ => List.mem_cons_self
  have hall x hx := indepSetEquiv_eq_true_iff.1 (hrel x hx _ hx₀)
  unfold packIndependentSet
  dsimp only
  split_ifs with hq0 hmq
  · simp only [indepSetCap, min_eq_iff, Nat.succ_ne_zero, false_and, false_or] at hq0
    exact iff_of_true (mem_IndependentSet_iff.2 ⟨∅, by simp, by simp [SimpleGraph.isNIndepSet_iff]⟩)
      ⟨_, hx₀, mem_IndependentSet_iff.2 ⟨∅, by simp,
        hq0.1.symm ▸ by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  · refine iff_of_false (fun h => Fin.elim0 (((mem_IndependentSet_iff_exists_fin _).1 h).choose 0))
      fun ⟨x, hx, hxInd⟩ => ?_
    obtain ⟨f, _⟩ := (mem_IndependentSet_iff_exists_fin x).1 hxInd
    have hle : x.m ≤ x.graph.distinctVertices.length := by
      simpa using Fintype.card_le_of_injective f f.injective
    have := hall x hx
    unfold indepSetCap at hmq
    omega
  · have hLr := QuadraticPack.le_ceilRoot_pow (d := 2) (L := l.length) (by omega)
    have hr1 : 1 ≤ QuadraticPack.ceilRoot 2 l.length := by
      have := List.length_pos_iff.2 hl
      nlinarith
    have heq x (hx : x ∈ l) :
        x.graph.distinctVertices.length = (l.headD default).graph.distinctVertices.length ∧
          x.m = indepSetCap (l.headD default) := by
      have := hall x hx
      unfold indepSetCap at hmq ⊢
      omega
    exact ⟨QuadraticPack.exists_mem_of_packedGraph_mem hl (by omega) (by omega) hr1 heq,
      QuadraticPack.packedGraph_mem_of_exists_mem hr1 hLr heq⟩

/-- Correctness of `packVertexCover` on nonempty lists of `indepSetEquiv`-related instances. -/
theorem packVertexCover_mem_iff {l : List IndependentSetInstance} (hl : l ≠ [])
    (hrel : ∀ x ∈ l, ∀ y ∈ l, indepSetEquiv (x, y) = true) :
    packVertexCover l ∈ VertexCover ↔ ∃ x ∈ l, x ∈ IndependentSet :=
  (IndependentSet.toVertexCover_mem_iff _).trans (packIndependentSet_mem_iff hl hrel)

/-- Vertex-count bound for `packIndependentSet`. -/
theorem packIndependentSet_vertices_le (l : List IndependentSetInstance) :
    (packIndependentSet l).graph.distinctVertices.length ≤
      2 * QuadraticPack.ceilRoot 2 l.length *
        ((l.headD default).graph.distinctVertices.length + 1) ^ 2 := by
  unfold packIndependentSet
  dsimp only
  split_ifs with hq0 hmq
  · simp [Graph.length_distinctVertices]
  · simp [Graph.length_distinctVertices]
  · simp only [QuadraticPack.packedGraph, Graph.length_distinctVertices, List.toFinset_range,
      Finset.card_range]
    rw [Graph.length_distinctVertices] at hmq
    have h1 : indepSetCap (l.headD default) * (l.headD default).graph.vertices.toFinset.card ≤
        ((l.headD default).graph.vertices.toFinset.card + 1) ^ 2 := by nlinarith
    nlinarith [Nat.mul_le_mul_left (2 * QuadraticPack.ceilRoot 2 l.length) h1]

/-- Parameter bound for `packVertexCover`: the cover target is at most the vertex count + 1,
and in particular at most `2 * r * (m + 1) ^ 2` when `1 ≤ r` or `1 ≤ m`. -/
theorem packVertexCover_k_le (l : List IndependentSetInstance) :
    (packVertexCover l).k ≤
      2 * QuadraticPack.ceilRoot 2 l.length *
        ((l.headD default).graph.distinctVertices.length + 1) ^ 2 + 1 := by
  unfold packVertexCover IndependentSet.toVertexCover
  dsimp only
  have hV := packIndependentSet_vertices_le l
  rw [Graph.length_distinctVertices] at hV
  split_ifs <;> omega

/-! ### Polynomial-time computability of the quadratic packing -/

section PolyTime

attribute [local fun_prop] computableInPolyTime_indepSetCap
  QuadraticPack.computableInPolyTime_ceilRoot Graph.computableInPolyTime_distinctVertices
  Graph.computableInPolyTime_adjBool_comp
attribute [local program_certificate] encGraph_mk_polyTime encIndependentSetInstance_mk_polyTime

@[local fun_prop]
private theorem computableInPolyTime_triples {α : Type} {enc : α ↪ List Bool} {q r m : α → ℕ}
    (hq : ComputableInPolyTime q enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => QuadraticPack.triples (q x) (r x) (m x)) enc
      (encList (encProd encUnary (encProd encUnary encUnary))) := by
  polytime [QuadraticPack.triples]

@[local fun_prop]
private theorem computableInPolyTime_leftEdges {α : Type} {enc : α ↪ List Bool} {q r m : α → ℕ}
    (hq : ComputableInPolyTime q enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => QuadraticPack.leftEdges (q x) (r x) (m x)) enc
      (encList (encProd encNat encNat)) := by
  polytime [QuadraticPack.leftEdges, QuadraticPack.leftV]

@[local fun_prop]
private theorem computableInPolyTime_rightEdges {α : Type} {enc : α ↪ List Bool} {q r m : α → ℕ}
    (hq : ComputableInPolyTime q enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => QuadraticPack.rightEdges (q x) (r x) (m x)) enc
      (encList (encProd encNat encNat)) := by
  polytime [QuadraticPack.rightEdges, QuadraticPack.rightV]

@[local fun_prop]
private theorem computableInPolyTime_crossEdges {α : Type} {enc : α ↪ List Bool}
    {l : α → List IndependentSetInstance} {q r m : α → ℕ}
    (hl : ComputableInPolyTime l enc (encList encIndependentSetInstance))
    (hq : ComputableInPolyTime q enc encUnary) (hr : ComputableInPolyTime r enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) :
    ComputableInPolyTime (fun x => QuadraticPack.crossEdges (l x) (q x) (r x) (m x)) enc
      (encList (encProd encNat encNat)) := by
  polytime [QuadraticPack.crossEdges, QuadraticPack.leftV, QuadraticPack.rightV]

/-- `packIndependentSet` is computable in polynomial time. -/
theorem computableInPolyTime_packIndependentSet :
    ComputableInPolyTime packIndependentSet (encList encIndependentSetInstance)
      encIndependentSetInstance := by
  have _ : ComputableInPolyTime List.range encUnary (encList encNat) :=
    range.reencodeList unary_to_binary
  polytime [packIndependentSet, QuadraticPack.packedGraph]

/-- `packVertexCover` is computable in polynomial time. -/
theorem computableInPolyTime_packVertexCover :
    ComputableInPolyTime packVertexCover (encList encIndependentSetInstance)
      encVertexCoverInstance :=
  IndependentSet.computableInPolyTime_toVertexCover.comp computableInPolyTime_packIndependentSet

end PolyTime

/-! ### Conditional `O(|V| ^ (2 - ε))` and `O(k ^ (2 - ε))` lower bounds -/

/-- For any nonempty list `l` of `IndependentSetInstance`s encoded in at most `n` bits each, the
head instance has at most `n` distinct vertices. -/
private theorem head_distinctVertices_le_of_mem_len {l : List IndependentSetInstance} {n : ℕ}
    (hl : l ≠ []) (hlen : ∀ a ∈ l, (encIndependentSetInstance a).length ≤ n) :
    (l.headD default).graph.distinctVertices.length ≤ n := by
  have _ := (l.headD default).graph.length_distinctVertices_le
  have h2 := hlen _ (show l.headD default ∈ l from match l, hl with | _ :: _, _ => .head _)
  enc_len [encIndependentSetInstance_apply, encIndependentSetInstanceFields] at h2

/-- Quadratic vertex-count bound for `packIndependentSet` on `s ^ 2` instances of size at
most `n`. -/
theorem packIndependentSet_vertices_le_of_pow {n s : ℕ} {l : List IndependentSetInstance}
    (hlen : l.length = s ^ 2)
    (hl : ∀ a ∈ l, (encIndependentSetInstance a).length ≤ n) :
    (packIndependentSet l).graph.distinctVertices.length ≤ 2 * s * (n + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    simp [show (packIndependentSet []).graph.distinctVertices.length = 0 by decide]
  · have hm := head_distinctVertices_le_of_mem_len
      (List.ne_nil_of_length_pos (hlen ▸ Nat.pow_pos hs)) hl
    have hV := packIndependentSet_vertices_le l
    rw [hlen, QuadraticPack.ceilRoot_pow_eq (by omega)] at hV
    exact hV.trans (by gcongr)

/-- Quadratic cover-target bound for `packVertexCover` on `s ^ 2` instances of size at most `n`. -/
theorem packVertexCover_k_le_of_pow {n s : ℕ} {l : List IndependentSetInstance}
    (hlen : l.length = s ^ 2)
    (hl : ∀ a ∈ l, (encIndependentSetInstance a).length ≤ n) :
    (packVertexCover l).k ≤ 3 * s * (n + 1) ^ 2 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · obtain rfl : l = [] := List.eq_nil_of_length_eq_zero (by simpa using hlen)
    simp [show (packVertexCover []).k = 0 by decide]
  · have hm := head_distinctVertices_le_of_mem_len
      (List.ne_nil_of_length_pos (hlen ▸ Nat.pow_pos hs)) hl
    have hk := packVertexCover_k_le l
    rw [hlen, QuadraticPack.ceilRoot_pow_eq (by omega)] at hk
    nlinarith [Nat.mul_pos hs (Nat.one_le_pow 2 _ (Nat.succ_pos n)),
      (by gcongr : 2 * s * ((l.headD default).graph.distinctVertices.length + 1) ^ 2 ≤
        2 * s * (n + 1) ^ 2)]

/-- The vertex count of `packIndependentSet` grows polynomially in the encoded list length. -/
theorem polyBounded_packIndependentSet_vertices :
    PolyBounded
      (fun l : List IndependentSetInstance => (encList encIndependentSetInstance l).length)
      (fun l => (packIndependentSet l).graph.distinctVertices.length) :=
  (by growth_poly : PolyBounded
    (fun l : List IndependentSetInstance => (encList encIndependentSetInstance l).length)
    (fun l => 2 * (encList encIndependentSetInstance l).length *
      ((encList encIndependentSetInstance l).length + 1) ^ 2)).mono fun l =>
    (packIndependentSet_vertices_le l).trans <| by
      have hr : QuadraticPack.ceilRoot 2 l.length ≤ (encList encIndependentSetInstance l).length :=
        (QuadraticPack.ceilRoot_le 2 l.length).trans (length_le_length_encList _ l)
      have hm : (l.headD default).graph.distinctVertices.length ≤
          (encList encIndependentSetInstance l).length :=
        match l with
        | [] => by
          simp [show (default : IndependentSetInstance).graph.distinctVertices.length = 0 by decide]
        | _ :: _ => head_distinctVertices_le_of_mem_len (List.cons_ne_nil _ _) fun _ ha =>
            length_le_encList_of_mem encIndependentSetInstance ha
      gcongr

/-- **Quadratic sparsification lower bound for `VertexCover` parameterized by `|V|` (oracle
protocols)** ([DellVanMelkebeek2014]): for every real `e < 2`, any oracle communication protocol
for `VertexCover` of cost `O(|V| ^ e)` bits collapses `coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_vertices {e : ℝ} (he : e < 2)
    (h : HasExpOracleProtocol encVertexCoverInstance
      (fun x => x.graph.distinctVertices.length) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expOracleProtocol_packing (d := 2) (by omega) (by exact_mod_cast he)
    IndependentSet_npHard isPolyEquivalence_indepSetEquiv computableInPolyTime_packVertexCover
    (fun _ hl hrel => packVertexCover_mem_iff hl hrel) (K := 2) (E := 2)
    (fun _ _ _ _ hlen hl _ => packIndependentSet_vertices_le_of_pow hlen hl) h encC

/-- **Quadratic compression lower bound for `VertexCover` parameterized by `|V|`**
([DellVanMelkebeek2014]): for every real `e < 2`, any compression of `VertexCover` into bit-size
`O(|V| ^ e)` collapses `coNP ⊆ NP/poly`. Matches `VertexCover_hasExpCompression_two` at `e = 2`. -/
theorem coNP_subset_NPPoly_of_expCompression_VertexCover_vertices {e : ℝ} (he : e < 2)
    (h : HasExpCompression encVertexCoverInstance
      (fun x => x.graph.distinctVertices.length) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expCompression_packing (d := 2) (by omega) (by exact_mod_cast he)
    IndependentSet_npHard isPolyEquivalence_indepSetEquiv computableInPolyTime_packVertexCover
    polyBounded_packIndependentSet_vertices (fun _ hl hrel => packVertexCover_mem_iff hl hrel)
    (K := 2) (E := 2)
    (fun _ _ _ _ hlen hl _ => packIndependentSet_vertices_le_of_pow hlen hl) h encC

/-- **Quadratic kernelization lower bound for `VertexCover` parameterized by `|V|`**
([DellVanMelkebeek2014]). -/
theorem coNP_subset_NPPoly_of_expKernel_VertexCover_vertices {e : ℝ} (he : e < 2)
    (h : HasExpKernel encVertexCoverInstance
      (fun x => x.graph.distinctVertices.length) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_vertices he h.hasExpOracleProtocol encC

/-- **Quadratic oracle-protocol lower bound for `VertexCover` parameterized by target `k`**
([DellVanMelkebeek2014]): for every real `e < 2`, any oracle communication protocol for
`VertexCover` of cost `O(k ^ e)` bits collapses `coNP ⊆ NP/poly`. -/
theorem coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param {e : ℝ} (he : e < 2)
    (h : HasExpOracleProtocol encVertexCoverInstance (fun x => x.k) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expOracleProtocol_packing (d := 2) (by omega) (by exact_mod_cast he)
    IndependentSet_npHard isPolyEquivalence_indepSetEquiv computableInPolyTime_packVertexCover
    (fun _ hl hrel => packVertexCover_mem_iff hl hrel) (K := 3) (E := 2)
    (fun _ _ _ _ hlen hl _ => packVertexCover_k_le_of_pow hlen hl) h encC

/-- **Quadratic kernelization lower bound for `VertexCover` parameterized by target `k`**
([DellVanMelkebeek2014]). -/
theorem coNP_subset_NPPoly_of_expKernel_VertexCover_param {e : ℝ} (he : e < 2)
    (h : HasExpKernel encVertexCoverInstance (fun x => x.k) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_param he h.hasExpOracleProtocol encC

/-- Polynomial-hierarchy collapse `PH = Σ₃` ([Yap][Yap1983]) from any `O(|V| ^ e)` (`e < 2`)
oracle communication protocol for `VertexCover`. -/
theorem PH_eq_SigmaP_three_of_expOracleProtocol_VertexCover_vertices {e : ℝ} (he : e < 2)
    (h : HasExpOracleProtocol encVertexCoverInstance
      (fun x => x.graph.distinctVertices.length) VertexCover e)
    {γ : Type} (encC : γ ↪ List Bool) : PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly
    (coNP_subset_NPPoly_of_expOracleProtocol_VertexCover_vertices he h)

/-! ### Matching upper bounds (non-vacuity and sharpness at exponent `2`) -/

/-- Adjacency-matrix bit-string representation of a `VertexCover` instance of length
`|V| ^ 2 + |V| + 3`: unary prefix encoding `(q, |V|)` with `q = min (|V| + 1) k`, followed by the
`|V| × |V|` adjacency bits on `distinctVertices`. -/
@[expose] def vertexCoverMatrixCode (x : VertexCoverInstance) : List Bool :=
  let vs := x.graph.distinctVertices
  let n := vs.length
  let q := min (n + 1) x.k
  List.replicate q true ++ [false] ++ List.replicate (n + 1 - q) true ++ [false] ++
    (List.range n).flatMap fun u =>
      (List.range n).map fun v => x.graph.adjBool (vs.getD u 0) (vs.getD v 0)

theorem length_vertexCoverMatrixCode (x : VertexCoverInstance) :
    (vertexCoverMatrixCode x).length =
      x.graph.distinctVertices.length ^ 2 + x.graph.distinctVertices.length + 3 := by
  simp only [vertexCoverMatrixCode, List.length_append, List.length_replicate,
    List.length_singleton, List.length_flatMap, List.length_map, List.length_range,
    List.map_const', List.sum_replicate, smul_eq_mul, sq]
  omega

private theorem matrixCode_decode_eq {x y : VertexCoverInstance}
    (heq : vertexCoverMatrixCode x = vertexCoverMatrixCode y) :
    let n := x.graph.distinctVertices.length
    min (n + 1) x.k = min (y.graph.distinctVertices.length + 1) y.k ∧
    n = y.graph.distinctVertices.length ∧
    ∀ u v, u < n → v < n →
      x.graph.adjBool (x.graph.distinctVertices.getD u 0) (x.graph.distinctVertices.getD v 0) =
      y.graph.adjBool (y.graph.distinctVertices.getD u 0) (y.graph.distinctVertices.getD v 0) := by
  simp only [vertexCoverMatrixCode, List.append_assoc, List.singleton_append] at heq
  obtain ⟨hq_eq, hrest₁⟩ := List.replicate_true_append_false_inj heq
  obtain ⟨hr_eq, hadj_eq⟩ := List.replicate_true_append_false_inj hrest₁
  have hn_eq : x.graph.distinctVertices.length = y.graph.distinctVertices.length := by omega
  refine ⟨hq_eq, hn_eq, fun u v hu hv => ?_⟩
  set n := x.graph.distinctVertices.length
  have hidx (f : ℕ → ℕ → Bool) :
      ((List.range n).flatMap fun u' => (List.range n).map (f u')).getD (u * n + v) false =
        f u v := by
    let row (u' : ℕ) := (List.range n).map (f u')
    change ((List.range n).flatMap row).getD (u * n + v) false = f u v
    nth_rw 1 [show n = u + (n - u - 1 + 1) by omega]
    rw [List.range_add, List.range_succ_eq_map, List.map_cons, add_zero, List.flatMap_append,
      List.flatMap_cons]
    have hpref : ((List.range u).flatMap row).length = u * n := by
      simp [row, List.length_flatMap, List.map_const']
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hpref,
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simp [row, hv]),
      List.getElem?_map, List.getElem?_range hv]
    rfl
  rw [← hn_eq] at hadj_eq
  simpa only [hidx] using congrArg (fun L : List Bool => L.getD (u * n + v) false) hadj_eq

/-- Two `VertexCover` instances with the same `vertexCoverMatrixCode` have identical membership in
`VertexCover`. -/
theorem mem_VertexCover_iff_of_matrixCode_eq {x y : VertexCoverInstance}
    (heq : vertexCoverMatrixCode x = vertexCoverMatrixCode y) :
    x ∈ VertexCover ↔ y ∈ VertexCover := by
  obtain ⟨hq_eq, hn_eq, hadj⟩ := matrixCode_decode_eq heq
  let e : {v // v ∈ x.graph.vertices} ≃ {v // v ∈ y.graph.vertices} :=
    x.graph.vertexEquiv.symm.trans ((finCongr hn_eq).trans y.graph.vertexEquiv)
  have he_adj (u v) : x.graph.induced.Adj u v ↔ y.graph.induced.Adj (e u) (e v) := by
    simp only [Graph.induced_adj, ← Graph.adjBool_eq_true_iff, e, Equiv.trans_apply,
      y.graph.vertexEquiv_apply, finCongr_apply, Fin.val_cast]
    rw [← hadj _ _ (x.graph.vertexEquiv.symm u).isLt (x.graph.vertexEquiv.symm v).isLt,
      ← x.graph.vertexEquiv_apply, ← x.graph.vertexEquiv_apply, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  have hmap {α β : Type} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
      (φ : α ≃ β) (hφ : ∀ u v, G₁.Adj u v ↔ G₂.Adj (φ u) (φ v)) {k : ℕ} :
      (∃ S : Finset α, G₁.IsVertexCover S ∧ S.card = k) →
        ∃ S : Finset β, G₂.IsVertexCover S ∧ S.card = k := fun ⟨S, hS, hc⟩ =>
    ⟨S.map φ.toEmbedding, fun u v huv => by
        simpa only [Finset.mem_coe, Finset.mem_map_equiv] using
          hS ((hφ (φ.symm u) (φ.symm v)).2 (by simpa using huv)),
      by simp [hc]⟩
  by_cases hkx : x.k ≤ x.graph.distinctVertices.length
  · have hky : y.k = x.k := by omega
    simp only [VertexCover, Set.mem_ofPred_eq, hky]
    exact ⟨hmap e he_adj, hmap e.symm fun u v => by simpa using (he_adj (e.symm u) (e.symm v)).symm⟩
  · have hle {z : VertexCoverInstance} (hz : z ∈ VertexCover) :
        z.k ≤ z.graph.distinctVertices.length := by
      simpa [Graph.length_distinctVertices] using (mem_VertexCover_iff_exists_card_le.1 hz).1
    exact iff_of_false (fun h => hkx (hle h))
      fun h => (by omega : ¬ y.k ≤ y.graph.distinctVertices.length) (hle h)

theorem computableInPolyTime_vertexCoverMatrixCode :
    ComputableInPolyTime vertexCoverMatrixCode encVertexCoverInstance encBits := by
  have _ : ComputableInPolyTime (fun n : ℕ => List.replicate n true) encUnary encBits :=
    ComputableInPolyTime.of_eq (f := encUnary) (encIn := encUnary) (encOut := encBits) fun _ => rfl
  have _ : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        (List.range x.graph.distinctVertices.length).flatMap fun u =>
          (List.range x.graph.distinctVertices.length).map fun v =>
            x.graph.adjBool (x.graph.distinctVertices.getD u 0)
              (x.graph.distinctVertices.getD v 0))
      encVertexCoverInstance encBits :=
    (bits_encList_polyTime encBool).2.comp (by polytime)
  polytime [vertexCoverMatrixCode]

/-- **Tight quadratic compression upper bound for `VertexCover` parameterized by `|V|`.**
Witnesses non-vacuity and sharpness of the `O(|V| ^ (2 - ε))` lower bound. -/
theorem VertexCover_hasExpCompression_two :
    HasExpCompression encVertexCoverInstance (fun x => x.graph.distinctVertices.length)
      VertexCover 2 := by
  obtain ⟨t, s, ht, hs, hcomp⟩ := computableInPolyTime_vertexCoverMatrixCode
  obtain ⟨c, d, hcd⟩ := polynomiallyBounded_iff_le.1 (ht.add hs)
  have hle (x : VertexCoverInstance) :
      t (encVertexCoverInstance x).length + s (encVertexCoverInstance x).length ≤
        c * ((encVertexCoverInstance x).length + x.graph.distinctVertices.length + 1) ^ d :=
    (hcd _).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
  exact ⟨vertexCoverMatrixCode '' VertexCover, vertexCoverMatrixCode, fun n => n ^ 2 + n + 3, 3,
    ⟨⟨fun m => c * (m + 1) ^ d, by fun_prop,
        hcomp.mono (fun x => le_trans (Nat.le_add_right _ _) (hle x))
          (fun x => le_trans (Nat.le_add_left _ _) (hle x))⟩,
      fun x => ⟨fun ⟨_, hy, hxy⟩ => (mem_VertexCover_iff_of_matrixCode_eq hxy).1 hy,
        fun hx => ⟨x, hx, rfl⟩⟩,
      fun x => (length_vertexCoverMatrixCode x).le⟩,
    fun n => by
      rw [Real.rpow_two]
      exact_mod_cast (by nlinarith : n ^ 2 + n + 3 ≤ 3 * (n + 1) ^ 2)⟩

/-- **Tight quadratic oracle communication protocol for `VertexCover` parameterized by `|V|`.** -/
theorem VertexCover_hasExpOracleProtocol_two :
    HasExpOracleProtocol encVertexCoverInstance (fun x => x.graph.distinctVertices.length)
      VertexCover 2 :=
  VertexCover_hasExpCompression_two.hasExpOracleProtocol_of_polyBounded_param <|
    PolyBounded.self.mono fun x => by
      have _ := x.graph.length_distinctVertices_le
      enc_len [encVertexCoverInstance_apply, encVertexCoverInstanceFields]

/-- **Concrete polynomial-exponent kernel witness for `VertexCover` parameterized by `k`**,
obtained directly from Buss's kernel. -/
theorem VertexCover_hasExpKernel_six :
    HasExpKernel encVertexCoverInstance (fun x => x.k) VertexCover 6 :=
  ⟨VertexCover.bussKernel, fun k => 40 * (k + 1) ^ 6, 40, VertexCover.isKernelization_bussKernel,
    fun k => by
      rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast le_rfl⟩

end Cslib.Complexity
