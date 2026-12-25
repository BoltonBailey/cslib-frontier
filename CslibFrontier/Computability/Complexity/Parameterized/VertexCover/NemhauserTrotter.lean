/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.BipartiteMatching
public import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.KernelCommon
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Defs
import CslibFrontier.Algorithms.Lean.MaxFlow.WeightedMatching
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.PolyTime
import Mathlib.Tactic.Linarith

/-!
# Nemhauser–Trotter decomposition and `2k`-vertex kernel for vertex cover

This module gives the polynomial-time Nemhauser–Trotter tripartition `(V₀, V_{1/2}, V₁)`, LP
optimality and persistence for the canonical half-integral optimum returned by
`Cslib.Complexity.VertexCover.nemhauserTrotter`, and the resulting `2k`-vertex polynomial-time
kernelization of the encoded `Cslib.Complexity.VertexCover` problem parameterized by the target
cover size `k`.

Our formulation sits in the library's multi-tape Turing machine and edge-list graph model, following
the bipartite double-cover construction ([CyganEtAl2015, §2.5, Lemma 2.22, Proposition 2.24]) and
König's matching–cover cardinality equality ([Koenig1931, p. 3 (English translation)]):

* **Scope of the persistence theorems:** `[CyganEtAl2015, §2.5, eq. (2.2), Theorem 2.19]` states
  persistence starting from an *arbitrary* optimal solution to the vertex-cover LP relaxation. Here
  `nemhauserTrotter_persistence` and `exists_minCover_nemhauserTrotter` are scoped to the specific
  canonical partition returned by `nemhauserTrotter G`. For example, on a single edge `{u, v}`,
  `nemhauserTrotter G` assigns both endpoints to `half` (LP value `1 / 2`), whereas the general
  textbook theorem also covers optimal solutions assigning `(1, 0)` or `(0, 1)`.
* **Rational weights, exact-size semantics, and running time:** the LP relaxation uses rational
  weights `ℕ → ℚ` (`IsFractionalCover`), `Cslib.Complexity.VertexCover` uses exact-size covers
  (`|S| = k` rather than `≤ k`), and `isKernelization_nemhauserTrotterKernel` certifies a multi-tape
  polynomial-time kernel ([CyganEtAl2015, §2.5, Theorem 2.21]) rather than the textbook's finer
  running-time bound, which is a separate claim not formalized here.

## Construction

Given an encoded graph `G : Graph` with distinct declared vertices `V = G.distinctVertices` of
length `n`, `Cslib.Complexity.VertexCover.nemhauserTrotter` computes:

1. The `n × n` bipartite double cover `B(G)` with row-major adjacency matrix
   `Cslib.Complexity.VertexCover.bipMatrix G V V`, joining left index `i` to right index `j` when
   `G.toSimpleGraph.Adj (V.getD i 0) (V.getD j 0)`. Self-loops, duplicate vertex declarations,
   edge multiplicity/orientation, and edges touching undeclared vertices are therefore handled
   identically to `Cslib.Complexity.Graph.induced` and `Cslib.Complexity.VertexCover`.
2. A maximum bipartite matching `M` of `B(G)` via
   `Cslib.Complexity.BipartitePerfectMatching.maximumMatching`, the `n`-step alternating
   reachability mask `rL = reachLeft w n M` of left vertices reachable from `M`-unmatched left
   vertices, and the corresponding right-neighbour mask
   `cR = NemhauserTrotter.reachRight w n rL`. Together `C_L = univ \ altLeft` and `C_R = altRight`
   form a stable König minimum vertex cover (`layerCover`) of `B(G)` with `|C_L| + |C_R| = |M|`.
3. The tripartition `(zero, half, one)` of `V`:
   * `one`: vertices `v` with `v_L ∈ C_L` and `v_R ∈ C_R` (LP value `1`);
   * `half`: vertices `v` with `v_L ∈ C_L` xor `v_R ∈ C_R` (LP value `1 / 2`);
   * `zero`: vertices `v` with `v_L ∉ C_L` and `v_R ∉ C_R` (LP value `0`).

Because `B(G)` is symmetric, every neighbour in `G.induced` of a vertex in `zero` lies in `one`,
and `zero` is independent. Weak duality against the matching `M` on `B(G)` (applied once to the
rational vertex-cover LP relaxation and once to scaled integer weights) yields:

* **Half-integral LP optimality:** `NemhauserTrotter.lpValue` assigns `0`, `1 / 2`, `1` on `zero`,
  `half`, `one`, satisfies the rational vertex-cover LP constraints, attains total value `|M| / 2`,
  and minimizes `∑ v ∈ V, y v` over all nonnegative fractional vertex covers `y : ℕ → ℚ` (and in
  particular is at most `|S|` for every integral vertex cover `S`).
* **Computed-optimum persistence:** every vertex cover `S` of `G` can be replaced by
  `(S \ zero) ∪ one` without increasing its cardinality, so `G` has a minimum vertex cover `S*`
  with `one ⊆ S* ⊆ one ∪ half`, and `τ(G) = τ(G[half]) + |one|`.
* **Half-size lower bound:** every vertex cover `R` of the induced subgraph on `half` satisfies
  `|half| ≤ 2 |R|`.

`Cslib.Complexity.VertexCover.nemhauserTrotterKernel` rejects instances with `k > n` (using
`Cslib.Complexity.VertexCover.cap` to keep arithmetic in unary), computes `(zero, half, one)`,
rejects to `Cslib.Complexity.VertexCover.Buss.noInstance` when `|one| > k` or
`|half| > 2 (k - |one|)`, maps instances with `|half| ≤ k - |one|` to the trivial yes-instance
`⟨⟨[], []⟩, 0⟩` (matching the exact-size convention of `Cslib.Complexity.VertexCover`), and
otherwise outputs the densely relabeled induced subgraph `⟨relabelGraph G half, k - |one|⟩`.

## Encoded size and scope

For every input `x` with target `k = x.k`, the output has at most `2 k` vertices (and at most
`2 k'` vertices in its own target `k' ≤ max k 1`), at most `k (2 k - 1)` listed edges, and encoded
length at most `64 (k + 1) ^ 2 (Nat.log2 (k + 1) + 1)` bits under `encVertexCoverInstance`. As in
`CslibFrontier.Computability.Complexity.Parameterized.VertexCover.CrownKernel`, because `encGraph`
uses binary vertex labels inside framed lists rather than an adjacency matrix, the bit-length bound
is `O(k ^ 2 log k)` rather than `O(k ^ 2)`. The expansion lemma (`q`-expansions) and the textbook's
finer Word-RAM running time are not formalized here.

The executable algorithm definitions are marked `@[expose]` so small instances can be evaluated by
`decide +kernel` in tests.

## Main definitions

* `Cslib.Complexity.VertexCover.NemhauserTrotter.Partition`,
  `Cslib.Complexity.VertexCover.NemhauserTrotter.encPartition`: the tripartition `(zero, half, one)`
  and its framed binary encoding.
* `Cslib.Complexity.VertexCover.NemhauserTrotter.IsFractionalCover`,
  `Cslib.Complexity.VertexCover.NemhauserTrotter.lpValue`: rational vertex-cover LP feasibility and
  the half-integral solution induced by a `Partition`.
* `Cslib.Complexity.VertexCover.nemhauserTrotter`: polynomial-time Nemhauser–Trotter decomposition.
* `Cslib.Complexity.VertexCover.nemhauserTrotterKernel`: polynomial-time `2k`-vertex kernel for
  `VertexCover`.

## Main results

* `Cslib.Complexity.VertexCover.mem_nemhauserTrotter_one_of_mem_zero_adj`,
  `Cslib.Complexity.VertexCover.isIndepSet_nemhauserTrotter_zero`: `zero` is independent and all its
  declared neighbours lie in `one`.
* `Cslib.Complexity.VertexCover.isFractionalCover_lpValue`,
  `Cslib.Complexity.VertexCover.sum_lpValue_eq`,
  `Cslib.Complexity.VertexCover.sum_lpValue_le`,
  `Cslib.Complexity.VertexCover.sum_lpValue_le_card_of_cover`: half-integral LP feasibility, value
  `|M| / 2`, and optimality.
* `Cslib.Complexity.VertexCover.nemhauserTrotter_persistence`,
  `Cslib.Complexity.VertexCover.exists_minCover_nemhauserTrotter`,
  `Cslib.Complexity.VertexCover.length_nemhauserTrotter_half_le_two_mul_card`,
  `Cslib.Complexity.VertexCover.vertexCoverNum_eq_nemhauserTrotter`: persistence for the
  canonical `nemhauserTrotter G` optimum (`one ⊆ S* ⊆ one ∪ half`), the `|half| ≤ 2 |R|` lower
  bound, and `τ(G) = τ(G[half]) + |one|`.
* `Cslib.Complexity.VertexCover.computableInPolyTime_nemhauserTrotter`,
  `Cslib.Complexity.VertexCover.nemhauserTrotterKernel_mem_iff`,
  `Cslib.Complexity.VertexCover.length_nemhauserTrotterKernel_vertices_le`,
  `Cslib.Complexity.VertexCover.length_nemhauserTrotterKernel_vertices_le_k`,
  `Cslib.Complexity.VertexCover.length_nemhauserTrotterKernel_edges_le`,
  `Cslib.Complexity.VertexCover.length_encode_nemhauserTrotterKernel_le`,
  `Cslib.Complexity.VertexCover.computableInPolyTime_nemhauserTrotterKernel`,
  `Cslib.Complexity.VertexCover.isKernelization_nemhauserTrotterKernel`: `nemhauserTrotterKernel`
  is a polynomial-time `2k`-vertex kernelization of `VertexCover`.

## References

* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*][CyganEtAl2015]
* [D. König, *Gráfok és mátrixok*][Koenig1931]
-/

public section

namespace Cslib.Complexity.VertexCover

open Turing.MultiTapeTM

namespace NemhauserTrotter

/-! ### Algorithm and LP definitions -/

@[expose] section

/-- Nemhauser–Trotter tripartition `(zero, half, one)` of the distinct declared vertices of a
graph, corresponding to LP values `0`, `1 / 2`, and `1`. -/
@[ext]
structure Partition where
  /-- Vertices receiving LP value `0` (excluded from the persisted minimum cover). -/
  zero : List ℕ
  /-- Vertices receiving LP value `1 / 2` (retained in the `2k` kernel). -/
  half : List ℕ
  /-- Vertices receiving LP value `1` (included in the persisted minimum cover). -/
  one : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- Boolean mask of right vertices `j < n` adjacent in the `n × n` row-major matrix `w` to some
left vertex `i < n` marked in `r`. -/
def reachRight (w : List Bool) (n : ℕ) (r : List Bool) : List Bool :=
  (List.range n).map fun j =>
    (List.range n).any fun i => r.getD i false && BipartitePerfectMatching.adj w n i j

/-- Row-major `n × n` adjacency matrix of the bipartite double cover `B(G)` on `G.distinctVertices`,
reusing `bipMatrix`. -/
def doubleCover (G : Graph) : List Bool :=
  bipMatrix G G.distinctVertices G.distinctVertices

/-- Maximum matching computed on the bipartite double cover `B(G)` of `G`. -/
def doubleCoverMatching (G : Graph) : List (ℕ × ℕ) :=
  BipartitePerfectMatching.maximumMatching (doubleCover G) G.distinctVertices.length

/-- Feasibility of a rational vector `y : ℕ → ℚ` for the vertex-cover LP relaxation of `G`: every
declared vertex has nonnegative weight and every declared edge has endpoint weight sum at least `1`.
(Upper bounds `y v ≤ 1` are omitted because lowering entries above `1` only decreases the objective
while preserving coverage.) -/
def IsFractionalCover (G : Graph) (y : ℕ → ℚ) : Prop :=
  (∀ v ∈ G.vertices, 0 ≤ y v) ∧
    ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → 1 ≤ y u + y v

/-- Half-integral LP assignment read off from a `Partition`: `1` on `one`, `1 / 2` on `half`, and
`0` elsewhere. -/
def lpValue (p : Partition) (v : ℕ) : ℚ :=
  if v ∈ p.one then 1 else if v ∈ p.half then 1 / 2 else 0

end

/-- Framed binary encoding of `Partition` as three framed lists of binary vertex labels. -/
enc_structure encPartition : Partition where
  zero : (encList encNat),
  half : (encList encNat),
  one : (encList encNat)

attribute [fun_prop] encPartition_zero_polyTime encPartition_half_polyTime
  encPartition_one_polyTime encPartition_mk_polyTime

end NemhauserTrotter

/-- **Nemhauser–Trotter decomposition**: runs `BipartitePerfectMatching.maximumMatching` on the
bipartite double cover of `G.distinctVertices`, builds the stable König minimum vertex cover
`(C_L, C_R)` via `reachLeft` and `NemhauserTrotter.reachRight`, and partitions
`G.distinctVertices` into `zero` (`∉ C_L, ∉ C_R`), `half` (`∈ C_L` xor `∈ C_R`), and `one`
(`∈ C_L, ∈ C_R`). -/
@[expose] def nemhauserTrotter (G : Graph) : NemhauserTrotter.Partition :=
  let vs := G.distinctVertices
  let n := vs.length
  let w := NemhauserTrotter.doubleCover G
  let M := NemhauserTrotter.doubleCoverMatching G
  let rL := reachLeft w n M
  let cR := NemhauserTrotter.reachRight w n rL
  let idxs := List.range n
  { zero := (idxs.filter fun i => rL.getD i false && !(cR.getD i false)).map fun i => vs.getD i 0
    half := (idxs.filter fun i =>
        (!(rL.getD i false)) != cR.getD i false).map fun i => vs.getD i 0
    one := (idxs.filter fun i => !(rL.getD i false) && cR.getD i false).map fun i => vs.getD i 0 }

/-- **Nemhauser–Trotter `2k`-vertex kernel for `VertexCover`**, producing at most `2 * x.k` vertices
(and at most `2 * k'` vertices in its output target `k' ≤ max x.k 1`). -/
@[expose] def nemhauserTrotterKernel (x : VertexCoverInstance) : VertexCoverInstance :=
  if decide (cap x = x.k) then
    let p := nemhauserTrotter x.graph
    let k' := cap x
    if decide (p.one.length ≤ k') && decide (p.half.length ≤ 2 * (k' - p.one.length)) then
      let rem := k' - p.one.length
      if decide (p.half.length ≤ rem) then ⟨⟨[], []⟩, 0⟩
      else ⟨relabelGraph x.graph p.half, rem⟩
    else Buss.noInstance
  else Buss.noInstance

/-! ### Bipartite double cover and König layer cover helpers -/

namespace NemhauserTrotter

open Cslib.Algorithms.Lean.MaxFlow
open BipartitePerfectMatching (adj graph edgeSet mem_edgeSet lt_of_mem_maximumMatching)

private abbrev nVerts (G : Graph) : ℕ := G.distinctVertices.length

private abbrev dcGraph (G : Graph) : Fin (nVerts G) × Fin (nVerts G) → Bool :=
  graph (doubleCover G) (nVerts G)

private abbrev dcMatch (G : Graph) : Finset (Fin (nVerts G) × Fin (nVerts G)) :=
  edgeSet (nVerts G) (doubleCoverMatching G)

private def dcReach (G : Graph) : List Bool :=
  reachLeft (doubleCover G) G.distinctVertices.length (doubleCoverMatching G)

private def dcRight (G : Graph) : List Bool :=
  reachRight (doubleCover G) G.distinctVertices.length (dcReach G)

private abbrev dcCover (G : Graph) :
    Cslib.Algorithms.Lean.MaxFlow.VertexCover (Fin (nVerts G)) (Fin (nVerts G)) :=
  layerCover (dcGraph G) (dcMatch G) (nVerts G)

private theorem adj_dcGraph {G : Graph} {i j : Fin (nVerts G)} :
    dcGraph G (i, j) = true ↔
      G.toSimpleGraph.Adj (G.distinctVertices.getD i.val 0) (G.distinctVertices.getD j.val 0) := by
  have hi : i.val < max G.distinctVertices.length G.distinctVertices.length := by
    rw [max_self]
    exact i.isLt
  have hj : j.val < max G.distinctVertices.length G.distinctVertices.length := by
    rw [max_self]
    exact j.isLt
  have h := adj_bipMatrix (G := G) (I := G.distinctVertices) (U := G.distinctVertices) hi hj
  rw [max_self] at h
  simp only [dcGraph, doubleCover, graph, h, i.isLt, j.isLt, true_and]

private theorem getD_dcReach_iff (G : Graph) (i : Fin (nVerts G)) :
    (dcReach G).getD i.val false = false ↔ i ∈ (dcCover G).left := by
  have hr := getD_reachLeft_iff (doubleCover G) (M := doubleCoverMatching G)
    (fun _ => lt_of_mem_maximumMatching) i
  simp only [dcCover, layerCover, Finset.mem_sdiff, Finset.mem_univ, true_and, dcReach, ← hr,
    Bool.eq_false_iff]

private theorem getD_dcRight_iff (G : Graph) (j : Fin (nVerts G)) :
    (dcRight G).getD j.val false = true ↔ j ∈ (dcCover G).right := by
  rw [dcRight, reachRight, List.getD_map_range _ _ j.isLt, dcCover, layerCover, mem_altRight]
  simp only [List.any_eq_true, Bool.and_eq_true, List.mem_range]
  constructor
  · rintro ⟨i, hi, hr, ha⟩
    have hr' := (getD_reachLeft_iff (doubleCover G) (M := doubleCoverMatching G)
      (fun _ => lt_of_mem_maximumMatching) ⟨i, hi⟩).mp hr
    exact ⟨⟨i, hi⟩, hr', ha⟩
  · rintro ⟨i, hi, ha⟩
    have hr' := (getD_reachLeft_iff (doubleCover G) (M := doubleCoverMatching G)
      (fun _ => lt_of_mem_maximumMatching) i).mpr hi
    exact ⟨i.val, i.isLt, hr', ha⟩

private theorem dc_konig (G : Graph) :
    IsMaxMatching (dcGraph G) (dcMatch G) ∧
      Cslib.Algorithms.Lean.MaxFlow.IsMinVertexCover (dcGraph G) (dcCover G) ∧
      (dcCover G).left.card + (dcCover G).right.card = (dcMatch G).card := by
  obtain ⟨hmax, hstab, hno⟩ :=
    stable_and_matched_maximumMatching (doubleCover G) (nVerts G)
  have hmk := isMaxMatching_isMinVertexCover_of_stable hmax.1 hstab hno
  exact ⟨hmk.1, hmk.2, size_layerCover_of_stable hmax.1 hstab hno⟩

private theorem mem_filter_map_vs {G : Graph} {q : ℕ → Bool} {v : ℕ} :
    v ∈ ((List.range (nVerts G)).filter q).map (fun i => G.distinctVertices.getD i 0) ↔
      ∃ i : Fin (nVerts G), q i.val = true ∧ G.distinctVertices.getD i.val 0 = v := by
  simp only [List.mem_map, List.mem_filter, List.mem_range, Fin.exists_iff]
  exact ⟨fun ⟨i, ⟨hi, hq⟩, hv⟩ => ⟨i, hi, hq, hv⟩, fun ⟨i, hi, hq, hv⟩ => ⟨i, ⟨hi, hq⟩, hv⟩⟩

private theorem nodup_filter_map_vs (G : Graph) (q : ℕ → Bool) :
    (((List.range (nVerts G)).filter q).map (fun i => G.distinctVertices.getD i 0)).Nodup :=
  (List.nodup_range.filter _).map_on fun _ hi _ hj h =>
    List.getD_inj_of_nodup G.nodup_distinctVertices 0
      (List.mem_range.mp (List.mem_filter.mp hi).1)
      (List.mem_range.mp (List.mem_filter.mp hj).1) h

private theorem getD_mem_filter_map_vs {G : Graph} {q : ℕ → Bool} {i : Fin (nVerts G)} :
    G.distinctVertices.getD i.val 0 ∈
        ((List.range (nVerts G)).filter q).map (fun k => G.distinctVertices.getD k 0) ↔
      q i.val = true := by
  rw [mem_filter_map_vs]
  refine ⟨fun ⟨j, hj, heq⟩ => ?_, fun hi => ⟨i, hi, rfl⟩⟩
  have : j = i := Fin.ext (List.getD_inj_of_nodup G.nodup_distinctVertices 0 j.isLt i.isLt heq)
  exact this ▸ hj

private theorem getD_mem_zero_iff (G : Graph) (i : Fin (nVerts G)) :
    G.distinctVertices.getD i.val 0 ∈ (nemhauserTrotter G).zero ↔
      i ∉ (dcCover G).left ∧ i ∉ (dcCover G).right := by
  change G.distinctVertices.getD i.val 0 ∈
    ((List.range (nVerts G)).filter fun k =>
      (dcReach G).getD k false && !((dcRight G).getD k false)).map _ ↔ _
  rw [getD_mem_filter_map_vs, ← getD_dcReach_iff, ← getD_dcRight_iff]
  cases (dcReach G).getD i.val false <;> cases (dcRight G).getD i.val false <;> simp

private theorem getD_mem_half_iff (G : Graph) (i : Fin (nVerts G)) :
    G.distinctVertices.getD i.val 0 ∈ (nemhauserTrotter G).half ↔
      (i ∈ (dcCover G).left ∧ i ∉ (dcCover G).right) ∨
        (i ∉ (dcCover G).left ∧ i ∈ (dcCover G).right) := by
  change G.distinctVertices.getD i.val 0 ∈
    ((List.range (nVerts G)).filter fun k =>
      (!((dcReach G).getD k false)) != (dcRight G).getD k false).map _ ↔ _
  rw [getD_mem_filter_map_vs, ← getD_dcReach_iff, ← getD_dcRight_iff]
  cases (dcReach G).getD i.val false <;> cases (dcRight G).getD i.val false <;> simp

private theorem getD_mem_one_iff (G : Graph) (i : Fin (nVerts G)) :
    G.distinctVertices.getD i.val 0 ∈ (nemhauserTrotter G).one ↔
      i ∈ (dcCover G).left ∧ i ∈ (dcCover G).right := by
  change G.distinctVertices.getD i.val 0 ∈
    ((List.range (nVerts G)).filter fun k =>
      !((dcReach G).getD k false) && (dcRight G).getD k false).map _ ↔ _
  rw [getD_mem_filter_map_vs, ← getD_dcReach_iff, ← getD_dcRight_iff]
  cases (dcReach G).getD i.val false <;> cases (dcRight G).getD i.val false <;> simp

/-- Weak duality between any matching `M` and a vertex weight vector `f` covering every edge of `B`
with weight sum at least `c`. -/
private theorem card_matching_nsmul_le {n : ℕ} {B : Fin n × Fin n → Bool}
    {M : Finset (Fin n × Fin n)} (hM : IsMatching B M)
    {α : Type*} [AddCommMonoid α] [PartialOrder α] [IsOrderedAddMonoid α]
    {c : α} {f : Fin n → α} (hf0 : ∀ i, 0 ≤ f i)
    (hcov : ∀ i j, B (i, j) = true → c ≤ f i + f j) :
    M.card • c ≤ (∑ i, f i) + (∑ i, f i) := by
  let toDualHom : α →+ αᵒᵈ :=
    { toFun := OrderDual.toDual, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hwd : (∑ u ∈ matchedLeft M, OrderDual.toDual (f u)) +
        (∑ v ∈ matchedRight M, OrderDual.toDual (f v)) ≤
      matchingCost (fun _ => OrderDual.toDual c) M :=
    hM.sum_matched_potential_le_cost (α := αᵒᵈ) fun u v huv => by
      rw [← toDual_add]
      exact OrderDual.toDual_le_toDual.mpr (hcov u v huv)
  have hsum (s : Finset (Fin n)) :
      ∑ i ∈ s, OrderDual.toDual (f i) = OrderDual.toDual (∑ i ∈ s, f i) :=
    (map_sum toDualHom f s).symm
  have hcost :
      matchingCost (fun _ => OrderDual.toDual c) M = OrderDual.toDual (M.card • c) := by
    rw [matchingCost, Finset.sum_const]
    exact (map_nsmul toDualHom M.card c).symm
  rw [hsum, hsum, ← toDual_add, hcost, OrderDual.toDual_le_toDual] at hwd
  exact hwd.trans (add_le_add
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf0 i)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => hf0 i))

private theorem card_dcMatch_le_sum_nat {G : Graph} {f : Fin (nVerts G) → ℕ}
    (hcov : ∀ i j, dcGraph G (i, j) = true → 2 ≤ f i + f j) :
    (edgeSet G.distinctVertices.length (doubleCoverMatching G)).card ≤ ∑ i, f i := by
  have h := card_matching_nsmul_le (dc_konig G).1.1 (fun _ => Nat.zero_le _) hcov
  simp only [smul_eq_mul] at h
  change (edgeSet (nVerts G) (doubleCoverMatching G)).card ≤ _
  change (edgeSet (nVerts G) (doubleCoverMatching G)).card * 2 ≤ _ at h
  omega

private theorem cover_weight_eq (G : Graph) (i : Fin (nVerts G)) :
    (if i ∈ (dcCover G).left then (1 : ℕ) else 0) +
        (if i ∈ (dcCover G).right then 1 else 0) =
      (if G.distinctVertices.getD i.val 0 ∈ (nemhauserTrotter G).one then 2 else 0) +
        (if G.distinctVertices.getD i.val 0 ∈ (nemhauserTrotter G).half then 1 else 0) := by
  simp only [getD_mem_one_iff, getD_mem_half_iff]
  by_cases hL : i ∈ (dcCover G).left <;> by_cases hR : i ∈ (dcCover G).right <;> simp [hL, hR]

private theorem sum_indicator_finset (G : Graph) (S : Finset ℕ) (hS : ∀ v ∈ S, v ∈ G.vertices) :
    (∑ i : Fin (nVerts G), if G.distinctVertices.getD i.val 0 ∈ S then (1 : ℕ) else 0) =
      S.card := by
  simp only [← G.vertexEquiv_apply]
  rw [Equiv.sum_comp G.vertexEquiv (fun v : {v // v ∈ G.vertices} =>
    if (v : ℕ) ∈ S then (1 : ℕ) else 0), ← Finset.card_filter]
  have hsub : (Finset.univ.filter fun v : {v // v ∈ G.vertices} => (v : ℕ) ∈ S) =
      S.subtype (· ∈ G.vertices) := by
    ext v
    simp
  rw [hsub, Finset.card_subtype, Finset.filter_eq_self.mpr hS]

private theorem sum_indicator_part {G : Graph} {L : List ℕ}
    (hnd : L.Nodup) (hsub : ∀ v ∈ L, v ∈ G.vertices) :
    (∑ i : Fin (nVerts G), if G.distinctVertices.getD i.val 0 ∈ L then (1 : ℕ) else 0) =
      L.length := by
  simpa only [List.mem_toFinset, List.toFinset_card_of_nodup hnd] using
    sum_indicator_finset G L.toFinset fun v hv => hsub v (List.mem_toFinset.mp hv)

private theorem sum_two_indicator_part {G : Graph} {L : List ℕ}
    (hnd : L.Nodup) (hsub : ∀ v ∈ L, v ∈ G.vertices) :
    (∑ i : Fin (nVerts G), if G.distinctVertices.getD i.val 0 ∈ L then (2 : ℕ) else 0) =
      2 * L.length := by
  rw [← sum_indicator_part hnd hsub, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> rfl

end NemhauserTrotter

/-! ### Tripartition, independence, and LP optimality -/

/-- The `zero` vertices returned by `nemhauserTrotter` are distinct. -/
theorem nodup_nemhauserTrotter_zero (G : Graph) : (nemhauserTrotter G).zero.Nodup :=
  NemhauserTrotter.nodup_filter_map_vs G _

/-- The `half` vertices returned by `nemhauserTrotter` are distinct. -/
theorem nodup_nemhauserTrotter_half (G : Graph) : (nemhauserTrotter G).half.Nodup :=
  NemhauserTrotter.nodup_filter_map_vs G _

/-- The `one` vertices returned by `nemhauserTrotter` are distinct. -/
theorem nodup_nemhauserTrotter_one (G : Graph) : (nemhauserTrotter G).one.Nodup :=
  NemhauserTrotter.nodup_filter_map_vs G _

/-- Every `zero` vertex returned by `nemhauserTrotter` is a declared vertex of `G`. -/
theorem mem_vertices_of_mem_nemhauserTrotter_zero {G : Graph} {v : ℕ}
    (hv : v ∈ (nemhauserTrotter G).zero) : v ∈ G.vertices := by
  obtain ⟨i, -, rfl⟩ := NemhauserTrotter.mem_filter_map_vs.mp hv
  exact Graph.mem_distinctVertices.mp (List.getD_mem 0 i.isLt)

/-- Every `half` vertex returned by `nemhauserTrotter` is a declared vertex of `G`. -/
theorem mem_vertices_of_mem_nemhauserTrotter_half {G : Graph} {v : ℕ}
    (hv : v ∈ (nemhauserTrotter G).half) : v ∈ G.vertices := by
  obtain ⟨i, -, rfl⟩ := NemhauserTrotter.mem_filter_map_vs.mp hv
  exact Graph.mem_distinctVertices.mp (List.getD_mem 0 i.isLt)

/-- Every `one` vertex returned by `nemhauserTrotter` is a declared vertex of `G`. -/
theorem mem_vertices_of_mem_nemhauserTrotter_one {G : Graph} {v : ℕ}
    (hv : v ∈ (nemhauserTrotter G).one) : v ∈ G.vertices := by
  obtain ⟨i, -, rfl⟩ := NemhauserTrotter.mem_filter_map_vs.mp hv
  exact Graph.mem_distinctVertices.mp (List.getD_mem 0 i.isLt)

/-- Every declared vertex of `G` falls into `zero`, `half`, or `one`. -/
theorem mem_nemhauserTrotter_union {G : Graph} {v : ℕ} (hv : v ∈ G.vertices) :
    v ∈ (nemhauserTrotter G).zero ∨ v ∈ (nemhauserTrotter G).half ∨
      v ∈ (nemhauserTrotter G).one := by
  have hi : G.distinctVertices.getD (G.vertexEquiv.symm ⟨v, hv⟩).val 0 = v := by
    rw [← G.vertexEquiv_apply, Equiv.apply_symm_apply]
  rw [← hi, NemhauserTrotter.getD_mem_zero_iff, NemhauserTrotter.getD_mem_half_iff,
    NemhauserTrotter.getD_mem_one_iff]
  tauto

/-- The `zero` and `half` parts of `nemhauserTrotter G` are disjoint. -/
theorem disjoint_nemhauserTrotter_zero_half (G : Graph) :
    Disjoint (nemhauserTrotter G).zero.toFinset (nemhauserTrotter G).half.toFinset := by
  refine Finset.disjoint_left.mpr fun v hz hh => ?_
  have hv : v ∈ G.vertices := mem_vertices_of_mem_nemhauserTrotter_zero (List.mem_toFinset.mp hz)
  have hi : G.distinctVertices.getD (G.vertexEquiv.symm ⟨v, hv⟩).val 0 = v := by
    rw [← G.vertexEquiv_apply, Equiv.apply_symm_apply]
  rw [List.mem_toFinset, ← hi, NemhauserTrotter.getD_mem_zero_iff] at hz
  rw [List.mem_toFinset, ← hi, NemhauserTrotter.getD_mem_half_iff] at hh
  tauto

/-- The `zero` and `one` parts of `nemhauserTrotter G` are disjoint. -/
theorem disjoint_nemhauserTrotter_zero_one (G : Graph) :
    Disjoint (nemhauserTrotter G).zero.toFinset (nemhauserTrotter G).one.toFinset := by
  refine Finset.disjoint_left.mpr fun v hz ho => ?_
  have hv : v ∈ G.vertices := mem_vertices_of_mem_nemhauserTrotter_zero (List.mem_toFinset.mp hz)
  have hi : G.distinctVertices.getD (G.vertexEquiv.symm ⟨v, hv⟩).val 0 = v := by
    rw [← G.vertexEquiv_apply, Equiv.apply_symm_apply]
  rw [List.mem_toFinset, ← hi, NemhauserTrotter.getD_mem_zero_iff] at hz
  rw [List.mem_toFinset, ← hi, NemhauserTrotter.getD_mem_one_iff] at ho
  exact hz.1 ho.1

/-- The `half` and `one` parts of `nemhauserTrotter G` are disjoint. -/
theorem disjoint_nemhauserTrotter_half_one (G : Graph) :
    Disjoint (nemhauserTrotter G).half.toFinset (nemhauserTrotter G).one.toFinset := by
  refine Finset.disjoint_left.mpr fun v hh ho => ?_
  have hv : v ∈ G.vertices := mem_vertices_of_mem_nemhauserTrotter_half (List.mem_toFinset.mp hh)
  have hi : G.distinctVertices.getD (G.vertexEquiv.symm ⟨v, hv⟩).val 0 = v := by
    rw [← G.vertexEquiv_apply, Equiv.apply_symm_apply]
  rw [List.mem_toFinset, ← hi, NemhauserTrotter.getD_mem_half_iff] at hh
  rw [List.mem_toFinset, ← hi, NemhauserTrotter.getD_mem_one_iff] at ho
  tauto

/-- The three parts of `nemhauserTrotter G` partition the distinct declared vertices of `G`. -/
theorem length_nemhauserTrotter_sum (G : Graph) :
    (nemhauserTrotter G).zero.length + (nemhauserTrotter G).half.length +
        (nemhauserTrotter G).one.length = G.vertices.toFinset.card := by
  have hunion : ((nemhauserTrotter G).zero.toFinset ∪ (nemhauserTrotter G).half.toFinset) ∪
      (nemhauserTrotter G).one.toFinset = G.vertices.toFinset := by
    ext v
    simp only [Finset.mem_union, List.mem_toFinset]
    exact ⟨fun h => h.elim (fun h' => h'.elim mem_vertices_of_mem_nemhauserTrotter_zero
        mem_vertices_of_mem_nemhauserTrotter_half) mem_vertices_of_mem_nemhauserTrotter_one,
      fun hv => by rcases mem_nemhauserTrotter_union hv with h | h | h <;> tauto⟩
  have h1 := disjoint_nemhauserTrotter_zero_half G
  have h2 := disjoint_nemhauserTrotter_zero_one G
  have h3 := disjoint_nemhauserTrotter_half_one G
  rw [← hunion, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨h2, h3⟩),
    Finset.card_union_of_disjoint h1,
    List.toFinset_card_of_nodup (nodup_nemhauserTrotter_zero G),
    List.toFinset_card_of_nodup (nodup_nemhauserTrotter_half G),
    List.toFinset_card_of_nodup (nodup_nemhauserTrotter_one G)]

/-- Every declared neighbour of a `zero` vertex lies in `one`. -/
theorem mem_nemhauserTrotter_one_of_mem_zero_adj {G : Graph} {u v : ℕ}
    (hu : u ∈ (nemhauserTrotter G).zero) (hv : v ∈ G.vertices)
    (hadj : G.toSimpleGraph.Adj u v) : v ∈ (nemhauserTrotter G).one := by
  set i := G.vertexEquiv.symm ⟨u, mem_vertices_of_mem_nemhauserTrotter_zero hu⟩
  set j := G.vertexEquiv.symm ⟨v, hv⟩
  have hi : G.distinctVertices.getD i.val 0 = u := by
    rw [← G.vertexEquiv_apply, Equiv.apply_symm_apply]
  have hj : G.distinctVertices.getD j.val 0 = v := by
    rw [← G.vertexEquiv_apply, Equiv.apply_symm_apply]
  obtain ⟨hiL, hiR⟩ := (NemhauserTrotter.getD_mem_zero_iff G i).mp (hi ▸ hu)
  have hcov := (NemhauserTrotter.dc_konig G).2.1.1
  have hjR := (hcov i j (NemhauserTrotter.adj_dcGraph.mpr (hi ▸ hj ▸ hadj))).resolve_left hiL
  have hjL :=
    (hcov j i (NemhauserTrotter.adj_dcGraph.mpr (hi ▸ hj ▸ hadj.symm))).resolve_right hiR
  exact hj ▸ (NemhauserTrotter.getD_mem_one_iff G j).mpr ⟨hjL, hjR⟩

/-- The `zero` vertices form an independent set in `G.induced`. -/
theorem isIndepSet_nemhauserTrotter_zero (G : Graph) :
    G.induced.IsIndepSet ((nemhauserTrotter G).zero.toFinset.subtype (· ∈ G.vertices)) := by
  intro u hu v hv _ hadj
  have hu' : u.val ∈ (nemhauserTrotter G).zero := List.mem_toFinset.mp (Finset.mem_subtype.mp hu)
  have hv' : v.val ∈ (nemhauserTrotter G).zero := List.mem_toFinset.mp (Finset.mem_subtype.mp hv)
  have hv1 := mem_nemhauserTrotter_one_of_mem_zero_adj hu' v.prop hadj
  exact Finset.disjoint_left.mp (disjoint_nemhauserTrotter_zero_one G)
    (List.mem_toFinset.mpr hv') (List.mem_toFinset.mpr hv1)

/-- Twice the size of `one` plus the size of `half` equals the maximum matching cardinality of the
bipartite double cover `B(G)` (and hence the König minimum vertex cover size of `B(G)`,
`[Koenig1931, p. 3 (English translation)]`; `[CyganEtAl2015, §2.5, Lemma 2.22]`). -/
theorem two_mul_length_nemhauserTrotter_one_add_half (G : Graph) :
    2 * (nemhauserTrotter G).one.length + (nemhauserTrotter G).half.length =
      (BipartitePerfectMatching.edgeSet G.distinctVertices.length
        (NemhauserTrotter.doubleCoverMatching G)).card := by
  have hk := (NemhauserTrotter.dc_konig G).2.2
  rw [Finset.card_eq_sum_ones, Finset.card_eq_sum_ones] at hk
  have hL : ∑ _x ∈ (NemhauserTrotter.dcCover G).left, (1 : ℕ) =
      ∑ i : Fin (NemhauserTrotter.nVerts G),
        if i ∈ (NemhauserTrotter.dcCover G).left then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hR : ∑ _x ∈ (NemhauserTrotter.dcCover G).right, (1 : ℕ) =
      ∑ i : Fin (NemhauserTrotter.nVerts G),
        if i ∈ (NemhauserTrotter.dcCover G).right then 1 else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hL, hR, ← Finset.sum_add_distrib] at hk
  have hsum : ∑ i : Fin (NemhauserTrotter.nVerts G),
      ((if i ∈ (NemhauserTrotter.dcCover G).left then (1 : ℕ) else 0) +
        if i ∈ (NemhauserTrotter.dcCover G).right then 1 else 0) =
      2 * (nemhauserTrotter G).one.length + (nemhauserTrotter G).half.length := by
    rw [Finset.sum_congr rfl fun i _ => NemhauserTrotter.cover_weight_eq G i,
      Finset.sum_add_distrib,
      NemhauserTrotter.sum_indicator_part (nodup_nemhauserTrotter_half G)
        (fun _ => mem_vertices_of_mem_nemhauserTrotter_half),
      NemhauserTrotter.sum_two_indicator_part (nodup_nemhauserTrotter_one G)
        (fun _ => mem_vertices_of_mem_nemhauserTrotter_one)]
  exact hsum.symm.trans hk

/-- Every entry of `NemhauserTrotter.lpValue (nemhauserTrotter G)` is `0`, `1 / 2`, or `1`. -/
theorem lpValue_mem_halfIntegral (G : Graph) (v : ℕ) :
    NemhauserTrotter.lpValue (nemhauserTrotter G) v = 0 ∨
      NemhauserTrotter.lpValue (nemhauserTrotter G) v = 1 / 2 ∨
      NemhauserTrotter.lpValue (nemhauserTrotter G) v = 1 := by
  unfold NemhauserTrotter.lpValue
  split_ifs <;> simp

/-- `NemhauserTrotter.lpValue (nemhauserTrotter G)` is a feasible fractional vertex cover of `G`. -/
theorem isFractionalCover_lpValue (G : Graph) :
    NemhauserTrotter.IsFractionalCover G (NemhauserTrotter.lpValue (nemhauserTrotter G)) := by
  refine ⟨fun v _ => ?_, fun u hu v hv hadj => ?_⟩
  · unfold NemhauserTrotter.lpValue
    split_ifs <;> norm_num
  · rcases mem_nemhauserTrotter_union hu with hu0 | huh | hu1
    · have hv1 := mem_nemhauserTrotter_one_of_mem_zero_adj hu0 hv hadj
      have h0 : 0 ≤ NemhauserTrotter.lpValue (nemhauserTrotter G) u := by
        unfold NemhauserTrotter.lpValue
        split_ifs <;> norm_num
      simp only [NemhauserTrotter.lpValue, hv1, ↓reduceIte] at h0 ⊢
      linarith
    · rcases mem_nemhauserTrotter_union hv with hv0 | hvh | hv1
      · have hu1 := mem_nemhauserTrotter_one_of_mem_zero_adj hv0 hu hadj.symm
        exact absurd (List.mem_toFinset.mpr hu1)
          (Finset.disjoint_left.mp (disjoint_nemhauserTrotter_half_one G)
            (List.mem_toFinset.mpr huh))
      · unfold NemhauserTrotter.lpValue
        split_ifs <;> norm_num
      · unfold NemhauserTrotter.lpValue
        simp only [hv1, ↓reduceIte]
        split_ifs <;> norm_num
    · have h0 : 0 ≤ NemhauserTrotter.lpValue (nemhauserTrotter G) v := by
        unfold NemhauserTrotter.lpValue
        split_ifs <;> norm_num
      simp only [NemhauserTrotter.lpValue, hu1, ↓reduceIte] at h0 ⊢
      linarith

/-- The LP objective value of `NemhauserTrotter.lpValue (nemhauserTrotter G)` equals half the
maximum matching size of the bipartite double cover `B(G)`. -/
theorem sum_lpValue_eq (G : Graph) :
    ∑ v ∈ G.vertices.toFinset, NemhauserTrotter.lpValue (nemhauserTrotter G) v =
      ((BipartitePerfectMatching.edgeSet G.distinctVertices.length
        (NemhauserTrotter.doubleCoverMatching G)).card : ℚ) / 2 := by
  have h2 := two_mul_length_nemhauserTrotter_one_add_half G
  have hsum : 2 * ∑ v ∈ G.vertices.toFinset, NemhauserTrotter.lpValue (nemhauserTrotter G) v =
      ((2 * (nemhauserTrotter G).one.length + (nemhauserTrotter G).half.length : ℕ) : ℚ) := by
    rw [Finset.sum_subtype G.vertices.toFinset (fun _ => List.mem_toFinset),
      ← Equiv.sum_comp G.vertexEquiv, Finset.mul_sum]
    simp only [G.vertexEquiv_apply]
    have hpt : ∀ i : Fin (NemhauserTrotter.nVerts G),
        2 * NemhauserTrotter.lpValue (nemhauserTrotter G) (G.distinctVertices.getD i.val 0) =
          (((if G.distinctVertices.getD i.val 0 ∈ (nemhauserTrotter G).one then (2 : ℕ) else 0) +
            if G.distinctVertices.getD i.val 0 ∈ (nemhauserTrotter G).half then 1 else 0 : ℕ) :
              ℚ) := by
      intro i
      unfold NemhauserTrotter.lpValue
      set v := G.distinctVertices.getD i.val 0
      by_cases h1 : v ∈ (nemhauserTrotter G).one
      · have hnot : v ∉ (nemhauserTrotter G).half := fun hh =>
          Finset.disjoint_left.mp (disjoint_nemhauserTrotter_half_one G)
            (List.mem_toFinset.mpr hh) (List.mem_toFinset.mpr h1)
        simp only [h1, hnot, ↓reduceIte, add_zero]
        norm_num
      · by_cases hh : v ∈ (nemhauserTrotter G).half
        · simp only [h1, hh, ↓reduceIte, zero_add]
          norm_num
        · simp only [h1, hh, ↓reduceIte, add_zero]
          norm_num
    rw [Finset.sum_congr rfl fun i _ => hpt i, ← Nat.cast_sum, Finset.sum_add_distrib,
      NemhauserTrotter.sum_indicator_part (nodup_nemhauserTrotter_half G)
        (fun _ => mem_vertices_of_mem_nemhauserTrotter_half),
      NemhauserTrotter.sum_two_indicator_part (nodup_nemhauserTrotter_one G)
        (fun _ => mem_vertices_of_mem_nemhauserTrotter_one)]
  rw [h2] at hsum
  linarith

/-- **Half-integral LP optimality for `nemhauserTrotter G`**:
`NemhauserTrotter.lpValue (nemhauserTrotter G)` minimizes the rational vertex-cover LP objective
over all feasible fractional vertex covers `y : ℕ → ℚ`
(`[CyganEtAl2015, §2.5, Proposition 2.24]`). -/
theorem sum_lpValue_le (G : Graph) {y : ℕ → ℚ} (hy : NemhauserTrotter.IsFractionalCover G y) :
    ∑ v ∈ G.vertices.toFinset, NemhauserTrotter.lpValue (nemhauserTrotter G) v ≤
      ∑ v ∈ G.vertices.toFinset, y v := by
  rw [sum_lpValue_eq, Finset.sum_subtype G.vertices.toFinset (fun _ => List.mem_toFinset),
    ← Equiv.sum_comp G.vertexEquiv]
  simp only [G.vertexEquiv_apply]
  have h := NemhauserTrotter.card_matching_nsmul_le (NemhauserTrotter.dc_konig G).1.1
    (c := (1 : ℚ)) (f := fun i => y (G.distinctVertices.getD i.val 0))
    (fun i => hy.1 _ (Graph.mem_distinctVertices.mp (List.getD_mem 0 i.isLt)))
    (fun i j hij => hy.2 _ (Graph.mem_distinctVertices.mp (List.getD_mem 0 i.isLt))
      _ (Graph.mem_distinctVertices.mp (List.getD_mem 0 j.isLt))
      (NemhauserTrotter.adj_dcGraph.mp hij))
  simp only [nsmul_eq_mul, mul_one] at h
  linarith

/-- Every integral vertex cover `S` of `G` has cardinality at least the Nemhauser–Trotter LP value.
-/
theorem sum_lpValue_le_card_of_cover (G : Graph) {S : Finset ℕ}
    (hS : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) :
    ∑ v ∈ G.vertices.toFinset, NemhauserTrotter.lpValue (nemhauserTrotter G) v ≤ S.card := by
  have hy : NemhauserTrotter.IsFractionalCover G (fun v => if v ∈ S then 1 else 0) :=
    ⟨fun _ _ => by
      dsimp only
      split_ifs <;> norm_num, fun u hu v hv hadj => by
      dsimp only
      rcases hS u hu v hv hadj with h | h <;> simp only [h, ↓reduceIte] <;> split_ifs <;>
        norm_num⟩
  refine (sum_lpValue_le G hy).trans ?_
  rw [Finset.sum_boole]
  have hle : (G.vertices.toFinset.filter (· ∈ S)).card ≤ S.card :=
    Finset.card_le_card fun _ hv => (Finset.mem_filter.mp hv).2
  exact_mod_cast hle

/-! ### Nemhauser–Trotter persistence and residual lower bound -/

private theorem card_one_sdiff_le_zero_inter (G : Graph) {S : Finset ℕ}
    (hS : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) :
    ((nemhauserTrotter G).one.toFinset \ S).card ≤
      ((nemhauserTrotter G).zero.toFinset ∩ S).card := by
  set p := nemhauserTrotter G
  let w : Fin (NemhauserTrotter.nVerts G) → ℕ := fun i =>
    let v := G.distinctVertices.getD i.val 0
    if v ∈ p.one then (if v ∈ S then 2 else 1)
    else if v ∈ p.half then 1
    else if v ∈ S then 1 else 0
  have hMle := NemhauserTrotter.card_dcMatch_le_sum_nat (G := G) (f := w) fun i j hij => by
    have hiV := Graph.mem_distinctVertices.mp (List.getD_mem 0 i.isLt)
    have hjV := Graph.mem_distinctVertices.mp (List.getD_mem 0 j.isLt)
    have hadj := NemhauserTrotter.adj_dcGraph.mp hij
    dsimp only [w]
    rcases mem_nemhauserTrotter_union hiV with hi0 | hih | hi1
    · have hj1 : G.distinctVertices.getD j.val 0 ∈ p.one :=
        mem_nemhauserTrotter_one_of_mem_zero_adj hi0 hjV hadj
      rcases hS _ hiV _ hjV hadj with hiS | hjS <;> split_ifs <;> omega
    · rcases mem_nemhauserTrotter_union hjV with hj0 | hjh | hj1
      · have hi1 : G.distinctVertices.getD i.val 0 ∈ p.one :=
          mem_nemhauserTrotter_one_of_mem_zero_adj hj0 hiV hadj.symm
        rcases hS _ hiV _ hjV hadj with hiS | hjS <;> split_ifs <;> omega
      · have hih' : G.distinctVertices.getD i.val 0 ∈ p.half := hih
        have hjh' : G.distinctVertices.getD j.val 0 ∈ p.half := hjh
        split_ifs <;> omega
      · have hj1' : G.distinctVertices.getD j.val 0 ∈ p.one := hj1
        have hih' : G.distinctVertices.getD i.val 0 ∈ p.half := hih
        split_ifs <;> omega
    · have hi1' : G.distinctVertices.getD i.val 0 ∈ p.one := hi1
      rcases hS _ hiV _ hjV hadj with hiS | hjS <;> split_ifs <;> omega
  have hpt : ∀ i : Fin (NemhauserTrotter.nVerts G),
      w i + (if G.distinctVertices.getD i.val 0 ∈ p.one.toFinset \ S then 1 else 0) =
        (if G.distinctVertices.getD i.val 0 ∈ p.one then 2 else 0) +
        (if G.distinctVertices.getD i.val 0 ∈ p.half then 1 else 0) +
        (if G.distinctVertices.getD i.val 0 ∈ p.zero.toFinset ∩ S then 1 else 0) := by
    intro i
    simp only [w, p, Finset.mem_sdiff, Finset.mem_inter, List.mem_toFinset,
      NemhauserTrotter.getD_mem_zero_iff, NemhauserTrotter.getD_mem_half_iff,
      NemhauserTrotter.getD_mem_one_iff]
    by_cases hL : i ∈ (NemhauserTrotter.dcCover G).left <;>
      by_cases hR : i ∈ (NemhauserTrotter.dcCover G).right <;>
      by_cases hS' : G.distinctVertices.getD i.val 0 ∈ S <;>
      simp only [hL, hR, hS', not_true_eq_false, not_false_eq_true, and_self, and_false, false_and,
        or_self, or_false, false_or, ↓reduceIte]
  have hsum := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hpt i
  simp only [Finset.sum_add_distrib] at hsum
  have hOS := NemhauserTrotter.sum_indicator_finset G (p.one.toFinset \ S) fun _ hv =>
    mem_vertices_of_mem_nemhauserTrotter_one (List.mem_toFinset.mp (Finset.mem_sdiff.mp hv).1)
  have hZS := NemhauserTrotter.sum_indicator_finset G (p.zero.toFinset ∩ S) fun _ hv =>
    mem_vertices_of_mem_nemhauserTrotter_zero (List.mem_toFinset.mp (Finset.mem_inter.mp hv).1)
  rw [hOS, hZS] at hsum
  dsimp only [p] at hsum ⊢
  rw [NemhauserTrotter.sum_two_indicator_part (nodup_nemhauserTrotter_one G)
      (fun _ => mem_vertices_of_mem_nemhauserTrotter_one),
    NemhauserTrotter.sum_indicator_part (nodup_nemhauserTrotter_half G)
      (fun _ => mem_vertices_of_mem_nemhauserTrotter_half),
    two_mul_length_nemhauserTrotter_one_add_half G] at hsum
  omega

/-- **Persistence for the computed `nemhauserTrotter G` optimum**: for `(zero, half, one) =
nemhauserTrotter G`, any vertex cover `S` of `G` can be replaced by `S' = (S \ zero) ∪ one`, which
remains a vertex cover of `G`, avoids `zero`, contains `one`, and satisfies `S'.card ≤ S.card`.
Specialized to the canonical partition returned by `nemhauserTrotter G`; `[CyganEtAl2015, §2.5,
eq. (2.2), Theorem 2.19]` states persistence for an arbitrary optimal LP solution. -/
theorem nemhauserTrotter_persistence (G : Graph) {S : Finset ℕ}
    (hS : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) :
    let p := nemhauserTrotter G
    let S' := (S \ p.zero.toFinset) ∪ p.one.toFinset
    (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S' ∨ v ∈ S') ∧
      p.one.toFinset ⊆ S' ∧ Disjoint S' p.zero.toFinset ∧ S'.card ≤ S.card := by
  have hZO := disjoint_nemhauserTrotter_zero_one G
  have hle := card_one_sdiff_le_zero_inter G hS
  refine ⟨fun u hu v hv hadj => ?_, Finset.subset_union_right,
    Finset.disjoint_union_left.mpr ⟨Finset.sdiff_disjoint, hZO.symm⟩, by finset_card⟩
  by_cases huZ : u ∈ (nemhauserTrotter G).zero
  · exact Or.inr (Finset.mem_union_right _
      (List.mem_toFinset.mpr (mem_nemhauserTrotter_one_of_mem_zero_adj huZ hv hadj)))
  by_cases hvZ : v ∈ (nemhauserTrotter G).zero
  · exact Or.inl (Finset.mem_union_right _
      (List.mem_toFinset.mpr (mem_nemhauserTrotter_one_of_mem_zero_adj hvZ hu hadj.symm)))
  exact (hS u hu v hv hadj).imp
    (fun h => Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, by simpa using huZ⟩))
    (fun h => Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨h, by simpa using hvZ⟩))

/-- **Persistence of the computed `nemhauserTrotter G` partition**: there exists a minimum vertex
cover `S*` of `G` with `one ⊆ S* ⊆ one ∪ half` for `(zero, half, one) = nemhauserTrotter G`
(specialized from `[CyganEtAl2015, §2.5, Theorem 2.19]` to the canonical half-integral optimum
computed by `nemhauserTrotter G`). -/
theorem exists_minCover_nemhauserTrotter (G : Graph) :
    ∃ S : Finset ℕ, (∀ v ∈ S, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) ∧
      S.card = G.vertexCoverNum ∧
      (nemhauserTrotter G).one.toFinset ⊆ S ∧
      S ⊆ (nemhauserTrotter G).one.toFinset ∪ (nemhauserTrotter G).half.toFinset := by
  obtain ⟨S, hSV, hScov, hScard⟩ := mem_VertexCover_iff.mp G.vertexCoverNum_mem_VertexCover
  obtain ⟨hS'cov, hone, hdisj, hle⟩ := nemhauserTrotter_persistence G hScov
  refine ⟨(S \ (nemhauserTrotter G).zero.toFinset) ∪ (nemhauserTrotter G).one.toFinset,
    fun v hv => ?_, hS'cov, ?_, hone, fun v hv => ?_⟩
  · rcases Finset.mem_union.mp hv with h | h
    · exact hSV v (Finset.mem_sdiff.mp h).1
    · exact mem_vertices_of_mem_nemhauserTrotter_one (List.mem_toFinset.mp h)
  · have hmem : (⟨G, ((S \ (nemhauserTrotter G).zero.toFinset) ∪
        (nemhauserTrotter G).one.toFinset).card⟩ : VertexCoverInstance) ∈ VertexCover :=
      mem_VertexCover_iff.mpr
        ⟨_, fun v hv => (Finset.mem_union.mp hv).elim (fun h => hSV v (Finset.mem_sdiff.mp h).1)
          (fun h => mem_vertices_of_mem_nemhauserTrotter_one (List.mem_toFinset.mp h)),
          hS'cov, rfl⟩
    have hge := Graph.vertexCoverNum_le_of_mem_VertexCover hmem
    dsimp only at hScard
    omega
  · have hvV : v ∈ G.vertices := (Finset.mem_union.mp hv).elim
      (fun h => hSV v (Finset.mem_sdiff.mp h).1)
      (fun h => mem_vertices_of_mem_nemhauserTrotter_one (List.mem_toFinset.mp h))
    rcases mem_nemhauserTrotter_union hvV with hz | hh | ho
    · exact absurd (List.mem_toFinset.mpr hz) (Finset.disjoint_left.mp hdisj hv)
    · exact Finset.mem_union_right _ (List.mem_toFinset.mpr hh)
    · exact Finset.mem_union_left _ (List.mem_toFinset.mpr ho)

/-- **Half-size lower bound on `half`**: every vertex cover `R` of the induced subgraph on
`(nemhauserTrotter G).half` satisfies `(nemhauserTrotter G).half.length ≤ 2 * R.card`. -/
theorem length_nemhauserTrotter_half_le_two_mul_card (G : Graph) {R : Finset ℕ}
    (hR : ∀ u ∈ (nemhauserTrotter G).half, ∀ v ∈ (nemhauserTrotter G).half,
      G.toSimpleGraph.Adj u v → u ∈ R ∨ v ∈ R) :
    (nemhauserTrotter G).half.length ≤ 2 * R.card := by
  set p := nemhauserTrotter G
  let R' := R ∩ p.half.toFinset
  let f : Fin (NemhauserTrotter.nVerts G) → ℕ := fun i =>
    let v := G.distinctVertices.getD i.val 0
    if v ∈ p.one ∨ v ∈ R' then 2 else 0
  have hfcov : ∀ i j, NemhauserTrotter.dcGraph G (i, j) = true → 2 ≤ f i + f j := by
    intro i j hij
    have hiV := Graph.mem_distinctVertices.mp (List.getD_mem 0 i.isLt)
    have hjV := Graph.mem_distinctVertices.mp (List.getD_mem 0 j.isLt)
    have hadj := NemhauserTrotter.adj_dcGraph.mp hij
    dsimp only [f]
    rcases mem_nemhauserTrotter_union hiV with hi0 | hih | hi1
    · have hj1 : G.distinctVertices.getD j.val 0 ∈ p.one :=
        mem_nemhauserTrotter_one_of_mem_zero_adj hi0 hjV hadj
      simp only [hj1, true_or, ↓reduceIte]
      omega
    · rcases mem_nemhauserTrotter_union hjV with hj0 | hjh | hj1
      · have hi1 : G.distinctVertices.getD i.val 0 ∈ p.one :=
          mem_nemhauserTrotter_one_of_mem_zero_adj hj0 hiV hadj.symm
        simp only [hi1, true_or, ↓reduceIte]
        omega
      · rcases hR _ hih _ hjh hadj with hiR | hjR
        · have hi' : G.distinctVertices.getD i.val 0 ∈ R' :=
            Finset.mem_inter.mpr ⟨hiR, List.mem_toFinset.mpr hih⟩
          simp only [hi', or_true, ↓reduceIte]
          omega
        · have hj' : G.distinctVertices.getD j.val 0 ∈ R' :=
            Finset.mem_inter.mpr ⟨hjR, List.mem_toFinset.mpr hjh⟩
          simp only [hj', or_true, ↓reduceIte]
          omega
      · have hj1' : G.distinctVertices.getD j.val 0 ∈ p.one := hj1
        simp only [hj1', true_or, ↓reduceIte]
        omega
    · have hi1' : G.distinctVertices.getD i.val 0 ∈ p.one := hi1
      simp only [hi1', true_or, ↓reduceIte]
      omega
  have hMle := NemhauserTrotter.card_dcMatch_le_sum_nat hfcov
  have hsum : ∑ i, f i ≤
      2 * (∑ i : Fin (NemhauserTrotter.nVerts G),
        if G.distinctVertices.getD i.val 0 ∈ p.one then (1 : ℕ) else 0) +
      2 * (∑ i : Fin (NemhauserTrotter.nVerts G),
        if G.distinctVertices.getD i.val 0 ∈ R' then (1 : ℕ) else 0) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => by
      dsimp only [f]
      split_ifs <;> first | omega | tauto
  have hO := NemhauserTrotter.sum_indicator_part (nodup_nemhauserTrotter_one G)
    (fun _ => mem_vertices_of_mem_nemhauserTrotter_one)
  have hR'card := NemhauserTrotter.sum_indicator_finset G R' fun _ hv =>
    mem_vertices_of_mem_nemhauserTrotter_half (List.mem_toFinset.mp (Finset.mem_inter.mp hv).2)
  have hR'le : R'.card ≤ R.card := Finset.card_le_card Finset.inter_subset_left
  have hMeq := two_mul_length_nemhauserTrotter_one_add_half G
  dsimp only [p] at hsum ⊢
  omega

private theorem coe_vertexCoverNum (G : Graph) :
    (G.vertexCoverNum : ℕ∞) = G.induced.vertexCoverNum :=
  ENat.natCast_toNat SimpleGraph.vertexCoverNum_ne_top_of_finite

private theorem isCover_half_sdiff_one {G : Graph} {S : Finset ℕ}
    (hS : ∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) :
    ∀ u ∈ (nemhauserTrotter G).half, ∀ v ∈ (nemhauserTrotter G).half,
      G.toSimpleGraph.Adj u v →
        u ∈ S \ (nemhauserTrotter G).one.toFinset ∨ v ∈ S \ (nemhauserTrotter G).one.toFinset :=
  fun u hu v hv hadj =>
    (hS u (mem_vertices_of_mem_nemhauserTrotter_half hu)
      v (mem_vertices_of_mem_nemhauserTrotter_half hv) hadj).imp
      (fun h => Finset.mem_sdiff.mpr ⟨h, Finset.disjoint_left.mp
        (disjoint_nemhauserTrotter_half_one G) (List.mem_toFinset.mpr hu)⟩)
      (fun h => Finset.mem_sdiff.mpr ⟨h, Finset.disjoint_left.mp
        (disjoint_nemhauserTrotter_half_one G) (List.mem_toFinset.mpr hv)⟩)

/-- Exact vertex cover number identity: `τ(G) = τ(G[half]) + |one|`. -/
theorem vertexCoverNum_eq_nemhauserTrotter (G : Graph) :
    G.induced.vertexCoverNum =
      (⟨(nemhauserTrotter G).half, G.edges⟩ : Graph).induced.vertexCoverNum +
        (nemhauserTrotter G).one.length := by
  set p := nemhauserTrotter G
  refine le_antisymm ?_ ?_
  · obtain ⟨R, hRH, hRcov, hRcard⟩ :=
      mem_VertexCover_iff.mp (⟨p.half, G.edges⟩ : Graph).vertexCoverNum_mem_VertexCover
    have hmem : (⟨G, (R ∪ p.one.toFinset).card⟩ : VertexCoverInstance) ∈ VertexCover := by
      refine mem_VertexCover_iff.mpr ⟨R ∪ p.one.toFinset, fun v hv => (Finset.mem_union.mp hv).elim
        (fun h => mem_vertices_of_mem_nemhauserTrotter_half (hRH v h))
        (fun h => mem_vertices_of_mem_nemhauserTrotter_one (List.mem_toFinset.mp h)),
        fun u hu v hv hadj => ?_, rfl⟩
      rcases mem_nemhauserTrotter_union hu with hu0 | huh | hu1
      · exact Or.inr (Finset.mem_union_right _
          (List.mem_toFinset.mpr (mem_nemhauserTrotter_one_of_mem_zero_adj hu0 hv hadj)))
      · rcases mem_nemhauserTrotter_union hv with hv0 | hvh | hv1
        · exact Or.inl (Finset.mem_union_right _
            (List.mem_toFinset.mpr (mem_nemhauserTrotter_one_of_mem_zero_adj hv0 hu hadj.symm)))
        · exact (hRcov u huh v hvh hadj).imp
            (Finset.mem_union_left _) (Finset.mem_union_left _)
        · exact Or.inr (Finset.mem_union_right _ (List.mem_toFinset.mpr hv1))
      · exact Or.inl (Finset.mem_union_right _ (List.mem_toFinset.mpr hu1))
    have hle : (R ∪ p.one.toFinset).card ≤
        (⟨p.half, G.edges⟩ : Graph).vertexCoverNum + p.one.length := by
      have := Finset.card_union_le R p.one.toFinset
      rw [List.toFinset_card_of_nodup (nodup_nemhauserTrotter_one G), hRcard] at this
      exact this
    rw [← coe_vertexCoverNum ⟨p.half, G.edges⟩]
    exact (mem_VertexCover_iff_vertexCoverNum_le.mp hmem).2.trans (by exact_mod_cast hle)
  · obtain ⟨S, -, hScov, hScard, hone, hsub⟩ := exists_minCover_nemhauserTrotter G
    have hmem : (⟨⟨p.half, G.edges⟩, (S \ p.one.toFinset).card⟩ : VertexCoverInstance) ∈
        VertexCover :=
      mem_VertexCover_iff.mpr ⟨S \ p.one.toFinset, fun _ hv => by
        obtain ⟨hvS, hv1⟩ := Finset.mem_sdiff.mp hv
        exact List.mem_toFinset.mp ((Finset.mem_union.mp (hsub hvS)).resolve_left hv1),
        isCover_half_sdiff_one hScov, rfl⟩
    have hadd : (S \ p.one.toFinset).card + p.one.length = G.vertexCoverNum := by
      rw [← List.toFinset_card_of_nodup (nodup_nemhauserTrotter_one G),
        Finset.card_sdiff_add_card_eq_card hone, hScard]
    have hτ : (⟨p.half, G.edges⟩ : Graph).induced.vertexCoverNum ≤
        ((S \ p.one.toFinset).card : ℕ∞) :=
      (mem_VertexCover_iff_vertexCoverNum_le.mp hmem).2
    rw [← coe_vertexCoverNum G]
    exact (add_le_add hτ le_rfl).trans (by exact_mod_cast hadd.le)

/-! ### Polynomial-time computability -/

namespace NemhauserTrotter

open ComputableInPolyTime

@[local fun_prop]
private theorem computableInPolyTime_doubleCover :
    ComputableInPolyTime doubleCover encGraph encBits := by
  have heq : doubleCover =
      (fun p : Graph × List ℕ × List ℕ => bipMatrix p.1 p.2.1 p.2.2) ∘
        fun G => (G, G.distinctVertices, G.distinctVertices) := rfl
  rw [heq]
  exact computableInPolyTime_bipMatrix.comp (by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_doubleCoverMatching :
    ComputableInPolyTime doubleCoverMatching encGraph BipartitePerfectMatching.encUnaryEdges := by
  have heq : doubleCoverMatching =
      (fun x : List Bool × ℕ => BipartitePerfectMatching.maximumMatching x.1 x.2) ∘
        fun G => (doubleCover G, G.distinctVertices.length) := rfl
  rw [heq]
  exact BipartitePerfectMatching.computableInPolyTime_maximumMatching.comp (by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_dcReach :
    ComputableInPolyTime dcReach encGraph (encList encBool) := by
  have heq : dcReach =
      (fun p : (List Bool × ℕ) × List (ℕ × ℕ) => reachLeft p.1.1 p.1.2 p.2) ∘
        fun G => ((doubleCover G, G.distinctVertices.length), doubleCoverMatching G) := rfl
  rw [heq]
  exact computableInPolyTime_reachLeft.comp (by fun_prop)

@[local fun_prop]
private theorem computableInPolyTime_dcRight :
    ComputableInPolyTime dcRight encGraph (encList encBool) := by
  polytime [dcRight, reachRight, BipartitePerfectMatching.adj]

private theorem nemhauserTrotter_zero_eq (G : Graph) :
    (nemhauserTrotter G).zero =
      ((List.range G.distinctVertices.length).filter fun i =>
        (dcReach G).getD i false && !((dcRight G).getD i false)).map
        fun i => G.distinctVertices.getD i 0 := rfl

private theorem nemhauserTrotter_half_eq (G : Graph) :
    (nemhauserTrotter G).half =
      ((List.range G.distinctVertices.length).filter fun i =>
        (!((dcReach G).getD i false)) != (dcRight G).getD i false).map
        fun i => G.distinctVertices.getD i 0 := rfl

private theorem nemhauserTrotter_one_eq (G : Graph) :
    (nemhauserTrotter G).one =
      ((List.range G.distinctVertices.length).filter fun i =>
        !((dcReach G).getD i false) && (dcRight G).getD i false).map
        fun i => G.distinctVertices.getD i 0 := rfl

end NemhauserTrotter

attribute [local fun_prop]
  NemhauserTrotter.computableInPolyTime_doubleCover
  NemhauserTrotter.computableInPolyTime_doubleCoverMatching
  NemhauserTrotter.computableInPolyTime_dcReach
  NemhauserTrotter.computableInPolyTime_dcRight

/-- **`nemhauserTrotter` is computable in polynomial time** on a multi-tape Turing machine. -/
@[fun_prop]
theorem computableInPolyTime_nemhauserTrotter :
    ComputableInPolyTime nemhauserTrotter encGraph NemhauserTrotter.encPartition := by
  have hZ : ComputableInPolyTime (fun G => (nemhauserTrotter G).zero)
      encGraph (encList encNat) := by
    simp_rw [NemhauserTrotter.nemhauserTrotter_zero_eq]
    polytime
  have hH : ComputableInPolyTime (fun G => (nemhauserTrotter G).half)
      encGraph (encList encNat) := by
    simp_rw [NemhauserTrotter.nemhauserTrotter_half_eq]
    polytime
  have hO : ComputableInPolyTime (fun G => (nemhauserTrotter G).one)
      encGraph (encList encNat) := by
    simp_rw [NemhauserTrotter.nemhauserTrotter_one_eq]
    polytime
  exact (by fun_prop : ComputableInPolyTime
    (fun G => NemhauserTrotter.Partition.mk
      (nemhauserTrotter G).zero (nemhauserTrotter G).half (nemhauserTrotter G).one)
    encGraph NemhauserTrotter.encPartition)

/-- **`nemhauserTrotterKernel` is computable in polynomial time** on a multi-tape Turing machine. -/
@[fun_prop]
theorem computableInPolyTime_nemhauserTrotterKernel :
    ComputableInPolyTime nemhauserTrotterKernel encVertexCoverInstance encVertexCoverInstance := by
  have _ : ComputableInPolyTime cap encVertexCoverInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_cap
  polytime [nemhauserTrotterKernel]

/-! ### Main kernelization theorems -/

/-- **The Nemhauser–Trotter kernel preserves membership in `VertexCover`.** -/
theorem nemhauserTrotterKernel_mem_iff (x : VertexCoverInstance) :
    nemhauserTrotterKernel x ∈ VertexCover ↔ x ∈ VertexCover := by
  unfold nemhauserTrotterKernel
  dsimp only
  set p := nemhauserTrotter x.graph
  have hτeq : x.graph.induced.vertexCoverNum =
      (⟨p.half, x.graph.edges⟩ : Graph).induced.vertexCoverNum + p.one.length :=
    vertexCoverNum_eq_nemhauserTrotter x.graph
  by_cases hcap : decide (cap x = x.k) = true
  · simp only [hcap, ↓reduceIte]
    have hcap' : cap x = x.k := of_decide_eq_true hcap
    have hkn : x.k ≤ x.graph.vertices.toFinset.card := by
      have := cap_eq x
      omega
    rw [hcap']
    split_ifs with hok hsmall
    · obtain ⟨h1, -⟩ := by simpa using hok
      have hs : p.half.length ≤ x.k - p.one.length := of_decide_eq_true hsmall
      have hτh : (⟨p.half, x.graph.edges⟩ : Graph).induced.vertexCoverNum ≤ p.half.length := by
        refine SimpleGraph.vertexCoverNum_le_card_sub_one.trans ?_
        rw [ENat.card_eq_coe_fintype_card, Graph.card_vertexSubtype,
          List.toFinset_card_of_nodup (nodup_nemhauserTrotter_half x.graph)]
        exact tsub_le_self
      have hsum : p.half.length + p.one.length ≤ x.k := by omega
      exact iff_of_true
        (mem_VertexCover_iff_exists_card_le.mpr ⟨by simp, ∅, by simp, by simp, by simp⟩)
        (mem_VertexCover_iff_vertexCoverNum_le.mpr
          ⟨hkn, hτeq ▸ (add_le_add hτh le_rfl).trans (by exact_mod_cast hsum)⟩)
    · obtain ⟨h1, -⟩ := by simpa using hok
      have hlt : x.k - p.one.length < p.half.length :=
        not_le.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hsmall))
      rw [mem_VertexCover_iff_vertexCoverNum_le, mem_VertexCover_iff_vertexCoverNum_le,
        vertexCoverNum_relabelGraph x.graph (nodup_nemhauserTrotter_half x.graph), hτeq]
      simp only [relabelGraph, List.toFinset_range, Finset.card_range, hlt.le, hkn, true_and]
      cases (⟨p.half, x.graph.edges⟩ : Graph).induced.vertexCoverNum with
      | top => simp
      | coe b =>
        norm_cast
        omega
    · refine iff_of_false Buss.noInstance_notMem fun hx => hok ?_
      obtain ⟨S, -, hScov, hScard⟩ := mem_VertexCover_iff.mp hx
      obtain ⟨hS'cov, hone, -, hle⟩ := nemhauserTrotter_persistence x.graph hScov
      set S' := (S \ p.zero.toFinset) ∪ p.one.toFinset
      have hcard : p.one.length + (S' \ p.one.toFinset).card = S'.card := by
        rw [← List.toFinset_card_of_nodup (nodup_nemhauserTrotter_one x.graph)]
        finset_card
      have hh := length_nemhauserTrotter_half_le_two_mul_card x.graph
        (isCover_half_sdiff_one hS'cov)
      dsimp only [p] at hcard hh ⊢
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega), decide_eq_true (by omega)⟩
  · simp only [hcap]
    exact iff_of_false Buss.noInstance_notMem fun hx => hcap <| decide_eq_true <|
      (cap_eq x).trans (min_eq_right (mem_VertexCover_iff_vertexCoverNum_le.mp hx).1)

/-- The Nemhauser–Trotter kernel has at most `2 k'` vertices, where `k'` is the output target. -/
theorem length_nemhauserTrotterKernel_vertices_le_k (x : VertexCoverInstance) :
    (nemhauserTrotterKernel x).graph.vertices.length ≤ 2 * (nemhauserTrotterKernel x).k := by
  unfold nemhauserTrotterKernel
  dsimp only
  split_ifs with _ hok _
  · simp
  · simp only [relabelGraph, List.length_range]
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp hok).2
  · simp [Buss.noInstance]
  · simp [Buss.noInstance]

/-- **The Nemhauser–Trotter kernel has at most `2 k` vertices**, where `k` is the input target. -/
theorem length_nemhauserTrotterKernel_vertices_le (x : VertexCoverInstance) :
    (nemhauserTrotterKernel x).graph.vertices.length ≤ 2 * x.k := by
  have hk := length_nemhauserTrotterKernel_vertices_le_k x
  unfold nemhauserTrotterKernel at hk ⊢
  dsimp only at hk ⊢
  split_ifs at hk ⊢ with _ _ _
  · simp
  · exact hk.trans (Nat.mul_le_mul_left 2 ((Nat.sub_le _ _).trans (cap_le_snd x)))
  · simp [Buss.noInstance]
  · simp [Buss.noInstance]

/-- The Nemhauser–Trotter kernel lists at most `k (2 k - 1)` edges. -/
theorem length_nemhauserTrotterKernel_edges_le (x : VertexCoverInstance) :
    (nemhauserTrotterKernel x).graph.edges.length ≤ x.k * (2 * x.k - 1) := by
  have hV := length_nemhauserTrotterKernel_vertices_le x
  unfold nemhauserTrotterKernel at hV ⊢
  dsimp only at hV ⊢
  split_ifs at hV ⊢ with _ _ _
  · simp
  · dsimp only at hV ⊢
    rw [show (relabelGraph x.graph (nemhauserTrotter x.graph).half).vertices =
      List.range (nemhauserTrotter x.graph).half.length from rfl, List.length_range] at hV
    have hE := two_mul_length_relabelGraph_edges_le x.graph (nemhauserTrotter x.graph).half
    have hmono : (nemhauserTrotter x.graph).half.length *
        ((nemhauserTrotter x.graph).half.length - 1) ≤ 2 * x.k * (2 * x.k - 1) := by gcongr
    rw [mul_assoc] at hmono
    omega
  · simp [Buss.noInstance]
  · simp [Buss.noInstance]

/-- The Nemhauser–Trotter kernel has target at most `max k 1`. -/
theorem nemhauserTrotterKernel_k_le (x : VertexCoverInstance) :
    (nemhauserTrotterKernel x).k ≤ max x.k 1 := by
  unfold nemhauserTrotterKernel
  dsimp only
  split_ifs
  · exact Nat.zero_le _
  · exact le_max_of_le_left ((Nat.sub_le _ _).trans (cap_le_snd x))
  · exact le_max_right _ _
  · exact le_max_right _ _

/-- **The Nemhauser–Trotter kernel has encoded length at most
`64 (k + 1) ^ 2 (Nat.log2 (k + 1) + 1)` bits** under `encVertexCoverInstance`. -/
theorem length_encode_nemhauserTrotterKernel_le (x : VertexCoverInstance) :
    (encVertexCoverInstance (nemhauserTrotterKernel x)).length ≤
      64 * (x.k + 1) ^ 2 * (Nat.log2 (x.k + 1) + 1) := by
  unfold nemhauserTrotterKernel
  dsimp only
  by_cases hcap : decide (cap x = x.k) = true
  · simp only [hcap, ↓reduceIte]
    by_cases hok : (decide ((nemhauserTrotter x.graph).one.length ≤ cap x) &&
        decide ((nemhauserTrotter x.graph).half.length ≤
          2 * (cap x - (nemhauserTrotter x.graph).one.length))) = true
    · simp only [hok, ↓reduceIte]
      have hrem : cap x - (nemhauserTrotter x.graph).one.length ≤ x.k :=
        (Nat.sub_le (cap x) (nemhauserTrotter x.graph).one.length).trans (cap_le_snd x)
      have hV : (nemhauserTrotter x.graph).half.length ≤ 2 * x.k :=
        (of_decide_eq_true (Bool.and_eq_true_iff.mp hok).2).trans (Nat.mul_le_mul_left 2 hrem)
      exact length_encode_kernel_branch_le x.graph (nemhauserTrotter x.graph).half
        hrem (by omega) (by nlinarith only [hV]) (by decide)
    · simp only [hok]
      exact length_encode_noInstance_le (by decide)
  · simp only [hcap]
    exact length_encode_noInstance_le (by decide)

/-- **The Nemhauser–Trotter kernel is a kernelization of `VertexCover`** parameterized by the target
size `k`, with encoded-size bound `64 (k + 1) ^ 2 (Nat.log2 (k + 1) + 1)` (and at most `2 k`
vertices by `length_nemhauserTrotterKernel_vertices_le`;
`[CyganEtAl2015, §2.5, Theorem 2.21]`). -/
theorem isKernelization_nemhauserTrotterKernel :
    IsKernelization encVertexCoverInstance (fun x => x.k) VertexCover nemhauserTrotterKernel
      fun k => 64 * (k + 1) ^ 2 * (Nat.log2 (k + 1) + 1) :=
  isKernelization_of_encode_bound (by decide) computableInPolyTime_nemhauserTrotterKernel
    nemhauserTrotterKernel_mem_iff length_encode_nemhauserTrotterKernel_le
    nemhauserTrotterKernel_k_le

end Cslib.Complexity.VertexCover
