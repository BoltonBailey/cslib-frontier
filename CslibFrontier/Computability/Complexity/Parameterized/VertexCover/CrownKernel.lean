/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.BussKernel
public import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership
public import CslibFrontier.Computability.Complexity.Problems.VertexCover.Approximation
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Crown
import CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-time crown finder and `3k`-vertex kernel for vertex cover

This module gives a polynomial-time crown-finding algorithm and a linear-vertex (`≤ 3k` vertices)
kernelization of the encoded `Cslib.Complexity.VertexCover` problem, parameterized by the target
cover size `k`. It is an independent formulation in the library's multi-tape Turing machine and
edge-list graph model, following the classical crown-reduction method of
[AbuKhzamFellowsLangstonSuters2007], [ChorFellowsJuedes2004], and [CyganEtAl2015] (cited without
locators; primary texts were not inspected for this module).

## Construction

Given an encoded graph `G : Graph` with `n` distinct declared vertices,
`Cslib.Complexity.VertexCover.findCrown` computes:

1. A greedy maximal matching `M₀` of the declared edges of `G` and its endpoint cover
   `U = approxCover G` (`|U| = 2 |M₀|`), leaving the independent set `I` of unmatched distinct
   declared vertices.
2. A maximum matching `M₁` of the bipartite graph between `I` and `U`, reusing
   `Cslib.Complexity.BipartitePerfectMatching.maximumMatching` on the padded square row-major
   adjacency matrix of side `s = max |I| |U|`.
3. The set `C ⊆ I` of left vertices reachable from `M₁`-unmatched left vertices by
   `M₁`-alternating paths (`Cslib.Complexity.VertexCover.Crown.reachLeft`), and its neighbourhood
   `H ⊆ U`. Since `M₁` is maximum, the alternating layers stabilize after `s` steps without
   reaching a free right vertex, so `H` matches into `C` and `(C, H)` is a crown of `G.induced`
   (`Cslib.ForMathlib.SimpleGraph.IsCrown`).
4. The larger of `M₀` and `M₁` as a witness matching `M`. The stable Kőnig layer cover satisfies
   `|I \ C| + |H| ≤ |M₁|`, which gives `|H| ≤ |M|` and the subtraction-free quantitative crown
   bound `n + |H| ≤ 3 |M| + |C|`. In particular, whenever `3 k < n`, either `k < |M|` (giving an
   explicit matching of more than `k` edges) or `|H| < |C|` (so `C` is nonempty).

`Cslib.Complexity.VertexCover.crownKernel` first rejects inputs with `k > n` (using
`Cslib.Complexity.VertexCover.cap` to keep the working target in unary). It then iterates crown
reduction at most `n` times while more than `3 k'` vertices remain: if `findCrown` returns a
matching of more than `k'` edges it rejects to `Cslib.Complexity.VertexCover.Buss.noInstance`;
otherwise it deletes `C ∪ H` and decreases `k'` by `|H|`, preserving exact equivalence of the
vertex cover number by `Cslib.ForMathlib.SimpleGraph.IsCrown.vertexCoverNum_le_iff`.

Because `Cslib.Complexity.VertexCover` asks for a cover of *exactly* the target size, once at most
`3 k'` residual vertices remain, an instance with `|R| ≤ k'` is mapped directly to the trivial
yes-instance `⟨⟨[], []⟩, 0⟩` (all of `R` covers `G[R]`), and an instance with `k' < |R| ≤ 3 k'` is
densely relabeled to `0, …, |R| - 1` keeping each undirected edge once as `(i, j)` with `i < j`.

## Encoded size and scope

For every input `x` with target `k = x.k`, the output has at most `3 k` vertices (and also at most
`3 k'` vertices in its own target `k' ≤ max k 1`), at most `3 k (3 k - 1) / 2` listed edges, and
encoded length at most `128 (k + 1) ^ 2 (Nat.log2 (k + 1) + 1)` bits under
`encVertexCoverInstance`. Because `encGraph` encodes graphs as framed lists of binary vertex labels
and binary edge pairs rather than adjacency matrices, each of the `O(k ^ 2)` listed edges carries
`O(log k)`-bit endpoint labels, yielding `O(k ^ 2 log k)` bits (and hence `O(k ^ 3)` bits) rather
than `O(k ^ 2)` bits. The LP-based `2k`-vertex Nemhauser–Trotter kernel and the expansion lemma are
not formalized here.

The executable algorithm definitions are marked `@[expose]` so small instances can be evaluated by
`decide +kernel` in tests.

## Main definitions

* `Cslib.Complexity.VertexCover.Crown.Witness`,
  `Cslib.Complexity.VertexCover.Crown.encWitness`: a crown `(crown, head)` paired with a witness
  matching, and its framed binary encoding.
* `Cslib.Complexity.VertexCover.findCrown`: polynomial-time crown and matching finder.
* `Cslib.Complexity.VertexCover.crownKernel`: polynomial-time `3k`-vertex kernel for `VertexCover`.

## Main results

* `Cslib.Complexity.VertexCover.isCrown_findCrown`: `findCrown` always outputs a valid crown of
  `G.induced`.
* `Cslib.Complexity.VertexCover.exists_isMatchingInto_findCrown_matching`: the returned matching
  list witnesses `Cslib.ForMathlib.SimpleGraph.IsMatchingInto` of the same size in `G.induced`.
* `Cslib.Complexity.VertexCover.length_findCrown_head_le_matching`,
  `Cslib.Complexity.VertexCover.card_vertices_add_length_findCrown_head_le`: quantitative crown
  lemma bounds `|H| ≤ |M|` and `|V| + |H| ≤ 3 |M| + |C|`.
* `Cslib.Complexity.VertexCover.computableInPolyTime_findCrown`: `findCrown` is polynomial-time.
* `Cslib.Complexity.VertexCover.crownKernel_mem_iff`: `crownKernel` preserves membership in
  `VertexCover`.
* `Cslib.Complexity.VertexCover.length_crownKernel_vertices_le`,
  `Cslib.Complexity.VertexCover.length_crownKernel_vertices_le_k`,
  `Cslib.Complexity.VertexCover.length_crownKernel_edges_le`,
  `Cslib.Complexity.VertexCover.length_encode_crownKernel_le`: at most `3 k` (and `3 k'`)
  vertices, at most `3 k (3 k - 1) / 2` edges, and encoded length at most
  `128 (k + 1) ^ 2 (Nat.log2 (k + 1) + 1)`.
* `Cslib.Complexity.VertexCover.computableInPolyTime_crownKernel`,
  `Cslib.Complexity.VertexCover.isKernelization_crownKernel`: `crownKernel` is a polynomial-time
  kernelization of `VertexCover`.

## References

* [F. N. Abu-Khzam, M. R. Fellows, M. A. Langston, W. H. Suters, *Crown structures for vertex
  cover kernelization*][AbuKhzamFellowsLangstonSuters2007]
* [B. Chor, M. Fellows, D. Juedes, *Linear kernels in linear time, or how to save `k` colors in
  `O(n²)` steps*][ChorFellowsJuedes2004]
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

namespace Cslib.Complexity.VertexCover

open Turing.MultiTapeTM
open Cslib.Algorithms.Lean.VertexCover
open Cslib.ForMathlib.SimpleGraph

namespace Crown

/-! ### Algorithm definitions -/

@[expose] section

/-- Crown-finder output record pairing vertex lists `crown` and `head` with a witness matching
`matching`. -/
@[ext]
structure Witness where
  /-- Crown vertex list (distinct declared vertices forming an independent set in `findCrown`). -/
  crown : List ℕ
  /-- Head vertex list (distinct declared neighbours of `crown` in `findCrown`). -/
  head : List ℕ
  /-- Witness matching edges (declared edges with pairwise distinct endpoints in `findCrown`). -/
  matching : List (ℕ × ℕ)
  deriving DecidableEq, Repr, Inhabited

end

/-- Framed binary encoding of `Witness` as `(crown, (head, matching))`, with `crown` and `head` as
framed lists of binary vertex labels and `matching` as `encEdgeList`. -/
enc_structure encWitness : Witness where
  crown : (encList encNat),
  head : (encList encNat),
  matching : encEdgeList

attribute [fun_prop] encWitness_crown_polyTime encWitness_head_polyTime
  encWitness_matching_polyTime encWitness_mk_polyTime

/-- Row-major `s × s` Boolean matrix (`s = max I.length U.length`) whose `(i, j)` entry tests
`G.adjBool (I.getD i 0) (U.getD j 0)` for positions `i < I.length` and `j < U.length`, padded with
`false` outside `I` and `U`. When `I` and `U` are disjoint lists of distinct declared vertices,
this is the bipartite adjacency matrix between `I` and `U` in `G.induced`. -/
@[expose] def bipMatrix (G : Graph) (I U : List ℕ) : List Bool :=
  let s := max I.length U.length
  (List.range s).flatMap fun i =>
    (List.range s).map fun j =>
      decide (i < I.length) && decide (j < U.length) && G.adjBool (I.getD i 0) (U.getD j 0)

/-- One synchronous alternating-reachability pass on left indices `0, …, s - 1`: keep every reached
index `u` (`r.getD u false = true`), and add `u` whenever some pair `e ∈ M` has `e.1 = u` and
`BipartitePerfectMatching.adj w s u' e.2 = true` for a reached left index `u' < s`. -/
@[expose] def reachStep (w : List Bool) (s : ℕ) (M : List (ℕ × ℕ)) (r : List Bool) : List Bool :=
  (List.range s).map fun u =>
    r.getD u false ||
      M.any fun e =>
        decide (e.1 = u) &&
          (List.range s).any fun u' =>
            r.getD u' false && BipartitePerfectMatching.adj w s u' e.2

/-- Iterate `reachStep w s M` for `s` steps from the left indices `u < s` with no pair `e ∈ M`
having `e.1 = u`. When `w` is an `s × s` row-major matrix and every pair in `M` has coordinates
below `s`, this gives the Boolean mask of left indices `u < s` reachable from an `M`-unmatched
left index by an `M`-alternating path of at most `s` matched edges in `w`. -/
@[expose] def reachLeft (w : List Bool) (s : ℕ) (M : List (ℕ × ℕ)) : List Bool :=
  (reachStep w s M)^[s]
    ((List.range s).map fun u => !(M.any fun e => decide (e.1 = u)))

/-- Enumerate `(I.getD i 0, U.getD j 0)` over all in-range index pairs `(i, j) ∈ M` with
`i < I.length` and `j < U.length`, in lexicographic index order. Each in-range index pair is
visited once; the resulting vertex-label list is duplicate-free when `I.Nodup` and `U.Nodup`, and
has pairwise distinct endpoints when in addition `I` and `U` are disjoint and `M` restricts to a
matching on `{0, …, I.length - 1} × {0, …, U.length - 1}`. -/
@[expose] def bipEdges (I U : List ℕ) (M : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (List.range I.length).flatMap fun i =>
    ((List.range U.length).filter fun j => decide ((i, j) ∈ M)).map fun j =>
      (I.getD i 0, U.getD j 0)

/-- State of iterated crown reduction: remaining vertices, remaining target, and feasibility flag.
-/
@[ext]
structure ReduceState where
  /-- Remaining vertex list (kept duplicate-free and declared along `reduce`). -/
  verts : List ℕ
  /-- Remaining vertex-cover target. -/
  k : ℕ
  /-- `false` once a matching strictly larger than the remaining target has been found. -/
  ok : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Private encoding of `ReduceState` with `verts` in binary and `k` in unary. -/
private enc_structure encReduceState : ReduceState where
  verts : (encList encNat),
  k : encUnary,
  ok : encBool

/-- Construct the position-indexed graph on vertices `0, …, vs.length - 1` whose edges are all
ordered index pairs `(i, j)` with `i < j < vs.length` and `G.adjBool (vs.getD i 0) (vs.getD j 0)`
(note that `G.adjBool` reads `G.edges` even for labels outside `G.vertices`, e.g.
`relabelGraph ⟨[], [(10, 20)]⟩ [10, 20]` has edge `(0, 1)`). When `vs` is a list of distinct
declared vertices (`vs.Nodup` and `∀ v ∈ vs, v ∈ G.vertices`), this is the induced subgraph of
`G.induced` on `vs` relabeled to `0, …, vs.length - 1`, listing each undirected edge once as
`(i, j)` with `i < j`. -/
@[expose] def relabelGraph (G : Graph) (vs : List ℕ) : Graph :=
  ⟨List.range vs.length,
    (List.range vs.length).flatMap fun j =>
      ((List.range j).filter fun i => G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun i => (i, j)⟩

end Crown

/-- **Polynomial-time crown finder**: computes a crown `(crown, head)` of `G.induced` together with
a witness matching `matching` by taking a greedy maximal matching `M₀`, computing a maximum
bipartite matching `M₁` between the unmatched vertices `I` and the matched vertices `U`, and
collecting the `M₁`-alternating reachable subset of `I` and its neighbourhood in `U`. -/
@[expose] def findCrown (G : Graph) : Crown.Witness :=
  let M₀ := greedyMatching (declaredEdges G)
  let U := approxCover G
  let I := G.distinctVertices.filter fun v => !decide (v ∈ U)
  let s := max I.length U.length
  let w := Crown.bipMatrix G I U
  let M := BipartitePerfectMatching.maximumMatching w s
  let r := Crown.reachLeft w s M
  let C := ((List.range I.length).filter fun i => r.getD i false).map fun i => I.getD i 0
  let H := U.filter fun v => C.any fun c => G.adjBool c v
  let M₁ := Crown.bipEdges I U M
  { crown := C
    head := H
    matching := if decide (M₀.length < M₁.length) then M₁ else M₀ }

namespace Crown

/-- One round of crown reduction on `G`: stop once `ok = false` or `verts.length ≤ 3 * k`;
otherwise run `findCrown` on `⟨verts, G.edges⟩` (the induced subgraph on `verts` when
`∀ v ∈ verts, v ∈ G.vertices`), rejecting to `⟨[], 0, false⟩` if its matching exceeds `k` and
deleting `crown ∪ head` (decreasing `k` by `head.length`) otherwise. -/
@[expose] def reduceStep (G : Graph) (st : ReduceState) : ReduceState :=
  if !st.ok || decide (st.verts.length ≤ 3 * st.k) then st
  else
    let w := findCrown ⟨st.verts, G.edges⟩
    if decide (st.k < w.matching.length) then ⟨[], 0, false⟩
    else
      ⟨st.verts.filter fun v => !decide (v ∈ w.crown) && !decide (v ∈ w.head),
        st.k - w.head.length, true⟩

/-- Iterate `reduceStep` for `x.graph.distinctVertices.length` rounds starting from the distinct
declared vertices and the capped target `cap x`. -/
@[expose] def reduce (x : VertexCoverInstance) : ReduceState :=
  (reduceStep x.graph)^[x.graph.distinctVertices.length]
    ⟨x.graph.distinctVertices, cap x, true⟩

end Crown

/-- **Crown-reduction kernel for `VertexCover`**, producing at most `3 * x.k` vertices. -/
@[expose] def crownKernel (x : VertexCoverInstance) : VertexCoverInstance :=
  if decide (cap x = x.k) then
    let st := Crown.reduce x
    if st.ok then
      if decide (st.verts.length ≤ st.k) then ⟨⟨[], []⟩, 0⟩
      else ⟨Crown.relabelGraph x.graph st.verts, st.k⟩
    else Buss.noInstance
  else Buss.noInstance

/-! ### Alternating reachability and bipartite helpers -/

namespace Crown

open Cslib.Algorithms.Lean.MaxFlow
open BipartitePerfectMatching (adj edgeSet mem_edgeSet maximumMatching
  isMaxMatching_maximumMatching lt_of_mem_maximumMatching)

private def indepPart (G : Graph) : List ℕ :=
  G.distinctVertices.filter fun v => !decide (v ∈ approxCover G)

private def bipSide (G : Graph) : ℕ :=
  max (indepPart G).length (approxCover G).length

private def bipMat (G : Graph) : List Bool :=
  bipMatrix G (indepPart G) (approxCover G)

private def bipMatch (G : Graph) : List (ℕ × ℕ) :=
  maximumMatching (bipMat G) (bipSide G)

private def bipReach (G : Graph) : List Bool :=
  reachLeft (bipMat G) (bipSide G) (bipMatch G)

private theorem nodup_indepPart (G : Graph) : (indepPart G).Nodup :=
  G.nodup_distinctVertices.filter _

private theorem mem_indepPart {G : Graph} {v : ℕ} :
    v ∈ indepPart G ↔ v ∈ G.vertices ∧ v ∉ approxCover G := by
  simp [indepPart, Graph.mem_distinctVertices]

private theorem length_indepPart_add_approxCover (G : Graph) :
    (indepPart G).length + (approxCover G).length = G.vertices.toFinset.card := by
  have hsub : (approxCover G).toFinset ⊆ G.vertices.toFinset := fun _ hv =>
    List.mem_toFinset.mpr (mem_vertices_of_mem_approxCover (List.mem_toFinset.mp hv))
  have heq : (indepPart G).toFinset = G.vertices.toFinset \ (approxCover G).toFinset := by
    ext v
    simp [mem_indepPart]
  rw [← List.toFinset_card_of_nodup (nodup_indepPart G),
    ← List.toFinset_card_of_nodup (nodup_approxCover G), heq]
  finset_card

private theorem adj_bipMatrix {G : Graph} {I U : List ℕ} {i j : ℕ}
    (hi : i < max I.length U.length) (hj : j < max I.length U.length) :
    adj (bipMatrix G I U) (max I.length U.length) i j = true ↔
      i < I.length ∧ j < U.length ∧ G.toSimpleGraph.Adj (I.getD i 0) (U.getD j 0) := by
  set s := max I.length U.length with hs
  rw [adj, List.getD_eq_getElem?_getD, show j + s * i = i * s + j by ring, bipMatrix]
  dsimp only
  rw [← hs, List.getElem?_flatMap_mul_add (List.range s) _ s (fun _ _ => by simp)
    (by simpa using hi) hj]
  simp [List.getElem_range, hj, and_assoc]

private theorem getD_reachStep_iterate (w : List Bool) {s : ℕ} {M : List (ℕ × ℕ)}
    (hM : ∀ e ∈ M, e.1 < s ∧ e.2 < s) (t : ℕ) (u : Fin s) :
    ((reachStep w s M)^[t]
      ((List.range s).map fun i => !(M.any fun e => decide (e.1 = i)))).getD u false = true ↔
      u ∈ altLeft (BipartitePerfectMatching.graph w s) (edgeSet s M) t := by
  induction t generalizing u with
  | zero =>
    simp only [Function.iterate_zero, id_eq, List.getD_map_range _ _ u.isLt, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq, List.any_eq_true, decide_eq_true_eq, mem_altLeft_zero,
      mem_matchedLeft, mem_edgeSet]
    exact not_congr ⟨fun ⟨⟨_, b⟩, he, h⟩ => ⟨⟨b, (hM _ he).2⟩, h ▸ he⟩,
      fun ⟨v, hv⟩ => ⟨_, hv, rfl⟩⟩
  | succ t ih =>
    rw [Function.iterate_succ_apply', reachStep, List.getD_map_range _ _ u.isLt,
      Bool.or_eq_true, ih u, mem_altLeft_succ]
    refine or_congr_right ?_
    simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_range, mem_edgeSet,
      mem_altRight, BipartitePerfectMatching.graph]
    constructor
    · rintro ⟨⟨a, b⟩, he, rfl, u', hu', hr, ha⟩
      exact ⟨⟨b, (hM _ he).2⟩, he, ⟨u', hu'⟩, (ih ⟨u', hu'⟩).mp hr, ha⟩
    · rintro ⟨v, huv, u', hu', ha⟩
      exact ⟨(u.val, v.val), huv, rfl, u'.val, u'.isLt, (ih u').mpr hu', ha⟩

private theorem getD_bipReach_iff (G : Graph) (u : Fin (bipSide G)) :
    (bipReach G).getD u false = true ↔
      u ∈ altLeft (BipartitePerfectMatching.graph (bipMat G) (bipSide G))
        (edgeSet (bipSide G) (bipMatch G)) (bipSide G) :=
  getD_reachStep_iterate _ (fun _ => lt_of_mem_maximumMatching) _ u

private theorem bip_stable_and_matched (G : Graph) :
    let B := BipartitePerfectMatching.graph (bipMat G) (bipSide G)
    let Ms := edgeSet (bipSide G) (bipMatch G)
    IsMaxMatching B Ms ∧
      altLeft B Ms (bipSide G + 1) = altLeft B Ms (bipSide G) ∧
      altRight B Ms (bipSide G) ⊆ matchedRight Ms := by
  have hmax := isMaxMatching_maximumMatching (bipMat G) (bipSide G)
  refine ⟨hmax, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using
      altLeft_stable_card (BipartitePerfectMatching.graph (bipMat G) (bipSide G))
        (edgeSet (bipSide G) (bipMatch G))
  · exact noShortAug_of_forall_not_isAugmentingPath hmax.1
      (fun _ => hmax.not_isAugmentingPath) (bipSide G + 1) (bipSide G) (Nat.lt_succ_self _)

/-! ### Correctness of `findCrown` -/

private theorem findCrown_crown_eq (G : Graph) :
    (findCrown G).crown =
      ((List.range (indepPart G).length).filter fun i => (bipReach G).getD i false).map
        fun i => (indepPart G).getD i 0 := rfl

private theorem findCrown_head_eq (G : Graph) :
    (findCrown G).head =
      (approxCover G).filter fun v => (findCrown G).crown.any fun c => G.adjBool c v := rfl

private theorem findCrown_matching_eq (G : Graph) :
    (findCrown G).matching =
      if decide ((greedyMatching (declaredEdges G)).length <
          (bipEdges (indepPart G) (approxCover G) (bipMatch G)).length)
      then bipEdges (indepPart G) (approxCover G) (bipMatch G)
      else greedyMatching (declaredEdges G) := rfl

private theorem mem_findCrown_crown_iff {G : Graph} {v : ℕ} :
    v ∈ (findCrown G).crown ↔
      ∃ i < (indepPart G).length,
        (bipReach G).getD i false = true ∧ (indepPart G).getD i 0 = v := by
  simp [findCrown_crown_eq, and_assoc]

private theorem mem_indepPart_of_mem_crown {G : Graph} {v : ℕ} (hv : v ∈ (findCrown G).crown) :
    v ∈ indepPart G := by
  obtain ⟨i, hi, _, rfl⟩ := mem_findCrown_crown_iff.mp hv
  exact List.getD_mem 0 hi

private theorem mem_findCrown_head_iff {G : Graph} {v : ℕ} :
    v ∈ (findCrown G).head ↔
      v ∈ approxCover G ∧ ∃ c ∈ (findCrown G).crown, G.toSimpleGraph.Adj c v := by
  simp [findCrown_head_eq]

private theorem mem_altRight_bip_iff (G : Graph) (j : Fin (bipSide G)) :
    j ∈ altRight (BipartitePerfectMatching.graph (bipMat G) (bipSide G))
        (edgeSet (bipSide G) (bipMatch G)) (bipSide G) ↔
      j.val < (approxCover G).length ∧ (approxCover G).getD j.val 0 ∈ (findCrown G).head := by
  rw [mem_altRight, mem_findCrown_head_iff]
  simp only [BipartitePerfectMatching.graph, mem_findCrown_crown_iff]
  constructor
  · rintro ⟨i, hi, ha⟩
    obtain ⟨hiI, hjU, hadj⟩ := (adj_bipMatrix i.isLt j.isLt).mp ha
    exact ⟨hjU, List.getD_mem 0 hjU, _, ⟨i.val, hiI, (getD_bipReach_iff G i).mpr hi, rfl⟩, hadj⟩
  · rintro ⟨hjU, -, _, ⟨i, hiI, hr, rfl⟩, hadj⟩
    have his : i < bipSide G := lt_of_lt_of_le hiI (le_max_left _ _)
    exact ⟨⟨i, his⟩, (getD_bipReach_iff G ⟨i, his⟩).mp hr,
      (adj_bipMatrix his j.isLt).mpr ⟨hiI, hjU, hadj⟩⟩

private theorem length_findCrown_crown_eq_card (G : Graph) :
    (findCrown G).crown.length =
      ((Finset.univ.filter fun i : Fin (bipSide G) => i.val < (indepPart G).length) ∩
        altLeft (BipartitePerfectMatching.graph (bipMat G) (bipSide G))
          (edgeSet (bipSide G) (bipMatch G)) (bipSide G)).card := by
  rw [findCrown_crown_eq, List.length_map,
    ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun i hi => ⟨i, lt_of_lt_of_le (by
      simpa using (List.mem_filter.mp (List.mem_toFinset.mp hi)).1) (le_max_left _ _)⟩)
    (fun i hi => ?_) (fun _ _ _ _ h => Fin.mk.inj h) (fun u hu => ?_)
  · obtain ⟨hiI, hr⟩ := by simpa using List.mem_toFinset.mp hi
    exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiI⟩,
      (getD_bipReach_iff G ⟨i, lt_of_lt_of_le hiI (le_max_left _ _)⟩).mp hr⟩
  · obtain ⟨huI, hualt⟩ := Finset.mem_inter.mp hu
    exact ⟨u.val, List.mem_toFinset.mpr (List.mem_filter.mpr
      ⟨List.mem_range.mpr (Finset.mem_filter.mp huI).2,
        (getD_bipReach_iff G u).mpr hualt⟩), rfl⟩

private theorem length_findCrown_head_eq_card (G : Graph) :
    (findCrown G).head.length =
      (altRight (BipartitePerfectMatching.graph (bipMat G) (bipSide G))
        (edgeSet (bipSide G) (bipMatch G)) (bipSide G)).card := by
  have hnd : (findCrown G).head.Nodup := by
    rw [findCrown_head_eq]
    exact (nodup_approxCover G).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  symm
  refine Finset.card_bij (fun j _ => (approxCover G).getD j.val 0)
    (fun j hj => List.mem_toFinset.mpr ((mem_altRight_bip_iff G j).mp hj).2)
    (fun j₁ hj₁ j₂ hj₂ h => Fin.ext (List.getD_inj_of_nodup (nodup_approxCover G) 0
      ((mem_altRight_bip_iff G j₁).mp hj₁).1 ((mem_altRight_bip_iff G j₂).mp hj₂).1 h))
    (fun v hv => ?_)
  have hvH : v ∈ (findCrown G).head := List.mem_toFinset.mp hv
  have hvU := (mem_findCrown_head_iff.mp hvH).1
  have hjU : (approxCover G).idxOf v < (approxCover G).length := List.idxOf_lt_length_iff.mpr hvU
  have hget : (approxCover G).getD ((approxCover G).idxOf v) 0 = v := List.getD_idxOf hvU 0
  refine ⟨⟨(approxCover G).idxOf v, lt_of_lt_of_le hjU (le_max_right _ _)⟩, ?_, hget⟩
  exact (mem_altRight_bip_iff G _).mpr ⟨hjU, hget.symm ▸ hvH⟩

private theorem mem_bipEdges_iff {I U : List ℕ} {M : List (ℕ × ℕ)} {e : ℕ × ℕ} :
    e ∈ bipEdges I U M ↔
      ∃ i < I.length, ∃ j < U.length, (i, j) ∈ M ∧ (I.getD i 0, U.getD j 0) = e := by
  simp [bipEdges, and_assoc]

private theorem nodup_bipEdges_map_fst (G : Graph) :
    ((bipEdges (indepPart G) (approxCover G) (bipMatch G)).map Prod.fst).Nodup := by
  have hM := (isMaxMatching_maximumMatching (bipMat G) (bipSide G)).1
  rw [bipEdges, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun i hi => ?_, List.nodup_range.imp_of_mem fun {i₁ i₂} hi₁ hi₂ hne => ?_⟩
  · rw [List.mem_range] at hi
    rw [List.map_map]
    refine List.nodup_iff_pairwise_ne.mpr (List.pairwise_map.mpr ?_)
    refine List.Pairwise.imp_of_mem (fun {j₁ j₂} hj₁ hj₂ hne => ?_)
      (List.nodup_range.filter _)
    obtain ⟨hj₁U, hm₁⟩ := by simpa using hj₁
    obtain ⟨hj₂U, hm₂⟩ := by simpa using hj₂
    have his : i < bipSide G := lt_of_lt_of_le hi (le_max_left _ _)
    have heq := hM.2.1 ⟨i, his⟩ ⟨j₁, lt_of_lt_of_le hj₁U (le_max_right _ _)⟩
      ⟨j₂, lt_of_lt_of_le hj₂U (le_max_right _ _)⟩ (mem_edgeSet.mpr hm₁) (mem_edgeSet.mpr hm₂)
    exact absurd (Fin.mk.inj heq) hne
  · intro x hx₁ hx₂
    rw [List.mem_range] at hi₁ hi₂
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx₁ hx₂
    obtain ⟨_, ⟨_, _, rfl⟩, rfl⟩ := hx₁
    obtain ⟨_, ⟨_, _, rfl⟩, heq⟩ := hx₂
    exact hne (List.getD_inj_of_nodup (nodup_indepPart G) 0 hi₁ hi₂ heq.symm)

private theorem nodup_bipEdges_map_snd (G : Graph) :
    ((bipEdges (indepPart G) (approxCover G) (bipMatch G)).map Prod.snd).Nodup := by
  have hM := (isMaxMatching_maximumMatching (bipMat G) (bipSide G)).1
  rw [bipEdges, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun i _ => ?_, List.nodup_range.imp_of_mem fun {i₁ i₂} hi₁ hi₂ hne => ?_⟩
  · rw [List.map_map]
    refine (List.nodup_range.filter _).map_on fun j₁ hj₁ j₂ hj₂ heq => ?_
    exact List.getD_inj_of_nodup (nodup_approxCover G) 0
      (List.mem_range.mp (List.mem_filter.mp hj₁).1)
      (List.mem_range.mp (List.mem_filter.mp hj₂).1) heq
  · intro x hx₁ hx₂
    rw [List.mem_range] at hi₁ hi₂
    simp only [List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx₁ hx₂
    obtain ⟨_, ⟨j₁, ⟨hj₁U, hm₁⟩, rfl⟩, rfl⟩ := hx₁
    obtain ⟨_, ⟨j₂, ⟨hj₂U, hm₂⟩, rfl⟩, heq⟩ := hx₂
    have hj : j₁ = j₂ := List.getD_inj_of_nodup (nodup_approxCover G) 0 hj₁U hj₂U heq.symm
    subst hj
    have hjs : j₁ < bipSide G := lt_of_lt_of_le hj₁U (le_max_right _ _)
    have hi := hM.2.2 ⟨i₁, lt_of_lt_of_le hi₁ (le_max_left _ _)⟩
      ⟨i₂, lt_of_lt_of_le hi₂ (le_max_left _ _)⟩ ⟨j₁, hjs⟩
      (mem_edgeSet.mpr hm₁) (mem_edgeSet.mpr hm₂)
    exact hne (Fin.mk.inj hi)

private theorem nodup_endpoints_bipEdges (G : Graph) :
    (endpoints (bipEdges (indepPart G) (approxCover G) (bipMatch G))).Nodup := by
  rw [(endpoints_perm_map_append _).nodup_iff, List.nodup_append]
  refine ⟨nodup_bipEdges_map_fst G, nodup_bipEdges_map_snd G, fun a ha b hb hab => ?_⟩
  subst hab
  obtain ⟨e₁, he₁, rfl⟩ := List.mem_map.mp ha
  obtain ⟨e₂, he₂, heq⟩ := List.mem_map.mp hb
  obtain ⟨i, hi, _, _, _, rfl⟩ := mem_bipEdges_iff.mp he₁
  obtain ⟨_, _, j, hj, _, rfl⟩ := mem_bipEdges_iff.mp he₂
  dsimp only at heq
  exact (mem_indepPart.mp (List.getD_mem 0 hi)).2 (heq ▸ List.getD_mem 0 hj)

private theorem length_bipEdges_eq_card (G : Graph) :
    (bipEdges (indepPart G) (approxCover G) (bipMatch G)).length =
      (edgeSet (bipSide G) (bipMatch G)).card := by
  have hM := (isMaxMatching_maximumMatching (bipMat G) (bipSide G)).1
  have hnd : (bipEdges (indepPart G) (approxCover G) (bipMatch G)).Nodup :=
    (nodup_bipEdges_map_fst G).of_map _
  rw [← List.toFinset_card_of_nodup hnd]
  symm
  refine Finset.card_bij
    (fun e _ => ((indepPart G).getD e.1.val 0, (approxCover G).getD e.2.val 0))
    (fun e he => ?_) (fun e₁ he₁ e₂ he₂ h => ?_) (fun e he => ?_)
  · obtain ⟨hiI, hjU, _⟩ := (adj_bipMatrix e.1.isLt e.2.isLt).mp (hM.1 e he)
    exact List.mem_toFinset.mpr (mem_bipEdges_iff.mpr ⟨e.1.val, hiI, e.2.val, hjU,
      mem_edgeSet.mp he, rfl⟩)
  · obtain ⟨hi₁, hj₁, _⟩ := (adj_bipMatrix e₁.1.isLt e₁.2.isLt).mp (hM.1 e₁ he₁)
    obtain ⟨hi₂, hj₂, _⟩ := (adj_bipMatrix e₂.1.isLt e₂.2.isLt).mp (hM.1 e₂ he₂)
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    exact Prod.ext (Fin.ext (List.getD_inj_of_nodup (nodup_indepPart G) 0 hi₁ hi₂ h1))
      (Fin.ext (List.getD_inj_of_nodup (nodup_approxCover G) 0 hj₁ hj₂ h2))
  · obtain ⟨i, hiI, j, hjU, hm, rfl⟩ := mem_bipEdges_iff.mp (List.mem_toFinset.mp he)
    exact ⟨(⟨i, lt_of_lt_of_le hiI (le_max_left _ _)⟩,
      ⟨j, lt_of_lt_of_le hjU (le_max_right _ _)⟩), mem_edgeSet.mpr hm, rfl⟩

private theorem length_findCrown_matching_eq_max (G : Graph) :
    (findCrown G).matching.length =
      max (greedyMatching (declaredEdges G)).length
        (edgeSet (bipSide G) (bipMatch G)).card := by
  rw [findCrown_matching_eq, ← length_bipEdges_eq_card G]
  split_ifs with h
  · exact (max_eq_right (of_decide_eq_true h).le).symm
  · exact (max_eq_left (not_lt.mp (of_decide_eq_false (Bool.eq_false_iff.mpr h)))).symm

private theorem indep_add_head_le_edgeSet_add_crown (G : Graph) :
    (indepPart G).length + (findCrown G).head.length ≤
      (edgeSet (bipSide G) (bipMatch G)).card + (findCrown G).crown.length ∧
      (findCrown G).head.length ≤ (edgeSet (bipSide G) (bipMatch G)).card := by
  obtain ⟨hmax, hstab, hno⟩ := bip_stable_and_matched G
  have hsize := size_layerCover_of_stable hmax.1 hstab hno
  simp only [Cslib.Algorithms.Lean.MaxFlow.VertexCover.size, layerCover] at hsize
  set Iidx : Finset (Fin (bipSide G)) :=
    Finset.univ.filter fun i => i.val < (indepPart G).length
  set Z := altLeft (BipartitePerfectMatching.graph (bipMat G) (bipSide G))
    (edgeSet (bipSide G) (bipMatch G)) (bipSide G)
  have hIcard : Iidx.card = (indepPart G).length := by
    rw [← Finset.card_range (indepPart G).length]
    exact Finset.card_bij (fun i _ => i.val)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun i hi => ⟨⟨i, lt_of_lt_of_le (Finset.mem_range.mp hi) (le_max_left _ _)⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hi⟩, rfl⟩)
  have hsub : Iidx \ (Iidx ∩ Z) ⊆ Finset.univ \ Z := fun i hi => by
    simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_univ, true_and] at hi ⊢
    exact fun hiZ => hi.2 ⟨hi.1, hiZ⟩
  have hle := Finset.card_le_card hsub
  have hpart : (Iidx \ (Iidx ∩ Z)).card + (Iidx ∩ Z).card = Iidx.card := by finset_card
  have hC : (findCrown G).crown.length = (Iidx ∩ Z).card := length_findCrown_crown_eq_card G
  have hH := length_findCrown_head_eq_card G
  omega

end Crown

/-- The crown vertices returned by `findCrown` are distinct. -/
theorem nodup_findCrown_crown (G : Graph) : (findCrown G).crown.Nodup := by
  rw [Crown.findCrown_crown_eq]
  exact (List.nodup_range.filter _).map_on fun _ hi _ hj h =>
    List.getD_inj_of_nodup (Crown.nodup_indepPart G) 0
      (List.mem_range.mp (List.mem_filter.mp hi).1)
      (List.mem_range.mp (List.mem_filter.mp hj).1) h

/-- The head vertices returned by `findCrown` are distinct. -/
theorem nodup_findCrown_head (G : Graph) : (findCrown G).head.Nodup := by
  rw [Crown.findCrown_head_eq]
  exact (nodup_approxCover G).filter _

/-- Every crown vertex returned by `findCrown` is a declared vertex of `G`. -/
theorem mem_vertices_of_mem_findCrown_crown {G : Graph} {v : ℕ}
    (hv : v ∈ (findCrown G).crown) : v ∈ G.vertices :=
  (Crown.mem_indepPart.mp (Crown.mem_indepPart_of_mem_crown hv)).1

/-- Every head vertex returned by `findCrown` is a declared vertex of `G`. -/
theorem mem_vertices_of_mem_findCrown_head {G : Graph} {v : ℕ}
    (hv : v ∈ (findCrown G).head) : v ∈ G.vertices :=
  mem_vertices_of_mem_approxCover (Crown.mem_findCrown_head_iff.mp hv).1

/-- **`findCrown` always produces a crown** of `G.induced`. -/
theorem isCrown_findCrown (G : Graph) :
    IsCrown G.induced
      ((findCrown G).crown.toFinset.subtype (· ∈ G.vertices))
      ((findCrown G).head.toFinset.subtype (· ∈ G.vertices)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro u hu v hv _ hadj
    have hu' := (Crown.mem_indepPart.mp (Crown.mem_indepPart_of_mem_crown
      (List.mem_toFinset.mp (Finset.mem_subtype.mp hu)))).2
    have hv' := (Crown.mem_indepPart.mp (Crown.mem_indepPart_of_mem_crown
      (List.mem_toFinset.mp (Finset.mem_subtype.mp hv)))).2
    exact (isCover_approxCover G u.val u.prop v.val v.prop hadj).elim hu' hv'
  · intro v
    simp only [Finset.mem_subtype, List.mem_toFinset, Crown.mem_findCrown_head_iff,
      Graph.induced_adj]
    refine ⟨fun ⟨_, c, hc, hcv⟩ => ⟨⟨c, mem_vertices_of_mem_findCrown_crown hc⟩, hc, hcv⟩,
      fun ⟨c, hc, hcv⟩ => ⟨?_, c.val, hc, hcv⟩⟩
    have hc' := (Crown.mem_indepPart.mp (Crown.mem_indepPart_of_mem_crown hc)).2
    exact (isCover_approxCover G c.val c.prop v.val v.prop hcv).resolve_left hc'
  · obtain ⟨hmax, hstab, hno⟩ := Crown.bip_stable_and_matched G
    have hmate : ∀ v : {v // v ∈ G.vertices}, v.val ∈ (findCrown G).head →
        ∃ (u : Fin (Crown.bipSide G)) (hj : (approxCover G).idxOf v.val < Crown.bipSide G),
          (u, ⟨(approxCover G).idxOf v.val, hj⟩) ∈
              BipartitePerfectMatching.edgeSet (Crown.bipSide G) (Crown.bipMatch G) ∧
            u.val < (Crown.indepPart G).length ∧
            (Crown.indepPart G).getD u.val 0 ∈ (findCrown G).crown ∧
            G.toSimpleGraph.Adj v.val ((Crown.indepPart G).getD u.val 0) := by
      intro v hv
      have hvU := (Crown.mem_findCrown_head_iff.mp hv).1
      have hjU := List.idxOf_lt_length_iff.mpr hvU
      have hget := List.getD_idxOf hvU 0
      have hjs : (approxCover G).idxOf v.val < Crown.bipSide G :=
        lt_of_lt_of_le hjU (le_max_right _ _)
      have hR := (Crown.mem_altRight_bip_iff G ⟨_, hjs⟩).mpr ⟨hjU, hget.symm ▸ hv⟩
      obtain ⟨u, huM, hualt⟩ :=
        (Cslib.Algorithms.Lean.MaxFlow.mem_altRight_iff_of_stable hmax.1 hstab hno).mp hR
      obtain ⟨huI, _, hadj⟩ := (Crown.adj_bipMatrix u.isLt hjs).mp (hmax.1.1 _ huM)
      exact ⟨u, hjs, huM, huI, Crown.mem_findCrown_crown_iff.mpr
        ⟨u.val, huI, (Crown.getD_bipReach_iff G u).mpr hualt, rfl⟩, hget ▸ hadj.symm⟩
    refine ⟨fun v => if hv : v.val ∈ (findCrown G).head then
        ⟨(Crown.indepPart G).getD (hmate v hv).choose.val 0,
          mem_vertices_of_mem_findCrown_crown (hmate v hv).choose_spec.choose_spec.2.2.1⟩
      else v, ?_, ?_, ?_⟩
    · intro v hv
      have hv' : v.val ∈ (findCrown G).head := List.mem_toFinset.mp (Finset.mem_subtype.mp hv)
      simpa [hv'] using (hmate v hv').choose_spec.choose_spec.2.2.1
    · intro v hv
      have hv' : v.val ∈ (findCrown G).head := List.mem_toFinset.mp (Finset.mem_subtype.mp hv)
      simpa [hv'] using (hmate v hv').choose_spec.choose_spec.2.2.2
    · intro v₁ hv₁ v₂ hv₂ heq
      have h₁ : v₁.val ∈ (findCrown G).head := List.mem_toFinset.mp (Finset.mem_subtype.mp hv₁)
      have h₂ : v₂.val ∈ (findCrown G).head := List.mem_toFinset.mp (Finset.mem_subtype.mp hv₂)
      simp only [h₁, h₂, ↓reduceDIte, Subtype.mk.injEq] at heq
      obtain ⟨_, hm₁, huI₁, _, _⟩ := (hmate v₁ h₁).choose_spec
      obtain ⟨_, hm₂, huI₂, _, _⟩ := (hmate v₂ h₂).choose_spec
      have hu : (hmate v₁ h₁).choose = (hmate v₂ h₂).choose :=
        Fin.ext (List.getD_inj_of_nodup (Crown.nodup_indepPart G) 0 huI₁ huI₂ heq)
      rw [← hu] at hm₂
      have hj := Fin.mk.inj (hmax.1.2.1 _ _ _ hm₁ hm₂)
      have hg₁ := List.getD_idxOf (Crown.mem_findCrown_head_iff.mp h₁).1 0
      have hg₂ := List.getD_idxOf (Crown.mem_findCrown_head_iff.mp h₂).1 0
      exact Subtype.ext (by rw [← hg₁, ← hg₂, hj])

/-- The matching returned by `findCrown` has pairwise distinct endpoints. -/
theorem nodup_endpoints_findCrown_matching (G : Graph) :
    (endpoints (findCrown G).matching).Nodup := by
  rw [Crown.findCrown_matching_eq]
  split_ifs
  · exact Crown.nodup_endpoints_bipEdges G
  · exact nodup_matchingCover (declaredEdges G)

/-- Every edge of the matching returned by `findCrown` joins two adjacent declared vertices. -/
theorem mem_findCrown_matching {G : Graph} {e : ℕ × ℕ} (he : e ∈ (findCrown G).matching) :
    e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ G.toSimpleGraph.Adj e.1 e.2 := by
  rw [Crown.findCrown_matching_eq] at he
  split_ifs at he
  · obtain ⟨i, hiI, j, hjU, hm, rfl⟩ := Crown.mem_bipEdges_iff.mp he
    have hM := (BipartitePerfectMatching.isMaxMatching_maximumMatching
      (Crown.bipMat G) (Crown.bipSide G)).1
    have his : i < Crown.bipSide G := lt_of_lt_of_le hiI (le_max_left _ _)
    have hjs : j < Crown.bipSide G := lt_of_lt_of_le hjU (le_max_right _ _)
    have ha := hM.1 (⟨i, his⟩, ⟨j, hjs⟩) (BipartitePerfectMatching.mem_edgeSet.mpr hm)
    exact ⟨(Crown.mem_indepPart.mp (List.getD_mem 0 hiI)).1,
      mem_vertices_of_mem_approxCover (List.getD_mem 0 hjU),
      ((Crown.adj_bipMatrix his hjs).mp ha).2.2⟩
  · obtain ⟨hd, hne⟩ := mem_greedyMatching he
    obtain ⟨hE, h1, h2⟩ := mem_declaredEdges.mp hd
    exact ⟨h1, h2, Graph.toSimpleGraph_adj.mpr ⟨hne, Or.inl hE⟩⟩

/-- The matching list returned by `findCrown` yields a disjoint `IsMatchingInto` of the same
cardinality in `G.induced`. -/
theorem exists_isMatchingInto_findCrown_matching (G : Graph) :
    ∃ (A B : Finset {v // v ∈ G.vertices}) (m : {v // v ∈ G.vertices} → {v // v ∈ G.vertices}),
      Disjoint A B ∧ IsMatchingInto G.induced A B m ∧
        A.card = (findCrown G).matching.length ∧
        ∀ a ∈ A, (a.val, (m a).val) ∈ (findCrown G).matching := by
  have hndL := nodup_endpoints_findCrown_matching G
  have hadjL : ∀ e ∈ (findCrown G).matching,
      e.1 ∈ G.vertices ∧ e.2 ∈ G.vertices ∧ G.toSimpleGraph.Adj e.1 e.2 :=
    fun _ => mem_findCrown_matching
  generalize (findCrown G).matching = L at hndL hadjL ⊢
  obtain ⟨hnd₁, hnd₂, hdisj⟩ :=
    List.nodup_append.mp ((endpoints_perm_map_append L).nodup_iff.mp hndL)
  let A := (L.map Prod.fst).toFinset.subtype (· ∈ G.vertices)
  let B := (L.map Prod.snd).toFinset.subtype (· ∈ G.vertices)
  have hex : ∀ a : {v // v ∈ G.vertices}, a ∈ A → ∃ b, (a.val, b) ∈ L := fun a ha => by
    obtain ⟨⟨_, b⟩, he, h⟩ := List.mem_map.mp (List.mem_toFinset.mp (Finset.mem_subtype.mp ha))
    exact ⟨b, h ▸ he⟩
  let m : {v // v ∈ G.vertices} → {v // v ∈ G.vertices} := fun a =>
    if ha : a ∈ A then ⟨(hex a ha).choose, (hadjL _ (hex a ha).choose_spec).2.1⟩ else a
  have hmem : ∀ a ∈ A, (a.val, (m a).val) ∈ L := fun a ha => by
    simp only [m, ha, ↓reduceDIte]
    exact (hex a ha).choose_spec
  refine ⟨A, B, m, Finset.disjoint_left.mpr fun v hvA hvB =>
      hdisj v.val (List.mem_toFinset.mp (Finset.mem_subtype.mp hvA))
        v.val (List.mem_toFinset.mp (Finset.mem_subtype.mp hvB)) rfl,
    ⟨fun a ha => Finset.mem_subtype.mpr (List.mem_toFinset.mpr
        (List.mem_map.mpr ⟨(a.val, (m a).val), hmem a ha, rfl⟩)),
      fun a ha => (hadjL _ (hmem a ha)).2.2,
      fun a₁ ha₁ a₂ ha₂ heq => ?_⟩, ?_, hmem⟩
  · obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem (hmem a₁ ha₁)
    obtain ⟨j, hj, hj_eq⟩ := List.getElem_of_mem (hmem a₂ ha₂)
    have hs : (L.map Prod.snd)[i]'(by simpa using hi) =
        (L.map Prod.snd)[j]'(by simpa using hj) := by
      simp only [List.getElem_map, hi_eq, hj_eq, congrArg Subtype.val heq]
    have hij : i = j := (hnd₂.getElem_inj_iff (hi := by simpa using hi)
      (hj := by simpa using hj)).mp hs
    subst hij
    exact Subtype.ext (Prod.mk.inj (hi_eq.symm.trans hj_eq)).1
  · rw [Finset.card_subtype, Finset.filter_eq_self.mpr fun _ hv => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
      exact (hadjL _ he).1, List.toFinset_card_of_nodup hnd₁, List.length_map]

/-- The head of the crown returned by `findCrown` is no larger than its witness matching. -/
theorem length_findCrown_head_le_matching (G : Graph) :
    (findCrown G).head.length ≤ (findCrown G).matching.length :=
  (Crown.indep_add_head_le_edgeSet_add_crown G).2.trans
    ((le_max_right _ _).trans_eq (Crown.length_findCrown_matching_eq_max G).symm)

/-- **Quantitative crown lemma for `findCrown`**: `|V| + |H| ≤ 3 |M| + |C|`. Whenever `3 k < |V|`,
either `k < |M|` (the returned matching has more than `k` edges) or `|H| < |C|` (the returned crown
is nonempty and strictly larger than its head). -/
theorem card_vertices_add_length_findCrown_head_le (G : Graph) :
    G.vertices.toFinset.card + (findCrown G).head.length ≤
      3 * (findCrown G).matching.length + (findCrown G).crown.length := by
  have h1 := (Crown.indep_add_head_le_edgeSet_add_crown G).1
  have h2 := Crown.length_indepPart_add_approxCover G
  have h3 : (approxCover G).length = 2 * (greedyMatching (declaredEdges G)).length :=
    length_endpoints _
  have h4 := Crown.length_findCrown_matching_eq_max G
  omega

/-! ### Correctness of iterated crown reduction and `crownKernel` -/

namespace Crown

private theorem mem_VertexCover_iff_vertexCoverNum_le {x : VertexCoverInstance} :
    x ∈ VertexCover ↔
      x.k ≤ x.graph.vertices.toFinset.card ∧ x.graph.induced.vertexCoverNum ≤ x.k := by
  classical
  constructor
  · rintro ⟨S, hS, hcard⟩
    refine ⟨?_, hS.vertexCoverNum_le.trans_eq (by rw [Set.encard_coe_eq_coe_finsetCard, hcard])⟩
    rw [← x.graph.card_vertexSubtype, ← hcard]
    exact Finset.card_le_univ S
  · rintro ⟨hk, hτ⟩
    have hcard : (x.k : ℕ∞) ≤ ENat.card {v // v ∈ x.graph.vertices} := by
      rw [ENat.card_eq_coe_fintype_card, x.graph.card_vertexSubtype]
      exact_mod_cast hk
    obtain ⟨s, hs, hcov⟩ := SimpleGraph.exists_of_le_vertexCoverNum x.k hτ hcard
    refine ⟨s.toFinset, by simpa using hcov, ?_⟩
    have hs' : (s.toFinset.card : ℕ∞) = x.k := by
      rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset, hs]
    exact_mod_cast hs'

private theorem vertexCoverNum_filter_eq (G : Graph) (C H : List ℕ) :
    (G.induced.induce
      (↑(C.toFinset.subtype (· ∈ G.vertices)) ∪
        ↑(H.toFinset.subtype (· ∈ G.vertices)) : Set {v // v ∈ G.vertices})ᶜ).vertexCoverNum =
      (⟨G.vertices.filter fun v => !decide (v ∈ C) && !decide (v ∈ H),
        G.edges⟩ : Graph).induced.vertexCoverNum := by
  refine SimpleGraph.vertexCoverNum_congr
    { toFun := fun v => ⟨v.val.val, by
        have hv := v.prop
        simp only [Set.mem_compl_iff, Set.mem_union, Finset.mem_coe, Finset.mem_subtype,
          List.mem_toFinset, not_or] at hv
        simp [v.val.prop, hv.1, hv.2]⟩
      invFun := fun v =>
        let hv := List.mem_filter.mp v.prop
        ⟨⟨v.val, hv.1⟩, by
          simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hv
          simp [hv.2.1, hv.2.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

private theorem vertexCoverNum_distinctVertices (G : Graph) :
    (⟨G.distinctVertices, G.edges⟩ : Graph).induced.vertexCoverNum =
      G.induced.vertexCoverNum :=
  SimpleGraph.vertexCoverNum_congr
    { toFun := fun v => ⟨v.val, Graph.mem_distinctVertices.mp v.prop⟩
      invFun := fun v => ⟨v.val, Graph.mem_distinctVertices.mpr v.prop⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }

private theorem mem_relabelGraph_edges {G : Graph} {vs : List ℕ} {i j : ℕ} :
    (i, j) ∈ (relabelGraph G vs).edges ↔
      i < j ∧ j < vs.length ∧ G.toSimpleGraph.Adj (vs.getD i 0) (vs.getD j 0) := by
  simp only [relabelGraph, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨j', hj', i', ⟨hi', hadj⟩, rfl, rfl⟩
    exact ⟨hi', hj', hadj⟩
  · rintro ⟨hij, hj, hadj⟩
    exact ⟨j, hj, i, ⟨hij, hadj⟩, rfl, rfl⟩

private theorem vertexCoverNum_relabelGraph (G : Graph) {vs : List ℕ} (hvs : vs.Nodup) :
    (relabelGraph G vs).induced.vertexCoverNum =
      (⟨vs, G.edges⟩ : Graph).induced.vertexCoverNum := by
  refine SimpleGraph.vertexCoverNum_congr
    { toFun := fun i => ⟨vs.getD i.val 0, List.getD_mem 0 (List.mem_range.mp i.prop)⟩
      invFun := fun v => ⟨vs.idxOf v.val, List.mem_range.mpr (List.idxOf_lt_length_iff.mpr v.prop)⟩
      left_inv := fun i => Subtype.ext (by
        have hi := List.mem_range.mp i.prop
        simp [List.getD_eq_getElem?_getD, hi, hvs.idxOf_getElem])
      right_inv := fun v => Subtype.ext (List.getD_idxOf v.prop 0)
      map_rel_iff' := fun {i j} => ?_ }
  have hi : i.val < vs.length := List.mem_range.mp i.prop
  have hj : j.val < vs.length := List.mem_range.mp j.prop
  change G.toSimpleGraph.Adj (vs.getD i.val 0) (vs.getD j.val 0) ↔
    (relabelGraph G vs).toSimpleGraph.Adj i.val j.val
  rw [Graph.toSimpleGraph_adj (G := relabelGraph G vs),
    mem_relabelGraph_edges, mem_relabelGraph_edges]
  constructor
  · intro hadj
    have hne : i.val ≠ j.val := fun h => hadj.ne (by rw [h])
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨hne, Or.inl ⟨hlt, hj, hadj⟩⟩
    · exact ⟨hne, Or.inr ⟨hgt, hi, hadj.symm⟩⟩
  · rintro ⟨_, ⟨_, _, hadj⟩ | ⟨_, _, hadj⟩⟩
    · exact hadj
    · exact hadj.symm

/-- Loop invariant for `reduce`: tracks sublist containment, target bound, equivalence with the
original vertex cover number, and termination progress. -/
private structure ReduceInv (x : VertexCoverInstance) (i : ℕ) (st : ReduceState) : Prop where
  sublist : st.verts.Sublist x.graph.distinctVertices
  k_le : st.k ≤ cap x
  equiv : (st.ok = true ∧ (⟨st.verts, x.graph.edges⟩ : Graph).induced.vertexCoverNum ≤ st.k) ↔
    x.graph.induced.vertexCoverNum ≤ cap x
  progress : st.ok = false ∨ st.verts.length ≤ 3 * st.k ∨
    st.verts.length + i ≤ x.graph.distinctVertices.length

private theorem reduceInv_init (x : VertexCoverInstance) :
    ReduceInv x 0 ⟨x.graph.distinctVertices, cap x, true⟩ where
  sublist := List.Sublist.refl _
  k_le := le_rfl
  equiv := by
    dsimp only
    rw [vertexCoverNum_distinctVertices]
    simp
  progress := Or.inr (Or.inr (by simp))

private theorem reduceInv_step (x : VertexCoverInstance) {i : ℕ} {st : ReduceState}
    (h : ReduceInv x i st) : ReduceInv x (i + 1) (reduceStep x.graph st) := by
  unfold reduceStep
  dsimp only
  split_ifs with hstop hrej
  · refine ⟨h.sublist, h.k_le, h.equiv, ?_⟩
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hstop
    exact hstop.elim Or.inl (Or.inr ∘ Or.inl)
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, not_le,
      Bool.not_eq_false] at hstop
    set H : Graph := ⟨st.verts, x.graph.edges⟩
    obtain ⟨A, B, m, hAB, hm, hA, -⟩ := exists_isMatchingInto_findCrown_matching H
    have hlt : st.k < A.card := hA ▸ of_decide_eq_true hrej
    have hnot : ¬ H.induced.vertexCoverNum ≤ st.k := fun hle => by
      have : (A.card : ℕ∞) ≤ st.k := (hm.card_le_vertexCoverNum hAB).trans hle
      exact not_lt.mpr (by exact_mod_cast this) hlt
    exact ⟨List.nil_sublist _, Nat.zero_le _,
      ⟨by simp, fun hx => absurd (h.equiv.mpr hx).2 hnot⟩, Or.inl rfl⟩
  · simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or, not_le,
      Bool.not_eq_false] at hstop
    have hMle : (findCrown ⟨st.verts, x.graph.edges⟩).matching.length ≤ st.k :=
      not_lt.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hrej))
    set H : Graph := ⟨st.verts, x.graph.edges⟩
    have hnd : st.verts.Nodup := h.sublist.nodup x.graph.nodup_distinctVertices
    have hHle : (findCrown H).head.length ≤ st.k :=
      (length_findCrown_head_le_matching H).trans hMle
    have hHcard : ((findCrown H).head.toFinset.subtype (· ∈ H.vertices)).card =
        (findCrown H).head.length := by
      rw [Finset.card_subtype, Finset.filter_eq_self.mpr fun _ hv =>
        mem_vertices_of_mem_findCrown_head (List.mem_toFinset.mp hv),
        List.toFinset_card_of_nodup (nodup_findCrown_head H)]
    have hrule := (isCrown_findCrown H).vertexCoverNum_le_iff (k := st.k)
    rw [hHcard, vertexCoverNum_filter_eq] at hrule
    have hCpos : 0 < (findCrown H).crown.length := by
      have hq := card_vertices_add_length_findCrown_head_le H
      have hV : H.vertices.toFinset.card = st.verts.length := List.toFinset_card_of_nodup hnd
      omega
    obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos hCpos)
    have hclt : (st.verts.filter fun v =>
        !decide (v ∈ (findCrown H).crown) && !decide (v ∈ (findCrown H).head)).length <
        st.verts.length :=
      List.length_filter_lt_length_iff_exists.mpr
        ⟨c, mem_vertices_of_mem_findCrown_crown hc, by simp [hc]⟩
    refine ⟨List.filter_sublist.trans h.sublist, (Nat.sub_le _ _).trans h.k_le, ?_, ?_⟩
    · rw [← h.equiv]
      exact ⟨fun ⟨_, hr⟩ => ⟨hstop.1, hrule.mpr ⟨hHle, hr⟩⟩,
        fun ⟨_, hH⟩ => ⟨rfl, (hrule.mp hH).2⟩⟩
    · rcases h.progress with hok | hle | hprog
      · exact absurd hok (by simp [hstop.1])
      · exact absurd hle (not_le.mpr hstop.2)
      · exact Or.inr (Or.inr (by dsimp only; omega))

private theorem reduceInv_reduce (x : VertexCoverInstance) :
    ReduceInv x x.graph.distinctVertices.length (reduce x) := by
  have aux : ∀ i, ReduceInv x i
      ((reduceStep x.graph)^[i] ⟨x.graph.distinctVertices, cap x, true⟩) := fun i =>
    Nat.rec (reduceInv_init x)
      (fun _ ih => Function.iterate_succ_apply' .. ▸ reduceInv_step x ih) i
  exact aux _

private theorem two_mul_length_relabelGraph_edges_le (G : Graph) (vs : List ℕ) :
    2 * (relabelGraph G vs).edges.length ≤ vs.length * (vs.length - 1) := by
  rw [← Finset.sum_range_id_mul_two vs.length, Nat.mul_comm _ 2,
    ← List.sum_map_range_eq_sum_range vs.length (fun i => i), List.map_id']
  refine Nat.mul_le_mul_left 2 ?_
  rw [relabelGraph, List.length_flatMap]
  have hle : ∀ l : List ℕ,
      (l.map fun j =>
        (((List.range j).filter fun i =>
          G.adjBool (vs.getD i 0) (vs.getD j 0)).map fun i => (i, j)).length).sum ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons j l ih =>
      rw [List.map_cons, List.sum_cons, List.sum_cons, List.length_map]
      exact Nat.add_le_add ((List.length_filter_le _ _).trans List.length_range.le) ih
  exact hle (List.range vs.length)

/-! ### Polynomial-time computability -/

open ComputableInPolyTime

private theorem getD_endpoints_pair (M : List (ℕ × ℕ)) {i : ℕ} (hi : i < M.length) :
    (endpoints M).getD (2 * i) 0 = M[i].1 ∧ (endpoints M).getD (2 * i + 1) 0 = M[i].2 := by
  induction M generalizing i with
  | nil => simp at hi
  | cons e M ih =>
    cases i with
    | zero => exact ⟨rfl, rfl⟩
    | succ i =>
      rw [show 2 * (i + 1) = 2 * i + 2 by omega]
      exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem eq_map_endpoints (M : List (ℕ × ℕ)) :
    M = ((List.range (endpoints M).length).filter fun i =>
          decide (2 * i + 1 < (endpoints M).length)).map fun i =>
        ((endpoints M).getD (2 * i) 0, (endpoints M).getD (2 * i + 1) 0) := by
  have hfilt : (List.range (endpoints M).length).filter
      (fun i => decide (2 * i + 1 < (endpoints M).length)) = List.range M.length := by
    rw [length_endpoints, show 2 * M.length = M.length + M.length by omega, List.range_add,
      List.filter_append, List.filter_eq_self.mpr, List.filter_eq_nil_iff.mpr, List.append_nil]
    · intro x hx
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hx
      simp only [decide_eq_true_eq]
      omega
    · intro i hi
      rw [List.mem_range] at hi
      simp only [decide_eq_true_eq]
      omega
  rw [hfilt]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  obtain ⟨h1, h2⟩ := getD_endpoints_pair M hi
  simp only [List.getElem_map, List.getElem_range, h1, h2]

@[local fun_prop]
private theorem computableInPolyTime_greedyDeclared :
    ComputableInPolyTime (fun G : Graph => greedyMatching (declaredEdges G))
      encGraph encEdgeList := by
  have heq : (fun G : Graph => greedyMatching (declaredEdges G)) = fun G =>
      ((List.range (approxCover G).length).filter fun i =>
        decide (2 * i + 1 < (approxCover G).length)).map fun i =>
          ((approxCover G).getD (2 * i) 0, (approxCover G).getD (2 * i + 1) 0) :=
    funext fun G => eq_map_endpoints (greedyMatching (declaredEdges G))
  rw [heq]
  polytime

@[local fun_prop]
private theorem computableInPolyTime_indepPart :
    ComputableInPolyTime indepPart encGraph (encList encNat) := by
  polytime [indepPart]

@[local fun_prop]
private theorem computableInPolyTime_bipSide :
    ComputableInPolyTime bipSide encGraph encUnary := by
  have heq : bipSide = fun G =>
      if decide ((indepPart G).length ≤ (approxCover G).length) then (approxCover G).length
      else (indepPart G).length := by
    funext G
    simp only [bipSide, max_def, decide_eq_true_eq]
  rw [heq]
  polytime

@[local fun_prop]
private theorem computableInPolyTime_bipMat :
    ComputableInPolyTime bipMat encGraph encBits := by
  have heq : bipMat = fun G =>
      (List.range (bipSide G)).flatMap fun i =>
        (List.range (bipSide G)).map fun j =>
          decide (i < (indepPart G).length) && decide (j < (approxCover G).length) &&
            G.adjBool ((indepPart G).getD i 0) ((approxCover G).getD j 0) := rfl
  rw [heq]
  exact (bits_encList_polyTime encBool).2.comp (by polytime)

@[local fun_prop]
private theorem computableInPolyTime_bipMatch :
    ComputableInPolyTime bipMatch encGraph BipartitePerfectMatching.encUnaryEdges := by
  have hpair : ComputableInPolyTime (fun G => (bipMat G, bipSide G))
      encGraph (encProd encBits encUnary) :=
    computableInPolyTime_bipMat.prod computableInPolyTime_bipSide
  have h := ComputableInPolyTime.comp
    BipartitePerfectMatching.computableInPolyTime_maximumMatching hpair
  have heq : bipMatch = (fun x : List Bool × ℕ =>
      BipartitePerfectMatching.maximumMatching x.1 x.2) ∘ (fun G => (bipMat G, bipSide G)) := rfl
  rw [heq]
  exact h

@[local fun_prop]
private theorem computableInPolyTime_bipReach :
    ComputableInPolyTime bipReach encGraph (encList encBool) := by
  refine (iterateWith_spec
    (par := id) (count := bipSide)
    (init := fun G => (List.range (bipSide G)).map fun u =>
      !((bipMatch G).any fun e => decide (e.1 = u)))
    (step := fun G r => reachStep (bipMat G) (bipSide G) (bipMatch G) r)
    id' computableInPolyTime_bipSide (by polytime)
    (by polytime [reachStep, BipartitePerfectMatching.adj])
    (fun G _ r => r.length = bipSide G)
    (fun _ => by simp)
    (fun _ _ _ _ _ => by simp [reachStep])
    (size := fun G => 3 * bipSide G)
    (by have _ := computableInPolyTime_bipSide.polyBounded; growth_poly)
    (fun G _ r _ hr => ?_)).1
  exact (length_encList_le encBool r (b := 1) fun b _ => by simp).trans (by omega)

@[local fun_prop]
private theorem computableInPolyTime_bipEdgesG :
    ComputableInPolyTime (fun G : Graph => bipEdges (indepPart G) (approxCover G) (bipMatch G))
      encGraph encEdgeList := by
  polytime [bipEdges]

@[local fun_prop]
private theorem computableInPolyTime_relabelGraph :
    ComputableInPolyTime (fun p : Graph × List ℕ => relabelGraph p.1 p.2)
      (encProd encGraph (encList encNat)) encGraph := by
  have _ : ComputableInPolyTime List.range encUnary (encList encNat) :=
    range.reencodeList unary_to_binary
  polytime [relabelGraph]

end Crown

attribute [local fun_prop]
  Crown.computableInPolyTime_greedyDeclared
  Crown.computableInPolyTime_indepPart
  Crown.computableInPolyTime_bipSide
  Crown.computableInPolyTime_bipMat
  Crown.computableInPolyTime_bipMatch
  Crown.computableInPolyTime_bipReach
  Crown.computableInPolyTime_bipEdgesG
  Crown.computableInPolyTime_relabelGraph
  Crown.encReduceState_verts_polyTime
  Crown.encReduceState_k_polyTime
  Crown.encReduceState_ok_polyTime
  Crown.encReduceState_mk_polyTime

/-- **`findCrown` is computable in polynomial time** on a multi-tape Turing machine. -/
@[fun_prop]
theorem computableInPolyTime_findCrown :
    ComputableInPolyTime findCrown encGraph Crown.encWitness := by
  have hC : ComputableInPolyTime (fun G => (findCrown G).crown) encGraph (encList encNat) := by
    simp_rw [Crown.findCrown_crown_eq]
    polytime
  have hH : ComputableInPolyTime (fun G => (findCrown G).head) encGraph (encList encNat) := by
    simp_rw [Crown.findCrown_head_eq]
    polytime
  have hM : ComputableInPolyTime (fun G => (findCrown G).matching) encGraph encEdgeList := by
    simp_rw [Crown.findCrown_matching_eq]
    have hlt : ComputableInPolyTime (fun G : Graph =>
        decide ((greedyMatching (declaredEdges G)).length <
          (Crown.bipEdges (Crown.indepPart G) (approxCover G) (Crown.bipMatch G)).length))
        encGraph encBool := by
      have h0 : ComputableInPolyTime (fun G : Graph => (greedyMatching (declaredEdges G)).length)
          encGraph encUnary := by fun_prop
      have h1 : ComputableInPolyTime (fun G : Graph =>
          (Crown.bipEdges (Crown.indepPart G) (approxCover G) (Crown.bipMatch G)).length)
          encGraph encUnary := by fun_prop
      exact ComputableInPolyTime.unary_lt' h0 h1
    exact ComputableInPolyTime.ite' hlt
      Crown.computableInPolyTime_bipEdgesG Crown.computableInPolyTime_greedyDeclared
  exact (by fun_prop : ComputableInPolyTime
    (fun G => Crown.Witness.mk (findCrown G).crown (findCrown G).head (findCrown G).matching)
    encGraph Crown.encWitness)

namespace Crown

open ComputableInPolyTime

@[local fun_prop]
private theorem computableInPolyTime_reduceStep :
    ComputableInPolyTime (fun p : Graph × ReduceState => reduceStep p.1 p.2)
      (encProd encGraph encReduceState) encReduceState := by
  polytime [reduceStep]

@[local fun_prop]
private theorem computableInPolyTime_reduce :
    ComputableInPolyTime reduce encVertexCoverInstance encReduceState := by
  let init : VertexCoverInstance → ReduceState := fun x =>
    ⟨x.graph.distinctVertices, cap x, true⟩
  have hinit : ComputableInPolyTime init encVertexCoverInstance encReduceState := by
    dsimp only [init]
    fun_prop
  refine (iterateWith_spec
    (par := fun x : VertexCoverInstance => x.graph)
    (count := fun x : VertexCoverInstance => x.graph.distinctVertices.length)
    (init := init) (step := reduceStep)
    (by fun_prop) (by fun_prop) hinit computableInPolyTime_reduceStep
    ReduceInv reduceInv_init (fun x _ _ _ h => reduceInv_step x h)
    (size := fun x => (encReduceState (init x)).length) hinit.polyBounded_length
    (fun x _ st _ h => ?_)).1
  have hv := length_encList_sublist encNat h.sublist
  have hk := h.k_le
  enc_len [encReduceState_apply, encReduceStateFields, init]

end Crown

attribute [local fun_prop] Crown.computableInPolyTime_reduce

/-! ### Main theorems for `crownKernel` -/

/-- **The crown kernel preserves membership in `VertexCover`.** -/
theorem crownKernel_mem_iff (x : VertexCoverInstance) :
    crownKernel x ∈ VertexCover ↔ x ∈ VertexCover := by
  unfold crownKernel
  dsimp only
  split_ifs with hcap hok hsmall
  · have hcap' : cap x = x.k := of_decide_eq_true hcap
    have hkn : x.k ≤ x.graph.vertices.toFinset.card := by
      have := cap_eq x; omega
    have hinv := Crown.reduceInv_reduce x
    have hnd : (Crown.reduce x).verts.Nodup := hinv.sublist.nodup x.graph.nodup_distinctVertices
    have hτ : (⟨(Crown.reduce x).verts, x.graph.edges⟩ : Graph).induced.vertexCoverNum ≤
        (Crown.reduce x).k := by
      refine (SimpleGraph.vertexCoverNum_le_card_sub_one).trans ?_
      rw [ENat.card_eq_coe_fintype_card, Graph.card_vertexSubtype,
        List.toFinset_card_of_nodup hnd]
      exact (tsub_le_self).trans (by exact_mod_cast of_decide_eq_true hsmall)
    refine iff_of_true ?_ (Crown.mem_VertexCover_iff_vertexCoverNum_le.mpr
      ⟨hkn, hcap' ▸ hinv.equiv.mp ⟨hok, hτ⟩⟩)
    exact mem_VertexCover_iff_exists_card_le.mpr ⟨by simp, ∅, by simp, by simp, by simp⟩
  · have hcap' : cap x = x.k := of_decide_eq_true hcap
    have hkn : x.k ≤ x.graph.vertices.toFinset.card := by
      have := cap_eq x; omega
    have hinv := Crown.reduceInv_reduce x
    have hnd : (Crown.reduce x).verts.Nodup := hinv.sublist.nodup x.graph.nodup_distinctVertices
    have hlt : (Crown.reduce x).k < (Crown.reduce x).verts.length :=
      not_le.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hsmall))
    rw [Crown.mem_VertexCover_iff_vertexCoverNum_le, Crown.mem_VertexCover_iff_vertexCoverNum_le,
      Crown.vertexCoverNum_relabelGraph x.graph hnd, ← hcap', ← hinv.equiv]
    simp only [Crown.relabelGraph, List.toFinset_range, Finset.card_range, hlt.le, hok, true_and,
      show cap x ≤ x.graph.vertices.toFinset.card by omega]
  · refine iff_of_false Buss.noInstance_notMem fun hx => hok ?_
    have hcap' : cap x = x.k := of_decide_eq_true hcap
    exact ((Crown.reduceInv_reduce x).equiv.mpr
      (hcap'.symm ▸ (Crown.mem_VertexCover_iff_vertexCoverNum_le.mp hx).2)).1
  · refine iff_of_false Buss.noInstance_notMem fun hx => hcap ?_
    exact decide_eq_true ((cap_eq x).trans
      (min_eq_right (Crown.mem_VertexCover_iff_vertexCoverNum_le.mp hx).1))

/-- The crown kernel has at most `3 k'` vertices, where `k'` is the output target. -/
theorem length_crownKernel_vertices_le_k (x : VertexCoverInstance) :
    (crownKernel x).graph.vertices.length ≤ 3 * (crownKernel x).k := by
  unfold crownKernel
  dsimp only
  split_ifs with _ hok _
  · simp
  · have hinv := Crown.reduceInv_reduce x
    simp only [Crown.relabelGraph, List.length_range]
    rcases hinv.progress with hf | hle | hprog
    · exact absurd hf (by simp [hok])
    · exact hle
    · omega
  · simp [Buss.noInstance]
  · simp [Buss.noInstance]

/-- **The crown kernel has at most `3 k` vertices**, where `k` is the input target. -/
theorem length_crownKernel_vertices_le (x : VertexCoverInstance) :
    (crownKernel x).graph.vertices.length ≤ 3 * x.k := by
  have hk := length_crownKernel_vertices_le_k x
  unfold crownKernel at hk ⊢
  dsimp only at hk ⊢
  split_ifs at hk ⊢ with _ _ _
  · simp
  · exact hk.trans (Nat.mul_le_mul_left 3
      ((Crown.reduceInv_reduce x).k_le.trans (cap_le_snd x)))
  · simp [Buss.noInstance]
  · simp [Buss.noInstance]

/-- The crown kernel lists at most `3 k (3 k - 1) / 2` edges. -/
theorem length_crownKernel_edges_le (x : VertexCoverInstance) :
    (crownKernel x).graph.edges.length ≤ 3 * x.k * (3 * x.k - 1) / 2 := by
  have hV := length_crownKernel_vertices_le x
  unfold crownKernel at hV ⊢
  dsimp only at hV ⊢
  split_ifs at hV ⊢ with _ _ _
  · simp
  · dsimp only at hV ⊢
    rw [show (Crown.relabelGraph x.graph (Crown.reduce x).verts).vertices =
      List.range (Crown.reduce x).verts.length from rfl, List.length_range] at hV
    have hE := Crown.two_mul_length_relabelGraph_edges_le x.graph (Crown.reduce x).verts
    have hmono : (Crown.reduce x).verts.length * ((Crown.reduce x).verts.length - 1) ≤
        3 * x.k * (3 * x.k - 1) := by gcongr
    omega
  · simp [Buss.noInstance]
  · simp [Buss.noInstance]

/-- The crown kernel has target at most `max k 1`. -/
theorem crownKernel_k_le (x : VertexCoverInstance) : (crownKernel x).k ≤ max x.k 1 := by
  unfold crownKernel
  dsimp only
  split_ifs
  · exact Nat.zero_le _
  · exact le_max_of_le_left ((Crown.reduceInv_reduce x).k_le.trans (cap_le_snd x))
  · exact le_max_right _ _
  · exact le_max_right _ _

private theorem length_encode_relabel_le (G : Graph) (vs : List ℕ) {k' k : ℕ}
    (hkpos : 1 ≤ k) (hkk : k' ≤ k) (hV : vs.length ≤ 3 * k) :
    (encVertexCoverInstance ⟨Crown.relabelGraph G vs, k'⟩).length ≤
      128 * (k + 1) ^ 2 * (Nat.log2 (k + 1) + 1) := by
  set b₀ := Nat.log2 (k + 1) + 1
  have hb₀ : 2 ≤ b₀ := Nat.succ_le_succ ((Nat.le_log2 (by omega)).mpr (by omega))
  have hnat : ∀ a ≤ 3 * k, (encNat a).length ≤ b₀ + 2 := fun a ha =>
    length_encNat_le_of_lt_two_pow <| by
      have hpow : k + 1 < 2 ^ b₀ := Nat.lt_log2_self
      rw [pow_add]
      omega
  have hvert : (encList encNat (List.range vs.length)).length ≤ vs.length * (2 * (b₀ + 2) + 1) :=
    (length_encList_le encNat _ (b := b₀ + 2) fun i hi =>
      hnat i ((List.mem_range.mp hi).le.trans hV)).trans_eq (by rw [List.length_range])
  have hedge : (encList (encProd encNat encNat) (Crown.relabelGraph G vs).edges).length ≤
      (Crown.relabelGraph G vs).edges.length * (2 * (3 * (b₀ + 2) + 1) + 1) :=
    length_encList_le _ _ (b := 3 * (b₀ + 2) + 1) fun e he => by
      obtain ⟨hij, hj, -⟩ := Crown.mem_relabelGraph_edges.mp he
      have _ := hnat e.1 (by omega)
      have _ := hnat e.2 (by omega)
      enc_len
  have hk' : (encNat k').length ≤ b₀ + 2 := hnat k' (by omega)
  have hlin : (encVertexCoverInstance ⟨Crown.relabelGraph G vs, k'⟩).length ≤
      2 * (2 * (vs.length * (2 * (b₀ + 2) + 1)) + 1 +
        (Crown.relabelGraph G vs).edges.length * (2 * (3 * (b₀ + 2) + 1) + 1)) + 1 + (b₀ + 2) := by
    have hv_eq : (Crown.relabelGraph G vs).vertices = List.range vs.length := rfl
    enc_len [encVertexCoverInstance_apply, encVertexCoverInstanceFields, encGraph_apply, hv_eq]
  have hE : 2 * (Crown.relabelGraph G vs).edges.length ≤ vs.length * vs.length :=
    (Crown.two_mul_length_relabelGraph_edges_le G vs).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  refine hlin.trans ?_
  clear hlin hvert hedge hk' hnat hkk k'
  generalize vs.length = m at hV hE ⊢
  generalize (Crown.relabelGraph G vs).edges.length = e at hE ⊢
  clear G vs
  clear_value b₀
  have h1 : 4 * m * (2 * b₀ + 5) ≤ 12 * k * (2 * b₀ + 5) := Nat.mul_le_mul_right _ (by omega)
  have h2 : 2 * e * (6 * b₀ + 15) ≤ 9 * (k * k) * (6 * b₀ + 15) :=
    Nat.mul_le_mul_right _ (hE.trans (by nlinarith))
  have h3 : 135 * (k * k) + 60 * k + 5 ≤ (68 * (k * k) + 30 * k + 3) * b₀ := by nlinarith
  have h4 : (122 * (k * k) + 54 * k + 4) * b₀ ≤ 128 * (k + 1) ^ 2 * b₀ :=
    Nat.mul_le_mul_right b₀ (by nlinarith)
  linarith

/-- **The crown kernel has encoded length at most `128 (k + 1) ^ 2 (Nat.log2 (k + 1) + 1)` bits**
under the edge-list encoding `encVertexCoverInstance`. -/
theorem length_encode_crownKernel_le (x : VertexCoverInstance) :
    (encVertexCoverInstance (crownKernel x)).length ≤
      128 * (x.k + 1) ^ 2 * (Nat.log2 (x.k + 1) + 1) := by
  have hbase : 4 ≤ 128 * (x.k + 1) ^ 2 * (Nat.log2 (x.k + 1) + 1) := by
    have hpos : 1 ≤ (x.k + 1) ^ 2 * (Nat.log2 (x.k + 1) + 1) :=
      Nat.mul_pos (pow_pos (Nat.succ_pos _) 2) (Nat.succ_pos _)
    rw [mul_assoc]
    omega
  have hV := length_crownKernel_vertices_le x
  unfold crownKernel at hV ⊢
  dsimp only at hV ⊢
  split_ifs at hV ⊢ with _ _ hsmall
  · exact (by decide : (encVertexCoverInstance ⟨⟨[], []⟩, 0⟩).length ≤ 4).trans hbase
  · have hV' : (Crown.reduce x).verts.length ≤ 3 * x.k := by
      simpa only [Crown.relabelGraph, List.length_range] using hV
    have hlt := not_le.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hsmall))
    exact length_encode_relabel_le _ _ (by omega)
      ((Crown.reduceInv_reduce x).k_le.trans (cap_le_snd x)) hV'
  all_goals exact (by decide : (encVertexCoverInstance Buss.noInstance).length ≤ 4).trans hbase

/-- **The crown kernel is computable in polynomial time** on a multi-tape Turing machine. -/
@[fun_prop]
theorem computableInPolyTime_crownKernel :
    ComputableInPolyTime crownKernel encVertexCoverInstance encVertexCoverInstance := by
  have _ : ComputableInPolyTime cap encVertexCoverInstance encNat :=
    ComputableInPolyTime.unary_to_binary.comp computableInPolyTime_cap
  polytime [crownKernel]

/-- **The crown kernel is a kernelization of `VertexCover`** parameterized by the target size `k`,
with encoded-size bound `128 (k + 1) ^ 2 (Nat.log2 (k + 1) + 1)` (and at most `3 k` vertices by
`length_crownKernel_vertices_le`). -/
theorem isKernelization_crownKernel :
    IsKernelization encVertexCoverInstance (fun x => x.k) VertexCover crownKernel
      fun k => 128 * (k + 1) ^ 2 * (Nat.log2 (k + 1) + 1) where
  polyTime := computableInPolyTime_crownKernel
  mem_iff := crownKernel_mem_iff
  length_le := length_encode_crownKernel_le
  parameter_le x := by
    have hk := crownKernel_k_le x
    have h1 : x.k + 1 ≤ (x.k + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h2 : (x.k + 1) ^ 2 ≤ (x.k + 1) ^ 2 * (Nat.log2 (x.k + 1) + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    rw [mul_assoc]
    omega

end Cslib.Complexity.VertexCover
