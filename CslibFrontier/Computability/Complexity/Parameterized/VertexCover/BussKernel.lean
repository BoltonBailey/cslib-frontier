/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.VertexCover
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.PolyTime

/-!
# Buss's kernel for vertex cover

Vertex cover, parameterized by the target size `k`, has a kernel with at most `k (k + 2)` vertices
[BussGoldsmith1993] [DowneyFellows1999] [FlumGrohe2006, Section 9.1]
[CyganEtAl2015, Section 2.2.1]. Degrees are counted among the distinct declared vertices
(`Cslib.Complexity.VertexCover.Buss.degree`), and `k` is capped at the number `n` of distinct
declared vertices (`Cslib.Complexity.VertexCover.cap`), which leaves the rules below unchanged.

1. A vertex of degree greater than `k` belongs to every cover of at most `k` vertices
   (`Cslib.Complexity.VertexCover.Buss.mem_of_isHigh`). If there are more than `k` such *high*
   vertices, there is no such cover; otherwise they are removed and the target is decreased by
   their number `h`.
2. Every remaining vertex has degree at most `k`, so a cover of at most `k` vertices leaves at most
   `k (k + 1)` remaining vertices with a remaining neighbour, the *active* vertices
   (`Cslib.Complexity.VertexCover.Buss.length_active_le`). With more active vertices there is no
   such cover.
3. Otherwise the kernel renames the `m` active vertices to `0, …, m - 1` and keeps the edges
   between them, so that its encoded length depends only on `k`, not on the vertex labels of the
   input. Since `VertexCover` asks for a cover of *exactly* the target size among the declared
   vertices (`Cslib.Complexity.mem_VertexCover_iff_exists_card_le`), isolated vertices are kept
   as padding: `min i (k - h)` of them, where `i` is the number of remaining isolated vertices.
   With this padding the kernel target `k - h` fits in the kernel exactly when `k ≤ n`.

The rejected instances, and those with `k > n`, are mapped to a fixed instance outside
`VertexCover` (`Cslib.Complexity.VertexCover.Buss.noInstance`). The output has encoded length at
most `40 (k + 1) ^ 6`: up to `k (k + 2)` vertices and `(k (k + 1)) ^ 2` listed edges, with labels
bounded crudely by their values. The kernel is computed in polynomial time from the encoded
instance, with degrees and the capped target in unary.

## Main definitions

* `Cslib.Complexity.VertexCover.bussKernel`: Buss's kernel.
* `Cslib.Complexity.VertexCover.Buss.high`, `Cslib.Complexity.VertexCover.Buss.active`: the high
  vertices and the remaining non-isolated vertices.

## Main results

* `Cslib.Complexity.VertexCover.Buss.mem_of_isHigh`: the high-degree rule.
* `Cslib.Complexity.VertexCover.bussKernel_mem_iff`: the kernel preserves membership.
* `Cslib.Complexity.VertexCover.length_bussKernel_vertices_le`,
  `Cslib.Complexity.VertexCover.length_encode_bussKernel_le`: at most `k (k + 2)` vertices and
  encoded length at most `40 (k + 1) ^ 6`.
* `Cslib.Complexity.VertexCover.computableInPolyTime_bussKernel`: the kernel is
  polynomial-time.
* `Cslib.Complexity.VertexCover.isKernelization_bussKernel`,
  `Cslib.Complexity.VertexCover_hasPolyKernel`: `VertexCover` has a polynomial kernel in the
  target size `k`.

## References

* [J. F. Buss, J. Goldsmith, *Nondeterminism within P*][BussGoldsmith1993]
* [R. G. Downey, M. R. Fellows, *Parameterized Complexity*][DowneyFellows1999]
* [J. Flum, M. Grohe, *Parameterized Complexity Theory*][FlumGrohe2006]
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*][CyganEtAl2015]
-/

@[expose] public section

namespace Cslib.Complexity

open Turing.MultiTapeTM

namespace VertexCover.Buss

/-- The number of distinct declared vertices of `G` adjacent to `v`. -/
def degree (G : Graph) (v : ℕ) : ℕ :=
  G.distinctVertices.countP (G.adjBool v)

/-- A declared vertex is *high* when its degree exceeds the capped target `cap x = min n k`. -/
def isHigh (x : VertexCoverInstance) (v : ℕ) : Bool :=
  decide (cap x < degree x.graph v)

/-- The distinct declared vertices of degree greater than `min n k`. -/
def high (x : VertexCoverInstance) : List ℕ :=
  x.graph.distinctVertices.filter (isHigh x)

/-- The distinct declared vertices of degree at most `min n k`. -/
def low (x : VertexCoverInstance) : List ℕ :=
  x.graph.distinctVertices.filter fun v => !isHigh x v

/-- Whether `v` has a neighbour among the low vertices. -/
def isActive (x : VertexCoverInstance) (v : ℕ) : Bool :=
  (low x).any (x.graph.adjBool v)

/-- The low vertices with a low neighbour: the non-isolated vertices once the high vertices are
removed. -/
def active (x : VertexCoverInstance) : List ℕ :=
  (low x).filter (isActive x)

/-- The target of the kernel: the capped target minus the number of high vertices. -/
def param (x : VertexCoverInstance) : ℕ :=
  cap x - (high x).length

/-- The number of vertices of the kernel: the active vertices, padded by isolated vertices up to
the number of low vertices but by no more than `param x`. -/
def numVertices (x : VertexCoverInstance) : ℕ :=
  min (low x).length ((active x).length + param x)

/-- The edges of the kernel: the active vertices are renamed to their positions in `active x`. -/
def edges (x : VertexCoverInstance) : List (ℕ × ℕ) :=
  (List.range (active x).length).flatMap fun i =>
    ((List.range (active x).length).filter fun j =>
      x.graph.adjBool ((active x).getD i 0) ((active x).getD j 0)).map fun j => (i, j)

/-- The graph of the kernel, on the vertices `0, …, numVertices x - 1`. -/
def graph (x : VertexCoverInstance) : Graph :=
  ⟨List.range (numVertices x), edges x⟩

/-- Whether the kernel is the reduced graph: the target is at most the number of distinct declared
vertices, there are at most `k` high vertices, and at most `k (k + 1)` active vertices. -/
def accept (x : VertexCoverInstance) : Bool :=
  decide (cap x = x.k) && decide ((high x).length ≤ cap x) &&
    decide ((active x).length ≤ cap x * (cap x + 1))

/-- A fixed instance outside `VertexCover`: one cover vertex in the empty graph. -/
def noInstance : VertexCoverInstance := ⟨⟨[], []⟩, 1⟩

/-! ### Correctness -/

theorem noInstance_notMem : noInstance ∉ VertexCover := by
  rw [noInstance, mem_VertexCover_iff_exists_card_le]
  simp

/-- The neighbours of `v` among the distinct declared vertices. -/
private def neighbors (G : Graph) (v : ℕ) : Finset ℕ :=
  (G.distinctVertices.filter (G.adjBool v)).toFinset

private theorem mem_neighbors {G : Graph} {u v : ℕ} :
    u ∈ neighbors G v ↔ u ∈ G.vertices ∧ G.toSimpleGraph.Adj v u := by
  simp [neighbors, Graph.mem_distinctVertices]

private theorem card_neighbors (G : Graph) (v : ℕ) : (neighbors G v).card = degree G v := by
  rw [neighbors, List.toFinset_filter, degree]
  exact (Graph.nodup_distinctVertices G).card_eq_countP

variable {x : VertexCoverInstance}

@[local simp]
private theorem mem_high {v : ℕ} : v ∈ high x ↔ v ∈ x.graph.vertices ∧ isHigh x v = true := by
  simp [high, Graph.mem_distinctVertices]

@[local simp]
private theorem mem_low {v : ℕ} : v ∈ low x ↔ v ∈ x.graph.vertices ∧ isHigh x v = false := by
  simp [low, Graph.mem_distinctVertices]

@[local simp]
private theorem mem_active {v : ℕ} :
    v ∈ active x ↔ v ∈ low x ∧ ∃ u ∈ low x, x.graph.toSimpleGraph.Adj v u := by
  simp [active, isActive]

private theorem mem_edges {i j : ℕ} : (i, j) ∈ edges x ↔ i < (active x).length ∧ j <
    (active x).length ∧
    x.graph.toSimpleGraph.Adj ((active x).getD i 0) ((active x).getD j 0) := by
  simp [edges, and_assoc]

private theorem nodup_high : (high x).Nodup := (Graph.nodup_distinctVertices _).filter _

private theorem nodup_active : (active x).Nodup :=
  ((Graph.nodup_distinctVertices _).filter _).filter _

/-- **The high-degree rule** [CyganEtAl2015, Section 2.2.1]: a vertex of degree greater than `k`
belongs to every vertex cover of at most `k` vertices. -/
theorem mem_of_isHigh {S : Finset ℕ}
    (hS : ∀ u ∈ x.graph.vertices, ∀ v ∈ x.graph.vertices,
      x.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S)
    (hcard : S.card ≤ x.k) {v : ℕ} (hv : v ∈ x.graph.vertices)
    (hhigh : isHigh x v = true) : v ∈ S := by
  by_contra hvS
  have hsub : neighbors x.graph v ⊆ S := fun u hu =>
    let ⟨hu, hadj⟩ := mem_neighbors.1 hu
    (hS v hv u hu hadj).resolve_left hvS
  have h₁ : degree x.graph v ≤ x.k :=
    card_neighbors x.graph v ▸ (Finset.card_le_card hsub).trans hcard
  have h₂ : degree x.graph v ≤ x.graph.vertices.toFinset.card :=
    List.countP_le_length.trans (Graph.length_distinctVertices _).le
  simp only [isHigh, decide_eq_true_eq, cap_eq] at hhigh
  omega

private theorem high_subset_of_cover {S : Finset ℕ}
    (hS : ∀ u ∈ x.graph.vertices, ∀ v ∈ x.graph.vertices,
      x.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S) (hcard : S.card ≤ x.k) :
    (high x).toFinset ⊆ S := fun _ hv =>
  let ⟨hv, hh⟩ := mem_high.1 (List.mem_toFinset.1 hv)
  mem_of_isHigh hS hcard hv hh

/-- **The low-degree bound** [CyganEtAl2015, Section 2.2.1]: if every vertex outside the high
vertices has degree at most `k`, a vertex cover of at most `k` vertices leaves at most `k (k + 1)`
non-isolated low vertices. -/
theorem length_active_le {S : Finset ℕ}
    (hS : ∀ u ∈ x.graph.vertices, ∀ v ∈ x.graph.vertices,
      x.graph.toSimpleGraph.Adj u v → u ∈ S ∨ v ∈ S)
    (hcard : S.card ≤ x.k) : (active x).length ≤ x.k * (x.k + 1) := by
  classical
  set T := S.filter fun v => isHigh x v = false
  have hT : T.card ≤ x.k := (Finset.card_filter_le _ _).trans hcard
  have hsub : (active x).toFinset ⊆ T ∪ T.biUnion (neighbors x.graph) := fun v hv => by
    simp only [List.mem_toFinset, mem_active, mem_low, T, Finset.mem_union, Finset.mem_filter,
      Finset.mem_biUnion, mem_neighbors] at hv ⊢
    obtain ⟨⟨hv, hvhigh⟩, u, ⟨hu, huhigh⟩, hadj⟩ := hv
    exact (hS v hv u hu hadj).imp (⟨·, hvhigh⟩) fun huS => ⟨u, ⟨huS, huhigh⟩, hv, hadj.symm⟩
  rw [← List.toFinset_card_of_nodup nodup_active]
  have hsum : ∑ u ∈ T, (neighbors x.graph u).card ≤ T.card * x.k :=
    Finset.sum_le_card_nsmul _ _ _ fun u hu => by
      have h := (Finset.mem_filter.1 hu).2
      simp only [isHigh, decide_eq_false_iff_not, not_lt, cap_eq, ← card_neighbors] at h
      omega
  nlinarith [Finset.card_le_card hsub, Finset.card_union_le T (T.biUnion (neighbors x.graph)),
    Finset.card_biUnion_le (s := T) (t := neighbors x.graph)]

/-- **Correctness of the reduction rules**: once the high vertices fit in the target, the reduced
graph has a cover of the reduced target exactly when the original graph has one of the original
target. -/
theorem graph_mem_iff (hk : cap x = x.k) (hh : (high x).length ≤ cap x) :
    (⟨graph x, param x⟩ : VertexCoverInstance) ∈ VertexCover ↔ x ∈ VertexCover := by
  classical
  have hm : (active x).length ≤ numVertices x :=
    le_min (List.length_filter_le _ _) (Nat.le_add_right _ _)
  have hn : (high x).length + (low x).length = x.graph.vertices.toFinset.card :=
    Graph.length_distinctVertices _ ▸ (List.length_eq_length_filter_add _).symm
  have hget {i} (hi : i < (active x).length) : (active x).getD i 0 ∈ active x := by
    simp [List.getD_eq_getElem?_getD, hi]
  rw [mem_VertexCover_iff_exists_card_le, mem_VertexCover_iff_exists_card_le]
  refine and_congr ?_ ⟨?_, ?_⟩
  · simp only [graph, List.toFinset_range, Finset.card_range, numVertices, param, hk,
      le_min_iff, Nat.le_add_left, and_true]
    omega
  · rintro ⟨S', -, hS', hcard'⟩
    refine ⟨(high x).toFinset ∪ (S'.filter (· < (active x).length)).image ((active x).getD · 0),
      fun v hv => ?_, fun u hu v hv hadj => ?_, ?_⟩
    · simp only [Finset.mem_union, List.mem_toFinset, mem_high, Finset.mem_image,
        Finset.mem_filter] at hv
      exact hv.elim And.left fun ⟨_, ⟨_, hi⟩, h⟩ => h ▸ (mem_low.1 (mem_active.1 (hget hi)).1).1
    · simp only [Finset.mem_union, List.mem_toFinset, mem_high, Finset.mem_image, Finset.mem_filter]
      by_cases huh : isHigh x u = true
      · exact Or.inl (Or.inl ⟨hu, huh⟩)
      by_cases hvh : isHigh x v = true
      · exact Or.inr (Or.inl ⟨hv, hvh⟩)
      have hidx {w w'} (hw : w ∈ x.graph.vertices) (hh : ¬ isHigh x w = true)
          (hw' : w' ∈ x.graph.vertices) (hh' : ¬ isHigh x w' = true)
          (h : x.graph.toSimpleGraph.Adj w w') :
          (active x).idxOf w < (active x).length ∧ (active x).getD ((active x).idxOf w) 0 = w := by
        have hwa : w ∈ active x := mem_active.2 ⟨by simp_all, w', by simp_all, h⟩
        exact ⟨List.idxOf_lt_length_iff.2 hwa, by simp [List.getD_eq_getElem?_getD, hwa]⟩
      obtain ⟨hi, hgi⟩ := hidx hu huh hv hvh hadj
      obtain ⟨hj, hgj⟩ := hidx hv hvh hu huh hadj.symm
      have hadj' : (graph x).toSimpleGraph.Adj ((active x).idxOf u) ((active x).idxOf v) := by
        simp only [graph, Graph.toSimpleGraph_adj, mem_edges, hgi, hgj]
        exact ⟨fun h => hadj.ne (by rw [← hgi, ← hgj, h]), Or.inl ⟨hi, hj, hadj⟩⟩
      exact (hS' _ (List.mem_range.2 (by omega)) _ (List.mem_range.2 (by omega)) hadj').imp
        (fun h => Or.inr ⟨_, ⟨h, hi⟩, hgi⟩) (fun h => Or.inr ⟨_, ⟨h, hj⟩, hgj⟩)
    · simp only [param, hk] at hcard'
      finset_card [List.toFinset_card_le (high x)]
  · rintro ⟨S, -, hS, hcard⟩
    refine ⟨(S.filter (· ∈ active x)).image (active x).idxOf, fun i hi => ?_,
      fun i _ j _ hadj => ?_, ?_⟩
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hi
      exact List.mem_range.2 ((List.idxOf_lt_length_iff.2 (Finset.mem_filter.1 hv).2).trans_le hm)
    · have hcov {u v} (h : (u, v) ∈ edges x) :
          u ∈ (S.filter (· ∈ active x)).image (active x).idxOf ∨
            v ∈ (S.filter (· ∈ active x)).image (active x).idxOf := by
        obtain ⟨hu, hv, hadj⟩ := mem_edges.1 h
        have hmem {w} (hw : w < (active x).length) (hwS : (active x).getD w 0 ∈ S) :
            w ∈ (S.filter (· ∈ active x)).image (active x).idxOf :=
          Finset.mem_image.2 ⟨_, Finset.mem_filter.2 ⟨hwS, hget hw⟩, by
            simp [List.getD_eq_getElem?_getD, hw, nodup_active.idxOf_getElem]⟩
        exact (hS _ (mem_low.1 (mem_active.1 (hget hu)).1).1 _
          (mem_low.1 (mem_active.1 (hget hv)).1).1 hadj).imp (hmem hu) (hmem hv)
      exact (Graph.toSimpleGraph_adj.1 hadj).2.elim hcov fun h => (hcov h).symm
    · have hsub := high_subset_of_cover hS hcard
      have hdisj : Disjoint (S.filter (· ∈ active x)) (high x).toFinset :=
        Finset.disjoint_left.2 fun _ _ _ => by simp_all
      simp only [param, hk]
      finset_card [List.toFinset_card_of_nodup nodup_high]

end VertexCover.Buss

open VertexCover.Buss in
/-- **Buss's kernel for vertex cover.** -/
def VertexCover.bussKernel (x : VertexCoverInstance) : VertexCoverInstance :=
  if accept x then ⟨graph x, param x⟩ else noInstance

namespace VertexCover.Buss

/-! ### Running time -/

open ComputableInPolyTime

/-- Computing a degree is polynomial-time, with the degree in unary. -/
@[fun_prop]
theorem computableInPolyTime_degree :
    ComputableInPolyTime (fun p : Graph × ℕ => degree p.1 p.2)
      (encProd encGraph encNat) encUnary := by
  fun_prop [degree]

/-- Testing for a high vertex is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isHigh :
    ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => isHigh p.1 p.2)
      (encProd encVertexCoverInstance encNat) encBool := by
  fun_prop [isHigh]

/-- Listing the high vertices is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_high :
    ComputableInPolyTime high encVertexCoverInstance (encList encNat) := by
  fun_prop [high]

/-- Listing the low vertices is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_low :
    ComputableInPolyTime low encVertexCoverInstance (encList encNat) := by
  fun_prop [low]

/-- Testing for an active vertex is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_isActive :
    ComputableInPolyTime (fun p : VertexCoverInstance × ℕ => isActive p.1 p.2)
      (encProd encVertexCoverInstance encNat) encBool := by
  fun_prop [isActive]

/-- Listing the active vertices is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_active :
    ComputableInPolyTime active encVertexCoverInstance (encList encNat) := by
  fun_prop [active]

/-- The kernel target is computed in unary in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_param :
    ComputableInPolyTime param encVertexCoverInstance encUnary := by
  fun_prop [param]

/-- The number of kernel vertices is computed in unary in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_numVertices :
    ComputableInPolyTime numVertices encVertexCoverInstance encUnary := by
  fun_prop [numVertices]

/-- The tests of the kernel are polynomial-time. The capped target `cap x` is computed in unary
and converted to binary to compare it with the binary target. -/
@[fun_prop]
theorem computableInPolyTime_accept :
    ComputableInPolyTime accept encVertexCoverInstance encBool := by
  have _ : ComputableInPolyTime cap encVertexCoverInstance encNat :=
    unary_to_binary.comp computableInPolyTime_cap
  polytime [accept]

/-- Listing the kernel edges is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_edges :
    ComputableInPolyTime edges encVertexCoverInstance
      (encList (encProd encNat encNat)) := by
  polytime [edges]

/-- Building the kernel graph is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_graph :
    ComputableInPolyTime graph encVertexCoverInstance encGraph := by
  have _ : ComputableInPolyTime List.range encUnary (encList encNat) :=
    range.reencodeList unary_to_binary
  polytime [graph]

end VertexCover.Buss

namespace VertexCover

open Buss

/-- **Buss's kernel preserves membership.** -/
theorem bussKernel_mem_iff (x : VertexCoverInstance) :
    bussKernel x ∈ VertexCover ↔ x ∈ VertexCover := by
  unfold bussKernel
  split_ifs with h
  · simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at h
    exact graph_mem_iff h.1.1 h.1.2
  · refine iff_of_false noInstance_notMem fun hx => h ?_
    obtain ⟨hk, S, -, hS, hcard⟩ := mem_VertexCover_iff_exists_card_le.1 hx
    have hcap : cap x = x.k := (cap_eq x).trans (min_eq_right hk)
    have hhigh : (high x).length ≤ S.card :=
      List.toFinset_card_of_nodup nodup_high ▸ Finset.card_le_card (high_subset_of_cover hS hcard)
    simp only [accept, hcap, Bool.and_eq_true, decide_eq_true_eq, true_and]
    exact ⟨hhigh.trans hcard, length_active_le hS hcard⟩

/-- Buss's kernel has at most `k (k + 2)` vertices. -/
theorem length_bussKernel_vertices_le (x : VertexCoverInstance) :
    (bussKernel x).graph.vertices.length ≤ x.k * (x.k + 2) := by
  unfold bussKernel
  split_ifs with h
  · simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at h
    have h₁ : param x ≤ x.k := h.1.1 ▸ Nat.sub_le _ _
    have h₂ : numVertices x ≤ (active x).length + param x := min_le_right _ _
    simp only [graph, List.length_range]
    nlinarith [h.1.1 ▸ h.2]
  · simp [noInstance]

/-- Buss's kernel lists at most `(k (k + 1)) ^ 2` edges. -/
theorem length_bussKernel_edges_le (x : VertexCoverInstance) :
    (bussKernel x).graph.edges.length ≤ (x.k * (x.k + 1)) * (x.k * (x.k + 1)) := by
  unfold bussKernel
  split_ifs with h
  · simp only [accept, Bool.and_eq_true, decide_eq_true_eq] at h
    have hlen : (edges x).length ≤ (active x).length * (active x).length := by
      rw [edges, List.length_flatMap]
      refine (List.sum_le_length_nsmul _ (active x).length fun n hn => ?_).trans_eq (by simp)
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hn
      exact (List.length_map _).trans_le ((List.length_filter_le _ _).trans List.length_range.le)
    have ha : (active x).length ≤ x.k * (x.k + 1) := h.1.1 ▸ h.2
    exact hlen.trans (by gcongr)
  · simp [noInstance]

/-- Buss's kernel has encoded length at most `40 (k + 1) ^ 6`. -/
theorem length_encode_bussKernel_le (x : VertexCoverInstance) :
    (encVertexCoverInstance (bussKernel x)).length ≤ 40 * (x.k + 1) ^ 6 := by
  have hV := length_bussKernel_vertices_le x
  have hE := length_bussKernel_edges_le x
  unfold bussKernel at hV hE ⊢
  split_ifs with h
  · set M := (x.k + 1) ^ 2 with hM
    simp only [h, ↓reduceIte, graph, List.length_range] at hV hE
    have hVM : numVertices x ≤ M := by nlinarith [hM]
    have hEM : (edges x).length ≤ M * M := hE.trans (by gcongr <;> nlinarith [hM])
    have hm : (active x).length ≤ numVertices x :=
      le_min (List.length_filter_le _ _) (Nat.le_add_right _ _)
    have hp : param x ≤ x.k := (Nat.sub_le _ _).trans (cap_le_snd x)
    have hvert : (encList encNat (List.range (numVertices x))).length ≤ M * (2 * M + 1) :=
      (length_encList_le encNat _ (b := M) fun i hi =>
        (length_encNat_le_self i).trans ((List.mem_range.1 hi).le.trans hVM)).trans
        (List.length_range ▸ Nat.mul_le_mul_right _ hVM)
    have hedge : (encList (encProd encNat encNat) (edges x)).length ≤
        M * M * (2 * (2 * M + 1 + M) + 1) := by
      refine (length_encList_le _ _ (b := 2 * M + 1 + M) fun e he => ?_).trans (by gcongr)
      obtain ⟨hi, hj, -⟩ := mem_edges.1 he
      have := length_encNat_le_self e.1
      have := length_encNat_le_self e.2
      enc_len
    have _ := length_encNat_le_self (param x)
    have hlin : (encVertexCoverInstance ⟨graph x, param x⟩).length ≤
        2 * (2 * (M * (2 * M + 1)) + 1 + M * M * (2 * (2 * M + 1 + M) + 1)) + 1 + x.k := by
      enc_len [encVertexCoverInstance_apply, encVertexCoverInstanceFields, encGraph_apply, graph]
    have hM6 : M * M * M = (x.k + 1) ^ 6 := hM ▸ by ring
    nlinarith [hM, Nat.le_mul_self M, Nat.le_mul_of_pos_right (M * M) (hM ▸ by positivity : 0 < M)]
  · have : (encVertexCoverInstance noInstance).length = 4 := by decide
    have : 1 ≤ (x.k + 1) ^ 6 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    omega

/-- **Buss's kernel is polynomial-time.** -/
@[fun_prop]
theorem computableInPolyTime_bussKernel :
    ComputableInPolyTime bussKernel encVertexCoverInstance encVertexCoverInstance := by
  fun_prop [bussKernel]

/-- Buss's kernel has target at most `k`, or `1`. -/
theorem bussKernel_snd_le (x : VertexCoverInstance) : (bussKernel x).k ≤ max x.k 1 := by
  unfold bussKernel
  split_ifs with h
  · exact le_max_of_le_left ((Nat.sub_le _ _).trans (cap_le_snd x))
  · exact le_max_right _ _

/-- **Buss's kernel** is a kernelization of `VertexCover` parameterized by the target `k`, with
size bound `40 (k + 1) ^ 6`. -/
theorem isKernelization_bussKernel :
    IsKernelization encVertexCoverInstance (fun x => x.k) VertexCover bussKernel
      fun k => 40 * (k + 1) ^ 6 where
  polyTime := computableInPolyTime_bussKernel
  mem_iff := bussKernel_mem_iff
  length_le := length_encode_bussKernel_le
  parameter_le x := by
    have h := bussKernel_snd_le x
    have : x.k + 1 ≤ (x.k + 1) ^ 6 := Nat.le_self_pow (by norm_num) _
    omega

end VertexCover

/-- **`VertexCover` has a polynomial kernel** in the target cover size `k` [BussGoldsmith1993]
[FlumGrohe2006, Section 9.1] [CyganEtAl2015, Section 2.2.1]: Buss's kernel has at most
`k (k + 2)` vertices and encoded length at most `40 (k + 1) ^ 6`. -/
theorem VertexCover_hasPolyKernel :
    HasPolyKernel encVertexCoverInstance (fun x => x.k) VertexCover :=
  ⟨VertexCover.bussKernel, fun k => 40 * (k + 1) ^ 6,
    polynomiallyBounded_iff_le.2 ⟨40, 6, fun _ => le_rfl⟩,
    VertexCover.isKernelization_bussKernel⟩

end Cslib.Complexity
