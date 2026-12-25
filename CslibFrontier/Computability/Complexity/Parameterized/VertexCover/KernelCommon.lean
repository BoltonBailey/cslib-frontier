/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Parameterized.VertexCover.BussKernel
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Blocks
import CslibFrontier.Foundations.Data.List.GetD
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.PolyTime

/-!
# Shared relabeling and kernel-encoding helpers for vertex cover

Shared dense induced-subgraph relabeling, encoded-length bounds, and `IsKernelization` packaging
for polynomial-time `VertexCover` kernelizations (`CrownKernel` and `NemhauserTrotter`).

## Main definitions

* `Cslib.Complexity.VertexCover.relabelGraph`: densely relabels the induced subgraph on `vs` to
  `0, …, vs.length - 1`, listing each undirected edge once as `(i, j)` with `i < j`.

## Main results

* `Cslib.Complexity.VertexCover.vertexCoverNum_relabelGraph`: dense relabeling preserves the
  vertex cover number of the induced subgraph on a duplicate-free vertex list.
* `Cslib.Complexity.VertexCover.two_mul_length_relabelGraph_edges_le`: edge-count bound
  `2 * |(relabelGraph G vs).edges| ≤ |vs| * (|vs| - 1)`.
* `Cslib.Complexity.VertexCover.computableInPolyTime_relabelGraph`: `relabelGraph` is computable in
  polynomial time.
* `Cslib.Complexity.VertexCover.length_encode_kernel_branch_le`,
  `Cslib.Complexity.VertexCover.length_encode_noInstance_le`,
  `Cslib.Complexity.VertexCover.isKernelization_of_encode_bound`: encoded-length bounds and
  `IsKernelization` packaging for `VertexCover` kernels.
-/

public section

namespace Cslib.Complexity.VertexCover

open Turing.MultiTapeTM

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

/-- Relabeling a duplicate-free vertex list `vs` to `0, …, vs.length - 1` preserves the vertex cover
number of the induced subgraph on `vs`. -/
theorem vertexCoverNum_relabelGraph (G : Graph) {vs : List ℕ} (hvs : vs.Nodup) :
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

/-- `relabelGraph G vs` lists at most `vs.length * (vs.length - 1) / 2` edges (written without
division). -/
theorem two_mul_length_relabelGraph_edges_le (G : Graph) (vs : List ℕ) :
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

open ComputableInPolyTime in
/-- Building the densely relabeled induced subgraph `relabelGraph` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_relabelGraph :
    ComputableInPolyTime (fun p : Graph × List ℕ => relabelGraph p.1 p.2)
      (encProd encGraph (encList encNat)) encGraph := by
  have _ : ComputableInPolyTime List.range encUnary (encList encNat) :=
    range.reencodeList unary_to_binary
  polytime [relabelGraph]

private theorem two_mul_length_encode_relabel_le (G : Graph) (vs : List ℕ) {k' k : ℕ}
    (hkpos : 1 ≤ k) (hkk : k' ≤ k) (hV : vs.length ≤ 3 * k) :
    2 * (encVertexCoverInstance ⟨relabelGraph G vs, k'⟩).length ≤
      (27 * vs.length ^ 2 + 36 * vs.length + 7) * (Nat.log2 (k + 1) + 1) := by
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
  have hedge : (encList (encProd encNat encNat) (relabelGraph G vs).edges).length ≤
      (relabelGraph G vs).edges.length * (2 * (3 * (b₀ + 2) + 1) + 1) :=
    length_encList_le _ _ (b := 3 * (b₀ + 2) + 1) fun e he => by
      obtain ⟨hij, hj, -⟩ := mem_relabelGraph_edges.mp he
      have _ := hnat e.1 (by omega)
      have _ := hnat e.2 (by omega)
      enc_len
  have hk' : (encNat k').length ≤ b₀ + 2 := hnat k' (by omega)
  have hlin : (encVertexCoverInstance ⟨relabelGraph G vs, k'⟩).length ≤
      2 * (2 * (vs.length * (2 * (b₀ + 2) + 1)) + 1 +
        (relabelGraph G vs).edges.length * (2 * (3 * (b₀ + 2) + 1) + 1)) + 1 + (b₀ + 2) := by
    have hv_eq : (relabelGraph G vs).vertices = List.range vs.length := rfl
    enc_len [encVertexCoverInstance_apply, encVertexCoverInstanceFields, encGraph_apply, hv_eq]
  have hE : 2 * (relabelGraph G vs).edges.length ≤ vs.length * vs.length :=
    (two_mul_length_relabelGraph_edges_le G vs).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ 1))
  have h2 : 2 * (relabelGraph G vs).edges.length * (6 * b₀ + 15) ≤
      vs.length * vs.length * (6 * b₀ + 15) := Nat.mul_le_mul_right _ hE
  generalize (encVertexCoverInstance ⟨relabelGraph G vs, k'⟩).length = L at hlin ⊢
  generalize vs.length = m at hlin h2 ⊢
  generalize (relabelGraph G vs).edges.length = e at hlin h2 ⊢
  clear_value b₀
  nlinarith

private theorem four_le_encode_bound {c k : ℕ} (hc : 4 ≤ c) :
    4 ≤ c * (k + 1) ^ 2 * (Nat.log2 (k + 1) + 1) := by
  have hpos : 1 ≤ (k + 1) ^ 2 * (Nat.log2 (k + 1) + 1) :=
    Nat.mul_pos (pow_pos (Nat.succ_pos _) 2) (Nat.succ_pos _)
  rw [mul_assoc]
  exact hc.trans (Nat.le_mul_of_pos_right c hpos)

/-- Encoded-length bound for the small-or-relabeled kernel output branch: `⟨⟨[], []⟩, 0⟩` when
`vs.length ≤ k'`, and `⟨relabelGraph G vs, k'⟩` otherwise. -/
theorem length_encode_kernel_branch_le (G : Graph) (vs : List ℕ) {k' k c : ℕ}
    (hkk : k' ≤ k) (hV : vs.length ≤ 3 * k)
    (hc : 27 * vs.length ^ 2 + 36 * vs.length + 7 ≤ 2 * c * (k + 1) ^ 2) (hc4 : 4 ≤ c) :
    (encVertexCoverInstance
      (if decide (vs.length ≤ k') then ⟨⟨[], []⟩, 0⟩ else ⟨relabelGraph G vs, k'⟩)).length ≤
      c * (k + 1) ^ 2 * (Nat.log2 (k + 1) + 1) := by
  split_ifs with hsmall
  · exact (by decide : (encVertexCoverInstance ⟨⟨[], []⟩, 0⟩).length ≤ 4).trans
      (four_le_encode_bound hc4)
  · have hlt := not_le.mp (of_decide_eq_false (Bool.eq_false_iff.mpr hsmall))
    have h2 := two_mul_length_encode_relabel_le G vs (by omega) hkk hV
    have hmul := Nat.mul_le_mul_right (Nat.log2 (k + 1) + 1) hc
    exact Nat.le_of_mul_le_mul_left ((h2.trans hmul).trans_eq (by ring)) (by decide)

/-- Encoded-length bound for the fixed `Buss.noInstance` rejection branch. -/
theorem length_encode_noInstance_le {c k : ℕ} (hc4 : 4 ≤ c) :
    (encVertexCoverInstance Buss.noInstance).length ≤
      c * (k + 1) ^ 2 * (Nat.log2 (k + 1) + 1) :=
  (by decide : (encVertexCoverInstance Buss.noInstance).length ≤ 4).trans
    (four_le_encode_bound hc4)

/-- Package a polynomial-time membership-preserving `VertexCover` kernel with target at most
`max k 1` and encoded length at most `c * (k + 1) ^ 2 * (Nat.log2 (k + 1) + 1)` (`1 ≤ c`) as an
`IsKernelization`. -/
theorem isKernelization_of_encode_bound {K : VertexCoverInstance → VertexCoverInstance}
    {c : ℕ} (hc : 1 ≤ c)
    (hpoly : ComputableInPolyTime K encVertexCoverInstance encVertexCoverInstance)
    (hmem : ∀ x, K x ∈ VertexCover ↔ x ∈ VertexCover)
    (hlen : ∀ x, (encVertexCoverInstance (K x)).length ≤
      c * (x.k + 1) ^ 2 * (Nat.log2 (x.k + 1) + 1))
    (hk : ∀ x, (K x).k ≤ max x.k 1) :
    IsKernelization encVertexCoverInstance (fun x => x.k) VertexCover K
      fun k => c * (k + 1) ^ 2 * (Nat.log2 (k + 1) + 1) where
  polyTime := hpoly
  mem_iff := hmem
  length_le := hlen
  parameter_le x := by
    have hkx := hk x
    have h1 : x.k + 1 ≤ (x.k + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
    have h2 : (x.k + 1) ^ 2 ≤ (x.k + 1) ^ 2 * (Nat.log2 (x.k + 1) + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have h3 : (x.k + 1) ^ 2 * (Nat.log2 (x.k + 1) + 1) ≤
        c * ((x.k + 1) ^ 2 * (Nat.log2 (x.k + 1) + 1)) := Nat.le_mul_of_pos_left _ hc
    rw [mul_assoc]
    omega

end Cslib.Complexity.VertexCover
