/-
Copyright (c) 2026 Alexey Cherepanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexey Cherepanov, Samuel Schlesinger
-/

module
-- upstream: candidate

import CslibFrontier.Computability.Complexity.Problems.ExactMatching
import Mathlib.Tactic.FinCases

/-!
# Client and non-vacuity tests for `ExactMatching`

Ordinary-`import` `module`-client checks covering:

* Concrete positive (`k = 1`) and negative (`k = 0`) witnesses on `K₂` with reversed `(1, 0)`,
  duplicate `(0, 1)`, self-loop `(0, 0)`, and off-graph `(2, 3)` red-edge entries.
* Concrete witnesses on bipartite `C₄` with opposite red edges `(0, 1)` and `(2, 3)`: `k = 2` and
  `k = 0` belong to `ExactMatching`, while `k = 1` does not (ruling out threshold relaxations).
* Empty red-edge recovery of Perfect Matching (`mem_ExactMatching_nil_zero`) on `K₂` and `K₁`, and
  `ExactMatching_mem_NP`.
-/

set_option linter.privateModule false

open Cslib.Complexity

namespace CslibFrontierTests.Computability.Complexity.Problems.ExactMatching

/-! ### 1. `K₂` with reversed, duplicate, self-loop, and off-graph red-edge entries -/

private def k2Graph : Graph :=
  { vertices := [0, 1], edges := [(0, 1)] }

private def k2RedEdges : List (ℕ × ℕ) :=
  [(1, 0), (0, 1), (0, 0), (2, 3)]

private theorem k2_isPerfectMatching_top : (⊤ : k2Graph.induced.Subgraph).IsPerfectMatching := by
  have v0_mem : 0 ∈ k2Graph.vertices := by decide
  have v1_mem : 1 ∈ k2Graph.vertices := by decide
  refine SimpleGraph.Subgraph.isPerfectMatching_iff.2 fun ⟨u, hu⟩ => ?_
  have hu01 : u = 0 ∨ u = 1 := by simpa [k2Graph] using hu
  rcases hu01 with rfl | rfl
  · refine ⟨⟨1, v1_mem⟩, ?_, fun ⟨w, hw⟩ hadj => Subtype.ext (?_ : w = 1)⟩
    · dsimp only
      rw [SimpleGraph.Subgraph.top_adj, Graph.induced_adj, Graph.toSimpleGraph_adj]
      change 0 ≠ 1 ∧ ((0, 1) ∈ k2Graph.edges ∨ (1, 0) ∈ k2Graph.edges)
      decide
    · have hne : 0 ≠ w := by
        simpa using Subtype.coe_ne_coe.2 ((⊤ : k2Graph.induced.Subgraph).adj_sub hadj).ne
      have hw01 : w = 0 ∨ w = 1 := by simpa [k2Graph] using hw
      omega
  · refine ⟨⟨0, v0_mem⟩, ?_, fun ⟨w, hw⟩ hadj => Subtype.ext (?_ : w = 0)⟩
    · dsimp only
      rw [SimpleGraph.Subgraph.top_adj, Graph.induced_adj, Graph.toSimpleGraph_adj]
      change 1 ≠ 0 ∧ ((1, 0) ∈ k2Graph.edges ∨ (0, 1) ∈ k2Graph.edges)
      decide
    · have hne : 1 ≠ w := by
        simpa using Subtype.coe_ne_coe.2 ((⊤ : k2Graph.induced.Subgraph).adj_sub hadj).ne
      have hw01 : w = 0 ∨ w = 1 := by simpa [k2Graph] using hw
      omega

private theorem k2_redCard_eq_one {k : ℕ} {M : k2Graph.induced.Subgraph}
    (hM : M.IsPerfectMatching) :
    Nat.card {e ∈ M.edgeSet | (⟨k2Graph, k2RedEdges, k⟩ : ExactMatchingInstance).IsRedEdge e} =
      1 := by
  let v₀ : {v // v ∈ k2Graph.vertices} := ⟨0, by decide⟩
  let v₁ : {v // v ∈ k2Graph.vertices} := ⟨1, by decide⟩
  have hv (u : {v // v ∈ k2Graph.vertices}) : u = v₀ ∨ u = v₁ := by
    rcases u with ⟨u, hu⟩
    have hu01 : u = 0 ∨ u = 1 := by simpa [k2Graph] using hu
    rcases hu01 with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  obtain ⟨w, hw, _⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.1 hM v₀
  have hw1 : w = v₁ := (hv w).resolve_left fun h => (M.adj_sub hw).ne (h ▸ rfl)
  have hadj01 : M.Adj v₀ v₁ := hw1 ▸ hw
  have hred01 : (⟨k2Graph, k2RedEdges, k⟩ : ExactMatchingInstance).IsRedEdge s(v₀, v₁) := by
    rw [ExactMatchingInstance.isRedEdge_mk]
    change (k2RedEdges.any fun r => decide (r = (0, 1)) || decide (r = (1, 0))) = true
    decide
  have hset :
      {e ∈ M.edgeSet | (⟨k2Graph, k2RedEdges, k⟩ : ExactMatchingInstance).IsRedEdge e} =
        ({s(v₀, v₁)} : Set (Sym2 {v // v ∈ k2Graph.vertices})) := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Set.mem_ofPred_eq, SimpleGraph.Subgraph.mem_edgeSet, Set.mem_singleton_iff]
      rcases hv a with rfl | rfl <;> rcases hv b with rfl | rfl
      · exact ⟨fun h => ((M.adj_sub h.1).ne rfl).elim, fun h => by
          rcases Sym2.eq_iff.1 h with ⟨_, h01⟩ | ⟨h01, _⟩ <;> cases Subtype.mk.inj h01⟩
      · exact ⟨fun _ => rfl, fun _ => ⟨hadj01, hred01⟩⟩
      · rw [Sym2.eq_swap]
        exact ⟨fun _ => rfl, fun _ => ⟨hadj01.symm, by rwa [Sym2.eq_swap]⟩⟩
      · exact ⟨fun h => ((M.adj_sub h.1).ne rfl).elim, fun h => by
          rcases Sym2.eq_iff.1 h with ⟨h10, _⟩ | ⟨_, h10⟩ <;> cases Subtype.mk.inj h10⟩
  rw [hset]
  exact Nat.card_unique

example :
    (⟨k2Graph, k2RedEdges, 1⟩ : ExactMatchingInstance) ∈ ExactMatching ∧
    (⟨k2Graph, k2RedEdges, 0⟩ : ExactMatchingInstance) ∉ ExactMatching := by
  refine ⟨⟨⊤, k2_isPerfectMatching_top, k2_redCard_eq_one k2_isPerfectMatching_top⟩, ?_⟩
  rintro ⟨M, hM, hcard⟩
  rw [k2_redCard_eq_one hM] at hcard
  exact Nat.one_ne_zero hcard

/-! ### 2. Bipartite `C₄` with opposite red edges (`k = 2, 0` positive; `k = 1` negative) -/

private def c4Graph : Graph where
  vertices := [0, 1, 2, 3]
  edges := [(0, 1), (1, 2), (2, 3), (3, 0)]

private abbrev c4Inst (k : ℕ) : ExactMatchingInstance where
  graph := c4Graph
  redEdges := [(0, 1), (2, 3)]
  k := k

private def matchingSubgraph (G : Graph) (f : ℕ → ℕ)
    (hmem : ∀ v ∈ G.vertices, f v ∈ G.vertices)
    (hinv : ∀ v ∈ G.vertices, f (f v) = v)
    (hadj : ∀ v (hv : v ∈ G.vertices), G.induced.Adj ⟨v, hv⟩ ⟨f v, hmem v hv⟩) :
    G.induced.Subgraph where
  verts := Set.univ
  Adj u w := w.val = f u.val
  adj_sub {u w} h := by
    have hweq : w = ⟨f u.val, hmem u.val u.property⟩ := Subtype.ext h
    rw [hweq]
    exact hadj u.val u.property
  edge_vert _ := trivial
  symm := ⟨fun {u w} h => by rw [h, hinv u.val u.property]⟩

private theorem matchingSubgraph_isPerfect (G : Graph) (f : ℕ → ℕ)
    (hmem : ∀ v ∈ G.vertices, f v ∈ G.vertices)
    (hinv : ∀ v ∈ G.vertices, f (f v) = v)
    (hadj : ∀ v (hv : v ∈ G.vertices), G.induced.Adj ⟨v, hv⟩ ⟨f v, hmem v hv⟩) :
    (matchingSubgraph G f hmem hinv hadj).IsPerfectMatching :=
  ⟨fun u _ => ⟨⟨f u.val, hmem u.val u.property⟩, rfl, fun _ hw => Subtype.ext hw⟩, fun _ => trivial⟩

private theorem c4_adj_of_pair (u v : ℕ) (hu : u ∈ c4Graph.vertices) (hv : v ∈ c4Graph.vertices)
    (h : u ≠ v ∧ ((u, v) ∈ c4Graph.edges ∨ (v, u) ∈ c4Graph.edges)) :
    c4Graph.induced.Adj ⟨u, hu⟩ ⟨v, hv⟩ :=
  (Graph.induced_adj.trans Graph.toSimpleGraph_adj).2 h

example : c4Inst 2 ∈ ExactMatching := by
  let f : ℕ → ℕ := fun v => match v with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | _ => 0
  have hmem : ∀ v ∈ c4Graph.vertices, f v ∈ c4Graph.vertices := by decide
  have hinv : ∀ v ∈ c4Graph.vertices, f (f v) = v := by decide
  have hadj : ∀ v (hv : v ∈ c4Graph.vertices),
      c4Graph.induced.Adj ⟨v, hv⟩ ⟨f v, hmem v hv⟩ := fun v hv =>
    c4_adj_of_pair v (f v) hv (hmem v hv) (by
      revert v hv
      decide)
  let M := matchingSubgraph c4Graph f hmem hinv hadj
  refine ⟨M, matchingSubgraph_isPerfect c4Graph f hmem hinv hadj, ?_⟩
  let e0 : {e ∈ M.edgeSet | (c4Inst 2).IsRedEdge e} :=
    ⟨s(⟨0, by decide⟩, ⟨1, by decide⟩), by simp [M, matchingSubgraph, f],
      show (c4Inst 2).isRedPair (0, 1) = true by decide⟩
  let e1 : {e ∈ M.edgeSet | (c4Inst 2).IsRedEdge e} :=
    ⟨s(⟨2, by decide⟩, ⟨3, by decide⟩), by simp [M, matchingSubgraph, f],
      show (c4Inst 2).isRedPair (2, 3) = true by decide⟩
  have hbij : Function.Bijective (fun i : Fin 2 => if i.val = 0 then e0 else e1) := by
    constructor
    · intro i j hij
      fin_cases i <;> fin_cases j <;> try rfl
      all_goals
        have hval := congrArg Subtype.val hij
        simp [e0, e1] at hval
    · rintro ⟨e, heM, -⟩
      induction e using Sym2.ind with
      | _ u w =>
        have hwu : w.val = f u.val := heM
        rcases u with ⟨u, hu⟩
        rcases w with ⟨w, hw⟩
        have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by simpa [c4Graph] using hu
        rcases hu' with rfl | rfl | rfl | rfl
        · refine ⟨0, Subtype.ext ?_⟩
          subst hwu
          rfl
        · refine ⟨0, Subtype.ext ?_⟩
          subst hwu
          exact Sym2.eq_swap
        · refine ⟨1, Subtype.ext ?_⟩
          subst hwu
          rfl
        · refine ⟨1, Subtype.ext ?_⟩
          subst hwu
          exact Sym2.eq_swap
  have hcard := Nat.card_congr (Equiv.ofBijective _ hbij)
  change Nat.card {e ∈ M.edgeSet | (c4Inst 2).IsRedEdge e} = 2
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hcard.symm

example : c4Inst 0 ∈ ExactMatching := by
  let f : ℕ → ℕ := fun v => match v with | 0 => 3 | 3 => 0 | 1 => 2 | 2 => 1 | _ => 0
  have hmem : ∀ v ∈ c4Graph.vertices, f v ∈ c4Graph.vertices := by decide
  have hinv : ∀ v ∈ c4Graph.vertices, f (f v) = v := by decide
  have hadj : ∀ v (hv : v ∈ c4Graph.vertices),
      c4Graph.induced.Adj ⟨v, hv⟩ ⟨f v, hmem v hv⟩ := fun v hv =>
    c4_adj_of_pair v (f v) hv (hmem v hv) (by
      revert v hv
      decide)
  let M := matchingSubgraph c4Graph f hmem hinv hadj
  refine ⟨M, matchingSubgraph_isPerfect c4Graph f hmem hinv hadj, ?_⟩
  have hemp : IsEmpty {e ∈ M.edgeSet | (c4Inst 0).IsRedEdge e} := by
    refine ⟨fun ⟨e, heM, hred⟩ => ?_⟩
    induction e using Sym2.ind with
    | _ u w =>
      have hwu : w.val = f u.val := heM
      rcases u with ⟨u, hu⟩
      rcases w with ⟨w, hw⟩
      have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by simpa [c4Graph] using hu
      rcases hu' with rfl | rfl | rfl | rfl
      all_goals
        subst hwu
        rw [ExactMatchingInstance.isRedEdge_mk] at hred
        dsimp only [f] at hred
        exact absurd hred (by decide)
  exact @Nat.card_of_isEmpty _ hemp

private theorem c4_neighbors_0 {w : ℕ} {hw : w ∈ c4Graph.vertices}
    (hadj : c4Graph.induced.Adj ⟨0, by decide⟩ ⟨w, hw⟩) : w = 1 ∨ w = 3 := by
  have hor := ((Graph.induced_adj.trans Graph.toSimpleGraph_adj).1 hadj).2
  simp only [c4Graph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hor
  omega

private theorem c4_neighbors_2 {w : ℕ} {hw : w ∈ c4Graph.vertices}
    (hadj : c4Graph.induced.Adj ⟨2, by decide⟩ ⟨w, hw⟩) : w = 1 ∨ w = 3 := by
  have hor := ((Graph.induced_adj.trans Graph.toSimpleGraph_adj).1 hadj).2
  simp only [c4Graph, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hor
  omega

private theorem c4_match_zero_one_card_ge_two {M : c4Graph.induced.Subgraph}
    (hM : M.IsPerfectMatching) (h01 : M.Adj ⟨0, by decide⟩ ⟨1, by decide⟩) :
    2 ≤ Nat.card {e ∈ M.edgeSet | (c4Inst 1).IsRedEdge e} := by
  obtain ⟨⟨w2, hw2⟩, h2w, -⟩ := hM.1 (hM.2 ⟨2, by decide⟩)
  rcases c4_neighbors_2 (M.adj_sub h2w) with rfl | rfl
  · obtain ⟨_, _, h1uniq⟩ := hM.1 (hM.2 ⟨1, by decide⟩)
    have h02 := (h1uniq ⟨0, by decide⟩ h01.symm).trans (h1uniq ⟨2, by decide⟩ h2w.symm).symm
    have : (0 : ℕ) = 2 := congrArg Subtype.val h02
    omega
  · let e0 : {e ∈ M.edgeSet | (c4Inst 1).IsRedEdge e} :=
      ⟨s(⟨0, by decide⟩, ⟨1, by decide⟩), M.mem_edgeSet.2 h01,
        show (c4Inst 1).isRedPair (0, 1) = true by decide⟩
    let e1 : {e ∈ M.edgeSet | (c4Inst 1).IsRedEdge e} :=
      ⟨s(⟨2, by decide⟩, ⟨3, by decide⟩), M.mem_edgeSet.2 h2w,
        show (c4Inst 1).isRedPair (2, 3) = true by decide⟩
    have hne : e0 ≠ e1 := fun h => by
      have hv := congrArg Subtype.val h
      simp [e0, e1] at hv
    have hinj : Function.Injective (fun b : Bool => if b then e0 else e1) := fun a b hab => by
      cases a <;> cases b <;>
        first | rfl | exact absurd hab hne | exact absurd hab.symm hne
    simpa only [Nat.card_eq_fintype_card, Fintype.card_bool] using
      Nat.card_le_card_of_injective _ hinj

private theorem c4_match_zero_three_card_zero {M : c4Graph.induced.Subgraph}
    (hM : M.IsPerfectMatching) (h03 : M.Adj ⟨0, by decide⟩ ⟨3, by decide⟩) :
    Nat.card {e ∈ M.edgeSet | (c4Inst 1).IsRedEdge e} = 0 := by
  have hno01 : ¬ M.Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := fun h01 => by
    obtain ⟨_, _, h0uniq⟩ := hM.1 (hM.2 ⟨0, by decide⟩)
    have h13 := (h0uniq ⟨1, by decide⟩ h01).trans (h0uniq ⟨3, by decide⟩ h03).symm
    have : (1 : ℕ) = 3 := congrArg Subtype.val h13
    omega
  have hno23 : ¬ M.Adj ⟨2, by decide⟩ ⟨3, by decide⟩ := fun h23 => by
    obtain ⟨_, _, h3uniq⟩ := hM.1 (hM.2 ⟨3, by decide⟩)
    have h20 := (h3uniq ⟨2, by decide⟩ h23.symm).trans (h3uniq ⟨0, by decide⟩ h03.symm).symm
    have : (2 : ℕ) = 0 := congrArg Subtype.val h20
    omega
  have hemp : IsEmpty {e ∈ M.edgeSet | (c4Inst 1).IsRedEdge e} := by
    refine ⟨fun ⟨e, heM, hred⟩ => ?_⟩
    induction e using Sym2.ind with
    | _ u w =>
      have hadj : M.Adj u w := M.mem_edgeSet.1 heM
      rcases u with ⟨u, hu⟩
      rcases w with ⟨w, hw⟩
      have hu' : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3 := by simpa [c4Graph] using hu
      have hw' : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 := by simpa [c4Graph] using hw
      rw [ExactMatchingInstance.isRedEdge_mk] at hred
      dsimp only at hred
      rcases hu' with rfl | rfl | rfl | rfl <;> rcases hw' with rfl | rfl | rfl | rfl
      all_goals
        first
          | exact hno01 hadj
          | exact hno01 hadj.symm
          | exact hno23 hadj
          | exact hno23 hadj.symm
          | exact absurd hred (by decide)
  exact @Nat.card_of_isEmpty _ hemp

example : c4Inst 1 ∉ ExactMatching := by
  rintro ⟨M, hM, hcard⟩
  have hcard1 : Nat.card {e ∈ M.edgeSet | (c4Inst 1).IsRedEdge e} = 1 := hcard
  obtain ⟨⟨w0, hw0⟩, h0w, -⟩ := hM.1 (hM.2 ⟨0, by decide⟩)
  rcases c4_neighbors_0 (M.adj_sub h0w) with rfl | rfl
  · have hge : 2 ≤ 1 := hcard1 ▸ c4_match_zero_one_card_ge_two hM h0w
    omega
  · exact absurd ((c4_match_zero_three_card_zero hM h0w).symm.trans hcard1) (by decide)

/-! ### 3. Empty red edges (`mem_ExactMatching_nil_zero`) and `NP` membership -/

example : (⟨k2Graph, [], 0⟩ : ExactMatchingInstance) ∈ ExactMatching :=
  (mem_ExactMatching_nil_zero k2Graph).2 ⟨⊤, k2_isPerfectMatching_top⟩

example : (⟨{ vertices := [0], edges := [] }, [], 0⟩ : ExactMatchingInstance) ∉ ExactMatching := by
  rw [mem_ExactMatching_nil_zero]
  rintro ⟨M, hM⟩
  obtain ⟨⟨w, hw⟩, h0w, -⟩ := hM.1 (hM.2 ⟨0, by decide⟩)
  have hne := (M.adj_sub h0w).ne
  have hw0 : w = 0 := by simpa using hw
  exact hne (Subtype.ext hw0.symm)

example (G : Graph) :
    ExactMatching ∈ NP encExactMatchingInstance ∧
    ((⟨G, [], 0⟩ : ExactMatchingInstance) ∈ ExactMatching ↔
      ∃ M : G.induced.Subgraph, M.IsPerfectMatching) :=
  ⟨ExactMatching_mem_NP, mem_ExactMatching_nil_zero G⟩

end CslibFrontierTests.Computability.Complexity.Problems.ExactMatching
