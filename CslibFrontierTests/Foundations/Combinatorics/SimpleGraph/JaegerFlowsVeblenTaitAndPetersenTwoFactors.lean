/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Algorithms.Lean.Matroid.JaegerFlowsVeblenTaitAndPetersenTwoFactors

/-!
# Tests and concrete witnesses for `JaegerFlowsVeblenTaitAndPetersenTwoFactors`

Verifies ordinary-`import` transparency, zero-`Real` and zero-`Complex` closure
(`assert_not_exists Real`, `assert_not_exists Complex`), and concrete non-vacuous witnesses across
all 11 public theorems (empty, `1`-vertex self-loop, parallel-edge, `2`-cut, `3`- and
`4`-edge-connected, disconnected, `K₄`, Petersen snark, and `2 r`-regular multigraphs).
-/

assert_not_exists Real
assert_not_exists Complex

set_option linter.privateModule false

namespace CslibFrontierTests.JaegerFlowsVeblenTaitAndPetersenTwoFactors

open scoped BigOperators
open Cslib.Combinatorics.SimpleGraph.JaegerFlowsAndTwoFactors

/-! ### 1. Client-side `@[expose]` definitional transparency checks and concrete witnesses -/

/-- Empty multigraph (`0` vertices, `0` edges). -/
def emptyMulti : FinLoopMultigraph 0 0 where
  tail e := e.elim0
  head e := e.elim0

/-- Single-vertex multigraph with two self-loops (`4`-regular). -/
def oneVertTwoLoops : FinLoopMultigraph 1 2 where
  tail _ := 0
  head _ := 0

/-- Single-vertex multigraph with one self-loop (`2`-regular). -/
def oneVertOneLoop : FinLoopMultigraph 1 1 where
  tail _ := 0
  head _ := 0

/-- Single bridge edge `K₂` (`0 → 1`). -/
def bridgeK2 : FinLoopMultigraph 2 1 where
  tail _ := 0
  head _ := 1

/-- Parallel digon on `2` vertices (`2` parallel edges). -/
def digonMulti : FinLoopMultigraph 2 2 where
  tail _ := 0
  head _ := 1

/-- Four parallel edges on `2` vertices (`4`-edge-connected and `4`-regular). -/
def quadDigonMulti : FinLoopMultigraph 2 4 where
  tail _ := 0
  head _ := 1

/-- Triangle `C₃` (`0 → 1 → 2 → 0`). -/
def triangleMulti : FinLoopMultigraph 3 3 where
  tail
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
  head
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0

/-- Doubled triangle (`3` vertices, `6` edges, `4`-edge-connected and `4`-regular). -/
def doubleTriangleMulti : FinLoopMultigraph 3 6 where
  tail
    | ⟨0, _⟩ | ⟨3, _⟩ => 0
    | ⟨1, _⟩ | ⟨4, _⟩ => 1
    | ⟨2, _⟩ | ⟨5, _⟩ => 2
  head
    | ⟨0, _⟩ | ⟨3, _⟩ => 1
    | ⟨1, _⟩ | ⟨4, _⟩ => 2
    | ⟨2, _⟩ | ⟨5, _⟩ => 0

/-- Complete graph `K₄` (`4` vertices, `6` edges, loopless cubic `3`-edge-connected). -/
def k4Multi : FinLoopMultigraph 4 6 where
  tail
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => 0
    | ⟨3, _⟩ | ⟨4, _⟩ => 1
    | ⟨5, _⟩ => 2
  head
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ | ⟨3, _⟩ => 2
    | ⟨2, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => 3

/-- Disconnected bridgeless multigraph: two disjoint triangles (`6` vertices, `6` edges). -/
def twoTrianglesMulti : FinLoopMultigraph 6 6 where
  tail
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
    | ⟨4, _⟩ => 4
    | ⟨5, _⟩ => 5
  head
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 0
    | ⟨3, _⟩ => 4
    | ⟨4, _⟩ => 5
    | ⟨5, _⟩ => 3

/-- Disconnected `4`-regular multigraph with parallel edges and loops (`3` vertices, `6` edges). -/
def disconnFourRegMulti : FinLoopMultigraph 3 6 where
  tail
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => 0
    | ⟨4, _⟩ | ⟨5, _⟩ => 2
  head
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => 1
    | ⟨4, _⟩ | ⟨5, _⟩ => 2

/-- Bridgeless multigraph with a `2`-edge cut (cycle `C₄`: `0 → 1 → 2 → 3 → 0`). -/
def cycle4Multi : FinLoopMultigraph 4 4 where
  tail
    | ⟨0, _⟩ => 0
    | ⟨1, _⟩ => 1
    | ⟨2, _⟩ => 2
    | ⟨3, _⟩ => 3
  head
    | ⟨0, _⟩ => 1
    | ⟨1, _⟩ => 2
    | ⟨2, _⟩ => 3
    | ⟨3, _⟩ => 0

/-- Definitional `@[expose]` check for `IsLooplessMulti`. -/
example : IsLooplessMulti bridgeK2 ↔ ∀ e : Fin 1, bridgeK2.tail e ≠ bridgeK2.head e := Iff.rfl

/-- Definitional `@[expose]` check for `IsMultiForest`. -/
example : IsMultiForest triangleMulti {0, 1} ↔
    ({0, 1} : Finset (Fin 3)).card + multiCompCount triangleMulti {0, 1} = 3 := Iff.rfl

/-- Definitional `@[expose]` check for `IsMultiKFactor`. -/
example : IsMultiKFactor triangleMulti 2 Finset.univ ↔
    ∀ v : Fin 3,
      (Finset.univ.filter fun e => triangleMulti.tail e = v).card +
        (Finset.univ.filter fun e => triangleMulti.head e = v).card = 2 := Iff.rfl

/-! ### 2. `ofSimpleGraphMulti_loopless_and_card` & `isMultiForest_iff_acyclic` witnesses -/

/-- `ofSimpleGraphMulti` on `⊤ : SimpleGraph (Fin 3)` (`K₃`) is loopless with `3` edges. -/
theorem witness_ofSimpleGraphMulti_K3 :
    IsLooplessMulti (ofSimpleGraphMulti (⊤ : SimpleGraph (Fin 3))) ∧
      (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 ∧
      ∃ e : Fin (simpleGraphCanonEdges (⊤ : SimpleGraph (Fin 3))).length,
        ((ofSimpleGraphMulti (⊤ : SimpleGraph (Fin 3))).tail e = 0 ∧
          (ofSimpleGraphMulti (⊤ : SimpleGraph (Fin 3))).head e = 2) ∨
        ((ofSimpleGraphMulti (⊤ : SimpleGraph (Fin 3))).tail e = 2 ∧
          (ofSimpleGraphMulti (⊤ : SimpleGraph (Fin 3))).head e = 0) := by
  have h := ofSimpleGraphMulti_loopless_and_card (⊤ : SimpleGraph (Fin 3))
  have hlen : (simpleGraphCanonEdges (⊤ : SimpleGraph (Fin 3))).length = 3 := by decide
  have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  exact ⟨h.left, h.right.left.symm.trans hlen, (h.right.right 0 2).mp hadj⟩

/-- `ofSimpleGraphMulti` on `⊥ : SimpleGraph (Fin 2)` has `0` edges. -/
theorem witness_ofSimpleGraphMulti_empty :
    (⊥ : SimpleGraph (Fin 2)).edgeFinset.card = 0 := by
  have h := (ofSimpleGraphMulti_loopless_and_card (⊥ : SimpleGraph (Fin 2))).right.left
  have hlen : (simpleGraphCanonEdges (⊥ : SimpleGraph (Fin 2))).length = 0 := by decide
  convert h.symm.trans hlen

/-- Forest acyclicity distinguishes spanning trees from cycles, self-loops, and parallel pairs. -/
theorem witness_isMultiForest_boundaries :
    IsMultiForest triangleMulti {0, 1} ∧
      ¬ IsMultiForest triangleMulti Finset.univ ∧
      ¬ IsMultiForest oneVertOneLoop Finset.univ ∧
      ¬ IsMultiForest digonMulti Finset.univ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isMultiForest_iff_acyclic]; decide
  · rw [isMultiForest_iff_acyclic]; decide
  · rw [isMultiForest_iff_acyclic]; decide
  · rw [isMultiForest_iff_acyclic]; decide

/-! ### 3. Nash-Williams–Tutte tree packing & `2 k`-edge-connected witnesses -/

/-- `n = 1` boundary witness: `oneVertOneLoop` packs `2` empty disjoint spanning trees. -/
theorem witness_tree_packing_oneVert :
    HasDisjointSpanningTrees oneVertOneLoop 2 := by
  rw [nash_williams_tutte_tree_packing_iff (by omega) oneVertOneLoop 2]
  intro P hP
  have hle1 : P.card ≤ 1 := by
    by_contra hgt
    rcases Finset.one_lt_card.mp (by omega : 1 < P.card) with ⟨B₁, hB₁, B₂, hB₂, hne⟩
    rcases hP.left B₁ hB₁ with ⟨v₁, hv₁⟩
    rcases hP.left B₂ hB₂ with ⟨v₂, hv₂⟩
    have hvEq : v₁ = v₂ := Subsingleton.elim v₁ v₂
    exact Finset.disjoint_left.mp (hP.right.left B₁ hB₁ B₂ hB₂ hne) hv₁ (hvEq ▸ hv₂)
  have hz : P.card - 1 = 0 := by omega
  rw [hz, Nat.mul_zero]
  exact Nat.zero_le _

/-- `K₄` packs `2` disjoint spanning trees (`{0, 3, 5}` and `{1, 2, 4}`), but NOT `3`. -/
theorem witness_tree_packing_k4 :
    HasDisjointSpanningTrees k4Multi 2 ∧ ¬ HasDisjointSpanningTrees k4Multi 3 := by
  refine ⟨?_, ?_⟩
  · let T : Fin 2 → Finset (Fin 6)
      | ⟨0, _⟩ => {0, 3, 5}
      | ⟨1, _⟩ => {1, 2, 4}
    refine ⟨T, ?_, ?_⟩
    · intro i; fin_cases i <;> decide
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · decide
      · decide
      · exact absurd rfl hij
  · rw [nash_williams_tutte_tree_packing_iff (by omega) k4Multi 3]
    intro h
    let P : Finset (Finset (Fin 4)) := {{0}, {1}, {2}, {3}}
    have hP : IsFinVertPartition 4 P := by
      refine ⟨?_, ?_, ?_⟩
      · intro B hB
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hB
        rcases hB with rfl | rfl | rfl | rfl <;> exact Finset.singleton_nonempty _
      · intro B₁ h1 B₂ h2 hne
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h1 with rfl | rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl hne | decide
      · intro v
        fin_cases v
        · exact ⟨{0}, by decide, by decide⟩
        · exact ⟨{1}, by decide, by decide⟩
        · exact ⟨{2}, by decide, by decide⟩
        · exact ⟨{3}, by decide, by decide⟩
    have hle := h P hP
    have h9 : 3 * (P.card - 1) = 9 := by decide
    have h6 : crossMultiEdgeCount k4Multi P = 6 := by decide
    omega

/-- Disconnected `twoTrianglesMulti` fails to pack `1` spanning tree via the component partition. -/
theorem witness_tree_packing_disconnected :
    ¬ HasDisjointSpanningTrees twoTrianglesMulti 1 := by
  rw [nash_williams_tutte_tree_packing_iff (by omega) twoTrianglesMulti 1]
  intro h
  let P : Finset (Finset (Fin 6)) := {{0, 1, 2}, {3, 4, 5}}
  have hP : IsFinVertPartition 6 P := by
    refine ⟨?_, ?_, ?_⟩
    · intro B hB
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hB
      rcases hB with rfl | rfl
      · exact ⟨0, by decide⟩
      · exact ⟨3, by decide⟩
    · intro B₁ h1 B₂ h2 hne
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
        first | exact absurd rfl hne | decide
    · intro v
      fin_cases v
      · exact ⟨{0, 1, 2}, by decide, by decide⟩
      · exact ⟨{0, 1, 2}, by decide, by decide⟩
      · exact ⟨{0, 1, 2}, by decide, by decide⟩
      · exact ⟨{3, 4, 5}, by decide, by decide⟩
      · exact ⟨{3, 4, 5}, by decide, by decide⟩
      · exact ⟨{3, 4, 5}, by decide, by decide⟩
  have hle := h P hP
  have h1 : 1 * (P.card - 1) = 1 := by decide
  have h0 : crossMultiEdgeCount twoTrianglesMulti P = 0 := by decide
  omega

/-- `4`-edge-connected `doubleTriangleMulti` packs `2` disjoint spanning trees via
`spanning_trees_of_two_mul_edgeConn`. -/
theorem witness_spanning_trees_of_4_edgeConn :
    HasDisjointSpanningTrees doubleTriangleMulti 2 :=
  spanning_trees_of_two_mul_edgeConn (by omega) doubleTriangleMulti (by decide)

/-! ### 4. Orientation flip, bridge obstruction, Veblen `2`-flows, & Jaeger `4`- and `8`-flows -/

/-- Orientation flip preserves flows on `triangleMulti`, while `bridgeK2` has no group flow. -/
theorem witness_flip_and_bridge :
    HasNowhereZeroIntFlow (flipEdgeOrient triangleMulti {0}) 2 ∧
      ¬ HasNowhereZeroGroupFlow bridgeK2 (ZMod 5) := by
  refine ⟨?_, ?_⟩
  · rw [(nowhereZeroFlow_flip_and_not_bridge triangleMulti {0} (ZMod 2) 2).right.left]
    exact (veblen_two_flow_iff_even_degree triangleMulti).left.mpr (fun v => by
      fin_cases v <;> exact ⟨1, by decide⟩)
  · intro h
    have hbr := (nowhereZeroFlow_flip_and_not_bridge bridgeK2 ∅ (ZMod 5) 2).right.right h
    have hnot : ¬ IsBridgelessMulti bridgeK2 := by decide
    exact hnot hbr

/-- Veblen `2`-flow `iff` on even-degree (`triangleMulti`, `oneVertOneLoop`, `twoTrianglesMulti`)
and odd-degree (`k4Multi`) multigraphs. -/
theorem witness_veblen_two_flow :
    HasNowhereZeroIntFlow triangleMulti 2 ∧
      HasNowhereZeroGroupFlow oneVertOneLoop (ZMod 2) ∧
      HasNowhereZeroIntFlow twoTrianglesMulti 2 ∧
      ¬ HasNowhereZeroIntFlow k4Multi 2 ∧
      ¬ HasNowhereZeroGroupFlow k4Multi (ZMod 2) := by
  have htri : HasNowhereZeroIntFlow triangleMulti 2 :=
    (veblen_two_flow_iff_even_degree triangleMulti).left.mpr (fun v => by
      fin_cases v <;> exact ⟨1, by decide⟩)
  have hloop_int : HasNowhereZeroIntFlow oneVertOneLoop 2 :=
    (veblen_two_flow_iff_even_degree oneVertOneLoop).left.mpr (fun v => by
      fin_cases v; exact ⟨1, by decide⟩)
  have hloop_z2 : HasNowhereZeroGroupFlow oneVertOneLoop (ZMod 2) :=
    (veblen_two_flow_iff_even_degree oneVertOneLoop).right.mp hloop_int
  have hdisc : HasNowhereZeroIntFlow twoTrianglesMulti 2 :=
    (veblen_two_flow_iff_even_degree twoTrianglesMulti).left.mpr (fun v => by
      fin_cases v <;> exact ⟨1, by decide⟩)
  have hno_k4 : ¬ HasNowhereZeroIntFlow k4Multi 2 := by
    intro h
    have hev := (veblen_two_flow_iff_even_degree k4Multi).left.mp h 0
    have h3 : multiVertDegree k4Multi 0 = 3 := by decide
    rcases hev with ⟨d, hd⟩
    omega
  have hno_k4_z2 : ¬ HasNowhereZeroGroupFlow k4Multi (ZMod 2) := fun h =>
    hno_k4 ((veblen_two_flow_iff_even_degree k4Multi).right.mpr h)
  exact ⟨htri, hloop_z2, hdisc, hno_k4, hno_k4_z2⟩

/-- Jaeger's `4`-flow theorem on `4`-edge-connected `doubleTriangleMulti` and `quadDigonMulti`. -/
theorem witness_jaeger_four_flow :
    HasNowhereZeroGroupFlow doubleTriangleMulti (ZMod 2 × ZMod 2) ∧
      HasNowhereZeroIntFlow doubleTriangleMulti 4 ∧
      HasNowhereZeroIntFlow quadDigonMulti 4 := by
  have h1 := jaeger_four_flow_theorem doubleTriangleMulti (by decide)
  have h2 := jaeger_four_flow_theorem quadDigonMulti (by decide)
  exact ⟨h1.left, h1.right, h2.right⟩

/-- Jaeger's universal `8`-flow `iff` across empty, self-loop, `2`-cut, `3`-edge-connected,
disconnected bridgeless, and bridged multigraphs. -/
theorem witness_jaeger_eight_flow :
    HasNowhereZeroIntFlow emptyMulti 8 ∧
      HasNowhereZeroIntFlow oneVertTwoLoops 8 ∧
      HasNowhereZeroIntFlow cycle4Multi 8 ∧
      HasNowhereZeroGroupFlow k4Multi (ZMod 2 × ZMod 2 × ZMod 2) ∧
      HasNowhereZeroIntFlow twoTrianglesMulti 8 ∧
      ¬ HasNowhereZeroIntFlow bridgeK2 8 ∧
      ¬ HasNowhereZeroGroupFlow bridgeK2 (ZMod 2 × ZMod 2 × ZMod 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (jaeger_eight_flow_iff_bridgeless emptyMulti).right.mp (by decide)
  · exact (jaeger_eight_flow_iff_bridgeless oneVertTwoLoops).right.mp (by decide)
  · exact (jaeger_eight_flow_iff_bridgeless cycle4Multi).right.mp (by decide)
  · exact (jaeger_eight_flow_iff_bridgeless k4Multi).left.mp (by decide)
  · exact (jaeger_eight_flow_iff_bridgeless twoTrianglesMulti).right.mp (by decide)
  · intro h
    have hbr := (jaeger_eight_flow_iff_bridgeless bridgeK2).right.mpr h
    exact (by decide : ¬ IsBridgelessMulti bridgeK2) hbr
  · intro h
    have hbr := (jaeger_eight_flow_iff_bridgeless bridgeK2).left.mpr h
    exact (by decide : ¬ IsBridgelessMulti bridgeK2) hbr

/-! ### 5. Tait's theorem, Petersen snark sharpness, and Petersen `2`-factorization witnesses -/

/-- Tait's theorem on `K₄` (`3`-edge-colorable → integer `4`-flow) and `petersenSnarkMulti`. -/
theorem witness_tait_and_petersen_snark :
    HasNowhereZeroIntFlow k4Multi 4 ∧
      IsLooplessMulti petersenSnarkMulti ∧
      IsMultiKEdgeConn petersenSnarkMulti 3 ∧
      ¬ HasNowhereZeroIntFlow petersenSnarkMulti 4 ∧
      ¬ IsProperMultiEdgeColorable petersenSnarkMulti 3 ∧
      IsNowhereZeroIntFlow petersenSnarkMulti 5 petersenFiveFlow := by
  let col : Fin 6 → Fin 3
    | ⟨0, _⟩ | ⟨5, _⟩ => 0
    | ⟨1, _⟩ | ⟨4, _⟩ => 1
    | ⟨2, _⟩ | ⟨3, _⟩ => 2
  have hk4_col : IsProperMultiEdgeColorable k4Multi 3 := ⟨col, by decide⟩
  have hk4_flow : HasNowhereZeroIntFlow k4Multi 4 :=
    (tait_cubic_four_flow_iff_three_edge_colorable k4Multi (by decide) (by decide)).mpr hk4_col
  rcases petersenSnarkMulti_flow_sharpness with
    ⟨hloop, _, h3, _, _, _, hno4, hno3c, h5⟩
  exact ⟨hk4_flow, hloop, h3, hno4, hno3c, h5⟩

/-- Petersen's `2`-factorization across `r = 0`, `1`-vertex loops, doubled triangle, and
disconnected `4`-regular multigraphs with parallel edges and self-loops. -/
theorem witness_petersen_two_factorization :
    (∃ F : Fin 0 → Finset (Fin 0),
      (∀ i, IsMultiKFactor emptyMulti 2 (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ Finset.univ.biUnion F = Finset.univ) ∧
    (∃ F : Fin 2 → Finset (Fin 2),
      (∀ i, IsMultiKFactor oneVertTwoLoops 2 (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ Finset.univ.biUnion F = Finset.univ) ∧
    (∃ F : Fin 2 → Finset (Fin 6),
      (∀ i, IsMultiKFactor doubleTriangleMulti 2 (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ Finset.univ.biUnion F = Finset.univ) ∧
    (∃ F : Fin 2 → Finset (Fin 6),
      (∀ i, IsMultiKFactor disconnFourRegMulti 2 (F i)) ∧
      (∀ i j, i ≠ j → Disjoint (F i) (F j)) ∧ Finset.univ.biUnion F = Finset.univ) :=
  ⟨petersen_even_regular_two_factorization emptyMulti 0 (by decide),
   petersen_even_regular_two_factorization oneVertTwoLoops 2 (by decide),
   petersen_even_regular_two_factorization doubleTriangleMulti 2 (by decide),
   petersen_even_regular_two_factorization disconnFourRegMulti 2 (by decide)⟩

/-- Direct kernel `decide` check of `MultiEdgeConn` and `multiCompCount` on the `6`-vertex
disconnected bridgeless multigraph `twoTrianglesMulti`. -/
example :
    ¬ MultiEdgeConn twoTrianglesMulti Finset.univ 0 3 ∧
      multiCompCount twoTrianglesMulti Finset.univ = 2 := by
  decide

end CslibFrontierTests.JaegerFlowsVeblenTaitAndPetersenTwoFactors
