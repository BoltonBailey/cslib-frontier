/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.CFI.General
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Tests for general Cai–Fürer–Immerman graphs

Exercises `SimpleGraph.cfiGraphOn` on `pathGraph 3` (connected on `3` vertices with degree-`1`
endpoints) and `pathGraph 4`: vertex count, walk-twist fiber preservation and support-disjoint
`castAway`, and the exact parity-sum isomorphism classification.
-/

public section

namespace Cslib.Tests.CFIGeneral

open SimpleGraph

/-- `pathGraph 3` is connected on `3` vertices, so `CFIVertexOn (pathGraph 3) 0` is nonempty and
has `10` vertices (`2^0 + 2^1 + 2^0 = 4` gadget vertices plus `3 * 2 = 6` edge/apex vertices). -/
example : Nonempty (CFIVertexOn (pathGraph 3) 0) ∧
    Fintype.card (CFIVertexOn (pathGraph 3) 0) = 10 := by
  refine ⟨CFIVertexOn.nonempty_of_connected (connected_pathGraph_add_one 2) (by decide) 0, ?_⟩
  rw [card_cfiVertexOn_eq (pathGraph 3)
    fun v => (pathGraph 3).mem_support.1
      ((connected_pathGraph_add_one 2).preconnected.support_eq_univ.symm ▸ Set.mem_univ v)]
  decide

/-- On `pathGraph 3`, twisting at `0` and `2` is isomorphic to the untwisted CFI graph, whereas
twisting at `0` alone is not isomorphic to the untwisted CFI graph. -/
example :
    Nonempty (cfiGraphOn (pathGraph 3) 0 ≃g
      cfiGraphOn (pathGraph 3) (Pi.single 0 1 + Pi.single 2 1)) ∧
      IsEmpty (cfiGraphOn (pathGraph 3) 0 ≃g cfiGraphOn (pathGraph 3) (Pi.single 0 1)) := by
  refine ⟨(nonempty_iso_cfiGraphOn_iff_sum_eq (connected_pathGraph_add_one 2)).2 (by decide),
    isEmpty_iso_cfiGraphOn_of_sum_ne (connected_pathGraph_add_one 2) (by decide)⟩

/-- Boundary classification on `pathGraph 1` (`card V = 1`) and `pathGraph 2` (`card V = 2`). -/
example :
    IsEmpty (cfiGraphOn (pathGraph 1) 0 ≃g cfiGraphOn (pathGraph 1) (Pi.single 0 1)) ∧
      Nonempty (cfiGraphOn (pathGraph 2) 0 ≃g
        cfiGraphOn (pathGraph 2) (Pi.single 0 1 + Pi.single 1 1)) ∧
      IsEmpty (cfiGraphOn (pathGraph 2) 0 ≃g cfiGraphOn (pathGraph 2) (Pi.single 0 1)) :=
  ⟨isEmpty_iso_cfiGraphOn_of_sum_ne (connected_pathGraph_add_one 0) (by decide),
    (nonempty_iso_cfiGraphOn_iff_sum_eq (connected_pathGraph_add_one 1)).2 (by decide),
    isEmpty_iso_cfiGraphOn_of_sum_ne (connected_pathGraph_add_one 1) (by decide)⟩

/-- Along the single-edge walk `0 ⟶ 1` in `pathGraph 4`, `cfiSingleWalkIso` preserves fibers and
acts as `CFIVertexOn.castAway` on a gadget vertex supported at `3`. -/
example :
    let p : (pathGraph 4).Walk 0 1 := Walk.cons (by decide) Walk.nil
    let x : CFIVertexOn (pathGraph 4) 0 :=
      .gadget 3 (fun _ => 0) (by simp)
    let h0 : ∀ v ≠ (0 : Fin 4), (0 : Fin 4 → ZMod 2) v = (Pi.single 0 1 : Fin 4 → ZMod 2) v :=
      fun _ hv => by simp [hv]
    let h1 : ∀ v ≠ (1 : Fin 4), (0 : Fin 4 → ZMod 2) v = (Pi.single 1 1 : Fin 4 → ZMod 2) v :=
      fun _ hv => by simp [hv]
    (cfiSingleWalkIso p (x.castAway 0 h0 (by simp [x]))).fiber = .inl 3 ∧
      cfiSingleWalkIso p (x.castAway 0 h0 (by simp [x])) = x.castAway 1 h1 (by simp [x]) := by
  intro p x h0 h1
  have hp : ∀ z ∈ p.support, z ∉ x.support := by simp [p, x]
  exact ⟨by simpa [x] using fiber_cfiSingleWalkIso p (x.castAway 0 h0 (by simp [x])),
    cfiSingleWalkIso_castAway_of_disjoint p h0 h1 x hp⟩

/-- Maximum degree bound on `cfiGraphOn (pathGraph 3) 0`: every vertex of `pathGraph 3` has degree
at most `2`, so every vertex of its CFI graph has degree at most `6 = 2 * 2 ^ (2 - 1) + 2`. -/
example : ∀ x : CFIVertexOn (pathGraph 3) 0, (cfiGraphOn (pathGraph 3) 0).degree x ≤ 6 :=
  Cslib.ForMathlib.SimpleGraph.degree_cfiGraphOn_le (Δ := 2) (by decide) 0

end Cslib.Tests.CFIGeneral
