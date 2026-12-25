/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.MaxFlow.AugmentingPath
public import CslibFrontier.Computability.Complexity.Problems.BipartitePerfectMatching.Membership
public import CslibFrontier.Computability.Complexity.Problems.Graph
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.List.Lookup
import CslibFrontier.Foundations.Data.List.RowMajor
import CslibFrontier.Tactic.PolyTime

/-!
# Bipartite adjacency matrices and alternating reachability for vertex cover

Shared executable bipartite adjacency matrix construction, alternating-reachability iteration,
maximum-matching stability/König interface, and multi-tape polynomial-time certificates for
parameterized `Cslib.Complexity.VertexCover` kernels (`CrownKernel` and `NemhauserTrotter`).

## Main definitions

* `Cslib.Complexity.VertexCover.bipMatrix`: padded square row-major bipartite adjacency matrix
  between two vertex lists `I` and `U` in `G.toSimpleGraph`.
* `Cslib.Complexity.VertexCover.reachStep`, `Cslib.Complexity.VertexCover.reachLeft`: synchronous
  alternating-reachability mask of left indices reachable from unmatched left vertices.

## Main results

* `Cslib.Complexity.VertexCover.adj_bipMatrix`: entry characterization of `bipMatrix`.
* `Cslib.Complexity.VertexCover.getD_reachLeft_iff`: exact correspondence between `reachLeft` and
  `Cslib.Algorithms.Lean.MaxFlow.altLeft`.
* `Cslib.Complexity.VertexCover.stable_and_matched_maximumMatching`: maximum-matching, layer
  stability, and matched-right-layer properties for
  `Cslib.Complexity.BipartitePerfectMatching.maximumMatching`.
* `Cslib.Complexity.VertexCover.computableInPolyTime_bipMatrix`,
  `Cslib.Complexity.VertexCover.computableInPolyTime_reachLeft`: polynomial-time certificates.
-/

public section

namespace Cslib.Complexity.VertexCover

open Turing.MultiTapeTM
open Cslib.Algorithms.Lean.MaxFlow
open BipartitePerfectMatching (adj edgeSet mem_edgeSet maximumMatching
  isMaxMatching_maximumMatching)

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
            r.getD u' false && adj w s u' e.2

/-- Iterate `reachStep w s M` for `s` steps from the left indices `u < s` with no pair `e ∈ M`
having `e.1 = u`. When `w` is an `s × s` row-major matrix and every pair in `M` has coordinates
below `s`, this gives the Boolean mask of left indices `u < s` reachable from an `M`-unmatched
left index by an `M`-alternating path of at most `s` matched edges in `w`. -/
@[expose] def reachLeft (w : List Bool) (s : ℕ) (M : List (ℕ × ℕ)) : List Bool :=
  (reachStep w s M)^[s]
    ((List.range s).map fun u => !(M.any fun e => decide (e.1 = u)))

/-- Entry `(i, j)` of the padded square row-major matrix `bipMatrix G I U` holds iff `i < I.length`,
`j < U.length`, and `I.getD i 0` is adjacent to `U.getD j 0` in `G.toSimpleGraph`. -/
theorem adj_bipMatrix {G : Graph} {I U : List ℕ} {i j : ℕ}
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

/-- `reachLeft w s M` records exactly the `s`-step alternating-reachability layer `altLeft`
whenever every listed edge of `M` has both endpoints below `s`. -/
theorem getD_reachLeft_iff (w : List Bool) {s : ℕ} {M : List (ℕ × ℕ)}
    (hM : ∀ e ∈ M, e.1 < s ∧ e.2 < s) (u : Fin s) :
    (reachLeft w s M).getD u false = true ↔
      u ∈ altLeft (BipartitePerfectMatching.graph w s) (edgeSet s M) s :=
  getD_reachStep_iterate w hM s u

/-- For any `s × s` row-major bipartite graph `w`, the matching produced by
`BipartitePerfectMatching.maximumMatching w s` is maximum, its `s`-step alternating left layer is
stable, and its `s`-step alternating right layer is completely matched. -/
theorem stable_and_matched_maximumMatching (w : List Bool) (s : ℕ) :
    let B := BipartitePerfectMatching.graph w s
    let Ms := edgeSet s (maximumMatching w s)
    IsMaxMatching B Ms ∧
      altLeft B Ms (s + 1) = altLeft B Ms s ∧
      altRight B Ms s ⊆ matchedRight Ms := by
  have hmax := isMaxMatching_maximumMatching w s
  refine ⟨hmax, ?_, ?_⟩
  · simpa only [Fintype.card_fin] using
      altLeft_stable_card (BipartitePerfectMatching.graph w s) (edgeSet s (maximumMatching w s))
  · exact noShortAug_of_forall_not_isAugmentingPath hmax.1
      (fun _ => hmax.not_isAugmentingPath) (s + 1) s (Nat.lt_succ_self _)

open ComputableInPolyTime in
/-- Computing the padded square bipartite adjacency matrix `bipMatrix` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_bipMatrix :
    ComputableInPolyTime (fun p : Graph × List ℕ × List ℕ => bipMatrix p.1 p.2.1 p.2.2)
      (encProd encGraph (encProd (encList encNat) (encList encNat))) encBits := by
  have _ : ComputableInPolyTime
      (fun p : Graph × List ℕ × List ℕ => max p.2.1.length p.2.2.length)
      (encProd encGraph (encProd (encList encNat) (encList encNat))) encUnary := by
    have heq : (fun p : Graph × List ℕ × List ℕ => max p.2.1.length p.2.2.length) = fun p =>
        if decide (p.2.1.length ≤ p.2.2.length) then p.2.2.length else p.2.1.length :=
      funext fun p => by simp only [max_def, decide_eq_true_eq]
    rw [heq]
    polytime
  exact (bits_encList_polyTime encBool).2.comp (by polytime)

open ComputableInPolyTime in
/-- Computing the `s`-step alternating-reachability mask `reachLeft w s M` is polynomial-time. -/
@[fun_prop]
theorem computableInPolyTime_reachLeft :
    ComputableInPolyTime (fun p : (List Bool × ℕ) × List (ℕ × ℕ) => reachLeft p.1.1 p.1.2 p.2)
      (encProd (encProd encBits encUnary) BipartitePerfectMatching.encUnaryEdges)
      (encList encBool) := by
  refine (iterateWith_spec
    (par := id) (count := fun p : (List Bool × ℕ) × List (ℕ × ℕ) => p.1.2)
    (init := fun p => (List.range p.1.2).map fun u =>
      !(p.2.any fun e => decide (e.1 = u)))
    (step := fun p r => reachStep p.1.1 p.1.2 p.2 r)
    id' (by fun_prop) (by polytime)
    (by polytime [reachStep, adj])
    (fun p _ r => r.length = p.1.2)
    (fun _ => by simp)
    (fun _ _ _ _ _ => by simp [reachStep])
    (size := fun p => 3 * p.1.2)
    (by
      have _ := (by fun_prop : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × List (ℕ × ℕ) => p.1.2)
        (encProd (encProd encBits encUnary) BipartitePerfectMatching.encUnaryEdges)
        encUnary).polyBounded
      growth_poly)
    (fun p _ r _ hr => ?_)).1
  exact (length_encList_le encBool r (b := 1) fun b _ => by simp).trans (by omega)

end Cslib.Complexity.VertexCover
