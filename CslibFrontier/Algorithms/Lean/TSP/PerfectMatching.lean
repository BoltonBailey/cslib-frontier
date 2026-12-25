/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.TSP.Shortcut
public import CslibFrontier.Algorithms.Lean.VertexCover.Matching

/-!
# The matching bound for metric TSP

A **perfect matching** on a duplicate-free list `O` of vertices is a list of edges `M` whose
endpoints (`Cslib.Algorithms.Lean.VertexCover.endpoints`) are a permutation of `O`: every vertex
of `O` is an endpoint of exactly one edge, and no other vertex is. Its weight under a cost `δ` is
`(M.map fun e => δ e.1 e.2).sum`.

A key combinatorial step after [WilliamsonShmoys2011], proof of Theorem 2.13, is
`two_mul_sum_le_cycleCost`: under the triangle inequality, a minimum-weight perfect matching on
`O` costs at most half of any tour visiting every vertex of `O`. The tour, shortcut to `O`, has an
even number of edges, which alternate between two perfect matchings on `O`.

## Model

Vertices form any type with decidable equality, and costs are natural numbers. Perfect matchings
are lists of ordered pairs; for a symmetric cost the orientation of an edge does not matter.

## Main results

* `Cslib.Algorithms.Lean.Euler.degree_eq_count_endpoints`: the degree of a vertex in a multigraph
  counts its occurrences among the endpoints.
* `two_mul_sum_le_cycleCost`: a minimum-weight perfect matching on `O` costs at most half of any
  closed walk without repetitions that visits every vertex of `O`.

## References

* [D. P. Williamson and D. B. Shmoys, *The Design of Approximation
  Algorithms*][WilliamsonShmoys2011], Section 2.4.
-/

public section

namespace Cslib.Algorithms.Lean.Euler

open Cslib.Algorithms.Lean.VertexCover

/-- The degree of a vertex in a multigraph is its number of occurrences among the endpoints. -/
theorem degree_eq_count_endpoints {α : Type*} [DecidableEq α] (M : List (α × α)) (x : α) :
    degree M x = (endpoints M).count x := by
  induction M with
  | nil => rfl
  | cons e M ih =>
    simp only [degree_cons, ih, endpoints, List.count_cons, ends, beq_iff_eq]
    by_cases h1 : x = e.1 <;> by_cases h2 : x = e.2 <;> simp [h1, h2, eq_comm] <;> omega

end Cslib.Algorithms.Lean.Euler

namespace Cslib.Algorithms.Lean.TSP

open Cslib.Algorithms.Lean.VertexCover

variable {α : Type*}

/-! ### The matching bound -/

/-- Pair up consecutive entries: `[a, b, c, d, …] ↦ [(a, b), (c, d), …]`. -/
private def pairUp : List α → List (α × α)
  | a :: b :: l => (a, b) :: pairUp l
  | _ => []

private theorem endpoints_pairUp : ∀ {l : List α}, Even l.length → endpoints (pairUp l) = l
  | [], _ => rfl
  | [_], h => absurd h (by simp)
  | a :: b :: l, ⟨k, hk⟩ => by
    have hl : Even l.length := ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
    simp only [pairUp, endpoints, endpoints_pairUp hl]

/-- The two alternating matchings of a closed walk through `x :: L ++ [z]` together cost as much as
the walk. -/
private theorem sum_pairUp_add_sum_pairUp (δ : α → α → ℕ) :
    ∀ (x z : α) (L : List α), Odd L.length →
      ((pairUp (x :: L)).map fun e => δ e.1 e.2).sum +
          ((pairUp (L ++ [z])).map fun e => δ e.1 e.2).sum =
        (List.zipWith δ (x :: L) (L ++ [z])).sum
  | _, _, [], h => absurd h (by simp)
  | _, _, [_], _ => by simp [pairUp]
  | x, z, b :: c :: L, ⟨k, hk⟩ => by
    have ih := sum_pairUp_add_sum_pairUp δ c z L
      ⟨k - 1, by simp only [List.length_cons] at hk; omega⟩
    simp only [pairUp, List.cons_append, List.map_cons, List.sum_cons,
      List.zipWith_cons_cons] at ih ⊢
    omega

/-- Combinatorial matching bound (a step after [WilliamsonShmoys2011], proof of Theorem 2.13):
under the triangle inequality, a minimum-weight perfect matching on the vertices of `O`, all
visited by a closed walk `q` without repetitions, costs at most half of `q`. Shortcut `q` to the
vertices of `O`; the resulting closed walk has an even number of edges, which split into two
perfect matchings on `O`. No symmetry of `δ` is needed. -/
theorem two_mul_sum_le_cycleCost {δ : α → α → ℕ} (htri : ∀ x y z, δ x z ≤ δ x y + δ y z)
    {O : List α} (hO : O.Nodup) {M : List (α × α)} (hM : (endpoints M).Perm O)
    (hmin : ∀ M' : List (α × α), (endpoints M').Perm O →
      (M.map fun e => δ e.1 e.2).sum ≤ (M'.map fun e => δ e.1 e.2).sum)
    {q : List α} (hq : q.Nodup) (hOq : ∀ x ∈ O, x ∈ q) :
    2 * (M.map fun e => δ e.1 e.2).sum ≤ cycleCost δ q := by
  classical
  have hrq : (q.filter (· ∈ O)).Sublist q := List.filter_sublist
  have hrO : (q.filter (· ∈ O)).Perm O :=
    (List.perm_ext_iff_of_nodup (hrq.nodup hq) hO).2 fun x => by
      simp only [List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨hOq x h, h⟩⟩
  have hlen : Even (q.filter (· ∈ O)).length := by
    rw [hrO.length_eq, ← hM.length_eq, length_endpoints]
    exact even_two_mul _
  refine le_trans ?_ (cycleCost_le_of_sublist δ htri hrq)
  generalize q.filter (· ∈ O) = r at hrO hlen
  cases r with
  | nil =>
    have := hmin [] hrO
    simp only [List.map_nil, List.sum_nil, Nat.le_zero] at this
    rw [this]
    exact Nat.zero_le _
  | cons a L =>
    have hodd : Odd L.length := by
      rw [List.length_cons] at hlen
      exact Nat.odd_iff.2 (by obtain ⟨k, hk⟩ := hlen; omega)
    have h1 := hmin _ (by rw [endpoints_pairUp hlen]; exact hrO)
    have h2 := hmin (pairUp (L ++ [a])) (by
      rw [endpoints_pairUp (by simpa [Nat.even_add_one] using hodd)]
      exact List.perm_append_singleton a L |>.trans hrO)
    have hsplit := sum_pairUp_add_sum_pairUp δ a a L hodd
    have hcyc : cycleCost δ (a :: L) = (List.zipWith δ (a :: L) (L ++ [a])).sum := by
      rw [cycleCost, show (a :: L).rotate 1 = L ++ [a] by simp [List.rotate_cons_succ]]
    omega

end Cslib.Algorithms.Lean.TSP
