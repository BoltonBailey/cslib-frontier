/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Metric.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Set.Card
import CslibFrontier.Foundations.Data.Finset.CardFilter
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Spheres and balls in graphs of bounded degree

The extended distance `SimpleGraph.edist` changes by at most one along an edge
(`SimpleGraph.Adj.edist_le_edist_add_one`), and a vertex at distance `k + 1` from `u` has a
neighbour at distance `k`, the penultimate vertex of a shortest walk
(`SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one`).

In a finite graph of maximum degree `D`, a vertex at positive distance `d + 1` from `u` therefore
has at most `D - 1` neighbours at distance `d + 2`, so the sphere of radius `d + 1` around `u` has
at most `D (D - 1) ^ d` vertices (`SimpleGraph.card_edist_eq_add_one_le`), and the closed ball of
radius `r` at most `(D + 1) ^ r` (`SimpleGraph.card_edist_le_le`). The closed ball
`{v | G.edist u v ≤ r}` is the open ball `G.ball u (r + 1)` of Mathlib.

## Main results

* `SimpleGraph.IsUniversal.dist_le_two`: any two vertices are at distance at most two if the
  graph has a universal vertex.
* `SimpleGraph.Adj.edist_le_edist_add_one`: distances change by at most one along an edge.
* `SimpleGraph.exists_adj_edist_eq_of_edist_eq_add_one`: a vertex at distance `k + 1` has a
  neighbour at distance `k`.
* `SimpleGraph.exists_edist_le_of_edist_le_add`: a shortest walk of length at most `a + b` passes
  through a vertex at distance at most `a` from its start and `b` from its end.
* `SimpleGraph.card_edist_eq_add_one_le`: the sphere bound `D (D - 1) ^ d`.
* `SimpleGraph.card_edist_le_le`: the ball bound `(D + 1) ^ r`.
* `SimpleGraph.card_not_disjoint_closedBall_le_of_fiber`: intersecting balls with a bounded number
  of indices per center.
-/

public section

open Finset

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v w : V}

/-- The closed ball of radius `r` around `v` in a simple graph, for the extended distance. -/
@[expose] def closedBall {V : Type*} (H : SimpleGraph V) (v : V) (r : ℕ) : Set V :=
  {z | H.edist v z ≤ r}

/-- Enlarging the radius preserves every vertex of the closed ball. -/
theorem closedBall_mono {V : Type*} {H : SimpleGraph V} {v : V} {r s : ℕ} (h : r ≤ s) :
    closedBall H v r ⊆ closedBall H v s :=
  fun _ (hz : H.edist v _ ≤ r) => hz.trans (show (r : ℕ∞) ≤ s by exact_mod_cast h)

/-- Adjacent vertices have extended distances to any vertex differing by at most one. -/
theorem Adj.edist_le_edist_add_one (h : G.Adj u v) (w : V) : G.edist u w ≤ G.edist v w + 1 :=
  G.edist_triangle.trans_eq (by rw [edist_eq_one_iff_adj.2 h, add_comm])

/-- A vertex at extended distance `k + 1` from `u` has a neighbour at distance `k` from `u`: the
penultimate vertex of a shortest walk. -/
theorem exists_adj_edist_eq_of_edist_eq_add_one {k : ℕ} (h : G.edist u w = k + 1) :
    ∃ v, G.Adj v w ∧ G.edist u v = k := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_eq_coe (k := k + 1) (by
    rw [edist_comm, h, Nat.cast_add, Nat.cast_one])
  cases p with
  | nil => simp at hp
  | @cons _ v _ hadj p =>
    simp only [Walk.length_cons, add_left_inj] at hp
    refine ⟨v, hadj.symm, le_antisymm (edist_comm.trans_le (hp ▸ edist_le p)) ?_⟩
    exact (ENat.add_le_add_iff_right (k := 1) (by simp)).mp <| by
      simpa only [edist_comm, h] using hadj.edist_le_edist_add_one u

/-- If `u` and `v` are at extended distance at most `a + b`, some vertex is at distance at most `a`
from `u` and at most `b` from `v`: the vertex at position `a` of a shortest walk. -/
theorem exists_edist_le_of_edist_le_add {a b : ℕ} (h : G.edist u v ≤ (a + b : ℕ)) :
    ∃ w, G.edist u w ≤ a ∧ G.edist w v ≤ b := by
  obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top _) h)
  rw [← hp, Nat.cast_le] at h
  exact ⟨p.getVert a,
    (edist_le (p.take a)).trans (Walk.take_length p a ▸ Nat.cast_le.mpr (min_le_left _ _)),
    (edist_le (p.drop a)).trans
      (Walk.drop_length p a ▸ Nat.cast_le.mpr (Nat.sub_le_iff_le_add'.mpr h))⟩

/-- In a graph with a universal vertex, any two vertices are at distance at most two. -/
theorem IsUniversal.dist_le_two {r : V} (hr : G.IsUniversal r) (u v : V) : G.dist u v ≤ 2 := by
  have h (w : V) : G.edist r w ≤ 1 :=
    edist_le_one_iff_adj_or_eq.mpr ((eq_or_ne r w).elim Or.inr (fun hn => Or.inl (hr hn)))
  exact_mod_cast natCast_dist_le_edist.trans
    (G.edist_triangle.trans (add_le_add (edist_comm.trans_le (h u)) (h v)))

variable [Fintype V] [DecidableRel G.Adj] {D : ℕ}

/-- A vertex at positive distance `d + 1` from `u` has a neighbour at distance `d`, which leaves at
most `D - 1` neighbours at distance `d + 2`. -/
private theorem card_filter_neighborFinset_le (hD : ∀ v, G.degree v ≤ D) {d : ℕ}
    (hw : G.edist u w = ((d + 1 : ℕ) : ℕ∞)) :
    #{v ∈ G.neighborFinset w | G.edist u v = ((d + 1 : ℕ) : ℕ∞) + 1} ≤ D - 1 := by
  classical
  obtain ⟨p, hpw, hp⟩ := exists_adj_edist_eq_of_edist_eq_add_one (k := d)
    (hw.trans (by rw [Nat.cast_add, Nat.cast_one]))
  refine (card_le_card (t := (G.neighborFinset w).erase p) fun v hv => ?_).trans ?_
  · obtain ⟨hvn, hvd⟩ := mem_filter.mp hv
    refine mem_erase.mpr ⟨fun h => ?_, hvn⟩
    rw [h, hp] at hvd
    exact absurd (by exact_mod_cast hvd : d = d + 1 + 1) (by omega)
  · rw [card_erase_of_mem ((G.mem_neighborFinset w p).mpr hpw.symm),
      G.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (hD w) 1

/-- In a graph of maximum degree `D`, the sphere of radius `d + 1` around a vertex has at most
`D (D - 1) ^ d` vertices. -/
theorem card_edist_eq_add_one_le (hD : ∀ v, G.degree v ≤ D) (u : V) (d : ℕ) :
    #{v | G.edist u v = d + 1} ≤ D * (D - 1) ^ d := by
  induction d with
  | zero =>
    rw [pow_zero, mul_one]
    exact (card_le_card (t := G.neighborFinset u) fun v hv => by
      simpa [edist_eq_one_iff_adj] using hv).trans
        ((G.card_neighborFinset_eq_degree u).trans_le (hD u))
  | succ d ih =>
    classical
    refine ((card_le_card (t := ({w | G.edist u w = ((d + 1 : ℕ) : ℕ∞)} : Finset V).biUnion
        fun w => {v ∈ G.neighborFinset w | G.edist u v = ((d + 1 : ℕ) : ℕ∞) + 1})
        fun v hv => ?_).trans card_biUnion_le).trans ?_
    · obtain ⟨w, hwv, hw⟩ := exists_adj_edist_eq_of_edist_eq_add_one (mem_filter.mp hv).2
      exact mem_biUnion.mpr ⟨w, mem_filter.mpr ⟨mem_univ w, hw⟩,
        mem_filter.mpr ⟨(G.mem_neighborFinset w v).mpr hwv, (mem_filter.mp hv).2⟩⟩
    · refine (sum_le_card_nsmul _ _ (D - 1) fun w hw =>
        card_filter_neighborFinset_le hD (mem_filter.mp hw).2).trans ?_
      rw [smul_eq_mul, Nat.cast_add, Nat.cast_one, pow_succ, ← mul_assoc]
      exact Nat.mul_le_mul_right _ ih

/-- In a graph of maximum degree `D`, the closed ball of radius `r` around a vertex has at most
`(D + 1) ^ r` vertices. -/
theorem card_edist_le_le (hD : ∀ v, G.degree v ≤ D) (u : V) (r : ℕ) :
    #{v | G.edist u v ≤ r} ≤ (D + 1) ^ r := by
  induction r with
  | zero =>
    rw [pow_zero]
    exact card_le_one.mpr fun _ ha _ hb => by simp_all [edist_eq_zero_iff]
  | succ r ih =>
    classical
    refine (card_filter_le_add (p := fun v => G.edist u v ≤ r)
      (q := fun v => G.edist u v = r + 1) univ fun v _ hv => ?_).trans ?_
    · obtain ⟨n, hn, hle⟩ := ENat.le_natCast_iff.mp hv
      rw [hn]
      exact (Nat.le_iff_lt_or_eq.mp hle).imp
        (fun h => Nat.cast_le.mpr (Nat.lt_succ_iff.mp h))
        (fun h => by rw [h, Nat.cast_add, Nat.cast_one])
    · have hs := (card_edist_eq_add_one_le hD u r).trans
        (Nat.mul_le_mul_left D (Nat.pow_le_pow_left ((Nat.sub_le D 1).trans (Nat.le_succ D)) r))
      rw [pow_succ', add_mul, one_mul, add_comm (D * _)]
      exact Nat.add_le_add ih hs

open Classical in
/-- In a graph of maximum degree `D`, suppose each vertex is the center of at most `k` indexed
balls. At most `k * (D + 1) ^ (2 * r)` balls of radius `r` meet the ball around `v`. -/
theorem card_not_disjoint_closedBall_le_of_fiber {ι : Type*} [Fintype ι] {k : ℕ}
    (hD : ∀ w, G.degree w ≤ D) (center : ι → V) (hmult : ∀ w, (center ⁻¹' {w}).ncard ≤ k)
    (r : ℕ) (v : V) :
    #{i | ¬Disjoint (G.closedBall v r) (G.closedBall (center i) r)} ≤ k * (D + 1) ^ (2 * r) := by
  refine (card_le_mul_card_image_of_maps_to (f := center)
    (t := {w | G.edist v w ≤ ((2 * r : ℕ) : ℕ∞)}) (fun i hi => ?_) k fun w _ => ?_).trans
    (Nat.mul_le_mul_left k (card_edist_le_le hD v (2 * r)))
  · obtain ⟨z, hvz, hwz⟩ := Set.not_disjoint_iff.mp (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _, G.edist_triangle.trans
      ((add_le_add hvz (edist_comm.trans_le hwz)).trans_eq (by rw [two_mul, Nat.cast_add]))⟩
  · exact (Set.ncard_coe_finset _ ▸ Set.ncard_le_ncard (t := center ⁻¹' {w})
      fun _ hi => (mem_filter.mp hi).2).trans (hmult w)

end SimpleGraph
