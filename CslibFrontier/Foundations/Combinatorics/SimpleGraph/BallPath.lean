/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Metric.lean`)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.GraphBall
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Sum
import CslibFrontier.Tactic.FinIndex
import Mathlib.Tactic.Ring

/-!
# Balls that are paths

A map `φ : ℤ → V` is a *ball path* of radius `r` over the parameter interval `[lo, hi]`
(`SimpleGraph.IsBallPath G r lo hi φ`, with `-r ≤ lo ≤ 0 ≤ hi ≤ r`) when it is injective on
`[lo, hi]`, two of its points are adjacent exactly when their parameters are consecutive, and every
neighbour of a point with parameter strictly between `-r` and `r` is again a point of the path. The
closed ball `{x | G.edist (φ 0) x ≤ k}` of every radius `k ≤ r` is then the image of the parameters
of absolute value at most `k` (`SimpleGraph.IsBallPath.edist_le_iff`); for `k = r` it is the image
of `[lo, hi]`. So the radius-`r` ball around `φ 0` induces a path on `hi - lo + 1` vertices with
`φ 0` at position `-lo`.

The radius-`r` balls of the cycle graph `cycleGraph N` with `N ≥ 2r + 2` are ball paths over
`[-r, r]` (`SimpleGraph.exists_isBallPath_cycleGraph`). Around vertex `j` of the path graph
`pathGraph N`, the radius-`r` ball is a ball path over `[-min r j, min r (N - 1 - j)]`
(`SimpleGraph.exists_isBallPath_pathGraph`). The bound `N ≥ 2r + 2` is needed: in `cycleGraph 3`
the radius-`1` ball is the whole triangle, which is not a path. Distances in `pathGraph N` are
differences of indices (`SimpleGraph.edist_pathGraph`).

These descriptions are the cycle-graph distance computations behind Hanf-locality proofs that
connectivity, acyclicity and being a tree are not first-order definable, and the path-graph
distances behind Gaifman-locality proofs that transitive closure and reachability are not.

## Main definitions

* `SimpleGraph.IsBallPath`: a path parametrization of a ball.
* `SimpleGraph.Hom.sumFold`: the fold homomorphism from `G ⊕g G` onto `G`.

## Main results

* `SimpleGraph.IsBallPath.edist_le_iff`: the balls of radius `k ≤ r` around the center.
* `SimpleGraph.IsBallPath.sumInl`, `SimpleGraph.IsBallPath.sumInr`: ball paths in a disjoint union.
* `SimpleGraph.isBallPath_cycleGraph_add`, `SimpleGraph.exists_isBallPath_cycleGraph`: balls in
  cycle graphs.
* `SimpleGraph.exists_isBallPath_pathGraph`: balls in path graphs.
* `SimpleGraph.edist_pathGraph`: distances in path graphs.
* `SimpleGraph.edist_sum_inl`: distances between left-copy vertices in `G ⊕g H`.
-/

public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- `φ` parametrizes the radius-`r` ball around `φ 0` in `G` as a path over `[lo, hi]`: it is
injective there, adjacency is consecutiveness of parameters, and the neighbours of interior points
(parameter strictly between `-r` and `r`) stay on the path. -/
structure IsBallPath (G : SimpleGraph V) (r : ℕ) (lo hi : ℤ) (φ : ℤ → V) : Prop where
  /-- The left end is at most `r` steps from the center. -/
  neg_le_lo : -(r : ℤ) ≤ lo
  /-- The left end is not right of the center. -/
  lo_nonpos : lo ≤ 0
  /-- The right end is not left of the center. -/
  hi_nonneg : 0 ≤ hi
  /-- The right end is at most `r` steps from the center. -/
  hi_le : hi ≤ r
  /-- Distinct parameters give distinct vertices. -/
  injOn : Set.InjOn φ (Set.Icc lo hi)
  /-- Two points are adjacent exactly when their parameters are consecutive. -/
  adj_iff : ∀ ⦃s t⦄, s ∈ Set.Icc lo hi → t ∈ Set.Icc lo hi →
    (G.Adj (φ s) (φ t) ↔ s + 1 = t ∨ t + 1 = s)
  /-- Every neighbour of an interior point is a point of the path. -/
  exists_of_adj : ∀ ⦃s⦄, s ∈ Set.Icc lo hi → -(r : ℤ) < s → s < r → ∀ ⦃y⦄, G.Adj (φ s) y →
    ∃ t ∈ Set.Icc lo hi, y = φ t

namespace IsBallPath

variable {r : ℕ} {lo hi : ℤ} {φ : ℤ → V}

/-- The point of a ball path at parameter `s` is within distance `|s|` of the center. -/
theorem edist_le (hφ : IsBallPath G r lo hi φ) {s : ℤ} (hs : s ∈ Set.Icc lo hi) {k : ℕ}
    (hk : -(k : ℤ) ≤ s ∧ s ≤ k) : G.edist (φ 0) (φ s) ≤ k := by
  induction k generalizing s with
  | zero =>
    obtain rfl : s = 0 := by omega
    simp
  | succ k ih =>
    have hlo := hφ.lo_nonpos
    have hhi := hφ.hi_nonneg
    by_cases h : -(k : ℤ) ≤ s ∧ s ≤ k
    · exact (ih hs h).trans (Nat.cast_le.mpr (Nat.le_succ k))
    · let t := if s ≤ 0 then s + 1 else s - 1
      have ht : t ∈ Set.Icc lo hi := ⟨by grind, by grind⟩
      have hadj : G.Adj (φ t) (φ s) := (hφ.adj_iff ht hs).2 (by grind)
      exact (G.edist_triangle.trans (add_le_add (ih ht ⟨by grind, by grind⟩)
        (edist_eq_one_iff_adj.2 hadj).le)).trans_eq (Nat.cast_add k 1).symm

/-- The closed ball of radius `k ≤ r` around the center `φ 0` of a ball path is the image of the
parameters of absolute value at most `k`. -/
theorem edist_le_iff (hφ : IsBallPath G r lo hi φ) {k : ℕ} (hk : k ≤ r) {x : V} :
    G.edist (φ 0) x ≤ k ↔ ∃ s ∈ Set.Icc lo hi, (-(k : ℤ) ≤ s ∧ s ≤ k) ∧ x = φ s := by
  refine ⟨fun h => ?_, fun ⟨s, hs, hsk, hx⟩ => hx ▸ hφ.edist_le hs hsk⟩
  induction k generalizing x with
  | zero =>
    exact ⟨0, ⟨hφ.lo_nonpos, hφ.hi_nonneg⟩, by simp,
      (edist_eq_zero_iff.1 (nonpos_iff_eq_zero.1 (by exact_mod_cast h))).symm⟩
  | succ k ih =>
    obtain ⟨d, hd, hdk⟩ := ENat.le_natCast_iff.mp h
    rcases hdk.lt_or_eq with hlt | rfl
    · obtain ⟨s, hs, hsk, rfl⟩ :=
        ih (by omega) (hd.trans_le (Nat.cast_le.mpr (Nat.lt_succ_iff.mp hlt)))
      exact ⟨s, hs, ⟨by omega, by omega⟩, rfl⟩
    · obtain ⟨v, hvx, hv⟩ := exists_adj_edist_eq_of_edist_eq_add_one (hd.trans (Nat.cast_add k 1))
      obtain ⟨s, hs, hsk, rfl⟩ := ih (by omega) hv.le
      obtain ⟨t, ht, rfl⟩ := hφ.exists_of_adj hs (by omega) (by omega) hvx
      have := (hφ.adj_iff hs ht).1 hvx
      exact ⟨t, ht, ⟨by omega, by omega⟩, rfl⟩

/-- The closed ball of radius `r` around the center `φ 0` of a ball path is the image of
`[lo, hi]`. -/
theorem edist_le_radius_iff (hφ : IsBallPath G r lo hi φ) {x : V} :
    G.edist (φ 0) x ≤ r ↔ ∃ s ∈ Set.Icc lo hi, x = φ s := by
  rw [hφ.edist_le_iff le_rfl]
  exact ⟨fun ⟨s, hs, _, hx⟩ => ⟨s, hs, hx⟩, fun ⟨s, hs, hx⟩ =>
    ⟨s, hs, ⟨(hφ.neg_le_lo).trans hs.1, hs.2.trans hφ.hi_le⟩, hx⟩⟩

private theorem comp_embedding (hφ : IsBallPath G r lo hi φ) (e : G ↪g H)
    (hclosed : ∀ u y, H.Adj (e u) y → ∃ v, y = e v) :
    IsBallPath H r lo hi (e ∘ φ) :=
  ⟨hφ.neg_le_lo, hφ.lo_nonpos, hφ.hi_nonneg, hφ.hi_le, e.injective.comp_injOn hφ.injOn,
    fun _ _ hs ht => e.map_rel_iff.trans (hφ.adj_iff hs ht), fun _ hs h1 h2 _ hy => by
      obtain ⟨v, rfl⟩ := hclosed _ _ hy
      obtain ⟨t, ht, rfl⟩ := hφ.exists_of_adj hs h1 h2 (e.map_rel_iff.1 hy)
      exact ⟨t, ht, rfl⟩⟩

/-- A ball path of `G` is a ball path of `G ⊕g H` through `Sum.inl`. -/
theorem sumInl (hφ : IsBallPath G r lo hi φ) : IsBallPath (G ⊕g H) r lo hi (Sum.inl ∘ φ) :=
  hφ.comp_embedding Embedding.sumInl fun _ y hy => by
    cases y with
    | inl v => exact ⟨v, rfl⟩
    | inr _ => exact absurd hy (not_adj_sum_inl_inr _ _)

/-- A ball path of `H` is a ball path of `G ⊕g H` through `Sum.inr`. -/
theorem sumInr {ψ : ℤ → W} (hψ : IsBallPath H r lo hi ψ) :
    IsBallPath (G ⊕g H) r lo hi (Sum.inr ∘ ψ) :=
  hψ.comp_embedding Embedding.sumInr fun _ y hy => by
    cases y with
    | inl _ => exact absurd hy.symm (not_adj_sum_inl_inr _ _)
    | inr v => exact ⟨v, rfl⟩

end IsBallPath

section Cycle

open scoped Fin.IntCast

private theorem fin_intCast_eq_zero {N : ℕ} [NeZero N] {z : ℤ} (h1 : -(N : ℤ) < z)
    (h2 : z < N) : (z : Fin N) = 0 ↔ z = 0 :=
  ⟨fun h => Int.eq_zero_of_abs_lt_dvd (Int.dvd_of_emod_eq_zero (le_antisymm
    (Int.toNat_eq_zero.mp (by simpa [Fin.ext_iff, Fin.val_intCast] using h))
    (Int.emod_nonneg z (by omega)))) (abs_lt.2 ⟨h1, h2⟩), fun h => h ▸ rfl⟩

/-- Around every vertex `c` of the cycle graph on `N ≥ 2r + 2` vertices, `s ↦ c + s` is a ball
path over `[-r, r]`. -/
theorem isBallPath_cycleGraph_add {N r : ℕ} [NeZero N] (hN : 2 * r + 2 ≤ N) (c : Fin N) :
    IsBallPath (cycleGraph N) r (-r) r (fun s => c + (s : Fin N)) := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 2 := ⟨N - 2, by omega⟩
  let := Fin.instCommRing (k + 2)
  have hdiff (a b d : ℤ) (ha : a ∈ Set.Icc (-r : ℤ) r) (hb : b ∈ Set.Icc (-r : ℤ) r)
      (hd : 0 ≤ d ∧ d ≤ 1) :
      c + (a : Fin (k + 2)) - (c + (b : Fin (k + 2))) = (d : Fin (k + 2)) ↔ a - b = d := by
    rw [← sub_eq_zero, show c + (a : Fin (k + 2)) - (c + (b : Fin (k + 2))) - (d : Fin (k + 2)) =
        ((a - b - d : ℤ) : Fin (k + 2)) by
      push_cast
      ring, fin_intCast_eq_zero (by grind) (by grind)]
    omega
  refine ⟨by omega, by omega, by omega, le_rfl, fun s hs t ht hst =>
      sub_eq_zero.1 ((hdiff s t 0 hs ht ⟨le_rfl, zero_le_one⟩).1 (sub_eq_zero.2 hst)),
    fun s t hs ht => ?_, fun s hs h1 h2 y hy => ?_⟩
  · rw [cycleGraph_adj, ← Int.cast_one, hdiff s t 1 hs ht ⟨zero_le_one, le_rfl⟩,
      hdiff t s 1 ht hs ⟨zero_le_one, le_rfl⟩]
    omega
  · rw [← mem_neighborSet, cycleGraph_neighborSet] at hy
    rcases hy with rfl | rfl
    · exact ⟨s - 1, ⟨by grind, by grind⟩, by rw [Int.cast_sub, Int.cast_one, add_sub_assoc]⟩
    · exact ⟨s + 1, ⟨by grind, by grind⟩, by rw [Int.cast_add, Int.cast_one, add_assoc]⟩

/-- **Balls in cycle graphs.** Around every vertex `c` of the cycle graph on `N ≥ 2r + 2`
vertices, the radius-`r` ball is the path `c - r, …, c + r` on `2r + 1` vertices. -/
theorem exists_isBallPath_cycleGraph {N r : ℕ} (hN : 2 * r + 2 ≤ N) (c : Fin N) :
    ∃ φ : ℤ → Fin N, φ 0 = c ∧ IsBallPath (cycleGraph N) r (-r) r φ := by
  have : NeZero N := ⟨by omega⟩
  exact ⟨_, Fin.ext (by simp [Fin.val_add, Nat.mod_eq_of_lt c.isLt]),
    isBallPath_cycleGraph_add hN c⟩

end Cycle

section Path

/-- The vertex of the path graph on `Fin N` at offset `s` from `j`, clamped to the vertex set. -/
private def pathAt {N : ℕ} (j : Fin N) (s : ℤ) : Fin N :=
  ⟨min (j + s).toNat (N - 1), by omega⟩

private theorem isBallPath_pathAt {N r : ℕ} (j : Fin N) :
    IsBallPath (pathGraph N) r (-(min r j : ℕ)) (min r (N - 1 - j) : ℕ) (pathAt j) := by
  refine ⟨by omega, by omega, by omega, by omega, fun s hs t ht hst => ?_, fun s t hs ht => ?_,
    fun s hs h1 h2 y hy => ?_⟩
  · simp only [Set.mem_Icc] at hs ht
    fin_index [pathAt]
  · simp only [Set.mem_Icc, pathGraph_adj, pathAt] at hs ht ⊢
    omega
  · simp only [Set.mem_Icc, pathGraph_adj, pathAt] at hs hy
    rcases hy with hy | hy
    · exact ⟨s + 1, ⟨by omega, by omega⟩, by fin_index [pathAt]⟩
    · exact ⟨s - 1, ⟨by omega, by omega⟩, by fin_index [pathAt]⟩

/-- **Balls in path graphs.** Around vertex `j` of the path graph on `N` vertices, the radius-`r`
ball is the path from `j - min r j` to `j + min r (N - 1 - j)`. -/
theorem exists_isBallPath_pathGraph {N r : ℕ} (j : Fin N) {lo hi : ℤ}
    (hlo : lo = -(min r j : ℕ)) (hhi : hi = (min r (N - 1 - j) : ℕ)) :
    ∃ φ : ℤ → Fin N, φ 0 = j ∧ IsBallPath (pathGraph N) r lo hi φ :=
  ⟨pathAt j, by fin_index [pathAt], hlo ▸ hhi ▸ isBallPath_pathAt j⟩

/-- Every walk in `pathGraph N` is at least as long as the distance of the endpoint indices. -/
private theorem pathGraph_length_walk {N : ℕ} {i j : Fin N} (p : (pathGraph N).Walk i j) :
    (j : ℕ) - i + (i - j) ≤ p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    rw [pathGraph_adj] at h
    rw [Walk.length_cons]
    omega

/-- **Distances in path graphs.** The distance between `i` and `j` in `pathGraph N` is
`|j - i|`, written `(j - i) + (i - j)` in truncated subtraction. -/
theorem edist_pathGraph {N : ℕ} (i j : Fin N) :
    (pathGraph N).edist i j = ((j : ℕ) - i + (i - j) : ℕ) := by
  refine le_antisymm ?_ (le_iInf fun p => Nat.cast_le.mpr (pathGraph_length_walk p))
  have h := (isBallPath_pathAt (r := N) i).edist_le (s := (j : ℤ) - i) (k := (j : ℕ) - i + (i - j))
    ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  rwa [show pathAt i 0 = i by fin_index [pathAt],
    show pathAt i ((j : ℤ) - i) = j by fin_index [pathAt]] at h

/-- Every vertex of `SimpleGraph.pathGraph n` has degree at most `2`. -/
theorem degree_pathGraph_le_two (n : ℕ) [DecidableRel (pathGraph n).Adj] (v : Fin n) :
    (pathGraph n).degree v ≤ 2 := by
  refine (Finset.card_image_of_injective _ Fin.val_injective).symm.trans_le
    ((Finset.card_le_card (t := ({v.val + 1, v.val - 1} : Finset ℕ)) fun k hk => ?_).trans
      Finset.card_le_two)
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
  rw [mem_neighborFinset, pathGraph_adj] at hw
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

/-- A closed `R`-ball around a single vertex in `SimpleGraph.pathGraph n` has cardinality at most
`2 * R + 1`. -/
theorem card_graphBall_pathGraph_singleton_le (n : ℕ) (i : Fin n) (R : ℕ) :
    (graphBall (pathGraph n) {i} R).card ≤ 2 * R + 1 := by
  have hcard :
      (graphBall (pathGraph n) {i} R).card ≤ (Finset.Icc (i.val - R) (i.val + R)).card := by
    rw [← Finset.card_image_of_injective _ Fin.val_injective]
    refine Finset.card_le_card fun k hk => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨u, hu, huv⟩ := (mem_graphBall_iff _ _ _ _).mp hv
    rw [Finset.mem_singleton.mp hu, edist_pathGraph, Nat.cast_le] at huv
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  rw [Nat.card_Icc] at hcard
  omega

/-- The extended graph distance between the two endpoints of `SimpleGraph.pathGraph n` (`n ≥ 1`)
is `n - 1`. -/
theorem setEdist_pathGraph_endpoints {n : ℕ} (hn : 1 ≤ n) :
    setEdist (pathGraph n) {⟨0, by omega⟩} {⟨n - 1, by omega⟩} = ((n - 1 : ℕ) : ℕ∞) := by
  simp [setEdist, edist_pathGraph]

end Path

section Sum

/-- The fold homomorphism from `G ⊕g G` onto `G`, identifying the two copies. -/
def Hom.sumFold (G : SimpleGraph V) : G ⊕g G →g G where
  toFun := Sum.elim id id
  map_rel' {x y} h := by cases x <;> cases y <;> simp_all

/-- Evaluating `SimpleGraph.Hom.sumFold` at a vertex. -/
@[simp]
theorem Hom.sumFold_apply (G : SimpleGraph V) (x : V ⊕ V) :
    Hom.sumFold G x = Sum.elim id id x := by
  unfold Hom.sumFold
  rfl

private theorem walk_sum_inl {x : V} :
    ∀ {z : V ⊕ W} (p : (G ⊕g H).Walk (.inl x) z),
      ∃ (y : V) (q : G.Walk x y), z = .inl y ∧ q.length = p.length
  | _, .nil => ⟨x, .nil, rfl, rfl⟩
  | _, @Walk.cons _ _ _ (.inl _) _ h p => by
    obtain ⟨y, q, rfl, hlen⟩ := walk_sum_inl p
    exact ⟨y, .cons (sum_adj_inl.1 h) q, rfl, congrArg (· + 1) hlen⟩
  | _, @Walk.cons _ _ _ (.inr _) _ h _ => absurd h (not_adj_sum_inl_inr _ _)

/-- Extended distances in `G ⊕g H` between vertices of the left copy agree with distances in
`G`. -/
theorem edist_sum_inl (G : SimpleGraph V) (H : SimpleGraph W) (x y : V) :
    (G ⊕g H).edist (.inl x) (.inl y) = G.edist x y := by
  refine le_antisymm (Embedding.sumInl.toHom.edist_le x y) (le_iInf fun p => ?_)
  obtain ⟨y', q, hy, hlen⟩ := walk_sum_inl p
  cases Sum.inl.inj hy
  exact hlen ▸ edist_le q

end Sum

end SimpleGraph
