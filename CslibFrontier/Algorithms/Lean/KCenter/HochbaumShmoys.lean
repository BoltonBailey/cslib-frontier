/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.KCenter.Basic
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.List.MinMax

/-!
# Hochbaum–Shmoys threshold 2-approximation for metric k-center

This module formalizes the parametric threshold `2`-approximation algorithm for metric `k`-center
following the bottleneck threshold method of [HochbaumShmoys1985] (see also the chapter notes of
[WilliamsonShmoys2011], Chapter 2).

## Algorithm and source mapping

For a candidate threshold `r`, the threshold graph `thresholdGraph d r` connects distinct vertices
at distance at most `r` in both directions. Under symmetry and `d v v ≤ r`, a set of centers has
radius at most `r` exactly when it dominates `thresholdGraph d r`
(`radius_le_coe_iff_isDominatingSet`).

Given a list `P` of points, `thresholdPacking d r P` scans `P` and greedily adds a vertex whenever
it lies strictly farther than `2 * r` from all previously selected centers; `thresholdCenters d P r`
is its underlying `Finset`. Thus `thresholdCenters d P r` is a maximal independent set of
`thresholdGraph d (2 * r)` (both independent and dominating under symmetry) and an independent set
of the square of `thresholdGraph d r` by the triangle inequality
(`not_common_neighbor_thresholdCenters`). The original presentation of [HochbaumShmoys1985]
computes a maximal independent set of the graph square `(thresholdGraph d r)²` directly; the
greedy `2r`-packing variant formalized here satisfies the same two guarantees:

1. **Covering** (`radius_thresholdCenters_le`): every vertex is within `2 * r` of
   `thresholdCenters d P r` (whenever `∀ v, d v v ≤ 2 * r`).
2. **Packing lower bound** (`card_thresholdCenters_le_of_radius_le`,
   `lt_optRadius_of_lt_card_thresholdCenters`): if any set of at most `k` centers achieves radius
   at most `r`, then `(thresholdCenters d P r).card ≤ k`, via `length_le_card_of_pairwise_lt`.

Finally, `hochbaumShmoys d P k` evaluates `thresholdCenters d P r` across all pairwise distances
`d u v` (`u, v ∈ P`) and returns the centers for the smallest feasible threshold `r` with
`(thresholdCenters d P r).card ≤ k` (or `∅` if none is feasible). Because the finite optimum
`optRadius d k` is attained at some pairwise distance `d v c`, the chosen threshold is at most the
optimum, yielding a `2`-approximation (`hochbaumShmoys_approx`) using only symmetry and the
triangle inequality.

## Limitations

The algorithm is a pure Lean function over a list of points; no machine-level Word-RAM running
time is certified (an open item in `roadmap/algorithms.md`). As noted above, the threshold
subroutine uses a greedy `2r`-packing rather than constructing the explicit graph square
`(thresholdGraph d r)²`.

## Main definitions

* `Cslib.Algorithms.Lean.KCenter.thresholdGraph`: the threshold graph at distance `r`.
* `Cslib.Algorithms.Lean.KCenter.thresholdPacking`: greedy `2r`-packing as a list.
* `Cslib.Algorithms.Lean.KCenter.thresholdCenters`: the `Finset` of centers chosen at threshold `r`.
* `Cslib.Algorithms.Lean.KCenter.hochbaumShmoys`: the parametric threshold `2`-approximation.

## Main results

* `thresholdGraph_adj_iff`, `radius_le_coe_iff_isDominatingSet`: characterization of the threshold
  graph and domination equivalence with radius `≤ r`.
* `pairwise_thresholdPacking`, `thresholdPacking_subset`, `thresholdPacking_cover_or_mem`:
  separation, membership, and `2r`-covering of the greedy packing.
* `isIndepSet_thresholdCenters`, `isDominatingSet_thresholdCenters`,
  `not_common_neighbor_thresholdCenters`: graph-theoretic properties of `thresholdCenters`.
* `radius_thresholdCenters_le`: every vertex lies within `2 * r` of `thresholdCenters d P r`.
* `card_thresholdCenters_le_of_radius_le`, `lt_optRadius_of_lt_card_thresholdCenters`: packing
  bound and infeasibility certificate.
* `card_hochbaumShmoys_le`, `hochbaumShmoys_approx`: feasibility (`≤ k` centers) and
  `2`-approximation against `optRadius`.

## References

* [D. S. Hochbaum and D. B. Shmoys, *A best possible heuristic for the k-center
  problem*][HochbaumShmoys1985]
* [D. P. Williamson and D. B. Shmoys, *The Design of Approximation
  Algorithms*][WilliamsonShmoys2011], Section 2.2.
-/

public section

namespace Cslib.Algorithms.Lean.KCenter

open Cslib.ForMathlib.SimpleGraph (IsDominatingSet isDominatingSet_iff)

variable {V α : Type*}

/-! ### Threshold graph -/

section ThresholdGraph

variable [LinearOrder α]

/-- The **threshold graph** at radius `r`: distinct vertices `u` and `v` are adjacent when
`d u v ≤ r` and `d v u ≤ r`. Under symmetry this reduces to `u ≠ v ∧ d u v ≤ r`
(`thresholdGraph_adj_iff`). -/
@[expose] def thresholdGraph (d : V → V → α) (r : α) : SimpleGraph V where
  Adj u v := u ≠ v ∧ d u v ≤ r ∧ d v u ≤ r
  symm := ⟨fun _ _ ⟨hne, huv, hvu⟩ => ⟨hne.symm, hvu, huv⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance [DecidableEq V] (d : V → V → α) (r : α) : DecidableRel (thresholdGraph d r).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ d u v ≤ r ∧ d v u ≤ r))

variable {d : V → V → α} {r : α}

/-- Under a symmetric distance, adjacency in `thresholdGraph d r` is `u ≠ v ∧ d u v ≤ r`. -/
theorem thresholdGraph_adj_iff (hsymm : ∀ x y, d x y = d y x) {u v : V} :
    (thresholdGraph d r).Adj u v ↔ u ≠ v ∧ d u v ≤ r := by
  simp only [thresholdGraph, hsymm v u, and_self]

/-- On a finite nonempty space with symmetric distance satisfying `d v v ≤ r`, a set of centers
has radius at most `r` exactly when it dominates `thresholdGraph d r`. -/
theorem radius_le_coe_iff_isDominatingSet [Fintype V] [Nonempty V]
    (hsymm : ∀ x y, d x y = d y x) (hself : ∀ v, d v v ≤ r) {S : Finset V} :
    radius d S ≤ (r : WithTop α) ↔ IsDominatingSet (thresholdGraph d r) (S : Set V) := by
  simp only [radius_le_coe_iff, isDominatingSet_iff, Finset.mem_coe,
    thresholdGraph_adj_iff hsymm]
  refine forall_congr' fun v => ⟨fun ⟨c, hc, hvc⟩ => ?_, fun h => ?_⟩
  · by_cases hEq : v = c
    · exact Or.inl (hEq ▸ hc)
    · exact Or.inr ⟨c, hc, hEq, hvc⟩
  · rcases h with hv | ⟨c, hc, -, hvc⟩
    · exact ⟨v, hv, hself v⟩
    · exact ⟨c, hc, hvc⟩

end ThresholdGraph

/-! ### Greedy `2r`-packing and threshold centers -/

section ThresholdCenters

variable [LinearOrder α] [Semiring α]

/-- **Greedy `2r`-packing** of `P`: scan `P` and select a vertex whenever it is strictly farther
than `2 * r` from all previously selected vertices. -/
@[expose] def thresholdPacking (d : V → V → α) (r : α) (P : List V) : List V :=
  P.foldl (fun acc v => if ∀ c ∈ acc, 2 * r < d v c then v :: acc else acc) []

/-- The set of centers chosen by the greedy `2r`-packing at threshold `r`. -/
@[expose] def thresholdCenters [DecidableEq V] (d : V → V → α) (P : List V) (r : α) : Finset V :=
  (thresholdPacking d r P).toFinset

private theorem subset_foldl_packing (d : V → V → α) (r : α) (P acc : List V) :
    acc ⊆ P.foldl (fun acc v => if ∀ c ∈ acc, 2 * r < d v c then v :: acc else acc) acc := by
  induction P generalizing acc with
  | nil => exact List.Subset.refl _
  | cons v P ih =>
    refine List.Subset.trans ?_ (ih _)
    dsimp only
    split_ifs
    · exact List.subset_cons_self _ _
    · exact List.Subset.refl _

private theorem foldl_packing_subset (d : V → V → α) (r : α) (P acc : List V) :
    ∀ x ∈ P.foldl (fun acc v => if ∀ c ∈ acc, 2 * r < d v c then v :: acc else acc) acc,
      x ∈ acc ∨ x ∈ P := by
  induction P generalizing acc with
  | nil => exact fun x hx => Or.inl hx
  | cons v P ih =>
    intro x hx
    rcases ih _ x hx with hstep | hP
    · dsimp only at hstep
      split_ifs at hstep
      · rcases List.mem_cons.1 hstep with rfl | hacc
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hacc
      · exact Or.inl hstep
    · exact Or.inr (List.mem_cons_of_mem v hP)

/-- Every vertex selected by `thresholdPacking` belongs to `P`. -/
theorem thresholdPacking_subset (d : V → V → α) (r : α) (P : List V) :
    ∀ x ∈ thresholdPacking d r P, x ∈ P := fun x hx =>
  (foldl_packing_subset d r P [] x hx).elim (by simp) id

private theorem pairwise_foldl_packing (d : V → V → α) (r : α) (P acc : List V)
    (hacc : acc.Pairwise fun a b => 2 * r < d a b) :
    (P.foldl (fun acc v => if ∀ c ∈ acc, 2 * r < d v c then v :: acc else acc) acc).Pairwise
      fun a b => 2 * r < d a b := by
  induction P generalizing acc with
  | nil => exact hacc
  | cons v P ih =>
    apply ih
    dsimp only
    split_ifs with h
    · exact List.pairwise_cons.2 ⟨h, hacc⟩
    · exact hacc

/-- Consecutive and pairwise entries of `thresholdPacking d r P` are strictly farther than `2 * r`
apart. -/
theorem pairwise_thresholdPacking (d : V → V → α) (r : α) (P : List V) :
    (thresholdPacking d r P).Pairwise fun a b => 2 * r < d a b :=
  pairwise_foldl_packing d r P [] List.Pairwise.nil

private theorem foldl_packing_cover_or_mem (d : V → V → α) (r : α) (P acc : List V)
    {v : V} (hv : v ∈ P) :
    v ∈ P.foldl (fun acc v => if ∀ c ∈ acc, 2 * r < d v c then v :: acc else acc) acc ∨
      ∃ c ∈ P.foldl (fun acc v => if ∀ c ∈ acc, 2 * r < d v c then v :: acc else acc) acc,
        d v c ≤ 2 * r := by
  induction P generalizing acc with
  | nil => cases hv
  | cons w P ih =>
    rcases List.mem_cons.1 hv with rfl | hvP
    · simp only [List.foldl_cons]
      have hsub := subset_foldl_packing d r P
        (if ∀ c ∈ acc, 2 * r < d v c then v :: acc else acc)
      split_ifs at hsub ⊢ with h
      · exact Or.inl (hsub List.mem_cons_self)
      · simp only [not_forall, not_lt] at h
        obtain ⟨c, hc, hvc⟩ := h
        exact Or.inr ⟨c, hsub hc, hvc⟩
    · exact ih _ hvP

/-- Every point `v ∈ P` is either selected by `thresholdPacking d r P` or within `2 * r` of a
selected point. -/
theorem thresholdPacking_cover_or_mem (d : V → V → α) (r : α) (P : List V) {v : V} (hv : v ∈ P) :
    v ∈ thresholdPacking d r P ∨ ∃ c ∈ thresholdPacking d r P, d v c ≤ 2 * r :=
  foldl_packing_cover_or_mem d r P [] hv

/-- Under a symmetric distance, distinct points in `thresholdPacking d r P` are strictly farther
than `2 * r` apart. -/
private theorem two_mul_lt_of_mem_thresholdPacking {d : V → V → α} (hsymm : ∀ x y, d x y = d y x)
    {r : α} {P : List V} {u v : V} (hu : u ∈ thresholdPacking d r P)
    (hv : v ∈ thresholdPacking d r P) (hne : u ≠ v) : 2 * r < d u v := by
  have : Std.Symm (fun a b => 2 * r < d a b) := ⟨fun a b hab => by rwa [hsymm]⟩
  exact (pairwise_thresholdPacking d r P).forall hu hv hne

variable [DecidableEq V]

/-- Under a symmetric distance, `thresholdCenters d P r` is an independent set of
`thresholdGraph d (2 * r)`. -/
theorem isIndepSet_thresholdCenters {d : V → V → α} (hsymm : ∀ x y, d x y = d y x)
    (P : List V) (r : α) :
    (thresholdGraph d (2 * r)).IsIndepSet (thresholdCenters d P r : Set V) := by
  intro u hu v hv hne hadj
  rw [Finset.mem_coe, thresholdCenters, List.mem_toFinset] at hu hv
  exact (two_mul_lt_of_mem_thresholdPacking hsymm hu hv hne).not_ge
    ((thresholdGraph_adj_iff hsymm).1 hadj).2

/-- Under a symmetric distance on a list covering all points, `thresholdCenters d P r` dominates
`thresholdGraph d (2 * r)` (so it is a maximal independent set of `thresholdGraph d (2 * r)`). -/
theorem isDominatingSet_thresholdCenters {d : V → V → α} (hsymm : ∀ x y, d x y = d y x)
    {P : List V} (hP : ∀ v, v ∈ P) (r : α) :
    IsDominatingSet (thresholdGraph d (2 * r)) (thresholdCenters d P r : Set V) := by
  rw [isDominatingSet_iff]
  intro v
  rcases thresholdPacking_cover_or_mem d r P (hP v) with hv | ⟨c, hc, hvc⟩
  · exact Or.inl (Finset.mem_coe.2 (List.mem_toFinset.2 hv))
  · by_cases hEq : v = c
    · exact Or.inl (Finset.mem_coe.2 (List.mem_toFinset.2 (hEq ▸ hc)))
    · exact Or.inr ⟨c, Finset.mem_coe.2 (List.mem_toFinset.2 hc),
        (thresholdGraph_adj_iff hsymm).2 ⟨hEq, hvc⟩⟩

/-- **Independence in the square of `thresholdGraph d r`**: under symmetry and the triangle
inequality, two distinct centers in `thresholdCenters d P r` share no common neighbor in
`thresholdGraph d r`. -/
theorem not_common_neighbor_thresholdCenters [IsOrderedAddMonoid α] {d : V → V → α}
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {P : List V} {r : α} {u v : V} (hu : u ∈ thresholdCenters d P r)
    (hv : v ∈ thresholdCenters d P r) (hne : u ≠ v) :
    ¬ ∃ w, (thresholdGraph d r).Adj u w ∧ (thresholdGraph d r).Adj w v := by
  rintro ⟨w, huw, hwv⟩
  have hlt := two_mul_lt_of_mem_thresholdPacking hsymm (List.mem_toFinset.1 hu)
    (List.mem_toFinset.1 hv) hne
  have hle : d u v ≤ 2 * r :=
    (htri u w v).trans (two_mul r ▸ add_le_add huw.2.1 hwv.2.1)
  exact hlt.not_ge hle

/-- **Covering at threshold `r`**: if `P` contains every vertex and `d v v ≤ 2 * r`, then
`thresholdCenters d P r` has radius at most `2 * r`. -/
theorem radius_thresholdCenters_le [Fintype V] [Nonempty V] {d : V → V → α} {P : List V} {r : α}
    (hP : ∀ v, v ∈ P) (hself : ∀ v, d v v ≤ 2 * r) :
    radius d (thresholdCenters d P r) ≤ ((2 * r : α) : WithTop α) := by
  refine radius_le_coe_iff.2 fun v => ?_
  rcases thresholdPacking_cover_or_mem d r P (hP v) with hv | ⟨c, hc, hvc⟩
  · exact ⟨v, List.mem_toFinset.2 hv, hself v⟩
  · exact ⟨c, List.mem_toFinset.2 hc, hvc⟩

/-- **Packing bound at threshold `r`** ([HochbaumShmoys1985]): if any set `S` of at most `k`
centers achieves radius at most `r`, then `thresholdCenters d P r` has at most `k` centers. -/
theorem card_thresholdCenters_le_of_radius_le [IsOrderedAddMonoid α] [Fintype V] [Nonempty V]
    {d : V → V → α} (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {P : List V} {S : Finset V} {k : ℕ} {r : α}
    (hS : S.card ≤ k) (hr : radius d S ≤ (r : WithTop α)) :
    (thresholdCenters d P r).card ≤ k :=
  (List.toFinset_card_le _).trans
    ((length_le_card_of_pairwise_lt hsymm htri
      (fun v _ => radius_le_coe_iff.1 hr v) (pairwise_thresholdPacking d r P)).trans hS)

/-- **Infeasibility certificate**: if `thresholdCenters d P r` has more than `k` centers, then
every set of at most `k` centers has radius strictly greater than `r`. -/
theorem lt_optRadius_of_lt_card_thresholdCenters [IsOrderedAddMonoid α] [Fintype V] [Nonempty V]
    {d : V → V → α} (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {P : List V} {k : ℕ} {r : α} (hk : k < (thresholdCenters d P r).card) :
    (r : WithTop α) < optRadius d k :=
  lt_optRadius_of_pairwise_lt hsymm htri (pairwise_thresholdPacking d r P)
    (hk.trans_le (List.toFinset_card_le _))

end ThresholdCenters

/-! ### Parametric threshold 2-approximation -/

section HochbaumShmoys

/-- On a finite nonempty space, any finite optimal radius is attained at some pairwise distance
`d v c`. -/
private theorem exists_optRadius_eq_dist [LinearOrder α] [Fintype V] [Nonempty V] {d : V → V → α}
    {k : ℕ} {r : α} (hr : optRadius d k ≤ (r : WithTop α)) :
    ∃ v c : V, (d v c : WithTop α) = optRadius d k := by
  obtain ⟨S, -, hSopt⟩ := exists_radius_eq_optRadius d k
  have hSne : S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty.1 h, radius_empty] at hSopt
    exact (WithTop.coe_lt_top r).not_ge (hSopt.symm ▸ hr)
  obtain ⟨v, -, hv⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (centerDist d S)
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_eq_inf S hSne (fun c => (d v c : WithTop α))
  exact ⟨v, c, by rw [← hc, ← centerDist, ← hv, ← radius, hSopt]⟩

variable [LinearOrder α] [Semiring α] [DecidableEq V]

/-- **Hochbaum–Shmoys parametric threshold algorithm** ([HochbaumShmoys1985]): searches all
pairwise distances `d u v` (`u, v ∈ P`) for the smallest threshold `r` whose greedy `2r`-packing
uses at most `k` centers, and returns `thresholdCenters d P r` (or `∅` if no threshold is
feasible). -/
@[expose] def hochbaumShmoys (d : V → V → α) (P : List V) (k : ℕ) : Finset V :=
  match ((P.flatMap fun u => P.map fun v => d u v).filter
      fun r => decide ((thresholdCenters d P r).card ≤ k)).argmin id with
  | some r => thresholdCenters d P r
  | none => ∅

/-- **Feasibility**: `hochbaumShmoys d P k` returns at most `k` centers. -/
theorem card_hochbaumShmoys_le (d : V → V → α) (P : List V) (k : ℕ) :
    (hochbaumShmoys d P k).card ≤ k := by
  unfold hochbaumShmoys
  cases hm : ((P.flatMap fun u => P.map fun v => d u v).filter
      fun r => decide ((thresholdCenters d P r).card ≤ k)).argmin id with
  | none => exact Nat.zero_le k
  | some r =>
    have hmem := List.argmin_mem (m := r) (by rw [hm]; rfl)
    exact of_decide_eq_true (List.mem_filter.1 hmem).2

/-- **Hochbaum–Shmoys threshold algorithm is a 2-approximation for k-center**
([HochbaumShmoys1985]; [WilliamsonShmoys2011], Section 2.2): on a finite space with a symmetric
distance satisfying the triangle inequality, run on a list `P` of all the points, the chosen
centers have radius at most `2 * r` for every bound `r` on the optimal radius. -/
theorem hochbaumShmoys_approx [IsOrderedAddMonoid α] [Fintype V] [Nonempty V] {d : V → V → α}
    (hsymm : ∀ x y, d x y = d y x) (htri : ∀ x y z, d x z ≤ d x y + d y z)
    {P : List V} (hP : ∀ v, v ∈ P) {k : ℕ} {r : α} (hr : optRadius d k ≤ (r : WithTop α)) :
    radius d (hochbaumShmoys d P k) ≤ ((2 * r : α) : WithTop α) := by
  obtain ⟨v₀, c₀, hopt⟩ := exists_optRadius_eq_dist hr
  set rOpt : α := d v₀ c₀
  have hrOpt_le : rOpt ≤ r := WithTop.coe_le_coe.1 (hopt.trans_le hr)
  obtain ⟨Sopt, hSopt_card, hSopt_rad⟩ := optRadius_le_iff.1 hopt.symm.le
  have hfeas : rOpt ∈ (P.flatMap fun u => P.map fun v => d u v).filter
      fun t => decide ((thresholdCenters d P t).card ≤ k) := by
    refine List.mem_filter.2 ⟨?_, decide_eq_true
      (card_thresholdCenters_le_of_radius_le hsymm htri hSopt_card hSopt_rad)⟩
    exact List.mem_flatMap.2 ⟨v₀, hP v₀, List.mem_map.2 ⟨c₀, hP c₀, rfl⟩⟩
  unfold hochbaumShmoys
  cases hm : ((P.flatMap fun u => P.map fun v => d u v).filter
      fun t => decide ((thresholdCenters d P t).card ≤ k)).argmin id with
  | none =>
    exact absurd (List.argmin_eq_none.1 hm) (List.ne_nil_of_mem hfeas)
  | some rStar =>
    have hrStar_le : rStar ≤ r :=
      (List.le_of_mem_argmin hfeas (by rw [hm]; rfl)).trans hrOpt_le
    have h2r : 2 * rStar ≤ 2 * r := by
      rw [two_mul, two_mul]
      exact add_le_add hrStar_le hrStar_le
    obtain ⟨C, -, hCr⟩ := optRadius_le_iff.1 hr
    rw [radius_le_coe_iff] at hCr
    refine radius_le_coe_iff.2 fun v => ?_
    rcases thresholdPacking_cover_or_mem d rStar P (hP v) with hv | ⟨c, hc, hvc⟩
    · obtain ⟨c, -, hvc⟩ := hCr v
      exact ⟨v, List.mem_toFinset.2 hv,
        (htri v c v).trans (two_mul r ▸ add_le_add hvc (hsymm c v ▸ hvc))⟩
    · exact ⟨c, List.mem_toFinset.2 hc, hvc.trans h2r⟩

end HochbaumShmoys

end Cslib.Algorithms.Lean.KCenter
