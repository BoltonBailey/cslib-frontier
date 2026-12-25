/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module

-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Potential
public import CslibFrontier.Algorithms.ShortestPaths.TightenArc
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Order.Monoid.Unbundled.MinMax

/-!
# Distance matrices

A matrix `D : V → V → WithTop G` is a weighted directed graph on `V`: the entry `D i j` is the
weight of the arc `i → j`, and `⊤` means that there is no arc. This file connects such matrices with
the arc graphs of `CslibFrontier.Algorithms.ShortestPaths.Potential`, and states what it means for a
matrix to hold distances.

Matrices over the tropical semiring have corresponding notions: `IsShortestDistances` in
`CslibFrontier.Algorithms.ShortestPaths.Walk`, whose walks are lists of vertices, and `withOneDiag`
in `CslibFrontier.Algorithms.ShortestPaths.Semiring`.

## Main definitions

* `Cslib.Algorithms.ShortestPaths.distanceGraph`: the arc graph of a matrix.
* `Cslib.Algorithms.ShortestPaths.IsDistanceMatrix`: `0` on the diagonal, and the triangle
  inequality.
* `Cslib.Algorithms.ShortestPaths.IsRealizedByWalks`: every finite entry of `d` is the weight of a
  walk in the graph of `D`.
* `Cslib.Algorithms.ShortestPaths.IsShortestDistanceMatrix`: `d` holds the shortest distances of
  `D`.
* `Cslib.Algorithms.ShortestPaths.zeroDiag`: a matrix with its diagonal set to `0`.
* `Cslib.Algorithms.ShortestPaths.AtFixedDistance`: two points on a closed walk of weight `0`.

## Main results

* `Cslib.Algorithms.ShortestPaths.isFeasiblePotential_distanceGraph_iff`: a feasible potential of
  the graph is a solution of the difference constraints `s j ≤ s i + D i j`.
* `Cslib.Algorithms.ShortestPaths.IsDistanceMatrix.le_walkWeight`: distances below the entries of a
  matrix lie below the weights of its walks.
* `Cslib.Algorithms.ShortestPaths.isDistanceMatrix_zeroDiag`: a matrix that satisfies the triangle
  inequality, without negative diagonal entries, holds distances once its diagonal is set to `0`.

## References

* [Cormen, Leiserson, Rivest and Stein, *Introduction to Algorithms*][CLRS2009], Section 24.4
  (difference constraints and shortest paths).
-/

public section

namespace Cslib.Algorithms.ShortestPaths

variable {V G : Type*}

/-! ### The graph of a matrix -/

section Graph

variable [AddCommMonoid G] [LinearOrder G]

/-- The distance graph of a distance matrix: an arc `i → j` of weight `w` for each finite entry
`D i j = w`, read as the constraint `t j ≤ t i + w`. -/
@[expose] def distanceGraph (D : V → V → WithTop G) :
    ArcGraph V {e : V × V // D e.1 e.2 ≠ ⊤} G where
  src e := e.val.1
  dst e := e.val.2
  weight e := (D e.val.1 e.val.2).untop e.property

omit [LinearOrder G] [AddCommMonoid G] in
/-- The weight of an arc is the entry of the matrix. -/
theorem coe_distanceGraph_weight (D : V → V → WithTop G) (e : {e : V × V // D e.1 e.2 ≠ ⊤}) :
    ((distanceGraph D).weight e : WithTop G) = D e.val.1 e.val.2 :=
  WithTop.coe_untop _ _

/-- A feasible potential of the distance graph is a solution of the difference constraints: it meets
every entry. -/
theorem isFeasiblePotential_distanceGraph_iff {D : V → V → WithTop G} {s : V → G} :
    (distanceGraph D).IsFeasiblePotential (fun _ => True) s ↔
      ∀ i j, (s j : WithTop G) ≤ s i + D i j := by
  constructor
  · intro hs i j
    cases hD : D i j with
    | top => simp
    | coe w =>
      have := hs ⟨(i, j), by simp [hD]⟩ trivial
      simp only [distanceGraph, hD, WithTop.untop_coe] at this
      exact_mod_cast this
  · intro hs e _
    obtain ⟨⟨i, j⟩, he⟩ := e
    obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp he
    have := hs i j
    simp only [distanceGraph, ← hw, WithTop.untop_coe] at this ⊢
    exact_mod_cast this

/-- Adding `c` to all values keeps a potential feasible. -/
theorem isFeasiblePotential_add_const_iff [IsOrderedCancelAddMonoid G] {D : V → V → WithTop G}
    {s : V → G} (c : G) :
    (distanceGraph D).IsFeasiblePotential (fun _ => True) (fun v => s v + c) ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s := by
  simp only [isFeasiblePotential_distanceGraph_iff, WithTop.coe_add,
    add_right_comm _ (c : WithTop G), WithTop.add_le_add_iff_right WithTop.coe_ne_top]

/-- The feasible potentials of a graph with one more arc. -/
theorem isFeasiblePotential_tightenArc_iff [IsOrderedAddMonoid G] [DecidableEq V]
    {D : V → V → WithTop G} {u v : V} {c : G} {s : V → G} :
    (distanceGraph (tightenArc D u v c)).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧ s v ≤ s u + c := by
  simp only [isFeasiblePotential_distanceGraph_iff]
  constructor
  · intro h
    refine ⟨fun i j => (h i j).trans (add_le_add_right (tightenArc_le D u v _ i j) _), ?_⟩
    exact_mod_cast (h u v).trans (add_le_add_right (tightenArc_apply_le D u v (c : WithTop G)) _)
  · rintro ⟨h, hc⟩ i j
    unfold tightenArc
    split_ifs with hij
    · rw [← min_add_add_left]
      exact le_min (h i j) (by rw [hij.1, hij.2]; exact_mod_cast hc)
    · exact h i j

end Graph

/-! ### Distances -/

section Monoid

variable [AddCommMonoid G] [LinearOrder G] {D d : V → V → WithTop G}

/-- What is needed of distances: `0` on the diagonal and the triangle inequality. They are not tied
to a graph, because the same distances can be used for several. -/
structure IsDistanceMatrix (d : V → V → WithTop G) : Prop where
  self : ∀ i, d i i = 0
  tri : ∀ i j k, d i j ≤ d i k + d k j

/-- Every finite entry of `d` is the weight of some walk in the graph of `D`. -/
@[expose] def IsRealizedByWalks (D d : V → V → WithTop G) : Prop :=
  ∀ i j (w : G), d i j = w → ∃ p, (distanceGraph D).IsWalk (fun _ => True) i j p ∧
    (distanceGraph D).walkWeight p = w

/-- `d` holds the shortest distances of `D`, with `0` on the diagonal: it is a distance matrix, and
its finite entries are the weights of shortest walks. -/
structure IsShortestDistanceMatrix (D d : V → V → WithTop G) : Prop extends IsDistanceMatrix d where
  le : ∀ i j, d i j ≤ D i j
  walk : IsRealizedByWalks D d

/-- Distances read backwards are distances. -/
theorem IsDistanceMatrix.flip (hd : IsDistanceMatrix d) : IsDistanceMatrix fun i j => d j i :=
  ⟨hd.self, fun i j k => (hd.tri j i k).trans_eq (add_comm _ _)⟩

/-- Distances on a set `S` that lie below the entries of `D` lie below the weights of the walks in
`S`. -/
theorem IsDistanceMatrix.le_walkWeight_of_mem [IsOrderedAddMonoid G] {S : Set V}
    {e : S → S → WithTop G} (he : IsDistanceMatrix e) (le : ∀ i j : S, e i j ≤ D i j) {y : S} :
    ∀ {x : S} {p}, (∀ a ∈ p, a.val.2 ∈ S) → (distanceGraph D).IsWalk (fun _ => True) x y p →
      e x y ≤ ((distanceGraph D).walkWeight p : G)
  | x, [], _, h => by
    obtain rfl : x = y := Subtype.ext h
    simp [he.self]
  | x, ⟨(_, v), _⟩ :: p, hS, ⟨h, _, hp⟩ => by
    obtain rfl : _ = (x : V) := h
    obtain ⟨hv, hS⟩ := List.forall_mem_cons.mp hS
    rw [ArcGraph.walkWeight_cons, WithTop.coe_add, coe_distanceGraph_weight]
    exact (he.tri x y ⟨v, hv⟩).trans
      (add_le_add (le x ⟨v, hv⟩) (he.le_walkWeight_of_mem le (x := ⟨v, hv⟩) hS hp))

/-- Distances that lie below the entries of `D` lie below the weights of its walks. -/
theorem IsDistanceMatrix.le_walkWeight [IsOrderedAddMonoid G] (hd : IsDistanceMatrix d)
    (le : ∀ i j, d i j ≤ D i j) {x y : V} {p}
    (h : (distanceGraph D).IsWalk (fun _ => True) x y p) :
    d x y ≤ ((distanceGraph D).walkWeight p : G) :=
  IsDistanceMatrix.le_walkWeight_of_mem (S := .univ) (e := fun i j => d i j)
    ⟨fun i => hd.self i, fun i j k => hd.tri i j k⟩ (fun i j => le i j) (x := ⟨x, trivial⟩)
    (y := ⟨y, trivial⟩) (fun _ _ => trivial) h

/-- No walk is shorter than the distance. -/
theorem IsShortestDistanceMatrix.le_walkWeight [IsOrderedAddMonoid G]
    (hd : IsShortestDistanceMatrix D d) {x y : V} {p}
    (h : (distanceGraph D).IsWalk (fun _ => True) x y p) :
    d x y ≤ ((distanceGraph D).walkWeight p : G) :=
  hd.toIsDistanceMatrix.le_walkWeight hd.le h

/-- An arc that is not shorter than the distance between its ends gives no shortcut. -/
theorem IsDistanceMatrix.le_add_add [IsOrderedAddMonoid G] (hd : IsDistanceMatrix d) {a b : V}
    {c : WithTop G} (h : d a b ≤ c) (i j : V) : d i j ≤ d i a + c + d b j :=
  (hd.tri i j b).trans (add_le_add_left ((hd.tri i b a).trans (add_le_add_right h _)) _)

/-- Distances that lie below the entries of `D` lie below every matrix that its walks realize. -/
theorem IsDistanceMatrix.le_of_isRealizedByWalks [IsOrderedAddMonoid G] {e : V → V → WithTop G}
    (hd : IsDistanceMatrix d) (le : ∀ i j, d i j ≤ D i j) (he : IsRealizedByWalks D e) (i j : V) :
    d i j ≤ e i j := by
  cases hw : e i j with
  | top => exact le_top
  | coe w =>
    obtain ⟨p, hp, rfl⟩ := he i j w hw
    exact hd.le_walkWeight le hp

/-- A graph has only one matrix of shortest distances. -/
theorem IsShortestDistanceMatrix.unique [IsOrderedAddMonoid G] {e : V → V → WithTop G}
    (hd : IsShortestDistanceMatrix D d) (he : IsShortestDistanceMatrix D e) : d = e :=
  funext₂ fun i j => le_antisymm (hd.toIsDistanceMatrix.le_of_isRealizedByWalks hd.le he.walk i j)
    (he.toIsDistanceMatrix.le_of_isRealizedByWalks he.le hd.walk i j)

/-- Shortest distances read backwards are shortest distances of the reversed graph. -/
theorem IsShortestDistanceMatrix.flip (hd : IsShortestDistanceMatrix D d) :
    IsShortestDistanceMatrix (fun i j => D j i) fun i j => d j i where
  toIsDistanceMatrix := hd.toIsDistanceMatrix.flip
  le i j := hd.le j i
  walk i j w hw := by
    obtain ⟨p, hp, rfl⟩ := hd.walk j i w hw
    clear hw
    suffices ∀ {x y : V} (p), (distanceGraph D).IsWalk (fun _ => True) x y p →
        ∃ q, (distanceGraph fun i j => D j i).IsWalk (fun _ => True) y x q ∧
          (distanceGraph fun i j => D j i).walkWeight q = (distanceGraph D).walkWeight p from
      this p hp
    intro x y p
    induction p generalizing x with
    | nil => exact fun h => ⟨[], h.symm, rfl⟩
    | cons e p ih =>
      rintro ⟨rfl, -, hp⟩
      obtain ⟨q, hq, h⟩ := ih hp
      have he : (distanceGraph fun i j => D j i).IsWalk (fun _ => True) e.val.2 e.val.1
          [⟨(e.val.2, e.val.1), e.property⟩] := ⟨rfl, trivial, rfl⟩
      refine ⟨_, hq.append he, ?_⟩
      rw [ArcGraph.walkWeight_append, h, ArcGraph.walkWeight_cons, ArcGraph.walkWeight_cons,
        ArcGraph.walkWeight_nil, add_zero, add_comm]
      rfl

variable [IsOrderedAddMonoid G] {x y z : V} {a b : G}

/-- The triangle inequality for bounds. -/
theorem IsDistanceMatrix.le_add (hd : IsDistanceMatrix d) (h₁ : d x z ≤ (a : WithTop G))
    (h₂ : d z y ≤ (b : WithTop G)) : d x y ≤ ((a + b : G) : WithTop G) :=
  (hd.tri x y z).trans (by rw [WithTop.coe_add]; exact add_le_add h₁ h₂)

/-- There is no negative way back. -/
theorem IsDistanceMatrix.nonneg_add (hd : IsDistanceMatrix d) (h₁ : d x y ≤ (a : WithTop G))
    (h₂ : d y x ≤ (b : WithTop G)) : 0 ≤ a + b := by
  have := hd.le_add h₁ h₂
  rw [hd.self] at this
  exact_mod_cast this

end Monoid

/-- The differences of a potential are distances. -/
theorem isDistanceMatrix_sub [AddCommGroup G] [LinearOrder G] (s : V → G) :
    IsDistanceMatrix fun i j => ((s j - s i : G) : WithTop G) where
  self i := by simp
  tri i j k := by rw [← WithTop.coe_add, sub_add_sub_cancel']

/-! ### Setting the diagonal to zero -/

section ZeroDiag

/-- The matrix `D` with its diagonal set to `0`. -/
@[expose] def zeroDiag [Zero G] [DecidableEq V] (D : V → V → WithTop G) (i j : V) : WithTop G :=
  if i = j then 0 else D i j

/-- Off the diagonal nothing changes. -/
theorem zeroDiag_of_ne [Zero G] [DecidableEq V] (D : V → V → WithTop G) {i j : V} (h : i ≠ j) :
    zeroDiag D i j = D i j := by simp [zeroDiag, h]

variable [AddCommMonoid G] [LinearOrder G] [IsOrderedCancelAddMonoid G] {D : V → V → WithTop G}

/-- A matrix closed under the triangle inequality has no negative diagonal entry. -/
theorem zero_le_diag (tri : ∀ i j k, D i j ≤ D i k + D k j) (i : V) : 0 ≤ D i i := by
  have h := tri i i i
  cases hi : D i i with
  | top => exact le_top
  | coe w =>
    rw [hi] at h
    norm_cast at h ⊢
    exact (le_add_iff_nonneg_left w).mp h

variable [DecidableEq V]

omit [IsOrderedCancelAddMonoid G] in
/-- A matrix that satisfies the triangle inequality and has no negative diagonal entry holds
distances once its diagonal is `0`. -/
theorem isDistanceMatrix_zeroDiag (h0 : ∀ i, 0 ≤ D i i) (tri : ∀ i j k, D i j ≤ D i k + D k j) :
    IsDistanceMatrix (zeroDiag D) where
  self i := by simp [zeroDiag]
  tri i j k := by
    by_cases hik : i = k
    · simp [zeroDiag, hik]
    by_cases hkj : k = j
    · simp [zeroDiag, hkj]
    simp only [zeroDiag, hik, hkj, ite_false]
    split_ifs with e
    · exact e ▸ (h0 i).trans (tri i i k)
    · exact tri i j k

omit [IsOrderedCancelAddMonoid G] in
/-- Setting the diagonal to `0` does not raise an entry, unless a diagonal entry is negative. -/
theorem zeroDiag_le (h0 : ∀ i, 0 ≤ D i i) (i j : V) : zeroDiag D i j ≤ D i j := by
  unfold zeroDiag
  split_ifs with h
  · exact h ▸ h0 i
  · exact le_rfl

end ZeroDiag

/-! ### Fixed distances -/

section FixedDistance

/-- In a matrix of distances, `i` and `j` are at a fixed distance from each other: they are on a
closed walk of weight `0`. For `i = j` this says that the diagonal entry is `0`. -/
@[expose] def AtFixedDistance [AddCommMonoid G] (D : V → V → WithTop G) (i j : V) : Prop :=
  D i j + D j i = 0

instance [AddCommMonoid G] [DecidableEq G] (D : V → V → WithTop G) (i j : V) :
    Decidable (AtFixedDistance D i j) :=
  inferInstanceAs (Decidable (D i j + D j i = 0))

variable [AddCommMonoid G] {D : V → V → WithTop G} {i j k : V}

/-- Fixed distances are symmetric. -/
theorem AtFixedDistance.symm (h : AtFixedDistance D i j) : AtFixedDistance D j i :=
  (add_comm _ _).trans h

/-- Fixed distances are finite. -/
theorem AtFixedDistance.ne_top (h : AtFixedDistance D i j) : D i j ≠ ⊤ :=
  (WithTop.add_ne_top.mp (h.trans_ne WithTop.zero_ne_top)).1

variable [LinearOrder G]

/-- Two distances that add up to at most `0` are fixed. -/
theorem AtFixedDistance.of_le [IsOrderedCancelAddMonoid G] (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (h : D i j + D j i ≤ 0) : AtFixedDistance D i j :=
  le_antisymm h ((zero_le_diag tri i).trans (tri i i j))

/-- A point at a fixed distance from `i` is on a shortest path out of `i`. -/
theorem AtFixedDistance.add_eq [IsOrderedAddMonoid G] (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (h : AtFixedDistance D i j) (k : V) : D i j + D j k = D i k := by
  refine le_antisymm ?_ (tri i k j)
  calc D i j + D j k ≤ D i j + (D j i + D i k) := by gcongr; exact tri j k i
    _ = D i k := by rw [← add_assoc, h, zero_add]

/-- A point at a fixed distance from `j` is on a shortest path into `j`. -/
theorem AtFixedDistance.add_eq' [IsOrderedAddMonoid G] (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (h : AtFixedDistance D i j) (k : V) : D k i + D i j = D k j := by
  refine le_antisymm ?_ (tri k j i)
  calc D k i + D i j ≤ (D k j + D j i) + D i j := by gcongr; exact tri k i j
    _ = D k j := by rw [add_assoc, h.symm, add_zero]

/-- Fixed distances are transitive. -/
theorem AtFixedDistance.trans [IsOrderedAddMonoid G] (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (h : AtFixedDistance D i j) (h' : AtFixedDistance D j k) : AtFixedDistance D i k := by
  rw [AtFixedDistance, ← h.add_eq tri k, add_assoc, h'.add_eq tri i, h]

/-- What lies on a shortest path between `i` and `j` is at a fixed distance as well. -/
theorem AtFixedDistance.of_between [IsOrderedCancelAddMonoid G]
    (tri : ∀ i j k, D i j ≤ D i k + D k j)
    (h : AtFixedDistance D i j) (hk : D i k + D k j = D i j) : AtFixedDistance D i k :=
  .of_le tri <| calc
    D i k + D k i ≤ D i k + (D k j + D j i) := by gcongr; exact tri k i j
    _ = 0 := by rw [← add_assoc, hk, h]

/-- Of two fixed distances, one is nonnegative. -/
theorem AtFixedDistance.nonneg_of_neg [IsOrderedAddMonoid G]
    (h : AtFixedDistance D i j) (h0 : D i j < 0) : 0 ≤ D j i := by
  by_contra! h1
  exact absurd h ((add_le_of_nonpos_right h1.le).trans_lt h0).ne

/-- Of two fixed distances that are not both `0`, one is negative. -/
theorem AtFixedDistance.neg_of_nonneg [IsOrderedAddMonoid G] (h : AtFixedDistance D i j)
    (hz : D j i = 0 → D i j ≠ 0) (h0 : 0 ≤ D i j) : D j i < 0 := by
  have h1 : D j i ≤ 0 := (le_add_of_nonneg_left h0).trans_eq h
  refine h1.lt_of_ne fun h2 => hz h2 ?_
  rw [AtFixedDistance, h2, add_zero] at h
  exact h

/-- Every point is at a fixed distance from itself. -/
theorem IsDistanceMatrix.atFixedDistance_self (hd : IsDistanceMatrix D) (i : V) :
    AtFixedDistance D i i := by simp [AtFixedDistance, hd.self]

end FixedDistance

end Cslib.Algorithms.ShortestPaths
