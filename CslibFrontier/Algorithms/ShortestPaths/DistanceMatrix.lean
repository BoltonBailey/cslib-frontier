/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module

-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.Potential
public import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop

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

## Main results

* `Cslib.Algorithms.ShortestPaths.isFeasiblePotential_distanceGraph_iff`: a feasible potential of
  the graph is a solution of the difference constraints `s j ≤ s i + D i j`.
* `Cslib.Algorithms.ShortestPaths.IsDistanceMatrix.le_walkWeight`: distances below the entries of a
  matrix lie below the weights of its walks.
* `Cslib.Algorithms.ShortestPaths.isDistanceMatrix_zeroDiag`: a matrix that satisfies the triangle
  inequality holds distances once its diagonal is set to `0`.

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

/-- Distances that lie below the entries of `D` lie below the weights of its walks. -/
theorem IsDistanceMatrix.le_walkWeight [IsOrderedAddMonoid G] (hd : IsDistanceMatrix d)
    (le : ∀ i j, d i j ≤ D i j) {y : V} :
    ∀ {x : V} {p}, (distanceGraph D).IsWalk (fun _ => True) x y p →
      d x y ≤ ((distanceGraph D).walkWeight p : G)
  | _, [], h => by
    obtain rfl : _ = y := h
    simp [hd.self]
  | _, a :: p, ⟨h, _, hp⟩ => by
    subst h
    rw [ArcGraph.walkWeight_cons, WithTop.coe_add, coe_distanceGraph_weight]
    exact (hd.tri _ _ _).trans (add_le_add (le _ _) (hd.le_walkWeight le hp))

/-- No walk is shorter than the distance. -/
theorem IsShortestDistanceMatrix.le_walkWeight [IsOrderedAddMonoid G]
    (hd : IsShortestDistanceMatrix D d) {x y : V} {p}
    (h : (distanceGraph D).IsWalk (fun _ => True) x y p) :
    d x y ≤ ((distanceGraph D).walkWeight p : G) :=
  hd.toIsDistanceMatrix.le_walkWeight hd.le h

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

/-- A matrix that satisfies the triangle inequality holds distances once its diagonal is `0`. -/
theorem isDistanceMatrix_zeroDiag (tri : ∀ i j k, D i j ≤ D i k + D k j) :
    IsDistanceMatrix (zeroDiag D) where
  self i := by simp [zeroDiag]
  tri i j k := by
    by_cases hik : i = k
    · simp [zeroDiag, hik]
    by_cases hkj : k = j
    · simp [zeroDiag, hkj]
    simp only [zeroDiag, hik, hkj, ite_false]
    split_ifs with e
    · exact e ▸ (zero_le_diag tri i).trans (tri i i k)
    · exact tri i j k

/-- Setting the diagonal to `0` does not raise an entry. -/
theorem zeroDiag_le (tri : ∀ i j k, D i j ≤ D i k + D k j) (i j : V) :
    zeroDiag D i j ≤ D i j := by
  unfold zeroDiag
  split_ifs with h
  · exact h ▸ zero_le_diag tri i
  · exact le_rfl

end ZeroDiag

end Cslib.Algorithms.ShortestPaths
