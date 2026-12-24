/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module

-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.TransitiveReduction
import CslibFrontier.Algorithms.TemporalNetworks.Dispatchability
import CslibFrontier.Algorithms.TemporalNetworks.MinimalNetwork

/-!
# The fewest constraints with the same schedules

Two simple temporal networks can have the same schedules but not the same number of constraints.
This file finds the fewest that are enough for the schedules of a given network, if new constraints
may be used. A network has the same schedules as one with shortest distances `d` if and only if its
shortest distances are `d` as well (`isFeasiblePotential_iff_iff_isShortestDistanceMatrix`). Every
network with a schedule has shortest distances, so the results on weighted graphs in
`CslibFrontier.Algorithms.ShortestPaths.TransitiveReduction` apply.

* Without two time-points at a fixed distance from each other there is one smallest network, and
  every network with the same schedules contains its constraints
  (`isGreatest_linkMatrix_of_isFeasiblePotential_iff`).
* In general, the fewest constraints are one for each time-point at a fixed distance from another
  one, and one for each pair of linked classes (`isLeast_ncard_of_isFeasiblePotential_iff`).

These networks need not be dispatchable. The smallest dispatchable networks are the subject of
`CslibFrontier.Algorithms.TemporalNetworks.MinimalDispatchability`.

There are finitely many time-points, and times lie in a nontrivial linearly ordered commutative
group.

## References

* [K. C. Sou, *Minimum Equivalent Precedence Relation Systems*][Sou2017], Theorems 1 and 4
  (numbers of arXiv:1503.04753v1).
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

variable {V G : Type*} [Finite V] [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  {B D d : V → V → WithTop G}

omit [Finite V] in
/-- A schedule meets the shortest distances. -/
private theorem isFeasiblePotential_iff_of_isShortestDistanceMatrix
    (hd : IsShortestDistanceMatrix B d) {s : V → G} :
    (distanceGraph B).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph d).IsFeasiblePotential (fun _ => True) s := by
  refine ⟨fun hs => isFeasiblePotential_distanceGraph_iff.mpr fun i j => ?_, fun hs =>
    isFeasiblePotential_distanceGraph_iff.mpr fun i j =>
      (isFeasiblePotential_distanceGraph_iff.mp hs i j).trans (add_le_add_right (hd.le i j) _)⟩
  cases h : d i j with
  | top => simp
  | coe w =>
    obtain ⟨p, hp, rfl⟩ := hd.walk i j w h
    exact_mod_cast hs.le_add_walkWeight hp

variable [Nontrivial G]

/-- Distances with the same schedules are the same. -/
private theorem le_of_forall_isFeasiblePotential {e : V → V → WithTop G} (hd : IsDistanceMatrix d)
    (he : IsDistanceMatrix e) (h : ∀ s, (distanceGraph d).IsFeasiblePotential (fun _ => True) s →
      (distanceGraph e).IsFeasiblePotential (fun _ => True) s) (i j : V) : d i j ≤ e i j := by
  classical
  have := Fintype.ofFinite V
  by_cases hij : i = j
  · rw [hij, hd.self, he.self]
  · exact le_of_forall_isFeasiblePotential_of_close_eq_inr (ks := Finset.univ.toList) (by simp)
      (close_eq_inr_self hd.tri _) h hij

/-- **Networks have the same schedules if and only if they have the same shortest distances.** This
is for networks with a schedule: `D` has one, because it has shortest distances. -/
theorem isFeasiblePotential_iff_iff_isShortestDistanceMatrix (hd : IsShortestDistanceMatrix D d) :
    (∀ s, (distanceGraph B).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s) ↔ IsShortestDistanceMatrix B d := by
  refine ⟨fun h => ?_, fun h s => (isFeasiblePotential_iff_of_isShortestDistanceMatrix h).trans
    (isFeasiblePotential_iff_of_isShortestDistanceMatrix hd).symm⟩
  classical
  have := Fintype.ofFinite V
  obtain ⟨s, hs, -⟩ := exists_isFeasiblePotential_eqOn_of_close_eq_inr
    (ks := Finset.univ.toList) (by simp) (close_eq_inr_self hd.tri _) (S := ∅) (t := 0) (by simp)
  obtain ⟨e, he⟩ := exists_isShortestDistanceMatrix (isFeasiblePotential_distanceGraph_iff.mp
    ((h s).mpr ((isFeasiblePotential_iff_of_isShortestDistanceMatrix hd).mpr hs)))
  have h' : ∀ s, (distanceGraph e).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph d).IsFeasiblePotential (fun _ => True) s := fun s =>
    (isFeasiblePotential_iff_of_isShortestDistanceMatrix he).symm.trans
      ((h s).trans (isFeasiblePotential_iff_of_isShortestDistanceMatrix hd))
  obtain rfl : e = d := funext₂ fun i j => le_antisymm
    (le_of_forall_isFeasiblePotential he.toIsDistanceMatrix hd.toIsDistanceMatrix
      (fun s => (h' s).mp) i j)
    (le_of_forall_isFeasiblePotential hd.toIsDistanceMatrix he.toIsDistanceMatrix
      (fun s => (h' s).mpr) i j)
  exact he

/-- **The smallest network is unique if no two time-points are at a fixed distance.** It consists of
the links between the shortest distances `d` of `D`. Its entries are the greatest: every network
with the same schedules has all of its constraints. -/
theorem isGreatest_linkMatrix_of_isFeasiblePotential_iff (hd : IsShortestDistanceMatrix D d)
    (h0 : ∀ i j, AtFixedDistance d i j → i = j) :
    IsGreatest {B | ∀ s, (distanceGraph B).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph D).IsFeasiblePotential (fun _ => True) s} (linkMatrix d) := by
  simpa only [isFeasiblePotential_iff_iff_isShortestDistanceMatrix hd] using
    isGreatest_linkMatrix hd.toIsDistanceMatrix h0

/-- **The fewest constraints with the same schedules**: one for each time-point at a fixed distance
from another one, and one for each pair of linked classes. -/
theorem isLeast_ncard_of_isFeasiblePotential_iff (hd : IsShortestDistanceMatrix D d) :
    IsLeast ((fun B : V → V → WithTop G => {e : V × V | B e.1 e.2 ≠ ⊤}.ncard) ''
        {B | ∀ s, (distanceGraph B).IsFeasiblePotential (fun _ => True) s ↔
          (distanceGraph D).IsFeasiblePotential (fun _ => True) s})
      ({i | ∃ j ≠ i, AtFixedDistance d i j}.ncard +
        (classLinks hd.toIsDistanceMatrix).ncard) := by
  simpa only [isFeasiblePotential_iff_iff_isShortestDistanceMatrix hd] using
    isLeast_ncard_isShortestDistanceMatrix hd.toIsDistanceMatrix

/-! ### Example -/

section Example

/-- Three time-points at the same time: each distance is `0`, and there are no links. -/
private theorem isShortestDistanceMatrix_zero :
    IsShortestDistanceMatrix (fun _ _ : Fin 3 => (0 : WithTop ℤ)) fun _ _ => 0 where
  self _ := rfl
  tri _ _ _ := by simp
  le _ _ := le_rfl
  walk i j w hw := ⟨[⟨(i, j), by simp⟩], ⟨rfl, trivial, rfl⟩, by
    simpa [distanceGraph] using WithTop.coe_injective hw⟩

private theorem atFixedDistance_zero (i j : Fin 3) :
    AtFixedDistance (fun _ _ => (0 : WithTop ℤ)) i j := by simp [AtFixedDistance]

/-- Three constraints are enough for them, and fewer are not. -/
private example : IsLeast ((fun B : Fin 3 → Fin 3 → WithTop ℤ =>
      {e : Fin 3 × Fin 3 | B e.1 e.2 ≠ ⊤}.ncard) ''
    {B | ∀ s, (distanceGraph B).IsFeasiblePotential (fun _ => True) s ↔
      (distanceGraph fun _ _ => 0).IsFeasiblePotential (fun _ => True) s}) 3 := by
  have h := isLeast_ncard_of_isFeasiblePotential_iff isShortestDistanceMatrix_zero
  have h₁ : {i : Fin 3 | ∃ j ≠ i, AtFixedDistance (fun _ _ => (0 : WithTop ℤ)) i j} = Set.univ :=
    Set.eq_univ_of_forall fun i => by
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨j, hj, atFixedDistance_zero i j⟩
  have h₂ : classLinks isShortestDistanceMatrix_zero.toIsDistanceMatrix = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ ⟨i, j, hl, _⟩ =>
      hl.not_atFixedDistance (atFixedDistance_zero i j)
  rwa [h₁, h₂, Set.ncard_univ, Nat.card_fin, Set.ncard_empty] at h

/-- Then the network of all links has no constraints, so `isGreatest_linkMatrix` needs its
condition. -/
private example : linkMatrix (fun _ _ : Fin 3 => (0 : WithTop ℤ)) = fun _ _ => ⊤ :=
  funext₂ fun i j => ite_eq_right fun h => h.not_atFixedDistance (atFixedDistance_zero i j)

end Example

end Cslib.Algorithms.TemporalNetworks
