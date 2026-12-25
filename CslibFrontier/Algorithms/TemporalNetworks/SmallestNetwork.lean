/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/
module

-- upstream: candidate

public import CslibFrontier.Algorithms.ShortestPaths.TransitiveReduction
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential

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
  one, and one for each pair of linked classes (`isLeast_ncard_of_isFeasiblePotential_iff`). The
  networks with the fewest constraints are the cyclic expansions
  (`isFeasiblePotential_iff_and_ncard_le_iff`).

These networks need not be dispatchable. The smallest dispatchable networks are the subject of
`CslibFrontier.Algorithms.TemporalNetworks.MinimalDispatchability`.

There are finitely many time-points, and times lie in a nontrivial linearly ordered commutative
group. A constraint `D i j` says `s j ≤ s i + D i j`. In [Sou2017] the inequality is
`x i - x j ≤ c i j`, which is the same for `s = -x`.

## References

* [K. C. Sou, *Minimum Equivalent Precedence Relation Systems*][Sou2017], Theorems 1 and 4
  (numbers of arXiv:1503.04753v1).
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

variable {V G : Type*} [Finite V] [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
  {B D d : V → V → WithTop G}

variable [Nontrivial G]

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

/-- **All smallest networks with the same schedules**: a network has the schedules of `D`, and the
fewest constraints among all networks that do, if and only if it is a cyclic expansion for the
shortest distances `d` of `D`. Its constraints are the shortest distances along one cycle through
each class of time-points at fixed distances, and one for each pair of linked classes. -/
theorem isFeasiblePotential_iff_and_ncard_le_iff (hd : IsShortestDistanceMatrix D d) :
    ((∀ s, (distanceGraph B).IsFeasiblePotential (fun _ => True) s ↔
        (distanceGraph D).IsFeasiblePotential (fun _ => True) s) ∧
      ∀ B' : V → V → WithTop G, (∀ s, (distanceGraph B').IsFeasiblePotential (fun _ => True) s ↔
          (distanceGraph D).IsFeasiblePotential (fun _ => True) s) →
        {e : V × V | B e.1 e.2 ≠ ⊤}.ncard ≤ {e : V × V | B' e.1 e.2 ≠ ⊤}.ncard) ↔
      IsCyclicExpansion hd.toIsDistanceMatrix B := by
  simpa only [isFeasiblePotential_iff_iff_isShortestDistanceMatrix hd] using
    isShortestDistanceMatrix_and_ncard_le_iff hd.toIsDistanceMatrix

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

private theorem classLinks_zero :
    classLinks isShortestDistanceMatrix_zero.toIsDistanceMatrix = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ ⟨i, j, hl, _⟩ =>
    hl.not_atFixedDistance (atFixedDistance_zero i j)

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
  rwa [h₁, classLinks_zero, Set.ncard_univ, Nat.card_fin, Set.ncard_empty] at h

/-- The cycles in both directions are smallest networks, so there can be several. -/
private example (k : Fin 3) (hk : k ≠ 0) :
    IsCyclicExpansion isShortestDistanceMatrix_zero.toIsDistanceMatrix
      fun i j => if i + k = j then (0 : WithTop ℤ) else ⊤ := by
  let σ := Equiv.addRight k
  have h : (∀ i j, ∃ n : Fin 3, (σ ^ n.val) i = j) ∧ ∀ i, σ i ≠ i := by
    revert k
    decide
  refine ⟨fun i j hij => ite_eq_left (ite_ne_right_iff.mp hij).1, ⟨σ, fun i j =>
    iff_of_true ?_ (atFixedDistance_zero i j), fun i j _ => ?_⟩, ?_⟩
  · obtain ⟨n, hn⟩ := h.1 i j
    exact ⟨n.val, by simpa using hn⟩
  · simp only [ne_eq, ite_eq_right_iff, WithTop.zero_ne_top, imp_false, not_not]
    exact ⟨fun hs => ⟨fun he => h.2 i (hs.trans he.symm), hs⟩, And.right⟩
  · have h₂ : {e : Fin 3 × Fin 3 | (if e.1 + k = e.2 then (0 : WithTop ℤ) else ⊤) ≠ ⊤ ∧
        ¬ AtFixedDistance (fun _ _ => (0 : WithTop ℤ)) e.1 e.2} = ∅ :=
      Set.eq_empty_of_forall_notMem fun e he => he.2 (atFixedDistance_zero _ _)
    rw [classLinks_zero, h₂]
    exact Set.bijOn_empty _

/-- Then the network of all links has no constraints, so `isGreatest_linkMatrix` needs its
condition. -/
private example : linkMatrix (fun _ _ : Fin 3 => (0 : WithTop ℤ)) = fun _ _ => ⊤ :=
  funext₂ fun i j => ite_eq_right fun h => h.not_atFixedDistance (atFixedDistance_zero i j)

end Example

end Cslib.Algorithms.TemporalNetworks
