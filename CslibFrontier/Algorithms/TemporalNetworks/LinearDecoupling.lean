/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Decoupling
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
import CslibFrontier.Foundations.Algebra.Order.WithTop
import Mathlib.Data.Fintype.Order

/-! # Decouplings as solutions of linear inequalities

The shortest distances of the decouplings of a simple temporal network are the solutions of a system
of linear inequalities. So linear programming can be used to look for a decoupling with a good
linear score ([Planken, de Weerdt and Witteveen][PlankenEtAl2010], Section 7). There can be any
number of agents.

## Main definitions

* `Cslib.Algorithms.TemporalNetworks.IsDecouplingDistance`: the linear inequalities. The unknowns
  `p i j` are finite.

## Main results

* `Cslib.Algorithms.TemporalNetworks.IsDecouplingDistance.exists_isDecoupling`: every solution
  gives the shortest distances of some decoupling.
* `Cslib.Algorithms.TemporalNetworks.IsDecoupling.exists_isDecouplingDistance`: for every
  decoupling, some solution agrees with its shortest distances wherever these are finite.

## Differences from the source

The inequalities `self`, `tri` and `le` are (con), (tri) and (ori) of the source. Its (dec) says
that `p i z + p z j ≤ D i j` for time-points of different agents. Here this follows from `le` and
`add_le`. The inequality `add_le` is not in the source. Without it, `p i j` can be less than the
distance from `i` to `j` in the decoupling, which goes through `z`. The example at the end shows
such a solution. This does not matter if a score only uses distances within the parts of the agents,
as it does if one reads the metric in Definition 1 of the source as a function of their networks. It
can matter if the distance between time-points of different agents has a negative coefficient.
Infinite distances, which the source leaves out, are replaced by large finite ones.

## References

* [L. R. Planken, M. M. de Weerdt and C. Witteveen, *Optimal Temporal Decoupling in Multiagent
  Systems*][PlankenEtAl2010], Section 7
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open ShortestPaths

variable {V ι G : Type*} [AddCommGroup G] [LinearOrder G] {z : V} {owner : V → ι}
  {D C c : V → V → WithTop G} {p : V → V → G}

/-- The linear inequalities for the shortest distances `p` of a decoupling of `D`. -/
structure IsDecouplingDistance (z : V) (owner : V → ι) (D : V → V → WithTop G) (p : V → V → G) :
    Prop where
  /-- The distance from a time-point to itself is `0`. -/
  self : ∀ i, p i i = 0
  /-- The triangle inequality. -/
  tri : ∀ i j k, p i j ≤ p i k + p k j
  /-- The limits of the network hold. -/
  le : ∀ i j, (p i j : WithTop G) ≤ D i j
  /-- The distance between time-points of different agents goes through `z`. -/
  add_le : ∀ i j, ¬ IsLocalPair z owner i j → p i z + p z j ≤ p i j

variable [IsOrderedAddMonoid G]

/-- Solutions of the inequalities are the distances of a decoupling. -/
theorem IsDecouplingDistance.exists_isDecoupling (hp : IsDecouplingDistance z owner D p) :
    ∃ C, IsDecoupling z owner D C ∧ IsShortestDistanceMatrix C fun i j => (p i j : WithTop G) := by
  classical
  let C : V → V → WithTop G := fun i j => if IsLocalPair z owner i j then (p i j : WithTop G) else ⊤
  have hC : ∀ {i j}, IsLocalPair z owner i j → C i j = p i j := fun h => by simp [C, h]
  have hc : IsShortestDistanceMatrix C fun i j => (p i j : WithTop G) := by
    refine ⟨⟨fun i => by simp [hp.self], fun i j k => mod_cast hp.tri i j k⟩, fun i j => ?_,
      fun i j w hw => ?_⟩
    · by_cases h : IsLocalPair z owner i j <;> simp [C, h]
    · obtain rfl : p i j = w := WithTop.coe_injective hw
      by_cases h : IsLocalPair z owner i j
      · refine ⟨[⟨(i, j), by simp [hC h]⟩], by simp [ArcGraph.IsWalk, distanceGraph], ?_⟩
        exact WithTop.coe_injective (by simp [ArcGraph.walkWeight, distanceGraph, hC h])
      · have h₁ : IsLocalPair z owner i z := .inr (.inl rfl)
        have h₂ : IsLocalPair z owner z j := .inl rfl
        refine ⟨[⟨(i, z), by simp [hC h₁]⟩, ⟨(z, j), by simp [hC h₂]⟩],
          by simp [ArcGraph.IsWalk, distanceGraph], WithTop.coe_injective ?_⟩
        simp only [ArcGraph.walkWeight, distanceGraph, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero, WithTop.coe_add, WithTop.coe_untop, hC h₁, hC h₂]
        exact_mod_cast (hp.add_le i j h).antisymm (hp.tri i j z)
  refine ⟨C, ⟨fun i j h => ?_, ⟨p z, hc.isFeasiblePotential_iff.mpr
    (isFeasiblePotential_distanceGraph_iff.mpr fun i j => mod_cast hp.tri z j i)⟩,
    fun s hs => ?_⟩, hc⟩
  · by_contra hl; exact h (by simp [C, hl])
  · have hs := isFeasiblePotential_distanceGraph_iff.mp (hc.isFeasiblePotential_iff.mp hs)
    exact isFeasiblePotential_distanceGraph_iff.mpr fun i j =>
      (hs i j).trans (add_le_add_right (hp.le i j) _)

/-- The distances of a decoupling solve the inequalities, once the infinite ones are replaced by
finite ones. All finite distances stay the same. -/
theorem IsDecoupling.exists_isDecouplingDistance [Finite V]
    (hd : IsDecoupling z owner D C) (hc : IsShortestDistanceMatrix C c) :
    ∃ p, IsDecouplingDistance z owner D p ∧ ∀ i j, c i j ≠ ⊤ → c i j = p i j := by
  classical
  rcases subsingleton_or_nontrivial G with _ | _
  · exact ⟨fun _ _ => 0, ⟨fun _ => rfl, fun _ _ _ => (Subsingleton.elim _ _).le, fun i j => by
      cases D i j with
      | top => exact le_top
      | coe w => exact (congrArg _ (Subsingleton.elim _ _)).le,
      fun _ _ _ => (Subsingleton.elim _ _).le⟩, fun i j h => by
        obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp h
        rw [← hw, Subsingleton.elim w 0]⟩
  -- for each pair, a schedule in which its distance is attained if it is finite
  have (e : V × V) : ∃ t, (distanceGraph C).IsFeasiblePotential (fun _ => True) t ∧
      ∀ w : G, c e.1 e.2 = w → t e.2 = t e.1 + w := by
    cases h : c e.1 e.2 with
    | top => exact hd.consistent.imp fun s hs => ⟨hs, by simp⟩
    | coe w =>
      obtain ⟨t, ht, htw⟩ := hc.toIsDistanceMatrix.exists_isFeasiblePotential_eq_add h
      exact ⟨t, hc.isFeasiblePotential_iff.mpr ht, fun _ h => WithTop.coe_injective h ▸ htw⟩
  choose t ht htc using this
  -- a limit `M` that all these schedules meet
  obtain ⟨M, hM⟩ := Finite.exists_le fun x : (V × V) × V × V => t x.1 x.2.2 - t x.1 x.2.1
  let C' : V → V → WithTop G := fun i j => if IsLocalPair z owner i j then min (C i j) M else ⊤
  have hC'C : ∀ i j, C' i j ≤ C i j := fun i j => by
    by_cases h : IsLocalPair z owner i j
    · simp [C', h]
    · simp [not_not.mp (mt (hd.isLocalPair i j) h)]
  have ht' : ∀ e, (distanceGraph C').IsFeasiblePotential (fun _ => True) (t e) := fun e =>
    isFeasiblePotential_distanceGraph_iff.mpr fun i j => by
      rw [ForMathlib.WithTop.coe_le_coe_add_iff]
      by_cases h : IsLocalPair z owner i j
      · simpa [C', h] using ⟨ForMathlib.WithTop.coe_le_coe_add_iff.mp
          (isFeasiblePotential_distanceGraph_iff.mp (ht e) i j), by exact_mod_cast hM (e, i, j)⟩
      · simp [C', h]
  have hd' : IsDecoupling z owner D C' :=
    ⟨fun i j h => by_contra fun hl => h (by simp [C', hl]), ⟨_, ht' (z, z)⟩,
      fun u hu => hd.isFeasiblePotential u (isFeasiblePotential_distanceGraph_iff.mpr fun i j =>
        (isFeasiblePotential_distanceGraph_iff.mp hu i j).trans (add_le_add_right (hC'C i j) _))⟩
  obtain ⟨e, he⟩ := exists_isShortestDistanceMatrix_iff.mpr hd'.consistent
  have h₁ := he.toIsDistanceMatrix.le_of_forall fun s hs =>
    hd'.isFeasiblePotential s (he.isFeasiblePotential_iff.mpr hs)
  have h₂ := (dist_le_of_isDecoupling he he ⟨hd'.isLocalPair, hd'.consistent, fun _ => id⟩).2
  have hle : ∀ i j, IsLocalPair z owner i j → e i j ≤ M := fun i j h =>
    (he.le i j).trans (by simp [C', h])
  choose p hp using fun i j => WithTop.ne_top_iff_exists.mp (ne_top_of_le_ne_top
    (WithTop.coe_ne_top (a := M + M)) ((he.tri i j z).trans
      (add_le_add (hle i z (.inr (.inl rfl))) (hle z j (.inl rfl)))))
  obtain rfl : (fun i j => (p i j : WithTop G)) = e := funext₂ hp
  refine ⟨p, ⟨fun i => mod_cast he.self i, fun i j k => mod_cast he.tri i j k, h₁,
    fun i j h => WithTop.coe_le_coe.mp (h₂ i j h)⟩, fun i j h => le_antisymm ?_ ?_⟩
  · obtain ⟨w, hw⟩ := WithTop.ne_top_iff_exists.mp h
    have := isFeasiblePotential_distanceGraph_iff.mp
      (he.isFeasiblePotential_iff.mp (ht' (i, j))) i j
    rw [htc (i, j) w hw.symm] at this
    rw [← hw]
    exact_mod_cast le_of_add_le_add_left (mod_cast this)
  · exact he.toIsDistanceMatrix.le_of_isRealizedByWalks
      (fun i j => (he.le i j).trans (hC'C i j)) hc.walk i j

/-- In a network without constraints, distances `1` between all time-points of three different
agents meet all inequalities but `add_le`: time-points `1` and `2` have distance `1`, although the
distance through `0` is `2`. -/
private example : ∃ p : Fin 3 → Fin 3 → ℤ, (∀ i, p i i = 0) ∧ (∀ i j k, p i j ≤ p i k + p k j) ∧
    ¬ IsDecouplingDistance 0 id (fun _ _ => ⊤) p := by
  refine ⟨fun i j => if i = j then 0 else 1, by decide, by decide, fun h => ?_⟩
  have := h.add_le 1 2 (by simp [IsLocalPair])
  revert this
  decide

end Cslib.Algorithms.TemporalNetworks
