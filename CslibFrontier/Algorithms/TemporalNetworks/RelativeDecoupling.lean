/-
Copyright (c) 2026 Brandon Weeks. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brandon Weeks
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.TemporalNetworks.Decoupling
import CslibFrontier.Algorithms.ShortestPaths.DistancePotential
-- The order on `ℤ` in the examples is found by instance search only.
import Mathlib.Algebra.Order.Group.Int -- shake: keep
import Mathlib.Tactic.FinCases

/-!
# Relative temporal decoupling

A temporal decoupling (`IsDecoupling`) splits a simple temporal network between agents that choose
their schedules independently. A **relative** decoupling leaves out a set `W` of time-points
([Hunsberger2003]). The agents still choose independently, and whatever they choose, some times for
the points of `W` complete it to a schedule of the network. Whoever controls `W` waits for the
agents' choices or keeps within bounds that leave these choices open. This file proves:

* the relative decouplings of a network are the decouplings of its closed matrix without the entries
  at `W` (`isRelativeDecoupling_iff_of_close_eq_inr`), and so they are characterized by distances
  (`isRelativeDecoupling_iff_distances`);
* dropping the entries at `W` from an ordinary decoupling gives a relative one, if no agent owns
  both a point of `W` and one outside it, other than `z` (`IsDecoupling.isRelativeDecoupling`);
* if `z ∉ W`, the greedy program for decouplings, run on that matrix, finds a relative decoupling
  whenever there is one, and can reach any or a looser one
  (`isRelativeDecoupling_of_relativeDecouple_eq_some`, `isSome_relativeDecouple_iff`,
  `IsRelativeDecoupling.exists_relativeDecouple_eq_some`);
* a relative decoupling can be decoupled again (`IsRelativeDecoupling.trans`);
* which constraints can be added to the network such that a relative decoupling remains one
  (`IsRelativeDecoupling.tightenArc_iff`, `IsRelativeDecoupling.tightenArc_iff_of_le`,
  `IsRelativeDecoupling.tightenArc_iff_lambdaBounds`).

## Differences from the source

* In the source `z` is never left out. `IsRelativeDecoupling` and `isRelativeDecoupling_iff_merge`
  model its relative partitions if `z ∉ W`. The definition also makes sense for `z ∈ W`, but the
  program has no output then, even if there is a relative decoupling.
* As in `IsDecoupling`, the agents' networks are one matrix `C`, times lie in any linearly ordered
  commutative group, and the reference time-point `z` may be put at any time.
  `isRelativeDecoupling_iff_merge` gives the source's form. The results about distances need a
  nontrivial group, and those about the program numbered time-points.
* Theorem 16 runs the ordinary algorithm after adding a constraint for each shortest path between
  two agents through `W`, and Figure 11 finds these constraints. The program closes the matrix
  instead, which adds a constraint for every pair. It then handles the pairs that `z` does not yet
  account for, so it needs no notion of a path through `W`.
* Theorem 18 says that a new constraint at `W` keeps a relative decoupling if and only if it is
  consistent and meets the Lambda Bounds, which compare with the distances of the network. "Only if"
  needs the agents' constraints to be part of the network, as they are after the source's algorithm.
  `IsRelativeDecoupling.tightenArc_iff_of_le` assumes this, and an example shows that it is needed.
  `IsRelativeDecoupling.tightenArc_iff` compares with the distances of `C` and needs no such
  assumption.
* The Lambda Bounds are stated as inequalities, not as a maximum, because entries can be `⊤`. In
  `IsRelativeDecoupling.tightenArc_iff_of_le` they use the distances of the whole network.
  `IsRelativeDecoupling.tightenArc_iff_lambdaBounds` has the source's distances, along paths inside
  `W`. The new constraint may be between any two time-points.
* The source's networks with a time-point for the present moment are not covered, and there is no
  claim about running time.
* The reduction to ordinary decouplings, and that every relative decoupling lies within an output of
  the program, are not in the source.

## References

* [Hunsberger, *Distributing the control of a temporal network among multiple
  agents*][Hunsberger2003]: Definitions 11 to 14 and 17, Theorems 16 and 18, Section 6.4. The proofs
  are in Section 5.5 of the author's thesis, Harvard University, 2002. For Theorem 18, that section
  proves only that the bounds suffice.
-/

public section

namespace Cslib.Algorithms.TemporalNetworks

open Cslib.Algorithms.ShortestPaths

variable {V ι κ G : Type*}

/-- `C` is a **temporal decoupling of `D` relative to `W`** ([Hunsberger2003], Definition 13,
p. 904): each of its entries belongs to one agent and avoids `W`, it has a schedule, and each of its
schedules agrees outside `W` with a schedule of `D`. The owners of the points of `W` do not matter.
In the source, `z ∉ W`.

The source has a network for each agent; `isRelativeDecoupling_iff_merge` gives that form. -/
structure IsRelativeDecoupling [AddCommMonoid G] [LinearOrder G] (z : V) (owner : V → ι)
    (W : Set V) (D C : V → V → WithTop G) : Prop where
  /-- Every finite entry belongs to one agent and avoids `W`. -/
  isLocalPair : ∀ i j, C i j ≠ ⊤ → i ∉ W ∧ j ∉ W ∧ IsLocalPair z owner i j
  /-- `C` has a schedule. -/
  consistent : ∃ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s
  /-- Every schedule of `C` can be changed on `W` to a schedule of `D`. -/
  exists_eqOn : ∀ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s →
    ∃ t, (distanceGraph D).IsFeasiblePotential (fun _ => True) t ∧ Set.EqOn t s Wᶜ

/-- The matrix `E` without the entries at time-points of `W`. -/
@[expose] def dropPoints (W : Set V) [DecidablePred (· ∈ W)] (E : V → V → WithTop G) :
    V → V → WithTop G :=
  fun i j => if i ∈ W ∨ j ∈ W then ⊤ else E i j

section Monoid

variable [AddCommMonoid G] [LinearOrder G] {z : V} {owner : V → ι} {W : Set V}
  {D C : V → V → WithTop G}

/-- Without points left out, relative decouplings are decouplings. -/
theorem isRelativeDecoupling_empty_iff :
    IsRelativeDecoupling z owner ∅ D C ↔ IsDecoupling z owner D C := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun i j h => (h₁ i j h).2.2, h₂, fun s hs => ?_⟩
    obtain ⟨t, ht, hts⟩ := h₃ s hs
    rwa [show s = t from funext fun v => (hts (by simp)).symm]
  · rintro ⟨h₁, h₂, h₃⟩
    exact ⟨fun i j h => ⟨by simp, by simp, h₁ i j h⟩, h₂, fun s hs => ⟨s, h₃ s hs, fun _ _ => rfl⟩⟩

/-- **Decoupling again** ([Hunsberger2003], Section 6.4, p. 906): a relative decoupling `C'` of a
relative decoupling `C` of `D` is one of `D`. The owners may change, so an agent can split its part
between others, and `W'` can include some of its time-points. This is the step from one level of the
source's hierarchy to the next. -/
theorem IsRelativeDecoupling.trans {owner' : V → κ} {W' : Set V} {C' : V → V → WithTop G}
    (h : IsRelativeDecoupling z owner W D C) (h' : IsRelativeDecoupling z owner' W' C C')
    (hW : W ⊆ W') : IsRelativeDecoupling z owner' W' D C' := by
  refine ⟨h'.isLocalPair, h'.consistent, fun s hs => ?_⟩
  obtain ⟨t, ht, hts⟩ := h'.exists_eqOn s hs
  obtain ⟨u, hu, hut⟩ := h.exists_eqOn t ht
  exact ⟨u, hu, fun v hv => (hut fun hv' => hv (hW hv')).trans (hts hv)⟩

omit [AddCommMonoid G] in
private theorem le_dropPoints [DecidablePred (· ∈ W)] {i j : V} {x : WithTop G}
    (h : i ∉ W → j ∉ W → x ≤ D i j) : x ≤ dropPoints W D i j := by
  unfold dropPoints
  split_ifs with hij
  · exact le_top
  · exact h (fun hi => hij (.inl hi)) fun hj => hij (.inr hj)

private theorem isFeasiblePotential_dropPoints_iff [DecidablePred (· ∈ W)] {s : V → G} :
    (distanceGraph (dropPoints W D)).IsFeasiblePotential (fun _ => True) s ↔
      ∀ i ∉ W, ∀ j ∉ W, (s j : WithTop G) ≤ s i + D i j := by
  rw [isFeasiblePotential_distanceGraph_iff]
  refine ⟨fun h i hi j hj => by simpa [dropPoints, hi, hj] using h i j, fun h i j => ?_⟩
  by_cases hi : i ∈ W
  · simp [dropPoints, hi]
  by_cases hj : j ∈ W
  · simp [dropPoints, hj]
  simpa [dropPoints, hi, hj] using h i hi j hj

end Monoid

variable [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] {z : V} {owner : V → ι}
  {W : Set V} {D D' C C' : V → V → WithTop G} {ks : List V}

/-- **Reduction to ordinary decouplings**: let `D'` be the closed matrix of `D`. The relative
decouplings of `D` are the decouplings of `D'` without its entries at `W`, among the matrices with
no entry there. The pivots must include every time-point. This is not in the source. -/
theorem isRelativeDecoupling_iff_of_close_eq_inr [DecidablePred (· ∈ W)]
    (hks : ∀ v, v ∈ ks) (h : close D ks = .inr D') :
    IsRelativeDecoupling z owner W D C ↔
      (∀ i j, C i j ≠ ⊤ → i ∉ W ∧ j ∉ W) ∧ IsDecoupling z owner (dropPoints W D') C := by
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨fun i j hC => ⟨(h₁ i j hC).1, (h₁ i j hC).2.1⟩, fun i j hC => (h₁ i j hC).2.2, h₂,
      fun s hs => isFeasiblePotential_dropPoints_iff.mpr fun i hi j hj => ?_⟩
    obtain ⟨t, ht, hts⟩ := h₃ s hs
    rw [← hts hi, ← hts hj]
    exact isFeasiblePotential_distanceGraph_iff.mp
      ((isFeasiblePotential_iff_of_close_eq_inr h).mpr ht) i j
  · rintro ⟨hW, h₁, h₂, h₃⟩
    exact ⟨fun i j hC => ⟨(hW i j hC).1, (hW i j hC).2, h₁ i j hC⟩, h₂, fun s hs =>
      exists_isFeasiblePotential_eqOn_of_close_eq_inr hks h fun i hi j hj _ =>
        isFeasiblePotential_dropPoints_iff.mp (h₃ s hs) i hi j hj⟩

/-- **Relative decouplings in terms of distances** (Theorems 5.69 and 5.70, pp. 135-136, of the
thesis that [Hunsberger2003] refers to for its proofs): let `C'` and `D'` be the closed matrices of
`C` and `D`. Then `C` is a relative decoupling of `D` exactly when, outside `W`, `C'` is at most
`D'` on each pair of distinct points that belongs to one agent, and `C' i z + C' z j ≤ D' i j` on
each other pair. Entries from a point to itself are not compared: closing does not lower them to
`0`, and they make no difference to the schedules.
As in `isDecoupling_iff_of_close_eq_inr`, the source has a distance matrix for each agent. -/
theorem isRelativeDecoupling_iff_distances [Nontrivial G] (hks : ∀ v, v ∈ ks)
    (h : close D ks = .inr D')
    (hC : ∀ i j, C i j ≠ ⊤ → i ∉ W ∧ j ∉ W ∧ IsLocalPair z owner i j)
    (hC' : close C ks = .inr C') :
    IsRelativeDecoupling z owner W D C ↔
      ∀ i ∉ W, ∀ j ∉ W, (i ≠ j → IsLocalPair z owner i j → C' i j ≤ D' i j) ∧
        (¬ IsLocalPair z owner i j → C' i z + C' z j ≤ D' i j) := by
  classical
  have hD' : ∀ i, 0 ≤ dropPoints W D' i i := fun i => le_dropPoints fun _ _ =>
    zero_le_diag_of_close_eq_inr h (hks i)
  rw [isRelativeDecoupling_iff_of_close_eq_inr hks h,
    isDecoupling_iff_of_close_eq_inr hD' (fun i j hij => (hC i j hij).2.2) hks hC']
  constructor
  · rintro ⟨-, h₁, h₂⟩ i hi j hj
    exact ⟨fun hij hl => by simpa [dropPoints, hi, hj] using h₁ i j hij hl,
      fun hl => by simpa [dropPoints, hi, hj] using h₂ i j hl⟩
  · intro H
    exact ⟨fun i j hij => ⟨(hC i j hij).1, (hC i j hij).2.1⟩,
      fun i j hij hl => le_dropPoints fun hi hj => (H i hi j hj).1 hij hl,
      fun i j hl => le_dropPoints fun hi hj => (H i hi j hj).2 hl⟩

/-- Outside `W`, the schedules of a relative decoupling meet the distances of the network. -/
private theorem IsRelativeDecoupling.le_add_of_close (h : IsRelativeDecoupling z owner W D C)
    (hD : close D ks = .inr D') {s : V → G}
    (hs : (distanceGraph C).IsFeasiblePotential (fun _ => True) s) :
    ∀ i ∉ W, ∀ j ∉ W, i ≠ j → (s j : WithTop G) ≤ s i + D' i j := fun i hi j hj _ => by
  obtain ⟨t, ht, hts⟩ := h.exists_eqOn s hs
  rw [← hts hi, ← hts hj]
  exact isFeasiblePotential_distanceGraph_iff.mp
    ((isFeasiblePotential_iff_of_close_eq_inr hD).mpr ht) i j

/-- **An ordinary decoupling gives a relative one** if no agent owns both a point of `W` and one
outside it, other than `z`: the constraints at `W` can be dropped. So a relative decoupling can
leave the agents at least as much freedom as any such decoupling, and it does not restrict `W` in
advance. -/
theorem IsDecoupling.isRelativeDecoupling [DecidablePred (· ∈ W)] (h : IsDecoupling z owner D C)
    (hz : z ∉ W) (hW : ∀ i ∈ W, ∀ j ∉ W, j ≠ z → owner i ≠ owner j) :
    IsRelativeDecoupling z owner W D (dropPoints W C) := by
  obtain ⟨t, ht⟩ := h.consistent
  refine ⟨fun i j hij => ?_, ⟨t, ?_⟩, fun s hs => ?_⟩
  · unfold dropPoints at hij
    split_ifs at hij with hiW
    · exact absurd rfl hij
    · exact ⟨fun hi => hiW (.inl hi), fun hj => hiW (.inr hj), h.isLocalPair i j hij⟩
  · exact isFeasiblePotential_dropPoints_iff.mpr fun i _ j _ =>
      isFeasiblePotential_distanceGraph_iff.mp ht i j
  · refine ⟨fun v => if v ∈ W then t v + (s z - t z) else s v, h.isFeasiblePotential _ ?_,
      fun v hv => ite_eq_right hv⟩
    have hs' := isFeasiblePotential_dropPoints_iff.mp hs
    have ht' : ∀ i j, ((t j + (s z - t z) : G) : WithTop G) ≤ (t i + (s z - t z) : G) + C i j :=
      isFeasiblePotential_distanceGraph_iff.mp ((isFeasiblePotential_add_const_iff _).mpr ht)
    rw [isFeasiblePotential_distanceGraph_iff]
    intro i j
    by_cases hc : C i j = ⊤
    · simp [hc]
    have hl := h.isLocalPair i j hc
    by_cases hi : i ∈ W <;> by_cases hj : j ∈ W <;> simp only [hi, hj, ite_true, ite_false]
    · exact ht' i j
    · obtain rfl : j = z := by
        rcases hl with rfl | hl | hl
        exacts [absurd hi hz, hl, by_contra fun hjz => hW i hi j hj hjz hl]
      simpa using ht' i j
    · obtain rfl : i = z := by
        rcases hl with hl | rfl | hl
        exacts [hl, absurd hj hz, by_contra fun hiz => hW j hj i hi hiz hl.symm]
      simpa using ht' i j
    · exact hs' i hi j hj

/-- **Relative decouplings merge independent schedules** ([Hunsberger2003], Definition 13, p. 904):
`C` is a relative decoupling of `D` exactly when every agent has a schedule for its own part of `C`,
and any choice of one schedule per agent, each with `z` at time `0`, agrees outside `W` with a
schedule of `D`. -/
theorem isRelativeDecoupling_iff_merge
    (hC : ∀ i j, C i j ≠ ⊤ → i ∉ W ∧ j ∉ W ∧ IsLocalPair z owner i j) :
    IsRelativeDecoupling z owner W D C ↔
      (∀ a, ∃ t, MeetsOwn z owner C a t) ∧
        ∀ t : ι → V → G, (∀ a, t a z = 0 ∧ MeetsOwn z owner C a (t a)) →
          ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s ∧
            Set.EqOn s (fun v => t (owner v) v) Wᶜ := by
  have hC' : ∀ i j, C i j ≠ ⊤ → IsLocalPair z owner i j := fun i j h => (hC i j h).2.2
  constructor
  · intro h
    obtain ⟨h₁, h₂⟩ := (isDecoupling_iff_merge (D := C) hC').mp ⟨hC', h.consistent, fun _ h => h⟩
    exact ⟨h₁, fun t ht => h.exists_eqOn _ (h₂ t ht)⟩
  · rintro ⟨h₁, h₂⟩
    have h₃ := (isDecoupling_iff_merge (D := fun _ _ => ⊤) hC').mpr ⟨h₁, fun t _ =>
      isFeasiblePotential_distanceGraph_iff.mpr (by simp)⟩
    refine ⟨hC, h₃.consistent, fun s hs => ?_⟩
    obtain ⟨t, ht, hts⟩ := h₂ (fun _ v => s v + -s z) fun a => ⟨add_neg_cancel _,
      fun i j _ _ => isFeasiblePotential_distanceGraph_iff.mp
        ((isFeasiblePotential_add_const_iff _).mpr hs) i j⟩
    refine ⟨fun v => t v + s z, (isFeasiblePotential_add_const_iff _).mpr ht, fun v hv => ?_⟩
    simpa using congrArg (· + s z) (hts hv)

/-- **A network has a relative decoupling exactly when it has a schedule.** The time-points may be
infinitely many. -/
theorem exists_isRelativeDecoupling_iff (hz : z ∉ W) :
    (∃ C, IsRelativeDecoupling z owner W D C) ↔
      ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s := by
  classical
  constructor
  · rintro ⟨C, hC⟩
    obtain ⟨s, hs⟩ := hC.consistent
    exact (hC.exists_eqOn s hs).imp fun _ h => h.1
  · intro h
    obtain ⟨C, hC⟩ := (exists_isDecoupling_iff (z := z) (owner := fun v : V => v)).mpr h
    have := hC.isRelativeDecoupling (W := W) hz fun i hi j hj _ e => hj (e ▸ hi)
    exact ⟨_, fun i j hij => ⟨(this.isLocalPair i j hij).1, (this.isLocalPair i j hij).2.1,
      (this.isLocalPair i j hij).2.2.imp_right (.imp_right (congrArg owner))⟩, this.consistent,
      this.exists_eqOn⟩

/-! ### Bounds for the shared time-points -/

variable [DecidableEq V]

omit [DecidableEq V] in
/-- Distances stay closed when paths through a new arc from `u` to `v` are taken into account. -/
private theorem triangle_min_through {d : V → V → WithTop G} (tri : ∀ i j k, d i j ≤ d i k + d k j)
    {u v : V} {c : WithTop G} (hc : 0 ≤ c + d v u) (i j k : V) :
    min (d i j) (d i u + c + d v j) ≤
      min (d i k) (d i u + c + d v k) + min (d k j) (d k u + c + d v j) := by
  rcases min_choice (d i k) (d i u + c + d v k) with e₁ | e₁ <;>
    rcases min_choice (d k j) (d k u + c + d v j) with e₂ | e₂ <;> rw [e₁, e₂]
  · exact (min_le_left _ _).trans (tri i j k)
  · refine (min_le_right _ _).trans ?_
    rw [← add_assoc, ← add_assoc]
    exact add_le_add_left (add_le_add_left (tri i u k) _) _
  · refine (min_le_right _ _).trans ?_
    rw [add_assoc (d i u + c)]
    exact add_le_add_right (tri v j k) _
  · refine (min_le_right _ _).trans ?_
    calc d i u + c + d v j ≤ d i u + c + d v j + (c + d v u) := le_add_of_nonneg_right hc
      _ ≤ d i u + c + d v j + (c + (d v k + d k u)) := by gcongr; exact tri v u k
      _ = _ := by ac_rfl

/-- Times outside `W` that meet the old distances, and those through the new constraint, extend to a
schedule of the network with that constraint. -/
private theorem exists_eqOn_tightenArc (hks : ∀ v, v ∈ ks) (hD : close D ks = .inr D') {u v : V}
    {δ : G} (hδ : 0 ≤ δ + zeroDiag D' v u) {s : V → G}
    (h₁ : ∀ i ∉ W, ∀ j ∉ W, i ≠ j → (s j : WithTop G) ≤ s i + D' i j)
    (h₂ : ∀ i ∉ W, ∀ j ∉ W, i ≠ j → (s j : WithTop G) ≤
      s i + (zeroDiag D' i u + δ + zeroDiag D' v j)) :
    ∃ t, (distanceGraph (tightenArc D u v δ)).IsFeasiblePotential (fun _ => True) t ∧
      Set.EqOn t s Wᶜ := by
  have hd := isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks hD
  have hM := close_eq_inr_self (triangle_min_through hd.tri hδ) ks
  obtain ⟨t, ht, hts⟩ := exists_isFeasiblePotential_eqOn_of_close_eq_inr hks hM (S := Wᶜ) (t := s)
    fun i hi j hj hij => by
      rw [← min_add_add_left, zeroDiag_of_ne _ hij]
      exact le_min (h₁ i hi j hj hij) (h₂ i hi j hj hij)
  refine ⟨t, isFeasiblePotential_distanceGraph_iff.mpr fun i j =>
    (isFeasiblePotential_distanceGraph_iff.mp ht i j).trans (add_le_add_right ?_ _), hts⟩
  exact (le_tightenArc_iff (M := fun i j => min (zeroDiag D' i j)
    (zeroDiag D' i u + δ + zeroDiag D' v j))).mpr
    ⟨fun i j => (min_le_left _ _).trans (hd.le i j),
      (min_le_right _ _).trans (by simp [zeroDiag])⟩ i j

/-- **Which constraints keep a relative decoupling**: let `D'` and `C'` be the closed matrices of
`D` and of a relative decoupling `C`. After adding `t v ≤ t u + δ` to `D`, `C` is still a relative
decoupling exactly when the new constraint closes no negative cycle, and no path through it between
two points outside `W` is shorter than their distance in `C`.

[Hunsberger2003], Theorem 18, compares with the distances in `D` instead; see
`IsRelativeDecoupling.tightenArc_iff_of_le`. -/
theorem IsRelativeDecoupling.tightenArc_iff [Nontrivial G] (h : IsRelativeDecoupling z owner W D C)
    (hks : ∀ v, v ∈ ks) (hD : close D ks = .inr D') (hC : close C ks = .inr C') {u v : V} {δ : G} :
    IsRelativeDecoupling z owner W (tightenArc D u v δ) C ↔
      0 ≤ δ + zeroDiag D' v u ∧ ∀ i ∉ W, ∀ j ∉ W, i ≠ j →
        C' i j ≤ zeroDiag D' i u + δ + zeroDiag D' v j := by
  have key : ∀ {t : V → G}, (distanceGraph D).IsFeasiblePotential (fun _ => True) t →
      ∀ i j, (t j : WithTop G) ≤ t i + zeroDiag D' i j := fun ht =>
    isFeasiblePotential_distanceGraph_iff.mp
      ((isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks hD).isFeasiblePotential_iff.mp ht)
  constructor
  · intro h'
    constructor
    · obtain ⟨s, hs⟩ := h'.consistent
      obtain ⟨t, ht, -⟩ := h'.exists_eqOn s hs
      obtain ⟨ht, hle⟩ := isFeasiblePotential_tightenArc_iff.mp ht
      refine WithTop.le_of_add_le_add_left (WithTop.coe_ne_top (a := t u)) ?_
      rw [add_zero, ← add_assoc]
      exact (key ht v u).trans (add_le_add_left (by exact_mod_cast hle) _)
    · intro i hi j hj hij
      refine (le_of_forall_isFeasiblePotential_of_close_eq_inr hks hC
        (M := tightenArc (fun _ _ => ⊤) i j
          (zeroDiag D' i u + (δ : WithTop G) + zeroDiag D' v j))
        (fun s hs => isFeasiblePotential_distanceGraph_iff.mpr fun a b => ?_) hij).trans
        (tightenArc_apply_le _ _ _ _)
      by_cases hab : a = i ∧ b = j
      swap
      · simp [tightenArc, hab]
      obtain ⟨rfl, rfl⟩ := hab
      obtain ⟨t, ht, hts⟩ := h'.exists_eqOn s hs
      obtain ⟨ht, hle⟩ := isFeasiblePotential_tightenArc_iff.mp ht
      rw [← hts hi, ← hts hj, tightenArc, ite_eq_left ⟨rfl, rfl⟩, min_eq_right le_top,
        ← add_assoc, ← add_assoc]
      refine (key ht v b).trans (add_le_add_left ?_ _)
      refine (WithTop.coe_le_coe.mpr hle).trans ?_
      rw [WithTop.coe_add]
      exact add_le_add_left (key ht a u) _
  · rintro ⟨hδ, H⟩
    refine ⟨h.isLocalPair, h.consistent, fun s hs => exists_eqOn_tightenArc hks hD hδ
      (h.le_add_of_close hD hs) fun i hi j hj hij => ?_⟩
    exact (isFeasiblePotential_distanceGraph_iff.mp
      ((isFeasiblePotential_iff_of_close_eq_inr hC).mpr hs) i j).trans
      (add_le_add_right (H i hi j hj hij) _)

/-- **The Lambda Bounds suffice** ([Hunsberger2003], Theorem 18, p. 905): a relative decoupling of
`D` remains one after adding `t v ≤ t u + δ` to `D`, if this closes no negative cycle and shortens
no distance in `D` between two points outside `W`. -/
theorem isRelativeDecoupling_tightenArc (h : IsRelativeDecoupling z owner W D C)
    (hks : ∀ v, v ∈ ks) (hD : close D ks = .inr D') {u v : V} {δ : G}
    (hδ : 0 ≤ δ + zeroDiag D' v u) (H : ∀ i ∉ W, ∀ j ∉ W, i ≠ j →
      D' i j ≤ zeroDiag D' i u + δ + zeroDiag D' v j) :
    IsRelativeDecoupling z owner W (tightenArc D u v δ) C :=
  ⟨h.isLocalPair, h.consistent, fun _ hs => exists_eqOn_tightenArc hks hD hδ
    (h.le_add_of_close hD hs) fun i hi j hj hij =>
      (h.le_add_of_close hD hs i hi j hj hij).trans (add_le_add_right (H i hi j hj hij) _)⟩

/-- **The Lambda Bounds** ([Hunsberger2003], Definition 17 and Theorem 18, p. 905): let `C` be a
relative decoupling of `D` whose constraints `D` implies. It remains one after adding
`t v ≤ t u + δ` to `D` exactly when this closes no negative cycle and shortens no distance in `D`
between two points outside `W`.

The source does not state the assumption `hDC` that `D` implies `C`. It is only needed for the
bounds to be necessary (`isRelativeDecoupling_tightenArc`); the examples show that it cannot be
dropped. -/
theorem IsRelativeDecoupling.tightenArc_iff_of_le [Nontrivial G]
    (h : IsRelativeDecoupling z owner W D C) (hks : ∀ v, v ∈ ks) (hD : close D ks = .inr D')
    (hDC : ∀ i j, i ≠ j → D' i j ≤ C i j) {u v : V} {δ : G} :
    IsRelativeDecoupling z owner W (tightenArc D u v δ) C ↔
      0 ≤ δ + zeroDiag D' v u ∧ ∀ i ∉ W, ∀ j ∉ W, i ≠ j →
        D' i j ≤ zeroDiag D' i u + δ + zeroDiag D' v j := by
  refine ⟨fun h' => ?_, fun ⟨hδ, H⟩ => isRelativeDecoupling_tightenArc h hks hD hδ H⟩
  obtain ⟨C', hC⟩ := (exists_isFeasiblePotential_iff_close_eq_inr hks).mp h.consistent
  obtain ⟨hδ, H⟩ := (h.tightenArc_iff hks hD hC).mp h'
  refine ⟨hδ, fun i hi j hj hij => le_trans ?_ (H i hi j hj hij)⟩
  refine le_of_forall_isFeasiblePotential_of_close_eq_inr hks hD (fun s hs => ?_) hij
  rw [isFeasiblePotential_iff_of_close_eq_inr hC, isFeasiblePotential_distanceGraph_iff]
  rw [← isFeasiblePotential_iff_of_close_eq_inr hD, isFeasiblePotential_distanceGraph_iff] at hs
  intro i j
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨r, hr⟩ := h.consistent
    refine le_add_of_nonneg_right (WithTop.le_of_add_le_add_left (WithTop.coe_ne_top (a := r i)) ?_)
    simpa using isFeasiblePotential_distanceGraph_iff.mp hr i i
  · exact (hs i j).trans (add_le_add_right (hDC i j hij) _)

/-! ### The Lambda Bounds -/

section LambdaBounds

variable {V G : Type*} [AddCommMonoid G] [LinearOrder G] [IsOrderedAddMonoid G]
  {W : Set V} [DecidablePred (· ∈ W)] {D d e f : V → V → WithTop G}

/-- The entries of `D` into points of `W`. -/
@[expose] def intoPoints (W : Set V) [DecidablePred (· ∈ W)] (D : V → V → WithTop G) :
    V → V → WithTop G := fun i j => if j ∈ W then D i j else ⊤

/-- The entries of `D` out of points of `W`. -/
@[expose] def outOfPoints (W : Set V) [DecidablePred (· ∈ W)] (D : V → V → WithTop G) :
    V → V → WithTop G := fun i j => if i ∈ W then D i j else ⊤

/-- A walk to a point of `W` splits at its last point outside `W`, if it has one. -/
private theorem exists_last_outside (hd : IsShortestDistanceMatrix D d)
    (he : IsShortestDistanceMatrix (intoPoints W D) e) {u : V} (hu : u ∈ W) :
    ∀ {x : V} {p}, (distanceGraph D).IsWalk (fun _ => True) x u p →
      (∃ i ∉ W, d x i + e i u ≤ ((distanceGraph D).walkWeight p : G)) ∨
        x ∈ W ∧ e x u ≤ ((distanceGraph D).walkWeight p : G)
  | _, [], h => by
    obtain rfl : _ = u := h
    exact .inr ⟨hu, by simp [he.self]⟩
  | _, ⟨⟨x, y⟩, hxy⟩ :: p, ⟨rfl, _, hp⟩ => by
    rw [ArcGraph.walkWeight_cons, WithTop.coe_add, coe_distanceGraph_weight]
    rcases exists_last_outside hd he hu hp with ⟨i, hi, h⟩ | ⟨hy, h⟩
    · refine .inl ⟨i, hi, ((add_le_add_left ((hd.tri x i y).trans
        (add_le_add_left (hd.le x y) _)) _).trans_eq (add_assoc _ _ _)).trans
        (add_le_add_right h _)⟩
    · have h' : e x u ≤ D x y + ((distanceGraph D).walkWeight p : G) :=
        (he.tri x u y).trans (add_le_add ((he.le x y).trans_eq (by
          simp only [intoPoints]; exact ite_eq_left hy)) h)
      by_cases hx : x ∈ W
      · exact .inr ⟨hx, h'⟩
      · exact .inl ⟨x, hx, by
          change d x x + e x u ≤ _
          rwa [hd.self, zero_add]⟩

/-- A walk from a point of `W` out of it splits at its first point outside `W`. -/
private theorem exists_first_outside (hd : IsShortestDistanceMatrix D d)
    (hf : IsShortestDistanceMatrix (outOfPoints W D) f) {y : V} (hy : y ∉ W) :
    ∀ {x : V} {p}, x ∈ W → (distanceGraph D).IsWalk (fun _ => True) x y p →
      ∃ j ∉ W, f x j + d j y ≤ ((distanceGraph D).walkWeight p : G)
  | _, [], hx, h => absurd hx ((show _ = y from h) ▸ hy)
  | _, ⟨⟨x, u⟩, hxu⟩ :: p, hx, ⟨rfl, _, hp⟩ => by
    rw [ArcGraph.walkWeight_cons, WithTop.coe_add, coe_distanceGraph_weight]
    have h₁ : f x u ≤ D x u := (hf.le x u).trans_eq (by
      simp only [outOfPoints]; exact ite_eq_left hx)
    by_cases hu : u ∈ W
    · obtain ⟨j, hj, h⟩ := exists_first_outside hd hf hy hu hp
      exact ⟨j, hj, ((add_le_add_left ((hf.tri x j u).trans
        (add_le_add_left h₁ _)) _).trans_eq (add_assoc _ _ _)).trans (add_le_add_right h _)⟩
    · exact ⟨u, hu, add_le_add h₁ (hd.le_walkWeight hp)⟩

/-- Bounds with the distances along any paths are the bounds with paths inside `W`. -/
private theorem lambdaBounds_iff (hd : IsShortestDistanceMatrix D d)
    (he : IsShortestDistanceMatrix (intoPoints W D) e)
    (hf : IsShortestDistanceMatrix (outOfPoints W D) f) {u v : V} {δ : WithTop G}
    (hδ : 0 ≤ δ + d v u) :
    (∀ i ∉ W, ∀ j ∉ W, i ≠ j → d i j ≤ d i u + δ + d v j) ↔
      ∀ i ∉ W, ∀ j ∉ W, d i j ≤ e i u + δ + f v j := by
  have hde := hd.toIsDistanceMatrix.le_of_isRealizedByWalks (fun i j => (hd.le i j).trans (by
    unfold intoPoints; split_ifs <;> simp)) he.walk
  have hdf := hd.toIsDistanceMatrix.le_of_isRealizedByWalks (fun i j => (hd.le i j).trans (by
    unfold outOfPoints; split_ifs <;> simp)) hf.walk
  constructor
  · intro H i hi j hj
    refine le_trans ?_ (add_le_add (add_le_add_left (hde i u) δ) (hdf v j))
    by_cases hij : i = j
    · subst hij
      rw [hd.self]
      calc 0 ≤ δ + d v u := hδ
        _ ≤ δ + (d v i + d i u) := add_le_add_right (hd.tri v u i) _
        _ = _ := by ac_rfl
    · exact H i hi j hj hij
  · intro H i hi j hj _
    obtain ⟨i', hi', h₁⟩ : ∃ i' ∉ W, d i i' + e i' u ≤ d i u := by
      by_cases hu : u ∈ W
      · cases h : d i u with
        | top => exact ⟨i, hi, le_top⟩
        | coe w =>
          obtain ⟨p, hp, rfl⟩ := hd.walk i u w h
          rcases exists_last_outside hd he hu hp with ⟨i', hi', h⟩ | ⟨h, -⟩
          · exact ⟨i', hi', h⟩
          · exact absurd h hi
      · exact ⟨u, hu, by simp [he.self]⟩
    obtain ⟨j', hj', h₂⟩ : ∃ j' ∉ W, f v j' + d j' j ≤ d v j := by
      by_cases hv : v ∈ W
      · cases h : d v j with
        | top => exact ⟨j, hj, le_top⟩
        | coe w =>
          obtain ⟨p, hp, rfl⟩ := hd.walk v j w h
          obtain ⟨j', hj', h⟩ := exists_first_outside hd hf hj hv hp
          exact ⟨j', hj', h⟩
      · exact ⟨v, hv, by simp [hf.self]⟩
    calc d i j ≤ d i i' + (d i' j' + d j' j) :=
          (hd.tri i j i').trans (add_le_add_right (hd.tri i' j j') _)
      _ ≤ d i i' + ((e i' u + δ + f v j') + d j' j) := by
          gcongr; exact H i' hi' j' hj'
      _ = (d i i' + e i' u) + δ + (f v j' + d j' j) := by ac_rfl
      _ ≤ _ := by gcongr

end LambdaBounds

/-- **The Lambda Bounds** ([Hunsberger2003], Definition 17 and Theorem 18, p. 905): the bounds of
`IsRelativeDecoupling.tightenArc_iff_of_le` with the source's distances. Those to `u` are along
paths whose arcs all end in `W`, and those from `v` along paths whose arcs all begin in `W`. If `u`
is not in `W`, then `e i u = ⊤` unless `i = u`, so only `i = u` matters, and likewise for `v`. These
are the source's cases with an endpoint of the new constraint outside `W`. The source takes the
maximum of `d i j - e i u - f v j`; here this is an inequality for each `i` and `j`, because
distances can be `⊤`. -/
theorem IsRelativeDecoupling.tightenArc_iff_lambdaBounds [Nontrivial G] [Finite V]
    [DecidablePred (· ∈ W)]
    (h : IsRelativeDecoupling z owner W D C) {d e f : V → V → WithTop G}
    (hd : IsShortestDistanceMatrix D d) (hDC : ∀ i j, i ≠ j → d i j ≤ C i j)
    (he : IsShortestDistanceMatrix (intoPoints W D) e)
    (hf : IsShortestDistanceMatrix (outOfPoints W D) f) {u v : V} {δ : G} :
    IsRelativeDecoupling z owner W (tightenArc D u v δ) C ↔
      0 ≤ δ + d v u ∧ ∀ i ∉ W, ∀ j ∉ W, d i j ≤ e i u + δ + f v j := by
  have := Fintype.ofFinite V
  have hks : ∀ v : V, v ∈ Finset.univ.toList := by simp
  obtain ⟨D', hD⟩ := (exists_isFeasiblePotential_iff_close_eq_inr hks).mp
    (exists_isShortestDistanceMatrix_iff.mp ⟨d, hd⟩)
  obtain rfl : zeroDiag D' = d :=
    (isShortestDistanceMatrix_zeroDiag_of_close_eq_inr hks hD).unique hd
  rw [h.tightenArc_iff_of_le hks hD fun i j hij => zeroDiag_of_ne D' hij ▸ hDC i j hij]
  refine and_congr_right fun hδ => (Iff.trans ?_ (lambdaBounds_iff hd he hf hδ))
  exact forall₂_congr fun i _ => forall₂_congr fun j _ => forall_congr' fun hij => by
    rw [zeroDiag_of_ne D' hij]

/-! ### The program -/

section Program

variable {n : ℕ} {z : Fin n} {owner : Fin n → ι} [DecidableEq ι] {W : Set (Fin n)}
  [DecidablePred (· ∈ W)] {D C : Fin n → Fin n → WithTop G} {pick : Fin n → Fin n → G}

/-- The owner of a time-point outside `W`, and `none` for the points of `W`. -/
private def ownerOutside (owner : V → ι) (W : Set V) [DecidablePred (· ∈ W)] (v : V) : Option ι :=
  if v ∈ W then none else some (owner v)

/-- **Greedy relative decoupling**: close `D`, drop the entries at `W`, find an ordinary decoupling
with `decouple`, and drop what it says about `W`. The result is `none` when `D` does not close, or
when `W` contains the reference time-point `z`, which the source does not allow.
`pick i j` is the preferred new distance from `i` to `z`.

[Hunsberger2003], Theorem 16 and Figure 11, pp. 904-905, also runs the algorithm for ordinary
decouplings, on `D` with some of the entries of its closed matrix added. -/
def relativeDecouple (z : Fin n) (owner : Fin n → ι) (W : Set (Fin n))
    [DecidablePred (· ∈ W)] (pick : Fin n → Fin n → G) (D : Fin n → Fin n → WithTop G) :
    Option (Fin n → Fin n → WithTop G) :=
  if z ∈ W then none else
  match close D (List.finRange n) with
  | .inl _ => none
  | .inr E => (decouple z (ownerOutside owner W) pick (dropPoints W E)).map (dropPoints W)

omit [DecidableEq ι] in
private theorem isLocalPair_ownerOutside {i j : Fin n} (hi : i ∉ W) (hj : j ∉ W) :
    IsLocalPair z (ownerOutside owner W) i j ↔ IsLocalPair z owner i j := by
  simp [IsLocalPair, ownerOutside, hi, hj]

/-- **The program is sound** ([Hunsberger2003], Theorem 16, p. 904): its output is a relative
decoupling, whatever the choices `pick`. -/
theorem isRelativeDecoupling_of_relativeDecouple_eq_some
    (h : relativeDecouple z owner W pick D = some C) : IsRelativeDecoupling z owner W D C := by
  have hz : z ∉ W := fun hz => by simp [relativeDecouple, hz] at h
  rw [relativeDecouple, ite_eq_right hz] at h
  cases hE : close D (List.finRange n) with
  | inl k => simp [hE] at h
  | inr E =>
    simp only [hE, Option.map_eq_some_iff] at h
    obtain ⟨C₀, h₀, rfl⟩ := h
    have h₁ := (isDecoupling_of_decouple_eq_some h₀).isRelativeDecoupling hz fun i hi j hj _ => by
      simp [ownerOutside, hi, hj]
    refine ⟨fun i j hij => ?_, h₁.consistent, fun s hs => ?_⟩
    · obtain ⟨hi, hj, hl⟩ := h₁.isLocalPair i j hij
      exact ⟨hi, hj, (isLocalPair_ownerOutside hi hj).mp hl⟩
    · obtain ⟨t, ht, hts⟩ := h₁.exists_eqOn s hs
      obtain ⟨u, hu, hut⟩ := exists_isFeasiblePotential_eqOn_of_close_eq_inr List.mem_finRange hE
        (S := Wᶜ) (t := t) fun i hi j hj _ => isFeasiblePotential_dropPoints_iff.mp ht i hi j hj
      exact ⟨u, hu, hut.trans hts⟩

/-- **The program is complete**: if `z ∉ W`, it has an output exactly when the network has a
schedule, and so (`exists_isRelativeDecoupling_iff`) when it has a relative decoupling. -/
theorem isSome_relativeDecouple_iff :
    (relativeDecouple z owner W pick D).isSome ↔
      z ∉ W ∧ ∃ s, (distanceGraph D).IsFeasiblePotential (fun _ => True) s := by
  by_cases hz : z ∈ W
  · simp [relativeDecouple, hz]
  rw [relativeDecouple, ite_eq_right hz, and_iff_right hz]
  cases hE : close D (List.finRange n) with
  | inl k => simp [exists_isFeasiblePotential_iff_close_eq_inr List.mem_finRange, hE]
  | inr E =>
    have hD := (exists_isFeasiblePotential_iff_close_eq_inr List.mem_finRange).mpr ⟨E, hE⟩
    simp only [Option.isSome_map, isSome_decouple_iff, hD, iff_true]
    obtain ⟨s, hs⟩ := hD
    exact ⟨s, isFeasiblePotential_dropPoints_iff.mpr fun i _ j _ =>
      isFeasiblePotential_distanceGraph_iff.mp
        ((isFeasiblePotential_iff_of_close_eq_inr hE).mpr hs) i j⟩

/-- **Every relative decoupling is within an output** if `z ∉ W`: for each one there are choices for
which the output allows all its schedules. For `z ∈ W` there is no output, but there can be a
relative decoupling, as an example shows. This is not in the source. -/
theorem IsRelativeDecoupling.exists_relativeDecouple_eq_some (hz : z ∉ W)
    (h : IsRelativeDecoupling z owner W D C) :
    ∃ pick C₁, relativeDecouple z owner W pick D = some C₁ ∧
      ∀ s, (distanceGraph C).IsFeasiblePotential (fun _ => True) s →
        (distanceGraph C₁).IsFeasiblePotential (fun _ => True) s := by
  obtain ⟨s, hs⟩ := h.consistent
  obtain ⟨t, ht, -⟩ := h.exists_eqOn s hs
  obtain ⟨E, hE⟩ := (exists_isFeasiblePotential_iff_close_eq_inr List.mem_finRange).mp ⟨t, ht⟩
  obtain ⟨-, h₁⟩ := (isRelativeDecoupling_iff_of_close_eq_inr List.mem_finRange hE).mp h
  have h₂ : IsDecoupling z (ownerOutside owner W) (dropPoints W E) C :=
    ⟨fun i j hij => by
      obtain ⟨hi, hj, hl⟩ := h.isLocalPair i j hij
      exact (isLocalPair_ownerOutside hi hj).mpr hl, h₁.consistent, h₁.isFeasiblePotential⟩
  obtain ⟨pick, C₁, hC₁, hle⟩ := h₂.exists_decouple_eq_some
  exact ⟨pick, dropPoints W C₁, by simp [relativeDecouple, hz, hE, hC₁], fun s hs =>
    isFeasiblePotential_dropPoints_iff.mpr fun i _ j _ =>
      isFeasiblePotential_distanceGraph_iff.mp (hle s hs) i j⟩

end Program

/-! ### Examples

Agent `false` owns time-point `1`, agent `true` owns `2`, and `3` is left out. The times of `1` and
`2` are at least `0` and at most `4` after the reference time-point `0`, and `t 1 ≤ t 3 ≤ t 2`. -/

private def through : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![⊤, 4, 4, ⊤], ![0, ⊤, ⊤, ⊤], ![0, ⊤, ⊤, 0], ![⊤, 0, ⊤, ⊤]]

private def throughOwner : Fin 4 → Bool := ![false, false, true, false]

/-! With the preference `-2`, agent `false` keeps `t 1 ≤ 2` and agent `true` keeps `2 ≤ t 2`.
Time-point `3` can then be put anywhere between their choices. -/

private def throughDecoupled : Fin 4 → Fin 4 → WithTop ℤ :=
  ![![2, 2, 4, ⊤], ![0, 2, ⊤, ⊤], ![((-2 : ℤ) : WithTop ℤ), ⊤, 2, ⊤], ![⊤, ⊤, ⊤, ⊤]]

private theorem relativeDecouple_through :
    relativeDecouple 0 throughOwner {3} (fun _ _ => -2) through = some throughDecoupled := by
  decide +kernel

private example : IsRelativeDecoupling 0 throughOwner {3} through throughDecoupled :=
  isRelativeDecoupling_of_relativeDecouple_eq_some relativeDecouple_through

/-! The reference time-point cannot be left out. If two agents own `1` and `2`, and `t 2 ≤ t 1`,
then no constraint within one agent's part can enforce this without `0`. -/

private def noReference : Fin 3 → Fin 3 → WithTop ℤ := ![![⊤, ⊤, ⊤], ![⊤, ⊤, 0], ![⊤, ⊤, ⊤]]

private example : relativeDecouple 0 id {0} (fun _ _ => 0) noReference = none ∧
    (relativeDecouple 0 id ∅ (fun _ _ => 0) noReference).isSome := by
  decide +kernel

/-- With `z ∈ W` there can be a relative decoupling, but the program has no output. -/
private example : IsRelativeDecoupling (0 : Fin 1) id {0}
      (fun _ _ => (⊤ : WithTop ℤ)) (fun _ _ => ⊤) ∧
    relativeDecouple (0 : Fin 1) id {0} (fun _ _ => (0 : ℤ)) (fun _ _ => ⊤) = none :=
  ⟨⟨by simp, ⟨0, isFeasiblePotential_distanceGraph_iff.mpr (by simp)⟩,
    fun s hs => ⟨s, hs, fun _ _ => rfl⟩⟩, by decide +kernel⟩

/-! An ordinary decoupling with these choices, where a third agent owns `3`, fixes `t 3` at `2`. -/

private example : ∃ C, decouple 0 ![0, 0, 1, 2] (fun _ _ => -2) through = some C ∧
    C 0 3 = 2 ∧ C 3 0 = ((-2 : ℤ) : WithTop ℤ) := by
  refine ⟨![![0, 2, 4, 2], ![0, 2, ⊤, ⊤], ![((-2 : ℤ) : WithTop ℤ), ⊤, 2, ⊤],
    ![((-2 : ℤ) : WithTop ℤ), ⊤, ⊤, 0]], ?_, rfl, rfl⟩
  decide +kernel

/-! Dropping the entries at `3` before closing the matrix loses that `t 1 ≤ t 2`: the times
`t 1 = 4` and `t 2 = 0` meet the other entries, but no time for `3` completes them. -/

private example : ¬ IsRelativeDecoupling 0 throughOwner {3} through (dropPoints {3} through) :=
  fun h => by
    obtain ⟨t, ht, hts⟩ := h.exists_eqOn ![0, 4, 0, 0]
      (isFeasiblePotential_distanceGraph_iff.mpr (by decide))
    rw [isFeasiblePotential_distanceGraph_iff] at ht
    have h₁ : t 1 = 4 := hts (by decide)
    have h₂ : t 2 = 0 := hts (by decide)
    have h₃ : t 1 ≤ t 3 := by simpa [through] using ht 3 1
    have h₄ : t 3 ≤ t 2 := by simpa [through] using ht 2 3
    omega

/-! A constraint that breaks the Lambda Bounds without harm. The network `slack` says `-3 ≤ t 1 ≤ 3`
and `-1 ≤ t 2 ≤ 3`, and the agent of `1` has settled on `1 ≤ t 1 ≤ 3`. Adding `t 2 ≤ t 1 - 2` to
`slack` raises the least time of `1` from `-3` to `1`, which the agent keeps anyway. -/

private def slack : Fin 3 → Fin 3 → WithTop ℤ := ![![⊤, 3, 3], ![3, ⊤, ⊤], ![1, ⊤, ⊤]]

private def slackDecoupled : Fin 3 → Fin 3 → WithTop ℤ :=
  ![![⊤, 3, ⊤], ![((-1 : ℤ) : WithTop ℤ), ⊤, ⊤], ![⊤, ⊤, ⊤]]

private example : IsRelativeDecoupling 0 (fun _ => ()) {2} slack slackDecoupled ∧
    IsRelativeDecoupling 0 (fun _ => ()) {2} (tightenArc slack 1 2 (-2)) slackDecoupled ∧
    ∃ D', close slack [0, 1, 2] = .inr D' ∧ ¬ D' 1 0 ≤ ((-2 : ℤ) : WithTop ℤ) + D' 2 0 := by
  have key : IsRelativeDecoupling 0 (fun _ => ()) {2} (tightenArc slack 1 2 (-2))
      slackDecoupled := by
    refine ⟨by decide, ⟨![0, 1, 0], isFeasiblePotential_distanceGraph_iff.mpr (by decide)⟩,
      fun s hs => ⟨![s 0, s 1, s 0 - 1], ?_, ?_⟩⟩
    · rw [isFeasiblePotential_distanceGraph_iff] at hs
      have h₁ : ((s 1 : ℤ) : WithTop ℤ) ≤ s 0 + (3 : ℤ) := hs 0 1
      have h₂ : ((s 0 : ℤ) : WithTop ℤ) ≤ s 1 + (-1 : ℤ) := hs 1 0
      norm_cast at h₁ h₂
      refine isFeasiblePotential_tightenArc_iff.mpr
        ⟨isFeasiblePotential_distanceGraph_iff.mpr fun i j => ?_, ?_⟩
      · have three : (3 : WithTop ℤ) = ((3 : ℤ) : WithTop ℤ) := rfl
        fin_cases i <;> fin_cases j <;>
          simp [slack, three, -WithTop.coe_ofNat] <;> norm_cast <;> omega
      · change s 0 - 1 ≤ s 1 + -2
        omega
    · intro v hv
      fin_cases v <;> simp_all
  refine ⟨⟨key.isLocalPair, key.consistent, fun s hs => (key.exists_eqOn s hs).imp fun t ht =>
    ⟨(isFeasiblePotential_tightenArc_iff.mp ht.1).1, ht.2⟩⟩, key, _, rfl, by decide +kernel⟩

end Cslib.Algorithms.TemporalNetworks
