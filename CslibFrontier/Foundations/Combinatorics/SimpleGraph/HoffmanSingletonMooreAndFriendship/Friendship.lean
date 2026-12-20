/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.MooreBoundsAndStronglyRegular

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.StronglyRegularRationality
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Erdős–Rényi–Sós Friendship Theorem and Windmill Graphs

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) proof of the Erdős–Rényi–Sós (1966)
Friendship Theorem characterizing finite nonempty friendship graphs as odd-order windmill graphs,
paired with canonical `t`-blade windmill constructions `windmillGraph t`.

## Main definitions

* `Cslib.Combinatorics.MooreAndFriendship.IsFriendshipGraph`: every two distinct vertices have a
  unique common neighbor.
* `Cslib.Combinatorics.MooreAndFriendship.IsWindmillGraph`: existence of a universal hub vertex
  whose non-hub vertices all have degree `2`.
* `Cslib.Combinatorics.MooreAndFriendship.windmillGraph`: canonical `t`-blade windmill graph
  `Wd(3, t)` on `Fin (2 * t + 1)`.

## Main results

* `Cslib.Combinatorics.MooreAndFriendship.erdos_renyi_sos_friendship_iff`: a finite nonempty simple
  graph is a friendship graph if and only if it is a windmill graph.
* `Cslib.Combinatorics.MooreAndFriendship.IsFriendshipGraph.odd_card`: every finite nonempty
  friendship graph has odd vertex count.
* `Cslib.Combinatorics.MooreAndFriendship.isFriendshipGraph_windmillGraph`: `windmillGraph t` is a
  friendship graph for every `t : ℕ`.

## Implementation notes

* The proof factors out the two key structural steps of the forward direction:
  `degree_eq_of_nonadj_of_friendship` (distinct non-adjacent vertices have equal degree) and
  `isRegular_of_friendship_no_universal` (a friendship graph without a universal vertex is
  `k`-regular, hence `SRG(v, k, 1, 1)`).
* Tier 1 rationality (`IsStronglyRegular.rationality_and_multiplicity_integrality`) then rules out
  regular friendship graphs with `k ≥ 3` via `c ∣ 1` where `k = c² + 1` and `c ≥ 2`.
* The converse `isFriendshipGraph_of_isWindmillGraph` pairs non-hub vertices via their unique
  non-hub neighbor involution.

## References

* P. Erdős, A. Rényi, and V. T. Sós, *On a problem of graph theory* (1966).
* C. Godsil and G. Royle, *Algebraic Graph Theory* [GodsilRoyle2001].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.MooreAndFriendship

open scoped BigOperators

universe u

/-! ### 1. Friendship and windmill predicates -/

section Friendship

variable {V : Type u} [Fintype V]

/-- `G` is a friendship graph if every two distinct vertices have a unique common neighbor. -/
@[expose] def IsFriendshipGraph (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u w : V, u ≠ w → commonNeighborCard G u w = 1

/-- `G` is a windmill graph if it has a universal hub vertex `u` and every vertex `w ≠ u` has
degree `2`. -/
@[expose] def IsWindmillGraph (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ u : V, (∀ w : V, w ≠ u → G.Adj u w) ∧ ∀ w : V, w ≠ u → G.degree w = 2

private theorem IsFriendshipGraph.existsUnique_common {G : SimpleGraph V} [DecidableRel G.Adj]
    (hF : IsFriendshipGraph G) {u w : V} (hne : u ≠ w) :
    ∃! z : V, G.Adj u z ∧ G.Adj w z := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp (hF u w hne)
  have hz' : z ∈ Finset.univ.filter fun z => G.Adj u z ∧ G.Adj w z :=
    hz ▸ Finset.mem_singleton_self z
  exact ⟨z, (Finset.mem_filter.mp hz').2, fun y hy =>
    Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)⟩

private theorem neighborFinset_inter_universal [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {u : V} (huniv : ∀ w : V, w ≠ u → G.Adj u w) (w : V) :
    G.neighborFinset u ∩ G.neighborFinset w = (G.neighborFinset w).erase u := by
  ext z
  simp only [Finset.mem_inter, Finset.mem_erase, SimpleGraph.mem_neighborFinset]
  exact ⟨fun ⟨huz, hwz⟩ => ⟨huz.ne', hwz⟩, fun ⟨hzu, hwz⟩ => ⟨huniv z hzu, hwz⟩⟩

/-- In a friendship graph, `G.degree a ≤ G.degree b` for non-adjacent `a, b`. -/
private theorem degree_le_of_nonadj_of_friendship
    {G : SimpleGraph V} [DecidableRel G.Adj] (hF : IsFriendshipGraph G)
    {a b : V} (hnab : ¬ G.Adj a b) :
    G.degree a ≤ G.degree b := by
  classical
  have hex (x : G.neighborFinset a) : ∃ y : G.neighborFinset b, G.Adj x.val y.val := by
    obtain ⟨y, ⟨hxy, hby⟩, _⟩ := hF.existsUnique_common (u := x.val) (w := b)
      fun h => hnab (h ▸ (G.mem_neighborFinset a x).mp x.property)
    exact ⟨⟨y, (G.mem_neighborFinset b y).mpr hby⟩, hxy⟩
  choose f hf using hex
  simpa only [Fintype.card_coe, G.card_neighborFinset_eq_degree] using
    Fintype.card_le_of_injective f fun x₁ x₂ heq => Subtype.ext <| by
      have hby := (G.mem_neighborFinset b _).mp (f x₁).property
      obtain ⟨_, _, huniq⟩ := hF.existsUnique_common (u := a) (w := (f x₁).val)
        fun h => hnab (h ▸ hby).symm
      exact (huniq x₁.val ⟨(G.mem_neighborFinset a _).mp x₁.property, (hf x₁).symm⟩).trans
        (huniq x₂.val ⟨(G.mem_neighborFinset a _).mp x₂.property,
          (congrArg Subtype.val heq ▸ hf x₂).symm⟩).symm

/-- In a friendship graph, any two non-adjacent vertices have equal degree. -/
private theorem degree_eq_of_nonadj_of_friendship
    {G : SimpleGraph V} [DecidableRel G.Adj] (hF : IsFriendshipGraph G)
    {u w : V} (hnadj : ¬ G.Adj u w) :
    G.degree u = G.degree w :=
  le_antisymm (degree_le_of_nonadj_of_friendship hF hnadj)
    (degree_le_of_nonadj_of_friendship hF fun h => hnadj h.symm)

/-- A finite nonempty friendship graph with no universal vertex is regular of degree `k` with
`1 ≤ k` and `k + 1 < Fintype.card V`. -/
private theorem isRegular_of_friendship_no_universal [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hF : IsFriendshipGraph G)
    (huniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ G.Adj u w) :
    ∃ k : ℕ, G.IsRegularOfDegree k ∧ 1 ≤ k ∧ k + 1 < Fintype.card V := by
  classical
  obtain ⟨u₀⟩ := ‹Nonempty V›
  obtain ⟨w₀, hw₀_ne, hw₀_nadj⟩ := huniv u₀
  obtain ⟨z₀, ⟨hu₀z₀, _⟩, hz₀_uniq⟩ := hF.existsUnique_common hw₀_ne.symm
  have hdeg_ne : ∀ x ≠ z₀, G.degree x = G.degree u₀ := fun x hxz =>
    if hux : G.Adj u₀ x then
      (degree_eq_of_nonadj_of_friendship hF fun hwx => hxz (hz₀_uniq x ⟨hux, hwx⟩)).symm.trans
        (degree_eq_of_nonadj_of_friendship hF hw₀_nadj).symm
    else (degree_eq_of_nonadj_of_friendship hF hux).symm
  have hreg : G.IsRegularOfDegree (G.degree u₀) := fun x =>
    if hxz : x = z₀ then
      let ⟨y, hy_ne, hy_nadj⟩ := huniv x
      (degree_eq_of_nonadj_of_friendship hF hy_nadj).trans (hdeg_ne y (hxz ▸ hy_ne))
    else hdeg_ne x hxz
  exact ⟨G.degree u₀, hreg, MooreAndFriendship.one_le_degree_of_adj hu₀z₀,
    MooreAndFriendship.degree_add_one_lt_card_of_nonadj hw₀_ne hw₀_nadj⟩

/-- Every windmill graph is a friendship graph: non-hub vertices partition into blade pairs whose
only common neighbor with any other non-hub vertex is the hub. -/
private theorem isFriendshipGraph_of_isWindmillGraph
    {G : SimpleGraph V} [DecidableRel G.Adj] (hW : IsWindmillGraph G) :
    IsFriendshipGraph G := by
  classical
  obtain ⟨u, huniv, hdeg2⟩ := hW
  have hhub {w : V} (hw : w ≠ u) : (G.neighborFinset u ∩ G.neighborFinset w).card = 1 := by
    rw [neighborFinset_inter_universal huniv w,
      Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr (huniv w hw).symm),
      G.card_neighborFinset_eq_degree, hdeg2 w hw]
  intro x y hxy
  rw [MooreAndFriendship.commonNeighborCard_eq_card_inter]
  by_cases hxu : x = u
  · exact hxu ▸ hhub (hxu ▸ hxy.symm)
  · by_cases hyu : y = u
    · rw [hyu, Finset.inter_comm]
      exact hhub hxu
    · suffices G.neighborFinset x ∩ G.neighborFinset y = {u} by rw [this, Finset.card_singleton]
      refine Finset.eq_singleton_iff_unique_mem.mpr
        ⟨Finset.mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (huniv x hxu).symm,
          (G.mem_neighborFinset _ _).mpr (huniv y hyu).symm⟩, fun z hz => by_contra fun hzu => ?_⟩
      obtain ⟨hxz, hyz⟩ := Finset.mem_inter.mp hz
      have hle := Finset.card_le_card (Finset.insert_subset
        ((G.mem_neighborFinset z u).mpr (huniv z hzu).symm)
        (Finset.insert_subset
          ((G.mem_neighborFinset z x).mpr ((G.mem_neighborFinset x z).mp hxz).symm)
          (Finset.singleton_subset_iff.mpr
            ((G.mem_neighborFinset z y).mpr ((G.mem_neighborFinset y z).mp hyz).symm))))
      rw [G.card_neighborFinset_eq_degree, hdeg2 z hzu,
        Finset.card_insert_of_notMem (by simp [Ne.symm hxu, Ne.symm hyu]),
        Finset.card_pair hxy] at hle
      omega

/-- **Erdős–Rényi–Sós Friendship Theorem (1966):** a finite nonempty simple graph is a friendship
graph if and only if it is a windmill graph. -/
theorem erdos_renyi_sos_friendship_iff [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsFriendshipGraph G ↔ IsWindmillGraph G := by
  classical
  refine ⟨fun hF => ?_, isFriendshipGraph_of_isWindmillGraph⟩
  by_cases huniv : ∃ u : V, ∀ w : V, w ≠ u → G.Adj u w
  · -- Universal vertex case: every non-hub vertex has degree `2`.
    obtain ⟨u, hu⟩ := huniv
    refine ⟨u, hu, fun w hwu => ?_⟩
    have hc := hF u w hwu.symm
    rw [MooreAndFriendship.commonNeighborCard_eq_card_inter, neighborFinset_inter_universal hu w,
      Finset.card_erase_of_mem ((G.mem_neighborFinset w u).mpr (hu w hwu).symm),
      G.card_neighborFinset_eq_degree] at hc
    have := MooreAndFriendship.one_le_degree_of_adj (hu w hwu).symm
    omega
  · -- Non-universal case: `G` is `SRG(v, k, 1, 1)` with `k ≥ 3`, impossible by Tier 1 rationality.
    exfalso
    push Not at huniv
    obtain ⟨k, hreg, hk1, hkv⟩ := isRegular_of_friendship_no_universal hF huniv
    have hSRG : IsStronglyRegular G (Fintype.card V) k 1 1 :=
      ⟨rfl, hreg, fun u w hadj => hF u w hadj.ne, fun u w hne _ => hF u w hne⟩
    obtain ⟨_, hrect, _, _, _⟩ := hSRG.degree_mul_eq_and_compl hk1 hkv
    have hk3 : 3 ≤ k := by
      by_contra hlt3
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl <;> omega
    obtain ⟨_, hcases⟩ := hSRG.rationality_and_multiplicity_integrality hk1 hkv (by decide)
    rcases hcases with ⟨_, _, _, _, hlam1⟩ | ⟨d, mp, mm, _, _, _, hdsq, _, htr⟩
    · omega
    · simp only [srgDiscriminant, srgTraceOrth, Nat.cast_one, sub_self] at hdsq htr
      rcases Nat.even_or_odd d with ⟨c, rfl⟩ | ⟨c, rfl⟩
      · push_cast at hdsq htr
        have hc_sq : (k : ℤ) = (c : ℤ) ^ 2 + 1 := by linarith
        have h2 : (c : ℤ) * ((mp : ℤ) - (mm : ℤ)) = -((c : ℤ) ^ 2 + 1) := by linarith
        have hc_le1 : c ≤ 1 := Nat.le_of_dvd one_pos <| Int.natCast_dvd_natCast.mp
          ⟨(mm : ℤ) - (mp : ℤ) - (c : ℤ), by linear_combination h2⟩
        nlinarith
      · push_cast at hdsq
        have : (4 : ℤ) * ((c : ℤ) ^ 2 + c - k + 1) = -1 := by linear_combination hdsq
        omega

/-- Every finite nonempty friendship graph has odd order `Odd (Fintype.card V)`. -/
theorem IsFriendshipGraph.odd_card [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsFriendshipGraph G) :
    Odd (Fintype.card V) := by
  classical
  obtain ⟨u, huniv, hdeg2⟩ := (erdos_renyi_sos_friendship_iff G).mp hG
  have hnb : G.neighborFinset u = Finset.univ.erase u := Finset.ext fun w => by
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun h => h.ne', huniv w⟩
  have h2e := G.sum_degrees_eq_twice_card_edges
  rw [← Finset.insert_erase (Finset.mem_univ u), Finset.sum_insert (Finset.notMem_erase u _),
    ← G.card_neighborFinset_eq_degree, hnb,
    Finset.sum_congr rfl fun w hw => hdeg2 w (Finset.mem_erase.mp hw).1, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, smul_eq_mul] at h2e
  have := Fintype.card_pos (α := V)
  exact ⟨G.edgeFinset.card - (Fintype.card V - 1), by omega⟩

end Friendship

/-! ### 2. Canonical `t`-blade windmill realization -/

section Windmill

/-- Canonical `t`-blade windmill graph `Wd(3, t)` on `Fin (2 * t + 1)`. -/
@[expose] def windmillGraph (t : ℕ) : SimpleGraph (Fin (2 * t + 1)) where
  Adj u w := u ≠ w ∧ (u.val = 0 ∨ w.val = 0 ∨ (u.val - 1) / 2 = (w.val - 1) / 2)
  symm := ⟨fun _ _ h => ⟨h.left.symm, by
    rcases h.right with h0 | h0 | hdiv
    · exact Or.inr (Or.inl h0)
    · exact Or.inl h0
    · exact Or.inr (Or.inr hdiv.symm)⟩⟩
  loopless := ⟨fun _ h => h.left rfl⟩

/-- Computable decidable adjacency for `windmillGraph t`. -/
instance instDecidableRelWindmillGraphAdj (t : ℕ) : DecidableRel (windmillGraph t).Adj :=
  fun u w => inferInstanceAs
    (Decidable (u ≠ w ∧ (u.val = 0 ∨ w.val = 0 ∨ (u.val - 1) / 2 = (w.val - 1) / 2)))

/-- Every `windmillGraph t` (`t : ℕ`) is a friendship graph. -/
theorem isFriendshipGraph_windmillGraph (t : ℕ) :
    IsFriendshipGraph (windmillGraph t) := by
  refine (erdos_renyi_sos_friendship_iff (windmillGraph t)).mpr
    ⟨0, fun w hw0 => ⟨hw0.symm, Or.inl rfl⟩, fun w hw0 => ?_⟩
  have hw_pos : 1 ≤ w.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hw0)
  let p : Fin (2 * t + 1) :=
    ⟨if w.val % 2 = 1 then w.val + 1 else w.val - 1, by split_ifs <;> omega⟩
  have h0_ne_p : (0 : Fin (2 * t + 1)) ≠ p := fun h => by
    have hv : 0 = if w.val % 2 = 1 then w.val + 1 else w.val - 1 := congrArg Fin.val h
    split_ifs at hv
    omega
  have hnb : (windmillGraph t).neighborFinset w = {0, p} := by
    ext z
    rw [SimpleGraph.mem_neighborFinset]
    simp only [windmillGraph, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
      Fin.val_zero, p]
    split_ifs <;> omega
  rw [← (windmillGraph t).card_neighborFinset_eq_degree, hnb, Finset.card_pair h0_ne_p]

end Windmill

end Cslib.Combinatorics.MooreAndFriendship
