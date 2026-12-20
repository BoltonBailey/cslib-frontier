/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.MooreBoundsAndStronglyRegular
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.ZMod.Basic

import CslibFrontier.Foundations.Combinatorics.SimpleGraph.HoffmanSingletonMooreAndFriendship.StronglyRegularRationality
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Field.ZMod
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Hoffman–Singleton Theorem and Explicit Girth-5 Moore Graphs

Pure-Mathlib, strictly zero-`Real` (`assert_not_exists Real`) classification of girth-`5` Moore
graphs to degrees `k ∈ {2, 3, 7, 57}` (Hoffman–Singleton, 1960), together with explicit
constructions of `C_5` (`k = 2`), Kneser's Petersen graph `KG(5, 2)` (`k = 3`), and Robertson's
pentagon–pentagram Hoffman–Singleton graph (`k = 7`, `#V = 50`, `#E = 175`).

## Main definitions

* `Cslib.Combinatorics.MooreAndFriendship.IsMooreGraphGirthFive`: girth-`5` Moore graph predicate.
* `Cslib.Combinatorics.MooreAndFriendship.PetersenMooreVertex`,
  `Cslib.Combinatorics.MooreAndFriendship.petersenMooreGraph`: Kneser Petersen graph `KG(5, 2)`.
* `Cslib.Combinatorics.MooreAndFriendship.HoffmanSingletonVertex`,
  `Cslib.Combinatorics.MooreAndFriendship.hoffmanSingletonAdj`,
  `Cslib.Combinatorics.MooreAndFriendship.hoffmanSingletonGraph`: `50`-vertex Hoffman–Singleton
  graph.

## Main results

* `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_iff_isStronglyRegular`:
  equivalence between girth-`5` Moore graphs of degree `k` and `SRG(k ^ 2 + 1, k, 0, 1)` with
  `2 ≤ k`.
* `Cslib.Combinatorics.MooreAndFriendship.exists_isMooreGraphGirthFive_iff_local`: local
  characterization via triangle-freeness, no universal vertex, and unique common neighbors for
  distinct non-adjacent vertices.
* `Cslib.Combinatorics.MooreAndFriendship.hoffman_singleton_classification`: every girth-`5` Moore
  graph satisfies `k ∈ {2, 3, 7, 57}` and `#V ∈ {5, 10, 50, 3250}`.
* `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_cycleGraph_five`,
  `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_petersenMooreGraph`,
  `Cslib.Combinatorics.MooreAndFriendship.isMooreGraphGirthFive_hoffmanSingletonGraph`: explicit
  realizations for `k = 2, 3, 7`.

## Implementation notes

* The local characterization separates into two clean structural lemmas:
  `degree_eq_of_nonadj_of_local_moore` (distinct non-adjacent vertices have equal degree) and
  `degree_eq_two_of_adj_ne_degree_of_local_moore` (adjacent vertices of unequal degree would each
  have degree `2`), yielding regularity immediately.
* Verification of Robertson's `50`-vertex `hoffmanSingletonGraph` avoids brute-force `50 × 50`
  computation by factoring affine-line and pentagon/pentagram counting identities over `ZMod 5`
  (`hoffmanSingletonGraph_isRegular`, `hoffmanSingletonGraph_commonNeighborCard_inl_inr`,
  `hoffmanSingletonGraph_commonNeighborCard`).

## References

* A. J. Hoffman and R. R. Singleton, *On Moore graphs with diameters 2 and 3* (1960).
* C. Godsil and G. Royle, *Algebraic Graph Theory* [GodsilRoyle2001].
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.MooreAndFriendship

open scoped BigOperators

universe u

/-! ### 1. Girth-5 Moore graphs and Hoffman–Singleton classification -/

section MooreGraphGirthFive

variable {V : Type u} [Fintype V]

/-- `G` is a Moore graph of girth `5` and degree `k`: `2 ≤ k`, `k`-regular, `#V = k ^ 2 + 1`,
triangle-free (`CliqueFree 3`), and `C_4`-free (`commonNeighborCard G u w ≤ 1` for `u ≠ w`). -/
structure IsMooreGraphGirthFive (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop where
  /-- Degree at least `2`. -/
  two_le : 2 ≤ k
  /-- Regularity of degree `k`. -/
  regular : G.IsRegularOfDegree k
  /-- Vertex count attains the diameter-`2` Moore bound `k ^ 2 + 1`. -/
  card_eq : Fintype.card V = k ^ 2 + 1
  /-- No triangles (`CliqueFree 3`). -/
  triangleFree : G.CliqueFree 3
  /-- No `4`-cycles (`commonNeighborCard G u w ≤ 1` for `u ≠ w`). -/
  c4Free : ∀ u w : V, u ≠ w → commonNeighborCard G u w ≤ 1

omit [Fintype V] in
private theorem not_adj_of_cliqueFree_three {G : SimpleGraph V}
    (htri : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) :
    ¬ G.Adj b c := fun hbc => by
  classical
  exact htri {a, b, c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

private theorem existsUnique_commonNeighbor_of_card_eq_one
    {G : SimpleGraph V} [DecidableRel G.Adj] {a b : V} (h : commonNeighborCard G a b = 1) :
    ∃! z : V, G.Adj a z ∧ G.Adj b z := by
  obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h
  have hzm : z ∈ Finset.univ.filter fun w => G.Adj a w ∧ G.Adj b w :=
    hz ▸ Finset.mem_singleton_self z
  exact ⟨z, (Finset.mem_filter.mp hzm).2,
    fun y hy => Finset.mem_singleton.mp (hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ y, hy⟩)⟩

private theorem commonNeighborCard_adj_eq_zero_of_cliqueFree_three
    {G : SimpleGraph V} [DecidableRel G.Adj] (htri : G.CliqueFree 3) {u w : V}
    (hadj : G.Adj u w) : commonNeighborCard G u w = 0 := by
  classical
  rw [commonNeighborCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ _ ⟨huz, hwz⟩ => not_adj_of_cliqueFree_three htri hadj huz hwz

private theorem cliqueFree_three_of_adj_common_zero
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h0 : ∀ u w : V, G.Adj u w → commonNeighborCard G u w = 0) :
    G.CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨u, w, z, hadj, huz, hwz, _⟩ := SimpleGraph.is3Clique_iff.mp hs
  have hc := h0 u w hadj
  rw [commonNeighborCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hc
  exact hc (Finset.mem_univ z) ⟨huz, hwz⟩

/-- Equivalence between girth-`5` Moore graphs of degree `k` and `SRG(k ^ 2 + 1, k, 0, 1)` with
`2 ≤ k`. -/
theorem isMooreGraphGirthFive_iff_isStronglyRegular
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    IsMooreGraphGirthFive G k ↔ 2 ≤ k ∧ IsStronglyRegular G (k ^ 2 + 1) k 0 1 := by
  classical
  refine ⟨fun hG => ⟨hG.two_le, hG.card_eq, hG.regular,
      fun _ _ hadj => commonNeighborCard_adj_eq_zero_of_cliqueFree_three hG.triangleFree hadj,
      ?_⟩, ?_⟩
  · -- Double-count edges between `N(u)` and `M = ({u} ∪ N(u))ᶜ` to force `commonNeighborCard = 1`.
    intro u w hne hnadj
    let N : Finset V := G.neighborFinset u
    let M : Finset V := (insert u N)ᶜ
    have hN : N.card = k := (G.card_neighborFinset_eq_degree u).trans (hG.regular u)
    have hM : M.card = k * (k - 1) := by
      rw [Finset.card_compl, hG.card_eq,
        Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u), hN]
      have hk1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2) hG.two_le
      zify [hk1, show k + 1 ≤ k ^ 2 + 1 by nlinarith [hG.two_le]]
      ring
    have hwM : w ∈ M := by
      simp only [M, N, Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or]
      exact ⟨hne.symm, hnadj⟩
    have hsum : ∑ y ∈ M, commonNeighborCard G u y = k * (k - 1) := by
      calc ∑ y ∈ M, commonNeighborCard G u y
          = ∑ y ∈ M, ∑ x ∈ N, if G.Adj x y then 1 else 0 := Finset.sum_congr rfl fun y _ => by
              rw [MooreAndFriendship.commonNeighborCard_eq_card_inter, ← Finset.card_filter]
              congr 1
              ext x
              simp [N, SimpleGraph.mem_neighborFinset, G.adj_comm]
        _ = ∑ x ∈ N, ∑ y ∈ M, if G.Adj x y then 1 else 0 := Finset.sum_comm
        _ = ∑ x ∈ N, (k - 1) := Finset.sum_congr rfl fun x hx => by
              have hux : G.Adj u x := (G.mem_neighborFinset u x).mp hx
              have heq : M.filter (G.Adj x) = (G.neighborFinset x).erase u := by
                ext z
                simp only [M, N, Finset.mem_filter, Finset.mem_compl, Finset.mem_insert,
                  Finset.mem_erase, SimpleGraph.mem_neighborFinset, not_or]
                exact ⟨fun ⟨⟨hzu, _⟩, hxz⟩ => ⟨hzu, hxz⟩,
                  fun ⟨hzu, hxz⟩ => ⟨⟨hzu, fun huz => not_adj_of_cliqueFree_three hG.triangleFree
                    hux huz hxz⟩, hxz⟩⟩
              rw [← Finset.card_filter, heq,
                Finset.card_erase_of_mem ((G.mem_neighborFinset x u).mpr hux.symm),
                G.card_neighborFinset_eq_degree, hG.regular x]
        _ = k * (k - 1) := by rw [Finset.sum_const, hN, smul_eq_mul]
    have hle1 : ∀ y ∈ M, commonNeighborCard G u y ≤ 1 := fun y hy => by
      simp only [M, Finset.mem_compl, Finset.mem_insert, not_or] at hy
      exact hG.c4Free u y (Ne.symm hy.1)
    by_contra hne1
    have hlt := Finset.sum_lt_sum hle1 ⟨w, hwM, lt_of_le_of_ne (hle1 w hwM) hne1⟩
    rw [hsum, Finset.sum_const, hM, smul_eq_mul, mul_one] at hlt
    exact lt_irrefl _ hlt
  · rintro ⟨hk2, hSRG⟩
    refine ⟨hk2, hSRG.regular, hSRG.card_eq, cliqueFree_three_of_adj_common_zero hSRG.adj_common,
      fun u w hne => ?_⟩
    by_cases hadj : G.Adj u w
    · rw [hSRG.adj_common u w hadj]
      exact Nat.zero_le 1
    · rw [hSRG.nonadj_common u w hne hadj]

/-- In a triangle-free graph where distinct non-adjacent vertices have a unique common neighbor,
`G.degree a ≤ G.degree b` for distinct non-adjacent `a, b`. -/
private theorem degree_le_of_nonadj_of_local_moore
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hmu : ∀ u w : V, u ≠ w → ¬ G.Adj u w → commonNeighborCard G u w = 1)
    {a b : V} (hab : a ≠ b) (hnab : ¬ G.Adj a b) :
    G.degree a ≤ G.degree b := by
  classical
  obtain ⟨z, ⟨haz, hbz⟩, hz_uniq⟩ :=
    existsUnique_commonNeighbor_of_card_eq_one (hmu a b hab hnab)
  -- Build an injection from `N(a) \ {z}` into `N(b) \ {z}` via unique common neighbors.
  have hinj_ex : ∀ x ∈ (G.neighborFinset a).erase z,
      ∃ y ∈ (G.neighborFinset b).erase z, G.Adj x y := by
    intro x hx
    obtain ⟨hxz, hax⟩ := Finset.mem_erase.mp hx
    rw [SimpleGraph.mem_neighborFinset] at hax
    have hxb_nadj : ¬ G.Adj x b := fun h => hxz (hz_uniq x ⟨hax, h.symm⟩)
    obtain ⟨y, ⟨hxy, hby⟩, _⟩ :=
      existsUnique_commonNeighbor_of_card_eq_one (hmu x b (fun h => hnab (h ▸ hax)) hxb_nadj)
    have hyz : y ≠ z := fun hy_eq => not_adj_of_cliqueFree_three htri hax haz (hy_eq ▸ hxy)
    exact ⟨y, Finset.mem_erase.mpr ⟨hyz, (G.mem_neighborFinset b y).mpr hby⟩, hxy⟩
  have hcard_le : ((G.neighborFinset a).erase z).card ≤ ((G.neighborFinset b).erase z).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective
      (fun x : (G.neighborFinset a).erase z =>
        (⟨(hinj_ex x.val x.property).choose, (hinj_ex x.val x.property).choose_spec.1⟩ :
          (G.neighborFinset b).erase z))
      fun x₁ x₂ h => Subtype.ext <| by
        let y := (hinj_ex x₁.val x₁.property).choose
        have hspec₁ := (hinj_ex x₁.val x₁.property).choose_spec
        have hspec₂ := (hinj_ex x₂.val x₂.property).choose_spec
        have hyeq : y = (hinj_ex x₂.val x₂.property).choose := Subtype.mk.inj h
        obtain ⟨hyz, hby⟩ := Finset.mem_erase.mp hspec₁.1
        rw [SimpleGraph.mem_neighborFinset] at hby
        obtain ⟨_, _, hc_uniq⟩ := existsUnique_commonNeighbor_of_card_eq_one
          (hmu a y (fun h => hnab (h.symm ▸ hby.symm)) fun h => hyz (hz_uniq _ ⟨h, hby⟩))
        exact (hc_uniq x₁.val ⟨(G.mem_neighborFinset a _).mp (Finset.mem_of_mem_erase x₁.property),
            hspec₁.2.symm⟩).trans
          (hc_uniq x₂.val ⟨(G.mem_neighborFinset a _).mp (Finset.mem_of_mem_erase x₂.property),
            (hyeq.symm ▸ hspec₂.2).symm⟩).symm
  have hza : z ∈ G.neighborFinset a := (G.mem_neighborFinset a z).mpr haz
  have hzb : z ∈ G.neighborFinset b := (G.mem_neighborFinset b z).mpr hbz
  rw [← G.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
  finset_card

/-- In a triangle-free graph where distinct non-adjacent vertices have a unique common neighbor,
distinct non-adjacent vertices have equal degree. -/
private theorem degree_eq_of_nonadj_of_local_moore
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hmu : ∀ u w : V, u ≠ w → ¬ G.Adj u w → commonNeighborCard G u w = 1)
    {u w : V} (hne : u ≠ w) (hnadj : ¬ G.Adj u w) :
    G.degree u = G.degree w :=
  le_antisymm (degree_le_of_nonadj_of_local_moore htri hmu hne hnadj)
    (degree_le_of_nonadj_of_local_moore htri hmu hne.symm fun h => hnadj h.symm)

/-- Under the local Moore hypotheses, if two adjacent vertices had unequal degree then the first
would have degree `2`. -/
private theorem degree_eq_two_of_adj_ne_degree_of_local_moore
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (htri : G.CliqueFree 3)
    (hnonuniv : ∀ u : V, ∃ w : V, w ≠ u ∧ ¬ G.Adj u w)
    (hmu : ∀ u w : V, u ≠ w → ¬ G.Adj u w → commonNeighborCard G u w = 1)
    {u w : V} (hadj : G.Adj u w) (hne_deg : G.degree u ≠ G.degree w) :
    G.degree u = 2 := by
  classical
  have hadj_of_ne_deg : ∀ {x y : V}, G.degree x ≠ G.degree y → G.Adj x y := fun {x y} h =>
    by_contra fun hnab => h (degree_eq_of_nonadj_of_local_moore htri hmu
      (fun he => h (he ▸ rfl)) hnab)
  obtain ⟨a₀, ha₀_ne, ha₀_nadj⟩ := hnonuniv u
  obtain ⟨b₀, hb₀_ne, hb₀_nadj⟩ := hnonuniv w
  have hda₀ : G.degree a₀ = G.degree u :=
    degree_eq_of_nonadj_of_local_moore htri hmu ha₀_ne fun h => ha₀_nadj h.symm
  have hdb₀ : G.degree b₀ = G.degree w :=
    degree_eq_of_nonadj_of_local_moore htri hmu hb₀_ne fun h => hb₀_nadj h.symm
  have hub₀ : G.Adj u b₀ := hadj_of_ne_deg (hdb₀.symm ▸ hne_deg)
  have ha₀b₀ : G.Adj a₀ b₀ := hadj_of_ne_deg (hda₀.symm ▸ hdb₀.symm ▸ hne_deg)
  -- Show `N(u) \ {w} = {b₀}`, forcing `G.degree u = 2`.
  have hBw_eq : (G.neighborFinset u).erase w = {b₀} := by
    ext b
    simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun ⟨hbw, hub⟩ => by_contra fun hbb₀ => ?_, fun hb_eq => hb_eq ▸ ⟨hb₀_ne, hub₀⟩⟩
    have hnwb : ¬ G.Adj w b := not_adj_of_cliqueFree_three htri hadj hub
    have hdb : G.degree b = G.degree w :=
      degree_eq_of_nonadj_of_local_moore htri hmu hbw fun h => hnwb h.symm
    obtain ⟨_, _, hc_uniq⟩ := existsUnique_commonNeighbor_of_card_eq_one
      (hmu b b₀ hbb₀ (not_adj_of_cliqueFree_three htri hub hub₀))
    exact ha₀_ne.symm ((hc_uniq u ⟨hub.symm, hub₀.symm⟩).trans
      (hc_uniq a₀ ⟨(hadj_of_ne_deg (hda₀.symm ▸ hdb.symm ▸ hne_deg)).symm, ha₀b₀.symm⟩).symm)
  have hc := congrArg Finset.card hBw_eq
  rw [Finset.card_erase_of_mem ((G.mem_neighborFinset u w).mpr hadj),
    G.card_neighborFinset_eq_degree, Finset.card_singleton] at hc
  have hpos : 1 ≤ G.degree u := MooreAndFriendship.one_le_degree_of_adj hadj
  omega

/-- **Local characterization of girth-`5` Moore graphs:** a finite nonempty graph is a girth-`5`
Moore graph for some `k` iff it is triangle-free, has no universal vertex, and every two distinct
non-adjacent vertices have a unique common neighbor. -/
theorem exists_isMooreGraphGirthFive_iff_local [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (∃ k : ℕ, IsMooreGraphGirthFive G k) ↔
      G.CliqueFree 3 ∧ (∀ u : V, ∃ w : V, w ≠ u ∧ ¬ G.Adj u w) ∧
        ∀ u w : V, u ≠ w → ¬ G.Adj u w → commonNeighborCard G u w = 1 := by
  classical
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hG⟩
    obtain ⟨hk2, hSRG⟩ := (isMooreGraphGirthFive_iff_isStronglyRegular G k).mp hG
    refine ⟨hG.triangleFree, fun u => ?_, hSRG.nonadj_common⟩
    have hpos : 0 < ((insert u (G.neighborFinset u))ᶜ).card := by
      rw [Finset.card_compl, Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
        G.card_neighborFinset_eq_degree, hG.regular u, hG.card_eq]
      have : k + 1 < k ^ 2 + 1 := by nlinarith
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
    simp only [Finset.mem_compl, Finset.mem_insert, SimpleGraph.mem_neighborFinset, not_or] at hw
    exact ⟨w, hw.1, hw.2⟩
  · -- Deduce regularity, rule out `k = 1`, and compute `#V = k² + 1` via rectangular counting.
    rintro ⟨htri, hnonuniv, hmu⟩
    have hdeg_all : ∀ u w : V, G.degree u = G.degree w := fun u w => by
      by_cases huw : u = w
      · rw [huw]
      · by_cases hadj : G.Adj u w
        · by_contra hne_deg
          exact hne_deg
            ((degree_eq_two_of_adj_ne_degree_of_local_moore htri hnonuniv hmu hadj hne_deg).trans
              (degree_eq_two_of_adj_ne_degree_of_local_moore htri hnonuniv hmu hadj.symm
                (Ne.symm hne_deg)).symm)
        · exact degree_eq_of_nonadj_of_local_moore htri hmu huw hadj
    obtain ⟨u₀⟩ := ‹Nonempty V›
    let k := G.degree u₀
    have hreg : G.IsRegularOfDegree k := fun v => hdeg_all v u₀
    obtain ⟨w₀, hw₀_ne, hw₀_nadj⟩ := hnonuniv u₀
    obtain ⟨z₀, ⟨hu₀z₀, _⟩, _⟩ :=
      existsUnique_commonNeighbor_of_card_eq_one (hmu u₀ w₀ hw₀_ne.symm hw₀_nadj)
    have hk1 : 1 ≤ k := hreg u₀ ▸ MooreAndFriendship.one_le_degree_of_adj hu₀z₀
    have hk2 : 2 ≤ k := by
      by_contra hlt2
      have hnb_u₀ : ∀ x, G.Adj u₀ x → x = z₀ := fun x hx =>
        Finset.card_le_one.mp (by
          rw [G.card_neighborFinset_eq_degree, hreg u₀]
          omega) x ((G.mem_neighborFinset u₀ x).mpr hx) z₀ ((G.mem_neighborFinset u₀ z₀).mpr hu₀z₀)
      obtain ⟨y, hy_ne, hy_nadj⟩ := hnonuniv z₀
      obtain ⟨x, ⟨hu₀x, hyx⟩, _⟩ := existsUnique_commonNeighbor_of_card_eq_one
        (hmu u₀ y (fun h => hy_nadj (h ▸ hu₀z₀.symm)) fun h => hy_ne (hnb_u₀ y h))
      exact hy_nadj (hnb_u₀ x hu₀x ▸ hyx.symm)
    have hkv : k + 1 < Fintype.card V :=
      hreg u₀ ▸ MooreAndFriendship.degree_add_one_lt_card_of_nonadj hw₀_ne hw₀_nadj
    have hSRG0 : IsStronglyRegular G (Fintype.card V) k 0 1 :=
      ⟨rfl, hreg, fun _ _ hadj => commonNeighborCard_adj_eq_zero_of_cliqueFree_three htri hadj,
        hmu⟩
    obtain ⟨_, hrect, _, _, _⟩ := hSRG0.degree_mul_eq_and_compl hk1 hkv
    have hcard_eq : Fintype.card V = k ^ 2 + 1 := by
      rw [Nat.sub_zero, mul_one, Nat.sub_sub] at hrect
      zify [hk1, show k + 1 ≤ Fintype.card V by omega] at hrect
      exact_mod_cast (show (Fintype.card V : ℤ) = (k : ℤ) ^ 2 + 1 by linear_combination -hrect)
    exact ⟨k, (isMooreGraphGirthFive_iff_isStronglyRegular G k).mpr ⟨hk2, hcard_eq ▸ hSRG0⟩⟩

/-- **Hoffman–Singleton Theorem (1960):** every girth-`5` Moore graph of degree `k` has
`k ∈ {2, 3, 7, 57}` (`#V ∈ {5, 10, 50, 3250}`; existence at `k = 57` remains open). -/
theorem hoffman_singleton_classification
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hG : IsMooreGraphGirthFive G k) :
    (k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57) ∧
      (Fintype.card V = 5 ∨ Fintype.card V = 10 ∨ Fintype.card V = 50 ∨ Fintype.card V = 3250) := by
  obtain ⟨hk2, hSRG⟩ := (isMooreGraphGirthFive_iff_isStronglyRegular G k).mp hG
  obtain ⟨_, hcases⟩ :=
    hSRG.rationality_and_multiplicity_integrality (by omega) (by nlinarith) (by decide)
  have hk_vals : k = 2 ∨ k = 3 ∨ k = 7 ∨ k = 57 := by
    rcases hcases with ⟨_, _, _, hk_eq, _⟩ | ⟨d, mp, mm, _, _, _, hdsq, _, htr⟩
    · exact Or.inl hk_eq
    · simp only [srgDiscriminant, srgTraceOrth, Nat.cast_zero, Nat.cast_one, Nat.cast_add,
        Nat.cast_pow] at hdsq htr
      have hd_dvd : (d : ℤ) ∣ 15 :=
        ⟨-(16 * ((mp : ℤ) - (mm : ℤ)) - ((d : ℤ) ^ 3 - 2 * (d : ℤ))), by
          linear_combination 16 * htr - ((d : ℤ) ^ 2 + 4 * (k : ℤ) - 5) * hdsq⟩
      have hd_le : d ≤ 15 := Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp hd_dvd)
      interval_cases d <;> omega
  refine ⟨hk_vals, ?_⟩
  rcases hk_vals with rfl | rfl | rfl | rfl <;> simp only [hG.card_eq] <;> decide

end MooreGraphGirthFive

/-! ### 2. Explicit realizations: `C_5`, Petersen (`k = 3`), and Hoffman–Singleton (`k = 7`) -/

section Realizations

/-- The `5`-cycle `C_5` realizes the `k = 2, #V = 5` girth-`5` Moore graph. -/
theorem isMooreGraphGirthFive_cycleGraph_five :
    IsMooreGraphGirthFive (SimpleGraph.cycleGraph 5) 2 :=
  (isMooreGraphGirthFive_iff_isStronglyRegular (SimpleGraph.cycleGraph 5) 2).mpr
    ⟨by decide, rfl, fun _ => by decide +revert, fun _ _ => by decide +revert,
      fun _ _ => by decide +revert⟩

/-- Vertex type `{S : Finset (Fin 5) // S.card = 2}` of the Kneser Petersen graph (`#V = 10`). -/
abbrev PetersenMooreVertex : Type := {S : Finset (Fin 5) // S.card = 2}

/-- The Petersen graph `KG(5, 2)` on `2`-subsets of `Fin 5`, adjacent iff disjoint. -/
@[expose] def petersenMooreGraph : SimpleGraph PetersenMooreVertex where
  Adj A B := Disjoint A.val B.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun A h => by
    have h0 : A.val = ∅ := Finset.bot_eq_empty ▸ disjoint_self.mp h
    have hc := A.property
    rw [h0, Finset.card_empty] at hc
    exact absurd hc (by decide)⟩

/-- Computable decidable adjacency for `petersenMooreGraph`. -/
instance instDecidableRelPetersenMooreGraphAdj : DecidableRel petersenMooreGraph.Adj :=
  fun A B => inferInstanceAs (Decidable (Disjoint A.val B.val))

/-- `petersenMooreGraph` is strongly regular with parameters `SRG(10, 3, 0, 1)`. -/
private theorem isStronglyRegular_petersenMooreGraph :
    IsStronglyRegular petersenMooreGraph 10 3 0 1 := by
  have hcard : Fintype.card PetersenMooreVertex = 10 := by
    rw [Fintype.card_finset_len, Fintype.card_fin]
    decide
  have hreg : petersenMooreGraph.IsRegularOfDegree 3 := fun A => by
    have hbij : (petersenMooreGraph.neighborFinset A).card = ((A.valᶜ).powersetCard 2).card :=
      Finset.card_bij (fun B _ => B.val)
        (fun B hB => Finset.mem_powersetCard.mpr
          ⟨Finset.subset_compl_iff_disjoint_left.mpr ((SimpleGraph.mem_neighborFinset _ _ _).mp hB),
            B.property⟩)
        (fun _ _ _ _ hval => Subtype.ext hval)
        (fun S hS => by
          obtain ⟨hsub, hsc⟩ := Finset.mem_powersetCard.mp hS
          exact ⟨⟨S, hsc⟩, (petersenMooreGraph.mem_neighborFinset A ⟨S, hsc⟩).mpr
            (Finset.subset_compl_iff_disjoint_left.mp hsub), rfl⟩)
    rw [← petersenMooreGraph.card_neighborFinset_eq_degree, hbij, Finset.card_powersetCard,
      Finset.card_compl, Fintype.card_fin, A.property]
    decide
  -- Verify `λ = 0` and `μ = 1` on `2`-subsets of `Fin 5`.
  refine ⟨hcard, hreg, ?_, ?_⟩
  · intro A B hadj
    rw [commonNeighborCard, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro C _ ⟨hAC, hBC⟩
    change Disjoint _ _ at hadj hAC hBC
    finset_card [A.property, B.property, C.property]
  · intro A B hne hnadj
    have hinter_pos : 0 < (A.val ∩ B.val).card :=
      Finset.card_pos.mpr (Finset.not_disjoint_iff_nonempty_inter.mp hnadj)
    obtain ⟨a, haA, haB⟩ := Finset.not_subset.mp fun hsub =>
      hne (Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [A.property, B.property])))
    have hC₀_card : ((A.val ∪ B.val)ᶜ).card = 2 := by finset_card [A.property, B.property]
    refine Finset.card_eq_one.mpr ⟨⟨(A.val ∪ B.val)ᶜ, hC₀_card⟩, Finset.ext fun C => ?_⟩
    rw [Finset.mem_filter, Finset.mem_singleton, Subtype.ext_iff]
    refine ⟨fun ⟨_, hAC, hBC⟩ => Finset.eq_of_subset_of_card_le
        (Finset.subset_compl_iff_disjoint_left.mpr (Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩))
        (by rw [hC₀_card, C.property]),
      fun hC => ⟨Finset.mem_univ _, ?_⟩⟩
    change Disjoint A.val C.val ∧ Disjoint B.val C.val
    rw [hC]
    exact Finset.disjoint_union_left.mp
      (Finset.subset_compl_iff_disjoint_left.mp (Finset.Subset.refl _))

/-- `petersenMooreGraph` realizes the `k = 3, #V = 10, #E = 15` girth-`5` Moore graph. -/
theorem isMooreGraphGirthFive_petersenMooreGraph :
    IsMooreGraphGirthFive petersenMooreGraph 3 ∧
      petersenMooreGraph.edgeFinset.card = 15 := by
  have hSRG := isStronglyRegular_petersenMooreGraph
  refine ⟨(isMooreGraphGirthFive_iff_isStronglyRegular petersenMooreGraph 3).mpr ⟨by decide, hSRG⟩,
    ?_⟩
  have hdeg_sum := petersenMooreGraph.sum_degrees_eq_twice_card_edges
  simp only [hSRG.regular.degree_eq, Finset.sum_const, Finset.card_univ, hSRG.card_eq,
    smul_eq_mul] at hdeg_sum
  omega

/-- Vertex type `(ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)` (`#V = 50`) of the Hoffman–Singleton
graph. -/
abbrev HoffmanSingletonVertex : Type :=
  (ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)

/-- Boolean adjacency predicate of Robertson's pentagon–pentagram Hoffman–Singleton graph. -/
@[expose] def hoffmanSingletonAdj : HoffmanSingletonVertex → HoffmanSingletonVertex → Bool
  | .inl p, .inl q => decide (p.fst = q.fst ∧ (q.snd - p.snd = 1 ∨ p.snd - q.snd = 1))
  | .inr p, .inr q => decide (p.fst = q.fst ∧ (q.snd - p.snd = 2 ∨ p.snd - q.snd = 2))
  | .inl p, .inr q => decide (q.snd = p.fst * q.fst + p.snd)
  | .inr q, .inl p => decide (q.snd = p.fst * q.fst + p.snd)

/-- The `50`-vertex, `7`-regular, `175`-edge Hoffman–Singleton graph. -/
@[expose] def hoffmanSingletonGraph : SimpleGraph HoffmanSingletonVertex where
  Adj u w := hoffmanSingletonAdj u w = true
  symm := ⟨fun u w h => by
    cases u <;> cases w <;>
      simpa only [hoffmanSingletonAdj, decide_eq_true_eq, eq_comm, or_comm] using h⟩
  loopless := ⟨fun u h => by
    -- Dispatch on the two halves (`inl`/`inr`), separating same-fiber vs. cross-fiber pairs.
  cases u with
    | inl p =>
      simp only [hoffmanSingletonAdj, decide_eq_true_eq, sub_self] at h
      exact absurd h.right (by decide)
    | inr q =>
      simp only [hoffmanSingletonAdj, decide_eq_true_eq, sub_self] at h
      exact absurd h.right (by decide)⟩

/-- Computable decidable adjacency for `hoffmanSingletonGraph`. -/
instance instDecidableRelHoffmanSingletonGraphAdj : DecidableRel hoffmanSingletonGraph.Adj :=
  fun u w => inferInstanceAs (Decidable (hoffmanSingletonAdj u w = true))

/-! #### `ZMod 5` affine-geometry helpers for `hoffmanSingletonGraph` -/

private theorem hoffmanSingleton_filter_card_sum
    (P : HoffmanSingletonVertex → Prop) [DecidablePred P] :
    (Finset.univ.filter P).card =
      (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => P (.inl p)).card +
      (Finset.univ.filter fun q : ZMod 5 × ZMod 5 => P (.inr q)).card := by
  simp only [Finset.card_filter]
  exact Fintype.sum_sum_type _

private theorem zmod5_pair_fst_filter_card
    (i₀ : ZMod 5) (Q : ZMod 5 → Prop) [DecidablePred Q] :
    (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => i₀ = p.1 ∧ Q p.2).card =
      (Finset.univ.filter Q).card := by
  have heq : (Finset.univ.filter fun p : ZMod 5 × ZMod 5 => i₀ = p.1 ∧ Q p.2) =
      (Finset.univ.filter Q).image (Prod.mk i₀) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun ⟨hx, hy⟩ => ⟨y, hy, hx, rfl⟩, fun ⟨_, hy, hx, hy'⟩ => ⟨hx, hy' ▸ hy⟩⟩
  rw [heq, Finset.card_image_of_injective _ (Prod.mk_right_injective i₀)]

private theorem zmod5_line_graph_card (f : ZMod 5 → ZMod 5)
    {P : ZMod 5 × ZMod 5 → Prop} [DecidablePred P] (hP : ∀ p, P p ↔ p.2 = f p.1) :
    (Finset.univ.filter P).card = 5 := by
  have heq : Finset.univ.filter P = Finset.univ.image fun x : ZMod 5 => (x, f x) := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP, Finset.mem_image, Prod.mk.injEq]
    exact ⟨fun h => ⟨x, rfl, h.symm⟩, fun ⟨_, hx, hy⟩ => hx ▸ hy.symm⟩
  rw [heq, Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1, Finset.card_univ,
    ZMod.card 5]

private theorem zmod5_step_eq_card (x₀ y₀ y₁ c : ZMod 5)
    {P : ZMod 5 × ZMod 5 → Prop} [DecidablePred P]
    (hP : ∀ r, P r ↔ (x₀ = r.1 ∧ (r.2 - y₀ = c ∨ y₀ - r.2 = c)) ∧ r.2 = y₁) :
    (Finset.univ.filter P).card = if (y₁ - y₀ = c ∨ y₀ - y₁ = c) then 1 else 0 := by
  split_ifs with hc
  · refine Finset.card_eq_one.mpr ⟨(x₀, y₁), Finset.ext fun r => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP, Finset.mem_singleton, Prod.ext_iff]
    exact ⟨fun ⟨⟨hf, _⟩, hs⟩ => ⟨hf.symm, hs⟩, fun ⟨hf, hs⟩ => ⟨⟨hf.symm, hs.symm ▸ hc⟩, hs⟩⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    exact fun r _ hr => hc (((hP r).mp hr).2 ▸ ((hP r).mp hr).1.2)

private theorem zmod5_two_lines_inter_card (m₁ b₁ m₂ b₂ : ZMod 5) (hne : (m₁, b₁) ≠ (m₂, b₂))
    {P : ZMod 5 × ZMod 5 → Prop} [DecidablePred P]
    (hP : ∀ r, P r ↔ r.2 = m₁ * r.1 + b₁ ∧ r.2 = m₂ * r.1 + b₂) :
    (Finset.univ.filter P).card = if m₁ = m₂ then 0 else 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  split_ifs with hm
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ hr
    have := (hP r).mp hr
    exact hne (Prod.ext hm (by grind))
  · have hinv : (m₁ - m₂) * (m₁ - m₂)⁻¹ = 1 := mul_inv_cancel₀ (sub_ne_zero.mpr hm)
    let x₀ : ZMod 5 := (m₁ - m₂)⁻¹ * (b₂ - b₁)
    refine Finset.card_eq_one.mpr ⟨(x₀, m₁ * x₀ + b₁), Finset.ext fun r => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP, Finset.mem_singleton, Prod.ext_iff,
      x₀]
    grind

private theorem hoffmanSingletonGraph_isRegular :
    hoffmanSingletonGraph.IsRegularOfDegree 7 := by
  have hpent_deg : ∀ c j : ZMod 5, c ≠ 0 →
      (Finset.univ.filter fun j' : ZMod 5 => j' - j = c ∨ j - j' = c).card = 2 := by
    decide +revert
  intro u
  rw [← hoffmanSingletonGraph.card_neighborFinset_eq_degree,
    SimpleGraph.neighborFinset_eq_filter, hoffmanSingleton_filter_card_sum]
  cases u with
  | inl p =>
    simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
    rw [zmod5_pair_fst_filter_card p.1 (fun j' => j' - p.2 = 1 ∨ p.2 - j' = 1),
      hpent_deg 1 p.2 (by decide), zmod5_line_graph_card (fun a => p.1 * a + p.2) fun _ => Iff.rfl]
  | inr q =>
    simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
    rw [zmod5_line_graph_card (fun i => q.2 - i * q.1) (fun _ => by grind),
      zmod5_pair_fst_filter_card q.1 (fun b' => b' - q.2 = 2 ∨ q.2 - b' = 2),
      hpent_deg 2 q.2 (by decide)]

private theorem hoffmanSingletonGraph_commonNeighborCard_inl_inr (p q : ZMod 5 × ZMod 5) :
    commonNeighborCard hoffmanSingletonGraph (.inl p) (.inr q) =
      if hoffmanSingletonGraph.Adj (.inl p) (.inr q) then 0 else 1 := by
  have hcross : ∀ δ : ZMod 5,
      (if (δ = 1 ∨ -δ = 1) then 1 else 0) + (if (-δ = 2 ∨ δ = 2) then 1 else 0) =
        if δ = 0 then 0 else 1 := by
    decide +revert
  rw [commonNeighborCard, hoffmanSingleton_filter_card_sum]
  simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
  -- Split common neighbors across the pentagon (`inl`) and pentagram (`inr`) halves by `δ`.
  let δ : ZMod 5 := q.2 - (p.1 * q.1 + p.2)
  have hδ0 : δ = 0 ↔ q.2 = p.1 * q.1 + p.2 := by
    dsimp only [δ]
    grind
  rw [zmod5_step_eq_card p.1 p.2 (p.2 + δ) 1 (fun _ => by
      dsimp only [δ]
      grind),
    zmod5_step_eq_card q.1 q.2 (q.2 - δ) 2 (fun _ => by
      dsimp only [δ]
      grind)]
  simp only [add_sub_cancel_left, sub_add_cancel_left, sub_sub_cancel_left, sub_sub_cancel,
    hcross δ, hδ0]

private theorem hoffmanSingletonGraph_commonNeighborCard_comm
    (u w : HoffmanSingletonVertex) :
    commonNeighborCard hoffmanSingletonGraph u w =
      commonNeighborCard hoffmanSingletonGraph w u := by
  unfold commonNeighborCard
  congr 1
  ext z
  simp [and_comm]

private theorem hoffmanSingletonGraph_commonNeighborCard
    (u w : HoffmanSingletonVertex) (hne : u ≠ w) :
    commonNeighborCard hoffmanSingletonGraph u w =
      if hoffmanSingletonGraph.Adj u w then 0 else 1 := by
  have hpent_cn : ∀ c j₁ j₂ : ZMod 5, c ≠ 0 → j₁ ≠ j₂ →
      (Finset.univ.filter fun j : ZMod 5 =>
        (j - j₁ = c ∨ j₁ - j = c) ∧ (j - j₂ = c ∨ j₂ - j = c)).card =
        if (j₂ - j₁ = c ∨ j₁ - j₂ = c) then 0 else 1 := by
    decide +revert
  have hstep_cn (c : ZMod 5) (hc : c ≠ 0) (p₁ p₂ : ZMod 5 × ZMod 5) (h : p₁ ≠ p₂) :
      (Finset.univ.filter fun p : ZMod 5 × ZMod 5 =>
        (p₁.1 = p.1 ∧ (p.2 - p₁.2 = c ∨ p₁.2 - p.2 = c)) ∧
          (p₂.1 = p.1 ∧ (p.2 - p₂.2 = c ∨ p₂.2 - p.2 = c))).card =
        if p₁.1 = p₂.1 then (if (p₂.2 - p₁.2 = c ∨ p₁.2 - p₂.2 = c) then 0 else 1) else 0 := by
    by_cases hfst : p₁.1 = p₂.1
    · simp only [hfst, ↓reduceIte]
      rw [← hpent_cn c p₁.2 p₂.2 hc (fun hs => h (Prod.ext hfst hs)),
        ← zmod5_pair_fst_filter_card p₁.1]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      grind
    · simp only [hfst, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      exact fun _ _ ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ => hfst (h1.trans h2.symm)
  -- Dispatch on the two halves (`inl`/`inr`), separating same-fiber vs. cross-fiber pairs.
  cases u with
  | inl p₁ =>
    cases w with
    | inl p₂ =>
      rw [commonNeighborCard, hoffmanSingleton_filter_card_sum]
      simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
      rw [hstep_cn 1 (by decide) p₁ p₂ (fun h => hne (congrArg Sum.inl h)),
        zmod5_two_lines_inter_card p₁.1 p₁.2 p₂.1 p₂.2 (fun h => hne (congrArg Sum.inl h))
          fun _ => Iff.rfl]
      by_cases hfst : p₁.1 = p₂.1 <;> simp [hfst]
    | inr q => exact hoffmanSingletonGraph_commonNeighborCard_inl_inr p₁ q
  | inr q₁ =>
    cases w with
    | inl p =>
      rw [hoffmanSingletonGraph_commonNeighborCard_comm]
      simp only [hoffmanSingletonGraph.adj_comm]
      exact hoffmanSingletonGraph_commonNeighborCard_inl_inr p q₁
    | inr q₂ =>
      rw [commonNeighborCard, hoffmanSingleton_filter_card_sum]
      simp only [hoffmanSingletonGraph, hoffmanSingletonAdj, decide_eq_true_eq]
      rw [hstep_cn 2 (by decide) q₁ q₂ (fun h => hne (congrArg Sum.inr h)),
        zmod5_two_lines_inter_card (-q₁.1) q₁.2 (-q₂.1) q₂.2
          (fun h => hne (congrArg Sum.inr
            (Prod.ext (neg_inj.mp (Prod.mk.inj h).1) (Prod.mk.inj h).2)))
          (fun _ => by grind)]
      simp only [neg_inj]
      by_cases hfst : q₁.1 = q₂.1 <;> simp [hfst]

/-- Any strongly regular graph with `1 ≤ mu` has diameter at most `2`. -/
private theorem IsStronglyRegular.edist_le_two_of_pos_mu {V : Type u} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {v k lam mu : ℕ}
    (hG : IsStronglyRegular G v k lam mu) (hmu : 1 ≤ mu) (u w : V) :
    G.edist u w ≤ 2 := by
  classical
  by_cases huw : u = w
  · simp [huw]
  · by_cases hadj : G.Adj u w
    · rw [SimpleGraph.edist_eq_one_iff_adj.mpr hadj]
      decide
    · obtain ⟨z, hz⟩ := Finset.card_pos.mp (hG.nonadj_common u w huw hadj ▸ hmu)
      obtain ⟨_, huz, hwz⟩ := Finset.mem_filter.mp hz
      exact (SimpleGraph.edist_le (.cons huz (.cons hwz.symm .nil))).trans_eq rfl

/-- `hoffmanSingletonGraph` is a girth-`5` Moore graph of degree `7` (`#V = 50, #E = 175`,
`SRG(50, 7, 0, 1)`, diameter `2`), proved by `ZMod 5` linear algebra. -/
theorem isMooreGraphGirthFive_hoffmanSingletonGraph :
    IsMooreGraphGirthFive hoffmanSingletonGraph 7 ∧
      IsStronglyRegular hoffmanSingletonGraph 50 7 0 1 ∧
      hoffmanSingletonGraph.edgeFinset.card = 175 ∧
      ∀ u w : HoffmanSingletonVertex, hoffmanSingletonGraph.edist u w ≤ 2 := by
  have hcard : Fintype.card HoffmanSingletonVertex = 50 := by
    rw [Fintype.card_sum, Fintype.card_prod, ZMod.card 5]
  have hSRG : IsStronglyRegular hoffmanSingletonGraph 50 7 0 1 :=
    ⟨hcard, hoffmanSingletonGraph_isRegular,
      fun u w hadj => by simp [hoffmanSingletonGraph_commonNeighborCard u w hadj.ne, hadj],
      fun u w hne hnadj => by simp [hoffmanSingletonGraph_commonNeighborCard u w hne, hnadj]⟩
  have hedges : hoffmanSingletonGraph.edgeFinset.card = 175 := by
    have hdeg_sum := hoffmanSingletonGraph.sum_degrees_eq_twice_card_edges
    simp only [hSRG.regular.degree_eq, Finset.sum_const, Finset.card_univ, hcard,
      smul_eq_mul] at hdeg_sum
    omega
  exact ⟨(isMooreGraphGirthFive_iff_isStronglyRegular hoffmanSingletonGraph 7).mpr
      ⟨by decide, hSRG⟩,
    hSRG, hedges, hSRG.edist_le_two_of_pos_mu (by decide)⟩

end Realizations

end Cslib.Combinatorics.MooreAndFriendship
