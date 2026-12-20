/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Ramsey/Small.lean`)

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic
import Mathlib.Combinatorics.SimpleGraph.Circulant
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Ring

/-!
# Exact small Ramsey numbers and the neighborhood recurrence

This module records basic monotonicity bounds, the neighborhood-split recurrence, and exact values
for the classical small two-color Ramsey numbers `Cslib.ForMathlib.SimpleGraph.ramseyNumber k l`:

* `Cslib.ForMathlib.SimpleGraph.le_ramseyNumber_left`,
  `Cslib.ForMathlib.SimpleGraph.le_ramseyNumber_right`,
  `Cslib.ForMathlib.SimpleGraph.ramseyNumber_two_right`: `k ≤ R(k, l)` for `l ≥ 2`,
  `l ≤ R(k, l)` for `k ≥ 2`, and `R(2, l) = l`.
* `Cslib.ForMathlib.SimpleGraph.ramseyNumber_succ_succ_le_add`: the classical neighborhood
  recurrence `R(k + 1, l + 1) ≤ R(k, l + 1) + R(k + 1, l)` for `0 < k + l` [ErdosSzekeres1935].
* `Cslib.ForMathlib.SimpleGraph.ramseyNumber_three_three` (`R(3, 3) = 6`),
  `Cslib.ForMathlib.SimpleGraph.ramseyNumber_three_four` (`R(3, 4) = 9`),
  `Cslib.ForMathlib.SimpleGraph.ramseyNumber_three_five` (`R(3, 5) = 14`), and
  `Cslib.ForMathlib.SimpleGraph.ramseyNumber_four_four` (`R(4, 4) = 18`), following the classical
  circulant-graph and degree-parity arguments (Greenwood and Gleason, 1955): witness graphs on
  `ZMod 5`, `ZMod 8`, `ZMod 13`, and the self-complementary Paley graph on `ZMod 17` via
  `SimpleGraph.circulantGraph`, matched by the neighborhood recurrence and the non-existence of a
  `3`-regular graph on `9` vertices.

## Main results

* `Cslib.ForMathlib.SimpleGraph.le_ramseyNumber_left`,
  `Cslib.ForMathlib.SimpleGraph.le_ramseyNumber_right`,
  `Cslib.ForMathlib.SimpleGraph.ramseyNumber_two_right`: elementary lower bounds and the `k = 2`
  values.
* `Cslib.ForMathlib.SimpleGraph.ramseyNumber_succ_succ_le_add`:
  `R(k + 1, l + 1) ≤ R(k, l + 1) + R(k + 1, l)`.
* `Cslib.ForMathlib.SimpleGraph.ramseyNumber_three_three`,
  `Cslib.ForMathlib.SimpleGraph.ramseyNumber_three_four`,
  `Cslib.ForMathlib.SimpleGraph.ramseyNumber_three_five`,
  `Cslib.ForMathlib.SimpleGraph.ramseyNumber_four_four`: exact small Ramsey thresholds.

## References

* [P. Erdős, G. Szekeres, *A combinatorial problem in geometry*][ErdosSzekeres1935]
-/

public section

open Finset _root_.SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

/-! ### Elementary bounds and the neighborhood recurrence -/

/-- `k ≤ R(k, l)` whenever `2 ≤ l` (the complete graph on `k - 1` vertices has no `k`-clique and
no `l`-independent set). -/
theorem le_ramseyNumber_left {k l : ℕ} (hl : 2 ≤ l) : k ≤ ramseyNumber k l := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact Nat.zero_le _
  · have hlt : k - 1 < ramseyNumber k l := by
      have h := (card_lt_ramseyNumber_iff (V := Fin (k - 1)) (k := k) (l := l)).mpr
      rw [Fintype.card_fin] at h
      refine h ⟨⊤, fun s hs => ?_, fun s hs => ?_⟩
      · have hle : #s ≤ Fintype.card (Fin (k - 1)) := Finset.card_le_univ s
        rw [hs.card_eq, Fintype.card_fin] at hle
        omega
      · obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp (by rw [hs.card_eq]; omega)
        exact hs.isIndepSet hu hv hne hne
    omega

/-- `l ≤ R(k, l)` whenever `2 ≤ k`. -/
theorem le_ramseyNumber_right {k l : ℕ} (hk : 2 ≤ k) : l ≤ ramseyNumber k l := by
  rw [ramseyNumber_comm]
  exact le_ramseyNumber_left hk

/-- `R(2, l) = l` for every `l`. -/
theorem ramseyNumber_two_right (l : ℕ) : ramseyNumber 2 l = l := by
  rcases l with _ | l
  · exact Nat.eq_zero_of_le_zero ((Fintype.card_fin 0 ▸
      ramseyNumber_le_card_iff (V := Fin 0)).mpr fun _ =>
      Or.inr ⟨∅, by simp [isNIndepSet_iff]⟩)
  · refine le_antisymm ?_ (le_ramseyNumber_right le_rfl)
    simpa [Nat.choose_one_right, Nat.add_comm] using ramseyNumber_succ_succ_le 1 l

/-- Neighbor-branch helper: if `v` has at least `R(k, l + 1)` neighbors, then `G` has a
`(k + 1)`-clique or an `(l + 1)`-independent set. -/
private theorem exists_clique_or_indep_of_neighborFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k l : ℕ} (v : V)
    (hR : ramseyNumber k (l + 1) ≤ #(G.neighborFinset v)) :
    (∃ s, G.IsNClique (k + 1) s) ∨ (∃ s, G.IsNIndepSet (l + 1) s) := by
  classical
  let A := G.neighborFinset v
  rcases exists_isNClique_or_isNIndepSet (k := k) (l := l + 1) (G.induce (A : Set V))
      (by simpa only [Finset.coe_sort_coe, Fintype.card_coe] using hR) with
    ⟨s, hs⟩ | ⟨s, hs⟩
  · have hcl : G.IsNClique k (s.map (Function.Embedding.subtype _)) := by
      refine ⟨?_, by simp [hs.card_eq]⟩
      rw [Finset.coe_map, IsClique, (Function.Embedding.subtype _).injective.injOn.pairwise_image]
      exact hs.isClique
    exact Or.inl ⟨insert v _, hcl.insert fun w hw => by
      obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hw
      exact (G.mem_neighborFinset v a.val).mp a.property⟩
  · refine Or.inr ⟨s.map (Function.Embedding.subtype _), ⟨?_, by simp [hs.card_eq]⟩⟩
    rw [Finset.coe_map, IsIndepSet, (Function.Embedding.subtype _).injective.injOn.pairwise_image]
    exact hs.isIndepSet

/-- Neighborhood/non-neighborhood split: if `v` has at least `R(k, l + 1)` neighbors or at least
`R(k + 1, l)` non-neighbors, then `G` has a `(k + 1)`-clique or an `(l + 1)`-independent set. -/
private theorem exists_clique_or_indep_of_vert {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k l : ℕ} (v : V)
    (h : ramseyNumber k (l + 1) ≤ #(G.neighborFinset v) ∨
      ramseyNumber (k + 1) l ≤ #((Finset.univ.erase v).filter fun w => ¬ G.Adj v w)) :
    (∃ s, G.IsNClique (k + 1) s) ∨ (∃ s, G.IsNIndepSet (l + 1) s) := by
  rcases h with hR | hB
  · exact exists_clique_or_indep_of_neighborFinset G v hR
  · classical
    have hnb : Gᶜ.neighborFinset v = (Finset.univ.erase v).filter fun w => ¬ G.Adj v w := by
      ext w
      simp only [mem_neighborFinset, compl_adj, Finset.mem_filter, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun ⟨hne, hn⟩ => ⟨hne.symm, hn⟩, fun ⟨hne, hn⟩ => ⟨hne.symm, hn⟩⟩
    have hB' : ramseyNumber l (k + 1) ≤ #(Gᶜ.neighborFinset v) := by
      rwa [ramseyNumber_comm, hnb]
    rcases exists_clique_or_indep_of_neighborFinset Gᶜ v hB' with ⟨s, hs⟩ | ⟨s, hs⟩
    · exact Or.inr ⟨s, (G.isNClique_compl).mp hs⟩
    · exact Or.inl ⟨s, (G.isNIndepSet_compl).mp hs⟩

/-- `#(neighborFinset v) + #((univ.erase v).filter (¬ G.Adj v ·)) = Fintype.card V - 1`. -/
private theorem card_neighbor_add_nonneighbor {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    #(G.neighborFinset v) + #((Finset.univ.erase v).filter fun w => ¬ G.Adj v w) =
      Fintype.card V - 1 := by
  have hpart := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase v) (G.Adj v)
  have hnb : (Finset.univ.erase v).filter (G.Adj v) = G.neighborFinset v := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      G.mem_neighborFinset]
    exact ⟨And.right, fun h => ⟨(G.ne_of_adj h).symm, h⟩⟩
  rw [hnb] at hpart
  simpa [Finset.card_erase_of_mem] using hpart

private theorem ramseyNumber_pos {k l : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ l) :
    1 ≤ ramseyNumber k l := by
  have hlt : 0 < ramseyNumber k l := by
    have h := (card_lt_ramseyNumber_iff (V := Fin 0) (k := k) (l := l)).mpr
    rw [Fintype.card_fin] at h
    refine h ⟨⊥, fun s hs => ?_, fun s hs => ?_⟩
    · have := Finset.card_le_univ s
      rw [hs.card_eq, Fintype.card_fin] at this
      omega
    · have := Finset.card_le_univ s
      rw [hs.card_eq, Fintype.card_fin] at this
      omega
  omega

/-- Classical neighborhood recurrence `R(k + 1, l + 1) ≤ R(k, l + 1) + R(k + 1, l)` whenever
`0 < k + l` (necessary since `R(1, 1) = 1 > 0 = R(0, 1) + R(1, 0)`). -/
theorem ramseyNumber_succ_succ_le_add {k l : ℕ} (hkl : 0 < k + l) :
    ramseyNumber (k + 1) (l + 1) ≤ ramseyNumber k (l + 1) + ramseyNumber (k + 1) l := by
  set M := ramseyNumber k (l + 1) + ramseyNumber (k + 1) l
  have hMpos : 0 < M := by
    by_cases hk : 1 ≤ k
    · have := ramseyNumber_pos hk (by omega : 1 ≤ l + 1)
      omega
    · have := ramseyNumber_pos (by omega : 1 ≤ k + 1) (by omega : 1 ≤ l)
      omega
  rw [← Fintype.card_fin M, ramseyNumber_le_card_iff]
  intro G
  classical
  have hsplit := card_neighbor_add_nonneighbor G (⟨0, hMpos⟩ : Fin M)
  rw [Fintype.card_fin] at hsplit
  refine exists_clique_or_indep_of_vert G (k := k) (l := l) ⟨0, hMpos⟩ ?_
  omega

/-! ### Circulant witness helpers and exact small thresholds -/

/-- For a symmetric jump set `S ⊆ ZMod M` not containing `0`, adjacency in `circulantGraph S`
reduces to `v - u ∈ S`. -/
private theorem circulantGraph_adj_iff {M : ℕ} {S : Finset (ZMod M)}
    (h0 : (0 : ZMod M) ∉ S) (hsym : ∀ a ∈ S, -a ∈ S) {u v : ZMod M} :
    (circulantGraph (S : Set (ZMod M))).Adj u v ↔ v - u ∈ S := by
  simp only [circulantGraph_adj, Finset.mem_coe]
  refine ⟨fun ⟨_, h⟩ => h.elim (fun h1 => by simpa [neg_sub] using hsym _ h1) id,
    fun h => ⟨fun huv => h0 (by simpa [huv] using h), Or.inr h⟩⟩

/-- A `3`-clique in `circulantGraph S` is ruled out whenever `S` is sum-free. -/
private theorem circulantGraph_cliqueFree_three {M : ℕ} {S : Finset (ZMod M)}
    (h0 : (0 : ZMod M) ∉ S) (hsym : ∀ a ∈ S, -a ∈ S)
    (hsum : ∀ a ∈ S, ∀ b ∈ S, a + b ∉ S) :
    (circulantGraph (S : Set (ZMod M))).CliqueFree 3 := by
  intro t ht
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have h1 : v - u ∈ S := (circulantGraph_adj_iff h0 hsym).mp (ht.isClique (by simp) (by simp) huv)
  have h2 : w - v ∈ S := (circulantGraph_adj_iff h0 hsym).mp (ht.isClique (by simp) (by simp) hvw)
  have h3 : w - u ∈ S := (circulantGraph_adj_iff h0 hsym).mp (ht.isClique (by simp) (by simp) huw)
  have heq : (v - u) + (w - v) = w - u := by ring
  exact hsum (v - u) h1 (w - v) h2 (heq ▸ h3)

/-- Translation invariance of `circulantGraph` lets us assume `0 ∈ t` in any nonempty independent
set. -/
private theorem circulantGraph_indepSet_translate {M : ℕ} {S : Finset (ZMod M)} {l : ℕ}
    (hl : 1 ≤ l) {t : Finset (ZMod M)}
    (ht : (circulantGraph (S : Set (ZMod M))).IsNIndepSet l t) :
    ∃ t' : Finset (ZMod M), (circulantGraph (S : Set (ZMod M))).IsNIndepSet l t' ∧
      (0 : ZMod M) ∈ t' := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [ht.card_eq]; omega)
  refine ⟨t.image (· + (-a)),
    ⟨?_, by rw [Finset.card_image_of_injective t (add_left_injective (-a)), ht.card_eq]⟩,
    Finset.mem_image.mpr ⟨a, ha, add_neg_cancel a⟩⟩
  intro x hx y hy hxy hadj
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
  exact ht.isIndepSet hu hv (fun h => hxy (congrArg (· + (-a)) h))
    (circulantGraph_adj_translate.mp hadj)

/-- An independent set meets any adjacent pair `{x, y}` in at most one vertex. -/
private theorem indep_pair_inter_le_one {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {R : Finset V} (hR : G.IsIndepSet (R : Set V)) {x y : V} (hxy : G.Adj x y) :
    #(R ∩ ({x, y} : Finset V)) ≤ 1 := by
  by_cases hx : x ∈ R
  · refine (Finset.card_le_card fun z hz => ?_).trans (Finset.card_singleton x).le
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).2 with rfl | hzy
    · exact Finset.mem_singleton_self _
    · obtain rfl := Finset.mem_singleton.mp hzy
      exact absurd hxy (hR hx (Finset.mem_inter.mp hz).1 (G.ne_of_adj hxy))
  · refine (Finset.card_le_card fun z hz => ?_).trans (Finset.card_singleton y).le
    rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz).2 with rfl | hzy
    · exact absurd (Finset.mem_inter.mp hz).1 hx
    · exact hzy

/-- Translate an `l`-independent set in `circulantGraph S` to contain `0`, erase `0`, and bound the
remaining vertices by a `Finset` covering of non-neighbors into adjacent pairs. -/
private theorem circulantGraph_indep_erased_pairs {M : ℕ} {S : Finset (ZMod M)}
    (h0 : (0 : ZMod M) ∉ S) (hsym : ∀ a ∈ S, -a ∈ S) {l : ℕ} (hl : 1 ≤ l)
    (ps : Finset (ZMod M × ZMod M))
    (hred : ∀ p ∈ ps, p.2 - p.1 ∈ S)
    (hcov : ∀ u : ZMod M, u ≠ 0 → u ∉ S → ∃ p ∈ ps, u = p.1 ∨ u = p.2)
    {t : Finset (ZMod M)} (ht : (circulantGraph (S : Set (ZMod M))).IsNIndepSet l t) :
    ∃ R : Finset (ZMod M), (circulantGraph (S : Set (ZMod M))).IsIndepSet (R : Set (ZMod M)) ∧
      #R = l - 1 ∧ #R ≤ #ps ∧ (#R = #ps → ∀ p ∈ ps, p.1 ∈ R ∨ p.2 ∈ R) := by
  obtain ⟨t', ht', h0t'⟩ := circulantGraph_indepSet_translate hl ht
  let R := t'.erase 0
  have hRind := ht'.isIndepSet.mono (Finset.erase_subset 0 t')
  have hsub : R ⊆ ps.biUnion fun p => R ∩ {p.1, p.2} := fun u hu => by
    obtain ⟨hu0, hut⟩ := Finset.mem_erase.mp hu
    have huS : u ∉ S := fun h =>
      ht'.isIndepSet h0t' hut hu0.symm ((circulantGraph_adj_iff h0 hsym).mpr (by simpa using h))
    obtain ⟨p, hp, hup⟩ := hcov u hu0 huS
    exact Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_inter.mpr ⟨hu, by simpa using hup⟩⟩
  have hle : #R ≤ ∑ p ∈ ps, #(R ∩ ({p.1, p.2} : Finset (ZMod M))) :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h1 : ∀ p ∈ ps, #(R ∩ ({p.1, p.2} : Finset (ZMod M))) ≤ 1 := fun p hp =>
    indep_pair_inter_le_one hRind ((circulantGraph_adj_iff h0 hsym).mpr (hred p hp))
  have hsum : ∑ p ∈ ps, #(R ∩ ({p.1, p.2} : Finset (ZMod M))) ≤ #ps := by
    simpa using Finset.sum_le_card_nsmul ps _ 1 h1
  refine ⟨R, hRind, by rw [Finset.card_erase_of_mem h0t', ht'.card_eq], hle.trans hsum,
    fun heq p hp => ?_⟩
  have hpos : 0 < #(R ∩ ({p.1, p.2} : Finset (ZMod M))) := by
    by_contra h0'
    have hlt := Finset.sum_lt_sum h1 ⟨p, hp, by omega⟩
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hlt
    omega
  obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
  rcases Finset.mem_insert.mp (Finset.mem_inter.mp ha).2 with rfl | ha'
  · exact Or.inl (Finset.mem_inter.mp ha).1
  · exact Or.inr (Finset.mem_singleton.mp ha' ▸ (Finset.mem_inter.mp ha).1)

/-- Exact Ramsey threshold `R(3, 3) = 6` (lower bound witnessed by `C_5 = circulantGraph {1, 4}`
on `ZMod 5`). -/
theorem ramseyNumber_three_three : ramseyNumber 3 3 = 6 := by
  refine le_antisymm (ramseyNumber_succ_succ_le 2 2) ?_
  have hlt := (card_lt_ramseyNumber_iff (V := ZMod 5) (k := 3) (l := 3)).mpr
  rw [ZMod.card 5] at hlt
  let S : Finset (ZMod 5) := {1, 4}
  have h0 : (0 : ZMod 5) ∉ S := by decide
  have hsym : ∀ a ∈ S, -a ∈ S := by decide
  have hcheck : ∀ u v : ZMod 5, u ≠ 0 → v ≠ 0 → u ≠ v → u ∉ S → v ∉ S → v - u ∉ S → False := by
    decide
  refine hlt ⟨circulantGraph (S : Set (ZMod 5)),
    circulantGraph_cliqueFree_three h0 hsym (by decide), fun _ ht => ?_⟩
  obtain ⟨t', ht', h0t'⟩ := circulantGraph_indepSet_translate (by decide) ht
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp
    (by rw [Finset.card_erase_of_mem h0t', ht'.card_eq]; decide : 1 < #(t'.erase 0))
  obtain ⟨hu0, hut⟩ := Finset.mem_erase.mp hu
  obtain ⟨hv0, hvt⟩ := Finset.mem_erase.mp hv
  exact hcheck u v hu0 hv0 huv
    (fun h => ht'.isIndepSet h0t' hut hu0.symm ((circulantGraph_adj_iff h0 hsym).mpr (by simpa)))
    (fun h => ht'.isIndepSet h0t' hvt hv0.symm ((circulantGraph_adj_iff h0 hsym).mpr (by simpa)))
    (fun h => ht'.isIndepSet hut hvt huv ((circulantGraph_adj_iff h0 hsym).mpr h))

/-- Upper bound `R(3, 4) ≤ 9` via degree-parity (no `3`-regular graph on `9` vertices). -/
private theorem ramseyNumber_three_four_le : ramseyNumber 3 4 ≤ 9 := by
  rw [← Fintype.card_fin 9, ramseyNumber_le_card_iff]
  intro G
  classical
  by_contra hno
  have hdeg : ∀ v : Fin 9, G.degree v = 3 := by
    intro v
    have hsplit := card_neighbor_add_nonneighbor G v
    rw [Fintype.card_fin, G.card_neighborFinset_eq_degree] at hsplit
    have hle : G.degree v ≤ 3 := by
      by_contra hgt
      exact hno (exists_clique_or_indep_of_vert G (k := 2) (l := 3) v
        (Or.inl (by rw [ramseyNumber_two_right, G.card_neighborFinset_eq_degree]; omega)))
    have hge : 3 ≤ G.degree v := by
      by_contra hlt
      exact hno (exists_clique_or_indep_of_vert G (k := 2) (l := 3) v
        (Or.inr (by rw [ramseyNumber_three_three]; omega)))
    omega
  have hsum : ∑ v : Fin 9, G.degree v = 27 := by
    calc ∑ v : Fin 9, G.degree v = ∑ _v : Fin 9, 3 := Finset.sum_congr rfl fun v _ => hdeg v
      _ = 27 := by simp
  have heven := G.sum_degrees_eq_twice_card_edges
  omega

/-- Exact Ramsey threshold `R(3, 4) = 9` (lower bound witnessed by `circulantGraph {1, 4, 7}` on
`ZMod 8`). -/
theorem ramseyNumber_three_four : ramseyNumber 3 4 = 9 := by
  refine le_antisymm ramseyNumber_three_four_le ?_
  have hlt := (card_lt_ramseyNumber_iff (V := ZMod 8) (k := 3) (l := 4)).mpr
  rw [ZMod.card 8] at hlt
  let S : Finset (ZMod 8) := {1, 4, 7}
  let ps : Finset (ZMod 8 × ZMod 8) := {(2, 3), (5, 6)}
  have h0 : (0 : ZMod 8) ∉ S := by decide
  have hsym : ∀ a ∈ S, -a ∈ S := by decide
  refine hlt ⟨circulantGraph (S : Set (ZMod 8)),
    circulantGraph_cliqueFree_three h0 hsym (by decide), fun _ ht => ?_⟩
  obtain ⟨_, _, hcard, hle, _⟩ := circulantGraph_indep_erased_pairs h0 hsym (by decide) ps
    (by decide) (by decide) ht
  have hps : #ps = 2 := by decide
  omega

/-- Exact Ramsey threshold `R(3, 5) = 14` (upper bound `R(3, 5) ≤ R(2, 5) + R(3, 4) = 14`;
lower bound witnessed by `circulantGraph {1, 5, 8, 12}` on `ZMod 13`). -/
theorem ramseyNumber_three_five : ramseyNumber 3 5 = 14 := by
  have hle : ramseyNumber 3 5 ≤ 14 := by
    have h := ramseyNumber_succ_succ_le_add (k := 2) (l := 4) (by decide)
    rw [ramseyNumber_two_right, ramseyNumber_three_four] at h
    exact h
  refine le_antisymm hle ?_
  have hlt := (card_lt_ramseyNumber_iff (V := ZMod 13) (k := 3) (l := 5)).mpr
  rw [ZMod.card 13] at hlt
  let S : Finset (ZMod 13) := {1, 5, 8, 12}
  let ps : Finset (ZMod 13 × ZMod 13) := {(2, 7), (3, 4), (6, 11), (9, 10)}
  have h0 : (0 : ZMod 13) ∉ S := by decide
  have hsym : ∀ a ∈ S, -a ∈ S := by decide
  refine hlt ⟨circulantGraph (S : Set (ZMod 13)),
    circulantGraph_cliqueFree_three h0 hsym (by decide), fun _ ht => ?_⟩
  have hred : ∀ p ∈ ps, p.2 - p.1 ∈ S := by
    intro p hp
    simp only [ps, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> decide
  have hcov : ∀ u : ZMod 13, u ≠ 0 → u ∉ S → ∃ p ∈ ps, u = p.1 ∨ u = p.2 := by
    simp only [S, ps, Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    decide
  obtain ⟨R, hRind, hRcard, _, hhits⟩ := circulantGraph_indep_erased_pairs h0 hsym (by decide) ps
    hred hcov ht
  have hps : #ps = 4 := by decide
  have hall := hhits (by omega)
  have hp1 : (2 : ZMod 13) ∈ R ∨ (7 : ZMod 13) ∈ R := hall (2, 7) (by decide)
  have hp2 : (3 : ZMod 13) ∈ R ∨ (4 : ZMod 13) ∈ R := hall (3, 4) (by decide)
  have hp3 : (6 : ZMod 13) ∈ R ∨ (11 : ZMod 13) ∈ R := hall (6, 11) (by decide)
  have hp4 : (9 : ZMod 13) ∈ R ∨ (10 : ZMod 13) ∈ R := hall (9, 10) (by decide)
  have hnoAdj (a b : ZMod 13) (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) (hba : b - a ∈ S) : False :=
    hRind ha hb hab ((circulantGraph_adj_iff h0 hsym).mpr hba)
  rcases hp1 with h2R | h7R
  · have h4R := hp2.resolve_left fun h3R => hnoAdj 2 3 h2R h3R (by decide) (by decide)
    have h9R := hp4.resolve_right fun h10R => hnoAdj 2 10 h2R h10R (by decide) (by decide)
    exact hnoAdj 4 9 h4R h9R (by decide) (by decide)
  · have h11R := hp3.resolve_left fun h6R => hnoAdj 6 7 h6R h7R (by decide) (by decide)
    have h4R := hp2.resolve_left fun h3R => hnoAdj 3 11 h3R h11R (by decide) (by decide)
    have h9R := hp4.resolve_right fun h10R => hnoAdj 10 11 h10R h11R (by decide) (by decide)
    exact hnoAdj 4 9 h4R h9R (by decide) (by decide)

/-- The Paley graph `circulantGraph {1, 2, 4, 8, 9, 13, 15, 16}` on `ZMod 17` has no `4`-clique
(via affine edge transitivity). -/
private theorem paley17_cliqueFree_four :
    let Q : Finset (ZMod 17) := {1, 2, 4, 8, 9, 13, 15, 16}
    (circulantGraph (Q : Set (ZMod 17))).CliqueFree 4 := by
  intro Q t ht
  have h0 : (0 : ZMod 17) ∉ Q := by decide
  have hsym : ∀ a ∈ Q, -a ∈ Q := by decide
  have hex_inv : ∀ d ∈ Q, ∃ e ∈ Q, e * d = 1 := by decide
  have hmulQ : ∀ a ∈ Q, ∀ b ∈ Q, a * b ∈ Q := by decide
  have hnoPair : ∀ a b : ZMod 17, a ≠ b → a ∈ Q → a - 1 ∈ Q → b ∈ Q → b - 1 ∈ Q →
      b - a ∈ Q → False := by decide
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by rw [ht.card_eq]; decide)
  have hvu : v - u ∈ Q := (circulantGraph_adj_iff h0 hsym).mp (ht.isClique hu hv huv)
  obtain ⟨invd, hinvQ, hinv_mul⟩ := hex_inv (v - u) hvu
  let f : ZMod 17 → ZMod 17 := fun x => invd * (x - u)
  have hf_inj : Function.Injective f :=
    (Function.LeftInverse.injective (g := ((v - u) * ·)) fun x => by
      dsimp only
      rw [← mul_assoc, mul_comm (v - u) invd, hinv_mul, one_mul]).comp sub_left_injective
  let t' := t.image f
  have h0t' : (0 : ZMod 17) ∈ t' := Finset.mem_image.mpr ⟨u, hu, by simp [f]⟩
  have h1t' : (1 : ZMod 17) ∈ t' := Finset.mem_image.mpr ⟨v, hv, by simp [f, hinv_mul]⟩
  have ht'_cl : ∀ a ∈ t', ∀ b ∈ t', a ≠ b → b - a ∈ Q := by
    intro a ha b hb hab
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hb
    have hxy : x ≠ y := fun h => hab (congrArg f h)
    have heq : f y - f x = invd * (y - x) := by dsimp [f]; ring
    exact heq ▸ hmulQ _ hinvQ _ ((circulantGraph_adj_iff h0 hsym).mp (ht.isClique hx hy hxy))
  have hRcard : #((t'.erase 0).erase 1) = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨by decide, h1t'⟩),
      Finset.card_erase_of_mem h0t', Finset.card_image_of_injective t hf_inj, ht.card_eq]
  obtain ⟨a, b, hab, hRab⟩ := Finset.card_eq_two.mp hRcard
  have ha : a ∈ (t'.erase 0).erase 1 := hRab.symm ▸ Finset.mem_insert_self a {b}
  have hb : b ∈ (t'.erase 0).erase 1 :=
    hRab.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [Finset.mem_erase] at ha hb
  exact hnoPair a b hab (by simpa using ht'_cl 0 h0t' a ha.2.2 ha.2.1.symm)
    (ht'_cl 1 h1t' a ha.2.2 ha.1.symm) (by simpa using ht'_cl 0 h0t' b hb.2.2 hb.2.1.symm)
    (ht'_cl 1 h1t' b hb.2.2 hb.1.symm) (ht'_cl a ha.2.2 b hb.2.2 hab)

/-- Exact Ramsey threshold `R(4, 4) = 18` (upper bound `R(4, 4) ≤ R(3, 4) + R(4, 3) = 18`;
lower bound witnessed by the self-complementary Paley graph on `ZMod 17`). -/
theorem ramseyNumber_four_four : ramseyNumber 4 4 = 18 := by
  have hle : ramseyNumber 4 4 ≤ 18 := by
    have h := ramseyNumber_succ_succ_le_add (k := 3) (l := 3) (by decide)
    rw [ramseyNumber_comm 4 3, ramseyNumber_three_four] at h
    exact h
  refine le_antisymm hle ?_
  have hlt := (card_lt_ramseyNumber_iff (V := ZMod 17) (k := 4) (l := 4)).mpr
  rw [ZMod.card 17] at hlt
  let Q : Finset (ZMod 17) := {1, 2, 4, 8, 9, 13, 15, 16}
  have h0 : (0 : ZMod 17) ∉ Q := by decide
  have hsym : ∀ a ∈ Q, -a ∈ Q := by decide
  have hmul3 : ∀ x : ZMod 17, x ≠ 0 → (x ∉ Q → 3 * x ∈ Q) := by decide
  have hinj3 : Function.Injective (fun x : ZMod 17 => 3 * x) :=
    Function.LeftInverse.injective (g := ((6 : ZMod 17) * ·)) fun x => by
      dsimp only
      rw [← mul_assoc, show (6 : ZMod 17) * 3 = 1 by decide, one_mul]
  refine hlt ⟨circulantGraph (Q : Set (ZMod 17)), paley17_cliqueFree_four, fun t ht => ?_⟩
  refine paley17_cliqueFree_four (t.image (3 * ·)) ⟨?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hb
    have huv : u ≠ v := fun h => hab (congrArg (3 * ·) h)
    have hnot : v - u ∉ Q := fun h =>
      ht.isIndepSet hu hv huv ((circulantGraph_adj_iff h0 hsym).mpr h)
    rw [circulantGraph_adj_iff h0 hsym, ← mul_sub]
    exact hmul3 (v - u) (sub_ne_zero.mpr huv.symm) hnot
  · rw [Finset.card_image_of_injective t hinj3, ht.card_eq]

end Cslib.ForMathlib.SimpleGraph

end
