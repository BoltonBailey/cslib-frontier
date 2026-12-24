/-
Copyright (c) 2026 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.Matching.Blossom.DualUpdate
import CslibFrontier.Foundations.Data.List.Finset

/-!
# Alternating-Forest State, Optimality Extraction, Grow, and Dual Steps

This module defines the primal-dual alternating-forest state (`ForestEntry`, `PhaseState`) for
Edmonds' weighted blossom algorithm on complete graphs `Fin n` ([Edmonds1965]; [KorteVygen2018],
Chapter 11), proves the phase invariant (`PhaseState.Valid`), derives perfect-matching optimality
when no exposed blossom remains (`PhaseState.Valid.sum_fullMatching_le`), and implements the
initialization (`initState`), phase reset (`startPhase`), tree-growth (`growStep`), and integer
primal-dual (`dualStep`) transitions with potential bounds.

This is part of Milestone 3 (`#20970`) toward Edmonds' polynomial-time weighted blossom algorithm
and polynomial-time Christofides `3/2`-approximation for metric TSP.

## Main definitions

* `Cslib.Algorithms.Lean.Matching.ForestEntry`: top-level labeled blossom with optional tree parent
  edge.
* `Cslib.Algorithms.Lean.Matching.PhaseState`: primal-dual and alternating-forest state.
* `Cslib.Algorithms.Lean.Matching.PhaseState.Valid`: full primal-dual, alternating-forest,
  parent-before-child ordering, and parity invariant.
* `Cslib.Algorithms.Lean.Matching.PhaseState.potential`: phase termination potential `Φ ≤ 2 * n`.
* `Cslib.Algorithms.Lean.Matching.PhaseState.initState`, `PhaseState.startPhase`,
  `PhaseState.growStep`, `PhaseState.dualStep`: state transitions.

## Main results

* `PhaseState.Valid.endpoints_fullMatching_perm`, `PhaseState.Valid.sum_fullMatching_le`: when
  `st.exposedCount = 0`, `st.fullMatching` is a minimum-weight perfect matching on `Fin n`.
* `PhaseState.Valid.potential_le`: `st.potential ≤ 2 * n`.
* `PhaseState.valid_initState`, `PhaseState.valid_startPhase`: initialization and phase reset
  preserve `Valid`.
* `PhaseState.valid_growStep`, `PhaseState.potential_growStep_lt`: tree growth preserves `Valid`
  and strictly decreases `potential`.
* `PhaseState.valid_dualStep`: dual step preserves `Valid`.

## References

* [J. Edmonds, *Maximum matching and a polyhedron with 0,1-vertices*][Edmonds1965]
* [B. Korte, J. Vygen, *Combinatorial Optimization: Theory and Algorithms*][KorteVygen2018],
  Chapter 11.
-/

public section

namespace Cslib.Algorithms.Lean.Matching

open Cslib.Algorithms.Lean.VertexCover

variable {n : ℕ}

/-! ### Undirected matching membership helpers -/

/-- Whether an unordered edge `{a, b}` appears in an edge list `M` (in either orientation). -/
@[expose] def PairMatched (M : List (Fin n × Fin n)) (a b : Fin n) : Prop :=
  (a, b) ∈ M ∨ (b, a) ∈ M

theorem PairMatched.symm {M : List (Fin n × Fin n)} {a b : Fin n} (h : PairMatched M a b) :
    PairMatched M b a :=
  Or.symm h

theorem PairMatched.mem_endpoints_left {M : List (Fin n × Fin n)} {a b : Fin n}
    (h : PairMatched M a b) : a ∈ endpoints M := by
  rcases h with h | h
  · exact mem_endpoints.mpr ⟨(a, b), h, Or.inl rfl⟩
  · exact mem_endpoints.mpr ⟨(b, a), h, Or.inr rfl⟩

theorem PairMatched.mem_endpoints_right {M : List (Fin n × Fin n)} {a b : Fin n}
    (h : PairMatched M a b) : b ∈ endpoints M :=
  h.symm.mem_endpoints_left

theorem PairMatched.unique_right {M : List (Fin n × Fin n)} (hnd : (endpoints M).Nodup)
    {a b c : Fin n} (hb : PairMatched M a b) (hc : PairMatched M a c) : b = c := by
  induction M with
  | nil => cases hb with | inl h => cases h | inr h => cases h
  | cons e M ih =>
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hne, h1M⟩, h2M, hndM⟩ := hnd
    have hnot : ∀ x, ¬ PairMatched M e.1 x ∧ ¬ PairMatched M e.2 x := fun x =>
      ⟨fun h => h1M h.mem_endpoints_left, fun h => h2M h.mem_endpoints_left⟩
    rcases hb with hb | hb <;> rcases List.mem_cons.mp hb with hbe | hbM <;>
      rcases hc with hc | hc <;> rcases List.mem_cons.mp hc with hce | hcM
    · exact (Prod.mk.inj (hbe.trans hce.symm)).2
    · exact absurd (Or.inl hcM) (hbe ▸ (hnot c).1)
    · subst hbe
      exact absurd (Prod.mk.inj hce).2 (by simpa using hne)
    · exact absurd (Or.inr hcM) (hbe ▸ (hnot c).1)
    · exact absurd (Or.inl hbM) (hce ▸ (hnot b).1)
    · exact ih hndM (Or.inl hbM) (Or.inl hcM)
    · exact absurd (Or.inl hbM) (hce ▸ (hnot b).2)
    · exact ih hndM (Or.inl hbM) (Or.inr hcM)
    · subst hbe
      exact absurd (Prod.mk.inj hce).1.symm (by simpa using hne)
    · exact absurd (Or.inl hcM) (hbe ▸ (hnot c).2)
    · exact (Prod.mk.inj (hbe.trans hce.symm)).1
    · exact absurd (Or.inr hcM) (hbe ▸ (hnot c).2)
    · exact absurd (Or.inr hbM) (hce ▸ (hnot b).1)
    · exact ih hndM (Or.inr hbM) (Or.inl hcM)
    · exact absurd (Or.inr hbM) (hce ▸ (hnot b).2)
    · exact ih hndM (Or.inr hbM) (Or.inr hcM)

theorem PairMatched.ne {M : List (Fin n × Fin n)} (hnd : (endpoints M).Nodup)
    {a b : Fin n} (h : PairMatched M a b) : a ≠ b := by
  induction M with
  | nil => cases h with | inl h => cases h | inr h => cases h
  | cons e M ih =>
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
    rcases h with h | h <;> rcases List.mem_cons.mp h with he | hM
    · subst he; exact hnd.1.1
    · exact ih hnd.2.2 (Or.inl hM)
    · subst he; exact Ne.symm hnd.1.1
    · exact ih hnd.2.2 (Or.inr hM)

/-- Find the vertex matched to `a` in `M`, if any. -/
@[expose] def findMatchedPartner (M : List (Fin n × Fin n)) (a : Fin n) : Option (Fin n) :=
  match M with
  | [] => none
  | (u, v) :: rest =>
      if u = a then some v
      else if v = a then some u
      else findMatchedPartner rest a

theorem findMatchedPartner_eq_some_iff {M : List (Fin n × Fin n)} (hnd : (endpoints M).Nodup)
    {a b : Fin n} : findMatchedPartner M a = some b ↔ PairMatched M a b := by
  induction M with
  | nil => simp [findMatchedPartner, PairMatched]
  | cons e M ih =>
    rcases e with ⟨u, v⟩
    have hnd_all := hnd
    simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hne, huM⟩, hvM, hndM⟩ := hnd
    simp only [findMatchedPartner]
    by_cases hua : u = a
    · subst hua
      simp only [↓reduceIte, Option.some.injEq]
      refine ⟨fun h => h ▸ Or.inl List.mem_cons_self, fun h => ?_⟩
      exact PairMatched.unique_right hnd_all (Or.inl List.mem_cons_self) h
    · simp only [hua, ↓reduceIte]
      by_cases hva : v = a
      · subst hva
        simp only [↓reduceIte, Option.some.injEq]
        refine ⟨fun h => h ▸ Or.inr List.mem_cons_self, fun h => ?_⟩
        exact PairMatched.unique_right hnd_all (Or.inr List.mem_cons_self) h
      · simp only [hva, ↓reduceIte, ih hndM, PairMatched, List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro (h | h)
          · exact Or.inl (Or.inr h)
          · exact Or.inr (Or.inr h)
        · rintro ((⟨h1, _⟩ | h) | (⟨_, h2⟩ | h))
          · exact absurd h1.symm hua
          · exact Or.inl h
          · exact absurd h2.symm hva
          · exact Or.inr h

theorem findMatchedPartner_isSome_iff {M : List (Fin n × Fin n)} (hnd : (endpoints M).Nodup)
    {a : Fin n} : (findMatchedPartner M a).isSome ↔ a ∈ endpoints M := by
  constructor
  · intro h
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp h
    exact ((findMatchedPartner_eq_some_iff hnd).mp hb).mem_endpoints_left
  · intro h
    obtain ⟨⟨u, v⟩, huv, ha⟩ := mem_endpoints.mp h
    rcases ha with rfl | rfl
    · exact Option.isSome_iff_exists.mpr ⟨v, (findMatchedPartner_eq_some_iff hnd).mpr (Or.inl huv)⟩
    · exact Option.isSome_iff_exists.mpr ⟨u, (findMatchedPartner_eq_some_iff hnd).mpr (Or.inr huv)⟩

/-- Remove the first edge matching `{a, b}` (in either orientation) from `M`. -/
@[expose] def removeMatchingEdge (M : List (Fin n × Fin n)) (a b : Fin n) :
    List (Fin n × Fin n) :=
  match M with
  | [] => []
  | (u, v) :: rest =>
      if (u = a ∧ v = b) ∨ (u = b ∧ v = a) then rest
      else (u, v) :: removeMatchingEdge rest a b

theorem removeMatchingEdge_subset (M : List (Fin n × Fin n)) (a b : Fin n) :
    removeMatchingEdge M a b ⊆ M := by
  induction M with
  | nil => simp [removeMatchingEdge]
  | cons e M ih =>
    rcases e with ⟨u, v⟩
    simp only [removeMatchingEdge]
    split_ifs
    · exact List.subset_cons_self _ _
    · exact List.cons_subset_cons _ ih

theorem removeMatchingEdge_sublist (M : List (Fin n × Fin n)) (a b : Fin n) :
    (removeMatchingEdge M a b).Sublist M := by
  induction M with
  | nil => exact .slnil
  | cons e M ih =>
    rcases e with ⟨u, v⟩
    simp only [removeMatchingEdge]
    split_ifs
    · exact List.sublist_cons_self _ _
    · exact ih.cons_cons _

theorem endpoints_removeMatchingEdge_perm {M : List (Fin n × Fin n)} {a b : Fin n}
    (h : PairMatched M a b) :
    (a :: b :: endpoints (removeMatchingEdge M a b)).Perm (endpoints M) := by
  induction M with
  | nil => cases h with | inl h => cases h | inr h => cases h
  | cons e M ih =>
    rcases e with ⟨u, v⟩
    simp only [removeMatchingEdge]
    split_ifs with heq
    · rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .refl _
      · exact List.Perm.swap _ _ _
    · have hM : PairMatched M a b := by
        rcases h with h | h <;> rcases List.mem_cons.mp h with h1 | hM
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact absurd (Or.inl ⟨rfl, rfl⟩) heq
        · exact Or.inl hM
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          exact absurd (Or.inr ⟨rfl, rfl⟩) heq
        · exact Or.inr hM
      simp only [endpoints]
      have h1 : (a :: b :: u :: v :: endpoints (removeMatchingEdge M a b)).Perm
          (u :: v :: a :: b :: endpoints (removeMatchingEdge M a b)) := by
        have s1 := List.Perm.cons a (List.Perm.swap u b (v :: endpoints (removeMatchingEdge M a b)))
        have s2 := List.Perm.swap u a (b :: v :: endpoints (removeMatchingEdge M a b))
        have s3 := List.Perm.cons u (List.Perm.cons a
          (List.Perm.swap v b (endpoints (removeMatchingEdge M a b))))
        have s4 := List.Perm.cons u (List.Perm.swap v a (b :: endpoints (removeMatchingEdge M a b)))
        exact ((s1.trans s2).trans s3).trans s4
      exact h1.trans ((ih hM).cons v |>.cons u)

theorem pairMatched_removeMatchingEdge_iff {M : List (Fin n × Fin n)} (hnd : (endpoints M).Nodup)
    {a b x y : Fin n} (hab : PairMatched M a b) :
    PairMatched (removeMatchingEdge M a b) x y ↔
      PairMatched M x y ∧ x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b := by
  constructor
  · intro hxy
    have hperm := endpoints_removeMatchingEdge_perm hab
    have hnd' : (a :: b :: endpoints (removeMatchingEdge M a b)).Nodup := hperm.nodup_iff.mpr hnd
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
    obtain ⟨⟨_, ha_ep⟩, hb_ep, _⟩ := hnd'
    have hsub := removeMatchingEdge_subset M a b
    refine ⟨hxy.imp (fun h => hsub h) (fun h => hsub h), ?_, ?_, ?_, ?_⟩
    · rintro rfl; exact ha_ep hxy.mem_endpoints_left
    · rintro rfl; exact hb_ep hxy.mem_endpoints_left
    · rintro rfl; exact ha_ep hxy.mem_endpoints_right
    · rintro rfl; exact hb_ep hxy.mem_endpoints_right
  · rintro ⟨hM, hxa, hxb, hya, hyb⟩
    induction M with
    | nil => cases hM with | inl h => cases h | inr h => cases h
    | cons e M ih =>
      rcases e with ⟨u, v⟩
      simp only [endpoints, List.nodup_cons, List.mem_cons, not_or] at hnd
      simp only [removeMatchingEdge]
      split_ifs with heq
      · rcases hM with hM | hM <;> rcases List.mem_cons.mp hM with h1 | hM
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd rfl hxa
          · exact absurd rfl hxb
        · exact Or.inl hM
        · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact absurd rfl hya
          · exact absurd rfl hyb
        · exact Or.inr hM
      · have habM : PairMatched M a b := by
          rcases hab with h | h <;> rcases List.mem_cons.mp h with h1 | h1
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
            exact absurd (Or.inl ⟨rfl, rfl⟩) heq
          · exact Or.inl h1
          · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
            exact absurd (Or.inr ⟨rfl, rfl⟩) heq
          · exact Or.inr h1
        rcases hM with hM | hM <;> rcases List.mem_cons.mp hM with h1 | hM
        · exact Or.inl (h1 ▸ List.mem_cons_self)
        · exact (ih hnd.2.2 habM (Or.inl hM)).imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)
        · exact Or.inr (h1 ▸ List.mem_cons_self)
        · exact (ih hnd.2.2 habM (Or.inr hM)).imp (List.mem_cons_of_mem _)
            (List.mem_cons_of_mem _)

/-! ### Blossom structural helpers -/

/-- Every cycle edge in `b.allEdges` connects two distinct vertices inside `b.verts`. -/
theorem Blossom.mem_verts_of_mem_allEdges :
    ∀ {b : Blossom n}, b.StructValid → ∀ {e : Fin n × Fin n}, e ∈ b.allEdges →
      e.1 ∈ b.verts ∧ e.2 ∈ b.verts ∧ e.1 ≠ e.2
  | .leaf _, _, _, he => by rw [Blossom.allEdges_leaf] at he; cases he
  | .node w head tail, hb, e, he => by
    obtain ⟨htail, hsub, hdisj, halign, _⟩ := (Blossom.structValid_node_iff w head tail).mp hb
    rw [Blossom.allEdges_node, List.mem_append] at he
    rcases he with he | he
    · obtain ⟨s, hs, hes⟩ := List.mem_flatMap.mp he
      have hsz := Blossom.sizeOf_sub_lt_node_of_mem w head tail hs
      obtain ⟨h1, h2, hne⟩ := Blossom.mem_verts_of_mem_allEdges (hsub s hs) hes
      exact ⟨Blossom.mem_verts_node_iff.mpr ⟨s, hs, h1⟩,
        Blossom.mem_verts_node_iff.mpr ⟨s, hs, h2⟩, hne⟩
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hs
      have ha := halign k hk
      have hne_idx : k ≠ (k + 1) % (head :: tail).length := by
        have hlen : 3 ≤ (head :: tail).length := by simp only [List.length_cons]; omega
        by_cases hlast : k + 1 < (head :: tail).length
        · rw [Nat.mod_eq_of_lt hlast]; omega
        · have : k + 1 = (head :: tail).length := by omega
          rw [this, Nat.mod_self]; omega
      have hk' : (k + 1) % (head :: tail).length < (head :: tail).length :=
        Nat.mod_lt _ (List.length_pos_of_ne_nil (List.cons_ne_nil head tail))
      have hdisj_k : Disjoint (head :: tail)[k].sub.verts
          (head :: tail)[(k + 1) % (head :: tail).length].sub.verts := by
        rcases Nat.lt_or_gt_of_ne hne_idx with hlt | hgt
        · exact List.pairwise_iff_getElem.mp hdisj k _ hk hk' hlt
        · exact (List.pairwise_iff_getElem.mp hdisj _ k hk' hk hgt).symm
      exact ⟨Blossom.mem_verts_node_iff.mpr ⟨_, List.getElem_mem hk, ha.1⟩,
        Blossom.mem_verts_node_iff.mpr ⟨_, List.getElem_mem hk', ha.2⟩,
        fun heq => by
          simp only [CycleEdge.toPair] at heq
          exact Finset.disjoint_left.mp hdisj_k ha.1 (heq ▸ ha.2)⟩
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using hsz

/-- Every valid blossom satisfies `2 * nonTrivialCount + 1 ≤ verts.card`. -/
theorem Blossom.two_mul_nonTrivialCount_le_card :
    ∀ {b : Blossom n}, b.StructValid → 2 * b.nonTrivialCount + 1 ≤ b.verts.card
  | .leaf v, _ => by
    rw [Blossom.nonTrivialCount, Blossom.verts_leaf]
    simp
  | .node w head tail, hb => by
    obtain ⟨htail, hsub, hdisj, _, _⟩ := (Blossom.structValid_node_iff w head tail).mp hb
    have hnt : (Blossom.node w head tail).nonTrivialCount =
        1 + ((head :: tail).map fun s => s.sub.nonTrivialCount).sum := by
      rw [Blossom.nonTrivialCount]
      congr 2
      rw [List.map_attach_eq_pmap, List.pmap_eq_map]
    have hcard : (Blossom.node w head tail).verts.card =
        ((head :: tail).map fun s => s.sub.verts.card).sum := by
      rw [Blossom.verts_node]
      have hp : ((head :: tail).map fun s => s.sub.verts).Pairwise Disjoint :=
        List.pairwise_map.mpr hdisj
      simpa only [List.map_map, Function.comp_def] using
        Cslib.ForMathlib.Finset.card_foldr_union_of_pairwise hp
    have hih : ∀ s ∈ head :: tail, 2 * s.sub.nonTrivialCount + 1 ≤ s.sub.verts.card :=
      fun s hs => by
      have hsz := Blossom.sizeOf_sub_lt_node_of_mem w head tail hs
      exact Blossom.two_mul_nonTrivialCount_le_card (hsub s hs)
    have hsum : ((head :: tail).map fun s => 2 * s.sub.nonTrivialCount + 1).sum ≤
        ((head :: tail).map fun s => s.sub.verts.card).sum :=
      List.sum_le_sum hih
    have hlin : ((head :: tail).map fun s => 2 * s.sub.nonTrivialCount + 1).sum =
        2 * ((head :: tail).map fun s => s.sub.nonTrivialCount).sum + (head :: tail).length := by
      clear hih hsum hcard hnt hsub hdisj htail hb
      induction (head :: tail) with
      | nil => simp
      | cons s l ih => simp [ih]; omega
    rw [hnt, hcard]
    simp only [List.length_cons] at hlin
    omega
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using hsz

/-- Within any structurally valid blossom whose cycle edges are all tight under `2 * δ`, all
vertices have the same parity of `effPot`. -/
theorem effPot_parity_inside_blossom {d : OddSetDual n} {δ : Fin n → Fin n → ℕ} :
    ∀ {b : Blossom n}, b.StructValid →
      (∀ e ∈ b.allEdges, d.edgeDual e = 2 * (δ e.1 e.2 : ℤ)) →
      ∀ u ∈ b.verts, ∀ v ∈ b.verts, Even (d.effPot u) ↔ Even (d.effPot v)
  | .leaf x, _, _, u, hu, v, hv => by
    rw [Blossom.verts_leaf, Finset.mem_singleton] at hu hv
    subst hu; subst hv; rfl
  | .node w head tail, hb, htight, u, hu, v, hv => by
    obtain ⟨_, hsub, _, halign, _⟩ := (Blossom.structValid_node_iff w head tail).mp hb
    set ring := head :: tail
    have hslot_par : ∀ s ∈ ring, ∀ x ∈ s.sub.verts, ∀ y ∈ s.sub.verts,
        Even (d.effPot x) ↔ Even (d.effPot y) := fun s hs => by
      have hsz := Blossom.sizeOf_sub_lt_node_of_mem w head tail hs
      exact effPot_parity_inside_blossom (hsub s hs) (fun e he =>
        htight e (by
          rw [Blossom.allEdges_node, List.mem_append]
          exact Or.inl (List.mem_flatMap.mpr ⟨s, hs, he⟩)))
    have hstep : ∀ (k : ℕ) (hk : k + 1 < ring.length),
        Even (d.effPot ring[k].sub.base) ↔ Even (d.effPot ring[k + 1].sub.base) := by
      intro k hk
      have hk0 : k < ring.length := by omega
      have ha := halign k hk0
      have hmod : (k + 1) % ring.length = k + 1 := Nat.mod_eq_of_lt hk
      simp only [hmod] at ha
      have he_mem : ring[k].edge.toPair ∈ (Blossom.node w head tail).allEdges := by
        rw [Blossom.allEdges_node, List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨ring[k], List.getElem_mem hk0, rfl⟩)
      have hev : Even (d.edgeDual ring[k].edge.toPair) :=
        ⟨(δ ring[k].edge.exitVert ring[k].edge.nextEntry : ℤ), by
          rw [htight _ he_mem, two_mul]; rfl⟩
      have hpar_e := (d.even_edgeDual_iff_effPot_parity _ _).mp hev
      have hp1 := hslot_par ring[k] (List.getElem_mem hk0) _ (Blossom.base_mem_verts _) _ ha.1
      have hp2 := hslot_par ring[k + 1] (List.getElem_mem hk) _ ha.2 _ (Blossom.base_mem_verts _)
      exact hp1.trans (hpar_e.trans hp2)
    have hto0 : ∀ (k : ℕ) (hk : k < ring.length),
        Even (d.effPot ring[k].sub.base) ↔ Even (d.effPot ring[0].sub.base) := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ k ih => intro hk; exact (hstep k hk).symm.trans (ih (by omega))
    obtain ⟨su, hsu, hus⟩ := Blossom.mem_verts_node_iff.mp hu
    obtain ⟨sv, hsv, hvs⟩ := Blossom.mem_verts_node_iff.mp hv
    obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hsu
    obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hsv
    exact (hslot_par _ (List.getElem_mem hiu) _ hus _ (Blossom.base_mem_verts _)).trans
      ((hto0 iu hiu).trans ((hto0 iv hiv).symm.trans
        (hslot_par _ (List.getElem_mem hiv) _ (Blossom.base_mem_verts _) _ hvs)))
termination_by b => sizeOf b
decreasing_by simpa only [Blossom.node.sizeOf_spec] using hsz

/-! ### Alternating-forest state and invariants -/

/-- A top-level blossom entry in the alternating forest. -/
structure ForestEntry (n : ℕ) where
  /-- The top-level blossom tree. -/
  blossom : Blossom n
  /-- Alternating-forest label (`outer`, `inner`, or `free`). -/
  label : BlossomLabel
  /-- Tree parent edge `(u, v)` with `u` in the parent blossom and `v` in `blossom`, or `none`
  for exposed roots and `free` blossoms. -/
  parentEdge : Option (Fin n × Fin n)

/-- Full primal-dual and alternating-forest state for Edmonds' weighted blossom algorithm. -/
structure PhaseState (n : ℕ) where
  /-- Integer vertex potentials `y : Fin n → ℤ`. -/
  vertexPot : Fin n → ℤ
  /-- Top-level forest entries in parent-before-child order. -/
  entries : List (ForestEntry n)
  /-- External matching edges between bases of distinct top-level blossoms. -/
  extMatch : List (Fin n × Fin n)

namespace PhaseState

/-- Extract the underlying `DualState n` (forgetting parent pointers and external matching). -/
@[expose] def toDualState (st : PhaseState n) : DualState n where
  vertexPot := st.vertexPot
  topLevel := st.entries.map fun fe => ⟨fe.blossom, fe.label⟩

/-- Full matching carried by `st`: external matching edges plus all internal blossom edges. -/
@[expose] def fullMatching (st : PhaseState n) : List (Fin n × Fin n) :=
  st.extMatch ++ st.entries.flatMap fun fe => fe.blossom.internalMatching

/-- Number of exposed (unmatched) top-level blossoms in `st`. -/
@[expose] def exposedCount (st : PhaseState n) : ℕ :=
  st.entries.countP fun fe => decide (fe.blossom.base ∉ endpoints st.extMatch)

/-- Number of vertices currently belonging to `outer` top-level blossoms. -/
@[expose] def outerVertsCount (st : PhaseState n) : ℕ :=
  (st.entries.filter fun fe => fe.label == .outer).map (fun fe => fe.blossom.verts.card) |>.sum

/-- Total count of non-trivial blossoms (nested or top-level) inside non-`outer` top-level
entries. -/
@[expose] def nonOuterNonTrivialCount (st : PhaseState n) : ℕ :=
  (st.entries.filter fun fe => fe.label != .outer).map
    (fun fe => fe.blossom.nonTrivialCount) |>.sum

/-- Phase termination potential: `(n - outerVertsCount) + nonOuterNonTrivialCount`.
Strictly decreases on every `grow`, `contract`, and `expand` step and is bounded by `2 * n`. -/
@[expose] def potential (st : PhaseState n) : ℕ :=
  (n - st.outerVertsCount) + st.nonOuterNonTrivialCount

/-- Complete primal-dual and alternating-forest invariant of `PhaseState n` with respect to
cost function `δ : Fin n → Fin n → ℕ` (under `2 * δ` scaling). -/
structure Valid (st : PhaseState n) (δ : Fin n → Fin n → ℕ) : Prop where
  /-- Top-level blossoms are structurally valid and partition `Fin n`. -/
  isPart : st.toDualState.IsPartition
  /-- Dual feasibility for doubled costs `2 * δ`. -/
  feasible : (st.toDualState.toOddSetDual isPart).IsFeasible fun u v => 2 * (δ u v : ℤ)
  /-- External matching endpoints are duplicate-free. -/
  extNodup : (endpoints st.extMatch).Nodup
  /-- Every external matching endpoint is the base of some top-level blossom. -/
  extBases : ∀ v ∈ endpoints st.extMatch, ∃ fe ∈ st.entries, fe.blossom.base = v
  /-- Every external matching edge is dual-tight. -/
  extTight : ∀ e ∈ st.extMatch,
    (st.toDualState.toOddSetDual isPart).edgeDual e = 2 * (δ e.1 e.2 : ℤ)
  /-- Every cycle edge inside every top-level blossom is dual-tight. -/
  blossomTight : ∀ fe ∈ st.entries, ∀ e ∈ fe.blossom.allEdges,
    (st.toDualState.toOddSetDual isPart).edgeDual e = 2 * (δ e.1 e.2 : ℤ)
  /-- Every `free` entry has no parent edge and is matched to another `free` entry. -/
  freeSpec : ∀ fe ∈ st.entries, fe.label = .free →
    fe.parentEdge = none ∧
    ∃ partner ∈ st.entries, partner.label = .free ∧
      PairMatched st.extMatch fe.blossom.base partner.blossom.base
  /-- Every root `outer` entry (`parentEdge = none`) is exposed. -/
  outerRootSpec : ∀ fe ∈ st.entries, fe.label = .outer → fe.parentEdge = none →
    fe.blossom.base ∉ endpoints st.extMatch
  /-- Every non-root `outer` entry has an earlier `inner` parent matched to it by `extMatch`. -/
  outerChildSpec : ∀ (i : ℕ) (hi : i < st.entries.length),
    st.entries[i].label = .outer → ∀ p, st.entries[i].parentEdge = some p →
      ∃ (j : ℕ) (hj : j < i), st.entries[j].label = .inner ∧
        p = (st.entries[j].blossom.base, st.entries[i].blossom.base) ∧
        PairMatched st.extMatch p.1 p.2
  /-- Every `inner` entry has an earlier `outer` parent via a tight edge and a later `outer`
  child matched to it by `extMatch`. -/
  innerSpec : ∀ (i : ℕ) (hi : i < st.entries.length),
    st.entries[i].label = .inner →
      (∃ p, st.entries[i].parentEdge = some p ∧
        ∃ (j : ℕ) (hj : j < i), st.entries[j].label = .outer ∧
          p.1 ∈ st.entries[j].blossom.verts ∧ p.2 ∈ st.entries[i].blossom.verts ∧
          (st.toDualState.toOddSetDual isPart).edgeDual p = 2 * (δ p.1 p.2 : ℤ)) ∧
      (∃ (k : ℕ) (hk : k < st.entries.length), i < k ∧
        st.entries[k].label = .outer ∧
        st.entries[k].parentEdge =
          some (st.entries[i].blossom.base, st.entries[k].blossom.base) ∧
        PairMatched st.extMatch st.entries[i].blossom.base st.entries[k].blossom.base)
  /-- All `outer` and `inner` vertices share a common parity of `effPot`. -/
  parity : ∃ p : Prop, ∀ fe ∈ st.entries, fe.label ≠ .free →
    ∀ v ∈ fe.blossom.verts, Even ((st.toDualState.toOddSetDual isPart).effPot v) ↔ p
  /-- The number of exposed blossoms is even. -/
  evenExposed : Even st.exposedCount
  /-- Every exposed top-level blossom has nonnegative effective potential at its base. -/
  exposedNonneg : ∀ fe ∈ st.entries, fe.blossom.base ∉ endpoints st.extMatch →
    0 ≤ (st.toDualState.toOddSetDual isPart).effPot fe.blossom.base

/-! ### Shared odd-set permutation helper for `toOddSetDual` -/

private theorem toOddSets_flatMap_eq_blossom_list (l : List (ForestEntry n))
    (hl : ∀ fe ∈ l, fe.blossom.StructValid) :
    ((l.map fun fe => (⟨fe.blossom, fe.label⟩ : LabeledBlossom n)).attach.flatMap
      fun x => x.val.blossom.toOddSets (by
        obtain ⟨fe, hfe, hfe_eq⟩ := List.mem_map.mp x.property
        exact congrArg LabeledBlossom.blossom hfe_eq ▸ hl fe hfe)) =
    ((l.map ForestEntry.blossom).attach.flatMap fun x => x.val.toOddSets (by
      obtain ⟨fe, hfe, hfe_eq⟩ := List.mem_map.mp x.property
      exact hfe_eq ▸ hl fe hfe)) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change (((⟨a.blossom, a.label⟩ : LabeledBlossom n) ::
        l.map fun fe => (⟨fe.blossom, fe.label⟩ : LabeledBlossom n)).attach.flatMap _) =
      ((a.blossom :: l.map ForestEntry.blossom).attach.flatMap _)
    rw [List.attach_cons, List.attach_cons, List.flatMap_cons, List.flatMap_cons,
      List.flatMap_map, List.flatMap_map]
    exact congrArg (a.blossom.toOddSets _ ++ ·) (ih fun f hf => hl f (List.mem_cons_of_mem _ hf))

private theorem toOddSets_flatMap_perm :
    ∀ {bs₁ bs₂ : List (Blossom n)}, bs₁.Perm bs₂ →
      ∀ (h₁ : ∀ b ∈ bs₁, b.StructValid) (h₂ : ∀ b ∈ bs₂, b.StructValid),
      (bs₁.attach.flatMap fun x => x.val.toOddSets (h₁ x.val x.property)).Perm
        (bs₂.attach.flatMap fun x => x.val.toOddSets (h₂ x.val x.property))
  | _, _, .nil, _, _ => .nil
  | _, _, .cons b hperm, h₁, h₂ => by
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map]
    exact (toOddSets_flatMap_perm hperm (fun x hx => h₁ x (List.mem_cons_of_mem _ hx))
      (fun x hx => h₂ x (List.mem_cons_of_mem _ hx))).append_left _
  | _, _, .swap b₁ b₂ l, h₁, h₂ => by
    simp only [List.attach_cons, List.flatMap_cons, List.flatMap_map, ← List.append_assoc]
    exact List.perm_append_comm.append_right _
  | _, _, .trans hab hbc, h₁, h₂ =>
    have hmid : ∀ b ∈ _, Blossom.StructValid b := fun b hb => h₁ b (hab.symm.subset hb)
    (toOddSets_flatMap_perm hab h₁ hmid).trans (toOddSets_flatMap_perm hbc hmid h₂)

private theorem toOddSets_flatMap_eq_of_eq {bs₁ bs₂ : List (Blossom n)} (h : bs₁ = bs₂)
    (h₁ : ∀ b ∈ bs₁, b.StructValid) (h₂ : ∀ b ∈ bs₂, b.StructValid) :
    (bs₁.attach.flatMap fun x => x.val.toOddSets (h₁ x.val x.property)) =
      (bs₂.attach.flatMap fun x => x.val.toOddSets (h₂ x.val x.property)) := by
  subst h
  rfl

private theorem map_blossom_structValid {st : PhaseState n} (hp : st.toDualState.IsPartition) :
    ∀ b ∈ st.entries.map ForestEntry.blossom, b.StructValid := by
  intro b hb
  obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hb
  exact hp.1 ⟨fe.blossom, fe.label⟩ (List.mem_map_of_mem hfe)

private theorem oddSets_eq_blossom_flatMap {st : PhaseState n}
    (hp : st.toDualState.IsPartition) :
    (st.toDualState.toOddSetDual hp).oddSets =
      ((st.entries.map ForestEntry.blossom).attach.flatMap fun x =>
        x.val.toOddSets (map_blossom_structValid hp x.val x.property)) := by
  simp only [DualState.toOddSetDual, toDualState]
  exact toOddSets_flatMap_eq_blossom_list st.entries
    (fun fe hfe => hp.1 ⟨fe.blossom, fe.label⟩ (List.mem_map_of_mem hfe))

/-- If two `PhaseState`s have permuted lists of top-level blossoms, their extracted `oddSets`
lists are permutations of each other. -/
theorem oddSets_perm_of_map_blossom_perm {st₁ st₂ : PhaseState n}
    (hp₁ : st₁.toDualState.IsPartition) (hp₂ : st₂.toDualState.IsPartition)
    (hperm : (st₁.entries.map ForestEntry.blossom).Perm (st₂.entries.map ForestEntry.blossom)) :
    (st₁.toDualState.toOddSetDual hp₁).oddSets.Perm
      (st₂.toDualState.toOddSetDual hp₂).oddSets := by
  rw [oddSets_eq_blossom_flatMap hp₁, oddSets_eq_blossom_flatMap hp₂]
  exact toOddSets_flatMap_perm hperm (map_blossom_structValid hp₁) (map_blossom_structValid hp₂)

/-- If two `PhaseState`s have identical lists of top-level blossoms and identical vertex potentials,
their extracted `OddSetDual`s are equal. -/
theorem toOddSetDual_eq_of_map_blossom_eq {st₁ st₂ : PhaseState n}
    (hp₁ : st₁.toDualState.IsPartition) (hp₂ : st₂.toDualState.IsPartition)
    (hv : st₁.vertexPot = st₂.vertexPot)
    (hb : st₁.entries.map ForestEntry.blossom = st₂.entries.map ForestEntry.blossom) :
    st₁.toDualState.toOddSetDual hp₁ = st₂.toDualState.toOddSetDual hp₂ :=
  OddSetDual.ext hv <| by
    rw [oddSets_eq_blossom_flatMap hp₁, oddSets_eq_blossom_flatMap hp₂]
    exact toOddSets_flatMap_eq_of_eq hb (map_blossom_structValid hp₁) (map_blossom_structValid hp₂)

/-! ### Basic consequences of `Valid` and potential bound -/

theorem Valid.entry_structValid {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {fe : ForestEntry n} (hfe : fe ∈ st.entries) : fe.blossom.StructValid :=
  hv.isPart.1 ⟨fe.blossom, fe.label⟩ (List.mem_map_of_mem hfe)

theorem Valid.pairwise_disjoint {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) :
    st.entries.Pairwise fun fe₁ fe₂ => Disjoint fe₁.blossom.verts fe₂.blossom.verts := by
  have hp := hv.isPart.2.1
  simp only [toDualState, List.pairwise_map] at hp
  exact hp

theorem Valid.nodup_entries {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) : st.entries.Nodup := by
  refine hv.pairwise_disjoint.imp_of_mem fun {a b} _ _ hdisj heq => ?_
  subst heq
  exact Finset.disjoint_left.mp hdisj (Blossom.base_mem_verts a.blossom)
    (Blossom.base_mem_verts a.blossom)

theorem Valid.unique_entry_of_mem {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {fe₁ fe₂ : ForestEntry n} (h₁ : fe₁ ∈ st.entries) (h₂ : fe₂ ∈ st.entries)
    {v : Fin n} (hv₁ : v ∈ fe₁.blossom.verts) (hv₂ : v ∈ fe₂.blossom.verts) : fe₁ = fe₂ := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp h₂
  by_cases hij : i = j
  · subst hij; rfl
  · rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · exact absurd hv₂ (Finset.disjoint_left.mp
        (List.pairwise_iff_getElem.mp hv.pairwise_disjoint i j hi hj hlt) hv₁)
    · exact absurd hv₁ (Finset.disjoint_left.mp
        (List.pairwise_iff_getElem.mp hv.pairwise_disjoint j i hj hi hgt) hv₂)

theorem Valid.unique_entry_idx {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {i j : ℕ} (hi : i < st.entries.length) (hj : j < st.entries.length)
    {v : Fin n} (hv₁ : v ∈ st.entries[i].blossom.verts)
    (hv₂ : v ∈ st.entries[j].blossom.verts) : i = j := by
  by_contra hij
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · exact Finset.disjoint_left.mp
      (List.pairwise_iff_getElem.mp hv.pairwise_disjoint i j hi hj hlt) hv₁ hv₂
  · exact Finset.disjoint_left.mp
      (List.pairwise_iff_getElem.mp hv.pairwise_disjoint j i hj hi hgt) hv₂ hv₁

theorem Valid.base_eq_iff {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {fe₁ fe₂ : ForestEntry n} (h₁ : fe₁ ∈ st.entries) (h₂ : fe₂ ∈ st.entries) :
    fe₁.blossom.base = fe₂.blossom.base ↔ fe₁ = fe₂ :=
  ⟨fun h => hv.unique_entry_of_mem h₁ h₂ (Blossom.base_mem_verts _) (h ▸ Blossom.base_mem_verts _),
   fun h => h ▸ rfl⟩

theorem Valid.exposed_iff {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {fe : ForestEntry n} (hfe : fe ∈ st.entries) :
    fe.blossom.base ∉ endpoints st.extMatch ↔ fe.label = .outer ∧ fe.parentEdge = none := by
  constructor
  · intro hexp
    cases hlbl : fe.label with
    | free =>
      obtain ⟨_, partner, _, _, hpm⟩ := hv.freeSpec fe hfe hlbl
      exact absurd hpm.mem_endpoints_left hexp
    | inner =>
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfe
      obtain ⟨_, k, hk, _, _, _, hpm⟩ := hv.innerSpec i hi hlbl
      exact absurd hpm.mem_endpoints_left hexp
    | outer =>
      cases hpar : fe.parentEdge with
      | none => exact ⟨rfl, rfl⟩
      | some p =>
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hfe
        obtain ⟨j, hj, _, hp, hpm⟩ := hv.outerChildSpec i hi hlbl p hpar
        rw [hp] at hpm
        exact absurd hpm.mem_endpoints_right hexp
  · rintro ⟨hlbl, hpar⟩
    exact hv.outerRootSpec fe hfe hlbl hpar

theorem Valid.exists_two_outer_of_exposedCount_pos {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hpos : 0 < st.exposedCount) :
    ∃ fe₁ ∈ st.entries, ∃ fe₂ ∈ st.entries,
      fe₁ ≠ fe₂ ∧ fe₁.label = .outer ∧ fe₂.label = .outer := by
  have hge2 : 2 ≤ st.exposedCount := by
    obtain ⟨k, hk⟩ := hv.evenExposed
    omega
  rw [exposedCount, List.countP_eq_length_filter] at hge2
  set exps := st.entries.filter fun fe => decide (fe.blossom.base ∉ endpoints st.extMatch)
  match hexps : exps with
  | [] => simp at hge2
  | [_] => simp at hge2
  | a :: b :: rest =>
    have hnd : exps.Nodup := hv.nodup_entries.filter _
    rw [hexps, List.nodup_cons] at hnd
    have ha : a ∈ exps := hexps ▸ List.mem_cons_self
    have hb : b ∈ exps := hexps ▸ List.mem_cons_of_mem _ List.mem_cons_self
    rw [List.mem_filter] at ha hb
    refine ⟨a, ha.1, b, hb.1, fun h => hnd.1 (h ▸ List.mem_cons_self),
      ((hv.exposed_iff ha.1).mp (of_decide_eq_true ha.2)).1,
      ((hv.exposed_iff hb.1).mp (of_decide_eq_true hb.2)).1⟩

theorem Valid.sum_verts_card_eq {st : PhaseState n} {δ : Fin n → Fin n → ℕ} (hv : st.Valid δ) :
    (st.entries.map fun fe => fe.blossom.verts.card).sum = n := by
  have hpw : (st.entries.map fun fe => fe.blossom.verts).Pairwise Disjoint :=
    List.pairwise_map.mpr hv.pairwise_disjoint
  have hunion : (st.entries.map fun fe => fe.blossom.verts).foldr (· ∪ ·) ∅ = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨lb, hlb, hvlb⟩ := hv.isPart.2.2 v
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
    exact Cslib.ForMathlib.Finset.mem_foldr_union_of_mem hvlb (List.mem_map_of_mem hfe)
  have h := Cslib.ForMathlib.Finset.card_foldr_union_of_pairwise hpw
  rw [hunion, Finset.card_univ, Fintype.card_fin] at h
  simpa only [List.map_map, Function.comp_def] using h.symm

theorem Valid.potential_le {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) : st.potential ≤ 2 * n := by
  have hcard_sum := hv.sum_verts_card_eq
  have h1 : st.nonOuterNonTrivialCount ≤
      (st.entries.map fun fe => fe.blossom.nonTrivialCount).sum :=
    ((List.filter_sublist).map _).sum_le_sum (fun _ _ => Nat.zero_le _)
  have h2 : (st.entries.map fun fe => fe.blossom.nonTrivialCount).sum ≤
      (st.entries.map fun fe => fe.blossom.verts.card).sum :=
    List.sum_le_sum fun fe hfe => by
      have := Blossom.two_mul_nonTrivialCount_le_card (hv.entry_structValid hfe)
      omega
  rw [potential]
  omega

/-! ### Optimality extraction when `exposedCount = 0` -/

private theorem perm_foldr_union_toList_entries {l : List (Finset (Fin n))}
    (hdisj : l.Pairwise Disjoint) :
    (l.flatMap Finset.toList).Perm (l.foldr (· ∪ ·) (∅ : Finset (Fin n))).toList := by
  induction l with
  | nil => simp
  | cons s l ih =>
    rw [List.pairwise_cons] at hdisj
    rw [List.flatMap_cons, List.foldr_cons]
    refine ((ih hdisj.2).append_left _).trans ?_
    have hd := Cslib.ForMathlib.Finset.disjoint_foldr_union hdisj.1
    rw [List.perm_ext_iff_of_nodup
      (List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _,
        fun _ hx1 _ hx2 heq => Finset.disjoint_left.mp hd (Finset.mem_toList.mp hx1)
          (heq ▸ Finset.mem_toList.mp hx2)⟩)
      (Finset.nodup_toList _)]
    simp

private theorem perm_bases_append_internalMatching (l : List (ForestEntry n))
    (hval : ∀ fe ∈ l,
      (fe.blossom.base :: endpoints fe.blossom.internalMatching).Perm fe.blossom.verts.toList) :
    ((l.map fun fe => fe.blossom.base) ++
      endpoints (l.flatMap fun fe => fe.blossom.internalMatching)).Perm
      (l.flatMap fun fe => fe.blossom.verts.toList) := by
  induction l with
  | nil => simp [endpoints]
  | cons fe rest ih =>
    simp only [List.map_cons, List.flatMap_cons, endpoints_append, List.cons_append]
    have h1 : (fe.blossom.base :: ((rest.map fun f => f.blossom.base) ++
        (endpoints fe.blossom.internalMatching ++
          endpoints (rest.flatMap fun f => f.blossom.internalMatching)))).Perm
        ((fe.blossom.base :: endpoints fe.blossom.internalMatching) ++
          ((rest.map fun f => f.blossom.base) ++
            endpoints (rest.flatMap fun f => f.blossom.internalMatching))) := by
      refine List.Perm.cons _ ?_
      change ((rest.map fun f => f.blossom.base) ++
        (endpoints fe.blossom.internalMatching ++
          endpoints (rest.flatMap fun f => f.blossom.internalMatching))).Perm
        (endpoints fe.blossom.internalMatching ++
          ((rest.map fun f => f.blossom.base) ++
            endpoints (rest.flatMap fun f => f.blossom.internalMatching)))
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.perm_append_comm.append_right _
    exact h1.trans ((hval fe List.mem_cons_self).append
      (ih fun f hf => hval f (List.mem_cons_of_mem _ hf)))

/-- When no exposed top-level blossom remains, `st.fullMatching` is a perfect matching
on `Fin n`. -/
theorem Valid.endpoints_fullMatching_perm {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hexp : st.exposedCount = 0) :
    (endpoints st.fullMatching).Perm (List.finRange n) := by
  have hall_matched : ∀ fe ∈ st.entries, fe.blossom.base ∈ endpoints st.extMatch := by
    intro fe hfe
    rw [exposedCount, List.countP_eq_zero] at hexp
    by_contra hnot
    exact hexp fe hfe (decide_eq_true hnot)
  have hbases_nd : (st.entries.map fun fe => fe.blossom.base).Nodup := by
    rw [List.nodup_map_iff_inj_on hv.nodup_entries]
    intro fe₁ h₁ fe₂ h₂ heq
    exact (hv.base_eq_iff h₁ h₂).mp heq
  have hext_perm : (endpoints st.extMatch).Perm (st.entries.map fun fe => fe.blossom.base) := by
    rw [List.perm_ext_iff_of_nodup hv.extNodup hbases_nd]
    intro v
    constructor
    · intro hv_ep
      obtain ⟨fe, hfe, rfl⟩ := hv.extBases v hv_ep
      exact List.mem_map_of_mem hfe
    · intro hvm
      obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hvm
      exact hall_matched fe hfe
  have hflat_perm := perm_bases_append_internalMatching st.entries
    fun fe hfe => Blossom.endpoints_internalMatching_perm (hv.entry_structValid hfe)
  have hunion : (st.entries.map fun fe => fe.blossom.verts).foldr (· ∪ ·) ∅ = Finset.univ := by
    ext v
    simp only [Finset.mem_univ, iff_true]
    obtain ⟨lb, hlb, hvlb⟩ := hv.isPart.2.2 v
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
    exact Cslib.ForMathlib.Finset.mem_foldr_union_of_mem hvlb (List.mem_map_of_mem hfe)
  have htoList : (st.entries.flatMap fun fe => fe.blossom.verts.toList).Perm
      (List.finRange n) := by
    have h1 := perm_foldr_union_toList_entries (List.pairwise_map.mpr hv.pairwise_disjoint)
    rw [List.flatMap_map, hunion] at h1
    refine h1.trans ?_
    rw [List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange n)]
    intro v
    simp
  rw [fullMatching, endpoints_append]
  exact ((hext_perm.append_right _).trans hflat_perm).trans htoList

/-- **Optimality certificate for `PhaseState`**: when `st.Valid δ` and `st.exposedCount = 0`,
`st.fullMatching` minimizes `δ`-weight over all perfect matchings on `Fin n`. -/
theorem Valid.sum_fullMatching_le {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (hexp : st.exposedCount = 0)
    {M' : List (Fin n × Fin n)} (hM' : (endpoints M').Perm (List.finRange n)) :
    (st.fullMatching.map fun e => δ e.1 e.2).sum ≤ (M'.map fun e => δ e.1 e.2).sum := by
  have hM := hv.endpoints_fullMatching_perm hexp
  refine OddSetDual.sum_le_of_scaledDual hv.feasible hM ?_ ?_ hM'
  · intro e he
    rw [fullMatching, List.mem_append] at he
    rcases he with he | he
    · exact hv.extTight e he
    · obtain ⟨fe, hfe, hefe⟩ := List.mem_flatMap.mp he
      exact hv.blossomTight fe hfe e (Blossom.mem_allEdges_of_mem_internalMatching hefe)
  · intro B hB _
    simp only [DualState.toOddSetDual, toDualState, List.mem_flatMap, List.mem_attach, true_and,
      Subtype.exists] at hB
    obtain ⟨lb, hlb, hBlb⟩ := hB
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
    have hsub : fe.blossom.internalMatching.Subperm st.fullMatching := by
      obtain ⟨l₁, l₂, hl⟩ := List.append_of_mem hfe
      rw [fullMatching]
      have h1 : fe.blossom.internalMatching.Sublist
          (st.entries.flatMap fun f => f.blossom.internalMatching) := by
        rw [hl, List.flatMap_append, List.flatMap_cons]
        exact (List.sublist_append_left _ _).trans (List.sublist_append_right _ _)
      exact (h1.trans (List.sublist_append_right _ _)).subperm
    exact Blossom.countP_crossesCut_eq_one_of_extends (hv.entry_structValid hfe) hM hsub hBlb

/-! ### Initialization and phase reset -/

/-- Initial primal-dual state on `Fin n`: all `n` vertices are exposed `outer` leaf blossoms with
zero potentials and empty matching. -/
@[expose] def initState (n : ℕ) : PhaseState n where
  vertexPot := fun _ => 0
  entries := (List.finRange n).map fun v => ⟨Blossom.leaf v, .outer, none⟩
  extMatch := []

theorem exposedCount_initState (n : ℕ) : (initState n).exposedCount = n := by
  simp only [initState, exposedCount, endpoints, List.not_mem_nil, not_false_eq_true, decide_true,
    List.countP_map, Function.comp_def, List.countP_true, List.length_finRange]

theorem valid_initState (n : ℕ) (δ : Fin n → Fin n → ℕ) (heven : Even n) :
    (initState n).Valid δ := by
  have hp : (initState n).toDualState.IsPartition := by
    refine ⟨?_, ?_, ?_⟩
    · intro lb hlb
      simp only [toDualState, initState, List.map_map, Function.comp_def, List.mem_map] at hlb
      obtain ⟨v, _, rfl⟩ := hlb
      exact Blossom.structValid_leaf v
    · simp only [toDualState, initState, List.map_map, Function.comp_def, List.pairwise_map]
      exact (List.nodup_finRange n).imp fun hne => by
        simpa only [Blossom.verts_leaf, Finset.disjoint_singleton] using hne
    · intro v
      exact ⟨⟨Blossom.leaf v, .outer⟩,
        by simp only [toDualState, initState, List.map_map, Function.comp_def]
           exact List.mem_map_of_mem (List.mem_finRange v),
        by simp [Blossom.verts_leaf]⟩
  have hodd_nil : ((initState n).toDualState.toOddSetDual hp).oddSets = [] := by
    simp only [DualState.toOddSetDual, toDualState, initState, List.flatMap_eq_nil_iff,
      List.mem_attach, true_implies, Subtype.forall, List.map_map, Function.comp_def,
      List.mem_map]
    rintro lb ⟨v, _, rfl⟩
    simp [Blossom.toOddSets, Blossom.oddSetEntries_leaf]
  have heven' : Even (initState n).exposedCount := by
    rw [exposedCount_initState]
    exact heven
  refine ⟨hp, ?_, List.nodup_nil, (fun _ h => by cases h), (fun _ h => by cases h), ?_, ?_, ?_,
    ?_, ?_, ?_, heven', ?_⟩
  · intro u v _
    rw [OddSetDual.edgeDual, hodd_nil]
    simp only [List.filter_nil, List.map_nil, List.sum_nil, DualState.toOddSetDual, toDualState,
      initState, add_zero]
    omega
  · intro fe hfe e he
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hfe
    rw [Blossom.allEdges_leaf] at he
    cases he
  · intro fe hfe hfree
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hfe
    cases hfree
  · intro fe hfe _ _
    simp [initState, endpoints]
  · intro i hi _ p hpar
    simp only [initState, List.getElem_map] at hpar
    cases hpar
  · intro i hi hinner
    simp only [initState, List.getElem_map] at hinner
    cases hinner
  · refine ⟨True, fun fe hfe _ v _ => ?_⟩
    rw [OddSetDual.effPot, hodd_nil]
    simp only [List.filter_nil, List.map_nil, List.sum_nil, DualState.toOddSetDual, toDualState,
      initState, add_zero, iff_true]
    exact ⟨0, rfl⟩
  · intro _ _ _
    rw [OddSetDual.effPot, hodd_nil]
    simp [DualState.toOddSetDual, toDualState, initState]

/-- Reset alternating-forest labels for a new phase: exposed top-level blossoms become `outer`
roots (`parentEdge = none`) and matched blossoms become `free` (`parentEdge = none`), preserving
all blossoms, potentials, and external matching edges. -/
@[expose] def startPhase (st : PhaseState n) : PhaseState n where
  vertexPot := st.vertexPot
  entries := st.entries.map fun fe =>
    ⟨fe.blossom, if fe.blossom.base ∈ endpoints st.extMatch then .free else .outer, none⟩
  extMatch := st.extMatch

theorem exposedCount_startPhase (st : PhaseState n) :
    (startPhase st).exposedCount = st.exposedCount := by
  simp only [startPhase, exposedCount, List.countP_map]
  rfl

theorem valid_startPhase {st : PhaseState n} {δ : Fin n → Fin n → ℕ} (hv : st.Valid δ) :
    (startPhase st).Valid δ := by
  have hp : (startPhase st).toDualState.IsPartition := by
    refine ⟨?_, ?_, ?_⟩
    · intro lb hlb
      simp only [toDualState, startPhase, List.map_map, Function.comp_def, List.mem_map] at hlb
      obtain ⟨fe, hfe, rfl⟩ := hlb
      exact hv.entry_structValid hfe
    · simp only [toDualState, startPhase, List.map_map, Function.comp_def, List.pairwise_map]
      exact hv.pairwise_disjoint
    · intro v
      obtain ⟨lb, hlb, hvlb⟩ := hv.isPart.2.2 v
      obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
      exact ⟨⟨fe.blossom, if fe.blossom.base ∈ endpoints st.extMatch then .free else .outer⟩,
        by simp only [toDualState, startPhase, List.map_map, Function.comp_def]
           exact List.mem_map_of_mem hfe, hvlb⟩
  have hd_eq : (startPhase st).toDualState.toOddSetDual hp =
      st.toDualState.toOddSetDual hv.isPart :=
    toOddSetDual_eq_of_map_blossom_eq hp hv.isPart rfl (by simp [startPhase, Function.comp_def])
  have heven' : Even (startPhase st).exposedCount := by
    rw [exposedCount_startPhase]
    exact hv.evenExposed
  refine ⟨hp, hd_eq ▸ hv.feasible, hv.extNodup, ?_, hd_eq ▸ hv.extTight, ?_, ?_, ?_, ?_, ?_, ?_,
    heven', ?_⟩
  · intro v hv_ep
    obtain ⟨fe, hfe, rfl⟩ := hv.extBases v hv_ep
    exact ⟨_, List.mem_map_of_mem hfe, rfl⟩
  · intro fe' hfe' e he
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    exact hd_eq ▸ hv.blossomTight fe hfe e he
  · intro fe' hfe' hfree
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    dsimp only at hfree
    have hmem : fe.blossom.base ∈ endpoints st.extMatch := by
      by_contra hnot; simp [hnot] at hfree
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp
      ((findMatchedPartner_isSome_iff hv.extNodup).mpr hmem)
    have hpm := (findMatchedPartner_eq_some_iff hv.extNodup).mp hb
    obtain ⟨partner, hpart, hbase⟩ := hv.extBases b hpm.mem_endpoints_right
    have hpm' : PairMatched st.extMatch fe.blossom.base partner.blossom.base := hbase ▸ hpm
    refine ⟨rfl, _, List.mem_map_of_mem hpart, ?_, hpm'⟩
    simp [hpm'.mem_endpoints_right]
  · intro fe' hfe' houter _
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    dsimp only [startPhase] at houter ⊢
    by_contra hmem
    simp [hmem] at houter
  · intro i hi _ p hpar
    simp only [startPhase, List.getElem_map] at hpar
    cases hpar
  · intro i hi hinner
    simp only [startPhase, List.getElem_map] at hinner
    split_ifs at hinner
  · obtain ⟨p, hp_par⟩ := hv.parity
    refine ⟨p, fun fe' hfe' hnf v hv_fe => ?_⟩
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    dsimp only at hnf hv_fe
    have hexp : fe.blossom.base ∉ endpoints st.extMatch := by
      intro hmem; simp [hmem] at hnf
    have houter : fe.label = .outer := ((hv.exposed_iff hfe).mp hexp).1
    rw [hd_eq]
    exact hp_par fe hfe (by simp [houter]) v hv_fe
  · intro fe' hfe' hexp
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    rw [hd_eq]
    exact hv.exposedNonneg fe hfe hexp

/-! ### Tree growth (`growStep`) -/

/-- Grow the alternating forest along a tight edge `(u, v)` from an `outer` entry to a `free`
entry `y` matched to a `free` entry `z`: `y` becomes `inner` (parent edge `(u, v)`) and `z`
becomes `outer` (parent edge `(y.base, z.base)`), both appended at the end of `entries` to maintain
parent-before-child order. -/
@[expose] def growStep (st : PhaseState n) (u v : Fin n) (y z : ForestEntry n) : PhaseState n where
  vertexPot := st.vertexPot
  entries := (st.entries.filter fun fe =>
      fe.blossom.base != y.blossom.base && fe.blossom.base != z.blossom.base) ++
    [⟨y.blossom, .inner, some (u, v)⟩,
     ⟨z.blossom, .outer, some (y.blossom.base, z.blossom.base)⟩]
  extMatch := st.extMatch

private theorem perm_entries_growStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {y z : ForestEntry n} (hy : y ∈ st.entries) (hz : z ∈ st.entries)
    (hyz : y ≠ z) :
    ((st.entries.filter fun fe =>
      fe.blossom.base != y.blossom.base && fe.blossom.base != z.blossom.base) ++ [y, z]).Perm
      st.entries := by
  have hnd1 : ((st.entries.filter fun fe =>
      fe.blossom.base != y.blossom.base && fe.blossom.base != z.blossom.base) ++ [y, z]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hv.nodup_entries.filter _, by simp [hyz], fun a ha b hb hab => ?_⟩
    subst hab
    rw [List.mem_filter] at ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> simp at ha
  rw [List.perm_ext_iff_of_nodup hnd1 hv.nodup_entries]
  intro fe
  simp only [List.mem_append, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq,
    List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (⟨h, _, _⟩ | rfl | rfl) <;> assumption
  · intro hfe
    by_cases h1 : fe = y
    · exact Or.inr (Or.inl h1)
    · by_cases h2 : fe = z
      · exact Or.inr (Or.inr h2)
      · exact Or.inl ⟨hfe, fun h => h1 ((hv.base_eq_iff hfe hy).mp h),
          fun h => h2 ((hv.base_eq_iff hfe hz).mp h)⟩

theorem exposedCount_growStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (u v : Fin n) {y z : ForestEntry n}
    (hy : y ∈ st.entries) (hz : z ∈ st.entries) (hyz : y ≠ z) :
    (st.growStep u v y z).exposedCount = st.exposedCount := by
  have hperm := perm_entries_growStep hv hy hz hyz
  simp only [growStep, exposedCount, List.countP_append, List.countP_cons, List.countP_nil]
  have h2 := hperm.countP_eq (fun fe => decide (fe.blossom.base ∉ endpoints st.extMatch))
  simp only [List.countP_append, List.countP_cons, List.countP_nil] at h2
  exact h2

theorem potential_growStep_lt {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) (u v : Fin n) {y z : ForestEntry n}
    (hy : y ∈ st.entries) (hz : z ∈ st.entries) (hyz : y ≠ z)
    (hy_free : y.label = .free) (hz_free : z.label = .free) :
    (st.growStep u v y z).potential < st.potential := by
  have hperm := perm_entries_growStep hv hy hz hyz
  have hcard_le : st.outerVertsCount + z.blossom.verts.card ≤ n := by
    have htot := hv.sum_verts_card_eq
    have hsub : ((st.entries.filter fun fe => fe.label == .outer) ++ [z]).Perm
        (st.entries.filter fun fe => fe.label == .outer || fe.blossom.base == z.blossom.base) := by
      rw [List.perm_ext_iff_of_nodup]
      · intro fe
        simp only [List.mem_append, List.mem_filter, List.mem_singleton, Bool.or_eq_true,
          beq_iff_eq]
        constructor
        · rintro (⟨h1, h2⟩ | rfl)
          · exact ⟨h1, Or.inl h2⟩
          · exact ⟨hz, Or.inr rfl⟩
        · rintro ⟨h1, h2 | hbase⟩
          · exact Or.inl ⟨h1, h2⟩
          · exact Or.inr ((hv.base_eq_iff h1 hz).mp hbase)
      · rw [List.nodup_append]
        refine ⟨hv.nodup_entries.filter _, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
        rw [List.mem_singleton.mp hb] at heq; subst heq
        rw [List.mem_filter] at ha
        simp [hz_free] at ha
      · exact hv.nodup_entries.filter _
    have hle := ((List.filter_sublist (l := st.entries)
      (p := fun fe => fe.label == .outer || fe.blossom.base == z.blossom.base)).map
        fun fe => fe.blossom.verts.card).sum_le_sum (fun _ _ => Nat.zero_le _)
    rw [← (hsub.map fun fe => fe.blossom.verts.card).sum_eq] at hle
    simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton] at hle
    rw [outerVertsCount]
    omega
  have houter_eq : (st.growStep u v y z).outerVertsCount =
      st.outerVertsCount + z.blossom.verts.card := by
    have h1 := ((hperm.filter fun fe => fe.label == .outer).map
      fun fe => fe.blossom.verts.card).sum_eq
    simp only [growStep, outerVertsCount, List.filter_append, List.filter_cons, List.filter_nil,
      List.map_append, List.sum_append] at h1 ⊢
    simp [hy_free, hz_free] at h1 ⊢
    omega
  have hnt_eq : (st.growStep u v y z).nonOuterNonTrivialCount + z.blossom.nonTrivialCount =
      st.nonOuterNonTrivialCount := by
    have h1 := ((hperm.filter fun fe => fe.label != .outer).map
      fun fe => fe.blossom.nonTrivialCount).sum_eq
    simp only [growStep, nonOuterNonTrivialCount, List.filter_append, List.filter_cons,
      List.filter_nil, List.map_append, List.sum_append] at h1 ⊢
    simp [hy_free, hz_free] at h1 ⊢
    omega
  have hz_pos : 0 < z.blossom.verts.card :=
    Finset.card_pos.mpr ⟨z.blossom.base, Blossom.base_mem_verts _⟩
  rw [potential, potential, houter_eq]
  omega

/-- If two `PhaseState`s have permuted lists of top-level blossoms, `IsPartition` transfers from
a valid state to the other. -/
theorem isPartition_of_map_blossom_perm {st st' : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ)
    (hbm : (st'.entries.map ForestEntry.blossom).Perm (st.entries.map ForestEntry.blossom)) :
    st'.toDualState.IsPartition := by
  refine ⟨?_, ?_, ?_⟩
  · intro lb hlb
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hlb
    obtain ⟨fe₀, hfe₀, hbeq⟩ := List.mem_map.mp (hbm.subset (List.mem_map_of_mem hfe))
    exact hbeq ▸ hv.entry_structValid hfe₀
  · simp only [toDualState, List.pairwise_map]
    have h1 : (st.entries.map ForestEntry.blossom).Pairwise
        fun b₁ b₂ => Disjoint b₁.verts b₂.verts := List.pairwise_map.mpr hv.pairwise_disjoint
    have h2 : (st'.entries.map ForestEntry.blossom).Pairwise
        fun b₁ b₂ => Disjoint b₁.verts b₂.verts :=
      (hbm.symm.pairwise_iff (fun h => Disjoint.symm h)).mp h1
    simpa only [List.pairwise_map] using h2
  · intro w
    obtain ⟨lb, hlb, hwlb⟩ := hv.isPart.2.2 w
    obtain ⟨fe₀, hfe₀, rfl⟩ := List.mem_map.mp hlb
    obtain ⟨fe, hfe, hbeq⟩ := List.mem_map.mp (hbm.symm.subset (List.mem_map_of_mem hfe₀))
    exact ⟨⟨fe.blossom, fe.label⟩, List.mem_map_of_mem hfe, hbeq.symm ▸ hwlb⟩

private theorem filter_order_preserve {α : Type*} {l : List α} (hnd : l.Nodup) (p : α → Bool)
    {i₁ i₂ : ℕ} (h₁ : i₁ < l.length) (h₂ : i₂ < l.length) (hlt : i₁ < i₂)
    (hm₁ : l[i₁] ∈ l.filter p) (hm₂ : l[i₂] ∈ l.filter p) :
    ∃ j₁ j₂, ∃ (hj₁ : j₁ < (l.filter p).length) (hj₂ : j₂ < (l.filter p).length),
      j₁ < j₂ ∧ (l.filter p)[j₁] = l[i₁] ∧ (l.filter p)[j₂] = l[i₂] := by
  obtain ⟨j₁, hj₁, heq₁⟩ := List.mem_iff_getElem.mp hm₁
  obtain ⟨j₂, hj₂, heq₂⟩ := List.mem_iff_getElem.mp hm₂
  refine ⟨j₁, j₂, hj₁, hj₂, ?_, heq₁, heq₂⟩
  by_contra hge
  rcases Nat.eq_or_lt_of_le (Nat.le_of_not_lt hge) with rfl | hlt'
  · exact absurd ((List.Nodup.getElem_inj_iff hnd).mp (heq₁.symm.trans heq₂)) (Nat.ne_of_lt hlt)
  · have hpw_idx : l.Pairwise fun a b =>
        ∃ k₁ k₂, ∃ (_ : k₁ < l.length) (_ : k₂ < l.length), k₁ < k₂ ∧ l[k₁] = a ∧ l[k₂] = b :=
      List.pairwise_iff_getElem.mpr fun a b ha hb hab => ⟨a, b, ha, hb, hab, rfl, rfl⟩
    obtain ⟨k₁, k₂, _, _, hklt, hkeq₁, hkeq₂⟩ :=
      List.pairwise_iff_getElem.mp (hpw_idx.sublist List.filter_sublist) j₂ j₁ hj₂ hj₁ hlt'
    have h1eq := (List.Nodup.getElem_inj_iff hnd).mp (hkeq₁.trans heq₂)
    have h2eq := (List.Nodup.getElem_inj_iff hnd).mp (hkeq₂.trans heq₁)
    omega

theorem valid_growStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {u v : Fin n} {x y z : ForestEntry n}
    (hx : x ∈ st.entries) (hy : y ∈ st.entries) (hz : z ∈ st.entries)
    (hx_out : x.label = .outer) (hy_free : y.label = .free) (hz_free : z.label = .free)
    (hu : u ∈ x.blossom.verts) (hv_y : v ∈ y.blossom.verts)
    (htight : (st.toDualState.toOddSetDual hv.isPart).edgeDual (u, v) = 2 * (δ u v : ℤ))
    (hmatch : PairMatched st.extMatch y.blossom.base z.blossom.base) :
    (st.growStep u v y z).Valid δ := by
  have hyz : y ≠ z := fun h => hmatch.ne hv.extNodup (h ▸ rfl)
  set keepPred : ForestEntry n → Bool :=
    fun fe => fe.blossom.base != y.blossom.base && fe.blossom.base != z.blossom.base
  set kept := st.entries.filter keepPred
  set y' : ForestEntry n := ⟨y.blossom, .inner, some (u, v)⟩
  set z' : ForestEntry n := ⟨z.blossom, .outer, some (y.blossom.base, z.blossom.base)⟩
  have hmap_blossom : ((st.growStep u v y z).entries.map ForestEntry.blossom).Perm
      (st.entries.map ForestEntry.blossom) := by
    simpa [growStep, kept, keepPred] using
      (perm_entries_growStep hv hy hz hyz).map ForestEntry.blossom
  have hp := isPartition_of_map_blossom_perm hv hmap_blossom
  have hodd_perm := oddSets_perm_of_map_blossom_perm hp hv.isPart hmap_blossom
  have hedge_eq := OddSetDual.edgeDual_eq_of_filter_pos_perm
    (d₁ := (st.growStep u v y z).toDualState.toOddSetDual hp)
    (d₂ := st.toDualState.toOddSetDual hv.isPart) rfl (hodd_perm.filter _)
  have heff_eq := OddSetDual.effPot_eq_of_filter_pos_perm
    (d₁ := (st.growStep u v y z).toDualState.toOddSetDual hp)
    (d₂ := st.toDualState.toOddSetDual hv.isPart) rfl (hodd_perm.filter _)
  have hkept_ne : ∀ fe ∈ st.entries, fe ≠ y → fe ≠ z → fe ∈ kept := fun fe hfe h1 h2 =>
    List.mem_filter.mpr ⟨hfe, by
      simp only [keepPred, Bool.and_eq_true, bne_iff_ne, ne_eq]
      exact ⟨fun h => h1 ((hv.base_eq_iff hfe hy).mp h),
        fun h => h2 ((hv.base_eq_iff hfe hz).mp h)⟩⟩
  have hkept_nf : ∀ fe ∈ st.entries, fe.label ≠ .free → fe ∈ kept := fun fe hfe hnf =>
    hkept_ne fe hfe (fun h => hnf (h ▸ hy_free)) (fun h => hnf (h ▸ hz_free))
  have hlift : ∀ {i₀ k₀ : ℕ} (hi₀ : i₀ < st.entries.length) (hk₀ : k₀ < st.entries.length)
      (_ : i₀ < k₀) (_ : st.entries[i₀] ∈ kept) (_ : st.entries[k₀] ∈ kept)
      {p : ℕ} (hp_lt : p < kept.length),
      (kept[p] = st.entries[k₀] →
        ∃ q, ∃ (_ : q < kept.length), q < p ∧ kept[q] = st.entries[i₀]) ∧
      (kept[p] = st.entries[i₀] →
        ∃ q, ∃ (_ : q < kept.length), p < q ∧ kept[q] = st.entries[k₀]) := by
    intro i₀ k₀ hi₀ hk₀ hlt hm₁ hm₂ p hp_lt
    obtain ⟨j₁, j₂, hj₁, hj₂, hjlt, heq₁, heq₂⟩ :=
      filter_order_preserve hv.nodup_entries keepPred hi₀ hk₀ hlt hm₁ hm₂
    exact ⟨fun hp2 => ⟨j₁, hj₁, (List.Nodup.getElem_inj_iff (hv.nodup_entries.filter _)).mp
          (heq₂.trans hp2.symm) ▸ hjlt, heq₁⟩,
      fun hp1 => ⟨j₂, hj₂, (List.Nodup.getElem_inj_iff (hv.nodup_entries.filter _)).mp
          (heq₁.trans hp1.symm) ▸ hjlt, heq₂⟩⟩
  refine ⟨hp, (OddSetDual.isFeasible_iff_of_filter_pos_perm
      (d₁ := (st.growStep u v y z).toDualState.toOddSetDual hp)
      (d₂ := st.toDualState.toOddSetDual hv.isPart) rfl (hodd_perm.filter _) _).mpr hv.feasible,
    hv.extNodup, ?_, (fun e he => by rw [hedge_eq]; exact hv.extTight e he), ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [exposedCount_growStep hv u v hy hz hyz]; exact hv.evenExposed, ?_⟩
  · intro w hw_ep
    obtain ⟨fe₀, hfe₀, rfl⟩ := hv.extBases w hw_ep
    obtain ⟨fe, hfe, hbeq⟩ := List.mem_map.mp (hmap_blossom.symm.subset (List.mem_map_of_mem hfe₀))
    exact ⟨fe, hfe, hbeq ▸ rfl⟩
  · intro fe hfe e he
    obtain ⟨fe₀, hfe₀, hbeq⟩ := List.mem_map.mp (hmap_blossom.subset (List.mem_map_of_mem hfe))
    rw [hedge_eq]
    exact hv.blossomTight fe₀ hfe₀ e (hbeq ▸ he)
  · intro fe hfe hfree
    rcases List.mem_append.mp hfe with hfe | hfe
    · obtain ⟨hfe_st, hkp⟩ := List.mem_filter.mp hfe
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hkp
      obtain ⟨hpar, partner, hpart, hpfree, hpm⟩ := hv.freeSpec fe hfe_st hfree
      have hpy : partner ≠ y := fun h =>
        hkp.2 ((hmatch.unique_right hv.extNodup (h ▸ hpm).symm).symm)
      have hpz : partner ≠ z := fun h =>
        hkp.1 ((hmatch.symm.unique_right hv.extNodup (h ▸ hpm).symm).symm)
      exact ⟨hpar, partner, List.mem_append_left _ (hkept_ne partner hpart hpy hpz), hpfree, hpm⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfe
      rcases hfe with rfl | rfl <;> cases hfree
  · intro fe hfe houter hpar
    rcases List.mem_append.mp hfe with hfe | hfe
    · exact hv.outerRootSpec fe (List.mem_filter.mp hfe).1 houter hpar
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hfe
      rcases hfe with rfl | rfl
      · cases houter
      · cases hpar
  · intro i hi houter p hpar
    have hent : (st.growStep u v y z).entries = kept ++ [y', z'] := rfl
    simp only [hent] at hi houter hpar ⊢
    by_cases hik : i < kept.length
    · rw [List.getElem_append_left hik] at houter hpar
      obtain ⟨i₀, hi₀, hi₀eq⟩ :=
        List.mem_iff_getElem.mp (List.mem_filter.mp (List.getElem_mem hik)).1
      obtain ⟨j₀, hj₀, hj₀_in, hp_eq, hpm⟩ :=
        hv.outerChildSpec i₀ hi₀ (hi₀eq ▸ houter) p (hi₀eq ▸ hpar)
      obtain ⟨j₁, hj₁, hjlt, heq₁⟩ := (hlift (by omega) hi₀ hj₀
        (hkept_nf _ (List.getElem_mem (by omega)) (by simp [hj₀_in]))
        (hi₀eq.symm ▸ List.getElem_mem hik) hik).1 hi₀eq.symm
      refine ⟨j₁, hjlt, ?_, ?_, hpm⟩
      · rw [List.getElem_append_left hj₁, heq₁]
        exact hj₀_in
      · rw [List.getElem_append_left hj₁, List.getElem_append_left hik, heq₁, ← hi₀eq]
        exact hp_eq
    · have hi_cases : i = kept.length ∨ i = kept.length + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hi
        omega
      rcases hi_cases with rfl | rfl
      · simp [y'] at houter
      · simp only [List.getElem_append_right (by omega : kept.length ≤ kept.length + 1),
          Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero,
          z', Option.some.injEq] at hpar
        exact ⟨kept.length, by omega, by simp [y'], by simp [y', z', hpar], hpar ▸ hmatch⟩
  · intro i hi hinner
    have hent : (st.growStep u v y z).entries = kept ++ [y', z'] := rfl
    simp only [hent] at hi hinner ⊢
    by_cases hik : i < kept.length
    · rw [List.getElem_append_left hik] at hinner
      obtain ⟨i₀, hi₀, hi₀eq⟩ :=
        List.mem_iff_getElem.mp (List.mem_filter.mp (List.getElem_mem hik)).1
      obtain ⟨⟨p, hpar, j₀, hj₀, hj₀_out, hp1, hp2, htp⟩,
          k₀, hk₀, hik₀, hk₀_out, hk₀_par, hk₀_pm⟩ :=
        hv.innerSpec i₀ hi₀ (hi₀eq ▸ hinner)
      obtain ⟨j₁, hj₁, hjlt, heq₁⟩ := (hlift (by omega) hi₀ hj₀
        (hkept_nf _ (List.getElem_mem (by omega)) (by simp [hj₀_out]))
        (hi₀eq.symm ▸ List.getElem_mem hik) hik).1 hi₀eq.symm
      obtain ⟨k₂, hk₂, hklt, hkeq₂⟩ := (hlift hi₀ hk₀ hik₀
        (hi₀eq.symm ▸ List.getElem_mem hik)
        (hkept_nf _ (List.getElem_mem hk₀) (by simp [hk₀_out])) hik).2 hi₀eq.symm
      have hget_l : ∀ {m : ℕ} (hm : m < kept.length),
          (kept ++ [y', z'])[m]'(by simp; omega) = kept[m]'hm := fun hm =>
        List.getElem_append_left hm
      refine ⟨⟨p, hget_l hik ▸ hi₀eq.symm ▸ hpar, j₁, hjlt,
          hget_l hj₁ ▸ heq₁ ▸ hj₀_out, hget_l hj₁ ▸ heq₁ ▸ hp1,
          hget_l hik ▸ hi₀eq.symm ▸ hp2, hedge_eq p ▸ htp⟩,
        k₂, by simp only [List.length_append]; omega, hklt,
        hget_l hk₂ ▸ hkeq₂ ▸ hk₀_out,
        hget_l hk₂ ▸ hget_l hik ▸ hkeq₂ ▸ hi₀eq.symm ▸ hk₀_par,
        hget_l hk₂ ▸ hget_l hik ▸ hkeq₂ ▸ hi₀eq.symm ▸ hk₀_pm⟩
    · have hi_cases : i = kept.length ∨ i = kept.length + 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hi
        omega
      rcases hi_cases with rfl | rfl
      · obtain ⟨jx, hjx, hxeq⟩ := List.mem_iff_getElem.mp (hkept_nf x hx (by simp [hx_out]))
        refine ⟨⟨(u, v), by simp [y'], jx, hjx,
            List.getElem_append_left hjx ▸ hxeq ▸ hx_out,
            List.getElem_append_left hjx ▸ hxeq ▸ hu,
            by simp [y', hv_y], hedge_eq (u, v) ▸ htight⟩,
          kept.length + 1, by simp, by omega, by simp [z'], by simp [y', z'],
          by simp [growStep, y', z', hmatch]⟩
      · simp [z'] at hinner
  · obtain ⟨p, hp_par⟩ := hv.parity
    refine ⟨p, fun fe hfe hnf w hw_fe => ?_⟩
    rw [heff_eq]
    rcases List.mem_append.mp hfe with hfe | hfe
    · exact hp_par fe (List.mem_filter.mp hfe).1 hnf w hw_fe
    · have hv_par : Even ((st.toDualState.toOddSetDual hv.isPart).effPot v) ↔ p :=
        ((OddSetDual.even_edgeDual_iff_effPot_parity _ u v).mp
          ⟨(δ u v : ℤ), by rw [htight, two_mul]⟩).symm.trans (hp_par x hx (by simp [hx_out]) u hu)
      have hy_par : ∀ a ∈ y.blossom.verts,
          Even ((st.toDualState.toOddSetDual hv.isPart).effPot a) ↔ p := fun a ha =>
        (effPot_parity_inside_blossom (hv.entry_structValid hy) (hv.blossomTight y hy)
          a ha v hv_y).trans hv_par
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hfe
      rcases hfe with rfl | rfl
      · exact hy_par w hw_fe
      · have hmatch_ev : Even ((st.toDualState.toOddSetDual hv.isPart).edgeDual
            (y.blossom.base, z.blossom.base)) := by
          rcases hmatch with h | h
          · exact ⟨(δ y.blossom.base z.blossom.base : ℤ), by rw [hv.extTight _ h, two_mul]⟩
          · rw [← OddSetDual.edgeDual_swap]
            exact ⟨(δ z.blossom.base y.blossom.base : ℤ), by rw [hv.extTight _ h, two_mul]⟩
        exact (effPot_parity_inside_blossom (hv.entry_structValid hz) (hv.blossomTight z hz) w hw_fe
          z.blossom.base (Blossom.base_mem_verts _)).trans
          (((OddSetDual.even_edgeDual_iff_effPot_parity _ _ _).mp hmatch_ev).symm.trans
            (hy_par y.blossom.base (Blossom.base_mem_verts _)))
  · intro fe hfe hexp
    obtain ⟨fe₀, hfe₀, hbeq⟩ := List.mem_map.mp (hmap_blossom.subset (List.mem_map_of_mem hfe))
    rw [heff_eq, ← hbeq]
    exact hv.exposedNonneg fe₀ hfe₀ (hbeq ▸ hexp)

/-! ### Dual step (`dualStep`) -/

/-- Apply an integer dual update `Δ` to `st`, keeping labels, parent pointers, and external
matching unchanged. -/
@[expose] def dualStep (st : PhaseState n) (Δ : ℕ) : PhaseState n where
  vertexPot := (st.toDualState.update Δ).vertexPot
  entries := st.entries.map fun fe =>
    ⟨fe.blossom.updateTopWeight fe.label Δ, fe.label, fe.parentEdge⟩
  extMatch := st.extMatch

theorem toDualState_dualStep (st : PhaseState n) (Δ : ℕ) :
    (st.dualStep Δ).toDualState = st.toDualState.update Δ := by
  simp only [dualStep, toDualState, DualState.update, List.map_map, Function.comp_def]

theorem exposedCount_dualStep (st : PhaseState n) (Δ : ℕ) :
    (st.dualStep Δ).exposedCount = st.exposedCount := by
  simp only [dualStep, exposedCount, List.countP_map, Function.comp_def,
    Blossom.base_updateTopWeight]

theorem potential_dualStep (st : PhaseState n) (Δ : ℕ) :
    (st.dualStep Δ).potential = st.potential := by
  have hnt : ∀ (lbl : BlossomLabel) (b : Blossom n),
      (b.updateTopWeight lbl Δ).nonTrivialCount = b.nonTrivialCount := by
    intro lbl b
    cases b with
    | leaf v => simp [Blossom.updateTopWeight]
    | node w head tail =>
      cases lbl <;> simp [Blossom.updateTopWeight, Blossom.nonTrivialCount]
  simp only [potential, outerVertsCount, nonOuterNonTrivialCount, dualStep, List.filter_map,
    List.map_map, Function.comp_def, Blossom.verts_updateTopWeight, hnt]

private theorem extMatch_label_sign_sum_zero {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {fe₁ fe₂ : ForestEntry n} (h₁ : fe₁ ∈ st.entries) (h₂ : fe₂ ∈ st.entries)
    (hpm : PairMatched st.extMatch fe₁.blossom.base fe₂.blossom.base) :
    fe₁.label.sign + fe₂.label.sign = 0 := by
  cases hl₁ : fe₁.label with
  | free =>
    obtain ⟨_, partner, hpart, hpf, hpm'⟩ := hv.freeSpec fe₁ h₁ hl₁
    have hpeq : partner = fe₂ :=
      (hv.base_eq_iff hpart h₂).mp (hpm'.unique_right hv.extNodup hpm)
    rw [← hpeq, hpf]; rfl
  | inner =>
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
    obtain ⟨_, k, hk, _, hk_out, _, hk_pm⟩ := hv.innerSpec i hi hl₁
    have hkeq : st.entries[k] = fe₂ :=
      (hv.base_eq_iff (List.getElem_mem hk) h₂).mp (hk_pm.unique_right hv.extNodup hpm)
    rw [← hkeq, hk_out]; rfl
  | outer =>
    cases hpar : fe₁.parentEdge with
    | none => exact absurd hpm.mem_endpoints_left (hv.outerRootSpec fe₁ h₁ hl₁ hpar)
    | some p =>
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h₁
      obtain ⟨j, hj, hj_in, hp_eq, hj_pm⟩ := hv.outerChildSpec i hi hl₁ p hpar
      rw [hp_eq] at hj_pm
      have hjeq : st.entries[j] = fe₂ :=
        (hv.base_eq_iff (List.getElem_mem (by omega)) h₂).mp
          (hj_pm.symm.unique_right hv.extNodup hpm)
      rw [← hjeq, hj_in]; rfl

/-- Dual step preservation: if `Δ` satisfies inner blossom weights, outer–free slacks, and
outer–outer half-slacks, then `st.dualStep Δ` preserves `Valid δ`. -/
theorem valid_dualStep {st : PhaseState n} {δ : Fin n → Fin n → ℕ}
    (hv : st.Valid δ) {Δ : ℕ}
    (hvalid : st.toDualState.ValidInnerStep Δ)
    (hOF : ∀ fe₁ ∈ st.entries, fe₁.label = .outer → ∀ fe₂ ∈ st.entries, fe₂.label = .free →
      ∀ u ∈ fe₁.blossom.verts, ∀ v ∈ fe₂.blossom.verts,
        (Δ : ℤ) ≤ 2 * (δ u v : ℤ) - (st.toDualState.toOddSetDual hv.isPart).edgeDual (u, v))
    (hFO : ∀ fe₁ ∈ st.entries, fe₁.label = .free → ∀ fe₂ ∈ st.entries, fe₂.label = .outer →
      ∀ u ∈ fe₁.blossom.verts, ∀ v ∈ fe₂.blossom.verts,
        (Δ : ℤ) ≤ 2 * (δ u v : ℤ) - (st.toDualState.toOddSetDual hv.isPart).edgeDual (u, v))
    (hOO : ∀ fe₁ ∈ st.entries, fe₁.label = .outer → ∀ fe₂ ∈ st.entries, fe₂.label = .outer →
      fe₁ ≠ fe₂ → ∀ u ∈ fe₁.blossom.verts, ∀ v ∈ fe₂.blossom.verts,
        2 * (Δ : ℤ) ≤ 2 * (δ u v : ℤ) - (st.toDualState.toOddSetDual hv.isPart).edgeDual (u, v)) :
    (st.dualStep Δ).Valid δ := by
  have hp' : (st.dualStep Δ).toDualState.IsPartition := by
    rw [toDualState_dualStep]; exact DualState.isPartition_update hv.isPart Δ
  have hfeas' : ((st.dualStep Δ).toDualState.toOddSetDual hp').IsFeasible
      fun u v => 2 * (δ u v : ℤ) := by
    simpa only [toDualState_dualStep] using DualState.isFeasible_update hv.isPart hv.feasible hvalid
      (fun _ h₁ hl₁ _ h₂ hl₂ u hu v hv' => by
        obtain ⟨fe₁, h₁', rfl⟩ := List.mem_map.mp h₁
        obtain ⟨fe₂, h₂', rfl⟩ := List.mem_map.mp h₂
        exact hOF fe₁ h₁' hl₁ fe₂ h₂' hl₂ u hu v hv')
      (fun _ h₁ hl₁ _ h₂ hl₂ u hu v hv' => by
        obtain ⟨fe₁, h₁', rfl⟩ := List.mem_map.mp h₁
        obtain ⟨fe₂, h₂', rfl⟩ := List.mem_map.mp h₂
        exact hFO fe₁ h₁' hl₁ fe₂ h₂' hl₂ u hu v hv')
      (fun _ h₁ hl₁ _ h₂ hl₂ hne u hu v hv' => by
        obtain ⟨fe₁, h₁', rfl⟩ := List.mem_map.mp h₁
        obtain ⟨fe₂, h₂', rfl⟩ := List.mem_map.mp h₂
        exact hOO fe₁ h₁' hl₁ fe₂ h₂' hl₂ (fun h => hne (by rw [h])) u hu v hv')
  have hdiff : ∀ {fe₁ fe₂ : ForestEntry n}, fe₁ ∈ st.entries → fe₂ ∈ st.entries → fe₁ ≠ fe₂ →
      ∀ {u v : Fin n}, u ∈ fe₁.blossom.verts → v ∈ fe₂.blossom.verts →
        ((st.dualStep Δ).toDualState.toOddSetDual hp').edgeDual (u, v) =
          (st.toDualState.toOddSetDual hv.isPart).edgeDual (u, v) +
            (fe₁.label.sign + fe₂.label.sign) * (Δ : ℤ) := by
    intro fe₁ fe₂ h₁ h₂ hne u v hu hv'
    have hne_lb : (⟨fe₁.blossom, fe₁.label⟩ : LabeledBlossom n) ≠ ⟨fe₂.blossom, fe₂.label⟩ :=
      fun heq => hne (hv.unique_entry_of_mem h₁ h₂ hu
        (congrArg (fun lb => lb.blossom.verts) heq ▸ hu))
    simpa only [toDualState_dualStep] using DualState.edgeDual_update_diff_blossom hv.isPart hvalid
      (List.mem_map_of_mem h₁) (List.mem_map_of_mem h₂) hne_lb hu hv'
  refine ⟨hp', hfeas', hv.extNodup, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by rw [exposedCount_dualStep]; exact hv.evenExposed, ?_⟩
  · intro v hv_ep
    obtain ⟨fe, hfe, rfl⟩ := hv.extBases v hv_ep
    exact ⟨_, List.mem_map_of_mem hfe, Blossom.base_updateTopWeight _ _ _⟩
  · intro e he
    have hpm : PairMatched st.extMatch e.1 e.2 := Or.inl he
    obtain ⟨fe₁, h₁, hb₁⟩ := hv.extBases e.1 hpm.mem_endpoints_left
    obtain ⟨fe₂, h₂, hb₂⟩ := hv.extBases e.2 hpm.mem_endpoints_right
    have hne : fe₁ ≠ fe₂ := fun h => hpm.ne hv.extNodup (hb₁.symm.trans (h ▸ hb₂))
    rw [hdiff h₁ h₂ hne (hb₁ ▸ Blossom.base_mem_verts _) (hb₂ ▸ Blossom.base_mem_verts _),
      extMatch_label_sign_sum_zero hv h₁ h₂ (hb₁ ▸ hb₂ ▸ hpm), zero_mul, add_zero]
    exact hv.extTight e he
  · intro fe' hfe' e he
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    rw [Blossom.allEdges_updateTopWeight] at he
    obtain ⟨h1, h2, hne⟩ := Blossom.mem_verts_of_mem_allEdges (hv.entry_structValid hfe) he
    rw [show ((st.dualStep Δ).toDualState.toOddSetDual hp').edgeDual e =
        (st.toDualState.toOddSetDual hv.isPart).edgeDual e by
      simpa only [toDualState_dualStep] using
        DualState.edgeDual_update_same_blossom hv.isPart Δ (List.mem_map_of_mem hfe) h1 h2 hne]
    exact hv.blossomTight fe hfe e he
  · intro fe' hfe' hfree
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    obtain ⟨hpar, partner, hpart, hpf, hpm⟩ := hv.freeSpec fe hfe hfree
    exact ⟨hpar, _, List.mem_map_of_mem hpart, hpf,
      by simpa only [dualStep, Blossom.base_updateTopWeight] using hpm⟩
  · intro fe' hfe' houter hpar
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    simpa only [dualStep, Blossom.base_updateTopWeight] using hv.outerRootSpec fe hfe houter hpar
  · intro i hi houter p hpar
    simp only [dualStep, List.length_map, List.getElem_map] at hi houter hpar ⊢
    obtain ⟨j, hj, hj_in, hp_eq, hpm⟩ := hv.outerChildSpec i hi houter p hpar
    exact ⟨j, hj, by simp [hj_in], by simp [Blossom.base_updateTopWeight, hp_eq], hpm⟩
  · intro i hi hinner
    simp only [dualStep, List.length_map, List.getElem_map] at hi hinner
    obtain ⟨⟨p, hpar, j, hj, hj_out, hp1, hp2, htp⟩, k, hk, hik, hk_out, hk_par, hk_pm⟩ :=
      hv.innerSpec i hi hinner
    have hne_ji : st.entries[j] ≠ st.entries[i] := fun h => by
      rw [h, hinner] at hj_out
      cases hj_out
    refine ⟨⟨p, by simp [dualStep, hpar], j, hj, by simp [dualStep, hj_out],
        by simp [dualStep, Blossom.verts_updateTopWeight, hp1],
        by simp [dualStep, Blossom.verts_updateTopWeight, hp2], ?_⟩,
      k, by simp [dualStep, hk], hik, by simp [dualStep, hk_out],
      by simp [dualStep, Blossom.base_updateTopWeight, hk_par],
      by simp [dualStep, Blossom.base_updateTopWeight, hk_pm]⟩
    rw [hdiff (List.getElem_mem (by omega)) (List.getElem_mem hi) hne_ji hp1 hp2, hj_out, hinner]
    simp only [BlossomLabel.sign, add_neg_cancel, zero_mul, add_zero]
    exact htp
  · obtain ⟨p, hp_par⟩ := hv.parity
    refine ⟨p ↔ Even (Δ : ℤ), fun fe' hfe' hnf v hv' => ?_⟩
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    simpa only [toDualState_dualStep] using DualState.effPot_parity_update hv.isPart hvalid
      (fun _ hlb hnf' w hw => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hlb; exact hp_par f hf hnf' w hw)
      ⟨fe.blossom.updateTopWeight fe.label Δ, fe.label⟩
      (by simp only [DualState.update, toDualState, List.map_map, Function.comp_def]
          exact List.mem_map_of_mem hfe) hnf v hv'
  · intro fe' hfe' hexp
    obtain ⟨fe, hfe, rfl⟩ := List.mem_map.mp hfe'
    have hexp₀ : fe.blossom.base ∉ endpoints st.extMatch := by
      simpa only [dualStep, Blossom.base_updateTopWeight] using hexp
    have hupd : ((st.dualStep Δ).toDualState.toOddSetDual hp').effPot fe.blossom.base =
        (st.toDualState.toOddSetDual hv.isPart).effPot fe.blossom.base + (Δ : ℤ) := by
      simpa only [toDualState_dualStep, ((hv.exposed_iff hfe).mp hexp₀).1, BlossomLabel.sign,
        one_mul] using DualState.effPot_update hv.isPart hvalid (lb := ⟨fe.blossom, fe.label⟩)
          (List.mem_map_of_mem hfe) (Blossom.base_mem_verts _)
    have hnn := hv.exposedNonneg fe hfe hexp₀
    rw [Blossom.base_updateTopWeight, hupd]
    omega

end PhaseState

end Cslib.Algorithms.Lean.Matching
