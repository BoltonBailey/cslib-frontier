/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Data.Finset.Option
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Chain

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Data.Finset.Fold
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset

/-!
# Gallai–Milgram Directed Path-Cover Theorem, Dilworth, and Rédei

Develops T. Gallai and A. N. Milgram's (1960) finite-digraph path-cover theorem
(`gallai_milgram_exists_subinit_cover` and `gallai_milgram_minDirPathCover_le`), together with
exact equality on transitive digraphs (`gallai_milgram_dilworth_eq`, Dilworth 1950) and tournament
Hamiltonian paths (`redei_hamiltonian_path_of_gallai_milgram`, Rédei 1934), strictly without
`Real` or `Complex` and with all newly introduced public definitions computable.

## Main definitions

* `Cslib.Combinatorics.GallaiMilgramRobbins.IsVertexDisjointDirPathCover`
* `Cslib.Combinatorics.GallaiMilgramRobbins.pathCoverInitFinset`
* `Cslib.Combinatorics.GallaiMilgramRobbins.IsDigraphIndepSet`
* `Cslib.Combinatorics.GallaiMilgramRobbins.digraphIndepNum`
* `Cslib.Combinatorics.GallaiMilgramRobbins.allDirPaths`
* `Cslib.Combinatorics.GallaiMilgramRobbins.minDirPathCover`

## Main results

* `Cslib.Combinatorics.GallaiMilgramRobbins.gallai_milgram_exists_subinit_cover`
* `Cslib.Combinatorics.GallaiMilgramRobbins.gallai_milgram_minDirPathCover_le`
* `Cslib.Combinatorics.GallaiMilgramRobbins.gallai_milgram_dilworth_eq`
* `Cslib.Combinatorics.GallaiMilgramRobbins.redei_hamiltonian_path_of_gallai_milgram`
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.Combinatorics.GallaiMilgramRobbins

universe u

/-- A finset `P` of nonempty simple directed paths in `D` partitioning the vertex set `V`. -/
@[expose] def IsVertexDisjointDirPathCover {V : Type u} (D : V → V → Prop)
    (P : Finset (List V)) : Prop :=
  (∀ p ∈ P, p ≠ [] ∧ p.Nodup ∧ p.IsChain D) ∧
    (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ v : V, ¬ (v ∈ p₁ ∧ v ∈ p₂)) ∧
    ∀ v : V, ∃ p ∈ P, v ∈ p

instance instDecidableIsVertexDisjointDirPathCover {V : Type u} [Fintype V]
    [DecidableEq V] (D : V → V → Prop) [DecidableRel D] (P : Finset (List V)) :
    Decidable (IsVertexDisjointDirPathCover D P) := by
  unfold IsVertexDisjointDirPathCover
  infer_instance

/-- The finset of initial (head) vertices of the paths in `P`. -/
@[expose] def pathCoverInitFinset {V : Type u} [DecidableEq V]
    (P : Finset (List V)) : Finset V :=
  P.biUnion fun p => p.head?.toFinset

/-- An independent set in digraph `D`: no directed arc in either direction between distinct
members. -/
@[expose] def IsDigraphIndepSet {V : Type u} (D : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ D u v ∧ ¬ D v u

instance instDecidableIsDigraphIndepSet {V : Type u} [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (S : Finset V) :
    Decidable (IsDigraphIndepSet D S) := by
  unfold IsDigraphIndepSet
  infer_instance

/-- Digraph independence number `α(D)`: maximum cardinality of an independent vertex set. -/
@[nospecialize, noinline] def digraphIndepNum {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : ℕ :=
  ((Finset.univ : Finset V).powerset.filter (IsDigraphIndepSet D)).sup Finset.card

private def extendDirPaths {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : ℕ → Finset (List V)
  | 0 => ∅
  | k + 1 =>
    let prev := extendDirPaths D k
    prev ∪ (Finset.univ.image fun v : V => [v]) ∪
      prev.biUnion fun p =>
        match p with
        | [] => ∅
        | w :: _ => (Finset.univ.filter fun u : V => u ∉ p ∧ D u w).image fun u => u :: p

/-- The finset of all nonempty simple directed paths in `D`. -/
def allDirPaths {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : Finset (List V) :=
  extendDirPaths D (Fintype.card V)

/-- Minimum cardinality of a vertex-disjoint directed path cover of `D`. -/
@[nospecialize, noinline] def minDirPathCover {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] : ℕ :=
  ((allDirPaths D).powerset.filter (IsVertexDisjointDirPathCover D)).fold min
    (Fintype.card V) Finset.card

private theorem mem_extendDirPaths_iff {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (k : ℕ) (p : List V) :
    p ∈ extendDirPaths D k ↔ p ≠ [] ∧ p.Nodup ∧ p.IsChain D ∧ p.length ≤ k := by
  induction k generalizing p with
  | zero =>
    simp only [extendDirPaths, Finset.notMem_empty, false_iff, not_and, not_le]
    exact fun hne _ _ => List.length_pos_of_ne_nil hne
  | succ k ih =>
    simp only [extendDirPaths, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_biUnion]
    constructor
    · rintro ((hprev | ⟨v, rfl⟩) | ⟨q, hq, hp⟩)
      · rcases (ih p).mp hprev with ⟨h1, h2, h3, h4⟩
        exact ⟨h1, h2, h3, by omega⟩
      · exact ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v, by simp⟩
      · cases q with
        | nil => exact absurd hp (Finset.notMem_empty _)
        | cons w r =>
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hp with ⟨u, ⟨hu_not, hDuw⟩, rfl⟩
          rcases (ih (w :: r)).mp hq with ⟨_, hnod, hch, hlen⟩
          refine ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hu_not, hnod⟩,
            List.isChain_cons_cons.mpr ⟨hDuw, hch⟩, ?_⟩
          simp only [List.length_cons] at hlen ⊢
          omega
    · rintro ⟨hne, hnod, hch, hlen⟩
      by_cases hle : p.length ≤ k
      · exact Or.inl (Or.inl ((ih p).mpr ⟨hne, hnod, hch, hle⟩))
      · cases p with
        | nil => exact absurd rfl hne
        | cons u tail =>
          cases tail with
          | nil => exact Or.inl (Or.inr ⟨u, rfl⟩)
          | cons w r =>
            refine Or.inr ⟨w :: r, (ih (w :: r)).mpr ⟨List.cons_ne_nil _ _,
              (List.nodup_cons.mp hnod).right, (List.isChain_cons_cons.mp hch).right, ?_⟩, ?_⟩
            · simp only [List.length_cons] at hlen ⊢
              omega
            · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨u, ⟨(List.nodup_cons.mp hnod).left, (List.isChain_cons_cons.mp hch).left⟩,
                rfl⟩

/-- `allDirPaths D` contains exactly the nonempty `Nodup` `D`-chains. -/
theorem mem_allDirPaths_iff {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (p : List V) :
    p ∈ allDirPaths D ↔ p ≠ [] ∧ p.Nodup ∧ p.IsChain D := by
  rw [allDirPaths, mem_extendDirPaths_iff]
  exact ⟨fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, h2.length_le_card⟩⟩

private theorem singleton_cover_valid {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) :
    IsVertexDisjointDirPathCover D (Finset.univ.image fun v : V => [v]) := by
  refine ⟨?_, ?_, fun v => ⟨[v], Finset.mem_image_of_mem _ (Finset.mem_univ v), by simp⟩⟩
  · intro p hp
    rcases Finset.mem_image.mp hp with ⟨v, _, rfl⟩
    exact ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v⟩
  · intro p₁ hp₁ p₂ hp₂ hne v ⟨hv₁, hv₂⟩
    rcases Finset.mem_image.mp hp₁ with ⟨v₁, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨v₂, _, rfl⟩
    simp only [List.mem_singleton] at hv₁ hv₂
    exact hne (by rw [← hv₁, ← hv₂])

/-- `minDirPathCover D` is attained and lower-bounds every vertex-disjoint directed path cover. -/
theorem minDirPathCover_spec {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] :
    (∃ P : Finset (List V), IsVertexDisjointDirPathCover D P ∧ P.card = minDirPathCover D) ∧
      ∀ P : Finset (List V), IsVertexDisjointDirPathCover D P → minDirPathCover D ≤ P.card := by
  let S := (allDirPaths D).powerset.filter (IsVertexDisjointDirPathCover D)
  let P₀ : Finset (List V) := Finset.univ.image fun v : V => [v]
  have hmem : ∀ Q, IsVertexDisjointDirPathCover D Q → Q ∈ S := fun Q hQ =>
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp =>
      (mem_allDirPaths_iff D p).mpr (hQ.left p hp), hQ⟩
  have hP₀_mem : P₀ ∈ S := hmem P₀ (singleton_cover_valid D)
  have hP₀_card : P₀.card ≤ Fintype.card V :=
    Finset.card_image_le.trans_eq Finset.card_univ
  obtain ⟨P, hPS, hPmin⟩ := Finset.exists_min_image S Finset.card ⟨P₀, hP₀_mem⟩
  have hPeq : P.card = minDirPathCover D := le_antisymm
    ((Finset.le_fold_min _).mpr ⟨(hPmin P₀ hP₀_mem).trans hP₀_card, hPmin⟩)
    ((Finset.fold_min_le _).mpr (Or.inr ⟨P, hPS, le_rfl⟩))
  exact ⟨⟨P, (Finset.mem_filter.mp hPS).right, hPeq⟩, fun Q hQ =>
    (Finset.fold_min_le _).mpr (Or.inr ⟨Q, hmem Q hQ, le_rfl⟩)⟩

/-- `digraphIndepNum D` is attained and upper-bounds every independent vertex set in `D`. -/
theorem digraphIndepNum_spec {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] :
    (∃ S : Finset V, IsDigraphIndepSet D S ∧ S.card = digraphIndepNum D) ∧
      ∀ S : Finset V, IsDigraphIndepSet D S → S.card ≤ digraphIndepNum D := by
  let T := (Finset.univ : Finset V).powerset.filter (IsDigraphIndepSet D)
  have hne : T.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset _,
    fun _ hu => absurd hu (Finset.notMem_empty _)⟩⟩
  obtain ⟨S, hST, hSeq⟩ := Finset.exists_mem_eq_sup T hne Finset.card
  exact ⟨⟨S, (Finset.mem_filter.mp hST).right, hSeq.symm⟩, fun S' hS' =>
    Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ S'), hS'⟩)⟩

private theorem mem_pathCoverInitFinset_iff {V : Type u} [DecidableEq V]
    {P : Finset (List V)} {v : V} :
    v ∈ pathCoverInitFinset P ↔ ∃ p ∈ P, p.head? = some v := by
  simp only [pathCoverInitFinset, Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def]

private theorem card_pathCoverInitFinset_eq {V : Type u} [DecidableEq V]
    {D : V → V → Prop} {P : Finset (List V)} (hP : IsVertexDisjointDirPathCover D P) :
    (pathCoverInitFinset P).card = P.card := by
  symm
  refine Finset.card_bij (fun p hp => p.head (hP.left p hp).left)
    (fun p hp => mem_pathCoverInitFinset_iff.mpr
      ⟨p, hp, List.head?_eq_some_head (hP.left p hp).left⟩)
    (fun p₁ hp₁ p₂ hp₂ heq => by_contra fun hne =>
      hP.right.left p₁ hp₁ p₂ hp₂ hne _ ⟨List.head_mem _, heq.symm ▸ List.head_mem _⟩) ?_
  intro v hv
  rcases mem_pathCoverInitFinset_iff.mp hv with ⟨p, hp, hhead⟩
  exact ⟨p, hp, Option.some.inj ((List.head?_eq_some_head (hP.left p hp).left).symm.trans hhead)⟩

/-- A vertex-disjoint directed path cover of `V \ {u}` whose paths avoid `u`. -/
private def IsPartialDirPathCover {V : Type u} (D : V → V → Prop) (u : V)
    (Q : Finset (List V)) : Prop :=
  (∀ q ∈ Q, u ∉ q ∧ q ≠ [] ∧ q.Nodup ∧ q.IsChain D) ∧
    (∀ q₁ ∈ Q, ∀ q₂ ∈ Q, q₁ ≠ q₂ → ∀ x : V, ¬ (x ∈ q₁ ∧ x ∈ q₂)) ∧
    ∀ x : V, x ≠ u → ∃ q ∈ Q, x ∈ q

private theorem prepend_head_pathCover {V : Type u} [DecidableEq V]
    {D : V → V → Prop} {Q : Finset (List V)} {u y : V}
    (hQ : IsPartialDirPathCover D u Q) (hy_init : y ∈ pathCoverInitFinset Q) (hDuy : D u y) :
    ∃ P' : Finset (List V), IsVertexDisjointDirPathCover D P' ∧ P'.card = Q.card ∧
      ∀ x ∈ pathCoverInitFinset P', x = u ∨ (x ∈ pathCoverInitFinset Q ∧ x ≠ y) := by
  rcases mem_pathCoverInitFinset_iff.mp hy_init with ⟨qy, hqy_mem, hqy_head⟩
  have huqy_not : u :: qy ∉ Q.erase qy := fun h =>
    (hQ.left _ (Finset.mem_of_mem_erase h)).left List.mem_cons_self
  refine ⟨insert (u :: qy) (Q.erase qy), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · rcases hQ.left qy hqy_mem with ⟨hnotu, hne, hnod, hch⟩
      cases qy with
      | nil => exact absurd rfl hne
      | cons y' r' =>
        have hy' : y' = y := Option.some.inj (by simpa using hqy_head)
        exact ⟨List.cons_ne_nil _ _, List.nodup_cons.mpr ⟨hnotu, hnod⟩,
          List.isChain_cons_cons.mpr ⟨hy' ▸ hDuy, hch⟩⟩
    · exact (hQ.left p (Finset.mem_of_mem_erase hp')).right
  · intro p₁ hp₁ p₂ hp₂ hne x ⟨hx₁, hx₂⟩
    rcases Finset.mem_insert.mp hp₁ with rfl | hp₁' <;>
      rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
    · exact hne rfl
    · rcases List.mem_cons.mp hx₁ with rfl | hxqy
      · exact (hQ.left p₂ (Finset.mem_of_mem_erase hp₂')).left hx₂
      · exact hQ.right.left qy hqy_mem p₂ (Finset.mem_of_mem_erase hp₂')
          (Finset.ne_of_mem_erase hp₂').symm x ⟨hxqy, hx₂⟩
    · rcases List.mem_cons.mp hx₂ with rfl | hxqy
      · exact (hQ.left p₁ (Finset.mem_of_mem_erase hp₁')).left hx₁
      · exact hQ.right.left p₁ (Finset.mem_of_mem_erase hp₁') qy hqy_mem
          (Finset.ne_of_mem_erase hp₁') x ⟨hx₁, hxqy⟩
    · exact hQ.right.left p₁ (Finset.mem_of_mem_erase hp₁') p₂ (Finset.mem_of_mem_erase hp₂') hne x
        ⟨hx₁, hx₂⟩
  · intro x
    by_cases hxu : x = u
    · exact ⟨u :: qy, Finset.mem_insert_self _ _, hxu ▸ List.mem_cons_self⟩
    · rcases hQ.right.right x hxu with ⟨q, hqQ, hxq⟩
      by_cases hqqy : q = qy
      · exact ⟨u :: qy, Finset.mem_insert_self _ _, List.mem_cons_of_mem u (hqqy ▸ hxq)⟩
      · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqqy, hqQ⟩), hxq⟩
  · finset_card
  · intro x hx
    rcases mem_pathCoverInitFinset_iff.mp hx with ⟨p, hp, hhead⟩
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact Or.inl (Option.some.inj (by simpa using hhead)).symm
    · refine Or.inr ⟨mem_pathCoverInitFinset_iff.mpr ⟨p, Finset.mem_of_mem_erase hp', hhead⟩,
        fun hxy => hQ.right.left p (Finset.mem_of_mem_erase hp') qy hqy_mem
          (Finset.ne_of_mem_erase hp') x
          ⟨List.mem_of_head? hhead, List.mem_of_head? (hxy ▸ hqy_head)⟩⟩

private theorem insert_singleton_pathCover {V : Type u} [DecidableEq V]
    {D : V → V → Prop} {Q : Finset (List V)} {u : V} (hQ : IsPartialDirPathCover D u Q) :
    IsVertexDisjointDirPathCover D (insert [u] Q) ∧
      pathCoverInitFinset (insert [u] Q) = insert u (pathCoverInitFinset Q) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp'
    · exact ⟨List.cons_ne_nil _ _, List.nodup_singleton u, List.isChain_singleton u⟩
    · exact (hQ.left p hp').right
  · intro p₁ hp₁ p₂ hp₂ hne x ⟨hx₁, hx₂⟩
    rcases Finset.mem_insert.mp hp₁ with rfl | hp₁' <;>
      rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
    · exact hne rfl
    · exact (hQ.left p₂ hp₂').left (List.mem_singleton.mp hx₁ ▸ hx₂)
    · exact (hQ.left p₁ hp₁').left (List.mem_singleton.mp hx₂ ▸ hx₁)
    · exact hQ.right.left p₁ hp₁' p₂ hp₂' hne x ⟨hx₁, hx₂⟩
  · intro x
    by_cases hxu : x = u
    · exact ⟨[u], Finset.mem_insert_self _ _, hxu ▸ List.mem_singleton.mpr rfl⟩
    · rcases hQ.right.right x hxu with ⟨q, hqQ, hxq⟩
      exact ⟨q, Finset.mem_insert_of_mem hqQ, hxq⟩
  · ext x
    simp only [mem_pathCoverInitFinset_iff, Finset.mem_insert]
    exact ⟨fun ⟨p, hp, hhead⟩ => hp.elim
        (fun h => Or.inl (Option.some.inj (by simpa [h] using hhead)).symm)
        (fun hp' => Or.inr ⟨p, hp', hhead⟩),
      fun hx => hx.elim (fun h => ⟨[u], Or.inl rfl, h ▸ rfl⟩)
        (fun ⟨p, hp', hhead⟩ => ⟨p, Or.inr hp', hhead⟩)⟩

private theorem partial_to_subtype_cover {V : Type u} [DecidableEq V]
    {D : V → V → Prop} {u : V} {Q : Finset (List V)} (hQ : IsPartialDirPathCover D u Q) :
    ∃ P₀ : Finset (List {x : V // x ≠ u}),
      IsVertexDisjointDirPathCover (fun a b => D a.val b.val) P₀ ∧
      P₀.image (List.map Subtype.val) = Q := by
  let lift (l : List V) (hl : u ∉ l) : List {x : V // x ≠ u} :=
    l.pmap Subtype.mk fun _ hx h => hl (h ▸ hx)
  have hmap (l : List V) (hl : u ∉ l) : (lift l hl).map Subtype.val = l := by
    simp [lift, List.map_pmap]
  let P₀ : Finset (List {x : V // x ≠ u}) :=
    Q.attach.image fun q => lift q.val (hQ.left q.val q.property).left
  refine ⟨P₀, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro p' hp'
    rcases Finset.mem_image.mp hp' with ⟨⟨q, hq⟩, _, rfl⟩
    have hm := hmap q (hQ.left q hq).left
    rcases (hQ.left q hq).right with ⟨hne, hnod, hch⟩
    exact ⟨fun hnil => hne (by simpa [hnil] using hm.symm),
      List.Nodup.of_map Subtype.val (hm.symm ▸ hnod),
      List.isChain_of_isChain_map Subtype.val (fun _ _ h => h) (hm.symm ▸ hch)⟩
  · intro p₁ hp₁ p₂ hp₂ hne x ⟨hx₁, hx₂⟩
    rcases Finset.mem_image.mp hp₁ with ⟨⟨q₁, hq₁⟩, _, rfl⟩
    rcases Finset.mem_image.mp hp₂ with ⟨⟨q₂, hq₂⟩, _, rfl⟩
    have hqne : q₁ ≠ q₂ := fun heq => by
      subst heq
      exact hne rfl
    exact hQ.right.left q₁ hq₁ q₂ hq₂ hqne x.val
      ⟨hmap q₁ _ ▸ List.mem_map_of_mem hx₁, hmap q₂ _ ▸ List.mem_map_of_mem hx₂⟩
  · intro x
    rcases hQ.right.right x.val x.property with ⟨q, hq, hxq⟩
    exact ⟨lift q (hQ.left q hq).left, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨q, hq⟩),
      List.mem_pmap.mpr ⟨x.val, hxq, rfl⟩⟩
  · ext q
    simp only [P₀, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨_, ⟨q', hq', rfl⟩, h⟩ => (hmap q' _ ▸ h) ▸ hq',
      fun hq => ⟨lift q (hQ.left q hq).left, ⟨q, hq, rfl⟩, hmap q _⟩⟩

private theorem subtype_cover_to_partial {V : Type u} [DecidableEq V]
    {D : V → V → Prop} {u : V} {P₀ : Finset (List {x : V // x ≠ u})}
    (hP₀ : IsVertexDisjointDirPathCover (fun a b => D a.val b.val) P₀) :
    IsPartialDirPathCover D u (P₀.image (List.map Subtype.val)) ∧
      (P₀.image (List.map Subtype.val)).card = P₀.card ∧
      pathCoverInitFinset (P₀.image (List.map Subtype.val)) =
        (pathCoverInitFinset P₀).image Subtype.val := by
  refine ⟨⟨?_, ?_, ?_⟩,
    Finset.card_image_of_injective P₀ (List.map_injective_iff.mpr Subtype.val_injective), ?_⟩
  · intro q hq
    rcases Finset.mem_image.mp hq with ⟨q', hq', rfl⟩
    rcases hP₀.left q' hq' with ⟨hne, hnod, hch⟩
    refine ⟨fun hu => ?_, mt List.map_eq_nil_iff.mp hne,
      hnod.map Subtype.val_injective,
      List.isChain_map_of_isChain Subtype.val (fun _ _ h => h) hch⟩
    rcases List.mem_map.mp hu with ⟨x, _, hxu⟩
    exact x.property hxu
  · intro q₁ hq₁ q₂ hq₂ hne x ⟨hx₁, hx₂⟩
    rcases Finset.mem_image.mp hq₁ with ⟨q₁', hq₁', rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨q₂', hq₂', rfl⟩
    rcases List.mem_map.mp hx₁ with ⟨x₁, hx₁', rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨x₂, hx₂', hx21⟩
    exact hP₀.right.left q₁' hq₁' q₂' hq₂' (fun h => hne (congrArg _ h)) x₁
      ⟨hx₁', (Subtype.ext hx21) ▸ hx₂'⟩
  · intro x hxu
    rcases hP₀.right.right ⟨x, hxu⟩ with ⟨q', hq', hxq'⟩
    exact ⟨q'.map Subtype.val, Finset.mem_image_of_mem _ hq', List.mem_map_of_mem hxq'⟩
  · ext x
    simp only [mem_pathCoverInitFinset_iff, Finset.mem_image]
    constructor
    · rintro ⟨q, ⟨q', hq', rfl⟩, hhead⟩
      rw [List.head?_map] at hhead
      cases hq'h : q'.head? with
      | none => simp [hq'h] at hhead
      | some x' =>
        rw [hq'h] at hhead
        exact ⟨x', ⟨q', hq', hq'h⟩, Option.some.inj hhead⟩
    · rintro ⟨x', ⟨q', hq', hq'h⟩, rfl⟩
      exact ⟨q'.map Subtype.val, ⟨q', hq', rfl⟩,
        by simp only [List.head?_map, hq'h, Option.map_some]⟩

private theorem digraphIndepNum_subtype_le {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (u : V) :
    digraphIndepNum (fun a b : {x : V // x ≠ u} => D a.val b.val) ≤ digraphIndepNum D := by
  rcases (digraphIndepNum_spec (fun a b : {x : V // x ≠ u} => D a.val b.val)).left with
    ⟨S', hS', hc⟩
  rw [← hc, ← Finset.card_image_of_injective S' Subtype.val_injective]
  refine (digraphIndepNum_spec D).right _ fun a ha b hb hab => ?_
  rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
  rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
  exact hS' a' ha' b' hb' (fun h => hab (congrArg Subtype.val h))

private theorem partial_tail_cover {V : Type u} [DecidableEq V]
    {D : V → V → Prop} {P : Finset (List V)} {u w : V} {r : List V}
    (hP : IsVertexDisjointDirPathCover D P) (hmem : (u :: w :: r) ∈ P) :
    IsPartialDirPathCover D u (insert (w :: r) (P.erase (u :: w :: r))) ∧
      pathCoverInitFinset (insert (w :: r) (P.erase (u :: w :: r))) ⊆
        insert w ((pathCoverInitFinset P).erase u) := by
  have hnotu_wr : u ∉ w :: r := (List.nodup_cons.mp (hP.left _ hmem).right.left).left
  have hnotu_er : ∀ q ∈ P.erase (u :: w :: r), u ∉ q := fun q hq huq =>
    hP.right.left q (Finset.mem_of_mem_erase hq) _ hmem (Finset.ne_of_mem_erase hq) u
      ⟨huq, List.mem_cons_self⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact ⟨hnotu_wr, List.cons_ne_nil _ _, (List.nodup_cons.mp (hP.left _ hmem).right.left).right,
        (List.isChain_cons_cons.mp (hP.left _ hmem).right.right).right⟩
    · exact ⟨hnotu_er q hq', hP.left q (Finset.mem_of_mem_erase hq')⟩
  · intro q₁ h₁ q₂ h₂ hne x ⟨hx₁, hx₂⟩
    rcases Finset.mem_insert.mp h₁ with rfl | h₁' <;>
      rcases Finset.mem_insert.mp h₂ with rfl | h₂'
    · exact hne rfl
    · exact hP.right.left _ hmem q₂ (Finset.mem_of_mem_erase h₂')
        (Finset.ne_of_mem_erase h₂').symm x ⟨List.mem_cons_of_mem u hx₁, hx₂⟩
    · exact hP.right.left q₁ (Finset.mem_of_mem_erase h₁') _ hmem (Finset.ne_of_mem_erase h₁') x
        ⟨hx₁, List.mem_cons_of_mem u hx₂⟩
    · exact hP.right.left q₁ (Finset.mem_of_mem_erase h₁') q₂ (Finset.mem_of_mem_erase h₂') hne x
        ⟨hx₁, hx₂⟩
  · intro x hxu
    rcases hP.right.right x with ⟨q, hqP, hxq⟩
    by_cases hqu : q = u :: w :: r
    · exact ⟨w :: r, Finset.mem_insert_self _ _,
        (List.mem_cons.mp (hqu ▸ hxq)).resolve_left hxu⟩
    · exact ⟨q, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hqu, hqP⟩), hxq⟩
  · intro x hx
    rcases mem_pathCoverInitFinset_iff.mp hx with ⟨q, hq, hhead⟩
    rcases Finset.mem_insert.mp hq with rfl | hq'
    · exact Finset.mem_insert.mpr (Or.inl (Option.some.inj (by simpa using hhead)).symm)
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
        ⟨fun h => hnotu_er q hq' (h ▸ List.mem_of_head? hhead),
          mem_pathCoverInitFinset_iff.mpr ⟨q, Finset.mem_of_mem_erase hq', hhead⟩⟩)

private theorem gallai_milgram_step_tail {V : Type u} [Fintype V] [DecidableEq V]
    {D : V → V → Prop} [DecidableRel D] {P : Finset (List V)} {u v w : V} {r : List V}
    (hP : IsVertexDisjointDirPathCover D P) (hpu_mem : (u :: w :: r) ∈ P)
    (hv_init : v ∈ pathCoverInitFinset P) (huv_ne : u ≠ v) (hDuv : D u v)
    (ihV : ∀ {P₀ : Finset (List {x : V // x ≠ u})},
      IsVertexDisjointDirPathCover (fun a b => D a.val b.val) P₀ →
      ∃ P₀', IsVertexDisjointDirPathCover (fun a b => D a.val b.val) P₀' ∧
        P₀'.card ≤ digraphIndepNum (fun a b : {x : V // x ≠ u} => D a.val b.val) ∧
        pathCoverInitFinset P₀' ⊆ pathCoverInitFinset P₀)
    (ihP : ∀ {P₁ : Finset (List V)}, P₁.card < P.card → IsVertexDisjointDirPathCover D P₁ →
      ∃ P', IsVertexDisjointDirPathCover D P' ∧
        P'.card ≤ digraphIndepNum D ∧ pathCoverInitFinset P' ⊆ pathCoverInitFinset P₁) :
    ∃ P' : Finset (List V), IsVertexDisjointDirPathCover D P' ∧
      P'.card ≤ digraphIndepNum D ∧ pathCoverInitFinset P' ⊆ pathCoverInitFinset P := by
  have hu_init : u ∈ pathCoverInitFinset P :=
    mem_pathCoverInitFinset_iff.mpr ⟨u :: w :: r, hpu_mem, rfl⟩
  obtain ⟨hQ₀, hQ₀_init⟩ := partial_tail_cover hP hpu_mem
  obtain ⟨P₀, hP₀_valid, hP₀_img⟩ := partial_to_subtype_cover hQ₀
  obtain ⟨P₀', hP₀'_valid, hP₀'_card, hP₀'_init⟩ := ihV hP₀_valid
  obtain ⟨hQ_part, hQ_card, hQ_init_eq⟩ := subtype_cover_to_partial hP₀'_valid
  let Q := P₀'.image (List.map Subtype.val)
  have hQ_init : pathCoverInitFinset Q ⊆ insert w ((pathCoverInitFinset P).erase u) := by
    have h1 := (subtype_cover_to_partial hP₀_valid).right.right
    rw [hP₀_img] at h1
    refine Finset.Subset.trans ?_ hQ₀_init
    rw [hQ_init_eq, h1]
    exact Finset.image_subset_image hP₀'_init
  have hfinish (y : V) (hyQ : y ∈ pathCoverInitFinset Q) (hDuy : D u y)
      (hdropw : y = w ∨ w ∉ pathCoverInitFinset Q) :
      ∃ P', IsVertexDisjointDirPathCover D P' ∧ P'.card ≤ digraphIndepNum D ∧
        pathCoverInitFinset P' ⊆ pathCoverInitFinset P := by
    rcases prepend_head_pathCover hQ_part hyQ hDuy with ⟨P', hP'_valid, hP'_card, hP'_init⟩
    refine ⟨P', hP'_valid, ?_, fun x hx => ?_⟩
    · rw [hP'_card, hQ_card]
      exact hP₀'_card.trans (digraphIndepNum_subtype_le D u)
    · rcases hP'_init x hx with rfl | ⟨hxQ, hxy⟩
      · exact hu_init
      · rcases Finset.mem_insert.mp (hQ_init hxQ) with rfl | hxer
        · exact hdropw.elim (fun h => absurd h.symm hxy) (fun h => absurd hxQ h)
        · exact Finset.mem_of_mem_erase hxer
  by_cases hw_init : w ∈ pathCoverInitFinset Q
  · exact hfinish w hw_init (List.isChain_cons_cons.mp (hP.left _ hpu_mem).right.right).left
      (Or.inl rfl)
  · by_cases hv_Q : v ∈ pathCoverInitFinset Q
    · exact hfinish v hv_Q hDuv (Or.inr hw_init)
    · obtain ⟨hP₁_valid, hP₁_init_eq⟩ := insert_singleton_pathCover hQ_part
      have hP₁_init : pathCoverInitFinset (insert [u] Q) ⊆ (pathCoverInitFinset P).erase v := by
        rw [hP₁_init_eq]
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxQ
        · exact Finset.mem_erase.mpr ⟨huv_ne, hu_init⟩
        · exact Finset.mem_erase.mpr ⟨fun hxv => hv_Q (hxv ▸ hxQ),
            Finset.mem_of_mem_erase ((Finset.mem_insert.mp (hQ_init hxQ)).resolve_left
              fun h => hw_init (h ▸ hxQ))⟩
      have hP₁_card : (insert [u] Q).card < P.card := by
        rw [← card_pathCoverInitFinset_eq hP₁_valid, ← card_pathCoverInitFinset_eq hP]
        finset_card [pathCoverInitFinset (insert [u] Q), pathCoverInitFinset P, {v}]
      rcases ihP hP₁_card hP₁_valid with ⟨P', h1, h2, h3⟩
      exact ⟨P', h1, h2, h3.trans (hP₁_init.trans (Finset.erase_subset _ _))⟩

private theorem partial_erase_singleton {V : Type u} [DecidableEq V]
    {D : V → V → Prop} {P : Finset (List V)} {u : V}
    (hP : IsVertexDisjointDirPathCover D P) (hmem : [u] ∈ P) :
    IsPartialDirPathCover D u (P.erase [u]) :=
  ⟨fun q hq => ⟨fun huq => hP.right.left q (Finset.mem_of_mem_erase hq) [u] hmem
      (Finset.ne_of_mem_erase hq) u ⟨huq, List.mem_cons_self⟩,
    hP.left q (Finset.mem_of_mem_erase hq)⟩,
   fun q₁ h₁ q₂ h₂ => hP.right.left q₁ (Finset.mem_of_mem_erase h₁)
      q₂ (Finset.mem_of_mem_erase h₂),
   fun x hxu => let ⟨q, hqP, hxq⟩ := hP.right.right x
     ⟨q, Finset.mem_erase.mpr
       ⟨fun heq => hxu (List.mem_singleton.mp (heq ▸ hxq)), hqP⟩, hxq⟩⟩

private theorem gallai_milgram_strong_induct :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] [DecidableEq V], Fintype.card V = n →
      ∀ (D : V → V → Prop) [DecidableRel D] {P : Finset (List V)},
        IsVertexDisjointDirPathCover D P →
        ∃ P' : Finset (List V), IsVertexDisjointDirPathCover D P' ∧
          P'.card ≤ digraphIndepNum D ∧ pathCoverInitFinset P' ⊆ pathCoverInitFinset P := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ihV =>
    intro V _ _ hcardV D _ P hP
    suffices ∀ m, ∀ {P : Finset (List V)}, P.card = m → IsVertexDisjointDirPathCover D P →
        ∃ P', IsVertexDisjointDirPathCover D P' ∧
          P'.card ≤ digraphIndepNum D ∧ pathCoverInitFinset P' ⊆ pathCoverInitFinset P from
      this P.card rfl hP
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ihP =>
      intro P hcardP hP
      by_cases hle : P.card ≤ digraphIndepNum D
      · exact ⟨P, hP, hle, Finset.Subset.rfl⟩
      · obtain ⟨u, hu_init, v, hv_init, huv_ne, hDuv⟩ :
            ∃ u ∈ pathCoverInitFinset P, ∃ v ∈ pathCoverInitFinset P, u ≠ v ∧ D u v := by
          have hnot : ¬ IsDigraphIndepSet D (pathCoverInitFinset P) := fun hind => by
            have h1 := (digraphIndepNum_spec D).right _ hind
            rw [card_pathCoverInitFinset_eq hP] at h1
            omega
          unfold IsDigraphIndepSet at hnot
          push Not at hnot
          rcases hnot with ⟨u₀, hu₀, v₀, hv₀, hne₀, harc⟩
          exact if h1 : D u₀ v₀ then ⟨u₀, hu₀, v₀, hv₀, hne₀, h1⟩
            else ⟨v₀, hv₀, u₀, hu₀, hne₀.symm, harc h1⟩
        rcases mem_pathCoverInitFinset_iff.mp hu_init with ⟨pu, hpu_mem, hpu_head⟩
        rcases mem_pathCoverInitFinset_iff.mp hv_init with ⟨pv, hpv_mem, hpv_head⟩
        cases hpu_eq : pu with
        | nil => exact absurd hpu_eq (hP.left pu hpu_mem).left
        | cons u' tail =>
          have hu' : u' = u := Option.some.inj (by simpa [hpu_eq] using hpu_head)
          rw [hu'] at hpu_eq
          cases tail with
          | nil =>
            have hpu_mem' : [u] ∈ P := hpu_eq ▸ hpu_mem
            have hpuv_ne : [u] ≠ pv := fun heq =>
              huv_ne (Option.some.inj (by simpa [← heq] using hpv_head))
            rcases prepend_head_pathCover (partial_erase_singleton hP hpu_mem')
              (mem_pathCoverInitFinset_iff.mpr
                ⟨pv, Finset.mem_erase.mpr ⟨hpuv_ne.symm, hpv_mem⟩, hpv_head⟩) hDuv with
              ⟨P₁, hP₁_valid, hP₁_card_eq, hP₁_init'⟩
            have hP₁_card : P₁.card < m := by
              rw [hP₁_card_eq, ← hcardP]
              finset_card
            rcases ihP P₁.card hP₁_card rfl hP₁_valid with ⟨P', h1, h2, h3⟩
            refine ⟨P', h1, h2, h3.trans fun x hx => (hP₁_init' x hx).elim (· ▸ hu_init) ?_⟩
            rintro ⟨hxQ₀, _⟩
            rcases mem_pathCoverInitFinset_iff.mp hxQ₀ with ⟨p, hp, hh⟩
            exact mem_pathCoverInitFinset_iff.mpr ⟨p, Finset.mem_of_mem_erase hp, hh⟩
          | cons w r =>
            have hcardV' : Fintype.card {x : V // x ≠ u} < n :=
              hcardV ▸ Fintype.card_subtype_lt (p := (· ≠ u)) (not_not.mpr rfl)
            exact gallai_milgram_step_tail hP (hpu_eq ▸ hpu_mem) hv_init huv_ne hDuv
              (fun hP₀ => ihV _ hcardV' rfl _ hP₀)
              (fun hlt hP₁ => ihP _ (hcardP ▸ hlt) rfl hP₁)

/-- **Gallai–Milgram strong initial-subset reduction (1960):** any vertex-disjoint directed path
cover `P` can be refined to one of size at most `digraphIndepNum D` whose initial vertices form a
subset of `pathCoverInitFinset P`. -/
theorem gallai_milgram_exists_subinit_cover {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] {P : Finset (List V)}
    (hP : IsVertexDisjointDirPathCover D P) :
    ∃ P' : Finset (List V), IsVertexDisjointDirPathCover D P' ∧
      P'.card ≤ digraphIndepNum D ∧ pathCoverInitFinset P' ⊆ pathCoverInitFinset P :=
  gallai_milgram_strong_induct (Fintype.card V) rfl D hP

/-- **Gallai–Milgram theorem (1960):** on every finite digraph `D`, the minimum directed path-cover
size is at most the digraph independence number. -/
theorem gallai_milgram_minDirPathCover_le {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] :
    minDirPathCover D ≤ digraphIndepNum D := by
  rcases gallai_milgram_exists_subinit_cover D (singleton_cover_valid D) with ⟨P', hP', hle, _⟩
  exact le_trans ((minDirPathCover_spec D).right P' hP') hle

/-- **Dilworth's theorem (1950)** recovered as exact equality in Gallai–Milgram for transitive
digraphs (in particular strict partial orders). -/
theorem gallai_milgram_dilworth_eq {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D]
    (htrans : ∀ u v w : V, D u v → D v w → D u w) :
    minDirPathCover D = digraphIndepNum D := by
  refine le_antisymm (gallai_milgram_minDirPathCover_le D) ?_
  classical
  rcases (minDirPathCover_spec D).left with ⟨P, hP, hPcard⟩
  rcases (digraphIndepNum_spec D).left with ⟨S, hSind, hScard⟩
  rw [← hPcard, ← hScard]
  have : Trans D D D := ⟨fun h1 h2 => htrans _ _ _ h1 h2⟩
  have : Std.Symm (fun a b => D a b ∨ D b a) := ⟨fun _ _ h => h.symm⟩
  let pathOf : V → List V := fun x => (hP.right.right x).choose
  refine Finset.card_le_card_of_injOn pathOf (fun x _ => (hP.right.right x).choose_spec.left) ?_
  intro x₁ hx₁ x₂ hx₂ heq
  by_contra hne
  have hm1 : pathOf x₁ ∈ P ∧ x₁ ∈ pathOf x₁ := (hP.right.right x₁).choose_spec
  have hm2 : pathOf x₂ ∈ P ∧ x₂ ∈ pathOf x₂ := (hP.right.right x₂).choose_spec
  have hpw : (pathOf x₁).Pairwise (fun a b => D a b ∨ D b a) :=
    (List.isChain_iff_pairwise.mp (hP.left _ hm1.left).right.right).imp fun h => Or.inl h
  have hcomp : D x₁ x₂ ∨ D x₂ x₁ := hpw.forall hm1.right (heq ▸ hm2.right) hne
  exact hcomp.elim (hSind x₁ hx₁ x₂ hx₂ hne).left (hSind x₁ hx₁ x₂ hx₂ hne).right

/-- **Rédei's theorem (1934)** recovered from Gallai–Milgram: every nonempty tournament (or
semicomplete digraph) admits a directed Hamiltonian path. -/
theorem redei_hamiltonian_path_of_gallai_milgram {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : V → V → Prop) [DecidableRel D]
    (htour : ∀ u v : V, u ≠ v → D u v ∨ D v u) :
    digraphIndepNum D = 1 ∧ minDirPathCover D = 1 ∧
      ∃ p : List V, p.Nodup ∧ p.IsChain D ∧ p.length = Fintype.card V := by
  rcases ‹Nonempty V› with ⟨v₀⟩
  have hind1 : digraphIndepNum D = 1 := by
    refine le_antisymm ?_ ?_
    · rcases (digraphIndepNum_spec D).left with ⟨S, hSind, hcard⟩
      rw [← hcard]
      by_contra hgt
      rcases Finset.one_lt_card.mp (by omega : 1 < S.card) with ⟨u, hu, v, hv, huv⟩
      exact (htour u v huv).elim (hSind u hu v hv huv).left (hSind u hu v hv huv).right
    · have hs : IsDigraphIndepSet D {v₀} := fun u hu v hv huv =>
        absurd ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm) huv
      simpa only [Finset.card_singleton] using (digraphIndepNum_spec D).right {v₀} hs
  have hcov1 : minDirPathCover D = 1 := by
    refine le_antisymm ?_ ?_
    · have := gallai_milgram_minDirPathCover_le D
      omega
    · rcases (minDirPathCover_spec D).left with ⟨P, hP, hcard⟩
      rcases hP.right.right v₀ with ⟨p, hp, _⟩
      exact hcard ▸ Finset.card_pos.mpr ⟨p, hp⟩
  refine ⟨hind1, hcov1, ?_⟩
  rcases (minDirPathCover_spec D).left with ⟨P, hP, hcard⟩
  rcases Finset.card_eq_one.mp (hcard.trans hcov1) with ⟨p, rfl⟩
  rcases hP.left p (Finset.mem_singleton_self p) with ⟨_, hnod, hch⟩
  refine ⟨p, hnod, hch, ?_⟩
  have htoFinset : p.toFinset = Finset.univ := by
    ext v
    simp only [List.mem_toFinset, Finset.mem_univ, iff_true]
    rcases hP.right.right v with ⟨q, hq, hvq⟩
    rwa [Finset.mem_singleton.mp hq] at hvq
  rw [← List.toFinset_card_of_nodup hnod, htoFinset, Finset.card_univ]

end Cslib.Combinatorics.GallaiMilgramRobbins
