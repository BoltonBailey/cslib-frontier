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
    refine ⟨?_, ?_⟩
    · rintro ((hprev | ⟨v, rfl⟩) | ⟨_ | ⟨w, r⟩, hq, hp⟩)
      · obtain ⟨h1, h2, h3, h4⟩ := (ih p).1 hprev
        exact ⟨h1, h2, h3, by omega⟩
      · exact ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v, by simp⟩
      · exact (Finset.notMem_empty _ hp).elim
      · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        obtain ⟨u, ⟨hu_not, hDuw⟩, rfl⟩ := hp
        obtain ⟨_, hnod, hch, hlen⟩ := (ih (w :: r)).1 hq
        exact ⟨List.cons_ne_nil _ _, List.nodup_cons.2 ⟨hu_not, hnod⟩,
          List.isChain_cons_cons.2 ⟨hDuw, hch⟩, by simp only [List.length_cons] at hlen ⊢; omega⟩
    · rintro ⟨hne, hnod, hch, hlen⟩
      rcases p with _ | ⟨u, _ | ⟨w, r⟩⟩
      · exact (hne rfl).elim
      · exact Or.inl (Or.inr ⟨u, rfl⟩)
      · exact Or.inr ⟨w :: r, (ih (w :: r)).2 ⟨List.cons_ne_nil _ _,
          (List.nodup_cons.1 hnod).2, (List.isChain_cons_cons.1 hch).2,
          by simp only [List.length_cons] at hlen ⊢; omega⟩,
          Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            (List.nodup_cons.1 hnod).1, (List.isChain_cons_cons.1 hch).1⟩, rfl⟩⟩

/-- `allDirPaths D` contains exactly the nonempty `Nodup` `D`-chains. -/
theorem mem_allDirPaths_iff {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] (p : List V) :
    p ∈ allDirPaths D ↔ p ≠ [] ∧ p.Nodup ∧ p.IsChain D := by
  rw [allDirPaths, mem_extendDirPaths_iff]
  exact ⟨fun ⟨h1, h2, h3, _⟩ => ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3, h2.length_le_card⟩⟩

private theorem singleton_cover_valid {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) :
    IsVertexDisjointDirPathCover D (Finset.univ.image fun v : V => [v]) :=
  ⟨fun _ hp => let ⟨v, _, h⟩ := Finset.mem_image.1 hp
      h ▸ ⟨List.cons_ne_nil _ _, List.nodup_singleton v, List.isChain_singleton v⟩,
   fun _ hp₁ _ hp₂ hne _ ⟨hv₁, hv₂⟩ => by
     obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hp₁
     obtain ⟨_, _, rfl⟩ := Finset.mem_image.1 hp₂
     simp only [List.mem_singleton] at hv₁ hv₂
     exact hne (by grind),
   fun v => ⟨[v], Finset.mem_image_of_mem _ (Finset.mem_univ v), List.mem_singleton_self v⟩⟩

/-- `minDirPathCover D` is attained and lower-bounds every vertex-disjoint directed path cover. -/
theorem minDirPathCover_spec {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] :
    (∃ P : Finset (List V), IsVertexDisjointDirPathCover D P ∧ P.card = minDirPathCover D) ∧
      ∀ P : Finset (List V), IsVertexDisjointDirPathCover D P → minDirPathCover D ≤ P.card := by
  let S := (allDirPaths D).powerset.filter (IsVertexDisjointDirPathCover D)
  let P₀ : Finset (List V) := Finset.univ.image fun v : V => [v]
  have hmem : ∀ Q, IsVertexDisjointDirPathCover D Q → Q ∈ S := fun Q hQ =>
    Finset.mem_filter.2 ⟨Finset.mem_powerset.2 fun p hp =>
      (mem_allDirPaths_iff D p).2 (hQ.1 p hp), hQ⟩
  have hP₀_mem : P₀ ∈ S := hmem P₀ (singleton_cover_valid D)
  obtain ⟨P, hPS, hPmin⟩ := Finset.exists_min_image S Finset.card ⟨P₀, hP₀_mem⟩
  exact ⟨⟨P, (Finset.mem_filter.1 hPS).2, le_antisymm
      ((Finset.le_fold_min _).2 ⟨(hPmin P₀ hP₀_mem).trans
        (Finset.card_image_le.trans_eq Finset.card_univ), hPmin⟩)
      ((Finset.fold_min_le _).2 (Or.inr ⟨P, hPS, le_rfl⟩))⟩,
    fun Q hQ => (Finset.fold_min_le _).2 (Or.inr ⟨Q, hmem Q hQ, le_rfl⟩)⟩

/-- `digraphIndepNum D` is attained and upper-bounds every independent vertex set in `D`. -/
theorem digraphIndepNum_spec {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] :
    (∃ S : Finset V, IsDigraphIndepSet D S ∧ S.card = digraphIndepNum D) ∧
      ∀ S : Finset V, IsDigraphIndepSet D S → S.card ≤ digraphIndepNum D := by
  let T := (Finset.univ : Finset V).powerset.filter (IsDigraphIndepSet D)
  obtain ⟨S, hST, hSeq⟩ := Finset.exists_mem_eq_sup T
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _,
      fun _ hu => (Finset.notMem_empty _ hu).elim⟩⟩ Finset.card
  exact ⟨⟨S, (Finset.mem_filter.1 hST).2, hSeq.symm⟩, fun S' hS' =>
    Finset.le_sup (f := Finset.card)
      (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hS'⟩)⟩

private theorem mem_pathCoverInitFinset_iff {V : Type u} [DecidableEq V]
    {P : Finset (List V)} {v : V} :
    v ∈ pathCoverInitFinset P ↔ ∃ t : List V, (v :: t) ∈ P := by
  simp only [pathCoverInitFinset, Finset.mem_biUnion, Option.mem_toFinset, Option.mem_def]
  exact ⟨fun ⟨p, hp, hh⟩ => match p, hp, hh with | _ :: t, hp, hh => ⟨t, Option.some.inj hh ▸ hp⟩,
    fun ⟨t, ht⟩ => ⟨v :: t, ht, rfl⟩⟩

/-- A vertex-disjoint directed path cover of a vertex subset `S`. -/
private def IsCoverOf {V : Type u} (D : V → V → Prop) (S : Finset V) (P : Finset (List V)) : Prop :=
  (∀ p ∈ P, (p ≠ [] ∧ p.Nodup ∧ p.IsChain D) ∧ ∀ x ∈ p, x ∈ S) ∧
    (∀ p₁ ∈ P, ∀ p₂ ∈ P, p₁ ≠ p₂ → ∀ x : V, ¬ (x ∈ p₁ ∧ x ∈ p₂)) ∧
    ∀ x ∈ S, ∃ p ∈ P, x ∈ p

private theorem card_pathCoverInitFinset_eq {V : Type u} [DecidableEq V]
    {D : V → V → Prop} {S : Finset V} {P : Finset (List V)} (hP : IsCoverOf D S P) :
    (pathCoverInitFinset P).card = P.card :=
  (Finset.card_bij (fun p hp => p.head (hP.1 p hp).1.1)
    (fun p hp => match p, hp with
      | [], hp => ((hP.1 _ hp).1.1 rfl).elim
      | _ :: t, hp => mem_pathCoverInitFinset_iff.2 ⟨t, hp⟩)
    (fun p₁ hp₁ p₂ hp₂ heq => by_contra fun hne =>
      hP.2.1 p₁ hp₁ p₂ hp₂ hne _ ⟨List.head_mem _, heq.symm ▸ List.head_mem _⟩)
    fun _ hv => let ⟨t, ht⟩ := mem_pathCoverInitFinset_iff.1 hv
      ⟨_ :: t, ht, rfl⟩).symm

private theorem isCoverOf_erase {V : Type u} [DecidableEq V] {D : V → V → Prop}
    {S : Finset V} {P : Finset (List V)} {a : V} {t : List V}
    (hP : IsCoverOf D S P) (hq : (a :: t) ∈ P) :
    IsCoverOf D (S \ (a :: t).toFinset) (P.erase (a :: t)) ∧
      pathCoverInitFinset (P.erase (a :: t)) ⊆ (pathCoverInitFinset P).erase a :=
  ⟨⟨fun p hp => let ⟨h1, h4⟩ := hP.1 p (Finset.mem_of_mem_erase hp)
      ⟨h1, fun x hx => Finset.mem_sdiff.2 ⟨h4 x hx, fun hxq =>
        hP.2.1 p (Finset.mem_of_mem_erase hp) _ hq (Finset.ne_of_mem_erase hp) x
          ⟨hx, List.mem_toFinset.1 hxq⟩⟩⟩,
    fun p₁ h₁ p₂ h₂ => hP.2.1 p₁ (Finset.mem_of_mem_erase h₁) p₂ (Finset.mem_of_mem_erase h₂),
    fun x hx => let ⟨p, hp, hxp⟩ := hP.2.2 x (Finset.mem_sdiff.1 hx).1
      ⟨p, Finset.mem_erase.2 ⟨fun h => (Finset.mem_sdiff.1 hx).2 (List.mem_toFinset.2 (h ▸ hxp)),
        hp⟩, hxp⟩⟩,
   fun x hx => let ⟨t', ht'⟩ := mem_pathCoverInitFinset_iff.1 hx
     Finset.mem_erase.2 ⟨fun hxa =>
       hP.2.1 _ (Finset.mem_of_mem_erase ht') _ hq (Finset.ne_of_mem_erase ht') x
         ⟨List.mem_cons_self, hxa ▸ List.mem_cons_self⟩,
       mem_pathCoverInitFinset_iff.2 ⟨t', Finset.mem_of_mem_erase ht'⟩⟩⟩

private theorem isCoverOf_insert {V : Type u} [DecidableEq V] {D : V → V → Prop}
    {S : Finset V} {Q : Finset (List V)} {p : List V}
    (hQ : IsCoverOf D S Q) (hp : p ≠ [] ∧ p.Nodup ∧ p.IsChain D)
    (hdisj : ∀ x ∈ p, x ∉ S) :
    IsCoverOf D (S ∪ p.toFinset) (insert p Q) ∧ p ∉ Q ∧
      pathCoverInitFinset (insert p Q) = p.head?.toFinset ∪ pathCoverInitFinset Q := by
  have hpnot : p ∉ Q := fun hpQ => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil p hp.1
    exact hdisj x hx ((hQ.1 p hpQ).2 x hx)
  refine ⟨⟨fun q hq => (Finset.mem_insert.1 hq).elim
      (fun h => h.symm ▸ ⟨hp, fun x hx => Finset.mem_union_right _ (List.mem_toFinset.2 hx)⟩)
      (fun hq' => let ⟨h1, h4⟩ := hQ.1 q hq'
        ⟨h1, fun x hx => Finset.mem_union_left _ (h4 x hx)⟩),
    fun q₁ h₁ q₂ h₂ hne x ⟨hx₁, hx₂⟩ => by
      rcases Finset.mem_insert.1 h₁ with rfl | h₁' <;> rcases Finset.mem_insert.1 h₂ with rfl | h₂'
      · exact hne rfl
      · exact hdisj x hx₁ ((hQ.1 q₂ h₂').2 x hx₂)
      · exact hdisj x hx₂ ((hQ.1 q₁ h₁').2 x hx₁)
      · exact hQ.2.1 q₁ h₁' q₂ h₂' hne x ⟨hx₁, hx₂⟩,
    fun x hx => (Finset.mem_union.1 hx).elim
      (fun hxS => let ⟨q, hq, hxq⟩ := hQ.2.2 x hxS
        ⟨q, Finset.mem_insert_of_mem hq, hxq⟩)
      fun hxp => ⟨p, Finset.mem_insert_self _ _, List.mem_toFinset.1 hxp⟩⟩,
    hpnot, Finset.biUnion_insert⟩

private theorem prepend_head_pathCover {V : Type u} [DecidableEq V]
    {D : V → V → Prop} {S : Finset V} {Q : Finset (List V)} {u y : V}
    (huS : u ∈ S) (hQ : IsCoverOf D (S.erase u) Q)
    (hy_init : y ∈ pathCoverInitFinset Q) (hDuy : D u y) :
    ∃ P' : Finset (List V), IsCoverOf D S P' ∧ P'.card = Q.card ∧
      ∀ x ∈ pathCoverInitFinset P', x = u ∨ (x ∈ pathCoverInitFinset Q ∧ x ≠ y) := by
  obtain ⟨r', hqy_mem⟩ := mem_pathCoverInitFinset_iff.1 hy_init
  obtain ⟨⟨_, hnod, hch⟩, hsub⟩ := hQ.1 _ hqy_mem
  obtain ⟨her, her_init⟩ := isCoverOf_erase hQ hqy_mem
  obtain ⟨hcov, hnot, hinit⟩ := isCoverOf_insert her
    ⟨List.cons_ne_nil _ _, List.nodup_cons.2 ⟨fun h => (Finset.mem_erase.1 (hsub u h)).1 rfl, hnod⟩,
      List.isChain_cons_cons.2 ⟨hDuy, hch⟩⟩
    fun x hx h => by
      simp only [Finset.mem_sdiff, Finset.mem_erase, List.mem_toFinset] at h
      exact (List.mem_cons.1 hx).elim h.1.1 h.2
  have hU : (S.erase u \ (y :: r').toFinset) ∪ (u :: y :: r').toFinset = S := by
    rw [List.toFinset_cons (a := u), Finset.union_insert,
      Finset.sdiff_union_of_subset fun x hx => hsub x (List.mem_toFinset.1 hx),
      Finset.insert_erase huS]
  refine ⟨insert (u :: y :: r') (Q.erase (y :: r')), hU ▸ hcov, by
      rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_add_one hqy_mem], fun x hx => ?_⟩
  rw [hinit, Finset.mem_union, List.head?_cons, Option.toFinset_some, Finset.mem_singleton] at hx
  exact hx.elim Or.inl fun h => Or.inr (Finset.mem_erase.1 (her_init h)).symm

/-- **Gallai–Milgram strong initial-subset reduction (1960):** any vertex-disjoint directed path
cover `P` can be refined to one of size at most `digraphIndepNum D` whose initial vertices form a
subset of `pathCoverInitFinset P`. -/
theorem gallai_milgram_exists_subinit_cover {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] {P : Finset (List V)}
    (hP : IsVertexDisjointDirPathCover D P) :
    ∃ P' : Finset (List V), IsVertexDisjointDirPathCover D P' ∧
      P'.card ≤ digraphIndepNum D ∧ pathCoverInitFinset P' ⊆ pathCoverInitFinset P := by
  let I := pathCoverInitFinset (V := V)
  have hmain : ∀ (S : Finset V) {P : Finset (List V)}, IsCoverOf D S P →
      ∃ P', IsCoverOf D S P' ∧ P'.card ≤ digraphIndepNum D ∧ I P' ⊆ I P := fun S => by
    induction S using Finset.strongInduction with | H S ihS =>
    intro P hP
    induction hm : P.card using Nat.strong_induction_on generalizing P with | _ m ihP =>
    by_cases hle : P.card ≤ digraphIndepNum D
    · exact ⟨P, hP, hle, Finset.Subset.rfl⟩
    · obtain ⟨u, hu_init, v, hv_init, huv_ne, hDuv⟩ : ∃ u ∈ I P, ∃ v ∈ I P, u ≠ v ∧ D u v := by
        by_contra! hno
        exact hle <| card_pathCoverInitFinset_eq hP ▸ (digraphIndepNum_spec D).2 _
          fun a ha b hb hab => ⟨hno a ha b hb hab, hno b hb a ha hab.symm⟩
      obtain ⟨tail, hmem⟩ := mem_pathCoverInitFinset_iff.1 hu_init
      obtain ⟨⟨_, hnod, hch⟩, hsub⟩ := hP.1 _ hmem
      have huS : u ∈ S := hsub u List.mem_cons_self
      obtain ⟨her, her_init⟩ := isCoverOf_erase hP hmem
      obtain ⟨Q₀, hQ₀, hQ₀_init⟩ : ∃ Q₀, IsCoverOf D (S.erase u) Q₀ ∧
          I Q₀ ⊆ tail.head?.toFinset ∪ (I P).erase u := by
        rcases tail with _ | ⟨w, r⟩
        · exact ⟨P.erase [u], by simpa [Finset.sdiff_singleton_eq_erase] using her,
            fun _ hx => Finset.mem_union_right _ (her_init hx)⟩
        · obtain ⟨hQ₀, -, hQ₀i⟩ := isCoverOf_insert her
            ⟨List.cons_ne_nil _ _, (List.nodup_cons.1 hnod).2, (List.isChain_cons_cons.1 hch).2⟩
            fun _ hx h => (Finset.mem_sdiff.1 h).2 (List.mem_toFinset.2 (List.mem_cons_of_mem u hx))
          have hU : (S \ (u :: w :: r).toFinset) ∪ (w :: r).toFinset = S.erase u := by
            rw [List.toFinset_cons (a := u), Finset.sdiff_insert, ← Finset.erase_sdiff_comm,
              Finset.sdiff_union_of_subset fun x hx => Finset.mem_erase.2
                ⟨fun (h : x = u) => (List.nodup_cons.1 hnod).1 (h ▸ List.mem_toFinset.1 hx),
                  hsub x (List.mem_cons_of_mem u (List.mem_toFinset.1 hx))⟩]
          exact ⟨_, hU ▸ hQ₀,
            fun _ hx => Finset.mem_union.2 ((Finset.mem_union.1 (hQ₀i ▸ hx)).imp id (her_init ·))⟩
      obtain ⟨Q, hQ, hQ_card, hQ_sub⟩ := ihS (S.erase u) (Finset.erase_ssubset huS) hQ₀
      rcases Classical.em (∃ y ∈ I Q, D u y ∧ ∀ w ∈ tail.head?.toFinset, w = y ∨ w ∉ I Q) with
          ⟨y, hyQ, hDuy, hdrop⟩ | hy
      · obtain ⟨P', hP', hP'_card, hP'_init⟩ := prepend_head_pathCover huS hQ hyQ hDuy
        exact ⟨P', hP', hP'_card.symm ▸ hQ_card, fun x hx => (hP'_init x hx).elim (· ▸ hu_init)
          fun ⟨hxQ, hxy⟩ => (Finset.mem_union.1 (hQ₀_init (hQ_sub hxQ))).elim
            (fun h => ((hdrop x h).elim hxy (· hxQ)).elim) Finset.mem_of_mem_erase⟩
      · have hnow {w} (hw : w ∈ tail.head?.toFinset) (hwQ : w ∈ I Q) : False :=
          match tail, hch, Option.mem_toFinset.1 hw with
          | _ :: _, hc, h => hy ⟨w, hwQ, (Option.some.inj h).symm ▸ (List.isChain_cons_cons.1 hc).1,
              fun _ hx => Or.inl (Option.some.inj ((Option.mem_toFinset.1 hx).symm.trans h))⟩
        obtain ⟨hP₁, -, hP₁_i⟩ := isCoverOf_insert hQ
          ⟨List.cons_ne_nil _ _, List.nodup_singleton u, List.isChain_singleton u⟩
          fun _ hx => by simp [List.mem_singleton.1 hx]
        have hP₁_v : IsCoverOf D S (insert [u] Q) := by simpa [Finset.insert_erase huS] using hP₁
        have hP₁_init : I (insert [u] Q) ⊆ (I P).erase v := fun x hx =>
          Finset.mem_erase.2 <| (Finset.mem_union.1 (Eq.mp (congrArg (x ∈ ·) hP₁_i) hx)).elim
            (fun h => (by simpa using h : x = u).symm ▸ ⟨huv_ne, hu_init⟩)
            fun hxQ => ⟨fun h => hy ⟨v, h ▸ hxQ, hDuv, fun _ hw => Or.inr (hnow hw)⟩,
              Finset.mem_of_mem_erase
                ((Finset.mem_union.1 (hQ₀_init (hQ_sub hxQ))).resolve_left (hnow · hxQ))⟩
        exact (ihP _ ((card_pathCoverInitFinset_eq hP₁_v).symm.trans_lt <|
          (Finset.card_le_card hP₁_init).trans_lt <| (Finset.card_erase_lt_of_mem hv_init).trans_eq
            ((card_pathCoverInitFinset_eq hP).trans hm)) hP₁_v rfl).imp fun _ ⟨h1, h2, h3⟩ =>
          ⟨h1, h2, h3.trans (hP₁_init.trans (Finset.erase_subset _ _))⟩
  exact (hmain Finset.univ ⟨fun p hp => ⟨hP.1 p hp, fun _ _ => Finset.mem_univ _⟩, hP.2.1,
      fun x _ => hP.2.2 x⟩).imp fun _ ⟨hP', hcard, hsub⟩ =>
    ⟨⟨fun p hp => (hP'.1 p hp).1, hP'.2.1, fun x => hP'.2.2 x (Finset.mem_univ x)⟩, hcard, hsub⟩

/-- **Gallai–Milgram theorem (1960):** on every finite digraph `D`, the minimum directed path-cover
size is at most the digraph independence number. -/
theorem gallai_milgram_minDirPathCover_le {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D] :
    minDirPathCover D ≤ digraphIndepNum D := by
  obtain ⟨P', hP', hle, _⟩ := gallai_milgram_exists_subinit_cover D (singleton_cover_valid D)
  exact le_trans ((minDirPathCover_spec D).2 P' hP') hle

/-- **Dilworth's theorem (1950)** recovered as exact equality in Gallai–Milgram for transitive
digraphs (in particular strict partial orders). -/
theorem gallai_milgram_dilworth_eq {V : Type u} [Fintype V] [DecidableEq V]
    (D : V → V → Prop) [DecidableRel D]
    (htrans : ∀ u v w : V, D u v → D v w → D u w) :
    minDirPathCover D = digraphIndepNum D := by
  refine le_antisymm (gallai_milgram_minDirPathCover_le D) ?_
  classical
  obtain ⟨P, hP, hPcard⟩ := (minDirPathCover_spec D).1
  obtain ⟨S, hSind, hScard⟩ := (digraphIndepNum_spec D).1
  rw [← hPcard, ← hScard]
  have : Trans D D D := ⟨fun h1 h2 => htrans _ _ _ h1 h2⟩
  have : Std.Symm (fun a b => D a b ∨ D b a) := ⟨fun _ _ h => h.symm⟩
  refine Finset.card_le_card_of_injOn (fun x => (hP.2.2 x).choose)
    (fun x _ => (hP.2.2 x).choose_spec.1) fun x₁ hx₁ x₂ hx₂ heq => by_contra fun hne => ?_
  have hm1 := (hP.2.2 x₁).choose_spec
  have hm2 := (hP.2.2 x₂).choose_spec
  dsimp only at heq
  have hpw : (hP.2.2 x₁).choose.Pairwise (fun a b => D a b ∨ D b a) :=
    (List.isChain_iff_pairwise.1 (hP.1 _ hm1.1).2.2).imp fun h => Or.inl h
  exact (hpw.forall hm1.2 (heq ▸ hm2.2) hne).elim
    (hSind x₁ hx₁ x₂ hx₂ hne).1 (hSind x₁ hx₁ x₂ hx₂ hne).2

/-- **Rédei's theorem (1934)** recovered from Gallai–Milgram: every nonempty tournament (or
semicomplete digraph) admits a directed Hamiltonian path. -/
theorem redei_hamiltonian_path_of_gallai_milgram {V : Type u} [Fintype V] [DecidableEq V]
    [Nonempty V] (D : V → V → Prop) [DecidableRel D]
    (htour : ∀ u v : V, u ≠ v → D u v ∨ D v u) :
    digraphIndepNum D = 1 ∧ minDirPathCover D = 1 ∧
      ∃ p : List V, p.Nodup ∧ p.IsChain D ∧ p.length = Fintype.card V := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hind1 : digraphIndepNum D = 1 := le_antisymm
    (by
      obtain ⟨S, hSind, hcard⟩ := (digraphIndepNum_spec D).1
      exact hcard ▸ by_contra fun hgt =>
        let ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
        (htour u v huv).elim (hSind u hu v hv huv).1 (hSind u hu v hv huv).2)
    (by simpa only [Finset.card_singleton] using
      (digraphIndepNum_spec D).2 {v₀} fun u hu v hv huv =>
        (huv ((Finset.mem_singleton.1 hu).trans (Finset.mem_singleton.1 hv).symm)).elim)
  obtain ⟨P, hP, hcard⟩ := (minDirPathCover_spec D).1
  have hcov1 : minDirPathCover D = 1 := le_antisymm
    ((gallai_milgram_minDirPathCover_le D).trans_eq hind1)
    (let ⟨p, hp, _⟩ := hP.2.2 v₀
     hcard ▸ Finset.card_pos.2 ⟨p, hp⟩)
  obtain ⟨p, rfl⟩ := Finset.card_eq_one.1 (hcard.trans hcov1)
  obtain ⟨_, hnod, hch⟩ := hP.1 p (Finset.mem_singleton_self p)
  refine ⟨hind1, hcov1, p, hnod, hch, ?_⟩
  rw [← List.toFinset_card_of_nodup hnod, Finset.eq_univ_iff_forall.2 fun v =>
    let ⟨_, hq, hvq⟩ := hP.2.2 v
    List.mem_toFinset.2 (Finset.mem_singleton.1 hq ▸ hvq), Finset.card_univ]

end Cslib.Combinatorics.GallaiMilgramRobbins
