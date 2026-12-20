/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.BondyChvatalEdmondsGallaiAndRedei.MatchingCore

import CslibFrontier.Tactic.FinsetCard
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Lemma

/-!
# Edmonds–Gallai Matching Decomposition Theorem

Zero-`Real` formalization of the Gallai–Edmonds matching structure theorem
(`edmonds_gallai_decomposition`), following Schrijver's stability-lemma proof ([Schrijver2003],
Vol. A, §24.4b).

## Main results

* `Cslib.Combinatorics.HamiltonianAndGallai.edmonds_gallai_decomposition`: characterizes the
  canonical partition `(gallaiD G, gallaiA G, gallaiC G)`, proves every component of `G[D]` is
  factor-critical and odd, describes the exact structure of every maximum edge matching across
  `D`, `A`, and `C`, and establishes the Tutte–Berge barrier identity
  `2 * maxMatchingSize G + (inducedCompFinsets G (gallaiD G)).card =`
  `Fintype.card V + (gallaiA G).card`.

## Implementation notes

The proof proceeds by induction on `(gallaiA G).card`:
* **Base case (`edmonds_gallai_base`, `gallaiA G = ∅`):** structural walk induction in each
  component `K` of `G[D]` (`gallaiD_comp_miss_le_one`) paired with `symmDiff_component_flip` shows
  no maximum matching misses two distinct vertices of the same component `K` of `G[D]`, yielding
  factor-criticality, oddness of each `K`, and `2 * ν(G) + |comp(D)| = |V|`.
* **Stability step (`schrijver_stability`, `edmonds_gallai_ind_step`):** deleting any vertex
  `a ∈ gallaiA G` reduces `maxMatchingSize` by `1` while preserving `gallaiD` verbatim, so
  `|gallaiA|` drops by `1` and components of `G[D]` lift isomorphically (`isFactorCritical_of_iso`).
* **Maximum-matching structure:** zero-slack counting across `D`, `A`, and `C` forces every vertex
  of `C` to match within `C`, every vertex of `A` to match into a distinct component of `G[D]`, and
  every component `K` of `G[D]` to carry `(K.card - 1) / 2` internal matching edges.

## References

* T. Gallai, *Kritische Graphen II*, Magyar Tud. Akad. Mat. Kutató Int. Közl. **8** (1963),
  373–395; *Maximale Systeme unabhängiger Kanten*, ibid. **9** (1964), 401–413.
* J. Edmonds, *Paths, trees, and flowers*, Canad. J. Math. **17** (1965), 449–467.
* [A. Schrijver, *Combinatorial Optimization: Polyhedra and Efficiency*][Schrijver2003], Vol. A,
  §24.4b (pp. 423–425).
-/

assert_not_exists Real

public section

namespace Cslib.Combinatorics.HamiltonianAndGallai

open scoped BigOperators

universe u

private lemma exists_unique_comp_of_mem {V : Type u} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {v : V} (hv : v ∈ S) :
    ∃ K ∈ inducedCompFinsets G S, v ∈ K :=
  ⟨iterInducedNbh G S S.card {v}, Finset.mem_image.mpr ⟨v, hv, rfl⟩,
    subset_iterInducedNbh G S S.card {v} (Finset.mem_singleton_self v)⟩

private abbrev crossEdges {W : Type u} [DecidableEq W]
    (M : Finset (Sym2 W)) (S T : Finset W) : Finset (Sym2 W) :=
  M.filter fun e => ∃ x ∈ S, ∃ y ∈ T, e = s(x, y)

private lemma disjoint_filter_cross {W : Type u} [DecidableEq W] {M : Finset (Sym2 W)}
    {S₁ T₁ S₂ T₂ : Finset W} (hT₁S₂ : Disjoint T₁ S₂) (hT₁T₂ : Disjoint T₁ T₂) :
    Disjoint (crossEdges M S₁ T₁) (crossEdges M S₂ T₂) :=
  Finset.disjoint_left.mpr fun _ h1 h2 => by
    obtain ⟨_, _, y₁, hy₁, rfl⟩ := (Finset.mem_filter.mp h1).2
    obtain ⟨x₂, hx₂, y₂, hy₂, heq⟩ := (Finset.mem_filter.mp h2).2
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Finset.disjoint_left.mp hT₁T₂ hy₁ hy₂
    · exact Finset.disjoint_left.mp hT₁S₂ hy₁ hx₂

private lemma sum_card_filter_inducedCompFinsets {W : Type u} [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] (S : Finset W) (p : W → Prop) [DecidablePred p] :
    ∑ K ∈ inducedCompFinsets H S, (K.filter p).card = (S.filter p).card := by
  rw [← Finset.card_biUnion fun K₁ hK₁ K₂ hK₂ hne =>
    Disjoint.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
      (inducedCompFinsets_pairwiseDisjoint H S K₁ hK₁ K₂ hK₂ hne)]
  congr 1
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_filter]
  refine ⟨fun ⟨K, hK, hvK, hp⟩ => ⟨(mem_inducedCompFinsets_props H S hK).subset hvK, hp⟩,
    fun ⟨hvS, hp⟩ => ?_⟩
  obtain ⟨K, hK, hvK⟩ := exists_unique_comp_of_mem H S hvS
  exact ⟨K, hK, hvK, hp⟩

section EdmondsGallai

variable {V : Type u} [Fintype V] [DecidableEq V]

private lemma mem_matchedFinset {M : Finset (Sym2 V)} {v : V} :
    v ∈ matchedFinset M ↔ ∃ e ∈ M, v ∈ e := by
  simp [matchedFinset]

private lemma matchedFinset_mono {M₁ M₂ : Finset (Sym2 V)} (h : M₁ ⊆ M₂) :
    matchedFinset M₁ ⊆ matchedFinset M₂ := fun _ hv => by
  obtain ⟨e, he, hve⟩ := mem_matchedFinset.mp hv
  exact mem_matchedFinset.mpr ⟨e, h he, hve⟩

private lemma mem_matchedFinset_insert {M : Finset (Sym2 V)} {u v x : V} :
    x ∈ matchedFinset (insert s(u, v) M) ↔ x = u ∨ x = v ∨ x ∈ matchedFinset M := by
  simp only [mem_matchedFinset, Finset.mem_insert, exists_eq_or_imp, Sym2.mem_iff]
  tauto

private lemma isEdgeMatching_insert
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M)
    {u v : V} (hadj : G.Adj u v) (hu : u ∉ matchedFinset M) (hv : v ∉ matchedFinset M) :
    IsEdgeMatching G (insert s(u, v) M) ∧ (insert s(u, v) M).card = M.card + 1 := by
  have hnotM : s(u, v) ∉ M := fun hmem =>
    hu (mem_matchedFinset.mpr ⟨s(u, v), hmem, Sym2.mem_mk_left u v⟩)
  refine ⟨⟨Finset.insert_subset_iff.mpr ⟨G.mem_edgeFinset.mpr hadj, hM.1⟩,
    fun e₁ h1 e₂ h2 hne w ⟨hw1, hw2⟩ => ?_⟩, Finset.card_insert_of_notMem hnotM⟩
  simp only [Finset.mem_insert] at h1 h2
  rcases h1 with rfl | h1 <;> rcases h2 with rfl | h2
  · exact hne rfl
  · rcases Sym2.mem_iff.mp hw1 with rfl | rfl <;>
      exact ‹_ ∉ matchedFinset M› (mem_matchedFinset.mpr ⟨e₂, h2, hw2⟩)
  · rcases Sym2.mem_iff.mp hw2 with rfl | rfl <;>
      exact ‹_ ∉ matchedFinset M› (mem_matchedFinset.mpr ⟨e₁, h1, hw1⟩)
  · exact hM.2 e₁ h1 e₂ h2 hne w ⟨hw1, hw2⟩

private lemma disjoint_matchedFinset_of_disjoint
    {G : SimpleGraph V} [DecidableRel G.Adj] {M M₁ M₂ : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) (h1 : M₁ ⊆ M) (h2 : M₂ ⊆ M) (hdisj : Disjoint M₁ M₂) :
    Disjoint (matchedFinset M₁) (matchedFinset M₂) :=
  Finset.disjoint_left.mpr fun v hv1 hv2 => by
    obtain ⟨e₁, he₁, hve₁⟩ := mem_matchedFinset.mp hv1
    obtain ⟨e₂, he₂, hve₂⟩ := mem_matchedFinset.mp hv2
    exact hM.2 e₁ (h1 he₁) e₂ (h2 he₂) (fun h => Finset.disjoint_left.mp hdisj he₁ (h ▸ he₂)) v
      ⟨hve₁, hve₂⟩

private lemma card_inter_matchedFinset_of_cross
    {G : SimpleGraph V} [DecidableRel G.Adj] {M M' : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) (hsub : M' ⊆ M) {S T : Finset V} (hdisj : Disjoint S T)
    (hcross : ∀ e ∈ M', ∃ s ∈ S, ∃ t ∈ T, e = s(s, t)) :
    (S ∩ matchedFinset M').card = M'.card := by
  induction M' using Finset.induction_on with
  | empty => simp [matchedFinset]
  | @insert e M' he ih =>
    obtain ⟨s, hsS, t, htT, rfl⟩ := hcross e (Finset.mem_insert_self ..)
    have hsub' : M' ⊆ M := (Finset.subset_insert ..).trans hsub
    have hs_not : s ∉ matchedFinset M' := fun hs => by
      obtain ⟨e', he', hse'⟩ := mem_matchedFinset.mp hs
      exact hM.2 s(s, t) (hsub (Finset.mem_insert_self ..)) e' (hsub' he')
        (fun h => he (h ▸ he')) s ⟨Sym2.mem_mk_left s t, hse'⟩
    have ht_notS : t ∉ S := Finset.disjoint_right.mp hdisj htT
    have hEq : S ∩ matchedFinset (insert s(s, t) M') = insert s (S ∩ matchedFinset M') := by
      ext v
      simp only [Finset.mem_inter, Finset.mem_insert, mem_matchedFinset_insert]
      grind
    rw [hEq, Finset.card_insert_of_notMem (fun h => hs_not (Finset.mem_inter.mp h).2),
      Finset.card_insert_of_notMem he,
      ih hsub' fun e' he' => hcross e' (Finset.mem_insert_of_mem he')]

private lemma sum_card_unmatched_gallaiD
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsMaxEdgeMatching G M) :
    2 * maxMatchingSize G +
      ∑ K ∈ inducedCompFinsets G (gallaiD G), (K \ matchedFinset M).card = Fintype.card V := by
  have hsum : ∑ K ∈ inducedCompFinsets G (gallaiD G), (K \ matchedFinset M).card =
      ((gallaiD G).filter fun v => v ∉ matchedFinset M).card := by
    simpa only [Finset.sdiff_eq_filter] using
      sum_card_filter_inducedCompFinsets G (gallaiD G) (· ∉ matchedFinset M)
  have hEq : (gallaiD G).filter (· ∉ matchedFinset M) = Finset.univ \ matchedFinset M := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    exact fun hv => (mem_gallaiD_iff G v).mpr ⟨M, hM, hv⟩
  have h2 := matchedFinset_card_eq_two_mul hM.1
  rw [hM.2] at h2
  rw [hsum, hEq]
  finset_card [matchedFinset M]

private lemma exists_partner_of_mem_matchedFinset
    {G : SimpleGraph V} [DecidableRel G.Adj] {M : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) {v : V} (hv : v ∈ matchedFinset M) :
    ∃ w : V, s(v, w) ∈ M ∧ G.Adj v w := by
  obtain ⟨e, heM, hve⟩ := mem_matchedFinset.mp hv
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : G.Adj x y := SimpleGraph.mem_edgeFinset.mp (hM.1 heM)
    rcases Sym2.mem_iff.mp hve with rfl | rfl
    · exact ⟨y, heM, hxy⟩
    · exact ⟨x, Sym2.eq_swap ▸ heM, hxy.symm⟩

private lemma isEdgeMatching_map_embedding {W₁ W₂ : Type u} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂]
    {H₁ : SimpleGraph W₁} [DecidableRel H₁.Adj]
    {H₂ : SimpleGraph W₂} [DecidableRel H₂.Adj]
    (f : W₁ ↪ W₂) (hf : ∀ x y : W₁, H₁.Adj x y → H₂.Adj (f x) (f y))
    {M₁ : Finset (Sym2 W₁)} (hM₁ : IsEdgeMatching H₁ M₁) :
    let emb : Sym2 W₁ ↪ Sym2 W₂ := ⟨Sym2.map f, Sym2.map.injective f.injective⟩
    IsEdgeMatching H₂ (M₁.map emb) ∧
      ∀ y : W₂, y ∈ matchedFinset (M₁.map emb) ↔ ∃ x ∈ matchedFinset M₁, f x = y := by
  intro emb
  refine ⟨⟨fun e he => ?_, fun e₁ h1 e₂ h2 hne v ⟨hv1, hv2⟩ => ?_⟩, fun y => ?_⟩
  · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
    induction e' using Sym2.ind with
    | _ x y => exact H₂.mem_edgeFinset.mpr (hf x y (H₁.mem_edgeFinset.mp (hM₁.1 he')))
  · obtain ⟨e₁', he₁', rfl⟩ := Finset.mem_map.mp h1
    obtain ⟨e₂', he₂', rfl⟩ := Finset.mem_map.mp h2
    obtain ⟨x₁, hx₁, rfl⟩ := Sym2.mem_map.mp hv1
    obtain ⟨x₂, hx₂, hEq⟩ := Sym2.mem_map.mp hv2
    exact hM₁.2 e₁' he₁' e₂' he₂' (fun h => hne (h ▸ rfl)) x₁ ⟨hx₁, f.injective hEq ▸ hx₂⟩
  · simp only [mem_matchedFinset, Finset.mem_map, exists_exists_and_eq_and]
    constructor
    · rintro ⟨e', he', hye⟩
      obtain ⟨x, hxe', rfl⟩ := Sym2.mem_map.mp hye
      exact ⟨x, ⟨e', he', hxe'⟩, rfl⟩
    · rintro ⟨x, ⟨e', he', hxe'⟩, rfl⟩
      exact ⟨e', he', Sym2.mem_map.mpr ⟨x, hxe', rfl⟩⟩

private lemma isEdgeMatching_pullback {W₁ W₂ : Type u} [Fintype W₁] [Fintype W₂]
    {H₁ : SimpleGraph W₁} [DecidableRel H₁.Adj]
    {H₂ : SimpleGraph W₂} [DecidableRel H₂.Adj]
    (f : W₁ ↪ W₂) (hf : ∀ x y : W₁, H₁.Adj x y ↔ H₂.Adj (f x) (f y))
    {M₂ : Finset (Sym2 W₂)} (hM₂ : IsEdgeMatching H₂ M₂)
    (hrange : ∀ e ∈ M₂, ∀ w ∈ e, ∃ x : W₁, f x = w) :
    let emb : Sym2 W₁ ↪ Sym2 W₂ := ⟨Sym2.map f, Sym2.map.injective f.injective⟩
    ∃ M₁ : Finset (Sym2 W₁), IsEdgeMatching H₁ M₁ ∧ M₁.map emb = M₂ := by
  classical
  intro emb
  refine ⟨Finset.univ.filter fun e => emb e ∈ M₂, ⟨fun e he => ?_,
    fun e₁ h1 e₂ h2 hne x ⟨hx1, hx2⟩ => hM₂.2 _ (Finset.mem_filter.mp h1).2 _
      (Finset.mem_filter.mp h2).2 (fun h => hne (emb.injective h)) (f x)
      ⟨Sym2.mem_map.mpr ⟨x, hx1, rfl⟩, Sym2.mem_map.mpr ⟨x, hx2, rfl⟩⟩⟩, ?_⟩
  · induction e using Sym2.ind with
    | _ x y =>
      exact H₁.mem_edgeFinset.mpr
        ((hf x y).mpr (H₂.mem_edgeFinset.mp (hM₂.1 (Finset.mem_filter.mp he).2)))
  · ext e
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨fun ⟨_, he', h⟩ => h ▸ he', fun heM => ?_⟩
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨x, rfl⟩ := hrange _ heM u (Sym2.mem_mk_left u v)
      obtain ⟨y, rfl⟩ := hrange _ heM v (Sym2.mem_mk_right (f x) v)
      exact ⟨s(x, y), heM, rfl⟩

private lemma card_subtype_erase_univ {W : Type u} [Fintype W] [DecidableEq W] (u : W)
    [Fintype ↥((Finset.univ.erase u : Finset W) : Set W)] :
    Fintype.card ↥((Finset.univ.erase u : Finset W) : Set W) = Fintype.card W - 1 := by
  rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe), Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

private lemma image_val_eq_of_iff {W : Type u} [Fintype W] [DecidableEq W] {a : W}
    {S' : Finset {v : W // v ∈ (Finset.univ.erase a : Finset W)}} {S : Finset W}
    (ha : a ∉ S) (hiff : ∀ x, x ∈ S' ↔ x.val ∈ S) : S'.image Subtype.val = S := by
  ext v
  simp only [Finset.mem_image, Subtype.exists, Finset.mem_erase, Finset.mem_univ, and_true, hiff]
  exact ⟨fun ⟨_, _, hv, h⟩ => h ▸ hv, fun hv => ⟨v, fun h => ha (h ▸ hv), hv, rfl⟩⟩

/-- Flipping an edge matching `M₁` against a maximum matching `M₂` along a component `Q` of their
symmetric difference that contains a vertex `y` matched only in `M₁` preserves `|M₁|` and leaves
exactly one vertex in `matchedOnlyIn M₂ M₁ Q`. -/
private lemma symmDiff_flip_balanced_of_mem_only₁
    {G : SimpleGraph V} [DecidableRel G.Adj] {M₁ M₂ : Finset (Sym2 V)}
    (hM₁ : IsEdgeMatching G M₁) (hM₂ : IsMaxEdgeMatching G M₂)
    [DecidableRel (symmDiffGraph M₁ M₂).Adj]
    {Q : Finset V} (hQ : Q ∈ inducedCompFinsets (symmDiffGraph M₁ M₂) Finset.univ)
    {y : V} (hyQ : y ∈ Q) (hy1 : y ∈ matchedFinset M₁) (hy2 : y ∉ matchedFinset M₂) :
    let M₁' := symmDiff M₁ (edgesWithin (symmDiff M₁ M₂) Q)
    IsEdgeMatching G M₁' ∧ M₁'.card = M₁.card ∧ (matchedOnlyIn M₂ M₁ Q).card = 1 ∧
      ∀ v : V, v ∈ matchedFinset M₁' ↔
        if v ∈ Q then v ∈ matchedFinset M₂ else v ∈ matchedFinset M₁ := by
  have ⟨hM₁', hM₂', hmem₁, _, hc₁, hc₂, hdiff⟩ := symmDiff_component_flip G hM₁ hM₂.1 hQ
  have hD1_ge : 1 ≤ (matchedOnlyIn M₁ M₂ Q).card :=
    Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hyQ, hy1, hy2⟩⟩
  have := matching_card_le_max G hM₂'
  have := hM₂.2
  exact ⟨hM₁', by omega, by omega, hmem₁⟩

/-- No maximum edge matching can miss two distinct vertices of the same component `K` of
`G[gallaiD G]`, proved by structural induction on a walk inside `G[K]`. -/
private lemma gallaiD_comp_miss_le_one
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {K : Finset V} (hK : K ∈ inducedCompFinsets G (gallaiD G))
    {M : Finset (Sym2 V)} (hM : IsMaxEdgeMatching G M)
    {x z : V} (hx : x ∈ K) (hz : z ∈ K)
    (hxM : x ∉ matchedFinset M) (hzM : z ∉ matchedFinset M) :
    x = z := by
  classical
  have hKprops := mem_inducedCompFinsets_props G (gallaiD G) hK
  obtain ⟨p⟩ := hKprops.connected.preconnected ⟨x, hx⟩ ⟨z, hz⟩
  suffices ∀ {a b : ↥(K : Set V)} (q : (G.induce (K : Set V)).Walk a b),
      ∀ M : Finset (Sym2 V), IsMaxEdgeMatching G M →
        a.val ∉ matchedFinset M → b.val ∉ matchedFinset M → a = b from
    congrArg Subtype.val (this p M hM hxM hzM)
  intro a b q
  induction q with
  | nil => intros; rfl
  | @cons x y z hxy q ih =>
    intro M hM hxM hzM
    by_contra hxz
    have hyM : y.val ∈ matchedFinset M := by_contra fun hyNot => by
      have ⟨hins, hcard⟩ := isEdgeMatching_insert hM.1 hxy hxM hyNot
      have := matching_card_le_max G hins
      have := hM.2
      omega
    obtain ⟨N, hN, hyN⟩ := (mem_gallaiD_iff G y.val).mp (hKprops.subset y.property)
    obtain ⟨Q, hQ, hyQ⟩ :=
      exists_unique_comp_of_mem (symmDiffGraph M N) Finset.univ (Finset.mem_univ y.val)
    have ⟨hM'm, hM'c, hD2c, hcov⟩ := symmDiff_flip_balanced_of_mem_only₁ hM.1 hN hQ hyQ hyM hyN
    set M' := symmDiff M (edgesWithin (symmDiff M N) Q)
    have hM'_max : IsMaxEdgeMatching G M' := ⟨hM'm, hM'c.trans hM.2⟩
    obtain ⟨t, htD2⟩ := Finset.card_pos.mp (by omega : 0 < (matchedOnlyIn N M Q).card)
    have hmiss_M' (v : V) (hvM : v ∉ matchedFinset M) (hvt : v ≠ t) : v ∉ matchedFinset M' := by
      rw [hcov v]
      split_ifs with hvQ
      · exact fun hvN => hvt (Finset.card_le_one.mp hD2c.le v
          (Finset.mem_filter.mpr ⟨hvQ, hvN, hvM⟩) t htD2)
      · exact hvM
    have hy_miss_M' : y.val ∉ matchedFinset M' := by
      simpa only [hcov, hyQ, ↓reduceIte] using hyN
    by_cases htz : t = z.val
    · have ⟨hins, hcard⟩ := isEdgeMatching_insert hM'_max.1 hxy
        (hmiss_M' x.val hxM (fun h => hxz (Subtype.ext (h.trans htz)))) hy_miss_M'
      have := matching_card_le_max G hins
      have := hM'_max.2
      omega
    · exact hzM (ih M' hM'_max hy_miss_M' (hmiss_M' z.val hzM (Ne.symm htz)) ▸ hyM)

/-- Vertex-count balance inside a component `K` of `G[gallaiD G]` for any edge matching `M`:
twice the internal edges plus `A`–`K` edges plus unmatched vertices of `K` equals `K.card`. -/
private lemma gallaiD_comp_matching_balance
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M)
    {K : Finset V} (hK : K ∈ inducedCompFinsets G (gallaiD G)) :
    2 * (edgesWithin M K).card + (crossEdges M (gallaiA G) K).card +
      (K \ matchedFinset M).card = K.card := by
  classical
  have hKprops := mem_inducedCompFinsets_props G (gallaiD G) hK
  have hdisjDA := (gallai_partition_props G).disjoint_DA
  have hK_part : K = matchedFinset (edgesWithin M K) ∪
      (K ∩ matchedFinset (crossEdges M (gallaiA G) K)) ∪ (K \ matchedFinset M) := by
    ext v
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    refine ⟨fun hvK => ?_, fun
      | Or.inl (Or.inl h) =>
        let ⟨_, he, hve⟩ := mem_matchedFinset.mp h
        (Finset.mem_filter.mp he).2 v hve
      | Or.inl (Or.inr ⟨hvK, _⟩) | Or.inr ⟨hvK, _⟩ => hvK⟩
    by_cases hvM : v ∈ matchedFinset M
    · obtain ⟨w, hvwM, hvw⟩ := exists_partner_of_mem_matchedFinset hM hvM
      by_cases hwD : w ∈ gallaiD G
      · exact Or.inl (Or.inl (mem_matchedFinset.mpr ⟨s(v, w), Finset.mem_filter.mpr
          ⟨hvwM, fun z hz => (Sym2.mem_iff.mp hz).elim (· ▸ hvK)
            (· ▸ hKprops.closed v hvK w hwD hvw)⟩, Sym2.mem_mk_left v w⟩))
      · exact Or.inl (Or.inr ⟨hvK, mem_matchedFinset.mpr ⟨s(v, w), Finset.mem_filter.mpr
          ⟨hvwM, w, Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ w, hwD⟩,
            v, hKprops.subset hvK, hvw.symm⟩, v, hvK, Sym2.eq_swap⟩, Sym2.mem_mk_left v w⟩⟩)
    · exact Or.inr ⟨hvK, hvM⟩
  have hd1 : Disjoint (matchedFinset (edgesWithin M K))
      (K ∩ matchedFinset (crossEdges M (gallaiA G) K)) :=
    Disjoint.mono_right Finset.inter_subset_right
      (disjoint_matchedFinset_of_disjoint hM (Finset.filter_subset ..) (Finset.filter_subset ..)
        (Finset.disjoint_left.mpr fun _ h1 h2 => by
          obtain ⟨a, haA, d, _, rfl⟩ := (Finset.mem_filter.mp h2).2
          exact Finset.disjoint_left.mp hdisjDA
            (hKprops.subset ((Finset.mem_filter.mp h1).2 a (Sym2.mem_mk_left a d))) haA))
  have hd2 : Disjoint (matchedFinset (edgesWithin M K) ∪
      (K ∩ matchedFinset (crossEdges M (gallaiA G) K))) (K \ matchedFinset M) :=
    Disjoint.mono_left (Finset.union_subset (matchedFinset_mono (Finset.filter_subset ..))
      (Finset.inter_subset_right.trans (matchedFinset_mono (Finset.filter_subset ..))))
      disjoint_sdiff_self_right
  have hKAK_card : (K ∩ matchedFinset (crossEdges M (gallaiA G) K)).card =
      (crossEdges M (gallaiA G) K).card :=
    card_inter_matchedFinset_of_cross hM (Finset.filter_subset ..)
      (Disjoint.mono_left hKprops.subset hdisjDA) fun _ he => by
        obtain ⟨a, haA, d, hdK, he_eq⟩ := (Finset.mem_filter.mp he).2
        exact ⟨d, hdK, a, haA, he_eq.trans Sym2.eq_swap⟩
  rw [← matchedFinset_card_eq_two_mul (edgeMatching_subset hM (Finset.filter_subset ..)),
    ← hKAK_card, ← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
    ← hK_part]

private abbrev EGCore {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  (∀ K ∈ inducedCompFinsets H (gallaiD H),
    (letI : DecidableRel (H.induce (K : Set W)).Adj :=
      fun a b => inferInstanceAs (Decidable (H.Adj a.val b.val))
     IsFactorCritical (H.induce (K : Set W))) ∧ Odd K.card) ∧
  (2 * maxMatchingSize H + (inducedCompFinsets H (gallaiD H)).card =
    Fintype.card W + (gallaiA H).card)

/-- Base case of Edmonds–Gallai when `gallaiA G = ∅`: every component of `G[D]` is factor-critical
and odd, and `2 * ν(G) + |comp(D)| = |V|`. -/
private lemma edmonds_gallai_base
    (G : SimpleGraph V) [DecidableRel G.Adj] (hA : gallaiA G = ∅) : EGCore G := by
  classical
  have hmiss_le_one {M : Finset (Sym2 V)} (hM : IsMaxEdgeMatching G M)
      {K : Finset V} (hK : K ∈ inducedCompFinsets G (gallaiD G)) :
      (K \ matchedFinset M).card ≤ 1 := Finset.card_le_one.mpr fun x hx z hz =>
    gallaiD_comp_miss_le_one hK hM (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hz).1
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hz).2
  have hbal0 {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M)
      {K : Finset V} (hK : K ∈ inducedCompFinsets G (gallaiD G)) :
      2 * (edgesWithin M K).card + (K \ matchedFinset M).card = K.card := by
    simpa only [crossEdges, hA, Finset.notMem_empty, false_and, exists_false, Finset.filter_false,
      Finset.card_empty, Nat.add_zero] using gallaiD_comp_matching_balance G hM hK
  have hFC : ∀ K ∈ inducedCompFinsets G (gallaiD G),
      (letI : DecidableRel (G.induce (K : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
       IsFactorCritical (G.induce (K : Set V))) ∧ Odd K.card := by
    intro K hK
    have hKprops := mem_inducedCompFinsets_props G (gallaiD G) hK
    have hcardK : Fintype.card ↥(K : Set V) = K.card := by
      rw [Fintype.card_congr (Equiv.subtypeEquivRight fun _ => Finset.mem_coe), Fintype.card_coe]
    have hFC_K : @IsFactorCritical _ _ _ (G.induce (K : Set V))
        (fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))) := by
      refine ⟨⟨⟨hKprops.nonempty.choose, hKprops.nonempty.choose_spec⟩⟩, fun v => ?_⟩
      obtain ⟨M, hM, hvM⟩ := (mem_gallaiD_iff G v.val).mp (hKprops.subset v.property)
      have hMK_m : IsEdgeMatching G (edgesWithin M K) :=
        edgeMatching_subset hM.1 (Finset.filter_subset ..)
      let f : {x : ↥(K : Set V) // x ∈ (Finset.univ.erase v : Finset ↥(K : Set V))} ↪ V :=
        ⟨fun x => x.val.val, fun _ _ h => Subtype.ext (Subtype.ext h)⟩
      let _ : DecidableRel ((G.induce (K : Set V)).induce
          ((Finset.univ.erase v : Finset ↥(K : Set V)) : Set _)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val.val b.val.val))
      obtain ⟨Msub, hMsub, hMsub_eq⟩ := isEdgeMatching_pullback
        (H₁ := (G.induce (K : Set V)).induce
          ((Finset.univ.erase v : Finset ↥(K : Set V)) : Set _))
        f (fun _ _ => Iff.rfl) hMK_m fun e he w hwe => by
          have ⟨heM, hall⟩ := Finset.mem_filter.mp he
          exact ⟨⟨⟨w, hall w hwe⟩, Finset.mem_erase.mpr
            ⟨fun h => hvM (mem_matchedFinset.mpr ⟨e, heM, (congrArg Subtype.val h) ▸ hwe⟩),
              Finset.mem_univ _⟩⟩, rfl⟩
      have := hbal0 hM.1 hK
      have := hmiss_le_one hM hK
      have : 1 ≤ (K \ matchedFinset M).card :=
        Finset.card_pos.mpr ⟨v.val, Finset.mem_sdiff.mpr ⟨v.property, hvM⟩⟩
      refine ⟨Msub, hMsub, Finset.eq_univ_of_card _ ?_⟩
      rw [matchedFinset_card_eq_two_mul hMsub, ← Finset.card_map _, hMsub_eq,
        card_subtype_erase_univ v, hcardK]
      omega
    obtain ⟨M0, hM0⟩ := hFC_K.2 hFC_K.1.some
    have h2 := matchedFinset_card_eq_two_mul hM0.1
    rw [hM0.2, Finset.card_univ, card_subtype_erase_univ hFC_K.1.some, hcardK] at h2
    exact ⟨hFC_K, M0.card, (Nat.sub_add_cancel (Finset.card_pos.mpr hKprops.nonempty)).symm.trans
      (congrArg (· + 1) h2)⟩
  refine ⟨hFC, ?_⟩
  obtain ⟨M, hM⟩ := exists_isMaxEdgeMatching G
  have hmiss_each (K : Finset V) (hK : K ∈ inducedCompFinsets G (gallaiD G)) :
      (K \ matchedFinset M).card = 1 := by
    have := hbal0 hM.1 hK
    have := hmiss_le_one hM hK
    obtain ⟨q, hq⟩ := (hFC K hK).2
    omega
  have hsum := sum_card_unmatched_gallaiD G hM
  rw [Finset.sum_congr rfl hmiss_each, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  simpa only [hA, Finset.card_empty, Nat.add_zero] using hsum

/-- **Schrijver's Stability Lemma** (after [Schrijver2003], Vol. A, §24.4b): deleting any vertex
`a ∈ gallaiA G` drops `maxMatchingSize` by `1` and preserves `gallaiD` verbatim. -/
private lemma schrijver_stability
    (G : SimpleGraph V) [DecidableRel G.Adj] {a : V} (ha : a ∈ gallaiA G)
    (G' : SimpleGraph {v : V // v ∈ (Finset.univ.erase a : Finset V)})
    [DecidableRel G'.Adj] (hG' : G' = G.induce ((Finset.univ.erase a : Finset V) : Set V)) :
    maxMatchingSize G' + 1 = maxMatchingSize G ∧
    ∀ x : {v : V // v ∈ (Finset.univ.erase a : Finset V)}, x ∈ gallaiD G' ↔ x.val ∈ gallaiD G := by
  classical
  have hG'_adj : ∀ x y, G'.Adj x y ↔ G.Adj x.val y.val := fun _ _ => hG' ▸ Iff.rfl
  have hanotD : a ∉ gallaiD G := (Finset.mem_sdiff.mp (Finset.mem_filter.mp ha).1).2
  obtain ⟨d0, hd0D, had0⟩ := (Finset.mem_filter.mp ha).2
  let subEmb : {v : V // v ∈ (Finset.univ.erase a : Finset V)} ↪ V :=
    ⟨Subtype.val, Subtype.val_injective⟩
  let embEdge : Sym2 _ ↪ Sym2 V := ⟨Sym2.map subEmb, Sym2.map.injective subEmb.injective⟩
  have hlift_M {M'} (hM' : IsEdgeMatching G' M') :
      IsEdgeMatching G (M'.map embEdge) ∧ a ∉ matchedFinset (M'.map embEdge) ∧
      ∀ x, x.val ∈ matchedFinset (M'.map embEdge) ↔ x ∈ matchedFinset M' := by
    have ⟨hMl, hcov⟩ := isEdgeMatching_map_embedding subEmb (fun x y h => (hG'_adj x y).mp h) hM'
    exact ⟨hMl, fun h => ((hcov a).mp h).elim fun y hy => (Finset.mem_erase.mp y.property).1 hy.2,
      fun x => (hcov x.val).trans ⟨fun ⟨_, hy, h⟩ => Subtype.ext h ▸ hy, fun h => ⟨x, h, rfl⟩⟩⟩
  have hrestrict_max {M} (hM : IsMaxEdgeMatching G M) :
      ∃ M', IsEdgeMatching G' M' ∧ M'.card + 1 = maxMatchingSize G ∧ M'.map embEdge ⊆ M := by
    obtain ⟨ea, heaM, haea⟩ := mem_matchedFinset.mp (by_contra fun h =>
      hanotD ((mem_gallaiD_iff G a).mpr ⟨M, hM, h⟩))
    have ha_not : a ∉ matchedFinset (M.erase ea) := fun h =>
      let ⟨e', he', hae'⟩ := mem_matchedFinset.mp h
      hM.1.2 e' (Finset.mem_erase.mp he').2 ea heaM (Finset.mem_erase.mp he').1 a ⟨hae', haea⟩
    obtain ⟨M', hM', hM'eq⟩ := isEdgeMatching_pullback subEmb hG'_adj
      (edgeMatching_subset hM.1 (Finset.erase_subset ..)) fun e he w hwe =>
        ⟨⟨w, Finset.mem_erase.mpr
          ⟨fun h => ha_not (mem_matchedFinset.mpr ⟨e, he, h ▸ hwe⟩), Finset.mem_univ _⟩⟩, rfl⟩
    exact ⟨M', hM', by rw [← Finset.card_map embEdge, hM'eq, Finset.card_erase_add_one heaM, hM.2],
      hM'eq.symm ▸ Finset.erase_subset ..⟩
  have hnu : maxMatchingSize G' + 1 = maxMatchingSize G := by
    obtain ⟨M', hM'⟩ := exists_isMaxEdgeMatching G'
    have ⟨hMl, haMl, _⟩ := hlift_M hM'.1
    have hle := hM'.2 ▸ (Finset.card_map embEdge).symm ▸ matching_card_le_max G hMl
    have hne : maxMatchingSize G' ≠ maxMatchingSize G := fun heq =>
      hanotD ((mem_gallaiD_iff G a).mpr ⟨M'.map embEdge,
        ⟨hMl, (Finset.card_map _).trans (hM'.2.trans heq)⟩, haMl⟩)
    obtain ⟨M0', hM0', hcard, _⟩ := hrestrict_max (exists_isMaxEdgeMatching G).choose_spec
    have := matching_card_le_max G' hM0'
    omega
  refine ⟨hnu, fun x => ⟨fun hxD' => ?_, fun hxD => ?_⟩⟩
  · by_cases hxd : x.val = d0
    · exact hxd ▸ hd0D
    obtain ⟨M1', hM1', hxM1'⟩ := (mem_gallaiD_iff G' x).mp hxD'
    have ⟨hM1, haM1, hcov1⟩ := hlift_M hM1'.1
    set M1 := M1'.map embEdge
    have hM1_c : M1.card + 1 = maxMatchingSize G :=
      ((Finset.card_map embEdge).trans hM1'.2).symm ▸ hnu
    have hxM1 : x.val ∉ matchedFinset M1 := mt (hcov1 x).mp hxM1'
    obtain ⟨M2, hM2, hd0M2⟩ := (mem_gallaiD_iff G d0).mp hd0D
    let H := symmDiffGraph M1 M2
    obtain ⟨P, hP, hPlt⟩ : ∃ P ∈ inducedCompFinsets H Finset.univ,
        (matchedOnlyIn M1 M2 P).card < (matchedOnlyIn M2 M1 P).card := by
      by_contra hnone
      push Not at hnone
      have hle := Finset.sum_le_sum hnone
      dsimp only [matchedOnlyIn] at hle
      rw [sum_card_filter_inducedCompFinsets, sum_card_filter_inducedCompFinsets] at hle
      simp only [Finset.filter_and, Finset.filter_mem_eq_inter, Finset.univ_inter,
        ← Finset.sdiff_eq_filter] at hle
      have := matchedFinset_card_eq_two_mul hM1
      have := matchedFinset_card_eq_two_mul hM2.1
      have := hM2.2
      finset_card [matchedFinset M1, matchedFinset M2]
    have ⟨hPm, _, hPmem, _, hPc1, _, hPdiff⟩ := symmDiff_component_flip G hM1 hM2.1 hP
    have hPmax : IsMaxEdgeMatching G (symmDiff M1 (edgesWithin (symmDiff M1 M2) P)) :=
      ⟨hPm, by omega⟩
    have hD1P : matchedOnlyIn M1 M2 P = ∅ := Finset.card_eq_zero.mp (by omega)
    have haP : a ∈ P := by_contra fun ha_notP =>
      hanotD ((mem_gallaiD_iff G a).mpr ⟨_, hPmax,
        by simpa only [hPmem, ha_notP, ↓reduceIte] using haM1⟩)
    by_cases hxP : x.val ∈ P
    · obtain ⟨M0, hM0, hM0c, ha0, hd0, hx0⟩ : ∃ M0, IsEdgeMatching G M0 ∧
          M0.card + 1 = maxMatchingSize G ∧
          a ∉ matchedFinset M0 ∧ d0 ∉ matchedFinset M0 ∧ x.val ∉ matchedFinset M0 := by
        by_cases hd0M1 : d0 ∈ matchedFinset M1
        · obtain ⟨Q, hQ, hd0Q⟩ := exists_unique_comp_of_mem H Finset.univ (Finset.mem_univ d0)
          have hdisj := inducedCompFinsets_pairwiseDisjoint H Finset.univ Q hQ P hP fun heq =>
            Finset.notMem_empty d0 (hD1P ▸ Finset.mem_filter.mpr ⟨heq ▸ hd0Q, hd0M1, hd0M2⟩)
          have ⟨hM0, hM0c, _, hcov0⟩ :=
            symmDiff_flip_balanced_of_mem_only₁ hM1 hM2 hQ hd0Q hd0M1 hd0M2
          exact ⟨_, hM0, hM0c.symm ▸ hM1_c,
            by simpa only [hcov0, Finset.disjoint_right.mp hdisj haP, ↓reduceIte] using haM1,
            by simpa only [hcov0, hd0Q, ↓reduceIte] using hd0M2,
            by simpa only [hcov0, Finset.disjoint_right.mp hdisj hxP, ↓reduceIte] using hxM1⟩
        · exact ⟨M1, hM1, hM1_c, haM1, hd0M1, hxM1⟩
      have ⟨hins, hcard⟩ := isEdgeMatching_insert hM0 had0 ha0 hd0
      exact (mem_gallaiD_iff G x.val).mpr ⟨insert s(a, d0) M0, ⟨hins, by omega⟩, by
        simp only [mem_matchedFinset_insert, not_or]
        exact ⟨(Finset.mem_erase.mp x.property).1, hxd, hx0⟩⟩
    · exact (mem_gallaiD_iff G x.val).mpr ⟨_, hPmax,
        by simpa only [hPmem, hxP, ↓reduceIte] using hxM1⟩
  · obtain ⟨M, hM, hxM⟩ := (mem_gallaiD_iff G x.val).mp hxD
    obtain ⟨M', hM', hcard, hsub⟩ := hrestrict_max hM
    exact (mem_gallaiD_iff G' x).mpr ⟨M', ⟨hM', by omega⟩,
      fun hxM' => hxM (matchedFinset_mono hsub (((hlift_M hM').2.2 x).mpr hxM'))⟩

private lemma isFactorCritical_of_iso {W₁ W₂ : Type u} [Fintype W₁] [DecidableEq W₁]
    [Fintype W₂] [DecidableEq W₂]
    {H₁ : SimpleGraph W₁} [DecidableRel H₁.Adj]
    {H₂ : SimpleGraph W₂} [DecidableRel H₂.Adj]
    (e : W₁ ≃ W₂) (hadj : ∀ x y : W₁, H₁.Adj x y ↔ H₂.Adj (e x) (e y))
    (hFC : IsFactorCritical H₁) : IsFactorCritical H₂ := by
  refine ⟨⟨e hFC.1.some⟩, fun v => ?_⟩
  let u := e.symm v
  obtain ⟨M₁, hM₁⟩ := hFC.2 u
  let liftU : {x : W₁ // x ∈ (Finset.univ.erase u : Finset W₁)} ↪
      {y : W₂ // y ∈ (Finset.univ.erase v : Finset W₂)} :=
    ⟨fun x => ⟨e x.val, Finset.mem_erase.mpr ⟨fun h => (Finset.mem_erase.mp x.property).1
      (e.injective (h.trans (e.apply_symm_apply v).symm)), Finset.mem_univ _⟩⟩,
      fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h))⟩
  let emb : Sym2 _ ↪ Sym2 _ := ⟨Sym2.map liftU, Sym2.map.injective liftU.injective⟩
  let _ : DecidableRel (H₁.induce ((Finset.univ.erase u : Finset W₁) : Set W₁)).Adj :=
    fun a b => inferInstanceAs (Decidable (H₁.Adj a.val b.val))
  let _ : DecidableRel (H₂.induce ((Finset.univ.erase v : Finset W₂) : Set W₂)).Adj :=
    fun a b => inferInstanceAs (Decidable (H₂.Adj a.val b.val))
  have hM₂_valid : IsEdgeMatching (H₂.induce ((Finset.univ.erase v : Finset W₂) : Set W₂))
      (M₁.map emb) :=
    (isEdgeMatching_map_embedding liftU (fun x y h => (hadj x.val y.val).mp h) hM₁.1).1
  refine ⟨M₁.map emb, hM₂_valid, Finset.eq_univ_of_card _ ?_⟩
  have hcardM := matchedFinset_card_eq_two_mul hM₁.1
  rw [hM₁.2, Finset.card_univ, card_subtype_erase_univ u] at hcardM
  rw [matchedFinset_card_eq_two_mul hM₂_valid, Finset.card_map, ← hcardM,
    card_subtype_erase_univ v, Fintype.card_congr e]

private lemma edmonds_gallai_ind_step {W : Type u} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] {a : W} (haA : a ∈ gallaiA H)
    (hIH : ∀ {W' : Type u} [Fintype W'] [DecidableEq W']
      (G' : SimpleGraph W') [DecidableRel G'.Adj],
      (gallaiA G').card + 1 = (gallaiA H).card → EGCore G') :
    EGCore H := by
  let dH' : DecidableRel (H.induce ((Finset.univ.erase a : Finset W) : Set W)).Adj :=
    fun x y => inferInstanceAs (Decidable (H.Adj x.val y.val))
  clear_value dH'
  generalize hH' : H.induce ((Finset.univ.erase a : Finset W) : Set W) = H' at dH'
  have hH'_adj : ∀ x y, H'.Adj x y ↔ H.Adj x.val y.val := fun _ _ => hH' ▸ Iff.rfl
  have ⟨hnu, hD_iff⟩ := schrijver_stability H haA H' hH'.symm
  have hanotD : a ∉ gallaiD H := (Finset.mem_sdiff.mp (Finset.mem_filter.mp haA).1).2
  have hD_eq : (gallaiD H').image Subtype.val = gallaiD H := image_val_eq_of_iff hanotD hD_iff
  have hA_eq : (gallaiA H').image Subtype.val = (gallaiA H).erase a := by
    refine image_val_eq_of_iff (Finset.notMem_erase a _) fun x => ?_
    simp only [gallaiA, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_erase, hD_iff, hH'_adj]
    refine ⟨fun ⟨hx, d, hd, hadj⟩ => ⟨(Finset.mem_erase.mp x.property).1, hx, d.val, hd, hadj⟩,
      fun ⟨_, hx, d, hd, hadj⟩ =>
        ⟨hx, ⟨d, Finset.mem_erase.mpr ⟨fun h => hanotD (h ▸ hd), Finset.mem_univ _⟩⟩, hd, hadj⟩⟩
  have hA'_card : (gallaiA H').card + 1 = (gallaiA H).card := by
    rw [← Finset.card_image_of_injective _ Subtype.val_injective, hA_eq,
      Finset.card_erase_add_one haA]
  have ⟨hFC', hTB'⟩ := hIH H' hA'_card
  have hiter : ∀ k (A : Finset {v : W // v ∈ (Finset.univ.erase a : Finset W)}),
      (iterInducedNbh H' (gallaiD H') k A).image Subtype.val =
        iterInducedNbh H (gallaiD H) k (A.image Subtype.val) := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro A
      rw [iterInducedNbh, iterInducedNbh, ih]
      congr 1
      ext w
      simp only [Finset.mem_image, Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter,
        ← hD_eq, hH'_adj]
      refine ⟨fun ⟨z, hz, hw⟩ => hz.elim (fun hz => Or.inl ⟨z, hz, hw⟩) fun ⟨u, hu, hzD', hadj⟩ =>
          Or.inr ⟨u.val, ⟨u, hu, rfl⟩, ⟨z, hzD', hw⟩, hw ▸ hadj⟩,
        fun h => h.elim (fun ⟨z, hz, hw⟩ => ⟨z, Or.inl hz, hw⟩) fun ⟨_, ⟨u, hu, rfl⟩, ⟨z, hzD', hw⟩,
          hadj⟩ => ⟨z, Or.inr ⟨u, hu, hzD', hw.symm ▸ hadj⟩, hw⟩⟩
  have hD_card : (gallaiD H').card = (gallaiD H).card := by
    rw [← hD_eq, Finset.card_image_of_injective _ Subtype.val_injective]
  have hcomp_eq : (inducedCompFinsets H' (gallaiD H')).image (Finset.image Subtype.val) =
      inducedCompFinsets H (gallaiD H) := by
    rw [inducedCompFinsets, inducedCompFinsets, Finset.image_image]
    conv_rhs =>
      arg 2
      rw [← hD_eq]
    rw [Finset.image_image, hD_card]
    exact Finset.image_congr fun x _ => by
      simpa only [Function.comp_apply, Finset.image_singleton] using hiter (gallaiD H).card {x}
  refine ⟨fun K hK => ?_, ?_⟩
  · rw [← hcomp_eq, Finset.mem_image] at hK
    obtain ⟨K', hK', hKeq⟩ := hK
    have ⟨hFC_K', hOdd_K'⟩ := hFC' K' hK'
    let eK : ↥(K' : Set _) ≃ ↥(K : Set W) :=
      Equiv.ofBijective
        (fun z => ⟨z.val.val, Finset.mem_coe.mpr (hKeq ▸ Finset.mem_image_of_mem _ z.property)⟩)
        ⟨fun _ _ h => Subtype.ext (Subtype.ext (Subtype.mk.inj h)), fun u => by
          have hu : u.val ∈ K'.image Subtype.val := hKeq.symm ▸ Finset.mem_coe.mp u.property
          obtain ⟨z, hz, heq⟩ := Finset.mem_image.mp hu
          exact ⟨⟨z, hz⟩, Subtype.ext heq⟩⟩
    exact ⟨@isFactorCritical_of_iso _ _ _ _ _ _
        (H'.induce (K' : Set _))
        (fun a b => inferInstanceAs (Decidable (H'.Adj a.val b.val)))
        (H.induce (K : Set W))
        (fun a b => inferInstanceAs (Decidable (H.Adj a.val b.val)))
        eK (fun x y => by simpa [eK] using hH'_adj x.val y.val) hFC_K',
      (hKeq ▸ Finset.card_image_of_injective K' Subtype.val_injective).symm ▸ hOdd_K'⟩
  · have hcomp_card : (inducedCompFinsets H (gallaiD H)).card =
        (inducedCompFinsets H' (gallaiD H')).card :=
      hcomp_eq ▸ Finset.card_image_of_injective _ fun s t hEq => Finset.ext fun x => by
        simpa only [Finset.mem_image, Subtype.val_injective.eq_iff, exists_eq_right] using
          iff_of_eq (congrArg (x.val ∈ ·) hEq)
    rw [card_subtype_erase_univ a, ← hcomp_card] at hTB'
    have : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr ⟨a⟩
    omega

/-- Counting endpoints in `gallaiA G` bounds matching edges incident to `gallaiA G`:
`|M_AD| + 2 * |M_AA| + |M_AC| ≤ |gallaiA G|`. -/
private lemma gallaiA_matching_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    (crossEdges M (gallaiA G) (gallaiD G)).card +
      2 * (crossEdges M (gallaiA G) (gallaiA G)).card +
      (crossEdges M (gallaiA G) (gallaiC G)).card ≤ (gallaiA G).card := by
  classical
  have hpart := gallai_partition_props G
  have hA_disj {T₁ T₂ : Finset V} (h1 : Disjoint T₁ (gallaiA G)) (h2 : Disjoint T₁ T₂) :
      Disjoint (gallaiA G ∩ matchedFinset (crossEdges M (gallaiA G) T₁))
        (gallaiA G ∩ matchedFinset (crossEdges M (gallaiA G) T₂)) :=
    Disjoint.mono Finset.inter_subset_right Finset.inter_subset_right
      (disjoint_matchedFinset_of_disjoint hM (Finset.filter_subset ..) (Finset.filter_subset ..)
        (disjoint_filter_cross h1 h2))
  have hd1 := hA_disj hpart.disjoint_DA hpart.disjoint_DA
  have hd2 := hA_disj hpart.disjoint_DA hpart.disjoint_DC
  have hd3 := (hA_disj hpart.disjoint_AC.symm hpart.disjoint_AC.symm).symm
  have hAAD : (gallaiA G ∩ matchedFinset (crossEdges M (gallaiA G) (gallaiD G))).card =
      (crossEdges M (gallaiA G) (gallaiD G)).card :=
    card_inter_matchedFinset_of_cross hM (Finset.filter_subset ..) hpart.disjoint_DA.symm
      fun _ he => (Finset.mem_filter.mp he).2
  have hAAA : (gallaiA G ∩ matchedFinset (crossEdges M (gallaiA G) (gallaiA G))).card =
      2 * (crossEdges M (gallaiA G) (gallaiA G)).card := by
    have hsub : matchedFinset (crossEdges M (gallaiA G) (gallaiA G)) ⊆ gallaiA G := fun v hv => by
      obtain ⟨_, he, hve⟩ := mem_matchedFinset.mp hv
      obtain ⟨_, ha₁, _, ha₂, rfl⟩ := (Finset.mem_filter.mp he).2
      rcases Sym2.mem_iff.mp hve with rfl | rfl <;> assumption
    rw [Finset.inter_eq_right.mpr hsub,
      matchedFinset_card_eq_two_mul (edgeMatching_subset hM (Finset.filter_subset ..))]
  have hAAC : (gallaiA G ∩ matchedFinset (crossEdges M (gallaiA G) (gallaiC G))).card =
      (crossEdges M (gallaiA G) (gallaiC G)).card :=
    card_inter_matchedFinset_of_cross hM (Finset.filter_subset ..) hpart.disjoint_AC
      fun _ he => (Finset.mem_filter.mp he).2
  rw [← hAAD, ← hAAA, ← hAAC]
  finset_card [gallaiA G, matchedFinset (crossEdges M (gallaiA G) (gallaiD G)),
    matchedFinset (crossEdges M (gallaiA G) (gallaiA G)),
    matchedFinset (crossEdges M (gallaiA G) (gallaiC G))]

/-- **Edmonds–Gallai structure theorem** (Gallai 1963/1964; Edmonds 1965; exact locators not
verified offline): characterizes the canonical `(gallaiD G, gallaiA G, gallaiC G)` partition,
factor-critical odd components of `G[D]`, the exact structure of every maximum matching, and the
Tutte–Berge barrier identity `2 * ν(G) + |comp(D)| = |V| + |A|`. -/
theorem edmonds_gallai_decomposition (G : SimpleGraph V) [DecidableRel G.Adj] :
    (Disjoint (gallaiD G) (gallaiA G) ∧ Disjoint (gallaiD G) (gallaiC G) ∧
      Disjoint (gallaiA G) (gallaiC G) ∧ gallaiD G ∪ gallaiA G ∪ gallaiC G = Finset.univ ∧
      ∀ d ∈ gallaiD G, ∀ c ∈ gallaiC G, ¬ G.Adj d c) ∧
    (∀ K ∈ inducedCompFinsets G (gallaiD G),
      (letI : DecidableRel (G.induce (K : Set V)).Adj :=
        fun a b => inferInstanceAs (Decidable (G.Adj a.val b.val))
       IsFactorCritical (G.induce (K : Set V))) ∧ Odd K.card) ∧
    (∀ M : Finset (Sym2 V), IsMaxEdgeMatching G M →
      (∀ c ∈ gallaiC G, ∃ c' ∈ gallaiC G, s(c, c') ∈ M) ∧
      (∀ a₁ ∈ gallaiA G, ∀ a₂ ∈ gallaiA G, s(a₁, a₂) ∉ M) ∧
      (∀ a ∈ gallaiA G, ∀ c ∈ gallaiC G, s(a, c) ∉ M) ∧
      (∀ a ∈ gallaiA G, ∃ K ∈ inducedCompFinsets G (gallaiD G), ∃ d ∈ K, s(a, d) ∈ M) ∧
      (∀ K ∈ inducedCompFinsets G (gallaiD G),
        (M.filter (fun e => ∃ a ∈ gallaiA G, ∃ d ∈ K, e = s(a, d))).card ≤ 1 ∧
        2 * (M.filter (fun e => ∀ v ∈ e, v ∈ K)).card = K.card - 1)) ∧
    (2 * maxMatchingSize G + (inducedCompFinsets G (gallaiD G)).card =
      Fintype.card V + (gallaiA G).card) := by
  have hAC : ∀ k : ℕ, ∀ {W : Type u} [Fintype W] [DecidableEq W]
      (H : SimpleGraph W) [DecidableRel H.Adj], (gallaiA H).card = k → EGCore H := by
    intro k
    induction k with
    | zero => exact fun H _ hk0 => edmonds_gallai_base H (Finset.card_eq_zero.mp hk0)
    | succ k ih =>
      intro W _ _ H _ hk
      obtain ⟨a, haA⟩ := Finset.card_pos.mp (by omega : 0 < (gallaiA H).card)
      exact edmonds_gallai_ind_step H haA fun G' _ hcard => ih G' (by omega)
  have hpart := gallai_partition_props G
  have ⟨hFC, hTB⟩ := hAC (gallaiA G).card G rfl
  refine ⟨⟨hpart.disjoint_DA, hpart.disjoint_DC, hpart.disjoint_AC, hpart.union_eq_univ,
    hpart.no_edge_DC⟩, hFC, fun M hM => ?_, hTB⟩
  classical
  have hcov_notD (v : V) (hv : v ∉ gallaiD G) : v ∈ matchedFinset M :=
    by_contra fun hnot => hv ((mem_gallaiD_iff G v).mpr ⟨M, hM, hnot⟩)
  have hc_add_u_ge (K : Finset V) (hK : K ∈ inducedCompFinsets G (gallaiD G)) :
      1 ≤ (crossEdges M (gallaiA G) K).card + (K \ matchedFinset M).card := by
    have := gallaiD_comp_matching_balance G hM.1 hK
    obtain ⟨q, hq⟩ := (hFC K hK).2
    omega
  have := sum_card_unmatched_gallaiD G hM
  have hsum_c : ∑ K ∈ inducedCompFinsets G (gallaiD G), (crossEdges M (gallaiA G) K).card =
      (crossEdges M (gallaiA G) (gallaiD G)).card := by
    rw [← Finset.card_biUnion fun K₁ hK₁ K₂ hK₂ hne => disjoint_filter_cross
      (Disjoint.mono_left (mem_inducedCompFinsets_props G (gallaiD G) hK₁).subset hpart.disjoint_DA)
      (inducedCompFinsets_pairwiseDisjoint G (gallaiD G) K₁ hK₁ K₂ hK₂ hne)]
    refine congrArg Finset.card (Finset.ext fun e => ?_)
    simp only [crossEdges, Finset.mem_filter, Finset.mem_biUnion]
    refine ⟨fun ⟨K, hK, heM, a, haA, d, hdK, h⟩ =>
        ⟨heM, a, haA, d, (mem_inducedCompFinsets_props G (gallaiD G) hK).subset hdK, h⟩,
      fun ⟨heM, a, haA, d, hdD, h⟩ =>
        let ⟨K, hK, hdK⟩ := exists_unique_comp_of_mem G (gallaiD G) hdD
        ⟨K, hK, heM, a, haA, d, hdK, h⟩⟩
  have hA_card_bound := gallaiA_matching_bound G hM.1
  have hsum_ge : (inducedCompFinsets G (gallaiD G)).card ≤
      (crossEdges M (gallaiA G) (gallaiD G)).card +
        ∑ K ∈ inducedCompFinsets G (gallaiD G), (K \ matchedFinset M).card := by
    simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_add_distrib, hsum_c] using
      Finset.sum_le_sum (s := inducedCompFinsets G (gallaiD G)) hc_add_u_ge
  have hno_cross {S T : Finset V} (h0 : (crossEdges M S T).card = 0) {u v : V}
      (hu : u ∈ S) (hv : v ∈ T) : s(u, v) ∉ M := fun hm =>
    Finset.eq_empty_iff_forall_notMem.mp (Finset.card_eq_zero.mp h0) s(u, v)
      (Finset.mem_filter.mpr ⟨hm, u, hu, v, hv, rfl⟩)
  have hcu_eq_one : ∀ K ∈ inducedCompFinsets G (gallaiD G),
      (crossEdges M (gallaiA G) K).card + (K \ matchedFinset M).card = 1 := fun K hK =>
    ((Finset.sum_eq_sum_iff_of_le hc_add_u_ge).mp (by
      rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.sum_add_distrib, hsum_c]
      omega) K hK).symm
  have hmem_part (w : V) : w ∈ gallaiD G ∨ w ∈ gallaiA G ∨ w ∈ gallaiC G := by
    simpa [Finset.mem_union, or_assoc] using
      (show w ∈ gallaiD G ∪ gallaiA G ∪ gallaiC G from hpart.union_eq_univ ▸ Finset.mem_univ w)
  refine ⟨fun c hcC => ?_, fun _ ha₁ _ ha₂ => hno_cross (by omega) ha₁ ha₂,
    fun _ ha _ hc => hno_cross (by omega) ha hc, fun a haA => ?_, fun K hK => ?_⟩
  · obtain ⟨w, hcwM, hcw⟩ := exists_partner_of_mem_matchedFinset hM.1
      (hcov_notD c fun h => Finset.disjoint_left.mp hpart.disjoint_DC h hcC)
    rcases hmem_part w with hwD | hwA | hwC
    · exact (hpart.no_edge_DC w hwD c hcC hcw.symm).elim
    · exact (hno_cross (by omega) hwA hcC (Sym2.eq_swap ▸ hcwM)).elim
    · exact ⟨w, hwC, hcwM⟩
  · obtain ⟨w, hawM, _⟩ := exists_partner_of_mem_matchedFinset hM.1
      (hcov_notD a fun h => Finset.disjoint_left.mp hpart.disjoint_DA h haA)
    rcases hmem_part w with hwD | hwA | hwC
    · obtain ⟨K, hK, hwK⟩ := exists_unique_comp_of_mem G (gallaiD G) hwD
      exact ⟨K, hK, w, hwK, hawM⟩
    · exact (hno_cross (by omega) haA hwA hawM).elim
    · exact (hno_cross (by omega) haA hwC hawM).elim
  · have h1 := hcu_eq_one K hK
    have hbal := gallaiD_comp_matching_balance G hM.1 hK
    dsimp only [crossEdges, edgesWithin] at h1 hbal
    exact ⟨by omega, by omega⟩

end EdmondsGallai

end Cslib.Combinatorics.HamiltonianAndGallai
