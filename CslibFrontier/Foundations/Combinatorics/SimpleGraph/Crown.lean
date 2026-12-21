/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Crown.lean`)

public import CslibFrontier.Init
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
import CslibFrontier.Tactic.FinsetCard
import Mathlib.Combinatorics.Hall.Basic

/-!
# Crown decompositions and the linear kernel for vertex cover

A *crown* of a graph `G` [ChorFellowsJuedes2004] [AbuKhzamFellowsLangstonSuters2007]
[CyganEtAl2015, Section 2.3] is a pair `(C, H)` of finite vertex sets such that `C` is
independent, `H` is the neighbourhood of `C`, and `H` matches into `C`
(`Cslib.ForMathlib.SimpleGraph.IsCrown`); the remaining vertices `R = (C ∪ H)ᶜ` have no neighbour
in `C`. The cited definitions require `C` to be nonempty; `Cslib.ForMathlib.SimpleGraph.IsCrown`
allows `C = ∅` (then `H = ∅`) so that crowns compose
(`Cslib.ForMathlib.SimpleGraph.IsCrown.union_map`), and results that need a nonempty crown say so.
A matching of `A` into `B` is recorded by the partner map `m`
(`Cslib.ForMathlib.SimpleGraph.IsMatchingInto`);
`Cslib.ForMathlib.SimpleGraph.IsMatchingInto.exists_isMatching` converts it to a Mathlib
`SimpleGraph.Subgraph.IsMatching`.

*Reduction rule.* Some minimum vertex cover contains `H` and avoids `C`, so
`τ(G) = τ(G[R]) + |H|` (`Cslib.ForMathlib.SimpleGraph.IsCrown.vertexCoverNum_eq`): `G` has a vertex
cover of at most `k` vertices exactly when `|H| ≤ k` and `G[R]` has one of at most `k - |H|`
vertices (`Cslib.ForMathlib.SimpleGraph.IsCrown.vertexCoverNum_le_iff`).

*Crown lemma.* If `G` has more than `3k` vertices, then `G` has a matching of more than `k`
edges, or a crown with `C` nonempty
(`Cslib.ForMathlib.SimpleGraph.exists_isMatchingInto_or_exists_isCrown`); if `G` has no isolated
vertices, then also `H` is nonempty
(`Cslib.ForMathlib.SimpleGraph.exists_isMatchingInto_or_exists_isCrown_of_forall_exists_adj`). The
proof takes a maximum matching `M`, of at most `k` edges. The unmatched vertices form an independent
set `I` of more than `k` vertices. By Hall's theorem, either `I` matches into its neighbourhood, a
matching of more than `k` edges, or some `S ⊆ I` has fewer neighbours than vertices; a subset of
`I` of maximum surplus `|Y| - |N(Y)|` is then a crown
(`Cslib.ForMathlib.SimpleGraph.exists_isCrown_of_card_lt`). Hall's theorem takes the place of
Kőnig's theorem in the usual textbook argument.

*Kernel.* A crown with the largest `C ∪ H` leaves a residual graph without nonempty crowns
(`Cslib.ForMathlib.SimpleGraph.exists_isCrown_forall_isCrown_eq_empty`). Applying the crown lemma
to that residual gives the `3k` kernel
(`Cslib.ForMathlib.SimpleGraph.exists_isMatchingInto_or_exists_isCrown_card_compl_le`): a matching
of more than `k` edges, or a crown with `|H| ≤ k` whose residual has at most `3 (k - |H|)`
vertices. By the reduction rule, `(G - (C ∪ H), k - |H|)` is then an equivalent instance with at
most `3 (k - |H|)` vertices.

A graph without nonempty crowns has at most `2 |S|` vertices for every vertex cover `S`
(`Cslib.ForMathlib.SimpleGraph.card_le_two_mul_card_of_forall_isCrown_eq_empty`), since the
complement of `S` is an independent set at least as large as its neighbourhood. Hence a single crown
leaves a residual of at most `2 (k - |H|)` vertices for every `k ≥ τ(G)`
(`Cslib.ForMathlib.SimpleGraph.exists_isCrown_forall_card_compl_le`). This matches the `2k` size of
the LP-based (Nemhauser–Trotter) kernel, whose relation to crowns is studied in
[AbuKhzamFellowsLangstonSuters2007].

These are combinatorial existence statements about `SimpleGraph`s. They do not construct crowns
algorithmically and do not give a polynomial-time kernelization
(`Cslib.Complexity.IsKernelization`) of the encoded problem `Cslib.Complexity.VertexCover`; that
needs a polynomial-time maximum matching or Kőnig cover in the machine model.

## Main definitions

* `Cslib.ForMathlib.SimpleGraph.IsMatchingInto`: `m` matches `A` into `B`.
* `Cslib.ForMathlib.SimpleGraph.IsCrown`: `(C, H)` is a crown.

## Main results

* `Cslib.ForMathlib.SimpleGraph.IsMatchingInto.card_le_vertexCoverNum`: a matching bounds the
  vertex cover number.
* `Cslib.ForMathlib.SimpleGraph.isCrown_iff_forall_card_le`: Hall's criterion for crowns.
* `Cslib.ForMathlib.SimpleGraph.IsCrown.vertexCoverNum_eq`,
  `Cslib.ForMathlib.SimpleGraph.IsCrown.vertexCoverNum_le_iff`: the crown reduction rule.
* `Cslib.ForMathlib.SimpleGraph.exists_isMatchingInto_or_exists_isCrown`,
  `Cslib.ForMathlib.SimpleGraph.exists_isMatchingInto_or_exists_isCrown_of_forall_exists_adj`: the
  crown lemma.
* `Cslib.ForMathlib.SimpleGraph.exists_isMatchingInto_or_exists_isCrown_card_compl_le`: the `3k`
  kernel.
* `Cslib.ForMathlib.SimpleGraph.card_le_two_mul_card_of_forall_isCrown_eq_empty`,
  `Cslib.ForMathlib.SimpleGraph.exists_isCrown_forall_card_compl_le`: the `2k` bound for crown-free
  residuals.
* `Cslib.ForMathlib.SimpleGraph.exists_isVertexCover_isMatchingInto`: from an independent vertex
  cover of a finite graph, a finite vertex cover matched into a disjoint partner set.

## References

* [B. Chor, M. Fellows, D. Juedes, *Linear kernels in linear time, or how to save `k` colors in
  `O(n²)` steps*][ChorFellowsJuedes2004]
* [F. N. Abu-Khzam, M. R. Fellows, M. A. Langston, W. H. Suters, *Crown structures for vertex
  cover kernelization*][AbuKhzamFellowsLangstonSuters2007]
* [M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk,
  S. Saurabh, *Parameterized Algorithms*][CyganEtAl2015]
-/

public section

open SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- `m` matches `A` into `B` in `G`: it sends the vertices of `A` to distinct neighbours in `B`.
When `A` and `B` are disjoint, as in every result below that counts edges, the edges `{a, m a}` for
`a ∈ A` form a matching of `|A|` edges
(`Cslib.ForMathlib.SimpleGraph.IsMatchingInto.exists_isMatching`); without disjointness two of them
may coincide. -/
structure IsMatchingInto (G : SimpleGraph V) (A B : Finset V) (m : V → V) : Prop where
  /-- Every vertex of `A` is matched into `B`. -/
  mapsTo : ∀ a ∈ A, m a ∈ B
  /-- Every vertex of `A` is matched to a neighbour. -/
  adj : ∀ a ∈ A, G.Adj a (m a)
  /-- Distinct vertices of `A` have distinct partners. -/
  injOn : Set.InjOn m A

/-- `(C, H)` is a *crown* of `G` [CyganEtAl2015, Section 2.3]: `C` is an independent set, `H` is
its neighbourhood, and `H` matches into `C`. Unlike the cited definition, `C` may be empty. -/
structure IsCrown (G : SimpleGraph V) (C H : Finset V) : Prop where
  /-- The crown `C` is an independent set. -/
  isIndepSet : G.IsIndepSet C
  /-- The head `H` is the neighbourhood of `C`. -/
  mem_head_iff : ∀ v, v ∈ H ↔ ∃ c ∈ C, G.Adj c v
  /-- The head `H` matches into `C`. -/
  exists_isMatchingInto : ∃ m, IsMatchingInto G H C m

namespace IsMatchingInto

variable {A B : Finset V} {m : V → V}

/-- A vertex cover `S` contains at least `|A|` vertices of `A ∪ B`: one endpoint of each matching
edge. -/
theorem card_le_encard_inter (hm : IsMatchingInto G A B m) (hAB : Disjoint A B) {S : Set V}
    (hS : G.IsVertexCover S) : (A.card : ℕ∞) ≤ (S ∩ (↑A ∪ ↑B)).encard := by
  classical
  have hg : Set.MapsTo (fun a => if a ∈ S then a else m a) A (S ∩ (↑A ∪ ↑B)) := fun a ha => by
    by_cases haS : a ∈ S
    · simp [haS, show a ∈ A from ha]
    · simp [haS, (hS (hm.adj a ha)).resolve_left haS, hm.mapsTo a ha]
  have hgi : Set.InjOn (fun a => if a ∈ S then a else m a) A := fun a ha b hb hab => by
    by_cases haS : a ∈ S <;> by_cases hbS : b ∈ S <;> simp only [haS, hbS, ↓reduceIte] at hab
    · exact hab
    · exact absurd (hab ▸ hm.mapsTo b hb) (Finset.disjoint_left.1 hAB ha)
    · exact absurd (hab ▸ hm.mapsTo a ha) (Finset.disjoint_left.1 hAB hb)
    · exact hm.injOn ha hb hab
  rw [← Set.encard_coe_eq_coe_finsetCard, ← hgi.encard_image]
  exact Set.encard_le_encard (Set.image_subset_iff.2 hg)

/-- **Matchings bound vertex covers**: a matching of `A` into a disjoint `B` has `|A|` edges, so
every vertex cover has at least `|A|` vertices. -/
theorem card_le_vertexCoverNum (hm : IsMatchingInto G A B m) (hAB : Disjoint A B) :
    (A.card : ℕ∞) ≤ G.vertexCoverNum :=
  let ⟨_, hcard, hS⟩ := G.vertexCoverNum_exists
  hcard ▸ (hm.card_le_encard_inter hAB hS).trans (Set.encard_le_encard Set.inter_subset_left)

/-- A matching of `A` into a disjoint `B` is a Mathlib matching on `A ∪ m '' A`. -/
theorem exists_isMatching (hm : IsMatchingInto G A B m) (hAB : Disjoint A B) :
    ∃ M : G.Subgraph, M.verts = ↑A ∪ m '' ↑A ∧ M.IsMatching :=
  Subgraph.IsMatching.exists_of_disjoint_sets_of_equiv
    (Set.disjoint_left.2 fun _ ha ⟨b, hb, hba⟩ =>
      Finset.disjoint_left.1 hAB ha (hba ▸ hm.mapsTo b hb))
    (hm.injOn.bijOn_image.equiv m) fun a => hm.adj a a.property

end IsMatchingInto

namespace IsCrown

variable {C H : Finset V}

/-- The head and the crown are disjoint. -/
theorem disjoint (h : IsCrown G C H) : Disjoint H C :=
  Finset.disjoint_left.2 fun v hvH hvC =>
    ((h.mem_head_iff v).1 hvH).elim fun _ ⟨hc, hcv⟩ => h.isIndepSet hc hvC hcv.ne hcv

/-- Lifting a vertex cover `S'` of the residual graph `G - (C ∪ H)` by adjoining the head `H`
gives a vertex cover of `G`. -/
private theorem isVertexCover_image_union_head (h : IsCrown G C H)
    {S' : Set ↥((↑C ∪ ↑H : Set V)ᶜ)}
    (hS' : (G.induce (↑C ∪ ↑H : Set V)ᶜ).IsVertexCover S') :
    G.IsVertexCover (((↑) : ↥((↑C ∪ ↑H : Set V)ᶜ) → V) '' S' ∪ ↑H) := fun u v huv => by
  by_cases huH : u ∈ H
  · exact Or.inl (Or.inr huH)
  · by_cases hvH : v ∈ H
    · exact Or.inr (Or.inr hvH)
    · exact (hS' (v := ⟨u, not_or.2 ⟨fun huC => hvH ((h.mem_head_iff v).2 ⟨u, huC, huv⟩), huH⟩⟩)
        (w := ⟨v, not_or.2 ⟨fun hvC => huH ((h.mem_head_iff u).2 ⟨v, hvC, huv.symm⟩), hvH⟩⟩)
        huv).imp (fun h' => Or.inl ⟨_, h', rfl⟩) (fun h' => Or.inl ⟨_, h', rfl⟩)

/-- **Crown reduction**: removing a crown `(C, H)` decreases the vertex cover number by `|H|`.
Some minimum vertex cover contains `H` and avoids `C`. -/
theorem vertexCoverNum_eq (h : IsCrown G C H) :
    G.vertexCoverNum = (G.induce (↑C ∪ ↑H : Set V)ᶜ).vertexCoverNum + H.card := by
  classical
  set R : Set V := (↑C ∪ ↑H : Set V)ᶜ
  obtain ⟨m, hm⟩ := h.exists_isMatchingInto
  apply le_antisymm
  · obtain ⟨S', hcard, hS'⟩ := (G.induce R).vertexCoverNum_exists
    exact (h.isVertexCover_image_union_head hS').vertexCoverNum_le.trans <|
      (Set.encard_union_le _ _).trans_eq <| by
        rw [Subtype.val_injective.encard_image, hcard, Set.encard_coe_eq_coe_finsetCard]
  · obtain ⟨S, hcard, hS⟩ := G.vertexCoverNum_exists
    have h₁ : (G.induce R).vertexCoverNum ≤ (S ∩ R).encard := by
      simpa [← Subtype.val_injective.encard_image, Set.inter_comm] using
        (show (G.induce R).IsVertexCover ((↑) ⁻¹' S) from fun _ _ huv => hS huv).vertexCoverNum_le
    exact (add_le_add h₁ (hm.card_le_encard_inter h.disjoint hS)).trans <|
      (Set.encard_union_eq (Set.disjoint_left.2 fun _ (hv : _ ∈ S ∩ R)
        (hv' : _ ∈ S ∩ (↑H ∪ ↑C)) => hv.2 hv'.2.symm)).symm.trans_le <|
        hcard ▸ Set.encard_le_encard (Set.union_subset Set.inter_subset_left Set.inter_subset_left)

/-- **The crown reduction rule** [CyganEtAl2015, Section 2.3]: `G` has a vertex cover of at most
`k` vertices exactly when `|H| ≤ k` and the residual graph `G - (C ∪ H)` has one of at most
`k - |H|` vertices. -/
theorem vertexCoverNum_le_iff (h : IsCrown G C H) {k : ℕ} :
    G.vertexCoverNum ≤ k ↔
      H.card ≤ k ∧ (G.induce (↑C ∪ ↑H : Set V)ᶜ).vertexCoverNum ≤ (k - H.card : ℕ) := by
  rw [h.vertexCoverNum_eq]
  cases (G.induce (↑C ∪ ↑H : Set V)ᶜ).vertexCoverNum with
  | top => simp
  | coe x => norm_cast; omega

/-- A nonempty crown whose vertices are not isolated has a nonempty head. -/
theorem head_nonempty (h : IsCrown G C H) (hC : C.Nonempty) (hadj : ∀ c ∈ C, ∃ v, G.Adj c v) :
    H.Nonempty :=
  hC.elim fun c hc => (hadj c hc).elim fun v hcv => ⟨v, (h.mem_head_iff v).2 ⟨c, hc, hcv⟩⟩

end IsCrown

/-- The empty crown. -/
theorem isCrown_empty : IsCrown G ∅ ∅ :=
  ⟨by simp, by simp, ⟨id, by simp, by simp, by simp⟩⟩

/-- Matchings into disjoint sets combine. -/
theorem IsMatchingInto.union [DecidableEq V] {A B A' B' : Finset V} {m m' : V → V}
    (hm : IsMatchingInto G A B m) (hm' : IsMatchingInto G A' B' m') (hBB' : Disjoint B B') :
    ∃ m'', IsMatchingInto G (A ∪ A') (B ∪ B') m'' :=
  ⟨fun v => if v ∈ A then m v else m' v,
    fun a ha => by grind [hm.mapsTo, hm'.mapsTo],
    fun a ha => by grind [hm.adj, hm'.adj],
    fun a ha b hb hab => by
      by_cases haA : a ∈ A <;> by_cases hbA : b ∈ A <;> simp only [haA, hbA, ↓reduceIte] at hab
      · exact hm.injOn haA hbA hab
      · exact absurd (hm'.mapsTo b ((Finset.mem_union.1 hb).resolve_left hbA))
          (Finset.disjoint_left.1 hBB' (hab ▸ hm.mapsTo a haA))
      · exact absurd (hm'.mapsTo a ((Finset.mem_union.1 ha).resolve_left haA))
          (Finset.disjoint_left.1 hBB' (hab.symm ▸ hm.mapsTo b hbA))
      · exact hm'.injOn ((Finset.mem_union.1 ha).resolve_left haA)
          ((Finset.mem_union.1 hb).resolve_left hbA) hab⟩

/-- A matching in an induced subgraph is a matching in the graph. -/
theorem IsMatchingInto.map_subtype {R : Set V} {A B : Finset R} {m : R → R}
    (hm : IsMatchingInto (G.induce R) A B m) :
    ∃ m', IsMatchingInto G (A.map (Function.Embedding.subtype _))
      (B.map (Function.Embedding.subtype _)) m' := by
  classical
  refine ⟨fun v => if h : v ∈ R then (m ⟨v, h⟩ : V) else v,
    fun _ ha => let ⟨a, haA, h⟩ := Finset.mem_map.1 ha
      h ▸ Finset.mem_map.2 ⟨m a, hm.mapsTo a haA, by simp [a.prop]⟩,
    fun _ ha => let ⟨a, haA, h⟩ := Finset.mem_map.1 ha
      h ▸ by simpa [a.prop] using hm.adj a haA,
    fun _ ha _ hb hab => ?_⟩
  obtain ⟨a, haA, rfl⟩ := Finset.mem_map.1 ha
  obtain ⟨b, hbA, rfl⟩ := Finset.mem_map.1 hb
  simp only [Function.Embedding.coe_subtype, Subtype.coe_prop, ↓reduceDIte] at hab
  exact congrArg Subtype.val (hm.injOn haA hbA (Subtype.ext hab))


/-! ### Hall's theorem and crowns -/

section Hall

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

/-- **Hall's dichotomy**: either `A` matches into `B`, or some `S ⊆ A` has fewer neighbours in
`B` than vertices. -/
theorem exists_isMatchingInto_or_exists_card_lt (A B : Finset V) :
    (∃ m, IsMatchingInto G A B m) ∨
      ∃ S ⊆ A, ((S.biUnion (fun v => G.neighborFinset v)) ∩ B).card < S.card := by
  by_cases hHall : ∀ S ⊆ A, S.card ≤ ((S.biUnion (fun v => G.neighborFinset v)) ∩ B).card
  · obtain ⟨f, hfi, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective
      (fun a : A => G.neighborFinset a ∩ B)).1 fun s =>
        (Finset.card_map _ ▸ hHall (s.map (Function.Embedding.subtype _)) fun _ hx =>
          Finset.property_of_mem_map_subtype s hx).trans <| Finset.card_le_card fun v hv => by
          simp only [Finset.mem_inter, Finset.mem_biUnion, Finset.mem_map,
            Function.Embedding.coe_subtype] at hv ⊢
          rcases hv with ⟨⟨_, ⟨a, ha, rfl⟩, hva⟩, hvB⟩
          exact ⟨a, ha, hva, hvB⟩
    exact Or.inl ⟨fun v => if h : v ∈ A then f ⟨v, h⟩ else v,
      fun a ha => by simpa [ha] using (Finset.mem_inter.1 (hf ⟨a, ha⟩)).2,
      fun a ha => by
        simpa [ha] using (G.mem_neighborFinset ..).1 (Finset.mem_inter.1 (hf ⟨a, ha⟩)).1,
      fun a ha b hb hab => congrArg Subtype.val <| hfi <| by
        simpa [show a ∈ A from ha, show b ∈ A from hb] using hab⟩
  · push Not at hHall
    exact Or.inr hHall

variable {I : Finset V}

/-- An independent set with fewer neighbours than vertices contains a nonempty crown: a subset of
maximum surplus `|Y| - |N(Y)|`. -/
theorem exists_isCrown_of_card_lt (hI : G.IsIndepSet I)
    (hlt : (I.biUnion (fun v => G.neighborFinset v)).card < I.card) :
    ∃ C H, C ⊆ I ∧ C.Nonempty ∧ IsCrown G C H := by
  obtain ⟨Y, hYI, hYmax⟩ := I.powerset.exists_max_image
    (fun Y => (Y.card : ℤ) - (Y.biUnion (fun v => G.neighborFinset v)).card)
    ⟨∅, Finset.empty_mem_powerset _⟩
  rw [Finset.mem_powerset] at hYI
  have hYne : Y.Nonempty := Finset.ne_empty_iff_nonempty.1 fun h => by
    have := hYmax I (Finset.mem_powerset.2 le_rfl)
    simp only [h, Finset.card_empty, Finset.biUnion_empty, Nat.cast_zero, sub_zero] at this
    omega
  set N := Y.biUnion (fun v => G.neighborFinset v) with hN
  refine ⟨Y, N, hYI, hYne, ⟨hI.mono hYI, fun v => by simp [hN],
    (exists_isMatchingInto_or_exists_card_lt (G := G) N Y).resolve_right fun ⟨T, hTN, hT⟩ => ?_⟩⟩
  set Z := (T.biUnion (fun v => G.neighborFinset v)) ∩ Y
  have hZY : Z ⊆ Y := Finset.inter_subset_right
  have hsub : (Y \ Z).biUnion (fun v => G.neighborFinset v) ⊆ N \ T := fun v hv => by
    simp only [Finset.mem_biUnion, mem_neighborFinset, Finset.mem_sdiff, Finset.mem_inter,
      hN, Z] at hv ⊢
    obtain ⟨y, ⟨hyY, hyZ⟩, hyv⟩ := hv
    exact ⟨⟨y, hyY, hyv⟩, fun hvT => hyZ ⟨⟨v, hvT, hyv.symm⟩, hyY⟩⟩
  have := hYmax (Y \ Z) (Finset.mem_powerset.2 (Finset.sdiff_subset.trans hYI))
  have : ((Y \ Z).biUnion fun v => G.neighborFinset v).card + T.card ≤ N.card ∧
      (Y \ Z).card + Z.card = Y.card := by finset_card
  omega

/-- **Hall's criterion for crowns**: `(C, H)` is a crown exactly when `C` is independent, `H` is
its neighbourhood, and every `S ⊆ H` has at least `|S|` neighbours in `C`. -/
theorem isCrown_iff_forall_card_le {C H : Finset V} :
    IsCrown G C H ↔ G.IsIndepSet C ∧ (∀ v, v ∈ H ↔ ∃ c ∈ C, G.Adj c v) ∧
      ∀ S ⊆ H, S.card ≤ ((S.biUnion fun v => G.neighborFinset v) ∩ C).card := by
  refine ⟨fun h => ⟨h.isIndepSet, h.mem_head_iff, fun S hS => ?_⟩, fun ⟨hC, hH, hS⟩ =>
    ⟨hC, hH, (exists_isMatchingInto_or_exists_card_lt (G := G) H C).resolve_right
      fun ⟨S, hSH, hlt⟩ => not_le.2 hlt (hS S hSH)⟩⟩
  obtain ⟨m, hm⟩ := h.exists_isMatchingInto
  rw [← Finset.card_image_of_injOn (hm.injOn.mono hS)]
  exact Finset.card_le_card fun _ hv => let ⟨a, ha, h⟩ := Finset.mem_image.1 hv
    h ▸ Finset.mem_inter.2 ⟨Finset.mem_biUnion.2 ⟨a, ha, (G.mem_neighborFinset ..).2
      (hm.adj a (hS ha))⟩, hm.mapsTo a (hS ha)⟩

instance {C H : Finset V} : Decidable (IsCrown G C H) :=
  decidable_of_iff' _ isCrown_iff_forall_card_le

end Hall

private theorem mem_map_subtype_compl {C H : Finset V} {X : Finset ↥((↑C ∪ ↑H : Set V)ᶜ)} {v : V}
    (hv : v ∈ X.map (Function.Embedding.subtype _)) : v ∉ C ∧ v ∉ H :=
  let ⟨x, _, hx⟩ := Finset.mem_map.1 hv
  not_or.1 (hx ▸ x.prop)

/-- Crowns compose. -/
theorem IsCrown.union_map [DecidableEq V] {C H : Finset V} (h : IsCrown G C H)
    {C' H' : Finset ↥((↑C ∪ ↑H : Set V)ᶜ)}
    (h' : IsCrown (G.induce (↑C ∪ ↑H : Set V)ᶜ) C' H') :
    IsCrown G (C ∪ C'.map (Function.Embedding.subtype _))
      (H ∪ H'.map (Function.Embedding.subtype _)) := by
  have hCnbr {c v} (hc : c ∈ C) (hcv : G.Adj c v) : v ∈ H := (h.mem_head_iff _).2 ⟨_, hc, hcv⟩
  obtain ⟨m, hm⟩ := h.exists_isMatchingInto
  obtain ⟨m', hm'⟩ := h'.exists_isMatchingInto
  obtain ⟨m'', hm''⟩ := hm'.map_subtype
  refine ⟨?_, fun v => ⟨fun hv => ?_, fun ⟨c, hc, hcv⟩ => ?_⟩,
    hm.union hm'' (Finset.disjoint_left.2 fun _ hv hv' => (mem_map_subtype_compl hv').1 hv)⟩
  · intro u hu v hv huv hadj
    rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hv with hv | hv
    · exact h.isIndepSet hu hv huv hadj
    · exact (mem_map_subtype_compl hv).2 (hCnbr hu hadj)
    · exact (mem_map_subtype_compl hu).2 (hCnbr hv hadj.symm)
    · obtain ⟨u, hu', rfl⟩ := Finset.mem_map.1 hu
      obtain ⟨v, hv', rfl⟩ := Finset.mem_map.1 hv
      exact h'.isIndepSet hu' hv' (fun e => huv (congrArg Subtype.val e)) hadj
  · rcases Finset.mem_union.1 hv with hv | hv
    · exact let ⟨c, hc, hcv⟩ := (h.mem_head_iff v).1 hv
        ⟨c, Finset.mem_union_left _ hc, hcv⟩
    · obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hv
      exact let ⟨c, hc, hcv⟩ := (h'.mem_head_iff w).1 hw
        ⟨c, Finset.mem_union_right _ (Finset.mem_map_of_mem _ hc), hcv⟩
  · rcases Finset.mem_union.1 hc with hc | hc
    · exact Finset.mem_union_left _ (hCnbr hc hcv)
    · obtain ⟨c, hc', rfl⟩ := Finset.mem_map.1 hc
      by_cases hvH : v ∈ H
      · exact Finset.mem_union_left _ hvH
      · exact Finset.mem_union_right _ (Finset.mem_map.2
          ⟨⟨v, not_or.2 ⟨fun hvC => c.prop (Or.inr (hCnbr hvC hcv.symm)), hvH⟩⟩,
            (h'.mem_head_iff _).2 ⟨c, hc', hcv⟩, rfl⟩)

section Kernel

variable [Fintype V]

omit [Fintype V] in
/-- A crown with the largest `C ∪ H` leaves a residual graph `G - (C ∪ H)` whose crowns are all
empty. -/
theorem exists_isCrown_forall_isCrown_eq_empty [Finite V] :
    ∃ C H, IsCrown G C H ∧ ∀ C' H', IsCrown (G.induce (↑C ∪ ↑H : Set V)ᶜ) C' H' →
      C' = ∅ := by
  classical
  cases nonempty_fintype V
  obtain ⟨⟨C, H⟩, hCH, hmax⟩ :=
    (Finset.univ.filter fun p : Finset V × Finset V => IsCrown G p.1 p.2).exists_max_image
      (fun p => (p.1 ∪ p.2).card) ⟨(∅, ∅), by simp [isCrown_empty]⟩
  replace hCH : IsCrown G C H := (Finset.mem_filter.1 hCH).2
  refine ⟨C, H, hCH, fun C' H' h' => Finset.eq_empty_iff_forall_notMem.2 fun c hc => ?_⟩
  have hle : (C ∪ C'.map (Function.Embedding.subtype _) ∪
      (H ∪ H'.map (Function.Embedding.subtype _))).card ≤ (C ∪ H).card :=
    hmax (C ∪ C'.map (Function.Embedding.subtype _), H ∪ H'.map (Function.Embedding.subtype _))
      (by simp [hCH.union_map h'])
  have hc' : (c : V) ∉ C ∪ H := by simpa [not_or] using c.prop
  finset_card [show (c : V) ∈ C'.map (Function.Embedding.subtype _) from Finset.mem_map_of_mem _ hc]

/-- A graph whose crowns are all empty has at most `2 |S|` vertices for every vertex cover `S`:
otherwise the independent set `Sᶜ` has fewer neighbours than vertices. -/
theorem card_le_two_mul_card_of_forall_isCrown_eq_empty (hfree : ∀ C H, IsCrown G C H → C = ∅)
    {S : Finset V} (hS : G.IsVertexCover S) : Fintype.card V ≤ 2 * S.card := by
  classical
  have hind : G.IsIndepSet (Sᶜ : Finset V) :=
    Finset.coe_compl S ▸ isIndepSet_compl_iff_isVertexCover.2 hS
  have hN : (Sᶜ.biUnion fun v => G.neighborFinset v) ⊆ S := fun _ hv =>
    let ⟨_, hu, huv⟩ := Finset.mem_biUnion.1 hv
    (hS ((mem_neighborFinset ..).1 huv)).resolve_left (Finset.mem_compl.1 hu)
  by_contra hlt
  obtain ⟨C, H, -, hC, hCH⟩ := exists_isCrown_of_card_lt (G := G) hind (by finset_card)
  exact hC.ne_empty (hfree C H hCH)

private theorem card_compl_union_eq [DecidableEq V] (C H : Finset V)
    [Fintype ↥((↑C ∪ ↑H : Set V)ᶜ)] :
    Fintype.card ↥((↑C ∪ ↑H : Set V)ᶜ) = (C ∪ H)ᶜ.card := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Finset.coe_union, ← Finset.coe_compl,
    Set.ncard_coe_finset]

/-- **Crown lemma**, existence form of a variant of [CyganEtAl2015, Section 2.3]: a graph with
more than `3k` vertices has a matching of more than `k` edges or a crown with `C` nonempty.
Isolated vertices are allowed, and `H` may be empty. -/
theorem exists_isMatchingInto_or_exists_isCrown {k : ℕ} (hk : 3 * k < Fintype.card V) :
    (∃ A B m, Disjoint A B ∧ IsMatchingInto G A B m ∧ k < A.card) ∨
      ∃ C H, C.Nonempty ∧ IsCrown G C H := by
  classical
  obtain ⟨A, hA, hmax⟩ := (Finset.univ.filter fun A : Finset V =>
      ∃ B m, Disjoint A B ∧ IsMatchingInto G A B m).exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.mem_univ _, ∅, id, by simp, by simp, by simp, by simp⟩⟩
  obtain ⟨B, m, hAB, hm⟩ := (Finset.mem_filter.1 hA).2
  by_cases hkA : k < A.card
  · exact Or.inl ⟨A, B, m, hAB, hm, hkA⟩
  set I : Finset V := (A ∪ A.image m)ᶜ
  have hIind : G.IsIndepSet I := fun u hu v hv huv hadj => by
    have ⟨huA, hum⟩ : u ∉ A ∧ u ∉ A.image m := by simpa [I, not_or] using hu
    have ⟨hvA, hvm⟩ : v ∉ A ∧ v ∉ A.image m := by simpa [I, not_or] using hv
    obtain ⟨m'', hm''⟩ := IsMatchingInto.union (A := {u}) (B := {v}) (m := fun _ => v)
      ⟨by simp, by simpa using hadj, by simp⟩ ⟨fun _ => Finset.mem_image_of_mem m, hm.adj, hm.injOn⟩
      (Finset.disjoint_singleton_left.2 hvm)
    rw [← Finset.insert_eq, ← Finset.insert_eq] at hm''
    have := hmax (insert u A) <| Finset.mem_filter.2 ⟨Finset.mem_univ _, _, m'',
      Finset.disjoint_insert_left.2 ⟨by simp [huv, hum], Finset.disjoint_insert_right.2 ⟨hvA,
        Finset.disjoint_left.2 fun _ hx hx' => let ⟨a, ha, h⟩ := Finset.mem_image.1 hx'
          Finset.disjoint_left.1 hAB hx (h ▸ hm.mapsTo a ha)⟩⟩, hm''⟩
    finset_card
  rcases exists_isMatchingInto_or_exists_card_lt (G := G) I (I.biUnion (G.neighborFinset ·)) with
    ⟨m', hm'⟩ | ⟨S, hSI, hS⟩
  · exact Or.inl ⟨I, _, m', Finset.disjoint_left.2 fun _ hvI hvN =>
      let ⟨_, huI, huv⟩ := Finset.mem_biUnion.1 hvN
      hIind huI hvI ((mem_neighborFinset ..).1 huv).ne ((mem_neighborFinset ..).1 huv),
      hm', by finset_card⟩
  · obtain ⟨C, H, -, hC, hCH⟩ := exists_isCrown_of_card_lt (G := G) (hIind.mono hSI)
      (by rwa [Finset.inter_eq_left.2 (Finset.biUnion_subset_biUnion_of_subset_left _ hSI)] at hS)
    exact Or.inr ⟨C, H, hC, hCH⟩

/-- **Crown lemma** [CyganEtAl2015, Section 2.3], existence form: a graph without isolated
vertices and with more than `3k` vertices has a matching of more than `k` edges or a crown with `C`
and `H` nonempty. The cited lemma also finds one of them in polynomial time; this one does not. -/
theorem exists_isMatchingInto_or_exists_isCrown_of_forall_exists_adj
    (hadj : ∀ v, ∃ w, G.Adj v w) {k : ℕ} (hk : 3 * k < Fintype.card V) :
    (∃ A B m, Disjoint A B ∧ IsMatchingInto G A B m ∧ k < A.card) ∨
      ∃ C H, C.Nonempty ∧ H.Nonempty ∧ IsCrown G C H :=
  (exists_isMatchingInto_or_exists_isCrown (G := G) hk).imp_right fun ⟨C, H, hC, hCH⟩ =>
    ⟨C, H, hC, hCH.head_nonempty hC fun c _ => hadj c, hCH⟩

omit [Fintype V] in
/-- Lifting a disjoint matching `(A', B', m')` in the residual graph `G - (C ∪ H)` and combining it
with the crown's matching of `H` into `C` gives a disjoint matching of `H ∪ A'` into `C ∪ B'` in
`G`. -/
private theorem IsCrown.exists_union_map_isMatchingInto [DecidableEq V] {C H : Finset V}
    (hCH : IsCrown G C H) {A' B' : Finset ↥((↑C ∪ ↑H : Set V)ᶜ)}
    {m' : ↥((↑C ∪ ↑H : Set V)ᶜ) → ↥((↑C ∪ ↑H : Set V)ᶜ)}
    (hAB' : Disjoint A' B') (hm' : IsMatchingInto (G.induce (↑C ∪ ↑H : Set V)ᶜ) A' B' m') :
    ∃ m, Disjoint (H ∪ A'.map (Function.Embedding.subtype _))
        (C ∪ B'.map (Function.Embedding.subtype _)) ∧
      IsMatchingInto G (H ∪ A'.map (Function.Embedding.subtype _))
        (C ∪ B'.map (Function.Embedding.subtype _)) m := by
  obtain ⟨mH, hmH⟩ := hCH.exists_isMatchingInto
  obtain ⟨m₁, hm₁⟩ := hm'.map_subtype
  obtain ⟨m, hm⟩ := hmH.union hm₁
    (Finset.disjoint_left.2 fun _ hvC hv => (mem_map_subtype_compl hv).1 hvC)
  refine ⟨m, ?_, hm⟩
  simp only [Finset.disjoint_union_left, Finset.disjoint_union_right, Finset.disjoint_map]
  exact ⟨⟨hCH.disjoint,
      Finset.disjoint_left.2 fun _ hv hvC => (mem_map_subtype_compl hv).1 hvC⟩,
    Finset.disjoint_left.2 fun _ hvH hv => (mem_map_subtype_compl hv).2 hvH, hAB'⟩

/-- **The `3k` kernel for vertex cover** [CyganEtAl2015, Section 2.3], existence form: `G` has a
matching of more than `k` edges, so no vertex cover of at most `k` vertices, or a crown `(C, H)`
with `|H| ≤ k` whose residual graph `G - (C ∪ H)` has at most `3 (k - |H|)` vertices. By
`Cslib.ForMathlib.SimpleGraph.IsCrown.vertexCoverNum_le_iff`, `(G - (C ∪ H), k - |H|)` is then an
equivalent instance. The crown is not constructed in polynomial time. -/
theorem exists_isMatchingInto_or_exists_isCrown_card_compl_le [DecidableEq V] (k : ℕ) :
    (∃ A B m, Disjoint A B ∧ IsMatchingInto G A B m ∧ k < A.card) ∨
      ∃ C H, IsCrown G C H ∧ H.card ≤ k ∧ (C ∪ H)ᶜ.card ≤ 3 * (k - H.card) := by
  classical
  obtain ⟨C, H, hCH, hfree⟩ := exists_isCrown_forall_isCrown_eq_empty (G := G)
  obtain ⟨m, hm⟩ := hCH.exists_isMatchingInto
  by_cases hkH : k < H.card
  · exact Or.inl ⟨H, C, m, hCH.disjoint, hm, hkH⟩
  by_cases hR : (C ∪ H)ᶜ.card ≤ 3 * (k - H.card)
  · exact Or.inr ⟨C, H, hCH, not_lt.1 hkH, hR⟩
  rcases exists_isMatchingInto_or_exists_isCrown (G := G.induce (↑C ∪ ↑H : Set V)ᶜ)
      (k := k - H.card) (card_compl_union_eq C H ▸ not_le.1 hR) with
    ⟨A', B', m', hAB', hm', hk'⟩ | ⟨C', H', hC', hCH'⟩
  · obtain ⟨M, hdisj, hM⟩ := hCH.exists_union_map_isMatchingInto hAB' hm'
    have hHA : Disjoint H (A'.map (Function.Embedding.subtype _)) :=
      Finset.disjoint_left.2 fun _ hvH hv => (mem_map_subtype_compl hv).2 hvH
    exact Or.inl ⟨_, _, M, hdisj, hM, by finset_card⟩
  · exact absurd (hfree C' H' hCH') hC'.ne_empty

/-- **The `2k` bound**: some crown `(C, H)` leaves a residual graph `G - (C ∪ H)` of at most
`2 (k - |H|)` vertices for every `k` with `τ(G) ≤ k`, the size of the Nemhauser–Trotter
kernel. -/
theorem exists_isCrown_forall_card_compl_le [DecidableEq V] :
    ∃ C H, IsCrown G C H ∧ ∀ k : ℕ, G.vertexCoverNum ≤ k →
      H.card ≤ k ∧ (C ∪ H)ᶜ.card ≤ 2 * (k - H.card) := by
  classical
  obtain ⟨C, H, hCH, hfree⟩ := exists_isCrown_forall_isCrown_eq_empty (G := G)
  refine ⟨C, H, hCH, fun k hk => ?_⟩
  obtain ⟨hHk, hk'⟩ := hCH.vertexCoverNum_le_iff.1 hk
  obtain ⟨S, hS, hScov⟩ := (G.induce (↑C ∪ ↑H : Set V)ᶜ).vertexCoverNum_exists
  have h₂ := card_compl_union_eq C H ▸
    card_le_two_mul_card_of_forall_isCrown_eq_empty hfree (S := S.toFinset) (by simpa)
  have hSk : S.toFinset.card ≤ k - H.card := by
    exact_mod_cast show (S.toFinset.card : ℕ∞) ≤ (k - H.card : ℕ) by
      simpa [← Set.encard_coe_eq_coe_finsetCard, hS] using hk'
  exact ⟨hHk, by omega⟩

omit [Fintype V] in
/-- If a finite graph `G` has an independent vertex cover `L : Set V` (a bipartition `(L, Lᶜ)`),
then `G` has a finite vertex cover `Cov` and a disjoint set `Pat` with a matching of `Cov` into
`Pat`.

Proved by taking a maximal crown `(C, H)` and applying Hall's dichotomy to the induced bipartition
on the crown-free residual `G - (C ∪ H)`. -/
theorem exists_isVertexCover_isMatchingInto [Finite V]
    {L : Set V} (hLind : G.IsIndepSet L)
    (hLvc : G.IsVertexCover L) :
    ∃ (Cov Pat : Finset V) (m : V → V), G.IsVertexCover (Cov : Set V) ∧ Disjoint Cov Pat ∧
      IsMatchingInto G Cov Pat m := by
  classical
  cases nonempty_fintype V
  obtain ⟨C, H, hCH, hfree⟩ := exists_isCrown_forall_isCrown_eq_empty (G := G)
  set R : Set V := (↑C ∪ ↑H : Set V)ᶜ
  set G' := G.induce R
  let L' : Finset R := Finset.univ.filter fun v => v.val ∈ L
  have hL'_ind : G'.IsIndepSet (L' : Set R) := fun u hu v hv huv hadj =>
    hLind (Finset.mem_filter.mp hu).2 (Finset.mem_filter.mp hv).2 (Subtype.coe_ne_coe.mpr huv) hadj
  have hL'_vc : G'.IsVertexCover (L' : Set R) := fun u v huv =>
    (hLvc huv).imp (fun hu => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩)
      (fun hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)
  obtain ⟨m', hm'⟩ : ∃ m', IsMatchingInto G' L' L'ᶜ m' :=
    (exists_isMatchingInto_or_exists_card_lt (G := G') L' L'ᶜ).resolve_right
      fun ⟨S, hSL', hSlt⟩ => by
        have hN : (S.biUnion fun v => G'.neighborFinset v) ⊆ L'ᶜ := fun w hw => by
          rcases Finset.mem_biUnion.mp hw with ⟨u, huS, huw⟩
          have hadj : G'.Adj u w := (G'.mem_neighborFinset u w).mp huw
          exact Finset.mem_compl.mpr fun hwL => hL'_ind (hSL' huS) hwL hadj.ne hadj
        rw [Finset.inter_eq_left.mpr hN] at hSlt
        obtain ⟨C', H', -, hC'ne, hC'H'⟩ := exists_isCrown_of_card_lt (hL'_ind.mono hSL') hSlt
        exact hC'ne.ne_empty (hfree C' H' hC'H')
  obtain ⟨m, hdisj, hm⟩ := hCH.exists_union_map_isMatchingInto disjoint_compl_right hm'
  refine ⟨H ∪ L'.map (Function.Embedding.subtype _), C ∪ L'ᶜ.map (Function.Embedding.subtype _),
    m, ?_, hdisj, hm⟩
  rw [Finset.coe_union, Finset.coe_map, Set.union_comm]
  exact hCH.isVertexCover_image_union_head hL'_vc

end Kernel

end Cslib.ForMathlib.SimpleGraph
