/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Combinatorics/SimpleGraph/Tutte.lean`)

public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Berge
public import Mathlib.Combinatorics.SimpleGraph.Tutte

/-!
# The Tutte–Berge formula

For a finite simple graph `G = (V, E)` and a vertex set `U`, write `o(G - U)` for the number of
connected components of `G - U` with an odd number of vertices. The **Tutte–Berge formula**
([Berge1958]; [Schrijver2017], Theorem 5.1) states that the maximum size `ν(G)` of a matching is

  `ν(G) = min_U (|V| + |U| - o(G - U)) / 2`.

Here it is stated with vertex counts: a matching `M` covers `2|M|` vertices, so the formula reads
`max_M |V(M)| = min_U (|V| + |U| - o(G - U))`.

* *Weak duality* (`≤`). Every odd component of `G - U` contains a vertex that `M` leaves uncovered
  or matches into `U`. These vertices are distinct, so `o(G - U) ≤ |V \ V(M)| + |U|`.
* *Strong duality* (`≥`). Take `U₀` maximizing the deficiency `o(G - U) - |U|`, with maximum `d`.
  Adjoin `d` new vertices adjacent to every other vertex. A parity argument shows that the
  resulting graph satisfies Tutte's condition, so it has a perfect matching by Mathlib's
  `SimpleGraph.tutte`. Deleting the new vertices leaves a matching of `G` missing at most `d`
  vertices. This is Berge's derivation of the formula from Tutte's theorem ([Berge1958]).
  Schrijver gives a direct inductive proof instead, then derives Tutte's theorem as
  Corollary 5.1a.

## Main results

* `SimpleGraph.Subgraph.IsMatching.ncard_verts_add_ncard_oddComponents_le`: weak duality,
  `|V(M)| + o(G - U) ≤ |V| + |U|` for every matching `M` and vertex set `U`.
* `SimpleGraph.exists_isMatching_ncard_verts_add_ncard_oddComponents_eq`: strong duality, some
  matching and some vertex set attain equality.
* `IsMatching.isMaximumMatching_iff_exists_ncard_verts_add_ncard_oddComponents_eq` (in namespace
  `SimpleGraph.Subgraph`): a matching is maximum iff some `U` attains equality, so `U` certifies
  maximality.
* `Cslib.ForMathlib.SimpleGraph.Subgraph.IsMaximumMatching.isLeast_two_mul_ncard_edgeSet`: **the
  Tutte–Berge formula**. Twice the size of a maximum matching is the least value of
  `|V| + |U| - o(G - U)`.
* `Cslib.ForMathlib.SimpleGraph.Iso.ncard_oddComponents_eq`: isomorphic graphs have equally many
  odd components.

## References

* [C. Berge, *Sur le couplage maximum d'un graphe*][Berge1958]
* [A. Schrijver, *A Course in Combinatorial Optimization*][Schrijver2017]
-/

public section

open SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph

variable {V : Type*}

/-- Isomorphic graphs have equally many odd components. -/
theorem Iso.ncard_oddComponents_eq {W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) : G.oddComponents.ncard = H.oddComponents.ncard := by
  refine Set.ncard_congr (fun c _ => φ.connectedComponentEquiv c) (fun c hc => ?_)
    (fun c _ d _ h => φ.connectedComponentEquiv.injective h) (fun d hd => ?_)
  · change Odd _ at hc ⊢
    rwa [← Nat.card_coe_set_eq, ← Nat.card_congr (ConnectedComponent.isoEquivSupp φ c),
      Nat.card_coe_set_eq]
  · refine ⟨φ.connectedComponentEquiv.symm d, ?_, by simp⟩
    change Odd _ at hd ⊢
    rwa [← Nat.card_coe_set_eq, Nat.card_congr (ConnectedComponent.isoEquivSupp φ _),
      Equiv.apply_symm_apply, Nat.card_coe_set_eq]

end Cslib.ForMathlib.SimpleGraph

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Deleting `U` from a finite graph leaves `|V| - |U|` vertices. -/
theorem card_verts_deleteVerts_top [Finite V] (U : Set V) :
    Nat.card ((⊤ : G.Subgraph).deleteVerts U).verts = Nat.card V - U.ncard := by
  rw [Nat.card_coe_set_eq, Subgraph.deleteVerts_verts, Subgraph.verts_top,
    ← Set.compl_eq_univ_sdiff]
  have := Set.ncard_add_ncard_compl U
  omega

namespace Subgraph

variable {M : G.Subgraph}

/-! ### Weak duality -/

/-- Every odd component of `G - U` contains a vertex that `M` leaves uncovered or matches into
`U`. This generalizes Mathlib's `ConnectedComponent.odd_matches_node_outside` from perfect
matchings to arbitrary matchings. -/
theorem IsMatching.exists_of_mem_oddComponents [Finite V] (hM : M.IsMatching) {U : Set V}
    (c : ((⊤ : G.Subgraph).deleteVerts U).coe.ConnectedComponent)
    (hc : c ∈ ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents) :
    ∃ x : V, x ∈ M.vertsᶜ ∪ U ∧ ∃ v ∈ c.supp, (v : V) = x ∨ M.Adj v x := by
  by_contra! h
  have hmatch : (M.induce (Subtype.val '' c.supp)).IsMatching := by
    rintro _ ⟨⟨v, hv'⟩, hv, rfl⟩
    obtain ⟨w, hw, hwu⟩ := hM (by_contra fun hvM => (h v (Or.inl hvM) ⟨v, hv'⟩ hv).1 rfl)
    have hwU : w ∉ U := fun hwU => (h w (Or.inr hwU) ⟨v, hv'⟩ hv).2 hw
    have hwc : (⟨w, trivial, hwU⟩ : ((⊤ : G.Subgraph).deleteVerts U).verts) ∈ c.supp := by
      rw [ConnectedComponent.mem_supp_iff, ← (ConnectedComponent.mem_supp_iff _ _).mp hv]
      exact (ConnectedComponent.connectedComponentMk_eq_of_adj
        (Subgraph.Adj.coe (deleteVerts_adj.mpr ⟨trivial, hv'.2, trivial, hwU, M.adj_sub hw⟩))).symm
    exact ⟨w, ⟨⟨⟨v, hv'⟩, hv, rfl⟩, ⟨⟨w, trivial, hwU⟩, hwc, rfl⟩, hw⟩, fun y hy => hwu y hy.2.2⟩
  have hcard := Cslib.ForMathlib.SimpleGraph.Subgraph.IsMatching.ncard_verts_eq_two_mul hmatch
  rw [induce_verts, Set.ncard_image_of_injective _ Subtype.val_injective] at hcard
  exact Nat.not_even_iff_odd.mpr (hcard ▸ show Odd c.supp.ncard from hc) (even_two_mul _)

/-- **Tutte–Berge, weak duality** ([Schrijver2017], Theorem 5.1, easy direction): a matching `M`
and a vertex set `U` of a finite graph satisfy `|V(M)| + o(G - U) ≤ |V| + |U|`. -/
theorem IsMatching.ncard_verts_add_ncard_oddComponents_le [Finite V] (hM : M.IsMatching)
    (U : Set V) :
    M.verts.ncard + ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard ≤
      Nat.card V + U.ncard := by
  choose g hgmem v hvc hv using fun c : ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents =>
    hM.exists_of_mem_oddComponents c.val c.property
  have hnot (c) (hc' : (v c : V) = g c) : g c ∉ M.verts :=
    (hgmem c).elim id fun h => absurd (hc' ▸ h) (v c).property.2
  have hinj : Function.Injective fun c => (⟨g c, hgmem c⟩ : (M.vertsᶜ ∪ U : Set V)) := by
    intro c d hcd
    have hcd : g c = g d := congrArg Subtype.val hcd
    have key : v c = v d := by
      rcases hv c with hc' | hc' <;> rcases hv d with hd' | hd'
      · exact Subtype.val_injective (hc'.trans (hcd.trans hd'.symm))
      · exact (hnot c hc' (hcd ▸ M.edge_vert hd'.symm)).elim
      · exact (hnot d hd' (hcd.symm ▸ M.edge_vert hc'.symm)).elim
      · exact Subtype.val_injective (hM.eq_of_adj_right hc' (hcd ▸ hd'))
    exact Subtype.val_injective (ConnectedComponent.eq_of_common_vertex (hvc c) (key ▸ hvc d))
  have hle := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hle
  have := Set.ncard_union_le M.vertsᶜ U
  have := Set.ncard_add_ncard_compl M.verts
  omega


end Subgraph

/-! ### Strong duality via universal vertices -/

/-- `G` with `d` new vertices, each adjacent to every other vertex. -/
private def addUniversalVerts (G : SimpleGraph V) (d : ℕ) : SimpleGraph (V ⊕ Fin d) where
  Adj
    | .inl v, .inl w => G.Adj v w
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr i, .inr j => i ≠ j
  symm := ⟨fun x y h => by
    rcases x with x | x <;> rcases y with y | y
    · exact G.symm.symm _ _ h
    · trivial
    · trivial
    · exact Ne.symm h⟩
  loopless := ⟨fun x h => by
    rcases x with x | x
    · exact G.loopless.irrefl x h
    · exact h rfl⟩

/-- Deleting a vertex set containing all the new vertices from `G.addUniversalVerts d` gives a copy
of `G` minus the corresponding vertex set. -/
private def deleteVertsAddUniversalVertsIso {d : ℕ} (U' : Set (V ⊕ Fin d))
    (hU' : Set.range Sum.inr ⊆ U') :
    ((⊤ : G.Subgraph).deleteVerts (Sum.inl ⁻¹' U')).coe ≃g
      ((⊤ : (G.addUniversalVerts d).Subgraph).deleteVerts U').coe where
  toFun v := ⟨.inl v.val, trivial, v.property.2⟩
  invFun x := match x with
    | ⟨.inl v, hv⟩ => ⟨v, trivial, hv.2⟩
    | ⟨.inr i, hi⟩ => absurd (hU' ⟨i, rfl⟩) hi.2
  left_inv v := rfl
  right_inv x := by
    rcases x with ⟨x | i, hx⟩
    · rfl
    · exact absurd (hU' ⟨i, rfl⟩) hx.2
  map_rel_iff' {v w} := by
    change (_ ∧ _ ∧ G.Adj _ _) ↔ (_ ∧ _ ∧ G.Adj _ _)
    exact ⟨fun h => ⟨v.property, w.property, h.2.2⟩,
      fun h => ⟨⟨trivial, v.property.2⟩, ⟨trivial, w.property.2⟩, h.2.2⟩⟩

/-- If `U'` contains all the new vertices of `G.addUniversalVerts d`, then deleting it leaves as
many odd components as deleting its trace `Sum.inl ⁻¹' U'` from `G`, and `U'` has `d` more
vertices than its trace. -/
private theorem ncard_oddComponents_deleteVerts_addUniversalVerts [Finite V] {d : ℕ}
    {U' : Set (V ⊕ Fin d)} (hU' : Set.range Sum.inr ⊆ U') :
    ((⊤ : (G.addUniversalVerts d).Subgraph).deleteVerts U').coe.oddComponents.ncard =
        ((⊤ : G.Subgraph).deleteVerts (Sum.inl ⁻¹' U')).coe.oddComponents.ncard ∧
      U'.ncard = (Sum.inl ⁻¹' U' : Set V).ncard + d := by
  refine ⟨(Cslib.ForMathlib.SimpleGraph.Iso.ncard_oddComponents_eq
    (deleteVertsAddUniversalVertsIso U' hU')).symm, ?_⟩
  have hU'eq : U' = Sum.inl '' (Sum.inl ⁻¹' U') ∪ Set.range Sum.inr := by
    ext (_ | i)
    · simp
    · simpa using hU' ⟨i, rfl⟩
  rw [hU'eq, Set.ncard_union_eq, Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
    Fintype.card_fin, Set.preimage_union, Set.preimage_image_eq _ Sum.inl_injective]
  · simp
  · rw [Set.disjoint_left]
    rintro _ ⟨_, -, rfl⟩ ⟨_, hi⟩
    exact Sum.inr_ne_inl hi

/-- If `U'` misses a new vertex of `G.addUniversalVerts d`, then deleting `U'` leaves a connected
graph, since the missed vertex is adjacent to every other remaining vertex: there is at most one
odd component. -/
private theorem ncard_oddComponents_deleteVerts_addUniversalVerts_le_one {d : ℕ}
    {U' : Set (V ⊕ Fin d)} {i : Fin d} (hi : Sum.inr i ∉ U') :
    ((⊤ : (G.addUniversalVerts d).Subgraph).deleteVerts U').coe.oddComponents.ncard ≤ 1 := by
  set H := ((⊤ : (G.addUniversalVerts d).Subgraph).deleteVerts U').coe
  have hreach (x : ((⊤ : (G.addUniversalVerts d).Subgraph).deleteVerts U').verts) :
      H.Reachable x ⟨_, trivial, hi⟩ := by
    by_cases h : x = ⟨_, trivial, hi⟩
    · rw [h]
    · refine (Subgraph.Adj.coe (Subgraph.deleteVerts_adj.mpr
        ⟨trivial, x.property.2, trivial, hi, ?_⟩)).reachable
      rcases x with ⟨_ | j, _⟩
      · trivial
      · exact fun hji => h (by subst hji; rfl)
  have hpre : H.Preconnected := fun x y => (hreach x).trans (hreach y).symm
  have := hpre.subsingleton_connectedComponent
  exact Set.ncard_le_one_iff_subsingleton.mpr Set.subsingleton_of_subsingleton

/-- **No Tutte violator.** Let `U₀` maximize the deficiency `o(G - U) - |U|`, with maximum `d`.
Then `G.addUniversalVerts d` satisfies Tutte's condition: a set containing all the new vertices
has the deficiency of its trace minus `d ≤ 0`, and any other set leaves at most one odd component,
which parity excludes when the set is empty. -/
private theorem not_isTutteViolator_addUniversalVerts [Finite V] {U₀ : Set V} {d : ℕ}
    (hmax : ∀ U : Set V, ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard + U₀.ncard ≤
      ((⊤ : G.Subgraph).deleteVerts U₀).coe.oddComponents.ncard + U.ncard)
    (hd : ((⊤ : G.Subgraph).deleteVerts U₀).coe.oddComponents.ncard = U₀.ncard + d)
    (U' : Set (V ⊕ Fin d)) : ¬(G.addUniversalVerts d).IsTutteViolator U' := by
  classical
  have := Fintype.ofFinite V
  intro hU'
  unfold IsTutteViolator at hU'
  by_cases hsub : Set.range Sum.inr ⊆ U'
  · obtain ⟨hodd, hcard⟩ := ncard_oddComponents_deleteVerts_addUniversalVerts hsub
    have := hmax (Sum.inl ⁻¹' U')
    omega
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := Set.not_subset.mp hsub
  have hle1 := ncard_oddComponents_deleteVerts_addUniversalVerts_le_one (G := G) hi
  rcases U'.eq_empty_or_nonempty with rfl | hne
  · -- `G - U₀` has `|V| - |U₀| ≡ |U₀| + d` vertices modulo `2`, so `|V| + d` is even, while one
    -- odd component would make `|V ⊕ Fin d| = |V| + d` odd.
    have hpar := odd_ncard_oddComponents ((⊤ : G.Subgraph).deleteVerts U₀).coe
    rw [hd, card_verts_deleteVerts_top, Nat.odd_iff, Nat.odd_iff] at hpar
    have hU₀V := Set.ncard_le_card U₀
    rw [Set.ncard_empty] at hU'
    have h := odd_ncard_oddComponents
      ((⊤ : (G.addUniversalVerts d).Subgraph).deleteVerts (∅ : Set (V ⊕ Fin d))).coe
    have h1 : ((⊤ : (G.addUniversalVerts d).Subgraph).deleteVerts
        (∅ : Set (V ⊕ Fin d))).coe.oddComponents.ncard = 1 := by omega
    rw [h1, card_verts_deleteVerts_top, Set.ncard_empty, Nat.card_sum,
      Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin] at h
    have := Nat.odd_iff.mp (h.mp odd_one)
    omega
  · have := (Set.ncard_pos (Set.toFinite _)).mpr hne
    omega

/-- **Restricting the perfect matching.** A perfect matching of `G.addUniversalVerts d` restricts
to a matching of `G` that misses at most `d` vertices: the partners of the missed vertices are
distinct new vertices. -/
private theorem exists_isMatching_ncard_compl_le_of_isPerfectMatching {d : ℕ}
    {M' : (G.addUniversalVerts d).Subgraph} (hM' : M'.IsPerfectMatching) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.vertsᶜ.ncard ≤ d := by
  classical
  let M : G.Subgraph :=
    { verts := {v | ∃ w, M'.Adj (.inl v) (.inl w)}
      Adj := fun v w => M'.Adj (.inl v) (.inl w)
      adj_sub := fun h => M'.adj_sub h
      edge_vert := fun h => ⟨_, h⟩
      symm := ⟨fun _ _ h => M'.symm.symm _ _ h⟩ }
  refine ⟨M, ?_, ?_⟩
  · rintro v ⟨w, hw⟩
    exact ⟨w, hw, fun y hy => Sum.inl_injective (hM'.1.eq_of_adj_left hy hw)⟩
  choose p hp using fun x => (hM'.1 (hM'.2 x)).exists
  have h := Set.ncard_le_ncard_of_injOn (s := M.vertsᶜ) (t := Set.range (Sum.inr : Fin d → _))
    (fun v => p (.inl v)) (fun v hv => ?_) (fun v _ w _ h => Sum.inl_injective
      (hM'.1.eq_of_adj_right (hp _) (by rw [show p (.inl v) = p (.inl w) from h]; exact hp _)))
    (Set.toFinite _)
  · rwa [Set.ncard_range_of_injective Sum.inr_injective, Nat.card_eq_fintype_card,
      Fintype.card_fin] at h
  · rcases hpv : p (.inl v) with w | i
    · exact absurd ⟨w, hpv ▸ hp (.inl v)⟩ hv
    · exact ⟨i, rfl⟩

/-- **Tutte–Berge, strong duality** ([Berge1958]; [Schrijver2017], Theorem 5.1): a finite graph
has a matching `M` and a vertex set `U` with `|V(M)| + o(G - U) = |V| + |U|`. -/
theorem exists_isMatching_ncard_verts_add_ncard_oddComponents_eq [Finite V] (G : SimpleGraph V) :
    ∃ (M : G.Subgraph) (U : Set V), M.IsMatching ∧
      M.verts.ncard + ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard =
        Nat.card V + U.ncard := by
  classical
  have := Fintype.ofFinite V
  -- a vertex set `U₀` maximizing the deficiency `o(G - U) - |U|`, with maximum `d`
  obtain ⟨U₀, -, hU₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Set V))
    (fun U => ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard + (Nat.card V - U.ncard))
    ⟨∅, Finset.mem_univ _⟩
  have hU₀V := Set.ncard_le_card U₀
  have hmax (U : Set V) : ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard + U₀.ncard ≤
      ((⊤ : G.Subgraph).deleteVerts U₀).coe.oddComponents.ncard + U.ncard := by
    have := hU₀ U (Finset.mem_univ _)
    have := Set.ncard_le_card U
    omega
  have hle : U₀.ncard ≤ ((⊤ : G.Subgraph).deleteVerts U₀).coe.oddComponents.ncard := by
    have := hmax ∅
    rw [Set.ncard_empty] at this
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
  -- `G.addUniversalVerts d` has a perfect matching; restrict it to `G`
  obtain ⟨M', hM'⟩ := (tutte (G := G.addUniversalVerts d)).mpr
    (not_isTutteViolator_addUniversalVerts hmax hd)
  obtain ⟨M, hM, hunc⟩ := exists_isMatching_ncard_compl_le_of_isPerfectMatching hM'
  refine ⟨M, U₀, hM, le_antisymm (hM.ncard_verts_add_ncard_oddComponents_le U₀) ?_⟩
  have := Set.ncard_add_ncard_compl M.verts
  omega

end SimpleGraph

namespace Cslib.ForMathlib.SimpleGraph.Subgraph

variable {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}

/-- A maximum matching attains the Tutte–Berge bound: some vertex set `U` has
`|V(M)| + o(G - U) = |V| + |U|`. -/
theorem IsMaximumMatching.exists_ncard_verts_add_ncard_oddComponents_eq [Finite V]
    (hM : IsMaximumMatching M) :
    ∃ U : Set V, M.verts.ncard + ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard =
      Nat.card V + U.ncard := by
  obtain ⟨M₀, U, hM₀, heq⟩ := G.exists_isMatching_ncard_verts_add_ncard_oddComponents_eq
  have := (IsMatching.isMaximumMatching_iff_ncard_verts hM.isMatching).mp hM M₀ hM₀
  exact ⟨U, le_antisymm (hM.isMatching.ncard_verts_add_ncard_oddComponents_le U) (by omega)⟩

/-- **The Tutte–Berge formula** ([Berge1958]; [Schrijver2017], Theorem 5.1): twice the size of a
maximum matching `M` of a finite graph is the least value of `|V| + |U| - o(G - U)` over vertex
sets `U`. The subtraction is truncated, but by weak duality it never truncates. -/
theorem IsMaximumMatching.isLeast_two_mul_ncard_edgeSet [Finite V] (hM : IsMaximumMatching M) :
    IsLeast (Set.range fun U : Set V =>
      Nat.card V + U.ncard - ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard)
      (2 * M.edgeSet.ncard) := by
  rw [← IsMatching.ncard_verts_eq_two_mul hM.isMatching]
  obtain ⟨U, hU⟩ := hM.exists_ncard_verts_add_ncard_oddComponents_eq
  refine ⟨⟨U, by dsimp only; omega⟩, ?_⟩
  rintro _ ⟨U', rfl⟩
  have := hM.isMatching.ncard_verts_add_ncard_oddComponents_le U'
  dsimp only; omega

end Cslib.ForMathlib.SimpleGraph.Subgraph

namespace SimpleGraph.Subgraph

open Cslib.ForMathlib.SimpleGraph.Subgraph

variable {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}

/-- A matching of a finite graph is maximum iff some vertex set `U` attains the Tutte–Berge bound
`|V(M)| + o(G - U) = |V| + |U|`. Such a `U` certifies that `M` is maximum. -/
theorem IsMatching.isMaximumMatching_iff_exists_ncard_verts_add_ncard_oddComponents_eq
    [Finite V] (hM : M.IsMatching) :
    IsMaximumMatching M ↔ ∃ U : Set V,
      M.verts.ncard + ((⊤ : G.Subgraph).deleteVerts U).coe.oddComponents.ncard =
        Nat.card V + U.ncard :=
  ⟨IsMaximumMatching.exists_ncard_verts_add_ncard_oddComponents_eq, fun ⟨U, hU⟩ =>
    (IsMatching.isMaximumMatching_iff_ncard_verts hM).mpr fun _ hM' => by
      have := hM'.ncard_verts_add_ncard_oddComponents_le U
      omega⟩

end SimpleGraph.Subgraph
