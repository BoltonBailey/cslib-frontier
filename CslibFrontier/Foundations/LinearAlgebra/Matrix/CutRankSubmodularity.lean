/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.CutRank
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Cut-Rank Submodularity, Ground-Set Caps, and Bipartite Matroid Connectivity

Establishes general linear-algebraic properties of `Matrix.blockRank` and `Matrix.cutRank` over
an arbitrary field `K`, without assuming matrix symmetry:

* **Block-rank and cut-rank submodularity**
  (`Cslib.ForMathlib.Matrix.blockRank_union_inter_add_inter_union_le`,
  `Cslib.ForMathlib.Matrix.cutRank_submodular`): for any matrix `M` over a field `K` (possibly
  asymmetric, e.g. directed DAG adjacency matrices),
  `M.cutRank (X ∪ Y) + M.cutRank (X ∩ Y) ≤ M.cutRank X + M.cutRank Y`
  ([Oum2022, Section 2, Proposition 2.1]; [OumSurvey2016, Sections 2.1 & 2.3]), and for symmetric
  matrices posimodularity `M.cutRank (X \ Y) + M.cutRank (Y \ X) ≤ M.cutRank X + M.cutRank Y`
  (`Cslib.ForMathlib.Matrix.IsSymm.cutRank_sdiff_add_sdiff_le`).
* **Ground-set and input-subset caps** (`Cslib.ForMathlib.Matrix.two_mul_cutRank_le_card`,
  `Cslib.ForMathlib.Matrix.sum_cutRank_le_card_of_subset`,
  `Cslib.ForMathlib.Matrix.sum_cutRank_le_card`): tautological `2 * M.cutRank X ≤ |ι|` and
  pairwise-disjoint block sum `∑ j ∈ s, M.cutRank (P j) ≤ |I|` for any subset `I` inside an
  ambient graph or DAG.
* **Vertex-addition unit increment** (`Cslib.ForMathlib.Matrix.cutRank_submatrix_some_le`,
  `Cslib.ForMathlib.Matrix.cutRank_le_cutRank_submatrix_some_add_one`): adding one row and column
  (e.g. a gate vertex of arbitrary fan-in) changes `cutRank` by at most `1`.
* **Bipartite block decomposition and systematic matroid connectivity**
  (`Cslib.ForMathlib.Matrix.cutRank_fromBlocks_zero`,
  `Cslib.ForMathlib.Matrix.colConnectivity_fromCols_one_eq_cutRank`,
  `Cslib.ForMathlib.Matrix.colConnectivity_submodular`): over every field `K`, the unshifted
  column-space connectivity `colConnectivity (fromCols 1 B) A` of the systematic matrix `[I | B]`
  equals the bipartite cut-rank `(fromBlocks 0 B Bᵀ 0).cutRank A` ([Oum2022, Section 1, p. 3],
  originally introduced for binary matroids in [Oum2005]), and column-space connectivity is always
  symmetric submodular.

## Main definitions

* `Cslib.ForMathlib.Matrix.colRank`: column-space rank `H.blockRank Set.univ S` of a column
  subset `S`.
* `Cslib.ForMathlib.Matrix.colConnectivity`: linear matroid connectivity
  `colRank H S + colRank H Sᶜ - colRank H Set.univ`.

## Main results

* `Cslib.ForMathlib.Matrix.blockRank_union_inter_add_inter_union_le`: general block-rank
  submodularity over any field ([Oum2022, Section 2, Proposition 2.1]).
* `Cslib.ForMathlib.Matrix.cutRank_submodular`: cut-rank submodularity for arbitrary (possibly
  asymmetric) square matrices ([OumSurvey2016, Sections 2.1 & 2.3]).
* `Cslib.ForMathlib.Matrix.IsSymm.cutRank_sdiff_add_sdiff_le`: posimodularity of cut-rank for
  symmetric matrices.
* `Cslib.ForMathlib.Matrix.two_mul_cutRank_le_card`,
  `Cslib.ForMathlib.Matrix.sum_cutRank_le_card_of_subset`,
  `Cslib.ForMathlib.Matrix.sum_cutRank_le_card`: `O(|ι|)` and `O(|I|)` cut-rank caps.
* `Cslib.ForMathlib.Matrix.cutRank_submatrix_some_le`,
  `Cslib.ForMathlib.Matrix.cutRank_le_cutRank_submatrix_some_add_one`: one-vertex insertion
  changes cut-rank by `0` or `1`.
* `Cslib.ForMathlib.Matrix.cutRank_fromBlocks_zero`,
  `Cslib.ForMathlib.Matrix.colRank_fromCols_one`,
  `Cslib.ForMathlib.Matrix.colConnectivity_fromCols_one_eq_cutRank`,
  `Cslib.ForMathlib.Matrix.colConnectivity_submodular`: bipartite cut-rank decomposition and
  systematic matroid connectivity equivalence ([Oum2022, Section 1, p. 3]; cf. [Oum2005]).

## References

* [S. Oum, *Rank-width and vertex-minors*][Oum2005]
* [S. Oum, *Rank connectivity and pivot-minors of graphs*][Oum2022]
* [S. Oum, *Rank-width: Algorithmic and structural results*][OumSurvey2016]
-/

@[expose] public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix Module Set Submodule

variable {m n ι K : Type*} [Field K]

/-! ### Private row-span and column-restriction kernel helpers -/

private abbrev blockRowSpan (M : Matrix m n K) (S : Set m) (T : Set n) : Submodule K (T → K) :=
  span K (range (M.submatrix ((↑) : S → m) ((↑) : T → n)).row)

private abbrev blockColKer (M : Matrix m n K) (S : Set m) {T' T : Set n} (h : T' ⊆ T) :
    Submodule K (T → K) :=
  blockRowSpan M S T ⊓ LinearMap.ker (LinearMap.funLeft K K (inclusion h))

private theorem blockRowSpan_mono_left (M : Matrix m n K) {A B : Set m} (T : Set n)
    (h : A ⊆ B) : blockRowSpan M A T ≤ blockRowSpan M B T :=
  span_mono fun _ ⟨i, hi⟩ => ⟨⟨i, h i.property⟩, hi⟩

private theorem blockRank_add_finrank_blockColKer [Finite n] (M : Matrix m n K)
    (S : Set m) {T' T : Set n} (h : T' ⊆ T) :
    M.blockRank S T' + finrank K (blockColKer M S h) = M.blockRank S T := by
  have hrn := LinearMap.finrank_range_add_finrank_ker
    ((LinearMap.funLeft K K (inclusion h)).domRestrict (blockRowSpan M S T))
  rwa [LinearMap.range_domRestrict, ← M.span_range_row_submatrix_eq_map S h,
    ← Submodule.finrank_map_subtype_eq, LinearMap.ker_domRestrict,
    Submodule.map_comap_subtype] at hrn

private theorem blockRank_eq_of_eq_zero_off [Finite n] (M : Matrix m n K)
    (S : Set m) {T' T : Set n} (h : T' ⊆ T)
    (hzero : ∀ i ∈ S, ∀ j ∈ T, j ∉ T' → M i j = 0) :
    M.blockRank S T = M.blockRank S T' := by
  have hsupp : blockRowSpan M S T ≤ Submodule.pi {j : T | (j : n) ∉ T'} fun _ => ⊥ :=
    span_le.mpr fun _ ⟨i, hi⟩ j hj => hi ▸ hzero i i.property j j.property hj
  have hbot : blockColKer M S h = ⊥ := eq_bot_iff.mpr fun v ⟨hv, hker⟩ => funext fun ⟨j, hj⟩ =>
    (Classical.em (j ∈ T')).elim (fun hj' => congrFun (LinearMap.mem_ker.mp hker) ⟨j, hj'⟩)
      (hsupp hv ⟨j, hj⟩)
  rw [← blockRank_add_finrank_blockColKer M S h, hbot, finrank_bot, add_zero]

/-! ### General block-rank and cut-rank submodularity -/

/-- **Block-rank submodularity** ([Oum2022, Section 2, Proposition 2.1]) over any field `K`
(symmetry not required):
`M.blockRank (S₁ ∪ S₂) (T₁ ∩ T₂) + M.blockRank (S₁ ∩ S₂) (T₁ ∪ T₂) ≤
M.blockRank S₁ T₁ + M.blockRank S₂ T₂`. -/
theorem blockRank_union_inter_add_inter_union_le [Finite n] (M : Matrix m n K)
    (S₁ S₂ : Set m) (T₁ T₂ : Set n) :
    M.blockRank (S₁ ∪ S₂) (T₁ ∩ T₂) + M.blockRank (S₁ ∩ S₂) (T₁ ∪ T₂) ≤
      M.blockRank S₁ T₁ + M.blockRank S₂ T₂ := by
  let hI0 : T₁ ∩ T₂ ⊆ T₁ ∪ T₂ := inter_subset_left.trans subset_union_left
  have h1 := blockRank_add_finrank_blockColKer M S₁ (inter_subset_left : T₁ ∩ T₂ ⊆ T₁)
  have h2 := blockRank_add_finrank_blockColKer M S₂ (inter_subset_right : T₁ ∩ T₂ ⊆ T₂)
  have h0 := blockRank_add_finrank_blockColKer M (S₁ ∩ S₂) hI0
  have hgr := Cslib.ForMathlib.Matrix.span_range_row_submatrix_union_left M S₁ S₂ (T₁ ∩ T₂) ▸
    Submodule.finrank_sup_add_finrank_inf_eq
      (blockRowSpan M S₁ (T₁ ∩ T₂)) (blockRowSpan M S₂ (T₁ ∩ T₂))
  have hle := Submodule.finrank_mono <| le_inf
    (blockRowSpan_mono_left M (T₁ ∩ T₂) (inter_subset_left : S₁ ∩ S₂ ⊆ S₁))
    (blockRowSpan_mono_left M (T₁ ∩ T₂) (inter_subset_right : S₁ ∩ S₂ ⊆ S₂))
  let rest {S T} (hS : S₁ ∩ S₂ ⊆ S) (hT : T ⊆ T₁ ∪ T₂) (hI : T₁ ∩ T₂ ⊆ T) :
      blockColKer M (S₁ ∩ S₂) hI0 →ₗ[K] blockColKer M S hI :=
    ((LinearMap.funLeft K K (inclusion hT)).domRestrict _).codRestrict _ fun v =>
      ⟨blockRowSpan_mono_left M _ hS
        ((M.span_range_row_submatrix_eq_map (S₁ ∩ S₂) hT).symm ▸ mem_map_of_mem v.property.1 :
          _ ∈ span K _), v.property.2⟩
  have hK := (LinearMap.finrank_le_finrank_of_injective
    (f := (rest inter_subset_left subset_union_left inter_subset_left).prod
      (rest inter_subset_right subset_union_right inter_subset_right))
    fun u v h => Subtype.ext <| funext fun ⟨j, hj⟩ => hj.elim
      (fun hj => congrFun (congrArg (fun p => p.1.val) h) ⟨j, hj⟩)
      (fun hj => congrFun (congrArg (fun p => p.2.val) h) ⟨j, hj⟩)).trans_eq Module.finrank_prod
  change M.blockRank (S₁ ∪ S₂) (T₁ ∩ T₂) + _ =
    M.blockRank S₁ (T₁ ∩ T₂) + M.blockRank S₂ (T₁ ∩ T₂) at hgr
  change M.blockRank (S₁ ∩ S₂) (T₁ ∩ T₂) ≤ _ at hle
  omega

/-- **Cut-rank submodularity** ([OumSurvey2016, Sections 2.1 & 2.3]; cf. [Oum2005]) for any
(possibly asymmetric) square matrix `M` over a field `K`. -/
theorem cutRank_submodular [Finite ι] (M : Matrix ι ι K) (X Y : Set ι) :
    M.cutRank (X ∪ Y) + M.cutRank (X ∩ Y) ≤ M.cutRank X + M.cutRank Y := by
  simpa only [cutRank, compl_union, compl_inter] using
    blockRank_union_inter_add_inter_union_le M X Y Xᶜ Yᶜ

/-- **Posimodularity** of cut-rank for symmetric matrices:
`M.cutRank (X \ Y) + M.cutRank (Y \ X) ≤ M.cutRank X + M.cutRank Y`. -/
theorem IsSymm.cutRank_sdiff_add_sdiff_le [Finite ι] {M : Matrix ι ι K} (hM : M.IsSymm)
    (X Y : Set ι) :
    M.cutRank (X \ Y) + M.cutRank (Y \ X) ≤ M.cutRank X + M.cutRank Y := by
  have hsub := cutRank_submodular M X Yᶜ
  rw [hM.cutRank_compl Y, ← hM.cutRank_compl (X ∪ Yᶜ), compl_union, compl_compl, inter_comm,
    ← sdiff_eq, ← sdiff_eq] at hsub
  omega

/-! ### Normalization, ground-set caps, and vertex-addition unit increment -/

/-- The cut-rank of the empty set is `0`. -/
@[simp]
theorem cutRank_empty [Finite ι] (M : Matrix ι ι K) : M.cutRank ∅ = 0 :=
  Nat.eq_zero_of_le_zero <| by simpa only [ncard_empty] using M.cutRank_le_ncard ∅

/-- The cut-rank of the full ground set is `0`. -/
@[simp]
theorem cutRank_univ [Finite ι] (M : Matrix ι ι K) : M.cutRank Set.univ = 0 := by
  rw [← M.cutRank_transpose_compl Set.univ, compl_univ, cutRank_empty Mᵀ]

/-- The cut-rank of `X` is at most the size of its complement `Xᶜ`. -/
theorem cutRank_le_ncard_compl [Finite ι] (M : Matrix ι ι K) (X : Set ι) :
    M.cutRank X ≤ Xᶜ.ncard :=
  M.cutRank_transpose_compl X ▸ Mᵀ.cutRank_le_ncard Xᶜ

/-- Tautological `|ι| / 2` cut-rank cap on any finite ground set `ι`. -/
theorem two_mul_cutRank_le_card [Fintype ι] (M : Matrix ι ι K) (X : Set ι) :
    2 * M.cutRank X ≤ Fintype.card ι :=
  (two_mul (M.cutRank X) ▸
    Nat.add_le_add (M.cutRank_le_ncard X) (cutRank_le_ncard_compl M X)).trans_eq <|
    (ncard_add_ncard_compl X).trans Nat.card_eq_fintype_card

/-- Pairwise disjoint blocks contained in `I` have cut-rank sum at most `|I|` (even when `M` is
the adjacency matrix of a larger `(N + S)`-vertex DAG). -/
theorem sum_cutRank_le_card_of_subset [Finite ι] (M : Matrix ι ι K) {α : Type*} (s : Finset α)
    (P : α → Finset ι) (I : Finset ι) (hd : (s : Set α).PairwiseDisjoint P)
    (hs : ∀ j ∈ s, P j ⊆ I) :
    ∑ j ∈ s, M.cutRank (P j : Set ι) ≤ I.card := by
  classical
  exact ((Finset.sum_le_sum fun j _ =>
      Set.ncard_coe_finset (P j) ▸ M.cutRank_le_ncard (P j : Set ι)).trans_eq
    (Finset.card_biUnion hd).symm).trans (Finset.card_le_card (Finset.biUnion_subset.mpr hs))

/-- Pairwise disjoint subsets of `ι` have cut-rank sum at most `|ι|`. -/
theorem sum_cutRank_le_card [Fintype ι] (M : Matrix ι ι K) {α : Type*} (s : Finset α)
    (P : α → Finset ι) (hd : (s : Set α).PairwiseDisjoint P) :
    ∑ j ∈ s, M.cutRank (P j : Set ι) ≤ Fintype.card ι :=
  sum_cutRank_le_card_of_subset M s P Finset.univ hd fun _ _ => Finset.subset_univ _

/-- Deleting a vertex (`none : Option ι`) does not increase cut-rank. -/
theorem cutRank_submatrix_some_le [Finite ι] (M : Matrix (Option ι) (Option ι) K)
    (X : Set (Option ι)) :
    (M.submatrix some some).cutRank (some ⁻¹' X) ≤ M.cutRank X :=
  (M.blockRank_submatrix (Option.some_injective ι) (Option.some_injective ι) _ _).trans_le <|
    M.blockRank_mono (image_preimage_subset _ _) (preimage_compl ▸ image_preimage_subset _ _)

/-- Adding one vertex (`none : Option ι`) increases cut-rank by at most `1`, regardless of its
fan-in or incident edges (gate-semantics blindness of graph adjacency cut-rank). -/
theorem cutRank_le_cutRank_submatrix_some_add_one [Finite ι] (M : Matrix (Option ι) (Option ι) K)
    (X : Set (Option ι)) :
    M.cutRank X ≤ (M.submatrix some some).cutRank (some ⁻¹' X) + 1 := by
  have hmem {N : Matrix (Option ι) (Option ι) K} {S : Set (Option ι)} (h : none ∈ S) :
      N.cutRank S ≤ (N.submatrix some some).cutRank (some ⁻¹' S) + 1 := by
    rw [cutRank, cutRank, N.blockRank_submatrix (Option.some_injective ι) (Option.some_injective ι),
      ← preimage_compl, (image_preimage_eq_iff (f := some) (s := Sᶜ)).mpr fun x (hx : x ∉ S) =>
        Option.ne_none_iff_exists.mp fun e => hx (e ▸ h)]
    exact (N.blockRank_le_add_ncard_sdiff Sᶜ).trans <| Nat.add_le_add_left
      ((ncard_le_ncard (s := S \ (some '' (some ⁻¹' S))) (t := {none}) fun x hx =>
        Option.eq_none_iff_forall_some_ne.mpr fun a ha =>
          hx.2 ⟨a, show some a ∈ S from ha.symm ▸ hx.1, ha⟩).trans_eq (ncard_singleton none)) _
  exact (Classical.em (none ∈ X)).elim hmem fun h => by
    rw [← M.cutRank_transpose_compl, ← (M.submatrix some some).cutRank_transpose_compl,
      transpose_submatrix, ← preimage_compl]
    exact hmem h

/-! ### Bipartite block decomposition and systematic matroid connectivity -/

/-- Exact cut-rank decomposition of a block off-diagonal (bipartite) matrix `fromBlocks 0 B C 0`. -/
theorem cutRank_fromBlocks_zero [Finite m] [Finite n] (B : Matrix m n K) (C : Matrix n m K)
    (A : Set (m ⊕ n)) :
    (fromBlocks (0 : Matrix m m K) B C (0 : Matrix n n K)).cutRank A =
      B.blockRank (Sum.inl ⁻¹' A) (Sum.inr ⁻¹' Aᶜ) +
        C.blockRank (Sum.inr ⁻¹' A) (Sum.inl ⁻¹' Aᶜ) := by
  set M := fromBlocks (0 : Matrix m m K) B C (0 : Matrix n n K)
  set S₁ := Sum.inl '' (Sum.inl ⁻¹' A)
  set S₂ := Sum.inr '' (Sum.inr ⁻¹' A)
  have hA : A = S₁ ∪ S₂ := Set.ext fun x => by cases x <;> simp [S₁, S₂]
  have h0₁ : ∀ i ∈ S₁, ∀ j ∈ Aᶜ, j ∉ Sum.inr '' (Sum.inr ⁻¹' Aᶜ) → M i j = 0 :=
    fun _ ⟨_, _, h⟩ j hj hj' => h ▸ match j with | .inl _ => rfl | .inr _ => absurd ⟨_, hj, rfl⟩ hj'
  have h0₂ : ∀ i ∈ S₂, ∀ j ∈ Aᶜ, j ∉ Sum.inl '' (Sum.inl ⁻¹' Aᶜ) → M i j = 0 :=
    fun _ ⟨_, _, h⟩ j hj hj' => h ▸ match j with | .inl _ => absurd ⟨_, hj, rfl⟩ hj' | .inr _ => rfl
  have hB := (blockRank_eq_of_eq_zero_off M S₁ (image_preimage_subset _ _) h0₁).trans
    (M.blockRank_submatrix Sum.inl_injective Sum.inr_injective _ _).symm
  have hC := (blockRank_eq_of_eq_zero_off M S₂ (image_preimage_subset _ _) h0₂).trans
    (M.blockRank_submatrix Sum.inr_injective Sum.inl_injective _ _).symm
  refine le_antisymm ?_ <| hB ▸ hC ▸ M.add_blockRank_le_of_disjoint
    (T₁ := Sum.inr '' (Sum.inr ⁻¹' Aᶜ)) (T₂ := Sum.inl '' (Sum.inl ⁻¹' Aᶜ))
    (image_preimage_subset _ _) (image_preimage_subset _ _)
    (Set.disjoint_left.mpr fun _ ⟨_, _, h1⟩ ⟨_, _, h2⟩ => by cases h1.trans h2.symm) h0₁ h0₂
  have hsup :=
    Submodule.finrank_add_le_finrank_add_finrank (blockRowSpan M S₁ Aᶜ) (blockRowSpan M S₂ Aᶜ)
  rwa [← Cslib.ForMathlib.Matrix.span_range_row_submatrix_union_left M, ← hA, ← blockRank,
    ← blockRank, ← blockRank, hB, hC] at hsup

/-- Column-space rank of a subset `S` of columns of `H : Matrix m n K`. -/
noncomputable def colRank (H : Matrix m n K) (S : Set n) : ℕ :=
  H.blockRank Set.univ S

/-- Linear matroid connectivity `λ_H(S) = rk(S) + rk(Sᶜ) - rk(univ)` of `H : Matrix m n K`. -/
noncomputable def colConnectivity (H : Matrix m n K) (S : Set n) : ℕ :=
  colRank H S + colRank H Sᶜ - colRank H Set.univ

/-- Column-space connectivity is symmetric under complementation. -/
theorem colConnectivity_compl (H : Matrix m n K) (S : Set n) :
    colConnectivity H Sᶜ = colConnectivity H S := by
  simp only [colConnectivity, compl_compl, add_comm]

/-- Column-space rank is submodular on subsets of columns. -/
theorem colRank_submodular [Finite m] [Finite n] (H : Matrix m n K) (X Y : Set n) :
    colRank H (X ∪ Y) + colRank H (X ∩ Y) ≤ colRank H X + colRank H Y := by
  simpa only [colRank, inter_self, union_self, blockRank_transpose] using
    blockRank_union_inter_add_inter_union_le Hᵀ X Y Set.univ Set.univ

/-- Column-space connectivity is submodular on subsets of columns over every field `K`. -/
theorem colConnectivity_submodular [Finite m] [Finite n] (H : Matrix m n K) (X Y : Set n) :
    colConnectivity H (X ∪ Y) + colConnectivity H (X ∩ Y) ≤
      colConnectivity H X + colConnectivity H Y := by
  have hsub1 := colRank_submodular H X Y
  have hsub2 := colRank_submodular H Xᶜ Yᶜ
  rw [← compl_inter, ← compl_union] at hsub2
  have hcov (S : Set n) : colRank H Set.univ ≤ colRank H S + colRank H Sᶜ := by
    have h0 : colRank H ∅ = 0 := Nat.eq_zero_of_le_zero <|
      ncard_empty _ ▸ H.blockRank_transpose Set.univ ∅ ▸ Hᵀ.blockRank_le_ncard ∅ Set.univ
    simpa only [union_compl_self, inter_compl_self, h0, add_zero] using colRank_submodular H S Sᶜ
  have ⟨_, _⟩ := And.intro (hcov (X ∪ Y)) (hcov (X ∩ Y))
  simp only [colConnectivity]
  omega

private theorem finrank_blockColKer_fromCols_one [Finite m] [DecidableEq m]
    (B : Matrix m n K) (A : Set (m ⊕ n)) :
    finrank K (blockColKer (fromCols (1 : Matrix m m K) B)ᵀ A
      (subset_univ (Sum.inl ⁻¹' A)ᶜ)) = (Sum.inl ⁻¹' A).ncard := by
  classical
  set Y : Set m := Sum.inl ⁻¹' A
  let π := LinearMap.funLeft K K (inclusion (subset_univ Yᶜ))
  have := Fintype.ofFinite m
  have := Fintype.ofFinite (Yᶜ : Set m)
  have hle : LinearMap.ker π ≤ blockRowSpan (fromCols (1 : Matrix m m K) B)ᵀ A Set.univ :=
    fun v hv => pi_eq_sum_univ v ▸ Submodule.sum_mem _ fun ⟨k, _⟩ _ =>
      (Classical.em (k ∈ Y)).elim
        (fun hk => Submodule.smul_mem _ _ <| subset_span ⟨⟨.inl k, hk⟩, funext fun ⟨j, _⟩ => by
          simp [Matrix.one_apply, eq_comm]⟩)
        fun hk => by
          rw [show v ⟨k, trivial⟩ = 0 from congrFun (LinearMap.mem_ker.mp hv) ⟨k, hk⟩, zero_smul]
          exact Submodule.zero_mem _
  have hrn := LinearMap.finrank_range_add_finrank_ker π
  rw [LinearMap.range_eq_top.mpr (Set.inclusion_injective _).surjective_comp_right,
    finrank_top] at hrn
  simp only [Module.finrank_pi, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ncard_univ] at hrn
  have := ncard_add_ncard_compl Y
  rw [blockColKer, inf_eq_right.mpr hle]
  omega

/-- Column-space rank of `A ⊆ m ⊕ n` in the systematic matrix `[I_m | B]` equals
`|inl ⁻¹' A| + B.blockRank (inl ⁻¹' Aᶜ) (inr ⁻¹' A)`. -/
theorem colRank_fromCols_one [Finite m] [Finite n] [DecidableEq m]
    (B : Matrix m n K) (A : Set (m ⊕ n)) :
    colRank (fromCols (1 : Matrix m m K) B) A =
      (Sum.inl ⁻¹' A).ncard + B.blockRank (Sum.inl ⁻¹' Aᶜ) (Sum.inr ⁻¹' A) := by
  set H := fromCols (1 : Matrix m m K) B
  have hspan : blockRowSpan Hᵀ A (Sum.inl ⁻¹' A)ᶜ =
      blockRowSpan Bᵀ (Sum.inr ⁻¹' A) (Sum.inl ⁻¹' A)ᶜ := le_antisymm
    (span_le.mpr fun _ ⟨⟨x, hm⟩, h⟩ => h ▸ match x, hm with
      | .inl i, hm => (funext fun ⟨k, hk⟩ => Matrix.one_apply_ne fun (e : k = i) => hk (e ▸ hm) :
          (Hᵀ.submatrix ((↑) : A → m ⊕ n) ((↑) : ↥(Sum.inl ⁻¹' A)ᶜ → m)).row ⟨.inl i, hm⟩ = 0) ▸
          Submodule.zero_mem _
      | .inr j, hm => subset_span ⟨⟨j, hm⟩, rfl⟩)
    (span_le.mpr fun _ ⟨j, h⟩ => h ▸ subset_span ⟨⟨.inr j, j.property⟩, rfl⟩)
  rw [colRank, ← H.blockRank_transpose, ← blockRank_add_finrank_blockColKer Hᵀ A (subset_univ _),
    finrank_blockColKer_fromCols_one, add_comm, ← B.blockRank_transpose]
  exact congrArg (fun V : Submodule K _ => (Sum.inl ⁻¹' A).ncard + finrank K V) hspan

/-- **Systematic matroid connectivity equals bipartite cut-rank** ([Oum2022, Section 1, p. 3];
originally introduced for binary matroids in [Oum2005]) over every field `K`: the unshifted linear
matroid connectivity of `[I_m | B]` equals the cut-rank of `fromBlocks 0 B Bᵀ 0`. -/
theorem colConnectivity_fromCols_one_eq_cutRank [Finite m] [Finite n] [DecidableEq m]
    (B : Matrix m n K) (A : Set (m ⊕ n)) :
    colConnectivity (fromCols (1 : Matrix m m K) B) A =
      (fromBlocks (0 : Matrix m m K) B Bᵀ (0 : Matrix n n K)).cutRank A := by
  have h0 := Nat.eq_zero_of_le_zero (ncard_empty _ ▸ B.blockRank_le_ncard ∅ (Set.univ : Set n))
  have hcard : (Sum.inl ⁻¹' A).ncard + (Sum.inl ⁻¹' Aᶜ).ncard = (Set.univ : Set m).ncard :=
    (ncard_add_ncard_compl (Sum.inl ⁻¹' A)).trans (ncard_univ m).symm
  rw [colConnectivity, colRank_fromCols_one, colRank_fromCols_one, colRank_fromCols_one,
    compl_univ, preimage_empty, preimage_univ, preimage_univ, h0, add_zero, compl_compl,
    cutRank_fromBlocks_zero, B.blockRank_transpose]
  omega

end Cslib.ForMathlib.Matrix
