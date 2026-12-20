/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.ExtendBlock
public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
import CslibFrontier.Tactic.SumRing

/-!
# Block ranks and cut ranks

The *block rank* `M.blockRank S T` of a matrix `M` over a field is the rank of its block with rows
in the set `S` and columns in the set `T`: the dimension of the span of the rows of
`M.submatrix (↑) (↑)`. It agrees with `Matrix.rank` of that submatrix (`Matrix.blockRank_eq_rank`)
but needs no `Fintype` instance on the sets.

The *cut rank* `M.cutRank X` of a square matrix is the block rank of the rows in `X` and the
columns outside `X`. For the adjacency matrix of a graph over `𝔽₂` this is the cut rank of `X` in
the graph [Oum][Oum2005]; here it measures how far a quadratic form is from splitting
across the cut. A quadratic form `v ⬝ᵥ Q *ᵥ v` on a vector glued from a part `u` on `X` and a part
`w` off `X` is a form in `u`, plus a form in `w`, plus the pairing `u ⬝ᵥ C *ᵥ w` of the block `C`
of the polar matrix `Q + Qᵀ` with rows `X` and columns off `X`
(`Matrix.dotProduct_mulVec_self_eq_add`). A matrix that carries a block `R` on rows `f` and
columns `g` and vanishes elsewhere (`Matrix.extendBlock`) has the bilinear form of `R` as its
quadratic form (`Matrix.dotProduct_mulVec_eq_of_submatrix`).

Block ranks grow with the block, drop by at most one per deleted row, are invariant under
transposition and injective relabelling, and add over blocks whose rows live on disjoint sets of
columns. Cut ranks of a symmetric matrix are symmetric under complementation.

## Main definitions

* `Matrix.blockRank`: the block rank `M.blockRank S T`, the rank of the block of `M` with rows `S`
  and columns `T`.
* `Matrix.cutRank`: the cut rank `M.cutRank X`, the rank of the block of `M` with rows `X` and
  columns `Xᶜ`.

## Main results

* `Matrix.blockRank_eq_rank`: block ranks are ranks of submatrices.
* `Matrix.blockRank_mono`, `Matrix.blockRank_le_add_ncard_sdiff`, `Matrix.blockRank_transpose`,
  `Matrix.blockRank_submatrix`, `Matrix.add_blockRank_le_of_disjoint`: the algebra of block ranks.
* `Matrix.cutRank_le_add_ncard_sdiff`, `Matrix.IsSymm.cutRank_compl`,
  `Matrix.cutRank_biUnion_le_sum`: the algebra of cut ranks.
* `Matrix.dotProduct_mulVec_self_eq_add`: a quadratic form across a cut.

## References

* [S. Oum, *Rank-width and vertex-minors*][Oum2005]
-/

@[expose] public section

namespace Matrix

open Module Set Submodule

variable {m n m' n' ι K : Type*} [Field K]

/-- The rank of the block of `M` with rows in `S` and columns in `T`: the dimension of the span of
the rows of the block. It equals `Matrix.rank` of the submatrix (`Matrix.blockRank_eq_rank`) but
needs no `Fintype` instance on `T`. -/
noncomputable def blockRank (M : Matrix m n K) (S : Set m) (T : Set n) : ℕ :=
  finrank K (span K (range (M.submatrix ((↑) : S → m) ((↑) : T → n)).row))

/-- The *cut rank* of a square matrix `M` at a set `X` of indices: the rank of the block of `M` with
rows in `X` and columns outside `X`. -/
noncomputable def cutRank (M : Matrix ι ι K) (X : Set ι) : ℕ :=
  M.blockRank X Xᶜ

section BlockRank

variable (M : Matrix m n K)

/-- Block ranks are ranks of submatrices. -/
theorem blockRank_eq_rank [Finite m] (S : Set m) (T : Set n) [Finite T] :
    M.blockRank S T = (M.submatrix ((↑) : S → m) ((↑) : T → n)).rank :=
  finrank_span_range_row _

/-- Restricting the columns of a block maps its row space onto the row space of the smaller
block. -/
theorem span_range_row_submatrix_eq_map (S : Set m) {T T' : Set n} (h : T' ⊆ T) :
    span K (range (M.submatrix ((↑) : S → m) ((↑) : T' → n)).row) =
      (span K (range (M.submatrix ((↑) : S → m) ((↑) : T → n)).row)).map
        (LinearMap.funLeft K K (inclusion h)) := by
  rw [Submodule.map_span, ← range_comp]
  rfl

/-- The row space of a block over a union of row sets is the supremum of the two row spaces. -/
theorem _root_.Cslib.ForMathlib.Matrix.span_range_row_submatrix_union_left
    (S₁ S₂ : Set m) (T : Set n) :
    span K (range (M.submatrix ((↑) : ↥(S₁ ∪ S₂) → m) ((↑) : T → n)).row) =
      span K (range (M.submatrix ((↑) : S₁ → m) ((↑) : T → n)).row) ⊔
        span K (range (M.submatrix ((↑) : S₂ → m) ((↑) : T → n)).row) := by
  rw [← span_union]
  exact congrArg (span K) <| Set.ext fun _ =>
    ⟨fun ⟨⟨i, h⟩, e⟩ => h.imp (⟨⟨i, ·⟩, e⟩) (⟨⟨i, ·⟩, e⟩),
     fun h => h.elim (fun ⟨i, e⟩ => ⟨⟨i, .inl i.property⟩, e⟩)
       (fun ⟨i, e⟩ => ⟨⟨i, .inr i.property⟩, e⟩)⟩

/-- Deleting columns does not increase the rank of a block. -/
theorem blockRank_mono_right [Finite n] (S : Set m) {T T' : Set n} (h : T' ⊆ T) :
    M.blockRank S T' ≤ M.blockRank S T := by
  rw [blockRank, blockRank, M.span_range_row_submatrix_eq_map S h]
  exact Submodule.finrank_map_le _ _

/-- Deleting rows does not increase the rank of a block. -/
theorem blockRank_mono_left [Finite n] {S S' : Set m} (T : Set n) (h : S' ⊆ S) :
    M.blockRank S' T ≤ M.blockRank S T :=
  Submodule.finrank_mono <| span_mono fun _ ⟨i, hi⟩ => ⟨⟨i, h i.property⟩, hi⟩

/-- A sub-block has at most the rank of the block. -/
theorem blockRank_mono [Finite n] {S S' : Set m} {T T' : Set n} (hS : S' ⊆ S) (hT : T' ⊆ T) :
    M.blockRank S' T' ≤ M.blockRank S T :=
  (M.blockRank_mono_right S' hT).trans (M.blockRank_mono_left T hS)

/-- The rank of a block is at most the number of its rows. -/
theorem blockRank_le_ncard [Finite m] (S : Set m) (T : Set n) : M.blockRank S T ≤ S.ncard := by
  have := Fintype.ofFinite S
  exact (finrank_range_le_card _).trans_eq
    (Nat.card_eq_fintype_card.symm.trans (Nat.card_coe_set_eq S))

private theorem blockRank_union_left_le [Finite n] (S₁ S₂ : Set m) (T : Set n) :
    M.blockRank (S₁ ∪ S₂) T ≤ M.blockRank S₁ T + M.blockRank S₂ T := by
  rw [blockRank, blockRank, blockRank,
    Cslib.ForMathlib.Matrix.span_range_row_submatrix_union_left M S₁ S₂ T]
  exact Submodule.finrank_add_le_finrank_add_finrank _ _

/-- Deleting the rows outside `S'` lowers the rank of a block by at most their number. -/
theorem blockRank_le_add_ncard_sdiff [Finite m] [Finite n] {S S' : Set m} (T : Set n) :
    M.blockRank S T ≤ M.blockRank S' T + (S \ S').ncard :=
  (M.blockRank_mono_left T (Set.union_sdiff_self.symm ▸ Set.subset_union_right)).trans <|
    (M.blockRank_union_left_le S' (S \ S') T).trans
      (Nat.add_le_add_left (M.blockRank_le_ncard (S \ S') T) _)

/-- Blocks that agree entrywise have the same rank. -/
theorem blockRank_congr {M M' : Matrix m n K} {S : Set m} {T : Set n}
    (h : ∀ i ∈ S, ∀ j ∈ T, M i j = M' i j) : M.blockRank S T = M'.blockRank S T := by
  rw [blockRank, blockRank, show M.submatrix ((↑) : S → m) ((↑) : T → n) = M'.submatrix (↑) (↑) from
    Matrix.ext fun i j => h i i.property j j.property]

/-- Row rank equals column rank: transposing a matrix transposes its blocks. -/
theorem blockRank_transpose [Finite m] [Finite n] (S : Set m) (T : Set n) :
    Mᵀ.blockRank T S = M.blockRank S T := by
  rw [blockRank_eq_rank, blockRank_eq_rank, ← transpose_submatrix, rank_transpose]

/-- Relabelling the rows and columns injectively does not change the rank of a block. -/
theorem blockRank_submatrix {f : m' → m} {g : n' → n} (hf : Function.Injective f)
    (hg : Function.Injective g) (S : Set m') (T : Set n') :
    (M.submatrix f g).blockRank S T = M.blockRank (f '' S) (g '' T) := by
  let L := LinearEquiv.funCongrLeft K K (Equiv.Set.image g T hg)
  rw [blockRank, blockRank, ← L.finrank_map_eq, ← span_image, ← range_comp,
    ← (Equiv.Set.image f S hf).surjective.range_comp]
  rfl

/-- **Blocks on disjoint columns.** If, among the columns `T`, the rows of `S₁` vanish outside
`T₁` and the rows of `S₂` vanish outside `T₂`, where `T₁` and `T₂` are disjoint, then the ranks of
the blocks `S₁ × T` and `S₂ × T` add up to at most the rank of the block `S × T`. -/
theorem add_blockRank_le_of_disjoint [Finite n] {S S₁ S₂ : Set m} {T T₁ T₂ : Set n}
    (h₁ : S₁ ⊆ S) (h₂ : S₂ ⊆ S) (hT : Disjoint T₁ T₂)
    (hM₁ : ∀ i ∈ S₁, ∀ j ∈ T, j ∉ T₁ → M i j = 0)
    (hM₂ : ∀ i ∈ S₂, ∀ j ∈ T, j ∉ T₂ → M i j = 0) :
    M.blockRank S₁ T + M.blockRank S₂ T ≤ M.blockRank S T := by
  set V₁ := span K (range (M.submatrix ((↑) : S₁ → m) ((↑) : T → n)).row)
  set V₂ := span K (range (M.submatrix ((↑) : S₂ → m) ((↑) : T → n)).row)
  have hsub {A : Set m} {B : Set n} (hM : ∀ i ∈ A, ∀ j ∈ T, j ∉ B → M i j = 0) :
      span K (range (M.submatrix ((↑) : A → m) ((↑) : T → n)).row) ≤
        Submodule.pi {j : T | (j : n) ∉ B} fun _ => ⊥ :=
    span_le.mpr fun _ ⟨i, h⟩ j hj => h ▸ hM i i.property j j.property hj
  have hinf : V₁ ⊓ V₂ = ⊥ := eq_bot_iff.mpr fun v ⟨hv₁, hv₂⟩ => funext fun j =>
    (Classical.em ((j : n) ∈ T₁)).elim (fun hj => hsub hM₂ hv₂ j (hT.notMem_of_mem_left hj))
      (hsub hM₁ hv₁ j)
  rw [blockRank, blockRank, ← Submodule.finrank_sup_add_finrank_inf_eq V₁ V₂, hinf, finrank_bot,
    add_zero]
  exact Submodule.finrank_mono <| sup_le (span_mono fun _ ⟨i, h⟩ => ⟨⟨i, h₁ i.property⟩, h⟩)
    (span_mono fun _ ⟨i, h⟩ => ⟨⟨i, h₂ i.property⟩, h⟩)

end BlockRank

section CutRank

variable (M : Matrix ι ι K)

/-- Cut ranks are ranks of submatrices. -/
theorem cutRank_eq_rank [Finite ι] (X : Set ι) :
    M.cutRank X = (M.submatrix ((↑) : X → ι) ((↑) : ↥Xᶜ → ι)).rank :=
  M.blockRank_eq_rank X Xᶜ

/-- Passing from `X` to a subset `D` lowers the cut rank by at most `|X \ D|`. -/
theorem cutRank_le_add_ncard_sdiff [Finite ι] {D X : Set ι} (h : D ⊆ X) :
    M.cutRank X ≤ M.cutRank D + (X \ D).ncard :=
  (M.blockRank_le_add_ncard_sdiff _).trans
    (Nat.add_le_add_right (M.blockRank_mono_right D (compl_subset_compl.mpr h)) _)

/-- Passing from `X` to a subset `D` lowers the cut rank by at most `|X| - |D|`:
`|D| + ρ(X) ≤ ρ(D) + |X|`. -/
theorem ncard_add_cutRank_le_of_subset [Finite ι] {D X : Set ι} (h : D ⊆ X) :
    D.ncard + M.cutRank X ≤ M.cutRank D + X.ncard :=
  (Nat.add_le_add_left (M.cutRank_le_add_ncard_sdiff h) _).trans_eq <| by
    rw [add_left_comm, add_comm D.ncard, ncard_sdiff_add_ncard_of_subset h]

/-- The cut rank of the transpose at the complement is the cut rank. -/
theorem cutRank_transpose_compl [Finite ι] (X : Set ι) : Mᵀ.cutRank Xᶜ = M.cutRank X := by
  rw [cutRank, cutRank, compl_compl, blockRank_transpose]

/-- The cut rank of a symmetric matrix is symmetric under complementation. -/
theorem IsSymm.cutRank_compl [Finite ι] {M : Matrix ι ι K} (hM : M.IsSymm) (X : Set ι) :
    M.cutRank Xᶜ = M.cutRank X :=
  (congrArg (·.cutRank Xᶜ) hM.eq.symm).trans (M.cutRank_transpose_compl X)

/-- The cut rank is at most the size of the set. -/
theorem cutRank_le_ncard [Finite ι] (X : Set ι) : M.cutRank X ≤ X.ncard :=
  M.blockRank_le_ncard X Xᶜ

private theorem blockRank_biUnion_left_le {m n α : Type*} [Finite n] (M : Matrix m n K)
    (s : Finset α) (S : α → Set m) (T : Set n) :
    M.blockRank (⋃ i ∈ s, S i) T ≤ ∑ i ∈ s, M.blockRank (S i) T := by
  classical
  induction s using Finset.induction with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, Finset.sum_empty]
    rw [blockRank, Set.range_eq_empty, Submodule.span_empty, finrank_bot]
  | insert i s' his ih =>
    rw [Finset.sum_insert his, Finset.set_biUnion_insert]
    exact (M.blockRank_union_left_le (S i) _ T).trans (Nat.add_le_add_left ih _)

/-- Union subadditivity of `Matrix.cutRank` over finite families of index sets. -/
theorem cutRank_biUnion_le_sum [Finite ι] {α : Type*} (s : Finset α) (S : α → Set ι) :
    M.cutRank (⋃ i ∈ s, S i) ≤ ∑ i ∈ s, M.cutRank (S i) :=
  (blockRank_biUnion_left_le M s S _).trans <| Finset.sum_le_sum fun _ hi =>
    M.blockRank_mono_right _ <| compl_subset_compl.mpr <| subset_biUnion_of_mem hi

end CutRank

/-! ### Quadratic forms across a cut -/

/-- **A quadratic form across a cut.** For a set `X` of indices, the quadratic form
`v ⬝ᵥ Q *ᵥ v` is the form of the block `Q` on `X × X` at the part of `v` on `X`, plus the form of
the block on `Xᶜ × Xᶜ` at the part of `v` off `X`, plus the pairing of the two parts through the
block of the polar matrix `Q + Qᵀ` with rows `X` and columns `Xᶜ`. -/
theorem dotProduct_mulVec_self_eq_add {R : Type*} [CommRing R] [Fintype ι] (Q : Matrix ι ι R)
    (X : Set ι) [DecidablePred (· ∈ X)] (v : ι → R) :
    v ⬝ᵥ Q *ᵥ v =
      X.domRestrict v ⬝ᵥ Q.submatrix ((↑) : X → ι) ((↑) : X → ι) *ᵥ X.domRestrict v +
        Xᶜ.domRestrict v ⬝ᵥ Q.submatrix ((↑) : ↥Xᶜ → ι) ((↑) : ↥Xᶜ → ι) *ᵥ Xᶜ.domRestrict v +
          X.domRestrict v ⬝ᵥ (Q + Qᵀ).submatrix ((↑) : X → ι) ((↑) : ↥Xᶜ → ι) *ᵥ
            Xᶜ.domRestrict v := by
  -- Split every sum over `ι` into the indices in `X` and those outside.
  have hsplit (f : ι → R) : ∑ i, f i = ∑ i : X, f i + ∑ i : ↥Xᶜ, f i :=
    (Fintype.sum_subtype_add_sum_subtype (· ∈ X) f).symm
  sum_ring [dotProduct, mulVec, hsplit, submatrix_apply, Matrix.add_apply, transpose_apply,
    Set.domRestrict_apply]

end Matrix
