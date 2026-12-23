/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth, Sam McGuire
-/

module
-- upstream: candidate (Mathlib, subadditivity of matrix rank and rank factorization)

public import CslibFrontier.Init
public import Mathlib.LinearAlgebra.Dimension.LinearMap
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Subadditivity of matrix rank and rank factorization

Over a field, the column space of `A + B` lies in the sum of the column spaces of `A` and `B`, so
the rank of a sum of matrices is at most the sum of their ranks
(`Cslib.ForMathlib.Matrix.rank_add_le`). Negation does not change the rank
(`Cslib.ForMathlib.Matrix.rank_neg`), and scaling does not increase it, over any commutative
semiring with the strong rank condition (`Matrix.rank_smul_le`). The natural matrix rank also
agrees with the cardinal rank of `Matrix.toLin'` (`Matrix.natCast_rank_eq_rank_toLin'`), and a
matrix of rank `r` factors through `r`-dimensional space (`Matrix.exists_eq_mul_rank`).

## Main results

* `Cslib.ForMathlib.Matrix.rank_add_le`, `Matrix.rank_sub_le`: rank is subadditive.
* `Matrix.rank_fromBlocks_zero_zero`: the rank of a block-diagonal rectangular matrix is the
  sum of the ranks of its diagonal blocks.
* `Matrix.card_le_rank_of_submatrix_eq_diagonal`: a diagonal submatrix with nonzero diagonal
  bounds the rank from below.
* `Cslib.ForMathlib.Matrix.card_le_rank_of_diagonal_block` and
  `Cslib.ForMathlib.Matrix.rank_le_two_mul_card_of_zero_block`: rank bounds from a
  scalar diagonal block or a zero block.
* `Cslib.ForMathlib.Matrix.rank_neg`: negation preserves rank.
* `Matrix.rank_smul_le`: scaling does not increase rank.
* `Matrix.natCast_rank_eq_rank_toLin'`: the natural matrix rank agrees with linear-map rank.
* `Matrix.exists_eq_mul_rank`: rank factorization `A = C * D` through `Fin A.rank`.
* `Matrix.exists_submatrix_det_ne_zero`: existence of a nonsingular `A.rank × A.rank` minor.
* `Matrix.exists_mul_mul_eq_one_rank`: the identity of size `A.rank` factors through `A`.
* `Matrix.rank_map_of_field`: the rank over a field is invariant under a change of scalars.
* `Matrix.rank_map_le_rank_map_of_injective`: general specialization-vs.-embedding rank
  lower-semicontinuity.
* `Matrix.rank_eq_zero_iff`: only the zero matrix has rank zero.
* `Matrix.rank_submatrix_add_le_of_eq_zero`, `Matrix.rank_submatrix_add_le_of_eq_const`:
  zero-block and constant-block submatrix rank splits [NisanWigderson1995, §2].

## References

These are standard facts of linear algebra; they are used to compare the ranks of communication
matrices in [E. Kushilevitz and N. Nisan, *Communication Complexity*][KushilevitzNisan1997] and
[N. Nisan and A. Wigderson, *On Rank vs. Communication Complexity*][NisanWigderson1995].
`Matrix.natCast_rank_eq_rank_toLin'` is ported from LinearAlgebra/Rank.lean in
[S. Schlesinger, *Algebraic circuit formalizations in Complexitylib*][Schlesinger2026Algebraic].
-/

public section

namespace Cslib.ForMathlib.Matrix

open _root_.Matrix

variable {m n K : Type*} [Finite n]

/-- Negation does not change the rank of a matrix. -/
@[simp] theorem rank_neg {R : Type*} [CommRing R] (A : Matrix m n R) : (-A).rank = A.rank :=
  neg_one_smul R A ▸ rank_smul_of_mem_nonZeroDivisors A isUnit_one.neg.mem_nonZeroDivisors

variable [Field K]

/-- **Subadditivity of rank**: the rank of a sum of matrices over a field is at most the sum of
their ranks. -/
theorem rank_add_le (A B : Matrix m n K) : (A + B).rank ≤ A.rank + B.rank := by
  have := Fintype.ofFinite n
  rw [← finrank_range_mulVecLin, ← finrank_range_mulVecLin, ← finrank_range_mulVecLin,
    mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

end Cslib.ForMathlib.Matrix

namespace Matrix

variable {m n K : Type*} [Finite n]

/-- Scaling a matrix does not increase its rank, over any commutative semiring with the strong rank
condition, such as a nontrivial commutative ring: `c • A = A (c • 1)`. -/
theorem rank_smul_le {R : Type*} [CommSemiring R] [StrongRankCondition R] (c : R)
    (A : Matrix m n R) : (c • A).rank ≤ A.rank := by
  classical
  have := Fintype.ofFinite n
  simpa [Matrix.mul_smul] using rank_mul_le_left A (c • (1 : Matrix n n R))

variable [Field K]

/-- The rank of a difference of matrices over a field is at most the sum of their ranks. -/
theorem rank_sub_le (A B : Matrix m n K) : (A - B).rank ≤ A.rank + B.rank := by
  simpa [sub_eq_add_neg] using Cslib.ForMathlib.Matrix.rank_add_le A (-B)

/-- The rank of a block-diagonal matrix is the sum of the ranks of its two rectangular blocks. -/
theorem rank_fromBlocks_zero_zero {i j : Type*} [Finite j] (A : Matrix m n K) (B : Matrix i j K) :
    (fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  classical
  let := Fintype.ofFinite n
  let := Fintype.ofFinite j
  let e := LinearEquiv.sumArrowLequivProdArrow m i K K
  let f := LinearEquiv.sumArrowLequivProdArrow n j K K
  have h : e.toLinearMap.comp (fromBlocks A 0 0 B).mulVecLin =
      (A.mulVecLin.prodMap B.mulVecLin).comp f.toLinearMap := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, mulVecLin_apply, fromBlocks_mulVec, zero_mulVec,
      zero_add, add_zero]
    rfl
  rw [← finrank_range_mulVecLin, ← e.finrank_map_eq, ← LinearMap.range_comp, h,
    LinearEquiv.range_comp, LinearMap.range_prodMap, (Submodule.prodEquiv ..).finrank_eq,
    Module.finrank_prod, A.finrank_range_mulVecLin, B.finrank_range_mulVecLin]

/-- **A diagonal submatrix with nonzero diagonal bounds the rank from below**: if the rows `r` and
the columns `c` of `M` meet in a diagonal matrix with no zero on the diagonal, then there are at
most `M.rank` of them. -/
theorem card_le_rank_of_submatrix_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix m n K) (r : ι → m) (c : ι → n) {d : ι → K} (hd : ∀ i, d i ≠ 0)
    (h : M.submatrix r c = diagonal d) : Fintype.card ι ≤ M.rank := by
  classical
  simpa only [h, rank_diagonal, Fintype.card_congr (Equiv.subtypeUnivEquiv hd)] using
    rank_submatrix_le_of_finite_width M r c

/-- **Rank factorization**: a matrix with finitely many columns is the product of a matrix with
`A.rank` columns and a matrix with `A.rank` rows. The first factor lists a basis of the column
space; the second records the coordinates of each column in that basis. -/
theorem exists_eq_mul_rank (A : Matrix m n K) :
    ∃ (C : Matrix m (Fin A.rank) K) (D : Matrix (Fin A.rank) n K), A = C * D := by
  classical
  have := Module.Finite.span_of_finite K (Set.finite_range A.col)
  let b := (Module.finBasis K (Submodule.span K (Set.range A.col))).reindex
    (finCongr A.finrank_span_range_col)
  let col (j : n) : Submodule.span K (Set.range A.col) := ⟨A.col j, Submodule.subset_span ⟨j, rfl⟩⟩
  refine ⟨of fun i k => (b k : m → K) i, of fun k j => b.repr (col j) k, ?_⟩
  ext i j
  simpa only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mul_comm, Matrix.mul_apply, of_apply, Matrix.col_apply, col] using
    (congrFun (congrArg Subtype.val (b.sum_repr (col j))) i).symm

omit [Finite n] in
/-- A matrix over a field whose rank is its number of rows has a right inverse. -/
theorem exists_mul_eq_one_of_rank_eq_card [Fintype n] [Fintype m] [DecidableEq m] {A : Matrix m n K}
    (h : A.rank = Fintype.card m) : ∃ B : Matrix n m K, A * B = 1 :=
  mulVec_surjective_iff_exists_right_inverse.1 <| LinearMap.range_eq_top.1 <|
    Submodule.eq_top_of_finrank_eq
      (A.finrank_range_mulVecLin.trans (h.trans (Module.finrank_fintype_fun_eq_card K).symm))

/-- Every finite matrix `A` over a field contains an injective `A.rank × A.rank` submatrix with
nonzero determinant. -/
theorem exists_submatrix_det_ne_zero [Finite m] (A : Matrix m n K) :
    ∃ (r : Fin A.rank → m) (c : Fin A.rank → n),
      Function.Injective r ∧ Function.Injective c ∧ (A.submatrix r c).det ≠ 0 := by
  classical
  cases nonempty_fintype m
  obtain ⟨κ, c, hc, hspan_c, hli_c⟩ := exists_linearIndependent' K A.col
  let _ := @Fintype.ofFinite κ (Finite.of_injective c hc)
  have hcard_c : Fintype.card κ = A.rank :=
    (finrank_span_eq_card hli_c).symm.trans (hspan_c ▸ A.finrank_span_range_col)
  obtain ⟨μ, r, hr, hspan_r, hli_r⟩ := exists_linearIndependent' K (A.submatrix id c).row
  let _ := @Fintype.ofFinite μ (Finite.of_injective r hr)
  have hcard_r : Fintype.card μ = A.rank :=
    (finrank_span_eq_card hli_r).symm.trans <|
      (hspan_r ▸ (A.submatrix id c).finrank_span_range_row).trans <|
        (A.submatrix id c).finrank_span_range_col.symm.trans <|
          (finrank_span_eq_card hli_c).trans hcard_c
  let ec := (Fintype.equivFinOfCardEq hcard_c).symm
  let er := (Fintype.equivFinOfCardEq hcard_r).symm
  exact ⟨r ∘ er, c ∘ ec, hr.comp er.injective, hc.comp ec.injective,
    IsUnit.ne_zero ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp
      ((hli_r.comp er er.injective).map' (LinearEquiv.funCongrLeft K K ec).toLinearMap
        (LinearEquiv.ker _))))⟩

omit [Finite n] in
/-- The identity of size `A.rank` factors through `A`. Select a full-rank minor and invert it. -/
theorem exists_mul_mul_eq_one_rank [Fintype m] [Fintype n] (A : Matrix m n K) :
    ∃ (L : Matrix (Fin A.rank) m K) (R : Matrix n (Fin A.rank) K), L * A * R = 1 := by
  classical
  obtain ⟨r, c, _, _, h⟩ := A.exists_submatrix_det_ne_zero
  refine ⟨(1 : Matrix m m K).submatrix r (Equiv.refl m),
    (1 : Matrix n n K).submatrix (Equiv.refl n) c * (A.submatrix r c)⁻¹, ?_⟩
  rw [← Matrix.mul_assoc, one_submatrix_mul, mul_submatrix_one]
  exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)

/-- Changing scalars along a ring homomorphism preserves the rank of a matrix over a field.
The factorizations of `A` through its rank and of the identity of that size through `A` both
survive the change of scalars. -/
theorem rank_map_of_field [Finite m] {L : Type*} [CommSemiring L] [StrongRankCondition L]
    (f : K →+* L) (A : Matrix m n K) : (A.map f).rank = A.rank := by
  let := Fintype.ofFinite m
  let := Fintype.ofFinite n
  refine le_antisymm ?_ ?_
  · obtain ⟨C, D, h⟩ := A.exists_eq_mul_rank
    have he : A.map f = C.map f * D.map f := by rw [← Matrix.map_mul, ← h]
    rw [he]
    exact (rank_mul_le_left _ _).trans ((rank_le_card_width _).trans_eq (Fintype.card_fin _))
  · obtain ⟨P, Q, h⟩ := A.exists_mul_mul_eq_one_rank
    have he : P.map f * A.map f * Q.map f = 1 := by
      rw [← Matrix.map_mul, ← Matrix.map_mul, h, Matrix.map_one _ f.map_zero f.map_one]
    simpa only [he, rank_one, Fintype.card_fin] using
      (rank_mul_le_left (P.map f * A.map f) (Q.map f)).trans (rank_mul_le_right _ _)

/-- **General matrix-rank lower-semicontinuity:** for any finite matrix `M` over a commutative
ring `R`, any specialization `φ : R →+* K` to a field `K`, and any injective ring homomorphism
`ψ : R →+* L` into a field `L`, the rank of `M.map φ` is at most the rank of `M.map ψ`. -/
theorem rank_map_le_rank_map_of_injective {R L : Type*} [Finite m] [CommRing R] [Field L]
    (M : Matrix m n R) (φ : R →+* K) (ψ : R →+* L) (hψ : Function.Injective ψ) :
    (M.map φ).rank ≤ (M.map ψ).rank := by
  classical
  have := Fintype.ofFinite m
  have := Fintype.ofFinite n
  obtain ⟨f, g, _, _, hdet⟩ := exists_submatrix_det_ne_zero (M.map φ)
  have hdetL : ((M.map ψ).submatrix f g).det ≠ 0 := fun h0 => hdet <| by
    change (φ.mapMatrix (M.submatrix f g)).det = 0
    change (ψ.mapMatrix (M.submatrix f g)).det = 0 at h0
    rw [← RingHom.map_det] at h0 ⊢
    rw [hψ (h0.trans ψ.map_zero.symm), map_zero]
  simpa only [Matrix.rank_of_det_ne_zero hdetL, Fintype.card_fin] using
    Matrix.rank_submatrix_le_of_finite_width (M.map ψ) f g

omit [Finite n] in
/-- The natural rank of a finite matrix agrees with the cardinal rank of its linear map. -/
theorem natCast_rank_eq_rank_toLin' [Fintype n] [DecidableEq n] (M : Matrix m n K) :
    (M.rank : Cardinal) = M.toLin'.rank := by
  rw [← finrank_range_mulVecLin, Matrix.toLin'_apply']
  exact Module.finrank_eq_rank _ _

/-- A matrix over a field has rank zero exactly when it is zero. -/
theorem rank_eq_zero_iff {C : Matrix m n K} : C.rank = 0 ↔ C = 0 := by
  classical
  have := Fintype.ofFinite n
  refine ⟨fun h => Matrix.toLin'.injective ?_, fun h => h ▸ rank_zero⟩
  rw [map_zero, Matrix.toLin'_apply']
  exact LinearMap.range_eq_bot.1 (Submodule.finrank_eq_zero.1 (C.finrank_range_mulVecLin.trans h))

/-! ### Submatrix rank split on a constant rectangle -/

/-- Common rank-nullity core for the zero-block and constant-block rank splits. -/
private theorem rank_submatrix_add_le_aux {X Y R : Type*} [Field R] [Finite Y]
    (M : Matrix X Y R) (A : Set X) (B : Set Y) [Finite B] (c : R)
    (hc : ∀ x ∈ A, ∀ y ∈ B, M x y = c) :
    (M.submatrix (Subtype.val : A → X) id).rank +
      (M.submatrix id (Subtype.val : B → Y)).rank ≤
      M.rank + Module.finrank R (Submodule.span R ({fun _ : A => c} : Set (A → R))) := by
  classical
  have := Fintype.ofFinite Y
  have := Fintype.ofFinite B
  let W := LinearMap.range M.mulVecLin
  let W_B := LinearMap.range (M.submatrix id (Subtype.val : B → Y)).mulVecLin
  have hWB_le : W_B ≤ W := by
    simp only [W_B, W, Matrix.range_mulVecLin]
    exact Submodule.span_mono (Set.range_comp_subset_range (Subtype.val : B → Y) M.col)
  let resA : (X → R) →ₗ[R] (A → R) := LinearMap.funLeft R R (Subtype.val : A → X)
  let φ := resA.domRestrict W
  let φ_B := resA.domRestrict W_B
  have hrange_φ : LinearMap.range φ =
      LinearMap.range (M.submatrix (Subtype.val : A → X) id).mulVecLin := by
    rw [LinearMap.range_domRestrict, ← LinearMap.range_comp]
    rfl
  have hker_le : Module.finrank R (LinearMap.ker φ_B) ≤ Module.finrank R (LinearMap.ker φ) :=
    LinearMap.finrank_le_finrank_of_injective (f :=
      { toFun := fun w => ⟨⟨w.val.val, hWB_le w.val.property⟩, w.property⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl })
      fun _ _ h => Subtype.ext (Subtype.ext (congrArg (fun z => z.val.val) h))
  have hrange_φB : LinearMap.range φ_B ≤ Submodule.span R ({fun _ : A => c} : Set (A → R)) := by
    rw [LinearMap.range_domRestrict, ← LinearMap.range_comp,
      show resA.comp (M.submatrix id (Subtype.val : B → Y)).mulVecLin =
        (M.submatrix (Subtype.val : A → X) (Subtype.val : B → Y)).mulVecLin from rfl,
      Matrix.range_mulVecLin, Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    exact Submodule.subset_span (Set.mem_singleton_iff.mpr
      (funext fun x => hc x.val x.property y.val y.property))
  have h1 := LinearMap.finrank_range_add_finrank_ker φ
  have h2 := LinearMap.finrank_range_add_finrank_ker φ_B
  have hfin_φB := Submodule.finrank_mono hrange_φB
  rw [hrange_φ, Matrix.finrank_range_mulVecLin, Matrix.finrank_range_mulVecLin] at h1
  rw [Matrix.finrank_range_mulVecLin] at h2
  omega

/-- **Zero-block rank split** [NisanWigderson1995, §2]: if a matrix `M` over a field vanishes on a
rectangle `A × B`, then the ranks of the horizontal strip `A × Y` and the vertical strip `X × B`
sum to at most `rank M`. -/
theorem rank_submatrix_add_le_of_eq_zero {X Y R : Type*} [Field R] [Finite Y]
    (M : Matrix X Y R) (A : Set X) (B : Set Y) [Finite B]
    (h0 : ∀ x ∈ A, ∀ y ∈ B, M x y = 0) :
    (M.submatrix (Subtype.val : A → X) id).rank +
      (M.submatrix id (Subtype.val : B → Y)).rank ≤ M.rank := by
  have h : _ ≤ M.rank + Module.finrank R (Submodule.span R ({0} : Set (A → R))) :=
    rank_submatrix_add_le_aux M A B 0 h0
  rw [Submodule.span_zero_singleton, finrank_bot, add_zero] at h
  exact h

/-- **Constant-block rank split** [NisanWigderson1995, §2]: if a matrix `M` over a field takes a
constant value `c` on a rectangle `A × B`, then the ranks of the horizontal strip `A × Y` and the
vertical strip `X × B` sum to at most `rank M + 1`. -/
theorem rank_submatrix_add_le_of_eq_const {X Y R : Type*} [Field R] [Finite Y]
    (M : Matrix X Y R) (A : Set X) (B : Set Y) [Finite B] (c : R)
    (hc : ∀ x ∈ A, ∀ y ∈ B, M x y = c) :
    (M.submatrix (Subtype.val : A → X) id).rank +
      (M.submatrix id (Subtype.val : B → Y)).rank ≤ M.rank + 1 := by
  refine (rank_submatrix_add_le_aux M A B c hc).trans (Nat.add_le_add_left ?_ _)
  by_cases h0 : (fun _ : A => c) = 0
  · rw [h0, Submodule.span_zero_singleton, finrank_bot]
    exact Nat.zero_le 1
  · rw [finrank_span_singleton h0]

end Matrix

namespace Cslib.ForMathlib.Matrix

variable {A F : Type*} [Field F]

/-- A nonzero constant diagonal on the distinguished principal block contributes its full
cardinality to the rank, independently of all other entries. -/
theorem card_le_rank_of_diagonal_block [Finite A] [DecidableEq A] (M : Matrix A A F)
    (s : Finset A) {c : F} (hc : c ≠ 0)
    (h : ∀ a ∈ s, ∀ b ∈ s, M a b = if a = b then c else 0) : s.card ≤ M.rank := by
  rw [← Fintype.card_coe]
  refine Matrix.card_le_rank_of_submatrix_eq_diagonal M (fun a : s => a.val) (fun b : s => b.val)
    (d := fun _ => c) (fun _ => hc) ?_
  ext a b
  rw [Matrix.submatrix_apply, h _ a.property _ b.property, Matrix.diagonal_apply]
  simp only [Subtype.val_inj]

/-- A matrix vanishing outside the rows and columns indexed by `s` has rank at most
twice their common cardinality. -/
theorem rank_le_two_mul_card_of_zero_block [Finite A] (M : Matrix A A F) (s : Finset A)
    (h : ∀ a ∉ s, ∀ b ∉ s, M a b = 0) : M.rank ≤ 2 * s.card := by
  classical
  let R : Matrix A A F := Matrix.of fun a b => if a ∈ s then M a b else 0
  have hR : R.rank ≤ s.card :=
    Matrix.rank_le_card_of_support_subset R s <|
      Function.support_subset_iff'.2 fun a ha => funext fun _ => ite_eq_right ha
  have hC : (M - R).rank ≤ s.card := by
    rw [← Matrix.rank_transpose]
    refine Matrix.rank_le_card_of_support_subset _ s <| Function.support_subset_iff'.2 ?_
    intro b hb
    funext a
    change M a b - R a b = 0
    by_cases ha : a ∈ s
    · simp [R, ha]
    · simp [R, ha, h a ha b hb]
  calc
    M.rank = (M - R + R).rank := by rw [sub_add_cancel]
    _ ≤ (M - R).rank + R.rank := Cslib.ForMathlib.Matrix.rank_add_le _ _
    _ ≤ 2 * s.card := (Nat.add_le_add hC hR).trans_eq (two_mul s.card).symm

end Cslib.ForMathlib.Matrix
