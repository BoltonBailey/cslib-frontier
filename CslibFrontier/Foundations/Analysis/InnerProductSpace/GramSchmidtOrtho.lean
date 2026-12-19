/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate (Mathlib, `Mathlib/Analysis/InnerProductSpace/GramSchmidtOrtho.lean`)

public import CslibFrontier.Init
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Characterization and invariance of the Gram–Schmidt process

Mathlib's `InnerProductSpace.gramSchmidt 𝕜 f` orthogonalizes a family `f : ι → E` indexed by a
locally finite linear order. This file adds the facts about it that lattice basis reduction uses.

`gramSchmidt 𝕜 f i` is the unique vector that differs from `f i` by an element of the span of the
earlier vectors and is orthogonal to that span
(`InnerProductSpace.eq_gramSchmidt_of_sub_mem_of_mem_orthogonal`). It follows that changing each
`f i` by a vector in the span of the earlier ones leaves the process unchanged
(`InnerProductSpace.gramSchmidt_eq_of_sub_mem_span`, `InnerProductSpace.gramSchmidt_update_add`).
Likewise each output vector depends only on the inputs up to its index
(`InnerProductSpace.gramSchmidt_congr_Iic`), and the process commutes with restriction to an
initial segment (`InnerProductSpace.gramSchmidt_comp`).

The coefficient `InnerProductSpace.gramSchmidtCoeff 𝕜 f i j = ⟪f*ⱼ, fᵢ⟫ / ‖f*ⱼ‖²`, where
`f*ⱼ = gramSchmidt 𝕜 f j`, gives `fᵢ = f*ᵢ + ∑_{j<i} μᵢⱼ f*ⱼ`
(`InnerProductSpace.gramSchmidt_add_sum_coeff`). This is the matrix `μ` of
[LenstraLenstraLovasz1982], (1.2)–(1.3). The Gram determinant is the product of the squared
lengths of the orthogonalized vectors (`InnerProductSpace.det_gram_eq_prod_norm_gramSchmidt_sq`),
and `‖f*ᵢ‖ ≤ ‖fᵢ‖` (`InnerProductSpace.norm_gramSchmidt_le`). Every nonzero integer combination
of the `fᵢ` is at least as long as some `f*ᵢ`
(`InnerProductSpace.exists_norm_gramSchmidt_le_of_mem_span_int`), which is the first step of the
proof of [LenstraLenstraLovasz1982], (1.11). None of these statements assumes linear independence.

## Main definitions

* `InnerProductSpace.gramSchmidtCoeff`: the Gram–Schmidt coefficient `μᵢⱼ`.
* `InnerProductSpace.gramSchmidtProj`: orthogonal projection onto `span ℝ (Set.range f)` in
  the Gram–Schmidt basis.

## Main results

* `InnerProductSpace.eq_gramSchmidt_of_sub_mem_of_mem_orthogonal`: the characterization of
  `gramSchmidt 𝕜 f i`.
* `InnerProductSpace.gramSchmidt_eq_of_sub_mem_span`: invariance under unitriangular changes.
* `InnerProductSpace.gramSchmidt_comp`: restriction to an initial segment.
* `InnerProductSpace.det_gram_eq_prod_norm_gramSchmidt_sq`: `det (gram f) = ∏ ‖f*ᵢ‖²`.
* `InnerProductSpace.exists_norm_gramSchmidt_le_of_mem_span_int`: nonzero integer combinations
  are at least as long as some `f*ᵢ`.
* `Cslib.ForMathlib.Matrix.gram_linearCombination`: Gram matrix of linear combinations.

## References

* [A. K. Lenstra, H. W. Lenstra Jr. and L. Lovász, *Factoring polynomials with rational
  coefficients*][LenstraLenstraLovasz1982]
-/

public section

open Finset Submodule Module InnerProductSpace

variable {𝕜 : Type*} {E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

local notation "⟪" x ", " y "⟫" => inner 𝕜 x y

namespace InnerProductSpace

variable (𝕜) in
/-- `f*ᵢ - fᵢ` lies in the span of the earlier vectors. -/
theorem gramSchmidt_sub_mem_span_Iio (f : ι → E) (i : ι) :
    gramSchmidt 𝕜 f i - f i ∈ span 𝕜 (f '' Set.Iio i) := by
  rw [← span_gramSchmidt_Iio 𝕜 f i, gramSchmidt_def 𝕜 f i, sub_sub_cancel_left]
  refine neg_mem (sum_mem fun j hj => ?_)
  rw [starProjection_singleton]
  exact smul_mem _ _ (subset_span ⟨j, Finset.mem_Iio.1 hj, rfl⟩)

end InnerProductSpace

namespace Cslib.ForMathlib.InnerProductSpace

variable (𝕜) in
/-- `f*ᵢ` is orthogonal to the span of the earlier vectors. -/
theorem gramSchmidt_mem_orthogonal_span_Iio (f : ι → E) (i : ι) :
    gramSchmidt 𝕜 f i ∈ (span 𝕜 (f '' Set.Iio i))ᗮ :=
  (mem_orthogonal' _ _).2 fun _ hu => span_induction
    (fun _ ⟨_, hj, hfx⟩ => hfx ▸ gramSchmidt_inv_triangular 𝕜 f hj)
    (inner_zero_right _)
    (fun _ _ _ _ hx hy => by rw [inner_add_right, hx, hy, add_zero])
    (fun _ _ _ hx => by rw [inner_smul_right, hx, mul_zero]) hu

end Cslib.ForMathlib.InnerProductSpace

namespace InnerProductSpace

/-- `gramSchmidt 𝕜 f i` is the unique vector that differs from `f i` by an element of the span
of the earlier vectors and is orthogonal to that span. -/
theorem eq_gramSchmidt_of_sub_mem_of_mem_orthogonal {f : ι → E} {i : ι} {v : E}
    (hsub : v - f i ∈ span 𝕜 (f '' Set.Iio i)) (horth : v ∈ (span 𝕜 (f '' Set.Iio i))ᗮ) :
    v = gramSchmidt 𝕜 f i := by
  have hK : v - gramSchmidt 𝕜 f i ∈ span 𝕜 (f '' Set.Iio i) :=
    sub_sub_sub_cancel_right v (gramSchmidt 𝕜 f i) (f i) ▸
      sub_mem hsub (gramSchmidt_sub_mem_span_Iio 𝕜 f i)
  exact sub_eq_zero.1 (disjoint_def.1 (orthogonal_disjoint _) _ hK
    (sub_mem horth
      (Cslib.ForMathlib.InnerProductSpace.gramSchmidt_mem_orthogonal_span_Iio 𝕜 f i)))

/-- Two families whose prefixes before `j` and `i` span the same subspace, and whose vectors
`g j` and `f i` differ by an element of it, have the same Gram–Schmidt vector there. -/
private theorem gramSchmidt_eq_of_span_eq {ι' : Type*} [LinearOrder ι'] [LocallyFiniteOrderBot ι']
    {f : ι → E} {g : ι' → E} {i : ι} {j : ι'}
    (hspan : span 𝕜 (g '' Set.Iio j) = span 𝕜 (f '' Set.Iio i))
    (hsub : g j - f i ∈ span 𝕜 (f '' Set.Iio i)) : gramSchmidt 𝕜 g j = gramSchmidt 𝕜 f i := by
  refine eq_gramSchmidt_of_sub_mem_of_mem_orthogonal ?_ ?_
  · rw [← sub_add_sub_cancel _ (g j)]
    exact add_mem (hspan ▸ gramSchmidt_sub_mem_span_Iio 𝕜 g j) hsub
  · exact hspan ▸ Cslib.ForMathlib.InnerProductSpace.gramSchmidt_mem_orthogonal_span_Iio 𝕜 g j

/-- Changing each vector by an element of the span of the earlier ones does not change the
Gram–Schmidt orthogonalization. -/
theorem gramSchmidt_eq_of_sub_mem_span {f g : ι → E}
    (h : ∀ i, g i - f i ∈ span 𝕜 (f '' Set.Iio i)) : gramSchmidt 𝕜 g = gramSchmidt 𝕜 f := by
  funext i
  induction i using WellFoundedLT.induction with
  | _ i ih =>
    -- the outputs before `i` agree, hence so do the spans of the inputs before `i`
    refine gramSchmidt_eq_of_span_eq ?_ (h i)
    rw [← span_gramSchmidt_Iio 𝕜 g, ← span_gramSchmidt_Iio 𝕜 f,
      Set.image_congr (s := Set.Iio i) ih]

variable (𝕜) in
/-- The Gram–Schmidt coefficient `μᵢⱼ = ⟪f*ⱼ, fᵢ⟫ / ‖f*ⱼ‖²` of [LenstraLenstraLovasz1982], (1.2). -/
@[expose] noncomputable def gramSchmidtCoeff (f : ι → E) (i j : ι) : 𝕜 :=
  ⟪gramSchmidt 𝕜 f j, f i⟫ / (‖gramSchmidt 𝕜 f j‖ : 𝕜) ^ 2

/-- `fᵢ = f*ᵢ + ∑_{j<i} μᵢⱼ f*ⱼ`, [LenstraLenstraLovasz1982], (1.3). -/
theorem gramSchmidt_add_sum_coeff (f : ι → E) (i : ι) :
    f i = gramSchmidt 𝕜 f i +
      ∑ j ∈ Iio i, gramSchmidtCoeff 𝕜 f i j • gramSchmidt 𝕜 f j :=
  gramSchmidt_def'' 𝕜 f i

variable (𝕜) in
/-- `⟪f*ᵢ, fᵢ⟫ = ‖f*ᵢ‖²`. -/
theorem inner_gramSchmidt_self_right (f : ι → E) (i : ι) :
    ⟪gramSchmidt 𝕜 f i, f i⟫ = (‖gramSchmidt 𝕜 f i‖ : 𝕜) ^ 2 := by
  have hsub := (mem_orthogonal' _ _).1
    (Cslib.ForMathlib.InnerProductSpace.gramSchmidt_mem_orthogonal_span_Iio 𝕜 f i) _
    (neg_mem (gramSchmidt_sub_mem_span_Iio 𝕜 f i))
  rw [neg_sub, inner_sub_right, sub_eq_zero] at hsub
  rw [hsub, inner_self_eq_norm_sq_to_K]

variable (𝕜) in
/-- The diagonal coefficient `μᵢᵢ` is `1` when `f*ᵢ ≠ 0`. -/
theorem gramSchmidtCoeff_self {f : ι → E} {i : ι} (h : gramSchmidt 𝕜 f i ≠ 0) :
    gramSchmidtCoeff 𝕜 f i i = 1 := by
  simp [gramSchmidtCoeff, inner_gramSchmidt_self_right, h]

variable (𝕜) in
/-- The coefficients above the diagonal vanish: `μⱼₗ = 0` for `j < l`. -/
theorem gramSchmidtCoeff_eq_zero_of_lt (f : ι → E) {j l : ι} (hjl : j < l) :
    gramSchmidtCoeff 𝕜 f j l = 0 := by
  rw [gramSchmidtCoeff, gramSchmidt_inv_triangular 𝕜 f hjl, zero_div]

end InnerProductSpace

namespace Cslib.ForMathlib.InnerProductSpace

variable (𝕜) in
/-- If `u` differs from `f i` by a vector in the span of the earlier vectors `f '' Set.Iio i`,
then `‖f*ᵢ‖ ≤ ‖u‖`. -/
theorem norm_gramSchmidt_le_of_sub_mem {f : ι → E} {i : ι} {u : E}
    (hdiff : u - f i ∈ span 𝕜 (f '' Set.Iio i)) : ‖gramSchmidt 𝕜 f i‖ ≤ ‖u‖ := by
  have horth : ⟪gramSchmidt 𝕜 f i, u - f i⟫ = 0 :=
    (mem_orthogonal' _ _).1 (gramSchmidt_mem_orthogonal_span_Iio 𝕜 f i) _ hdiff
  have hinner : ⟪gramSchmidt 𝕜 f i, u⟫ = (‖gramSchmidt 𝕜 f i‖ : 𝕜) ^ 2 := by
    rw [inner_sub_right, sub_eq_zero] at horth
    rw [horth, inner_gramSchmidt_self_right]
  have hcs := norm_inner_le_norm (𝕜 := 𝕜) (gramSchmidt 𝕜 f i) u
  rw [hinner, norm_pow, RCLike.norm_ofReal, abs_norm, sq] at hcs
  rcases (norm_nonneg (gramSchmidt 𝕜 f i)).eq_or_lt with h0 | hpos
  · simp [← h0]
  · exact le_of_mul_le_mul_left hcs hpos

end Cslib.ForMathlib.InnerProductSpace

namespace InnerProductSpace

variable (𝕜) in
/-- Orthogonalization does not increase lengths: `‖f*ᵢ‖ ≤ ‖f i‖`. -/
theorem norm_gramSchmidt_le (f : ι → E) (i : ι) : ‖gramSchmidt 𝕜 f i‖ ≤ ‖f i‖ :=
  Cslib.ForMathlib.InnerProductSpace.norm_gramSchmidt_le_of_sub_mem 𝕜 (f := f) (i := i) (by simp)

/-- `⟪f*ᵢ, ∑ⱼ cⱼ fⱼ⟫ = cᵢ ‖f*ᵢ‖²` for integer coefficients that vanish above `i`. -/
theorem inner_gramSchmidt_sum_zsmul [Fintype ι] (f : ι → E) (c : ι → ℤ) {i : ι}
    (hc : ∀ j, i < j → c j = 0) :
    ⟪gramSchmidt 𝕜 f i, ∑ j, c j • f j⟫ = (c i : 𝕜) * (‖gramSchmidt 𝕜 f i‖ : 𝕜) ^ 2 := by
  rw [inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [← Int.cast_smul_eq_zsmul 𝕜, inner_smul_right, inner_gramSchmidt_self_right]
  · intro j _ hji
    rw [← Int.cast_smul_eq_zsmul 𝕜, inner_smul_right]
    rcases lt_or_gt_of_ne hji with h | h
    · rw [gramSchmidt_inv_triangular 𝕜 f h, mul_zero]
    · simp [hc j h]

/-- If `x = ∑ cⱼ fⱼ` with integer coefficients whose last nonzero entry is at `i`, then
`‖f*ᵢ‖ ≤ ‖x‖`. -/
theorem norm_gramSchmidt_le_norm_sum_zsmul [Fintype ι] (f : ι → E) (c : ι → ℤ) {i : ι}
    (hci : c i ≠ 0) (hc : ∀ j, i < j → c j = 0) :
    ‖gramSchmidt 𝕜 f i‖ ≤ ‖∑ j, c j • f j‖ := by
  have hcs := norm_inner_le_norm (𝕜 := 𝕜) (gramSchmidt 𝕜 f i) (∑ j, c j • f j)
  rw [inner_gramSchmidt_sum_zsmul f c hc, norm_mul, norm_pow, RCLike.norm_ofReal, abs_norm] at hcs
  have hc1 : (1 : ℝ) ≤ ‖(c i : 𝕜)‖ := by
    rw [← RCLike.ofReal_intCast, RCLike.norm_ofReal]
    exact_mod_cast Int.one_le_abs hci
  rcases eq_or_ne (gramSchmidt 𝕜 f i) 0 with h0 | h0
  · simp [h0]
  · have := norm_pos_iff.2 h0
    nlinarith [norm_nonneg (∑ j, c j • f j)]

/-- Every nonzero vector of the integer span of a finite family `f` is at least as long as some
Gram–Schmidt vector `f*ᵢ`. -/
theorem exists_norm_gramSchmidt_le_of_mem_span_int [Finite ι] {f : ι → E} {x : E}
    (hx : x ∈ span ℤ (Set.range f)) (hx0 : x ≠ 0) : ∃ i, ‖gramSchmidt 𝕜 f i‖ ≤ ‖x‖ := by
  classical
  have := Fintype.ofFinite ι
  obtain ⟨c, rfl⟩ := (mem_span_range_iff_exists_fun ℤ).1 hx
  have hne : (Finset.univ.filter fun j => c j ≠ 0).Nonempty :=
    Finset.ne_empty_iff_nonempty.1 fun h => hx0 <| Finset.sum_eq_zero fun j _ => by
      simp [not_not.1 (Finset.filter_eq_empty_iff.1 h (Finset.mem_univ j))]
  exact ⟨_, norm_gramSchmidt_le_norm_sum_zsmul f c
    (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2 fun j hij => by_contra fun hcj =>
      hij.not_ge (Finset.le_max' _ j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hcj⟩))⟩

/-- Gram–Schmidt vectors depend only on the vectors up to their index. -/
theorem gramSchmidt_congr_Iic {f g : ι → E} {i : ι} (h : ∀ j ≤ i, f j = g j) :
    gramSchmidt 𝕜 f i = gramSchmidt 𝕜 g i :=
  gramSchmidt_eq_of_span_eq (congrArg _ (Set.image_congr fun j hj => h j hj.le))
    (by simp [h i le_rfl])

/-- Gram–Schmidt commutes with restriction along an order embedding onto an initial segment. -/
theorem gramSchmidt_comp {ι' : Type*} [LinearOrder ι'] [LocallyFiniteOrderBot ι']
    (f : ι → E) {e : ι' → ι} (he : StrictMono e) (hlow : IsLowerSet (Set.range e)) (i : ι') :
    gramSchmidt 𝕜 (f ∘ e) i = gramSchmidt 𝕜 f (e i) := by
  refine gramSchmidt_eq_of_span_eq (congrArg _ ?_) (by simp)
  rw [Set.image_comp]
  congr 1
  ext j
  refine ⟨fun ⟨_, hj', heq⟩ => heq ▸ he hj', fun hj => ?_⟩
  obtain ⟨j', heq⟩ := hlow hj.le ⟨i, rfl⟩
  exact ⟨j', he.lt_iff_lt.1 (heq ▸ hj), heq⟩

/-- The Gram determinant is the product of the squared lengths of the Gram–Schmidt vectors. -/
theorem det_gram_eq_prod_norm_gramSchmidt_sq [Fintype ι] [DecidableEq ι] (f : ι → E) :
    (Matrix.gram 𝕜 f).det = ∏ i, (‖gramSchmidt 𝕜 f i‖ : 𝕜) ^ 2 := by
  let L : Matrix ι ι 𝕜 := Matrix.of fun i j =>
    if j < i then gramSchmidtCoeff 𝕜 f i j else if i = j then 1 else 0
  have hf (i : ι) : f i = ∑ j, L i j • gramSchmidt 𝕜 f j := by
    have hsplit (j : ι) : L i j • gramSchmidt 𝕜 f j =
        (if j ∈ Iio i then gramSchmidtCoeff 𝕜 f i j • gramSchmidt 𝕜 f j else 0) +
          (if i = j then gramSchmidt 𝕜 f j else 0) := by
      simp only [L, Matrix.of_apply, Finset.mem_Iio]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun j _ => hsplit j, Finset.sum_add_distrib, Finset.sum_ite_eq,
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
    simpa only [Finset.mem_univ, ↓reduceIte, add_comm] using gramSchmidt_add_sum_coeff f i
  have hG : Matrix.gram 𝕜 f =
      L.map star * Matrix.diagonal (fun j => (‖gramSchmidt 𝕜 f j‖ : 𝕜) ^ 2) * L.transpose := by
    ext i k
    rw [Matrix.gram_apply, hf i, hf k, sum_inner, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.map_apply, Matrix.transpose_apply, inner_smul_left,
      inner_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [inner_smul_right, inner_self_eq_norm_sq_to_K, RCLike.star_def]; ring
    · exact fun l _ hlj => by
        rw [inner_smul_right, gramSchmidt_orthogonal 𝕜 f hlj.symm, mul_zero]
  have hL : L.IsLowerTriangular := fun i j (hij : i < j) => by
    simp only [L, Matrix.of_apply, hij.not_gt, hij.ne, ↓reduceIte]
  have hLs : (L.map star).IsLowerTriangular := fun i j hij => by
    rw [Matrix.map_apply, hL hij, star_zero]
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal,
    Matrix.det_of_isLowerTriangular _ hL, Matrix.det_of_isLowerTriangular _ hLs]
  simp only [L, Matrix.map_apply, Matrix.of_apply, lt_irrefl, ↓reduceIte, star_one,
    Finset.prod_const_one, one_mul, mul_one]

/-- Adding to `f i` a vector in the span of the earlier vectors leaves all Gram–Schmidt vectors
unchanged. -/
theorem gramSchmidt_update_add [DecidableEq ι] (f : ι → E) {i : ι} {v : E}
    (hv : v ∈ span 𝕜 (f '' Set.Iio i)) :
    gramSchmidt 𝕜 (Function.update f i (f i + v)) = gramSchmidt 𝕜 f :=
  gramSchmidt_eq_of_sub_mem_span fun j => by rcases eq_or_ne j i with rfl | hj <;> simp [*]

end InnerProductSpace

namespace Cslib.ForMathlib.InnerProductSpace

section RealNormSq

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- Pythagorean decomposition of `‖f i‖ ^ 2` in the Gram–Schmidt basis:
`‖f i‖ ^ 2 = ‖f*ᵢ‖ ^ 2 + ∑ j < i, μᵢⱼ ^ 2 * ‖f*ⱼ‖ ^ 2`. -/
theorem norm_sq_eq_gramSchmidt_add_sum (f : ι → E) (i : ι) :
    ‖f i‖ ^ 2 = ‖gramSchmidt ℝ f i‖ ^ 2 +
      ∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ f i j ^ 2 * ‖gramSchmidt ℝ f j‖ ^ 2 := by
  have horth_sum : inner ℝ (gramSchmidt ℝ f i)
      (∑ j ∈ Finset.Iio i, gramSchmidtCoeff ℝ f i j • gramSchmidt ℝ f j) = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.1 hj).ne', mul_zero]
  have h1 := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth_sum
  rw [← gramSchmidt_add_sum_coeff (𝕜 := ℝ) f i, ← sq, ← sq, ← sq] at h1
  rw [h1]
  congr 1
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [inner_sum, Finset.sum_eq_single_of_mem j hj]
  · rw [real_inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  · intro l _ hlj
    rw [real_inner_smul_left, inner_smul_right, gramSchmidt_orthogonal ℝ f hlj.symm, mul_zero,
      mul_zero]

end RealNormSq

end Cslib.ForMathlib.InnerProductSpace

namespace InnerProductSpace

section RealProj

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] [LocallyFiniteOrderBot ι]

/-- Orthogonal projection of `z` onto `span ℝ (Set.range f)` in the Gram–Schmidt basis:
`∑ j, (⟪f*ⱼ, z⟫ / ‖f*ⱼ‖²) f*ⱼ`. -/
noncomputable def gramSchmidtProj (f : ι → E) (z : E) : E :=
  ∑ j : ι, (inner ℝ (gramSchmidt ℝ f j) z / ‖gramSchmidt ℝ f j‖ ^ 2) • gramSchmidt ℝ f j

theorem inner_gramSchmidt_gramSchmidtProj (f : ι → E) (z : E) (i : ι) :
    inner ℝ (gramSchmidt ℝ f i) (gramSchmidtProj f z) = inner ℝ (gramSchmidt ℝ f i) z := by
  rw [gramSchmidtProj, inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq]
    rcases eq_or_ne (gramSchmidt ℝ f i) 0 with h | h
    · simp [h]
    · field_simp [norm_ne_zero_iff.2 h]
  · intro j _ hji
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ f hji.symm, mul_zero]


theorem gramSchmidtProj_add (f : ι → E) (x y : E) :
    gramSchmidtProj f (x + y) = gramSchmidtProj f x + gramSchmidtProj f y := by
  simp only [gramSchmidtProj, inner_add_right, add_div, add_smul, Finset.sum_add_distrib]

theorem gramSchmidtProj_sub (f : ι → E) (x y : E) :
    gramSchmidtProj f (x - y) = gramSchmidtProj f x - gramSchmidtProj f y := by
  simp only [gramSchmidtProj, inner_sub_right, sub_div, sub_smul, Finset.sum_sub_distrib]

theorem norm_sq_gramSchmidtProj (f : ι → E) (z : E) :
    ‖gramSchmidtProj f z‖ ^ 2 =
      ∑ j : ι, inner ℝ (gramSchmidt ℝ f j) z ^ 2 / ‖gramSchmidt ℝ f j‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => arg 2; rw [gramSchmidtProj]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, inner_gramSchmidt_gramSchmidtProj]
  ring

theorem norm_sq_eq_norm_sq_sub_add_norm_sq_gramSchmidtProj (f : ι → E) (z : E) :
    ‖z‖ ^ 2 = ‖z - gramSchmidtProj f z‖ ^ 2 + ‖gramSchmidtProj f z‖ ^ 2 := by
  have hP : inner ℝ (z - gramSchmidtProj f z) (gramSchmidtProj f z) = 0 := by
    conv_lhs => arg 3; rw [gramSchmidtProj]
    rw [inner_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [inner_smul_right, inner_sub_left, real_inner_comm (gramSchmidt ℝ f j) z,
      real_inner_comm (gramSchmidt ℝ f j) (gramSchmidtProj f z),
      inner_gramSchmidt_gramSchmidtProj, sub_self, mul_zero]
  simpa only [sq, sub_add_cancel] using
    norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (z - gramSchmidtProj f z)
      (gramSchmidtProj f z) hP

theorem gramSchmidtProj_eq_self_of_mem_span {f : ι → E} {w : E}
    (hw : w ∈ Submodule.span ℝ (Set.range f)) : gramSchmidtProj f w = w := by
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (span_gramSchmidt ℝ f ▸ hw)
  rw [gramSchmidtProj]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases eq_or_ne (gramSchmidt ℝ f j) 0 with h | h
  · simp [h]
  congr 1
  rw [inner_sum, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
  · rw [inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [norm_ne_zero_iff.2 h]
  · intro i _ hij
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ f hij.symm, mul_zero]

theorem norm_sq_sub_eq_gramSchmidtProj_add {f : ι → E} {v : E}
    (hv : v ∈ Submodule.span ℝ (Set.range f)) (c : E) :
    ‖v - c‖ ^ 2 = ‖v - gramSchmidtProj f c‖ ^ 2 + ‖c - gramSchmidtProj f c‖ ^ 2 := by
  have hP : inner ℝ (v - gramSchmidtProj f c) (c - gramSchmidtProj f c) = 0 := by
    have hmem : v - gramSchmidtProj f c ∈ Submodule.span ℝ (Set.range f) :=
      Submodule.sub_mem _ hv (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (span_gramSchmidt ℝ f ▸ Submodule.subset_span ⟨j, rfl⟩))
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 (span_gramSchmidt ℝ f ▸ hmem)
    rw [← ha, sum_inner]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [real_inner_smul_left, inner_sub_right, inner_gramSchmidt_gramSchmidtProj, sub_self,
      mul_zero]
  have hsub : v - c = (v - gramSchmidtProj f c) - (c - gramSchmidtProj f c) := by abel
  rw [hsub, norm_sub_sq_real, hP]
  ring

end RealProj

end InnerProductSpace

section GramLinearCombination

open scoped Matrix

namespace Cslib.ForMathlib.Matrix

/-- Gram matrix of linear combinations:
`Matrix.gram 𝕜 (fun j => ∑ i, M i j • u i) = Mᴴ * Matrix.gram 𝕜 u * M`. -/
theorem gram_linearCombination {𝕜 : Type*} [RCLike 𝕜] {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace 𝕜 E'] {ι κ : Type*} [Fintype ι]
    (u : ι → E') (M : Matrix ι κ 𝕜) :
    Matrix.gram 𝕜 (fun j => ∑ i, M i j • u i) = Mᴴ * Matrix.gram 𝕜 u * M := by
  ext j₁ j₂
  rw [Matrix.gram_apply, sum_inner]
  simp_rw [inner_sum, inner_smul_left, inner_smul_right]
  rw [Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.gram_apply, Finset.sum_mul,
    RCLike.star_def]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Cslib.ForMathlib.Matrix

end GramLinearCombination
