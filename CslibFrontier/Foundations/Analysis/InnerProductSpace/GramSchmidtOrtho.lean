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
  ((Submodule.isOrtho_span (𝕜 := 𝕜) (s := {gramSchmidt 𝕜 f i}) (t := f '' Set.Iio i)).mpr
    fun _ h _ ⟨_, hj, hfx⟩ => h ▸ hfx ▸ gramSchmidt_inv_triangular 𝕜 f hj)
    (mem_span_singleton_self _)

end Cslib.ForMathlib.InnerProductSpace

namespace InnerProductSpace

/-- `gramSchmidt 𝕜 f i` is the unique vector that differs from `f i` by an element of the span
of the earlier vectors and is orthogonal to that span. -/
theorem eq_gramSchmidt_of_sub_mem_of_mem_orthogonal {f : ι → E} {i : ι} {v : E}
    (hsub : v - f i ∈ span 𝕜 (f '' Set.Iio i)) (horth : v ∈ (span 𝕜 (f '' Set.Iio i))ᗮ) :
    v = gramSchmidt 𝕜 f i :=
  sub_eq_zero.1 <| disjoint_def.1 (orthogonal_disjoint _) _
    (sub_sub_sub_cancel_right v (gramSchmidt 𝕜 f i) (f i) ▸
      sub_mem hsub (gramSchmidt_sub_mem_span_Iio 𝕜 f i))
    (sub_mem horth
      (Cslib.ForMathlib.InnerProductSpace.gramSchmidt_mem_orthogonal_span_Iio 𝕜 f i))

/-- Two families whose prefixes before `j` and `i` span the same subspace, and whose vectors
`g j` and `f i` differ by an element of it, have the same Gram–Schmidt vector there. -/
private theorem gramSchmidt_eq_of_span_eq {ι' : Type*} [LinearOrder ι'] [LocallyFiniteOrderBot ι']
    {f : ι → E} {g : ι' → E} {i : ι} {j : ι'}
    (hspan : span 𝕜 (g '' Set.Iio j) = span 𝕜 (f '' Set.Iio i))
    (hsub : g j - f i ∈ span 𝕜 (f '' Set.Iio i)) : gramSchmidt 𝕜 g j = gramSchmidt 𝕜 f i :=
  eq_gramSchmidt_of_sub_mem_of_mem_orthogonal
    (sub_add_sub_cancel _ (g j) _ ▸ add_mem (hspan ▸ gramSchmidt_sub_mem_span_Iio 𝕜 g j) hsub)
    (hspan ▸ Cslib.ForMathlib.InnerProductSpace.gramSchmidt_mem_orthogonal_span_Iio 𝕜 g j)

/-- Changing each vector by an element of the span of the earlier ones does not change the
Gram–Schmidt orthogonalization. -/
theorem gramSchmidt_eq_of_sub_mem_span {f g : ι → E}
    (h : ∀ i, g i - f i ∈ span 𝕜 (f '' Set.Iio i)) : gramSchmidt 𝕜 g = gramSchmidt 𝕜 f :=
  funext fun i => WellFoundedLT.induction i fun i ih =>
    -- the outputs before `i` agree, hence so do the spans of the inputs before `i`
    gramSchmidt_eq_of_span_eq (by
      rw [← span_gramSchmidt_Iio 𝕜 g, ← span_gramSchmidt_Iio 𝕜 f,
        Set.image_congr (s := Set.Iio i) ih]) (h i)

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
  have hsub := inner_left_of_mem_orthogonal (gramSchmidt_sub_mem_span_Iio 𝕜 f i)
    (Cslib.ForMathlib.InnerProductSpace.gramSchmidt_mem_orthogonal_span_Iio 𝕜 f i)
  rw [inner_sub_right, sub_eq_zero] at hsub
  rw [← hsub, inner_self_eq_norm_sq_to_K]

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
  have horth := inner_left_of_mem_orthogonal hdiff (gramSchmidt_mem_orthogonal_span_Iio 𝕜 f i)
  have hcs := norm_inner_le_norm (𝕜 := 𝕜) (gramSchmidt 𝕜 f i) u
  rw [inner_sub_right, sub_eq_zero] at horth
  rw [horth, inner_gramSchmidt_self_right, norm_pow, RCLike.norm_ofReal, abs_norm] at hcs
  nlinarith [norm_nonneg (gramSchmidt 𝕜 f i), norm_nonneg u]

variable (𝕜) in
/-- `gramSchmidt` at index `⟨0, hl⟩` is always the first vector `f ⟨0, hl⟩`. -/
theorem gramSchmidt_mk_zero {l : ℕ} (f : Fin l → E) (hl : 0 < l) :
    gramSchmidt 𝕜 f ⟨0, hl⟩ = f ⟨0, hl⟩ := by
  have hmem := gramSchmidt_sub_mem_span_Iio 𝕜 f ⟨0, hl⟩
  rwa [show Set.Iio (⟨0, hl⟩ : Fin l) = ∅ by ext; simp [Fin.lt_def],
    Set.image_empty, span_empty, mem_bot, sub_eq_zero] at hmem

end Cslib.ForMathlib.InnerProductSpace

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
  simp only [Matrix.gram_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, RCLike.star_def]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

end Cslib.ForMathlib.Matrix

end GramLinearCombination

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
  nlinarith [mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖gramSchmidt 𝕜 f i‖),
    norm_nonneg (gramSchmidt 𝕜 f i), norm_nonneg (∑ j, c j • f j)]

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
  exact ⟨fun ⟨_, hj', heq⟩ => heq ▸ he hj', fun hj =>
    let ⟨j', heq⟩ := hlow hj.le ⟨i, rfl⟩
    ⟨j', he.lt_iff_lt.1 (heq ▸ hj), heq⟩⟩

open scoped Matrix in
/-- The Gram determinant is the product of the squared lengths of the Gram–Schmidt vectors. -/
theorem det_gram_eq_prod_norm_gramSchmidt_sq [Fintype ι] [DecidableEq ι] (f : ι → E) :
    (Matrix.gram 𝕜 f).det = ∏ i, (‖gramSchmidt 𝕜 f i‖ : 𝕜) ^ 2 := by
  let L : Matrix ι ι 𝕜 := Matrix.of fun i j =>
    if j < i then gramSchmidtCoeff 𝕜 f i j else if i = j then 1 else 0
  have hf (i : ι) : f i = ∑ j, Lᵀ j i • gramSchmidt 𝕜 f j := by
    rw [← Finset.sum_subset (Finset.subset_univ (insert i (Iio i))),
      Finset.sum_insert Finset.notMem_Iio_self, gramSchmidt_add_sum_coeff (𝕜 := 𝕜) f i]
    · simp only [L, Matrix.transpose_apply, Matrix.of_apply, lt_irrefl, ↓reduceIte, one_smul]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by simp [Finset.mem_Iio.1 hj]
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_Iio, not_or] at hj
      simp [L, hj.2, Ne.symm hj.1]
  have hG : Matrix.gram 𝕜 f =
      Lᵀᴴ * Matrix.diagonal (fun j => (‖gramSchmidt 𝕜 f j‖ : 𝕜) ^ 2) * Lᵀ := by
    conv_lhs => rw [show f = fun i => ∑ j, Lᵀ j i • gramSchmidt 𝕜 f j from funext hf]
    rw [Cslib.ForMathlib.Matrix.gram_linearCombination]
    congr 2
    ext j l
    rcases eq_or_ne j l with rfl | h
    · simp [Matrix.gram_apply, inner_self_eq_norm_sq_to_K]
    · simp [Matrix.gram_apply, gramSchmidt_orthogonal 𝕜 f h, h]
  rw [hG, Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, Matrix.det_transpose,
    Matrix.det_diagonal, Matrix.det_of_isLowerTriangular _ fun i j (hij : i < j) => by
      simp [L, hij.not_gt, hij.ne]]
  simp [L]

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
  rw [← real_inner_self_eq_norm_sq]
  nth_rw 1 [gramSchmidt_add_sum_coeff (𝕜 := ℝ) f i]
  rw [inner_add_left, sum_inner, inner_gramSchmidt_self_right]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, gramSchmidtCoeff, RCLike.ofReal_real_eq_id, id]
  rcases eq_or_ne (gramSchmidt ℝ f j) 0 with h | h
  · simp [h]
  · field_simp [norm_ne_zero_iff.2 h]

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
  nth_rw 1 [gramSchmidtProj]
  rw [sum_inner]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [real_inner_smul_left, inner_gramSchmidt_gramSchmidtProj]
  ring

private theorem sub_gramSchmidtProj_mem_orthogonal (f : ι → E) (z : E) :
    z - gramSchmidtProj f z ∈ (Submodule.span ℝ (Set.range f))ᗮ := by
  rw [← span_gramSchmidt ℝ f]
  refine (Submodule.isOrtho_span.mpr ?_) (Submodule.mem_span_singleton_self _)
  rintro _ rfl _ ⟨i, rfl⟩
  rw [real_inner_comm, inner_sub_right, inner_gramSchmidt_gramSchmidtProj, sub_self]

theorem gramSchmidtProj_eq_self_of_mem_span {f : ι → E} {w : E}
    (hw : w ∈ Submodule.span ℝ (Set.range f)) : gramSchmidtProj f w = w :=
  (sub_eq_zero.1 <| disjoint_def.1 (orthogonal_disjoint _) _
    (Submodule.sub_mem _ hw (Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (span_gramSchmidt ℝ f ▸ Submodule.subset_span ⟨j, rfl⟩)))
    (sub_gramSchmidtProj_mem_orthogonal f w)).symm

theorem norm_sq_sub_eq_gramSchmidtProj_add {f : ι → E} {v : E}
    (hv : v ∈ Submodule.span ℝ (Set.range f)) (c : E) :
    ‖v - c‖ ^ 2 = ‖v - gramSchmidtProj f c‖ ^ 2 + ‖c - gramSchmidtProj f c‖ ^ 2 := by
  have hP : inner ℝ (v - gramSchmidtProj f c) (c - gramSchmidtProj f c) = 0 :=
    inner_right_of_mem_orthogonal
      (Submodule.sub_mem _ hv (Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ (span_gramSchmidt ℝ f ▸ Submodule.subset_span ⟨j, rfl⟩)))
      (sub_gramSchmidtProj_mem_orthogonal f c)
  rw [show v - c = (v - gramSchmidtProj f c) - (c - gramSchmidtProj f c) by abel,
    norm_sub_sq_real, hP]
  ring

theorem norm_sq_eq_norm_sq_sub_add_norm_sq_gramSchmidtProj (f : ι → E) (z : E) :
    ‖z‖ ^ 2 = ‖z - gramSchmidtProj f z‖ ^ 2 + ‖gramSchmidtProj f z‖ ^ 2 := by
  simpa [add_comm] using norm_sq_sub_eq_gramSchmidtProj_add (f := f) (zero_mem _) z

end RealProj

end InnerProductSpace
