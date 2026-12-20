/-
Copyright (c) 2026 Peter Rindal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Rindal
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.Quantum.CompressedOracle.Register
import CslibFrontier.Foundations.Quantum.TableRegister
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Pointwise operator bounds for compressed queries

A pointwise bound controls the change of a state vector under an operator. We use it
for commutators, including on an empty space and after adjoining an auxiliary register.
A common bound on blocks with orthogonal inputs and outputs also bounds their sum.
The rank-two case will control the interaction of a reflection and a value projector.
-/

public section

namespace Cslib.Quantum.CompressedOracle

open Matrix Finset
open scoped Kronecker InnerProductSpace

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-! ### Pointwise operator bounds -/

/-- The operator `A` has norm at most `c`, in pointwise form: `‖A φ‖ ≤ c ‖φ‖` for every `φ`. -/
@[expose]
def NormBound (A : Matrix ι ι ℂ) (c : ℝ) : Prop :=
  ∀ φ : EuclideanSpace ℂ ι, ‖A.toEuclideanLin φ‖ ≤ c * ‖φ‖

theorem inner_toEuclideanLin_left (A : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    ⟪A.toEuclideanLin x, y⟫_ℂ = ⟪x, Aᴴ.toEuclideanLin y⟫_ℂ := by
  rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]

/-- A unitary matrix preserves norms. -/
theorem norm_toEuclideanLin_of_mem_unitaryGroup {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ)
    (φ : EuclideanSpace ℂ ι) : ‖U.toEuclideanLin φ‖ = ‖φ‖ := by
  have h : ⟪U.toEuclideanLin φ, U.toEuclideanLin φ⟫_ℂ = ⟪φ, φ⟫_ℂ := by
    rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff'.mp hU, Matrix.toLpLin_one, LinearMap.id_apply]
  have h2 : ‖U.toEuclideanLin φ‖ ^ 2 = ‖φ‖ ^ 2 := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← inner_self_eq_norm_sq (𝕜 := ℂ), h]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

private theorem le_mul_of_sq_le {x y c : ℝ} (hx : 0 ≤ x) (hc : 0 ≤ c) (hy : 0 ≤ y)
    (h : x ^ 2 ≤ c ^ 2 * y ^ 2) : x ≤ c * y := by
  rw [← mul_pow] at h
  exact (pow_le_pow_iff_left₀ hx (mul_nonneg hc hy) two_ne_zero).mp h

namespace NormBound

variable {A B : Matrix ι ι ℂ} {a b c : ℝ}

/-- A negative bound holds only on the zero space. -/
theorem isEmpty_of_neg (h : NormBound A c) (hc : c < 0) : IsEmpty ι := by
  refine ⟨fun i => ?_⟩
  have h1 := h (EuclideanSpace.single i 1)
  have hn : ‖(EuclideanSpace.single i (1 : ℂ))‖ = 1 := by simp
  rw [hn, mul_one] at h1
  linarith [norm_nonneg (A.toEuclideanLin (EuclideanSpace.single i 1))]

theorem of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℂ) (c : ℝ) : NormBound A c := fun φ => by
  have hφ : φ = 0 := by
    ext i
    exact isEmptyElim i
  simp [hφ]

theorem mono (h : NormBound A a) (hab : a ≤ b) : NormBound A b := fun φ =>
  (h φ).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg φ))

theorem add (hA : NormBound A a) (hB : NormBound B b) : NormBound (A + B) (a + b) := fun φ => by
  rw [map_add, LinearMap.add_apply, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hA φ) (hB φ))

theorem neg (hA : NormBound A a) : NormBound (-A) a := fun φ => by
  rw [map_neg, LinearMap.neg_apply, norm_neg]
  exact hA φ

theorem sub (hA : NormBound A a) (hB : NormBound B b) : NormBound (A - B) (a + b) := by
  rw [sub_eq_add_neg]
  exact hA.add hB.neg

theorem mul (hA : NormBound A a) (hB : NormBound B b) : NormBound (A * B) (a * b) := by
  rcases lt_or_ge a 0 with ha | ha
  · have := hA.isEmpty_of_neg ha
    exact of_isEmpty _ _
  intro φ
  rw [toEuclideanLin_mul_apply, mul_assoc]
  exact (hA _).trans (mul_le_mul_of_nonneg_left (hB φ) ha)

/-- Scaling a matrix multiplies its operator norm bound by `‖c‖`. -/
theorem smul (c : ℂ) (hA : NormBound A a) : NormBound (c • A) (‖c‖ * a) := fun φ => by
  rw [map_smul, LinearMap.smul_apply, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hA φ) (norm_nonneg _)

/-- The squared form of a bound. -/
theorem norm_sq_le (h : NormBound A c) (φ : EuclideanSpace ℂ ι) :
    ‖A.toEuclideanLin φ‖ ^ 2 ≤ c ^ 2 * ‖φ‖ ^ 2 := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (h φ) 2

end NormBound

/-- The identity matrix is a contraction (`NormBound 1 1`). -/
theorem normBound_one : NormBound (1 : Matrix ι ι ℂ) 1 := fun φ => by simp

theorem normBound_zero {c : ℝ} (hc : 0 ≤ c) : NormBound (0 : Matrix ι ι ℂ) c := fun φ => by
  simp only [map_zero, LinearMap.zero_apply, norm_zero]
  exact mul_nonneg hc (norm_nonneg φ)

theorem normBound_of_mem_unitaryGroup {U : Matrix ι ι ℂ} (hU : U ∈ unitaryGroup ι ℂ) :
    NormBound U 1 := fun φ => by
  rw [norm_toEuclideanLin_of_mem_unitaryGroup hU, one_mul]

/-- A diagonal matrix with entries of modulus at most `1` is a contraction. -/
theorem normBound_diagonal {d : ι → ℂ} (hd : ∀ i, ‖d i‖ ≤ 1) : NormBound (diagonal d) 1 :=
  fun φ => by
    refine le_mul_of_sq_le (norm_nonneg _) zero_le_one (norm_nonneg _) ?_
    rw [one_pow, one_mul, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine sum_le_sum fun i _ => ?_
    simp only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec_diagonal, norm_mul, mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hd i))

/-- A diagonal `0`/`1` matrix is a contraction. -/
theorem normBound_diagonal_ite (p : ι → Prop) [DecidablePred p] :
    NormBound (diagonal fun i => if p i then (1 : ℂ) else 0) 1 :=
  normBound_diagonal fun i => by split_ifs <;> simp

/-! ### Tensor products and controlled operators -/

/-- The slice `φ(k, ·)` of a vector on a product space. -/
private def row (φ : EuclideanSpace ℂ (κ × ι)) (k : κ) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i => φ.ofLp (k, i)

omit [DecidableEq ι] [DecidableEq κ] in
private theorem norm_sq_eq_sum_row (φ : EuclideanSpace ℂ (κ × ι)) :
    ‖φ‖ ^ 2 = ∑ k, ‖row φ k‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, row]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- Swapping the factors back gives Mathlib's `blockDiagonal`, with the control second. -/
theorem controlled_submatrix_swap (A : κ → Matrix ι ι ℂ) :
    (controlled A).submatrix Prod.swap Prod.swap = blockDiagonal A :=
  rfl

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
theorem controlled_sub_controlled (A B : κ → Matrix ι ι ℂ) :
    controlled A - controlled B = controlled fun k => A k - B k := by
  ext ⟨k, i⟩ ⟨k', j⟩
  simp only [Matrix.sub_apply, controlled_apply]
  split_ifs <;> simp

omit [Fintype ι] [DecidableEq ι] [Fintype κ] in
/-- `(∑ k, |k⟩⟨k| ⊗ A k) ⊗ 1 = ∑ k, |k⟩⟨k| ⊗ (A k ⊗ 1)`, up to the associator. -/
theorem controlled_kronecker_one {P : Type*} [DecidableEq P] (A : κ → Matrix ι ι ℂ) :
    controlled A ⊗ₖ (1 : Matrix P P ℂ) =
      (controlled fun k => A k ⊗ₖ (1 : Matrix P P ℂ)).submatrix (Equiv.prodAssoc κ ι P)
        (Equiv.prodAssoc κ ι P) := by
  ext ⟨⟨k, i⟩, p⟩ ⟨⟨k', j⟩, q⟩
  simp only [kronecker_apply, controlled_apply, submatrix_apply, Equiv.prodAssoc_apply, ite_mul,
    zero_mul]

/-- A matrix commutes with `diagonal d` if `d` takes the same value at the two ends of each of its
nonzero entries. -/
theorem mul_diagonal_eq_diagonal_mul_of_apply_ne_zero {O : Matrix ι ι ℂ} {d : ι → ℂ}
    (h : ∀ i j, O i j ≠ 0 → d i = d j) : O * diagonal d = diagonal d * O := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases hO : O i j = 0
  · simp [hO]
  · rw [h i j hO, mul_comm]

private theorem norm_reindex {α β : Type*} [Fintype α] [Fintype β] (f : α ≃ β) (u : β → ℂ) :
    ‖(WithLp.toLp 2 (u ∘ f) : EuclideanSpace ℂ α)‖ =
      ‖(WithLp.toLp 2 u : EuclideanSpace ℂ β)‖ := by
  simp only [EuclideanSpace.norm_eq, Function.comp_apply]
  exact congrArg Real.sqrt (f.sum_comp fun j => ‖u j‖ ^ 2)

/-- **Reindexing along an equivalence preserves a bound.** -/
theorem NormBound.submatrix {A : Matrix ι ι ℂ} {c : ℝ} (h : NormBound A c) (e : κ ≃ ι) :
    NormBound (A.submatrix e e) c := by
  intro v
  rw [Matrix.toLpLin_apply, submatrix_mulVec_equiv, norm_reindex]
  have h' := h (WithLp.toLp 2 (v.ofLp ∘ e.symm))
  rw [norm_reindex] at h'
  exact h'

/-- A controlled operator is bounded by the common bound of its blocks. -/
theorem normBound_controlled {A : κ → Matrix ι ι ℂ} {c : ℝ} (h : ∀ k, NormBound (A k) c) :
    NormBound (controlled A) c := by
  rcases lt_or_ge c 0 with hc | hc
  · rcases isEmpty_or_nonempty κ with hκ | ⟨⟨k⟩⟩
    · exact NormBound.of_isEmpty _ _
    · have := (h k).isEmpty_of_neg hc
      exact NormBound.of_isEmpty _ _
  intro φ
  have hrow (k : κ) : row ((controlled A).toEuclideanLin φ) k = (A k).toEuclideanLin (row φ k) := by
    ext i
    simp only [row, Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct,
      Fintype.sum_prod_type, controlled_apply, ite_mul, zero_mul, sum_ite_irrel, sum_const_zero,
      sum_ite_eq, mem_univ, ite_true]
  refine le_mul_of_sq_le (norm_nonneg _) hc (norm_nonneg _) ?_
  rw [norm_sq_eq_sum_row, norm_sq_eq_sum_row φ, mul_sum]
  exact sum_le_sum fun k _ => by rw [hrow]; exact (h k).norm_sq_le _

namespace NormBound

variable {A B : Matrix ι ι ℂ} {a b c : ℝ}

theorem one_kronecker (h : NormBound A c) : NormBound ((1 : Matrix κ κ ℂ) ⊗ₖ A) c := by
  rw [one_kronecker_eq_controlled]
  exact normBound_controlled fun _ => h

theorem kronecker_one (h : NormBound A c) : NormBound (A ⊗ₖ (1 : Matrix κ κ ℂ)) c := by
  rw [Matrix.kronecker_one, ← controlled_submatrix_swap]
  exact (normBound_controlled fun _ => h).submatrix (Equiv.prodComm ι κ)

theorem kronecker {B : Matrix κ κ ℂ} (hA : NormBound A a) (hB : NormBound B b) :
    NormBound (A ⊗ₖ B) (a * b) := by
  have h : A ⊗ₖ B = (A ⊗ₖ (1 : Matrix κ κ ℂ)) * ((1 : Matrix ι ι ℂ) ⊗ₖ B) := by
    rw [← mul_kronecker_mul, mul_one, one_mul]
  rw [h]
  exact hA.kronecker_one.mul hB.one_kronecker

end NormBound

/-! ### Orthogonal images and orthogonal supports -/

/-- Pythagoras for a pairwise orthogonal finite family. -/
theorem norm_sum_sq_of_pairwise_inner_eq_zero {N E : Type*} [Fintype N] [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (v : N → E) (h : Pairwise fun i j => ⟪v i, v j⟫_ℂ = 0) :
    ‖∑ i, v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  classical
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [inner_sum, sum_eq_single i (fun j _ hji => h (Ne.symm hji)) (by simp),
    inner_self_eq_norm_sq (𝕜 := ℂ)]

/-- Operators in a finite family with pairwise orthogonal images
(`(A i)ᴴ * A j = 0`) and pairwise orthogonal supports (`A i * (A j)ᴴ = 0`) have a sum bounded by
their common bound. -/
theorem NormBound.sum_of_orthogonal {N : Type*} [Fintype N] {A : N → Matrix ι ι ℂ} {c : ℝ}
    (hc : 0 ≤ c) (hA : ∀ i, NormBound (A i) c)
    (himg : Pairwise fun i j => (A i)ᴴ * A j = 0)
    (hsupp : Pairwise fun i j => A i * (A j)ᴴ = 0) :
    NormBound (∑ i, A i) c := by
  intro φ
  -- `K i` is the support of `A i`, and `ψ i` the projection of `φ` onto it.
  set K : N → Submodule ℂ (EuclideanSpace ℂ ι) := fun i => LinearMap.range (A i)ᴴ.toEuclideanLin
  set ψ : N → EuclideanSpace ℂ ι := fun i => (K i).starProjection φ
  have hker (i : N) (v : EuclideanSpace ℂ ι) (hv : v ∈ (K i)ᗮ) : (A i).toEuclideanLin v = 0 := by
    have h0 : ⟪(A i).toEuclideanLin v, (A i).toEuclideanLin v⟫_ℂ = 0 := by
      rw [inner_toEuclideanLin_left]
      exact Submodule.inner_left_of_mem_orthogonal (LinearMap.mem_range_self _ _) hv
    exact inner_self_eq_zero.mp h0
  have happ (i : N) : (A i).toEuclideanLin φ = (A i).toEuclideanLin (ψ i) := by
    have h := hker i _ ((K i).sub_starProjection_mem_orthogonal φ)
    rwa [map_sub, sub_eq_zero] at h
  have himg' : Pairwise fun i j =>
      ⟪(A i).toEuclideanLin φ, (A j).toEuclideanLin φ⟫_ℂ = 0 := by
    intro i j hij
    rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, himg hij, map_zero,
      LinearMap.zero_apply, inner_zero_right]
  have hψ : Pairwise fun i j => ⟪ψ i, ψ j⟫_ℂ = 0 := by
    intro i j hij
    obtain ⟨u, hu⟩ := LinearMap.mem_range.mp ((K i).starProjection_apply_mem φ)
    obtain ⟨w, hw⟩ := LinearMap.mem_range.mp ((K j).starProjection_apply_mem φ)
    simp only [ψ]
    rw [← hu, ← hw, inner_toEuclideanLin_left, conjTranspose_conjTranspose,
      ← toEuclideanLin_mul_apply, hsupp hij, map_zero, LinearMap.zero_apply, inner_zero_right]
  have hbessel : ∑ i, ‖ψ i‖ ^ 2 ≤ ‖φ‖ ^ 2 := by
    have horth : ⟪∑ i, ψ i, φ - ∑ i, ψ i⟫_ℂ = 0 := by
      rw [sum_inner]
      refine sum_eq_zero fun j _ => ?_
      rw [inner_sub_right, inner_sum,
        sum_eq_single j (fun i _ hij => hψ (Ne.symm hij)) (by simp), ← inner_sub_right,
        ← inner_conj_symm,
        (K j).starProjection_inner_eq_zero φ (ψ j) ((K j).starProjection_apply_mem φ), map_zero]
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [add_sub_cancel] at h
    rw [← norm_sum_sq_of_pairwise_inner_eq_zero ψ hψ, sq, sq, h]
    exact le_add_of_nonneg_right (mul_self_nonneg _)
  refine le_mul_of_sq_le (norm_nonneg _) hc (norm_nonneg _) ?_
  rw [map_sum, LinearMap.sum_apply, norm_sum_sq_of_pairwise_inner_eq_zero _ himg']
  calc ∑ i, ‖(A i).toEuclideanLin φ‖ ^ 2 = ∑ i, ‖(A i).toEuclideanLin (ψ i)‖ ^ 2 :=
        sum_congr rfl fun i _ => by rw [happ i]
    _ ≤ ∑ i, c ^ 2 * ‖ψ i‖ ^ 2 := sum_le_sum fun i _ => (hA i).norm_sq_le _
    _ = c ^ 2 * ∑ i, ‖ψ i‖ ^ 2 := (mul_sum _ _ _).symm
    _ ≤ c ^ 2 * ‖φ‖ ^ 2 := mul_le_mul_of_nonneg_left hbessel (sq_nonneg c)

/-- Two operators with orthogonal images (`Aᴴ * B = 0`) and orthogonal supports
(`A * Bᴴ = 0`) have a sum bounded by the larger of their bounds. -/
theorem NormBound.add_of_orthogonal {A B : Matrix ι ι ℂ} {a b : ℝ} (hA : NormBound A a)
    (hB : NormBound B b) (himg : Aᴴ * B = 0) (hsupp : A * Bᴴ = 0) :
    NormBound (A + B) (max a b) := by
  rcases lt_or_ge (max a b) 0 with hm | hm
  · have := hA.isEmpty_of_neg (lt_of_le_of_lt (le_max_left a b) hm)
    exact NormBound.of_isEmpty _ _
  have himg' : Bᴴ * A = 0 := by
    simpa [conjTranspose_mul] using congrArg conjTranspose himg
  have hsupp' : B * Aᴴ = 0 := by
    simpa [conjTranspose_mul] using congrArg conjTranspose hsupp
  have h := NormBound.sum_of_orthogonal (A := fun i : Bool => if i then A else B) hm
    (fun i => by
      cases i
      · exact hB.mono (le_max_right a b)
      · exact hA.mono (le_max_left a b))
    (by
      intro i j hij
      cases i <;> cases j <;> simp_all)
    (by
      intro i j hij
      cases i <;> cases j <;> simp_all)
  simpa [Fintype.sum_bool] using h

/-- The rank-one operator `|u⟩⟨v|` has norm at most `‖u‖ ‖v‖`. -/
theorem normBound_vecMulVec (u v : EuclideanSpace ℂ ι) :
    NormBound (vecMulVec u.ofLp (star v.ofLp)) (‖u‖ * ‖v‖) := fun φ => by
  rw [vecMulVec_toEuclideanLin, norm_smul, mul_comm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (norm_inner_le_norm v φ) (norm_nonneg u)

omit [DecidableEq ι] in
private theorem star_dotProduct_eq_inner (u v : EuclideanSpace ℂ ι) :
    star u.ofLp ⬝ᵥ v.ofLp = ⟪u, v⟫_ℂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]

/-- If `w ⊥ r`, then `|w⟩⟨r| - |r⟩⟨w|` has norm at
most `‖w‖ ‖r‖`. -/
theorem normBound_vecMulVec_sub_vecMulVec (w r : EuclideanSpace ℂ ι) (h : ⟪w, r⟫_ℂ = 0) :
    NormBound (vecMulVec w.ofLp (star r.ofLp) - vecMulVec r.ofLp (star w.ofLp)) (‖w‖ * ‖r‖) := by
  have h' : ⟪r, w⟫_ℂ = 0 := by rw [← inner_conj_symm, h, map_zero]
  have hsum := (normBound_vecMulVec w r).add_of_orthogonal (normBound_vecMulVec r w).neg ?_ ?_
  · rw [sub_eq_add_neg]
    rwa [mul_comm ‖r‖ ‖w‖, max_self] at hsum
  · rw [conjTranspose_vecMulVec, star_star, mul_neg, vecMulVec_mul_vecMulVec,
      star_dotProduct_eq_inner, h, zero_smul, neg_eq_zero]
    ext i j
    simp
  · rw [conjTranspose_neg, conjTranspose_vecMulVec, star_star, mul_neg, vecMulVec_mul_vecMulVec,
      star_dotProduct_eq_inner, h', zero_smul, neg_eq_zero]
    ext i j
    simp

/-- **Schur's test for Hermitian matrices**: if `M` is Hermitian and every row has `ℓ₁`-norm at
most `C`, then `NormBound M C`. -/
theorem normBound_of_hermitian_rowSum_le {M : Matrix ι ι ℂ} (hH : M.IsHermitian) {C : ℝ}
    (hrow : ∀ i, ∑ j, ‖M i j‖ ≤ C) : NormBound M C := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact NormBound.of_isEmpty M C
  have hC : 0 ≤ C := (sum_nonneg fun _ _ => norm_nonneg _).trans (hrow i₀)
  intro φ
  refine le_mul_of_sq_le (norm_nonneg _) hC (norm_nonneg _) ?_
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hstep (i : ι) :
      ‖(M.toEuclideanLin φ).ofLp i‖ ^ 2 ≤ C * ∑ j, ‖M i j‖ * ‖φ.ofLp j‖ ^ 2 := by
    have h1 : ‖(M.toEuclideanLin φ).ofLp i‖ ≤ ∑ j, ‖M i j‖ * ‖φ.ofLp j‖ := by
      simpa only [Matrix.toLpLin_apply, WithLp.ofLp_toLp, mulVec, dotProduct, norm_mul] using
        norm_sum_le univ fun j => M i j * φ.ofLp j
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun j => Real.sqrt ‖M i j‖) (fun j => Real.sqrt ‖M i j‖ * ‖φ.ofLp j‖)
    simp only [← mul_assoc, Real.mul_self_sqrt (norm_nonneg _), mul_pow,
      Real.sq_sqrt (norm_nonneg _)] at hcs
    calc ‖(M.toEuclideanLin φ).ofLp i‖ ^ 2
        ≤ (∑ j, ‖M i j‖ * ‖φ.ofLp j‖) ^ 2 := by gcongr
      _ ≤ (∑ j, ‖M i j‖) * (∑ j, ‖M i j‖ * ‖φ.ofLp j‖ ^ 2) := hcs
      _ ≤ C * ∑ j, ‖M i j‖ * ‖φ.ofLp j‖ ^ 2 := by gcongr; exact hrow i
  calc ∑ i, ‖(M.toEuclideanLin φ).ofLp i‖ ^ 2
      ≤ ∑ i, C * ∑ j, ‖M i j‖ * ‖φ.ofLp j‖ ^ 2 := sum_le_sum fun i _ => hstep i
    _ = C * ∑ j, (∑ i, ‖M i j‖) * ‖φ.ofLp j‖ ^ 2 := by
        rw [← mul_sum, sum_comm]
        exact congrArg (C * ·) (sum_congr rfl fun j _ => (sum_mul ..).symm)
    _ ≤ C * ∑ j, C * ‖φ.ofLp j‖ ^ 2 := by
        gcongr with j _
        have hcol : ∑ i, ‖M i j‖ = ∑ i, ‖M j i‖ := sum_congr rfl fun i _ => by
          rw [show M j i = star (M i j) from by
            simpa only [conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm,
            norm_star]
        exact hcol ▸ hrow j
    _ = C ^ 2 * ∑ j, ‖φ.ofLp j‖ ^ 2 := by rw [← mul_sum, ← mul_assoc, sq]

/-- Triangle inequality for finite linear combinations of bounded matrices. -/
theorem normBound_sum_smul {α β : Type*} [Fintype α] [DecidableEq α] (s : Finset β)
    (c : β → ℂ) (A : β → Matrix α α ℂ) (B : β → ℝ) (hA : ∀ i ∈ s, NormBound (A i) (B i)) :
    NormBound (∑ i ∈ s, c i • A i) (∑ i ∈ s, ‖c i‖ * B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using normBound_zero (ι := α) le_rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ((hA a (mem_insert_self a s)).smul (c a)).add
      (ih fun i hi => hA i (mem_insert_of_mem hi))

/-- Any product of operators bounded by `b` is bounded by `b ^ L.length`. -/
theorem normBound_listProd_of_le {α : Type*} [Fintype α] [DecidableEq α]
    (L : List (Matrix α α ℂ)) {b : ℝ} (hL : ∀ A ∈ L, NormBound A b) :
    NormBound L.prod (b ^ L.length) := by
  induction L with
  | nil => simpa only [List.prod_nil, List.length_nil, pow_zero] using normBound_one
  | cons A tl ih =>
    rw [List.prod_cons, List.length_cons, pow_succ']
    exact (hL A (List.mem_cons_self ..)).mul (ih fun B hB => hL B (List.mem_cons_of_mem _ hB))

/-- Any product of contractions (`NormBound A 1`) is a contraction. -/
theorem normBound_listProd_of_normBound_one {α : Type*} [Fintype α] [DecidableEq α]
    (L : List (Matrix α α ℂ)) (hL : ∀ A ∈ L, NormBound A 1) :
    NormBound L.prod 1 := by
  simpa only [one_pow] using normBound_listProd_of_le L hL

/-- Hybrid telescoping bound for products of bounded operators: if each `A ∈ l₁` is a
contraction, each `B ∈ l₂` has bound `b ≥ 1`, and corresponding factors differ by at most `δ ≥ 0`,
then `NormBound (l₁.prod - l₂.prod) (l₁.length * δ * b ^ l₁.length)`. -/
theorem normBound_listProd_sub {α : Type*} [Fintype α] [DecidableEq α] :
    ∀ (l₁ l₂ : List (Matrix α α ℂ)) {b δ : ℝ}, 1 ≤ b → 0 ≤ δ →
      (hlen : l₁.length = l₂.length) →
      (∀ A ∈ l₁, NormBound A 1) →
      (∀ B ∈ l₂, NormBound B b) →
      (∀ i : Fin l₁.length, NormBound (l₁[i] - l₂[i.cast hlen]) δ) →
      NormBound (l₁.prod - l₂.prod) ((l₁.length : ℝ) * δ * b ^ l₁.length)
  | [], [], _, _, _, _, _, _, _, _ => by
    simp only [List.prod_nil, sub_self, List.length_nil, Nat.cast_zero, zero_mul]
    exact normBound_zero le_rfl
  | A :: l₁, B :: l₂, b, δ, hb, hδ, hlen, h1, h2, hstep => by
    have hlen' : l₁.length = l₂.length := Nat.succ.inj hlen
    have hl₂ : NormBound l₂.prod (b ^ l₁.length) :=
      hlen' ▸ normBound_listProd_of_le l₂ fun x hx => h2 x (List.mem_cons_of_mem _ hx)
    have hih := normBound_listProd_sub l₁ l₂ hb hδ hlen'
      (fun x hx => h1 x (List.mem_cons_of_mem _ hx))
      (fun x hx => h2 x (List.mem_cons_of_mem _ hx))
      (fun i => hstep ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩)
    have hsplit : (A :: l₁).prod - (B :: l₂).prod =
        A * (l₁.prod - l₂.prod) + (A - B) * l₂.prod := by
      simp only [List.prod_cons, Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hsplit, List.length_cons]
    refine (((h1 A (List.mem_cons_self ..)).mul hih).add
      ((hstep ⟨0, Nat.succ_pos _⟩).mul hl₂)).mono ?_
    have hpow_le : b ^ l₁.length ≤ b ^ (l₁.length + 1) := pow_le_pow_right₀ hb (Nat.le_succ _)
    rw [one_mul, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_mul]
    gcongr

end Cslib.Quantum.CompressedOracle
