/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTranspose
public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.Bipartite
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The 3×3 Tiles Unextendible Product Basis and Bound Entanglement

This module introduces the positive partial transpose predicate (`Cslib.Quantum.IsPPT`, over
`Matrix.partialTransposeRight`) and separability of bipartite quantum
states (`Cslib.Quantum.IsSeparable`), and formalizes the `3 × 3` Tiles Unextendible Product Basis
of [Bennett et al.][BennettDiVincenzoMorShorSmolinTerhal1999].

The five orthonormal product states `tilesUPBVec 0, ..., tilesUPBVec 4` in `ℂ^3 ⊗ ℂ^3` span a
five-dimensional subspace whose orthogonal complement has rank-4 projector
`tilesUPBProj = 1 - ∑ j, |ψ_j⟩⟨ψ_j|`. Using the cyclic `ℤ₄` symmetry of the first four tiles, we
establish an explicit rational upper bound `< 1`: every unit product state has overlap strictly
below `6560 / 6561` with `tilesUPBProj`, and hence every separable state satisfies
`Re(Tr(tilesUPBProj * ρ)) ≤ 6560 / 6561`.

Normalizing the projector gives the mixed state `tilesUPBState = (1 / 4) • tilesUPBProj`, which is
a valid density matrix invariant under both partial transposes (hence PPT), yet has unit overlap
with `tilesUPBProj` and is therefore entangled (a PPT bound-entangled state).

## Main definitions

* `Cslib.Quantum.IsPPT`: positive semidefiniteness of the partial transpose.
* `Cslib.Quantum.IsSeparable`: finite convex combinations of pure product states.
* `Cslib.Quantum.tilesLeft`, `Cslib.Quantum.tilesRight`, `Cslib.Quantum.tilesUPBVec`: the five
  `3 × 3` Tiles UPB factor and product states.
* `Cslib.Quantum.tilesUPBProj`: rank-4 orthogonal projector onto the Tiles UPB complement.
* `Cslib.Quantum.tilesUPBState`: the bound-entangled PPT density matrix `(1 / 4) • tilesUPBProj`.

## Main results

* `Cslib.Quantum.separable_trace_mul_le`: upper bounds on product-state expectations extend to all
  separable states.
* `Cslib.Quantum.inner_tilesUPBVec`: the five Tiles UPB vectors are orthonormal.
* `Cslib.Quantum.tilesUPBProj_posSemidef`, `Cslib.Quantum.tilesUPBProj_trace`,
  `Cslib.Quantum.partialTransposeRight_tilesUPBProj`: `tilesUPBProj` is a
  partial-transpose-invariant rank-4 orthogonal projector.
* `Cslib.Quantum.tilesUPBProj_prodState_lt`: every unit product state has overlap strictly less than
  `6560 / 6561` with `tilesUPBProj`.
* `Cslib.Quantum.tilesUPB_unextendible`: no nonzero product vector is orthogonal to all five tiles.
* `Cslib.Quantum.tilesUPBProj_separable_le`: every separable state satisfies
  `Re(Tr(tilesUPBProj * ρ)) ≤ 6560 / 6561`.
* `Cslib.Quantum.isDensityMatrix_tilesUPBState`, `Cslib.Quantum.isPPT_tilesUPBState`,
  `Cslib.Quantum.not_isSeparable_tilesUPBState`: `tilesUPBState` is a PPT entangled density matrix.

## References

* [C. H. Bennett, D. P. DiVincenzo, T. Mor, P. W. Shor, J. A. Smolin, and B. M. Terhal,
  *Unextendible Product Bases and Bound Entanglement*][BennettDiVincenzoMorShorSmolinTerhal1999]
-/

public section

namespace Cslib.Quantum

open _root_.Matrix Finset
open scoped BigOperators Kronecker ComplexOrder

variable {ι κ : Type*}

/-! ### Partial transpose and separability -/

/-- A bipartite matrix has **positive partial transpose** (PPT) if its partial transpose over the
second system is positive semidefinite. -/
@[expose] def IsPPT (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Prop :=
  (partialTransposeRight ρ).PosSemidef

/-- A bipartite matrix is **separable** if it is a finite convex combination of pure product
states. -/
@[expose] def IsSeparable [Fintype ι] [Fintype κ] (ρ : Matrix (ι × κ) (ι × κ) ℂ) : Prop :=
  ∃ (n : ℕ) (w : Fin n → ℝ) (u : Fin n → EuclideanSpace ℂ ι) (v : Fin n → EuclideanSpace ℂ κ),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, ‖u i‖ = 1) ∧ (∀ i, ‖v i‖ = 1) ∧
    ρ = ∑ i, (w i : ℂ) • pureState (prodState (u i) (v i))

theorem isSeparable_pureState_prodState [Fintype ι] [Fintype κ]
    {u : EuclideanSpace ℂ ι} {v : EuclideanSpace ℂ κ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    IsSeparable (pureState (prodState u v)) :=
  ⟨1, fun _ => 1, fun _ => u, fun _ => v,
    fun _ => zero_le_one,
    by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_one, mul_one],
    fun _ => hu, fun _ => hv,
    by simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Complex.ofReal_one,
      one_smul]⟩

/-- Any real upper bound on `Re(Tr(M * |u ⊗ v⟩⟨u ⊗ v|))` over all unit product states extends by
convexity to every separable state. -/
theorem separable_trace_mul_le [Fintype ι] [Fintype κ]
    (M : Matrix (ι × κ) (ι × κ) ℂ) (c : ℝ)
    (hM : ∀ (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ),
      ‖u‖ = 1 → ‖v‖ = 1 → (M * pureState (prodState u v)).trace.re ≤ c)
    {ρ : Matrix (ι × κ) (ι × κ) ℂ} (hρ : IsSeparable ρ) :
    (M * ρ).trace.re ≤ c := by
  rcases hρ with ⟨n, w, u, v, hw, hwsum, hu, hv, rfl⟩
  rw [Matrix.mul_sum, trace_sum, Complex.re_sum]
  calc ∑ i : Fin n, (M * ((w i : ℂ) • pureState (prodState (u i) (v i)))).trace.re
      = ∑ i : Fin n, w i * (M * pureState (prodState (u i) (v i))).trace.re := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    _ ≤ ∑ i : Fin n, w i * c := by
          refine Finset.sum_le_sum fun i _ => ?_
          exact mul_le_mul_of_nonneg_left (hM (u i) (v i) (hu i) (hv i)) (hw i)
    _ = (∑ i : Fin n, w i) * c := (Finset.sum_mul _ _ _).symm
    _ = c := by rw [hwsum, one_mul]

private theorem pureState_prodState (u : EuclideanSpace ℂ ι) (v : EuclideanSpace ℂ κ) :
    pureState (prodState u v) = pureState u ⊗ₖ pureState v := by
  ext ⟨i, k⟩ ⟨i', k'⟩
  simp only [pureState_apply, prodState_apply, kroneckerMap_apply, star_mul']
  ring

private theorem pureState_conjTranspose (ψ : EuclideanSpace ℂ ι) :
    (pureState ψ)ᴴ = pureState ψ :=
  (posSemidef_pureState ψ).isHermitian.eq

private theorem pureState_mul_pureState [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    pureState ψ * pureState φ = inner ℂ ψ φ • vecMulVec ψ.ofLp (star φ.ofLp) := by
  have h (u : EuclideanSpace ℂ ι) : pureState u = vecMulVec u.ofLp (star u.ofLp) := by
    ext i j
    simp only [pureState_apply, vecMulVec_apply, Pi.star_apply]
  rw [h ψ, h φ, vecMulVec_mul_vecMulVec, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct]
  ext i j
  simp only [vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  ring

private theorem pureState_mul_pureState_of_inner_eq_zero [Fintype ι]
    {ψ φ : EuclideanSpace ℂ ι} (h : inner ℂ ψ φ = 0) :
    pureState ψ * pureState φ = 0 := by
  rw [pureState_mul_pureState, h, zero_smul]

private theorem trace_pureState_mul_pureState [Fintype ι] (ψ φ : EuclideanSpace ℂ ι) :
    (pureState ψ * pureState φ).trace = ((‖inner ℂ ψ φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [pureState_mul_pureState, trace_smul, smul_eq_mul, trace_vecMulVec,
    ← EuclideanSpace.inner_eq_star_dotProduct, ← inner_conj_symm φ ψ,
    Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-! ### The 3×3 Tiles UPB vectors -/

/-- Left tensor factors of the five `3 × 3` Tiles UPB product states. -/
@[expose] noncomputable def tilesLeft (j : Fin 5) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i =>
    ((match j.val, i.val with
      | 0, 0 => 1
      | 1, 0 => (Real.sqrt 2)⁻¹
      | 1, 1 => -(Real.sqrt 2)⁻¹
      | 2, 2 => 1
      | 3, 1 => (Real.sqrt 2)⁻¹
      | 3, 2 => -(Real.sqrt 2)⁻¹
      | 4, _ => (Real.sqrt 3)⁻¹
      | _, _ => 0 : ℝ) : ℂ)

/-- Right tensor factors of the five `3 × 3` Tiles UPB product states. -/
@[expose] noncomputable def tilesRight (j : Fin 5) : EuclideanSpace ℂ (Fin 3) :=
  WithLp.toLp 2 fun i =>
    ((match j.val, i.val with
      | 0, 0 => (Real.sqrt 2)⁻¹
      | 0, 1 => -(Real.sqrt 2)⁻¹
      | 1, 2 => 1
      | 2, 1 => (Real.sqrt 2)⁻¹
      | 2, 2 => -(Real.sqrt 2)⁻¹
      | 3, 0 => 1
      | 4, _ => (Real.sqrt 3)⁻¹
      | _, _ => 0 : ℝ) : ℂ)

/-- The five `3 × 3` Tiles Unextendible Product Basis states of Bennett et al. (1999). -/
@[expose] noncomputable def tilesUPBVec (j : Fin 5) : EuclideanSpace ℂ (Fin 3 × Fin 3) :=
  prodState (tilesLeft j) (tilesRight j)

/-- Each Tiles UPB basis vector is the explicit product state of `tilesLeft j` and
`tilesRight j`. -/
@[simp] theorem tilesUPBVec_eq_prodState (j : Fin 5) :
    tilesUPBVec j = prodState (tilesLeft j) (tilesRight j) :=
  rfl

private theorem tilesRight_eq_tilesLeft (j : Fin 5) :
    tilesRight j = tilesLeft (match j.val with | 0 => 1 | 1 => 2 | 2 => 3 | 3 => 0 | _ => 4) := by
  ext i
  fin_cases j <;> fin_cases i <;> rfl

private theorem star_tilesLeft_apply (j : Fin 5) (i : Fin 3) :
    star ((tilesLeft j).ofLp i) = (tilesLeft j).ofLp i := by
  simp only [tilesLeft, Complex.star_def, Complex.conj_ofReal]

private theorem star_tilesRight_apply (j : Fin 5) (i : Fin 3) :
    star ((tilesRight j).ofLp i) = (tilesRight j).ofLp i := by
  rw [tilesRight_eq_tilesLeft]; exact star_tilesLeft_apply _ i

private theorem norm_ofReal_sq (r : ℝ) : ‖(r : ℂ)‖ ^ 2 = r ^ 2 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem norm_tilesLeft (j : Fin 5) : ‖tilesLeft j‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, EuclideanSpace.norm_sq_eq,
    Fin.sum_univ_three]
  simp only [tilesLeft, norm_ofReal_sq]
  fin_cases j
  · change (1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 = 1; norm_num
  · change ((Real.sqrt 2)⁻¹) ^ 2 + (-(Real.sqrt 2)⁻¹) ^ 2 + 0 ^ 2 = 1
    rw [neg_sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  · change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1; norm_num
  · change (0 : ℝ) ^ 2 + ((Real.sqrt 2)⁻¹) ^ 2 + (-(Real.sqrt 2)⁻¹) ^ 2 = 1
    rw [neg_sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  · change ((Real.sqrt 3)⁻¹) ^ 2 + ((Real.sqrt 3)⁻¹) ^ 2 + ((Real.sqrt 3)⁻¹) ^ 2 = 1
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num

theorem norm_tilesRight (j : Fin 5) : ‖tilesRight j‖ = 1 := by
  rw [tilesRight_eq_tilesLeft]; exact norm_tilesLeft _

theorem norm_tilesUPBVec (j : Fin 5) : ‖tilesUPBVec j‖ = 1 := by
  rw [tilesUPBVec, norm_prodState, norm_tilesLeft, norm_tilesRight, mul_one]

/-- The five Tiles UPB vectors form an orthonormal family in `ℂ^3 ⊗ ℂ^3`. -/
theorem inner_tilesUPBVec (i j : Fin 5) :
    inner ℂ (tilesUPBVec i) (tilesUPBVec j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, inner_self_eq_norm_sq_to_K, norm_tilesUPBVec]
    norm_num
  · rw [ite_eq_right hij, tilesUPBVec, tilesUPBVec, inner_prodState,
      EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Pi.star_apply, star_tilesLeft_apply, star_tilesRight_apply]
    fin_cases i <;> fin_cases j <;>
      first
      | exact (hij rfl).elim
      | (simp only [tilesLeft, tilesRight, Fin.val_zero, Fin.val_one, Fin.val_two]; push_cast; ring)

theorem partialTransposeRight_pureState_tilesUPBVec (j : Fin 5) :
    partialTransposeRight (pureState (tilesUPBVec j)) = pureState (tilesUPBVec j) := by
  rw [tilesUPBVec, pureState_prodState, partialTransposeRight_kronecker]
  congr 1
  ext k k'
  simp only [Matrix.transpose_apply, pureState_apply, star_tilesRight_apply]
  ring

theorem partialTransposeLeft_pureState_tilesUPBVec (j : Fin 5) :
    partialTransposeLeft (pureState (tilesUPBVec j)) = pureState (tilesUPBVec j) := by
  rw [partialTransposeLeft_eq_transpose_partialTransposeRight,
    partialTransposeRight_pureState_tilesUPBVec]
  ext p q
  simp only [Matrix.transpose_apply, pureState_apply, tilesUPBVec, prodState_apply, star_mul',
    star_tilesLeft_apply, star_tilesRight_apply]
  ring

/-! ### The rank-4 orthogonal complement projector -/

/-- Orthogonal projector onto the 4-dimensional complement of the `3 × 3` Tiles UPB subspace. -/
@[expose] noncomputable def tilesUPBProj : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  1 - ∑ j : Fin 5, pureState (tilesUPBVec j)

private theorem sum_pureState_tilesUPBVec_idem :
    (∑ j : Fin 5, pureState (tilesUPBVec j)) * (∑ j : Fin 5, pureState (tilesUPBVec j)) =
      ∑ j : Fin 5, pureState (tilesUPBVec j) := by
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single i]
  · exact pureState_mul_self_of_norm_eq_one _ (norm_tilesUPBVec i)
  · intro j _ hji
    exact pureState_mul_pureState_of_inner_eq_zero
      (by rw [inner_tilesUPBVec, ite_eq_right (Ne.symm hji)])
  · intro hi
    exact (hi (Finset.mem_univ i)).elim

theorem tilesUPBProj_conjTranspose : tilesUPBProjᴴ = tilesUPBProj := by
  simp only [tilesUPBProj, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => pureState_conjTranspose _

theorem tilesUPBProj_idem : tilesUPBProj * tilesUPBProj = tilesUPBProj := by
  simp only [tilesUPBProj, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    sum_pureState_tilesUPBVec_idem]
  abel

theorem tilesUPBProj_posSemidef : tilesUPBProj.PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self tilesUPBProj
  rwa [tilesUPBProj_conjTranspose, tilesUPBProj_idem] at h

theorem tilesUPBProj_trace : tilesUPBProj.trace = 4 := by
  simp only [tilesUPBProj, trace_sub, trace_one, trace_sum, Fintype.card_prod, Fintype.card_fin]
  have hsum : ∑ j : Fin 5, (pureState (tilesUPBVec j)).trace = 5 := by
    calc ∑ j : Fin 5, (pureState (tilesUPBVec j)).trace
        = ∑ _j : Fin 5, (1 : ℂ) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [trace_pureState, norm_tilesUPBVec]
            norm_num
      _ = 5 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
            norm_num
  rw [hsum]
  norm_num

theorem partialTransposeRight_tilesUPBProj :
    partialTransposeRight tilesUPBProj = tilesUPBProj := by
  simp only [tilesUPBProj, partialTransposeRight_sub, partialTransposeRight_one,
    partialTransposeRight_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => partialTransposeRight_pureState_tilesUPBVec j

theorem partialTransposeLeft_tilesUPBProj :
    partialTransposeLeft tilesUPBProj = tilesUPBProj := by
  simp only [tilesUPBProj, partialTransposeLeft_sub, partialTransposeLeft_one,
    partialTransposeLeft_sum]
  congr 1
  exact Finset.sum_congr rfl fun j _ => partialTransposeLeft_pureState_tilesUPBVec j

/-! ### Explicit rational quantitative unextendibility bound -/

private theorem one_sub_trace_tilesUPBProj_mul_pureState_prodState_sum
    (u v : EuclideanSpace ℂ (Fin 3)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1 - (tilesUPBProj * pureState (prodState u v)).trace.re =
      ∑ j : Fin 5, ‖inner ℂ (tilesUPBVec j) (prodState u v)‖ ^ 2 := by
  have htr : (tilesUPBProj * pureState (prodState u v)).trace =
      1 - ∑ j : Fin 5, ((‖inner ℂ (tilesUPBVec j) (prodState u v)‖ ^ 2 : ℝ) : ℂ) := by
    rw [tilesUPBProj, Matrix.sub_mul, Matrix.one_mul, Matrix.sum_mul, trace_sub, trace_sum,
      trace_pureState, norm_prodState, hu, hv]
    simp only [mul_one, one_pow, Complex.ofReal_one]
    congr 1
    exact Finset.sum_congr rfl fun j _ => trace_pureState_mul_pureState _ _
  rw [htr, Complex.sub_re, Complex.one_re, Complex.re_sum]
  simp only [Complex.ofReal_re]
  ring

/-- Explicit five-term decomposition of `1 - Re(Tr(tilesUPBProj * |u ⊗ v⟩⟨u ⊗ v|))` for unit
vectors `u, v ∈ ℂ^3`. -/
private theorem one_sub_trace_tilesUPBProj_mul_pureState_prodState
    (u v : EuclideanSpace ℂ (Fin 3)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1 - (tilesUPBProj * pureState (prodState u v)).trace.re =
      (1 / 2 : ℝ) * ‖u.ofLp 0‖ ^ 2 * ‖v.ofLp 0 - v.ofLp 1‖ ^ 2 +
      (1 / 2 : ℝ) * ‖u.ofLp 0 - u.ofLp 1‖ ^ 2 * ‖v.ofLp 2‖ ^ 2 +
      (1 / 2 : ℝ) * ‖u.ofLp 2‖ ^ 2 * ‖v.ofLp 1 - v.ofLp 2‖ ^ 2 +
      (1 / 2 : ℝ) * ‖u.ofLp 1 - u.ofLp 2‖ ^ 2 * ‖v.ofLp 0‖ ^ 2 +
      (1 / 9 : ℝ) * ‖u.ofLp 0 + u.ofLp 1 + u.ofLp 2‖ ^ 2 *
        ‖v.ofLp 0 + v.ofLp 1 + v.ofLp 2‖ ^ 2 := by
  rw [one_sub_trace_tilesUPBProj_mul_pureState_prodState_sum u v hu hv, Fin.sum_univ_five]
  have hterm (j : Fin 5) :
      ‖inner ℂ (tilesUPBVec j) (prodState u v)‖ ^ 2 =
        ‖inner ℂ (tilesLeft j) u‖ ^ 2 * ‖inner ℂ (tilesRight j) v‖ ^ 2 := by
    rw [tilesUPBVec, inner_prodState, norm_mul, mul_pow]
  simp only [hterm, tilesRight_eq_tilesLeft]
  have hinner_left (w : EuclideanSpace ℂ (Fin 3)) :
      ‖inner ℂ (tilesLeft 0) w‖ ^ 2 = ‖w.ofLp 0‖ ^ 2 ∧
      ‖inner ℂ (tilesLeft 1) w‖ ^ 2 = (1 / 2 : ℝ) * ‖w.ofLp 0 - w.ofLp 1‖ ^ 2 ∧
      ‖inner ℂ (tilesLeft 2) w‖ ^ 2 = ‖w.ofLp 2‖ ^ 2 ∧
      ‖inner ℂ (tilesLeft 3) w‖ ^ 2 = (1 / 2 : ℝ) * ‖w.ofLp 1 - w.ofLp 2‖ ^ 2 ∧
      ‖inner ℂ (tilesLeft 4) w‖ ^ 2 = (1 / 3 : ℝ) * ‖w.ofLp 0 + w.ofLp 1 + w.ofLp 2‖ ^ 2 := by
    have hdot (j : Fin 5) :
        inner ℂ (tilesLeft j) w =
          w.ofLp 0 * (tilesLeft j).ofLp 0 + w.ofLp 1 * (tilesLeft j).ofLp 1 +
            w.ofLp 2 * (tilesLeft j).ofLp 2 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_three]
      simp only [Pi.star_apply, star_tilesLeft_apply]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hdot 0, show w.ofLp 0 * (tilesLeft 0).ofLp 0 + w.ofLp 1 * (tilesLeft 0).ofLp 1 +
          w.ofLp 2 * (tilesLeft 0).ofLp 2 = w.ofLp 0 by simp [tilesLeft]]
    · rw [hdot 1, show w.ofLp 0 * (tilesLeft 1).ofLp 0 + w.ofLp 1 * (tilesLeft 1).ofLp 1 +
          w.ofLp 2 * (tilesLeft 1).ofLp 2 =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (w.ofLp 0 - w.ofLp 1) by
            simp [tilesLeft]
            ring,
        norm_mul, mul_pow, norm_inv_sqrt_sq (by norm_num), one_div]
    · rw [hdot 2, show w.ofLp 0 * (tilesLeft 2).ofLp 0 + w.ofLp 1 * (tilesLeft 2).ofLp 1 +
          w.ofLp 2 * (tilesLeft 2).ofLp 2 = w.ofLp 2 by simp [tilesLeft]]
    · rw [hdot 3, show w.ofLp 0 * (tilesLeft 3).ofLp 0 + w.ofLp 1 * (tilesLeft 3).ofLp 1 +
          w.ofLp 2 * (tilesLeft 3).ofLp 2 =
          (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (w.ofLp 1 - w.ofLp 2) by
            simp [tilesLeft]
            ring,
        norm_mul, mul_pow, norm_inv_sqrt_sq (by norm_num), one_div]
    · rw [hdot 4, show w.ofLp 0 * (tilesLeft 4).ofLp 0 + w.ofLp 1 * (tilesLeft 4).ofLp 1 +
          w.ofLp 2 * (tilesLeft 4).ofLp 2 =
          (((Real.sqrt 3)⁻¹ : ℝ) : ℂ) * (w.ofLp 0 + w.ofLp 1 + w.ofLp 2) by
            simp [tilesLeft]
            ring,
        norm_mul, mul_pow, norm_inv_sqrt_sq (by norm_num), one_div]
  obtain ⟨hL0, hL1, hL2, hL3, hL4⟩ := hinner_left u
  obtain ⟨hR3, hR0, hR1, hR2, hR4⟩ := hinner_left v
  change ‖inner ℂ (tilesLeft 0) u‖ ^ 2 * ‖inner ℂ (tilesLeft 1) v‖ ^ 2 +
    ‖inner ℂ (tilesLeft 1) u‖ ^ 2 * ‖inner ℂ (tilesLeft 2) v‖ ^ 2 +
    ‖inner ℂ (tilesLeft 2) u‖ ^ 2 * ‖inner ℂ (tilesLeft 3) v‖ ^ 2 +
    ‖inner ℂ (tilesLeft 3) u‖ ^ 2 * ‖inner ℂ (tilesLeft 0) v‖ ^ 2 +
    ‖inner ℂ (tilesLeft 4) u‖ ^ 2 * ‖inner ℂ (tilesLeft 4) v‖ ^ 2 = _
  rw [hL0, hR0, hL1, hR1, hL2, hR2, hL3, hR3, hL4, hR4]
  ring

private noncomputable def tilesOverlapSum (u0 u1 u2 v0 v1 v2 : ℂ) : ℝ :=
  (1 / 2 : ℝ) * ‖u0‖ ^ 2 * ‖v0 - v1‖ ^ 2 +
  (1 / 2 : ℝ) * ‖u0 - u1‖ ^ 2 * ‖v2‖ ^ 2 +
  (1 / 2 : ℝ) * ‖u2‖ ^ 2 * ‖v1 - v2‖ ^ 2 +
  (1 / 2 : ℝ) * ‖u1 - u2‖ ^ 2 * ‖v0‖ ^ 2 +
  (1 / 9 : ℝ) * ‖u0 + u1 + u2‖ ^ 2 * ‖v0 + v1 + v2‖ ^ 2

private theorem tilesOverlapSum_rot (u0 u1 u2 v0 v1 v2 : ℂ) :
    tilesOverlapSum v2 v1 v0 u0 u1 u2 = tilesOverlapSum u0 u1 u2 v0 v1 v2 := by
  simp only [tilesOverlapSum]
  have h1 : ‖v2 - v1‖ = ‖v1 - v2‖ := norm_sub_rev v2 v1
  have h2 : ‖v1 - v0‖ = ‖v0 - v1‖ := norm_sub_rev v1 v0
  have h3 : v2 + v1 + v0 = v0 + v1 + v2 := by ring
  rw [h1, h2, h3]
  ring

private theorem tilesOverlapSum_rev (u0 u1 u2 v0 v1 v2 : ℂ) :
    tilesOverlapSum u2 u1 u0 v2 v1 v0 = tilesOverlapSum u0 u1 u2 v0 v1 v2 :=
  (tilesOverlapSum_rot v2 v1 v0 u0 u1 u2).trans (tilesOverlapSum_rot u0 u1 u2 v0 v1 v2)

private theorem prod_lt_of_half_sq_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : (1 / 2 : ℝ) * a ^ 2 * b ^ 2 ≤ 1 / 6561) : a * b < 1 / 57 := by
  have hab : 0 ≤ a * b := mul_nonneg ha hb
  have hsq : (a * b) ^ 2 < (1 / 57 : ℝ) ^ 2 := by
    have h1 : (a * b) ^ 2 = a ^ 2 * b ^ 2 := mul_pow a b 2
    linarith only [h, h1]
  nlinarith only [hab, hsq]

private theorem lt_div_of_le_mul_lt {a b c d : ℝ} (hb : 0 ≤ b) (hc : 0 < c)
    (hca : c ≤ a) (hab : a * b < d) : b < d / c := by
  rw [lt_div_iff₀ hc]
  calc b * c = c * b := mul_comm b c
    _ ≤ a * b := mul_le_mul_of_nonneg_right hca hb
    _ < d := hab

/-- Core rational contradiction under the WLOG symmetry-reduced regime
`‖u0 + u1 + u2‖ < 1 / 5` and `‖u2‖ ≤ ‖u0‖`. -/
private theorem tilesOverlapSum_gt_of_reduced (u0 u1 u2 v0 v1 v2 : ℂ)
    (hu : ‖u0‖ ^ 2 + ‖u1‖ ^ 2 + ‖u2‖ ^ 2 = 1)
    (hv : ‖v0‖ ^ 2 + ‖v1‖ ^ 2 + ‖v2‖ ^ 2 = 1)
    (hsum : ‖u0 + u1 + u2‖ < 1 / 5)
    (hle : ‖u2‖ ≤ ‖u0‖)
    (hS : tilesOverlapSum u0 u1 u2 v0 v1 v2 ≤ 1 / 6561) : False := by
  unfold tilesOverlapSum at hS
  have h1 : 0 ≤ (1 / 2 : ℝ) * ‖u0‖ ^ 2 * ‖v0 - v1‖ ^ 2 := by positivity
  have h2 : 0 ≤ (1 / 2 : ℝ) * ‖u0 - u1‖ ^ 2 * ‖v2‖ ^ 2 := by positivity
  have h3 : 0 ≤ (1 / 2 : ℝ) * ‖u2‖ ^ 2 * ‖v1 - v2‖ ^ 2 := by positivity
  have h4 : 0 ≤ (1 / 2 : ℝ) * ‖u1 - u2‖ ^ 2 * ‖v0‖ ^ 2 := by positivity
  have h5 : 0 ≤ (1 / 9 : ℝ) * ‖u0 + u1 + u2‖ ^ 2 * ‖v0 + v1 + v2‖ ^ 2 := by positivity
  have hbound {x y : ℂ} (h : (1 / 2 : ℝ) * ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ 1 / 6561) : ‖x‖ * ‖y‖ < 1 / 57 :=
    prod_lt_of_half_sq_le (norm_nonneg x) (norm_nonneg y) h
  have hp1 : ‖u0‖ * ‖v0 - v1‖ < 1 / 57 := hbound (by linarith only [hS, h2, h3, h4, h5])
  have hp2 : ‖v2‖ * ‖u0 - u1‖ < 1 / 57 :=
    mul_comm ‖u0 - u1‖ ‖v2‖ ▸ hbound (by linarith only [hS, h1, h3, h4, h5])
  have hp3 : ‖u2‖ * ‖v1 - v2‖ < 1 / 57 := hbound (by linarith only [hS, h1, h2, h4, h5])
  have hp4 : ‖v0‖ * ‖u1 - u2‖ < 1 / 57 :=
    mul_comm ‖u1 - u2‖ ‖v0‖ ▸ hbound (by linarith only [hS, h1, h2, h3, h5])
  have hdiv {a b c r : ℝ} (hb : 0 ≤ b) (hc : 0 < c) (hca : c ≤ a)
      (hab : a * b < 1 / 57) (hr : 1 / 57 / c = r) : b < r :=
    hr ▸ lt_div_of_le_mul_lt hb hc hca hab
  -- Step 1: ‖u0‖ ≥ 1 / 3
  have hm : 1 / 3 ≤ ‖u0‖ := by
    by_contra hm_not
    have hm_lt : ‖u0‖ < 1 / 3 := not_le.mp hm_not
    have hu1_le : ‖u1‖ ≤ ‖u0 + u1 + u2‖ + ‖u0‖ + ‖u2‖ := by
      have hEq : u1 = (u0 + u1 + u2) - u0 - u2 := by ring
      calc ‖u1‖ = ‖(u0 + u1 + u2) - u0 - u2‖ := congrArg norm hEq
        _ ≤ ‖(u0 + u1 + u2) - u0‖ + ‖u2‖ := norm_sub_le _ _
        _ ≤ (‖u0 + u1 + u2‖ + ‖u0‖) + ‖u2‖ := by gcongr; exact norm_sub_le _ _
    have hu1_lt : ‖u1‖ < 13 / 15 := by linarith only [hu1_le, hsum, hm_lt, hle]
    have hu2_lt : ‖u2‖ < 1 / 3 := by linarith only [hle, hm_lt]
    have hsq0 : ‖u0‖ ^ 2 < (1 / 3 : ℝ) ^ 2 := by nlinarith [norm_nonneg u0]
    have hsq2 : ‖u2‖ ^ 2 < (1 / 3 : ℝ) ^ 2 := by nlinarith [norm_nonneg u2]
    have hsq1 : ‖u1‖ ^ 2 < (13 / 15 : ℝ) ^ 2 := by nlinarith [norm_nonneg u1]
    linarith only [hu, hsq0, hsq1, hsq2]
  -- Step 2: ‖v0 - v1‖ < 1 / 19
  have hv01 : ‖v0 - v1‖ < 1 / 19 := hdiv (norm_nonneg _) (by norm_num) hm hp1 (by norm_num)
  -- Case split on ‖v2‖ ≥ 1 / 7 vs ‖v2‖ < 1 / 7
  by_cases hv2 : 1 / 7 ≤ ‖v2‖
  · have hu01 : ‖u0 - u1‖ < 7 / 57 := hdiv (norm_nonneg _) (by norm_num) hv2 hp2 (by norm_num)
    have h2u0 : 2 * ‖u0‖ ≤ ‖u0 + u1 + u2‖ + ‖u0 - u1‖ + ‖u2‖ := by
      have hEq : (2 : ℂ) * u0 = (u0 + u1 + u2) + (u0 - u1) - u2 := by ring
      calc 2 * ‖u0‖ = ‖(2 : ℂ) * u0‖ := by rw [norm_mul, Complex.norm_ofNat]
        _ = ‖(u0 + u1 + u2) + (u0 - u1) - u2‖ := congrArg norm hEq
        _ ≤ ‖(u0 + u1 + u2) + (u0 - u1)‖ + ‖u2‖ := norm_sub_le _ _
        _ ≤ (‖u0 + u1 + u2‖ + ‖u0 - u1‖) + ‖u2‖ := by gcongr; exact norm_add_le _ _
    linarith only [h2u0, hsum, hu01, hle, hm]
  · have hv2_lt : ‖v2‖ < 1 / 7 := not_le.mp hv2
    have hv01_sq : 48 / 49 < ‖v0‖ ^ 2 + ‖v1‖ ^ 2 := by nlinarith [hv, norm_nonneg v2]
    have hv1_le : ‖v1‖ ≤ ‖v0‖ + ‖v0 - v1‖ := by
      have hEq : v1 = v0 - (v0 - v1) := by ring
      exact (congrArg norm hEq).trans_le (norm_sub_le _ _)
    have hv0_gt : 2 / 3 < ‖v0‖ := by
      by_contra hv0_not
      have hv0_le : ‖v0‖ ≤ 2 / 3 := not_lt.mp hv0_not
      have hv1_lt : ‖v1‖ < 41 / 57 := by linarith only [hv1_le, hv0_le, hv01]
      nlinarith [hv01_sq, norm_nonneg v0, norm_nonneg v1]
    have hu12 : ‖u1 - u2‖ < 1 / 38 := hdiv (norm_nonneg _) (by norm_num) hv0_gt.le hp4 (by norm_num)
    have hu0_le : ‖u0‖ ≤ ‖u0 + u1 + u2‖ + ‖u1 - u2‖ + 2 * ‖u2‖ := by
      have hEq : u0 = (u0 + u1 + u2) - (u1 - u2) - (2 : ℂ) * u2 := by ring
      calc ‖u0‖ = ‖(u0 + u1 + u2) - (u1 - u2) - (2 : ℂ) * u2‖ := congrArg norm hEq
        _ ≤ ‖(u0 + u1 + u2) - (u1 - u2)‖ + ‖(2 : ℂ) * u2‖ := norm_sub_le _ _
        _ ≤ (‖u0 + u1 + u2‖ + ‖u1 - u2‖) + 2 * ‖u2‖ := by
            rw [norm_mul, Complex.norm_ofNat]
            gcongr
            exact norm_sub_le _ _
    have hu2_gt : 1 / 20 < ‖u2‖ := by linarith only [hm, hu0_le, hsum, hu12]
    have hv12 : ‖v1 - v2‖ < 20 / 57 :=
      hdiv (norm_nonneg _) (by norm_num) hu2_gt.le hp3 (by norm_num)
    have hv0_le : ‖v0‖ ≤ ‖v0 - v1‖ + ‖v1 - v2‖ + ‖v2‖ := by
      have hEq : v0 = (v0 - v1) + (v1 - v2) + v2 := by ring
      calc ‖v0‖ = ‖(v0 - v1) + (v1 - v2) + v2‖ := congrArg norm hEq
        _ ≤ ‖(v0 - v1) + (v1 - v2)‖ + ‖v2‖ := norm_add_le _ _
        _ ≤ (‖v0 - v1‖ + ‖v1 - v2‖) + ‖v2‖ := by gcongr; exact norm_add_le _ _
    linarith only [hv0_gt, hv0_le, hv01, hv12, hv2_lt]

private theorem tilesOverlapSum_gt (u0 u1 u2 v0 v1 v2 : ℂ)
    (hu : ‖u0‖ ^ 2 + ‖u1‖ ^ 2 + ‖u2‖ ^ 2 = 1)
    (hv : ‖v0‖ ^ 2 + ‖v1‖ ^ 2 + ‖v2‖ ^ 2 = 1) :
    1 / 6561 < tilesOverlapSum u0 u1 u2 v0 v1 v2 := by
  by_contra hnot
  have hle : tilesOverlapSum u0 u1 u2 v0 v1 v2 ≤ 1 / 6561 := not_lt.mp hnot
  have ht5 : (1 / 9 : ℝ) * ‖u0 + u1 + u2‖ ^ 2 * ‖v0 + v1 + v2‖ ^ 2 ≤ 1 / 6561 := by
    have h0 : 0 ≤ (1 / 2 : ℝ) * ‖u0‖ ^ 2 * ‖v0 - v1‖ ^ 2 +
        (1 / 2 : ℝ) * ‖u0 - u1‖ ^ 2 * ‖v2‖ ^ 2 +
        (1 / 2 : ℝ) * ‖u2‖ ^ 2 * ‖v1 - v2‖ ^ 2 +
        (1 / 2 : ℝ) * ‖u1 - u2‖ ^ 2 * ‖v0‖ ^ 2 := by positivity
    unfold tilesOverlapSum at hle
    linarith only [hle, h0]
  have hmin : ‖u0 + u1 + u2‖ < 1 / 5 ∨ ‖v0 + v1 + v2‖ < 1 / 5 := by
    by_contra hboth
    have h1 : 1 / 5 ≤ ‖u0 + u1 + u2‖ := not_lt.mp (fun h => hboth (Or.inl h))
    have h2 : 1 / 5 ≤ ‖v0 + v1 + v2‖ := not_lt.mp (fun h => hboth (Or.inr h))
    have hsq1 : (1 / 25 : ℝ) ≤ ‖u0 + u1 + u2‖ ^ 2 := by nlinarith
    have hsq2 : (1 / 25 : ℝ) ≤ ‖v0 + v1 + v2‖ ^ 2 := by nlinarith
    nlinarith only [ht5, hsq1, hsq2]
  have step : ∀ (a0 a1 a2 b0 b1 b2 : ℂ),
      ‖a0‖ ^ 2 + ‖a1‖ ^ 2 + ‖a2‖ ^ 2 = 1 →
      ‖b0‖ ^ 2 + ‖b1‖ ^ 2 + ‖b2‖ ^ 2 = 1 →
      ‖a0 + a1 + a2‖ < 1 / 5 →
      tilesOverlapSum a0 a1 a2 b0 b1 b2 ≤ 1 / 6561 → False := by
    intro a0 a1 a2 b0 b1 b2 ha hb hsum hS
    by_cases hord : ‖a2‖ ≤ ‖a0‖
    · exact tilesOverlapSum_gt_of_reduced a0 a1 a2 b0 b1 b2 ha hb hsum hord hS
    · have hord' : ‖a0‖ ≤ ‖a2‖ := (not_le.mp hord).le
      refine tilesOverlapSum_gt_of_reduced a2 a1 a0 b2 b1 b0 ?_ ?_ ?_ hord' ?_
      · linarith only [ha]
      · linarith only [hb]
      · have hEq : a2 + a1 + a0 = a0 + a1 + a2 := by ring
        rwa [hEq]
      · rwa [tilesOverlapSum_rev]
  rcases hmin with hu_small | hv_small
  · exact step u0 u1 u2 v0 v1 v2 hu hv hu_small hle
  · refine step v2 v1 v0 u0 u1 u2 ?_ hu ?_ ?_
    · linarith only [hv]
    · have hEq : v2 + v1 + v0 = v0 + v1 + v2 := by ring
      rwa [hEq]
    · rwa [tilesOverlapSum_rot]

/-- Explicit rational upper bound `< 1` for the `3 × 3` Tiles UPB projector:
every unit product state has overlap strictly less than `6560 / 6561`. -/
theorem tilesUPBProj_prodState_lt (u v : EuclideanSpace ℂ (Fin 3))
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (tilesUPBProj * pureState (prodState u v)).trace.re < 6560 / 6561 := by
  have hu_sq : ‖u.ofLp 0‖ ^ 2 + ‖u.ofLp 1‖ ^ 2 + ‖u.ofLp 2‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu, one_pow, Fin.sum_univ_three] at h
    exact h.symm
  have hv_sq : ‖v.ofLp 0‖ ^ 2 + ‖v.ofLp 1‖ ^ 2 + ‖v.ofLp 2‖ ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq v
    rw [hv, one_pow, Fin.sum_univ_three] at h
    exact h.symm
  have hgt := tilesOverlapSum_gt (u.ofLp 0) (u.ofLp 1) (u.ofLp 2)
    (v.ofLp 0) (v.ofLp 1) (v.ofLp 2) hu_sq hv_sq
  have hid := one_sub_trace_tilesUPBProj_mul_pureState_prodState u v hu hv
  unfold tilesOverlapSum at hgt
  linarith only [hgt, hid]

/-- Unextendibility of the `3 × 3` Tiles UPB: no nonzero product vector is orthogonal to all five
basis states. -/
theorem tilesUPB_unextendible (u v : EuclideanSpace ℂ (Fin 3)) (hu : u ≠ 0) (hv : v ≠ 0) :
    ¬ (∀ j : Fin 5, inner ℂ (tilesUPBVec j) (prodState u v) = 0) := by
  intro horth
  set u' : EuclideanSpace ℂ (Fin 3) := ((‖u‖⁻¹ : ℝ) : ℂ) • u
  set v' : EuclideanSpace ℂ (Fin 3) := ((‖v‖⁻¹ : ℝ) : ℂ) • v
  have hu' : ‖u'‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  have hv' : ‖v'‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
  have hprod : prodState u' v' = ((((‖u‖⁻¹ : ℝ) : ℂ) * ((‖v‖⁻¹ : ℝ) : ℂ))) • prodState u v := by
    ext ⟨i, k⟩
    simp only [u', v', prodState_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have horth' : ∀ j : Fin 5, inner ℂ (tilesUPBVec j) (prodState u' v') = 0 := by
    intro j
    rw [hprod, inner_smul_right, horth j, mul_zero]
  have hsum := one_sub_trace_tilesUPBProj_mul_pureState_prodState_sum u' v' hu' hv'
  have hzero : ∑ j : Fin 5, ‖inner ℂ (tilesUPBVec j) (prodState u' v')‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [horth' j, norm_zero, zero_pow (by decide : 2 ≠ 0)]
  have hlt := tilesUPBProj_prodState_lt u' v' hu' hv'
  linarith only [hsum, hzero, hlt]

/-- Separable support-function upper bound: every separable state satisfies
`Re(Tr(tilesUPBProj * ρ)) ≤ 6560 / 6561`. -/
theorem tilesUPBProj_separable_le {ρ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ}
    (hρ : IsSeparable ρ) :
    (tilesUPBProj * ρ).trace.re ≤ 6560 / 6561 :=
  separable_trace_mul_le tilesUPBProj (6560 / 6561)
    (fun u v hu hv => (tilesUPBProj_prodState_lt u v hu hv).le) hρ

/-! ### Bound-entangled PPT density matrix -/

/-- The bound-entangled PPT mixed state `σ_UPB = (1 / 4) • tilesUPBProj` associated with the
`3 × 3` Tiles UPB (Bennett et al. 1999). -/
@[expose] noncomputable def tilesUPBState : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  (1 / 4 : ℂ) • tilesUPBProj

theorem isDensityMatrix_tilesUPBState : IsDensityMatrix tilesUPBState := by
  refine ⟨?_, ?_⟩
  · have h := Matrix.posSemidef_conjTranspose_mul_self ((1 / 2 : ℂ) • tilesUPBProj)
    have hEq : ((1 / 2 : ℂ) • tilesUPBProj)ᴴ * ((1 / 2 : ℂ) • tilesUPBProj) = tilesUPBState := by
      rw [Matrix.conjTranspose_smul, tilesUPBProj_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
        tilesUPBProj_idem, smul_smul, tilesUPBState]
      congr 1
      simp only [star_div₀, star_one, Complex.star_def, Complex.conj_ofNat]
      norm_num
    rwa [hEq] at h
  · rw [tilesUPBState, trace_smul, tilesUPBProj_trace, smul_eq_mul]
    norm_num

theorem partialTransposeRight_tilesUPBState :
    partialTransposeRight tilesUPBState = tilesUPBState := by
  rw [tilesUPBState, partialTransposeRight_smul, partialTransposeRight_tilesUPBProj]

theorem partialTransposeLeft_tilesUPBState :
    partialTransposeLeft tilesUPBState = tilesUPBState := by
  rw [tilesUPBState, partialTransposeLeft_smul, partialTransposeLeft_tilesUPBProj]

theorem isPPT_tilesUPBState : IsPPT tilesUPBState := by
  rw [IsPPT, partialTransposeRight_tilesUPBState]
  exact isDensityMatrix_tilesUPBState.posSemidef

theorem trace_tilesUPBProj_mul_tilesUPBState :
    (tilesUPBProj * tilesUPBState).trace = 1 := by
  rw [tilesUPBState, Matrix.mul_smul, tilesUPBProj_idem, trace_smul, tilesUPBProj_trace,
    smul_eq_mul]
  norm_num

/-- `tilesUPBState` is entangled (not separable), witnessing a `3 × 3` PPT bound-entangled state. -/
theorem not_isSeparable_tilesUPBState : ¬ IsSeparable tilesUPBState := by
  intro hsep
  have hle := tilesUPBProj_separable_le hsep
  rw [trace_tilesUPBProj_mul_tilesUPBState, Complex.one_re] at hle
  norm_num at hle

end Cslib.Quantum
