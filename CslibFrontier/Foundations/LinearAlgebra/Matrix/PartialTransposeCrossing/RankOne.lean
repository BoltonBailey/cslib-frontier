/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.LinearAlgebra.Matrix.PartialTransposeCrossing.Triality
public import CslibFrontier.Init
import CslibFrontier.Foundations.LinearAlgebra.Matrix.StrictUpperTriangular
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.Tactic.Ring

/-!
# Exact All-Field Rank-One Crossing Lower Bound and Tightness

This module establishes the sharp `RA ≤ 1` crossing-rank law for the `d × d` matrix transpose map:

* **All-ring tightness (`hasTransposeSplit_one_choose_two`)**: over every commutative ring `R` and
  every dimension `d`, `HasTransposeSplit R d d 1 (d.choose 2)` holds via the elementary
  skew-symmetric basis `E_{p,q} - E_{q,p}` for `p < q`.
* **All-field lower bound (`choose_two_le_finrank_range_transposeResidual_one`,
  `choose_two_le_of_hasTransposeSplit_le_one`,
  `choose_two_le_of_hasPartialTransposeSplit_le_one`)**: over every field `K` of arbitrary
  characteristic, any elementary residual map `M ↦ Mᵀ - U * M * V` has rank at least `d.choose 2`,
  so `RA ≤ 1` forces `d.choose 2 ≤ RB`.

## Main definitions

* `Cslib.Matrix.PartialTransposeCrossing.skewPairMat`: elementary skew-symmetric matrix
  `E_{p,q} - E_{q,p}`.

## Main results

* `Cslib.Matrix.PartialTransposeCrossing.hasTransposeSplit_one_choose_two`:
  all-ring tightness witness `HasTransposeSplit R d d 1 (d.choose 2)`.
* `Cslib.Matrix.PartialTransposeCrossing.choose_two_le_finrank_range_transposeResidual_one`:
  residual-rank lower bound `d.choose 2 ≤ finrank K (range (M ↦ Mᵀ - U * M * V))`.
* `Cslib.Matrix.PartialTransposeCrossing.choose_two_le_of_hasTransposeSplit_le_one`,
  `Cslib.Matrix.PartialTransposeCrossing.choose_two_le_of_hasPartialTransposeSplit_le_one`:
  exact all-field `RA ≤ 1 → d.choose 2 ≤ RB` lower bounds in transpose-split and partial-transpose
  form.
* `Cslib.Matrix.PartialTransposeCrossing.exact_min_RB_of_RA_one`:
  combined lower bound and attainment showing `d.choose 2` is the exact minimum `RB` at `RA = 1`.

## Implementation notes

The lower bound reduces `U` to a diagonal matrix `P * U * Q = diagonal δ` over an arbitrary field
by combining bases of complementary subspaces (`Win ⊕ ker U` and `range U ⊕ Wout`), then pairs the
conjugated kernel with the `d.choose 2`-dimensional subspace of strictly upper-triangular matrices
(`Matrix.IsStrictUpperTriangular` from
`CslibFrontier/Foundations/LinearAlgebra/Matrix/StrictUpperTriangular.lean`), whose intersection
with `ker (M ↦ Mᵀ - diagonal δ * M * W)` is trivial by inspecting the last nonzero row.
-/

public section

namespace Cslib.Matrix.PartialTransposeCrossing

open Finset
open scoped BigOperators _root_.Matrix

section RankOneLowerBound

/-- Elementary skew-symmetric matrix `E_{p,q} - E_{q,p}`. -/
@[expose] def skewPairMat (R : Type*) [CommRing R] {d : ℕ} (p q : Fin d) :
    Matrix (Fin d) (Fin d) R :=
  Matrix.single p q 1 - Matrix.single q p 1

/-- Number of strictly ordered pairs `(p, q)` in `Fin d × Fin d` is `d.choose 2`. -/
private theorem card_strictPairs_fin (d : ℕ) :
    Fintype.card {pq : Fin d × Fin d // pq.1 < pq.2} = d.choose 2 := by
  let e : {pq : Fin d × Fin d // pq.1 < pq.2} ≃ Σ q : Fin d, Fin q.val :=
    { toFun := fun ⟨⟨p, q⟩, h⟩ => ⟨q, ⟨p.val, h⟩⟩
      invFun := fun ⟨q, p⟩ => ⟨(⟨p.val, lt_trans p.isLt q.isLt⟩, q), p.isLt⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [Fintype.card_fin, Fin.sum_univ_eq_sum_range (fun k => k), Finset.sum_range_id,
    Nat.choose_two_right]

/-- **All-ring tightness witness for `RA = 1`**: for every commutative ring `R` and every `d`,
`HasTransposeSplit R d d 1 (d.choose 2)` holds via `Mᵀ = M - ∑_{p < q} tr(S_{pq}ᵀ M) S_{pq}`. -/
theorem hasTransposeSplit_one_choose_two (R : Type*) [CommRing R] (d : ℕ) :
    HasTransposeSplit R d d 1 (d.choose 2) := by
  classical
  let e : Fin (d.choose 2) ≃ {pq : Fin d × Fin d // pq.1 < pq.2} :=
    (Fintype.equivOfCardEq (by rw [Fintype.card_fin, card_strictPairs_fin])).symm
  refine ⟨⟨fun _ => 1, fun _ => 1, fun β => skewPairMat R (e β).val.1 (e β).val.2,
    fun β => -skewPairMat R (e β).val.1 (e β).val.2, fun M => ?_⟩⟩
  have htr (p q : Fin d) : ((-skewPairMat R p q)ᵀ * M).trace = M q p - M p q := by
    simp only [skewPairMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.single_apply, neg_sub, sub_mul, Finset.sum_sub_distrib, ite_mul,
      one_mul, zero_mul, ite_and, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  ext i j
  simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Finset.univ_unique, Finset.sum_singleton, Matrix.one_mul, Matrix.mul_one, htr]
  rw [Equiv.sum_comp e fun x =>
    (M x.val.2 x.val.1 - M x.val.1 x.val.2) * skewPairMat R x.val.1 x.val.2 i j]
  have hzero (p q : Fin d) (h1 : ¬(p = i ∧ q = j)) (h2 : ¬(q = i ∧ p = j)) :
      skewPairMat R p q i j = 0 := by
    simp [skewPairMat, h1, h2]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [Finset.sum_eq_single ⟨(i, j), hij⟩ (fun ⟨⟨p, q⟩, hpq⟩ _ hne => by
      rw [hzero p q (fun ⟨h1, h2⟩ => hne (Subtype.ext (Prod.ext h1 h2)))
        (fun ⟨h1, h2⟩ => lt_asymm hij (h1 ▸ h2 ▸ hpq)), mul_zero]) (by simp)]
    simp only [skewPairMat, Matrix.sub_apply, Matrix.single_apply, and_self, ↓reduceIte,
      hij.ne', false_and, sub_zero]
    ring
  · rw [Finset.sum_eq_zero fun ⟨⟨p, q⟩, hpq⟩ _ => by
      rw [hzero p q (fun ⟨h1, h2⟩ => hpq.ne (h1.trans h2.symm))
        (fun ⟨h1, h2⟩ => hpq.ne (h2.trans h1.symm)), mul_zero], add_zero]
  · rw [Finset.sum_eq_single ⟨(j, i), hji⟩ (fun ⟨⟨p, q⟩, hpq⟩ _ hne => by
      rw [hzero p q (fun ⟨h1, h2⟩ => lt_asymm hji (h1 ▸ h2 ▸ hpq))
        (fun ⟨h1, h2⟩ => hne (Subtype.ext (Prod.ext h2 h1))), mul_zero]) (by simp)]
    simp only [skewPairMat, Matrix.sub_apply, Matrix.single_apply, and_self, ↓reduceIte,
      hji.ne, false_and, zero_sub]
    ring

/-- Submodule of strictly upper-triangular `d × d` matrices over `K`. -/
private def strictUpperSubmodule (K : Type*) [Field K] (d : ℕ) :
    Submodule K (Matrix (Fin d) (Fin d) K) where
  carrier := {M | M.IsStrictUpperTriangular}
  add_mem' hA hB := hA.add hB
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hA _ _ hij := by
    simp only [Matrix.smul_apply, hA hij, smul_zero]

/-- The strictly upper-triangular subspace has dimension `d.choose 2`. -/
private theorem finrank_strictUpperSubmodule (K : Type*) [Field K] (d : ℕ) :
    Module.finrank K (strictUpperSubmodule K d) = d.choose 2 := by
  classical
  let e : strictUpperSubmodule K d ≃ₗ[K] ({pq : Fin d × Fin d // pq.1 < pq.2} → K) :=
    { toFun := fun M x => M.val x.val.1 x.val.2
      invFun := fun f => ⟨Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else 0,
        fun i j hij => by simp [hij]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun M => Subtype.ext <| Matrix.ext fun i j => by
        by_cases h : i < j
        · simp [h]
        · simp [h, M.property h]
      right_inv := fun f => funext fun ⟨⟨i, j⟩, h⟩ => by simp [h] }
  rw [e.finrank_eq, Module.finrank_pi, card_strictPairs_fin]

/-- For any diagonal `D` and matrix `W`, `{M | Mᵀ = D * M * W}` has trivial intersection with
the strictly upper-triangular matrices. -/
private theorem inf_strictUpperSubmodule_eq_bot {K : Type*} [Field K] {d : ℕ}
    (δ : Fin d → K) (W : Matrix (Fin d) (Fin d) K) :
    LinearMap.ker (transposeResidual (fun _ : Fin 1 => Matrix.diagonal δ) (fun _ : Fin 1 => W)) ⊓
      strictUpperSubmodule K d = ⊥ := by
  classical
  rw [Submodule.eq_bot_iff]
  rintro M ⟨hker, htri⟩
  by_contra hne
  rw [SetLike.mem_coe, LinearMap.mem_ker, transposeResidual_apply, Finset.univ_unique,
    Finset.sum_singleton, sub_eq_zero] at hker
  let rows : Finset (Fin d) := Finset.univ.filter fun i => ∃ j : Fin d, M i j ≠ 0
  have hrows : rows.Nonempty := by
    by_contra hemp
    exact hne (Matrix.ext fun i j => by_contra fun hij =>
      hemp ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, j, hij⟩⟩)
  let p₀ := rows.max' hrows
  obtain ⟨q₀, hq₀⟩ := (Finset.mem_filter.mp (Finset.max'_mem rows hrows)).2
  have hpq : p₀ < q₀ := by_contra fun hnot => hq₀ (htri hnot)
  have hrow0 (k : Fin d) : M q₀ k = 0 := by_contra fun hk =>
    not_le_of_gt hpq (Finset.le_max' rows q₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ q₀, k, hk⟩))
  have hentry := congrArg (fun N : Matrix (Fin d) (Fin d) K => N q₀ p₀) hker
  rw [Matrix.transpose_apply, Matrix.mul_apply] at hentry
  simp only [Matrix.diagonal_mul, hrow0, mul_zero, zero_mul, Finset.sum_const_zero] at hentry
  exact hq₀ hentry

/-- Every square matrix `U` over a field is equivalent via invertible `P, Q` (`IsUnit det`) to a
diagonal matrix `diagonal δ`: `P * U * Q = diagonal δ`. -/
private theorem exists_isUnit_mul_mul_eq_diagonal {K : Type*} [Field K] {d : ℕ}
    (U : Matrix (Fin d) (Fin d) K) :
    ∃ (P Q : Matrix (Fin d) (Fin d) K) (δ : Fin d → K),
      IsUnit P.det ∧ IsUnit Q.det ∧ P * U * Q = Matrix.diagonal δ := by
  classical
  obtain ⟨Win, hWin⟩ := Submodule.exists_isCompl (LinearMap.ker U.mulVecLin)
  obtain ⟨Wout, hWout⟩ := Submodule.exists_isCompl (LinearMap.range U.mulVecLin)
  have hfin_in : Module.finrank K Win + Module.finrank K (LinearMap.ker U.mulVecLin) = d := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Win (LinearMap.ker U.mulVecLin)
    rwa [hWin.symm.sup_eq_top, hWin.symm.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun, eq_comm] at h
  have hwk : Module.finrank K Wout = Module.finrank K (LinearMap.ker U.mulVecLin) := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range U.mulVecLin) Wout
    have h2 := LinearMap.finrank_range_add_finrank_ker U.mulVecLin
    rw [hWout.sup_eq_top, hWout.inf_eq_bot, finrank_top, finrank_bot, add_zero,
      Module.finrank_fin_fun] at h1
    rw [Module.finrank_fin_fun] at h2
    omega
  let eIn := Submodule.prodEquivOfIsCompl Win (LinearMap.ker U.mulVecLin) hWin.symm
  let eOut := Submodule.prodEquivOfIsCompl (LinearMap.range U.mulVecLin) Wout hWout
  let eR : Win ≃ₗ[K] LinearMap.range U.mulVecLin :=
    LinearEquiv.ofBijective (U.mulVecLin.rangeRestrict.comp Win.subtype) ⟨fun x y hxy => by
      have hmem : (x - y : Fin d → K) ∈ Win ⊓ LinearMap.ker U.mulVecLin :=
        ⟨Win.sub_mem x.property y.property, by
          simpa [LinearMap.mem_ker, Matrix.mulVec_sub, sub_eq_zero] using congrArg Subtype.val hxy⟩
      rw [hWin.symm.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hmem
      exact Subtype.ext hmem, fun ⟨_, x, rfl⟩ => by
      refine ⟨(eIn.symm x).1, Subtype.ext ?_⟩
      have hx : ((eIn.symm x).1 : Fin d → K) + ((eIn.symm x).2 : Fin d → K) = x :=
        eIn.apply_symm_apply x
      have h0 : U *ᵥ ((eIn.symm x).2 : Fin d → K) = 0 :=
        LinearMap.mem_ker.mp (eIn.symm x).2.property
      simpa [Matrix.mulVec_add, h0] using congrArg U.mulVecLin hx⟩
  let bWin := Module.finBasis K Win
  let bKer := Module.finBasis K (LinearMap.ker U.mulVecLin)
  let bWout := Module.finBasisOfFinrankEq K Wout hwk
  let e : Fin (Module.finrank K Win) ⊕ Fin (Module.finrank K (LinearMap.ker U.mulVecLin)) ≃ Fin d :=
    Fintype.equivOfCardEq (by simp [hfin_in])
  let Bin : Module.Basis (Fin d) K (Fin d → K) := ((bWin.prod bKer).map eIn).reindex e
  let Bout : Module.Basis (Fin d) K (Fin d → K) := (((bWin.map eR).prod bWout).map eOut).reindex e
  let std := Pi.basisFun K (Fin d)
  refine ⟨Bout.toMatrix std, std.toMatrix Bin, fun j => if (e.symm j).isLeft then 1 else 0,
    Matrix.isUnit_det_of_left_inverse (std.toMatrix_mul_toMatrix_flip Bout),
    Matrix.isUnit_det_of_left_inverse (Bin.toMatrix_mul_toMatrix_flip std), ?_⟩
  have hstd : LinearMap.toMatrix std std U.mulVecLin = U := Matrix.ext fun i j => by
    simp [std, Matrix.mulVec_single]
  have hmat :
      Bout.toMatrix std * U * std.toMatrix Bin = LinearMap.toMatrix Bin Bout U.mulVecLin := by
    rw [← basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix (b' := std) (c' := std), hstd]
  rw [hmat]
  ext i j
  rw [LinearMap.toMatrix_apply, Matrix.diagonal_apply]
  cases hj : e.symm j with
  | inl a =>
    have hEq : U.mulVecLin (Bin j) = Bout j := by simp [Bin, Bout, hj, eIn, eOut, eR]
    rw [hEq, Bout.repr_self, Finsupp.single_apply]
    by_cases hij : i = j <;> simp [hij, hj]
  | inr b =>
    have h0 : U.mulVecLin (Bin j) = 0 := by simp [Bin, hj, eIn]
    by_cases hij : i = j <;> simp [h0, hij, hj]

/-- Two-sided multiplication equivalence `M ↦ A * M * B` for invertible matrices `A, B`. -/
private noncomputable def mulLeftRightEquiv {K : Type*} [Field K] {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) K} (hA : IsUnit A.det) (hB : IsUnit B.det) :
    Matrix (Fin d) (Fin d) K ≃ₗ[K] Matrix (Fin d) (Fin d) K where
  toFun M := A * M * B
  invFun M := A⁻¹ * M * B⁻¹
  map_add' _ _ := by simp only [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  left_inv M := by
    dsimp only
    rw [← Matrix.mul_assoc A⁻¹, ← Matrix.mul_assoc A⁻¹, Matrix.nonsing_inv_mul _ hA,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hB, Matrix.mul_one]
  right_inv M := by
    dsimp only
    rw [← Matrix.mul_assoc A, ← Matrix.mul_assoc A, Matrix.mul_nonsing_inv _ hA,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hB, Matrix.mul_one]

section FieldLowerBounds

variable {K : Type*} [Field K] {d RA RB : ℕ}

/-- **All-field `RA = 1` residual rank lower bound**: for every field `K`, every `d : ℕ`, and
every `U, V : Matrix (Fin d) (Fin d) K`, the linear map `M ↦ Mᵀ - U * M * V` has rank at
least `d.choose 2`. -/
theorem choose_two_le_finrank_range_transposeResidual_one
    (U V : Matrix (Fin d) (Fin d) K) :
    d.choose 2 ≤ Module.finrank K
      (LinearMap.range (transposeResidual (fun _ : Fin 1 => U) (fun _ : Fin 1 => V))) := by
  classical
  obtain ⟨P, Q, δ, hP, hQ, hPUQ⟩ := exists_isUnit_mul_mul_eq_diagonal U
  have hPinvt : IsUnit P⁻¹ᵀ.det := (Matrix.det_transpose P⁻¹).symm ▸
    (Matrix.det_nonsing_inv P ▸ hP.ringInverse)
  have hQt : IsUnit Qᵀ.det := (Matrix.det_transpose Q).symm ▸ hQ
  have hQtinv : IsUnit (Qᵀ)⁻¹.det := Matrix.det_nonsing_inv Qᵀ ▸ hQt.ringInverse
  set W : Matrix (Fin d) (Fin d) K := P⁻¹ᵀ * V * (Qᵀ)⁻¹
  let Φ := mulLeftRightEquiv hQ hPinvt
  let Ψ := mulLeftRightEquiv hP hQtinv
  set L := transposeResidual (fun _ : Fin 1 => U) (fun _ : Fin 1 => V)
  set L' := transposeResidual (fun _ : Fin 1 => Matrix.diagonal δ) (fun _ : Fin 1 => W)
  have hcomp : Ψ.toLinearMap.comp (L.comp Φ.toLinearMap) = L' := by
    ext M' i j
    have hM : Ψ (L (Φ M')) = L' M' := by
      simp only [Ψ, Φ, mulLeftRightEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
        L, L', transposeResidual_apply, Finset.univ_unique, Finset.sum_singleton,
        Matrix.mul_sub, Matrix.sub_mul, Matrix.transpose_mul, Matrix.transpose_transpose]
      congr 1
      · rw [← Matrix.mul_assoc P, Matrix.mul_nonsing_inv _ hP, Matrix.one_mul, Matrix.mul_assoc,
          Matrix.mul_nonsing_inv _ hQt, Matrix.mul_one]
      · simp only [W, ← Matrix.mul_assoc, hPUQ]
    exact congrArg (fun N => N i j) hM
  have hrank : Module.finrank K (LinearMap.range L') = Module.finrank K (LinearMap.range L) := by
    rw [← hcomp, LinearMap.range_comp, LinearMap.range_comp_of_range_eq_top _ Φ.range,
      LinearEquiv.finrank_map_eq]
  have hsum_inf := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.ker L')
    (strictUpperSubmodule K d)
  rw [inf_strictUpperSubmodule_eq_bot δ W, finrank_bot, add_zero,
    finrank_strictUpperSubmodule] at hsum_inf
  have hle : Module.finrank K (LinearMap.ker L') + d.choose 2 ≤
      Module.finrank K (Matrix (Fin d) (Fin d) K) := hsum_inf ▸ Submodule.finrank_le _
  have hrn := LinearMap.finrank_range_add_finrank_ker L'
  change d.choose 2 ≤ Module.finrank K (LinearMap.range L)
  omega

/-- **Exact all-field `RA ≤ 1` lower bound** (transpose-split form): over every field `K`,
if `HasTransposeSplit K d d RA RB` holds with `RA ≤ 1`, then `d.choose 2 ≤ RB`. -/
theorem choose_two_le_of_hasTransposeSplit_le_one
    (hRA : RA ≤ 1) (h : HasTransposeSplit K d d RA RB) : d.choose 2 ≤ RB := by
  obtain ⟨U, V, hRB⟩ := hasTransposeSplit_iff_exists_residual_finrank_le.mp h
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hRA with rfl | rfl
  · have htr : transposeResidual U V =
        transposeResidual (fun _ : Fin 1 => (0 : Matrix (Fin d) (Fin d) K)) (fun _ : Fin 1 => 0) :=
      LinearMap.ext fun _ => Matrix.ext fun _ _ => by simp [transposeResidual_apply]
    exact (choose_two_le_finrank_range_transposeResidual_one 0 0).trans (htr ▸ hRB)
  · have hUV : transposeResidual U V =
        transposeResidual (fun _ : Fin 1 => U 0) (fun _ : Fin 1 => V 0) :=
      LinearMap.ext fun _ => Matrix.ext fun _ _ => by
        simp [transposeResidual_apply, Fin.default_eq_zero]
    exact (choose_two_le_finrank_range_transposeResidual_one (U 0) (V 0)).trans (hUV ▸ hRB)

/-- **Exact all-field `RA ≤ 1` lower bound** (partial-transpose form): over every field `K`,
if `X + partialTransposeRight Y = 1` with `X.rank ≤ 1` and `Y.rank ≤ RB`, then
`d.choose 2 ≤ RB`. -/
theorem choose_two_le_of_hasPartialTransposeSplit_le_one
    (hRA : RA ≤ 1) (h : HasPartialTransposeSplit K d d RA RB) : d.choose 2 ≤ RB :=
  choose_two_le_of_hasTransposeSplit_le_one hRA
    (hasPartialTransposeSplit_iff_hasTransposeSplit.mp h)

end FieldLowerBounds

/-- At `RA = 1`, `d.choose 2` is the exact minimum value of `RB` over every field `K`. -/
theorem exact_min_RB_of_RA_one (K : Type*) [Field K] (d : ℕ) :
    (∀ RB, HasTransposeSplit K d d 1 RB → d.choose 2 ≤ RB) ∧
      HasTransposeSplit K d d 1 (d.choose 2) :=
  ⟨fun _ h => choose_two_le_of_hasTransposeSplit_le_one le_rfl h,
    hasTransposeSplit_one_choose_two K d⟩

end RankOneLowerBound

end Cslib.Matrix.PartialTransposeCrossing
