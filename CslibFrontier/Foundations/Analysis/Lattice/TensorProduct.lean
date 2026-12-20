/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.NormalizedDet
public import CslibFrontier.Foundations.Analysis.Lattice.Sublattice
public import Mathlib.Analysis.InnerProductSpace.TensorProduct

import CslibFrontier.Foundations.Analysis.Lattice.SublatticeDet
import CslibFrontier.Foundations.LinearAlgebra.FinrankMap
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.RingTheory.Flat.Domain

/-!
# Tensor products of Euclidean lattices and rank-1 sublattice bounds

This module develops the inner-product geometry of tensor products `L₁ ⊗[ℤ] L₂` inside
`E₁ ⊗[ℝ] E₂` via Mathlib's `TensorProduct.instInnerProductSpace`, together with the rank-1
sublattice and `(1, m)`/`(n, 1)` bounds:

1. **Lattice structure and covolume:** `Cslib.ForMathlib.ZLattice.tensorLattice L₁ L₂` preserves
   discreteness, full-rank `ℤ`-lattice structure, rank (`rk (L₁ ⊗ L₂) = rk L₁ * rk L₂`),
   determinant (`det (L₁ ⊗ L₂) = det L₁ ^ rk L₂ * det L₂ ^ rk L₁`), normalized determinant
   (`nd (L₁ ⊗ L₂) = nd L₁ * nd L₂`), and duals `(L₁ ⊗ L₂)* = L₁* ⊗ L₂*`.
2. **Evaluation and rank-1 sublattice bounds:** every nonzero `w ∈ L₁ ⊗ L₂` gives an evaluation
   map `tensorEval w : E₁ →ₗ[ℝ] E₂` of rank `evalRank w`, satisfying
   `√(evalRank w) * nd_min L₁ * nd_min L₂ ≤ ‖w‖`
   (`Cslib.ForMathlib.ZLattice.norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice`), together
   with `minNormalizedDet L₁ * minNormalizedDet L₂ ≤ minimum (tensorLattice L₁ L₂)`
   (`Cslib.ForMathlib.ZLattice.minNormalizedDet_mul_le_minimum_tensorLattice`) and (via scaled
   isometries) the `(1, m)`/`(n, 1)` equalities `nd_min(L₁ ⊗ L₂) = nd_min L₁ * nd_min L₂` when
   `rk L₁ = 1` or `rk L₂ = 1`
   (`Cslib.ForMathlib.ZLattice.minNormalizedDet_tensorLattice_rank_one_left`,
   `Cslib.ForMathlib.ZLattice.minNormalizedDet_tensorLattice_rank_one_right`), intermediate steps
   after [deShalitParzanchevski2012] toward [Bost1994], [Bost2001], [Andre2011], and
   [GaudronRemond2013] (tracked under `#16720`). Two-dimensional Gauss reduction and duality
   transfer live in `CslibFrontier.Foundations.Analysis.Lattice.SublatticeDet` and
   `CslibFrontier.Foundations.Analysis.Lattice.NormalizedDet`, and rank-2 tensor-product factor
   bounds continue in `CslibFrontier.Foundations.Analysis.Lattice.TensorProductRankTwo`.

## Main definitions

* `Cslib.ForMathlib.ZLattice.tensorLattice`: the `ℤ`-submodule of `E₁ ⊗[ℝ] E₂` spanned by pure
  tensors `x ⊗ₜ[ℝ] y` with `x ∈ L₁` and `y ∈ L₂`.
* `Cslib.ForMathlib.ZLattice.tensorEval`: evaluation map `E₁ ⊗[ℝ] E₂ →ₗ[ℝ] (E₁ →ₗ[ℝ] E₂)` pairing
  against `innerₗ`.
* `Cslib.ForMathlib.ZLattice.evalRank`: matrix rank of `tensorEval w`.

## Main results

* `Cslib.ForMathlib.ZLattice.discreteTopology_tensorLattice`, `isZLattice_tensorLattice`,
  `finrank_tensorLattice`, `latticeDet_tensorLattice`, `normalizedDet_tensorLattice`,
  `map_tensorLattice_restrictToSpan_left`, `le_normalizedDet_tensorLattice_of_corank`,
  `evalRank_mapInclIsometry`, and `dualSubmodule_tensorLattice`.
* `Cslib.ForMathlib.ZLattice.norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice`,
  `minNormalizedDet_pow_mul_latticeDet_eval_le`,
  `minNormalizedDet_mul_le_minimum_tensorLattice`,
  `minNormalizedDet_tensorLattice_rank_one_left`, and
  `minNormalizedDet_tensorLattice_rank_one_right`.

## References

* J.-B. Bost, *Semi-stability and heights of cycles* [Bost1994] and *Algebraic leaves of
  algebraic foliations over number fields* [Bost2001].
* Y. André, *On nef and semistable hermitian lattices, and their behaviour under tensor
  product* [Andre2011].
* E. de Shalit and O. Parzanchevski, *On tensor products of semistable lattices*
  [deShalitParzanchevski2012].
* É. Gaudron and G. Rémond, *Minima, pentes et algèbre tensorielle* [GaudronRemond2013].
-/

public section

noncomputable section

open Module InnerProductSpace TensorProduct
open scoped Matrix RealInnerProductSpace TensorProduct Kronecker

open ZLattice

namespace Cslib.ForMathlib.ZLattice

/-! ### 1. Tensor product lattices, bases, and determinants -/

section TensorBasics

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- The tensor product of two `ℤ`-submodules `L₁ ≤ E₁` and `L₂ ≤ E₂` inside `E₁ ⊗[ℝ] E₂`. -/
@[expose] def tensorLattice (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) :
    Submodule ℤ (E₁ ⊗[ℝ] E₂) :=
  Submodule.span ℤ { z : E₁ ⊗[ℝ] E₂ | ∃ x ∈ L₁, ∃ y ∈ L₂, z = x ⊗ₜ[ℝ] y }

/-- Pure tensor of lattice elements belongs to `tensorLattice`. -/
theorem tmul_mem_tensorLattice {L₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂}
    {x : E₁} {y : E₂} (hx : x ∈ L₁) (hy : y ∈ L₂) :
    x ⊗ₜ[ℝ] y ∈ tensorLattice L₁ L₂ :=
  Submodule.subset_span ⟨x, hx, y, hy, rfl⟩

/-- Left annihilation of `tensorLattice` by `⊥`. -/
@[simp]
theorem tensorLattice_bot_left (L₂ : Submodule ℤ E₂) :
    tensorLattice (⊥ : Submodule ℤ E₁) L₂ = ⊥ :=
  eq_bot_iff.mpr (Submodule.span_le.mpr fun _ ⟨_, hx, _, _, h⟩ => by
    rw [SetLike.mem_coe, Submodule.mem_bot, h, (Submodule.mem_bot ℤ).mp hx, zero_tmul])

/-- Right annihilation of `tensorLattice` by `⊥`. -/
@[simp]
theorem tensorLattice_bot_right (L₁ : Submodule ℤ E₁) :
    tensorLattice L₁ (⊥ : Submodule ℤ E₂) = ⊥ :=
  eq_bot_iff.mpr (Submodule.span_le.mpr fun _ ⟨_, _, _, hy, h⟩ => by
    rw [SetLike.mem_coe, Submodule.mem_bot, h, (Submodule.mem_bot ℤ).mp hy, tmul_zero])

/-- Spanning sets of `L₁` and `L₂` span `tensorLattice L₁ L₂` via pure tensors. -/
theorem span_range_tmul_eq_tensorLattice {ι₁ ι₂ : Type*}
    {b₁ : ι₁ → E₁} {b₂ : ι₂ → E₂}
    {L₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂}
    (hb₁ : Submodule.span ℤ (Set.range b₁) = L₁)
    (hb₂ : Submodule.span ℤ (Set.range b₂) = L₂) :
    Submodule.span ℤ (Set.range fun p : ι₁ × ι₂ => b₁ p.1 ⊗ₜ[ℝ] b₂ p.2) =
      tensorLattice L₁ L₂ := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨p, rfl⟩
    exact tmul_mem_tensorLattice
      (hb₁ ▸ Submodule.subset_span ⟨p.1, rfl⟩)
      (hb₂ ▸ Submodule.subset_span ⟨p.2, rfl⟩)
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, hx, y, hy, rfl⟩
    rw [← hb₁] at hx
    rw [← hb₂] at hy
    refine Submodule.span_induction (fun _ ⟨i, hi⟩ => ?_) (by simp)
      (fun u v _ _ hu hv => by rw [add_tmul]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu => by
        rw [← Int.cast_smul_eq_zsmul ℝ c, ← smul_tmul', Int.cast_smul_eq_zsmul]
        exact Submodule.smul_mem _ _ hu) hx
    subst hi
    refine Submodule.span_induction (fun _ ⟨j, hj⟩ => ?_) (by simp)
      (fun u v _ _ hu hv => by rw [tmul_add]; exact Submodule.add_mem _ hu hv)
      (fun c u _ hu => by
        rw [← Int.cast_smul_eq_zsmul ℝ c, tmul_smul, Int.cast_smul_eq_zsmul]
        exact Submodule.smul_mem _ _ hu) hy
    subst hj
    exact Submodule.subset_span ⟨(i, j), rfl⟩

/-- Mapping `tensorLattice L₁ L₂` by `TensorProduct.map f₁ f₂` equals
`tensorLattice (L₁.map f₁) (L₂.map f₂)`. -/
theorem map_tensorLattice_eq {F₁ F₂ : Type*}
    [NormedAddCommGroup F₁] [InnerProductSpace ℝ F₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℝ F₂]
    (f₁ : E₁ →ₗ[ℝ] F₁) (f₂ : E₂ →ₗ[ℝ] F₂)
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) :
    (tensorLattice L₁ L₂).map ((TensorProduct.map f₁ f₂).restrictScalars ℤ) =
      tensorLattice (L₁.map (f₁.restrictScalars ℤ)) (L₂.map (f₂.restrictScalars ℤ)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨w, hw, rfl⟩
    induction hw using Submodule.span_induction with
    | mem _ hxy =>
        obtain ⟨x, hx, y, hy, rfl⟩ := hxy
        exact tmul_mem_tensorLattice ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    | zero => simp
    | add u v _ _ hu hv => simpa only [map_add] using Submodule.add_mem _ hu hv
    | smul c u _ hu => simpa only [map_zsmul] using Submodule.smul_mem _ c hu
  · rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x ⊗ₜ[ℝ] y, tmul_mem_tensorLattice hx hy, rfl⟩

/-- Nonzero factors yield a nonzero tensor-product lattice. -/
theorem tensorLattice_ne_bot {L₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂}
    (hL₁ : L₁ ≠ ⊥) (hL₂ : L₂ ≠ ⊥) : tensorLattice L₁ L₂ ≠ ⊥ := fun h => by
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL₁
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL₂
  have h0 : ‖x ⊗ₜ[ℝ] y‖ = 0 :=
    norm_eq_zero.mpr ((Submodule.mem_bot ℤ).mp (h ▸ tmul_mem_tensorLattice hx hy))
  rw [TensorProduct.norm_tmul, mul_eq_zero, norm_eq_zero, norm_eq_zero] at h0
  exact h0.elim hx0 hy0

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]

/-- The tensor product of two discrete `ℤ`-submodules is discrete in `E₁ ⊗[ℝ] E₂`. -/
theorem discreteTopology_tensorLattice (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂] :
    DiscreteTopology (tensorLattice L₁ L₂) := by
  obtain ⟨b₁, hb₁_li, hb₁_span⟩ := exists_basis_of_discrete L₁
  obtain ⟨b₂, hb₂_li, hb₂_span⟩ := exists_basis_of_discrete L₂
  have hli : LinearIndependent ℝ (fun p : Fin _ × Fin _ => b₁ p.1 ⊗ₜ[ℝ] b₂ p.2) :=
    LinearIndependent.tmul_of_isDomain hb₁_li hb₂_li
  let e := (Fintype.equivFin (Fin (finrank ℝ (Submodule.span ℝ (L₁ : Set E₁))) ×
    Fin (finrank ℝ (Submodule.span ℝ (L₂ : Set E₂))))).symm
  have hdisc := discreteTopology_span_int (hli.comp e e.injective)
  rwa [Set.range_comp, e.range_eq_univ, Set.image_univ,
    span_range_tmul_eq_tensorLattice hb₁_span hb₂_span] at hdisc

private noncomputable def basisOfTensorBases (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    {k₁ k₂ : ℕ} {b₁ : Fin k₁ → E₁} {b₂ : Fin k₂ → E₂}
    (hb₁_li : LinearIndependent ℝ b₁) (hb₁_span : Submodule.span ℤ (Set.range b₁) = L₁)
    (hb₂_li : LinearIndependent ℝ b₂) (hb₂_span : Submodule.span ℤ (Set.range b₂) = L₂) :
    Basis (Fin k₁ × Fin k₂) ℤ (tensorLattice L₁ L₂) :=
  let hspan := span_range_tmul_eq_tensorLattice hb₁_span hb₂_span
  let hli : LinearIndependent ℤ (fun p : Fin k₁ × Fin k₂ => b₁ p.1 ⊗ₜ[ℝ] b₂ p.2) :=
    (LinearIndependent.tmul_of_isDomain hb₁_li hb₂_li).restrict_scalars
      (fun a b h => by simpa using h)
  (Basis.span hli).map (LinearEquiv.ofEq _ _ hspan)

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem basisOfTensorBases_apply (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    {k₁ k₂ : ℕ} {b₁ : Fin k₁ → E₁} {b₂ : Fin k₂ → E₂}
    (hb₁_li : LinearIndependent ℝ b₁) (hb₁_span : Submodule.span ℤ (Set.range b₁) = L₁)
    (hb₂_li : LinearIndependent ℝ b₂) (hb₂_span : Submodule.span ℤ (Set.range b₂) = L₂)
    (p : Fin k₁ × Fin k₂) :
    (basisOfTensorBases L₁ L₂ hb₁_li hb₁_span hb₂_li hb₂_span p : E₁ ⊗[ℝ] E₂) =
      b₁ p.1 ⊗ₜ[ℝ] b₂ p.2 := by
  simp [basisOfTensorBases, Basis.span_apply]

/-- Rank multiplicativity `finrank ℤ (L₁ ⊗ L₂) = finrank ℤ L₁ * finrank ℤ L₂` for discrete
lattices. -/
theorem finrank_tensorLattice (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂] :
    finrank ℤ (tensorLattice L₁ L₂) = finrank ℤ L₁ * finrank ℤ L₂ := by
  obtain ⟨b₁, hb₁_li, hb₁_span⟩ := exists_basis_of_discrete L₁
  obtain ⟨b₂, hb₂_li, hb₂_span⟩ := exists_basis_of_discrete L₂
  let b := basisOfTensorBases L₁ L₂ hb₁_li hb₁_span hb₂_li hb₂_span
  rw [finrank_eq_finrank_span L₁, finrank_eq_finrank_span L₂, finrank_eq_card_basis b,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- Full-rank tensor lattice instance when `L₁` and `L₂` are full-rank discrete lattices. -/
theorem isZLattice_tensorLattice (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    [DiscreteTopology (tensorLattice L₁ L₂)] :
    IsZLattice ℝ (tensorLattice L₁ L₂) := by
  refine ⟨le_antisymm le_top fun z _ => ?_⟩
  refine z.inductionOn (fun x y => ?_) (fun u v hu hv => Submodule.add_mem _ hu hv)
  have hx : x ∈ Submodule.span ℝ (L₁ : Set E₁) := by rw [IsZLattice.span_top]; trivial
  have hy : y ∈ Submodule.span ℝ (L₂ : Set E₂) := by rw [IsZLattice.span_top]; trivial
  refine Submodule.span_induction (fun a ha => ?_) (by simp)
    (fun u v _ _ hu hv => by rw [add_tmul]; exact Submodule.add_mem _ hu hv)
    (fun c u _ hu => by rw [← smul_tmul']; exact Submodule.smul_mem _ _ hu) hx
  refine Submodule.span_induction (fun b hb => ?_) (by simp)
    (fun u v _ _ hu hv => by rw [tmul_add]; exact Submodule.add_mem _ hu hv)
    (fun c u _ hu => by rw [tmul_smul]; exact Submodule.smul_mem _ _ hu) hy
  exact Submodule.subset_span (tmul_mem_tensorLattice ha hb)

/-- Determinant formula `det(L₁ ⊗ L₂) = det(L₁) ^ rk(L₂) * det(L₂) ^ rk(L₁)`. -/
theorem latticeDet_tensorLattice (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂] :
    latticeDet (tensorLattice L₁ L₂) =
      latticeDet L₁ ^ finrank ℤ L₂ * latticeDet L₂ ^ finrank ℤ L₁ := by
  obtain ⟨b₁, hb₁_li, hb₁_span⟩ := exists_basis_of_discrete L₁
  obtain ⟨b₂, hb₂_li, hb₂_span⟩ := exists_basis_of_discrete L₂
  let bL₁ : Basis (Fin _) ℤ L₁ :=
    (Basis.span (hb₁_li.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hb₁_span)
  let bL₂ : Basis (Fin _) ℤ L₂ :=
    (Basis.span (hb₂_li.restrict_scalars' ℤ)).map (LinearEquiv.ofEq _ _ hb₂_span)
  let bT := basisOfTensorBases L₁ L₂ hb₁_li hb₁_span hb₂_li hb₂_span
  have hgram :
      (Matrix.gram ℝ fun p => (bT p : E₁ ⊗[ℝ] E₂)) =
        (Matrix.gram ℝ fun i => (bL₁ i : E₁)) ⊗ₖ (Matrix.gram ℝ fun j => (bL₂ j : E₂)) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp [Matrix.gram_apply, bT, basisOfTensorBases_apply, bL₁, bL₂, TensorProduct.inner_tmul]
  rw [latticeDet_eq_sqrt_det_gram bT, latticeDet_eq_sqrt_det_gram bL₁,
    latticeDet_eq_sqrt_det_gram bL₂, hgram, Matrix.det_kronecker,
    Fintype.card_fin, Fintype.card_fin]
  conv_rhs => rw [finrank_eq_finrank_span L₁, finrank_eq_finrank_span L₂]
  have hd1 := Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ fun i => (bL₁ i : E₁))
  have hd2 := Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ fun j => (bL₂ j : E₂))
  rw [Real.sqrt_mul (pow_nonneg hd1 _)]
  simp only [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hd1, ← Real.rpow_mul hd2,
    mul_comm (1 / (2 : ℝ))]

/-- Normalized determinant multiplicativity `nd(L₁ ⊗ L₂) = nd(L₁) * nd(L₂)`. -/
theorem normalizedDet_tensorLattice {L₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂}
    [DiscreteTopology L₁] [DiscreteTopology L₂] (hL₁ : L₁ ≠ ⊥) (hL₂ : L₂ ≠ ⊥) :
    normalizedDet (tensorLattice L₁ L₂) = normalizedDet L₁ * normalizedDet L₂ := by
  have hr1 : 0 < finrank ℤ L₁ := finrank_pos_of_ne_bot hL₁
  have hr2 : 0 < finrank ℤ L₂ := finrank_pos_of_ne_bot hL₂
  have hr12 : 0 < finrank ℤ (tensorLattice L₁ L₂) := by
    rw [finrank_tensorLattice L₁ L₂]; exact Nat.mul_pos hr1 hr2
  have hpow : (normalizedDet L₁ * normalizedDet L₂) ^ finrank ℤ (tensorLattice L₁ L₂) =
      latticeDet (tensorLattice L₁ L₂) := by
    rw [finrank_tensorLattice L₁ L₂, mul_pow, pow_mul, normalizedDet_pow_finrank hr1,
      pow_mul', normalizedDet_pow_finrank hr2, latticeDet_tensorLattice L₁ L₂]
  exact (pow_left_inj₀ (normalizedDet_nonneg (tensorLattice L₁ L₂))
    (mul_nonneg (normalizedDet_nonneg L₁) (normalizedDet_nonneg L₂)) hr12.ne').mp
    ((normalizedDet_pow_finrank hr12).trans hpow.symm)

/-- The minimum normalized determinant of `L₁ ⊗ L₂` is at most `nd_min(L₁) * nd_min(L₂)`. -/
theorem minNormalizedDet_tensorLattice_le {L₁ : Submodule ℤ E₁} {L₂ : Submodule ℤ E₂}
    [DiscreteTopology L₁] [DiscreteTopology L₂] (hL₁ : L₁ ≠ ⊥) (hL₂ : L₂ ≠ ⊥) :
    minNormalizedDet (tensorLattice L₁ L₂) ≤ minNormalizedDet L₁ * minNormalizedDet L₂ := by
  have h1 : ∀ U₁ ≤ L₁, U₁ ≠ ⊥ → ∀ U₂ ≤ L₂, U₂ ≠ ⊥ →
      minNormalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet U₁ * normalizedDet U₂ := by
    intro U₁ hU₁ hU₁0 U₂ hU₂ hU₂0
    have : DiscreteTopology U₁ := DiscreteTopology.of_subset inferInstance hU₁
    have : DiscreteTopology U₂ := DiscreteTopology.of_subset inferInstance hU₂
    have hsub : tensorLattice U₁ U₂ ≤ tensorLattice L₁ L₂ := Submodule.span_le.mpr fun _ h => by
      obtain ⟨x, hx, y, hy, rfl⟩ := h; exact tmul_mem_tensorLattice (hU₁ hx) (hU₂ hy)
    calc minNormalizedDet (tensorLattice L₁ L₂)
        ≤ normalizedDet (tensorLattice U₁ U₂) :=
          minNormalizedDet_le_normalizedDet hsub (tensorLattice_ne_bot hU₁0 hU₂0)
      _ = normalizedDet U₁ * normalizedDet U₂ := normalizedDet_tensorLattice hU₁0 hU₂0
  have hle_right (U₁ : Submodule ℤ E₁) (hU₁ : U₁ ≤ L₁) (hU₁0 : U₁ ≠ ⊥) :
      minNormalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet U₁ * minNormalizedDet L₂ := by
    have : DiscreteTopology U₁ := DiscreteTopology.of_subset inferInstance hU₁
    have hpos1 : 0 < normalizedDet U₁ := normalizedDet_pos U₁
    rw [← div_le_iff₀' hpos1]
    exact (le_minNormalizedDet_iff hL₂).mpr fun U₂ hU₂ hU₂0 =>
      (div_le_iff₀' hpos1).mpr (h1 U₁ hU₁ hU₁0 U₂ hU₂ hU₂0)
  have hpos2 : 0 < minNormalizedDet L₂ := minNormalizedDet_pos hL₂
  rw [← div_le_iff₀ hpos2]
  exact (le_minNormalizedDet_iff hL₁).mpr fun U₁ hU₁ hU₁0 =>
    (div_le_iff₀ hpos2).mpr (hle_right U₁ hU₁ hU₁0)

end TensorBasics

/-! ### 2. Tensor-lattice restriction, symmetry, and dual lattice -/

section TensorDualAndIsometry

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Mapping `tensorLattice (restrictToSpan L₁) (restrictToSpan L₂)` by `mapInclIsometry` recovers
`tensorLattice L₁ L₂`. -/
theorem map_tensorLattice_restrictToSpan (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) :
    (tensorLattice (restrictToSpan L₁) (restrictToSpan L₂)).map
        ((TensorProduct.mapInclIsometry (Submodule.span ℝ (L₁ : Set E₁))
          (Submodule.span ℝ (L₂ : Set E₂))).toLinearMap.restrictScalars ℤ) =
      tensorLattice L₁ L₂ :=
  (map_tensorLattice_eq (Submodule.span ℝ (L₁ : Set E₁)).subtype
    (Submodule.span ℝ (L₂ : Set E₂)).subtype _ _).trans
    (by rw [restrictToSpan_map, restrictToSpan_map])

/-- Mapping `tensorLattice (restrictToSpan L₁) L₂` by `subtypeₗᵢ.rTensor E₂` recovers
`tensorLattice L₁ L₂`. -/
theorem map_tensorLattice_restrictToSpan_left (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) :
    (tensorLattice (restrictToSpan L₁) L₂).map
        (((Submodule.span ℝ (L₁ : Set E₁)).subtypeₗᵢ.rTensor E₂).toLinearMap.restrictScalars
          ℤ) =
      tensorLattice L₁ L₂ := by
  rw [show (((Submodule.span ℝ (L₁ : Set E₁)).subtypeₗᵢ.rTensor E₂).toLinearMap.restrictScalars ℤ) =
      (TensorProduct.map (Submodule.span ℝ (L₁ : Set E₁)).subtype LinearMap.id).restrictScalars ℤ
      from rfl,
    map_tensorLattice_eq, restrictToSpan_map,
    show (LinearMap.id : E₂ →ₗ[ℝ] E₂).restrictScalars ℤ = LinearMap.id from rfl,
    Submodule.map_id]

/-- Commuting tensor factors identifies `tensorLattice L₁ L₂` isometrically with
`tensorLattice L₂ L₁`. -/
theorem map_tensorLattice_commIsometry (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂) :
    (tensorLattice L₁ L₂).map
        ((TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry.toLinearMap.restrictScalars ℤ) =
      tensorLattice L₂ L₁ := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rintro _ ⟨w, hw, rfl⟩
    refine Submodule.span_induction (fun _ hxy => ?_) (by simp)
      (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun c a _ ha => by rw [map_zsmul]; exact Submodule.smul_mem _ c ha) hw
    obtain ⟨x, hx, y, hy, rfl⟩ := hxy
    change TensorProduct.comm ℝ E₁ E₂ (x ⊗ₜ[ℝ] y) ∈ tensorLattice L₂ L₁
    rw [TensorProduct.comm_tmul]
    exact tmul_mem_tensorLattice hy hx
  · rintro _ ⟨y, hy, x, hx, rfl⟩
    exact ⟨x ⊗ₜ[ℝ] y, tmul_mem_tensorLattice hx hy, by simp⟩

/-- The inner-product dual of `tensorLattice L₁ L₂` is `tensorLattice L₁* L₂*` for full-rank
discrete lattices. -/
theorem dualSubmodule_tensorLattice
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂] :
    LinearMap.BilinForm.dualSubmodule (innerₗ (E₁ ⊗[ℝ] E₂)) (tensorLattice L₁ L₂) =
      tensorLattice (LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁)
        (LinearMap.BilinForm.dualSubmodule (innerₗ E₂) L₂) := by
  classical
  let b₁Z := Module.finBasis ℤ L₁
  let b₂Z := Module.finBasis ℤ L₂
  let b₁ := b₁Z.ofZLatticeBasis ℝ
  let b₂ := b₂Z.ofZLatticeBasis ℝ
  let d₁ := LinearMap.BilinForm.dualBasis (innerₗ E₁) ZLattice.innerₗ_nondegenerate b₁
  let d₂ := LinearMap.BilinForm.dualBasis (innerₗ E₂) ZLattice.innerₗ_nondegenerate b₂
  have hD₁ : LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁ =
      Submodule.span ℤ (Set.range d₁) := by
    conv_lhs => rw [← b₁Z.ofZLatticeBasis_span ℝ]
    exact LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ E₁)
      ZLattice.innerₗ_nondegenerate b₁
  have hD₂ : LinearMap.BilinForm.dualSubmodule (innerₗ E₂) L₂ =
      Submodule.span ℤ (Set.range d₂) := by
    conv_lhs => rw [← b₂Z.ofZLatticeBasis_span ℝ]
    exact LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ E₂)
      ZLattice.innerₗ_nondegenerate b₂
  let b := b₁.tensorProduct b₂
  let v : Fin (finrank ℤ L₁) × Fin (finrank ℤ L₂) → E₁ ⊗[ℝ] E₂ := fun p => d₁ p.1 ⊗ₜ[ℝ] d₂ p.2
  have hb_span : Submodule.span ℤ (Set.range b) = tensorLattice L₁ L₂ := by
    rw [show Set.range b = Set.range fun p : Fin _ × Fin _ => b₁ p.1 ⊗ₜ[ℝ] b₂ p.2 by
      ext x; simp [b, Basis.tensorProduct_apply]]
    exact span_range_tmul_eq_tensorLattice
      (b₁Z.ofZLatticeBasis_span ℝ) (b₂Z.ofZLatticeBasis_span ℝ)
  have hdual : (LinearMap.BilinForm.dualBasis (innerₗ (E₁ ⊗[ℝ] E₂))
      ZLattice.innerₗ_nondegenerate b :
      Fin (finrank ℤ L₁) × Fin (finrank ℤ L₂) → E₁ ⊗[ℝ] E₂) = v := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    rintro ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
    simp only [v, innerₗ_apply_apply, b, Basis.tensorProduct_apply, TensorProduct.inner_tmul,
      d₁, d₂]
    have h1 := LinearMap.BilinForm.apply_dualBasis_left ZLattice.innerₗ_nondegenerate b₁ p₁ q₁
    have h2 := LinearMap.BilinForm.apply_dualBasis_left ZLattice.innerₗ_nondegenerate b₂ p₂ q₂
    simp only [innerₗ_apply_apply] at h1 h2
    rw [h1, h2]
    by_cases hp₁ : q₁ = p₁ <;> by_cases hp₂ : q₂ = p₂ <;> simp [hp₁, hp₂, Prod.ext_iff]
  rw [← hb_span, LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ (E₁ ⊗[ℝ] E₂))
    ZLattice.innerₗ_nondegenerate b, hdual]
  exact span_range_tmul_eq_tensorLattice hD₁.symm hD₂.symm

/-- Semistable tensor-product corank transfer: if `L₁, L₂` are full-rank discrete semistable
lattices, `S ≤ L₁ ⊗ L₂` is a nonzero sublattice, and every nonzero sublattice
`W ≤ L₁* ⊗ L₂*` of rank `rk (L₁ ⊗ L₂) - rk S` satisfies `nd_min L₁* * nd_min L₂* ≤ nd W`, then
`nd (L₁ ⊗ L₂) ≤ nd S`. -/
theorem le_normalizedDet_tensorLattice_of_corank
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    (hss₁ : minNormalizedDet L₁ = normalizedDet L₁)
    (hss₂ : minNormalizedDet L₂ = normalizedDet L₂)
    {S : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hS : S ≤ tensorLattice L₁ L₂) (hS0 : S ≠ ⊥)
    (hdual : let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
      let D₂ := LinearMap.BilinForm.dualSubmodule (innerₗ E₂) L₂
      ∀ [Nontrivial E₁] [Nontrivial E₂]
        [DiscreteTopology D₁] [IsZLattice ℝ D₁] [DiscreteTopology D₂] [IsZLattice ℝ D₂]
        [DiscreteTopology (tensorLattice D₁ D₂)]
        (W : Submodule ℤ (E₁ ⊗[ℝ] E₂)), W ≤ tensorLattice D₁ D₂ → W ≠ ⊥ →
        finrank ℤ W = finrank ℤ (tensorLattice L₁ L₂) - finrank ℤ S →
        minNormalizedDet D₁ * minNormalizedDet D₂ ≤ normalizedDet W) :
    normalizedDet (tensorLattice L₁ L₂) ≤ normalizedDet S := by
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : IsZLattice ℝ (tensorLattice L₁ L₂) := isZLattice_tensorLattice L₁ L₂
  have : DiscreteTopology S := DiscreteTopology.of_subset inferInstance hS
  have hle : finrank ℤ S ≤ finrank ℤ (tensorLattice L₁ L₂) := by
    rw [finrank_eq_finrank_span S, finrank_eq_finrank_span (tensorLattice L₁ L₂)]
    exact Submodule.finrank_mono (Submodule.span_mono hS)
  rcases hle.eq_or_lt with heq | hlt
  · rw [normalizedDet_eq, normalizedDet_eq, heq]
    exact Real.rpow_le_rpow (latticeDet_nonneg _)
      (latticeDet_le_of_le_of_finrank_eq hS heq) (by positivity)
  have hT0 : tensorLattice L₁ L₂ ≠ ⊥ := fun h => hS0 (le_bot_iff.mp (h ▸ hS))
  have hL₁0 : L₁ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_left])
  have hL₂0 : L₂ ≠ ⊥ := fun h => hT0 (by rw [h, tensorLattice_bot_right])
  refine le_normalizedDet_of_corank (tensorLattice L₁ L₂) hS hS0 hlt fun W hW hWrk => ?_
  rw [dualSubmodule_tensorLattice L₁ L₂] at hW
  have : Nontrivial E₁ := Module.nontrivial_of_finrank_pos
    (by rw [← ZLattice.rank ℝ L₁]; exact finrank_pos_of_ne_bot hL₁0)
  have : Nontrivial E₂ := Module.nontrivial_of_finrank_pos
    (by rw [← ZLattice.rank ℝ L₂]; exact finrank_pos_of_ne_bot hL₂0)
  let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
  let D₂ := LinearMap.BilinForm.dualSubmodule (innerₗ E₂) L₂
  have : DiscreteTopology D₁ := discreteTopology_dualSubmodule L₁
  have : DiscreteTopology D₂ := discreteTopology_dualSubmodule L₂
  have : IsZLattice ℝ D₁ := isZLattice_dualSubmodule L₁
  have : IsZLattice ℝ D₂ := isZLattice_dualSubmodule L₂
  have : DiscreteTopology (tensorLattice D₁ D₂) := discreteTopology_tensorLattice D₁ D₂
  have : DiscreteTopology W := DiscreteTopology.of_subset inferInstance hW
  have hW0 : W ≠ ⊥ := fun h => by rw [h, finrank_bot] at hWrk; omega
  have hlow := hdual W hW hW0 hWrk
  rwa [minNormalizedDet_dualSubmodule_eq_inv L₁ hss₁,
    minNormalizedDet_dualSubmodule_eq_inv L₂ hss₂, ← mul_inv,
    ← normalizedDet_tensorLattice hL₁0 hL₂0] at hlow

end TensorDualAndIsometry

/-! ### 3. `tensorEval` and the general rank-1 sublattice bound -/

section RankOneBound

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Evaluation of a tensor `w ∈ E₁ ⊗[ℝ] E₂` as a linear map `E₁ →ₗ[ℝ] E₂`, sending
`x ⊗ₜ y` to `z ↦ ⟪x, z⟫_ℝ • y`. -/
noncomputable def tensorEval : (E₁ ⊗[ℝ] E₂) →ₗ[ℝ] (E₁ →ₗ[ℝ] E₂) :=
  TensorProduct.lift
    ((LinearMap.smulRightₗ : (E₁ →ₗ[ℝ] ℝ) →ₗ[ℝ] E₂ →ₗ[ℝ] E₁ →ₗ[ℝ] E₂).comp (innerₗ E₁))

@[simp]
theorem tensorEval_tmul (x : E₁) (y : E₂) (z : E₁) :
    tensorEval (x ⊗ₜ[ℝ] y) z = ⟪x, z⟫_ℝ • y := by
  rw [tensorEval, TensorProduct.lift.tmul]
  rfl

/-- The matrix rank of a tensor `w ∈ E₁ ⊗[ℝ] E₂`, defined as the rank of `tensorEval w`. -/
@[expose] noncomputable def evalRank (w : E₁ ⊗[ℝ] E₂) : ℕ :=
  Module.finrank ℝ (LinearMap.range (tensorEval w))

/-- Pairing `tensorEval w` against any orthonormal basis `e` of `E₁` recovers the inner product
on `E₁ ⊗[ℝ] E₂`. -/
theorem sum_inner_tensorEval_eq {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E₁)
    (w₁ w₂ : E₁ ⊗[ℝ] E₂) :
    ∑ i, ⟪tensorEval w₁ (e i), tensorEval w₂ (e i)⟫_ℝ = ⟪w₁, w₂⟫_ℝ := by
  refine TensorProduct.inductionOn w₁ (fun x₁ y₁ => ?_) (fun u v hu hv => by
    simp only [map_add, LinearMap.add_apply, inner_add_left, Finset.sum_add_distrib, hu, hv])
  refine TensorProduct.inductionOn w₂ (fun x₂ y₂ => ?_) (fun u v hu hv => by
    simp only [map_add, LinearMap.add_apply, inner_add_right, Finset.sum_add_distrib, hu, hv])
  simp only [tensorEval_tmul, real_inner_smul_left, real_inner_smul_right, TensorProduct.inner_tmul]
  calc ∑ i, ⟪x₂, e i⟫_ℝ * (⟪x₁, e i⟫_ℝ * ⟪y₁, y₂⟫_ℝ)
      = (∑ i, ⟪x₁, e i⟫_ℝ * ⟪e i, x₂⟫_ℝ) * ⟪y₁, y₂⟫_ℝ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [real_inner_comm (e i) x₂]; ring
    _ = ⟪x₁, x₂⟫_ℝ * ⟪y₁, y₂⟫_ℝ := by rw [e.sum_inner_mul_inner x₁ x₂]

/-- Hilbert–Schmidt identity: `∑ i, ‖tensorEval w (e i)‖ ^ 2 = ‖w‖ ^ 2` for any orthonormal basis
`e` of `E₁`. -/
theorem sum_norm_sq_tensorEval_eq {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E₁)
    (w : E₁ ⊗[ℝ] E₂) :
    ∑ i, ‖tensorEval w (e i)‖ ^ 2 = ‖w‖ ^ 2 := by
  calc ∑ i, ‖tensorEval w (e i)‖ ^ 2
      = ∑ i, ⟪tensorEval w (e i), tensorEval w (e i)⟫_ℝ := by simp_rw [real_inner_self_eq_norm_sq]
    _ = ⟪w, w⟫_ℝ := sum_inner_tensorEval_eq e w w
    _ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w

/-- For `w ≠ 0` in a finite-dimensional first factor, `tensorEval w ≠ 0`. -/
theorem tensorEval_ne_zero [FiniteDimensional ℝ E₁] {w : E₁ ⊗[ℝ] E₂} (hw : w ≠ 0) :
    tensorEval w ≠ 0 := by
  intro h0
  have hsum := sum_norm_sq_tensorEval_eq (stdOrthonormalBasis ℝ E₁) w
  simp only [h0, LinearMap.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Finset.sum_const_zero] at hsum
  exact hw (norm_eq_zero.mp (sq_eq_zero_iff.mp hsum.symm))

private theorem sum_norm_sq_tensorEval_orthogonal_ker [FiniteDimensional ℝ E₁] (w : E₁ ⊗[ℝ] E₂)
    {ι : Type*} [Fintype ι] (eS : OrthonormalBasis ι ℝ (LinearMap.ker (tensorEval w))ᗮ) :
    ∑ i, ‖tensorEval w (eS i)‖ ^ 2 = ‖w‖ ^ 2 := by
  classical
  let eK := stdOrthonormalBasis ℝ (LinearMap.ker (tensorEval w))
  let f : ι ⊕ Fin (finrank ℝ (LinearMap.ker (tensorEval w))) → E₁ :=
    Sum.elim (fun i => (eS i : E₁)) (fun j => (eK j : E₁))
  have horth : Orthonormal ℝ f := orthonormal_iff_ite.mpr fun
    | Sum.inl a, Sum.inl b => by
        simpa [f, Submodule.coe_inner] using orthonormal_iff_ite.mp eS.orthonormal a b
    | Sum.inl a, Sum.inr b => by
        simp [f, (real_inner_comm _ _).trans ((eS a).property _ (eK b).property)]
    | Sum.inr a, Sum.inl b => by simp [f, (eS b).property _ (eK a).property]
    | Sum.inr a, Sum.inr b => by
        simpa [f, Submodule.coe_inner] using orthonormal_iff_ite.mp eK.orthonormal a b
  have hcard :
      Fintype.card (ι ⊕ Fin (finrank ℝ (LinearMap.ker (tensorEval w)))) = finrank ℝ E₁ := by
    have hK := (LinearMap.ker (tensorEval w))ᗮ.finrank_add_finrank_orthogonal
    rw [Submodule.orthogonal_orthogonal] at hK
    rwa [Fintype.card_sum, Fintype.card_fin, ← finrank_eq_card_basis eS.toBasis]
  let eAll := OrthonormalBasis.mk horth
    (Submodule.eq_top_of_finrank_eq ((finrank_span_eq_card horth.linearIndependent).trans hcard)).ge
  have hsum := sum_norm_sq_tensorEval_eq eAll w
  rw [OrthonormalBasis.coe_mk, Fintype.sum_sum_type] at hsum
  have hzero : ∑ j, ‖tensorEval w (f (Sum.inr j))‖ ^ 2 = 0 := Finset.sum_eq_zero fun j _ => by
    simp [f, LinearMap.mem_ker.mp (eK j).property]
  simpa [f, hzero] using hsum

/-- Evaluating a tensor `w ∈ L₁ ⊗ L₂` on any vector of `L₁*` produces an element of `L₂`. -/
theorem tensorEval_mem_of_mem_dual (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂)
    {z : E₁} (hz : z ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁) :
    tensorEval w z ∈ L₂ := by
  induction hw using Submodule.span_induction with
  | mem _ hxy =>
      obtain ⟨x, hx, y, hy, rfl⟩ := hxy
      rw [tensorEval_tmul]
      obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hz x hx)
      have hxz : ⟪x, z⟫_ℝ = (m : ℝ) := by rw [real_inner_comm]; exact hm.symm
      rw [hxz, Int.cast_smul_eq_zsmul]
      exact L₂.smul_mem m hy
  | zero => rw [map_zero, LinearMap.zero_apply]; exact L₂.zero_mem
  | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply]; exact L₂.add_mem hu hv
  | smul c u _ hu =>
      change tensorEval (c • u) z ∈ L₂
      rw [← Int.cast_smul_eq_zsmul ℝ, map_smul, LinearMap.smul_apply, Int.cast_smul_eq_zsmul]
      exact L₂.smul_mem c hu

private theorem geom_mean_sq_prod_le {k : ℕ} (hk : 0 < k) (a : Fin k → ℝ) :
    (∏ i, a i) ^ 2 ≤ ((∑ i, a i ^ 2) / (k : ℝ)) ^ k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hgm := Real.geom_mean_le_arith_mean (Finset.univ : Finset (Fin k))
    (fun _ => 1) (fun i => a i ^ 2) (fun _ _ => zero_le_one)
    (by simpa using hk_pos) (fun i _ => sq_nonneg (a i))
  simp only [Real.rpow_one, one_mul, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at hgm
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) _)
    hgm k
  rwa [← Real.rpow_natCast _ k, ← Real.rpow_mul (Finset.prod_nonneg fun _ _ => sq_nonneg _),
    inv_mul_cancel₀ hk_pos.ne', Real.rpow_one, Finset.prod_pow] at hpow

/-- Orthogonal kernel/image rank decomposition for `tensorEval w`. -/
theorem tensorEval_rank_decomposition [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) (hw0 : w ≠ 0) :
    let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
    let T := tensorEval w
    let K := D₁ ⊓ (LinearMap.ker T).restrictScalars ℤ
    let Q := quotientLattice K D₁
    let I := D₁.map (T.restrictScalars ℤ)
    Submodule.span ℝ (K : Set E₁) = LinearMap.ker T ∧
      Submodule.span ℝ (Q : Set E₁) = (LinearMap.ker T)ᗮ ∧
      I = Q.map (T.restrictScalars ℤ) ∧
      0 < evalRank w ∧
      finrank ℤ Q = evalRank w ∧
      finrank ℤ I = evalRank w ∧
      LinearMap.range T = Submodule.span ℝ (I : Set E₂) := by
  intro D₁ T K Q I
  have : DiscreteTopology D₁ := discreteTopology_dualSubmodule L₁
  have : IsZLattice ℝ D₁ := isZLattice_dualSubmodule L₁
  have hI_le : I ≤ L₂ := fun _ ⟨z, hz, hzw⟩ => hzw ▸ tensorEval_mem_of_mem_dual L₁ L₂ hw hz
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI_le
  have : DiscreteTopology K := DiscreteTopology.of_subset inferInstance inf_le_left
  have hfin_I := Cslib.ForMathlib.LinearMap.finrank_map_add_finrank_inf_ker
    (T.restrictScalars ℤ) D₁
  have hI_span : Submodule.span ℝ (I : Set E₂) = LinearMap.range T := by
    simp [I, IsZLattice.span_top]
  have hrkI : finrank ℤ I = evalRank w :=
    (finrank_eq_finrank_span I).trans (congrArg (fun S : Submodule ℝ E₂ => finrank ℝ S) hI_span)
  have hrkK_real : finrank ℝ (Submodule.span ℝ (K : Set E₁)) = finrank ℝ (LinearMap.ker T) := by
    have hK_real := finrank_eq_finrank_span K
    have hD_real : finrank ℤ D₁ = finrank ℝ E₁ := ZLattice.rank ℝ D₁
    have hT_null := LinearMap.finrank_range_add_finrank_ker T
    change evalRank w + finrank ℝ (LinearMap.ker T) = finrank ℝ E₁ at hT_null
    change finrank ℤ I + finrank ℤ K = finrank ℤ D₁ at hfin_I
    omega
  have hK_span : Submodule.span ℝ (K : Set E₁) = LinearMap.ker T :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr fun _ hx => hx.2) hrkK_real
  have hK_sat : IsSaturated K D₁ := isSaturated_inf D₁ (LinearMap.ker T)
  have hQ_span : Submodule.span ℝ (Q : Set E₁) = (LinearMap.ker T)ᗮ := by
    rw [span_quotientLattice hK_sat.1, IsZLattice.span_top, top_inf_eq, hK_span]
  have hrkQ : finrank ℤ Q = evalRank w := by
    have hadd := finrank_add_quotientLattice hK_sat.1
    change finrank ℤ K + finrank ℤ Q = finrank ℤ D₁ at hadd
    change finrank ℤ I + finrank ℤ K = finrank ℤ D₁ at hfin_I
    omega
  have hI_eq_Q : I = Q.map (T.restrictScalars ℤ) := by
    have hproj (z : E₁) : T ((Submodule.span ℝ (K : Set E₁))ᗮ.starProjection z) = T z := by
      have hsplit := congrArg T (Submodule.starProjection_add_starProjection_orthogonal
        (K := Submodule.span ℝ (K : Set E₁)) z)
      have h0 : T ((Submodule.span ℝ (K : Set E₁)).starProjection z) = 0 :=
        LinearMap.mem_ker.mp (hK_span ▸ Submodule.starProjection_apply_mem _ z)
      simpa only [map_add, h0, zero_add] using hsplit
    ext y
    simp only [I, Q, quotientLattice, Submodule.mem_map, LinearMap.coe_restrictScalars]
    exact ⟨fun ⟨z, hz, hzy⟩ => ⟨_, ⟨z, hz, rfl⟩, hzy ▸ hproj z⟩,
      fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ => ⟨z, hz, hzy ▸ (hproj z).symm⟩⟩
  have hpos : 0 < evalRank w :=
    have : Nontrivial (LinearMap.range T) := Submodule.nontrivial_iff_ne_bot.mpr
      fun h => tensorEval_ne_zero hw0 (LinearMap.range_eq_bot.mp h)
    Module.finrank_pos
  exact ⟨hK_span, hQ_span, hI_eq_Q, hpos, hrkQ, hrkI, hI_span.symm⟩

private theorem latticeDet_eval_image_le [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) (hw0 : w ≠ 0) :
    let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
    let T := tensorEval w
    let Q := quotientLattice (D₁ ⊓ (LinearMap.ker T).restrictScalars ℤ) D₁
    let I := D₁.map (T.restrictScalars ℤ)
    latticeDet I ^ 2 ≤ latticeDet Q ^ 2 * (‖w‖ ^ 2 / (evalRank w : ℝ)) ^ evalRank w := by
  intro D₁ T Q I
  obtain ⟨_, hQ_span, hI_eq_Q, hk_pos, hrkQ, _, _⟩ :=
    tensorEval_rank_decomposition L₁ L₂ hw hw0
  have : DiscreteTopology D₁ := discreteTopology_dualSubmodule L₁
  have : DiscreteTopology Q :=
    discreteTopology_quotientLattice (isSaturated_inf D₁ (LinearMap.ker T)).1
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance
    fun _ ⟨z, hz, hzw⟩ => hzw ▸ tensorEval_mem_of_mem_dual L₁ L₂ hw hz
  set S := (LinearMap.ker T)ᗮ
  have hrkS : finrank ℝ S = evalRank w := by rw [← hQ_span, ← finrank_eq_finrank_span Q, hrkQ]
  let eS : OrthonormalBasis (Fin (evalRank w)) ℝ S :=
    (stdOrthonormalBasis ℝ S).reindex (finCongr hrkS)
  let bQ := (Module.finBasis ℤ Q).reindex (finCongr hrkQ)
  let u : Fin (evalRank w) → S := fun j => ⟨bQ j, hQ_span ▸ Submodule.subset_span (bQ j).property⟩
  let M := eS.toBasis.toMatrix u
  have hcol (j : Fin (evalRank w)) : (bQ j : E₁) = ∑ i, M i j • (eS i : E₁) := by
    simpa [u, M] using congrArg S.subtype (eS.toBasis.sum_toMatrix_smul_self u j).symm
  have hdetQ_eq : latticeDet Q = |M.det| := by
    have hId : Matrix.gram ℝ (fun i => (eS i : E₁)) = 1 := Matrix.gram_eq_one_iff_orthonormal.mpr
      (by simpa [orthonormal_iff_ite] using orthonormal_iff_ite.mp eS.orthonormal)
    have hgramQ : Matrix.gram ℝ (fun j => (bQ j : E₁)) = Mᵀ * M := by
      simpa [funext hcol, hId] using
        Cslib.ForMathlib.Matrix.gram_linearCombination (fun i => (eS i : E₁)) M
    rw [latticeDet_eq_sqrt_det_gram bQ, hgramQ, Matrix.det_mul, Matrix.det_transpose, ← sq,
      Real.sqrt_sq_eq_abs]
  have hinj : Set.InjOn (T.restrictScalars ℤ) Q := fun a ha b hb h => sub_eq_zero.mp <|
    inner_self_eq_zero.mp ((hQ_span ▸ Submodule.subset_span (Q.sub_mem ha hb) : a - b ∈ S) _
      (LinearMap.mem_ker.mpr ((map_sub T a b).trans (sub_eq_zero.mpr h))))
  let eQI : Q ≃ₗ[ℤ] I :=
    (LinearEquiv.ofBijective ((T.restrictScalars ℤ).submoduleMap Q)
      ⟨LinearMap.submoduleMap_injective_of_injOn hinj, LinearMap.submoduleMap_surjective _ _⟩).trans
      (LinearEquiv.ofEq _ _ hI_eq_Q.symm)
  let bI := bQ.map eQI
  have hgramI : Matrix.gram ℝ (fun j => (bI j : E₂)) =
      Mᵀ * Matrix.gram ℝ (fun i => T (eS i : E₁)) * M := by
    have hbI : (fun j => (bI j : E₂)) = fun j => ∑ i, M i j • T (eS i : E₁) := funext fun j =>
      (congrArg T (hcol j)).trans (by simp only [map_sum, map_smul])
    rw [hbI]
    exact Cslib.ForMathlib.Matrix.gram_linearCombination (fun i => T (eS i : E₁)) M
  have hhad : (Matrix.gram ℝ (fun i => T (eS i : E₁))).det ≤
      (∏ i : Fin (evalRank w), ‖T (eS i : E₁)‖) ^ 2 := by
    rw [← Finset.prod_pow, InnerProductSpace.det_gram_eq_prod_norm_gramSchmidt_sq]
    exact Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ =>
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
        (InnerProductSpace.norm_gramSchmidt_le ℝ (fun i => T (eS i : E₁)) i)
  have hgm := geom_mean_sq_prod_le hk_pos (fun i => ‖T (eS i : E₁)‖)
  rw [sum_norm_sq_tensorEval_orthogonal_ker w eS] at hgm
  rw [latticeDet_eq_sqrt_det_gram bI,
    Real.sq_sqrt (Matrix.PosSemidef.det_nonneg (Matrix.posSemidef_gram ℝ _)),
    hgramI, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetQ_eq, sq_abs,
    mul_right_comm, ← sq]
  exact mul_le_mul_of_nonneg_left (hhad.trans hgm) (sq_nonneg _)

/-- Evaluation-image determinant bound against `minNormalizedDet L₁` and `‖w‖ / √(evalRank w)`. -/
theorem minNormalizedDet_pow_mul_latticeDet_eval_le
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) (hw0 : w ≠ 0) :
    let D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
    let I := D₁.map ((tensorEval w).restrictScalars ℤ)
    minNormalizedDet L₁ ^ evalRank w * latticeDet I ≤
      (‖w‖ / √(evalRank w : ℝ)) ^ evalRank w := by
  intro D₁ I
  set K := D₁ ⊓ (LinearMap.ker (tensorEval w)).restrictScalars ℤ
  set Q := quotientLattice K D₁
  set U₁ := L₁ ⊓ (Submodule.span ℝ (K : Set E₁))ᗮ.restrictScalars ℤ
  set k := evalRank w
  obtain ⟨_, _, _, hk_pos, hrkQ, _, _⟩ := tensorEval_rank_decomposition L₁ L₂ hw hw0
  obtain ⟨hrkU₁, hdet_U₁Q⟩ :=
    latticeDet_inf_orthogonal_mul_quotient_le_one L₁ (LinearMap.ker (tensorEval w))
  have hdet_I := latticeDet_eval_image_le L₁ L₂ hw hw0
  have : DiscreteTopology U₁ := DiscreteTopology.of_subset inferInstance inf_le_left
  have hrkU₁' : finrank ℤ U₁ = k := hrkU₁.trans hrkQ
  have hU₁_ne : U₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hrkU₁'; omega
  have hc1_nonneg : 0 ≤ minNormalizedDet L₁ := minNormalizedDet_nonneg L₁
  have hc_pow1 : minNormalizedDet L₁ ^ k ≤ latticeDet U₁ := hrkU₁' ▸
    pow_finrank_le_latticeDet hU₁_ne hc1_nonneg
      (minNormalizedDet_le_normalizedDet inf_le_left hU₁_ne)
  have hsq_eq : (‖w‖ ^ 2 / (k : ℝ)) ^ k = ((‖w‖ / √k) ^ k) ^ 2 := by
    conv_rhs => rw [← pow_mul, mul_comm k 2, pow_mul, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
  have hI_nn := latticeDet_nonneg I
  have hU₁_nn := latticeDet_nonneg U₁
  have hQ_nn := latticeDet_nonneg Q
  have hsq : (minNormalizedDet L₁ ^ k * latticeDet I) ^ 2 ≤ ((‖w‖ / √k) ^ k) ^ 2 := calc
    (minNormalizedDet L₁ ^ k * latticeDet I) ^ 2
        ≤ (latticeDet U₁ * latticeDet I) ^ 2 := by gcongr
    _ = latticeDet U₁ ^ 2 * latticeDet I ^ 2 := mul_pow _ _ _
    _ ≤ latticeDet U₁ ^ 2 * (latticeDet Q ^ 2 * (‖w‖ ^ 2 / (k : ℝ)) ^ k) := by gcongr
    _ = (latticeDet U₁ * latticeDet Q) ^ 2 * (‖w‖ ^ 2 / (k : ℝ)) ^ k := by ring
    _ ≤ 1 ^ 2 * (‖w‖ ^ 2 / (k : ℝ)) ^ k := by gcongr
    _ = ((‖w‖ / √k) ^ k) ^ 2 := by rw [one_pow, one_mul, hsq_eq]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp hsq

private theorem norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice_isZLattice
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) (hw0 : w ≠ 0) :
    √(evalRank w) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤ ‖w‖ := by
  set D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
  set I := D₁.map ((tensorEval w).restrictScalars ℤ)
  set k := evalRank w
  obtain ⟨_, _, _, hk_pos, _, hrkI, _⟩ := tensorEval_rank_decomposition L₁ L₂ hw hw0
  have hI_le : I ≤ L₂ := fun _ ⟨z, hz, hzw⟩ => hzw ▸ tensorEval_mem_of_mem_dual L₁ L₂ hw hz
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI_le
  change finrank ℤ I = k at hrkI
  have hI_ne : I ≠ ⊥ := fun h => absurd ((h ▸ hrkI).symm.trans (finrank_bot ℤ E₂)) hk_pos.ne'
  have hc1_nonneg : 0 ≤ minNormalizedDet L₁ := minNormalizedDet_nonneg L₁
  have hc2_nonneg : 0 ≤ minNormalizedDet L₂ := minNormalizedDet_nonneg L₂
  have hc_pow2 : minNormalizedDet L₂ ^ k ≤ latticeDet I := hrkI ▸
    pow_finrank_le_latticeDet hI_ne hc2_nonneg (minNormalizedDet_le_normalizedDet hI_le hI_ne)
  have hcomb : (minNormalizedDet L₁ * minNormalizedDet L₂) ^ k ≤ (‖w‖ / √k) ^ k := calc
    (minNormalizedDet L₁ * minNormalizedDet L₂) ^ k
        = minNormalizedDet L₁ ^ k * minNormalizedDet L₂ ^ k := mul_pow _ _ _
    _ ≤ minNormalizedDet L₁ ^ k * latticeDet I := by gcongr
    _ ≤ (‖w‖ / √k) ^ k := minNormalizedDet_pow_mul_latticeDet_eval_le L₁ L₂ hw hw0
  have hdiv := (pow_le_pow_iff_left₀ (by positivity) (by positivity) hk_pos.ne').mp hcomb
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hk_pos))] at hdiv
  linarith

/-- Mapping a tensor along subspace inclusions preserves `evalRank`. -/
theorem evalRank_mapInclIsometry
    (V₁ : Submodule ℝ E₁) (V₂ : Submodule ℝ E₂) (w' : V₁ ⊗[ℝ] V₂) :
    evalRank (TensorProduct.mapInclIsometry V₁ V₂ w') = evalRank w' := by
  let ι := TensorProduct.mapInclIsometry V₁ V₂
  have hcomm (v : V₁) : tensorEval (ι w') (v : E₁) = V₂.subtype (tensorEval w' v) := by
    refine TensorProduct.inductionOn w' (fun a b => ?_) (fun u₁ u₂ h₁ h₂ => by
      simp only [map_add, LinearMap.add_apply, h₁, h₂])
    rw [show ι (a ⊗ₜ[ℝ] b) = (a : E₁) ⊗ₜ[ℝ] (b : E₂) from rfl,
      tensorEval_tmul, tensorEval_tmul, map_smul, Submodule.coe_subtype, Submodule.coe_inner]
  have hsupp : ∃ W₁ : Submodule ℝ E₁, W₁ ≤ V₁ ∧ FiniteDimensional ℝ W₁ ∧
      ∀ u ∈ W₁ᗮ, tensorEval (ι w') u = 0 := by
    refine TensorProduct.inductionOn w' (fun a b => ?_) (fun u₁ u₂ h₁ h₂ => ?_)
    · refine ⟨ℝ ∙ (a : E₁), Submodule.span_le.mpr (Set.singleton_subset_iff.mpr a.property),
        inferInstance, fun u hu => ?_⟩
      rw [show ι (a ⊗ₜ[ℝ] b) = (a : E₁) ⊗ₜ[ℝ] (b : E₂) from rfl, tensorEval_tmul,
        hu (a : E₁) (Submodule.mem_span_singleton_self (a : E₁)), zero_smul]
    · obtain ⟨W₁, hW₁V, hW₁fd, hW₁0⟩ := h₁
      obtain ⟨W₂, hW₂V, hW₂fd, hW₂0⟩ := h₂
      refine ⟨W₁ ⊔ W₂, sup_le hW₁V hW₂V, inferInstance, fun u hu => ?_⟩
      rw [map_add, map_add, LinearMap.add_apply,
        hW₁0 u (Submodule.orthogonal_le le_sup_left hu),
        hW₂0 u (Submodule.orthogonal_le le_sup_right hu), add_zero]
  obtain ⟨W₁, hW₁V, hW₁fd, hW₁0⟩ := hsupp
  have hrg : LinearMap.range (tensorEval (ι w')) =
      (LinearMap.range (tensorEval w')).map V₂.subtype := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨z, rfl⟩
      have hsplit := Submodule.starProjection_add_starProjection_orthogonal (K := W₁) z
      let v : V₁ := ⟨W₁.starProjection z, hW₁V (Submodule.starProjection_apply_mem W₁ z)⟩
      refine ⟨tensorEval w' v, ⟨v, rfl⟩, ?_⟩
      conv_rhs => rw [← hsplit, map_add, hW₁0 _ (Submodule.starProjection_apply_mem W₁ᗮ z),
        add_zero]
      exact (hcomm v).symm
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨(v : E₁), hcomm v⟩
  rw [evalRank, evalRank, hrg, Submodule.finrank_map_subtype_eq]

/-- General rank-1 tensor lower bound: for any discrete lattices `L₁, L₂` and any nonzero
`w ∈ L₁ ⊗ L₂`, `√(evalRank w) * nd_min(L₁) * nd_min(L₂) ≤ ‖w‖`. -/
theorem norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) (hw0 : w ≠ 0) :
    √(evalRank w) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤ ‖w‖ := by
  set V₁ := Submodule.span ℝ (L₁ : Set E₁)
  set V₂ := Submodule.span ℝ (L₂ : Set E₂)
  let R₁ := restrictToSpan L₁
  let R₂ := restrictToSpan L₂
  have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
  have : IsZLattice ℝ R₁ := isZLattice_restrictToSpan L₁
  have : DiscreteTopology R₂ := discreteTopology_restrictToSpan L₂
  let ι := TensorProduct.mapInclIsometry V₁ V₂
  obtain ⟨w', hw', rfl⟩ : w ∈ (tensorLattice R₁ R₂).map (ι.toLinearMap.restrictScalars ℤ) := by
    rwa [map_tensorLattice_restrictToSpan L₁ L₂]
  have hw'0 : w' ≠ 0 := fun h => hw0 (by rw [h, map_zero])
  change √(evalRank (ι w')) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤ ‖ι w'‖
  rw [evalRank_mapInclIsometry V₁ V₂ w', ← minNormalizedDet_restrictToSpan L₁,
    ← minNormalizedDet_restrictToSpan L₂, ι.norm_map w']
  exact norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice_isZLattice R₁ R₂ hw' hw'0

/-- For arbitrary discrete nonzero lattices `L₁, L₂`, `nd_min L₁ * nd_min L₂ ≤ λ₁(L₁ ⊗ L₂)`. -/
theorem minNormalizedDet_mul_le_minimum_tensorLattice
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂] (hL₁ : L₁ ≠ ⊥) (hL₂ : L₂ ≠ ⊥) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ minimum (tensorLattice L₁ L₂) := by
  refine (le_minimum_iff (tensorLattice_ne_bot hL₁ hL₂)).mpr fun w hw hw0 => ?_
  have hrk : 1 ≤ evalRank w := by
    by_contra! h0
    exact tensorEval_ne_zero hw0 (LinearMap.range_eq_bot.mp
      (Submodule.finrank_eq_zero.mp (Nat.lt_one_iff.mp h0)))
  have h1 : (1 : ℝ) ≤ √(evalRank w : ℝ) := Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast hrk)
  calc minNormalizedDet L₁ * minNormalizedDet L₂
      ≤ √(evalRank w : ℝ) * (minNormalizedDet L₁ * minNormalizedDet L₂) :=
        le_mul_of_one_le_left
          (mul_nonneg (minNormalizedDet_nonneg L₁) (minNormalizedDet_nonneg L₂)) h1
    _ = √(evalRank w : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂ := by ring
    _ ≤ ‖w‖ := norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice L₁ L₂ hw hw0

open scoped Pointwise in
/-- Intermediate step (after [deShalitParzanchevski2012], tracked under `#16720`; not the full
general-rank tensor-product semistability theorem): `(1, m)` tensor-product equality
`nd_min(L₁ ⊗ L₂) = nd_min L₁ * nd_min L₂` when `rk L₁ = 1`. -/
theorem minNormalizedDet_tensorLattice_rank_one_left
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] (hL₁ : finrank ℤ L₁ = 1) :
    minNormalizedDet (tensorLattice L₁ L₂) = minNormalizedDet L₁ * minNormalizedDet L₂ := by
  obtain ⟨v₀, hv₀, hL₁_eq⟩ := exists_eq_span_singleton_of_finrank_eq_one hL₁
  have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hnorm_v₀ : ‖v₀‖ = minNormalizedDet L₁ := by
    rw [minNormalizedDet_eq_latticeDet_of_finrank_eq_one hL₁,
      ← normalizedDet_eq_of_finrank_eq_one hL₁, hL₁_eq, normalizedDet_span_singleton hv₀]
  let f : E₂ →ₗᵢ[ℝ] (E₁ ⊗[ℝ] E₂) :=
    { toLinearMap := TensorProduct.mk ℝ E₁ E₂ (‖v₀‖⁻¹ • v₀)
      norm_map' := fun y => by
        simp [TensorProduct.norm_tmul, norm_smul, ← mul_assoc, inv_mul_cancel₀ hv_pos.ne'] }
  have htensor : tensorLattice L₁ L₂ = ‖v₀‖ • (L₂.map (f.toLinearMap.restrictScalars ℤ)) := by
    refine le_antisymm (Submodule.span_le.mpr ?_) ?_
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hL₁_eq ▸ hx)
      refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
        ⟨f (c • y), ⟨c • y, L₂.smul_mem c hy, rfl⟩, ?_⟩
      change ‖v₀‖ • ((‖v₀‖⁻¹ • v₀) ⊗ₜ[ℝ] (c • y)) = (c • v₀) ⊗ₜ[ℝ] y
      rw [← smul_tmul', smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul,
        ← Int.cast_smul_eq_zsmul ℝ, tmul_smul, ← smul_tmul', Int.cast_smul_eq_zsmul]
    · intro _ hz
      obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hz
      change ‖v₀‖ • ((‖v₀‖⁻¹ • v₀) ⊗ₜ[ℝ] y) ∈ tensorLattice L₁ L₂
      rw [← smul_tmul', smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
      exact tmul_mem_tensorLattice (hL₁_eq ▸ Submodule.mem_span_singleton_self v₀) hy
  rw [htensor, minNormalizedDet_smul _ hv_pos.ne', abs_of_pos hv_pos,
    minNormalizedDet_map_isometry f L₂, hnorm_v₀]

/-- Intermediate step (after [deShalitParzanchevski2012], tracked under `#16720`; not the full
general-rank tensor-product semistability theorem): symmetric `(n, 1)` tensor-product equality
`nd_min(L₁ ⊗ L₂) = nd_min L₁ * nd_min L₂` when `rk L₂ = 1`. -/
theorem minNormalizedDet_tensorLattice_rank_one_right
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₂] (hL₂ : finrank ℤ L₂ = 1) :
    minNormalizedDet (tensorLattice L₁ L₂) = minNormalizedDet L₁ * minNormalizedDet L₂ := by
  let c := (TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry
  rw [← minNormalizedDet_map_isometry c (tensorLattice L₁ L₂),
    map_tensorLattice_commIsometry, minNormalizedDet_tensorLattice_rank_one_left L₂ L₁ hL₂,
    mul_comm]

end RankOneBound

/-! ### 4. Right-factor saturation transfer and filtration -/

section SaturationTransfer

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem mem_span_tensorLattice_of_mem_span {L₁ : Submodule ℤ E₁} {K₂ : Submodule ℤ E₂}
    {x : E₁} (hx : x ∈ Submodule.span ℝ (L₁ : Set E₁))
    {y : E₂} (hy : y ∈ Submodule.span ℝ (K₂ : Set E₂)) :
    x ⊗ₜ[ℝ] y ∈ Submodule.span ℝ (tensorLattice L₁ K₂ : Set (E₁ ⊗[ℝ] E₂)) := by
  let W := Submodule.span ℝ (tensorLattice L₁ K₂ : Set (E₁ ⊗[ℝ] E₂))
  refine (Submodule.span_le (p := W.comap ((TensorProduct.mk ℝ E₁ E₂).flip y))).mpr
    (fun a ha => ?_) hx
  refine (Submodule.span_le (p := W.comap (TensorProduct.mk ℝ E₁ E₂ a))).mpr
    (fun b hb => ?_) hy
  exact Submodule.subset_span (tmul_mem_tensorLattice ha hb)

/-- Orthogonal projection along `span ℝ (tensorLattice L₁ K₂)` equals `id ⊗ P_{K₂ᗮ}` whenever `L₁`
spans `E₁`. -/
theorem tensorLattice_lTensor_proj_eq (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (K₂ : Submodule ℤ E₂) :
    let W := Submodule.span ℝ (tensorLattice L₁ K₂ : Set (E₁ ⊗[ℝ] E₂))
    let P₂perp : E₂ →ₗ[ℝ] E₂ := (Submodule.span ℝ (K₂ : Set E₂))ᗮ.starProjection
    ∀ w : E₁ ⊗[ℝ] E₂, Wᗮ.starProjection w = LinearMap.lTensor E₁ P₂perp w := by
  intro W P₂perp w
  let S₂ := Submodule.span ℝ (K₂ : Set E₂)
  let P₂ : E₂ →ₗ[ℝ] E₂ := S₂.starProjection
  let π := LinearMap.lTensor E₁ P₂
  let πperp := LinearMap.lTensor E₁ P₂perp
  have hπ_mem : π w ∈ W := by
    refine TensorProduct.inductionOn w (fun x y => ?_)
      (fun a b ha hb => by rw [map_add]; exact Submodule.add_mem W ha hb)
    exact mem_span_tensorLattice_of_mem_span
      (IsZLattice.span_top (K := ℝ) (L := L₁) ▸ Submodule.mem_top)
      (Submodule.starProjection_apply_mem S₂ y)
  have hπ_orth : πperp w ∈ Wᗮ := by
    let kerMap := LinearMap.ker ((innerₗ (E₁ ⊗[ℝ] E₂)).flip (πperp w))
    have hZ : tensorLattice L₁ K₂ ≤ kerMap.restrictScalars ℤ := Submodule.span_le.mpr
      fun _ ⟨a, _, b, hb, h⟩ => by
        subst h
        change ⟪a ⊗ₜ[ℝ] b, πperp w⟫_ℝ = 0
        refine TensorProduct.inductionOn w (fun x y => ?_)
          (fun p q hp hq => by rw [map_add, inner_add_right, hp, hq, add_zero])
        rw [LinearMap.lTensor_tmul, TensorProduct.inner_tmul,
          show ⟪b, P₂perp y⟫_ℝ = 0 from
            (Submodule.starProjection_apply_mem S₂ᗮ y) b (Submodule.subset_span hb),
          mul_zero]
    exact (Submodule.mem_orthogonal W _).mpr fun u hu =>
      ((Submodule.span_le (p := kerMap)).mpr fun z hz => hZ hz) hu
  refine Submodule.eq_starProjection_of_mem_orthogonal hπ_orth ?_
  rw [Submodule.orthogonal_orthogonal]
  have hsum : P₂ + P₂perp = LinearMap.id :=
    LinearMap.ext fun y => Submodule.starProjection_add_starProjection_orthogonal (K := S₂) y
  have hadd : π w + πperp w = w := by
    rw [← LinearMap.add_apply, ← LinearMap.lTensor_add, hsum, LinearMap.lTensor_id,
      LinearMap.id_apply]
  exact eq_sub_of_add_eq hadd ▸ hπ_mem

omit [FiniteDimensional ℝ E₂] in
private noncomputable def lTensorCoord {L₁ : Submodule ℤ E₁} [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] (i : Fin (finrank ℤ L₁)) : (E₁ ⊗[ℝ] E₂) →ₗ[ℝ] E₂ :=
  (TensorProduct.lid ℝ E₂).toLinearMap.comp
    (LinearMap.rTensor E₂ (((Module.finBasis ℤ L₁).ofZLatticeBasis ℝ).coord i))

omit [FiniteDimensional ℝ E₂] in
private theorem lTensorCoord_tmul {L₁ : Submodule ℤ E₁} [DiscreteTopology L₁] [IsZLattice ℝ L₁]
    (i : Fin (finrank ℤ L₁)) (x : E₁) (y : E₂) :
    lTensorCoord (L₁ := L₁) i (x ⊗ₜ[ℝ] y) =
      ((Module.finBasis ℤ L₁).ofZLatticeBasis ℝ).coord i x • y := by
  simp [lTensorCoord, LinearMap.rTensor_tmul]

omit [FiniteDimensional ℝ E₂] in
private theorem lTensorCoord_mem_tensorLattice (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] {L₂ : Submodule ℤ E₂} {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂)
    (i : Fin (finrank ℤ L₁)) : lTensorCoord (L₁ := L₁) i w ∈ L₂ := by
  let b₁ := Module.finBasis ℤ L₁
  let B₁ := b₁.ofZLatticeBasis ℝ
  refine ((Submodule.span_le (p := L₂.comap ((lTensorCoord (L₁ := L₁) i).restrictScalars ℤ))).mpr
    ?_) hw
  rintro _ ⟨x, hx, y, hy, rfl⟩
  have hsum : x = ∑ j, (b₁.repr ⟨x, hx⟩ j : ℝ) • B₁ j := by
    simpa only [Submodule.coe_subtype, Submodule.coe_sum, Submodule.coe_smul,
      ← Int.cast_smul_eq_zsmul ℝ, B₁, Basis.ofZLatticeBasis_apply] using
      congrArg L₁.subtype (b₁.sum_repr ⟨x, hx⟩).symm
  have hxi : B₁.coord i x = (b₁.repr ⟨x, hx⟩ i : ℝ) := by
    conv_lhs => rw [hsum]
    simp [B₁.coord_apply, B₁.repr_self, Finsupp.single_apply]
  change lTensorCoord (L₁ := L₁) i (x ⊗ₜ[ℝ] y) ∈ L₂
  rw [lTensorCoord_tmul, hxi, Int.cast_smul_eq_zsmul]
  exact L₂.smul_mem _ hy

omit [FiniteDimensional ℝ E₂] in
private theorem lTensorCoord_mem_span (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] (K₂ : Submodule ℤ E₂) {w : E₁ ⊗[ℝ] E₂}
    (hw : w ∈ Submodule.span ℝ (tensorLattice L₁ K₂ : Set (E₁ ⊗[ℝ] E₂)))
    (i : Fin (finrank ℤ L₁)) :
    lTensorCoord (L₁ := L₁) i w ∈ Submodule.span ℝ (K₂ : Set E₂) := by
  refine (Submodule.span_le (p := (Submodule.span ℝ (K₂ : Set E₂)).comap
    (lTensorCoord (L₁ := L₁) i))).mpr (fun _ hz => ?_) hw
  refine ((Submodule.span_le (p := ((Submodule.span ℝ (K₂ : Set E₂)).comap
    (lTensorCoord (L₁ := L₁) i)).restrictScalars ℤ)).mpr ?_) hz
  rintro _ ⟨_, _, y, hy, rfl⟩
  change lTensorCoord (L₁ := L₁) i _ ∈ Submodule.span ℝ (K₂ : Set E₂)
  rw [lTensorCoord_tmul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hy)

/-- Saturation and quotient identification for a saturated right factor `K₂ ≤ L₂` with any
full-rank discrete left factor `L₁`. -/
theorem tensorLattice_lTensor_isSaturated (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁]
    [IsZLattice ℝ L₁] {K₂ L₂ : Submodule ℤ E₂} (hK₂ : IsSaturated K₂ L₂) :
    IsSaturated (tensorLattice L₁ K₂) (tensorLattice L₁ L₂) ∧
      quotientLattice (tensorLattice L₁ K₂) (tensorLattice L₁ L₂) =
        tensorLattice L₁ (quotientLattice K₂ L₂) := by
  let b₁ := Module.finBasis ℤ L₁
  let B₁ := b₁.ofZLatticeBasis ℝ
  refine ⟨⟨Submodule.span_le.mpr (by
      rintro _ ⟨x, hx, y, hy, rfl⟩; exact tmul_mem_tensorLattice hx (hK₂.1 hy)),
    fun w hw hwW => ?_⟩, ?_⟩
  · have hdecomp : w = ∑ i, (b₁ i : E₁) ⊗ₜ[ℝ] lTensorCoord (L₁ := L₁) i w := by
      refine TensorProduct.inductionOn w (fun x y => ?_) (fun a b ha hb => by
        simp only [map_add, TensorProduct.tmul_add, Finset.sum_add_distrib, ← ha, ← hb])
      conv_lhs => rw [← B₁.sum_repr x]
      rw [TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [TensorProduct.smul_tmul, b₁.ofZLatticeBasis_apply ℝ L₁ i, lTensorCoord_tmul,
        ← B₁.coord_apply]
    rw [hdecomp]
    exact Submodule.sum_mem _ fun i _ => tmul_mem_tensorLattice (b₁ i).property
      (hK₂.2 _ (lTensorCoord_mem_tensorLattice L₁ hw i) (lTensorCoord_mem_span L₁ K₂ hwW i))
  · let P₂perp : E₂ →ₗ[ℝ] E₂ := (Submodule.span ℝ (K₂ : Set E₂))ᗮ.starProjection
    have hmap :
        quotientLattice (tensorLattice L₁ K₂) (tensorLattice L₁ L₂) =
          (tensorLattice L₁ L₂).map ((LinearMap.lTensor E₁ P₂perp).restrictScalars ℤ) := by
      ext z
      simp only [quotientLattice, Submodule.mem_map, LinearMap.coe_restrictScalars,
        ContinuousLinearMap.coe_coe, tensorLattice_lTensor_proj_eq L₁ K₂, P₂perp]
    rw [hmap]
    change (tensorLattice L₁ L₂).map ((TensorProduct.map LinearMap.id P₂perp).restrictScalars ℤ) =
      tensorLattice L₁ (quotientLattice K₂ L₂)
    rw [map_tensorLattice_eq, show L₁.map ((LinearMap.id : E₁ →ₗ[ℝ] E₁).restrictScalars ℤ) = L₁ from
      L₁.map_id]
    rfl

/-- Right-factor saturated-filtration lower bound for `minNormalizedDet (tensorLattice L₁ L₂)`:
if `K₂ ≤ L₂` is saturated and `c` lower-bounds `minNormalizedDet` of both `L₁ ⊗ K₂` and
`L₁ ⊗ (L₂ / K₂)` (when nonzero), then `c ≤ minNormalizedDet (L₁ ⊗ L₂)`. -/
theorem le_minNormalizedDet_tensorLattice_of_isSaturated_right
    (L₁ : Submodule ℤ E₁) [DiscreteTopology L₁]
    {K₂ L₂ : Submodule ℤ E₂} [DiscreteTopology L₂] {c : ℝ}
    (hL₁0 : L₁ ≠ ⊥) (hL₂0 : L₂ ≠ ⊥) (hK₂ : IsSaturated K₂ L₂)
    (hK₂_nd : K₂ ≠ ⊥ → c ≤ minNormalizedDet (tensorLattice L₁ K₂))
    (hQ₂_nd : quotientLattice K₂ L₂ ≠ ⊥ →
      c ≤ minNormalizedDet (tensorLattice L₁ (quotientLattice K₂ L₂))) :
    c ≤ minNormalizedDet (tensorLattice L₁ L₂) := by
  let R₁ := restrictToSpan L₁
  have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
  have : IsZLattice ℝ R₁ := isZLattice_restrictToSpan L₁
  have hres (M : Submodule ℤ E₂) [DiscreteTopology M] :
      minNormalizedDet (tensorLattice R₁ M) = minNormalizedDet (tensorLattice L₁ M) := by
    have : DiscreteTopology (tensorLattice R₁ M) := discreteTopology_tensorLattice R₁ M
    rw [← minNormalizedDet_map_isometry ((Submodule.span ℝ (L₁ : Set E₁)).subtypeₗᵢ.rTensor E₂)
      (tensorLattice R₁ M), map_tensorLattice_restrictToSpan_left L₁ M]
  have : DiscreteTopology K₂ := DiscreteTopology.of_subset inferInstance hK₂.1
  have : DiscreteTopology (quotientLattice K₂ L₂) := discreteTopology_quotientLattice hK₂.1
  have : DiscreteTopology (tensorLattice R₁ L₂) := discreteTopology_tensorLattice R₁ L₂
  have hR₁0 : R₁ ≠ ⊥ := fun h => hL₁0
    (by rw [← restrictToSpan_map L₁, show restrictToSpan L₁ = ⊥ from h, Submodule.map_bot])
  obtain ⟨hsat, hquot⟩ := tensorLattice_lTensor_isSaturated R₁ hK₂
  rw [← hres L₂]
  refine le_minNormalizedDet_of_isSaturated_quotient (tensorLattice_ne_bot hR₁0 hL₂0) hsat
    (fun h1 => ?_) (fun hQ => ?_)
  · rw [hres K₂]
    exact hK₂_nd fun h => h1 (by rw [h, tensorLattice_bot_right])
  · rw [hquot, hres (quotientLattice K₂ L₂)]
    exact hQ₂_nd fun h => hQ (by rw [hquot, h, tensorLattice_bot_right])

end SaturationTransfer

end Cslib.ForMathlib.ZLattice
