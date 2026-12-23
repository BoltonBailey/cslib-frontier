/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Algebra.Module.Submodule.Pointwise
public import Mathlib.Algebra.Module.ZLattice.Covolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.BilinearForm.DualLattice
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

import CslibFrontier.Tactic.ENNRealToReal
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Inner-product dual lattice topology, algebra, and scaling laws

This module develops basic topological and algebraic properties of the inner-product dual lattice
`L* = LinearMap.BilinForm.dualSubmodule (innerₗ E) L` together with scaling laws for discreteness,
full-rank `ℤ`-lattice structure, covolumes, and explicit matrix dual bases.

## Main definitions

* `Cslib.ForMathlib.ZLattice.smulSubmoduleEquiv`: additive isomorphism `L ≃+ M` scaling a
  `ℤ`-submodule `L` by a nonzero real scalar `a` when `M = a • L`.

## Main results

* `ZLattice.innerₗ_nondegenerate`: the real inner product bilinear form is nondegenerate.
* `ZLattice.ne_bot`: a full-rank `ℤ`-lattice in a nontrivial real normed space is nonzero.
* `ZLattice.exists_one_le_mul_of_dual`: every nonzero `x ∈ L` satisfies `1 ≤ ‖w i‖ * ‖x‖` for some
  member of any spanning family `w` in `L*`.
* `ZLattice.restrictToSpan`, `ZLattice.restrictToSpanHomeomorph`,
  `ZLattice.discreteTopology_restrictToSpan`, `ZLattice.isZLattice_restrictToSpan`: restricting
  a discrete `ℤ`-submodule to its real linear span produces a full-rank discrete `ℤ`-lattice
  homeomorphic to the original submodule.
* `ZLattice.discreteTopology_dualSubmodule`: the inner-product dual of a full-rank discrete
  lattice is discrete.
* `ZLattice.isZLattice_dualSubmodule`: the inner-product dual of a full-rank discrete lattice
  spans the ambient real space.
* `ZLattice.dualSubmodule_dualSubmodule`: double-dual involution `(L*)* = L` for full-rank
  discrete lattices.
* `ZLattice.dualSubmodule_smul`: scaling `(c • L)* = c⁻¹ • L*` for `c ≠ 0`.
* `ZLattice.discreteTopology_smul` and `ZLattice.isZLattice_smul`: scaling preserves discreteness
  (for every `c : ℝ`) and full-rank `ℤ`-lattice structure (for `c ≠ 0`).
* `Cslib.ForMathlib.ZLattice.covolume_smul` and `ZLattice.covolume_dualSubmodule`: covolume scaling
  `covolume (c • L) μ = |c| ^ finrank ℝ E * covolume L μ` for any Haar measure `μ` and covolume
  inversion `covolume (L*) volume = (covolume L volume)⁻¹`.
* `ZLattice.dualSubmodule_span_matrix_orthonormalBasis` and
  `ZLattice.dualSubmodule_span_matrix_cols`: explicit dual basis `(B⁻¹)ᵀ` for lattices spanned by
  the columns of an invertible real matrix `B`.

## References

The proofs build directly on Mathlib's `LinearMap.BilinForm.dualSubmodule`,
`LinearMap.BilinForm.dualSubmodule_span_of_basis`, `MeasureTheory.Measure.addHaar_smul`, and
`ZLattice.covolume_eq_det_mul_measureReal`. No new notion of a dual lattice is introduced.
-/

public section

noncomputable section

open MeasureTheory Module
open scoped Matrix Pointwise RealInnerProductSpace

namespace ZLattice

section Basic

/-- The real inner product bilinear form is nondegenerate. -/
theorem innerₗ_nondegenerate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    (innerₗ E).Nondegenerate :=
  ⟨fun x hx ↦ inner_self_eq_zero.mp (hx x), fun x hx ↦ inner_self_eq_zero.mp (hx x)⟩

/-- A full-rank `ℤ`-lattice in a nontrivial real normed space is nonzero. -/
theorem ne_bot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] : L ≠ ⊥ := fun hbot ↦
  top_ne_bot (by rw [← IsZLattice.span_top (K := ℝ) (L := L), hbot]; simp)

/-- Any nonzero vector `x ∈ L` has nonzero integer inner product with at least one vector of a
spanning family `w` in `L*`, so `1 ≤ ‖w i‖ * ‖x‖` for some `i`. -/
theorem exists_one_le_mul_of_dual {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L : Submodule ℤ E} {w : ι → E} (hspan : Submodule.span ℝ (Set.range w) = ⊤)
    (hmem : ∀ i, w i ∈ LinearMap.BilinForm.dualSubmodule (innerₗ E) L)
    {x : E} (hx : x ∈ L) (h0 : x ≠ 0) :
    ∃ i, 1 ≤ ‖w i‖ * ‖x‖ := by
  by_contra! hshort
  have horth (i : ι) : w i ∈ (ℝ ∙ x)ᗮ := by
    obtain ⟨m, hm⟩ := Submodule.mem_one.mp (hmem i x hx)
    change (m : ℝ) = ⟪w i, x⟫ at hm
    have hlt : |(m : ℝ)| < 1 := hm ▸ (abs_real_inner_le_norm (w i) x).trans_lt (hshort i)
    have hm0 : m = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, ← hm, hm0, Int.cast_zero]
  have hself : x ∈ (ℝ ∙ x)ᗮ :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr horth) (hspan ▸ Submodule.mem_top)
  exact h0 (inner_self_eq_zero.mp (hself x (Submodule.mem_span_singleton_self x)))

/-- Restrict a `ℤ`-submodule `L` to its real linear span `Submodule.span ℝ (L : Set E)`. -/
abbrev restrictToSpan {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : Submodule ℤ E) : Submodule ℤ (Submodule.span ℝ (L : Set E)) :=
  L.comap ((Submodule.span ℝ (L : Set E)).subtype.restrictScalars ℤ)

/-- The canonical homeomorphism between `restrictToSpan L` and `L`. -/
@[expose] def restrictToSpanHomeomorph {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (L : Submodule ℤ E) : restrictToSpan L ≃ₜ L where
  toFun x := ⟨(x.val : E), x.property⟩
  invFun z := ⟨⟨(z : E), Submodule.subset_span z.property⟩, z.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Restricting a discrete `ℤ`-submodule to its real span preserves discreteness. -/
theorem discreteTopology_restrictToSpan {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] (L : Submodule ℤ E) [DiscreteTopology L] :
    DiscreteTopology (restrictToSpan L) :=
  (restrictToSpanHomeomorph L).discreteTopology_iff.mpr inferInstance

/-- Every discrete `ℤ`-submodule is a full-rank `ℤ`-lattice in its real linear span. -/
theorem isZLattice_restrictToSpan {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology (restrictToSpan L)] :
    IsZLattice ℝ (restrictToSpan L) := by
  refine ⟨Submodule.map_injective_of_injective (Submodule.span ℝ (L : Set E)).injective_subtype ?_⟩
  have himg : ((Submodule.span ℝ (L : Set E)).subtype '' (restrictToSpan L : Set _)) =
      (L : Set E) := by
    ext y
    exact ⟨fun ⟨_, hx, h⟩ ↦ h ▸ hx, fun hy ↦ ⟨⟨y, Submodule.subset_span hy⟩, hy, rfl⟩⟩
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, himg]

end Basic

section DualTopology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [FiniteDimensional ℝ E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]

/-- The inner-product dual of a full-rank discrete lattice is discrete. -/
theorem discreteTopology_dualSubmodule :
    DiscreteTopology (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) := by
  classical
  let b := Free.chooseBasis ℤ L
  rw [← b.ofZLatticeBasis_span ℝ,
    LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ E) innerₗ_nondegenerate]
  infer_instance

/-- The inner-product dual of a full-rank discrete lattice spans the ambient real space. -/
theorem isZLattice_dualSubmodule
    [DiscreteTopology (LinearMap.BilinForm.dualSubmodule (innerₗ E) L)] :
    IsZLattice ℝ (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) := by
  classical
  let b := Free.chooseBasis ℤ L
  constructor
  rw [← b.ofZLatticeBasis_span ℝ,
    LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ E) innerₗ_nondegenerate]
  exact ZSpan.span_top _

/-- The double inner-product dual of a full-rank discrete lattice recovers the original lattice. -/
theorem dualSubmodule_dualSubmodule :
    LinearMap.BilinForm.dualSubmodule (innerₗ E)
      (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) = L := by
  classical
  let b := Free.chooseBasis ℤ L
  have hsymm : LinearMap.BilinForm.IsSymm (innerₗ E) := ⟨fun x y ↦ real_inner_comm y x⟩
  rw [← b.ofZLatticeBasis_span ℝ]
  exact LinearMap.BilinForm.dualSubmodule_dualSubmodule_of_basis (innerₗ E)
    innerₗ_nondegenerate hsymm (b.ofZLatticeBasis ℝ)

end DualTopology

section Scaling

/-- Scaling a lattice by a nonzero real scalar `c` scales its dual lattice by `c⁻¹`. -/
theorem dualSubmodule_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    LinearMap.BilinForm.dualSubmodule (innerₗ E) (c • L) =
      c⁻¹ • LinearMap.BilinForm.dualSubmodule (innerₗ E) L := by
  ext w
  rw [LinearMap.BilinForm.mem_dualSubmodule, Submodule.mem_smul_pointwise_iff_exists]
  constructor
  · intro hw
    refine ⟨c • w, fun y hy ↦ ?_, by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]⟩
    simpa only [innerₗ_apply_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real] using hw (c • y) (Submodule.smul_mem_pointwise_smul y c L hy)
  · rintro ⟨u, hu, rfl⟩ x hx
    obtain ⟨y, hy, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hx
    simpa only [innerₗ_apply_apply, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, ← mul_assoc, mul_inv_cancel₀ hc, one_mul] using hu y hy

private theorem smul_eq_comap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) {c : ℝ} (hc : c ≠ 0) :
    c • L = ZLattice.comap ℝ L (LinearEquiv.smulOfNeZero ℝ E c⁻¹ (inv_ne_zero hc)).toLinearMap := by
  ext x
  simp only [Submodule.mem_smul_pointwise_iff_exists, ZLattice.comap, Submodule.mem_comap,
    LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap, LinearEquiv.smulOfNeZero_apply]
  exact ⟨fun ⟨y, hy, hcy⟩ ↦ by rwa [← hcy, inv_smul_smul₀ hc],
    fun hx ↦ ⟨c⁻¹ • x, hx, smul_inv_smul₀ hc x⟩⟩

/-- Scaling a discrete `ℤ`-submodule by any real scalar preserves discreteness. -/
theorem discreteTopology_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] (c : ℝ) :
    DiscreteTopology (c • L : Submodule ℤ E) := by
  by_cases hc : c = 0
  · rw [hc, zero_smul, Submodule.zero_eq_bot]
    infer_instance
  · rw [smul_eq_comap L hc]
    exact ZLattice.comap_discreteTopology ℝ L (continuous_const_smul c⁻¹) (LinearEquiv.injective _)

/-- Scaling a full-rank `ℤ`-lattice by a nonzero real scalar yields a full-rank `ℤ`-lattice. -/
theorem isZLattice_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] {c : ℝ} (hc : c ≠ 0)
    [DiscreteTopology (c • L : Submodule ℤ E)] :
    IsZLattice ℝ (c • L) := by
  constructor
  rw [smul_eq_comap L hc]
  exact ZLattice.comap_span_top ℝ L IsZLattice.span_top (by simp)

end Scaling

end ZLattice

namespace Cslib.ForMathlib.ZLattice

/-- Additive isomorphism `L ≃+ M` scaling a `ℤ`-submodule `L` by a nonzero real scalar `a` when
`M = a • L`. -/
@[expose] def smulSubmoduleEquiv {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L M : Submodule ℤ E) {a : ℝ} (ha : a ≠ 0) (hLM : M = a • L) : L ≃+ M where
  toFun v := ⟨a • (v : E), hLM ▸ Submodule.smul_mem_pointwise_smul (v : E) a L v.property⟩
  invFun w := ⟨a⁻¹ • (w : E), by
    have hw : (w : E) ∈ a • L := hLM ▸ w.property
    rw [Submodule.mem_smul_pointwise_iff_exists] at hw
    obtain ⟨u, hu, huw⟩ := hw
    rwa [← huw, inv_smul_smul₀ ha]⟩
  left_inv v := Subtype.ext (inv_smul_smul₀ ha (v : E))
  right_inv w := Subtype.ext (smul_inv_smul₀ ha (w : E))
  map_add' _ _ := Subtype.ext (smul_add a _ _)

open _root_.ZLattice in
/-- Scaling a full-rank discrete lattice by a nonzero real scalar `c` scales its covolume under
any additive Haar measure `μ` by `|c| ^ finrank ℝ E`. -/
theorem covolume_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
    {c : ℝ} (hc : c ≠ 0) (μ : Measure E := by volume_tac) [Measure.IsAddHaarMeasure μ] :
    covolume (c • L) μ = |c| ^ finrank ℝ E * covolume L μ := by
  have : DiscreteTopology (c • L : Submodule ℤ E) := discreteTopology_smul L c
  have : IsZLattice ℝ (c • L) := isZLattice_smul L hc
  let b := Free.chooseBasis ℤ L
  let φ : E ≃ₗ[ℝ] E := LinearEquiv.smulOfNeZero ℝ E c hc
  let b' : Basis _ ℤ ↥(c • L) :=
    (b.ofZLatticeComap ℝ L (LinearEquiv.smulOfNeZero ℝ E c⁻¹ (inv_ne_zero hc))).map
      (LinearEquiv.ofEq _ _ (smul_eq_comap L hc).symm)
  have hb' : b'.ofZLatticeBasis ℝ = (b.ofZLatticeBasis ℝ).map φ := by
    ext i
    simp [b', φ, Basis.ofZLatticeBasis_apply, Units.smul_def]
  have himg : φ '' ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ) =
      c • ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ) := by
    ext x
    simp [φ, Set.mem_smul_set]
  rw [covolume_eq_measure_fundamentalDomain (c • L) μ (isAddFundamentalDomain b' μ),
    covolume_eq_measure_fundamentalDomain L μ (isAddFundamentalDomain b μ),
    hb', ← ZSpan.map_fundamentalDomain, himg, measureReal_def, measureReal_def,
    Measure.addHaar_smul, abs_pow]
  ennreal_to_real

end Cslib.ForMathlib.ZLattice

namespace ZLattice

section Scaling

/-- The covolume of the inner-product dual lattice is the reciprocal of the covolume of `L`. -/
theorem covolume_dualSubmodule {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    covolume (LinearMap.BilinForm.dualSubmodule (innerₗ E) L) volume =
      (covolume L volume)⁻¹ := by
  classical
  let D := LinearMap.BilinForm.dualSubmodule (innerₗ E) L
  have : DiscreteTopology D := discreteTopology_dualSubmodule L
  have : IsZLattice ℝ D := isZLattice_dualSubmodule L
  let b := Free.chooseBasis ℤ L
  let bR := b.ofZLatticeBasis ℝ
  let bD := LinearMap.BilinForm.dualBasis (innerₗ E) innerₗ_nondegenerate bR
  have hD : D = Submodule.span ℤ (Set.range bD) :=
    (congrArg (LinearMap.BilinForm.dualSubmodule (innerₗ E)) (b.ofZLatticeBasis_span ℝ).symm).trans
      (LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ E) innerₗ_nondegenerate bR)
  let bDZ : Basis (Free.ChooseBasisIndex ℤ L) ℤ D :=
    (bD.restrictScalars ℤ).map (LinearEquiv.ofEq _ _ hD.symm)
  let idx : Fin (finrank ℝ E) ≃ Free.ChooseBasisIndex ℤ L :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin, finrank_eq_card_basis bR])
  let e : OrthonormalBasis (Free.ChooseBasisIndex ℤ L) ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex idx
  have hv : volume.real (ZSpan.fundamentalDomain e.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped e.toBasis volume),
      measureReal_def, OrthonormalBasis.coe_toBasis, e.volume_parallelepiped, ENNReal.toReal_one]
  have hL : covolume L volume = |e.toBasis.det bR| := by
    rw [covolume_eq_det_mul_measureReal L volume b e.toBasis, hv, mul_one]
    exact congrArg (fun f ↦ |e.toBasis.det f|) (funext fun i ↦ (b.ofZLatticeBasis_apply ℝ L i).symm)
  have hD_cov : covolume D volume = |e.toBasis.det bD| := by
    rw [covolume_eq_det_mul_measureReal D volume bDZ e.toBasis, hv, mul_one]
    exact congrArg (fun f ↦ |e.toBasis.det f|) (funext fun i ↦ by simp [bDZ])
  have hprod : (e.toBasis.toMatrix bD)ᵀ * e.toBasis.toMatrix bR = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : ∑ k, (e.toBasis.toMatrix bD)ᵀ i k * e.toBasis.toMatrix bR k j = ⟪bD i, bR j⟫ := by
      rw [← e.repr.inner_map_map, PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by
        simp only [Matrix.transpose_apply, Basis.toMatrix_apply,
          OrthonormalBasis.coe_toBasis_repr_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hinner, ← innerₗ_apply_apply,
      LinearMap.BilinForm.apply_dualBasis_left innerₗ_nondegenerate bR i j]
    simp only [eq_comm]
  rw [hD_cov, hL]
  exact eq_inv_of_mul_eq_one_left <| by
    rw [← abs_mul, Basis.det_apply, Basis.det_apply, ← Matrix.det_transpose, ← Matrix.det_mul,
      hprod, Matrix.det_one, abs_one]

end Scaling

section MatrixDual

private theorem inner_sum_smul_orthonormalBasis {E ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Fintype ι] (e : OrthonormalBasis ι ℝ E) (a b : ι → ℝ) :
    ⟪∑ i, a i • e i, ∑ j, b j • e j⟫ = ∑ i, a i * b i := by
  have h (f : ι → ℝ) : ∑ i, f i • e i = e.repr.symm (WithLp.toLp 2 f) :=
    e.sum_repr_symm (WithLp.toLp 2 f)
  rw [h a, h b, e.repr.symm.inner_map_map, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- In any orthonormal basis `e`, the inner-product dual of the `ℤ`-span of the columns of an
invertible real matrix `B` is the `ℤ`-span of the columns of `(B⁻¹)ᵀ`. -/
theorem dualSubmodule_span_matrix_orthonormalBasis
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : OrthonormalBasis ι ℝ E) {B : Matrix ι ι ℝ} (hB : B.det ≠ 0) :
    LinearMap.BilinForm.dualSubmodule (innerₗ E)
      (Submodule.span ℤ (Set.range fun j : ι ↦ ∑ i : ι, B i j • e i)) =
    Submodule.span ℤ (Set.range fun j : ι ↦ ∑ i : ι, (B⁻¹)ᵀ i j • e i) := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  let eB : E ≃ₗ[ℝ] E := LinearEquiv.ofLinearMap (Matrix.toLin e.toBasis e.toBasis B)
    (Matrix.toLin e.toBasis e.toBasis B⁻¹)
    (by rw [← Matrix.toLin_mul, Matrix.mul_nonsing_inv B hu, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul, Matrix.nonsing_inv_mul B hu, Matrix.toLin_one])
  let b : Basis ι ℝ E := e.toBasis.map eB
  have hb_apply (j : ι) : b j = ∑ i : ι, B i j • e i := by
    simp [b, eB, Matrix.toLin_apply, Matrix.mulVec, dotProduct]
  have hdual : (LinearMap.BilinForm.dualBasis (innerₗ E) innerₗ_nondegenerate b : ι → E) =
      fun j ↦ ∑ i : ι, (B⁻¹)ᵀ i j • e i := by
    rw [LinearMap.BilinForm.dualBasis_eq_iff]
    intro i j
    rw [innerₗ_apply_apply, hb_apply, inner_sum_smul_orthonormalBasis]
    change (B⁻¹ * B) i j = _
    rw [Matrix.nonsing_inv_mul B hu, Matrix.one_apply]
    simp only [eq_comm]
  rw [show (Set.range fun j : ι ↦ ∑ i : ι, B i j • e i) = Set.range b by
      ext x
      simp only [Set.mem_range, hb_apply],
    LinearMap.BilinForm.dualSubmodule_span_of_basis (innerₗ E) innerₗ_nondegenerate b, hdual]

/-- In `EuclideanSpace ℝ ι`, the inner-product dual of the lattice spanned by the columns of
an invertible real matrix `B` is spanned by the columns of `(B⁻¹)ᵀ`. -/
theorem dualSubmodule_span_matrix_cols
    {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ} (hB : B.det ≠ 0) :
    LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ ι))
      (Submodule.span ℤ (Set.range fun j : ι ↦ WithLp.toLp 2 (fun i ↦ B i j))) =
    Submodule.span ℤ (Set.range fun j : ι ↦ WithLp.toLp 2 (fun i ↦ (B⁻¹)ᵀ i j)) := by
  let e := EuclideanSpace.basisFun ι ℝ
  have hcol (M : Matrix ι ι ℝ) (j : ι) :
      WithLp.toLp 2 (fun i ↦ M i j) = ∑ i : ι, M i j • e i := by
    ext i
    simp [e, EuclideanSpace.basisFun_apply, Pi.single_apply]
  simpa only [hcol] using dualSubmodule_span_matrix_orthonormalBasis e hB

end MatrixDual

end ZLattice
