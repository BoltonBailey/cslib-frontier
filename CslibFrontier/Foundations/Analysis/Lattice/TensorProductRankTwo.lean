/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Analysis.Lattice.TensorProduct

import CslibFrontier.Foundations.Analysis.Lattice.SublatticeDet

/-!
# Rank-2 tensor-product sublattice and factor slope bounds

This module continues `CslibFrontier.Foundations.Analysis.Lattice.TensorProduct` with
rank-2 sublattice bounds inside arbitrary tensor products and rank-2 factor tensor-product
bounds:

1. **General rank-2 sublattice bound:** every rank-2 sublattice `U ≤ L₁ ⊗ L₂` satisfies
   `nd_min L₁ · nd_min L₂ ≤ nd U` (`Cslib.ForMathlib.ZLattice.normalizedDet_ge_of_finrank_eq_two`),
   established as an intermediate step after [deShalitParzanchevski2012] toward [Bost1994],
   [Bost2001], [Andre2011], and [GaudronRemond2013] (tracked under `#16720`).
2. **Rank-2 factor bounds:** for any discrete rank-2 lattice `L₁` and nonzero discrete lattice `L₂`,
   `nd_min(L₁ ⊗ L₂) = nd_min L₁ · nd_min L₂` whenever `λ₁(L₁) ≤ nd L₁` or `nd_min L₁ < nd L₁`
   (`Cslib.ForMathlib.ZLattice.minNormalizedDet_tensorLattice_rank_two_of_minimum_le`,
   `Cslib.ForMathlib.ZLattice.minNormalizedDet_tensorLattice_rank_two_of_lt`), and unconditionally
   `(3 / 4) ^ (1 / 4) · nd_min L₁ · nd_min L₂ ≤ nd_min(L₁ ⊗ L₂)`
   (`Cslib.ForMathlib.ZLattice.minNormalizedDet_tensorLattice_rank_two_bound`), after
   [GaudronRemond2013] (supporting steps toward [Bost2001], [Andre2011], tracked under `#16720`).

## Main results

* `Cslib.ForMathlib.ZLattice.pure_tensor_of_evalRank_eq_one`: characterization of evaluation-rank-1
  lattice tensors as pure tensors `v₀ ⊗ₜ[ℝ] u₀`.
* `Cslib.ForMathlib.ZLattice.normalizedDet_ge_of_finrank_eq_two`: rank-2 sublattice lower bound
  inside `tensorLattice L₁ L₂`.
* `Cslib.ForMathlib.ZLattice.mem_tensorLattice_pair_span`: decomposition of elements of
  `tensorLattice R₁ R₂` over a pair of generators of `R₁`.
* `Cslib.ForMathlib.ZLattice.minNormalizedDet_tensorLattice_rank_two_of_minimum_le`,
  `minNormalizedDet_tensorLattice_rank_two_of_lt`, and
  `minNormalizedDet_tensorLattice_rank_two_bound`: rank-2 factor tensor-product slope bounds.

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
open scoped Matrix RealInnerProductSpace TensorProduct

open ZLattice

namespace Cslib.ForMathlib.ZLattice

/-! ### 1. Rank-2 sublattice bound in tensor products -/

section GaussAndRankTwo

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

private theorem pure_tensor_of_evalRank_eq_one_isZLattice
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) (hrk : evalRank w = 1) :
    ∃ v₀ ∈ L₁, ∃ u₀ ∈ L₂, v₀ ≠ 0 ∧ u₀ ≠ 0 ∧ w = v₀ ⊗ₜ[ℝ] u₀ := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    rw [evalRank, map_zero, LinearMap.range_zero, finrank_bot] at hrk
    omega
  set D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
  set T := tensorEval w
  set I := D₁.map (T.restrictScalars ℤ)
  obtain ⟨_, _, _, _, _, hrkI, hrg_I⟩ := tensorEval_rank_decomposition L₁ L₂ hw hw0
  have hI_le : I ≤ L₂ := fun _ ⟨z, hz, hzw⟩ => hzw ▸ tensorEval_mem_of_mem_dual L₁ L₂ hw hz
  have : DiscreteTopology I := DiscreteTopology.of_subset inferInstance hI_le
  obtain ⟨u₀, hu₀0, hI_eq⟩ := exists_eq_span_singleton_of_finrank_eq_one (hrkI.trans hrk)
  have hrg_T : LinearMap.range T = ℝ ∙ u₀ := by
    rw [hrg_I, hI_eq]; exact Submodule.span_span_of_tower ℤ ℝ {u₀}
  let f : E₁ →ₗ[ℝ] ℝ := (‖u₀‖ ^ 2)⁻¹ • (innerₗ E₂ u₀).comp T
  have hTf (x : E₁) : T x = f x • u₀ := by
    have hTx : T x ∈ ℝ ∙ u₀ := by rw [← hrg_T]; exact ⟨x, rfl⟩
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hTx
    have hfr : f x = r := by
      dsimp [f]
      rw [← hr, real_inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [(norm_pos_iff.mpr hu₀0).ne']
    rw [hfr, hr]
  let v₀ := (InnerProductSpace.toDual ℝ E₁).symm f.toContinuousLinearMap
  have hv₀_inner (x : E₁) : ⟪v₀, x⟫_ℝ = f x := InnerProductSpace.toDual_symm_apply
  have hv₀_mem : v₀ ∈ L₁ := by
    rw [← dualSubmodule_dualSubmodule L₁]
    intro z hz
    have hTz : T z ∈ I := ⟨z, hz, rfl⟩
    rw [show I = Submodule.span ℤ {u₀} from hI_eq, Submodule.mem_span_singleton] at hTz
    obtain ⟨m, hm⟩ := hTz
    have hfm : f z = (m : ℝ) := smul_left_injective ℝ hu₀0
      (by change f z • u₀ = (m : ℝ) • u₀; rw [← hTf z, ← hm, Int.cast_smul_eq_zsmul])
    exact Submodule.mem_one.mpr ⟨m, by change (m : ℝ) = ⟪v₀, z⟫_ℝ; rw [hv₀_inner, hfm]⟩
  have hw_eq : w = v₀ ⊗ₜ[ℝ] u₀ := by
    by_contra hne
    refine tensorEval_ne_zero (sub_ne_zero.mpr hne) (LinearMap.ext fun x => ?_)
    simp [T, hv₀_inner x, ← hTf x]
  have hu₀_mem : u₀ ∈ I := by
    dsimp only [I]; rw [hI_eq]; exact Submodule.mem_span_singleton_self u₀
  exact ⟨v₀, hv₀_mem, u₀, hI_le hu₀_mem,
    fun h => hw0 (by rw [hw_eq, h, zero_tmul]), hu₀0, hw_eq⟩

/-- For arbitrary discrete lattices `L₁, L₂`, a lattice tensor `w ∈ tensorLattice L₁ L₂` of
evaluation rank `1` is a pure tensor `v₀ ⊗ₜ[ℝ] u₀` with `v₀ ∈ L₁`, `u₀ ∈ L₂`, `v₀ ≠ 0`, and
`u₀ ≠ 0`. -/
theorem pure_tensor_of_evalRank_eq_one
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice L₁ L₂) (hrk : evalRank w = 1) :
    ∃ v₀ ∈ L₁, ∃ u₀ ∈ L₂, v₀ ≠ 0 ∧ u₀ ≠ 0 ∧ w = v₀ ⊗ₜ[ℝ] u₀ := by
  let R₁ := restrictToSpan L₁
  let R₂ := restrictToSpan L₂
  have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
  have : IsZLattice ℝ R₁ := isZLattice_restrictToSpan L₁
  have : DiscreteTopology R₂ := discreteTopology_restrictToSpan L₂
  let ι := TensorProduct.mapInclIsometry (Submodule.span ℝ (L₁ : Set E₁))
    (Submodule.span ℝ (L₂ : Set E₂))
  obtain ⟨w', hw', rfl⟩ : w ∈ (tensorLattice R₁ R₂).map (ι.toLinearMap.restrictScalars ℤ) := by
    rwa [map_tensorLattice_restrictToSpan L₁ L₂]
  have hrk' : evalRank w' = 1 := (evalRank_mapInclIsometry _ _ w').symm.trans hrk
  obtain ⟨v₀, hv₀, u₀, hu₀, hv₀0, hu₀0, hw'⟩ :=
    pure_tensor_of_evalRank_eq_one_isZLattice R₁ R₂ hw' hrk'
  exact ⟨v₀, hv₀, u₀, hu₀, fun h => hv₀0 (Subtype.ext h), fun h => hu₀0 (Subtype.ext h),
    by rw [hw']; rfl⟩

private theorem rank_two_sublattice_pure_step
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂]
    {v₀ : E₁} (hv₀_mem : v₀ ∈ L₁) (hv₀0 : v₀ ≠ 0)
    {u₀ : E₂} (hu₀_mem : u₀ ∈ L₂) (hu₀0 : u₀ ≠ 0)
    {w₂ : E₁ ⊗[ℝ] E₂} (hw₂ : w₂ ∈ tensorLattice L₁ L₂) :
    let P₂perp : E₂ →ₗ[ℝ] E₂ := (ℝ ∙ u₀)ᗮ.starProjection
    let R₂ := LinearMap.lTensor E₁ P₂perp w₂
    R₂ ≠ 0 → minNormalizedDet L₁ ^ 2 * minNormalizedDet L₂ ^ 2 ≤ ‖v₀‖ * ‖u₀‖ * ‖R₂‖ := by
  intro P₂perp R₂ hR₂0
  set K₂ := L₂ ⊓ (ℝ ∙ u₀).restrictScalars ℤ
  set Q₂ := quotientLattice K₂ L₂
  have : DiscreteTopology K₂ := DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology Q₂ := discreteTopology_quotientLattice inf_le_left
  have hspanK₂ : Submodule.span ℝ (K₂ : Set E₂) = ℝ ∙ u₀ :=
    span_inf_span_singleton_eq ⟨1, one_ne_zero, by simpa using hu₀_mem⟩
  have hR₂_mem : R₂ ∈ tensorLattice L₁ Q₂ := by
    have hmap := map_tensorLattice_eq (LinearMap.id : E₁ →ₗ[ℝ] E₁) P₂perp L₁ L₂
    have hP₂ : L₂.map (P₂perp.restrictScalars ℤ) = Q₂ := by
      change L₂.map (P₂perp.restrictScalars ℤ) = L₂.map
        (((Submodule.span ℝ (K₂ : Set E₂))ᗮ.starProjection : E₂ →ₗ[ℝ] E₂).restrictScalars ℤ)
      rw [hspanK₂]
    rw [show L₁.map ((LinearMap.id : E₁ →ₗ[ℝ] E₁).restrictScalars ℤ) = L₁ from L₁.map_id,
      hP₂] at hmap
    exact hmap ▸ Submodule.mem_map_of_mem hw₂
  set D₁ := LinearMap.BilinForm.dualSubmodule (innerₗ E₁) L₁
  set I_R := D₁.map ((tensorEval R₂).restrictScalars ℤ)
  obtain ⟨_, _, _, hs_pos, _, hrkI, _⟩ := tensorEval_rank_decomposition L₁ Q₂ hR₂_mem hR₂0
  set s := evalRank R₂
  have hI_le : I_R ≤ Q₂ := fun _ ⟨z, hz, hzw⟩ => hzw ▸ tensorEval_mem_of_mem_dual L₁ Q₂ hR₂_mem hz
  have hK₂_rk : finrank ℤ K₂ = 1 := finrank_inf_singleton_eq_one L₂ hu₀_mem hu₀0
  have hK₂0 : K₂ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hK₂_rk; omega
  have hdetK₂ : latticeDet K₂ ≤ ‖u₀‖ :=
    (minNormalizedDet_eq_latticeDet_of_finrank_eq_one hK₂_rk).symm.trans_le
      ((minNormalizedDet_le_minimum hK₂0).trans
        (minimum_le_norm ⟨hu₀_mem, Submodule.mem_span_singleton_self u₀⟩ hu₀0))
  obtain ⟨M₂, hM₂_le, _, _, hrkM₂, hdetM₂⟩ := exists_lift_of_le_quotient inf_le_left hI_le
  have : DiscreteTopology M₂ := DiscreteTopology.of_subset inferInstance hM₂_le
  have hM₂_rk : finrank ℤ M₂ = 1 + s := hrkM₂.trans (congrArg₂ (· + ·) hK₂_rk hrkI)
  have hM₂_ne : M₂ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hM₂_rk; omega
  set c₁ := minNormalizedDet L₁
  set c₂ := minNormalizedDet L₂
  have hc1 : 0 ≤ c₁ := minNormalizedDet_nonneg L₁
  have hc2 : 0 ≤ c₂ := minNormalizedDet_nonneg L₂
  have hstep_R : c₁ ^ s * latticeDet I_R ≤ ‖R₂‖ ^ s :=
    (minNormalizedDet_pow_mul_latticeDet_eval_le L₁ Q₂ hR₂_mem hR₂0).trans <| by
      have : ‖R₂‖ / √(s : ℝ) ≤ ‖R₂‖ :=
        div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast hs_pos))
      gcongr
  have hM₂_pow : c₂ ^ (1 + s) ≤ ‖u₀‖ * latticeDet I_R := by
    have h1 : c₂ ^ (1 + s) ≤ latticeDet K₂ * latticeDet I_R :=
      (hM₂_rk ▸ pow_finrank_le_latticeDet hM₂_ne hc2
        (minNormalizedDet_le_normalizedDet hM₂_le hM₂_ne)).trans_eq hdetM₂
    have := latticeDet_nonneg I_R
    exact h1.trans (by gcongr)
  have hv_ge : c₁ ≤ ‖v₀‖ := (minNormalizedDet_le_minimum fun h => hv₀0
    ((Submodule.mem_bot ℤ).mp (h ▸ hv₀_mem))).trans (minimum_le_norm hv₀_mem hv₀0)
  have hu_ge : c₂ ≤ ‖u₀‖ := (minNormalizedDet_le_minimum fun h => hu₀0
    ((Submodule.mem_bot ℤ).mp (h ▸ hu₀_mem))).trans (minimum_le_norm hu₀_mem hu₀0)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hs_pos.ne'
  have h3 : c₁ ^ s * c₂ ^ (1 + s) ≤ ‖u₀‖ * ‖R₂‖ ^ s := by
    calc c₁ ^ s * c₂ ^ (1 + s) ≤ c₁ ^ s * (‖u₀‖ * latticeDet I_R) := by gcongr
      _ = ‖u₀‖ * (c₁ ^ s * latticeDet I_R) := by ring
      _ ≤ ‖u₀‖ * ‖R₂‖ ^ s := by gcongr
  have hmul : c₁ ^ s * c₂ ^ k * (c₁ ^ s * c₂ ^ (1 + s)) ≤
      ‖v₀‖ ^ s * ‖u₀‖ ^ k * (‖u₀‖ * ‖R₂‖ ^ s) := by gcongr
  have hpow_tot : (c₁ ^ 2 * c₂ ^ 2) ^ s ≤ (‖v₀‖ * ‖u₀‖ * ‖R₂‖) ^ s := by
    rw [hk, Nat.succ_eq_add_one] at hmul ⊢
    convert hmul using 1 <;> ring
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) hs_pos.ne').mp hpow_tot

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem norm_lTensor_starProjection_gramSchmidt_le {v₀ : E₁} {u₀ : E₂}
    (w₁ w₂ : E₁ ⊗[ℝ] E₂) (hw₁_eq : w₁ = v₀ ⊗ₜ[ℝ] u₀) :
    ‖LinearMap.lTensor E₁ ((ℝ ∙ u₀)ᗮ.starProjection : E₂ →ₗ[ℝ] E₂) w₂‖ ≤
      ‖w₂ - (ℝ ∙ w₁).starProjection w₂‖ := by
  let P₂perp : E₂ →ₗ[ℝ] E₂ := (ℝ ∙ u₀)ᗮ.starProjection
  have hkill : LinearMap.lTensor E₁ P₂perp ((ℝ ∙ w₁).starProjection w₂) = 0 := by
    have hPu : P₂perp u₀ = 0 :=
      Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.mem_span_singleton_self u₀)
    rw [Submodule.starProjection_singleton, map_smul, hw₁_eq, LinearMap.lTensor_tmul, hPu,
      tmul_zero, smul_zero]
  rw [← sub_zero (LinearMap.lTensor E₁ P₂perp w₂), ← hkill, ← map_sub]
  calc ‖LinearMap.lTensor E₁ P₂perp (w₂ - (ℝ ∙ w₁).starProjection w₂)‖
      = ‖((ℝ ∙ u₀)ᗮ.starProjection.lTensor E₁) (w₂ - (ℝ ∙ w₁).starProjection w₂)‖ := by
        rw [← ContinuousLinearMap.toLinearMap_lTensor]; rfl
    _ ≤ ‖(ℝ ∙ u₀)ᗮ.starProjection.lTensor E₁‖ * ‖w₂ - (ℝ ∙ w₁).starProjection w₂‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖w₂ - (ℝ ∙ w₁).starProjection w₂‖ := mul_le_mul_of_nonneg_right
        ((ContinuousLinearMap.norm_lTensor_le E₁ ((ℝ ∙ u₀)ᗮ.starProjection)).trans
          (Submodule.starProjection_norm_le _))
        (norm_nonneg _)
    _ = ‖w₂ - (ℝ ∙ w₁).starProjection w₂‖ := one_mul _

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
private theorem pure_tensor_projection_ne_zero_or_comm {v₀ : E₁} {u₀ : E₂}
    {w₁ w₂ : E₁ ⊗[ℝ] E₂} (hw₁_eq : w₁ = v₀ ⊗ₜ[ℝ] u₀)
    (hli : LinearIndependent ℝ ![w₁, w₂]) :
    LinearMap.lTensor E₁ ((ℝ ∙ u₀)ᗮ.starProjection : E₂ →ₗ[ℝ] E₂) w₂ ≠ 0 ∨
      LinearMap.lTensor E₂ ((ℝ ∙ v₀)ᗮ.starProjection : E₁ →ₗ[ℝ] E₁)
        ((TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry w₂) ≠ 0 := by
  have hu₀0 : u₀ ≠ 0 := fun h => hli.ne_zero 0 (by simp [hw₁_eq, h])
  by_contra! hboth
  rcases hboth with ⟨hR₂0, hR₁0⟩
  have htmul : ∃ z : E₁, LinearMap.lTensor E₁ ((ℝ ∙ u₀).starProjection : E₂ →ₗ[ℝ] E₂) w₂ =
      z ⊗ₜ[ℝ] u₀ := by
    refine TensorProduct.inductionOn w₂ (fun x y => ?_)
      (fun _ _ ⟨z₁, h₁⟩ ⟨z₂, h₂⟩ => ⟨z₁ + z₂, by rw [map_add, h₁, h₂, add_tmul]⟩)
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp
      (Submodule.starProjection_apply_mem (ℝ ∙ u₀) y)
    exact ⟨r • x, by
      simp only [LinearMap.lTensor_tmul, ContinuousLinearMap.coe_coe, ← hr, smul_tmul]⟩
  obtain ⟨z₂, hz₂⟩ := htmul
  have hw₂_eq : w₂ = z₂ ⊗ₜ[ℝ] u₀ := by
    have hsum : ((ℝ ∙ u₀).starProjection : E₂ →ₗ[ℝ] E₂) +
        ((ℝ ∙ u₀)ᗮ.starProjection : E₂ →ₗ[ℝ] E₂) = LinearMap.id :=
      LinearMap.ext fun y => Submodule.starProjection_add_starProjection_orthogonal y
    have hadd : LinearMap.lTensor E₁ ((ℝ ∙ u₀).starProjection : E₂ →ₗ[ℝ] E₂) w₂ +
        LinearMap.lTensor E₁ ((ℝ ∙ u₀)ᗮ.starProjection : E₂ →ₗ[ℝ] E₂) w₂ = w₂ := by
      rw [← LinearMap.add_apply, ← LinearMap.lTensor_add, hsum, LinearMap.lTensor_id,
        LinearMap.id_apply]
    rwa [hR₂0, add_zero, hz₂, eq_comm] at hadd
  let P₁perp : E₁ →ₗ[ℝ] E₁ := (ℝ ∙ v₀)ᗮ.starProjection
  have hR₁_eq : LinearMap.lTensor E₂ P₁perp
      ((TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry w₂) = u₀ ⊗ₜ[ℝ] (P₁perp z₂) := by
    rw [hw₂_eq, LinearIsometryEquiv.coe_toLinearIsometry, TensorProduct.commIsometry_apply,
      TensorProduct.comm_tmul, LinearMap.lTensor_tmul]
  have hnorm0 : ‖u₀‖ * ‖P₁perp z₂‖ = 0 := by
    rw [← norm_tmul (𝕜 := ℝ) u₀ (P₁perp z₂), ← hR₁_eq, hR₁0, norm_zero]
  have hP₁z : P₁perp z₂ = 0 :=
    norm_eq_zero.mp ((mul_eq_zero.mp hnorm0).resolve_left (norm_ne_zero_iff.mpr hu₀0))
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp (by
    rw [← Submodule.orthogonal_orthogonal (ℝ ∙ v₀), ← Submodule.starProjection_apply_eq_zero_iff]
    exact hP₁z)
  have hzero : α • ![w₁, w₂] 0 + (-1 : ℝ) • ![w₁, w₂] 1 = 0 := by
    change α • w₁ + (-1 : ℝ) • w₂ = 0; rw [hw₂_eq, hw₁_eq, TensorProduct.smul_tmul']; module
  have := Fintype.linearIndependent_iff.mp hli ![α, -1] (by simpa [Fin.sum_univ_two] using hzero) 1
  norm_num at this

omit [FiniteDimensional ℝ E₁] in
private theorem latticeDet_finrank_two_eq {U : Submodule ℤ E₁} (b : Basis (Fin 2) ℤ U) :
    latticeDet U = ‖(b 0 : E₁)‖ * ‖(b 1 : E₁) - (ℝ ∙ (b 0 : E₁)).starProjection (b 1 : E₁)‖ := by
  have hg0 : gramSchmidt ℝ (fun i => (b i : E₁)) 0 = (b 0 : E₁) := by
    rw [gramSchmidt_def ℝ _ 0, show Finset.Iio (0 : Fin 2) = ∅ from rfl, Finset.sum_empty, sub_zero]
  have hg1 : gramSchmidt ℝ (fun i => (b i : E₁)) 1 =
      (b 1 : E₁) - (ℝ ∙ (b 0 : E₁)).starProjection (b 1 : E₁) := by
    rw [gramSchmidt_def ℝ _ 1, show Finset.Iio (1 : Fin 2) = {0} from rfl,
      Finset.sum_singleton, hg0]
  have hdet := latticeDet_eq_prod_norm_gramSchmidt b
  rwa [Fin.prod_univ_two, hg0, hg1] at hdet

private theorem normalizedDet_ge_of_finrank_eq_two_isZLattice
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [IsZLattice ℝ L₁] [DiscreteTopology L₂] [IsZLattice ℝ L₂]
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hU_le : U ≤ tensorLattice L₁ L₂)
    (hU_rk : finrank ℤ U = 2) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet U := by
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  have : DiscreteTopology U := DiscreteTopology.of_subset inferInstance hU_le
  obtain ⟨b, hb0, _, _⟩ := exists_reduced_basis_of_finrank_eq_two hU_rk
  let w₁ : E₁ ⊗[ℝ] E₂ := b 0
  let w₂ : E₁ ⊗[ℝ] E₂ := b 1
  have hw₁_mem : w₁ ∈ tensorLattice L₁ L₂ := hU_le (b 0).property
  have hw₂_mem : w₂ ∈ tensorLattice L₁ L₂ := hU_le (b 1).property
  have hw₁0 : w₁ ≠ 0 := fun h => b.ne_zero 0 (Subtype.ext h)
  have hc_nonneg : 0 ≤ minNormalizedDet L₁ * minNormalizedDet L₂ :=
    mul_nonneg (minNormalizedDet_nonneg L₁) (minNormalizedDet_nonneg L₂)
  have hndU_sq : latticeDet U = normalizedDet U ^ 2 :=
    (normalizedDet_pow_finrank (by omega : 0 < finrank ℤ U)).symm.trans (by rw [hU_rk])
  rw [← sq_le_sq₀ hc_nonneg (normalizedDet_nonneg U), mul_pow, ← hndU_sq]
  have hrk_pos : 1 ≤ evalRank w₁ := Nat.pos_of_ne_zero fun h0 => tensorEval_ne_zero hw₁0
    (LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h0))
  rcases eq_or_lt_of_le hrk_pos with hr1 | hr2
  · obtain ⟨v₀, hv₀_mem, u₀, hu₀_mem, hv₀0, hu₀0, hw₁_eq⟩ :=
      pure_tensor_of_evalRank_eq_one L₁ L₂ hw₁_mem hr1.symm
    have hdetU : latticeDet U = ‖w₁‖ * ‖w₂ - (ℝ ∙ w₁).starProjection w₂‖ :=
      latticeDet_finrank_two_eq b
    have hli : LinearIndependent ℝ ![w₁, w₂] :=
      (show ![w₁, w₂] = fun i => (b i : E₁ ⊗[ℝ] E₂) from funext fun | 0 => rfl | 1 => rfl) ▸
        linearIndependent_coe_of_discrete b
    rcases pure_tensor_projection_ne_zero_or_comm hw₁_eq hli with hR₂0 | hR₁0
    · have h1 := (rank_two_sublattice_pure_step L₁ L₂ hv₀_mem hv₀0 hu₀_mem hu₀0 hw₂_mem hR₂0).trans
        (mul_le_mul_of_nonneg_left (norm_lTensor_starProjection_gramSchmidt_le w₁ w₂ hw₁_eq)
          (mul_nonneg (norm_nonneg v₀) (norm_nonneg u₀)))
      rwa [← norm_tmul (𝕜 := ℝ) v₀ u₀, ← hw₁_eq, ← hdetU] at h1
    · let c := (TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry
      have hc_mem : c w₂ ∈ tensorLattice L₂ L₁ :=
        map_tensorLattice_commIsometry L₁ L₂ ▸ ⟨w₂, hw₂_mem, rfl⟩
      have hgram : ‖c w₂ - (ℝ ∙ c w₁).starProjection (c w₂)‖ =
          ‖w₂ - (ℝ ∙ w₁).starProjection w₂‖ := by
        rw [Submodule.starProjection_singleton, Submodule.starProjection_singleton, c.inner_map_map,
          c.norm_map, ← map_smul, ← map_sub, c.norm_map]
      have h1 := (rank_two_sublattice_pure_step L₂ L₁ hu₀_mem hu₀0 hv₀_mem hv₀0 hc_mem hR₁0).trans
        (mul_le_mul_of_nonneg_left (norm_lTensor_starProjection_gramSchmidt_le (c w₁) (c w₂)
          (show c w₁ = u₀ ⊗ₜ[ℝ] v₀ from hw₁_eq ▸ rfl))
          (mul_nonneg (norm_nonneg u₀) (norm_nonneg v₀)))
      rw [hgram, mul_comm ‖u₀‖, ← norm_tmul (𝕜 := ℝ), ← hw₁_eq, ← hdetU] at h1; linarith
  · have hbd := norm_ge_sqrt_mul_minNormalizedDet_of_mem_tensorLattice L₁ L₂ hw₁_mem hw₁0
    have := minNormalizedDet_nonneg L₁
    have := minNormalizedDet_nonneg L₂
    have hsq1 : (evalRank w₁ : ℝ) * (minNormalizedDet L₁ ^ 2 * minNormalizedDet L₂ ^ 2) ≤
        minimum U ^ 2 := by
      have hs : (√(evalRank w₁ : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂) ^ 2 ≤ ‖w₁‖ ^ 2 :=
        by gcongr
      rwa [hb0, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc] at hs
    have hmin_le := minimum_le_sqrt_mul_normalizedDet (U := U)
      (fun h => by rw [h, finrank_bot] at hU_rk; omega)
    have := minimum_nonneg U
    have hsq2 : minimum U ^ 2 ≤ 2 * latticeDet U := by
      have hsq : minimum U ^ 2 ≤ (√(finrank ℤ U : ℝ) * normalizedDet U) ^ 2 := by gcongr
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hU_rk, ← hndU_sq] at hsq
    have h2 : (2 : ℝ) ≤ evalRank w₁ := Nat.ofNat_le_cast.mpr hr2
    nlinarith [sq_nonneg (minNormalizedDet L₁ * minNormalizedDet L₂)]

/-- General rank-2 tensor sublattice bound (intermediate step after [deShalitParzanchevski2012],
tracked under `#16720`): for any discrete lattices `L₁, L₂` and any rank-2 sublattice
`U ≤ tensorLattice L₁ L₂`, `nd_min L₁ * nd_min L₂ ≤ nd U`. -/
theorem normalizedDet_ge_of_finrank_eq_two (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    {U : Submodule ℤ (E₁ ⊗[ℝ] E₂)} (hU_le : U ≤ tensorLattice L₁ L₂)
    (hU_rk : finrank ℤ U = 2) :
    minNormalizedDet L₁ * minNormalizedDet L₂ ≤ normalizedDet U := by
  let R₁ := restrictToSpan L₁
  let R₂ := restrictToSpan L₂
  have : DiscreteTopology R₁ := discreteTopology_restrictToSpan L₁
  have : IsZLattice ℝ R₁ := isZLattice_restrictToSpan L₁
  have : DiscreteTopology R₂ := discreteTopology_restrictToSpan L₂
  have : IsZLattice ℝ R₂ := isZLattice_restrictToSpan L₂
  have : DiscreteTopology (tensorLattice R₁ R₂) := discreteTopology_tensorLattice R₁ R₂
  let ι := TensorProduct.mapInclIsometry (Submodule.span ℝ (L₁ : Set E₁))
    (Submodule.span ℝ (L₂ : Set E₂))
  obtain ⟨U', hU'_le, _, _, hU'_rk, hU'_nd, _⟩ := exists_pullback_isometry
    (tensorLattice R₁ R₂) ι (map_tensorLattice_restrictToSpan L₁ L₂) hU_le
  rw [← minNormalizedDet_restrictToSpan L₁, ← minNormalizedDet_restrictToSpan L₂, ← hU'_nd]
  exact normalizedDet_ge_of_finrank_eq_two_isZLattice R₁ R₂ hU'_le (hU'_rk.trans hU_rk)

end GaussAndRankTwo

/-! ### 2. Rank-2 factor tensor bounds ([GaudronRemond2013]) -/

section RankTwoFactor

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

omit [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] in
/-- Any element of `tensorLattice R₁ R₂` expands as `v₁ ⊗ₜ y₁ + v₂ ⊗ₜ y₂` when `R₁` is
generated by `{v₁, v₂}`. -/
theorem mem_tensorLattice_pair_span {R₁ : Submodule ℤ E₁} {R₂ : Submodule ℤ E₂}
    {v₁ v₂ : E₁} (hR₁ : ∀ x ∈ R₁, ∃ c₁ c₂ : ℤ, x = c₁ • v₁ + c₂ • v₂)
    {w : E₁ ⊗[ℝ] E₂} (hw : w ∈ tensorLattice R₁ R₂) :
    ∃ y₁ ∈ R₂, ∃ y₂ ∈ R₂, w = v₁ ⊗ₜ[ℝ] y₁ + v₂ ⊗ₜ[ℝ] y₂ := by
  refine Submodule.span_induction
    (p := fun u _ => ∃ y₁ ∈ R₂, ∃ y₂ ∈ R₂, u = v₁ ⊗ₜ[ℝ] y₁ + v₂ ⊗ₜ[ℝ] y₂)
    (fun _ hxy => by
      obtain ⟨x, hx, y, hy, rfl⟩ := hxy
      obtain ⟨c₁, c₂, h⟩ := hR₁ x hx
      exact ⟨c₁ • y, R₂.smul_mem c₁ hy, c₂ • y, R₂.smul_mem c₂ hy, h ▸ by
        simp [← Int.cast_smul_eq_zsmul ℝ, add_tmul, smul_tmul, tmul_smul]⟩)
    ⟨0, R₂.zero_mem, 0, R₂.zero_mem, by simp⟩
    (fun _ _ _ _ ⟨a₁, ha₁, a₂, ha₂, hA⟩ ⟨b₁, hb₁, b₂, hb₂, hB⟩ => ⟨a₁ + b₁, R₂.add_mem ha₁ hb₁,
      a₂ + b₂, R₂.add_mem ha₂ hb₂, by rw [hA, hB, tmul_add, tmul_add]; abel⟩)
    (fun (k : ℤ) _ _ ⟨a₁, ha₁, a₂, ha₂, hA⟩ => ⟨k • a₁, R₂.smul_mem k ha₁, k • a₂,
      R₂.smul_mem k ha₂, by rw [hA]; simp_rw [smul_add, ← Int.cast_smul_eq_zsmul ℝ, tmul_smul]⟩)
    hw

private theorem minNormalizedDet_tensorLattice_rank_two_step
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : L₂ ≠ ⊥) {c : ℝ}
    (hc_left : c ≤ minimum L₁ * minNormalizedDet L₂)
    (hc_right : c ≤ (normalizedDet L₁ ^ 2 / minimum L₁) * minNormalizedDet L₂) :
    c ≤ minNormalizedDet (tensorLattice L₁ L₂) := by
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  obtain ⟨v₁, hv₁_mem, hv₁0, hb0⟩ := exists_norm_eq_minimum hL₁0
  set K₁ := L₁ ⊓ (ℝ ∙ v₁).restrictScalars ℤ
  set Q₁ := quotientLattice K₁ L₁
  have hK₁_sat : IsSaturated K₁ L₁ := isSaturated_inf L₁ (ℝ ∙ v₁)
  have : DiscreteTopology K₁ := DiscreteTopology.of_subset inferInstance inf_le_left
  have : DiscreteTopology Q₁ := discreteTopology_quotientLattice hK₁_sat.1
  have hK₁_eq : K₁ = Submodule.span ℤ {v₁} :=
    inf_span_singleton_eq_of_minimum L₁ hv₁_mem hv₁0 hb0
  have hK₁_rk : finrank ℤ K₁ = 1 := finrank_inf_singleton_eq_one L₁ hv₁_mem hv₁0
  have hQ₁_rk : finrank ℤ Q₁ = 1 := by
    have hadd := finrank_add_quotientLattice hK₁_sat.1
    change finrank ℤ K₁ + finrank ℤ Q₁ = finrank ℤ L₁ at hadd
    omega
  have hmndK₁ : minNormalizedDet K₁ = ‖v₁‖ := by
    rw [minNormalizedDet_eq_latticeDet_of_finrank_eq_one hK₁_rk,
      ← normalizedDet_eq_of_finrank_eq_one hK₁_rk, hK₁_eq, normalizedDet_span_singleton hv₁0]
  have hmndQ₁ : minNormalizedDet Q₁ = normalizedDet L₁ ^ 2 / minimum L₁ := by
    rw [minNormalizedDet_eq_latticeDet_of_finrank_eq_one hQ₁_rk, ← hb0,
      eq_div_iff (norm_pos_iff.mpr hv₁0).ne', mul_comm, ← hmndK₁,
      minNormalizedDet_eq_latticeDet_of_finrank_eq_one hK₁_rk,
      ← latticeDet_eq_mul_of_isSaturated hK₁_sat, ← hL₁,
      normalizedDet_pow_finrank (by omega : 0 < finrank ℤ L₁)]
  let cIso := (TensorProduct.commIsometry ℝ E₁ E₂).toLinearIsometry
  rw [← minNormalizedDet_map_isometry cIso (tensorLattice L₁ L₂), map_tensorLattice_commIsometry]
  refine le_minNormalizedDet_tensorLattice_of_isSaturated_right L₂ hL₂ hL₁0 hK₁_sat
    (fun _ => ?_) (fun _ => ?_)
  · rwa [minNormalizedDet_tensorLattice_rank_one_right L₂ K₁ hK₁_rk, hmndK₁, hb0, mul_comm]
  · rwa [minNormalizedDet_tensorLattice_rank_one_right L₂ Q₁ hQ₁_rk, hmndQ₁, mul_comm]

/-- Intermediate step (after [GaudronRemond2013], supporting [Bost2001], [Andre2011], tracked
under `#16720`; not the full unconditional tensor-product semistability theorem): exact rank-2
factor tensor-product equality `nd_min(L₁ ⊗ L₂) = nd_min L₁ * nd_min L₂` when `rk L₁ = 2` and
`λ₁(L₁) ≤ nd L₁`. -/
theorem minNormalizedDet_tensorLattice_rank_two_of_minimum_le
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hle : minimum L₁ ≤ normalizedDet L₁) :
    minNormalizedDet (tensorLattice L₁ L₂) = minNormalizedDet L₁ * minNormalizedDet L₂ := by
  by_cases hL₂ : L₂ = ⊥
  · subst hL₂
    simp [tensorLattice_bot_right]
  have hL₁0 : L₁ ≠ ⊥ := fun h => absurd (h ▸ hL₁) (by simp [finrank_bot])
  have hmnd_eq_min : minNormalizedDet L₁ = minimum L₁ :=
    (lt_or_eq_of_le (minNormalizedDet_le_minimum hL₁0)).elim
      (fun hlt => minNormalizedDet_eq_minimum_of_finrank_eq_two_lt hL₁ (hlt.trans_le hle)) id
  refine le_antisymm (minNormalizedDet_tensorLattice_le hL₁0 hL₂) ?_
  have hdiv : minimum L₁ ≤ normalizedDet L₁ ^ 2 / minimum L₁ := by
    rw [le_div_iff₀ (ZLattice.minimum_pos hL₁0), ← sq]
    have := minimum_nonneg L₁
    gcongr
  have := minNormalizedDet_nonneg L₂
  exact minNormalizedDet_tensorLattice_rank_two_step L₁ L₂ hL₁ hL₂ (by rw [hmnd_eq_min])
    (by rw [hmnd_eq_min]; gcongr)

/-- Intermediate step (after [GaudronRemond2013], supporting [Bost2001], [Andre2011], tracked
under `#16720`; not the full unconditional tensor-product semistability theorem): exact rank-2
factor tensor-product equality `nd_min(L₁ ⊗ L₂) = nd_min L₁ * nd_min L₂` when `rk L₁ = 2` and
`nd_min L₁ < nd L₁`. -/
theorem minNormalizedDet_tensorLattice_rank_two_of_lt
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hlt : minNormalizedDet L₁ < normalizedDet L₁) :
    minNormalizedDet (tensorLattice L₁ L₂) = minNormalizedDet L₁ * minNormalizedDet L₂ :=
  minNormalizedDet_tensorLattice_rank_two_of_minimum_le L₁ L₂ hL₁
    ((minNormalizedDet_eq_minimum_of_finrank_eq_two_lt hL₁ hlt).symm ▸ hlt.le)

/-- Intermediate step (after [GaudronRemond2013], supporting [Bost2001], [Andre2011], tracked
under `#16720`; weaker than exact semistability by the Hermite–Gauss factor `(3 / 4) ^ (1 / 4)`):
unconditional `(2, m)` tensor-product lower bound
`(3 / 4) ^ (1 / 4) * nd_min L₁ * nd_min L₂ ≤ nd_min(L₁ ⊗ L₂)` for any discrete rank-2 lattice `L₁`
and any discrete lattice `L₂`. -/
theorem minNormalizedDet_tensorLattice_rank_two_bound
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) :
    (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤
      minNormalizedDet (tensorLattice L₁ L₂) := by
  by_cases hL₂ : L₂ = ⊥
  · subst hL₂
    simp [tensorLattice_bot_right]
  have hL₁0 : L₁ ≠ ⊥ := fun h => absurd (h ▸ hL₁) (by simp [finrank_bot])
  have hrpow_le_one : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hmnd1_nn := minNormalizedDet_nonneg L₁
  have hmnd2_nn := minNormalizedDet_nonneg L₂
  have hleft : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤
      minimum L₁ * minNormalizedDet L₂ := by
    have := minNormalizedDet_le_minimum hL₁0
    calc (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂
        ≤ 1 * minNormalizedDet L₁ * minNormalizedDet L₂ := by gcongr
      _ = minNormalizedDet L₁ * minNormalizedDet L₂ := by rw [one_mul]
      _ ≤ minimum L₁ * minNormalizedDet L₂ := by gcongr
  have hright : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤
      (normalizedDet L₁ ^ 2 / minimum L₁) * minNormalizedDet L₂ := by
    have hgauss := (gauss_two_dim_minimum_sq_le hL₁).1
    have hdet_sq : latticeDet L₁ ^ 2 = normalizedDet L₁ ^ 4 := by
      have h1 := normalizedDet_pow_finrank (by omega : 0 < finrank ℤ L₁)
      rw [hL₁] at h1
      rw [← h1]
      ring
    have hpow4 : ((3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minimum L₁) ^ 4 ≤ normalizedDet L₁ ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((3 / 4 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
      rwa [← hdet_sq]
    have hmin_nn := minimum_nonneg L₁
    have hle_nd : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minimum L₁ ≤ normalizedDet L₁ :=
      (pow_le_pow_iff_left₀ (by positivity) (normalizedDet_nonneg L₁) (by norm_num)).mp hpow4
    have hfactor : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * normalizedDet L₁ ≤
        normalizedDet L₁ ^ 2 / minimum L₁ := by
      rw [le_div_iff₀ (ZLattice.minimum_pos hL₁0)]
      nlinarith [normalizedDet_nonneg L₁]
    have := minNormalizedDet_le_normalizedDet le_rfl hL₁0
    calc (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂
        ≤ (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * normalizedDet L₁ * minNormalizedDet L₂ := by gcongr
      _ ≤ (normalizedDet L₁ ^ 2 / minimum L₁) * minNormalizedDet L₂ := by gcongr
  exact minNormalizedDet_tensorLattice_rank_two_step L₁ L₂ hL₁ hL₂ hleft hright

end RankTwoFactor

end Cslib.ForMathlib.ZLattice
