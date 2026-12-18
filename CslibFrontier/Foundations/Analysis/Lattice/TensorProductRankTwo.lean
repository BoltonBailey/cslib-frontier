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

private theorem pure_tensor_of_evalRank_eq_one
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
  have hspanK₂ : Submodule.span ℝ (K₂ : Set E₂) = ℝ ∙ u₀ := le_antisymm
    (Submodule.span_le.mpr fun _ hx => hx.2) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (Submodule.subset_span ⟨hu₀_mem, Submodule.mem_span_singleton_self u₀⟩)))
  have hR₂_mem : R₂ ∈ tensorLattice L₁ Q₂ := by
    have hmap := map_tensorLattice_eq (LinearMap.id : E₁ →ₗ[ℝ] E₁) P₂perp L₁ L₂
    have hP₂ : L₂.map (P₂perp.restrictScalars ℤ) = Q₂ := by
      change L₂.map (P₂perp.restrictScalars ℤ) = L₂.map
        (((Submodule.span ℝ (K₂ : Set E₂))ᗮ.starProjection : E₂ →ₗ[ℝ] E₂).restrictScalars ℤ)
      rw [hspanK₂]
    rw [show (LinearMap.id.restrictScalars ℤ : E₁ →ₗ[ℤ] E₁) = LinearMap.id from rfl,
      Submodule.map_id, hP₂] at hmap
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
    (minNormalizedDet_pow_mul_latticeDet_eval_le L₁ Q₂ hR₂_mem hR₂0).trans (pow_le_pow_left₀
      (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (div_le_self (norm_nonneg _) (Real.one_le_sqrt.mpr (by exact_mod_cast hs_pos))) s)
  have hM₂_pow : c₂ ^ (1 + s) ≤ ‖u₀‖ * latticeDet I_R :=
    (hM₂_rk ▸ pow_finrank_le_latticeDet hM₂_ne hc2 (minNormalizedDet_le_normalizedDet hM₂_le hM₂_ne)
      |>.trans_eq hdetM₂).trans (mul_le_mul_of_nonneg_right hdetK₂ (latticeDet_nonneg _))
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
    have hsum : (((ℝ ∙ u₀).starProjection : E₂ →ₗ[ℝ] E₂) +
        ((ℝ ∙ u₀)ᗮ.starProjection : E₂ →ₗ[ℝ] E₂)) = LinearMap.id :=
      LinearMap.ext fun y => Submodule.starProjection_add_starProjection_orthogonal y
    have hadd : LinearMap.lTensor E₁ ((ℝ ∙ u₀).starProjection : E₂ →ₗ[ℝ] E₂) w₂ +
        LinearMap.lTensor E₁ ((ℝ ∙ u₀)ᗮ.starProjection : E₂ →ₗ[ℝ] E₂) w₂ = w₂ := by
      rw [← LinearMap.add_apply, ← LinearMap.lTensor_add, hsum, LinearMap.lTensor_id,
        LinearMap.id_apply]
    rw [show LinearMap.lTensor E₁ ((ℝ ∙ u₀)ᗮ.starProjection : E₂ →ₗ[ℝ] E₂) w₂ = 0 from hR₂0,
      add_zero] at hadd
    exact hadd.symm.trans hz₂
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
    have hsq1 : (evalRank w₁ : ℝ) * (minNormalizedDet L₁ ^ 2 * minNormalizedDet L₂ ^ 2) ≤
        minimum U ^ 2 := by
      have hs := (sq_le_sq₀ (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
        (minNormalizedDet_nonneg L₁)) (minNormalizedDet_nonneg L₂)) (norm_nonneg w₁)).mpr hbd
      rw [hb0, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), mul_assoc] at hs; exact hs
    have hmin_le := minimum_le_sqrt_mul_normalizedDet (U := U)
      (fun h => by rw [h, finrank_bot] at hU_rk; omega)
    have hsq2 : minimum U ^ 2 ≤ 2 * latticeDet U := by
      have hsq := (sq_le_sq₀ (minimum_nonneg U) (mul_nonneg (Real.sqrt_nonneg _)
        (normalizedDet_nonneg U))).mpr hmin_le
      rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hU_rk, ← hndU_sq] at hsq
    have h2 : (2 : ℝ) ≤ evalRank w₁ := by simpa using (Nat.cast_le (α := ℝ)).mpr hr2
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
  let ι := TensorProduct.mapInclIsometry (Submodule.span ℝ (L₁ : Set E₁))
    (Submodule.span ℝ (L₂ : Set E₂))
  let U' := U.comap (ι.toLinearMap.restrictScalars ℤ) ⊓ tensorLattice R₁ R₂
  have hU'_map : U'.map (ι.toLinearMap.restrictScalars ℤ) = U := by
    refine le_antisymm (fun _ ⟨_, ⟨hw', _⟩, h⟩ => h ▸ hw') fun w hw => ?_
    obtain ⟨w', hw'T, rfl⟩ := map_tensorLattice_restrictToSpan L₁ L₂ ▸ hU_le hw
    exact ⟨w', ⟨hw, hw'T⟩, rfl⟩
  have : DiscreteTopology (tensorLattice R₁ R₂) := discreteTopology_tensorLattice R₁ R₂
  have : DiscreteTopology U' := DiscreteTopology.of_subset inferInstance inf_le_right
  have hU'_rk : finrank ℤ U' = 2 := by rw [← finrank_map_isometry ι U', hU'_map, hU_rk]
  rw [← minNormalizedDet_restrictToSpan L₁, ← minNormalizedDet_restrictToSpan L₂, ← hU'_map,
    normalizedDet_map_isometry ι U']
  exact normalizedDet_ge_of_finrank_eq_two_isZLattice R₁ R₂ inf_le_right hU'_rk

end GaussAndRankTwo

/-! ### 2. Rank-2 factor tensor bounds ([GaudronRemond2013]) -/

section RankTwoFactor

variable {E₁ E₂ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂]

private theorem tensorLattice_rTensor_proj_eq
    (K₁ R₁ : Submodule ℤ E₁) (R₂ : Submodule ℤ E₂)
    {v₁ : E₁} (hK₁ : K₁ = Submodule.span ℤ {v₁}) :
    let W := Submodule.span ℝ (tensorLattice K₁ R₂ : Set (E₁ ⊗[ℝ] E₂))
    let P₁perp : E₁ →ₗ[ℝ] E₁ := (ℝ ∙ v₁)ᗮ.starProjection
    ∀ w ∈ tensorLattice R₁ R₂, Wᗮ.starProjection w = LinearMap.rTensor E₂ P₁perp w := by
  intro W P₁perp w hw
  let P₁ : E₁ →ₗ[ℝ] E₁ := (ℝ ∙ v₁).starProjection
  let π := LinearMap.rTensor E₂ P₁
  let πperp := LinearMap.rTensor E₂ P₁perp
  have hπ_mem : π w ∈ W := by
    induction hw using Submodule.span_induction with
    | mem _ hxy =>
        obtain ⟨x, _, y, hy, rfl⟩ := hxy
        obtain ⟨r, hr⟩ :=
          Submodule.mem_span_singleton.mp (Submodule.starProjection_apply_mem (ℝ ∙ v₁) x)
        rw [LinearMap.rTensor_tmul, show P₁ x = r • v₁ from hr.symm, ← smul_tmul']
        exact W.smul_mem r (Submodule.subset_span
          (tmul_mem_tensorLattice (hK₁ ▸ Submodule.mem_span_singleton_self v₁) hy))
    | zero => simp
    | add _ _ _ _ ha hb => simpa only [map_add] using W.add_mem ha hb
    | smul c _ _ ha =>
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℝ]
        exact W.smul_mem (c : ℝ) ha
  have hπ_orth : πperp w ∈ Wᗮ := by
    let kerMap := LinearMap.ker ((innerₗ (E₁ ⊗[ℝ] E₂)).flip (πperp w))
    have hlat : tensorLattice K₁ R₂ ≤ kerMap.restrictScalars ℤ := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨a, ha, b, _, rfl⟩
      change ⟪a ⊗ₜ[ℝ] b, πperp w⟫_ℝ = 0
      refine TensorProduct.inductionOn w (fun x y => ?_) (fun p q hp hq => by
        rw [map_add, inner_add_right, hp, hq, add_zero])
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hK₁ ▸ ha)
      have hc_mem : (c : ℝ) • v₁ ∈ ℝ ∙ v₁ :=
        Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v₁)
      have h0 : ⟪c • v₁, P₁perp x⟫_ℝ = 0 := by
        rw [← Int.cast_smul_eq_zsmul ℝ]
        exact (Submodule.starProjection_apply_mem (ℝ ∙ v₁)ᗮ x) _ hc_mem
      rw [LinearMap.rTensor_tmul, TensorProduct.inner_tmul, h0, zero_mul]
    exact (Submodule.mem_orthogonal W (πperp w)).mpr fun u hu => Submodule.span_induction
      (fun z hz => hlat hz) (by simp) (fun _ _ _ _ ha hb => kerMap.add_mem ha hb)
      (fun r _ _ ha => kerMap.smul_mem r ha) hu
  have hsum : P₁ + P₁perp = LinearMap.id :=
    LinearMap.ext fun x => Submodule.starProjection_add_starProjection_orthogonal x
  have hsplit : π w + πperp w = w := by
    rw [← LinearMap.add_apply, ← LinearMap.rTensor_add, hsum, LinearMap.rTensor_id,
      LinearMap.id_apply]
  have hkill : Wᗮ.starProjection (π w) = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero hπ_mem
  nth_rw 1 [← hsplit]
  rw [map_add, hkill, zero_add, Submodule.starProjection_eq_self_iff.mpr hπ_orth]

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

private theorem tensorLattice_rTensor_isSaturated
    (R₁ : Submodule ℤ E₁) (R₂ : Submodule ℤ E₂)
    (b : Basis (Fin 2) ℤ R₁)
    (hK₁_eq : R₁ ⊓ (ℝ ∙ (b 0 : E₁)).restrictScalars ℤ = Submodule.span ℤ {(b 0 : E₁)}) :
    let K₁ := R₁ ⊓ (ℝ ∙ (b 0 : E₁)).restrictScalars ℤ
    let Q₁ := quotientLattice K₁ R₁
    IsSaturated (tensorLattice K₁ R₂) (tensorLattice R₁ R₂) ∧
      quotientLattice (tensorLattice K₁ R₂) (tensorLattice R₁ R₂) = tensorLattice Q₁ R₂ := by
  intro K₁ Q₁
  let v₁ : E₁ := b 0
  let v₂ : E₁ := b 1
  let P₁perp : E₁ →ₗ[ℝ] E₁ := (ℝ ∙ v₁)ᗮ.starProjection
  let πperp := LinearMap.rTensor E₂ P₁perp
  let W := Submodule.span ℝ (tensorLattice K₁ R₂ : Set (E₁ ⊗[ℝ] E₂))
  have hproj_eq := tensorLattice_rTensor_proj_eq K₁ R₁ R₂ hK₁_eq
  have hspanK₁ : Submodule.span ℝ (K₁ : Set E₁) = ℝ ∙ v₁ :=
    (congrArg (fun x : Submodule ℤ E₁ => Submodule.span ℝ (x : Set E₁)) hK₁_eq).trans
      (Submodule.span_span_of_tower ℤ ℝ _)
  have hQ₁_eq : Q₁ = R₁.map (P₁perp.restrictScalars ℤ) := by
    change R₁.map (((Submodule.span ℝ (K₁ : Set E₁))ᗮ.starProjection :
      E₁ →ₗ[ℝ] E₁).restrictScalars ℤ) = _
    rw [hspanK₁]
  have hPv₁ : P₁perp v₁ = 0 :=
    Submodule.starProjection_orthogonal_apply_eq_zero (Submodule.mem_span_singleton_self v₁)
  have hPv₂0 : P₁perp v₂ ≠ 0 := by
    intro h0
    have hv₂_span : v₂ ∈ ℝ ∙ v₁ := by
      rw [← Submodule.orthogonal_orthogonal (ℝ ∙ v₁),
        ← Submodule.starProjection_apply_eq_zero_iff]
      exact h0
    have hv₂_mem : v₂ ∈ K₁ := ⟨(b 1).property, hv₂_span⟩
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hK₁_eq.le hv₂_mem)
    have hcz : (-1 : ℤ) = 0 := Fintype.linearIndependent_iff.mp b.linearIndependent ![c, -1]
      (by
        rw [Fin.sum_univ_two]
        change c • b 0 + (-1 : ℤ) • b 1 = 0
        rw [neg_one_zsmul, ← sub_eq_add_neg, sub_eq_zero]
        exact Subtype.ext hc) 1
    norm_num at hcz
  have hR₁_split : ∀ x ∈ R₁, ∃ c₁ c₂ : ℤ, x = c₁ • v₁ + c₂ • v₂ := fun x hx =>
    ⟨b.repr ⟨x, hx⟩ 0, b.repr ⟨x, hx⟩ 1, by
      have hsum := congrArg R₁.subtype (b.sum_repr ⟨x, hx⟩).symm
      rw [Fin.sum_univ_two, map_add, map_zsmul, map_zsmul] at hsum
      exact hsum⟩
  refine ⟨⟨Submodule.span_le.mpr
    (by rintro _ ⟨_, hx, _, hy, rfl⟩; exact tmul_mem_tensorLattice hx.1 hy),
    fun w hw hwW => ?_⟩, ?_⟩
  · obtain ⟨y₁, hy₁, y₂, hy₂, hw_eq⟩ := mem_tensorLattice_pair_span hR₁_split hw
    have hP0 : πperp w = 0 :=
      hproj_eq w hw ▸ Submodule.starProjection_orthogonal_apply_eq_zero hwW
    have hP_eq : πperp w = (P₁perp v₂) ⊗ₜ[ℝ] y₂ := by
      rw [hw_eq, map_add, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hPv₁, zero_tmul,
        zero_add]
    have hy₂0 : y₂ = 0 := norm_eq_zero.mp ((mul_eq_zero.mp (by
      rw [← TensorProduct.norm_tmul (𝕜 := ℝ), ← hP_eq, hP0, norm_zero])).resolve_left
      (norm_ne_zero_iff.mpr hPv₂0))
    rw [hw_eq, hy₂0, tmul_zero, add_zero]
    exact tmul_mem_tensorLattice
      ((hK₁_eq.symm.le (Submodule.mem_span_singleton_self v₁)) : v₁ ∈ K₁) hy₁
  · have hrT : (tensorLattice R₁ R₂).map
        ((TensorProduct.map P₁perp LinearMap.id).restrictScalars ℤ) = tensorLattice Q₁ R₂ := by
      rw [map_tensorLattice_eq, ← hQ₁_eq]
      congr 1; ext y; simp
    have hmap_proj :
        (tensorLattice R₁ R₂).map (Wᗮ.starProjection.toLinearMap.restrictScalars ℤ) =
        (tensorLattice R₁ R₂).map ((TensorProduct.map P₁perp LinearMap.id).restrictScalars ℤ) := by
      ext z
      simp only [Submodule.mem_map, LinearMap.coe_restrictScalars, ContinuousLinearMap.coe_coe]
      exact ⟨fun ⟨w, hw, hwz⟩ => ⟨w, hw, hwz ▸ (hproj_eq w hw).symm⟩,
        fun ⟨w, hw, hwz⟩ => ⟨w, hw, hwz ▸ hproj_eq w hw⟩⟩
    exact hmap_proj.trans hrT

private theorem minNormalizedDet_tensorLattice_rank_two_step
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : L₂ ≠ ⊥) {c : ℝ}
    (hc_left : c ≤ minimum L₁ * minNormalizedDet L₂)
    (hc_right : c ≤ (normalizedDet L₁ ^ 2 / minimum L₁) * minNormalizedDet L₂) :
    c ≤ minNormalizedDet (tensorLattice L₁ L₂) := by
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have : DiscreteTopology (tensorLattice L₁ L₂) := discreteTopology_tensorLattice L₁ L₂
  obtain ⟨b, hb0, _, _⟩ := exists_reduced_basis_of_finrank_eq_two hL₁
  let v₁ : E₁ := b 0
  have hv₁_mem : v₁ ∈ L₁ := (b 0).property
  have hv₁0 : v₁ ≠ 0 := fun h => b.ne_zero 0 (Subtype.ext h)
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
  obtain ⟨hΛ_sat, hQ_eq⟩ := tensorLattice_rTensor_isSaturated L₁ L₂ b hK₁_eq
  refine le_minNormalizedDet_of_isSaturated_quotient (tensorLattice_ne_bot hL₁0 hL₂) hΛ_sat ?_ ?_
  · intro _; rwa [minNormalizedDet_tensorLattice_rank_one_left K₁ L₂ hK₁_rk, hmndK₁, hb0]
  · intro _; rwa [hQ_eq, minNormalizedDet_tensorLattice_rank_one_left Q₁ L₂ hQ₁_rk, hmndQ₁]

/-- Intermediate step (after [GaudronRemond2013], supporting [Bost2001], [Andre2011], tracked
under `#16720`; not the full unconditional tensor-product semistability theorem): exact rank-2
factor tensor-product equality `nd_min(L₁ ⊗ L₂) = nd_min L₁ * nd_min L₂` when `rk L₁ = 2`,
`L₂ ≠ ⊥`, and `λ₁(L₁) ≤ nd L₁`. -/
theorem minNormalizedDet_tensorLattice_rank_two_of_minimum_le
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : L₂ ≠ ⊥) (hle : minimum L₁ ≤ normalizedDet L₁) :
    minNormalizedDet (tensorLattice L₁ L₂) = minNormalizedDet L₁ * minNormalizedDet L₂ := by
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have hmnd_eq_min : minNormalizedDet L₁ = minimum L₁ := by
    rcases lt_or_eq_of_le (minNormalizedDet_le_minimum hL₁0) with hlt | heq
    · exact minNormalizedDet_eq_minimum_of_finrank_eq_two_lt hL₁ (hlt.trans_le hle)
    · exact heq
  refine le_antisymm (minNormalizedDet_tensorLattice_le hL₁0 hL₂) ?_
  have hmin_pos : 0 < minimum L₁ := ZLattice.minimum_pos hL₁0
  have hleft : minNormalizedDet L₁ * minNormalizedDet L₂ ≤ minimum L₁ * minNormalizedDet L₂ := by
    rw [hmnd_eq_min]
  have hright : minNormalizedDet L₁ * minNormalizedDet L₂ ≤
      (normalizedDet L₁ ^ 2 / minimum L₁) * minNormalizedDet L₂ := by
    have hdiv : minimum L₁ ≤ normalizedDet L₁ ^ 2 / minimum L₁ := by
      rw [le_div_iff₀ hmin_pos, ← sq]
      exact (sq_le_sq₀ (minimum_nonneg L₁) (normalizedDet_nonneg L₁)).mpr hle
    rw [hmnd_eq_min]
    exact mul_le_mul_of_nonneg_right hdiv (minNormalizedDet_nonneg L₂)
  exact minNormalizedDet_tensorLattice_rank_two_step L₁ L₂ hL₁ hL₂ hleft hright

/-- Intermediate step (after [GaudronRemond2013], supporting [Bost2001], [Andre2011], tracked
under `#16720`; not the full unconditional tensor-product semistability theorem): exact rank-2
factor tensor-product equality `nd_min(L₁ ⊗ L₂) = nd_min L₁ * nd_min L₂` when `rk L₁ = 2`,
`L₂ ≠ ⊥`, and `nd_min L₁ < nd L₁`. -/
theorem minNormalizedDet_tensorLattice_rank_two_of_lt
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : L₂ ≠ ⊥) (hlt : minNormalizedDet L₁ < normalizedDet L₁) :
    minNormalizedDet (tensorLattice L₁ L₂) = minNormalizedDet L₁ * minNormalizedDet L₂ := by
  have hle : minimum L₁ ≤ normalizedDet L₁ := by
    rw [← minNormalizedDet_eq_minimum_of_finrank_eq_two_lt hL₁ hlt]
    exact hlt.le
  exact minNormalizedDet_tensorLattice_rank_two_of_minimum_le L₁ L₂ hL₁ hL₂ hle

/-- Intermediate step (after [GaudronRemond2013], supporting [Bost2001], [Andre2011], tracked
under `#16720`; weaker than exact semistability by the Hermite–Gauss factor `(3 / 4) ^ (1 / 4)`):
unconditional `(2, m)` tensor-product lower bound
`(3 / 4) ^ (1 / 4) * nd_min L₁ * nd_min L₂ ≤ nd_min(L₁ ⊗ L₂)` for any discrete rank-2 lattice `L₁`
and any nonzero discrete lattice `L₂`. -/
theorem minNormalizedDet_tensorLattice_rank_two_bound
    (L₁ : Submodule ℤ E₁) (L₂ : Submodule ℤ E₂)
    [DiscreteTopology L₁] [DiscreteTopology L₂]
    (hL₁ : finrank ℤ L₁ = 2) (hL₂ : L₂ ≠ ⊥) :
    (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤
      minNormalizedDet (tensorLattice L₁ L₂) := by
  have hL₁0 : L₁ ≠ ⊥ := fun h => by rw [h, finrank_bot] at hL₁; omega
  have hrpow_le_one : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
  have hleft : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤
      minimum L₁ * minNormalizedDet L₂ := by
    calc (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂
        ≤ 1 * minNormalizedDet L₁ * minNormalizedDet L₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hrpow_le_one (minNormalizedDet_nonneg L₁))
            (minNormalizedDet_nonneg L₂)
      _ = minNormalizedDet L₁ * minNormalizedDet L₂ := by rw [one_mul]
      _ ≤ minimum L₁ * minNormalizedDet L₂ :=
          mul_le_mul_of_nonneg_right (minNormalizedDet_le_minimum hL₁0) (minNormalizedDet_nonneg L₂)
  have hright : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂ ≤
      (normalizedDet L₁ ^ 2 / minimum L₁) * minNormalizedDet L₂ := by
    have hgauss := (gauss_two_dim_minimum_sq_le hL₁).1
    have hdet_sq : latticeDet L₁ ^ 2 = normalizedDet L₁ ^ 4 := by
      have h1 := normalizedDet_pow_finrank (by omega : 0 < finrank ℤ L₁)
      rw [hL₁] at h1
      calc latticeDet L₁ ^ 2 = (normalizedDet L₁ ^ 2) ^ 2 := by rw [h1]
        _ = normalizedDet L₁ ^ 4 := by ring
    rw [hdet_sq] at hgauss
    have hpow4 : ((3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minimum L₁) ^ 4 ≤ normalizedDet L₁ ^ 4 := by
      rw [mul_pow, ← Real.rpow_natCast ((3 / 4 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by norm_num)]
      norm_num
      exact hgauss
    have hle_nd : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minimum L₁ ≤ normalizedDet L₁ :=
      (pow_le_pow_iff_left₀ (mul_nonneg (Real.rpow_nonneg (by norm_num) _) (minimum_nonneg L₁))
        (normalizedDet_nonneg L₁) (by norm_num)).mp hpow4
    have hfactor : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * normalizedDet L₁ ≤
        normalizedDet L₁ ^ 2 / minimum L₁ := by
      rw [le_div_iff₀ (ZLattice.minimum_pos hL₁0)]
      have h1 : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minimum L₁ * normalizedDet L₁ ≤
          normalizedDet L₁ * normalizedDet L₁ :=
        mul_le_mul_of_nonneg_right hle_nd (normalizedDet_nonneg L₁)
      linarith
    calc (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * minNormalizedDet L₁ * minNormalizedDet L₂
        ≤ (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * normalizedDet L₁ * minNormalizedDet L₂ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (minNormalizedDet_le_normalizedDet le_rfl hL₁0)
              (Real.rpow_nonneg (by norm_num) _))
            (minNormalizedDet_nonneg L₂)
      _ ≤ (normalizedDet L₁ ^ 2 / minimum L₁) * minNormalizedDet L₂ :=
          mul_le_mul_of_nonneg_right hfactor (minNormalizedDet_nonneg L₂)
  exact minNormalizedDet_tensorLattice_rank_two_step L₁ L₂ hL₁ hL₂ hleft hright

end RankTwoFactor

end Cslib.ForMathlib.ZLattice
