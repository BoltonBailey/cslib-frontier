/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs

import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Echelon
import CslibFrontier.Foundations.Data.Fin.SumChooseTwo
import CslibFrontier.Tactic.SumRing

/-!
# Folded-Wronskian Nullity Bound and Exact Tightness

All-characteristic double-echelon folded-Wronskian nullity bound for multiplicative Folded
Reed–Solomon (FRS) codes and its exact tightness construction at `k = s + 1`.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.orbit_injective_zero_not_mem`: orbit injectivity for `s ≥ 2`
  forces `0 ∉ D`.
* `Cslib.Code.FoldedRSProximityGaps.folded_wronskian_nullity_bound`: for any `d`-dimensional
  subspace `V ≤ degreeLT F P.k` (`1 ≤ d ≤ min P.k P.s`),
  `(P.s - d + 1) * ∑ α : P.D, finrank F (frsLocalKer P.s P.γ α V) ≤ d * (P.k - d)`.
* `Cslib.Code.FoldedRSProximityGaps.exists_tight_frs_polys`: `d` linearly independent
  block-vanishing polynomials of degree `s` when `P.k = P.s + 1`.
* `Cslib.Code.FoldedRSProximityGaps.folded_wronskian_nullity_tight`: exact tightness of the
  folded-Wronskian bound at `P.k = P.s + 1`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators Matrix
open Polynomial Finset

/-! ### Folded Wronskian Matrix and Scaling Helpers -/

/-- `F`-linear map sending `p(X)` to `p(a * X)`. -/
private noncomputable def compScaleLinearMap {F : Type*} [CommRing F] (a : F) :
    F[X] →ₗ[F] F[X] where
  toFun p := p.comp (Polynomial.C a * Polynomial.X)
  map_add' _ _ := Polynomial.add_comp
  map_smul' c p := by
    simp only [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.C_comp, RingHom.id_apply]

/-- Folded Wronskian matrix `W_γ(v)_{j, u} = v_u(γ^j X)`. -/
private noncomputable def foldedWronskianMat {F : Type*} [CommRing F] {d : ℕ} (γ : F)
    (v : Fin d → F[X]) : Matrix (Fin d) (Fin d) F[X] :=
  Matrix.of fun j u => compScaleLinearMap (γ ^ (j : ℕ)) (v u)

/-- Coefficient formula for `p(a * X)`. -/
private theorem coeff_comp_C_mul_X {F : Type*} [CommRing F] (p : F[X]) (a : F) (n : ℕ) :
    (p.comp (Polynomial.C a * Polynomial.X)).coeff n = p.coeff n * a ^ n := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [mul_pow, ← Polynomial.C_pow, ← mul_assoc, ← Polynomial.C_mul,
    Polynomial.coeff_C_mul_X_pow]
  by_cases h : p.coeff n = 0 <;> simp [h]

/-- Scaling the variable does not increase `natDegree`. -/
private theorem natDegree_comp_C_mul_X_le {F : Type*} [CommRing F] (p : F[X]) (a : F) :
    (p.comp (Polynomial.C a * Polynomial.X)).natDegree ≤ p.natDegree :=
  Polynomial.natDegree_le_iff_coeff_eq_zero.2 fun n hn => by
    rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]

/-- For `k = s + 1`, all coefficients of `∏_{j < s} (X - γ^j)` are nonzero. -/
private theorem qbinom_prod_coeff_ne_zero {F : Type*} [Field F] {s : ℕ} (hs : 1 ≤ s)
    (γ : F) (hγ : γ ≠ 0) (hpow : Function.Injective (fun i : Fin (s + 1) => γ ^ (i : ℕ))) :
    let Ps : F[X] := ∏ j ∈ Finset.range s, (Polynomial.X - Polynomial.C (γ ^ j))
    ∀ m ≤ s, Ps.coeff (s - m) ≠ 0 := by
  intro Ps
  obtain ⟨hPs_monic, hPs_deg⟩ := monic_and_natDegree_prod_X_sub_C s (fun j => γ ^ j)
  have hpow_split : C (γ ^ s) = C (γ ^ (s - 1)) * C γ := by
    rw [← map_mul, ← pow_succ, Nat.sub_add_cancel hs]
  have hid : (X - C (γ ^ (s - 1))) * Ps.comp (C γ * X) =
      C (γ ^ (s - 1)) * (C γ * X - 1) * Ps := mul_left_cancel₀ (C_ne_zero.2 hγ) <| by
    have hprod_shift : ∏ j ∈ range s, (C γ * X - C (γ ^ (j + 1))) = C (γ ^ s) * Ps := by
      rw [show C (γ ^ s) = ∏ _j ∈ range s, C γ by simp, ← prod_mul_distrib]
      exact prod_congr rfl fun j _ => by
        rw [pow_succ, map_mul]
        ring
    calc C γ * ((X - C (γ ^ (s - 1))) * Ps.comp (C γ * X))
        = (C γ * X - C (γ ^ s)) * ∏ j ∈ range s, (C γ * X - C (γ ^ j)) := by
          simp only [Ps, Polynomial.prod_comp, sub_comp, X_comp, C_comp, ← mul_assoc]
          rw [hpow_split]
          ring
      _ = (C (γ ^ s) * Ps) * (C γ * X - 1) := by
          rw [mul_comm, ← prod_range_succ, prod_range_succ', pow_zero, map_one, hprod_shift]
      _ = C γ * (C (γ ^ (s - 1)) * (C γ * X - 1) * Ps) := by
          rw [hpow_split]
          ring
  intro m
  induction m with
  | zero => exact fun _ => (Nat.sub_zero s).symm ▸ hPs_deg ▸ hPs_monic.coeff_natDegree ▸ one_ne_zero
  | succ m ih =>
    intro hms hc0
    have hpos : s - m = (s - (m + 1)) + 1 := by omega
    have hcoeff := congrArg (·.coeff (s - m)) hid
    rw [show C (γ ^ (s - 1)) * (C γ * X - 1) * Ps = C (γ ^ s) * (X * Ps) - C (γ ^ (s - 1)) * Ps by
        rw [hpow_split]
        ring,
      sub_mul, coeff_sub, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_C_mul, hpos, coeff_X_mul,
      coeff_X_mul, ← hpos, coeff_comp_C_mul_X, coeff_comp_C_mul_X, hc0] at hcoeff
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero (s - 1) hγ) fun h0 => Nat.sub_ne_zero_of_lt hms <|
      congrArg Fin.val <| hpow (a₁ := ⟨s - m, by omega⟩) (a₂ := ⟨0, by omega⟩)
        (by simpa only [pow_zero] using (sub_eq_zero.mp h0).symm))
      (ih (by omega)) (by linear_combination hcoeff)

/-! ### Orbit Injectivity and Folded-Wronskian Nullity Bound -/

/-- Orbit injectivity for `s ≥ 2` automatically forces `0 ∉ D`. -/
theorem orbit_injective_zero_not_mem {F : Type*} [Field F] {s : ℕ} (hs : 2 ≤ s)
    (γ : F) (D : Finset F)
    (horb : Function.Injective (fun p : D × Fin s => γ ^ (p.snd : ℕ) * (p.fst : F))) :
    (0 : F) ∉ D := fun h0 => by
  have h := congrArg (fun p : D × Fin s => (p.snd : ℕ)) <|
    horb (a₁ := (⟨0, h0⟩, ⟨0, by omega⟩)) (a₂ := (⟨0, h0⟩, ⟨1, by omega⟩)) (by simp)
  simp at h

/-- All-characteristic double-echelon folded-Wronskian nullity bound. -/
theorem folded_wronskian_nullity_bound {F : Type*} [Field F] (P : FRSParams F)
    (V : Submodule F F[X]) (hV : V ≤ Polynomial.degreeLT F P.k)
    {d : ℕ} (hd : Module.finrank F V = d) (hd1 : 1 ≤ d) (hdk : d ≤ P.k) (hds : d ≤ P.s) :
    (P.s - d + 1) * ∑ α : P.D, Module.finrank F (frsLocalKer P.s P.γ (α : F) V) ≤
      d * (P.k - d) := by
  have : FiniteDimensional F V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨v, e, he_mono, he_lt, hvV, hv_monic, hv_deg, hv_li⟩ :=
    exists_echelon_basis_desc d P.k V hV hd
  let L : Fin d → F[X] →ₗ[F] F[X] := fun j => compScaleLinearMap (P.γ ^ (j : ℕ))
  let E := ∑ u : Fin d, e u
  have hW_deg_coeff : (foldedWronskianMat P.γ v).det.natDegree ≤ E ∧
      (foldedWronskianMat P.γ v).det.coeff E =
        (Matrix.vandermonde (fun u : Fin d => P.γ ^ e u)).det := by
    rw [← Matrix.det_transpose (Matrix.vandermonde _)]
    refine natDegree_det_le_and_coeff_eq _ _ E fun π => ?_
    have hprod := Cslib.ForMathlib.Polynomial.natDegree_prod_le_and_coeff_sum univ
      (fun u : Fin d => foldedWronskianMat P.γ v (π u) u) e
      (fun u _ => (natDegree_comp_C_mul_X_le _ _).trans (le_of_eq (hv_deg u)))
    exact ⟨hprod.1, hprod.2.trans (prod_congr rfl fun u _ => by
      simp only [foldedWronskianMat, compScaleLinearMap, Matrix.of_apply, LinearMap.coe_mk,
        AddHom.coe_mk, coeff_comp_C_mul_X, ← hv_deg u, coeff_natDegree, (hv_monic u).leadingCoeff,
        one_mul, Matrix.transpose_apply, Matrix.vandermonde_apply, ← pow_mul]
      rw [mul_comm])⟩
  have hW_ne : (foldedWronskianMat P.γ v).det ≠ 0 := fun h0 =>
    Matrix.det_vandermonde_ne_zero_iff.2 (fun _ _ hij => he_mono.injective <| congrArg Fin.val <|
      P.hpow (a₁ := ⟨e _, he_lt _⟩) (a₂ := ⟨e _, he_lt _⟩) hij)
      (by rw [← hW_deg_coeff.2, h0, coeff_zero])
  have hX_dvd : X ^ (d.choose 2) ∣ (foldedWronskianMat P.γ v).det := by
    obtain ⟨w, b, hb_mono, hwV, _, hw_tdeg, hw_li⟩ := exists_echelon_basis_asc d P.k V hV hd
    exact dvd_det_linearMap_matrix_of_basis L V hd v w hvV hwV hv_li hw_li <|
      (pow_dvd_pow X <| Cslib.ForMathlib.Fin.sum_val_eq_choose_two d ▸ sum_le_sum fun u _ =>
        strictMono_ge_val b hb_mono u).trans <| prod_pow_eq_pow_sum univ b (X : F[X]) ▸
        prod_dvd_det_of_col_dvd (foldedWronskianMat P.γ w) (fun u => X ^ (b u)) fun j u => by
          obtain ⟨q, hq⟩ := (X_pow_dvd_iff (f := w u) (n := b u)).2 fun n hn =>
            coeff_eq_zero_of_lt_natTrailingDegree (hw_tdeg u ▸ hn)
          exact ⟨C (P.γ ^ (j : ℕ)) ^ b u * q.comp (C (P.γ ^ (j : ℕ)) * X), by
            simp only [foldedWronskianMat, compScaleLinearMap, Matrix.of_apply, LinearMap.coe_mk,
              AddHom.coe_mk, hq, mul_comp, pow_comp, X_comp, mul_pow]
            ring⟩
  have hdeg_le := sum_mul_le_natDegree_of_coprime_pow_dvd
    (foldedWronskianMat P.γ v).det (X ^ (d.choose 2)) hW_ne (monic_X_pow _)
    (fun α : P.D => ∏ m ∈ range (P.s - d + 1), (X - C (P.γ ^ m * (α : F))))
    (fun α => Module.finrank F (frsLocalKer P.s P.γ (α : F) V)) (P.s - d + 1)
    (fun α => (monic_and_natDegree_prod_X_sub_C (P.s - d + 1) (fun m => P.γ ^ m * (α : F))).1)
    (fun α => (monic_and_natDegree_prod_X_sub_C (P.s - d + 1) (fun m => P.γ ^ m * (α : F))).2)
    (fun α β hne => IsCoprime.prod_left fun m1 hm1 => IsCoprime.prod_right fun m2 hm2 =>
      isCoprime_X_sub_C_of_ne fun heq => hne <| congrArg Prod.fst <| P.horb
        (a₁ := (α, ⟨m1, by rw [mem_range] at hm1; omega⟩))
        (a₂ := (β, ⟨m2, by rw [mem_range] at hm2; omega⟩)) heq)
    (fun α => IsCoprime.pow_left <| IsCoprime.prod_right fun m _ => by
      simpa only [map_zero, sub_zero] using isCoprime_X_sub_C_of_ne
        (mul_ne_zero (pow_ne_zero m P.hγ) fun h0 => P.hzero (h0 ▸ α.property)).symm)
    hX_dvd fun α => pow_finrank_dvd_det_of_forall_mem_dvd L V hd v hvV hv_li
      (frsLocalKer P.s P.γ (α : F) V) _ fun x hxK j => prod_dvd_of_coprime
        (fun m1 hm1 m2 hm2 hne => isCoprime_X_sub_C_of_ne fun heq => hne <|
          congrArg (fun p : P.D × Fin P.s => (p.snd : ℕ)) <| P.horb
            (a₁ := (α, ⟨m1, by rw [mem_coe, mem_range] at hm1; omega⟩))
            (a₂ := (α, ⟨m2, by rw [mem_coe, mem_range] at hm2; omega⟩)) heq)
        fun m hm => dvd_iff_isRoot.2 <| by
          simpa only [IsRoot.def, L, compScaleLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
            eval_comp, eval_mul, eval_C, eval_X, ← mul_assoc, ← pow_add, frsEval, Pi.zero_apply]
            using congrFun hxK ⟨(j : ℕ) + m, by rw [mem_range] at hm; omega⟩
  rw [natDegree_X_pow] at hdeg_le
  have := hdeg_le.trans (hW_deg_coeff.1.trans (sum_strictMono_lt_le e he_mono he_lt hdk))
  omega

/-! ### Exact Tightness at `k = s + 1` -/

/-- `d` linearly independent block-vanishing polynomials of degree `s` when `P.k = P.s + 1`. -/
theorem exists_tight_frs_polys {F : Type*} [Field F] (P : FRSParams F)
    (hk : P.k = P.s + 1) {d : ℕ} (hd1 : 1 ≤ d) (hds : d ≤ P.s) (hdn : d ≤ P.D.card) :
    ∃ (α : Fin d → P.D) (v : Fin d → F[X]),
      Function.Injective α ∧
      (∀ i, v i = ∏ j ∈ Finset.range P.s, (Polynomial.X - Polynomial.C (P.γ ^ j * (α i : F)))) ∧
      (∀ i, v i ∈ Polynomial.degreeLT F P.k) ∧
      (∀ i, (v i).Monic) ∧ (∀ i, (v i).natDegree = P.s) ∧
      LinearIndependent F v := by
  let Ps : F[X] := ∏ j ∈ range P.s, (X - C (P.γ ^ j))
  have hc_ne := qbinom_prod_coeff_ne_zero (hd1.trans hds) P.γ P.hγ fun i j hij =>
    Fin.ext <| congrArg (Fin.val (n := P.k)) <|
      P.hpow (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) hij
  obtain ⟨α⟩ := Function.Embedding.nonempty_of_card_le (α := Fin d) (β := P.D) (by simpa using hdn)
  let v : Fin d → F[X] := fun i => ∏ j ∈ range P.s, (X - C (P.γ ^ j * (α i : F)))
  have hv_md (i : Fin d) := monic_and_natDegree_prod_X_sub_C P.s (fun j => P.γ ^ j * (α i : F))
  have hv_coeff (i : Fin d) (m : ℕ) (hm : m ≤ P.s) :
      (v i).coeff (P.s - m) = Ps.coeff (P.s - m) * (α i : F) ^ m := by
    have hα0 : (α i : F) ≠ 0 := fun h0 => P.hzero (h0 ▸ (α i).property)
    rw [show v i = C ((α i : F) ^ P.s) * Ps.comp (C ((α i : F)⁻¹) * X) from by
        rw [show C ((α i : F) ^ P.s) = ∏ _j ∈ range P.s, C (α i : F) by simp]
        simp only [v, Ps, Polynomial.prod_comp, sub_comp, C_comp, X_comp, ← prod_mul_distrib]
        exact prod_congr rfl fun j _ => by
          rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hα0, map_one, one_mul, ← map_mul,
            mul_comm (α i : F)],
      coeff_C_mul, coeff_comp_C_mul_X, mul_left_comm]
    congr 1
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ hα0), ← pow_add, Nat.add_sub_cancel' hm]
  have hv_li : LinearIndependent F v := Fintype.linearIndependent_iff.2 fun c hc =>
    congrFun <| Matrix.eq_zero_of_mulVec_eq_zero
      ((Matrix.det_transpose (Matrix.vandermonde fun i : Fin d => (α i : F))).symm ▸
        Matrix.det_vandermonde_ne_zero_iff.2 fun _ _ hij =>
          α.injective (Subtype.ext hij)) <| funext fun m => by
      have hcm := congrArg (·.coeff (P.s - (m : ℕ))) hc
      rw [finsetSum_coeff, coeff_zero,
        show ∑ i : Fin d, (c i • v i).coeff (P.s - (m : ℕ)) =
            Ps.coeff (P.s - (m : ℕ)) * ∑ i : Fin d, (α i : F) ^ (m : ℕ) * c i by
          sum_ring [smul_eq_C_mul, coeff_C_mul, fun i => hv_coeff i m (by omega)]] at hcm
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Pi.zero_apply] using (mul_eq_zero.mp hcm).resolve_left (hc_ne m (by omega))
  exact ⟨α, v, α.injective, fun _ => rfl, fun i => mem_degreeLT.2 <|
      (degree_eq_natDegree (hv_md i).1.ne_zero).trans_lt <|
        (hv_md i).2.symm ▸ hk.symm ▸ Nat.cast_lt.2 (Nat.lt_succ_self P.s),
    fun i => (hv_md i).1, fun i => (hv_md i).2, hv_li⟩

/-- Exact tightness of the folded-Wronskian bound at `k = s + 1`. -/
theorem folded_wronskian_nullity_tight {F : Type*} [Field F] (P : FRSParams F)
    (hk : P.k = P.s + 1) {d : ℕ} (hd1 : 1 ≤ d) (hds : d ≤ P.s) (hdn : d ≤ P.D.card) :
    ∃ V : Submodule F F[X], V ≤ Polynomial.degreeLT F P.k ∧ Module.finrank F V = d ∧
      ∑ α : P.D, Module.finrank F (frsLocalKer P.s P.γ (α : F) V) = d := by
  classical
  obtain ⟨α, v, hα_inj, hv_def, hv_lt, hv_monic, _, hv_li⟩ :=
    exists_tight_frs_polys P hk hd1 hds hdn
  let V := Submodule.span F (Set.range v)
  have hV_le : V ≤ degreeLT F P.k := Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hv_lt i)
  have hV_dim : Module.finrank F V = d := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have : FiniteDimensional F V := FiniteDimensional.of_finrank_pos (by omega)
  have hle_bnd := folded_wronskian_nullity_bound P V hV_le hV_dim hd1 (by omega) hds
  refine ⟨V, hV_le, hV_dim, le_antisymm (Nat.le_of_mul_le_mul_left
    (by rwa [show P.k - d = P.s - d + 1 by omega, mul_comm d] at hle_bnd) (by omega)) <|
    (show d = ∑ _i : Fin d, 1 by simp).trans_le <|
      (sum_le_sum (g := fun i => Module.finrank F (frsLocalKer P.s P.γ (α i : F) V)) fun i _ =>
        one_le_finrank_of_exists_ne_zero (x := ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩)
          (funext fun j => by
            simp only [frsEval, Pi.zero_apply, hv_def i, eval_prod]
            exact prod_eq_zero (mem_range.2 j.isLt) (by simp))
          fun h0 => (hv_monic i).ne_zero (congrArg Subtype.val h0)).trans <|
        (sum_image (s := univ)
            (f := fun β : P.D => Module.finrank F (frsLocalKer P.s P.γ (β : F) V))
            fun _ _ _ _ h => hα_inj h).symm.trans_le
          (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)⟩

end Cslib.Code.FoldedRSProximityGaps
