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
  have hpow_split : Polynomial.C (γ ^ s) = Polynomial.C (γ ^ (s - 1)) * Polynomial.C γ := by
    rw [← map_mul, ← pow_succ, Nat.sub_add_cancel hs]
  have hid : (Polynomial.X - Polynomial.C (γ ^ (s - 1))) * Ps.comp (Polynomial.C γ * Polynomial.X) =
      Polynomial.C (γ ^ (s - 1)) * (Polynomial.C γ * Polynomial.X - 1) * Ps := by
    refine mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hγ) ?_
    calc Polynomial.C γ *
          ((Polynomial.X - Polynomial.C (γ ^ (s - 1))) * Ps.comp (Polynomial.C γ * Polynomial.X))
        = (Polynomial.C γ * Polynomial.X - Polynomial.C (γ ^ s)) *
            ∏ j ∈ Finset.range s, (Polynomial.C γ * Polynomial.X - Polynomial.C (γ ^ j)) := by
          simp only [Ps, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp,
            Polynomial.C_comp, ← mul_assoc]
          rw [hpow_split]
          ring
      _ = (∏ j ∈ Finset.range s, (Polynomial.C γ * Polynomial.X - Polynomial.C (γ ^ (j + 1)))) *
            (Polynomial.C γ * Polynomial.X - 1) := by
          rw [mul_comm, ← Finset.prod_range_succ, Finset.prod_range_succ', pow_zero, map_one]
      _ = Polynomial.C γ *
            (Polynomial.C (γ ^ (s - 1)) * (Polynomial.C γ * Polynomial.X - 1) * Ps) := by
          have hfact : ∏ j ∈ Finset.range s,
              (Polynomial.C γ * Polynomial.X - Polynomial.C (γ ^ (j + 1))) =
              Polynomial.C (γ ^ s) * Ps := by
            rw [show Polynomial.C (γ ^ s) = ∏ _j ∈ Finset.range s, Polynomial.C γ by
                simp only [Finset.prod_const, Finset.card_range, map_pow],
              ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun j _ => by rw [pow_succ, map_mul]; ring
          rw [hfact, hpow_split]
          ring
  intro m
  induction m with
  | zero =>
    intro _
    rw [Nat.sub_zero, ← hPs_deg, Polynomial.coeff_natDegree, hPs_monic.leadingCoeff]
    exact one_ne_zero
  | succ m ih =>
    intro hms hc0
    have hpos : s - m = (s - (m + 1)) + 1 := by omega
    have hcoeff := congrArg (fun p : F[X] => p.coeff (s - m)) hid
    rw [show Polynomial.C (γ ^ (s - 1)) * (Polynomial.C γ * Polynomial.X - 1) * Ps =
        Polynomial.C (γ ^ s) * (Polynomial.X * Ps) - Polynomial.C (γ ^ (s - 1)) * Ps by
        rw [hpow_split]
        ring,
      sub_mul, Polynomial.coeff_sub, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, hpos, Polynomial.coeff_X_mul,
      Polynomial.coeff_X_mul, ← hpos, coeff_comp_C_mul_X, coeff_comp_C_mul_X, hc0] at hcoeff
    have hdiff_ne : 1 - γ ^ (s - m) ≠ 0 := fun h0 => Nat.sub_ne_zero_of_lt hms <|
      congrArg Fin.val <| hpow (a₁ := ⟨s - m, by omega⟩) (a₂ := ⟨0, by omega⟩)
        (by simpa only [pow_zero] using (sub_eq_zero.mp h0).symm)
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero (s - 1) hγ) hdiff_ne) (ih (by omega))
      (by linear_combination hcoeff)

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
    refine natDegree_det_le_and_coeff_eq (foldedWronskianMat P.γ v)
      (Matrix.vandermonde (fun u : Fin d => P.γ ^ e u))ᵀ E fun π => ?_
    have hprod := Cslib.ForMathlib.Polynomial.natDegree_prod_le_and_coeff_sum Finset.univ
      (fun u : Fin d => foldedWronskianMat P.γ v (π u) u) e
      (fun u _ => (natDegree_comp_C_mul_X_le _ _).trans (le_of_eq (hv_deg u)))
    refine ⟨hprod.1, hprod.2.trans (Finset.prod_congr rfl fun u _ => ?_)⟩
    simp only [foldedWronskianMat, compScaleLinearMap, Matrix.of_apply, LinearMap.coe_mk,
      AddHom.coe_mk, coeff_comp_C_mul_X, ← hv_deg u, Polynomial.coeff_natDegree,
      (hv_monic u).leadingCoeff, one_mul, Matrix.transpose_apply, Matrix.vandermonde_apply,
      ← pow_mul]
    rw [mul_comm]
  have hW_ne : (foldedWronskianMat P.γ v).det ≠ 0 := fun h0 =>
    Matrix.det_vandermonde_ne_zero_iff.2 (fun _ _ hij => he_mono.injective <| congrArg Fin.val <|
      P.hpow (a₁ := ⟨e _, he_lt _⟩) (a₂ := ⟨e _, he_lt _⟩) hij)
      (by rw [← hW_deg_coeff.2, h0, Polynomial.coeff_zero])
  have hX_dvd : Polynomial.X ^ (d.choose 2) ∣ (foldedWronskianMat P.γ v).det := by
    obtain ⟨w, b, hb_mono, hwV, _, hw_tdeg, hw_li⟩ := exists_echelon_basis_asc d P.k V hV hd
    have hdvd_w : (∏ u : Fin d, Polynomial.X ^ (b u)) ∣ (foldedWronskianMat P.γ w).det :=
      prod_dvd_det_of_col_dvd _ _ fun j u => by
        obtain ⟨q, hq⟩ := (Polynomial.X_pow_dvd_iff (f := w u) (n := b u)).2 fun n hn =>
          Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hw_tdeg u ▸ hn)
        exact ⟨Polynomial.C (P.γ ^ (j : ℕ)) ^ b u *
          q.comp (Polynomial.C (P.γ ^ (j : ℕ)) * Polynomial.X), by
          simp only [foldedWronskianMat, compScaleLinearMap, Matrix.of_apply, LinearMap.coe_mk,
            AddHom.coe_mk, hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow]
          ring⟩
    exact dvd_det_linearMap_matrix_of_basis L V hd v w hvV hwV hv_li hw_li <|
      (pow_dvd_pow Polynomial.X <| sum_fin_val_eq_choose_two d ▸ Finset.sum_le_sum fun u _ =>
        strictMono_ge_val b hb_mono u).trans
        (Finset.prod_pow_eq_pow_sum Finset.univ b (Polynomial.X : F[X]) ▸ hdvd_w)
  let Ppoly : P.D → F[X] := fun α =>
    ∏ m ∈ Finset.range (P.s - d + 1), (Polynomial.X - Polynomial.C (P.γ ^ m * (α : F)))
  have hPpoly_md α := monic_and_natDegree_prod_X_sub_C (P.s - d + 1) (fun m => P.γ ^ m * (α : F))
  have hdeg_le := sum_mul_le_natDegree_of_coprime_pow_dvd
    (foldedWronskianMat P.γ v).det (Polynomial.X ^ (d.choose 2)) hW_ne (Polynomial.monic_X_pow _)
    Ppoly (fun α => Module.finrank F (frsLocalKer P.s P.γ (α : F) V)) (P.s - d + 1)
    (fun α => (hPpoly_md α).1) (fun α => (hPpoly_md α).2)
    (fun α β hne => IsCoprime.prod_left fun m1 hm1 => IsCoprime.prod_right fun m2 hm2 =>
      isCoprime_X_sub_C_of_ne fun heq => hne <| congrArg Prod.fst <| P.horb
        (a₁ := (α, ⟨m1, by rw [Finset.mem_range] at hm1; omega⟩))
        (a₂ := (β, ⟨m2, by rw [Finset.mem_range] at hm2; omega⟩)) heq)
    (fun α => IsCoprime.pow_left <| IsCoprime.prod_right fun m _ => by
      simpa only [map_zero, sub_zero] using isCoprime_X_sub_C_of_ne
        (mul_ne_zero (pow_ne_zero m P.hγ) fun h0 => P.hzero (h0 ▸ α.property)).symm)
    hX_dvd
    (fun α => pow_finrank_dvd_det_of_forall_mem_dvd L V hd v hvV hv_li
      (frsLocalKer P.s P.γ (α : F) V) (Ppoly α) fun x hxK j =>
      Finset.prod_dvd_of_coprime
        (fun m1 hm1 m2 hm2 hne => isCoprime_X_sub_C_of_ne fun heq => hne <|
          congrArg (fun p : P.D × Fin P.s => (p.snd : ℕ)) <| P.horb
            (a₁ := (α, ⟨m1, by rw [Finset.mem_coe, Finset.mem_range] at hm1; omega⟩))
            (a₂ := (α, ⟨m2, by rw [Finset.mem_coe, Finset.mem_range] at hm2; omega⟩)) heq)
        (fun m hm => Polynomial.dvd_iff_isRoot.2 <| by
          simpa only [Polynomial.IsRoot.def, L, compScaleLinearMap, LinearMap.coe_mk, AddHom.coe_mk,
            Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
            ← mul_assoc, ← pow_add, frsEval, Pi.zero_apply] using
              congrFun hxK ⟨(j : ℕ) + m, by rw [Finset.mem_range] at hm; omega⟩))
  rw [Polynomial.natDegree_X_pow] at hdeg_le
  have hfinal := hdeg_le.trans (hW_deg_coeff.1.trans (sum_strictMono_lt_le e he_mono he_lt hdk))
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
  have hpow' : Function.Injective (fun i : Fin (P.s + 1) => P.γ ^ (i : ℕ)) := fun i j hij =>
    Fin.ext <| congrArg (Fin.val (n := P.k)) <|
      P.hpow (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) hij
  let Ps : F[X] := ∏ j ∈ Finset.range P.s, (Polynomial.X - Polynomial.C (P.γ ^ j))
  have hc_ne := qbinom_prod_coeff_ne_zero (hd1.trans hds) P.γ P.hγ hpow'
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hdn
  let eS : Fin d ≃ S := (S.equivFin.trans (finCongr hS_card)).symm
  let α : Fin d → P.D := fun i => ⟨(eS i).val, hS_sub (eS i).property⟩
  have hα_inj : Function.Injective α := fun _ _ hij =>
    eS.injective (Subtype.ext (by simpa only [α] using congrArg Subtype.val hij))
  have hα_ne0 (i : Fin d) : (α i : F) ≠ 0 := fun h0 => P.hzero (h0 ▸ (α i).property)
  let v : Fin d → F[X] := fun i =>
    ∏ j ∈ Finset.range P.s, (Polynomial.X - Polynomial.C (P.γ ^ j * (α i : F)))
  have hv_md (i : Fin d) := monic_and_natDegree_prod_X_sub_C P.s (fun j => P.γ ^ j * (α i : F))
  have hv_coeff (i : Fin d) (m : ℕ) (hm : m ≤ P.s) :
      (v i).coeff (P.s - m) = Ps.coeff (P.s - m) * (α i : F) ^ m := by
    have hv_eq : v i = Polynomial.C ((α i : F) ^ P.s) *
        Ps.comp (Polynomial.C ((α i : F)⁻¹) * Polynomial.X) := by
      rw [show Polynomial.C ((α i : F) ^ P.s) = ∏ _j ∈ Finset.range P.s, Polynomial.C (α i : F) by
          simp only [Finset.prod_const, Finset.card_range, map_pow]]
      simp only [v, Ps, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.C_comp,
        Polynomial.X_comp, ← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ => by
        rw [mul_sub, ← mul_assoc, ← map_mul, mul_inv_cancel₀ (hα_ne0 i), map_one, one_mul,
          ← map_mul, mul_comm (α i : F)]
    rw [hv_eq, Polynomial.coeff_C_mul, coeff_comp_C_mul_X, mul_left_comm]
    congr 1
    rw [inv_pow, mul_inv_eq_iff_eq_mul₀ (pow_ne_zero _ (hα_ne0 i)), ← pow_add,
      Nat.add_sub_cancel' hm]
  have hv_li : LinearIndependent F v := Fintype.linearIndependent_iff.2 fun c hc =>
    congrFun <| Matrix.eq_zero_of_mulVec_eq_zero
      (by rw [Matrix.det_transpose, Matrix.det_vandermonde_ne_zero_iff]
          exact fun _ _ hij => hα_inj (Subtype.ext hij)) <| funext fun m => by
      have hcm := congrArg (fun p : F[X] => p.coeff (P.s - (m : ℕ))) hc
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero,
        show ∑ i : Fin d, (c i • v i).coeff (P.s - (m : ℕ)) =
            Ps.coeff (P.s - (m : ℕ)) * ∑ i : Fin d, (α i : F) ^ (m : ℕ) * c i by
          sum_ring [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
            fun i => hv_coeff i m (by omega)]] at hcm
      simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Pi.zero_apply] using (mul_eq_zero.mp hcm).resolve_left (hc_ne m (by omega))
  exact ⟨α, v, hα_inj, fun _ => rfl, fun i => Polynomial.mem_degreeLT.2 <| by
      rw [Polynomial.degree_eq_natDegree (hv_md i).1.ne_zero, (hv_md i).2, hk]
      exact_mod_cast Nat.lt_succ_self P.s,
    fun i => (hv_md i).1, fun i => (hv_md i).2, hv_li⟩

/-- Exact tightness of the folded-Wronskian bound at `k = s + 1`. -/
theorem folded_wronskian_nullity_tight {F : Type*} [Field F] (P : FRSParams F)
    (hk : P.k = P.s + 1) {d : ℕ} (hd1 : 1 ≤ d) (hds : d ≤ P.s) (hdn : d ≤ P.D.card) :
    ∃ V : Submodule F F[X], V ≤ Polynomial.degreeLT F P.k ∧ Module.finrank F V = d ∧
      ∑ α : P.D, Module.finrank F (frsLocalKer P.s P.γ (α : F) V) = d := by
  classical
  obtain ⟨α, v, hα_inj, hv_def, hv_lt, hv_monic, _, hv_li⟩ :=
    exists_tight_frs_polys P hk hd1 hds hdn
  let V : Submodule F F[X] := Submodule.span F (Set.range v)
  have hV_le : V ≤ Polynomial.degreeLT F P.k :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hv_lt i)
  have hV_dim : Module.finrank F V = d := by rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have : FiniteDimensional F V := FiniteDimensional.of_finrank_pos (by omega)
  have hge : d ≤ ∑ β : P.D, Module.finrank F (frsLocalKer P.s P.γ (β : F) V) :=
    (show d = ∑ _i : Fin d, 1 by simp).trans_le <|
      (Finset.sum_le_sum (g := fun i => Module.finrank F (frsLocalKer P.s P.γ (α i : F) V))
        fun i _ => one_le_finrank_of_exists_ne_zero
          (x := ⟨v i, Submodule.subset_span ⟨i, rfl⟩⟩)
          (funext fun j => by
            simp only [frsEval, Pi.zero_apply, hv_def i, Polynomial.eval_prod]
            exact Finset.prod_eq_zero (Finset.mem_range.mpr j.isLt) (by simp))
          fun h0 => (hv_monic i).ne_zero (congrArg Subtype.val h0)).trans <|
        (Finset.sum_image (s := Finset.univ)
            (f := fun β : P.D => Module.finrank F (frsLocalKer P.s P.γ (β : F) V))
            fun _ _ _ _ h => hα_inj h).symm.trans_le
          (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have hle_bnd := folded_wronskian_nullity_bound P V hV_le hV_dim hd1 (by omega) hds
  exact ⟨V, hV_le, hV_dim, le_antisymm
    (Nat.le_of_mul_le_mul_left
      (by rwa [show P.k - d = P.s - d + 1 by omega, mul_comm d] at hle_bnd) (by omega)) hge⟩

end Cslib.Code.FoldedRSProximityGaps
