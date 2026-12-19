/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs

import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Echelon
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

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
    (p.comp (Polynomial.C a * Polynomial.X)).natDegree ≤ p.natDegree := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro n hn
  rw [coeff_comp_C_mul_X, Polynomial.coeff_eq_zero_of_natDegree_lt hn, zero_mul]

/-- For `k = s + 1`, all coefficients of `∏_{j < s} (X - γ^j)` are nonzero. -/
private theorem qbinom_prod_coeff_ne_zero {F : Type*} [Field F] {s : ℕ} (hs : 1 ≤ s)
    (γ : F) (hγ : γ ≠ 0) (hpow : Function.Injective (fun i : Fin (s + 1) => γ ^ (i : ℕ))) :
    let Ps : F[X] := ∏ j ∈ Finset.range s, (Polynomial.X - Polynomial.C (γ ^ j))
    ∀ m ≤ s, Ps.coeff (s - m) ≠ 0 := by
  intro Ps
  obtain ⟨hPs_monic, hPs_deg⟩ := monic_and_natDegree_prod_X_sub_C s (fun j => γ ^ j)
  have hpow_split : Polynomial.C (γ ^ s) = Polynomial.C (γ ^ (s - 1)) * Polynomial.C γ := by
    have hs1 : s = (s - 1) + 1 := by omega
    conv_lhs => rw [hs1, pow_succ, map_mul]
  have hid : (Polynomial.X - Polynomial.C (γ ^ (s - 1))) * Ps.comp (Polynomial.C γ * Polynomial.X) =
      Polynomial.C (γ ^ (s - 1)) * (Polynomial.C γ * Polynomial.X - 1) * Ps := by
    have hLHS : Polynomial.C γ *
        ((Polynomial.X - Polynomial.C (γ ^ (s - 1))) * Ps.comp (Polynomial.C γ * Polynomial.X)) =
        ∏ j ∈ Finset.range (s + 1), (Polynomial.C γ * Polynomial.X - Polynomial.C (γ ^ j)) := by
      rw [Finset.prod_range_succ, mul_comm (∏ j ∈ Finset.range s, _)]
      have hcomp : Ps.comp (Polynomial.C γ * Polynomial.X) =
          ∏ j ∈ Finset.range s, (Polynomial.C γ * Polynomial.X - Polynomial.C (γ ^ j)) := by
        simp only [Ps, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.X_comp,
          Polynomial.C_comp]
      rw [hcomp, ← mul_assoc]
      congr 1
      rw [hpow_split]; ring
    have hRHS : Polynomial.C γ *
        (Polynomial.C (γ ^ (s - 1)) * (Polynomial.C γ * Polynomial.X - 1) * Ps) =
        ∏ j ∈ Finset.range (s + 1), (Polynomial.C γ * Polynomial.X - Polynomial.C (γ ^ j)) := by
      rw [Finset.prod_range_succ']
      simp only [pow_zero, map_one]
      have hfact : ∏ j ∈ Finset.range s,
          (Polynomial.C γ * Polynomial.X - Polynomial.C (γ ^ (j + 1))) =
          Polynomial.C (γ ^ s) * Ps := by
        have hpowC : Polynomial.C (γ ^ s) = ∏ _j ∈ Finset.range s, Polynomial.C γ := by
          rw [Finset.prod_const, Finset.card_range, map_pow]
        rw [hpowC]
        simp only [Ps, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro j _
        rw [pow_succ, mul_comm (γ ^ j) γ, map_mul]
        ring
      rw [hfact, hpow_split]; ring
    exact mul_left_cancel₀ (Polynomial.C_ne_zero.mpr hγ) (hLHS.trans hRHS.symm)
  intro m
  induction m with
  | zero =>
    intro _
    rw [Nat.sub_zero, ← hPs_deg, Polynomial.coeff_natDegree, hPs_monic.leadingCoeff]
    exact one_ne_zero
  | succ m ih =>
    intro hms
    have hpos : s - m = (s - (m + 1)) + 1 := by omega
    have hcoeff := congrArg (fun p : F[X] => p.coeff (s - m)) hid
    have hLHS_c : ((Polynomial.X - Polynomial.C (γ ^ (s - 1))) *
        Ps.comp (Polynomial.C γ * Polynomial.X)).coeff (s - m) =
        Ps.coeff (s - (m + 1)) * γ ^ (s - (m + 1)) -
        γ ^ (s - 1) * (Ps.coeff (s - m) * γ ^ (s - m)) := by
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, coeff_comp_C_mul_X]
      congr 1
      rw [hpos, Polynomial.coeff_X_mul, coeff_comp_C_mul_X]
    have hRHS_c : (Polynomial.C (γ ^ (s - 1)) * (Polynomial.C γ * Polynomial.X - 1) * Ps).coeff
        (s - m) = γ ^ s * Ps.coeff (s - (m + 1)) - γ ^ (s - 1) * Ps.coeff (s - m) := by
      have hexp : Polynomial.C (γ ^ (s - 1)) * (Polynomial.C γ * Polynomial.X - 1) * Ps =
          Polynomial.C (γ ^ s) * (Polynomial.X * Ps) - Polynomial.C (γ ^ (s - 1)) * Ps := by
        rw [hpow_split]; ring
      rw [hexp, Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      congr 1
      rw [hpos, Polynomial.coeff_X_mul]
    rw [hLHS_c, hRHS_c] at hcoeff
    have hrel : γ ^ (s - (m + 1)) * (γ ^ (m + 1) - 1) * Ps.coeff (s - (m + 1)) =
        γ ^ (s - 1) * (1 - γ ^ (s - m)) * Ps.coeff (s - m) := by
      have hp1 : γ ^ (s - (m + 1)) * γ ^ (m + 1) = γ ^ s := by
        rw [← pow_add, Nat.sub_add_cancel hms]
      linear_combination -hcoeff + Ps.coeff (s - (m + 1)) * hp1
    have hcm_ne : Ps.coeff (s - m) ≠ 0 := ih (by omega)
    have hdiff_ne : 1 - γ ^ (s - m) ≠ 0 := by
      intro h0
      have heq : γ ^ (s - m) = γ ^ 0 := by rw [pow_zero]; exact (sub_eq_zero.mp h0).symm
      have hinj := hpow (a₁ := ⟨s - m, by omega⟩) (a₂ := ⟨0, by omega⟩) heq
      have hval := congrArg Fin.val hinj
      simp only at hval
      omega
    have hRHS_ne : γ ^ (s - 1) * (1 - γ ^ (s - m)) * Ps.coeff (s - m) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero _ hγ) hdiff_ne) hcm_ne
    intro hc0
    rw [hc0, mul_zero] at hrel
    exact hRHS_ne hrel.symm

/-! ### Orbit Injectivity and Folded-Wronskian Nullity Bound -/

/-- Orbit injectivity for `s ≥ 2` automatically forces `0 ∉ D`. -/
theorem orbit_injective_zero_not_mem {F : Type*} [Field F] {s : ℕ} (hs : 2 ≤ s)
    (γ : F) (D : Finset F)
    (horb : Function.Injective (fun p : D × Fin s => γ ^ (p.snd : ℕ) * (p.fst : F))) :
    (0 : F) ∉ D := by
  intro h0
  have h := horb (a₁ := (⟨0, h0⟩, ⟨0, by omega⟩)) (a₂ := (⟨0, h0⟩, ⟨1, by omega⟩)) (by simp)
  have h2 := congrArg (fun p : D × Fin s => (p.snd : ℕ)) h
  simp at h2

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
    have hdet := natDegree_det_le_and_coeff_eq (foldedWronskianMat P.γ v)
      (Matrix.vandermonde (fun u : Fin d => P.γ ^ e u))ᵀ E fun π => by
      have hprod := natDegree_prod_le_and_coeff_sum Finset.univ
        (fun u : Fin d => foldedWronskianMat P.γ v (π u) u) e
        (fun u _ => (natDegree_comp_C_mul_X_le _ _).trans (le_of_eq (hv_deg u)))
      refine ⟨hprod.left, ?_⟩
      rw [hprod.right]
      apply Finset.prod_congr rfl
      intro u _
      simp only [foldedWronskianMat, compScaleLinearMap, Matrix.of_apply, LinearMap.coe_mk,
        AddHom.coe_mk, coeff_comp_C_mul_X, ← hv_deg u, Polynomial.coeff_natDegree,
        (hv_monic u).leadingCoeff, one_mul, Matrix.transpose_apply, Matrix.vandermonde_apply]
      rw [← pow_mul, mul_comm, pow_mul]
    rwa [Matrix.det_transpose] at hdet
  have hW_ne : (foldedWronskianMat P.γ v).det ≠ 0 := by
    intro h0
    have hcoeff0 : (foldedWronskianMat P.γ v).det.coeff E = 0 := by rw [h0, Polynomial.coeff_zero]
    rw [hW_deg_coeff.right, Matrix.det_vandermonde] at hcoeff0
    rw [Finset.prod_eq_zero_iff] at hcoeff0
    rcases hcoeff0 with ⟨i, _, hi⟩
    rw [Finset.prod_eq_zero_iff] at hi
    rcases hi with ⟨j, hj, hij⟩
    have heq : P.γ ^ e j = P.γ ^ e i := sub_eq_zero.mp hij
    have he_eq : e j = e i := congrArg Fin.val <|
      P.hpow (a₁ := ⟨e j, he_lt j⟩) (a₂ := ⟨e i, he_lt i⟩) heq
    exact ne_of_gt (he_mono (Finset.mem_Ioi.mp hj)) he_eq
  have hE_le : E ≤ d * (P.k - d) + d.choose 2 := sum_strictMono_lt_le e he_mono he_lt hdk
  have hX_dvd : Polynomial.X ^ (d.choose 2) ∣ (foldedWronskianMat P.γ v).det := by
    obtain ⟨w, b, hb_mono, hwV, _, hw_tdeg, hw_li⟩ := exists_echelon_basis_asc d P.k V hV hd
    have hdvd_w : (∏ u : Fin d, Polynomial.X ^ (b u)) ∣ (foldedWronskianMat P.γ w).det := by
      apply prod_dvd_det_of_col_dvd
      intro j u
      have hXb : Polynomial.X ^ (b u) ∣ w u := by
        rw [Polynomial.X_pow_dvd_iff]
        intro n hn
        exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree (hw_tdeg u ▸ hn)
      rcases hXb with ⟨q, hq⟩
      simp only [foldedWronskianMat, compScaleLinearMap, Matrix.of_apply, LinearMap.coe_mk,
        AddHom.coe_mk, hq, Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp, mul_pow]
      refine ⟨Polynomial.C (P.γ ^ (j : ℕ)) ^ b u *
        q.comp (Polynomial.C (P.γ ^ (j : ℕ)) * Polynomial.X), ?_⟩
      ring
    rw [Finset.prod_pow_eq_pow_sum] at hdvd_w
    have hsum_ge : d.choose 2 ≤ ∑ u : Fin d, b u := by
      rw [← sum_fin_val_eq_choose_two d]
      exact Finset.sum_le_sum fun u _ => strictMono_ge_val b hb_mono u
    exact dvd_det_linearMap_matrix_of_basis L V hd v w hvV hwV hv_li hw_li
      ((pow_dvd_pow Polynomial.X hsum_ge).trans hdvd_w)
  let Ppoly : P.D → F[X] := fun α =>
    ∏ m ∈ Finset.range (P.s - d + 1), (Polynomial.X - Polynomial.C (P.γ ^ m * (α : F)))
  have hPpoly_md : ∀ α : P.D, (Ppoly α).Monic ∧ (Ppoly α).natDegree = P.s - d + 1 := fun α =>
    monic_and_natDegree_prod_X_sub_C (P.s - d + 1) (fun m => P.γ ^ m * (α : F))
  have hP_dvd : ∀ α : P.D,
      (Ppoly α) ^ Module.finrank F (frsLocalKer P.s P.γ (α : F) V) ∣
        (foldedWronskianMat P.γ v).det := fun α =>
    pow_finrank_dvd_det_of_forall_mem_dvd L V hd v hvV hv_li (frsLocalKer P.s P.γ (α : F) V)
      (Ppoly α) fun x hxK j => by
      apply Finset.prod_dvd_of_coprime
      · intro m1 hm1 m2 hm2 hne
        apply isCoprime_X_sub_C_of_ne
        intro heq
        have hm1' : m1 < P.s := by rw [Finset.mem_coe, Finset.mem_range] at hm1; omega
        have hm2' : m2 < P.s := by rw [Finset.mem_coe, Finset.mem_range] at hm2; omega
        have hinj := P.horb (a₁ := (α, ⟨m1, hm1'⟩)) (a₂ := (α, ⟨m2, hm2'⟩)) heq
        exact hne (congrArg (fun p : P.D × Fin P.s => (p.snd : ℕ)) hinj)
      · intro m hm
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
        simp only [L, compScaleLinearMap, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_comp,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, ← mul_assoc, ← pow_add]
        have hjm : (j : ℕ) + m < P.s := by rw [Finset.mem_range] at hm; omega
        exact congrFun hxK ⟨(j : ℕ) + m, hjm⟩
  have hP_coprime : ∀ α β : P.D, α ≠ β → IsCoprime (Ppoly α) (Ppoly β) := fun α β hne =>
    IsCoprime.prod_left fun m1 hm1 => IsCoprime.prod_right fun m2 hm2 =>
      isCoprime_X_sub_C_of_ne fun heq => by
        have hm1' : m1 < P.s := by rw [Finset.mem_range] at hm1; omega
        have hm2' : m2 < P.s := by rw [Finset.mem_range] at hm2; omega
        exact hne (congrArg Prod.fst (P.horb (a₁ := (α, ⟨m1, hm1'⟩)) (a₂ := (β, ⟨m2, hm2'⟩)) heq))
  have hX_coprime : ∀ α : P.D, IsCoprime (Polynomial.X ^ (d.choose 2)) (Ppoly α) := fun α =>
    IsCoprime.pow_left <| IsCoprime.prod_right fun m _ => by
      have hroot : (0 : F) ≠ P.γ ^ m * (α : F) := by
        symm
        exact mul_ne_zero (pow_ne_zero m P.hγ) fun h0 => P.hzero (h0 ▸ α.property)
      simpa only [map_zero, sub_zero] using isCoprime_X_sub_C_of_ne hroot
  have hdeg_le := sum_mul_le_natDegree_of_coprime_pow_dvd
    (foldedWronskianMat P.γ v).det (Polynomial.X ^ (d.choose 2)) hW_ne (Polynomial.monic_X_pow _)
    Ppoly (fun α => Module.finrank F (frsLocalKer P.s P.γ (α : F) V)) (P.s - d + 1)
    (fun α => (hPpoly_md α).left) (fun α => (hPpoly_md α).right)
    hP_coprime hX_coprime hX_dvd hP_dvd
  rw [Polynomial.natDegree_X_pow] at hdeg_le
  have hfinal := hdeg_le.trans (hW_deg_coeff.left.trans hE_le)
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
  have _ := hd1
  have hpow' : Function.Injective (fun i : Fin (P.s + 1) => P.γ ^ (i : ℕ)) := by
    intro i j hij
    have h1 := P.hpow (a₁ := ⟨i, by omega⟩) (a₂ := ⟨j, by omega⟩) hij
    exact Fin.ext (by simpa only [Fin.val_mk] using congrArg Fin.val h1)
  let Ps : F[X] := ∏ j ∈ Finset.range P.s, (Polynomial.X - Polynomial.C (P.γ ^ j))
  have hc_ne : ∀ m ≤ P.s, Ps.coeff (P.s - m) ≠ 0 :=
    qbinom_prod_coeff_ne_zero P.hs P.γ P.hγ hpow'
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hdn
  let eS : Fin d ≃ S := (S.equivFin.trans (finCongr hS_card)).symm
  let α : Fin d → P.D := fun i => ⟨(eS i).val, hS_sub (eS i).property⟩
  have hα_inj : Function.Injective α := fun i j hij =>
    eS.injective (Subtype.ext (by simpa only [α] using congrArg Subtype.val hij))
  have hα_ne0 : ∀ i : Fin d, (α i : F) ≠ 0 := fun i h0 => P.hzero (h0 ▸ (α i).property)
  let v : Fin d → F[X] := fun i =>
    ∏ j ∈ Finset.range P.s, (Polynomial.X - Polynomial.C (P.γ ^ j * (α i : F)))
  have hv_md : ∀ i, (v i).Monic ∧ (v i).natDegree = P.s := fun i =>
    monic_and_natDegree_prod_X_sub_C P.s (fun j => P.γ ^ j * (α i : F))
  have hv_coeff : ∀ (i : Fin d) (m : ℕ), m ≤ P.s →
      (v i).coeff (P.s - m) = Ps.coeff (P.s - m) * (α i : F) ^ m := by
    intro i m hm
    have hv_eq : v i = Polynomial.C ((α i : F) ^ P.s) *
        Ps.comp (Polynomial.C ((α i : F)⁻¹) * Polynomial.X) := by
      have hpowC : Polynomial.C ((α i : F) ^ P.s) =
          ∏ _j ∈ Finset.range P.s, Polynomial.C (α i : F) := by
        rw [Finset.prod_const, Finset.card_range, map_pow]
      rw [hpowC]
      simp only [Ps, Polynomial.prod_comp, Polynomial.sub_comp, Polynomial.C_comp,
        Polynomial.X_comp, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro j _
      calc Polynomial.X - Polynomial.C (P.γ ^ j * (α i : F))
          = Polynomial.C (α i : F) * Polynomial.C (α i : F)⁻¹ * Polynomial.X -
            Polynomial.C (α i : F) * Polynomial.C (P.γ ^ j) := by
            rw [← map_mul, mul_inv_cancel₀ (hα_ne0 i), map_one, one_mul, ← map_mul,
              mul_comm (α i : F)]
        _ = Polynomial.C (α i : F) *
            (Polynomial.C (α i : F)⁻¹ * Polynomial.X - Polynomial.C (P.γ ^ j)) := by ring
    rw [hv_eq, Polynomial.coeff_C_mul, coeff_comp_C_mul_X]
    have hpow_mul : (α i : F) ^ P.s * ((α i : F)⁻¹) ^ (P.s - m) = (α i : F) ^ m := by
      have h1 : P.s = (P.s - m) + m := by omega
      calc (α i : F) ^ P.s * ((α i : F)⁻¹) ^ (P.s - m)
          = (α i : F) ^ (P.s - m) * (α i : F) ^ m * ((α i : F)⁻¹) ^ (P.s - m) := by
            rw [← pow_add, ← h1]
        _ = ((α i : F) * (α i : F)⁻¹) ^ (P.s - m) * (α i : F) ^ m := by rw [mul_pow]; ring
        _ = (α i : F) ^ m := by rw [mul_inv_cancel₀ (hα_ne0 i), one_pow, one_mul]
    calc (α i : F) ^ P.s * (Ps.coeff (P.s - m) * (α i : F)⁻¹ ^ (P.s - m))
        = Ps.coeff (P.s - m) * ((α i : F) ^ P.s * (α i : F)⁻¹ ^ (P.s - m)) := by ring
      _ = Ps.coeff (P.s - m) * (α i : F) ^ m := by rw [hpow_mul]
  have hv_li : LinearIndependent F v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hVmul : (Matrix.vandermonde (fun i : Fin d => (α i : F)))ᵀ *ᵥ c = 0 := by
      ext m
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
        Pi.zero_apply]
      have hcm := congrArg (fun p : F[X] => p.coeff (P.s - (m : ℕ))) hc
      rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcm
      have hfactor : ∑ i : Fin d, (c i • v i).coeff (P.s - (m : ℕ)) =
          Ps.coeff (P.s - (m : ℕ)) * ∑ i : Fin d, (α i : F) ^ (m : ℕ) * c i := by
        sum_ring [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul,
          fun i => hv_coeff i m (by omega)]
      rw [hfactor] at hcm
      exact (mul_eq_zero.mp hcm).resolve_left (hc_ne m (by omega))
    have hVdet : ((Matrix.vandermonde (fun i : Fin d => (α i : F)))ᵀ).det ≠ 0 := by
      rw [Matrix.det_transpose, Matrix.det_vandermonde]
      refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
      exact sub_ne_zero.mpr fun heq => ne_of_gt (Finset.mem_Ioi.mp hj) (hα_inj (Subtype.ext heq))
    exact fun i => congrFun (Matrix.eq_zero_of_mulVec_eq_zero hVdet hVmul) i
  have hv_lt : ∀ i, v i ∈ Polynomial.degreeLT F P.k := fun i => by
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree (hv_md i).left.ne_zero,
      (hv_md i).right, hk]
    exact_mod_cast Nat.lt_succ_self P.s
  exact ⟨α, v, hα_inj, fun _ => rfl, hv_lt, fun i => (hv_md i).left,
    fun i => (hv_md i).right, hv_li⟩

/-- Exact tightness of the folded-Wronskian bound at `k = s + 1`. -/
theorem folded_wronskian_nullity_tight {F : Type*} [Field F] (P : FRSParams F)
    (hk : P.k = P.s + 1) {d : ℕ} (hd1 : 1 ≤ d) (hds : d ≤ P.s) (hdn : d ≤ P.D.card) :
    ∃ V : Submodule F F[X], V ≤ Polynomial.degreeLT F P.k ∧ Module.finrank F V = d ∧
      ∑ α : P.D, Module.finrank F (frsLocalKer P.s P.γ (α : F) V) = d := by
  classical
  obtain ⟨α, v, hα_inj, hv_def, hv_lt, hv_monic, _, hv_li⟩ :=
    exists_tight_frs_polys P hk hd1 hds hdn
  let V : Submodule F F[X] := Submodule.span F (Set.range v)
  have hV_le : V ≤ Polynomial.degreeLT F P.k := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hv_lt i
  have hV_dim : Module.finrank F V = d := by
    rw [finrank_span_eq_card hv_li, Fintype.card_fin]
  have : FiniteDimensional F V := FiniteDimensional.of_finrank_pos (by omega)
  have hge : d ≤ ∑ β : P.D, Module.finrank F (frsLocalKer P.s P.γ (β : F) V) := by
    have hker_ge1 : ∀ i : Fin d, 1 ≤ Module.finrank F (frsLocalKer P.s P.γ (α i : F) V) := by
      intro i
      have hvV : v i ∈ V := Submodule.subset_span ⟨i, rfl⟩
      have hv_ker : (⟨v i, hvV⟩ : V) ∈ frsLocalKer P.s P.γ (α i : F) V := by
        ext j
        simp only [frsEval, Pi.zero_apply, hv_def i, Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_range.mpr j.isLt) (by simp)
      exact one_le_finrank_of_exists_ne_zero hv_ker fun h0 =>
        (hv_monic i).ne_zero (congrArg Subtype.val h0)
    calc d = ∑ _i : Fin d, 1 := by simp
      _ ≤ ∑ i : Fin d, Module.finrank F (frsLocalKer P.s P.γ (α i : F) V) :=
          Finset.sum_le_sum fun i _ => hker_ge1 i
      _ = ∑ β ∈ Finset.univ.image α, Module.finrank F (frsLocalKer P.s P.γ (β : F) V) := by
          rw [Finset.sum_image fun _ _ _ _ h => hα_inj h]
      _ ≤ ∑ β : P.D, Module.finrank F (frsLocalKer P.s P.γ (β : F) V) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have hle_bnd := folded_wronskian_nullity_bound P V hV_le hV_dim hd1 (by omega) hds
  have hle : ∑ β : P.D, Module.finrank F (frsLocalKer P.s P.γ (β : F) V) ≤ d := by
    have hpos : 0 < P.s - d + 1 := by omega
    have heq : P.k - d = P.s - d + 1 := by omega
    rw [heq, mul_comm d] at hle_bnd
    exact Nat.le_of_mul_le_mul_left hle_bnd hpos
  exact ⟨V, hV_le, hV_dim, le_antisymm hle hge⟩

end Cslib.Code.FoldedRSProximityGaps
