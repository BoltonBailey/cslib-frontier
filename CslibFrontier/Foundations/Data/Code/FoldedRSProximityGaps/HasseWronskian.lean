/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Defs
public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Data.Nat.Prime.Defs

import CslibFrontier.Foundations.Algebra.Polynomial.Degree
import CslibFrontier.Foundations.Data.Code.FoldedRSProximityGaps.Echelon
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Hasse–Wronskian Nullity Bound and Characteristic-`p` Separation

Hasse–Wronskian nullity bound for univariate multiplicity codes (`Cslib.Code.hasseJet`) over
fields of characteristic `0` or `≥ k`, together with an explicit characteristic-`p` counterexample
showing that the `k ≤ ringChar F` hypothesis cannot be removed.

## Main results

* `Cslib.Code.FoldedRSProximityGaps.hasse_wronskian_nullity_bound`: when `ringChar F = 0` or
  `k ≤ ringChar F`, any `d`-dimensional subspace `V ≤ degreeLT F k` (`1 ≤ d ≤ min k s`) satisfies
  `(s - d + 1) * ∑ α : D, finrank F (multLocalKer s α V) ≤ d * (k - d)`.
* `Cslib.Code.FoldedRSProximityGaps.multiplicity_char_p_separation`: in characteristic `p`, the
  `2`-dimensional subspace `span {1, X^p} ≤ degreeLT F (p + 1)` has local multiplicity-`p`
  nullity `1` at every point of `D`, violating the nullity bound whenever `D.card > 2`.
-/

public section

namespace Cslib.Code.FoldedRSProximityGaps

open scoped BigOperators Matrix
open Polynomial Finset Cslib.Code

/-! ### Hasse–Wronskian Determinant and Divisibility Helpers -/

/-- Hasse Wronskian matrix `W^H(v)_{j, u} = v_u^{[j]}`. -/
private noncomputable def hasseWronskianMat {F : Type*} [CommRing F] {d : ℕ} (v : Fin d → F[X]) :
    Matrix (Fin d) (Fin d) F[X] :=
  Matrix.of fun j u => Polynomial.hasseDeriv (j : ℕ) (v u)

/-- Integer Binomial–Vandermonde determinant identity. -/
private theorem int_binomial_vandermonde_det {d : ℕ} (e : Fin d → ℕ) :
    (∏ j : Fin d, ((j : ℕ).factorial : ℤ)) *
      Matrix.det (fun j u : Fin d => ((e u).choose (j : ℕ) : ℤ)) =
      (Matrix.vandermonde (fun u : Fin d => (e u : ℤ))).det := by
  let B : Matrix (Fin d) (Fin d) ℤ := fun j u => ((e u).choose (j : ℕ) : ℤ)
  let L : Matrix (Fin d) (Fin d) ℤ := fun j i => (descPochhammer ℤ (j : ℕ)).coeff (i : ℕ)
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L fun j i hij =>
      coeff_eq_zero_of_natDegree_lt (by simpa using hij)]
    exact prod_eq_one fun j _ => by
      simpa [L, descPochhammer_natDegree] using (monic_descPochhammer ℤ (j : ℕ)).coeff_natDegree
  have hM : Matrix.diagonal (fun j : Fin d => ((j : ℕ).factorial : ℤ)) * B =
      L * (Matrix.vandermonde fun u : Fin d => (e u : ℤ))ᵀ := Matrix.ext fun j u => by
    rw [Matrix.diagonal_mul, show ((j : ℕ).factorial : ℤ) * B j u =
      ((e u).descFactorial (j : ℕ) : ℤ) from by
        dsimp only [B]
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (e u) (j : ℕ)).symm,
      ← descPochhammer_eval_eq_descFactorial,
      eval_eq_sum_range' (n := d) (by simp), ← Fin.sum_univ_eq_sum_range]
    rw [Matrix.mul_apply]
    simp [L, Matrix.vandermonde_apply]
  change (∏ j : Fin d, ((j : ℕ).factorial : ℤ)) * B.det = _
  rw [← Matrix.det_diagonal, ← Matrix.det_mul, hM, Matrix.det_mul, hL_det, one_mul,
    Matrix.det_transpose]

/-- Vanishing of the order-`s` Hasse jet at `α` implies `(X - C α)^(s - i) ∣ hasseDeriv i f`. -/
private theorem pow_X_sub_C_dvd_hasseDeriv_of_hasseJet_eq_zero {F : Type*} [CommRing F]
    {s : ℕ} (α : F) (i : ℕ) (f : F[X]) (h : hasseJet s α f = 0) :
    (Polynomial.X - Polynomial.C α) ^ (s - i) ∣ Polynomial.hasseDeriv i f := by
  have ht : X ^ (s - i) ∣ taylor α (hasseDeriv i f) := X_pow_dvd_iff.2 fun j hj => by
    rw [taylor_coeff, ← LinearMap.comp_apply, hasseDeriv_comp, LinearMap.smul_apply,
      eval_smul, show (hasseDeriv (j + i) f).eval α = 0 from congrFun h ⟨j + i, by omega⟩,
      smul_zero]
  have hdvd := map_dvd (taylorAlgHom (-α)) ht
  simpa [sub_eq_add_neg, taylor_taylor, taylor_zero] using hdvd

/-! ### Main Theorems -/

/-- Hasse–Wronskian nullity bound for univariate multiplicity codes. -/
theorem hasse_wronskian_nullity_bound {F : Type*} [Field F] {s k d : ℕ}
    (hchar : ringChar F = 0 ∨ k ≤ ringChar F) (D : Finset F)
    (V : Submodule F F[X]) (hV : V ≤ Polynomial.degreeLT F k)
    (hd : Module.finrank F V = d) (hd1 : 1 ≤ d) (hdk : d ≤ k) (hds : d ≤ s) :
    (s - d + 1) * ∑ α : D, Module.finrank F (multLocalKer s (α : F) V) ≤ d * (k - d) := by
  have : FiniteDimensional F V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨v, e, he_mono, he_lt, hvV, hv_monic, hv_deg, hv_li⟩ :=
    exists_echelon_basis_desc d k V hV hd
  let E' := (∑ u : Fin d, e u) - d.choose 2
  let BF : Matrix (Fin d) (Fin d) F := fun j u => ((e u).choose (j : ℕ) : F)
  have hW_deg_coeff : (hasseWronskianMat v).det.natDegree ≤ E' ∧
      (hasseWronskianMat v).det.coeff E' = BF.det := by
    refine natDegree_det_le_and_coeff_eq (hasseWronskianMat v) BF E' fun π => ?_
    by_cases hle : ∀ u : Fin d, (π u : ℕ) ≤ e u
    · have hsum_sub : ∑ u : Fin d, (e u - (π u : ℕ)) = E' := by
        have h1 : (∑ u : Fin d, (e u - (π u : ℕ))) + ∑ u : Fin d, (π u : ℕ) = ∑ u, e u :=
          sum_add_distrib.symm.trans (sum_congr rfl fun u _ => Nat.sub_add_cancel (hle u))
        rw [Equiv.sum_comp π (fun i : Fin d => (i : ℕ)), sum_fin_val_eq_choose_two] at h1
        omega
      have hprod := Cslib.ForMathlib.Polynomial.natDegree_prod_le_and_coeff_sum univ
        (fun u : Fin d => hasseWronskianMat v (π u) u) (fun u => e u - (π u : ℕ)) fun u _ =>
          (natDegree_hasseDeriv_le _ _).trans (by rw [hv_deg u])
      rw [hsum_sub] at hprod
      refine ⟨hprod.1, hprod.2.trans <| prod_congr rfl fun u _ => ?_⟩
      rw [hasseWronskianMat, Matrix.of_apply, hasseDeriv_coeff, Nat.sub_add_cancel (hle u),
        ← hv_deg u, coeff_natDegree, (hv_monic u).leadingCoeff, mul_one, hv_deg u]
    · obtain ⟨u0, hu0⟩ : ∃ u, e u < (π u : ℕ) := by simpa only [not_forall, not_le] using hle
      rw [prod_eq_zero (f := fun u => hasseWronskianMat v (π u) u) (mem_univ u0)
          (hasseDeriv_eq_zero_of_lt_natDegree _ _ (hv_deg u0 ▸ hu0)),
        prod_eq_zero (f := fun u => BF (π u) u) (mem_univ u0)
          (by simp [BF, Nat.choose_eq_zero_of_lt hu0])]
      simp
  have hW_ne : (hasseWronskianMat v).det ≠ 0 := fun h0 => by
    have hcoeff0 : BF.det = 0 := by rw [← hW_deg_coeff.2, h0, coeff_zero]
    let Bℤ : Matrix (Fin d) (Fin d) ℤ := fun j u => ((e u).choose (j : ℕ) : ℤ)
    have hdet := congrArg (Int.castRingHom F) (int_binomial_vandermonde_det e)
    change (Int.castRingHom F) ((∏ j : Fin d, ((j : ℕ).factorial : ℤ)) * Bℤ.det) = _ at hdet
    rw [map_mul, RingHom.map_det, RingHom.map_det,
      show (Int.castRingHom F).mapMatrix Bℤ = BF from Matrix.ext fun j u => by
        rw [RingHom.mapMatrix_apply, Matrix.map_apply]
        simp [Bℤ, BF],
      show (Int.castRingHom F).mapMatrix (Matrix.vandermonde fun u : Fin d => (e u : ℤ)) =
          Matrix.vandermonde fun u : Fin d => (e u : F) from Matrix.ext fun i j => by
        rw [RingHom.mapMatrix_apply]
        simp [Matrix.vandermonde_apply],
      hcoeff0, mul_zero, Matrix.det_vandermonde] at hdet
    obtain ⟨i, -, j, hj, hij⟩ : ∃ i ∈ univ, ∃ j ∈ Ioi i, (e j : F) - (e i : F) = 0 := by
      simpa only [prod_eq_zero_iff] using hdet.symm
    have hlt_ij : e i < e j := he_mono (mem_Ioi.1 hj)
    have hdvd : ringChar F ∣ e j - e i := ringChar.dvd (by rwa [Nat.cast_sub hlt_ij.le])
    have := he_lt j
    rcases hchar with hc0 | hck
    · exact absurd (zero_dvd_iff.1 (hc0 ▸ hdvd)) (by omega)
    · exact absurd (Nat.le_of_dvd (by omega) hdvd) (by omega)
  have hdeg_le := sum_mul_le_natDegree_of_coprime_pow_dvd (hasseWronskianMat v).det 1 hW_ne
    monic_one (fun α : D => (X - C (α : F)) ^ (s - d + 1))
    (fun α : D => Module.finrank F (multLocalKer s (α : F) V)) (s - d + 1)
    (fun α => (monic_X_sub_C (α : F)).pow _) (fun _ => by simp)
    (fun α β hne => (isCoprime_X_sub_C_of_ne fun h => hne (Subtype.ext h)).pow)
    (fun _ => isCoprime_one_left) (one_dvd _) fun α =>
      pow_finrank_dvd_det_of_forall_mem_dvd (fun j => hasseDeriv (j : ℕ)) V hd v hvV hv_li
        (multLocalKer s (α : F) V) _ fun x hxK j => (pow_dvd_pow _ (by omega)).trans
          (pow_X_sub_C_dvd_hasseDeriv_of_hasseJet_eq_zero (α : F) (j : ℕ) x.val hxK)
  simpa using hdeg_le.trans <| hW_deg_coeff.1.trans <|
    Nat.sub_le_of_le_add (sum_strictMono_lt_le e he_mono he_lt hdk)

/-- Explicit characteristic-`p` separation for univariate multiplicity codes. -/
theorem multiplicity_char_p_separation {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] (D : Finset F) :
    let V : Submodule F F[X] := Submodule.span F {(1 : F[X]), Polynomial.X ^ p}
    V ≤ Polynomial.degreeLT F (p + 1) ∧ Module.finrank F V = 2 ∧
      ∑ α : D, Module.finrank F (multLocalKer p (α : F) V) = D.card := by
  intro V
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hV_le : V ≤ degreeLT F (p + 1) := Submodule.span_le.2 fun f hf => by
    rcases hf with rfl | rfl
    · rw [SetLike.mem_coe, mem_degreeLT, degree_one]
      exact_mod_cast Nat.succ_pos p
    · rw [SetLike.mem_coe, mem_degreeLT, degree_X_pow]
      exact_mod_cast Nat.lt_succ_self p
  have hli : LinearIndependent F ![(1 : F[X]), X ^ p] :=
    linearIndependent_of_strictMono_natDegree _ ![0, p]
      (fun i j hij => by
        fin_cases i <;> fin_cases j <;> simp_all
        omega)
      (fun i => by fin_cases i <;> simp [X_ne_zero])
      (fun i => by fin_cases i <;> simp)
  have hV_dim : Module.finrank F V = 2 := by
    rw [show V = Submodule.span F (Set.range ![(1 : F[X]), X ^ p]) from
      congrArg (Submodule.span F) (Set.ext fun x => by simp [or_comm]),
      finrank_span_eq_card hli, Fintype.card_fin]
  have : FiniteDimensional F V := FiniteDimensional.of_finrank_pos (by omega)
  have h1_mem : (1 : F[X]) ∈ V := Submodule.subset_span (by simp)
  have hker_dim (α : D) : Module.finrank F (multLocalKer p (α : F) V) = 1 := by
    let vα : F[X] := (X - C (α : F)) ^ p
    have hvα_eq : vα = X ^ p - C ((α : F) ^ p) := by
      simp [vα, sub_pow_char, map_pow]
    have hvα_mem : vα ∈ V := by
      rw [hvα_eq, show C ((α : F) ^ p) = ((α : F) ^ p) • (1 : F[X]) by simp [smul_eq_C_mul]]
      exact V.sub_mem (Submodule.subset_span (by simp)) (V.smul_mem _ h1_mem)
    have hvα_ker : (⟨vα, hvα_mem⟩ : V) ∈ multLocalKer p (α : F) V := funext fun j => by
      change (hasseDeriv (j : ℕ) vα).eval (α : F) = 0
      rw [← taylor_coeff]
      simp [vα, coeff_X_pow, j.isLt.ne]
    have hge1 : 1 ≤ Module.finrank F (multLocalKer p (α : F) V) :=
      one_le_finrank_of_exists_ne_zero hvα_ker fun h0 =>
        pow_ne_zero p (X_sub_C_ne_zero (α : F)) (congrArg Subtype.val h0)
    have hlt2 : Module.finrank F (multLocalKer p (α : F) V) < 2 := by
      have hlt := Submodule.finrank_lt (s := multLocalKer p (α : F) V) fun htop => by
        have h0 := congrFun (htop.symm ▸ Submodule.mem_top :
          (⟨1, h1_mem⟩ : V) ∈ multLocalKer p (α : F) V) ⟨0, by omega⟩
        simp [hasseJet] at h0
      omega
    omega
  exact ⟨hV_le, hV_dim, by simp [hker_dim]⟩

end Cslib.Code.FoldedRSProximityGaps
