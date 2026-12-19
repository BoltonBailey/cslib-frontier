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
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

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
  let Fmat : Matrix (Fin d) (Fin d) ℤ := fun j u => ((e u).descFactorial (j : ℕ) : ℤ)
  have hDF : Matrix.diagonal (fun j : Fin d => ((j : ℕ).factorial : ℤ)) * B = Fmat := by
    funext j u
    rw [Matrix.diagonal_mul]
    simp only [B, Fmat]
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (e u) (j : ℕ)).symm
  let descPoly : ℕ → ℤ[X] := fun j =>
    ∏ t ∈ Finset.range j, (Polynomial.X - Polynomial.C (t : ℤ))
  have hdesc_md : ∀ j, (descPoly j).Monic ∧ (descPoly j).natDegree = j := fun j =>
    monic_and_natDegree_prod_X_sub_C j (fun t => (t : ℤ))
  have hdesc_eval : ∀ j (n : ℕ), (descPoly j).eval (n : ℤ) = (n.descFactorial j : ℤ) := by
    intro j n
    induction j with
    | zero => simp [descPoly]
    | succ j ih =>
      change (∏ t ∈ Finset.range (j + 1), (Polynomial.X - Polynomial.C (t : ℤ))).eval (n : ℤ) = _
      rw [Finset.prod_range_succ, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C, ih, Nat.descFactorial_succ]
      by_cases hnj : j ≤ n
      · push_cast [Nat.cast_sub hnj]; ring
      · have hzero : n.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
        simp [hzero]
  let L : Matrix (Fin d) (Fin d) ℤ := fun j i => (descPoly (j : ℕ)).coeff (i : ℕ)
  have hL_tri : L.IsLowerTriangular := fun j i hij =>
    Polynomial.coeff_eq_zero_of_natDegree_lt ((hdesc_md (j : ℕ)).right.symm ▸ hij)
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    refine Finset.prod_eq_one fun j _ => ?_
    have hlc := (hdesc_md (j : ℕ)).left.coeff_natDegree
    rwa [(hdesc_md (j : ℕ)).right] at hlc
  have hF_eq : Fmat = L * (Matrix.vandermonde (fun u : Fin d => (e u : ℤ)))ᵀ := by
    ext j u
    simp only [Fmat, L]
    rw [← hdesc_eval (j : ℕ) (e u), Polynomial.eval_eq_sum_range' (n := d)]
    · exact (Fin.sum_univ_eq_sum_range
        (fun i => (descPoly (j : ℕ)).coeff i * (e u : ℤ) ^ i) d).symm
    · rw [(hdesc_md (j : ℕ)).right]; exact j.isLt
  calc (∏ j : Fin d, ((j : ℕ).factorial : ℤ)) * B.det
      = (Matrix.diagonal (fun j : Fin d => ((j : ℕ).factorial : ℤ))).det * B.det := by
        rw [Matrix.det_diagonal]
    _ = Fmat.det := by rw [← Matrix.det_mul, hDF]
    _ = L.det * ((Matrix.vandermonde (fun u : Fin d => (e u : ℤ)))ᵀ).det := by
        rw [hF_eq, Matrix.det_mul]
    _ = (Matrix.vandermonde (fun u : Fin d => (e u : ℤ))).det := by
        rw [hL_det, one_mul, Matrix.det_transpose]

/-- Divisibility of Hasse derivatives of `(X - C α)^s` by `(X - C α)^(s - i)`. -/
private theorem pow_X_sub_C_dvd_hasseDeriv {F : Type*} [Field F] (α : F) :
    ∀ (s i : ℕ), (Polynomial.X - Polynomial.C α) ^ (s - i) ∣
      Polynomial.hasseDeriv i ((Polynomial.X - Polynomial.C α) ^ s) := by
  intro s
  induction s with
  | zero => intro i; simp
  | succ s ih =>
    intro i
    rw [pow_succ, Polynomial.hasseDeriv_mul]
    refine Finset.dvd_sum fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rcases x with ⟨a, b⟩
    simp only at hx
    have hlin : ∀ k : ℕ, k ≥ 2 → Polynomial.hasseDeriv k (Polynomial.X - Polynomial.C α) = 0 := by
      intro k hk
      ext m
      rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_zero]
      have hdeg : (Polynomial.X - Polynomial.C α).natDegree ≤ 1 :=
        (Polynomial.natDegree_sub_le _ _).trans
          (by rw [Polynomial.natDegree_X, Polynomial.natDegree_C]; omega)
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg (by omega)), mul_zero]
    by_cases hb0 : b = 0
    · subst hb0
      simp only [add_zero] at hx; subst hx
      rw [Polynomial.hasseDeriv_zero, LinearMap.id_apply]
      rcases ih a with ⟨q, hq⟩
      rw [hq]
      by_cases has : a ≤ s
      · refine ⟨q, ?_⟩
        have heq : s + 1 - a = (s - a) + 1 := by omega
        rw [heq, pow_succ]; ring
      · have h0 : s + 1 - a = 0 := by omega
        rw [h0, pow_zero]; exact one_dvd _
    · by_cases hb1 : b = 1
      · subst hb1
        have heq : s + 1 - i = s - a := by omega
        rw [heq]
        exact dvd_mul_of_dvd_left (ih a) _
      · rw [hlin b (by omega), mul_zero]
        exact dvd_zero _

/-- Vanishing of the order-`s` Hasse jet at `α` implies `(X - C α)^s ∣ f`. -/
private theorem pow_X_sub_C_dvd_of_hasseJet_eq_zero {F : Type*} [CommRing F]
    (s : ℕ) (α : F) (f : F[X]) (h : hasseJet s α f = 0) :
    (Polynomial.X - Polynomial.C α) ^ s ∣ f := by
  have htaylor : Polynomial.X ^ s ∣ Polynomial.taylor α f := by
    rw [Polynomial.X_pow_dvd_iff]
    intro j hj
    rw [Polynomial.taylor_coeff]
    exact congrFun h ⟨j, hj⟩
  rcases htaylor with ⟨q, hq⟩
  refine ⟨q.comp (Polynomial.X - Polynomial.C α), ?_⟩
  have hcomp := congrArg (fun p : F[X] => p.comp (Polynomial.X - Polynomial.C α)) hq
  rw [Polynomial.taylor_apply, Polynomial.comp_assoc] at hcomp
  have hcancel : (Polynomial.X + Polynomial.C α).comp (Polynomial.X - Polynomial.C α) =
      Polynomial.X := by simp
  rw [hcancel, Polynomial.comp_X, Polynomial.mul_comp, Polynomial.pow_comp,
    Polynomial.X_comp] at hcomp
  exact hcomp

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
  let L : Fin d → F[X] →ₗ[F] F[X] := fun j => Polynomial.hasseDeriv (j : ℕ)
  let E' := (∑ u : Fin d, e u) - d.choose 2
  have hE'_le : E' ≤ d * (k - d) := by
    have := sum_strictMono_lt_le e he_mono he_lt hdk
    omega
  let BF : Matrix (Fin d) (Fin d) F := fun j u => ((e u).choose (j : ℕ) : F)
  have hW_deg_coeff : (hasseWronskianMat v).det.natDegree ≤ E' ∧
      (hasseWronskianMat v).det.coeff E' = BF.det := by
    refine natDegree_det_le_and_coeff_eq (hasseWronskianMat v) BF E' fun π => ?_
    by_cases hle : ∀ u : Fin d, (π u : ℕ) ≤ e u
    · have hsum_pi : ∑ u : Fin d, (π u : ℕ) = d.choose 2 := by
        rw [Equiv.sum_comp π (fun i : Fin d => (i : ℕ)), sum_fin_val_eq_choose_two]
      have hsum_sub : ∑ u : Fin d, (e u - (π u : ℕ)) = E' := by
        have h1 : (∑ u : Fin d, (e u - (π u : ℕ))) + ∑ u : Fin d, (π u : ℕ) =
            ∑ u : Fin d, e u := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hle u)
        omega
      have hdeg_entry : ∀ u ∈ Finset.univ,
          (hasseWronskianMat v (π u) u).natDegree ≤ e u - (π u : ℕ) := by
        intro u _
        rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        simp only [hasseWronskianMat, Matrix.of_apply, Polynomial.hasseDeriv_coeff]
        have hgt : (v u).natDegree < m + (π u : ℕ) := by rw [hv_deg u]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
      have hprod := Cslib.ForMathlib.Polynomial.natDegree_prod_le_and_coeff_sum Finset.univ
        (fun u : Fin d => hasseWronskianMat v (π u) u) (fun u => e u - (π u : ℕ)) hdeg_entry
      rw [hsum_sub] at hprod
      refine ⟨hprod.left, ?_⟩
      rw [hprod.right]
      refine Finset.prod_congr rfl fun u _ => ?_
      simp only [hasseWronskianMat, Matrix.of_apply, Polynomial.hasseDeriv_coeff, BF]
      rw [Nat.sub_add_cancel (hle u), ← hv_deg u, Polynomial.coeff_natDegree,
        (hv_monic u).leadingCoeff, mul_one, hv_deg u]
    · push Not at hle
      obtain ⟨u0, hu0⟩ := hle
      have hzero_entry : hasseWronskianMat v (π u0) u0 = 0 := by
        ext m
        simp only [hasseWronskianMat, Matrix.of_apply, Polynomial.hasseDeriv_coeff,
          Polynomial.coeff_zero]
        have hgt : (v u0).natDegree < m + (π u0 : ℕ) := by rw [hv_deg u0]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hgt, mul_zero]
      have hzero_prod : (∏ u : Fin d, hasseWronskianMat v (π u) u) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u0) hzero_entry
      have hzero_choose : (∏ u : Fin d, BF (π u) u) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ u0) (by simp [BF, Nat.choose_eq_zero_of_lt hu0])
      simp [hzero_prod, hzero_choose]
  have hW_ne : (hasseWronskianMat v).det ≠ 0 := by
    intro h0
    have hcoeff0 : BF.det = 0 := by
      rw [← hW_deg_coeff.right, h0, Polynomial.coeff_zero]
    let Bℤ : Matrix (Fin d) (Fin d) ℤ := fun j u => ((e u).choose (j : ℕ) : ℤ)
    have hint := congrArg (Int.castRingHom F) (int_binomial_vandermonde_det e)
    simp only [map_mul, map_prod] at hint
    have hB_map : (Int.castRingHom F) Bℤ.det = BF.det := by
      rw [RingHom.map_det (Int.castRingHom F) Bℤ]
      congr 1; funext j u
      change (Int.castRingHom F) (Bℤ j u) = BF j u
      simp [Bℤ, BF]
    have hvand_map : (Int.castRingHom F) (Matrix.vandermonde (fun u : Fin d => (e u : ℤ))).det =
        (Matrix.vandermonde (fun u : Fin d => (e u : F))).det := by
      rw [RingHom.map_det (Int.castRingHom F)]
      congr 1; funext i j
      change (Int.castRingHom F) (Matrix.vandermonde (fun u : Fin d => (e u : ℤ)) i j) = _
      simp [Matrix.vandermonde_apply]
    change (∏ j : Fin d, (Int.castRingHom F) ((j : ℕ).factorial : ℤ)) *
        (Int.castRingHom F) Bℤ.det =
      (Int.castRingHom F) (Matrix.vandermonde (fun u : Fin d => (e u : ℤ))).det at hint
    rw [hB_map, hvand_map, hcoeff0, mul_zero, Matrix.det_vandermonde] at hint
    obtain ⟨i, -, j, hj, hij⟩ :
        ∃ i ∈ Finset.univ, ∃ j ∈ Finset.Ioi i, (e j : F) - (e i : F) = 0 := by
      simpa only [Finset.prod_eq_zero_iff] using hint.symm
    have hlt_ij : e i < e j := he_mono (Finset.mem_Ioi.mp hj)
    have hdiff_cast : ((e j - e i : ℕ) : F) = 0 := by
      rw [Nat.cast_sub (le_of_lt hlt_ij)]; exact hij
    have hpos : 0 < e j - e i := by omega
    have hlt_k : e j - e i < k := by have := he_lt j; omega
    rcases hchar with hc0 | hck
    · have : CharP F 0 := ringChar.of_eq hc0
      have : CharZero F := CharP.charP_to_charZero F
      have := Nat.cast_eq_zero.mp hdiff_cast
      omega
    · have : CharP F (ringChar F) := ringChar.charP F
      have hdvd : ringChar F ∣ (e j - e i) :=
        (CharP.cast_eq_zero_iff F (ringChar F) (e j - e i)).mp hdiff_cast
      have hle := Nat.le_of_dvd hpos hdvd
      omega
  let Ppoly : D → F[X] := fun α => (Polynomial.X - Polynomial.C (α : F)) ^ (s - d + 1)
  have hlocal_dvd : ∀ α : D,
      (Ppoly α) ^ Module.finrank F (multLocalKer s (α : F) V) ∣ (hasseWronskianMat v).det :=
    fun α =>
      pow_finrank_dvd_det_of_forall_mem_dvd L V hd v hvV hv_li (multLocalKer s (α : F) V)
        (Ppoly α) fun x hxK j => by
        rcases pow_X_sub_C_dvd_of_hasseJet_eq_zero s (α : F) x.val hxK with ⟨q, hq⟩
        simp only [L, hq, Polynomial.hasseDeriv_mul]
        refine Finset.dvd_sum fun ab hab => ?_
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
        rcases ab with ⟨a, b⟩
        simp only at hab
        have hle_exp : s - d + 1 ≤ s - a := by omega
        exact dvd_mul_of_dvd_left
          ((pow_dvd_pow _ hle_exp).trans (pow_X_sub_C_dvd_hasseDeriv (α : F) s a)) _
  have hdeg_le := sum_mul_le_natDegree_of_coprime_pow_dvd
    (hasseWronskianMat v).det 1 hW_ne Polynomial.monic_one
    Ppoly (fun α => Module.finrank F (multLocalKer s (α : F) V)) (s - d + 1)
    (fun α => (Polynomial.monic_X_sub_C (α : F)).pow _)
    (fun α => by rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one])
    (fun α β hne => (isCoprime_X_sub_C_of_ne fun h => hne (Subtype.ext h)).pow)
    (fun _ => isCoprime_one_left)
    (one_dvd _)
    hlocal_dvd
  rw [Polynomial.natDegree_one, zero_add] at hdeg_le
  exact hdeg_le.trans (hW_deg_coeff.left.trans hE'_le)

/-- Explicit characteristic-`p` separation for univariate multiplicity codes. -/
theorem multiplicity_char_p_separation {F : Type*} [Field F] {p : ℕ} [Fact p.Prime]
    [CharP F p] (D : Finset F) :
    let V : Submodule F F[X] := Submodule.span F {(1 : F[X]), Polynomial.X ^ p}
    V ≤ Polynomial.degreeLT F (p + 1) ∧ Module.finrank F V = 2 ∧
      ∑ α : D, Module.finrank F (multLocalKer p (α : F) V) = D.card := by
  intro V
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  have hV_le : V ≤ Polynomial.degreeLT F (p + 1) := by
    rw [Submodule.span_le]
    intro f hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · rw [SetLike.mem_coe, Polynomial.mem_degreeLT, Polynomial.degree_one]
      exact_mod_cast Nat.succ_pos p
    · rw [SetLike.mem_coe, Polynomial.mem_degreeLT, Polynomial.degree_X_pow]
      exact_mod_cast Nat.lt_succ_self p
  have hbasis_li : LinearIndependent F ![(1 : F[X]), Polynomial.X ^ p] := by
    apply linearIndependent_of_strictMono_natDegree ![(1 : F[X]), Polynomial.X ^ p] ![0, p]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
      omega
    · intro i
      fin_cases i
      · exact one_ne_zero
      · exact pow_ne_zero p Polynomial.X_ne_zero
    · intro i; fin_cases i <;> simp
  have hV_span : V = Submodule.span F (Set.range ![(1 : F[X]), Polynomial.X ^ p]) := by
    have hset : ({(1 : F[X]), Polynomial.X ^ p} : Set F[X]) =
        Set.range ![(1 : F[X]), Polynomial.X ^ p] := by
      ext x
      simp [or_comm]
    exact congrArg (Submodule.span F) hset
  have hV_dim : Module.finrank F V = 2 := by
    rw [hV_span, finrank_span_eq_card hbasis_li, Fintype.card_fin]
  have : FiniteDimensional F V := FiniteDimensional.of_finrank_pos (by omega)
  have h1_mem : (1 : F[X]) ∈ V := Submodule.subset_span (by simp)
  have hXp_mem : (Polynomial.X ^ p : F[X]) ∈ V := Submodule.subset_span (by simp)
  have hker_dim : ∀ α : D, Module.finrank F (multLocalKer p (α : F) V) = 1 := by
    intro α
    let vα : F[X] := Polynomial.X ^ p - Polynomial.C ((α : F) ^ p)
    have hvα_mem : vα ∈ V := by
      have hC : Polynomial.C ((α : F) ^ p) = ((α : F) ^ p) • (1 : F[X]) := by
        rw [Polynomial.smul_eq_C_mul, mul_one]
      exact V.sub_mem hXp_mem (hC ▸ V.smul_mem _ h1_mem)
    have hvα_ne0 : vα ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : F[X] => q.coeff p) h0
      simp only [vα, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C,
        show p ≠ 0 by omega, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    have hvα_ker : (⟨vα, hvα_mem⟩ : V) ∈ multLocalKer p (α : F) V := by
      ext j
      simp only [hasseJet, Pi.zero_apply]
      by_cases hj0 : (j : ℕ) = 0
      · simp [hj0, vα]
      · have hjlt : (j : ℕ) < p := j.isLt
        have hchoose0 : (p.choose (j : ℕ) : F) = 0 :=
          (CharP.cast_eq_zero_iff F p _).mpr (hp.dvd_choose_self hj0 hjlt)
        have hd_Xp : Polynomial.hasseDeriv (j : ℕ) (Polynomial.X ^ p : F[X]) = 0 := by
          ext m
          rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_X_pow, Polynomial.coeff_zero]
          by_cases hm : m + (j : ℕ) = p
          · rw [hm]
            simp only [↓reduceIte, mul_one, hchoose0]
          · simp only [hm, ↓reduceIte, mul_zero]
        have hd_C : Polynomial.hasseDeriv (j : ℕ) (Polynomial.C ((α : F) ^ p)) = 0 := by
          ext m
          rw [Polynomial.hasseDeriv_coeff, Polynomial.coeff_C, Polynomial.coeff_zero]
          have hne : m + (j : ℕ) ≠ 0 := by omega
          simp only [hne, ↓reduceIte, mul_zero]
        change (Polynomial.hasseDeriv (j : ℕ)
          (Polynomial.X ^ p - Polynomial.C ((α : F) ^ p))).eval (α : F) = 0
        rw [map_sub, hd_Xp, hd_C, sub_self, Polynomial.eval_zero]
    have hge1 : 1 ≤ Module.finrank F (multLocalKer p (α : F) V) :=
      one_le_finrank_of_exists_ne_zero hvα_ker fun h0 => hvα_ne0 (congrArg Subtype.val h0)
    have hlt2 : Module.finrank F (multLocalKer p (α : F) V) < 2 := by
      have hne_top : multLocalKer p (α : F) V ≠ ⊤ := by
        intro htop
        have h1ker : (⟨1, h1_mem⟩ : V) ∈ multLocalKer p (α : F) V := by rw [htop]; trivial
        have h0 := congrFun h1ker ⟨0, by omega⟩
        simp [hasseJet] at h0
      have hlt := Submodule.finrank_lt hne_top
      omega
    omega
  refine ⟨hV_le, hV_dim, ?_⟩
  simp [hker_dim]

end Cslib.Code.FoldedRSProximityGaps
