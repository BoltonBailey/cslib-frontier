/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Foundations.Data.MvPolynomial.LastVariable
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPowerSeries.Rename

import CslibFrontier.Foundations.RingTheory.PowerSeries.FurstenbergDiagonal
import CslibFrontier.Foundations.RingTheory.PowerSeries.MultivariateImplicitRoot
import Mathlib.Data.Rat.Init -- shake: keep
import Mathlib.Tactic.Ring

/-!
# Multivariate Blowup Form of Furstenberg's Diagonal Identity

This module establishes the multivariate polynomial blowup form of Furstenberg's diagonal identity
inside `namespace Cslib.RingTheory.PowerSeries`, inspired by [Burgisser2004] and [Furstenberg1967].
Internal theorem and page locators were not verified against the primary texts, and the explicit
multivariate polynomial blowup formulation is original.

For a polynomial $P(x, y)$ factoring in formal power series as $(y - \psi(x))^e Q(x, y)$ with
$\psi(0) = 0$, $\gamma = Q(0, 0) \neq 0$, and $(e : E) \neq 0$, applying the blowup substitution
$x_i \mapsto x_i t y$, $y \mapsto y$ divides out $y^e$ at the polynomial level from both
$P(x t y, y)$ and $y^2 (\partial_y P)(x t y, y)$, and the truncated geometric series in
$1 - \gamma^{-1} D$ extracts each homogeneous component of $\psi$ as a $[t^r y^r]$ coefficient.

## Main definitions

* `Cslib.RingTheory.PowerSeries.blowPoly`: the algebra homomorphism `x_i ↦ x_i * t * y`, `y ↦ y`.

## Main results

* `Cslib.RingTheory.PowerSeries.blowup_furstenberg_extract`: polynomial $y^e$-factorization and
  exact $[t^r y^r]$ extraction of the degree-$r$ homogeneous component of $\psi$ whenever
  `(e : E) ≠ 0`.

## References

* [P. Bürgisser, *The complexity of factors of multivariate polynomials*][Burgisser2004].
* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967].
-/

public section

namespace Cslib.RingTheory.PowerSeries

open Finset MvPolynomial

/-- Polynomial blowup algebra homomorphism `x_i ↦ x_i * t * y`, `y ↦ y`. -/
@[expose] noncomputable def blowPoly {E : Type*} [CommSemiring E] {n : ℕ} :
    MvPolynomial (Fin (n + 1)) E →ₐ[E] MvPolynomial (Fin (n + 2)) E :=
  aeval (Fin.lastCases (X (Fin.last (n + 1))) fun i =>
    X i.castSucc.castSucc * X (Fin.last n).castSucc * X (Fin.last (n + 1)))

@[simp] theorem blowPoly_X_last {E : Type*} [CommSemiring E] {n : ℕ} :
    blowPoly (E := E) (n := n) (X (Fin.last n)) = X (Fin.last (n + 1)) := by
  simp [blowPoly]

@[simp] theorem blowPoly_X_castSucc {E : Type*} [CommSemiring E] {n : ℕ} (i : Fin n) :
    blowPoly (E := E) (n := n) (X i.castSucc) =
      X i.castSucc.castSucc * X (Fin.last n).castSucc * X (Fin.last (n + 1)) := by
  simp [blowPoly]

/-! ### Bivariate reduction over `FractionRing (MvPolynomial (Fin n) E)` -/

private noncomputable def evalBivar (E : Type*) [Field E] (n : ℕ) :
    MvPolynomial (Fin (n + 2)) E →+*
      MvPowerSeries (Fin 2) (FractionRing (MvPolynomial (Fin n) E)) :=
  MvPolynomial.eval₂Hom
    (MvPowerSeries.C.comp (algebraMap E (FractionRing (MvPolynomial (Fin n) E))))
    (Fin.lastCases (MvPowerSeries.X 1)
      (Fin.lastCases (MvPowerSeries.X 0) fun i =>
        MvPowerSeries.C (algebraMap (MvPolynomial (Fin n) E) _ (MvPolynomial.X i))))

private theorem coeff_evalBivar {E : Type*} [Field E] {n : ℕ}
    (F : MvPolynomial (Fin (n + 2)) E) (a b : ℕ) :
    MvPowerSeries.coeff (bivarIdx a b) (evalBivar E n F) =
      algebraMap (MvPolynomial (Fin n) E) (FractionRing (MvPolynomial (Fin n) E))
        (bivarLastCoeff a b F) := by
  classical
  let ι : MvPolynomial (Fin n) E →+* FractionRing (MvPolynomial (Fin n) E) := algebraMap _ _
  induction F using MvPolynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, ← map_add]
    congr 1
    ext s
    simp [coeff_bivarLastCoeff]
  | monomial c r =>
    let u : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i : Fin n => c i.castSucc.castSucc
    have hev : evalBivar E n (monomial c r) =
        MvPowerSeries.monomial (bivarIdx (c (Fin.last n).castSucc) (c (Fin.last (n + 1))))
          (ι (monomial u r)) := by
      rw [evalBivar, MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
      simp only [RingHom.coe_comp, Function.comp_apply, Fin.lastCases_last, Fin.lastCases_castSucc]
      have hprod : ∏ i : Fin n, (MvPowerSeries.C (ι (X i)) : MvPowerSeries (Fin 2) _) ^
          c i.castSucc.castSucc =
          MvPowerSeries.C (ι (∏ i : Fin n, X i ^ c i.castSucc.castSucc)) := by
        simp only [map_prod, map_pow]
      rw [hprod, ← mul_assoc, ← mul_assoc, ← map_mul MvPowerSeries.C,
        IsScalarTower.algebraMap_apply E (MvPolynomial (Fin n) E), MvPolynomial.algebraMap_eq,
        ← map_mul ι, ← show monomial u r = C r * ∏ i : Fin n, X i ^ c i.castSucc.castSucc by
          rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
          simp [u],
        mul_assoc, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
        MvPowerSeries.monomial_mul_monomial, one_mul,
        show Finsupp.single (0 : Fin 2) (c (Fin.last n).castSucc) +
            Finsupp.single 1 (c (Fin.last (n + 1))) =
          bivarIdx (c (Fin.last n).castSucc) (c (Fin.last (n + 1))) by
          rw [eq_bivarIdx (Finsupp.single 0 _ + Finsupp.single 1 _)]
          simp,
        ← MvPowerSeries.monomial_zero_eq_C, MvPowerSeries.monomial_mul_monomial, zero_add, mul_one]
    have hblc : bivarLastCoeff a b (monomial c r) =
        if c (Fin.last n).castSucc = a ∧ c (Fin.last (n + 1)) = b then monomial u r else 0 := by
      ext s
      rw [coeff_bivarLastCoeff, MvPolynomial.coeff_monomial]
      split_ifs with h1 h2 h2
      · rw [MvPolynomial.coeff_monomial, ite_eq_left]
        ext i
        simpa [u] using DFunLike.congr_fun h1 i.castSucc.castSucc
      · exfalso
        exact h2 ⟨by simpa using DFunLike.congr_fun h1.symm (Fin.last n).castSucc,
          by simpa using DFunLike.congr_fun h1.symm (Fin.last (n + 1))⟩
      · rw [MvPolynomial.coeff_monomial, ite_eq_right]
        rintro rfl
        apply h1
        ext k
        refine Fin.lastCases (by simp [h2.2]) (Fin.lastCases (by simp [h2.1]) fun i => ?_) k
        simp [u]
      · simp
    simp only [hev, hblc, MvPowerSeries.coeff_monomial, bivarIdx_inj,
      eq_comm (a := a), eq_comm (a := b)]
    split_ifs <;> simp [ι]

private theorem evalBivar_blowPoly {E : Type*} [Field E] {n : ℕ}
    (P : MvPolynomial (Fin (n + 1)) E) :
    evalBivar E n (blowPoly P) =
      bivarBlowup (scaleBivar E n (P : MvPowerSeries (Fin (n + 1)) E)) := by
  let K := FractionRing (MvPolynomial (Fin n) E)
  let ι : MvPolynomial (Fin n) E →+* K := algebraMap _ _
  have hhom : (evalBivar E n).comp (blowPoly (E := E) (n := n)).toRingHom =
      (bivarBlowup.toRingHom.comp (scaleBivar E n)).comp MvPolynomial.coeToMvPowerSeries.ringHom :=
    MvPolynomial.ringHom_ext (fun c => by
        simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          blowPoly, aeval_C, MvPolynomial.algebraMap_eq, evalBivar, MvPolynomial.eval₂Hom_C,
          MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C, scaleBivar_C]
        exact (bivarBlowup.commutes (algebraMap E K c)).symm)
      fun k => Fin.lastCases (by
          simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, blowPoly_X_last, evalBivar, MvPolynomial.eval₂Hom_X',
            Fin.lastCases_last, MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X,
            scaleBivar_X_last, bivarBlowup_X_one])
        (fun i => by
          have hXi : scaleHomog E n (MvPowerSeries.X i) =
              PowerSeries.C (ι (MvPolynomial.X i)) * PowerSeries.X := by
            ext m
            rw [coeff_scaleHomog, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
            have hhc : homogeneousComponentPolynomial m (MvPowerSeries.X i : MvPowerSeries _ E) =
                if m = 1 then MvPolynomial.X i else 0 := by
              apply MvPolynomial.coe_inj.mp
              ext d
              rw [coe_homogeneousComponentPolynomial, MvPowerSeries.coeff_homogeneousComponent]
              rcases eq_or_ne m 1 with rfl | hm
              · rw [ite_eq_left rfl, MvPolynomial.coe_X, MvPowerSeries.coeff_X]
                split_ifs with h1 h2 h2
                · rfl
                · rfl
                · exact absurd (by rw [h2, Finsupp.degree_single]) h1
                · rfl
              · rw [ite_eq_right hm, MvPolynomial.coe_zero, MvPowerSeries.coeff_zero,
                  MvPowerSeries.coeff_X]
                split_ifs with h1 h2
                · exact absurd (by rw [h2, Finsupp.degree_single] at h1; exact h1.symm) hm
                · rfl
                · rfl
            rw [hhc]
            split_ifs <;> simp [ι, K]
          simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, blowPoly_X_castSucc, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
            MvPolynomial.coe_X, map_mul, evalBivar, MvPolynomial.eval₂Hom_X', Fin.lastCases_last,
            Fin.lastCases_castSucc,
            show (MvPowerSeries.X i.castSucc : MvPowerSeries (Fin (n + 1)) E) =
              MvPowerSeries.rename Fin.castSucc (MvPowerSeries.X i) from
                (MvPowerSeries.rename_X _ _).symm,
            scaleBivar_rename_castSucc, hXi, PowerSeries.toMvPowerSeries_C,
            PowerSeries.toMvPowerSeries_X, bivarBlowup_X_zero]
          rw [show bivarBlowup (MvPowerSeries.C (ι (MvPolynomial.X i))) =
            MvPowerSeries.C (ι (MvPolynomial.X i)) from bivarBlowup.commutes _]
          ring) k
  exact RingHom.congr_fun hhom P

private theorem exists_div_X_last_pow_of_evalBivar {E : Type*} [Field E] {n e : ℕ}
    {F : MvPolynomial (Fin (n + 2)) E}
    {U : MvPowerSeries (Fin 2) (FractionRing (MvPolynomial (Fin n) E))}
    (h : evalBivar E n F = MvPowerSeries.X 1 ^ e * U) :
    ∃ D : MvPolynomial (Fin (n + 2)) E,
      F = MvPolynomial.X (Fin.last (n + 1)) ^ e * D ∧ evalBivar E n D = U := by
  classical
  have hge : ∀ c, F.coeff c ≠ 0 → e ≤ c (Fin.last (n + 1)) := by
    intro c hc
    by_contra hlt
    have h0 := congrArg
      (MvPowerSeries.coeff (bivarIdx (c (Fin.last n).castSucc) (c (Fin.last (n + 1))))) h
    rw [coeff_evalBivar, MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul,
      ite_eq_right fun hle => hlt (by simpa using Finsupp.single_le_iff.mp hle)] at h0
    have hblc0 : bivarLastCoeff (c (Fin.last n).castSucc) (c (Fin.last (n + 1))) F = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin n) E) _ (h0.trans (map_zero _).symm)
    have hcoeff0 := congrArg
      (fun p : MvPolynomial (Fin n) E =>
        p.coeff (Finsupp.equivFunOnFinite.symm fun i : Fin n => c i.castSucc.castSucc))
      hblc0
    rw [coeff_bivarLastCoeff, AddMonoidAlgebra.coeff_zero] at hcoeff0
    exact hc <| (congrArg F.coeff (by
      ext k
      refine Fin.lastCases (by simp) (Fin.lastCases (by simp) fun i => by simp) k)).trans hcoeff0
  let D : MvPolynomial (Fin (n + 2)) E :=
    ∑ c ∈ F.support, monomial (c - Finsupp.single (Fin.last (n + 1)) e) (F.coeff c)
  have hF : F = MvPolynomial.X (Fin.last (n + 1)) ^ e * D := by
    conv_lhs => rw [F.as_sum]
    rw [Finset.mul_sum]
    refine sum_congr rfl fun c hc => ?_
    rw [MvPolynomial.X_pow_eq_monomial, monomial_mul_monomial, one_mul,
      add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (hge c (Finsupp.mem_support_iff.mp hc)))]
  refine ⟨D, hF, ?_⟩
  ext ab
  have hmul : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) _) ^ e * evalBivar E n D =
      MvPowerSeries.X 1 ^ e * U := by
    have hX : evalBivar E n (MvPolynomial.X (Fin.last (n + 1))) = MvPowerSeries.X 1 := by
      simp [evalBivar]
    conv_lhs => rw [← hX, ← map_pow, ← map_mul, ← hF]
    exact h
  have h1 := congrArg (MvPowerSeries.coeff (ab + Finsupp.single 1 e)) hmul
  simpa only [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul,
    ite_eq_left le_add_self, one_mul, add_tsub_cancel_right] using h1

/-- **Multivariate polynomial Furstenberg blowup extraction.**
Given `P_sh(x, y) = (y - ψ(x))^e * Q(x, y)` with `ψ(0) = 0`, `γ = Q(0, 0) ≠ 0`, and `(e : E) ≠ 0`
over a field `E`, there exist polynomials `D_poly, N_poly` with `blowPoly P_sh = y^e * D_poly` and
`y^2 * blowPoly (∂_y P_sh) = y^e * N_poly` such that for every `r : ℕ`, letting
`R_poly = 1 - γ⁻¹ * D_poly` and
`H_poly = (e * γ)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k`, the `[t^r y^r]` coefficient
`bivarLastCoeff r r H_poly` equals the degree-`r` homogeneous part of `ψ`. -/
theorem blowup_furstenberg_extract {E : Type*} [Field E] {n e : ℕ}
    (he_ne : (e : E) ≠ 0) {P_sh : MvPolynomial (Fin (n + 1)) E}
    {ψ : MvPowerSeries (Fin n) E} {Q : MvPowerSeries (Fin (n + 1)) E}
    (hψ0 : MvPowerSeries.constantCoeff ψ = 0)
    (hQ0 : MvPowerSeries.constantCoeff Q ≠ 0)
    (hfac : (P_sh : MvPowerSeries (Fin (n + 1)) E) =
      (MvPowerSeries.X (Fin.last n) - MvPowerSeries.rename Fin.castSucc ψ) ^ e * Q) :
    let γ : E := MvPowerSeries.constantCoeff Q
    ∃ D_poly N_poly : MvPolynomial (Fin (n + 2)) E,
      blowPoly P_sh = MvPolynomial.X (Fin.last (n + 1)) ^ e * D_poly ∧
      MvPolynomial.X (Fin.last (n + 1)) ^ 2 * blowPoly (MvPolynomial.pderiv (Fin.last n) P_sh) =
        MvPolynomial.X (Fin.last (n + 1)) ^ e * N_poly ∧
      ∀ r : ℕ,
        let R_poly : MvPolynomial (Fin (n + 2)) E := 1 - MvPolynomial.C γ⁻¹ * D_poly
        let H_poly : MvPolynomial (Fin (n + 2)) E :=
          MvPolynomial.C ((e : E) * γ)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k
        ∀ s : Fin n →₀ ℕ,
          (bivarLastCoeff r r H_poly).coeff s =
            if s.degree = r then MvPowerSeries.coeff s ψ else 0 := by
  intro γ
  let K := FractionRing (MvPolynomial (Fin n) E)
  let jE : E →+* K := algebraMap E K
  have he1 : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr fun h0 => he_ne (by simp [h0])
  have heK : jE (e : E) ≠ 0 := (map_ne_zero jE).mpr he_ne
  have hγK : jE γ ≠ 0 := (map_ne_zero jE).mpr hQ0
  have hfacK : scaleBivar E n (P_sh : MvPowerSeries (Fin (n + 1)) E) =
      (MvPowerSeries.X 1 - (scaleHomog E n ψ).toMvPowerSeries 0) ^ (1 * e) *
        scaleBivar E n Q := by
    simpa [one_mul, map_mul, map_pow, map_sub, scaleBivar_X_last, scaleBivar_rename_castSucc] using
      congrArg (scaleBivar E n) hfac
  have hDP : MvPowerSeries.pderiv 1 (scaleBivar E n (P_sh : MvPowerSeries (Fin (n + 1)) E)) =
      MvPowerSeries.C (jE (e : E)) *
          (MvPowerSeries.X 1 - (scaleHomog E n ψ).toMvPowerSeries 0) ^ (1 * (e - 1)) *
          scaleBivar E n Q +
        (MvPowerSeries.X 1 - (scaleHomog E n ψ).toMvPowerSeries 0) ^ (1 * e) *
          MvPowerSeries.pderiv 1 (scaleBivar E n Q) := by
    rw [hfacK, Derivation.leibniz, smul_eq_mul, smul_eq_mul, MvPowerSeries.pderiv_pow,
      pderiv_one_X_one_sub_toMvPowerSeries, mul_one, one_mul, one_mul,
      show ((e : ℕ) : MvPowerSeries (Fin 2) K) = MvPowerSeries.C (jE (e : E)) by simp [jE]]
    ring
  obtain ⟨V, U_P, _, S, hUP, hUP0, _, hident, hVdiag, hdiag⟩ :=
    exists_bivarBlowup_quotient_of_leibniz (q := 1) le_rfl he1 heK
      (by rw [constantCoeff_scaleHomog, hψ0, map_zero]) (constantCoeff_scaleBivar Q) hγK hfacK hDP
  rw [one_mul] at hUP
  obtain ⟨D_poly, hD_poly, hD_ev⟩ :=
    exists_div_X_last_pow_of_evalBivar ((evalBivar_blowPoly P_sh).trans hUP)
  have hN_eq : evalBivar E n (MvPolynomial.X (Fin.last (n + 1)) ^ 2 *
        blowPoly (MvPolynomial.pderiv (Fin.last n) P_sh)) =
      MvPowerSeries.X 1 ^ e * (S * (MvPowerSeries.C (jE (e : E)) * U_P)) := by
    rw [map_mul, map_pow, show evalBivar E n (MvPolynomial.X (Fin.last (n + 1))) =
        MvPowerSeries.X 1 by simp [evalBivar], evalBivar_blowPoly, ← scaleBivar_pderiv_last]
    rw [mul_one] at hident
    rw [hident, hUP]
    ring
  obtain ⟨N_poly, hN_poly, hN_ev⟩ := exists_div_X_last_pow_of_evalBivar hN_eq
  refine ⟨D_poly, N_poly, hD_poly, hN_poly, fun r s => ?_⟩
  set R_poly : MvPolynomial (Fin (n + 2)) E := 1 - MvPolynomial.C γ⁻¹ * D_poly
  set H_poly : MvPolynomial (Fin (n + 2)) E :=
    MvPolynomial.C ((e : E) * γ)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k
  have hevC (a : E) : evalBivar E n (MvPolynomial.C a) = MvPowerSeries.C (jE a) := by
    simp [evalBivar, jE, K]
  have hR_ev : evalBivar E n R_poly = 1 - MvPowerSeries.C (jE γ)⁻¹ * U_P := by
    simp only [R_poly, map_sub, map_one, map_mul, hevC, map_inv₀, hD_ev]
  have hR0 : MvPowerSeries.constantCoeff (evalBivar E n R_poly) = 0 := by
    rw [hR_ev, map_sub, map_one, map_mul, MvPowerSeries.constantCoeff_C, hUP0,
      inv_mul_cancel₀ hγK, sub_self]
  have hsub : evalBivar E n H_poly - S = evalBivar E n R_poly ^ (2 * r + 1) * (-S) := by
    have h1 : evalBivar E n (MvPolynomial.C ((e : E) * γ)⁻¹ * N_poly) =
        (1 - evalBivar E n R_poly) * S := by
      have hce : (MvPowerSeries.C (jE (e : E))⁻¹ : MvPowerSeries (Fin 2) K) *
          MvPowerSeries.C (jE (e : E)) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ heK, map_one]
      rw [map_mul, hN_ev, hR_ev, hevC, map_inv₀, map_mul, mul_inv, mul_comm (jE (e : E))⁻¹,
        map_mul]
      calc MvPowerSeries.C (jE γ)⁻¹ * MvPowerSeries.C (jE (e : E))⁻¹ *
              (S * (MvPowerSeries.C (jE (e : E)) * U_P))
          = MvPowerSeries.C (jE γ)⁻¹ * U_P *
              (MvPowerSeries.C (jE (e : E))⁻¹ * MvPowerSeries.C (jE (e : E))) * S := by ring
        _ = (1 - (1 - MvPowerSeries.C (jE γ)⁻¹ * U_P)) * S := by rw [hce]; ring
    rw [show evalBivar E n H_poly =
        (1 - evalBivar E n R_poly) * S * ∑ k ∈ range (2 * r + 1), evalBivar E n R_poly ^ k by
      rw [show H_poly = MvPolynomial.C ((e : E) * γ)⁻¹ * N_poly *
          ∑ k ∈ range (2 * r + 1), R_poly ^ k from rfl, map_mul, h1, map_sum]
      simp only [map_pow], mul_right_comm, mul_comm (1 - evalBivar E n R_poly), geom_sum_mul_neg]
    ring
  have hord : ((bivarIdx r r).degree : ℕ∞) < (evalBivar E n H_poly - S).order := by
    have hdeg : (bivarIdx r r).degree = 2 * r := by
      change (bivarIdx r r).sum (fun _ k => k) = 2 * r
      rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      simp
      omega
    have hle : ((2 * r + 1 : ℕ) : ℕ∞) ≤ (evalBivar E n H_poly - S).order := by
      rw [hsub]
      exact (MvPowerSeries.le_order_pow_of_constantCoeff_eq_zero (2 * r + 1) hR0).trans
        (le_self_add.trans MvPowerSeries.le_order_mul)
    exact lt_of_lt_of_le (Nat.cast_lt.mpr (by omega)) hle
  have hcoeff := MvPowerSeries.coeff_eq_of_lt_order_sub hord
  rw [coeff_evalBivar, ← coeff_bivarDiag, hdiag, pow_one, hVdiag, coeff_scaleHomog] at hcoeff
  have hpoly := IsFractionRing.injective (MvPolynomial (Fin n) E) K hcoeff
  rw [hpoly, ← MvPolynomial.coeff_coe, coe_homogeneousComponentPolynomial,
    MvPowerSeries.coeff_homogeneousComponent]

section SanityChecks

/-- Concrete witness for `blowup_furstenberg_extract` at multiplicity `e = 2` with a non-constant
unit cofactor `Q = 1 + y`: for `P_sh(x, y) = (y - x)^2 * (1 + y)` (`ψ = x`, `γ = 1`), the
`r = 0` boundary vanishes and the `[t^1 y^1]` extraction recovers the coefficient of `x` in `ψ`
(`1`) while vanishing on degree-`0` monomials. -/
private example :
    let P_sh : MvPolynomial (Fin 2) ℚ :=
      (MvPolynomial.X 1 - MvPolynomial.X 0) ^ 2 * (1 + MvPolynomial.X 1)
    ∃ D_poly N_poly : MvPolynomial (Fin 3) ℚ,
      blowPoly P_sh = MvPolynomial.X 2 ^ 2 * D_poly ∧
      MvPolynomial.X 2 ^ 2 * blowPoly (MvPolynomial.pderiv 1 P_sh) =
        MvPolynomial.X 2 ^ 2 * N_poly ∧
      let R_poly : MvPolynomial (Fin 3) ℚ := 1 - MvPolynomial.C (1 : ℚ)⁻¹ * D_poly
      let H_poly (r : ℕ) : MvPolynomial (Fin 3) ℚ :=
        MvPolynomial.C ((2 : ℚ) * 1)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k
      (bivarLastCoeff 0 0 (H_poly 0)).coeff 0 = 0 ∧
      (bivarLastCoeff 1 1 (H_poly 1)).coeff (Finsupp.single 0 1) = 1 ∧
      (bivarLastCoeff 1 1 (H_poly 1)).coeff 0 = 0 := by
  intro P_sh
  let ψ : MvPowerSeries (Fin 1) ℚ := MvPowerSeries.X 0
  let Q : MvPowerSeries (Fin 2) ℚ := 1 + MvPowerSeries.X (Fin.last 1)
  have hψ0 : MvPowerSeries.constantCoeff ψ = 0 := MvPowerSeries.constantCoeff_X 0
  have hQ0 : MvPowerSeries.constantCoeff Q = 1 := by simp [Q]
  have hfac : (P_sh : MvPowerSeries (Fin 2) ℚ) =
      (MvPowerSeries.X (Fin.last 1) - MvPowerSeries.rename Fin.castSucc ψ) ^ 2 * Q := by
    change MvPolynomial.coeToMvPowerSeries.ringHom P_sh = _
    dsimp only [P_sh, ψ, Q]
    simp only [map_mul, map_pow, map_sub, map_add, map_one, MvPowerSeries.rename_X]
    exact congrArg₂ (· * ·)
      (congrArg (· ^ 2)
        (congrArg₂ (· - ·) (MvPolynomial.coe_X (1 : Fin 2)) (MvPolynomial.coe_X (0 : Fin 2))))
      (congrArg (1 + ·) (MvPolynomial.coe_X (1 : Fin 2)))
  obtain ⟨D_poly, N_poly, hD, hN, hExt⟩ :=
    blowup_furstenberg_extract (e := 2) (by norm_num) hψ0 (by rw [hQ0]; exact one_ne_zero) hfac
  refine ⟨D_poly, N_poly, hD, hN, ?_, ?_, ?_⟩
  · simpa [hQ0, hψ0] using hExt 0 0
  · simpa [hQ0, ψ, MvPowerSeries.coeff_X] using hExt 1 (Finsupp.single 0 1)
  · simpa [hQ0] using hExt 1 0

end SanityChecks

end Cslib.RingTheory.PowerSeries
