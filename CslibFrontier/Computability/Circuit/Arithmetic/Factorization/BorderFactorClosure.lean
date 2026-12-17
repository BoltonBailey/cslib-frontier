/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/
module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.Border

import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.BorderAlgebra
import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.ImplicitRootClosure
import CslibFrontier.Computability.Circuit.Arithmetic.Factorization.SymmetricRootFormula
import CslibFrontier.Computability.Circuit.Arithmetic.Gradient
import CslibFrontier.Foundations.Data.MvPolynomial.LowDegreeRoot
import CslibFrontier.Foundations.Data.MvPolynomial.Units
import CslibFrontier.Foundations.RingTheory.PowerSeries.BlowupFurstenberg
import CslibFrontier.Foundations.RingTheory.PowerSeries.MultivariateHensel
import CslibFrontier.Tactic.TotalDegree
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Tactic.Ring

/-!
# Exact-to-Border Polynomial Factorization Bound in Characteristic Zero

This module provides an original self-contained formalization of the exact-to-border multivariate
polynomial factorization bound in characteristic zero inside `namespace Cslib.Circuits.Arithmetic`,
tracking `#14351` and inspired by [BhattacharjeeEtAl2025], [Burgisser2004], and [Furstenberg1967]:
if a nonzero multivariate polynomial $f$ (of arbitrarily high degree) is computed within $s$
arithmetic circuit nodes over a field $\mathbb{F}$ of characteristic zero and $g \mid f$ has total
degree at most $d$, then $g$ is approximated within $\mathrm{poly}(s, d)$ arithmetic circuit nodes
in border complexity (`ApproximatedWithin`).

### Scope note

Internal theorem and page locators in [Burgisser2004], [BhattacharjeeEtAl2025], and
[Furstenberg1967] were not verified against the primary texts, `borderFactorCost s d =
(s + d + 6) ^ 80` is an original unoptimized explicit polynomial bound sufficient for polynomial
exact-to-border closure, and primary-source registration (together with remaining `#14351`
milestones) remains open on `#14351`.

## Main definitions

* `Cslib.Circuits.Arithmetic.borderFactorCost`: explicit polynomial node bound
  `(s + d + 6) ^ 80` for the exact-to-border factorization theorem in characteristic zero.

## Main results

* `Cslib.Circuits.Arithmetic.approximatedWithin_of_dvd`: exact-to-border polynomial factorization
  bound in characteristic zero (`ComputedWithin f s → ApproximatedWithin g (borderFactorCost s d)`).

## References

* [P. Bürgisser, *The complexity of factors of multivariate polynomials*][Burgisser2004].
* [S. Bhattacharjee, M. Kumar, S. S. Rai, V. Ramanathan, R. Saptharishi, and S. Saraf,
  *Closure under factorization from a result of Furstenberg*][BhattacharjeeEtAl2025].
* [H. Furstenberg, *Algebraic functions over finite fields*][Furstenberg1967].
-/

public section

namespace Cslib.Circuits.Arithmetic

open Finset MvPolynomial Cslib.RingTheory.PowerSeries Cslib.Circuits
open scoped LaurentSeries

universe u

/-- Explicit polynomial node bound for the exact-to-border polynomial factorization theorem
(`approximatedWithin_of_dvd`) in characteristic zero. -/
@[expose] def borderFactorCost (s d : ℕ) : ℕ :=
  (s + d + 6) ^ 80

section Helpers

private lemma six_pow_mul_le {R c a k : ℕ} (hR6 : 6 ≤ R) (hc : c ≤ 6 ^ k) :
    c * R ^ a ≤ R ^ (a + k) :=
  (Nat.mul_le_mul_right (R ^ a) (hc.trans (Nat.pow_le_pow_left hR6 k))).trans_eq
    (by rw [← pow_add, add_comm])

private lemma mul_pow_add_le {R m c d e a b k : ℕ} (hR6 : 6 ≤ R) (ha : 1 ≤ a)
    (hm : m ≤ R ^ b) (hd : d ≤ 6) (he : e ≤ 6) (hc : c + 2 ≤ 6 ^ k) :
    m * (c * R ^ a + d) + e ≤ R ^ (a + b + k) := by
  have hRa : 6 ≤ R ^ a := hR6.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ R) ha)
  have hRab : 6 ≤ R ^ (a + b) :=
    hRa.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have h1 : m * (c * R ^ a + d) ≤ (c + 1) * R ^ (a + b) :=
    (Nat.mul_le_mul hm (show c * R ^ a + d ≤ (c + 1) * R ^ a by
      rw [add_mul, one_mul]
      omega)).trans_eq (by rw [mul_left_comm, ← pow_add, add_comm b a])
  have h2 : (c + 2) * R ^ (a + b) ≤ R ^ (a + b + k) := six_pow_mul_le hR6 hc
  rw [show (c + 2) * R ^ (a + b) = (c + 1) * R ^ (a + b) + R ^ (a + b) by ring] at h2
  omega

private lemma approximates_C_scalar {K σ : Type*} [CommRing K] (c : K) :
    Approximates (MvPolynomial.C (HahnSeries.C c) : MvPolynomial σ K⸨X⸩) (MvPolynomial.C c) := by
  simpa only [MvPolynomial.map_C] using approximates_map_C (MvPolynomial.C c : MvPolynomial σ K)

private theorem exists_active_fin_factor {F : Type*} [Field F] {σ : Type*}
    {f g : MvPolynomial σ F} {s d : ℕ} (hf0 : f ≠ 0) (hd : g.totalDegree ≤ d) (hdvd : g ∣ f)
    (hf : ComputedWithin f s) :
    ∃ (n : ℕ) (x : Fin n → σ) (c : Circuit (arithSignature F) n 1)
      (f_fin g_fin : MvPolynomial (Fin n) F),
      n + c.size ≤ s ∧ c.polynomial 0 = f_fin ∧
      MvPolynomial.rename x f_fin = f ∧ MvPolynomial.rename x g_fin = g ∧
      f_fin ≠ 0 ∧ g_fin ∣ f_fin ∧ g_fin.totalDegree ≤ d := by
  classical
  obtain ⟨n₀, x₀, c₀, hn₀, hcf₀⟩ := hf
  let S_vars : Finset σ := univ.image x₀
  let eS : Fin #S_vars ≃ S_vars := S_vars.equivFin.symm
  let x : Fin #S_vars → σ := fun i => (eS i).val
  have hx_inj : Function.Injective x := fun i j hij => eS.injective (Subtype.ext hij)
  let idx : Fin n₀ → Fin #S_vars := fun k => eS.symm ⟨x₀ k, mem_image_of_mem x₀ (mem_univ k)⟩
  let c : Circuit (arithSignature F) #S_vars 1 := c₀.mapInputs idx
  have hren_f : MvPolynomial.rename x (c.polynomial 0) = f := by
    rw [show c.polynomial 0 = MvPolynomial.rename idx (c₀.polynomial 0) from by
        rw [Circuit.polynomial, Circuit.eval_mapInputs, Circuit.rename_polynomial],
      rename_rename, show x ∘ idx = x₀ from funext fun k => by simp [x, idx], hcf₀]
  obtain ⟨u, hfu⟩ := hdvd
  have hg_vars : (g.vars : Set σ) ⊆ Set.range x := fun w hw => by
    have hwf : w ∈ f.vars := by
      rw [Finset.mem_coe, mem_vars_iff_degreeOf_ne_zero] at hw
      rw [mem_vars_iff_degreeOf_ne_zero, hfu, degreeOf_mul_eq (left_ne_zero_of_mul (hfu ▸ hf0))
        (right_ne_zero_of_mul (hfu ▸ hf0))]
      omega
    obtain ⟨i, _, hi⟩ := mem_vars_rename x (c.polynomial 0) (hren_f.symm ▸ hwf)
    exact ⟨i, hi⟩
  obtain ⟨g_fin, hren_g⟩ := exists_rename_eq_of_vars_subset_range g x hx_inj hg_vars
  have hdvd_fin : g_fin ∣ c.polynomial 0 := by
    have h := map_dvd (killCompl hx_inj) ⟨u, hfu⟩
    rwa [← hren_g, ← hren_f, killCompl_rename_app, killCompl_rename_app] at h
  have hg_fin_deg : g_fin.totalDegree ≤ d := by
    refine le_trans ?_ hd
    rw [← hren_g, MvPolynomial.totalDegree, MvPolynomial.totalDegree,
      MvPolynomial.support_rename_of_injective hx_inj, Finset.sup_image]
    exact Finset.sup_le fun m hm => le_sup_of_le hm (by
      change m.degree ≤ (m.mapDomain x).degree
      rw [Finsupp.degree_mapDomain])
  refine ⟨#S_vars, x, c, c.polynomial 0, g_fin, ?_, rfl, hren_f, hren_g,
    fun h0 => hf0 (by rw [← hren_f, h0, map_zero]), hdvd_fin, hg_fin_deg⟩
  rw [Circuit.mapInputs_size]
  have hn_le : #S_vars ≤ n₀ := card_image_le.trans (by simp)
  omega

end Helpers

section BorderClosureMain

private theorem computedWithin_preproc_and_deriv {F : Type*} [Field F] {n s : ℕ}
    (a b : Fin n → F) (c : Circuit (arithSignature F) n 1) (hs : n + c.size ≤ s) :
    ComputedWithin (preprocPoly a b (c.polynomial 0)) (26 * s + 3) ∧
    ComputedWithin (MvPolynomial.pderiv (Fin.last n) (preprocPoly a b (c.polynomial 0)))
      (26 * s + 3) := by
  let U := MvPolynomial (Fin (n + 1)) F
  let I : Interpretation (arithSignature F) U := arithInterpretationWith F MvPolynomial.C
  let aff (i : Fin n) : (Fin (n + 1) → U) → U :=
    fun z => z i.castSucc + MvPolynomial.C (a i) * z (Fin.last n) + MvPolynomial.C (b i)
  have haff (i : Fin n) : Synthesis I (inputs (n + 1)) {aff i} 5 := by
    have hmul := Synthesis.combine (result := fun z => MvPolynomial.C (a i) * z (Fin.last n))
      (Synthesis.arith_const (R := U) (constant := MvPolynomial.C) (s := inputs (n + 1)) (a i))
      (Synthesis.of_mem (Set.mem_range_self (Fin.last n)))
      (Synthesis.arith_mul (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    have hadd1 := Synthesis.combine
      (result := fun z => z i.castSucc + MvPolynomial.C (a i) * z (Fin.last n))
      (Synthesis.of_mem (Set.mem_range_self i.castSucc)) hmul
      (Synthesis.arith_add (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    exact (Synthesis.combine (result := aff i) hadd1
      (Synthesis.arith_const (R := U) (constant := MvPolynomial.C) (s := inputs (n + 1)) (b i))
      (Synthesis.arith_add (Set.mem_insert _ _)
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)))).mono le_rfl le_rfl (by omega)
  obtain ⟨d_pre, hd_comp, hd_size⟩ :=
    (Synthesis.family aff (fun _ => 5) haff).exists_circuit_outputs
  let c_Pf : Circuit (arithSignature F) (n + 1) 1 := c.comp d_pre
  have hcPf_poly : c_Pf.polynomial 0 = preprocPoly a b (c.polynomial 0) := by
    rw [Circuit.polynomial, Circuit.eval_comp, hd_comp, ← Circuit.aeval_polynomial_mvPolynomial]
    rfl
  have hcPf_size : c_Pf.size ≤ 5 * s := by
    rw [Circuit.size_comp]
    simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hd_size
    omega
  obtain ⟨c_grad, hcg_size, -, hcg0, hcg_der⟩ := c_Pf.exists_gradient 0
  refine ⟨⟨n + 1, id, ⟨c_grad.program, fun _ => c_grad.outputs 0⟩,
      by change n + 1 + c_grad.size ≤ 26 * s + 3; omega, ?_⟩,
    ⟨n + 1, id, ⟨c_grad.program, fun _ => c_grad.outputs (Fin.last n).succ⟩,
      by change n + 1 + c_grad.size ≤ 26 * s + 3; omega, ?_⟩⟩
  · rw [rename_id, AlgHom.id_apply]
    exact hcg0.trans hcPf_poly
  · rw [rename_id, AlgHom.id_apply]
    exact (hcg_der (Fin.last n)).trans (by rw [hcPf_poly])

private theorem evalLaurentLastTwo_blow_eq_affine {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} (α α_i β_j : E) (P : MvPolynomial (Fin (n + 1)) F) :
    evalLaurentLastTwo α_i β_j
      (blowPoly (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P)) =
    aeval (Fin.lastCases (MvPolynomial.C (HahnSeries.single 1 β_j + HahnSeries.C α))
        fun k : Fin n => MvPolynomial.C (HahnSeries.single 2 (α_i * β_j)) * X k)
      (MvPolynomial.map ((HahnSeries.C : E →+* E⸨X⸩).comp (algebraMap F E)) P) := by
  let Φ₁ : MvPolynomial (Fin (n + 1)) F →+* MvPolynomial (Fin n) E⸨X⸩ :=
    (evalLaurentLastTwo α_i β_j).comp
      ((blowPoly : MvPolynomial (Fin (n + 1)) E →ₐ[E] _).toRingHom.comp
        (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E))).toRingHom)
  let Φ₂ : MvPolynomial (Fin (n + 1)) F →+* MvPolynomial (Fin n) E⸨X⸩ :=
    (aeval (Fin.lastCases (MvPolynomial.C (HahnSeries.single 1 β_j + HahnSeries.C α))
        fun k : Fin n => MvPolynomial.C (HahnSeries.single 2 (α_i * β_j)) * X k) :
      MvPolynomial (Fin (n + 1)) E⸨X⸩ →ₐ[E⸨X⸩] _).toRingHom.comp
        (MvPolynomial.map ((HahnSeries.C : E →+* E⸨X⸩).comp (algebraMap F E)))
  have hhom : Φ₁ = Φ₂ := MvPolynomial.ringHom_ext
    (fun c => by simp [Φ₁, Φ₂, MvPolynomial.shift])
    (fun k => Fin.lastCases
      (by simp [Φ₁, Φ₂, MvPolynomial.shift])
      (fun i => by
        simp only [Φ₁, Φ₂, RingHom.coe_comp, AlgHom.toRingHom_eq_coe, Function.comp_apply,
          RingHom.coe_coe, MvPolynomial.shift_X, Fin.lastCases_castSucc, map_zero, add_zero,
          blowPoly_X_castSucc, map_mul, evalLaurentLastTwo_X_castSucc_castSucc,
          evalLaurentLastTwo_X_castSucc_last, evalLaurentLastTwo_X_last, MvPolynomial.map_X,
          aeval_X]
        rw [mul_assoc, ← MvPolynomial.C_mul, HahnSeries.single_mul_single, mul_comm (X i)]
        rfl) k)
  simpa only [Φ₁, Φ₂, RingHom.coe_comp, AlgHom.toRingHom_eq_coe, Function.comp_apply,
    RingHom.coe_coe] using RingHom.congr_fun hhom P

private theorem computedWithin_eval_blow_DN {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n s e : ℕ} {P_f : MvPolynomial (Fin (n + 1)) F}
    (hPf_cw : ComputedWithin P_f (26 * s + 3))
    (hdPf_cw : ComputedWithin (MvPolynomial.pderiv (Fin.last n) P_f) (26 * s + 3))
    {α : E} {D_poly N_poly : MvPolynomial (Fin (n + 2)) E}
    (hD_poly : blowPoly (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P_f) =
      MvPolynomial.X (Fin.last (n + 1)) ^ e * D_poly)
    (hN_poly : MvPolynomial.X (Fin.last (n + 1)) ^ 2 *
        blowPoly (MvPolynomial.pderiv (Fin.last n)
          (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P_f)) =
      MvPolynomial.X (Fin.last (n + 1)) ^ e * N_poly)
    (α_i β_j : E) (hβ : β_j ≠ 0) :
    ComputedWithin (evalLaurentLastTwo α_i β_j D_poly) (130 * s + 17) ∧
    ComputedWithin (evalLaurentLastTwo α_i β_j N_poly) (130 * s + 19) := by
  have heval_aff (P : MvPolynomial (Fin (n + 1)) F) (hP : ComputedWithin P (26 * s + 3)) :
      ComputedWithin
        (evalLaurentLastTwo α_i β_j
          (blowPoly (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P)))
        (130 * s + 15) := by
    rw [evalLaurentLastTwo_blow_eq_affine]
    refine (ComputedWithin.of_isAffineProjection (hP.map _) ⟨_, fun k => ?_, rfl⟩).mono (by omega)
    exact Fin.lastCases (Or.inl ⟨HahnSeries.single 1 β_j + HahnSeries.C α, Fin.lastCases_last⟩)
      (fun i => Or.inr ⟨i, HahnSeries.single 2 (α_i * β_j), 0, by simp⟩) k
  have hy_eval (m : ℕ) : evalLaurentLastTwo α_i β_j
      (X (Fin.last (n + 1)) ^ m : MvPolynomial (Fin (n + 2)) E) =
      MvPolynomial.C (HahnSeries.single (m : ℤ) (β_j ^ m)) := by
    rw [map_pow, evalLaurentLastTwo_X_last, ← C_pow, HahnSeries.single_pow, nsmul_eq_mul, mul_one]
  have hinv_e : HahnSeries.single (-(e : ℤ)) ((β_j ^ e)⁻¹) *
      HahnSeries.single (e : ℤ) (β_j ^ e) = 1 := by
    rw [HahnSeries.single_mul_single, neg_add_cancel, inv_mul_cancel₀ (pow_ne_zero e hβ)]
    rfl
  have hD_eq : evalLaurentLastTwo α_i β_j D_poly =
      MvPolynomial.C (HahnSeries.single (-(e : ℤ)) ((β_j ^ e)⁻¹)) *
        evalLaurentLastTwo α_i β_j
          (blowPoly (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P_f)) := by
    rw [hD_poly, map_mul, hy_eval e, ← mul_assoc, ← map_mul, hinv_e, map_one, one_mul]
  have hN_eq : evalLaurentLastTwo α_i β_j N_poly =
      MvPolynomial.C (HahnSeries.single (2 - (e : ℤ)) (β_j ^ 2 * (β_j ^ e)⁻¹)) *
        evalLaurentLastTwo α_i β_j
          (blowPoly (MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E))
            (MvPolynomial.pderiv (Fin.last n) P_f))) := by
    have h1 := congrArg (evalLaurentLastTwo α_i β_j) hN_poly
    rw [map_mul, map_mul, hy_eval 2, hy_eval e, MvPolynomial.pderiv_shift] at h1
    have h2 := congrArg (MvPolynomial.C (HahnSeries.single (-(e : ℤ)) ((β_j ^ e)⁻¹)) * ·) h1
    rw [← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul, hinv_e, map_one, one_mul,
      HahnSeries.single_mul_single] at h2
    rw [← h2, show (2 - (e : ℤ)) = -(e : ℤ) + ((2 : ℕ) : ℤ) by push_cast; ring,
      mul_comm (β_j ^ 2)]
  exact ⟨hD_eq ▸ ((computedWithin_C _).mul (heval_aff P_f hPf_cw)).mono (by omega),
    hN_eq ▸ ((computedWithin_C _).mul
      (heval_aff (MvPolynomial.pderiv (Fin.last n) P_f) hdPf_cw)).mono (by omega)⟩

private lemma border_hterm_arith {s R : ℕ} (hsR : s ≤ R) (hR6 : 6 ≤ R) :
    1 + (1 + (130 * s + 19) + 1 + (2 * R * (2 * R * (130 * R + 1) + 2) + 1) + 1) + 1 ≤
      800 * R ^ 3 := by
  have hR2 : 6 * R ≤ R ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right R hR6
  have hR3 : 6 * R ^ 2 ≤ R ^ 3 := (Nat.mul_le_mul_right (R ^ 2) hR6).trans_eq (pow_succ' R 2).symm
  nlinarith

private theorem border_approx_hensel_root {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] {n s d e : ℕ} (he1 : 1 ≤ e)
    {P_f P_h P_q : MvPolynomial (Fin (n + 1)) F}
    (hfac : P_f = P_h ^ e * P_q)
    (hsep : (specZeroPoly P_h).Separable)
    (hcop : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q))
    (hPf_cw : ComputedWithin P_f (26 * s + 3))
    (hdPf_cw : ComputedWithin (MvPolynomial.pderiv (Fin.last n) P_f) (26 * s + 3))
    {α : E} (hroot : ((specZeroPoly P_h).map (algebraMap F E)).eval α = 0) :
    ∃ Q_E : MvPolynomial (Fin n) E⸨X⸩,
      Approximates Q_E (MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h α)) ∧
      ComputedWithin Q_E ((s + d + 6) ^ 11) := by
  have _ : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  obtain ⟨Q_ps, hψ0, _, hfac_ps⟩ := mvPoly_taylor_factor_pow hfac hsep hcop hroot
  set ψ : MvPowerSeries (Fin n) E := mvHenselRoot P_h α - MvPowerSeries.C α
  have hsh_eq : MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P_f =
      aeval (Fin.lastCases (X (Fin.last n) + C α) fun i => X i.castSucc)
        (MvPolynomial.map (algebraMap F E) P_f) := by
    rw [← MvPolynomial.shift_map (Fin.lastCases α fun _ : Fin n => (0 : E)) P_f, MvPolynomial.shift]
    exact congrArg (fun g => aeval g _) (funext (Fin.lastCases (by simp) fun _ => by simp))
  obtain ⟨D_poly, N_poly, hD_poly, hN_poly, hH_extract⟩ :=
    blowup_furstenberg_extract (Nat.cast_ne_zero.mpr (by omega) : (e : E) ≠ 0)
      (P_sh := MvPolynomial.shift (Fin.lastCases α fun _ : Fin n => (0 : E)) P_f) hψ0 hfac_ps.1
      (hsh_eq.symm ▸ hfac_ps.2)
  set γ : E := MvPowerSeries.constantCoeff Q_ps
  set R_poly : MvPolynomial (Fin (n + 2)) E := 1 - MvPolynomial.C γ⁻¹ * D_poly
  let nodes₁ (r : ℕ) : Fin (r + 1) ↪ E :=
    ⟨fun i => (i.val : E), fun i j h => Fin.ext (Nat.cast_injective h)⟩
  let nodes₂ (r : ℕ) : Fin (r + 1) ↪ E :=
    ⟨fun j => (j.val + 1 : E), fun i j h => Fin.ext (Nat.cast_injective (add_right_cancel h))⟩
  let H_poly (r : ℕ) : MvPolynomial (Fin (n + 2)) E :=
    MvPolynomial.C ((e : E) * γ)⁻¹ * N_poly * ∑ k ∈ range (2 * r + 1), R_poly ^ k
  let Q_r (r : ℕ) : MvPolynomial (Fin n) E⸨X⸩ :=
    ∑ ij : Fin (r + 1) × Fin (r + 1),
      MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
        (borderInterpWeight (nodes₁ r) ij.1 * borderInterpWeight (nodes₂ r) ij.2)) *
      evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) (H_poly r)
  let Q_E : MvPolynomial (Fin n) E⸨X⸩ := MvPolynomial.C (HahnSeries.C α) + ∑ r ∈ Icc 1 d, Q_r r
  have hQ_E_approx : Approximates Q_E (MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h α)) := by
    have hsum_target : MvPolynomial.C α + ∑ r ∈ Icc 1 d, bivarLastCoeff r r (H_poly r) =
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h α) := by
      ext u
      rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_C, MvPolynomial.coeff_sum,
        sum_congr rfl fun r _ => hH_extract r u, Finset.sum_ite_eq,
        MvPowerSeries.coeff_truncTotal_eq_ite]
      rcases eq_or_ne u 0 with rfl | hu0
      · rw [ite_eq_left rfl, ite_eq_right (by simp), add_zero, ite_eq_left (by simp)]
        exact (sub_eq_zero.mp (by simpa [ψ] using hψ0)).symm
      · have hdeg_pos : 1 ≤ u.degree :=
          Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff u).mp hu0)
        by_cases hud : u.degree ≤ d <;> simp [mem_Icc, hdeg_pos, hud,
          ψ, MvPowerSeries.coeff_C, hu0]
    rw [← hsum_target]
    exact (approximates_C_scalar α).add (Approximates.sum (Icc 1 d) fun r _ =>
      approximates_bivarBorderInterp (nodes₁ r) (nodes₂ r) (H_poly r))
  have hQ_E_cw : ComputedWithin Q_E ((s + d + 6) ^ 11) := by
    set R := s + d + 6
    have hR6 : 6 ≤ R := by omega
    have hQr_cw : ∀ r ∈ Icc 1 d, ComputedWithin (Q_r r) (R ^ 9) := fun r hr => by
      have hrd : r ≤ d := (mem_Icc.mp hr).2
      have hterm (ij : Fin (r + 1) × Fin (r + 1)) :
          ComputedWithin
            (MvPolynomial.C (HahnSeries.single (-(2 * r : ℤ))
                (borderInterpWeight (nodes₁ r) ij.1 * borderInterpWeight (nodes₂ r) ij.2)) *
              evalLaurentLastTwo (nodes₁ r ij.1) (nodes₂ r ij.2) (H_poly r)) (800 * R ^ 3) := by
        let ev := evalLaurentLastTwo (n := n) (nodes₁ r ij.1) (nodes₂ r ij.2)
        have hβ : nodes₂ r ij.2 ≠ 0 := by
          change ((ij.2.val : E) + 1) ≠ 0
          rw [← Nat.cast_succ]
          exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
        obtain ⟨hD, hN⟩ :=
          computedWithin_eval_blow_DN hPf_cw hdPf_cw hD_poly hN_poly _ _ hβ
        have hR_ev : ComputedWithin (ev R_poly) (130 * R) := by
          rw [show ev R_poly = MvPolynomial.C 1 + MvPolynomial.C (HahnSeries.C (-γ⁻¹)) *
              ev D_poly by
            dsimp only [ev, R_poly]
            rw [map_sub, map_one, map_mul, evalLaurentLastTwo_C, map_one, map_neg, map_neg]
            ring]
          exact ((computedWithin_C _).add ((computedWithin_C _).mul hD)).mono (by omega)
        have hsum_ev : ComputedWithin (∑ k ∈ range (2 * r + 1), ev R_poly ^ k)
            (2 * R * (2 * R * (130 * R + 1) + 2) + 1) := by
          refine (ComputedWithin.sum (range (2 * r + 1)) fun k hk => ?_).mono (by
            rw [card_range]
            exact Nat.add_le_add_right
              (Nat.mul_le_mul_right _ (show 2 * r + 1 ≤ 2 * R by omega)) 1)
          have hprod := ComputedWithin.prod (range k) (f := fun _ => ev R_poly) fun _ _ => hR_ev
          rw [prod_const, card_range] at hprod
          exact hprod.mono (Nat.add_le_add_right
            (Nat.mul_le_mul_right _ (show k ≤ 2 * R by have := mem_range.mp hk; omega)) 1)
        have hH_ev : ev (H_poly r) = MvPolynomial.C (HahnSeries.C ((e : E) * γ)⁻¹) * ev N_poly *
            ∑ k ∈ range (2 * r + 1), ev R_poly ^ k := by
          dsimp only [ev, H_poly]
          rw [map_mul, map_mul, map_sum, evalLaurentLastTwo_C]
          exact congrArg _ (sum_congr rfl fun k _ => map_pow _ _ _)
        change ComputedWithin (_ * ev (H_poly r)) _
        rw [hH_ev]
        exact ((computedWithin_C _).mul (((computedWithin_C _).mul hN).mul hsum_ev)).mono
          (border_hterm_arith (by omega) hR6)
      refine (ComputedWithin.sum univ fun ij _ => hterm ij).mono ?_
      simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
      exact mul_pow_add_le (b := 2) (k := 4) hR6 (by omega)
        (by rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)) (by omega) (by omega) (by norm_num)
    refine ((computedWithin_C _).add (ComputedWithin.sum (Icc 1 d) hQr_cw)).mono ?_
    have hcard : #(Icc 1 d) ≤ R ^ 1 := by simp; omega
    have hle : #(Icc 1 d) * (R ^ 9 + 1) + 3 ≤ R ^ 11 := by
      simpa only [one_mul] using mul_pow_add_le (c := 1) (d := 1) (e := 3) (a := 9) (b := 1)
        (k := 1) hR6 (by omega) hcard (by omega) (by omega) (by norm_num)
    omega
  exact ⟨Q_E, hQ_E_approx, hQ_E_cw⟩

private theorem exists_fin_roots_of_monic_map {F L : Type*} [Field F] [Field L]
    [IsAlgClosed L] [Algebra F L] {μ : Polynomial F} (hμ_mon : μ.Monic) :
    ∃ β : Fin μ.natDegree → L,
      μ.map (algebraMap F L) =
        ∏ i : Fin μ.natDegree, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) := by
  have hsplit : Polynomial.Splits (μ.map (algebraMap F L)) := IsAlgClosed.splits _
  let rootsList := (μ.map (algebraMap F L)).roots.toList
  have hlen : rootsList.length = μ.natDegree := by
    rw [Multiset.length_toList, ← Polynomial.Splits.natDegree_eq_card_roots hsplit,
      Polynomial.natDegree_map_eq_of_injective (algebraMap F L).injective]
  refine ⟨fun i => rootsList.get (Fin.cast hlen.symm i), ?_⟩
  rw [Polynomial.Splits.eq_prod_roots_of_monic hsplit (hμ_mon.map _),
    show (μ.map (algebraMap F L)).roots = ↑rootsList from (Multiset.coe_toList _).symm,
    Multiset.map_coe, Multiset.prod_coe]
  conv_lhs => rw [← List.ofFn_get rootsList, List.map_ofFn, Fin.prod_ofFn]
  exact Finset.prod_equiv (finCongr hlen) (fun _ => by simp) fun _ _ => rfl

private lemma adjoinRoot_eval_specZeroPoly_eq_zero {F : Type*} [Field F] {n : ℕ}
    {P_h : MvPolynomial (Fin (n + 1)) F} {μ : Polynomial F} [Fact (Irreducible μ)]
    (hμ_dvd : μ ∣ specZeroPoly P_h) :
    ((specZeroPoly P_h).map (algebraMap F (AdjoinRoot μ))).eval (AdjoinRoot.root μ) = 0 := by
  obtain ⟨v, hv⟩ := hμ_dvd
  rw [hv, Polynomial.map_mul, Polynomial.eval_mul, Polynomial.eval_map, ← Polynomial.aeval_def,
    AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]

private theorem aw_prod_truncTotal_mvHenselRoot {F L : Type u} [Field F] [CharZero F]
    [Field L] [Algebra F L] {n d : ℕ}
    {P_h : MvPolynomial (Fin (n + 1)) F}
    {μ : Polynomial F} (hμ_mon : μ.Monic) (hμ_irr : Irreducible μ)
    (β : Fin μ.natDegree → L)
    (hμ_split : μ.map (algebraMap F L) =
      ∏ i : Fin μ.natDegree, ((Polynomial.X : Polynomial L) - Polynomial.C (β i))) :
    haveI : Fact (Irreducible μ) := ⟨hμ_irr⟩
    let E := AdjoinRoot μ
    let d_u := μ.natDegree
    let B : Module.Basis (Fin d_u) F E :=
      (AdjoinRoot.powerBasis' hμ_mon).basis.reindex (finCongr (AdjoinRoot.powerBasis'_dim hμ_mon))
    let P_E : MvPolynomial (Fin n) E :=
      MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (AdjoinRoot.root μ))
    let g_P (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F :=
      if hs : s_idx.val < d_u then MvPolynomial.mapLinear (B.coord ⟨s_idx.val, hs⟩) P_E else 0
    let a_P (r_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F := MvPolynomial.C (μ.coeff r_idx.val)
    let h_P (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F :=
      MvPolynomial.C (if s_idx.val = 0 then (1 : F) else 0)
    let hchar_aw : CharZeroOrGt F (max (d_u ^ 2) (d_u ^ 2 * d_u + d_u)) :=
      CharZeroOrGt.of_charZero F _
    MvPolynomial.map (algebraMap F L)
      (aeval (awInputs a_P g_P h_P) (awUniversalFormula d_u d_u hchar_aw d_u).polynomial) =
      ∏ i : Fin d_u, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β i)) := by
  classical
  have _ : Fact (Irreducible μ) := ⟨hμ_irr⟩
  intro E d_u B P_E g_P a_P h_P hchar_aw
  let α : E := AdjoinRoot.root μ
  let ι : F →+* L := algebraMap F L
  let φ : MvPolynomial (Fin n) F →ₐ[F] MvPolynomial (Fin n) L :=
    MvPolynomial.mapAlgHom (Algebra.ofId F L)
  let a_fn (r : ℕ) := if hr : r < d_u + 1 then a_P ⟨r, hr⟩ else 0
  let g_fn (s : ℕ) := if hs : s < d_u + 1 then g_P ⟨s, hs⟩ else 0
  let h_fn (s : ℕ) := if hs : s < d_u + 1 then h_P ⟨s, hs⟩ else 0
  rw [aeval_awInputs_awUniversal]
  have hfact : (d_u.factorial : F) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d_u)
  have hprod_C : (∏ i : Fin d_u, (Polynomial.X - Polynomial.C (MvPolynomial.C (β i)) :
      Polynomial (MvPolynomial (Fin n) L))) = Polynomial.map MvPolynomial.C (μ.map ι) := by
    rw [hμ_split, Polynomial.map_prod]
    exact prod_congr rfl fun i _ => by simp
  have ha_cond (r : ℕ) (hr : r ≤ d_u) : φ (a_fn r) = (Polynomial.C (φ (a_fn d_u)) *
      ∏ i : Fin d_u, (Polynomial.X - Polynomial.C (MvPolynomial.C (β i)))).coeff r := by
    simp only [a_fn, dite_eq_left (Nat.lt_succ_of_le hr), dite_eq_left (Nat.lt_succ_self d_u), φ,
      a_P, MvPolynomial.mapAlgHom_apply, MvPolynomial.map_C,
      show μ.coeff d_u = 1 from hμ_mon.coeff_natDegree, map_one, one_mul, hprod_C,
      Polynomial.coeff_map, ι]
    rfl
  have hu_cond (i : Fin d_u) : (∑ s ∈ range (d_u + 1), φ (h_fn s) * MvPolynomial.C (β i) ^ s) *
      1 = 1 := by
    rw [mul_one, Finset.sum_eq_single 0]
    · simp [φ, h_fn, h_P]
    · exact fun s _ hs0 => by simp [φ, h_fn, h_P, hs0]
    · exact fun h0 => absurd (mem_range.mpr (Nat.succ_pos _)) h0
  have haw := (coeff_awPhiPoly_map F φ hfact (a := a_fn) (g := g_fn) (h := h_fn)
    (fun i => MvPolynomial.C (β i)) (fun _ => 1) ha_cond hu_cond).2 d_u
  have hden1 : φ (a_fn d_u) ^ (d_u * d_u) *
      ∏ i : Fin d_u, ∑ s ∈ range (d_u + 1), φ (h_fn s) * MvPolynomial.C (β i) ^ s = 1 := by
    rw [show φ (a_fn d_u) = 1 by
      simp [φ, a_fn, a_P, show μ.coeff d_u = 1 from hμ_mon.coeff_natDegree], one_pow, one_mul]
    exact prod_eq_one fun i _ => by simpa using hu_cond i
  have hval_i (i : Fin d_u) : (∑ s ∈ range (d_u + 1), φ (g_fn s) * MvPolynomial.C (β i) ^ s) *
      1 = MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β i)) := by
    rw [mul_one]
    have hα_root : Polynomial.aeval (β i) μ = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map, hμ_split, Polynomial.eval_prod]
      exact Finset.prod_eq_zero (mem_univ i) (by simp)
    let lift_i : E →ₐ[F] L := AdjoinRoot.liftAlgHom μ (Algebra.ofId F L) (β i)
      (by simpa [Polynomial.aeval_def] using hα_root)
    have hlift_α : lift_i α = β i :=
      AdjoinRoot.liftAlgHom_root (p := μ) (Algebra.ofId F L) (β i) _
    rw [← hlift_α, ← mvHenselRoot_map_algHom P_h lift_i α,
      show MvPowerSeries.truncTotal (d + 1)
          (MvPowerSeries.map lift_i.toRingHom (mvHenselRoot P_h α)) =
        MvPolynomial.map lift_i.toRingHom P_E by
          ext u
          rw [MvPowerSeries.coeff_truncTotal_eq_ite, MvPolynomial.coeff_map,
            MvPowerSeries.coeff_truncTotal_eq_ite, MvPowerSeries.coeff_map]
          split_ifs <;> simp [α]]
    ext u
    rw [MvPolynomial.coeff_sum, MvPolynomial.coeff_map, Finset.sum_range_succ,
      show g_fn d_u = 0 by simp [g_fn, g_P], map_zero, zero_mul, AddMonoidAlgebra.coeff_zero,
      zero_apply, add_zero, ← Fin.sum_univ_eq_sum_range]
    change _ = lift_i (P_E.coeff u)
    conv_rhs => rw [← B.sum_repr (P_E.coeff u), map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul, Algebra.smul_def,
      show B j = α ^ (j : ℕ) by simp [B, α, AdjoinRoot.powerBasis'_gen], map_pow, hlift_α,
      ← C_pow, mul_comm, coeff_C_mul, mul_comm]
    simp only [φ, g_fn, g_P, MvPolynomial.mapAlgHom_apply, dite_eq_left (Nat.lt_succ_of_lt j.isLt),
      dite_eq_left j.isLt, MvPolynomial.coeff_map, MvPolynomial.coeff_mapLinear]
    rfl
  change φ _ = _
  rw [haw, hden1, one_mul, Finset.esymm_map_val,
    show powersetCard d_u (univ : Finset (Fin d_u)) = {univ} by
      convert powersetCard_self (univ : Finset (Fin d_u)); simp,
    sum_singleton]
  exact prod_congr rfl fun i _ => hval_i i

private theorem border_approx_irred_factor_of_mu {F : Type u} [Field F] [CharZero F]
    {n s d e : ℕ} (he1 : 1 ≤ e)
    {P_f P_h P_q : MvPolynomial (Fin (n + 1)) F}
    (hfac : P_f = P_h ^ e * P_q)
    (hsep : (specZeroPoly P_h).Separable)
    (hcop : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q))
    (hPf_cw : ComputedWithin P_f (26 * s + 3))
    (hdPf_cw : ComputedWithin (MvPolynomial.pderiv (Fin.last n) P_f) (26 * s + 3))
    {μ : Polynomial F} (hμ_mon : μ.Monic) (hμ_irr : Irreducible μ)
    (hμ_dvd : μ ∣ specZeroPoly P_h) (hμ_deg : μ.natDegree ≤ d) :
    let d_u := μ.natDegree
    ∃ (Q_u : MvPolynomial (Fin n) F⸨X⸩) (Φ_u : MvPolynomial (Fin n) F),
      Approximates Q_u Φ_u ∧
      ComputedWithin Q_u ((s + d + 6) ^ 47) ∧
      Φ_u.totalDegree ≤ d_u * d ∧
      ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra F L] (β : Fin d_u → L),
        μ.map (algebraMap F L) =
          ∏ i : Fin d_u, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) →
        MvPolynomial.map (algebraMap F L) Φ_u =
          ∏ i : Fin d_u, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β i)) := by
  classical
  have _ : Fact (Irreducible μ) := ⟨hμ_irr⟩
  let E := AdjoinRoot μ
  let d_u := μ.natDegree
  let B : Module.Basis (Fin d_u) F E :=
    (AdjoinRoot.powerBasis' hμ_mon).basis.reindex (finCongr (AdjoinRoot.powerBasis'_dim hμ_mon))
  obtain ⟨Q_E, hQ_E_approx, hQ_E_cw⟩ :=
    border_approx_hensel_root (E := E) he1 hfac hsep hcop hPf_cw hdPf_cw
      (adjoinRoot_eval_specZeroPoly_eq_zero hμ_dvd)
  set P_E : MvPolynomial (Fin n) E :=
    MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (AdjoinRoot.root μ))
  let g_Q (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F⸨X⸩ :=
    if hs : s_idx.val < d_u then
      MvPolynomial.mapLinear
        (Cslib.RingTheory.LaurentSeries.mapLinear (B.coord ⟨s_idx.val, hs⟩)) Q_E
    else 0
  let g_P (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F :=
    if hs : s_idx.val < d_u then MvPolynomial.mapLinear (B.coord ⟨s_idx.val, hs⟩) P_E else 0
  let a_Q (r_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F⸨X⸩ :=
    MvPolynomial.C (HahnSeries.C (μ.coeff r_idx.val))
  let a_P (r_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F := MvPolynomial.C (μ.coeff r_idx.val)
  let h_Q (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F⸨X⸩ :=
    MvPolynomial.C (HahnSeries.C (if s_idx.val = 0 then (1 : F) else 0))
  let h_P (s_idx : Fin (d_u + 1)) : MvPolynomial (Fin n) F :=
    MvPolynomial.C (if s_idx.val = 0 then (1 : F) else 0)
  have hchar_aw : CharZeroOrGt F (max (d_u ^ 2) (d_u ^ 2 * d_u + d_u)) :=
    CharZeroOrGt.of_charZero F _
  let F_aw : SPFormula F ((d_u + 1) + (d_u + 1) + (d_u + 1)) :=
    awUniversalFormula d_u d_u hchar_aw d_u
  let Q_u : MvPolynomial (Fin n) F⸨X⸩ :=
    aeval (awInputs a_Q g_Q h_Q) (MvPolynomial.map (HahnSeries.C : F →+* F⸨X⸩) F_aw.polynomial)
  let Φ_u : MvPolynomial (Fin n) F := aeval (awInputs a_P g_P h_P) F_aw.polynomial
  have hQ_u_approx : Approximates Q_u Φ_u :=
    (approximates_map_C F_aw.polynomial).aeval <|
      Fin.addCases (Fin.addCases
        (fun _ => by rw [awInputs_left_left, awInputs_left_left]; exact approximates_C_scalar _)
        fun s_idx => by
          simp only [awInputs_left_right, g_Q, g_P]
          split_ifs with hs
          · exact approximates_mapMvLinear _ hQ_E_approx
          · simpa using approximates_C_scalar (σ := Fin n) (0 : F))
        fun _ => by rw [awInputs_right, awInputs_right]; exact approximates_C_scalar _
  have hQ_u_cw : ComputedWithin Q_u ((s + d + 6) ^ 47) := by
    set R := s + d + 6
    have ⟨hR6, hdu_R⟩ : 6 ≤ R ∧ d_u ≤ R := by omega
    have hS_in : ∀ k, ComputedWithin (awInputs a_Q g_Q h_Q k) (R ^ 16) :=
      Fin.addCases (Fin.addCases
        (fun _ => by simpa using (computedWithin_C _).mono (Nat.one_le_pow 16 R (by omega)))
        fun s_idx => by
          simp only [awInputs_left_right, g_Q]
          split_ifs with hs
          · refine (computedWithin_coord_descent B hQ_E_cw ⟨s_idx.val, hs⟩).mono ?_
            have h2 : d_u * (4 * d_u ^ 2 + 2) + 1 ≤ R ^ 5 :=
              (Nat.add_le_add_right (Nat.mul_le_mul_left d_u (Nat.add_le_add_right
                (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hdu_R 2)) 2)) 1).trans <|
                mul_pow_add_le (a := 2) (b := 1) (k := 2) hR6 (by omega)
                  (by simpa using hdu_R) (by omega) (by omega) (by norm_num)
            exact (Nat.mul_le_mul_left _ h2).trans_eq (pow_add R 11 5).symm
          · simpa using (computedWithin_C (0 : F⸨X⸩)).mono (Nat.one_le_pow 16 R (by omega)))
        fun _ => by simpa using (computedWithin_C _).mono (Nat.one_le_pow 16 R (by omega))
    refine (computedWithin_aeval_spFormula (HahnSeries.C : F →+* F⸨X⸩) F_aw _ hS_in).mono ?_
    have hnc_Faw : 5 * F_aw.nodeCount ≤ R ^ 27 :=
      ((Nat.mul_le_mul_left 5 (nodeCount_awUniversalFormula_le d_u d_u hchar_aw d_u)).trans <|
        Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by omega) 18))).trans <|
        (show 5 * (4 * (2 * R) ^ 18) = (20 * 2 ^ 18) * R ^ 18 by rw [mul_pow]; ring).trans_le <|
          six_pow_mul_le (k := 9) hR6 (by norm_num)
    exact (Nat.sub_le _ _).trans <| by
      simpa using mul_pow_add_le (c := 1) (d := 1) (e := 0) (a := 16) (b := 27) (k := 4)
        hR6 (by omega) hnc_Faw (by omega) (by omega) (by norm_num)
  have hspec : ∀ (L : Type u) [Field L] [IsAlgClosed L] [Algebra F L] (β : Fin d_u → L),
      μ.map (algebraMap F L) = ∏ i : Fin d_u, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) →
      MvPolynomial.map (algebraMap F L) Φ_u =
        ∏ i : Fin d_u, MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h (β i)) :=
    fun L _ _ _ β hμ_split =>
      aw_prod_truncTotal_mvHenselRoot hμ_mon hμ_irr β hμ_split
  have hΦ_deg : Φ_u.totalDegree ≤ d_u * d := by
    obtain ⟨β, hμ_prod⟩ := exists_fin_roots_of_monic_map (L := AlgebraicClosure F) hμ_mon
    rw [← MvPolynomial.totalDegree_map_of_injective (algebraMap F (AlgebraicClosure F)).injective,
      hspec (AlgebraicClosure F) β hμ_prod]
    exact (MvPolynomial.totalDegree_finsetProd_le_card_mul (s := univ) fun _ _ =>
      Nat.lt_succ_iff.mp (MvPowerSeries.totalDegree_truncTotal_lt _ (Nat.succ_ne_zero d))).trans_eq
      (by simp)
  exact ⟨Q_u, Φ_u, hQ_u_approx, hQ_u_cw, hΦ_deg, hspec⟩

private theorem exists_monic_irred_factorization {F : Type*} [Field F]
    {p : Polynomial F} (hp_mon : p.Monic) :
    ∃ (r_fac : ℕ) (μ : Fin r_fac → Polynomial F),
      r_fac ≤ p.natDegree ∧ p = ∏ u : Fin r_fac, μ u ∧
      ∀ u : Fin r_fac, (μ u).Monic ∧ Irreducible (μ u) ∧ (μ u).natDegree ≤ p.natDegree := by
  classical
  let facs := UniqueFactorizationMonoid.normalizedFactors p
  let L_fac := facs.toList
  let μ : Fin L_fac.length → Polynomial F := L_fac.get
  have hμ_mon_irr (u : Fin L_fac.length) : (μ u).Monic ∧ Irreducible (μ u) := by
    have hmem : μ u ∈ facs := Multiset.mem_toList.mp (List.get_mem _ _)
    have hirr := UniqueFactorizationMonoid.irreducible_of_normalized_factor _ hmem
    exact ⟨(UniqueFactorizationMonoid.normalize_normalized_factor _ hmem) ▸
      Polynomial.monic_normalize hirr.ne_zero, hirr⟩
  have hprod_eq : p = ∏ u : Fin L_fac.length, μ u := by
    have hp : Associated (∏ u : Fin L_fac.length, μ u) p := by
      have hfacs : Associated facs.prod p :=
        UniqueFactorizationMonoid.prod_normalizedFactors hp_mon.ne_zero
      rwa [show facs = ↑L_fac from (Multiset.coe_toList _).symm, Multiset.prod_coe,
        ← List.ofFn_get L_fac, Fin.prod_ofFn] at hfacs
    exact Polynomial.eq_of_monic_of_associated hp_mon
      (Polynomial.monic_prod_of_monic _ _ fun u _ => (hμ_mon_irr u).1) hp.symm
  have hr_le : L_fac.length ≤ p.natDegree := by
    rw [hprod_eq, Polynomial.natDegree_prod_of_monic _ _ fun u _ => (hμ_mon_irr u).1]
    calc L_fac.length = ∑ _u : Fin L_fac.length, 1 := by simp
      _ ≤ ∑ u : Fin L_fac.length, (μ u).natDegree := sum_le_sum fun u _ => by
          by_contra hlt
          have h0 : (μ u).natDegree = 0 := by omega
          have h1 : μ u = 1 := by
            rw [Polynomial.eq_C_of_natDegree_eq_zero h0,
              show (μ u).coeff 0 = 1 from h0 ▸ (hμ_mon_irr u).1.coeff_natDegree, map_one]
          exact (hμ_mon_irr u).2.not_isUnit (h1 ▸ isUnit_one)
  refine ⟨L_fac.length, μ, hr_le, hprod_eq, fun u => ⟨(hμ_mon_irr u).1, (hμ_mon_irr u).2, ?_⟩⟩
  rw [hprod_eq]
  exact Polynomial.natDegree_le_of_dvd (Finset.dvd_prod_of_mem _ (mem_univ u))
    (hprod_eq ▸ hp_mon.ne_zero)

private theorem reconstruct_irred_from_mu_prod {F : Type u} [Field F] [CharZero F]
    {n d r_fac : ℕ} {a b : Fin n → F} {c_m : F} (hc_m : c_m ≠ 0)
    {h : MvPolynomial (Fin n) F} (hmd : h.totalDegree ≤ d)
    (hPh_mon : (lastVariableEquiv F n (MvPolynomial.C c_m⁻¹ * preprocPoly a b h)).Monic)
    (hspec_deg : (specZeroPoly (MvPolynomial.C c_m⁻¹ * preprocPoly a b h)).natDegree =
      h.totalDegree)
    (hspec_sep : (specZeroPoly (MvPolynomial.C c_m⁻¹ * preprocPoly a b h)).Separable)
    {μ : Fin r_fac → Polynomial F}
    (hspec_prod : specZeroPoly (MvPolynomial.C c_m⁻¹ * preprocPoly a b h) = ∏ u : Fin r_fac, μ u)
    (hμ_mon : ∀ u : Fin r_fac, (μ u).Monic)
    {Φ_u : Fin r_fac → MvPolynomial (Fin n) F}
    (hΦu_spec : ∀ (u : Fin r_fac) (L : Type u) [Field L] [IsAlgClosed L] [Algebra F L]
      (β : Fin (μ u).natDegree → L),
      (μ u).map (algebraMap F L) =
        ∏ i : Fin (μ u).natDegree, ((Polynomial.X : Polynomial L) - Polynomial.C (β i)) →
      MvPolynomial.map (algebraMap F L) (Φ_u u) =
        ∏ i : Fin (μ u).natDegree, MvPowerSeries.truncTotal (d + 1)
          (mvHenselRoot (MvPolynomial.C c_m⁻¹ * preprocPoly a b h) (β i))) :
    (MvPolynomial.shift (-b))
      (MvPolynomial.C ((-1 : F) ^ h.totalDegree * c_m) *
        truncateTotalDegree d (∏ u : Fin r_fac, Φ_u u)) = h := by
  classical
  set P_h := MvPolynomial.C c_m⁻¹ * preprocPoly a b h
  let L := AlgebraicClosure F
  let ι : F →+* L := algebraMap F L
  have hΦ_L : MvPolynomial.map ι (∏ u : Fin r_fac, Φ_u u) =
      ∏ γ ∈ ((specZeroPoly P_h).map ι).roots.toFinset,
        MvPowerSeries.truncTotal (d + 1) (mvHenselRoot P_h γ) := by
    choose β_u hβ_u using fun u => exists_fin_roots_of_monic_map (L := L) (hμ_mon u)
    have hroots_eq : ((specZeroPoly P_h).map ι).roots =
        ∑ u : Fin r_fac, ∑ i : Fin (μ u).natDegree, ({β_u u i} : Multiset L) := by
      rw [show (specZeroPoly P_h).map ι = ∏ u : Fin r_fac, ∏ i : Fin (μ u).natDegree,
          ((Polynomial.X : Polynomial L) - Polynomial.C (β_u u i)) by
        rw [hspec_prod, Polynomial.map_prod]; exact prod_congr rfl fun u _ => hβ_u u,
        Polynomial.roots_prod _ _ (prod_ne_zero_iff.mpr fun _ _ => prod_ne_zero_iff.mpr fun _ _ =>
          Polynomial.X_sub_C_ne_zero _)]
      refine sum_congr rfl fun u _ => ?_
      rw [Polynomial.roots_prod _ _ (prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)]
      exact sum_congr rfl fun i _ => Polynomial.roots_X_sub_C _
    rw [map_prod, prod_congr rfl fun u _ => hΦu_spec u L (β_u u) (hβ_u u)]
    symm
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr (Polynomial.nodup_roots hspec_sep.map), hroots_eq]
    change (Multiset.mapAddMonoidHom _ _).prod = _
    rw [map_sum, Multiset.prod_sum]
    exact prod_congr rfl fun u _ => by
      rw [map_sum, Multiset.prod_sum]
      simp
  simpa only [inv_one, mul_one] using shift_neg_truncateTotalDegree_of_map_eq_prod_mvHenselRoot
    (L := L) hmd hc_m one_ne_zero hPh_mon hspec_sep hspec_deg
    (by rw [map_one, map_one, one_mul]; exact hΦ_L)

private theorem border_approx_irred_factor {F : Type u} [Field F] [CharZero F]
    {n s d : ℕ} {c_fin : Circuit (arithSignature F) n 1}
    {f_fin h : MvPolynomial (Fin n) F} (hs_fin : n + c_fin.size ≤ s)
    (hcf_fin : c_fin.polynomial 0 = f_fin) (hf_fin0 : f_fin ≠ 0)
    (hh_irr : Irreducible h) (hm1 : 1 ≤ h.totalDegree) (hmd : h.totalDegree ≤ d)
    (hh_dvd_f : h ∣ f_fin) :
    ApproximatedWithin h ((s + d + 6) ^ 76) := by
  classical
  have _ : Infinite F := Infinite.of_injective Nat.cast Nat.cast_injective
  set R := s + d + 6
  have hR6 : 6 ≤ R := by omega
  set m := h.totalDegree
  obtain ⟨e, q, he1, -, -, hndvd, hf_fac⟩ :=
    exists_pow_mul_not_dvd_of_irreducible hh_irr hf_fin0 hh_dvd_f
  have hpderiv : ∃ i₀ : Fin n, MvPolynomial.pderiv i₀ h ≠ 0 :=
    exists_pderiv_ne_zero_of_natCast_ne_zero hm1 fun k hk1 _ => Nat.cast_ne_zero.mpr (by omega)
  obtain ⟨a, b, c_m, _, hc_m, hPh_mon, _, _, hspec_mon, hspec_deg, hspec_sep, _, hcop⟩ :=
    exists_valid_preproc_infinite hh_irr hndvd hpderiv
  change (specZeroPoly (MvPolynomial.C c_m⁻¹ * preprocPoly a b h)).natDegree = m at hspec_deg
  set P_f := preprocPoly a b f_fin
  set P_h := MvPolynomial.C c_m⁻¹ * preprocPoly a b h
  set P_q := MvPolynomial.C (c_m ^ e) * preprocPoly a b q
  have hP_fac : P_f = P_h ^ e * P_q := by
    dsimp only [P_f, P_h, P_q]
    rw [hf_fac, map_mul, map_pow, mul_pow, ← C_pow, ← mul_assoc,
      mul_right_comm (MvPolynomial.C (c_m⁻¹ ^ e)), ← C_mul, ← mul_pow,
      inv_mul_cancel₀ hc_m, one_pow, map_one, one_mul]
  have hcop_Pq : IsCoprime (specZeroPoly P_h) (specZeroPoly P_q) := by
    rw [show specZeroPoly P_q = Polynomial.C (c_m ^ e) * specZeroPoly (preprocPoly a b q) by
      simp [P_q, specZeroPoly]]
    exact (isCoprime_mul_unit_left_right (Polynomial.isUnit_C.mpr (pow_ne_zero e hc_m).isUnit)
      _ _).mpr hcop
  obtain ⟨hPf_cw, hdPf_cw⟩ := computedWithin_preproc_and_deriv a b c_fin hs_fin
  rw [hcf_fin] at hPf_cw hdPf_cw
  obtain ⟨r_fac, μ, hr_le, hspec_prod, hμ_props⟩ := exists_monic_irred_factorization hspec_mon
  rw [hspec_deg] at hr_le
  choose Q_u Φ_u hQu_approx hQu_cw hΦu_deg hΦu_spec using fun u : Fin r_fac =>
    border_approx_irred_factor_of_mu he1 hP_fac hspec_sep hcop_Pq hPf_cw hdPf_cw
      (hμ_props u).1 (hμ_props u).2.1 (hspec_prod ▸ Finset.dvd_prod_of_mem μ (mem_univ u))
      ((hspec_deg ▸ (hμ_props u).2.2).trans hmd)
  let Q_all : MvPolynomial (Fin n) F⸨X⸩ := ∏ u : Fin r_fac, Q_u u
  let Φ_all : MvPolynomial (Fin n) F := ∏ u : Fin r_fac, Φ_u u
  have hQall_approx : Approximates Q_all Φ_all := Approximates.prod univ fun u _ => hQu_approx u
  have hQall_cw : ComputedWithin Q_all (R ^ 49) :=
    (ComputedWithin.prod univ fun u _ => hQu_cw u).mono (by
      rw [card_univ, Fintype.card_fin]
      simpa only [one_mul] using mul_pow_add_le (c := 1) (d := 1) (e := 1) (a := 47) (b := 1)
        (k := 1) hR6 (by omega) (by rw [pow_one]; omega) (by omega) (by omega) (by norm_num))
  have hΦall_deg : Φ_all.totalDegree ≤ d ^ 2 := by
    refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
    calc ∑ u : Fin r_fac, (Φ_u u).totalDegree
        ≤ ∑ u : Fin r_fac, (μ u).natDegree * d := sum_le_sum fun u _ => hΦu_deg u
      _ = (∑ u : Fin r_fac, (μ u).natDegree) * d := (Finset.sum_mul _ _ _).symm
      _ = m * d := by
          rw [← hspec_deg, hspec_prod,
            Polynomial.natDegree_prod_of_monic _ _ fun u _ => (hμ_props u).1]
      _ ≤ d ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right d hmd
  let nodes_tr : Fin (d ^ 2 + 1) ↪ F :=
    ⟨fun i => (i.val : F), fun i j h => Fin.ext (Nat.cast_injective h)⟩
  let w_tr (k : Fin (d ^ 2 + 1)) : F :=
    ∑ r ∈ range (d + 1), (Lagrange.basis univ nodes_tr k).coeff r
  let Q_tr : MvPolynomial (Fin n) F⸨X⸩ :=
    ∑ k : Fin (d ^ 2 + 1), MvPolynomial.C (HahnSeries.C (w_tr k)) *
      aeval (fun i : Fin n => MvPolynomial.C (HahnSeries.C (nodes_tr k)) * X i) Q_all
  have hQtr_approx : Approximates Q_tr (truncateTotalDegree d Φ_all) := by
    have htr_eq := subsetLowPart_eq_sum_lagrange_scale nodes_tr univ (fun s hs => by
      rw [subsetDegree_univ]
      exact (le_totalDegree hs).trans hΦall_deg) d
    simp only [subsetLowPart_univ, mem_univ, ↓reduceIte] at htr_eq
    rw [htr_eq]
    exact Approximates.sum univ fun k _ => (approximates_C_scalar (w_tr k)).mul <|
      hQall_approx.aeval fun i => (approximates_C_scalar (nodes_tr k)).mul <| by
        simpa only [MvPolynomial.map_X] using approximates_map_C (X i : MvPolynomial (Fin n) F)
  have hQtr_cw : ComputedWithin Q_tr (R ^ 53) := by
    refine (ComputedWithin.sum univ fun k _ => ((computedWithin_C _).mul
      (ComputedWithin.of_isAffineProjection hQall_cw
        ⟨_, fun i => Or.inr ⟨i, (HahnSeries.C (nodes_tr k) : F⸨X⸩), 0, by simp⟩, rfl⟩)).mono
      (by omega : 1 + 5 * R ^ 49 + 1 ≤ 5 * R ^ 49 + 2)).mono ?_
    rw [card_univ, Fintype.card_fin]
    exact mul_pow_add_le (c := 5) (d := 3) (e := 1) (a := 49) (b := 2) (k := 2)
      hR6 (by omega) (by dsimp only [R]; nlinarith) (by omega) (by omega) (by norm_num)
  have hscaled : ApproximatedWithin
      (MvPolynomial.C ((-1 : F) ^ m * c_m) * truncateTotalDegree d Φ_all) (R ^ 55) :=
    ⟨MvPolynomial.C (HahnSeries.C ((-1 : F) ^ m * c_m)) * Q_tr,
      (approximates_C_scalar _).mul hQtr_approx,
      ((computedWithin_C _).mul hQtr_cw).mono <| by
        have hle : R ^ 53 + 2 ≤ R ^ 55 := by
          simpa only [one_mul, add_zero] using mul_pow_add_le (m := 1) (c := 1) (d := 0) (e := 2)
            (a := 53) (b := 0) (k := 2) hR6 (by omega) le_rfl (by omega) (by omega) (by norm_num)
        omega⟩
  have hshift_aff : IsAffineProjection h
      (MvPolynomial.C ((-1 : F) ^ m * c_m) * truncateTotalDegree d Φ_all) :=
    ⟨fun i => X i + MvPolynomial.C (-b i), fun i => Or.inr ⟨i, 1, -b i, by simp⟩,
      reconstruct_irred_from_mu_prod hc_m hmd hPh_mon hspec_deg hspec_sep hspec_prod
        (fun u => (hμ_props u).1) hΦu_spec⟩
  exact (ApproximatedWithin.of_isAffineProjection hscaled hshift_aff).mono
    ((six_pow_mul_le (k := 1) hR6 (by norm_num)).trans
      (Nat.pow_le_pow_right (by omega : 1 ≤ R) (by omega : 56 ≤ 76)))

/-- **Exact-to-border polynomial factorization bound in characteristic zero.**
If `f ≠ 0` is computed within `s` arithmetic circuit nodes over a characteristic-zero field `F`
(with arbitrarily high degree) and `g ∣ f` has `g.totalDegree ≤ d`, then `g` is approximated within
`borderFactorCost s d = (s + d + 6) ^ 80` nodes in border complexity (`ApproximatedWithin`) over
`F`. -/
theorem approximatedWithin_of_dvd {F : Type u} [Field F] [CharZero F] {σ : Type*}
    {f g : MvPolynomial σ F} {s d : ℕ} (hf0 : f ≠ 0) (hd : g.totalDegree ≤ d) (hdvd : g ∣ f)
    (hf : ComputedWithin f s) :
    ApproximatedWithin g (borderFactorCost s d) := by
  classical
  obtain ⟨n, x, c_fin, f_fin, g_fin, hs_fin, hcf_fin, -, hren_g, hf_fin0, hdvd_fin, hg_fin_deg⟩ :=
    exists_active_fin_factor hf0 hd hdvd hf
  have hg_fin0 : g_fin ≠ 0 := fun h0 => hf_fin0 (zero_dvd_iff.mp (h0 ▸ hdvd_fin))
  obtain ⟨c_g, k_irr, hs, _, hk_le, hg_eq, hhs⟩ := exists_prod_irreducible_of_ne_zero hg_fin0
  have hk_d : k_irr ≤ d := hk_le.trans hg_fin_deg
  set R := s + d + 6
  have hR6 : 6 ≤ R := by omega
  choose Q_j hQj_approx hQj_cw using fun j : Fin k_irr => by
    obtain ⟨hh_irr, hm1, hh_dvd_g⟩ := hhs j
    have hmd : (hs j).totalDegree ≤ d := by
      obtain ⟨v, hv⟩ := hh_dvd_g
      have htot := hv ▸ hg_fin_deg
      rw [MvPolynomial.totalDegree_mul_of_isDomain hh_irr.ne_zero
        (right_ne_zero_of_mul (hv ▸ hg_fin0))] at htot
      omega
    exact border_approx_irred_factor hs_fin hcf_fin hf_fin0 hh_irr hm1 hmd
      (hh_dvd_g.trans hdvd_fin)
  let Q_fin : MvPolynomial (Fin n) F⸨X⸩ :=
    MvPolynomial.C (HahnSeries.C c_g) * ∏ j : Fin k_irr, Q_j j
  have hQfin_approx : Approximates Q_fin g_fin :=
    hg_eq ▸ (approximates_C_scalar c_g).mul (Approximates.prod univ fun j _ => hQj_approx j)
  have hQfin_cw : ComputedWithin Q_fin (borderFactorCost s d) := by
    rw [borderFactorCost]
    refine ((computedWithin_C _).mul (ComputedWithin.prod univ fun j _ =>
      (hQj_cw j).mono le_rfl)).mono ?_
    rw [card_univ, Fintype.card_fin]
    have hle : k_irr * (R ^ 76 + 1) + 3 ≤ R ^ 80 := by
      simpa only [one_mul] using mul_pow_add_le (c := 1) (d := 1) (e := 3) (a := 76) (b := 1)
        (k := 3) hR6 (by omega) (by rw [pow_one]; omega) (by omega) (by omega) (by norm_num)
    change 1 + (k_irr * (R ^ 76 + 1) + 1) + 1 ≤ R ^ 80
    omega
  refine ⟨MvPolynomial.rename x Q_fin, ?_, hQfin_cw.rename x⟩
  rw [← hren_g, MvPolynomial.rename_eq_aeval, MvPolynomial.rename_eq_aeval]
  exact hQfin_approx.aeval fun i => by
    simpa only [Function.comp_apply, MvPolynomial.map_X] using
      approximates_map_C (X (x i) : MvPolynomial σ F)

end BorderClosureMain

section SanityChecks

/-- Concrete ground witness: simple factor `g = X 0 - X 1` of `f = (X 0 - X 1) * (X 0 + X 1)` over
`ℚ`, where `f` is computed within `9` nodes. -/
private example :
    ApproximatedWithin (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)
      (borderFactorCost 9 1) := by
  let g : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 - MvPolynomial.X 1
  let h : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 + MvPolynomial.X 1
  have hg0 : g ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
    norm_num [g] at this
  have hh0 : h ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
    norm_num [h] at this
  have hdeg : g.totalDegree ≤ 1 := by total_degree
  have hg_cw : ComputedWithin g 5 := by
    rw [show g = MvPolynomial.X 0 + MvPolynomial.C (-1) * MvPolynomial.X 1 by
      simp only [g, map_neg, map_one, neg_one_mul, sub_eq_add_neg]]
    exact ((computedWithin_X 0).add ((computedWithin_C (-1)).mul (computedWithin_X 1))).mono
      (by omega)
  have hf : ComputedWithin (g * h) 9 :=
    (hg_cw.mul ((computedWithin_X 0).add (computedWithin_X 1))).mono (by omega)
  exact approximatedWithin_of_dvd (mul_ne_zero hg0 hh0) hdeg (dvd_mul_right g h) hf

/-- Concrete multiplicity-`2` ground witness: repeated factor `g = X 0 - X 1` of
`f = (X 0 - X 1) ^ 2` over `ℚ`, where `f` is computed within `11` nodes. -/
private example :
    ApproximatedWithin (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ)
      (borderFactorCost 11 1) := by
  let g : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0 - MvPolynomial.X 1
  have hg0 : g ≠ 0 := fun h0 => by
    have := congrArg (MvPolynomial.eval (![1, 0] : Fin 2 → ℚ)) h0
    norm_num [g] at this
  have hg_cw : ComputedWithin g 5 := by
    rw [show g = MvPolynomial.X 0 + MvPolynomial.C (-1) * MvPolynomial.X 1 by
      simp only [g, map_neg, map_one, neg_one_mul, sub_eq_add_neg]]
    exact ((computedWithin_X 0).add ((computedWithin_C (-1)).mul (computedWithin_X 1))).mono
      (by omega)
  exact approximatedWithin_of_dvd (pow_ne_zero 2 hg0) (by total_degree) (dvd_pow_self g two_ne_zero)
    (by rw [sq]; exact (hg_cw.mul hg_cw).mono (by omega))

end SanityChecks

end Cslib.Circuits.Arithmetic
