/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.KloostermanMomentsAndSalie

import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.StepanovCoarse
import CslibFrontier.Foundations.NumberTheory.StepanovCharacterSum

/-!
# Coarse Stepanov Bound for Kloosterman Trace Sums

This module applies the Stepanov Hasse-derivative polynomial-method engine from `StepanovCoarse`
to the rational Kloosterman function `x + a * x⁻¹`, proving the coarse extension bound
`‖K(1, a; traceAddChar p E)‖ ≤ 62 * p * √|E|` whenever `32 * p ^ 2 ≤ Nat.sqrt |E|` (covering every
characteristic `p`, including `p = 2`).

## Main results

* `Cslib.NumberTheory.stepanov_kloosterman_trace_sum_le`: coarse Stepanov bound
  `‖kloostermanSum (traceAddChar p E) 1 a‖ ≤ 62 * p * √|E|` for `a ≠ 0` and
  `32 * p ^ 2 ≤ Nat.sqrt |E|`.

## Implementation notes

Clearing denominators turns `Tr(x + a * x⁻¹) = c` into the vanishing of the polynomial
`Gc = ∑_{i < n} (X ^ 2 - γ_c * X + a) ^ (p ^ i) * X ^ (E_step - p ^ i)`, which has nonzero
constant term `Gc.coeff 0 = a ^ E_step ≠ 0`. Using basis blocks
`X ^ (e * E_step + j) * Gc ^ (p - 1 - e)`, non-vanishing of the resulting Stepanov auxiliary
polynomial is certified by minimal `X`-adic valuation (`kMin * Q + e * E_step + j`), which is
injective on `(k, e, j)`.

## References

* S. A. Stepanov, *The number of points of a hyperelliptic curve over a finite prime field*,
  Izv. Akad. Nauk SSSR Ser. Mat. 33 (1969), 1171–1181.
* E. Bombieri, *Counting points on curves over finite fields (d'après S. A. Stepanov)*, Séminaire
  Bourbaki 430 (1972/73), 234–241.
-/

public section

namespace Cslib.NumberTheory

open Finset Polynomial
open Cslib.ForMathlib.Polynomial (hasseDeriv_pow_char_pow)
open Cslib.ForMathlib.FiniteField (mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero)
open scoped BigOperators

/-- Coarse Stepanov bound for Kloosterman trace sums over large extensions `E` of `ZMod p`
(including characteristic `2`): `‖K(1, a; traceAddChar p E)‖ ≤ 62 * p * √|E|` whenever
`32 * p ^ 2 ≤ Nat.sqrt |E|`. -/
theorem stepanov_kloosterman_trace_sum_le {p : ℕ} [Fact p.Prime]
    (E : Type*) [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    {a : E} (ha : a ≠ 0)
    (hlarge : 32 * p ^ 2 ≤ Nat.sqrt (Fintype.card E)) :
    ‖kloostermanSum (traceAddChar p E) 1 a‖ ≤
      62 * (p : ℝ) * Real.sqrt (Fintype.card E) := by
  -- Phase 1: select Stepanov parameters `(L, M)` for `Q = |E| = p * E_step`.
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have : CharP E p := (Algebra.charP_iff (ZMod p) E p).mp (ZMod.charP p)
  set Q := Fintype.card E
  set n := Module.finrank (ZMod p) E
  have hQ_pos : 0 < Q := Fintype.card_pos
  have hp_lt_sqrt : p < Nat.sqrt Q :=
    (by nlinarith only [hp2] : p < 32 * p ^ 2).trans_le hlarge
  obtain ⟨hn_ge2, hpE⟩ := finrank_ge_two_of_p_lt_sqrt p E hp_lt_sqrt
  set E_step := p ^ (n - 1)
  have hE_pos : 0 < E_step := pow_pos hp_prime.pos _
  have hcoef_k : p + 4 * p ^ 2 < 4 * 8 * p ^ 2 := by nlinarith only [hp2]
  obtain ⟨L, M, hL_pos, _, h2M_le_E, hM_lt_Q, hdim, hMN_bound⟩ :=
    exists_stepanov_params (k_deg := 4) (c_drop := 8) (c_deg := 2) hp2 hpE hlarge hcoef_k
  obtain ⟨x₀, hx₀⟩ := exists_trace_ne_zero p E
  have h1_le_sqrtQ : (1 : ℝ) ≤ Real.sqrt Q :=
    Real.one_le_sqrt.mpr (by exact_mod_cast hQ_pos)
  -- Phase 2: bound each trace fiber `#{x : E | Tr(x + a * x⁻¹) = c}` via the cleared-denominator
  -- trace polynomial `Gc` and Hasse-derivative vanishing at multiplicity `M`.
  have hfiber_bound : ∀ c : ZMod p,
      ((#{x : E | Algebra.trace (ZMod p) E (x + a * x⁻¹) = c} : ℕ) : ℝ) ≤
        (Q : ℝ) / (p : ℝ) + 61 * Real.sqrt Q := by
    intro c
    let γ_c : E := (c * (Algebra.trace (ZMod p) E x₀)⁻¹) • x₀
    have htr_γ : Algebra.trace (ZMod p) E γ_c = c := by
      simp only [γ_c, LinearMap.map_smul, smul_eq_mul, inv_mul_cancel_right₀ hx₀]
    let Ac : E[X] := X ^ 2 - C γ_c * X + C a
    have hAc_deg : Ac.natDegree ≤ 2 := by
      dsimp only [Ac]
      compute_degree!
    have hAc_c0 : Ac.coeff 0 = a := by simp [Ac]
    let Gc : E[X] := ∑ i ∈ range n, Ac ^ (p ^ i) * X ^ (E_step - p ^ i)
    have hGc_c0 : Gc.coeff 0 = a ^ E_step := by
      dsimp only [Gc]
      rw [finsetSum_coeff, sum_eq_single (n - 1)]
      · rw [Nat.sub_self, pow_zero, mul_one, coeff_zero_eq_eval_zero, eval_pow,
          ← coeff_zero_eq_eval_zero, hAc_c0]
      · intro i hi hi_ne
        have hi_lt : i < n - 1 := by
          have := mem_range.mp hi
          omega
        have hpi_lt : p ^ i < E_step := Nat.pow_lt_pow_right (by omega) hi_lt
        rw [coeff_zero_eq_eval_zero, eval_mul, eval_X_pow, zero_pow (by omega), mul_zero]
      · intro hnot
        exact absurd (mem_range.mpr (by omega)) hnot
    have hGc_c0_ne : Gc.coeff 0 ≠ 0 := hGc_c0 ▸ pow_ne_zero _ ha
    have hGc_deg : Gc.natDegree ≤ 2 * E_step := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
      have hpi_le : p ^ i ≤ E_step :=
        Nat.pow_le_pow_right (by omega) (by
          have := mem_range.mp hi
          omega)
      have h1 : (Ac ^ (p ^ i)).natDegree ≤ p ^ i * 2 :=
        natDegree_pow_le.trans (Nat.mul_le_mul_left _ hAc_deg)
      have h2 : ((X : E[X]) ^ (E_step - p ^ i)).natDegree ≤ E_step - p ^ i := by
        rw [natDegree_X_pow]
      have htot := natDegree_mul_le_of_le h1 h2
      omega
    have hGc_zero : ∀ x : E, x ≠ 0 →
        Algebra.trace (ZMod p) E (x + a * x⁻¹) = c → Gc.eval x = 0 := by
      intro x hx0 hxc
      have hAc_div : Ac.eval x * x⁻¹ = (x + a * x⁻¹) - γ_c := by
        dsimp only [Ac]
        simp only [eval_add, eval_sub, eval_pow, eval_mul, eval_C, eval_X]
        field_simp [hx0]
        ring
      have htr0 : Algebra.trace (ZMod p) E (Ac.eval x * x⁻¹) = 0 := by
        rw [hAc_div, map_sub, hxc, htr_γ, sub_self]
      have hpow_sum := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) E (Ac.eval x * x⁻¹)
      rw [htr0, map_zero, Nat.card_zmod] at hpow_sum
      have hmul_xE : x ^ E_step * ∑ i ∈ range n, (Ac.eval x * x⁻¹) ^ (p ^ i) = 0 := by
        rw [← hpow_sum, mul_zero]
      rw [mul_sum] at hmul_xE
      dsimp only [Gc]
      rw [← coe_evalRingHom, map_sum (evalRingHom x), ← hmul_xE]
      simp only [coe_evalRingHom]
      refine sum_congr rfl fun i hi => ?_
      have hpi_le : p ^ i ≤ E_step :=
        Nat.pow_le_pow_right (by omega) (by
          have := mem_range.mp hi
          omega)
      have hx_split : x ^ E_step = x ^ (E_step - p ^ i) * x ^ (p ^ i) := by
        rw [← pow_add, Nat.sub_add_cancel hpi_le]
      rw [eval_mul, eval_pow, eval_pow, eval_X, mul_pow, inv_pow, hx_split]
      have hx_pi_ne : x ^ (p ^ i) ≠ 0 := pow_ne_zero _ hx0
      calc (Ac.eval x) ^ (p ^ i) * x ^ (E_step - p ^ i)
          = x ^ (E_step - p ^ i) * (x ^ (p ^ i) * (x ^ (p ^ i))⁻¹) * (Ac.eval x) ^ (p ^ i) := by
              rw [mul_inv_cancel₀ hx_pi_ne, mul_one, mul_comm]
        _ = x ^ (E_step - p ^ i) * x ^ (p ^ i) * ((Ac.eval x) ^ (p ^ i) * (x ^ (p ^ i))⁻¹) := by
              ring
    -- Hasse-derivative decomposition of `Gc` with pole factor `X ^ (E_step - 2 * b)`.
    have hGc_hd : ∀ b, 1 ≤ b → b < M →
        ∃ Z : E[X], hasseDeriv b Gc = X ^ (E_step - 2 * b) * Z ∧ Z.natDegree ≤ 4 * b := by
      intro b hb1 hbM
      dsimp only [Gc]
      rw [map_sum]
      obtain ⟨_, Z, hZ_eq, hZ_deg⟩ := exists_sum_poly_decomp_le (range n)
        (fun i => hasseDeriv b (Ac ^ (p ^ i) * (X : E[X]) ^ (E_step - p ^ i)))
        (0 : E[X]) (X ^ (E_step - 2 * b)) (4 * b) fun i hi => by
        have hi_lt : i < n := mem_range.mp hi
        have hexp_E : E_step = p ^ i * p ^ (n - 1 - i) := by
          dsimp only [E_step]
          rw [← pow_add, show i + (n - 1 - i) = n - 1 by omega]
        have hfac_pow : Ac ^ (p ^ i) * (X : E[X]) ^ (E_step - p ^ i) =
            (Ac * X ^ (p ^ (n - 1 - i) - 1)) ^ (p ^ i) := by
          rw [mul_pow, ← pow_mul]
          congr 2
          calc E_step - p ^ i
              = p ^ i * p ^ (n - 1 - i) - p ^ i * 1 := by rw [hexp_E, mul_one]
            _ = p ^ i * (p ^ (n - 1 - i) - 1) := (Nat.mul_sub_left_distrib _ _ _).symm
            _ = (p ^ (n - 1 - i) - 1) * p ^ i := Nat.mul_comm _ _
        rw [hfac_pow, hasseDeriv_pow_char_pow]
        split_ifs with hdiv
        · obtain ⟨s, hs_eq⟩ := hdiv
          have hs_pos : 1 ≤ s := by
            rcases s with _ | s
            · omega
            · exact Nat.succ_pos s
          have h2s_lt : 2 * s < p ^ (n - 1 - i) := by
            have hmul_lt : p ^ i * (2 * s) < p ^ i * p ^ (n - 1 - i) := by
              calc p ^ i * (2 * s) = 2 * b := by
                    rw [hs_eq]
                    ring
                _ < 2 * M := Nat.mul_lt_mul_of_pos_left hbM (by decide)
                _ ≤ E_step := h2M_le_E
                _ = p ^ i * p ^ (n - 1 - i) := hexp_E
            exact lt_of_mul_lt_mul_left hmul_lt (Nat.zero_le _)
          have hdiv_s : b / p ^ i = s := by
            rw [hs_eq, Nat.mul_div_cancel_left s (pow_pos hp_prime.pos i)]
          rw [hdiv_s]
          let Ni := p ^ (n - 1 - i) - 1
          have hs_le_Ni : s ≤ Ni := by
            dsimp only [Ni]
            omega
          have hhd_inner : ∃ W : E[X],
              hasseDeriv s (Ac * X ^ Ni) = X ^ (Ni - s) * W ∧ W.natDegree ≤ 2 + s := by
            rw [hasseDeriv_mul]
            obtain ⟨_, W, hW_eq, hW_deg⟩ := exists_sum_poly_decomp_le (antidiagonal s)
              (fun uv => hasseDeriv uv.fst Ac * hasseDeriv uv.snd ((X : E[X]) ^ Ni))
              (0 : E[X]) (X ^ (Ni - s)) (2 + s) fun uv huv => by
              rw [mem_antidiagonal] at huv
              have hexp_split : Ni - uv.snd = (Ni - s) + uv.fst := by omega
              refine ⟨0, hasseDeriv uv.fst Ac * C ((Ni.choose uv.snd : ℕ) : E) * X ^ uv.fst,
                ?_, ?_⟩
              · rw [zero_mul, zero_add, ← monomial_one_right_eq_X_pow Ni, hasseDeriv_monomial,
                  mul_one, ← C_mul_X_pow_eq_monomial, hexp_split, pow_add]
                ring
              · have hd2 : (hasseDeriv uv.fst Ac * C ((Ni.choose uv.snd : ℕ) : E)).natDegree ≤ 2 :=
                  (natDegree_mul_C_le _ _).trans
                    ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans hAc_deg))
                have hd3 : ((X : E[X]) ^ uv.fst).natDegree ≤ s := by
                  rw [natDegree_X_pow]
                  omega
                exact natDegree_mul_le_of_le hd2 hd3
            exact ⟨W, by simpa only [zero_mul, zero_add] using hW_eq, hW_deg⟩
          obtain ⟨W, hW_eq, hW_deg⟩ := hhd_inner
          have hpi_le_b : p ^ i ≤ b := hs_eq ▸ Nat.le_mul_of_pos_right _ hs_pos
          refine ⟨0, X ^ (b - p ^ i) * W ^ (p ^ i), ?_, ?_⟩
          · have hexp_tot : (Ni - s) * p ^ i = (E_step - 2 * b) + (b - p ^ i) := by
              have h1 : (Ni - s) * p ^ i = E_step - p ^ i - b := by
                dsimp only [Ni]
                calc (p ^ (n - 1 - i) - 1 - s) * p ^ i
                    = p ^ i * (p ^ (n - 1 - i) - 1 - s) := Nat.mul_comm _ _
                  _ = p ^ i * (p ^ (n - 1 - i) - 1) - p ^ i * s := Nat.mul_sub_left_distrib _ _ _
                  _ = p ^ i * p ^ (n - 1 - i) - p ^ i * 1 - p ^ i * s := by
                      rw [Nat.mul_sub_left_distrib]
                  _ = E_step - p ^ i - b := by rw [mul_one, ← hexp_E, ← hs_eq]
              have h2b_le : 2 * b ≤ E_step := (Nat.mul_le_mul_left 2 hbM.le).trans h2M_le_E
              rw [h1]
              clear * - h2b_le hpi_le_b
              omega
            rw [zero_mul, zero_add, hW_eq, mul_pow, ← pow_mul, hexp_tot, pow_add]
            ring
          · have hd1 : ((X : E[X]) ^ (b - p ^ i)).natDegree ≤ b - p ^ i := by rw [natDegree_X_pow]
            have hd2 : (W ^ (p ^ i)).natDegree ≤ p ^ i * (2 + s) :=
              natDegree_pow_le.trans (Nat.mul_le_mul_left _ hW_deg)
            have hsum : (b - p ^ i) + p ^ i * (2 + s) ≤ 4 * b := by
              have : p ^ i * (2 + s) = 2 * p ^ i + b := by
                rw [hs_eq]
                ring
              omega
            exact (natDegree_mul_le_of_le hd1 hd2).trans hsum
        · exact ⟨0, 0, by simp, by simp⟩
      exact ⟨Z, by simpa only [zero_mul, zero_add] using hZ_eq, hZ_deg⟩
    have hpow_hd := hasseDeriv_pow_decomp Gc (X : E[X]) (M := M) (step := E_step) (c_sub := 2)
      (c_deg := 4) h2M_le_E hGc_hd
    let basisK (e : Fin p) (j : Fin E_step) : E[X] :=
      X ^ (e.val * E_step + j.val) * Gc ^ (p - 1 - e.val)
    have hbasis_hd : ∀ (m : Fin M) (e : Fin p) (j : Fin E_step),
        ∃ R W : E[X],
          hasseDeriv m.val (basisK e j) =
            Gc * R + (X : E[X]) ^ ((p - 1) * E_step - 2 * m.val) * W ∧
          W.natDegree < E_step + 4 * M := by
      intro m e j
      dsimp only [basisK]
      rw [hasseDeriv_mul]
      obtain ⟨R, W, hRW, hW_le⟩ := exists_sum_poly_decomp_le (antidiagonal m.val)
        (fun uv => hasseDeriv uv.fst ((X : E[X]) ^ (e.val * E_step + j.val)) *
          hasseDeriv uv.snd (Gc ^ (p - 1 - e.val)))
        Gc ((X : E[X]) ^ ((p - 1) * E_step - 2 * m.val)) (E_step + 4 * M - 1) fun uv huv => by
        rw [mem_antidiagonal] at huv
        let degX := e.val * E_step + j.val
        by_cases huv1_le : uv.fst ≤ degX
        · obtain ⟨Rv, Wv, hRWv, hWv_deg⟩ :=
            hpow_hd (p - 1 - e.val) (by
              have := m.isLt
              omega : uv.snd < M)
          by_cases he_top : e.val = p - 1 ∧ 1 ≤ uv.snd
          · refine ⟨0, 0, ?_, by
              simp only [natDegree_zero]
              exact Nat.zero_le _⟩
            rw [he_top.1, Nat.sub_self, pow_zero,
              hasseDeriv_apply_one _ (by omega : 0 < uv.snd), mul_zero, mul_zero, mul_zero,
              add_zero]
          · have h2v_le : 2 * uv.snd ≤ (p - 1 - e.val) * E_step := by
              by_cases hv0 : uv.snd = 0
              · simp [hv0]
              · have he_lt : 1 ≤ p - 1 - e.val := by
                  have := e.isLt
                  by_contra hnot
                  exact he_top ⟨by omega, by omega⟩
                calc 2 * uv.snd ≤ 2 * M := by
                      have := m.isLt
                      exact Nat.mul_le_mul_left 2 (by omega)
                  _ ≤ 1 * E_step := by simpa only [one_mul] using h2M_le_E
                  _ ≤ (p - 1 - e.val) * E_step := Nat.mul_le_mul_right E_step he_lt
            have hexp_comb : (degX - uv.fst) + ((p - 1 - e.val) * E_step - 2 * uv.snd) =
                ((p - 1) * E_step - 2 * m.val) + (j.val + uv.fst) := by
              have hp1E : e.val * E_step + (p - 1 - e.val) * E_step = (p - 1) * E_step := by
                have := e.isLt
                rw [← add_mul, Nat.add_sub_of_le (by omega)]
              have h2m_le : 2 * m.val ≤ (p - 1) * E_step := by
                calc 2 * m.val ≤ 2 * M := Nat.mul_le_mul_left 2 m.isLt.le
                  _ ≤ 1 * E_step := by simpa only [one_mul] using h2M_le_E
                  _ ≤ (p - 1) * E_step := Nat.mul_le_mul_right E_step (by omega)
              dsimp only [degX] at huv1_le ⊢
              clear * - huv huv1_le h2v_le hp1E h2m_le
              omega
            refine ⟨C ((degX.choose uv.fst : ℕ) : E) * X ^ (degX - uv.fst) * Rv,
              C ((degX.choose uv.fst : ℕ) : E) * X ^ (j.val + uv.fst) * Wv, ?_, ?_⟩
            · rw [← monomial_one_right_eq_X_pow degX, hasseDeriv_monomial, mul_one,
                ← C_mul_X_pow_eq_monomial, hRWv]
              calc C ((degX.choose uv.fst : ℕ) : E) * X ^ (degX - uv.fst) *
                    (Gc * Rv + X ^ ((p - 1 - e.val) * E_step - 2 * uv.snd) * Wv)
                  = Gc * (C ((degX.choose uv.fst : ℕ) : E) * X ^ (degX - uv.fst) * Rv) +
                      C ((degX.choose uv.fst : ℕ) : E) *
                        (X ^ (degX - uv.fst) *
                          X ^ ((p - 1 - e.val) * E_step - 2 * uv.snd)) * Wv := by ring
                _ = _ := by
                    rw [← pow_add, hexp_comb, pow_add]
                    ring
            · have hdC : (C ((degX.choose uv.fst : ℕ) : E) * X ^ (j.val + uv.fst)).natDegree ≤
                  j.val + uv.fst := natDegree_C_mul_X_pow_le _ _
              have hj_lt : j.val < E_step := j.isLt
              have hm_lt : m.val < M := m.isLt
              exact (natDegree_mul_le_of_le hdC hWv_deg).trans (by omega)
        · have hdeg_lt : ((X : E[X]) ^ degX).natDegree < uv.fst := by
            rw [natDegree_X_pow]
            omega
          refine ⟨0, 0, ?_, by
            simp only [natDegree_zero]
            exact Nat.zero_le _⟩
          rw [hasseDeriv_eq_zero_of_lt_natDegree _ _ hdeg_lt, zero_mul, mul_zero, mul_zero,
            add_zero]
      have hj_lt : j.val < E_step := j.isLt
      exact ⟨R, W, hRW, hW_le.trans_lt (by omega)⟩
    obtain ⟨A, hA_ne, hA_deg, hP_van⟩ := exists_stepanov_aux_poly hM_lt_Q hdim
      Gc X (fun m => (p - 1) * E_step - 2 * m.val) basisK hbasis_hd
    let termP (ej : Fin p × Fin E_step) : E[X] :=
      expand E Q (A ej.fst ej.snd) * basisK ej.fst ej.snd
    let P_tot : E[X] := ∑ e : Fin p, ∑ j : Fin E_step, termP (e, j)
    -- Non-vanishing of `P_tot` via minimal `X`-adic valuation `kMin * Q + e * E_step + j`.
    have hP_ne : P_tot ≠ 0 := by
      refine sum_prod_ne_zero_of_unique_coeff A termP hA_ne
        (fun e j hA0 => by simp [termP, hA0]) fun nzSet hnz_def hnz_ne => ?_
      have hex_k : ∀ ej : Fin p × Fin E_step, A ej.fst ej.snd ≠ 0 →
          ∃ k : ℕ, (A ej.fst ej.snd).coeff k ≠ 0 := fun ej hne => by
        by_contra! hall
        exact hne (by
          ext k
          exact hall k)
      let kMin (ej : Fin p × Fin E_step) : ℕ :=
        if h : A ej.fst ej.snd ≠ 0 then Nat.find (hex_k ej h) else 0
      let expVal (ej : Fin p × Fin E_step) : ℕ :=
        kMin ej * Q + ej.fst.val * E_step + ej.snd.val
      have hcoeff_expand_zero : ∀ u ∈ nzSet, ∀ ab : ℕ × ℕ,
          ab.fst < kMin u * Q → (expand E Q (A u.fst u.snd)).coeff ab.fst = 0 := by
        intro u hu ab hab
        have hAu_ne : A u.fst u.snd ≠ 0 := by
          rw [hnz_def, mem_filter] at hu
          exact hu.2
        rw [coeff_expand hQ_pos]
        split_ifs with hQdvd
        · obtain ⟨k, hk_eq⟩ := hQdvd
          rw [hk_eq, Nat.mul_div_cancel_left _ hQ_pos]
          have hk_lt : k < kMin u := lt_of_mul_lt_mul_right (by nlinarith only [hk_eq, hab])
            (Nat.zero_le Q)
          dsimp only [kMin] at hk_lt
          rw [dite_eq_left hAu_ne] at hk_lt
          exact not_not.mp (Nat.find_min (hex_k u hAu_ne) hk_lt)
        · rfl
      obtain ⟨u_min, hu_min_mem, hu_min_le⟩ := exists_min_image nzSet expVal hnz_ne
      have hexp_inj : ∀ u₁ ∈ nzSet, ∀ u₂ ∈ nzSet, expVal u₁ = expVal u₂ → u₁ = u₂ := by
        intro u₁ _ u₂ _ heq
        dsimp only [expVal] at heq
        have hpE' : p * E_step = Q := hpE
        have hlt1 : u₁.fst.val * E_step + u₁.snd.val < Q := by
          rw [← hpE', Nat.mul_comm _ E_step]
          exact Nat.mul_add_lt_mul_of_lt_of_lt u₁.fst.isLt u₁.snd.isLt
        have hlt2 : u₂.fst.val * E_step + u₂.snd.val < Q := by
          rw [← hpE', Nat.mul_comm _ E_step]
          exact Nat.mul_add_lt_mul_of_lt_of_lt u₂.fst.isLt u₂.snd.isLt
        have hmod_eq : u₁.fst.val * E_step + u₁.snd.val = u₂.fst.val * E_step + u₂.snd.val := by
          have h1 : (kMin u₁ * Q + (u₁.fst.val * E_step + u₁.snd.val)) % Q =
              (kMin u₂ * Q + (u₂.fst.val * E_step + u₂.snd.val)) % Q := by
            rw [← add_assoc, ← add_assoc, heq]
          rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt1,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hlt2] at h1
        have hj_eq : u₁.snd.val = u₂.snd.val := by
          have h1 := congrArg (· % E_step) hmod_eq
          rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u₁.snd.isLt,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u₂.snd.isLt] at h1
        exact Prod.ext (Fin.ext (Nat.eq_of_mul_eq_mul_right hE_pos (by omega))) (Fin.ext hj_eq)
      have hcoeff_min_ne : (termP u_min).coeff (expVal u_min) ≠ 0 := by
        have hAu_ne : A u_min.fst u_min.snd ≠ 0 := by
          rw [hnz_def, mem_filter] at hu_min_mem
          exact hu_min_mem.2
        have hk_spec : (A u_min.fst u_min.snd).coeff (kMin u_min) ≠ 0 := by
          dsimp only [kMin]
          rw [dite_eq_left hAu_ne]
          exact Nat.find_spec (hex_k u_min hAu_ne)
        dsimp only [termP, basisK, expVal]
        rw [← mul_assoc _ (X ^ _), mul_comm (expand E _ _), mul_assoc, coeff_X_pow_mul',
          ite_eq_left (by omega),
          show kMin u_min * Q + u_min.fst.val * E_step + u_min.snd.val -
            (u_min.fst.val * E_step + u_min.snd.val) = kMin u_min * Q by omega,
          coeff_mul, sum_eq_single (kMin u_min * Q, 0)]
        · rw [coeff_expand hQ_pos, ite_eq_left ⟨kMin u_min, Nat.mul_comm _ _⟩,
            Nat.mul_div_cancel _ hQ_pos, coeff_zero_eq_eval_zero, eval_pow,
            ← coeff_zero_eq_eval_zero]
          exact mul_ne_zero hk_spec (pow_ne_zero _ hGc_c0_ne)
        · intro ab hab hne_ab
          rw [mem_antidiagonal] at hab
          have hlt : ab.fst < kMin u_min * Q := by
            by_contra hge
            exact hne_ab (Prod.ext (by omega) (by omega))
          rw [hcoeff_expand_zero u_min hu_min_mem ab hlt, zero_mul]
        · intro hnot
          exact absurd (mem_antidiagonal.mpr (Nat.add_zero (kMin u_min * Q))) hnot
      refine ⟨u_min, hu_min_mem, expVal u_min, hcoeff_min_ne, fun u hu hne_u => ?_⟩
      have hm_lt : expVal u_min < expVal u :=
        lt_of_le_of_ne (hu_min_le u hu) fun heq => hne_u (hexp_inj u hu u_min hu_min_mem heq.symm)
      dsimp only [termP, basisK]
      rw [← mul_assoc _ (X ^ _), mul_comm (expand E _ _), mul_assoc, coeff_X_pow_mul']
      split_ifs with hle_m
      · rw [coeff_mul]
        refine sum_eq_zero fun ab hab => ?_
        rw [mem_antidiagonal] at hab
        dsimp only [expVal] at hm_lt hab hle_m
        rw [hcoeff_expand_zero u hu ab (by omega), zero_mul]
      · rfl
    -- Degree bound on `P_tot` and resulting fiber count bound.
    have hbas_deg : ∀ (e : Fin p) (j : Fin E_step), (basisK e j).natDegree ≤ 2 * Q := fun e j => by
      dsimp only [basisK]
      have hx : ((X : E[X]) ^ (e.val * E_step + j.val)).natDegree ≤ e.val * E_step + j.val := by
        rw [natDegree_X_pow]
      have hg : (Gc ^ (p - 1 - e.val)).natDegree ≤ (p - 1 - e.val) * (2 * E_step) :=
        natDegree_pow_le.trans (Nat.mul_le_mul_left _ hGc_deg)
      have he := e.isLt
      have hj := j.isLt
      have hle_sum : e.val * E_step + j.val + (p - 1 - e.val) * (2 * E_step) ≤ 2 * Q := by
        have hle2 : e.val + 2 * (p - 1 - e.val) + 1 ≤ 2 * p := by omega
        have hpE' : p * E_step = Q := hpE
        nlinarith only [hle2, hj, hpE']
      exact (natDegree_mul_le_of_le hx hg).trans hle_sum
    have hP_deg_le : P_tot.natDegree ≤ L * Q + 2 * Q := by
      have h1 : P_tot.natDegree ≤ (L - 1) * Q + 2 * Q :=
        natDegree_stepanov_aux_poly_le A basisK hA_deg hbas_deg
      have hL1 : (L - 1) * Q + Q = L * Q := by
        rw [← add_one_mul, Nat.sub_add_cancel hL_pos]
      omega
    let Sc_nz : Finset E := {x : E | x ≠ 0 ∧ Algebra.trace (ZMod p) E (x + a * x⁻¹) = c}
    have hM_card : M * #Sc_nz ≤ L * Q + 2 * Q :=
      (mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero hP_ne fun x hx b hb => by
        obtain ⟨_, hx0, htr⟩ := mem_filter.mp hx
        exact hP_van x (hGc_zero x hx0 htr) b hb).trans hP_deg_le
    have hSc_nz_le : (#Sc_nz : ℝ) ≤ (Q : ℝ) / (p : ℝ) + 60 * Real.sqrt Q := by
      have hb := hMN_bound #Sc_nz hM_card
      have hcoef : (6 : ℝ) * ((8 + 2 : ℕ) : ℝ) * Real.sqrt Q = 60 * Real.sqrt Q := by norm_num
      rwa [hcoef] at hb
    have hcard_full_le : #{x : E | Algebra.trace (ZMod p) E (x + a * x⁻¹) = c} ≤ #Sc_nz + 1 := by
      have hsub : ({x : E | Algebra.trace (ZMod p) E (x + a * x⁻¹) = c} : Finset E) ⊆
          insert 0 Sc_nz := fun x hx => by
        by_cases hx0 : x = 0
        · rw [hx0]
          exact mem_insert_self 0 Sc_nz
        · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _, hx0, (mem_filter.mp hx).2⟩)
      exact (card_le_card hsub).trans (card_insert_le 0 Sc_nz)
    have hcast_full :
        ((#{x : E | Algebra.trace (ZMod p) E (x + a * x⁻¹) = c} : ℕ) : ℝ) ≤ (#Sc_nz : ℝ) + 1 := by
      exact_mod_cast hcard_full_le
    linarith only [hcast_full, hSc_nz_le, h1_le_sqrtQ]
  -- Phase 3: convert the trace-fiber bound into the Kloosterman sum bound (removing `x = 0`).
  have hnorm_E := norm_sum_stdAddChar_fiber_le
    (fun x : E => Algebra.trace (ZMod p) E (x + a * x⁻¹)) hfiber_bound
  have hkloost_eq : kloostermanSum (traceAddChar p E) 1 a =
      (∑ x : E, ZMod.stdAddChar (Algebra.trace (ZMod p) E (x + a * x⁻¹))) - 1 := by
    rw [← kloostermanSum_one_eq_sum_ite]
    have h0 : traceAddChar p E ((0 : E) + a * (0 : E)⁻¹) = 1 := by simp [traceAddChar]
    rw [← add_sum_erase univ _ (mem_univ (0 : E)), ite_eq_left rfl, zero_add]
    have hsum_er : (∑ x ∈ univ.erase (0 : E),
        if x = 0 then (0 : ℂ) else traceAddChar p E (x + a * x⁻¹)) =
        ∑ x ∈ univ.erase (0 : E), traceAddChar p E (x + a * x⁻¹) :=
      sum_congr rfl fun x hx => ite_eq_right (mem_erase.mp hx).1
    rw [hsum_er, sum_erase_eq_sub (mem_univ (0 : E)), h0]
    rfl
  have h1_le_pQ : (1 : ℝ) ≤ (p : ℝ) * Real.sqrt Q :=
    one_le_mul_of_one_le_of_one_le (by exact_mod_cast hp_prime.one_lt.le) h1_le_sqrtQ
  rw [hkloost_eq]
  calc ‖(∑ x : E, ZMod.stdAddChar (Algebra.trace (ZMod p) E (x + a * x⁻¹))) - 1‖
      ≤ ‖∑ x : E, ZMod.stdAddChar (Algebra.trace (ZMod p) E (x + a * x⁻¹))‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
    _ ≤ (p : ℝ) * (61 * Real.sqrt Q) + 1 := add_le_add hnorm_E (by simp)
    _ ≤ 62 * (p : ℝ) * Real.sqrt Q := by linarith only [h1_le_pQ]

end Cslib.NumberTheory
