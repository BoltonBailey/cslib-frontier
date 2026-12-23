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

private theorem natDegree_X_pow_mul_pow_le {E : Type*} [Field E] {P : E[X]}
    {a k d D : ℕ} (hP : P.natDegree ≤ d) (hD : a + k * d ≤ D) :
    (X ^ a * P ^ k).natDegree ≤ D :=
  (natDegree_mul_le_of_le (natDegree_X_pow_le a)
    ((natDegree_pow P k).trans_le (Nat.mul_le_mul_left k hP))).trans hD

private theorem exists_min_expand_mul_X_pow_coeff_ne_zero {E ι : Type*} [Field E]
    {s : Finset ι} {m : ℕ} (hm : 0 < m) (P : ι → E[X]) (a r : ι → ℕ) {H : E[X]}
    (hH : H.coeff 0 ≠ 0) (hne : ∃ u ∈ s, P u ≠ 0)
    (hinj : ∀ u₁ ∈ s, P u₁ ≠ 0 → ∀ u₂ ∈ s, P u₂ ≠ 0 →
      (P u₁).natTrailingDegree * m + a u₁ = (P u₂).natTrailingDegree * m + a u₂ → u₁ = u₂) :
    (∃ u₀ ∈ s, P u₀ ≠ 0 ∧ (∀ u ∈ s, P u ≠ 0 →
        (P u₀).natTrailingDegree * m + a u₀ ≤ (P u).natTrailingDegree * m + a u) ∧
      (∑ u ∈ s, expand E m (P u) * (X ^ a u * H ^ r u)).coeff
        ((P u₀).natTrailingDegree * m + a u₀) ≠ 0) ∧
      (∑ u ∈ s, expand E m (P u) * (X ^ a u * H ^ r u)) ≠ 0 := by
  classical
  let nz := s.filter fun u => P u ≠ 0
  obtain ⟨w, hw_s, hw_ne⟩ := hne
  obtain ⟨u₀, hu₀, hle⟩ := exists_min_image nz (fun u => (P u).natTrailingDegree * m + a u)
    ⟨w, mem_filter.mpr ⟨hw_s, hw_ne⟩⟩
  have hterm {u : ι} (hu : u ∈ nz) :
      (expand E m (P u) * (X ^ a u * H ^ r u)).natTrailingDegree =
        (P u).natTrailingDegree * m + a u ∧
      (expand E m (P u) * (X ^ a u * H ^ r u)).coeff
        ((P u).natTrailingDegree * m + a u) ≠ 0 := by
    have hPu := (mem_filter.mp hu).2
    have hexp : expand E m (P u) ≠ 0 := (expand_ne_zero hm).mpr hPu
    have hHr0 : (H ^ r u).coeff 0 ≠ 0 := by
      rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero]
      exact pow_ne_zero _ hH
    have hHr : H ^ r u ≠ 0 := fun h0 => hHr0 (by simp [h0])
    have hXa : (X : E[X]) ^ a u ≠ 0 := pow_ne_zero _ X_ne_zero
    have htd : (expand E m (P u)).natTrailingDegree = (P u).natTrailingDegree * m :=
      le_antisymm (natTrailingDegree_le_of_ne_zero (by
        simpa [coeff_expand_mul hm] using trailingCoeff_ne_zero.mpr hPu))
        (le_natTrailingDegree hexp fun k hk => by
          rw [coeff_expand hm]
          split_ifs with hdvd
          · obtain ⟨q, rfl⟩ := hdvd
            rw [Nat.mul_div_cancel_left _ hm]
            exact coeff_eq_zero_of_lt_natTrailingDegree
              (Nat.lt_of_mul_lt_mul_left (a := m) (by linarith))
          · rfl)
    have hdeg : (expand E m (P u) * (X ^ a u * H ^ r u)).natTrailingDegree =
        (P u).natTrailingDegree * m + a u := by
      rw [natTrailingDegree_mul hexp (mul_ne_zero hXa hHr), htd, natTrailingDegree_mul hXa hHr,
        natTrailingDegree_X_pow, natTrailingDegree_eq_zero.mpr (Or.inr hHr0), add_zero]
    exact ⟨hdeg, hdeg ▸ trailingCoeff_ne_zero.mpr (mul_ne_zero hexp (mul_ne_zero hXa hHr))⟩
  have hc : (∑ u ∈ s, expand E m (P u) * (X ^ a u * H ^ r u)).coeff
      ((P u₀).natTrailingDegree * m + a u₀) ≠ 0 := by
    rw [← sum_subset (filter_subset (fun u => P u ≠ 0) s) fun u hus hu => by
      rw [show P u = 0 by simpa [nz, hus] using hu, map_zero, zero_mul],
      finsetSum_coeff, sum_eq_single_of_mem u₀ hu₀ fun u hu hne_u =>
        coeff_eq_zero_of_lt_natTrailingDegree ((hterm hu).1.symm ▸ lt_of_le_of_ne (hle u hu)
          fun heq => hne_u (hinj u (mem_filter.mp hu).1 (mem_filter.mp hu).2
            u₀ (mem_filter.mp hu₀).1 (mem_filter.mp hu₀).2 heq.symm))]
    exact (hterm hu₀).2
  exact ⟨⟨u₀, (mem_filter.mp hu₀).1, (mem_filter.mp hu₀).2,
    fun u hus huP => hle u (mem_filter.mpr ⟨hus, huP⟩), hc⟩, fun h0 => hc (by simp [h0])⟩

private theorem hasseDeriv_X_pow_mul_pow_char_pow_lt {p : ℕ} [Fact p.Prime]
    {E : Type*} [Field E] [CharP E p] {G H : E[X]}
    {i a k w_out B_lt : ℕ} (hB : 0 < B_lt) (w_fn e_fn deg_fn : ℕ → ℕ)
    (hH : ∀ s, k = p ^ i * s → ∃ d_s : ℕ,
      w_out ≤ w_fn s * p ^ i ∧ (w_fn s * p ^ i - w_out) + p ^ i * d_s < B_lt ∧
      ∀ v ≤ s, v ≤ H.natDegree →
        HasPolyDecomp G (X ^ e_fn v) (deg_fn v) (hasseDeriv v H) ∧
        ∀ u, u + v = s → u ≤ a →
          w_fn s ≤ a - u + e_fn v ∧ (a - u + e_fn v - w_fn s) + deg_fn v ≤ d_s) :
    ∃ R W : E[X], hasseDeriv k ((X ^ a * H) ^ (p ^ i)) = G * R + X ^ w_out * W ∧
      W.natDegree < B_lt := by
  have hp : p.Prime := Fact.out
  rw [hasseDeriv_pow_char_pow]
  split_ifs with hdiv
  · obtain ⟨s, hk_eq⟩ := hdiv
    rw [hk_eq, Nat.mul_div_cancel_left s (pow_pos hp.pos i), hasseDeriv_mul]
    obtain ⟨d_s, hw_out, hB_lt, hs⟩ := hH s hk_eq
    obtain ⟨R, W, hRW, hWd⟩ := exists_sum_poly_decomp_le (antidiagonal s)
      (fun uv => hasseDeriv uv.1 (X ^ a) * hasseDeriv uv.2 H) G (X ^ w_fn s) d_s
      fun uv huv => by
        have hab := mem_antidiagonal.mp huv
        by_cases hvalid : uv.1 ≤ a ∧ uv.2 ≤ H.natDegree
        · obtain ⟨⟨Rv, Wv, hRWv, hWvd⟩, hdeg⟩ :=
            hs uv.2 (Nat.le_of_add_left_le hab.le) hvalid.2
          obtain ⟨hw, hle⟩ := hdeg uv.1 hab hvalid.1
          have hXa : hasseDeriv uv.1 (X ^ a : E[X]) = C (a.choose uv.1 : E) * X ^ (a - uv.1) := by
            rw [← one_mul (X ^ a : E[X]), ← C_1, C_mul_X_pow_eq_monomial, hasseDeriv_monomial,
              mul_one, ← C_mul_X_pow_eq_monomial]
          refine ⟨C (a.choose uv.1 : E) * X ^ (a - uv.1) * Rv,
            C (a.choose uv.1 : E) * X ^ (a - uv.1 + e_fn uv.2 - w_fn s) * Wv, ?_,
            (natDegree_mul_le_of_le (natDegree_C_mul_X_pow_le _ _) hWvd).trans hle⟩
          rw [hXa, hRWv]
          have hp_X : (X : E[X]) ^ (a - uv.1) * X ^ e_fn uv.2 =
              X ^ w_fn s * X ^ (a - uv.1 + e_fn uv.2 - w_fn s) := by
            rw [← pow_add, ← pow_add, Nat.add_sub_of_le hw]
          linear_combination C (a.choose uv.1 : E) * Wv * hp_X
        · have hzero : hasseDeriv uv.1 (X ^ a : E[X]) * hasseDeriv uv.2 H = 0 := by
            by_cases hua : uv.1 ≤ a
            · rw [hasseDeriv_eq_zero_of_lt_natDegree H uv.2 (by omega), mul_zero]
            · rw [hasseDeriv_eq_zero_of_lt_natDegree (X ^ a) uv.1
                ((natDegree_X_pow_le a).trans_lt (by omega)), zero_mul]
          exact ⟨0, 0, by rw [hzero, mul_zero, mul_zero, add_zero],
            natDegree_zero (R := E) ▸ Nat.zero_le _⟩
    refine ⟨G ^ (p ^ i - 1) * R ^ p ^ i, X ^ (w_fn s * p ^ i - w_out) * W ^ p ^ i, ?_,
      (natDegree_X_pow_mul_pow_le hWd le_rfl).trans_lt hB_lt⟩
    rw [hRW, add_pow_char_pow, mul_pow, mul_pow, ← pow_mul,
      show G ^ p ^ i = G * G ^ (p ^ i - 1) by
        conv_lhs => rw [← Nat.sub_add_cancel (pow_pos hp.pos i), pow_succ'],
      show (X : E[X]) ^ (w_fn s * p ^ i) = X ^ w_out * X ^ (w_fn s * p ^ i - w_out) by
        rw [← pow_add, Nat.add_sub_of_le hw_out]]
    ring
  · exact ⟨0, 0, by rw [mul_zero, mul_zero, add_zero], (natDegree_zero (R := E)).trans_lt hB⟩

/-- Coarse Stepanov bound for Kloosterman trace sums over large extensions `E` of `ZMod p`
(including characteristic `2`): `‖K(1, a; traceAddChar p E)‖ ≤ 62 * p * √|E|` whenever
`32 * p ^ 2 ≤ Nat.sqrt |E|`. -/
theorem stepanov_kloosterman_trace_sum_le {p : ℕ} [Fact p.Prime]
    (E : Type*) [Field E] [Fintype E] [DecidableEq E] [Algebra (ZMod p) E]
    {a : E} (ha : a ≠ 0)
    (hlarge : 32 * p ^ 2 ≤ Nat.sqrt (Fintype.card E)) :
    ‖kloostermanSum (traceAddChar p E) 1 a‖ ≤
      62 * (p : ℝ) * Real.sqrt (Fintype.card E) := by
  have hp : p.Prime := Fact.out
  have : CharP E p := (Algebra.charP_iff (ZMod p) E p).mp (ZMod.charP p)
  obtain ⟨hn_ge2, hpE⟩ := finrank_ge_two_of_p_lt_sqrt p E (by nlinarith only [hlarge, hp.two_le])
  set Q := Fintype.card E
  set n := Module.finrank (ZMod p) E
  set Es := p ^ (n - 1)
  obtain ⟨L, M, hL_pos, _, h2M, hM_lt_Q, hdim, hMN_bound⟩ := exists_stepanov_params hp.two_le
    hpE hlarge (k_deg := 4) (c_drop := 8) (c_deg := 2) (by nlinarith only [hp.two_le])
  obtain ⟨x₀, hx₀⟩ := exists_trace_ne_zero p E
  let f (u : Eˣ) := Algebra.trace (ZMod p) E (1 * (u : E) + a * ((u⁻¹ : Eˣ) : E))
  refine (norm_sum_stdAddChar_fiber_le f (C_err := 62 * Real.sqrt Q) fun c => ?_).trans_eq (by ring)
  let γ_c : E := (c * (Algebra.trace (ZMod p) E x₀)⁻¹) • x₀
  let Ac : E[X] := C a + X * (X - C γ_c)
  have hAc_deg : Ac.natDegree ≤ 2 := show (C a + X * (X - C γ_c)).natDegree ≤ 2 by compute_degree
  have hE {i} (hi : i ∈ range n) : p ^ i * p ^ (n - 1 - i) = Es ∧ p ^ i ≤ Es :=
    ⟨by rw [← pow_add, Nat.add_sub_of_le (Nat.le_sub_one_of_lt (mem_range.mp hi))],
      Nat.pow_le_pow_right hp.pos (Nat.le_sub_one_of_lt (mem_range.mp hi))⟩
  let Gc : E[X] := ∑ i ∈ range n, X ^ (Es - p ^ i) * Ac ^ (p ^ i)
  have hGc_c0_ne : Gc.coeff 0 ≠ 0 := by
    obtain ⟨⟨i₀, _, _, hle, hc⟩, _⟩ := exists_min_expand_mul_X_pow_coeff_ne_zero (s := range n)
      Nat.one_pos (fun _ => 1) (Es - p ^ ·) (p ^ ·) (H := Ac) (by simp [Ac, ha])
      ⟨n - 1, mem_range.mpr (by omega), one_ne_zero⟩ fun _ h₁ _ _ h₂ _ h => Nat.pow_right_injective
        hp.two_le (by linarith only [h, Nat.sub_add_cancel (hE h₁).2, Nat.sub_add_cancel (hE h₂).2])
    simpa only [Gc, map_one, one_mul, Nat.le_zero.mp <| (hle (n - 1) (mem_range.mpr (by omega))
      one_ne_zero).trans_eq (by simp [Es])] using hc
  have hGc_deg : Gc.natDegree ≤ 2 * Es := natDegree_sum_le_of_forall_le _ _ fun i hi =>
    natDegree_X_pow_mul_pow_le hAc_deg (by linarith only [Nat.sub_add_cancel (hE hi).2])
  have hpow_Gc := hasseDeriv_pow_decomp Gc X h2M (c_deg := 2) fun b hb1 hbM => by
    obtain ⟨_, Z, hZ, hZd⟩ := exists_sum_poly_decomp_le (range n) (fun i => hasseDeriv b
      (X ^ (Es - p ^ i) * Ac ^ p ^ i)) 0 (X ^ (Es - 2 * b)) (2 * b) fun i hi => by
        rw [show X ^ (Es - p ^ i) * Ac ^ p ^ i = (X ^ (p ^ (n - 1 - i) - 1) * Ac) ^ p ^ i
          by rw [mul_pow, ← pow_mul, Nat.sub_mul, one_mul, mul_comm _ (p ^ i), (hE hi).1]]
        exact (hasseDeriv_X_pow_mul_pow_char_pow_lt (G := 0) (i := i) (w_out := Es - 2 * b)
          (Nat.succ_pos (2 * b)) (p ^ (n - 1 - i) - 1 - ·) (fun _ => 0) (Ac.natDegree - ·)
          fun s hk_eq => by
            have : p ^ i ≤ b ∧ _ ∧ 2 * s < p ^ (n - 1 - i) := ⟨hk_eq ▸ Nat.le_mul_of_pos_right _
              (Nat.pos_of_mul_pos_left (hk_eq ▸ hb1)), Nat.mul_le_mul_left (p ^ i) hAc_deg,
              by nlinarith only [hbM, hk_eq, h2M, pow_pos hp.pos i, (hE hi).1]⟩
            have hws : (p ^ (n - 1 - i) - 1 - s) * p ^ i = Es - p ^ i - b := by rw [Nat.sub_mul,
              Nat.sub_mul, one_mul, mul_comm _ (p ^ i), (hE hi).1, mul_comm s, ← hk_eq]
            exact ⟨Ac.natDegree, by omega, by omega, fun v _ hv =>
              ⟨⟨0, _, by simp, natDegree_hasseDeriv_le Ac v⟩,
              fun u hu hua => ⟨by omega, by omega⟩⟩⟩).imp fun _ h =>
          h.imp fun _ => And.imp_right Nat.le_of_lt_succ
    exact ⟨Z, by simpa only [Gc, map_sum, zero_mul, zero_add] using hZ, hZd⟩
  have hfe (e : Fin p) (j : Fin Es) : (finProdFinEquiv (e, j)).val = e.val * Es + j.val :=
    by rw [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk, mul_comm, add_comm]
  let basisK (e : Fin p) (j : Fin Es) := X ^ (finProdFinEquiv (e, j)).val * Gc ^ (p - 1 - e.val)
  obtain ⟨A, hA_ne, hA_deg, hP_van⟩ := exists_stepanov_aux_poly hM_lt_Q hdim Gc X
    (fun m => (p - 1) * Es - 2 * m.val) basisK fun m e j => by
      simpa only [pow_zero, pow_one] using hasseDeriv_X_pow_mul_pow_char_pow_lt (G := Gc) (i := 0)
        (a := (finProdFinEquiv (e, j)).val) (H := Gc ^ (p - 1 - e.val)) (by positivity)
        (fun s => (p - 1) * Es - 2 * s) (fun v => (p - 1 - e.val) * Es - 2 * v) (2 * ·)
        fun s hs => by
          obtain rfl : s = m.val := by simpa only [pow_zero, one_mul] using hs.symm
          have : ↑e * Es + (p - 1 - ↑e) * Es = (p - 1) * Es ∧ 2 * ↑m ≤ (p - 1) * Es ∧ _ :=
            ⟨by rw [← add_mul, Nat.add_sub_of_le (Nat.le_sub_one_of_lt e.isLt)],
              by nlinarith only [Nat.sub_add_cancel hp.pos, hp.two_le, h2M, m.isLt], hfe e j⟩
          exact ⟨j.val + 2 * m.val, by simp, by simpa using (by omega : ↑j + 2 * ↑m < Es + 4 * M),
            fun v hvs hv_deg => ⟨hpow_Gc _ (hvs.trans_lt m.isLt), fun u hu hua => by
              have hv_le : 2 * v ≤ (p - 1 - e.val) * Es := (Nat.eq_zero_or_pos (p - 1 - e.val)).elim
                (fun h0 => by nlinarith only [h0, hv_deg.trans natDegree_pow_le])
                (fun hpos => by nlinarith only [hvs, m.isLt, h2M, hpos])
              exact ⟨by omega, by omega⟩⟩⟩
  have hP_ne : (∑ e, ∑ j, expand E Q (A e j) * basisK e j) ≠ 0 := fun h0 =>
    (exists_min_expand_mul_X_pow_coeff_ne_zero Fintype.card_pos (fun u : _ × _ => A u.1 u.2)
      (fun u => (finProdFinEquiv u).val) (fun u => p - 1 - u.1.val) hGc_c0_ne
      ⟨(hA_ne.choose, hA_ne.choose_spec.choose), mem_univ _, hA_ne.choose_spec.choose_spec⟩
      fun u₁ _ _ u₂ _ _ h => finProdFinEquiv.injective <| Fin.ext <| by
        simpa only [Q, add_comm (_ * Fintype.card E), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt ((finProdFinEquiv u₁).isLt.trans_eq hpE),
          Nat.mod_eq_of_lt ((finProdFinEquiv u₂).isLt.trans_eq hpE)] using congrArg (· % Q) h).2
      ((Fintype.sum_prod_type _).trans h0)
  have hcard_le : #{u : Eˣ | f u = c} ≤ #{x : E | Gc.eval x = 0} :=
    card_le_card_of_injOn (fun u : Eˣ => (u : E)) (fun u hu => mem_filter.mpr ⟨mem_univ _, by
      have hpow := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) E (↑u + a * (↑u)⁻¹ - γ_c)
      rw [show Algebra.trace (ZMod p) E _ = 0 by
        simpa only [f, γ_c, map_sub, LinearMap.map_smul, smul_eq_mul, inv_mul_cancel_right₀ hx₀,
          sub_eq_zero, one_mul, Units.val_inv_eq_inv_val] using (mem_filter.mp hu).2,
        map_zero, Nat.card_zmod] at hpow
      have hAc : Ac.eval (u : E) = (u : E) * ((u : E) + a * (u : E)⁻¹ - γ_c) := by rw [eval_add,
        eval_C, eval_mul, eval_X, eval_sub, eval_X, eval_C, mul_sub, mul_sub, mul_add,
        mul_left_comm (u : E) a, mul_inv_cancel₀ u.ne_zero, mul_one, ← add_sub_assoc, add_comm a]
      rw [eval_finsetSum, sum_congr rfl fun i hi => by
        rw [eval_mul, eval_X_pow, eval_pow, hAc, mul_pow, ← mul_assoc, ← pow_add,
          Nat.sub_add_cancel (hE hi).2], ← mul_sum, ← hpow, mul_zero]⟩) Units.val_injective.injOn
  have hSc := hMN_bound _ ((Nat.mul_le_mul_left M hcard_le).trans
    ((mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero hP_ne fun x hx =>
      hP_van x (mem_filter.mp hx).2).trans ((natDegree_stepanov_aux_poly_le A basisK hA_deg
        (D_bas := 2 * Q) fun e j => natDegree_X_pow_mul_pow_le hGc_deg (by
          nlinarith only [j.isLt, hfe e j, hpE, show e.val + 2 * (p - 1 - e.val) + 1 ≤ 2 * p
            by omega])).trans (by nlinarith only [Nat.sub_add_cancel hL_pos]))))
  linarith only [hSc, Real.one_le_sqrt.mpr (show (1 : ℝ) ≤ Q by exact_mod_cast Fintype.card_pos),
    (div_le_one (Nat.cast_pos (α := ℝ).mpr hp.pos)).mpr (Nat.one_le_cast.mpr hp.pos),
    show (Q : ℝ) / p - (Fintype.card Eˣ : ℝ) / p = 1 / p by rw [Fintype.card_units,
      Nat.cast_sub Fintype.card_pos, Nat.cast_one, sub_div, sub_sub_cancel],
    show (6 : ℝ) * ((8 + 2 : ℕ) : ℝ) * Real.sqrt Q = 60 * Real.sqrt Q by norm_num]

end Cslib.NumberTheory
