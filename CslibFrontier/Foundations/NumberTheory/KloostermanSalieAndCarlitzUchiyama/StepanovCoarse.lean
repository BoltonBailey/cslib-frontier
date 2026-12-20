/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.TraceAndGaussSums
public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.PoleBlowupAndNewton

import CslibFrontier.Foundations.NumberTheory.StepanovCharacterSum

/-!
# Stepanov Auxiliary-Polynomial Engine and Coarse Polynomial Trace Bounds

This module builds the reusable Stepanov Hasse-derivative polynomial-method engine over finite
fields `E` of characteristic `p` (including `p = 2`) and applies it to prove a coarse `O(p d² √|E|)`
trace-sum bound for any polynomial `f : E[X]` with `p ∤ deg f` when `|E|` is sufficiently large.

## Main results

* `Cslib.NumberTheory.HasPolyDecomp`: decomposition `f = G * R + K * W` with `W.natDegree ≤ B`.
* `Cslib.NumberTheory.norm_sum_stdAddChar_fiber_le`: converts uniform upper bounds on trace fibers
  into a norm bound on `∑ x, ZMod.stdAddChar (trFn x)`.
* `Cslib.NumberTheory.exists_stepanov_aux_poly`: constructs a nonzero block-expanded auxiliary
  polynomial whose Hasse derivatives of order `< M` vanish on `{x | G.eval x = 0}`.
* `Cslib.NumberTheory.natDegree_stepanov_aux_poly_le`: shared degree bound for the block-expanded
  Stepanov auxiliary polynomial.
* `Cslib.NumberTheory.exists_stepanov_params`: selects explicit `(L, M)` parameters satisfying the
  rank-nullity dimension inequality and yielding the `√Q` fiber bound.
* `Cslib.NumberTheory.hasseDeriv_pow_decomp`: propagates Hasse-derivative decompositions from `Gc`
  to arbitrary powers `Gc ^ r`.
* `Cslib.NumberTheory.stepanov_poly_trace_sum_le`: coarse Stepanov bound
  `‖∑ x : E, traceAddChar p E (f.eval x)‖ ≤ 18 * p * d ^ 2 * √|E|` for `16 p² d² ≤ √|E|`.

## Implementation notes

The decomposition predicate `HasPolyDecomp` avoids repeating existentially quantified conjunctions
across Hasse-derivative induction steps (`exists_sum_poly_decomp_le`, `hasseDeriv_pow_decomp`, and
both the polynomial and Kloosterman Stepanov applications). The Hasse-derivative identities
`Cslib.ForMathlib.Polynomial.hasseDeriv_expand_char_pow` and
`Cslib.ForMathlib.Polynomial.hasseDeriv_pow_char_pow`, together with the shared multiplicity and
rank-nullity lemmas
`Cslib.ForMathlib.FiniteField.mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero` and
`Cslib.ForMathlib.FiniteField.exists_ne_zero_ker_poly`, are imported privately from
`CslibFrontier.Foundations.NumberTheory.StepanovCharacterSum`.

## References

* S. A. Stepanov, *The number of points of a hyperelliptic curve over a finite prime field*,
  Izv. Akad. Nauk SSSR Ser. Mat. 33 (1969), 1171–1181.
* E. Bombieri, *Counting points on curves over finite fields (d'après S. A. Stepanov)*, Séminaire
  Bourbaki 430 (1972/73), 234–241.
-/

public section

namespace Cslib.NumberTheory

open Finset Polynomial
open Cslib.ForMathlib.Polynomial (hasseDeriv_expand_char_pow hasseDeriv_pow_char_pow)
open Cslib.ForMathlib.FiniteField (exists_ne_zero_ker_poly
  mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero)
open scoped BigOperators

/-! ### Trace-fiber summation -/

/-- Converts a uniform upper bound on every fiber `{x | trFn x = c}` into an `O(p * C_err)` bound
on the additive character sum `∑ x, ZMod.stdAddChar (trFn x)`. -/
theorem norm_sum_stdAddChar_fiber_le {p : ℕ} [Fact p.Prime] {α : Type*} [Fintype α]
    (trFn : α → ZMod p) {C_err : ℝ}
    (hfiber : ∀ c : ZMod p,
      ((#{x : α | trFn x = c} : ℕ) : ℝ) ≤ (Fintype.card α : ℝ) / (p : ℝ) + C_err) :
    ‖∑ x : α, ZMod.stdAddChar (trFn x)‖ ≤ (p : ℝ) * C_err := by
  classical
  have hp_prime : p.Prime := Fact.out
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  let B_up : ℝ := (Fintype.card α : ℝ) / (p : ℝ) + C_err
  have hzero_std : ∑ c : ZMod p, ZMod.stdAddChar c = 0 := by
    refine AddChar.sum_eq_zero_of_ne_one ?_
    have hprim := (ZMod.isPrimitive_stdAddChar p) (one_ne_zero : (1 : ZMod p) ≠ 0)
    intro h1
    apply hprim
    ext x
    simp [h1]
  have hpart : (∑ x : α, ZMod.stdAddChar (trFn x)) =
      -(∑ c : ZMod p, ((B_up - (#{x : α | trFn x = c} : ℕ) : ℝ) : ℂ) * ZMod.stdAddChar c) := by
    have hfib := sum_fiberwise_of_maps_to (s := (univ : Finset α)) (t := (univ : Finset (ZMod p)))
      (g := trFn) (f := fun x => ZMod.stdAddChar (trFn x)) (fun _ _ => mem_univ _)
    rw [← hfib]
    simp_rw [Complex.ofReal_sub, sub_mul]
    rw [sum_sub_distrib, ← mul_sum, hzero_std, mul_zero, zero_sub, neg_neg]
    refine sum_congr rfl fun c _ => ?_
    have hc_eq : ∀ x ∈ ({x : α | trFn x = c} : Finset α),
        ZMod.stdAddChar (trFn x) = ZMod.stdAddChar c :=
      fun x hx => by rw [(mem_filter.mp hx).2]
    rw [sum_congr rfl hc_eq, sum_const, nsmul_eq_mul, Complex.ofReal_natCast]
  have hcard_sum : (∑ c : ZMod p, ((#{x : α | trFn x = c} : ℕ) : ℝ)) = (Fintype.card α : ℝ) := by
    rw [← Nat.cast_sum]
    congr 1
    have hc := card_eq_sum_card_fiberwise (s := (univ : Finset α)) (t := (univ : Finset (ZMod p)))
      (f := trFn) (fun _ _ => mem_univ _)
    simpa only [card_univ] using hc.symm
  rw [hpart, norm_neg]
  calc ‖∑ c : ZMod p, ((B_up - (#{x : α | trFn x = c} : ℕ) : ℝ) : ℂ) * ZMod.stdAddChar c‖
      ≤ ∑ c : ZMod p,
          ‖((B_up - (#{x : α | trFn x = c} : ℕ) : ℝ) : ℂ) * ZMod.stdAddChar c‖ :=
        norm_sum_le _ _
    _ = ∑ c : ZMod p, (B_up - (#{x : α | trFn x = c} : ℕ)) := by
        refine sum_congr rfl fun c _ => ?_
        have hnn : 0 ≤ B_up - (#{x : α | trFn x = c} : ℕ) := sub_nonneg.mpr (hfiber c)
        have hstd_norm : ‖ZMod.stdAddChar c‖ = 1 := by
          rw [ZMod.stdAddChar_apply, Circle.norm_coe]
        rw [norm_mul, hstd_norm, mul_one, Complex.norm_real, Real.norm_of_nonneg hnn]
    _ = (p : ℝ) * C_err := by
        rw [sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, hcard_sum]
        dsimp only [B_up]
        have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
        field_simp [hp_ne]
        ring

/-! ### Linear algebra, auxiliary polynomial construction, and Stepanov parameters -/

/-- Polynomial decomposition modulo `G` with pole factor `K` and degree bound `B`:
`f = G * R + K * W` for some `R, W` with `W.natDegree ≤ B`. -/
@[expose] def HasPolyDecomp {E : Type*} [Field E] (G K : E[X]) (B : ℕ) (f : E[X]) : Prop :=
  ∃ R W : E[X], f = G * R + K * W ∧ W.natDegree ≤ B

/-- Constructs a nontrivial `|E|`-expanded Stepanov auxiliary polynomial whose Hasse derivatives of
order `< M` vanish at every root of `G` in `E`. -/
theorem exists_stepanov_aux_poly {E : Type*} [Field E] [Fintype E]
    {p E_step L M B₀ : ℕ}
    (hM_lt_q : M < Fintype.card E)
    (hdim : M * (L + B₀) < p * E_step * L)
    (G K_pole : E[X]) (pow_pole : Fin M → ℕ)
    (basisPoly : Fin p → Fin E_step → E[X])
    (hderiv : ∀ (m : Fin M) (e : Fin p) (j : Fin E_step),
      ∃ R W : E[X],
        hasseDeriv m.val (basisPoly e j) = G * R + K_pole ^ (pow_pole m) * W ∧
        W.natDegree < B₀) :
    ∃ A : Fin p → Fin E_step → E[X],
      (∃ e j, A e j ≠ 0) ∧
      (∀ e j, (A e j).natDegree < L) ∧
      ∀ x : E, G.eval x = 0 → ∀ b < M,
        (hasseDeriv b (∑ e : Fin p, ∑ j : Fin E_step,
            expand E (Fintype.card E) (A e j) * basisPoly e j)).eval x = 0 := by
  classical
  have hL : 1 ≤ L := by
    rcases Nat.eq_zero_or_pos L with rfl | h
    · simp at hdim
    · exact h
  choose R_fn W_fn hRW using hderiv
  let Idx := Fin p × Fin E_step × Fin L
  have hcard_idx : Fintype.card Idx = p * E_step * L := by
    dsimp only [Idx]
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      mul_assoc]
  have hdeg_Φ : ∀ (m : Fin M) (idx : Idx),
      (X ^ idx.snd.snd.val * W_fn m idx.fst idx.snd.fst).natDegree < L + B₀ := fun m idx => by
    have h1 : ((X : E[X]) ^ idx.snd.snd.val).natDegree ≤ idx.snd.snd.val := by rw [natDegree_X_pow]
    have h2 : (W_fn m idx.fst idx.snd.fst).natDegree < B₀ := (hRW m idx.fst idx.snd.fst).2
    have h3 : idx.snd.snd.val < L := idx.snd.snd.isLt
    exact natDegree_mul_le.trans_lt (by omega)
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_ne_zero_ker_poly (D := L + B₀)
    (hcard_idx ▸ hdim) (fun m (idx : Idx) => X ^ idx.snd.snd.val * W_fn m idx.fst idx.snd.fst)
    hdeg_Φ
  let A (e : Fin p) (j : Fin E_step) : E[X] :=
    ∑ k : Fin L, C (v (e, j, k)) * X ^ k.val
  have hA_deg : ∀ e j, (A e j).natDegree < L := fun e j =>
    natDegree_sum_lt univ _ hL fun k _ =>
      (natDegree_C_mul_X_pow_le (v (e, j, k)) k.val).trans_lt k.isLt
  have hA_ne : ∃ e j, A e j ≠ 0 := by
    obtain ⟨⟨e₀, j₀, k₀⟩, hne0⟩ := hv_ne
    refine ⟨e₀, j₀, fun h0 => hne0 ?_⟩
    have hc := congrArg (fun P : E[X] => P.coeff k₀.val) h0
    rw [coeff_zero, finsetSum_coeff, sum_eq_single k₀] at hc
    · simpa only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one] using hc
    · intro k _ hk
      have hval_ne : k₀.val ≠ k.val := fun hv => hk (Fin.ext hv.symm)
      simp only [coeff_C_mul, coeff_X_pow, hval_ne, ↓reduceIte, mul_zero]
    · intro hnot
      exact absurd (mem_univ k₀) hnot
  have hW_poly_zero : ∀ m : Fin M,
      (∑ e : Fin p, ∑ j : Fin E_step, A e j * W_fn m e j) = 0 := by
    intro m
    have hflat : (∑ e : Fin p, ∑ j : Fin E_step, A e j * W_fn m e j) =
        ∑ idx : Idx, C (v idx) * (X ^ idx.snd.snd.val * W_fn m idx.fst idx.snd.fst) := by
      dsimp only [A, Idx]
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun e _ => ?_
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun j _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun k _ => mul_assoc _ _ _
    rw [hflat, hv_ker m]
  refine ⟨A, hA_ne, hA_deg, fun x hxG b hbM => ?_⟩
  let m : Fin M := ⟨b, hbM⟩
  have hhd_sum :
      hasseDeriv b (∑ e : Fin p, ∑ j : Fin E_step,
          expand E (Fintype.card E) (A e j) * basisPoly e j) =
        ∑ e : Fin p, ∑ j : Fin E_step,
          expand E (Fintype.card E) (A e j) * hasseDeriv b (basisPoly e j) := by
    rw [map_sum]
    refine sum_congr rfl fun e _ => ?_
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    let qChar := ringChar E
    have : Fact qChar.Prime := ⟨CharP.char_is_prime E qChar⟩
    have : CharP E qChar := ringChar.charP E
    obtain ⟨n_card, _, hn_card⟩ := FiniteField.card E qChar
    rw [hasseDeriv_mul, sum_eq_single (0, b)]
    · simp only [hasseDeriv_zero, LinearMap.id_apply]
    · intro uv huv hne
      rw [mem_antidiagonal] at huv
      have huv1 : 1 ≤ uv.fst := by
        by_contra h0
        exact hne (Prod.ext (by omega) (by omega))
      have hndvd : ¬ qChar ^ (n_card : ℕ) ∣ uv.fst := by
        rw [← hn_card]
        exact Nat.not_dvd_of_pos_of_lt huv1 (by omega)
      rw [hn_card, hasseDeriv_expand_char_pow, ite_eq_right hndvd, zero_mul]
    · intro hnot
      exact absurd (mem_antidiagonal.mpr (Nat.zero_add b)) hnot
  rw [hhd_sum, ← coe_evalRingHom, map_sum (evalRingHom x)]
  have hterm_eval : ∀ (e : Fin p),
      evalRingHom x (∑ j : Fin E_step,
          expand E (Fintype.card E) (A e j) * hasseDeriv b (basisPoly e j)) =
        (K_pole.eval x) ^ (pow_pole m) *
          evalRingHom x (∑ j : Fin E_step, A e j * W_fn m e j) := by
    intro e
    rw [map_sum (evalRingHom x), map_sum (evalRingHom x), mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have hrw : hasseDeriv b (basisPoly e j) =
        G * R_fn m e j + K_pole ^ (pow_pole m) * W_fn m e j := (hRW m e j).1
    simp only [coe_evalRingHom]
    rw [eval_mul, expand_eval, FiniteField.pow_card, hrw, eval_add, eval_mul, hxG, zero_mul,
      zero_add, eval_mul, eval_pow, eval_mul]
    ring
  rw [sum_congr rfl fun e _ => hterm_eval e, ← mul_sum, ← map_sum (evalRingHom x),
    hW_poly_zero m, map_zero, mul_zero]

private theorem stepanov_fiber_bound_of_mul {p Q L M N C : ℕ}
    (hp_pos : 0 < p) (hM_pos : 0 < M) (hL2 : 2 ≤ L) (hM_half : p * L ≤ 2 * M)
    (h2pL_gt : Nat.sqrt Q < 2 * p * (L + 1)) (hp_mul_N : p * (M * N) ≤ M * Q + C * p * Q) :
    (N : ℝ) ≤ (Q : ℝ) / (p : ℝ) + 6 * (C : ℝ) * Real.sqrt Q := by
  have hQ_le_6M : (Q : ℝ) ≤ 6 * (M : ℝ) * Real.sqrt Q := by
    have hlt_sq : Q < (Nat.sqrt Q + 1) * (Nat.sqrt Q + 1) := Nat.lt_succ_sqrt Q
    have h6M_ge : Nat.sqrt Q + 1 ≤ 6 * M := by
      have h1 : 2 * p * (L + 1) ≤ 3 * (p * L) := by
        calc 2 * p * (L + 1) = 2 * (p * L) + p * 2 := by ring
          _ ≤ 2 * (p * L) + p * L := Nat.add_le_add_left (Nat.mul_le_mul_left p hL2) _
          _ = 3 * (p * L) := by ring
      calc Nat.sqrt Q + 1 ≤ 2 * p * (L + 1) := h2pL_gt
        _ ≤ 3 * (p * L) := h1
        _ ≤ 3 * (2 * M) := Nat.mul_le_mul_left 3 hM_half
        _ = 6 * M := by ring
    have hnat : Q ≤ (6 * M) ^ 2 :=
      hlt_sq.le.trans (by
        rw [sq]
        exact Nat.mul_le_mul h6M_ge h6M_ge)
    have hsqrt_le : Real.sqrt Q ≤ 6 * (M : ℝ) := by
      rw [Real.sqrt_le_left (by positivity)]
      exact_mod_cast hnat
    calc (Q : ℝ) = Real.sqrt Q * Real.sqrt Q := (Real.mul_self_sqrt (Nat.cast_nonneg Q)).symm
      _ ≤ (6 * (M : ℝ)) * Real.sqrt Q :=
          mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg Q)
  have hcast : (p : ℝ) * ((M : ℝ) * (N : ℝ)) ≤
      (M : ℝ) * (Q : ℝ) + (C : ℝ) * (p : ℝ) * (Q : ℝ) := by
    exact_mod_cast hp_mul_N
  have hp_pos_r : (0 : ℝ) < (p : ℝ) := by positivity
  have hdiv : (p : ℝ) * ((M : ℝ) * ((Q : ℝ) / (p : ℝ))) = (M : ℝ) * (Q : ℝ) := by
    field_simp [hp_pos_r.ne']
  have hCp_nn : (0 : ℝ) ≤ (C : ℝ) * (p : ℝ) := by positivity
  have hprod := mul_le_mul_of_nonneg_left hQ_le_6M hCp_nn
  have hpM_pos : (0 : ℝ) < (p : ℝ) * (M : ℝ) := by positivity
  have h1 : ((p : ℝ) * (M : ℝ)) * (N : ℝ) ≤
      ((p : ℝ) * (M : ℝ)) * ((Q : ℝ) / (p : ℝ) + 6 * (C : ℝ) * Real.sqrt Q) := by
    linarith only [hcast, hdiv, hprod]
  exact le_of_mul_le_mul_left h1 hpM_pos

/-- Parameter selector for Stepanov's auxiliary polynomial: produces `(L, M)` satisfying the
rank-nullity inequality and turning `M * N ≤ L * Q + c_deg * Q` into a `Q / p + O(√Q)` bound. -/
theorem exists_stepanov_params {p Q E_step k_deg c_drop c_deg : ℕ}
    (hp2 : 2 ≤ p) (hpE : p * E_step = Q)
    (hlarge : 4 * c_drop * p ^ 2 ≤ Nat.sqrt Q)
    (hcoef : p + k_deg * p ^ 2 < 4 * c_drop * p ^ 2) :
    ∃ L M : ℕ, 1 ≤ L ∧ 1 ≤ M ∧ 2 * M ≤ E_step ∧ M < Q ∧
      M * (L + (E_step + k_deg * M)) < p * E_step * L ∧
      (∀ N : ℕ, M * N ≤ L * Q + c_deg * Q →
        (N : ℝ) ≤ (Q : ℝ) / (p : ℝ) + 6 * ((c_drop + c_deg : ℕ) : ℝ) * Real.sqrt Q) := by
  have hc_drop : 1 ≤ c_drop := by
    rcases Nat.eq_zero_or_pos c_drop with rfl | h
    · simp at hcoef
    · exact h
  have h2p_pos : 0 < 2 * p := by omega
  let L : ℕ := Nat.sqrt Q / (2 * p)
  have hL_ge : 2 * c_drop * p ≤ L := by
    have hmul_eq : 2 * c_drop * p * (2 * p) = 4 * c_drop * p ^ 2 := by ring
    have h1 : 2 * c_drop * p * (2 * p) ≤ Nat.sqrt Q := hmul_eq ▸ hlarge
    have hdiv := Nat.div_le_div_right (c := 2 * p) h1
    rwa [Nat.mul_div_cancel _ h2p_pos] at hdiv
  have h2pL_le : 2 * p * L ≤ Nat.sqrt Q := Nat.mul_div_le (Nat.sqrt Q) (2 * p)
  have h2pL_gt : Nat.sqrt Q < 2 * p * (L + 1) := Nat.lt_mul_div_succ (Nat.sqrt Q) h2p_pos
  have h4pL2_le_E : 4 * p * L ^ 2 ≤ E_step :=
    Nat.le_of_mul_le_mul_left (by
      calc p * (4 * p * L ^ 2) = (2 * p * L) * (2 * p * L) := by ring
        _ ≤ Nat.sqrt Q * Nat.sqrt Q := Nat.mul_le_mul h2pL_le h2pL_le
        _ ≤ p * E_step := (Nat.sqrt_le Q).trans_eq hpE.symm) (by omega)
  have hL2 : 2 ≤ L := by
    have hbase : 2 ≤ 2 * 1 * 2 := by decide
    exact (hbase.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hc_drop) hp2)).trans hL_ge
  have h2cp_le_pL : 2 * (c_drop * p) ≤ p * L :=
    calc 2 * (c_drop * p) = (2 * c_drop * p) * 1 := by ring
      _ ≤ (2 * c_drop * p) * p := Nat.mul_le_mul_left _ (by omega)
      _ = p * (2 * c_drop * p) := by ring
      _ ≤ p * L := Nat.mul_le_mul_left p hL_ge
  have hcp_pos : 1 ≤ c_drop * p := Nat.mul_pos hc_drop (by omega)
  let M : ℕ := p * L - c_drop * p
  have hM_add : M + c_drop * p = p * L := Nat.sub_add_cancel (by omega)
  have hM_le_pL : M ≤ p * L := Nat.sub_le _ _
  have h2M_le_E : 2 * M ≤ E_step :=
    (calc 2 * M ≤ (2 * p) * L := (Nat.mul_le_mul_left 2 hM_le_pL).trans_eq (by ring)
      _ ≤ (4 * p) * L ^ 2 := Nat.mul_le_mul (by omega) (Nat.le_self_pow (by decide) L)
      _ = 4 * p * L ^ 2 := by ring).trans h4pL2_le_E
  have hE_le : E_step ≤ Q := hpE ▸ Nat.le_mul_of_pos_left _ (by omega)
  have hdim : M * (L + (E_step + k_deg * M)) < p * E_step * L := by
    have hML : M * L ≤ p * L ^ 2 := (Nat.mul_le_mul_right L hM_le_pL).trans_eq (by ring)
    have hkM2 : k_deg * M ^ 2 ≤ k_deg * p ^ 2 * L ^ 2 :=
      (Nat.mul_le_mul_left k_deg (Nat.pow_le_pow_left hM_le_pL 2)).trans_eq (by ring)
    have hrem : M * L + k_deg * M ^ 2 < c_drop * p * E_step :=
      calc M * L + k_deg * M ^ 2
          ≤ (p + k_deg * p ^ 2) * L ^ 2 := (Nat.add_le_add hML hkM2).trans_eq (by ring)
        _ < (4 * c_drop * p ^ 2) * L ^ 2 := Nat.mul_lt_mul_of_pos_right hcoef (by positivity)
        _ = c_drop * p * (4 * p * L ^ 2) := by ring
        _ ≤ c_drop * p * E_step := Nat.mul_le_mul_left _ h4pL2_le_E
    calc M * (L + (E_step + k_deg * M))
        = M * E_step + (M * L + k_deg * M ^ 2) := by ring
      _ < M * E_step + c_drop * p * E_step := Nat.add_lt_add_left hrem _
      _ = (M + c_drop * p) * E_step := by ring
      _ = p * E_step * L := by
          rw [hM_add]
          ring
  refine ⟨L, M, by omega, by omega, h2M_le_E, by omega, hdim, fun N hMN => ?_⟩
  have hp_mul_N : p * (M * N) ≤ M * Q + (c_drop + c_deg) * p * Q :=
    calc p * (M * N) ≤ p * (L * Q + c_deg * Q) := Nat.mul_le_mul_left p hMN
      _ = (M + c_drop * p) * Q + c_deg * p * Q := by
          rw [hM_add]
          ring
      _ = M * Q + (c_drop + c_deg) * p * Q := by ring
  exact stepanov_fiber_bound_of_mul (C := c_drop + c_deg) (by omega) (by omega)
    hL2 (by omega) h2pL_gt hp_mul_N

/-- If `p < Nat.sqrt |E|`, then `finrank (ZMod p) E ≥ 2` and `p * p ^ (finrank - 1) = |E|`. -/
theorem finrank_ge_two_of_p_lt_sqrt (p : ℕ) [Fact p.Prime] (E : Type*) [Field E]
    [Fintype E] [Algebra (ZMod p) E] (hlt : p < Nat.sqrt (Fintype.card E)) :
    2 ≤ Module.finrank (ZMod p) E ∧ p * p ^ (Module.finrank (ZMod p) E - 1) = Fintype.card E := by
  obtain ⟨hcard, hn1⟩ := card_eq_pow_finrank_and_pos p E
  have hn2 : 2 ≤ Module.finrank (ZMod p) E := by
    by_contra! hlt2
    have hneq1 : Module.finrank (ZMod p) E = 1 := by omega
    rw [hneq1, pow_one] at hcard
    have := (Nat.sqrt_le_self (Fintype.card E)).trans_eq hcard
    omega
  refine ⟨hn2, ?_⟩
  rw [hcard, ← pow_succ', Nat.sub_add_cancel hn1]

/-- Finite sums preserve `HasPolyDecomp G K B`. -/
theorem exists_sum_poly_decomp_le {E ι : Type*} [Field E] (s : Finset ι)
    (f : ι → E[X]) (G K : E[X]) (B : ℕ)
    (h : ∀ i ∈ s, HasPolyDecomp G K B (f i)) :
    HasPolyDecomp G K B (∑ i ∈ s, f i) := by
  classical
  have h' : ∀ i : ι, ∃ R W : E[X], i ∈ s → f i = G * R + K * W ∧ W.natDegree ≤ B := fun i =>
    if hi : i ∈ s then
      let ⟨R, W, hRW⟩ := h i hi
      ⟨R, W, fun _ => hRW⟩
    else ⟨0, 0, fun h0 => absurd h0 hi⟩
  choose R W hRW using h'
  refine ⟨∑ i ∈ s, R i, ∑ i ∈ s, W i, ?_, ?_⟩
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i hi => (hRW i hi).1
  · exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => (hRW i hi).2

/-- Propagates a Hasse-derivative decomposition of `Gc` to every power `Gc ^ r`. -/
theorem hasseDeriv_pow_decomp {E : Type*} [Field E] (Gc K : E[X])
    {M step c_sub c_deg : ℕ} (hsub_le : c_sub * M ≤ step)
    (hGc : ∀ b, 1 ≤ b → b < M →
      ∃ Z : E[X], hasseDeriv b Gc = K ^ (step - c_sub * b) * Z ∧ Z.natDegree ≤ c_deg * b) :
    ∀ (r : ℕ) {b₂ : ℕ}, b₂ < M →
      HasPolyDecomp Gc (K ^ (r * step - c_sub * b₂)) (c_deg * b₂) (hasseDeriv b₂ (Gc ^ r)) := by
  intro r
  induction r with
  | zero =>
    intro b₂ _
    by_cases hb0 : b₂ = 0
    · subst hb0
      exact ⟨0, 1, by simp, by simp⟩
    · exact ⟨0, 0, by simp [hasseDeriv_apply_one _ (Nat.pos_of_ne_zero hb0)], by simp⟩
  | succ r ih =>
    intro b₂ hb₂
    rw [pow_succ', hasseDeriv_mul]
    refine exists_sum_poly_decomp_le (antidiagonal b₂) _ Gc (K ^ ((r + 1) * step - c_sub * b₂))
      (c_deg * b₂) fun uv huv => ?_
    rw [mem_antidiagonal] at huv
    by_cases hu0 : uv.fst = 0
    · refine ⟨hasseDeriv uv.snd (Gc ^ r), 0, ?_, by simp⟩
      rw [hu0, hasseDeriv_zero, LinearMap.id_apply, mul_zero, add_zero]
    · obtain ⟨Zu, hZu_eq, hZu_deg⟩ := hGc uv.fst (by omega) (by omega)
      by_cases hr0 : r = 0
      · subst hr0
        by_cases hv0 : uv.snd = 0
        · have hub : uv.fst = b₂ := by omega
          refine ⟨0, Zu, ?_, by simpa [hub] using hZu_deg⟩
          rw [hv0, pow_zero, hasseDeriv_zero, LinearMap.id_apply, mul_one, mul_zero, zero_add,
            zero_add, one_mul, hZu_eq, hub]
        · refine ⟨0, 0, ?_, by simp⟩
          rw [pow_zero, hasseDeriv_apply_one _ (Nat.pos_of_ne_zero hv0), mul_zero, mul_zero,
            mul_zero, add_zero]
      · obtain ⟨Rv, Wv, hRWv, hWv_deg⟩ := ih (by omega : uv.snd < M)
        have h1u : c_sub * uv.fst ≤ step :=
          (Nat.mul_le_mul_left c_sub (by omega : uv.fst ≤ M)).trans hsub_le
        have h1v : c_sub * uv.snd ≤ r * step := by
          calc c_sub * uv.snd ≤ c_sub * M := Nat.mul_le_mul_left c_sub (by omega)
            _ ≤ 1 * step := by simpa only [one_mul] using hsub_le
            _ ≤ r * step := Nat.mul_le_mul_right step (by omega)
        have hexp_sum : (step - c_sub * uv.fst) + (r * step - c_sub * uv.snd) =
            (r + 1) * step - c_sub * b₂ := by
          have h1 : (r + 1) * step = step + r * step := by ring
          have h2 : c_sub * b₂ = c_sub * uv.fst + c_sub * uv.snd := by rw [← huv, mul_add]
          omega
        refine ⟨K ^ (step - c_sub * uv.fst) * Zu * Rv, Zu * Wv, ?_, ?_⟩
        · rw [hZu_eq, hRWv]
          calc K ^ (step - c_sub * uv.fst) * Zu *
                (Gc * Rv + K ^ (r * step - c_sub * uv.snd) * Wv)
              = Gc * (K ^ (step - c_sub * uv.fst) * Zu * Rv) +
                  (K ^ (step - c_sub * uv.fst) * K ^ (r * step - c_sub * uv.snd)) * (Zu * Wv) := by
                ring
            _ = _ := by rw [← pow_add, hexp_sum]
        · calc (Zu * Wv).natDegree
              ≤ c_deg * uv.fst + c_deg * uv.snd := natDegree_mul_le_of_le hZu_deg hWv_deg
            _ = c_deg * b₂ := by rw [← mul_add, huv]

/-- Non-vanishing criterion for a double sum of polynomials when one active summand has a unique
nonzero coefficient at some index `k₀`. -/
theorem sum_prod_ne_zero_of_unique_coeff {E : Type*} [Semiring E] [DecidableEq E]
    {p E_step : ℕ}
    (A : Fin p → Fin E_step → E[X]) (termP : Fin p × Fin E_step → E[X])
    (hA_ne : ∃ e j, A e j ≠ 0)
    (hzero : ∀ e j, A e j = 0 → termP (e, j) = 0)
    (huniq : ∀ (nzSet : Finset (Fin p × Fin E_step)),
      nzSet = (univ.filter fun ej : Fin p × Fin E_step => A ej.fst ej.snd ≠ 0) →
      nzSet.Nonempty →
      ∃ u₀ ∈ nzSet, ∃ k₀ : ℕ,
        (termP u₀).coeff k₀ ≠ 0 ∧ ∀ u ∈ nzSet, u ≠ u₀ → (termP u).coeff k₀ = 0) :
    (∑ e : Fin p, ∑ j : Fin E_step, termP (e, j)) ≠ 0 := by
  rw [← Fintype.sum_prod_type]
  let nzSet : Finset (Fin p × Fin E_step) := univ.filter fun ej => A ej.fst ej.snd ≠ 0
  obtain ⟨e₀, j₀, hA₀⟩ := hA_ne
  have hnz_ne : nzSet.Nonempty := ⟨(e₀, j₀), mem_filter.mpr ⟨mem_univ _, hA₀⟩⟩
  have hsum_nz : (∑ ej : Fin p × Fin E_step, termP ej) = ∑ ej ∈ nzSet, termP ej := by
    rw [← sum_subset (subset_univ nzSet)]
    intro ej _ hej
    have hA0 : A ej.fst ej.snd = 0 := by
      by_contra hne
      exact hej (mem_filter.mpr ⟨mem_univ ej, hne⟩)
    exact hzero ej.fst ej.snd hA0
  rw [hsum_nz]
  obtain ⟨u₀, hu₀_mem, k₀, hc_ne, hc_other⟩ := huniq nzSet rfl hnz_ne
  intro hsum0
  have hc := congrArg (fun P : E[X] => P.coeff k₀) hsum0
  rw [coeff_zero, finsetSum_coeff, sum_eq_single u₀] at hc
  · exact hc_ne hc
  · intro u hu hne
    exact hc_other u hu hne
  · intro hnot
    exact absurd hu₀_mem hnot

/-- Degree bound on a Stepanov `|E|`-expanded auxiliary polynomial from degree bounds on `A` and
the basis polynomials. -/
theorem natDegree_stepanov_aux_poly_le {E : Type*} [CommSemiring E] [Fintype E]
    {p E_step L D_bas : ℕ} (A basisPoly : Fin p → Fin E_step → E[X])
    (hA_deg : ∀ e j, (A e j).natDegree < L)
    (hbas_deg : ∀ e j, (basisPoly e j).natDegree ≤ D_bas) :
    (∑ e : Fin p, ∑ j : Fin E_step,
        expand E (Fintype.card E) (A e j) * basisPoly e j).natDegree ≤
      (L - 1) * Fintype.card E + D_bas := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun e _ =>
    Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  have h1 : (expand E (Fintype.card E) (A e j)).natDegree ≤ (L - 1) * Fintype.card E := by
    rw [natDegree_expand]
    exact Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hA_deg e j))
  exact natDegree_mul_le_of_le h1 (hbas_deg e j)

/-! ### Coarse Stepanov bound for polynomial additive trace sums -/

/-- Coarse Stepanov polynomial-method bound: for any finite `ZMod p`-field `E` with
`16 * p ^ 2 * d ^ 2 ≤ Nat.sqrt |E|` and any `f : E[X]` with `1 ≤ d` and `¬ p ∣ d`,
`‖∑ x : E, traceAddChar p E (f.eval x)‖ ≤ 18 * p * d ^ 2 * √|E|`. -/
theorem stepanov_poly_trace_sum_le {p : ℕ} [Fact p.Prime]
    (E : Type*) [Field E] [Fintype E] [Algebra (ZMod p) E]
    (f : E[X]) (hd_pos : 1 ≤ f.natDegree) (hd_cop : ¬ p ∣ f.natDegree)
    (hlarge : 16 * p ^ 2 * f.natDegree ^ 2 ≤ Nat.sqrt (Fintype.card E)) :
    ‖∑ x : E, traceAddChar p E (f.eval x)‖ ≤
      18 * (p : ℝ) * (f.natDegree : ℝ) ^ 2 * Real.sqrt (Fintype.card E) := by
  classical
  -- Phase 1: choose Stepanov parameters `(L, M)` for `Q = |E| = p * E_step`.
  have hp_prime : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp_prime.two_le
  have : CharP E p := (Algebra.charP_iff (ZMod p) E p).mp (ZMod.charP p)
  set d := f.natDegree
  set Q := Fintype.card E
  set n := Module.finrank (ZMod p) E
  have hd2_pos : 1 ≤ d ^ 2 := one_le_pow₀ hd_pos
  have hp_lt_2p2d2 : p < 2 * p ^ 2 * d ^ 2 := by
    have hgt1 : 1 < 2 * p * d ^ 2 :=
      (by decide : 1 < 2 * 2 * 1).trans_le (Nat.mul_le_mul (Nat.mul_le_mul_left 2 hp2) hd2_pos)
    calc p = p * 1 := (mul_one p).symm
      _ < p * (2 * p * d ^ 2) := Nat.mul_lt_mul_of_pos_left hgt1 hp_prime.pos
      _ = 2 * p ^ 2 * d ^ 2 := by ring
  have hp_lt_sqrt : p < Nat.sqrt Q :=
    hp_lt_2p2d2.trans_le
      ((calc 2 * p ^ 2 * d ^ 2 = 2 * (p ^ 2 * d ^ 2) := by ring
        _ ≤ 16 * (p ^ 2 * d ^ 2) := Nat.mul_le_mul_right _ (by decide)
        _ = 16 * p ^ 2 * d ^ 2 := by ring).trans hlarge)
  obtain ⟨hn_ge2, hpE⟩ := finrank_ge_two_of_p_lt_sqrt p E hp_lt_sqrt
  set E_step := p ^ (n - 1)
  have hE_pos : 0 < E_step := pow_pos hp_prime.pos _
  have hlarge_p : 4 * (2 * d ^ 2) * p ^ 2 ≤ Nat.sqrt Q :=
    (calc 4 * (2 * d ^ 2) * p ^ 2 = 8 * (p ^ 2 * d ^ 2) := by ring
      _ ≤ 16 * (p ^ 2 * d ^ 2) := Nat.mul_le_mul_right _ (by decide)
      _ = 16 * p ^ 2 * d ^ 2 := by ring).trans hlarge
  have hcoef_p : p + d * p ^ 2 < 4 * (2 * d ^ 2) * p ^ 2 := by
    have h2 : d * p ^ 2 ≤ 6 * d ^ 2 * p ^ 2 :=
      calc d * p ^ 2 ≤ d ^ 2 * p ^ 2 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) d)
        _ ≤ 6 * (d ^ 2 * p ^ 2) := Nat.le_mul_of_pos_left _ (by decide)
        _ = 6 * d ^ 2 * p ^ 2 := by ring
    exact (Nat.add_lt_add_of_lt_of_le hp_lt_2p2d2 h2).trans_eq (by ring)
  obtain ⟨L, M, hL_pos, _, _, hM_lt_Q, hdim, hMN_bound⟩ :=
    exists_stepanov_params (k_deg := d) (c_drop := 2 * d ^ 2) (c_deg := d)
      hp2 hpE hlarge_p hcoef_p
  obtain ⟨x₀, hx₀⟩ := exists_trace_ne_zero p E
  -- Phase 2: bound each trace fiber `#{x : E | Tr(f(x)) = c}` via the auxiliary polynomial `P_tot`.
  have hfiber_bound : ∀ c : ZMod p,
      ((#{x : E | Algebra.trace (ZMod p) E (f.eval x) = c} : ℕ) : ℝ) ≤
        (Q : ℝ) / (p : ℝ) + 18 * (d : ℝ) ^ 2 * Real.sqrt Q := by
    intro c
    let γ_c : E := (c * (Algebra.trace (ZMod p) E x₀)⁻¹) • x₀
    have htr_γ : Algebra.trace (ZMod p) E γ_c = c := by
      simp only [γ_c, LinearMap.map_smul, smul_eq_mul, inv_mul_cancel_right₀ hx₀]
    let fc : E[X] := f - C γ_c
    have hfc_deg : fc.natDegree = d := by
      dsimp only [fc]
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt]
      rw [natDegree_neg, natDegree_C γ_c]
      exact hd_pos
    have hfc_ne : fc ≠ 0 := fun h0 => by
      rw [h0, natDegree_zero] at hfc_deg
      omega
    let Gc : E[X] := ∑ i ∈ range n, fc ^ (p ^ i)
    have hGc_deg : Gc.natDegree = E_step * d := by
      dsimp only [Gc]
      rw [← add_sum_erase (range n) _ (mem_range.mpr (by omega : n - 1 < n)), add_comm]
      have htop_deg : (fc ^ (p ^ (n - 1))).natDegree = E_step * d := by
        rw [natDegree_pow' (by simp [leadingCoeff_eq_zero.not.mpr hfc_ne]), hfc_deg]
      have hrest_lt : (∑ i ∈ (range n).erase (n - 1), fc ^ (p ^ i)).natDegree < E_step * d := by
        have hle : (∑ i ∈ (range n).erase (n - 1), fc ^ (p ^ i)).natDegree ≤
            p ^ (n - 2) * d := by
          refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
          have hi_lt : i < n - 1 := by
            have h1 := (mem_erase.mp hi).1
            have h2 := mem_range.mp (mem_erase.mp hi).2
            omega
          exact natDegree_pow_le.trans
            (hfc_deg ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp_prime.pos (by omega)))
        exact hle.trans_lt
          (Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) (by omega)) hd_pos)
      rw [natDegree_add_eq_right_of_natDegree_lt (htop_deg ▸ hrest_lt), htop_deg]
    have hGc_ne : Gc ≠ 0 := fun h0 => by
      rw [h0, natDegree_zero] at hGc_deg
      have : 0 < E_step * d := Nat.mul_pos hE_pos hd_pos
      omega
    have hGc_zero : ∀ x : E, Algebra.trace (ZMod p) E (f.eval x) = c → Gc.eval x = 0 := by
      intro x hxc
      have htr0 : Algebra.trace (ZMod p) E (fc.eval x) = 0 := by
        dsimp only [fc]
        rw [eval_sub, eval_C, map_sub, hxc, htr_γ, sub_self]
      have hpow_sum := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) E (fc.eval x)
      rw [htr0, map_zero, Nat.card_zmod] at hpow_sum
      dsimp only [Gc]
      rw [← coe_evalRingHom, map_sum (evalRingHom x)]
      simpa only [coe_evalRingHom, eval_pow] using hpow_sum.symm
    have hpow_hd := hasseDeriv_pow_decomp Gc (1 : E[X]) (M := M) (step := 0) (c_sub := 0)
      (c_deg := d) (by simp) fun b hb1 _ => by
      refine ⟨hasseDeriv b Gc, by simp, ?_⟩
      dsimp only [Gc]
      rw [map_sum]
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      rw [hasseDeriv_pow_char_pow]
      split_ifs with hdiv
      · obtain ⟨s, hs_eq⟩ := hdiv
        have hs_pos : 1 ≤ s := by
          rcases s with _ | s
          · omega
          · exact Nat.succ_pos s
        have hpi_le_b : p ^ i ≤ b := hs_eq ▸ Nat.le_mul_of_pos_right _ hs_pos
        have hdeg_s : (hasseDeriv (b / p ^ i) fc).natDegree ≤ d :=
          (natDegree_hasseDeriv_le fc _).trans (hfc_deg ▸ Nat.sub_le _ _)
        exact natDegree_pow_le.trans ((Nat.mul_le_mul_left _ hdeg_s).trans
          ((Nat.mul_le_mul_right d hpi_le_b).trans_eq (Nat.mul_comm b d)))
      · simp
    have hbasis_hd : ∀ (m : Fin M) (e : Fin p) (j : Fin E_step),
        ∃ R W : E[X],
          hasseDeriv m.val (X ^ j.val * Gc ^ e.val) = Gc * R + (1 : E[X]) ^ (0 : ℕ) * W ∧
          W.natDegree < E_step + d * M := by
      intro m e j
      rw [hasseDeriv_mul]
      obtain ⟨R, W, hRW, hW_le⟩ := exists_sum_poly_decomp_le (antidiagonal m.val)
        (fun uv => hasseDeriv uv.fst ((X : E[X]) ^ j.val) * hasseDeriv uv.snd (Gc ^ e.val))
        Gc ((1 : E[X]) ^ (0 : ℕ)) (E_step + d * M - 1) fun uv huv => by
        rw [mem_antidiagonal] at huv
        have hm_lt : m.val < M := m.isLt
        obtain ⟨Rv, Wv, hRWv, hdegW⟩ := hpow_hd e.val (b₂ := uv.snd) (by omega)
        simp only [mul_zero, Nat.zero_sub, pow_zero, one_mul] at hRWv
        refine ⟨hasseDeriv uv.fst (X ^ j.val) * Rv, hasseDeriv uv.fst (X ^ j.val) * Wv, ?_, ?_⟩
        · rw [pow_zero, one_mul, hRWv]
          ring
        · have hdegX : (hasseDeriv uv.fst ((X : E[X]) ^ j.val)).natDegree ≤ j.val :=
            (natDegree_hasseDeriv_le _ _).trans (by
              rw [natDegree_X_pow]
              exact Nat.sub_le _ _)
          have hj_lt : j.val < E_step := j.isLt
          have huv2_le : d * uv.snd ≤ d * M := Nat.mul_le_mul_left d (by omega)
          exact (natDegree_mul_le_of_le hdegX hdegW).trans (by omega)
      have hj_lt : j.val < E_step := j.isLt
      exact ⟨R, W, hRW, hW_le.trans_lt (by omega)⟩
    obtain ⟨A, hA_ne, hA_deg, hP_van⟩ :=
      exists_stepanov_aux_poly hM_lt_Q hdim Gc 1 (fun _ => 0)
        (fun e j => X ^ j.val * Gc ^ e.val) hbasis_hd
    let termP (ej : Fin p × Fin E_step) : E[X] :=
      expand E Q (A ej.fst ej.snd) * (X ^ ej.snd.val * Gc ^ ej.fst.val)
    let P_tot : E[X] := ∑ e : Fin p, ∑ j : Fin E_step, termP (e, j)
    -- Non-vanishing of `P_tot`: distinct `(e, j)` have distinct `natDegree`s mod `Q` (`p ∤ d`).
    have hP_ne : P_tot ≠ 0 := by
      refine sum_prod_ne_zero_of_unique_coeff A termP hA_ne
        (fun e j hA0 => by simp [termP, hA0]) fun nzSet hnz_def hnz_ne => ?_
      have hterm_ne_deg : ∀ ej ∈ nzSet,
          termP ej ≠ 0 ∧
          (termP ej).natDegree =
            (A ej.fst ej.snd).natDegree * Q + ej.snd.val + ej.fst.val * (E_step * d) := by
        intro ej hej
        have hAej : A ej.fst ej.snd ≠ 0 := by
          rw [hnz_def, mem_filter] at hej
          exact hej.2
        have hexp_ne : expand E Q (A ej.fst ej.snd) ≠ 0 :=
          (expand_ne_zero Fintype.card_pos).mpr hAej
        have hX_ne : (X : E[X]) ^ ej.snd.val ≠ 0 := pow_ne_zero _ X_ne_zero
        have hG_pow_ne : Gc ^ ej.fst.val ≠ 0 := pow_ne_zero _ hGc_ne
        have hbas_ne : (X : E[X]) ^ ej.snd.val * Gc ^ ej.fst.val ≠ 0 := mul_ne_zero hX_ne hG_pow_ne
        refine ⟨mul_ne_zero hexp_ne hbas_ne, ?_⟩
        rw [natDegree_mul hexp_ne hbas_ne, natDegree_expand, natDegree_mul hX_ne hG_pow_ne,
          natDegree_X_pow, natDegree_pow' (by simp [leadingCoeff_eq_zero.not.mpr hGc_ne]), hGc_deg,
          add_assoc]
      have hdeg_inj : ∀ u₁ ∈ nzSet, ∀ u₂ ∈ nzSet,
          (termP u₁).natDegree = (termP u₂).natDegree → u₁ = u₂ := by
        intro u₁ hu₁ u₂ hu₂ hdeq
        have hmod : ∀ u : Fin p × Fin E_step,
            ((A u.fst u.snd).natDegree * Q + u.snd.val + u.fst.val * (E_step * d)) % Q =
              ((u.fst.val * d) % p) * E_step + u.snd.val := by
          intro u
          have hmul : u.fst.val * (E_step * d) =
              (p * ((u.fst.val * d) / p) + (u.fst.val * d) % p) * E_step := by
            rw [Nat.div_add_mod]
            ring
          have hpE' : p * E_step = Q := hpE
          have hrew : (A u.fst u.snd).natDegree * Q + u.snd.val + u.fst.val * (E_step * d) =
              (((u.fst.val * d) % p) * E_step + u.snd.val) +
                Q * ((A u.fst u.snd).natDegree + (u.fst.val * d) / p) := by
            rw [hmul, ← hpE']
            ring
          have hlt_Q : ((u.fst.val * d) % p) * E_step + u.snd.val < Q := by
            rw [← hpE', Nat.mul_comm _ E_step]
            exact Nat.mul_add_lt_mul_of_lt_of_lt (Nat.mod_lt _ hp_prime.pos) u.snd.isLt
          rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_Q]
        have hm_eq : ((u₁.fst.val * d) % p) * E_step + u₁.snd.val =
            ((u₂.fst.val * d) % p) * E_step + u₂.snd.val := by
          rw [← hmod u₁, ← (hterm_ne_deg u₁ hu₁).2, hdeq, (hterm_ne_deg u₂ hu₂).2, hmod u₂]
        have hj_eq : u₁.snd.val = u₂.snd.val := by
          have h1 := congrArg (· % E_step) hm_eq
          rwa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u₁.snd.isLt,
            Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u₂.snd.isLt] at h1
        have hdiv_eq : (u₁.fst.val * d) % p = (u₂.fst.val * d) % p :=
          Nat.eq_of_mul_eq_mul_right hE_pos (by omega)
        have he_eq : u₁.fst.val = u₂.fst.val := by
          have : NeZero p := ⟨hp_prime.ne_zero⟩
          have hd_zmod_ne : (d : ZMod p) ≠ 0 := fun h0 =>
            hd_cop ((ZMod.natCast_eq_zero_iff d p).mp h0)
          have hcast_eq : ((u₁.fst.val * d : ℕ) : ZMod p) = ((u₂.fst.val * d : ℕ) : ZMod p) := by
            rw [← ZMod.natCast_mod, hdiv_eq, ZMod.natCast_mod]
          push_cast at hcast_eq
          have he_zmod : (u₁.fst.val : ZMod p) = (u₂.fst.val : ZMod p) :=
            mul_right_cancel₀ hd_zmod_ne hcast_eq
          rw [← ZMod.val_natCast_of_lt u₁.fst.isLt, ← ZMod.val_natCast_of_lt u₂.fst.isLt, he_zmod]
        exact Prod.ext (Fin.ext he_eq) (Fin.ext hj_eq)
      obtain ⟨u_max, hu_max_mem, hu_max_ge⟩ :=
        exists_max_image nzSet (fun u => (termP u).natDegree) hnz_ne
      refine ⟨u_max, hu_max_mem, (termP u_max).natDegree,
        leadingCoeff_ne_zero.mpr (hterm_ne_deg u_max hu_max_mem).1, fun u hu hne_u => ?_⟩
      exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (hu_max_ge u hu) fun heq =>
        hne_u (hdeg_inj u hu u_max hu_max_mem heq))
    -- Degree bound on `P_tot` and conclusion on the fiber cardinality.
    have hbas_deg : ∀ (e : Fin p) (j : Fin E_step),
        (X ^ j.val * Gc ^ e.val).natDegree ≤ Q + d * Q := fun e j => by
      have hx : ((X : E[X]) ^ j.val).natDegree ≤ Q := by
        rw [natDegree_X_pow]
        exact (j.isLt.le.trans (Nat.le_mul_of_pos_left E_step hp_prime.pos)).trans_eq hpE
      have hg : (Gc ^ e.val).natDegree ≤ d * Q := by
        refine natDegree_pow_le.trans ?_
        rw [hGc_deg]
        calc e.val * (E_step * d) = d * (e.val * E_step) := by ring
          _ ≤ d * (p * E_step) := Nat.mul_le_mul_left d (Nat.mul_le_mul_right E_step e.isLt.le)
          _ = d * Q := by rw [hpE]
      exact natDegree_mul_le_of_le hx hg
    have hP_deg_le : P_tot.natDegree ≤ L * Q + d * Q := by
      have h1 : P_tot.natDegree ≤ (L - 1) * Q + (Q + d * Q) :=
        natDegree_stepanov_aux_poly_le A (fun e j => X ^ j.val * Gc ^ e.val) hA_deg hbas_deg
      have hL1 : (L - 1) * Q + Q = L * Q := by
        rw [← add_one_mul, Nat.sub_add_cancel hL_pos]
      omega
    let Sc : Finset E := {x : E | Algebra.trace (ZMod p) E (f.eval x) = c}
    have hM_card : M * #Sc ≤ L * Q + d * Q :=
      (mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero hP_ne fun x hx b hb =>
        hP_van x (hGc_zero x (mem_filter.mp hx).2) b hb).trans hP_deg_le
    have hbound := hMN_bound #Sc hM_card
    have hcoef_le : (6 : ℝ) * ((2 * d ^ 2 + d : ℕ) : ℝ) ≤ 18 * (d : ℝ) ^ 2 := by
      have hd_le : d ≤ d ^ 2 := Nat.le_self_pow (by decide) d
      exact_mod_cast (by omega : 6 * (2 * d ^ 2 + d) ≤ 18 * d ^ 2)
    exact hbound.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoef_le (Real.sqrt_nonneg Q)))
  -- Phase 3: assemble the fiber bounds via `norm_sum_stdAddChar_fiber_le`.
  have hnorm := norm_sum_stdAddChar_fiber_le
    (fun x : E => Algebra.trace (ZMod p) E (f.eval x)) hfiber_bound
  have heq_sum : (∑ x : E, traceAddChar p E (f.eval x)) =
      ∑ x : E, ZMod.stdAddChar (Algebra.trace (ZMod p) E (f.eval x)) := rfl
  rw [heq_sum]
  exact hnorm.trans_eq (by ring)

end Cslib.NumberTheory
