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

/-- Converts a uniform upper bound on every fiber `{x | trFn x = c}` into an `O(p * C_err)` bound
on the additive character sum `∑ x, ZMod.stdAddChar (trFn x)`. -/
theorem norm_sum_stdAddChar_fiber_le {p : ℕ} [Fact p.Prime] {α : Type*} [Fintype α]
    (trFn : α → ZMod p) {C_err : ℝ}
    (hfiber : ∀ c : ZMod p,
      ((#{x : α | trFn x = c} : ℕ) : ℝ) ≤ (Fintype.card α : ℝ) / (p : ℝ) + C_err) :
    ‖∑ x : α, ZMod.stdAddChar (trFn x)‖ ≤ (p : ℝ) * C_err := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let B : ℝ := (Fintype.card α : ℝ) / (p : ℝ) + C_err
  have hzero : ∑ c : ZMod p, ZMod.stdAddChar c = 0 := by
    have hne := (ZMod.isPrimitive_stdAddChar p) (one_ne_zero : (1 : ZMod p) ≠ 0)
    rw [AddChar.mulShift_one] at hne
    exact AddChar.sum_eq_zero_of_ne_one hne
  have hpart : (∑ x : α, ZMod.stdAddChar (trFn x)) =
      -∑ c : ZMod p, ((B - (#{x : α | trFn x = c} : ℕ) : ℝ) : ℂ) * ZMod.stdAddChar c := by
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ) (g := trFn)
      (fun _ _ => mem_univ _)]
    simp_rw [Complex.ofReal_sub, sub_mul]
    rw [sum_sub_distrib, ← mul_sum, hzero, mul_zero, zero_sub, neg_neg]
    refine sum_congr rfl fun c _ => ?_
    rw [sum_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], sum_const, nsmul_eq_mul,
      Complex.ofReal_natCast]
  have hcard : (∑ c : ZMod p, ((#{x : α | trFn x = c} : ℕ) : ℝ)) = Fintype.card α := by
    rw [← Nat.cast_sum]
    simpa only [card_univ] using congrArg (Nat.cast (R := ℝ))
      (card_eq_sum_card_fiberwise (s := univ) (t := univ) (f := trFn) (fun _ _ => mem_univ _)).symm
  rw [hpart, norm_neg]
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  have hterm : ∀ c ∈ (univ : Finset (ZMod p)),
      ‖((B - (#{x : α | trFn x = c} : ℕ) : ℝ) : ℂ) * ZMod.stdAddChar c‖ =
        B - (#{x : α | trFn x = c} : ℕ) := fun c _ => by
    rw [norm_mul, addChar_norm_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr (hfiber c))]
  rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, card_univ, ZMod.card, nsmul_eq_mul, hcard]
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  dsimp only [B]
  field_simp [hp_ne]
  ring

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
  have hL : 0 < L := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hdim
  choose R_fn W_fn hRW using hderiv
  let Idx := Fin p × Fin E_step × Fin L
  have hcard_idx : Fintype.card Idx = p * E_step * L := by
    simp only [Idx, Fintype.card_prod, Fintype.card_fin, mul_assoc]
  obtain ⟨v, hv_ne, hv_ker⟩ := exists_ne_zero_ker_poly (D := L + B₀) (hcard_idx ▸ hdim)
    (fun m (idx : Idx) => X ^ idx.2.2.val * W_fn m idx.1 idx.2.1) fun m idx =>
      (natDegree_mul_le_of_le (natDegree_X_pow_le _) (Nat.le_sub_one_of_lt
        (hRW m idx.1 idx.2.1).2)).trans_lt (by
          have := (hRW m idx.1 idx.2.1).2
          have := idx.2.2.isLt
          omega)
  let A (e : Fin p) (j : Fin E_step) : E[X] := ∑ k : Fin L, C (v (e, j, k)) * X ^ k.val
  have hA_ne : ∃ e j, A e j ≠ 0 := by
    obtain ⟨⟨e₀, j₀, k₀⟩, hne0⟩ := hv_ne
    refine ⟨e₀, j₀, fun h0 => hne0 ?_⟩
    have hc := congrArg (fun P : E[X] => P.coeff k₀.val) h0
    rw [coeff_zero, finsetSum_coeff, sum_eq_single_of_mem k₀ (mem_univ k₀)] at hc
    · simpa only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one] using hc
    · intro k _ hk
      simp only [coeff_C_mul, coeff_X_pow, show k₀.val ≠ k.val from fun h => hk (Fin.ext h.symm),
        ↓reduceIte, mul_zero]
  have hW_zero : ∀ m : Fin M, (∑ e : Fin p, ∑ j : Fin E_step, A e j * W_fn m e j) = 0 := fun m => by
    rw [← hv_ker m, Fintype.sum_prod_type]
    refine sum_congr rfl fun e _ => ?_
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun j _ => by simp only [A, sum_mul, mul_assoc]
  refine ⟨A, hA_ne, fun e j => natDegree_sum_lt univ _ hL fun k _ =>
    (natDegree_C_mul_X_pow_le _ _).trans_lt k.isLt, fun x hxG b hbM => ?_⟩
  let m : Fin M := ⟨b, hbM⟩
  have hhd_mul : ∀ (e : Fin p) (j : Fin E_step),
      hasseDeriv b (expand E (Fintype.card E) (A e j) * basisPoly e j) =
        expand E (Fintype.card E) (A e j) * hasseDeriv b (basisPoly e j) := fun e j => by
    have : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E (ringChar E)⟩
    have : CharP E (ringChar E) := ringChar.charP E
    obtain ⟨n_c, _, hn_c⟩ := FiniteField.card E (ringChar E)
    rw [hasseDeriv_mul, sum_eq_single_of_mem (0, b) (mem_antidiagonal.mpr (Nat.zero_add b))]
    · simp only [hasseDeriv_zero, LinearMap.id_apply]
    · intro uv huv hne
      rw [mem_antidiagonal] at huv
      have huv1 : 1 ≤ uv.1 := Nat.pos_of_ne_zero fun h0 => hne (Prod.ext h0 (by omega))
      rw [hn_c, hasseDeriv_expand_char_pow,
        ite_eq_right (hn_c ▸ Nat.not_dvd_of_pos_of_lt huv1 (by omega)), zero_mul]
  have hRW_b : ∀ (e : Fin p) (j : Fin E_step),
      hasseDeriv b (basisPoly e j) = G * R_fn m e j + K_pole ^ pow_pole m * W_fn m e j :=
    fun e j => (hRW m e j).1
  simp only [map_sum, hhd_mul, hRW_b, eval_finsetSum, eval_mul, expand_eval, FiniteField.pow_card,
    eval_add, hxG, zero_mul, zero_add, eval_pow]
  have hpull : (∑ e : Fin p, ∑ j : Fin E_step,
      (A e j).eval x * (K_pole.eval x ^ pow_pole m * (W_fn m e j).eval x)) =
      K_pole.eval x ^ pow_pole m * (∑ e : Fin p, ∑ j : Fin E_step, A e j * W_fn m e j).eval x := by
    simp only [eval_finsetSum, eval_mul, mul_sum]
    exact sum_congr rfl fun e _ => sum_congr rfl fun j _ => by ring
  rw [hpull, hW_zero m, eval_zero, mul_zero]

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
  have hc_drop : 1 ≤ c_drop := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hcoef
  let L : ℕ := Nat.sqrt Q / (2 * p)
  have hL_ge : 2 * c_drop * p ≤ L := by
    simpa only [Nat.mul_div_cancel _ (by omega : 0 < 2 * p)] using
      Nat.div_le_div_right (c := 2 * p) (by nlinarith only [hlarge] : 2 * c_drop * p * (2 * p) ≤ _)
  have h2pL_le : 2 * p * L ≤ Nat.sqrt Q := Nat.mul_div_le (Nat.sqrt Q) (2 * p)
  have h2pL_gt : Nat.sqrt Q < 2 * p * (L + 1) := Nat.lt_mul_div_succ (Nat.sqrt Q) (by omega)
  have h4pL2_le_E : 4 * p * L ^ 2 ≤ E_step := Nat.le_of_mul_le_mul_left
    (by nlinarith only [(Nat.mul_le_mul h2pL_le h2pL_le).trans (Nat.sqrt_le Q), hpE]) (by omega)
  have hL2 : 2 ≤ L := by nlinarith only [hc_drop, hp2, hL_ge]
  have h2cp_le_pL : 2 * (c_drop * p) ≤ p * L := by nlinarith only [hL_ge, hp2]
  let M : ℕ := p * L - c_drop * p
  have hM_add : M + c_drop * p = p * L := Nat.sub_add_cancel (by omega)
  have hM_pos : 1 ≤ M := by nlinarith only [hc_drop, hp2, h2cp_le_pL, hM_add]
  have h2M_le_E : 2 * M ≤ E_step :=
    by nlinarith only [hM_add, h2cp_le_pL, h4pL2_le_E, Nat.le_self_pow two_ne_zero L, hp2]
  have hdim : M * (L + (E_step + k_deg * M)) < p * E_step * L := by
    have hML := (add_le_add (Nat.mul_le_mul_right L (by omega : M ≤ p * L))
      (Nat.mul_le_mul_left k_deg (Nat.pow_le_pow_left (by omega : M ≤ p * L) 2))).trans_eq
      (show p * L * L + k_deg * (p * L) ^ 2 = (p + k_deg * p ^ 2) * L ^ 2 by ring)
    have h4E : 4 * c_drop * p ^ 2 * L ^ 2 ≤ c_drop * p * E_step := by
      simpa only [sq, mul_assoc, mul_left_comm] using Nat.mul_le_mul_left (c_drop * p) h4pL2_le_E
    have := (hML.trans_lt (Nat.mul_lt_mul_of_pos_right hcoef (by positivity))).trans_le h4E
    nlinarith only [this, hM_add, h2M_le_E]
  refine ⟨L, M, by omega, hM_pos, h2M_le_E, lt_of_lt_of_le (by omega)
    (hpE ▸ Nat.le_mul_of_pos_left _ (by omega)), hdim, fun N hMN => ?_⟩
  have h6M : Nat.sqrt Q + 1 ≤ 6 * M := by nlinarith only [h2pL_gt, hc_drop, hp2, h2cp_le_pL, hM_add]
  have hsqrt_le : Real.sqrt Q ≤ 6 * (M : ℝ) := (Real.sqrt_le_left (by positivity)).mpr
    (by exact_mod_cast (Nat.lt_succ_sqrt Q).le.trans (by nlinarith only [h6M]))
  have hQ_le := (Real.mul_self_sqrt (Nat.cast_nonneg Q)).symm.trans_le
    (mul_le_mul_of_nonneg_right hsqrt_le (Real.sqrt_nonneg Q))
  have hpMN : (p : ℝ) * ((M : ℝ) * N) ≤ M * Q + ((c_drop + c_deg : ℕ) : ℝ) * p * Q :=
    mod_cast (Nat.mul_le_mul_left p hMN).trans_eq (by linear_combination Q * hM_add.symm)
  have hp_r : (0 : ℝ) < p := by positivity
  have hdiv : (p : ℝ) * ((M : ℝ) * ((Q : ℝ) / (p : ℝ))) = (M : ℝ) * (Q : ℝ) := by
    field_simp [hp_r.ne']
  have hscaled := mul_le_mul_of_nonneg_left hQ_le
    (by positivity : (0 : ℝ) ≤ ((c_drop + c_deg : ℕ) : ℝ) * p)
  exact le_of_mul_le_mul_left (a := (p : ℝ) * M) (by linarith only [hpMN, hdiv, hscaled])
    (by positivity)

/-- If `p < Nat.sqrt |E|`, then `finrank (ZMod p) E ≥ 2` and `p * p ^ (finrank - 1) = |E|`. -/
theorem finrank_ge_two_of_p_lt_sqrt (p : ℕ) [Fact p.Prime] (E : Type*) [Field E]
    [Fintype E] [Algebra (ZMod p) E] (hlt : p < Nat.sqrt (Fintype.card E)) :
    2 ≤ Module.finrank (ZMod p) E ∧ p * p ^ (Module.finrank (ZMod p) E - 1) = Fintype.card E := by
  obtain ⟨hcard, hn1⟩ := card_eq_pow_finrank_and_pos p E
  refine ⟨?_, by rw [hcard, ← pow_succ', Nat.sub_add_cancel hn1]⟩
  by_contra! hlt2
  have h1 : Module.finrank (ZMod p) E = 1 := by omega
  have := (Nat.sqrt_le_self (Fintype.card E)).trans_eq (by rw [hcard, h1, pow_one])
  omega

/-- Finite sums preserve `HasPolyDecomp G K B`. -/
theorem exists_sum_poly_decomp_le {E ι : Type*} [Field E] (s : Finset ι)
    (f : ι → E[X]) (G K : E[X]) (B : ℕ)
    (h : ∀ i ∈ s, HasPolyDecomp G K B (f i)) :
    HasPolyDecomp G K B (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 0, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨R₁, W₁, h1, hd1⟩ := h a (mem_insert_self a s)
    obtain ⟨R₂, W₂, h2, hd2⟩ := ih fun i hi => h i (mem_insert_of_mem hi)
    refine ⟨R₁ + R₂, W₁ + W₂, ?_, (natDegree_add_le W₁ W₂).trans (max_le hd1 hd2)⟩
    rw [sum_insert ha, h1, h2]
    ring

/-- Propagates a Hasse-derivative decomposition of `Gc` to every power `Gc ^ r`. -/
theorem hasseDeriv_pow_decomp {E : Type*} [Field E] (Gc K : E[X])
    {M step c_sub c_deg : ℕ} (hsub_le : c_sub * M ≤ step)
    (hGc : ∀ b, 1 ≤ b → b < M →
      ∃ Z : E[X], hasseDeriv b Gc = K ^ (step - c_sub * b) * Z ∧ Z.natDegree ≤ c_deg * b) :
    ∀ (r : ℕ) {b₂ : ℕ}, b₂ < M →
      HasPolyDecomp Gc (K ^ (r * step - c_sub * b₂)) (c_deg * b₂) (hasseDeriv b₂ (Gc ^ r))
  | 0, b₂, _ => by
    rcases Nat.eq_zero_or_pos b₂ with rfl | hb
    · exact ⟨0, 1, by simp only [pow_zero, hasseDeriv_zero, LinearMap.id_apply, mul_zero,
        Nat.zero_mul, Nat.sub_zero, zero_add, one_mul],
        (natDegree_one (R := E)).trans_le (Nat.zero_le _)⟩
    · exact ⟨0, 0, by simp only [pow_zero, hasseDeriv_apply_one _ hb, mul_zero, add_zero],
        natDegree_zero (R := E) ▸ Nat.zero_le _⟩
  | r + 1, b₂, hb₂ => by
    rw [pow_succ', hasseDeriv_mul]
    refine exists_sum_poly_decomp_le (antidiagonal b₂) _ Gc (K ^ ((r + 1) * step - c_sub * b₂))
      (c_deg * b₂) fun uv huv => ?_
    rw [mem_antidiagonal] at huv
    rcases Nat.eq_zero_or_pos uv.1 with hu0 | hu_pos
    · exact ⟨hasseDeriv uv.2 (Gc ^ r), 0, by simp only [hu0, hasseDeriv_zero, LinearMap.id_apply,
        mul_zero, add_zero], natDegree_zero (R := E) ▸ Nat.zero_le _⟩
    · by_cases hrz : r = 0 ∧ 0 < uv.2
      · exact ⟨0, 0, by simp only [hrz.1, pow_zero, hasseDeriv_apply_one _ hrz.2, mul_zero,
          add_zero], natDegree_zero (R := E) ▸ Nat.zero_le _⟩
      · obtain ⟨Zu, hZu_eq, hZu_deg⟩ := hGc uv.1 hu_pos (by omega)
        obtain ⟨Rv, Wv, hRWv, hWv_deg⟩ :=
          hasseDeriv_pow_decomp Gc K hsub_le hGc r (b₂ := uv.2) (by omega)
        have h1u : c_sub * uv.1 ≤ step := (Nat.mul_le_mul_left _ (by omega)).trans hsub_le
        have h1v : c_sub * uv.2 ≤ r * step := by
          rcases Nat.eq_zero_or_pos uv.2 with hv0 | hv_pos
          · simp [hv0]
          · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero fun hr0 => hrz ⟨hr0, hv_pos⟩
            exact ((Nat.mul_le_mul_left _ (by omega)).trans hsub_le).trans
              (Nat.le_mul_of_pos_left _ hr1)
        have hexp : (step - c_sub * uv.1) + (r * step - c_sub * uv.2) =
            (r + 1) * step - c_sub * b₂ := by
          have : (r + 1) * step = step + r * step := by ring
          have : c_sub * b₂ = c_sub * uv.1 + c_sub * uv.2 := by rw [← huv, mul_add]
          omega
        refine ⟨K ^ (step - c_sub * uv.1) * Zu * Rv, Zu * Wv, ?_,
          (natDegree_mul_le_of_le hZu_deg hWv_deg).trans_eq (by rw [← mul_add, huv])⟩
        rw [hZu_eq, hRWv, ← hexp, pow_add]
        ring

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
  let nzSet := univ.filter fun ej : Fin p × Fin E_step => A ej.1 ej.2 ≠ 0
  obtain ⟨e₀, j₀, hA₀⟩ := hA_ne
  obtain ⟨u₀, hu₀, k₀, hc_ne, hc_other⟩ :=
    huniq nzSet rfl ⟨(e₀, j₀), mem_filter.mpr ⟨mem_univ _, hA₀⟩⟩
  rw [← sum_subset (subset_univ nzSet) fun ej _ hej =>
    hzero ej.1 ej.2 (by simpa [nzSet] using hej)]
  intro hsum0
  have hc := congrArg (fun P : E[X] => P.coeff k₀) hsum0
  rw [coeff_zero, finsetSum_coeff, sum_eq_single_of_mem u₀ hu₀] at hc
  · exact hc_ne hc
  · exact hc_other

/-- Degree bound on a Stepanov `|E|`-expanded auxiliary polynomial from degree bounds on `A` and
the basis polynomials. -/
theorem natDegree_stepanov_aux_poly_le {E : Type*} [CommSemiring E] [Fintype E]
    {p E_step L D_bas : ℕ} (A basisPoly : Fin p → Fin E_step → E[X])
    (hA_deg : ∀ e j, (A e j).natDegree < L)
    (hbas_deg : ∀ e j, (basisPoly e j).natDegree ≤ D_bas) :
    (∑ e : Fin p, ∑ j : Fin E_step,
        expand E (Fintype.card E) (A e j) * basisPoly e j).natDegree ≤
      (L - 1) * Fintype.card E + D_bas :=
  natDegree_sum_le_of_forall_le _ _ fun e _ =>
    natDegree_sum_le_of_forall_le _ _ fun j _ =>
      natDegree_mul_le_of_le
        ((natDegree_expand _ _).trans_le
          (Nat.mul_le_mul_right _ (Nat.le_sub_one_of_lt (hA_deg e j))))
        (hbas_deg e j)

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
  have hp : p.Prime := Fact.out
  have : CharP E p := (Algebra.charP_iff (ZMod p) E p).mp (ZMod.charP p)
  set d := f.natDegree
  obtain ⟨hn_ge2, hpE⟩ := finrank_ge_two_of_p_lt_sqrt p E <|
    by nlinarith only [hlarge, hp.two_le, one_le_pow₀ hd_pos (n := 2)]
  set Q := Fintype.card E
  set E_step := p ^ (Module.finrank (ZMod p) E - 1)
  have hE_pos : 0 < E_step := pow_pos hp.pos _
  obtain ⟨L, M, hL_pos, _, _, hM_lt_Q, hdim, hMN_bound⟩ := exists_stepanov_params (k_deg := d)
    (c_drop := 2 * d ^ 2) (c_deg := d) hp.two_le hpE (by nlinarith only [hlarge])
    (by nlinarith only [hp.two_le, hd_pos, Nat.le_self_pow two_ne_zero d])
  obtain ⟨x₀, hx₀⟩ := exists_trace_ne_zero p E
  refine (norm_sum_stdAddChar_fiber_le (fun x : E => Algebra.trace (ZMod p) E (f.eval x))
    (C_err := 18 * (d : ℝ) ^ 2 * Real.sqrt Q) fun c => ?_).trans_eq (by ring)
  let fc : E[X] := f - C ((c * (Algebra.trace (ZMod p) E x₀)⁻¹) • x₀)
  have hfc_deg : fc.natDegree = d := natDegree_sub_C
  let Gc : E[X] := ∑ i ∈ range (Module.finrank (ZMod p) E), fc ^ (p ^ i)
  have hGc_deg : Gc.natDegree = E_step * d := by
    rw [show Gc = (∑ i ∈ range (Module.finrank (ZMod p) E - 1), fc ^ p ^ i) + fc ^ E_step by
      simpa only [Gc, E_step, Nat.sub_add_cancel (by omega : 1 ≤ Module.finrank (ZMod p) E)] using
        sum_range_succ (fc ^ p ^ ·) (Module.finrank (ZMod p) E - 1),
      natDegree_add_eq_right_of_natDegree_lt (by
        simpa only [natDegree_pow, hfc_deg] using natDegree_sum_lt _ _ (Nat.mul_pos hE_pos hd_pos)
          fun i hi => (natDegree_pow _ _).trans_lt (hfc_deg.symm ▸ Nat.mul_lt_mul_of_pos_right
            (Nat.pow_lt_pow_right hp.one_lt (mem_range.mp hi)) hd_pos)), natDegree_pow, hfc_deg]
  have hGc_ne : Gc ≠ 0 := ne_zero_of_natDegree_gt (hGc_deg ▸ Nat.mul_pos hE_pos hd_pos)
  have hpow_hd := hasseDeriv_pow_decomp Gc (1 : E[X]) (M := M) (step := 0) (c_sub := 0)
    (c_deg := d) (by simp only [Nat.zero_mul, le_refl]) fun b hb1 _ => by
      refine ⟨hasseDeriv b Gc, by rw [Nat.zero_mul, Nat.zero_sub, pow_zero, one_mul], ?_⟩
      rw [map_sum]
      refine natDegree_sum_le_of_forall_le _ _ fun i _ => ?_
      rw [hasseDeriv_pow_char_pow]
      split_ifs with hdiv
      · obtain ⟨s, rfl⟩ := hdiv
        rw [Nat.mul_div_cancel_left s (pow_pos hp.pos i), natDegree_pow, ← mul_assoc,
          mul_comm d (p ^ i), mul_assoc]
        exact Nat.mul_le_mul_left (p ^ i) ((((natDegree_hasseDeriv_le fc s).trans
          (Nat.sub_le _ _)).trans_eq hfc_deg).trans (Nat.le_mul_of_pos_right d
            (Nat.pos_of_ne_zero fun h0 => Nat.not_succ_le_zero 0 (by rwa [h0, mul_zero] at hb1))))
      · exact natDegree_zero (R := E) ▸ Nat.zero_le _
  obtain ⟨A, hA_ne, hA_deg, hP_van⟩ := exists_stepanov_aux_poly hM_lt_Q hdim Gc 1 (fun _ => 0)
    (fun e j => X ^ j.val * Gc ^ e.val) fun m e j => by
      rw [hasseDeriv_mul]
      obtain ⟨R, W, hRW, hW_le⟩ := exists_sum_poly_decomp_le (antidiagonal m.val)
        (fun uv => hasseDeriv uv.1 (X ^ j.val) * hasseDeriv uv.2 (Gc ^ e.val)) Gc 1
        (j.val + d * m.val) fun uv huv => by
          have hv_le := Nat.le_of_add_left_le (mem_antidiagonal.mp huv).le
          obtain ⟨Rv, Wv, hRWv, hdW⟩ := hpow_hd e.val (b₂ := uv.2) (hv_le.trans_lt m.isLt)
          simp only [mul_zero, Nat.zero_sub, pow_zero, one_mul] at hRWv
          exact ⟨hasseDeriv uv.1 (X ^ j.val) * Rv, hasseDeriv uv.1 (X ^ j.val) * Wv,
            by rw [hRWv, mul_add, mul_left_comm, one_mul], natDegree_mul_le_of_le
              ((natDegree_hasseDeriv_le _ _).trans ((Nat.sub_le _ _).trans (natDegree_X_pow_le _)))
              (hdW.trans (Nat.mul_le_mul_left d hv_le))⟩
      exact ⟨R, W, by simpa only [pow_zero] using hRW,
        hW_le.trans_lt (Nat.add_lt_add_of_lt_of_le j.isLt (Nat.mul_le_mul_left d m.isLt.le))⟩
  let termP (ej : Fin p × Fin E_step) := expand E Q (A ej.1 ej.2) * (X ^ ej.2.val * Gc ^ ej.1.val)
  have hP_ne : (∑ e : Fin p, ∑ j : Fin E_step, termP (e, j)) ≠ 0 :=
    sum_prod_ne_zero_of_unique_coeff A termP hA_ne
      (fun e j hA0 => by simp only [termP, hA0, map_zero, zero_mul])
      fun nzSet hnz_def hnz_ne => by
        have hterm (u) (hu : u ∈ nzSet) : termP u ≠ 0 ∧ (termP u).natDegree =
            ((A u.1 u.2).natDegree * p + u.1.val * d) * E_step + u.2.val := by
          have h1 : expand E Q (A u.1 u.2) ≠ 0 := (expand_ne_zero Fintype.card_pos).mpr
            (by simpa only [hnz_def, mem_filter, mem_univ, true_and] using hu)
          have h2 := mul_ne_zero (pow_ne_zero u.2.val X_ne_zero) (pow_ne_zero u.1.val hGc_ne)
          refine ⟨mul_ne_zero h1 h2, by
            rw [natDegree_mul h1 h2, natDegree_expand, natDegree_mul (pow_ne_zero _ X_ne_zero)
              (pow_ne_zero _ hGc_ne), natDegree_X_pow, natDegree_pow, hGc_deg, ← hpE]
            ring⟩
        obtain ⟨u_max, hu_mem, hu_ge⟩ := exists_max_image nzSet (natDegree ∘ termP) hnz_ne
        refine ⟨u_max, hu_mem, (termP u_max).natDegree,
          leadingCoeff_ne_zero.mpr (hterm u_max hu_mem).1, fun u hu hne =>
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_ne (hu_ge u hu) fun hdeq => hne ?_)⟩
        rw [(hterm u hu).2, (hterm u_max hu_mem).2] at hdeq
        have hj : u.2.val = u_max.2.val := by
          simpa only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.2.isLt,
            Nat.mod_eq_of_lt u_max.2.isLt] using congrArg (· % E_step) hdeq
        have hmul_eq := Nat.eq_of_mul_eq_mul_right hE_pos (Nat.add_right_cancel (hj ▸ hdeq))
        have hc := mul_right_cancel₀ (mt (ZMod.natCast_eq_zero_iff d p).mp hd_cop)
          (by simpa only [Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero, mul_zero, zero_add] using
            congrArg (Nat.cast : ℕ → ZMod p) hmul_eq)
        exact Prod.ext (Fin.ext <| by
          simpa only [ZMod.val_natCast_of_lt u.1.isLt, ZMod.val_natCast_of_lt u_max.1.isLt] using
            congrArg ZMod.val hc) (Fin.ext hj)
  refine (hMN_bound _ ((mul_card_le_natDegree_of_hasseDeriv_eval_eq_zero hP_ne fun x hx => ?_).trans
    ((natDegree_stepanov_aux_poly_le A _ hA_deg (D_bas := Q + d * Q) fun e j =>
      natDegree_mul_le_of_le
        ((natDegree_X_pow_le _).trans (by nlinarith only [j.isLt, hp.pos, hpE]))
        ((natDegree_pow _ _).trans_le (by nlinarith only [hGc_deg, e.isLt, hd_pos, hpE]))).trans
      (by nlinarith only [Nat.sub_add_cancel hL_pos])))).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (show 6 * ((2 * d ^ 2 + d : ℕ) : ℝ) ≤
        18 * (d : ℝ) ^ 2 by exact_mod_cast (by nlinarith only [hd_pos] : _ ≤ 18 * d ^ 2))
        (by positivity)))
  have hpow := FiniteField.algebraMap_trace_eq_sum_pow (ZMod p) E (fc.eval x)
  rw [show Algebra.trace (ZMod p) E (fc.eval x) = 0 by
    simp only [fc, eval_sub, eval_C, map_sub, LinearMap.map_smul, smul_eq_mul,
      inv_mul_cancel_right₀ hx₀, (mem_filter.mp hx).2, sub_self], map_zero, Nat.card_zmod] at hpow
  exact hP_van x (by simpa only [Gc, eval_finsetSum, eval_pow] using hpow.symm)

end Cslib.NumberTheory
