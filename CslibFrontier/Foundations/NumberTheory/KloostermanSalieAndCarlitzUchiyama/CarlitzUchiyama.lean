/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.TraceAndGaussSums

import CslibFrontier.Foundations.FieldTheory.Finite.ConjugateRoots
import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.CarlitzFrobenius
import CslibFrontier.Foundations.NumberTheory.KloostermanSalieAndCarlitzUchiyama.StepanovCoarse
import CslibFrontier.Tactic.NatDegree

/-!
# Carlitz–Uchiyama (1957) Exponential Sum Bounds and Dual Binary BCH Weights

This module proves the Weil / Carlitz–Uchiyama (1957) bound `(deg f - 1) √|F|` for polynomial
additive character sums over arbitrary finite fields `F` (including characteristic `2`), together
with its full Artin–Schreier dichotomy, a sharpness counterexample for noncanonical characters over
`𝔽₄`, and the Carlitz–Uchiyama weight sandwich for dual binary BCH codes.

## Main results

* `Cslib.NumberTheory.norm_sum_addChar_eval_le`: `‖∑ x : F, ψ (f.eval x)‖ ≤ (deg f - 1) √|F|`
  whenever `ψ ≠ 1` and `¬ ringChar F ∣ f.natDegree`.
* `Cslib.NumberTheory.norm_sum_traceAddChar_eval_dichotomy`: full Artin–Schreier dichotomy for
  `traceAddChar p F` (including `p ∣ f.natDegree`): either `f = h ^ p - h + C c` and the sum has
  norm `|F|`, or the sum is bounded by `(deg f - 1) √|F|`.
* `Cslib.NumberTheory.exists_noncanonical_addChar_artinSchreier_counterexample`: exhibits a
  noncanonical additive character `ψ` on `𝔽₄` and `f = ω² X² + X` not of the form `h² - h + c`
  whose character sum nevertheless attains norm `4`.
* `Cslib.NumberTheory.dualBchPoly`, `Cslib.NumberTheory.carlitz_uchiyama_dual_bch_weight_sq_le`:
  exact dual binary BCH weight sandwich `(wt - 2 ^ (r - 1)) ^ 2 ≤ (t - 1) ^ 2 * 2 ^ r` in `ℤ`.

## References

* L. Carlitz and S. Uchiyama, *Bounds for exponential sums*, Duke Math. J. 24 (1957), 37–41.
* A. Weil, *On some exponential sums*, Proc. Nat. Acad. Sci. USA 34 (1948), 204–207.
-/

public section

namespace Cslib.NumberTheory

open Finset Polynomial
open scoped BigOperators

universe u

private theorem sum_traceAddChar_eval_algEquiv {p : ℕ} [Fact p.Prime]
    {F₁ F₂ : Type*} [Field F₁] [Fintype F₁] [Algebra (ZMod p) F₁]
    [Field F₂] [Fintype F₂] [Algebra (ZMod p) F₂]
    (e : F₁ ≃ₐ[ZMod p] F₂) (f : F₁[X]) :
    (∑ x : F₁, traceAddChar p F₁ (f.eval x)) =
      ∑ y : F₂, traceAddChar p F₂ ((f.map e.toRingHom).eval y) := by
  dsimp only [traceAddChar]
  refine Fintype.sum_equiv e.toEquiv _ _ fun x => ?_
  simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe]
  congr 1
  rw [trace_algEquiv p e]
  exact congrArg (Algebra.trace (ZMod p) F₂) (eval_map_apply e.toRingHom x).symm

private theorem multiset_sum_map_eval_eq {F₀ K_alg : Type*} [Field F₀] [Field K_alg]
    (ι₀ : F₀ →+* K_alg) (f₀ : F₀[X]) {d : ℕ} (hd : f₀.natDegree = d) (s : Multiset K_alg) :
    (s.map fun z => (f₀.map ι₀).eval z).sum =
      ∑ m ∈ range (d + 1), ι₀ (f₀.coeff m) * (s.map (· ^ m)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hdeg : (f₀.map ι₀).natDegree < d + 1 := by
      rw [natDegree_map_eq_of_injective ι₀.injective, hd]
      omega
    rw [Multiset.map_cons, Multiset.sum_cons, ih,
      show (f₀.map ι₀).eval z = ∑ m ∈ range (d + 1), ι₀ (f₀.coeff m) * z ^ m by
        simpa only [coeff_map] using eval_eq_sum_range' hdeg z,
      ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by rw [Multiset.map_cons, Multiset.sum_cons, mul_add]

private theorem monicOfTuple_piSplitAt_map_props {F₀ K_alg : Type*} [Field F₀] [Field K_alg]
    (ι₀ : F₀ →+* K_alg) {n d : ℕ} (hd_pos : 1 ≤ d) (hdn : d ≤ n)
    (cr : {i : Fin n // i ≠ ⟨n - d, by omega⟩} → F₀) (z : F₀) :
    let P := (monicOfTuple n ((Equiv.piSplitAt ⟨n - d, by omega⟩ fun _ => F₀).symm (z, cr))).map ι₀
    P.Monic ∧ P.natDegree = n ∧ P.coeff (n - d) = ι₀ z ∧
      ∀ {j : ℕ} (_ : 1 ≤ j) (_ : j < d),
        P.coeff (n - j) =
          ι₀ (cr ⟨⟨n - j, by omega⟩, Fin.ne_of_val_ne (show n - j ≠ n - d by omega)⟩) := by
  let idx_d : Fin n := ⟨n - d, by omega⟩
  let c := (Equiv.piSplitAt idx_d fun _ => F₀).symm (z, cr)
  refine ⟨(monicOfTuple_monic n c).map ι₀,
    (natDegree_map_eq_of_injective ι₀.injective _).trans (monicOfTuple_natDegree n c), ?_,
    fun {j} hj1 hjd => ?_⟩
  · rw [coeff_map, monicOfTuple_coeff_lt _ (by omega)]
    simp [Equiv.piSplitAt]
  · rw [coeff_map, monicOfTuple_coeff_lt _ (by omega)]
    simp [Equiv.piSplitAt, show n - j ≠ n - d by omega]

section CarlitzUchiyama

variable (F : Type u) [Field F] [Fintype F]

/-- Weil (1948) / Carlitz–Uchiyama (1957) sharp additive character sum bound for polynomials of
degree coprime to `ringChar F` over every finite field `F` (including characteristic `2`). -/
theorem norm_sum_addChar_eval_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (f : F[X])
    (hd : ¬ ringChar F ∣ f.natDegree) :
    ‖∑ x : F, ψ (f.eval x)‖ ≤ ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  have : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F (ringChar F)⟩
  have : CharP F (ringChar F) := ringChar.charP F
  let _ : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  set p := ringChar F
  set d := f.natDegree
  have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 => hd (h0 ▸ dvd_zero p)
  obtain ⟨u, hu_ne, rfl⟩ := exists_mulShift_traceAddChar p F hψ
  obtain ⟨hcard_F, hr_pos⟩ := card_eq_pow_finrank_and_pos p F
  let F₀ := GaloisField p (Module.finrank (ZMod p) F)
  let _ : Fintype F₀ := Fintype.ofFinite F₀
  let e₀ := GaloisField.algEquivGaloisFieldOfFintype p (Module.finrank (ZMod p) F) hcard_F
  simp_rw [AddChar.mulShift_apply, ← eval_C_mul]
  rw [sum_traceAddChar_eval_algEquiv e₀ (C u * f), Fintype.card_congr e₀.toEquiv]
  set f₀ : F₀[X] := (C u * f).map e₀.toRingHom
  have hf₀_deg : f₀.natDegree = d :=
    (natDegree_map_eq_of_injective e₀.injective _).trans (natDegree_C_mul hu_ne)
  let ι₀ : F₀ →+* AlgebraicClosure F₀ := algebraMap F₀ (AlgebraicClosure F₀)
  have : ExpChar (AlgebraicClosure F₀) p := expChar_algebraicClosure_galoisField p _
  obtain ⟨Φ, S_seq, hΦ_one, hΦ_spec, _, hS_ext, hS_rec⟩ :=
    carlitz_frobenius_recurrence hr_pos true (fun z => (f₀.map ι₀).eval z) fun z => by
      simpa only [F₀, eval_map, ← Fintype.card_congr e₀.toEquiv, hcard_F, pow_one] using
        eval₂_pow_card_pow ι₀ f₀ z 1
  have hM0 : monicDegSum Φ 0 = 1 := by simp [hΦ_one]
  have hM_vanish : ∀ n : ℕ, d - 1 < n → monicDegSum Φ n = 0 := fun n hn_gt => by
    simp only [monicDegSum, monicDegFinset, sum_map, monicOfTupleEmb, Function.Embedding.coeFn_mk]
    rw [← (Equiv.piSplitAt ⟨n - d, by omega⟩ fun _ : Fin n => F₀).symm.sum_comp,
      Fintype.sum_prod_type, sum_comm]
    refine sum_eq_zero fun cr _ => ?_
    let mkC (y : F₀) : Fin n → F₀ := (Equiv.piSplitAt ⟨n - d, by omega⟩ fun _ => F₀).symm (y, cr)
    obtain ⟨s₀, hs₀, _⟩ := (hΦ_spec _ (monicOfTuple_monic n (mkC 0))).2 (Or.inl rfl)
    obtain ⟨hm₀, hd₀, hc₀, htop₀⟩ := monicOfTuple_piSplitAt_map_props ι₀ hd_pos (by omega) cr 0
    have hshift : ∀ y : F₀, Φ (monicOfTuple n (mkC y)) =
        traceAddChar p F₀ s₀ * traceAddChar p F₀ ((-(d : F₀) * f₀.coeff d) * y) := fun y => by
      obtain ⟨sy, hsy, hΦy⟩ := (hΦ_spec _ (monicOfTuple_monic n (mkC y))).2 (Or.inl rfl)
      obtain ⟨hmy, hdy, hcy, htopy⟩ := monicOfTuple_piSplitAt_map_props ι₀ hd_pos (by omega) cr y
      rw [hΦy, ← (traceAddChar p F₀).map_add_eq_mul]
      refine congrArg (traceAddChar p F₀) (ι₀.injective ?_)
      rw [ι₀.map_add, ι₀.map_mul, ι₀.map_mul, ι₀.map_neg, map_natCast, hsy, hs₀,
        multiset_sum_map_eval_eq ι₀ f₀ hf₀_deg, multiset_sum_map_eval_eq ι₀ f₀ hf₀_deg,
        sum_range_succ, sum_range_succ]
      obtain ⟨hlow_eq, htop_iso⟩ := power_sum_top_isolation (show d ≤ n by omega)
        hmy hdy hm₀ hd₀ fun j hj1 hjd => (htopy hj1 hjd).trans (htop₀ hj1 hjd).symm
      rw [hcy, hc₀, map_zero, mul_zero, add_zero] at htop_iso
      rw [sum_congr rfl (g := fun m =>
          ι₀ (f₀.coeff m) * ((((monicOfTuple n (mkC 0)).map ι₀).roots).map (· ^ m)).sum)
        fun x hx => by
          rcases Nat.eq_zero_or_pos x with rfl | hx1
          · simp [IsAlgClosed.card_roots_eq_natDegree, monicOfTuple_natDegree]
          · rw [hlow_eq x hx1 (mem_range.mp hx)]]
      linear_combination ι₀ (f₀.coeff d) * htop_iso
    rw [sum_congr rfl fun y _ => hshift y, ← mul_sum,
      sum_addChar_mul_left_eq_zero (traceAddChar_ne_one p F₀)
        (mul_ne_zero (neg_ne_zero.mpr fun h0 => hd ((CharP.cast_eq_zero_iff F₀ p d).mp h0))
          (hf₀_deg ▸ leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (hf₀_deg ▸ hd_pos)))),
      mul_zero]
  obtain ⟨α_vec, _, hpower_sum⟩ :=
    exists_frobenius_roots_of_finite_L_poly (D := d - 1) (monicDegSum Φ) S_seq hM0 hM_vanish hS_rec
  have hall_le := pole_blowup_norm_le α_vec (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (C := 18 * p * d ^ 2) (m₀ := 2 * (16 * p ^ 2 * d ^ 2 + 1)) fun m hm => by
      rw [← norm_neg, ← hpower_sum m (by omega)]
      let E_m := GaloisField p (Module.finrank (ZMod p) F * m)
      let _ : Fintype E_m := Fintype.ofFinite E_m
      let σ_m := galoisFieldLift p (Module.finrank (ZMod p) F) m
      obtain ⟨hcard_Em, hsub_Em⟩ := galoisField_ext_embed_props (p := p) hr_pos (m := m) (by omega)
      let f_m : E_m[X] := ∑ k ∈ f₀.support, C ((hsub_Em (f₀.coeff k)).choose) * X ^ k
      have hfm_map : f_m.map σ_m.toRingHom = f₀.map ι₀ := by
        conv_rhs => rw [f₀.as_sum_support_C_mul_X_pow]
        rw [Polynomial.map_sum, Polynomial.map_sum]
        exact sum_congr rfl fun k _ => by
          rw [Polynomial.map_mul, Polynomial.map_C, (hsub_Em (f₀.coeff k)).choose_spec]
          simp [F₀, ι₀]
      have hfm_deg : f_m.natDegree = d := by simpa [hf₀_deg] using congrArg natDegree hfm_map
      rw [show S_seq m = ∑ x : E_m, traceAddChar p E_m (f_m.eval x) by
        simpa only [Bool.true_eq_false, false_and, ↓reduceIte] using
          hS_ext m (by omega) (f_m.eval ·) fun x _ =>
            (eval_map_apply σ_m.toRingHom x).symm.trans (congrArg (eval (σ_m x)) hfm_map),
        ← show Real.sqrt (Fintype.card E_m) = Real.sqrt (Fintype.card F₀) ^ m by
          rw [Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg _) (pow_nonneg (Real.sqrt_nonneg _) _),
            hcard_Em, Nat.cast_pow, ← pow_mul, mul_comm m, pow_mul,
            Real.sq_sqrt (Nat.cast_nonneg _)], ← hfm_deg]
      exact stepanov_poly_trace_sum_le E_m f_m (hfm_deg ▸ hd_pos) (hfm_deg ▸ hd)
        (hfm_deg.symm ▸ hcard_Em ▸ le_sqrt_pow_of_two_mul_le (Fintype.one_lt_card (α := F₀))
          ((Nat.mul_le_mul_left 2 (Nat.le_succ _)).trans hm))
  have hS1_eq : S_seq 1 = ∑ y : F₀, traceAddChar p F₀ (f₀.eval y) := by
    have h1 := hS_rec 1 le_rfl
    simp only [Nat.Ico_succ_singleton, sum_singleton, Nat.sub_self, Nat.cast_one, one_mul, hM0,
      mul_one] at h1
    rw [← h1, monicDegSum, monicDegFinset, sum_map]
    refine Fintype.sum_equiv ((Equiv.funUnique (Fin 1) F₀).trans (Equiv.neg F₀)) _ _ fun c => ?_
    obtain ⟨s_F, hs_F, hΦ_c⟩ := (hΦ_spec _ (monicOfTuple_monic 1 c)).2 (Or.inl rfl)
    exact hΦ_c.trans (congrArg (traceAddChar p F₀) (ι₀.injective (by
      simpa [ι₀, F₀, monicOfTuple, sub_neg_eq_add, ← map_neg, aeval_algebraMap_apply] using hs_F)))
  rw [← hS1_eq, hpower_sum 1 le_rfl, norm_neg]
  exact (norm_sum_le _ _).trans ((sum_le_sum (g := fun _ => Real.sqrt _) fun i _ =>
    by simpa only [pow_one] using hall_le i).trans_eq (by simp [F₀, sum_const, nsmul_eq_mul]))

/-- Full Artin–Schreier Weil / Carlitz–Uchiyama dichotomy over every finite field `F` (handling
`p ∣ f.natDegree`). -/
theorem norm_sum_traceAddChar_eval_dichotomy
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (f : F[X]) :
    ((∀ (h : F[X]) (c : F), f ≠ h ^ p - h + C c) →
      ‖∑ x : F, traceAddChar p F (f.eval x)‖ ≤
        ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F)) ∧
    ((∃ (h : F[X]) (c : F), f = h ^ p - h + C c) →
      ‖∑ x : F, traceAddChar p F (f.eval x)‖ = (Fintype.card F : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hcharF : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp (ZMod.charP p)
  have hp_rc : p = ringChar F := CharP.eq F hcharF (ringChar.charP F)
  refine ⟨?_, ?_⟩
  · suffices hgen : ∀ (n : ℕ) (g : F[X]), g.natDegree = n →
        (∀ (h : F[X]) (c : F), g ≠ h ^ p - h + C c) →
        ‖∑ x : F, traceAddChar p F (g.eval x)‖ ≤
          ((n - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) from hgen f.natDegree f rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro g hgn hnot_as
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · exact absurd (by simpa [hp.ne_zero] using eq_C_of_natDegree_eq_zero hgn)
          (hnot_as 0 (g.coeff 0))
      · by_cases hdvd : p ∣ n
        · obtain ⟨k, rfl⟩ := hdvd
          have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hn_pos
          obtain ⟨hcard_F, hr_pos⟩ := card_eq_pow_finrank_and_pos p F
          let b : F := g.leadingCoeff ^ (p ^ (Module.finrank (ZMod p) F - 1))
          have hb_pow : b ^ p = g.leadingCoeff := by
            rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hr_pos, ← hcard_F, FiniteField.pow_card]
          let h_step : F[X] := C b * X ^ k
          let g_red : F[X] := g - (h_step ^ p - h_step)
          have hg_red_lt : g_red.natDegree < p * k := by
            rw [show g_red = g.eraseLead + h_step by
              have her := hgn ▸ eraseLead_add_C_mul_X_pow g
              dsimp only [g_red, h_step]
              rw [mul_pow, ← C_pow, hb_pow, ← pow_mul, mul_comm k p]
              linear_combination -her]
            exact (natDegree_add_le _ _).trans_lt (max_lt
              ((eraseLead_natDegree_lt_or_eraseLead_eq_zero g).elim (hgn ▸ ·)
                fun h0 => by simp [h0, hn_pos])
              ((natDegree_C_mul_X_pow_le b k).trans_lt (by nlinarith [hp.one_lt])))
          have hg_not_as : ∀ (h' : F[X]) (c : F), g_red ≠ h' ^ p - h' + C c :=
            fun h' c heq => hnot_as (h' + h_step) c <| by
              linear_combination ( heq : g - (h_step ^ p - h_step) = _ ) - add_pow_char h' h_step p
          rw [sum_congr rfl (g := fun x => traceAddChar p F (g_red.eval x)) fun x _ => by
            have htr : Algebra.trace (ZMod p) F (g.eval x - g_red.eval x) = 0 := by
              rw [show g.eval x - g_red.eval x = (h_step.eval x) ^ p - h_step.eval x by
                simp only [g_red, eval_sub, eval_pow]
                ring]
              grind
            rw [map_sub, sub_eq_zero] at htr
            simp [traceAddChar, htr]]
          exact (ih _ hg_red_lt g_red rfl hg_not_as).trans (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.sub_le_sub_right hg_red_lt.le 1) (Real.sqrt_nonneg _))
        · rw [← hgn]
          exact norm_sum_addChar_eval_le F (traceAddChar_ne_one p F) g (hp_rc ▸ hgn.symm ▸ hdvd)
  · rintro ⟨h, c, rfl⟩
    rw [sum_congr rfl (g := fun _ => traceAddChar p F c) fun x _ => by
      simp [traceAddChar],
      sum_const, card_univ, nsmul_eq_mul, norm_mul, Complex.norm_natCast, addChar_norm_one, mul_one]

end CarlitzUchiyama

/-! ### Noncanonical character sharpness witness and dual binary BCH weights -/

/-- Non-canonical character sharpness witness over `𝔽₄`: exhibits `F = GaloisField 2 2` (`|F| = 4`),
`f = C (ω ^ 2) * X ^ 2 + X` (`deg f = 2`, `f ≠ h ^ 2 - h + C c`), and nontrivial `ψ : AddChar F ℂ`
with `‖∑ x : F, ψ (f.eval x)‖ = 4`. -/
theorem exists_noncanonical_addChar_artinSchreier_counterexample :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F),
      Fintype.card F = 4 ∧
      ∃ (ψ : AddChar F ℂ) (f : F[X]),
        ψ ≠ 1 ∧ f.natDegree = 2 ∧
        (∀ (h : F[X]) (c : F), f ≠ h ^ 2 - h + C c) ∧
        ‖∑ x : F, ψ (f.eval x)‖ = 4 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let F4 := GaloisField 2 2
  let instFin4 : Fintype F4 := Fintype.ofFinite F4
  have hcard4 : Fintype.card F4 = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  have hchar2 : CharP F4 2 := (Algebra.charP_iff (ZMod 2) F4 2).mp (ZMod.charP 2)
  have h20 : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
  refine ⟨F4, inferInstance, instFin4, hcard4, ?_⟩
  obtain ⟨ω, _, hnot⟩ := exists_mem_notMem_of_card_lt_card (s := ({0, 1} : Finset F4))
    (t := univ) ((card_insert_le (0 : F4) {1}).trans_lt (by simp [hcard4]))
  obtain ⟨hω0, hω1⟩ : ω ≠ 0 ∧ ω ≠ 1 := by simpa only [mem_insert, mem_singleton, not_or] using hnot
  have hω_quad : ω ^ 2 + ω + 1 = 0 :=
    (mul_eq_zero.mp (show ω * (ω - 1) * (ω ^ 2 + ω + 1) = 0 by
      calc ω * (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 4 - ω := by ring
        _ = 0 := sub_eq_zero.mpr (hcard4 ▸ FiniteField.pow_card ω))).resolve_left
      (mul_ne_zero hω0 (sub_ne_zero.mpr hω1))
  let ψ : AddChar F4 ℂ := (traceAddChar 2 F4).mulShift (ω ^ 2)
  let f : F4[X] := C (ω ^ 2) * X ^ 2 + X
  have hf_deg : f.natDegree = 2 := by
    dsimp only [f]
    compute_degree!
  have hf_not_as : ∀ (h : F4[X]) (c : F4), f ≠ h ^ 2 - h + C c := fun h c heq => by
    have h10 : ω = ((h.eval 1) ^ 2 - h.eval 1) - ((h.eval 0) ^ 2 - h.eval 0) :=
      (by simp only [f, eval_add, eval_mul, eval_C, eval_X_pow, eval_X]
          linear_combination -hω_quad + h20 * ω : ω = f.eval 1 - f.eval 0).trans
        (by simp only [heq, eval_add, eval_sub, eval_pow, eval_C]
            ring)
    have htr_ω : Algebra.trace (ZMod 2) F4 ω = 0 := by
      rw [congrArg (Algebra.trace (ZMod 2) F4) h10, map_sub, trace_pow_sub_self,
        trace_pow_sub_self, sub_zero]
    have hpow := FiniteField.algebraMap_trace_eq_sum_pow (ZMod 2) F4 ω
    rw [htr_ω, map_zero, Nat.card_zmod, GaloisField.finrank 2 (by decide),
      show range 2 = {0, 1} by decide, sum_pair (by decide), pow_zero, pow_one, pow_one] at hpow
    exact one_ne_zero (α := F4) (by linear_combination hω_quad + hpow)
  have hsum_4 : ‖∑ x : F4, ψ (f.eval x)‖ = 4 := by
    have hval1 : ∀ x : F4, ψ (f.eval x) = 1 := fun x => by
      dsimp only [ψ]
      rw [AddChar.mulShift_apply, show ω ^ 2 * f.eval x = (ω ^ 2 * x) ^ 2 - (ω ^ 2 * x) by
        simp only [f, eval_add, eval_mul, eval_C, eval_X_pow, eval_X]
        linear_combination h20 * (ω ^ 2 * x)]
      simp [traceAddChar]
    simp_rw [hval1, sum_const, card_univ, hcard4, nsmul_eq_mul, mul_one]
    norm_num
  exact ⟨ψ, f, (AddChar.IsPrimitive.of_ne_one (traceAddChar_ne_one 2 F4)) (pow_ne_zero 2 hω0),
    hf_deg, hf_not_as, hsum_4⟩

/-- Odd-exponent polynomial `∑_{j < t} c_j X ^ (2j + 1)` defining a dual binary BCH codeword. -/
@[expose] noncomputable def dualBchPoly {F : Type u} [Field F] {t : ℕ} (c : Fin t → F) : F[X] :=
  ∑ j : Fin t, C (c j) * X ^ (2 * j.val + 1)

/-- Carlitz–Uchiyama (1957) exact dual binary BCH weight sandwich in pure `ℤ`: for every binary
field `F` of size `2 ^ r` (`1 ≤ r`), every `1 ≤ t`, and every nonzero odd-exponent polynomial
`dualBchPoly c = ∑_{j < t} c_j X ^ (2j + 1)`, the punctured Hamming weight satisfies
`(wt - 2 ^ (r - 1)) ^ 2 ≤ (t - 1) ^ 2 * 2 ^ r`. -/
theorem carlitz_uchiyama_dual_bch_weight_sq_le (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] {r t : ℕ} (hr : 1 ≤ r) (hcard : Fintype.card F = 2 ^ r)
    (ht : 1 ≤ t) (c : Fin t → F) (hc : ∃ j : Fin t, c j ≠ 0) :
    ((#{x : F | x ≠ 0 ∧ Algebra.trace (ZMod 2) F ((dualBchPoly c).eval x) ≠ 0} : ℤ) -
      (2 ^ (r - 1) : ℤ)) ^ 2 ≤ ((t - 1 : ℤ) ^ 2) * (2 ^ r : ℤ) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hchar2 : CharP F 2 := (Algebra.charP_iff (ZMod 2) F 2).mp (ZMod.charP 2)
  have hrc2 : ringChar F = 2 := CharP.eq F (ringChar.charP F) hchar2
  set f : F[X] := dualBchPoly c with hf_def
  let nzJ : Finset (Fin t) := univ.filter fun j => c j ≠ 0
  obtain ⟨j₀, hj₀⟩ := hc
  obtain ⟨jm, hjm_mem, hjm_ge⟩ :=
    exists_max_image nzJ Fin.val ⟨j₀, mem_filter.mpr ⟨mem_univ _, hj₀⟩⟩
  have hf_deg : f.natDegree = 2 * jm.val + 1 := by
    rw [show f = ∑ j ∈ nzJ, C (c j) * X ^ (2 * j.val + 1) by
      rw [hf_def, dualBchPoly, ← sum_subset (subset_univ nzJ)]
      intro j _ hj
      rw [show c j = 0 by simpa [nzJ] using hj, map_zero, zero_mul],
      ← add_sum_erase nzJ _ hjm_mem]
    have htop : (C (c jm) * X ^ (2 * jm.val + 1)).natDegree = 2 * jm.val + 1 := by
      rw [C_mul_X_pow_eq_monomial, natDegree_monomial, ite_eq_right (mem_filter.mp hjm_mem).2]
    rw [natDegree_add_eq_left_of_natDegree_lt, htop]
    rw [htop]
    refine natDegree_sum_lt _ _ (by omega) fun j hj => ?_
    have hj_lt : j.val < jm.val := lt_of_le_of_ne (hjm_ge j (mem_erase.mp hj).2)
      (Fin.val_inj.mp.mt (mem_erase.mp hj).1)
    nat_degree
  have hf0 : f.eval 0 = 0 := by
    simp only [hf_def, dualBchPoly, eval_finsetSum, eval_mul, eval_X_pow,
      zero_pow (Nat.succ_ne_zero _), mul_zero, sum_const_zero]
  set W_set : Finset F := {x : F | x ≠ 0 ∧ Algebra.trace (ZMod 2) F (f.eval x) ≠ 0}
  have hchar_val (x : F) : traceAddChar 2 F (f.eval x) = if x ∈ W_set then -1 else 1 := by
    simp only [traceAddChar, AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe]
    by_cases hx0 : x = 0
    · simp [hx0, W_set, hf0, ZMod.stdAddChar.map_zero_eq_one]
    · by_cases htr : Algebra.trace (ZMod 2) F (f.eval x) = 0
      · simp [W_set, hx0, htr, ZMod.stdAddChar.map_zero_eq_one]
      · rw [ite_eq_left (mem_filter.mpr ⟨mem_univ x, hx0, htr⟩), show _ = (1 : ZMod 2) from
          ZMod.val_injective 2 (Nat.le_antisymm (Nat.le_of_lt_succ (ZMod.val_lt _))
            (Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero _).mp htr)))]
        simpa [mul_assoc, Complex.exp_pi_mul_I] using ZMod.stdAddChar_coe (N := 2) (1 : ℤ)
  have hsum_wt : (∑ x : F, traceAddChar 2 F (f.eval x)) =
      (((2 ^ r : ℤ) - 2 * (#W_set : ℤ) : ℤ) : ℂ) := by
    simp_rw [hchar_val]
    have htot := card_filter_add_card_filter_not (s := (univ : Finset F)) (p := (· ∈ W_set))
    rw [filter_mem_eq_inter, univ_inter, card_univ] at htot
    rw [sum_ite, filter_mem_eq_inter, univ_inter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_one, show #(univ.filter fun x : F => x ∉ W_set) = Fintype.card F - #W_set
        by omega, hcard]
    push_cast [hcard ▸ card_le_univ W_set]
    ring
  have hcu := (norm_sum_addChar_eval_le F (traceAddChar_ne_one 2 F) f
    (hrc2 ▸ hf_deg ▸ fun ⟨k, hk⟩ => by omega)).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (show f.natDegree - 1 ≤ 2 * (t - 1) by
        have := jm.isLt
        omega) : ((f.natDegree - 1 : ℕ) : ℝ) ≤ 2 * ((t - 1 : ℕ) : ℝ)) (Real.sqrt_nonneg _))
  rw [hsum_wt, hcard, Complex.norm_intCast] at hcu
  have habs : |((#W_set : ℤ) - (2 ^ (r - 1) : ℤ) : ℝ)| ≤
      ((t - 1 : ℕ) : ℝ) * Real.sqrt ((2 ^ r : ℕ) : ℝ) := by
    have hid : (2 ^ r : ℤ) - 2 * #W_set = -2 * (#W_set - 2 ^ (r - 1)) := by
      conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
      ring
    rw [show (((2 ^ r : ℤ) - 2 * (#W_set : ℤ) : ℤ) : ℝ) =
      -(2 : ℝ) * ((#W_set : ℤ) - (2 ^ (r - 1) : ℤ) : ℝ) by exact_mod_cast hid,
      abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hcu
    linarith
  have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
  rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity), Nat.cast_sub ht, Nat.cast_one] at hsq
  exact_mod_cast hsq

end Cslib.NumberTheory
