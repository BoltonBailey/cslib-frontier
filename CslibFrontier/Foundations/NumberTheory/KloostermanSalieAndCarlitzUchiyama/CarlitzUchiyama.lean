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

## Implementation notes

Extracting `dualBchPoly` avoids local `let` bindings inside theorem statements while keeping the
statement of `carlitz_uchiyama_dual_bch_weight_sq_le` definitionally identical to the expanded sum.
For `norm_sum_addChar_eval_le`, `CarlitzFrobenius` yields `M_seq n = 0` for all `n ≥ d` via
`power_sum_top_isolation`, reducing the `L`-polynomial to degree `d - 1`; coarse Stepanov bounds
from `StepanovCoarse` and pole blowup from `PoleBlowupAndNewton` then bound every reciprocal root
by `√|F|`.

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
  change ZMod.stdAddChar (Algebra.trace (ZMod p) F₁ (f.eval x)) =
    ZMod.stdAddChar (Algebra.trace (ZMod p) F₂ ((f.map e.toRingHom).eval (e x)))
  congr 1
  rw [trace_algEquiv p e]
  congr 1
  exact (Polynomial.eval_map_apply e.toRingHom x).symm

section CarlitzUchiyama

variable (F : Type u) [Field F] [Fintype F]

/-- Weil (1948) / Carlitz–Uchiyama (1957) sharp additive character sum bound for polynomials of
degree coprime to `ringChar F` over every finite field `F` (including characteristic `2`). -/
theorem norm_sum_addChar_eval_le {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (f : F[X])
    (hd : ¬ ringChar F ∣ f.natDegree) :
    ‖∑ x : F, ψ (f.eval x)‖ ≤ ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) := by
  classical
  -- Phase 1: reduce to `traceAddChar p F` and handle the linear case `deg f = 1`.
  let p := ringChar F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hcharF : CharP F p := ringChar.charP F
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hd_pos : 1 ≤ f.natDegree := by
    by_contra! h0
    exact hd ((by omega : f.natDegree = 0) ▸ dvd_zero p)
  obtain ⟨u, hu_ne, rfl⟩ := exists_mulShift_traceAddChar p F hψ
  let fu : F[X] := C u * f
  have hfu_deg : fu.natDegree = f.natDegree := natDegree_C_mul hu_ne
  have heval_fu : (∑ x : F, ((traceAddChar p F).mulShift u) (f.eval x)) =
      ∑ x : F, traceAddChar p F (fu.eval x) :=
    sum_congr rfl fun x _ => by rw [AddChar.mulShift_apply, eval_mul, eval_C]
  rw [heval_fu]
  by_cases hd_eq1 : f.natDegree = 1
  · have hfu_eq : fu = C (fu.coeff 1) * X + C (fu.coeff 0) :=
      eq_X_add_C_of_natDegree_le_one (hfu_deg.trans hd_eq1).le
    have hc1_ne : fu.coeff 1 ≠ 0 := by
      have hd_fu : fu.natDegree = 1 := hfu_deg.trans hd_eq1
      rw [← hd_fu, coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr fun h0 => by
        rw [h0, natDegree_zero] at hd_fu
        omega
    have hsum0 : (∑ x : F, traceAddChar p F (fu.eval x)) = 0 := by
      conv_lhs => rw [hfu_eq]
      have hsplit : (∑ x : F, traceAddChar p F ((C (fu.coeff 1) * X + C (fu.coeff 0)).eval x)) =
          traceAddChar p F (fu.coeff 0) * ∑ x : F, traceAddChar p F (fu.coeff 1 * x) := by
        rw [mul_sum]
        refine sum_congr rfl fun x _ => ?_
        simp only [eval_add, eval_mul, eval_C, eval_X]
        rw [(traceAddChar p F).map_add_eq_mul, mul_comm]
      rw [hsplit, sum_addChar_mul_left_eq_zero (traceAddChar_ne_one p F) hc1_ne, mul_zero]
    rw [hsum0, norm_zero, hd_eq1, Nat.sub_self, Nat.cast_zero, zero_mul]
  -- Phase 2: transport `d ≥ 2` to `F₀ = GaloisField p r` and show `M_seq n = 0` for `n ≥ d`.
  have hd_ge2 : 2 ≤ f.natDegree := by omega
  let r := Module.finrank (ZMod p) F
  obtain ⟨hcard_F, hr_pos⟩ := card_eq_pow_finrank_and_pos p F
  let F₀ := GaloisField p r
  let _ : Fintype F₀ := Fintype.ofFinite F₀
  let e₀ : F ≃ₐ[ZMod p] F₀ := GaloisField.algEquivGaloisFieldOfFintype p r hcard_F
  let f₀ : F₀[X] := fu.map e₀.toRingHom
  let d := f.natDegree
  have hf₀_deg : f₀.natDegree = d :=
    (natDegree_map_eq_of_injective e₀.injective fu).trans hfu_deg
  have hcard_eq : Fintype.card F = Fintype.card F₀ := Fintype.card_congr e₀.toEquiv
  rw [sum_traceAddChar_eval_algEquiv e₀ fu, hcard_eq]
  change ‖∑ y : F₀, traceAddChar p F₀ (f₀.eval y)‖ ≤
    ((d - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F₀)
  let K_alg := AlgebraicClosure F₀
  let ι₀ : F₀ →+* K_alg := algebraMap F₀ K_alg
  have : ExpChar K_alg p := expChar_algebraicClosure_galoisField p r
  let θ_P (z : K_alg) : K_alg := (f₀.map ι₀).eval z
  have hθ_frob : ∀ z : K_alg, θ_P (z ^ (p ^ r)) = (θ_P z) ^ (p ^ r) := fun z => by
    simpa only [θ_P, Polynomial.eval_map, ← hcard_eq, hcard_F, pow_one] using
      eval₂_pow_card_pow ι₀ f₀ z 1
  obtain ⟨Φ, S_seq, hΦ_one, hΦ_spec, _, hS_ext, hS_rec⟩ :=
    carlitz_frobenius_recurrence hr_pos true θ_P hθ_frob
  have hΦ_spec' : ∀ g : F₀[X], g.Monic →
      ∃ s_F : F₀, ι₀ s_F = ((g.map ι₀).roots.map θ_P).sum ∧ Φ g = traceAddChar p F₀ s_F :=
    fun g hg => (hΦ_spec g hg).2 (Or.inl rfl)
  have hM0 : monicDegSum Φ 0 = 1 := (monicDegSum_zero Φ).trans hΦ_one
  have hM_vanish : ∀ n : ℕ, d - 1 < n → monicDegSum Φ n = 0 := by
    intro n hn_gt
    have hdn : d ≤ n := by omega
    simp only [monicDegSum, monicDegFinset, sum_map, monicOfTupleEmb, Function.Embedding.coeFn_mk]
    have htheta_eval : ∀ z : K_alg,
        θ_P z = ι₀ (f₀.coeff 0) + ∑ m ∈ Ico 1 (d + 1), ι₀ (f₀.coeff m) * z ^ m := by
      intro z
      dsimp only [θ_P]
      have hdeg_map : (f₀.map ι₀).natDegree < d + 1 := by
        rw [natDegree_map_eq_of_injective ι₀.injective, hf₀_deg]
        omega
      rw [Polynomial.eval_eq_sum_range' hdeg_map z]
      have hr_split : range (d + 1) = insert 0 (Ico 1 (d + 1)) := by
        ext m
        simp only [mem_range, mem_insert, mem_Ico]
        omega
      rw [hr_split, sum_insert (by simp), coeff_map, pow_zero, mul_one]
      congr 1
      exact sum_congr rfl fun m _ => by rw [coeff_map]
    have hroots_eval_expand : ∀ g : F₀[X], g.natDegree = n →
        (((g.map ι₀).roots.map θ_P).sum) =
          (n : K_alg) * ι₀ (f₀.coeff 0) +
            ∑ m ∈ Ico 1 (d + 1), ι₀ (f₀.coeff m) * (((g.map ι₀).roots.map (· ^ m)).sum) := by
      intro g hg_deg
      have hRg_card : (g.map ι₀).roots.card = n := by
        rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_map_eq_of_injective ι₀.injective, hg_deg]
      have hmultiset : ∀ s : Multiset K_alg,
          (s.map θ_P).sum = (s.card : K_alg) * ι₀ (f₀.coeff 0) +
            ∑ m ∈ Ico 1 (d + 1), ι₀ (f₀.coeff m) * (s.map (· ^ m)).sum := by
        intro s
        induction s using Multiset.induction_on with
        | empty => simp
        | cons z s ihs =>
          rw [Multiset.map_cons, Multiset.sum_cons, ihs, Multiset.card_cons, Nat.cast_add,
            Nat.cast_one, htheta_eval z]
          have hcomb_s :
              (∑ m ∈ Ico 1 (d + 1), ι₀ (f₀.coeff m) * z ^ m) +
                (∑ m ∈ Ico 1 (d + 1), ι₀ (f₀.coeff m) * (s.map (· ^ m)).sum) =
              ∑ m ∈ Ico 1 (d + 1), ι₀ (f₀.coeff m) * ((z ::ₘ s).map (· ^ m)).sum := by
            rw [← sum_add_distrib]
            refine sum_congr rfl fun m _ => ?_
            rw [Multiset.map_cons, Multiset.sum_cons, mul_add]
          linear_combination hcomb_s
      rw [← hRg_card]
      exact hmultiset (g.map ι₀).roots
    let idx_d : Fin n := ⟨n - d, by omega⟩
    rw [← (Equiv.piSplitAt idx_d fun _ : Fin n => F₀).symm.sum_comp, Fintype.sum_prod_type,
      sum_comm]
    refine sum_eq_zero fun c_rest _ => ?_
    let mkC (y : F₀) : Fin n → F₀ := (Equiv.piSplitAt idx_d fun _ => F₀).symm (y, c_rest)
    obtain ⟨s₀, hs₀, _⟩ :=
      hΦ_spec' (monicOfTuple n (mkC 0)) (monicOfTuple_monic n (mkC 0))
    have hshift_y : ∀ y : F₀,
        Φ (monicOfTuple n (mkC y)) =
          traceAddChar p F₀ s₀ * traceAddChar p F₀ ((-(d : F₀) * f₀.coeff d) * y) := by
      intro y
      have hm_y := monicOfTuple_monic n (mkC y)
      have hd_y := monicOfTuple_natDegree n (mkC y)
      have hd_0 := monicOfTuple_natDegree n (mkC 0)
      obtain ⟨sy, hsy, hΦy⟩ := hΦ_spec' (monicOfTuple n (mkC y)) hm_y
      have hsy_eq : sy = s₀ + (-(d : F₀) * f₀.coeff d) * y := by
        apply ι₀.injective
        rw [ι₀.map_add, ι₀.map_mul, ι₀.map_mul, ι₀.map_neg, map_natCast, hsy, hs₀,
          hroots_eval_expand _ hd_y, hroots_eval_expand _ hd_0]
        have htop_eq : ∀ j : ℕ, 1 ≤ j → j < d →
            ((monicOfTuple n (mkC y)).map ι₀).coeff (n - j) =
              ((monicOfTuple n (mkC 0)).map ι₀).coeff (n - j) := by
          intro j hj1 hjd
          rw [coeff_map, coeff_map, monicOfTuple_coeff_lt _ (by omega),
            monicOfTuple_coeff_lt _ (by omega)]
          congr 1
          have hne_idx : (⟨n - j, by omega⟩ : Fin n) ≠ idx_d := by
            intro h
            have hv := congrArg Fin.val h
            dsimp [idx_d] at hv
            omega
          simp [mkC, Equiv.piSplitAt, hne_idx]
        obtain ⟨hlow_eq, htop_iso⟩ := power_sum_top_isolation hdn
          (hm_y.map ι₀) ((natDegree_map_eq_of_injective ι₀.injective _).trans hd_y)
          ((monicOfTuple_monic n (mkC 0)).map ι₀)
          ((natDegree_map_eq_of_injective ι₀.injective _).trans hd_0) htop_eq
        have hcd_y : ((monicOfTuple n (mkC y)).map ι₀).coeff (n - d) = ι₀ y := by
          rw [coeff_map, monicOfTuple_coeff_lt _ (by omega)]
          have h_at : mkC y idx_d = y := by simp [mkC, Equiv.piSplitAt]
          exact congrArg ι₀ h_at
        have hcd_0 : ((monicOfTuple n (mkC 0)).map ι₀).coeff (n - d) = 0 := by
          rw [coeff_map, monicOfTuple_coeff_lt _ (by omega)]
          have h_at : mkC 0 idx_d = 0 := by simp [mkC, Equiv.piSplitAt]
          rw [h_at, map_zero]
        rw [hcd_y, hcd_0, mul_zero, add_zero] at htop_iso
        have hsplit_d : Ico 1 (d + 1) = insert d (Ico 1 d) := by
          ext m
          simp only [mem_Ico, mem_insert]
          omega
        rw [hsplit_d, sum_insert (by simp), sum_insert (by simp)]
        have hlow_sum :
            (∑ x ∈ Ico 1 d,
                ι₀ (f₀.coeff x) * (((monicOfTuple n (mkC y)).map ι₀).roots.map (· ^ x)).sum) =
              ∑ x ∈ Ico 1 d,
                ι₀ (f₀.coeff x) * (((monicOfTuple n (mkC 0)).map ι₀).roots.map (· ^ x)).sum :=
          sum_congr rfl fun x hx => by
            rw [hlow_eq x (mem_Ico.mp hx).1 (mem_Ico.mp hx).2]
        rw [hlow_sum]
        linear_combination ι₀ (f₀.coeff d) * htop_iso
      rw [hΦy, hsy_eq, (traceAddChar p F₀).map_add_eq_mul]
    have hshift_eq :
        (∑ y : F₀, Φ (monicOfTuple n ((Equiv.piSplitAt idx_d fun _ => F₀).symm (y, c_rest)))) =
          ∑ y : F₀, traceAddChar p F₀ s₀ * traceAddChar p F₀ ((-(d : F₀) * f₀.coeff d) * y) :=
      sum_congr rfl fun y _ => hshift_y y
    rw [hshift_eq, ← mul_sum]
    have hcoef_ne : -(d : F₀) * f₀.coeff d ≠ 0 := by
      have hd_ne0 : (d : F₀) ≠ 0 := fun h0 => hd ((CharP.cast_eq_zero_iff F₀ p d).mp h0)
      have hlc_ne0 : f₀.coeff d ≠ 0 := by
        rw [← hf₀_deg]
        exact leadingCoeff_ne_zero.mpr fun h0 => by
          rw [h0, natDegree_zero] at hf₀_deg
          omega
      exact mul_ne_zero (neg_ne_zero.mpr hd_ne0) hlc_ne0
    rw [sum_addChar_mul_left_eq_zero (traceAddChar_ne_one p F₀) hcoef_ne, mul_zero]
  -- Phase 3: factor the degree-`(d - 1)` `L`-polynomial and amplify Stepanov by pole blowup.
  obtain ⟨α_vec, _, hpower_sum⟩ :=
    exists_frobenius_roots_of_finite_L_poly (D := d - 1)
      (monicDegSum Φ) S_seq hM0 hM_vanish hS_rec
  let q₀ := Fintype.card F₀
  have hq₀_ge2 : 2 ≤ q₀ := Fintype.one_lt_card
  let m₀ : ℕ := 2 * (16 * p ^ 2 * d ^ 2 + 1)
  have hpow_bound : ∀ m : ℕ, m₀ ≤ m →
      ‖∑ i : Fin (d - 1), α_vec i ^ m‖ ≤ (18 * (p : ℝ) * (d : ℝ) ^ 2) * (Real.sqrt q₀) ^ m := by
    intro m hm
    have hm1 : 1 ≤ m := by
      dsimp only [m₀] at hm
      omega
    rw [← norm_neg, ← hpower_sum m hm1]
    let E_m := GaloisField p (r * m)
    let _ : Fintype E_m := Fintype.ofFinite E_m
    let σ_m : E_m →ₐ[ZMod p] K_alg := galoisFieldLift p r m
    obtain ⟨hcard_Em, hsub_F_Em⟩ := galoisField_ext_embed_props (p := p) hr_pos hm1
    let liftCoeff (c : F₀) : E_m := (hsub_F_Em c).choose
    have hlift_spec : ∀ c : F₀, σ_m (liftCoeff c) = ι₀ c := fun c => (hsub_F_Em c).choose_spec
    let f_m : E_m[X] := ∑ k ∈ f₀.support, C (liftCoeff (f₀.coeff k)) * X ^ k
    have hfm_map : f_m.map σ_m.toRingHom = f₀.map ι₀ := by
      dsimp only [f_m]
      conv_rhs => rw [f₀.as_sum_support_C_mul_X_pow]
      rw [Polynomial.map_sum, Polynomial.map_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Polynomial.map_mul, map_C, Polynomial.map_pow, map_X, Polynomial.map_mul, map_C,
        Polynomial.map_pow, map_X]
      change C (σ_m (liftCoeff (f₀.coeff k))) * X ^ k = C (ι₀ (f₀.coeff k)) * X ^ k
      rw [hlift_spec]
    have hfm_deg : f_m.natDegree = d := by
      rw [← natDegree_map_eq_of_injective σ_m.injective, hfm_map,
        natDegree_map_eq_of_injective ι₀.injective, hf₀_deg]
    have hS_eq_sum : S_seq m = ∑ x : E_m, traceAddChar p E_m (f_m.eval x) := by
      have hS := hS_ext m hm1 (fun x => f_m.eval x) (fun x _ => by
        dsimp only [θ_P]
        rw [← hfm_map]
        exact (Polynomial.eval_map_apply σ_m.toRingHom x).symm)
      simpa only [Bool.true_eq_false, false_and, ↓reduceIte] using hS
    have hlarge_m : 16 * p ^ 2 * f_m.natDegree ^ 2 ≤ Nat.sqrt (Fintype.card E_m) := by
      rw [hfm_deg, hcard_Em]
      exact le_sqrt_pow_of_two_mul_le hq₀_ge2 (by
        dsimp only [m₀] at hm
        omega)
    rw [hS_eq_sum]
    have hstep := stepanov_poly_trace_sum_le E_m f_m (hfm_deg ▸ by omega) (hfm_deg ▸ hd) hlarge_m
    have hsqrt_pow : Real.sqrt (Fintype.card E_m) = (Real.sqrt q₀) ^ m := by
      rw [hcard_Em, Nat.cast_pow, Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity),
        ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt (Nat.cast_nonneg q₀)]
    rwa [hfm_deg, hsqrt_pow] at hstep
  have hsqrt_pos : 0 < Real.sqrt q₀ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hall_le := pole_blowup_norm_le α_vec hsqrt_pos hpow_bound
  -- Phase 4: specialize at `m = 1` to conclude `‖∑ y : F₀, traceAddChar p F₀ (f₀.eval y)‖ ≤ D √q₀`.
  have hS1_eq : S_seq 1 = ∑ y : F₀, traceAddChar p F₀ (f₀.eval y) := by
    have h1 := hS_rec 1 le_rfl
    have hIco1 : Ico 1 (1 + 1) = {1} := by decide
    rw [hIco1, sum_singleton, Nat.sub_self, Nat.cast_one, one_mul, hM0, mul_one] at h1
    rw [← h1]
    simp only [monicDegSum, monicDegFinset, sum_map, monicOfTupleEmb, Function.Embedding.coeFn_mk]
    refine Fintype.sum_equiv ((Equiv.funUnique (Fin 1) F₀).trans (Equiv.neg F₀)) _ _ fun c => ?_
    simp only [Equiv.trans_apply, Equiv.funUnique_apply, Equiv.neg_apply]
    obtain ⟨s_F, hs_F, hΦ_c⟩ := hΦ_spec' (monicOfTuple 1 c) (monicOfTuple_monic 1 c)
    rw [hΦ_c]
    congr 1
    apply ι₀.injective
    have hlin_eq : (monicOfTuple 1 c).map ι₀ = X - C (ι₀ (-c 0)) := by
      have hc0_eq : monicOfTuple 1 c = X + C (c 0) := by
        dsimp only [monicOfTuple]
        rw [pow_one, Fin.sum_univ_one, Fin.val_zero, pow_zero, mul_one]
      rw [hc0_eq, Polynomial.map_add, map_X, map_C, map_neg, C_neg, sub_neg_eq_add]
    rw [hs_F, hlin_eq, roots_X_sub_C, Multiset.map_singleton, Multiset.sum_singleton]
    exact Polynomial.eval_map_apply ι₀ (-c 0)
  rw [← hS1_eq, hpower_sum 1 le_rfl, norm_neg]
  calc ‖∑ i : Fin (d - 1), α_vec i ^ 1‖
      ≤ ∑ i : Fin (d - 1), ‖α_vec i ^ 1‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin (d - 1), Real.sqrt q₀ := sum_le_sum fun i _ => by
        rw [pow_one]
        exact hall_le i
    _ = ((d - 1 : ℕ) : ℝ) * Real.sqrt q₀ := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Full Artin–Schreier Weil / Carlitz–Uchiyama dichotomy over every finite field `F` (handling
`p ∣ f.natDegree`). -/
theorem norm_sum_traceAddChar_eval_dichotomy
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (f : F[X]) :
    ((∀ (h : F[X]) (c : F), f ≠ h ^ p - h + C c) →
      ‖∑ x : F, traceAddChar p F (f.eval x)‖ ≤
        ((f.natDegree - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F)) ∧
    ((∃ (h : F[X]) (c : F), f = h ^ p - h + C c) →
      ‖∑ x : F, traceAddChar p F (f.eval x)‖ = (Fintype.card F : ℝ)) := by
  have hp_prime : p.Prime := Fact.out
  have hcharF : CharP F p := (Algebra.charP_iff (ZMod p) F p).mp (ZMod.charP p)
  have hp_eq_ringChar : p = ringChar F := CharP.eq F hcharF (ringChar.charP F)
  have htrace_as : ∀ y : F, Algebra.trace (ZMod p) F (y ^ p - y) = 0 := trace_pow_sub_self p F
  refine ⟨?_, ?_⟩
  · suffices hgen : ∀ (n : ℕ) (g : F[X]), g.natDegree = n →
        (∀ (h : F[X]) (c : F), g ≠ h ^ p - h + C c) →
        ‖∑ x : F, traceAddChar p F (g.eval x)‖ ≤
          ((n - 1 : ℕ) : ℝ) * Real.sqrt (Fintype.card F) from
      hgen f.natDegree f rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro g hgn hnot_as
      by_cases hn0 : n = 0
      · subst hn0
        exfalso
        apply hnot_as 0 (g.coeff 0)
        rw [zero_pow hp_prime.ne_zero, sub_zero, zero_add]
        exact eq_C_of_natDegree_eq_zero hgn
      · by_cases hdvd : p ∣ n
        · obtain ⟨k, rfl⟩ := hdvd
          have hk_pos : 1 ≤ k := by
            rcases k with _ | k
            · simp at hn0
            · exact Nat.succ_pos k
          -- Reduce leading term `g.leadingCoeff * X ^ (p * k)` via `h_step ^ p - h_step`.
          let r := Module.finrank (ZMod p) F
          obtain ⟨hcard_F, hr_pos⟩ := card_eq_pow_finrank_and_pos p F
          let b : F := g.leadingCoeff ^ (p ^ (r - 1))
          have hb_pow : b ^ p = g.leadingCoeff := by
            dsimp only [b]
            rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hr_pos, ← hcard_F,
              FiniteField.pow_card]
          let h_step : F[X] := C b * X ^ k
          let g_red : F[X] := g - (h_step ^ p - h_step)
          have hh_pow : h_step ^ p = C g.leadingCoeff * X ^ (p * k) := by
            dsimp only [h_step]
            rw [mul_pow, ← C_pow, hb_pow, ← pow_mul, mul_comm k p]
          have hg_red_lt : g_red.natDegree < p * k := by
            have hdiff_lt : (g - C g.leadingCoeff * X ^ (p * k)).natDegree < p * k := by
              have herase : g.eraseLead = g - C g.leadingCoeff * X ^ (p * k) :=
                eq_sub_of_add_eq (hgn ▸ eraseLead_add_C_mul_X_pow g)
              rw [← herase]
              rcases eraseLead_natDegree_lt_or_eraseLead_eq_zero g with hlt | h0
              · exact hgn ▸ hlt
              · rw [h0, natDegree_zero]
                positivity
            have hg_red_eq : g_red = (g - C g.leadingCoeff * X ^ (p * k)) + h_step := by
              dsimp only [g_red]
              rw [hh_pow]
              ring
            have hh_lt : h_step.natDegree < p * k :=
              (natDegree_C_mul_X_pow_le b k).trans_lt
                (calc k = 1 * k := (one_mul k).symm
                  _ < p * k := Nat.mul_lt_mul_of_pos_right hp_prime.one_lt hk_pos)
            rw [hg_red_eq]
            exact (natDegree_add_le _ _).trans_lt (max_lt hdiff_lt hh_lt)
          have hg_red_not_as : ∀ (h' : F[X]) (c : F), g_red ≠ h' ^ p - h' + C c := by
            intro h' c heq
            apply hnot_as (h' + h_step) c
            have hadd_p : (h' + h_step) ^ p = h' ^ p + h_step ^ p :=
              add_pow_char h' h_step p
            dsimp only [g_red] at heq
            linear_combination heq - hadd_p
          have hsum_eq : (∑ x : F, traceAddChar p F (g.eval x)) =
              ∑ x : F, traceAddChar p F (g_red.eval x) := by
            refine sum_congr rfl fun x _ => ?_
            have htr_diff : Algebra.trace (ZMod p) F (g.eval x - g_red.eval x) = 0 := by
              have hdiff : g.eval x - g_red.eval x = (h_step.eval x) ^ p - h_step.eval x := by
                dsimp only [g_red]
                simp only [eval_sub, eval_pow]
                ring
              rw [hdiff]
              exact htrace_as (h_step.eval x)
            rw [map_sub, sub_eq_zero] at htr_diff
            dsimp only [traceAddChar]
            simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, htr_diff]
          rw [hsum_eq]
          have hih := ih g_red.natDegree hg_red_lt g_red rfl hg_red_not_as
          have hsub_le : ((g_red.natDegree - 1 : ℕ) : ℝ) ≤ ((p * k - 1 : ℕ) : ℝ) := by
            exact_mod_cast Nat.sub_le_sub_right hg_red_lt.le 1
          exact hih.trans (mul_le_mul_of_nonneg_right hsub_le (Real.sqrt_nonneg _))
        · rw [← hgn]
          exact norm_sum_addChar_eval_le F (traceAddChar_ne_one p F) g
            (hp_eq_ringChar ▸ hgn.symm ▸ hdvd)
  · rintro ⟨h, c, rfl⟩
    have hconst : ∀ x : F,
        traceAddChar p F ((h ^ p - h + C c).eval x) = traceAddChar p F c := by
      intro x
      simp only [eval_add, eval_sub, eval_pow, eval_C]
      rw [(traceAddChar p F).map_add_eq_mul]
      have h1 : traceAddChar p F ((h.eval x) ^ p - h.eval x) = 1 := by
        dsimp only [traceAddChar]
        simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe]
        rw [htrace_as, ZMod.stdAddChar.map_zero_eq_one]
      rw [h1, one_mul]
    simp_rw [hconst]
    rw [sum_const, card_univ, nsmul_eq_mul, norm_mul, Complex.norm_natCast,
      addChar_norm_one, mul_one]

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
  let hfin4 : Fintype F4 := Fintype.ofFinite F4
  have hcard4 : @Fintype.card F4 hfin4 = 4 := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 2 2 (by decide)
  have hchar2 : CharP F4 2 := (Algebra.charP_iff (ZMod 2) F4 2).mp (ZMod.charP 2)
  refine ⟨F4, inferInstance, hfin4, hcard4, ?_⟩
  let instFin4 : Fintype F4 := hfin4
  -- Phase 1: pick `ω ∈ 𝔽₄ \ {0, 1}`, so `ω ^ 2 + ω + 1 = 0`.
  have hex_ω : ∃ ω : F4, ω ≠ 0 ∧ ω ≠ 1 := by
    have hcard_gt2 : #({0, 1} : Finset F4) < #(univ : Finset F4) := by
      rw [card_univ, hcard4]
      exact (card_insert_le (0 : F4) {1}).trans_lt (by simp)
    obtain ⟨ω, _, hnot⟩ := exists_mem_notMem_of_card_lt_card hcard_gt2
    simp only [mem_insert, mem_singleton, not_or] at hnot
    exact ⟨ω, hnot.1, hnot.2⟩
  obtain ⟨ω, hω0, hω1⟩ := hex_ω
  have hω_quad : ω ^ 2 + ω + 1 = 0 := by
    have hpow4 : ω ^ 4 - ω = 0 := sub_eq_zero.mpr (hcard4 ▸ FiniteField.pow_card ω)
    have hfac : ω * (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 4 - ω := by ring
    rw [← hfac] at hpow4
    exact ((mul_eq_zero.mp hpow4).resolve_left
      (mul_ne_zero hω0 (sub_ne_zero.mpr hω1)))
  have hω2_ne0 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  have hω2_ne1 : ω ^ 2 ≠ 1 := by
    intro h1
    rw [h1] at hω_quad
    have h20 : (1 : F4) + 1 = 0 := by
      rw [one_add_one_eq_two]
      exact CharP.cast_eq_zero F4 2
    have hω_zero : ω = 0 := by linear_combination hω_quad - h20
    exact hω0 hω_zero
  -- Phase 2: show `f = ω² X² + X` is not of Artin–Schreier form `h² - h + c`.
  let ψ : AddChar F4 ℂ := (traceAddChar 2 F4).mulShift (ω ^ 2)
  have hψ_ne1 : ψ ≠ 1 :=
    (AddChar.IsPrimitive.of_ne_one (traceAddChar_ne_one 2 F4)) hω2_ne0
  let f : F4[X] := C (ω ^ 2) * X ^ 2 + X
  have hf_deg : f.natDegree = 2 := by
    dsimp only [f]
    compute_degree!
  have hf_not_as : ∀ (h : F4[X]) (c : F4), f ≠ h ^ 2 - h + C c := by
    intro h c heq
    by_cases hh0 : h = 0
    · subst hh0
      have hc2 := congrArg (fun P : F4[X] => P.coeff 2) heq
      dsimp only [f] at hc2
      rw [zero_pow (by decide : 2 ≠ 0), sub_zero, zero_add, coeff_add, coeff_C_mul, coeff_X_pow,
        ite_eq_left rfl, mul_one, coeff_X, ite_eq_right (by decide), add_zero, coeff_C,
        ite_eq_right (by decide)] at hc2
      exact hω2_ne0 hc2
    · by_cases hh_deg0 : h.natDegree = 0
      · obtain ⟨a, rfl⟩ := natDegree_eq_zero.mp hh_deg0
        have hc2 := congrArg (fun P : F4[X] => P.coeff 2) heq
        dsimp only [f] at hc2
        rw [← C_pow, ← C_sub, ← C_add, coeff_add, coeff_C_mul, coeff_X_pow, ite_eq_left rfl,
          mul_one, coeff_X, ite_eq_right (by decide), add_zero, coeff_C,
          ite_eq_right (by decide)] at hc2
        exact hω2_ne0 hc2
      · have hh_pos : 1 ≤ h.natDegree := by omega
        have hrhs_deg : (h ^ 2 - h + C c).natDegree = 2 * h.natDegree := by
          have hp2_deg : (h ^ 2).natDegree = 2 * h.natDegree :=
            natDegree_pow' (by simp [leadingCoeff_eq_zero.not.mpr hh0])
          have hsub_deg : (h ^ 2 - h).natDegree = 2 * h.natDegree := by
            rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt
              (by
                rw [natDegree_neg, hp2_deg]
                omega), hp2_deg]
          rw [natDegree_add_eq_left_of_natDegree_lt
            (by
              rw [hsub_deg]
              exact natDegree_C c ▸ by omega), hsub_deg]
        have hh_deg1 : h.natDegree = 1 := by
          have := congrArg natDegree heq
          rw [hf_deg, hrhs_deg] at this
          omega
        have hh_expand : h = C (h.coeff 1) * X + C (h.coeff 0) :=
          eq_X_add_C_of_natDegree_le_one hh_deg1.le
        have hh2_eq : h ^ 2 = C (h.coeff 1 ^ 2) * X ^ 2 + C (h.coeff 0 ^ 2) := by
          conv_lhs => rw [hh_expand]
          rw [add_pow_char _ _ 2, mul_pow, ← C_pow, ← C_pow]
        have hc1_eq : h.coeff 1 = 1 := by
          have hc1 := congrArg (fun P : F4[X] => P.coeff 1) heq
          rw [hh2_eq] at hc1
          dsimp only [f] at hc1
          have hc1_lhs : (C (ω ^ 2) * X ^ 2 + X).coeff 1 = 1 := by
            rw [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X_one]
            simp
          have hc1_rhs :
              (C (h.coeff 1 ^ 2) * X ^ 2 + C (h.coeff 0 ^ 2) - h + C c).coeff 1 = -h.coeff 1 := by
            rw [coeff_add, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_C]
            simp
          rw [hc1_lhs, hc1_rhs] at hc1
          have h2x : -(h.coeff 1) = h.coeff 1 := by
            have h20 : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
            linear_combination -h20 * h.coeff 1
          rw [h2x] at hc1
          exact hc1.symm
        have hc2_eq : ω ^ 2 = h.coeff 1 ^ 2 := by
          have hc2 := congrArg (fun P : F4[X] => P.coeff 2) heq
          rw [hh2_eq] at hc2
          dsimp only [f] at hc2
          have h_c2 : h.coeff 2 = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
          have hc2_lhs : (C (ω ^ 2) * X ^ 2 + X).coeff 2 = ω ^ 2 := by
            rw [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X]
            simp
          have hc2_rhs :
              (C (h.coeff 1 ^ 2) * X ^ 2 + C (h.coeff 0 ^ 2) - h + C c).coeff 2 =
                h.coeff 1 ^ 2 := by
            rw [coeff_add, coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_C, h_c2]
            simp
          rw [hc2_lhs, hc2_rhs] at hc2
          exact hc2
        rw [hc1_eq, one_pow] at hc2_eq
        exact hω2_ne1 hc2_eq
  -- Phase 3: `ω² * f(x) = (ω² x)² - (ω² x)` has zero trace for all `x ∈ 𝔽₄`, so the sum is `4`.
  have hsum_4 : ‖∑ x : F4, ψ (f.eval x)‖ = 4 := by
    have hval1 : ∀ x : F4, ψ (f.eval x) = 1 := by
      intro x
      dsimp only [ψ, f]
      rw [AddChar.mulShift_apply]
      have hid : ω ^ 2 * (C (ω ^ 2) * X ^ 2 + X).eval x = (ω ^ 2 * x) ^ 2 - (ω ^ 2 * x) := by
        simp only [eval_add, eval_mul, eval_C, eval_X_pow, eval_X]
        have hω4 : ω ^ 2 * ω ^ 2 = ω := by
          have h : (ω ^ 2 + ω + 1) * (ω - 1) = 0 := by rw [hω_quad, zero_mul]
          have hω3 : ω ^ 3 = 1 := by linear_combination h
          calc ω ^ 2 * ω ^ 2 = ω ^ 3 * ω := by ring
            _ = 1 * ω := by rw [hω3]
            _ = ω := one_mul ω
        have h20 : (2 : F4) = 0 := CharP.cast_eq_zero F4 2
        calc ω ^ 2 * (ω ^ 2 * x ^ 2 + x)
            = (ω ^ 2 * ω ^ 2) * x ^ 2 + ω ^ 2 * x := by ring
          _ = ω * x ^ 2 + ω ^ 2 * x := by rw [hω4]
          _ = (ω ^ 2) ^ 2 * x ^ 2 + ω ^ 2 * x := by rw [sq (ω ^ 2), hω4]
          _ = (ω ^ 2 * x) ^ 2 - (ω ^ 2 * x) := by linear_combination h20 * (ω ^ 2 * x)
      rw [hid]
      have htr0 : Algebra.trace (ZMod 2) F4 ((ω ^ 2 * x) ^ 2 - (ω ^ 2 * x)) = 0 :=
        trace_pow_sub_self 2 F4 (ω ^ 2 * x)
      dsimp only [traceAddChar]
      simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe, htr0,
        ZMod.stdAddChar.map_zero_eq_one]
    simp_rw [hval1]
    rw [sum_const, card_univ, hcard4, nsmul_eq_mul, mul_one]
    norm_num
  exact ⟨ψ, f, hψ_ne1, hf_deg, hf_not_as, hsum_4⟩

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
  have hringChar2 : ringChar F = 2 := CharP.eq F (ringChar.charP F) hchar2
  obtain ⟨f, hf_def⟩ : ∃ f : F[X], f = dualBchPoly c := ⟨_, rfl⟩
  rw [← hf_def]
  -- Phase 1: compute the exact odd degree `f.natDegree = 2 * j_max + 1 ≤ 2 * t - 1`.
  let nzJ : Finset (Fin t) := univ.filter fun j => c j ≠ 0
  obtain ⟨j₀, hj₀⟩ := hc
  have hnz_ne : nzJ.Nonempty := ⟨j₀, mem_filter.mpr ⟨mem_univ j₀, hj₀⟩⟩
  obtain ⟨j_max, hj_max_mem, hj_max_ge⟩ := exists_max_image nzJ Fin.val hnz_ne
  have hcj_max : c j_max ≠ 0 := (mem_filter.mp hj_max_mem).2
  have hf_deg : f.natDegree = 2 * j_max.val + 1 := by
    have hf_nz : f = ∑ j ∈ nzJ, C (c j) * X ^ (2 * j.val + 1) := by
      rw [hf_def]
      dsimp only [dualBchPoly]
      rw [← sum_subset (subset_univ nzJ)]
      intro j _ hj_not
      have hcj0 : c j = 0 := by simpa [nzJ] using hj_not
      rw [hcj0, map_zero, zero_mul]
    rw [hf_nz, ← add_sum_erase nzJ _ hj_max_mem]
    have htop_deg : (C (c j_max) * X ^ (2 * j_max.val + 1)).natDegree = 2 * j_max.val + 1 := by
      rw [C_mul_X_pow_eq_monomial, natDegree_monomial, ite_eq_right hcj_max]
    have hrest_lt :
        (∑ j ∈ nzJ.erase j_max, C (c j) * X ^ (2 * j.val + 1)).natDegree <
          (C (c j_max) * X ^ (2 * j_max.val + 1)).natDegree := by
      rw [htop_deg]
      have hterm_lt : ∀ j ∈ nzJ.erase j_max,
          (C (c j) * X ^ (2 * j.val + 1)).natDegree < 2 * j_max.val + 1 := by
        intro j hj
        have hj_ne : j ≠ j_max := (mem_erase.mp hj).1
        have hj_le : j.val ≤ j_max.val := hj_max_ge j (mem_erase.mp hj).2
        have hj_lt : j.val < j_max.val := lt_of_le_of_ne hj_le (Fin.val_inj.mp.mt hj_ne)
        nat_degree
      exact natDegree_sum_lt _ _ (by omega) hterm_lt
    rw [natDegree_add_eq_left_of_natDegree_lt hrest_lt, htop_deg]
  have hd_not_dvd : ¬ ringChar F ∣ f.natDegree := by
    rw [hringChar2, hf_deg]
    omega
  have hd_sub_le : f.natDegree - 1 ≤ 2 * (t - 1) := by
    have := j_max.isLt
    omega
  -- Phase 2: express `∑ x : F, traceAddChar 2 F (f.eval x) = 2 ^ r - 2 * #W_set` and apply Weil.
  have hf_zero : f.eval 0 = 0 := by
    rw [hf_def]
    dsimp only [dualBchPoly]
    rw [← coe_evalRingHom, map_sum (evalRingHom 0)]
    refine sum_eq_zero fun j _ => ?_
    rw [coe_evalRingHom, eval_mul, eval_X_pow, zero_pow (by omega), mul_zero]
  let W_set : Finset F :=
    univ.filter fun x : F => x ≠ 0 ∧ Algebra.trace (ZMod 2) F (f.eval x) ≠ 0
  have hW_def : W_set =
      univ.filter fun x : F => x ≠ 0 ∧ Algebra.trace (ZMod 2) F (f.eval x) ≠ 0 := rfl
  change ((#W_set : ℤ) - (2 ^ (r - 1) : ℤ)) ^ 2 ≤ ((t - 1 : ℤ) ^ 2) * (2 ^ r : ℤ)
  have hchar_val : ∀ x : F,
      traceAddChar 2 F (f.eval x) = if x ∈ W_set then -1 else 1 := by
    intro x
    dsimp only [traceAddChar]
    simp only [AddChar.compAddMonoidHom_apply, LinearMap.toAddMonoidHom_coe]
    by_cases hx0 : x = 0
    · subst hx0
      have hnot : (0 : F) ∉ W_set := by
        rw [hW_def]
        simp
      rw [ite_eq_right hnot, hf_zero, map_zero, ZMod.stdAddChar.map_zero_eq_one]
    · by_cases htr : Algebra.trace (ZMod 2) F (f.eval x) = 0
      · have hnot : x ∉ W_set := by
          rw [hW_def]
          simp [htr]
        rw [ite_eq_right hnot, htr, ZMod.stdAddChar.map_zero_eq_one]
      · have hmem : x ∈ W_set := by
          rw [hW_def]
          exact mem_filter.mpr ⟨mem_univ x, hx0, htr⟩
        have htr1 : Algebra.trace (ZMod 2) F (f.eval x) = 1 := by
          have hv := (Algebra.trace (ZMod 2) F (f.eval x)).val_lt
          have hcases : (Algebra.trace (ZMod 2) F (f.eval x)).val = 0 ∨
              (Algebra.trace (ZMod 2) F (f.eval x)).val = 1 := by omega
          rcases hcases with hv0 | hv1
          · exact absurd ((ZMod.val_eq_zero _).mp hv0) htr
          · rw [← ZMod.natCast_zmod_val (Algebra.trace (ZMod 2) F (f.eval x)), hv1, Nat.cast_one]
        have hstd1 : ZMod.stdAddChar (1 : ZMod 2) = -1 := by
          simpa [mul_assoc, mul_div_cancel_left₀ _ (two_ne_zero : (2 : ℂ) ≠ 0),
            Complex.exp_pi_mul_I] using ZMod.stdAddChar_coe (N := 2) (1 : ℤ)
        rw [ite_eq_left hmem, htr1, hstd1]
  have hsum_eq_wt :
      (∑ x : F, traceAddChar 2 F (f.eval x)) =
        (((2 ^ r : ℤ) - 2 * (#W_set : ℤ) : ℤ) : ℂ) := by
    simp_rw [hchar_val]
    rw [sum_ite, filter_mem_eq_inter, univ_inter, sum_const, sum_const, nsmul_eq_mul,
      nsmul_eq_mul, mul_one]
    have hcomp : #(univ.filter fun x : F => x ∉ W_set) = Fintype.card F - #W_set := by
      have htot := card_filter_add_card_filter_not (s := (univ : Finset F)) (p := (· ∈ W_set))
      have h1 : univ.filter (· ∈ W_set) = W_set := by
        ext x
        simp
      rw [h1, card_univ] at htot
      omega
    have hle : #W_set ≤ 2 ^ r := hcard ▸ card_le_univ W_set
    rw [hcomp, hcard, Nat.cast_sub hle]
    push_cast
    ring
  have hcu := norm_sum_addChar_eval_le F (traceAddChar_ne_one 2 F) f hd_not_dvd
  rw [hsum_eq_wt, hcard, Complex.norm_intCast] at hcu
  have hsub_pow : (2 ^ r : ℤ) = 2 * (2 ^ (r - 1) : ℤ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hr, pow_succ']
  have habs_le : (2 : ℝ) * |((#W_set : ℤ) - (2 ^ (r - 1) : ℤ) : ℝ)| ≤
      (2 : ℝ) * ((t - 1 : ℕ) : ℝ) * Real.sqrt ((2 ^ r : ℕ) : ℝ) := by
    have heq_abs :
        |(((2 ^ r : ℤ) - 2 * (#W_set : ℤ) : ℤ) : ℝ)| =
          (2 : ℝ) * |((#W_set : ℤ) - (2 ^ (r - 1) : ℤ) : ℝ)| := by
      have hrew : (((2 ^ r : ℤ) - 2 * (#W_set : ℤ) : ℤ) : ℝ) =
          -(2 : ℝ) * ((#W_set : ℤ) - (2 ^ (r - 1) : ℤ) : ℝ) := by
        have hsubZ : ((2 ^ r : ℤ) - 2 * (#W_set : ℤ)) =
            -2 * ((#W_set : ℤ) - (2 ^ (r - 1) : ℤ)) := by
          rw [hsub_pow]
          ring
        exact_mod_cast hsubZ
      rw [hrew, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rw [← heq_abs]
    have hd_cast : ((f.natDegree - 1 : ℕ) : ℝ) ≤ (2 : ℝ) * ((t - 1 : ℕ) : ℝ) := by
      exact_mod_cast hd_sub_le
    exact hcu.trans (mul_le_mul_of_nonneg_right hd_cast (Real.sqrt_nonneg _))
  have habs_half : |((#W_set : ℤ) - (2 ^ (r - 1) : ℤ) : ℝ)| ≤
      ((t - 1 : ℕ) : ℝ) * Real.sqrt ((2 ^ r : ℕ) : ℝ) := by linarith
  have hsq_real :
      (((#W_set : ℤ) - (2 ^ (r - 1) : ℤ) : ℝ)) ^ 2 ≤
        (((t - 1 : ℕ) : ℝ) ^ 2) * ((2 ^ r : ℕ) : ℝ) := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) habs_half 2
    rw [sq_abs, mul_pow, Real.sq_sqrt (by positivity)] at h1
    exact h1
  have ht_sub : ((t - 1 : ℕ) : ℤ) = (t : ℤ) - 1 := by omega
  have hcast_final :
      (((((#W_set : ℤ) - (2 ^ (r - 1) : ℤ)) ^ 2 : ℤ) : ℝ)) ≤
        (((((t : ℤ) - 1) ^ 2 * (2 ^ r : ℤ) : ℤ) : ℝ)) := by
    rw [← ht_sub]
    simpa only [Int.cast_pow, Int.cast_sub, Int.cast_natCast, Int.cast_mul, Int.cast_ofNat,
      Nat.cast_pow, Nat.cast_ofNat] using hsq_real
  exact Int.cast_le.mp hcast_final

end Cslib.NumberTheory
