/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Nat.Totient

import CslibFrontier.Foundations.Algebra.BigOperators.OneSubProd
import CslibFrontier.Foundations.NumberTheory.Mertens
import CslibFrontier.Tactic.FinsetCard
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.ZetaValues

/-!
# Elementary Prime-Factor Density Bounds for Euler's Totient

This module establishes elementary analytic bounds on Euler's totient function `Nat.totient` and
prime-factor reciprocal products:

* `Cslib.ForMathlib.NumberTheory.prod_primeFactors_one_sub_sq_inv_ge`: for every `q : ℕ`,
  `6 / Real.pi ^ 2 ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2)`, via the Euler product for
  `ζ(2) = π² / 6`.
* `Cslib.ForMathlib.NumberTheory.totient_real_eq_mul_prod_factors`: real-valued Euler product
  `(Nat.totient q : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)`.
* `Cslib.ForMathlib.NumberTheory.one_sub_inv_le_prod_primeFactors_gt`: large-prime product bound
  `1 - c⁻¹ ≤ ∏ p ∈ q.primeFactors.filter (¬ (p ≤ ln q)), (1 - p⁻¹)` for `c ≤ ln ln q`.
* `Cslib.ForMathlib.NumberTheory.inv_four_log_log_le_totient_div`: for every `q ≥ 25`,
  `1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q`.

## References

* [BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13 (p. 9).
-/

public section

noncomputable section

namespace Cslib.ForMathlib.NumberTheory

open scoped BigOperators

section EulerProductBound

private def invSqHom : ℕ →*₀ ℝ where
  toFun n := ((n : ℝ)⁻¹) ^ 2
  map_zero' := by simp
  map_one' := by simp
  map_mul' m n := by push_cast; ring

/-- For every `q : ℕ`, `∏ p ∈ q.primeFactors, (1 - p⁻²) ≥ 6 / π²` (the Euler product of
`ζ(2)⁻¹`, [BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13, p. 9). -/
theorem prod_primeFactors_one_sub_sq_inv_ge (q : ℕ) :
    6 / Real.pi ^ 2 ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2) := by
  have hlt {p : ℕ} (hp : p.Prime) : ((p : ℝ)⁻¹) ^ 2 < 1 :=
    pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)) two_ne_zero
  have hsub : q.primeFactors ⊆ (q + 1).primesBelow := fun p hp ↦
    Nat.mem_primesBelow.mpr ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero fun h0 ↦ by
      simp [h0] at hp) (Nat.dvd_of_mem_primeFactors hp)), Nat.prime_of_mem_primeFactors hp⟩
  have hprod_le :
      ∏ p ∈ (q + 1).primesBelow, (1 - (p : ℝ)⁻¹ ^ 2) ≤
        ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹ ^ 2) :=
    Finset.prod_le_prod_of_subset_of_le_one₀ hsub
      (fun p hp ↦ sub_nonneg.mpr (hlt (Nat.prime_of_mem_primesBelow hp)).le)
      (fun _ _ _ ↦ sub_le_self _ (by positivity))
  have hpos : 0 < ∏ p ∈ (q + 1).primesBelow, (1 - (p : ℝ)⁻¹ ^ 2) :=
    Finset.prod_pos fun p hp ↦ sub_pos.mpr (hlt (Nat.prime_of_mem_primesBelow hp))
  have hnorm : ∀ {p : ℕ}, p.Prime → ‖(invSqHom : ℕ →* ℝ) p‖ < 1 := fun {p} hp ↦ by
    simpa [invSqHom, Real.norm_of_nonneg (sq_nonneg _)] using hlt hp
  have hinv_le : (∏ p ∈ (q + 1).primesBelow, (1 - (p : ℝ)⁻¹ ^ 2))⁻¹ ≤ Real.pi ^ 2 / 6 := by
    rw [← Finset.prod_inv_distrib]
    change ∏ p ∈ (q + 1).primesBelow, (1 - (invSqHom : ℕ →* ℝ) p)⁻¹ ≤ _
    rw [(EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
      hnorm (q + 1)).2.tsum_eq.symm, ← hasSum_zeta_two.tsum_eq]
    refine ((hasSum_zeta_two.summable.subtype _).congr fun m ↦ ?_).tsum_le_tsum_of_inj
      Subtype.val Subtype.val_injective (fun _ _ ↦ by positivity) (fun m ↦ by
        simp [invSqHom, inv_pow, one_div]) hasSum_zeta_two.summable
    simp [invSqHom, inv_pow, one_div]
  refine le_trans ?_ hprod_le
  rw [← inv_le_inv₀ hpos (by positivity)]
  simpa [inv_div] using hinv_le

/-- Explicit rational comparison `3 / 5 < 6 / π²`. -/
theorem three_fifths_lt_six_div_pi_sq : (3 / 5 : ℝ) < 6 / Real.pi ^ 2 := by
  have hpi : Real.pi ^ 2 < 10 := by nlinarith [Real.pi_pos, Real.pi_lt_d2]
  rw [lt_div_iff₀ (sq_pos_of_pos Real.pi_pos)]
  linarith

end EulerProductBound

section TotientDensityBound

/-- Real-valued Euler product formula for `Nat.totient`. -/
theorem totient_real_eq_mul_prod_factors (q : ℕ) :
    (Nat.totient q : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
  simpa using congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors q)

/-- Every `q ≥ 3` has strictly positive iterated logarithm `0 < Real.log (Real.log q)`. -/
theorem log_log_pos_of_three_le {q : ℕ} (hq : 3 ≤ q) :
    0 < Real.log (Real.log (q : ℝ)) :=
  Real.log_pos <| (Real.lt_log_iff_exp_lt (by cast_linarith)).mpr <|
    by linarith [Real.exp_one_lt_d9, (show (3 : ℝ) ≤ q by exact_mod_cast hq)]

/-- For `q > 0` and `y > 1`, at most `ln q / ln y` prime factors of `q` exceed `y`. -/
private theorem card_primeFactors_gt_le {q : ℕ} (hq : 0 < q) {y : ℝ} (hy : 1 < y) :
    ((q.primeFactors.filter fun p : ℕ ↦ ¬ ((p : ℝ) ≤ y)).card : ℝ) ≤ Real.log q / Real.log y := by
  classical
  set S₂ := q.primeFactors.filter fun p : ℕ ↦ ¬ ((p : ℝ) ≤ y)
  have hdvd : (∏ p ∈ S₂, p) ∣ q :=
    (Finset.prod_dvd_prod_of_subset S₂ q.primeFactors id (Finset.filter_subset _ _)).trans
      (Nat.prod_primeFactors_dvd q)
  have hpow : y ^ S₂.card ≤ q := by
    calc y ^ S₂.card = ∏ _ ∈ S₂, y := by simp
      _ ≤ ∏ p ∈ S₂, (p : ℝ) := by
          gcongr with p hp
          exact (lt_of_not_ge (Finset.mem_filter.mp hp).2).le
      _ ≤ q := by rw [← Nat.cast_prod]; exact Nat.cast_le.mpr (Nat.le_of_dvd hq hdvd)
  have hlog : (S₂.card : ℝ) * Real.log y ≤ Real.log (q : ℝ) := by real_log [hpow]
  exact (le_div_iff₀ (Real.log_pos hy)).mpr hlog

/-- For `c ≥ 1` and `c ≤ ln ln q` (with `1 < ln q`), the prime factors of `q` exceeding `ln q`
contribute at least `1 - c⁻¹` to `∏ p ∣ q, (1 - p⁻¹)`. -/
theorem one_sub_inv_le_prod_primeFactors_gt {q : ℕ} (hq : 0 < q) {c : ℝ} (hc : 1 ≤ c)
    (hy : 1 < Real.log (q : ℝ)) (hloglog : c ≤ Real.log (Real.log (q : ℝ))) :
    1 - c⁻¹ ≤ ∏ p ∈ q.primeFactors.filter fun p : ℕ ↦ ¬ ((p : ℝ) ≤ Real.log (q : ℝ)),
      (1 - (p : ℝ)⁻¹) := by
  classical
  set y : ℝ := Real.log (q : ℝ)
  set S₂ := q.primeFactors.filter fun p : ℕ ↦ ¬ ((p : ℝ) ≤ y)
  have hy_inv_le : y⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hy.le
  have hterm : (1 - y⁻¹) ^ S₂.card ≤ ∏ p ∈ S₂, (1 - (p : ℝ)⁻¹) := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ sub_nonneg.mpr hy_inv_le)
      fun p hp ↦ sub_le_sub_left (inv_anti₀ (by linarith)
        (lt_of_not_ge (Finset.mem_filter.mp hp).2).le) 1
  have hbern : 1 - (S₂.card : ℝ) * y⁻¹ ≤ (1 - y⁻¹) ^ S₂.card := by
    simpa [sub_eq_add_neg, mul_neg] using
      one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -y⁻¹) S₂.card
  have hsub : (S₂.card : ℝ) * y⁻¹ ≤ c⁻¹ := by
    calc (S₂.card : ℝ) * y⁻¹
        ≤ (y / Real.log y) * y⁻¹ := by gcongr; exact card_primeFactors_gt_le hq hy
      _ = (Real.log y)⁻¹ := by field_simp [show y ≠ 0 by linarith]
      _ ≤ c⁻¹ := inv_anti₀ (by positivity) hloglog
  linarith

private lemma one_sub_inv_nonneg_of_pos {p : ℕ} (hp : 0 < p) : 0 ≤ 1 - (p : ℝ)⁻¹ :=
  sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp))

private lemma exp_nat_le_pow (n : ℕ) : Real.exp (n : ℝ) ≤ (68 / 25 : ℝ) ^ n := by
  rw [show (n : ℝ) = (n : ℕ) * (1 : ℝ) by ring, Real.exp_natCast_mul]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) n

private lemma exp_mul_le_factorial {n a : ℕ} (h : Real.exp ((a + 1 : ℕ) : ℝ) ≤ (n : ℝ)) :
    Real.exp ((a * n : ℕ) : ℝ) ≤ (Nat.factorial n : ℝ) := by
  have hterm := Real.pow_div_factorial_le_exp (x := (n : ℝ)) (Nat.cast_nonneg n) n
  have hstep : Real.exp (a : ℝ) * Real.exp 1 ≤ (n : ℝ) := by
    rwa [← Real.exp_add, ← Nat.cast_add_one]
  have hpow : Real.exp ((a * n : ℕ) : ℝ) * Real.exp (n : ℝ) ≤ (n : ℝ) ^ n := by
    calc Real.exp ((a * n : ℕ) : ℝ) * Real.exp (n : ℝ)
        = (Real.exp (a : ℝ) * Real.exp 1) ^ n := by
          rw [mul_pow, ← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add,
            ← Real.exp_add]
          congr 1; push_cast; ring
      _ ≤ (n : ℝ) ^ n := pow_le_pow_left₀ (by positivity) hstep n
  rw [div_le_iff₀ (by positivity)] at hterm
  exact le_of_mul_le_mul_right (hpow.trans (by linarith)) (Real.exp_pos n)

private lemma log_log_ge_of_exp_le {q r : ℕ} (hq : 0 < q) {m : ℝ}
    (hm_pos : 0 < m) (hm_le : Real.exp m ≤ (q : ℝ)) (hr : (68 / 25 : ℝ) ^ r ≤ m ^ 4) :
    (r : ℝ) ≤ 4 * Real.log (Real.log (q : ℝ)) := by
  have hm_log : m ≤ Real.log (q : ℝ) := (Real.le_log_iff_exp_le (by exact_mod_cast hq)).mpr hm_le
  have hlog4 := (Real.le_log_iff_exp_le (pow_pos (hm_pos.trans_le hm_log) 4)).mpr
    ((exp_nat_le_pow r).trans (hr.trans (pow_le_pow_left₀ hm_pos.le hm_log 4)))
  rwa [Real.log_pow] at hlog4

private lemma exp_neg_eleven_ninths_ge : (9 / 32 : ℝ) ≤ Real.exp (-11 / 9) := by
  have hexp11 : Real.exp 11 ≤ (32 / 9 : ℝ) ^ 9 := by
    rw [show (11 : ℝ) = (11 : ℕ) * (1 : ℝ) by ring, Real.exp_natCast_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos 1).le
      (by linarith [Real.exp_one_lt_d9] : Real.exp 1 ≤ 2.718281829) 11).trans (by norm_num)
  refine le_of_pow_le_pow_left₀ (by norm_num : 9 ≠ 0) (Real.exp_pos _).le ?_
  rw [← Real.exp_natCast_mul, show (9 : ℕ) * (-11 / 9 : ℝ) = -(11 : ℝ) by norm_num, Real.exp_neg,
    show (9 / 32 : ℝ) ^ 9 = ((32 / 9 : ℝ) ^ 9)⁻¹ by ring]
  exact inv_anti₀ (Real.exp_pos 11) hexp11

private lemma totient_div_ge_of_nine_le_log_log {q : ℕ} (hq : 3 ≤ q)
    (h9 : 9 ≤ Real.log (Real.log (q : ℝ))) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  classical
  set y : ℝ := Real.log (q : ℝ)
  have hloglog : 0 < Real.log y := log_log_pos_of_three_le hq
  have hy_gt : 1 < y := (Real.log_pos_iff (by positivity)).mp hloglog
  have hy2 : 2 ≤ y := (by linarith [Real.add_one_le_exp (9 : ℝ)] : (2 : ℝ) ≤ Real.exp 9).trans
    ((Real.le_log_iff_exp_le (by linarith)).mp h9)
  have hP_pos : 0 < ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ)⁻¹) := Finset.prod_pos fun p hp ↦
    sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast Nat.one_lt_of_mem_primesLE hp))
  have hmert := (abs_le.mp (Cslib.ForMathlib.NumberTheory.Mertens.mertens_third_log hy2)).1
  have herr : 5 / Real.log y ≤ 5 / 9 := div_le_div_of_nonneg_left (by norm_num) (by positivity) h9
  have hP_lb : Real.exp (-11 / 9) / Real.log y ≤ ∏ p ∈ Nat.primesLE ⌊y⌋₊, (1 - (p : ℝ)⁻¹) := by
    rw [← Real.exp_log hP_pos, ← Real.exp_log hloglog, ← Real.exp_sub]
    exact Real.exp_le_exp.mpr (by linarith [Real.eulerMascheroniConstant_lt_two_thirds])
  have hS₁ : Real.exp (-11 / 9) / Real.log y ≤
      ∏ p ∈ q.primeFactors.filter fun p : ℕ ↦ (p : ℝ) ≤ y, (1 - (p : ℝ)⁻¹) :=
    hP_lb.trans <| Finset.prod_le_prod_of_subset_of_le_one₀
      (fun p hp ↦ Nat.mem_primesLE.mpr ⟨Nat.le_floor (Finset.mem_filter.mp hp).2,
        Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1⟩)
      (fun p hp ↦ one_sub_inv_nonneg_of_pos (Nat.prime_of_mem_primesLE hp).pos)
      (fun _ _ _ ↦ sub_le_self _ (by positivity))
  have hS₂ := one_sub_inv_le_prod_primeFactors_gt (by omega) (by norm_num : (1 : ℝ) ≤ 9) hy_gt h9
  rw [totient_real_eq_mul_prod_factors, mul_div_cancel_left₀ _ (by cast_linarith),
    ← Finset.prod_filter_mul_prod_filter_not q.primeFactors (fun p : ℕ ↦ (p : ℝ) ≤ y)]
  have h_eq : 1 / (4 * Real.log y) = ((9 / 32 : ℝ) / Real.log y) * (1 - (9 : ℝ)⁻¹) := by ring
  refine h_eq ▸ le_trans (mul_le_mul_of_nonneg_right (by gcongr; exact exp_neg_eleven_ninths_ge)
    (by norm_num)) (mul_le_mul hS₁ hS₂ (by norm_num) ?_)
  exact (by positivity : (0 : ℝ) ≤ Real.exp (-11 / 9) / Real.log y).trans hS₁

private lemma factorial_add_one_le_of_primeFactors_card {q : ℕ} (hq : 0 < q) :
    Nat.factorial (q.primeFactors.card + 1) ≤ q := by
  let l := q.primeFactors.sort (· ≤ ·)
  have hlen : l.length = q.primeFactors.card := Finset.length_sort _
  have hge (i : ℕ) (hi : i < l.length) : i + 2 ≤ l[i] := by
    induction i with
    | zero => exact (Nat.prime_of_mem_primeFactors
        ((Finset.mem_sort _).mp (List.getElem_mem _))).two_le
    | succ m ih =>
      have hm_lt : m < l.length := by omega
      have hlt : l[m]'hm_lt < l[m + 1]'hi :=
        lt_of_le_of_ne (List.pairwise_iff_getElem.mp (q.primeFactors.pairwise_sort _) m (m + 1)
          hm_lt hi (by omega)) fun h ↦ by
          have := (q.primeFactors.sort_nodup _).getElem_inj_iff.mp h
          omega
      have := ih hm_lt
      omega
  have hfac_eq (k : ℕ) : (k + 1).factorial = ∏ i ∈ Finset.range k, (i + 2) := by
    induction k with
    | zero => simp
    | succ m ih => rw [Finset.prod_range_succ, ← ih, Nat.factorial_succ, mul_comm]
  have hprod : (q.primeFactors.card + 1).factorial ≤ ∏ p ∈ q.primeFactors, p := by
    calc (q.primeFactors.card + 1).factorial
        = ∏ i : Fin (l.length), (i.val + 2) := by
          rw [hfac_eq, ← hlen, ← Fin.prod_univ_eq_prod_range (fun i ↦ i + 2)]
      _ ≤ ∏ i : Fin (l.length), l[i.val] := Finset.prod_le_prod fun i _ ↦ hge i.val i.isLt
      _ = l.prod := by rw [← List.prod_ofFn, List.ofFn_getElem]
      _ = ∏ p ∈ q.primeFactors, p := by
          rw [← List.map_id l, ← List.prod_toFinset id (q.primeFactors.sort_nodup _),
            Finset.sort_toFinset]
          simp
  exact hprod.trans (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q))

private lemma prod_one_sub_inv_ge_of_card_le_primeCounting {q N : ℕ}
    (hk : q.primeFactors.card ≤ Nat.primeCounting N) :
    ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
  set P := Nat.primesLE N
  set Q := q.primeFactors
  have hcard : (Q \ P).card ≤ (P \ Q).card := by
    have hP : P.card = Nat.primeCounting N := Nat.primesLE_card_eq_primeCounting N
    finset_card
  set t : ℝ := 1 - (N + 1 : ℝ)⁻¹
  have ht0 : 0 ≤ t :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]))
  have ht1 : t ≤ 1 := sub_le_self _ (by positivity)
  have hPQ : ∏ p ∈ P \ Q, (1 - (p : ℝ)⁻¹) ≤ ∏ p ∈ Q \ P, (1 - (p : ℝ)⁻¹) := by
    calc ∏ p ∈ P \ Q, (1 - (p : ℝ)⁻¹)
        ≤ ∏ _ ∈ P \ Q, t := Finset.prod_le_prod₀
          (fun p hp ↦ one_sub_inv_nonneg_of_pos
            (Nat.prime_of_mem_primesLE (Finset.mem_sdiff.mp hp).1).pos)
          (fun p hp ↦ by
            have hp_mem := (Finset.mem_sdiff.mp hp).1
            exact sub_le_sub_left (inv_anti₀
              (by exact_mod_cast (Nat.prime_of_mem_primesLE hp_mem).pos)
              (by exact_mod_cast Nat.le_succ_of_le (Nat.le_of_mem_primesLE hp_mem))) 1)
      _ = t ^ (P \ Q).card := Finset.prod_const _
      _ ≤ t ^ (Q \ P).card := pow_le_pow_of_le_one ht0 ht1 hcard
      _ = ∏ _ ∈ Q \ P, t := (Finset.prod_const _).symm
      _ ≤ ∏ p ∈ Q \ P, (1 - (p : ℝ)⁻¹) := Finset.prod_le_prod₀ (fun _ _ ↦ ht0) fun p hp ↦ by
          obtain ⟨hpQ, hpP⟩ := Finset.mem_sdiff.mp hp
          have hp_pr := Nat.prime_of_mem_primeFactors hpQ
          have hgt : N + 1 ≤ p := by
            by_contra h
            exact hpP (Nat.mem_primesLE.mpr ⟨by omega, hp_pr⟩)
          exact sub_le_sub_left (inv_anti₀ (by positivity) (by exact_mod_cast hgt)) 1
  have hmul : (∏ p ∈ P \ Q, (1 - (p : ℝ)⁻¹)) * ∏ p ∈ P ∩ Q, (1 - (p : ℝ)⁻¹) ≤
      (∏ p ∈ Q \ P, (1 - (p : ℝ)⁻¹)) * ∏ p ∈ P ∩ Q, (1 - (p : ℝ)⁻¹) :=
    mul_le_mul_of_nonneg_right hPQ <| Finset.prod_nonneg fun p hp ↦
      one_sub_inv_nonneg_of_pos (Nat.prime_of_mem_primesLE (Finset.mem_inter.mp hp).1).pos
  rw [← Finset.prod_union (Finset.disjoint_sdiff_inter P Q), Finset.sdiff_union_inter] at hmul
  rw [Finset.inter_comm P Q, ← Finset.prod_union (Finset.disjoint_sdiff_inter Q P),
    Finset.sdiff_union_inter] at hmul
  exact hmul

private def primes209List : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
    89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179,
    181, 191, 193, 197, 199]

private def prime209Cand (p : ℕ) : Bool :=
  p == 2 || p == 3 || p == 5 || p == 7 || p == 11 || p == 13 ||
    (17 ≤ p && p % 2 != 0 && p % 3 != 0 && p % 5 != 0 &&
      p % 7 != 0 && p % 11 != 0 && p % 13 != 0)

private lemma prime209Cand_iff_prime {p : ℕ} (hp : p < 210) :
    prime209Cand p = true ↔ p.Prime := by
  have hsmall : ∀ k < 17, k.Prime → k = 2 ∨ k = 3 ∨ k = 5 ∨ k = 7 ∨ k = 11 ∨ k = 13 := by decide
  simp only [prime209Cand, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne, ne_eq]
  constructor
  · rintro ((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | ⟨⟨⟨⟨⟨⟨h17, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩)
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · by_contra hnp
      have hmf := Nat.minFac_prime (by omega : p ≠ 1)
      have hlt : p.minFac < 17 := by nlinarith [Nat.minFac_sq_le_self (by omega : 0 < p) hnp]
      have hd := Nat.minFac_dvd p
      rcases hsmall p.minFac hlt hmf with h | h | h | h | h | h <;> rw [h] at hd <;> omega
  · intro hprime
    by_cases h17 : 17 ≤ p
    · have nd (k : ℕ) (hk : 1 < k) (hkp : k < 17) : p % k ≠ 0 := fun hm ↦ by
        rcases hprime.eq_one_or_self_of_dvd k (Nat.dvd_of_mod_eq_zero hm) with h | h <;> omega
      exact Or.inr ⟨⟨⟨⟨⟨⟨h17, nd 2 (by omega) (by omega)⟩, nd 3 (by omega) (by omega)⟩,
        nd 5 (by omega) (by omega)⟩, nd 7 (by omega) (by omega)⟩,
        nd 11 (by omega) (by omega)⟩, nd 13 (by omega) (by omega)⟩
    · rcases hsmall p (by omega) hprime with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma primesLE_209_eq : Nat.primesLE 209 = primes209List.toFinset := by
  have hb1 : (List.range' 0 70).all (fun p ↦ prime209Cand p == primes209List.elem p) := by decide
  have hb2 : (List.range' 70 70).all (fun p ↦ prime209Cand p == primes209List.elem p) := by decide
  have hb3 : (List.range' 140 70).all (fun p ↦ prime209Cand p == primes209List.elem p) := by decide
  have hmax : ∀ p ∈ primes209List, p < 210 := by decide
  have hall (p : ℕ) (hp : p < 210) : prime209Cand p = primes209List.elem p := by
    refine beq_iff_eq.mp ?_
    rcases lt_or_ge p 70 with h1 | h1
    · exact List.all_eq_true.mp hb1 p (List.mem_range'.mpr ⟨p, h1, by omega⟩)
    · rcases lt_or_ge p 140 with h2 | h2
      · exact List.all_eq_true.mp hb2 p (List.mem_range'.mpr ⟨p - 70, by omega, by omega⟩)
      · exact List.all_eq_true.mp hb3 p (List.mem_range'.mpr ⟨p - 140, by omega, by omega⟩)
  ext p
  rw [Nat.mem_primesLE, List.mem_toFinset]
  constructor
  · rintro ⟨hle, hp⟩
    exact List.elem_iff.mp <|
      (hall p (by omega)).symm.trans ((prime209Cand_iff_prime (by omega)).mpr hp)
  · intro hp
    exact ⟨by have := hmax p hp; omega,
      (prime209Cand_iff_prime (hmax p hp)).mp ((hall p (hmax p hp)).trans (List.elem_iff.mpr hp))⟩

private lemma prod_one_sub_inv_rat_le {s : Finset ℕ} {c : ℚ}
    (h : c ≤ ∏ p ∈ s, (1 - (p : ℚ)⁻¹)) :
    (c : ℝ) ≤ ∏ p ∈ s, (1 - (p : ℝ)⁻¹) := by
  simpa using Rat.cast_le (K := ℝ).mpr h

private lemma prod_primesLE_209_ge :
    ((10389 / 100000 : ℚ) : ℝ) ≤ ∏ p ∈ Nat.primesLE 209, (1 - (p : ℝ)⁻¹) := by
  refine prod_one_sub_inv_rat_le ?_
  rw [primesLE_209_eq, List.prod_toFinset _ (by decide : primes209List.Nodup)]
  norm_num [primes209List]

private def R210 : Finset ℕ := (Finset.Ico 1 210).filter (fun r ↦ Nat.Coprime r 210)

private lemma R210_card : R210.card = 48 := by
  have heq : R210 = (Finset.range 210).filter (fun r ↦ Nat.Coprime 210 r) := by
    ext r
    simp only [R210, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, Nat.coprime_comm]
    refine ⟨fun ⟨⟨_, h⟩, hc⟩ ↦ ⟨h, hc⟩, fun ⟨h, hc⟩ ↦ ⟨⟨?_, h⟩, hc⟩⟩
    exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hc
  rw [heq, ← Nat.totient_eq_card_coprime]
  decide

private lemma R210_sub_mem {r : ℕ} (hr : r ∈ R210) : 210 - r ∈ R210 := by
  rw [R210, Finset.mem_filter, Finset.mem_Ico] at hr ⊢
  refine ⟨by omega, ?_⟩
  rw [show r = 210 - (210 - r) by omega] at hr
  exact (Nat.coprime_self_sub_left (by omega : 210 - r ≤ 210)).mp hr.2

private lemma R210_sum_inv_le (b : ℕ) (hb : 1 ≤ b) :
    ∑ r ∈ R210, (210 * (b : ℝ) + r)⁻¹ ≤ 4 * (2 * b + 1) / (35 * b * (b + 1)) := by
  have hreidx : ∑ r ∈ R210, (210 * (b : ℝ) + (210 - r : ℕ))⁻¹ =
      ∑ r ∈ R210, (210 * (b : ℝ) + r)⁻¹ :=
    Finset.sum_bij (fun r _ ↦ 210 - r) (fun _ ↦ R210_sub_mem)
      (fun r₁ h₁ r₂ h₂ h ↦ by simp [R210] at h₁ h₂; omega)
      (fun r hr ↦ ⟨210 - r, R210_sub_mem hr, by simp [R210] at hr; omega⟩) (fun _ _ ↦ rfl)
  have hpair (r : ℕ) (hr : r ∈ R210) :
      (210 * (b : ℝ) + r)⁻¹ + (210 * (b : ℝ) + (210 - r : ℕ))⁻¹ ≤
        (2 * (b : ℝ) + 1) / (210 * b * (b + 1)) := by
    simp only [R210, Finset.mem_filter, Finset.mem_Ico] at hr
    rw [Nat.cast_sub (by omega), show ((210 : ℕ) : ℝ) = 210 by norm_num]
    have hden : 210 ^ 2 * (b : ℝ) * (b + 1) ≤ (210 * b + r) * (210 * b + (210 - r)) := by
      have : (0 : ℝ) ≤ (r : ℝ) * (210 - r) := mul_nonneg (Nat.cast_nonneg r) (by cast_linarith)
      nlinarith
    rw [inv_add_inv (by cast_linarith) (by cast_linarith),
      div_le_div_iff₀ (mul_pos (by cast_linarith) (by cast_linarith)) (by positivity)]
    nlinarith
  have hdouble : 2 * ∑ r ∈ R210, (210 * (b : ℝ) + r)⁻¹ ≤
      48 * ((2 * (b : ℝ) + 1) / (210 * b * (b + 1))) := by
    rw [two_mul]
    conv_lhs => rhs; rw [← hreidx]
    rw [← Finset.sum_add_distrib]
    exact (Finset.sum_le_sum hpair).trans_eq (by simp [R210_card])
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast (by omega : b ≠ 0)
  calc ∑ r ∈ R210, (210 * (b : ℝ) + r)⁻¹
      ≤ 48 * ((2 * (b : ℝ) + 1) / (210 * b * (b + 1))) / 2 := by linarith
    _ = 4 * (2 * b + 1) / (35 * b * (b + 1)) := by field_simp; ring

private lemma block_primes_prod_ge (b : ℕ) (hb : 1 ≤ b) :
    1 - 4 * (2 * (b : ℝ) + 1) / (35 * b * (b + 1)) ≤
      ∏ p ∈ (Nat.primesLE (210 * (b + 1) - 1)).filter (210 * b < ·), (1 - (p : ℝ)⁻¹) := by
  set Bset := (Nat.primesLE (210 * (b + 1) - 1)).filter (210 * b < ·)
  let f : ℕ → ℕ := fun p ↦ p - 210 * b
  have hf_mem (p : ℕ) (hp : p ∈ Bset) : f p ∈ R210 := by
    rw [Finset.mem_filter, Nat.mem_primesLE] at hp
    have hcop : Nat.Coprime p 210 := hp.1.2.coprime_iff_not_dvd.mpr fun hd ↦ by
      have := Nat.le_of_dvd (by omega) hd
      omega
    rw [R210, Finset.mem_filter, Finset.mem_Ico]
    dsimp only [f]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rwa [← Nat.coprime_add_mul_right_left (p - 210 * b) 210 b,
      show p - 210 * b + b * 210 = p by omega]
  have hf_inj : Set.InjOn f Bset := fun p₁ h₁ p₂ h₂ h ↦ by
    have := (Finset.mem_filter.mp h₁).2
    have := (Finset.mem_filter.mp h₂).2
    dsimp only [f] at h
    omega
  have hr_ge (r : ℕ) (hr : r ∈ R210) : (210 * (b : ℝ) + r)⁻¹ ≤ 1 := by
    simp only [R210, Finset.mem_filter, Finset.mem_Ico] at hr
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ 210 * b + r))
  have hprod_ge : ∏ r ∈ R210, (1 - (210 * (b : ℝ) + r)⁻¹) ≤ ∏ p ∈ Bset, (1 - (p : ℝ)⁻¹) := by
    refine (Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.image_subset_iff.mpr hf_mem)
      (fun r hr ↦ sub_nonneg.mpr (hr_ge r hr))
      (fun _ _ _ ↦ sub_le_self _ (by positivity))).trans_eq ?_
    rw [Finset.prod_image hf_inj]
    refine Finset.prod_congr rfl fun p hp ↦ ?_
    have := (Finset.mem_filter.mp hp).2
    rw [show (210 : ℝ) * b + ((p - 210 * b : ℕ) : ℝ) = p by norm_cast; omega]
  have hsum := R210_sum_inv_le b hb
  have hbern := Finset.one_sub_prod_le_sum_one_sub R210
    (fun r hr ↦ sub_nonneg.mpr (hr_ge r hr)) (fun _ _ ↦ sub_le_self _ (by positivity))
  simp only [sub_sub_cancel] at hbern
  linarith

private lemma block_pow_four_ge (b : ℕ) (hb : 2 ≤ b) :
    (b : ℝ) / (b + 1) ≤ (1 - 4 * (2 * (b : ℝ) + 1) / (35 * b * (b + 1))) ^ 4 := by
  rcases lt_or_ge b 6 with hb6 | hb6
  · interval_cases b <;> norm_num
  have hb_real : (6 : ℝ) ≤ b := by exact_mod_cast hb6
  have hstep : 4 * (2 * (b : ℝ) + 1) / (35 * b * (b + 1)) ≤ 1 / (4 * ((b : ℝ) + 1)) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)
  have h1 := one_add_mul_le_pow (a := -(1 / (4 * ((b : ℝ) + 1))))
    (neg_le_neg_iff.mpr ((div_le_iff₀ (by positivity)).mpr (by linarith))) 4
  have h2 : (b : ℝ) / (b + 1) = 1 + 4 * -(1 / (4 * ((b : ℝ) + 1))) := by
    field_simp
    ring
  refine (by linarith [h1, h2] : (b : ℝ) / (b + 1) ≤ (1 - 1 / (4 * ((b : ℝ) + 1))) ^ 4).trans
    (pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by nlinarith)))
      (by linarith) 4)

private lemma prod_primesLE_split (B : ℕ) :
    ∏ p ∈ Nat.primesLE (210 * (B + 1) - 1), (1 - (p : ℝ)⁻¹) =
      (∏ p ∈ Nat.primesLE 209, (1 - (p : ℝ)⁻¹)) *
        ∏ b ∈ Finset.Icc 1 B,
          ∏ p ∈ (Nat.primesLE (210 * (b + 1) - 1)).filter (210 * b < ·), (1 - (p : ℝ)⁻¹) := by
  induction B with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ← ih, ← Finset.prod_union]
    · refine Finset.prod_congr (Finset.ext fun p ↦ ?_) fun _ _ ↦ rfl
      simp only [Finset.mem_union, Finset.mem_filter, Nat.mem_primesLE]
      refine ⟨fun ⟨hle, hp⟩ ↦ ?_, fun h ↦ ?_⟩
      · by_cases h : p ≤ 210 * (m + 1) - 1
        · exact Or.inl ⟨h, hp⟩
        · have hne : p ≠ 210 * (m + 1) := fun heq ↦ Nat.not_prime_mul (by norm_num : 2 ≠ 1)
            (by omega : 105 * (m + 1) ≠ 1) (by rw [show 2 * (105 * (m + 1)) = p by omega]; exact hp)
          exact Or.inr ⟨⟨hle, hp⟩, by omega⟩
      · rcases h with ⟨h, hp⟩ | ⟨⟨h, hp⟩, _⟩ <;> exact ⟨by omega, hp⟩
    · simp only [Finset.disjoint_left, Nat.mem_primesLE, Finset.mem_filter]
      exact fun p ⟨h₁, _⟩ ⟨_, h₂⟩ ↦ by omega

private lemma wheel_primesLE_pow_four_ge (B : ℕ) (hB : 2 ≤ B) :
    (301281 / 3500000 : ℝ) ^ 4 * (2 / ((B : ℝ) + 1)) ≤
      (∏ p ∈ Nat.primesLE (210 * (B + 1) - 1), (1 - (p : ℝ)⁻¹)) ^ 4 := by
  have htele : (2 : ℝ) / ((B : ℝ) + 1) = ∏ b ∈ Finset.Icc 2 B, ((b : ℝ) / (b + 1)) := by
    induction B, hB using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [Finset.prod_Icc_succ_top (by omega), ← ih]; push_cast; field_simp
  have h1 : (301281 / 3500000 : ℝ) ≤ (∏ p ∈ Nat.primesLE 209, (1 - (p : ℝ)⁻¹)) *
      ∏ p ∈ (Nat.primesLE (210 * (1 + 1) - 1)).filter (210 * 1 < ·), (1 - (p : ℝ)⁻¹) := by
    have := mul_le_mul prod_primesLE_209_ge (block_primes_prod_ge 1 le_rfl)
      (by norm_num) (le_trans (by norm_num) prod_primesLE_209_ge)
    norm_num at this ⊢
    linarith
  have htail : (2 / ((B : ℝ) + 1)) ≤
      (∏ b ∈ Finset.Icc 2 B,
        ∏ p ∈ (Nat.primesLE (210 * (b + 1) - 1)).filter (210 * b < ·), (1 - (p : ℝ)⁻¹)) ^ 4 := by
    rw [← Finset.prod_pow, htele]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun b hb ↦ ?_
    have hb2 : 2 ≤ b := (Finset.mem_Icc.mp hb).1
    refine (block_pow_four_ge b hb2).trans
      (pow_le_pow_left₀ ?_ (block_primes_prod_ge b (by omega)) 4)
    rw [sub_nonneg, div_le_one (by positivity)]
    cast_nlinarith
  rw [prod_primesLE_split B, show Finset.Icc 1 B = insert 1 (Finset.Icc 2 B) by ext; simp; omega,
    Finset.prod_insert (by simp), ← mul_assoc, mul_pow]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) h1 4) htail (by positivity) (by positivity)

private lemma primeCounting_ge_of_le_two_pow {N m : ℕ} (hN4 : 4 ≤ N) (hN2 : N ≤ 2 ^ m)
    (hm : 0 < m) : N / m ≤ Nat.primeCounting N := by
  have hlog : Real.log (N : ℝ) ≤ m * Real.log 2 := by
    real_log [show (N : ℝ) ≤ 2 ^ m by exact_mod_cast hN2]
  have hdiv : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / m :=
    (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self N m)
  have hfrac : (N : ℝ) / m ≤ N * Real.log 2 / Real.log N := by
    rw [div_le_div_iff₀ (by positivity) (Real.log_pos (by cast_linarith))]
    nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  exact Nat.cast_le.mp ((hdiv.trans hfrac).trans (Chebyshev.pi_ge_of_four_le hN4))

private lemma totient_div_ge_of_small_card {q N m r : ℕ} (hq : 3 ≤ q)
    (hk : q.primeFactors.card ≤ Nat.primeCounting N) (c : ℝ)
    (hc : c ≤ ∏ p ∈ Nat.primesLE N, (1 - (p : ℝ)⁻¹)) (hq_m : (68 / 25 : ℝ) ^ m ≤ q)
    (hnum : 0 < m ∧ (68 / 25 : ℝ) ^ r ≤ (m : ℝ) ^ 4 ∧ (1 : ℝ) ≤ (r : ℝ) * c ∧ 0 < r) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  obtain ⟨hm, hr, hcr, hr_pos⟩ := hnum
  rw [totient_real_eq_mul_prod_factors, mul_div_cancel_left₀ _ (by cast_linarith)]
  have hprod := hc.trans (prod_one_sub_inv_ge_of_card_le_primeCounting hk)
  have h4ll := log_log_ge_of_exp_le (by omega) (m := (m : ℝ)) (by positivity)
    ((exp_nat_le_pow m).trans hq_m) hr
  have hinv : 1 / (4 * Real.log (Real.log (q : ℝ))) ≤ c := by
    rw [div_le_iff₀ (by cast_linarith)]
    cast_nlinarith
  exact hinv.trans hprod

private lemma totient_div_ge_of_wheel_interval {q B m k a r : ℕ} (hq : 3 ≤ q)
    (hk_lo : k ≤ q.primeFactors.card) (hk_hi : q.primeFactors.card ≤ (210 * (B + 1) - 1) / m)
    (hnum : 2 ≤ B ∧ 0 < m ∧ 210 * (B + 1) - 1 ≤ 2 ^ m ∧ 0 < a ∧
      (68 / 25 : ℝ) ^ (a + 1) ≤ (k + 1 : ℕ) ∧
      (68 / 25 : ℝ) ^ r ≤ ((a * (k + 1) : ℕ) : ℝ) ^ 4 ∧
      (1 : ℝ) ≤ (301281 / 3500000 : ℝ) ^ 4 * (2 / ((B : ℝ) + 1)) * (r : ℝ) ^ 4) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  obtain ⟨hB2, hm, hN2, ha, han, hr, hB_r⟩ := hnum
  have hloglog : 0 < Real.log (Real.log (q : ℝ)) := log_log_pos_of_three_le hq
  rw [totient_real_eq_mul_prod_factors, mul_div_cancel_left₀ _ (by cast_linarith)]
  have hfac : Real.exp ((a * (k + 1) : ℕ) : ℝ) ≤ (q : ℝ) :=
    (exp_mul_le_factorial ((exp_nat_le_pow (a + 1)).trans han)).trans <| by
      exact_mod_cast (Nat.factorial_le (by omega)).trans
        (factorial_add_one_le_of_primeFactors_card (by omega))
  have h4ll := log_log_ge_of_exp_le (by omega) (m := ((a * (k + 1) : ℕ) : ℝ))
    (by positivity) hfac hr
  have hpi := primeCounting_ge_of_le_two_pow (by omega) hN2 hm
  have hprod := prod_one_sub_inv_ge_of_card_le_primeCounting (hk_hi.trans hpi)
  have hprod_nn : 0 ≤ ∏ p ∈ Nat.primesLE (210 * (B + 1) - 1), (1 - (p : ℝ)⁻¹) :=
    Finset.prod_nonneg fun p hp ↦ one_sub_inv_nonneg_of_pos (Nat.prime_of_mem_primesLE hp).pos
  refine le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (hprod_nn.trans hprod) ?_
  rw [one_div_pow, div_le_iff₀ (by positivity)]
  calc (1 : ℝ) ≤ (301281 / 3500000 : ℝ) ^ 4 * (2 / ((B : ℝ) + 1)) * (r : ℝ) ^ 4 := hB_r
    _ ≤ (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) ^ 4 * (4 * Real.log (Real.log (q : ℝ))) ^ 4 :=
      mul_le_mul ((wheel_primesLE_pow_four_ge B hB2).trans (pow_le_pow_left₀ hprod_nn hprod 4))
        (pow_le_pow_left₀ (Nat.cast_nonneg r) h4ll 4) (by positivity) (by positivity)

private lemma two_hundred_ten_le_of_four_le {q : ℕ} (hq : 0 < q) (hk : 4 ≤ q.primeFactors.card) :
    210 ≤ q := by
  set P : Finset ℕ := {2, 3, 5, 7}
  have hPc : P.card = 4 := by decide
  have hcard : (P \ q.primeFactors).card ≤ (q.primeFactors \ P).card := by finset_card
  have h1 : ∏ p ∈ P \ q.primeFactors, p ≤ 7 ^ (P \ q.primeFactors).card :=
    Finset.prod_const 7 ▸ Finset.prod_le_prod fun p hp ↦ by
      simp only [Finset.mem_sdiff, P, Finset.mem_insert, Finset.mem_singleton] at hp
      omega
  have h2 : 7 ^ (q.primeFactors \ P).card ≤ ∏ p ∈ q.primeFactors \ P, p :=
    (Finset.prod_const 7).symm ▸ Finset.prod_le_prod fun p hp ↦ by
      obtain ⟨hpQ, hpP⟩ := Finset.mem_sdiff.mp hp
      have := (Nat.prime_of_mem_primeFactors hpQ).two_le
      simp only [P, Finset.mem_insert, Finset.mem_singleton, not_or] at hpP
      by_contra! hlt
      rcases (by omega : p = 4 ∨ p = 6) with rfl | rfl <;>
        exact absurd (Nat.prime_of_mem_primeFactors hpQ) (by decide)
  have hmul := Nat.mul_le_mul_right (∏ p ∈ P ∩ q.primeFactors, p)
    (h1.trans ((Nat.pow_le_pow_right (by norm_num) hcard).trans h2))
  rw [← Finset.prod_union (Finset.disjoint_sdiff_inter P _), Finset.sdiff_union_inter,
    Finset.inter_comm P, ← Finset.prod_union (Finset.disjoint_sdiff_inter _ P),
    Finset.sdiff_union_inter] at hmul
  exact (by decide : 210 ≤ ∏ p ∈ P, p).trans
    (hmul.trans (Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd q)))

/-- Explicit totient density lower bound for all `q ≥ 25`:
`φ(q) / q ≥ 1 / (4 ln ln q)` ([BrakerskiLangloisPeikertRegevStehle2013], Claim 2.13, p. 9). -/
theorem inv_four_log_log_le_totient_div {q : ℕ} (hq : 25 ≤ q) :
    1 / (4 * Real.log (Real.log (q : ℝ))) ≤ (Nat.totient q : ℝ) / q := by
  have hfac (k : ℕ) (hk : k ≤ q.primeFactors.card) : ((k + 1).factorial : ℝ) ≤ q := by
    exact_mod_cast (Nat.factorial_le (by omega)).trans
      (factorial_add_one_le_of_primeFactors_card (by omega))
  by_cases h9 : 9 ≤ Real.log (Real.log (q : ℝ))
  · exact totient_div_ge_of_nine_le_log_log (by omega) h9
  by_cases hk3 : q.primeFactors.card ≤ 3
  · exact totient_div_ge_of_small_card (N := 5) (m := 3) (r := 4) (by omega)
      (by rwa [show Nat.primeCounting 5 = 3 by decide]) ((4 / 15 : ℚ) : ℝ)
      (prod_one_sub_inv_rat_le (by rw [show Nat.primesLE 5 = {2, 3, 5} by decide]; norm_num))
      (by cast_linarith) (by norm_num)
  by_cases hk7 : q.primeFactors.card ≤ 7
  · exact totient_div_ge_of_small_card (N := 17) (m := 5) (r := 6) (by omega)
      (by rwa [show Nat.primeCounting 17 = 7 by decide]) ((1805 / 10000 : ℚ) : ℝ)
      (prod_one_sub_inv_rat_le
        (by rw [show Nat.primesLE 17 = {2, 3, 5, 7, 11, 13, 17} by decide]; norm_num))
      ((by norm_num : (68 / 25 : ℝ) ^ 5 ≤ 210).trans
        (by exact_mod_cast two_hundred_ten_le_of_four_le (by omega) (by omega))) (by norm_num)
  by_cases hk10 : q.primeFactors.card ≤ 10
  · exact totient_div_ge_of_small_card (N := 29) (m := 12) (r := 8) (by omega)
      (by rwa [show Nat.primeCounting 29 = 10 by decide]) ((1579 / 10000 : ℚ) : ℝ)
      (prod_one_sub_inv_rat_le (by
        rw [show Nat.primesLE 29 = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29} by decide]; norm_num))
      ((by norm_num [Nat.factorial] : (68 / 25 : ℝ) ^ 12 ≤ (Nat.factorial 9 : ℝ)).trans
        (hfac 8 (by omega))) (by norm_num)
  by_cases hk46 : q.primeFactors.card ≤ 46
  · have hpi209 : Nat.primeCounting 209 = 46 := by
      rw [← Nat.primesLE_card_eq_primeCounting, primesLE_209_eq]; decide
    exact totient_div_ge_of_small_card (N := 209) (m := 19) (r := 10) (by omega) (by omega)
      ((10389 / 100000 : ℚ) : ℝ) prod_primesLE_209_ge
      ((by norm_num [Nat.factorial] : (68 / 25 : ℝ) ^ 19 ≤ (Nat.factorial 12 : ℝ)).trans
        (hfac 11 (by omega))) (by norm_num)
  by_cases hk171 : q.primeFactors.card ≤ 171
  · exact totient_div_ge_of_wheel_interval (B := 8) (m := 11) (k := 47) (a := 2) (r := 18)
      (by omega) (by omega) (by omega) (by norm_num)
  by_cases hk629 : q.primeFactors.card ≤ 629
  · exact totient_div_ge_of_wheel_interval (B := 38) (m := 13) (k := 172) (a := 4) (r := 26)
      (by omega) (by omega) (by omega) (by norm_num)
  by_cases hk1371 : q.primeFactors.card ≤ 1371
  · exact totient_div_ge_of_wheel_interval (B := 97) (m := 15) (k := 630) (a := 5) (r := 32)
      (by omega) (by omega) (by omega) (by norm_num)
  have hlog : Real.exp 9 ≤ Real.log (q : ℝ) := ((exp_nat_le_pow 9).trans (by norm_num)).trans
    ((Real.le_log_iff_exp_le (by cast_linarith)).mpr
      ((exp_mul_le_factorial ((exp_nat_le_pow 7).trans (by norm_num))).trans
        (hfac 1372 (by omega))))
  exact absurd ((Real.le_log_iff_exp_le (by linarith [Real.exp_pos (9 : ℝ)])).mpr hlog) h9

end TotientDensityBound

end Cslib.ForMathlib.NumberTheory
