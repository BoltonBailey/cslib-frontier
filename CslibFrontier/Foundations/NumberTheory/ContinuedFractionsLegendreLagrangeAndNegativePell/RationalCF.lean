/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.Defs
public import Mathlib.Data.Nat.Fib.Basic

import CslibFrontier.Foundations.NumberTheory.ContinuedFractionsLegendreLagrangeAndNegativePell.Internal
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Canonical Rational Continued Fractions, Continuants, and Lamé's Fibonacci Bound

Strictly zero-`Real`, zero-`Complex` formalization of canonical rational continued fractions,
continuant invariants, and G. Lamé's (1844) sharp Fibonacci step bound for Euclid's algorithm.

## Main results

* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.existsUnique_canonical_ratCF`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.cfConv_det_coprime_sandwich_and_fib`
* `Cslib.NumberTheory.ContinuedFractionsAndNegPell.lame_euclidSteps_fib_bound_and_sharp`

## References

* G. Lamé, *Note sur la limite du nombre des divisions dans la recherche du plus grand commun
  diviseur entre deux nombres entiers*, C. R. Acad. Sci. Paris 19 (1844), 867–870.
-/

public section

assert_not_exists Real
assert_not_exists Complex

namespace Cslib.NumberTheory.ContinuedFractionsAndNegPell

open Internal

private theorem floor_add_evalCFTail (z : ℤ) {as : List ℕ} (hcan : IsCanonicalCFTail as) :
    ⌊(z : ℚ) + evalCFTail as⌋ = z :=
  Int.floor_eq_iff.mpr ⟨by linarith [evalCFTail_nonneg as], by linarith [evalCFTail_lt_one hcan]⟩

private theorem canonical_tail_eq_of_evalCFTail_eq :
    ∀ {as bs : List ℕ}, IsCanonicalCFTail as → IsCanonicalCFTail bs →
      evalCFTail as = evalCFTail bs → as = bs
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, hbs, heq =>
      False.elim ((ne_of_gt (evalCFTail_pos_and_lt_one hbs (List.cons_ne_nil b bs)).left) heq.symm)
  | a :: as, [], has, _, heq =>
      False.elim ((ne_of_gt (evalCFTail_pos_and_lt_one has (List.cons_ne_nil a as)).left) heq)
  | a :: as, b :: bs, has, hbs, heq => by
      have has' := isCanonicalCFTail_of_cons has
      have hbs' := isCanonicalCFTail_of_cons hbs
      have hinv : (a : ℚ) + evalCFTail as = (b : ℚ) + evalCFTail bs := inv_inj.mp heq
      have hab_z : (a : ℤ) = (b : ℤ) := by
        rw [← floor_add_evalCFTail (a : ℤ) has', ← floor_add_evalCFTail (b : ℤ) hbs']
        simp only [Int.cast_natCast, hinv]
      obtain rfl : a = b := Int.ofNat.inj hab_z
      exact congrArg (a :: ·) (canonical_tail_eq_of_evalCFTail_eq has' hbs' (add_left_cancel hinv))

private theorem ratCFTail_spec :
    ∀ (p q : ℕ), p < q →
      (p = 0 → ratCFTail p q = []) ∧
      (p ≠ 0 → ratCFTail p q ≠ []) ∧
      IsCanonicalCFTail (ratCFTail p q) ∧
      evalCFTail (ratCFTail p q) = (p : ℚ) / (q : ℚ) := by
  intro p
  induction p using Nat.strongRecOn with
  | ind p ih =>
    intro q hpq
    by_cases hp0 : p = 0
    · subst hp0
      have h0 : ratCFTail 0 q = [] := by
        rw [ratCFTail]
        simp only [↓reduceDIte]
      rw [h0]
      exact ⟨fun _ => rfl, fun h => False.elim (h rfl),
        ⟨fun _ hx => False.elim (List.not_mem_nil hx), fun hne => False.elim (hne rfl)⟩,
        by simp only [evalCFTail, Nat.cast_zero, zero_div]⟩
    · have hp_pos : 0 < p := Nat.pos_of_ne_zero hp0
      have hmod_lt : q % p < p := Nat.mod_lt q hp_pos
      obtain ⟨h0_sub, hne_sub, hcan_sub, heval_sub⟩ := ih (q % p) hmod_lt p hmod_lt
      have hunf : ratCFTail p q = (q / p) :: ratCFTail (q % p) p := by
        rw [ratCFTail]
        simp only [hp0, ↓reduceDIte]
      have hqp_ge1 : 1 ≤ q / p := (Nat.le_div_iff_mul_le hp_pos).mpr (by omega)
      refine ⟨fun h => False.elim (hp0 h), fun _ => hunf ▸ List.cons_ne_nil _ _, ?_, ?_⟩
      · rw [hunf]
        refine ⟨fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hqp_ge1
          · exact hcan_sub.left x hx', fun _ => ?_⟩
        by_cases hrem : q % p = 0
        · simp only [h0_sub hrem, List.getLast_singleton]
          have hdm := Nat.div_add_mod q p
          by_contra hlt2
          have hle : p * (q / p) ≤ p * 1 := Nat.mul_le_mul_left p (by omega)
          omega
        · rw [List.getLast_cons (hne_sub hrem)]
          exact hcan_sub.right (hne_sub hrem)
      · rw [hunf, evalCFTail, heval_sub]
        have hp_q : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp0
        have hdm := Nat.div_add_mod q p
        have hsum : ((q / p : ℕ) : ℚ) + ((q % p : ℕ) : ℚ) / (p : ℚ) = (q : ℚ) / (p : ℚ) := by
          field_simp [hp_q]
          cast_linarith
        rw [hsum, inv_div]

/-- Exact canonical continued-fraction bijection (`∃!`): every `r : ℚ` has a unique canonical
representation `(a₀, as)` with `evalCF a₀ as = r`, computed by `ratCF r`. -/
theorem existsUnique_canonical_ratCF (r : ℚ) :
    IsCanonicalCFTail (ratCF r).snd ∧
    evalCF (ratCF r).fst (ratCF r).snd = r ∧
    ∃! p : ℤ × List ℕ, IsCanonicalCFTail p.snd ∧ evalCF p.fst p.snd = r := by
  let a₀ : ℤ := ⌊r⌋
  let f : ℚ := r - (a₀ : ℚ)
  have hf0 : 0 ≤ f := sub_nonneg.mpr (Int.floor_le r)
  have hf1 : f < 1 := sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one r)
  have hf_eq : ((f.num.natAbs : ℕ) : ℚ) / (f.den : ℚ) = f := by
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hf0), Rat.num_div_den]
  have hp_lt_q : f.num.natAbs < f.den := by
    have hlt : ((f.num.natAbs : ℕ) : ℚ) < (f.den : ℚ) :=
      (div_lt_one (by exact_mod_cast f.den_pos)).mp (hf_eq.trans_lt hf1)
    exact_mod_cast hlt
  obtain ⟨_, _, hcan, heval⟩ := ratCFTail_spec f.num.natAbs f.den hp_lt_q
  have heval_r : evalCF (ratCF r).fst (ratCF r).snd = r := by
    change (a₀ : ℚ) + evalCFTail (ratCFTail f.num.natAbs f.den) = r
    rw [heval, hf_eq]
    dsimp only [f]
    ring
  refine ⟨hcan, heval_r, ⟨ratCF r, ⟨hcan, heval_r⟩, ?_⟩⟩
  rintro ⟨b₀, bs⟩ ⟨hbs_can, hbs_eval⟩
  have hb₀_eq : b₀ = (ratCF r).fst := by
    have h1 := floor_add_evalCFTail b₀ hbs_can
    rw [show (b₀ : ℚ) + evalCFTail bs = r from hbs_eval] at h1
    exact h1.symm
  have htail_val : evalCFTail bs = evalCFTail (ratCF r).snd := by
    have hsum : (b₀ : ℚ) + evalCFTail bs = ((ratCF r).fst : ℚ) + evalCFTail (ratCF r).snd :=
      hbs_eval.trans heval_r.symm
    rw [hb₀_eq] at hsum
    exact add_left_cancel hsum
  exact Prod.ext hb₀_eq (canonical_tail_eq_of_evalCFTail_eq hbs_can hcan htail_val)

/-- Continuant unimodular determinant `p_{k+1} q_k - p_k q_{k+1} = (-1)^k`, coprimality, terminal
equality `(p_L, q_L) = (r.num, r.den)`, even/odd convergent sandwich, and Fibonacci denominator
growth `Nat.fib (k + 1) ≤ q_k`. -/
theorem cfConv_det_coprime_sandwich_and_fib (r : ℚ) :
    let a₀ := (ratCF r).fst
    let as := (ratCF r).snd
    cfConvNum a₀ as as.length = r.num ∧
    cfConvDen a₀ as as.length = r.den ∧
    (∀ k : ℕ, k ≤ as.length →
      1 ≤ cfConvDen a₀ as k ∧
      Nat.fib (k + 1) ≤ cfConvDen a₀ as k ∧
      Int.gcd (cfConvNum a₀ as k) (cfConvDen a₀ as k) = 1 ∧
      (Even k → (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) ≤ r) ∧
      (Odd k → r ≤ (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ))) ∧
    (∀ k : ℕ, k + 1 ≤ as.length →
      cfConvNum a₀ as (k + 1) * (cfConvDen a₀ as k : ℤ) -
        cfConvNum a₀ as k * (cfConvDen a₀ as (k + 1) : ℤ) = (-1 : ℤ) ^ k) ∧
    (1 ≤ as.length → Nat.fib (as.length + 2) ≤ r.den) := by
  obtain ⟨hcan, heval_cf, _⟩ := existsUnique_canonical_ratCF r
  set a₀ := (ratCF r).fst
  set as := (ratCF r).snd
  have hmain : ∀ k : ℕ, k ≤ as.length →
      1 ≤ cfConvDen a₀ as k ∧
      Nat.fib (k + 1) ≤ cfConvDen a₀ as k ∧
      Int.gcd (cfConvNum a₀ as k) (cfConvDen a₀ as k) = 1 ∧
      (Even k → (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ) ≤ r) ∧
      (Odd k → r ≤ (cfConvNum a₀ as k : ℚ) / (cfConvDen a₀ as k : ℚ)) := by
    intro k hk
    have hinv := cfConvState_invariants a₀ hcan.left k hk
    rcases hst : cfConvState a₀ as k with ⟨⟨pPrev, qPrev⟩, ⟨pk, qk⟩⟩
    rw [hst] at hinv
    obtain ⟨hdet, _, hfib_cur, hmob⟩ := hinv
    simp only [cfConvNum, cfConvDen, hst]
    have hq_ge1 : 1 ≤ qk := (Nat.fib_pos.mpr (Nat.succ_pos k)).trans_le hfib_cur
    have hcop : Int.gcd pk qk = 1 := gcd_eq_one_of_bezout_unit <| by
      rw [hdet, Int.natAbs_neg, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow]
    set t : ℚ := evalCFTail (as.drop k)
    have ht_nn : 0 ≤ t := evalCFTail_nonneg _
    have hq_pos : (0 : ℚ) < (qk : ℚ) := by cast_linarith
    have hden_pos : (0 : ℚ) < (qk : ℚ) + (qPrev : ℚ) * t := by positivity
    have hdiff : r - (pk : ℚ) / (qk : ℚ) =
        ((-1 : ℚ) ^ k * t) / ((qk : ℚ) * ((qk : ℚ) + (qPrev : ℚ) * t)) := by
      have hdet_q : (pPrev : ℚ) * (qk : ℚ) - (pk : ℚ) * (qPrev : ℚ) = (-1 : ℚ) ^ k := by
        exact_mod_cast (show pPrev * (qk : ℤ) - pk * (qPrev : ℤ) = (-1 : ℤ) ^ k by linarith)
      rw [heval_cf.symm.trans hmob]
      field_simp [hq_pos.ne', hden_pos.ne']
      linear_combination t * hdet_q
    have hfrac_nn : 0 ≤ t / ((qk : ℚ) * ((qk : ℚ) + (qPrev : ℚ) * t)) :=
      div_nonneg ht_nn (mul_pos hq_pos hden_pos).le
    refine ⟨hq_ge1, hfib_cur, hcop, fun hev => ?_, fun hodd => ?_⟩
    · rw [hev.neg_one_pow, one_mul] at hdiff
      linarith
    · rw [hodd.neg_one_pow, neg_one_mul, neg_div] at hdiff
      linarith
  obtain ⟨hqL_ge1, _, hcopL, _, _⟩ := hmain as.length le_rfl
  have hr_div : r = (cfConvNum a₀ as as.length : ℚ) / (cfConvDen a₀ as as.length : ℚ) := by
    obtain ⟨_, _, _, hmob⟩ := cfConvState_invariants a₀ hcan.left as.length le_rfl
    rw [List.drop_length, evalCFTail, mul_zero, add_zero, mul_zero, add_zero] at hmob
    simpa only [cfConvNum, cfConvDen] using heval_cf.symm.trans hmob
  obtain ⟨hnumL, hdenL⟩ := eq_num_den_of_div_eq hqL_ge1 hcopL hr_div
  refine ⟨hnumL, hdenL, hmain, ?_, ?_⟩
  · intro k hk1
    rcases hst : cfConvState a₀ as k with ⟨⟨pPrev, qPrev⟩, ⟨pk, qk⟩⟩
    have hst1 : cfConvState a₀ as (k + 1) =
        ((pk, qk), ((as[k] : ℤ) * pk + pPrev, as[k] * qk + qPrev)) := by
      simp only [cfConvState, hst, List.drop_eq_getElem_cons (show k < as.length by omega)]
    obtain ⟨hdet, _, _, _⟩ := hst1 ▸ cfConvState_invariants a₀ hcan.left (k + 1) hk1
    simp only [cfConvNum, cfConvDen, hst, hst1]
    rw [pow_succ] at hdet
    linarith
  · intro hlen1
    have hne : as ≠ [] := List.ne_nil_of_length_pos (by omega)
    obtain ⟨m, hm_len⟩ : ∃ m : ℕ, as.length = m + 1 := ⟨as.length - 1, by omega⟩
    rcases hst : cfConvState a₀ as m with ⟨⟨pPrev, qPrev⟩, ⟨pm, qm⟩⟩
    obtain ⟨_, hfib_prev, hfib_cur, _⟩ := hst ▸ cfConvState_invariants a₀ hcan.left m (by omega)
    have hdrop_last : as.drop m = [as.getLast hne] := by
      simpa only [hm_len, add_tsub_cancel_right] using List.drop_length_sub_one hne
    have hden_step : cfConvDen a₀ as (m + 1) = as.getLast hne * qm + qPrev := by
      simp only [cfConvDen, cfConvState, hst, hdrop_last]
    have hmul : 2 * qm ≤ as.getLast hne * qm := Nat.mul_le_mul_right _ (hcan.right hne)
    rw [← hdenL, hm_len, hden_step, show m + 1 + 2 = (m + 1) + 2 from rfl, Nat.fib_add_two,
      Nat.fib_add_two]
    omega

private theorem euclidSteps_fib_bound :
    ∀ b a : ℕ, 1 ≤ b →
      Nat.fib (euclidSteps a b + 1) ≤ b ∧ (b < a → Nat.fib (euclidSteps a b + 2) ≤ a) := by
  intro b
  induction b using Nat.strongRecOn with
  | ind b ih =>
    intro a hb1
    have hb0 : b ≠ 0 := by omega
    have hunf : euclidSteps a b = 1 + euclidSteps b (a % b) := by
      rw [euclidSteps]
      simp only [hb0, ↓reduceDIte]
    by_cases hrem : a % b = 0
    · have h0 : euclidSteps b 0 = 0 := by
        rw [euclidSteps]
        simp only [↓reduceDIte]
      rw [hunf, hrem, h0, add_zero]
      exact ⟨by simpa only [Nat.reduceAdd, Nat.fib_two] using hb1,
        fun hba => by simpa only [Nat.reduceAdd, show Nat.fib 3 = 2 from rfl] using
          (show 2 ≤ a by omega)⟩
    · have hmod_lt : a % b < b := Nat.mod_lt a (by omega)
      obtain ⟨h1_sub, h2_sub⟩ := ih (a % b) hmod_lt b (Nat.pos_of_ne_zero hrem)
      have hb_fib : Nat.fib (euclidSteps b (a % b) + 2) ≤ b := h2_sub hmod_lt
      set s := euclidSteps b (a % b)
      refine ⟨by rwa [show euclidSteps a b + 1 = s + 2 by omega], fun hba => ?_⟩
      rw [show euclidSteps a b + 2 = (s + 1) + 2 by omega, Nat.fib_add_two]
      have hdiv_ge1 : 1 ≤ a / b := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
      have hmul : b ≤ b * (a / b) := by simpa only [mul_one] using Nat.mul_le_mul_left b hdiv_ge1
      have hdm := Nat.div_add_mod a b
      rw [show (s + 1) + 1 = s + 2 from rfl]
      omega

/-- G. Lamé's (1844) sharp Fibonacci step theorem for Euclid's algorithm and `ratCF`, attained with
exact equality on consecutive Fibonacci pairs `(Nat.fib (k + 3), Nat.fib (k + 2))` for all `k`. -/
theorem lame_euclidSteps_fib_bound_and_sharp :
    (∀ a b : ℕ, 1 ≤ b →
      Nat.fib (euclidSteps a b + 1) ≤ b ∧ (b < a → Nat.fib (euclidSteps a b + 2) ≤ a)) ∧
    ∀ k : ℕ,
      euclidSteps (Nat.fib (k + 3)) (Nat.fib (k + 2)) = k + 1 ∧
      (ratCF ((Nat.fib (k + 2) : ℚ) / (Nat.fib (k + 3) : ℚ))).snd.length = k + 1 ∧
      ((Nat.fib (k + 2) : ℚ) / (Nat.fib (k + 3) : ℚ)).den = Nat.fib (k + 3) := by
  refine ⟨fun a b hb => euclidSteps_fib_bound b a hb, fun k => ?_⟩
  obtain ⟨heu, hcf, hden⟩ := ratCF_fib_ratio k
  rw [hcf, List.length_append, List.length_replicate, List.length_singleton]
  exact ⟨heu, rfl, hden⟩

end Cslib.NumberTheory.ContinuedFractionsAndNegPell
