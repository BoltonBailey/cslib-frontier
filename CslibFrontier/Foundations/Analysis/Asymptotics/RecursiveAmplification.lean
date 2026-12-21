/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Recursive Amplification of Sub-Multiplicative Inequalities

This module proves a general bootstrapping inequality that converts an additive-loss composition
lower bound `M(α_k(G)) ≥ √k M(G) / a - b k` together with a base lower bound
`M(α_k(G)) ≥ √k / c - d` into a multiplicative lower bound up to polylogarithmic factors in `n`.

## Main results

* `Cslib.recurse_nat`: sequence form on a monotone
  function `f : ℕ → ℝ` satisfying `f(k * m) ≥ √k f(m) / a - b k` and `f(k * m) ≥ √k / c - d`.
* `Cslib.recurse_lemma`: abstract domain form on a
  multiplicative family of operators `α : ℕ → A → A` and real-valued measure `M : A → ℝ`.
-/

public section

namespace Cslib

private def recurseExp (t : ℕ) : ℕ := 2 ^ t + 2 * t + 2

private def recurseSeq (a t : ℕ) : ℕ := (2 * a) ^ recurseExp t

private lemma recurseSeq_pos {a : ℕ} (ha : 1 ≤ a) (t : ℕ) : 1 ≤ recurseSeq a t :=
  Nat.one_le_pow _ _ (by omega)

private lemma recurseSeq_step (a t : ℕ) :
    recurseSeq a (t + 1) = (2 * a) ^ (recurseExp t - 2 * t) * recurseSeq a t := by
  rw [recurseSeq, recurseSeq, ← pow_add]
  congr 1
  simp only [recurseExp, pow_succ]
  omega

/-- The factor `k_t = (2a)^(e_t - 2t)` with `c_{t+1} = k_t c_t` satisfies `k_t (2a)^{2t} = c_t`. -/
private lemma recurseSeq_factor (a t : ℕ) :
    (2 * a) ^ (recurseExp t - 2 * t) * (2 * a) ^ (2 * t) = recurseSeq a t := by
  have h : 2 * t ≤ recurseExp t := by
    have := Nat.zero_le (2 ^ t)
    simp only [recurseExp]
    omega
  rw [← pow_add, Nat.sub_add_cancel h, recurseSeq]

private lemma recurseSeq_lt_succ {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    recurseSeq a t < recurseSeq a (t + 1) := by
  refine Nat.pow_lt_pow_right (by omega) ?_
  have := Nat.one_le_two_pow (n := t)
  simp only [recurseExp, pow_succ]
  omega

private lemma two_pow_two_pow_le_recurseSeq {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    2 ^ (2 ^ t) ≤ recurseSeq a t :=
  (Nat.pow_le_pow_right two_pos (by simp only [recurseExp]; omega)).trans
    (Nat.pow_le_pow_left (by omega) _)

private lemma exists_recurseSeq_bracket {a n : ℕ} (ha : 1 ≤ a) (hn : recurseSeq a 1 ≤ n) :
    ∃ t, 1 ≤ t ∧ recurseSeq a t ≤ n ∧ n < recurseSeq a (t + 1) := by
  have hex : ∃ s, n < recurseSeq a s :=
    ⟨n, (Nat.lt_two_pow_self.trans_le Nat.lt_two_pow_self.le).trans_le
      (two_pow_two_pow_le_recurseSeq ha n)⟩
  have hs2 : 2 ≤ Nat.find hex := by
    by_contra h
    have hlt := Nat.find_spec hex
    have h01 : recurseSeq a 0 < recurseSeq a 1 := recurseSeq_lt_succ ha 0
    rcases (show Nat.find hex = 0 ∨ Nat.find hex = 1 by omega) with h' | h' <;>
      rw [h'] at hlt <;> omega
  exact ⟨Nat.find hex - 1, by omega, not_lt.1 (Nat.find_min hex (by omega)),
    by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find hex)] using Nat.find_spec hex⟩

/-- One amplification step: if `g ≤ f m` and `2 a b √k ≤ g`, the additive loss `b k` in
`√k f(m) / a - b k ≤ f (k m)` costs at most half of the gain, so `√k g / (2a) ≤ f (k m)`. -/
private lemma recurse_half_step {f : ℕ → ℝ} {a b g : ℝ} {k m : ℕ} (ha : 0 < a)
    (hcomp : Real.sqrt k * f m / a - b * k ≤ f (k * m)) (hg : g ≤ f m)
    (hloss : 2 * a * b * Real.sqrt k ≤ g) :
    Real.sqrt k * g / (2 * a) ≤ f (k * m) := by
  have h1 : Real.sqrt k * g / a ≤ Real.sqrt k * f m / a := by gcongr
  have h2 : b * k ≤ Real.sqrt k * g / (2 * a) := (le_div_iff₀ (by positivity)).mpr <|
    (show b * k * (2 * a) = Real.sqrt k * (2 * a * b * Real.sqrt k) by
      linear_combination -(2 * a * b) * Real.mul_self_sqrt (Nat.cast_nonneg k)).trans_le
      (by gcongr)
  rw [mul_comm 2 a, ← div_div] at h2 ⊢
  linarith

private lemma recurse_base_step {f : ℕ → ℝ} {a b N : ℕ} (ha : 1 ≤ a) (hN : 1 ≤ N)
    (hN1 : N ≤ recurseSeq a 1) (hsmall : (b : ℝ) * (2 * (a : ℝ)) ^ 4 ≤ f 1)
    (hcomp : Real.sqrt N * f 1 / (a : ℝ) - (b : ℝ) * N ≤ f (N * 1)) :
    Real.sqrt N * f 1 / (2 * a) ≤ f N := by
  have hsq : Real.sqrt N ≤ (2 * (a : ℝ)) ^ 3 := by
    real_log [show (N : ℝ) ≤ (2 * (a : ℝ)) ^ 6 by exact_mod_cast hN1]
  have hloss : 2 * (a : ℝ) * b * Real.sqrt N ≤ f 1 :=
    (mul_le_mul_of_nonneg_left hsq (by positivity)).trans
      (by linarith [show (b : ℝ) * (2 * (a : ℝ)) ^ 4 = 2 * a * b * (2 * a) ^ 3 by ring])
  simpa only [mul_one] using recurse_half_step (by cast_linarith) hcomp le_rfl hloss

private lemma recurse_mul_step {f : ℕ → ℝ} {a b k m t : ℕ} (ha : 1 ≤ a) (hk : 1 ≤ k)
    (hf1 : 2 * (a : ℝ) * b ≤ f 1) (hkm : k * (2 * a) ^ (2 * t) ≤ m)
    (hcomp : Real.sqrt k * f m / (a : ℝ) - (b : ℝ) * k ≤ f (k * m))
    (hfm : Real.sqrt m * f 1 / (2 * a) ^ t ≤ f m) :
    Real.sqrt ((k * m : ℕ) : ℝ) * f 1 / (2 * a) ^ (t + 1) ≤ f (k * m) := by
  have hsk : Real.sqrt k * (2 * a) ^ t ≤ Real.sqrt m := by
    real_log [show (k : ℝ) * (2 * (a : ℝ)) ^ (2 * t) ≤ m by exact_mod_cast hkm]
  have h1 := recurse_half_step (by cast_linarith) hcomp hfm <|
    (le_div_iff₀ (by positivity)).mpr <| by
      rw [mul_assoc (2 * (a : ℝ) * b), mul_comm (Real.sqrt m)]
      exact mul_le_mul hf1 hsk (by positivity) (le_trans (by positivity) hf1)
  refine h1.trans_eq' ?_
  rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), pow_succ, ← mul_div_assoc, div_div,
    mul_assoc]

/-- If `2 ^ 2 ^ t ≤ n`, then `x ^ t ≤ (log₂ n) ^ (2 log₂ x)` for every `x ≥ 1`. -/
private lemma pow_le_logb_rpow {x : ℝ} (hx : 1 ≤ x) {t n : ℕ} (h : 2 ^ 2 ^ t ≤ n) :
    x ^ t ≤ Real.logb 2 n ^ (2 * Real.logb 2 x) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (Nat.two_pow_pos _).trans_le h
  have h2t : (2 : ℝ) ^ t ≤ Real.logb 2 n := by
    real_log [Real.logb, show (2 : ℝ) ^ (2 ^ t : ℕ) ≤ n by exact_mod_cast h]
  have hL : 1 ≤ Real.logb 2 n := (one_le_pow₀ one_le_two).trans h2t
  have htL : (t : ℝ) * Real.log 2 ≤ Real.log (Real.logb 2 n) := by real_log [h2t]
  have htx : (t : ℝ) * Real.log x ≤ Real.logb 2 x * Real.log (Real.logb 2 n) := by
    rw [Real.logb, div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
    nlinarith [htL, Real.log_nonneg hx]
  real_log [htx, Real.logb_nonneg one_lt_two hx]

/-- Sequence form of recursive amplification: given a monotone function `f : ℕ → ℝ` (representing
`k ↦ M(α_k(F))`) satisfying `f(k * m) ≥ √k / c - d` and `f(k * m) ≥ √k f(m) / a - b k` for all
`1 ≤ k ≤ n` and `1 ≤ m ≤ n`, we obtain the polylogarithmically-amplified lower bound for `f n`. -/
theorem recurse_nat {f : ℕ → ℝ} {n a b c : ℕ} {d : ℝ}
    (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 0 ≤ d)
    (hmono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → f i ≤ f j)
    (hbase : ∀ k m : ℕ, 1 ≤ k → k ≤ n → 1 ≤ m → m ≤ n →
      Real.sqrt k / (c : ℝ) - d ≤ f (k * m))
    (hcomp : ∀ k m : ℕ, 1 ≤ k → k ≤ n → 1 ≤ m → m ≤ n →
      Real.sqrt k * f m / (a : ℝ) - (b : ℝ) * k ≤ f (k * m)) :
    Real.sqrt n * f 1 /
        (16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4 +
          5 * (a : ℝ) * (Real.logb 2 n) ^ (2 * Real.logb 2 (2 * (a : ℝ)))) - d ≤ f n := by
  set D : ℝ := 16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4 +
    5 * (a : ℝ) * (Real.logb 2 (n : ℝ)) ^ (2 * Real.logb 2 (2 * (a : ℝ)))
  have hD_ge_16 : 16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4 ≤ D :=
    le_add_of_nonneg_right <| mul_nonneg (by positivity) <|
      Real.rpow_nonneg (Real.logb_nonneg one_lt_two (by exact_mod_cast hn)) _
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge_16
  by_cases hsmall : f 1 < (b : ℝ) * (2 * (a : ℝ)) ^ 4
  · have hfn : Real.sqrt n / (c : ℝ) - d ≤ f n := by
      simpa only [mul_one] using hbase n 1 hn le_rfl le_rfl hn
    have hcf : (c : ℝ) * f 1 ≤ D := by
      cast_nlinarith [show (b : ℝ) * (2 * (a : ℝ)) ^ 4 = 16 * b * a ^ 4 by ring]
    linarith [(div_le_div_iff₀ hD_pos (by positivity)).mpr
      (by nlinarith [Real.sqrt_nonneg (n : ℝ)] : Real.sqrt n * f 1 * c ≤ Real.sqrt n * D)]
  push Not at hsmall
  have hf1_pos : 0 < f 1 := lt_of_lt_of_le (by positivity) hsmall
  have h2ab : 2 * (a : ℝ) * (b : ℝ) ≤ f 1 := by
    cast_nlinarith [le_self_pow₀ (by cast_linarith : (1 : ℝ) ≤ 2 * (a : ℝ)) (show 4 ≠ 0 by decide)]
  have hfin (E : ℝ) (hE : 0 < E) (hED : E ≤ D) (h : Real.sqrt n * f 1 / E ≤ f n) :
      Real.sqrt n * f 1 / D - d ≤ f n := by
    linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ Real.sqrt n * f 1) hE hED]
  by_cases hn_small : n < recurseSeq a 1
  · refine hfin (2 * a) (by positivity) (hD_ge_16.trans' ?_)
      (recurse_base_step ha hn hn_small.le hsmall (hcomp n 1 hn le_rfl le_rfl hn))
    nlinarith [le_self_pow₀ (by cast_linarith : (1 : ℝ) ≤ a) (show 4 ≠ 0 by decide),
      (by cast_nlinarith : (1 : ℝ) ≤ (c : ℝ) * (b : ℝ))]
  push Not at hn_small
  have hind : ∀ t : ℕ, 1 ≤ t → recurseSeq a t ≤ n →
      Real.sqrt (recurseSeq a t) * f 1 / (2 * (a : ℝ)) ^ t ≤ f (recurseSeq a t) := fun t ht =>
    Nat.le_induction
      (fun hle => by
        simpa only [pow_one] using recurse_base_step ha (recurseSeq_pos ha 1) le_rfl hsmall
          (hcomp _ 1 (recurseSeq_pos ha 1) hle le_rfl hn))
      (fun t _ ih hle => by
        have hm := recurseSeq_pos ha t
        have hmn : recurseSeq a t ≤ n := (recurseSeq_lt_succ ha t).le.trans hle
        rw [recurseSeq_step] at hle ⊢
        exact recurse_mul_step ha (Nat.one_le_pow _ _ (by omega)) h2ab (recurseSeq_factor a t).le
          (hcomp _ _ (Nat.one_le_pow _ _ (by omega)) ((Nat.le_mul_of_pos_right _ hm).trans hle)
            hm hmn) (ih hmn)) t ht
  obtain ⟨t, ht1, hm, hnm⟩ := exists_recurseSeq_bracket ha hn_small
  have hm1 := recurseSeq_pos ha t
  set k := n / recurseSeq a t
  have hk1 : 1 ≤ k := Nat.div_pos hm hm1
  have hkm : k * recurseSeq a t ≤ n := Nat.div_mul_le_self _ _
  have hlt : n < recurseSeq a t * (k + 1) := Nat.lt_mul_div_succ n hm1
  rw [Nat.mul_add_one, Nat.mul_comm (recurseSeq a t)] at hlt
  have h4 : (n : ℝ) ≤ (2 : ℝ) ^ 2 * ((k * recurseSeq a t : ℕ) : ℝ) := by
    exact_mod_cast (by linarith [Nat.le_mul_of_pos_left (recurseSeq a t) hk1] :
      n ≤ 2 ^ 2 * (k * recurseSeq a t))
  have hfkm := recurse_mul_step ha hk1 h2ab
    ((Nat.mul_le_mul_right _ (Nat.lt_of_mul_lt_mul_right
      (hkm.trans_lt (recurseSeq_step a t ▸ hnm))).le).trans (recurseSeq_factor a t).le)
    (hcomp k _ hk1 (Nat.div_le_self _ _) hm1 hm) (hind t ht1 hm)
  refine hfin (5 * a * (2 * a) ^ t) (by positivity)
    ((mul_le_mul_of_nonneg_left (pow_le_logb_rpow (x := 2 * (a : ℝ)) (by cast_linarith)
      ((two_pow_two_pow_le_recurseSeq ha t).trans hm)) (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))) ?_
  exact ((by real_log [h4, show (2 : ℝ) ^ 2 ≤ 5 by norm_num] :
    Real.sqrt n * f 1 / (5 * a * (2 * a) ^ t) ≤ _).trans hfkm).trans
    (hmono (Nat.mul_pos hk1 hm1) hkm)

/-- Abstract domain form on a multiplicative operator family
`α : ℕ → A → A` (`α n (α m G) = α (n * m) G`, `α 1 F = F`) with a monotone measure `M : A → ℝ`. -/
theorem recurse_lemma {A : Type*} (α : ℕ → A → A) (M : A → ℝ) (F : A)
    {n a b c : ℕ} {d : ℝ}
    (hn : 1 ≤ n) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 0 ≤ d)
    (hα_one : α 1 F = F)
    (hα_mul : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → ∀ G : A, α i (α j G) = α (i * j) G)
    (hM_mono : ∀ ⦃i j : ℕ⦄, 1 ≤ i → i ≤ j → ∀ G : A, M (α i G) ≤ M (α j G))
    (hbase : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∀ G : A, (∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ G = α m F) →
        Real.sqrt k / (c : ℝ) - d ≤ M (α k G))
    (hcomp : ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∀ G : A, (∃ m : ℕ, 1 ≤ m ∧ m ≤ n ∧ G = α m F) →
        Real.sqrt k * M G / (a : ℝ) - (b : ℝ) * k ≤ M (α k G)) :
    Real.sqrt n * M F /
        (16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4 +
          5 * (a : ℝ) * (Real.logb 2 n) ^ (2 * Real.logb 2 (2 * (a : ℝ)))) - d ≤
      M (α n F) := by
  simpa only [hα_one] using recurse_nat (f := fun k => M (α k F)) hn ha hb hc hd
    (fun _ _ hi hij => hM_mono hi hij F)
    (fun k m hk hkn hm hmn => hα_mul k m hk hm F ▸ hbase k hk hkn (α m F) ⟨m, hm, hmn, rfl⟩)
    (fun k m hk hkn hm hmn => hα_mul k m hk hm F ▸ hcomp k hk hkn (α m F) ⟨m, hm, hmn, rfl⟩)

end Cslib
