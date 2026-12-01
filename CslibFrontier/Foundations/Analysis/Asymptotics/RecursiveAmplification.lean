/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate
public import CslibFrontier.Init
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

private lemma recurseExp_one : recurseExp 1 = 6 := by
  simp [recurseExp]

private lemma recurseExp_succ (t : ℕ) : recurseExp (t + 1) = 2 * recurseExp t - 2 * t := by
  simp only [recurseExp, pow_succ]
  omega

private lemma two_mul_le_recurseExp (t : ℕ) : 2 * t ≤ recurseExp t := by
  simp only [recurseExp]
  have : 0 ≤ 2 ^ t := Nat.zero_le _
  omega

private def recurseSeq (a t : ℕ) : ℕ := (2 * a) ^ recurseExp t

private lemma recurseSeq_one (a : ℕ) : recurseSeq a 1 = (2 * a) ^ 6 := by
  simp [recurseSeq, recurseExp_one]

private lemma recurseSeq_pos {a : ℕ} (ha : 1 ≤ a) (t : ℕ) : 1 ≤ recurseSeq a t :=
  Nat.one_le_pow _ _ (by omega)

private lemma recurseSeq_step (a t : ℕ) :
    recurseSeq a (t + 1) = (2 * a) ^ (recurseExp t - 2 * t) * recurseSeq a t := by
  simp only [recurseSeq, ← pow_add]
  congr 1
  have h := two_mul_le_recurseExp t
  rw [recurseExp_succ]
  omega

private lemma recurseSeq_step_cast {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    (((2 * a) ^ (recurseExp t - 2 * t) : ℕ) : ℝ) =
      (recurseSeq a t : ℝ) / ((2 * (a : ℝ)) ^ (2 * t)) := by
  have h2a : (2 * (a : ℝ)) ≠ 0 := by positivity
  rw [eq_div_iff (pow_ne_zero _ h2a)]
  have hle := two_mul_le_recurseExp t
  calc
    (((2 * a) ^ (recurseExp t - 2 * t) : ℕ) : ℝ) * (2 * (a : ℝ)) ^ (2 * t)
      = (2 * (a : ℝ)) ^ (recurseExp t - 2 * t) * (2 * (a : ℝ)) ^ (2 * t) := by push_cast; rfl
    _ = (2 * (a : ℝ)) ^ (recurseExp t - 2 * t + 2 * t) := (pow_add _ _ _).symm
    _ = (2 * (a : ℝ)) ^ recurseExp t := by rw [Nat.sub_add_cancel hle]
    _ = (recurseSeq a t : ℝ) := by simp [recurseSeq]

private lemma recurseSeq_sq_div {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    (recurseSeq a (t + 1) : ℝ) =
      ((recurseSeq a t : ℝ) ^ 2) / ((2 * (a : ℝ)) ^ (2 * t)) := by
  rw [recurseSeq_step a t, Nat.cast_mul, recurseSeq_step_cast ha t]
  ring

private lemma recurseSeq_lt_succ {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    recurseSeq a t < recurseSeq a (t + 1) := by
  simp only [recurseSeq]
  refine Nat.pow_lt_pow_right (by omega) ?_
  simp only [recurseExp, pow_succ]
  have : 1 ≤ 2 ^ t := Nat.one_le_two_pow
  omega

private lemma recurseSeq_strictMono {a : ℕ} (ha : 1 ≤ a) :
    StrictMono (recurseSeq a) :=
  strictMono_nat_of_lt_succ (recurseSeq_lt_succ ha)

private lemma two_pow_two_pow_le_recurseSeq {a : ℕ} (ha : 1 ≤ a) (t : ℕ) :
    2 ^ (2 ^ t) ≤ recurseSeq a t := by
  calc
    2 ^ (2 ^ t) ≤ 2 ^ recurseExp t :=
      Nat.pow_le_pow_right (by norm_num) (by simp only [recurseExp]; omega)
    _ ≤ (2 * a) ^ recurseExp t := Nat.pow_le_pow_left (by omega) _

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
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_pos : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlog_nonneg : 0 ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  have hpow_nonneg : 0 ≤ (Real.logb 2 (n : ℝ)) ^ (2 * Real.logb 2 (2 * (a : ℝ))) :=
    Real.rpow_nonneg hlog_nonneg _
  set D : ℝ := 16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4 +
    5 * (a : ℝ) * (Real.logb 2 (n : ℝ)) ^ (2 * Real.logb 2 (2 * (a : ℝ)))
  have hD_ge_16 : 16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4 ≤ D := by
    dsimp [D]; linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 5 * (a : ℝ)) hpow_nonneg]
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge_16
  -- Case 1: `f 1 < b * (2 * a)^4`.
  by_cases hsmall : f 1 < (b : ℝ) * (2 * (a : ℝ)) ^ 4
  · have hfn : Real.sqrt n / (c : ℝ) - d ≤ f n := by
      simpa using hbase n 1 hn le_rfl le_rfl hn
    refine le_trans ?_ hfn
    suffices Real.sqrt n * f 1 / D ≤ Real.sqrt n / (c : ℝ) by linarith
    by_cases hf1 : f 1 ≤ 0
    · have hlhs : Real.sqrt n * f 1 / D ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hf1)
          hD_pos.le
      exact hlhs.trans (by positivity)
    · push Not at hf1
      calc
        Real.sqrt n * f 1 / D
          ≤ Real.sqrt n * f 1 / (16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4) := by
              gcongr
        _ ≤ Real.sqrt n * ((b : ℝ) * (2 * (a : ℝ)) ^ 4) /
              (16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4) := by
              gcongr
        _ = Real.sqrt n / (c : ℝ) := by
              field_simp
              ring
  -- Case 2: `f 1 ≥ b * (2 * a)^4`.
  push Not at hsmall
  have hf1_pos : 0 < f 1 := lt_of_lt_of_le (by positivity) hsmall
  have h2ab : 2 * (a : ℝ) * (b : ℝ) ≤ f 1 := by
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hpow : 2 * (a : ℝ) ≤ (2 * (a : ℝ)) ^ 4 := by
      have : (1 : ℝ) ≤ (2 * (a : ℝ)) ^ 3 := one_le_pow₀ (by linarith)
      calc 2 * (a : ℝ) = 2 * (a : ℝ) * 1 := by ring
        _ ≤ 2 * (a : ℝ) * (2 * (a : ℝ)) ^ 3 := by gcongr
        _ = (2 * (a : ℝ)) ^ 4 := by ring
    calc
      2 * (a : ℝ) * (b : ℝ) = (b : ℝ) * (2 * (a : ℝ)) := by ring
      _ ≤ (b : ℝ) * (2 * (a : ℝ)) ^ 4 := by gcongr
      _ ≤ f 1 := hsmall
  -- Subcase 2a: `n < recurseSeq a 1 = (2 * a)^6`.
  by_cases hn_small : n < recurseSeq a 1
  · have hfn : Real.sqrt n * f 1 / (a : ℝ) - (b : ℝ) * n ≤ f n := by
      simpa using hcomp n 1 hn le_rfl le_rfl hn
    have hsqrt_lt : Real.sqrt n < (2 * (a : ℝ)) ^ 3 := by
      rw [recurseSeq_one] at hn_small
      have hcast : (n : ℝ) < ((2 * (a : ℝ)) ^ 3) ^ 2 := by
        have h' : (n : ℝ) < ((2 * a) ^ 6 : ℕ) := by exact_mod_cast hn_small
        simpa [← pow_mul] using h'
      rw [Real.sqrt_lt' (by positivity)]
      exact hcast
    have hsub : (b : ℝ) * n ≤ Real.sqrt n * f 1 / (2 * (a : ℝ)) := by
      have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
        (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
      calc
        (b : ℝ) * (n : ℝ) = Real.sqrt n * ((b : ℝ) * Real.sqrt n) := by
          conv_lhs => rw [hsq]
          ring
        _ ≤ Real.sqrt n * ((b : ℝ) * (2 * (a : ℝ)) ^ 3) := by gcongr
        _ = Real.sqrt n * ((b : ℝ) * (2 * (a : ℝ)) ^ 4) / (2 * (a : ℝ)) := by
              field_simp
        _ ≤ Real.sqrt n * f 1 / (2 * (a : ℝ)) := by gcongr
    have hfn2 : Real.sqrt n * f 1 / (2 * (a : ℝ)) ≤ f n := by
      have : Real.sqrt n * f 1 / (a : ℝ) - Real.sqrt n * f 1 / (2 * (a : ℝ)) =
          Real.sqrt n * f 1 / (2 * (a : ℝ)) := by field_simp; ring
      linarith
    have h2a_le_D : 2 * (a : ℝ) ≤ D := by
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
      have h16 : 2 * (a : ℝ) ≤ 16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4 := by
        have ha4 : (a : ℝ) ≤ (a : ℝ) ^ 4 := by
          calc (a : ℝ) = (a : ℝ) * 1 := by ring
            _ ≤ (a : ℝ) * (a : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ ha1
            _ = (a : ℝ) ^ 4 := by ring
        have hcb : (1 : ℝ) ≤ (c : ℝ) * (b : ℝ) := by nlinarith
        nlinarith
      exact h16.trans hD_ge_16
    calc
      Real.sqrt n * f 1 / D - d
        ≤ Real.sqrt n * f 1 / D := by linarith
      _ ≤ Real.sqrt n * f 1 / (2 * (a : ℝ)) := by gcongr
      _ ≤ f n := hfn2
  -- Subcase 2b: `recurseSeq a 1 ≤ n`.
  push Not at hn_small
  -- Induction: for every `t ≥ 1` with `recurseSeq a t ≤ n`, `f (recurseSeq a t) ≥ √c_t f 1 /
  -- (2a)^t`.
  have hind : ∀ t : ℕ, 1 ≤ t → recurseSeq a t ≤ n →
      Real.sqrt (recurseSeq a t) * f 1 / (2 * (a : ℝ)) ^ t ≤ f (recurseSeq a t) := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      intro hle
      by_cases ht0 : t = 0
      · subst ht0
        have hc1_le : recurseSeq a 1 ≤ n := hle
        have hc1_pos : 1 ≤ recurseSeq a 1 := recurseSeq_pos ha 1
        have hstep : Real.sqrt (recurseSeq a 1) * f 1 / (a : ℝ) - (b : ℝ) * recurseSeq a 1 ≤
            f (recurseSeq a 1) := by
          simpa using hcomp (recurseSeq a 1) 1 hc1_pos hc1_le le_rfl hn
        have hsqrt1 : Real.sqrt (recurseSeq a 1) = (2 * (a : ℝ)) ^ 3 := by
          rw [recurseSeq_one]
          have hcast : (((2 * a) ^ 6 : ℕ) : ℝ) = ((2 * (a : ℝ)) ^ 3) ^ 2 := by push_cast; ring
          rw [hcast, Real.sqrt_sq (by positivity)]
        have hcast1 : ((recurseSeq a 1 : ℕ) : ℝ) = (2 * (a : ℝ)) ^ 6 := by
          rw [recurseSeq_one]; push_cast; ring
        have hsub : (b : ℝ) * (recurseSeq a 1 : ℝ) ≤
            Real.sqrt (recurseSeq a 1) * f 1 / (2 * (a : ℝ)) := by
          rw [hsqrt1, hcast1]
          calc
            (b : ℝ) * (2 * (a : ℝ)) ^ 6
              = (2 * (a : ℝ)) ^ 3 * ((b : ℝ) * (2 * (a : ℝ)) ^ 4) / (2 * (a : ℝ)) := by
                  field_simp
            _ ≤ (2 * (a : ℝ)) ^ 3 * f 1 / (2 * (a : ℝ)) := by gcongr
        rw [pow_one]
        have : Real.sqrt (recurseSeq a 1) * f 1 / (a : ℝ) -
            Real.sqrt (recurseSeq a 1) * f 1 / (2 * (a : ℝ)) =
            Real.sqrt (recurseSeq a 1) * f 1 / (2 * (a : ℝ)) := by field_simp; ring
        linarith
      · have ht1 : 1 ≤ t := Nat.pos_of_ne_zero ht0
        have hct_le : recurseSeq a t ≤ n := (recurseSeq_lt_succ ha t).le.trans hle
        have hct_pos : 1 ≤ recurseSeq a t := recurseSeq_pos ha t
        have hih := ih ht1 hct_le
        let k := (2 * a) ^ (recurseExp t - 2 * t)
        have hk_pos : 1 ≤ k := Nat.one_le_pow _ _ (by omega)
        have hkm : k * recurseSeq a t = recurseSeq a (t + 1) := (recurseSeq_step a t).symm
        have hk_le : k ≤ n := by
          have : k ≤ k * recurseSeq a t := Nat.le_mul_of_pos_right k hct_pos
          exact this.trans (hkm.le.trans hle)
        have hstep : Real.sqrt k * f (recurseSeq a t) / (a : ℝ) - (b : ℝ) * k ≤
            f (recurseSeq a (t + 1)) := by
          rw [← hkm]
          exact hcomp k (recurseSeq a t) hk_pos hk_le hct_pos hct_le
        have hk_cast : (k : ℝ) = (recurseSeq a t : ℝ) / (2 * (a : ℝ)) ^ (2 * t) :=
          recurseSeq_step_cast ha t
        have hsqrt_k : Real.sqrt k * Real.sqrt (recurseSeq a t) =
            Real.sqrt (recurseSeq a (t + 1)) := by
          rw [← Real.sqrt_mul (Nat.cast_nonneg k), ← Nat.cast_mul, hkm]
        have hsqrt_next : Real.sqrt (recurseSeq a (t + 1)) =
            (recurseSeq a t : ℝ) / (2 * (a : ℝ)) ^ t := by
          rw [recurseSeq_sq_div ha t, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
          have : (2 * (a : ℝ)) ^ (2 * t) = ((2 * (a : ℝ)) ^ t) ^ 2 := by
            rw [← pow_mul, mul_comm t 2]
          rw [this, Real.sqrt_sq (by positivity)]
        have hterm1 : Real.sqrt (recurseSeq a (t + 1)) * f 1 / ((a : ℝ) * (2 * (a : ℝ)) ^ t) ≤
            Real.sqrt k * f (recurseSeq a t) / (a : ℝ) := by
          calc
            Real.sqrt (recurseSeq a (t + 1)) * f 1 / ((a : ℝ) * (2 * (a : ℝ)) ^ t)
              = Real.sqrt k * (Real.sqrt (recurseSeq a t) * f 1 / (2 * (a : ℝ)) ^ t) /
                  (a : ℝ) := by rw [← hsqrt_k]; ring
            _ ≤ Real.sqrt k * f (recurseSeq a t) / (a : ℝ) := by gcongr
        have hterm2 : (b : ℝ) * (k : ℝ) ≤
            Real.sqrt (recurseSeq a (t + 1)) * f 1 / (2 * (a : ℝ) * (2 * (a : ℝ)) ^ t) := by
          rw [hk_cast, hsqrt_next]
          have hpow2 : (2 * (a : ℝ)) ^ (2 * t) = (2 * (a : ℝ)) ^ t * (2 * (a : ℝ)) ^ t := by
            rw [← pow_add, ← two_mul t]
          rw [hpow2]
          calc
            (b : ℝ) * ((recurseSeq a t : ℝ) / ((2 * (a : ℝ)) ^ t * (2 * (a : ℝ)) ^ t))
              = (recurseSeq a t : ℝ) / (2 * (a : ℝ)) ^ t * (2 * (a : ℝ) * (b : ℝ)) /
                  (2 * (a : ℝ) * (2 * (a : ℝ)) ^ t) := by field_simp
            _ ≤ (recurseSeq a t : ℝ) / (2 * (a : ℝ)) ^ t * f 1 /
                  (2 * (a : ℝ) * (2 * (a : ℝ)) ^ t) := by gcongr
        have halg : Real.sqrt (recurseSeq a (t + 1)) * f 1 / ((a : ℝ) * (2 * (a : ℝ)) ^ t) -
            Real.sqrt (recurseSeq a (t + 1)) * f 1 / (2 * (a : ℝ) * (2 * (a : ℝ)) ^ t) =
            Real.sqrt (recurseSeq a (t + 1)) * f 1 / (2 * (a : ℝ)) ^ (t + 1) := by
          rw [pow_succ]; field_simp; ring
        linarith
  -- Choose the largest `t ≥ 1` with `recurseSeq a t ≤ n`.
  have hex_gt : ∃ s : ℕ, n < recurseSeq a s := by
    refine ⟨n + 1, ?_⟩
    have hmono_seq : ∀ s, s ≤ recurseSeq a s := (recurseSeq_strictMono ha).id_le
    exact lt_of_lt_of_le (Nat.lt_succ_self n) (hmono_seq (n + 1))
  let s0 := Nat.find hex_gt
  have hs0_gt : n < recurseSeq a s0 := Nat.find_spec hex_gt
  have hs0_ge2 : 2 ≤ s0 := by
    by_contra hlt
    have hs0_le1 : s0 ≤ 1 := by omega
    have hle : recurseSeq a s0 ≤ recurseSeq a 1 := (recurseSeq_strictMono ha).monotone hs0_le1
    omega
  let t := s0 - 1
  have ht1 : 1 ≤ t := by omega
  have ht_succ : t + 1 = s0 := by omega
  have hct_le : recurseSeq a t ≤ n := not_lt.mp (Nat.find_min hex_gt (by omega))
  have hct_succ_gt : n < recurseSeq a (t + 1) := ht_succ ▸ hs0_gt
  have hct_pos : 1 ≤ recurseSeq a t := recurseSeq_pos ha t
  have hft := hind t ht1 hct_le
  -- Show `f n ≥ √n * f 1 / (5 * a * (2a)^t)`.
  have hmain : Real.sqrt n * f 1 / (5 * (a : ℝ) * (2 * (a : ℝ)) ^ t) ≤ f n := by
    by_cases hhalf : (n : ℝ) / 2 ≤ (recurseSeq a t : ℝ)
    · have hfn_ge : f (recurseSeq a t) ≤ f n := hmono hct_pos hct_le
      have hsqrt_half : Real.sqrt n / Real.sqrt 2 ≤ Real.sqrt (recurseSeq a t) := by
        rw [← Real.sqrt_div (Nat.cast_nonneg n)]
        exact Real.sqrt_le_sqrt hhalf
      have hsq2_le : Real.sqrt 2 ≤ 5 * (a : ℝ) := by
        have h1 : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num)]; norm_num
        have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
        linarith
      calc
        Real.sqrt n * f 1 / (5 * (a : ℝ) * (2 * (a : ℝ)) ^ t)
          ≤ Real.sqrt n * f 1 / (Real.sqrt 2 * (2 * (a : ℝ)) ^ t) := by
              gcongr
        _ = (Real.sqrt n / Real.sqrt 2) * f 1 / (2 * (a : ℝ)) ^ t := by ring
        _ ≤ Real.sqrt (recurseSeq a t) * f 1 / (2 * (a : ℝ)) ^ t := by gcongr
        _ ≤ f (recurseSeq a t) := hft
        _ ≤ f n := hfn_ge
    · push Not at hhalf
      let k := n / recurseSeq a t
      have hk_ge2 : 2 ≤ k := by
        have h2c : 2 * recurseSeq a t ≤ n := by
          have : (2 * recurseSeq a t : ℝ) < (n : ℝ) := by linarith
          exact Nat.le_of_lt (by exact_mod_cast this)
        exact (Nat.le_div_iff_mul_le hct_pos).mpr (by omega)
      have hk_pos : 1 ≤ k := by omega
      have hk_le : k ≤ n := Nat.div_le_self n (recurseSeq a t)
      have hkm_le : k * recurseSeq a t ≤ n := Nat.div_mul_le_self n (recurseSeq a t)
      have hkm_pos : 1 ≤ k * recurseSeq a t := Nat.mul_pos hk_pos hct_pos
      have hfn_ge : f (k * recurseSeq a t) ≤ f n := hmono hkm_pos hkm_le
      have hstep : Real.sqrt k * f (recurseSeq a t) / (a : ℝ) - (b : ℝ) * k ≤
          f (k * recurseSeq a t) := hcomp k (recurseSeq a t) hk_pos hk_le hct_pos hct_le
      -- `n / (2 * c_t) ≤ k ≤ n / c_t`
      have hk_lower : (n : ℝ) / (2 * (recurseSeq a t : ℝ)) ≤ (k : ℝ) := by
        have hct_rpos : (0 : ℝ) < (recurseSeq a t : ℝ) := Nat.cast_pos.mpr hct_pos
        have hdiv : (n : ℝ) / (recurseSeq a t : ℝ) - 1 < (k : ℝ) := by
          have hrem := Nat.div_add_mod n (recurseSeq a t)
          have hmod : n % recurseSeq a t < recurseSeq a t := Nat.mod_lt n hct_pos
          have hcast : (recurseSeq a t : ℝ) * (k : ℝ) + (n % recurseSeq a t : ℝ) = (n : ℝ) := by
            exact_mod_cast hrem
          have hmod_r : (n % recurseSeq a t : ℝ) < (recurseSeq a t : ℝ) := by exact_mod_cast hmod
          rw [sub_lt_iff_lt_add, div_lt_iff₀ hct_rpos]
          nlinarith
        have hge2 : 2 < (n : ℝ) / (recurseSeq a t : ℝ) := by
          rw [lt_div_iff₀ hct_rpos]; linarith
        have : (n : ℝ) / (2 * (recurseSeq a t : ℝ)) = ((n : ℝ) / (recurseSeq a t : ℝ)) / 2 := by
          ring
        linarith
      have hk_upper : (k : ℝ) ≤ (n : ℝ) / (recurseSeq a t : ℝ) := by
        have hct_rpos : (0 : ℝ) < (recurseSeq a t : ℝ) := Nat.cast_pos.mpr hct_pos
        rw [le_div_iff₀ hct_rpos]
        exact_mod_cast hkm_le
      -- From `n < c_{t+1} = c_t^2 / (2a)^{2t}`, we get `n / c_t < √n / (2a)^t`.
      have hnc_lt : (n : ℝ) / (recurseSeq a t : ℝ) < Real.sqrt n / (2 * (a : ℝ)) ^ t := by
        have hct_rpos : (0 : ℝ) < (recurseSeq a t : ℝ) := Nat.cast_pos.mpr hct_pos
        have hlt : (n : ℝ) < (recurseSeq a t : ℝ) ^ 2 / (2 * (a : ℝ)) ^ (2 * t) := by
          rw [← recurseSeq_sq_div ha t]
          exact_mod_cast hct_succ_gt
        have hsqrt_lt : Real.sqrt n < (recurseSeq a t : ℝ) / (2 * (a : ℝ)) ^ t := by
          have hrhs : ((recurseSeq a t : ℝ) / (2 * (a : ℝ)) ^ t) ^ 2 =
              (recurseSeq a t : ℝ) ^ 2 / (2 * (a : ℝ)) ^ (2 * t) := by
            rw [div_pow, ← pow_mul, mul_comm t 2]
          rw [Real.sqrt_lt' (by positivity), hrhs]
          exact hlt
        rw [div_lt_div_iff₀ hct_rpos (by positivity)]
        have hsq : (n : ℝ) = Real.sqrt n * Real.sqrt n :=
          (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
        have h2 : Real.sqrt n * (2 * (a : ℝ)) ^ t < (recurseSeq a t : ℝ) :=
          (lt_div_iff₀ (by positivity)).mp hsqrt_lt
        calc
          (n : ℝ) * (2 * (a : ℝ)) ^ t = Real.sqrt n * (Real.sqrt n * (2 * (a : ℝ)) ^ t) := by
            conv_lhs => rw [hsq]
            ring
          _ < Real.sqrt n * (recurseSeq a t : ℝ) := by
            exact mul_lt_mul_of_pos_left h2 (Real.sqrt_pos.mpr hn_pos)
      have hfirst : Real.sqrt n * f 1 / (Real.sqrt 2 * (a : ℝ) * (2 * (a : ℝ)) ^ t) ≤
          Real.sqrt k * f (recurseSeq a t) / (a : ℝ) := by
        have hct_rpos : (0 : ℝ) < (recurseSeq a t : ℝ) := Nat.cast_pos.mpr hct_pos
        have hsqk : Real.sqrt n / (Real.sqrt 2 * Real.sqrt (recurseSeq a t)) ≤ Real.sqrt k := by
          have : Real.sqrt n / (Real.sqrt 2 * Real.sqrt (recurseSeq a t)) =
              Real.sqrt ((n : ℝ) / (2 * (recurseSeq a t : ℝ))) := by
            rw [Real.sqrt_div (Nat.cast_nonneg n), Real.sqrt_mul (by norm_num)]
          rw [this]
          exact Real.sqrt_le_sqrt hk_lower
        calc
          Real.sqrt n * f 1 / (Real.sqrt 2 * (a : ℝ) * (2 * (a : ℝ)) ^ t)
            = (Real.sqrt n / (Real.sqrt 2 * Real.sqrt (recurseSeq a t))) *
                (Real.sqrt (recurseSeq a t) * f 1 / (2 * (a : ℝ)) ^ t) / (a : ℝ) := by
                have hne : Real.sqrt (recurseSeq a t) ≠ 0 := (Real.sqrt_pos.mpr hct_rpos).ne'
                field_simp
          _ ≤ Real.sqrt k * f (recurseSeq a t) / (a : ℝ) := by
                gcongr
      have hsecond : (b : ℝ) * (k : ℝ) ≤
          Real.sqrt n * f 1 / (2 * (a : ℝ) * (2 * (a : ℝ)) ^ t) := by
        calc
          (b : ℝ) * (k : ℝ) ≤ (b : ℝ) * ((n : ℝ) / (recurseSeq a t : ℝ)) := by gcongr
          _ ≤ (b : ℝ) * (Real.sqrt n / (2 * (a : ℝ)) ^ t) := by gcongr
          _ = Real.sqrt n * (2 * (a : ℝ) * (b : ℝ)) / (2 * (a : ℝ) * (2 * (a : ℝ)) ^ t) := by
                field_simp
          _ ≤ Real.sqrt n * f 1 / (2 * (a : ℝ) * (2 * (a : ℝ)) ^ t) := by gcongr
      have hconst : (1 / 5 : ℝ) ≤ 1 / Real.sqrt 2 - 1 / 2 := by
        have hsq2 : Real.sqrt 2 < 10 / 7 := by
          rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have hpos2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have : (7 / 10 : ℝ) < 1 / Real.sqrt 2 := by
          rw [div_lt_div_iff₀ (by norm_num) hpos2]; linarith
        linarith
      have hcomb : Real.sqrt n * f 1 / (5 * (a : ℝ) * (2 * (a : ℝ)) ^ t) ≤
          Real.sqrt n * f 1 / (Real.sqrt 2 * (a : ℝ) * (2 * (a : ℝ)) ^ t) -
          Real.sqrt n * f 1 / (2 * (a : ℝ) * (2 * (a : ℝ)) ^ t) := by
        have hfact : Real.sqrt n * f 1 / (Real.sqrt 2 * (a : ℝ) * (2 * (a : ℝ)) ^ t) -
            Real.sqrt n * f 1 / (2 * (a : ℝ) * (2 * (a : ℝ)) ^ t) =
            (1 / Real.sqrt 2 - 1 / 2) * (Real.sqrt n * f 1 / ((a : ℝ) * (2 * (a : ℝ)) ^ t)) := by
          ring
        have hfact2 : Real.sqrt n * f 1 / (5 * (a : ℝ) * (2 * (a : ℝ)) ^ t) =
            (1 / 5 : ℝ) * (Real.sqrt n * f 1 / ((a : ℝ) * (2 * (a : ℝ)) ^ t)) := by ring
        rw [hfact, hfact2]
        exact mul_le_mul_of_nonneg_right hconst (by positivity)
      linarith
  -- Bound `(2a)^t ≤ (log₂ n)^{2 log₂ (2a)}`.
  have h2pow_le_n : (2 : ℝ) ^ (2 ^ t) ≤ (n : ℝ) := by
    have hnat : 2 ^ (2 ^ t) ≤ n := (two_pow_two_pow_le_recurseSeq ha t).trans hct_le
    exact_mod_cast hnat
  have h2t_le_log : (2 : ℝ) ^ t ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hn_pos]
    rw [show ((2 : ℝ) ^ t) = (((2 ^ t : ℕ) : ℝ)) by push_cast; rfl, Real.rpow_natCast]
    exact h2pow_le_n
  have hlog_ge2 : (2 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    have : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) ht1
    exact this.trans h2t_le_log
  have hlog_pos : 0 < Real.logb 2 (n : ℝ) := by linarith
  have ht_le_loglog : (t : ℝ) ≤ 2 * Real.logb 2 (Real.logb 2 (n : ℝ)) := by
    have ht_le1 : (t : ℝ) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) hlog_pos, Real.rpow_natCast]
      exact h2t_le_log
    have hll_nonneg : 0 ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) :=
      Real.logb_nonneg (by norm_num) (by linarith)
    linarith
  have h2a_ge2 : (2 : ℝ) ≤ 2 * (a : ℝ) := by
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    linarith
  have h2a_pos : (0 : ℝ) < 2 * (a : ℝ) := by linarith
  have hpow_le : (2 * (a : ℝ)) ^ t ≤ (Real.logb 2 (n : ℝ)) ^ (2 * Real.logb 2 (2 * (a : ℝ))) := by
    calc
      (2 * (a : ℝ)) ^ t = (2 * (a : ℝ)) ^ (t : ℝ) := (Real.rpow_natCast _ t).symm
      _ ≤ (2 * (a : ℝ)) ^ (2 * Real.logb 2 (Real.logb 2 (n : ℝ))) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) ht_le_loglog
      _ = (Real.logb 2 (n : ℝ)) ^ (2 * Real.logb 2 (2 * (a : ℝ))) := by
            rw [Real.rpow_def_of_pos h2a_pos, Real.rpow_def_of_pos hlog_pos]
            congr 1
            simp only [Real.logb]
            ring
  have hdenom_le : 5 * (a : ℝ) * (2 * (a : ℝ)) ^ t ≤ D := by
    dsimp [D]
    have h1 : 5 * (a : ℝ) * (2 * (a : ℝ)) ^ t ≤
        5 * (a : ℝ) * (Real.logb 2 (n : ℝ)) ^ (2 * Real.logb 2 (2 * (a : ℝ))) := by gcongr
    have h2 : (0 : ℝ) ≤ 16 * (c : ℝ) * (b : ℝ) * (a : ℝ) ^ 4 := by positivity
    linarith
  calc
    Real.sqrt n * f 1 / D - d
      ≤ Real.sqrt n * f 1 / D := by linarith
    _ ≤ Real.sqrt n * f 1 / (5 * (a : ℝ) * (2 * (a : ℝ)) ^ t) := by gcongr
    _ ≤ f n := hmain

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
  have h := recurse_nat (f := fun k => M (α k F)) hn ha hb hc hd
    (fun i j hi hij => hM_mono hi hij F)
    (fun k m hk hkn hm hmn => by
      rw [← hα_mul k m hk hm F]
      exact hbase k hk hkn (α m F) ⟨m, hm, hmn, rfl⟩)
    (fun k m hk hkn hm hmn => by
      rw [← hα_mul k m hk hm F]
      exact hcomp k hk hkn (α m F) ⟨m, hm, hmn, rfl⟩)
  rwa [hα_one] at h

end Cslib
