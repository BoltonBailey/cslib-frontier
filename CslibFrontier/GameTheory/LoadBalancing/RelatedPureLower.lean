/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.LoadBalancing.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure Nash price of anarchy lower bound on uniformly related machines

This module formalizes the `Ω(log m / log log m)` lower bound on the pure Nash price of anarchy
for selfish load balancing on uniformly related machines ([CzumajVocking2002]; [Vocking2007],
§20.3.1, Theorem 20.9, pp. 527–528), matching the `O(log m / log log m)` upper bound in
`CslibFrontier.GameTheory.LoadBalancing.PurePoA`.

## Construction

For each parameter `k : ℕ`, we build `relatedPureLower k` with `k + 1` machine tiers
`t ∈ {0, 1, …, k}`:

* Tier `t` contains `relatedPureLowerTierCount k t = 2 ^ (k - t) * (k! / t!)` machines, each of
  speed `2 ^ t`. Thus `m_k = 1` and `m_t = 2 * (t + 1) * m_{t + 1}` for `t < k`, so the total
  machine count satisfies `M_k ≤ 2 ^ (k + 1) * k!`.
* For each `t < k`, there are `m_t = 2 * (t + 1) * m_{t + 1}` jobs of weight `2 ^ t`.
* In the **optimal-like assignment**, each job of type `t` occupies its own tier-`t` machine of
  speed `2 ^ t`, giving load `1` on every machine of tiers `0, …, k - 1` and load `0` on tier `k`,
  so `0 < optMakespan ≤ 1` (for `k ≥ 1`).
* In the **pure Nash assignment** `relatedPureLowerNE k`, the jobs of type `t` are distributed
  evenly (`2 * (t + 1)` jobs per machine) across tier `t + 1` (speed `2 ^ (t + 1)`), giving load
  `t + 1` on every tier-`(t + 1)` machine and load `0` on tier `0`, hence `makespan = k`.
  No job of weight `2 ^ t` on tier `t + 1` can improve by moving to any tier `r`: for `r > t`,
  tier `r` already has load `r ≥ t + 1`; for `r ≤ t`, moving gives load
  `r + 2 ^ (t - r) ≥ r + (t - r + 1) = t + 1`.

Padding `relatedPureLower k` with `m - M_k` idle machines of speed `1 / k` extends the lower bound
from the exact sequence `M_k` to **every** machine count `m ≥ 13` on `Fin m`
(`exists_relatedPureNash_makespan_ge_log_div_log_log`).

## Main definitions

* `Cslib.GameTheory.LoadBalancingGame.relatedPureLowerTierCount`: machine count in tier `t`.
* `Cslib.GameTheory.LoadBalancingGame.relatedPureLowerMachine`,
  `Cslib.GameTheory.LoadBalancingGame.relatedPureLowerJob`: machine and job index types.
* `Cslib.GameTheory.LoadBalancingGame.relatedPureLower`: the `k`-tier uniformly related game.
* `Cslib.GameTheory.LoadBalancingGame.relatedPureLowerNE`: the pure Nash assignment attaining
  makespan `k`.

## Main results

* `Cslib.GameTheory.LoadBalancingGame.isPureNash_relatedPureLowerNE`: `relatedPureLowerNE k` is a
  pure Nash equilibrium.
* `Cslib.GameTheory.LoadBalancingGame.makespan_relatedPureLowerNE`,
  `Cslib.GameTheory.LoadBalancingGame.optMakespan_relatedPureLower_le_one`,
  `Cslib.GameTheory.LoadBalancingGame.optMakespan_relatedPureLower_pos`: exact makespan `k` and
  `0 < optMakespan ≤ 1`.
* `Cslib.GameTheory.LoadBalancingGame.makespan_relatedPureLowerNE_ge_log_div_log_log`:
  `makespan ≥ (1 / 3) * (log |M| / log (log |M|)) * optMakespan` for all `k ≥ 2`.
* `Cslib.GameTheory.LoadBalancingGame.card_relatedPureLowerJob_le_card_machine`: `n ≤ m`.
* `Cslib.GameTheory.LoadBalancingGame.exists_relatedPureNash_makespan_ge_log_div_log_log`
  ([CzumajVocking2002]; [Vocking2007], §20.3.1, Theorem 20.9, pp. 527–528): for every `m ≥ 13`,
  there exist `n ≤ m`, a uniformly related game on `Fin n` jobs and `Fin m` machines with `0 < OPT`,
  and a pure Nash equilibrium attaining `makespan ≥ (1 / 5) * (log m / log (log m)) * OPT`.

## References

* [CzumajVocking2002]
* [Vocking2007]
-/

public section

namespace Cslib.GameTheory.LoadBalancingGame

open Finset

/-- Number of machines in tier `t` of the `k`-tier Czumaj–Vöcking pure PoA lower-bound instance:
`m_t = 2 ^ (k - t) * (k! / t!)`. -/
@[expose] def relatedPureLowerTierCount (k t : ℕ) : ℕ :=
  2 ^ (k - t) * (k.factorial / t.factorial)

/-- Machine index type of the `k`-tier lower-bound instance: tier `t : Fin (k + 1)` paired with a
machine slot within tier `t`. -/
abbrev relatedPureLowerMachine (k : ℕ) : Type :=
  Σ t : Fin (k + 1), Fin (relatedPureLowerTierCount k t.val)

/-- Job index type of the `k`-tier lower-bound instance: for each `t : Fin k`, `2 * (t + 1)` jobs
assigned to each machine in tier `t + 1` under the pure Nash equilibrium. -/
abbrev relatedPureLowerJob (k : ℕ) : Type :=
  Σ t : Fin k, Fin (relatedPureLowerTierCount k (t.val + 1)) × Fin (2 * (t.val + 1))

/-- Every tier `t ≤ k` of `relatedPureLower k` has at least one machine. -/
theorem relatedPureLowerTierCount_pos (k : ℕ) {t : ℕ} (ht : t ≤ k) :
    0 < relatedPureLowerTierCount k t := by
  unfold relatedPureLowerTierCount
  have hq := Nat.div_pos
    (Nat.le_of_dvd (Nat.factorial_pos k) (Nat.factorial_dvd_factorial ht)) (Nat.factorial_pos t)
  positivity

/-- The top tier `k` of `relatedPureLower k` has exactly `1` machine. -/
theorem relatedPureLowerTierCount_last (k : ℕ) : relatedPureLowerTierCount k k = 1 := by
  simp [relatedPureLowerTierCount, Nat.div_self (Nat.factorial_pos k)]

private theorem tierCount_zero (k : ℕ) :
    relatedPureLowerTierCount k 0 = 2 ^ k * k.factorial := by
  simp [relatedPureLowerTierCount]

/-- Tier count recurrence: `m_t = m_{t + 1} * (2 * (t + 1))` for every `t < k`. -/
theorem relatedPureLowerTierCount_eq_mul_succ (k : ℕ) {t : ℕ} (ht : t < k) :
    relatedPureLowerTierCount k t =
      relatedPureLowerTierCount k (t + 1) * (2 * (t + 1)) := by
  unfold relatedPureLowerTierCount
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial ht
  have hq' : k.factorial = t.factorial * (q * (t + 1)) := by
    rw [hq, Nat.factorial_succ]
    ring
  have hpow : 2 ^ (k - t) = 2 ^ (k - (t + 1)) * 2 := by
    rw [show k - t = k - (t + 1) + 1 by omega, pow_succ]
  have h1 : k.factorial / t.factorial = q * (t + 1) := by
    rw [hq', Nat.mul_div_cancel_left _ (Nat.factorial_pos t)]
  have h2 : k.factorial / (t + 1).factorial = q := by
    rw [hq, Nat.mul_div_cancel_left _ (Nat.factorial_pos (t + 1))]
  rw [hpow, h1, h2]
  ring

instance (k : ℕ) : Nonempty (relatedPureLowerMachine k) :=
  ⟨⟨Fin.last k, ⟨0, relatedPureLowerTierCount_pos k le_rfl⟩⟩⟩

/-- **Czumaj–Vöcking pure PoA lower-bound game** ([CzumajVocking2002]; [Vocking2007], §20.3.1,
Theorem 20.9, pp. 527–528): `k + 1` tiers of machines with speeds `2 ^ t`, and `m_t` jobs of
weight `2 ^ t` for each `t < k`. -/
def relatedPureLower (k : ℕ) :
    LoadBalancingGame (relatedPureLowerJob k) (relatedPureLowerMachine k) where
  weight i := (2 : ℝ) ^ i.1.val
  speed j := (2 : ℝ) ^ j.1.val
  weight_nonneg _ := by positivity
  speed_pos _ := by positivity

@[simp] theorem relatedPureLower_weight (k : ℕ) (i : relatedPureLowerJob k) :
    (relatedPureLower k).weight i = (2 : ℝ) ^ i.1.val := by
  simp [relatedPureLower]

@[simp] theorem relatedPureLower_speed (k : ℕ) (j : relatedPureLowerMachine k) :
    (relatedPureLower k).speed j = (2 : ℝ) ^ j.1.val := by
  simp [relatedPureLower]

/-- The worst-case pure Nash equilibrium on `relatedPureLower k`: every job of type `t` goes to
its designated machine in tier `t + 1`. -/
def relatedPureLowerNE (k : ℕ) :
    relatedPureLowerJob k → relatedPureLowerMachine k :=
  fun ⟨t, u, _⟩ => ⟨t.succ, u⟩

@[simp] theorem relatedPureLowerNE_apply (k : ℕ) (t : Fin k)
    (u : Fin (relatedPureLowerTierCount k (t.val + 1))) (v : Fin (2 * (t.val + 1))) :
    relatedPureLowerNE k ⟨t, u, v⟩ = ⟨t.succ, u⟩ := by
  simp [relatedPureLowerNE]

/-- Exact machine load under `relatedPureLowerNE k`: every machine in tier `r` has load `r`. -/
theorem load_relatedPureLowerNE (k : ℕ) (j : relatedPureLowerMachine k) :
    (relatedPureLower k).load (relatedPureLowerNE k) j = (j.1.val : ℝ) := by
  rcases j with ⟨r, u⟩
  rw [LoadBalancingGame.load_eq_sum_div]
  revert u
  refine Fin.cases ?_ ?_ r
  · intro u
    -- Tier `0` receives no jobs under `relatedPureLowerNE`.
    have hempty :
        (univ.filter fun i : relatedPureLowerJob k => relatedPureLowerNE k i = ⟨0, u⟩) = ∅ :=
      filter_eq_empty_iff.mpr fun ⟨t, _, _⟩ _ h => Fin.succ_ne_zero t (congrArg Sigma.fst h)
    rw [hempty, sum_empty, zero_div]
    simp
  · -- Tier `t.succ` receives `2 * (t + 1)` jobs of weight `2 ^ t`, divided by speed `2 ^ (t + 1)`.
    intro t u
    have hfilt :
        (univ.filter fun i : relatedPureLowerJob k => relatedPureLowerNE k i = ⟨t.succ, u⟩) =
          univ.image fun v : Fin (2 * (t.val + 1)) => (⟨t, (u, v)⟩ : relatedPureLowerJob k) :=
      Finset.ext fun ⟨t', u', v'⟩ => by
        rw [mem_filter, mem_image]
        simp only [mem_univ, true_and, relatedPureLowerNE]
        refine ⟨fun h => ?_, ?_⟩
        · cases Fin.succ_injective _ (congrArg Sigma.fst h)
          cases eq_of_heq (Sigma.mk.inj_iff.mp h).2
          exact ⟨v', rfl⟩
        · rintro ⟨v, hv⟩
          cases congrArg Sigma.fst hv
          cases congrArg Prod.fst (eq_of_heq (Sigma.mk.inj_iff.mp hv).2)
          rfl
    have hinj : ∀ v₁ ∈ (univ : Finset (Fin (2 * (t.val + 1)))),
        ∀ v₂ ∈ (univ : Finset (Fin (2 * (t.val + 1)))),
          (⟨t, (u, v₁)⟩ : relatedPureLowerJob k) = ⟨t, (u, v₂)⟩ → v₁ = v₂ :=
      fun _ _ _ _ h => congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
    rw [hfilt, sum_image hinj]
    simp only [relatedPureLower, Fin.val_succ, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, pow_succ]
    have hpow_ne : (2 : ℝ) ^ t.val ≠ 0 := by positivity
    push_cast
    field_simp

/-- `relatedPureLowerNE k` is a pure Nash equilibrium of `relatedPureLower k`. -/
theorem isPureNash_relatedPureLowerNE (k : ℕ) :
    (relatedPureLower k).toCostGame.IsPureNash (relatedPureLowerNE k) := by
  rw [(relatedPureLower k).isPureNash_iff]
  intro ⟨t, u, v⟩ ⟨r, u'⟩ _
  rw [relatedPureLowerNE, load_relatedPureLowerNE, load_relatedPureLowerNE]
  simp only [relatedPureLower, Fin.val_succ]
  by_cases hrt : t.val + 1 ≤ r.val
  · have hrt' : (t.val : ℝ) + 1 ≤ (r.val : ℝ) := by exact_mod_cast hrt
    push_cast
    linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ t.val / (2 : ℝ) ^ r.val by positivity]
  · set d : ℕ := t.val - r.val
    have htr : t.val = r.val + d := by omega
    have hdiv : (2 : ℝ) ^ t.val / (2 : ℝ) ^ r.val = (2 : ℝ) ^ d := by
      rw [htr, pow_add, mul_div_cancel_left₀ _ (by positivity)]
    have h2d : (d : ℝ) + 1 ≤ (2 : ℝ) ^ d := by exact_mod_cast (Nat.lt_two_pow_self : d + 1 ≤ 2 ^ d)
    have htr' : (t.val : ℝ) = (r.val : ℝ) + (d : ℝ) := by exact_mod_cast htr
    rw [hdiv]
    push_cast
    linarith

/-- The pure Nash equilibrium `relatedPureLowerNE k` has exact makespan `k`. -/
theorem makespan_relatedPureLowerNE (k : ℕ) :
    (relatedPureLower k).makespan (relatedPureLowerNE k) = (k : ℝ) := by
  refine le_antisymm (((relatedPureLower k).makespan_le_iff _).mpr fun ⟨r, _⟩ => ?_) ?_
  · rw [load_relatedPureLowerNE]
    exact_mod_cast Nat.le_of_lt_succ r.isLt
  · calc (k : ℝ) = (relatedPureLower k).load (relatedPureLowerNE k)
            ⟨Fin.last k, ⟨0, relatedPureLowerTierCount_pos k le_rfl⟩⟩ := by
          simp [load_relatedPureLowerNE]
      _ ≤ (relatedPureLower k).makespan (relatedPureLowerNE k) :=
          (relatedPureLower k).load_le_makespan _ _

/-- Optimal-like assignment placing each job of type `t` on a distinct machine of tier `t`. -/
private def relatedPureLowerOpt (k : ℕ) :
    relatedPureLowerJob k → relatedPureLowerMachine k :=
  fun ⟨t, p⟩ =>
    ⟨t.castSucc, (finProdFinEquiv p).cast (relatedPureLowerTierCount_eq_mul_succ k t.isLt).symm⟩

private theorem relatedPureLowerOpt_injective (k : ℕ) :
    Function.Injective (relatedPureLowerOpt k) := by
  intro ⟨t₁, p₁⟩ ⟨t₂, p₂⟩ h
  cases Fin.castSucc_injective _ (congrArg Sigma.fst h)
  have hslot := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
  cases finProdFinEquiv.injective (Fin.ext (by simpa only [Fin.val_cast] using hslot))
  rfl

/-- The number of jobs in `relatedPureLower k` never exceeds the number of machines. -/
theorem card_relatedPureLowerJob_le_card_machine (k : ℕ) :
    Fintype.card (relatedPureLowerJob k) ≤ Fintype.card (relatedPureLowerMachine k) :=
  Fintype.card_le_of_injective _ (relatedPureLowerOpt_injective k)

private theorem load_relatedPureLowerOpt_le_one (k : ℕ) (j : relatedPureLowerMachine k) :
    (relatedPureLower k).load (relatedPureLowerOpt k) j ≤ 1 := by
  rw [LoadBalancingGame.load_eq_sum_div]
  set S := univ.filter fun i : relatedPureLowerJob k => relatedPureLowerOpt k i = j
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨i₀, hi₀⟩
  · rw [hEmpty, sum_empty, zero_div]
    norm_num
  · have hAi₀ : relatedPureLowerOpt k i₀ = j := (mem_filter.mp hi₀).2
    have hSing : S = {i₀} := Finset.ext fun i => by
      rw [mem_filter, mem_singleton]
      simp only [mem_univ, true_and]
      exact ⟨fun hi => relatedPureLowerOpt_injective k (hi.trans hAi₀.symm), fun hi => hi ▸ hAi₀⟩
    have ht_eq : i₀.1.val = j.1.val := by
      simpa only [relatedPureLowerOpt, Fin.val_castSucc] using
        congrArg (fun x : relatedPureLowerMachine k => x.1.val) hAi₀
    rw [hSing, sum_singleton]
    simp only [relatedPureLower_weight, relatedPureLower_speed, ht_eq]
    rw [div_self (by positivity)]

/-- The optimal makespan of `relatedPureLower k` is at most `1`. -/
theorem optMakespan_relatedPureLower_le_one (k : ℕ) :
    (relatedPureLower k).optMakespan ≤ 1 :=
  ((relatedPureLower k).optMakespan_le (relatedPureLowerOpt k)).trans
    (((relatedPureLower k).makespan_le_iff _).mpr (load_relatedPureLowerOpt_le_one k))

/-- For `k ≥ 1`, `relatedPureLower k` has strictly positive optimal makespan. -/
theorem optMakespan_relatedPureLower_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < (relatedPureLower k).optMakespan :=
  (relatedPureLower k).optMakespan_pos_of_weight_pos
    (i := ⟨⟨0, hk⟩, (⟨0, relatedPureLowerTierCount_pos k hk⟩, ⟨0, by omega⟩)⟩) (by simp)

private theorem card_relatedPureLowerMachine_eq_sum (k : ℕ) :
    Fintype.card (relatedPureLowerMachine k) =
      ∑ t ∈ range (k + 1), relatedPureLowerTierCount k t := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (relatedPureLowerTierCount k) (k + 1)

/-- Total machine count in `relatedPureLower k` is at most `2 ^ (k + 1) * k!`. -/
theorem card_relatedPureLowerMachine_le (k : ℕ) :
    Fintype.card (relatedPureLowerMachine k) ≤ 2 ^ (k + 1) * k.factorial := by
  rw [card_relatedPureLowerMachine_eq_sum]
  have hsum_le : 2 * (∑ t ∈ range k, relatedPureLowerTierCount k (t + 1)) ≤
      ∑ t ∈ range k, relatedPureLowerTierCount k t := by
    rw [mul_sum]
    refine sum_le_sum fun t ht => ?_
    rw [relatedPureLowerTierCount_eq_mul_succ k (mem_range.mp ht)]
    nlinarith [Nat.succ_pos t]
  have hsplit1 := sum_range_succ' (relatedPureLowerTierCount k) k
  have hsplit2 := sum_range_succ (relatedPureLowerTierCount k) k
  have h0 := tierCount_zero k
  have hpow : 2 * (2 ^ k * k.factorial) = 2 ^ (k + 1) * k.factorial := by
    rw [pow_succ]
    ring
  omega

private theorem tierCount_zero_le_card (k : ℕ) :
    2 ^ k * k.factorial ≤ Fintype.card (relatedPureLowerMachine k) := by
  rw [card_relatedPureLowerMachine_eq_sum, ← tierCount_zero k]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.succ_pos k))

private theorem card_relatedPureLowerMachine_two :
    Fintype.card (relatedPureLowerMachine 2) = 13 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_three]
  norm_num [relatedPureLowerTierCount, Nat.factorial]

private theorem exp_lt_card_relatedPureLowerMachine {k : ℕ} (hk : 2 ≤ k) :
    Real.exp (k : ℝ) < (Fintype.card (relatedPureLowerMachine k) : ℝ) := by
  have hexp1 : Real.exp 1 < (2.72 : ℝ) := Real.exp_one_lt_d9.trans (by norm_num)
  have hratio : (2 : ℝ) * (2.72 : ℝ) ^ k ≤ (4 : ℝ) ^ k := by
    rw [show k = 2 + (k - 2) by omega, pow_add, pow_add, ← mul_assoc]
    gcongr <;> norm_num
  have hexpk : Real.exp (k : ℝ) < (2.72 : ℝ) ^ k := by
    rw [show (k : ℝ) = (k : ℕ) * (1 : ℝ) by ring, Real.exp_natCast_mul]
    exact pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by omega)
  have h4 : (4 : ℝ) ^ k ≤ 2 * ((2 ^ k * k.factorial : ℕ) : ℝ) := by
    exact_mod_cast Nat.four_pow_le_two_mul_two_pow_mul_factorial (by omega : 1 ≤ k)
  have hcard :
      ((2 ^ k * k.factorial : ℕ) : ℝ) ≤ (Fintype.card (relatedPureLowerMachine k) : ℝ) := by
    exact_mod_cast tierCount_zero_le_card k
  linarith

/-- **Asymptotic pure PoA lower bound along the `k`-tier family**: for every `k ≥ 2`,
`relatedPureLowerNE k` achieves makespan at least
`(1 / 3) * (log |M| / log (log |M|)) * optMakespan`. -/
theorem makespan_relatedPureLowerNE_ge_log_div_log_log {k : ℕ} (hk : 2 ≤ k) :
    (1 / 3 : ℝ) *
      (Real.log (Fintype.card (relatedPureLowerMachine k)) /
        Real.log (Real.log (Fintype.card (relatedPureLowerMachine k)))) *
      (relatedPureLower k).optMakespan ≤
        (relatedPureLower k).makespan (relatedPureLowerNE k) := by
  set M : ℕ := Fintype.card (relatedPureLowerMachine k)
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp_lt : Real.exp (k : ℝ) < (M : ℝ) := exp_lt_card_relatedPureLowerMachine hk
  have hM_le : (M : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k := by
    exact_mod_cast (card_relatedPureLowerMachine_le k).trans
      (Nat.mul_le_mul_left _ (Nat.factorial_le_pow k))
  have hlogM_le : Real.log (M : ℝ) ≤ 3 * (k : ℝ) * Real.log (k : ℝ) := by
    calc Real.log (M : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k) :=
          Real.log_le_log ((Real.exp_pos _).trans hexp_lt) hM_le
      _ = ((k : ℝ) + 1) * Real.log 2 + (k : ℝ) * Real.log (k : ℝ) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast
          rfl
      _ ≤ 3 * (k : ℝ) * Real.log (k : ℝ) := by
          nlinarith [Real.add_mul_log_two_le (d := 1) hk_real zero_le_one,
            Real.log_pos (by linarith : (1 : ℝ) < k)]
  obtain ⟨_, hratio_le_k⟩ :=
    Real.inv_mul_log_div_log_log_le hk_real (by norm_num : (0 : ℝ) < 3) hexp_lt hlogM_le
  rw [makespan_relatedPureLowerNE]
  calc (1 / 3 : ℝ) * (Real.log (M : ℝ) / Real.log (Real.log (M : ℝ))) *
          (relatedPureLower k).optMakespan
      ≤ (1 / 3 : ℝ) * (Real.log (M : ℝ) / Real.log (Real.log (M : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left (optMakespan_relatedPureLower_le_one k) (by positivity)
    _ ≤ (k : ℝ) := by linarith

/-- **Uniformly related pure PoA lower bound for all `m ≥ 13`** ([CzumajVocking2002];
[Vocking2007], §20.3.1, Theorem 20.9, pp. 527–528): for every `m ≥ 13`, there exist `n ≤ m`, a
finite uniformly related load-balancing game on `Fin n` jobs and `Fin m` machines with `0 < OPT`,
and a pure Nash equilibrium attaining makespan at least
`(1 / 5) * (log m / log (log m)) * OPT`. -/
theorem exists_relatedPureNash_makespan_ge_log_div_log_log {m : ℕ} [NeZero m] (hm : 13 ≤ m) :
    ∃ (n : ℕ) (_ : n ≤ m) (G : LoadBalancingGame (Fin n) (Fin m)) (A : Fin n → Fin m),
      G.toCostGame.IsPureNash A ∧
      0 < G.optMakespan ∧
      (1 / 5 : ℝ) * (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) * G.optMakespan ≤
        G.makespan A := by
  let M : ℕ → ℕ := fun k => Fintype.card (relatedPureLowerMachine k)
  -- Pick the largest `k ≥ 2` with `M k ≤ m`.
  have hS_ne : ((range (m + 1)).filter fun k => 2 ≤ k ∧ M k ≤ m).Nonempty := by
    refine ⟨2, mem_filter.mpr ⟨mem_range.mpr (by omega), le_rfl, ?_⟩⟩
    dsimp only [M]
    rw [card_relatedPureLowerMachine_two]
    exact hm
  obtain ⟨k, hk_mem, hk_max⟩ :=
    exists_max_image ((range (m + 1)).filter fun k => 2 ≤ k ∧ M k ≤ m) id hS_ne
  obtain ⟨_, hk2, hMk_le⟩ := mem_filter.mp hk_mem
  have hm_lt_next : m < M (k + 1) := by
    by_contra hle
    push Not at hle
    have h2k : k + 1 < M (k + 1) := by
      dsimp only [M]
      have h1 := tierCount_zero_le_card (k + 1)
      have h2 := Nat.le_mul_of_pos_right (2 ^ (k + 1)) (Nat.factorial_pos (k + 1))
      have h3 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      omega
    have := hk_max (k + 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hle⟩)
    dsimp only [id_eq] at this
    omega
  -- Reindex `relatedPureLower k` into `Fin n` jobs and the first `M k` machines of `Fin m`,
  -- padding the remaining `m - M k` idle machines with speed `1 / k`.
  let n : ℕ := Fintype.card (relatedPureLowerJob k)
  let eJ : Fin n ≃ relatedPureLowerJob k := (Fintype.equivFin (relatedPureLowerJob k)).symm
  let eM : Fin (M k) ≃ relatedPureLowerMachine k :=
    (Fintype.equivFin (relatedPureLowerMachine k)).symm
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let G : LoadBalancingGame (Fin n) (Fin m) :=
    { weight := fun i => (relatedPureLower k).weight (eJ i)
      speed := fun j =>
        if h : j.val < M k then (relatedPureLower k).speed (eM ⟨j.val, h⟩) else 1 / (k : ℝ)
      weight_nonneg := fun i => (relatedPureLower k).weight_nonneg (eJ i)
      speed_pos := fun j => by
        split_ifs
        · exact (relatedPureLower k).speed_pos _
        · positivity }
  let embedM : relatedPureLowerMachine k → Fin m := fun x =>
    ⟨(eM.symm x).val, lt_of_lt_of_le (eM.symm x).isLt hMk_le⟩
  let A : Fin n → Fin m := fun i => embedM (relatedPureLowerNE k (eJ i))
  let Aopt : Fin n → Fin m := fun i => embedM (relatedPureLowerOpt k (eJ i))
  -- Helper computing `G.load (fun i => embedM (B (eJ i))) j` for any `B`.
  have hload_embed (B : relatedPureLowerJob k → relatedPureLowerMachine k) (j : Fin m) :
      G.load (fun i => embedM (B (eJ i))) j =
        if h : j.val < M k then (relatedPureLower k).load B (eM ⟨j.val, h⟩) else 0 := by
    rw [LoadBalancingGame.load_eq_sum_div]
    by_cases h : j.val < M k
    · simp only [G, dite_eq_left h, LoadBalancingGame.load_eq_sum_div]
      congr 1
      refine Finset.sum_nbij (fun i => eJ i) (fun i hi => ?_) (fun _ _ _ _ hEq => eJ.injective hEq)
        (fun x hx => ⟨eJ.symm x, ?_, eJ.apply_symm_apply x⟩) fun _ _ => rfl
      · simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact eM.symm_apply_eq.mp (Fin.ext (congrArg (Fin.val : Fin m → ℕ) hi))
      · simp only [mem_coe, mem_filter, mem_univ, true_and] at hx ⊢
        exact Fin.ext (by simp [embedM, hx])
    · rw [dite_eq_right h, filter_eq_empty_iff.mpr fun i _ hi =>
        h (congrArg Fin.val hi ▸ (eM.symm (B (eJ i))).isLt), sum_empty, zero_div]
  have hA_isNE : G.toCostGame.IsPureNash A := by
    rw [G.isPureNash_iff]
    intro i j _
    have hAi_lt : (A i).val < M k := (eM.symm _).isLt
    have hloadAi : G.load A (A i) =
        (relatedPureLower k).load (relatedPureLowerNE k) (relatedPureLowerNE k (eJ i)) := by
      simpa only [dite_eq_left hAi_lt, show (⟨(A i).val, hAi_lt⟩ : Fin (M k)) =
        eM.symm (relatedPureLowerNE k (eJ i)) from Fin.ext rfl, eM.apply_symm_apply] using
        hload_embed (relatedPureLowerNE k) (A i)
    have hloadAj : G.load A j =
        if h : j.val < M k then
          (relatedPureLower k).load (relatedPureLowerNE k) (eM ⟨j.val, h⟩) else 0 :=
      hload_embed (relatedPureLowerNE k) j
    rw [hloadAi, hloadAj]
    by_cases hj : j.val < M k
    · simp only [G, dite_eq_left hj]
      exact (relatedPureLower k).isPureNash_load_le (isPureNash_relatedPureLowerNE k)
        (eJ i) (eM ⟨j.val, hj⟩)
    · rw [dite_eq_right hj, zero_add, load_relatedPureLowerNE]
      simp only [G, dite_eq_right hj, relatedPureLower_weight, relatedPureLowerNE, Fin.val_succ,
        one_div, div_inv_eq_mul]
      have hlt_k : ((eJ i).1.val : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast (eJ i).1.isLt
      push_cast
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := (eJ i).1.val)]
  have hmsA : G.makespan A = (k : ℝ) := by
    refine le_antisymm ((G.makespan_le_iff A).mpr fun j => ?_) ?_
    · rw [hload_embed (relatedPureLowerNE k) j]
      split_ifs with hj
      · rw [load_relatedPureLowerNE]
        exact_mod_cast Nat.le_of_lt_succ (eM ⟨j.val, hj⟩).1.isLt
      · positivity
    · let jtop : Fin m := embedM ⟨Fin.last k, ⟨0, relatedPureLowerTierCount_pos k le_rfl⟩⟩
      have htop_lt : jtop.val < M k := (eM.symm _).isLt
      have hfin : (⟨jtop.val, htop_lt⟩ : Fin (M k)) =
          eM.symm ⟨Fin.last k, ⟨0, relatedPureLowerTierCount_pos k le_rfl⟩⟩ := Fin.ext rfl
      calc (k : ℝ) = G.load A jtop := by
            rw [hload_embed (relatedPureLowerNE k) jtop, dite_eq_left htop_lt, hfin,
              eM.apply_symm_apply, load_relatedPureLowerNE]
            simp
        _ ≤ G.makespan A := G.load_le_makespan A jtop
  have hopt_le1 : G.optMakespan ≤ 1 := by
    refine (G.optMakespan_le Aopt).trans ((G.makespan_le_iff Aopt).mpr fun j => ?_)
    rw [hload_embed (relatedPureLowerOpt k) j]
    split_ifs
    · exact load_relatedPureLowerOpt_le_one k _
    · exact zero_le_one
  have hopt_pos : 0 < G.optMakespan :=
    G.optMakespan_pos_of_weight_pos
      (i := eJ.symm ⟨⟨0, by omega⟩,
        (⟨0, relatedPureLowerTierCount_pos k (by omega)⟩, ⟨0, by omega⟩)⟩)
      (by simp [G])
  -- Asymptotic bound: `(1 / 5) * (log m / log (log m)) ≤ k`.
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hexp_lt_m : Real.exp (k : ℝ) < (m : ℝ) :=
    (exp_lt_card_relatedPureLowerMachine hk2).trans_le (by exact_mod_cast hMk_le)
  have hm_le : (m : ℝ) ≤ (2 : ℝ) ^ (k + 2) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
    exact_mod_cast hm_lt_next.le.trans ((card_relatedPureLowerMachine_le (k + 1)).trans
      (Nat.mul_le_mul_left _ (Nat.factorial_le_pow (k + 1))))
  have hlogm_le : Real.log (m : ℝ) ≤ 5 * (k : ℝ) * Real.log (k : ℝ) := by
    calc Real.log (m : ℝ)
        ≤ Real.log ((2 : ℝ) ^ (k + 2) * ((k + 1 : ℕ) : ℝ) ^ (k + 1)) :=
          Real.log_le_log ((Real.exp_pos _).trans hexp_lt_m) hm_le
      _ = ((k : ℝ) + 2) * Real.log 2 + ((k : ℝ) + 1) * Real.log ((k : ℝ) + 1) := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
          push_cast
          ring
      _ ≤ 5 * (k : ℝ) * Real.log (k : ℝ) := by
          linarith [Real.add_mul_log_two_le (d := 2) hk_real (by norm_num),
            Real.add_one_mul_log_add_one_le hk_real]
  obtain ⟨_, hratio_le_k⟩ :=
    Real.inv_mul_log_div_log_log_le hk_real (by norm_num : (0 : ℝ) < 5) hexp_lt_m hlogm_le
  have hn_le : n ≤ m := (card_relatedPureLowerJob_le_card_machine k).trans hMk_le
  refine ⟨n, hn_le, G, A, hA_isNE, hopt_pos, ?_⟩
  rw [hmsA]
  calc (1 / 5 : ℝ) * (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) * G.optMakespan
      ≤ (1 / 5 : ℝ) * (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) * 1 :=
        mul_le_mul_of_nonneg_left hopt_le1 (by positivity)
    _ ≤ (k : ℝ) := by linarith

end Cslib.GameTheory.LoadBalancingGame
