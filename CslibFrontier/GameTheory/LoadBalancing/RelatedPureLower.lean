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
import CslibFrontier.GameTheory.LoadBalancing.IdlePadding
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds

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
open Cslib.ForMathlib.Nat Cslib.ForMathlib.Real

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
    0 < relatedPureLowerTierCount k t :=
  Nat.mul_pos (Nat.two_pow_pos _) <|
    Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos k) (Nat.factorial_dvd_factorial ht))
      (Nat.factorial_pos t)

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
  rw [show k - t = k - (t + 1) + 1 by omega, pow_succ, hq,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos (t + 1)), Nat.factorial_succ,
    show (t + 1) * t.factorial * q = t.factorial * (q * (t + 1)) by ring,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos t)]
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
  rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fintype.sum_sigma]
  refine Fin.cases ?_ ?_ r u
  · intro u
    rw [sum_eq_zero fun t _ => sum_eq_zero fun p _ => ite_eq_right fun h =>
      Fin.succ_ne_zero t (congrArg Sigma.fst h), zero_div, Fin.val_zero, Nat.cast_zero]
  · intro t u
    let u₀ : Fin (relatedPureLowerTierCount k (t.val + 1)) := u
    rw [Finset.sum_eq_single t (fun t' _ hne => sum_eq_zero fun p _ => ite_eq_right fun h =>
        hne (Fin.succ_injective _ (congrArg Sigma.fst h))) (fun h => (h (mem_univ _)).elim),
      Fintype.sum_prod_type, Finset.sum_eq_single u₀]
    · simp only [relatedPureLowerNE, relatedPureLower, u₀, ↓reduceIte, Fin.val_succ, sum_const,
        card_univ, Fintype.card_fin, nsmul_eq_mul, pow_succ]
      push_cast
      field_simp [(by positivity : (2 : ℝ) ^ t.val ≠ 0)]
    · exact fun u' _ hne => sum_eq_zero fun v _ => ite_eq_right fun h =>
        hne (by simpa [relatedPureLowerNE, u₀] using h)
    · exact fun h => (h (mem_univ _)).elim

/-- `relatedPureLowerNE k` is a pure Nash equilibrium of `relatedPureLower k`. -/
theorem isPureNash_relatedPureLowerNE (k : ℕ) :
    (relatedPureLower k).toCostGame.IsPureNash (relatedPureLowerNE k) := by
  refine ((relatedPureLower k).isPureNash_iff _).mpr fun ⟨t, u, v⟩ ⟨r, u'⟩ _ => ?_
  rw [relatedPureLowerNE, load_relatedPureLowerNE, load_relatedPureLowerNE]
  simp only [relatedPureLower, Fin.val_succ]
  by_cases hrt : t.val + 1 ≤ r.val
  · cast_linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ t.val / (2 : ℝ) ^ r.val by positivity]
  · have htr : t.val = r.val + (t.val - r.val) := by omega
    rw [htr, pow_add, mul_div_cancel_left₀ _ (by positivity)]
    cast_linarith [htr, (Nat.lt_two_pow_self : (t.val - r.val) + 1 ≤ 2 ^ (t.val - r.val))]

/-- The pure Nash equilibrium `relatedPureLowerNE k` has exact makespan `k`. -/
theorem makespan_relatedPureLowerNE (k : ℕ) :
    (relatedPureLower k).makespan (relatedPureLowerNE k) = (k : ℝ) :=
  le_antisymm (((relatedPureLower k).makespan_le_iff _).mpr fun ⟨r, _⟩ => by
      rw [load_relatedPureLowerNE]
      exact_mod_cast Nat.le_of_lt_succ r.isLt)
    (by
      simpa [load_relatedPureLowerNE] using
        (relatedPureLower k).load_le_makespan (relatedPureLowerNE k)
          ⟨Fin.last k, ⟨0, relatedPureLowerTierCount_pos k le_rfl⟩⟩)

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
  rw [LoadBalancingGame.load_eq_sum_div, div_le_one ((relatedPureLower k).speed_pos j), sum_filter]
  by_cases hS : ∃ i₀, relatedPureLowerOpt k i₀ = j
  · obtain ⟨i₀, rfl⟩ := hS
    rw [Finset.sum_eq_single i₀ (fun i _ hne => ite_eq_right fun heq =>
        hne (relatedPureLowerOpt_injective k heq)) (fun h => (h (mem_univ _)).elim),
      ite_eq_left rfl]
    simp [relatedPureLowerOpt]
  · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun heq => hS ⟨i, heq⟩]
    exact ((relatedPureLower k).speed_pos j).le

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
    exact sum_le_sum fun t ht => by
      rw [relatedPureLowerTierCount_eq_mul_succ k (mem_range.mp ht)]
      nlinarith [Nat.succ_pos t]
  have hsplit1 := sum_range_succ' (relatedPureLowerTierCount k) k
  have hsplit2 := sum_range_succ (relatedPureLowerTierCount k) k
  rw [tierCount_zero] at hsplit1
  rw [pow_succ, mul_right_comm]
  omega

private theorem tierCount_zero_le_card (k : ℕ) :
    2 ^ k * k.factorial ≤ Fintype.card (relatedPureLowerMachine k) := by
  rw [card_relatedPureLowerMachine_eq_sum, ← tierCount_zero k]
  exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.succ_pos k))

private theorem card_relatedPureLowerMachine_two :
    Fintype.card (relatedPureLowerMachine 2) = 13 := by
  rw [card_relatedPureLowerMachine_eq_sum]
  decide

private theorem exp_lt_card_relatedPureLowerMachine {k : ℕ} (hk : 2 ≤ k) :
    Real.exp (k : ℝ) < (Fintype.card (relatedPureLowerMachine k) : ℝ) := by
  have hratio : (2 : ℝ) * (2.72 : ℝ) ^ k ≤ (4 : ℝ) ^ k := by
    rw [show k = 2 + (k - 2) by omega, pow_add, pow_add, ← mul_assoc]
    gcongr <;> norm_num
  have hexpk : Real.exp (k : ℝ) < (2.72 : ℝ) ^ k :=
    (show Real.exp (k : ℝ) = (Real.exp 1) ^ k by rw [← Real.exp_natCast_mul, mul_one]) ▸
      pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num)) (Real.exp_pos 1).le (by omega)
  cast_linarith [four_pow_le_two_mul_two_pow_mul_factorial (by omega : 1 ≤ k),
    tierCount_zero_le_card k]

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
  have hexp_lt : Real.exp (k : ℝ) < (M : ℝ) := exp_lt_card_relatedPureLowerMachine hk
  have hlogM_le : Real.log (M : ℝ) ≤ 3 * (k : ℝ) * Real.log (k : ℝ) := by
    have hMpos : (0 : ℝ) < M := (Real.exp_pos _).trans hexp_lt
    real_log [show (M : ℝ) ≤ (2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k by
        exact_mod_cast (card_relatedPureLowerMachine_le k).trans
          (Nat.mul_le_mul_left _ (Nat.factorial_le_pow k)),
      add_mul_log_two_le (d := 1) (by exact_mod_cast hk : (2 : ℝ) ≤ k) zero_le_one]
  obtain ⟨_, hratio_le_k⟩ := inv_mul_log_div_log_log_le
    (by exact_mod_cast hk : (2 : ℝ) ≤ k) (by norm_num : (0 : ℝ) < 3) hexp_lt hlogM_le
  rw [makespan_relatedPureLowerNE]
  exact (mul_le_mul_of_nonneg_left (optMakespan_relatedPureLower_le_one k) (by positivity)).trans
    (by linarith)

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
  obtain ⟨k, hk2, hMk_le, hm_lt_next⟩ :=
    (Filter.tendsto_atTop_mono (fun k => Nat.lt_two_pow_self.le.trans
      ((Nat.le_mul_of_pos_right _ k.factorial_pos).trans (tierCount_zero_le_card k)))
      Filter.tendsto_id).exists_le_lt_succ
      (show M 2 ≤ m by simpa only [M, card_relatedPureLowerMachine_two] using hm)
  let eJ := (Fintype.equivFin (relatedPureLowerJob k)).symm
  let eM := padEquivFin (relatedPureLowerMachine k) hMk_le
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
  have hexp_lt_m : Real.exp (k : ℝ) < (m : ℝ) :=
    (exp_lt_card_relatedPureLowerMachine hk2).trans_le (by exact_mod_cast hMk_le)
  have hlogm_le : Real.log (m : ℝ) ≤ 5 * (k : ℝ) * Real.log (k : ℝ) := by
    have hmpos : (0 : ℝ) < m := (Real.exp_pos _).trans hexp_lt_m
    real_log [show (m : ℝ) ≤ (2 : ℝ) ^ (k + 2) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) by
        exact_mod_cast hm_lt_next.le.trans ((card_relatedPureLowerMachine_le (k + 1)).trans
          (Nat.mul_le_mul_left _ (Nat.factorial_le_pow (k + 1)))),
      add_mul_log_two_le (d := 2) hk_real (by norm_num), add_one_mul_log_add_one_le hk_real]
  obtain ⟨_, hratio_le_k⟩ :=
    inv_mul_log_div_log_log_le hk_real (by norm_num : (0 : ℝ) < 5) hexp_lt_m hlogm_le
  refine ⟨_, (card_relatedPureLowerJob_le_card_machine k).trans hMk_le,
    padIdle (relatedPureLower k) eJ eM (1 / k) (by positivity),
    padAssign eJ eM (relatedPureLowerNE k),
    isPureNash_padIdle _ _ _ _ (isPureNash_relatedPureLowerNE k) fun ⟨t, u, v⟩ => ?_,
    optMakespan_pos_of_weight_pos _
      (i := eJ.symm ⟨⟨0, by omega⟩,
        (⟨0, relatedPureLowerTierCount_pos k (by omega)⟩, ⟨0, by omega⟩)⟩) (by simp), ?_⟩
  · rw [load_relatedPureLowerNE]
    simp only [relatedPureLower_weight, relatedPureLowerNE_apply, Fin.val_succ, one_div,
      div_inv_eq_mul]
    cast_nlinarith [t.isLt, one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := t.val)]
  · rw [(makespan_padIdle ..).trans (makespan_relatedPureLowerNE k)]
    exact (mul_le_mul_of_nonneg_left
      ((optMakespan_padIdle_le ..).trans (optMakespan_relatedPureLower_le_one k))
      (by positivity)).trans (by linarith)

end Cslib.GameTheory.LoadBalancingGame
