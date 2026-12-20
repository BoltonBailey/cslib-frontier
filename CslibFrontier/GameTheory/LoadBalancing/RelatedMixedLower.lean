/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.LoadBalancing.MixedNash
public import CslibFrontier.GameTheory.LoadBalancing.RelatedPureLower
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.GameTheory.LoadBalancing.BallsIntoBins
import CslibFrontier.GameTheory.LoadBalancing.IdlePadding
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mixed Nash price of anarchy lower bound on uniformly related machines

This module formalizes the Czumaj–Vöcking `Ω(log m / log log log m)` lower bound on the mixed
Nash price of anarchy for selfish load balancing on uniformly related machines
([CzumajVocking2002]; [Vocking2007], §20.5, Theorem 20.18, pp. 536–537), matching the
`O(log m / log log log m)` upper bound in
`CslibFrontier.GameTheory.LoadBalancing.RelatedMixedPoA`.

## Construction

For parameters `k, B : ℕ` (`k ≥ 1`, `B ≥ 2`), `relatedMixedLower k B` replicates the `k + 1` speed
tiers of `relatedPureLower k` by a factor `B`:

* **Machines** (`RelatedMixedLowerMachine k B`): tier `t` (`0 ≤ t ≤ k`) has `B * m_t` machines of
  speed `2 ^ t`, where `m_t = relatedPureLowerTierCount k t = 2 ^ (k - t) * (k! / t!)`. In
  particular, the top tier `k` has `B` machines of speed `2 ^ k`, and total machines equal
  `B * M_k ≤ B * 2 ^ (k + 1) * k!`.
* **Jobs** (`RelatedMixedLowerJob k B`):
  - For each lower tier `t < k - 1`, `B * m_t = 2 * (t + 1) * (B * m_{t + 1})` jobs of weight
    `2 ^ t` (`RelatedMixedLowerDetJob k B`), playing **purely** on their designated machines in
    tier `t + 1` (exact load `t + 1`).
  - For the top job class `t = k - 1`, `(2 * k - 1) * B` jobs of weight `2 ^ (k - 1)`, each
    mixing **uniformly** (`1 / B`) across all `B` machines of tier `k` (expected load
    `k - 1 / 2`, deviation cost `k - 1 / (2 * B) ≤ k`).
* **Optimal makespan and task count**: mapping every lower job of type `t < k - 1` injectively to
  a tier-`t` machine and every top job injectively into tier `k - 1` (which has `2 * k * B`
  machines) gives an injective assignment of load at most `1`, proving simultaneously
  `Fintype.card (RelatedMixedLowerJob k B) ≤ Fintype.card (RelatedMixedLowerMachine k B)` and
  `0 < optMakespan ≤ 1`.
* **Mixed Nash equilibrium and balls-into-bins lower bound**: because lower jobs play purely, the
  product distribution collapses onto uniform throws of `n' = (2 * k - 1) * B` balls into the `B`
  top-tier bins (each ball contributing load `1 / 2`). Applying `ballsIntoBins_mul_tail_ge_half`
  with `B = k ^ (18 * k)` (`k ≥ 16`) and `d = ⌊4 * k * log k / log (log k)⌋₊` yields
  `expectedMakespan ≥ d / 4 ≥ (1 / 60) * (log |M| / log (log (log |M|))) * OPT`.
* **Arbitrary machine counts `m ≥ 16`** (`exists_relatedMixedNash_makespan_ge_log_div_log_log_log`,
  [Vocking2007], Theorem 20.18): padding `relatedMixedLower k (k ^ (18 * k))` with idle machines of
  speed `1 / k` (`padIdle`) extends the lower bound (preserving `n ≤ m`) to all `m ≥ M(16)`, while
  `unitIdenticalGame m` handles `16 ≤ m < M(16)`, giving a uniform constant `1 / 3200` for every
  `m ≥ 16`.

## Main definitions

* `Cslib.GameTheory.LoadBalancingGame.RelatedMixedLowerMachine`,
  `Cslib.GameTheory.LoadBalancingGame.RelatedMixedLowerDetJob`,
  `Cslib.GameTheory.LoadBalancingGame.RelatedMixedLowerJob`: machine and job index types.
* `Cslib.GameTheory.LoadBalancingGame.relatedMixedLower`: the `(k, B)` uniformly related game.
* `Cslib.GameTheory.LoadBalancingGame.relatedMixedLowerNE`: the mixed Nash strategy profile.

## Main results

* `Cslib.GameTheory.LoadBalancingGame.card_relatedMixedLowerJob_le_card_machine`: `n ≤ m`.
* `Cslib.GameTheory.LoadBalancingGame.isMixedNash_relatedMixedLowerNE`: `relatedMixedLowerNE k B`
  is a mixed Nash equilibrium for `1 ≤ k` and `1 ≤ B`.
* `Cslib.GameTheory.LoadBalancingGame.optMakespan_relatedMixedLower_le_one`,
  `Cslib.GameTheory.LoadBalancingGame.optMakespan_relatedMixedLower_pos`: `0 < optMakespan ≤ 1`.
* `Cslib.GameTheory.LoadBalancingGame.expectedMakespan_relatedMixedLowerNE_ge_log_div_log_log_log`:
  for `k ≥ 16` and `B = k ^ (18 * k)`,
  `expectedMakespan ≥ (1 / 60) * (log |M| / log (log (log |M|))) * optMakespan`.
* `Cslib.GameTheory.LoadBalancingGame.exists_relatedMixedNash_makespan_ge_log_div_log_log_log`
  ([CzumajVocking2002]; [Vocking2007], Theorem 20.18): for every `m ≥ 16`, there exist `n ≤ m`,
  a uniformly related game on `Fin n` jobs and `Fin m` machines with `0 < OPT`, and a mixed Nash
  equilibrium attaining `expectedMakespan ≥ (1 / 3200) * (log m / log (log (log m))) * OPT`.

## References

* [CzumajVocking2002]
* [Vocking2007]
-/

public section

namespace Cslib.GameTheory.LoadBalancingGame

open Finset
open Cslib.ForMathlib.Real

private theorem relatedTierCount_pred {k : ℕ} (hk : 1 ≤ k) :
    relatedPureLowerTierCount k (k - 1) = 2 * k := by
  have h := relatedPureLowerTierCount_eq_mul_succ k (t := k - 1) (by omega)
  rwa [Nat.sub_add_cancel hk, relatedPureLowerTierCount_last, one_mul] at h

/-- Machine index for the `(k, B)` uniformly related mixed PoA lower-bound game: `B` replicated
copies of the `k + 1` speed tiers of `relatedPureLowerMachine k`. -/
structure RelatedMixedLowerMachine (k B : ℕ) where
  /-- Speed tier `t ∈ {0, …, k}` (machine speed `2 ^ t`). -/
  tier : Fin (k + 1)
  /-- Machine slot within `tier`. -/
  slot : Fin (relatedPureLowerTierCount k tier.val)
  /-- Replication copy index in `Fin B`. -/
  copy : Fin B
  deriving DecidableEq

/-- Lower-tier deterministic job index (tiers `t < k - 1`) in `relatedMixedLower k B`. -/
structure RelatedMixedLowerDetJob (k B : ℕ) where
  /-- Job weight tier `t < k - 1` (job weight `2 ^ t`). -/
  tier : Fin (k - 1)
  /-- Target machine slot in tier `tier + 1`. -/
  slot : Fin (relatedPureLowerTierCount k (tier.val + 1))
  /-- Local job index among the `2 * (tier + 1)` jobs assigned to `(tier + 1, slot, copy)`. -/
  idx : Fin (2 * (tier.val + 1))
  /-- Replication copy index in `Fin B`. -/
  copy : Fin B
  deriving DecidableEq

/-- Job index type for `relatedMixedLower k B`: lower-tier deterministic jobs plus
`(2 * k - 1) * B` top-tier randomizing jobs. -/
abbrev RelatedMixedLowerJob (k B : ℕ) : Type :=
  RelatedMixedLowerDetJob k B ⊕ Fin ((2 * k - 1) * B)

private def relatedMixedLowerMachineEquiv (k B : ℕ) :
    RelatedMixedLowerMachine k B ≃ relatedPureLowerMachine k × Fin B where
  toFun m := (⟨m.tier, m.slot⟩, m.copy)
  invFun := fun (⟨t, s⟩, c) => ⟨t, s, c⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def relatedMixedLowerDetJobEquiv (k B : ℕ) :
    RelatedMixedLowerDetJob k B ≃
      (Σ t : Fin (k - 1),
        Fin (relatedPureLowerTierCount k (t.val + 1)) × Fin (2 * (t.val + 1))) ×
        Fin B where
  toFun x := (⟨x.tier, (x.slot, x.idx)⟩, x.copy)
  invFun := fun (⟨t, s, i⟩, c) => ⟨t, s, i, c⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (k B : ℕ) : Finite (RelatedMixedLowerMachine k B) :=
  Finite.of_equiv _ (relatedMixedLowerMachineEquiv k B).symm

noncomputable instance (k B : ℕ) : Fintype (RelatedMixedLowerMachine k B) :=
  Fintype.ofFinite _

instance (k B : ℕ) [NeZero B] : Nonempty (RelatedMixedLowerMachine k B) :=
  ⟨⟨Fin.last k, ⟨0, relatedPureLowerTierCount_pos k le_rfl⟩, 0⟩⟩

instance (k B : ℕ) : Finite (RelatedMixedLowerDetJob k B) :=
  Finite.of_equiv _ (relatedMixedLowerDetJobEquiv k B).symm

noncomputable instance (k B : ℕ) : Fintype (RelatedMixedLowerDetJob k B) :=
  Fintype.ofFinite _

private theorem card_relatedMixedLowerMachine (k B : ℕ) :
    Fintype.card (RelatedMixedLowerMachine k B) =
      Fintype.card (relatedPureLowerMachine k) * B := by
  rw [Fintype.card_congr (relatedMixedLowerMachineEquiv k B), Fintype.card_prod, Fintype.card_fin]

private theorem card_relatedMixedLowerMachine_le (k B : ℕ) :
    Fintype.card (RelatedMixedLowerMachine k B) ≤ 2 ^ (k + 1) * k ^ k * B := by
  rw [card_relatedMixedLowerMachine]
  exact Nat.mul_le_mul_right B ((card_relatedPureLowerMachine_le k).trans
    (Nat.mul_le_mul_left _ (Nat.factorial_le_pow k)))

/-- The designated top-tier machine `(tier k, slot 0, copy b)`. -/
private def relatedMixedTopMachine (k B : ℕ) (b : Fin B) : RelatedMixedLowerMachine k B :=
  ⟨Fin.last k, ⟨0, relatedPureLowerTierCount_pos k le_rfl⟩, b⟩

/-- The pure machine assigned to a lower-tier job under `relatedMixedLowerNE k B`. -/
private def relatedMixedDetTarget (k B : ℕ) (x : RelatedMixedLowerDetJob k B) :
    RelatedMixedLowerMachine k B :=
  ⟨⟨x.tier.val + 1, by omega⟩, x.slot, x.copy⟩

/-- **Czumaj–Vöcking mixed PoA lower-bound game** ([CzumajVocking2002]; [Vocking2007],
Theorem 20.18): `B` copies of `k + 1` speed tiers (`2 ^ t`), lower-tier jobs of weights
`2 ^ t` (`t < k - 1`), and `(2 * k - 1) * B` top-tier jobs of weight `2 ^ (k - 1)`. -/
@[expose] def relatedMixedLower (k B : ℕ) :
    LoadBalancingGame (RelatedMixedLowerJob k B) (RelatedMixedLowerMachine k B) where
  weight
    | Sum.inl x => (2 : ℝ) ^ x.tier.val
    | Sum.inr _ => (2 : ℝ) ^ (k - 1)
  speed j := (2 : ℝ) ^ j.tier.val
  weight_nonneg i := by cases i <;> positivity
  speed_pos _ := by positivity

/-- The worst-case mixed Nash equilibrium profile on `relatedMixedLower k B`: lower-tier jobs play
purely on tier `t + 1`, while the `(2 * k - 1) * B` top jobs mix uniformly across the `B` machines
of tier `k`. -/
@[expose] noncomputable def relatedMixedLowerNE (k B : ℕ) :
    RelatedMixedLowerJob k B → RelatedMixedLowerMachine k B → ℝ
  | Sum.inl x, j => if j = ⟨⟨x.tier.val + 1, by omega⟩, x.slot, x.copy⟩ then 1 else 0
  | Sum.inr _, j => if j.tier = Fin.last k then 1 / (B : ℝ) else 0

private theorem relatedMixedLowerNE_inl (k B : ℕ) (x : RelatedMixedLowerDetJob k B)
    (j : RelatedMixedLowerMachine k B) :
    relatedMixedLowerNE k B (Sum.inl x) j = if j = relatedMixedDetTarget k B x then 1 else 0 :=
  rfl

/-- Optimal-like injective assignment mapping every job to a distinct machine of equal speed. -/
private def relatedMixedLowerOpt (k B : ℕ) :
    RelatedMixedLowerJob k B → RelatedMixedLowerMachine k B
  | Sum.inl x =>
      ⟨⟨x.tier.val, by have := x.tier.isLt; omega⟩,
        (finProdFinEquiv (x.slot, x.idx)).cast
          (relatedPureLowerTierCount_eq_mul_succ k (t := x.tier.val)
            (by have := x.tier.isLt; omega)).symm,
        x.copy⟩
  | Sum.inr r =>
      let q : Fin (2 * k - 1) × Fin B := finProdFinEquiv.symm r
      have hk : 1 ≤ k := by
        have hpos : 0 < (2 * k - 1) * B := Fin.pos r
        have : 0 < 2 * k - 1 := Nat.pos_of_mul_pos_right hpos
        omega
      ⟨⟨k - 1, by omega⟩, ⟨q.1.val, by rw [relatedTierCount_pred hk]; omega⟩, q.2⟩

private theorem RelatedMixedLowerMachine.ext_val {k B : ℕ}
    {m₁ m₂ : RelatedMixedLowerMachine k B}
    (ht : m₁.tier = m₂.tier) (hs : m₁.slot.val = m₂.slot.val) (hc : m₁.copy = m₂.copy) :
    m₁ = m₂ := by
  cases m₁
  cases m₂
  cases ht
  exact congrArg₂ _ (Fin.ext hs) hc

private theorem relatedMixedLowerOpt_injective (k B : ℕ) :
    Function.Injective (relatedMixedLowerOpt k B) := by
  rintro (⟨t₁, s₁, idx₁, b₁⟩ | r₁) (⟨t₂, s₂, idx₂, b₂⟩ | r₂) h
  · obtain rfl : b₁ = b₂ := congrArg RelatedMixedLowerMachine.copy h
    obtain rfl : t₁ = t₂ := Fin.ext (by
      simpa only [relatedMixedLowerOpt] using congrArg (fun m => m.tier.val) h)
    have hp := finProdFinEquiv.injective (Fin.ext (by
      simpa only [relatedMixedLowerOpt, Fin.val_cast] using congrArg (fun m => m.slot.val) h))
    cases hp
    rfl
  · exact (t₁.isLt.ne (congrArg (fun m => m.tier.val) h)).elim
  · exact (t₂.isLt.ne' (congrArg (fun m => m.tier.val) h)).elim
  · exact congrArg Sum.inr <| finProdFinEquiv.symm.injective <| Prod.ext
      (Fin.ext (by simpa only [relatedMixedLowerOpt] using congrArg (fun m => m.slot.val) h))
      (congrArg RelatedMixedLowerMachine.copy h)

/-- The number of jobs in `relatedMixedLower k B` never exceeds the number of machines. -/
theorem card_relatedMixedLowerJob_le_card_machine (k B : ℕ) :
    Fintype.card (RelatedMixedLowerJob k B) ≤ Fintype.card (RelatedMixedLowerMachine k B) :=
  Fintype.card_le_of_injective _ (relatedMixedLowerOpt_injective k B)

private theorem load_relatedMixedLowerOpt_le_one (k B : ℕ) (j : RelatedMixedLowerMachine k B) :
    (relatedMixedLower k B).load (relatedMixedLowerOpt k B) j ≤ 1 := by
  rw [LoadBalancingGame.load_eq_sum_div, div_le_one ((relatedMixedLower k B).speed_pos j),
    sum_filter]
  by_cases hS : ∃ i₀, relatedMixedLowerOpt k B i₀ = j
  · obtain ⟨i₀, rfl⟩ := hS
    rw [Finset.sum_eq_single i₀
      (fun i _ hne => ite_eq_right fun heq => hne (relatedMixedLowerOpt_injective k B heq))
      (fun h => (h (mem_univ _)).elim), ite_eq_left rfl]
    cases i₀ <;> rfl
  · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun heq => hS ⟨i, heq⟩]
    exact ((relatedMixedLower k B).speed_pos j).le

/-- The optimal makespan of `relatedMixedLower k B` is at most `1`. -/
theorem optMakespan_relatedMixedLower_le_one (k B : ℕ) [NeZero B] :
    (relatedMixedLower k B).optMakespan ≤ 1 :=
  ((relatedMixedLower k B).optMakespan_le (relatedMixedLowerOpt k B)).trans
    (((relatedMixedLower k B).makespan_le_iff _).mpr (load_relatedMixedLowerOpt_le_one k B))

private theorem two_pow_sub_one_div_two_pow {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ (k - 1) / (2 : ℝ) ^ k = 1 / 2 := by
  have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hpow, div_mul_eq_div_div, div_self (by positivity)]

private theorem add_two_pow_div_ge {a b : ℕ} (h : b ≤ a) :
    (a : ℝ) + 1 ≤ (b : ℝ) + (2 : ℝ) ^ a / (2 : ℝ) ^ b := by
  have h2 : ((a - b : ℕ) : ℝ) + 1 ≤ (2 : ℝ) ^ (a - b) := by
    exact_mod_cast (Nat.lt_two_pow_self : a - b + 1 ≤ 2 ^ (a - b))
  rw [← Nat.add_sub_cancel' h, pow_add, mul_div_cancel_left₀ _ (by positivity), Nat.cast_add]
  linarith

/-- For `k ≥ 1` and `B ≥ 1`, `relatedMixedLower k B` has strictly positive optimal makespan. -/
theorem optMakespan_relatedMixedLower_pos (k B : ℕ) [NeZero B] (hk : 1 ≤ k) :
    0 < (relatedMixedLower k B).optMakespan :=
  (relatedMixedLower k B).optMakespan_pos_of_weight_pos
    (i := Sum.inr ⟨0, Nat.mul_pos (by omega) (NeZero.pos B)⟩) (by simp [relatedMixedLower])

/-- Exact expected load of every machine under `relatedMixedLowerNE k B`: machines in tier `r < k`
have expected load `r`, while machines in tier `k` have expected load `k - 1 / 2`. -/
theorem expectedLoad_relatedMixedLowerNE {k B : ℕ} [NeZero B] (hk : 1 ≤ k)
    (j : RelatedMixedLowerMachine k B) :
    (relatedMixedLower k B).expectedLoad (relatedMixedLowerNE k B) j =
      if j.tier = Fin.last k then (k : ℝ) - 1 / 2 else (j.tier.val : ℝ) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  rw [expectedLoad, Fintype.sum_sum_type]
  rcases j with ⟨r, u, b⟩
  have hdet_zero : (r = Fin.last k ∨ r.val = 0) →
      ∑ x : RelatedMixedLowerDetJob k B,
        relatedMixedLowerNE k B (Sum.inl x) ⟨r, u, b⟩ *
          ((relatedMixedLower k B).weight (Sum.inl x) /
            (relatedMixedLower k B).speed ⟨r, u, b⟩) = 0 := fun hr =>
    sum_eq_zero fun x _ => by
      have hne : (⟨r, u, b⟩ : RelatedMixedLowerMachine k B) ≠ relatedMixedDetTarget k B x := by
        intro h
        have hv := congrArg (fun m : RelatedMixedLowerMachine k B => m.tier.val) h
        simp only [relatedMixedDetTarget] at hv
        rcases hr with rfl | hr0
        · simp only [Fin.val_last] at hv
          omega
        · omega
      rw [relatedMixedLowerNE_inl, ite_eq_right hne, zero_mul]
  by_cases hlast : r = Fin.last k
  · subst hlast
    -- No lower-tier job targets tier `k`.
    rw [ite_eq_left rfl, hdet_zero (.inl rfl), zero_add]
    simp only [relatedMixedLowerNE, ↓reduceIte, relatedMixedLower, Fin.val_last,
      two_pow_sub_one_div_two_pow hk, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_ofNat, Nat.cast_one]
    field_simp [hB_pos.ne']
  · rw [ite_eq_right hlast]
    -- No top-tier job targets tier `r < k`.
    have hright : ∑ i : Fin ((2 * k - 1) * B),
        relatedMixedLowerNE k B (Sum.inr i) ⟨r, u, b⟩ *
          ((relatedMixedLower k B).weight (Sum.inr i) /
            (relatedMixedLower k B).speed ⟨r, u, b⟩) = 0 :=
      sum_eq_zero fun _ _ => by simp only [relatedMixedLowerNE, ite_eq_right hlast, zero_mul]
    rw [hright, add_zero]
    have hr_lt : r.val < k :=
      lt_of_le_of_ne (Nat.lt_succ_iff.mp r.isLt) fun h => hlast (Fin.ext (by simpa using h))
    by_cases hr0 : r.val = 0
    · rw [hdet_zero (.inr hr0), hr0, Nat.cast_zero]
    · set t : Fin (k - 1) := ⟨r.val - 1, by omega⟩
      have ht_succ : t.val + 1 = r.val := by
        simp only [t]
        omega
      let u' : Fin (relatedPureLowerTierCount k (t.val + 1)) :=
        u.cast (congrArg (relatedPureLowerTierCount k) ht_succ.symm)
      let emb : Fin (2 * (t.val + 1)) → RelatedMixedLowerDetJob k B := fun v => ⟨t, u', v, b⟩
      have hfilt : (univ.filter fun x : RelatedMixedLowerDetJob k B =>
          (⟨r, u, b⟩ : RelatedMixedLowerMachine k B) = relatedMixedDetTarget k B x) =
          univ.image emb := by
        ext ⟨t₁, u₁, v₁, b₁⟩
        rw [Finset.mem_filter, Finset.mem_image]
        simp only [mem_univ, true_and, emb, relatedMixedDetTarget]
        constructor
        · intro h
          obtain rfl : b = b₁ := congrArg RelatedMixedLowerMachine.copy h
          have ht1_val : r.val = t₁.val + 1 := congrArg (fun m => m.tier.val) h
          obtain rfl : t₁ = t := Fin.ext (by omega)
          obtain rfl : u' = u₁ := Fin.ext (by
            simpa only [u', Fin.val_cast] using congrArg (fun m => m.slot.val) h)
          exact ⟨v₁, rfl⟩
        · rintro ⟨v, hv⟩
          cases hv
          exact RelatedMixedLowerMachine.ext_val (Fin.ext ht_succ.symm) (by simp [u']) rfl
      simp only [relatedMixedLowerNE_inl, ite_mul, one_mul, zero_mul, ← sum_filter, hfilt]
      rw [sum_image (fun _ _ _ _ h => by
        cases h
        rfl)]
      simp only [emb, relatedMixedLower, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← ht_succ, pow_succ]
      push_cast
      field_simp

/-- For `k ≥ 1` and `B ≥ 1`, `relatedMixedLowerNE k B` is a mixed Nash equilibrium of
`relatedMixedLower k B`. -/
theorem isMixedNash_relatedMixedLowerNE {k B : ℕ} [NeZero B] (hk : 1 ≤ k) :
    (relatedMixedLower k B).toCostGame.IsMixedNash (relatedMixedLowerNE k B) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  rw [(relatedMixedLower k B).isMixedNash_iff]
  refine ⟨fun i => ?_, fun i j hpos j' => ?_⟩
  · -- Verify `IsMixedStrategy (relatedMixedLowerNE k B i)`.
    rw [isMixedStrategy_iff]
    cases i with
    | inl x =>
      refine ⟨fun j => ?_, by simp only [relatedMixedLowerNE, sum_ite_eq', mem_univ, ↓reduceIte]⟩
      simp only [relatedMixedLowerNE]
      split_ifs <;> norm_num
    | inr r =>
      refine ⟨fun j => by simp only [relatedMixedLowerNE]; split_ifs <;> positivity, ?_⟩
      have hfilt :
          (univ.filter fun j : RelatedMixedLowerMachine k B => j.tier = Fin.last k) =
            univ.image (relatedMixedTopMachine k B) := by
        ext ⟨s, u, b⟩
        simp only [mem_filter, mem_univ, true_and, mem_image, relatedMixedTopMachine]
        refine ⟨fun hs => ?_, fun ⟨_, hb'⟩ => congrArg RelatedMixedLowerMachine.tier hb'.symm⟩
        subst hs
        have hu_lt : u.val < 1 := by
          simpa only [Fin.val_last, relatedPureLowerTierCount_last] using u.isLt
        exact ⟨b, RelatedMixedLowerMachine.ext_val rfl (show (0 : ℕ) = u.val by omega) rfl⟩
      simp only [relatedMixedLowerNE, ← sum_filter, hfilt]
      rw [sum_image (fun _ _ _ _ h => congrArg RelatedMixedLowerMachine.copy h)]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hB_pos.ne']
  · -- Verify no profitable deviation from `j` to `j'`.
    rw [expectedLoad_relatedMixedLowerNE hk j, expectedLoad_relatedMixedLowerNE hk j']
    cases i with
    | inl x =>
      obtain rfl : j = relatedMixedDetTarget k B x :=
        not_ne_iff.mp fun hne => by simp [relatedMixedLowerNE_inl, hne] at hpos
      have hnotlast : (relatedMixedDetTarget k B x).tier ≠ Fin.last k :=
        Fin.ne_of_val_ne (by
          simp only [relatedMixedDetTarget, Fin.val_last]
          omega)
      rw [ite_eq_right hnotlast, relatedMixedLowerNE_inl, ite_eq_left rfl, sub_self, zero_mul,
        add_zero, relatedMixedLowerNE_inl]
      by_cases hj'_eq : j' = relatedMixedDetTarget k B x
      · subst hj'_eq
        rw [ite_eq_right hnotlast, ite_eq_left rfl, sub_self, zero_mul, add_zero]
      · rw [ite_eq_right hj'_eq, sub_zero, one_mul]
        simp only [relatedMixedDetTarget, relatedMixedLower]
        have hnn : 0 ≤ (2 : ℝ) ^ x.tier.val / (2 : ℝ) ^ j'.tier.val := by positivity
        by_cases hj'_last : j'.tier = Fin.last k
        · rw [ite_eq_left hj'_last]
          cast_linarith only [hnn, show x.tier.val + 2 ≤ k by have := x.tier.isLt; omega]
        · rw [ite_eq_right hj'_last]
          by_cases hrt : x.tier.val + 1 ≤ j'.tier.val
          · cast_linarith only [hnn, hrt]
          · cast_linarith only [add_two_pow_div_ge (a := x.tier.val) (b := j'.tier.val) (by omega)]
    | inr r =>
      have hj_last : j.tier = Fin.last k :=
        not_ne_iff.mp fun hne => by simp [relatedMixedLowerNE, hne] at hpos
      rw [ite_eq_left hj_last]
      simp only [relatedMixedLowerNE, hj_last, ↓reduceIte, relatedMixedLower, Fin.val_last,
        two_pow_sub_one_div_two_pow hk]
      by_cases hj'_last : j'.tier = Fin.last k
      · rw [ite_eq_left hj'_last, ite_eq_left hj'_last, hj'_last, Fin.val_last,
          two_pow_sub_one_div_two_pow hk]
      · rw [ite_eq_right hj'_last, ite_eq_right hj'_last, sub_zero, one_mul]
        have hj'_lt : j'.tier.val < k :=
          lt_of_le_of_ne (Nat.lt_succ_iff.mp j'.tier.isLt) fun h =>
            hj'_last (Fin.ext (by simpa using h))
        have hge := add_two_pow_div_ge (a := k - 1) (b := j'.tier.val) (by omega)
        rw [Nat.cast_sub hk, Nat.cast_one] at hge
        linarith [one_div_nonneg.mpr hB_pos.le]

/-- Lift a top-tier assignment `f : Fin ((2 * k - 1) * B) → Fin B` to a full pure assignment of
`relatedMixedLower k B` by fixing all lower-tier jobs to their pure machines. -/
private def liftTopAssignment (k B : ℕ) (f : Fin ((2 * k - 1) * B) → Fin B) :
    RelatedMixedLowerJob k B → RelatedMixedLowerMachine k B
  | Sum.inl x => relatedMixedDetTarget k B x
  | Sum.inr r => relatedMixedTopMachine k B (f r)

private theorem liftTopAssignment_injective (k B : ℕ) :
    Function.Injective (liftTopAssignment k B) := fun _ _ h =>
  funext fun r => congrArg RelatedMixedLowerMachine.copy (congrFun h (Sum.inr r))

private theorem productWeight_liftTopAssignment (k B : ℕ) (f : Fin ((2 * k - 1) * B) → Fin B) :
    productWeight (relatedMixedLowerNE k B) (liftTopAssignment k B f) =
      (1 / (B : ℝ)) ^ ((2 * k - 1) * B) := by
  rw [productWeight_def, Fintype.prod_sum_type,
    prod_eq_one fun x _ => by rw [relatedMixedLowerNE_inl, liftTopAssignment, ite_eq_left rfl],
    one_mul]
  simp only [relatedMixedLowerNE, liftTopAssignment, relatedMixedTopMachine, ↓reduceIte,
    prod_const, card_univ, Fintype.card_fin]

private theorem load_liftTopAssignment_top {k B : ℕ} (hk : 1 ≤ k)
    (f : Fin ((2 * k - 1) * B) → Fin B) (b : Fin B) :
    (relatedMixedLower k B).load (liftTopAssignment k B f) (relatedMixedTopMachine k B b) =
      (#(univ.filter fun r : Fin ((2 * k - 1) * B) => f r = b) : ℝ) / 2 := by
  rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fintype.sum_sum_type,
    sum_eq_zero fun x _ => ite_eq_right fun h => by
      have hv : x.tier.val + 1 = k := congrArg (fun m => m.tier.val) h
      omega,
    zero_add]
  have hiff : ∀ r : Fin ((2 * k - 1) * B),
      (liftTopAssignment k B f (Sum.inr r) = relatedMixedTopMachine k B b) ↔ f r = b := fun r =>
    ⟨fun h => congrArg RelatedMixedLowerMachine.copy h, fun h => by simp [liftTopAssignment, h]⟩
  simp_rw [hiff]
  rw [← sum_filter]
  simp only [relatedMixedLower, relatedMixedTopMachine, Fin.val_last, sum_const, nsmul_eq_mul,
    mul_div_assoc, two_pow_sub_one_div_two_pow hk]
  ring

/-- Balls-into-bins lower bound for `relatedMixedLower k B`: whenever `d` satisfies the
`ballsIntoBins_mul_tail_ge_half` threshold for `a = 2 * k - 1` and `B` bins,
`(relatedMixedLower k B).expectedMakespan (relatedMixedLowerNE k B) ≥ d / 4`. -/
private theorem expectedMakespan_relatedMixedLowerNE_ge_quarter_of_ballsIntoBins
    {k B d : ℕ} [NeZero B] (hk : 1 ≤ k) (hB : 2 ≤ B) (hd : 2 * (2 * k - 1) ≤ d)
    (h2d : 2 * d ≤ (2 * k - 1) * B)
    (hcond : 3 ^ (2 * k - 1) * 2 ^ d * d.factorial ≤ B * (2 * k - 1) ^ d) :
    (d : ℝ) / 4 ≤ (relatedMixedLower k B).expectedMakespan (relatedMixedLowerNE k B) := by
  have htail := ballsIntoBins_mul_tail_ge_half (n := (2 * k - 1) * B) (a := 2 * k - 1) (B := B)
    (d := d) rfl (by omega) hB hd h2d hcond
  have hp_nn : ∀ i j, 0 ≤ relatedMixedLowerNE k B i j :=
    fun i j => ((isMixedNash_relatedMixedLowerNE (B := B) hk).1 i).nonneg j
  have hsum_le : ((d : ℝ) / 2) * (1 / 2 : ℝ) ≤
      ∑ f : Fin ((2 * k - 1) * B) → Fin B,
        productWeight (relatedMixedLowerNE k B) (liftTopAssignment k B f) *
          (relatedMixedLower k B).makespan (liftTopAssignment k B f) := by
    simp_rw [productWeight_liftTopAssignment]
    refine mul_le_sum_mul_of_tail_le (by positivity) (fun _ => by positivity)
      (fun f => (relatedMixedLower k B).makespan_nonneg _) (fun f ⟨b, hb⟩ => ?_) htail
    exact (div_le_div_of_nonneg_right (Nat.cast_le.mpr hb) zero_le_two).trans
      ((load_liftTopAssignment_top hk f b).symm.trans_le
        ((relatedMixedLower k B).load_le_makespan _ _))
  have hsub : ∑ f : Fin ((2 * k - 1) * B) → Fin B,
        productWeight (relatedMixedLowerNE k B) (liftTopAssignment k B f) *
          (relatedMixedLower k B).makespan (liftTopAssignment k B f) ≤
      (relatedMixedLower k B).expectedMakespan (relatedMixedLowerNE k B) := by
    rw [expectedMakespan, ← sum_image (f := fun A =>
        productWeight (relatedMixedLowerNE k B) A * (relatedMixedLower k B).makespan A)
      (fun _ _ _ _ h => liftTopAssignment_injective k B h)]
    exact sum_le_univ_sum_of_nonneg fun A =>
      mul_nonneg (productWeight_nonneg hp_nn A) ((relatedMixedLower k B).makespan_nonneg A)
  linarith

/-- Shared threshold verification for `B = k ^ (18 * k)` and `d = ⌊4 * k * log k / log (log k)⌋₊`
when `k ≥ 16`. -/
private theorem ballsIntoBins_params_of_ge_sixteen {k : ℕ} (hk : 16 ≤ k) :
    let B : ℕ := k ^ (18 * k)
    let d : ℕ := ⌊4 * (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ))⌋₊
    2 ≤ B ∧
    2 * (2 * k - 1) ≤ d ∧
    2 * d ≤ (2 * k - 1) * B ∧
    3 ^ (2 * k - 1) * 2 ^ d * d.factorial ≤ B * (2 * k - 1) ^ d ∧
    3 * (k : ℝ) * Real.log (k : ℝ) / Real.log (Real.log (k : ℝ)) ≤ (d : ℝ) := by
  intro B d
  have hk_real : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  obtain ⟨hx_gt_e, hy_gt1⟩ := exp_one_lt_log_of_sixteen_le hk_real
  set x : ℝ := Real.log (k : ℝ)
  have hx_pos : 0 < x := (Real.exp_pos 1).trans hx_gt_e
  set y : ℝ := Real.log x
  have hy_pos : 0 < y := by linarith
  have hy_le_x_div2 : y ≤ x / 2 := log_le_half_of_pos hx_pos
  have hxy_ge2 : 2 ≤ x / y := (le_div_iff₀ hy_pos).mpr (by linarith)
  have hd_le_real : (d : ℝ) ≤ 4 * (k : ℝ) * x / y := Nat.floor_le (by positivity)
  have hd_ge_3 : 3 * (k : ℝ) * x / y ≤ (d : ℝ) := by
    have hlt : 4 * (k : ℝ) * x / y < (d : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : 3 * (k : ℝ) * x / y + (k : ℝ) * (x / y) = 4 * (k : ℝ) * x / y := by ring
    nlinarith
  have hB2 : 2 ≤ B := (by omega : 2 ≤ 16 ^ 1).trans <|
    (Nat.pow_le_pow_left hk 1).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hd_ge_2a : 2 * (2 * k - 1) ≤ d := by
    have h2a_r : ((2 * (2 * k - 1) : ℕ) : ℝ) ≤ 8 * (k : ℝ) := by
      exact_mod_cast (by omega : 2 * (2 * k - 1) ≤ 8 * k)
    have h8k : 4 * (k : ℝ) * (x / y) = 4 * (k : ℝ) * x / y := by ring
    exact (Nat.le_floor_iff (by positivity)).mpr (by nlinarith)
  have h2d_le_aB : 2 * d ≤ (2 * k - 1) * B := by
    have hx_le_k : x ≤ (k : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < k)]
    have hd_r : (d : ℝ) ≤ 4 * (k : ℝ) ^ 2 :=
      (hd_le_real.trans (div_le_self (by positivity) hy_gt1.le)).trans (by nlinarith)
    have hd_nat : d ≤ 4 * k ^ 2 := by exact_mod_cast hd_r
    have hmul : 8 * k ^ 2 ≤ (2 * k - 1) * B :=
      Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    omega
  have hcond : 3 ^ (2 * k - 1) * 2 ^ d * d.factorial ≤ B * (2 * k - 1) ^ d := by
    set a : ℕ := 2 * k - 1
    have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
    have hd_pos_r : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    suffices hpow : 3 ^ a * 2 ^ d * d ^ d ≤ B * a ^ d from
      (Nat.mul_le_mul_left _ (Nat.factorial_le_pow d)).trans hpow
    have hterm1 : (a : ℝ) * Real.log 3 ≤ 2 * (k : ℝ) * x := by
      have hlog3 : Real.log 3 ≤ x := Real.log_le_log (by norm_num) (by linarith)
      cast_nlinarith only [hlog3, show a ≤ 2 * k by omega,
        Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 3)]
    have hratio_le : 2 * (d : ℝ) / (a : ℝ) ≤ 8 * x := by
      have hd_le_4kx : (d : ℝ) ≤ 4 * (k : ℝ) * x :=
        hd_le_real.trans (div_le_self (by positivity) hy_gt1.le)
      rw [div_le_iff₀ ha_pos]
      cast_nlinarith only [hd_le_4kx, hx_pos, show k ≤ a by omega]
    have hlog_ratio : Real.log (2 * (d : ℝ) / (a : ℝ)) ≤ 4 * y := by
      real_log [y, hratio_le,
        show Real.log 2 ≤ 1 by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]]
    have hterm2 : (d : ℝ) * Real.log (2 * (d : ℝ) / (a : ℝ)) ≤ 16 * (k : ℝ) * x :=
      calc (d : ℝ) * Real.log (2 * (d : ℝ) / (a : ℝ))
          ≤ (d : ℝ) * (4 * y) := mul_le_mul_of_nonneg_left hlog_ratio hd_pos_r.le
        _ ≤ (4 * (k : ℝ) * x / y) * (4 * y) :=
          mul_le_mul_of_nonneg_right hd_le_real (by positivity)
        _ = 16 * (k : ℝ) * x := by
            field_simp [hy_pos.ne']
            ring
    exact_mod_cast (show (3 : ℝ) ^ a * (2 : ℝ) ^ d * (d : ℝ) ^ d ≤ (B : ℝ) * (a : ℝ) ^ d by
      real_log [B, x, hterm1, hterm2])
  exact ⟨hB2, hd_ge_2a, h2d_le_aB, hcond, hd_ge_3⟩

/-- Opaque helper for the replication factor `k ^ (18 * k)` to keep kernel reduction from
evaluating large powers of concrete constants such as `16 ^ 288`. -/
private def relatedMixedRep (k : ℕ) : ℕ := k ^ (18 * k)

private theorem relatedMixedRep_eq (k : ℕ) : relatedMixedRep k = k ^ (18 * k) := rfl

private instance (k : ℕ) : NeZero (relatedMixedRep k) :=
  ⟨by
    rw [relatedMixedRep_eq]
    rcases k with _ | k <;> positivity⟩

private theorem le_card_relatedMixedLowerMachine (k B : ℕ) :
    B ≤ Fintype.card (RelatedMixedLowerMachine k B) := by
  rw [card_relatedMixedLowerMachine]
  exact Nat.le_mul_of_pos_left B Fintype.card_pos

private theorem le_card_relatedMixedLowerMachine_rep (k : ℕ) :
    k ≤ Fintype.card (RelatedMixedLowerMachine k (relatedMixedRep k)) := by
  refine le_trans ?_ (le_card_relatedMixedLowerMachine k _)
  rcases k with _ | k
  exacts [Nat.zero_le _, Nat.le_self_pow (by omega) _]

/-- Machine-count bound `log |M| ≤ 21 * k * log k` for `relatedMixedLower k (k ^ (18 * k))`. -/
private theorem log_card_relatedMixedLowerMachine_le {k B : ℕ} [NeZero B] (hk : 2 ≤ k)
    (hB : B = k ^ (18 * k)) :
    Real.log (Fintype.card (RelatedMixedLowerMachine k B)) ≤ 21 * k * Real.log k := by
  subst hB
  have hM : (Fintype.card (RelatedMixedLowerMachine k (k ^ (18 * k))) : ℝ) ≤
      2 ^ (k + 1) * (k : ℝ) ^ k * (k : ℝ) ^ (18 * k) := by
    exact_mod_cast card_relatedMixedLowerMachine_le k _
  have hcard_pos : (0 : ℝ) < Fintype.card (RelatedMixedLowerMachine k (k ^ (18 * k))) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hk_r : (2 : ℝ) ≤ k := by exact_mod_cast hk
  real_log [hM, add_mul_log_two_le (d := 1) (x := k) hk_r zero_le_one]

/-- **Asymptotic step shared by the `(k, k ^ (18 * k))` family and its padding**: if `k ≥ 16`,
`B = k ^ (18 * k) ≤ X`, `log X ≤ C * k * log k` and `c * C ≤ 3 / 4`, then
`c * (log X / log (log (log X))) * opt ≤ EM` whenever `opt ≤ 1` and `EM` dominates the expected
makespan of `relatedMixedLowerNE k B`. -/
private theorem mul_log_div_log_log_log_mul_le {k B X : ℕ} [NeZero B] {c C opt EM : ℝ}
    (hk : 16 ≤ k) (hB : B = k ^ (18 * k)) (hBX : B ≤ X)
    (hlogX : Real.log X ≤ C * k * Real.log k) (hc : 0 ≤ c) (hcC : c * C ≤ 3 / 4)
    (hopt : opt ≤ 1)
    (hEM : (relatedMixedLower k B).expectedMakespan (relatedMixedLowerNE k B) ≤ EM) :
    c * (Real.log X / Real.log (Real.log (Real.log X))) * opt ≤ EM := by
  obtain ⟨hB2, hd_ge_2a, h2d_le_aB, hcond, hd_ge_3⟩ := ballsIntoBins_params_of_ge_sixteen hk
  rw [← hB] at hB2 h2d_le_aB hcond
  have hdEM := (expectedMakespan_relatedMixedLowerNE_ge_quarter_of_ballsIntoBins
    (by omega) hB2 hd_ge_2a h2d_le_aB hcond).trans hEM
  have hk_real : (16 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨hx_gt_e, hy_gt1⟩ := exp_one_lt_log_of_sixteen_le hk_real
  set x : ℝ := Real.log k
  set y : ℝ := Real.log x
  have hx_gt1 : 1 < x := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  -- `k < log X` from `log X ≥ log B = 18 * k * log k`, hence `log (log k) < log (log (log X))`.
  have hk_lt : (k : ℝ) < Real.log X := by
    have : (k : ℝ) ^ (18 * k) ≤ X := by exact_mod_cast hB ▸ hBX
    real_log [this, show 1 < Real.log (k : ℝ) from hx_gt1]
  have hy_lt : y < Real.log (Real.log (Real.log X)) :=
    Real.log_lt_log (by linarith) (Real.log_lt_log (by linarith) hk_lt)
  have hratio : Real.log X / Real.log (Real.log (Real.log X)) ≤ C * k * x / y :=
    div_le_div₀ (by linarith) hlogX (by linarith) hy_lt.le
  have hratio_nn : 0 ≤ c * (Real.log X / Real.log (Real.log (Real.log X))) :=
    mul_nonneg hc (div_nonneg (by linarith) (by linarith))
  have hK : 0 ≤ (k : ℝ) * x / y := div_nonneg (by positivity) (by linarith)
  have h1 : c * (Real.log X / Real.log (Real.log (Real.log X))) ≤ (c * C) * (k * x / y) :=
    (mul_le_mul_of_nonneg_left hratio hc).trans_eq (by ring)
  have h2 := mul_le_mul_of_nonneg_right hcC hK
  have h3 : 3 * (k : ℝ) * x / y = 3 * (k * x / y) := by ring
  calc _ ≤ c * (Real.log X / Real.log (Real.log (Real.log X))) * 1 :=
        mul_le_mul_of_nonneg_left hopt hratio_nn
    _ ≤ EM := by linarith

/-- Numeric bound `log x / log (log (log x)) ≤ 3200` from `a ≤ log x ≤ b`, via
`log u ≥ 2 - exp 1 / u` and `log v ≥ 1 - 1 / v`. -/
private theorem log_div_log_log_log_le {x a b : ℝ} (ha : 2.7182818286 < a) (hxa : a ≤ Real.log x)
    (hxb : Real.log x ≤ b) (hab : b ≤ 3200 * (1 - (2 - 2.7182818286 / a)⁻¹)) :
    Real.log x / Real.log (Real.log (Real.log x)) ≤ 3200 := by
  set u := Real.log x
  have hu : 0 < u := by linarith
  have he := Real.exp_one_lt_d9
  have hv : 2 - 2.7182818286 / a ≤ Real.log u := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hu (Real.exp_pos 1))
    rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp, inv_div] at h
    linarith [div_le_div₀ (by norm_num) he.le (by linarith) hxa]
  have hv1 : 1 < 2 - 2.7182818286 / a := by linarith [(div_lt_one (by linarith)).2 ha]
  have hw := (Real.one_sub_inv_le_log_of_pos (by linarith)).trans
    (Real.log_le_log (by linarith) hv)
  have hw0 : 0 < 1 - (2 - 2.7182818286 / a)⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hv1)
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Equilibrium cost of any job `x` on any active machine `y` (`0 < relatedMixedLowerNE k B x y`)
is at most `k`, while `1 ≤ weight x`. Used to rule out deviations to padded speed-`1/k` machines. -/
private theorem equilibrium_cost_relatedMixedLowerNE_le_k {k B : ℕ} [NeZero B] (hk : 1 ≤ k)
    {x : RelatedMixedLowerJob k B} {y : RelatedMixedLowerMachine k B}
    (hpos : 0 < relatedMixedLowerNE k B x y) :
    (relatedMixedLower k B).expectedLoad (relatedMixedLowerNE k B) y +
      (1 - relatedMixedLowerNE k B x y) *
        ((relatedMixedLower k B).weight x / (relatedMixedLower k B).speed y) ≤ (k : ℝ) ∧
    1 ≤ (relatedMixedLower k B).weight x := by
  rw [expectedLoad_relatedMixedLowerNE hk y]
  cases x with
  | inl t =>
    obtain rfl : y = relatedMixedDetTarget k B t :=
      not_ne_iff.mp fun hne => by simp [relatedMixedLowerNE_inl, hne] at hpos
    have hnotlast : (relatedMixedDetTarget k B t).tier ≠ Fin.last k :=
      Fin.ne_of_val_ne (by
        simp only [relatedMixedDetTarget, Fin.val_last]
        omega)
    rw [ite_eq_right hnotlast, relatedMixedLowerNE_inl, ite_eq_left rfl, sub_self, zero_mul,
      add_zero]
    simp only [relatedMixedLower, relatedMixedDetTarget]
    exact ⟨Nat.cast_le.mpr ((Nat.succ_le_of_lt t.tier.isLt).trans (Nat.sub_le k 1)),
      one_le_pow₀ (by norm_num)⟩
  | inr r =>
    have hlast : y.tier = Fin.last k :=
      not_ne_iff.mp fun hne => by simp [relatedMixedLowerNE, hne] at hpos
    rw [ite_eq_left hlast]
    simp only [relatedMixedLowerNE, hlast, ↓reduceIte, relatedMixedLower, Fin.val_last,
      two_pow_sub_one_div_two_pow hk]
    exact ⟨by linarith [one_div_nonneg.mpr (Nat.cast_nonneg (α := ℝ) B)],
      one_le_pow₀ (by norm_num)⟩

/-- **Asymptotic uniformly related mixed PoA lower bound along the `(k, k ^ (18 * k))` family**:
for every `k ≥ 16` and `B = k ^ (18 * k)`, `relatedMixedLowerNE k B` achieves expected makespan at
least `(1 / 60) * (log |M| / log (log (log |M|))) * optMakespan`. -/
theorem expectedMakespan_relatedMixedLowerNE_ge_log_div_log_log_log {k B : ℕ} [NeZero B]
    (hk : 16 ≤ k) (hB : B = k ^ (18 * k)) :
    (1 / 60 : ℝ) *
      (Real.log (Fintype.card (RelatedMixedLowerMachine k B)) /
        Real.log (Real.log (Real.log (Fintype.card (RelatedMixedLowerMachine k B))))) *
      (relatedMixedLower k B).optMakespan ≤
        (relatedMixedLower k B).expectedMakespan (relatedMixedLowerNE k B) :=
  mul_log_div_log_log_log_mul_le hk hB
    (le_card_relatedMixedLowerMachine k B) (log_card_relatedMixedLowerMachine_le (by omega) hB)
    (by norm_num) (by norm_num)
    (optMakespan_relatedMixedLower_le_one k B) le_rfl

/-- **Uniformly related mixed price of anarchy lower bound for all `m ≥ 16`**
([CzumajVocking2002]; [Vocking2007], §20.5, Theorem 20.18, pp. 536–537): for every `m ≥ 16`, there
exist `n ≤ m`, a uniformly related load-balancing game on `Fin n` jobs and `Fin m` machines with
`0 < optMakespan`, and a mixed Nash equilibrium `p` attaining
`expectedMakespan p ≥ (1 / 3200) * (log m / log (log (log m))) * optMakespan`. -/
theorem exists_relatedMixedNash_makespan_ge_log_div_log_log_log {m : ℕ} [NeZero m]
    (hm : 16 ≤ m) :
    ∃ (n : ℕ) (_ : n ≤ m) (G : LoadBalancingGame (Fin n) (Fin m)) (p : Fin n → Fin m → ℝ),
      G.toCostGame.IsMixedNash p ∧
      0 < G.optMakespan ∧
      (1 / 3200 : ℝ) * (Real.log (m : ℝ) / Real.log (Real.log (Real.log (m : ℝ)))) *
          G.optMakespan ≤
        G.expectedMakespan p := by
  let Mfn : ℕ → ℕ := fun k => Fintype.card (RelatedMixedLowerMachine k (relatedMixedRep k))
  by_cases hlarge : Mfn 16 ≤ m
  · -- Large `m ≥ Mfn 16`: take `k ≥ 16` with `Mfn k ≤ m < Mfn (k + 1)` and pad
    -- `relatedMixedLower k (k ^ (18 * k))` with idle machines of speed `1 / k`.
    obtain ⟨k, hk16, hMk_le, hm_lt_next⟩ :=
      (Filter.tendsto_atTop_mono le_card_relatedMixedLowerMachine_rep
        Filter.tendsto_id).exists_le_lt_succ hlarge
    set B : ℕ := relatedMixedRep k
    let eJ := (Fintype.equivFin (RelatedMixedLowerJob k B)).symm
    let eM := padEquivFin (RelatedMixedLowerMachine k B) hMk_le
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hbase := isMixedNash_relatedMixedLowerNE (k := k) (B := B) (by omega)
    -- `log m ≤ log (Mfn (k + 1)) ≤ 21 * (k + 1) * log (k + 1) ≤ 63 * k * log k`.
    have hlogm_le : Real.log m ≤ 63 * k * Real.log k := by
      have h := log_card_relatedMixedLowerMachine_le (k := k + 1) (by omega) (relatedMixedRep_eq _)
      cast_linarith only [
        (Real.log_le_log (by positivity) (Nat.cast_le.mpr hm_lt_next.le)).trans h,
        add_one_mul_log_add_one_le (x := k) (by exact_mod_cast (by omega : 2 ≤ k))]
    refine ⟨_, (card_relatedMixedLowerJob_le_card_machine k B).trans hMk_le,
      padIdle (relatedMixedLower k B) eJ eM (1 / k) (by positivity),
      padProfile eJ eM (relatedMixedLowerNE k B),
      isMixedNash_padIdle _ _ _ _ hbase fun i x hpos => ?_,
      optMakespan_pos_of_weight_pos _
        (i := eJ.symm (Sum.inr ⟨0, Nat.mul_pos (by omega) (NeZero.pos B)⟩))
        (by simp [relatedMixedLower]),
      mul_log_div_log_log_log_mul_le hk16 (relatedMixedRep_eq k)
        ((le_card_relatedMixedLowerMachine k B).trans hMk_le) hlogm_le (by norm_num) (by norm_num)
        ((optMakespan_padIdle_le ..).trans (optMakespan_relatedMixedLower_le_one k B))
        (expectedMakespan_padIdle ..).ge⟩
    -- On any active machine the equilibrium cost is at most `k`, while an idle machine of speed
    -- `1 / k` charges `weight * k ≥ k`.
    obtain ⟨hcost_le, hw_ge1⟩ := equilibrium_cost_relatedMixedLowerNE_le_k (by omega) hpos
    rw [one_div, div_inv_eq_mul]
    nlinarith only [hcost_le, hw_ge1, hk_pos]
  · -- Small `16 ≤ m < Mfn 16`: `unitIdenticalGame m` has `OPT = 1 ≤ expectedMakespan` and
    -- `log m / log (log (log m)) ≤ 3200`, splitting at `m = 2 ^ 20`.
    push Not at hlarge
    refine ⟨m, le_rfl, unitIdenticalGame m, uniformMixedProfile m,
      isMixedNash_uniformMixedProfile m,
      by
        rw [optMakespan_unitIdenticalGame]
        exact zero_lt_one,
      ?_⟩
    rw [optMakespan_unitIdenticalGame, mul_one]
    have h1_le_EM := one_le_expectedMakespan_unitIdenticalGame m
    suffices hsmall : Real.log (m : ℝ) / Real.log (Real.log (Real.log (m : ℝ))) ≤ 3200 by
      linarith
    have hm_pos : (0 : ℝ) < m := by positivity
    by_cases hm20 : m ≤ 2 ^ 20
    · exact log_div_log_log_log_le (a := 2.7725) (b := 13.87) (by norm_num)
        (by real_log [show (2 : ℝ) ^ 4 ≤ m by exact_mod_cast (by omega : 2 ^ 4 ≤ m),
          Real.log_two_gt_d9])
        (by real_log [show (m : ℝ) ≤ 2 ^ 20 by exact_mod_cast hm20, Real.log_two_lt_d9])
        (by norm_num)
    · -- `log m ≤ log (Mfn 16) ≤ 21 * 16 * log 16 = 1344 * log 2`.
      have hhi := (Real.log_le_log hm_pos (Nat.cast_le.mpr hlarge.le)).trans
        (log_card_relatedMixedLowerMachine_le (k := 16) (by norm_num) (relatedMixedRep_eq 16))
      exact log_div_log_log_log_le (a := 13.86) (b := 932) (by norm_num)
        (by real_log [show (2 : ℝ) ^ 20 ≤ m by exact_mod_cast (by omega : 2 ^ 20 ≤ m),
          Real.log_two_gt_d9])
        (by real_log [hhi, Real.log_two_lt_d9]) (by norm_num)

end Cslib.GameTheory.LoadBalancingGame
