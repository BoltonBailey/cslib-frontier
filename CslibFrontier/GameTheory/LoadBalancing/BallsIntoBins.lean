/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.LoadBalancing.MixedNash
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.ExpOneSubInvPow
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Balls-into-bins lower bound and identical-machine mixed PoA

This module formalizes the classical balls-into-bins lower bound on the expected maximum load of
`m` balls thrown independently and uniformly into `m` bins ([Vocking2007], §20.4.1,
Proposition 20.11, p. 530) and applies it to obtain the `Ω(log m / log log m)` lower bound on the
mixed Nash price of anarchy for `m` identical machines ([KoutsoupiasPapadimitriou1999];
[CzumajVocking2002]; [Vocking2007], §20.4.1, Theorem 20.12, p. 530). It also hosts the shared
`(n, m)` balls-into-bins model (`unitBallsGame`, `uniformBallsProfile`, and
`exactBinLoadProb_eq_descFactorial_mul`) re-exported by
`CslibFrontier.GameTheory.LoadBalancing.GeneralBallsIntoBins`, where the full two-sided general
`(n, m)` version of Proposition 20.11 lives.

## Proof overview

Consider `unitIdenticalGame m`: `m` unit-weight jobs on `m` identical machines (`optMakespan = 1`),
with the uniform profile `uniformMixedProfile m` (`p i j = 1 / m`), which is a totally mixed Nash
equilibrium for every `m ≥ 1`.

For any integer `k ≥ 2` with `2 * k ≤ m`, let `Y_k(A) = #{j : Fin m | #{i | A i = j} = k}` count
bins receiving exact load `k`:

1. Exact single-bin and two-bin occupancy counts give
   `p_k = Pr[L_j = k] = C(m, k) * (1 / m) ^ k * (1 - 1 / m) ^ (m - k)` and
   `q_k = Pr[L_{j₁} = k ∧ L_{j₂} = k]` equals
   `C(m, k) * C(m - k, k) * (1 / m) ^ (2k) * (1 - 2 / m) ^ (m - 2k)` (for `j₁ ≠ j₂`).
2. **Negative correlation** (`q_k ≤ p_k ^ 2` for `k ≥ 2` and `2 * k ≤ m`): each factor
   `(m - k - i) / (m - i) ≤ 1 - k / m ≤ 1 - 2 / m ≤ (1 - 1 / m) ^ 2` and
   `1 - 2 / m ≤ (1 - 1 / m) ^ 2`, yielding `E[Y_k ^ 2] ≤ E[Y_k] + (E[Y_k]) ^ 2`.
3. **Paley–Zygmund** (`(E[Y_k]) ^ 2 ≤ E[Y_k ^ 2] * Pr[Y_k ≥ 1]`): whenever `E[Y_k] = m * p_k ≥ 1`,
   `Pr[max_j L_j ≥ k] ≥ Pr[Y_k ≥ 1] ≥ 1 / 2`, so `E[max_j L_j] ≥ k / 2`.
4. Using `Real.exp_neg_one_le_one_sub_inv_pow` (`(1 - 1 / m) ^ (m - k) ≥ e⁻¹ > 1 / 3`) and
   `(m)_k / m ^ k ≥ (1 / 2) ^ k`, the condition `3 * 2 ^ k * k! ≤ m` guarantees `m * p_k ≥ 1`,
   producing `E[max_j L_j] ≥ (1 / 20) * (log m / log (log m))` for every `m ≥ 3`.

## Main definitions

* `Cslib.GameTheory.LoadBalancingGame.unitIdenticalGame`: `m` unit-weight jobs on `m` identical
  machines.
* `Cslib.GameTheory.LoadBalancingGame.uniformMixedProfile`: the uniform mixed strategy `1 / m`.

## Main results

* `Cslib.GameTheory.LoadBalancingGame.optMakespan_unitIdenticalGame`: `optMakespan = 1`.
* `Cslib.GameTheory.LoadBalancingGame.isTotallyMixedNash_uniformMixedProfile`,
  `Cslib.GameTheory.LoadBalancingGame.isMixedNash_uniformMixedProfile`: the uniform profile is a
  totally mixed Nash equilibrium.
* `Cslib.GameTheory.LoadBalancingGame.ballsIntoBins_tail_ge_half_of_one_le`,
  `Cslib.GameTheory.LoadBalancingGame.ballsIntoBins_mul_tail_ge_half`,
  `Cslib.GameTheory.LoadBalancingGame.ballsIntoBins_tail_ge_half`,
  `Cslib.GameTheory.LoadBalancingGame.ballsIntoBins_expectedMakespan_ge_half_of_factorial`
  ([Vocking2007], §20.4.1, Proposition 20.11, p. 530): Paley–Zygmund lower tail
  `Pr[max_j L_j ≥ d] ≥ 1 / 2` for general `(n, B)` balls and bins (with `2 * n ≤ d * B`,
  `2 * d ≤ n`, and `E[Y_d] ≥ 1`), specialized to `n = a * B` and `n = m` bins.
* `Cslib.GameTheory.LoadBalancingGame.expectedMakespan_uniformMixedProfile_ge_log_div_log_log`
  ([KoutsoupiasPapadimitriou1999]; [CzumajVocking2002]; [Vocking2007], §20.4.1, Proposition 20.11
  and Theorem 20.12, p. 530): for every `m ≥ 3`,
  `expectedMakespan ≥ (1 / 20) * (log m / log (log m)) * optMakespan`.

## References

* [CzumajVocking2002]
* [KoutsoupiasPapadimitriou1999]
* [Vocking2007]
-/

public section

namespace Cslib.GameTheory.LoadBalancingGame

open Finset
open Cslib.ForMathlib.Nat Cslib.ForMathlib.Real

/-- `n` unit-weight jobs on `m` identical machines (general `(n, m)` balls-into-bins instance;
[Vocking2007], §20.4.1, Proposition 20.11, p. 530). -/
def unitBallsGame (n m : ℕ) : LoadBalancingGame (Fin n) (Fin m) :=
  LoadBalancingGame.identical (fun _ => 1) (fun _ => zero_le_one)

@[simp] theorem unitBallsGame_weight (n m : ℕ) (i : Fin n) :
    (unitBallsGame n m).weight i = 1 := by
  simp [unitBallsGame, identical]

@[simp] theorem unitBallsGame_speed (n m : ℕ) (j : Fin m) :
    (unitBallsGame n m).speed j = 1 := by
  simp [unitBallsGame, identical]

theorem isIdentical_unitBallsGame (n m : ℕ) : (unitBallsGame n m).IsIdentical :=
  unitBallsGame_speed n m

/-- The uniform mixed strategy profile `p i j = 1 / m` for `n` jobs on `m` machines. -/
noncomputable def uniformBallsProfile (n m : ℕ) : Fin n → Fin m → ℝ :=
  fun _ _ => 1 / (m : ℝ)

@[simp] theorem uniformBallsProfile_apply (n m : ℕ) (i : Fin n) (j : Fin m) :
    uniformBallsProfile n m i j = 1 / (m : ℝ) := by
  simp [uniformBallsProfile]

theorem isMixedStrategy_uniformBallsProfile (n m : ℕ) [NeZero m] (i : Fin n) :
    IsMixedStrategy (uniformBallsProfile n m i) := by
  have hp : uniformBallsProfile n m = fun _ _ => (1 : ℝ) / Fintype.card (Fin m) := by
    ext
    simp [uniformBallsProfile]
  rw [hp]
  exact (isIdentical_unitBallsGame n m).isTotallyMixedNash_uniform.1.1 i

theorem productWeight_uniformBallsProfile (n m : ℕ) (A : Fin n → Fin m) :
    productWeight (uniformBallsProfile n m) A = (1 / (m : ℝ)) ^ n := by
  rw [productWeight_def]
  simp only [uniformBallsProfile, prod_const, card_univ, Fintype.card_fin]

theorem load_unitBallsGame_eq_card (n m : ℕ) (A : Fin n → Fin m) (j : Fin m) :
    (unitBallsGame n m).load A j = (#(univ.filter fun i : Fin n => A i = j) : ℝ) := by
  rw [LoadBalancingGame.load_eq_sum_div]
  simp only [unitBallsGame, identical, div_one, sum_const, nsmul_eq_mul, mul_one]

/-- `m` unit-weight jobs on `m` identical machines (balls-into-bins instance; [Vocking2007],
§20.4.1, p. 530). -/
@[expose] def unitIdenticalGame (m : ℕ) : LoadBalancingGame (Fin m) (Fin m) :=
  unitBallsGame m m

@[simp] theorem unitIdenticalGame_weight (m : ℕ) (i : Fin m) :
    (unitIdenticalGame m).weight i = 1 :=
  unitBallsGame_weight m m i

@[simp] theorem unitIdenticalGame_speed (m : ℕ) (j : Fin m) :
    (unitIdenticalGame m).speed j = 1 :=
  unitBallsGame_speed m m j

/-- The uniform mixed strategy profile `p i j = 1 / m` on `m` identical machines. -/
@[expose] noncomputable def uniformMixedProfile (m : ℕ) : Fin m → Fin m → ℝ :=
  uniformBallsProfile m m

@[simp] theorem uniformMixedProfile_apply (m : ℕ) (i j : Fin m) :
    uniformMixedProfile m i j = 1 / (m : ℝ) :=
  uniformBallsProfile_apply m m i j

theorem isIdentical_unitIdenticalGame (m : ℕ) : (unitIdenticalGame m).IsIdentical :=
  unitIdenticalGame_speed m

/-- Optimal makespan of `m` unit jobs on `m` identical machines (`m ≥ 1`) is `1`. -/
theorem optMakespan_unitIdenticalGame (m : ℕ) [NeZero m] :
    (unitIdenticalGame m).optMakespan = 1 := by
  refine le_antisymm ?_ ?_
  · refine ((unitIdenticalGame m).optMakespan_le id).trans
      (((unitIdenticalGame m).makespan_le_iff id).mpr fun j => ?_)
    rw [LoadBalancingGame.load_eq_sum_div]
    simp only [unitIdenticalGame_weight, unitIdenticalGame_speed, div_one, id_eq]
    have hfilt : (univ.filter fun i : Fin m => i = j) = {j} := by
      ext i
      simp
    rw [hfilt, sum_singleton]
  · have h := (isIdentical_unitIdenticalGame m).weight_le_optMakespan (0 : Fin m)
    simpa only [unitIdenticalGame_weight] using h

/-- For `m ≥ 1`, the uniform mixed profile `1 / m` is a totally mixed Nash equilibrium of
`unitIdenticalGame m`. -/
theorem isTotallyMixedNash_uniformMixedProfile (m : ℕ) [NeZero m] :
    (unitIdenticalGame m).toCostGame.IsTotallyMixedNash (uniformMixedProfile m) := by
  have hp : uniformMixedProfile m = fun _ _ => (1 : ℝ) / Fintype.card (Fin m) := by
    ext
    simp [uniformMixedProfile, uniformBallsProfile]
  rw [hp]
  exact (isIdentical_unitIdenticalGame m).isTotallyMixedNash_uniform

/-- For `m ≥ 1`, the uniform mixed profile `1 / m` is a mixed Nash equilibrium of
`unitIdenticalGame m`. -/
theorem isMixedNash_uniformMixedProfile (m : ℕ) [NeZero m] :
    (unitIdenticalGame m).toCostGame.IsMixedNash (uniformMixedProfile m) :=
  (isTotallyMixedNash_uniformMixedProfile m).1

theorem load_unitIdenticalGame_eq_card (m : ℕ) (A : Fin m → Fin m) (j : Fin m) :
    (unitIdenticalGame m).load A j = (#(univ.filter fun i : Fin m => A i = j) : ℝ) :=
  load_unitBallsGame_eq_card m m A j

/-- Equivalence between functions `α → β` whose `b₀`-fiber equals `S` and arbitrary functions
`{a : α // a ∉ S} → {b : β // b ≠ b₀}`. -/
private def fiberEquiv {α β : Type*} [Fintype α] [DecidableEq α] [DecidableEq β]
    (b₀ : β) (S : Finset α) :
    {f : α → β // (univ.filter fun a => f a = b₀) = S} ≃
      ({a : α // a ∉ S} → {b : β // b ≠ b₀}) where
  toFun := fun ⟨f, hf⟩ ⟨a, ha⟩ =>
    ⟨f a, fun h => ha (hf ▸ mem_filter.mpr ⟨mem_univ a, h⟩)⟩
  invFun := fun g =>
    ⟨fun a => if ha : a ∈ S then b₀ else (g ⟨a, ha⟩).val, by
      ext a
      simp only [mem_filter, mem_univ, true_and]
      by_cases ha : a ∈ S
      · simp [ha]
      · simp only [ha, ↓reduceDIte, iff_false]
        exact (g ⟨a, ha⟩).property⟩
  left_inv := fun ⟨f, hf⟩ => by
    apply Subtype.ext
    funext a
    dsimp only
    by_cases ha : a ∈ S
    · rw [dite_eq_left ha]
      rw [← hf] at ha
      exact (mem_filter.mp ha).2.symm
    · rw [dite_eq_right ha]
  right_inv := fun g => by
    funext ⟨a, ha⟩
    apply Subtype.ext
    simp only [dite_eq_right ha]

/-- Exact count of functions `α → β` whose fiber over `b₀ : β` has cardinality `d`. -/
private theorem card_filter_fiber_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (d : ℕ) (b₀ : β) :
    #(univ.filter fun f : α → β => #(univ.filter fun a : α => f a = b₀) = d) =
      (Fintype.card α).choose d * (Fintype.card β - 1) ^ (Fintype.card α - d) := by
  classical
  let fibre (S : Finset α) : Finset (α → β) :=
    univ.filter fun f => (univ.filter fun a => f a = b₀) = S
  have hpart :
      (univ.filter fun f : α → β => #(univ.filter fun a : α => f a = b₀) = d) =
        (univ.powersetCard d).biUnion fibre := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ, fibre]
    exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨S, hSd, hfS⟩ => hfS ▸ hSd⟩
  have hdisj : Set.PairwiseDisjoint
      ((univ.powersetCard d : Finset (Finset α)) : Set (Finset α)) fibre :=
    fun _ _ _ _ hne => Finset.disjoint_left.2 fun _ h1 h2 =>
      hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  rw [hpart, card_biUnion hdisj]
  have hfib : ∀ S ∈ univ.powersetCard d,
      #(fibre S) = (Fintype.card β - 1) ^ (Fintype.card α - d) := by
    intro S hS
    let e' : {f : α → β // f ∈ fibre S} ≃ ({a : α // a ∉ S} → {b : β // b ≠ b₀}) :=
      (Equiv.subtypeEquivRight fun f => by simp [fibre]).trans (fiberEquiv b₀ S)
    rw [← Fintype.card_coe, Fintype.card_congr e', Fintype.card_fun,
      Fintype.card_subtype_compl, Fintype.card_subtype_eq,
      Fintype.card_subtype_compl, Fintype.card_coe, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, smul_eq_mul]

/-- Exact count of assignments `Fin n → Fin B` sending `d` balls to `j₁` and `d` balls to `j₂`
(`j₁ ≠ j₂`). -/
private theorem card_filter_binLoad_pair_eq (n B d : ℕ) {j₁ j₂ : Fin B} (hne : j₁ ≠ j₂) :
    #(univ.filter fun A : Fin n → Fin B =>
        #(univ.filter fun i : Fin n => A i = j₁) = d ∧
        #(univ.filter fun i : Fin n => A i = j₂) = d) =
      n.choose d * (n - d).choose d * (B - 2) ^ (n - 2 * d) := by
  classical
  let fibre (S₁ : Finset (Fin n)) : Finset (Fin n → Fin B) :=
    univ.filter fun A =>
      (univ.filter fun i => A i = j₁) = S₁ ∧ #(univ.filter fun i => A i = j₂) = d
  have hpart :
      (univ.filter fun A : Fin n → Fin B =>
          #(univ.filter fun i : Fin n => A i = j₁) = d ∧
          #(univ.filter fun i : Fin n => A i = j₂) = d) =
        (univ.powersetCard d).biUnion fibre := by
    ext A
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ, fibre]
    exact ⟨fun ⟨h1, h2⟩ => ⟨_, h1, rfl, h2⟩, fun ⟨S₁, hS₁, hA1, hA2⟩ => ⟨hA1 ▸ hS₁, hA2⟩⟩
  have hdisj : Set.PairwiseDisjoint
      ((univ.powersetCard d : Finset (Finset (Fin n))) : Set (Finset (Fin n))) fibre :=
    fun _ _ _ _ hS => Finset.disjoint_left.2 fun _ h1 h2 =>
      hS ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
  rw [hpart, card_biUnion hdisj]
  have hfib : ∀ S₁ ∈ univ.powersetCard d,
      #(fibre S₁) = (n - d).choose d * (B - 2) ^ (n - 2 * d) := by
    intro S₁ hS₁
    let b₂ : {x : Fin B // x ≠ j₁} := ⟨j₂, hne.symm⟩
    have hcard_eq (A : Fin n → Fin B) (hA : (univ.filter fun i => A i = j₁) = S₁) :
        #(univ.filter fun u : {i : Fin n // i ∉ S₁} => fiberEquiv j₁ S₁ ⟨A, hA⟩ u = b₂) =
          #(univ.filter fun i : Fin n => A i = j₂) := by
      refine Finset.card_bij (fun u _ => u.val) ?_ (fun _ _ _ _ h => Subtype.ext h) ?_
      · intro u hu
        exact mem_filter.mpr ⟨mem_univ u.val, congrArg Subtype.val (mem_filter.mp hu).2⟩
      · intro i hi
        have hi2 : A i = j₂ := (mem_filter.mp hi).2
        have hiNot : i ∉ S₁ := fun hS =>
          hne ((mem_filter.mp (hA.symm ▸ hS)).2.symm.trans hi2)
        exact ⟨⟨i, hiNot⟩, mem_filter.mpr ⟨mem_univ _, Subtype.ext hi2⟩, rfl⟩
    let eS : {A : Fin n → Fin B // A ∈ fibre S₁} ≃
        {g : {i : Fin n // i ∉ S₁} → {x : Fin B // x ≠ j₁} //
          #(univ.filter fun u => g u = b₂) = d} :=
      { toFun := fun ⟨A, hA⟩ =>
          ⟨fiberEquiv j₁ S₁ ⟨A, (mem_filter.mp hA).2.1⟩,
            (hcard_eq A (mem_filter.mp hA).2.1).trans (mem_filter.mp hA).2.2⟩
        invFun := fun ⟨g, hg⟩ =>
          ⟨((fiberEquiv j₁ S₁).symm g).val, mem_filter.mpr ⟨mem_univ _,
            ((fiberEquiv j₁ S₁).symm g).property, by
              have h := hcard_eq ((fiberEquiv j₁ S₁).symm g).val
                ((fiberEquiv j₁ S₁).symm g).property
              rw [Equiv.apply_symm_apply] at h
              exact h.symm.trans hg⟩⟩
        left_inv := fun ⟨A, hA⟩ => Subtype.ext <| by
          have h := congrArg Subtype.val
            ((fiberEquiv j₁ S₁).symm_apply_apply ⟨A, (mem_filter.mp hA).2.1⟩)
          exact h
        right_inv := fun ⟨g, _⟩ => Subtype.ext <| (fiberEquiv j₁ S₁).apply_symm_apply g }
    rw [← Fintype.card_coe, Fintype.card_congr eS, Fintype.card_subtype,
      card_filter_fiber_eq d b₂, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe, (mem_powersetCard.mp hS₁).2, Fintype.card_subtype_compl,
      Fintype.card_fin, Fintype.card_subtype_eq]
    rw [show B - 1 - 1 = B - 2 by omega, show n - d - d = n - 2 * d by omega]
  rw [sum_congr rfl hfib, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    smul_eq_mul, mul_assoc]

/-- Negative correlation of exact-load events for two distinct bins when `n` balls are thrown
uniformly into `B ≥ 2` bins, with `2 * n ≤ d * B` and `2 * d ≤ n`:
`Pr[L_{j₁} = d ∧ L_{j₂} = d] ≤ Pr[L_j = d] ^ 2`. -/
private theorem pair_prob_le_sq_single_prob {n B d : ℕ} (hB : 2 ≤ B) (hd : 2 * n ≤ d * B)
    (h2d : 2 * d ≤ n) :
    ((n.choose d : ℝ) * ((n - d).choose d : ℝ) * ((B - 2 : ℕ) : ℝ) ^ (n - 2 * d)) /
        (B : ℝ) ^ n ≤
      (((n.choose d : ℝ) * ((B - 1 : ℕ) : ℝ) ^ (n - d)) / (B : ℝ) ^ n) ^ 2 := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  -- Step 1: `(B - 2) * B ≤ (B - 1) ^ 2`.
  have hquad : ((B - 2 : ℕ) : ℝ) * (B : ℝ) ≤ ((B - 1 : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_sub hB, Nat.cast_sub (by omega : 1 ≤ B)]
    cast_nlinarith
  have hpow1 : (((B - 2 : ℕ) : ℝ) * (B : ℝ)) ^ (n - 2 * d) ≤
      (((B - 1 : ℕ) : ℝ) ^ 2) ^ (n - 2 * d) :=
    pow_le_pow_left₀ (by positivity) hquad (n - 2 * d)
  -- Step 2: `C(n - d, d) * B^(2d) ≤ C(n, d) * (B - 1)^(2d)`.
  have hchoose : ((n - d).choose d : ℝ) * (B : ℝ) ^ (2 * d) ≤
      (n.choose d : ℝ) * ((B - 1 : ℕ) : ℝ) ^ (2 * d) := by
    have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
    suffices hdesc : ((n - d).descFactorial d : ℝ) * (B : ℝ) ^ (2 * d) ≤
        (n.descFactorial d : ℝ) * ((B - 1 : ℕ) : ℝ) ^ (2 * d) by
      have h1 : (d.factorial : ℝ) * ((n - d).choose d : ℝ) = ((n - d).descFactorial d : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose (n - d) d).symm
      have h2 : (d.factorial : ℝ) * (n.choose d : ℝ) = (n.descFactorial d : ℝ) := by
        exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n d).symm
      rw [← h1, ← h2] at hdesc
      exact le_of_mul_le_mul_left (by linarith :
        (d.factorial : ℝ) * (((n - d).choose d : ℝ) * (B : ℝ) ^ (2 * d)) ≤
        (d.factorial : ℝ) * ((n.choose d : ℝ) * ((B - 1 : ℕ) : ℝ) ^ (2 * d))) hfac_pos
    rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range, Nat.cast_prod,
      Nat.cast_prod]
    have hpow_B : (B : ℝ) ^ (2 * d) = ∏ _i ∈ range d, ((B : ℝ) ^ 2) := by
      rw [prod_const, card_range, ← pow_mul]
    have hpow_B1 : ((B - 1 : ℕ) : ℝ) ^ (2 * d) = ∏ _i ∈ range d, (((B - 1 : ℕ) : ℝ) ^ 2) := by
      rw [prod_const, card_range, ← pow_mul]
    rw [hpow_B, hpow_B1, ← prod_mul_distrib, ← prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i hi => ?_
    rw [mem_range] at hi
    rw [Nat.cast_sub (by omega : i ≤ n - d), Nat.cast_sub (by omega : d ≤ n),
      Nat.cast_sub (by omega : i ≤ n), Nat.cast_sub (by omega : 1 ≤ B)]
    -- RHS - LHS = (d * B - 2 * n) * B + n + i * (2 * B - 1) ≥ 0.
    cast_nlinarith only [hd, hB]
  -- Combine Step 1 and Step 2.
  have hexp_n : n - 2 * d + 2 * d = n := by omega
  have hexp_B1 : 2 * (n - 2 * d) + 2 * d = 2 * (n - d) := by omega
  have hnum :
      (n.choose d : ℝ) * ((n - d).choose d : ℝ) * ((B - 2 : ℕ) : ℝ) ^ (n - 2 * d) * (B : ℝ) ^ n ≤
      (n.choose d : ℝ) ^ 2 * ((B - 1 : ℕ) : ℝ) ^ (2 * (n - d)) := by
    have h1 : ((B - 2 : ℕ) : ℝ) ^ (n - 2 * d) * (B : ℝ) ^ (n - 2 * d) ≤
        ((B - 1 : ℕ) : ℝ) ^ (2 * (n - 2 * d)) := by
      simpa only [mul_pow, ← pow_mul] using hpow1
    have hprod :
        (((n - d).choose d : ℝ) * (B : ℝ) ^ (2 * d)) *
          (((B - 2 : ℕ) : ℝ) ^ (n - 2 * d) * (B : ℝ) ^ (n - 2 * d)) ≤
        ((n.choose d : ℝ) * ((B - 1 : ℕ) : ℝ) ^ (2 * d)) *
          ((B - 1 : ℕ) : ℝ) ^ (2 * (n - 2 * d)) :=
      mul_le_mul hchoose h1 (by positivity) (by positivity)
    have hlhs :
        (n.choose d : ℝ) * ((n - d).choose d : ℝ) * ((B - 2 : ℕ) : ℝ) ^ (n - 2 * d) *
          (B : ℝ) ^ n =
        (n.choose d : ℝ) *
          ((((n - d).choose d : ℝ) * (B : ℝ) ^ (2 * d)) *
            (((B - 2 : ℕ) : ℝ) ^ (n - 2 * d) * (B : ℝ) ^ (n - 2 * d))) := by
      have hB_split : (B : ℝ) ^ n = (B : ℝ) ^ (2 * d) * (B : ℝ) ^ (n - 2 * d) := by
        rw [← pow_add, add_comm, hexp_n]
      rw [hB_split]
      ring
    have hrhs :
        (n.choose d : ℝ) ^ 2 * ((B - 1 : ℕ) : ℝ) ^ (2 * (n - d)) =
        (n.choose d : ℝ) *
          (((n.choose d : ℝ) * ((B - 1 : ℕ) : ℝ) ^ (2 * d)) *
            ((B - 1 : ℕ) : ℝ) ^ (2 * (n - 2 * d))) := by
      have hB1_split : ((B - 1 : ℕ) : ℝ) ^ (2 * (n - d)) =
          ((B - 1 : ℕ) : ℝ) ^ (2 * d) * ((B - 1 : ℕ) : ℝ) ^ (2 * (n - 2 * d)) := by
        rw [← pow_add, add_comm, hexp_B1]
      rw [hB1_split]
      ring
    rw [hlhs, hrhs]
    exact mul_le_mul_of_nonneg_left hprod (Nat.cast_nonneg _)
  rw [div_pow, mul_pow, ← pow_mul, mul_comm (n - d) 2]
  rw [div_le_div_iff₀ (pow_pos hB_pos n) (pow_pos (pow_pos hB_pos n) 2)]
  have hcancel :
      (n.choose d : ℝ) * ((n - d).choose d : ℝ) * ((B - 2 : ℕ) : ℝ) ^ (n - 2 * d) *
        ((B : ℝ) ^ n) ^ 2 =
      ((n.choose d : ℝ) * ((n - d).choose d : ℝ) * ((B - 2 : ℕ) : ℝ) ^ (n - 2 * d) *
        (B : ℝ) ^ n) * (B : ℝ) ^ n := by ring
  rw [hcancel]
  exact mul_le_mul_of_nonneg_right hnum (by positivity)

/-- Falling-factorial lower bound: whenever `2 * d ≤ n` (`1 ≤ n`),
`(1 / 2) ^ d ≤ (n)_d / n ^ d`. -/
theorem half_pow_le_descFactorial_div_pow {n d : ℕ} (hn : 1 ≤ n) (h2d : 2 * d ≤ n) :
    (1 / 2 : ℝ) ^ d ≤ (n.descFactorial d : ℝ) / (n : ℝ) ^ d := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hhalf : (1 / 2 : ℝ) ^ d = ∏ _i ∈ range d, (1 / 2 : ℝ) := by rw [prod_const, card_range]
  have hpow_n : (n : ℝ) ^ d = ∏ _i ∈ range d, (n : ℝ) := by rw [prod_const, card_range]
  rw [hhalf, hpow_n, ← Finset.prod_div_distrib]
  refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun i hi => ?_
  rw [mem_range] at hi
  rw [div_le_div_iff₀ (by norm_num) hn_pos, Nat.cast_sub (by omega : i ≤ n)]
  cast_linarith only [show 2 * i ≤ n by omega]

/-- Rewrite the exact single-bin occupancy probability `C(n, d) * (B - 1)^(n - d) / B^n`
in terms of `(n)_d / n^d`, mean load `n / B`, and `((B - 1) / B)^(n - d)`. -/
theorem exactBinLoadProb_eq_descFactorial_mul {n B d : ℕ} (hB : 1 ≤ B) (hd : d ≤ n) :
    ((n.choose d : ℝ) * ((B - 1 : ℕ) : ℝ) ^ (n - d)) / (B : ℝ) ^ n =
      ((n.descFactorial d : ℝ) / (n : ℝ) ^ d) *
        (((n : ℝ) / (B : ℝ)) ^ d / (d.factorial : ℝ)) *
        (((B - 1 : ℕ) : ℝ) / (B : ℝ)) ^ (n - d) := by
  rcases eq_or_ne n 0 with rfl | hn
  · obtain rfl : d = 0 := Nat.le_zero.mp hd
    simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr hB
    have hchoose_eq : (n.choose d : ℝ) = (n.descFactorial d : ℝ) / (d.factorial : ℝ) := by
      rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), mul_comm]
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n d).symm
    have hB_split : (B : ℝ) ^ n = (B : ℝ) ^ d * (B : ℝ) ^ (n - d) := by
      rw [← pow_add, Nat.add_sub_of_le hd]
    rw [hchoose_eq, hB_split, div_pow, div_pow]
    field_simp [hB_pos.ne', hn_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)]

/-- Lower bound on `B * p_d` for `n = a * B` balls thrown uniformly into `B ≥ 2` bins: whenever
`1 ≤ a`, `2 * a ≤ d`, `2 * d ≤ n`, and `3 ^ a * 2 ^ d * d! ≤ B * a ^ d`, the expected number of
bins receiving exact load `d` is at least `1`. -/
private theorem one_le_expected_count_exact {n a B d : ℕ} (hn : n = a * B)
    (ha : 1 ≤ a) (hB : 2 ≤ B) (hd : 2 * a ≤ d) (h2d : 2 * d ≤ n)
    (hcond : 3 ^ a * 2 ^ d * d.factorial ≤ B * a ^ d) :
    1 ≤ (B : ℝ) * (((n.choose d : ℝ) * ((B - 1 : ℕ) : ℝ) ^ (n - d)) / (B : ℝ) ^ n) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hn_pos_nat : 0 < n := by
    rw [hn]
    exact Nat.mul_pos (by omega) (by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  -- `((B - 1) / B)^(n - d) ≥ ((B - 1) / B)^(a * (B - 1)) = ((1 - B⁻¹)^(B - 1))^a ≥ (1 / 3)^a`.
  have hpow_ge : (1 / 3 : ℝ) ^ a ≤ (((B - 1 : ℕ) : ℝ) / (B : ℝ)) ^ (n - d) := by
    have hdiv_eq : ((B - 1 : ℕ) : ℝ) / (B : ℝ) = 1 - (B : ℝ)⁻¹ := by
      rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one, sub_div, div_self hB_pos.ne', one_div]
    rw [hdiv_eq]
    have hbase_nn : 0 ≤ 1 - (B : ℝ)⁻¹ := by
      rw [sub_nonneg, inv_le_one_iff₀]
      right
      exact_mod_cast (by omega : 1 ≤ B)
    have hbase_le1 : 1 - (B : ℝ)⁻¹ ≤ 1 := by
      have : 0 ≤ (B : ℝ)⁻¹ := inv_nonneg.mpr hB_pos.le
      linarith
    have hexp_le : n - d ≤ a * (B - 1) := by
      have hmul : a * B = a * (B - 1) + a := by
        cases B with
        | zero => omega
        | succ B' => simp [Nat.mul_succ]
      omega
    have hmono : (1 - (B : ℝ)⁻¹) ^ (a * (B - 1)) ≤ (1 - (B : ℝ)⁻¹) ^ (n - d) :=
      pow_le_pow_of_le_one hbase_nn hbase_le1 hexp_le
    have hstep : (1 / 3 : ℝ) ≤ (1 - (B : ℝ)⁻¹) ^ (B - 1) := by
      have hB1 : ((B - 1 : ℕ) : ℝ) + 1 ≤ (B : ℝ) := by
        exact_mod_cast (by omega : B - 1 + 1 ≤ B)
      have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
      have heinv : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) hexp1.le
      exact heinv.trans (Real.exp_neg_one_le_one_sub_inv_pow hB1)
    calc (1 / 3 : ℝ) ^ a
        ≤ ((1 - (B : ℝ)⁻¹) ^ (B - 1)) ^ a := pow_le_pow_left₀ (by norm_num) hstep a
      _ = (1 - (B : ℝ)⁻¹) ^ (a * (B - 1)) := by rw [← pow_mul, mul_comm]
      _ ≤ (1 - (B : ℝ)⁻¹) ^ (n - d) := hmono
  have hdesc_ge : (1 / 2 : ℝ) ^ d ≤ (n.descFactorial d : ℝ) / (n : ℝ) ^ d :=
    half_pow_le_descFactorial_div_pow hn_pos_nat h2d
  have hn_div : (n : ℝ) / (B : ℝ) = (a : ℝ) := by
    have hn_cast : (n : ℝ) = (a : ℝ) * (B : ℝ) := by exact_mod_cast hn
    rw [hn_cast, mul_div_cancel_right₀ _ hB_pos.ne']
  rw [exactBinLoadProb_eq_descFactorial_mul (by omega) (by omega), hn_div]
  have hcond_r : (3 : ℝ) ^ a * (2 : ℝ) ^ d * (d.factorial : ℝ) ≤ (B : ℝ) * (a : ℝ) ^ d := by
    exact_mod_cast hcond
  have hprod_ge :
      (1 / 2 : ℝ) ^ d * ((a : ℝ) ^ d / (d.factorial : ℝ)) * (1 / 3 : ℝ) ^ a ≤
        ((n.descFactorial d : ℝ) / (n : ℝ) ^ d) * ((a : ℝ) ^ d / (d.factorial : ℝ)) *
          (((B - 1 : ℕ) : ℝ) / (B : ℝ)) ^ (n - d) := by gcongr
  have hsimp :
      (B : ℝ) * ((1 / 2 : ℝ) ^ d * ((a : ℝ) ^ d / (d.factorial : ℝ)) * (1 / 3 : ℝ) ^ a) =
        ((B : ℝ) * (a : ℝ) ^ d) / ((3 : ℝ) ^ a * (2 : ℝ) ^ d * (d.factorial : ℝ)) := by
    rw [one_div_pow, one_div_pow]
    field_simp
  have hge1 : 1 ≤ ((B : ℝ) * (a : ℝ) ^ d) / ((3 : ℝ) ^ a * (2 : ℝ) ^ d * (d.factorial : ℝ)) :=
    (one_le_div (by positivity)).mpr hcond_r
  calc (1 : ℝ) ≤ (B : ℝ) * ((1 / 2 : ℝ) ^ d * ((a : ℝ) ^ d / (d.factorial : ℝ)) *
          (1 / 3 : ℝ) ^ a) := by
        rw [hsimp]
        exact hge1
    _ ≤ (B : ℝ) * (((n.descFactorial d : ℝ) / (n : ℝ) ^ d) * ((a : ℝ) ^ d / (d.factorial : ℝ)) *
          (((B - 1 : ℕ) : ℝ) / (B : ℝ)) ^ (n - d)) :=
        mul_le_mul_of_nonneg_left hprod_ge hB_pos.le

/-- **General Paley–Zygmund balls-into-bins lower tail** ([Vocking2007], §20.4.1, Proposition 20.11,
p. 530): when `n` balls are thrown independently and uniformly into `B ≥ 2` bins, if
`2 * n ≤ d * B`, `2 * d ≤ n`, and the expected number of bins with exact occupancy `d` is at
least `1`, then some bin receives at least `d` balls with probability at least `1 / 2`. -/
theorem ballsIntoBins_tail_ge_half_of_one_le {n B d : ℕ} [NeZero B]
    (hB : 2 ≤ B) (hd : 2 * n ≤ d * B) (h2d : 2 * d ≤ n)
    (hBp_ge1 : 1 ≤ (B : ℝ) * (((n.choose d : ℝ) * ((B - 1 : ℕ) : ℝ) ^ (n - d)) / (B : ℝ) ^ n)) :
    (1 / 2 : ℝ) ≤
      ∑ A : Fin n → Fin B,
        if ∃ j : Fin B, d ≤ #(univ.filter fun i : Fin n => A i = j) then
          (1 / (B : ℝ)) ^ n
        else 0 := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := Nat.cast_pos.mpr (NeZero.pos B)
  set w : ℝ := (1 / (B : ℝ)) ^ n
  have hw_nn : 0 ≤ w := by positivity
  let ind (A : Fin n → Fin B) (j : Fin B) : ℝ :=
    if #(univ.filter fun i : Fin n => A i = j) = d then 1 else 0
  let Y (A : Fin n → Fin B) : ℝ := ∑ j : Fin B, ind A j
  let good : Finset (Fin n → Fin B) := univ.filter fun A => 0 < Y A
  set p : ℝ := ((n.choose d : ℝ) * ((B - 1 : ℕ) : ℝ) ^ (n - d)) / (B : ℝ) ^ n
  set q : ℝ :=
    ((n.choose d : ℝ) * ((n - d).choose d : ℝ) * ((B - 2 : ℕ) : ℝ) ^ (n - 2 * d)) / (B : ℝ) ^ n
  have hbin : ∀ j : Fin B, ∑ A : Fin n → Fin B, w * ind A j = p := fun j => by
    simp only [ind, mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul,
      card_filter_fiber_eq, Fintype.card_fin]
    simp only [w, p, one_div_pow, Nat.cast_mul, Nat.cast_pow]
    ring
  have hEY : ∑ A : Fin n → Fin B, w * Y A = (B : ℝ) * p := by
    sum_ring [Y, hbin, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hEY2 : ∑ A : Fin n → Fin B, w * (Y A) ^ 2 =
      (B : ℝ) * p + (B : ℝ) * ((B : ℝ) - 1) * q := by
    have hmid : ∑ A : Fin n → Fin B, w * (Y A) ^ 2 =
        ∑ j₁ : Fin B, ∑ j₂ : Fin B, ∑ A : Fin n → Fin B, w * (ind A j₁ * ind A j₂) := by
      sum_ring [Y]
    have hpair (j₁ j₂ : Fin B) :
        ∑ A : Fin n → Fin B, w * (ind A j₁ * ind A j₂) = q + if j₁ = j₂ then p - q else 0 := by
      by_cases h : j₁ = j₂
      · subst h
        have hind (A : Fin n → Fin B) : ind A j₁ * ind A j₁ = ind A j₁ := by
          simp only [ind]
          split_ifs <;> ring
        simp only [hind, hbin, ↓reduceIte, add_sub_cancel]
      · have hind (A : Fin n → Fin B) :
            w * (ind A j₁ * ind A j₂) =
              if #(univ.filter fun i : Fin n => A i = j₁) = d ∧
                 #(univ.filter fun i : Fin n => A i = j₂) = d then w else 0 := by
          simp only [ind]
          split_ifs <;> simp_all
        simp only [hind, ← sum_filter, sum_const, nsmul_eq_mul,
          card_filter_binLoad_pair_eq n B d h, h, ↓reduceIte, add_zero]
        simp only [w, q, one_div_pow, Nat.cast_mul, Nat.cast_pow]
        ring
    rw [hmid]
    simp only [hpair, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
    sum_ring [Fintype.card_fin]
  have hY_nn : ∀ A, 0 ≤ Y A := fun A =>
    sum_nonneg fun j _ => by
      simp only [ind]
      split_ifs <;> norm_num
  have hEY_good : ∑ A ∈ good, w * Y A = ∑ A : Fin n → Fin B, w * Y A := by
    refine sum_subset (subset_univ good) fun A _ hA => ?_
    simp only [good, mem_filter, mem_univ, true_and, not_lt] at hA
    rw [le_antisymm hA (hY_nn A), mul_zero]
  have hCS : (∑ A ∈ good, w * Y A) ^ 2 ≤
      (∑ A ∈ good, w) * (∑ A ∈ good, w * (Y A) ^ 2) := by
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq good
      (fun _ => Real.sqrt w) (fun A => Real.sqrt w * Y A)
    have hlhs : ∑ A ∈ good, Real.sqrt w * (Real.sqrt w * Y A) = ∑ A ∈ good, w * Y A :=
      sum_congr rfl fun A _ => by
        rw [← mul_assoc, Real.mul_self_sqrt hw_nn]
    have hrhs1 : ∑ A ∈ good, (Real.sqrt w) ^ 2 = ∑ A ∈ good, w :=
      sum_congr rfl fun _ _ => Real.sq_sqrt hw_nn
    have hrhs2 : ∑ A ∈ good, (Real.sqrt w * Y A) ^ 2 = ∑ A ∈ good, w * (Y A) ^ 2 :=
      sum_congr rfl fun A _ => by rw [mul_pow, Real.sq_sqrt hw_nn]
    rwa [hlhs, hrhs1, hrhs2] at h1
  have hEY2_mono : ∑ A ∈ good, w * (Y A) ^ 2 ≤ ∑ A : Fin n → Fin B, w * (Y A) ^ 2 :=
    sum_le_univ_sum_of_nonneg fun A => mul_nonneg hw_nn (sq_nonneg _)
  have hPZ : ((B : ℝ) * p) ^ 2 ≤
      (∑ A ∈ good, w) * ((B : ℝ) * p + (B : ℝ) * ((B : ℝ) - 1) * q) := by
    calc ((B : ℝ) * p) ^ 2
        = (∑ A ∈ good, w * Y A) ^ 2 := by rw [hEY_good, hEY]
      _ ≤ (∑ A ∈ good, w) * (∑ A ∈ good, w * (Y A) ^ 2) := hCS
      _ ≤ (∑ A ∈ good, w) * (∑ A : Fin n → Fin B, w * (Y A) ^ 2) :=
          mul_le_mul_of_nonneg_left hEY2_mono (sum_nonneg fun _ _ => hw_nn)
      _ = (∑ A ∈ good, w) * ((B : ℝ) * p + (B : ℝ) * ((B : ℝ) - 1) * q) := by rw [hEY2]
  have hq_le : q ≤ p ^ 2 := pair_prob_le_sq_single_prob hB hd h2d
  have hEY2_le : (B : ℝ) * p + (B : ℝ) * ((B : ℝ) - 1) * q ≤ 2 * ((B : ℝ) * p) ^ 2 := by
    have hB1_nn : 0 ≤ (B : ℝ) - 1 := by cast_linarith [NeZero.pos B]
    have hq_term : (B : ℝ) * ((B : ℝ) - 1) * q ≤ ((B : ℝ) * p) ^ 2 := by
      linarith [mul_le_mul_of_nonneg_left hq_le (mul_nonneg hB_pos.le hB1_nn),
        mul_nonneg hB_pos.le (sq_nonneg p)]
    nlinarith
  have hprob_good : (1 / 2 : ℝ) ≤ ∑ A ∈ good, w := by
    have hsum_nn : 0 ≤ ∑ A ∈ good, w := sum_nonneg fun _ _ => hw_nn
    have hcomb : ((B : ℝ) * p) ^ 2 ≤ (∑ A ∈ good, w) * (2 * ((B : ℝ) * p) ^ 2) :=
      hPZ.trans (mul_le_mul_of_nonneg_left hEY2_le hsum_nn)
    have hpos_sq : 0 < ((B : ℝ) * p) ^ 2 := by nlinarith
    nlinarith
  have hgood_sub : ∀ A ∈ good, ∃ j : Fin B, d ≤ #(univ.filter fun i : Fin n => A i = j) := by
    intro A hA
    simp only [good, mem_filter, mem_univ, true_and] at hA
    obtain ⟨j, -, hj⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
      (by simpa only [sum_const_zero] using hA)
    exact ⟨j, (not_ne_iff.1 fun hne => by simp [ind, hne] at hj).ge⟩
  calc (1 / 2 : ℝ) ≤ ∑ A ∈ good, w := hprob_good
    _ = ∑ A ∈ good,
          if ∃ j : Fin B, d ≤ #(univ.filter fun i : Fin n => A i = j) then w else 0 := by
        exact sum_congr rfl fun A hA => (ite_eq_left (hgood_sub A hA)).symm
    _ ≤ ∑ A : Fin n → Fin B,
          if ∃ j : Fin B, d ≤ #(univ.filter fun i : Fin n => A i = j) then w else 0 := by
        refine sum_le_univ_sum_of_nonneg fun A => ?_
        split_ifs
        · exact hw_nn
        · exact le_rfl

/-- **Balls-into-bins lower tail for `n = a * B` balls in `B` bins** ([Vocking2007], §20.4.1,
Proposition 20.11, p. 530): when `n = a * B` balls (`a ≥ 1`) are thrown independently and uniformly
into `B ≥ 2` bins, if `2 * a ≤ d`, `2 * d ≤ n`, and `3 ^ a * 2 ^ d * d! ≤ B * a ^ d`, then some
bin receives at least `d` balls with probability at least `1 / 2`. -/
theorem ballsIntoBins_mul_tail_ge_half {n a B d : ℕ} [NeZero B] (hn : n = a * B)
    (ha : 1 ≤ a) (hB : 2 ≤ B) (hd : 2 * a ≤ d) (h2d : 2 * d ≤ n)
    (hcond : 3 ^ a * 2 ^ d * d.factorial ≤ B * a ^ d) :
    (1 / 2 : ℝ) ≤
      ∑ A : Fin n → Fin B,
        if ∃ j : Fin B, d ≤ #(univ.filter fun i : Fin n => A i = j) then
          (1 / (B : ℝ)) ^ n
        else 0 :=
  ballsIntoBins_tail_ge_half_of_one_le hB
    (by rw [hn, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right B hd) h2d
    (one_le_expected_count_exact hn ha hB hd h2d hcond)

/-- **Balls-into-bins lower tail** ([Vocking2007], §20.4.1, Proposition 20.11, p. 530): when `m`
balls are thrown uniformly and independently into `m` bins, if `2 ≤ k` and `3 * 2 ^ k * k! ≤ m`,
then the maximum bin load is at least `k` with probability at least `1 / 2`. -/
theorem ballsIntoBins_tail_ge_half {m k : ℕ} [NeZero m] (hk : 2 ≤ k)
    (hm : 3 * 2 ^ k * k.factorial ≤ m) :
    (1 / 2 : ℝ) ≤
      ∑ A : Fin m → Fin m,
        if (k : ℝ) ≤ (unitIdenticalGame m).makespan A then
          productWeight (uniformMixedProfile m) A
        else 0 := by
  have h2k : 2 * k ≤ m := by
    have hk_le : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
    have hfac : 2 ≤ k.factorial := Nat.factorial_le hk
    nlinarith
  have hm2 : 2 ≤ m := by omega
  have hmul := ballsIntoBins_mul_tail_ge_half (n := m) (a := 1) (B := m) (d := k)
    (one_mul m).symm le_rfl hm2 (by omega) h2k (by simpa using hm)
  refine hmul.trans (sum_le_sum fun A _ => ?_)
  rw [uniformMixedProfile, productWeight_uniformBallsProfile]
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    obtain ⟨j, hj⟩ := h1
    apply h2
    calc (k : ℝ) ≤ (#(univ.filter fun i : Fin m => A i = j) : ℝ) := by exact_mod_cast hj
      _ = (unitIdenticalGame m).load A j := (load_unitIdenticalGame_eq_card m A j).symm
      _ ≤ (unitIdenticalGame m).makespan A := (unitIdenticalGame m).load_le_makespan A j
  · positivity
  · exact le_rfl

/-- Expectation consequence of the balls-into-bins lower tail: if `2 ≤ k` and `3 * 2 ^ k * k! ≤ m`,
then `expectedMakespan ≥ k / 2`. -/
theorem ballsIntoBins_expectedMakespan_ge_half_of_factorial {m k : ℕ} [NeZero m] (hk : 2 ≤ k)
    (hm : 3 * 2 ^ k * k.factorial ≤ m) :
    (k : ℝ) / 2 ≤ (unitIdenticalGame m).expectedMakespan (uniformMixedProfile m) := by
  have h := mul_le_sum_mul_of_tail_le (Nat.cast_nonneg k)
    (productWeight_nonneg fun i => (isMixedStrategy_uniformBallsProfile m m i).nonneg)
    (fun A => (unitIdenticalGame m).makespan_nonneg A)
    (fun _ hA => hA) (ballsIntoBins_tail_ge_half (m := m) hk hm)
  rw [LoadBalancingGame.expectedMakespan, uniformMixedProfile]
  linarith

/-- On `m ≥ 1` identical machines with `m` unit jobs, the uniform profile has expected makespan at
least `1`. -/
theorem one_le_expectedMakespan_unitIdenticalGame (m : ℕ) [NeZero m] :
    1 ≤ (unitIdenticalGame m).expectedMakespan (uniformMixedProfile m) :=
  (unitIdenticalGame m).le_expectedMakespan_of_forall
    (isMixedStrategy_uniformBallsProfile m m) fun A => by
      have h := (unitIdenticalGame m).optMakespan_le A
      rwa [optMakespan_unitIdenticalGame] at h

/-- **Balls-into-bins & identical-machine mixed PoA lower bound** ([KoutsoupiasPapadimitriou1999];
[CzumajVocking2002]; [Vocking2007], §20.4.1, Proposition 20.11 and Theorem 20.12, p. 530): for
every `m ≥ 3`, the uniform totally mixed Nash equilibrium on `m` unit jobs and `m` identical
machines achieves expected makespan at least `(1 / 20) * (log m / log (log m)) * optMakespan`. -/
theorem expectedMakespan_uniformMixedProfile_ge_log_div_log_log {m : ℕ} [NeZero m] (hm : 3 ≤ m) :
    (1 / 20 : ℝ) * (Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))) *
      (unitIdenticalGame m).optMakespan ≤
        (unitIdenticalGame m).expectedMakespan (uniformMixedProfile m) := by
  rw [optMakespan_unitIdenticalGame, mul_one]
  by_cases hm24 : 24 ≤ m
  · -- Large `m ≥ 24`: choose `k ≥ 2` with `3 * 2^k * k! ≤ m < 3 * 2^(k+1) * (k+1)!`.
    let f : ℕ → ℕ := fun k => 3 * 2 ^ k * k.factorial
    have hf_ge (k : ℕ) : k ≤ f k :=
      Nat.lt_two_pow_self.le.trans (by
        dsimp only [f]
        nlinarith [k.factorial_pos, Nat.one_le_two_pow (n := k)])
    obtain ⟨k, hk2, hfk_le, hm_lt_next⟩ :=
      (Filter.tendsto_atTop_mono hf_ge Filter.tendsto_id).exists_le_lt_succ
        (show f 2 ≤ m by
          norm_num [f, Nat.factorial]
          omega)
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hexp1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
    have hexp_lt_m : Real.exp (k : ℝ) < (m : ℝ) := by
      have hexpk : Real.exp (k : ℝ) < (3 : ℝ) ^ k := by
        rw [show (k : ℝ) = (k : ℕ) * (1 : ℝ) by ring, Real.exp_natCast_mul]
        exact pow_lt_pow_left₀ hexp1 (Real.exp_pos 1).le (by omega)
      have h3le : 3 ^ k ≤ m := by
        have h4 := four_pow_le_two_mul_two_pow_mul_factorial (by omega : 1 ≤ k)
        have h34 : 3 ^ k ≤ 4 ^ k := Nat.pow_le_pow_left (by norm_num) k
        have hfk' : 3 * (2 ^ k * k.factorial) ≤ m := by
          dsimp only [f] at hfk_le
          linarith
        omega
      have h3le_real : (3 : ℝ) ^ k ≤ (m : ℝ) := by exact_mod_cast h3le
      exact hexpk.trans_le h3le_real
    have hm_pos_real : (0 : ℝ) < (m : ℝ) := (Real.exp_pos _).trans hexp_lt_m
    have hlog3_le : Real.log 3 ≤ (k : ℝ) * Real.log (k : ℝ) := by
      real_log [show (3 : ℝ) ≤ (k : ℝ) ^ 2 by nlinarith]
    have hm_le_nat : m ≤ 3 * 2 ^ (k + 1) * (k + 1) ^ (k + 1) :=
      hm_lt_next.le.trans (Nat.mul_le_mul_left _ (Nat.factorial_le_pow (k + 1)))
    have hm_le : (m : ℝ) ≤ 3 * (2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
      exact_mod_cast hm_le_nat
    have hlogm_le : Real.log (m : ℝ) ≤ 6 * (k : ℝ) * Real.log (k : ℝ) := by
      have h1 := add_mul_log_two_le (d := 1) hk_real zero_le_one
      have h2 := add_one_mul_log_add_one_le hk_real
      real_log [hm_le]
    obtain ⟨hloglogm_pos, hratio_le_k⟩ :=
      inv_mul_log_div_log_log_le hk_real (by norm_num : (0 : ℝ) < 6) hexp_lt_m hlogm_le
    have hk_bound := ballsIntoBins_expectedMakespan_ge_half_of_factorial (m := m) hk2 hfk_le
    have hratio_nn : 0 ≤ Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) := by positivity
    linarith
  · -- Small `3 ≤ m ≤ 23`: `1 ≤ expectedMakespan` and `(1 / 20) * (log m / log (log m)) ≤ 1`.
    have h1 := one_le_expectedMakespan_unitIdenticalGame m
    suffices hsmall : Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) ≤ 20 by linarith
    by_cases hm3 : m = 3
    · subst hm3
      -- `13 / 12 < log 3 < 1.4` and `log (13 / 12) ≥ 1 / 13`, so `log 3 / log (log 3) < 18.2 < 20`.
      have hexp_1_12 : Real.exp (1 / 12 : ℝ) ≤ 12 / 11 := by
        real_log [show (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12 : ℝ)) by
          linarith [Real.add_one_le_exp (-(1 / 12 : ℝ))]]
      have hlog3_gt : (13 / 12 : ℝ) < Real.log 3 := by
        real_log [hexp_1_12, Real.exp_one_lt_d9,
          show (2.7182818286 : ℝ) * (12 / 11) < 3 by norm_num]
      have hlog3_lt : Real.log 3 < 1.4 := by
        real_log [show (3 : ℝ) < 4 by norm_num, Real.log_two_lt_d9]
      have hloglog3_ge : (1 / 13 : ℝ) ≤ Real.log (Real.log 3) := by
        real_log [hlog3_gt, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (13 / 12 : ℝ)⁻¹)]
      rw [div_le_iff₀ (by cast_linarith)]
      cast_linarith
    · -- `4 ≤ m ≤ 23`: `4 / 3 < log m < 3.5` and `log (log m) ≥ 1 / 4`, so ratio `≤ 14 ≤ 20`.
      have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 4 ≤ m)
      have hm32 : (m : ℝ) ≤ 32 := by exact_mod_cast (by omega : m ≤ 32)
      have hlogm_gt : (4 / 3 : ℝ) < Real.log (m : ℝ) := by real_log [hm4, Real.log_two_gt_d9]
      have hlogm_lt : Real.log (m : ℝ) < 3.5 := by real_log [hm32, Real.log_two_lt_d9]
      have hloglogm_ge : (1 / 4 : ℝ) ≤ Real.log (Real.log (m : ℝ)) := by
        real_log [hlogm_gt, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹)]
      rw [div_le_iff₀ (by linarith)]
      linarith

end Cslib.GameTheory.LoadBalancingGame
