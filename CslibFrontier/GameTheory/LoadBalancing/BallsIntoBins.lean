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
import CslibFrontier.Foundations.Data.Finset.Expect
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import CslibFrontier.Tactic.SumRing
import Mathlib.Analysis.Complex.ExponentialBounds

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
    ext; simp [uniformBallsProfile]
  exact hp ▸ (isIdentical_unitBallsGame n m).isTotallyMixedNash_uniform.1.1 i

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
    (unitIdenticalGame m).optMakespan = 1 :=
  le_antisymm (((unitIdenticalGame m).optMakespan_le id).trans
    (((unitIdenticalGame m).makespan_le_iff id).mpr fun j => by
      simp [LoadBalancingGame.load_eq_sum_div, filter_eq']))
    (by simpa only [unitIdenticalGame_weight] using
      (isIdentical_unitIdenticalGame m).weight_le_optMakespan (0 : Fin m))

/-- For `m ≥ 1`, the uniform mixed profile `1 / m` is a totally mixed Nash equilibrium of
`unitIdenticalGame m`. -/
theorem isTotallyMixedNash_uniformMixedProfile (m : ℕ) [NeZero m] :
    (unitIdenticalGame m).toCostGame.IsTotallyMixedNash (uniformMixedProfile m) := by
  have hp : uniformMixedProfile m = fun _ _ => (1 : ℝ) / Fintype.card (Fin m) := by
    ext; simp [uniformMixedProfile, uniformBallsProfile]
  exact hp ▸ (isIdentical_unitIdenticalGame m).isTotallyMixedNash_uniform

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
      · simp [ha, (g ⟨a, ha⟩).property]⟩
  left_inv := fun ⟨f, hf⟩ => Subtype.ext <| funext fun a => by
    dsimp only
    split_ifs with ha
    · exact (mem_filter.mp (hf ▸ ha)).2.symm
    · rfl
  right_inv := fun g => funext fun ⟨a, ha⟩ => Subtype.ext (dite_eq_right ha)

/-- Partition functions `α → β` whose `b₀`-fiber has cardinality `d` and satisfy `P` by the fiber
set `S ∈ powersetCard d`, transporting each fiber via `fiberEquiv b₀ S`. -/
private theorem card_filter_fiber_and {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (d : ℕ) (b₀ : β) (P : (α → β) → Prop) [DecidablePred P]
    (Q : (S : Finset α) → ({a : α // a ∉ S} → {b : β // b ≠ b₀}) → Prop)
    [∀ S, DecidablePred (Q S)]
    (hPQ : ∀ S f (hf : (univ.filter fun a => f a = b₀) = S),
      P f ↔ Q S (fiberEquiv b₀ S ⟨f, hf⟩)) :
    #(univ.filter fun f : α → β => #(univ.filter fun a => f a = b₀) = d ∧ P f) =
      ∑ S ∈ univ.powersetCard d,
        #(univ.filter fun g : {a : α // a ∉ S} → {b : β // b ≠ b₀} => Q S g) := by
  classical
  let fibre (S : Finset α) : Finset (α → β) :=
    univ.filter fun f => (univ.filter fun a => f a = b₀) = S ∧ P f
  have hpart : (univ.filter fun f : α → β => #(univ.filter fun a => f a = b₀) = d ∧ P f) =
      (univ.powersetCard d).biUnion fibre := Finset.ext fun f => by
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_powersetCard, subset_univ, fibre]
    exact ⟨fun ⟨h1, h2⟩ => ⟨_, h1, rfl, h2⟩, fun ⟨_, hS, hf, hP⟩ => ⟨hf ▸ hS, hP⟩⟩
  have hdisj : Set.PairwiseDisjoint
      ((univ.powersetCard d : Finset (Finset α)) : Set (Finset α)) fibre :=
    fun _ _ _ _ hne => Finset.disjoint_left.2 fun _ h1 h2 =>
      hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
  rw [hpart, card_biUnion hdisj]
  refine sum_congr rfl fun S _ => ?_
  let e : {f : α → β // f ∈ fibre S} ≃
      {g : {a : α // a ∉ S} → {b : β // b ≠ b₀} // Q S g} :=
    { toFun := fun ⟨f, hf⟩ =>
        ⟨fiberEquiv b₀ S ⟨f, (mem_filter.mp hf).2.1⟩,
          (hPQ S f (mem_filter.mp hf).2.1).mp (mem_filter.mp hf).2.2⟩
      invFun := fun ⟨g, hg⟩ =>
        ⟨((fiberEquiv b₀ S).symm g).val, mem_filter.mpr ⟨mem_univ _,
          ((fiberEquiv b₀ S).symm g).property,
          (hPQ S _ ((fiberEquiv b₀ S).symm g).property).mpr (by simpa using hg)⟩⟩
      left_inv := fun ⟨f, hf⟩ => by
        apply Subtype.ext
        dsimp only
        exact congrArg Subtype.val ((fiberEquiv b₀ S).symm_apply_apply ⟨f, (mem_filter.mp hf).2.1⟩)
      right_inv := fun ⟨g, _⟩ => Subtype.ext <| (fiberEquiv b₀ S).apply_symm_apply g }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_subtype]

/-- Exact count of functions `α → β` whose fiber over `b₀ : β` has cardinality `d`. -/
private theorem card_filter_fiber_eq {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (d : ℕ) (b₀ : β) :
    #(univ.filter fun f : α → β => #(univ.filter fun a : α => f a = b₀) = d) =
      (Fintype.card α).choose d * (Fintype.card β - 1) ^ (Fintype.card α - d) := by
  have h := card_filter_fiber_and (α := α) (β := β) d b₀ (fun _ => True) (fun _ _ => True)
    (fun _ _ _ => Iff.rfl)
  simp only [and_true, filter_true, card_univ, Fintype.card_fun, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq] at h
  rw [h, sum_congr rfl fun S hS => by rw [Fintype.card_coe, (mem_powersetCard.mp hS).2],
    sum_const, card_powersetCard, card_univ, smul_eq_mul]

/-- Exact count of assignments `Fin n → Fin B` sending `d` balls to `j₁` and `d` balls to `j₂`
(`j₁ ≠ j₂`). -/
private theorem card_filter_binLoad_pair_eq (n B d : ℕ) {j₁ j₂ : Fin B} (hne : j₁ ≠ j₂) :
    #(univ.filter fun A : Fin n → Fin B =>
        #(univ.filter fun i : Fin n => A i = j₁) = d ∧
        #(univ.filter fun i : Fin n => A i = j₂) = d) =
      n.choose d * (n - d).choose d * (B - 2) ^ (n - 2 * d) := by
  let b₂ : {x : Fin B // x ≠ j₁} := ⟨j₂, hne.symm⟩
  rw [card_filter_fiber_and d j₁ _ (fun _ g => #(univ.filter fun u => g u = b₂) = d)
    fun S₁ A hA => by
      suffices #(univ.filter fun u : {i : Fin n // i ∉ S₁} => fiberEquiv j₁ S₁ ⟨A, hA⟩ u = b₂) =
          #(univ.filter fun i : Fin n => A i = j₂) by rw [this]
      refine Finset.card_bij (fun u _ => u.val)
        (fun u hu => mem_filter.mpr ⟨mem_univ _, congrArg Subtype.val (mem_filter.mp hu).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) fun i hi => ?_
      have hi2 : A i = j₂ := (mem_filter.mp hi).2
      exact ⟨⟨i, fun hS => hne ((mem_filter.mp (hA.symm ▸ hS)).2.symm.trans hi2)⟩,
        mem_filter.mpr ⟨mem_univ _, Subtype.ext hi2⟩, rfl⟩]
  have hfib (S₁ : Finset (Fin n)) (hS₁ : S₁ ∈ univ.powersetCard d) :
      #(univ.filter fun g : {i : Fin n // i ∉ S₁} → {x : Fin B // x ≠ j₁} =>
          #(univ.filter fun u => g u = b₂) = d) = (n - d).choose d * (B - 2) ^ (n - 2 * d) := by
    rw [card_filter_fiber_eq d b₂, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe, (mem_powersetCard.mp hS₁).2, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_subtype_eq, show B - 1 - 1 = B - 2 by omega, show n - d - d = n - 2 * d by omega]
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
  have hquad : (B - 2) * B ≤ (B - 1) ^ 2 := by
    zify [hB, show 1 ≤ B by omega]
    nlinarith
  have hchoose : (n - d).choose d * B ^ (2 * d) ≤ n.choose d * (B - 1) ^ (2 * d) := by
    refine Nat.le_of_mul_le_mul_left ?_ (Nat.factorial_pos d)
    simp only [← mul_assoc, ← Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_prod_range, show B ^ (2 * d) = ∏ _i ∈ range d, B ^ 2 by
        rw [prod_const, card_range, ← pow_mul],
      show (B - 1) ^ (2 * d) = ∏ _i ∈ range d, (B - 1) ^ 2 by
        rw [prod_const, card_range, ← pow_mul], ← prod_mul_distrib]
    refine Finset.prod_le_prod fun i hi => ?_
    have := mem_range.mp hi
    zify [show i ≤ n - d by omega, show d ≤ n by omega, show i ≤ n by omega, show 1 ≤ B by omega]
    nlinarith
  have hnum : n.choose d * (n - d).choose d * (B - 2) ^ (n - 2 * d) * B ^ n ≤
      n.choose d ^ 2 * (B - 1) ^ (2 * (n - d)) := calc
    n.choose d * (n - d).choose d * (B - 2) ^ (n - 2 * d) * B ^ n
        = n.choose d * (((n - d).choose d * B ^ (2 * d)) *
            ((B - 2) ^ (n - 2 * d) * B ^ (n - 2 * d))) := by
          rw [show B ^ n = B ^ (2 * d) * B ^ (n - 2 * d) by rw [← pow_add, Nat.add_sub_of_le h2d]]
          ring
      _ ≤ n.choose d * ((n.choose d * (B - 1) ^ (2 * d)) * (B - 1) ^ (2 * (n - 2 * d))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hchoose (by
            simpa only [mul_pow, ← pow_mul] using Nat.pow_le_pow_left hquad (n - 2 * d)))
      _ = n.choose d ^ 2 * (B - 1) ^ (2 * (n - d)) := by
          rw [show (B - 1) ^ (2 * (n - d)) = (B - 1) ^ (2 * d) * (B - 1) ^ (2 * (n - 2 * d)) by
            rw [← pow_add, show 2 * d + 2 * (n - 2 * d) = 2 * (n - d) by omega]]
          ring
  rw [div_pow, mul_pow, ← pow_mul, mul_comm (n - d) 2,
    div_le_div_iff₀ (pow_pos hB_pos n) (pow_pos (pow_pos hB_pos n) 2), sq, ← mul_assoc]
  exact_mod_cast Nat.mul_le_mul_right (B ^ n) hnum

/-- Falling-factorial lower bound: whenever `2 * d ≤ n` (`1 ≤ n`),
`(1 / 2) ^ d ≤ (n)_d / n ^ d`. -/
theorem half_pow_le_descFactorial_div_pow {n d : ℕ} (hn : 1 ≤ n) (h2d : 2 * d ≤ n) :
    (1 / 2 : ℝ) ^ d ≤ (n.descFactorial d : ℝ) / (n : ℝ) ^ d := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod,
    show (1 / 2 : ℝ) ^ d = ∏ _i ∈ range d, (1 / 2 : ℝ) by rw [prod_const, card_range],
    show (n : ℝ) ^ d = ∏ _i ∈ range d, (n : ℝ) by rw [prod_const, card_range],
    ← Finset.prod_div_distrib]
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
    rw [hchoose_eq, show (B : ℝ) ^ n = (B : ℝ) ^ d * (B : ℝ) ^ (n - d) by
      rw [← pow_add, Nat.add_sub_of_le hd], div_pow, div_pow]
    field_simp [hB_pos.ne', hn_pos.ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)]

/-- Lower bound on `B * p_d` for `n = a * B` balls thrown uniformly into `B ≥ 2` bins: whenever
`1 ≤ a`, `2 * a ≤ d`, `2 * d ≤ n`, and `3 ^ a * 2 ^ d * d! ≤ B * a ^ d`, the expected number of
bins receiving exact load `d` is at least `1`. -/
private theorem one_le_expected_count_exact {n a B d : ℕ} (hn : n = a * B)
    (ha : 1 ≤ a) (hB : 2 ≤ B) (hd : 2 * a ≤ d) (h2d : 2 * d ≤ n)
    (hcond : 3 ^ a * 2 ^ d * d.factorial ≤ B * a ^ d) :
    1 ≤ (B : ℝ) * (((n.choose d : ℝ) * ((B - 1 : ℕ) : ℝ) ^ (n - d)) / (B : ℝ) ^ n) := by
  have hB_pos : (0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : 0 < B)
  have hpow_ge : (1 / 3 : ℝ) ^ a ≤ (((B - 1 : ℕ) : ℝ) / (B : ℝ)) ^ (n - d) := by
    rw [show ((B - 1 : ℕ) : ℝ) / (B : ℝ) = 1 - (B : ℝ)⁻¹ by
      rw [Nat.cast_sub (by omega : 1 ≤ B), Nat.cast_one, sub_div, div_self hB_pos.ne', one_div]]
    have hstep : (1 / 3 : ℝ) ≤ (1 - (B : ℝ)⁻¹) ^ (B - 1) :=
      (show (1 / 3 : ℝ) ≤ Real.exp (-1) by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))).trans
        (Real.exp_neg_one_le_one_sub_inv_pow (by exact_mod_cast (by omega : B - 1 + 1 ≤ B)))
    have hexp_le : n - d ≤ a * (B - 1) := by
      rw [Nat.mul_sub, mul_one]
      omega
    exact ((pow_le_pow_left₀ (by norm_num) hstep a).trans_eq (by rw [← pow_mul, mul_comm])).trans
      (pow_le_pow_of_le_one (sub_nonneg.mpr <| inv_le_one_of_one_le₀ (by cast_linarith))
        (by linarith [inv_nonneg.mpr hB_pos.le]) hexp_le)
  have hdesc := half_pow_le_descFactorial_div_pow
    (hn ▸ Nat.mul_pos (by omega) (by omega)) h2d
  rw [exactBinLoadProb_eq_descFactorial_mul (by omega) (by omega),
    show (n : ℝ) / (B : ℝ) = (a : ℝ) by rw [hn, Nat.cast_mul, mul_div_cancel_right₀ _ hB_pos.ne']]
  have hge1 : (1 : ℝ) ≤ (B : ℝ) * ((1 / 2 : ℝ) ^ d * ((a : ℝ) ^ d / (d.factorial : ℝ)) *
      (1 / 3 : ℝ) ^ a) := by
    rw [show (B : ℝ) * ((1 / 2 : ℝ) ^ d * ((a : ℝ) ^ d / (d.factorial : ℝ)) * (1 / 3 : ℝ) ^ a) =
      ((B : ℝ) * (a : ℝ) ^ d) / ((3 : ℝ) ^ a * (2 : ℝ) ^ d * (d.factorial : ℝ)) by
      rw [one_div_pow, one_div_pow]
      field_simp]
    exact (one_le_div (by positivity)).mpr (by exact_mod_cast hcond)
  exact hge1.trans (by gcongr)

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
  let ind (A : Fin n → Fin B) (j : Fin B) : ℝ :=
    if #(univ.filter fun i : Fin n => A i = j) = d then 1 else 0
  let Y (A : Fin n → Fin B) : ℝ := ∑ j : Fin B, ind A j
  set p : ℝ := ((n.choose d : ℝ) * ((B - 1 : ℕ) : ℝ) ^ (n - d)) / (B : ℝ) ^ n
  set q : ℝ :=
    ((n.choose d : ℝ) * ((n - d).choose d : ℝ) * ((B - 2 : ℕ) : ℝ) ^ (n - 2 * d)) / (B : ℝ) ^ n
  have hbin (j : Fin B) : ∑ A : Fin n → Fin B, w * ind A j = p := by
    simp only [ind, mul_ite, mul_one, mul_zero, ← sum_filter, sum_const, nsmul_eq_mul,
      card_filter_fiber_eq, Fintype.card_fin, w, p, one_div_pow, Nat.cast_mul, Nat.cast_pow]
    ring
  have hEY : ∑ A : Fin n → Fin B, w * Y A = (B : ℝ) * p := by
    sum_ring [Y, hbin, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hEY2 : ∑ A : Fin n → Fin B, w * (Y A) ^ 2 = (B : ℝ) * p + (B : ℝ) * ((B : ℝ) - 1) * q := by
    have hpair (j₁ j₂ : Fin B) :
        ∑ A : Fin n → Fin B, w * (ind A j₁ * ind A j₂) = q + if j₁ = j₂ then p - q else 0 := by
      rcases eq_or_ne j₁ j₂ with rfl | h
      · simp only [show ∀ A, ind A j₁ * ind A j₁ = ind A j₁ from fun A => by
          dsimp only [ind]
          split_ifs <;> ring, hbin, ↓reduceIte, add_sub_cancel]
      · rw [sum_congr rfl fun A _ => show w * (ind A j₁ * ind A j₂) =
            if #(univ.filter fun i : Fin n => A i = j₁) = d ∧
               #(univ.filter fun i : Fin n => A i = j₂) = d then w else 0 by
            dsimp only [ind]
            split_ifs <;> simp_all,
          ← sum_filter, sum_const, nsmul_eq_mul, card_filter_binLoad_pair_eq n B d h]
        simp only [h, ↓reduceIte, add_zero, w, q, one_div_pow, Nat.cast_mul, Nat.cast_pow]
        ring
    rw [show ∑ A : Fin n → Fin B, w * (Y A) ^ 2 =
        ∑ j₁ : Fin B, ∑ j₂ : Fin B, ∑ A : Fin n → Fin B, w * (ind A j₁ * ind A j₂) by sum_ring [Y]]
    simp only [hpair, sum_add_distrib, sum_ite_eq, mem_univ, ↓reduceIte]
    sum_ring [Fintype.card_fin]
  have hexp (f : (Fin n → Fin B) → ℝ) : univ.expect f = ∑ A, w * f A := by
    rw [Fintype.expect_eq_sum_div_card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow,
      div_eq_inv_mul, mul_sum]
    simp only [w, one_div_pow, one_div, Fintype.card_fin]
  let C : Finset (Fin n → Fin B) :=
    univ.filter fun A => ∃ j : Fin B, d ≤ #(univ.filter fun i : Fin n => A i = j)
  have hPZ := Fintype.sq_expect_le_dens_mul_expect_sq_of_eq_zero (C := C) (f := Y) fun A hA =>
    sum_eq_zero fun j _ => by
      simp only [C, mem_filter, mem_univ, true_and, not_exists, not_le] at hA
      exact ite_eq_right (hA j).ne
  rw [hexp, hexp, hEY, hEY2] at hPZ
  rw [show (∑ A : Fin n → Fin B,
      if ∃ j : Fin B, d ≤ #(univ.filter fun i : Fin n => A i = j) then w else 0) = C.dens by
    rw [← Fintype.expect_boole_mem (𝕜 := ℝ) C, hexp]
    exact sum_congr rfl fun A _ => by simp only [C, mem_filter, mem_univ, true_and, mul_boole]]
  have hEY2_le : (B : ℝ) * p + (B : ℝ) * ((B : ℝ) - 1) * q ≤ 2 * ((B : ℝ) * p) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left (pair_prob_le_sq_single_prob hB hd h2d)
      (mul_nonneg hB_pos.le (by cast_linarith [NeZero.pos B] : (0 : ℝ) ≤ (B : ℝ) - 1)),
      mul_nonneg hB_pos.le (sq_nonneg p)]
  nlinarith [NNRat.cast_nonneg (α := ℝ) C.dens, show 0 < ((B : ℝ) * p) ^ 2 by nlinarith]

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
    have : 2 ≤ k.factorial := Nat.factorial_le hk
    nlinarith [Nat.lt_two_pow_self (n := k)]
  refine (ballsIntoBins_mul_tail_ge_half (n := m) (a := 1) (B := m) (d := k)
    (one_mul m).symm le_rfl (by omega) (by omega) h2k (by simpa using hm)).trans
    (sum_le_sum fun A _ => ?_)
  rw [uniformMixedProfile, productWeight_uniformBallsProfile]
  split_ifs with h1 h2
  · exact le_rfl
  · obtain ⟨j, hj⟩ := h1
    exact absurd ((Nat.cast_le.mpr hj).trans
      ((load_unitIdenticalGame_eq_card m A j).symm.trans_le
        ((unitIdenticalGame m).load_le_makespan A j))) h2
  · positivity
  · exact le_rfl

/-- Expectation consequence of the balls-into-bins lower tail: if `2 ≤ k` and `3 * 2 ^ k * k! ≤ m`,
then `expectedMakespan ≥ k / 2`. -/
theorem ballsIntoBins_expectedMakespan_ge_half_of_factorial {m k : ℕ} [NeZero m] (hk : 2 ≤ k)
    (hm : 3 * 2 ^ k * k.factorial ≤ m) :
    (k : ℝ) / 2 ≤ (unitIdenticalGame m).expectedMakespan (uniformMixedProfile m) := by
  rw [LoadBalancingGame.expectedMakespan]
  linarith [mul_le_sum_mul_of_tail_le (Nat.cast_nonneg k)
    (productWeight_nonneg fun i => ((isMixedNash_uniformMixedProfile m).1 i).nonneg)
    (fun A => (unitIdenticalGame m).makespan_nonneg A) (fun _ hA => hA)
    (ballsIntoBins_tail_ge_half (m := m) hk hm)]

/-- On `m ≥ 1` identical machines with `m` unit jobs, the uniform profile has expected makespan at
least `1`. -/
theorem one_le_expectedMakespan_unitIdenticalGame (m : ℕ) [NeZero m] :
    1 ≤ (unitIdenticalGame m).expectedMakespan (uniformMixedProfile m) :=
  (unitIdenticalGame m).le_expectedMakespan_of_forall
    (isMixedStrategy_uniformBallsProfile m m) fun A =>
      optMakespan_unitIdenticalGame m ▸ (unitIdenticalGame m).optMakespan_le A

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
  · let f : ℕ → ℕ := fun k => 3 * 2 ^ k * k.factorial
    have hf_ge (k : ℕ) : k ≤ f k := Nat.lt_two_pow_self.le.trans <| by
      dsimp only [f]
      nlinarith [k.factorial_pos, Nat.one_le_two_pow (n := k)]
    obtain ⟨k, hk2, hfk_le, hm_lt_next⟩ :=
      (Filter.tendsto_atTop_mono hf_ge Filter.tendsto_id).exists_le_lt_succ
        (show f 2 ≤ m by norm_num [f, Nat.factorial]; omega)
    have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hexp_lt_m : Real.exp (k : ℝ) < (m : ℝ) := calc
      Real.exp (k : ℝ) = (Real.exp 1) ^ k := by rw [← Real.exp_natCast_mul, mul_one]
      _ < (3 : ℝ) ^ k := pow_lt_pow_left₀ (Real.exp_one_lt_d9.trans (by norm_num))
          (Real.exp_pos 1).le (by omega)
      _ ≤ (m : ℝ) := by
          exact_mod_cast (Nat.pow_le_pow_left (by norm_num : 3 ≤ 4) k).trans <| by
            dsimp only [f] at hfk_le
            nlinarith [four_pow_le_two_mul_two_pow_mul_factorial (by omega : 1 ≤ k)]
    have hlogm_le : Real.log (m : ℝ) ≤ 6 * (k : ℝ) * Real.log (k : ℝ) := by
      have hm_pos : (0 : ℝ) < (m : ℝ) := (Real.exp_pos _).trans hexp_lt_m
      have hm_le : (m : ℝ) ≤ 3 * (2 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
        exact_mod_cast hm_lt_next.le.trans (Nat.mul_le_mul_left _ (Nat.factorial_le_pow (k + 1)))
      real_log [hm_le, show Real.log 3 ≤ (k : ℝ) * Real.log (k : ℝ) by
          real_log [show (3 : ℝ) ≤ (k : ℝ) ^ 2 by nlinarith],
        add_mul_log_two_le (d := 1) hk_real zero_le_one, add_one_mul_log_add_one_le hk_real]
    obtain ⟨hloglogm_pos, hratio_le_k⟩ :=
      inv_mul_log_div_log_log_le hk_real (by norm_num : (0 : ℝ) < 6) hexp_lt_m hlogm_le
    linarith [ballsIntoBins_expectedMakespan_ge_half_of_factorial (m := m) hk2 hfk_le,
      show 0 ≤ Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) by positivity]
  · suffices hsmall : Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) ≤ 20 by
      linarith [one_le_expectedMakespan_unitIdenticalGame m]
    by_cases hm3 : m = 3
    · subst hm3
      have hlog3_gt : (13 / 12 : ℝ) < Real.log 3 := by
        real_log [show Real.exp (1 / 12 : ℝ) ≤ 12 / 11 by
            real_log [show (11 / 12 : ℝ) ≤ Real.exp (-(1 / 12 : ℝ)) by
              linarith [Real.add_one_le_exp (-(1 / 12 : ℝ))]],
          Real.exp_one_lt_d9, show (2.7182818286 : ℝ) * (12 / 11) < 3 by norm_num]
      have hloglog3_ge : (1 / 13 : ℝ) ≤ Real.log (Real.log 3) := by
        real_log [hlog3_gt, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (13 / 12 : ℝ)⁻¹)]
      rw [div_le_iff₀ (by cast_linarith)]
      cast_linarith [show Real.log 3 < 1.4 by
        real_log [show (3 : ℝ) < 4 by norm_num, Real.log_two_lt_d9]]
    · have hlogm_gt : (4 / 3 : ℝ) < Real.log (m : ℝ) := by
        real_log [show (4 : ℝ) ≤ m by exact_mod_cast (by omega : 4 ≤ m), Real.log_two_gt_d9]
      have hloglogm_ge : (1 / 4 : ℝ) ≤ Real.log (Real.log (m : ℝ)) := by
        real_log [hlogm_gt, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (4 / 3 : ℝ)⁻¹)]
      rw [div_le_iff₀ (by linarith)]
      linarith [show Real.log (m : ℝ) < 3.5 by
        real_log [show (m : ℝ) ≤ 32 by exact_mod_cast (by omega : m ≤ 32), Real.log_two_lt_d9]]

end Cslib.GameTheory.LoadBalancingGame
