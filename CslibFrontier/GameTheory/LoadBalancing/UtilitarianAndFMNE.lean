/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.LoadBalancing.GeneralBallsIntoBins
public import CslibFrontier.GameTheory.LoadBalancing.PurePoA
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Utilitarian price of anarchy and fully mixed Nash counterexamples

This module formalizes three mixed-equilibrium results for selfish load-balancing games on
identical machines from [RoughgardenTardos2007] (Chapter 17) and [Vocking2007] (Chapter 20):

1. **Utilitarian price of anarchy `2 - 1 / m` for `m` unit jobs on `m` identical machines**
   ([RoughgardenTardos2007], §17.2.3 Example 17.4, pp. 450–452, and Exercise 17.3, p. 459):
   * The pure Nash equilibria of `unitIdenticalGame m` are precisely the bijections `Fin m → Fin m`
     (`isPureNash_unitIdenticalGame_iff_bijective`), all having makespan `1` and utilitarian social
     cost `m` (`socialCost_unitIdenticalGame_ge`, `socialCost_unitIdenticalGame_eq_iff_bijective`).
   * In every mixed Nash equilibrium `p` of `unitIdenticalGame m` (`m ≥ 1`), every player `i`
     incurs expected cost at most `2 - 1 / m` (`expectedCost_le_two_sub_inv_of_isMixedNash`), and
     the expected utilitarian social cost `E_{A ∼ p}[∑ i, cost i A]` is at most
     `(2 - 1 / m) * m = 2 * m - 1` (`expectedSocialCost_le_of_isMixedNash`), attained with exact
     equality by `uniformMixedProfile m` (`expectedCost_uniformMixedProfile`,
     `expectedSocialCost_uniformMixedProfile`).
2. **Mixed vs. pure equilibrium separation on four tasks** ([Vocking2007], §20.1.2, Figure 20.1,
   pp. 520–521): on `finnHorowitzTight 2` (two tasks of weight `2` and two tasks of weight `1` on
   `2` identical machines, `optMakespan = 3`), the uniform totally mixed Nash equilibrium
   `finnHorowitzTightTwoUniform` achieves expected makespan `17 / 4 = 4.25`, strictly exceeding
   every pure Nash equilibrium (whose maximum makespan is `4`).
3. **Refutation of the Fully Mixed Nash Equilibrium Conjecture** ([FischerVocking2005];
   [Vocking2007], §20.4.1, p. 531): on `fischerVockingGame k` (`m = 2 ^ (2 * k)` identical
   machines, `2 ^ k` large tasks of weight `1`, and `(2 ^ (2 * k) - 2 ^ k) * (2 * k)` small tasks
   of weight `1 / (2 * k)`):
   * `fischerVockingFullyMixed k` (`p i j = 1 / m`) is the **unique** totally mixed Nash
     equilibrium (`isTotallyMixedNash_fischerVockingFullyMixed`,
     `eq_fischerVockingFullyMixed_of_isTotallyMixedNash`), with expected makespan bounded by an
     absolute constant `≤ 60` (`expectedMakespan_fischerVockingFullyMixed_le`).
   * `fischerVockingSegregated k` (large tasks uniform on the first `2 ^ k` machines, small tasks
     uniform on the remaining `2 ^ (2 * k) - 2 ^ k` machines) is a mixed Nash equilibrium
     (`isMixedNash_fischerVockingSegregated`) with expected makespan
     `≥ (1 / 40) * (log m / log (log m))` for all `k ≥ 2`
     (`expectedMakespan_fischerVockingSegregated_ge`), exceeding the unique fully mixed Nash
     equilibrium by a factor `Ω(log m / log log m)`
     (`expectedMakespan_fischerVockingSegregated_ge_mul_fullyMixed`,
     `exists_mixedNash_expectedMakespan_gt_mul_fullyMixed`).

## Main definitions

* `Cslib.GameTheory.LoadBalancingGame.finnHorowitzTightTwoUniform`: uniform mixed strategy on the
  §20.1.2 four-task instance `finnHorowitzTight 2`.
* `Cslib.GameTheory.LoadBalancingGame.FischerVockingJob`,
  `Cslib.GameTheory.LoadBalancingGame.fischerVockingGame`,
  `Cslib.GameTheory.LoadBalancingGame.fischerVockingFullyMixed`,
  `Cslib.GameTheory.LoadBalancingGame.fischerVockingSegregated`: the Fischer–Vöcking counterexample
  family to the Fully Mixed Nash Equilibrium Conjecture.

## Main results

* `Cslib.GameTheory.LoadBalancingGame.isPureNash_unitIdenticalGame_iff_bijective`,
  `Cslib.GameTheory.LoadBalancingGame.socialCost_unitIdenticalGame_ge`,
  `Cslib.GameTheory.LoadBalancingGame.expectedCost_le_two_sub_inv_of_isMixedNash`,
  `Cslib.GameTheory.LoadBalancingGame.expectedSocialCost_le_of_isMixedNash`,
  `Cslib.GameTheory.LoadBalancingGame.expectedSocialCost_uniformMixedProfile`
  ([RoughgardenTardos2007], Example 17.4 & Exercise 17.3, pp. 450–452, 459).
* `Cslib.GameTheory.LoadBalancingGame.isTotallyMixedNash_finnHorowitzTightTwoUniform`,
  `Cslib.GameTheory.LoadBalancingGame.expectedMakespan_finnHorowitzTightTwoUniform`,
  `Cslib.GameTheory.LoadBalancingGame.makespan_lt_expectedMakespan_finnHorowitzTightTwoUniform`
  ([Vocking2007], §20.1.2, pp. 520–521).
* `Cslib.GameTheory.LoadBalancingGame.isTotallyMixedNash_fischerVockingFullyMixed`,
  `Cslib.GameTheory.LoadBalancingGame.eq_fischerVockingFullyMixed_of_isTotallyMixedNash`,
  `Cslib.GameTheory.LoadBalancingGame.isMixedNash_fischerVockingSegregated`,
  `Cslib.GameTheory.LoadBalancingGame.expectedMakespan_fischerVockingFullyMixed_le`,
  `Cslib.GameTheory.LoadBalancingGame.expectedMakespan_fischerVockingSegregated_ge`,
  `Cslib.GameTheory.LoadBalancingGame.expectedMakespan_fischerVockingSegregated_ge_mul_fullyMixed`,
  `Cslib.GameTheory.LoadBalancingGame.exists_mixedNash_expectedMakespan_gt_mul_fullyMixed`
  ([FischerVocking2005]; [Vocking2007], §20.4.1, p. 531).

## References

* [FischerVocking2005]
* [RoughgardenTardos2007], §17.2.3 Example 17.4 (pp. 450–452), Exercise 17.3 (p. 459).
* [Vocking2007], §20.1.2 (pp. 520–521), §20.4.1 (p. 531).
-/

public section

namespace Cslib.GameTheory.LoadBalancingGame

open Finset

section UtilitarianBallsAndBins

/-- **Pure Nash equilibria of `m` unit jobs on `m` identical machines** ([RoughgardenTardos2007],
§17.2.3, p. 450): an assignment `A : Fin m → Fin m` is a pure Nash equilibrium if and only if it is
bijective (each job occupies a distinct machine). -/
theorem isPureNash_unitIdenticalGame_iff_bijective {m : ℕ} (A : Fin m → Fin m) :
    (unitIdenticalGame m).toCostGame.IsPureNash A ↔ Function.Bijective A := by
  rw [(unitIdenticalGame m).isPureNash_iff]
  constructor
  · intro hNE
    refine (Fintype.bijective_iff_surjective_and_card A).mpr ⟨fun k => ?_, rfl⟩
    by_contra hnot
    push Not at hnot
    -- If machine `k` is empty, pigeonhole forces some machine to hold at least `2` jobs.
    have hload_k : (unitIdenticalGame m).load A k = 0 := by
      rw [load_unitIdenticalGame_eq_card, filter_eq_empty_iff.mpr fun i _ => hnot i, card_empty,
        Nat.cast_zero]
    have hnot_inj : ¬ Function.Injective A := fun hinj =>
      let ⟨i, hi⟩ := (Fintype.bijective_iff_injective_and_card A).mpr ⟨hinj, rfl⟩ |>.2 k
      hnot i hi
    rw [Function.Injective] at hnot_inj
    push Not at hnot_inj
    obtain ⟨i₁, i₂, hsame, hne⟩ := hnot_inj
    have hsub : ({i₁, i₂} : Finset (Fin m)) ⊆ univ.filter fun i : Fin m => A i = A i₁ := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      exact mem_filter.mpr ⟨mem_univ i, hi.elim (· ▸ rfl) (· ▸ hsame.symm)⟩
    have hload_ge2 : (2 : ℝ) ≤ (unitIdenticalGame m).load A (A i₁) := by
      rw [load_unitIdenticalGame_eq_card]
      have hcard : 2 ≤ #(univ.filter fun i : Fin m => A i = A i₁) :=
        (card_pair hne).symm.trans_le (card_le_card hsub)
      exact_mod_cast hcard
    have hdev := hNE i₁ k (fun h => hnot i₁ h.symm)
    rw [hload_k, unitIdenticalGame_weight, unitIdenticalGame_speed, div_one, zero_add] at hdev
    linarith
  · intro hbij i k _
    have hfilt : (univ.filter fun r : Fin m => A r = A i) = {i} := by
      ext r
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      exact ⟨fun h => hbij.1 h, fun h => h ▸ rfl⟩
    rw [load_unitIdenticalGame_eq_card, hfilt, card_singleton, Nat.cast_one,
      unitIdenticalGame_weight, unitIdenticalGame_speed, div_one]
    linarith [(unitIdenticalGame m).load_nonneg A k]

/-- Utilitarian social cost of `unitIdenticalGame m` equals the sum of squared machine loads, and
is always at least `m` ([RoughgardenTardos2007], §17.2.3, pp. 451–452). -/
theorem socialCost_unitIdenticalGame_ge {m : ℕ} (A : Fin m → Fin m) :
    (m : ℝ) ≤ (unitIdenticalGame m).toCostGame.socialCost A := by
  have h1 (i : Fin m) : (1 : ℝ) ≤ (unitIdenticalGame m).toCostGame.cost i A := by
    change 1 ≤ (unitIdenticalGame m).load A (A i)
    simpa only [unitIdenticalGame_weight, unitIdenticalGame_speed, div_one] using
      (unitIdenticalGame m).weight_div_speed_le_load A i
  calc (m : ℝ) = ∑ _i : Fin m, (1 : ℝ) := by simp
    _ ≤ ∑ i : Fin m, (unitIdenticalGame m).toCostGame.cost i A := sum_le_sum fun i _ => h1 i
    _ = (unitIdenticalGame m).toCostGame.socialCost A := rfl

/-- Utilitarian social cost of `unitIdenticalGame m` attains its minimum `m` if and only if `A` is
bijective (equivalently, a pure Nash equilibrium; [RoughgardenTardos2007], §17.2.3, pp. 451–452).
-/
theorem socialCost_unitIdenticalGame_eq_iff_bijective {m : ℕ} (A : Fin m → Fin m) :
    (unitIdenticalGame m).toCostGame.socialCost A = (m : ℝ) ↔ Function.Bijective A := by
  have h1 (i : Fin m) : (1 : ℝ) ≤ (unitIdenticalGame m).toCostGame.cost i A := by
    change 1 ≤ (unitIdenticalGame m).load A (A i)
    simpa only [unitIdenticalGame_weight, unitIdenticalGame_speed, div_one] using
      (unitIdenticalGame m).weight_div_speed_le_load A i
  constructor
  · intro heq
    have hcost1 : ∀ i : Fin m, (unitIdenticalGame m).toCostGame.cost i A = 1 := by
      have hdiff : ∑ i : Fin m, ((unitIdenticalGame m).toCostGame.cost i A - 1) = 0 := by
        rw [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
        exact sub_eq_zero.mpr heq
      intro i
      have hi0 := (sum_eq_zero_iff_of_nonneg fun r _ => sub_nonneg.mpr (h1 r)).mp hdiff i
        (mem_univ i)
      linarith
    refine (Fintype.bijective_iff_injective_and_card A).mpr ⟨fun i₁ i₂ hsame => ?_, rfl⟩
    by_contra hne
    have hsub : ({i₁, i₂} : Finset (Fin m)) ⊆ univ.filter fun i : Fin m => A i = A i₁ := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      exact mem_filter.mpr ⟨mem_univ i, hi.elim (· ▸ rfl) (· ▸ hsame.symm)⟩
    have hcard : 2 ≤ #(univ.filter fun i : Fin m => A i = A i₁) :=
      (card_pair hne).symm.trans_le (card_le_card hsub)
    have hge2 : (2 : ℝ) ≤ (unitIdenticalGame m).toCostGame.cost i₁ A := by
      change (2 : ℝ) ≤ (unitIdenticalGame m).load A (A i₁)
      rw [load_unitIdenticalGame_eq_card]
      exact_mod_cast hcard
    linarith [hcost1 i₁]
  · intro hbij
    have hcost1 (i : Fin m) : (unitIdenticalGame m).toCostGame.cost i A = 1 := by
      change (unitIdenticalGame m).load A (A i) = 1
      have hfilt : (univ.filter fun r : Fin m => A r = A i) = {i} := by
        ext r
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => hbij.1 h, fun h => h ▸ rfl⟩
      rw [load_unitIdenticalGame_eq_card, hfilt, card_singleton, Nat.cast_one]
    simp [CostGame.socialCost, hcost1]

/-- **Per-player expected cost upper bound** ([RoughgardenTardos2007], §17.2.3 & Exercise 17.3,
pp. 452, 459): in every mixed Nash equilibrium `p` of `unitIdenticalGame m` (`m ≥ 1`), every player
`i` has expected cost at most `2 - 1 / m`. -/
theorem expectedCost_le_two_sub_inv_of_isMixedNash {m : ℕ} [NeZero m] {p : Fin m → Fin m → ℝ}
    (hp : (unitIdenticalGame m).toCostGame.IsMixedNash p) (i : Fin m) :
    (unitIdenticalGame m).toCostGame.expectedCost p i ≤ 2 - 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hp1 : ∀ r : Fin m, ∑ k : Fin m, p r k = 1 := fun r => (hp.1 r).sum_eq_one
  have hsum_load : ∑ k : Fin m, (unitIdenticalGame m).expectedLoad p k = (m : ℝ) := by
    have h := (unitIdenticalGame m).sum_speed_mul_expectedLoad hp1
    simp only [unitIdenticalGame_speed, one_mul, unitIdenticalGame_weight, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact h
  have hsum_le :
      (m : ℝ) * (unitIdenticalGame m).toCostGame.expectedCost p i ≤ 2 * (m : ℝ) - 1 := by
    calc (m : ℝ) * (unitIdenticalGame m).toCostGame.expectedCost p i
        = ∑ _k : Fin m, (unitIdenticalGame m).toCostGame.expectedCost p i := by
            rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ ∑ k : Fin m, (unitIdenticalGame m).toCostGame.deviationCost p i k :=
            sum_le_sum fun k _ => hp.2 i k
      _ = ∑ k : Fin m, ((unitIdenticalGame m).expectedLoad p k + (1 - p i k)) := by
            refine sum_congr rfl fun k _ => ?_
            rw [(unitIdenticalGame m).deviationCost_toCostGame hp1 i k]
            simp only [unitIdenticalGame_weight, unitIdenticalGame_speed, div_one, mul_one]
      _ = (∑ k : Fin m, (unitIdenticalGame m).expectedLoad p k) +
            ((m : ℝ) - ∑ k : Fin m, p i k) := by
            rw [sum_add_distrib, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one]
      _ = 2 * (m : ℝ) - 1 := by rw [hsum_load, hp1 i]; ring
  rw [show (2 : ℝ) - 1 / (m : ℝ) = (2 * (m : ℝ) - 1) / (m : ℝ) by field_simp [hm_pos.ne']]
  exact (le_div_iff₀ hm_pos).mpr (by linarith)

/-- Exact per-player expected cost `2 - 1 / m` in the uniform mixed Nash equilibrium of
`unitIdenticalGame m` ([RoughgardenTardos2007], Example 17.4, p. 451). -/
theorem expectedCost_uniformMixedProfile (m : ℕ) [NeZero m] (i : Fin m) :
    (unitIdenticalGame m).toCostGame.expectedCost (uniformMixedProfile m) i = 2 - 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hNE := isTotallyMixedNash_uniformMixedProfile m
  have hp1 : ∀ r : Fin m, ∑ k : Fin m, uniformMixedProfile m r k = 1 :=
    fun r => (hNE.1.1 r).sum_eq_one
  have hdev := hNE.1.deviationCost_eq_of_pos i (hNE.2 i 0)
  rw [← hdev, (unitIdenticalGame m).deviationCost_toCostGame hp1 i 0]
  simp only [expectedLoad, uniformMixedProfile_apply, unitIdenticalGame_weight,
    unitIdenticalGame_speed, div_one, mul_one, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hm_pos.ne']
  ring

/-- Linearity of expectation for utilitarian social cost under any product distribution. -/
private theorem sum_productWeight_mul_socialCost {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype M] [DecidableEq M] (G : LoadBalancingGame ι M) (p : ι → M → ℝ) :
    ∑ A : ι → M, productWeight p A * G.toCostGame.socialCost A =
      ∑ i : ι, G.toCostGame.expectedCost p i := by
  simp only [CostGame.socialCost, mul_sum, CostGame.expectedCost_def]
  exact sum_comm

/-- **Utilitarian mixed price of anarchy upper bound `2 - 1 / m`** ([RoughgardenTardos2007],
Exercise 17.3, p. 459): in `unitIdenticalGame m` (`m ≥ 1`), every mixed Nash equilibrium `p` has
expected utilitarian social cost at most `(2 - 1 / m)` times the utilitarian social cost of every
pure assignment `A` (and at most `2 * m - 1`). -/
theorem expectedSocialCost_le_of_isMixedNash {m : ℕ} [NeZero m] {p : Fin m → Fin m → ℝ}
    (hp : (unitIdenticalGame m).toCostGame.IsMixedNash p) (A : Fin m → Fin m) :
    ∑ B : Fin m → Fin m, productWeight p B * (unitIdenticalGame m).toCostGame.socialCost B ≤
      (2 - 1 / (m : ℝ)) * (unitIdenticalGame m).toCostGame.socialCost A := by
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr (NeZero.pos m)
  have hratio_nn : 0 ≤ (2 : ℝ) - 1 / (m : ℝ) := by
    have : 1 / (m : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hm_ge1
    linarith
  rw [sum_productWeight_mul_socialCost]
  calc ∑ i : Fin m, (unitIdenticalGame m).toCostGame.expectedCost p i
      ≤ ∑ _i : Fin m, (2 - 1 / (m : ℝ)) :=
          sum_le_sum fun i _ => expectedCost_le_two_sub_inv_of_isMixedNash hp i
    _ = (2 - 1 / (m : ℝ)) * (m : ℝ) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
    _ ≤ (2 - 1 / (m : ℝ)) * (unitIdenticalGame m).toCostGame.socialCost A :=
          mul_le_mul_of_nonneg_left (socialCost_unitIdenticalGame_ge A) hratio_nn

/-- **Utilitarian mixed price of anarchy exact tightness `2 - 1 / m`** ([RoughgardenTardos2007],
§17.2.3 & Exercise 17.3, pp. 452, 459): the uniform mixed Nash equilibrium on `unitIdenticalGame m`
(`m ≥ 1`) achieves expected utilitarian social cost exactly `(2 - 1 / m) * m = 2 * m - 1`. -/
theorem expectedSocialCost_uniformMixedProfile (m : ℕ) [NeZero m] :
    ∑ B : Fin m → Fin m,
        productWeight (uniformMixedProfile m) B * (unitIdenticalGame m).toCostGame.socialCost B =
      (2 - 1 / (m : ℝ)) * (m : ℝ) := by
  rw [sum_productWeight_mul_socialCost]
  simp_rw [expectedCost_uniformMixedProfile]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

end UtilitarianBallsAndBins

section FourTaskMixedSeparation

/-- The uniform mixed strategy profile `(1 / 2, 1 / 2)` on the §20.1.2 four-task instance
`finnHorowitzTight 2` (two jobs of weight `2` and two jobs of weight `1` on `2` identical machines;
[Vocking2007], §20.1.2, pp. 520–521). -/
@[expose] noncomputable def finnHorowitzTightTwoUniform : Bool × Fin 2 → Fin 2 → ℝ :=
  fun _ _ => 1 / 2

/-- The uniform profile `(1 / 2, 1 / 2)` is a totally mixed Nash equilibrium of
`finnHorowitzTight 2` ([Vocking2007], §20.1.2, p. 521). -/
theorem isTotallyMixedNash_finnHorowitzTightTwoUniform :
    (finnHorowitzTight 2).toCostGame.IsTotallyMixedNash finnHorowitzTightTwoUniform := by
  rw [CostGame.isTotallyMixedNash_iff]
  have hp1 : ∀ k : Bool × Fin 2, ∑ j : Fin 2, finnHorowitzTightTwoUniform k j = 1 := fun _ => by
    simp [finnHorowitzTightTwoUniform]
  refine ⟨fun _ _ => by norm_num [finnHorowitzTightTwoUniform], hp1, fun i a b => ?_⟩
  rw [(finnHorowitzTight 2).deviationCost_toCostGame hp1 i a,
    (finnHorowitzTight 2).deviationCost_toCostGame hp1 i b]
  simp [expectedLoad, finnHorowitzTight, identical, finnHorowitzTightTwoUniform]

/-- Exact expected makespan `17 / 4 = 4.25` of the uniform mixed Nash equilibrium on
`finnHorowitzTight 2` ([Vocking2007], §20.1.2, p. 521). -/
theorem expectedMakespan_finnHorowitzTightTwoUniform :
    (finnHorowitzTight 2).expectedMakespan finnHorowitzTightTwoUniform = 17 / 4 := by
  rw [expectedMakespan]
  have hprod (A : Bool × Fin 2 → Fin 2) : productWeight finnHorowitzTightTwoUniform A = 1 / 16 := by
    rw [productWeight_def]
    simp only [finnHorowitzTightTwoUniform, prod_const, card_univ, Fintype.card_prod,
      Fintype.card_bool, Fintype.card_fin]
    norm_num
  simp_rw [hprod, ← mul_sum]
  let e : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Bool × Fin 2 → Fin 2) :=
    { toFun := fun ⟨a, b, c, d⟩ p =>
        match p.1, p.2 with
        | false, ⟨0, _⟩ => a
        | true, ⟨0, _⟩ => b
        | false, ⟨1, _⟩ => c
        | true, ⟨1, _⟩ => d
      invFun := fun A => (A (false, 0), A (true, 0), A (false, 1), A (true, 1))
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun A => by
        funext ⟨b, j⟩
        cases b <;> fin_cases j <;> rfl }
  rw [← e.sum_comp]
  have hms : ∀ x : Fin 2 × Fin 2 × Fin 2 × Fin 2,
      (finnHorowitzTight 2).makespan (e x) =
        max
          ((if x.1 = 0 then (2 : ℝ) else 0) + (if x.2.1 = 0 then 2 else 0) +
            (if x.2.2.1 = 0 then 1 else 0) + (if x.2.2.2 = 0 then 1 else 0))
          ((if x.1 = 1 then (2 : ℝ) else 0) + (if x.2.1 = 1 then 2 else 0) +
            (if x.2.2.1 = 1 then 1 else 0) + (if x.2.2.2 = 1 then 1 else 0)) := by
    rintro ⟨a, b, c, d⟩
    have hload (j : Fin 2) : (finnHorowitzTight 2).load (e (a, b, c, d)) j =
        (if a = j then (2 : ℝ) else 0) + (if b = j then 2 else 0) +
          (if c = j then 1 else 0) + (if d = j then 1 else 0) := by
      rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Fin.sum_univ_two, finnHorowitzTight, identical, div_one, e,
        Equiv.coe_fn_mk, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, Bool.false_eq_true,
        Nat.cast_ofNat, Nat.reduceSub, Nat.cast_one]
      ring
    refine le_antisymm (((finnHorowitzTight 2).makespan_le_iff _).mpr fun j => ?_)
      (max_le (hload 0 ▸ (finnHorowitzTight 2).load_le_makespan _ 0)
        (hload 1 ▸ (finnHorowitzTight 2).load_le_makespan _ 1))
    fin_cases j
    · exact (hload 0).le.trans (le_max_left _ _)
    · exact (hload 1).le.trans (le_max_right _ _)
  simp_rw [hms, Fintype.sum_prod_type, Fin.sum_univ_two]
  norm_num

/-- **Mixed equilibria can be strictly worse than every pure equilibrium of the same game**
([Vocking2007], §20.1.2, pp. 520–521): every pure Nash equilibrium `A` of `finnHorowitzTight 2`
has makespan at most `4`, strictly below the `17 / 4 = 4.25` expected makespan of
`finnHorowitzTightTwoUniform`. -/
theorem makespan_lt_expectedMakespan_finnHorowitzTightTwoUniform {A : Bool × Fin 2 → Fin 2}
    (hA : (finnHorowitzTight 2).toCostGame.IsPureNash A) :
    (finnHorowitzTight 2).makespan A <
      (finnHorowitzTight 2).expectedMakespan finnHorowitzTightTwoUniform := by
  have hId : (finnHorowitzTight 2).IsIdentical := fun _ => rfl
  have hle := hId.makespan_le_four_thirds_of_isPureNash hA
  rw [optMakespan_finnHorowitzTight 2] at hle
  rw [expectedMakespan_finnHorowitzTightTwoUniform]
  norm_num at hle ⊢
  linarith

end FourTaskMixedSeparation

section FischerVockingCounterexample

/-- Job index type for the Fischer–Vöcking counterexample to the Fully Mixed Nash Equilibrium
Conjecture ([FischerVocking2005]; [Vocking2007], §20.4.1, p. 531): `2 ^ k` large tasks of weight
`1` (`Sum.inl`) and `(2 ^ (2 * k) - 2 ^ k) * (2 * k)` small tasks of weight `1 / (2 * k)`
(`Sum.inr`). -/
abbrev FischerVockingJob (k : ℕ) : Type :=
  Fin (2 ^ k) ⊕ Fin ((2 ^ (2 * k) - 2 ^ k) * (2 * k))

/-- **Fischer–Vöcking counterexample game** ([FischerVocking2005]; [Vocking2007], §20.4.1, p. 531):
`m = 2 ^ (2 * k)` identical machines, `√m = 2 ^ k` large tasks of weight `1`, and
`(m - √m) * (2 * k)` small tasks of weight `1 / (2 * k)`. -/
@[expose] noncomputable def fischerVockingGame (k : ℕ) :
    LoadBalancingGame (FischerVockingJob k) (Fin (2 ^ (2 * k))) :=
  LoadBalancingGame.identical
    (fun i => match i with
      | Sum.inl _ => 1
      | Sum.inr _ => 1 / ((2 * k : ℕ) : ℝ))
    (fun i => by cases i <;> positivity)

theorem isIdentical_fischerVockingGame (k : ℕ) : (fischerVockingGame k).IsIdentical :=
  fun _ => rfl

/-- The uniform totally mixed strategy profile `p i j = 1 / 2 ^ (2 * k)` on `fischerVockingGame k`.
-/
@[expose] noncomputable def fischerVockingFullyMixed (k : ℕ) :
    FischerVockingJob k → Fin (2 ^ (2 * k)) → ℝ :=
  fun _ _ => 1 / ((2 ^ (2 * k) : ℕ) : ℝ)

/-- The segregated mixed strategy profile on `fischerVockingGame k` ([FischerVocking2005];
[Vocking2007], §20.4.1, p. 531): large tasks mix uniformly over group `A` (the first `2 ^ k`
machines) and small tasks mix uniformly over group `B` (the remaining `2 ^ (2 * k) - 2 ^ k`
machines). -/
@[expose] noncomputable def fischerVockingSegregated (k : ℕ) :
    FischerVockingJob k → Fin (2 ^ (2 * k)) → ℝ
  | Sum.inl _, j => if j.val < 2 ^ k then 1 / ((2 ^ k : ℕ) : ℝ) else 0
  | Sum.inr _, j => if 2 ^ k ≤ j.val then 1 / ((2 ^ (2 * k) - 2 ^ k : ℕ) : ℝ) else 0

private theorem two_pow_lt_two_pow_two_mul {k : ℕ} (hk : 1 ≤ k) :
    2 ^ k < 2 ^ (2 * k) :=
  Nat.pow_lt_pow_right (by omega) (by omega)

private theorem card_groupA (k : ℕ) :
    #(univ.filter fun j : Fin (2 ^ (2 * k)) => j.val < 2 ^ k) = 2 ^ k := by
  have hle : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  let emb : Fin (2 ^ k) → Fin (2 ^ (2 * k)) := fun r => ⟨r.val, lt_of_lt_of_le r.isLt hle⟩
  have hfilt : (univ.filter fun j : Fin (2 ^ (2 * k)) => j.val < 2 ^ k) = univ.image emb := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_image, emb]
    exact ⟨fun hj => ⟨⟨j.val, hj⟩, Fin.ext rfl⟩, fun ⟨r, hr⟩ => hr ▸ r.isLt⟩
  have hinj : Function.Injective emb :=
    fun _ _ h => Fin.ext (congrArg (Fin.val : Fin (2 ^ (2 * k)) → ℕ) h)
  rw [hfilt, card_image_of_injective univ hinj, card_univ, Fintype.card_fin]

private theorem card_groupB (k : ℕ) :
    #(univ.filter fun j : Fin (2 ^ (2 * k)) => 2 ^ k ≤ j.val) = 2 ^ (2 * k) - 2 ^ k := by
  have hle : 2 ^ k ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hcompl : (univ.filter fun j : Fin (2 ^ (2 * k)) => 2 ^ k ≤ j.val) =
      univ \ (univ.filter fun j : Fin (2 ^ (2 * k)) => j.val < 2 ^ k) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_sdiff, not_lt]
  rw [hcompl, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_groupA]

/-- For every `k : ℕ`, `fischerVockingFullyMixed k` is a totally mixed Nash equilibrium of
`fischerVockingGame k` ([Vocking2007], §20.4.1, p. 531). -/
theorem isTotallyMixedNash_fischerVockingFullyMixed (k : ℕ) :
    (fischerVockingGame k).toCostGame.IsTotallyMixedNash (fischerVockingFullyMixed k) := by
  have hm_pos : (0 : ℝ) < ((2 ^ (2 * k) : ℕ) : ℝ) := by positivity
  rw [CostGame.isTotallyMixedNash_iff]
  have hp1 : ∀ i : FischerVockingJob k,
      ∑ j : Fin (2 ^ (2 * k)), fischerVockingFullyMixed k i j = 1 := fun _ => by
    simp only [fischerVockingFullyMixed, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  refine ⟨fun _ _ => by simp only [fischerVockingFullyMixed]; positivity, hp1, fun i a b => ?_⟩
  rw [(fischerVockingGame k).deviationCost_toCostGame hp1 i a,
    (fischerVockingGame k).deviationCost_toCostGame hp1 i b]
  simp [expectedLoad, fischerVockingGame, identical, fischerVockingFullyMixed]

/-- Uniqueness of the totally mixed Nash equilibrium on `fischerVockingGame k` for `k ≥ 1`
(via `eq_of_isTotallyMixedNash`, [MavronicolasSpirakis2001]; [Vocking2007], §20.4.1 & Ex. 20.5). -/
theorem eq_fischerVockingFullyMixed_of_isTotallyMixedNash {k : ℕ} (hk : 1 ≤ k)
    {p : FischerVockingJob k → Fin (2 ^ (2 * k)) → ℝ}
    (hp : (fischerVockingGame k).toCostGame.IsTotallyMixedNash p) :
    p = fischerVockingFullyMixed k := by
  have hw : ∀ i : FischerVockingJob k, 0 < (fischerVockingGame k).weight i := fun i => by
    cases i with
    | inl _ => simp [fischerVockingGame, identical]
    | inr _ =>
      have hk_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
      simp only [fischerVockingGame, identical]
      positivity
  have hcard : Fintype.card (FischerVockingJob k) ≠ 1 := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h2 : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    omega
  exact (fischerVockingGame k).eq_of_isTotallyMixedNash hw hcard hp
    (isTotallyMixedNash_fischerVockingFullyMixed k)

/-- For every `k ≥ 1`, `fischerVockingSegregated k` is a mixed Nash equilibrium of
`fischerVockingGame k` ([FischerVocking2005]; [Vocking2007], §20.4.1, p. 531). -/
theorem isMixedNash_fischerVockingSegregated {k : ℕ} (hk : 1 ≤ k) :
    (fischerVockingGame k).toCostGame.IsMixedNash (fischerVockingSegregated k) := by
  have hr_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hsub_pos_nat : 0 < 2 ^ (2 * k) - 2 ^ k := Nat.sub_pos_of_lt (two_pow_lt_two_pow_two_mul hk)
  have hsub_pos : (0 : ℝ) < ((2 ^ (2 * k) - 2 ^ k : ℕ) : ℝ) := Nat.cast_pos.mpr hsub_pos_nat
  have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
  rw [(fischerVockingGame k).isMixedNash_iff]
  have hE : ∀ j : Fin (2 ^ (2 * k)),
      (fischerVockingGame k).expectedLoad (fischerVockingSegregated k) j = 1 := fun j => by
    rw [expectedLoad, Fintype.sum_sum_type]
    by_cases hj : j.val < 2 ^ k
    · have hnot : ¬ 2 ^ k ≤ j.val := not_le.mpr hj
      simp only [fischerVockingSegregated, hj, hnot, ↓reduceIte, zero_mul, sum_const_zero, add_zero,
        fischerVockingGame, identical, div_one, mul_one, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp [hr_pos.ne']
    · have hge : 2 ^ k ≤ j.val := not_lt.mp hj
      simp only [fischerVockingSegregated, hj, hge, ↓reduceIte, zero_mul, sum_const_zero, zero_add,
        fischerVockingGame, identical, div_one, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      field_simp [hsub_pos.ne', h2k_pos.ne']
  refine ⟨fun i => ?_, fun i j hpos j' => ?_⟩
  · rw [isMixedStrategy_iff]
    cases i with
    | inl _ =>
      refine ⟨fun j => by simp only [fischerVockingSegregated]; split_ifs <;> positivity, ?_⟩
      simp only [fischerVockingSegregated, ← sum_filter, sum_const, card_groupA, nsmul_eq_mul]
      field_simp [hr_pos.ne']
    | inr _ =>
      refine ⟨fun j => by simp only [fischerVockingSegregated]; split_ifs <;> positivity, ?_⟩
      simp only [fischerVockingSegregated, ← sum_filter, sum_const, card_groupB, nsmul_eq_mul]
      field_simp [hsub_pos.ne']
  · rw [hE j, hE j']
    cases i with
    | inl _ =>
      have hj : j.val < 2 ^ k := by
        by_contra h
        simp [fischerVockingSegregated, h] at hpos
      simp only [fischerVockingSegregated, hj, ↓reduceIte, fischerVockingGame, identical, div_one,
        mul_one]
      split_ifs <;> linarith [one_div_nonneg.mpr hr_pos.le]
    | inr _ =>
      have hj : 2 ^ k ≤ j.val := by
        by_contra h
        simp [fischerVockingSegregated, h] at hpos
      simp only [fischerVockingSegregated, hj, ↓reduceIte, fischerVockingGame, identical, div_one]
      split_ifs
      · exact le_rfl
      · nlinarith [one_div_nonneg.mpr hsub_pos.le, one_div_nonneg.mpr h2k_pos.le]

/-- **Constant upper bound on the unique fully mixed Nash equilibrium of `fischerVockingGame k`**
([FischerVocking2005]; [Vocking2007], §20.4.1, p. 531): for every `k ≥ 1`,
`(fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k) ≤ 60`. -/
theorem expectedMakespan_fischerVockingFullyMixed_le {k : ℕ} (hk : 1 ≤ k) :
    (fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k) ≤ 60 := by
  set m : ℕ := 2 ^ (2 * k)
  set n₁ : ℕ := 2 ^ k
  set n₂ : ℕ := (m - n₁) * (2 * k)
  have hm_ge4 : 4 ≤ m := by
    calc 4 = 2 ^ (2 * 1) := by norm_num
      _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
  have hm_ge2 : 2 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  have hn₁_ge1 : 1 ≤ n₁ := Nat.one_le_two_pow
  have hsub_ge : m / 2 ≤ m - n₁ := by
    have hmul : 2 * n₁ ≤ m := by
      calc 2 * n₁ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
        _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hsub_pos : 1 ≤ m - n₁ := by omega
  have hn₂_ge1 : 1 ≤ n₂ := Nat.mul_pos hsub_pos (by omega)
  -- Step 1: Split `expectedMakespan` into large-task and small-task balls-into-bins expectations.
  have hsplit_exp :
      (fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k) ≤
        expectedMaxOccupancy n₁ m + (1 / ((2 * k : ℕ) : ℝ)) * expectedMaxOccupancy n₂ m := by
    rw [expectedMakespan]
    let e := Equiv.sumArrowEquivProdArrow (Fin n₁) (Fin n₂) (Fin m)
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hprod_eq (A₁ : Fin n₁ → Fin m) (A₂ : Fin n₂ → Fin m) :
        productWeight (fischerVockingFullyMixed k) (e.symm (A₁, A₂)) =
          productWeight (uniformBallsProfile n₁ m) A₁ *
            productWeight (uniformBallsProfile n₂ m) A₂ := by
      rw [productWeight_def, productWeight_def, productWeight_def, Fintype.prod_sum_type]
      simp only [fischerVockingFullyMixed, uniformBallsProfile_apply, prod_const, card_univ,
        Fintype.card_fin, m, n₁, n₂]
    have hms_le (A₁ : Fin n₁ → Fin m) (A₂ : Fin n₂ → Fin m) :
        (fischerVockingGame k).makespan (e.symm (A₁, A₂)) ≤
          (unitBallsGame n₁ m).makespan A₁ +
            (1 / ((2 * k : ℕ) : ℝ)) * (unitBallsGame n₂ m).makespan A₂ := by
      refine ((fischerVockingGame k).makespan_le_iff _).mpr fun j => ?_
      rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fintype.sum_sum_type]
      simp only [fischerVockingGame, identical, div_one]
      have h1 : (∑ i : Fin n₁, if e.symm (A₁, A₂) (Sum.inl i) = j then (1 : ℝ) else 0) =
          (unitBallsGame n₁ m).load A₁ j := by
        rw [LoadBalancingGame.load_eq_sum_div, sum_filter]
        simp only [unitBallsGame_weight, unitBallsGame_speed, div_one]
        exact sum_congr rfl fun i _ => if_congr (by simp [e]) rfl rfl
      have h2 : (∑ i : Fin n₂, if e.symm (A₁, A₂) (Sum.inr i) = j then
            (1 / ((2 * k : ℕ) : ℝ)) else 0) =
          (1 / ((2 * k : ℕ) : ℝ)) * (unitBallsGame n₂ m).load A₂ j := by
        rw [LoadBalancingGame.load_eq_sum_div, sum_filter]
        simp only [unitBallsGame_weight, unitBallsGame_speed, div_one, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        by_cases hAi : A₂ i = j
        · simp [e, hAi]
        · simp [e, hAi]
      rw [h1, h2]
      have h2k_nn : (0 : ℝ) ≤ 1 / ((2 * k : ℕ) : ℝ) := by positivity
      linarith [(unitBallsGame n₁ m).load_le_makespan A₁ j,
        mul_le_mul_of_nonneg_left ((unitBallsGame n₂ m).load_le_makespan A₂ j) h2k_nn]
    have hp1₁ : ∑ A₁ : Fin n₁ → Fin m, productWeight (uniformBallsProfile n₁ m) A₁ = 1 :=
      sum_productWeight fun i => (isMixedStrategy_uniformBallsProfile n₁ m i).sum_eq_one
    have hp1₂ : ∑ A₂ : Fin n₂ → Fin m, productWeight (uniformBallsProfile n₂ m) A₂ = 1 :=
      sum_productWeight fun i => (isMixedStrategy_uniformBallsProfile n₂ m i).sum_eq_one
    calc ∑ A₁ : Fin n₁ → Fin m, ∑ A₂ : Fin n₂ → Fin m,
            productWeight (fischerVockingFullyMixed k) (e.symm (A₁, A₂)) *
              (fischerVockingGame k).makespan (e.symm (A₁, A₂))
        ≤ ∑ A₁ : Fin n₁ → Fin m, ∑ A₂ : Fin n₂ → Fin m,
            (productWeight (uniformBallsProfile n₁ m) A₁ *
              productWeight (uniformBallsProfile n₂ m) A₂) *
              ((unitBallsGame n₁ m).makespan A₁ +
                (1 / ((2 * k : ℕ) : ℝ)) * (unitBallsGame n₂ m).makespan A₂) := by
          refine sum_le_sum fun A₁ _ => sum_le_sum fun A₂ _ => ?_
          rw [hprod_eq A₁ A₂]
          refine mul_le_mul_of_nonneg_left (hms_le A₁ A₂) ?_
          rw [productWeight_uniformBallsProfile, productWeight_uniformBallsProfile]
          positivity
      _ = (∑ A₁ : Fin n₁ → Fin m, productWeight (uniformBallsProfile n₁ m) A₁ *
              (unitBallsGame n₁ m).makespan A₁) *
            (∑ A₂ : Fin n₂ → Fin m, productWeight (uniformBallsProfile n₂ m) A₂) +
          (1 / ((2 * k : ℕ) : ℝ)) *
            ((∑ A₁ : Fin n₁ → Fin m, productWeight (uniformBallsProfile n₁ m) A₁) *
              (∑ A₂ : Fin n₂ → Fin m, productWeight (uniformBallsProfile n₂ m) A₂ *
                (unitBallsGame n₂ m).makespan A₂)) := by
          simp_rw [mul_add, sum_add_distrib]
          congr 1
          · rw [sum_mul]
            refine sum_congr rfl fun A₁ _ => ?_
            rw [mul_sum]
            exact sum_congr rfl fun A₂ _ => by ring
          · rw [sum_mul, mul_sum]
            refine sum_congr rfl fun A₁ _ => ?_
            rw [mul_sum, mul_sum]
            exact sum_congr rfl fun A₂ _ => by ring
      _ = expectedMaxOccupancy n₁ m + (1 / ((2 * k : ℕ) : ℝ)) * expectedMaxOccupancy n₂ m := by
          rw [hp1₁, hp1₂, mul_one, one_mul, expectedMaxOccupancy_def, expectedMaxOccupancy_def,
            expectedMakespan, expectedMakespan]
  -- Step 2: Bound `expectedMaxOccupancy n₁ m ≤ 24` via Proposition 20.11.
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hn₁_pos : (0 : ℝ) < (n₁ : ℝ) := by positivity
  have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := by positivity
  have hlogm_eq : Real.log (m : ℝ) = 2 * (k : ℝ) * Real.log 2 := by
    simp only [m, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    rw [hlogm_eq]
    nlinarith [Real.log_two_gt_d9]
  have hterm1 : expectedMaxOccupancy n₁ m ≤ 24 := by
    have h1 := expectedMaxOccupancy_le hn₁_ge1 hm_ge2
    have hm_sq : (m : ℝ) = (n₁ : ℝ) * (n₁ : ℝ) := by
      exact_mod_cast (show m = n₁ * n₁ by simp only [m, n₁, two_mul, pow_add])
    have hdiv1 : (m : ℝ) / (n₁ : ℝ) = (n₁ : ℝ) := by
      rw [hm_sq, mul_div_cancel_right₀ _ hn₁_pos.ne']
    have hlog_ge : Real.log (m : ℝ) / 2 ≤ Real.log (1 + (m : ℝ) / (n₁ : ℝ) * Real.log (m : ℝ)) := by
      have hlogn1 : Real.log (n₁ : ℝ) = Real.log (m : ℝ) / 2 := by
        rw [hm_sq, Real.log_mul hn₁_pos.ne' hn₁_pos.ne']
        ring
      rw [← hlogn1, hdiv1]
      exact Real.log_le_log hn₁_pos (by nlinarith)
    have hratio : Real.log (m : ℝ) / Real.log (1 + (m : ℝ) / (n₁ : ℝ) * Real.log (m : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]
      linarith
    linarith
  -- Step 3: Bound `(1 / (2 * k)) * expectedMaxOccupancy n₂ m ≤ 36` via Proposition 20.11.
  have hterm2 : (1 / ((2 * k : ℕ) : ℝ)) * expectedMaxOccupancy n₂ m ≤ 36 := by
    have h2 := expectedMaxOccupancy_le hn₂_ge1 hm_ge2
    set x₂ : ℝ := (m : ℝ) / (n₂ : ℝ) * Real.log (m : ℝ)
    have hx₂_pos : 0 < x₂ := by positivity
    -- `m - n₁ ≥ m / 2` gives `n₂ ≥ m * k`, so `x₂ = (m / n₂) * (2 * k * log 2) ≤ 2`.
    have hn₂_ge_mk : (m : ℝ) * (k : ℝ) ≤ (n₂ : ℝ) := by
      have hnat : m * k ≤ n₂ := by
        have h2n1 : 2 * n₁ ≤ m := by
          calc 2 * n₁ = 2 ^ (k + 1) := by rw [pow_succ, mul_comm]
            _ ≤ 2 ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
        have : m ≤ 2 * (m - n₁) := by omega
        calc m * k ≤ 2 * (m - n₁) * k := Nat.mul_le_mul_right k this
          _ = (m - n₁) * (2 * k) := by ring
      exact_mod_cast hnat
    have hn₂_le : (n₂ : ℝ) ≤ (m : ℝ) * (2 * (k : ℝ)) := by
      have hnat : n₂ ≤ m * (2 * k) := Nat.mul_le_mul_right (2 * k) (Nat.sub_le m n₁)
      exact_mod_cast hnat
    have hx₂_le2 : x₂ ≤ 2 := by
      simp only [x₂, hlogm_eq]
      rw [div_mul_eq_mul_div, div_le_iff₀ hn₂_pos]
      have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      nlinarith
    -- For `0 < x₂ ≤ 2`, `log (1 + x₂) ≥ x₂ / (1 + x₂) ≥ x₂ / 3`.
    have hlogx₂_ge : x₂ / 3 ≤ Real.log (1 + x₂) := by
      have hinv : Real.log ((1 + x₂)⁻¹) ≤ (1 + x₂)⁻¹ - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      rw [Real.log_inv] at hinv
      have h1 : x₂ / (1 + x₂) ≤ Real.log (1 + x₂) := by
        have heq : 1 - (1 + x₂)⁻¹ = x₂ / (1 + x₂) := by
          field_simp [(by linarith : 1 + x₂ ≠ 0)]; ring
        linarith
      have h2 : x₂ / 3 ≤ x₂ / (1 + x₂) :=
        div_le_div_of_nonneg_left hx₂_pos.le (by linarith) (by linarith)
      exact h2.trans h1
    have hL₂_le : Real.log (m : ℝ) / Real.log (1 + x₂) ≤ 6 * (k : ℝ) := by
      have h1 : Real.log (m : ℝ) / Real.log (1 + x₂) ≤ Real.log (m : ℝ) / (x₂ / 3) :=
        div_le_div_of_nonneg_left (by linarith) (by positivity) hlogx₂_ge
      have h2 : Real.log (m : ℝ) / (x₂ / 3) = 3 * ((n₂ : ℝ) / (m : ℝ)) := by
        simp only [x₂]
        field_simp [hm_pos.ne', hn₂_pos.ne', (by linarith : Real.log (m : ℝ) ≠ 0)]
      have h3 : (n₂ : ℝ) / (m : ℝ) ≤ 2 * (k : ℝ) := (div_le_iff₀ hm_pos).mpr (by linarith)
      linarith
    have hocc_le : expectedMaxOccupancy n₂ m ≤ 72 * (k : ℝ) := by linarith
    have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
    calc (1 / ((2 * k : ℕ) : ℝ)) * expectedMaxOccupancy n₂ m
        ≤ (1 / ((2 * k : ℕ) : ℝ)) * (72 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left hocc_le (by positivity)
      _ = 36 := by push_cast; field_simp [hk_pos.ne']; ring
  linarith

/-- Lower bound `1 ≤ expectedMakespan` on `fischerVockingGame k` (every assignment places large job
`0` of weight `1` on some machine). -/
theorem one_le_expectedMakespan_fischerVockingFullyMixed (k : ℕ) :
    1 ≤ (fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k) := by
  have hm_pos : (0 : ℝ) < ((2 ^ (2 * k) : ℕ) : ℝ) := by positivity
  have hp1 : ∀ i : FischerVockingJob k,
      ∑ j : Fin (2 ^ (2 * k)), fischerVockingFullyMixed k i j = 1 := fun _ => by
    simp only [fischerVockingFullyMixed, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_pos.ne']
  have hms1 : ∀ A : FischerVockingJob k → Fin (2 ^ (2 * k)),
      1 ≤ (fischerVockingGame k).makespan A := fun A => by
    have h := (fischerVockingGame k).weight_div_speed_le_makespan A (Sum.inl ⟨0, Nat.two_pow_pos k⟩)
    simpa only [fischerVockingGame, identical, div_one] using h
  calc (1 : ℝ) = ∑ A : FischerVockingJob k → Fin (2 ^ (2 * k)),
          productWeight (fischerVockingFullyMixed k) A * 1 := by
        simp [sum_productWeight hp1]
    _ ≤ (fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k) := by
        refine sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (hms1 A) ?_
        rw [productWeight_def]
        exact prod_nonneg fun _ _ => by simp only [fischerVockingFullyMixed]; positivity

/-- **`Ω(log m / log log m)` lower bound on the segregated mixed Nash equilibrium of
`fischerVockingGame k`** ([FischerVocking2005]; [Vocking2007], §20.4.1, p. 531): for every `k ≥ 2`,
`(1 / 40) * (log (2 ^ (2 * k)) / log (log (2 ^ (2 * k))))` is at most
`(fischerVockingGame k).expectedMakespan (fischerVockingSegregated k)`. -/
theorem expectedMakespan_fischerVockingSegregated_ge {k : ℕ} (hk : 2 ≤ k) :
    (1 / 40 : ℝ) *
        (Real.log ((2 ^ (2 * k) : ℕ) : ℝ) / Real.log (Real.log ((2 ^ (2 * k) : ℕ) : ℝ))) ≤
      (fischerVockingGame k).expectedMakespan (fischerVockingSegregated k) := by
  set m : ℕ := 2 ^ (2 * k)
  set r : ℕ := 2 ^ k
  set n₂ : ℕ := (m - r) * (2 * k)
  have hr_ge4 : 4 ≤ r := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
  have hr_le_m : r ≤ m := Nat.pow_le_pow_right (by omega) (by omega)
  have : NeZero r := ⟨by omega⟩
  -- Step 1: Compare `fischerVockingSegregated k` with `r` unit balls in `r` bins.
  have hge_bib : (unitIdenticalGame r).expectedMakespan (uniformMixedProfile r) ≤
      (fischerVockingGame k).expectedMakespan (fischerVockingSegregated k) := by
    rw [expectedMakespan, expectedMakespan]
    let e := Equiv.sumArrowEquivProdArrow (Fin r) (Fin n₂) (Fin m)
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    let embed : (Fin r → Fin r) → (Fin r → Fin m) :=
      fun f i => ⟨(f i).val, lt_of_lt_of_le (f i).isLt hr_le_m⟩
    have hembed_inj : Function.Injective embed := fun f₁ f₂ h =>
      funext fun i => Fin.ext (by simpa only [embed] using congrArg Fin.val (congrFun h i))
    have hprod_eq (f : Fin r → Fin r) (A₂ : Fin n₂ → Fin m) :
        productWeight (fischerVockingSegregated k) (e.symm (embed f, A₂)) =
          productWeight (uniformMixedProfile r) f *
            ∏ i : Fin n₂, fischerVockingSegregated k (Sum.inr i) (A₂ i) := by
      rw [productWeight_def, productWeight_def, Fintype.prod_sum_type]
      congr 1
      refine prod_congr rfl fun i _ => ?_
      change (if (f i).val < 2 ^ k then 1 / ((2 ^ k : ℕ) : ℝ) else 0) =
        uniformMixedProfile r i (f i)
      rw [ite_eq_left (f i).isLt, uniformMixedProfile_apply]
    have hms_ge (f : Fin r → Fin r) (A₂ : Fin n₂ → Fin m) :
        (unitIdenticalGame r).makespan f ≤
          (fischerVockingGame k).makespan (e.symm (embed f, A₂)) := by
      obtain ⟨jstar, hjstar⟩ := (unitIdenticalGame r).exists_load_eq_makespan f
      let j' : Fin m := ⟨jstar.val, lt_of_lt_of_le jstar.isLt hr_le_m⟩
      rw [← hjstar]
      calc (unitIdenticalGame r).load f jstar
          = ∑ i : Fin r, if e.symm (embed f, A₂) (Sum.inl i) = j' then (1 : ℝ) else 0 := by
              rw [LoadBalancingGame.load_eq_sum_div, sum_filter]
              simp only [unitIdenticalGame_weight, unitIdenticalGame_speed, div_one]
              refine sum_congr rfl fun i _ => if_congr ?_ rfl rfl
              exact ⟨fun h => Fin.ext (by simp [e, embed, j', h]),
                fun h => Fin.ext (by simpa [e, embed, j'] using congrArg Fin.val h)⟩
        _ ≤ (fischerVockingGame k).load (e.symm (embed f, A₂)) j' := by
              rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fintype.sum_sum_type]
              simp only [fischerVockingGame, identical, div_one]
              have hnn : 0 ≤ ∑ i : Fin n₂,
                  if e.symm (embed f, A₂) (Sum.inr i) = j' then
                    1 / ((2 * k : ℕ) : ℝ) else 0 :=
                sum_nonneg fun _ _ => by split_ifs <;> positivity
              linarith
        _ ≤ (fischerVockingGame k).makespan (e.symm (embed f, A₂)) :=
              (fischerVockingGame k).load_le_makespan _ j'
    have hNE := isMixedNash_fischerVockingSegregated (by omega : 1 ≤ k)
    have hsum_A₂ :
        ∑ A₂ : Fin n₂ → Fin m, ∏ i : Fin n₂, fischerVockingSegregated k (Sum.inr i) (A₂ i) = 1 := by
      simpa only [productWeight_def] using
        sum_productWeight (p := fun i : Fin n₂ => fischerVockingSegregated k (Sum.inr i))
          fun i => (hNE.1 (Sum.inr i)).sum_eq_one
    have hprod_A₂_nn (A₂ : Fin n₂ → Fin m) :
        0 ≤ ∏ i : Fin n₂, fischerVockingSegregated k (Sum.inr i) (A₂ i) :=
      prod_nonneg fun i _ => (hNE.1 (Sum.inr i)).nonneg (A₂ i)
    calc ∑ f : Fin r → Fin r,
            productWeight (uniformMixedProfile r) f * (unitIdenticalGame r).makespan f
        = ∑ f : Fin r → Fin r, ∑ A₂ : Fin n₂ → Fin m,
            (productWeight (uniformMixedProfile r) f *
              ∏ i : Fin n₂, fischerVockingSegregated k (Sum.inr i) (A₂ i)) *
              (unitIdenticalGame r).makespan f := by
          refine sum_congr rfl fun f _ => ?_
          have : ∑ A₂ : Fin n₂ → Fin m,
              (productWeight (uniformMixedProfile r) f *
                ∏ i : Fin n₂, fischerVockingSegregated k (Sum.inr i) (A₂ i)) *
                (unitIdenticalGame r).makespan f =
              (productWeight (uniformMixedProfile r) f * (unitIdenticalGame r).makespan f) *
                ∑ A₂ : Fin n₂ → Fin m,
                  ∏ i : Fin n₂, fischerVockingSegregated k (Sum.inr i) (A₂ i) := by
            rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
          rw [this, hsum_A₂, mul_one]
      _ ≤ ∑ f : Fin r → Fin r, ∑ A₂ : Fin n₂ → Fin m,
            productWeight (fischerVockingSegregated k) (e.symm (embed f, A₂)) *
              (fischerVockingGame k).makespan (e.symm (embed f, A₂)) := by
          refine sum_le_sum fun f _ => sum_le_sum fun A₂ _ => ?_
          rw [hprod_eq f A₂]
          refine mul_le_mul_of_nonneg_left (hms_ge f A₂) (mul_nonneg ?_ (hprod_A₂_nn A₂))
          rw [productWeight_def]
          exact prod_nonneg fun _ _ => by simp only [uniformMixedProfile_apply]; positivity
      _ = ∑ A₁ ∈ univ.image embed, ∑ A₂ : Fin n₂ → Fin m,
            productWeight (fischerVockingSegregated k) (e.symm (A₁, A₂)) *
              (fischerVockingGame k).makespan (e.symm (A₁, A₂)) := by
          rw [sum_image fun _ _ _ _ h => hembed_inj h]
      _ ≤ ∑ A₁ : Fin r → Fin m, ∑ A₂ : Fin n₂ → Fin m,
            productWeight (fischerVockingSegregated k) (e.symm (A₁, A₂)) *
              (fischerVockingGame k).makespan (e.symm (A₁, A₂)) := by
          refine sum_le_univ_sum_of_nonneg fun A₁ => sum_nonneg fun A₂ _ =>
            mul_nonneg (productWeight_nonneg (fun i j => (hNE.1 i).nonneg j) _)
              ((fischerVockingGame k).makespan_nonneg _)
  -- Step 2: Apply `expectedMakespan_uniformMixedProfile_ge_log_div_log_log` to `r = 2 ^ k ≥ 4`.
  have hbib_ge := expectedMakespan_uniformMixedProfile_ge_log_div_log_log (m := r) (by omega)
  rw [optMakespan_unitIdenticalGame, mul_one] at hbib_ge
  -- Compare `log m / log (log m) ≤ 2 * (log r / log (log r))` using `log m = 2 * log r`.
  have hlogm_eq : Real.log (m : ℝ) = 2 * Real.log (r : ℝ) := by
    have hm_sq : (m : ℝ) = (r : ℝ) * (r : ℝ) := by
      exact_mod_cast (show m = r * r by simp only [m, r, two_mul, pow_add])
    rw [hm_sq, Real.log_mul (by positivity) (by positivity)]
    ring
  have hlogr_gt1 : 1 < Real.log (r : ℝ) := by
    have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge4
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hle := Real.log_le_log (by norm_num) hr4
    linarith [Real.log_two_gt_d9]
  have hloglogr_pos : 0 < Real.log (Real.log (r : ℝ)) := Real.log_pos hlogr_gt1
  have hloglog_le : Real.log (Real.log (r : ℝ)) ≤ Real.log (Real.log (m : ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hratio :
      Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) ≤
        2 * (Real.log (r : ℝ) / Real.log (Real.log (r : ℝ))) := by
    calc Real.log (m : ℝ) / Real.log (Real.log (m : ℝ))
        ≤ Real.log (m : ℝ) / Real.log (Real.log (r : ℝ)) :=
          div_le_div_of_nonneg_left (by linarith) hloglogr_pos hloglog_le
      _ = 2 * (Real.log (r : ℝ) / Real.log (Real.log (r : ℝ))) := by rw [hlogm_eq]; ring
  linarith

/-- **`Ω(log m / log log m)` separation between worst mixed NE and unique fully mixed NE**
([FischerVocking2005]; [Vocking2007], §20.4.1, p. 531): for every `k ≥ 2`, the segregated mixed
Nash equilibrium of `fischerVockingGame k` exceeds the unique fully mixed Nash equilibrium by a
factor of at least `(1 / 2400) * (log m / log (log m))`. -/
theorem expectedMakespan_fischerVockingSegregated_ge_mul_fullyMixed {k : ℕ} (hk : 2 ≤ k) :
    (1 / 2400 : ℝ) *
        (Real.log ((2 ^ (2 * k) : ℕ) : ℝ) / Real.log (Real.log ((2 ^ (2 * k) : ℕ) : ℝ))) *
        (fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k) ≤
      (fischerVockingGame k).expectedMakespan (fischerVockingSegregated k) := by
  have hfm_le := expectedMakespan_fischerVockingFullyMixed_le (by omega : 1 ≤ k)
  have hseg_ge := expectedMakespan_fischerVockingSegregated_ge hk
  have hm_ge4 : (4 : ℝ) ≤ ((2 ^ (2 * k) : ℕ) : ℝ) := by
    exact_mod_cast (show 4 ≤ 2 ^ (2 * k) from
      (by norm_num : 4 = 2 ^ (2 * 1)).le.trans (Nat.pow_le_pow_right (by omega) (by omega)))
  have hlogm_gt1 : 1 < Real.log ((2 ^ (2 * k) : ℕ) : ℝ) := by
    have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_le_log (by norm_num) hm_ge4, Real.log_two_gt_d9]
  have hratio_nn : 0 ≤ Real.log ((2 ^ (2 * k) : ℕ) : ℝ) /
      Real.log (Real.log ((2 ^ (2 * k) : ℕ) : ℝ)) :=
    div_nonneg (by linarith) (Real.log_pos hlogm_gt1).le
  calc (1 / 2400 : ℝ) *
          (Real.log ((2 ^ (2 * k) : ℕ) : ℝ) / Real.log (Real.log ((2 ^ (2 * k) : ℕ) : ℝ))) *
          (fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k)
      ≤ (1 / 2400 : ℝ) *
          (Real.log ((2 ^ (2 * k) : ℕ) : ℝ) / Real.log (Real.log ((2 ^ (2 * k) : ℕ) : ℝ))) *
          60 := by gcongr
    _ = (1 / 40 : ℝ) *
          (Real.log ((2 ^ (2 * k) : ℕ) : ℝ) / Real.log (Real.log ((2 ^ (2 * k) : ℕ) : ℝ))) := by
          ring
    _ ≤ (fischerVockingGame k).expectedMakespan (fischerVockingSegregated k) := hseg_ge

/-- **Unbounded refutation of the Fully Mixed Nash Equilibrium Conjecture** ([FischerVocking2005];
[Vocking2007], §20.4.1, p. 531): for every factor `C : ℝ`, there exists an identical-machine
load-balancing game (`fischerVockingGame k`) admitting a unique totally mixed Nash equilibrium
`fischerVockingFullyMixed k` and another mixed Nash equilibrium `fischerVockingSegregated k` whose
expected makespan is strictly greater than `C` times that of the unique fully mixed Nash
equilibrium. -/
theorem exists_mixedNash_expectedMakespan_gt_mul_fullyMixed (C : ℝ) :
    ∃ k : ℕ, 1 ≤ k ∧
      (fischerVockingGame k).toCostGame.IsTotallyMixedNash (fischerVockingFullyMixed k) ∧
      (fischerVockingGame k).toCostGame.IsMixedNash (fischerVockingSegregated k) ∧
      C * (fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k) <
        (fischerVockingGame k).expectedMakespan (fischerVockingSegregated k) := by
  let B : ℝ := max C 0
  let k : ℕ := max 2 (⌈(4800 * B + 1) ^ 2⌉₊ + 1)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hk1 : 1 ≤ k := by omega
  have hB_nn : 0 ≤ B := le_max_right C 0
  have hC_le_B : C ≤ B := le_max_left C 0
  have hk_gt : (4800 * B + 1) ^ 2 < (k : ℝ) := by
    have h1 : (4800 * B + 1) ^ 2 ≤ (⌈(4800 * B + 1) ^ 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2nat : ⌈(4800 * B + 1) ^ 2⌉₊ + 1 ≤ k := le_max_right 2 _
    have h2 : (⌈(4800 * B + 1) ^ 2⌉₊ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast h2nat
    linarith
  set x : ℝ := Real.log ((2 ^ (2 * k) : ℕ) : ℝ)
  have hx_ge_k : (k : ℝ) ≤ x := by
    have hx_eq : x = 2 * (k : ℝ) * Real.log 2 := by
      simp only [x, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
    rw [hx_eq]
    nlinarith [Real.log_two_gt_d9, (Nat.cast_nonneg (α := ℝ) k)]
  have hx_gt1 : 1 < x := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    linarith
  have hsqrt_pos : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  have hlogx_lt : Real.log x < 2 * √x := by
    have h1 : Real.log (√x) ≤ √x - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
    have h2 : Real.log (√x) = Real.log x / 2 := Real.log_sqrt (by linarith)
    linarith
  have hratio_gt : (1 / 2 : ℝ) * √x < x / Real.log x := by
    rw [lt_div_iff₀ hlogx_pos]
    have hsq : √x * √x = x := Real.mul_self_sqrt (by linarith)
    nlinarith
  have hsqrt_gt : 4800 * B + 1 < √x := by
    have hsq : (4800 * B + 1) ^ 2 < x := hk_gt.trans_le hx_ge_k
    have h1 := Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (by positivity)] at h1
  have hcoef_gt : B < (1 / 2400 : ℝ) * (x / Real.log x) := by linarith
  have hfm_ge1 := one_le_expectedMakespan_fischerVockingFullyMixed k
  have hsep := expectedMakespan_fischerVockingSegregated_ge_mul_fullyMixed hk2
  refine ⟨k, hk1, isTotallyMixedNash_fischerVockingFullyMixed k,
    isMixedNash_fischerVockingSegregated hk1, ?_⟩
  have hlt : C * (fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k) <
      (1 / 2400 : ℝ) * (x / Real.log x) *
        (fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k) :=
    mul_lt_mul_of_pos_right (hC_le_B.trans_lt hcoef_gt) (by linarith)
  exact hlt.trans_le hsep

end FischerVockingCounterexample

end Cslib.GameTheory.LoadBalancingGame
