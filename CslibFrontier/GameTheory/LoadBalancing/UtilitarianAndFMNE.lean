/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.LoadBalancing.BallsIntoBins
public import CslibFrontier.GameTheory.LoadBalancing.PurePoA
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Sum
import CslibFrontier.GameTheory.LoadBalancing.GeneralBallsIntoBins
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds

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

private theorem two_le_load_unitIdenticalGame_of_eq {m : ℕ} {A : Fin m → Fin m} {i₁ i₂ : Fin m}
    (hsame : A i₁ = A i₂) (hne : i₁ ≠ i₂) :
    (2 : ℝ) ≤ (unitIdenticalGame m).load A (A i₁) := by
  rw [load_unitIdenticalGame_eq_card]
  exact_mod_cast (card_pair hne).symm.trans_le <| card_le_card fun i hi => by
    simp only [mem_insert, mem_singleton] at hi
    exact mem_filter.mpr ⟨mem_univ i, hi.elim (· ▸ rfl) (· ▸ hsame.symm)⟩

private theorem load_unitIdenticalGame_of_injective {m : ℕ} {A : Fin m → Fin m}
    (hinj : Function.Injective A) (i : Fin m) :
    (unitIdenticalGame m).load A (A i) = 1 := by
  have hfilt : (univ.filter fun r : Fin m => A r = A i) = {i} := Finset.ext fun r => by
    simp [hinj.eq_iff]
  rw [load_unitIdenticalGame_eq_card, hfilt, card_singleton, Nat.cast_one]

/-- **Pure Nash equilibria of `m` unit jobs on `m` identical machines** ([RoughgardenTardos2007],
§17.2.3, p. 450): an assignment `A : Fin m → Fin m` is a pure Nash equilibrium if and only if it is
bijective (each job occupies a distinct machine). -/
theorem isPureNash_unitIdenticalGame_iff_bijective {m : ℕ} (A : Fin m → Fin m) :
    (unitIdenticalGame m).toCostGame.IsPureNash A ↔ Function.Bijective A := by
  rw [(unitIdenticalGame m).isPureNash_iff]
  refine ⟨fun hNE => (Fintype.bijective_iff_surjective_and_card A).mpr ⟨fun k => ?_, rfl⟩,
    fun hbij i k _ => by
      rw [load_unitIdenticalGame_of_injective hbij.1 i, unitIdenticalGame_weight,
        unitIdenticalGame_speed, div_one]
      linarith [(unitIdenticalGame m).load_nonneg A k]⟩
  by_contra! hnot
  obtain ⟨i₁, i₂, hsame, hne⟩ : ∃ i₁ i₂, A i₁ = A i₂ ∧ i₁ ≠ i₂ := by
    by_contra! h
    obtain ⟨i, hi⟩ := ((Fintype.bijective_iff_injective_and_card A).mpr ⟨h, rfl⟩).2 k
    exact hnot i hi
  have hdev := hNE i₁ k fun h => hnot i₁ h.symm
  rw [load_unitIdenticalGame_eq_card m A k, filter_eq_empty_iff.mpr fun i _ => hnot i, card_empty,
    Nat.cast_zero, unitIdenticalGame_weight, unitIdenticalGame_speed, div_one, zero_add] at hdev
  linarith [two_le_load_unitIdenticalGame_of_eq hsame hne]

/-- Utilitarian social cost of `unitIdenticalGame m` equals the sum of squared machine loads, and
is always at least `m` ([RoughgardenTardos2007], §17.2.3, pp. 451–452). -/
theorem socialCost_unitIdenticalGame_ge {m : ℕ} (A : Fin m → Fin m) :
    (m : ℝ) ≤ (unitIdenticalGame m).toCostGame.socialCost A := by
  change (m : ℝ) ≤ ∑ i : Fin m, (unitIdenticalGame m).load A (A i)
  simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using
    sum_le_sum (s := univ) (f := fun _ => (1 : ℝ)) fun (i : Fin m) _ => by
      simpa only [unitIdenticalGame_weight, unitIdenticalGame_speed, div_one] using
        (unitIdenticalGame m).weight_div_speed_le_load A i

/-- Utilitarian social cost of `unitIdenticalGame m` attains its minimum `m` if and only if `A` is
bijective (equivalently, a pure Nash equilibrium; [RoughgardenTardos2007], §17.2.3, pp. 451–452).
-/
theorem socialCost_unitIdenticalGame_eq_iff_bijective {m : ℕ} (A : Fin m → Fin m) :
    (unitIdenticalGame m).toCostGame.socialCost A = (m : ℝ) ↔ Function.Bijective A := by
  refine ⟨fun heq => (Fintype.bijective_iff_injective_and_card A).mpr ⟨fun i₁ i₂ hsame => ?_, rfl⟩,
    fun hbij => by
      change ∑ i : Fin m, (unitIdenticalGame m).load A (A i) = (m : ℝ)
      simp [load_unitIdenticalGame_of_injective hbij.1]⟩
  have h1 (i : Fin m) : (1 : ℝ) ≤ (unitIdenticalGame m).load A (A i) := by
    simpa only [unitIdenticalGame_weight, unitIdenticalGame_speed, div_one] using
      (unitIdenticalGame m).weight_div_speed_le_load A i
  change ∑ i : Fin m, (unitIdenticalGame m).load A (A i) = (m : ℝ) at heq
  have hi₁ : (1 : ℝ) = (unitIdenticalGame m).load A (A i₁) :=
    (Finset.sum_eq_sum_iff_of_le fun r _ => h1 r).mp
      (by simpa only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] using heq.symm)
      i₁ (mem_univ i₁)
  by_contra hne
  linarith [two_le_load_unitIdenticalGame_of_eq hsame hne]

/-- **Per-player expected cost upper bound** ([RoughgardenTardos2007], §17.2.3 & Exercise 17.3,
pp. 452, 459): in every mixed Nash equilibrium `p` of `unitIdenticalGame m` (`m ≥ 1`), every player
`i` has expected cost at most `2 - 1 / m`. -/
theorem expectedCost_le_two_sub_inv_of_isMixedNash {m : ℕ} [NeZero m] {p : Fin m → Fin m → ℝ}
    (hp : (unitIdenticalGame m).toCostGame.IsMixedNash p) (i : Fin m) :
    (unitIdenticalGame m).toCostGame.expectedCost p i ≤ 2 - 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hsum_load : ∑ k : Fin m, (unitIdenticalGame m).expectedLoad p k = (m : ℝ) := by
    simpa only [unitIdenticalGame_speed, one_mul, unitIdenticalGame_weight, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one] using
      (unitIdenticalGame m).sum_speed_mul_expectedLoad fun r => (hp.1 r).sum_eq_one
  have h := sum_le_sum (s := univ) fun (k : Fin m) _ => hp.2 i k
  simp only [(unitIdenticalGame m).deviationCost_toCostGame fun r => (hp.1 r).sum_eq_one,
    unitIdenticalGame_weight, unitIdenticalGame_speed, div_one, mul_one, sum_add_distrib,
    sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, hsum_load,
    (hp.1 i).sum_eq_one] at h
  rw [one_div]
  nlinarith [mul_inv_cancel₀ hm_pos.ne']

/-- Exact per-player expected cost `2 - 1 / m` in the uniform mixed Nash equilibrium of
`unitIdenticalGame m` ([RoughgardenTardos2007], Example 17.4, p. 451). -/
theorem expectedCost_uniformMixedProfile (m : ℕ) [NeZero m] (i : Fin m) :
    (unitIdenticalGame m).toCostGame.expectedCost (uniformMixedProfile m) i = 2 - 1 / (m : ℝ) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
  have hNE := isTotallyMixedNash_uniformMixedProfile m
  rw [← hNE.1.deviationCost_eq_of_pos i (hNE.2 i 0),
    (unitIdenticalGame m).deviationCost_toCostGame (fun r => (hNE.1.1 r).sum_eq_one) i 0]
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
  rw [sum_productWeight_mul_socialCost]
  refine (sum_le_sum fun i _ => expectedCost_le_two_sub_inv_of_isMixedNash hp i).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (socialCost_unitIdenticalGame_ge A) (by
    linarith [(div_le_one (Nat.cast_pos.mpr (NeZero.pos m) : (0 : ℝ) < m)).mpr
      (Nat.one_le_cast.mpr (NeZero.pos m))])

/-- **Utilitarian mixed price of anarchy exact tightness `2 - 1 / m`** ([RoughgardenTardos2007],
§17.2.3 & Exercise 17.3, pp. 452, 459): the uniform mixed Nash equilibrium on `unitIdenticalGame m`
(`m ≥ 1`) achieves expected utilitarian social cost exactly `(2 - 1 / m) * m = 2 * m - 1`. -/
theorem expectedSocialCost_uniformMixedProfile (m : ℕ) [NeZero m] :
    ∑ B : Fin m → Fin m,
        productWeight (uniformMixedProfile m) B * (unitIdenticalGame m).toCostGame.socialCost B =
      (2 - 1 / (m : ℝ)) * (m : ℝ) := by
  simp only [sum_productWeight_mul_socialCost, expectedCost_uniformMixedProfile, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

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
    (finnHorowitzTight 2).toCostGame.IsTotallyMixedNash finnHorowitzTightTwoUniform :=
  (show finnHorowitzTightTwoUniform = fun _ _ => (1 : ℝ) / Fintype.card (Fin 2) from
    funext fun _ => funext fun _ => by simp [finnHorowitzTightTwoUniform]) ▸
  (isIdentical_identical (M := Fin 2) _ (fun _ => by positivity)).isTotallyMixedNash_uniform

/-- Exact expected makespan `17 / 4 = 4.25` of the uniform mixed Nash equilibrium on
`finnHorowitzTight 2` ([Vocking2007], §20.1.2, p. 521). -/
theorem expectedMakespan_finnHorowitzTightTwoUniform :
    (finnHorowitzTight 2).expectedMakespan finnHorowitzTightTwoUniform = 17 / 4 := by
  rw [expectedMakespan]
  have hprod (A : Bool × Fin 2 → Fin 2) : productWeight finnHorowitzTightTwoUniform A = 1 / 16 := by
    simp only [productWeight_def, finnHorowitzTightTwoUniform, prod_const, card_univ,
      Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    norm_num
  have hms (A : Bool × Fin 2 → Fin 2) : (finnHorowitzTight 2).makespan A =
      max ((finnHorowitzTight 2).load A 0) ((finnHorowitzTight 2).load A 1) :=
    le_antisymm (((finnHorowitzTight 2).makespan_le_iff A).mpr fun j => by fin_cases j <;> simp)
      (max_le ((finnHorowitzTight 2).load_le_makespan A 0)
        ((finnHorowitzTight 2).load_le_makespan A 1))
  let e : (Fin 2 × Fin 2 × Fin 2 × Fin 2) ≃ (Bool × Fin 2 → Fin 2) :=
    { toFun := fun ⟨a, b, c, d⟩ p => match p.1, p.2 with
        | false, ⟨0, _⟩ => a | true, ⟨0, _⟩ => b | false, ⟨1, _⟩ => c | true, ⟨1, _⟩ => d
      invFun := fun A => (A (false, 0), A (true, 0), A (false, 1), A (true, 1))
      left_inv := fun ⟨_, _, _, _⟩ => rfl
      right_inv := fun A => funext fun ⟨b, j⟩ => by cases b <;> fin_cases j <;> rfl }
  simp_rw [hprod, hms, ← mul_sum]
  rw [← e.sum_comp]
  simp only [LoadBalancingGame.load_eq_sum_div, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
    Fin.sum_univ_two, finnHorowitzTight, identical, div_one, e, Equiv.coe_fn_mk, Fin.val_zero,
    Fin.val_one, ↓reduceIte, one_ne_zero, Bool.false_eq_true, Nat.cast_ofNat, Nat.reduceSub,
    Nat.cast_one, Fin.reduceEq]
  norm_num

/-- **Mixed equilibria can be strictly worse than every pure equilibrium of the same game**
([Vocking2007], §20.1.2, pp. 520–521): every pure Nash equilibrium `A` of `finnHorowitzTight 2`
has makespan at most `4`, strictly below the `17 / 4 = 4.25` expected makespan of
`finnHorowitzTightTwoUniform`. -/
theorem makespan_lt_expectedMakespan_finnHorowitzTightTwoUniform {A : Bool × Fin 2 → Fin 2}
    (hA : (finnHorowitzTight 2).toCostGame.IsPureNash A) :
    (finnHorowitzTight 2).makespan A <
      (finnHorowitzTight 2).expectedMakespan finnHorowitzTightTwoUniform := by
  rw [expectedMakespan_finnHorowitzTightTwoUniform]
  cast_linarith [
    (show (finnHorowitzTight 2).IsIdentical from fun _ => rfl).makespan_le_four_thirds_of_isPureNash
      hA, optMakespan_finnHorowitzTight 2]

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
  simpa only [card_univ, Fintype.card_fin] using Finset.card_bij
    (s := univ.filter fun j : Fin (2 ^ (2 * k)) => j.val < 2 ^ k) (t := univ)
    (fun j hj => (⟨j.val, (mem_filter.mp hj).2⟩ : Fin (2 ^ k))) (fun _ _ => mem_univ _)
    (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
    fun r _ => ⟨⟨r.val, lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩,
      mem_filter.mpr ⟨mem_univ _, r.isLt⟩, rfl⟩

private theorem card_groupB (k : ℕ) :
    #(univ.filter fun j : Fin (2 ^ (2 * k)) => 2 ^ k ≤ j.val) = 2 ^ (2 * k) - 2 ^ k := by
  rw [show (univ.filter fun j : Fin (2 ^ (2 * k)) => 2 ^ k ≤ j.val) =
      univ \ (univ.filter fun j : Fin (2 ^ (2 * k)) => j.val < 2 ^ k) by
    ext j; simp [not_lt], card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_groupA]

/-- For every `k : ℕ`, `fischerVockingFullyMixed k` is a totally mixed Nash equilibrium of
`fischerVockingGame k` ([Vocking2007], §20.4.1, p. 531). -/
theorem isTotallyMixedNash_fischerVockingFullyMixed (k : ℕ) :
    (fischerVockingGame k).toCostGame.IsTotallyMixedNash (fischerVockingFullyMixed k) := by
  have hp : fischerVockingFullyMixed k = fun _ _ => (1 : ℝ) / Fintype.card (Fin (2 ^ (2 * k))) := by
    ext; simp [fischerVockingFullyMixed]
  exact hp ▸ (isIdentical_fischerVockingGame k).isTotallyMixedNash_uniform

/-- Uniqueness of the totally mixed Nash equilibrium on `fischerVockingGame k` for `k ≥ 1`
(via `eq_of_isTotallyMixedNash`, [MavronicolasSpirakis2001]; [Vocking2007], §20.4.1 & Ex. 20.5). -/
theorem eq_fischerVockingFullyMixed_of_isTotallyMixedNash {k : ℕ} (hk : 1 ≤ k)
    {p : FischerVockingJob k → Fin (2 ^ (2 * k)) → ℝ}
    (hp : (fischerVockingGame k).toCostGame.IsTotallyMixedNash p) :
    p = fischerVockingFullyMixed k := by
  refine (fischerVockingGame k).eq_of_isTotallyMixedNash (fun i => ?_) ?_ hp
    (isTotallyMixedNash_fischerVockingFullyMixed k)
  · cases i with
    | inl _ => simp [fischerVockingGame, identical]
    | inr _ =>
      have hk_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
      simp only [fischerVockingGame, identical]; positivity
  · rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    have h2 : 2 ≤ 2 ^ k := Nat.le_self_pow (by omega) 2
    omega

/-- For every `k ≥ 1`, `fischerVockingSegregated k` is a mixed Nash equilibrium of
`fischerVockingGame k` ([FischerVocking2005]; [Vocking2007], §20.4.1, p. 531). -/
theorem isMixedNash_fischerVockingSegregated {k : ℕ} (hk : 1 ≤ k) :
    (fischerVockingGame k).toCostGame.IsMixedNash (fischerVockingSegregated k) := by
  have hr_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  have hsub_pos : (0 : ℝ) < ((2 ^ (2 * k) - 2 ^ k : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.sub_pos_of_lt (two_pow_lt_two_pow_two_mul hk))
  have h2k_pos : (0 : ℝ) < ((2 * k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k)
  rw [(fischerVockingGame k).isMixedNash_iff]
  have hE (j : Fin (2 ^ (2 * k))) :
      (fischerVockingGame k).expectedLoad (fischerVockingSegregated k) j = 1 := by
    rw [expectedLoad, Fintype.sum_sum_type]
    by_cases hj : j.val < 2 ^ k
    · simp only [fischerVockingSegregated, hj, not_le.mpr hj, ↓reduceIte, zero_mul, sum_const_zero,
        add_zero, fischerVockingGame, identical, div_one, mul_one, sum_const, card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hr_pos.ne']
    · simp only [fischerVockingSegregated, hj, not_lt.mp hj, ↓reduceIte, zero_mul, sum_const_zero,
        zero_add, fischerVockingGame, identical, div_one, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_mul]
      field_simp [hsub_pos.ne', h2k_pos.ne']
  refine ⟨fun i => isMixedStrategy_iff.2 ⟨fun _ => by
      cases i <;> (simp only [fischerVockingSegregated]; split_ifs <;> positivity), by
      cases i <;> simp only [fischerVockingSegregated, ← sum_filter, sum_const, card_groupA,
        card_groupB, nsmul_eq_mul] <;> field_simp [hr_pos.ne', hsub_pos.ne']⟩,
    fun i j hpos j' => ?_⟩
  rw [hE j, hE j']
  cases i with
  | inl _ =>
    have hj : j.val < 2 ^ k := by_contra fun h => by simp [fischerVockingSegregated, h] at hpos
    simp only [fischerVockingSegregated, hj, ↓reduceIte, fischerVockingGame, identical, div_one,
      mul_one]
    split_ifs <;> linarith [one_div_nonneg.mpr hr_pos.le]
  | inr _ =>
    have hj : 2 ^ k ≤ j.val := by_contra fun h => by simp [fischerVockingSegregated, h] at hpos
    simp only [fischerVockingSegregated, hj, ↓reduceIte, fischerVockingGame, identical, div_one]
    split_ifs <;> nlinarith [one_div_nonneg.mpr hsub_pos.le, one_div_nonneg.mpr h2k_pos.le]

/-- Decomposing expected makespan over a sum job type `ι₁ ⊕ ι₂` when machine loads split as
`G.load (Sum.elim A₁ A₂) j = G₁.load A₁ j + c * G₂.load A₂ j`. -/
private theorem expectedMakespan_sum_le_add_scaled {ι₁ ι₂ M : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype M] [DecidableEq M] [Nonempty M]
    {G : LoadBalancingGame (ι₁ ⊕ ι₂) M} {G₁ : LoadBalancingGame ι₁ M}
    {G₂ : LoadBalancingGame ι₂ M} {p : ι₁ ⊕ ι₂ → M → ℝ} {p₁ : ι₁ → M → ℝ} {p₂ : ι₂ → M → ℝ}
    {c : ℝ} (hc : 0 ≤ c)
    (hp₁ : ∀ i, IsMixedStrategy (p₁ i)) (hp₂ : ∀ i, IsMixedStrategy (p₂ i))
    (hp_inl : ∀ i, p (Sum.inl i) = p₁ i) (hp_inr : ∀ i, p (Sum.inr i) = p₂ i)
    (hload : ∀ A₁ A₂ j,
      G.load ((Equiv.sumArrowEquivProdArrow ι₁ ι₂ M).symm (A₁, A₂)) j =
        G₁.load A₁ j + c * G₂.load A₂ j) :
    G.expectedMakespan p ≤ G₁.expectedMakespan p₁ + c * G₂.expectedMakespan p₂ := by
  let e := Equiv.sumArrowEquivProdArrow ι₁ ι₂ M
  rw [expectedMakespan, ← e.symm.sum_comp, Fintype.sum_prod_type]
  have hprod (A₁ : ι₁ → M) (A₂ : ι₂ → M) :
      productWeight p (e.symm (A₁, A₂)) = productWeight p₁ A₁ * productWeight p₂ A₂ := by
    rw [productWeight_def, productWeight_def, productWeight_def, Fintype.prod_sum_type]
    exact congrArg₂ (· * ·) (prod_congr rfl fun i _ => by simp [e, hp_inl])
      (prod_congr rfl fun i _ => by simp [e, hp_inr])
  calc ∑ A₁, ∑ A₂, productWeight p (e.symm (A₁, A₂)) * G.makespan (e.symm (A₁, A₂))
      ≤ ∑ A₁, ∑ A₂, productWeight p₁ A₁ * productWeight p₂ A₂ *
          (G₁.makespan A₁ + c * G₂.makespan A₂) :=
        sum_le_sum fun A₁ _ => sum_le_sum fun A₂ _ => (hprod A₁ A₂).symm ▸
          mul_le_mul_of_nonneg_left ((G.makespan_le_iff _).mpr fun j => by
              rw [hload A₁ A₂ j]
              linarith [G₁.load_le_makespan A₁ j,
                mul_le_mul_of_nonneg_left (G₂.load_le_makespan A₂ j) hc])
            (mul_nonneg (productWeight_nonneg (fun i => (hp₁ i).nonneg) A₁)
              (productWeight_nonneg (fun i => (hp₂ i).nonneg) A₂))
    _ = G₁.expectedMakespan p₁ + c * G₂.expectedMakespan p₂ := by
        have h1 := sum_productWeight fun i => (hp₁ i).sum_eq_one
        have h2 := sum_productWeight fun i => (hp₂ i).sum_eq_one
        simp_rw [mul_add, sum_add_distrib]
        congr 1
        · simp_rw [mul_right_comm (productWeight p₁ _) (productWeight p₂ _), ← mul_sum, h2, mul_one]
          rfl
        · simp_rw [mul_assoc (productWeight p₁ _), ← mul_sum, ← sum_mul, h1, one_mul,
            mul_left_comm _ c, ← mul_sum]
          rfl

/-- Lower-bounding expected makespan on a sum job type `ι₁ ⊕ ι₂` by embedding a smaller game on
`(ι₁, M₁)` into the `Sum.inl` jobs and an injected subset `emb : M₁ → M` of machines. -/
private theorem expectedMakespan_le_sum_embed {ι₁ ι₂ M₁ M : Type*}
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype M₁] [DecidableEq M₁] [Nonempty M₁] [Fintype M] [DecidableEq M] [Nonempty M]
    {G : LoadBalancingGame (ι₁ ⊕ ι₂) M} {G₁ : LoadBalancingGame ι₁ M₁}
    {p : ι₁ ⊕ ι₂ → M → ℝ} {p₁ : ι₁ → M₁ → ℝ} (emb : M₁ → M) (hemb : Function.Injective emb)
    (hp : ∀ i, IsMixedStrategy (p i))
    (hp_eq : ∀ i m, p (Sum.inl i) (emb m) = p₁ i m)
    (hload : ∀ A₁ A₂ m,
      G₁.load A₁ m ≤ G.load ((Equiv.sumArrowEquivProdArrow ι₁ ι₂ M).symm (emb ∘ A₁, A₂)) (emb m)) :
    G₁.expectedMakespan p₁ ≤ G.expectedMakespan p := by
  let e := Equiv.sumArrowEquivProdArrow ι₁ ι₂ M
  let embed : (ι₁ → M₁) → (ι₁ → M) := fun f => emb ∘ f
  have hprod (f : ι₁ → M₁) (A₂ : ι₂ → M) :
      productWeight p (e.symm (embed f, A₂)) =
        productWeight p₁ f * ∏ i : ι₂, p (Sum.inr i) (A₂ i) := by
    rw [productWeight_def, productWeight_def, Fintype.prod_sum_type]
    exact congrArg (· * _) (prod_congr rfl fun i _ => by simpa [e, embed] using hp_eq i (f i))
  rw [expectedMakespan, expectedMakespan, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine le_trans ?_ (sum_le_univ_sum_of_nonneg (s := univ.image embed) fun _ =>
    sum_nonneg fun _ _ => mul_nonneg (productWeight_nonneg (fun i => (hp i).nonneg) _)
      (G.makespan_nonneg _))
  rw [sum_image (g := embed) fun _ _ _ _ h => funext fun i => hemb (congrFun h i)]
  refine sum_le_sum fun f _ => ?_
  rw [← mul_one (productWeight p₁ f * G₁.makespan f),
    ← show ∑ A₂ : ι₂ → M, ∏ i : ι₂, p (Sum.inr i) (A₂ i) = 1 by
      simpa only [productWeight_def] using
        sum_productWeight (p := fun i : ι₂ => p (Sum.inr i)) fun i => (hp (Sum.inr i)).sum_eq_one,
    mul_sum]
  refine sum_le_sum fun A₂ _ => ?_
  rw [hprod f A₂, mul_right_comm]
  exact mul_le_mul_of_nonneg_left ((G₁.exists_load_eq_makespan f).elim fun jstar hjstar =>
      hjstar ▸ (hload f A₂ jstar).trans (G.load_le_makespan _ (emb jstar)))
    (mul_nonneg (productWeight_nonneg (fun i m => hp_eq i m ▸ (hp (Sum.inl i)).nonneg (emb m)) f)
      (prod_nonneg fun i _ => (hp (Sum.inr i)).nonneg (A₂ i)))

/-- **Constant upper bound on the unique fully mixed Nash equilibrium of `fischerVockingGame k`**
([FischerVocking2005]; [Vocking2007], §20.4.1, p. 531): for every `k ≥ 1`,
`(fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k) ≤ 60`. -/
theorem expectedMakespan_fischerVockingFullyMixed_le {k : ℕ} (hk : 1 ≤ k) :
    (fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k) ≤ 60 := by
  set m : ℕ := 2 ^ (2 * k)
  set n₁ : ℕ := 2 ^ k
  set n₂ : ℕ := (m - n₁) * (2 * k)
  have hm_ge2 : 2 ≤ m := Nat.le_self_pow (by omega) 2
  have : NeZero m := ⟨by omega⟩
  have h2n1 : 2 * n₁ ≤ m :=
    (pow_succ' 2 k).symm.trans_le (Nat.pow_le_pow_right (by omega) (by omega))
  have hsplit_exp :
      (fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k) ≤
        expectedMaxOccupancy n₁ m + (1 / ((2 * k : ℕ) : ℝ)) * expectedMaxOccupancy n₂ m := by
    rw [expectedMaxOccupancy_def, expectedMaxOccupancy_def]
    refine expectedMakespan_sum_le_add_scaled (by positivity)
      (isMixedStrategy_uniformBallsProfile n₁ m) (isMixedStrategy_uniformBallsProfile n₂ m)
      (fun _ => funext fun _ => (uniformBallsProfile_apply ..).symm)
      (fun _ => funext fun _ => (uniformBallsProfile_apply ..).symm) fun A₁ A₂ j => by
        simp only [LoadBalancingGame.load_eq_sum_div, sum_filter, Fintype.sum_sum_type,
          fischerVockingGame, unitBallsGame_weight, unitBallsGame_speed, identical, div_one,
          mul_sum, mul_ite, mul_one, mul_zero]
        rfl
  have hlogm_eq : Real.log (m : ℝ) = 2 * (k : ℝ) * Real.log 2 := by
    simp only [m, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
  have hlogm_gt1 : 1 < Real.log (m : ℝ) := hlogm_eq ▸ by
    cast_nlinarith only [hk, Real.log_two_gt_d9]
  have hterm1 : expectedMaxOccupancy n₁ m ≤ 24 := by
    have hm_sq : (m : ℝ) = (n₁ : ℝ) * (n₁ : ℝ) := by
      exact_mod_cast (show m = n₁ * n₁ by simp only [m, n₁, two_mul, pow_add])
    have hlog_ge : Real.log (m : ℝ) / 2 ≤ Real.log (1 + (m : ℝ) / (n₁ : ℝ) * Real.log (m : ℝ)) := by
      rw [show Real.log (m : ℝ) / 2 = Real.log (n₁ : ℝ) by real_log [hm_sq],
        show (m : ℝ) / (n₁ : ℝ) = (n₁ : ℝ) by rw [hm_sq, mul_div_cancel_right₀ _ (by positivity)]]
      exact Real.log_le_log (by positivity) (by nlinarith)
    linarith [expectedMaxOccupancy_le (Nat.one_le_two_pow (n := k)) hm_ge2,
      (div_le_iff₀ (by linarith)).mpr (by linarith :
        Real.log (m : ℝ) ≤ 2 * Real.log (1 + (m : ℝ) / (n₁ : ℝ) * Real.log (m : ℝ)))]
  have hterm2 : (1 / ((2 * k : ℕ) : ℝ)) * expectedMaxOccupancy n₂ m ≤ 36 := by
    set x₂ : ℝ := (m : ℝ) / (n₂ : ℝ) * Real.log (m : ℝ)
    have hn₂_pos : (0 : ℝ) < (n₂ : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
    have hn₂_ge : (m : ℝ) * (k : ℝ) ≤ (n₂ : ℝ) := by
      exact_mod_cast (Nat.mul_le_mul_right k (show m ≤ (m - n₁) * 2 by omega)).trans_eq
        (mul_assoc _ _ _)
    have hx₂_le2 : x₂ ≤ 2 := by
      change (m : ℝ) / n₂ * Real.log m ≤ 2
      rw [div_mul_eq_mul_div, div_le_iff₀ hn₂_pos, hlogm_eq]
      nlinarith [Real.log_two_lt_d9, (by positivity : (0 : ℝ) < (m : ℝ) * k)]
    have hlogx₂_ge : x₂ / 3 ≤ Real.log (1 + x₂) :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity : 0 < 1 + x₂) (by linarith)).trans
        (by simpa only [inv_eq_one_div, one_sub_div (by positivity : (1 + x₂) ≠ 0),
          add_sub_cancel_left] using Real.one_sub_inv_le_log_of_pos (by positivity : 0 < 1 + x₂))
    have hL₂_le : Real.log (m : ℝ) / Real.log (1 + x₂) ≤ 6 * (k : ℝ) :=
      (div_le_iff₀ (by linarith [show 0 < x₂ by positivity])).mpr <| by
        have hmul : Real.log (m : ℝ) ≤ 2 * (k : ℝ) * x₂ := by
          rw [show 2 * (k : ℝ) * x₂ = 2 * (k : ℝ) * (m : ℝ) * Real.log (m : ℝ) / (n₂ : ℝ) by
            simp only [x₂, div_mul_eq_mul_div, mul_div_assoc, mul_assoc], le_div_iff₀ hn₂_pos]
          nlinarith [show (n₂ : ℝ) ≤ (m : ℝ) * (2 * (k : ℝ)) by
            exact_mod_cast Nat.mul_le_mul_right (2 * k) (Nat.sub_le m n₁)]
        nlinarith
    rw [one_div, inv_mul_le_iff₀ (by positivity : (0 : ℝ) < ((2 * k : ℕ) : ℝ))]
    push_cast
    linarith [expectedMaxOccupancy_le (n := n₂) (Nat.mul_pos (by omega) (by omega)) hm_ge2]
  linarith

/-- Lower bound `1 ≤ expectedMakespan` on `fischerVockingGame k` (every assignment places large job
`0` of weight `1` on some machine). -/
theorem one_le_expectedMakespan_fischerVockingFullyMixed (k : ℕ) :
    1 ≤ (fischerVockingGame k).expectedMakespan (fischerVockingFullyMixed k) :=
  (fischerVockingGame k).le_expectedMakespan_of_forall
    (isTotallyMixedNash_fischerVockingFullyMixed k).1.1 fun A => by
      simpa only [fischerVockingGame, identical, div_one] using
        (fischerVockingGame k).weight_div_speed_le_makespan A (Sum.inl ⟨0, Nat.two_pow_pos k⟩)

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
  have hr_ge4 : 4 ≤ r := (by norm_num : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by omega) hk)
  have : NeZero r := ⟨by omega⟩
  let emb : Fin r → Fin m :=
    fun j => ⟨j.val, lt_of_lt_of_le j.isLt (Nat.pow_le_pow_right (by omega) (by omega))⟩
  have hemb_inj : Function.Injective emb := fun _ _ h =>
    Fin.ext (by simpa [emb] using congrArg Fin.val h)
  have hge_bib : (unitIdenticalGame r).expectedMakespan (uniformMixedProfile r) ≤
      (fischerVockingGame k).expectedMakespan (fischerVockingSegregated k) :=
    expectedMakespan_le_sum_embed emb hemb_inj
      (isMixedNash_fischerVockingSegregated (by omega : 1 ≤ k)).1
      (fun _ j => by
        change (if j.val < 2 ^ k then 1 / ((2 ^ k : ℕ) : ℝ) else 0) = uniformMixedProfile r _ j
        rw [ite_eq_left j.isLt, uniformMixedProfile_apply]) fun A₁ A₂ j => by
      simp only [LoadBalancingGame.load_eq_sum_div, sum_filter, Fintype.sum_sum_type,
        unitIdenticalGame_weight, unitIdenticalGame_speed, fischerVockingGame, identical, div_one]
      exact le_add_of_le_of_nonneg
        (sum_congr rfl fun i _ => if_congr (by simp [hemb_inj.eq_iff]) rfl rfl).le
        (sum_nonneg fun _ _ => by split_ifs <;> positivity)
  have hlogr_gt1 : 1 < Real.log (r : ℝ) := by
    real_log [show (4 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr_ge4, Real.log_two_gt_d9]
  have hlogm_eq : Real.log (m : ℝ) = 2 * Real.log (r : ℝ) := by
    simp only [m, r, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]
    ring
  have hratio : Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) ≤
      2 * (Real.log (r : ℝ) / Real.log (Real.log (r : ℝ))) :=
    (div_le_div_of_nonneg_left (by linarith) (Real.log_pos hlogr_gt1)
      (Real.log_le_log (by linarith) (by linarith))).trans_eq (by rw [hlogm_eq]; ring)
  have hbib_ge := expectedMakespan_uniformMixedProfile_ge_log_div_log_log (m := r) (by omega)
  rw [optMakespan_unitIdenticalGame, mul_one] at hbib_ge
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
  have hlogm_gt1 : 1 < Real.log ((2 ^ (2 * k) : ℕ) : ℝ) := by
    real_log [show (4 : ℝ) ≤ ((2 ^ (2 * k) : ℕ) : ℝ) by
      exact_mod_cast (by norm_num : 4 = 2 ^ (2 * 1)).le.trans
        (Nat.pow_le_pow_right (by omega) (by omega)), Real.log_two_gt_d9]
  exact (mul_le_mul_of_nonneg_left (expectedMakespan_fischerVockingFullyMixed_le (by omega))
    (mul_nonneg (by norm_num) (div_nonneg (by linarith) (Real.log_pos hlogm_gt1).le))).trans
    (by linarith [expectedMakespan_fischerVockingSegregated_ge hk])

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
  have hk_gt : (4800 * B + 1) ^ 2 < (k : ℝ) := by
    cast_linarith only [Nat.le_ceil ((4800 * B + 1) ^ 2),
      show ⌈(4800 * B + 1) ^ 2⌉₊ + 1 ≤ k from le_max_right 2 _]
  set x : ℝ := Real.log ((2 ^ (2 * k) : ℕ) : ℝ)
  have hx_ge_k : (k : ℝ) ≤ x := by
    rw [show x = 2 * (k : ℝ) * Real.log 2 by
      simp only [x, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Nat.cast_mul]]
    cast_nlinarith only [Real.log_two_gt_d9]
  have hx_gt1 : 1 < x := by cast_linarith only [hk2, hx_ge_k]
  have hlogx_lt : Real.log x < 2 * √x := by
    real_log [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < x))]
  have hratio_gt : (1 / 2 : ℝ) * √x < x / Real.log x := (lt_div_iff₀ (Real.log_pos hx_gt1)).mpr <|
    by nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ x), Real.sqrt_pos.mpr (by linarith : 0 < x)]
  have hsqrt_gt : 4800 * B + 1 < √x := by real_log [hk_gt.trans_le hx_ge_k, le_max_right C 0]
  exact ⟨k, by omega, isTotallyMixedNash_fischerVockingFullyMixed k,
    isMixedNash_fischerVockingSegregated (by omega),
    (mul_lt_mul_of_pos_right ((le_max_left C 0).trans_lt (by linarith))
      (by linarith [one_le_expectedMakespan_fischerVockingFullyMixed k])).trans_le
      (expectedMakespan_fischerVockingSegregated_ge_mul_fullyMixed hk2)⟩

end FischerVockingCounterexample

end Cslib.GameTheory.LoadBalancingGame
