/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.LoadBalancing.Basic
public import CslibFrontier.GameTheory.Strategic.Nash
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Tactic.SumRing

/-!
# Mixed Nash equilibria in selfish load-balancing games

This module formalizes mixed Nash equilibria and expected makespan in the Koutsoupias–Papadimitriou
load-balancing model ([KoutsoupiasPapadimitriou1999]; [Vocking2007]), building directly
on `Cslib.GameTheory.CostGame.IsMixedNash`, `IsTotallyMixedNash`, and `productWeight` from
`CslibFrontier.GameTheory.Strategic`.

## Main definitions

* `Cslib.GameTheory.LoadBalancingGame.expectedLoad`: the expected load
  `E[ℓ_j] = ∑ i, p i j * (weight i / speed j)` of machine `j` under a mixed strategy profile `p`.
* `Cslib.GameTheory.LoadBalancingGame.expectedMakespan`: the Koutsoupias–Papadimitriou social cost
  `E_{A ∼ p}[max_j ℓ_j(A)] = ∑ A, productWeight p A * makespan A` ([Vocking2007]).

## Main results

* `Cslib.GameTheory.LoadBalancingGame.deviationCost_toCostGame`,
  `Cslib.GameTheory.LoadBalancingGame.isMixedNash_iff` ([Vocking2007]): closed-form expected
  deviation cost `c_i^j = E[ℓ_j] + (1 - p_i^j) * w_i / s_j` and support characterization of mixed
  Nash equilibria.
* `Cslib.GameTheory.LoadBalancingGame.eq_of_isTotallyMixedNash` ([MavronicolasSpirakis2001];
  [Vocking2007]): uniqueness of totally mixed Nash equilibria when all job weights
  are strictly positive and `|ι| ≠ 1`.
* `Cslib.GameTheory.LoadBalancingGame.exists_isTotallyMixedNash_twoUnitRelated_iff`
  ([Vocking2007]): exact characterization and closed form for 2 unit jobs on 2
  machines of speeds `1` and `s > 0` (`1 / 2 < s < 2`, with `p_i^0 = (2 - s) / (s + 1)`).
* `Cslib.GameTheory.LoadBalancingGame.IsIdentical.expectedMakespan_le_three_halves_mul_optMakespan`
  ([KoutsoupiasPapadimitriou1999]): for `2` identical machines and any finite set of jobs, every
  mixed Nash equilibrium satisfies `expectedMakespan p ≤ (3 / 2) * optMakespan`.
* `Cslib.GameTheory.LoadBalancingGame.expectedMakespan_kpTwoUnitUniform`: exact tightness of `3/2`
  on 2 unit jobs and 2 identical machines under the uniform mixed equilibrium.

## References

* [KoutsoupiasPapadimitriou1999]
* [MavronicolasSpirakis2001]
* [Vocking2007]
-/

public section

namespace Cslib.GameTheory.LoadBalancingGame

open Finset

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M]

/-- The **expected load** of machine `j` under mixed strategy profile `p`:
`∑ i, p i j * (weight i / speed j)`. -/
@[expose] noncomputable def expectedLoad (G : LoadBalancingGame ι M) (p : ι → M → ℝ) (j : M) : ℝ :=
  ∑ i, p i j * (G.weight i / G.speed j)

/-- The **expected makespan** (Koutsoupias–Papadimitriou social cost, [Vocking2007]) under the
product distribution of mixed strategies `p`: `∑ A, productWeight p A * makespan A`. -/
@[expose] noncomputable def expectedMakespan [Nonempty M] (G : LoadBalancingGame ι M)
    (p : ι → M → ℝ) : ℝ :=
  ∑ A : ι → M, productWeight p A * G.makespan A

/-- Expected load equals the expectation of `G.load A j` under the product distribution. -/
theorem expectedLoad_eq_sum_productWeight (G : LoadBalancingGame ι M) {p : ι → M → ℝ}
    (hp : ∀ i, ∑ j, p i j = 1) (j : M) :
    G.expectedLoad p j = ∑ A : ι → M, productWeight p A * G.load A j := by
  simp only [expectedLoad, load, UnrelatedLoadBalancingGame.load, toUnrelated, sum_filter, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    simpa using (sum_productWeight_mul_apply (fun k _ => hp k)
      (fun m => if m = j then G.weight i / G.speed j else 0)).symm

omit [DecidableEq ι] [DecidableEq M] in
/-- Speed-weighted expected loads sum to the total job weight. -/
theorem sum_speed_mul_expectedLoad (G : LoadBalancingGame ι M) {p : ι → M → ℝ}
    (hp : ∀ i, ∑ j, p i j = 1) :
    ∑ j, G.speed j * G.expectedLoad p j = ∑ i, G.weight i := by
  simp only [expectedLoad, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by
    simp_rw [mul_left_comm (G.speed _) (p i _), mul_div_cancel₀ _ (G.speed_pos _).ne',
      ← sum_mul, hp i, one_mul]

omit [DecidableEq ι] [Fintype M] [DecidableEq M] in
/-- Expected loads are nonnegative whenever strategy weights on machine `j` are nonnegative. -/
theorem expectedLoad_nonneg (G : LoadBalancingGame ι M) {p : ι → M → ℝ}
    (j : M) (hp : ∀ i, 0 ≤ p i j) : 0 ≤ G.expectedLoad p j :=
  sum_nonneg fun i _ =>
    mul_nonneg (hp i) (div_nonneg (G.weight_nonneg i) (G.speed_pos j).le)

/-- Point-mass mixed profiles recover the deterministic makespan. -/
theorem expectedMakespan_single [Nonempty M] (G : LoadBalancingGame ι M) (A : ι → M) :
    G.expectedMakespan (fun i => Pi.single (A i) 1) = G.makespan A := by
  simp [expectedMakespan, productWeight_single]

/-- A uniform lower bound on `makespan A` yields the same lower bound on `expectedMakespan p`. -/
theorem le_expectedMakespan_of_forall [Nonempty M] (G : LoadBalancingGame ι M)
    {p : ι → M → ℝ} (hp : ∀ i, IsMixedStrategy (p i)) {c : ℝ}
    (hc : ∀ A : ι → M, c ≤ G.makespan A) :
    c ≤ G.expectedMakespan p := by
  rw [← one_mul c, ← sum_productWeight fun i => (hp i).sum_eq_one, sum_mul]
  exact sum_le_sum fun A _ =>
    mul_le_mul_of_nonneg_left (hc A) (productWeight_nonneg (fun i => (hp i).nonneg) A)

omit [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] in
/-- Markov-style expectation lower bound from a tail event `P`: if `w a ≥ 0`, `f a ≥ 0`,
`P a → c ≤ f a`, and `q ≤ ∑ a, if P a then w a else 0`, then `c * q ≤ ∑ a, w a * f a`. -/
theorem mul_le_sum_mul_of_tail_le {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P]
    {w f : α → ℝ} {c q : ℝ} (hc : 0 ≤ c) (hw : ∀ a, 0 ≤ w a) (hf : ∀ a, 0 ≤ f a)
    (hP : ∀ a, P a → c ≤ f a) (htail : q ≤ ∑ a, if P a then w a else 0) :
    c * q ≤ ∑ a, w a * f a :=
  (mul_le_mul_of_nonneg_left htail hc).trans <| by
    rw [mul_sum]
    exact sum_le_sum fun a _ => by
      split_ifs with ha
      · exact mul_comm c (w a) ▸ mul_le_mul_of_nonneg_left (hP a ha) (hw a)
      · exact (mul_zero c).trans_le (mul_nonneg (hw a) (hf a))

/-- When `optMakespan = 0`, every job has weight `0`, so every profile has zero expected makespan.
-/
theorem expectedMakespan_eq_zero_of_optMakespan_eq_zero [Nonempty M] (G : LoadBalancingGame ι M)
    (hopt0 : G.optMakespan = 0) (p : ι → M → ℝ) : G.expectedMakespan p = 0 := by
  simp [expectedMakespan, G.makespan_eq_zero_of_optMakespan_eq_zero hopt0]

/-- **Closed-form expected deviation cost** ([Vocking2007], §20.1.1, Eq. (20.1), p. 519): when
player `i` deviates to machine `j` against a profile `p` of probability vectors, its expected cost
is `expectedLoad p j + (1 - p i j) * (weight i / speed j)`. -/
theorem deviationCost_toCostGame (G : LoadBalancingGame ι M) {p : ι → M → ℝ}
    (hp : ∀ k, ∑ m, p k m = 1) (i : ι) (j : M) :
    G.toCostGame.deviationCost p i j =
      G.expectedLoad p j + (1 - p i j) * (G.weight i / G.speed j) := by
  rw [CostGame.deviationCost_def]
  have hcost (A : ι → M) : G.toCostGame.cost i (Function.update A i j) =
      G.weight i / G.speed j +
        ∑ k ∈ univ.erase i, if A k = j then G.weight k / G.speed j else 0 := by
    change G.load (Function.update A i j) (Function.update A i j i) = _
    rw [Function.update_self, load, UnrelatedLoadBalancingGame.load, sum_filter]
    simpa only [toUnrelated, eq_self, ite_true] using sum_apply_update_of_mem (mem_univ i)
      (fun k m => if m = j then G.weight k / G.speed j else 0) A j
  simp_rw [hcost, mul_add, sum_add_distrib, ← sum_mul, sum_productWeight hp, one_mul, mul_sum]
  rw [sum_comm]
  simp_rw [show ∀ k : ι, ∑ A : ι → M,
      productWeight p A * (if A k = j then G.weight k / G.speed j else 0) =
      p k j * (G.weight k / G.speed j) from fun k => by
    simpa using sum_productWeight_mul_apply (fun r _ => hp r) (fun m => if m = j then _ else 0),
    expectedLoad, ← add_sum_erase _ _ (mem_univ i)]
  ring

/-- **Mixed Nash characterization** ([Vocking2007], §20.1.1, Proposition 20.1, p. 519): a profile
`p` is a mixed Nash equilibrium of `G` if and only if each `p i` is a mixed strategy and for every
player `i` and machine `j` in the support of `p i`, no machine `k` has a strictly smaller expected
deviation cost `expectedLoad p k + (1 - p i k) * (weight i / speed k)`. -/
theorem isMixedNash_iff (G : LoadBalancingGame ι M) (p : ι → M → ℝ) :
    G.toCostGame.IsMixedNash p ↔
      (∀ i, IsMixedStrategy (p i)) ∧
      ∀ i j, 0 < p i j → ∀ k,
        G.expectedLoad p j + (1 - p i j) * (G.weight i / G.speed j) ≤
          G.expectedLoad p k + (1 - p i k) * (G.weight i / G.speed k) := by
  refine ⟨fun h => ⟨h.1, fun i j hj k => by
      simpa only [← h.deviationCost_eq_of_pos i hj,
        G.deviationCost_toCostGame fun m => (h.1 m).sum_eq_one] using h.2 i k⟩,
    fun ⟨hp, hsup⟩ => ⟨hp, fun i k => ?_⟩⟩
  have hp1 : ∀ r, ∑ m, p r m = 1 := fun r => (hp r).sum_eq_one
  rw [← G.toCostGame.sum_mul_deviationCost_eq_expectedCost p (hp1 i),
    ← one_mul (G.toCostGame.deviationCost p i k), ← hp1 i, sum_mul]
  exact sum_le_sum fun j _ => ((hp i).nonneg j).eq_or_lt.elim (fun h0 => by simp [← h0])
    fun hpos => mul_le_mul_of_nonneg_left
      (by simpa only [G.deviationCost_toCostGame hp1] using hsup i j hpos k) hpos.le

section TotallyMixedUniqueness

/-- On identical machines (`[Nonempty M]`), the uniform mixed strategy `1 / |M|` is a totally
mixed Nash equilibrium. -/
theorem IsIdentical.isTotallyMixedNash_uniform [Nonempty M] {G : LoadBalancingGame ι M}
    (hId : G.IsIdentical) :
    G.toCostGame.IsTotallyMixedNash (fun _ (_ : M) => 1 / (Fintype.card M : ℝ)) := by
  have hm_pos : (0 : ℝ) < (Fintype.card M : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hp1 : ∀ _ : ι, ∑ _ : M, (1 / (Fintype.card M : ℝ)) = 1 := fun _ => by
    rw [sum_const, card_univ, nsmul_eq_mul, one_div, mul_inv_cancel₀ hm_pos.ne']
  refine G.toCostGame.isTotallyMixedNash_iff.mpr
    ⟨fun _ _ => one_div_pos.mpr hm_pos, hp1, fun i a b => ?_⟩
  rw [G.deviationCost_toCostGame hp1 i a, G.deviationCost_toCostGame hp1 i b]
  simp [expectedLoad, hId a, hId b]

/-- **Uniqueness of totally mixed Nash equilibria** ([MavronicolasSpirakis2001]; [Vocking2007],
Exercise 20.5, p. 542): if every job has strictly positive weight and `|ι| ≠ 1`, then a uniformly
related load-balancing game admits at most one totally mixed Nash equilibrium.

(The hypothesis `|ι| ≠ 1` is necessary: a single positive-weight job on two identical machines has
a continuum of totally mixed Nash equilibria.) -/
theorem eq_of_isTotallyMixedNash (G : LoadBalancingGame ι M) (hw : ∀ i, 0 < G.weight i)
    (hn : Fintype.card ι ≠ 1) {p q : ι → M → ℝ}
    (hp : G.toCostGame.IsTotallyMixedNash p) (hq : G.toCostGame.IsTotallyMixedNash q) :
    p = q := by
  rcases isEmpty_or_nonempty M with hM | _
  · exact funext fun _ => funext hM.elim
  have heq_j {r : ι → M → ℝ} (hr : G.toCostGame.IsTotallyMixedNash r) (i : ι) (j : M) :
      G.speed j * G.toCostGame.expectedCost r i =
        G.speed j * G.expectedLoad r j + (1 - r i j) * G.weight i := by
    have hdev := hr.1.deviationCost_eq_of_pos i (hr.2 i j)
    rw [G.deviationCost_toCostGame (fun k => (hr.1.1 k).sum_eq_one) i j] at hdev
    rw [← hdev, mul_add, mul_left_comm, mul_div_cancel₀ _ (G.speed_pos j).ne']
  have hcost_eq {r : ι → M → ℝ} (hr : G.toCostGame.IsTotallyMixedNash r) (i : ι) :
      (∑ j : M, G.speed j) * G.toCostGame.expectedCost r i =
        (∑ k, G.weight k) + ((Fintype.card M : ℝ) - 1) * G.weight i := by
    have hr1 : ∀ k, ∑ m, r k m = 1 := fun k => (hr.1.1 k).sum_eq_one
    rw [sum_mul, ← G.sum_speed_mul_expectedLoad hr1, ← hr1 i]
    sum_ring [heq_j hr i, sub_mul]
  have hdiff (i : ι) (j : M) :
      (p i j - q i j) * G.weight i = G.speed j * (G.expectedLoad p j - G.expectedLoad q j) := by
    have hCi := mul_left_cancel₀ (sum_pos (fun j _ => G.speed_pos j) univ_nonempty).ne'
      ((hcost_eq hp i).trans (hcost_eq hq i).symm)
    linarith [heq_j hp i j, heq_j hq i j, congrArg (G.speed j * ·) hCi]
  have hload_eq (j : M) : G.expectedLoad p j = G.expectedLoad q j := by
    have hsum : ∑ i : ι, (p i j - q i j) * G.weight i =
        G.speed j * (G.expectedLoad p j - G.expectedLoad q j) := by
      simp only [expectedLoad, mul_sub, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by field_simp [(G.speed_pos j).ne']
    simp_rw [hdiff _ j, sum_const, card_univ, nsmul_eq_mul] at hsum
    have h1 := (mul_eq_zero.mp (show ((Fintype.card ι : ℝ) - 1) *
        (G.speed j * (G.expectedLoad p j - G.expectedLoad q j)) = 0 by linarith)).resolve_left
      (sub_ne_zero.mpr (mod_cast hn))
    linarith [(mul_eq_zero.mp h1).resolve_left (G.speed_pos j).ne']
  funext i j
  linarith [(mul_eq_zero.mp ((hdiff i j).trans (by simp [hload_eq j]))).resolve_right (hw i).ne']

end TotallyMixedUniqueness

section TwoUnitRelated

/-- Two unit-weight jobs on two machines of speeds `1` and `s > 0` ([Vocking2007]). -/
@[expose] def twoUnitRelated (s : ℝ) (hs : 0 < s) : LoadBalancingGame (Fin 2) (Fin 2) where
  weight _ := 1
  speed := ![1, s]
  weight_nonneg _ := zero_le_one
  speed_pos j := by
    fin_cases j
    · exact zero_lt_one
    · exact hs

private theorem isTotallyMixedNash_twoUnitRelated_profile {s : ℝ} (hs : 0 < s)
    (hs1 : 1 / 2 < s) (hs2 : s < 2) :
    (twoUnitRelated s hs).toCostGame.IsTotallyMixedNash
      (fun _ => ![(2 - s) / (s + 1), (2 * s - 1) / (s + 1)]) := by
  have hpos_sp : 0 < s + 1 := by linarith
  have hp1 : ∀ _ : Fin 2,
      ∑ m : Fin 2, (![(2 - s) / (s + 1), (2 * s - 1) / (s + 1)] : Fin 2 → ℝ) m = 1 := fun _ => by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    field_simp [hpos_sp.ne']
    ring
  refine (twoUnitRelated s hs).toCostGame.isTotallyMixedNash_iff.mpr
    ⟨fun _ j => by fin_cases j <;> exact div_pos (by linarith) hpos_sp, hp1, fun i a b => ?_⟩
  rw [(twoUnitRelated s hs).deviationCost_toCostGame hp1,
    (twoUnitRelated s hs).deviationCost_toCostGame hp1]
  fin_cases a <;> fin_cases b <;>
    simp only [expectedLoad, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      twoUnitRelated, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      div_one, mul_one] <;>
    field_simp [hs.ne', hpos_sp.ne'] <;> ring

/-- **Two unit jobs on two related machines** ([Vocking2007], Exercise 20.4(a)–(b), p. 542): a
totally mixed Nash equilibrium exists if and only if `1 / 2 < s < 2`, in which case it is uniquely
given by `p i 0 = (2 - s) / (s + 1)` and `p i 1 = (2 * s - 1) / (s + 1)`. -/
theorem exists_isTotallyMixedNash_twoUnitRelated_iff {s : ℝ} (hs : 0 < s) :
    (∃ p, (twoUnitRelated s hs).toCostGame.IsTotallyMixedNash p) ↔ 1 / 2 < s ∧ s < 2 := by
  refine ⟨fun ⟨p, hp⟩ => ?_,
    fun ⟨hs1, hs2⟩ => ⟨_, isTotallyMixedNash_twoUnitRelated_profile hs hs1 hs2⟩⟩
  have hp1 (i : Fin 2) : p i 0 + p i 1 = 1 := by
    simpa only [Fin.sum_univ_two] using (hp.1.1 i).sum_eq_one
  have hdev (i : Fin 2) : s * (p 0 0 + p 1 0 + (1 - p i 0)) = p 0 1 + p 1 1 + (1 - p i 1) := by
    have h := ((twoUnitRelated s hs).toCostGame.isTotallyMixedNash_iff.mp hp).2.2 i 0 1
    rw [(twoUnitRelated s hs).deviationCost_toCostGame (fun k => (hp.1.1 k).sum_eq_one),
      (twoUnitRelated s hs).deviationCost_toCostGame (fun k => (hp.1.1 k).sum_eq_one)] at h
    simp only [expectedLoad, Fin.sum_univ_two, twoUnitRelated, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, div_one, mul_one] at h
    field_simp [hs.ne'] at h
    linarith
  have : p 0 0 * (s + 1) = 2 - s := by nlinarith [hdev 0, hdev 1, hp1 0, hp1 1]
  exact ⟨by nlinarith [hp1 0, hp.2 0 1], by nlinarith [hp.2 0 0]⟩

/-- Closed form of the unique totally mixed Nash equilibrium of `twoUnitRelated s hs` for
`1 / 2 < s < 2` ([Vocking2007]). -/
theorem isTotallyMixedNash_twoUnitRelated_eq {s : ℝ} (hs : 0 < s) (hs1 : 1 / 2 < s) (hs2 : s < 2)
    {p : Fin 2 → Fin 2 → ℝ} (hp : (twoUnitRelated s hs).toCostGame.IsTotallyMixedNash p)
    (i : Fin 2) :
    p i 0 = (2 - s) / (s + 1) ∧ p i 1 = (2 * s - 1) / (s + 1) := by
  rw [(twoUnitRelated s hs).eq_of_isTotallyMixedNash (fun _ => zero_lt_one) (by decide) hp
    (isTotallyMixedNash_twoUnitRelated_profile hs hs1 hs2)]
  simp

end TwoUnitRelated

section KoutsoupiasPapadimitriouTwoMachine

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Koutsoupias–Papadimitriou mixed price of anarchy for two identical machines**
([KoutsoupiasPapadimitriou1999]): for `2` identical machines and any finite set of jobs with
nonnegative weights, every mixed Nash equilibrium `p` satisfies
`expectedMakespan p ≤ (3 / 2) * optMakespan`. -/
theorem IsIdentical.expectedMakespan_le_three_halves_mul_optMakespan
    {G : LoadBalancingGame ι (Fin 2)} (hId : G.IsIdentical) {p : ι → Fin 2 → ℝ}
    (hp : G.toCostGame.IsMixedNash p) :
    G.expectedMakespan p ≤ (3 / 2 : ℝ) * G.optMakespan := by
  have hp1 (i : ι) : ∑ j, p i j = 1 := (hp.1 i).sum_eq_one
  set W : ℝ := ∑ i, G.weight i
  have hW_le : W ≤ 2 * G.optMakespan := by
    simpa only [Fintype.card_fin, Nat.cast_ofNat] using hId.sum_weight_le_card_mul_optMakespan
  let heaviest : (ι → Fin 2) → Fin 2 := fun A => if G.load A 1 ≤ G.load A 0 then 0 else 1
  have hms_eq (A : ι → Fin 2) : G.makespan A = G.load A (heaviest A) :=
    le_antisymm ((G.makespan_le_iff A).mpr fun j => by
      fin_cases j <;>
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, heaviest]; split_ifs <;> linarith))
      (G.load_le_makespan A (heaviest A))
  let q : ι → ℝ := fun i => ∑ A : ι → Fin 2, productWeight p A * if A i = heaviest A then 1 else 0
  have hq_le1 (i : ι) : q i ≤ 1 := (sum_le_sum fun A _ => mul_le_of_le_one_right
    (productWeight_nonneg (fun r => (hp.1 r).nonneg) A) (by split_ifs <;> norm_num)).trans_eq
    (sum_productWeight hp1)
  have hEM_eq : G.expectedMakespan p = ∑ i, q i * G.weight i := by
    have hA (A : ι → Fin 2) :
        G.makespan A = ∑ i : ι, if A i = heaviest A then G.weight i else 0 := by
      rw [hms_eq A, G.load_eq_sum_div, hId _, div_one, sum_filter]
    sum_ring [expectedMakespan, q, hA, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
  by_cases hall : ∀ i, q i ≤ 3 / 4
  · have := (sum_le_sum (s := univ) fun i _ =>
      mul_le_mul_of_nonneg_right (hall i) (G.weight_nonneg i)).trans_eq (mul_sum ..).symm
    linarith
  · push Not at hall
    obtain ⟨i, hqi⟩ := hall
    have hEc_le : G.toCostGame.expectedCost p i ≤ (W + G.weight i) / 2 := by
      have h0 := hp.2 i 0
      have h1 := hp.2 i 1
      simp only [G.deviationCost_toCostGame hp1, hId _, div_one] at h0 h1
      linarith [show G.expectedLoad p 0 + G.expectedLoad p 1 = W by
          simpa only [Fin.sum_univ_two, hId _, one_mul] using G.sum_speed_mul_expectedLoad hp1,
        congrArg (· * G.weight i) ((Fin.sum_univ_two (p i)).symm.trans (hp1 i))]
    have hgap : G.expectedMakespan p - G.toCostGame.expectedCost p i ≤
        (1 - q i) * (W - 2 * G.weight i) := by
      have h1q : ∑ A : ι → Fin 2,
          productWeight p A * (if A i = heaviest A then (0 : ℝ) else 1) = 1 - q i := by
        rw [eq_sub_iff_add_eq]
        simpa only [q, ← sum_add_distrib, ← mul_add, ite_add_ite, zero_add, add_zero, ite_self,
          mul_one] using sum_productWeight hp1
      rw [expectedMakespan, CostGame.expectedCost_def, ← sum_sub_distrib, ← h1q, sum_mul]
      refine sum_le_sum fun A _ => ?_
      rw [← mul_sub, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (productWeight_nonneg (fun r => (hp.1 r).nonneg) A)
      rw [hms_eq A]
      change G.load A (heaviest A) - G.load A (A i) ≤ _
      split_ifs with hAi
      · simp [hAi]
      · have htot : G.load A (heaviest A) + G.load A (A i) = W := by
          have h : G.load A 0 + G.load A 1 = W := by
            simpa only [Fin.sum_univ_two] using hId.sum_load A
          generalize heaviest A = m, A i = a at hAi ⊢
          fin_cases m <;> fin_cases a <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hAi ⊢ <;>
            first | contradiction | linarith
        linarith [show G.weight i ≤ G.load A (A i) by
          simpa only [hId _, div_one] using G.weight_div_speed_le_load A i]
    nlinarith [hId.weight_le_optMakespan i, hq_le1 i]

/-- **Tightness witness for Koutsoupias–Papadimitriou `3 / 2`** ([KoutsoupiasPapadimitriou1999]):
two unit-weight jobs on two identical machines. -/
@[expose] def kpTwoUnit : LoadBalancingGame (Fin 2) (Fin 2) :=
  LoadBalancingGame.identical (fun _ => 1) (fun _ => zero_le_one)

/-- The uniform mixed strategy profile `(1/2, 1/2)` for `kpTwoUnit`. -/
@[expose] noncomputable def kpTwoUnitUniform : Fin 2 → Fin 2 → ℝ :=
  fun _ _ => 1 / 2

theorem isMixedNash_kpTwoUnitUniform : kpTwoUnit.toCostGame.IsMixedNash kpTwoUnitUniform :=
  (show kpTwoUnitUniform = fun _ _ => (1 : ℝ) / Fintype.card (Fin 2) from
    funext fun _ => funext fun _ => by simp [kpTwoUnitUniform]) ▸
  (isIdentical_identical (ι := Fin 2) (M := Fin 2) (fun _ => 1)
    (fun _ => zero_le_one)).isTotallyMixedNash_uniform.1

theorem optMakespan_kpTwoUnit : kpTwoUnit.optMakespan = 1 := by
  refine le_antisymm ((kpTwoUnit.optMakespan_le id).trans ((kpTwoUnit.makespan_le_iff id).mpr
    fun j => ?_)) ?_
  · rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fin.sum_univ_two]
    fin_cases j <;> simp [kpTwoUnit, identical]
  · simpa [kpTwoUnit, identical] using
      (isIdentical_identical (M := Fin 2) _ (fun _ => zero_le_one)).weight_le_optMakespan 0

/-- The uniform mixed Nash equilibrium on two unit jobs and two identical machines achieves
expected makespan `(3 / 2) * optMakespan` ([KoutsoupiasPapadimitriou1999]). -/
theorem expectedMakespan_kpTwoUnitUniform :
    kpTwoUnit.expectedMakespan kpTwoUnitUniform = (3 / 2 : ℝ) * kpTwoUnit.optMakespan := by
  rw [optMakespan_kpTwoUnit, mul_one, expectedMakespan, ← (finTwoArrowEquiv (Fin 2)).symm.sum_comp,
    Fintype.sum_prod_type]
  have hms (A : Fin 2 → Fin 2) :
      kpTwoUnit.makespan A = max (kpTwoUnit.load A 0) (kpTwoUnit.load A 1) :=
    le_antisymm ((kpTwoUnit.makespan_le_iff A).mpr fun j => by fin_cases j <;> simp)
      (max_le (kpTwoUnit.load_le_makespan A 0) (kpTwoUnit.load_le_makespan A 1))
  simp_rw [hms]
  simp only [productWeight_def, LoadBalancingGame.load_eq_sum_div, sum_filter,
    Fin.sum_univ_two, Fin.prod_univ_two, kpTwoUnit, kpTwoUnitUniform, identical,
    finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    div_one, ↓reduceIte, Fin.reduceEq]
  norm_num

end KoutsoupiasPapadimitriouTwoMachine

end Cslib.GameTheory.LoadBalancingGame
