/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.LoadBalancing.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CslibFrontier.Foundations.Analysis.SpecialFunctions.LogDivLogLog
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog

/-!
# Pure Nash price of anarchy for selfish load balancing

This module proves exact and asymptotic pure Nash price-of-anarchy bounds across the three machine
models of selfish load balancing ([Vocking2007]):

1. **Identical machines** ([FinnHorowitz1979]; [Vocking2007]):
   * Every pure Nash equilibrium `A` on `m ≥ 1` identical machines satisfies
     `makespan A ≤ (2m / (m + 1)) * optMakespan` (`IsIdentical.makespan_le_of_isPureNash`), and
     strictly `< 2 * optMakespan` whenever `0 < optMakespan`.
   * For `m = 2`, this gives `makespan A ≤ (4 / 3) * optMakespan`.
   * The `2m / (m + 1)` bound is **exact for every `m ≥ 1`**: `finnHorowitzTight m` is an explicit
     `2m`-job, `m`-machine identical instance with pure Nash equilibrium `finnHorowitzTightNE m`
     attaining `makespan = (2m / (m + 1)) * optMakespan`.
   * For `3` jobs on `2` identical machines, every pure Nash equilibrium is optimal
     (`IsIdentical.makespan_eq_opt_of_three_jobs_two_machines`, [Vocking2007]).
   * If every job has weight at most `B`, then `makespan A ≤ optMakespan + (1 - 1 / m) * B`
     ([Vocking2007]).
2. **Two uniformly related machines** ([Vocking2007], generalized to arbitrary job
   counts):
   * Every pure Nash equilibrium on `2` uniformly related machines (with any finite number of jobs)
     satisfies `makespan A ≤ ((1 + √5) / 2) * optMakespan`
     (`makespan_le_goldenRatio_mul_optMakespan`).
   * `goldenRatioTight` attains exact equality `((1 + √5) / 2) * optMakespan`.
3. **General uniformly related machines** ([CzumajVocking2002]; [Vocking2007]):
   * Speed-prefix cardinality inequality `(k + 1) * #(L_{k+1}) ≤ #(L_k)`
     (`card_speedPrefix_ge`).
   * Factorial bound: if `(c + 1) * optMakespan ≤ makespan A` (with `0 < optMakespan`), then
     `c! ≤ |M|` (`factorial_le_card_of_makespan_ge`).
   * Explicit `O(log m / log log m)` bound: for `3 ≤ |M|`,
     `makespan A ≤ (4 * log |M| / log (log |M|) + 3) * optMakespan`
     (`makespan_le_log_div_log_log_mul_optMakespan`).
4. **Unrelated machines**:
   * Pure price of anarchy is unbounded even for `2` jobs on `2` machines: for every `K ≥ 1`,
     `unrelatedTight K` has a pure Nash equilibrium with makespan `K * optMakespan`
     (`UnrelatedLoadBalancingGame.exists_isPureNash_makespan_eq_mul_optMakespan`).

## Main results

* `Cslib.GameTheory.LoadBalancingGame.IsIdentical.makespan_le_of_isPureNash` ([FinnHorowitz1979];
  [Vocking2007])
* `Cslib.GameTheory.LoadBalancingGame.makespan_finnHorowitzTightNE` ([Vocking2007])
* `Cslib.GameTheory.LoadBalancingGame.IsIdentical.makespan_eq_opt_of_three_jobs_two_machines`
  ([Vocking2007])
* `Cslib.GameTheory.LoadBalancingGame.IsIdentical.makespan_le_optMakespan_add_of_weight_le`
  ([Vocking2007])
* `Cslib.GameTheory.LoadBalancingGame.makespan_le_goldenRatio_mul_optMakespan`,
  `Cslib.GameTheory.LoadBalancingGame.makespan_goldenRatioTightNE` ([Vocking2007])
* `Cslib.GameTheory.LoadBalancingGame.factorial_le_card_of_makespan_ge`,
  `Cslib.GameTheory.LoadBalancingGame.makespan_le_log_div_log_log_mul_optMakespan`
  ([CzumajVocking2002]; [Vocking2007])
* `Cslib.GameTheory.UnrelatedLoadBalancingGame.exists_isPureNash_makespan_eq_mul_optMakespan`

## References

* [CzumajVocking2002]
* [FinnHorowitz1979]
* [Vocking2007]
-/

public section

namespace Cslib.GameTheory

open Finset

namespace LoadBalancingGame

section IdenticalPurePoA

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Nonempty M]

private theorem IsIdentical.card_mul_load_sub_le_card_mul_optMakespan
    {G : LoadBalancingGame ι M} (hId : G.IsIdentical) {A : ι → M}
    (hA : G.toCostGame.IsPureNash A) {i₀ : ι} {jstar : M} (hAi₀ : A i₀ = jstar) :
    (Fintype.card M : ℝ) * G.load A jstar - ((Fintype.card M : ℝ) - 1) * G.weight i₀ ≤
      (Fintype.card M : ℝ) * G.optMakespan := by
  have hrest : ((Fintype.card M : ℝ) - 1) * (G.load A jstar - G.weight i₀) ≤
      ∑ k ∈ univ.erase jstar, G.load A k := by
    rw [← Nat.cast_one, ← Nat.cast_sub Fintype.card_pos, ← card_univ,
      ← card_erase_of_mem (mem_univ jstar), ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun k hk => by
      have hne := (G.isPureNash_iff A).mp hA i₀ k (hAi₀.symm ▸ ne_of_mem_erase hk)
      rw [hAi₀, hId k, div_one] at hne
      linarith
  have hsum := hId.sum_weight_le_card_mul_optMakespan
  rw [← hId.sum_load A, ← add_sum_erase _ _ (mem_univ jstar)] at hsum
  linarith

omit [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Nonempty M] in
private theorem exists_min_weight_of_two_le_card {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {S : Finset ι} (hcard : 2 ≤ #S) :
    ∃ i₀ ∈ S, 2 * w i₀ ≤ ∑ i ∈ S, w i := by
  obtain ⟨i₀, hi₀, hmin⟩ := exists_min_image S w (card_pos.mp (by omega))
  refine ⟨i₀, hi₀, le_trans ?_ (sum_le_sum hmin)⟩
  rw [sum_const, nsmul_eq_mul]
  cast_nlinarith [hw i₀]

/-- **Identical-machine pure price of anarchy** ([FinnHorowitz1979]; [Vocking2007], §20.2.1,
Theorem 20.5, pp. 522–523): every pure Nash equilibrium `A` on `m = |M| ≥ 1` identical machines
satisfies `makespan A ≤ (2 * m / (m + 1)) * optMakespan` (equivalently
`(2 - 2 / (m + 1)) * optMakespan`). -/
theorem IsIdentical.makespan_le_of_isPureNash {G : LoadBalancingGame ι M} (hId : G.IsIdentical)
    {A : ι → M} (hA : G.toCostGame.IsPureNash A) :
    G.makespan A ≤
      (2 * (Fintype.card M : ℝ) / ((Fintype.card M : ℝ) + 1)) * G.optMakespan := by
  have hm_ge1 : (1 : ℝ) ≤ Fintype.card M := Nat.one_le_cast.mpr Fintype.card_pos
  obtain ⟨jstar, hjstar⟩ := G.exists_load_eq_makespan A
  set S : Finset ι := univ.filter fun i => A i = jstar
  have hload_S : G.load A jstar = ∑ i ∈ S, G.weight i := by
    rw [G.load_eq_sum_div, hId jstar, div_one]
  rw [← hjstar]
  by_cases hcard : 2 ≤ #S
  · obtain ⟨i₀, hi₀S, h2w⟩ := exists_min_weight_of_two_le_card G.weight_nonneg hcard
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
    nlinarith [hId.card_mul_load_sub_le_card_mul_optMakespan hA (mem_filter.mp hi₀S).2]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : #S ≤ 1) with h0 | h1
    · rw [hload_S, card_eq_zero.mp h0, sum_empty]
      exact mul_nonneg (by positivity) G.optMakespan_nonneg
    · obtain ⟨i₀, hi₀⟩ := card_eq_one.mp h1
      rw [hload_S, hi₀, sum_singleton]
      nlinarith [hId.weight_le_optMakespan i₀, G.optMakespan_nonneg,
        (le_div_iff₀ (by linarith : (0 : ℝ) < (Fintype.card M : ℝ) + 1)).mpr
          (by linarith : 1 * ((Fintype.card M : ℝ) + 1) ≤ 2 * (Fintype.card M : ℝ))]

/-- Strict `< 2` bound for arbitrary `m` identical machines when `optMakespan > 0`. -/
theorem IsIdentical.makespan_lt_two_mul_of_isPureNash {G : LoadBalancingGame ι M}
    (hId : G.IsIdentical) {A : ι → M} (hA : G.toCostGame.IsPureNash A)
    (hopt : 0 < G.optMakespan) :
    G.makespan A < 2 * G.optMakespan := by
  have hm_pos : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  exact (hId.makespan_le_of_isPureNash hA).trans_lt <|
    mul_lt_mul_of_pos_right ((div_lt_iff₀ (by linarith)).mpr (by linarith)) hopt

/-- Special case `m = 2` identical machines: `makespan A ≤ (4 / 3) * optMakespan`. -/
theorem IsIdentical.makespan_le_four_thirds_of_isPureNash {G : LoadBalancingGame ι (Fin 2)}
    (hId : G.IsIdentical) {A : ι → Fin 2} (hA : G.toCostGame.IsPureNash A) :
    G.makespan A ≤ 4 / 3 * G.optMakespan := by
  have h := hId.makespan_le_of_isPureNash hA
  rw [Fintype.card_fin] at h
  linarith

/-- **Tightness witness family for Finn–Horowitz** ([FinnHorowitz1979]; [Vocking2007]):
for every `m ≥ 1`, `2m` jobs indexed by `Bool × Fin m` on `m` identical machines.
Machine `0` receives two jobs of weight `m` in the Nash equilibrium, while each machine `k ≠ 0`
receives jobs of weights `k` and `m - k`. -/
@[expose] def finnHorowitzTight (m : ℕ) : LoadBalancingGame (Bool × Fin m) (Fin m) :=
  LoadBalancingGame.identical
    (fun p => if p.2.val = 0 then (m : ℝ) else if p.1 then ((m - p.2.val : ℕ) : ℝ) else p.2.val)
    (fun p => by split_ifs <;> positivity)

/-- The worst-case pure Nash equilibrium on `finnHorowitzTight m`: job `(b, k)` goes to machine
`k`. -/
@[expose] def finnHorowitzTightNE (m : ℕ) : Bool × Fin m → Fin m :=
  fun p => p.2

private theorem isIdentical_finnHorowitzTight (m : ℕ) : (finnHorowitzTight m).IsIdentical :=
  fun _ => rfl

private theorem load_finnHorowitzTightNE (m : ℕ) (j : Fin m) :
    (finnHorowitzTight m).load (finnHorowitzTightNE m) j =
      if j.val = 0 then 2 * (m : ℝ) else (m : ℝ) := by
  rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [finnHorowitzTight, finnHorowitzTightNE, identical, div_one, sum_ite_eq', mem_univ,
    ↓reduceIte, Bool.false_eq_true]
  split_ifs with hj
  · ring
  · rw [Nat.cast_sub j.isLt.le]
    ring

theorem isPureNash_finnHorowitzTightNE (m : ℕ) :
    (finnHorowitzTight m).toCostGame.IsPureNash (finnHorowitzTightNE m) := by
  refine ((finnHorowitzTight m).isPureNash_iff _).mpr fun ⟨b, j⟩ k hk => ?_
  rw [finnHorowitzTightNE] at hk ⊢
  rw [load_finnHorowitzTightNE m j, load_finnHorowitzTightNE m k]
  simp only [finnHorowitzTight, identical, div_one]
  split_ifs with hj hk0
  · exact absurd (Fin.ext (hk0.trans hj.symm)) hk
  · linarith
  all_goals cast_linarith

theorem makespan_finnHorowitzTightNE (m : ℕ) [NeZero m] :
    (finnHorowitzTight m).makespan (finnHorowitzTightNE m) = 2 * (m : ℝ) :=
  le_antisymm (((finnHorowitzTight m).makespan_le_iff _).mpr fun j => by
    rw [load_finnHorowitzTightNE m j]
    split_ifs <;> cast_linarith)
    (by simpa only [load_finnHorowitzTightNE, Fin.val_zero, ↓reduceIte] using
      (finnHorowitzTight m).load_le_makespan (finnHorowitzTightNE m) 0)

theorem optMakespan_finnHorowitzTight (m : ℕ) [NeZero m] :
    (finnHorowitzTight m).optMakespan = (m : ℝ) + 1 := by
  have hm_pos : 0 < m := NeZero.pos m
  let Aopt : Bool × Fin m → Fin m := fun p => if p.1 then p.2 + 1 else p.2
  have hload_opt (j : Fin m) : (finnHorowitzTight m).load Aopt j = (m : ℝ) + 1 := by
    rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Aopt, Bool.false_eq_true, ↓reduceIte, finnHorowitzTight, identical, div_one,
      sum_ite_eq', mem_univ]
    simp_rw [show ∀ k : Fin m, (k + 1 = j) ↔ k = j - 1 from fun _ => eq_sub_iff_add_eq.symm]
    simp only [sum_ite_eq', mem_univ, ↓reduceIte]
    have hsub : (j - 1).val = if j.val = 0 then m - 1 else j.val - 1 := by
      rcases eq_or_ne j 0 with rfl | hj0
      · cases m with | zero => omega | succ m' => cases m' <;> simp [Fin.val_neg']
      · simp [Fin.val_sub_one_of_ne_zero hj0, hj0]
    suffices ((if (j - 1).val = 0 then m else m - (j - 1).val) +
        (if j.val = 0 then m else j.val) : ℕ) = m + 1 by
      simpa only [Nat.cast_add, Nat.cast_ite, Nat.cast_one] using congrArg ((↑) : ℕ → ℝ) this
    rw [hsub]
    split_ifs <;> have := j.isLt <;> omega
  refine le_antisymm (((finnHorowitzTight m).optMakespan_le Aopt).trans
      (((finnHorowitzTight m).makespan_le_iff Aopt).mpr fun j => (hload_opt j).le)) ?_
  have hvol := (isIdentical_finnHorowitzTight m).sum_weight_le_card_mul_optMakespan
  rw [← (isIdentical_finnHorowitzTight m).sum_load Aopt] at hvol
  simp only [hload_opt, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hvol
  nlinarith [(Nat.cast_pos.mpr hm_pos : (0 : ℝ) < m)]

/-- **Tightness of the `2m / (m + 1)` pure price of anarchy** ([FinnHorowitz1979]; [Vocking2007],
§20.2.1 & Exercise 20.2, pp. 523, 542): for every `m ≥ 1`, `finnHorowitzTightNE m` attains exact
equality. -/
theorem makespan_finnHorowitzTightNE_eq_ratio (m : ℕ) [NeZero m] :
    (finnHorowitzTight m).makespan (finnHorowitzTightNE m) =
      (2 * (m : ℝ) / ((m : ℝ) + 1)) * (finnHorowitzTight m).optMakespan := by
  rw [makespan_finnHorowitzTightNE, optMakespan_finnHorowitzTight]
  field_simp

/-- **Three jobs on two identical machines** ([Vocking2007], Exercise 20.1, p. 542): every pure
Nash equilibrium of `3` jobs on `2` identical machines is makespan-optimal. -/
theorem IsIdentical.makespan_eq_opt_of_three_jobs_two_machines
    {G : LoadBalancingGame (Fin 3) (Fin 2)} (hId : G.IsIdentical) {A : Fin 3 → Fin 2}
    (hA : G.toCostGame.IsPureNash A) :
    G.makespan A = G.optMakespan := by
  refine le_antisymm ?_ (G.optMakespan_le A)
  obtain ⟨τ, hτ⟩ := G.exists_makespan_eq_optMakespan
  rw [← hτ]
  have hload (B : Fin 3 → Fin 2) (j : Fin 2) :
      G.load B j = ∑ i : Fin 3, if B i = j then G.weight i else 0 := by
    rw [G.load_eq_sum_div, hId j, div_one, sum_filter]
  have hw (i : Fin 3) : G.weight i ≤ G.makespan τ := by
    simpa only [hId _, div_one] using G.weight_div_speed_le_makespan τ i
  have hτ0 := G.load_le_makespan τ 0
  have hτ1 := G.load_le_makespan τ 1
  simp only [hload, Fin.sum_univ_three] at hτ0 hτ1
  have hτ_pair : G.weight 0 + G.weight 1 ≤ G.makespan τ ∨
      G.weight 0 + G.weight 2 ≤ G.makespan τ ∨ G.weight 1 + G.weight 2 ≤ G.makespan τ := by
    generalize τ 0 = t0, τ 1 = t1, τ 2 = t2 at hτ0 hτ1
    fin_cases t0 <;> fin_cases t1 <;> fin_cases t2 <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, ↓reduceIte, Fin.reduceEq] at hτ0 hτ1 <;>
      first
      | exact .inl (by linarith [G.weight_nonneg 2])
      | exact .inr (.inl (by linarith [G.weight_nonneg 1]))
      | exact .inr (.inr (by linarith [G.weight_nonneg 0]))
  have hNE0 := G.isPureNash_load_le hA 0 (1 - A 0)
  have hNE1 := G.isPureNash_load_le hA 1 (1 - A 1)
  have hNE2 := G.isPureNash_load_le hA 2 (1 - A 2)
  refine (G.makespan_le_iff A).mpr fun j => ?_
  simp only [hId _, div_one, hload, Fin.sum_univ_three] at hNE0 hNE1 hNE2 ⊢
  generalize A 0 = a0, A 1 = a1, A 2 = a2 at hNE0 hNE1 hNE2 ⊢
  fin_cases j <;> fin_cases a0 <;> fin_cases a1 <;> fin_cases a2 <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, sub_zero, sub_self, ↓reduceIte,
      Fin.reduceEq] at hNE0 hNE1 hNE2 ⊢ <;>
    rcases hτ_pair with h | h | h <;>
    linarith [hw 0, hw 1, hw 2, G.weight_nonneg 0, G.weight_nonneg 1, G.weight_nonneg 2]

/-- **Small-job pure Nash bound on identical machines** ([Vocking2007], Exercise 20.6(a), p. 542):
if every job has weight at most `B`, then every pure Nash equilibrium `A` satisfies
`makespan A ≤ optMakespan + (1 - 1 / |M|) * B`. In particular, if `weight i ≤ α * optMakespan`
with `0 < α` and `0 < optMakespan`, then `makespan A < (1 + α) * optMakespan`. -/
theorem IsIdentical.makespan_le_optMakespan_add_of_weight_le {G : LoadBalancingGame ι M}
    (hId : G.IsIdentical) {A : ι → M} (hA : G.toCostGame.IsPureNash A) {B : ℝ}
    (hB : 0 ≤ B) (hw : ∀ i, G.weight i ≤ B) :
    G.makespan A ≤ G.optMakespan + (1 - 1 / (Fintype.card M : ℝ)) * B := by
  have hm_pos : (0 : ℝ) < Fintype.card M := Nat.cast_pos.mpr Fintype.card_pos
  obtain ⟨jstar, hjstar⟩ := G.exists_load_eq_makespan A
  rw [← hjstar]
  rcases (univ.filter fun i => A i = jstar).eq_empty_or_nonempty with hS0 | ⟨i₀, hi₀⟩
  · rw [G.load_eq_sum_div, hS0, sum_empty, zero_div]
    nlinarith [G.optMakespan_nonneg, (div_le_one hm_pos).mpr (Nat.one_le_cast.mpr Fintype.card_pos)]
  · nlinarith [hw i₀, hId.card_mul_load_sub_le_card_mul_optMakespan hA (mem_filter.mp hi₀).2,
      (Nat.one_le_cast.mpr Fintype.card_pos : (1 : ℝ) ≤ Fintype.card M),
      show (Fintype.card M : ℝ) * ((1 - 1 / (Fintype.card M : ℝ)) * B) =
        ((Fintype.card M : ℝ) - 1) * B by field_simp]

end IdenticalPurePoA

section TwoRelatedGoldenRatio

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Two uniformly related machines: golden-ratio pure price of anarchy** ([Vocking2007],
Exercise 20.3(b), p. 542, proved here for an arbitrary finite number of jobs): every pure Nash
equilibrium `A` on `2` uniformly related machines satisfies
`makespan A ≤ ((1 + √5) / 2) * optMakespan`. -/
theorem makespan_le_goldenRatio_mul_optMakespan (G : LoadBalancingGame ι (Fin 2)) {A : ι → Fin 2}
    (hA : G.toCostGame.IsPureNash A) :
    G.makespan A ≤ ((1 + √5) / 2) * G.optMakespan := by
  set φ : ℝ := (1 + √5) / 2
  have hsq5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_gt : (3 / 2 : ℝ) < φ := by simp only [φ]; nlinarith [Real.sqrt_nonneg 5]
  have hφ_sq : φ ^ 2 = φ + 1 := by simp only [φ]; nlinarith
  obtain ⟨Aopt, hAopt⟩ := G.exists_makespan_eq_optMakespan
  obtain ⟨jstar, hjstar⟩ := G.exists_load_eq_makespan A
  let jother : Fin 2 := 1 - jstar
  have hjne : jother ≠ jstar := by fin_cases jstar <;> decide
  have hpair : (univ : Finset (Fin 2)) = {jstar, jother} := by fin_cases jstar <;> decide
  set s : ℝ := G.speed jstar
  set t : ℝ := G.speed jother
  have hs : 0 < s := G.speed_pos jstar
  have ht : 0 < t := G.speed_pos jother
  have hvol : s * G.load A jstar + t * G.load A jother ≤ (s + t) * G.optMakespan := by
    simpa only [hpair, sum_pair hjne.symm, ← G.sum_speed_mul_load A] using
      G.sum_weight_le_sum_speed_mul_optMakespan
  set S : Finset ι := univ.filter fun i => A i = jstar
  have hload_S : s * G.load A jstar = ∑ i ∈ S, G.weight i := G.speed_mul_load A jstar
  have hNE_mul {i₀ : ι} (hAi₀ : A i₀ = jstar) :
      t * G.load A jstar ≤ t * G.load A jother + G.weight i₀ := by
    have hNE := (G.isPureNash_iff A).mp hA i₀ jother (hAi₀ ▸ hjne)
    rw [hAi₀] at hNE
    simpa only [t, mul_add, mul_div_cancel₀ _ ht.ne'] using mul_le_mul_of_nonneg_left hNE ht.le
  rw [← hjstar]
  by_cases hcard : 2 ≤ #S
  · obtain ⟨i₀, hi₀S, h2w⟩ := exists_min_weight_of_two_le_card G.weight_nonneg hcard
    have hNE' := hNE_mul (mem_filter.mp hi₀S).2
    have : G.load A jstar ≤ (3 / 2 : ℝ) * G.optMakespan := by
      by_cases hst : 2 * t ≤ s <;> nlinarith [G.load_nonneg A jother]
    nlinarith [G.optMakespan_nonneg]
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (by omega : #S ≤ 1) with h0 | h1
    · have hl0 : G.load A jstar = 0 :=
        (mul_eq_zero.mp (by rw [hload_S, card_eq_zero.mp h0, sum_empty])).resolve_left hs.ne'
      rw [hl0]
      nlinarith [G.optMakespan_nonneg]
    · obtain ⟨i₀, hi₀⟩ := card_eq_one.mp h1
      have hAi₀ : A i₀ = jstar := (mem_filter.mp (show i₀ ∈ S from hi₀ ▸ mem_singleton_self i₀)).2
      have hwi₀ : G.weight i₀ = s * G.load A jstar := by rw [hload_S, hi₀, sum_singleton]
      have hNE' := hwi₀ ▸ hNE_mul hAi₀
      have hopt_i := (div_le_iff₀ (G.speed_pos (Aopt i₀))).mp
        (hAopt ▸ G.weight_div_speed_le_makespan Aopt i₀)
      rcases mem_insert.mp (hpair ▸ mem_univ (Aopt i₀)) with hopt_s | hopt_t
      · rw [hopt_s] at hopt_i
        change G.weight i₀ ≤ G.optMakespan * s at hopt_i
        have : G.load A jstar ≤ G.optMakespan := by nlinarith
        nlinarith [G.optMakespan_nonneg]
      · rw [mem_singleton.mp hopt_t] at hopt_i
        change G.weight i₀ ≤ G.optMakespan * t at hopt_i
        by_cases hratio : t ≤ φ * s
        · nlinarith [G.optMakespan_nonneg]
        · have h2 : s + t ≤ φ * t := le_of_mul_le_mul_left (a := φ) (by nlinarith) (by linarith)
          nlinarith [G.optMakespan_nonneg]

/-- **Golden-ratio tightness witness** ([Vocking2007], Exercise 20.3(a), p. 542): two jobs of
weights `1` and `φ = (1 + √5) / 2` on two machines of speeds `1` and `φ`. -/
@[expose] noncomputable def goldenRatioTight : LoadBalancingGame (Fin 2) (Fin 2) where
  weight := ![1, (1 + √5) / 2]
  speed := ![1, (1 + √5) / 2]
  weight_nonneg i := by
    fin_cases i
    · exact zero_le_one
    · change 0 ≤ (1 + √5) / 2; positivity
  speed_pos j := by
    fin_cases j
    · exact zero_lt_one
    · change 0 < (1 + √5) / 2; positivity

/-- The worst-case pure Nash equilibrium on `goldenRatioTight`: the heavy job (`1`) sits on the
slow machine (`0`), and the light job (`0`) sits on the fast machine (`1`). -/
@[expose] def goldenRatioTightNE : Fin 2 → Fin 2 := ![1, 0]

private theorem load_goldenRatioTightNE :
    goldenRatioTight.load goldenRatioTightNE 0 = (1 + √5) / 2 ∧
    goldenRatioTight.load goldenRatioTightNE 1 = 1 / ((1 + √5) / 2) := by
  constructor <;>
    (rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fin.sum_univ_two]
     simp [goldenRatioTight, goldenRatioTightNE])

theorem isPureNash_goldenRatioTightNE :
    goldenRatioTight.toCostGame.IsPureNash goldenRatioTightNE := by
  have hsq5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ_pos : (0 : ℝ) < (1 + √5) / 2 := by positivity
  obtain ⟨hload0, hload1⟩ := load_goldenRatioTightNE
  refine (goldenRatioTight.isPureNash_iff _).mpr fun i k hk => ?_
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue] at hk ⊢ <;>
    try exact absurd rfl hk
  · rw [show goldenRatioTightNE 0 = 1 from rfl, hload1, hload0]
    simp only [goldenRatioTight, Matrix.cons_val_zero, div_one, div_le_iff₀ hφ_pos]
    nlinarith [Real.sqrt_nonneg 5]
  · rw [show goldenRatioTightNE 1 = 0 from rfl, hload0, hload1]
    simp only [goldenRatioTight, Matrix.cons_val_one, Matrix.cons_val_fin_one, div_self hφ_pos.ne',
      ← sub_le_iff_le_add, le_div_iff₀ hφ_pos]
    nlinarith

theorem optMakespan_goldenRatioTight : goldenRatioTight.optMakespan = 1 := by
  have hφ_pos : (0 : ℝ) < (1 + √5) / 2 := by positivity
  refine le_antisymm ((goldenRatioTight.optMakespan_le id).trans
    ((goldenRatioTight.makespan_le_iff id).mpr fun j => by
      rw [LoadBalancingGame.load_eq_sum_div, sum_filter, Fin.sum_univ_two]
      fin_cases j <;> simp [goldenRatioTight, div_self hφ_pos.ne'])) ?_
  have hvol := goldenRatioTight.sum_weight_le_sum_speed_mul_optMakespan
  rw [Fin.sum_univ_two, Fin.sum_univ_two] at hvol
  change 1 + (1 + √5) / 2 ≤ (1 + (1 + √5) / 2) * goldenRatioTight.optMakespan at hvol
  nlinarith

theorem makespan_goldenRatioTightNE :
    goldenRatioTight.makespan goldenRatioTightNE =
      ((1 + √5) / 2) * goldenRatioTight.optMakespan := by
  obtain ⟨hload0, hload1⟩ := load_goldenRatioTightNE
  rw [optMakespan_goldenRatioTight, mul_one]
  refine le_antisymm ((goldenRatioTight.makespan_le_iff _).mpr fun j => by
    fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, hload0, hload1]
    · exact le_rfl
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 5)])
    (hload0 ▸ goldenRatioTight.load_le_makespan goldenRatioTightNE 0)

end TwoRelatedGoldenRatio

section GeneralRelatedPurePoA

variable {ι M : Type*} [Fintype ι] [DecidableEq ι] [Fintype M] [DecidableEq M] [Nonempty M]

omit [DecidableEq ι] [Fintype M] [Nonempty M] in
private theorem sum_speed_mul_load_eq_sum_weight (G : LoadBalancingGame ι M) (A : ι → M)
    (S : Finset M) :
    ∑ j ∈ S, G.speed j * G.load A j = ∑ i with A i ∈ S, G.weight i := by
  simp_rw [G.speed_mul_load]
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun i => A i ∈ S)
    (t := S) (g := A) (fun i hi => (mem_filter.mp hi).2)]
  exact sum_congr rfl fun j hj => sum_congr (Finset.ext fun i => by
    simpa only [mem_filter, mem_univ, true_and] using ⟨fun h => ⟨h ▸ hj, h⟩, And.right⟩)
    fun _ _ => rfl

/-- Weight of jobs assigned by an optimal schedule `Aopt` to a subset `S` of machines is at most
`optMakespan * ∑_{j ∈ S} speed j`. -/
theorem sum_weight_Aopt_mem_le (G : LoadBalancingGame ι M) {Aopt : ι → M}
    (hAopt : G.makespan Aopt = G.optMakespan) (S : Finset M) :
    ∑ i with Aopt i ∈ S, G.weight i ≤ G.optMakespan * ∑ j ∈ S, G.speed j := by
  rw [← G.sum_speed_mul_load_eq_sum_weight Aopt S, mul_sum]
  exact sum_le_sum fun j _ => by
    nlinarith [(G.speed_pos j).le, hAopt ▸ G.load_le_makespan Aopt j]

/-- General speed-prefix cardinality step over any machine-load map `L : M → ℝ`: for prefixes
`P k = {j | ∀ j', speed j ≤ speed j' → k * optMakespan ≤ L j'}`, if `(k + 1) * ∑_{P(k+1)} speed ≤
∑_{P k} speed` whenever `P (k + 1)` is nonempty, then `(k + 1) * #(P (k + 1)) ≤ #(P k)`. -/
theorem card_speedPrefix_step_of_sum_speed_le (G : LoadBalancingGame ι M) (L : M → ℝ)
    (P : ℕ → Finset M)
    (hP : ∀ r j, j ∈ P r ↔ ∀ j' : M, G.speed j ≤ G.speed j' → (r : ℝ) * G.optMakespan ≤ L j')
    (hopt_nn : 0 ≤ G.optMakespan) (k : ℕ)
    (hspeed_sum : (P (k + 1)).Nonempty →
      ((k + 1 : ℕ) : ℝ) * ∑ j ∈ P (k + 1), G.speed j ≤ ∑ j ∈ P k, G.speed j) :
    (k + 1) * #(P (k + 1)) ≤ #(P k) := by
  classical
  by_cases hne : (P (k + 1)).Nonempty
  · have hsub : P (k + 1) ⊆ P k := fun j hj => (hP k j).mpr fun j' hj' => by
      have := (hP (k + 1) j).mp hj j' hj'
      cast_linarith
    obtain ⟨jmin, hjmin, hmin⟩ := exists_min_image (P (k + 1)) G.speed hne
    have hsum := hspeed_sum hne
    rw [← union_sdiff_of_subset hsub, sum_union disjoint_sdiff] at hsum
    have hlhs : (#(P (k + 1)) : ℝ) * G.speed jmin ≤ ∑ j ∈ P (k + 1), G.speed j := by
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum hmin
    have hrhs : ∑ j ∈ P k \ P (k + 1), G.speed j ≤ (#(P k \ P (k + 1)) : ℝ) * G.speed jmin := by
      simpa only [sum_const, nsmul_eq_mul] using sum_le_sum fun j hj => by_contra fun hgt =>
        (mem_sdiff.mp hj).2 ((hP (k + 1) j).mpr fun j' hj' =>
          (hP (k + 1) jmin).mp hjmin j' ((lt_of_not_ge hgt).le.trans hj'))
    have hnat : k * #(P (k + 1)) ≤ #(P k \ P (k + 1)) := by
      exact_mod_cast (by cast_nlinarith [G.speed_pos jmin] :
        (k : ℝ) * (#(P (k + 1)) : ℝ) ≤ (#(P k \ P (k + 1)) : ℝ))
    rw [card_sdiff_of_subset hsub] at hnat
    linarith [Nat.succ_mul k #(P (k + 1)), Nat.sub_add_cancel (card_le_card hsub)]
  · simp [not_nonempty_iff_eq_empty.mp hne]

omit [Fintype ι] [DecidableEq ι] [DecidableEq M] [Nonempty M] in
/-- Downward factorial induction along a family `P : ℕ → Finset M` satisfying
`(k + 1) * #(P (k + 1)) ≤ #(P k)`: if `1 ≤ #(P c)`, then `c! ≤ |M|`. -/
theorem factorial_le_card_of_prefix_step (P : ℕ → Finset M)
    (hrec_step : ∀ k : ℕ, (k + 1) * #(P (k + 1)) ≤ #(P k)) {c : ℕ} (hPc : 1 ≤ #(P c)) :
    c.factorial ≤ Fintype.card M := by
  suffices ∀ d ≤ c, (c.factorial / (c - d).factorial) * #(P c) ≤ #(P (c - d)) by
    have h := this c le_rfl
    rw [Nat.sub_self, Nat.factorial_zero, Nat.div_one] at h
    exact (Nat.le_mul_of_pos_right _ hPc).trans (h.trans (card_le_univ _))
  intro d
  induction d with
  | zero => intro _; rw [Nat.sub_zero, Nat.div_self c.factorial_pos, one_mul]
  | succ d ih =>
    intro hd
    have hcd : c - (d + 1) + 1 = c - d := by omega
    obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (show c - d ≤ c by omega)
    have hfac : c.factorial / (c - (d + 1)).factorial =
        (c - d) * (c.factorial / (c - d).factorial) := by
      rw [hq, Nat.mul_div_cancel_left _ (Nat.factorial_pos _), ← hcd, Nat.factorial_succ,
        mul_right_comm, Nat.mul_div_cancel _ (Nat.factorial_pos _), hcd]
    rw [hfac, mul_assoc]
    exact (Nat.mul_le_mul_left _ (ih (by omega))).trans (hcd ▸ hrec_step (c - (d + 1)))

/-- The **speed-sorted prefix** `L_k` of machines all of whose at-least-as-fast peers have load at
least `k * optMakespan` under `A` ([CzumajVocking2002]; [Vocking2007]). -/
@[expose] noncomputable def speedPrefix (G : LoadBalancingGame ι M) (A : ι → M) (k : ℕ) :
    Finset M :=
  open scoped Classical in
  univ.filter fun j => ∀ j' : M, G.speed j ≤ G.speed j' → (k : ℝ) * G.optMakespan ≤ G.load A j'

/-- Every machine in `speedPrefix G A k` has load at least `k * optMakespan`. -/
private theorem mul_optMakespan_le_load_of_mem_speedPrefix (G : LoadBalancingGame ι M)
    (A : ι → M) (k : ℕ) {j : M} (hj : j ∈ G.speedPrefix A k) :
    (k : ℝ) * G.optMakespan ≤ G.load A j := by
  classical
  exact (mem_filter.mp hj).2 j le_rfl

/-- Shared inclusion criteria into any load-threshold speed prefix `P k`: if job `i` has optimal
machine `Aopt i`, load lower bound `(k + 1) * optMakespan ≤ Lj` on a machine whose equilibrium
comparison gives `Lj ≤ L j' + weight i / speed j'` for every `j'`, then `Aopt i ∈ P k`. -/
theorem mem_prefix_of_nash_load_ge (G : LoadBalancingGame ι M) {Aopt : ι → M}
    (hAopt : G.makespan Aopt = G.optMakespan) {L : M → ℝ} {P : Finset M} {k : ℕ}
    (hP : ∀ j, j ∈ P ↔ ∀ j' : M, G.speed j ≤ G.speed j' → (k : ℝ) * G.optMakespan ≤ L j')
    {i : ι} {Lj : ℝ} (hge : ((k + 1 : ℕ) : ℝ) * G.optMakespan ≤ Lj)
    (hNE : ∀ j' : M, Lj ≤ L j' + G.weight i / G.speed j') :
    Aopt i ∈ P := by
  rw [hP]
  intro j' hj'
  have hdiv : G.weight i / G.speed j' ≤ G.weight i / G.speed (Aopt i) :=
    div_le_div_of_nonneg_left (G.weight_nonneg i) (G.speed_pos (Aopt i)) hj'
  cast_linarith [hNE j', hAopt ▸ G.weight_div_speed_le_makespan Aopt i]

/-- **Prefix-list inclusion lemma** ([CzumajVocking2002]; [Vocking2007], §20.3.1, Lemma 20.8,
p. 526): if `A` is a pure Nash equilibrium and `Aopt` is an optimal assignment, then any job whose
`A`-machine has load at least `(k + 1) * optMakespan` is assigned by `Aopt` to a machine in
`speedPrefix G A k`. -/
theorem mem_speedPrefix_of_load_ge (G : LoadBalancingGame ι M) {A Aopt : ι → M}
    (hA : G.toCostGame.IsPureNash A) (hAopt : G.makespan Aopt = G.optMakespan)
    {k : ℕ} {i : ι} (hi : ((k + 1 : ℕ) : ℝ) * G.optMakespan ≤ G.load A (A i)) :
    Aopt i ∈ G.speedPrefix A k :=
  G.mem_prefix_of_nash_load_ge hAopt
    (fun j => by simp only [speedPrefix, mem_filter, mem_univ, true_and]) hi
    (G.isPureNash_load_le hA i)

/-- **Speed-prefix cardinality growth** ([CzumajVocking2002]; [Vocking2007]): for
every pure Nash equilibrium `A` with `0 < optMakespan` and every `k : ℕ`,
`(k + 1) * #(speedPrefix G A (k + 1)) ≤ #(speedPrefix G A k)`. -/
theorem card_speedPrefix_ge (G : LoadBalancingGame ι M) {A : ι → M}
    (hA : G.toCostGame.IsPureNash A) (hopt : 0 < G.optMakespan) (k : ℕ) :
    (k + 1) * #(G.speedPrefix A (k + 1)) ≤ #(G.speedPrefix A k) := by
  classical
  refine G.card_speedPrefix_step_of_sum_speed_le (G.load A) (G.speedPrefix A)
    (fun r j => by simp only [speedPrefix, mem_filter, mem_univ, true_and])
    G.optMakespan_nonneg k fun _ => G.exists_makespan_eq_optMakespan.elim fun Aopt hAopt =>
      le_of_mul_le_mul_left (a := G.optMakespan) (calc
        G.optMakespan * (((k + 1 : ℕ) : ℝ) * ∑ j ∈ G.speedPrefix A (k + 1), G.speed j)
            ≤ ∑ j ∈ G.speedPrefix A (k + 1), G.speed j * G.load A j := by
              rw [← mul_assoc, mul_sum]
              exact sum_le_sum fun j hj => by
                nlinarith [(G.speed_pos j).le,
                  G.mul_optMakespan_le_load_of_mem_speedPrefix A (k + 1) hj]
          _ ≤ ∑ i with Aopt i ∈ G.speedPrefix A k, G.weight i := by
              rw [G.sum_speed_mul_load_eq_sum_weight]
              exact sum_le_sum_of_subset_of_nonneg (fun i hi => by
                simp only [mem_filter, mem_univ, true_and] at hi ⊢
                exact G.mem_speedPrefix_of_load_ge hA hAopt
                  (G.mul_optMakespan_le_load_of_mem_speedPrefix A (k + 1) hi))
                fun i _ _ => G.weight_nonneg i
          _ ≤ G.optMakespan * ∑ j ∈ G.speedPrefix A k, G.speed j :=
              G.sum_weight_Aopt_mem_le hAopt (G.speedPrefix A k)) hopt

/-- **Factorial pure PoA bound for uniformly related machines** ([CzumajVocking2002];
[Vocking2007]): if `A` is a pure Nash equilibrium with `0 < optMakespan` and
`(c + 1) * optMakespan ≤ makespan A`, then `c! ≤ |M|`. Equivalently, `makespan A < (c + 1) *
optMakespan` whenever `|M| < c!`. -/
theorem factorial_le_card_of_makespan_ge (G : LoadBalancingGame ι M) {A : ι → M}
    (hA : G.toCostGame.IsPureNash A) (hopt : 0 < G.optMakespan) {c : ℕ}
    (hge : ((c + 1 : ℕ) : ℝ) * G.optMakespan ≤ G.makespan A) :
    c.factorial ≤ Fintype.card M := by
  classical
  obtain ⟨Aopt, hAopt⟩ := G.exists_makespan_eq_optMakespan
  obtain ⟨jstar, hjstar⟩ := G.exists_load_eq_makespan A
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : ι, A i₀ = jstar := by
    by_contra! hnone
    have h0 : G.load A jstar = 0 := by
      simp [G.load_eq_sum_div, filter_false_of_mem fun i _ => hnone i]
    nlinarith [show (0 : ℝ) < ((c + 1 : ℕ) : ℝ) by positivity, hjstar ▸ hge]
  exact factorial_le_card_of_prefix_step (G.speedPrefix A) (G.card_speedPrefix_ge hA hopt)
    (card_pos.mpr ⟨Aopt i₀, G.mem_speedPrefix_of_load_ge hA hAopt (by rwa [hi₀, hjstar])⟩)

private theorem pow_le_factorial_two_mul (r : ℕ) : r ^ r ≤ (2 * r).factorial := by
  rw [Nat.factorial_eq_prod_range_add_one, two_mul, prod_range_add]
  refine (Nat.le_mul_of_pos_left (r ^ r)
    (Finset.prod_pos (s := range r) fun i _ => Nat.succ_pos i)).trans ?_
  rw [show r ^ r = ∏ _i ∈ range r, r by simp]
  exact Nat.mul_le_mul_left _ (Finset.prod_le_prod fun i _ => by omega)

/-- If `m ≥ 3`, `0 < opt`, `0 ≤ val`, and every integer `c` with `(c + 1) * opt ≤ val` satisfies
`c! ≤ m`, then `val ≤ (4 * log m / log (log m) + 3) * opt`. Shared between the uniformly related
pure makespan bound and mixed expected-load bound. -/
theorem le_log_div_log_log_add_three_mul_of_factorial_le {m : ℕ} (hm : 3 ≤ m) {val opt : ℝ}
    (hopt : 0 < opt) (hval : 0 ≤ val)
    (hfac : ∀ c : ℕ, ((c + 1 : ℕ) : ℝ) * opt ≤ val → c.factorial ≤ m) :
    val ≤ (4 * Real.log (m : ℝ) / Real.log (Real.log (m : ℝ)) + 3) * opt := by
  set x : ℝ := Real.log (m : ℝ)
  have hx_gt1 : 1 < x := Cslib.ForMathlib.Real.one_lt_log_of_three_le (by exact_mod_cast hm)
  have hlogx_pos : 0 < Real.log x := Real.log_pos hx_gt1
  by_cases hsmall : val ≤ 2 * opt
  · nlinarith [show 0 < 4 * x / Real.log x by positivity]
  · set q : ℕ := ⌊val / opt⌋₊
    have hq_ge2 : 2 ≤ q := (Nat.le_floor_iff (div_nonneg hval hopt.le)).mpr
      ((le_div_iff₀ hopt).mpr (by cast_linarith))
    set r : ℕ := (q - 1) / 2
    have hpow : r ^ r ≤ m := (pow_le_factorial_two_mul r).trans <|
      (Nat.factorial_le (by omega)).trans <| hfac (q - 1) <| by
        rw [Nat.sub_add_cancel (by omega)]
        exact (le_div_iff₀ hopt).mp (Nat.floor_le (div_nonneg hval hopt.le))
    have hr_lt : (r : ℝ) < 2 * x / Real.log x := by
      by_contra! hge_r
      have hsqrt_lt : √x < (r : ℝ) := ((lt_div_iff₀ hlogx_pos).mpr <| by
        have hlogx_lt : Real.log x < 2 * √x := by
          linarith [Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by linarith : 0 < x)),
            Real.log_sqrt (by linarith : 0 ≤ x)]
        nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ x),
          Real.sqrt_pos.mpr (by linarith : 0 < x)]).trans_le hge_r
      have hr_pos : (0 : ℝ) < r := (Real.sqrt_pos.mpr (by linarith)).trans hsqrt_lt
      have h1 : (2 * x / Real.log x) * (Real.log x / 2) = x := by field_simp [hlogx_pos.ne']
      have hlog_pow : (r : ℝ) * Real.log (r : ℝ) ≤ x :=
        Real.log_pow (r : ℝ) r ▸ Real.log_le_log (pow_pos hr_pos r) (by exact_mod_cast hpow)
      linarith [mul_le_mul_of_nonneg_right hge_r (half_pos hlogx_pos).le,
        mul_lt_mul_of_pos_left (by real_log [hsqrt_lt] : Real.log x / 2 < Real.log (r : ℝ)) hr_pos]
    have hval_lt : val < ((q : ℝ) + 1) * opt := (div_lt_iff₀ hopt).mp (Nat.lt_floor_add_one _)
    rw [mul_div_assoc] at hr_lt ⊢
    cast_nlinarith [show q ≤ 2 * r + 2 by omega]

/-- **Asymptotic pure PoA for uniformly related machines** ([CzumajVocking2002]; [Vocking2007],
§20.3.1, Theorem 20.7, pp. 525–527): for every load-balancing game on `m = |M| ≥ 3` uniformly
related machines and every pure Nash equilibrium `A`,
`makespan A ≤ (4 * log m / log (log m) + 3) * optMakespan = O(log m / log log m) * optMakespan`.
-/
theorem makespan_le_log_div_log_log_mul_optMakespan (G : LoadBalancingGame ι M)
    (hm : 3 ≤ Fintype.card M) {A : ι → M} (hA : G.toCostGame.IsPureNash A) :
    G.makespan A ≤
      (4 * Real.log (Fintype.card M) / Real.log (Real.log (Fintype.card M)) + 3) *
        G.optMakespan := by
  rcases G.optMakespan_nonneg.eq_or_lt with hopt0 | hopt_pos
  · rw [G.makespan_eq_zero_of_optMakespan_eq_zero hopt0.symm A, ← hopt0, mul_zero]
  · exact le_log_div_log_log_add_three_mul_of_factorial_le hm hopt_pos (G.makespan_nonneg A)
      fun _ hge => G.factorial_le_card_of_makespan_ge hA hopt_pos hge

end GeneralRelatedPurePoA

end LoadBalancingGame

namespace UnrelatedLoadBalancingGame

/-- **Unbounded pure price of anarchy on unrelated machines**: for every `K ≥ 1`, there is a
2-job, 2-machine unrelated load-balancing game with a pure Nash equilibrium whose makespan equals
`K * optMakespan` (contrasting with `4/3` on identical and `(1 + √5)/2` on uniformly related
2-machine games). -/
theorem exists_isPureNash_makespan_eq_mul_optMakespan {K : ℝ} (hK : 1 ≤ K) :
    ∃ (U : UnrelatedLoadBalancingGame (Fin 2) (Fin 2)) (A : Fin 2 → Fin 2),
      U.toCostGame.IsPureNash A ∧ U.makespan A = K * U.optMakespan ∧ U.optMakespan = 1 := by
  let U : UnrelatedLoadBalancingGame (Fin 2) (Fin 2) :=
    ⟨fun i j => if i = j then K else 1, fun i j => by split_ifs <;> linarith⟩
  have hloadA (j : Fin 2) : U.load id j = K := by
    rw [load, sum_filter, Fin.sum_univ_two]
    fin_cases j <;> simp [U]
  have hopt : U.optMakespan = 1 := le_antisymm ((U.optMakespan_le ![1, 0]).trans
    ((U.makespan_le_iff ![1, 0]).mpr fun j => by
      rw [load, sum_filter, Fin.sum_univ_two]
      fin_cases j <;> simp [U])) <|
    U.exists_makespan_eq_optMakespan.elim fun B hB =>
      (show 1 ≤ U.procTime 0 (B 0) by simp only [U]; split_ifs <;> linarith).trans
        ((U.procTime_le_load B 0).trans ((U.load_le_makespan B (B 0)).trans_eq hB))
  refine ⟨U, id, (U.isPureNash_iff id).mpr fun i k hk => ?_, by
    rw [hopt, mul_one]
    exact le_antisymm ((U.makespan_le_iff id).mpr fun j => (hloadA j).le)
      (hloadA 0 ▸ U.load_le_makespan id 0), hopt⟩
  simp only [U, id_eq] at hk ⊢
  rw [hloadA, hloadA, ite_eq_right hk.symm]
  linarith

end UnrelatedLoadBalancingGame

end Cslib.GameTheory
