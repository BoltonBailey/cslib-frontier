/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Algorithms.Lean.Scheduling.IdenticalMachines
public import CslibFrontier.GameTheory.Mechanism.VCG
public import CslibFrontier.GameTheory.Mechanism.Vickrey
public import Mathlib.Data.Fintype.Pi
import CslibFrontier.Foundations.Data.Finset.ApplyUpdate
import CslibFrontier.Tactic.LinarithCast
import Mathlib.Combinatorics.Pigeonhole

/-!
# Truthful Makespan Scheduling on Unrelated Machines

In the **unrelated-machine scheduling mechanism design problem** ([NisanRonen2001]; [Lavi2007],
Section 12.2 and Exercise 12.2), a set of jobs `Job` must be partitioned among strategic machines
`Machine`. Each machine `i` privately knows its processing-time vector `t i : Job → ℝ` (`t i j` is
the time machine `i` needs to process job `j`), incurs cost equal to its assigned load
`∑ j with σ j = i, t i j`, and has quasilinear utility `pay t i - load t σ i`. Meanwhile, the
designer seeks a schedule `σ : Job → Machine` whose `makespan` (`max_i load t σ i`) approximates
`optMakespan t` (`min_σ makespan t σ`).

This module formalizes the unrelated-machine scheduling mechanism model, its connection to general
quasilinear Groves mechanisms (`Cslib.GameTheory.Mechanism.groves`), and the two foundational
deterministic results of Nisan and Ronen ([NisanRonen2001]):

1. **The `MinWork` (VCG / Groves) `n`-approximation mechanism** ([NisanRonen2001], Theorem 4.1,
   Claims 4.2 and 4.3; polynomial-time computability in Theorem 4.1 is not modeled here since
   `minWorkAlloc` and `minWorkMechanism` are `noncomputable` over `ℝ`):
   - `minWorkAlloc` assigns each job `j` independently to the machine minimizing `t i j` (breaking
     ties in favor of the smallest machine index), and `minWorkMechanism` pays each machine `i` the
     second-lowest processing time `secondLowestTime t i j` (`min_{k ≠ i} t k j`) for every job `j`
     assigned to `i`.
   - `minWorkMechanism` is a Groves mechanism (`GameTheory.Mechanism.groves`) on negated-load
     valuations with the machine-excluding Clarke pivot `- ∑ j, secondLowestTime t i j`
     (`groves_payment_schedulingProfile`, `exists_groves_eq_minWorkMechanism`), is
     dominant-strategy incentive compatible on all real profiles (`minWorkMechanism_isDSIC`), is
     individually rational when `[Nontrivial Machine]` (`minWorkMechanism_isIR`), and achieves an
     `n`-approximation (`n = Fintype.card Machine`) to `optMakespan` on all nonnegative profiles
     (`makespan_minWorkAlloc_le_card_mul_optMakespan`,
     `minWorkMechanism_hasApproxRatioOn_nonneg`).
   - This `n`-approximation bound for `minWorkMechanism` is tight up to any `ε > 0` for every
     `n ≥ 1` (`card_le_of_minWorkMechanism_hasApproxRatioOn`).
2. **Weak Monotonicity and the Nisan–Ronen `2`-approximation lower bound** ([NisanRonen2001],
   Section 2 and Theorem 4.4; [Lavi2007], Exercise 12.2):
   - Every DSIC scheduling mechanism satisfies weak monotonicity
     (`Mechanism.IsDSICOn.rowLoad_sub_le`), which implies **task-set invariance**
     (`Mechanism.IsDSICOn.alloc_eq_iff_of_lt_of_gt`): if machine `i` strictly decreases its
     processing times on jobs assigned to `i` and strictly increases them on jobs not assigned to
     `i`, then `i` must receive the exact same set of jobs.
   - Using two successive unilateral perturbations from a balanced three-job core, **no
     deterministic mechanism that is DSIC even on strictly positive profiles can achieve a makespan
     approximation ratio `c < 2`** whenever `2 ≤ Fintype.card Machine` and `3 ≤ Fintype.card Job`
     (`two_le_of_isDSICOn_positive_of_hasApproxRatioOn`).
   - Boundary sharpness: when `Fintype.card Machine = 1` (`[Subsingleton Machine]`,
     `makespan_eq_optMakespan_of_subsingleton_machine`) or `Fintype.card Job ≤ 1`
     (`[Subsingleton Job]`, `makespan_minWorkAlloc_eq_optMakespan_of_subsingleton_job`),
     `minWorkMechanism` achieves exact `1`-approximation (`makespan = optMakespan`).

## Main definitions

* `Cslib.GameTheory.Scheduling.rowLoad`, `Cslib.GameTheory.Scheduling.load`,
  `Cslib.GameTheory.Scheduling.totalWork`, `Cslib.GameTheory.Scheduling.makespan`,
  `Cslib.GameTheory.Scheduling.optMakespan`: machine loads (compatible with
  `Cslib.Algorithms.Lean.Scheduling.load` via `load_const_eq`), total work, makespan, and optimal
  makespan on unrelated machines.
* `Cslib.GameTheory.Scheduling.IsNonnegProfile`, `Cslib.GameTheory.Scheduling.IsPositiveProfile`:
  nonnegative and strictly positive processing-time domains.
* `Cslib.GameTheory.Scheduling.Mechanism`: direct-revelation scheduling mechanism `(alloc, pay)`
  with `utility`, `IsDSIC`, `IsDSICOn`, `IsIR`, and `HasApproxRatioOn`.
* `Cslib.GameTheory.Scheduling.schedulingVal`, `Cslib.GameTheory.Scheduling.schedulingProfile`,
  `Cslib.GameTheory.Scheduling.ofGeneralMechanism`: embedding into `Cslib.GameTheory.Mechanism`.
* `Cslib.GameTheory.Scheduling.minWorkAlloc`,
  `Cslib.GameTheory.Scheduling.secondLowestTime`, `Cslib.GameTheory.Scheduling.minWorkMechanism`,
  `Cslib.GameTheory.Scheduling.excludingPivot`: Nisan–Ronen's `MinWork` VCG mechanism and its
  machine-excluding Clarke pivot.

## Main results

* `Cslib.GameTheory.Scheduling.Mechanism.IsDSICOn.rowLoad_sub_le`,
  `Cslib.GameTheory.Scheduling.Mechanism.IsDSICOn.alloc_eq_iff_of_lt_of_gt`: weak monotonicity and
  Nisan–Ronen task-set invariance under strict decrease/increase perturbations.
* `Cslib.GameTheory.Scheduling.minWorkMechanism_isDSIC`,
  `Cslib.GameTheory.Scheduling.minWorkMechanism_isIR`: truthfulness (Claim 4.2) and individual
  rationality of `MinWork`.
* `Cslib.GameTheory.Scheduling.excludingPivot_update`,
  `Cslib.GameTheory.Scheduling.groves_payment_schedulingProfile`,
  `Cslib.GameTheory.Scheduling.exists_groves_eq_minWorkMechanism`: `MinWork` is a Groves VCG
  mechanism on negated-load valuations with the machine-excluding Clarke pivot `excludingPivot`.
* `Cslib.GameTheory.Scheduling.makespan_minWorkAlloc_le_card_mul_optMakespan`,
  `Cslib.GameTheory.Scheduling.minWorkMechanism_hasApproxRatioOn_nonneg`,
  `Cslib.GameTheory.Scheduling.card_le_of_minWorkMechanism_hasApproxRatioOn`: `MinWork` is a tight
  `n`-approximation to optimal makespan (Claim 4.3 and Theorem 4.1).
* `Cslib.GameTheory.Scheduling.two_le_of_isDSICOn_positive_of_hasApproxRatioOn`: Nisan–Ronen `2`
  lower bound for all deterministic truthful unrelated-machine mechanisms when `2 ≤ |Machine|` and
  `3 ≤ |Job|` (Theorem 4.4; [Lavi2007], Exercise 12.2).

## References

* [N. Nisan, A. Ronen, *Algorithmic Mechanism Design*][NisanRonen2001], Section 2, Theorem 4.1,
  Claims 4.2–4.3, and Theorem 4.4
* [R. Lavi, *Computationally Efficient Approximation Mechanisms*][Lavi2007], Section 12.2 and
  Exercise 12.2
* [N. Nisan, *Introduction to Mechanism Design (for Computer Scientists)*][Nisan2007]
-/

public section

namespace Cslib.GameTheory.Scheduling

open Finset

/-! ### Loads, total work, makespan, and optimal makespan -/

section Objective

/-- Nonnegative processing-time matrices (`∀ i j, 0 ≤ t i j`). -/
@[expose] def IsNonnegProfile {Machine Job : Type*} (t : Machine → Job → ℝ) : Prop :=
  ∀ i j, 0 ≤ t i j

/-- Strictly positive processing-time matrices (`∀ i j, 0 < t i j`). -/
@[expose] def IsPositiveProfile {Machine Job : Type*} (t : Machine → Job → ℝ) : Prop :=
  ∀ i j, 0 < t i j

theorem IsPositiveProfile.isNonnegProfile {Machine Job : Type*} {t : Machine → Job → ℝ}
    (ht : IsPositiveProfile t) : IsNonnegProfile t :=
  fun i j => (ht i j).le

private theorem IsPositiveProfile.update {Machine Job : Type*} [DecidableEq Machine]
    {t : Machine → Job → ℝ} (ht : IsPositiveProfile t) {i : Machine} {r : Job → ℝ}
    (hr : ∀ j, 0 < r j) :
    IsPositiveProfile (Function.update t i r) := fun k j => by
  rcases eq_or_ne k i with rfl | hne
  · simpa using hr j
  · simpa [Function.update_of_ne hne] using ht k j

variable {Machine Job : Type*} [Fintype Job]

/-- Total processing time incurred by machine `i` with row `r : Job → ℝ` under schedule
`σ : Job → Machine`. -/
@[expose] def rowLoad [DecidableEq Machine] (i : Machine) (r : Job → ℝ) (σ : Job → Machine) : ℝ :=
  ∑ j with σ j = i, r j

/-- Load of machine `i` on processing-time matrix `t : Machine → Job → ℝ` under schedule `σ`. -/
@[expose] def load [DecidableEq Machine] (t : Machine → Job → ℝ) (σ : Job → Machine)
    (i : Machine) : ℝ :=
  rowLoad i (t i) σ

/-- Compatibility with `Cslib.Algorithms.Lean.Scheduling.load`: when processing times `p` do not
depend on the machine, `load` reduces to identical-machine load. -/
theorem load_const_eq {n m : ℕ} (p : Fin n → ℝ) (σ : Fin n → Fin m) (i : Fin m) :
    load (fun _ => p) σ i = Cslib.Algorithms.Lean.Scheduling.load p σ i := by
  rw [load, rowLoad, Cslib.Algorithms.Lean.Scheduling.load_def]

/-- Total work `∑ j, t (σ j) j` across all jobs under schedule `σ`. -/
@[expose] def totalWork (t : Machine → Job → ℝ) (σ : Job → Machine) : ℝ :=
  ∑ j, t (σ j) j

theorem rowLoad_nonneg [DecidableEq Machine] {i : Machine} {r : Job → ℝ}
    (hr : ∀ j, 0 ≤ r j) (σ : Job → Machine) : 0 ≤ rowLoad i r σ :=
  Finset.sum_nonneg fun j _ => hr j

theorem load_nonneg [DecidableEq Machine] {t : Machine → Job → ℝ} (ht : IsNonnegProfile t)
    (σ : Job → Machine) (i : Machine) : 0 ≤ load t σ i :=
  rowLoad_nonneg (ht i) σ

section FiniteMachines

variable [Fintype Machine] [DecidableEq Machine]

/-- Machine loads partition all jobs, summing to `totalWork t σ`. -/
theorem sum_load_eq_totalWork (t : Machine → Job → ℝ) (σ : Job → Machine) :
    ∑ i, load t σ i = totalWork t σ := by
  unfold load rowLoad totalWork
  have hcongr : ∀ i : Machine, (∑ j with σ j = i, t i j) = ∑ j with σ j = i, t (σ j) j :=
    fun i => Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  simp_rw [hcongr]
  exact Finset.sum_fiberwise Finset.univ σ fun j => t (σ j) j

section NonemptyMachines

variable [Nonempty Machine]

/-- The **makespan** `max_i load t σ i` of schedule `σ` under processing times `t`. -/
@[expose] noncomputable def makespan (t : Machine → Job → ℝ) (σ : Job → Machine) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (load t σ)

theorem load_le_makespan (t : Machine → Job → ℝ) (σ : Job → Machine) (i : Machine) :
    load t σ i ≤ makespan t σ :=
  Finset.le_sup' (load t σ) (Finset.mem_univ i)

private theorem entry_le_makespan {t : Machine → Job → ℝ} (ht : IsNonnegProfile t)
    (σ : Job → Machine) (j : Job) : t (σ j) j ≤ makespan t σ := by
  refine le_trans ?_ (load_le_makespan t σ (σ j))
  unfold load rowLoad
  exact Finset.single_le_sum (fun l _ => ht (σ j) l) (by simp)

theorem makespan_le_iff {t : Machine → Job → ℝ} {σ : Job → Machine} {B : ℝ} :
    makespan t σ ≤ B ↔ ∀ i, load t σ i ≤ B := by
  simp [makespan]

/-- A schedule that puts at most one job of `S` on each machine, where jobs of `S` cost at most `β`
and every other job costs at most `δ` on its machine, has makespan at most `β + |Job| * δ`. -/
private theorem makespan_le_of_injOn {t : Machine → Job → ℝ} {σ : Job → Machine}
    (S : Finset Job) {β δ : ℝ} (hβ : 0 ≤ β) (hδ : 0 ≤ δ) (hinj : Set.InjOn σ S)
    (hS : ∀ j ∈ S, t (σ j) j ≤ β) (hout : ∀ j ∉ S, t (σ j) j ≤ δ) :
    makespan t σ ≤ β + Fintype.card Job * δ := by
  classical
  refine makespan_le_iff.mpr fun i => ?_
  unfold load rowLoad
  rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ S)]
  refine add_le_add ?_ ?_
  · have hcard : #{j ∈ {j | σ j = i} | j ∈ S} ≤ 1 := Finset.card_le_one.mpr fun j hj l hl =>
      hinj (by simp_all) (by simp_all) (by simp_all)
    calc
      _ ≤ #{j ∈ {j | σ j = i} | j ∈ S} • β := Finset.sum_le_card_nsmul _ _ _ fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [← hj.1]; exact hS j hj.2
      _ ≤ β := by rw [nsmul_eq_mul]; exact mul_le_of_le_one_left hβ (by exact_mod_cast hcard)
  · calc
      _ ≤ #{j ∈ {j | σ j = i} | j ∉ S} • δ := Finset.sum_le_card_nsmul _ _ _ fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        rw [← hj.1]; exact hout j hj.2
      _ ≤ Fintype.card Job * δ := by
        rw [nsmul_eq_mul]
        gcongr
        exact_mod_cast Finset.card_le_univ _

theorem exists_load_eq_makespan (t : Machine → Job → ℝ) (σ : Job → Machine) :
    ∃ i, load t σ i = makespan t σ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (load t σ)
  exact ⟨i, hi.symm⟩

theorem makespan_nonneg {t : Machine → Job → ℝ} (ht : IsNonnegProfile t) (σ : Job → Machine) :
    0 ≤ makespan t σ :=
  let ⟨i⟩ := ‹Nonempty Machine›
  (load_nonneg ht σ i).trans (load_le_makespan t σ i)

/-- On nonnegative profiles, `makespan` is bounded above by `totalWork`. -/
theorem makespan_le_totalWork {t : Machine → Job → ℝ} (ht : IsNonnegProfile t)
    (σ : Job → Machine) : makespan t σ ≤ totalWork t σ := by
  rw [makespan_le_iff, ← sum_load_eq_totalWork]
  intro i
  exact Finset.single_le_sum (fun k _ => load_nonneg ht σ k) (Finset.mem_univ i)

/-- Total work is at most `|Machine| * makespan`. -/
theorem totalWork_le_card_mul_makespan (t : Machine → Job → ℝ) (σ : Job → Machine) :
    totalWork t σ ≤ (Fintype.card Machine : ℝ) * makespan t σ := by
  rw [← sum_load_eq_totalWork]
  calc
    ∑ i, load t σ i ≤ ∑ _i : Machine, makespan t σ :=
      Finset.sum_le_sum fun i _ => load_le_makespan t σ i
    _ = (Fintype.card Machine : ℝ) * makespan t σ := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- The **optimal makespan** `min_σ makespan t σ` over all schedules `σ : Job → Machine`. -/
@[expose] noncomputable def optMakespan (t : Machine → Job → ℝ) : ℝ :=
  letI := Classical.decEq Job
  Finset.univ.inf' Finset.univ_nonempty (makespan t)

theorem optMakespan_le_makespan (t : Machine → Job → ℝ) (σ : Job → Machine) :
    optMakespan t ≤ makespan t σ := by
  classical
  exact Finset.inf'_le (makespan t) (Finset.mem_univ σ)

theorem le_optMakespan_iff {t : Machine → Job → ℝ} {B : ℝ} :
    B ≤ optMakespan t ↔ ∀ σ, B ≤ makespan t σ := by
  classical
  simp [optMakespan]

theorem exists_makespan_eq_optMakespan (t : Machine → Job → ℝ) :
    ∃ σ : Job → Machine, makespan t σ = optMakespan t := by
  classical
  obtain ⟨σ, -, hσ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (makespan t)
  exact ⟨σ, hσ.symm⟩

theorem optMakespan_nonneg {t : Machine → Job → ℝ} (ht : IsNonnegProfile t) :
    0 ≤ optMakespan t :=
  le_optMakespan_iff.mpr (makespan_nonneg ht)

end NonemptyMachines

end FiniteMachines

end Objective

/-! ### Direct-revelation scheduling mechanisms and VCG bridge -/

/-- A deterministic direct-revelation **unrelated-machine scheduling mechanism**: on reported
processing-time rows `b : Machine → Job → ℝ`, it chooses a schedule `alloc b : Job → Machine` and
pays compensation `pay b i : ℝ` to each machine `i`. -/
structure Mechanism (Machine Job : Type*) where
  /-- The schedule allocation rule. -/
  alloc : (Machine → Job → ℝ) → (Job → Machine)
  /-- Compensation paid to machine `i`. -/
  pay : (Machine → Job → ℝ) → Machine → ℝ

namespace Mechanism

section Incentives

variable {Machine Job : Type*} [Fintype Job] [DecidableEq Machine]
  (M : Mechanism Machine Job)

/-- Quasilinear utility `pay b i - rowLoad i r (alloc b)` of machine `i` with true processing-time
row `r : Job → ℝ` when the reported profile is `b`. -/
@[expose] def utility (i : Machine) (r : Job → ℝ) (b : Machine → Job → ℝ) : ℝ :=
  M.pay b i - rowLoad i r (M.alloc b)

/-- **Dominant-strategy incentive compatibility (truthfulness)** across all real processing-time
profiles ([NisanRonen2001], Section 2). -/
@[expose] def IsDSIC : Prop :=
  ∀ (i : Machine) (b : Machine → Job → ℝ) (r : Job → ℝ),
    M.utility i r b ≤ M.utility i r (Function.update b i r)

/-- **Dominant-strategy incentive compatibility restricted to row domains `D`**. -/
@[expose] def IsDSICOn (D : Machine → Set (Job → ℝ)) : Prop :=
  ∀ (i : Machine) (b : Machine → Job → ℝ) (r : Job → ℝ),
    (∀ k, b k ∈ D k) → r ∈ D i →
      M.utility i r b ≤ M.utility i r (Function.update b i r)

theorem IsDSIC.isDSICOn {M : Mechanism Machine Job} (h : M.IsDSIC)
    (D : Machine → Set (Job → ℝ)) : M.IsDSICOn D :=
  fun i b r _ _ => h i b r

/-- **Individual rationality (voluntary participation)**: every truthful machine receives
nonnegative net utility `0 ≤ pay t i - load t (alloc t) i`. -/
@[expose] def IsIR : Prop :=
  ∀ (i : Machine) (t : Machine → Job → ℝ), 0 ≤ M.utility i (t i) t

/-- Worst-case **makespan approximation ratio `c`** on profiles satisfying `P`
([NisanRonen2001], Definition 2.4). -/
@[expose] def HasApproxRatioOn [Fintype Machine] [Nonempty Machine]
    (P : (Machine → Job → ℝ) → Prop) (c : ℝ) : Prop :=
  ∀ t, P t → makespan t (M.alloc t) ≤ c * optMakespan t

/-- An approximation ratio `c` on positive profiles also holds for `max c 0`. -/
private theorem HasApproxRatioOn.max_zero [Fintype Machine] [Nonempty Machine]
    {M : Mechanism Machine Job} {c : ℝ} (hM : M.HasApproxRatioOn IsPositiveProfile c) :
    M.HasApproxRatioOn IsPositiveProfile (max c 0) := fun t ht =>
  (hM t ht).trans (mul_le_mul_of_nonneg_right (le_max_left c 0)
    (optMakespan_nonneg ht.isNonnegProfile))

/-- Under a nonnegative approximation ratio `c` on positive profiles, every job costs at most
`c * ∑ l, t p l` on the machine it is assigned to, for any machine `p` (compare with the schedule
sending all jobs to `p`). -/
private theorem HasApproxRatioOn.apply_alloc_le [Fintype Machine] [Nonempty Machine]
    {M : Mechanism Machine Job} {c : ℝ} (hM : M.HasApproxRatioOn IsPositiveProfile c)
    (hc : 0 ≤ c) {t : Machine → Job → ℝ} (ht : IsPositiveProfile t) (p : Machine) (j : Job) :
    t (M.alloc t j) j ≤ c * ∑ l, t p l :=
  (entry_le_makespan ht.isNonnegProfile _ j).trans <| (hM t ht).trans <|
    mul_le_mul_of_nonneg_left ((optMakespan_le_makespan t fun _ => p).trans
      (makespan_le_totalWork ht.isNonnegProfile _)) hc

/-! ### Weak monotonicity and Nisan–Ronen task-set invariance -/

/-- **Weak monotonicity (WMON)** for scheduling mechanisms ([NisanRonen2001], Section 2;
[Lavi2007], Exercise 12.2): under `IsDSICOn D`, switching machine `i`'s report from `r` to `r'`
satisfies `rowLoad i r σ - rowLoad i r σ' ≤ rowLoad i r' σ - rowLoad i r' σ'`. -/
theorem IsDSICOn.rowLoad_sub_le {M : Mechanism Machine Job} {D : Machine → Set (Job → ℝ)}
    (hM : M.IsDSICOn D) {i : Machine} {b : Machine → Job → ℝ} {r r' : Job → ℝ}
    (hb : ∀ k, b k ∈ D k) (hr : r ∈ D i) (hr' : r' ∈ D i) :
    rowLoad i r (M.alloc (Function.update b i r)) -
        rowLoad i r (M.alloc (Function.update b i r')) ≤
      rowLoad i r' (M.alloc (Function.update b i r)) -
        rowLoad i r' (M.alloc (Function.update b i r')) := by
  have hb_r : ∀ k, Function.update b i r k ∈ D k := fun k => by
    rcases eq_or_ne k i with rfl | hne
    · simpa using hr
    · simpa [Function.update_of_ne hne] using hb k
  have hb_r' : ∀ k, Function.update b i r' k ∈ D k := fun k => by
    rcases eq_or_ne k i with rfl | hne
    · simpa using hr'
    · simpa [Function.update_of_ne hne] using hb k
  have h1 := hM i (Function.update b i r') r hb_r' hr
  have h2 := hM i (Function.update b i r) r' hb_r hr'
  simp only [Function.update_idem, utility] at h1 h2
  linarith

private theorem sum_sub_sdiff_le {M : Mechanism Machine Job}
    {D : Machine → Set (Job → ℝ)} (hM : M.IsDSICOn D) {i : Machine} {b : Machine → Job → ℝ}
    {r r' : Job → ℝ} (hb : ∀ k, b k ∈ D k) (hr : r ∈ D i) (hr' : r' ∈ D i) :
    (∑ j with M.alloc (Function.update b i r) j = i ∧ M.alloc (Function.update b i r') j ≠ i,
        (r j - r' j)) ≤
      ∑ j with M.alloc (Function.update b i r') j = i ∧ M.alloc (Function.update b i r) j ≠ i,
        (r j - r' j) := by
  classical
  set σ := M.alloc (Function.update b i r)
  set σ' := M.alloc (Function.update b i r')
  have hw := hM.rowLoad_sub_le hb hr hr'
  change (∑ j with σ j = i, r j) - (∑ j with σ' j = i, r j) ≤
    (∑ j with σ j = i, r' j) - (∑ j with σ' j = i, r' j) at hw
  have h := Finset.sum_sdiff_sub_sum_sdiff (f := fun j => r j - r' j)
    (s₁ := Finset.univ.filter fun j => σ' j = i) (s₂ := Finset.univ.filter fun j => σ j = i)
  rw [← Finset.filter_and_not, ← Finset.filter_and_not] at h
  simp only [Finset.sum_sub_distrib] at h ⊢
  linarith

/-- **Nisan–Ronen Task-Set Invariance Lemma** ([NisanRonen2001], Section 2; [Lavi2007],
Exercise 12.2): if `M` is DSIC on `D` and machine `i` changes its report from `r` to `r'` by
strictly decreasing its processing times on jobs assigned to `i` (`r' j < r j`) and strictly
increasing them on jobs not assigned to `i` (`r j < r' j`), then machine `i` is assigned the exact
same set of jobs under `r'` as under `r`. -/
theorem IsDSICOn.alloc_eq_iff_of_lt_of_gt {M : Mechanism Machine Job}
    {D : Machine → Set (Job → ℝ)} (hM : M.IsDSICOn D) {i : Machine} {b : Machine → Job → ℝ}
    {r r' : Job → ℝ} (hb : ∀ k, b k ∈ D k) (hr : r ∈ D i) (hr' : r' ∈ D i)
    (hdec : ∀ j, M.alloc (Function.update b i r) j = i → r' j < r j)
    (hinc : ∀ j, M.alloc (Function.update b i r) j ≠ i → r j < r' j) (j : Job) :
    M.alloc (Function.update b i r') j = i ↔ M.alloc (Function.update b i r) j = i := by
  classical
  set σ := M.alloc (Function.update b i r)
  set σ' := M.alloc (Function.update b i r')
  have hineq := sum_sub_sdiff_le hM hb hr hr'
  change (∑ l with σ l = i ∧ σ' l ≠ i, (r l - r' l)) ≤
    ∑ l with σ' l = i ∧ σ l ≠ i, (r l - r' l) at hineq
  have hlhs_nonneg : 0 ≤ ∑ l with σ l = i ∧ σ' l ≠ i, (r l - r' l) :=
    Finset.sum_nonneg fun l hl => by linarith [hdec l (Finset.mem_filter.mp hl).2.1]
  have hrhs_nonpos : (∑ l with σ' l = i ∧ σ l ≠ i, (r l - r' l)) ≤ 0 :=
    Finset.sum_nonpos fun l hl => by linarith [hinc l (Finset.mem_filter.mp hl).2.2]
  constructor
  · intro hσ'
    by_contra hσ
    have : (∑ l with σ' l = i ∧ σ l ≠ i, (r l - r' l)) < 0 :=
      Finset.sum_neg' (fun l hl => by linarith [hinc l (Finset.mem_filter.mp hl).2.2])
        ⟨j, by simp [hσ', hσ], by linarith [hinc j hσ]⟩
    linarith
  · intro hσ
    by_contra hσ'
    have : 0 < ∑ l with σ l = i ∧ σ' l ≠ i, (r l - r' l) :=
      Finset.sum_pos' (fun l hl => by linarith [hdec l (Finset.mem_filter.mp hl).2.1])
        ⟨j, by simp [hσ, hσ'], by linarith [hdec j hσ]⟩
    linarith

/-- Task-set invariance stated from the truthful profile `b`: if machine `i` replaces its row `b i`
by `r'`, strictly decreasing its times on its own jobs and strictly increasing them elsewhere, it is
assigned the same jobs. -/
private theorem IsDSICOn.alloc_update_eq_iff {M : Mechanism Machine Job}
    {D : Machine → Set (Job → ℝ)} (hM : M.IsDSICOn D) {i : Machine} {b : Machine → Job → ℝ}
    {r' : Job → ℝ} (hb : ∀ k, b k ∈ D k) (hr' : r' ∈ D i)
    (hdec : ∀ j, M.alloc b j = i → r' j < b i j) (hinc : ∀ j, M.alloc b j ≠ i → b i j < r' j)
    (j : Job) : M.alloc (Function.update b i r') j = i ↔ M.alloc b j = i := by
  simpa using
    hM.alloc_eq_iff_of_lt_of_gt hb (hb i) hr' (by simpa using hdec) (by simpa using hinc) j

end Incentives

end Mechanism

/-! ### Embedding into `Cslib.GameTheory.Mechanism` (`VCG.lean`) -/

section VCGBridge

variable {Machine Job : Type*} [Fintype Job] [DecidableEq Machine]

/-- Negated-load valuation `-rowLoad i r σ` viewing machine `i`'s scheduling cost as a valuation on
outcomes `Job → Machine`. -/
@[expose] def schedulingVal (i : Machine) (r : Job → ℝ) (σ : Job → Machine) : ℝ :=
  -rowLoad i r σ

/-- Valuation profile on `Job → Machine` induced by processing-time matrix `t`. -/
@[expose] def schedulingProfile (t : Machine → Job → ℝ) : Machine → (Job → Machine) → ℝ :=
  fun i => schedulingVal i (t i)

theorem schedulingProfile_update (t : Machine → Job → ℝ) (i : Machine) (r : Job → ℝ) :
    schedulingProfile (Function.update t i r) =
      Function.update (schedulingProfile t) i (schedulingVal i r) := by
  funext k σ
  rcases eq_or_ne k i with rfl | hne
  · simp [schedulingProfile]
  · simp [schedulingProfile, hne]

/-- Pull back a general quasilinear `GameTheory.Mechanism Machine (Job → Machine)` along
`schedulingProfile` (negating agent payments into procurement compensations). -/
@[expose] def ofGeneralMechanism (G : GameTheory.Mechanism Machine (Job → Machine)) :
    Mechanism Machine Job where
  alloc t := G.outcome (schedulingProfile t)
  pay t i := -G.payment (schedulingProfile t) i

@[simp]
theorem ofGeneralMechanism_utility (G : GameTheory.Mechanism Machine (Job → Machine))
    (i : Machine) (r : Job → ℝ) (b : Machine → Job → ℝ) :
    (ofGeneralMechanism G).utility i r b =
      G.utility i (schedulingVal i r) (schedulingProfile b) := by
  simp only [Mechanism.utility, ofGeneralMechanism, GameTheory.Mechanism.utility, schedulingVal]
  ring

/-- Any DSIC general mechanism on `Job → Machine` pulls back to a DSIC scheduling mechanism. -/
theorem ofGeneralMechanism_isDSIC {G : GameTheory.Mechanism Machine (Job → Machine)}
    (hG : G.IsDSIC) : (ofGeneralMechanism G).IsDSIC := by
  intro i b r
  rw [ofGeneralMechanism_utility, ofGeneralMechanism_utility, schedulingProfile_update]
  exact hG i (schedulingProfile b) (schedulingVal i r)

theorem welfare_schedulingProfile [Fintype Machine] (t : Machine → Job → ℝ) (σ : Job → Machine) :
    GameTheory.Mechanism.welfare (schedulingProfile t) σ = -totalWork t σ := by
  simp only [GameTheory.Mechanism.welfare, schedulingProfile, schedulingVal, Finset.sum_neg_distrib]
  exact congrArg Neg.neg (sum_load_eq_totalWork t σ)

end VCGBridge

/-! ### Theorem 1: Nisan–Ronen `MinWork` (VCG / Groves) `n`-approximation mechanism -/

section MinWork

variable {Machine Job : Type*}

/-- Internal wrapper reusing `SingleParameter.Vickrey.Wins` on negated processing times. -/
private def WinsJob [LinearOrder Machine] (t : Machine → Job → ℝ) (j : Job) (i : Machine) :
    Prop :=
  SingleParameter.Vickrey.Wins (fun k => -t k j) i

private theorem winsJob_iff [LinearOrder Machine] {t : Machine → Job → ℝ} {j : Job} {i : Machine} :
    WinsJob t j i ↔ ∀ k, k ≠ i → t i j ≤ t k j ∧ (k < i → t i j < t k j) := by
  simp only [WinsJob, SingleParameter.Vickrey.Wins, neg_le_neg_iff, neg_lt_neg_iff]

private theorem exists_winsJob [LinearOrder Machine] [Finite Machine] [Nonempty Machine]
    (t : Machine → Job → ℝ) (j : Job) : ∃ i, WinsJob t j i :=
  SingleParameter.Vickrey.exists_wins fun k => -t k j

private theorem WinsJob.unique [LinearOrder Machine] {t : Machine → Job → ℝ} {j : Job}
    {i₁ i₂ : Machine} (h₁ : WinsJob t j i₁) (h₂ : WinsJob t j i₂) : i₁ = i₂ :=
  SingleParameter.Vickrey.Wins.unique h₁ h₂

open Classical in
/-- The **`MinWork` allocation rule** ([NisanRonen2001], Section 4): assign each job `j`
independently to the unique machine minimizing `t i j` (with smallest-index tie-breaking). -/
noncomputable def minWorkAlloc [LinearOrder Machine] [Finite Machine] [Nonempty Machine]
    (t : Machine → Job → ℝ) (j : Job) : Machine :=
  (exists_winsJob t j).choose

private theorem winsJob_minWorkAlloc [LinearOrder Machine] [Finite Machine] [Nonempty Machine]
    (t : Machine → Job → ℝ) (j : Job) : WinsJob t j (minWorkAlloc t j) :=
  (exists_winsJob t j).choose_spec

/-- Characterization of `minWorkAlloc t j = i`: machine `i` minimizes `t k j` with smallest-index
tie-breaking (`t i j ≤ t k j`, strictly when `k < i`). -/
theorem minWorkAlloc_eq_iff [LinearOrder Machine] [Finite Machine] [Nonempty Machine]
    {t : Machine → Job → ℝ} {j : Job} {i : Machine} :
    minWorkAlloc t j = i ↔ ∀ k, k ≠ i → t i j ≤ t k j ∧ (k < i → t i j < t k j) :=
  ⟨fun h => winsJob_iff.mp (h ▸ winsJob_minWorkAlloc t j),
    fun h => (winsJob_minWorkAlloc t j).unique (winsJob_iff.mpr h)⟩

theorem minWorkAlloc_le [LinearOrder Machine] [Finite Machine] [Nonempty Machine]
    (t : Machine → Job → ℝ) (j : Job) (k : Machine) :
    t (minWorkAlloc t j) j ≤ t k j := by
  rcases eq_or_ne k (minWorkAlloc t j) with rfl | hne
  · exact le_rfl
  · exact ((winsJob_iff.mp (winsJob_minWorkAlloc t j)) k hne).1

theorem totalWork_minWorkAlloc_le [LinearOrder Machine] [Finite Machine] [Nonempty Machine]
    [Fintype Job] (t : Machine → Job → ℝ) (σ : Job → Machine) :
    totalWork t (minWorkAlloc t) ≤ totalWork t σ :=
  Finset.sum_le_sum fun j _ => minWorkAlloc_le t j (σ j)

/-- The **second-lowest processing time** `min_{k ≠ i} t k j` for job `j` excluding machine `i`
(`0` when `Machine` is a subsingleton). -/
@[expose] noncomputable def secondLowestTime [Fintype Machine] [DecidableEq Machine]
    (t : Machine → Job → ℝ) (i : Machine) (j : Job) : ℝ :=
  if h : (Finset.univ.erase i).Nonempty then
    (Finset.univ.erase i).inf' h fun k => t k j
  else
    0

@[simp]
theorem secondLowestTime_update [Fintype Machine] [DecidableEq Machine]
    (t : Machine → Job → ℝ) (i : Machine) (r : Job → ℝ) (j : Job) :
    secondLowestTime (Function.update t i r) i j = secondLowestTime t i j := by
  unfold secondLowestTime
  split_ifs with h
  · exact Finset.inf'_congr h rfl fun k hk =>
      by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · rfl

private theorem erase_univ_nonempty [Fintype Machine] [DecidableEq Machine] [Nontrivial Machine]
    (i : Machine) : (Finset.univ.erase i).Nonempty := by
  obtain ⟨k, hki⟩ := exists_ne i
  exact ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩⟩

theorem secondLowestTime_le_of_ne [Fintype Machine] [DecidableEq Machine] [Nontrivial Machine]
    (t : Machine → Job → ℝ) {i k : Machine} (hk : k ≠ i) (j : Job) :
    secondLowestTime t i j ≤ t k j := by
  have hne := erase_univ_nonempty i
  simp only [secondLowestTime, hne, ↓reduceDIte]
  exact Finset.inf'_le (fun m => t m j) (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)

theorem le_secondLowestTime_iff [Fintype Machine] [DecidableEq Machine] [Nontrivial Machine]
    {t : Machine → Job → ℝ} {i : Machine} {j : Job} {c : ℝ} :
    c ≤ secondLowestTime t i j ↔ ∀ k ≠ i, c ≤ t k j := by
  have hne := erase_univ_nonempty i
  simp only [secondLowestTime, hne, ↓reduceDIte, Finset.le_inf'_iff, Finset.mem_erase,
    Finset.mem_univ, and_true]

theorem le_secondLowestTime_of_minWorkAlloc_eq [LinearOrder Machine] [Fintype Machine]
    [Nontrivial Machine] {t : Machine → Job → ℝ} {i : Machine} {j : Job}
    (hwin : minWorkAlloc t j = i) : t i j ≤ secondLowestTime t i j := by
  rw [le_secondLowestTime_iff]
  intro k _
  rw [← hwin]
  exact minWorkAlloc_le t j k

theorem secondLowestTime_eq_of_minWorkAlloc_ne [LinearOrder Machine] [Fintype Machine]
    [Nontrivial Machine] {t : Machine → Job → ℝ} {i : Machine} {j : Job}
    (hlose : minWorkAlloc t j ≠ i) :
    secondLowestTime t i j = t (minWorkAlloc t j) j :=
  le_antisymm (secondLowestTime_le_of_ne t hlose j)
    (le_secondLowestTime_iff.mpr fun k _ => minWorkAlloc_le t j k)

/-- The **Nisan–Ronen `MinWork` mechanism** ([NisanRonen2001], Section 4): allocate each job `j` to
`minWorkAlloc t j`, and pay each machine `i` the sum of `secondLowestTime t i j` over all jobs `j`
assigned to `i`. -/
@[expose] noncomputable def minWorkMechanism [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] : Mechanism Machine Job where
  alloc := minWorkAlloc
  pay t i := ∑ j with minWorkAlloc t j = i, secondLowestTime t i j

/-- **Claim 4.2 of [NisanRonen2001]**: `minWorkMechanism` is dominant-strategy incentive compatible
on all real processing-time profiles. -/
theorem minWorkMechanism_isDSIC [LinearOrder Machine] [Fintype Machine] [Nonempty Machine]
    [Fintype Job] : (minWorkMechanism (Machine := Machine) (Job := Job)).IsDSIC := by
  rcases subsingleton_or_nontrivial Machine with hsub | hnontriv
  · intro i b r
    have hall : ∀ t : Machine → Job → ℝ, minWorkAlloc t = fun _ => i := fun t => by
      funext j
      exact Subsingleton.elim _ _
    simp only [Mechanism.utility, minWorkMechanism, hall, secondLowestTime_update, le_rfl]
  · intro i b r
    set b' := Function.update b i r
    have hrewrite : ∀ t : Machine → Job → ℝ,
        (minWorkMechanism (Machine := Machine) (Job := Job)).utility i r t =
          ∑ j : Job, if minWorkAlloc t j = i then secondLowestTime t i j - r j else 0 := by
      intro t
      simp only [Mechanism.utility, minWorkMechanism, rowLoad, Finset.sum_filter,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs <;> ring
    rw [hrewrite b, hrewrite b']
    refine Finset.sum_le_sum fun j _ => ?_
    rw [secondLowestTime_update]
    by_cases hwin' : minWorkAlloc b' j = i
    · have hle : r j ≤ secondLowestTime b i j := by
        simpa [b'] using le_secondLowestTime_of_minWorkAlloc_eq hwin'
      split_ifs <;> linarith
    · have hge : secondLowestTime b i j ≤ r j := by
        have h1 : secondLowestTime b' i j ≤ b' i j := by
          rw [secondLowestTime_eq_of_minWorkAlloc_ne hwin']
          exact minWorkAlloc_le b' j i
        simpa [b'] using h1
      split_ifs <;> linarith

/-- `minWorkMechanism` is individually rational (`0 ≤ utility i (t i) t`) whenever there are at
least two machines (`[Nontrivial Machine]`). -/
theorem minWorkMechanism_isIR [LinearOrder Machine] [Fintype Machine] [Nontrivial Machine]
    [Fintype Job] : (minWorkMechanism (Machine := Machine) (Job := Job)).IsIR := by
  intro i t
  rw [Mechanism.utility, minWorkMechanism, rowLoad]
  dsimp only
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun j hj => ?_
  have := le_secondLowestTime_of_minWorkAlloc_eq (Finset.mem_filter.mp hj).2
  linarith

/-- On nonnegative processing times with `[Nontrivial Machine]`, `minWorkMechanism` makes
nonnegative payments (`0 ≤ pay t i`). -/
theorem minWorkMechanism_pay_nonneg [LinearOrder Machine] [Fintype Machine] [Nontrivial Machine]
    [Fintype Job] {t : Machine → Job → ℝ} (ht : IsNonnegProfile t) (i : Machine) :
    0 ≤ minWorkMechanism.pay t i := by
  refine Finset.sum_nonneg fun j _ => ?_
  exact le_secondLowestTime_iff.mpr fun k _ => ht k j

/-! ### Groves / VCG characterization of `minWorkMechanism` -/

section MinWorkIsGroves

section GrovesPayment

variable [Fintype Machine] [DecidableEq Machine] [Nontrivial Machine] [Fintype Job]

/-- Machine-excluding Clarke pivot on `Job → Machine`: the maximum welfare
`max_{σ : Job → Finset.univ.erase i} ∑_{k ≠ i} B k σ` attainable by scheduling all jobs without
machine `i`. -/
@[expose] noncomputable def excludingPivot (i : Machine)
    (B : Machine → (Job → Machine) → ℝ) : ℝ :=
  letI := Classical.decEq Job
  have : Nonempty (Job → ↥(Finset.univ.erase i)) :=
    let ⟨k, hk⟩ := exists_ne i
    ⟨fun _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩⟩
  Finset.univ.sup' Finset.univ_nonempty
    fun σ : Job → ↥(Finset.univ.erase i) =>
      ∑ k ∈ Finset.univ.erase i, B k (fun j => (σ j).val)

/-- The pivot term excluding `m` ignores `m`'s own bid. -/
theorem excludingPivot_update (m : Machine) (B : Machine → (Job → Machine) → ℝ)
    (v : (Job → Machine) → ℝ) :
    excludingPivot m (Function.update B m v) = excludingPivot m B := by
  unfold excludingPivot
  exact Finset.sup'_congr _ rfl fun σ _ =>
    Finset.sum_apply_update_of_notMem (Finset.notMem_erase m Finset.univ)
      (fun _ (bid : (Job → Machine) → ℝ) => bid fun j => (σ j).val) B v

omit [Nontrivial Machine] in
private theorem sum_other_schedulingProfile (t : Machine → Job → ℝ) (i : Machine)
    (σ : Job → Machine) :
    (∑ k ∈ Finset.univ.erase i, schedulingProfile t k σ) =
      -∑ j with σ j ≠ i, t (σ j) j := by
  classical
  simp only [schedulingProfile, schedulingVal, rowLoad, Finset.sum_neg_distrib]
  congr 1
  have hcongr : ∀ k ∈ Finset.univ.erase i,
      (∑ j with σ j = k, t k j) = ∑ j with σ j = k, t (σ j) j :=
    fun k _ => Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
  rw [Finset.sum_congr rfl hcongr, ← Finset.sum_biUnion]
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [Finset.mem_biUnion, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_filter, true_and]
    exact ⟨fun ⟨k, hk, hσ⟩ => hσ ▸ hk, fun hne => ⟨σ j, hne, rfl⟩⟩
  · intro k₁ _ k₂ _ hne
    exact Finset.disjoint_filter.mpr fun j _ h1 h2 => hne (h1.symm.trans h2)

private theorem excludingPivot_schedulingProfile (t : Machine → Job → ℝ) (i : Machine) :
    excludingPivot i (schedulingProfile t) = -∑ j : Job, secondLowestTime t i j := by
  classical
  have herase := erase_univ_nonempty i
  have hall : ∀ σ : Job → ↥(Finset.univ.erase i),
      (Finset.univ.filter fun j => (σ j).val ≠ i) = Finset.univ := fun σ =>
    Finset.filter_true_of_mem fun j _ => (Finset.mem_erase.mp (σ j).property).1
  unfold excludingPivot
  refine le_antisymm (Finset.sup'_le _ _ fun σ _ => ?_) ?_
  · rw [sum_other_schedulingProfile, neg_le_neg_iff, hall]
    exact Finset.sum_le_sum fun j _ =>
      secondLowestTime_le_of_ne t (Finset.mem_erase.mp (σ j).property).1 j
  · have hex : ∀ j : Job, ∃ k : ↥(Finset.univ.erase i), t k.val j = secondLowestTime t i j := by
      intro j
      obtain ⟨k, hk, hmin⟩ := Finset.exists_mem_eq_inf' herase (fun k => t k j)
      exact ⟨⟨k, hk⟩, by simp [secondLowestTime, herase, hmin]⟩
    choose σ₀ hval using hex
    refine Finset.le_sup'_of_le _ (Finset.mem_univ σ₀) ?_
    rw [sum_other_schedulingProfile, hall]
    simp [hval]

omit [Nontrivial Machine] in
/-- Splitting `∑ j, secondLowestTime t i j` along a schedule `σ` that pays the second-lowest
time on every job it does not give to `i`. -/
private theorem sum_secondLowestTime_eq {t : Machine → Job → ℝ} {i : Machine}
    {σ : Job → Machine} (h : ∀ j, σ j ≠ i → secondLowestTime t i j = t (σ j) j) :
    ∑ j, secondLowestTime t i j =
      (∑ j with σ j = i, secondLowestTime t i j) + ∑ j with σ j ≠ i, t (σ j) j := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => σ j = i)]
  congr 1
  exact Finset.sum_congr rfl fun j hj => h j (Finset.mem_filter.mp hj).2

/-- **Groves / VCG payment formula on `schedulingProfile`**: for every welfare-maximizing outcome
rule `f` on `Job → Machine`, the Groves mechanism with the machine-excluding Clarke pivot
`excludingPivot` charges machine `i` `-∑_{f(B) j = i} secondLowestTime t i j` (i.e., pays
compensation equal to the sum of second-lowest processing times on the jobs won by `i`, matching
[NisanRonen2001], Section 4). -/
theorem groves_payment_schedulingProfile
    {f : (Machine → (Job → Machine) → ℝ) → (Job → Machine)}
    (hf : GameTheory.Mechanism.IsWelfareMaximizing f) (t : Machine → Job → ℝ) (i : Machine) :
    -(GameTheory.Mechanism.groves f excludingPivot).payment (schedulingProfile t) i =
      ∑ j with f (schedulingProfile t) j = i, secondLowestTime t i j := by
  simp only [GameTheory.Mechanism.groves, excludingPivot_schedulingProfile,
    sum_other_schedulingProfile]
  set σ := f (schedulingProfile t)
  have hopt : ∀ j k, t (σ j) j ≤ t k j := fun j k => by
    have := Classical.decEq Job
    have hw := hf (schedulingProfile t) (Function.update σ j k)
    rw [welfare_schedulingProfile, welfare_schedulingProfile, neg_le_neg_iff, totalWork, totalWork,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      Finset.sum_apply_update_of_mem (Finset.mem_univ j) (fun l m => t m l) σ k] at hw
    exact le_of_add_le_add_right hw
  have hother_eq : ∀ j, σ j ≠ i → secondLowestTime t i j = t (σ j) j := fun j hne =>
    le_antisymm (secondLowestTime_le_of_ne t hne j)
      (le_secondLowestTime_iff.mpr fun k _ => hopt j k)
  linarith [sum_secondLowestTime_eq hother_eq]

end GrovesPayment

/-- **`minWorkMechanism` is a Groves VCG mechanism**: there exists a welfare-maximizing outcome rule
`f` and agent-independent pivot `h` on `Job → Machine` whose pullback `ofGeneralMechanism (groves f
h)` equals `minWorkMechanism`. -/
theorem exists_groves_eq_minWorkMechanism [LinearOrder Machine] [Fintype Machine]
    [Nontrivial Machine] [Fintype Job] :
    ∃ (f : (Machine → (Job → Machine) → ℝ) → (Job → Machine))
      (h : Machine → (Machine → (Job → Machine) → ℝ) → ℝ),
      GameTheory.Mechanism.IsWelfareMaximizing f ∧
        (∀ m B v, h m (Function.update B m v) = h m B) ∧
        ofGeneralMechanism (GameTheory.Mechanism.groves f h) =
          minWorkMechanism (Machine := Machine) (Job := Job) := by
  classical
  obtain ⟨f₀, hf₀⟩ :=
    GameTheory.Mechanism.exists_isWelfareMaximizing (ι := Machine) (Ω := Job → Machine)
  let f : (Machine → (Job → Machine) → ℝ) → (Job → Machine) :=
    Function.extend schedulingProfile minWorkAlloc f₀
  have hsched_inj : Function.Injective (schedulingProfile (Machine := Machine) (Job := Job)) :=
    fun t' t ht' => by
    funext k j
    obtain ⟨k', hk'⟩ := exists_ne k
    let σ₁ : Job → Machine := fun l => if l = j then k else k'
    have h1 := congrFun (congrFun ht' k) σ₁
    simp only [schedulingProfile, schedulingVal, rowLoad, neg_inj] at h1
    have hsingle : ∀ m : Machine → Job → ℝ,
        (∑ l with σ₁ l = k, m k l) = m k j := fun m => by
      have hflt : (Finset.univ.filter fun l => σ₁ l = k) = {j} := by
        ext l
        by_cases hlj : l = j <;> simp [σ₁, hlj, hk']
      rw [hflt, Finset.sum_singleton]
    rwa [hsingle t', hsingle t] at h1
  have hf_sched : ∀ t, f (schedulingProfile t) = minWorkAlloc t :=
    fun t => hsched_inj.extend_apply minWorkAlloc f₀ t
  have hf_max : GameTheory.Mechanism.IsWelfareMaximizing f := by
    intro B σ
    by_cases hex : ∃ t, schedulingProfile t = B
    · obtain ⟨t, rfl⟩ := hex
      rw [hf_sched t, welfare_schedulingProfile, welfare_schedulingProfile, neg_le_neg_iff]
      exact totalWork_minWorkAlloc_le t σ
    · rw [show f B = f₀ B from Function.extend_apply' _ _ _ hex]
      exact hf₀ B σ
  refine ⟨f, excludingPivot, hf_max, excludingPivot_update, ?_⟩
  unfold ofGeneralMechanism minWorkMechanism
  simp only [Mechanism.mk.injEq]
  exact ⟨funext hf_sched, funext fun t => funext fun i => by
    rw [groves_payment_schedulingProfile hf_max t i, hf_sched t]⟩

end MinWorkIsGroves

/-! ### `MinWork` `n`-approximation upper bound and tightness -/

/-- **Claim 4.3 of [NisanRonen2001]**: on every nonnegative processing-time matrix, `minWorkAlloc`
achieves makespan at most `|Machine| * optMakespan t`. -/
theorem makespan_minWorkAlloc_le_card_mul_optMakespan [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] {t : Machine → Job → ℝ} (ht : IsNonnegProfile t) :
    makespan t (minWorkAlloc t) ≤ (Fintype.card Machine : ℝ) * optMakespan t := by
  obtain ⟨σ, hσ⟩ := exists_makespan_eq_optMakespan t
  calc
    makespan t (minWorkAlloc t) ≤ totalWork t (minWorkAlloc t) := makespan_le_totalWork ht _
    _ ≤ totalWork t σ := totalWork_minWorkAlloc_le t σ
    _ ≤ (Fintype.card Machine : ℝ) * makespan t σ := totalWork_le_card_mul_makespan t σ
    _ = (Fintype.card Machine : ℝ) * optMakespan t := by rw [hσ]

/-- **Approximation bound in Theorem 4.1 of [NisanRonen2001]**: `minWorkMechanism` is a DSIC
`|Machine|`-approximation mechanism on nonnegative processing-time profiles (polynomial-time
runtime / computability in Theorem 4.1 is not modeled here; `minWorkAlloc` and `minWorkMechanism`
are `noncomputable` over `ℝ`). -/
theorem minWorkMechanism_hasApproxRatioOn_nonneg [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] :
    (minWorkMechanism (Machine := Machine) (Job := Job)).HasApproxRatioOn IsNonnegProfile
      (Fintype.card Machine : ℝ) :=
  fun _ ht => makespan_minWorkAlloc_le_card_mul_optMakespan ht

/-- **Tightness of `MinWork`'s `n`-approximation**: when `|Machine| ≤ |Job|` and `[Nonempty
Machine]`, any approximation ratio `c` achieved by `minWorkMechanism` on strictly positive profiles
satisfies `|Machine| ≤ c` (`t i j = 1` on the smallest machine and `1 + ε` elsewhere). -/
theorem card_le_of_minWorkMechanism_hasApproxRatioOn [LinearOrder Machine] [Fintype Machine]
    [Nonempty Machine] [Fintype Job] (hcard : Fintype.card Machine ≤ Fintype.card Job)
    {c : ℝ}
    (happrox : (minWorkMechanism (Machine := Machine) (Job := Job)).HasApproxRatioOn
      IsPositiveProfile c) :
    (Fintype.card Machine : ℝ) ≤ c := by
  classical
  by_contra hc_not
  set n := Fintype.card Machine
  set c' := max c 0
  have hc'0 : 0 ≤ c' := le_max_right c 0
  have hc'n : c' < n := max_lt (not_le.1 hc_not) (by cast_linarith [@Fintype.card_pos Machine _ _])
  set k : ℝ := (Fintype.card Job : ℝ)
  set ε : ℝ := (n - c') / (2 * (c' + 1) * (k + 1))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hε_eq : 2 * (c' + 1) * (k + 1) * ε = n - c' := mul_div_cancel₀ _ (by positivity)
  let i₀ : Machine := Finset.univ.min' Finset.univ_nonempty
  obtain ⟨S, -, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Job)) hcard
  let eSM : S ≃ Machine := Fintype.equivOfCardEq (by simp [hScard, n])
  let t : Machine → Job → ℝ := fun i j => if i = i₀ then (if j ∈ S then 1 else ε) else 1 + ε
  have ht : IsPositiveProfile t := fun i j => by dsimp only [t]; split_ifs <;> linarith
  -- `MinWork` sends every job to `i₀`, whose load is at least `|S| = n`.
  have hall_i₀ : ∀ j, minWorkAlloc t j = i₀ := fun j => minWorkAlloc_eq_iff.mpr
    fun i hi => ⟨by simp only [t, hi, ↓reduceIte]; split_ifs <;> linarith,
      fun hlt => absurd (Finset.min'_le _ i (Finset.mem_univ i)) (not_le.mpr hlt)⟩
  have hmake : (n : ℝ) ≤ makespan t (minWorkAlloc t) := by
    refine le_trans ?_ (load_le_makespan t (minWorkAlloc t) i₀)
    calc
      (n : ℝ) = ∑ j ∈ S, t i₀ j := by simp +contextual [t, hScard, n]
      _ ≤ load t (minWorkAlloc t) i₀ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun j _ => by simp [hall_i₀ j]) fun j _ _ => (ht i₀ j).le
  -- The optimum places `S` bijectively on the machines and the rest on `i₀`.
  have hopt : optMakespan t ≤ 1 + ε + k * ε := by
    let σ : Job → Machine := fun j => if hj : j ∈ S then eSM ⟨j, hj⟩ else i₀
    refine (optMakespan_le_makespan t σ).trans (makespan_le_of_injOn S (by linarith) hε.le
      (fun j hj l hl h => ?_) (fun j _ => ?_) (fun j hj => ?_))
    · simp only [σ, Finset.mem_coe.mp hj, Finset.mem_coe.mp hl, ↓reduceDIte] at h
      simpa using eSM.injective h
    · simp only [t]; split_ifs <;> linarith
    · simp [σ, t, hj]
  have := (hmake.trans (happrox.max_zero t ht)).trans (mul_le_mul_of_nonneg_left hopt hc'0)
  nlinarith [mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one : c' ≤ c' + 1)
    (by positivity : 0 ≤ (k + 1) * ε)]

end MinWork

/-! ### Theorem 2: Nisan–Ronen `2`-approximation lower bound and boundary sharpness -/

section LowerBound

variable {Machine Job : Type*} [DecidableEq Machine] [Fintype Job] [Fintype Machine]

/-- **Theorem 4.4 of [NisanRonen2001]** ([Lavi2007], Exercise 12.2): if `2 ≤ Fintype.card Machine`
and `3 ≤ Fintype.card Job`, every deterministic scheduling mechanism `M` that is DSIC on strictly
positive processing times and achieves makespan approximation ratio `c` on strictly positive
profiles satisfies `2 ≤ c`. -/
theorem two_le_of_isDSICOn_positive_of_hasApproxRatioOn [Nonempty Machine]
    (hmach : 2 ≤ Fintype.card Machine) (hjob : 3 ≤ Fintype.card Job)
    (M : Mechanism Machine Job)
    (hdsic : M.IsDSICOn (fun _ => { r : Job → ℝ | ∀ j, 0 < r j }))
    {c : ℝ} (happrox : M.HasApproxRatioOn IsPositiveProfile c) :
    2 ≤ c := by
  classical
  by_contra hc_not
  -- Constants: `c' = max c 0 < 2`, `ε` small, and a prohibitive cost `L`.
  set c' := max c 0
  have hc'0 : 0 ≤ c' := le_max_right c 0
  have hc'2 : c' < 2 := max_lt (not_le.mp hc_not) two_pos
  have happrox' := happrox.max_zero
  have hk : (3 : ℝ) ≤ Fintype.card Job := by exact_mod_cast hjob
  set k : ℝ := (Fintype.card Job : ℝ)
  set ε : ℝ := (2 - c') / (4 * (k + 2))
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  have hε_eq : 4 * (k + 2) * ε = 2 - c' := mul_div_cancel₀ _ (by positivity)
  have hε4 : ε ≤ 1 / 4 := by nlinarith
  set L : ℝ := 2 * k
  -- The balanced core: two machines `P` and three jobs `J₃` of unit cost.
  obtain ⟨P, -, hP⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Machine)) hmach
  obtain ⟨J₃, -, hJ₃⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset Job)) hjob
  let t : Machine → Job → ℝ := fun i j => if i ∈ P then (if j ∈ J₃ then 1 else ε) else L
  have ht : IsPositiveProfile t := fun i j => by dsimp only [t]; split_ifs <;> linarith
  have hrow_le : ∀ i ∈ P, ∀ j, t i j ≤ 1 := fun i hi j => by
    simp only [t, hi, ↓reduceIte]; split_ifs <;> linarith
  -- A job never goes to a machine where it costs `L`, since `c' * ∑ l, t p l ≤ c' * k < L`.
  have hcheap : ∀ t' : Machine → Job → ℝ, IsPositiveProfile t' → ∀ p, (∀ j, t' p j ≤ 1) →
      ∀ j i, M.alloc t' j = i → t' i j < L := fun t' ht' p hp j i hi => by
    have hsum : ∑ l, t' p l ≤ k :=
      (Finset.sum_le_card_nsmul Finset.univ _ 1 fun l _ => hp l).trans_eq (by simp [k])
    nlinarith [hi ▸ happrox'.apply_alloc_le hc'0 ht' p j, mul_le_mul_of_nonneg_left hsum hc'0]
  set x := M.alloc t
  have hxP : ∀ j, x j ∈ P := fun j => by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by omega : 0 < P.card)
    by_contra h
    simpa [t, h] using hcheap t ht p (hrow_le p hp) j (x j) rfl
  -- Pigeonhole: some `iS ∈ P` receives two jobs `a ≠ b` of `J₃`; `iO` is the other machine.
  obtain ⟨iS, hiS, hab2⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to (n := 1)
    (fun j _ => hxP j) (by omega : P.card * 1 < J₃.card)
  obtain ⟨iO, hiO, hne⟩ := Finset.exists_mem_ne (by omega : 1 < P.card) iS
  obtain rfl : {iS, iO} = P := Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hiS, hiO]) (by rw [Finset.card_pair hne.symm, hP])
  replace hxP : ∀ j, x j = iS ∨ x j = iO := by simpa using hxP
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hab2
  simp only [Finset.mem_filter] at ha hb
  -- First perturbation: `iS` lowers `a, b` to `1 - ε` and its other jobs to `ε / 2`.
  let row₁ : Job → ℝ := fun j => if x j = iS then (if j = a ∨ j = b then 1 - ε else ε / 2) else L
  have hrow₁ : ∀ j, 0 < row₁ j := fun j => by dsimp only [row₁]; split_ifs <;> linarith
  let t₁ := Function.update t iS row₁
  have ht₁ : IsPositiveProfile t₁ := ht.update hrow₁
  have hx₁S : ∀ j, M.alloc t₁ j = iS ↔ x j = iS := hdsic.alloc_update_eq_iff ht hrow₁
    (fun j (hj : x j = iS) => by
      simp only [row₁, t, hj, Finset.mem_insert, true_or, ↓reduceIte]
      split_ifs with h h' <;> first | linarith | exact absurd (h.elim (· ▸ ha.1) (· ▸ hb.1)) h')
    (fun j (hj : x j ≠ iS) => by
      simp only [row₁, t, hj, Finset.mem_insert, true_or, ↓reduceIte]; split_ifs <;> linarith)
  have hx₁ : M.alloc t₁ = x := funext fun j => by
    set m := M.alloc t₁ j with hm
    have h₁ : m = iS ∨ m = iO := by
      by_contra h
      push Not at h
      have := hcheap t₁ ht₁ iO (fun l => by
        simpa [t₁, Function.update_of_ne hne] using hrow_le iO (by simp) l) j m hm.symm
      simp [t₁, t, h.1, h.2] at this
    have h₂ := hxP j
    have h₃ := hx₁S j
    grind
  -- Second perturbation: `iO` lowers its jobs to `ε / 2` and raises `a` to `1 + ε`.
  let row₂ : Job → ℝ := fun j => if x j = iO then ε / 2 else if j = a then 1 + ε else L
  have hrow₂ : ∀ j, 0 < row₂ j := fun j => by dsimp only [row₂]; split_ifs <;> linarith
  let t₂ := Function.update t₁ iO row₂
  have ht₂ : IsPositiveProfile t₂ := ht₁.update hrow₂
  have ht₁O : t₁ iO = t iO := Function.update_of_ne hne _ _
  have hx₂O : ∀ j, M.alloc t₂ j = iO ↔ M.alloc t₁ j = iO := hdsic.alloc_update_eq_iff ht₁ hrow₂
    (fun j hj => by
      rw [hx₁] at hj
      simp only [ht₁O, row₂, t, hj, Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte]
      split_ifs <;> linarith)
    (fun j hj => by
      rw [hx₁] at hj
      simp only [ht₁O, row₂, t, hj, Finset.mem_insert, Finset.mem_singleton, or_true, ↓reduceIte]
      split_ifs <;> linarith)
  rw [hx₁] at hx₂O
  have ht₂S : t₂ iS = row₁ := by simp [t₂, t₁, Function.update_of_ne hne.symm]
  have ht₂O : t₂ iO = row₂ := by simp [t₂]
  -- The mechanism still puts `a` and `b` on `iS` (or on a machine of cost `L`).
  have hmake : 2 - 2 * ε ≤ makespan t₂ (M.alloc t₂) := by
    set x₂ := M.alloc t₂
    by_cases h : x₂ a = iS ∧ x₂ b = iS
    · calc
        2 - 2 * ε = ∑ j ∈ {a, b}, t₂ iS j := by
          rw [Finset.sum_pair hab, ht₂S]; simp [row₁, ha.2, hb.2]; ring
        _ ≤ load t₂ x₂ iS := Finset.sum_le_sum_of_subset_of_nonneg
            (by simp [Finset.insert_subset_iff, h]) fun j _ _ => (ht₂ iS j).le
        _ ≤ makespan t₂ x₂ := load_le_makespan _ _ _
    · obtain ⟨z, hzS, hzO⟩ : ∃ z, x₂ z ≠ iS ∧ x₂ z ≠ iO := by
        have := (hx₂O a).not.mpr (by rw [ha.2]; exact hne.symm)
        have := (hx₂O b).not.mpr (by rw [hb.2]; exact hne.symm)
        grind
      calc
        2 - 2 * ε ≤ t₂ (x₂ z) z := by simp [t₂, t₁, t, hzS, hzO]; linarith
        _ ≤ makespan t₂ x₂ := entry_le_makespan ht₂.isNonnegProfile _ _
  -- Optimum: `a ↦ iO`, `b ↦ iS`, every other job stays where it costs `ε / 2`.
  have hopt : optMakespan t₂ ≤ 1 + ε + k * ε := by
    let σ : Job → Machine := fun j => if j = a then iO else if j = b then iS else x j
    refine (optMakespan_le_makespan t₂ σ).trans (makespan_le_of_injOn {a, b} (by linarith)
      hε.le ?_ ?_ ?_)
    · intro j hj l hl
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hj hl
      rcases hj with rfl | rfl <;> rcases hl with rfl | rfl <;>
        simp [σ, hab, hab.symm, hne, hne.symm]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simp [σ, ht₂O, row₂, ha.2, hne.symm]
      · rw [Finset.mem_singleton.mp hj]
        simp [σ, hab.symm, ht₂S, row₁, hb.2]; linarith
    · intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rcases hxP j with h | h
      · simp [σ, hj.1, hj.2, h, ht₂S, row₁]; linarith
      · simp [σ, hj.1, hj.2, h, ht₂O, row₂]; linarith
  -- `2 - 2ε ≤ c' (1 + (k + 1) ε)` contradicts the choice of `ε`.
  have := (hmake.trans (happrox' t₂ ht₂)).trans (mul_le_mul_of_nonneg_left hopt hc'0)
  nlinarith [mul_le_mul_of_nonneg_right hc'2.le (by positivity : 0 ≤ (k + 1) * ε)]

/-! ### Boundary sharpness: single-machine (`|Machine| = 1`) and single-job (`|Job| ≤ 1`) -/

/-- **Single-machine boundary (`|Machine| = 1`)**: when `[Subsingleton Machine]`, every schedule
equals the optimal makespan (`1`-approximation `< 2`), showing `2 ≤ Fintype.card Machine` is
necessary in `two_le_of_isDSICOn_positive_of_hasApproxRatioOn`. -/
theorem makespan_eq_optMakespan_of_subsingleton_machine [Nonempty Machine] [Subsingleton Machine]
    (t : Machine → Job → ℝ) (σ : Job → Machine) :
    makespan t σ = optMakespan t := by
  obtain ⟨σ', hσ'⟩ := exists_makespan_eq_optMakespan t
  have heq : σ = σ' := funext fun _ => Subsingleton.elim _ _
  rw [heq, hσ']

end LowerBound

/-- **Single-job boundary (`|Job| ≤ 1`)**: when `[Subsingleton Job]`, `minWorkAlloc` achieves exact
optimal makespan (`1`-approximation `< 2`) on every nonnegative profile, showing `|Job| > 1` is
necessary for any `> 1` inapproximability bound. -/
theorem makespan_minWorkAlloc_eq_optMakespan_of_subsingleton_job {Machine Job : Type*}
    [LinearOrder Machine] [Fintype Machine] [Nonempty Machine] [Fintype Job] [Subsingleton Job]
    {t : Machine → Job → ℝ} (ht : IsNonnegProfile t) :
    makespan t (minWorkAlloc t) = optMakespan t := by
  refine le_antisymm ?_ (optMakespan_le_makespan t (minWorkAlloc t))
  rw [le_optMakespan_iff]
  intro σ
  refine (makespan_le_totalWork ht (minWorkAlloc t)).trans ?_
  rcases isEmpty_or_nonempty Job with hempty | hneJ
  · have h0 : totalWork t (minWorkAlloc t) = 0 := by simp [totalWork]
    rw [h0]
    exact makespan_nonneg ht σ
  · obtain ⟨j₀⟩ := hneJ
    have huniv : (Finset.univ : Finset Job) = {j₀} := by
      ext j
      simp [Subsingleton.elim j j₀]
    have htot1 : totalWork t (minWorkAlloc t) = t (minWorkAlloc t j₀) j₀ := by
      simp [totalWork, huniv]
    rw [htot1]
    exact (minWorkAlloc_le t j₀ (σ j₀)).trans (entry_le_makespan ht σ j₀)

end Cslib.GameTheory.Scheduling
