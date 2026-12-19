/-
Copyright (c) 2026 Edward Lockhart. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Edward Lockhart
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.TimeSpace
public import CslibFrontier.Init
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Segment Schedules and Higher-Moment Query Bounds for Deterministic Branching Programs

This module equips canonical general (non-oblivious, multi-read) deterministic branching programs
`Cslib.BranchingPrograms.BranchingProgram ι α` with monotone `k`-segment decompositions
(`SegmentSchedule`, `SegmentSchedule.uniform`) built directly on `BranchingProgram.iterStep`,
`BranchingProgram.queriesAt`, `BranchingProgram.RunsInTime`, and `P.size ≤ 2 ^ S`, together with
higher-moment and Jensen inequalities controlling per-segment query distributions conditioned on
boundary state traces ([Ajtai1999]; [BeameSaksSunVee2003]):

* **Schedules & trace fibers**: `SegmentSchedule`, `SegmentSchedule.uniform`, `boundaryTrace`,
  `segQueries`, and `traceFiber`, with per-segment budget `card_segQueries_le`, global query
  partition `biUnion_segQueries`, trace-fiber output constancy `eval_eq_of_mem_traceFiber`, and
  locality `boundaryTrace_and_segQueries_eq_of_agree`.
* **Trace-fiber size moments & pruning**: Jensen `m`-th moment lower bounds
  `traceFiber_sum_moment_bound`, `traceFiber_sum_moment_bound_of_size_le`,
  `traceFiber_card_moment_bound_of_size_le`, and heavy-fiber mass bound
  `large_traceFiber_mass_bound`.
* **Conditional query frequencies & higher moments**: `traceWeight`, `queryProb`, `condQueryProb`,
  `heavyCoords`, `commonQueries`, and `subsetQueryProb`, with Markov heavy-coordinate bound
  `card_heavyCoords_le`, `m`-fold intersection moment identity
  `avg_card_commonQueries_eq_sum_condQueryProb_pow`, Jensen convexity
  `sum_queryProb_pow_le_trace_avg`, heavy-excision decay `sum_condQueryProb_pow_compl_heavy_le`,
  `r`-subset / `r`-tuple bounds `sum_cond_subsetQueryProb_powersetCard_le` and
  `sum_cond_tupleQueryProb_le`, and the packaged balanced-schedule summary
  `uniform_segment_decomposition_bounds`.

Because every definition targets `Cslib.BranchingPrograms.BranchingProgram ι α`, all bounds
compose directly with `Turing.MultiTapeTM.toBranchingProgram` and the time–space tradeoff
machinery in `CslibFrontier.Computability.BranchingProgram.TimeSpace`.

## References

* [M. Ajtai, *A non-linear time lower bound for Boolean branching programs*][Ajtai1999]
* [P. Beame, M. Saks, X. Sun, and E. Vee, *Time–space trade-off lower bounds for randomized
  computation of decision problems*][BeameSaksSunVee2003]
-/

public section

open scoped BigOperators

namespace Cslib.BranchingPrograms

/-! ## Segment Schedules -/

/-- A monotone partition of a time horizon `[0, T)` into `k` contiguous segments. -/
structure SegmentSchedule (T k : ℕ) where
  /-- Monotone boundary timestamps `0 = cut 0 ≤ cut 1 ≤ … ≤ cut k = T`. -/
  cut : Fin (k + 1) → ℕ
  /-- The initial boundary is `0`. -/
  cut_zero : cut 0 = 0
  /-- The final boundary is `T`. -/
  cut_last : cut (Fin.last k) = T
  /-- Boundaries are monotonically nondecreasing. -/
  mono : Monotone cut

namespace SegmentSchedule

/-- Length of the `j`-th segment `[cut j, cut (j + 1))`. -/
@[expose] def segLen {T k : ℕ} (sched : SegmentSchedule T k) (j : Fin k) : ℕ :=
  sched.cut j.succ - sched.cut j.castSucc

/-- The segment lengths sum to the total time horizon `T`. -/
theorem sum_segLen {T k : ℕ} (sched : SegmentSchedule T k) :
    ∑ j : Fin k, sched.segLen j = T := by
  have h : ∀ (m : ℕ) (f : Fin (m + 1) → ℕ), Monotone f →
      ∑ j : Fin m, (f j.succ - f j.castSucc) = f (Fin.last m) - f 0 := by
    intro m
    induction m with
    | zero =>
      intro f _
      simp
    | succ m ih =>
      intro f hf
      rw [Fin.sum_univ_castSucc]
      have h1 : ∀ i : Fin m, i.castSucc.succ = i.succ.castSucc := fun _ => Fin.ext rfl
      have h2 : (Fin.last m).succ = Fin.last (m + 1) := Fin.ext rfl
      have h3 : (0 : Fin (m + 1)).castSucc = 0 := Fin.ext rfl
      simp_rw [h1]
      rw [ih (fun i => f i.castSucc) (fun _ _ hab => hf hab), h2, h3]
      have hle1 : f 0 ≤ f (Fin.last m).castSucc := hf (Fin.zero_le _)
      have hle2 : f (Fin.last m).castSucc ≤ f (Fin.last (m + 1)) := hf (Fin.le_last _)
      omega
  unfold segLen
  rw [h k sched.cut sched.mono, sched.cut_last, sched.cut_zero, Nat.sub_zero]

/-- Canonical balanced schedule partitioning `[0, T)` into `k > 0` segments, each of length at most
`⌈T / k⌉ = (T + k - 1) / k`. -/
@[expose] def uniform (T k : ℕ) (hk : 0 < k) : SegmentSchedule T k where
  cut := fun j => j.val * T / k
  cut_zero := by simp
  cut_last := by
    change k * T / k = T
    exact Nat.mul_div_right T hk
  mono := fun _ _ hij => Nat.div_le_div_right (Nat.mul_le_mul_right T hij)

/-- Every segment of `SegmentSchedule.uniform T k hk` has length at most `(T + k - 1) / k`. -/
theorem segLen_uniform_le (T k : ℕ) (hk : 0 < k) (j : Fin k) :
    (uniform T k hk).segLen j ≤ (T + k - 1) / k := by
  simp only [segLen, uniform, Fin.val_succ, Fin.val_castSucc]
  set q := j.val * T / k
  set r := j.val * T % k
  have hqr : k * q + r = j.val * T := Nat.div_add_mod (j.val * T) k
  have hr : r < k := Nat.mod_lt _ hk
  have h1 : (j.val + 1) * T = k * q + (r + T) := by
    rw [Nat.add_mul, Nat.one_mul, ← hqr, Nat.add_assoc]
  rw [h1, Nat.mul_add_div hk, Nat.add_sub_cancel_left]
  exact Nat.div_le_div_right (by omega)

end SegmentSchedule

namespace BranchingProgram

variable {ι α : Type*}

/-! ## Boundary Traces, Per-Segment Queries, and Trace Fibers -/

private theorem queriesAt_add [DecidableEq ι] (P : BranchingProgram ι α) (x : ι → α) :
    ∀ (t₁ t₂ : ℕ) (v : Fin P.size),
      P.queriesAt v (t₁ + t₂) x =
        P.queriesAt v t₁ x ∪ P.queriesAt (P.iterStep x t₁ v) t₂ x
  | 0, _, _ => by simp [queriesAt]
  | t₁ + 1, t₂, v => by
    rw [Nat.succ_add]
    unfold queriesAt
    cases h : P.stepOf v with
    | sink b =>
      rw [iterStep_eq_self_of_sink P x h (t₁ + 1), Finset.empty_union]
      cases t₂ with
      | zero => rfl
      | succ t₂ => simp [h]
    | branch i next =>
      dsimp only
      have h1 : P.oneStep x v = next (x i) := by simp [oneStep, h]
      rw [iterStep_succ, h1, queriesAt_add P x t₁ t₂ (next (x i)), Finset.insert_union]
      cases t₂ <;> rfl

private theorem iterStep_and_queriesAt_eq_of_agree [DecidableEq ι] (P : BranchingProgram ι α)
    {x y : ι → α} :
    ∀ (len : ℕ) (v : Fin P.size),
      (∀ i ∈ P.queriesAt v len x, x i = y i) →
        P.iterStep x len v = P.iterStep y len v ∧ P.queriesAt v len x = P.queriesAt v len y
  | 0, _, _ => ⟨rfl, rfl⟩
  | len + 1, v, hagree => by
    unfold queriesAt at hagree ⊢
    cases h : P.stepOf v with
    | sink b =>
      exact ⟨by rw [iterStep_eq_self_of_sink P x h, iterStep_eq_self_of_sink P y h], rfl⟩
    | branch i next =>
      rw [h] at hagree
      have hi : x i = y i := hagree i (Finset.mem_insert_self i _)
      have hrest : ∀ j ∈ P.queriesAt (next (x i)) len x, x j = y j :=
        fun j hj => hagree j (Finset.mem_insert_of_mem hj)
      obtain ⟨hs, hq⟩ := iterStep_and_queriesAt_eq_of_agree P len (next (x i)) hrest
      refine ⟨?_, ?_⟩
      · rw [iterStep_succ, iterStep_succ]
        simp only [oneStep, h, ← hi]
        exact hs
      · dsimp only
        rw [← hi, hq]

/-- The boundary state trace of input `x` under `sched`, recording the node reached at the end of
each of the `k` segments (the initial node at `cut 0 = 0` is fixed to `P.start`). -/
@[expose] def boundaryTrace (P : BranchingProgram ι α) {T k : ℕ} (sched : SegmentSchedule T k)
    (x : ι → α) : Fin k → Fin P.size :=
  fun j => P.iterStep x (sched.cut j.succ) P.start

/-- Input coordinates queried by `P` on input `x` during the `j`-th segment
`[sched.cut j, sched.cut (j + 1))`. -/
@[expose] def segQueries [DecidableEq ι] (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (x : ι → α) (j : Fin k) : Finset ι :=
  P.queriesAt (P.iterStep x (sched.cut j.castSucc) P.start) (sched.segLen j) x

/-- Each segment queries at most `sched.segLen j` distinct coordinates. -/
theorem card_segQueries_le [DecidableEq ι] (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (x : ι → α) (j : Fin k) :
    (P.segQueries sched x j).card ≤ sched.segLen j :=
  P.card_queriesAt_le _ _ x

/-- The union of the per-segment query sets equals the set of all coordinates queried by `P` on `x`
during `[0, T)`. -/
theorem biUnion_segQueries [DecidableEq ι] (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (x : ι → α) :
    Finset.univ.biUnion (P.segQueries sched x) = P.queriesAt P.start T x := by
  suffices h : ∀ m (hm : m ≤ k),
      (Finset.univ.filter fun j : Fin k => j.val < m).biUnion (P.segQueries sched x) =
        P.queriesAt P.start (sched.cut ⟨m, Nat.lt_succ_of_le hm⟩) x by
    have h' := h k le_rfl
    have hfilter : (Finset.univ.filter fun j : Fin k => j.val < k) = Finset.univ := by
      ext j
      simp
    rwa [hfilter, show (⟨k, Nat.lt_succ_of_le le_rfl⟩ : Fin (k + 1)) = Fin.last k from rfl,
      sched.cut_last] at h'
  intro m hm
  induction m with
  | zero =>
    have h0 : (⟨0, Nat.lt_succ_of_le hm⟩ : Fin (k + 1)) = 0 := rfl
    rw [h0, sched.cut_zero]
    simp [queriesAt]
  | succ m ih =>
    have hm' : m ≤ k := Nat.le_of_succ_le hm
    have hsplit : (Finset.univ.filter fun j : Fin k => j.val < m + 1) =
        insert ⟨m, hm⟩ (Finset.univ.filter fun j : Fin k => j.val < m) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
      omega
    let jm : Fin k := ⟨m, hm⟩
    have hle : sched.cut jm.castSucc ≤ sched.cut jm.succ := sched.mono (Nat.le_succ m)
    have hadd : sched.cut jm.succ = sched.cut jm.castSucc + sched.segLen jm :=
      (Nat.add_sub_of_le hle).symm
    rw [hsplit, Finset.biUnion_insert, ih hm', Finset.union_comm]
    change P.queriesAt P.start (sched.cut jm.castSucc) x ∪ P.segQueries sched x jm =
      P.queriesAt P.start (sched.cut jm.succ) x
    rw [hadd, queriesAt_add, segQueries]

private theorem card_traceSpace (P : BranchingProgram ι α) (k : ℕ) :
    Fintype.card (Fin k → Fin P.size) = P.size ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Under a space bound `P.size ≤ 2 ^ S`, the number of boundary state traces is at most
`2 ^ (k * S)`. -/
theorem card_boundaryTrace_le_of_size_le (P : BranchingProgram ι α) {S : ℕ}
    (hS : P.size ≤ 2 ^ S) (k : ℕ) :
    Fintype.card (Fin k → Fin P.size) ≤ 2 ^ (k * S) := by
  calc
    Fintype.card (Fin k → Fin P.size) = P.size ^ k := P.card_traceSpace k
    _ ≤ (2 ^ S) ^ k := Nat.pow_le_pow_left hS k
    _ = 2 ^ (k * S) := by rw [← Nat.pow_mul, Nat.mul_comm]

/-- The trace fiber of an input set `A` realizing a fixed boundary state trace `τ`. -/
@[expose] def traceFiber (P : BranchingProgram ι α) {T k : ℕ} (sched : SegmentSchedule T k)
    (A : Finset (ι → α)) (τ : Fin k → Fin P.size) : Finset (ι → α) :=
  A.filter fun x => P.boundaryTrace sched x = τ

/-- Membership in `P.traceFiber sched A τ`. -/
@[simp] theorem mem_traceFiber (P : BranchingProgram ι α) {T k : ℕ} (sched : SegmentSchedule T k)
    (A : Finset (ι → α)) (τ : Fin k → Fin P.size) (x : ι → α) :
    x ∈ P.traceFiber sched A τ ↔ x ∈ A ∧ P.boundaryTrace sched x = τ :=
  Finset.mem_filter

/-- If `P.RunsInTime T`, then `P.eval` is constant on every trace fiber. -/
theorem eval_eq_of_mem_traceFiber (P : BranchingProgram ι α) {T k : ℕ}
    (hT : P.RunsInTime T) (sched : SegmentSchedule T k)
    (A : Finset (ι → α)) (τ : Fin k → Fin P.size) {x y : ι → α}
    (hx : x ∈ P.traceFiber sched A τ) (hy : y ∈ P.traceFiber sched A τ) :
    P.eval x = P.eval y := by
  cases k with
  | zero =>
    have hT0 : T = 0 := sched.cut_last.symm.trans sched.cut_zero
    subst hT0
    have hsink := P.stepOf_iterStep_eq_sink_of_evalTime_le x 0 P.start (hT x)
    exact (P.eval_eq_of_stepOf_iterStep_sink y 0 P.start hsink).symm
  | succ k =>
    have hx' : P.boundaryTrace sched x = τ := (Finset.mem_filter.mp hx).2
    have hy' : P.boundaryTrace sched y = τ := (Finset.mem_filter.mp hy).2
    let jLast : Fin (k + 1) := Fin.last k
    have hstate : P.iterStep x T P.start = P.iterStep y T P.start := by
      have h := congr_fun (hx'.trans hy'.symm) jLast
      simpa only [boundaryTrace, jLast, Fin.succ_last, sched.cut_last] using h
    have hsink := P.stepOf_iterStep_eq_sink_of_evalTime_le x T P.start (hT x)
    rw [hstate] at hsink
    exact (P.eval_eq_of_stepOf_iterStep_sink y T P.start hsink).symm

/-- Fiberwise summation of `f` over all boundary-trace fibers partitions the sum over `A`. -/
theorem sum_over_traceFiber {M : Type*} [AddCommMonoid M] (P : BranchingProgram ι α)
    {T k : ℕ} (sched : SegmentSchedule T k) (A : Finset (ι → α)) (f : (ι → α) → M) :
    ∑ τ : Fin k → Fin P.size, ∑ x ∈ P.traceFiber sched A τ, f x = ∑ x ∈ A, f x :=
  Finset.sum_fiberwise_of_maps_to (g := P.boundaryTrace sched) (fun _ _ => Finset.mem_univ _) f

/-- The cardinalities of the boundary-trace fibers sum to `A.card`. -/
theorem sum_card_traceFiber (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) :
    ∑ τ : Fin k → Fin P.size, (P.traceFiber sched A τ).card = A.card := by
  simpa using P.sum_over_traceFiber sched A (fun _ => (1 : ℕ))

/-- Global locality: if `y` agrees with `x` on every coordinate in `P.queriesAt P.start T x`, then
`x` and `y` share the same boundary state trace and per-segment query sets under `sched`. -/
theorem boundaryTrace_and_segQueries_eq_of_agree [DecidableEq ι] (P : BranchingProgram ι α)
    {T k : ℕ} (sched : SegmentSchedule T k) {x y : ι → α}
    (hagree : ∀ i ∈ P.queriesAt P.start T x, x i = y i) :
    P.boundaryTrace sched x = P.boundaryTrace sched y ∧
      P.segQueries sched x = P.segQueries sched y := by
  have hprefix : ∀ t ≤ T, P.iterStep x t P.start = P.iterStep y t P.start := by
    intro t ht
    refine (P.iterStep_and_queriesAt_eq_of_agree t P.start fun i hi => hagree i ?_).1
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [queriesAt_add]
    exact Finset.mem_union_left _ hi
  have hcut : ∀ j : Fin (k + 1), sched.cut j ≤ T :=
    fun j => (sched.mono (Fin.le_last j)).trans_eq sched.cut_last
  refine ⟨funext fun j => hprefix _ (hcut j.succ), funext fun j => ?_⟩
  simp only [segQueries]
  have hst := hprefix _ (hcut j.castSucc)
  rw [← hst]
  refine (P.iterStep_and_queriesAt_eq_of_agree (sched.segLen j) _ fun i hi => hagree i ?_).2
  rw [← P.biUnion_segQueries sched x]
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩

/-! ## Jensen and Trace-Fiber Higher-Moment Bounds -/

private theorem sum_pow_le_card_pow_mul_sum_pow {β : Type*} (s : Finset β) (hs : s.Nonempty)
    (f : β → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) {m : ℕ} (hm : 1 ≤ m) :
    (∑ a ∈ s, f a) ^ m ≤ (s.card : ℝ) ^ (m - 1) * ∑ a ∈ s, f a ^ m := by
  cases m with
  | zero => omega
  | succ k =>
    have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
    have h := Real.pow_arith_mean_le_arith_mean_pow s (fun _ => (s.card : ℝ)⁻¹) f
      (fun _ _ => by positivity) (by simp [hc.ne']) hf (k + 1)
    simp only [← Finset.mul_sum, mul_pow] at h
    have hmul := mul_le_mul_of_nonneg_left h (pow_nonneg hc.le (k + 1))
    have hlhs : (s.card : ℝ) ^ (k + 1) * ((s.card : ℝ)⁻¹ ^ (k + 1) * (∑ a ∈ s, f a) ^ (k + 1)) =
        (∑ a ∈ s, f a) ^ (k + 1) := by
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hc.ne', one_pow, one_mul]
    have hrhs : (s.card : ℝ) ^ (k + 1) * ((s.card : ℝ)⁻¹ * ∑ a ∈ s, f a ^ (k + 1)) =
        (s.card : ℝ) ^ k * ∑ a ∈ s, f a ^ (k + 1) := by
      rw [← mul_assoc, pow_succ, mul_assoc ((s.card : ℝ) ^ k), mul_inv_cancel₀ hc.ne', mul_one]
    rw [hlhs, hrhs] at hmul
    simpa only [Nat.add_sub_cancel] using hmul

/-- Higher-moment Jensen lower bound for trace-fiber sums of a nonnegative input statistic `f`. -/
theorem traceFiber_sum_moment_bound (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (f : (ι → α) → ℝ)
    (hf : ∀ x ∈ A, 0 ≤ f x) {m : ℕ} (hm : 1 ≤ m) :
    (∑ x ∈ A, f x) ^ m ≤
      (P.size : ℝ) ^ (k * (m - 1)) *
        ∑ τ : Fin k → Fin P.size, (∑ x ∈ P.traceFiber sched A τ, f x) ^ m := by
  have : Nonempty (Fin P.size) := ⟨P.start⟩
  have h := sum_pow_le_card_pow_mul_sum_pow (s := (Finset.univ : Finset (Fin k → Fin P.size)))
    Finset.univ_nonempty (fun τ => ∑ x ∈ P.traceFiber sched A τ, f x)
    (fun τ _ => Finset.sum_nonneg fun x hx => hf x (Finset.mem_filter.mp hx).1) hm
  rwa [P.sum_over_traceFiber sched A f, Finset.card_univ, P.card_traceSpace, Nat.cast_pow,
    ← pow_mul] at h

/-- Space-bounded form (`P.size ≤ 2 ^ S`) of the higher-moment trace-fiber sum inequality. -/
theorem traceFiber_sum_moment_bound_of_size_le (P : BranchingProgram ι α) {S T k : ℕ}
    (hS : P.size ≤ 2 ^ S) (sched : SegmentSchedule T k) (A : Finset (ι → α))
    (f : (ι → α) → ℝ) (hf : ∀ x ∈ A, 0 ≤ f x) {m : ℕ} (hm : 1 ≤ m) :
    (∑ x ∈ A, f x) ^ m ≤
      (2 : ℝ) ^ (k * S * (m - 1)) *
        ∑ τ : Fin k → Fin P.size, (∑ x ∈ P.traceFiber sched A τ, f x) ^ m := by
  refine (P.traceFiber_sum_moment_bound sched A f hf hm).trans ?_
  have hsum : 0 ≤ ∑ τ : Fin k → Fin P.size, (∑ x ∈ P.traceFiber sched A τ, f x) ^ m :=
    Finset.sum_nonneg fun _ _ =>
      pow_nonneg (Finset.sum_nonneg fun x hx => hf x (Finset.mem_of_mem_filter x hx)) m
  refine mul_le_mul_of_nonneg_right ?_ hsum
  have hcard : (P.size : ℝ) ≤ (2 : ℝ) ^ S := by exact_mod_cast hS
  calc
    (P.size : ℝ) ^ (k * (m - 1))
      ≤ ((2 : ℝ) ^ S) ^ (k * (m - 1)) := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _
    _ = (2 : ℝ) ^ (k * S * (m - 1)) := by rw [← pow_mul]; congr 1; ring

/-- Space-bounded higher-moment Jensen lower bound on trace-fiber cardinalities. -/
theorem traceFiber_card_moment_bound_of_size_le (P : BranchingProgram ι α) {S T k : ℕ}
    (hS : P.size ≤ 2 ^ S) (sched : SegmentSchedule T k) (A : Finset (ι → α))
    {m : ℕ} (hm : 1 ≤ m) :
    (A.card : ℝ) ^ m ≤
      (2 : ℝ) ^ (k * S * (m - 1)) *
        ∑ τ : Fin k → Fin P.size, ((P.traceFiber sched A τ).card : ℝ) ^ m := by
  simpa using
    P.traceFiber_sum_moment_bound_of_size_le hS sched A (fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one) hm

/-- Pruning small trace fibers: for any `θ ≥ 0`, the fibers of cardinality at least
`θ * A.card / P.size ^ k` collectively contain at least `(1 - θ) * A.card` inputs of `A`. -/
theorem large_traceFiber_mass_bound (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) {θ : ℝ} (hθ : 0 ≤ θ) :
    (1 - θ) * (A.card : ℝ) ≤
      ∑ τ ∈ Finset.univ.filter (fun τ : Fin k → Fin P.size =>
          θ * (A.card : ℝ) / (P.size : ℝ) ^ k ≤ ((P.traceFiber sched A τ).card : ℝ)),
        ((P.traceFiber sched A τ).card : ℝ) := by
  have hpos_size : 0 < P.size := Fin.pos P.start
  have hVpos : (0 : ℝ) < (P.size : ℝ) ^ k := by positivity
  set pred : (Fin k → Fin P.size) → Prop := fun τ =>
    θ * (A.card : ℝ) / (P.size : ℝ) ^ k ≤ ((P.traceFiber sched A τ).card : ℝ)
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := pred)
    (f := fun τ => ((P.traceFiber sched A τ).card : ℝ))
  have htotal : ∑ τ : Fin k → Fin P.size, ((P.traceFiber sched A τ).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast P.sum_card_traceFiber sched A
  have hlight :
      ∑ τ ∈ Finset.univ.filter (fun τ => ¬pred τ), ((P.traceFiber sched A τ).card : ℝ) ≤
        θ * (A.card : ℝ) := by
    calc
      ∑ τ ∈ Finset.univ.filter (fun τ => ¬pred τ), ((P.traceFiber sched A τ).card : ℝ)
        ≤ ∑ _τ ∈ Finset.univ.filter (fun τ => ¬pred τ),
            (θ * (A.card : ℝ) / (P.size : ℝ) ^ k) :=
          Finset.sum_le_sum fun τ hτ => le_of_not_ge (Finset.mem_filter.mp hτ).2
      _ = ((Finset.univ.filter (fun τ => ¬pred τ)).card : ℝ) *
            (θ * (A.card : ℝ) / (P.size : ℝ) ^ k) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (P.size : ℝ) ^ k * (θ * (A.card : ℝ) / (P.size : ℝ) ^ k) := by
          gcongr
          have hcard : (Finset.univ.filter (fun τ => ¬pred τ)).card ≤ P.size ^ k :=
            (Finset.card_filter_le _ _).trans_eq
              (Finset.card_univ.trans (P.card_traceSpace k))
          exact_mod_cast hcard
      _ = θ * (A.card : ℝ) := by field_simp
  linarith

/-! ## Conditional Query Frequencies, Heavy Coordinates, and Higher Moments -/

/-- Probability weight of trace fiber `τ` under the uniform distribution on `A`. -/
@[expose] noncomputable def traceWeight (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (τ : Fin k → Fin P.size) : ℝ :=
  ((P.traceFiber sched A τ).card : ℝ) / (A.card : ℝ)

/-- Fraction of inputs in `A` that query coordinate `i` during segment `j`. -/
@[expose] noncomputable def queryProb [DecidableEq ι] (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (j : Fin k) (i : ι) : ℝ :=
  ((A.filter fun x => i ∈ P.segQueries sched x j).card : ℝ) / (A.card : ℝ)

/-- Conditional probability that coordinate `i` is queried during segment `j`, given that the
input lies in the trace fiber `τ` of `A`. -/
@[expose] noncomputable def condQueryProb [DecidableEq ι] (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (τ : Fin k → Fin P.size)
    (j : Fin k) (i : ι) : ℝ :=
  P.queryProb sched (P.traceFiber sched A τ) j i

/-- The set of `η`-heavy coordinates in segment `j` conditioned on boundary trace `τ`. -/
@[expose] noncomputable def heavyCoords [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    {T k : ℕ} (sched : SegmentSchedule T k) (A : Finset (ι → α)) (τ : Fin k → Fin P.size)
    (j : Fin k) (η : ℝ) : Finset ι :=
  Finset.univ.filter fun i => η ≤ P.condQueryProb sched A τ j i

/-- Membership in `P.heavyCoords sched A τ j η`. -/
@[simp] theorem mem_heavyCoords [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (τ : Fin k → Fin P.size)
    (j : Fin k) (η : ℝ) (i : ι) :
    i ∈ P.heavyCoords sched A τ j η ↔ η ≤ P.condQueryProb sched A τ j i := by
  simp [heavyCoords]

/-- Trace weights are nonnegative. -/
theorem traceWeight_nonneg (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (τ : Fin k → Fin P.size) :
    0 ≤ P.traceWeight sched A τ := by
  unfold traceWeight
  positivity

/-- For any nonempty input set `A`, trace weights sum to `1`. -/
theorem sum_traceWeight (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) {A : Finset (ι → α)} (hA : A.Nonempty) :
    ∑ τ : Fin k → Fin P.size, P.traceWeight sched A τ = 1 := by
  simp only [traceWeight, ← Finset.sum_div]
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hA)
  rw [← Nat.cast_sum, P.sum_card_traceFiber sched A, div_self hcard]

/-- Empirical per-segment query probabilities are nonnegative. -/
theorem queryProb_nonneg [DecidableEq ι] (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (j : Fin k) (i : ι) :
    0 ≤ P.queryProb sched A j i := by
  unfold queryProb
  positivity

/-- Empirical per-segment query probabilities are at most `1`. -/
theorem queryProb_le_one [DecidableEq ι] (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (j : Fin k) (i : ι) :
    P.queryProb sched A j i ≤ 1 := by
  unfold queryProb
  refine div_le_one_of_le₀ ?_ (by positivity)
  exact_mod_cast Finset.card_filter_le A _

/-- Law of total probability decomposing `queryProb` over boundary-trace fibers for any nonempty
input set `A`. -/
theorem queryProb_eq_sum_traceWeight_mul_condQueryProb [DecidableEq ι]
    (P : BranchingProgram ι α) {T k : ℕ} (sched : SegmentSchedule T k)
    {A : Finset (ι → α)} (hA : A.Nonempty) (j : Fin k) (i : ι) :
    P.queryProb sched A j i =
      ∑ τ : Fin k → Fin P.size, P.traceWeight sched A τ * P.condQueryProb sched A τ j i := by
  have hterm : ∀ τ : Fin k → Fin P.size,
      P.traceWeight sched A τ * P.condQueryProb sched A τ j i =
        (((P.traceFiber sched A τ).filter fun x => i ∈ P.segQueries sched x j).card : ℝ) /
          (A.card : ℝ) := by
    intro τ
    unfold traceWeight condQueryProb queryProb
    by_cases hτ : (P.traceFiber sched A τ).card = 0
    · simp [Finset.card_eq_zero.mp hτ]
    · have hne : ((P.traceFiber sched A τ).card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hτ
      rw [div_mul_div_comm, mul_comm (A.card : ℝ) ((P.traceFiber sched A τ).card : ℝ),
        mul_div_mul_left _ _ hne]
  rw [Finset.sum_congr rfl fun τ _ => hterm τ, ← Finset.sum_div]
  unfold queryProb
  rw [div_left_inj₀ (Nat.cast_ne_zero.mpr hA.card_pos.ne'), ← Nat.cast_sum]
  congr 1
  simp_rw [Finset.card_filter]
  exact (P.sum_over_traceFiber sched A fun x => if i ∈ P.segQueries sched x j then 1 else 0).symm

private theorem sum_queryProb_eq_avg_card [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) {T k : ℕ} (sched : SegmentSchedule T k)
    (A : Finset (ι → α)) (j : Fin k) :
    ∑ i : ι, P.queryProb sched A j i =
      (∑ x ∈ A, ((P.segQueries sched x j).card : ℝ)) / (A.card : ℝ) := by
  unfold queryProb
  rw [← Finset.sum_div]
  congr 1
  rw [← Nat.cast_sum, ← Nat.cast_sum]
  congr 1
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- First-moment bound: for any nonempty trace fiber `τ`, the sum of conditional query
probabilities in segment `j` is at most `sched.segLen j`. -/
theorem sum_condQueryProb_le_segLen [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    {T k : ℕ} (sched : SegmentSchedule T k) (A : Finset (ι → α))
    (τ : Fin k → Fin P.size) (hτ : (P.traceFiber sched A τ).Nonempty) (j : Fin k) :
    ∑ i : ι, P.condQueryProb sched A τ j i ≤ (sched.segLen j : ℝ) := by
  unfold condQueryProb
  rw [P.sum_queryProb_eq_avg_card sched (P.traceFiber sched A τ) j]
  have hpos : (0 : ℝ) < ((P.traceFiber sched A τ).card : ℝ) := Nat.cast_pos.mpr hτ.card_pos
  rw [div_le_iff₀ hpos]
  calc
    ∑ x ∈ P.traceFiber sched A τ, ((P.segQueries sched x j).card : ℝ)
      ≤ ∑ _x ∈ P.traceFiber sched A τ, (sched.segLen j : ℝ) :=
        Finset.sum_le_sum fun x _ => by exact_mod_cast P.card_segQueries_le sched x j
    _ = (sched.segLen j : ℝ) * ((P.traceFiber sched A τ).card : ℝ) := by simp [mul_comm]

/-- Markov bound on the number of `η`-heavy coordinates in segment `j` conditioned on a nonempty
trace fiber `τ`. -/
theorem card_heavyCoords_le [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (τ : Fin k → Fin P.size)
    (hτ : (P.traceFiber sched A τ).Nonempty) (j : Fin k) (η : ℝ) :
    η * ((P.heavyCoords sched A τ j η).card : ℝ) ≤ (sched.segLen j : ℝ) := by
  calc
    η * ((P.heavyCoords sched A τ j η).card : ℝ)
      = ∑ _i ∈ P.heavyCoords sched A τ j η, η := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ P.heavyCoords sched A τ j η, P.condQueryProb sched A τ j i :=
        Finset.sum_le_sum fun _ hi => (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : ι, P.condQueryProb sched A τ j i :=
        Finset.sum_le_univ_sum_of_nonneg fun i =>
          P.queryProb_nonneg sched (P.traceFiber sched A τ) j i
    _ ≤ (sched.segLen j : ℝ) := P.sum_condQueryProb_le_segLen sched A τ hτ j

/-- Coordinates queried in segment `j` simultaneously by every input in an `m`-tuple `xs`. -/
@[expose] def commonQueries [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α) {T k m : ℕ}
    (sched : SegmentSchedule T k) (j : Fin k) (xs : Fin m → ι → α) : Finset ι :=
  Finset.univ.filter fun i => ∀ a : Fin m, i ∈ P.segQueries sched (xs a) j

private theorem sum_card_commonQueries_eq_sum_pow [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) {T k m : ℕ} (sched : SegmentSchedule T k)
    (F : Finset (ι → α)) (j : Fin k) :
    (∑ xs ∈ Fintype.piFinset (fun _ : Fin m => F), ((P.commonQueries sched j xs).card : ℝ)) =
      ∑ i : ι, ((F.filter fun x => i ∈ P.segQueries sched x j).card : ℝ) ^ m := by
  have h :
      (∑ xs ∈ Fintype.piFinset (fun _ : Fin m => F), (P.commonQueries sched j xs).card) =
        ∑ i : ι, (F.filter fun x => i ∈ P.segQueries sched x j).card ^ m := by
    simp_rw [commonQueries, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.card_filter]
    have hfilt :
        (Fintype.piFinset fun _ : Fin m => F).filter
            (fun xs => ∀ a : Fin m, i ∈ P.segQueries sched (xs a) j) =
          Fintype.piFinset (fun _ : Fin m => F.filter fun x => i ∈ P.segQueries sched x j) := by
      ext xs
      simp [Fintype.mem_piFinset, forall_and]
    rw [hfilt, Fintype.card_piFinset]
    simp
  simpa using congrArg (Nat.cast : ℕ → ℝ) h

/-- Expected `m`-fold query-intersection cardinality over a nonempty trace fiber equals the `m`-th
moment of the conditional query probabilities. -/
theorem avg_card_commonQueries_eq_sum_condQueryProb_pow [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) {T k m : ℕ} (sched : SegmentSchedule T k)
    (A : Finset (ι → α)) (τ : Fin k → Fin P.size) (hτ : (P.traceFiber sched A τ).Nonempty)
    (j : Fin k) :
    (∑ xs ∈ Fintype.piFinset (fun _ : Fin m => P.traceFiber sched A τ),
        ((P.commonQueries sched j xs).card : ℝ)) /
        ((P.traceFiber sched A τ).card : ℝ) ^ m =
      ∑ i : ι, P.condQueryProb sched A τ j i ^ m := by
  have hne : ((P.traceFiber sched A τ).card : ℝ) ^ m ≠ 0 :=
    pow_ne_zero m (Nat.cast_ne_zero.mpr hτ.card_pos.ne')
  rw [div_eq_iff hne, P.sum_card_commonQueries_eq_sum_pow sched (P.traceFiber sched A τ) j,
    Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by
    rw [condQueryProb, queryProb, div_pow, div_mul_cancel₀ _ hne]

/-- Conditioning on boundary state traces does not decrease the `m`-th moment of coordinate query
probabilities (Jensen's inequality). -/
theorem sum_queryProb_pow_le_trace_avg [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    {T k : ℕ} (sched : SegmentSchedule T k) {A : Finset (ι → α)} (hA : A.Nonempty)
    (j : Fin k) (m : ℕ) :
    ∑ i : ι, P.queryProb sched A j i ^ m ≤
      ∑ τ : Fin k → Fin P.size,
        P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m := by
  have hstep : ∀ i : ι,
      P.queryProb sched A j i ^ m ≤
        ∑ τ : Fin k → Fin P.size,
          P.traceWeight sched A τ * P.condQueryProb sched A τ j i ^ m := fun i => by
    rw [P.queryProb_eq_sum_traceWeight_mul_condQueryProb sched hA j i]
    exact Real.pow_arith_mean_le_arith_mean_pow Finset.univ
      (fun τ => P.traceWeight sched A τ) (fun τ => P.condQueryProb sched A τ j i)
      (fun τ _ => P.traceWeight_nonneg sched A τ) (P.sum_traceWeight sched hA)
      (fun τ _ => P.queryProb_nonneg sched (P.traceFiber sched A τ) j i) m
  calc
    ∑ i : ι, P.queryProb sched A j i ^ m
      ≤ ∑ i : ι, ∑ τ : Fin k → Fin P.size,
          P.traceWeight sched A τ * P.condQueryProb sched A τ j i ^ m :=
        Finset.sum_le_sum fun i _ => hstep i
    _ = ∑ τ : Fin k → Fin P.size,
          P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m := by
        rw [Finset.sum_comm]
        simp_rw [Finset.mul_sum]

/-- For every `m ≥ 1`, the trace-averaged `m`-th moment of conditional query probabilities in
segment `j` is at most `sched.segLen j`. -/
theorem trace_avg_condQueryProb_pow_le_segLen [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) {T k : ℕ} (sched : SegmentSchedule T k)
    {A : Finset (ι → α)} (hA : A.Nonempty) (j : Fin k) {m : ℕ} (hm : 1 ≤ m) :
    ∑ τ : Fin k → Fin P.size,
        P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m ≤
      (sched.segLen j : ℝ) := by
  calc
    ∑ τ : Fin k → Fin P.size,
        P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m
      ≤ ∑ τ : Fin k → Fin P.size, P.traceWeight sched A τ * (sched.segLen j : ℝ) := by
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases hτ : (P.traceFiber sched A τ).Nonempty
        · refine mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun i _ =>
              pow_le_pow_of_le_one (P.queryProb_nonneg sched (P.traceFiber sched A τ) j i)
                (P.queryProb_le_one sched (P.traceFiber sched A τ) j i) hm).trans ?_)
            (P.traceWeight_nonneg sched A τ)
          simpa only [pow_one, condQueryProb] using P.sum_condQueryProb_le_segLen sched A τ hτ j
        · simp [traceWeight, Finset.not_nonempty_iff_eq_empty.mp hτ]
    _ = (sched.segLen j : ℝ) := by
        rw [← Finset.sum_mul, P.sum_traceWeight sched hA, one_mul]

/-- After removing `η`-heavy coordinates (`η ≥ 0`) on a nonempty trace fiber `τ`, the `m`-th
moment (`m ≥ 1`) of conditional query probabilities decays by `η ^ (m - 1)`. -/
theorem sum_condQueryProb_pow_compl_heavy_le [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) {T k : ℕ} (sched : SegmentSchedule T k)
    (A : Finset (ι → α)) (τ : Fin k → Fin P.size) (hτ : (P.traceFiber sched A τ).Nonempty)
    (j : Fin k) {η : ℝ} (hη : 0 ≤ η) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.univ \ P.heavyCoords sched A τ j η, P.condQueryProb sched A τ j i ^ m ≤
      η ^ (m - 1) * (sched.segLen j : ℝ) := by
  have hle : ∀ i ∈ Finset.univ \ P.heavyCoords sched A τ j η,
      P.condQueryProb sched A τ j i ^ m ≤ η ^ (m - 1) * P.condQueryProb sched A τ j i := by
    intro i hi
    have hlt : P.condQueryProb sched A τ j i ≤ η :=
      le_of_not_ge (by simpa [heavyCoords] using hi)
    have hnn : 0 ≤ P.condQueryProb sched A τ j i :=
      P.queryProb_nonneg sched (P.traceFiber sched A τ) j i
    calc
      P.condQueryProb sched A τ j i ^ m
        = P.condQueryProb sched A τ j i ^ (m - 1) * P.condQueryProb sched A τ j i := by
          rw [← pow_succ, Nat.sub_add_cancel hm]
      _ ≤ η ^ (m - 1) * P.condQueryProb sched A τ j i :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hlt (m - 1)) hnn
  calc
    ∑ i ∈ Finset.univ \ P.heavyCoords sched A τ j η, P.condQueryProb sched A τ j i ^ m
      ≤ η ^ (m - 1) *
          ∑ i ∈ Finset.univ \ P.heavyCoords sched A τ j η, P.condQueryProb sched A τ j i := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hle
    _ ≤ η ^ (m - 1) * ∑ i : ι, P.condQueryProb sched A τ j i :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun i _ _ => P.queryProb_nonneg sched (P.traceFiber sched A τ) j i)
          (pow_nonneg hη (m - 1))
    _ ≤ η ^ (m - 1) * (sched.segLen j : ℝ) :=
        mul_le_mul_of_nonneg_left (P.sum_condQueryProb_le_segLen sched A τ hτ j)
          (pow_nonneg hη (m - 1))

/-- Summing across all `k` segments, the trace-averaged `m`-th moment of conditional query
probabilities dominates the unconditioned moment sum and is at most `T`. -/
theorem sum_segments_condQueryProb_pow_bounds [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) {T k : ℕ} (sched : SegmentSchedule T k)
    {A : Finset (ι → α)} (hA : A.Nonempty) {m : ℕ} (hm : 1 ≤ m) :
    (∑ j : Fin k, ∑ i : ι, P.queryProb sched A j i ^ m ≤
        ∑ τ : Fin k → Fin P.size, P.traceWeight sched A τ *
          ∑ j : Fin k, ∑ i : ι, P.condQueryProb sched A τ j i ^ m) ∧
      (∑ τ : Fin k → Fin P.size, P.traceWeight sched A τ *
          ∑ j : Fin k, ∑ i : ι, P.condQueryProb sched A τ j i ^ m ≤ (T : ℝ)) := by
  have hswap :
      ∑ τ : Fin k → Fin P.size, P.traceWeight sched A τ *
          ∑ j : Fin k, ∑ i : ι, P.condQueryProb sched A τ j i ^ m =
        ∑ j : Fin k, ∑ τ : Fin k → Fin P.size, P.traceWeight sched A τ *
          ∑ i : ι, P.condQueryProb sched A τ j i ^ m := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  refine ⟨Finset.sum_le_sum fun j _ => P.sum_queryProb_pow_le_trace_avg sched hA j m, ?_⟩
  calc
    ∑ j : Fin k, ∑ τ : Fin k → Fin P.size,
        P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m
      ≤ ∑ j : Fin k, (sched.segLen j : ℝ) :=
        Finset.sum_le_sum fun j _ => P.trace_avg_condQueryProb_pow_le_segLen sched hA j hm
    _ = (T : ℝ) := by rw [← Nat.cast_sum, sched.sum_segLen]

/-- Fraction of inputs in `A` whose segment-`j` query set contains the coordinate subset `R`. -/
@[expose] noncomputable def subsetQueryProb [DecidableEq ι] (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (j : Fin k) (R : Finset ι) : ℝ :=
  ((A.filter fun x => R ⊆ P.segQueries sched x j).card : ℝ) / (A.card : ℝ)

private theorem sum_subsetQueryProb_powersetCard_eq [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) {T k : ℕ} (sched : SegmentSchedule T k)
    (A : Finset (ι → α)) (j : Fin k) (r : ℕ) :
    ∑ R ∈ (Finset.univ : Finset ι).powersetCard r, P.subsetQueryProb sched A j R =
      (∑ x ∈ A, ((P.segQueries sched x j).card.choose r : ℝ)) / (A.card : ℝ) := by
  unfold subsetQueryProb
  rw [← Finset.sum_div, ← Nat.cast_sum, ← Nat.cast_sum]
  congr 2
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter, ← Finset.card_powersetCard]
  congr 1
  ext R
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
  exact and_comm

/-- Conditioned on any nonempty trace fiber `τ`, the sum over all `r`-subsets `R` of the
probability that every coordinate of `R` is queried in segment `j` is at most
`(sched.segLen j).choose r`. -/
theorem sum_cond_subsetQueryProb_powersetCard_le [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) {T k : ℕ} (sched : SegmentSchedule T k)
    (A : Finset (ι → α)) (τ : Fin k → Fin P.size) (hτ : (P.traceFiber sched A τ).Nonempty)
    (j : Fin k) (r : ℕ) :
    ∑ R ∈ (Finset.univ : Finset ι).powersetCard r,
        P.subsetQueryProb sched (P.traceFiber sched A τ) j R ≤
      ((sched.segLen j).choose r : ℝ) := by
  rw [P.sum_subsetQueryProb_powersetCard_eq]
  set F := P.traceFiber sched A τ
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hτ.card_pos
  rw [div_le_iff₀ hFpos]
  calc
    ∑ x ∈ F, ((P.segQueries sched x j).card.choose r : ℝ)
      ≤ ∑ _x ∈ F, ((sched.segLen j).choose r : ℝ) :=
        Finset.sum_le_sum fun x _ => by
          exact_mod_cast Nat.choose_le_choose r (P.card_segQueries_le sched x j)
    _ = ((sched.segLen j).choose r : ℝ) * (F.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Conditioned on any nonempty trace fiber `τ`, the sum over all ordered `r`-tuples `u : Fin r → ι`
of the probability that every coordinate of `u` is queried in segment `j` is at most
`(sched.segLen j : ℝ) ^ r`. -/
theorem sum_cond_tupleQueryProb_le [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    {T k : ℕ} (sched : SegmentSchedule T k) (A : Finset (ι → α))
    (τ : Fin k → Fin P.size) (hτ : (P.traceFiber sched A τ).Nonempty) (j : Fin k) (r : ℕ) :
    ∑ u : Fin r → ι,
        (((P.traceFiber sched A τ).filter fun x => ∀ l : Fin r, u l ∈ P.segQueries sched x j).card :
            ℝ) /
          ((P.traceFiber sched A τ).card : ℝ) ≤
      (sched.segLen j : ℝ) ^ r := by
  set F := P.traceFiber sched A τ
  have hFpos : (0 : ℝ) < (F.card : ℝ) := Nat.cast_pos.mpr hτ.card_pos
  rw [← Finset.sum_div, div_le_iff₀ hFpos]
  have hswap :
      ∑ u : Fin r → ι,
          (F.filter fun x => ∀ l : Fin r, u l ∈ P.segQueries sched x j).card =
        ∑ x ∈ F, (P.segQueries sched x j).card ^ r := by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.card_filter]
    have hset :
        (Finset.univ.filter fun u : Fin r → ι => ∀ l : Fin r, u l ∈ P.segQueries sched x j) =
          Fintype.piFinset (fun _ : Fin r => P.segQueries sched x j) := by
      ext u
      simp [Fintype.mem_piFinset]
    rw [hset, Fintype.card_piFinset]
    simp
  rw [show (∑ u : Fin r → ι,
        ((F.filter fun x => ∀ l : Fin r, u l ∈ P.segQueries sched x j).card : ℝ)) =
      ∑ x ∈ F, ((P.segQueries sched x j).card : ℝ) ^ r by exact_mod_cast hswap]
  calc
    ∑ x ∈ F, ((P.segQueries sched x j).card : ℝ) ^ r
      ≤ ∑ _x ∈ F, (sched.segLen j : ℝ) ^ r :=
        Finset.sum_le_sum fun x _ => by
          gcongr
          exact_mod_cast P.card_segQueries_le sched x j
    _ = (sched.segLen j : ℝ) ^ r * (F.card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-! ## Unified Balanced `k`-Segment Decomposition -/

/-- Balanced `k`-segment decomposition and higher-moment summary for any deterministic branching
program `P : BranchingProgram ι α` running in time `T` (`P.RunsInTime T`) with size
`P.size ≤ 2 ^ S`, partitioned into `k > 0` segments of length at most `(T + k - 1) / k`. -/
theorem uniform_segment_decomposition_bounds [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) {T S k : ℕ} (hT : P.RunsInTime T) (hS : P.size ≤ 2 ^ S)
    (hk : 0 < k) {A : Finset (ι → α)} (hA : A.Nonempty) {m : ℕ} (hm : 1 ≤ m) (r : ℕ) :
    let sched := SegmentSchedule.uniform T k hk
    (∀ (x : ι → α) (j : Fin k), (P.segQueries sched x j).card ≤ (T + k - 1) / k) ∧
    (Fintype.card (Fin k → Fin P.size) ≤ 2 ^ (k * S)) ∧
    (∀ (τ : Fin k → Fin P.size) (x y : ι → α),
      x ∈ P.traceFiber sched A τ → y ∈ P.traceFiber sched A τ → P.eval x = P.eval y) ∧
    ((A.card : ℝ) ^ m ≤ (2 : ℝ) ^ (k * S * (m - 1)) *
      ∑ τ : Fin k → Fin P.size, ((P.traceFiber sched A τ).card : ℝ) ^ m) ∧
    (∀ j : Fin k,
      ∑ i : ι, P.queryProb sched A j i ^ m ≤
        ∑ τ : Fin k → Fin P.size,
          P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m) ∧
    (∀ j : Fin k,
      ∑ τ : Fin k → Fin P.size,
          P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m ≤
        (((T + k - 1) / k : ℕ) : ℝ)) ∧
    (∀ (τ : Fin k → Fin P.size), (P.traceFiber sched A τ).Nonempty → ∀ (j : Fin k),
      ∑ R ∈ (Finset.univ : Finset ι).powersetCard r,
          P.subsetQueryProb sched (P.traceFiber sched A τ) j R ≤
        (((T + k - 1) / k).choose r : ℝ)) := by
  let sched := SegmentSchedule.uniform T k hk
  refine ⟨fun x j =>
      (P.card_segQueries_le sched x j).trans (SegmentSchedule.segLen_uniform_le T k hk j),
    P.card_boundaryTrace_le_of_size_le hS k,
    fun τ _ _ hx hy => P.eval_eq_of_mem_traceFiber hT sched A τ hx hy,
    P.traceFiber_card_moment_bound_of_size_le hS sched A hm,
    fun j => P.sum_queryProb_pow_le_trace_avg sched hA j m,
    fun j => (P.trace_avg_condQueryProb_pow_le_segLen sched hA j hm).trans
      (Nat.cast_le.mpr (SegmentSchedule.segLen_uniform_le T k hk j)),
    fun τ hτ j => (P.sum_cond_subsetQueryProb_powersetCard_le sched A τ hτ j r).trans
      (Nat.cast_le.mpr (Nat.choose_le_choose r (SegmentSchedule.segLen_uniform_le T k hk j)))⟩

end BranchingProgram

end Cslib.BranchingPrograms
