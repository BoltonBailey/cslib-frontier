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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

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
  have h1 := Fin.sum_univ_succ sched.cut
  have h2 := Fin.sum_univ_castSucc sched.cut
  have h3 : ∑ j : Fin k, sched.segLen j + ∑ j : Fin k, sched.cut j.castSucc =
      ∑ j : Fin k, sched.cut j.succ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (sched.mono j.castSucc_le_succ)
  rw [sched.cut_zero] at h1
  rw [sched.cut_last] at h2
  omega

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
  have h1 : (j.val + 1) * T = k * (j.val * T / k) + (j.val * T % k + T) := by
    rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc, Nat.div_add_mod]
  rw [h1, Nat.mul_add_div hk, Nat.add_sub_cancel_left]
  have hr : j.val * T % k < k := Nat.mod_lt _ hk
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
      cases t₂ <;> simp [h]
    | branch i next =>
      simp only [iterStep_succ, oneStep, h, queriesAt_add P x t₁ t₂, Finset.insert_union]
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
      obtain ⟨hs, hq⟩ := iterStep_and_queriesAt_eq_of_agree P len (next (x i))
        fun j hj => hagree j (Finset.mem_insert_of_mem hj)
      exact ⟨by simp only [iterStep_succ, oneStep, h, ← hi, hs], by simp only [← hi, hq]⟩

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
  induction k generalizing T with
  | zero =>
    have hT : T = 0 := sched.cut_last.symm.trans sched.cut_zero
    simp [hT, queriesAt]
  | succ k ih =>
    let sched' : SegmentSchedule (sched.cut (Fin.last k).castSucc) k :=
      ⟨sched.cut ∘ Fin.castSucc, sched.cut_zero, rfl, sched.mono.comp fun _ _ h => h⟩
    have hsplit : Finset.univ.biUnion (P.segQueries sched x) =
        Finset.univ.biUnion (P.segQueries sched' x) ∪ P.segQueries sched x (Fin.last k) := by
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
      exact ⟨fun ⟨a, ha⟩ => Fin.lastCases (motive := fun j => i ∈ P.segQueries sched x j → _)
        Or.inr (fun b hb => Or.inl ⟨b, hb⟩) a ha,
        fun h => h.elim (fun ⟨b, hb⟩ => ⟨b.castSucc, hb⟩) (fun h => ⟨Fin.last k, h⟩)⟩
    rw [hsplit, ih sched', segQueries, ← queriesAt_add, SegmentSchedule.segLen,
      Nat.add_sub_of_le (sched.mono (Fin.castSucc_le_succ _)), Fin.succ_last, sched.cut_last]

private theorem card_traceSpace (P : BranchingProgram ι α) (k : ℕ) :
    Fintype.card (Fin k → Fin P.size) = P.size ^ k := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

/-- Under a space bound `P.size ≤ 2 ^ S`, the number of boundary state traces is at most
`2 ^ (k * S)`. -/
theorem card_boundaryTrace_le_of_size_le (P : BranchingProgram ι α) {S : ℕ}
    (hS : P.size ≤ 2 ^ S) (k : ℕ) :
    Fintype.card (Fin k → Fin P.size) ≤ 2 ^ (k * S) := by
  rw [P.card_traceSpace, Nat.mul_comm, Nat.pow_mul]
  exact Nat.pow_le_pow_left hS k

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
  have hstate : P.iterStep x T P.start = P.iterStep y T P.start := by
    cases k with
    | zero => simp [sched.cut_last.symm.trans sched.cut_zero]
    | succ k =>
      have h := congr_fun ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm)
        (Fin.last k)
      simpa only [boundaryTrace, Fin.succ_last, sched.cut_last] using h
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
  have hprefix (j : Fin (k + 1)) :
      P.iterStep x (sched.cut j) P.start = P.iterStep y (sched.cut j) P.start := by
    refine (P.iterStep_and_queriesAt_eq_of_agree (sched.cut j) P.start fun i hi => hagree i ?_).1
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ((sched.mono (Fin.le_last j)).trans_eq sched.cut_last)
    rw [hd, queriesAt_add]
    exact Finset.mem_union_left _ hi
  refine ⟨funext fun j => hprefix j.succ, funext fun j => ?_⟩
  rw [segQueries, segQueries, ← hprefix j.castSucc]
  refine (P.iterStep_and_queriesAt_eq_of_agree (sched.segLen j) _ fun i hi => hagree i ?_).2
  rw [← P.biUnion_segQueries sched x]
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hi⟩

/-! ## Jensen and Trace-Fiber Higher-Moment Bounds -/

/-- Higher-moment Jensen lower bound for trace-fiber sums of a nonnegative input statistic `f`. -/
theorem traceFiber_sum_moment_bound (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (f : (ι → α) → ℝ)
    (hf : ∀ x ∈ A, 0 ≤ f x) {m : ℕ} (hm : 1 ≤ m) :
    (∑ x ∈ A, f x) ^ m ≤
      (P.size : ℝ) ^ (k * (m - 1)) *
        ∑ τ : Fin k → Fin P.size, (∑ x ∈ P.traceFiber sched A τ, f x) ^ m := by
  have hV : (0 : ℝ) < (P.size : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (Fin.pos P.start)) k
  have hw : ∑ _τ : Fin k → Fin P.size, ((P.size : ℝ) ^ k)⁻¹ = 1 := by
    simp [P.card_traceSpace, hV.ne']
  have h := Real.pow_arith_mean_le_arith_mean_pow Finset.univ (fun _ => ((P.size : ℝ) ^ k)⁻¹)
    (fun τ => ∑ x ∈ P.traceFiber sched A τ, f x) (fun _ _ => by positivity) hw
    (fun τ _ => Finset.sum_nonneg fun x hx => hf x (Finset.mem_filter.mp hx).1) m
  have hm' : ((P.size : ℝ) ^ k) ^ m = ((P.size : ℝ) ^ k) ^ (m - 1) * (P.size : ℝ) ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel hm]
  simp only [← Finset.mul_sum, P.sum_over_traceFiber] at h
  simp only [inv_mul_eq_div, div_pow] at h
  rw [div_le_div_iff₀ (pow_pos hV m) hV, hm', ← mul_assoc, mul_le_mul_iff_left₀ hV, mul_comm,
    ← pow_mul] at h
  exact h

/-- Space-bounded form (`P.size ≤ 2 ^ S`) of the higher-moment trace-fiber sum inequality. -/
theorem traceFiber_sum_moment_bound_of_size_le (P : BranchingProgram ι α) {S T k : ℕ}
    (hS : P.size ≤ 2 ^ S) (sched : SegmentSchedule T k) (A : Finset (ι → α))
    (f : (ι → α) → ℝ) (hf : ∀ x ∈ A, 0 ≤ f x) {m : ℕ} (hm : 1 ≤ m) :
    (∑ x ∈ A, f x) ^ m ≤
      (2 : ℝ) ^ (k * S * (m - 1)) *
        ∑ τ : Fin k → Fin P.size, (∑ x ∈ P.traceFiber sched A τ, f x) ^ m := by
  refine (P.traceFiber_sum_moment_bound sched A f hf hm).trans ?_
  have hcard : (P.size : ℝ) ≤ (2 : ℝ) ^ S := by exact_mod_cast hS
  rw [mul_comm k S, mul_assoc, pow_mul (2 : ℝ)]
  gcongr
  exact Finset.sum_nonneg fun _ _ =>
    pow_nonneg (Finset.sum_nonneg fun x hx => hf x (Finset.mem_of_mem_filter x hx)) m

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
  have hVpos : (0 : ℝ) < (P.size : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr (Fin.pos P.start)) k
  set pred : (Fin k → Fin P.size) → Prop := fun τ =>
    θ * (A.card : ℝ) / (P.size : ℝ) ^ k ≤ ((P.traceFiber sched A τ).card : ℝ)
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := pred)
    (f := fun τ => ((P.traceFiber sched A τ).card : ℝ))
  have htotal : ∑ τ : Fin k → Fin P.size, ((P.traceFiber sched A τ).card : ℝ) = (A.card : ℝ) := by
    exact_mod_cast P.sum_card_traceFiber sched A
  have hcard : ((Finset.univ.filter (fun τ => ¬pred τ)).card : ℝ) ≤ (P.size : ℝ) ^ k := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq
      (Finset.card_univ.trans (P.card_traceSpace k))
  have hlight :
      ∑ τ ∈ Finset.univ.filter (fun τ => ¬pred τ), ((P.traceFiber sched A τ).card : ℝ) ≤
        θ * (A.card : ℝ) := by
    calc _ ≤ ∑ _τ ∈ Finset.univ.filter (fun τ => ¬pred τ), (θ * (A.card : ℝ) / (P.size : ℝ) ^ k) :=
          Finset.sum_le_sum fun τ hτ => le_of_not_ge (Finset.mem_filter.mp hτ).2
      _ = ((Finset.univ.filter (fun τ => ¬pred τ)).card : ℝ) *
            (θ * (A.card : ℝ) / (P.size : ℝ) ^ k) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (P.size : ℝ) ^ k * (θ * (A.card : ℝ) / (P.size : ℝ) ^ k) := by gcongr
      _ = θ * (A.card : ℝ) := mul_div_cancel₀ _ hVpos.ne'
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
    0 ≤ P.traceWeight sched A τ :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- For any nonempty input set `A`, trace weights sum to `1`. -/
theorem sum_traceWeight (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) {A : Finset (ι → α)} (hA : A.Nonempty) :
    ∑ τ : Fin k → Fin P.size, P.traceWeight sched A τ = 1 := by
  simp only [traceWeight, ← Finset.sum_div, ← Nat.cast_sum, P.sum_card_traceFiber]
  exact div_self (Nat.cast_ne_zero.mpr hA.card_pos.ne')

/-- Empirical per-segment query probabilities are nonnegative. -/
theorem queryProb_nonneg [DecidableEq ι] (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (j : Fin k) (i : ι) :
    0 ≤ P.queryProb sched A j i :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Empirical per-segment query probabilities are at most `1`. -/
theorem queryProb_le_one [DecidableEq ι] (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (j : Fin k) (i : ι) :
    P.queryProb sched A j i ≤ 1 :=
  div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le A _)) (Nat.cast_nonneg _)

/-- Law of total probability decomposing `queryProb` over boundary-trace fibers for any nonempty
input set `A`. -/
theorem queryProb_eq_sum_traceWeight_mul_condQueryProb [DecidableEq ι]
    (P : BranchingProgram ι α) {T k : ℕ} (sched : SegmentSchedule T k)
    {A : Finset (ι → α)} (hA : A.Nonempty) (j : Fin k) (i : ι) :
    P.queryProb sched A j i =
      ∑ τ : Fin k → Fin P.size, P.traceWeight sched A τ * P.condQueryProb sched A τ j i := by
  have _ := hA
  have hterm (τ : Fin k → Fin P.size) :
      P.traceWeight sched A τ * P.condQueryProb sched A τ j i =
        (((P.traceFiber sched A τ).filter fun x => i ∈ P.segQueries sched x j).card : ℝ) /
          (A.card : ℝ) := by
    unfold traceWeight condQueryProb queryProb
    by_cases hτ : (P.traceFiber sched A τ).card = 0
    · simp [Finset.card_eq_zero.mp hτ]
    · rw [div_mul_div_comm, mul_comm (A.card : ℝ),
        mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hτ)]
  simp_rw [hterm, ← Finset.sum_div, queryProb, ← Nat.cast_sum, Finset.card_filter]
  rw [P.sum_over_traceFiber]

private theorem sum_filter_card_div_le {β : Type*} (S : Finset β) {F : Finset (ι → α)}
    (hF : F.Nonempty) (R : β → (ι → α) → Prop) [∀ b x, Decidable (R b x)] {B : ℝ}
    (hB : ∀ x ∈ F, ((S.filter fun b => R b x).card : ℝ) ≤ B) :
    ∑ b ∈ S, ((F.filter fun x => R b x).card : ℝ) / (F.card : ℝ) ≤ B := by
  rw [← Finset.sum_div, div_le_iff₀ (Nat.cast_pos.mpr hF.card_pos)]
  have hswap : ∑ b ∈ S, (F.filter fun x => R b x).card =
      ∑ x ∈ F, (S.filter fun b => R b x).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  calc ∑ b ∈ S, ((F.filter fun x => R b x).card : ℝ)
      = ∑ x ∈ F, ((S.filter fun b => R b x).card : ℝ) := by exact_mod_cast hswap
    _ ≤ ∑ _x ∈ F, B := Finset.sum_le_sum hB
    _ = B * (F.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- First-moment bound: for any nonempty trace fiber `τ`, the sum of conditional query
probabilities in segment `j` is at most `sched.segLen j`. -/
theorem sum_condQueryProb_le_segLen [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    {T k : ℕ} (sched : SegmentSchedule T k) (A : Finset (ι → α))
    (τ : Fin k → Fin P.size) (hτ : (P.traceFiber sched A τ).Nonempty) (j : Fin k) :
    ∑ i : ι, P.condQueryProb sched A τ j i ≤ (sched.segLen j : ℝ) :=
  sum_filter_card_div_le Finset.univ hτ (fun i x => i ∈ P.segQueries sched x j) fun x _ => by
    simpa [Finset.filter_mem_eq_inter] using P.card_segQueries_le sched x j

/-- Markov bound on the number of `η`-heavy coordinates in segment `j` conditioned on a nonempty
trace fiber `τ`. -/
theorem card_heavyCoords_le [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (τ : Fin k → Fin P.size)
    (hτ : (P.traceFiber sched A τ).Nonempty) (j : Fin k) (η : ℝ) :
    η * ((P.heavyCoords sched A τ j η).card : ℝ) ≤ (sched.segLen j : ℝ) := by
  have h1 : η * ((P.heavyCoords sched A τ j η).card : ℝ) ≤
      ∑ i ∈ P.heavyCoords sched A τ j η, P.condQueryProb sched A τ j i := by
    simpa [nsmul_eq_mul, mul_comm] using
      Finset.card_nsmul_le_sum (P.heavyCoords sched A τ j η) _ η fun _ hi =>
        (Finset.mem_filter.mp hi).2
  exact h1.trans <| (Finset.sum_le_univ_sum_of_nonneg fun i =>
    P.queryProb_nonneg sched _ j i).trans (P.sum_condQueryProb_le_segLen sched A τ hτ j)

/-- Coordinates queried in segment `j` simultaneously by every input in an `m`-tuple `xs`. -/
@[expose] def commonQueries [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α) {T k m : ℕ}
    (sched : SegmentSchedule T k) (j : Fin k) (xs : Fin m → ι → α) : Finset ι :=
  Finset.univ.filter fun i => ∀ a : Fin m, i ∈ P.segQueries sched (xs a) j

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
  have _ := hτ
  set F := P.traceFiber sched A τ
  have hsum : ∑ xs ∈ Fintype.piFinset (fun _ : Fin m => F), (P.commonQueries sched j xs).card =
      ∑ i : ι, (F.filter fun x => i ∈ P.segQueries sched x j).card ^ m := by
    simp_rw [commonQueries, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hfilt : (Fintype.piFinset fun _ : Fin m => F).filter
        (fun xs => ∀ a : Fin m, i ∈ P.segQueries sched (xs a) j) =
        Fintype.piFinset (fun _ : Fin m => F.filter fun x => i ∈ P.segQueries sched x j) := by
      ext xs
      simp [Fintype.mem_piFinset, forall_and]
    rw [← Finset.card_filter, hfilt, Fintype.card_piFinset]
    simp
  rw [← Nat.cast_sum, hsum]
  simp only [F, condQueryProb, queryProb, div_pow, ← Finset.sum_div, Nat.cast_sum, Nat.cast_pow]

/-- Conditioning on boundary state traces does not decrease the `m`-th moment of coordinate query
probabilities (Jensen's inequality). -/
theorem sum_queryProb_pow_le_trace_avg [Fintype ι] [DecidableEq ι] (P : BranchingProgram ι α)
    {T k : ℕ} (sched : SegmentSchedule T k) {A : Finset (ι → α)} (hA : A.Nonempty)
    (j : Fin k) (m : ℕ) :
    ∑ i : ι, P.queryProb sched A j i ^ m ≤
      ∑ τ : Fin k → Fin P.size,
        P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m := by
  calc ∑ i : ι, P.queryProb sched A j i ^ m
      ≤ ∑ i : ι, ∑ τ, P.traceWeight sched A τ * P.condQueryProb sched A τ j i ^ m :=
        Finset.sum_le_sum fun i _ => by
          rw [P.queryProb_eq_sum_traceWeight_mul_condQueryProb sched hA j i]
          exact Real.pow_arith_mean_le_arith_mean_pow Finset.univ _ _
            (fun τ _ => P.traceWeight_nonneg sched A τ) (P.sum_traceWeight sched hA)
            (fun τ _ => P.queryProb_nonneg sched _ j i) m
    _ = _ := by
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
  calc ∑ τ, P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m
      ≤ ∑ τ, P.traceWeight sched A τ * (sched.segLen j : ℝ) := Finset.sum_le_sum fun τ _ => by
        by_cases hτ : (P.traceFiber sched A τ).Nonempty
        · refine mul_le_mul_of_nonneg_left
            ((Finset.sum_le_sum fun i _ => pow_le_pow_of_le_one
              (P.queryProb_nonneg sched _ j i) (P.queryProb_le_one sched _ j i) hm).trans
              (by simpa only [pow_one, condQueryProb] using
                P.sum_condQueryProb_le_segLen sched A τ hτ j))
            (P.traceWeight_nonneg sched A τ)
        · simp [traceWeight, Finset.not_nonempty_iff_eq_empty.mp hτ]
    _ = (sched.segLen j : ℝ) := by rw [← Finset.sum_mul, P.sum_traceWeight sched hA, one_mul]

/-- After removing `η`-heavy coordinates (`η ≥ 0`) on a nonempty trace fiber `τ`, the `m`-th
moment (`m ≥ 1`) of conditional query probabilities decays by `η ^ (m - 1)`. -/
theorem sum_condQueryProb_pow_compl_heavy_le [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) {T k : ℕ} (sched : SegmentSchedule T k)
    (A : Finset (ι → α)) (τ : Fin k → Fin P.size) (hτ : (P.traceFiber sched A τ).Nonempty)
    (j : Fin k) {η : ℝ} (hη : 0 ≤ η) {m : ℕ} (hm : 1 ≤ m) :
    ∑ i ∈ Finset.univ \ P.heavyCoords sched A τ j η, P.condQueryProb sched A τ j i ^ m ≤
      η ^ (m - 1) * (sched.segLen j : ℝ) := by
  calc ∑ i ∈ Finset.univ \ P.heavyCoords sched A τ j η, P.condQueryProb sched A τ j i ^ m
      ≤ ∑ i ∈ Finset.univ \ P.heavyCoords sched A τ j η,
          η ^ (m - 1) * P.condQueryProb sched A τ j i := Finset.sum_le_sum fun i hi => by
        have hlt : P.condQueryProb sched A τ j i ≤ η := le_of_not_ge (by simpa using hi)
        have hnn := P.queryProb_nonneg sched (P.traceFiber sched A τ) j i
        rw [← Nat.sub_add_cancel hm, pow_succ]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn hlt _) hnn
    _ = η ^ (m - 1) * ∑ i ∈ Finset.univ \ P.heavyCoords sched A τ j η,
          P.condQueryProb sched A τ j i := (Finset.mul_sum ..).symm
    _ ≤ η ^ (m - 1) * ∑ i : ι, P.condQueryProb sched A τ j i :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_univ_sum_of_nonneg fun i =>
          P.queryProb_nonneg sched _ j i) (pow_nonneg hη _)
    _ ≤ η ^ (m - 1) * (sched.segLen j : ℝ) :=
        mul_le_mul_of_nonneg_left (P.sum_condQueryProb_le_segLen sched A τ hτ j) (pow_nonneg hη _)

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
  have hswap : ∑ τ, P.traceWeight sched A τ * ∑ j : Fin k, ∑ i : ι,
        P.condQueryProb sched A τ j i ^ m =
      ∑ j : Fin k, ∑ τ, P.traceWeight sched A τ * ∑ i : ι, P.condQueryProb sched A τ j i ^ m := by
    simp_rw [Finset.mul_sum]
    exact Finset.sum_comm
  rw [hswap]
  exact ⟨Finset.sum_le_sum fun j _ => P.sum_queryProb_pow_le_trace_avg sched hA j m,
    (Finset.sum_le_sum fun j _ =>
      P.trace_avg_condQueryProb_pow_le_segLen sched hA j hm).trans_eq
      (by rw [← Nat.cast_sum, sched.sum_segLen])⟩

/-- Fraction of inputs in `A` whose segment-`j` query set contains the coordinate subset `R`. -/
@[expose] noncomputable def subsetQueryProb [DecidableEq ι] (P : BranchingProgram ι α) {T k : ℕ}
    (sched : SegmentSchedule T k) (A : Finset (ι → α)) (j : Fin k) (R : Finset ι) : ℝ :=
  ((A.filter fun x => R ⊆ P.segQueries sched x j).card : ℝ) / (A.card : ℝ)

/-- Conditioned on any nonempty trace fiber `τ`, the sum over all `r`-subsets `R` of the
probability that every coordinate of `R` is queried in segment `j` is at most
`(sched.segLen j).choose r`. -/
theorem sum_cond_subsetQueryProb_powersetCard_le [Fintype ι] [DecidableEq ι]
    (P : BranchingProgram ι α) {T k : ℕ} (sched : SegmentSchedule T k)
    (A : Finset (ι → α)) (τ : Fin k → Fin P.size) (hτ : (P.traceFiber sched A τ).Nonempty)
    (j : Fin k) (r : ℕ) :
    ∑ R ∈ (Finset.univ : Finset ι).powersetCard r,
        P.subsetQueryProb sched (P.traceFiber sched A τ) j R ≤
      ((sched.segLen j).choose r : ℝ) :=
  sum_filter_card_div_le ((Finset.univ : Finset ι).powersetCard r) hτ
    (fun R x => R ⊆ P.segQueries sched x j) fun x _ => by
    have hfilt : ((Finset.univ : Finset ι).powersetCard r).filter
        (fun R => R ⊆ P.segQueries sched x j) = (P.segQueries sched x j).powersetCard r := by
      ext R
      simp [and_comm]
    rw [hfilt, Finset.card_powersetCard]
    exact_mod_cast Nat.choose_le_choose r (P.card_segQueries_le sched x j)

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
      (sched.segLen j : ℝ) ^ r :=
  sum_filter_card_div_le Finset.univ hτ
    (fun (u : Fin r → ι) x => ∀ l : Fin r, u l ∈ P.segQueries sched x j) fun x _ => by
    have hset :
        (Finset.univ.filter fun u : Fin r → ι => ∀ l : Fin r, u l ∈ P.segQueries sched x j) =
        Fintype.piFinset (fun _ : Fin r => P.segQueries sched x j) := by
      ext u
      simp [Fintype.mem_piFinset]
    rw [hset, Fintype.card_piFinset]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow]
    gcongr
    exact_mod_cast P.card_segQueries_le sched x j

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
