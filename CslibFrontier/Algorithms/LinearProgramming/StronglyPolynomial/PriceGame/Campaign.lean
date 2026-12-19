/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.ChargingTransfer
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Moment
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.PoolSchedule
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.TrialExecution
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGameModel
public import CslibFrontier.Init
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.TrialCharging
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Extremal-Price Game Campaign, Greedy Exception Phases, and Unconditional Sign Recovery

This module assembles the outer adaptive learning campaign of Section 7 and proves the
designated-anchor sign-recovery component of Theorem 2 (Extremal prices, p. 6; Sections 4–7 of
[OpenAI2026StronglyPolynomialLP]) together with its polynomial query bound. Specifically,
`Campaign` uses a single uniformly signed active set with a designated anchor and individual
Boolean queries, whereas the source Theorem 2 receives label vectors and returns a price vector
meeting all consistent demands; the Lean query-height bound is also distinct from the source's
polynomial bit time, and fixed RAM program, instruction-count, and intermediate bit-size
obligations remain tracked under #18393:

1. Adaptive representative replacement bounds across all public skeletons (`Learning.Reset`).
2. Greedy exception epochs, chronological interval ordering, contiguous good-trial segments,
   transcript exception traces, and persistent catalogue identifiers (`Phases`, `Phases.Trace`).
3. Public campaign horizon, recursive outer-trial driver, fixed-share failure budgets, reduction
   from per-round guarantees to majority correctness, and unconditional sign recovery and query
   bounds for the reference binary-scaling transshipment strategy (`Campaign`).

## Main definitions

Inside `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame`:

* `Phases.origin`, `Phases.exceptional`, `Phases.events`, `Phases.tag`:
  greedy representative-reset epochs and trial tagging into exceptional ticks and good blocks.
* `Phases.eventAt`, `Phases.epochStart`, `Phases.Segment`, `Phases.segment`:
  chronological ordering of exceptional trials and contiguous good-interval decompositions.
* `Phases.Trace`, `Phases.Trace.chosen`, `Phases.Trace.miss`, `Phases.Trace.budget`,
  `Phases.Trace.trialTag`, `Phases.Trace.expertId`, `Phases.Trace.fromHidden`:
  transcript-level comparison disagreements and permanent catalogue identifiers on good segments.
* `Campaign.inputSize`, `Campaign.rounds`:
  public campaign input size `N + R.size + 1` and effective trial count `(inputSize N R) ^ 300`.
* `Campaign.population`, `Campaign.AvailableMarkets`, `Campaign.runRound`, `Campaign.strategy`,
  `Campaign.referenceStrategy`, `Campaign.failedTrial`, `Campaign.RoundGuarantees`:
  the executable outer campaign strategy, reference market instantiation, and per-round analysis
  interface.

## Main results

* `Learning.Reset.number_of_changes`, `Learning.Reset.polynomial_bound`:
  polynomial upper bound on the number of comparison-disagreement resets across all skeletons.
* `Phases.Trace.exception_count`, `Phases.Trace.stable_block_selection`,
  `Phases.Trace.segment_selection`:
  fixed-degree exception budget and persistent comparison-preserving IDs across every good block.
* `Campaign.score_budget`, `Campaign.charged_segment_bound`, `Campaign.good_segment_bound`,
  `Campaign.correct_of_roundGuarantees`:
  fixed-share score budgets on contiguous good segments and majority correctness from per-round
  probe and charging guarantees.
* `Campaign.guarantees`, `Campaign.recover_sign`:
  designated-anchor sign-recovery component of Theorem 2 (p. 6) on a single uniformly signed active
  set with individual Boolean queries (whereas the source Theorem 2 receives label vectors and
  returns a price vector meeting all consistent demands).
* `Campaign.recursive_query_bound`, `Campaign.recursive_query_bound_machine`:
  fixed-degree polynomial worst-case query bounds `(inputSize N R) ^ 1510` and
  `2 ^ 1510 * (N + (R + 1).log2 + 1) ^ 1510` (distinct from the source's polynomial bit time).

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Theorem 2 (Extremal prices, p. 6) and Sections 4–7
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.PriceGame.{LearningReset,Phases,PhasesOrder}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{PhasesSegment,PhasesTrace,PhasesIds}`, and
  `OAI.Optimization.LinearProgramming.PriceGame.{CampaignRounds,Campaign,CampaignRecovery}` and
  `OAI.Optimization.LinearProgramming.PriceGame.RecursiveRecovery`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame

/-! ## Number of mistaken representative changes across actual skeletons -/

namespace Learning

namespace Reset

open Finset

/-- The integer widths begin below `2 * R`; this estimate expresses the logarithmic
charge bound directly in the binary input length. -/
theorem log_range_le_bits {R : ℕ} (hR : 0 < R) :
    Real.log (2 * (R : ℝ)) ≤ 1 + (R.size : ℝ) := by
  have hpow : (R : ℝ) ≤ (2 : ℝ) ^ R.size := by exact_mod_cast (Nat.lt_size_self R).le
  have h₁ : 2 * (R : ℝ) ≤ (2 : ℝ) ^ (1 + R.size) := by
    simpa only [pow_add, pow_one] using
      mul_le_mul_of_nonneg_left hpow (by norm_num : (0 : ℝ) ≤ 2)
  have h₂ := Real.log_le_log (by positivity : (0 : ℝ) < 2 * (R : ℝ)) h₁
  rw [Real.log_pow] at h₂
  have hlog : Real.log 2 ≤ 1 := by
    linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    Real.log (2 * (R : ℝ)) ≤ ((1 + R.size : ℕ) : ℝ) * Real.log 2 := h₂
    _ ≤ ((1 + R.size : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    _ = 1 + (R.size : ℝ) := by rw [mul_one, Nat.cast_add, Nat.cast_one]

private theorem all_skeletons_le (N : ℕ) :
    Fintype.card (Skeleton N) ≤ (Skeleton.enumerate N).length := by
  classical
  have h : (univ : Finset (Skeleton N)) ⊆ (Skeleton.enumerate N).toFinset :=
    fun s _ => List.mem_toFinset.mpr (Skeleton.mem_enumerate s)
  simpa only [card_univ] using (card_le_card h).trans (List.toFinset_card_le _)

private theorem skeleton_changes_sum_le {N R T : ℕ} (hR : 0 < R)
    (hchanges : (T : ℝ) ≤ ∑ s : Skeleton N, ((s.sources.card + 1 : ℕ) : ℝ) ^ 2 *
      (1 + ((s.sources.card : ℝ) + 1) * Real.log (2 * R))) :
    T ≤ (Skeleton.enumerate N).length * 66 ^ 2 * (1 + 66 * (1 + R.size)) := by
  have hlog := log_range_le_bits hR
  have hlog₀ : 0 ≤ Real.log (2 * (R : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (show 1 ≤ 2 * R by omega))
  have htotal : (T : ℝ) ≤ (Fintype.card (Skeleton N) : ℝ) * 66 ^ 2 *
      (1 + 66 * (1 + (R.size : ℝ))) := by
    calc
      (T : ℝ) ≤ _ := hchanges
      _ ≤ ∑ _s : Skeleton N, (66 : ℝ) ^ 2 * (1 + 66 * (1 + (R.size : ℝ))) := by
        apply sum_le_sum
        intro s _
        have hpN : s.sources.card + 1 ≤ 66 := Nat.succ_le_succ s.card_sources_le
        have hp : (s.sources.card : ℝ) + 1 ≤ 66 := by exact_mod_cast hpN
        simp only [Nat.cast_add, Nat.cast_one]
        apply mul_le_mul (pow_le_pow_left₀ (by positivity) hp 2)
        · exact add_le_add le_rfl (mul_le_mul hp hlog hlog₀ (by norm_num))
        · exact add_nonneg zero_le_one (mul_nonneg (by positivity) hlog₀)
        · norm_num
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring
  have hNat : T ≤ Fintype.card (Skeleton N) * 66 ^ 2 * (1 + 66 * (1 + R.size)) := by
    exact_mod_cast htotal
  exact hNat.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (all_skeletons_le N)))

/-- At each replacement, some genuinely issued probe compares the currently selected
representative differently from the bounded hidden integer assignment. Histories can be
adaptive and can jump over any number of successful trials between two replacements. -/
theorem number_of_changes {N : ℕ} (R T : ℕ) (hR : 0 < R) (P : Fin N → ℤ)
    (hP : ∀ i, 1 ≤ P i ∧ P i ≤ (R : ℤ) + 1) (hist : ℕ → List (Probe N))
    (retain : ∀ t < T, hist t ⊆ hist (t + 1))
    (wrong : ∀ t < T, ∃ (s : Skeleton N) (q : Test N),
      q ∈ (hist (t + 1)).flatMap s.testsAt ∧
      compare (featureValue (Pool.selectedExpert R s (hist t) P).raw q.feature) q.threshold ≠
      compare (featureValue (fun i => (P i : ℚ)) q.feature) q.threshold) :
    T ≤ (Skeleton.enumerate N).length * 66 ^ 2 * (1 + 66 * (1 + R.size)) := by
  by_cases hT : T = 0
  · subst hT
    exact Nat.zero_le _
  obtain ⟨s₀, q₀, _⟩ := wrong 0 (by omega)
  have hex (t : ℕ) : ∃ (s : Skeleton N) (q : Test N), t < T →
      q ∈ (hist (t + 1)).flatMap s.testsAt ∧
      compare (featureValue (Pool.selectedExpert R s (hist t) P).raw q.feature) q.threshold ≠
      compare (featureValue (fun i => (P i : ℚ)) q.feature) q.threshold := by
    by_cases ht : t < T
    · obtain ⟨s, q, h⟩ := wrong t ht
      exact ⟨s, q, fun _ => h⟩
    · exact ⟨s₀, q₀, fun h => (ht h).elim⟩
  let ss : ℕ → Skeleton N := fun t => (hex t).choose
  let qs : ℕ → Test N := fun t => (hex t).choose_spec.choose
  have hq (t : ℕ) (ht : t < T) := (hex t).choose_spec.choose_spec ht
  have hchanges := Selections.number_of_changes (fun s : Skeleton N => s.sources.card)
    R T hR (fun _ => 0) (fun s => Compact.pack s P)
    (fun s => Compact.pack_zero s P) (fun s => Compact.pack_int_box s R P hP)
    (fun s t => Compact.thresholds s (hist t))
    (fun s t ht => Compact.thresholds_mono s (retain t ht)) ss
    (fun t => Compact.endpoints (ss t) (qs t).feature) (fun t => (qs t).threshold)
    (fun t ht => Compact.threshold_mem _ _ _ (hq t ht).1) (by
      intro t ht
      have hm := (hq t ht).1
      have hw := (hq t ht).2
      change compare (featureValue (Compact.unpack (ss t) (Pool.selectedCompact R (ss t)
        (hist t) P)) (qs t).feature) _ ≠ _ at hw
      rw [Compact.featureValue_unpack (ss t) (hist (t + 1)) (qs t) hm _
        (Pool.selectedCompact_zero R (ss t) (hist t) P),
        Compact.featureValue_pack (ss t) (hist (t + 1)) (qs t) hm,
        ← Compact.pack_intCast] at hw
      exact hw)
  exact skeleton_changes_sum_le hR hchanges

/-- An explicit polynomial in the dimension and the binary length of the range. -/
theorem polynomial_bound {N : ℕ} (hN : 0 < N) (R : ℕ) :
    (Skeleton.enumerate N).length * 66 ^ 2 * (1 + 66 * (1 + R.size)) ≤
      ((N + 1) * (2 * ((2 * N ^ 2) ^ 64 * (1 + (N + 1) * (2 * N ^ 2))))) *
        66 ^ 2 * (1 + 66 * (1 + R.size)) := by
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  apply (Skeleton.length_enumerate_le _ hN).trans
  have hD : States.Mass.depth N ≤ N + 1 := Nat.succ_le_succ (Nat.log2_le_self N)
  gcongr

end Reset

end Learning

/-! ## Greedy exception epochs, interval ordering, and contiguous good segments -/

namespace Phases

section Epochs

/-- The trial at which the current crop of representatives was selected. -/
@[expose] def origin (miss : ℕ → ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t + 1 => if miss (origin miss t) t then t + 1 else origin miss t

/-- Whether trial `t` triggers a comparison disagreement against its current epoch origin. -/
@[expose] def exceptional (miss : ℕ → ℕ → Bool) (t : ℕ) : Bool :=
  miss (origin miss t) t

/-- The epoch origin never exceeds the current trial index. -/
theorem origin_le (miss : ℕ → ℕ → Bool) (t : ℕ) : origin miss t ≤ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (if exceptional miss t then t + 1 else origin miss t) ≤ t + 1
    split <;> omega

/-- One-step recurrence for `origin` expressed in terms of `exceptional`. -/
@[scoped grind =]
theorem origin_succ (miss : ℕ → ℕ → Bool) (t : ℕ) :
    origin miss (t + 1) = if exceptional miss t then t + 1 else origin miss t := rfl

/-- If no exceptional trial occurs on `[u, v)`, then `origin` stays constant from `u` to `v`. -/
theorem origin_const (miss : ℕ → ℕ → Bool) {u v : ℕ} (huv : u ≤ v)
    (good : ∀ k, u ≤ k → k < v → exceptional miss k = false) :
    origin miss v = origin miss u := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v huv ih =>
    rw [origin_succ, good v huv (Nat.lt_succ_self _), ite_eq_right Bool.false_ne_true]
    exact ih (fun k h₁ h₂ => good k h₁ (Nat.lt_succ_of_lt h₂))

/-- Exceptional trial times among the first `T` trials. -/
@[expose] def events (miss : ℕ → ℕ → Bool) (T : ℕ) : Finset ℕ :=
  (Finset.range T).filter fun t => exceptional miss t = true

/-- Membership characterization of `events miss T`. -/
@[simp, scoped grind =]
theorem mem_events {miss : ℕ → ℕ → Bool} {T t : ℕ} :
    t ∈ events miss T ↔ t < T ∧ exceptional miss t = true := by
  simp only [events, Finset.mem_filter, Finset.mem_range]

/-- The set of exceptional trials grows monotonically with the horizon. -/
theorem events_mono (miss : ℕ → ℕ → Bool) {s t : ℕ} (hle : s ≤ t) :
    events miss s ⊆ events miss t := by
  intro x hx
  exact mem_events.mpr ⟨(mem_events.mp hx).1.trans_le hle, (mem_events.mp hx).2⟩

/-- The cumulative count of exceptional trials is monotone in the horizon. -/
theorem count_mono (miss : ℕ → ℕ → Bool) :
    Monotone fun t => (events miss t).card :=
  fun _ _ h => Finset.card_le_card (events_mono miss h)

/-- Advancing the horizon by one trial increases the exception count by `1` iff trial `t` is
exceptional. -/
theorem count_succ (miss : ℕ → ℕ → Bool) (t : ℕ) :
    (events miss (t + 1)).card = (events miss t).card + if exceptional miss t then 1 else 0 := by
  cases h : exceptional miss t <;> simp [events, Finset.range_add_one, Finset.filter_insert, h]

/-- Equal exception counts at `u` and `v` forbid any exceptional trial in `[u, v)`. -/
theorem no_event_between_equal_counts (miss : ℕ → ℕ → Bool) {u v : ℕ}
    (hc : (events miss u).card = (events miss v).card) :
    ∀ k, u ≤ k → k < v → exceptional miss k = false := by
  intro k huk hkv
  cases h : exceptional miss k with
  | false => rfl
  | true =>
    have hl : (events miss u).card ≤ (events miss k).card := count_mono miss huk
    have hr : (events miss (k + 1)).card ≤ (events miss v).card :=
      count_mono miss (show k + 1 ≤ v from hkv)
    have he := count_succ miss k
    rw [h, ite_eq_left (rfl : true = true)] at he
    omega

/-- `none` charges an exception. A good trial belongs to the interval labeled by the
number of exceptional trials strictly before it. -/
@[expose] def tag (miss : ℕ → ℕ → Bool) (T E : ℕ) (bound : (events miss T).card ≤ E)
    (t : Fin T) : Option (Fin (E + 1)) :=
  if exceptional miss t then none else
    some ⟨(events miss t).card, Nat.lt_succ_of_le ((count_mono miss t.isLt.le).trans bound)⟩

/-- A trial is tagged `none` precisely when it is exceptional. -/
theorem tag_none {miss : ℕ → ℕ → Bool} {T E : ℕ} {bound : (events miss T).card ≤ E}
    (t : Fin T) : tag miss T E bound t = none ↔ exceptional miss t = true := by
  cases h : exceptional miss t <;> simp [tag, h]

/-- A trial is tagged `some b` precisely when it is non-exceptional and preceded by `b.val`
exceptional trials. -/
theorem tag_some {miss : ℕ → ℕ → Bool} {T E : ℕ} {bound : (events miss T).card ≤ E}
    (t : Fin T) (b : Fin (E + 1)) :
    tag miss T E bound t = some b ↔
      exceptional miss t = false ∧ (events miss t).card = b.val := by
  cases h : exceptional miss t <;> simp [tag, h, Fin.ext_iff]

/-- The number of trials tagged `none` equals `(events miss T).card`. -/
theorem exceptional_fiber {miss : ℕ → ℕ → Bool} {T E : ℕ} (bound : (events miss T).card ≤ E) :
    (Finset.univ.filter fun t : Fin T => tag miss T E bound t = none).card =
      (events miss T).card := by
  apply Finset.card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_events.mpr ⟨i.isLt, (tag_none i).mp (Finset.mem_filter.mp hi).2⟩
  · intro i _ j _ h
    exact Fin.ext h
  · intro t ht
    obtain ⟨hlt, hx⟩ := mem_events.mp ht
    exact ⟨⟨t, hlt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (tag_none _).mpr hx⟩, rfl⟩

/-- Every good fiber `tag = some b` is order-convex. -/
theorem good_interval {miss : ℕ → ℕ → Bool} {T E : ℕ} {bound : (events miss T).card ≤ E}
    {b : Fin (E + 1)} {u v w : Fin T} (huv : u ≤ v) (hvw : v ≤ w)
    (hu : tag miss T E bound u = some b) (hw : tag miss T E bound w = some b) :
    tag miss T E bound v = some b := by
  obtain ⟨_, cu⟩ := (tag_some u b).mp hu
  obtain ⟨gw, cw⟩ := (tag_some w b).mp hw
  refine (tag_some v b).mpr ⟨?_, le_antisymm ((count_mono miss hvw).trans_eq cw)
    (cu ▸ count_mono miss huv)⟩
  rcases lt_or_eq_of_le hvw with lt | rfl
  · exact no_event_between_equal_counts miss (cu.trans cw.symm) _ huv lt
  · exact gw

/-- Any two trials in the same good fiber share the same epoch origin. -/
theorem same_origin {miss : ℕ → ℕ → Bool} {T E : ℕ} {bound : (events miss T).card ≤ E}
    {b : Fin (E + 1)} {u v : Fin T} (hu : tag miss T E bound u = some b)
    (hv : tag miss T E bound v = some b) : origin miss u = origin miss v := by
  have cu := ((tag_some u b).mp hu).2
  have cv := ((tag_some v b).mp hv).2
  rcases le_total u.val v.val with h | h
  · exact (origin_const miss h (no_event_between_equal_counts miss (cu.trans cv.symm))).symm
  · exact origin_const miss h (no_event_between_equal_counts miss (cv.trans cu.symm))

end Epochs

section Order

/-- The exceptional trial with zero-based rank `k` in chronological order. -/
@[expose] def eventAt (s : Finset ℕ) (k : Fin s.card) : ℕ :=
  (s.orderIsoOfFin rfl k).val

/-- Every chronologically indexed event belongs to `s`. -/
@[simp]
theorem eventAt_mem (s : Finset ℕ) (k : Fin s.card) : eventAt s k ∈ s :=
  (s.orderIsoOfFin rfl k).property

/-- Chronological indexing of `s` is strictly increasing. -/
theorem eventAt_strictMono (s : Finset ℕ) : StrictMono (eventAt s) :=
  fun _ _ h => (s.orderIsoOfFin rfl).strictMono h

/-- Every element of `s` appears at some chronological rank. -/
theorem exists_eventAt_of_mem {s : Finset ℕ} {t : ℕ} (ht : t ∈ s) :
    ∃ k, eventAt s k = t :=
  ⟨(s.orderIsoOfFin rfl).symm ⟨t, ht⟩,
    congrArg Subtype.val ((s.orderIsoOfFin rfl).apply_symm_apply ⟨t, ht⟩)⟩

/-- Start of interval `k`, after exactly `k` exceptional trials. Inputs past the final
interval retain the terminal start. -/
@[expose] def epochStart (s : Finset ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => if h : k < s.card then eventAt s ⟨k, h⟩ + 1 else epochStart s k

/-- The initial epoch starts at trial `0`. -/
@[simp, scoped grind =]
theorem epochStart_zero (s : Finset ℕ) : epochStart s 0 = 0 := rfl

/-- For `k < s.card`, epoch `k + 1` starts immediately after the `k`-th exceptional trial. -/
theorem epochStart_succ (s : Finset ℕ) (k : ℕ) (hk : k < s.card) :
    epochStart s (k + 1) = eventAt s ⟨k, hk⟩ + 1 :=
  dite_eq_left hk

/-- Epoch `k` starts no later than the `k`-th exceptional trial. -/
theorem epochStart_le_event (s : Finset ℕ) (k : Fin s.card) :
    epochStart s k ≤ eventAt s k := by
  rcases k with ⟨k, hk⟩
  cases k with
  | zero => exact Nat.zero_le _
  | succ n =>
    rw [show (⟨n + 1, hk⟩ : Fin s.card).val = n + 1 from rfl, epochStart_succ s n (by omega)]
    exact eventAt_strictMono s (show (⟨n, by omega⟩ : Fin s.card) < ⟨n + 1, hk⟩ from
      Nat.lt_succ_self _)

/-- Epoch start times are monotonically nondecreasing. -/
theorem epochStart_mono (s : Finset ℕ) : Monotone (epochStart s) := by
  apply monotone_nat_of_le_succ
  intro k
  by_cases hk : k < s.card
  · rw [epochStart_succ s k hk]
    exact (epochStart_le_event s ⟨k, hk⟩).trans (Nat.le_succ _)
  · simp only [epochStart, dite_eq_right hk, le_rfl]

/-- Every exceptional trial of rank `j < k` precedes `epochStart s k`. -/
theorem eventAt_lt_epochStart (s : Finset ℕ) {k : ℕ} (hk : k ≤ s.card)
    (j : Fin s.card) (hj : j.val < k) : eventAt s j < epochStart s k := by
  cases k with
  | zero => omega
  | succ n =>
    rw [epochStart_succ s n (by omega)]
    have hjle : j ≤ ⟨n, by omega⟩ := Nat.le_of_lt_succ hj
    exact Nat.lt_succ_of_le ((eventAt_strictMono s).monotone hjle)

/-- No exceptional trial lies between the current interval start and its ending
exceptional trial. The latter is excluded. -/
theorem not_mem_between_events (s : Finset ℕ) (k : Fin s.card) {t : ℕ}
    (lo : epochStart s k ≤ t) (hi : t < eventAt s k) : t ∉ s := by
  intro ht
  obtain ⟨j, rfl⟩ := exists_eventAt_of_mem ht
  by_cases h : j < k
  · exact (Nat.not_lt_of_ge lo) (eventAt_lt_epochStart s k.isLt.le j h)
  · exact (not_lt_of_ge ((eventAt_strictMono s).monotone (le_of_not_gt h))) hi

/-- Following the last exceptional trial, every subsequent trial is nonexceptional.
This also handles an empty set of exceptional trials. -/
theorem not_mem_after_last_event (s : Finset ℕ) {t : ℕ} (lo : epochStart s s.card ≤ t) : t ∉ s := by
  intro ht
  obtain ⟨j, rfl⟩ := exists_eventAt_of_mem ht
  exact (Nat.not_lt_of_ge lo) (eventAt_lt_epochStart s le_rfl j j.isLt)

/-- A nonempty order-convex finite collection of trials is exactly the half-open
interval bounded by its first trial and one past its last trial. -/
theorem convex_map_val_eq_Ico {T : ℕ} (s : Finset (Fin T)) (hs : s.Nonempty)
    (convex : ∀ u ∈ s, ∀ w ∈ s, ∀ v, u ≤ v → v ≤ w → v ∈ s) :
    s.map Fin.valEmbedding = Finset.Ico (s.min' hs).val ((s.max' hs).val + 1) := by
  ext t
  constructor
  · intro ht
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp ht
    exact Finset.mem_Ico.mpr ⟨s.min'_le _ hv, Nat.lt_succ_of_le (s.le_max' _ hv)⟩
  · intro ht
    obtain ⟨lo, hi⟩ := Finset.mem_Ico.mp ht
    have hT : t < T := (Nat.lt_succ_iff.mp hi).trans_lt (s.max' hs).isLt
    exact Finset.mem_map.mpr ⟨⟨t, hT⟩,
      convex _ (s.min'_mem hs) _ (s.max'_mem hs) _ lo (Nat.lt_succ_iff.mp hi), rfl⟩

/-- A nonempty order-convex subset of `Fin T` has cardinality `max' + 1 - min'`. -/
theorem card_convex_eq_length {T : ℕ} (s : Finset (Fin T)) (hs : s.Nonempty)
    (convex : ∀ u ∈ s, ∀ w ∈ s, ∀ v, u ≤ v → v ≤ w → v ∈ s) :
    s.card = (s.max' hs).val + 1 - (s.min' hs).val := by
  simpa only [Finset.card_map, Nat.card_Ico] using
    congrArg Finset.card (convex_map_val_eq_Ico s hs convex)

end Order

section Segment

open Finset

/-- No exceptional trial occurred strictly between `origin miss t` and `t`. -/
theorem no_event_since_origin (miss : ℕ → ℕ → Bool) (t : ℕ) :
    ∀ k, origin miss t ≤ k → k < t → exceptional miss k = false := by
  induction t with
  | zero =>
    intro k _ hk
    omega
  | succ t ih =>
    intro k hlo hhi
    rw [origin_succ] at hlo
    cases he : exceptional miss t with
    | false =>
      rw [he, ite_eq_right Bool.false_ne_true] at hlo
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hhi) with hlt | rfl
      · exact ih k hlo hlt
      · exact he
    | true =>
      rw [he, ite_eq_left (rfl : true = true)] at hlo
      omega

/-- If no exceptional trial occurs on `[u, v)`, then the exception count stays constant. -/
theorem count_const (miss : ℕ → ℕ → Bool) {u v : ℕ} (huv : u ≤ v)
    (good : ∀ k, u ≤ k → k < v → exceptional miss k = false) :
    (events miss v).card = (events miss u).card := by
  induction v, huv using Nat.le_induction with
  | base => rfl
  | succ v huv ih =>
    rw [count_succ, good v huv (Nat.lt_succ_self _), ite_eq_right Bool.false_ne_true, Nat.add_zero]
    exact ih (fun k h₁ h₂ => good k h₁ (Nat.lt_succ_of_lt h₂))

/-- The epoch origin of a good trial belongs to the same good fiber. -/
theorem tag_at_origin {miss : ℕ → ℕ → Bool} {T E : ℕ} {bound : (events miss T).card ≤ E}
    {b : Fin (E + 1)} {t : Fin T} (good : tag miss T E bound t = some b) :
    tag miss T E bound ⟨origin miss t, (origin_le miss _).trans_lt t.isLt⟩ = some b := by
  obtain ⟨ht, hc⟩ := (tag_some t b).mp good
  let first := origin miss t
  have hl : first ≤ t.val := origin_le miss t
  apply (tag_some _ _).mpr
  refine ⟨?_, ?_⟩
  · change exceptional miss first = false
    rcases lt_or_eq_of_le hl with hh | hh
    · exact no_event_since_origin miss t first le_rfl hh
    · exact hh ▸ ht
  · exact (count_const miss hl (no_event_since_origin miss t)).symm.trans hc

/-- A contiguous nonempty good fiber expressed in the natural-number coordinates used by
the fixed-share score bound. The first trial's selected IDs were allocated at that trial. -/
structure Segment {T E : ℕ} (miss : ℕ → ℕ → Bool) (bound : (events miss T).card ≤ E)
    (b : Fin (E + 1)) where
  /-- First trial index in the good fiber. -/
  first : Fin T
  /-- Number of contiguous trials in the good fiber. -/
  length : ℕ
  /-- The segment terminates within the horizon `T`. -/
  finish_le : first.val + length ≤ T
  /-- The initial trial carries tag `some b`. -/
  good_first : tag miss T E bound first = some b
  /-- The initial trial is its own epoch origin. -/
  origin_first : origin miss first = first.val
  /-- Membership in fiber `b` is equivalent to lying in `[first, first + length)`. -/
  tick_iff : ∀ t : Fin T, tag miss T E bound t = some b ↔
    first.val ≤ t.val ∧ t.val < first.val + length
  /-- Cardinality of fiber `b` equals `length`. -/
  card_eq : (univ.filter fun t => tag miss T E bound t = some b).card = length
  /-- Summing over fiber `b` reindexes to summing over `range length` from `first`. -/
  sum_eq : ∀ F : ℕ → ℝ,
    (∑ t ∈ univ.filter (fun t => tag miss T E bound t = some b), F t.val) =
      ∑ i ∈ range length, F (first.val + i)

private theorem fiber_convex {T E : ℕ} {miss : ℕ → ℕ → Bool}
    {bound : (events miss T).card ≤ E} {b : Fin (E + 1)} :
    let s : Finset (Fin T) := univ.filter fun t => tag miss T E bound t = some b
    ∀ u ∈ s, ∀ w ∈ s, ∀ v, u ≤ v → v ≤ w → v ∈ s := by
  intro s u hu w hw v huv hvw
  exact mem_filter.mpr ⟨mem_univ v,
    good_interval huv hvw (mem_filter.mp hu).2 (mem_filter.mp hw).2⟩

private theorem fiber_finish_le {T E : ℕ} {miss : ℕ → ℕ → Bool}
    {bound : (events miss T).card ≤ E} {b : Fin (E + 1)}
    (hs : (univ.filter fun t : Fin T => tag miss T E bound t = some b).Nonempty) :
    let s : Finset (Fin T) := univ.filter fun t => tag miss T E bound t = some b
    (s.min' hs).val + ((s.max' hs).val + 1 - (s.min' hs).val) ≤ T := by
  intro s
  have had : (s.min' hs).val ≤ (s.max' hs).val := s.min'_le _ (s.max'_mem hs)
  have hd : (s.max' hs).val < T := (s.max' hs).isLt
  omega

private theorem fiber_origin_first {T E : ℕ} {miss : ℕ → ℕ → Bool}
    {bound : (events miss T).card ≤ E} {b : Fin (E + 1)}
    (hs : (univ.filter fun t : Fin T => tag miss T E bound t = some b).Nonempty) :
    let s : Finset (Fin T) := univ.filter fun t => tag miss T E bound t = some b
    origin miss (s.min' hs) = (s.min' hs).val := by
  intro s
  let a := s.min' hs
  have ha : tag miss T E bound a = some b := (mem_filter.mp (s.min'_mem hs)).2
  let j : Fin T := ⟨origin miss a, (origin_le miss _).trans_lt a.isLt⟩
  have hj : j ∈ s := mem_filter.mpr ⟨mem_univ j, tag_at_origin ha⟩
  exact Nat.le_antisymm (origin_le miss a) (s.min'_le _ hj)

private theorem fiber_tick_iff {T E : ℕ} {miss : ℕ → ℕ → Bool}
    {bound : (events miss T).card ≤ E} {b : Fin (E + 1)}
    (hs : (univ.filter fun t : Fin T => tag miss T E bound t = some b).Nonempty)
    (t : Fin T) :
    let s : Finset (Fin T) := univ.filter fun t => tag miss T E bound t = some b
    tag miss T E bound t = some b ↔
      (s.min' hs).val ≤ t.val ∧
        t.val < (s.min' hs).val + ((s.max' hs).val + 1 - (s.min' hs).val) := by
  intro s
  have had : (s.min' hs).val ≤ (s.max' hs).val := s.min'_le _ (s.max'_mem hs)
  have hfin : (s.min' hs).val + ((s.max' hs).val + 1 - (s.min' hs).val) = (s.max' hs).val + 1 := by
    omega
  have hmap : s.map Fin.valEmbedding = Ico (s.min' hs).val ((s.max' hs).val + 1) :=
    convex_map_val_eq_Ico s hs fiber_convex
  have hmem : t ∈ s ↔ t.val ∈ s.map Fin.valEmbedding := by
    constructor
    · intro h
      exact mem_map.mpr ⟨t, h, rfl⟩
    · intro h
      obtain ⟨v, hv, hvt⟩ := mem_map.mp h
      exact (Fin.ext hvt : v = t) ▸ hv
  rw [hfin, ← mem_Ico, ← hmap, ← hmem]
  simp only [s, mem_filter, mem_univ, true_and]

private theorem fiber_sum_eq {T E : ℕ} {miss : ℕ → ℕ → Bool}
    {bound : (events miss T).card ≤ E} {b : Fin (E + 1)}
    (hs : (univ.filter fun t : Fin T => tag miss T E bound t = some b).Nonempty)
    (F : ℕ → ℝ) :
    let s : Finset (Fin T) := univ.filter fun t => tag miss T E bound t = some b
    (∑ t ∈ s, F t.val) =
      ∑ i ∈ range ((s.max' hs).val + 1 - (s.min' hs).val), F ((s.min' hs).val + i) := by
  intro s
  have hmap : s.map Fin.valEmbedding = Ico (s.min' hs).val ((s.max' hs).val + 1) :=
    convex_map_val_eq_Ico s hs fiber_convex
  calc
    (∑ t ∈ s, F t.val) = ∑ j ∈ s.map Fin.valEmbedding, F j := by
      rw [Finset.sum_map]
      rfl
    _ = ∑ i ∈ range ((s.max' hs).val + 1 - (s.min' hs).val), F ((s.min' hs).val + i) := by
      rw [hmap, sum_Ico_eq_sum_range]

/-- Construct a contiguous `Segment` witnessing the structure of any nonempty good fiber. -/
def segment {T E : ℕ} (miss : ℕ → ℕ → Bool) (bound : (events miss T).card ≤ E)
    (b : Fin (E + 1))
    (hs : (univ.filter fun t : Fin T => tag miss T E bound t = some b).Nonempty) :
    Segment miss bound b :=
  let s : Finset (Fin T) := univ.filter fun t => tag miss T E bound t = some b
  { first := s.min' hs
    length := (s.max' hs).val + 1 - (s.min' hs).val
    finish_le := fiber_finish_le hs
    good_first := (mem_filter.mp (s.min'_mem hs)).2
    origin_first := fiber_origin_first hs
    tick_iff := fiber_tick_iff hs
    card_eq := card_convex_eq_length s hs fiber_convex
    sum_eq := fiber_sum_eq hs }

end Segment

/-! ## Transcript-level exception analysis and permanent catalogue identifiers -/

/-- Inputs to the analysis of one concrete transcript. Every probe and its ancestors
come from the output of the corresponding executed trial. -/
structure Trace (N : ℕ) where
  /-- Integer cost range parameter. -/
  R : ℕ
  /-- Hidden sign bit (`true` for `+1`, `false` for `-1`). -/
  positive : Bool
  /-- Hidden integer priority vector. -/
  truth : Fin N → ℤ
  /-- Infinite extension of the sequence of outer trial results. -/
  out : ℕ → RoundResult N

namespace Trace

open Learning

section TraceAnalysis

variable {N : ℕ} (r : Trace N)

/-- Hidden-cell representative selected for skeleton `s` from the probe prefix at `first`. -/
@[expose] def chosen (first : ℕ) (s : Skeleton N) : Expert N :=
  Pool.selectedExpert r.R s (seenProbes r.out first) r.truth

/-- Boolean test indicating whether `r.chosen first s` disagrees with `r.truth` on test `q`. -/
@[expose] def disagrees (first : ℕ) (s : Skeleton N) (q : Test N) : Bool :=
  decide (compare (featureValue (r.chosen first s).raw q.feature) q.threshold ≠
    compare (featureValue (fun i => (r.truth i : ℚ)) q.feature) q.threshold)

/-- Inspect the actual observed comparisons on every skeleton of the hidden sign. -/
@[expose] def miss (first t : ℕ) : Bool :=
  (Skeleton.enumerate N).any fun s =>
    (s.positive == r.positive) &&
      ((r.out t).observations.flatMap s.testsAt).any (r.disagrees first s)

/-- `r.miss first t = true` iff some matching-sign skeleton disagrees with `r.truth` on a test
emitted at trial `t`. -/
theorem miss_iff (first t : ℕ) :
    r.miss first t = true ↔
      ∃ s : Skeleton N, s.positive = r.positive ∧
        ∃ q ∈ (r.out t).observations.flatMap s.testsAt,
          compare (featureValue (r.chosen first s).raw q.feature) q.threshold ≠
            compare (featureValue (fun i => (r.truth i : ℚ)) q.feature) q.threshold := by
  simp only [miss, List.any_eq_true, Skeleton.mem_enumerate, Bool.and_eq_true, beq_iff_eq,
    true_and, disagrees, decide_eq_true_eq]

private theorem history_mono {u v : ℕ} (h : u ≤ v) :
    seenProbes r.out u ⊆ seenProbes r.out v := by
  induction v, h using Nat.le_induction with
  | base => exact fun _ hh => hh
  | succ v _ ih =>
    intro p hp
    exact List.mem_append_left _ (ih hp)

private theorem origin_at_epoch (T k : ℕ) (hk : k ≤ (events r.miss T).card) :
    origin r.miss (epochStart (events r.miss T) k) = epochStart (events r.miss T) k := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [epochStart_succ _ _ (by omega), origin_succ]
    have he := (mem_events.mp (eventAt_mem (events r.miss T) ⟨k, by omega⟩)).2
    rw [he, ite_eq_left (rfl : true = true)]

/-- At every exceptional trial of rank `k`, the active epoch origin equals `epochStart k`. -/
theorem origin_at_exception (T : ℕ) (k : Fin (events r.miss T).card) :
    origin r.miss (eventAt (events r.miss T) k) = epochStart (events r.miss T) k := by
  let s := events r.miss T
  have ht := (mem_events.mp (eventAt_mem s k)).1
  apply (origin_const r.miss (epochStart_le_event s k) ?_).trans (r.origin_at_epoch T k k.isLt.le)
  intro u hu hv
  by_cases he : exceptional r.miss u = true
  · exact False.elim ((not_mem_between_events s k hu hv) (mem_events.mpr ⟨hv.trans ht, he⟩))
  · exact Bool.eq_false_iff.mpr he

/-- The source's bound on the number of switches. Its exponent is independent of the trial
count. -/
@[expose] def budget (N R : ℕ) : ℕ :=
  (Skeleton.enumerate N).length * 66 ^ 2 * (1 + 66 * (1 + R.size))

/-- The total number of exceptional trials within any horizon `T` is at most `budget N r.R`. -/
theorem exception_count (T : ℕ) (hR : 0 < r.R)
    (hP : ∀ i, 1 ≤ r.truth i ∧ r.truth i ≤ (r.R : ℤ) + 1) :
    (events r.miss T).card ≤ budget N r.R := by
  let s := events r.miss T
  let hist (k : ℕ) := seenProbes r.out (epochStart s k)
  apply Reset.number_of_changes r.R s.card hR r.truth hP hist
  · intro k _
    exact r.history_mono (epochStart_mono s (Nat.le_succ _))
  · intro k hk
    let j : Fin s.card := ⟨k, hk⟩
    let t := eventAt s j
    have he : r.miss (origin r.miss t) t = true := (mem_events.mp (eventAt_mem s j)).2
    obtain ⟨sk, _, q, hq, hwrong⟩ := (r.miss_iff _ t).mp he
    refine ⟨sk, q, ?_, ?_⟩
    · obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.mp hq
      have hp' : p ∈ hist (k + 1) := by
        dsimp only [hist]
        rw [epochStart_succ s k hk]
        exact List.mem_append_right _ hp
      exact List.mem_flatMap.mpr ⟨p, hp', hq'⟩
    · have hb : origin r.miss t = epochStart s k := r.origin_at_exception T j
      rw [hb] at hwrong
      exact hwrong

/-- The same tag has the exact finite codomain used by the majority proof. -/
@[expose] def trialTag (T : ℕ) (hR : 0 < r.R)
    (hP : ∀ i, 1 ≤ r.truth i ∧ r.truth i ≤ (r.R : ℤ) + 1) :
    Fin T → Option (Fin (budget N r.R + 1)) :=
  tag r.miss T (budget N r.R) (r.exception_count T hR hP)

/-- At most `budget N r.R` trials receive the exceptional tag `none`. -/
theorem trialTag_exception_bound (T : ℕ) (hR : 0 < r.R)
    (hP : ∀ i, 1 ≤ r.truth i ∧ r.truth i ≤ (r.R : ℤ) + 1) :
    (Finset.univ.filter fun t => r.trialTag T hR hP t = none).card ≤ budget N r.R :=
  (exceptional_fiber (r.exception_count T hR hP)).trans_le (r.exception_count T hR hP)

/-- On any non-exceptional trial `t`, the epoch representative agrees with `r.truth` on every
comparison emitted at `t`. -/
theorem good_agrees (t : ℕ) (good : exceptional r.miss t = false) (s : Skeleton N)
    (sign : s.positive = r.positive) {q : Test N}
    (hq : q ∈ (r.out t).observations.flatMap s.testsAt) :
    compare (featureValue (r.chosen (origin r.miss t) s).raw q.feature) q.threshold =
      compare (featureValue (fun i => (r.truth i : ℚ)) q.feature) q.threshold := by
  by_contra h
  have bad := (r.miss_iff _ t).mpr ⟨s, sign, q, hq, h⟩
  change exceptional r.miss t = true at bad
  rw [good] at bad
  cases bad

/-- The root schedule's current ordered list is exactly the catalogue through this trial. -/
theorem replay_catalog (t : ℕ) :
    (replay (Pool.batch N r.R) (Population.start (Pool.batch N r.R)) r.out t).experts =
      Catalog.entries (fun u => Pool.batch N r.R (seenProbes r.out u)) (t + 1) := by
  rw [replay_entries]
  induction t with
  | zero => simp only [expectedEntries, Catalog.entries, seenProbes, List.nil_append]
  | succ t ih => rw [expectedEntries, Catalog.entries, ih]

/-- Each selected skeleton uses one permanent ID for the entire good interval. This ID is
already present when the interval starts, even if distinct trials produce identical experts. -/
theorem stable_block_selection (T : ℕ) (hR : 0 < r.R)
    (hP : ∀ i, 1 ≤ r.truth i ∧ r.truth i ≤ (r.R : ℤ) + 1)
    (b : Fin (budget N r.R + 1)) (u : Fin T) (hu : r.trialTag T hR hP u = some b)
    (s : Skeleton N) (sign : s.positive = r.positive) :
    let first := origin r.miss u
    let chosen := r.chosen first s
    let entries (t : ℕ) :=
      (replay (Pool.batch N r.R) (Population.start (Pool.batch N r.R)) r.out t).experts
    ∃ id : ℕ, (entries first)[id]? = some chosen ∧
      ∀ t : Fin T, r.trialTag T hR hP t = some b →
        (entries t)[id]? = some chosen ∧
        ∀ q ∈ (r.out t).observations.flatMap s.testsAt,
          compare (featureValue chosen.raw q.feature) q.threshold =
            compare (featureValue (fun i => (r.truth i : ℚ)) q.feature) q.threshold := by
  dsimp only
  obtain ⟨id, hi⟩ := Pool.selected_has_persistent_id r.R s (seenProbes r.out) r.truth hP
    (origin r.miss u)
  refine ⟨id, ?_, ?_⟩
  · rw [r.replay_catalog]
    exact hi _ (Nat.lt_succ_self _)
  · intro t ht
    have he := same_origin (miss := r.miss) (bound := r.exception_count T hR hP) hu ht
    refine ⟨?_, ?_⟩
    · rw [r.replay_catalog]
      apply hi
      rw [he]
      exact Nat.lt_succ_of_le (origin_le r.miss t)
    · intro q hq
      rw [he]
      exact r.good_agrees t ((tag_some t b).mp ht).1 s sign hq

end TraceAnalysis

section TraceIds

variable {N : ℕ} (r : Trace N) (hP : ∀ i, 1 ≤ r.truth i ∧ r.truth i ≤ (r.R : ℤ) + 1)

/-- Select an actual position in the new batch. This choice is only used to analyze
the publicly computed catalogue; it is never an input to the trial algorithm. -/
noncomputable def expertId (first : ℕ) (s : Skeleton N) : ℕ :=
  (Pool.selected_has_persistent_id r.R s (seenProbes r.out) r.truth hP first).choose

/-- At every trial `t ≥ first`, looking up `r.expertId hP first s` retrieves `r.chosen first s`. -/
theorem expertId_lookup {first t : ℕ} (ht : first ≤ t) (s : Skeleton N) :
    (replay (Pool.batch N r.R) (Population.start (Pool.batch N r.R)) r.out t).experts[
      r.expertId hP first s]? = some (r.chosen first s) := by
  rw [r.replay_catalog]
  exact (Pool.selected_has_persistent_id r.R s (seenProbes r.out) r.truth hP first).choose_spec
    (t + 1) (Nat.lt_succ_of_le ht)

/-- At every trial `t ≥ first`, `r.expertId hP first s` lies in the active population ID set. -/
theorem expertId_mem {first t : ℕ} (ht : first ≤ t) (s : Skeleton N) :
    r.expertId hP first s ∈
      (replay (Pool.batch N r.R) (Population.start (Pool.batch N r.R)) r.out t).ids := by
  obtain ⟨hlt, _⟩ := List.getElem?_eq_some_iff.mp (r.expertId_lookup hP ht s)
  exact Finset.mem_range.mpr hlt

/-- Original equality of expert offsets forces equality of skeletons. -/
theorem expertId_injective (first : ℕ) : Function.Injective (r.expertId hP first) := by
  intro s u h
  have e₁ := r.expertId_lookup hP (t := first) (Nat.le_refl _) s
  have e₂ := r.expertId_lookup hP (t := first) (Nat.le_refl _) u
  rw [h] at e₁
  exact congrArg Expert.skeleton (Option.some.inj (e₁.symm.trans e₂))

/-- Numeric IDs and the representatives they denote are independent of the trial within
the same successful comparison interval. -/
theorem expertId_same_block {T : ℕ} (hR : 0 < r.R) {b : Fin (budget N r.R + 1)}
    {u v : Fin T} (hu : r.trialTag T hR hP u = some b) (hv : r.trialTag T hR hP v = some b) :
    r.expertId hP (origin r.miss u) = r.expertId hP (origin r.miss v) := by
  rw [same_origin (miss := r.miss) (bound := r.exception_count T hR hP) hu hv]

/-- Interpret a concrete oracle game and a realized sequence of trial results as the trace
analyzed in Section 7. Raw priorities extend to inactive coordinates using their stored costs. -/
@[expose] def fromHidden {R : ℕ} {a : Fin N} (h : Hidden N R a) (out : ℕ → RoundResult N) :
    Trace N :=
  ⟨R, h.positive, fun i => (R : ℤ) + 1 - (h.cost i).val, out⟩

/-- Every coordinate priority of `fromHidden h out` lies in `[1, R + 1]`. -/
theorem fromHidden_box {R : ℕ} {a : Fin N} (h : Hidden N R a) (out : ℕ → RoundResult N)
    (i : Fin N) :
    1 ≤ (fromHidden h out).truth i ∧ (fromHidden h out).truth i ≤ (R : ℤ) + 1 := by
  have hc := (h.cost i).isLt
  dsimp only [fromHidden]
  omega

/-- The same catalogue ID denotes the correctly predicting expert at every offset of a
nonempty block. The first membership supplies exactly the support needed for fixed sharing. -/
theorem segment_selection {T : ℕ} (hR : 0 < r.R) {b : Fin (budget N r.R + 1)}
    (seg : Segment r.miss (r.exception_count T hR hP) b) (s : Skeleton N)
    (sgn : s.positive = r.positive) :
    let id := r.expertId hP seg.first s
    let e := r.chosen seg.first s
    let pop (u : ℕ) := replay (Pool.batch N r.R) (Population.start (Pool.batch N r.R)) r.out u
    id ∈ (pop seg.first).ids ∧ ∀ k < seg.length,
      (pop (seg.first.val + k)).experts[id]? = some e ∧
      ∀ q ∈ (r.out (seg.first.val + k)).observations.flatMap s.testsAt,
        compare (featureValue e.raw q.feature) q.threshold =
          compare (featureValue (fun i => (r.truth i : ℚ)) q.feature) q.threshold := by
  dsimp only
  refine ⟨r.expertId_mem hP le_rfl s, ?_⟩
  intro k hk
  have hfin := seg.finish_le
  let t : Fin T := ⟨seg.first.val + k, by omega⟩
  have ht := (seg.tick_iff t).mpr ⟨Nat.le_add_right .., Nat.add_lt_add_left hk seg.first.val⟩
  have he :=
    (same_origin (bound := r.exception_count T hR hP) seg.good_first ht).symm.trans
      seg.origin_first
  refine ⟨r.expertId_lookup hP (Nat.le_add_right ..) s, ?_⟩
  intro q hq
  rw [← he]
  exact r.good_agrees t ((tag_some t b).mp ht).1 s sgn hq

end TraceIds

end Trace

end Phases

/-! ## Public horizon, campaign execution, and unconditional sign recovery -/

namespace Campaign

section Rounds

/-- Public size parameter `N + R.size + 1` of an `N`-coordinate, range-`R` price-game campaign. -/
@[expose] def inputSize (N R : ℕ) : ℕ := N + R.size + 1

/-- Equational normal form of `inputSize N R`. -/
@[simp, scoped grind =]
theorem inputSize_eq (N R : ℕ) : inputSize N R = N + R.size + 1 := rfl

/-- Compute the fixed `300`-th power by squaring the `150`-th power. -/
@[expose] def rounds (N R : ℕ) : ℕ := (inputSize N R) ^ 150 * (inputSize N R) ^ 150

private theorem join_powers (x a b c : ℕ) (h : a + b = c) : x ^ a * x ^ b = x ^ c :=
  (Nat.pow_add x a b).symm.trans (congrArg (fun k : ℕ => x ^ k) h)

/-- `rounds N R` equals `(inputSize N R) ^ 300`. -/
theorem rounds_eq (N R : ℕ) : rounds N R = (inputSize N R) ^ 300 := by
  unfold rounds
  exact join_powers (inputSize N R) 150 150 300 rfl

end Rounds

section Execution

open Finset States.Mass Learning

/-- Trivial root-level skeleton concentrated on the anchor coordinate `a`. -/
@[expose] def anchorSkeleton {N : ℕ} (a : Fin N) (positive : Bool) : Skeleton N :=
  ⟨⟨0, Nat.zero_lt_succ _⟩, positive, fun _ => a, none⟩

/-- The transformed costs used in the analysis. Values at inactive indices never constrain a
reply. -/
@[expose] def priorityInt {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor) (i : Fin N) : ℤ :=
  (R : ℤ) + 1 - (h.cost i : ℕ)

/-- Every transformed integer priority lies in `[1, R + 1]`. -/
theorem priority_box {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor) (i : Fin N) :
    1 ≤ priorityInt h i ∧ priorityInt h i ≤ (R : ℤ) + 1 := by
  have hi := (h.cost i).isLt
  dsimp only [priorityInt]
  omega

/-- Every per-trial candidate batch contains at least one generated expert. -/
theorem batch_ne_nil {N : ℕ} (R : ℕ) (anchor : Fin N) (ps : List (Probe N)) :
    Pool.batch N R ps ≠ [] :=
  List.ne_nil_of_mem (Pool.selected_mem_batch R (anchorSkeleton anchor true) ps (fun _ => 1)
    (fun _ => ⟨le_rfl, by omega⟩))

/-- Population state at round `t` obtained by replaying `Pool.batch N R` on transcript `out`. -/
abbrev population {N : ℕ} (R : ℕ) (out : ℕ → RoundResult N) (t : ℕ) :=
  replay (Pool.batch N R) (Population.start (Pool.batch N R)) out t

/-- The expert list of `population R out t` matches the append-only catalogue after `t + 1`
batches. -/
theorem population_entries {N : ℕ} (R : ℕ) (out : ℕ → RoundResult N) (t : ℕ) :
    (population R out t).experts =
      Catalog.entries (fun u => Pool.batch N R (seenProbes out u)) (t + 1) := by
  rw [replay_entries]
  induction t with
  | zero => simp only [expectedEntries, Catalog.entries, seenProbes, List.nil_append]
  | succ t ih => simp only [expectedEntries, Catalog.entries, ih]

/-- The replayed population always has a nonempty set of permanent expert identifiers. -/
theorem population_nonempty {N : ℕ} (anchor : Fin N) (R : ℕ) (out : ℕ → RoundResult N) (t : ℕ) :
    (population R out t).ids.Nonempty := by
  suffices h : 0 < (population R out t).experts.length from ⟨0, mem_range.mpr h⟩
  rw [population_entries, Catalog.entries, List.length_append]
  have hm := List.length_pos_iff.mpr (batch_ne_nil R anchor (seenProbes out t))
  omega

/-- Family of market-clearing solvers available for any finite expert roster over `Fin N`. -/
abbrev AvailableMarkets (N : ℕ) :=
  ∀ {ne : ℕ} (experts : Fin ne → Expert N), TrialExecution.MarketSolver experts

/-- View the population's expert list as a finite indexed roster. -/
@[expose] def populationExperts {N : ℕ} (p : Population N) (i : Fin p.experts.length) :
    Expert N :=
  p.experts[i]

/-- View the population's materialized outer weights as a finite indexed weight vector. -/
@[expose] def populationWeights {N : ℕ} (p : Population N) (i : Fin p.experts.length) : ℚ :=
  p.weights[i]

/-- Looking up `p.weight` at an in-bounds index `i` returns `populationWeights p i`. -/
@[simp, scoped grind =]
theorem population_weight_apply {N : ℕ} (p : Population N) (i : Fin p.experts.length) :
    p.weight i = populationWeights p i := by
  simp only [Population.weight, Population.lookup, dite_eq_left i.isLt, populationWeights]
  rfl

/-- Extend a finite integer score vector to all natural-number expert IDs by zero outside bounds. -/
@[expose] def readScore {n : ℕ} (v : Vector ℕ n) (j : ℕ) : ℕ :=
  if h : j < n then v[j] else 0

/-- Reading `readScore v j` at an in-bounds index `j < n` returns `v[j]`. -/
@[simp]
theorem readScore_of_lt {n : ℕ} (v : Vector ℕ n) {j : ℕ} (hj : j < n) :
    readScore v j = v[j] :=
  dite_eq_left hj

/-- Package a certified recursive trial output into an outer `RoundResult`. -/
@[expose] def resultOf {N : ℕ} (p : Population N)
    (o : TrialExecution.Certified (N := N) (r := Moment.probes) (l := 0) (populationWeights p)) :
    RoundResult N :=
  ⟨o.val.prices, readScore o.val.scores, o.val.log⟩

/-- Looking up the outer score produced by `resultOf p o` at an in-bounds index returns the
cached trial score. -/
@[simp, scoped grind =]
theorem resultOf_scores {N : ℕ} (p : Population N)
    (o : TrialExecution.Certified (N := N) (r := Moment.probes) (l := 0) (populationWeights p))
    (i : Fin p.experts.length) :
    (resultOf p o).scores i = o.val.scores[i] :=
  readScore_of_lt o.val.scores i.isLt

/-- A real call to the recursive trial with the current pool in stable ID order. -/
@[expose] def runRound {N : ℕ} (R : ℕ) (markets : AvailableMarkets N) (p : Population N) :
    Computation N (RoundResult N) :=
  (TrialExecution.run R (populationExperts p) (markets (populationExperts p))
    (populationWeights p) p.nonnegative).map (resultOf p)

/-- Each outer round issues at most `TrialExecution.queryBound N Moment.probes (depth N) 0`
oracle queries. -/
theorem round_height {N : ℕ} (R : ℕ) (markets : AvailableMarkets N) (p : Population N) :
    (runRound R markets p).height ≤ TrialExecution.queryBound N Moment.probes (depth N) 0 := by
  rw [runRound, Computation.height_map]
  exact TrialExecution.run_height_le R (populationExperts p)
    (markets (populationExperts p)) (populationWeights p) p.nonnegative

/-- Any reachable outer round output obeys the Section 5 exponential moment bound on the
population weights. -/
theorem round_moment {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (markets : AvailableMarkets N) (p : Population N) (out : RoundResult N)
    (hr : Computation.Reaches h (runRound R markets p) out) :
    (∑ i ∈ p.ids, (p.weight i : ℝ) * 2 ^ out.scores i) ≤
      (2 : ℝ) ^ Moment.tau * ∑ i ∈ p.ids, (p.weight i : ℝ) := by
  obtain ⟨o, _, rfl⟩ := (Computation.reaches_map_iff ..).mp hr
  rw [Population.ids, ← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simpa only [population_weight_apply, resultOf_scores] using
    TrialExecution.cached_moment (populationWeights p) p.nonnegative o

/-- The explicit recursive price strategy. All free subprocedures here are public market
clearings. -/
@[expose] def strategy {N : ℕ} (R T : ℕ) (anchor : Fin N) (markets : AvailableMarkets N) :
    Tree N :=
  trialStrategy (Pool.batch N R) (runRound R markets) T anchor

/-- Run the binary-scaling transshipment using the least common denominator of the current
weights. -/
@[expose] def referenceStrategy {N : ℕ} (R T : ℕ) (anchor : Fin N) : Tree N :=
  strategy R T anchor (fun xs => TrialExecution.marketSolverAtCommonWeightUnit xs)

/-- Worst-case query height of `strategy R T anchor markets` across `T` outer rounds. -/
theorem strategy_height {N : ℕ} (R T : ℕ) (anchor : Fin N) (markets : AvailableMarkets N) :
    (strategy R T anchor markets).height ≤
      T * TrialExecution.queryBound N Moment.probes (depth N) 0 :=
  trialStrategy_height _ _ _ _ (round_height R markets) _

/-- Fixed-share cumulative score bound for any expert present at the start of an `n`-round
contiguous interval. -/
theorem score_budget {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (markets : AvailableMarkets N) (out : ℕ → RoundResult N) (T a n M e : ℕ)
    (hr : ValidRun (Pool.batch N R) (runRound R markets) h T
      (Population.start (Pool.batch N R)) (fun i => out i.val))
    (ht : a + n ≤ T) (he : e ∈ (population R out a).ids)
    (hM : (population R out a).ids.card ≤ M) :
    ∑ i ∈ range n, ((out (a + i)).scores e : ℝ) ≤
      (1 / 8 : ℝ) * n + Real.logb 2 (64 * (M : ℝ)) := by
  let lists := fun k => (population R out k).ids
  let scores := fun k => (out k).scores
  have hmom (i : ℕ) (hi : i < n) :
      ∑ j ∈ lists (a + i), (rootWeights lists scores (a + i) j : ℝ) * 2 ^ scores (a + i) j ≤
        (2 : ℝ) ^ Moment.tau * (rootTotal lists scores (a + i) : ℝ) := by
    have hr' := (validRun_iff_steps ..).mp hr (a + i) (by omega)
    have hh := round_moment h markets (population R out (a + i)) (out (a + i)) hr'
    have hw : (population R out (a + i)).weight = rootWeights lists scores (a + i) :=
      replay_weight_eq ..
    unfold rootTotal
    rw [← hw]
    push_cast
    exact hh
  have hb := rootWeights_interval_score_bound lists scores a n M e
    (fun k _ => population_nonempty anchor R out k) (fun k _ => replay_ids_grow _ _ _ k)
    he hM hmom
  have hτ : Moment.tau = 1 / (2 : ℝ) ^ 275 := by
    unfold Moment.tau Moment.sigma
    rw [div_div, show 275 = 272 + 3 by decide, pow_add, show (2 : ℝ) ^ (3 : ℕ) = 8 by norm_num]
  have hγ : Moment.tau + Real.logb 2 (1 / (1 - (1 / 64 : ℝ))) ≤ 1 / 8 := by
    rw [hτ]
    exact source_gamma_bound.le
  rw [show (M : ℝ) / (1 / 64 : ℝ) = 64 * M by ring] at hb
  exact hb.trans (add_le_add (mul_le_mul_of_nonneg_right hγ (Nat.cast_nonneg n)) le_rfl)

/-- Failure of the actual root prices for the hidden data. -/
@[expose] def failedTrial {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (out : RoundResult N) : Bool :=
  decide (∃ i ∈ h.active, h.signedPrice (out.prices i) < (R + 1 : ℚ) - (h.cost i : ℕ))

/-- A non-failing trial satisfies the root price separation inequality on every active
coordinate. -/
theorem succeeds_of_not_failed {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (out : RoundResult N) (hf : failedTrial h out = false) (i : Fin N) (hi : i ∈ h.active) :
    (R + 1 : ℚ) - (h.cost i : ℕ) ≤ h.signedPrice (out.prices i) := by
  by_contra hh
  have h' : failedTrial h out = true := by
    unfold failedTrial
    exact decide_eq_true ⟨i, hi, lt_of_not_ge hh⟩
  rw [hf] at h'
  cases h'

/-- The score budget for the actual execution bounds failures on a contiguous good interval.
The expert distribution is indexed by skeleton, so it can retain multiplicities in the
catalogue without changing weights between two trials of the same interval. -/
theorem charged_segment_bound {I : Type*} [Fintype I] {N R : ℕ} {anchor : Fin N}
    (h : Hidden N R anchor) (markets : AvailableMarkets N) (out : ℕ → RoundResult N)
    (T a n M : ℕ)
    (hr : ValidRun (Pool.batch N R) (runRound R markets) h T
      (Population.start (Pool.batch N R)) (fun i => out i.val))
    (ht : a + n ≤ T) (hM : (population R out a).ids.card ≤ M)
    (id : I → ℕ) (present : ∀ s, id s ∈ (population R out a).ids)
    (weight : I → ℚ) (nonnegative : ∀ s, 0 ≤ weight s) (mass_le : ∑ s, weight s ≤ 1)
    (charge : ∀ j < n, failedTrial h (out (a + j)) = true →
      1 ≤ ∑ s, weight s * ((out (a + j)).scores (id s) : ℚ)) :
    ∑ j ∈ range n, (if failedTrial h (out (a + j)) then (1 : ℝ) else 0) ≤
      (1 / 8 : ℝ) * n + Real.logb 2 (64 * (M : ℝ)) := by
  have hm : (1 : ℝ) ≤ M := by
    exact_mod_cast (show 1 ≤ M from (population_nonempty anchor R out a).card_pos.trans_le hM)
  have hb : 0 ≤ (1 / 8 : ℝ) * n + Real.logb 2 (64 * (M : ℝ)) :=
    add_nonneg (by positivity) (Real.logb_nonneg (by norm_num) (by nlinarith))
  apply charged_interval_bound (range n) (univ : Finset I)
    (fun j => failedTrial h (out (a + j)))
    (fun j s => ((out (a + j)).scores (id s) : ℝ)) (fun s => (weight s : ℝ)) hb
    (fun s _ => Rat.cast_nonneg.mpr (nonnegative s))
  · exact_mod_cast mass_le
  · intro j hj
    cases hh : failedTrial h (out (a + j)) with
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      exact sum_nonneg fun (s : I) _ =>
        mul_nonneg (Rat.cast_nonneg.mpr (nonnegative s))
          (Nat.cast_nonneg ((out (a + j)).scores (id s)))
    | true =>
      rw [ite_eq_left (rfl : true = true)]
      exact_mod_cast charge j (mem_range.mp hj) hh
  · intro e _
    exact score_budget h markets out T a n M (id e) hr ht (present e) hM

end Execution

section Recovery

open Finset States.Mass Learning Charging

set_option exponentiation.threshold 300 in
/-- Express `rounds N R` using the explicit Section 7 exponent decomposition `225 + 1 + 74`. -/
theorem rounds_eq_source_exponent (N R : ℕ) :
    rounds N R = (inputSize N R) ^ (Pool.exceptionExponent + 1 + 74) :=
  (rounds_eq N R).trans (congrArg (fun k : ℕ => (inputSize N R) ^ k)
    (show 300 = Pool.exceptionExponent + 1 + 74 by rfl))

/-- Root-level relative expert skeletons across all `depth N` remaining levels. -/
abbrev RootSkeleton (N : ℕ) := SelectedSkeleton (Vertex N 0) 64 (depth N)

/-- Convert a root relative skeleton into its public absolute `Skeleton N` for `h.positive`. -/
@[expose] def rootSkeleton {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (a : RootSkeleton N) : Skeleton N :=
  absoluteSkeleton h.positive none (Nat.zero_add (depth N)).le a

/-- The two per-trial facts used in the Section 7 reduction. The first is a cost of the
actual output. The second tests the selected experts against that output's recorded
comparisons. -/
structure RoundGuarantees {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (markets : AvailableMarkets N) : Prop where
  /-- Every reachable outer round records at most `Pool.probeBudget N` probe observations. -/
  log_bound (p : Population N) (result : RoundResult N)
    (reached : Computation.Reaches h (runRound R markets p) result) :
    result.observations.length ≤ Pool.probeBudget N
  /-- Every reachable failed outer round charges at least `1` unit against any
  comparison-consistent selection of root skeletons. -/
  charge (p : Population N) (result : RoundResult N)
    (reached : Computation.Reaches h (runRound R markets p) result)
    (sel : Skeleton N → Fin p.experts.length)
    (roster : ∀ sk, sk.positive = h.positive → (populationExperts p (sel sk)).skeleton = sk)
    (comparisons : ∀ sk, sk.positive = h.positive →
      ∀ q ∈ result.observations.flatMap sk.testsAt,
        compare (featureValue (populationExperts p (sel sk)).raw q.feature) q.threshold =
          compare (featureValue (States.priority h) q.feature) q.threshold)
    (miss : failedTrial h result = true) :
    1 ≤ ∑ a : RootSkeleton N, rootSkeletonWeight h a *
      (result.scores (sel (rootSkeleton h a)) : ℚ)

private theorem real_truth {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (out : ℕ → RoundResult N) (i : Fin N) :
    (((Phases.Trace.fromHidden h out).truth i : ℤ) : ℚ) = States.priority h i := by
  simp only [Phases.Trace.fromHidden, States.priority, Int.cast_sub, Int.cast_add,
    Int.cast_natCast, Int.cast_one]

/-- Total probes seen before round `t` is bounded by `t * Pool.probeBudget N`. -/
theorem seenProbes_bound {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (markets : AvailableMarkets N) (g : RoundGuarantees h markets) (out : ℕ → RoundResult N)
    {T : ℕ}
    (hr : ValidRun (Pool.batch N R) (runRound R markets) h T
      (Population.start (Pool.batch N R)) (fun i => out i.val))
    (t : ℕ) (ht : t ≤ T) :
    (seenProbes out t).length ≤ t * Pool.probeBudget N := by
  induction t with
  | zero => simp only [seenProbes, List.length_nil, zero_mul, le_rfl]
  | succ t ih =>
    have step := (validRun_iff_steps ..).mp hr t (by omega)
    simpa only [seenProbes, List.length_append, Nat.succ_mul] using
      Nat.add_le_add (ih (by omega)) (g.log_bound _ _ step)

private theorem size_facts {N R : ℕ} (anchor : Fin N) :
    2 ≤ inputSize N R ∧ N ≤ inputSize N R ∧ R.size ≤ inputSize N R := by
  have hN := anchor.isLt
  rw [inputSize_eq]
  omega

/-- At every round `t < T`, the active expert catalogue size is at most
`(inputSize N R * T) ^ Pool.catalogueExponent`. -/
theorem current_pool_le {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (markets : AvailableMarkets N) (g : RoundGuarantees h markets) (out : ℕ → RoundResult N)
    {T : ℕ}
    (hr : ValidRun (Pool.batch N R) (runRound R markets) h T
      (Population.start (Pool.batch N R)) (fun i => out i.val))
    (t : ℕ) (ht : t < T) :
    (population R out t).ids.card ≤ (inputSize N R * T) ^ Pool.catalogueExponent := by
  rw [Population.ids, card_range, population_entries]
  apply (Catalog.length_mono (fun u => Pool.batch N R (seenProbes out u)) ht).trans
  obtain ⟨hX, hN, _⟩ := size_facts (R := R) anchor
  apply Pool.catalogue_size_power N R _ _ (Nat.zero_lt_of_lt anchor.isLt) hN hX
    (Nat.zero_lt_of_lt ht)
  intro j hj
  exact (seenProbes_bound h markets g out hr j hj.le).trans (Nat.mul_le_mul_right _ hj.le)

/-- Failed-trial bound across any contiguous good segment of a valid campaign transcript. -/
theorem good_segment_bound {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (hR : 0 < R) (markets : AvailableMarkets N) (g : RoundGuarantees h markets)
    (out : ℕ → RoundResult N) {T : ℕ}
    (hr : ValidRun (Pool.batch N R) (runRound R markets) h T
      (Population.start (Pool.batch N R)) (fun i => out i.val))
    (b : Fin (Phases.Trace.budget N R + 1))
    (seg : Phases.Segment (Phases.Trace.fromHidden h out).miss
      ((Phases.Trace.fromHidden h out).exception_count T hR
        (Phases.Trace.fromHidden_box h out)) b) :
    ∑ j ∈ range seg.length, (if failedTrial h (out (seg.first.val + j)) then (1 : ℝ) else 0) ≤
      (1 / 8 : ℝ) * seg.length +
        Real.logb 2 (64 * (((inputSize N R * T) ^ Pool.catalogueExponent : ℕ) : ℝ)) := by
  classical
  let history := Phases.Trace.fromHidden h out
  let hP := Phases.Trace.fromHidden_box h out
  let ix : Skeleton N → ℕ := history.expertId hP seg.first
  let selected (a : RootSkeleton N) := ix (rootSkeleton h a)
  apply charged_segment_bound h markets out T seg.first.val seg.length _ hr seg.finish_le
    (current_pool_le h markets g out hr _ seg.first.isLt) selected
    (fun a => history.expertId_mem hP (t := seg.first.val) (Nat.le_refl _) (rootSkeleton h a))
    (rootSkeletonWeight h) (rootSkeletonWeight_nonneg h) (sum_rootSkeletonWeight_le_one h)
  intro j hj hmiss
  let t := seg.first.val + j
  let p := population R out t
  have hle : seg.first.val ≤ t := Nat.le_add_right ..
  let sel (s : Skeleton N) : Fin p.experts.length :=
    ⟨ix s, mem_range.mp (history.expertId_mem hP hle s)⟩
  have he (s : Skeleton N) : populationExperts p (sel s) = history.chosen seg.first s := by
    have hl := history.expertId_lookup hP hle s
    obtain ⟨_, helem⟩ := List.getElem?_eq_some_iff.mp hl
    exact helem
  have hs (s : Skeleton N) (_ : s.positive = h.positive) :
      (populationExperts p (sel s)).skeleton = s :=
    congrArg Expert.skeleton (he s)
  have hc (s : Skeleton N) (hp : s.positive = h.positive) (q : Test N)
      (hq : q ∈ (out t).observations.flatMap s.testsAt) :
      compare (featureValue (populationExperts p (sel s)).raw q.feature) q.threshold =
        compare (featureValue (States.priority h) q.feature) q.threshold := by
    rw [he]
    have z := ((history.segment_selection hP hR seg s hp).2 j hj).2 q hq
    simpa only [history, real_truth h out] using z
  have htT : t < T := by
    have hfin := seg.finish_le
    dsimp only [t]
    omega
  have hreached := (validRun_iff_steps ..).mp hr t htT
  exact g.charge p (out t) hreached sel hs hc hmiss

private theorem validRun_ext {N R : ℕ} {anchor : Fin N} {T : ℕ}
    (h : Hidden N R anchor) (p : Population N) (markets : AvailableMarkets N)
    {a b : Fin T → RoundResult N} (eq : a = b)
    (valid : ValidRun (Pool.batch N R) (runRound R markets) h T p b) :
    ValidRun (Pool.batch N R) (runRound R markets) h T p a := by
  rw [eq]
  exact valid

private theorem strategy_correct_from_traces {N R : ℕ} {anchor : Fin N}
    (h : Hidden N R anchor) (markets : AvailableMarkets N) (T : ℕ)
    (post : ∀ out : ℕ → RoundResult N,
      ValidRun (Pool.batch N R) (runRound R markets) h T
        (Population.start (Pool.batch N R)) (fun i => out i.val) →
      priceMajority (fun i : Fin T => (out i.val).prices anchor) = h.positive) :
    Tree.Correct h (strategy R T anchor markets) := by
  apply trialStrategy_correct_of_runs
  intro results hrun
  let out : ℕ → RoundResult N := fun i =>
    if hh : i < T then results ⟨i, hh⟩ else ⟨fun _ => 0, fun _ => 0, []⟩
  have hout (i : Fin T) : out i.val = results i := by
    simp only [out, dite_eq_left i.isLt]
  have same : (fun i : Fin T => out i.val) = results := funext hout
  have hr := validRun_ext h (Population.start (Pool.batch N R)) markets same hrun
  simpa only [hout] using post out hr

private theorem vote_at_time {X e c j E m N R T : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (htime : T = X ^ (e + 1 + j)) (hX : 2 ≤ X) (hm : 1 ≤ m)
    (hE : E ≤ X ^ e) (hmSize : m ≤ (X * T) ^ c)
    (hexp : 4 * (13 + 2 * c * (e + 1 + j + 1)) < 2 ^ j)
    (x : Fin T → Fin N → ℚ) (failed : Finset (Fin T)) (tag : Fin T → Option (Fin (E + 1)))
    (hexc : (univ.filter fun t => tag t = none).card ≤ E)
    (hsuccess : ∀ t ∉ failed, ∀ i ∈ h.active,
      (R + 1 : ℚ) - (h.cost i : ℕ) ≤ h.signedPrice (x t i))
    (hblock : ∀ b : Fin (E + 1),
      ∑ t ∈ univ.filter (fun t => tag t = some b), (if t ∈ failed then (1 : ℝ) else 0) ≤
        (1 / 8 : ℝ) * (univ.filter (fun t => tag t = some b)).card +
          Real.logb 2 (64 * (m : ℝ))) :
    priceMajority (fun i => x i anchor) = h.positive := by
  subst T
  exact polynomial_trials_vote h hX hm hE hmSize hexp x failed tag hexc hsuccess hblock

/-- Section 7 applied to the exact public recursive algorithm and its adaptive experts. -/
theorem correct_of_roundGuarantees {N R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (hR : 0 < R) (markets : AvailableMarkets N) (g : RoundGuarantees h markets) :
    Tree.Correct h (strategy R (rounds N R) anchor markets) := by
  generalize htime : rounds N R = T
  apply strategy_correct_from_traces h markets T
  intro out hr
  let X := inputSize N R
  let M := (X * T) ^ Pool.catalogueExponent
  let r := Phases.Trace.fromHidden h out
  let hP := Phases.Trace.fromHidden_box h out
  let E := Phases.Trace.budget N r.R
  have exc : (Phases.events r.miss T).card ≤ E := r.exception_count T hR hP
  let tag := Phases.tag r.miss T E exc
  let failed : Finset (Fin T) := univ.filter fun t => failedTrial h (out t)
  have hX := (size_facts (R := R) anchor).1
  have hXpos : 0 < X := Nat.lt_of_lt_of_le (by decide : 0 < 2) hX
  have htx := htime.symm.trans (rounds_eq_source_exponent N R)
  have hTpos : 0 < T :=
    (Nat.mul_pos (pow_pos hXpos 150) (pow_pos hXpos 150)).trans_eq htime
  have hm : 1 ≤ M := Nat.one_le_pow _ _ (Nat.mul_pos hXpos hTpos)
  have hE := Pool.exception_size_power N R X (Nat.zero_lt_of_lt anchor.isLt)
    (size_facts (R := R) anchor).2.1 (size_facts (R := R) anchor).2.2 hX
  have hB : ∀ b : Fin (E + 1),
      ∑ t ∈ univ.filter (fun t => tag t = some b), (if t ∈ failed then (1 : ℝ) else 0) ≤
        (1 / 8 : ℝ) * (univ.filter (fun t => tag t = some b)).card +
          Real.logb 2 (64 * (M : ℝ)) := by
    intro b
    let F := fun t : ℕ => if failedTrial h (out t) then (1 : ℝ) else 0
    have hf (t : Fin T) : (if t ∈ failed then (1 : ℝ) else 0) = F t.val := by
      simp only [failed, F, mem_filter, mem_univ, true_and]
    simp_rw [hf]
    let s := univ.filter fun t : Fin T => tag t = some b
    by_cases hs : s.Nonempty
    · let seg := Phases.segment (T := T) (E := E) r.miss exc b hs
      have hcard : s.card = seg.length := seg.card_eq
      have hsum : (∑ t ∈ s, F t.val) = ∑ j ∈ range seg.length, F (seg.first.val + j) :=
        seg.sum_eq F
      change (∑ t ∈ s, F t.val) ≤ (1 / 8 : ℝ) * s.card + _
      rw [hsum, hcard]
      exact good_segment_bound h hR markets g out hr b seg
    · have empty := Finset.not_nonempty_iff_eq_empty.mp hs
      change (∑ t ∈ s, F t.val) ≤ (1 / 8 : ℝ) * s.card + _
      rw [empty]
      simp only [sum_empty, card_empty, Nat.cast_zero, mul_zero, zero_add]
      apply Real.logb_nonneg (by norm_num)
      exact_mod_cast (show 1 ≤ 64 * M by omega)
  have hsucc (t : Fin T) (ht : t ∉ failed) (i : Fin N) (hi : i ∈ h.active) :
      (R + 1 : ℚ) - (h.cost i : ℕ) ≤ h.signedPrice ((out t.val).prices i) := by
    apply succeeds_of_not_failed h (out t.val) _ i hi
    simp only [failed, mem_filter, mem_univ, true_and] at ht
    exact Bool.eq_false_iff.mpr ht
  exact vote_at_time (X := X) (e := Pool.exceptionExponent) (c := Pool.catalogueExponent)
    (j := 74) (E := E) (m := M) h htx hX hm hE le_rfl Pool.trial_exponent_adequate
    (fun i => (out i.val).prices) failed tag
    ((Phases.exceptional_fiber exc).trans_le exc) hsucc hB

end Recovery

section Unconditional

open Finset States.Mass Learning Charging

/-- Every recursive trial satisfies both the probe-budget and failed-trial charging guarantees
needed by the Section 7 campaign analysis. -/
theorem guarantees {N R : ℕ} {anchor : Fin N} (hidden : Hidden N R anchor)
    (markets : AvailableMarkets N) : RoundGuarantees hidden markets := by
  constructor
  · intro p output reached
    obtain ⟨o, actual, rfl⟩ := (Computation.reaches_map_iff ..).mp reached
    exact TrialExecution.run_reaches_probeBudget hidden
      (populationExperts p) (markets (populationExperts p))
      (populationWeights p) p.nonnegative o actual
  · intro p output reached sel roster compares miss
    obtain ⟨o, actual, rfl⟩ := (Computation.reaches_map_iff ..).mp reached
    have keeps : TrialExecution.LoggedComparisons hidden (populationExperts p) sel o.val.log := by
      intro pr hp s hs t ht
      exact compares s hs t (List.mem_flatMap.mpr ⟨pr, hp, ht⟩)
    have fails :
        ¬ (States.FiniteState.root hidden).wins hidden (fun _ _ => 0) o.val.prices := by
      intro success
      dsimp only [failedTrial, resultOf] at miss
      obtain ⟨i, hi, less⟩ := of_decide_eq_true miss
      have ok := success i hi
      have bound : (R + 1 : ℚ) - (hidden.cost i : ℕ) ≤ hidden.signedPrice (o.val.prices i) := by
        simpa only [States.FiniteState.value, States.FiniteState.shift, States.FiniteState.decode,
          States.FiniteState.root, rootVertex, States.priority, States.signed,
          Hidden.signedPrice, sub_zero] using ok
      exact (not_lt_of_ge bound) less
    have charge := TrialExecution.run_failure_charge hidden (populationExperts p)
      (markets (populationExperts p)) sel roster (populationWeights p) p.nonnegative
      o actual keeps fails
    unfold weighted at charge
    rw [rootWeight_eq_skeleton_charge] at charge
    simpa only [resultOf_scores, rootSkeleton] using charge

/-- Designated-anchor sign-recovery component of Theorem 2 (Extremal prices, p. 6) of
[OpenAI2026StronglyPolynomialLP]: on a single uniformly signed active set with a designated anchor
and individual Boolean queries, the recursive algorithm succeeds on every admissible
designated-label transcript. By contrast, the source Theorem 2 receives label vectors and returns
a price vector meeting all consistent demands, and its polynomial bit-time guarantee is distinct
from the Lean query-height bound stated separately below. -/
theorem recover_sign {N R : ℕ} {anchor : Fin N} (hidden : Hidden N R anchor)
    (hR : 0 < R) : Tree.Correct hidden (referenceStrategy R (rounds N R) anchor) :=
  correct_of_roundGuarantees hidden hR _ (guarantees hidden _)

private theorem combine_query_bounds {answer T q x upper : ℕ} (p b k d : ℕ)
    (work : answer ≤ T * q) (trialCount : T = x ^ p)
    (queries : q ≤ upper ^ k) (upperBound : upper ≤ x ^ b) (deg : p + b * k = d) :
    answer ≤ x ^ d := by
  calc
    answer ≤ T * q := work
    _ ≤ x ^ p * (x ^ b) ^ k := Nat.mul_le_mul trialCount.le
      (queries.trans (Nat.pow_le_pow_left upperBound k))
    _ = x ^ d := by rw [← pow_mul, ← pow_add, deg]

set_option exponentiation.threshold 300 in
/-- With the fixed effective trial count, at most a fixed polynomial number of Boolean queries are
asked even when every reply is inconsistent (this query bound is distinct from the source's
polynomial bit time in Theorem 2, p. 6). -/
theorem recursive_query_bound {N : ℕ} (R : ℕ) (anchor : Fin N) :
    (referenceStrategy R (rounds N R) anchor).height ≤ (inputSize N R) ^ 1510 := by
  have hX2 : 2 ≤ inputSize N R := by
    have hlt := anchor.isLt
    rw [inputSize_eq]
    omega
  have hXn : N + 1 ≤ inputSize N R := by
    rw [inputSize_eq]
    omega
  have hbase : 2 * (N + 1) ≤ (inputSize N R) ^ 2 := by
    rw [pow_two]
    exact Nat.mul_le_mul hX2 hXn
  exact combine_query_bounds (x := inputSize N R) (T := rounds N R) 300 2 605 1510
    (strategy_height R (rounds N R) anchor
      (fun xs => TrialExecution.marketSolverAtCommonWeightUnit xs))
    (rounds_eq N R) (TrialExecution.queryBound_polynomial N) hbase rfl

/-- The ceil logarithm in the manuscript and the floor logarithm in the comparator
differ by at most one input bit. -/
theorem inputSize_le_machine (N R : ℕ) :
    inputSize N R ≤ 2 * (N + (R + 1).log2 + 1) := by
  have hp : R + 1 < 2 ^ ((R + 1).log2 + 1) := by
    rw [Nat.log2_eq_log_two]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have hs : R.size ≤ (R + 1).log2 + 1 := Nat.size_le.mpr ((Nat.lt_succ_self R).trans hp)
  rw [inputSize_eq]
  omega

private theorem substitute_size {cost size scale raw : ℕ} (d : ℕ)
    (first : cost ≤ size ^ d) (second : size ≤ scale * raw) :
    cost ≤ scale ^ d * raw ^ d :=
  (first.trans (Nat.pow_le_pow_left second d)).trans_eq (Nat.mul_pow scale raw d)

/-- Machine-logarithm form of the fixed-degree polynomial worst-case query bound for
`referenceStrategy`. -/
theorem recursive_query_bound_machine {N : ℕ} (R : ℕ) (anchor : Fin N) :
    (referenceStrategy R (rounds N R) anchor).height ≤
      2 ^ 1510 * (N + (R + 1).log2 + 1) ^ 1510 :=
  substitute_size 1510 (recursive_query_bound R anchor) (inputSize_le_machine N R)

end Unconditional

end Campaign

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame
