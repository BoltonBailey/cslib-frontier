/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.UniformNat
public import CslibFrontier.Languages.Probabilistic.Repeat
public import CslibFrontier.Languages.Probabilistic.Retry
import CslibFrontier.Probability.Option
import CslibFrontier.Probability.PMF.Option.Bind
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Foundations.Data.Nat.BinarySize
import Mathlib.Tactic.FieldSimp
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.FinIndex

/-!
# Finite-attempt uniform interval and integer-box sampling

Draw a fixed number of capped fair-bit samples and retain the first valid index. Exhaustion is
an explicit `none`, never an unbounded retry. Conditioned on success the result is uniform;
the unconditional law retains its failure mass. Bounds and all attempt/coordinate counts are
runtime inputs. The strict PPT implementation uses unary resource parameters.

At a positive interval bound, let `p = (dyadicSize bound - bound) / dyadicSize bound`.
The exact failure mass is `p ^ attempts`; every valid index has mass
`(1 - p ^ attempts) / bound`. The box success mass is `(1 - p ^ attempts) ^ dimension`, with
`bound = 2 * radius + 1`, and every Boolean test has unconditional error at most
`dimension * (1 / 2) ^ attempts`. No conditioning is part of the sampled program.

An empty interval always fails. Zero dimension returns `some []` without drawing even when
attempts is zero; radius zero is a singleton reference box but can still suffer retry failure.
These samplers are only a foundation for cryptographic realizations: a simulator's full
transcript/error and an extractor's implementation require separate proofs.

`sampleUniformIntervalRetry` stops at the first accepted attempt (`OracleComp.retry`), drawing
`bound.size` fair bits per attempt. It has the law of `sampleUniformInterval` and draws at most
`2 * bound.size` fair bits in expectation, whatever the attempt budget.

## Main definitions

* `Cslib.ProbComp.sampleUniformInterval`: bounded retry with an explicit failure result.
* `Cslib.ProbComp.sampleUniformIntervalRetry`: the same law, stopping at the first accepted
  binary attempt (`Cslib.ProbComp.sampleUniformIntervalAttempt`).
* `Cslib.ProbComp.intervalFailure`, `Cslib.ProbComp.intervalSuccess`: exact event masses.
* `Cslib.ProbComp.collectBox`, `Cslib.ProbComp.sampleIntegerBox`: coordinate gathering and
  coordinatewise finite-attempt integer-box sampling.
* `Cslib.ProbComp.integerBoxLaw`: the exact mathematical uniform reference law.

## Main results

* `Cslib.ProbComp.eval_sampleUniformInterval_none`,
  `Cslib.ProbComp.eval_sampleUniformInterval_some_toReal`: the full interval law.
* `Cslib.ProbComp.le_eval_sampleUniformInterval_some`: each valid index has mass at least
  `(1 - (1 / 2) ^ attempts) / bound`.
* `Cslib.ProbComp.eval_sampleUniformIntervalRetry`,
  `Cslib.ProbComp.queriesSatisfy_sampleUniformIntervalRetry`,
  `Cslib.ProbComp.expectedCost_sampleUniformIntervalRetry_le`,
  `Cslib.ProbComp.expectedCost_sampleUniformIntervalRetry_fairBit_le`: early stopping keeps the law,
  queries only fair bits (`unifFin 1`), and has expected cost at most `2 * bound.size * cost 1` for
  any query cost (at most `2 * bound.size` fair bits).
* `Cslib.ProbComp.sampleUniformInterval_conditional`: conditional uniformity at observable
  success events.
* `Cslib.ProbComp.sampleUniformInterval_test_error_le`: unconditional interval error,
  including the binary-bound implementation.
* `Cslib.ProbComp.eval_sampleIntegerBox_some`, `Cslib.ProbComp.eval_sampleIntegerBox_none`:
  the full joint success/failure law.
* `Cslib.ProbComp.sampleIntegerBox_test_error_le`: explicit unconditional statistical error.
* `Cslib.ProbComp.sampleIntegerBox_support`: exact output dimension and integer bounds.
-/

public section

namespace Cslib.ProbComp

open Probability
open scoped ENNReal NNReal

/-- The probability that one capped draw is rejected. At bound zero every draw is rejected. -/
@[expose] noncomputable def intervalFailure (bound : ℕ) : ℝ≥0 :=
  (dyadicSize bound - bound : ℕ) / dyadicSize bound

/-- Draw all `attempts` capped samples, then return their first index strictly below `bound`.
Zero attempts and bound zero return `none`. -/
@[expose] noncomputable def sampleUniformInterval (bound attempts : ℕ) : ProbComp (Option ℕ) :=
  (fun values => values.find? (fun value => decide (value < bound))) <$>
    OracleComp.replicate attempts (sampleBoundedIndex bound)

/-- With no attempts, exhaustion is immediate. -/
@[simp] theorem sampleUniformInterval_zero (bound : ℕ) :
    sampleUniformInterval bound 0 = pure none := rfl

/-- The capped sampler is also a binary natural sampler followed by binary capping. This
identity permits a binary implementation without writing the numerical bound in unary. -/
theorem sampleBoundedIndex_eq_binary (bound : ℕ) :
    sampleBoundedIndex bound = (min bound ·) <$> sampleBinaryNat (Nat.log 2 bound + 1) := by
  unfold sampleBoundedIndex sampleBinaryNat
  rw [Functor.map_map]
  congr 1 with word : 1
  exact BitString.boundedBinaryValue_eq bound word

/-- A capped draw has equal mass at each valid index. -/
theorem eval_sampleBoundedIndex_lt (bound value : ℕ) (hvalue : value < bound) :
    ProbComp.eval (sampleBoundedIndex bound) value = (dyadicSize bound : ℝ≥0∞)⁻¹ := by
  rw [eval_sampleBoundedIndex]
  change ((PMF.uniformOfFintype (Fin (dyadicSize bound))).map
    (fun i => min bound i.val)) value = _
  let j : Fin (dyadicSize bound) := ⟨value, hvalue.trans (lt_dyadicSize bound)⟩
  rw [PMF.map_apply_eq_of_unique _ (a₀ := j) (Nat.min_eq_right hvalue.le)
    fun i _ h => by fin_index [j]]
  simp [j]

/-- All the excess dyadic mass is the rejection sentinel. -/
theorem eval_sampleBoundedIndex_sentinel (bound : ℕ) :
    ProbComp.eval (sampleBoundedIndex bound) bound = (intervalFailure bound : ℝ≥0∞) := by
  rw [eval_sampleBoundedIndex]
  change ((PMF.uniformOfFintype (Fin (dyadicSize bound))).map
    (fun i => min bound i.val)) bound = _
  have hcard : (Finset.univ.filter (fun i : Fin (dyadicSize bound) => bound ≤ i.val)).card =
      dyadicSize bound - bound := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin (dyadicSize bound) => i.val < bound)
    simp only [Fin.card_filter_val_lt, Finset.card_univ, Fintype.card_fin,
      Nat.min_eq_right (lt_dyadicSize bound).le, not_lt] at h
    omega
  have hmin (i : Fin (dyadicSize bound)) : bound = min bound i.val ↔ bound ≤ i.val := by omega
  simp only [PMF.map_apply, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.card_fin, hmin]
  simp [← Finset.sum_filter, intervalFailure, div_eq_mul_inv, hcard]

/-- The retry law, including the remaining failure event. All unused draws are integrated out. -/
theorem eval_sampleUniformInterval_succ (bound attempts : ℕ) :
    ProbComp.eval (sampleUniformInterval bound (attempts + 1)) =
      (ProbComp.eval (sampleBoundedIndex bound)).bind fun value =>
        if value < bound then PMF.pure (some value)
        else ProbComp.eval (sampleUniformInterval bound attempts) := by
  simp only [sampleUniformInterval, OracleComp.replicate_succ, ProbComp.eval_map,
    ProbComp.eval_bind, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg (PMF.bind _) (funext fun value => ?_)
  by_cases h : value < bound
  · simp only [List.find?_cons, h, decide_true, ↓reduceIte]
    exact PMF.map_const _ _
  · simp [h]

/-- A capped draw is never above its sentinel. -/
theorem le_bound_of_mem_support_sampleBoundedIndex {bound value : ℕ}
    (h : value ∈ (ProbComp.eval (sampleBoundedIndex bound)).support) : value ≤ bound := by
  rw [eval_sampleBoundedIndex, PMF.mem_support_map_iff] at h
  obtain ⟨i, _, rfl⟩ := h
  exact min_le_left _ _

private theorem capped_eq_zero {bound value : ℕ} (h : bound < value) :
    ProbComp.eval (sampleBoundedIndex bound) value = 0 :=
  (PMF.apply_eq_zero_iff _ _).mpr fun hm =>
    (not_le_of_gt h) (le_bound_of_mem_support_sampleBoundedIndex hm)

private theorem retry_none (bound : ℕ) (next : PMF (Option ℕ)) :
    ((ProbComp.eval (sampleBoundedIndex bound)).bind fun value =>
      if value < bound then PMF.pure (some value) else next) none =
      (intervalFailure bound : ℝ≥0∞) * next none := by
  rw [PMF.bind_apply_eq_of_unique _ (a₀ := bound) fun value hsupp hne => by
    simp [lt_of_le_of_ne (le_bound_of_mem_support_sampleBoundedIndex hsupp) hne]]
  simp only [lt_self_iff_false, ↓reduceIte, eval_sampleBoundedIndex_sentinel]

private theorem retry_some (bound value : ℕ) (next : PMF (Option ℕ)) :
    ((ProbComp.eval (sampleBoundedIndex bound)).bind fun i =>
      if i < bound then PMF.pure (some i) else next) (some value) =
      (intervalFailure bound : ℝ≥0∞) * next (some value) +
        if value < bound then (dyadicSize bound : ℝ≥0∞)⁻¹ else 0 := by
  let μ := ProbComp.eval (sampleBoundedIndex bound)
  have hterm (i : ℕ) : μ i *
      (if i < bound then PMF.pure (some i) else next) (some value) =
      (if i = bound then μ bound * next (some value) else 0) +
        (if i = value ∧ value < bound then μ value else 0) := by
    rcases lt_trichotomy i bound with hi | rfl | hi
    · rcases eq_or_ne i value with rfl | hiv
      · simp [hi, hi.ne]
      · simp [hi, hi.ne, hiv, hiv.symm]
    · by_cases hiv : i = value <;> simp [hiv]
    · rcases eq_or_ne i value with rfl | hiv <;>
        simp [μ, capped_eq_zero hi, hi.ne', hi.not_gt, *]
  change (∑' i, μ i * (if i < bound then PMF.pure (some i) else next) (some value)) = _
  simp_rw [hterm]
  rw [tsum_add]
  by_cases hv : value < bound <;>
    simp [hv, μ, eval_sampleBoundedIndex_sentinel, eval_sampleBoundedIndex_lt]

/-- The exact exhaustion probability after a finite number of attempts. -/
theorem eval_sampleUniformInterval_none (bound attempts : ℕ) :
    ProbComp.eval (sampleUniformInterval bound attempts) none =
      (intervalFailure bound : ℝ≥0∞) ^ attempts := by
  induction attempts with
  | zero => simp
  | succ attempts ih =>
    rw [eval_sampleUniformInterval_succ, retry_none, ih, pow_succ, mul_comm]

/-- Every valid index has the same geometric-series mass; invalid indices have zero mass. -/
theorem eval_sampleUniformInterval_some (bound attempts value : ℕ) :
    ProbComp.eval (sampleUniformInterval bound attempts) (some value) =
      if value < bound then
        (∑ j ∈ Finset.range attempts, (intervalFailure bound : ℝ≥0∞) ^ j) /
          dyadicSize bound else 0 := by
  induction attempts with
  | zero => simp
  | succ attempts ih =>
    rw [eval_sampleUniformInterval_succ, retry_some, ih]
    by_cases hv : value < bound
    · simp only [hv, ↓reduceIte, div_eq_mul_inv, Finset.sum_range_succ', pow_zero, pow_succ',
        ← Finset.mul_sum]
      ring
    · simp [hv]

/-- Every index that the interval sampler can return is below the bound. -/
theorem lt_of_mem_support_sampleUniformInterval {bound attempts value : ℕ}
    (h : some value ∈ (ProbComp.eval (sampleUniformInterval bound attempts)).support) :
    value < bound := by
  by_contra hv
  exact (PMF.mem_support_iff _ _).1 h (by simp [eval_sampleUniformInterval_some, hv])

/-- Positive bounds accept with probability at least one half on each attempt. -/
theorem intervalFailure_le_half {bound : ℕ} (hbound : 0 < bound) :
    intervalFailure bound ≤ 1 / 2 := by
  have hsize : dyadicSize bound ≤ 2 * bound := by
    have := Nat.pow_log_le_self 2 hbound.ne'
    simp only [dyadicSize, pow_succ]; omega
  have hpos : (0 : ℝ≥0) < dyadicSize bound := mod_cast dyadicSize_pos bound
  rw [intervalFailure, div_le_div_iff₀ hpos two_pos, one_mul]
  exact_mod_cast (by omega : (dyadicSize bound - bound) * 2 ≤ dyadicSize bound)

/-- Exhaustion is exponentially unlikely at a positive bound; zero remains a separate case. -/
theorem eval_sampleUniformInterval_none_le {bound : ℕ} (hbound : 0 < bound) (attempts : ℕ) :
    ProbComp.eval (sampleUniformInterval bound attempts) none ≤ (1 / 2 : ℝ≥0∞) ^ attempts := by
  rw [eval_sampleUniformInterval_none]
  exact pow_le_pow_left (by simpa using ENNReal.coe_le_coe.mpr (intervalFailure_le_half hbound))
    attempts

/-- A real-valued form of the complete success law, with no conditioning away of failure. -/
theorem eval_sampleUniformInterval_some_toReal {bound : ℕ} (hbound : 0 < bound)
    (attempts value : ℕ) :
    (ProbComp.eval (sampleUniformInterval bound attempts) (some value)).toReal =
      if value < bound then (1 - (intervalFailure bound : ℝ) ^ attempts) / bound else 0 := by
  rw [eval_sampleUniformInterval_some]
  by_cases hv : value < bound
  · simp only [hv, ↓reduceIte]
    ennreal_to_real
    have hD : (dyadicSize bound : ℝ) ≠ 0 := by exact_mod_cast (dyadicSize_pos bound).ne'
    have hb : (bound : ℝ) ≠ 0 := by exact_mod_cast hbound.ne'
    have hrel : (1 - (intervalFailure bound : ℝ)) * dyadicSize bound = bound := by
      simp only [intervalFailure, NNReal.coe_div, NNReal.coe_natCast,
        Nat.cast_sub (lt_dyadicSize bound).le]
      field_simp
      ring
    rw [div_eq_div_iff hD hb, ← hrel, ← mul_assoc, geom_sum_mul_neg]
  · simp [hv]

/-- Every valid index has mass at least `(1 - (1 / 2) ^ attempts) / bound` at a positive bound. -/
theorem le_eval_sampleUniformInterval_some {bound : ℕ} (hbound : 0 < bound) (attempts : ℕ)
    {value : ℕ} (hvalue : value < bound) :
    ENNReal.ofReal ((1 - (1 / 2 : ℝ) ^ attempts) / bound) ≤
      ProbComp.eval (sampleUniformInterval bound attempts) (some value) := by
  rw [ENNReal.ofReal_le_iff_le_toReal (PMF.apply_ne_top _ _),
    eval_sampleUniformInterval_some_toReal hbound, ite_eq_left hvalue]
  have hhalf : (intervalFailure bound : ℝ) ≤ 1 / 2 := mod_cast intervalFailure_le_half hbound
  gcongr

/-! ### Early stopping -/

/-- One binary attempt for `[0, bound)`: draw `bound.size` fair bits and keep the value when it is
strictly below `bound`. -/
@[expose] noncomputable def sampleUniformIntervalAttempt (bound : ℕ) : ProbComp (Option ℕ) :=
  (fun value => if value < bound then some value else none) <$> sampleBinaryNat bound.size

/-- At most `attempts` binary attempts for `[0, bound)`, stopping at the first accepted value.
Its law is that of `sampleUniformInterval` (`eval_sampleUniformIntervalRetry`), every oracle call
is a fair bit (`queriesSatisfy_sampleUniformIntervalRetry`), and its expected cost under any query
cost `cost` is at most `2 * bound.size * cost 1` (`expectedCost_sampleUniformIntervalRetry_le`,
`expectedCost_sampleUniformIntervalRetry_fairBit_le`). -/
@[expose] noncomputable def sampleUniformIntervalRetry (bound attempts : ℕ) : ProbComp (Option ℕ) :=
  Option.join <$>
    OracleComp.retry (fun o => o.isSome = true) (sampleUniformIntervalAttempt bound) attempts

/-- A binary draw of `bound.size` bits accepts each valid index with the same mass as a capped
draw, and rejects with the same mass. -/
private theorem bind_sampleBinaryNat_size (bound : ℕ) (next : PMF (Option ℕ)) :
    ((ProbComp.eval (sampleBinaryNat bound.size)).bind fun value =>
      if value < bound then PMF.pure (some value) else next) =
      (ProbComp.eval (sampleBoundedIndex bound)).bind fun value =>
        if value < bound then PMF.pure (some value) else next := by
  rcases Nat.eq_zero_or_pos bound with rfl | hbound
  · simp [PMF.bind_const]
  rw [sampleBoundedIndex_eq_binary, ProbComp.eval_map, PMF.bind_map,
    Nat.size_eq_log_two_add_one hbound.ne']
  refine congrArg (PMF.bind _) (funext fun value => ?_)
  grind

/-- Stopping at the first accepted attempt does not change the law. -/
theorem eval_sampleUniformIntervalRetry (bound attempts : ℕ) :
    ProbComp.eval (sampleUniformIntervalRetry bound attempts) =
      ProbComp.eval (sampleUniformInterval bound attempts) := by
  induction attempts with
  | zero => simp [sampleUniformIntervalRetry]
  | succ attempts ih =>
    rw [eval_sampleUniformInterval_succ, ← ih, ← bind_sampleBinaryNat_size]
    simp only [sampleUniformIntervalRetry, OracleComp.retry_succ, sampleUniformIntervalAttempt,
      map_bind, bind_map_left, ProbComp.eval_bind, ProbComp.eval_map]
    refine congrArg (PMF.bind _) (funext fun value => ?_)
    by_cases hv : value < bound <;> simp [hv]

/-- One attempt has the law of a one-attempt `sampleUniformInterval`. -/
private theorem eval_sampleUniformIntervalAttempt (bound : ℕ) :
    ProbComp.eval (sampleUniformIntervalAttempt bound) =
      ProbComp.eval (sampleUniformInterval bound 1) := by
  rw [eval_sampleUniformInterval_succ, ← bind_sampleBinaryNat_size, sampleUniformIntervalAttempt,
    ProbComp.eval_map]
  refine (PMF.bind_pure_comp _ _).symm.trans (congrArg (PMF.bind _) (funext fun value => ?_))
  by_cases hv : value < bound <;> simp [hv]

private theorem expectedCost_sampleList (cost : ℕ → ℝ≥0∞) (width : ℕ) :
    OracleComp.expectedCost ProbComp.unifOracle cost (BitString.sampleList width) =
      width * cost 1 := by
  have hu : OracleComp.expectedCost ProbComp.unifOracle cost (ProbComp.uniform Bool) = cost 1 := by
    simp [ProbComp.uniform, ProbComp.unifFin]
  induction width with
  | zero => simp [BitString.sampleList]
  | succ k ih =>
    rw [BitString.sampleList, OracleComp.expectedCost_bind, hu]
    simp only [OracleComp.expectedCost_bind, OracleComp.expectedCost_pure, zero_add,
      ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ih, Nat.cast_succ, add_mul, add_comm]

/-- Every oracle call made by `sampleUniformIntervalRetry bound attempts` is a fair-bit draw
(`unifFin 1`). -/
theorem queriesSatisfy_sampleUniformIntervalRetry (bound attempts : ℕ) :
    OracleComp.QueriesSatisfy (· = 1) (sampleUniformIntervalRetry bound attempts) := by
  have hlist (w : ℕ) : OracleComp.QueriesSatisfy (· = 1) (BitString.sampleList w) := by
    induction w with
    | zero => exact OracleComp.QueriesSatisfy.pure []
    | succ k ih =>
      refine OracleComp.QueriesSatisfy.bind ?_ fun _ =>
        OracleComp.QueriesSatisfy.bind ih fun _ => OracleComp.QueriesSatisfy.pure _
      simpa [ProbComp.uniform, ProbComp.unifFin, PFunctor.FreeM.map_eq_map] using
        OracleComp.QueriesSatisfy.query (spec := unifSpec) (p := (· = 1)) rfl
  have hattempt : OracleComp.QueriesSatisfy (· = 1) (sampleUniformIntervalAttempt bound) := by
    simpa [sampleUniformIntervalAttempt, sampleBinaryNat] using hlist bound.size
  rw [sampleUniformIntervalRetry, OracleComp.queriesSatisfy_map_iff]
  induction attempts with
  | zero => exact OracleComp.QueriesSatisfy.pure none
  | succ k ih =>
    refine OracleComp.QueriesSatisfy.bind hattempt fun o => ?_
    split_ifs
    · exact OracleComp.QueriesSatisfy.pure (some o)
    · exact ih

/-- **Expected query cost of early stopping.** Whatever the query cost `cost` and attempt budget,
`sampleUniformIntervalRetry bound attempts` has expected cost at most `2 * bound.size * cost 1`:
every query is a fair bit (`unifFin 1`), each attempt draws `bound.size` fair bits, and at a
positive bound each attempt rejects with probability at most `1 / 2`. -/
theorem expectedCost_sampleUniformIntervalRetry_le (cost : ℕ → ℝ≥0∞) (bound attempts : ℕ) :
    OracleComp.expectedCost ProbComp.unifOracle cost
      (sampleUniformIntervalRetry bound attempts) ≤ 2 * (bound.size : ℝ≥0∞) * cost 1 := by
  have hcost : OracleComp.expectedCost ProbComp.unifOracle cost
      (sampleUniformIntervalAttempt bound) = (bound.size : ℝ≥0∞) * cost 1 := by
    simp [sampleUniformIntervalAttempt, sampleBinaryNat, expectedCost_sampleList]
  rw [sampleUniformIntervalRetry, OracleComp.expectedCost_map]
  rcases Nat.eq_zero_or_pos bound with rfl | hbound
  · simp [OracleComp.expectedCost_retry, hcost]
  have hset : {o : Option ℕ | ¬o.isSome = true} = {none} := by
    ext (_ | _) <;> simp
  have hfail : (ProbComp.eval (sampleUniformIntervalAttempt bound)).toOuterMeasure
      {o : Option ℕ | ¬o.isSome = true} ≤ 2⁻¹ := by
    rw [hset, PMF.toOuterMeasure_apply_singleton, eval_sampleUniformIntervalAttempt]
    simpa using eval_sampleUniformInterval_none_le hbound 1
  simpa [hcost, mul_assoc] using
    OracleComp.expectedCost_retry_le_two_mul _ _ ProbComp.unifOracle cost hfail attempts

/-- **Expected fair-bit cost of early stopping.** Charging `1` for each fair-bit query
(`unifFin 1`) and `⊤` for every other `unifSpec` query, `sampleUniformIntervalRetry bound
attempts` has expected cost at most `2 * bound.size`, whatever the attempt budget. -/
theorem expectedCost_sampleUniformIntervalRetry_fairBit_le (bound attempts : ℕ) :
    OracleComp.expectedCost ProbComp.unifOracle (fun n => if n = 1 then 1 else ⊤)
      (sampleUniformIntervalRetry bound attempts) ≤ 2 * (bound.size : ℝ≥0∞) := by
  simpa using expectedCost_sampleUniformIntervalRetry_le
    (fun n => if n = 1 then 1 else ⊤) bound attempts

private theorem option_false {α : Type} (μ : PMF (Option α)) :
    (μ.map Option.isSome) false = μ none :=
  PMF.map_apply_eq_of_unique μ rfl fun o _ h => by cases o <;> simp_all

private theorem option_success_toReal {α : Type} (μ : PMF (Option α)) :
    ((μ.map Option.isSome) true).toReal = 1 - (μ none).toReal := by
  rw [Probability.PMF.toReal_true_eq_one_sub, option_false]

/-- The denominator used for conditioning is exactly the probability of success. -/
theorem eval_sampleUniformInterval_success (bound attempts : ℕ) :
    (((ProbComp.eval (sampleUniformInterval bound attempts)).map Option.isSome) true).toReal =
      1 - (intervalFailure bound : ℝ) ^ attempts := by
  rw [option_success_toReal, eval_sampleUniformInterval_none, ENNReal.toReal_pow,
    ENNReal.coe_toReal]

/-- Conditioned on the observable success event, every valid interval value has probability
`1 / bound`. Positivity of the attempt budget and bound makes this conditioning meaningful. -/
theorem sampleUniformInterval_conditional {bound attempts value : ℕ}
    (hbound : 0 < bound) (hattempts : 0 < attempts) (hvalue : value < bound) :
    (ProbComp.eval (sampleUniformInterval bound attempts) (some value)).toReal /
      (((ProbComp.eval (sampleUniformInterval bound attempts)).map Option.isSome) true).toReal =
        (1 : ℝ) / bound := by
  have hp : (intervalFailure bound : ℝ) ≤ 1 / 2 := mod_cast intervalFailure_le_half hbound
  have hpow : (intervalFailure bound : ℝ) ^ attempts < 1 :=
    pow_lt_one₀ (NNReal.coe_nonneg _) (by linarith) hattempts.ne'
  have hden : 1 - (intervalFailure bound : ℝ) ^ attempts ≠ 0 := by linarith
  rw [eval_sampleUniformInterval_some_toReal hbound, ite_eq_left hvalue,
    eval_sampleUniformInterval_success]
  field_simp

/-- Total mass retained by the finite-attempt sampler. -/
@[expose] noncomputable def intervalSuccess (bound attempts : ℕ) : ℝ≥0 :=
  1 - intervalFailure bound ^ attempts

private theorem intervalFailure_le_one (bound : ℕ) : intervalFailure bound ≤ 1 := by
  have h := (ProbComp.eval (sampleBoundedIndex bound)).coe_le_one bound
  rw [eval_sampleBoundedIndex_sentinel] at h
  exact_mod_cast h

private theorem intervalSuccess_coe (bound attempts : ℕ) :
    (intervalSuccess bound attempts : ℝ) = 1 - (intervalFailure bound : ℝ) ^ attempts := by
  simp only [intervalSuccess, NNReal.coe_sub (pow_le_one₀ zero_le (intervalFailure_le_one bound)),
    NNReal.coe_one, NNReal.coe_pow]

private theorem uniformFin_nat_apply (bound value : ℕ) [NeZero bound] :
    ((PMF.uniformOfFintype (Fin bound)).map Fin.val) value =
      if value < bound then (bound : ℝ≥0∞)⁻¹ else 0 := by
  by_cases hv : value < bound
  · rw [PMF.map_apply_eq_of_unique _ (a₀ := ⟨value, hv⟩) rfl fun _ _ h => Fin.ext h]
    simp [hv]
  · simp only [hv, ↓reduceIte]
    exact PMF.map_apply_eq_zero_of_forall_ne _ fun i _ h => hv (h ▸ i.isLt)

/-- The successful part of the full sampler law is its success mass times exact uniformity. -/
theorem eval_sampleUniformInterval_some_eq (bound attempts value : ℕ) [NeZero bound] :
    ProbComp.eval (sampleUniformInterval bound attempts) (some value) =
      (intervalSuccess bound attempts : ℝ≥0∞) *
        ((PMF.uniformOfFintype (Fin bound)).map Fin.val) value := by
  ennreal_to_real
  rw [eval_sampleUniformInterval_some_toReal (Nat.pos_of_ne_zero (NeZero.ne bound)),
    intervalSuccess_coe, uniformFin_nat_apply]
  by_cases hv : value < bound <;> simp [hv, div_eq_mul_inv]

private theorem optional_map_density {α β : Type} (μ : PMF (Option α)) (ν : PMF α)
    (mass : ℝ≥0∞) (h : ∀ a, μ (some a) = mass * ν a) (f : α → β) (b : β) :
    (μ.map (fun x => x.elim none (fun a => some (f a)))) (some b) = mass * (ν.map f) b := by
  classical
  rw [PMF.map_apply, tsum_option_eq]
  simp only [Option.elim_none, Option.elim_some, reduceCtorEq, ↓reduceIte, zero_add,
    Option.some.injEq]
  simp_rw [h]
  rw [PMF.map_apply, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun a => by split_ifs <;> simp

/-- Gather successful coordinates, preserving the entire failure event. -/
@[expose] def collectBox (values : List (Option ℤ)) : Option (List ℤ) :=
  if values.all Option.isSome then some (values.map (fun value => value.getD 0)) else none

/-- Gathering coordinates agrees with ordinary option sequencing. -/
theorem collectBox_cons (value : Option ℤ) (values : List (Option ℤ)) :
    collectBox (value :: values) = (do
      let z ← value
      let rest ← collectBox values
      pure (z :: rest)) := by
  cases value with
  | none => simp [collectBox]
  | some z =>
    by_cases h : values.all Option.isSome <;> simp [collectBox, h]

/-- Successful gathering preserves every coordinate and cannot hide a failed coordinate. -/
theorem collectBox_eq_some (values : List (Option ℤ)) (out : List ℤ) :
    collectBox values = some out ↔ values = out.map some := by
  induction values generalizing out with
  | nil => cases out <;> simp [collectBox]
  | cons value values ih =>
    rw [collectBox_cons]
    cases value <;> cases out <;> cases h : collectBox values <;> simp [← ih, h]

/-- Sample each coordinate of `[-radius,radius]^dimension` with its own finite attempt budget.
The result is a list of exactly `dimension` integers on success. Radius is a unary resource in the
strict PPT certificate; this definition makes no logarithmic-radius complexity claim. -/
@[expose]
noncomputable def sampleIntegerBox (radius dimension attempts : ℕ) : ProbComp (Option (List ℤ)) :=
  collectBox <$> OracleComp.replicate dimension
    ((fun value => value.elim none (fun (i : ℕ) => some ((i : ℤ) - radius))) <$>
      sampleUniformInterval (2 * radius + 1) attempts)

/-- An empty box has one point and needs no samples, even with no attempts. -/
@[simp] theorem sampleIntegerBox_zero_dimension (radius attempts : ℕ) :
    sampleIntegerBox radius 0 attempts = pure (some []) := rfl

/-- Reference uniform box law, represented as a list of independent uniform integer coordinates.
This is a mathematical PMF, not an assertion of exact fair-bit realizability. -/
noncomputable def integerBoxLaw (radius dimension : ℕ) : PMF (List ℤ) :=
  (PMF.iid ((PMF.uniformOfFintype (Fin (2 * radius + 1))).map
    (fun i => (i.val : ℤ) - radius)) dimension).map List.ofFn

private theorem iid_list_apply {α : Type} (μ : PMF α) {n : ℕ} (f : Fin n → α) :
    ((PMF.iid μ n).map List.ofFn) (List.ofFn f) = ∏ i, μ (f i) := by
  rw [PMF.map_apply_eq_of_unique _ rfl fun _ _ h => List.ofFn_injective h, PMF.iid_apply]

private theorem gather_iid_apply (μ : PMF (Option ℤ)) {n : ℕ} (f : Fin n → ℤ) :
    ((PMF.iid μ n).map (fun v => collectBox (List.ofFn v))) (some (List.ofFn f)) =
      ∏ i, μ (some (f i)) := by
  rw [PMF.map_apply_eq_of_unique _ (a₀ := fun i => some (f i))
      (by simp [collectBox_eq_some, List.map_ofFn, Function.comp_def]) fun g _ h => by
        simpa [collectBox_eq_some, List.map_ofFn, List.ofFn_injective.eq_iff,
          Function.comp_def] using h,
    PMF.iid_apply]

private theorem gather_off_length (μ : PMF (Option ℤ)) (n : ℕ) (out : List ℤ)
    (hlen : out.length ≠ n) :
    ((PMF.iid μ n).map (fun v => collectBox (List.ofFn v))) (some out) = 0 :=
  PMF.map_apply_eq_zero_of_forall_ne _ fun _ _ hv =>
    hlen (by simpa using (congrArg List.length ((collectBox_eq_some _ _).mp hv)).symm)

private theorem iid_off_length (μ : PMF ℤ) (n : ℕ) (out : List ℤ)
    (hlen : out.length ≠ n) : ((PMF.iid μ n).map List.ofFn) out = 0 :=
  PMF.map_apply_eq_zero_of_forall_ne _ fun _ _ hv => hlen (hv ▸ List.length_ofFn)

/-- The full successful box law is the exact uniform box law scaled by the probability that
all coordinate samplers succeed. It includes zero dimension and zero attempts. -/
theorem eval_sampleIntegerBox_some (radius dimension attempts : ℕ) (out : List ℤ) :
    ProbComp.eval (sampleIntegerBox radius dimension attempts) (some out) =
      (intervalSuccess (2 * radius + 1) attempts : ℝ≥0∞) ^ dimension *
        integerBoxLaw radius dimension out := by
  let μ := ProbComp.eval ((fun value =>
    value.elim none (fun (i : ℕ) => some ((i : ℤ) - radius))) <$>
      sampleUniformInterval (2 * radius + 1) attempts)
  let ν := (PMF.uniformOfFintype (Fin (2 * radius + 1))).map
    (fun i => (i.val : ℤ) - radius)
  have hdensity (z : ℤ) : μ (some z) =
      (intervalSuccess (2 * radius + 1) attempts : ℝ≥0∞) * ν z := by
    dsimp only [μ, ν]
    rw [ProbComp.eval_map]
    simpa only [PMF.map_comp, Function.comp_def] using
      optional_map_density (ProbComp.eval (sampleUniformInterval (2 * radius + 1) attempts))
        ((PMF.uniformOfFintype (Fin (2 * radius + 1))).map Fin.val)
        (intervalSuccess (2 * radius + 1) attempts)
        (fun value => eval_sampleUniformInterval_some_eq (2 * radius + 1) attempts value)
        (fun i => (i : ℤ) - radius) z
  rw [sampleIntegerBox, ProbComp.eval_map, ProbComp.eval_replicate_iid, PMF.map_comp]
  change ((PMF.iid μ dimension).map (fun v => collectBox (List.ofFn v))) (some out) = _
  by_cases hlen : out.length = dimension
  · subst dimension
    have h := gather_iid_apply μ out.get
    have href := iid_list_apply ν out.get
    simp only [List.ofFn_get] at h href
    rw [h, integerBoxLaw, href]
    simp [hdensity, Finset.prod_mul_distrib]
  · rw [gather_off_length μ dimension out hlen]
    change 0 = _ * ((PMF.iid ν dimension).map List.ofFn) out
    rw [iid_off_length ν dimension out hlen, mul_zero]

/-- Real-valued joint success masses, using only the displayed retry-error parameters. -/
theorem eval_sampleIntegerBox_some_toReal (radius dimension attempts : ℕ) (out : List ℤ) :
    (ProbComp.eval (sampleIntegerBox radius dimension attempts) (some out)).toReal =
      (1 - (intervalFailure (2 * radius + 1) : ℝ) ^ attempts) ^ dimension *
        (integerBoxLaw radius dimension out).toReal := by
  rw [eval_sampleIntegerBox_some, ← intervalSuccess_coe]
  ennreal_to_real

/-- The exact total box exhaustion probability. Failure is present in the joint law, rather
than discarded by conditioning. -/
theorem eval_sampleIntegerBox_none (radius dimension attempts : ℕ) :
    (ProbComp.eval (sampleIntegerBox radius dimension attempts) none).toReal =
      1 - (1 - (intervalFailure (2 * radius + 1) : ℝ) ^ attempts) ^ dimension := by
  have h := (ProbComp.eval (sampleIntegerBox radius dimension attempts)).tsum_coe
  rw [tsum_option_eq] at h
  simp_rw [eval_sampleIntegerBox_some] at h
  rw [ENNReal.tsum_mul_left, (integerBoxLaw radius dimension).tsum_coe, mul_one] at h
  ennreal_to_real at h
  rw [intervalSuccess_coe] at h
  linarith

/-- The unconditional failure error is at most the dimension times the per-coordinate dyadic
retry error. In particular, dimension zero has zero error even when attempts is zero. -/
theorem eval_sampleIntegerBox_none_le (radius dimension attempts : ℕ) :
    (ProbComp.eval (sampleIntegerBox radius dimension attempts) none).toReal ≤
      dimension * (1 / 2 : ℝ) ^ attempts := by
  rw [eval_sampleIntegerBox_none]
  have hp1 : (intervalFailure (2 * radius + 1) : ℝ) ^ attempts ≤ 1 :=
    pow_le_one₀ (NNReal.coe_nonneg _) (mod_cast intervalFailure_le_one (2 * radius + 1))
  have hbern : 1 + dimension * (-(intervalFailure (2 * radius + 1) : ℝ) ^ attempts) ≤
      (1 + -(intervalFailure (2 * radius + 1) : ℝ) ^ attempts) ^ dimension :=
    one_add_mul_le_pow (by linarith) dimension
  calc
    _ ≤ dimension * (intervalFailure (2 * radius + 1) : ℝ) ^ attempts := by
      rw [← sub_eq_add_neg] at hbern; linarith
    _ ≤ _ := by
      gcongr
      exact_mod_cast intervalFailure_le_half (Nat.succ_pos _)

/-- Given success, the box has exactly its uniform product law. A positive attempt budget makes
that event observable; the empty box already has its separate exact no-draw law. -/
theorem sampleIntegerBox_conditional (radius dimension attempts : ℕ) (hattempts : 0 < attempts)
    (out : List ℤ) :
    (ProbComp.eval (sampleIntegerBox radius dimension attempts) (some out)).toReal /
      (((ProbComp.eval (sampleIntegerBox radius dimension attempts)).map Option.isSome)
        true).toReal = (integerBoxLaw radius dimension out).toReal := by
  have hp : (intervalFailure (2 * radius + 1) : ℝ) ≤ 1 / 2 :=
    mod_cast intervalFailure_le_half (Nat.succ_pos _)
  have hpow := pow_lt_one₀ (NNReal.coe_nonneg _) (by linarith : _ < (1 : ℝ)) hattempts.ne'
  have hpositive : 0 < (intervalSuccess (2 * radius + 1) attempts : ℝ) := by
    rw [intervalSuccess_coe]
    linarith
  rw [option_success_toReal, eval_sampleIntegerBox_none, eval_sampleIntegerBox_some_toReal,
    ← intervalSuccess_coe, sub_sub_cancel]
  exact mul_div_cancel_left₀ _ (pow_pos hpositive _).ne'

private theorem optional_test {α : Type} (μ : PMF (Option α)) (ν : PMF α)
    (mass : ℝ≥0∞) (h : ∀ a, μ (some a) = mass * ν a) (test : Option α → Bool) :
    (μ.map test) true = (if test none then μ none else 0) +
      mass * (ν.map (fun a => test (some a))) true := by
  simpa [PMF.map, PMF.pure_apply] using
    Probability.PMF.bind_option_apply_of_some μ ν mass h (fun a => PMF.pure (test a)) true

private theorem optional_test_error {α : Type} (μ : PMF (Option α)) (ν : PMF α)
    (mass : ℝ≥0∞) (hmass_top : mass ≠ ⊤) (h : ∀ a, μ (some a) = mass * ν a)
    (test : Option α → Bool) :
    |((μ.map test) true).toReal - ((ν.map (fun a => test (some a))) true).toReal| ≤
      (μ none).toReal := by
  have hd := optional_test μ ν mass h test
  have htotal := μ.tsum_coe
  rw [tsum_option_eq] at htotal
  simp_rw [h] at htotal
  rw [ENNReal.tsum_mul_left, ν.tsum_coe, mul_one] at htotal
  have hmass : mass.toReal = 1 - (μ none).toReal := by
    ennreal_to_real at htotal
    linarith
  have : (if test none = true then μ none else 0) ≠ ⊤ := by split_ifs <;> simp [μ.apply_ne_top]
  ennreal_to_real at hd
  rw [hmass] at hd
  have hu0 : 0 ≤ ((ν.map (fun out => test (some out))) true).toReal := ENNReal.toReal_nonneg
  have hu1 : ((ν.map (fun out => test (some out))) true).toReal ≤ 1 :=
    PMF.toReal_apply_le_one _ true
  have hf0 : 0 ≤ (μ none).toReal := ENNReal.toReal_nonneg
  have hpu0 := mul_nonneg hf0 hu0
  have hpu1 := mul_le_of_le_one_right hf0 hu1
  rw [abs_le]
  cases htest : test none <;>
    simp only [htest, Bool.false_eq_true, ↓reduceIte, zero_add, sub_mul, one_mul] at hd <;>
    constructor <;> linarith

/-- Any Boolean test changes acceptance probability by at most the explicit failure mass when
compared with an exact uniform box. This is an unconditional statistical-error statement. -/
theorem sampleIntegerBox_test_error (radius dimension attempts : ℕ)
    (test : Option (List ℤ) → Bool) :
    |(((ProbComp.eval (sampleIntegerBox radius dimension attempts)).map test) true).toReal -
      (((integerBoxLaw radius dimension).map (fun out => test (some out))) true).toReal| ≤
        (ProbComp.eval (sampleIntegerBox radius dimension attempts) none).toReal :=
  optional_test_error _ _ _ (ENNReal.pow_ne_top ENNReal.coe_ne_top)
    (eval_sampleIntegerBox_some radius dimension attempts) test

/-- For a positive interval, every Boolean test has unconditional error at most the dyadic
retry-failure bound against exact uniformity. This applies to binary cryptographic bounds too;
it neither discards failure nor asserts an exact non-dyadic fair-bit sampler. -/
theorem sampleUniformInterval_test_error_le (bound attempts : ℕ) [NeZero bound]
    (test : Option ℕ → Bool) :
    |(((ProbComp.eval (sampleUniformInterval bound attempts)).map test) true).toReal -
      ((((PMF.uniformOfFintype (Fin bound)).map Fin.val).map
        (fun value => test (some value))) true).toReal| ≤ (1 / 2 : ℝ) ^ attempts := by
  calc
    _ ≤ (ProbComp.eval (sampleUniformInterval bound attempts) none).toReal :=
      optional_test_error _ _ _ ENNReal.coe_ne_top
        (fun value => eval_sampleUniformInterval_some_eq bound attempts value) test
    _ ≤ _ := by
      rw [eval_sampleUniformInterval_none, ENNReal.toReal_pow, ENNReal.coe_toReal]
      gcongr
      exact_mod_cast intervalFailure_le_half (Nat.pos_of_ne_zero (NeZero.ne bound))

/-- Explicit statistical error of the bounded box sampler for every Boolean test. -/
theorem sampleIntegerBox_test_error_le (radius dimension attempts : ℕ)
    (test : Option (List ℤ) → Bool) :
    |(((ProbComp.eval (sampleIntegerBox radius dimension attempts)).map test) true).toReal -
      (((integerBoxLaw radius dimension).map (fun out => test (some out))) true).toReal| ≤
        dimension * (1 / 2 : ℝ) ^ attempts :=
  (sampleIntegerBox_test_error radius dimension attempts test).trans
    (eval_sampleIntegerBox_none_le radius dimension attempts)

/-- The zero bound is an exact, total failure case. -/
@[simp] theorem intervalFailure_zero : intervalFailure 0 = 1 := by
  norm_num [intervalFailure, dyadicSize]

/-- No attempt can produce a valid index for an empty interval. -/
@[simp] theorem eval_sampleUniformInterval_zero_bound (attempts : ℕ) :
    ProbComp.eval (sampleUniformInterval 0 attempts) = PMF.pure none := by
  ext value
  cases value <;> simp [eval_sampleUniformInterval_none, eval_sampleUniformInterval_some]

/-- Every supported reference output has the requested dimension and integer radius. -/
theorem integerBoxLaw_support {radius dimension : ℕ} {out : List ℤ}
    (h : out ∈ (integerBoxLaw radius dimension).support) :
    out.length = dimension ∧ ∀ z ∈ out, -(radius : ℤ) ≤ z ∧ z ≤ radius := by
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  refine ⟨List.length_ofFn, fun z hz => ?_⟩
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
  obtain ⟨value, _, hvalue⟩ := (PMF.mem_support_map_iff _ _ _).mp
    ((PMF.mem_support_iid_iff _ _).mp hv i)
  have hlt := value.isLt
  exact ⟨by omega, by omega⟩

/-- Every successful bounded sample lies in the intended integer box with the exact dimension. -/
theorem sampleIntegerBox_support {radius dimension attempts : ℕ} {out : List ℤ}
    (h : some out ∈ (ProbComp.eval (sampleIntegerBox radius dimension attempts)).support) :
    out.length = dimension ∧ ∀ z ∈ out, -(radius : ℤ) ≤ z ∧ z ≤ radius := by
  rw [PMF.mem_support_iff, eval_sampleIntegerBox_some, mul_ne_zero_iff] at h
  exact integerBoxLaw_support h.2

/-- Each indexed point of the reference integer box has the same product mass. -/
theorem integerBoxLaw_apply_index (radius dimension : ℕ)
    (v : Fin dimension → Fin (2 * radius + 1)) :
    integerBoxLaw radius dimension (List.ofFn (fun i => (v i : ℤ) - radius)) =
      ((2 * radius + 1 : ℕ) : ℝ≥0∞)⁻¹ ^ dimension := by
  rw [integerBoxLaw, iid_list_apply]
  have hcoord (i : Fin dimension) :
      ((PMF.uniformOfFintype (Fin (2 * radius + 1))).map
        (fun j => (j.val : ℤ) - radius)) ((v i : ℤ) - radius) =
          ((2 * radius + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [PMF.map_apply_eq_of_unique _ rfl fun _ _ h => Fin.val_inj.mp (by omega)]
    simp
  simp [hcoord]

end Cslib.ProbComp
