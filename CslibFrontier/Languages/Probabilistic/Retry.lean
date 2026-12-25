/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.QueryCount.Expected
public import CslibFrontier.Languages.Probabilistic.Vector
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
import CslibFrontier.Foundations.Analysis.ENNRealGeomSum
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.BindFailure
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Option
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Tactic.SumRing
import CslibFrontier.Tactic.SuppCases

/-!
# Bounded retries and independent coordinates

`OracleComp.retry good program fuel` runs `program` at most `fuel` times and returns the first
result satisfying `good`, or `none` when every run fails. It is the bounded form of a Las Vegas
loop: an oracle program is a finite tree of calls, so "repeat until success" is represented by its
truncation after `fuel` runs, and the truncation is visible as the `none` outcome. Checking `good`
is local computation and makes no call.

When one run fails with probability `q` (under answer distributions `h`, as in
`OracleComp.evalWith`):

* the loop fails with probability exactly `q ^ fuel` (`OracleComp.evalWith_retry_none`);
* it returns a good result `a` with probability `P(a) (1 + q + ⋯ + q ^ (fuel - 1))`, where `P(a)`
  is the probability that one run returns `a` (`OracleComp.evalWith_retry_some`);
* its expected cost is `c (1 + q + ⋯ + q ^ (fuel - 1))` for a run of expected cost `c`
  (`OracleComp.expectedCost_retry`), so at most `2 c` for every fuel when `q ≤ 1 / 2`
  (`OracleComp.expectedCost_retry_le_two_mul`): the expected number of runs is at most `2`.

`OracleComp.pi` runs a family of programs one after the other and collects their results. Over an
arbitrary interface its expected cost is the sum of the expected costs
(`OracleComp.expectedCost_pi`), and the probability that some coordinate is bad is at most the sum
of the probabilities (`OracleComp.toOuterMeasure_evalWith_pi_exists_le`, a union bound). These
complement the support and law statements of `CslibFrontier.Languages.Probabilistic.Vector`.

`OracleComp.retrySome` specializes `OracleComp.retry` to `ProbComp (Option α)` attempts, returning
the first `some a` (collapsed via `Option.join`) or `none` if all `fuel` attempts fail. It is the
`ProbComp` counterpart of `BlockRejectionSpec.runTrials` in
`CslibFrontier.Probability.DDGTree.Rejection`: while `BlockRejectionSpec` operates on fair-bit
`width`-block decoders, `retrySome` operates on arbitrary `ProbComp (Option α)` programs, proving
exact failure decay `q ^ fuel` (`eval_retrySome_none`), zero conditional bias against
`conditionedSome` (`filter_eval_retrySome_isSome`), and statistical distance bounds against
`totalConditionedSome` and differing retry caps (`closeTo_retrySome_conditioned`,
`closeTo_retrySome_totalConditionedSome`, `closeTo_retrySome_retrySome`).

## Main definitions

* `Cslib.OracleComp.retry`: at most `fuel` runs, returning the first good result.
* `Cslib.OracleComp.retrySome`, `Cslib.OracleComp.conditionedSome`,
  `Cslib.OracleComp.totalConditionedSome`: `Option`-returning bounded retries and conditioned
  1-shot distributions.

## Main results

* `Cslib.OracleComp.mem_supportWith_retry`: a returned result is good and a result of one run.
* `Cslib.OracleComp.evalWith_retry_none`: the loop fails with probability `q ^ fuel`.
* `Cslib.OracleComp.toOuterMeasure_evalWith_retry_le`: a union bound: if one run returns a good
  result in `bad` with probability at most `ε`, the loop returns one with probability at most
  `fuel ε`.
* `Cslib.OracleComp.evalWith_retry_some`: the loop returns a good result `a` with probability
  `P(a) (1 + q + ⋯ + q ^ (fuel - 1))`, where `P(a)` is the probability that one run returns `a`.
* `Cslib.OracleComp.mem_support_eval_retrySome`, `Cslib.OracleComp.eval_retrySome_none`,
  `Cslib.OracleComp.eval_retrySome_some`, `Cslib.OracleComp.eval_retrySome_some_eq_conditioned`,
  `Cslib.OracleComp.filter_eval_retrySome_isSome`, `Cslib.OracleComp.closeTo_retrySome_conditioned`,
  `Cslib.OracleComp.closeTo_retrySome_totalConditionedSome`,
  `Cslib.OracleComp.totalConditionedSome_map_some`,
  `Cslib.OracleComp.closeTo_retrySome_retrySome`: `Option`-attempt failure decay, zero conditional
  bias, and statistical closeness bounds for `retrySome`.
* `Cslib.OracleComp.expectedCost_retry`, `Cslib.OracleComp.expectedCost_retry_le_two_mul`: the
  expected cost of the loop is a geometric sum, at most twice a run when `q ≤ 1 / 2`.
* `Cslib.OracleComp.evalWith_map_option_none`, `Cslib.OracleComp.evalWith_bind_elim_none_le`,
  `Cslib.OracleComp.expectedCost_bind_elim_le`: `none`-probability and expected-cost laws for
  sequenced `Option`-valued partial programs.
* `Cslib.OracleComp.expectedCost_pi`, `Cslib.OracleComp.toOuterMeasure_evalWith_pi_exists_le`:
  expected cost and union bound for `OracleComp.pi`.
-/

public section

open scoped ENNReal
open Cslib.ForMathlib.ENNReal (one_sub_mul_geom_sum)

namespace Cslib.OracleComp

universe u v w

variable {ι : Type u} {spec : OracleSpec.{u, v} ι} {α : Type v}

/-- Run `program` at most `fuel` times and return the first result satisfying `good`, or `none`
when all `fuel` runs fail. Checking `good` makes no call. -/
@[expose] def retry (good : α → Prop) [DecidablePred good] (program : OracleComp spec α) :
    ℕ → OracleComp spec (Option α)
  | 0 => pure none
  | fuel + 1 => do
    let a ← program
    if good a then pure (some a) else retry good program fuel

section Retry

variable (good : α → Prop) [DecidablePred good] (program : OracleComp spec α)

@[simp] theorem retry_zero : retry good program 0 = pure none := rfl

theorem retry_succ (fuel : ℕ) :
    retry good program (fuel + 1) =
      program >>= fun a => if good a then pure (some a) else retry good program fuel := rfl

variable {good program} in
/-- A result returned by the loop satisfies `good` and is a possible result of one run. -/
theorem mem_supportWith_retry {possible : (q : ι) → Set (spec q)} {fuel : ℕ} {a : α}
    (ha : some a ∈ supportWith possible (retry good program fuel)) :
    good a ∧ a ∈ supportWith possible program := by
  induction fuel with
  | zero => simp at ha
  | succ fuel ih =>
    supp_cases ha [retry_succ] with ⟨b, hb, ⟨hgood, hEq⟩ | ⟨_, hrest⟩⟩
    · exact Option.some.inj hEq ▸ ⟨hgood, hb⟩
    · exact ih hrest

variable (h : (q : ι) → PMF (spec q))

/-- The loop fails exactly when all its runs fail, with probability `q ^ fuel`, where `q` is the
probability that one run fails. -/
theorem evalWith_retry_none (fuel : ℕ) :
    evalWith h (retry good program fuel) none =
      (evalWith h program).toOuterMeasure {a | ¬ good a} ^ fuel := by
  induction fuel with
  | zero => simp
  | succ fuel ih =>
    rw [retry_succ, evalWith_bind, PMF.bind_apply, pow_succ', ← ih, PMF.toOuterMeasure_apply,
      ← ENNReal.tsum_mul_right]
    exact tsum_congr fun a => by by_cases hgood : good a <;> simp [hgood]

/-- A run failing with probability at most `q` makes the loop fail with probability at most
`q ^ fuel`. -/
theorem evalWith_retry_none_le {q : ℝ≥0∞}
    (hfail : (evalWith h program).toOuterMeasure {a | ¬ good a} ≤ q) (fuel : ℕ) :
    evalWith h (retry good program fuel) none ≤ q ^ fuel := by
  rw [evalWith_retry_none]
  gcongr

/-- **Union bound for retries.** If one run returns a good result in `bad` with probability at
most `ε`, then the loop returns a result in `bad` with probability at most `fuel ε`. -/
theorem toOuterMeasure_evalWith_retry_le (bad : Set α) {ε : ℝ≥0∞}
    (hbad : (evalWith h program).toOuterMeasure {a | good a ∧ a ∈ bad} ≤ ε) (fuel : ℕ) :
    (evalWith h (retry good program fuel)).toOuterMeasure (some '' bad) ≤ fuel * ε := by
  induction fuel with
  | zero => simp [PMF.toOuterMeasure_pure_apply]
  | succ fuel ih =>
    rw [retry_succ, evalWith_bind]
    refine (Probability.PMF.toOuterMeasure_bind_le_add _ _ {a | good a ∧ a ∈ bad} _ _
      fun a _ ha => by
      by_cases hgood : good a
      · simp [hgood, show a ∉ bad from fun hmem => ha ⟨hgood, hmem⟩, PMF.toOuterMeasure_pure_apply]
      · simpa [hgood] using ih).trans ?_
    exact (add_le_add hbad le_rfl).trans_eq (by push_cast; ring)

/-- The loop returns `a` with probability `P(a) (1 + q + ⋯ + q ^ (fuel - 1))` when `a` is good,
and never otherwise, where `P(a)` is the probability that one run returns `a` and `q` is the
probability that one run fails. -/
theorem evalWith_retry_some (fuel : ℕ) (a : α) :
    evalWith h (retry good program fuel) (some a) =
      (if good a then evalWith h program a else 0) *
        ∑ i ∈ Finset.range fuel, (evalWith h program).toOuterMeasure {a | ¬ good a} ^ i := by
  classical
  induction fuel with
  | zero => simp
  | succ fuel ih =>
    rw [retry_succ, evalWith_bind, PMF.bind_apply]
    refine (tsum_congr fun b => show _ =
        (if b = a then (if good a then evalWith h program a else 0) else 0) +
          {x | ¬ good x}.indicator (evalWith h program) b *
            evalWith h (retry good program fuel) (some a) by
      rcases eq_or_ne b a with rfl | hba
      · by_cases hb : good b <;> simp [hb]
      · by_cases hb : good b <;> simp [hb, hba, hba.symm]).trans ?_
    rw [tsum_add, tsum_ite_eq, ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply, ih]
    sum_ring [Finset.sum_range_succ', pow_succ']

variable (cost : ι → ℝ≥0∞)

/-- One more allowed run costs a run, plus the remaining loop when the run fails. -/
theorem expectedCost_retry_succ (fuel : ℕ) :
    expectedCost h cost (retry good program (fuel + 1)) =
      expectedCost h cost program +
        (evalWith h program).toOuterMeasure {a | ¬ good a} *
          expectedCost h cost (retry good program fuel) := by
  rw [retry_succ, expectedCost_bind, PMF.toOuterMeasure_apply, ← ENNReal.tsum_mul_right]
  exact congrArg _ (tsum_congr fun a => by by_cases hgood : good a <;> simp [hgood])

/-- The expected cost of the loop is a geometric sum: a run of expected cost `c` failing with
probability `q` gives `c (1 + q + ⋯ + q ^ (fuel - 1))`. -/
theorem expectedCost_retry (fuel : ℕ) :
    expectedCost h cost (retry good program fuel) =
      expectedCost h cost program *
        ∑ i ∈ Finset.range fuel, (evalWith h program).toOuterMeasure {a | ¬ good a} ^ i := by
  induction fuel with
  | zero => simp
  | succ fuel ih =>
    sum_ring [expectedCost_retry_succ, ih, Finset.sum_range_succ', pow_succ']

/-- **Expected cost of a retry loop.** If one run fails with probability at most `1 / 2`, the loop
costs at most twice a run in expectation, whatever the fuel. -/
theorem expectedCost_retry_le_two_mul
    (hfail : (evalWith h program).toOuterMeasure {a | ¬ good a} ≤ 2⁻¹) (fuel : ℕ) :
    expectedCost h cost (retry good program fuel) ≤ 2 * expectedCost h cost program := by
  rw [expectedCost_retry, mul_comm 2]
  gcongr
  calc ∑ i ∈ Finset.range fuel, (evalWith h program).toOuterMeasure {a | ¬ good a} ^ i
      ≤ ∑ i ∈ Finset.range fuel, (2⁻¹ : ℝ≥0∞) ^ i := by gcongr
    _ ≤ ∑' i, (2⁻¹ : ℝ≥0∞) ^ i := sum_le_tsum _
    _ = 2 := by rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]

end Retry

section Partial

variable (h : (q : ι) → PMF (spec q))

/-- Post-composing a partial program with `Option.map f` preserves its `none` probability. -/
theorem evalWith_map_option_none {α β : Type w} (f : α → β)
    (program : OracleComp spec (Option α)) :
    evalWith h (Option.map f <$> program) none = evalWith h program none := by
  rw [evalWith_map, Probability.PMF.map_optionMap_apply_none]

/-- **Union bound for sequenced partial programs.** A partial program followed, on success, by a
partial continuation fails with probability at most the failure probability of the first program
plus a bound on the failure probability of every continuation reachable with positive
probability. -/
theorem evalWith_bind_elim_none_le {α β : Type w} (program : OracleComp spec (Option α))
    (next : α → OracleComp spec (Option β)) {c : ℝ≥0∞}
    (hnext : ∀ a, some a ∈ (evalWith h program).support → evalWith h (next a) none ≤ c) :
    evalWith h (program >>= fun o => o.elim (pure none) next) none ≤
      evalWith h program none + c := by
  simpa only [evalWith_bind, show ({o : Option α | o.isSome}ᶜ : Set (Option α)) = {none} from
      Set.ext fun | none | some _ => by simp, PMF.toOuterMeasure_apply_singleton] using
    Probability.PMF.toOuterMeasure_bind_failure_le (evalWith h program)
      (fun o => evalWith h (o.elim (pure none) next)) {o | o.isSome} {none} c fun
      | none, _, ho => absurd ho (by simp)
      | some a, hsup, _ => by
          simpa only [Option.elim_some, PMF.toOuterMeasure_apply_singleton] using hnext a hsup

/-- The expected cost of a partial program followed, on success, by a continuation is at most the
expected cost of the first program plus a bound on the expected cost of every continuation. -/
theorem expectedCost_bind_elim_le {β : Type v} (cost : ι → ℝ≥0∞)
    (program : OracleComp spec (Option α)) (next : α → OracleComp spec (Option β)) {c : ℝ≥0∞}
    (hnext : ∀ a, expectedCost h cost (next a) ≤ c) :
    expectedCost h cost (program >>= fun o => o.elim (pure none) next) ≤
      expectedCost h cost program + c := by
  rw [expectedCost_bind]
  refine add_le_add le_rfl
    (Cslib.Probability.PMF.tsum_mul_le_of_forall_le (evalWith h program) fun o => ?_)
  cases o with
  | none => simp
  | some a => exact hnext a

end Partial

section Pi

variable {m : ℕ} {β : Fin m → Type v}

variable (h : (q : ι) → PMF (spec q))

/-- The expected cost of running a family of programs is the sum of their expected costs. -/
theorem expectedCost_pi (cost : ι → ℝ≥0∞) (programs : (i : Fin m) → OracleComp spec (β i)) :
    expectedCost h cost (pi programs) = ∑ i, expectedCost h cost (programs i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pi_succ, expectedCost_bind, Fin.sum_univ_succ]
    congr 1
    simp only [expectedCost_map, ih, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Union bound** for a family of programs: the probability that some coordinate is bad is at
most the sum over the coordinates of the probability that it is bad. -/
theorem toOuterMeasure_evalWith_pi_exists_le (programs : (i : Fin m) → OracleComp spec (β i))
    (bad : (i : Fin m) → β i → Prop) :
    (evalWith h (pi programs)).toOuterMeasure {r | ∃ i, bad i (r i)} ≤
      ∑ i, (evalWith h (programs i)).toOuterMeasure {a | bad i a} := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pi_succ, evalWith_bind, Fin.sum_univ_succ]
    refine Probability.PMF.toOuterMeasure_bind_le_add _ _ {a | bad 0 a} _ _ fun a _ ha => ?_
    rw [evalWith_map, PMF.toOuterMeasure_map_apply]
    refine (MeasureTheory.OuterMeasure.mono _ ?_).trans (ih _ _)
    exact fun _ ⟨i, hi⟩ => Fin.cases (fun h => (ha h).elim) (fun j h => ⟨j, h⟩) i hi

end Pi

section RetrySome

open Cslib.Probability

variable {α : Type}

/-- Run up to `fuel` independent attempts of `attempt : ProbComp (Option α)` via
`OracleComp.retry (fun o => o.isSome = true)`, returning the first `some a` (collapsed via
`Option.join`) or `none` if all attempts return `none`. -/
@[expose] noncomputable def retrySome (attempt : ProbComp (Option α)) (fuel : ℕ) :
    ProbComp (Option α) :=
  Option.join <$> OracleComp.retry (fun o : Option α => o.isSome = true) attempt fuel

/-- Condition a single attempt `attempt : ProbComp (Option α)` on succeeding (`o.isSome = true`),
yielding a zero-failure `PMF (Option α)` supported on `some a`. -/
@[expose] noncomputable def conditionedSome (attempt : ProbComp (Option α))
    (hgood : ∃ o ∈ ({o : Option α | o.isSome = true} : Set (Option α)),
      o ∈ (ProbComp.eval attempt).support) : PMF (Option α) :=
  (ProbComp.eval attempt).filter {o : Option α | o.isSome = true} hgood

/-- Totalized conditioned single-attempt distribution returning `conditionedSome attempt h` when
some successful outcome is supported and `PMF.pure none` otherwise. -/
@[expose] noncomputable def totalConditionedSome (attempt : ProbComp (Option α)) :
    PMF (Option α) :=
  letI := Classical.propDecidable
  if h : ∃ o ∈ ({o : Option α | o.isSome = true} : Set (Option α)),
      o ∈ (ProbComp.eval attempt).support then
    conditionedSome attempt h
  else PMF.pure none

/-- `totalConditionedSome` equals `conditionedSome` whenever a successful outcome is supported. -/
theorem totalConditionedSome_of_exists (attempt : ProbComp (Option α))
    (hgood : ∃ o ∈ ({o : Option α | o.isSome = true} : Set (Option α)),
      o ∈ (ProbComp.eval attempt).support) :
    totalConditionedSome attempt = conditionedSome attempt hgood :=
  dite_eq_left hgood

/-- `totalConditionedSome` falls back to `PMF.pure none` when every attempt fails (`none`). -/
theorem totalConditionedSome_of_not_exists (attempt : ProbComp (Option α))
    (hnot : ¬ ∃ o ∈ ({o : Option α | o.isSome = true} : Set (Option α)),
      o ∈ (ProbComp.eval attempt).support) :
    totalConditionedSome attempt = PMF.pure none :=
  dite_eq_right hnot

/-- Conditioning an abort-free `some`-wrapped computation on `isSome` leaves its law
unchanged. -/
theorem totalConditionedSome_map_some (prog : ProbComp α) :
    totalConditionedSome (some <$> prog) = (ProbComp.eval prog).map some := by
  obtain ⟨b, hb⟩ := (ProbComp.eval prog).support_nonempty
  have hgood : ∃ o ∈ ({o : Option α | o.isSome = true} : Set (Option α)),
      o ∈ (ProbComp.eval (some <$> prog)).support :=
    ⟨some b, rfl, by
      rw [ProbComp.eval_map, PMF.mem_support_map_iff]
      exact ⟨b, hb, rfl⟩⟩
  rw [totalConditionedSome_of_exists _ hgood, conditionedSome]
  have hmass : (ProbComp.eval (some <$> prog)).toOuterMeasure {o | o.isSome = true} = 1 := by
    rw [ProbComp.eval_map, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
    simp [Set.preimage]
  ext o
  rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, hmass, inv_one, mul_one, ProbComp.eval_map]
  cases o with
  | none =>
    rw [Set.indicator_of_notMem (by simp), PMF.map_apply]
    exact (tsum_eq_zero_iff.mpr fun _ => by simp).symm
  | some v => exact Set.indicator_of_mem rfl _

private theorem setOf_not_isSome_eq :
    {o : Option α | ¬ o.isSome = true} = ({none} : Set (Option α)) := by
  ext (_ | _) <;> simp

private theorem setOf_isSome_compl_eq :
    ({o : Option α | o.isSome = true}ᶜ : Set (Option α)) = {none} := by
  ext (_ | _) <;> simp

/-- Every outcome in the support of `retrySome attempt fuel` is either `none` or a supported
`some a` of `attempt`. -/
theorem mem_support_eval_retrySome {attempt : ProbComp (Option α)} {fuel : ℕ} {a : α}
    (ha : some a ∈ (ProbComp.eval (retrySome attempt fuel)).support) :
    some a ∈ (ProbComp.eval attempt).support := by
  supp_cases ha [retrySome] with ⟨opt, hopt, hjoin⟩
  rcases opt with _ | _ | b <;> cases hjoin
  rw [ProbComp.support_eval] at hopt ⊢
  exact (mem_supportWith_retry hopt).2

private theorem eval_retry_some_none (attempt : ProbComp (Option α)) (fuel : ℕ) :
    ProbComp.eval (retry (fun o : Option α => o.isSome = true) attempt fuel)
      (some none) = 0 := by
  rw [ProbComp.eval_eq_evalWith, evalWith_retry_some]
  simp

private theorem eval_retry_none_eq (attempt : ProbComp (Option α)) (fuel : ℕ) :
    ProbComp.eval (retry (fun o : Option α => o.isSome = true) attempt fuel) none =
      (ProbComp.eval attempt none) ^ fuel := by
  rw [ProbComp.eval_eq_evalWith, evalWith_retry_none, ← ProbComp.eval_eq_evalWith,
    setOf_not_isSome_eq, PMF.toOuterMeasure_apply_singleton]

/-- Exact all-attempts-fail probability of `retrySome attempt fuel`:
`(Pr[attempt = none]) ^ fuel`. -/
theorem eval_retrySome_none (attempt : ProbComp (Option α)) (fuel : ℕ) :
    ProbComp.eval (retrySome attempt fuel) none = (ProbComp.eval attempt none) ^ fuel := by
  rw [retrySome, ProbComp.eval_map,
    Probability.PMF.map_apply_eq_of_unique _ (f := Option.join) (a₀ := none) (b := none) rfl
      fun o ho h => by rcases o with _ | _ | b <;> simp_all [PMF.mem_support_iff,
        eval_retry_some_none]]
  exact eval_retry_none_eq attempt fuel

/-- Exact probability of returning `some a` under `retrySome attempt fuel`:
`Pr[attempt = some a] * ∑ i < fuel, (Pr[attempt = none]) ^ i`. -/
theorem eval_retrySome_some (attempt : ProbComp (Option α)) (fuel : ℕ) (a : α) :
    ProbComp.eval (retrySome attempt fuel) (some a) =
      ProbComp.eval attempt (some a) *
        ∑ i ∈ Finset.range fuel, (ProbComp.eval attempt none) ^ i := by
  rw [retrySome, ProbComp.eval_map,
    Probability.PMF.map_apply_eq_of_unique _ (f := Option.join) (a₀ := some (some a)) (b := some a)
      rfl fun o _ h => by rcases o with _ | _ | b <;> simp_all,
    ProbComp.eval_eq_evalWith, evalWith_retry_some]
  simp only [Option.isSome_some, ↓reduceIte, ← ProbComp.eval_eq_evalWith, setOf_not_isSome_eq,
    PMF.toOuterMeasure_apply_singleton]

private lemma toOuterMeasure_isSome_eq_one_sub (attempt : ProbComp (Option α)) :
    (ProbComp.eval attempt).toOuterMeasure {o : Option α | o.isSome = true} =
      1 - ProbComp.eval attempt none := by
  rw [← PMF.toOuterMeasure_apply_singleton, ← setOf_isSome_compl_eq,
    ← Probability.PMF.toOuterMeasure_compl, compl_compl]

private lemma toOuterMeasure_isSome_ne_zero (attempt : ProbComp (Option α))
    (hgood : ∃ o ∈ ({o : Option α | o.isSome = true} : Set (Option α)),
      o ∈ (ProbComp.eval attempt).support) :
    (ProbComp.eval attempt).toOuterMeasure {o : Option α | o.isSome = true} ≠ 0 := by
  obtain ⟨o, ho_good, ho_supp⟩ := hgood
  rw [Ne, PMF.toOuterMeasure_apply_eq_zero_iff, Set.not_disjoint_iff]
  exact ⟨o, ho_supp, ho_good⟩

/-- Exact zero-bias factorization: for every `a : α`,
`(ProbComp.eval (retrySome attempt fuel)) (some a)` equals
`(1 - Pr[attempt = none] ^ fuel) * conditionedSome attempt hgood (some a)`. -/
theorem eval_retrySome_some_eq_conditioned (attempt : ProbComp (Option α))
    (hgood : ∃ o ∈ ({o : Option α | o.isSome = true} : Set (Option α)),
      o ∈ (ProbComp.eval attempt).support)
    (fuel : ℕ) (a : α) :
    ProbComp.eval (retrySome attempt fuel) (some a) =
      (1 - (ProbComp.eval attempt none) ^ fuel) * conditionedSome attempt hgood (some a) := by
  have hne0 : 1 - ProbComp.eval attempt none ≠ 0 :=
    toOuterMeasure_isSome_eq_one_sub attempt ▸ toOuterMeasure_isSome_ne_zero attempt hgood
  have hne_top : 1 - ProbComp.eval attempt none ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self
  rw [eval_retrySome_some, conditionedSome, PMF.filter_apply, ← PMF.toOuterMeasure_apply,
    Set.indicator_of_mem (show (some a : Option α) ∈ {o : Option α | o.isSome = true} from rfl),
    toOuterMeasure_isSome_eq_one_sub,
    ← one_sub_mul_geom_sum (PMF.coe_le_one _ _) fuel, mul_comm (1 - _),
    mul_assoc, mul_left_comm (1 - _), ENNReal.mul_inv_cancel hne0 hne_top, mul_one, mul_comm]

/-- Zero conditional bias: whenever `retrySome attempt fuel` has positive acceptance probability,
conditioning it on `o.isSome = true` produces the exact same distribution as
`conditionedSome attempt hgood`. -/
theorem filter_eval_retrySome_isSome (attempt : ProbComp (Option α))
    (hgood : ∃ o ∈ ({o : Option α | o.isSome = true} : Set (Option α)),
      o ∈ (ProbComp.eval attempt).support)
    {fuel : ℕ}
    (hretry : ∃ o ∈ ({o : Option α | o.isSome = true} : Set (Option α)),
      o ∈ (ProbComp.eval (retrySome attempt fuel)).support) :
    (ProbComp.eval (retrySome attempt fuel)).filter {o : Option α | o.isSome = true} hretry =
      conditionedSome attempt hgood := by
  have hmass :
      (ProbComp.eval (retrySome attempt fuel)).toOuterMeasure {o : Option α | o.isSome = true} =
        1 - (ProbComp.eval attempt none) ^ fuel := by
    simpa only [eval_retrySome_none] using toOuterMeasure_isSome_eq_one_sub (retrySome attempt fuel)
  have h1sub_ne0 : 1 - (ProbComp.eval attempt none) ^ fuel ≠ 0 :=
    hmass ▸ toOuterMeasure_isSome_ne_zero _ hretry
  ext o
  cases o with
  | none => simp [PMF.filter_apply, conditionedSome, Set.indicator_of_notMem]
  | some a =>
    rw [PMF.filter_apply, ← PMF.toOuterMeasure_apply, hmass,
      Set.indicator_of_mem (show (some a : Option α) ∈ {o : Option α | o.isSome = true} from rfl),
      eval_retrySome_some_eq_conditioned attempt hgood fuel a, mul_right_comm,
      ENNReal.mul_inv_cancel h1sub_ne0 (ne_top_of_le_ne_top ENNReal.one_ne_top tsub_le_self),
      one_mul]

/-- Statistical closeness between `fuel`-attempt bounded retry `retrySome attempt fuel` and the
rejection-free conditioned distribution `conditionedSome attempt hgood`: `CloseTo ≤ q ^ fuel`
whenever `Pr[attempt = none] ≤ q`. -/
theorem closeTo_retrySome_conditioned (attempt : ProbComp (Option α))
    (hgood : ∃ o ∈ ({o : Option α | o.isSome = true} : Set (Option α)),
      o ∈ (ProbComp.eval attempt).support)
    (fuel : ℕ) {q : ℝ≥0∞} (hfail : ProbComp.eval attempt none ≤ q) :
    CloseTo (ProbComp.eval (retrySome attempt fuel)) (conditionedSome attempt hgood)
      (q ^ fuel) :=
  (CloseTo.of_one_sub_mul_le fun
    | none => by simp [conditionedSome, PMF.filter_apply, Set.indicator_of_notMem]
    | some a => (eval_retrySome_some_eq_conditioned attempt hgood fuel a).ge).mono
    (pow_le_pow_left hfail fuel)

/-- Statistical closeness between `retrySome attempt fuel` and `totalConditionedSome attempt`:
holds unconditionally without requiring `attempt` to have supported successful outcomes. -/
theorem closeTo_retrySome_totalConditionedSome (attempt : ProbComp (Option α))
    (fuel : ℕ) {q : ℝ≥0∞} (hfail : ProbComp.eval attempt none ≤ q) :
    CloseTo (ProbComp.eval (retrySome attempt fuel)) (totalConditionedSome attempt)
      (q ^ fuel) := by
  by_cases hgood : ∃ o ∈ ({o : Option α | o.isSome = true} : Set (Option α)),
      o ∈ (ProbComp.eval attempt).support
  · rw [totalConditionedSome_of_exists attempt hgood]
    exact closeTo_retrySome_conditioned attempt hgood fuel hfail
  · rw [totalConditionedSome_of_not_exists attempt hgood,
      show ProbComp.eval (retrySome attempt fuel) = PMF.pure none from PMF.ext fun
        | none => by
            have hnone : ProbComp.eval attempt none = 1 :=
              le_antisymm (PMF.coe_le_one _ _) <| tsub_eq_zero_iff_le.mp <|
                (toOuterMeasure_isSome_eq_one_sub attempt).symm.trans <|
                  Probability.PMF.toOuterMeasure_eq_zero_of_forall_notMem_support _
                    fun o ho hm => hgood ⟨o, hm, ho⟩
            rw [eval_retrySome_none, hnone, one_pow, PMF.pure_apply_self]
        | some a => by
            simp [eval_retrySome_some,
              (PMF.apply_eq_zero_iff _ _).mpr fun ha => hgood ⟨some a, rfl, ha⟩]]
    exact (CloseTo.refl _).mono zero_le

/-- Statistical closeness between two different retry caps `fuel₁` and `fuel₂` on the same
single-attempt sampler: `CloseTo ≤ q ^ min fuel₁ fuel₂` whenever `Pr[attempt = none] ≤ q`. -/
theorem closeTo_retrySome_retrySome (attempt : ProbComp (Option α))
    (fuel₁ fuel₂ : ℕ) {q : ℝ≥0∞} (hfail : ProbComp.eval attempt none ≤ q) :
    CloseTo (ProbComp.eval (retrySome attempt fuel₁)) (ProbComp.eval (retrySome attempt fuel₂))
      (q ^ min fuel₁ fuel₂) := by
  wlog h : fuel₁ ≤ fuel₂ generalizing fuel₁ fuel₂
  · rw [min_comm]
    exact (this fuel₂ fuel₁ (le_of_not_ge h)).symm
  rw [min_eq_left h]
  refine (CloseTo.of_le_off_event {none} fun o ho => ?_).mono ?_
  · rcases o with _ | a
    · exact absurd rfl ho
    · simp only [eval_retrySome_some]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset (Finset.range_mono h)) zero_le
  · simpa only [PMF.toOuterMeasure_apply_singleton, eval_retrySome_none] using
      pow_le_pow_left hfail fuel₁

end RetrySome

end Cslib.OracleComp
