/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.ChargingProbes
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.MarketFlow
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.MarketSolver
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.Moment
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.PoolSchedule
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.States
public import CslibFrontier.Init
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
import CslibFrontier.Foundations.Data.List.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Executable Recursive Price-Game Trial Driver, Receipts, and Resource Bounds

This module develops the complete executable recursive price-game trial driver and its
admissibility, receipt, market-adapter, size, and query-complexity guarantees for Sections 4, 5,
6, and 7 of [OpenAI2026StronglyPolynomialLP]:

1. Prefix-dependent adaptive schedules and reachability (`TrialExecution.Schedule`,
   `TrialExecution.runSchedule`, `TrialExecution.runSchedule_reaches_iff`).
2. Public trial snapshots, receipts, cached score outputs, and step invariants
   (`TrialExecution.MarketAnswer`, `TrialExecution.MarketSnapshot`, `TrialExecution.RoundData`,
   `TrialExecution.Receipt`, `TrialExecution.Output`, `TrialExecution.Certified`,
   `TrialExecution.StepOK`).
3. Rational local and deeper weight prefix replay (`Moment.localWeightQ_congr_prefix`,
   `Moment.deepWeightQ_congr_prefix`, `TrialExecution.takePrefix`, `TrialExecution.prefixAt`).
4. Internal node assembly, probe/final call packaging, and one-step adaptive execution
   (`TrialExecution.assemble`, `TrialExecution.probeReturn`, `TrialExecution.finalReturn`,
   `TrialExecution.executeStep`, `TrialExecution.RecordedProbe`).
5. Mixed-radix market clearing adapters and least-common-denominator weight unit bounds
   (`TrialExecution.marketSolverOfFin`, `TrialExecution.computedMarketSolver`,
   `TrialExecution.weightDenominator`, `TrialExecution.marketSolverAtCommonWeightUnit`).
6. The complete recursive trial driver (`TrialExecution.execute`, `TrialExecution.run`,
   `TrialExecution.runReference`), universal output invariants (`Computation.AllOutputs`), and
   polynomial call-count, score-multiplier bit-length, query-height, and probe-log bounds.

## Main definitions

Inside `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame`:

* `TrialExecution.Schedule`, `TrialExecution.snocSchedule`, `TrialExecution.runSchedule`:
  prefix-certified adaptive computation schedules.
* `TrialExecution.MarketAnswer`, `TrialExecution.MarketSolver`, `TrialExecution.MarketSnapshot`,
  `TrialExecution.RoundData`, `TrialExecution.Receipt`, `TrialExecution.Output`,
  `TrialExecution.Certified`, `TrialExecution.Call`, `TrialExecution.StepOK`:
  public records, market snapshots, cached integer scores, and per-step admissibility certificates.
* `TrialExecution.assemble`, `TrialExecution.probeReturn`, `TrialExecution.finalReturn`,
  `TrialExecution.executeStep`, `TrialExecution.RecordedProbe`:
  internal node assembly, probe/final packet constructors, adaptive step execution, and recorded
  market receipts.
* `TrialExecution.FinMarket`, `TrialExecution.marketSolverOfFin`,
  `TrialExecution.computedMarketSolver`, `TrialExecution.weightDenominator`,
  `TrialExecution.marketSolverAtCommonWeightUnit`:
  reindexed finite-array market adapters and least-common-unit transshipment solver.
* `TrialExecution.leafOutput`, `TrialExecution.execute`, `TrialExecution.run`,
  `TrialExecution.runReference`, `TrialExecution.queryBound`:
  the recursive trial execution engine and its query-height recurrence.
* `Computation.AllOutputs`:
  universal branch invariant across all possible Boolean oracle reply transcripts.

## Main results

* `TrialExecution.runSchedule_height_le`, `TrialExecution.runSchedule_reaches_iff`:
  query-height bound and exact reachability characterization of adaptive schedules.
* `TrialExecution.nodeTrace_admissible`, `TrialExecution.reached_probe_receipt`:
  rational market admissibility of assembled nodes and extraction of matching probe receipts.
* `TrialExecution.balanced_reindex`, `TrialExecution.marketSolverAtCommonWeightUnit_bounds`:
  transport of market balance, flow denominators, price denominators, and price magnitude bounds.
* `TrialExecution.execute_height_le`, `TrialExecution.cached_moment`, `TrialExecution.run_moment`:
  recursive query-height bound and Section 5 exponential moment bound on cached trial outputs.
* `TrialExecution.run_trial_calls_le`, `TrialExecution.run_score_multiplier_bits`,
  `TrialExecution.run_height_polynomial`, `TrialExecution.run_log_length_polynomial`,
  `TrialExecution.run_reaches_probeBudget`:
  fixed-degree polynomial bounds on calls, score-multiplier bit widths, oracle queries, and probe
  logs across arbitrary history-dependent replies.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Sections 4, 5, 6, and 7
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules
  `OAI.Optimization.LinearProgramming.PriceGame.{TrialExecutionSchedule,TrialExecutionTypes}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{TrialExecutionWeights,TrialExecutionAssemble}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{TrialExecutionPackets,TrialExecutionStep}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{TrialExecutionAssembleFacts,TrialExecutionMarket}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{TrialExecutionMarketBounds,TrialExecution}`, and
  `OAI.Optimization.LinearProgramming.PriceGame.{TrialExecutionSize,TrialExecutionComplexity}`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame

universe u v

/-! ## Prefix-certified adaptive schedules -/

namespace TrialExecution

section Schedule

variable {N : ℕ} {α : Type u}

/-- Values produced strictly before step `j` of the schedule. -/
@[expose] def «prefix» {n : ℕ} (xs : Fin n → α) (j : Fin n) (i : Fin j.val) : α :=
  xs ⟨i.val, i.isLt.trans j.isLt⟩

/-- Taking the prefix of a `Fin.snoc` tuple before a non-final index recovers the prefix of the
initial tuple. -/
@[simp]
theorem prefix_snoc_castSucc {n : ℕ} (xs : Fin n → α) (x : α) (j : Fin n) :
    «prefix» (Fin.snoc xs x : Fin (n + 1) → α) j.castSucc = «prefix» xs j := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ : Fin (n + 1) => α) x xs
    (⟨i.val, i.isLt.trans j.isLt⟩ : Fin n)

/-- Taking the prefix of a `Fin.snoc` tuple before its last index recovers the initial tuple. -/
@[simp]
theorem prefix_snoc_last {n : ℕ} (xs : Fin n → α) (x : α) :
    «prefix» (Fin.snoc xs x : Fin (n + 1) → α) (Fin.last n) = xs := by
  funext i
  exact Fin.snoc_castSucc (α := fun _ : Fin (n + 1) => α) x xs i

/-- Each element carries the guarantee of its own computation on the prefix it saw. -/
abbrev Schedule (P : (j : ℕ) → (Fin j → α) → α → Prop) (n : ℕ) :=
  {xs : Fin n → α // ∀ j : Fin n, P j («prefix» xs j) (xs j)}

/-- Append one certified step result onto a prefix-certified schedule. -/
@[expose] def snocSchedule (P : (j : ℕ) → (Fin j → α) → α → Prop) {n : ℕ}
    (xs : Schedule P n) (x : {y // P n xs.val y}) : Schedule P (n + 1) :=
  ⟨Fin.snoc xs.val x.val, fun j => by
    cases j using Fin.lastCases with
    | cast i => simpa using xs.property i
    | last => simpa using x.property⟩

/-- At each step run the given computation on the entire prefix of previous results.
The descending structural recursion builds the prefix, followed by the next effect. -/
@[expose] def runSchedule (P : (j : ℕ) → (Fin j → α) → α → Prop)
    (step : ∀ j xs, Computation N {y // P j xs y}) :
    (n : ℕ) → Computation N (Schedule P n)
  | 0 => .pure ⟨Fin.elim0, fun j => j.elim0⟩
  | n + 1 => (runSchedule P step n).bind fun xs =>
      (step n xs.val).map (snocSchedule P xs)

/-- Worst-case query height of an `n`-step schedule whose individual steps have height at most
`K`. -/
theorem runSchedule_height_le (P : (j : ℕ) → (Fin j → α) → α → Prop)
    (step : ∀ j xs, Computation N {y // P j xs y}) (n K : ℕ)
    (hstep : ∀ j < n, ∀ xs, (step j xs).height ≤ K) :
    (runSchedule P step n).height ≤ n * K := by
  induction n with
  | zero => simp [runSchedule, Computation.height]
  | succ n ih =>
    rw [runSchedule]
    calc
      _ ≤ (runSchedule P step n).height + K := Computation.height_bind_le _ _ K fun xs => by
        rw [Computation.height_map]
        exact hstep n (Nat.lt_succ_self n) xs.val
      _ ≤ n * K + K := Nat.add_le_add_right (ih fun j hj => hstep j (Nat.lt_succ_of_lt hj)) K
      _ = (n + 1) * K := (Nat.succ_mul n K).symm

private theorem reaches_step_congr {R : ℕ} {anchor : Fin N} (hidden : Hidden N R anchor)
    (P : (j : ℕ) → (Fin j → α) → α → Prop)
    (step : ∀ j xs, Computation N {y // P j xs y}) {j : ℕ} {xs ys : Fin j → α}
    {x y : α} {hx : P j xs x} {hy : P j ys y} (h1 : xs = ys) (h2 : x = y)
    (hr : Computation.Reaches hidden (step j xs) ⟨x, hx⟩) :
    Computation.Reaches hidden (step j ys) ⟨y, hy⟩ := by
  subst h1
  subst h2
  exact hr

/-- A transcript is reachable precisely when every call can return its recorded value
on the prefix actually supplied to that call. Unforced oracle replies may vary by occurrence. -/
theorem runSchedule_reaches_iff {R : ℕ} {anchor : Fin N} (hidden : Hidden N R anchor)
    (P : (j : ℕ) → (Fin j → α) → α → Prop)
    (step : ∀ j xs, Computation N {y // P j xs y}) :
    ∀ (n : ℕ) (xs : Schedule P n), Computation.Reaches hidden (runSchedule P step n) xs ↔
      ∀ j : Fin n, Computation.Reaches hidden (step j («prefix» xs.val j))
        ⟨xs.val j, xs.property j⟩ := by
  intro n
  induction n with
  | zero =>
    intro xs
    constructor
    · intro _ j
      exact j.elim0
    · intro _
      apply (Computation.reaches_pure_iff hidden _ _).mpr
      apply Subtype.ext
      funext j
      exact j.elim0
  | succ n ih =>
    intro xs
    rw [runSchedule, Computation.reaches_bind_iff]
    constructor
    · rintro ⟨ys, hy, hz⟩
      obtain ⟨x, hx, rfl⟩ := (Computation.reaches_map_iff hidden _ _ _).mp hz
      intro j
      cases j using Fin.lastCases with
      | cast j =>
        exact reaches_step_congr hidden P step (prefix_snoc_castSucc ys.val x.val j).symm
          (Fin.snoc_castSucc (α := fun _ : Fin (n + 1) => α) x.val ys.val j).symm
          ((ih ys).mp hy j)
      | last =>
        exact reaches_step_congr hidden P step (prefix_snoc_last ys.val x.val).symm
          (Fin.snoc_last (α := fun _ : Fin (n + 1) => α) x.val ys.val).symm hx
    · intro h
      let ys : Schedule P n := ⟨fun j => xs.val j.castSucc, fun j => xs.property j.castSucc⟩
      let x : {y // P n ys.val y} := ⟨xs.val (Fin.last n), xs.property (Fin.last n)⟩
      refine ⟨ys, (ih ys).mpr (fun j => h j.castSucc), ?_⟩
      apply (Computation.reaches_map_iff hidden _ _ _).mpr
      refine ⟨x, h (Fin.last n), ?_⟩
      apply Subtype.ext
      funext j
      cases j using Fin.lastCases with
      | cast j => simp [snocSchedule, ys]
      | last => simp [snocSchedule, x]

end Schedule

/-! ## Public records, market snapshots, receipts, and step invariants -/

section Types

open States.Mass Moment Finset

/-- Rational price vector indexed by duplicated vertices at depth `l`. -/
abbrev Prices (N l : ℕ) := Vertex N l → ℚ

/-- Rational weight vector indexed by `ne` experts. -/
abbrev Weights (ne : ℕ) := Fin ne → ℚ

/-- Median with multiplicities. The zero default is used only at arity zero. -/
@[expose] def median {n : ℕ} (f : Fin n → ℚ) : ℚ :=
  if h : 0 < n then f (Tuple.sort f ⟨n / 2, by omega⟩) else 0

/-- On an odd-length tuple, `median` agrees with `Charging.oddMedian`. -/
theorem median_odd {k : ℕ} (f : Fin (2 * k + 1) → ℚ) : median f = Charging.oddMedian f := by
  have h : 0 < 2 * k + 1 := by omega
  simp only [median, dite_eq_left h, Charging.oddMedian]
  apply congrArg f
  apply congrArg (Tuple.sort f)
  apply Fin.ext
  change (2 * k + 1) / 2 = k
  omega

/-- Boolean mask indicating which experts operate locally at depth `l`. -/
@[expose] def mask {N ne : ℕ} (experts : Fin ne → Expert N) (l : ℕ) (e : Fin ne) : Bool :=
  (experts e).isLocal l

/-- Signed orientation (`1` or `-1`) of expert `e` in the market. -/
@[expose] def sides {N ne : ℕ} (experts : Fin ne → Expert N) (e : Fin ne) : ℚ :=
  Market.side (fun e => (experts e).skeleton.positive) e

/-- Every expert's market orientation has unit absolute value. -/
theorem sides_abs {N ne : ℕ} (experts : Fin ne → Expert N) (e : Fin ne) :
    |sides experts e| = 1 := by
  simp only [sides, Market.side]
  split <;> norm_num

/-- Convert a Boolean feedback label into its signed rational value `±1`. -/
@[expose] def labelSign (b : Bool) : ℚ := if b then 1 else -1

/-- Every signed feedback label has unit absolute value. -/
@[simp, scoped grind =]
theorem labelSign_abs (b : Bool) : |labelSign b| = 1 := by
  cases b <;> norm_num [labelSign]

/-- One clearing market, including its chosen optimizing allocation for the outside option. -/
structure MarketAnswer {N ne : ℕ} (experts : Fin ne → Expert N) (l : ℕ) (history : History N)
    (L : Weights ne) where
  /-- Market-clearing price vector at depth `l`. -/
  prices : Prices N l
  /-- Normalized allocation fractions over the outside option `none` and vertices `some i`. -/
  fractions : Fin ne → Option (Vertex N l) → ℚ
  /-- Market-balance certificate for `prices` and `fractions` at weights `L`. -/
  balanced : Market.Balanced (fun e => (experts e).skeleton.positive) L
    (fun e i => (experts e).accepts l i = true) (fun e i => (experts e).intercept history i)
    prices fractions

/-- Only the first group asks this oracle. The price procedure, its weights and
every queried coordinate are public. -/
abbrev MarketSolver {N ne : ℕ} (experts : Fin ne → Expert N) :=
  ∀ (l : ℕ) (history : History N) (L : Weights ne),
    (∀ e, 0 ≤ L e) → MarketAnswer experts l history L

/-- The original clearing market, preserved so that the charging proof can inspect
the allocation to the outside option and the maximizing inequalities. -/
structure MarketSnapshot (N ne l : ℕ) where
  /-- Expert roster active during this market call. -/
  experts : Fin ne → Expert N
  /-- Ancestor baseline price history supplied to the market. -/
  history : History N
  /-- Incoming local expert weights supplied to the market. -/
  weights : Weights ne
  /-- Cleared market prices, allocations, and balance proof. -/
  answer : MarketAnswer experts l history weights

/-- Each call stores the public quantities used in the charging argument. At a final
call `alloc` and `gain` are zero and `labels` is ignored. -/
structure RoundData (N ne l : ℕ) where
  /-- Baseline price vector passed down to the child call. -/
  baseline : Prices N l
  /-- Parent-mapped median price vector computed from `baseline` and `childPrices`. -/
  mapped : Prices N l
  /-- Price vector returned by the child call at depth `l + 1`. -/
  childPrices : Prices N (l + 1)
  /-- Real-good market allocation fractions (zero during the final group). -/
  alloc : Fin ne → Vertex N l → ℚ
  /-- Feedback labels observed on vertices at depth `l`. -/
  labels : Vertex N l → Bool
  /-- Cached rational probe gains per expert. -/
  gain : Vector ℚ ne
  /-- Each cached probe gain lies in `[-1, 1]`. -/
  bounded : ∀ e : Fin ne, |gain[e]| ≤ 1
  /-- Recorded market snapshot for first-group probe calls, or `none` for final calls. -/
  market : Option (MarketSnapshot N ne l)
  /-- Consistency of `baseline` and `alloc` with any stored market snapshot. -/
  represents : ∀ S, market = some S → baseline = S.answer.prices ∧
    alloc = fun e i => S.answer.fractions e (some i)

/-- The full tree of public receipts, in the order the child calls were made.
The type records the actual depth of every child. -/
inductive Receipt (N ne r : ℕ) : ℕ → Type
  /-- Terminal leaf receipt at depth `l`. -/
  | leaf (l : ℕ) : Receipt N ne r l
  /-- Internal node receipt recording `2 * r` child call packets and subrun receipts. -/
  | node (l : ℕ) (events : Fin (2 * r) → RoundData N ne l)
      (subruns : Fin (2 * r) → Receipt N ne r (l + 1)) : Receipt N ne r l

/-- Complete public output of a recursive trial call at depth `l`. -/
structure Output (N ne r l : ℕ) where
  /-- Returned price vector at depth `l`. -/
  prices : Prices N l
  /-- Replayed trial transcript used for exponential-moment certification. -/
  trace : Trial (Fin ne) r
  /-- Tree of public market and call receipts. -/
  receipt : Receipt N ne r l
  /-- The execution reads these cached integers when the child returns. -/
  scores : Vector ℕ ne
  /-- Cached scores agree with the rational replay `trace.score scaleQ sigmaQ`. -/
  scores_eq : ∀ e : Fin ne, scores[e] = trace.score scaleQ sigmaQ e
  /-- Chronological list of probe observations generated in this subtree. -/
  log : List (Probe N)

/-- A trial `Output` paired with proof that its transcript is `Admissible` at weights `w`. -/
abbrev Certified {N ne r l : ℕ} (w : Weights ne) :=
  {o : Output N ne r l // o.trace.Admissible scaleQ sigmaQ eta (fun e => (w e : ℝ))}

/-- One completed child call pairing its parent-level round data with the child's output. -/
structure Call (N ne r l : ℕ) where
  /-- Parent-level baseline, mapped prices, allocation, labels, gains, and snapshot. -/
  data : RoundData N ne l
  /-- Output returned by the child invocation at depth `l + 1`. -/
  child : Output N ne r (l + 1)

/-- Read the cached rational probe gain of expert `e` from a completed call. -/
@[expose] def callGain {N ne r l : ℕ} (c : Call N ne r l) (e : Fin ne) : ℚ := c.data.gain[e]

/-- Read the cached integer child score of expert `e` from a completed call. -/
@[expose] def callScore {N ne r l : ℕ} (c : Call N ne r l) (e : Fin ne) : ℕ := c.child.scores[e]

/-- Local multiplicative expert weights immediately before step `j` of a node. -/
@[expose] def incomingLocal {N ne r l j : ℕ} (experts : Fin ne → Expert N) (w : Weights ne)
    (xs : Fin j → Call N ne r l) : Weights ne :=
  localWeightQ etaQ (localPartQ (mask experts l) w) (probeAt fun t => callGain (xs t)) j

/-- Deeper cumulative expert weights immediately before step `j` of a node. -/
@[expose] def incomingDeep {N ne r l j : ℕ} (experts : Fin ne → Expert N) (w : Weights ne)
    (xs : Fin j → Call N ne r l) : Weights ne :=
  deepWeightQ (deepPartQ (mask experts l) w) (probeAt fun t => callScore (xs t)) j

/-- The certificate relates one returned child to the earlier, immutable prefix.
The first group also records primal market balance and the exact feedback gain. -/
structure StepOK {N ne r l j : ℕ} (experts : Fin ne → Expert N) (w : Weights ne)
    (xs : Fin j → Call N ne r l) (c : Call N ne r l) : Prop where
  /-- The child transcript is admissible at the incoming deeper weights. -/
  admissible : c.child.trace.Admissible scaleQ sigmaQ eta
    (fun e => (incomingDeep experts w xs e : ℝ))
  /-- Real-good allocation fractions are nonnegative. -/
  nonneg : ∀ e i, 0 ≤ c.data.alloc e i
  /-- Each expert's real-good allocation fractions sum to at most `1`. -/
  mass : ∀ e, ∑ i, c.data.alloc e i ≤ 1
  /-- Cached probe gains equal the rational allocation gains under `c.data.labels`. -/
  gain_eq : ∀ e, c.data.gain[e] =
    gainQ c.data.alloc (sides experts) (fun i => labelSign (c.data.labels i)) e
  /-- First-group calls store a market snapshot matching `experts` and `incomingLocal`. -/
  probeMarket : j < r → ∃ S, c.data.market = some S ∧ S.experts = experts ∧
    S.weights = incomingLocal experts w xs
  /-- Second-group final calls carry no market snapshot. -/
  finalMarket : r ≤ j → c.data.market = none
  /-- First-group allocations clear every vertex against `incomingLocal`. -/
  clears : j < r → ∀ i,
    ∑ e, incomingLocal experts w xs e * sides experts e * c.data.alloc e i = 0

end Types

end TrialExecution

/-! ## Prefix replay lemmas for rational local and deeper weights -/

namespace Moment

open Finset

/-- Rational local weights at step `t` depend only on gains strictly before `t`. -/
theorem localWeightQ_congr_prefix {E : Type*} (η : ℚ) (w : E → ℚ)
    {g g' : ℕ → E → ℚ} (t : ℕ) (e : E) (h : ∀ i < t, g i e = g' i e) :
    localWeightQ η w g t e = localWeightQ η w g' t e := by
  unfold localWeightQ
  congr 1
  exact prod_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

/-- Rational deeper weights at step `t` depend only on child scores strictly before `t`. -/
theorem deepWeightQ_congr_prefix {E : Type*} (w : E → ℚ)
    {s s' : ℕ → E → ℕ} (t : ℕ) (e : E) (h : ∀ i < t, s i e = s' i e) :
    deepWeightQ w s t e = deepWeightQ w s' t e := by
  unfold deepWeightQ
  rw [sum_congr rfl fun i hi => h i (mem_range.mp hi)]

/-- Before any probes, `localWeightQ` equals the initial rational weight. -/
@[simp, scoped grind =]
theorem localWeightQ_zero {E : Type*} (η : ℚ) (w : E → ℚ)
    (g : ℕ → E → ℚ) (e : E) : localWeightQ η w g 0 e = w e := by
  simp [localWeightQ]

/-- One multiplicative local-weight update over `ℚ` multiplies by `1 + η * g t e`. -/
@[scoped grind =]
theorem localWeightQ_succ {E : Type*} (η : ℚ) (w : E → ℚ)
    (g : ℕ → E → ℚ) (t : ℕ) (e : E) :
    localWeightQ η w g (t + 1) e = localWeightQ η w g t e * (1 + η * g t e) := by
  simp [localWeightQ, prod_range_succ, mul_assoc]

/-- Before any child calls, `deepWeightQ` equals the initial rational weight. -/
@[simp, scoped grind =]
theorem deepWeightQ_zero {E : Type*} (w : E → ℚ)
    (s : ℕ → E → ℕ) (e : E) : deepWeightQ w s 0 e = w e := by
  simp [deepWeightQ]

/-- Appending child `t` multiplies `deepWeightQ` by `2 ^ s t e`. -/
@[scoped grind =]
theorem deepWeightQ_succ {E : Type*} (w : E → ℚ) (s : ℕ → E → ℕ) (t : ℕ) (e : E) :
    deepWeightQ w s (t + 1) e = deepWeightQ w s t e * 2 ^ s t e := by
  simp [deepWeightQ, sum_range_succ, pow_add, mul_assoc]

/-- Positive initial local weights remain positive under bounded gains when `0 ≤ η < 1`. -/
theorem localWeightQ_positive {E : Type*} {η : ℚ} (hη : 0 ≤ η) (hη' : η < 1)
    {w : E → ℚ} (g : ℕ → E → ℚ) (t : ℕ) (e : E) (hw : 0 < w e)
    (hg : ∀ i < t, |g i e| ≤ 1) : 0 < localWeightQ η w g t e := by
  apply mul_pos hw
  apply prod_pos
  intro i hi
  have hgain := (abs_le.mp (hg i (mem_range.mp hi))).1
  have hmul := mul_le_mul_of_nonneg_left hgain hη
  linarith

/-- Positive initial deeper weights remain positive after any sequence of integer child scores. -/
theorem deepWeightQ_positive {E : Type*} {w : E → ℚ} (s : ℕ → E → ℕ)
    (t : ℕ) (e : E) (hw : 0 < w e) : 0 < deepWeightQ w s t e :=
  mul_pos hw (pow_pos (by norm_num) _)

end Moment

namespace TrialExecution

section PrefixWeights

open Moment

/-- Restrict a table of answers to the first `j` entries. -/
@[expose] def takePrefix {n : ℕ} {A : Type*} (xs : Fin n → A) (j : ℕ) (hj : j ≤ n) :
    Fin j → A := fun i => xs ⟨i, lt_of_lt_of_le i.isLt hj⟩

/-- Restrict a table of answers to the entries strictly before index `j`. -/
@[expose] def prefixAt {n : ℕ} {A : Type*} (xs : Fin n → A) (j : Fin n) : Fin j.val → A :=
  takePrefix xs j.val j.isLt.le

/-- Zero-extended lookup on `takePrefix xs j hj` agrees with `xs` on all indices below `j`. -/
theorem probeAt_takePrefix_map {A B : Type*} [Zero B] {n : ℕ} (xs : Fin n → A)
    (f : A → B) (j : ℕ) (hj : j ≤ n) {t : ℕ} (ht : t < j) :
    probeAt (fun i => f (takePrefix xs j hj i)) t = probeAt (fun i => f (xs i)) t := by
  simp [probeAt, takePrefix, ht, lt_of_lt_of_le ht hj]

/-- Zero-extended lookup on `prefixAt xs j` agrees with `xs` on all indices below `j.val`. -/
theorem probeAt_prefixAt_map {A B : Type*} [Zero B] {n : ℕ} (xs : Fin n → A)
    (f : A → B) (j : Fin n) {t : ℕ} (ht : t < j.val) :
    probeAt (fun i => f (prefixAt xs j i)) t = probeAt (fun i => f (xs i)) t :=
  probeAt_takePrefix_map xs f j.val j.isLt.le ht

/-- Local weights may stop after the probe phase. Restricting to any already
available prefix gives the same weights at every earlier update. -/
theorem localWeightQ_takePrefix {A E : Type*} {n : ℕ} (xs : Fin n → A) (f : A → E → ℚ)
    (η : ℚ) (w : E → ℚ) (j : ℕ) (hj : j ≤ n) (k : ℕ) (hk : k ≤ j) (e : E) :
    localWeightQ η w (probeAt fun i => f (takePrefix xs j hj i)) k e =
      localWeightQ η w (probeAt fun i => f (xs i)) k e := by
  apply localWeightQ_congr_prefix
  intro i hi
  exact congrFun (probeAt_takePrefix_map xs f j hj (hi.trans_le hk)) e

/-- Deeper experts receive a multiplier from each of the two groups of child calls. -/
theorem deepWeightQ_takePrefix {A E : Type*} {n : ℕ} (xs : Fin n → A) (f : A → E → ℕ)
    (w : E → ℚ) (j : ℕ) (hj : j ≤ n) (k : ℕ) (hk : k ≤ j) (e : E) :
    deepWeightQ w (probeAt fun i => f (takePrefix xs j hj i)) k e =
      deepWeightQ w (probeAt fun i => f (xs i)) k e := by
  apply deepWeightQ_congr_prefix
  intro i hi
  exact congrFun (probeAt_takePrefix_map xs f j hj (hi.trans_le hk)) e

/-- Rational local weights computed from `prefixAt xs j` match those from the full table `xs`. -/
theorem localWeightQ_prefixAt {A E : Type*} {n : ℕ} (xs : Fin n → A) (f : A → E → ℚ)
    (η : ℚ) (w : E → ℚ) (j : Fin n) (e : E) :
    localWeightQ η w (probeAt fun i => f (prefixAt xs j i)) j.val e =
      localWeightQ η w (probeAt fun i => f (xs i)) j.val e :=
  localWeightQ_takePrefix xs f η w j.val j.isLt.le j.val le_rfl e

/-- Rational deeper weights computed from `prefixAt xs j` match those from the full table `xs`. -/
theorem deepWeightQ_prefixAt {A E : Type*} {n : ℕ} (xs : Fin n → A) (f : A → E → ℕ)
    (w : E → ℚ) (j : Fin n) (e : E) :
    deepWeightQ w (probeAt fun i => f (prefixAt xs j i)) j.val e =
      deepWeightQ w (probeAt fun i => f (xs i)) j.val e :=
  deepWeightQ_takePrefix xs f w j.val j.isLt.le j.val le_rfl e

end PrefixWeights

/-! ## Assembly of an internal node from its scheduled calls -/

section Assemble

open States.Mass Moment Finset

variable {N ne r l : ℕ}

/-- Embed a first-group probe index `i : Fin r` into the `2 * r` combined node calls. -/
@[expose] def probeIndex (i : Fin r) : Fin (2 * r) := ⟨i.val, by omega⟩

/-- Embed a second-group final index `i : Fin r` into the `2 * r` combined node calls. -/
@[expose] def finalIndex (i : Fin r) : Fin (2 * r) := ⟨r + i.val, by omega⟩

/-- A complete certified `2 * r`-call schedule for an internal node at depth `l`. -/
abbrev NodeRun (experts : Fin ne → Expert N) (w : Weights ne) (r l : ℕ) :=
  Schedule (fun j xs c => @StepOK N ne r l j experts w xs c) (2 * r)

/-- Extract the probe-phase rational gains from a completed `2 * r`-call table. -/
@[expose] def scheduleGain (xs : Fin (2 * r) → Call N ne r l) (j : Fin r) :
    Fin ne → ℚ := callGain (xs (probeIndex j))

/-- Extract the `2 * r` child transcripts from a completed `2 * r`-call table. -/
@[expose] def scheduleChildren (xs : Fin (2 * r) → Call N ne r l) (j : Fin (2 * r)) :
    Trial (Fin ne) r := (xs j).child.trace

/-- Assemble the internal `Trial` transcript of a node from its `2 * r` child calls. -/
@[expose] def nodeTrace (experts : Fin ne → Expert N) (xs : Fin (2 * r) → Call N ne r l) :
    Trial (Fin ne) r := .node (mask experts l) (scheduleGain xs) (scheduleChildren xs)

/-- Compute each integer once from the numeric gains and the children's cached integers. -/
@[expose] def nodeScores (experts : Fin ne → Expert N)
    (xs : Fin (2 * r) → Call N ne r l) : Vector ℕ ne :=
  Vector.ofFn fun e => if mask experts l e then
    rationalScore scaleQ sigmaQ (meanQ r fun i => probeAt (scheduleGain xs) i e)
  else rationalScore scaleQ sigmaQ
    (meanQ (2 * r) fun i => (probeAt (fun j => callScore (xs j)) i e : ℕ))

/-- Materialized `nodeScores` match the replayed rational scores of `nodeTrace`. -/
theorem nodeScores_eq (experts : Fin ne → Expert N) (xs : Fin (2 * r) → Call N ne r l)
    (e : Fin ne) : (nodeScores experts xs)[e] = (nodeTrace experts xs).score scaleQ sigmaQ e := by
  have hc : (fun j => callScore (xs j)) =
      (fun j => (scheduleChildren xs j).score scaleQ sigmaQ) :=
    funext fun j => funext fun a => (xs j).child.scores_eq a
  simp [nodeScores, nodeTrace, Trial.score, hc]

/-- Replaying the first group up to this call uses exactly its incoming local weights. -/
theorem incomingLocal_schedule (experts : Fin ne → Expert N) (w : Weights ne)
    (xs : Fin (2 * r) → Call N ne r l) (j : Fin r) (e : Fin ne) :
    incomingLocal experts w («prefix» xs (probeIndex j)) e =
      localWeightQ etaQ (localPartQ (mask experts l) w) (probeAt (scheduleGain xs)) j e := by
  apply localWeightQ_congr_prefix
  intro i hi
  change i < j.val at hi
  simp [probeAt, «prefix», probeIndex, scheduleGain, hi, hi.trans j.isLt]

/-- Both groups pass the weights produced by all preceding child scores in the same node. -/
theorem incomingDeep_schedule (experts : Fin ne → Expert N) (w : Weights ne)
    (xs : Fin (2 * r) → Call N ne r l) (j : Fin (2 * r)) (e : Fin ne) :
    incomingDeep experts w («prefix» xs j) e =
      deepWeightQ (deepPartQ (mask experts l) w)
        (childScoreAt scaleQ sigmaQ (scheduleChildren xs)) j e := by
  apply deepWeightQ_congr_prefix
  intro i hi
  have hfull : i < 2 * r := hi.trans j.isLt
  simpa [probeAt, «prefix», callScore, childScoreAt, scheduleChildren, hi, hfull] using
    (xs ⟨i, hfull⟩).child.scores_eq e

/-- Every certified `NodeRun` produces an admissible internal `Trial` transcript. -/
theorem nodeTrace_admissible (experts : Fin ne → Expert N) (w : Weights ne)
    (run : NodeRun experts w r l) :
    (nodeTrace experts run.val).Admissible scaleQ sigmaQ eta (fun e => (w e : ℝ)) := by
  rw [← etaQ_cast]
  apply Trial.node_admissible_of_rational_market scaleQ sigmaQ etaQ (mask experts l) w
    (scheduleGain run.val) (scheduleChildren run.val)
    (fun j => (run.val (probeIndex j)).data.alloc) (sides experts)
    (fun j i => labelSign ((run.val (probeIndex j)).data.labels i))
  · exact sides_abs experts
  · exact fun _ _ => labelSign_abs _
  · exact fun j e i => (run.property (probeIndex j)).nonneg e i
  · exact fun j e => (run.property (probeIndex j)).mass e
  · exact fun j e => (run.property (probeIndex j)).gain_eq e
  · intro j i
    simpa only [incomingLocal_schedule] using (run.property (probeIndex j)).clears j.isLt i
  · intro j
    simpa only [scheduleChildren, etaQ_cast, incomingDeep_schedule] using
      (run.property j).admissible

/-- Collect all probe observations emitted at this node and throughout its `2 * r` child runs. -/
@[expose] def nodeLog (history : History N) (xs : Fin (2 * r) → Call N ne r l) :
    List (Probe N) :=
  (List.ofFn fun j : Fin (2 * r) =>
    if j.val < r then ⟨l, (xs j).data.baseline, history⟩ :: (xs j).child.log
    else (xs j).child.log).flatten

/-- Every first-group baseline price proposal appears in `nodeLog`. -/
theorem probe_mem_nodeLog (history : History N) (xs : Fin (2 * r) → Call N ne r l)
    (j : Fin r) : ⟨l, (xs (probeIndex j)).data.baseline, history⟩ ∈ nodeLog history xs := by
  unfold nodeLog
  refine List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨probeIndex j, rfl⟩, ?_⟩
  simp [probeIndex, j.isLt]

/-- Every probe observation recorded by a child call appears in `nodeLog`. -/
theorem childLog_subset_nodeLog (history : History N) (xs : Fin (2 * r) → Call N ne r l)
    (j : Fin (2 * r)) {p : Probe N} (hp : p ∈ (xs j).child.log) : p ∈ nodeLog history xs := by
  unfold nodeLog
  refine List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, ?_⟩
  split
  · exact List.mem_cons_of_mem _ hp
  · exact hp

/-- Complete an internal node. Only final-call mapped prices are candidates for its
returned median; the history contains all probes at this node and its descendants. -/
@[expose] def assemble (experts : Fin ne → Expert N) (history : History N) (w : Weights ne)
    (run : NodeRun experts w r l) : Certified (N := N) (r := r) (l := l) w :=
  ⟨{ prices := fun i => median fun j : Fin r => (run.val (finalIndex j)).data.mapped i
     trace := nodeTrace experts run.val
     receipt := .node l (fun j => (run.val j).data) (fun j => (run.val j).child.receipt)
     scores := nodeScores experts run.val
     scores_eq := nodeScores_eq experts run.val
     log := nodeLog history run.val }, nodeTrace_admissible experts w run⟩

end Assemble

/-! ## Probe and final call packets -/

section Packets

open States.Mass Moment Finset

variable {N ne r l : ℕ}

/-- Incoming deeper weights remain nonnegative whenever initial weights are nonnegative. -/
theorem incomingDeep_nonneg (experts : Fin ne → Expert N) (w : Weights ne) (hw : ∀ e, 0 ≤ w e)
    {j : ℕ} (xs : Fin j → Call N ne r l) (e : Fin ne) : 0 ≤ incomingDeep experts w xs e := by
  unfold incomingDeep deepWeightQ
  apply mul_nonneg _ (by positivity)
  unfold deepPartQ
  split <;> simp [hw e]

/-- Incoming local weights remain nonnegative whenever initial weights are nonnegative. -/
theorem incomingLocal_nonneg (experts : Fin ne → Expert N) (w : Weights ne) (hw : ∀ e, 0 ≤ w e)
    {j : ℕ} (xs : Fin j → Call N ne r l) (e : Fin ne) : 0 ≤ incomingLocal experts w xs e := by
  apply mul_nonneg
  · unfold localPartQ
    split <;> simp [hw e]
  · apply prod_nonneg
    intro t ht
    have hj := mem_range.mp ht
    have hb := (xs ⟨t, hj⟩).data.bounded e
    have hlo : -(1 : ℚ) ≤ (xs ⟨t, hj⟩).data.gain[e] := (abs_le.mp hb).1
    have he : 0 ≤ etaQ := by
      unfold etaQ sigmaQ
      positivity
    have hle : etaQ ≤ 1 := by
      have hp : (1 : ℚ) ≤ 2 ^ 272 := one_le_pow₀ (by norm_num)
      have hs : sigmaQ ≤ 1 := (div_le_one (by positivity : (0 : ℚ) < 2 ^ 272)).mpr hp
      unfold etaQ
      linarith
    simp only [probeAt, dite_eq_left hj, callGain]
    nlinarith [mul_nonneg he (show 0 ≤ (xs ⟨t, hj⟩).data.gain[e] + 1 by linarith)]

/-- Total real-good market allocation of each expert is at most `1`. -/
theorem market_mass_le (experts : Fin ne → Expert N) (history : History N) (w : Weights ne)
    (A : MarketAnswer experts l history w) (e : Fin ne) : ∑ i, A.fractions e (some i) ≤ 1 := by
  have h := A.balanced.unit e
  rw [Fintype.sum_option] at h
  linarith [A.balanced.nonneg e none]

/-- Signed rational gain of a balanced market allocation lies in `[-1, 1]`. -/
theorem marketGain_abs_le (experts : Fin ne → Expert N) (history : History N) (w : Weights ne)
    (A : MarketAnswer experts l history w) (labels : Vertex N l → Bool) (e : Fin ne) :
    |gainQ (fun e i => A.fractions e (some i)) (sides experts)
      (fun i => labelSign (labels i)) e| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simpa only [abs_mul, abs_of_nonneg (A.balanced.nonneg _ _), sides_abs, labelSign_abs, mul_one]
    using market_mass_le experts history w A e

/-- Package a first-group market clearing answer, child output, and observed feedback labels into a
certified call step. -/
@[expose] def probeReturn (experts : Fin ne → Expert N) (w : Weights ne) (history : History N)
    {j : ℕ} (xs : Fin j → Call N ne r l)
    (hj : j < r) (A : MarketAnswer experts l history (incomingLocal experts w xs))
    (ch : Certified (N := N) (r := r) (l := l + 1) (incomingDeep experts w xs))
    (label : Vertex N l → Bool) : {c : Call N ne r l // StepOK experts w xs c} :=
  let allocation := fun e i => A.fractions e (some i)
  let gains := Vector.ofFn (gainQ allocation (sides experts) (fun i => labelSign (label i)))
  let data : RoundData N ne l := {
    baseline := A.prices
    mapped := States.parentPrices A.prices ch.val.prices
    childPrices := ch.val.prices
    alloc := allocation
    labels := label
    gain := gains
    market := some ⟨experts, history, incomingLocal experts w xs, A⟩
    represents := fun _ hS => by
      obtain rfl := Option.some.inj hS
      exact ⟨rfl, rfl⟩
    bounded := fun e => by
      simpa [gains, allocation] using
        marketGain_abs_le experts history (incomingLocal experts w xs) A label e }
  ⟨⟨data, ch.val⟩, {
    admissible := ch.property
    nonneg := fun e i => A.balanced.nonneg e (some i)
    mass := market_mass_le experts history (incomingLocal experts w xs) A
    gain_eq := fun _ => by simp [data, gains]
    probeMarket := fun _ => ⟨⟨experts, history, incomingLocal experts w xs, A⟩, rfl, rfl, rfl⟩
    finalMarket := fun h => (not_lt_of_ge h hj).elim
    clears := fun _ i => A.balanced.clears i }⟩

/-- Package a second-group final call baseline and child output into a certified call step. -/
@[expose] def finalReturn (experts : Fin ne → Expert N) (w : Weights ne) {j : ℕ}
    (xs : Fin j → Call N ne r l) (hj : r ≤ j) (y : Prices N l)
    (ch : Certified (N := N) (r := r) (l := l + 1) (incomingDeep experts w xs)) :
    {c : Call N ne r l // StepOK experts w xs c} :=
  let data : RoundData N ne l := {
    baseline := y
    mapped := States.parentPrices y ch.val.prices
    childPrices := ch.val.prices
    alloc := fun _ _ => 0
    labels := fun _ => false
    gain := Vector.replicate ne 0
    market := none
    represents := fun _ h => by cases h
    bounded := fun _ => by simp }
  ⟨⟨data, ch.val⟩, {
    admissible := ch.property
    nonneg := fun _ _ => le_rfl
    mass := fun _ => by simp [data]
    gain_eq := fun _ => by simp [data, gainQ]
    probeMarket := fun h => (not_lt_of_ge hj h).elim
    finalMarket := fun _ => rfl
    clears := fun _ _ => by simp [data] }⟩

end Packets

/-! ## Single adaptive step of a node schedule -/

section Step

open States.Mass Moment Finset

variable {N ne r l : ℕ}

/-- Compute the next adaptive child. Earlier results are immutable; the second group
always uses the same median of the first group's market prices. -/
@[expose] def executeStep (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (history : History N)
    (path : States.Path (Fin N) (Vertex N l))
    (child : (y : Prices N l) → (dw : Weights ne) → (∀ e, 0 ≤ dw e) →
      Computation N (Certified (N := N) (r := r) (l := l + 1) dw))
    (j : ℕ) (xs : Fin j → Call N ne r l) : Computation N {c // StepOK experts w xs c} :=
  let dw := incomingDeep experts w xs
  let hdw := incomingDeep_nonneg experts w hw xs
  if hj : j < r then
    let A := solve l history (incomingLocal experts w xs) (incomingLocal_nonneg experts w hw xs)
    (child A.prices dw hdw).bind fun ch =>
      (States.feedbackAll path A.prices ch.val.prices).map
        (probeReturn experts w history xs hj A ch)
  else
    let y : Prices N l := fun i => median fun t : Fin r =>
      (xs ⟨t.val, lt_of_lt_of_le t.isLt (le_of_not_gt hj)⟩).data.baseline i
    (child y dw hdw).map (finalReturn experts w xs (le_of_not_gt hj) y)

/-- One adaptive step issues at most the child height plus `Fintype.card (Vertex N l)` feedback
queries. -/
theorem executeStep_height_le (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (history : History N)
    (path : States.Path (Fin N) (Vertex N l))
    (child : (y : Prices N l) → (dw : Weights ne) → (∀ e, 0 ≤ dw e) →
      Computation N (Certified (N := N) (r := r) (l := l + 1) dw))
    (K : ℕ) (hk : ∀ y dw hdw, (child y dw hdw).height ≤ K)
    (j : ℕ) (xs : Fin j → Call N ne r l) :
    (executeStep experts solve w hw history path child j xs).height ≤
      K + Fintype.card (Vertex N l) := by
  unfold executeStep
  dsimp only
  split
  · apply le_trans (Computation.height_bind_le _ _ (Fintype.card (Vertex N l)) ?_)
    · exact Nat.add_le_add_right (hk _ _ _) _
    · intro ch
      rw [Computation.height_map]
      exact States.feedbackAll_height _ _ _
  · rw [Computation.height_map]
    exact (hk _ _ _).trans (Nat.le_add_right _ _)

end Step

/-! ## Recorded probe receipts and node-assembly facts -/

section AssembleFacts

open States.Mass Moment Finset

variable {N ne r l : ℕ}

/-- The whole market answer for a recorded probe, including its outside-option mass.
The clearing conditions concern exactly the roster and weights before this call. -/
structure RecordedProbe (roster : Fin ne → Expert N) (before : Weights ne)
    (event : RoundData N ne l) (snap : MarketSnapshot N ne l) : Prop where
  /-- The event stores `snap` as its market snapshot. -/
  stored : event.market = some snap
  /-- The snapshot's expert roster matches `roster`. -/
  experts_eq : snap.experts = roster
  /-- The snapshot's incoming weights match `before`. -/
  weights_eq : snap.weights = before
  /-- The event baseline prices equal the market-clearing prices in `snap`. -/
  prices_eq : event.baseline = snap.answer.prices
  /-- The event's real-good allocations match `snap.answer.fractions`. -/
  alloc_eq : event.alloc = fun e i => snap.answer.fractions e (some i)
  /-- Cached gains equal the rational allocation gains against `event.labels`. -/
  gain_eq : ∀ e, event.gain[e] =
    gainQ event.alloc (sides roster) (fun i => labelSign (event.labels i)) e
  /-- The recorded baseline prices and fractions satisfy `Market.Balanced` at `before`. -/
  balanced : Market.Balanced (fun e => (roster e).skeleton.positive) before
    (fun e i => (roster e).accepts l i = true) (fun e i => (roster e).intercept snap.history i)
    event.baseline snap.answer.fractions

/-- Every positively allocated option in a recorded probe maximizes the expert's market score over
all eligible options. -/
theorem RecordedProbe.maximizes {roster : Fin ne → Expert N} {before : Weights ne}
    {event : RoundData N ne l} {snap : MarketSnapshot N ne l}
    (rec : RecordedProbe roster before event snap) (e : Fin ne) (o o' : Option (Vertex N l))
    (hu : 0 < snap.answer.fractions e o)
    (hel : Market.eligible (fun e i => (roster e).accepts l i = true) e o') :
    Market.score (fun e => (roster e).skeleton.positive)
      (fun e i => (roster e).intercept snap.history i) event.baseline e o' ≤
    Market.score (fun e => (roster e).skeleton.positive)
      (fun e i => (roster e).intercept snap.history i) event.baseline e o :=
  rec.balanced.maximizes e o hu o' (rec.balanced.allowed e o hu) hel

/-- Every first-group call in a certified `NodeRun` carries a `RecordedProbe` receipt. -/
theorem probe_market_receipt (experts : Fin ne → Expert N) (w : Weights ne)
    (run : NodeRun experts w r l) (j : Fin r) :
    ∃ S, RecordedProbe experts (incomingLocal experts w («prefix» run.val (probeIndex j)))
      (run.val (probeIndex j)).data S := by
  have ok := run.property (probeIndex j)
  obtain ⟨S, hS, he, hw⟩ := ok.probeMarket j.isLt
  obtain ⟨hp, hf⟩ := (run.val (probeIndex j)).data.represents S hS
  refine ⟨S, ⟨hS, he, hw, hp, hf, ok.gain_eq, ?_⟩⟩
  rw [hp]
  simpa only [he, hw] using S.answer.balanced

/-- Every second-group final call in a certified `NodeRun` records `market = none`. -/
theorem final_market_none (experts : Fin ne → Expert N) (w : Weights ne)
    (run : NodeRun experts w r l) (j : Fin r) :
    (run.val (finalIndex j)).data.market = none :=
  (run.property (finalIndex j)).finalMarket (Nat.le_add_right _ _)

/-- The snapshot at an actual probe has the same ancestor history and fractions
as the market instance that was solved. -/
theorem probeReturn_snapshot {j : ℕ} (experts : Fin ne → Expert N) (w : Weights ne)
    (history : History N) (xs : Fin j → Call N ne r l) (hj : j < r)
    (A : MarketAnswer experts l history (incomingLocal experts w xs))
    (ch : Certified (N := N) (r := r) (l := l + 1) (incomingDeep experts w xs))
    (label : Vertex N l → Bool) :
    let c := (probeReturn experts w history xs hj A ch label).val
    c.data.market = some ⟨experts, history, incomingLocal experts w xs, A⟩ ∧
      c.data.baseline = A.prices ∧ c.data.alloc = (fun e i => A.fractions e (some i)) ∧
      c.data.labels = label ∧ c.data.childPrices = ch.val.prices ∧
      c.data.mapped = States.parentPrices A.prices ch.val.prices :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Designated feedback and the child oracle may be adversarial. Every reachable
first-group call still stores the exact market computed before either oracle was read. -/
theorem executeStep_probe_stores_market {R : ℕ} {anchor : Fin N} (hidden : Hidden N R anchor)
    (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (history : History N)
    (path : States.Path (Fin N) (Vertex N l))
    (child : (y : Prices N l) → (dw : Weights ne) → (∀ e, 0 ≤ dw e) →
      Computation N (Certified (N := N) (r := r) (l := l + 1) dw))
    {j : ℕ} (xs : Fin j → Call N ne r l) (hj : j < r) (c : {c // StepOK experts w xs c})
    (hc : Computation.Reaches hidden (executeStep experts solve w hw history path child j xs) c) :
    c.val.data.market = some ⟨experts, history, incomingLocal experts w xs,
      solve l history (incomingLocal experts w xs) (incomingLocal_nonneg experts w hw xs)⟩ := by
  unfold executeStep at hc
  simp only [dite_eq_left hj] at hc
  obtain ⟨ch, _, hafter⟩ := (Computation.reaches_bind_iff _ _ _ _).mp hc
  obtain ⟨labels, _, eqc⟩ := (Computation.reaches_map_iff _ _ _ _).mp hafter
  rw [← eqc]
  rfl

/-- Field identities for the call packet returned by `finalReturn`. -/
theorem finalReturn_data {j : ℕ} (experts : Fin ne → Expert N) (w : Weights ne)
    (xs : Fin j → Call N ne r l) (hj : r ≤ j) (y : Prices N l)
    (ch : Certified (N := N) (r := r) (l := l + 1) (incomingDeep experts w xs)) :
    let c := (finalReturn experts w xs hj y ch).val
    c.data.market = none ∧ c.data.baseline = y ∧ c.data.childPrices = ch.val.prices ∧
      c.data.mapped = States.parentPrices y ch.val.prices :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Receipt field of an assembled internal node. -/
theorem assemble_receipt (experts : Fin ne → Expert N) (history : History N) (w : Weights ne)
    (run : NodeRun experts w r l) :
    (assemble experts history w run).val.receipt =
      .node l (fun j => (run.val j).data) (fun j => (run.val j).child.receipt) := rfl

/-- At an odd group size `2 * k + 1`, the assembled price at vertex `i` equals `Charging.oddMedian`
of the final-group mapped prices. -/
theorem assemble_price_odd {k : ℕ} (experts : Fin ne → Expert N) (history : History N)
    (w : Weights ne) (run : NodeRun experts w (2 * k + 1) l) (i : Vertex N l) :
    (assemble experts history w run).val.prices i =
      Charging.oddMedian (fun j : Fin (2 * k + 1) => (run.val (finalIndex j)).data.mapped i) := by
  change median (fun j : Fin (2 * k + 1) => (run.val (finalIndex j)).data.mapped i) = _
  exact median_odd (k := k) _

/-- Assembling children whose transcript heights are at most `d` yields height at most `d + 1`. -/
theorem assemble_height_le (experts : Fin ne → Expert N) (history : History N) (w : Weights ne)
    (run : NodeRun experts w r l) (d : ℕ) (h : ∀ j, (run.val j).child.trace.height ≤ d) :
    (assemble experts history w run).val.trace.height ≤ d + 1 :=
  Nat.succ_le_succ (Finset.sup_le fun j _ => h j)

/-- Every first-group market observation carries its exact ancestor history
and the very prices used for that call. -/
theorem assemble_probe_mem_log (experts : Fin ne → Expert N) (history : History N) (w : Weights ne)
    (run : NodeRun experts w r l) (j : Fin r) :
    ⟨l, (run.val (probeIndex j)).data.baseline, history⟩ ∈
      (assemble experts history w run).val.log :=
  probe_mem_nodeLog history run.val j

/-- Every probe observation from any child call is preserved in the assembled node log. -/
theorem assemble_child_log_subset (experts : Fin ne → Expert N) (history : History N)
    (w : Weights ne) (run : NodeRun experts w r l) (j : Fin (2 * r)) {p : Probe N}
    (hp : p ∈ (run.val j).child.log) :
    p ∈ (assemble experts history w run).val.log :=
  childLog_subset_nodeLog history run.val j hp

/-- The charging argument can look up the market, the ancestor history actually used
to form its bids, and the matching observation retained for representative refinement. -/
theorem reached_probe_receipt {R : ℕ} {anchor : Fin N} (hidden : Hidden N R anchor)
    (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (history : History N)
    (path : States.Path (Fin N) (Vertex N l))
    (child : (y : Prices N l) → (dw : Weights ne) → (∀ e, 0 ≤ dw e) →
      Computation N (Certified (N := N) (r := r) (l := l + 1) dw))
    (run : NodeRun experts w r l)
    (hr : Computation.Reaches hidden
      (runSchedule (fun j xs c => @StepOK N ne r l j experts w xs c)
        (executeStep experts solve w hw history path child) (2 * r)) run)
    (j : Fin r) :
    ∃ S, RecordedProbe experts (incomingLocal experts w («prefix» run.val (probeIndex j)))
            (run.val (probeIndex j)).data S ∧
      S.history = history ∧
      ⟨l, (run.val (probeIndex j)).data.baseline, S.history⟩ ∈
        (assemble experts history w run).val.log := by
  obtain ⟨S, rec⟩ := probe_market_receipt experts w run j
  have hstep := (runSchedule_reaches_iff hidden _ _ (2 * r) run).mp hr (probeIndex j)
  have hm := executeStep_probe_stores_market hidden experts solve w hw history path child
    («prefix» run.val (probeIndex j)) j.isLt ⟨_, run.property (probeIndex j)⟩ hstep
  have hS := Option.some.inj (rec.stored.symm.trans hm)
  have hHist : S.history = history := congrArg MarketSnapshot.history hS
  exact ⟨S, rec, hHist, hHist.symm ▸ assemble_probe_mem_log experts history w run j⟩

end AssembleFacts

/-! ## Mixed-radix market clearing adapters -/

section MarketAdapter

open States.Mass

/-- Finite-array interface for an executable market clearing algorithm. -/
abbrev FinMarket := ∀ {e g : ℕ}, (Fin e → Bool) → (Fin e → ℚ) →
  (Fin e → Fin g → Bool) → (Fin e → Fin g → ℚ) →
  (Fin g → ℚ) × (Fin e → Option (Fin g) → ℚ)

/-- Correctness specification for a finite-array market solver: for all nonnegative expert
weights, it returns balanced prices and allocations. -/
@[expose] def FinMarketCorrect (compute : FinMarket) : Prop :=
  ∀ {e g : ℕ} (pos : Fin e → Bool) (L : Fin e → ℚ) (accepts : Fin e → Fin g → Bool)
    (c : Fin e → Fin g → ℚ), (∀ k, 0 ≤ L k) →
    Market.Balanced pos L (fun k i => accepts k i = true) c
      (compute pos L accepts c).1 (compute pos L accepts c).2

/-- Transport a balanced price vector and all its maximizing allocations along a
bijection of goods. The outside option is fixed. -/
theorem balanced_reindex {E I J : Type*} [Fintype E] [Fintype I] [Fintype J]
    (v : I ≃ J) (pos : E → Bool) (L : E → ℚ) (accepts : E → I → Prop)
    (c : E → I → ℚ) (y : J → ℚ) (f : E → Option J → ℚ)
    (h : Market.Balanced pos L (fun e j => accepts e (v.symm j))
      (fun e j => c e (v.symm j)) y f) :
    Market.Balanced pos L accepts c (fun i => y (v i))
      (fun e o => f e (o.map v)) := by
  have eligible (e : E) (o : Option I) :
      Market.eligible (fun e j => accepts e (v.symm j)) e (o.map v) ↔
        Market.eligible accepts e o := by
    cases o <;> simp [Market.eligible]
  have score (e : E) (o : Option I) :
      Market.score pos (fun e j => c e (v.symm j)) y e (o.map v) =
        Market.score pos c (fun i => y (v i)) e o := by
    cases o <;> simp [Market.score]
  refine ⟨fun e o => h.nonneg e (o.map v), ?_, ?_, ?_, fun i => h.clears (v i)⟩
  · intro e
    exact (v.optionCongr.sum_comp (f e)).trans (h.unit e)
  · exact fun e o ho => (eligible e o).mp (h.allowed e (o.map v) ho)
  · intro e o ho u ho' hu
    rw [← score e o, ← score e u]
    exact h.maximizes e (o.map v) ho (u.map v) ((eligible e o).mpr ho') ((eligible e u).mpr hu)

/-- The trial builds the market directly from the supplied expert list, path
history, and incoming rational weights. Coordinate addresses use mixed radix. -/
@[expose] def marketSolverOfFin (compute : FinMarket) (correct : FinMarketCorrect compute)
    {N ne : ℕ} (experts : Fin ne → Expert N) : MarketSolver experts := fun l history L hL =>
  let v := vertexEquivFin N l
  let pos (e : Fin ne) := (experts e).skeleton.positive
  let available (e : Fin ne) (i : Fin (N * 2 ^ l)) := (experts e).accepts l (v.symm i)
  let bids (e : Fin ne) (i : Fin (N * 2 ^ l)) := (experts e).intercept history (v.symm i)
  let result := compute pos L available bids
  { prices := fun i => result.1 (v i)
    fractions := fun e o => result.2 e (o.map v)
    balanced := balanced_reindex v pos L (fun e i => (experts e).accepts l i = true)
      (fun e i => (experts e).intercept history i) result.1 result.2
      (correct pos L available bids hL) }

/-- Concrete deterministic solver: binary-scaled integral transshipment followed by residual path
potentials. -/
@[expose] def computedMarketSolver {N ne : ℕ} (experts : Fin ne → Expert N) :
    MarketSolver experts :=
  marketSolverOfFin (fun pos L available c => Market.compute pos L available c)
    (fun pos L available c hL => Market.compute_balanced pos L available c hL) experts

end MarketAdapter

/-! ## Canonical least-common-unit market solver and transport bounds -/

section CommonWeightUnit

open States.Mass

/-- The least common unit for the input flow weights. -/
@[expose] def weightDenominator {n : ℕ} (L : Fin n → ℚ) : ℕ :=
  Finset.univ.lcm (fun i => (L i).den)

/-- The least common denominator of any rational weight vector is strictly positive. -/
theorem weightDenominator_pos {n : ℕ} (L : Fin n → ℚ) : 0 < weightDenominator L :=
  Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr (fun i _ => (L i).den_ne_zero))

/-- Any common multiple `Q` of the reduced denominators of `L` is divisible by
`weightDenominator L`. -/
theorem weightDenominator_dvd {n : ℕ} (L : Fin n → ℚ) {Q : ℕ}
    (hQ : ∀ i, (L i).den ∣ Q) : weightDenominator L ∣ Q :=
  Finset.lcm_dvd fun i _ => hQ i

/-- Each reduced weight denominator divides `weightDenominator L`. -/
theorem den_dvd_weightDenominator {n : ℕ} (L : Fin n → ℚ) (i : Fin n) :
    (L i).den ∣ weightDenominator L :=
  Finset.dvd_lcm (Finset.mem_univ i)

private theorem rat_den_of_nat_quot_dvd (a d : ℕ) : ((a : ℚ) / d).den ∣ d := by
  have hz := Rat.den_dvd (a : ℤ) (d : ℤ)
  have hn : (Rat.divInt (a : ℤ) (d : ℤ)).den ∣ d := by exact_mod_cast hz
  simpa only [Rat.divInt_eq_div, Int.cast_natCast] using hn

/-- Use the least common, rather than a potentially redundant, flow unit. -/
@[expose] def computeAtCommonWeightUnit : FinMarket := fun pos L available c =>
  Market.computeWithDenominator pos L available c (weightDenominator L)

/-- `computeAtCommonWeightUnit` produces balanced prices and allocations for all nonnegative
weight vectors. -/
theorem computeAtCommonWeightUnit_correct : FinMarketCorrect computeAtCommonWeightUnit :=
  fun pos L available c hL =>
    (Market.computeWithDenominator_spec pos L available c (weightDenominator L)
      (weightDenominator_pos L) hL (den_dvd_weightDenominator L)).1

/-- The actual trial adapter with canonical integral flow units. -/
@[expose] def marketSolverAtCommonWeightUnit {N ne : ℕ} (experts : Fin ne → Expert N) :
    MarketSolver experts :=
  marketSolverOfFin computeAtCommonWeightUnit computeAtCommonWeightUnit_correct experts

/-- The input weights' common denominators, the bids' common denominators, and the
size estimate on cleared prices all transport across the coordinate addressing scheme. -/
theorem marketSolverAtCommonWeightUnit_bounds {N ne : ℕ} (experts : Fin ne → Expert N)
    (l : ℕ) (history : History N) (L : Weights ne) (hL : ∀ e, 0 ≤ L e) :
    let result := marketSolverAtCommonWeightUnit experts l history L hL
    (∀ Q : ℕ, (∀ e, (L e).den ∣ Q) → ∀ e o, (L e * result.fractions e o).den ∣ Q) ∧
    (∀ D : ℕ, (∀ e i, (experts e).accepts l i = true →
      ∃ z : ℤ, (D : ℚ) * (experts e).intercept history i = z) →
      ∀ i, ∃ z : ℤ, (D : ℚ) * result.prices i = z) ∧
    (∀ B : ℚ, 0 ≤ B → (∀ e i, (experts e).accepts l i = true →
      |(experts e).intercept history i| ≤ B) →
      ∀ i, |result.prices i| ≤ 2 * ((ne + N * 2 ^ l + 1 : ℕ) : ℚ) * B) := by
  let v := vertexEquivFin N l
  let pos (e : Fin ne) := (experts e).skeleton.positive
  let available (e : Fin ne) (i : Fin (N * 2 ^ l)) := (experts e).accepts l (v.symm i)
  let bids (e : Fin ne) (i : Fin (N * 2 ^ l)) := (experts e).intercept history (v.symm i)
  let out := Market.computeWithDenominator pos L available bids (weightDenominator L)
  obtain ⟨_, hmass, hpr, hsize⟩ := Market.computeWithDenominator_spec pos L available bids
    (weightDenominator L) (weightDenominator_pos L) hL (den_dvd_weightDenominator L)
  refine ⟨?_, ?_, ?_⟩
  · intro Q hQ e o
    change (L e * out.2 e (o.map v)).den ∣ Q
    obtain ⟨a, ha⟩ := hmass e (o.map v)
    change L e * out.2 e (o.map v) = _ at ha
    rw [ha]
    exact (rat_den_of_nat_quot_dvd a _).trans (weightDenominator_dvd L hQ)
  · intro D hd i
    exact hpr D (fun e j h => hd e (v.symm j) h) (v i)
  · intro B hb h i
    exact hsize B hb (fun e j hj => h e (v.symm j) hj) (v i)

end CommonWeightUnit

/-! ## Recursive price-game trial driver and moment bound -/

section Driver

open States.Mass Moment Finset

variable {N ne : ℕ}

/-- Certified terminal leaf output at depth `l`, assigning `±(R + 1)` by the mass threshold. -/
@[expose] def leafOutput (r R l : ℕ) (w : Weights ne) : Certified (N := N) (r := r) (l := l) w :=
  ⟨{ prices := fun i => if weight N l true i ≤ 1 then (R : ℚ) + 1 else -((R : ℚ) + 1)
     trace := .leaf
     receipt := .leaf l
     scores := Vector.replicate ne 0
     scores_eq := fun _ => by simp [Trial.score]
     log := [] }, True.intro⟩

/-- At truncation depth `depth N`, `leafOutput` returns `States.Mass.leafPrice N (R + 1)`. -/
theorem leafOutput_prices (r R : ℕ) (w : Weights ne) :
    (leafOutput (N := N) r R (depth N) w).val.prices = leafPrice N ((R : ℚ) + 1) := rfl

/-- Execute the first and second groups sequentially. The short remaining-depth
counter is public, and the recursive callback extends just the current price path. -/
@[expose] def execute (r R : ℕ) (experts : Fin ne → Expert N) (solve : MarketSolver experts) :
    (fuel l : ℕ) → States.Path (Fin N) (Vertex N l) → History N →
    (w : Weights ne) → (∀ e, 0 ≤ w e) → Computation N (Certified (N := N) (r := r) (l := l) w)
  | 0, l, _, _, w, _ => .pure (leafOutput r R l w)
  | fuel + 1, l, path, history, w, hw =>
    let child := fun (y : Prices N l) (dw : Weights ne) (hdw : ∀ e, 0 ≤ dw e) =>
      execute r R experts solve fuel (l + 1) (.extend path y (vertexDecidableEq N l))
        (history.push l y) dw hdw
    let p := fun (j : ℕ) (xs : Fin j → Call N ne r l) (c : Call N ne r l) =>
      StepOK experts w xs c
    (runSchedule p (executeStep experts solve w hw history path child) (2 * r)).map
      (assemble experts history w)

/-- Start an actual trial on the original coordinates with the paper's branch count. -/
@[expose] def run (R : ℕ) (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) :
    Computation N (Certified (N := N) (r := probes) (l := 0) w) :=
  execute probes R experts solve (depth N) 0 .root (fun _ _ => 0) w hw

/-- The concrete deterministic trial clears each market by binary-scaling integral
transshipment, using the least common denominator of its current weights. -/
@[expose] def runReference (R : ℕ) (experts : Fin ne → Expert N)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) :
    Computation N (Certified (N := N) (r := probes) (l := 0) w) :=
  run R experts (marketSolverAtCommonWeightUnit experts) w hw

/-- A public bound for the complete number of designated queries, including
the repeated queries needed when the median leaves a price unchanged. -/
@[expose] def queryBound (N r : ℕ) : (fuel level : ℕ) → ℕ
  | 0, _ => 0
  | fuel + 1, l => 2 * r * (queryBound N r fuel (l + 1) + N * 2 ^ l)

/-- Worst-case oracle query height of `execute` is bounded by `queryBound N r fuel l`. -/
theorem execute_height_le (r R : ℕ) (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (fuel l : ℕ) (path : States.Path (Fin N) (Vertex N l)) (history : History N)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) :
    (execute r R experts solve fuel l path history w hw).height ≤ queryBound N r fuel l := by
  induction fuel generalizing l history w with
  | zero => rfl
  | succ fuel ih =>
    rw [execute, Computation.height_map, queryBound]
    apply runSchedule_height_le
    intro j _ xs
    have he := executeStep_height_le experts solve w hw history path
      (fun y dw hdw => execute r R experts solve fuel (l + 1)
        (.extend path y (vertexDecidableEq N l)) (history.push l y) dw hdw)
      (queryBound N r fuel (l + 1)) (fun y => ih (l + 1) _ (history.push l y)) j xs
    simpa only [card_vertices, Nat.mul_comm (2 ^ l) N] using he

/-- Worst-case oracle query height of `run` is bounded by `queryBound N probes (depth N) 0`. -/
theorem run_height_le (R : ℕ) (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) :
    (run R experts solve w hw).height ≤ queryBound N probes (depth N) 0 :=
  execute_height_le ..

/-- Any certified trial output satisfies the Section 5 exponential moment bound on its cached
integer scores. -/
theorem cached_moment {l : ℕ} (w : Weights ne) (hw : ∀ e, 0 ≤ w e)
    (out : Certified (N := N) (r := probes) (l := l) w) :
    (∑ e : Fin ne, (w e : ℝ) * 2 ^ out.val.scores[e]) ≤ (2 : ℝ) ^ tau * ∑ e, (w e : ℝ) := by
  have hnn (e : Fin ne) : (0 : ℝ) ≤ w e := Rat.cast_nonneg.mpr (hw e)
  calc
    _ = ∑ e : Fin ne, (w e : ℝ) * 2 ^ out.val.trace.score scaleQ sigmaQ e :=
      sum_congr rfl fun e _ => by rw [out.val.scores_eq]
    _ ≤ _ := Trial.moment out.val.trace (fun e => (w e : ℝ)) hnn out.property

/-- Score control holds on the actual cached output, even for an arbitrary sequence
of history-dependent and inconsistent labels. -/
theorem run_moment (R : ℕ) (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (reply : List (Query N × Bool) → Query N → Bool)
    (history : List (Query N × Bool)) :
    let out := (run R experts solve w hw).run reply history
    (∑ e : Fin ne, (w e : ℝ) * 2 ^ out.val.scores[e]) ≤ (2 : ℝ) ^ tau * ∑ e, (w e : ℝ) :=
  cached_moment w hw ((run R experts solve w hw).run reply history)

end Driver

end TrialExecution

/-! ## Universal branch invariants on finite computations -/

namespace Computation

section AllOutputs

variable {N : ℕ} {A : Type u} {B : Type v}

/-- A structural invariant on every possible output, covering either
Boolean reply at each occurrence of a query. -/
inductive AllOutputs (P : A → Prop) : Computation N A → Prop
  /-- A pure computation satisfies `AllOutputs P` when its value satisfies `P`. -/
  | pure {a : A} : P a → AllOutputs P (.pure a)
  /-- A query node satisfies `AllOutputs P` when both continuations satisfy `AllOutputs P`. -/
  | ask {q : Query N} {next : Bool → Computation N A} :
      (∀ b, AllOutputs P (next b)) → AllOutputs P (.ask q next)

/-- Sequential composition preserves `AllOutputs` invariants. -/
theorem AllOutputs.bind {P : A → Prop} {Q : B → Prop} {p : Computation N A}
    (h : AllOutputs P p) (f : A → Computation N B)
    (hf : ∀ a, P a → AllOutputs Q (f a)) : AllOutputs Q (p.bind f) := by
  induction h with
  | pure ha => exact hf _ ha
  | ask _ ih => exact .ask ih

/-- Post-composition transfers an `AllOutputs` invariant along `f`. -/
theorem AllOutputs.map {P : A → Prop} {Q : B → Prop} {p : Computation N A}
    (h : AllOutputs P p) (f : A → B) (hf : ∀ a, P a → Q (f a)) : AllOutputs Q (p.map f) :=
  h.bind (fun a => .pure (f a)) fun a ha => .pure (hf a ha)

/-- Mapping into a universally satisfied predicate holds on every branch of any computation. -/
theorem AllOutputs.map_of_forall {Q : B → Prop} (p : Computation N A) (f : A → B)
    (h : ∀ a, Q (f a)) : AllOutputs Q (p.map f) := by
  induction p with
  | pure a => exact .pure (h a)
  | ask _ _ ih => exact .ask ih

/-- Executing a computation against any history-dependent reply oracle satisfies its `AllOutputs`
invariant. -/
theorem AllOutputs.run {P : A → Prop} {p : Computation N A}
    (h : AllOutputs P p) (reply : List (Query N × Bool) → Query N → Bool)
    (history : List (Query N × Bool)) : P (p.run reply history) := by
  induction h generalizing history with
  | pure ha => exact ha
  | @ask q next _ ih =>
    exact ih (reply history q) ((q, reply history q) :: history)

end AllOutputs

/-- Any output reachable under a hidden oracle satisfies every `AllOutputs` invariant. -/
theorem AllOutputs.reaches {N R : ℕ} {anchor : Fin N} {α : Type u} {P : α → Prop}
    {p : Computation N α} {a : α} (hp : AllOutputs P p)
    (hidden : Hidden N R anchor) (hr : Reaches hidden p a) : P a := by
  induction hr with
  | pure =>
    cases hp with
    | pure h => exact h
  | ask _ _ ih =>
    cases hp with
    | ask h => exact ih (h _)

end Computation

/-! ## Transcript height, multiplier bit-length, query, and probe-log bounds -/

namespace TrialExecution

section Size

open Moment States.Mass Computation

variable {N ne r l : ℕ}

/-- Uniform event invariants propagate through a finite schedule, even when each
step selects its next computation after observing all preceding values. -/
theorem runSchedule_all {A : Type*} (P : (j : ℕ) → (Fin j → A) → A → Prop)
    (step : ∀ j xs, Computation N {y // P j xs y}) (Q : A → Prop) (n : ℕ)
    (h : ∀ j < n, ∀ xs, AllOutputs (fun y => Q y.val) (step j xs)) :
    AllOutputs (fun s : Schedule P n => ∀ j, Q (s.val j)) (runSchedule P step n) := by
  induction n with
  | zero => exact .pure (fun j => Fin.elim0 j)
  | succ n ih =>
    rw [runSchedule]
    apply (ih fun j hj => h j (Nat.lt_succ_of_lt hj)).bind
    intro s hs
    apply (h n (Nat.lt_succ_self n) s.val).map
    intro x hx j
    cases j using Fin.lastCases with
    | cast i => simpa [snocSchedule] using hs i
    | last => simpa [snocSchedule] using hx

private theorem executeStep_all_child {P : Output N ne r (l + 1) → Prop}
    (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (history : History N)
    (path : States.Path (Fin N) (Vertex N l))
    (child : (y : Prices N l) → (dw : Weights ne) → (∀ e, 0 ≤ dw e) →
      Computation N (Certified (N := N) (r := r) (l := l + 1) dw))
    (hc : ∀ y dw hdw, AllOutputs (fun ch => P ch.val) (child y dw hdw))
    (j : ℕ) (xs : Fin j → Call N ne r l) :
    AllOutputs (fun c => P c.val.child)
      (executeStep experts solve w hw history path child j xs) := by
  unfold executeStep
  dsimp only
  split
  · apply (hc _ _ _).bind
    intro ch hch
    apply AllOutputs.map_of_forall
    exact fun _ => hch
  · apply (hc _ _ _).map
    exact fun _ hch => hch

private theorem execute_allOutputs_induct (r R : ℕ) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts) (P : ℕ → ∀ {l : ℕ}, Output N ne r l → Prop)
    (hbase : ∀ {l} (w : Weights ne), P 0 (leafOutput r R l w).val)
    (hstep : ∀ {k l} (history : History N) (w : Weights ne) (s : NodeRun experts w r l),
      (∀ i, P k (s.val i).child) → P (k + 1) (assemble experts history w s).val)
    (fuel l : ℕ) (path : States.Path (Fin N) (Vertex N l)) (history : History N)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) :
    AllOutputs (fun o => P fuel o.val)
      (execute r R experts solve fuel l path history w hw) := by
  induction fuel generalizing l history w with
  | zero => exact .pure (hbase w)
  | succ k ih =>
    let child := fun (y : Prices N l) (dw : Weights ne) (hdw : ∀ e, 0 ≤ dw e) =>
      execute r R experts solve k (l + 1) (.extend path y (vertexDecidableEq N l))
        (history.push l y) dw hdw
    let p := fun (j : ℕ) (xs : Fin j → Call N ne r l) (c : Call N ne r l) =>
      StepOK experts w xs c
    let step := executeStep experts solve w hw history path child
    change AllOutputs _ ((runSchedule p step (2 * r)).map (assemble experts history w))
    apply (runSchedule_all p step (fun c => P k c.child) (2 * r) ?_).map
    · exact fun s hs => hstep history w s hs
    · intro j _ xs
      exact executeStep_all_child (P := P k (l := l + 1)) experts solve w hw history
        path child (fun y dw hdw => ih (l + 1) _ (history.push l y) dw hdw) j xs

/-- A child transcript height bound propagates through one call of `executeStep`. -/
theorem executeStep_all_child_height (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (history : History N)
    (path : States.Path (Fin N) (Vertex N l))
    (child : (y : Prices N l) → (dw : Weights ne) → (∀ e, 0 ≤ dw e) →
      Computation N (Certified (N := N) (r := r) (l := l + 1) dw))
    (d : ℕ) (hc : ∀ y dw hdw, AllOutputs (fun ch => ch.val.trace.height ≤ d) (child y dw hdw))
    (j : ℕ) (xs : Fin j → Call N ne r l) :
    AllOutputs (fun c => c.val.child.trace.height ≤ d)
      (executeStep experts solve w hw history path child j xs) :=
  executeStep_all_child (P := fun o => o.trace.height ≤ d) experts solve w hw history path child
    hc j xs

/-- Every possible execution branch of `execute` produces a transcript of height at most `fuel`. -/
theorem execute_all_trace_height (r R : ℕ) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts) (fuel l : ℕ) (path : States.Path (Fin N) (Vertex N l))
    (history : History N) (w : Weights ne) (hw : ∀ e, 0 ≤ w e) :
    AllOutputs (fun o => o.val.trace.height ≤ fuel)
      (execute r R experts solve fuel l path history w hw) :=
  execute_allOutputs_induct r R experts solve (fun f {_} o => o.trace.height ≤ f)
    (fun _ => le_rfl) (fun history w s hs => assemble_height_le experts history w s _ hs)
    fuel l path history w hw

/-- Running `execute` against any reply oracle yields a transcript of height at most `fuel`. -/
theorem execute_result_height (r R : ℕ) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts) (fuel l : ℕ) (path : States.Path (Fin N) (Vertex N l))
    (history : History N) (w : Weights ne) (hw : ∀ e, 0 ≤ w e)
    (reply : List (Query N × Bool) → Query N → Bool) (answers : List (Query N × Bool)) :
    ((execute r R experts solve fuel l path history w hw).run reply answers).val.trace.height ≤
      fuel :=
  AllOutputs.run (p := execute r R experts solve fuel l path history w hw)
    (P := fun o => o.val.trace.height ≤ fuel)
    (execute_all_trace_height r R experts solve fuel l path history w hw) reply answers

/-- Running `run` against any reply oracle yields a transcript of height at most `depth N`. -/
theorem run_trace_height (R : ℕ) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts) (w : Weights ne) (hw : ∀ e, 0 ≤ w e)
    (reply : List (Query N × Bool) → Query N → Bool) (history : List (Query N × Bool)) :
    ((run R experts solve w hw).run reply history).val.trace.height ≤ depth N := by
  unfold run
  exact execute_result_height probes R experts solve (depth N) 0 .root
    (fun _ _ => 0) w hw reply history

/-- Every run of `run` makes at most `(2 * N) ^ 602` recursive trial calls. -/
theorem run_trial_calls_le (R : ℕ) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts) (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (hN : 0 < N)
    (reply : List (Query N × Bool) → Query N → Bool) (history : List (Query N × Bool)) :
    Complexity.calls ((run R experts solve w hw).run reply history).val.trace ≤ (2 * N) ^ 602 :=
  Complexity.trial_calls_polynomial N hN _ (run_trace_height R experts solve w hw reply history)

/-- Bit-length bound for cached score multipliers in any certified output of logarithmic height. -/
theorem certified_multiplier_size_le (C B : ℕ) (hC : scaleQ = (C : ℚ)) (hB : C + 2 ≤ 2 ^ B)
    (w : Weights ne) (out : Certified (N := N) (r := r) (l := l) w) (hN : 0 < N)
    (hh : out.val.trace.height ≤ Nat.log 2 N + 1) (e : Fin ne) :
    Nat.size (2 ^ out.val.scores[e]) ≤ (2 * N) ^ B + 1 := by
  have hσ : 0 ≤ sigmaQ := div_nonneg zero_le_one (pow_nonneg (by norm_num) _)
  have ha := Eq.mp (congrArg (fun c : ℚ => out.val.trace.Admissible c sigmaQ eta
    (fun e => (w e : ℝ))) hC) out.property
  have he := (out.val.scores_eq e).trans
    (congrArg (fun c : ℚ => out.val.trace.score c sigmaQ e) hC)
  rw [he]
  exact out.val.trace.multiplier_size_le C B N sigmaQ eta hσ hN.ne' hB hh _ ha e

/-- Parametric bit-length bound for cached score multipliers returned by `run`. -/
theorem run_multiplier_size_le (R C B : ℕ) (hC : scaleQ = (C : ℚ)) (hB : C + 2 ≤ 2 ^ B)
    (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (hN : 0 < N)
    (reply : List (Query N × Bool) → Query N → Bool) (history : List (Query N × Bool))
    (e : Fin ne) :
    Nat.size (2 ^ ((run R experts solve w hw).run reply history).val.scores[e]) ≤
      (2 * N) ^ B + 1 := by
  refine certified_multiplier_size_le C B hC hB w ((run R experts solve w hw).run reply history)
    hN ?_ e
  simpa only [depth, Nat.log2_eq_log_two] using
    run_trace_height R experts solve w hw reply history

private theorem binaryScale_bound (k : ℕ) (hk : 1 ≤ k) : 2 ^ k + 2 ≤ (2 : ℕ) ^ (k + 1) := by
  have h : 2 ≤ (2 : ℕ) ^ k :=
    (show 2 = (2 : ℕ) ^ 1 from (pow_one _).symm).le.trans (Nat.pow_le_pow_right (by decide) hk)
  calc
    2 ^ k + 2 ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left h _
    _ = 2 ^ k * 2 := (mul_two _).symm
    _ = 2 ^ (k + 1) := (pow_succ 2 k).symm

/-- The rational rounding scale `scaleQ` is an integer `C` satisfying `C + 2 ≤ 2 ^ 274`. -/
theorem exists_integral_scale : ∃ C : ℕ, scaleQ = (C : ℚ) ∧ C + 2 ≤ 2 ^ 274 := by
  refine ⟨2 ^ 273, ?_, ?_⟩
  · simp only [scaleQ, sigmaQ, one_div, div_inv_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact (mul_comm 2 ((2 : ℚ) ^ 272)).trans (pow_succ 2 272).symm
  · exact (binaryScale_bound 273 (by decide)).trans_eq
      (congrArg (fun k : ℕ => (2 : ℕ) ^ k) (show 273 + 1 = 274 from rfl))

/-- Public dimension bound for any cached score in a certified output of suitable depth. -/
theorem certified_score_le_public (w : Weights ne) (out : Certified (N := N) (r := r) (l := l) w)
    (hN : 0 < N) (hh : out.val.trace.height ≤ Nat.log 2 N + 1) (e : Fin ne) :
    out.val.scores[e] ≤ (2 * N) ^ 274 := by
  obtain ⟨C, hC, hB⟩ := exists_integral_scale
  have hs := certified_multiplier_size_le C 274 hC hB w out hN hh e
  rw [Nat.size_pow] at hs
  omega

/-- Each score multiplier in the returned root array uses at most `(2 * N) ^ 274 + 1`
binary digits, including on a history which cannot arise from any hidden assignment. -/
theorem run_score_multiplier_bits (R : ℕ) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts) (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (hN : 0 < N)
    (reply : List (Query N × Bool) → Query N → Bool) (history : List (Query N × Bool))
    (e : Fin ne) :
    Nat.size (2 ^ ((run R experts solve w hw).run reply history).val.scores[e]) ≤
      (2 * N) ^ 274 + 1 := by
  obtain ⟨C, hC, hB⟩ := exists_integral_scale
  exact run_multiplier_size_le R C 274 hC hB experts solve w hw hN reply history e

end Size

section Complexity

open States.Mass Moment Finset

variable {N ne r l : ℕ}

/-- The true recursive query bound, before specializing the branch factor. -/
theorem queryBound_le (N r k l : ℕ) :
    queryBound N r k l ≤ N * 2 ^ l * (6 * r + 1) ^ k :=
  queryRec_le _ _ _ (fun _ => rfl) (fun _ _ => le_rfl) _ _

private theorem queryBound_at_base (N r d k : ℕ) (hb : (6 * r + 1) ^ d ≤ (2 * (N + 1)) ^ k) :
    queryBound N r d 0 ≤ (2 * (N + 1)) ^ (k + 1) := by
  calc
    _ ≤ N * (6 * r + 1) ^ d := by simpa only [pow_zero, mul_one] using queryBound_le N r d 0
    _ ≤ (2 * (N + 1)) * (2 * (N + 1)) ^ k := Nat.mul_le_mul (by omega) hb
    _ = _ := by rw [pow_succ, Nat.mul_comm]

/-- Polynomial bound `(2 * (N + 1)) ^ 605` on the root query count recurrence `queryBound`. -/
theorem queryBound_polynomial (N : ℕ) :
    queryBound N probes (depth N) 0 ≤ (2 * (N + 1)) ^ 605 :=
  (queryBound_at_base N probes (depth N) 604 (probeBranchPow_le N)).trans_eq
    (congrArg (fun k : ℕ => (2 * (N + 1)) ^ k) (show 604 + 1 = 605 from rfl))

/-- Fixed-degree polynomial bound on the worst-case oracle query height of `run`. -/
theorem run_height_polynomial (R : ℕ) (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) :
    (run R experts solve w hw).height ≤ (2 * (N + 1)) ^ 605 :=
  (run_height_le ..).trans (queryBound_polynomial N)

/-- If every child probe log has length at most `K`, then `nodeLog` has length at most
`2 * r * (K + 1)`. -/
theorem nodeLog_length_le (history : History N) (xs : Fin (2 * r) → Call N ne r l) (K : ℕ)
    (h : ∀ i, (xs i).child.log.length ≤ K) : (nodeLog history xs).length ≤ 2 * r * (K + 1) := by
  unfold nodeLog
  rw [← List.flatMap_id]
  refine (List.length_flatMap_le (k := K + 1) ?_).trans (by simp)
  intro list hl
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
  split
  · exact Nat.succ_le_succ (h i)
  · exact (h i).trans (Nat.le_succ K)

/-- A child probe-log length bound propagates through one call of `executeStep`. -/
theorem executeStep_childLog_le (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (history : History N)
    (path : States.Path (Fin N) (Vertex N l))
    (child : (y : Prices N l) → (dw : Weights ne) → (∀ e, 0 ≤ dw e) →
      Computation N (Certified (N := N) (r := r) (l := l + 1) dw)) (K : ℕ)
    (hc : ∀ y dw hdw,
      Computation.AllOutputs (fun ch => ch.val.log.length ≤ K) (child y dw hdw))
    (j : ℕ) (xs : Fin j → Call N ne r l) :
    Computation.AllOutputs (fun c => c.val.child.log.length ≤ K)
      (executeStep experts solve w hw history path child j xs) :=
  executeStep_all_child (P := fun o => o.log.length ≤ K) experts solve w hw history path child
    hc j xs

/-- Every possible execution branch of `execute` produces a probe log of length at most
`probeLogBound r fuel`. -/
theorem execute_log_length (r R : ℕ) (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (fuel l : ℕ) (path : States.Path (Fin N) (Vertex N l)) (history : History N)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) :
    Computation.AllOutputs (fun out => out.val.log.length ≤ probeLogBound r fuel)
      (execute r R experts solve fuel l path history w hw) :=
  execute_allOutputs_induct r R experts solve
    (fun f {_} o => o.log.length ≤ probeLogBound r f)
    (fun _ => le_rfl) (fun history _ s hs => nodeLog_length_le history s.val _ hs)
    fuel l path history w hw

/-- Running `execute` against any reply oracle produces at most `probeLogBound r fuel` probes. -/
theorem execute_result_log_length (r R : ℕ) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts) (fuel l : ℕ) (path : States.Path (Fin N) (Vertex N l))
    (history : History N) (w : Weights ne) (hw : ∀ e, 0 ≤ w e)
    (reply : List (Query N × Bool) → Query N → Bool) (transcript : List (Query N × Bool)) :
    ((execute r R experts solve fuel l path history w hw).run reply transcript).val.log.length ≤
      probeLogBound r fuel :=
  Computation.AllOutputs.run (P := fun o : Certified (N := N) (r := r) (l := l) w =>
    o.val.log.length ≤ probeLogBound r fuel)
    (execute_log_length r R experts solve fuel l path history w hw) reply transcript

/-- Fixed-degree polynomial bound on the length of the probe log emitted by `run`. -/
theorem run_log_length_polynomial (R : ℕ) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts) (w : Weights ne) (hw : ∀ e, 0 ≤ w e)
    (reply : List (Query N × Bool) → Query N → Bool) (h : List (Query N × Bool)) :
    ((run R experts solve w hw).run reply h).val.log.length ≤ (2 * (N + 1)) ^ 604 := by
  unfold run
  exact Nat.le_trans (execute_result_log_length probes R experts solve (depth N) 0 .root
    (fun _ _ => 0) w hw reply h) (probeLogBound_polynomial N)

/-- Every reachable output of `run` emits at most `(2 * (N + 1)) ^ 604` probe records. -/
theorem run_reaches_log_length {R H : ℕ} {anchor : Fin N} (hidden : Hidden N H anchor)
    (experts : Fin ne → Expert N) (solve : MarketSolver experts) (w : Weights ne)
    (hw : ∀ e, 0 ≤ w e) (out : Certified (N := N) (r := probes) (l := 0) w)
    (hr : Computation.Reaches hidden (run R experts solve w hw) out) :
    out.val.log.length ≤ (2 * (N + 1)) ^ 604 :=
  ((execute_log_length probes R experts solve (depth N) 0 .root
    (fun _ _ => 0) w hw).reaches hidden hr).trans (probeLogBound_polynomial N)

/-- The recursive probe-log bound fits within the Section 7 per-trial `probeBudget N`. -/
theorem probeLogBound_le_probeBudget (N : ℕ) (hN : 0 < N) :
    probeLogBound probes (depth N) ≤ Learning.Pool.probeBudget N := by
  change probeLogBound probes (depth N) ≤ probes * (2 * N) ^ 602
  have hlast (x : ℕ) : x ≤ probes * x := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right x probes_pos
  exact (probeLogBound_le_nodeCount probes (depth N)).trans
    ((Complexity.trial_nodes_le N hN).trans (hlast _))

/-- Every reachable output of `run` stays within `Learning.Pool.probeBudget N`. -/
theorem run_reaches_probeBudget {R H : ℕ} {anchor : Fin N} (hidden : Hidden N H anchor)
    (experts : Fin ne → Expert N) (solve : MarketSolver experts) (w : Weights ne)
    (hw : ∀ e, 0 ≤ w e) (out : Certified (N := N) (r := probes) (l := 0) w)
    (hr : Computation.Reaches hidden (run R experts solve w hw) out) :
    out.val.log.length ≤ Learning.Pool.probeBudget N :=
  ((execute_log_length probes R experts solve (depth N) 0 .root
    (fun _ _ => 0) w hw).reaches hidden hr).trans
    (probeLogBound_le_probeBudget N (Nat.zero_lt_of_lt anchor.isLt))

end Complexity

end TrialExecution

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame
