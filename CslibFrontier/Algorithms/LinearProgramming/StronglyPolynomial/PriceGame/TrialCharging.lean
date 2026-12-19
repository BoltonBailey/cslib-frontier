/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.ChargingTransfer
public import CslibFrontier.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame.TrialExecution
public import CslibFrontier.Init
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Executed Trial Charging, Market-Allocation Probes, and Root Failure Bounds

This module connects the recursive price-game trial execution (`TrialExecution`) to the Section 6
charging framework (`ChargingProbes`, `ChargingTransfer`) of [OpenAI2026StronglyPolynomialLP]:

1. Deeper child-state weight transfer on the active subtype (`Charging.active_pivot_cap`,
   `Charging.deepChildWeight_transfer`) and the failed-node charging step on a finite game state
   (`Charging.callBaseline`, `Charging.chargeSigma`, `Charging.charge_state_node`).
2. Logged feature-comparison preservation (`TrialExecution.LoggedComparisons`) and reachability
   decomposition for executed schedules (`TrialExecution.priorMedian`,
   `TrialExecution.executeStep_probe_reaches`, `TrialExecution.executeStep_final_reaches`,
   `TrialExecution.execute_node_reaches`, `TrialExecution.scheduleChild`,
   `TrialExecution.reached_child`, `TrialExecution.reached_probe_feedback`,
   `TrialExecution.reached_final_baseline`).
3. Market-clearing probe allocations and recorded-event gain charging
   (`Charging.slotValue`, `Charging.marketSlot`, `Charging.preserves_option_rankings`,
   `Charging.marketProbeAllocation`, `Charging.selectedMarketAllocation`,
   `Charging.selectedMarket_gain`, `Charging.recordedMarket`, `Charging.recorded_probe_test`,
   `Charging.recorded_state_allocation`).
4. Alignment of materialized node scores and charging averages (`TrialExecution.groupedIndex`,
   `TrialExecution.paper_sigma_eq`, `TrialExecution.nodeScores_local`,
   `TrialExecution.nodeScores_deeper`, `TrialExecution.assembled_score_eq_charge`,
   `TrialExecution.chargeProbes`, `TrialExecution.chargeChildren`,
   `TrialExecution.reached_callBaseline`, `TrialExecution.reached_assembled_prices`).
5. Structural execution induction (`TrialExecution.nextCall`, `TrialExecution.execute_induct`) and
   unconditional failure/wrong-vote charging for executed trials
   (`TrialExecution.execute_charge_odd`, `TrialExecution.run_failure_charge`,
   `TrialExecution.run_wrong_vote_charge`, `TrialExecution.run_wrong_vote_skeleton_charge`).

## Main definitions

Inside `Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame`:

* `Charging.callBaseline`, `Charging.chargeSigma`, `Charging.slotValue`, `Charging.marketSlot`,
  `Charging.marketProbeAllocation`, `Charging.historyShift`,
  `Charging.selectedMarketAllocation`, `Charging.recordedMarket`:
  probe/final baseline pairing, charging threshold, and market-derived local-expert allocations.
* `TrialExecution.LoggedComparisons`, `TrialExecution.priorMedian`,
  `TrialExecution.scheduleChild`, `TrialExecution.groupedIndex`, `TrialExecution.chargeProbes`,
  `TrialExecution.chargeChildren`, `TrialExecution.nextCall`:
  logged comparison agreement, schedule decomposition helpers, and charging-group indexing.

## Main results

* `Charging.deepChildWeight_transfer`, `Charging.charge_state_node`:
  active-subtype transfer and the Section 6.2 inductive charging step on a finite game state.
* `Charging.preserves_option_rankings`, `Charging.selectedMarket_gain`,
  `Charging.recorded_probe_test`, `Charging.recorded_state_allocation`:
  transport of market-clearing optimality along logged feature comparisons to exact probe gains.
* `TrialExecution.nodeScores_local`, `TrialExecution.nodeScores_deeper`,
  `TrialExecution.assembled_score_eq_charge`, `TrialExecution.execute_induct`:
  exact score-average matching and structural induction over reachable recursive executions.
* `TrialExecution.execute_charge_odd`, `TrialExecution.run_failure_charge`,
  `TrialExecution.run_wrong_vote_charge`, `TrialExecution.run_wrong_vote_skeleton_charge`:
  unit root-weight and root-skeleton score charges for any failed or wrong-voting executed trial.

## References

* [OpenAI, *Strongly polynomial linear programming*][OpenAI2026StronglyPolynomialLP],
  Sections 6 and 7
* Adapted from `openai/math` at revision `d8a83e95f2784780115951f4e26343f0de305676`,
  modules `OAI.Optimization.LinearProgramming.PriceGame.{ChargingDeep,ChargingState}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{TrialComparisons,TrialExecutionReaches}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{TrialExecutionChildren,ChargingExpertsAllocation}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{StatesChargingScores,ChargingRecordedAllocation}`,
  `OAI.Optimization.LinearProgramming.PriceGame.{TrialExecutionChargeView,TrialExecutionInduction}`,
  and `OAI.Optimization.LinearProgramming.PriceGame.TrialExecutionCharge`
-/

public section

namespace Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame

/-! ## Deeper child-state weight transfer and finite-state charging step -/

namespace Charging

section Deep

open Finset

/-- A child state's probability distribution induces a distribution on ambient pivots from its
active vertices. An absent or inactive pivot receives no mass. -/
theorem active_pivot_cap {V : Type*} [DecidableEq V] (S : Finset V)
    (m : V → ℚ) (μ : Option S → ℚ) (hμ : ∀ i : S, μ (some i) ≤ 32 * m i) (i : V) :
    (∑ o : Option S, if o.map Subtype.val = some i then μ o else 0) ≤
      32 * maskedMass S m i := by
  classical
  rw [Fintype.sum_option]
  simp only [Option.map_none, reduceCtorEq, ↓reduceIte, zero_add, Option.map_some,
    Option.some.injEq]
  by_cases hi : i ∈ S
  · let j : S := ⟨i, hi⟩
    have hf (z : S) : z.val = i ↔ z = j :=
      ⟨fun hz => Subtype.ext (show z.val = j.val from hz), fun hz => congrArg Subtype.val hz⟩
    simp only [hf, sum_ite_eq', mem_univ, ↓reduceIte, maskedMass, hi]
    exact hμ j
  · have hn (z : S) : z.val ≠ i := fun hz => hi (hz ▸ z.property)
    simp [hn, maskedMass, hi]

/-- Pointwise transfer in the precise form needed by the failed-trial induction:
the probability is on `Option S`; skeletons and child prices are ambient. -/
theorem deepChildWeight_transfer {V : Type*} [DecidableEq V] {d L : ℕ}
    (h : Bool) (S : Finset V) (m : V → ℚ) (hm : ∀ i, 0 ≤ m i)
    (U : Option S → Finset V) (hU : ∀ o, U o ⊆ S)
    (μ : Option S → ℚ) (hμ : ∀ o, 0 ≤ μ o) (hsum : ∑ o, μ o = 1)
    (hcap : ∀ i : S, μ (some i) ≤ 32 * m i) (a : DeeperSkeleton V d L) :
    weighted μ (fun o => childDeeperWeight (transitionMass h S (U o) m) (o.map Subtype.val) a) ≤
      8 * 16 ^ (d + 1) * deeperWeight (maskedMass S m) a := by
  obtain ⟨_, x, ρ⟩ := a
  exact reindexedWeight_transfer μ hμ hsum h S U hU m hm (fun o => o.map Subtype.val)
    (active_pivot_cap S m μ hcap) x ρ

end Deep

section State

open Finset States States.Mass

/-- Every final call uses the same coordinatewise median of the first group. -/
@[expose] def callBaseline {k : ℕ} {I : Type*} (probe : Calls k → I → ℚ) :
    Sum (Calls k) (Calls k) → I → ℚ :=
  Sum.elim probe (fun _ i => oddMedian fun b => probe b i)

/-- The exact source threshold from `d₀ = 64` and `δ = 1 / 16`. -/
@[expose] def chargeSigma : ℚ := (1 / 16 : ℚ) / (32 * (8 / (1 / 16 : ℚ) ^ 65))

/-- Section 6.2 at a nonleaf. The induction hypothesis is required only for actual possible
successors whose shared child prices fail. The indicated local and deeper score formulas identify
the integers returned by the public trial. For the probes, both the maximizing allocation and the
designated oracle replies are those at that call's baseline. -/
theorem charge_state_node {N R l fuel k : ℕ} {anchor : Fin N} {E : Type*} [DecidableEq E]
    [Fintype E] {h : Hidden N R anchor} {history : History N}
    {path : Path (Fin N) (Vertex N l)} {s : FiniteState N l}
    (p : Possible h history path s) (bound : l + (fuel + 1) ≤ depth N)
    (sel : Skeleton N → E) (probe : Calls k → Vertex N l → ℚ)
    (childPrices : Sum (Calls k) (Calls k) → Vertex N (l + 1) → ℚ)
    (labels : Calls k → Vertex N l → Bool)
    (reads : ∀ b,
      Computation.Reaches h (feedbackAll path (probe b) (childPrices (.inl b))) (labels b))
    (alloc : ∀ b, ProbeAllocation 64 (fun i : s.active => s.surplus h history (probe b) i))
    (parentScore : E → ℚ) (childScore : Sum (Calls k) (Calls k) → E → ℚ)
    (hchildNonneg : ∀ b e, 0 ≤ childScore b e)
    (localScore : ∀ x : Fin 64 → s.active,
      parentScore (sel (localSkeleton h.positive s.pivot (by omega : l < depth N)
        (fun j => x j))) =
        (roundCharge chargeSigma (weighted (uniform k) (fun b => probeGain (alloc b)
          (fun i => if labels b i = h.positive then 1 else -1) x)) : ℚ))
    (deepScore : ∀ a : DeeperSkeleton (Vertex N l) 64 fuel,
      let id := sel (absoluteSkeleton h.positive s.pivot bound ⟨a.1.succ, a.2⟩)
      parentScore id = (roundCharge chargeSigma
        (weighted (childWeights (uniform k)) (fun b => childScore b id)) : ℚ))
    (childIH : ∀ b (o : Option (Vertex N l)),
      let y := callBaseline probe b
      let next := s.child h history y o
      Possible h (k := l + 1) (history.push l y) (.extend path y (vertexDecidableEq N l)) next →
      ¬next.wins h (history.push l y) (childPrices b) →
      1 ≤ weighted (stateWeight h next (by omega : l + 1 + fuel ≤ depth N) sel) (childScore b))
    (failure : ¬s.wins h history (fun i => oddMedian (fun b =>
      parentPrices (callBaseline probe (.inr b)) (childPrices (.inr b)) i))) :
    1 ≤ weighted (stateWeight h s bound sel) parentScore := by
  classical
  let m := weight N l h.positive
  let activeMass := fun i : s.active => m i
  let y := callBaseline probe
  let w := deeperWeight (arity := 64) (levels := fuel) (s.ambientMass h)
  let wc := fun b (o : Option s.active) => childDeeperWeight (arity := 64) (levels := fuel)
    ((s.child h history (y b) (o.map Subtype.val)).ambientMass h) (o.map Subtype.val)
  have hm := weight_nonneg N l h.positive
  have hwm := maskedMass_nonneg s.active m hm
  have hresult := trial_charge_of_child_states (F := DeeperSkeleton (Vertex N l) 64 fuel)
    h.positive activeMass (fun i : s.active => s.priceThreshold h history i) (fun b i => probe b i)
    (fun b i => parentPrices (y (.inr b)) (childPrices (.inr b)) i)
    (fun b i => s.surplus h history (y b) i) (fun b i => if labels b i = h.positive then 1 else -1)
    alloc (fun b => s.testPass h history (y b) (childPrices b)) w wc
    (fun b => deeperScores (stateScores h s bound sel (childScore b))) (fun i => hm i)
    ((s.sum_on_active h).trans_le p.mass_le) ((s.sum_on_active h).trans_gt p.mass_pos)
    (deeperWeight_nonneg _ hwm)
    (sum_deeperWeight_le_one _ hwm ((sum_maskedMass s.active m).trans_le p.mass_le) 64 fuel)
    (fun b _ => hchildNonneg b _) (fun _ _ => by split <;> norm_num)
    (fun b => s.positiveMass_eq_violatedMass h history (probe b))
    (fun b => s.positiveMass_eq_violatedMass h history (y (.inr b)))
    (fun b => p.probeTest_of_feedbackAll (probe b) (childPrices (.inl b)) (labels b)
      (reads b) (alloc b))
    ((s.fails_iff_exists_miss h history (fun i => oddMedian fun b =>
      parentPrices (y (.inr b)) (childPrices (.inr b)) i)).mp failure)
    (fun b hb i => s.inherited_pass_mapped h history (y (.inr b)) (childPrices (.inr b)) hb i) ?_ ?_
  · rw [weighted, stateWeight_scores]
    change 1 ≤ scoreMass (maskedMass s.active m) (stateScores h s bound sel parentScore)
    rw [scoreMass_split_sums s.active m hm]
    refine hresult.trans_eq (congrArg₂ (· + ·) ?_ ?_)
    · refine sum_congr rfl fun x _ => ?_
      have heq := absoluteSkeleton_local (levels := fuel) h.positive s.pivot bound
        (localTuple fun j : Fin 64 => (x j : Vertex N l))
      exact congrArg (fun z : ℚ =>
          (∑ i, activeMass i) ^ 64 / 4 * tupleDistribution activeMass x * z)
        ((localScore x).symm.trans (congrArg (fun a => parentScore (sel a)) heq.symm))
    · exact sum_congr rfl fun a _ => congrArg (fun z : ℚ => w a * z) (deepScore a).symm
  · intro b μ hμ hμsum hcap _ e
    have hcmp := deepChildWeight_transfer h.positive s.active m hm
      (fun o => s.strictSet h history (y b) (o.map Subtype.val)) (fun _ => s.strictSet_subset ..)
      μ hμ hμsum hcap e
    simp only [wc, FiniteState.child_ambientMass]
    rw [show (8 : ℚ) / (1 / 16 : ℚ) ^ 65 = 8 * 16 ^ (64 + 1) by
      rw [one_div, inv_pow, div_inv_eq_mul]]
    exact hcmp
  · intro b o hadm hfail
    obtain ⟨pnext, hn⟩ :=
      p.failed_child (by omega : l < depth N) (y b) (childPrices b) o hadm hfail
    have ih := childIH b (o.map Subtype.val) pnext hn
    rw [weighted, stateWeight_scores] at ih
    have eq := sum_childDeeperWeight_scores
      ((s.child h history (y b) (o.map Subtype.val)).ambientMass h) (o.map Subtype.val)
      (stateScores h s bound sel (childScore b))
    rw [child_stateScores h s bound sel (childScore b) history (y b)] at eq
    exact ih.trans_eq eq.symm

end State

end Charging

/-! ## Logged comparisons and reachability decomposition for trial schedules -/

namespace TrialExecution

section Comparisons

open States

variable {N ne R : ℕ} {anchor : Fin N}

/-- The selected experts agree with the hidden costs at every comparison actually made by the
current trial. Comparisons outside the trial's log impose no restriction. -/
@[expose] def LoggedComparisons (h : Hidden N R anchor) (experts : Fin ne → Expert N)
    (sel : Skeleton N → Fin ne) (ps : List (Probe N)) : Prop :=
  ∀ p ∈ ps, ∀ sk, sk.positive = h.positive → ∀ t ∈ sk.testsAt p,
    compare (featureValue (experts (sel sk)).raw t.feature) t.threshold =
      compare (featureValue (priority h) t.feature) t.threshold

/-- Restricting the probe log to a sublist preserves `LoggedComparisons`. -/
theorem LoggedComparisons.mono {h : Hidden N R anchor} {experts : Fin ne → Expert N}
    {sel : Skeleton N → Fin ne} {smaller larger : List (Probe N)}
    (keeps : LoggedComparisons h experts sel larger) (sub : ∀ p ∈ smaller, p ∈ larger) :
    LoggedComparisons h experts sel smaller :=
  fun p hp => keeps p (sub p hp)

end Comparisons

section Reaches

open States.Mass Moment

variable {N ne r l bound : ℕ} {anchor : Fin N}

/-- The common baseline used by every final call selects the coordinatewise median of the
original first group of market quotes. -/
@[expose] def priorMedian {j : ℕ} (xs : Fin j → Call N ne r l) (hj : r ≤ j) : Prices N l :=
  fun i => median fun t : Fin r => (xs ⟨t.val, lt_of_lt_of_le t.isLt hj⟩).data.baseline i

/-- Reaching a first-group probe step recovers the child execution, designated feedback run,
market baseline, and parent-mapped prices. -/
theorem executeStep_probe_reaches (hidden : Hidden N bound anchor) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts) (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (history : History N)
    (path : States.Path (Fin N) (Vertex N l))
    (child : (y : Prices N l) → (dw : Weights ne) → (∀ e, 0 ≤ dw e) →
      Computation N (Certified (N := N) (r := r) (l := l + 1) dw))
    (j : ℕ) (xs : Fin j → Call N ne r l) (hj : j < r)
    (c : {c // StepOK experts w xs c})
    (hr : Computation.Reaches hidden (executeStep experts solve w hw history path child j xs) c) :
    let A := solve l history (incomingLocal experts w xs) (incomingLocal_nonneg experts w hw xs)
    ∃ ch : Certified (N := N) (r := r) (l := l + 1) (incomingDeep experts w xs),
      Computation.Reaches hidden (child A.prices (incomingDeep experts w xs)
        (incomingDeep_nonneg experts w hw xs)) ch ∧ c.val.child = ch.val ∧
      Computation.Reaches hidden (States.feedbackAll path A.prices ch.val.prices)
        c.val.data.labels ∧
      c.val.data.baseline = A.prices ∧
      c.val.data.mapped = States.parentPrices A.prices ch.val.prices ∧
      c.val.data.childPrices = ch.val.prices := by
  dsimp only
  simp only [executeStep, dite_eq_left hj, Computation.reaches_bind_iff] at hr
  obtain ⟨ch, hch, hz⟩ := hr
  obtain ⟨_, hret, rfl⟩ := (Computation.reaches_map_iff _ _ _ _).mp hz
  exact ⟨ch, hch, rfl, hret, rfl, rfl, rfl⟩

/-- Reaching a second-group final step recovers the child execution at `priorMedian` and the
parent-mapped prices. -/
theorem executeStep_final_reaches (hidden : Hidden N bound anchor) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts) (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (history : History N)
    (path : States.Path (Fin N) (Vertex N l))
    (child : (y : Prices N l) → (dw : Weights ne) → (∀ e, 0 ≤ dw e) →
      Computation N (Certified (N := N) (r := r) (l := l + 1) dw))
    (j : ℕ) (xs : Fin j → Call N ne r l) (hj : r ≤ j)
    (c : {c // StepOK experts w xs c})
    (hr : Computation.Reaches hidden (executeStep experts solve w hw history path child j xs) c) :
    ∃ ch : Certified (N := N) (r := r) (l := l + 1) (incomingDeep experts w xs),
      Computation.Reaches hidden (child (priorMedian xs hj) (incomingDeep experts w xs)
        (incomingDeep_nonneg experts w hw xs)) ch ∧ c.val.child = ch.val ∧
      c.val.data.baseline = priorMedian xs hj ∧
      c.val.data.mapped = States.parentPrices (priorMedian xs hj) ch.val.prices ∧
      c.val.data.childPrices = ch.val.prices := by
  simp only [executeStep, dite_eq_right (not_lt_of_ge hj)] at hr
  obtain ⟨ch, hch, rfl⟩ := (Computation.reaches_map_iff _ _ _ _).mp hr
  exact ⟨ch, hch, rfl, rfl, rfl, rfl⟩

/-- Reaching a non-leaf call to `execute` decomposes into an assembled `NodeRun` whose `2 * r`
steps are individually reachable. -/
theorem execute_node_reaches (hidden : Hidden N bound anchor)
    (r R : ℕ) (experts : Fin ne → Expert N) (solve : MarketSolver experts) (fuel l : ℕ)
    (path : States.Path (Fin N) (Vertex N l)) (history : History N)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (out : Certified (N := N) (r := r) (l := l) w)
    (hr : Computation.Reaches hidden
      (execute r R experts solve (fuel + 1) l path history w hw) out) :
    ∃ s : NodeRun experts w r l, out = assemble experts history w s ∧
      ∀ j : Fin (2 * r), Computation.Reaches hidden
        (executeStep experts solve w hw history path
          (fun y dw hdw => execute r R experts solve fuel (l + 1)
            (.extend path y (vertexDecidableEq N l)) (history.push l y) dw hdw)
          j («prefix» s.val j))
        ⟨s.val j, s.property j⟩ := by
  rw [execute, Computation.reaches_map_iff] at hr
  obtain ⟨s, hs, rfl⟩ := hr
  exact ⟨s, rfl, (runSchedule_reaches_iff _ _ _ _ _).mp hs⟩

end Reaches

section Children

open States.Mass Moment

variable {N ne r l : ℕ}

/-- The actual child output at the incoming weights certified by its prefix. -/
@[expose] def scheduleChild (experts : Fin ne → Expert N) (w : Weights ne)
    (s : NodeRun experts w r l) (j : Fin (2 * r)) :
    Certified (N := N) (r := r) (l := l + 1) (incomingDeep experts w («prefix» s.val j)) :=
  ⟨(s.val j).child, (s.property j).admissible⟩

/-- Both branches are run by the same continuation at their stored baseline and incoming weights. -/
theorem reached_child {R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (experts : Fin ne → Expert N) (solve : MarketSolver experts) (w : Weights ne)
    (hw : ∀ e, 0 ≤ w e) (history : History N) (path : States.Path (Fin N) (Vertex N l))
    (child : (y : Prices N l) → (dw : Weights ne) → (∀ e, 0 ≤ dw e) →
      Computation N (Certified (N := N) (r := r) (l := l + 1) dw))
    (s : NodeRun experts w r l) (j : Fin (2 * r))
    (hj : Computation.Reaches h
      (executeStep experts solve w hw history path child j («prefix» s.val j))
        ⟨s.val j, s.property j⟩) :
    let xs := «prefix» s.val j
    Computation.Reaches h (child (s.val j).data.baseline (incomingDeep experts w xs)
      (incomingDeep_nonneg experts w hw xs)) (scheduleChild experts w s j) ∧
    (s.val j).data.childPrices = (s.val j).child.prices ∧
    (s.val j).data.mapped =
      States.parentPrices (s.val j).data.baseline (s.val j).child.prices := by
  intro xs
  by_cases hp : j.val < r
  · obtain ⟨ch, hch, hs, _, hb, hm, hc⟩ :=
      executeStep_probe_reaches h experts solve w hw history path child j xs hp _ hj
    have hchild : scheduleChild experts w s j = ch := Subtype.ext hs
    refine ⟨?_, hc.trans (congrArg Output.prices hs.symm), ?_⟩
    · rw [hchild, hb]
      exact hch
    · rw [hb, hs]
      exact hm
  · obtain ⟨ch, hch, hs, hb, hm, hc⟩ :=
      executeStep_final_reaches h experts solve w hw history path child j xs
        (le_of_not_gt hp) _ hj
    have hchild : scheduleChild experts w s j = ch := Subtype.ext hs
    refine ⟨?_, hc.trans (congrArg Output.prices hs.symm), ?_⟩
    · rw [hchild, hb]
      exact hch
    · rw [hb, hs]
      exact hm

/-- Reaching a first-group probe step witnesses reachability of its `States.feedbackAll` call. -/
theorem reached_probe_feedback {R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (experts : Fin ne → Expert N) (solve : MarketSolver experts) (w : Weights ne)
    (hw : ∀ e, 0 ≤ w e) (history : History N) (path : States.Path (Fin N) (Vertex N l))
    (child : (y : Prices N l) → (dw : Weights ne) → (∀ e, 0 ≤ dw e) →
      Computation N (Certified (N := N) (r := r) (l := l + 1) dw))
    (s : NodeRun experts w r l) (j : Fin r)
    (hj : Computation.Reaches h
      (executeStep experts solve w hw history path child (probeIndex j)
        («prefix» s.val (probeIndex j)))
      ⟨s.val (probeIndex j), s.property (probeIndex j)⟩) :
    let c := s.val (probeIndex j)
    Computation.Reaches h
      (States.feedbackAll path c.data.baseline c.child.prices) c.data.labels := by
  dsimp only
  obtain ⟨ch, _, hs, hfb, hb, _, _⟩ := executeStep_probe_reaches h experts solve w hw history path
    child (probeIndex j) («prefix» s.val (probeIndex j)) j.isLt _ hj
  change Computation.Reaches h (States.feedbackAll path (s.val (probeIndex j)).data.baseline
    (s.val (probeIndex j)).child.prices) _
  rw [hb, hs]
  exact hfb

/-- At any final-group index, `priorMedian` evaluates the coordinatewise median of all probe-group
baselines. -/
theorem priorMedian_finalIndex (xs : Fin (2 * r) → Call N ne r l) (b : Fin r) :
    priorMedian («prefix» xs (finalIndex b)) (Nat.le_add_right r b.val) =
      fun i => median fun t : Fin r => (xs (probeIndex t)).data.baseline i := rfl

/-- Every reachable second-group final call uses the coordinatewise median of the first-group
baselines. -/
theorem reached_final_baseline {R : ℕ} {anchor : Fin N} (h : Hidden N R anchor)
    (experts : Fin ne → Expert N) (solve : MarketSolver experts) (w : Weights ne)
    (hw : ∀ e, 0 ≤ w e) (history : History N) (path : States.Path (Fin N) (Vertex N l))
    (child : (y : Prices N l) → (dw : Weights ne) → (∀ e, 0 ≤ dw e) →
      Computation N (Certified (N := N) (r := r) (l := l + 1) dw))
    (s : NodeRun experts w r l) (b : Fin r)
    (hj : Computation.Reaches h
      (executeStep experts solve w hw history path child (finalIndex b)
        («prefix» s.val (finalIndex b)))
      ⟨s.val (finalIndex b), s.property (finalIndex b)⟩) :
    (s.val (finalIndex b)).data.baseline =
      fun i => median fun t : Fin r => (s.val (probeIndex t)).data.baseline i := by
  obtain ⟨_, _, _, hb, _, _⟩ := executeStep_final_reaches h experts solve w hw history path
    child (finalIndex b) («prefix» s.val (finalIndex b)) (Nat.le_add_right r b.val) _ hj
  exact hb.trans (priorMedian_finalIndex s.val b)

end Children

end TrialExecution

/-! ## Market allocations of selected local experts -/

namespace Charging

section ExpertsAllocation

open Finset States.Mass TrialExecution

/-- Score of a tuple option, with zero for the outside option. -/
@[expose] def slotValue (score : Fin 64 → ℚ) : Option (Fin 64) → ℚ
  | none => 0
  | some j => score j

private theorem outside_mem {N : ℕ} (s : Skeleton N) (hist : History N)
    (y : Vertex N s.level → ℚ) (j : Fin 64) :
    s.outsideTest hist y j ∈ s.testsAt ⟨s.level, y, hist⟩ := by
  simp only [Skeleton.testsAt, ↓reduceDIte]
  exact List.mem_flatten.mpr ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, List.mem_cons_self⟩

private theorem pair_mem {N : ℕ} (s : Skeleton N) (hist : History N)
    (y : Vertex N s.level → ℚ) (j k : Fin 64) :
    s.pairTest y j k ∈ s.testsAt ⟨s.level, y, hist⟩ := by
  simp only [Skeleton.testsAt, ↓reduceDIte]
  exact List.mem_flatten.mpr
    ⟨_, List.mem_ofFn.mpr ⟨j, rfl⟩, List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨k, rfl⟩)⟩

/-- Agreement of the three-way comparisons on the probe's actual emitted tests preserves all weak
rankings of the 64 slots and the outside option, including ties. -/
theorem preserves_option_rankings {N : ℕ} (s : Skeleton N) (raw truth : Fin N → ℚ)
    (hist : History N) (y : Vertex N s.level → ℚ)
    (keeps : ∀ t ∈ s.testsAt ⟨s.level, y, hist⟩,
      compare (featureValue raw t.feature) t.threshold =
      compare (featureValue truth t.feature) t.threshold) :
    ∀ a b : Option (Fin 64),
      slotValue ((⟨s, raw⟩ : Expert N).utility hist y) a ≤
      slotValue ((⟨s, raw⟩ : Expert N).utility hist y) b →
      slotValue ((⟨s, truth⟩ : Expert N).utility hist y) a ≤
      slotValue ((⟨s, truth⟩ : Expert N).utility hist y) b := by
  have le_test {test : Test N} (ht : test ∈ s.testsAt ⟨s.level, y, hist⟩) :
      featureValue raw test.feature ≤ test.threshold ↔
        featureValue truth test.feature ≤ test.threshold := by
    rw [← compare_le_iff_le, keeps test ht, compare_le_iff_le]
  have ge_test {test : Test N} (ht : test ∈ s.testsAt ⟨s.level, y, hist⟩) :
      test.threshold ≤ featureValue raw test.feature ↔
        test.threshold ≤ featureValue truth test.feature := by
    rw [← compare_ge_iff_ge, keeps test ht, compare_ge_iff_ge]
  rintro (_ | j) (_ | k) h
  · exact le_rfl
  · change 0 ≤ (⟨s, raw⟩ : Expert N).utility hist y k at h
    change 0 ≤ (⟨s, truth⟩ : Expert N).utility hist y k
    rw [Skeleton.outsideTest_difference] at h ⊢
    exact sub_nonneg.mpr ((ge_test (outside_mem s hist y k)).mp (sub_nonneg.mp h))
  · change (⟨s, raw⟩ : Expert N).utility hist y j ≤ 0 at h
    change (⟨s, truth⟩ : Expert N).utility hist y j ≤ 0
    rw [Skeleton.outsideTest_difference] at h ⊢
    exact sub_nonpos.mpr ((le_test (outside_mem s hist y j)).mp (sub_nonpos.mp h))
  · have diff := sub_nonpos.mpr h
    change (⟨s, raw⟩ : Expert N).utility hist y j -
      (⟨s, raw⟩ : Expert N).utility hist y k ≤ 0 at diff
    change (⟨s, truth⟩ : Expert N).utility hist y j ≤ (⟨s, truth⟩ : Expert N).utility hist y k
    apply sub_nonpos.mp
    rw [Skeleton.pairTest_difference] at diff ⊢
    exact sub_nonpos.mpr ((le_test (pair_mem s hist y j k)).mp (sub_nonpos.mp diff))

private theorem sum_over_embedding {V G : Type*} [Fintype V] [Fintype G]
    (v : V ↪ G) (f : G → ℚ) (hz : ∀ i, (∀ j, v j ≠ i) → f i = 0) :
    ∑ j, f (v j) = ∑ i, f i := by
  classical
  rw [← sum_map]
  apply sum_subset (subset_univ _)
  intro i _ hi
  apply hz i
  intro j hj
  exact hi (mem_map.mpr ⟨j, mem_univ _, hj⟩)

variable {V : Type*} [Fintype V] {N ne l : ℕ} {experts : Fin ne → Expert N}
  {hist : History N} {L : Weights ne}

/-- Market score of a tuple slot option, evaluating the outside option at `none`. -/
@[expose] def marketSlot (M : MarketAnswer experts l hist L) (row : Fin ne)
    (g : Fin 64 → Vertex N l) (o : Option (Fin 64)) : ℚ :=
  Market.score (fun e => (experts e).skeleton.positive) (fun e i => (experts e).intercept hist i)
    M.prices row (o.map g)

private theorem fraction_zero_off_tuple (M : MarketAnswer experts l hist L) (row : Fin ne)
    (g : Fin 64 → Vertex N l)
    (only : ∀ i, (experts row).accepts l i = true ↔ ∃ j, g j = i)
    {i : Vertex N l} (off : ∀ j, g j ≠ i) : M.fractions row (some i) = 0 := by
  apply le_antisymm _ (M.balanced.nonneg _ _)
  apply le_of_not_gt
  intro hpos
  obtain ⟨j, hj⟩ := (only i).mp (M.balanced.allowed _ _ hpos)
  exact off j hj

/-- Transfer an actual market answer to the sampled tuple experts. The column embedding
restricts the market to the active coordinates. Fractions outside the embedding vanish
because an expert accepts only the goods in its tuple. -/
def marketProbeAllocation (M : MarketAnswer experts l hist L) (v : V ↪ Vertex N l)
    (select : (Fin 64 → V) → Fin ne) (surplus : V → ℚ)
    (accepts : ∀ x i, (experts (select x)).accepts l i = true ↔ ∃ j, v (x j) = i)
    (preserves : ∀ x a b,
      marketSlot M (select x) (fun j => v (x j)) a ≤
        marketSlot M (select x) (fun j => v (x j)) b →
      slotValue (fun j => surplus (x j)) a ≤ slotValue (fun j => surplus (x j)) b) :
    ProbeAllocation 64 surplus :=
  let chosen (x : Fin 64 → V) (j : Fin 64) := v (x j)
  let eligible (x : Fin 64 → V) : ∀ o : Option (Fin 64),
      Market.eligible (fun e i => (experts e).accepts l i = true) (select x)
        (o.map (chosen x))
    | none => True.intro
    | some j => (accepts x _).mpr ⟨j, rfl⟩
  let max (x : Fin 64 → V) {a : Option (Fin 64)}
      (hp : 0 < M.fractions (select x) (a.map (chosen x))) (b : Option (Fin 64)) :
      slotValue (fun j => surplus (x j)) b ≤ slotValue (fun j => surplus (x j)) a :=
    preserves x b a (M.balanced.maximizes _ _ hp _ (eligible x a) (eligible x b))
  let supported (x : Fin 64 → V) (i : V)
      (hp : 0 < M.fractions (select x) (some (v i))) : ∃ j, x j = i :=
    Exists.elim ((accepts x _).mp (M.balanced.allowed _ _ hp)) fun j hj => ⟨j, v.injective hj⟩
  { weight := fun x i => M.fractions (select x) (some (v i))
    outside := fun x => M.fractions (select x) none
    nonneg := fun _ _ => M.balanced.nonneg _ _
    outside_nonneg := fun _ => M.balanced.nonneg _ _
    total := fun x =>
      (congrArg (· + M.fractions (select x) none)
        (sum_over_embedding v (fun i => M.fractions (select x) (some i))
          (fun _ h => fraction_zero_off_tuple M (select x) _ (accepts x)
            (fun j => h (x j))))).trans
        ((add_comm _ _).trans ((Fintype.sum_option (M.fractions (select x))).symm.trans
          (M.balanced.unit (select x))))
    supported := supported
    outside_max := fun x hp j => max x (a := none) hp (some j)
    inside_max := fun x i hp j =>
      Exists.elim (supported x i hp) fun k hk =>
        (congrArg (fun z => surplus (x j) ≤ surplus z) hk).mp
          (max x (a := some k)
            ((congrArg (fun z => 0 < M.fractions (select x) (some (v z))) hk.symm).mp hp)
            (some j))
    beats_outside := fun x i hp =>
      Exists.elim (supported x i hp) fun k hk =>
        (congrArg (fun z => 0 ≤ surplus z) hk).mp
          (max x (a := some k)
            ((congrArg (fun z => 0 < M.fractions (select x) (some (v z))) hk.symm).mp hp)
            none) }

/-- The common shift of all sampled local experts when their raw values are replaced
by the hidden values. -/
@[expose] def historyShift {N l : ℕ} (h : Bool) (pivot : Pivot N l) (truth : Fin N → ℚ)
    (hist : History N) : ℚ :=
  match pivot with
  | none => 0
  | some ⟨j, i⟩ => truth (rootVertex N j i) - States.signed h (hist j i)

private theorem selected_accepts {N : ℕ} (k : Fin (depth N)) (h : Bool)
    (g : Fin 64 → Vertex N k) (pivot : Pivot N k) (e : Expert N)
    (hes : e.skeleton = localSkeleton h pivot k.isLt g) (i : Vertex N k) :
    e.accepts k i = true ↔ ∃ j, g j = i := by
  obtain ⟨s, _⟩ := e
  change s = _ at hes
  subst s
  simp only [Expert.accepts, localSkeleton, ↓reduceDIte]
  exact decide_eq_true_iff

private theorem selected_slot {N ne : ℕ} {experts : Fin ne → Expert N} {hist : History N}
    {L : Weights ne} {k : Fin (depth N)} (M : MarketAnswer experts k hist L)
    (e : Fin ne) (h : Bool) (g : Fin 64 → Vertex N k) (pivot : Pivot N k)
    (hes : (experts e).skeleton = localSkeleton h pivot k.isLt g) (o : Option (Fin 64)) :
    marketSlot M e g o =
      slotValue ((⟨localSkeleton h pivot k.isLt g, (experts e).raw⟩ : Expert N).utility hist
        M.prices) o := by
  cases o with
  | none => rfl
  | some j =>
    simp only [marketSlot, Option.map_some, Market.score, Market.side, slotValue, Expert.utility,
      Expert.intercept, hes, localSkeleton, Skeleton.signed]
    cases h <;> simp

private theorem hidden_slot {N : ℕ} (k : Fin (depth N)) (h : Bool)
    (g : Fin 64 → Vertex N k) (pivot : Pivot N k) (truth : Fin N → ℚ)
    (hist : History N) (y : Vertex N k → ℚ) (o : Option (Fin 64)) :
    slotValue ((⟨localSkeleton h pivot k.isLt g, truth⟩ : Expert N).utility hist y) o =
      slotValue (fun j => probeSurplus (fun i => truth (rootVertex N k i)) y h
        (historyShift h pivot truth hist) (g j)) o := by
  cases o with
  | none => rfl
  | some _ =>
    cases pivot <;> rfl

omit [Fintype V] in
private theorem selectedMarket_preserves {N ne : ℕ} {experts : Fin ne → Expert N}
    {hist : History N} {L : Weights ne} {k : Fin (depth N)}
    (M : MarketAnswer experts k hist L) (v : V ↪ Vertex N k)
    (select : (Fin 64 → V) → Fin ne) (h : Bool) (pivot : Pivot N k) (truth : Fin N → ℚ)
    (hsk : ∀ x, (experts (select x)).skeleton = localSkeleton h pivot k.isLt (fun j => v (x j)))
    (keeps : ∀ x,
      ∀ t ∈ (localSkeleton h pivot k.isLt (fun j => v (x j))).testsAt ⟨k, M.prices, hist⟩,
        compare (featureValue (experts (select x)).raw t.feature) t.threshold =
        compare (featureValue truth t.feature) t.threshold)
    (x : Fin 64 → V) (a b : Option (Fin 64))
    (hr : marketSlot M (select x) (fun j => v (x j)) a ≤
      marketSlot M (select x) (fun j => v (x j)) b) :
    slotValue (fun j => probeSurplus (fun i => truth (rootVertex N k i)) M.prices h
      (historyShift h pivot truth hist) (v (x j))) a ≤
    slotValue (fun j => probeSurplus (fun i => truth (rootVertex N k i)) M.prices h
      (historyShift h pivot truth hist) (v (x j))) b := by
  rw [selected_slot M _ h _ pivot (hsk x) a, selected_slot M _ h _ pivot (hsk x) b] at hr
  have htr := preserves_option_rankings (localSkeleton h pivot k.isLt (fun j => v (x j)))
    _ truth hist M.prices (keeps x) a b hr
  rwa [hidden_slot, hidden_slot] at htr

/-- The `ProbeAllocation` drawn from the actual selected rows. Its only learning premise is
equality of observed three-way feature comparisons against the hidden values; all maximizing and
exclusion properties follow from the market. -/
def selectedMarketAllocation {N ne : ℕ} {experts : Fin ne → Expert N} {hist : History N}
    {L : Weights ne} {k : Fin (depth N)} (M : MarketAnswer experts k hist L)
    (v : V ↪ Vertex N k) (select : (Fin 64 → V) → Fin ne)
    (h : Bool) (pivot : Pivot N k) (truth : Fin N → ℚ)
    (hsk : ∀ x, (experts (select x)).skeleton = localSkeleton h pivot k.isLt (fun j => v (x j)))
    (keeps : ∀ x,
      ∀ t ∈ (localSkeleton h pivot k.isLt (fun j => v (x j))).testsAt ⟨k, M.prices, hist⟩,
        compare (featureValue (experts (select x)).raw t.feature) t.threshold =
        compare (featureValue truth t.feature) t.threshold) :
    ProbeAllocation 64 (fun i => probeSurplus (fun i => truth (rootVertex N k i)) M.prices h
      (historyShift h pivot truth hist) (v i)) :=
  marketProbeAllocation M v select _ (fun x => selected_accepts k h _ pivot _ (hsk x))
    (selectedMarket_preserves M v select h pivot truth hsk keeps)

/-- The expert sign multiplied by the recorded feedback sign is the signed label used in the
finite-tuple charging calculation. -/
theorem signed_labelAgreement (h lab : Bool) :
    labelSign h * labelSign lab = labelAgreement h lab := by
  cases h <;> cases lab <;> norm_num [labelSign, labelAgreement]

/-- The selected local row has exactly its trial gain, including the sign and the discarded
outside option. No renormalization is performed when the active subtype is used for sampling. -/
theorem selectedMarket_gain {N ne : ℕ} {experts : Fin ne → Expert N} {hist : History N}
    {L : Weights ne} {k : Fin (depth N)} (M : MarketAnswer experts k hist L)
    (v : V ↪ Vertex N k) (select : (Fin 64 → V) → Fin ne)
    (h : Bool) (pivot : Pivot N k) (truth : Fin N → ℚ)
    (hsk : ∀ x, (experts (select x)).skeleton = localSkeleton h pivot k.isLt (fun j => v (x j)))
    (keeps : ∀ x,
      ∀ t ∈ (localSkeleton h pivot k.isLt (fun j => v (x j))).testsAt ⟨k, M.prices, hist⟩,
        compare (featureValue (experts (select x)).raw t.feature) t.threshold =
        compare (featureValue truth t.feature) t.threshold)
    (labels : Vertex N k → Bool) (x : Fin 64 → V) :
    probeGain (selectedMarketAllocation M v select h pivot truth hsk keeps)
      (fun i => labelAgreement h (labels (v i))) x =
      Moment.gainQ (fun e i => M.fractions e (some i)) (sides experts)
        (fun i => labelSign (labels i)) (select x) := by
  have hs : sides experts (select x) = labelSign h := by
    simp only [sides, Market.side, hsk, localSkeleton, labelSign]
  change ∑ i, M.fractions (select x) (some (v i)) * labelAgreement h (labels (v i)) = _
  simp only [Moment.gainQ, hs, mul_assoc, signed_labelAgreement]
  apply sum_over_embedding v
    (fun i => M.fractions (select x) (some i) * labelAgreement h (labels i))
  intro i hoff
  rw [fraction_zero_off_tuple M (select x) _ (selected_accepts k h _ pivot _ (hsk x))
    (fun j => hoff (x j)), zero_mul]

/-- A probe test charged against the actual market-row gain for each selected tuple, rather than
an unrelated maximizing allocation. Only legal tie replies and recorded feature comparison
preservation are required in addition to the input market. -/
theorem selected_market_probe_test {N ne : ℕ} {experts : Fin ne → Expert N} {hist : History N}
    {L : Weights ne} {k : Fin (depth N)} (M : MarketAnswer experts k hist L)
    (v : V ↪ Vertex N k) (select : (Fin 64 → V) → Fin ne) (m : V → ℚ)
    (h : Bool) (pivot : Pivot N k) (truth : Fin N → ℚ)
    (hsk : ∀ x, (experts (select x)).skeleton = localSkeleton h pivot k.isLt (fun j => v (x j)))
    (keeps : ∀ x,
      ∀ t ∈ (localSkeleton h pivot k.isLt (fun j => v (x j))).testsAt ⟨k, M.prices, hist⟩,
        compare (featureValue (experts (select x)).raw t.feature) t.threshold =
        compare (featureValue truth t.feature) t.threshold)
    (S : Vertex N k → Prop) (live : ∀ j, S (v j))
    (x : Vertex N k × Bool → ℚ) (answer : Vertex N k → Bool)
    (valid : ∀ i, M.prices i = States.parentPrices M.prices x i →
      States.Extreme S (fun j => truth (rootVertex N k j)) (States.parentPrices M.prices x)
        h (historyShift h pivot truth hist) i → answer i = h)
    (hm : ∀ j, 0 ≤ m j) (hM0 : 0 < ∑ j, m j) (hM1 : ∑ j, m j ≤ 1) :
    let P := fun i => truth (rootVertex N k i)
    let t := historyShift h pivot truth hist
    let label := probeFeedback M.prices x answer
    Nonempty (ProbeTest m (fun j => probeSurplus P M.prices h t (v j))
      (actualSuccess v S P M.prices h t x)
      (weighted (tupleDistribution m) (fun tuple =>
        Moment.gainQ (fun e i => M.fractions e (some i)) (sides experts)
          (fun i => labelSign (label i)) (select tuple)))) := by
  classical
  dsimp only
  let A := selectedMarketAllocation M v select h pivot truth hsk keeps
  have test := actual_probe_test v live m (fun i => truth (rootVertex N k i)) M.prices h
    (historyShift h pivot truth hist) x answer valid A hm hM0 hM1
  have gain : probeGain A (fun j => labelAgreement h (probeFeedback M.prices x answer (v j))) =
      fun tuple => Moment.gainQ (fun e i => M.fractions e (some i)) (sides experts)
        (fun i => labelSign (probeFeedback M.prices x answer i)) (select tuple) :=
    funext fun tuple => selectedMarket_gain M v select h pivot truth hsk keeps _ tuple
  rwa [gain] at test

end ExpertsAllocation

end Charging

/-! ## Agreement between node scores and charging averages -/

namespace TrialExecution

section ChargingScores

open Finset Charging Moment

/-- Flatten the probe group followed by the final group, in execution order. -/
@[expose] def groupedIndex (r : ℕ) : Fin r ⊕ Fin r ≃ Fin (2 * r) :=
  finSumFinEquiv.trans (finCongr (by omega))

/-- Applying `groupedIndex` to a first-group index recovers `probeIndex`. -/
@[simp, scoped grind =]
theorem groupedIndex_probe {r : ℕ} (j : Fin r) : groupedIndex r (.inl j) = probeIndex j := rfl

/-- Applying `groupedIndex` to a second-group index recovers `finalIndex`. -/
@[simp, scoped grind =]
theorem groupedIndex_final {r : ℕ} (j : Fin r) : groupedIndex r (.inr j) = finalIndex j := rfl

/-- Expectation under `uniform k` equals the arithmetic mean over the `2 * k + 1` calls. -/
theorem weighted_uniform_eq (k : ℕ) (f : Calls k → ℚ) :
    weighted (uniform k) f = (∑ i, f i) / ((2 * k + 1 : ℕ) : ℚ) := by
  simp only [weighted, uniform, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
    ← Finset.mul_sum]
  ring

/-- Expectation under `childWeights (uniform k)` equals the arithmetic mean across both groups. -/
theorem weighted_groups_eq (k : ℕ) (f : Fin (2 * (2 * k + 1)) → ℚ) :
    weighted (childWeights (uniform k)) (fun j => f (groupedIndex _ j)) =
      (∑ i, f i) / ((2 * (2 * k + 1) : ℕ) : ℚ) := by
  have hu (j : Calls k ⊕ Calls k) :
      childWeights (uniform k) j = 1 / ((2 * (2 * k + 1) : ℕ) : ℚ) := by
    cases j <;>
      simp only [childWeights, uniform, Sum.elim_inl, Sum.elim_inr, div_div,
        Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] <;>
      rw [mul_comm _ (2 : ℚ)]
  have hs : (∑ i : Calls k ⊕ Calls k, f (groupedIndex (2 * k + 1) i)) = ∑ j, f j :=
    (groupedIndex (2 * k + 1)).sum_comp f
  simp only [weighted, hu, ← Finset.mul_sum, hs]
  ring

/-- The Section 6 charging threshold at `d₀ = 64` and `δ = 1 / 16` equals `Moment.sigmaQ`. -/
theorem paper_sigma_eq : ((1 / 16 : ℚ) / (32 * (8 / (1 / 16 : ℚ) ^ 65))) = sigmaQ := by
  have h272 : (2 : ℚ) ^ 272 = 2 ^ 136 * 2 ^ 136 := pow_add 2 136 136
  norm_num [sigmaQ, h272]

/-- `rationalScore scaleQ sigmaQ` agrees definitionally with `roundCharge sigmaQ`. -/
theorem rationalScore_eq_roundCharge (q : ℚ) :
    rationalScore scaleQ sigmaQ q = roundCharge sigmaQ q := rfl

variable {N ne l k : ℕ}

/-- The stored score for a local expert rounds the signed gain from the probe half only. -/
theorem nodeScores_local (experts : Fin ne → Expert N)
    (xs : Fin (2 * (2 * k + 1)) → Call N ne (2 * k + 1) l) (e : Fin ne)
    (localExpert : mask experts l e = true) :
    (nodeScores experts xs)[e] = roundCharge sigmaQ
      (weighted (uniform k) (fun j => callGain (xs (probeIndex j)) e)) := by
  rw [nodeScores_eq, weighted_uniform_eq]
  simp [nodeTrace, Trial.score, localExpert, rationalScore_eq_roundCharge, meanQ,
    ← Fin.sum_univ_eq_sum_range, scheduleGain]

/-- The score for a deeper expert rounds the mean of the actual cached child scores in both
groups. The group coordinate is translated by the actual execution schedule. -/
theorem nodeScores_deeper (experts : Fin ne → Expert N)
    (xs : Fin (2 * (2 * k + 1)) → Call N ne (2 * k + 1) l) (e : Fin ne)
    (deepExpert : mask experts l e = false) :
    (nodeScores experts xs)[e] = roundCharge sigmaQ
      (weighted (childWeights (uniform k))
        (fun j => (callScore (xs (groupedIndex _ j)) e : ℚ))) := by
  rw [nodeScores_eq, weighted_groups_eq k (fun i => (callScore (xs i) e : ℚ))]
  have hi (j : Fin (2 * (2 * k + 1))) : (callScore (xs j) e : ℚ) =
      ((xs j).child.trace.score scaleQ sigmaQ e : ℚ) :=
    congrArg (fun n : ℕ => (n : ℚ)) ((xs j).child.scores_eq e)
  simp_rw [hi]
  simp [nodeTrace, Trial.score, deepExpert, rationalScore_eq_roundCharge, meanQ,
    ← Fin.sum_univ_eq_sum_range, scheduleChildren]

/-- At an actual assembled node the trace and the cached expert score agree with the two charging
expressions, even when the same expert identifier occurs on many tuples. -/
theorem assembled_score_eq_charge (experts : Fin ne → Expert N) (history : History N)
    (w : Weights ne) (run : NodeRun experts w (2 * k + 1) l) (e : Fin ne) :
    (assemble experts history w run).val.trace.score scaleQ sigmaQ e =
      if mask experts l e then roundCharge sigmaQ
        (weighted (uniform k) (fun j => callGain (run.val (probeIndex j)) e))
      else roundCharge sigmaQ
        (weighted (childWeights (uniform k))
          (fun j => (callScore (run.val (groupedIndex _ j)) e : ℚ))) := by
  rw [← (assemble experts history w run).val.scores_eq e]
  cases hm : mask experts l e
  · exact nodeScores_deeper experts run.val e hm
  · exact nodeScores_local experts run.val e hm

end ChargingScores

end TrialExecution

/-! ## Charging the exact gain carried by a completed probe event -/

namespace Charging

section RecordedAllocation

open Finset States.Mass TrialExecution

variable {V : Type} [Fintype V] {N ne l : ℕ}

/-- Repackage the recorded market's maximizing answer using the original expert roster and the
actual baseline of the event. -/
abbrev recordedMarket {experts : Fin ne → Expert N} {L : Weights ne}
    {event : RoundData N ne l} {snap : MarketSnapshot N ne l}
    (rec : RecordedProbe experts L event snap) : MarketAnswer experts l snap.history L :=
  ⟨event.baseline, snap.answer.fractions, rec.balanced⟩

/-- Run the two probe tests using the actual receipt (including the outside fraction), the
observed comparison table and a reachable feedback vector. On a passing test, the bound concerns
exactly the recorded gain of the selected roster row. On a failed test, `failed_actual_child`
recovers failure in each supported state. -/
theorem recorded_probe_test {R : ℕ} {anchor : Fin N} (hidden : Hidden N R anchor)
    {k : Fin (depth N)} {experts : Fin ne → Expert N} {L : Weights ne}
    {event : RoundData N ne k} {snap : MarketSnapshot N ne k}
    (rec : RecordedProbe experts L event snap)
    (v : V ↪ Vertex N k) (select : (Fin 64 → V) → Fin ne) (m : V → ℚ)
    (pivot : Pivot N k) (truth : Fin N → ℚ)
    (hsk : ∀ x,
      (experts (select x)).skeleton =
        localSkeleton hidden.positive pivot k.isLt (fun j => v (x j)))
    (keeps : ∀ x,
      ∀ t ∈ (localSkeleton hidden.positive pivot k.isLt (fun j => v (x j))).testsAt
          ⟨k, event.baseline, snap.history⟩,
        compare (featureValue (experts (select x)).raw t.feature) t.threshold =
        compare (featureValue truth t.feature) t.threshold)
    {S : Vertex N k → Prop} (live : ∀ j, S (v j)) (path : States.Path (Fin N) (Vertex N k))
    (reached : States.Reachable hidden.positive (States.priority hidden) (· ∈ hidden.active) path
      (fun i => truth (rootVertex N k i)) S
      (historyShift hidden.positive pivot truth snap.history))
    (runs : Computation.Reaches hidden
      (States.feedbackAll path event.baseline event.childPrices) event.labels)
    (hm : ∀ j, 0 ≤ m j) (hM0 : 0 < ∑ j, m j) (hM1 : ∑ j, m j ≤ 1) :
    let P := fun i => truth (rootVertex N k i)
    let t := historyShift hidden.positive pivot truth snap.history
    Nonempty (ProbeTest m (fun j => probeSurplus P event.baseline hidden.positive t (v j))
      (actualSuccess v S P event.baseline hidden.positive t event.childPrices)
      (weighted (tupleDistribution m) (fun tuple => event.gain[select tuple]))) := by
  let P := fun i => truth (rootVertex N k i)
  let h := hidden.positive
  let t := historyShift h pivot truth snap.history
  let surplus (i : V) := probeSurplus P event.baseline h t (v i)
  let label (i : V) := labelAgreement h (event.labels (v i))
  let A : ProbeAllocation 64 surplus := selectedMarketAllocation (k := k) (recordedMarket rec)
    v select h pivot truth hsk keeps
  let success := actualSuccess v S P event.baseline h t event.childPrices
  have correct (u : ℚ) (hu : t ≤ u) (pass : childPass S P event.baseline h u event.childPrices)
      (i : V) (hm : States.signed h (event.baseline (v i)) ≤ P (v i) - u) :
      label i = 1 := by
    have good := States.feedbackAll_correct hidden reached hu event.childPrices pass event.labels
      runs (v i) (live i) hm
    exact (show labelAgreement hidden.positive (event.labels (v i)) = 1 by
      simp [labelAgreement, good])
  have inherit : success none → ∀ i, 0 ≤ surplus i → label i = 1 := fun win i hi =>
    correct t le_rfl win.2 i (sub_nonneg.mp hi)
  have pivots : ∀ j, success (some j) → ∀ i, surplus j ≤ surplus i → label i = 1 := by
    intro j win i hi
    apply correct _ win.1 win.2 i
    change States.signed h (event.baseline (v i)) ≤
      P (v i) - (P (v j) - States.signed h (event.baseline (v j)))
    change P (v j) - t - States.signed h (event.baseline (v j)) ≤
      P (v i) - t - States.signed h (event.baseline (v i)) at hi
    linarith
  have test := exists_probe_test m surplus label A hm hM0 hM1
    (fun _ => labelAgreement_lower _ _) success inherit pivots
  have actualGain : probeGain A label = fun x => event.gain[select x] := by
    funext x
    have eq := selectedMarket_gain (k := k) (recordedMarket rec) v select h pivot truth hsk keeps
      event.labels x
    refine eq.trans ?_
    simpa only [rec.alloc_eq] using (rec.gain_eq (select x)).symm
  exact (congrArg
    (fun f => Nonempty (ProbeTest m surplus success (weighted (tupleDistribution m) f)))
    actualGain).mp test

/-- The local-score input to the failed-node induction, specialized to the actual finite state,
roster selector, and event gain. The active type is the subtype of the state's active set. All
original tuple positions are retained when selecting a row. -/
theorem recorded_state_allocation {R : ℕ} {anchor : Fin N} (hidden : Hidden N R anchor)
    (s : States.FiniteState N l) (hlt : l < depth N) (sel : Skeleton N → Fin ne)
    {experts : Fin ne → Expert N} {L : Weights ne}
    {event : RoundData N ne l} {snap : MarketSnapshot N ne l}
    (rec : RecordedProbe experts L event snap)
    (hist : History N) (hsnap : snap.history = hist)
    (hsk : ∀ sk : Skeleton N, sk.positive = hidden.positive → (experts (sel sk)).skeleton = sk)
    (keeps : ∀ sk : Skeleton N, sk.positive = hidden.positive →
      ∀ test ∈ sk.testsAt ⟨l, event.baseline, hist⟩,
        compare (featureValue (experts (sel sk)).raw test.feature) test.threshold =
        compare (featureValue (States.priority hidden) test.feature) test.threshold) :
    ∃ A : ProbeAllocation 64 (fun i : s.active => s.surplus hidden hist event.baseline i),
      ∀ x : Fin 64 → s.active,
        probeGain A (fun i => if event.labels i = hidden.positive then 1 else -1) x =
        event.gain[sel (localSkeleton hidden.positive s.pivot hlt (fun j => x j))] := by
  subst hist
  let k : Fin (depth N) := ⟨l, hlt⟩
  let v : s.active ↪ Vertex N l := Function.Embedding.subtype _
  let sk (x : Fin 64 → s.active) := localSkeleton hidden.positive s.pivot hlt (fun j => x j)
  let choose (x : Fin 64 → s.active) := sel (sk x)
  have hlo (x) : (experts (choose x)).skeleton =
      localSkeleton hidden.positive s.pivot k.isLt (fun j => v (x j)) :=
    hsk (sk x) rfl
  have agree (x) :
      ∀ test ∈ (localSkeleton hidden.positive s.pivot k.isLt (fun j => v (x j))).testsAt
          ⟨k, (recordedMarket rec).prices, snap.history⟩,
        compare (featureValue (experts (choose x)).raw test.feature) test.threshold =
        compare (featureValue (States.priority hidden) test.feature) test.threshold :=
    keeps (sk x) rfl
  let raw (i : s.active) := probeSurplus (fun j => States.priority hidden (rootVertex N k j))
    event.baseline hidden.positive
    (historyShift hidden.positive s.pivot (States.priority hidden) snap.history) i
  have eq : raw = fun i : s.active => s.surplus hidden snap.history event.baseline i := by
    funext i
    have hs : historyShift hidden.positive s.pivot (States.priority hidden) snap.history =
        s.shift hidden snap.history := by
      unfold States.FiniteState.shift
      cases s.pivot <;> rfl
    simp only [raw, probeSurplus, hs, States.FiniteState.surplus, States.FiniteState.value, k]
  have result : ∃ A : ProbeAllocation 64 raw, ∀ x : Fin 64 → s.active,
      probeGain A (fun i => if event.labels i = hidden.positive then 1 else -1) x =
      event.gain[choose x] := by
    refine ⟨selectedMarketAllocation (k := k) (recordedMarket rec) v choose hidden.positive s.pivot
      (States.priority hidden) hlo agree, ?_⟩
    intro x
    have hgain := selectedMarket_gain (k := k) (recordedMarket rec) v choose hidden.positive
      s.pivot (States.priority hidden) hlo agree event.labels x
    refine hgain.trans ?_
    simpa only [rec.alloc_eq] using (rec.gain_eq (choose x)).symm
  rwa [eq] at result

end RecordedAllocation

end Charging

/-! ## Charging-group view, execution induction, and root failure bounds -/

namespace TrialExecution

section ChargeView

open Charging States.Mass

variable {N ne k l R : ℕ} {anchor : Fin N}

/-- First-group market-clearing baselines extracted from a certified `NodeRun`. -/
@[expose] def chargeProbes {experts : Fin ne → Expert N} {w : Weights ne}
    (s : NodeRun experts w (2 * k + 1) l) (j : Calls k) : Prices N l :=
  (s.val (probeIndex j)).data.baseline

/-- Child price vectors across both groups of a certified `NodeRun`. -/
@[expose] def chargeChildren {experts : Fin ne → Expert N} {w : Weights ne}
    (s : NodeRun experts w (2 * k + 1) l) (b : Sum (Calls k) (Calls k)) : Prices N (l + 1) :=
  (s.val (groupedIndex (2 * k + 1) b)).child.prices

variable (hidden : Hidden N R anchor) (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (hist : History N)
    (path : States.Path (Fin N) (Vertex N l))
    (child : (y : Prices N l) → (dw : Weights ne) → (∀ e, 0 ≤ dw e) →
      Computation N (Certified (N := N) (r := 2 * k + 1) (l := l + 1) dw))
    (s : NodeRun experts w (2 * k + 1) l)
    (reachable : ∀ j : Fin (2 * (2 * k + 1)), Computation.Reaches hidden
      (executeStep experts solve w hw hist path child j («prefix» s.val j))
      ⟨s.val j, s.property j⟩)

include hidden solve hw hist path child reachable

/-- A probe receives its own quote. Every final call receives the coordinatewise odd median of
the same first-group prices. -/
theorem reached_callBaseline (b : Sum (Calls k) (Calls k)) :
    (s.val (groupedIndex (2 * k + 1) b)).data.baseline = callBaseline (chargeProbes s) b := by
  cases b with
  | inl _ => rfl
  | inr b =>
    change (s.val (finalIndex b)).data.baseline =
      fun i => oddMedian fun j => chargeProbes s j i
    rw [reached_final_baseline hidden experts solve w hw hist path child s b (reachable _)]
    funext _
    exact median_odd _

/-- This is the price used by the failed-node charging induction, pointwise equal to the price
returned by the executable assembly. -/
theorem reached_assembled_prices :
    (assemble experts hist w s).val.prices = fun i =>
      oddMedian (fun b : Calls k =>
        States.parentPrices (callBaseline (chargeProbes s) (.inr b))
          (chargeChildren s (.inr b)) i) := by
  funext i
  rw [assemble_price_odd]
  apply congrArg oddMedian
  funext b
  obtain ⟨_, _, hm⟩ :=
    reached_child hidden experts solve w hw hist path child s (finalIndex b) (reachable _)
  have hb := reached_callBaseline hidden experts solve w hw hist path child s reachable (.inr b)
  change (s.val (finalIndex b)).data.baseline = _ at hb
  rw [hm, hb]
  rfl

end ChargeView

section Induction

open States.Mass Moment

variable {N ne r R : ℕ} {anchor : Fin N}

/-- The continuation called at a non-leaf, exposed for statements about recorded child runs. -/
@[expose] def nextCall (r R : ℕ) (experts : Fin ne → Expert N) (solve : MarketSolver experts)
    (fuel l : ℕ) (path : States.Path (Fin N) (Vertex N l)) (history : History N)
    (y : Prices N l) (dw : Weights ne) (hdw : ∀ e, 0 ≤ dw e) :
    Computation N (Certified (N := N) (r := r) (l := l + 1) dw) :=
  execute r R experts solve fuel (l + 1) (.extend path y (vertexDecidableEq N l))
    (history.push l y) dw hdw

/-- A full induction principle in which each child's induction hypothesis uses the returned price
path, and each oracle reply remains witnessed by an actual run. -/
theorem execute_induct (h : Hidden N R anchor) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts)
    (P : (fuel l : ℕ) → States.Path (Fin N) (Vertex N l) → History N → Output N ne r l → Prop)
    (hbase : ∀ l path history w, P 0 l path history (leafOutput (N := N) r R l w).val)
    (hnode : ∀ fuel l path history w (hw : ∀ e, 0 ≤ w e) (s : NodeRun experts w r l),
      (∀ j : Fin (2 * r), Computation.Reaches h
          (executeStep experts solve w hw history path
            (nextCall r R experts solve fuel l path history) j («prefix» s.val j))
          ⟨s.val j, s.property j⟩) →
      (∀ j : Fin (2 * r), P fuel (l + 1)
        (.extend path (s.val j).data.baseline (vertexDecidableEq N l))
        (history.push l (s.val j).data.baseline) (s.val j).child) →
      P (fuel + 1) l path history (assemble experts history w s).val)
    (fuel l : ℕ) (path : States.Path (Fin N) (Vertex N l)) (history : History N)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (out : Certified (N := N) (r := r) (l := l) w)
    (hr : Computation.Reaches h (execute r R experts solve fuel l path history w hw) out) :
    P fuel l path history out.val := by
  induction fuel generalizing l history w with
  | zero =>
    rw [execute, Computation.reaches_pure_iff] at hr
    subst out
    exact hbase _ _ _ _
  | succ fuel ih =>
    obtain ⟨s, rfl, hsteps⟩ :=
      execute_node_reaches h r R experts solve fuel l path history w hw out hr
    apply hnode fuel l path history w hw s hsteps
    intro j
    have hit := (reached_child h experts solve w hw history path _ s j (hsteps j)).1
    exact ih _ _ _ _ _ (scheduleChild experts w s j) hit

end Induction

section Charge

open States States.Mass Charging Moment Finset

variable {N ne R : ℕ} {anchor : Fin N}

private def ChargesFailures (h : Hidden N R anchor) (experts : Fin ne → Expert N)
    (sel : Skeleton N → Fin ne) {r : ℕ} (fuel l : ℕ)
    (path : Path (Fin N) (Vertex N l)) (hist : History N) (out : Output N ne r l) : Prop :=
  ∀ (depth_eq : l + fuel = depth N), LoggedComparisons h experts sel out.log →
    ∀ s : FiniteState N l, Possible h hist path s → ¬s.wins h hist out.prices →
      1 ≤ weighted (stateWeight h s depth_eq.le sel) (fun e => (out.scores[e] : ℚ))

/-- Actual trial form of the charging lemma, with an arbitrary odd number of probes in each
group. The moment estimate later fixes the numerical branch count. -/
theorem execute_charge_odd (h : Hidden N R anchor) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts) (sel : Skeleton N → Fin ne)
    (roster : ∀ sk, sk.positive = h.positive → (experts (sel sk)).skeleton = sk)
    (k fuel l : ℕ) (path : Path (Fin N) (Vertex N l)) (hist : History N)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (out : Certified (N := N) (r := 2 * k + 1) (l := l) w)
    (run : Computation.Reaches h (execute (2 * k + 1) R experts solve fuel l path hist w hw) out)
    (depth_eq : l + fuel = depth N) (keeps : LoggedComparisons h experts sel out.val.log)
    (s : FiniteState N l) (p : Possible h hist path s) (failure : ¬s.wins h hist out.val.prices) :
    1 ≤ weighted (stateWeight h s depth_eq.le sel) (fun e => (out.val.scores[e] : ℚ)) := by
  classical
  apply (execute_induct h experts solve (ChargesFailures h experts sel) ?_ ?_
    fuel l path hist w hw out run) depth_eq keeps s p failure
  · intro l _ _ _ bound _ _ p failure
    have hl : l = depth N := by omega
    subst l
    exact (failure (by simpa only [leafOutput_prices] using p.leaf_wins)).elim
  · intro fuel l path hist w hw S steps ih eq keep s possible fail
    let child := nextCall (2 * k + 1) R experts solve fuel l path hist
    let lab := fun b : Calls k => (S.val (probeIndex b)).data.labels
    have lt : l < depth N := by omega
    have reached := (runSchedule_reaches_iff h _ _ _ _).mpr steps
    have gives (b : Calls k) :
        ∃ A : ProbeAllocation 64 (fun i : s.active => s.surplus h hist (chargeProbes S b) i),
        ∀ x : Fin 64 → s.active,
          probeGain A (fun i => if lab b i = h.positive then 1 else -1) x =
            callGain (S.val (probeIndex b))
              (sel (localSkeleton h.positive s.pivot lt (fun j => x j))) := by
      obtain ⟨snap, rec, hsnap, _⟩ :=
        reached_probe_receipt h experts solve w hw hist path child S reached b
      apply recorded_state_allocation h s lt sel rec hist hsnap roster
      exact keep _ (assemble_probe_mem_log experts hist w S b)
    let alloc (b : Calls k) := Classical.choose (gives b)
    have hgain (b : Calls k) := Classical.choose_spec (gives b)
    apply charge_state_node possible eq.le sel (chargeProbes S) (chargeChildren S) lab
      (fun b => reached_probe_feedback h experts solve w hw hist path child S b (steps _))
      alloc (fun e => ((nodeScores experts S.val)[e] : ℚ))
      (fun b e => (callScore (S.val (groupedIndex (2 * k + 1) b)) e : ℚ))
      (fun _ _ => Nat.cast_nonneg _) ?_ ?_ ?_ ?_
    · intro x
      let sk := localSkeleton h.positive s.pivot lt fun j => (x j : Vertex N l)
      have hl : mask experts l (sel sk) = true := by
        simp only [mask, Expert.isLocal, roster sk rfl]
        exact decide_eq_true rfl
      change ((nodeScores experts S.val)[sel sk] : ℚ) = _
      rw [nodeScores_local experts S.val _ hl, show chargeSigma = sigmaQ from paper_sigma_eq]
      exact congrArg (fun q : ℚ => (roundCharge sigmaQ q : ℚ))
        (congrArg (weighted (uniform k)) (funext fun b => (hgain b x).symm))
    · intro a
      let sk := absoluteSkeleton h.positive s.pivot eq.le ⟨a.1.succ, a.2⟩
      have hd : mask experts l (sel sk) = false := by
        simp only [mask, Expert.isLocal, roster sk rfl, decide_eq_false_iff_not]
        change ¬ destination (a.1.val + 1) l = l
        rw [destination_eq]
        omega
      change ((nodeScores experts S.val)[sel sk] : ℚ) = _
      rw [nodeScores_deeper experts S.val _ hd, show chargeSigma = sigmaQ from paper_sigma_eq]
    · intro b _ _ _ hp hfail
      have hi := ih (groupedIndex (2 * k + 1) b)
      rw [reached_callBaseline h experts solve w hw hist path child S steps b] at hi
      exact hi (by omega)
        (keep.mono fun _ hp =>
          assemble_child_log_subset experts hist w S (groupedIndex (2 * k + 1) b) hp)
        _ hp hfail
    · rwa [← reached_assembled_prices h experts solve w hw hist path child S steps]

/-- Root-specialized charge, on the same root weights in every trial with this selection. -/
theorem run_failure_charge (h : Hidden N R anchor) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts) (sel : Skeleton N → Fin ne)
    (roster : ∀ sk, sk.positive = h.positive → (experts (sel sk)).skeleton = sk)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (out : Certified (N := N) (r := probes) (l := 0) w)
    (reached : Computation.Reaches h (run R experts solve w hw) out)
    (keeps : LoggedComparisons h experts sel out.val.log)
    (failure : ¬(FiniteState.root h).wins h (fun _ _ => 0) out.val.prices) :
    1 ≤ weighted (rootWeight h sel) (fun e => (out.val.scores[e] : ℚ)) := by
  have gen (r : ℕ) (odd : Odd r) (out : Certified (N := N) (r := r) (l := 0) w)
      (reach : Computation.Reaches h
        (execute r R experts solve (depth N) 0 .root (fun _ _ => 0) w hw) out)
      (keep : LoggedComparisons h experts sel out.val.log)
      (fail : ¬(FiniteState.root h).wins h (fun _ _ => 0) out.val.prices) :
      1 ≤ weighted (rootWeight h sel) (fun e => (out.val.scores[e] : ℚ)) := by
    obtain ⟨k, rfl⟩ := odd
    exact execute_charge_odd h experts solve sel roster k (depth N) 0 .root (fun _ _ => 0)
      w hw out reach (Nat.zero_add _) keep (.root h) (.root _) fail
  exact gen probes probes_odd out reached keeps failure

/-- At an incorrect anchor vote the same fixed-weight charge applies. -/
theorem run_wrong_vote_charge (h : Hidden N R anchor) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts) (sel : Skeleton N → Fin ne)
    (roster : ∀ sk, sk.positive = h.positive → (experts (sel sk)).skeleton = sk)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (out : Certified (N := N) (r := probes) (l := 0) w)
    (reached : Computation.Reaches h (run R experts solve w hw) out)
    (keeps : LoggedComparisons h experts sel out.val.log)
    (wrong : decide (0 < out.val.prices anchor) ≠ h.positive) :
    1 ≤ weighted (rootWeight h sel) (fun e => (out.val.scores[e] : ℚ)) := by
  apply run_failure_charge h experts solve sel roster w hw out reached keeps
  intro wins
  apply wrong
  apply anchor_vote h out.val.prices
  intro i hi
  have b := wins i hi
  simpa only [FiniteState.value, FiniteState.root, FiniteState.shift, FiniteState.decode,
    sub_zero, priority, rootVertex, signed, Hidden.signedPrice] using b

/-- This version fixes the weights by skeleton, making changes of the selected identifier between
different good intervals explicit. -/
theorem run_wrong_vote_skeleton_charge (h : Hidden N R anchor) (experts : Fin ne → Expert N)
    (solve : MarketSolver experts) (sel : Skeleton N → Fin ne)
    (roster : ∀ sk, sk.positive = h.positive → (experts (sel sk)).skeleton = sk)
    (w : Weights ne) (hw : ∀ e, 0 ≤ w e) (out : Certified (N := N) (r := probes) (l := 0) w)
    (reached : Computation.Reaches h (run R experts solve w hw) out)
    (keeps : LoggedComparisons h experts sel out.val.log)
    (wrong : decide (0 < out.val.prices anchor) ≠ h.positive) :
    1 ≤ ∑ a, rootSkeletonWeight h a * (out.val.scores[sel
      (absoluteSkeleton h.positive none (by simp : 0 + depth N ≤ depth N) a)] : ℚ) := by
  have hb := run_wrong_vote_charge h experts solve sel roster w hw out reached keeps wrong
  unfold weighted at hb
  rwa [rootWeight_eq_skeleton_charge] at hb

end Charge

end TrialExecution

end Cslib.Algorithms.LinearProgramming.StronglyPolynomial.PriceGame
