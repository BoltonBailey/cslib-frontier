/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.WordRAM.Randomized.Expected
public import CslibFrontier.Languages.Probabilistic.QueryCount.Expected

/-!
# Expected random-call counts for flat randomized word-RAM programs

Generic `ℝ≥0∞`-valued helpers for clocked halted-set monotonicity and expected `Instr.rand`
invocation counts of flat randomized word-RAM `Program`s, defined via `OracleComp.expectedCost`.

## Main definitions

* `Cslib.WordRAM.expectedCallsWithin`: expected `Instr.rand` invocations executed within a fixed
  step horizon `N` from a runtime configuration.
* `Cslib.WordRAM.expectedRandCalls`: total expected `Instr.rand` invocations from a starting state,
  as the monotone horizon supremum of `OracleComp.expectedCost`.

## Main results

* `Cslib.WordRAM.evalRand_toOuterMeasure_mono`: outer-measure monotonicity of `evalRand` in the
  step horizon on any subset of `RandCfg.haltedSet`.
* `Cslib.WordRAM.expectedCallsWithin_mono`: monotonicity of `expectedCallsWithin` in the step
  horizon `N`.
* `Cslib.WordRAM.expectedRandCalls_le_expectedTime`: `expectedRandCalls w p s ≤ expectedTime w p s`.
-/

public section

namespace Cslib.WordRAM

open scoped ENNReal

/-- The outer measure of any halted configuration set under `evalRand` is monotone in the step
horizon. -/
theorem evalRand_toOuterMeasure_mono {B : Basis} {n : ℕ} (w : ℕ) (p : Program B n)
    (s : State n) {E : Set (RandCfg n)} (hE : E ⊆ RandCfg.haltedSet n) :
    Monotone fun t => (evalRand w p t s).toOuterMeasure E := by
  refine monotone_nat_of_le_succ fun t => ?_
  rw [PMF.toOuterMeasure_apply, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun cfg => ?_
  by_cases hc : cfg ∈ E
  · obtain ⟨v, d, rfl⟩ := hE hc
    simpa [hc] using evalRand_halted_mono w p s v d (Nat.le_succ t)
  · simp [hc]

/-- Expected number of `Instr.rand` instructions issued by flat program `p` within `N` steps from
configuration `cfg` at word size `w`. -/
@[expose] noncomputable def expectedCallsWithin {B : Basis} {n : ℕ} (w : ℕ) (p : Program B n)
    (N : ℕ) (cfg : RandCfg n) : ℝ≥0∞ :=
  OracleComp.expectedCost ProbComp.unifOracle (fun _ => 1) (runRand w p N cfg)

/-- Expected `Instr.rand` calls within horizon `N` are monotone in `N`. -/
theorem expectedCallsWithin_mono {B : Basis} {n : ℕ} (w : ℕ) (p : Program B n)
    (cfg : RandCfg n) : Monotone fun N => expectedCallsWithin w p N cfg :=
  monotone_nat_of_le_succ fun N => by
    simp only [expectedCallsWithin, runRand_add w p N 1, OracleComp.expectedCost_bind]
    exact le_self_add

/-- Total expected number of `Instr.rand` instructions issued by flat program `p` starting from
state `s` at word size `w`, as the monotone horizon supremum of `OracleComp.expectedCost`. -/
@[expose] noncomputable def expectedRandCalls {B : Basis} {n : ℕ} (w : ℕ) (p : Program B n)
    (s : State n) : ℝ≥0∞ :=
  ⨆ N : ℕ, OracleComp.expectedCost ProbComp.unifOracle (fun _ => 1) (runRand w p N (.running s))

private theorem expectedCallsWithin_step_le_one {B : Basis} {n : ℕ} (w : ℕ) (p : Program B n)
    (s : State n) :
    OracleComp.expectedCost ProbComp.unifOracle (fun _ => 1) (stepRand w p (.running s)) ≤ 1 := by
  dsimp only [stepRand]
  split
  · split_ifs <;> simp [ProbComp.unifFin]
  · simp

/-- Every `Instr.rand` consumes one instruction step, so `expectedRandCalls ≤ expectedTime`. -/
theorem expectedRandCalls_le_expectedTime {B : Basis} {n : ℕ} (w : ℕ) (p : Program B n)
    (s : State n) :
    expectedRandCalls w p s ≤ expectedTime w p s := by
  have hle : ∀ (k : ℕ) (cfg : RandCfg n),
      expectedCallsWithin w p k cfg ≤ expectedStepsWithin w p k cfg := by
    intro k
    induction k with
    | zero =>
      intro cfg
      simp [expectedCallsWithin]
    | succ k ih =>
      intro cfg
      cases cfg with
      | halted _ _ | faulted => simp [expectedCallsWithin]
      | running u =>
        rw [expectedCallsWithin, runRand_succ, OracleComp.expectedCost_bind,
          expectedStepsWithin_running_succ]
        exact add_le_add (expectedCallsWithin_step_le_one w p u)
          (tsum_le_tsum fun c => mul_le_mul_right (ih c) _)
  exact iSup_le fun N =>
    (hle N (.running s)).trans (expectedStepsWithin_le_expectedStepsFrom w p N (.running s))

end Cslib.WordRAM

end
