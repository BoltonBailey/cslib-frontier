/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Languages.Probabilistic.Oracle.Lipschitz
import CslibFrontier.Crypto.Game.CloseTo

/-!
# Query-bounded advantage for Lipschitz probabilistic oracle programs

Converts `Cslib.ProbOracleComp.closeTo_run_of_isQueryBounded` into a distinguishing-advantage
bound `Experiment.advantage (prog.run oracle₁) (prog.run oracle₂) ≤ Q * ε` for Boolean oracle
experiments.

## Main results

* `Cslib.Crypto.Experiment.advantage_run_of_isQueryBounded`: real-valued distinguishing advantage
  across `ε`-close probabilistic oracles for `Q`-query `ProbOracleComp` distinguishers.
-/

public section

namespace Cslib.Crypto.Experiment

open Cslib.Probability Cslib.ProbOracleComp
open scoped ENNReal NNReal

/-- Distinguishing advantage of any `Q`-query Boolean `ProbOracleComp` distinguisher between
`ε`-close probabilistic oracles is at most `Q * ε`. -/
theorem advantage_run_of_isQueryBounded {Query : Type} {spec : Query → Type}
    (oracle₁ oracle₂ : (q : Query) → ProbComp (spec q))
    {prog : ProbOracleComp spec Bool} {Q : ℕ} (hQ : prog.IsQueryBounded Q)
    {ε : ℝ≥0} (hclose : ∀ q, CloseTo (ProbComp.eval (oracle₁ q)) (ProbComp.eval (oracle₂ q)) ε) :
    advantage (prog.run oracle₁) (prog.run oracle₂) ≤ (Q : ℝ≥0) * ε := by
  rw [advantage, ← Game.closeTo_iff_advantage_le]
  simpa only [ENNReal.coe_mul, ENNReal.coe_natCast] using
    closeTo_run_of_isQueryBounded oracle₁ oracle₂ hQ hclose

end Cslib.Crypto.Experiment
