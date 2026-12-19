/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Experiment
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
public import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Lazy-cache pseudorandom functions over arbitrary domains

Single-key adaptive PRF experiment comparing a keyed function `eval key` (`ideal = false`) against
a lazily sampled uniform random function implemented via `Cslib.memoize` (`ideal = true`). Unlike
`CslibFrontier.Crypto.Primitives.PRF.Finite`, which samples a full table on a finite domain
(`[Fintype Key]`, `[Fintype D]`), this lazy formulation supports arbitrary key samplers
`keyGen : ProbComp Key` and infinite input domains (such as `Context × ℕ`), requiring
`[DecidableEq In]` so cache lookup is lawful.

## Main definitions

* `Cslib.Crypto.PRF.prfExperiment`: real (`ideal = false`) vs. lazy-ideal (`ideal = true`) PRF
  experiment.
* `Cslib.Crypto.PRF.prfAdvantage`: distinguishing advantage between the real and lazy-ideal worlds.

## Main results

* `Cslib.Crypto.PRF.prfAdvantage_eq_zero_of_isQueryBounded_zero`: a distinguisher making zero
  external queries has advantage zero.
-/

public section

namespace Cslib.Crypto.PRF

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal

variable {Key In Out : Type} [DecidableEq In] [Fintype Out] [Nonempty Out]
  (keyGen : ProbComp Key) (eval : Key → In → Out)

/-- Adaptive single-key lazy-cache PRF experiment comparing `eval key` (`ideal = false`) against a
lazily sampled uniform random function via `Cslib.memoize` (`ideal = true`). -/
@[expose] noncomputable def prfExperiment (D : ProbOracleComp (fun _ : In => Out) Bool)
    (ideal : Bool) : Experiment :=
  if ideal then Prod.fst <$> ((D.runState (memoize fun _ => ProbComp.uniform Out)).run [])
  else keyGen >>= fun key => D.run fun x => pure (eval key x)

/-- Distinguishing advantage of `D` in `prfExperiment`. -/
noncomputable abbrev prfAdvantage (D : ProbOracleComp (fun _ : In => Out) Bool) : ℝ≥0 :=
  Experiment.advantage (prfExperiment keyGen eval D false) (prfExperiment keyGen eval D true)

/-- A distinguisher making zero external queries has zero `prfAdvantage`. -/
theorem prfAdvantage_eq_zero_of_isQueryBounded_zero {D : ProbOracleComp (fun _ : In => Out) Bool}
    (hD : D.IsQueryBounded 0) : prfAdvantage keyGen eval D = 0 := by
  let dummy : In → ProbComp Out := fun _ => pure (Classical.choice inferInstance)
  have hideal : D.runState (memoize fun _ => ProbComp.uniform Out) =
      D.runState fun x => StateT.lift (dummy x) :=
    hD.queriesSatisfy_false.interpret_congr fun q hq => by
      cases q with
      | inl _ => rfl
      | inr _ => exact hq.elim
  rw [prfAdvantage, Experiment.advantage,
    show (prfExperiment keyGen eval D false).eval = (D.run dummy).eval by
      simp only [prfExperiment, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_bind,
        hD.eval_run_eq_of_zero _ dummy, PMF.bind_const]]
  simp only [prfExperiment, ↓reduceIte, hideal, ProbOracleComp.runState_lift, pmf_norm,
    Function.comp_def, show (fun x : Bool => x) = id from rfl, PMF.map_id, Game.advantage_self]

private example :
    let DRep : ProbOracleComp (fun _ : ℕ => Bool) Bool := do
      let y₁ ← ProbOracleComp.query 0
      let y₂ ← ProbOracleComp.query 0
      return decide (y₁ = y₂)
    let DOne : ProbOracleComp (fun _ : ℕ => Bool) Bool := do
      let y ← ProbOracleComp.query 0
      return !y
    prfAdvantage (pure ()) (fun _ (_ : ℕ) => false) (pure true) = 0 ∧
    (prfExperiment (pure ()) (fun _ (_ : ℕ) => false) DRep true).succProbability = 1 ∧
    prfAdvantage (pure ()) (fun _ (_ : ℕ) => false) DOne = 1 / 2 := by
  intro DRep DOne
  refine ⟨prfAdvantage_eq_zero_of_isQueryBounded_zero _ _ (OracleComp.IsCostBounded.pure true 0),
    NNReal.eq ?_, NNReal.eq ?_⟩
  · have hrep : (prfExperiment (pure ()) (fun _ (_ : ℕ) => false) DRep true).eval =
        PMF.pure true := by
      simp only [prfExperiment, ↓reduceIte, DRep, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_pure]
      simp only [StateT.run, memoize, List.lookup_nil, List.lookup_cons, beq_self_eq_true,
        decide_true, pmf_norm, PMF.bind_const]
    simp only [Experiment.succProbability, Game.succProbability, hrep, PMF.pure_apply_self,
      ENNReal.toNNReal_one, NNReal.coe_one]
  · have hreal : (prfExperiment (pure ()) (fun _ (_ : ℕ) => false) DOne false).eval =
        PMF.pure true := by
      simp only [prfExperiment, Bool.false_eq_true, ↓reduceIte, DOne, ProbOracleComp.run_bind,
        ProbOracleComp.run_query, ProbOracleComp.run_pure, Bool.not_false, pmf_norm]
    have hideal : (prfExperiment (pure ()) (fun _ (_ : ℕ) => false) DOne true).eval =
        (PMF.uniformOfFintype Bool).map fun y => !y := by
      simp only [prfExperiment, ↓reduceIte, DOne, ProbOracleComp.runState_bind,
        ProbOracleComp.runState_query, ProbOracleComp.runState_pure, StateT.run_bind,
        StateT.run_pure]
      simp only [StateT.run, memoize, List.lookup_nil, pmf_norm, ProbComp.eval_uniform]
      rfl
    have hmap : ((PMF.uniformOfFintype Bool).map fun y => !y) true = 1 / 2 := by
      rw [show (fun y : Bool => !y) = fun y => decide (y = false) from funext fun y => by
        cases y <;> rfl, Probability.PMF.map_decide_eq_apply_true, PMF.uniformOfFintype_apply,
        Fintype.card_bool, one_div]
      rfl
    rw [prfAdvantage, Experiment.coe_advantage, hreal, hideal, PMF.pure_apply_self, hmap]
    norm_num

end Cslib.Crypto.PRF
