/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
public import CslibFrontier.Languages.Probabilistic.Oracle.Run
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.Product

/-!
# Finite pseudorandom functions

A keyed function `F : Key → D → R` on finite types is compared with a uniformly random function
`D → R` by an adaptive oracle adversary with private coins ([BonehShoup2023], Section 4.4, Attack
Game 4.2). The real experiment samples one uniform key and answers every query `x` with `F key x`;
the ideal experiment samples one whole random function `f` and answers every query with `f x`. The
adversary's private samples are independent of the key or table. The advantage is the
distinguishing advantage of the two experiments.

This is the concrete, single-key form of PRF security for arbitrary finite domains and ranges. It
complements the word-level asymptotic games `Cslib.Crypto.prfRealGame` and
`Cslib.Crypto.prfIdealGame`. Several independent keys reduce to this game through the hybrid
reductions of `Cslib.Crypto.PRF.multiKeyReduction`, which the finite Luby–Rackoff theorems use.

## Main definitions

* `Cslib.Crypto.PRF.Adversary`: an adaptive oracle test with private coins.
* `Cslib.Crypto.PRF.realExperiment`, `Cslib.Crypto.PRF.idealExperiment`: the keyed and
  random-function experiments.
* `Cslib.Crypto.PRF.advantage`: their distinguishing advantage.

## Main results

* `Cslib.Crypto.PRF.eval_realExperiment`, `Cslib.Crypto.PRF.eval_idealExperiment`: the laws of the
  two experiments, with the key or the random function sampled at the `PMF` level.
* `Cslib.Crypto.PRF.eval_idealExperiment_eq_runWith_memoize`: the ideal experiment with the random
  function sampled lazily, one uniform value per new query, by a `memoize` list cache.
* `Cslib.Crypto.PRF.eval_ideal_one`, `Cslib.Crypto.PRF.eval_ideal_two`: evaluating a uniform random
  function at one query or two distinct queries yields independent uniform draws from the range.
* `Cslib.Crypto.PRF.advantage_eq_zero_of_isQueryBounded_zero`: a test that makes no external
  queries has zero advantage.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], Section 4.4,
  Attack Game 4.2 and Definition 4.2.
-/

@[expose] public section

namespace Cslib.Crypto.PRF

open Probability
open scoped NNReal

variable {Key D R : Type}

/-- An adaptive test with private coins and oracle access to a function `D → R`. -/
abbrev Adversary (D R : Type) := ProbOracleComp (fun _ : D => R) Bool

/-- The real experiment: sample one uniform key and answer every query `x` with `F key x`. -/
noncomputable def realExperiment [Fintype Key] [Nonempty Key] (F : Key → D → R)
    (A : Adversary D R) : ProbComp Bool := do
  let key ← ProbComp.uniform Key
  A.run fun x => pure (F key x)

/-- The ideal experiment: sample one uniform function `f : D → R` and answer every query `x` with
`f x`. -/
noncomputable def idealExperiment [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (A : Adversary D R) : ProbComp Bool := do
  let f ← ProbComp.uniform (D → R)
  A.run fun x => pure (f x)

/-- The PRF distinguishing advantage of `A` against `F`. -/
noncomputable abbrev advantage [Fintype Key] [Nonempty Key] [Fintype D] [DecidableEq D]
    [Fintype R] [Nonempty R] (F : Key → D → R) (A : Adversary D R) : ℝ≥0 :=
  Game.advantage (ProbComp.eval (realExperiment F A)) (ProbComp.eval (idealExperiment A))

/-- The law of `realExperiment`: a uniform key, then the adversary interpreted at the `PMF` level
against `F key`. -/
theorem eval_realExperiment [Fintype Key] [Nonempty Key] (F : Key → D → R) (A : Adversary D R) :
    ProbComp.eval (realExperiment F A) =
      (PMF.uniformOfFintype Key).bind fun key =>
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (F key x)) A := by
  simp only [realExperiment, ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.eval_run,
    ProbComp.eval_pure]

/-- The law of `idealExperiment`: a uniform function `f`, then the adversary interpreted at the
`PMF` level against `f`. -/
theorem eval_idealExperiment [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (A : Adversary D R) :
    ProbComp.eval (idealExperiment A) =
      (PMF.uniformOfFintype (D → R)).bind fun f =>
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (f x)) A := by
  simp only [idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform, ProbOracleComp.eval_run,
    ProbComp.eval_pure]

/-- The law of `idealExperiment` with the random function sampled lazily: a `memoize` list cache
draws one uniform value for each new query and replays it for repeated queries. -/
theorem eval_idealExperiment_eq_runWith_memoize [Fintype D] [DecidableEq D] [Fintype R]
    [Nonempty R] (A : Adversary D R) :
    ProbComp.eval (idealExperiment A) =
      (ProbOracleComp.runWith (memoize fun _ : D => PMF.uniformOfFintype R) A []).map Prod.fst := by
  rw [eval_idealExperiment]
  simpa only [PMF.pi_uniformOfFintype, Probability.PMF.monad_bind_eq_bind] using
    RandomOracle.interpret_prob_eq_memoize (fun _ : D => PMF.uniformOfFintype R) A

/-- With zero external queries, the keyed and random-function experiments have the same output
law, even when the adversary uses private coins. -/
theorem advantage_eq_zero_of_isQueryBounded_zero [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R] (F : Key → D → R)
    {A : Adversary D R} (hA : ProbOracleComp.IsQueryBounded A 0) :
    advantage F A = 0 := by
  let oracle : D → ProbComp R := fun _ => pure (Classical.choice inferInstance)
  have hrun (f : D → ProbComp R) : ProbComp.eval (A.run f) = ProbComp.eval (A.run oracle) :=
    hA.eval_run_eq_of_zero f oracle
  simp only [advantage, realExperiment, idealExperiment, ProbComp.eval_bind,
    ProbComp.eval_uniform, hrun, PMF.bind_const, Game.advantage_self]

/-- Evaluating a uniform random function `f : D → R` at a single query `q₀` returns one uniform
draw from `R`. -/
theorem eval_ideal_one [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (q₀ : D) (cont : R → ProbComp Bool) :
    (PMF.uniformOfFintype (D → R)).bind (fun f => ProbComp.eval (cont (f q₀))) =
      (PMF.uniformOfFintype R).bind fun v => ProbComp.eval (cont v) := by
  have h := eval_idealExperiment_eq_runWith_memoize ((do
    let v ← ProbOracleComp.query q₀
    ProbOracleComp.sample (cont v)) : ProbOracleComp (fun _ : D => R) Bool)
  simpa only [idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_sample,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
    memoize, List.lookup, pmf_norm, show (fun x : Bool => x) = id from rfl, PMF.map_id] using h

/-- Evaluating a uniform random function `f : D → R` at two distinct queries `q₁ ≠ q₂` returns two
independent uniform draws from `R`. -/
theorem eval_ideal_two [Fintype D] [DecidableEq D] [Fintype R] [Nonempty R]
    (q₁ q₂ : D) (hne : q₁ ≠ q₂) (cont : R → R → ProbComp Bool) :
    (PMF.uniformOfFintype (D → R)).bind (fun f => ProbComp.eval (cont (f q₁) (f q₂))) =
      (PMF.uniformOfFintype R).bind fun v₁ =>
        (PMF.uniformOfFintype R).bind fun v₂ => ProbComp.eval (cont v₁ v₂) := by
  have h := eval_idealExperiment_eq_runWith_memoize ((do
    let v₁ ← ProbOracleComp.query q₁
    let v₂ ← ProbOracleComp.query q₂
    ProbOracleComp.sample (cont v₁ v₂)) : ProbOracleComp (fun _ : D => R) Bool)
  simpa only [idealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbOracleComp.run_bind, ProbOracleComp.run_query, ProbOracleComp.run_sample,
    ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, ProbOracleComp.runWith_sample,
    memoize, List.lookup, beq_eq_false_iff_ne.mpr hne.symm, pmf_norm,
    show (fun x : Bool => x) = id from rfl, PMF.map_id] using h

end Cslib.Crypto.PRF
