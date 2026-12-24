/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.PRP.Finite
import CslibFrontier.Languages.Probabilistic.Oracle.CoinFixing
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.UniformPoint

/-!
# Bidirectional switching against the forgetful sampler

A `PRP.StrongAdversary D` queries a permutation of a finite type `D` in both directions. This
module bounds how well such an adversary, with private coins and at most `Q` queries, tells a
uniformly random permutation from `RandomPermutation.forgetfulAnswer`, the lazy sampler that keeps
the pairs `(x, y)` it has answered, answers `.forward x` or `.inverse y` from a recorded pair when
there is one, and otherwise with a fresh uniform point of `D`, which may repeat a recorded one. The
forgetful sampler is neither a random function nor a random permutation; it is the object that
`RandomPermutation.abs_sub_uniformPerm_forgetful_le` compares a uniform permutation with, for
deterministic adversaries. The adversary's coins are fixed with
`ProbOracleComp.coinLaw_bind_runWith_fixCoins`, which reduces the bound to that deterministic one.
When `[Subsingleton D]`, the two distributions are identical without any query bound
(`PRP.eval_strongIdealExperiment_eq_forgetful_of_subsingleton`), while for `|D| ≥ 2` the adaptive
`2`-query distinguisher `PRP.strongAdaptiveInverseHitTest` attains the `2.choose 2 / |D| = |D|⁻¹`
bound whenever `step : D → D` has no fixed points.

The bound is information-theoretic: nothing is claimed about running time.

## Main definitions

* `Cslib.Crypto.PRP.strongAdaptiveInverseHitTest`: computable `2`-query forward-then-inverse
  distinguisher parameterized by `x₀ : D` and `step : D → D`.

## Main results

* `PRP.advantage_strongIdealExperiment_forgetful_le`: an adversary making at most `Q` queries has
  advantage at most `Q.choose 2 / |D|` between `PRP.strongIdealExperiment` and its run against the
  forgetful sampler.
* `PRP.eval_strongIdealExperiment_eq_forgetful_of_subsingleton`: exact distribution equality when
  `[Subsingleton D]` (`[Nonempty D]`).
* `PRP.isQueryBounded_strongAdaptiveInverseHitTest`,
  `PRP.advantage_strongAdaptiveInverseHitTest`: exact `|D|⁻¹` bidirectional switching tightness
  at `Q = 2` for every finite domain admitting a fixed-point-free `step : D → D` (in particular,
  every finite type with `|D| ≥ 2`).

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 4.1.3 and Section 4.4.3 (Attack Game 4.3, Theorem 4.6,
  p. 135).
-/

public section

namespace Cslib.Crypto.PRP

open Probability RandomPermutation
open scoped NNReal

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The law of `strongIdealExperiment`: a uniform permutation `π`, then the adversary interpreted
at the `PMF` level against `π` in both directions. -/
theorem eval_strongIdealExperiment (A : StrongAdversary D) :
    ProbComp.eval (strongIdealExperiment A) =
      (PMF.uniformOfFintype (Equiv.Perm D)).bind fun π =>
        OracleComp.interpret
          (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (evalPerm π q)) A := by
  simp only [strongIdealExperiment, ProbComp.eval_bind, ProbComp.eval_uniform,
    ProbOracleComp.eval_run, ProbComp.eval_pure]

variable [Nonempty D]

/-- **Bidirectional switching bound for adversaries with private coins**: an adversary making at
most `Q` queries tells a uniform permutation of `D`, queried in both directions, from the
forgetful lazy sampler with advantage at most `Q.choose 2 / |D|`. -/
theorem advantage_strongIdealExperiment_forgetful_le {A : StrongAdversary D} {Q : ℕ}
    (hQ : A.IsQueryBounded Q) :
    (Game.advantage (ProbComp.eval (strongIdealExperiment A))
      ((ProbOracleComp.runWith forgetfulAnswer A []).map Prod.fst) : ℝ) ≤
      Q.choose 2 / Fintype.card D := by
  rw [eval_strongIdealExperiment,
    ProbOracleComp.table_bind_interpret_eq_coinLaw_bind (PMF.uniformOfFintype (Equiv.Perm D))
      (fun π q => evalPerm π q) A,
    ← ProbOracleComp.coinLaw_bind_runWith_fixCoins, PMF.map_bind]
  refine Game.advantage_bind_le _ _ _ fun ω => ?_
  rw [Game.coe_advantage, div_eq_mul_inv]
  simpa only [Game.succProbability, ENNReal.coe_toNNReal_eq_toReal,
    Probability.PMF.monad_bind_eq_bind, PMF.bind_pure, OracleComp.runWith_eq_run_interpret] using
      abs_sub_uniformPerm_forgetful_le (ProbOracleComp.isQueryBounded_fixCoins hQ ω) PMF.pure true

/-- When `|D| = 1` (`[Subsingleton D]`), `strongIdealExperiment` and `forgetfulAnswer` induce
identical output distributions for every bidirectional adversary without any query bound. -/
theorem eval_strongIdealExperiment_eq_forgetful_of_subsingleton [Subsingleton D]
    (A : StrongAdversary D) :
    ProbComp.eval (strongIdealExperiment A) =
      (ProbOracleComp.runWith forgetfulAnswer A []).map Prod.fst := by
  obtain ⟨d₀⟩ := ‹Nonempty D›
  have hstep : ∀ (q : PermQuery D) (c : Cache D), True →
      (forgetfulAnswer q c).map (fun p => (p.1, ())) =
        (StateT.lift (PMF.pure d₀) : StateT Unit PMF D) () := by
    intro q c _
    have hconst : (fun p : D × Cache D => (p.1, ())) = Function.const (D × Cache D) (d₀, ()) :=
      funext fun p => Prod.ext (Subsingleton.elim _ _) rfl
    rw [hconst, PMF.map_const]
    simp [StateT.lift]
  have hfst := ProbOracleComp.runWith_map_fst_of_invariant forgetfulAnswer
    (fun (_ : PermQuery D) => (StateT.lift (PMF.pure d₀) : StateT Unit PMF D))
    (fun _ => ()) (fun _ => True) (fun _ _ _ _ _ _ => trivial) hstep A [] trivial
  rw [ProbOracleComp.runWith_lift, OracleComp.evalWith_eq_interpret,
    ProbOracleComp.interpret_pure_eq_eval_run, PMF.map_comp] at hfst
  have hperm : ∀ π : Equiv.Perm D, (fun q : PermQuery D => evalPerm π q) = fun _ => d₀ :=
    fun _ => funext fun _ => Subsingleton.elim _ _
  have hideal : ProbComp.eval (strongIdealExperiment A) =
      ProbComp.eval (A.run fun _ => pure d₀) := by
    simp only [strongIdealExperiment, ProbComp.eval_bind, hperm, PMF.bind_const]
  rw [hideal, hfst,
    show (Prod.fst ∘ fun a : Bool => (a, ())) = id from rfl, PMF.map_id]

end Cslib.Crypto.PRP

namespace Cslib.Crypto.PRP

open Probability RandomPermutation
open scoped NNReal

/-- Computable `2`-query strong adversary that queries `y ← forward x₀` and then queries
`x ← inverse (step y)`, outputting `decide (x = x₀)`. When `∀ y, step y ≠ y`, a permutation
never returns `x₀`, whereas `forgetfulAnswer` collides back onto `x₀` with probability `|D|⁻¹`. -/
@[expose] def strongAdaptiveInverseHitTest {D : Type} [DecidableEq D] (x₀ : D) (step : D → D) :
    StrongAdversary D := (do
  let y ← ProbOracleComp.query (spec := PermOracleSpec D) (PermQuery.forward x₀)
  let x ← ProbOracleComp.query (spec := PermOracleSpec D) (PermQuery.inverse (step y))
  pure (decide (x = x₀)) : ProbOracleComp (PermOracleSpec D) Bool)

/-- `strongAdaptiveInverseHitTest x₀ step` makes at most `2` bidirectional queries. -/
theorem isQueryBounded_strongAdaptiveInverseHitTest {D : Type} [DecidableEq D]
    (x₀ : D) (step : D → D) : (strongAdaptiveInverseHitTest x₀ step).IsQueryBounded 2 := by
  change OracleComp.IsCostBounded _ _ (1 + (1 + 0))
  exact (ProbOracleComp.isCostBounded_query _ _).bind fun _ =>
    (ProbOracleComp.isCostBounded_query _ _).bind fun _ => OracleComp.IsCostBounded.pure _ 0

/-- Sharp `2`-query separation for `advantage_strongIdealExperiment_forgetful_le`:
`strongAdaptiveInverseHitTest x₀ step` achieves exact distinguishing advantage
`(Fintype.card D : ℝ≥0)⁻¹` (`= 2.choose 2 / |D|`). -/
theorem advantage_strongAdaptiveInverseHitTest {D : Type} [Fintype D] [DecidableEq D] [Nonempty D]
    (x₀ : D) {step : D → D} (hstep : ∀ y, step y ≠ y) :
    Game.advantage
        (ProbComp.eval (strongIdealExperiment (strongAdaptiveInverseHitTest x₀ step)))
        ((ProbOracleComp.runWith forgetfulAnswer
          (strongAdaptiveInverseHitTest x₀ step) []).map Prod.fst) =
      (Fintype.card D : ℝ≥0)⁻¹ := by
  have hideal :
      ProbComp.eval (strongIdealExperiment (strongAdaptiveInverseHitTest x₀ step)) =
        PMF.pure false := by
    have hπ : ∀ π : Equiv.Perm D,
        ProbComp.eval ((strongAdaptiveInverseHitTest x₀ step).run
          fun q => pure (evalPerm π q)) = PMF.pure false := by
      intro π
      have hne : π.symm (step (π x₀)) ≠ x₀ := fun h =>
        hstep (π x₀) (by simpa using congrArg π h)
      simp [strongAdaptiveInverseHitTest, evalPerm, hne]
    simp only [strongIdealExperiment, ProbComp.eval_bind, hπ, PMF.bind_const]
  have hforg :
      (ProbOracleComp.runWith forgetfulAnswer
        (strongAdaptiveInverseHitTest x₀ step) []).map Prod.fst =
        (PMF.uniformOfFintype D).map (fun x => decide (x = x₀)) := by
    have hf : forgetfulAnswer (PermQuery.forward x₀) ([] : Cache D) =
        (PMF.uniformOfFintype D).map (fun y => (y, [(x₀, y)])) :=
      forgetfulAnswer_forward_of_none rfl
    have hi : ∀ y : D, forgetfulAnswer (PermQuery.inverse (step y)) [(x₀, y)] =
        (PMF.uniformOfFintype D).map (fun x => (x, (x, step y) :: [(x₀, y)])) :=
      fun y => forgetfulAnswer_inverse_of_none (by simp [invLookup, hstep y])
    simp only [strongAdaptiveInverseHitTest, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure, hf, PMF.bind_map,
      PMF.map_bind, Function.comp_def]
    have hinner : (fun y : D =>
        (forgetfulAnswer (PermQuery.inverse (step y)) [(x₀, y)]).bind
          fun p => PMF.map Prod.fst (PMF.pure (decide (p.1 = x₀), p.2))) =
        fun _ => (PMF.uniformOfFintype D).map (fun x => decide (x = x₀)) := by
      funext y
      rw [hi y]
      simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def]
    rw [hinner, PMF.bind_const]
  rw [hideal, hforg, Game.advantage_pure_false_left, ← NNReal.coe_inj, NNReal.coe_inv,
    NNReal.coe_natCast, Game.coe_succProbability, Probability.PMF.map_decide_eq_apply_true,
    PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]

end Cslib.Crypto.PRP
