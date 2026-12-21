/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Experiment
import CslibFrontier.Crypto.Game.Linear
import CslibFrontier.Probability.PMF.Support

/-!
# Witness-search security games

A single-instance witness-search game draws secret or setup state `k ← setup`, hands public
parameters `pub k` to a probabilistic solver `solver : PubKey → ProbComp Witness`, and accepts iff
a computable predicate `Hard k w` returns `true` on the returned witness `w`.

Binding, forgery, collision, and root-extraction games all instantiate this pattern: the setup
distribution may retain trapdoor state (such as a KZG secret exponent `τ` with `pub = KZGSRS.setup`)
or reveal the full sampled parameters (`pub = id`).

## Main definitions

* `Cslib.Crypto.Game.witnessSearch`: single-instance witness-search game over setup law `setup` and
  public projection `pub`.

## Main results

* `Cslib.Crypto.Game.succProbability_witnessSearch_eq_zero`: an unsatisfiable predicate on
  `setup.support` forces zero success probability against every solver.
* `Cslib.Crypto.Game.witnessSearch_eq_pure_true`: a deterministic solver returning an accepted
  witness on `setup.support` forces `witnessSearch` to equal `PMF.pure true`.
* `Cslib.Crypto.Game.succProbability_witnessSearch_le`: deterministic public-key witness extraction
  monotonically bounds success probability in `ℝ≥0`.
-/

public section

namespace Cslib.Crypto.Game

open Cslib.Crypto Cslib.Probability
open scoped NNReal

/-- Single-instance witness-search `Game`: draw setup state `k ← setup`, pass public parameters
`pub k` to `solver`, and accept iff `Hard k w = true`. -/
@[expose] noncomputable def witnessSearch {Key PubKey Witness : Type}
    (setup : PMF Key) (pub : Key → PubKey) (Hard : Key → Witness → Bool)
    (solver : PubKey → ProbComp Witness) : Game :=
  Game.withSetup setup fun k => do
    let w ← solver (pub k)
    return Hard k w

/-- If `Hard k w = false` for every `k ∈ setup.support` and every `w`, then `witnessSearch`
succeeds with probability `0`. -/
theorem succProbability_witnessSearch_eq_zero {Key PubKey Witness : Type}
    {setup : PMF Key} {pub : Key → PubKey} {Hard : Key → Witness → Bool}
    (hfalse : ∀ k ∈ setup.support, ∀ w, Hard k w = false)
    (solver : PubKey → ProbComp Witness) :
    Game.succProbability (witnessSearch setup pub Hard solver) = 0 := by
  have hle : Game.succProbability (witnessSearch setup pub Hard solver) ≤
      Game.succProbability (PMF.pure false) := by
    rw [witnessSearch, Game.withSetup, ← PMF.bind_const setup (PMF.pure false)]
    refine Game.succProbability_bind_mono_on_support setup fun k hk => ?_
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    rw [← PMF.bind_const (ProbComp.eval (solver (pub k))) (PMF.pure false)]
    refine Game.succProbability_bind_mono_on_support _ fun w _ => by simp [hfalse k hk w]
  simpa [Game.succProbability] using hle

/-- If on every `k ∈ setup.support` the solver deterministically returns a witness `w k` accepted by
`Hard k`, then `witnessSearch` equals `PMF.pure true` (succeeding with probability `1`). -/
theorem witnessSearch_eq_pure_true {Key PubKey Witness : Type}
    {setup : PMF Key} {pub : Key → PubKey} {Hard : Key → Witness → Bool}
    {solver : PubKey → ProbComp Witness} (w : Key → Witness)
    (hhard : ∀ k ∈ setup.support, Hard k (w k) = true)
    (hsolver : ∀ k ∈ setup.support, ProbComp.eval (solver (pub k)) = PMF.pure (w k)) :
    witnessSearch setup pub Hard solver = PMF.pure true := by
  simp only [witnessSearch, Game.withSetup]
  exact Cslib.Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => by
    simp [hsolver k hk, hhard k hk]

/-- Deterministic witness-extraction dominance on `witnessSearch`: if a public-key extractor
`extract` maps every accepted `a` (for `k ∈ setup.support`) to a `Q`-witness, then the `P`-game
success probability is at most the `Q`-game success probability of the composed solver. -/
theorem succProbability_witnessSearch_le {Key PubKey A Witness : Type}
    {setup : PMF Key} {pub : Key → PubKey}
    {P : Key → A → Bool} {Q : Key → Witness → Bool}
    (extract : PubKey → A → Witness)
    (himp : ∀ k ∈ setup.support, ∀ a, P k a = true → Q k (extract (pub k) a) = true)
    (solver : PubKey → ProbComp A) :
    Game.succProbability (witnessSearch setup pub P solver) ≤
      Game.succProbability
        (witnessSearch setup pub Q (fun pk => extract pk <$> solver pk)) := by
  simp only [witnessSearch, Game.withSetup, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbComp.eval_map, PMF.bind_map]
  refine Game.succProbability_bind_mono_on_support setup fun k hk =>
    Game.succProbability_bind_mono_on_support _ fun a _ => ?_
  cases h : P k a
  · simp [Game.succProbability]
  · simp [Game.succProbability, himp k hk a h]

end Cslib.Crypto.Game
