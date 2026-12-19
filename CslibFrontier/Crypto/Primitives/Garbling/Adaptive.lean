/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Primitives.Garbling.Foundations

/-!
# Fixed-parameter `Prv1` adaptive privacy game and advantage steps

This module defines the coarse-grained adaptive privacy game `Prv1` after Bellare, Hoang and
Rogaway [BellareHoangRogaway2012b], Section 3.1, Figure 2, at a fixed security parameter `k`,
together with fixed-parameter concrete advantage steps relating `prv1Experiment` to selective
`prvSimExperiment` and `prvIndExperiment`. These advantage equalities and bounds are fixed-parameter
steps; uniform strict-PPT certificates (`isPPT_prvSimToPrv1`, `isPPTOn_prv1SimulatorToPrv`), the
asymptotic notions `Scheme.Prv1Secure` and `Scheme.Prv1SecureUniversal`, and the resulting
asymptotic implications (`Scheme.Prv1Secure.prvSimSecure`,
`Scheme.Prv1SecureUniversal.prvSimSecureUniversal`, yielding `Scheme.PrvIndSecure` via
`Scheme.PrvSimSecure.prvIndSecure`) live in
`CslibFrontier.Crypto.Primitives.Garbling.AdaptiveAsymptotic`.

In the selective privacy game `PrvSim` of [BellareHoangRogaway2012], Section 3.4, the adversary
submits the function description `f` and the input `x` together before seeing the garbled circuit.
In `Prv1` ([BellareHoangRogaway2012b], Section 3.1, Figure 2), the adversary first queries
`Garble(f)` to obtain the garbled function and decoding information `(F, d)`, and only then
adaptively chooses the input `x` in a second query `Input(x)` to obtain the garbled input `X`.

In the simulated world (`b = false`), a two-stage stateful simulator `Prv1Simulator` first produces
`(F, d)` and a simulator state from `Φ(f)`, and then produces `X` from the saved state and the
output `y = ev(f, x)` once `x` is chosen. The adversary has three stages—choosing `f`, choosing `x`
and guessing—so unlike the selective games it is not a `TwoStage` adversary. Every stateful `prv1`
simulator `S` induces a selective `prv.sim` simulator `prv1SimulatorToPrv S` that runs the two
simulator stages back to back, and every selective `prv.sim` adversary `B` embeds into an adaptive
`prv1` adversary `prvSimToPrv1 B` that commits to `x` in its first-stage state. At each fixed
parameter `k`, this embedding preserves the experiment distribution on the nose in both worlds
(`eval_prv1Experiment_prvSimToPrv1`), giving exact advantage equality via `Experiment.advantage`
(`prvSimAdvantage_prv1SimulatorToPrv_eq`) and the factor-of-two relation
(`prvIndAdvantage_eq_two_mul_prv1Advantage`); the sibling module
`CslibFrontier.Crypto.Primitives.Garbling.AdaptiveAsymptotic` supplies the uniform strict-PPT
certificates (`isPPT_prvSimToPrv1`, `isPPTOn_prv1SimulatorToPrv`) and lifts these steps to the
asymptotic implications `Scheme.Prv1Secure.prvSimSecure` and
`Scheme.Prv1SecureUniversal.prvSimSecureUniversal`.

## Main definitions

* `Cslib.Crypto.Garbling.GarbledFn`: the answer `(F, d)` to the `Garble` query.
* `Cslib.Crypto.Garbling.Prv1Adversary`: a fixed-parameter three-stage adaptive privacy adversary.
* `Cslib.Crypto.Garbling.Prv1Simulator`: a fixed-parameter two-stage stateful simulator for `Prv1`.
* `Cslib.Crypto.Garbling.prv1Experiment`: the fixed-parameter `Prv1` game at parameter `k`.
* `Cslib.Crypto.Garbling.prv1SimulatorToPrv`, `Cslib.Crypto.Garbling.prvSimToPrv1`: fixed-parameter
  simulator projection and adversary embedding between selective `prv.sim` and adaptive `prv1`
  (certified uniform strict PPT in `AdaptiveAsymptotic.lean`).

## Main results

* `Cslib.Crypto.Garbling.prv1Advantage_eq_two_mul_guessingAdvantage`: at fixed parameter `k`, the
  `prv1` advantage is twice the bias of the bit-guessing experiment `Experiment.guessBit`.
* `Cslib.Crypto.Garbling.eval_prv1Experiment_prvSimToPrv1`,
  `Cslib.Crypto.Garbling.prvSimAdvantage_prv1SimulatorToPrv_eq`,
  `Cslib.Crypto.Garbling.prvSimAdvantage_prv1SimulatorToPrv_le`: fixed-parameter concrete reduction
  steps equating and bounding the selective `prv.sim` advantage of `B` against
  `prv1SimulatorToPrv S` by the `prv1` advantage of `prvSimToPrv1 B` against `S` (lifted
  asymptotically in `AdaptiveAsymptotic.lean`).
* `Cslib.Crypto.Garbling.prvIndAdvantage_eq_two_mul_prv1Advantage`,
  `Cslib.Crypto.Garbling.prvIndAdvantage_le_two_mul_prv1Advantage`: fixed-parameter concrete
  reduction steps equating and bounding the selective `prv.ind` advantage of `A` by twice the
  `prv1` advantage of `prvSimToPrv1 (prvIndToSim G Φ A)` against every stateful `prv1` simulator
  `S`.

## References

* [M. Bellare, V. T. Hoang, P. Rogaway, *Adaptively Secure Garbling with Applications to
  One-Time Programs and Secure Outsourcing*][BellareHoangRogaway2012b]
* [M. Bellare, V. T. Hoang, P. Rogaway, *Foundations of Garbled Circuits*][BellareHoangRogaway2012]
-/

@[expose] public section

namespace Cslib.Crypto.Garbling

open Probability

variable {Fn Λ σ τ ρ : Type}

/-! ## The `Prv1` adaptive privacy game -/

/-- The answer `(F, d)` to the `Garble(f)` query of `Prv1`: a garbled function and decoding
information, without the garbled input. -/
structure GarbledFn where
  /-- The garbled function `F`. -/
  fn : List Bool
  /-- The decoding information `d`. -/
  decInfo : List Bool
  deriving DecidableEq

/-- A coarse-grained adaptive privacy (`prv1`) adversary at a fixed security parameter (after
[BellareHoangRogaway2012b], Section 3.1, Figure 2): in stage 1 (`Garble`) it chooses a function `f`
and saves a state; given `(F, d)`, in stage 2 (`Input`) it adaptively chooses an input `x` and
saves a state; finally it guesses whether the view is real or simulated from the garbled input `X`
(or `none` when `x` has the wrong length). It has three stages, so it is not a `TwoStage`
adversary, and running time is not tracked. -/
structure Prv1Adversary (Fn σ τ : Type) where
  /-- Stage 1 (`Garble`): choose the function `f` and save a stage-1 state. -/
  chooseFn : ProbComp (Fn × σ)
  /-- Stage 2 (`Input`): from `(F, d)`, adaptively choose the input `x` and save a stage-2
  state. -/
  chooseInput : σ → GarbledFn → ProbComp (List Bool × τ)
  /-- Guess whether the experiment is real or simulated from the garbled input `X` (or `⊥`). -/
  guess : τ → Option (List Bool) → ProbComp Bool

/-- A stateful `prv1` simulator at a fixed security parameter (after [BellareHoangRogaway2012b],
Section 3.1, Figure 2): in the first stage `garble` produces a simulated `(F, d)` together with a
simulator state from `Φ(f)`; in the second stage `input` produces a simulated garbled input `X`
from the saved simulator state and the output `y = ev(f, x)`. Running time is not tracked. -/
structure Prv1Simulator (Λ ρ : Type) where
  /-- Stage 1 (`S(1^k, φ, 0)`): simulate `(F, d)` from `Φ(f)` and save a state. -/
  garble : Λ → ProbComp (GarbledFn × ρ)
  /-- Stage 2 (`S(y, 1)`): simulate `X` from the saved state and `y = ev(f, x)`. -/
  input : ρ → List Bool → ProbComp (List Bool)

/-- Fixed-parameter experiment `b` of the coarse-grained adaptive privacy game `Prv1` (after
[BellareHoangRogaway2012b], Section 3.1, Figure 2): at parameter `k`, for `b = true` the adversary
interacts with the real garbling `G.garble k f` and encoding `G.encode g.encInfo x`; for `b = false`
it interacts with the two-stage stateful simulator `S` on `Φ(f)` and `G.ev f x`. An input `x` of
length different from `G.inLen f` is answered with `none` (`⊥`). -/
noncomputable def prv1Experiment (G : Scheme Fn) (Φ : SideInfo Fn Λ) (k : ℕ)
    (S : Prv1Simulator Λ ρ) (A : Prv1Adversary Fn σ τ) (b : Bool) : Experiment := do
  let (f, st) ← A.chooseFn
  if b then
    let g ← G.garble k f
    let (x, st') ← A.chooseInput st ⟨g.fn, g.decInfo⟩
    if x.length = G.inLen f then
      A.guess st' (some (G.encode g.encInfo x))
    else
      A.guess st' none
  else
    let (garbled, stSim) ← S.garble (Φ.phi f)
    let (x, st') ← A.chooseInput st garbled
    if x.length = G.inLen f then
      let X ← S.input stSim (G.ev f x)
      A.guess st' (some X)
    else
      A.guess st' none

/-- At a fixed security parameter `k`, the `prv1` advantage is twice the bias of the bit-guessing
experiment, matching `|2 Pr[Prv1 = 1] - 1|` for the game of [BellareHoangRogaway2012b], Section
3.1. -/
theorem prv1Advantage_eq_two_mul_guessingAdvantage (G : Scheme Fn) (Φ : SideInfo Fn Λ) (k : ℕ)
    (S : Prv1Simulator Λ ρ) (A : Prv1Adversary Fn σ τ) :
    Experiment.advantage (prv1Experiment G Φ k S A false) (prv1Experiment G Φ k S A true) =
      2 * Game.guessingAdvantage (ProbComp.eval (Experiment.guessBit (prv1Experiment G Φ k S A))) :=
  Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit _

/-! ## Fixed-parameter advantage steps from selective `prv.sim` and `prv.ind` to `prv1` -/

/-- The fixed-parameter selective `prv.sim` simulator induced by a stateful `prv1` simulator `S`
(certified uniform strict PPT by `isPPTOn_prv1SimulatorToPrv` in `AdaptiveAsymptotic.lean`): it runs
stage 1 of `S` on `φ` to obtain `(F, d)` and a state, runs stage 2 of `S` on the state and `y` to
obtain `X`, and returns `(F, X, d)`. -/
noncomputable def prv1SimulatorToPrv (S : Prv1Simulator Λ ρ) : PrvSimulator Λ :=
  fun y φ => do
    let (garbled, stSim) ← S.garble φ
    let X ← S.input stSim y
    pure ⟨garbled.fn, X, garbled.decInfo⟩

/-- The stage-2 state saved by `prvSimToPrv1`: the selective adversary's state together with the
answer `(F, d)` received in stage 1. -/
structure PrvSimToPrv1State (σ : Type) where
  /-- The state of the selective `prv.sim` adversary. -/
  state : σ
  /-- The garbled function `F` and decoding information `d` received from `Garble(f)`. -/
  garbled : GarbledFn

/-- Fixed-parameter embedding of a selective `prv.sim` adversary `B` into an adaptive `prv1`
adversary (certified uniform strict PPT by `isPPT_prvSimToPrv1` in `AdaptiveAsymptotic.lean`):
stage 1 runs `B.choose` to obtain a query `(f, x)` and a state `st` and saves `(x, st)`; stage 2
outputs the pre-selected input `x` and saves `st` with `(F, d)`; stage 3 hands `(F, X, d)` to
`B.guess`. -/
def prvSimToPrv1 (B : PrvSimAdversary Fn σ) :
    Prv1Adversary Fn (List Bool × σ) (PrvSimToPrv1State σ) where
  chooseFn := do
    let (q, st) ← B.choose ()
    pure (q.fn, (q.input, st))
  chooseInput := fun (x, st) garbled => pure (x, ⟨st, garbled⟩)
  guess s X := B.guess s.state (X.map fun X => ⟨s.garbled.fn, X, s.garbled.decInfo⟩)

/-- Fixed-parameter distribution identity (a concrete step relating `prv1` and `prv.sim` after
[BellareHoangRogaway2012b], Section 3.1; lifted asymptotically in `AdaptiveAsymptotic.lean`): at a
fixed security parameter `k`, running `prv1Experiment` on `prvSimToPrv1 B` against `S` has the same
output distribution as running `prvSimExperiment` on `B` against `prv1SimulatorToPrv S`, in both the
real (`b = true`) and simulated (`b = false`) worlds. -/
theorem eval_prv1Experiment_prvSimToPrv1 (G : Scheme Fn) (Φ : SideInfo Fn Λ) (k : ℕ)
    (S : Prv1Simulator Λ ρ) (B : PrvSimAdversary Fn σ) (b : Bool) :
    ProbComp.eval (prv1Experiment G Φ k S (prvSimToPrv1 B) b) =
      ProbComp.eval (prvSimExperiment G Φ k (prv1SimulatorToPrv S) B b) := by
  simp only [prv1Experiment, prvSimExperiment, prvSimToPrv1, prv1SimulatorToPrv,
    Scheme.prvView, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  congr 1 with ⟨q, st⟩ : 1
  by_cases hx : q.input.length = G.inLen q.fn
  · cases b <;> simp [hx, ProbComp.eval_bind]
  · cases b <;> simp [hx, PMF.bind_const]

/-- Fixed-parameter concrete reduction identity between `prv.sim` and `prv1` (after
[BellareHoangRogaway2012b], Section 3.1; lifted asymptotically by
`Scheme.Prv1Secure.prvSimSecure` and `Scheme.Prv1SecureUniversal.prvSimSecureUniversal` in
`AdaptiveAsymptotic.lean`): at a fixed security parameter `k`, the `prv.sim` advantage of `B`
against `prv1SimulatorToPrv S` equals the `prv1` advantage of `prvSimToPrv1 B` against `S`. -/
theorem prvSimAdvantage_prv1SimulatorToPrv_eq (G : Scheme Fn) (Φ : SideInfo Fn Λ) (k : ℕ)
    (S : Prv1Simulator Λ ρ) (B : PrvSimAdversary Fn σ) :
    Experiment.advantage
        (prvSimExperiment G Φ k (prv1SimulatorToPrv S) B false)
        (prvSimExperiment G Φ k (prv1SimulatorToPrv S) B true) =
      Experiment.advantage
        (prv1Experiment G Φ k S (prvSimToPrv1 B) false)
        (prv1Experiment G Φ k S (prvSimToPrv1 B) true) := by
  simp only [Experiment.advantage, eval_prv1Experiment_prvSimToPrv1]

/-- Fixed-parameter concrete advantage bound between `prv.sim` and `prv1` (after
[BellareHoangRogaway2012b], Section 3.1; lifted asymptotically in `AdaptiveAsymptotic.lean`): at a
fixed security parameter `k`, the `prv.sim` advantage of `B` against `prv1SimulatorToPrv S` is at
most the `prv1` advantage of `prvSimToPrv1 B` against `S`. -/
theorem prvSimAdvantage_prv1SimulatorToPrv_le (G : Scheme Fn) (Φ : SideInfo Fn Λ) (k : ℕ)
    (S : Prv1Simulator Λ ρ) (B : PrvSimAdversary Fn σ) :
    Experiment.advantage
        (prvSimExperiment G Φ k (prv1SimulatorToPrv S) B false)
        (prvSimExperiment G Φ k (prv1SimulatorToPrv S) B true) ≤
      Experiment.advantage
        (prv1Experiment G Φ k S (prvSimToPrv1 B) false)
        (prv1Experiment G Φ k S (prvSimToPrv1 B) true) :=
  (prvSimAdvantage_prv1SimulatorToPrv_eq G Φ k S B).le

/-- Fixed-parameter concrete reduction identity between `prv.ind` and `prv1` (combining
[BellareHoangRogaway2012], Proposition 2(1) with [BellareHoangRogaway2012b], Section 3.1; the
asymptotic implication `Scheme.Prv1Secure → Scheme.PrvIndSecure` follows via
`Scheme.Prv1Secure.prvSimSecure.prvIndSecure`): at a fixed security parameter `k`, the `prv.ind`
advantage of `A` equals twice the `prv1` advantage of `prvSimToPrv1 (prvIndToSim G Φ A)` against
every stateful `prv1` simulator `S`. -/
theorem prvIndAdvantage_eq_two_mul_prv1Advantage [DecidableEq Λ] (G : Scheme Fn)
    (Φ : SideInfo Fn Λ) (hCompat : Φ.Compatible G) (k : ℕ) (S : Prv1Simulator Λ ρ)
    (A : PrvIndAdversary Fn σ) :
    Experiment.advantage (prvIndExperiment G Φ k A false) (prvIndExperiment G Φ k A true) =
      2 * Experiment.advantage
        (prv1Experiment G Φ k S (prvSimToPrv1 (prvIndToSim G Φ A)) false)
        (prv1Experiment G Φ k S (prvSimToPrv1 (prvIndToSim G Φ A)) true) := by
  rw [prvIndAdvantage_eq_two_mul_prvSimAdvantage_prvIndToSim G Φ hCompat k (prv1SimulatorToPrv S),
    prvSimAdvantage_prv1SimulatorToPrv_eq]

/-- Fixed-parameter concrete advantage bound between `prv.ind` and `prv1` (combining
[BellareHoangRogaway2012], Proposition 2(1) with [BellareHoangRogaway2012b], Section 3.1; lifted
asymptotically via `Scheme.Prv1Secure.prvSimSecure.prvIndSecure`): at a fixed security parameter
`k`, the `prv.ind` advantage of `A` is at most twice the `prv1` advantage of
`prvSimToPrv1 (prvIndToSim G Φ A)` against every stateful `prv1` simulator `S`. -/
theorem prvIndAdvantage_le_two_mul_prv1Advantage [DecidableEq Λ] (G : Scheme Fn)
    (Φ : SideInfo Fn Λ) (hCompat : Φ.Compatible G) (k : ℕ) (S : Prv1Simulator Λ ρ)
    (A : PrvIndAdversary Fn σ) :
    Experiment.advantage (prvIndExperiment G Φ k A false) (prvIndExperiment G Φ k A true) ≤
      2 * Experiment.advantage
        (prv1Experiment G Φ k S (prvSimToPrv1 (prvIndToSim G Φ A)) false)
        (prv1Experiment G Φ k S (prvSimToPrv1 (prvIndToSim G Φ A)) true) :=
  (prvIndAdvantage_eq_two_mul_prv1Advantage G Φ hCompat k S A).le

end Cslib.Crypto.Garbling
