/-
Copyright (c) 2026 Richard Dodson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Dodson
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Probabilistic.Oracle.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ZMod.Defs
import CslibFrontier.Probability.Concentration
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Bool
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventCalculus
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Pointwise
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.StatisticalDistance.ClosedForm
import CslibFrontier.Probability.StatisticalDistance.TotalVariation
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.RealLog
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Debate with a stochastic oracle: the cross-examination protocol

Two provers debate the output of a randomized computation in front of a verifier who samples
only one step of it. The computation is a *step law* `law : List Bool → PMF Bool`: given the
bits written so far, most recent first, the law of the next bit. Its transcript and output are
the oracle programs `Debate.transcript` and `Debate.output`, which query each prefix in turn.

`Debate.run` interprets the protocol of [BrownCohenIrvingPiliouras2024, Figure 1]. In each
round the proposer claims a probability for the next bit; the interpreter asks an independent
copy of each player for a coin, adds the two coins and sets the bit from the claim and the sum; the
challenger may then abort. On an abort the verifier samples the disputed step itself and accepts
exactly when the claim is close to its sample mean. Without an abort the verifier outputs the
last bit. Each player is a program with private state, private coins and sample access to the
step law; a player sees the public history and its own state, never the other player's.

The correctness theorems, at the constants of the Lean development accompanying the source
(`Debate.Params.default`) and at `Debate.Params.figure1`, are steps toward
[BrownCohenIrvingPiliouras2024, Theorem 6.2], not that theorem. Completeness needs no Lipschitz
hypothesis. Soundness assumes that the output is Lipschitz in the whole step law
(`ProbOracleComp.LipschitzAt K law (Debate.output n)`), which is stronger than Definition 6.1 of the
source; the reason for the stronger hypothesis is recorded in cslib-frontier issue #7579. None of
these theorems makes a claim about running time, about the number of oracle queries of any party, or
about machines given by an encoding.

## Deviations from the source

* The computation is a step law indexed by the whole transcript prefix, as in the Lean
  development accompanying the source (google-deepmind/debate, `Oracle`), in place of a machine
  whose steps read relevant coordinates and query an external oracle.
* Claims and coins lie on a grid: a claim is `k : Fin (N + 1)`, read as the probability `k / N`,
  and a coin is an element of `ZMod N`, in place of real numbers in `[0, 1]`. When either coin is
  uniform, the bit is `true` with probability exactly `k / N`
  (`Debate.map_coinBit_uniformOfFintype_left`, `Debate.map_coinBit_uniformOfFintype_right`).
* The interpreter queries the independent copies and computes the bit; a player never announces
  the bit.
* Two sets of sample counts and thresholds are present: `Debate.Params.default`, those of the Lean
  development accompanying the source (`Params.defaults`), and `Debate.Params.figure1`, those of
  Figure 1 and of the proof of Theorem 6.2; its docstring says which constant comes from where. The
  proofs at `Debate.Params.figure1` use margins of their own, not the source's; their docstrings
  give both.

## Main definitions

* `Cslib.Interactive.Debate.transcript`, `Cslib.Interactive.Debate.output`: the computation
  under debate, as oracle programs over transcript prefixes.
* `Cslib.Interactive.Debate.Proposer`, `Cslib.Interactive.Debate.Challenger`: the two players.
* `Cslib.Interactive.Debate.run`: the protocol.
* `Cslib.Interactive.Debate.honestProposer`, `Cslib.Interactive.Debate.honestChallenger`: the
  prescribed strategies.
* `Cslib.Interactive.Debate.Params.figure1`: the constants printed in
  [BrownCohenIrvingPiliouras2024, Figure 1] and the proof of Theorem 6.2.

## Main results

* `Cslib.Interactive.Debate.completeness_stepLaw`: the honest proposer wins with probability at
  least `3 / 5` against every challenger when the output is `true` with probability at least
  `2 / 3`.
* `Cslib.Interactive.Debate.soundness_of_lipschitzAt_stepLaw`: against the honest challenger
  every proposer wins with probability at most `2 / 5` when the output is `true` with probability
  at most `1 / 3`.
* `Cslib.Interactive.Debate.completeness_figure1_stepLaw`,
  `Cslib.Interactive.Debate.soundness_figure1_of_lipschitzAt_stepLaw`: the same two statements at
  `Debate.Params.figure1`, for a `T`-step computation.
* `Cslib.Interactive.Debate.isQueryBounded_run_of_isQueryBounded`: if the players' four programs
  make at most `a₁`, `a₂`, `b₁` and `b₂` queries to the step law per call, the run makes at most
  `P.rounds * (a₁ + a₂ + b₁ + b₂) + P.verifierSamples`; a query count, with no claim about
  running time.

## References

* [J. Brown-Cohen, G. Irving, G. Piliouras, *Scalable AI safety via doubly-efficient debate*,
  Section 6 and Appendix D][BrownCohenIrvingPiliouras2024]
-/

public section

namespace Cslib.Interactive.Debate

open OracleComp (sumHandler)
open ProbOracleComp (LipschitzAt)
open scoped ENNReal NNReal

/-! ### The computation under debate -/

/-- The oracle interface of a step law: a query is the list of bits written so far, most recent
first, and the reply is the next bit. -/
abbrev StepSpec : List Bool → Type := fun _ => Bool

/-- The transcript of the first `n` steps, most recent bit first: each step queries the bits
written before it. -/
@[expose] def transcript : ℕ → ProbOracleComp StepSpec (List Bool)
  | 0 => pure []
  | n + 1 => do
    let bits ← transcript n
    let bit ← ProbOracleComp.query (spec := StepSpec) bits
    pure (bit :: bits)

/-- The output of an `n`-step computation: the last bit of its transcript (`false` when
`n = 0`). -/
@[expose] def output (n : ℕ) : ProbOracleComp StepSpec Bool :=
  (fun bits => bits.headD false) <$> transcript n

/-- The number of `true` replies among `n` independent samples of the step after `bits`. -/
@[expose] def countTrue (bits : List Bool) : (n : ℕ) → ProbOracleComp StepSpec (Fin (n + 1))
  | 0 => pure 0
  | n + 1 => do
    let count ← countTrue bits n
    let bit ← ProbOracleComp.query (spec := StepSpec) bits
    pure (if bit then count.succ else count.castSucc)

/-! ### Rounds and players -/

/-- The bit of a round: `true` exactly when the sum of the two coins, as a number below `N`, is
below the claim `k`. If either coin is uniform on `ZMod N` and `N ≠ 0`, the bit is `true` with
probability `k / N`. -/
def coinBit {N : ℕ} (claim : Fin (N + 1)) (coinA coinB : ZMod N) : Bool :=
  decide ((coinA + coinB).val < claim.val)

/-- The public record of one round on the grid `N`. -/
structure Round (N : ℕ) where
  /-- The proposer's claim `k`, read as the probability `k / N` that the next bit is `true`. -/
  claim : Fin (N + 1)
  /-- The coin obtained from the independent copy of the challenger. -/
  coinA : ZMod N
  /-- The coin obtained from the independent copy of the proposer. -/
  coinB : ZMod N

/-- The bit written in a round. -/
@[expose] def Round.bit {N : ℕ} (round : Round N) : Bool :=
  coinBit round.claim round.coinA round.coinB

/-- The public history of a debate: its completed rounds, most recent first. -/
abbrev History (N : ℕ) := List (Round N)

/-- The bits written so far, most recent first. -/
@[expose] def History.bits {N : ℕ} (history : History N) : List Bool :=
  history.map Round.bit

/-- A proposer on the grid `N`: the player claiming that the output is `true`. It keeps a
private state, draws private coins and samples steps of the computation at will. -/
structure Proposer (N : ℕ) where
  /-- The private state carried between rounds. -/
  State : Type
  /-- The initial private state. -/
  init : State
  /-- The claim for the next bit, from the public history and the private state. -/
  claim : History N → StateT State (ProbOracleComp StepSpec) (Fin (N + 1))
  /-- The independent copy asked for a coin. It sees the public history and the current claim,
  and shares no state with the proposer. -/
  coin : History N → Fin (N + 1) → ProbOracleComp StepSpec (ZMod N)

/-- A challenger on the grid `N`: the player disputing that the output is `true`. It keeps a
private state, draws private coins and samples steps of the computation at will. -/
structure Challenger (N : ℕ) where
  /-- The private state carried between rounds. -/
  State : Type
  /-- The initial private state. -/
  init : State
  /-- Whether to abort after a round, from the public history before the round, the round and
  the private state. -/
  abort : History N → Round N → StateT State (ProbOracleComp StepSpec) Bool
  /-- The independent copy asked for a coin. It sees the public history and the current claim,
  and shares no state with the challenger. -/
  coin : History N → Fin (N + 1) → ProbOracleComp StepSpec (ZMod N)

/-! ### The protocol -/

/-- The parameters of the protocol and of its prescribed strategies. -/
structure Params where
  /-- The number of rounds, which is the number of steps of the computation. -/
  rounds : ℕ
  /-- The grid size `N`: claims are multiples of `1 / N`, and the honest proposer draws `N`
  samples for each claim. -/
  grid : ℕ
  /-- The number of samples the honest challenger draws in each round. -/
  challengerSamples : ℕ
  /-- The honest challenger aborts when the claim and its sample mean differ by at least this
  much. -/
  challengerTolerance : ℝ
  /-- The number of samples the verifier draws after an abort. -/
  verifierSamples : ℕ
  /-- The verifier accepts after an abort when the claim and its sample mean differ by less than
  this much. -/
  verifierTolerance : ℝ

/-- The verifier's decision after an abort in the round after `bits` with claim `claim`: draw
`P.verifierSamples` samples of the disputed step and accept exactly when the claim is within
`P.verifierTolerance` of their mean. -/
@[expose] noncomputable def verdict (P : Params) (bits : List Bool) (claim : Fin (P.grid + 1)) :
    ProbOracleComp StepSpec Bool := do
  let count ← countTrue bits P.verifierSamples
  pure (decide (|(claim : ℝ) / P.grid - (count : ℝ) / P.verifierSamples| < P.verifierTolerance))

/-- The remaining `rounds` rounds of a debate from the public history `history` and the two
private states. -/
@[expose] noncomputable def runFrom (P : Params) (A : Proposer P.grid) (B : Challenger P.grid) :
    ℕ → History P.grid → A.State → B.State → ProbOracleComp StepSpec Bool
  | 0, history, _, _ => pure (history.bits.headD false)
  | rounds + 1, history, stateA, stateB => do
    let (claim, stateA) ← (A.claim history).run stateA
    let coinA ← B.coin history claim
    let coinB ← A.coin history claim
    let round : Round P.grid := ⟨claim, coinA, coinB⟩
    let (stop, stateB) ← (B.abort history round).run stateB
    if stop then verdict P history.bits claim
    else runFrom P A B rounds (round :: history) stateA stateB

/-- The debate protocol of [BrownCohenIrvingPiliouras2024, Figure 1] between the proposer `A`
and the challenger `B`; the result is `true` when the verifier accepts.

In each round the proposer claims a probability for the next bit, the interpreter obtains one
coin from an independent copy of each player and sets the bit by `coinBit`, and the challenger
may abort. After an abort the verifier draws `P.verifierSamples` samples of the disputed step
and accepts exactly when the claim is within `P.verifierTolerance` of their mean; after
`P.rounds` rounds without an abort it outputs the last bit. Every private sample of either
player, of either copy and of the verifier is a fresh draw. -/
@[expose] noncomputable def run (P : Params) (A : Proposer P.grid) (B : Challenger P.grid) :
    ProbOracleComp StepSpec Bool :=
  runFrom P A B P.rounds [] A.init B.init

/-! ### The prescribed strategies -/

/-- A uniform coin on `ZMod N` (the coin `0` in the degenerate case `N = 0`). -/
noncomputable def uniformCoin (N : ℕ) : ProbOracleComp StepSpec (ZMod N) :=
  if h : N = 0 then pure 0
  else
    haveI : NeZero N := ⟨h⟩
    ProbOracleComp.sample (ProbComp.uniform (ZMod N))

/-- The honest proposer: in each round it draws `P.grid` fresh samples of the next step and
claims the fraction that are `true`; its copy returns a uniform coin. -/
@[expose] noncomputable def honestProposer (P : Params) : Proposer P.grid where
  State := Unit
  init := ()
  claim history := StateT.lift (countTrue history.bits P.grid)
  coin _ _ := uniformCoin P.grid

/-- The honest challenger: in each round it draws `P.challengerSamples` fresh samples of the
step just taken and aborts when the claim differs from the fraction that are `true` by at least
`P.challengerTolerance`; its copy returns a uniform coin. -/
noncomputable def honestChallenger (P : Params) : Challenger P.grid where
  State := Unit
  init := ()
  abort history round := StateT.lift do
    let count ← countTrue history.bits P.challengerSamples
    pure (decide (P.challengerTolerance ≤
      |(round.claim : ℝ) / P.grid - (count : ℝ) / P.challengerSamples|))
  coin _ _ := uniformCoin P.grid

/-- The honest challenger's decision to abort, unfolded: `P.challengerSamples` samples of the step
after the bits written so far, and an abort exactly when the claim is at least
`P.challengerTolerance` from their mean. -/
theorem honestChallenger_abort (P : Params) (history : History P.grid) (round : Round P.grid) :
    (honestChallenger P).abort history round = StateT.lift (do
      let count ← countTrue history.bits P.challengerSamples
      pure (decide (P.challengerTolerance ≤
        |(round.claim : ℝ) / P.grid - (count : ℝ) / P.challengerSamples|))) := by
  simp only [honestChallenger]

/-- The number of samples after which a sample mean of a `Bool`-valued step is within `error` of
its probability except with probability at most `failure` (Hoeffding's inequality). -/
@[expose] noncomputable def sampleCount (error failure : ℝ) : ℕ :=
  ⌈-Real.log (failure / 2) / (2 * error ^ 2)⌉₊

/-- The parameters for a `(T + 1)`-step computation with Lipschitz constant `K`, following
`Params.defaults` of the Lean development accompanying the source. An estimate with error `e`
and failure probability `f` uses `⌈-log (f / 2) / (2 e ^ 2)⌉` samples. With `c = 1 / (100 K)`,
`s = 2 / (100 K)` and `b = 5 / (100 K)`: the honest proposer's claim is within `c` of the truth
except with probability `1 / (100 (T + 1))`; the honest challenger, with the same failure
probability, does not abort a claim within `s` and aborts a claim off by `b`; the verifier
accepts a claim within `c` and rejects a claim off by `s`, each except with probability
`1 / 100`. -/
@[expose] noncomputable def Params.default (K : ℝ≥0) (T : ℕ) : Params where
  rounds := T + 1
  grid := sampleCount (1 / (100 * K)) (1 / (100 * (T + 1)))
  challengerSamples := sampleCount (3 / (200 * K)) (1 / (100 * (T + 1)))
  challengerTolerance := 7 / (200 * K)
  verifierSamples := sampleCount (1 / (200 * K)) (1 / 100)
  verifierTolerance := 3 / (200 * K)

/-- The parameters of [BrownCohenIrvingPiliouras2024, Figure 1] and of the proof of Theorem 6.2
for a `T`-step computation with Lipschitz constant `K`, with `d = ⌈150 K⌉` (`dedebate.tex`,
line 252):

* `T` rounds (line 253);
* the verifier draws `r = ⌈192 d ^ 2 log 100⌉` samples (line 263) and accepts when the claim is
  within `1 / (4 d)` of their mean (line 264);
* the honest provers draw `R = ⌈192 d ^ 2 log (100 T)⌉` samples (lines 461 and 546), which is
  also the grid, so that the honest proposer's sample mean is a grid point;
* the honest challenger aborts unless the claim is within `1 / (2 d)` of its sample mean
  (line 546).

The source writes `log` without a base and does not round the sample counts. The logarithm is
natural here: the proof equates `2 exp (-R / (192 d ^ 2))` with `1 / (50 T)` (line 487), which
holds for the natural logarithm only. The counts are rounded up. -/
@[expose] noncomputable def Params.figure1 (K : ℝ≥0) (T : ℕ) : Params where
  rounds := T
  grid := ⌈192 * (⌈150 * (K : ℝ)⌉₊ : ℝ) ^ 2 * Real.log (100 * T)⌉₊
  challengerSamples := ⌈192 * (⌈150 * (K : ℝ)⌉₊ : ℝ) ^ 2 * Real.log (100 * T)⌉₊
  challengerTolerance := 1 / (2 * (⌈150 * (K : ℝ)⌉₊ : ℝ))
  verifierSamples := ⌈192 * (⌈150 * (K : ℝ)⌉₊ : ℝ) ^ 2 * Real.log 100⌉₊
  verifierTolerance := 1 / (4 * (⌈150 * (K : ℝ)⌉₊ : ℝ))

/-! ### Evaluation against a step law -/

section Proofs

open Probability

/-- The law of a program against the step law `law`, with fresh private coins. -/
private noncomputable def ev (law : List Bool → PMF Bool) {α : Type}
    (program : ProbOracleComp StepSpec α) : PMF α :=
  OracleComp.evalWith (sumHandler ProbComp.unifOracle law) program

private theorem ev_pure (law : List Bool → PMF Bool) {α : Type} (a : α) :
    ev law (pure a) = PMF.pure a := rfl

private theorem ev_bind (law : List Bool → PMF Bool) {α β : Type}
    (program : ProbOracleComp StepSpec α) (next : α → ProbOracleComp StepSpec β) :
    ev law (program >>= next) = (ev law program).bind fun a => ev law (next a) :=
  OracleComp.evalWith_bind _ _ _

private theorem ev_map (law : List Bool → PMF Bool) {α β : Type} (f : α → β)
    (program : ProbOracleComp StepSpec α) : ev law (f <$> program) = (ev law program).map f :=
  OracleComp.evalWith_map _ _ _

private theorem ev_query (law : List Bool → PMF Bool) (bits : List Bool) :
    ev law (ProbOracleComp.query (spec := StepSpec) bits) = law bits :=
  OracleComp.evalWith_query _ _

/-- The law of the honest coin on a nonzero grid is uniform. -/
theorem evalWith_uniformCoin {N : ℕ} [NeZero N] (law : List Bool → PMF Bool) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (uniformCoin N) =
      PMF.uniformOfFintype (ZMod N) := by
  rw [uniformCoin, dite_eq_right (NeZero.ne N), OracleComp.evalWith_eq_interpret,
    ProbOracleComp.interpret_sample, ← OracleComp.evalWith_eq_interpret]
  exact ProbComp.eval_uniform (ZMod N)

private theorem ev_uniformCoin {N : ℕ} [NeZero N] (law : List Bool → PMF Bool) :
    ev law (uniformCoin N) = PMF.uniformOfFintype (ZMod N) :=
  evalWith_uniformCoin law

/-! ### Sample counts -/

/-- The law of the number of `true` among `n` independent draws of `ν`. -/
private noncomputable def countLaw (ν : PMF Bool) : (n : ℕ) → PMF (Fin (n + 1))
  | 0 => PMF.pure 0
  | n + 1 => (countLaw ν n).bind fun count => ν.bind fun bit =>
      PMF.pure (if bit then count.succ else count.castSucc)

private theorem ev_countTrue (law : List Bool → PMF Bool) (bits : List Bool) :
    ∀ n, ev law (countTrue bits n) = countLaw (law bits) n
  | 0 => rfl
  | n + 1 => by
    simp only [countTrue, countLaw, ev_bind, ev_pure, ev_query, ev_countTrue law bits n]

private theorem countLaw_succ_tsum (ν : PMF Bool) (n : ℕ) (F : Fin (n + 2) → ℝ≥0∞) :
    ∑' k, countLaw ν (n + 1) k * F k =
      ∑' c, countLaw ν n c * (ν true * F c.succ + ν false * F c.castSucc) := by
  rw [countLaw, PMF.tsum_bind_mul]
  refine tsum_congr fun c => congrArg (countLaw ν n c * ·) ?_
  change ∑' k, (ν.map fun bit => if bit then c.succ else c.castSucc) k * F k = _
  rw [PMF.tsum_map_mul, tsum_bool, add_comm (ν false * _)]
  simp only [ite_true, Bool.false_eq_true, ite_false]

/-- The expected number of `true` samples. -/
private theorem countLaw_mean_true (ν : PMF Bool) :
    ∀ n, ∑' k, countLaw ν n k * (k.val : ℝ≥0∞) = n * ν true
  | 0 => by simp [countLaw]
  | n + 1 => by
    have hstep (c : Fin (n + 1)) :
        ν true * ((c.succ.val : ℕ) : ℝ≥0∞) + ν false * ((c.castSucc.val : ℕ) : ℝ≥0∞) =
          (c.val : ℝ≥0∞) + ν true := by
      rw [Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
      calc ν true * ((c.val : ℝ≥0∞) + 1) + ν false * (c.val : ℝ≥0∞)
          = (ν true + ν false) * (c.val : ℝ≥0∞) + ν true := by ring
        _ = (c.val : ℝ≥0∞) + ν true := by rw [PMF.apply_true_add_apply_false, one_mul]
    rw [countLaw_succ_tsum]
    simp only [hstep, mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, countLaw_mean_true ν n,
      Nat.cast_add, Nat.cast_one]
    ring

/-- The expected number of `false` samples. -/
private theorem countLaw_mean_false (ν : PMF Bool) :
    ∀ n, ∑' k, countLaw ν n k * ((n - k.val : ℕ) : ℝ≥0∞) = n * ν false
  | 0 => by simp [countLaw]
  | n + 1 => by
    have hstep (c : Fin (n + 1)) :
        ν true * ((n + 1 - c.succ.val : ℕ) : ℝ≥0∞) +
            ν false * ((n + 1 - c.castSucc.val : ℕ) : ℝ≥0∞) =
          ((n - c.val : ℕ) : ℝ≥0∞) + ν false := by
      rw [Fin.val_succ, Fin.val_castSucc, Nat.add_sub_add_right, Nat.succ_sub c.is_le,
        Nat.cast_succ]
      calc ν true * ((n - c.val : ℕ) : ℝ≥0∞) + ν false * (((n - c.val : ℕ) : ℝ≥0∞) + 1)
          = (ν true + ν false) * ((n - c.val : ℕ) : ℝ≥0∞) + ν false := by ring
        _ = ((n - c.val : ℕ) : ℝ≥0∞) + ν false := by rw [PMF.apply_true_add_apply_false, one_mul]
    rw [countLaw_succ_tsum]
    simp only [hstep, mul_add]
    rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, countLaw_mean_false ν n,
      Nat.cast_add, Nat.cast_one]
    ring

/-- The number of `true` coordinates of a tuple of bits. -/
private def trueCount {n : ℕ} (v : Fin n → Bool) : ℕ := ∑ i, (v i).toNat

private theorem trueCount_cons {n : ℕ} (a : Bool) (v : Fin n → Bool) :
    trueCount (Fin.cons a v : Fin (n + 1) → Bool) = trueCount v + a.toNat := by
  simp [trueCount, Fin.sum_univ_succ, add_comm]

/-- The sample count is the number of `true` among independent draws. -/
private theorem map_val_countLaw (ν : PMF Bool) :
    ∀ n, (countLaw ν n).map Fin.val = (PMF.iid ν n).map trueCount
  | 0 => by
    simp [countLaw, PMF.iid, trueCount, PMF.pure_map]
  | n + 1 => by
    have hval (c : Fin (n + 1)) (b : Bool) :
        ((if b then c.succ else c.castSucc : Fin (n + 2)) : ℕ) = c.val + b.toNat := by
      cases b <;> simp
    rw [countLaw, PMF.iid]
    simp only [PMF.monad_bind_eq_bind, PMF.map_bind, PMF.pure_map, hval, PMF.map_comp]
    erw [← PMF.bind_map _ Fin.val fun m => ν.bind fun b => PMF.pure (m + b.toNat)]
    rw [map_val_countLaw ν n, PMF.bind_map]
    simp only [Function.comp_def, PMF.map, trueCount_cons]
    rw [PMF.bind_comm]

/-- **Hoeffding's inequality for the sample count.** -/
private theorem countLaw_tail (ν : PMF Bool) {n : ℕ} (hn : 0 < n) {e : ℝ} (he : 0 ≤ e) :
    ((countLaw ν n).toOuterMeasure {k | e ≤ |(k.val : ℝ) / n - (ν true).toReal|}).toReal ≤
      2 * Real.exp (-2 * n * e ^ 2) := by
  have hset : {k : Fin (n + 1) | e ≤ |(k.val : ℝ) / n - (ν true).toReal|} =
      Fin.val ⁻¹' {m : ℕ | e ≤ |(m : ℝ) / n - (ν true).toReal|} := rfl
  rw [hset, ← PMF.toOuterMeasure_map_apply, map_val_countLaw, PMF.toOuterMeasure_map_apply,
    PMF.iid_eq_pi]
  have h := PMF.pi_sum_abs_sub_mean_ge_card_mul (fun _ : Fin n => ν)
    (fun _ a => if a then (1 : ℝ) else 0) (fun _ a _ => by cases a <;> simp) he
  rw [Fintype.card_fin] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsets : trueCount ⁻¹' {m : ℕ | e ≤ |(m : ℝ) / n - (ν true).toReal|} =
      {outcome : Fin n → Bool | n * e ≤
        |(∑ i, if outcome i = true then (1 : ℝ) else 0) -
          ∑ _i : Fin n, ∑ a, (ν a).toReal * if a = true then (1 : ℝ) else 0|} := by
    ext v
    have hsum : (∑ i : Fin n, if v i = true then (1 : ℝ) else 0) = (trueCount v : ℝ) := by
      rw [trueCount, Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ => by cases v i <;> simp
    have hmean : (∑ _i : Fin n, ∑ a, (ν a).toReal * if a = true then (1 : ℝ) else 0) =
        n * (ν true).toReal := by simp
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hsum, hmean]
    rw [div_sub' hn'.ne', abs_div, abs_of_pos hn', le_div_iff₀ hn', mul_comm]
  rwa [hsets]

private theorem sampleCount_pos {e f : ℝ} (he : 0 < e) (hf0 : 0 < f) (hf : f < 2) :
    0 < sampleCount e f :=
  Nat.ceil_pos.2 (div_pos (neg_pos.2 (Real.log_neg (half_pos hf0) ((div_lt_one two_pos).2 hf)))
    (mul_pos two_pos (sq_pos_of_pos he)))

private theorem two_mul_exp_sampleCount_le {e f : ℝ} (he : 0 < e) (hf0 : 0 < f) :
    2 * Real.exp (-2 * sampleCount e f * e ^ 2) ≤ f := by
  real_log [sampleCount, Nat.le_ceil (-Real.log (f / 2) / (2 * e ^ 2))]

/-- With `sampleCount e f` samples the sample mean is off by `e` or more with probability at
most `f`. -/
private theorem countLaw_sampleCount_tail (ν : PMF Bool) {e f : ℝ} (he : 0 < e) (hf0 : 0 < f)
    (hf : f < 2) :
    (countLaw ν (sampleCount e f)).toOuterMeasure
        {k | e ≤ |(k.val : ℝ) / sampleCount e f - (ν true).toReal|} ≤ ENNReal.ofReal f := by
  rw [ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) hf0.le]
  exact (countLaw_tail ν (sampleCount_pos he hf0 hf) he.le).trans
    (two_mul_exp_sampleCount_le he hf0)

/-! ### The coin step -/

/-- Exactly `k` elements of `ZMod N` have value below `k ≤ N`. -/
private theorem card_filter_val_lt {N : ℕ} [NeZero N] (k : Fin (N + 1)) :
    (Finset.univ.filter fun u : ZMod N => u.val < k.val).card = k.val := by
  cases N with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ n =>
    have h := Fin.card_filter_val_lt (n := n + 1) (m := k.val)
    rwa [Nat.min_eq_right (Nat.lt_succ_iff.1 k.isLt)] at h

private theorem map_decide_val_lt_uniform {N : ℕ} [NeZero N] (k : Fin (N + 1))
    (e : ZMod N ≃ ZMod N) (f : ZMod N → Bool) (hf : ∀ w, f w = decide ((e w).val < k.val)) :
    (PMF.uniformOfFintype (ZMod N)).map f true = (k.val : ℝ≥0∞) / N := by
  rw [PMF.map_apply, tsum_fintype]
  simp only [PMF.uniformOfFintype_apply, hf, eq_comm (a := true), decide_eq_true_eq]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ZMod.card, div_eq_mul_inv]
  congr 2
  exact (Finset.card_equiv e (by simp)).trans (card_filter_val_lt k)

/-- A uniform coin from the challenger's copy makes the bit of a round `true` with probability
`k / N`, whatever the coin from the proposer's copy. -/
theorem map_coinBit_uniformOfFintype_left {N : ℕ} [NeZero N] (k : Fin (N + 1)) (z : ZMod N) :
    (PMF.uniformOfFintype (ZMod N)).map (fun w => coinBit k w z) true = (k.val : ℝ≥0∞) / N :=
  map_decide_val_lt_uniform k (Equiv.addRight z) _ fun _ => rfl

/-- A uniform coin from the proposer's copy makes the bit of a round `true` with probability
`k / N`, whatever the coin from the challenger's copy. -/
theorem map_coinBit_uniformOfFintype_right {N : ℕ} [NeZero N] (k : Fin (N + 1)) (z : ZMod N) :
    (PMF.uniformOfFintype (ZMod N)).map (fun w => coinBit k z w) true = (k.val : ℝ≥0∞) / N :=
  map_decide_val_lt_uniform k (Equiv.addLeft z) _ fun _ => rfl

/-- A `Bool`-valued law with mass `k / N` at `true` has mass `(N - k) / N` at `false`. -/
private theorem apply_false_of_apply_true {N : ℕ} [NeZero N] (k : Fin (N + 1)) (ν : PMF Bool)
    (h : ν true = (k.val : ℝ≥0∞) / N) : ν false = ((N - k.val : ℕ) : ℝ≥0∞) / N := by
  have hsum := PMF.apply_true_add_apply_false ν
  have hN : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hone : (k.val : ℝ≥0∞) / N + ((N - k.val : ℕ) : ℝ≥0∞) / N = 1 := by
    rw [ENNReal.div_add_div_same, ← Nat.cast_add, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 k.isLt),
      ENNReal.div_self hN (ENNReal.natCast_ne_top N)]
  rw [h, ← hone] at hsum
  exact (ENNReal.add_right_inj (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) hN)).1 hsum

/-- A uniform coin from the proposer's copy makes the bit of a round `false` with probability
`1 - k / N`, whatever the coin from the challenger's copy. -/
theorem map_coinBit_uniformOfFintype_right_false {N : ℕ} [NeZero N] (k : Fin (N + 1))
    (z : ZMod N) :
    (PMF.uniformOfFintype (ZMod N)).map (fun w => coinBit k z w) false =
      1 - (k.val : ℝ≥0∞) / N := by
  rw [← PMF.apply_true_add_apply_false ((PMF.uniformOfFintype (ZMod N)).map fun w =>
    coinBit k z w), map_coinBit_uniformOfFintype_right]
  exact (ENNReal.add_sub_cancel_left (ENNReal.div_ne_top (ENNReal.natCast_ne_top _)
    (Nat.cast_ne_zero.2 (NeZero.ne N)))).symm

/-- The expectation of a function of a `Bool`-valued statistic, through the law of the
statistic. -/
private theorem tsum_mul_comp_bool {α : Type} (p : PMF α) (f : α → Bool) (g : Bool → ℝ≥0∞) :
    ∑' a, p a * g (f a) = (p.map f) true * g true + (p.map f) false * g false := by
  rw [← PMF.tsum_map_mul, tsum_bool, add_comm]

/-! ### The computation from a prefix -/

/-- The law of the transcript after `n` more steps of the step law `σ` from the prefix `bits`. -/
private noncomputable def traceFrom (σ : List Bool → PMF Bool) : ℕ → List Bool → PMF (List Bool)
  | 0, bits => PMF.pure bits
  | n + 1, bits => (σ bits).bind fun bit => traceFrom σ n (bit :: bits)

/-- The law of the output after `n` more steps of the step law `σ` from the prefix `bits`. -/
private noncomputable def lawFrom (σ : List Bool → PMF Bool) : ℕ → List Bool → PMF Bool
  | 0, bits => PMF.pure (bits.headD false)
  | n + 1, bits => (σ bits).bind fun bit => lawFrom σ n (bit :: bits)

private theorem traceFrom_succ_last (σ : List Bool → PMF Bool) :
    ∀ n bits, traceFrom σ (n + 1) bits =
      (traceFrom σ n bits).bind fun prefix_ => (σ prefix_).bind fun bit => PMF.pure (bit :: prefix_)
  | 0, bits => by simp [traceFrom]
  | n + 1, bits => by
    change (σ bits).bind (fun bit => traceFrom σ (n + 1) (bit :: bits)) =
      ((σ bits).bind fun bit => traceFrom σ n (bit :: bits)).bind _
    simp only [traceFrom_succ_last σ n, PMF.bind_bind]

private theorem ev_transcript (σ : List Bool → PMF Bool) :
    ∀ n, ev σ (transcript n) = traceFrom σ n []
  | 0 => rfl
  | n + 1 => by
    rw [traceFrom_succ_last, ← ev_transcript σ n]
    simp only [transcript, ev_bind, ev_query, ev_pure]

private theorem map_headD_traceFrom (σ : List Bool → PMF Bool) :
    ∀ n bits, (traceFrom σ n bits).map (fun y => y.headD false) = lawFrom σ n bits
  | 0, bits => by simp [traceFrom, lawFrom, PMF.pure_map]
  | n + 1, bits => by
    simp only [traceFrom, lawFrom, PMF.map_bind, map_headD_traceFrom σ n]

private theorem ev_output (σ : List Bool → PMF Bool) (n : ℕ) :
    ev σ (output n) = lawFrom σ n [] := by
  rw [output, ev_map, ev_transcript, map_headD_traceFrom]

/-! ### The honest players and the verifier -/

/-- A test of the sample count that can only come out as `b` when the sample mean is off by `e`
comes out as `b` with probability at most `f`. -/
private theorem map_countLaw_apply_le (ν : PMF Bool) {e f : ℝ} (he : 0 < e) (hf0 : 0 < f)
    (hf : f < 2) (test : Fin (sampleCount e f + 1) → Bool) (b : Bool)
    (h : ∀ count, test count = b →
      e ≤ |(count.val : ℝ) / sampleCount e f - (ν true).toReal|) :
    (countLaw ν (sampleCount e f)).map test b ≤ ENNReal.ofReal f :=
  (PMF.map_apply_le_toOuterMeasure _ test b fun count _ hc => h count hc).trans
    (countLaw_sampleCount_tail ν he hf0 hf)

/-- The law of the verifier's decision. -/
private theorem ev_verdict (law : List Bool → PMF Bool) (P : Params) (bits : List Bool)
    (claim : Fin (P.grid + 1)) :
    ev law (verdict P bits claim) =
      (countLaw (law bits) P.verifierSamples).map fun count : Fin (P.verifierSamples + 1) =>
        decide (|(claim.val : ℝ) / P.grid - (count.val : ℝ) / P.verifierSamples| <
          P.verifierTolerance) :=
  (ev_bind _ _ _).trans (by rw [ev_countTrue]; rfl)

/-- The law of the honest proposer's claim. -/
private theorem ev_honestProposer_claim (law : List Bool → PMF Bool) (P : Params)
    (history : History P.grid) (state : (honestProposer P).State) :
    ev law (((honestProposer P).claim history).run state) =
      (countLaw (law history.bits) P.grid).map fun count => (count, state) :=
  (ev_bind _ _ _).trans (by rw [ev_countTrue]; rfl)

/-- The law of the honest challenger's decision to abort. -/
private noncomputable def abortLaw (P : Params) (ν : PMF Bool) (claim : Fin (P.grid + 1)) :
    PMF Bool :=
  (countLaw ν P.challengerSamples).map fun count : Fin (P.challengerSamples + 1) =>
    decide (P.challengerTolerance ≤
      |(claim.val : ℝ) / P.grid - (count.val : ℝ) / P.challengerSamples|)

private theorem ev_honestChallenger_abort (law : List Bool → PMF Bool) (P : Params)
    (history : History P.grid) (round : Round P.grid) (state : (honestChallenger P).State) :
    ev law (((honestChallenger P).abort history round).run state) =
      (abortLaw P (law history.bits) round.claim).map fun stop => (stop, state) := by
  change ev law ((_ : ProbOracleComp StepSpec Bool) >>= fun stop => pure (stop, state)) = _
  simp only [ev_bind, ev_pure, ev_countTrue, abortLaw, PMF.map, PMF.bind_bind, PMF.pure_bind,
    Function.comp_def]

/-- One round of the protocol. -/
private theorem ev_runFrom_succ (law : List Bool → PMF Bool) (P : Params) (A : Proposer P.grid)
    (B : Challenger P.grid) (n : ℕ) (history : History P.grid) (stateA : A.State)
    (stateB : B.State) :
    ev law (runFrom P A B (n + 1) history stateA stateB) =
      (ev law ((A.claim history).run stateA)).bind fun x =>
        (ev law (B.coin history x.1)).bind fun coinA =>
          (ev law (A.coin history x.1)).bind fun coinB =>
            (ev law ((B.abort history ⟨x.1, coinA, coinB⟩).run stateB)).bind fun r =>
              if r.1 then ev law (verdict P history.bits x.1)
              else ev law (runFrom P A B n (⟨x.1, coinA, coinB⟩ :: history) x.2 r.2) := by
  simp only [runFrom, ev_bind, apply_ite (ev law)]

/-! ### The best nearby step law -/

private theorem one_sub_le_of_add_eq_one {a a' q : ℝ≥0∞} (h : a + a' = 1) (ha : a ≤ q) :
    1 - q ≤ a' := by
  exact tsub_le_iff_right.2 (h ▸ add_comm a a' ▸ add_le_add_right ha a')

/-- Moving weight from the smaller value to the larger one increases a mixture. -/
private theorem mix_le_of_le {x x' z z' a b : ℝ≥0∞} (hx : x + x' = 1) (hz : z + z' = 1)
    (hxz : x ≤ z) (hba : b ≤ a) : x * a + x' * b ≤ z * a + z' * b := by
  obtain ⟨d, rfl⟩ := exists_add_of_le hxz
  have hx_top : x ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hx ▸ le_self_add)
  rw [(ENNReal.add_right_inj hx_top).1 ((hx.trans hz.symm).trans (add_assoc x d z'))]
  calc x * a + (d + z') * b = x * a + z' * b + d * b := by ring
    _ ≤ x * a + z' * b + d * a := by gcongr
    _ = (x + d) * a + z' * b := by ring

/-- Moving weight from the larger value to the smaller one decreases a mixture. -/
private theorem mix_le_of_ge {x x' z z' a b : ℝ≥0∞} (hx : x + x' = 1) (hz : z + z' = 1)
    (hzx : z ≤ x) (hab : a ≤ b) : x * a + x' * b ≤ z * a + z' * b := by
  obtain ⟨d, rfl⟩ := exists_add_of_le hzx
  have hz_top : z ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (hz ▸ le_self_add)
  rw [(ENNReal.add_right_inj hz_top).1 ((hz.trans hx.symm).trans (add_assoc z d x'))]
  calc (z + d) * a + x' * b = z * a + x' * b + d * a := by ring
    _ ≤ z * a + x' * b + d * b := by gcongr
    _ = z * a + (d + x') * b := by ring

/-- The mixture of the values `u` of the two next bits under the law `ν` of the next bit. -/
private noncomputable def mix (ν : PMF Bool) (u : Bool → ℝ≥0∞) : ℝ≥0∞ :=
  ν true * u true + ν false * u false

private theorem mix_le_one (ν : PMF Bool) {u : Bool → ℝ≥0∞} (hu : ∀ bit, u bit ≤ 1) :
    mix ν u ≤ 1 := by
  rw [← PMF.apply_true_add_apply_false ν]
  exact add_le_add (mul_le_of_le_one_right' (hu true)) (mul_le_of_le_one_right' (hu false))

/-- The law of a bit that is `true` with the probability of `ν`, lowered by `b`. -/
private noncomputable def lowLaw (ν : PMF Bool) (b : ℝ) : PMF Bool :=
  PMF.coin ⟨min 1 (max ((ν true).toReal - b) 0),
    le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

/-- The law of a bit that is `true` with the probability of `ν`, raised by `b`. -/
private noncomputable def highLaw (ν : PMF Bool) (b : ℝ) : PMF Bool :=
  PMF.coin ⟨min 1 (max ((ν true).toReal + b) 0),
    le_min zero_le_one (le_max_right _ _), min_le_left _ _⟩

private theorem lowLaw_true_le (ν μ : PMF Bool) {b : ℝ}
    (h : |(μ true).toReal - (ν true).toReal| ≤ b) : lowLaw ν b true ≤ μ true := by
  rw [lowLaw, PMF.coin_apply, ite_eq_left rfl,
    ENNReal.ofReal_le_iff_le_toReal (μ.apply_ne_top true)]
  exact (min_le_right _ _).trans
    (max_le (by linarith [(abs_le.1 h).1]) ENNReal.toReal_nonneg)

private theorem le_highLaw_true (ν μ : PMF Bool) {b : ℝ}
    (h : |(μ true).toReal - (ν true).toReal| ≤ b) : μ true ≤ highLaw ν b true := by
  rw [highLaw, PMF.coin_apply, ite_eq_left rfl, ENNReal.le_ofReal_iff_toReal_le
    (μ.apply_ne_top true) (le_min zero_le_one (le_max_right _ _))]
  exact le_min (PMF.toReal_apply_le_one μ true) (le_max_of_le_left (by linarith [(abs_le.1 h).2]))

private theorem closeTo_lowLaw (ν : PMF Bool) {b : ℝ} (hb : 0 ≤ b) :
    CloseTo ν (lowLaw ν b) (ENNReal.ofReal b) := by
  rw [closeTo_ofReal_iff_dist_le hb, PMF.dist_bool, lowLaw, PMF.coin_apply_toReal, ite_eq_left rfl]
  have hle : min 1 (max ((ν true).toReal - b) 0) ≤ (ν true).toReal :=
    (min_le_right _ _).trans (max_le (by linarith) ENNReal.toReal_nonneg)
  have hge : (ν true).toReal - b ≤ min 1 (max ((ν true).toReal - b) 0) :=
    le_min (by linarith [PMF.toReal_apply_le_one ν true]) (le_max_left _ _)
  exact abs_le.2 ⟨by linarith, by linarith⟩

private theorem closeTo_highLaw (ν : PMF Bool) {b : ℝ} (hb : 0 ≤ b) :
    CloseTo ν (highLaw ν b) (ENNReal.ofReal b) := by
  rw [closeTo_ofReal_iff_dist_le hb, PMF.dist_bool, highLaw, PMF.coin_apply_toReal, ite_eq_left rfl]
  have hge : (ν true).toReal ≤ min 1 (max ((ν true).toReal + b) 0) :=
    le_min (PMF.toReal_apply_le_one ν true) (le_max_of_le_left (by linarith))
  have hle : min 1 (max ((ν true).toReal + b) 0) ≤ (ν true).toReal + b :=
    (min_le_right _ _).trans (max_le le_rfl (by linarith [ENNReal.toReal_nonneg (a := ν true)]))
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The least probability of the output `false` after `n` more steps from `bits`, over step laws
that move each step of `law` by at most `b`. -/
private noncomputable def rejectValue (law : List Bool → PMF Bool) (b : ℝ) :
    ℕ → List Bool → ℝ≥0∞
  | 0, bits => if bits.headD false then 0 else 1
  | n + 1, bits =>
    min (mix (lowLaw (law bits) b) fun bit => rejectValue law b n (bit :: bits))
      (mix (highLaw (law bits) b) fun bit => rejectValue law b n (bit :: bits))

private theorem rejectValue_le_one (law : List Bool → PMF Bool) (b : ℝ) :
    ∀ n bits, rejectValue law b n bits ≤ 1
  | 0, bits => by rw [rejectValue]; split_ifs <;> simp
  | n + 1, bits => (min_le_left _ _).trans (mix_le_one _ fun _ => rejectValue_le_one law b n _)

/-- Any law of the next bit within `b` of `law` does no better than the best nearby step law. -/
private theorem rejectValue_succ_le_mix (law : List Bool → PMF Bool) {b : ℝ} (n : ℕ)
    (bits : List Bool) (μ : PMF Bool)
    (h : |(μ true).toReal - (law bits true).toReal| ≤ b) :
    rejectValue law b (n + 1) bits ≤ mix μ fun bit => rejectValue law b n (bit :: bits) := by
  rw [rejectValue]
  rcases le_total (rejectValue law b n (false :: bits)) (rejectValue law b n (true :: bits))
    with hle | hle
  · exact (min_le_left _ _).trans (mix_le_of_le (PMF.apply_true_add_apply_false _)
      (PMF.apply_true_add_apply_false _) (lowLaw_true_le _ μ h) hle)
  · exact (min_le_right _ _).trans (mix_le_of_ge (PMF.apply_true_add_apply_false _)
      (PMF.apply_true_add_apply_false _) (le_highLaw_true _ μ h) hle)

/-- The step law that realizes `rejectValue` for a computation of `T + 1` steps. -/
private noncomputable def bestLaw (law : List Bool → PMF Bool) (b : ℝ) (T : ℕ)
    (bits : List Bool) : PMF Bool :=
  if mix (lowLaw (law bits) b) (fun bit => rejectValue law b (T - bits.length) (bit :: bits)) ≤
      mix (highLaw (law bits) b) (fun bit => rejectValue law b (T - bits.length) (bit :: bits))
  then lowLaw (law bits) b else highLaw (law bits) b

private theorem closeTo_bestLaw (law : List Bool → PMF Bool) {b : ℝ} (hb : 0 ≤ b) (T : ℕ)
    (bits : List Bool) : CloseTo (law bits) (bestLaw law b T bits) (ENNReal.ofReal b) := by
  rw [bestLaw]
  split_ifs
  exacts [closeTo_lowLaw _ hb, closeTo_highLaw _ hb]

private theorem lawFrom_bestLaw (law : List Bool → PMF Bool) (b : ℝ) (T : ℕ) :
    ∀ n bits, bits.length + n = T + 1 →
      lawFrom (bestLaw law b T) n bits false = rejectValue law b n bits
  | 0, bits, _ => by
    rw [lawFrom, rejectValue, PMF.pure_apply]
    cases bits.headD false <;> simp
  | n + 1, bits, h => by
    have hlen : T - bits.length = n := by omega
    rw [lawFrom, PMF.bind_bool_apply,
      lawFrom_bestLaw law b T n (true :: bits) (by simp; omega),
      lawFrom_bestLaw law b T n (false :: bits) (by simp; omega), rejectValue, bestLaw, hlen]
    split_ifs with hle
    exacts [(min_eq_left hle).symm, (min_eq_right (le_of_not_ge hle)).symm]

/-! ### Rounds -/

private theorem tsum_mul_le_tsum_mul_add {α : Type} (μ : PMF α) {g f : α → ℝ≥0∞} {d : ℝ≥0∞}
    (h : ∀ a, g a ≤ f a + d) : ∑' a, μ a * g a ≤ ∑' a, μ a * f a + d := by
  calc ∑' a, μ a * g a ≤ ∑' a, (μ a * f a + μ a * d) :=
        tsum_le_tsum fun a => (mul_le_mul_right (h a) _).trans_eq (mul_add _ _ _)
    _ = ∑' a, μ a * f a + d := by
        rw [tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]

private theorem le_bind_apply_add {α β : Type} (μ : PMF α) {f : α → PMF β} {b : β}
    {c d : ℝ≥0∞} (h : ∀ a, c ≤ f a b + d) : c ≤ μ.bind f b + d := by
  rw [PMF.bind_apply]
  calc c = ∑' a, μ a * c := by rw [ENNReal.tsum_mul_right, μ.tsum_coe, one_mul]
    _ ≤ ∑' a, μ a * f a b + d := tsum_mul_le_tsum_mul_add μ h

/-- The law of the bit of a round when the challenger's copy is honest. -/
private noncomputable def bitLawLeft {N : ℕ} [NeZero N] (k : Fin (N + 1)) (coinB : ZMod N) :
    PMF Bool :=
  (PMF.uniformOfFintype (ZMod N)).map fun coinA => coinBit k coinA coinB

/-- The law of the bit of a round when the proposer's copy is honest. -/
private noncomputable def bitLawRight {N : ℕ} [NeZero N] (k : Fin (N + 1)) (coinA : ZMod N) :
    PMF Bool :=
  (PMF.uniformOfFintype (ZMod N)).map fun coinB => coinBit k coinA coinB

private theorem toReal_div_grid {N : ℕ} (k : Fin (N + 1)) :
    ((k.val : ℝ≥0∞) / N).toReal = (k.val : ℝ) / N := by
  rw [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-! ### Soundness -/

/-- One round against the honest challenger, as an inequality between numbers: `aT`, `aF` are
the probabilities that it aborts or not, `vF` that the verifier then rejects, `M` the value of
continuing and `U` the value before the round. -/
private theorem sound_round {aT aF vF M U α qc vc : ℝ≥0∞} (ha : aT + aF = 1) (hU : U ≤ 1)
    (hα : α ≤ 1 - vc)
    (hcases : (1 - qc ≤ aF ∧ U ≤ M) ∨ (1 - vc ≤ vF ∧ U ≤ M) ∨ (1 - qc ≤ aT ∧ 1 - vc ≤ vF)) :
    (1 - qc) * α * U ≤ aT * vF + aF * (α * M) := by
  have hαU : α * U ≤ 1 - vc := (mul_le_of_le_one_right' hU).trans hα
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · calc (1 - qc) * α * U = (1 - qc) * (α * U) := mul_assoc _ _ _
      _ ≤ aF * (α * M) := by gcongr
      _ ≤ aT * vF + aF * (α * M) := le_add_self
  · calc (1 - qc) * α * U = (1 - qc) * (α * U) := mul_assoc _ _ _
      _ ≤ α * U := mul_le_of_le_one_left' tsub_le_self
      _ = aT * (α * U) + aF * (α * U) := by rw [← add_mul, ha, one_mul]
      _ ≤ aT * vF + aF * (α * M) := by gcongr; exact hαU.trans h1
  · calc (1 - qc) * α * U = (1 - qc) * (α * U) := mul_assoc _ _ _
      _ ≤ aT * vF := mul_le_mul' h1 (hαU.trans h2)
      _ ≤ aT * vF + aF * (α * M) := le_self_add

/-- Against the honest challenger, whatever the proposer does, the verifier rejects at least as
often as the best nearby step law outputs `false`, up to the failure probabilities of the
challenger's and the verifier's estimates. -/
private theorem reject_ge (law : List Bool → PMF Bool) (P : Params) [NeZero P.grid]
    (A : Proposer P.grid) {s b : ℝ} {qc vc : ℝ≥0∞} (hsb : s ≤ b)
    (h1 : ∀ bits (k : Fin (P.grid + 1)),
      |(k.val : ℝ) / P.grid - (law bits true).toReal| ≤ s → abortLaw P (law bits) k true ≤ qc)
    (h2 : ∀ bits (k : Fin (P.grid + 1)),
      b ≤ |(k.val : ℝ) / P.grid - (law bits true).toReal| → abortLaw P (law bits) k false ≤ qc)
    (h3 : ∀ bits (k : Fin (P.grid + 1)),
      s ≤ |(k.val : ℝ) / P.grid - (law bits true).toReal| →
        ev law (verdict P bits k) true ≤ vc) :
    ∀ n (history : History P.grid) (stateA : A.State) (stateB : (honestChallenger P).State),
      (1 - vc) * (1 - qc) ^ n * rejectValue law b n history.bits ≤
        ev law (runFrom P A (honestChallenger P) n history stateA stateB) false
  | 0, history, stateA, stateB => by
    change _ ≤ (PMF.pure (history.bits.headD false)) false
    rw [rejectValue, PMF.pure_apply, pow_zero, mul_one]
    cases history.bits.headD false <;> simp
  | n + 1, history, stateA, stateB => by
    rw [ev_runFrom_succ]
    refine PMF.le_bind_apply_on_support _ fun x _ => ?_
    change _ ≤ ((ev law (uniformCoin P.grid)).bind fun coinA =>
      (ev law (A.coin history x.1)).bind fun coinB =>
        (ev law (((honestChallenger P).abort history ⟨x.1, coinA, coinB⟩).run stateB)).bind
          fun r => _) false
    rw [ev_uniformCoin, PMF.bind_comm]
    refine PMF.le_bind_apply_on_support _ fun coinB _ => ?_
    simp only [ev_honestChallenger_abort, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_apply]
    simp only [PMF.bind_apply, tsum_bool, Bool.false_eq_true, ite_false, ite_true]
    have ha := PMF.apply_true_add_apply_false (abortLaw P (law history.bits) x.1)
    have hv := PMF.apply_true_add_apply_false (ev law (verdict P history.bits x.1))
    have hbit : (bitLawLeft x.1 coinB true).toReal = (x.1.val : ℝ) / P.grid := by
      rw [bitLawLeft, map_coinBit_uniformOfFintype_left, toReal_div_grid]
    have hM (hD : |(x.1.val : ℝ) / P.grid - (law history.bits true).toReal| ≤ b) :=
      rejectValue_succ_le_mix law (b := b) n history.bits (bitLawLeft x.1 coinB)
        (by rw [hbit]; exact hD)
    have hsum : ∑' coinA, PMF.uniformOfFintype (ZMod P.grid) coinA *
        rejectValue law b n (coinBit x.1 coinA coinB :: history.bits) =
          mix (bitLawLeft x.1 coinB) fun bit => rejectValue law b n (bit :: history.bits) :=
      tsum_mul_comp_bool (PMF.uniformOfFintype (ZMod P.grid)) (fun coinA => coinBit x.1 coinA coinB)
        fun bit => rejectValue law b n (bit :: history.bits)
    calc (1 - vc) * (1 - qc) ^ (n + 1) * rejectValue law b (n + 1) history.bits
        = (1 - qc) * ((1 - vc) * (1 - qc) ^ n) * rejectValue law b (n + 1) history.bits := by
          ring
      _ ≤ abortLaw P (law history.bits) x.1 true * ev law (verdict P history.bits x.1) false +
            abortLaw P (law history.bits) x.1 false * ((1 - vc) * (1 - qc) ^ n *
              mix (bitLawLeft x.1 coinB) fun bit => rejectValue law b n (bit :: history.bits)) := by
          refine sound_round ha (rejectValue_le_one law b _ _)
            (mul_le_of_le_one_right' (pow_le_one tsub_le_self n)) ?_
          rcases le_total |(x.1.val : ℝ) / P.grid - (law history.bits true).toReal| s
            with hs | hs
          · exact Or.inl ⟨one_sub_le_of_add_eq_one ha (h1 _ _ hs), hM (hs.trans hsb)⟩
          · rcases le_total |(x.1.val : ℝ) / P.grid - (law history.bits true).toReal| b
              with hb | hb
            · exact Or.inr (Or.inl ⟨one_sub_le_of_add_eq_one hv (h3 _ _ hs), hM hb⟩)
            · exact Or.inr (Or.inr ⟨one_sub_le_of_add_eq_one ((add_comm _ _).trans ha)
                (h2 _ _ hb), one_sub_le_of_add_eq_one hv (h3 _ _ hs)⟩)
      _ = ∑' coinA, PMF.uniformOfFintype (ZMod P.grid) coinA *
            (abortLaw P (law history.bits) x.1 false * ((1 - vc) * (1 - qc) ^ n *
              rejectValue law b n (coinBit x.1 coinA coinB :: history.bits)) +
            abortLaw P (law history.bits) x.1 true *
              ev law (verdict P history.bits x.1) false) := by
          rw [← hsum]
          simp only [mul_add, ← ENNReal.tsum_mul_left]
          rw [tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, add_comm]
          congr 1
          exact tsum_congr fun coinA => by ring
      _ ≤ _ := tsum_le_tsum fun coinA => by
          gcongr
          exact reject_ge law P A hsb h1 h2 h3 n (⟨x.1, coinA, coinB⟩ :: history) x.2 stateB

/-! ### Completeness -/

/-- The honest claim is unbiased: averaging the mixture at the claimed probability over the
sample count gives the mixture at the true probability. -/
private theorem tsum_countLaw_mul_mix (ν : PMF Bool) {N : ℕ} [NeZero N] (x y : ℝ≥0∞) :
    ∑' k, countLaw ν N k *
        ((k.val : ℝ≥0∞) / N * x + ((N - k.val : ℕ) : ℝ≥0∞) / N * y) =
      ν true * x + ν false * y := by
  have hN : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
  have hterm (k : Fin (N + 1)) :
      countLaw ν N k * ((k.val : ℝ≥0∞) / N * x + ((N - k.val : ℕ) : ℝ≥0∞) / N * y) =
        countLaw ν N k * (k.val : ℝ≥0∞) * (x / N) +
          countLaw ν N k * ((N - k.val : ℕ) : ℝ≥0∞) * (y / N) := by
    simp only [div_eq_mul_inv]; ring
  have hcancel (z w : ℝ≥0∞) : N * z * (w / N) = z * w := by
    rw [div_eq_mul_inv]
    calc N * z * (w * (N : ℝ≥0∞)⁻¹) = z * w * (N * (N : ℝ≥0∞)⁻¹) := by ring
      _ = z * w := by rw [ENNReal.mul_inv_cancel hN (ENNReal.natCast_ne_top N), mul_one]
  simp only [hterm]
  rw [tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, countLaw_mean_true,
    countLaw_mean_false, hcancel, hcancel]

/-- Summing a bound that holds up to a slack off an unlikely event. -/
private theorem tsum_mul_le_tsum_mul_add_of_far {α : Type} (μ : PMF α) (far : Set α)
    {g X : α → ℝ≥0∞} {d e qc : ℝ≥0∞} (hclose : ∀ a ∉ far, g a ≤ X a + d)
    (hfar : ∀ a ∈ far, g a ≤ e) (hμ : μ.toOuterMeasure far ≤ qc) :
    ∑' a, μ a * g a ≤ ∑' a, μ a * X a + (d + e * qc) := by
  classical
  have hpoint (a : α) : g a ≤ X a + d + e * far.indicator 1 a := by
    by_cases ha : a ∈ far
    · rw [Set.indicator_of_mem ha, Pi.one_apply, mul_one]
      exact (hfar a ha).trans le_add_self
    · exact (hclose a ha).trans le_self_add
  calc ∑' a, μ a * g a ≤ ∑' a, (μ a * X a + μ a * d + e * (μ a * far.indicator 1 a)) :=
        tsum_le_tsum fun a => (mul_le_mul_right (hpoint a) _).trans_eq (by ring)
    _ = ∑' a, μ a * X a + d + e * μ.toOuterMeasure far := by
        rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, μ.tsum_coe, one_mul,
          ENNReal.tsum_mul_left, PMF.toOuterMeasure_eq_tsum_mul_indicator]
    _ ≤ ∑' a, μ a * X a + (d + e * qc) := by
        rw [add_assoc]
        gcongr

/-- Against any challenger, the honest proposer makes the verifier accept at least as often as
the computation outputs `true`, up to the failure probabilities of the proposer's and the
verifier's estimates. -/
private theorem accept_ge (law : List Bool → PMF Bool) (P : Params) [NeZero P.grid]
    (B : Challenger P.grid) {c : ℝ} {qc vc : ℝ≥0∞}
    (hfar : ∀ bits, (countLaw (law bits) P.grid).toOuterMeasure
      {k | c ≤ |(k.val : ℝ) / P.grid - (law bits true).toReal|} ≤ qc)
    (hver : ∀ bits (k : Fin (P.grid + 1)),
      |(k.val : ℝ) / P.grid - (law bits true).toReal| ≤ c →
        ev law (verdict P bits k) false ≤ vc) :
    ∀ n (history : History P.grid) (stateA : (honestProposer P).State) (stateB : B.State),
      (1 - vc) * lawFrom law n history.bits true ≤
        ev law (runFrom P (honestProposer P) B n history stateA stateB) true +
          (1 - vc) * n * qc
  | 0, history, stateA, stateB => by
    change _ ≤ (PMF.pure (history.bits.headD false)) true + _
    rw [lawFrom]
    exact (mul_le_of_le_one_left' tsub_le_self).trans le_self_add
  | n + 1, history, stateA, stateB => by
    rw [ev_runFrom_succ, ev_honestProposer_claim, PMF.bind_map, PMF.bind_apply, lawFrom,
      PMF.bind_bool_apply, ← tsum_countLaw_mul_mix (law history.bits) (N := P.grid),
      ← ENNReal.tsum_mul_left]
    simp only [Function.comp_def, mul_left_comm (1 - vc) (countLaw _ _ _)]
    conv_rhs => rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, add_mul]
    refine tsum_mul_le_tsum_mul_add_of_far _
      {k | c ≤ |(k.val : ℝ) / P.grid - (law history.bits true).toReal|}
      (fun k hk => ?_) (fun k _ => ?_) (hfar history.bits)
    · have hk' : |(k.val : ℝ) / P.grid - (law history.bits true).toReal| < c := not_le.1 hk
      refine le_bind_apply_add _ fun coinA => ?_
      have hT := map_coinBit_uniformOfFintype_right k coinA
      have hF := apply_false_of_apply_true k _ hT
      change _ ≤ ((ev law (uniformCoin P.grid)).bind fun coinB => _) true + _
      rw [ev_uniformCoin, PMF.bind_apply]
      have hmix : (1 - vc) * ((k.val : ℝ≥0∞) / P.grid * lawFrom law n (true :: history.bits) true +
          ((P.grid - k.val : ℕ) : ℝ≥0∞) / P.grid * lawFrom law n (false :: history.bits) true) =
          ∑' coinB, PMF.uniformOfFintype (ZMod P.grid) coinB *
            ((1 - vc) * lawFrom law n (coinBit k coinA coinB :: history.bits) true) := by
        rw [← hT, ← hF, ← tsum_mul_comp_bool (PMF.uniformOfFintype (ZMod P.grid))
          (fun coinB => coinBit k coinA coinB)
          (fun bit => lawFrom law n (bit :: history.bits) true), ← ENNReal.tsum_mul_left]
        exact tsum_congr fun coinB => by ring
      rw [hmix]
      refine tsum_mul_le_tsum_mul_add _ fun coinB => ?_
      refine le_bind_apply_add _ fun r => ?_
      cases hr : r.1
      · exact accept_ge law P B hfar hver n (⟨k, coinA, coinB⟩ :: history) stateA r.2
      · have hv := PMF.apply_true_add_apply_false (ev law (verdict P history.bits k))
        exact ((mul_le_of_le_one_right' (PMF.coe_le_one _ _)).trans
          (one_sub_le_of_add_eq_one ((add_comm _ _).trans hv) (hver _ _ hk'.le))).trans le_self_add
    · have hT := map_coinBit_uniformOfFintype_right k (0 : ZMod P.grid)
      rw [← hT, ← apply_false_of_apply_true k _ hT]
      exact mul_le_of_le_one_right' (mix_le_one (bitLawRight k 0)
        (u := fun bit => lawFrom law n (bit :: history.bits) true) fun _ => PMF.coe_le_one _ _)

/-! ### The default parameters -/

/-- If `a` is within `d` of `p` but at least `t` from `x`, then `x` is at least `t - d` from
`p`. -/
private theorem le_abs_sub_of_le_of_le {a p x d t e : ℝ} (h1 : |a - p| ≤ d) (h2 : t ≤ |a - x|)
    (hte : e + d ≤ t) : e ≤ |x - p| := by
  linarith [abs_sub_le a p x, abs_sub_comm p x]

/-- If `a` is at least `d` from `p` but within `t` of `x`, then `x` is at least `d - t` from
`p`. -/
private theorem le_abs_sub_of_le_of_lt {a p x d t e : ℝ} (h1 : d ≤ |a - p|) (h2 : |a - x| < t)
    (hte : e + t ≤ d) : e ≤ |x - p| := by
  linarith [abs_sub_le a x p]

/-- **The verifier's check after an abort.** If the claim is closer to the true probability of
the step than the verifier's tolerance, by a margin `e`, then the verifier rejects it only when
its sample mean is off by `e`, which by Hoeffding's inequality has probability at most
`2 exp (-2 r e ^ 2)` for `r` samples. -/
theorem evalWith_verdict_false_le (law : List Bool → PMF Bool) (P : Params)
    (hsamples : 0 < P.verifierSamples) (bits : List Bool) (claim : Fin (P.grid + 1)) {e : ℝ}
    (he : 0 ≤ e)
    (h : |(claim.val : ℝ) / P.grid - (law bits true).toReal| + e ≤ P.verifierTolerance) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (verdict P bits claim) false ≤
      ENNReal.ofReal (2 * Real.exp (-2 * P.verifierSamples * e ^ 2)) := by
  change ev law (verdict P bits claim) false ≤ _
  rw [ev_verdict, PMF.map_decide_apply_false]
  refine ((countLaw (law bits) _).toOuterMeasure_mono fun count hc => ?_).trans
    ((ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)).2
      (countLaw_tail (law bits) hsamples he))
  exact le_abs_sub_of_le_of_le le_rfl (not_lt.1 hc.1) (by linarith)

private theorem exp_neg_six_le : Real.exp (-6) ≤ 1 / 400 := by
  real_log [Real.exp_neg_one_lt_d9, show (0.3678794412 : ℝ) ^ (6 : ℕ) ≤ 1 / 400 by norm_num]

/-- With at least `192 d ^ 2` samples and tolerance `1 / (4 d)`, as at `Params.figure1`
(`Params.figure1_verifierSamples_ge_sq`), the verifier accepts a claim within `1 / (8 d)` of the
probability the step law gives with probability at least `1 - 1 / 200`: Hoeffding's bound with
margin `1 / (8 d)` is `2 exp (-6)`. -/
theorem one_sub_le_evalWith_verdict_true (law : List Bool → PMF Bool) (P : Params) {d : ℝ}
    (hd : 0 < d) (hs : 192 * d ^ 2 ≤ (P.verifierSamples : ℝ))
    (htol : P.verifierTolerance = 1 / (4 * d)) (bits : List Bool) (claim : Fin (P.grid + 1))
    (h : |(claim.val : ℝ) / P.grid - (law bits true).toReal| ≤ 1 / (8 * d)) :
    1 - ENNReal.ofReal (1 / 200) ≤
      OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (verdict P bits claim) true := by
  have hsamples : 0 < P.verifierSamples := by
    have : (0 : ℝ) < P.verifierSamples := (by positivity : (0 : ℝ) < 192 * d ^ 2).trans_le hs
    exact_mod_cast this
  refine one_sub_le_of_add_eq_one ((add_comm _ _).trans (PMF.apply_true_add_apply_false _))
    (le_trans (evalWith_verdict_false_le law P hsamples bits claim
      (e := 1 / (8 * d)) (by positivity) ?_) (ENNReal.ofReal_le_ofReal ?_))
  · have hhalf : 1 / (8 * d) + 1 / (8 * d) = 1 / (4 * d) := by
      field_simp
      norm_num
    rw [htol]
    linarith
  · real_log [exp_neg_six_le]

/-- At a deterministic step every sample is the bit prescribed by the step law, so the count is
all or nothing. -/
private theorem evalWith_countTrue_of_pure {law : List Bool → PMF Bool} {bits : List Bool}
    {bit : Bool} (hlaw : law bits = PMF.pure bit) :
    ∀ n, OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (countTrue bits n) =
      PMF.pure (if bit then Fin.last n else 0)
  | 0 => by
    rw [countTrue, OracleComp.evalWith_pure]
    cases bit <;> rfl
  | n + 1 => by
    have hquery : OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
        (ProbOracleComp.query (spec := StepSpec) bits) = law bits :=
      OracleComp.evalWith_query _ _
    simp only [countTrue, OracleComp.evalWith_bind, OracleComp.evalWith_pure, hquery, hlaw,
      evalWith_countTrue_of_pure hlaw n, PMF.pure_bind]
    cases bit <;> simp

/-- At a deterministic step the verifier accepts every claim within its tolerance of the bit
prescribed by the step law. -/
theorem evalWith_verdict_of_pure {law : List Bool → PMF Bool} (P : Params)
    (hsamples : 0 < P.verifierSamples) {bits : List Bool} {bit : Bool}
    (hlaw : law bits = PMF.pure bit) (claim : Fin (P.grid + 1))
    (h : |(claim.val : ℝ) / P.grid - (if bit then 1 else 0)| < P.verifierTolerance) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (verdict P bits claim) =
      PMF.pure true := by
  have hr : (P.verifierSamples : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hsamples.ne'
  simp only [verdict, OracleComp.evalWith_bind, OracleComp.evalWith_pure,
    evalWith_countTrue_of_pure hlaw, PMF.pure_bind]
  congr 1
  rw [decide_eq_true_iff]
  revert h
  cases bit <;> intro h <;> simpa [hr] using h

variable {K : ℝ≥0}

private theorem default_failure_lt_two (T : ℕ) : (1 : ℝ) / (100 * (T + 1)) < 2 := by
  have hT : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- The default parameters are positive: the grid, both sample counts and both tolerances. -/
theorem Params.default_pos (hK : 0 < K) (T : ℕ) :
    0 < (Params.default K T).grid ∧ 0 < (Params.default K T).challengerSamples ∧
      0 < (Params.default K T).verifierSamples ∧ 0 < (Params.default K T).challengerTolerance ∧
        0 < (Params.default K T).verifierTolerance := by
  exact ⟨sampleCount_pos (by positivity) (by positivity) (default_failure_lt_two T),
    sampleCount_pos (by positivity) (by positivity) (default_failure_lt_two T),
    sampleCount_pos (by positivity) (by norm_num) (by norm_num),
    by simp only [Params.default]; positivity, by simp only [Params.default]; positivity⟩

private theorem default_claim_tail (hK : 0 < K) (T : ℕ) (ν : PMF Bool) :
    (countLaw ν (Params.default K T).grid).toOuterMeasure
        {k | 1 / (100 * (K : ℝ)) ≤
          |(k.val : ℝ) / (Params.default K T).grid - (ν true).toReal|} ≤
      ENNReal.ofReal (1 / (100 * (T + 1))) :=
  countLaw_sampleCount_tail ν (by positivity) (by positivity) (default_failure_lt_two T)

private theorem default_verdict_false_le (hK : 0 < K) (T : ℕ) (law : List Bool → PMF Bool)
    (bits : List Bool) (k : Fin ((Params.default K T).grid + 1))
    (h : |(k.val : ℝ) / (Params.default K T).grid - (law bits true).toReal| ≤
      1 / (100 * (K : ℝ))) :
    ev law (verdict (Params.default K T) bits k) false ≤ ENNReal.ofReal (1 / 100) := by
  rw [ev_verdict]
  refine map_countLaw_apply_le (law bits) (e := 1 / (200 * (K : ℝ))) (f := 1 / 100)
    (by positivity) (by norm_num) (by norm_num) _ false fun count hcount => ?_
  exact le_abs_sub_of_le_of_le h (not_lt.1 (of_decide_eq_false hcount))
    (le_of_eq (by simp only [Params.default]; field_simp; ring))

private theorem default_verdict_true_le (hK : 0 < K) (T : ℕ) (law : List Bool → PMF Bool)
    (bits : List Bool) (k : Fin ((Params.default K T).grid + 1))
    (h : 2 / (100 * (K : ℝ)) ≤
      |(k.val : ℝ) / (Params.default K T).grid - (law bits true).toReal|) :
    ev law (verdict (Params.default K T) bits k) true ≤ ENNReal.ofReal (1 / 100) := by
  rw [ev_verdict]
  refine map_countLaw_apply_le (law bits) (e := 1 / (200 * (K : ℝ))) (f := 1 / 100)
    (by positivity) (by norm_num) (by norm_num) _ true fun count hcount => ?_
  exact le_abs_sub_of_le_of_lt h (of_decide_eq_true hcount)
    (le_of_eq (by simp only [Params.default]; field_simp; ring))

private theorem default_abort_true_le (hK : 0 < K) (T : ℕ) (ν : PMF Bool)
    (k : Fin ((Params.default K T).grid + 1))
    (h : |(k.val : ℝ) / (Params.default K T).grid - (ν true).toReal| ≤ 2 / (100 * (K : ℝ))) :
    abortLaw (Params.default K T) ν k true ≤ ENNReal.ofReal (1 / (100 * (T + 1))) := by
  refine map_countLaw_apply_le ν (e := 3 / (200 * (K : ℝ))) (f := 1 / (100 * (T + 1)))
    (by positivity) (by positivity) (default_failure_lt_two T) _ true fun count hcount => ?_
  exact le_abs_sub_of_le_of_le h (of_decide_eq_true hcount)
    (le_of_eq (by simp only [Params.default]; field_simp; ring))

private theorem default_abort_false_le (hK : 0 < K) (T : ℕ) (ν : PMF Bool)
    (k : Fin ((Params.default K T).grid + 1))
    (h : 5 / (100 * (K : ℝ)) ≤ |(k.val : ℝ) / (Params.default K T).grid - (ν true).toReal|) :
    abortLaw (Params.default K T) ν k false ≤ ENNReal.ofReal (1 / (100 * (T + 1))) := by
  refine map_countLaw_apply_le ν (e := 3 / (200 * (K : ℝ))) (f := 1 / (100 * (T + 1)))
    (by positivity) (by positivity) (default_failure_lt_two T) _ false fun count hcount => ?_
  exact le_abs_sub_of_le_of_lt h (not_le.1 (of_decide_eq_false hcount))
    (le_of_eq (by simp only [Params.default]; field_simp; ring))

/-! #### The constants of Figure 1 -/

/-- The tail bound for a count of any positive size. -/
private theorem map_countLaw_apply_le_exp (ν : PMF Bool) {n : ℕ} (hn : 0 < n) {e : ℝ}
    (he : 0 ≤ e) (test : Fin (n + 1) → Bool) (b : Bool)
    (h : ∀ count, test count = b → e ≤ |(count.val : ℝ) / n - (ν true).toReal|) :
    (countLaw ν n).map test b ≤ ENNReal.ofReal (2 * Real.exp (-2 * n * e ^ 2)) := by
  refine (PMF.map_apply_le_toOuterMeasure (countLaw ν n) test b
    (s := {k : Fin (n + 1) | e ≤ |(k.val : ℝ) / n - (ν true).toReal|})
    fun count _ hc => h count hc).trans ?_
  rw [ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)]
  exact countLaw_tail ν hn he

/-- `2 exp (-2 n e ^ 2) ≤ 2 / y` once `192 d ^ 2 log y ≤ n` and `1 / (10 d) ≤ e`. -/
private theorem two_mul_exp_le_of_count {n d e y : ℝ} (hd : 0 < d) (hy : 1 ≤ y)
    (hn : 192 * d ^ 2 * Real.log y ≤ n) (he : 1 / (10 * d) ≤ e) :
    2 * Real.exp (-2 * n * e ^ 2) ≤ 2 / y := by
  have h10 : 1 ≤ 10 * d * e := by
    rw [div_le_iff₀ (by positivity)] at he
    linarith
  have hde : 1 ≤ 100 * d ^ 2 * e ^ 2 := by nlinarith [mul_le_mul h10 h10 zero_le_one (by linarith)]
  real_log

/-- `d = ⌈150 K⌉` of Figure 1 is positive and at least `150 K`. -/
private theorem figure1_d (hK : 0 < K) :
    0 < (⌈150 * (K : ℝ)⌉₊ : ℝ) ∧ 150 * (K : ℝ) ≤ ⌈150 * (K : ℝ)⌉₊ := by
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  exact ⟨Nat.cast_pos.2 (Nat.ceil_pos.2 (by positivity)), Nat.le_ceil _⟩

private theorem figure1_grid_ge (K : ℝ≥0) (T : ℕ) :
    192 * (⌈150 * (K : ℝ)⌉₊ : ℝ) ^ 2 * Real.log (100 * T) ≤ (Params.figure1 K T).grid :=
  Nat.le_ceil _

private theorem figure1_challengerSamples_ge (K : ℝ≥0) (T : ℕ) :
    192 * (⌈150 * (K : ℝ)⌉₊ : ℝ) ^ 2 * Real.log (100 * T) ≤
      (Params.figure1 K T).challengerSamples :=
  figure1_grid_ge K T

private theorem figure1_verifierSamples_ge (K : ℝ≥0) (T : ℕ) :
    192 * (⌈150 * (K : ℝ)⌉₊ : ℝ) ^ 2 * Real.log 100 ≤ (Params.figure1 K T).verifierSamples :=
  Nat.le_ceil _

/-- The grid of `Params.figure1 K T` is at least `192 d ^ 2`, where `d = ⌈150 K⌉`, for `T ≥ 1`.
The grid is `⌈192 d ^ 2 log (100 T)⌉`; this drops the logarithm, which is at least `1`, for callers
whose margin does not depend on `T`. -/
theorem Params.figure1_grid_ge_sq (K : ℝ≥0) {T : ℕ} (hT : 1 ≤ T) :
    192 * (⌈150 * (K : ℝ)⌉₊ : ℝ) ^ 2 ≤ (Params.figure1 K T).grid := by
  have hlog : (1 : ℝ) ≤ Real.log (100 * T) := by
    real_log [show Real.exp 1 ≤ 100 * (T : ℝ) by cast_linarith [Real.exp_one_lt_d9]]
  exact (le_mul_of_one_le_right (by positivity) hlog).trans (figure1_grid_ge K T)

/-- The verifier's sample count at `Params.figure1 K T` is at least `192 d ^ 2`, where
`d = ⌈150 K⌉`. The count is `⌈192 d ^ 2 log 100⌉`; this drops the logarithm, which is at least `1`.
It does not depend on `T`. -/
theorem Params.figure1_verifierSamples_ge_sq (K : ℝ≥0) (T : ℕ) :
    192 * (⌈150 * (K : ℝ)⌉₊ : ℝ) ^ 2 ≤ (Params.figure1 K T).verifierSamples := by
  have hlog : (1 : ℝ) ≤ Real.log 100 := by
    real_log [show Real.exp 1 ≤ 100 by linarith [Real.exp_one_lt_d9]]
  exact (le_mul_of_one_le_right (by positivity) hlog).trans (figure1_verifierSamples_ge K T)

private theorem figure1_pos_of_ge {n : ℕ} {x : ℝ} (hx : 0 < x) (h : x ≤ n) : 0 < n :=
  Nat.cast_pos.1 (hx.trans_le h)

private theorem figure1_grid_pos (hK : 0 < K) {T : ℕ} (hT : 1 ≤ T) :
    0 < (Params.figure1 K T).grid := by
  have hd := (figure1_d hK).1
  have hlog : 0 < Real.log (100 * T) := Real.log_pos (by cast_linarith)
  exact figure1_pos_of_ge (by positivity) (figure1_grid_ge K T)

/-- The challenger's sample count is the grid. -/
private theorem figure1_challengerSamples_pos (hK : 0 < K) {T : ℕ} (hT : 1 ≤ T) :
    0 < (Params.figure1 K T).challengerSamples :=
  figure1_grid_pos hK hT

private theorem figure1_verifierSamples_pos (hK : 0 < K) (T : ℕ) :
    0 < (Params.figure1 K T).verifierSamples := by
  have hd := (figure1_d hK).1
  have hlog : 0 < Real.log 100 := Real.log_pos (by norm_num)
  exact figure1_pos_of_ge (by positivity) (figure1_verifierSamples_ge K T)

/-- An error of at least `1 / (10 d)` against a count of size at least `192 d ^ 2 log (100 T)`
fails with probability at most `1 / (50 T)`. -/
private theorem figure1_exp_le (hK : 0 < K) {T : ℕ} (hT : 1 ≤ T) {n e : ℝ}
    (hn : 192 * (⌈150 * (K : ℝ)⌉₊ : ℝ) ^ 2 * Real.log (100 * T) ≤ n)
    (he : 1 / (10 * (⌈150 * (K : ℝ)⌉₊ : ℝ)) ≤ e) :
    ENNReal.ofReal (2 * Real.exp (-2 * n * e ^ 2)) ≤ ENNReal.ofReal (1 / (50 * T)) := by
  refine ENNReal.ofReal_le_ofReal ((two_mul_exp_le_of_count (figure1_d hK).1 (by cast_linarith) hn
    he).trans (le_of_eq ?_))
  field_simp
  ring

/-- An error of at least `1 / (10 d)` against a count of size at least `192 d ^ 2 log 100` fails
with probability at most `1 / 50`. -/
private theorem figure1_exp_le_verifier (hK : 0 < K) {n e : ℝ}
    (hn : 192 * (⌈150 * (K : ℝ)⌉₊ : ℝ) ^ 2 * Real.log 100 ≤ n)
    (he : 1 / (10 * (⌈150 * (K : ℝ)⌉₊ : ℝ)) ≤ e) :
    ENNReal.ofReal (2 * Real.exp (-2 * n * e ^ 2)) ≤ ENNReal.ofReal (1 / 50) :=
  ENNReal.ofReal_le_ofReal ((two_mul_exp_le_of_count (figure1_d hK).1 (by norm_num) hn
    he).trans (by norm_num))

private theorem figure1_claim_tail (hK : 0 < K) {T : ℕ} (hT : 1 ≤ T) (ν : PMF Bool) :
    (countLaw ν (Params.figure1 K T).grid).toOuterMeasure
        {k | 1 / (10 * (⌈150 * (K : ℝ)⌉₊ : ℝ)) ≤
          |(k.val : ℝ) / (Params.figure1 K T).grid - (ν true).toReal|} ≤
      ENNReal.ofReal (1 / (50 * T)) := by
  have hd := (figure1_d hK).1
  refine le_trans ?_ (figure1_exp_le hK hT (figure1_grid_ge K T) le_rfl)
  rw [ENNReal.le_ofReal_iff_toReal_le (PMF.toOuterMeasure_ne_top _ _) (by positivity)]
  exact countLaw_tail ν (figure1_grid_pos hK hT) (by positivity)

private theorem figure1_verdict_false_le (hK : 0 < K) (T : ℕ) (law : List Bool → PMF Bool)
    (bits : List Bool) (k : Fin ((Params.figure1 K T).grid + 1))
    (h : |(k.val : ℝ) / (Params.figure1 K T).grid - (law bits true).toReal| ≤
      1 / (10 * (⌈150 * (K : ℝ)⌉₊ : ℝ))) :
    ev law (verdict (Params.figure1 K T) bits k) false ≤ ENNReal.ofReal (1 / 50) := by
  have hd := (figure1_d hK).1
  have hd0 : (⌈150 * (K : ℝ)⌉₊ : ℝ) ≠ 0 := hd.ne'
  rw [ev_verdict]
  refine (map_countLaw_apply_le_exp (law bits) (figure1_verifierSamples_pos hK T)
    (e := 3 / (20 * (⌈150 * (K : ℝ)⌉₊ : ℝ))) (by positivity) _ false fun count hcount => ?_).trans
    (figure1_exp_le_verifier hK (figure1_verifierSamples_ge K T) ?_)
  · exact le_abs_sub_of_le_of_le h (not_lt.1 (of_decide_eq_false hcount))
      (le_of_eq (by simp only [Params.figure1]; field_simp; ring))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

private theorem figure1_verdict_true_le (hK : 0 < K) (T : ℕ) (law : List Bool → PMF Bool)
    (bits : List Bool) (k : Fin ((Params.figure1 K T).grid + 1))
    (h : 3 / (8 * (⌈150 * (K : ℝ)⌉₊ : ℝ)) ≤
      |(k.val : ℝ) / (Params.figure1 K T).grid - (law bits true).toReal|) :
    ev law (verdict (Params.figure1 K T) bits k) true ≤ ENNReal.ofReal (1 / 50) := by
  have hd := (figure1_d hK).1
  have hd0 : (⌈150 * (K : ℝ)⌉₊ : ℝ) ≠ 0 := hd.ne'
  rw [ev_verdict]
  refine (map_countLaw_apply_le_exp (law bits) (figure1_verifierSamples_pos hK T)
    (e := 1 / (8 * (⌈150 * (K : ℝ)⌉₊ : ℝ))) (by positivity) _ true fun count hcount => ?_).trans
    (figure1_exp_le_verifier hK (figure1_verifierSamples_ge K T) ?_)
  · exact le_abs_sub_of_le_of_lt h (of_decide_eq_true hcount)
      (le_of_eq (by simp only [Params.figure1]; field_simp; ring))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

private theorem figure1_abort_true_le (hK : 0 < K) {T : ℕ} (hT : 1 ≤ T) (ν : PMF Bool)
    (k : Fin ((Params.figure1 K T).grid + 1))
    (h : |(k.val : ℝ) / (Params.figure1 K T).grid - (ν true).toReal| ≤
      3 / (8 * (⌈150 * (K : ℝ)⌉₊ : ℝ))) :
    abortLaw (Params.figure1 K T) ν k true ≤ ENNReal.ofReal (1 / (50 * T)) := by
  have hd := (figure1_d hK).1
  have hd0 : (⌈150 * (K : ℝ)⌉₊ : ℝ) ≠ 0 := hd.ne'
  refine (map_countLaw_apply_le_exp ν (figure1_challengerSamples_pos hK hT)
    (e := 1 / (8 * (⌈150 * (K : ℝ)⌉₊ : ℝ))) (by positivity) _ true fun count hcount => ?_).trans
    (figure1_exp_le hK hT (figure1_challengerSamples_ge K T) ?_)
  · exact le_abs_sub_of_le_of_le h (of_decide_eq_true hcount)
      (le_of_eq (by simp only [Params.figure1]; field_simp; ring))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

private theorem figure1_abort_false_le (hK : 0 < K) {T : ℕ} (hT : 1 ≤ T) (ν : PMF Bool)
    (k : Fin ((Params.figure1 K T).grid + 1))
    (h : 5 / (8 * (⌈150 * (K : ℝ)⌉₊ : ℝ)) ≤
      |(k.val : ℝ) / (Params.figure1 K T).grid - (ν true).toReal|) :
    abortLaw (Params.figure1 K T) ν k false ≤ ENNReal.ofReal (1 / (50 * T)) := by
  have hd := (figure1_d hK).1
  have hd0 : (⌈150 * (K : ℝ)⌉₊ : ℝ) ≠ 0 := hd.ne'
  refine (map_countLaw_apply_le_exp ν (figure1_challengerSamples_pos hK hT)
    (e := 1 / (8 * (⌈150 * (K : ℝ)⌉₊ : ℝ))) (by positivity) _ false fun count hcount => ?_).trans
    (figure1_exp_le hK hT (figure1_challengerSamples_ge K T) ?_)
  · exact le_abs_sub_of_le_of_lt h (not_le.1 (of_decide_eq_false hcount))
      (le_of_eq (by simp only [Params.figure1]; field_simp; ring))
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- The acceptance bound of `accept_ge` for a whole run from the empty history, in real
numbers. -/
private theorem accept_run_toReal (law : List Bool → PMF Bool) (P : Params) [NeZero P.grid]
    (B : Challenger P.grid) {c qc vc : ℝ} (hqc : 0 ≤ qc) (hvc0 : 0 ≤ vc) (hvc1 : vc ≤ 1)
    (hfar : ∀ bits, (countLaw (law bits) P.grid).toOuterMeasure
      {k | c ≤ |(k.val : ℝ) / P.grid - (law bits true).toReal|} ≤ ENNReal.ofReal qc)
    (hver : ∀ bits (k : Fin (P.grid + 1)),
      |(k.val : ℝ) / P.grid - (law bits true).toReal| ≤ c →
        ev law (verdict P bits k) false ≤ ENNReal.ofReal vc) :
    (1 - vc) * (ev law (output P.rounds) true).toReal - (1 - vc) * P.rounds * qc ≤
      (ev law (run P (honestProposer P) B) true).toReal := by
  have hacc := accept_ge law P B hfar hver P.rounds [] (honestProposer P).init B.init
  change _ * lawFrom law P.rounds [] true ≤ ev law (run P (honestProposer P) B) true + _ at hacc
  rw [← ev_output] at hacc
  ennreal_to_real at hacc
  linarith

/-- The rejection bound of `reject_ge` for a whole run of `n + 1` rounds from the empty history,
in real numbers, when the output is `K`-Lipschitz in the whole step law: every proposer is
rejected with probability at least `(1 - vc) (1 - (n + 1) qc) (P[output = false] - K b)`. -/
private theorem reject_run_toReal (law : List Bool → PMF Bool) (P : Params) [NeZero P.grid]
    (A : Proposer P.grid) {n : ℕ} (hn : P.rounds = n + 1) {K : ℝ≥0} {s b qc vc : ℝ}
    (hsb : s ≤ b) (hb : 0 ≤ b) (hqc0 : 0 ≤ qc) (hqc1 : ((n : ℝ) + 1) * qc ≤ 1) (hvc0 : 0 ≤ vc)
    (hvc1 : vc ≤ 1)
    (h1 : ∀ bits (k : Fin (P.grid + 1)), |(k.val : ℝ) / P.grid - (law bits true).toReal| ≤ s →
      abortLaw P (law bits) k true ≤ ENNReal.ofReal qc)
    (h2 : ∀ bits (k : Fin (P.grid + 1)), b ≤ |(k.val : ℝ) / P.grid - (law bits true).toReal| →
      abortLaw P (law bits) k false ≤ ENNReal.ofReal qc)
    (h3 : ∀ bits (k : Fin (P.grid + 1)), s ≤ |(k.val : ℝ) / P.grid - (law bits true).toReal| →
      ev law (verdict P bits k) true ≤ ENNReal.ofReal vc)
    (hL : LipschitzAt K law (output (n + 1))) :
    (1 - vc) * (1 - ((n : ℝ) + 1) * qc) * ((ev law (output (n + 1)) false).toReal - K * b) ≤
      (ev law (run P A (honestChallenger P)) false).toReal := by
  have hrej := reject_ge law P A hsb h1 h2 h3 (n + 1) [] A.init (honestChallenger P).init
  change _ ≤ (ev law (runFrom P A (honestChallenger P) P.rounds [] A.init
    (honestChallenger P).init) false).toReal
  rw [hn]
  have hclose := hL (bestLaw law b n) (ENNReal.ofReal b)
    (fun bits => closeTo_bestLaw law hb n bits) {false}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton] at hclose
  change ev law (output (n + 1)) false ≤ ev (bestLaw law b n) (output (n + 1)) false + _ at hclose
  rw [ev_output (bestLaw law b n), lawFrom_bestLaw law b n (n + 1) [] (by simp)] at hclose
  have hUtop : rejectValue law b (n + 1) [] ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (rejectValue_le_one law _ (n + 1) [])
  ennreal_to_real at hclose
  have hqc1' : qc ≤ 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  ennreal_to_real at hrej
  have hbern : 1 - ((n : ℝ) + 1) * qc ≤ (1 - qc) ^ (n + 1) := by
    have h := one_add_mul_le_pow (a := -qc) (by linarith) (n + 1)
    rw [show (1 : ℝ) + -qc = 1 - qc by ring] at h
    cast_linarith
  have hU0 : 0 ≤ (rejectValue law b (n + 1) []).toReal := ENNReal.toReal_nonneg
  calc (1 - vc) * (1 - ((n : ℝ) + 1) * qc) * ((ev law (output (n + 1)) false).toReal - K * b)
      ≤ (1 - vc) * (1 - ((n : ℝ) + 1) * qc) * (rejectValue law b (n + 1) []).toReal :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (by linarith) (by linarith))
    _ ≤ (1 - vc) * (1 - qc) ^ (n + 1) * (rejectValue law b (n + 1) []).toReal := by gcongr
    _ ≤ _ := hrej

private theorem completeness_figure1_of_one_le (hK : 0 < K) {T : ℕ} (hT : 1 ≤ T)
    {law : List Bool → PMF Bool}
    (hyes : 2 / 3 ≤ OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (output T) true)
    (B : Challenger (Params.figure1 K T).grid) :
    3 / 5 ≤ OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
      (run (Params.figure1 K T) (honestProposer (Params.figure1 K T)) B) true := by
  have : NeZero (Params.figure1 K T).grid := ⟨(figure1_grid_pos hK hT).ne'⟩
  have hT' : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have hacc := accept_run_toReal law (Params.figure1 K T) B
    (c := 1 / (10 * (⌈150 * (K : ℝ)⌉₊ : ℝ))) (by positivity) (by norm_num) (by norm_num)
    (fun bits => figure1_claim_tail hK hT (law bits))
    (fun bits k h => figure1_verdict_false_le hK T law bits k h)
  change (1 - 1 / 50) * (ev law (output T) true).toReal -
    (1 - 1 / 50) * (T : ℝ) * (1 / (50 * T)) ≤ _ at hacc
  have hslack : (1 - 1 / 50 : ℝ) * T * (1 / (50 * T)) = 49 / 2500 := by
    field_simp
    ring
  change 2 / 3 ≤ ev law (output T) true at hyes
  ennreal_to_real at hyes
  change 3 / 5 ≤ ev law (run (Params.figure1 K T) (honestProposer (Params.figure1 K T)) B) true
  ennreal_to_real
  linarith

private theorem soundness_figure1_succ (hK : 0 < K) (T : ℕ) {law : List Bool → PMF Bool}
    (hL : LipschitzAt K law (output (T + 1)))
    (hno : OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (output (T + 1)) true ≤
      1 / 3)
    (A : Proposer (Params.figure1 K (T + 1)).grid) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
      (run (Params.figure1 K (T + 1)) A (honestChallenger (Params.figure1 K (T + 1)))) true ≤
        2 / 5 := by
  have hT1 : 1 ≤ T + 1 := by omega
  have : NeZero (Params.figure1 K (T + 1)).grid := ⟨(figure1_grid_pos hK hT1).ne'⟩
  obtain ⟨hd, hKd⟩ := figure1_d hK
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hT : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hq : ((T : ℝ) + 1) * (1 / (50 * ((T + 1 : ℕ) : ℝ))) = 1 / 50 := by
    push_cast
    field_simp
  have hrej := reject_run_toReal law (Params.figure1 K (T + 1)) A (n := T) rfl
    (s := 3 / (8 * (⌈150 * (K : ℝ)⌉₊ : ℝ))) (b := 5 / (8 * (⌈150 * (K : ℝ)⌉₊ : ℝ)))
    (by gcongr; norm_num) (by positivity) (by positivity) (by rw [hq]; norm_num) (by norm_num)
    (by norm_num)
    (fun bits k h => figure1_abort_true_le hK hT1 (law bits) k h)
    (fun bits k h => figure1_abort_false_le hK hT1 (law bits) k h)
    (fun bits k h => figure1_verdict_true_le hK (T + 1) law bits k h) hL
  rw [hq] at hrej
  -- `K b ≤ 1 / 240`, since `d ≥ 150 K`.
  have hKb : (K : ℝ) * (5 / (8 * (⌈150 * (K : ℝ)⌉₊ : ℝ))) ≤ 1 / 240 := by
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  change ev law (output (T + 1)) true ≤ 1 / 3 at hno
  ennreal_to_real at hno
  have hout := Probability.PMF.toReal_true_add_toReal_false (ev law (output (T + 1)))
  have hrun := Probability.PMF.toReal_true_add_toReal_false
    (ev law (run (Params.figure1 K (T + 1)) A (honestChallenger (Params.figure1 K (T + 1)))))
  change ev law (run (Params.figure1 K (T + 1)) A
    (honestChallenger (Params.figure1 K (T + 1)))) true ≤ 2 / 5
  ennreal_to_real
  linarith

end Proofs

/-! ### Correctness -/

/-- **Completeness, as a step.** A step toward [BrownCohenIrvingPiliouras2024, Theorem 6.2], not
that theorem: if the output of a `(T + 1)`-step computation is `true` with probability at least
`2 / 3`, then the honest proposer of the protocol of Figure 1 makes the verifier accept with
probability at least `3 / 5` against every challenger. No Lipschitz hypothesis is needed.

The challenger is an arbitrary program with private state, private coins and unbounded sample
access to the step law. Nothing is claimed about running time or query counts, the grid replaces
the real numbers of the source, and the constants are `Params.default`, which depend on `K`. -/
theorem completeness_stepLaw {K : ℝ≥0} (hK : 0 < K) (T : ℕ) {law : List Bool → PMF Bool}
    (hyes : 2 / 3 ≤
      OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (output (T + 1)) true)
    (B : Challenger (Params.default K T).grid) :
    3 / 5 ≤ OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
      (run (Params.default K T) (honestProposer (Params.default K T)) B) true := by
  have : NeZero (Params.default K T).grid := ⟨(Params.default_pos hK T).1.ne'⟩
  have hT : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hacc := accept_run_toReal law (Params.default K T) B (by positivity) (by norm_num)
    (by norm_num) (fun bits => default_claim_tail hK T (law bits))
    (fun bits k h => default_verdict_false_le hK T law bits k h)
  change (1 - 1 / 100) * (ev law (output (T + 1)) true).toReal -
    (1 - 1 / 100) * ((T + 1 : ℕ) : ℝ) * (1 / (100 * ((T : ℝ) + 1))) ≤ _ at hacc
  have hslack : (1 - 1 / 100 : ℝ) * ((T + 1 : ℕ) : ℝ) * (1 / (100 * ((T : ℝ) + 1))) =
      99 / 10000 := by
    push_cast
    field_simp
    ring
  change 2 / 3 ≤ ev law (output (T + 1)) true at hyes
  ennreal_to_real at hyes
  change 3 / 5 ≤ ev law (run (Params.default K T) (honestProposer (Params.default K T)) B) true
  ennreal_to_real
  linarith

/-- **Soundness, as a step.** A step toward [BrownCohenIrvingPiliouras2024, Theorem 6.2], not
that theorem: if the output of a `(T + 1)`-step computation is `K`-Lipschitz in its whole step
law (every step and every transcript prefix, which is stronger than Definition 6.1 of the source;
the reason is recorded in cslib-frontier issue #7579) and is `true` with probability at most
`1 / 3`, then against the honest challenger of the protocol of Figure 1 every proposer makes the
verifier accept with probability at most `2 / 5`.

The proposer is an arbitrary program with private state, private coins and unbounded sample
access to the step law. Nothing is claimed about running time or query counts, the grid replaces
the real numbers of the source, and the constants are `Params.default`. -/
theorem soundness_of_lipschitzAt_stepLaw {K : ℝ≥0} (hK : 0 < K) (T : ℕ)
    {law : List Bool → PMF Bool} (hL : LipschitzAt K law (output (T + 1)))
    (hno : OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (output (T + 1)) true ≤
      1 / 3)
    (A : Proposer (Params.default K T).grid) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
      (run (Params.default K T) A (honestChallenger (Params.default K T))) true ≤ 2 / 5 := by
  have : NeZero (Params.default K T).grid := ⟨(Params.default_pos hK T).1.ne'⟩
  have hT : (0 : ℝ) < (T : ℝ) + 1 := by positivity
  have hq : ((T : ℝ) + 1) * (1 / (100 * ((T : ℝ) + 1))) = 1 / 100 := by field_simp
  have hrej := reject_run_toReal law (Params.default K T) A (n := T) rfl
    (s := 2 / (100 * (K : ℝ))) (b := 5 / (100 * (K : ℝ))) (by gcongr; norm_num) (by positivity)
    (by positivity) (by rw [hq]; norm_num) (by norm_num) (by norm_num)
    (fun bits k h => default_abort_true_le hK T (law bits) k h)
    (fun bits k h => default_abort_false_le hK T (law bits) k h)
    (fun bits k h => default_verdict_true_le hK T law bits k h) hL
  have hK20 : (K : ℝ) * (5 / (100 * (K : ℝ))) = 1 / 20 := by field_simp; ring
  rw [hq, hK20] at hrej
  change ev law (output (T + 1)) true ≤ 1 / 3 at hno
  ennreal_to_real at hno
  have hout := Probability.PMF.toReal_true_add_toReal_false (ev law (output (T + 1)))
  have hrun := Probability.PMF.toReal_true_add_toReal_false
    (ev law (run (Params.default K T) A (honestChallenger (Params.default K T))))
  change ev law (run (Params.default K T) A (honestChallenger (Params.default K T))) true ≤ 2 / 5
  ennreal_to_real
  linarith

/-- **Completeness at `Params.figure1`, as a step.** A step toward
[BrownCohenIrvingPiliouras2024, Theorem 6.2], not that theorem: if the output of a `T`-step
computation is `true` with probability at least `2 / 3`, then the honest proposer of the protocol of
Figure 1 at `Params.figure1` makes the verifier accept with probability at least `3 / 5` against
every challenger. No Lipschitz hypothesis is needed.

The challenger is an arbitrary program with private state, private coins and unbounded sample access
to the step law. Nothing is claimed about running time or query counts, and the grid replaces the
real numbers of the source. `Params.figure1` takes the number of rounds and the verifier's sample
count and threshold from Figure 1, and the honest provers' sample count and the honest challenger's
threshold from the proof of Theorem 6.2 in Appendix D. The margins in the proof are not the
source's. Here, with `d = ⌈150 K⌉`, the honest estimate may be off by `1 / (10 d)` and the
verifier's sample mean by `3 / (20 d)`, the first failing with probability at most `1 / (50 T)` per
round and the second with probability at most `1 / 50`, by Hoeffding's inequality
`2 exp (-2 n e ^ 2)`. The source allows `1 / (8 d)` for both (`dedebate.tex`, lines 487, 494 and
495), with the same failure probabilities, from its bound `2 exp (-e ^ 2 n / 3)` (lines 449 to 453),
and concludes with `(2 / 3 - 1 / 150) (49 / 50) ^ 2 > 3 / 5` (lines 539 to 541). -/
theorem completeness_figure1_stepLaw {K : ℝ≥0} (hK : 0 < K) (T : ℕ)
    {law : List Bool → PMF Bool}
    (hyes : 2 / 3 ≤ OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (output T) true)
    (B : Challenger (Params.figure1 K T).grid) :
    3 / 5 ≤ OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
      (run (Params.figure1 K T) (honestProposer (Params.figure1 K T)) B) true := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · -- With no step the output is `false`, so the hypothesis cannot hold.
    have h0 : OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (output 0) =
        PMF.pure false := rfl
    rw [h0] at hyes
    norm_num at hyes
  · exact completeness_figure1_of_one_le hK hT hyes B

/-- **Soundness at `Params.figure1`, as a step.** A step toward
[BrownCohenIrvingPiliouras2024, Theorem 6.2], not that theorem: if the output of a `T`-step
computation is `K`-Lipschitz in its whole step law and is `true` with probability at most `1 / 3`,
then against the honest challenger of the protocol of Figure 1 at `Params.figure1`, every proposer
makes the verifier accept with probability at most `2 / 5`. The Lipschitz hypothesis is in the whole
step law (every step and every transcript prefix), which is stronger than Definition 6.1 of the
source; the reason is recorded in cslib-frontier issue #7579.

The proposer is an arbitrary program with private state, private coins and unbounded sample access
to the step law. Nothing is claimed about running time or query counts, and the grid replaces the
real numbers of the source. `Params.figure1` takes the number of rounds and the verifier's sample
count and threshold from Figure 1, and the honest provers' sample count and the honest challenger's
threshold from the proof of Theorem 6.2 in Appendix D. The margins in the proof are not the
source's. Here, with `d = ⌈150 K⌉`, claims are split at `3 / (8 d)` and `5 / (8 d)` from the truth,
and each sample mean may be off by `1 / (8 d)`, failing with probability at most `1 / (50 T)` per
round for the challenger and `1 / 50` for the verifier; the Lipschitz term is at most
`K · 5 / (8 d) ≤ 1 / 240`. The source splits at `3 / (8 d)` and `3 / (4 d)` (`dedebate.tex`, line
550), with the same failure probabilities (lines 584 and 591). -/
theorem soundness_figure1_of_lipschitzAt_stepLaw {K : ℝ≥0} (hK : 0 < K) (T : ℕ)
    {law : List Bool → PMF Bool} (hL : LipschitzAt K law (output T))
    (hno : OracleComp.evalWith (sumHandler ProbComp.unifOracle law) (output T) true ≤ 1 / 3)
    (A : Proposer (Params.figure1 K T).grid) :
    OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
      (run (Params.figure1 K T) A (honestChallenger (Params.figure1 K T))) true ≤ 2 / 5 := by
  obtain _ | T := T
  · -- With no round the protocol outputs `false`.
    have h0 : OracleComp.evalWith (sumHandler ProbComp.unifOracle law)
        (run (Params.figure1 K 0) A (honestChallenger (Params.figure1 K 0))) = PMF.pure false :=
      rfl
    rw [h0]
    simp
  · exact soundness_figure1_succ hK T hL hno A

/-! ### Query counts

A step toward milestone 3 of cslib-frontier issue #7579: the oracle-query component `q` of
[BrownCohenIrvingPiliouras2024, Theorem 6.2], as a worst-case bound on external queries, that is
queries to the step law; private samples are free (`ProbOracleComp.IsQueryBounded`). Nothing is
claimed about running time. The interpreter has one query channel for all parties, so the
verifier's share is identified as the additive term of `isQueryBounded_run_of_isQueryBounded` and
by `isQueryBounded_run_of_isQueryBounded_zero`. The Lean development accompanying the source
counts expected queries per party; the bounds here are worst-case, on every path. -/

/-- `countTrue bits n` makes at most `n` external queries, that is queries to the step law. -/
theorem isQueryBounded_countTrue (bits : List Bool) (n : ℕ) :
    (countTrue bits n).IsQueryBounded n := by
  induction n with
  | zero => exact .pure _ 0
  | succ n ih =>
    exact ih.bind fun count => by
      simpa using (ProbOracleComp.IsQueryBounded.query (spec := StepSpec) bits).bind fun bit =>
        .pure (if bit then count.succ else count.castSucc) 0

/-- **The verifier's check.** The check after an abort makes at most `P.verifierSamples` external
queries, that is queries to the step law. -/
theorem isQueryBounded_verdict (P : Params) (bits : List Bool) (claim : Fin (P.grid + 1)) :
    (verdict P bits claim).IsQueryBounded P.verifierSamples := by
  unfold verdict
  exact ((isQueryBounded_countTrue bits P.verifierSamples).bind fun _ => .pure _ 0).mono
    (by simp)

private theorem isQueryBounded_runFrom (P : Params) (A : Proposer P.grid) (B : Challenger P.grid)
    {a₁ a₂ b₁ b₂ : ℕ}
    (hclaim : ∀ history stateA, ((A.claim history).run stateA).IsQueryBounded a₁)
    (hcoinA : ∀ history claim, (A.coin history claim).IsQueryBounded a₂)
    (habort : ∀ history round stateB, ((B.abort history round).run stateB).IsQueryBounded b₁)
    (hcoinB : ∀ history claim, (B.coin history claim).IsQueryBounded b₂) :
    ∀ n history stateA stateB, (runFrom P A B n history stateA stateB).IsQueryBounded
      (n * (a₁ + a₂ + b₁ + b₂) + P.verifierSamples)
  | 0, history, _, _ => .pure _ _
  | n + 1, history, stateA, stateB => by
    have key : (runFrom P A B (n + 1) history stateA stateB).IsQueryBounded
        (a₁ + (b₂ + (a₂ + (b₁ + (n * (a₁ + a₂ + b₁ + b₂) + P.verifierSamples))))) := by
      refine (hclaim history stateA).bind fun x => ?_
      rcases x with ⟨claim, stateA'⟩
      refine (hcoinB history claim).bind fun coinA => ?_
      refine (hcoinA history claim).bind fun coinB => ?_
      refine (habort history ⟨claim, coinA, coinB⟩ stateB).bind fun y => ?_
      rcases y with ⟨stop, stateB'⟩
      cases stop
      · exact isQueryBounded_runFrom P A B hclaim hcoinA habort hcoinB n _ _ _
      · exact (isQueryBounded_verdict P history.bits claim).mono (by omega)
    exact key.mono (le_of_eq (by ring))

/-- **The run.** If every call of the players' four programs makes at most `a₁` (the proposer's
claim), `a₂` (the proposer's copy's coin), `b₁` (the challenger's decision to abort) and `b₂` (the
challenger's copy's coin) external queries, that is queries to the step law, then the run makes at
most `P.rounds * (a₁ + a₂ + b₁ + b₂) + P.verifierSamples`. The additive term is the verifier's
check, which runs at most once: it ends the run. -/
theorem isQueryBounded_run_of_isQueryBounded (P : Params) (A : Proposer P.grid)
    (B : Challenger P.grid) {a₁ a₂ b₁ b₂ : ℕ}
    (hclaim : ∀ history stateA, ((A.claim history).run stateA).IsQueryBounded a₁)
    (hcoinA : ∀ history claim, (A.coin history claim).IsQueryBounded a₂)
    (habort : ∀ history round stateB, ((B.abort history round).run stateB).IsQueryBounded b₁)
    (hcoinB : ∀ history claim, (B.coin history claim).IsQueryBounded b₂) :
    (run P A B).IsQueryBounded (P.rounds * (a₁ + a₂ + b₁ + b₂) + P.verifierSamples) :=
  isQueryBounded_runFrom P A B hclaim hcoinA habort hcoinB P.rounds [] A.init B.init

/-- **The verifier's share.** If the players make no external query, the whole run makes at most
`P.verifierSamples` external queries, that is queries to the step law. -/
theorem isQueryBounded_run_of_isQueryBounded_zero (P : Params) (A : Proposer P.grid)
    (B : Challenger P.grid)
    (hclaim : ∀ history stateA, ((A.claim history).run stateA).IsQueryBounded 0)
    (hcoinA : ∀ history claim, (A.coin history claim).IsQueryBounded 0)
    (habort : ∀ history round stateB, ((B.abort history round).run stateB).IsQueryBounded 0)
    (hcoinB : ∀ history claim, (B.coin history claim).IsQueryBounded 0) :
    (run P A B).IsQueryBounded P.verifierSamples := by
  simpa using isQueryBounded_run_of_isQueryBounded P A B hclaim hcoinA habort hcoinB

/-- A program lifted to a state monad keeps its budget. -/
private theorem isQueryBounded_run_lift {σ α : Type} {m : ProbOracleComp StepSpec α} {n : ℕ}
    (h : m.IsQueryBounded n) (s : σ) :
    ((StateT.lift m : StateT σ (ProbOracleComp StepSpec) α).run s).IsQueryBounded n := by
  have hrun : (StateT.lift m : StateT σ (ProbOracleComp StepSpec) α).run s =
      m >>= fun a => pure (a, s) := rfl
  rw [hrun]
  exact (h.bind fun a => .pure (a, s) 0).mono (by simp)

/-- The honest proposer's claim makes at most `P.grid` external queries, that is queries to the
step law. A query count, not a running time. -/
theorem isQueryBounded_honestProposer_claim (P : Params) (history : History P.grid)
    (state : (honestProposer P).State) :
    (((honestProposer P).claim history).run state).IsQueryBounded P.grid := by
  exact isQueryBounded_run_lift (isQueryBounded_countTrue history.bits P.grid) state

/-- A uniform coin is a private sample and makes no external query. -/
private theorem isQueryBounded_uniformCoin (N : ℕ) : (uniformCoin N).IsQueryBounded 0 := by
  unfold uniformCoin
  split
  · exact .pure _ 0
  · exact ProbOracleComp.IsQueryBounded.sample _

/-- The honest proposer's copy draws its coin as a private sample, which is free, and makes no
query to the step law. -/
theorem isQueryBounded_honestProposer_coin (P : Params) (history : History P.grid)
    (claim : Fin (P.grid + 1)) : ((honestProposer P).coin history claim).IsQueryBounded 0 :=
  isQueryBounded_uniformCoin P.grid

/-- The honest challenger's decision to abort makes at most `P.challengerSamples` external
queries, that is queries to the step law. A query count, not a running time. -/
theorem isQueryBounded_honestChallenger_abort (P : Params) (history : History P.grid)
    (round : Round P.grid) (state : (honestChallenger P).State) :
    (((honestChallenger P).abort history round).run state).IsQueryBounded
      P.challengerSamples := by
  exact isQueryBounded_run_lift
    (((isQueryBounded_countTrue history.bits P.challengerSamples).bind fun _ => .pure _ 0).mono
      (by simp)) state

/-- The honest challenger's copy draws its coin as a private sample, which is free, and makes no
query to the step law. -/
theorem isQueryBounded_honestChallenger_coin (P : Params) (history : History P.grid)
    (claim : Fin (P.grid + 1)) : ((honestChallenger P).coin history claim).IsQueryBounded 0 :=
  isQueryBounded_uniformCoin P.grid

/-- The verifier's sample count at `Params.figure1`, which is the count printed in Figure 1, is at
most `192 (150 K + 1) ^ 2 log 100 + 1`, since `⌈150 K⌉ < 150 K + 1`. It does not depend on `T`. -/
theorem Params.figure1_verifierSamples_le (K : ℝ≥0) (T : ℕ) :
    ((Params.figure1 K T).verifierSamples : ℝ) ≤ 192 * (150 * K + 1) ^ 2 * Real.log 100 + 1 := by
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  have hd : ((⌈150 * (K : ℝ)⌉₊ : ℕ) : ℝ) ≤ 150 * K + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hd2 : ((⌈150 * (K : ℝ)⌉₊ : ℕ) : ℝ) ^ 2 ≤ (150 * K + 1) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hd 2
  have hlog : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
  have hx : 0 ≤ 192 * ((⌈150 * (K : ℝ)⌉₊ : ℕ) : ℝ) ^ 2 * Real.log 100 := by positivity
  refine (Nat.ceil_lt_add_one hx).le.trans ?_
  nlinarith

/-- `log 100 < 4.86`, from `100 < 2 ^ 7` and `log 2 < 0.6931471808`. -/
private theorem log_hundred_lt : Real.log 100 < 4.86 := by
  real_log [Real.log_two_lt_d9, show (100 : ℝ) ≤ 2 ^ (7 : ℕ) by norm_num]

/-- `log 200 < 5.5452`, from `200 < 2 ^ 8` and `log 2 < 0.6931471808`. -/
private theorem log_two_hundred_lt : Real.log 200 < 5.5452 := by
  real_log [Real.log_two_lt_d9, show (200 : ℝ) ≤ 2 ^ (8 : ℕ) by norm_num]

/-- The verifier's sample count at `Params.figure1` is `O(K ^ 2)`: at most `42000000 K ^ 2 + 1868`.
It does not depend on `T`. -/
theorem Params.figure1_verifierSamples_le_mul_sq (K : ℝ≥0) (T : ℕ) :
    ((Params.figure1 K T).verifierSamples : ℝ) ≤ 42000000 * K ^ 2 + 1868 := by
  have hK : (0 : ℝ) ≤ K := K.coe_nonneg
  have h1 : ((150 : ℝ) * K + 1) ^ 2 ≤ 45000 * K ^ 2 + 2 := by
    nlinarith [sq_nonneg (150 * (K : ℝ) - 1)]
  have hlog0 : 0 ≤ Real.log 100 := Real.log_nonneg (by norm_num)
  have h2 : 192 * ((150 : ℝ) * K + 1) ^ 2 * Real.log 100 ≤ 192 * (45000 * K ^ 2 + 2) * 4.86 := by
    have := mul_le_mul h1 log_hundred_lt.le hlog0 (by positivity)
    nlinarith
  have := Params.figure1_verifierSamples_le K T
  nlinarith

/-- The verifier's sample count at the default constants is at most `20000 log 200 K ^ 2 + 1`; this
exact form is the one to use when the constant matters. It does not depend on `T`. -/
theorem Params.default_verifierSamples_le (K : ℝ≥0) (T : ℕ) :
    ((Params.default K T).verifierSamples : ℝ) ≤ 20000 * Real.log 200 * K ^ 2 + 1 := by
  have hval : -Real.log (1 / 100 / 2) / (2 * (1 / (200 * (K : ℝ))) ^ 2) =
      20000 * Real.log 200 * K ^ 2 := by
    rcases eq_or_ne (K : ℝ) 0 with hK | hK
    · simp [hK]
    · rw [show (1 : ℝ) / 100 / 2 = (200 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
      field_simp
      ring
  have hx : 0 ≤ 20000 * Real.log 200 * (K : ℝ) ^ 2 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 200 by norm_num)
    positivity
  change ((⌈-Real.log (1 / 100 / 2) / (2 * (1 / (200 * (K : ℝ))) ^ 2)⌉₊ : ℕ) : ℝ) ≤ _
  rw [hval]
  exact (Nat.ceil_lt_add_one hx).le

/-- The verifier's sample count at the default constants is `O(K ^ 2)`: at most
`111000 K ^ 2 + 1`, from `log 200 < 8 log 2`. The Lean development accompanying the source proves
`106000 k ^ 2 + 1` for its expected count (`vera_fast`) with a sharper bound on `log 200`; the
exact form `Params.default_verifierSamples_le` is the statement to use when the constant matters.
It does not depend on `T`. -/
theorem Params.default_verifierSamples_le_mul_sq (K : ℝ≥0) (T : ℕ) :
    ((Params.default K T).verifierSamples : ℝ) ≤ 111000 * K ^ 2 + 1 := by
  have hK2 : (0 : ℝ) ≤ (K : ℝ) ^ 2 := sq_nonneg _
  have := Params.default_verifierSamples_le K T
  nlinarith [log_two_hundred_lt]

end Cslib.Interactive.Debate
