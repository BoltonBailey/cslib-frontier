/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH.Defs
public import CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH.OracleTrace
public import CslibFrontier.Computability.Complexity.FineGrained.NondeterministicSETH.Simulation

/-!
# Nondeterministic extensions of ETH/SETH (`NETH`, `NSETH`) and fine-grained oracle simulation

This barrel re-exports the parameterized nondeterministic/co-nondeterministic time classes,
the hypotheses `NETH` and `NSETH` of Carmosino, Gao, Impagliazzo, Mihajlin, Paturi, and Schneider
[CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], and **unconditional** linear-time native
`MultiTapeTM` simulations of adaptive deterministic and single-valued nondeterministic
(`exists_good_coins`, with no halting-probability or expected-time bound) fine-grained oracle Turing
reductions to targets in `NTIME ∩ coNTIME`:

1. `NondeterministicSETH.Defs`: `Cslib.Complexity.NondetDecidableInTimeO`,
   `CoNondetDecidableInTimeO`, `NondetDecidableInExpTime`, `CoNondetDecidableInExpTime`,
   `CoNondetDecidableInSubexpTime`, bridges to `NTIME`, `DecidableInTimeO`, and
   `SolvesWithErrorInTimeO`, and `NETH` / `NSETH` with `ETH_of_NETH` and `SETH_of_NSETH`.
2. `NondeterministicSETH.OracleTrace`: `Cslib.Complexity.oracleQueryLogFrom`, `oracleQueryLog`,
   `oracleQueryLog_replicate_false`, `FineGrainedOracleReduction`, and
   `SingleValuedNondetFineGrainedOracleReduction`.
3. `NondeterministicSETH.CertStream`, `NondeterministicSETH.SimMachine`, and
   `NondeterministicSETH.Simulation`: framed certificate stream codec and single-pass verifier,
   closed `MultiTapePTM` stream-output simulator, and the four constructive simulation transfer
   headlines.

**Refutation status.** On `main`, `Cslib.Complexity.CountingNativeEndpoint.not_ETH` and
`Cslib.Complexity.CountingNativeEndpoint.not_SETH` refute `ETH` and `SETH`; combined with
`Cslib.Complexity.ETH_of_NETH` and `Cslib.Complexity.SETH_of_NSETH`, both `NETH` and `NSETH` are
refuted outright. Accordingly, this module does not export vacuous `¬NSETH` contrapositive
corollaries; its headlines are the unconditional constructive simulation transfer theorems below.

## Main definitions

* `Cslib.Complexity.NondetDecidableInTimeO`, `Cslib.Complexity.CoNondetDecidableInTimeO`,
  `Cslib.Complexity.NondetDecidableInExpTime`, `Cslib.Complexity.CoNondetDecidableInExpTime`,
  `Cslib.Complexity.CoNondetDecidableInSubexpTime`: native verifier-based parameterized
  nondeterministic and co-nondeterministic time.
* `Cslib.Complexity.NETH`, `Cslib.Complexity.NSETH`: nondeterministic exponential time hypotheses
  (both refuted on `main` via `CountingNativeEndpoint.not_ETH` / `not_SETH`).
* `Cslib.Complexity.oracleQueryLogFrom`, `Cslib.Complexity.oracleQueryLog`: coin-indexed
  `(query, answer)` log of a saved-coin `MultiTapePTM` execution, bridged to
  `CslibFrontier/Computability/Machines/Turing/MultiTape/Probabilistic/Replay/Oracle.lean`.
* `Cslib.Complexity.FineGrainedOracleReduction`,
  `Cslib.Complexity.SingleValuedNondetFineGrainedOracleReduction`: adaptive deterministic and
  single-valued nondeterministic (`exists_good_coins`, requiring one good halting run per instance
  with no halting-probability or expected-time bound) fine-grained Turing reductions on canonical
  `Turing.MultiTapePTM`.

## Main results

* `Cslib.Complexity.nondetDecidableInExpTime_of_fineGrainedOracleReduction`,
  `Cslib.Complexity.coNondetDecidableInExpTime_of_fineGrainedOracleReduction`,
  `Cslib.Complexity.nondetDecidableInExpTime_of_singleValuedNondetFineGrainedOracleReduction`,
  `Cslib.Complexity.coNondetDecidableInExpTime_of_singleValuedNondetFineGrainedOracleReduction`:
  unconditional constructive native `MultiTapeTM` `NTIME` / `coNTIME` simulation of adaptive
  deterministic and single-valued nondeterministic (`exists_good_coins`) fine-grained Turing
  reductions.
* `Cslib.Complexity.oracleQueryLog_replicate_false`: exact agreement of coin-indexed
  `oracleQueryLog` on all-`false` coins with `Turing.MultiTapePTM.oracleReplies` and
  `replayPrefix`.
* `Cslib.Complexity.NondetDecidableInTimeO.mem_NTIME`,
  `Cslib.Complexity.DecidableInTimeO.nondetDecidableInTimeO`,
  `Cslib.Complexity.DecidableInExpTime.nondetDecidableInExpTime`,
  `Cslib.Complexity.DecidableInExpTime.coNondetDecidableInExpTime`,
  `Cslib.Complexity.SolvesWithErrorInTimeO.nondetDecidableInTimeO`,
  `Cslib.Complexity.SolvesWithErrorInTimeO.coNondetDecidableInTimeO`: parameterized class bridges.
* `Cslib.Complexity.ETH_of_NETH`, `Cslib.Complexity.SETH_of_NSETH`: hypothesis implications.

## References

* [M. L. Carmosino, J. Gao, R. Impagliazzo, I. Mihajlin, R. Paturi, S. Schneider,
  *Nondeterministic Extensions of the Strong Exponential Time Hypothesis and Consequences for
  Non-reducibility*][CarmosinoGaoImpagliazzoMihajlinPaturiSchneider2016], ITCS 2016, pp. 261–270.
-/
