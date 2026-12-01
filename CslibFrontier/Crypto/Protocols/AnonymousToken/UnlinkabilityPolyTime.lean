/-
Copyright (c) 2026 Samuel Schlesinger, Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Karn Seth
-/

module
-- upstream: candidate


public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.Encoding
public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.ZKDistinguisher
public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.SimLoops
public import CslibFrontier.Crypto.Protocols.AnonymousToken.UnlinkabilityPolyTime.HidingReduction

/-!
# Polynomial-time reduction witnesses for VOLE-ACT malicious-issuer unlinkability

This module certifies the two adaptive malicious-issuer unlinkability reductions in
`Cslib.Crypto.AnonymousToken.Unlinkability`
(`CslibFrontier/Crypto/Protocols/AnonymousToken/Unlinkability.lean`) in the uniform strict-PPT
word calculus:

* `Cslib.Crypto.AnonymousToken.Unlinkability.zkDistinguisherWord` and
  `Cslib.Crypto.AnonymousToken.Unlinkability.isOraclePPT_zkDistinguisherWord`: uniform strict
  oracle-PPT multi-instance ZK distinguisher realizing `Unlinkability.zkDistinguisher` via
  total decoding of adversary stage outputs and external-proof prefix truncation (`proofBound`),
  preserving exact `PMF` law on both `multiProofZKRealGame` and `multiProofZKSimGame`
  (`eval_multiProofZKWordGame_eq`).
* `Cslib.Crypto.AnonymousToken.Unlinkability.unlinkHidingReductionWord` and
  `Cslib.Crypto.AnonymousToken.Unlinkability.isPPT_unlinkHidingReductionWord`: uniform strict
  PPT `Encryption.WordAdversary` realizing `Unlinkability.unlinkHidingReduction` via
  `sampleDyadicIndex` padding over `dyadicSize (2 + preRounds n + challengeSpends n)`, matching
  `Com.toScheme.hidingExperiment (unlinkHidingReduction …)` up to exact sampling-range scaling
  (`advantage_hidingGame_unlinkHidingReductionWord_eq`).
* `Cslib.Crypto.AnonymousToken.Unlinkability.WordMultiProofZK`: novel uniform strict oracle-PPT
  word-level multi-instance zero-knowledge assumption (neither following from nor implying
  `[Goldreich1998Fragments]` Definition 4.3.8, pp. 151–152; non-vacuous as an interface
  assumption, while `WordProverSystem.simulate` receives only honest `ck` and has no trapdoor or
  programmable-oracle interface, so concrete proof systems whose simulator relies on trapdoor
  setup or programmable-oracle access require extending this oracle-free interface); combining it
  with standard `CommitmentScheme.ComputationalHiding` (`[BonehShoup2023]` Section 8.12, p. 344,
  Definition 8.8) via `unlinkabilityExperiment_advantage_le` yields asymptotic adaptive
  unlinkability (`negligible_unlinkabilityWordGame_of_wordMultiProofZK`).

Non-black-box `G8 → G8.5` CRT witness-reuse decoupling in
`Cslib.Crypto.AnonymousToken.CRTDecoupling` remains outside uniform strict-PPT scope because
`g8Game` / `badH5HidingReduction` / `badH5BindingReduction` sample an entire exponential-size
`H5` random-oracle function table.
-/
