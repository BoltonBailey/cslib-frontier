/-
Copyright (c) 2026 Karn Seth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Sampling.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.UCObliviousTransfer.Sampling.Simulator

/-!
# Sampling Bridge between Fair-Coin (`sampleExp`) and Ideal-Sampling PVW08 OT Protocol

Re-exports the protocol and simulator sampling bridges connecting the fair-coin
(`PrimeOrderGroupFamily.sampleExp`), state-sanitized protocol `pvwOTProtocol`, simulator
`pvwOTSim`, and fixed-CRS machine `pvwFixedCRSMachineSampled` — for a shifted-key variant of
[PeikertVaikuntanathanWaters2008] (Sections 3–5; locator not verified) — to their exact-sampling
counterparts `pvwOTProtocolIdeal`, `pvwOTSimIdeal`, and `pvwFixedCRSMachine` (`pvwUnifExp`) in the
static-corruption, pull-based, single-session local $\mathcal{F}_{\mathrm{crs}}$-hybrid UC port
model (#8377 / #5293). The sanitized `sampleExp` protocol is built so that strict-PPT (`IsPPT`)
certificates can be proved; no `IsPPT` statement or computational emulation theorem is proved in
this module.

* `Sampling.Protocol`: fixed-CRS reduction (`eval_exec_pvwOTProtocol_eq_fixedCRS`), four-draw
  ciphertext sampler bridge (`closeTo_pvwSampleEncPairSampled`), and one-pass protocol closeness
  (`closeTo_eval_run_pvwFixedCRSMachineSampled`, `closeTo_eval_exec_pvwOTProtocol_ideal`,
  `advantage_pvwOTProtocol_ideal_le`).
* `Sampling.Simulator`: corrupt-both exact execution identity (`eval_exec_pvwOT_corruptBoth`) and
  one-pass simulator closeness (`closeTo_eval_exec_pvwOTSim_ideal`).

Internal `sampleExp`-to-uniform bind combinators shared across the two submodules live in
`Sampling.Internal`, which is imported privately and never re-exported here.

## Main results

* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOTProtocol_eq_fixedCRS`: fixed-CRS reduction for the
  fair-coin (`sampleExp`) sanitized protocol `pvwOTProtocol` over any client program type `α`.
* `Cslib.Crypto.Protocols.UC.closeTo_eval_run_pvwFixedCRSMachineSampled`: arbitrary-type
  `CloseTo` distance bound between `pvwFixedCRSMachineSampled` and `pvwFixedCRSMachine`.
* `Cslib.Crypto.Protocols.UC.closeTo_eval_exec_pvwOTProtocol_ideal`: arbitrary-type `CloseTo`
  distance bound between `pvwOTProtocol` and `pvwOTProtocolIdeal` under `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.advantage_pvwOTProtocol_ideal_le`: `Game.advantage` bound between
  `pvwOTProtocol` and `pvwOTProtocolIdeal` under `dummyAdversary`.
* `Cslib.Crypto.Protocols.UC.eval_exec_pvwOT_corruptBoth`: exact execution identity between
  `pvwOTProtocol` (`dummyAdversary`) and `fot Bool` (`pvwOTSim`) when `0 ∈ C ∧ 1 ∈ C`.
* `Cslib.Crypto.Protocols.UC.closeTo_pvwSampleEncPairSampled`: `4 / 2 ^ κ` closeness bridge
  between `pvwSampleEncPairSampled` and `pvwSampleEncPair`.
* `Cslib.Crypto.Protocols.UC.closeTo_eval_exec_pvwOTSim_ideal`: `CloseTo` distance bound between
  `pvwOTSim` and `pvwOTSimIdeal` against `fot Bool`.

## References

* [C. Peikert, V. Vaikuntanathan, B. Waters, *A Framework for Efficient and Composable Oblivious
  Transfer*][PeikertVaikuntanathanWaters2008]: Sections 3–5 (locator not verified; dual-mode
  cryptosystems, generic UC OT protocol, and DDH instantiation).
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001]: local CRS
  functionality $\mathcal{F}_{\mathrm{crs}}$.
* [R. Canetti, *Universally Composable Security*][Canetti2020]: UC execution and hybrid models.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023]:
  Section 10.5 (Attack Game 10.6, DDH) and Section 23.5.7 ($\mathcal{F}_{\mathrm{ot}}$).
-/
