/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.DrawnTransfer.Bound
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.DrawnTransfer.PPT
public import CslibFrontier.Crypto.Protocols.MPC.Yao.PlainDDHOT.DrawnTransfer.PrvSim

/-!
# Yao's protocol in the plain model: one key-derivation and one DDH distinguisher

This umbrella module re-exports the concrete drawn-transfer advantage bound and uniform strict-PPT
reduction certificates for a corrupted evaluator in `Yao.kdfDDHProbFamily`
(`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Games.lean`), a step towards the plain-model
statement of Theorem 7 of Lindell and Pinkas [LindellPinkas2009] (#6045, criterion 2).

The implementation is organized across three companion submodules under
`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/DrawnTransfer/`:

* `DrawnTransfer.Bound`: defines `Yao.kdfDDHDrawnTransferEnv` and proves the concrete
  per-parameter bound `Yao.advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul`, where
  the transfer hybrids telescope before any absolute value is taken so that the bound uses one
  `prv.sim`, one key-derivation, and one DDH distinguisher with factor `2 ^ L n`.
* `DrawnTransfer.PrvSim`: proves the uniform strict-PPT certificate
  `Yao.isPPT_kdfDDHProbEnvToPrvSim` for the `prv.sim` adversary `Yao.kdfDDHProbEnvToPrvSim`.
* `DrawnTransfer.PPT`: proves uniform strict-PPT certificates
  (`Yao.isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`,
  `Yao.isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`) and provides the
  `DrawnTransfer.Internal` word-level step model shared with
  `CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Factor.lean`.

Asymptotic security applying `F.DDH`, `F.SecureKDF`, and `prv.sim` security of `Gs` is assembled in
`CslibFrontier/Crypto/Protocols/MPC/Yao/PlainDDHOT/Asymptotic.lean`.

## Main definitions

* `Cslib.Crypto.Protocols.MPC.Yao.kdfDDHDrawnTransferEnv`: the environment program of a transfer
  drawn with fair coins.

## Main results

* `Cslib.Crypto.Protocols.MPC.Yao.advantage_idealGame_realGame_kdfDDHProbFamily_evaluator_le_mul`
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_kdfDDHProbEnvToPrvSim`
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_roundEnvToKDFDistinguisher_kdfDDHDrawnTransferEnv`
* `Cslib.Crypto.Protocols.MPC.Yao.isPPT_roundEnvToDDHDistinguisher_kdfDDHDrawnTransferEnv`

## References

* [Y. Lindell and B. Pinkas, *A Proof of Security of Yao's Protocol for Two-Party
  Computation*][LindellPinkas2009]
-/
