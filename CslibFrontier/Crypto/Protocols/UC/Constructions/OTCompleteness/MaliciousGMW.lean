/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Protocol
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Completeness
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Ports
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.SimStep
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Certificates
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Realize

/-!
# Malicious `n`-Party Boolean-Circuit GMW Realization of `fsfe` in the `fAuthGMW`-Hybrid Model

Umbrella module re-exporting the original `fAuthGMW`-hybrid `n`-party Boolean-circuit construction
`maliciousGMWAuthProtocol n wIn wOut C := compose (maliciousGMWAuthHybrid n wIn wOut C)
(fAuthGMW n (gmwCap n wIn wOut C)).toProtocol`, its straight-line simulator `maliciousGMWAuthSim`,
exact zero-error call-bounded UC realization of `fsfe (MPC.circuitFunctionality n wIn wOut C)`,
honest-run completeness, concrete circuit witnesses, and fixed-circuit uniform strict-PPT
word-port emulation and `Protocol.IsPPT` certificates (`Ports`, `SimStep`, `Certificates`,
`Realize`).

The OT-hybrid realization of `fAuthGMW` and `κ`-indexed / growing-circuit-family uniformity
remain open under `#1212`. Here strict-PPT uniformity holds in `(κ, replyBound, Cset, req, state)`
(and `(1^κ, z)` for closed executions) for *fixed* `(n, wIn, wOut, C)` and fixed `M` (not
uniformly or `poly(n, wIn, wOut, |C|, M)` across growing circuits, as the `encFinite`/`of_finite`
witnesses scale with `Nat.card _`), and `Protocol.IsPPT` is proved for the capacity-matched
`maliciousGMWAuthBoundedProtocol` (rather than `maliciousGMWAuthProtocol` directly). No equivalence
with polynomial-time ITM UC ([Canetti2020]) is claimed.

## Submodules

* `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Protocol`: wire
  layout, hybrid protocol, finite-state simulator, call-budget bounds, and machine transition laws.
* `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulation`: exact
  zero-error execution equality `exec_maliciousGMWAuth_eq` and `realizes_maliciousGMW_in_authGMW`.
* `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Completeness`:
  honest-run completeness `eval_exec_maliciousGMWAuthHonestEnv` and concrete 2-party / 3-party
  circuit witnesses.
* `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Ports`: word ports,
  finiteness witnesses, and reply-length bounds for SFE and `fAuthGMW`-hybrid GMW interfaces.
* `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.SimStep`:
  finite-state `fAuthGMWBounded` and lowered word-step strict-PPT lemmas for the hybrid and
  simulator.
* `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Certificates`:
  uniform strict-PPT certificates (`IdealFunctionality.IsPPT`, `HybridProtocol.IsPPT`,
  `Protocol.IsPPT`, `Adversary.IsPPT`, and `Machine.IsReplyBounded`) for `fsfe`, `fAuthGMWBounded`,
  `maliciousGMWAuthBoundedProtocol`, and `maliciousGMWAuthSim`.
* `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Realize`:
  `Computational.Witness` and `Computational.EmulatesOn` for both `maliciousGMWAuthProtocol` and
  `maliciousGMWAuthBoundedProtocol`, plus `ExecCap`-hardened realization and uniform strict-PPT
  closed-execution laws (`isPPT_real_exec_maliciousGMWAuth`) stated for `maliciousGMWAuthProtocol`
  (transferring to `maliciousGMWAuthBoundedProtocol` via `exec_maliciousGMWAuthBounded_eq`).

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution and
  realization.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/
