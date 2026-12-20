/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Layout
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulator
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Hybrid

/-!
# Malicious `n`-Party `fAuthGMW`-Hybrid GMW: Protocol, Simulator, and Transition Laws

Barrel module re-exporting the wire layout and `MaliciousGMW` scoped `grind` spine (`Layout`),
finite-state straight-line simulator and ideal-machine transition laws (`Simulator`), and
`fAuthGMW`-hybrid protocol and real-machine transition laws (`Hybrid`).

The OT-hybrid realization of `fAuthGMW` remains open under `#1212`; this development proves the
`fAuthGMW`-hybrid realization of `fsfe (MPC.circuitFunctionality n wIn wOut C)` in this library's
static-corruption, pull-only UC execution model (no equivalence with ITM UC [Canetti2020] is
claimed).

## Submodules

* `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Layout`: wire
  layout, topological wire specification (`gmwWireSpec`), expected logical wire values
  (`gmwExpectedVal`), `WireDeps`, and the `MaliciousGMW` scoped `grind` spine.
* `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Simulator`:
  bounded wire operations (`FinGateOp`, `FinWireOp`), `BoundedAuthState`, `maliciousGMWAuthSim`,
  `AuthGMWState.InBounds`, `gmwFlushedState`, and `gmwIdealMachine` transition laws.
* `CslibFrontier.Crypto.Protocols.UC.Constructions.OTCompleteness.MaliciousGMW.Hybrid`:
  `maliciousGMWAuthHybrid`, `maliciousGMWAuthProtocol`, call-budget bounds, command-list folding
  invariants, and `gmwRealMachine` transition laws.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4: UC execution and
  realization.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*][BonehShoup2023], v0.6, §23.5.3
  (printed pp. 1043–1044): ideal SFE specification adapted by `fsfe`.
* [O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*][Goldreich2004],
  Section 7.5.2.3 (pp. 705–707): multi-party Boolean circuit evaluation.
-/
