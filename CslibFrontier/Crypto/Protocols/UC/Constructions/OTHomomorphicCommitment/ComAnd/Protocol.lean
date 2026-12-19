/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Layout
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Hybrid
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Sim
public import CslibFrontier.Crypto.Protocols.UC.Constructions.OTHomomorphicCommitment.ComAnd.Protocol.Completeness

/-!
# Committed-AND Protocol, Straight-Line Simulator, Handler Semantics, and Completeness

Barrel module re-exporting the `fHCom2`-hybrid committed-AND protocol `comAndProtocol cap`, its
straight-line simulator `comAndSim cap`, call-budget bounds, single-step real/ideal handler
equations, and honest-run completeness `eval_exec_comAndHonestEnv`:

* `Layout`: extended capacity `extCap`, auxiliary slot/opening layout (`andRSlot`, `andUSlot`,
  `andLin1`, `andLin2`), 5-line AND algebra, wire/state types, and pure `HComState` mirrors.
* `Hybrid`: `comAndHybrid`, `comAndProtocol`, call-budget bounds, and `closeEval_real_*` equations.
* `Sim`: `comAndSim`, call-budget bound, pure sync mirrors, `midMachine`, and `closeEval_ideal_*`.
* `Completeness`: honest-delivery environment `comAndHonestEnv` and `eval_exec_comAndHonestEnv`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], Section 4.
* [R. Canetti, M. Fischlin, *Universally Composable Commitments*][CanettiFischlin2001], Figure 2.
-/
