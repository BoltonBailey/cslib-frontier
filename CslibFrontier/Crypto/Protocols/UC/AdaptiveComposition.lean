/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition.Defs
public import CslibFrontier.Crypto.Protocols.UC.AdaptiveComposition.Regroup

/-!
# Single-session adaptive UC composition (snapshot corruption model)

Re-exports the single-subroutine composition hierarchy for this library's **snapshot, call-bounded
adaptive-corruption port model** (`AdaptiveComposition.Defs` and `AdaptiveComposition.Regroup`,
built on `UC.Adaptive` and `UC.AdaptiveDummyAdversary`), mirroring static single-session
composition in `UC.Composition` (#6043). These results are **not** [Canetti2020] Theorem 3 (§2.3),
Theorem 22 (§6.1), or §7.1.1's write-once / non-erasing storage and coin-exposure model:
participants are bounded only by oracle call counts per activation, sessions are fixed to one
`n`-party subroutine instance, and `.nonErasing` histories record caller-supplied `view` snapshots.

* `AdaptiveComposition.Defs`: `AdaptiveHybridProtocol`, `AdaptiveHybridView`,
  `AdaptiveComposeState`, `subPartyMachine`, `composeAdaptive`, `absorbAdaptiveMachine`,
  `absorbAdaptiveHybrid`, `adaptiveHybridSimMachine`, `adaptiveHybridSim`,
  `absorbAdaptiveCheckPoly`, `AdaptiveAdversary.CorruptSync`, and call-budget preservation.
* `AdaptiveComposition.Regroup`: `adaptiveExec_compose_dummy`,
  `corruptSync_adaptiveDummyAdversary`, `corruptSync_static_iff`,
  `adaptiveAdvantage_compose_dummy_le_at`, `eval_adaptiveExec_compose_sim_of_corruptSync`,
  `adaptiveAdvantage_compose_of_corruptSync`, `AdaptiveEmulatesDummyWithin.compose`,
  `AdaptiveEmulatesWithin.compose`, and `AdaptiveEmulates.compose`.

## References

* [R. Canetti, *Universally Composable Security*][Canetti2020], J. ACM 67(5), Article 28, 2020
  (ePrint 2000/067 of Feb 11, 2020): Section 2.3 (Theorem 3) and Section 7.1.1 (p. 28:71).
-/
