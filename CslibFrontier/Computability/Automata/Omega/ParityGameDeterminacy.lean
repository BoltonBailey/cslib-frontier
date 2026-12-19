/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy.Arena
public import CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy.Zielonka
public import CslibFrontier.Computability.Automata.Omega.ParityGameDeterminacy.ProgressMeasure

/-!
# Finite Parity Games: Zielonka Positional Determinacy and Jurdziński Small Progress Measures

Strictly zero-`Real` and zero-`Complex` (`assert_not_exists Real`, `assert_not_exists Complex`)
umbrella module re-exporting the formalization of finite two-player turn-based infinite-duration
max-parity games across three focused submodules:

* `ParityGameDeterminacy.Arena`: sink-free arenas `ParityGame`, winning conditions
  (`EvenWinsPlay`, `OddWinsPlay`, `WinsPlay`, `limSupPrio`), polarity-flipping duality `dual`,
  history-dependent (`HistStrategy`) and positional (`PosStrategy`) strategies, induced plays
  (`playPrefix`, `playOf`), and winning regions (`winEven`, `winOdd`).
* `ParityGameDeterminacy.Zielonka`: finite attractors (`finAttrStep`, `finAttractor`), executable
  McNaughton–Zielonka solver (`zielonkaOn`, `zielonkaEven`), uniform positional determinacy
  (`positional_determinacy`), and exact solver soundness/completeness (`mem_zielonkaEven_iff`)
  ([EmersonJutla1991], [Mostowski1991], [McNaughton1993], [Zielonka1998]).
* `ParityGameDeterminacy.ProgressMeasure`: reverse-lexicographic progress order (`tupleEqAbove`,
  `tupleLtAbove`, `tupleLeAbove`, `ProgStep`, `progStepBool`), small parity progress measures
  (`SmallMeasure`, `IsSmallProgressMeasure`, `IsStrategyMeasure`), exact characterizations
  (`posWinsEvenFrom_iff_strategyMeasure`, `mem_winEven_iff_smallProgressMeasure`), and computable
  polynomial-bit `NP ∩ coNP` verifiers (`verifyEvenCert`, `verifyOddCert`,
  `witness_certificate_dichotomy`) ([Jurdzinski1998], [Jurdzinski2000]).

## References

* [EmersonJutla1991]
* [Mostowski1991]
* [McNaughton1993]
* [Zielonka1998]
* [Jurdzinski1998]
* [Jurdzinski2000]
-/

assert_not_exists Real
assert_not_exists Complex
