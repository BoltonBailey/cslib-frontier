/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.S2P.GSTSDefeaters.Pinning
public import CslibFrontier.Computability.Complexity.Classes.S2P.GSTSDefeaters.Deterministic
public import CslibFrontier.Computability.Complexity.Classes.S2P.GSTSDefeaters.Randomized

/-!
# Gutfreund–Shaltiel–Ta-Shma Deterministic and Randomized SAT / PSAT Defeaters

Public barrel re-exporting the Gutfreund–Shaltiel–Ta-Shma (CCC 2005; *Computational Complexity*
16(3), 2007, Theorems 3.1 and 4.3) deterministic and randomized `SAT` / `PSAT` defeaters:

* `CslibFrontier.Computability.Complexity.Classes.S2P.GSTSDefeaters.Pinning`: prefix
  satisfiability (`Cslib.Complexity.PSAT`, `Cslib.Complexity.encPSAT`) and the unit-clause-prefix
  self-reduction `Cslib.Complexity.pinCNF` with two-sided length bounds
  (`Cslib.Complexity.length_encCNF_pinCNF_bounds`) and downward self-reducibility
  (`Cslib.Complexity.pinCNF_mem_SAT_iff_or`).
* `CslibFrontier.Computability.Complexity.Classes.S2P.GSTSDefeaters.Deterministic`: deterministic
  polynomial-time triple `SAT` and `PSAT` defeaters
  (`Cslib.Complexity.gsts_polyTime_triple_sat_and_psat_defeater`, GSTS 2007, Theorem 3.1).
* `CslibFrontier.Computability.Complexity.Classes.S2P.GSTSDefeaters.Randomized`: split-coin
  `5 / 48` randomized `SAT` defeater
  (`Cslib.Complexity.gsts_randomized_sat_defeater_of_SAT_notMem_BPP`, GSTS 2007, Theorem 4.3).
-/
