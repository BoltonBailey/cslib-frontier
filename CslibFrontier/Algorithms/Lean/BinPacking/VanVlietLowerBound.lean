/-
Copyright (c) 2026 Karn Seth, Davide Paglieri. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Karn Seth, Davide Paglieri
-/

module
-- upstream: candidate

public import CslibFrontier.Algorithms.Lean.BinPacking.VanVlietLowerBound.Sylvester
public import CslibFrontier.Algorithms.Lean.BinPacking.VanVlietLowerBound.LPBound
public import CslibFrontier.Algorithms.Lean.BinPacking.VanVlietLowerBound.ProblemBridge
public import CslibFrontier.Algorithms.Lean.BinPacking.VanVlietLowerBound.Randomized

/-!
# Brown–Liang and van Vliet Lower Bounds for Online Bin Packing

Umbrella module re-exporting the four focused submodules formalizing van Vliet's (1992)
prefix-stopping Sylvester-sequence LP-dual lower bound for online bin packing (`> 1.5401` at
`k = 5`, and `> 1.5401474` at `k = 6`, subsuming Brown–Liang `> 1.536` at `k = 4`; this is van
Vliet's Sylvester prefix-stopping bound rather than the later Balogh–Békési–Galambos 2012
construction), arbitrary large integer capacities (`C ≥ k * sylvesterPred k`), the canonical
`Cslib.DataStructure.Online.Problem` bridge, a sharp 2-phase `(1, C - 1)` lower bound for every
capacity `C ≥ 3`, and the Yao-minimax lift to both countably supported mixed strategies
(`RandStrategy`, i.e., `PMF (DetStrategy _)`) and general behavioural randomized strategies
(`BehavioralStrategy`, admitting fresh independent coins at every step) against an oblivious
adversary:

- `VanVlietLowerBound.Sylvester`: Sylvester sequence arithmetic (`sylvester`, `sylvesterPred`,
  `sylvesterCap`, `sylvesterSize`, `sylvesterCapSize`), dual weights and phase multipliers
  (`sylvesterIdxWeight`, `sylvesterWeight`, `sylvesterPhaseMult`, `sylvesterNum`, `sylvesterDen`,
  `sylvesterOptCount`), telescoping identities, and exact numerical evaluations (`k = 2, …, 6`).
- `VanVlietLowerBound.LPBound`: generic `SylvesterProfile` LP-dual engine, minimal-capacity stream
  API (`sylvesterPhase`, `sylvesterPrefix`, `sylvesterSuffix`, `sylvesterOptBin`,
  `sylvesterOptPacking`, `sylvesterHasGe`), and parametric and concrete deterministic `OnlinePacker`
  lower bounds (Yao `3/2`, Brown–Liang `217/141 > 1.536`, van Vliet `56029/36379 > 1.5401`, and
  six-phase `386569703/250995257 > 1.5401474`).
- `VanVlietLowerBound.ProblemBridge`: canonical `binPackingProblem C`, schedule-cost and offline
  packing equivalence, computable bidirectional fidelity bridge
  `OnlinePacker C ↔ DetStrategy (binPackingProblem C)`, First Fit `2`-competitiveness witness, and
  `DetStrategy` ratio-violation corollaries.
- `VanVlietLowerBound.Randomized`: unified linear-weighted Yao-minimax lower-bound lift for both
  countably supported mixed strategies (`RandStrategy`, i.e., `PMF (DetStrategy _)`) and general
  behavioural randomized strategies (`BehavioralStrategy`), sharp 2-phase `(1, C - 1)`
  deterministic, mixed, and behavioural non-`1`-competitiveness for every `C ≥ 3`, and concrete
  mixed and behavioural Brown–Liang and van Vliet lower bounds.

## References

- Donna J. Brown (1979), A Lower Bound for On-Line One-Dimensional Bin Packing Algorithms,
  Technical Report R-864, Coordinated Science Laboratory, University of Illinois.
- Frank M. Liang (1980), A Lower Bound for On-Line Bin Packing,
  Information Processing Letters 10(2):76–79.
- André van Vliet (1992), An Improved Lower Bound for On-Line Bin Packing Algorithms,
  Information Processing Letters 43(5):277–284.
-/
