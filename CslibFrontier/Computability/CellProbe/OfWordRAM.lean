/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.CellProbe.OfWordRAM.Layout
public import CslibFrontier.Computability.CellProbe.OfWordRAM.Deterministic
public import CslibFrontier.Computability.CellProbe.OfWordRAM.Randomized

/-!
# Simulating Word-RAM Programs in the Adaptive Cell-Probe Model

Barrel module re-exporting the computational simulation bridge (`Cslib.CellProbe`) from
deterministic, finite-tree randomized, and unbounded Las Vegas Word-RAM executions
(`Cslib.WordRAM`) to adaptive deterministic cell-probe trees (`ProbeTree`; [Miltersen1999], §1.2,
pp. 1–2) and internal-coin randomized cell-probe trees (`RandProbeTree`; coin-fixing reduction
after [Yao1977]):

1. `CslibFrontier.Computability.CellProbe.OfWordRAM.Layout`: persistent-register accounting
   (`persRegs`, `persCount`, `persistentRegCount`), `zeroOutside` footprint framing, standard
   (`packMem`, `unpackData`) and wide-cell base-`2 ^ w` (`wideWidth`, `wideSubroutineWidth`,
   `DataCellsBounded`, `packMemWide`, `unpackDataWide`) codecs, `readFin`/`writeFin`, and the
   unified `RegLayout` interface (`standardLayout`, `wideLayout`).
2. `CslibFrontier.Computability.CellProbe.OfWordRAM.Deterministic`: intra-operation write buffer
   (`SimOutcome`, `dirtyCount`, `reconstructData`, `flushWriteBuf`, `commitHalted`) and
   deterministic `ProbeTree` simulators (`simProgDet`, `simProgInitDet`, `simProgDetAuto`,
   `simExecWithin`, `simExecWithinWide`).
3. `CslibFrontier.Computability.CellProbe.OfWordRAM.Randomized`: buffered randomized and unbounded
   Las Vegas `RandProbeTree` simulation (`simProgRand`, `ExecProgramDist`,
   `execProgramDist_of_execCodeDist`, `simProgRand_lasVegas_spec`, `simExecRand`,
   `simExecRandWide`, `exists_uniform_cutoff`).

For data-structure `Impl` bridges and contrapositive lower-bound transfer corollaries, see
`CslibFrontier.DataStructure.CellProbe.OfWordRAM`.

## References

* [P. B. Miltersen, *Cell Probe Complexity — a Survey*, §1.2][Miltersen1999]
* [A. C.-C. Yao, *Probabilistic Computations: Toward a Unified Measure of Complexity*][Yao1977]
-/
