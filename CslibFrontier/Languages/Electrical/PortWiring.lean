/-
Copyright (c) 2026 Matthew Doty. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matthew Doty
-/

module
-- upstream: candidate

public import CslibFrontier.Languages.Electrical.PortWiring.OpenSemantics
public import CslibFrontier.Languages.Electrical.PortWiring.GroundReferenced
public import CslibFrontier.Languages.Electrical.PortWiring.TwoPort
public import CslibFrontier.Languages.Electrical.PortWiring.PairedCheck

/-!
# Wiring netlists at ports

Umbrella module re-exporting the port-wiring formalization across its four submodules, for the DC
port behaviour and for the phasor port behaviour at a complex frequency:

## Submodules

* `CslibFrontier.Languages.Electrical.PortWiring.OpenSemantics`: port incidence, renaming, current
  injection (`Port.incidence`, `Port.rename`, `Port.injection`), and equivalence of `withPorts`
  with injected open operating points (`Netlist.dcPortBehavior_iff_isPortOperatingPoint`,
  `Netlist.isPortOperatingPoint_iff_isOpenTrajectoryOn`).
* `CslibFrontier.Languages.Electrical.PortWiring.GroundReferenced`: Brune's paired-currents
  condition (`Text.Decomposition.Paired`) and ground-referenced parts
  (`Text.Decomposition.GroundReferenced`, `Text.Decomposition.paired_of_groundReferenced`,
  `Text.Decomposition.dcPortBehavior_iff_of_groundReferenced`).
* `CslibFrontier.Languages.Electrical.PortWiring.TwoPort`: cascade, series, and parallel wiring of
  two-ports (`Text.Decomposition.dcPortBehavior_eq_cascade`,
  `Text.Decomposition.dcPortBehavior_eq_seriesConn`,
  `Text.Decomposition.dcPortBehavior_eq_parallelConn`,
  `Text.Decomposition.dcPortBehavior_le_seriesConn_of_paired`,
  `Text.Decomposition.dcPortBehavior_le_parallelConn_of_paired`).
* `CslibFrontier.Languages.Electrical.PortWiring.PairedCheck`: rational certificate checker for
  Brune's condition (`Text.Decomposition.residualRow`, `Text.Decomposition.checkPaired`,
  `Text.Decomposition.pairedCert`, `Text.Decomposition.paired_of_checkPaired`).

## Main definitions

* `Cslib.Electrical.Port.incidence`, `Port.rename`, `Port.injection`.
* `Cslib.Electrical.Netlist.IsPortOperatingPoint`.
* `Cslib.Electrical.Text.Decomposition.Paired`,
  `Cslib.Electrical.Text.Decomposition.GroundReferenced`.
* `Text.Decomposition.residualRow`, `Text.Decomposition.checkPaired`,
  `Text.Decomposition.pairedCert`.

## Main results

* `Netlist.dcPortBehavior_iff_isPortOperatingPoint`,
  `Netlist.isPortOperatingPoint_iff_isOpenTrajectoryOn`.
* `Text.Decomposition.dcPortBehavior_iff_of_paired`,
  `Text.Decomposition.dcPortBehavior_iff_of_groundReferenced`,
  `Text.Decomposition.paired_of_groundReferenced`.
* `Text.Decomposition.dcPortBehavior_eq_cascade`,
  `Text.Decomposition.dcPortBehavior_eq_parallelConn`,
  `Text.Decomposition.dcPortBehavior_eq_seriesConn`.
* `Text.Decomposition.dcPortBehavior_le_seriesConn_of_paired`,
  `Text.Decomposition.dcPortBehavior_le_parallelConn_of_paired`.
* `Text.Decomposition.paired_of_checkPaired`.
* The phasor wiring theorems: `Text.Decomposition.phasorPortBehavior_iff_of_paired`,
  `Text.Decomposition.phasorPaired_of_groundReferenced`,
  `Text.Decomposition.phasorPortBehavior_iff_cascade`,
  `Text.Decomposition.phasorPortBehavior_iff_parallelConn`, and the dynamic certificate
  `Text.Decomposition.phasorPaired_of_checkPhasorPaired` (Brune's condition at every frequency).

## References

* [Sommariva2014], §I (p. 249) and §IV (p. 251).
* [HorrocksNightingale1976], p. 84, Fig. 3: test case in `CslibFrontierTests.PortWiring`, and
  its RC form in `CslibFrontier.Languages.Electrical.PortWiring.PairedCheck`.
-/
