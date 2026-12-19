/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat.Registers
public import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat.Primitives
public import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat.Round1
public import CslibFrontier.Computability.Circuit.Quantum.PoorMansCat.Round2

/-!
# Shallow quantum `p`-cat states, poor man's cat preparation, and coherent phase-QFT readout

This umbrella module re-exports the shallow quantum `p`-cat engine over `Fin p` (for every modulus
`p ≥ 2`, encoded in `b = Nat.clog 2 p` qubits per register) supporting both `QNC⁰/qpoly` (with a
`p`-GHZ advice state) and 2-round advice-free `QNC⁰` protocols (preparing a shifted `p`-cat state in
Round 1 and applying an input-independent coherent phase + QFT readout in Round 2).

## Module architecture

* `CslibFrontier.Computability.Circuit.Quantum.PoorMansCat.Registers`: little-endian binary
  register codecs (`Cslib.Quantum.bitsToNat`, `Cslib.Quantum.natToBits`, `Cslib.Quantum.regEmb`,
  `Cslib.Quantum.decodeRegs`, `Cslib.Quantum.encodeRegs`), monochromatic pigeonhole extraction
  (`Cslib.Quantum.exists_monochromatic_subset`), and subset-supported bit-string helpers.
* `CslibFrontier.Computability.Circuit.Quantum.PoorMansCat.Primitives`: primitive `p`-th roots of
  unity (`Cslib.Quantum.pRoot`, `Cslib.Quantum.sum_pRoot_mul`), embedded `p`-point QFT gate
  (`Cslib.Quantum.pQftGate`), and shifted `p`-cat / `p`-GHZ states (`Cslib.Quantum.shiftedCatState`,
  `Cslib.Quantum.pGHzState`) with unit norm and cyclic shift invariance.
* `CslibFrontier.Computability.Circuit.Quantum.PoorMansCat.Round1`: reversible modular gates
  (`Cslib.Quantum.pSubGate`, `Cslib.Quantum.pAddGate`), Round-1 depth-3 1D poor man's `p`-cat
  circuit (`Cslib.Quantum.poorMansCatLayeredCircuit`, `Cslib.Quantum.poorMansCatCircuit`), and
  exact post-measurement shifted `p`-cat state and bond probability theorems.
* `CslibFrontier.Computability.Circuit.Quantum.PoorMansCat.Round2`: controlled diagonal phase gate
  (`Cslib.Quantum.pCtrlPhaseGate`), Round-2 depth-2 coherent phase + QFT readout circuit
  (`Cslib.Quantum.catPhaseQftLayeredCircuit`, `Cslib.Quantum.catPhaseQftCircuit`), exact master
  measurement formula (`Cslib.Quantum.catPhaseQft_measure_sum_mod_eq`), and `p = 2` parity readout
  (`Cslib.Quantum.catPhaseQft_two_measure_parity`).
-/
