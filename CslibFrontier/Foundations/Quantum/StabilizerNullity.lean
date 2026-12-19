/-
Copyright (c) 2026 Johannes Bausch. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Bausch
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Foundations.Quantum.StabilizerNullity.PauliAlgebra
public import CslibFrontier.Foundations.Quantum.StabilizerNullity.Circuit
public import CslibFrontier.Foundations.Quantum.StabilizerNullity.EnergyBounds
public import CslibFrontier.Foundations.Quantum.StabilizerNullity.Renyi2

/-!
# Stabilizer Nullity, Adaptive Clifford + `T` Lower Bounds, and Non-Robustness of `M₂`

Umbrella module re-exporting the symplectic Pauli algebra and stabilizer nullity
(`StabilizerNullity.PauliAlgebra`, [BeverlandCampbellHowardKliuchnikov2020]), adaptive
Clifford + `T` circuits and nullity subadditivity (`StabilizerNullity.Circuit`), stabilizer-nullity
and adaptive `T`-gate energy lower bounds on hyperbolic check Hamiltonians including Kitaev's
`T`-twisted 2D toric code and `magicLocalHamiltonian` (`StabilizerNullity.EnergyBounds`), and
energy non-robustness of the stabilizer 2-Rényi entropy `M₂` (`StabilizerNullity.Renyi2`,
[LeoneOlivieroHamma2022]).

## References

* [M. Beverland, E. Campbell, M. Howard, and V. Kliuchnikov, *Lower bounds on the non-Clifford
  resources for quantum computations*][BeverlandCampbellHowardKliuchnikov2020]
* [L. Leone, S. F. E. Oliviero, and A. Hamma, *Stabilizer Rényi entropy*][LeoneOlivieroHamma2022]
-/
