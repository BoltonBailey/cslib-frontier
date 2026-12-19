/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering.Driver
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering.Instance

/-!
# Catalytic `ZMod (2 ^ m)` matrix powering and threshold extraction

Re-exports the public `ZMod (2 ^ m)` catalytic matrix-powering threshold interface:

* `CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering.Instance`:
  matrix-power bounds (`natMatrix_pow_le`, `natMatrix_pow_lt_two_pow`, `blockMatrix_pow_spec`),
  `MatPowThresholdInstance`, `encMatPowThreshold`, and `MatPowThreshold`.
* `CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering.Driver`:
  `matPowThresholdCatProgram`, `matPowThresholdCatProgram_reaches`, and `MatPowThreshold_mem_CL`.

Supporting implementation modules (imported privately by `Driver`, not re-exported by this barrel):

* `CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering.ArithBlocks`:
  `CatalyticCounterProgram`-polymorphic bit-level matrix-arithmetic blocks and invariants.
* `CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.MatrixPowering.StackDispatch`:
  `CatalyticCounterProgram`-polymorphic base-37 `matPowIterStep` stack dispatcher.

## References

* [H. Buhrman, R. Cleve, M. Koucký, B. Loff, F. Speelman, *Computing with a Full Memory: Catalytic
  Space*, STOC 2014][BuhrmanCleveKouckyLoffSpeelman2014]
-/
