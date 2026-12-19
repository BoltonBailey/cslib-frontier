/-
Copyright (c) 2026 Christian Reitwiessner, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Reitwiessner, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSMatrix.RegionC
public import CslibFrontier.Computability.Complexity.Classes.CatalyticSpace.KMPSMatrix.MatPow

/-!
# Macro-step reachability for KMPS `ZMod (2 ^ m)` matrix arithmetic and powering (`modes 25..32`)

Public umbrella module re-exporting the region `C` matrix-file view, parameter inequalities, and
iterative catalytic matrix-powering reachability theorem for `kmpsStepMat` (`modes 25..32`),
consumed directly by `CompressOrCompute.lean`.

## Main definitions

* `Cslib.Complexity.CatalyticStep.SameOutsideRegionC`: catalytic tape agreement everywhere outside
  region `C = [extraBase .. cNeed)` (`KMPSMatrix.RegionC`).

## Main results

* `Cslib.Complexity.CatalyticStep.flatMatAddr_lt_cNeed`: strict region-`C` upper bound for
  `flatMatAddr` with `n = kThr + 1` (`KMPSMatrix.RegionC`).
* `Cslib.Complexity.CatalyticStep.kmpsParams_mat_bounds`: derived parameter inequalities for matrix
  arithmetic and streaming phases (`KMPSMatrix.RegionC`).
* `Cslib.Complexity.CatalyticStep.reaches_matPowPass`: iterative base-37 stack-machine simulation
  of `matPowIterStep` (`mode 32` to `mode 37`/`39`), updating matrix register `0` by `± A ^ lPow`
  while restoring registers `1..2d` and preserving regions `A` and `B` bit-for-bit
  (`KMPSMatrix.MatPow`).

## Implementation notes

The proof is organized into five cohesive submodules under `KMPSMatrix/`:

* `RegionC.lean`: region `C` address bounds, `SameOutsideRegionC`, and `kmpsParams_mat_bounds`.
* `Ripple.lean`: aligned `kmpsStepMat` step dispatchers, register-file update helpers, and
  single-bit ripple-carry / ripple-borrow arithmetic (`modes 25..26`).
* `MatAdd.lean`: on-the-fly matrix entry addition via `reaches_queryEntry` (`modes 27..28`).
* `MatMul.lean`: schoolbook bitwise matrix multiply-accumulate over `ZMod (2 ^ m)` (`modes 29..31`).
* `MatPow.lean`: iterative base-37 `matPowIterStep` dispatcher and `reaches_matPowPass` (`mode 32`).

The internal phase submodules (`Ripple`, `MatAdd`, `MatMul`) are imported privately by `MatPow` and
are intentionally omitted from this umbrella's public re-exports.
-/
