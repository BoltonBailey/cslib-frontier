/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.Bennett73
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.Complexity

/-!
# Reversible multi-tape Turing machines, `RevTISP`, and Bennett (1973)

Umbrella module re-exporting the reversible multi-tape Turing machine development [Bennett1973]
across four focused submodules:

* `CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.Basic`: `NoInputClamp`,
  `moveInputPos_injective_of_noClamp`, `IsReversible`, and the local finite-table criteria
  `IsReversible.of_local` / `IsReversible.of_local_witness`.
* `CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.BoundaryNormalForm`:
  `BdState`, `clampInputMove`, `posBd`, `normalizeBoundaryTM`, `normalizeBoundaryTM_noInputClamp`,
  and `normalizeBoundaryTM_spec`.
* `CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.Bennett73`: `histWidth`,
  `Bennett73State`, `bennett73TM`, `bennett73TM_isReversible`, and `bennett73TM_spec`.
* `CslibFrontier.Computability.Machines.Turing.MultiTape.Reversible.Complexity`:
  `CleanRevComputableInTimeAndSpace`, `CleanRevDecidableInTimeAndSpace`, `CleanRevTISP`,
  `CleanRevDTIME`, `TISP_subset_CleanRevTISP_timeSpace`, `CleanRevDTIME_eq_DTIME`, together with
  the uncleaned (dirty-halting) companions `RevComputableInTimeAndSpace`,
  `RevDecidableInTimeAndSpace`, `RevTISP`, `RevDTIME`, `TISP_subset_RevTISP_timeSpace`, and
  `RevDTIME_eq_DTIME`.

## References

* [C. H. Bennett, *Logical Reversibility of Computation*][Bennett1973]
-/
