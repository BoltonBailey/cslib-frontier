/-
Copyright (c) 2026 Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Erik Demaine
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Complexity.Classes.PP.Oracle
public import CslibFrontier.Computability.Complexity.Classes.Space
import CslibFrontier.Computability.Complexity.Classes.Oracle.PSPACECounting

/-!
# Majority with a polynomial-space oracle

Majority polynomial time relative to a `PSPACE` oracle is contained in `PSPACE`
(`Cslib.Complexity.PPWithOracle_subset_PSPACE`), obtained by specializing
`Cslib.Complexity.PPWithOracle_subset_PSPACEWithOracle` to the empty base oracle via
`Cslib.Complexity.PSPACE_subset_PSPACEWithOracle` and `Cslib.Complexity.PSPACEWithOracle_empty`.

## Main results

* `Cslib.Complexity.PPWithOracle_subset_PSPACE`: majority relative to a polynomial-space oracle.
-/

public section
namespace Cslib.Complexity

open Turing.MultiTapeTM

variable {α : Type} {enc : α ↪ List Bool}

/-- Majority with a polynomial-space oracle is in polynomial space, obtained as the
empty-base-oracle specialization of `Cslib.Complexity.PPWithOracle_subset_PSPACEWithOracle`. -/
theorem PPWithOracle_subset_PSPACE {A : Set (List Bool)} (hA : A ∈ PSPACE encBits) :
    PPWithOracle A enc ⊆ PSPACE enc := by
  rw [← PSPACEWithOracle_empty enc]
  exact PPWithOracle_subset_PSPACEWithOracle (PSPACE_subset_PSPACEWithOracle ∅ encBits hA) enc

end Cslib.Complexity
