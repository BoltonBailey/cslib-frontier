/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module

-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.FourRussians.StateTransitionFixed.Confinement
public import CslibFrontier.DataStructure.WordRAM.FourRussians.StateTransitionFixed.Elimination
public import CslibFrontier.DataStructure.WordRAM.FourRussians.StateTransitionFixed.SubroutineWrap

/-!
# Fixed-Capacity Four-Russians Elimination for `StateTransitionImpl`

Umbrella module re-exporting fixed-capacity Four-Russians table elimination for deterministic
(`WordRAM.StateTransitionImpl`) and randomized (`WordRAM.Randomized.StateTransitionImpl`)
implementations over `MixedOpFamily`:

* `SubroutineWrap`: fixed-capacity subroutine tagging (`capSubroutine`), standard-basis wrappers
  (`wrapSubroutine`, `wrapSubroutineFullWord`), lowering contexts (`exists_mixed_lower_ctx`,
  `exists_fw_lower_ctx`), and allocation-span/prefix setup certificates shared with
  `ObliviousFixed`.
* `Confinement`: mid-operation store-confinement predicates (`DetInitWritesOutside`,
  `DetStepWritesOutside`, `RandInitWritesOutside`, `RandStepWritesOutside`) and `.toRandomized`
  lifting bridges.
* `Elimination`: deterministic and randomized fixed-capacity elimination theorems
  (`elimMixed_stateTransition`, `elimFriendly_space_stateTransition`,
  `elimFriendly_fullWord_stateTransition`, `elimMixed_randStateTransition`,
  `elimFriendly_space_randStateTransition`, `elimFriendly_fullWord_randStateTransition`).
-/
