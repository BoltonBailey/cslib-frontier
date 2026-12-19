/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild.Ops
public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild.PhysSwap
public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild.Progress
public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild.State
public import CslibFrontier.DataStructure.WordRAM.Resizable.IncrementalRebuild.Tick

/-!
# Deamortized Shared Paged Pair Arena for Incremental Background Rebuild

Umbrella module re-exporting the combinatorial deamortized shared paged pair arena
(`PagePairState`, `PagePairState.stepAppend_spec`, `PagePairState.stepPopBack_spec`) providing
exact payload-slot packing (`totalItems = virtLen false + virtLen true`, zero extra payload slots)
supporting `1 · OPT` dual-epoch incremental background rebuilding on the word-granular resizable
word RAM (`Cslib.WordRAM.AddressSpace`, [KuszmaulLiangZhou2026], Section 5.1; motivated by
[BenderFarachColtonKuszmaulKuszmaul2024], `#3167`, `#5356`):

* `IncrementalRebuild.PhysSwap`: elementary physical slot swaps (`PhysSwap`, `applySwaps`,
  `iterSwaps`) and 2D point-update transposition (`swap_apply_2d`).
* `IncrementalRebuild.State`: `PageJob`, `PagePairState`, virtual-to-physical translation
  (`toPhysWith`, `toPhys`, `virtAt`), bijection invariant (`Valid`), and hysteresis/potential
  invariants (`JobValid`, `DriftInv`, `WellBalanced`, `jobPot`).
* `IncrementalRebuild.Tick`: `swapTailSlots`, `swapPhysPages`, `startSideJob`, `maybeStartJob`,
  phase-commit helpers, and single/iterated background ticks (`tickOne`, `tick`, `tick_driftInv`,
  `iterTicks_driftInv`).
* `IncrementalRebuild.Ops`: encapsulated virtual append/pop operations (`rawAppend`, `stepAppend`,
  `rawPopBack`, `stepPopBack`) and their worst-case swap-count contracts (`≤ 16` swaps per
  `stepAppend`, `≤ 17` swaps per `stepPopBack`).
* `IncrementalRebuild.Progress`: `tickOne_meta_bounds`, identity-prefix preservation on side
  `true` once side `false` drains (`tick_prefix_fixed`, `stepAppend_prefix_fixed`,
  `stepPopBack_prefix_fixed`), and `jobPot` descent (`maybeStartJob_jobPot_le`,
  `tick_job_progress`).

Internal invariant and frame-preservation scaffolding lives in `IncrementalRebuild.Internal`,
which is imported privately by the submodules and never re-exported here.

## References

* [M. A. Bender, M. Farach-Colton, J. Kuszmaul, and W. Kuszmaul, *Modern Hashing Made Simple*
  ][BenderFarachColtonKuszmaulKuszmaul2024]
* [W. Kuszmaul, J. Liang, and R. Zhou, *Succinct Dynamic Rank/Select: Bypassing the Tree-Structure
  Bottleneck*, Section 5.1][KuszmaulLiangZhou2026]
-/
