/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtables.Env
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtables.MatchRound
public import CslibFrontier.DataStructure.Dictionary.WordRAM.SubconstantRedundancy.MinimapInit.BaseSubtables.CommitRound

/-!
# Shared `Minimap` Per-Subset Dynamic-Matching Rounds on the Word RAM

Umbrella module re-exporting Stage 4b (`BaseSubtables` single-round matching and commit loops)
over `MinimapBaseSubEnv` toward `#5349` ([LiLiangYuZhou2024, Section 3.4 and Lemma 3.7],
[arXiv:2310.20536v1](https://arxiv.org/abs/2310.20536v1)):

* `MinimapInit.BaseSubtables.Env`: `21`-word `MinimapBaseSubEnv` descriptor, validity bundle
  `MinimapBaseSubEnv.Valid`, bit-offset bounds, framed bitstream wrappers (`readBitsAt_base_ft`,
  `writeBitsAt_base_ft`), `scanCircle_at_round`, and disjoint-write preservation
  (`preserve_elem_of_disj`, `MinimapBaseSubEnv.preserve_scheme_of_disj`).
* `MinimapInit.BaseSubtables.MatchRound`: single-round ball-matching step and loop
  (`matchRoundStepProg`, `MatchRoundStepPre`, `matchRoundLoopProg`), uniform `Realizes .exact`
  (`realizes_matchRoundLoop`), and `Memory.FramedTriple` (`matchRoundLoopProg_ft`).
* `MinimapInit.BaseSubtables.CommitRound`: active-bitmask commit step and loop
  (`commitRoundStepProg`, `CommitRoundStepPre`, `commitRoundLoopProg`), uniform `Realizes .exact`
  (`realizes_commitRoundLoop`), and `Memory.FramedTriple` (`commitRoundLoopProg_ft`).

The multi-round loop (`runRoundLoopProg`) and outer `subTab` initialization loop
(`initBaseSubtablesGenProg`) are realized in `MinimapInit.BaseSubtablesBuild`.

## References

* [T. Li, J. Liang, H. Yu, and R. Zhou,
  *Dynamic Dictionary with Subconstant Wasted Bits per Key*][LiLiangYuZhou2024]
-/
