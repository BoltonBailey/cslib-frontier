/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.CellProbe.InnerGame.PostMemDiffCode
public import CslibFrontier.DataStructure.Dictionary.CellProbe.InnerGame.PoolDist
public import CslibFrontier.DataStructure.Dictionary.CellProbe.InnerGame.Section5

/-!
# Inner Communication Game and Consistency Probability Bound

Barrel re-exporting Section 5's inner communication game and consistency probability bounds from
[LiLiangYuZhou2023], Sections 4.2, 4.3, and 5:

* `InnerGame.PostMemDiffCode`: `Cslib.DataStructure.Dictionary.CellProbe.postMemDiffCode`,
  `Cslib.DataStructure.Dictionary.CellProbe.postMemDiffCode_prefix_imp`,
  `Cslib.DataStructure.Dictionary.CellProbe.length_postMemDiffCode_le`.
* `InnerGame.PoolDist`: `Cslib.DataStructure.Dictionary.CellProbe.IsSeedConsistent`,
  `Cslib.DataStructure.Dictionary.CellProbe.innerPoolDist`,
  `Cslib.DataStructure.Dictionary.CellProbe.mem_support_innerPoolDist_iff`,
  `Cslib.DataStructure.Dictionary.CellProbe.prob_innerPoolDist_eq`,
  `Cslib.DataStructure.Dictionary.CellProbe.toReal_innerPoolDist_apply`,
  `Cslib.DataStructure.Dictionary.CellProbe.prob_and_expect_innerPoolDist_lt_half_le`,
  `Cslib.DataStructure.Dictionary.CellProbe.actSeed8Equiv`,
  `Cslib.DataStructure.Dictionary.CellProbe.PoolCtx`,
  and `Cslib.DataStructure.Dictionary.CellProbe.toReal_innerPoolDist_actSeed8Equiv`.
* `InnerGame.Section5`: `Cslib.DataStructure.Dictionary.CellProbe.section5Dist`,
  `Cslib.DataStructure.Dictionary.CellProbe.section5LtHalfDist`,
  `Cslib.DataStructure.Dictionary.CellProbe.segmentRestDist`,
  `Cslib.DataStructure.Dictionary.CellProbe.segmentRestLtHalfDist`, pointwise densities, and
  `Cslib.DataStructure.Dictionary.CellProbe.prob_isCappedConsistent_section5_le`,
  `Cslib.DataStructure.Dictionary.CellProbe.prob_isCappedConsistent_section5_lt_half_le`,
  `Cslib.DataStructure.Dictionary.CellProbe.prob_isCappedConsistent_segmentRest_le`,
  `Cslib.DataStructure.Dictionary.CellProbe.prob_isCappedConsistent_segmentRest_lt_half_le`,
  `Cslib.DataStructure.Dictionary.CellProbe.expected_card_cappedConsistent_segmentRest_lt_half_le`.

## References

* [T. Li, J. Liang, H. Yu and R. Zhou, *Tight Cell-Probe Lower Bounds for Dynamic Succinct
  Dictionaries*][LiLiangYuZhou2023], Sections 4.2, 4.3, and 5 (`arXiv:2306.02253v3`).
-/
