/-
Copyright (c) 2026 Renfei Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Renfei Zhou
-/

module  -- shake: keep-all
-- upstream: candidate

public import CslibFrontier.DataStructure.Dictionary.DoubleHashing.Basic
public import CslibFrontier.DataStructure.Dictionary.DoubleHashing.BFSWitness
public import CslibFrontier.DataStructure.Dictionary.DoubleHashing.KWiseBound
public import CslibFrontier.DataStructure.Dictionary.DoubleHashing.DoubleTabulation

/-!
# Odd-Stride Double Hashing under Limited Independence and Double Tabulation

Umbrella module re-exporting $O(1)$ expected probe-count bounds for power-of-two odd-stride double
hashing `oddStridePerm h₁ h₂ u i = (h₁(u) + i * (2 * h₂(u) + 1)) mod 2 ^ M` ([CLRS2009],
Section 11.4, pp. 272–274) under $(2 L + 1)$-wise independence (`≤ 2`, [SchmidtSiegel1990],
Theorem 1 and Appendix A, Lemma A) and Thorup's Double Tabulation (`≤ 3` above
`doubleTabThreshold c_exp` and `≤ max (doubleTabThreshold c_exp) 3` unconditionally, [Thorup2013],
Theorem 1(a) and Lemma 2):

* `DoubleHashing.Basic`: `OrderedTableRep`, `oddStrideSeq`, `oddStridePermOfPair`, `oddStridePerm`,
  and `maxProbeCutoff`.
* `DoubleHashing.BFSWitness`: deterministic dependency DAGs, minimal overflow dichotomy, and BFS
  spanning-tree witness decomposition (`bfsQueue`, `bfsStep`, `bfsWitnessFor`, `HasBFSWitness`,
  `probeCount_le_sum_hasBFSWitness`).
* `DoubleHashing.KWiseBound`: odd-stride step-fiber bound, `Sym`-indexed witness union bound, and
  `(2 * L + 1)`-wise independent expected-probe bound
  (`expect_probeCount_oddStride_of_kWiseIndependent`).
* `DoubleHashing.DoubleTabulation`: high-probability conditioning bridge (`twoStageOddStridePerm`)
  and Double Tabulation instantiations (`DoubleTabOddStrideSeed`, `DoubleHashSeed`,
  `expect_probeCount_oddStride_doubleTab_le`, `expect_probeCount_oddStride_unconditional_le`).

## References

* [T. H. Cormen, C. E. Leiserson, R. L. Rivest, and C. Stein,
  *Introduction to Algorithms*, third edition (MIT Press, 2009), Section 11.4,
  pp. 269–277][CLRS2009]
* [J. P. Schmidt and A. Siegel, *The Analysis of Closed Hashing under Limited
  Randomness*][SchmidtSiegel1990]
* [M. Thorup, *Simple Tabulation, Fast Expanders, Double Tabulation, and High
  Independence*][Thorup2013]
-/
