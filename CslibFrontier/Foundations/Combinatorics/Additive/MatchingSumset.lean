/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Foundations.Combinatorics.Additive.MatchingSumset.Cube
public import CslibFrontier.Foundations.Combinatorics.Additive.MatchingSumset.Log
public import CslibFrontier.Foundations.Combinatorics.Additive.MatchingSumset.Stability

/-!
# Missing sums after bounded-degree deletions

Public barrel re-exporting cube-root (`MatchingSumset.Cube`), bounded-exponent logarithmic
(`MatchingSumset.Log`), and below-half stability (`MatchingSumset.Stability`) bounds for
bounded-degree deletions from sumsets in finite abelian groups, built over shared internal
infrastructure in `MatchingSumset.Core`.

## Main results

* `Cslib.matching_sumset_cube`, `Cslib.haar_degree_cube`, `Cslib.haar_represented_degree_cube`:
  cube-root bounds on missing and lost sums after partial-matching and bounded-degree deletions,
  above and at the critical size threshold (`Fintype.card G ≤ #A + #B`).
* `Cslib.haar_degree_bound`, `Cslib.haar_represented_degree_bound`: logarithmic bounds when a
  fixed positive integer `q` annihilates the group, including the ratio-scale sharpening at
  equality.
* `Cslib.haar_stability`: stability below the critical size threshold for bounded exponent.

These are original results. Lev's Theorem 3 [Lev2000] and Grynkiewicz–Wang's
Theorem 3.2 [GrynkiewiczWang2026] give square-root estimates for matchings.
Duan–Ouyang–Wang [DuanOuyangWang2026, Theorem 1.1(i)] give a cube-root bound
in prime order, allowing bounded degrees and equality in the size condition.
`Cslib.matching_sumset_cube`, `Cslib.haar_degree_cube`, and
`Cslib.haar_degree_bound` use strict excess. At equality, taking both sets to
be the same index-two subgroup can leave half the group uncovered.

## References

* [V. F. Lev, *Restricted Set Addition in Groups, II. A Generalization of the Erdős–Heilbronn
  Conjecture*, Electron. J. Combin. 7 (2000), R4][Lev2000]
* [D. J. Grynkiewicz and R. Wang, *Pollard's theorem in general abelian groups*,
  arXiv:2601.17922 (2026)][GrynkiewiczWang2026]
* [B. Duan, M. Ouyang, and Z. Wang, *Restricted Sumsets with Bounded-Degree Relations Near the
  Critical Line*, preprint (2026)][DuanOuyangWang2026]
-/
