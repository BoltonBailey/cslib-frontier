/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.GameTheory.Bimatrix.ApproxNashSupportSearch.ZeroSumMixing
public import CslibFrontier.GameTheory.Bimatrix.ApproxNashSupportSearch.RationalSolver
public import CslibFrontier.GameTheory.Bimatrix.ApproxNashSupportSearch.Tightness
public import CslibFrontier.GameTheory.Bimatrix.ApproxNashSupportSearch.PolyTime

/-!
# Approximate bimatrix Nash equilibria beyond `1 / 2` via zero-sum difference mixing

Barrel module re-exporting regret certificates, two-sided zero-sum `(A - B)` difference mixing,
executable rational solvers, polynomial-time `MultiTapeTM` algorithms, and matching `2 × 2` and
`3 × 3` tightness witnesses for finite `[0, 1]`-normalized bimatrix games:

1. `ZeroSumMixing`: milestone constants (`dmpGoldenBound`, `bbmApproxBound`, `bbmRatApproxBound`,
   `approxNash_milestone_chain`), pure-deviation regret certificates (`rowRegret`, `colRegret`,
   `maxRegret`, `isApproxNash_iff_maxRegret_le`), auxiliary zero-sum difference regret transfer
   (`zeroSumDiff`, `zeroSumDiff_regret_transfer`), parametric two-sided mixing (`mixPure`,
   `bbmAdaptiveDelta`, `isApproxNash_mixPure_of_zeroSumDiff`), and `(3 - √5) / 2`,
   `1 / 2 - 1 / (3 * √6)` (`< 3 / 8`), and rational `73 / 200` upper bounds.
2. `RationalSolver`: executable rational `(73 / 200)` (`< 3 / 8`) solver composing
   `Cslib.Algorithms.Lean.Simplex.solveGame` with two-branch rational BBM refinement
   (`bbmRefineRat`, `isApproxNash_bbmRefineRat`, `solveRationalApproxNash`,
   `isApproxNash_solveRationalApproxNash`).
3. `Tightness`: sharp `2 × 2` Matching Pennies (`matchingPenniesBimatrix`,
   `not_isApproxNash_lt_half_dmpProfile_matchingPennies`,
   `not_isApproxNash_lt_third_of_pure_matchingPennies`) and `3 × 3` zero-sum tightness witnesses
   (`dmpGoldenTightGame`, `not_isApproxNash_lt_dmpGoldenBound_pureSwitch`, `bbmTightGame`,
   `not_isApproxNash_lt_bbmApproxBound_bbmTightGame`, `isApproxNash_bbmApproxBound_bbmTightGame`).
4. `PolyTime`: canonical `MultiTapeTM` polynomial-time algorithms (`BimatrixZeroSumInput`,
   `encBimatrixZeroSumInput`, `dmpHalfCode`, `dmpHalfCode_polytime`, `dmpHalfCode_isApproxNash`,
   `bbmRefineFromZeroSum`, `bbmRefineFromZeroSum_polytime`, `bbmRefineFromZeroSum_isApproxNash`).

## References

* [H. Bosse, J. Byrka, and E. Markakis, *New algorithms for approximate Nash equilibria in bimatrix
  games*][BosseByrkaMarkakis2010]
* [C. Daskalakis, A. Mehta, and C. H. Papadimitriou, *A Note on Approximate Nash
  Equilibria*][DaskalakisMehtaPapadimitriou2006]
* [C. Daskalakis, A. Mehta, and C. H. Papadimitriou, *Progress in Approximate Nash
  Equilibria*][DaskalakisMehtaPapadimitriou2007]
* [J. Matoušek and B. Gärtner, *Understanding and Using Linear Programming*][MatousekGartner2007]
* [C. H. Papadimitriou, *The Complexity of Finding Nash Equilibria*][Papadimitriou2007]
* [É. Tardos and V. V. Vazirani, *Basic Solution Concepts and Computational
  Issues*][TardosVazirani2007]
-/
