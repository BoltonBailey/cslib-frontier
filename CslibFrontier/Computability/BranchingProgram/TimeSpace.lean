/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.TimeSpace.Execution
public import CslibFrontier.Computability.BranchingProgram.TimeSpace.EpochCover
public import CslibFrontier.Computability.BranchingProgram.TimeSpace.ZModLindsey
public import CslibFrontier.Computability.BranchingProgram.TimeSpace.PWay

/-!
# Time–space tradeoffs for general deterministic branching programs

Barrel re-exporting the four submodules under `TimeSpace/`:

* `TimeSpace.Execution`: execution time (`evalTime`, `RunsInTime`), stepping and locality
  (`stepOf`, `oneStep`, `iterStep`, `queriesAt`, `iterStep_eq_of_disjoint_queriesAt`), and
  time-bounded compilation from ranked graphs and `Turing.MultiTapeTM`.
* `TimeSpace.EpochCover`: canonical BSSV epoch rectangles (`epochRect`), general non-oblivious
  balanced-rectangle extraction (`exists_balancedRectangle_of_runsInTime`), oblivious
  input-independent epoch covers (`IsOblivious`, `exists_oblivious_epoch_cover`), and explicit
  Boolean quadratic-form lower bounds (`quadForm_oblivious_timeSpace_lower_bound`,
  `expanderWalkQuadForm_oblivious_timeSpace_lower_bound`, `quadForm_sublinear_time_impossible`).
* `TimeSpace.ZModLindsey`: additive characters (`Cslib.ForMathlib.Matrix.zmodChar`), Lindsey's
  lemma over `ZMod p` (`Cslib.ForMathlib.Matrix.sq_norm_sum_bilinear_zmod_mul_pow_rank_le`), and
  balanced-rectangle and Gauss-sum bounds
  for `quadFormZMod`.
* `TimeSpace.PWay`: general non-oblivious `p`-way time–space bounds for the `k`-indexed
  Reed–Solomon code family (`reedSolomonCode_timeSpace_lower_bound`,
  `reedSolomonCodeFamily_timeSpace_log_lower_bound`) and fixed-problem (`k`-independent) explicit
  Cauchy quadratic forms (`cauchyMatrix`, `cauchyMatrix_blockRank_eq`,
  `cauchyQuadForm_timeSpace_log_lower_bound`).

## References

* [M. Ajtai, *A Non-linear Time Lower Bound for Boolean Branching Programs*][Ajtai1999]
* [L. Babai, N. Nisan, M. Szegedy, *Multiparty Protocols, Pseudorandom Generators for Logspace,
  and Time-Space Trade-offs*][BabaiNisanSzegedy1992]
* [P. Beame, M. E. Saks, X. Sun, E. Vee, *Time-Space Trade-Off Lower Bounds for Randomized
  Computation of Decision Problems*][BeameSaksSunVee2003]
* [A. Borodin, A. A. Razborov, R. Smolensky, *On Lower Bounds for Read-$k$-Times Branching
  Programs*][BorodinRazborovSmolensky1993]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*, Ch. 15][Jukna2012]
-/
