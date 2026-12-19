/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead.SemanticReadOne
public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead.SavickyZak
public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead.JuknaUpper
public import CslibFrontier.Computability.BranchingProgram.SavickyZakAndJuknaSemanticRead.JuknaBregman

/-!
# Semantic read-`k` branching programs, Savický–Žák's cliff, and Jukna's separation

Umbrella module re-exporting the semantic read-once lower bound, Savický–Žák's semantic read-`1`
vs. read-`2` cliff, and Jukna's semantic-vs.-syntactic read-once separation:

1. `SemanticReadOne`: `BranchingProgram.queryCount`, `BranchingProgram.IsSemanticReadK`,
   `BranchingProgram.IsAcceptSemanticReadK`, `IsSubfuncMixed`, ranked-graph query compilation
   (`BranchingProgram.Graph.queryList`, `BranchingProgram.Graph.exists_bp_queryCount`), and the
   universal `|α| ^ t + 2` semantic read-once size lower bound
   (`card_pow_add_two_le_size_of_isSemanticReadOne`, after Žák 1984; [Wegener][Wegener1987];
   Simon and Szegedy 1992).
2. `SavickyZak`: explicit modular pointer function `savickyZakPointer` and its time-`p` semantic
   read-`2` vs. semantic read-`1` exponential separation
   (`savickyZakPointer_semanticReadOne_separation`, after Savický and Žák 2000;
   [Jukna, Chapter 16][Jukna2012]).
3. `JuknaUpper`: `outDegOneHamMatrix`, row-major grid primitives (`juknaCell`, `hamEntry`,
   `hamRowUnique`, `hamStep`, `functional_path_injective`), and Jukna's polynomial-size
   accepting-semantic-read-once deterministic branching program (`outDegOneHam_upper_bound`).
4. `JuknaBregman` (via `JuknaPermFlip`): exact-half coordinate rectangle covers, permutation
   flip-embedding, smooth Brégman–Minc capacity envelope ([Brégman][Bregman1973];
   [Schrijver][Schrijver1978]), and Jukna's finite (`2 ^ (n / 2)`) and asymptotic
   (`2 ^ ((Real.binEntropy (1 - 1 / √2) / Real.log 2 - ε) * n)`) syntactic read-once `NBP`
   separation (`outDegOneHamMatrix_semantic_vs_syntactic_separation`).

## References

* [L. M. Brégman, *Some properties of nonnegative matrices and their permanents*][Bregman1973]
* [S. Jukna, *Boolean Function Complexity: Advances and Frontiers*][Jukna2012]
* [A. Schrijver, *A short proof of Minc's conjecture*][Schrijver1978]
* [I. Wegener, *The Complexity of Boolean Functions*][Wegener1987]
-/
