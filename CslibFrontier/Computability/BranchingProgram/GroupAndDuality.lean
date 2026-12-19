/-
Copyright (c) 2026 Michael Amir. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Amir
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.BranchingProgram.GroupAndDuality.Basic
public import CslibFrontier.Computability.BranchingProgram.GroupAndDuality.Duality
public import CslibFrontier.Computability.BranchingProgram.GroupAndDuality.CAGroups
public import CslibFrontier.Computability.BranchingProgram.GroupAndDuality.Witnesses

/-!
# Universal interior-exterior duality and TI-centralizer lower bounds for group `ANDₙ`

Umbrella module re-exporting the four submodules under `GroupAndDuality/`:

* `GroupAndDuality.Basic`: core predicates (`readCount`, `TwoBranchStep`, `ofTwoBranchList`,
  `andFn`, `norFn`, `orFn`, `SeparatesSubgroup`, `WeakDecides`, and the `comap (!·)` duality
  caveat `weakDecides_comap_not_andFn_iff_norFn`), Lemma 0 normalization (`IsNormalized`,
  `normalizeList`, `normalize`), and external coordinate restriction (`extendTrue`,
  `restrictEmbed`).
* `GroupAndDuality.Duality`: Lemma 1 (`one_le_readCount_of_separatesSubgroup_andFn`,
  `subgroup_readOne_unique`), Lemma 2 (`DualityDecomposition`, `interior_exterior_duality`),
  Theorem W4a (`two_le_readCount_of_weakDecides_andFn`,
  `four_mul_sub_four_le_length_of_readCount_eq_two`, `card_readCount_eq_two_le_two`,
  `three_mul_le_length_of_weakDecides_andFn`, `eight_le_length_of_weakDecides_and3`,
  `twelve_le_length_of_weakDecides_and4`), and Lemma W4-TI / Theorem W4b (`IsTISubgroup`,
  `IsTICentralizerGroup`, `IsCAGroup`, `IsCAGroup.isTICentralizerGroup`,
  `IsTISubgroup.mem_normalizer_of_conj`, `not_eq_branches_of_separatesSubgroup_and3_profile_122`,
  `not_separatesSubgroup_and3_of_ti_profile_122`, `six_mul_sub_ten_le_length_of_ti_q_eq_two`,
  `four_mul_sub_two_le_length_of_ti_readCount_eq_two`,
  `fourteen_le_length_of_ti_and4_readCount_eq_two`).
* `GroupAndDuality.CAGroups`: concrete CA-group and TI-centralizer proofs for `S₃`, `A₄`, and
  `A₅` (`isCAGroup_perm3`, `isCAGroup_alternating4`, `isCAGroup_alternating5`, and their
  TI-centralizer corollaries).
* `GroupAndDuality.Witnesses`: tight length-12 `AND₄` witnesses in `S₅` and `A₆`
  (`s5And4Witness`, `exact_min_length_and4_s5`, `exact_min_length_and4_a6`), tight length-14
  read-2 `AND₄` witness in `A₅` (`a5`, `c5`, `a5And4Witness`, `exact_min_length_and4_read2_a5`),
  and Proposition W4c (`commFiber`, `commFiber_eq_leftCoset`, `commFiber_mul_disjoint`,
  `len6CommTemplate`, `not_singleOutput_len6_and_or2`, `a5WeakAndOr2Len6`, `s3And3Witness233`,
  `a5And3Witness233`, `not_computes_andFn_of_sign_neg_one`).

*Attribution gate:* secondary summaries of J. Cook and I. Mertz, *Trading Time and Space in
Catalytic Branching Programs*, CCC 2022, LIPIcs 234:8:1-8:21, DOI 10.4230/LIPIcs.CCC.2022.8
(ECCC TR22-026) [CookMertz2022], report `[3n, 4n - 4]` permutation-BP length bounds and a
read-`< 3` `4n - 4` bound for `ANDₙ` (by Cayley's theorem every finite group embeds in `S_{|G|}`).
No priority is claimed for W4a's numeric bounds pending direct primary-PDF inspection of
[CookMertz2022].

## References

* [D. A. Barrington, *Bounded-width polynomial-size branching programs recognize exactly those
  languages in NC¹*][Barrington1989]
* [J. Cook and I. Mertz, *Trading Time and Space in Catalytic Branching Programs*][CookMertz2022]
-/
