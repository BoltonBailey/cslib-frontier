/-
Copyright (c) 2026 OpenAI, Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI, Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.RecursiveDefinitions
public import Mathlib.Data.Fintype.Prod
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.RecursiveCandidates
import CslibFrontier.Computability.QueryComplexity.SensitivitySeparation.Internal.RecursiveFlips
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Superquadratic sensitivity separation: recursive joint zero

Bounds the joint sensitivity of two indices `q < q'` of the recursive family at an input where both
are `false`. A bit changing both outputs makes some row clause true at the stronger index `q'`,
hence also at the weaker index `q`, so it repairs a failed condition with respect to the candidate
lists of `q`: either of a target candidate (at most `15`) or of a gate candidate (at most `3`),
in which case the flip changes both gate predicates `F (gateIndex q')` and `F (gateIndex q)` on a
single child.

## Main results

* `recursive_joint_zero_at`: at an input where both indices give `false`, the joint sensitivity is
  at most `15 * sideSensitivity F false + 3 * jointSensitivity F true`.
* `recursive_joint_zero`: the same bound for the `false`-side joint sensitivity of the recursive
  family.

## References

* Adapted from OpenAI's formalization [OpenAI2026Sensitivity] at revision
  adc7f1241b42e322a6451854ab7e4b4c146bf78a (file
  lean/OAI/Combinatorics/Sensitivity/RecursiveJointZero.lean), via the complexitylib port
  [Schlesinger2026Sensitivity] at revision add0aca8ee0d71e68969f2cb45cf91554a50f787.
-/

public section

namespace Cslib.QueryComplexity.SensitivitySeparation.Internal

/-- For a good labeling `A`, a nested family `F`, `0 < r` and indices `q < q'` at which
`recursiveFamily T A.label F` is `false` on `x`, the joint sensitivity of the two predicates at `x`
is at most `15 * sideSensitivity F false + 3 * jointSensitivity F true`. -/
theorem recursive_joint_zero_at {k r h : ℕ} {I : Type} [Fintype I]
    (T : Tournament k) (A : GoodLabeling T r)
    (F : Fin (h + 1) → (I → Bool) → Bool) (hF : NestedFamily F) (hr : 0 < r)
    (q q' : Fin h) (hqq : q < q') (x : ((Fin k × Fin r) × I) → Bool)
    (hx : recursiveFamily T A.label F q x = false)
    (hx' : recursiveFamily T A.label F q' x = false) :
    jointSensitivityAt (recursiveFamily T A.label F q) (recursiveFamily T A.label F q') x ≤
      15 * sideSensitivity F false + 3 * jointSensitivity F true := by
  classical
  let V := (gateCandidates T A.label F q x).biUnion fun i =>
    childJointChanges F (gateIndex q') (gateIndex q) x
      (gateWitness T A.label F q x i) (A.label i (gateWitness T A.label F q x i))
  have hsub : (Finset.univ.filter fun p =>
      recursiveFamily T A.label F q (BitString.flipOn {p} x) ≠ recursiveFamily T A.label F q x ∧
      recursiveFamily T A.label F q' (BitString.flipOn {p} x) ≠
        recursiveFamily T A.label F q' x) ⊆ targetCandidateChanges T A.label F hr q x ∪ V := by
    rintro ⟨⟨j, c⟩, a⟩ hp
    obtain ⟨i, hi'⟩ := (recursiveFamily_eq_true_iff T A.label F q' _).mp <|
      Bool.eq_true_of_not_eq_false (by simpa only [hx'] using (Finset.mem_filter.mp hp).2.2)
    have hi := rowClause_nested T A.label F hF hqq.le _ i hi'
    rcases rowClause_repair_mem_targetCandidates_or_gateWitness T A.label F hr q x hx hi with
      hU | ⟨hig, hij, rfl, hj, hgon, hgoff⟩
    · exact Finset.mem_union_left _ hU
    · have hgon' := hF.accepts_of_le (gateIndex_strictAnti hqq).le hgon
      have hgoff' := ((rowClause_eq_true_iff T A.label F q' _ i).mp hi').2 j hij
      rw [recursiveChild_flip_same] at hgoff'
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hig, ?_⟩)
      simp [← hj, hgon, hgoff, hgon', hgoff']
  have hV : V.card ≤ 3 * jointSensitivity F true := by
    calc
      V.card ≤ (gateCandidates T A.label F q x).card * jointSensitivity F true :=
        Finset.card_biUnion_le_card_mul _ _ _ (fun i hi => by
          rw [childJointChanges_card]
          have hg := (gateWitness_spec T A.label F q x i hi).2
          exact jointSensitivityAt_le_jointSensitivity F true _ _ _
            (gateIndex_strictAnti hqq) (hF.accepts_of_le (gateIndex_strictAnti hqq).le hg) hg)
      _ ≤ 3 * jointSensitivity F true :=
        Nat.mul_le_mul_right _ (gateCandidates_card T A.label F hF q x)
  calc
    jointSensitivityAt (recursiveFamily T A.label F q) (recursiveFamily T A.label F q') x ≤
        (targetCandidateChanges T A.label F hr q x ∪ V).card := by
      unfold jointSensitivityAt
      convert Finset.card_le_card hsub
    _ ≤ (targetCandidateChanges T A.label F hr q x).card + V.card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (targetCandidateChanges_card_le T A F hF hr q x) hV

/-- Joint zero-side recurrence: for a good labeling, a nested family `F` and `0 < r`,
`jointSensitivity (recursiveFamily T A.label F) false` is at most
`15 * sideSensitivity F false + 3 * jointSensitivity F true`. -/
theorem recursive_joint_zero {k r h : ℕ} {I : Type} [Fintype I]
    (T : Tournament k) (A : GoodLabeling T r)
    (F : Fin (h + 1) → (I → Bool) → Bool) (hF : NestedFamily F) (hr : 0 < r) :
    jointSensitivity (recursiveFamily T A.label F) false ≤
      15 * sideSensitivity F false + 3 * jointSensitivity F true := by
  apply jointSensitivity_le
  exact fun q q' x hqq hx hx' => recursive_joint_zero_at T A F hF hr q q' hqq x hx hx'

end Cslib.QueryComplexity.SensitivitySeparation.Internal
