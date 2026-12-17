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
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Superquadratic sensitivity separation: recursive zero

Bounds the sensitivity of the recursive family at inputs where it is `false`. A sensitive bit must
repair the unique failed condition of some row clause: of a target candidate (at most `15`), of
the gate sink (at most one), or of a non-sink gate candidate (at most `3`). In the last case the
gate witness is itself a gate candidate, so the flip changes both the gate and the final predicate
on a single child, which is charged to the joint sensitivity.

## Main results

* `recursive_sensitivity_zero_at`: at an input with output `false`, the sensitivity is at most
  `15 * sideSensitivity F false + sideSensitivity F true + 3 * jointSensitivity F true`.
* `recursive_side_zero`: the same bound for the `false`-side sensitivity of the recursive family.

## References

* Adapted from OpenAI's formalization [OpenAI2026Sensitivity] at revision
  adc7f1241b42e322a6451854ab7e4b4c146bf78a (file
  lean/OAI/Combinatorics/Sensitivity/RecursiveZero.lean), via the complexitylib port
  [Schlesinger2026Sensitivity] at revision add0aca8ee0d71e68969f2cb45cf91554a50f787.
-/

public section

namespace Cslib.QueryComplexity.SensitivitySeparation.Internal

/-- For a good labeling `A`, a nested family `F` and `0 < r`, at an input `x` where
`recursiveFamily T A.label F q` is `false`, its sensitivity at `x` is at most
`15 * sideSensitivity F false + sideSensitivity F true + 3 * jointSensitivity F true`. -/
theorem recursive_sensitivity_zero_at {k r h : ℕ} {I : Type} [Fintype I]
    (T : Tournament k) (A : GoodLabeling T r)
    (F : Fin (h + 1) → (I → Bool) → Bool) (hF : NestedFamily F) (hr : 0 < r)
    (q : Fin h) (x : ((Fin k × Fin r) × I) → Bool)
    (hx : recursiveFamily T A.label F q x = false) :
    sensitivityAt (recursiveFamily T A.label F q) x ≤
      15 * sideSensitivity F false + sideSensitivity F true + 3 * jointSensitivity F true := by
  classical
  let SC := gateSinks T A.label F q x
  let NC := gateCandidates T A.label F q x \ SC
  let w := gateWitness T A.label F q x
  let U := targetCandidateChanges T A.label F hr q x
  let V := NC.biUnion fun i =>
    childJointChanges F (gateIndex q) (Fin.last h) x (w i) (A.label i (w i))
  let W := SC.biUnion fun i => childChanges F (gateIndex q) x (w i) (A.label i (w i))
  have hsub : (Finset.univ.filter fun p =>
      recursiveFamily T A.label F q (BitString.flipOn {p} x) ≠
        recursiveFamily T A.label F q x) ⊆
      U ∪ (V ∪ W) := by
    rintro ⟨⟨j, c⟩, a⟩ hp
    obtain ⟨i, hi⟩ := (recursiveFamily_eq_true_iff T A.label F q _).mp <|
      Bool.eq_true_of_not_eq_false (by simpa only [hx] using (Finset.mem_filter.mp hp).2)
    rcases rowClause_repair_mem_targetCandidates_or_gateWitness T A.label F hr q x hx hi with
      hU | ⟨hig, _, rfl, hj, hgon, hgoff⟩
    · exact Finset.mem_union_left _ hU
    · apply Finset.mem_union_right
      by_cases hs : i ∈ SC
      · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hs, ?_⟩)
        simp [w, ← hj, hgon, hgoff]
      · have hton := nonsink_gateWitness_target_true T A.label F hF q x i hig hs (A.label i j)
        rw [← hj] at hton
        have htoff := hF.rejects_of_le (gateIndex_lt_last q).le hgoff
        refine Finset.mem_union_left _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_sdiff.mpr ⟨hig, hs⟩, ?_⟩)
        simp [w, ← hj, hgon, hgoff, hton, htoff]
  have hU : U.card ≤ 15 * sideSensitivity F false :=
    targetCandidateChanges_card_le T A F hF hr q x
  have hV : V.card ≤ 3 * jointSensitivity F true := by
    calc
      V.card ≤ NC.card * jointSensitivity F true :=
        Finset.card_biUnion_le_card_mul NC _ _ (fun i hi => by
          have hg := Finset.mem_sdiff.mp hi
          have hgate := (gateWitness_spec T A.label F q x i hg.1).2
          have htarget := nonsink_gateWitness_target_true T A.label F hF q x i hg.1 hg.2
            (A.label i (w i))
          rw [childJointChanges_card]
          exact jointSensitivityAt_le_jointSensitivity F true _ _ _
            (gateIndex_lt_last q) hgate htarget)
      _ ≤ 3 * jointSensitivity F true := Nat.mul_le_mul_right _
        ((Finset.card_le_card Finset.sdiff_subset).trans (gateCandidates_card T A.label F hF q x))
  have hW : W.card ≤ 1 * sideSensitivity F true :=
    (Finset.card_biUnion_le_card_mul SC _ _ fun i hi => by
      rw [childChanges_card]
      exact sensitivityAt_le_sideSensitivity F true _ _
        (gateWitness_spec T A.label F q x i (mem_gateSinks.mp hi).1).2).trans
      (Nat.mul_le_mul_right _ (gateSinks_card T A.label F q x))
  calc
    sensitivityAt (recursiveFamily T A.label F q) x ≤ (U ∪ (V ∪ W)).card := by
      unfold sensitivityAt
      convert Finset.card_le_card hsub
    _ ≤ U.card + (V.card + W.card) :=
      (Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    _ ≤ _ := by omega

/-- Zero-side recurrence: for a good labeling, a nested family `F` and `0 < r`,
`sideSensitivity (recursiveFamily T A.label F) false` is at most
`15 * sideSensitivity F false + sideSensitivity F true + 3 * jointSensitivity F true`. -/
theorem recursive_side_zero {k r h : ℕ} {I : Type} [Fintype I]
    (T : Tournament k) (A : GoodLabeling T r)
    (F : Fin (h + 1) → (I → Bool) → Bool) (hF : NestedFamily F) (hr : 0 < r) :
    sideSensitivity (recursiveFamily T A.label F) false ≤
      15 * sideSensitivity F false + sideSensitivity F true + 3 * jointSensitivity F true :=
  sideSensitivity_le _ _ _ fun q x hx => recursive_sensitivity_zero_at T A F hF hr q x hx

end Cslib.QueryComplexity.SensitivitySeparation.Internal
