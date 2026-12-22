/-
Copyright (c) 2026 Vincent Liew. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vincent Liew
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Circuit.Arithmetic.ParseTable.NativeTypedHistoryClaims
public import CslibFrontier.Computability.Circuit.Frontier.TensorNetwork.LocalRecipe
import CslibFrontier.Foundations.Data.BitString.Prefix
import Mathlib.Data.Fin.Tuple.Take
import CslibFrontier.Foundations.Data.List.Lookup

/-!
# The verdict of a local recipe counts the claim fibers

The private check of a local job guesses a word of a fixed public length `cap`. The
verdict `recipeVerdict` accepts a guess when its bits beyond the hidden width are zero, the
recipe admits the hidden word, the label histogram equals the claimed exponent words, and
the old factors accept.

## Main results

* `Recipe.card_recipeVerdict`: for a recipe representing a prepared contraction, the
  accepted guesses are counted by the claim fiber of `claimTest`.
* `Recipe.tensor_eq_recipeCounts`: the terminal tensor is the claim-weighted sum of these
  counts.
-/

public section

namespace Cslib.Circuits.Arithmetic.ParseTable.CompressorClaimRow

open CompressorClaims

/-- The exponent words of this job in the original scalar order. -/
@[expose] def words {k bits : ℕ} (c : Claim k bits) : List ℕ :=
  List.ofFn fun i => (c i).val

@[simp] theorem words_length {k bits : ℕ} (c : Claim k bits) : (words c).length = k :=
  List.length_ofFn

@[simp] theorem words_get {k bits : ℕ} (c : Claim k bits) (i : ℕ) (h : i < (words c).length) :
    (words c)[i] = (c ⟨i, (words_length c) ▸ h⟩).val :=
  List.getElem_ofFn ..

end Cslib.Circuits.Arithmetic.ParseTable.CompressorClaimRow

namespace Cslib.Circuits.Frontier.ShrinkPacking.Recipe

open Cslib.Circuits.Arithmetic.ParseTable CompressorClaims

/-- Accept a padded guess `word` for the claim words `claim` and the received bits `rec`:
the hidden width fits, the bits beyond it are zero, the recipe admits the hidden word, each
claimed exponent is the number of its labels, and the old factors accept. -/
@[expose] def recipeVerdict (R : LocalRecipe) (old : Env → Bool) (cap : ℕ) (claim : List ℕ)
    (rec word : List Bool) : Bool :=
  decide (R.hidden ≤ cap) && (word.drop R.hidden).all (· == false) &&
    (R.admit (word.take R.hidden, rec) &&
      (List.range claim.length).all (fun j =>
        (R.labels (word.take R.hidden, rec)).count j == claim.getD j 0) &&
      old (word.take R.hidden, rec))

/-- The bits beyond `n` of a word are all zero exactly when its listed tail is. -/
private theorem all_drop_ofFn_iff {cap : ℕ} (n : ℕ) (w : BitString cap) :
    ((List.ofFn w).drop n).all (· == false) = true ↔
      ∀ i : Fin cap, n ≤ i.val → w i = false := by
  simp only [List.all_eq_true, List.mem_drop_iff_getElem, beq_iff_eq]
  constructor
  · intro h i hi
    refine h _ ⟨i.val - n, by rw [List.length_ofFn]; omega, ?_⟩
    rw [List.getElem_ofFn]
    exact congrArg w (Fin.ext (Nat.add_sub_of_le hi))
  · rintro h _ ⟨j, hj, rfl⟩
    rw [List.getElem_ofFn]
    exact h _ (Nat.le_add_right ..)

variable {V E W F K : Type} [Finite V] [CommSemiring K]
    {src dst : E → V} {src' dst' : F → W}
    {N : WidthNetwork src dst K} {M : WidthNetwork src' dst' K}
    {place : V → W} {A : W → Type}
    {eval : PreparedContraction N M place A} {v : W}
    {k digits : ℕ} {scalar : Fin k → K} {bank : eval.ScalarBank v scalar}
    {R : LocalRecipe} {recOf : ((e : F) → BitString (M.width e)) → List Bool}
    {lowerRec : {u : V // place u = v} → ((e : E) → BitString (N.width e)) → List Bool}
    {order : A v ≃ Fin R.fields.length} {owners : {u : V // place u = v} ≃ Fin R.oldOut.length}

/-- The guesses of length `cap` accepted by the verdict are counted by the claim fiber of
the prepared contraction: zero padding identifies them with the hidden choices whose claim
test returns `c`. -/
theorem card_recipeVerdict (rep : Represents R eval v bank recOf lowerRec order owners)
    (bits : (e : F) → BitString (M.width e)) (oldOk : eval.Hidden v → Prop)
    (old : Env → Bool)
    (oldSpec : ∀ z, old (List.ofFn (rep.word z), recOf bits) = true ↔ oldOk z)
    {cap : ℕ} (fits : R.hidden ≤ cap)
    (width : ∀ z j, eval.claim v bank z bits j < 2 ^ digits) (c : Claim k digits) :
    Nat.card {w : BitString cap //
        recipeVerdict R old cap (CompressorClaimRow.words c) (recOf bits) (List.ofFn w) = true} =
      Nat.card {z : eval.Hidden v // eval.claimTest v bank bits oldOk width z = some c} := by
  have tail {w : BitString cap}
      (h : recipeVerdict R old cap (CompressorClaimRow.words c) (recOf bits) (List.ofFn w) =
        true) : ∀ i : Fin cap, R.hidden ≤ i.val → w i = false := by
    simp only [recipeVerdict, Bool.and_eq_true] at h
    exact (all_drop_ofFn_iff R.hidden w).mp h.1.2
  refine Nat.card_congr (((Equiv.subtypeSubtypeEquivSubtype tail).symm).trans
    (Equiv.subtypeEquiv ((BitString.zeroExtendEquiv fits).symm.trans rep.word.symm)
      fun p => ?_))
  rw [eval.claimTest_eq_some_iff v bank bits oldOk width]
  have front :
      List.ofFn (rep.word (((BitString.zeroExtendEquiv fits).symm.trans rep.word.symm) p)) =
        (List.ofFn p.val).take R.hidden := by
    simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
    exact Fin.ofFn_take_eq_take_ofFn fits p.val
  rw [recipeVerdict, ← front, decide_eq_true fits,
    (all_drop_ofFn_iff R.hidden p.val).mpr p.property,
    Bool.true_and, Bool.true_and, Bool.and_eq_true,
    rep.checks_iff _ bits _ (CompressorClaimRow.words_length c), oldSpec, and_comm]
  simp only [CompressorClaimRow.words, List.getD_ofFn]

/-- The terminal tensor is the claim-weighted sum of the numbers of guesses accepted by the
verdict of a representing recipe. The old factors are Boolean as in
`PreparedContraction.tensor_eq_claim_fibers`. -/
theorem tensor_eq_recipeCounts (rep : Represents R eval v bank recOf lowerRec order owners)
    (bits : (e : F) → BitString (M.width e)) (oldOk : eval.Hidden v → Prop)
    (old : Env → Bool)
    (oldSpec : ∀ z, old (List.ofFn (rep.word z), recOf bits) = true ↔ oldOk z)
    {cap : ℕ} (fits : R.hidden ≤ cap)
    (width : ∀ z j, eval.claim v bank z bits j < 2 ^ digits)
    (oldValue : ∀ z,
      letI := Fintype.ofFinite {u : V // place u = v}
      (∏ u : {u : V // place u = v}, N.tensor u.val (eval.oldAssignment v z bits u)) =
        @ite K (oldOk z) (Classical.propDecidable _) 1 0) :
    M.tensor v bits = ∑ c : Claim k digits,
      (Nat.card {w : BitString cap //
          recipeVerdict R old cap (CompressorClaimRow.words c) (recOf bits) (List.ofFn w) =
            true} : K) *
        ∏ j, scalar j ^ (c j).val := by
  rw [eval.tensor_eq_claim_fibers v bank bits oldOk width oldValue]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [card_recipeVerdict rep bits oldOk old oldSpec fits width c]

end Cslib.Circuits.Frontier.ShrinkPacking.Recipe
