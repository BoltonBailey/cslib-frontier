/-
Copyright (c) 2026 lean-canny contributors, Erik Demaine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: lean-canny contributors, Erik Demaine
-/
module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Complexity.Classes.ExistsReal
public import CslibFrontier.Computability.Complexity.Classes.CountingHierarchy
import CslibFrontier.Computability.Complexity.RealAlgebraic.ControlledTwoBlockDecision
import CslibFrontier.Computability.Complexity.RealAlgebraic.TwoBlockEquation
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Logics.RealArithmetic.FormulaEquation

/-!
# Encoded existential–universal real truth in C₆₀P

For a fixed existential assignment, the decoded matrix is true for every
universal assignment exactly when its counterexample polynomial has no zero in
the remaining coordinates. A malformed outer frame is interpreted as a false
sentence with no existential coordinates. The native modular evaluator and the
controlled two-block zero-avoidance theorem give the fixed counting level.

This adapts `LeanCanny.CountingHierarchy.ExistsForall.mem_CountingLevel` and
`LeanCanny.CountingHierarchy.ExistsForall.realClass_subset_CountingLevel` from
`LeanCanny/CountingHierarchy/ExistsForallUpperBound` at
`970f28a5ecefc1327402ade16c068aa4b1b2c183` to Frontier's flat formula words.
-/

public section

namespace Cslib.Complexity

open RealAlgebraic Logic.RealArithmetic MvPolynomial
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

private def falseSentence : ℕ × List Bool := (0, encFormula 0 .false)

private def decodedSentence (word : List Bool) : ℕ × List Bool :=
  (existsForallWordDecoder.decode word).getD falseSentence

private theorem decodedSentence_polyTime :
    ComputableInPolyTime decodedSentence encBits (encPair encUnary encBits) :=
  optionGetDWithInput existsForallWordDecoder.computable (.const falseSentence)

private theorem falseSentence_rejected :
    ¬ (existsForallWordMatrix 0 falseSentence.2).existsForallSolutionSet.Nonempty := by
  have h : encPair encUnary encBits falseSentence ∉ ExistsForallTheory := by
    rw [show encPair encUnary encBits falseSentence =
      encPair encUnary encBits (0, encFormula 0 .false) from rfl,
      encFormula_mem_ExistsForallTheory (r := 0) (s := 0)]
    simp [Formula.existsForallSolutionSet, Formula.solutionSet]
  rwa [mem_ExistsForallTheory_iff_decode, existsForallWordDecoder.decode_enc] at h

private theorem mem_ExistsForallTheory_iff_decoded_nonempty (word : List Bool) :
    word ∈ ExistsForallTheory ↔
      (existsForallWordMatrix (decodedSentence word).1
        (decodedSentence word).2).existsForallSolutionSet.Nonempty := by
  rw [mem_ExistsForallTheory_iff_decode]
  unfold decodedSentence
  cases existsForallWordDecoder.decode word with
  | none => exact ⟨False.elim, falseSentence_rejected⟩
  | some q => rfl

/-- Encoded existential–universal real truth is in the sixtieth counting level
on all bit words. -/
theorem existsForallTheory_mem_CountingLevel : ExistsForallTheory ∈ CountingLevel 60 encBits := by
  have hr := (fst encUnary encBits).comp decodedSentence_polyTime
  have hw := (snd encUnary encBits).comp decodedSentence_polyTime
  have h := (twoBlockMatrixControlled.preprocess decodedSentence decodedSentence_polyTime)
    |>.twoBlock_mem Decoder.bits (formulaEquationArity_polyTime.comp hw) hr
  convert h using 1
  ext word
  rw [mem_ExistsForallTheory_iff_decoded_nonempty]
  exact exists_congr mem_existsForallWordMatrix_iff_forall_ne_zero

/-- Every language polynomial-time many-one reducible to encoded two-block real
truth lies in C₆₀P. -/
theorem existsForallReal_subset_CountingLevel {α : Type} (enc : α ↪ List Bool) :
    ExistsForallReal enc ⊆ CountingLevel 60 enc :=
  fun _ h => h.mem_CountingLevel existsForallTheory_mem_CountingLevel

end Cslib.Complexity
