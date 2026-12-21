/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Crypto.Computational.GeneratorPadding
public import CslibFrontier.Crypto.Computational.Pseudoentropy.RepeatedExtraction
public import CslibFrontier.Crypto.Computational.Pseudoentropy.ThreeSource
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Probabilistic.UniformNat
import CslibFrontier.Foundations.Data.Nat.Div
import CslibFrontier.Tactic.PolyTime.Init

/-!
# Entropy grid, expanding candidates, and common-seed-length padding

A dyadic grid guesses the observation entropy and the conditional label entropy so that every
entry assigns enough total digest bits to expand, and rounding the true entropies down yields a
valid entry whenever the prediction gap covers four grid steps. Each grid entry defines a
deterministic polynomial-time expander (`generate`), and padding normalizes all entries to a
common seed length with one-bit stretch (`paddedGenerate`) while preserving the secure choice
against tests that read the advice and the index.

## Main definitions

* `Cslib.Crypto.Pseudoentropy.EntropyGrid.size`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.observationBits`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.labelBits`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.remainingBits`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.Valid`: executable grid, digest lengths, and budgets.
* `Cslib.Crypto.Pseudoentropy.EntropyGrid.seedLength`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.outputLength`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.generate`: lengths and evaluation of one entropy guess.
* `Cslib.Crypto.Pseudoentropy.EntropyGrid.PaddingBounds`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.paddedGenerate`: common-seed-length padding contract and
  padded candidate generator.

## Main results

* `Cslib.Crypto.Pseudoentropy.EntropyGrid.expands`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.exists_valid`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.isPolyTime_scale`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.isPolyTime_observationBits`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.isPolyTime_labelBits`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.isPolyTime_remainingBits`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.isPolyTime_numerator`: grid expansion, existence of a
  valid guess, and polynomial-time length certificates.
* `Cslib.Crypto.Pseudoentropy.EntropyGrid.isPolyTime_outputLength`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.isPolyTime_generate`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.isPolyTime_generate_of_realization`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.seedLength_lt_outputLength`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.length_generate`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.exists_valid_choice_withAdvice`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.exists_secure_choice_withAdvice`: raw candidate
  efficiency, expansion, and secure-choice existence.
* `Cslib.Crypto.Pseudoentropy.EntropyGrid.exists_common_seedLength`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.isPolyTime_paddedGenerate`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.length_paddedGenerate`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.exists_secure_padded_choice_withAdvice`: common seed
  length padding and security preservation.

## References

* Thomas Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*, TCC 2006, Section 5, final proof of Theorem 1. [Holenstein2006].
  The constants accommodate our repetition schedule and binary-matrix extractors.

Adapted from the cslib `crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`, using typed
polynomial-time certificates.
-/

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.EntropyGrid

open Probability Turing.MultiTapeTM

/-- Enumerate an observation guess up to the seed entropy and a label guess below one. -/
def size (sourceBits bound : ℕ) : ℕ :=
  (dyadicSize bound * sourceBits + 1) * dyadicSize bound

/-- The grid is nonempty, including when the source has no seed bits. -/
@[simp] theorem size_pos (sourceBits bound : ℕ) : 0 < size sourceBits bound :=
  Nat.mul_pos (by lia) (dyadicSize_pos bound)

/-- One unit is the two-slack reserve in the extraction schedule. -/
def scale (n sourceBits bound : ℕ) : ℕ :=
  2 * ExtractionSchedule.slack n sourceBits (dyadicSize bound - 1)

/-- Digest length for the observation source, with a zero floor. -/
def observationBits (n sourceBits bound index : ℕ) : ℕ :=
  scale n sourceBits bound * (2 * (index / dyadicSize bound) - 1)

/-- Digest length for the hidden labels, using part of the pseudoentropy surplus. -/
def labelBits (n sourceBits bound index : ℕ) : ℕ :=
  scale n sourceBits bound * (2 * (index % dyadicSize bound) + 7)

/-- Digest length for the saved seed after revealing both components. -/
def remainingBits (n sourceBits bound index : ℕ) : ℕ :=
  scale n sourceBits bound *
    (2 * (dyadicSize bound * sourceBits -
      (index / dyadicSize bound + index % dyadicSize bound + 2)) - 1)

/-- The soft-mask density numerator, four grid steps above the label guess. -/
def numerator (bound index : ℕ) : ℕ := index % dyadicSize bound + 4

/-- The grid has polynomially many entries. -/
theorem isPolyTime_size {α : Type} {input : α ↪ List Bool} {sourceBits bound : α → ℕ}
    (hsource : ComputableInPolyTime sourceBits input encUnary)
    (hbound : ComputableInPolyTime bound input encUnary) :
    ComputableInPolyTime (fun a => size (sourceBits a) (bound a)) input encUnary :=
  (((hbound.trans .unary_dyadicSize).unary_mul' hsource).unary_add' (.const 1)).unary_mul'
    (hbound.trans .unary_dyadicSize)

/-- The common slack unit is uniformly efficient. -/
theorem isPolyTime_scale {α : Type} {input : α ↪ List Bool} {n sourceBits bound : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hsource : ComputableInPolyTime sourceBits input encUnary)
    (hbound : ComputableInPolyTime bound input encUnary) :
    ComputableInPolyTime (fun a => scale (n a) (sourceBits a) (bound a)) input encUnary :=
  ComputableInPolyTime.unary_mul' (.const 2)
    (ExtractionSchedule.isPolyTime_slack hn hsource
      ((hbound.trans .unary_dyadicSize).unary_sub' (.const 1)))

attribute [program_certificate] isPolyTime_size isPolyTime_scale

/-- The observation digest length is uniformly efficient in the candidate index. -/
theorem isPolyTime_observationBits {α : Type} {input : α ↪ List Bool}
    {n sourceBits bound index : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hsource : ComputableInPolyTime sourceBits input encUnary)
    (hbound : ComputableInPolyTime bound input encUnary)
    (hindex : ComputableInPolyTime index input encUnary) :
    ComputableInPolyTime
      (fun a => observationBits (n a) (sourceBits a) (bound a) (index a)) input encUnary :=
  (isPolyTime_scale hn hsource hbound).unary_mul'
    ((ComputableInPolyTime.unary_mul' (.const 2)
      (hindex.unary_div' (hbound.trans .unary_dyadicSize))).unary_sub' (.const 1))

/-- The label digest length is uniformly efficient in the candidate index. -/
theorem isPolyTime_labelBits {α : Type} {input : α ↪ List Bool}
    {n sourceBits bound index : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hsource : ComputableInPolyTime sourceBits input encUnary)
    (hbound : ComputableInPolyTime bound input encUnary)
    (hindex : ComputableInPolyTime index input encUnary) :
    ComputableInPolyTime
      (fun a => labelBits (n a) (sourceBits a) (bound a) (index a)) input encUnary :=
  (isPolyTime_scale hn hsource hbound).unary_mul'
    ((ComputableInPolyTime.unary_mul' (.const 2)
      (hindex.unary_mod' (hbound.trans .unary_dyadicSize))).unary_add' (.const 7))

/-- The retained-seed digest length is uniformly efficient in the candidate index. -/
theorem isPolyTime_remainingBits {α : Type} {input : α ↪ List Bool}
    {n sourceBits bound index : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary)
    (hsource : ComputableInPolyTime sourceBits input encUnary)
    (hbound : ComputableInPolyTime bound input encUnary)
    (hindex : ComputableInPolyTime index input encUnary) :
    ComputableInPolyTime
      (fun a => remainingBits (n a) (sourceBits a) (bound a) (index a)) input encUnary :=
  let hD := hbound.trans .unary_dyadicSize
  (isPolyTime_scale hn hsource hbound).unary_mul'
    ((ComputableInPolyTime.unary_mul' (.const 2) ((hD.unary_mul' hsource).unary_sub'
      (((hindex.unary_div' hD).unary_add' (hindex.unary_mod' hD)).unary_add'
        (.const 2)))).unary_sub' (.const 1))

/-- The requested density is uniformly efficient in the candidate index. -/
theorem isPolyTime_numerator {α : Type} {input : α ↪ List Bool} {bound index : α → ℕ}
    (hbound : ComputableInPolyTime bound input encUnary)
    (hindex : ComputableInPolyTime index input encUnary) :
    ComputableInPolyTime (fun a => numerator (bound a) (index a)) input encUnary :=
  (hindex.unary_mod' (hbound.trans .unary_dyadicSize)).unary_add' (.const 4)

attribute [program_certificate]
  isPolyTime_observationBits isPolyTime_labelBits isPolyTime_remainingBits isPolyTime_numerator

/-- No candidate asks for zero soft-mask mass. -/
theorem numerator_pos (bound index : ℕ) : 0 < numerator bound index :=
  Nat.add_pos_right _ (by decide)

/-- The integer unit is positive even at security parameter zero. -/
theorem scale_pos (n sourceBits bound : ℕ) : 0 < scale n sourceBits bound :=
  Nat.mul_pos (by decide) (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.succ_pos n))
    (Nat.pow_pos (Nat.succ_pos _))) (Nat.succ_pos _))

/-- The repetition count is exactly two units per grid step. -/
theorem count_eq (n sourceBits bound : ℕ) :
    ExtractionSchedule.count n sourceBits (dyadicSize bound - 1) =
      2 * scale n sourceBits bound * dyadicSize bound := by
  unfold ExtractionSchedule.count scale ExtractionSchedule.slack
  rw [Nat.sub_add_cancel (dyadicSize_pos bound)]
  ring

/-- All candidates expand, whether or not their entropy guesses are accurate. -/
theorem expands (n sourceBits bound index : ℕ) :
    ExtractionSchedule.count n sourceBits (dyadicSize bound - 1) * sourceBits <
      observationBits n sourceBits bound index + labelBits n sourceBits bound index +
        remainingBits n sourceBits bound index := by
  simpa only [count_eq, observationBits, labelBits, remainingBits, ← Nat.mul_add, Nat.mul_assoc,
    Nat.mul_left_comm] using Nat.mul_lt_mul_of_pos_left
    (by lia : 2 * (dyadicSize bound * sourceBits) <
      (2 * (index / dyadicSize bound) - 1) + (2 * (index % dyadicSize bound) + 7) +
      (2 * (dyadicSize bound * sourceBits -
        (index / dyadicSize bound + index % dyadicSize bound + 2)) - 1))
    (scale_pos n sourceBits bound)

/-- The label budget holds exactly for every candidate, independent of entropy assumptions. -/
theorem label_budget (n sourceBits bound index : ℕ) :
    (labelBits n sourceBits bound index : ℝ) + scale n sourceBits bound =
      ExtractionSchedule.count n sourceBits (dyadicSize bound - 1) *
        ((numerator bound index : ℝ) / dyadicSize bound) := by
  rw [count_eq, labelBits, numerator]
  push_cast
  rw [mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (dyadicSize_pos bound).ne')]
  ring

/-- The entropy assumptions required of a useful entry. Indexing and expansion are separate
from security: inaccurate entries are still total expanding programs. -/
structure Valid (n sourceBits bound index : ℕ)
    (observationEntropy labelEntropy gap : ℝ) : Prop where
  /-- The entry lies in the enumerated grid. -/
  index_lt : index < size sourceBits bound
  /-- The requested mask density is at most one. -/
  numerator_le : numerator bound index ≤ dyadicSize bound
  /-- The prediction gap pays for the increased label density. -/
  density_le : (numerator bound index : ℝ) / dyadicSize bound ≤ labelEntropy + gap
  /-- The first extractor respects the observation entropy. -/
  observation_budget : observationBits n sourceBits bound index = 0 ∨
    (observationBits n sourceBits bound index : ℝ) + scale n sourceBits bound ≤
      ExtractionSchedule.count n sourceBits (dyadicSize bound - 1) * observationEntropy
  /-- The last extractor respects the entropy left in the saved sampler seed. -/
  remaining_budget : remainingBits n sourceBits bound index = 0 ∨
    (remainingBits n sourceBits bound index : ℝ) + scale n sourceBits bound ≤
      ExtractionSchedule.count n sourceBits (dyadicSize bound - 1) *
        (sourceBits - observationEntropy - labelEntropy)

private theorem rounded_budget (unit guess : ℕ) {entropy : ℝ}
    (hguess : (guess : ℝ) ≤ entropy) :
    unit * (2 * guess - 1) = 0 ∨
      ((unit * (2 * guess - 1) : ℕ) : ℝ) + unit ≤ 2 * unit * entropy := by
  rcases eq_or_ne guess 0 with rfl | hzero
  · exact .inl (Nat.mul_zero _)
  · refine .inr ?_
    rw [Nat.cast_mul, Nat.cast_sub (by lia : 1 ≤ 2 * guess), Nat.cast_mul, Nat.cast_ofNat,
      Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left hguess (Nat.cast_nonneg unit)]

/-- Rounding both true entropies down supplies a valid candidate. Four grid steps of
pseudoentropy suffice; no algorithm for computing either entropy is assumed. -/
theorem exists_valid (n sourceBits bound : ℕ) {observationEntropy labelEntropy gap : ℝ}
    (hobservation : 0 ≤ observationEntropy) (hlabel : 0 ≤ labelEntropy)
    (htotal : observationEntropy + labelEntropy ≤ sourceBits)
    (hgap : 4 / (dyadicSize bound : ℝ) ≤ gap)
    (hone : labelEntropy + gap ≤ 1) :
    ∃ index, Valid n sourceBits bound index observationEntropy labelEntropy gap := by
  set D := dyadicSize bound with hD_def
  let first := ⌊(D : ℝ) * observationEntropy⌋₊
  let second := ⌊(D : ℝ) * labelEntropy⌋₊
  have hDr : (0 : ℝ) < D := Nat.cast_pos.mpr (dyadicSize_pos bound)
  have hfirst : (first : ℝ) ≤ D * observationEntropy :=
    Nat.floor_le (mul_nonneg hDr.le hobservation)
  have hsecond : (second : ℝ) ≤ D * labelEntropy := Nat.floor_le (mul_nonneg hDr.le hlabel)
  have hgap' : (4 : ℝ) ≤ gap * D := (div_le_iff₀ hDr).mp hgap
  have hsecond_le : second + 4 ≤ D := by
    exact_mod_cast (show (second : ℝ) + 4 ≤ D by linarith only [hsecond, hgap',
      (show (D : ℝ) * labelEntropy + gap * D ≤ D by
        simpa only [add_mul, mul_comm (D : ℝ), one_mul] using
          mul_le_mul_of_nonneg_right hone hDr.le)])
  have hquot : (first * D + second) / D = first := Nat.mul_add_div_of_lt first (by lia)
  have hrem : (first * D + second) % D = second := Nat.mul_add_mod_of_lt (by lia)
  refine ⟨first * D + second,
    by simpa only [size, ← hD_def, Nat.add_mul, Nat.one_mul] using
      Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right D (by
        exact_mod_cast hfirst.trans (mul_le_mul_of_nonneg_left
          (show observationEntropy ≤ sourceBits by linarith only [hlabel, htotal]) hDr.le)))
        (by lia : second < D),
    by simpa only [numerator, ← hD_def, hrem] using hsecond_le,
    by simpa only [numerator, ← hD_def, hrem, Nat.cast_add, Nat.cast_ofNat, div_le_iff₀ hDr,
      add_mul, mul_comm labelEntropy] using add_le_add hsecond hgap',
    by rw [count_eq]
       simpa only [observationBits, ← hD_def, hquot, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
         rounded_budget (scale n sourceBits bound) first hfirst, ?_⟩
  rw [count_eq]
  simpa only [remainingBits, ← hD_def, hquot, hrem, Nat.cast_mul, Nat.cast_ofNat, mul_assoc] using
    rounded_budget (scale n sourceBits bound) _ (show ((D * sourceBits - (first + second + 2) : ℕ) :
        ℝ) ≤ D * (sourceBits - observationEntropy - labelEntropy) by
      by_cases hsmall : first + second + 2 ≤ D * sourceBits
      · rw [Nat.cast_sub hsmall, mul_sub, mul_sub]
        push_cast
        linarith only [Nat.lt_floor_add_one ((D : ℝ) * observationEntropy),
          Nat.lt_floor_add_one ((D : ℝ) * labelEntropy)]
      · rw [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hsmall), Nat.cast_zero]
        exact mul_nonneg hDr.le (by linarith only [htotal]))

end Cslib.Crypto.Pseudoentropy.EntropyGrid

end

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.EntropyGrid

open Probability BitString Turing.MultiTapeTM Filter PMF

/-- The exact seed length of a candidate, including all three public matrix keys. -/
def seedLength (n sourceBits observationBound densityBound index : ℕ) : ℕ :=
  ThreeSource.seedLength (ExtractionSchedule.count n sourceBits (dyadicSize densityBound - 1))
    sourceBits observationBound (observationBits n sourceBits densityBound index)
    (labelBits n sourceBits densityBound index) (remainingBits n sourceBits densityBound index)

/-- The candidate's output keeps every matrix key and the three digests. -/
def outputLength (n sourceBits observationBound densityBound index : ℕ) : ℕ :=
  ThreeSource.outputLength (ExtractionSchedule.count n sourceBits (dyadicSize densityBound - 1))
    sourceBits observationBound (observationBits n sourceBits densityBound index)
    (labelBits n sourceBits densityBound index) (remainingBits n sourceBits densityBound index)

/-- A candidate is the deterministic three-source extractor at one entropy guess. -/
def generate (n sourceBits observationBound densityBound index : ℕ)
    (evaluate : List Bool → List Bool × Bool) (seed : List Bool) : List Bool :=
  ThreeSource.generate (ExtractionSchedule.count n sourceBits (dyadicSize densityBound - 1))
    sourceBits observationBound (observationBits n sourceBits densityBound index)
    (labelBits n sourceBits densityBound index) (remainingBits n sourceBits densityBound index)
    evaluate seed

section Lengths

variable {α : Type} {input : α ↪ List Bool}
  {n sourceBits observationBound densityBound index : α → ℕ}
  {evaluate : α → List Bool → List Bool × Bool} {seed : α → List Bool}
  (hn : ComputableInPolyTime n input encUnary)
  (hsource : ComputableInPolyTime sourceBits input encUnary)
  (hobservation : ComputableInPolyTime observationBound input encUnary)
  (hdensity : ComputableInPolyTime densityBound input encUnary)
  (hindex : ComputableInPolyTime index input encUnary)

include hn hsource hdensity in
private theorem isPolyTime_count : ComputableInPolyTime
    (fun a => ExtractionSchedule.count (n a) (sourceBits a) (dyadicSize (densityBound a) - 1))
    input encUnary :=
  ExtractionSchedule.isPolyTime_count hn hsource
    ((ComputableInPolyTime.unary_dyadicSize.comp hdensity).unary_sub' (.const 1))

include hn hsource hobservation hdensity hindex

/-- The exact input size is uniformly available in unary. -/
theorem isPolyTime_seedLength : ComputableInPolyTime
    (fun a => seedLength (n a) (sourceBits a) (observationBound a) (densityBound a) (index a))
    input encUnary :=
  ThreeSource.isPolyTime_seedLength (isPolyTime_count hn hsource hdensity) hsource hobservation
    (isPolyTime_observationBits hn hsource hdensity hindex)
    (isPolyTime_labelBits hn hsource hdensity hindex)
    (isPolyTime_remainingBits hn hsource hdensity hindex)

/-- The exact output size is uniformly available in unary. -/
theorem isPolyTime_outputLength : ComputableInPolyTime
    (fun a => outputLength (n a) (sourceBits a) (observationBound a) (densityBound a) (index a))
    input encUnary :=
  ThreeSource.isPolyTime_outputLength (isPolyTime_count hn hsource hdensity) hsource hobservation
    (isPolyTime_observationBits hn hsource hdensity hindex)
    (isPolyTime_labelBits hn hsource hdensity hindex)
    (isPolyTime_remainingBits hn hsource hdensity hindex)

/-- Candidate evaluation is uniformly polynomial time, with an ordinary captured callback. -/
theorem isPolyTime_generate
    (hevaluate : ComputableInPolyTime (fun a => evaluate a.1 a.2)
      (encProd input encBits) (encProd encBits encBool))
    (hseed : ComputableInPolyTime seed input encBits) :
    ComputableInPolyTime (fun a => generate (n a) (sourceBits a) (observationBound a)
      (densityBound a) (index a) (evaluate a) (seed a)) input encBits :=
  ThreeSource.isPolyTime_generate (isPolyTime_count hn hsource hdensity) hsource hobservation
    (isPolyTime_observationBits hn hsource hdensity hindex)
    (isPolyTime_labelBits hn hsource hdensity hindex)
    (isPolyTime_remainingBits hn hsource hdensity hindex) hevaluate hseed

end Lengths

attribute [program_certificate] isPolyTime_seedLength isPolyTime_outputLength isPolyTime_generate

/-- A saved sampler gives one efficient evaluator for the entire indexed family. -/
theorem isPolyTime_generate_of_realization {pair : SamplablePair} (saved : pair.SeedRealization)
    {observationBound densityBound : ℕ → ℕ}
    (hobservation : ComputableInPolyTime observationBound encUnary encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary) :
    ComputableInPolyTime (fun input => generate input.1.1 (saved.length input.1.1)
      (observationBound input.1.1) (densityBound input.1.1) input.1.2
      (saved.evaluate input.1.1) input.2)
      (encProd (encProd encUnary encUnary) encBits) encBits :=
  let hfst := ComputableInPolyTime.fst (encProd encUnary encUnary) encBits
  let hn := (ComputableInPolyTime.fst encUnary encUnary).comp' hfst
  let hi := (ComputableInPolyTime.snd encUnary encUnary).comp' hfst
  isPolyTime_generate hn (saved.length_isPolyTime.comp' hn) (hobservation.comp' hn)
    (hdensity.comp' hn) hi
    (saved.efficient.comp' ((hn.comp' (.fst _ _)).prod (.snd _ _))) (.snd _ _)

/-- The advertised lengths give strict expansion for every entry, even an inaccurate guess. -/
theorem seedLength_lt_outputLength (n sourceBits observationBound densityBound index : ℕ) :
    seedLength n sourceBits observationBound densityBound index <
      outputLength n sourceBits observationBound densityBound index :=
  (ThreeSource.seedLength_lt_outputLength_iff ..).mpr (expands n sourceBits densityBound index)

/-- Every correctly sized input has exactly the advertised output length. -/
theorem length_generate {pair : SamplablePair} (saved : pair.SeedRealization)
    (n observationBound densityBound index : ℕ)
    (hbound : ∀ observation ∈ ((pair.joint n).map Prod.fst).support,
      (pair.encode n observation).length ≤ observationBound)
    {seed : List Bool}
    (hseed : seed.length = seedLength n (saved.length n) observationBound densityBound index) :
    (generate n (saved.length n) observationBound densityBound index
      (saved.evaluate n) seed).length =
        outputLength n (saved.length n) observationBound densityBound index :=
  ThreeSource.length_generate _ _ _ _ _ _ _
    (fun _ h => saved.observation_length_le n observationBound hbound h) hseed

/-- Every sufficiently fine grid contains a valid entry relative to fixed advice, with no entropy
estimation required. -/
theorem exists_valid_choice_withAdvice {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} (hpair : pair.HasGapWithAdvice gap advice)
    (saved : pair.SeedRealization) {densityBound : ℕ → ℕ}
    (hgap : ∀ᶠ n in atTop, 4 / (dyadicSize (densityBound n) : ℝ) ≤ gap n) :
    ∃ choose : ℕ → ℕ, ∀ᶠ n in atTop,
      Valid n (saved.length n) (densityBound n) (choose n)
        (entropy ((pair.joint n).map Prod.fst)) (conditionalEntropy (pair.joint n)) (gap n) := by
  classical
  exact ⟨fun n => Classical.epsilon (fun index => Valid n (saved.length n) (densityBound n) index
      (entropy ((pair.joint n).map Prod.fst)) (conditionalEntropy (pair.joint n)) (gap n)),
    (hgap.and hpair.eventually_entropy_add_gap_le_one).mono fun n ⟨hgap, hone⟩ =>
      Classical.epsilon_spec (exists_valid n (saved.length n) (densityBound n) (entropy_nonneg _)
        (conditionalEntropy_nonneg _)
        (by linarith only [saved.entropy_chain_rule n,
          conditionalEntropy_nonneg (saved.jointWithSeed n)])
        hgap hone)⟩

/-- A single varying candidate is secure relative to fixed advice: its output is indistinguishable
from uniform for tests that read both the advice and the candidate index. The choice is made
before the test is quantified and is used only in the proof, never by `generate`. -/
theorem exists_secure_choice_withAdvice {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} (hpair : pair.HasGapWithAdvice gap advice)
    (saved : pair.SeedRealization)
    {observationBound densityBound : ℕ → ℕ}
    (hobservation : ComputableInPolyTime observationBound encUnary encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hfits : ∀ n observation, observation ∈ ((pair.joint n).map Prod.fst).support →
      (pair.encode n observation).length ≤ observationBound n)
    (hgap : ∀ᶠ n in atTop, 4 / (dyadicSize (densityBound n) : ℝ) ≤ gap n) :
    ∃ choose : ℕ → ℕ,
      (∀ᶠ n in atTop, choose n < size (saved.length n) (densityBound n)) ∧
      IndistinguishableWithAdvice (fun n => encProd encBits encUnary (advice n, choose n))
        (fun n => (uniformList (seedLength n (saved.length n) (observationBound n)
          (densityBound n) (choose n))).map (generate n (saved.length n) (observationBound n)
            (densityBound n) (choose n) (saved.evaluate n)))
        (fun n => uniformList (outputLength n (saved.length n) (observationBound n)
          (densityBound n) (choose n))) := by
  obtain ⟨choose, hvalid⟩ := exists_valid_choice_withAdvice hpair saved hgap
  refine ⟨choose, hvalid.mono (fun _ h => h.index_lt),
    IndistinguishableWithAdvice.of_negligible_encoded fun test htest => ?_⟩
  let hfst : ComputableInPolyTime Prod.fst (encProd encUnary encUnary) encUnary := .fst _ _
  let hs := saved.length_isPolyTime.comp' hfst
  let hd := hdensity.comp' hfst
  let p := ComputableInPolyTime.id'
    (encIn := encProd (encProd (encProd encUnary encBits) encUnary) encBits)
  have h := hpair.extract_indexed_three saved choose
    (inverseSlack := fun n => dyadicSize (densityBound n) - 1)
    (observationBits := fun n => observationBits n (saved.length n) (densityBound n))
    (labelBits := fun n => labelBits n (saved.length n) (densityBound n))
    (remainingBits := fun n => remainingBits n (saved.length n) (densityBound n))
    (numerator := fun n => numerator (densityBound n))
    ⟨isPolyTime_size saved.length_isPolyTime hdensity, hobservation,
      isPolyTime_observationBits hfst hs hd (.snd _ _), isPolyTime_labelBits hfst hs hd (.snd _ _),
      isPolyTime_remainingBits hfst hs hd (.snd _ _),
      (hdensity.trans .unary_dyadicSize).unary_sub' (.const 1),
      isPolyTime_numerator hd (.snd _ _), hdensity⟩
    hfits (hvalid.mono fun _ h => h.index_lt)
    (hvalid.mono fun _ h => ⟨numerator_pos _ _, h.numerator_le, h.density_le⟩)
    (hvalid.mono fun _ h => by
      simpa only [scale, Nat.cast_mul, Nat.cast_ofNat] using h.observation_budget)
    (Eventually.of_forall fun _ => by
      simpa only [scale, Nat.cast_mul, Nat.cast_ofNat] using (label_budget ..).le)
    (hvalid.mono fun _ h => by
      simpa only [scale, Nat.cast_mul, Nat.cast_ofNat] using h.remaining_budget)
    (fun a i word => test ((a.1, (a.2, i)), word))
    (htest.preprocess ((p.fst'.fst'.fst'.prod (p.fst'.fst'.snd'.prod p.fst'.snd')).prod p.snd'))
  unfold seedLength outputLength generate
  simp_rw [ThreeSource.eval_generate_of_realization saved _ _ _ _ _ _ (hfits _)]
  simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, ProbComp.eval_bind,
    BitString.eval_sampleList] using h

/-- A linear grid precision suffices for the gap already obtained from a general one-way
function. This is a numerical consequence of rounding the denominator up to a power of two. -/
theorem four_steps_le_owf_gap (n : ℕ) :
    4 / (dyadicSize (16 * (n + 7)) : ℝ) ≤ 1 / (2 * ((n : ℝ) + 7)) :=
  (div_le_div_iff₀ (Nat.cast_pos.mpr (dyadicSize_pos _)) (by positivity)).mpr
    (by linarith only [(by simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
      (Nat.cast_lt (α := ℝ)).mpr (lt_dyadicSize (16 * (n + 7))) :
      16 * ((n : ℝ) + 7) < dyadicSize (16 * (n + 7)))])

end Cslib.Crypto.Pseudoentropy.EntropyGrid

end

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.EntropyGrid

open Probability BitString Turing.MultiTapeTM Filter

/-- The entire grid fits one efficient increasing seed-length schedule. -/
theorem exists_common_seedLength {sourceBits observationBound densityBound : ℕ → ℕ}
    (hsource : ComputableInPolyTime sourceBits encUnary encUnary)
    (hobservation : ComputableInPolyTime observationBound encUnary encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary) :
    ∃ common : ℕ → ℕ, ComputableInPolyTime common encUnary encUnary ∧
      StrictMono common ∧ (∀ n, n + 1 ≤ common n) ∧
      ∀ n index, index < size (sourceBits n) (densityBound n) →
        seedLength n (sourceBits n) (observationBound n) (densityBound n) index ≤ common n := by
  obtain ⟨c, d, hbound⟩ := (isPolyTime_seedLength (.fst _ _) (hsource.comp' (.fst _ _))
    (hobservation.comp' (.fst _ _)) (hdensity.comp' (.fst _ _)) (.snd _ _)).indexed_polynomial_bound
    (f := fun n index => seedLength n (sourceBits n) (observationBound n) (densityBound n) index)
    (isPolyTime_size hsource hdensity).polynomiallyBounded
  let hsucc := ComputableInPolyTime.id'.unary_add' (.const 1)
  exact ⟨fun n => n + 1 + c * (n + 1) ^ d,
    hsucc.unary_add' (ComputableInPolyTime.unary_mul' (.const c) (hsucc.trans (.unary_pow d))),
    fun _ _ hnm => Nat.add_lt_add_of_lt_of_le (Nat.add_lt_add_right hnm 1)
      (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (Nat.add_le_add_right hnm.le 1) d)),
    fun _ => Nat.le_add_right _ _, fun _ _ hi => (hbound _ _ hi).trans (Nat.le_add_left _ _)⟩

/-- Efficient observation, entropy-resolution and common seed-length bounds for padding the
entropy grid. The observation bound applies only on support; the seed bound covers every grid
entry. Security assumptions and the entropy gap remain separate. -/
structure PaddingBounds {pair : SamplablePair} (saved : pair.SeedRealization)
    (observationBound densityBound common : ℕ → ℕ) : Prop where
  observation_isPolyTime : ComputableInPolyTime observationBound encUnary encUnary
  density_isPolyTime : ComputableInPolyTime densityBound encUnary encUnary
  common_isPolyTime : ComputableInPolyTime common encUnary encUnary
  observation_fits : ∀ n observation, observation ∈ ((pair.joint n).map Prod.fst).support →
    (pair.encode n observation).length ≤ observationBound n
  seed_fits : ∀ n index, index < size (saved.length n) (densityBound n) →
    seedLength n (saved.length n) (observationBound n) (densityBound n) index ≤ common n

/-- Normalize every grid entry to a chosen common seed length and one bit of stretch. -/
def paddedGenerate (n sourceBits observationBound densityBound commonBits index : ℕ)
    (evaluate : List Bool → List Bool × Bool) (seed : List Bool) : List Bool :=
  GeneratorPadding.generate (seedLength n sourceBits observationBound densityBound index) commonBits
    (generate n sourceBits observationBound densityBound index evaluate) seed

/-- The padded family uses the same saved sampler and ordinary word operations. -/
theorem isPolyTime_paddedGenerate {pair : SamplablePair} (saved : pair.SeedRealization)
    {observationBound densityBound common : ℕ → ℕ}
    (hobservation : ComputableInPolyTime observationBound encUnary encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hcommon : ComputableInPolyTime common encUnary encUnary) :
    ComputableInPolyTime (fun input => paddedGenerate input.1.1 (saved.length input.1.1)
      (observationBound input.1.1) (densityBound input.1.1) (common input.1.1) input.1.2
      (saved.evaluate input.1.1) input.2)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  unfold paddedGenerate
  let hfst := ComputableInPolyTime.fst (encProd encUnary encUnary) encBits
  let hn := (ComputableInPolyTime.fst encUnary encUnary).comp' hfst
  let hi := (ComputableInPolyTime.snd encUnary encUnary).comp' hfst
  have hgen := (isPolyTime_generate_of_realization saved hobservation hdensity).comp'
    (((hn.comp' (.fst _ _)).prod (hi.comp' (.fst _ _))).prod (.snd _ _))
  dsimp only at hgen
  exact GeneratorPadding.isPolyTime_generate
    (isPolyTime_seedLength hn (saved.length_isPolyTime.comp' hn) (hobservation.comp' hn)
      (hdensity.comp' hn) hi)
    (hcommon.comp' hn) hgen (.snd _ _)

/-- Correctly sized common inputs give exactly one bit of stretch. -/
theorem length_paddedGenerate {pair : SamplablePair} (saved : pair.SeedRealization)
    (n observationBound densityBound commonBits index : ℕ)
    (hfits : ∀ observation ∈ ((pair.joint n).map Prod.fst).support,
      (pair.encode n observation).length ≤ observationBound)
    (hcommon : seedLength n (saved.length n) observationBound densityBound index ≤ commonBits)
    {seed : List Bool} (hseed : seed.length = commonBits) :
    (paddedGenerate n (saved.length n) observationBound densityBound commonBits index
      (saved.evaluate n) seed).length = commonBits + 1 :=
  GeneratorPadding.length_generate hcommon
    (fun _ h => (length_generate saved n _ _ _ hfits h).symm ▸ seedLength_lt_outputLength ..) hseed

/-- Padding preserves one secure choice relative to fixed advice: the padded candidate is
indistinguishable from uniform for tests that read both the advice and the candidate index. -/
theorem exists_secure_padded_choice_withAdvice {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} (hpair : pair.HasGapWithAdvice gap advice)
    (saved : pair.SeedRealization)
    {observationBound densityBound common : ℕ → ℕ}
    (bounds : PaddingBounds saved observationBound densityBound common)
    (hgap : ∀ᶠ n in atTop, 4 / (dyadicSize (densityBound n) : ℝ) ≤ gap n) :
    ∃ choose : ℕ → ℕ,
      (∀ᶠ n in atTop, choose n < size (saved.length n) (densityBound n)) ∧
      IndistinguishableWithAdvice (fun n => encProd encBits encUnary (advice n, choose n))
        (fun n => (uniformList (common n)).map (paddedGenerate n (saved.length n)
          (observationBound n) (densityBound n) (common n) (choose n) (saved.evaluate n)))
        (fun n => uniformList (common n + 1)) := by
  obtain ⟨choose, hchoose, hsecure⟩ := exists_secure_choice_withAdvice hpair saved
    bounds.observation_isPolyTime bounds.density_isPolyTime bounds.observation_fits hgap
  refine ⟨choose, hchoose, IndistinguishableWithAdvice.of_negligible_encoded fun test htest => ?_⟩
  let p := ComputableInPolyTime.id'
    (encIn := encProd (encProd encUnary (encProd encBits encUnary)) encBits)
  let q : ComputableInPolyTime id
      (encProd (encProd (encProd encUnary (encProd encBits encUnary)) encBits) encBits) _ := .id'
  exact (hsecure.negligible_encoded
    (test := fun input => GeneratorPadding.test
      (seedLength input.1.1 (saved.length input.1.1) (observationBound input.1.1)
        (densityBound input.1.1) input.1.2.2)
      (common input.1.1) (fun word => test (input.1, word)) input.2)
    (GeneratorPadding.isPPTOn_test
      (isPolyTime_seedLength p.fst'.fst' (saved.length_isPolyTime.comp' p.fst'.fst')
        (bounds.observation_isPolyTime.comp' p.fst'.fst')
        (bounds.density_isPolyTime.comp' p.fst'.fst') p.fst'.snd'.snd')
      (bounds.common_isPolyTime.comp' p.fst'.fst')
      (htest.preprocess (q.fst'.fst'.prod q.snd')) p.snd')).congr'
    (hchoose.mono fun n hn => by
      simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind]
      exact (GeneratorPadding.advantage_eq _ _ (bounds.seed_fits n (choose n) hn)
        (seedLength_lt_outputLength ..)).symm)

end Cslib.Crypto.Pseudoentropy.EntropyGrid

end
