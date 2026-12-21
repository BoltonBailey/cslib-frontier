/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.GeneratorXor
public import CslibFrontier.Crypto.Computational.Nonuniform.Basic
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Basic
public import CslibFrontier.Crypto.Computational.Pseudoentropy.EntropyGrid
public import CslibFrontier.Crypto.Computational.PseudorandomGenerator
public import CslibFrontier.Crypto.Computational.Stretch
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Crypto.Computational.GeneratorReindex

/-!
# Amplifying, XOR-combining, and reindexing entropy-grid candidates into a PRG

Each padded entropy-grid candidate is iterated until its output is one bit longer than all the
candidates' independent seeds together (`EntropyGrid.amplifiedGenerate`). Running every amplified
candidate on a separate seed block and XORing the outputs (`EntropyGrid.combinedGenerate`)
expands their total seed length by one bit without ever computing or estimating entropy. Finally,
reindexing extends the family to every seed length, yielding uniform and nonuniform one-bit
expanding pseudorandom generators from any samplable pseudoentropy pair with an efficiently
resolved gap.

## Main definitions

* `Cslib.Crypto.Pseudoentropy.EntropyGrid.amplifiedGenerate`: iterate a candidate to cover the
  full grid's independent seed cost.
* `Cslib.Crypto.Pseudoentropy.EntropyGrid.combinedGenerate`: run and XOR every amplified
  entropy-grid candidate.

## Main results

* `Cslib.Crypto.Pseudoentropy.EntropyGrid.isPolyTime_amplifiedGenerate`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.length_amplifiedGenerate`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.exists_secure_amplified_choice_withAdvice`: stretch
  amplification and security preservation.
* `Cslib.Crypto.Pseudoentropy.EntropyGrid.isPolyTime_combinedGenerate`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.length_combinedGenerate`,
  `Cslib.Crypto.Pseudoentropy.EntropyGrid.combinedGenerate_indistinguishableWithAdvice`: uniform
  implementation, one-bit expansion, and security of the combined generator.
* `Cslib.Crypto.Pseudoentropy.SamplablePair.HasGap.exists_pseudorandomGenerator`: a samplable
  pseudoentropy pair with an efficiently resolved gap gives a uniform one-bit expanding PRG.
* `Cslib.Crypto.Pseudoentropy.SamplablePair.exists_nonuniformPRG`: a samplable pseudoentropy pair
  whose gap holds against every polynomially bounded advice family gives a nonuniform one-bit
  expanding PRG.

## References

This formalizes [T. Holenstein, *Pseudorandom Generators from One-Way Functions*][Holenstein2006],
Section 5 and the final proof of Theorem 1. The matrix extractor used here gives polynomial seed
length without claiming the paper's optimized seed-length exponent.

Adapted from the cslib `crypto` branch at `5ff69ca93402e7c947208dc56396d6d86203ccd8`, using typed
machine certificates and the nonnegative game API.
-/

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.EntropyGrid

open Probability BitString Turing.MultiTapeTM Filter

/-- Amplify one candidate enough to pay for all candidates' independent seeds. -/
def amplifiedGenerate (n sourceBits observationBound densityBound commonBits index : ℕ)
    (evaluate : List Bool → List Bool × Bool) (seed : List Bool) : List Bool :=
  PRGStretch.iterate
    (paddedGenerate n sourceBits observationBound densityBound commonBits index evaluate)
    commonBits (size sourceBits densityBound * commonBits + 1 - commonBits) seed

private theorem isPolyTime_count {pair : SamplablePair} (saved : pair.SeedRealization)
    {densityBound common : ℕ → ℕ}
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hcommon : ComputableInPolyTime common encUnary encUnary) :
    ComputableInPolyTime
      (fun n => size (saved.length n) (densityBound n) * common n + 1 - common n)
      encUnary encUnary :=
  (((isPolyTime_size saved.length_isPolyTime hdensity).unary_mul' hcommon).unary_add'
    (.const 1)).unary_sub' hcommon

/-- The entire amplified family is uniformly efficient, including on malformed seed inputs. -/
theorem isPolyTime_amplifiedGenerate {pair : SamplablePair} (saved : pair.SeedRealization)
    {observationBound densityBound common : ℕ → ℕ}
    (hobservation : ComputableInPolyTime observationBound encUnary encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hcommon : ComputableInPolyTime common encUnary encUnary) :
    ComputableInPolyTime
      (fun input => amplifiedGenerate input.1.1 (saved.length input.1.1)
        (observationBound input.1.1) (densityBound input.1.1) (common input.1.1) input.1.2
          (saved.evaluate input.1.1) input.2)
      (encProd (encProd encUnary encUnary) encBits) encBits := by
  unfold amplifiedGenerate
  let p : ComputableInPolyTime id (encProd (encProd encUnary encUnary) encBits) _ := .id'
  let q := ComputableInPolyTime.id'
    (encIn := encProd (encProd (encProd encUnary encUnary) encBits) encBits)
  have hgen := (isPolyTime_paddedGenerate saved hobservation hdensity hcommon).comp'
    (q.fst'.fst'.prod q.snd')
  dsimp only at hgen
  exact PRGStretch.polyTime_iterate hgen (hcommon.comp' p.fst'.fst')
    ((isPolyTime_count saved hdensity hcommon).comp' p.fst'.fst') p.snd'

private theorem length_add_count (sourceBits densityBound commonBits : ℕ) :
    commonBits + (size sourceBits densityBound * commonBits + 1 - commonBits) =
      size sourceBits densityBound * commonBits + 1 := by
  have := Nat.le_mul_of_pos_left commonBits (size_pos sourceBits densityBound)
  lia

/-- Every enumerated candidate outputs one more bit than the total seed cost of the grid. -/
theorem length_amplifiedGenerate {pair : SamplablePair} (saved : pair.SeedRealization)
    (n observationBound densityBound commonBits index : ℕ)
    (hfits : ∀ observation ∈ ((pair.joint n).map Prod.fst).support,
      (pair.encode n observation).length ≤ observationBound)
    (hcommon : seedLength n (saved.length n) observationBound densityBound index ≤ commonBits)
    {seed : List Bool} (hseed : seed.length = commonBits) :
    (amplifiedGenerate n (saved.length n) observationBound densityBound commonBits index
      (saved.evaluate n) seed).length = size (saved.length n) densityBound * commonBits + 1 :=
  (PRGStretch.length_iterate_of_le
    (fun _ hs => length_paddedGenerate saved n _ _ _ _ hfits hcommon hs) _ _ hseed.ge).trans
    (hseed ▸ length_add_count ..)

/-- Amplification preserves one secure choice relative to fixed advice: the amplified candidate
is indistinguishable from uniform for tests that read both the advice and the candidate index. -/
theorem exists_secure_amplified_choice_withAdvice {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} (hpair : pair.HasGapWithAdvice gap advice)
    (saved : pair.SeedRealization)
    {observationBound densityBound common : ℕ → ℕ}
    (bounds : PaddingBounds saved observationBound densityBound common)
    (hgap : ∀ᶠ n in atTop, 4 / (dyadicSize (densityBound n) : ℝ) ≤ gap n) :
    ∃ choose : ℕ → ℕ,
      (∀ᶠ n in atTop, choose n < size (saved.length n) (densityBound n)) ∧
      IndistinguishableWithAdvice (fun n => encProd encBits encUnary (advice n, choose n))
        (fun n => (uniformList (common n)).map (amplifiedGenerate n (saved.length n)
          (observationBound n) (densityBound n) (common n) (choose n) (saved.evaluate n)))
        (fun n => uniformList (size (saved.length n) (densityBound n) * common n + 1)) := by
  obtain ⟨choose, hchoose, hsecure⟩ :=
    exists_secure_padded_choice_withAdvice hpair saved bounds hgap
  let p := ComputableInPolyTime.id'
    (encIn := encProd (encProd encUnary (encProd encBits encUnary)) encBits)
  have hgen := (isPolyTime_paddedGenerate saved bounds.observation_isPolyTime
    bounds.density_isPolyTime bounds.common_isPolyTime).comp'
    ((p.fst'.fst'.prod p.fst'.snd'.snd').prod p.snd')
  dsimp only at hgen
  have h := PRGStretch.indexed_indistinguishable (κ := List Bool × ℕ)
    (encContext := encProd encBits encUnary) (seedBits := common)
    (generator := fun n context => paddedGenerate n (saved.length n) (observationBound n)
      (densityBound n) (common n) context.2 (saved.evaluate n))
    (count := fun n => size (saved.length n) (densityBound n) * common n + 1 - common n)
    (choose := fun n => (advice n, choose n)) hgen bounds.common_isPolyTime
    (isPolyTime_count saved bounds.density_isPolyTime bounds.common_isPolyTime)
    (fun adversary hadversary => by
      simpa only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind] using
        hsecure.negligible_encoded (test := fun ((n, context), word) => adversary n context word)
          hadversary)
  refine ⟨choose, hchoose, IndistinguishableWithAdvice.of_negligible_encoded fun test htest => ?_⟩
  unfold amplifiedGenerate
  exact (h (fun n context word => test ((n, context), word))
    (htest.congr fun ⟨⟨_, _⟩, _⟩ => rfl)).congr' (Eventually.of_forall fun _ => by
      simp only [distinguishingGame_eq_bind, PMF.monad_bind_eq_bind, length_add_count])

end Cslib.Crypto.Pseudoentropy.EntropyGrid

end

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy.EntropyGrid

open Probability BitString Turing.MultiTapeTM Filter

/-- Use one independent seed block per candidate and XOR the amplified outputs. -/
def combinedGenerate (n sourceBits observationBound densityBound commonBits : ℕ)
    (evaluate : List Bool → List Bool × Bool) (seed : List Bool) : List Bool :=
  GeneratorXor.generate (size sourceBits densityBound) commonBits
    (size sourceBits densityBound * commonBits + 1)
    (fun index => amplifiedGenerate n sourceBits observationBound densityBound commonBits
      index evaluate) seed

/-- The complete grid construction has one uniform polynomial-time implementation. -/
theorem isPolyTime_combinedGenerate {pair : SamplablePair} (saved : pair.SeedRealization)
    {observationBound densityBound common : ℕ → ℕ}
    (hobservation : ComputableInPolyTime observationBound encUnary encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hcommon : ComputableInPolyTime common encUnary encUnary) :
    ComputableInPolyTime (fun input =>
      combinedGenerate input.1 (saved.length input.1) (observationBound input.1)
        (densityBound input.1) (common input.1) (saved.evaluate input.1) input.2)
      (encProd encUnary encBits) encBits := by
  unfold combinedGenerate
  let p : ComputableInPolyTime id (encProd encUnary encBits) _ := .id'
  let q := ComputableInPolyTime.id'
    (encIn := encProd (encProd (encProd encUnary encBits) encUnary) encBits)
  let hsize := (isPolyTime_size saved.length_isPolyTime hdensity).comp' p.fst'
  let hcom := hcommon.comp' p.fst'
  have hgen := (isPolyTime_amplifiedGenerate saved hobservation hdensity hcommon).comp'
    ((q.fst'.fst'.fst'.prod q.fst'.snd').prod q.snd')
  dsimp only at hgen
  exact GeneratorXor.isPolyTime_generate hsize hcom ((hsize.unary_mul' hcom).unary_add' (.const 1))
    hgen p.snd'

/-- The output is one bit longer than the total cost of all the independent seed blocks. -/
theorem length_combinedGenerate (n sourceBits observationBound densityBound commonBits : ℕ)
    (evaluate : List Bool → List Bool × Bool) (seed : List Bool) :
    (combinedGenerate n sourceBits observationBound densityBound commonBits evaluate seed).length =
      size sourceBits densityBound * commonBits + 1 := by
  simp only [combinedGenerate, GeneratorXor.length_generate]

/-- One entropy-valid choice suffices for security of the complete, explicitly computed grid
relative to fixed advice. -/
theorem combinedGenerate_indistinguishableWithAdvice {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} (hpair : pair.HasGapWithAdvice gap advice)
    (saved : pair.SeedRealization)
    {observationBound densityBound common : ℕ → ℕ}
    (bounds : PaddingBounds saved observationBound densityBound common)
    (hgap : ∀ᶠ n in atTop, 4 / (dyadicSize (densityBound n) : ℝ) ≤ gap n) :
    IndistinguishableWithAdvice advice
      (fun n => (uniformList (size (saved.length n) (densityBound n) * common n)).map
        (combinedGenerate n (saved.length n) (observationBound n) (densityBound n) (common n)
          (saved.evaluate n)))
      (fun n => uniformList (size (saved.length n) (densityBound n) * common n + 1)) := by
  obtain ⟨choose, hchoose, hsecure⟩ :=
    exists_secure_amplified_choice_withAdvice hpair saved bounds hgap
  have hsize := isPolyTime_size saved.length_isPolyTime bounds.density_isPolyTime
  exact GeneratorXor.indistinguishableWithAdvice (choose := choose)
    (count := fun n => size (saved.length n) (densityBound n)) (seedBits := common)
    (outputBits := fun n => size (saved.length n) (densityBound n) * common n + 1)
    (generator := fun n index => amplifiedGenerate n (saved.length n) (observationBound n)
      (densityBound n) (common n) index (saved.evaluate n))
    hsize bounds.common_isPolyTime
    ((hsize.unary_mul' bounds.common_isPolyTime).unary_add' (.const 1))
    (isPolyTime_amplifiedGenerate saved bounds.observation_isPolyTime bounds.density_isPolyTime
      bounds.common_isPolyTime) hchoose hsecure

end Cslib.Crypto.Pseudoentropy.EntropyGrid

end

public section

namespace Cslib.Crypto.Pseudoentropy

open Probability Filter Turing.MultiTapeTM

/-- The extended entropy-grid generator of a samplable pair: it is efficient, stretches every seed
length by one bit, and its fixed-length family is secure relative to every advice family for which
the pair's gap holds. -/
private theorem SamplablePair.exists_generator (pair : SamplablePair) {gap : ℕ → ℝ}
    {densityBound : ℕ → ℕ} (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hgap : ∀ᶠ n in atTop, 4 / (dyadicSize (densityBound n) : ℝ) ≤ gap n) :
    ∃ (length : ℕ → ℕ) (generator : ℕ → List Bool → List Bool),
      ComputableInPolyTime length encUnary encUnary ∧ (∀ n, n + 1 ≤ length n) ∧
      ComputableInPolyTime (fun a => generator a.1 a.2) (encProd encUnary encBits) encBits ∧
      (∀ n seed, seed.length = length n → (generator n seed).length = length n + 1) ∧
      ∀ advice : ℕ → List Bool, pair.HasGapWithAdvice gap advice →
        IndistinguishableWithAdvice advice
          (fun n => (BitString.uniformList (length n)).map (generator n))
          (fun n => BitString.uniformList (length n + 1)) := by
  obtain ⟨saved⟩ := pair.exists_seedRealization
  obtain ⟨bound, hbound, hfits⟩ := pair.exists_observationBound
  obtain ⟨common, hcommon, _, hge, hsize⟩ := EntropyGrid.exists_common_seedLength
    saved.length_isPolyTime hbound hdensity
  exact ⟨fun n => EntropyGrid.size (saved.length n) (densityBound n) * common n,
    fun n => EntropyGrid.combinedGenerate n (saved.length n) (bound n) (densityBound n)
      (common n) (saved.evaluate n),
    (EntropyGrid.isPolyTime_size saved.length_isPolyTime hdensity).unary_mul' hcommon,
    fun n => (hge n).trans (Nat.le_mul_of_pos_left _ (EntropyGrid.size_pos ..)),
    EntropyGrid.isPolyTime_combinedGenerate saved hbound hdensity hcommon,
    fun _ _ _ => EntropyGrid.length_combinedGenerate ..,
    fun _ hpair => EntropyGrid.combinedGenerate_indistinguishableWithAdvice hpair saved
      ⟨hbound, hdensity, hcommon, hfits, hsize⟩ hgap⟩

/-- A samplable pseudoentropy pair with an efficiently resolved gap gives a uniform PRG
expanding every seed length by one bit. -/
theorem SamplablePair.HasGap.exists_pseudorandomGenerator {pair : SamplablePair} {gap : ℕ → ℝ}
    (hpair : pair.HasGap gap) {densityBound : ℕ → ℕ}
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hgap : ∀ᶠ n in atTop, 4 / (dyadicSize (densityBound n) : ℝ) ≤ gap n) :
    ∃ generator : List Bool → List Bool, PseudorandomGenerator generator (fun n => n + 1) :=
  let ⟨_, _, hlength, hge, hgenerator, houtput, hsecure⟩ := pair.exists_generator hdensity hgap
  ⟨_, GeneratorReindex.pseudorandomGenerator hlength hge hgenerator houtput
    (computationallyIndistinguishable_iff_indistinguishableWithAdvice_nil.mpr
      (hsecure _ (hasGap_iff_hasGapWithAdvice_nil.mp hpair)))⟩

/-- A samplable pseudoentropy pair whose gap holds against every polynomially bounded advice
family gives a nonuniform PRG expanding every seed length by one bit. -/
theorem SamplablePair.exists_nonuniformPRG {pair : SamplablePair} {gap : ℕ → ℝ}
    (hpair : ∀ advice : ℕ → List Bool, PolynomiallyBounded (fun n => (advice n).length) →
      pair.HasGapWithAdvice gap advice)
    {densityBound : ℕ → ℕ}
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hgap : ∀ᶠ n in atTop, 4 / (dyadicSize (densityBound n) : ℝ) ≤ gap n) :
    ∃ generator : List Bool → List Bool, NonuniformPRG generator (fun n => n + 1) :=
  let ⟨_, _, hlength, hge, hgenerator, houtput, hsecure⟩ := pair.exists_generator hdensity hgap
  ⟨_, GeneratorReindex.nonuniformPRG hlength hge hgenerator houtput
    fun advice hadvice => hsecure advice (hpair advice hadvice)⟩

end Cslib.Crypto.Pseudoentropy

end
