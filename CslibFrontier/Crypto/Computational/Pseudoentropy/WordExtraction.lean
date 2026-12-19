/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Pseudoentropy.RepeatedExtraction
public import CslibFrontier.Crypto.Computational.Pseudoentropy.Seed
public import CslibFrontier.Crypto.Computational.Pseudoentropy.SeedExtraction
public import CslibFrontier.Probability.UniformNat
import CslibFrontier.Computability.Probabilistic.LinearHash
import CslibFrontier.Crypto.Computational.Pseudoentropy.LabelExtraction
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Executable extraction of repeated labels

The program samples a flat Boolean matrix, hashes the labels, and retains every observation and
the matrix seed. Its exact law agrees with the finite two-universal family used by the extraction
theorems. The supplied input width also defines behavior on malformed sample lists: labels are
truncated or padded with false before hashing.

## Main definitions

* `encWordExtractionOutput`: the encoding of a word extraction output
  `(observations, seed, digest)`.
* `extractWordLabels`, `extractWordLabelsIdeal`: actual and ideal matrix-extraction programs.

## Main results

* `isPPTOn_extractWordLabels`: certify sampling, normalization, hashing and copying.
* `SamplablePair.HasGapWithAdvice.extract_indexed_word_labels`: computational extraction for one
  uniformly efficient family of tests and arbitrary valid index choices.
* `SamplablePair.HasGapWithAdvice.extract_word_labels`: the single-test interface.

## References

* Thomas Holenstein, *Pseudorandom Generators from One-Way Functions: A Simple Construction for
  Any Hardness*, TCC 2006, Section 5, Game 2.
  [Holenstein2006].
  The Boolean-matrix implementation replaces the write-up's finite-field hash family.

Adapted from the cslib `crypto` branch at
`5ff69ca93402e7c947208dc56396d6d86203ccd8`.
-/

@[expose] public section

namespace Cslib.Crypto.Pseudoentropy

open Probability BitString Turing.MultiTapeTM

/-- Output of word-label extraction: the list of retained observation words, then the hash seed
and the digest as bit words. The list and the seed are framed; within the list, each observation
is framed. -/
abbrev encWordExtractionOutput :
    ExtractionOutput (List (List Bool)) (List Bool) (List Bool) ↪ List Bool :=
  encExtractionOutput (encList encBits) encBits encBits

/-- Extract labels using an explicitly sampled matrix, retaining observations and the full seed. -/
noncomputable def extractWordLabels (count outputBits : ℕ) (samples : List (List Bool × Bool)) :
    ProbComp (ExtractionOutput (List (List Bool)) (List Bool) (List Bool)) :=
  extractMatrixLabels count outputBits id samples

/-- The comparison experiment keeps the observations and independently samples the hash seed
and output bits. -/
noncomputable def extractWordLabelsIdeal (source : ProbComp (List Bool)) (count outputBits : ℕ) :
    ProbComp (ExtractionOutput (List (List Bool)) (List Bool) (List Bool)) :=
  extractMatrixLabelsIdeal source count count outputBits

/-- Runtime dimensions and sample lists compose into a strict PPT extractor. -/
theorem isPPTOn_extractWordLabels {α : Type} {input : α ↪ List Bool} {count outputBits : α → ℕ}
    {samples : α → List (List Bool × Bool)}
    (hcount : ComputableInPolyTime count input encUnary)
    (houtput : ComputableInPolyTime outputBits input encUnary)
    (hsamples : ComputableInPolyTime samples input encLabeledSamples) :
    IsPPTOn input encWordExtractionOutput
      (fun a => extractWordLabels (count a) (outputBits a) (samples a)) :=
  isPPTOn_extractMatrixLabels hcount houtput
    ((bits_encList_polyTime encBool).2.comp (.snd input (encList encBool))) hsamples

attribute [program_certificate] isPPTOn_extractWordLabels

/-- The finite and word extractors have exactly the same law, even on malformed sample lists. -/
theorem eval_extractWordLabels (count outputBits : ℕ) (samples : List (List Bool × Bool)) :
    ProbComp.eval (extractWordLabels count outputBits samples) =
      (ProbComp.eval (extractLabels (ProbComp.uniform (BitString (outputBits * count)))
        (fun seed bits => LinearHash.hash (blocksEquiv (m := outputBits) (k := count) seed)
          (ofList count bits))
          samples)).map (fun result =>
            ⟨result.observations, List.ofFn result.seed, List.ofFn result.digest⟩) :=
  eval_extractMatrixLabels count outputBits id samples

/-- The ideal word program agrees with the finite ideal distribution and retains the full seed. -/
theorem eval_extractWordLabelsIdeal (source : ProbComp (List Bool)) (count outputBits : ℕ) :
    ProbComp.eval (extractWordLabelsIdeal source count outputBits) =
      (extractLabelsIdeal (Output := BitString outputBits) source count
        (ProbComp.uniform (BitString (outputBits * count)))).map
          (fun result =>
            ⟨result.observations, List.ofFn result.seed, List.ofFn result.digest⟩) :=
  eval_extractMatrixLabelsIdeal source count count outputBits

open Filter in
/-- An efficient indexed family of word extractors is computationally uniform relative to fixed
advice along any bounded choice satisfying the entropy budget. The choice is used only in the
proof and need not be efficient; the reduction certifies the whole family of tests. -/
theorem SamplablePair.HasGapWithAdvice.extract_indexed_word_labels {pair : SamplablePair}
    {gap : ℕ → ℝ} {advice : ℕ → List Bool} (hpair : pair.HasGapWithAdvice gap advice)
    (realization : pair.SeedRealization) (choose : ℕ → ℕ)
    {candidates inverseSlack densityBound : ℕ → ℕ} {outputBits numerator : ℕ → ℕ → ℕ}
    (hcandidates : ComputableInPolyTime candidates encUnary encUnary)
    (houtput : ComputableInPolyTime (fun input => outputBits input.1 input.2)
      (encProd encUnary encUnary) encUnary)
    (hslack : ComputableInPolyTime inverseSlack encUnary encUnary)
    (hnumerator : ComputableInPolyTime (fun input => numerator input.1 input.2)
      (encProd encUnary encUnary) encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hchoose : ∀ᶠ n in atTop, choose n < candidates n)
    (hvalid : ∀ᶠ n in atTop, 0 < numerator n (choose n) ∧
      numerator n (choose n) ≤ dyadicSize (densityBound n) ∧
      (numerator n (choose n) : ℝ) / dyadicSize (densityBound n) ≤
        PMF.conditionalEntropy (pair.joint n) + gap n)
    (hbudget : ∀ᶠ n in atTop,
      outputBits n (choose n) +
        2 * (realization.sampleSlack inverseSlack n : ℝ) ≤
        realization.sampleCount inverseSlack n *
          ((numerator n (choose n) : ℝ) / dyadicSize (densityBound n)))
    (test : ℕ × List Bool → ℕ →
      ExtractionOutput (List (List Bool)) (List Bool) (List Bool) → ProbComp Bool)
    (htest : IsPPTOn (encProd (encProd (encProd encUnary encBits) encUnary)
      encWordExtractionOutput) encBool (fun ((a, i), result) => test a i result)) :
    let count := realization.sampleCount inverseSlack
    Negligible (fun n => Game.advantage
      (ProbComp.eval (do
        let samples ← OracleComp.replicate (count n) (pair.sample n)
        let result ← extractWordLabels (count n) (outputBits n (choose n)) samples
        test (n, advice n) (choose n) result))
      (ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> pair.sample n) (count n)
        (outputBits n (choose n)) >>= test (n, advice n) (choose n)))) := by
  let count := realization.sampleCount inverseSlack
  have hcount : ComputableInPolyTime count encUnary encUnary :=
    realization.isPolyTime_sampleCount hslack
  have hseed : IsPPTOn (encProd encUnary encUnary) encBits
      (fun p : ℕ × ℕ =>
        List.ofFn <$> ProbComp.uniform (BitString (outputBits p.1 p.2 * count p.1))) :=
    (by realize_ppt : IsPPTOn (encProd encUnary encUnary) encBits
      (fun p : ℕ × ℕ => BitString.sampleList (outputBits p.1 p.2 * count p.1))).congr fun p => by
      simp only [ProbComp.eval_map, ProbComp.eval_uniform, BitString.eval_sampleList, uniformList]
  have hhash_poly : ComputableInPolyTime
      (fun ((n, i), (s, bits)) =>
        LinearHash.wordHash (outputBits n i) s (listRow (count n) 0 bits))
      (encProd (encProd encUnary encUnary) (encProd encBits encBits)) encBits := by
    realize_ppt
  have h := hpair.extract_indexed_labels realization choose
    (inverseSlack := inverseSlack)
    (fun n i => ProbComp.uniform (BitString (outputBits n i * count n)))
    (fun _ _ => List.ofFn)
    hseed
    (fun n i seed bits => LinearHash.hash
      (blocksEquiv (m := outputBits n i) (k := count n) seed) (ofList (count n) bits))
    (fun n i seed bits => LinearHash.wordHash (outputBits n i) seed (listRow (count n) 0 bits))
    hhash_poly
    (fun n i s bits => by
      have hrow : listRow (count n) 0 bits = List.ofFn (ofList (count n) bits) :=
        listRow_eq_ofFn (count n) (0 : Fin 1) bits
      rw [hrow, LinearHash.wordHash_eq_ofFn]
      simp only [ofList_ofFn, blocksEquiv_apply])
    test htest
    hcandidates hslack hnumerator hdensity hchoose hvalid
    (fun n => by simpa only [ProbComp.eval_uniform, ofList_ofFn] using
      LinearHash.isTwoUniversal_flat (count n) (outputBits n (choose n))) hbudget
  refine h.congr fun n => ?_
  have hpublic : ProbComp.eval ((fun value => pair.encode n value.1) <$>
      pair.latentSample n) = ProbComp.eval (Prod.fst <$> pair.sample n) := by
    simp only [pmf_norm, pair.eval_latentSample, pair.eval_sample]
  simp only [count, eval_extractWordLabels, eval_extractWordLabelsIdeal, extractLabelsIdeal,
    pmf_norm, ProbComp.eval_replicate_congr hpublic (realization.sampleCount inverseSlack n)]

open Filter in
/-- Computational label extraction relative to fixed advice as two ordinary word programs. The
client supplies the entropy budget and a certified test; matrix sampling, finite representations,
and the uniform prediction reduction are discharged by the library. -/
theorem SamplablePair.HasGapWithAdvice.extract_word_labels {pair : SamplablePair} {gap : ℕ → ℝ}
    {advice : ℕ → List Bool} (hpair : pair.HasGapWithAdvice gap advice)
    (realization : pair.SeedRealization)
    {outputBits inverseSlack numerator densityBound : ℕ → ℕ}
    (houtput : ComputableInPolyTime outputBits encUnary encUnary)
    (hslack : ComputableInPolyTime inverseSlack encUnary encUnary)
    (hnumerator : ComputableInPolyTime numerator encUnary encUnary)
    (hdensity : ComputableInPolyTime densityBound encUnary encUnary)
    (hvalid : ∀ᶠ n in atTop, 0 < numerator n ∧ numerator n ≤ dyadicSize (densityBound n) ∧
      (numerator n : ℝ) / dyadicSize (densityBound n) ≤
        PMF.conditionalEntropy (pair.joint n) + gap n)
    (hbudget : ∀ᶠ n in atTop,
      outputBits n + 2 * (realization.sampleSlack inverseSlack n : ℝ) ≤
        realization.sampleCount inverseSlack n *
          ((numerator n : ℝ) / dyadicSize (densityBound n)))
    (test : ℕ × List Bool →
      ExtractionOutput (List (List Bool)) (List Bool) (List Bool) → ProbComp Bool)
    (htest : IsPPTOn (encProd (encProd encUnary encBits) encWordExtractionOutput) encBool
      (fun input => test input.1 input.2)) :
    let count := realization.sampleCount inverseSlack
    Negligible (fun n => Game.advantage
      (ProbComp.eval (do
        let samples ← OracleComp.replicate (count n) (pair.sample n)
        let result ← extractWordLabels (count n) (outputBits n) samples
        test (n, advice n) result))
      (ProbComp.eval (extractWordLabelsIdeal (Prod.fst <$> pair.sample n) (count n)
        (outputBits n) >>= test (n, advice n)))) := by
  exact hpair.extract_indexed_word_labels realization (fun _ => 0)
    (outputBits := fun n _ => outputBits n) (numerator := fun n _ => numerator n)
    (.const 1) (by realize_ppt) hslack (by realize_ppt) hdensity
    (Eventually.of_forall (by intro n; decide)) hvalid hbudget (fun a _ => test a)
    (by realize_ppt)

end Cslib.Crypto.Pseudoentropy
