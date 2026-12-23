/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.BulletproofIPA.Scheme
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
import CslibFrontier.Crypto.Computational.BulletproofIPA.ForkCommon
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.PowerExpect
import CslibFrontier.Probability.StatisticalDistance.Product
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Computational Soundness and 1-Round Tree-Forking Extraction for Bulletproofs IPA

This module reduces computational soundness of a single Bulletproofs inner-product argument (IPA)
halving step (`2 ^ (k + 1) → 2 ^ k`) and 4-fork extraction of the 1-round (`2 → 1`) interactive
protocol to the discrete-logarithm assumption `Cslib.Crypto.PrimeOrderGroupFamily.DiscreteLog`:

1. **Single-step 4-transcript soundness (`IPAStepAdversary`, `ipaStepSoundGame`,
   `ipaStepToDLAdversary`):**
   Flattening an extracted `DLRelation` into a `VectorRelWord` delegates the generator-embedding
   reduction directly to `CslibFrontier.Crypto.Computational.DiscreteLog.VectorRelation`. Every
   uniform strict PPT step adversary wins `ipaStepSoundGame` (producing four verified
   distinct-square folded transcripts for a valid target without a consistent folded preimage
   witness) with probability bounded concretely by the discrete-logarithm advantage of
   `ipaStepToDLAdversary` plus `1 / m + 3 * (2 * 2 ^ (k n + 1) + 1) / 2 ^ n`, hence negligibly
   under `DiscreteLog`.
2. **1-round (`2 → 1`) interactive prover and tree-forking extractor (`IPARound1Prover`,
   `ipaRound1AcceptGame`, `ipaTreeExtract`, `ipaTreeExtractFailGame`, `proverToStepAdversary`):**
   Forking a two-stage prover on four fair-coin nonzero challenges (`sampleNonzeroExp`) recovers a
   valid witness whenever all four branches accept with distinct-square challenges, up to
   `ipaTreeExtractFailGame`, which reduces directly to `ipaStepSoundGame`
   (`DiscreteLog.negligible_ipaTreeExtractFailGame`).
   By repeated Jensen (`(E[g])^4 ≤ E[g^4]`), the single-run acceptance probability `ε` satisfies
   `ε^4 ≤ succProbability(ipaTreeExtractSuccGame) + succProbability(ipaTreeExtractFailGame) +
   12 / (m - 1) + 4 / 2 ^ n`, while `honestRound1Prover_completeness` verifies acceptance
   `1`, zero extractor failure, and this extraction lower bound on an honest length-`2` prover.

## Scope

The reductions proved here cover arbitrary-dimension **single-step** 4-transcript soundness
(`2 ^ (k + 1) → 2 ^ k`) and **1-round** (`2 → 1`, `k = 1`) interactive tree-forking knowledge
extraction with polynomial witness length `2 ^ (k n)`. Multi-round recursive tree-forking
extraction across multiple interactive challenge rounds is outside this module (tracked in #12979).

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.IPAStepTranscriptWord`, `IPAStepAdversary`,
  `ipaStepSoundGame`, `ipaStepToDLAdversary`: 4-transcript single-step soundness game and reduction.
* `Cslib.Crypto.PrimeOrderGroupFamily.IPARound1Prover`, `ipaRound1AcceptGame`,
  `ipaTreeExtract`, `ipaTreeExtractSuccGame`, `ipaTreeExtractFailGame`,
  `proverToStepAdversary`, `honestRound1Prover`: 1-round (`2 → 1`) prover, 4-fork extractor, and
  honest-prover instance.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_ipaStepToDLAdversary`,
  `succProbability_ipaStepSoundGame_le`, `DiscreteLog.negligible_ipaStepSoundGame`:
  strict-PPT single-step soundness reduction to `DiscreteLog`.
* `Cslib.Crypto.PrimeOrderGroupFamily.ipaRound1AcceptProp_iff_ipaVerifyWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.ipaRound1AcceptGame_eq_ipaVerifyWord`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_ipaTreeExtract`, `isPPTOn_proverToStepAdversary`,
  `DiscreteLog.negligible_ipaTreeExtractFailGame`,
  `pow_four_succProbability_ipaRound1AcceptGame_le`,
  `DiscreteLog.succProbability_ipaRound1AcceptGame_pow_four_le`,
  `honestRound1Prover_completeness`: raw-word verifier equivalence for `ipaRound1AcceptGame`,
  1-round (`2 → 1`) tree-forking extractor efficiency, failure negligibility under `DiscreteLog`,
  4th-power knowledge-soundness bounds, and honest completeness.
-/

public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM Protocols.BulletproofIPA
open scoped ENNReal NNReal BigOperators

section StepSoundness

variable (F : PrimeOrderGroupFamily)

/-- Word-level transcript tuple for one IPA halving step from dimension `2 ^ (k + 1)` to `2 ^ k`
evaluated at four challenges: target `P`, cross-terms `(L, R)`, four challenges, and four folded
witnesses. -/
@[ext] structure IPAStepTranscriptWord where
  /-- Encoded commitment target `P`. -/
  target : List Bool
  /-- Encoded cross-term pair `(L, R)`. -/
  round : IPARoundWord
  /-- Four natural-number challenges. -/
  challenges : List ℕ
  /-- Four folded word witnesses. -/
  witnesses : List IPAWitnessWord
  deriving DecidableEq

/-- Bit-string encoding of `IPAStepTranscriptWord`. -/
enc_structure encIPAStepTranscriptWord : IPAStepTranscriptWord where
  target : encBits,
  round : encIPARoundWord,
  challenges : (encList encNat),
  witnesses : (encList encIPAWitnessWord)

/-- A single-step 4-transcript IPA adversary: given `(n, d, gensWord)`, outputs an
`IPAStepTranscriptWord`. -/
abbrev IPAStepAdversary : Type :=
  ℕ → F.Desc × IPAGensWord → ProbComp IPAStepTranscriptWord

/-- Uniform strict PPT predicate for a single-step 4-transcript IPA adversary. -/
@[expose] def IPAStepAdversary.IsPPT (A : F.IPAStepAdversary) : Prop :=
  IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAStepTranscriptWord
    (fun input => A input.1 input.2)

/-- Verification predicate for a 4-transcript IPA halving step `tr` from dimension `2 ^ (k + 1)` to
`2 ^ k` relative to generator vector `gens`. -/
@[expose] noncomputable def ipaStepTranscriptsProp (d : F.Desc) (k : ℕ)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1)))
    (tr : IPAStepTranscriptWord) : Prop :=
  ∃ (P : F.Carrier d) (round : IPARound (F.Carrier d)) (x : Fin 4 → (ZMod (F.order d))ˣ),
    Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) ∧
    tr.target = F.encode d P ∧
    tr.round = round.toWord F d ∧
    tr.challenges.length = 4 ∧
    tr.witnesses.length = 4 ∧
    (∀ j : Fin 4, (tr.challenges.getD j.val 0 : ZMod (F.order d)) = (x j).val) ∧
    (∀ j : Fin 4,
      (tr.witnesses.getD j.val ⟨[], []⟩).a.length = 2 ^ k ∧
      (tr.witnesses.getD j.val ⟨[], []⟩).b.length = 2 ^ k) ∧
    ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators gens (x j))
          (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD j.val ⟨[], []⟩)) =
        ipaFoldTarget P round (x j)

/-- Single-step 4-transcript computational soundness game for Bulletproofs IPA at dimension
`2 ^ (k n + 1)`: sample generators with `ipaSampleGensWord n d (2 ^ (k n + 1))`, run `A`, and
accept when `A` outputs four verified distinct-square folded transcripts whose `ipaExtractStepWord`
result is `.relation` (equivalently, no consistent preimage witness exists). -/
@[expose] noncomputable def ipaStepSoundGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d (2 ^ (k n + 1)))
  let tr ← ProbComp.eval (A n (d, gensWord))
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k n + 1)),
      gens.toWord F d = gensWord ∧
      F.ipaStepTranscriptsProp d (k n) gens tr ∧
      (F.ipaExtractStepWord d
        (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
        (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
        (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
        (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome)

private lemma ipaExtractStepWord_wordToWitness_tr (d : F.Desc) {k : ℕ}
    (x : Fin 4 → (ZMod (F.order d))ˣ) (tr : IPAStepTranscriptWord)
    (hch : ∀ j : Fin 4, (tr.challenges.getD j.val 0 : ZMod (F.order d)) = (x j).val)
    (hws : ∀ j : Fin 4,
      (tr.witnesses.getD j.val ⟨[], []⟩).a.length = 2 ^ k ∧
      (tr.witnesses.getD j.val ⟨[], []⟩).b.length = 2 ^ k) :
    F.ipaExtractStepWord d (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
        (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
        (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
        (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩) =
      F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 0 ⟨[], []⟩)).toWord
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 1 ⟨[], []⟩)).toWord
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 2 ⟨[], []⟩)).toWord
        (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD 3 ⟨[], []⟩)).toWord := by
  simpa using F.ipaExtractStepWord_wordToWitness d x (fun j => tr.challenges.getD j.val 0) hch
    (fun j => tr.witnesses.getD j.val ⟨[], []⟩) hws

/-- On valid verified transcripts `(P, round, x, w')`, `ipaExtractStepWord` returns `.relation`
if and only if no common witness `w` for `P` folds to every `w' j`. -/
theorem ipaStepSound_relation_iff_not_exists_witness (d : F.Desc) {k : ℕ}
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k + 1)))
    (P : F.Carrier d) (round : IPARound (F.Carrier d)) (x : Fin 4 → (ZMod (F.order d))ˣ)
    (hx : Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2))
    (tr : IPAStepTranscriptWord)
    (hch : ∀ j : Fin 4, (tr.challenges.getD j.val 0 : ZMod (F.order d)) = (x j).val)
    (hws : ∀ j : Fin 4,
      (tr.witnesses.getD j.val ⟨[], []⟩).a.length = 2 ^ k ∧
      (tr.witnesses.getD j.val ⟨[], []⟩).b.length = 2 ^ k)
    (hver : ∀ j : Fin 4,
      ipaCommit (ipaFoldGenerators gens (x j))
          (wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD j.val ⟨[], []⟩)) =
        ipaFoldTarget P round (x j)) :
    (F.ipaExtractStepWord d
        (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
        (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
        (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
        (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome = true ↔
      ¬ ∃ w : IPAWitness (ZMod (F.order d)) (2 ^ (k + 1)),
        ipaCommit gens w = P ∧
        ∀ j : Fin 4,
          wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD j.val ⟨[], []⟩) =
            ipaFoldWitness w (x j) := by
  rw [F.ipaExtractStepWord_wordToWitness_tr d x tr hch hws]
  constructor
  · rintro hrel ⟨w, _, hw⟩
    have hfw := F.ipaExtractStepWord_of_foldWitness d x hx w
      (fun j => wordToWitness (F.order d) (2 ^ k) (tr.witnesses.getD j.val ⟨[], []⟩)) hw
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hfw
    rw [show (3 : Fin 4).val = 3 from rfl] at hfw
    rw [hfw] at hrel
    simp [IPAExtractResultWord.relation?] at hrel
  · intro hno
    cases hext : F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val
        (x 3).val.val _ _ _ _ with
    | witness wWord =>
      obtain ⟨w, _, hP, hw⟩ :=
        F.ipaExtractStepWord_witness_spec d gens P round x hx _ hver hext
      exact absurd ⟨w, hP, hw⟩ hno
    | relation relWord =>
      simp [IPAExtractResultWord.relation?]

/-- Run `ipaExtractStepWord` on the four challenges and four witnesses stored in `tr`. -/
private def trExtractWord (d : F.Desc) (tr : IPAStepTranscriptWord) : IPAExtractResultWord :=
  F.ipaExtractStepWord d
    (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
    (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
    (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
    (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)

/-- Extract the optional linear-relation decomposition word from `tr`. -/
private def ipaStepRelWord? (d : F.Desc) (tr : IPAStepTranscriptWord) :
    Option IPABasisDecompWord :=
  (F.trExtractWord d tr).relation?

attribute [local fun_prop] PrimeOrderGroupFamily.computableInPolyTime_ipaExtractStepWord

@[local fun_prop]
private lemma computableInPolyTime_tr_extractStepWord {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {tr : α → IPAStepTranscriptWord}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (htr : ComputableInPolyTime tr enc encIPAStepTranscriptWord) :
    ComputableInPolyTime (fun a => F.trExtractWord (d a) (tr a))
      enc encIPAExtractResultWord := by
  realize_ppt [trExtractWord]

/-- Lift a single-step 4-transcript IPA adversary `A` to a `VectorRelAdversary` on
`2 * 2 ^ (k n + 1) + 1` generators. -/
private noncomputable def ipaStepToVectorRelAdversary (k : ℕ → ℕ) (A : F.IPAStepAdversary) :
    F.VectorRelAdversary := fun n input => do
  let gw := ipaGensFromList (2 ^ (k n + 1)) input.2
  let tr ← A n (input.1, gw)
  return (F.ipaStepRelWord? input.1 tr).elim ⟨0, []⟩ ipaDecompWordToVectorRel

private theorem isPPTOn_ipaStepToVectorRelAdversary {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    (F.ipaStepToVectorRelAdversary k A).IsPPT := by
  have hlen : ComputableInPolyTime (fun n => 2 ^ (k n + 1)) encUnary encUnary :=
    (by polytime : ComputableInPolyTime (fun n => 2 * 2 ^ k n) encUnary encUnary).of_enc_eq fun n =>
      by rw [Nat.pow_succ, Nat.mul_comm]
  have _ : IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAStepTranscriptWord
      (fun input => A input.1 input.2) := hA
  realize_ppt [VectorRelAdversary.IsPPT, ipaStepToVectorRelAdversary, ipaGensFromList,
    ipaStepRelWord?, ipaDecompWordToVectorRel]

/-- Discrete-logarithm adversary constructed from a single-step IPA adversary `A`: embeds `h` via
`(c, β)` into `2 * 2 ^ (k n + 1) + 1` IPA generators using `vectorRelationToDLAdversary` and, when
`A` causes `ipaExtractStepWord` to output `.relation relWord`, solves the linear equation
`(c ⋅ relWord) * α + (β ⋅ relWord) = 0`. -/
noncomputable def ipaStepToDLAdversary (k : ℕ → ℕ) (A : F.IPAStepAdversary)
    (n : ℕ) (input : F.Desc × List Bool) : ProbComp (List Bool) :=
  F.vectorRelationToDLAdversary (fun n => 2 * 2 ^ (k n + 1) + 1)
    (F.ipaStepToVectorRelAdversary k A) n input

private lemma computableInPolyTime_ipaVecLen {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary) :
    ComputableInPolyTime (fun n => 2 * 2 ^ (k n + 1) + 1) encUnary encUnary := by
  have hk1 : ComputableInPolyTime (fun n => 2 ^ (k n + 1)) encUnary encUnary :=
    (by polytime : ComputableInPolyTime (fun n => 2 * 2 ^ k n) encUnary encUnary).of_enc_eq
      fun n => by rw [Nat.pow_succ, Nat.mul_comm]
  polytime

/-- `ipaStepToDLAdversary k A` is uniform strict PPT whenever `A` is uniform strict PPT and
`n ↦ 2 ^ (k n)` is computable in unary polynomial time. -/
theorem isPPTOn_ipaStepToDLAdversary {k : ℕ → ℕ}
    (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) encBits
      (fun input => F.ipaStepToDLAdversary k A input.1 input.2) :=
  F.isPPTOn_vectorRelationToDLAdversary (computableInPolyTime_ipaVecLen hk)
    (F.isPPTOn_ipaStepToVectorRelAdversary hk hA)

/-- Distributional form of `ipaStepToDLAdversary` expressed directly via public word extraction so
downstream finite-control reductions can lift through `vectorRelationToDLAdversary`. -/
theorem eval_ipaStepToDLAdversary (k : ℕ → ℕ) (A : F.IPAStepAdversary)
    (n : ℕ) (input : F.Desc × List Bool) :
    ProbComp.eval (F.ipaStepToDLAdversary k A n input) =
      ProbComp.eval (F.vectorRelationToDLAdversary (fun n => 2 * 2 ^ (k n + 1) + 1)
        (fun n inp => do
          let gw := ipaGensFromList (2 ^ (k n + 1)) inp.2
          let tr ← A n (inp.1, gw)
          return (F.ipaExtractStepWord inp.1
            (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
            (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
            (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
            (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.elim
            ⟨0, []⟩ fun rel => ⟨0, rel.a ++ rel.b ++ [rel.z]⟩)
        n input) := by
  unfold ipaStepToDLAdversary ipaStepToVectorRelAdversary ipaStepRelWord? trExtractWord
    ipaDecompWordToVectorRel
  rfl

private theorem ipaStepSoundGame_le_vectorRelationGame (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n : ℕ) :
    Game.succProbability (F.ipaStepSoundGame setup k A n) ≤
      Game.succProbability (F.vectorRelationGame setup (fun n => 2 * 2 ^ (k n + 1) + 1)
        (F.ipaStepToVectorRelAdversary k A) n) := by
  classical
  refine ENNReal.coe_le_coe.mp ?_
  simp only [Game.coe_succProbability_ennreal, ipaStepSoundGame, vectorRelationGame,
    ipaStepToVectorRelAdversary, F.eval_ipaSampleGensWord, pmf_norm]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun d _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun gw hgw =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun tr _ => ?_
  by_cases hwin : ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) (2 ^ (k n + 1)),
      gens.toWord F d = ipaGensFromList (2 ^ (k n + 1)) gw ∧
      F.ipaStepTranscriptsProp d (k n) gens tr ∧ (F.trExtractWord d tr).relation?.isSome
  · obtain ⟨gens, hgens, ⟨P, rnd, x, hx, _, _, _, _, hch, hws, hver⟩, hrel⟩ := hwin
    obtain ⟨v, rfl⟩ := F.mem_support_vectorSampleGensWord n d (2 * 2 ^ (k n + 1) + 1) hgw
    obtain rfl : gens = F.ipaGensOfVec d (2 ^ (k n + 1)) v := F.toWord_injective d _
      (hgens.trans (F.ipaGensFromList_ofFn d _ v))
    cases hext : F.trExtractWord d tr with
    | witness _ => simp [hext, IPAExtractResultWord.relation?] at hrel
    | relation relWord =>
      obtain ⟨rel, rfl⟩ := F.ipaExtractStepWord_relation_spec d _ P rnd x hx _ hver
        ((F.ipaExtractStepWord_wordToWitness_tr d x tr hch hws).symm.trans hext)
      exact (PMF.coe_le_one _ true).trans_eq (by
        rw [decide_eq_true ⟨v, rfl, by
          simpa [ipaStepRelWord?, hext, IPAExtractResultWord.relation?] using
            F.isVectorRelation_ipaDecompWordToVectorRel d (2 ^ (k n + 1)) v rfl⟩,
        PMF.pure_apply_self])
  · simp only [trExtractWord] at hwin
    simp only [decide_eq_false hwin, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_le]

/-- Concrete single-step 4-transcript computational soundness bound: `succProbability` of
`ipaStepSoundGame setup k A n` is at most the discrete-log success probability of
`ipaStepToDLAdversary k A` plus `1 / m + 3 * (2 * 2 ^ (k n + 1) + 1) / 2 ^ n` whenever every
supported group at `n` has order at least `m > 0`. -/
theorem succProbability_ipaStepSoundGame_le (setup : ℕ → PMF F.Desc) (k : ℕ → ℕ)
    (A : F.IPAStepAdversary) (n m : ℕ) (hm0 : 0 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.ipaStepSoundGame setup k A n) : ℝ) ≤
      Game.succProbability (F.discreteLogGame setup (F.ipaStepToDLAdversary k A) n) +
        1 / m + 3 * (2 * 2 ^ (k n + 1) + 1 : ℝ) / 2 ^ n := by
  have h1 : (Game.succProbability (F.ipaStepSoundGame setup k A n) : ℝ) ≤
      Game.succProbability (F.vectorRelationGame setup (fun n => 2 * 2 ^ (k n + 1) + 1)
        (F.ipaStepToVectorRelAdversary k A) n) :=
    NNReal.coe_le_coe.mpr (F.ipaStepSoundGame_le_vectorRelationGame setup k A n)
  have h2 := F.succProbability_vectorRelationGame_le setup (fun n => 2 * 2 ^ (k n + 1) + 1)
    (F.ipaStepToVectorRelAdversary k A) n m hm0 hm
  rw [show F.ipaStepToDLAdversary k A =
    F.vectorRelationToDLAdversary (fun n => 2 * 2 ^ (k n + 1) + 1)
      (F.ipaStepToVectorRelAdversary k A) from rfl]
  simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
    h1.trans h2

/-- **Single-step 4-transcript soundness under `DiscreteLog`**: when `n ↦ 2 ^ (k n)` is
computable in unary polynomial time, every uniform strict PPT adversary succeeds in
`ipaStepSoundGame` with negligible probability under `F.DiscreteLog setup`. -/
theorem DiscreteLog.negligible_ipaStepSoundGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {k : ℕ → ℕ} (hk : ComputableInPolyTime (fun n => 2 ^ k n) encUnary encUnary)
    {A : F.IPAStepAdversary} (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.ipaStepSoundGame setup k A n) := by
  have hneg := hDL.negligible_vectorRelationGame (computableInPolyTime_ipaVecLen hk)
    (F.isPPTOn_ipaStepToVectorRelAdversary hk hA)
  negligible using fun n =>
    NNReal.coe_le_coe.mpr (F.ipaStepSoundGame_le_vectorRelationGame setup k A n)

end StepSoundness

section Round1TreeForking

variable (F : PrimeOrderGroupFamily)

/-- Two-stage malicious prover for the 1-round (`2 → 1`) Bulletproofs IPA protocol: `commit` sends
the claimed commitment word `P`, cross-terms `(L, R)`, and prover state, and `respond` answers a
scalar challenge with a length-`1` folded witness. -/
structure IPARound1Prover where
  /-- First-stage commitment `P`, cross-terms `(L, R)`, and saved state. -/
  commit : ℕ → F.Desc × IPAGensWord → ProbComp (List Bool × IPARoundWord × List Bool)
  /-- Second-stage response on saved state and challenge. -/
  respond : ℕ → F.Desc × IPAGensWord → List Bool → ℕ → ProbComp IPAWitnessWord

/-- Uniform strict PPT predicate for a 1-round malicious IPA prover. -/
@[expose] def IPARound1Prover.IsPPT {F : PrimeOrderGroupFamily} (P : F.IPARound1Prover) : Prop :=
  IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord))
    (encProd encBits (encProd encIPARoundWord encBits)) (fun input => P.commit input.1 input.2) ∧
  IsPPTOn (encProd (encProd encUnary (encProd F.encDesc encIPAGensWord))
      (encProd encBits encNat))
    encIPAWitnessWord (fun input => P.respond input.1.1 input.1.2 input.2.1 input.2.2)

/-- Verification predicate asserting a valid 1-round (`2 → 1`) IPA opening transcript
`(targetWord, roundWord, x, wWord)` relative to length-`2` generator vector `gens`. -/
@[expose] noncomputable def ipaRound1AcceptProp (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (targetWord : List Bool) (roundWord : IPARoundWord)
    (x : (ZMod (F.order d))ˣ) (wWord : IPAWitnessWord) : Prop :=
  ∃ (target : F.Carrier d) (round : IPARound (F.Carrier d)),
    targetWord = F.encode d target ∧
    roundWord = round.toWord F d ∧
    wWord.a.length = 1 ∧
    wWord.b.length = 1 ∧
    ipaCommit (ipaFoldGenerators (k := 0) gens x) (wordToWitness (F.order d) 1 wWord) =
      ipaFoldTarget target round x

/-- A raw 1-round transcript `(targetWord, roundWord, x, wWord)` satisfies the soundness
acceptance predicate `ipaRound1AcceptProp` if and only if `wWord` has length-`1` halves and the
membership-checked word verifier `ipaVerifyWord` accepts it. -/
theorem ipaRound1AcceptProp_iff_ipaVerifyWord (cm : CanonicalElemMembership F) (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (targetWord : List Bool) (roundWord : IPARoundWord)
    (x : (ZMod (F.order d))ˣ) (wWord : IPAWitnessWord) :
    F.ipaRound1AcceptProp d gens targetWord roundWord x wWord ↔
      wWord.a.length = 1 ∧ wWord.b.length = 1 ∧
      F.ipaVerifyWord cm d (gens.toWord F d) targetWord [x.val.val]
        ⟨[roundWord], wWord.a.getD 0 0 % F.order d, wWord.b.getD 0 0 % F.order d⟩ = true := by
  have hch : (List.ofFn fun i : Fin 1 => ((![x] i).val.val)) = [x.val.val] := rfl
  rw [← hch, F.ipaVerifyWord_eq_true_iff cm d (k := 1) gens targetWord ![x]]
  let w1 := wordToWitness (F.order d) 1 wWord
  have hvalA : wWord.a.getD 0 0 % F.order d = (w1.a 0).val := by
    simp [w1, wordToWitness, ZMod.val_natCast]
  have hvalB : wWord.b.getD 0 0 % F.order d = (w1.b 0).val := by
    simp [w1, wordToWitness, ZMod.val_natCast]
  constructor
  · rintro ⟨target, round, hT, hR, ha, hb, hEq⟩
    let pf : IPAProof (ZMod (F.order d)) (F.Carrier d) 1 := ⟨fun _ => round, w1.a 0, w1.b 0⟩
    refine ⟨ha, hb, target, pf, hT, IPAProofWord.ext ?_ hvalA hvalB, ?_⟩
    · simp [pf, IPAProof.toWord, hR]
    · have hw : (⟨fun _ => pf.finalA, fun _ => pf.finalB⟩ : IPAWitness (ZMod (F.order d)) 1) =
          w1 := by
        ext i <;> fin_cases i <;> rfl
      simp only [ipaVerify, decide_eq_true_eq, hw]
      exact hEq
  · rintro ⟨ha, hb, target, pf, hT, hpf, hv⟩
    have hR : roundWord = (pf.rounds 0).toWord F d := by
      simpa [IPAProof.toWord] using congrArg IPAProofWord.rounds hpf
    have hA : pf.finalA = w1.a 0 :=
      ZMod.val_injective _ ((congrArg IPAProofWord.finalA hpf).symm.trans hvalA)
    have hB : pf.finalB = w1.b 0 :=
      ZMod.val_injective _ ((congrArg IPAProofWord.finalB hpf).symm.trans hvalB)
    have hw : (⟨fun _ => pf.finalA, fun _ => pf.finalB⟩ : IPAWitness (ZMod (F.order d)) 1) =
        w1 := by
      ext i <;> fin_cases i <;> assumption
    simp only [ipaVerify, decide_eq_true_eq, hw] at hv
    exact ⟨target, pf.rounds 0, hT, hR, ha, hb, hv⟩

/-- 1-round (`2 → 1`) interactive acceptance game: sample generators via `ipaSampleGensWord n d 2`,
run `P.commit`, draw a uniform nonzero challenge `x`, run `P.respond`, and accept under
`ipaRound1AcceptProp`. -/
@[expose] noncomputable def ipaRound1AcceptGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let (targetWord, roundWord, st) ← ProbComp.eval (P.commit n (d, gensWord))
  let x ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let wWord ← ProbComp.eval (P.respond n (d, gensWord) st x.val.val)
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gensWord ∧
      F.ipaRound1AcceptProp d gens targetWord roundWord x wWord)

/-- On any group family equipped with `cm : CanonicalElemMembership F`, `ipaRound1AcceptGame`
agrees identically with running the executable membership-checked word verifier `ipaVerifyWord cm`
directly on the prover's raw word outputs. -/
theorem ipaRound1AcceptGame_eq_ipaVerifyWord (cm : CanonicalElemMembership F)
    (setup : ℕ → PMF F.Desc) (P : F.IPARound1Prover) (n : ℕ) :
    F.ipaRound1AcceptGame setup P n = do
      let d ← setup n
      let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
      let (targetWord, roundWord, st) ← ProbComp.eval (P.commit n (d, gensWord))
      let x ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
      let wWord ← ProbComp.eval (P.respond n (d, gensWord) st x.val.val)
      return decide (wWord.a.length = 1 ∧ wWord.b.length = 1) &&
        F.ipaVerifyWord cm d gensWord targetWord [x.val.val]
          ⟨[roundWord], wWord.a.getD 0 0 % F.order d, wWord.b.getD 0 0 % F.order d⟩ := by
  refine PMF.bind_congr_on_support _ _ _ fun d _ =>
    PMF.bind_congr_on_support _ _ _ fun gensWord hgw => ?_
  obtain ⟨gens, rfl⟩ := F.mem_support_ipaSampleGensWord n d 2 hgw
  refine PMF.bind_congr_on_support _ _ _ fun ⟨targetWord, roundWord, st⟩ _ =>
    PMF.bind_congr_on_support _ _ _ fun x _ =>
      PMF.bind_congr_on_support _ _ _ fun wWord _ => ?_
  congr 1
  have hiff : (∃ g : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      g.toWord F d = gens.toWord F d ∧
      F.ipaRound1AcceptProp d g targetWord roundWord x wWord) ↔
      (wWord.a.length = 1 ∧ wWord.b.length = 1) ∧
        F.ipaVerifyWord cm d (gens.toWord F d) targetWord [x.val.val]
          ⟨[roundWord], wWord.a.getD 0 0 % F.order d, wWord.b.getD 0 0 % F.order d⟩ = true := by
    constructor
    · rintro ⟨g, hg, hacc⟩
      rw [F.toWord_injective d 2 hg] at hacc
      obtain ⟨ha, hb, hv⟩ := (F.ipaRound1AcceptProp_iff_ipaVerifyWord cm d gens targetWord roundWord
        x wWord).mp hacc
      exact ⟨⟨ha, hb⟩, hv⟩
    · rintro ⟨⟨ha, hb⟩, hv⟩
      exact ⟨gens, rfl, (F.ipaRound1AcceptProp_iff_ipaVerifyWord cm d gens targetWord roundWord
        x wWord).mpr ⟨ha, hb, hv⟩⟩
  rw [Bool.eq_iff_iff]
  simpa only [decide_eq_true_eq, Bool.and_eq_true] using hiff

/-- Single-step adversary obtained from a 1-round prover `P` by running `P.commit` once and
forking `P.respond` across four canonicalized fair-coin nonzero challenges sampled with
`F.sampleNonzeroExp`. -/
@[expose] noncomputable def proverToStepAdversary (P : F.IPARound1Prover) : F.IPAStepAdversary :=
  fun n input => do
    let (targetWord, roundWord, st) ← P.commit n input
    let xs ← OracleComp.replicate 4 (F.sampleNonzeroExp n input.1)
    let q := F.order input.1
    let x0 := xs.getD 0 0 % q
    let x1 := xs.getD 1 0 % q
    let x2 := xs.getD 2 0 % q
    let x3 := xs.getD 3 0 % q
    let w0 ← P.respond n input st x0
    let w1 ← P.respond n input st x1
    let w2 ← P.respond n input st x2
    let w3 ← P.respond n input st x3
    return ⟨targetWord, roundWord, [x0, x1, x2, x3], [w0, w1, w2, w3]⟩

/-- `proverToStepAdversary P` is uniform strict PPT whenever `P` is. -/
theorem isPPTOn_proverToStepAdversary {P : F.IPARound1Prover} (hP : P.IsPPT) :
    (F.proverToStepAdversary P).IsPPT := by
  have _ := hP.1
  have _ := hP.2
  realize_ppt [IPAStepAdversary.IsPPT, proverToStepAdversary]

/-- 4-transcript tree-forking witness extractor for a 1-round (`2 → 1`) IPA prover: forks `P`
across four fair-coin challenges, checks `allFourSquaresDistinct`, and returns
`some (targetWord, wWord)` when `ipaExtractStepWord` outputs `.witness wWord`. -/
noncomputable def ipaTreeExtract (P : F.IPARound1Prover) (n : ℕ)
    (input : F.Desc × IPAGensWord) : ProbComp (Option (List Bool × IPAWitnessWord)) := do
  let tr ← F.proverToStepAdversary P n input
  return if allFourSquaresDistinct (F.order input.1) tr.challenges then
    (F.ipaExtractStepWord input.1
      (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
      (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
      (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
      (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).witness?.map
      (fun wWord => (tr.target, wWord))
  else none

/-- `ipaTreeExtract P` is uniform strict PPT whenever `P` is. -/
theorem isPPTOn_ipaTreeExtract {P : F.IPARound1Prover} (hP : P.IsPPT) :
    IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord))
      (encSilentOption (encProd encBits encIPAWitnessWord))
      (fun input => F.ipaTreeExtract P input.1 input.2) := by
  have _ : IsPPTOn (encProd encUnary (encProd F.encDesc encIPAGensWord))
      encIPAStepTranscriptWord (fun input => F.proverToStepAdversary P input.1 input.2) :=
    F.isPPTOn_proverToStepAdversary hP
  have _ := F.computableInPolyTime_ipaExtractStepWord
    (enc := encProd (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAStepTranscriptWord)
    (d := fun p => p.1.2.1)
    (x0 := fun p => p.2.challenges.getD 0 0) (x1 := fun p => p.2.challenges.getD 1 0)
    (x2 := fun p => p.2.challenges.getD 2 0) (x3 := fun p => p.2.challenges.getD 3 0)
    (w0 := fun p => p.2.witnesses.getD 0 ⟨[], []⟩) (w1 := fun p => p.2.witnesses.getD 1 ⟨[], []⟩)
    (w2 := fun p => p.2.witnesses.getD 2 ⟨[], []⟩) (w3 := fun p => p.2.witnesses.getD 3 ⟨[], []⟩)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
    (by realize_ppt) (by realize_ppt) (by realize_ppt) (by realize_ppt)
  realize_ppt [ipaTreeExtract, allFourSquaresDistinct]

/-- Every non-`none` output of `F.ipaTreeExtract P n (d, gw)` witnesses four units in
`ZMod (F.order d)` with pairwise distinct squares. -/
theorem exists_four_distinct_sq_of_mem_support_ipaTreeExtract (P : F.IPARound1Prover)
    (n : ℕ) (d : F.Desc) (gw : IPAGensWord) {out : List Bool × IPAWitnessWord}
    (hout : some out ∈ (ProbComp.eval (F.ipaTreeExtract P n (d, gw))).support) :
    ∃ x : Fin 4 → (ZMod (F.order d))ˣ, Pairwise (fun i j => (x i).val ^ 2 ≠ (x j).val ^ 2) := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  simp only [ipaTreeExtract] at hout
  supp_cases hout with ⟨tr, -, htr⟩
  split_ifs at htr with hv
  obtain ⟨x, -, hx⟩ := exists_units_of_allFourSquaresDistinct hv
  exact ⟨x, hx⟩

/-- Extraction success game for `ipaTreeExtract`: runs `ipaTreeExtract P` on fresh length-`2`
generators and accepts when it returns `some (targetWord, wWord)` encoding a valid opening `w` for
`target`. -/
@[expose] noncomputable def ipaTreeExtractSuccGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let res ← ProbComp.eval (F.ipaTreeExtract P n (d, gensWord))
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gensWord ∧
      ∃ (targetWord : List Bool) (wWord : IPAWitnessWord),
        res = some (targetWord, wWord) ∧
        ∃ (target : F.Carrier d) (w : IPAWitness (ZMod (F.order d)) 2),
          F.encode d target = targetWord ∧ w.toWord = wWord ∧ ipaCommit gens w = target)

/-- Tree-extraction failure game for `ipaTreeExtract`: runs `proverToStepAdversary P` on fresh
length-`2` generators and accepts when all four forked transcripts pass verification with valid
distinct-square challenges yet `ipaExtractStepWord` returns `.relation` instead of a valid
witness. -/
@[expose] noncomputable def ipaTreeExtractFailGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let tr ← ProbComp.eval (F.proverToStepAdversary P n (d, gensWord))
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gensWord ∧
      F.ipaStepTranscriptsProp d 0 gens tr ∧
      (F.ipaExtractStepWord d
        (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
        (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
        (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
        (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).relation?.isSome)

/-- `ipaTreeExtractFailGame` is definitionally `ipaStepSoundGame` played by
`proverToStepAdversary P` at depth `0` (vector length `2`). -/
theorem ipaTreeExtractFailGame_eq_ipaStepSoundGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) :
    F.ipaTreeExtractFailGame setup P n =
      F.ipaStepSoundGame setup (fun _ => 0) (F.proverToStepAdversary P) n := by
  rfl

/-- **1-round tree-extraction failure negligibility under `DiscreteLog`**: any uniform strict PPT
1-round prover causes `ipaTreeExtractFailGame` with negligible probability under
`F.DiscreteLog setup`. -/
theorem DiscreteLog.negligible_ipaTreeExtractFailGame {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    Negligible fun n => Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
  simp_rw [F.ipaTreeExtractFailGame_eq_ipaStepSoundGame]
  exact hDL.negligible_ipaStepSoundGame (k := fun _ => 0) (.const 1)
    (F.isPPTOn_proverToStepAdversary hP)

private noncomputable def forkIdealGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let (targetWord, roundWord, st) ← ProbComp.eval (P.commit n (d, gensWord))
  let x0 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let x1 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let x2 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let x3 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let w0 ← ProbComp.eval (P.respond n (d, gensWord) st x0.val.val)
  let w1 ← ProbComp.eval (P.respond n (d, gensWord) st x1.val.val)
  let w2 ← ProbComp.eval (P.respond n (d, gensWord) st x2.val.val)
  let w3 ← ProbComp.eval (P.respond n (d, gensWord) st x3.val.val)
  let xs : Fin 4 → (ZMod (F.order d))ˣ := ![x0, x1, x2, x3]
  let ws : Fin 4 → IPAWitnessWord := ![w0, w1, w2, w3]
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gensWord ∧
      Pairwise (fun i j => (xs i).val ^ 2 ≠ (xs j).val ^ 2) ∧
      ∀ j : Fin 4, F.ipaRound1AcceptProp d gens targetWord roundWord (xs j) (ws j))

private noncomputable def forkAllAcceptGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let (targetWord, roundWord, st) ← ProbComp.eval (P.commit n (d, gensWord))
  let x0 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let x1 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let x2 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let x3 ← PMF.uniformOfFintype (ZMod (F.order d))ˣ
  let w0 ← ProbComp.eval (P.respond n (d, gensWord) st x0.val.val)
  let w1 ← ProbComp.eval (P.respond n (d, gensWord) st x1.val.val)
  let w2 ← ProbComp.eval (P.respond n (d, gensWord) st x2.val.val)
  let w3 ← ProbComp.eval (P.respond n (d, gensWord) st x3.val.val)
  let xs : Fin 4 → (ZMod (F.order d))ˣ := ![x0, x1, x2, x3]
  let ws : Fin 4 → IPAWitnessWord := ![w0, w1, w2, w3]
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gensWord ∧
      ∀ j : Fin 4, F.ipaRound1AcceptProp d gens targetWord roundWord (xs j) (ws j))

private noncomputable def forkProbGame (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) : Game := do
  let d ← setup n
  let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
  let tr ← ProbComp.eval (F.proverToStepAdversary P n (d, gensWord))
  return open Classical in
    decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gensWord ∧ F.ipaStepTranscriptsProp d 0 gens tr)

private lemma tsum_pmf_prod4 {α : Type*} (μ0 μ1 μ2 μ3 : PMF α) (f0 f1 f2 f3 : α → ℝ≥0∞) :
    (∑' x0, μ0 x0 * ∑' x1, μ1 x1 * ∑' x2, μ2 x2 * ∑' x3, μ3 x3 *
        (f0 x0 * f1 x1 * f2 x2 * f3 x3)) =
      (∑' x0, μ0 x0 * f0 x0) * (∑' x1, μ1 x1 * f1 x1) *
        (∑' x2, μ2 x2 * f2 x2) * (∑' x3, μ3 x3 * f3 x3) := by
  have pullL (μ : PMF α) (c : ℝ≥0∞) (f : α → ℝ≥0∞) :
      (∑' x, μ x * (c * f x)) = c * ∑' x, μ x * f x := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun x => by ring
  have pullR (μ : PMF α) (f : α → ℝ≥0∞) (c : ℝ≥0∞) :
      (∑' x, μ x * (f x * c)) = (∑' x, μ x * f x) * c := by
    rw [← ENNReal.tsum_mul_right]; exact tsum_congr fun x => by ring
  simp_rw [pullL μ3 _ f3, mul_assoc (f0 _ * f1 _), pullL μ2, pullR μ2 f2,
    mul_assoc (f0 _), pullL μ1, pullR μ1 f1, mul_assoc, pullR μ0 f0]

private lemma forkAllAccept_point_split
    (s : F.Desc × IPAGensWord × List Bool × IPARoundWord × List Bool)
    (x0 x1 x2 x3 : (ZMod (F.order s.1))ˣ) (w0 w1 w2 w3 : IPAWitnessWord) :
    let p (x : (ZMod (F.order s.1))ˣ) (w : IPAWitnessWord) : ℝ≥0∞ := open Classical in
      PMF.pure (decide (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
        gens.toWord F s.1 = s.2.1 ∧ F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1 x w)) true
    (PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
      gens.toWord F s.1 = s.2.1 ∧
      ∀ j : Fin 4, F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1 (![x0, x1, x2, x3] j)
        (![w0, w1, w2, w3] j)))) true =
      p x0 w0 * p x1 w1 * p x2 w2 * p x3 w3 := by
  classical
  intro p
  have heq : (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
        gens.toWord F s.1 = s.2.1 ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1 (![x0, x1, x2, x3] j)
          (![w0, w1, w2, w3] j)) ↔
      (∃ g0, g0.toWord F s.1 = s.2.1 ∧ F.ipaRound1AcceptProp s.1 g0 s.2.2.1 s.2.2.2.1 x0 w0) ∧
      (∃ g1, g1.toWord F s.1 = s.2.1 ∧ F.ipaRound1AcceptProp s.1 g1 s.2.2.1 s.2.2.2.1 x1 w1) ∧
      (∃ g2, g2.toWord F s.1 = s.2.1 ∧ F.ipaRound1AcceptProp s.1 g2 s.2.2.1 s.2.2.2.1 x2 w2) ∧
      (∃ g3, g3.toWord F s.1 = s.2.1 ∧ F.ipaRound1AcceptProp s.1 g3 s.2.2.1 s.2.2.2.1 x3 w3) := by
    constructor
    · rintro ⟨g0, hg0, hall⟩; exact ⟨⟨g0, hg0, hall 0⟩, ⟨g0, hg0, hall 1⟩, ⟨g0, hg0, hall 2⟩,
        ⟨g0, hg0, hall 3⟩⟩
    · rintro ⟨⟨g0, hg0, h0⟩, ⟨g1, hg1, h1'⟩, ⟨g2, hg2, h2'⟩, ⟨g3, hg3, h3'⟩⟩
      refine ⟨g0, hg0, fun j => ?_⟩
      fin_cases j
      · exact h0
      · rwa [F.toWord_injective s.1 2 (hg1.trans hg0.symm)] at h1'
      · rwa [F.toWord_injective s.1 2 (hg2.trans hg0.symm)] at h2'
      · rwa [F.toWord_injective s.1 2 (hg3.trans hg0.symm)] at h3'
  by_cases q0 : ∃ g0, g0.toWord F s.1 = s.2.1 ∧
      F.ipaRound1AcceptProp s.1 g0 s.2.2.1 s.2.2.2.1 x0 w0 <;>
    by_cases q1 : ∃ g1, g1.toWord F s.1 = s.2.1 ∧
      F.ipaRound1AcceptProp s.1 g1 s.2.2.1 s.2.2.2.1 x1 w1 <;>
    by_cases q2 : ∃ g2, g2.toWord F s.1 = s.2.1 ∧
      F.ipaRound1AcceptProp s.1 g2 s.2.2.1 s.2.2.2.1 x2 w2 <;>
    by_cases q3 : ∃ g3, g3.toWord F s.1 = s.2.1 ∧
      F.ipaRound1AcceptProp s.1 g3 s.2.2.1 s.2.2.2.1 x3 w3 <;>
    simp [p, heq, q0, q1, q2, q3]

private theorem forkAllAccept_inner_eq_pow_four (P : F.IPARound1Prover) (n : ℕ)
    (s : F.Desc × IPAGensWord × List Bool × IPARoundWord × List Bool) :
    let acc (x : (ZMod (F.order s.1))ˣ) : Game := do
      let wWord ← ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x.val.val)
      return open Classical in decide (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
        gens.toWord F s.1 = s.2.1 ∧ F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1 x wWord)
    ((PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x0 =>
      (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x1 =>
      (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x2 =>
      (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x3 =>
      (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x0.val.val)).bind fun w0 =>
      (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x1.val.val)).bind fun w1 =>
      (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x2.val.val)).bind fun w2 =>
      (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x3.val.val)).bind fun w3 =>
      PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
        gens.toWord F s.1 = s.2.1 ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1 (![x0, x1, x2, x3] j)
          (![w0, w1, w2, w3] j)))) true =
    (((PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind acc) true) ^ 4 := by
  classical
  intro acc
  let R := fun x : (ZMod (F.order s.1))ˣ =>
    ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x.val.val)
  let p (x : (ZMod (F.order s.1))ˣ) (w : IPAWitnessWord) : ℝ≥0∞ :=
    PMF.pure (decide (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
      gens.toWord F s.1 = s.2.1 ∧ F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1 x w)) true
  let f (x : (ZMod (F.order s.1))ˣ) : ℝ≥0∞ := ∑' w, R x w * p x w
  have hw (x0 x1 x2 x3) := tsum_pmf_prod4 (R x0) (R x1) (R x2) (R x3) (p x0) (p x1) (p x2) (p x3)
  simp only [PMF.bind_apply, F.forkAllAccept_point_split s]
  dsimp only [R, p] at hw ⊢
  simp_rw [hw]
  rw [tsum_pmf_prod4 _ _ _ _ f f f f]
  have hacc : ∀ x, (acc x) true = f x := fun x => by
    simp only [acc, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, PMF.bind_apply, R, f, p]
  rw [show f = fun x => (acc x) true from funext fun x => (hacc x).symm]
  ring

private theorem pow_four_ipaRound1AcceptGame_le_forkAll (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) :
    (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
      Game.succProbability (F.forkAllAcceptGame setup P n) := by
  classical
  let fst : PMF (F.Desc × IPAGensWord × List Bool × IPARoundWord × List Bool) := do
    let d ← setup n
    let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
    let (targetWord, roundWord, st) ← ProbComp.eval (P.commit n (d, gensWord))
    return (d, gensWord, targetWord, roundWord, st)
  let acc (s : F.Desc × IPAGensWord × List Bool × IPARoundWord × List Bool)
      (x : (ZMod (F.order s.1))ˣ) : Game := do
    let wWord ← ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x.val.val)
    return decide (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
      gens.toWord F s.1 = s.2.1 ∧
      F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1 x wWord)
  let g (s : F.Desc × IPAGensWord × List Bool × IPARoundWord × List Bool) : ℝ :=
    (((PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind (acc s)) true).toReal
  have h1 : F.ipaRound1AcceptGame setup P n true =
      (fst.bind fun s => (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind (acc s)) true := by
    simp only [ipaRound1AcceptGame, fst, acc, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.bind_bind, PMF.pure_bind]
  have hfork : (F.forkAllAcceptGame setup P n true).toReal =
      ∑' s, (fst s).toReal * g s ^ 4 := by
    have hf : F.forkAllAcceptGame setup P n =
        fst.bind fun s =>
          (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x0 =>
          (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x1 =>
          (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x2 =>
          (PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind fun x3 =>
          (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x0.val.val)).bind fun w0 =>
          (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x1.val.val)).bind fun w1 =>
          (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x2.val.val)).bind fun w2 =>
          (ProbComp.eval (P.respond n (s.1, s.2.1) s.2.2.2.2 x3.val.val)).bind fun w3 =>
          PMF.pure (decide (∃ gens : IPAGens (ZMod (F.order s.1)) (F.Carrier s.1) 2,
            gens.toWord F s.1 = s.2.1 ∧
            ∀ j : Fin 4, F.ipaRound1AcceptProp s.1 gens s.2.2.1 s.2.2.2.1
              (![x0, x1, x2, x3] j) (![w0, w1, w2, w3] j))) := by
      simp only [forkAllAcceptGame, fst, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
        PMF.bind_bind, PMF.pure_bind]
    have hrew : F.forkAllAcceptGame setup P n true =
        ∑' s, fst s * ((((PMF.uniformOfFintype (ZMod (F.order s.1))ˣ).bind (acc s)) true) ^ 4) := by
      rw [hf, PMF.bind_apply]
      exact tsum_congr fun s => congrArg (fst s * ·) (F.forkAllAccept_inner_eq_pow_four P n s)
    rw [hrew, ENNReal.tsum_toReal_eq]
    · simp only [ENNReal.toReal_mul, ENNReal.toReal_pow]; rfl
    · intro s
      exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (ENNReal.pow_ne_top (PMF.apply_ne_top _ _))
  have hrhs1 : (F.ipaRound1AcceptGame setup P n true).toReal = ∑' s, (fst s).toReal * g s := by
    rw [h1, PMF.bind_apply, ENNReal.tsum_toReal_eq]
    · simp only [ENNReal.toReal_mul]; rfl
    · intro s; exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)
  simp only [Game.coe_succProbability, hrhs1, hfork]
  simpa only [pow_one] using Probability.PMF.pow_four_pow_tsum_le fst 1
    (fun _ => ENNReal.toReal_nonneg)
    fun s => ENNReal.toReal_le_of_le_ofReal zero_le_one
      ((PMF.coe_le_one _ true).trans_eq ENNReal.ofReal_one.symm)

private theorem forkAll_le_forkIdeal_inner (P : F.IPARound1Prover) (n : ℕ)
    (d : F.Desc) (gw : IPAGensWord) (targetWord : List Bool)
    (roundWord : IPARoundWord) (st : List Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x0 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x1 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x2 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x3 =>
      (ProbComp.eval (P.respond n (d, gw) st x0.val.val)).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st x1.val.val)).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st x2.val.val)).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st x3.val.val)).bind fun w3 =>
      PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp d gens targetWord roundWord (![x0, x1, x2, x3] j)
          (![w0, w1, w2, w3] j)))) true ≤
    ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x0 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x1 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x2 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x3 =>
      (ProbComp.eval (P.respond n (d, gw) st x0.val.val)).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st x1.val.val)).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st x2.val.val)).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st x3.val.val)).bind fun w3 =>
      PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧
        Pairwise (fun i j => (![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2) ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp d gens targetWord roundWord (![x0, x1, x2, x3] j)
          (![w0, w1, w2, w3] j)))) true +
    (12 : ℝ≥0∞) / ((F.order d - 1 : ℕ) : ℝ≥0∞) := by
  classical
  refine le_trans ?_ (add_le_add le_rfl (badFourPairs_units_le (F.order d)))
  refine Probability.PMF.bind_apply_le_add_on_support _ true fun x0 _ =>
    Probability.PMF.bind_apply_le_add_on_support _ true fun x1 _ =>
    Probability.PMF.bind_apply_le_add_on_support _ true fun x2 _ =>
    Probability.PMF.bind_apply_le_add_on_support _ true fun x3 _ => ?_
  have hconst1 : PMF.pure (decide (¬ Pairwise fun i j : Fin 4 =>
      ((![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2))) true =
      ((ProbComp.eval (P.respond n (d, gw) st x0.val.val)).bind fun _ =>
        (ProbComp.eval (P.respond n (d, gw) st x1.val.val)).bind fun _ =>
        (ProbComp.eval (P.respond n (d, gw) st x2.val.val)).bind fun _ =>
        (ProbComp.eval (P.respond n (d, gw) st x3.val.val)).bind fun _ =>
        PMF.pure (decide (¬ Pairwise fun i j : Fin 4 =>
          ((![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2)))) true := by
    simp [PMF.bind_const]
  rw [hconst1]
  refine Probability.PMF.bind_apply_le_add_on_support _ true fun w0 _ =>
    Probability.PMF.bind_apply_le_add_on_support _ true fun w1 _ =>
    Probability.PMF.bind_apply_le_add_on_support _ true fun w2 _ =>
    Probability.PMF.bind_apply_le_add_on_support _ true fun w3 _ => ?_
  by_cases hp : Pairwise fun i j : Fin 4 =>
      (![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2
  · simp [hp]
  · simp only [hp, false_and, and_false, exists_false, decide_false, not_false_eq_true,
      decide_true, PMF.pure_apply_self, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
    split_ifs <;> norm_num

private theorem forkAll_le_forkIdeal_add (setup : ℕ → PMF F.Desc) (P : F.IPARound1Prover)
    (n m : ℕ) (hm1 : 1 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.forkAllAcceptGame setup P n) : ℝ) ≤
      Game.succProbability (F.forkIdealGame setup P n) + 12 / ((m : ℝ) - 1) := by
  classical
  have henn : F.forkAllAcceptGame setup P n true ≤
      F.forkIdealGame setup P n true + (12 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) := by
    dsimp only [forkAllAcceptGame, forkIdealGame]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine Probability.PMF.bind_apply_le_add_const_on_support (setup n) true fun d hd =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun gw _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun p _ => ?_
    rcases p with ⟨tw, rw, st⟩
    have hm_le : (12 : ℝ≥0∞) / ((F.order d - 1 : ℕ) : ℝ≥0∞) ≤
        (12 : ℝ≥0∞) / ((m - 1 : ℕ) : ℝ≥0∞) := by
      gcongr; exact hm d hd
    exact (F.forkAll_le_forkIdeal_inner P n d gw tw rw st).trans (add_le_add le_rfl hm_le)
  have hm0 : (m - 1 : ℕ) ≠ 0 := by omega
  ennreal_to_real at henn
  simpa only [Game.coe_succProbability, Nat.cast_sub hm1.le, Nat.cast_one] using henn

private theorem forkIdeal_le_forkProb_inner (P : F.IPARound1Prover) (n : ℕ)
    (d : F.Desc) (gw : IPAGensWord) (tw : List Bool) (rw : IPARoundWord) (st : List Bool)
    (y0 y1 y2 y3 : ℕ) (h0 : (y0 : ZMod (F.order d)) ≠ 0) (h1 : (y1 : ZMod (F.order d)) ≠ 0)
    (h2 : (y2 : ZMod (F.order d)) ≠ 0) (h3 : (y3 : ZMod (F.order d)) ≠ 0) :
    let u0 := Units.mk0 (y0 : ZMod (F.order d)) h0
    let u1 := Units.mk0 (y1 : ZMod (F.order d)) h1
    let u2 := Units.mk0 (y2 : ZMod (F.order d)) h2
    let u3 := Units.mk0 (y3 : ZMod (F.order d)) h3
    ((ProbComp.eval (P.respond n (d, gw) st u0.val.val)).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st u1.val.val)).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st u2.val.val)).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st u3.val.val)).bind fun w3 =>
      PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧
        Pairwise (fun i j => (![u0, u1, u2, u3] i).val ^ 2 ≠ (![u0, u1, u2, u3] j).val ^ 2) ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp d gens tw rw (![u0, u1, u2, u3] j)
          (![w0, w1, w2, w3] j)))) true ≤
    ((ProbComp.eval (P.respond n (d, gw) st (y0 % F.order d))).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st (y1 % F.order d))).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st (y2 % F.order d))).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st (y3 % F.order d))).bind fun w3 =>
      PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧
        F.ipaStepTranscriptsProp d 0 gens
          ⟨tw, rw, [y0 % F.order d, y1 % F.order d, y2 % F.order d, y3 % F.order d],
            [w0, w1, w2, w3]⟩))) true := by
  classical
  have hval (y : ℕ) (hy : (y : ZMod (F.order d)) ≠ 0) :
      (Units.mk0 (y : ZMod (F.order d)) hy).val.val = y % F.order d := by
    simp [ZMod.val_natCast]
  simp only [hval]
  refine Probability.PMF.bind_apply_mono_on_support _ _ fun w0 _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun w1 _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun w2 _ =>
    Probability.PMF.bind_apply_mono_on_support _ _ fun w3 _ => ?_
  let u : Fin 4 → (ZMod (F.order d))ˣ :=
    ![Units.mk0 _ h0, Units.mk0 _ h1, Units.mk0 _ h2, Units.mk0 _ h3]
  by_cases hpre : ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gw ∧
      Pairwise (fun i j => (u i).val ^ 2 ≠ (u j).val ^ 2) ∧
      ∀ j : Fin 4, F.ipaRound1AcceptProp d gens tw rw (u j) (![w0, w1, w2, w3] j)
  · rw [decide_eq_true hpre, PMF.pure_apply_self]
    obtain ⟨gens, hgens, hx, hall⟩ := hpre
    obtain ⟨t0, r0, ht0, hr0, ha0, hb0, hv0⟩ := hall 0
    have injR : ∀ a b : IPARound (F.Carrier d), a.toWord F d = b.toWord F d → a = b := by
      rintro ⟨la, ra⟩ ⟨lb, rb⟩ hab
      simp only [IPARound.toWord, IPARoundWord.mk.injEq] at hab
      rw [F.encode_injective d hab.1, F.encode_injective d hab.2]
    suffices hs : F.ipaStepTranscriptsProp d 0 gens
        ⟨tw, rw, [y0 % F.order d, y1 % F.order d, y2 % F.order d, y3 % F.order d],
          [w0, w1, w2, w3]⟩ by
      rw [decide_eq_true ⟨gens, hgens, hs⟩, PMF.pure_apply_self]
    refine ⟨t0, r0, u, hx, ht0, hr0, rfl, rfl,
      (fun j => by fin_cases j <;> simp [u, ZMod.natCast_mod]),
      (fun j => by
        obtain ⟨_, _, _, _, ha, hb, _⟩ := hall j
        fin_cases j <;> exact ⟨ha, hb⟩),
      fun j => by
        obtain ⟨_, _, ht, hr, _, _, hv⟩ := hall j
        fin_cases j <;>
          rwa [F.encode_injective d (ht.symm.trans ht0), injR _ _ (hr.symm.trans hr0)] at hv⟩
  · rw [decide_eq_false hpre, PMF.pure_apply]; simp

private lemma forkIdeal_le_forkProb_step (P : F.IPARound1Prover) (n : ℕ) (d : F.Desc)
    (gw : IPAGensWord) (tw : List Bool) (rw : IPARoundWord) (st : List Bool) :
    ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x0 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x1 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x2 =>
      (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun x3 =>
      (ProbComp.eval (P.respond n (d, gw) st x0.val.val)).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st x1.val.val)).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st x2.val.val)).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st x3.val.val)).bind fun w3 =>
      PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧
        Pairwise (fun i j => (![x0, x1, x2, x3] i).val ^ 2 ≠ (![x0, x1, x2, x3] j).val ^ 2) ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp d gens tw rw (![x0, x1, x2, x3] j)
          (![w0, w1, w2, w3] j)))) true ≤
      ((ProbComp.eval (OracleComp.replicate 4 (F.sampleNonzeroExp n d))).bind fun xs =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 0 0 % F.order d))).bind fun w0 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 1 0 % F.order d))).bind fun w1 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 2 0 % F.order d))).bind fun w2 =>
        (ProbComp.eval (P.respond n (d, gw) st (xs.getD 3 0 % F.order d))).bind fun w3 =>
        PMF.pure (open Classical in decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
          gens.toWord F d = gw ∧ F.ipaStepTranscriptsProp d 0 gens
            ⟨tw, rw, [xs.getD 0 0 % F.order d, xs.getD 1 0 % F.order d,
              xs.getD 2 0 % F.order d, xs.getD 3 0 % F.order d], [w0, w1, w2, w3]⟩))) true +
      (((4 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
  classical
  let S := ProbComp.eval (F.sampleNonzeroExp n d)
  let hK (z : Fin 4 → ZMod (F.order d)) : Game :=
    if hz : ∀ i, z i ≠ 0 then
      (ProbComp.eval (P.respond n (d, gw) st (z 0).val)).bind fun w0 =>
      (ProbComp.eval (P.respond n (d, gw) st (z 1).val)).bind fun w1 =>
      (ProbComp.eval (P.respond n (d, gw) st (z 2).val)).bind fun w2 =>
      (ProbComp.eval (P.respond n (d, gw) st (z 3).val)).bind fun w3 =>
      PMF.pure (decide (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
        gens.toWord F d = gw ∧
        Pairwise (fun i j => (z i) ^ 2 ≠ (z j) ^ 2) ∧
        ∀ j : Fin 4, F.ipaRound1AcceptProp d gens tw rw (Units.mk0 (z j) (hz j))
          (![w0, w1, w2, w3] j)))
    else PMF.pure false
  have hhop := (Game.apply_true_le_of_advantage_le
    (Game.advantage_bind_le_of_closeTo ((F.closeTo_sampleNonzeroExp_units n d).iid 4).symm hK)).1
  refine le_trans (le_of_eq ?_) (hhop.trans (add_le_add ?_ (le_of_eq (by
    congr 1; simp only [Nat.cast_ofNat, mul_one_div]))))
  · rw [← Probability.PMF.bind_uniformOfFintype_fin_four, ← Probability.PMF.iid_uniformOfFintype,
      Probability.PMF.iid_map, PMF.bind_map]
    refine congrArg (· true) (Probability.PMF.bind_congr_on_support _ _ _ fun x _ => ?_)
    have hz (i) : (x i).val ≠ 0 := (x i).ne_zero
    have hmk (j) : Units.mk0 (x j).val (hz j) = x j := Units.ext rfl
    have hvec (j : Fin 4) : (![x 0, x 1, x 2, x 3] j) = x j := by fin_cases j <;> rfl
    simp only [hK, dite_eq_left_of_eq_true (eq_true hz), Function.comp_apply, hmk, hvec]
  · rw [Probability.PMF.iid_map, PMF.bind_map, ProbComp.eval_replicate_iid, PMF.bind_map]
    refine Probability.PMF.bind_apply_mono_on_support _ _ fun y hy => ?_
    have hz (i) : (y i : ZMod (F.order d)) ≠ 0 := F.natCast_ne_zero_of_mem_sampleNonzeroExp
      n d ((Probability.PMF.mem_support_iid_iff S y).mp hy i)
    have hget : (List.ofFn y).getD 0 0 = y 0 ∧ (List.ofFn y).getD 1 0 = y 1 ∧
        (List.ofFn y).getD 2 0 = y 2 ∧ (List.ofFn y).getD 3 0 = y 3 := by simp
    have hvec (j : Fin 4) : (![Units.mk0 (y 0 : ZMod (F.order d)) (hz 0),
        Units.mk0 (y 1 : ZMod (F.order d)) (hz 1), Units.mk0 (y 2 : ZMod (F.order d)) (hz 2),
        Units.mk0 (y 3 : ZMod (F.order d)) (hz 3)] j) =
        Units.mk0 (y j : ZMod (F.order d)) (hz j) := by fin_cases j <;> rfl
    simp only [hK, Function.comp_apply, dite_eq_left_of_eq_true (eq_true hz),
      hget.1, hget.2.1, hget.2.2.1, hget.2.2.2, ZMod.val_natCast]
    simpa only [Units.val_mk0, ZMod.val_natCast, hvec] using
      F.forkIdeal_le_forkProb_inner P n d gw tw rw st (y 0) (y 1) (y 2) (y 3)
        (hz 0) (hz 1) (hz 2) (hz 3)

private theorem forkIdeal_le_forkProb_add (setup : ℕ → PMF F.Desc) (P : F.IPARound1Prover)
    (n : ℕ) :
    (Game.succProbability (F.forkIdealGame setup P n) : ℝ) ≤
      Game.succProbability (F.forkProbGame setup P n) + 4 / 2 ^ n := by
  classical
  have henn : F.forkIdealGame setup P n true ≤
      F.forkProbGame setup P n true + (((4 : ℝ≥0) / 2 ^ n : ℝ≥0) : ℝ≥0∞) := by
    simp only [forkIdealGame, forkProbGame, proverToStepAdversary, pmf_norm,
      PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    refine Probability.PMF.bind_apply_le_add_const_on_support (setup n) true fun d _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun gw _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun p _ => ?_
    rcases p with ⟨tw, rw, st⟩
    exact F.forkIdeal_le_forkProb_step P n d gw tw rw st
  ennreal_to_real at henn
  simpa only [Game.coe_succProbability, NNReal.coe_div, NNReal.coe_ofNat, NNReal.coe_pow] using
    henn

private lemma forkProb_point_cases (d : F.Desc) (gw : IPAGensWord) (tr : IPAStepTranscriptWord)
    (htr : ∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
      gens.toWord F d = gw ∧ F.ipaStepTranscriptsProp d 0 gens tr) :
    (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2, gens.toWord F d = gw ∧
        ∃ (targetWord : List Bool) (wWord : IPAWitnessWord),
          (if allFourSquaresDistinct (F.order d) tr.challenges then
            (F.ipaExtractStepWord d (tr.challenges.getD 0 0) (tr.challenges.getD 1 0)
              (tr.challenges.getD 2 0) (tr.challenges.getD 3 0)
              (tr.witnesses.getD 0 ⟨[], []⟩) (tr.witnesses.getD 1 ⟨[], []⟩)
              (tr.witnesses.getD 2 ⟨[], []⟩) (tr.witnesses.getD 3 ⟨[], []⟩)).witness?.map
              (fun wWord => (tr.target, wWord))
          else none) = some (targetWord, wWord) ∧
          ∃ (target : F.Carrier d) (w : IPAWitness (ZMod (F.order d)) 2),
            F.encode d target = targetWord ∧ w.toWord = wWord ∧ ipaCommit gens w = target) ∨
      (∃ gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2, gens.toWord F d = gw ∧
        F.ipaStepTranscriptsProp d 0 gens tr ∧ (F.ipaStepRelWord? d tr).isSome) := by
  obtain ⟨gens, hgens, ⟨target, round, x, hx, htrg, hrnd, hlenC, hlenW, hch, hws, hver⟩⟩ := htr
  have hvc : allFourSquaresDistinct (F.order d) tr.challenges = true :=
    allFourSquaresDistinct_of_units x hx hlenC hch
  let w' : Fin 4 → IPAWitness (ZMod (F.order d)) (2 ^ 0) :=
    fun j => wordToWitness (F.order d) (2 ^ 0) (tr.witnesses.getD j.val ⟨[], []⟩)
  change ∀ j : Fin 4, ipaCommit (ipaFoldGenerators gens (x j)) (w' j) =
    ipaFoldTarget target round (x j) at hver
  have hrw : F.trExtractWord d tr =
      F.ipaExtractStepWord d (x 0).val.val (x 1).val.val (x 2).val.val (x 3).val.val
        (w' 0).toWord (w' 1).toWord (w' 2).toWord (w' 3).toWord :=
    F.ipaExtractStepWord_wordToWitness_tr d x tr hch hws
  cases hext : F.trExtractWord d tr with
  | witness wWord =>
    obtain ⟨w, hw, hcom, _⟩ :=
      F.ipaExtractStepWord_witness_spec d gens target round x hx w' hver (hrw.symm.trans hext)
    left; refine ⟨gens, hgens, tr.target, wWord, ?_, target, w, htrg.symm, hw, hcom⟩
    change (if allFourSquaresDistinct (F.order d) tr.challenges then
      (F.trExtractWord d tr).witness?.map (fun wWord => (tr.target, wWord)) else none) = _
    simp [hvc, hext, IPAExtractResultWord.witness?]
  | relation relWord =>
    right
    refine ⟨gens, hgens,
      ⟨target, round, x, hx, htrg, hrnd, hlenC, hlenW, hch, hws, hver⟩, ?_⟩
    simp [ipaStepRelWord?, hext, IPAExtractResultWord.relation?]

private theorem forkProb_le_succ_add_fail (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n : ℕ) :
    Game.succProbability (F.forkProbGame setup P n) ≤
      Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
  classical
  let μ : PMF (F.Desc × IPAGensWord × IPAStepTranscriptWord) := do
    let d ← setup n
    let gensWord ← ProbComp.eval (F.ipaSampleGensWord n d 2)
    let tr ← ProbComp.eval (F.proverToStepAdversary P n (d, gensWord))
    return (d, gensWord, tr)
  have hfp : F.forkProbGame setup P n = μ.bind fun p => PMF.pure (decide
      (∃ gens : IPAGens (ZMod (F.order p.1)) (F.Carrier p.1) 2,
        gens.toWord F p.1 = p.2.1 ∧ F.ipaStepTranscriptsProp p.1 0 gens p.2.2)) := by
    simp [forkProbGame, μ, pmf_norm]
  have hfail : F.ipaTreeExtractFailGame setup P n = μ.bind fun p => PMF.pure (decide
      (∃ gens : IPAGens (ZMod (F.order p.1)) (F.Carrier p.1) 2,
        gens.toWord F p.1 = p.2.1 ∧ F.ipaStepTranscriptsProp p.1 0 gens p.2.2 ∧
        (F.ipaStepRelWord? p.1 p.2.2).isSome)) := by
    simp [ipaTreeExtractFailGame, ipaStepRelWord?, trExtractWord, μ, pmf_norm]
  have hsucc : F.ipaTreeExtractSuccGame setup P n = μ.bind fun p =>
      PMF.pure (open Classical in decide
        (∃ gens : IPAGens (ZMod (F.order p.1)) (F.Carrier p.1) 2,
          gens.toWord F p.1 = p.2.1 ∧
          ∃ (targetWord : List Bool) (wWord : IPAWitnessWord),
            (if allFourSquaresDistinct (F.order p.1) p.2.2.challenges then
              (F.ipaExtractStepWord p.1 (p.2.2.challenges.getD 0 0) (p.2.2.challenges.getD 1 0)
                (p.2.2.challenges.getD 2 0) (p.2.2.challenges.getD 3 0)
                (p.2.2.witnesses.getD 0 ⟨[], []⟩) (p.2.2.witnesses.getD 1 ⟨[], []⟩)
                (p.2.2.witnesses.getD 2 ⟨[], []⟩)
                (p.2.2.witnesses.getD 3 ⟨[], []⟩)).witness?.map (fun wWord => (p.2.2.target, wWord))
            else none) = some (targetWord, wWord) ∧
            ∃ (target : F.Carrier p.1) (w : IPAWitness (ZMod (F.order p.1)) 2),
              F.encode p.1 target = targetWord ∧ w.toWord = wWord ∧
              ipaCommit gens w = target)) := by
    dsimp only [ipaTreeExtractSuccGame, ipaTreeExtract, μ]
    simp only [pmf_norm]
  rw [hfp, hsucc, hfail]
  refine Game.succProbability_bind_pure_le_add μ ?_
  rintro ⟨d, gw, tr⟩ _ htr
  simp only [decide_eq_true_eq] at htr ⊢
  exact F.forkProb_point_cases d gw tr htr

/-- **1-round (`2 → 1`) tree-forking knowledge-soundness inequality**: for any 1-round prover `P`
and any lower bound `1 < m ≤ F.order d` across `(setup n).support`, single-run acceptance `ε` and
4-fork extraction satisfy `ε^4 ≤ succProb(ipaTreeExtractSuccGame) + succProb(ipaTreeExtractFailGame)
+ 12 / (m - 1) + 4 / 2 ^ n`. -/
theorem pow_four_succProbability_ipaRound1AcceptGame_le (setup : ℕ → PMF F.Desc)
    (P : F.IPARound1Prover) (n m : ℕ) (hm1 : 1 < m)
    (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
      Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) +
        12 / ((m : ℝ) - 1) + 4 / 2 ^ n := by
  have h1 := F.pow_four_ipaRound1AcceptGame_le_forkAll setup P n
  have h2 := F.forkAll_le_forkIdeal_add setup P n m hm1 hm
  have h3 := F.forkIdeal_le_forkProb_add setup P n
  have h4 : (Game.succProbability (F.forkProbGame setup P n) : ℝ) ≤
      Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
    simpa only [NNReal.coe_add] using NNReal.coe_le_coe.mpr (F.forkProb_le_succ_add_fail setup P n)
  linarith

/-- **Asymptotic 1-round (`2 → 1`) knowledge extraction under `DiscreteLog`**: there exists a
negligible function `ν` such that `(ε_accept n) ^ 4 ≤ succProb(ipaTreeExtractSuccGame n) + ν n`
for every uniform strict PPT 1-round prover `P`. -/
theorem DiscreteLog.succProbability_ipaRound1AcceptGame_pow_four_le {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc} (hDL : F.DiscreteLog setup)
    {P : F.IPARound1Prover} (hP : P.IsPPT) :
    ∃ ν : ℕ → ℝ≥0, Negligible ν ∧ ∀ n,
      (Game.succProbability (F.ipaRound1AcceptGame setup P n) : ℝ) ^ 4 ≤
        Game.succProbability (F.ipaTreeExtractSuccGame setup P n) + ν n := by
  have hfail := hDL.negligible_ipaTreeExtractFailGame hP
  have htriv := hDL _ F.isPPTOn_dlogZeroGuesser
  let err (n : ℕ) : ℝ≥0 :=
    24 * Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) +
      (4 : ℝ≥0) / 2 ^ n
  have herr : Negligible err := by dsimp only [err]; negligible
  refine ⟨fun n => Game.succProbability (F.ipaTreeExtractFailGame setup P n) + err n,
    hfail.add herr, fun n => ?_⟩
  have h1 := F.pow_four_ipaRound1AcceptGame_le_forkAll setup P n
  have h2_enn : F.forkAllAcceptGame setup P n true ≤
      F.forkIdealGame setup P n true +
        24 * F.discreteLogGame setup F.dlogZeroGuesser n true := by
    classical
    rw [discreteLogGame_dlogZeroGuesser_eq, ← ENNReal.tsum_mul_left]
    dsimp only [forkAllAcceptGame, forkIdealGame]
    simp only [PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
    rw [PMF.bind_apply, PMF.bind_apply, ← tsum_add]
    refine tsum_le_tsum fun d => ?_
    rw [mul_left_comm 24 (setup n d), ← mul_add]
    refine mul_le_mul_of_nonneg_left
      (Probability.PMF.bind_apply_le_add_const_on_support _ true fun gw _ =>
        Probability.PMF.bind_apply_le_add_const_on_support _ true fun p _ => ?_) zero_le
    rcases p with ⟨tw, rw, st⟩
    have h2q : (2 : ℕ) ≤ F.order d := (F.prime_order d).two_le
    have hq0 : (F.order d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqm0 : ((F.order d - 1 : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hinv_le : (12 : ℝ≥0∞) / ((F.order d - 1 : ℕ) : ℝ≥0∞) ≤
        24 * (F.order d : ℝ≥0∞)⁻¹ := by
      rw [ENNReal.div_le_iff_le_mul (Or.inl hqm0) (Or.inl (ENNReal.natCast_ne_top _)),
        mul_right_comm, ← div_eq_mul_inv,
        ENNReal.le_div_iff_mul_le (Or.inl hq0) (Or.inl (ENNReal.natCast_ne_top _))]
      exact_mod_cast (by omega : 12 * F.order d ≤ 24 * (F.order d - 1))
    exact (F.forkAll_le_forkIdeal_inner P n d gw tw rw st).trans (add_le_add le_rfl hinv_le)
  have h2 : (Game.succProbability (F.forkAllAcceptGame setup P n) : ℝ) ≤
      Game.succProbability (F.forkIdealGame setup P n) +
        24 * Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) := by
    ennreal_to_real at h2_enn
    simpa only [Game.coe_succProbability] using h2_enn
  have h3 := F.forkIdeal_le_forkProb_add setup P n
  have h4 : (Game.succProbability (F.forkProbGame setup P n) : ℝ) ≤
      Game.succProbability (F.ipaTreeExtractSuccGame setup P n) +
        Game.succProbability (F.ipaTreeExtractFailGame setup P n) := by
    simpa only [NNReal.coe_add] using NNReal.coe_le_coe.mpr (F.forkProb_le_succ_add_fail setup P n)
  have herr_coe : (err n : ℝ) =
      24 * Game.succProbability (F.discreteLogGame setup F.dlogZeroGuesser n) + 4 / 2 ^ n := by
    simp only [err, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_ofNat, NNReal.coe_div,
      NNReal.coe_pow]
  rw [NNReal.coe_add, herr_coe]
  linarith

/-- Specialized word-level commitment for length-`2` generator and witness vectors `gens` and
`w`. -/
private def honestCommit2Word (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) :
    List Bool :=
  let g0 := F.encode d 0
  let a0 := w.a.getD 0 0; let a1 := w.a.getD 1 0
  let b0 := w.b.getD 0 0; let b1 := w.b.getD 1 0
  let gg0 := gens.g.getD 0 g0; let gg1 := gens.g.getD 1 g0
  let gh0 := gens.h.getD 0 g0; let gh1 := gens.h.getD 1 g0
  let gSum := F.add (d, F.add (d, g0, F.smul (d, a0, gg0)), F.smul (d, a1, gg1))
  let hSum := F.add (d, F.add (d, g0, F.smul (d, b0, gh0)), F.smul (d, b1, gh1))
  let z := (a0 * b0 + a1 * b1) % F.order d
  F.add (d, F.add (d, gSum, hSum), F.smul (d, z, gens.u))

/-- Specialized word-level 1-round cross-terms `(L, R)` for length-`2` vectors `gens` and `w`. -/
private def honestCrossTerms2Word (d : F.Desc) (gens : IPAGensWord) (w : IPAWitnessWord) :
    IPARoundWord :=
  let g0 := F.encode d 0
  let q := F.order d
  let a0 := w.a.getD 0 0; let a1 := w.a.getD 1 0
  let b0 := w.b.getD 0 0; let b1 := w.b.getD 1 0
  let gg0 := gens.g.getD 0 g0; let gg1 := gens.g.getD 1 g0
  let gh0 := gens.h.getD 0 g0; let gh1 := gens.h.getD 1 g0
  let cL := F.add (d, F.add (d, F.add (d, g0, F.smul (d, a0, gg1)),
    F.add (d, g0, F.smul (d, b1, gh0))), F.smul (d, (a0 * b1) % q, gens.u))
  let cR := F.add (d, F.add (d, F.add (d, g0, F.smul (d, a1, gg0)),
    F.add (d, g0, F.smul (d, b0, gh1))), F.smul (d, (a1 * b0) % q, gens.u))
  ⟨cL, cR⟩

private theorem honestCommit2Word_toWord (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (w : IPAWitness (ZMod (F.order d)) 2) :
    F.honestCommit2Word d (gens.toWord F d) w.toWord = F.encode d (ipaCommit gens w) := by
  simp [honestCommit2Word, IPAGens.toWord, IPAWitness.toWord, List.ofFn_succ,
    F.smul_encode, F.add_encode, ipaCommit, dotProduct, Fin.sum_univ_two]

private theorem honestCrossTerms2Word_toWord (d : F.Desc)
    (gens : IPAGens (ZMod (F.order d)) (F.Carrier d) 2)
    (w : IPAWitness (ZMod (F.order d)) 2) :
    F.honestCrossTerms2Word d (gens.toWord F d) w.toWord =
      IPARound.toWord F d (ipaCrossTerms (k := 0) gens w) := by
  simp [honestCrossTerms2Word, IPARound.toWord, IPAGens.toWord, IPAWitness.toWord,
    List.ofFn_succ, F.smul_encode, F.add_encode, ipaCrossTerms, dotProduct,
    leftHalf, rightHalf, leftIdx, rightIdx]

@[local fun_prop]
private lemma computableInPolyTime_listGetD_encode {α : Type} {enc : α ↪ List Bool}
    {d : α → F.Desc} {l : α → List (List Bool)}
    (hd : ComputableInPolyTime d enc F.encDesc)
    (hl : ComputableInPolyTime l enc (encList encBits)) (j : ℕ) :
    ComputableInPolyTime (fun a => (l a).getD j (F.encode (d a) 0)) enc encBits :=
  (ComputableInPolyTime.listHeadDWithInput
    (ComputableInPolyTime.listDropWithInput hl (.const j))
    (computableInPolyTime_encode_zero hd)).of_enc_eq fun a => by
    rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_eq_getElem?,
      List.getElem?_drop, Nat.add_zero]

/-- Honest 1-round (`2 → 1`) prover executing `honestCommit2Word`, `honestCrossTerms2Word`, and
`ipaFoldWitnessWord` on a witness oracle `witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord`. -/
noncomputable def honestRound1Prover
    (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord) : F.IPARound1Prover where
  commit n input :=
    let w := witness n input
    return (F.honestCommit2Word input.1 input.2 w,
      F.honestCrossTerms2Word input.1 input.2 w, [])
  respond n input _ x :=
    return ipaFoldWitnessWord (F.order input.1) (witness n input) x

private theorem computableInPolyTime_honestRound1Msg
    {witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord}
    (hw : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord => witness p.1 p.2)
      (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAWitnessWord) :
    ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord =>
        (F.honestCommit2Word p.2.1 p.2.2 (witness p.1 p.2),
          F.honestCrossTerms2Word p.2.1 p.2.2 (witness p.1 p.2), ([] : List Bool)))
      (encProd encUnary (encProd F.encDesc encIPAGensWord))
      (encProd encBits (encProd encIPARoundWord encBits)) := by
  let E0 := encProd encUnary (encProd F.encDesc encIPAGensWord)
  have hd : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord => p.2.1) E0 F.encDesc := by
    realize_ppt [E0]
  have hadd {x y : (ℕ × F.Desc × IPAGensWord) → List Bool}
      (hx : ComputableInPolyTime x E0 encBits) (hy : ComputableInPolyTime y E0 encBits) :=
    F.computableInPolyTime_add.comp (hd.prod (hx.prod hy))
  have hsmul {s : (ℕ × F.Desc × IPAGensWord) → ℕ} {e : (ℕ × F.Desc × IPAGensWord) → List Bool}
      (hs : ComputableInPolyTime s E0 encNat) (he : ComputableInPolyTime e E0 encBits) :=
    F.computableInPolyTime_smul.comp (hd.prod (hs.prod he))
  have hz0 : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord => F.encode p.2.1 0) E0
      encBits := by realize_ppt [E0]
  have hterm {sa sb : (ℕ × F.Desc × IPAGensWord) → ℕ}
      {eg eh : (ℕ × F.Desc × IPAGensWord) → List Bool}
      (hsa : ComputableInPolyTime sa E0 encNat) (hsb : ComputableInPolyTime sb E0 encNat)
      (heg : ComputableInPolyTime eg E0 encBits) (heh : ComputableInPolyTime eh E0 encBits) :
      ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord =>
        F.add (p.2.1, F.add (p.2.1, F.add (p.2.1, F.encode p.2.1 0, F.smul (p.2.1, sa p, eg p)),
          F.add (p.2.1, F.encode p.2.1 0, F.smul (p.2.1, sb p, eh p))),
          F.smul (p.2.1, (sa p * sb p) % F.order p.2.1, p.2.2.u))) E0 encBits :=
    hadd (hadd (hadd hz0 (hsmul hsa heg)) (hadd hz0 (hsmul hsb heh)))
      (hsmul (by realize_ppt [E0]) (by realize_ppt [E0]))
  have hc : ComputableInPolyTime
      (fun p : ℕ × F.Desc × IPAGensWord => F.honestCommit2Word p.2.1 p.2.2 (witness p.1 p.2))
      E0 encBits :=
    (hadd (hadd (hadd (hadd hz0 (hsmul (by realize_ppt [E0]) (by realize_ppt [E0])))
        (hsmul (by realize_ppt [E0]) (by realize_ppt [E0])))
      (hadd (hadd hz0 (hsmul (by realize_ppt [E0]) (by realize_ppt [E0])))
        (hsmul (by realize_ppt [E0]) (by realize_ppt [E0]))))
      (hsmul (by realize_ppt [E0]) (by realize_ppt [E0]))).of_enc_eq fun _ => rfl
  have hr : ComputableInPolyTime
      (fun p : ℕ × F.Desc × IPAGensWord => F.honestCrossTerms2Word p.2.1 p.2.2 (witness p.1 p.2))
      E0 encIPARoundWord :=
    (encIPARoundWord_mk_polyTime
      (hterm (by realize_ppt [E0]) (by realize_ppt [E0]) (by realize_ppt [E0])
        (by realize_ppt [E0]))
      (hterm (by realize_ppt [E0]) (by realize_ppt [E0]) (by realize_ppt [E0])
        (by realize_ppt [E0]))).of_enc_eq fun _ => rfl
  exact hc.prod (hr.prod (.const []))

/-- `honestRound1Prover witness` is uniform strict PPT whenever `witness` is computable in
polynomial time. -/
theorem isPPT_honestRound1Prover {witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord}
    (hw : ComputableInPolyTime (fun p : ℕ × F.Desc × IPAGensWord => witness p.1 p.2)
      (encProd encUnary (encProd F.encDesc encIPAGensWord)) encIPAWitnessWord) :
    (F.honestRound1Prover witness).IsPPT :=
  ⟨(F.computableInPolyTime_honestRound1Msg hw).isPPTOn.congr fun _ => rfl,
    by realize_ppt [honestRound1Prover]⟩

private lemma honestRound1Prover_round1Accept_succ (setup : ℕ → PMF F.Desc)
    (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord) (n : ℕ)
    (hw : ∀ d ∈ (setup n).support,
      ∀ gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support,
      ∃ w : IPAWitness (ZMod (F.order d)) 2, witness n (d, gw) = w.toWord) :
    Game.succProbability (F.ipaRound1AcceptGame setup (F.honestRound1Prover witness) n) = 1 := by
  refine ENNReal.coe_inj.mp ((Game.coe_succProbability_ennreal _).trans ?_)
  simp only [ipaRound1AcceptGame, honestRound1Prover, PMF.monad_bind_eq_bind,
    PMF.monad_pure_eq_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.bind_apply]
  have h1 : (1 : ℝ≥0∞) = ((setup n).bind fun d =>
      (ProbComp.eval (F.ipaSampleGensWord n d 2)).bind fun gw =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun _ => PMF.pure true) true := by
    simp only [PMF.bind_apply, PMF.pure_apply_self, mul_one, PMF.tsum_coe]
  rw [ENNReal.coe_one, h1]
  simp only [PMF.bind_apply, PMF.pure_apply_self, mul_one]
  refine tsum_congr fun d => ?_
  by_cases hd : d ∈ (setup n).support
  · congr 1; refine tsum_congr fun gw => ?_
    by_cases hgw : gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support
    · congr 1; refine tsum_congr fun x => ?_
      obtain ⟨gens, rfl⟩ := F.mem_support_ipaSampleGensWord n d 2 hgw
      obtain ⟨w, hwW⟩ := hw d hd _ hgw
      have hcom : F.honestCommit2Word d (gens.toWord F d) (witness n (d, gens.toWord F d)) =
          F.encode d (ipaCommit gens w) := by
        rw [hwW, F.honestCommit2Word_toWord]
      have hrnd : F.honestCrossTerms2Word d (gens.toWord F d) (witness n (d, gens.toWord F d)) =
          (ipaCrossTerms (k := 0) gens w).toWord F d := by
        rw [hwW, F.honestCrossTerms2Word_toWord]
      have hfw : ipaFoldWitnessWord (F.order d) (witness n (d, gens.toWord F d)) x.val.val =
          (ipaFoldWitness (k := 0) w x).toWord := by
        rw [hwW, ipaFoldWitnessWord_toWord (k := 0) w x]
      have hw1 : wordToWitness (F.order d) 1
          (ipaFoldWitnessWord (F.order d) (witness n (d, gens.toWord F d)) x.val.val) =
          ipaFoldWitness (k := 0) w x := by
        rw [hfw]; ext i <;> fin_cases i <;> simp [wordToWitness, IPAWitness.toWord]
      have hlen :
          (ipaFoldWitnessWord (F.order d) (witness n (d, gens.toWord F d)) x.val.val).a.length =
            1 ∧
          (ipaFoldWitnessWord (F.order d) (witness n (d, gens.toWord F d)) x.val.val).b.length =
            1 := by rw [hfw]; simp [IPAWitness.toWord]
      have hfold := ipaCommit_fold (k := 0) gens w x
      have hok : F.ipaRound1AcceptProp d gens
          (F.honestCommit2Word d (gens.toWord F d) (witness n (d, gens.toWord F d)))
          (F.honestCrossTerms2Word d (gens.toWord F d) (witness n (d, gens.toWord F d)))
          x (ipaFoldWitnessWord (F.order d) (witness n (d, gens.toWord F d)) x.val.val) :=
        ⟨ipaCommit gens w, ipaCrossTerms (k := 0) gens w, hcom, hrnd, hlen.1, hlen.2,
          by rwa [hw1]⟩
      have hex : ∃ g : IPAGens (ZMod (F.order d)) (F.Carrier d) 2,
          g.toWord F d = gens.toWord F d ∧ F.ipaRound1AcceptProp d g _ _ x _ := ⟨gens, rfl, hok⟩
      simp [hex]
    · simp [(PMF.apply_eq_zero_iff _ _).mpr hgw]
  · simp [(PMF.apply_eq_zero_iff (setup n) d).mpr hd]

private lemma honestRound1Prover_treeExtractFail_zero (setup : ℕ → PMF F.Desc)
    (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord) (n : ℕ)
    (hw : ∀ d ∈ (setup n).support,
      ∀ gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support,
      ∃ w : IPAWitness (ZMod (F.order d)) 2, witness n (d, gw) = w.toWord) :
    Game.succProbability (F.ipaTreeExtractFailGame setup (F.honestRound1Prover witness) n) =
      0 := by
  classical
  refine ENNReal.coe_inj.mp ((Game.coe_succProbability_ennreal _).trans ?_)
  rw [ENNReal.coe_zero]
  simp only [ipaTreeExtractFailGame, proverToStepAdversary, honestRound1Prover,
    PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.bind_bind, PMF.pure_bind, PMF.bind_apply]
  refine tsum_eq_zero_iff.mpr fun d => ?_
  by_cases hd : d ∈ (setup n).support
  · refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun gw => ?_)
    by_cases hgw : gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support
    · refine mul_eq_zero_of_right _ (tsum_eq_zero_iff.mpr fun xs => ?_)
      refine mul_eq_zero_of_right _ ?_
      obtain ⟨gens, rfl⟩ := F.mem_support_ipaSampleGensWord n d 2 hgw
      obtain ⟨w, hwW⟩ := hw d hd _ hgw
      simp only [List.getD_cons_zero, List.getD_cons_succ, PMF.pure_apply]
      split_ifs with htr
      · exfalso
        obtain ⟨_, _, ⟨_, _, x, hx, _, _, _, _, hch, _, _⟩, hrel⟩ := of_decide_eq_true htr.symm
        have hxv (j : Fin 4) : xs.getD j.val 0 % F.order d = (x j).val.val := by
          have hchj := hch j
          have hv : ((xs.getD j.val 0 % F.order d : ℕ) : ZMod (F.order d)) = (x j).val := by
            fin_cases j <;> simpa [ZMod.natCast_mod] using hchj
          exact ((congrArg ZMod.val hv).symm.trans
            (ZMod.val_natCast_of_lt (Nat.mod_lt _ (F.prime_order d).pos))).symm
        have hwf (j : Fin 4) : ipaFoldWitnessWord (F.order d)
            (witness n (d, gens.toWord F d)) (xs.getD j.val 0 % F.order d) =
            (ipaFoldWitness (k := 0) w (x j)).toWord := by
          rw [hxv j, hwW, ipaFoldWitnessWord_toWord (k := 0) w (x j)]
        have hxv0 := hxv 0; have hxv1 := hxv 1; have hxv2 := hxv 2; have hxv3 := hxv 3
        have hwf0 := hwf 0; have hwf1 := hwf 1; have hwf2 := hwf 2; have hwf3 := hwf 3
        simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at hxv0 hxv1 hxv2 hwf0 hwf1 hwf2
        change xs.getD 3 0 % F.order d = (x 3).val.val at hxv3
        change ipaFoldWitnessWord (F.order d) _ (xs.getD 3 0 % F.order d) = _ at hwf3
        rw [hwf0, hwf1, hwf2, hwf3, hxv0, hxv1, hxv2, hxv3, F.ipaExtractStepWord_of_foldWitness d
          (k := 0) x hx w (fun j => ipaFoldWitness (k := 0) w (x j)) (fun _ => rfl)] at hrel
        simp [IPAExtractResultWord.relation?] at hrel
      · rfl
    · exact mul_eq_zero_of_left ((PMF.apply_eq_zero_iff _ _).mpr hgw) _
  · exact mul_eq_zero_of_left ((PMF.apply_eq_zero_iff (setup n) d).mpr hd) _

/-- On an honest length-`2` witness oracle, `ipaRound1AcceptGame` succeeds with probability `1`
and `ipaTreeExtractFailGame` fails with probability `0`, so `ipaTreeExtractSuccGame` succeeds with
probability at least `1 - 12 / (m - 1) - 4 / 2 ^ n`. -/
theorem honestRound1Prover_completeness (setup : ℕ → PMF F.Desc)
    (witness : ℕ → F.Desc × IPAGensWord → IPAWitnessWord) (n m : ℕ)
    (hw : ∀ d ∈ (setup n).support, ∀ gw ∈ (ProbComp.eval (F.ipaSampleGensWord n d 2)).support,
      ∃ w : IPAWitness (ZMod (F.order d)) 2, witness n (d, gw) = w.toWord)
    (hm1 : 1 < m) (hm : ∀ d ∈ (setup n).support, m ≤ F.order d) :
    Game.succProbability (F.ipaRound1AcceptGame setup (F.honestRound1Prover witness) n) = 1 ∧
      Game.succProbability (F.ipaTreeExtractFailGame setup (F.honestRound1Prover witness) n) = 0 ∧
      1 - (12 / ((m : ℝ) - 1) + 4 / 2 ^ n) ≤
        Game.succProbability (F.ipaTreeExtractSuccGame setup (F.honestRound1Prover witness) n) := by
  have hacc := F.honestRound1Prover_round1Accept_succ setup witness n hw
  have hfail := F.honestRound1Prover_treeExtractFail_zero setup witness n hw
  have hbound := F.pow_four_succProbability_ipaRound1AcceptGame_le setup
    (F.honestRound1Prover witness) n m hm1 hm
  rw [hacc, hfail] at hbound
  simp only [NNReal.coe_one, one_pow, NNReal.coe_zero, add_zero] at hbound
  exact ⟨hacc, hfail, by linarith⟩

end Round1TreeForking

end Cslib.Crypto.PrimeOrderGroupFamily
