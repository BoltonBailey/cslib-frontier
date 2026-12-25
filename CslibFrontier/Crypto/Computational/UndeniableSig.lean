/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
public import CslibFrontier.Crypto.Computational.DiffieHellman.Decodable
public import CslibFrontier.Crypto.Computational.DiffieHellman.MultiDDH
public import CslibFrontier.Crypto.Computational.DiffieHellman.SampleNonzeroExp
public import CslibFrontier.Crypto.Computational.DiscreteLog.CanonicalMembership
public import CslibFrontier.Crypto.Computational.SchnorrProtocol
public import CslibFrontier.Crypto.Game.Repeat
public import CslibFrontier.Crypto.Protocols.UndeniableSig
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Languages.Probabilistic.Norm -- shake: keep
import CslibFrontier.Probability.Uniform.Translate
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT

/-!
# Word-level undeniable signatures: interactive soundness and no-oracle batch invisibility

An original computational word-level formalization lifting the fixed-group algebraic and `PMF`
core (`CslibFrontier/Crypto/Protocols/UndeniableSig.lean`) to uniform strict-PPT algorithms over
a `DecodablePrimeOrderGroupFamily`, with cheating-signer confirmation/disavowal soundness and
single-key, random-message, no-oracle `CDH`/`DDH` security bounds.

Every signing, confirmation, and disavowal algorithm validates canonical group-element encodings via
`F.isElem`, and `undeniableConfirmCheck` / `undeniableDisavowCheck` additionally enforce canonical
reduced scalar encodings (`F.isScalarWord`) on all challenge scalars and strictly positive challenge
multipliers (`0 < ofBits`); consequently, a non-canonical message or signature word can be neither
confirmed nor disavowed (`undeniableDisavowHonest_forgery_fail_eq_zero` requires
`F.isElem (d, zW) = true`), and `a ≡ 0 [MOD q]` challenge forgeries and non-canonical scalar shifts
or zero-paddings are rejected. In every
`CDH` and `DDH` game below, the adversary runs against a single public key on random group-element
messages sampled with `undeniableSampleElem` and has **no** signing, confirmation, or disavowal
oracle:

* **Word-level algorithms:** Reuses `PrimeOrderGroupFamily.schnorrSigKeyGen` for secret/public
  keys `(pkW, skW)` and certifies `undeniableSampleElem`, `undeniableSignWord`,
  `undeniableConfirmChallenge` (sampling nonzero `a` via `sampleNonzeroExp`),
  `undeniableConfirmCheck`, and `undeniableDisavowCheck`.
* **Confirmation completeness and cheating-signer soundness:** Proves acceptance probability `1`
  for honest confirmation (`undeniableConfirm_complete`), 1-round cheating-signer soundness
  `≤ 1 / (q - 1) + 2 / 2 ^ n` (`succProbability_undeniableConfirmSound_le`), and `k`-round adaptive
  soundness `≤ (1 / (q - 1) + 2 / 2 ^ n) ^ k` (unconditionally negligible for `k = n` whenever
  `2 < q` eventually).
* **Disavowal completeness and false-disavowal soundness:** Proves `0` false disavowals by an
  honest signer on valid signatures, exact `0` failure probability on canonical forgeries
  (`undeniableDisavowHonest_forgery_fail_eq_zero`), and false-disavowal soundness
  `≤ 1 / (q - 1) + 4 / 2 ^ n` (and `(1 / (q - 1) + 4 / 2 ^ n) ^ k` across `k` repetitions,
  negligible for `k = n` whenever `2 < q` eventually) against arbitrary two-challenge cheating
  signers.
* **No-oracle random-message confirmation unforgeability (`CDH`) and single-key batch
  invisibility (`DDH`):** Proves no-oracle random-message interactive confirmation unforgeability
  (`CDH.undeniableConfirmForge_randMsg_noOracle`), and `count n`-message single-key no-oracle
  random-message batch invisibility (`DDH.undeniableBatchInvis_singleKey_randMsg_noOracle`) via
  `PrimeOrderGroupFamily.DDH.singleSecretMultiDDH`. (`undeniableUUFNoOracleGame` is the auxiliary
  non-interactive single-message no-oracle game used inside the confirmation-unforgeability bound.)

## Main definitions

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.WordChallenge`, `WordConfirmInput`,
  `WordDisavowInput`, `WordCDHInstance`, `WordForgeOutput`, `WordConfirmRespondInput`,
  `WordBatchInvisNoOracleInput`: encoded records via `enc_structure`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.undeniableSampleElem`, `undeniableSignWord`,
  `undeniableConfirmChallenge`, `undeniableConfirmCheck`, `undeniableDisavowCheck`: word-level
  algorithms.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.undeniableUUFNoOracleGame`,
  `WordConfirmNoOracleForger`, `WordConfirmNoOracleForger.toWordCDH`,
  `undeniableConfirmForgeNoOracleGame`, `undeniableConfirmSoundGame`, `undeniableConfirmMultiRun`,
  `undeniableDisavowHonestGame`, `undeniableDisavowSoundGame`, `undeniableDisavowMultiRun`,
  `WordBatchInvisNoOracleDistinguisher`,
  `WordBatchInvisNoOracleDistinguisher.toSingleSecretMultiDDH`,
  `undeniableBatchInvisSingleKeyNoOracleRealGame`,
  `undeniableBatchInvisSingleKeyNoOracleRandGame`:
  security games and reductions.

## Main results

* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.isPPTOn_undeniableSampleElem`,
  `computableInPolyTime_undeniableSignWord`, `isPPTOn_undeniableConfirmChallenge`,
  `computableInPolyTime_undeniableConfirmCheck`, `computableInPolyTime_undeniableDisavowCheck`:
  efficiency certificates.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.eval_undeniableSampleElem`,
  `Cslib.Crypto.DecodablePrimeOrderGroupFamily.eval_undeniableConfirmChallenge`:
  output distribution laws for group-element and confirmation-challenge sampling.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.undeniableConfirm_complete`,
  `succProbability_undeniableConfirmSound_le`,
  `succProbability_undeniableConfirmMultiSound_le`, `negligible_undeniableConfirmMultiSound`:
  confirmation completeness and unconditional adaptive cheating-signer soundness.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.CDH.undeniableConfirmForge_randMsg_noOracle`:
  no-oracle random-message interactive confirmation unforgeability under `CDH`.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.undeniableDisavowHonest_valid_eq_zero`,
  `undeniableDisavowHonest_forgery_fail_eq_zero`,
  `succProbability_undeniableDisavowSound_le`,
  `succProbability_undeniableDisavowMultiSound_le`, `negligible_undeniableDisavowMultiSound`:
  disavowal completeness and unconditional adaptive false-disavowal soundness.
* `Cslib.Crypto.DecodablePrimeOrderGroupFamily.DDH.undeniableBatchInvis_singleKey_randMsg_noOracle`:
  single-key, no-oracle, random-message batch invisibility under `DDH`.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 10.5 (`CDH`/`DDH`).
-/

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open Cslib.Crypto.Protocols.UndeniableSig
open scoped ENNReal NNReal Cslib.Probability.PMF

/-! ### Protocol structures and `enc_structure` encodings -/

/-- A Chaum–van Antwerpen verifier confirmation challenge: binary scalar blinding values
`(aBits, bBits)` modulo `q` together with the encoded group-element challenge `a • m + b • g`. -/
structure WordChallenge where
  /-- Binary scalar `a` modulo `q`. -/
  aBits : List Bool
  /-- Binary scalar `b` modulo `q`. -/
  bBits : List Bool
  /-- Encoded challenge group element `a • m + b • g`. -/
  challengeWord : List Bool

/-- `enc_structure` encoding of `WordChallenge`. -/
enc_structure encWordChallenge : WordChallenge where
  aBits : encBits, bBits : encBits, challengeWord : encBits

/-- Input to the word-level Chaum–van Antwerpen confirmation verifier check. -/
structure WordConfirmInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Public group parameters. -/
  groupParameters : F.Desc
  /-- Encoded public key `pk`. -/
  pkWord : List Bool
  /-- Encoded candidate signature `z`. -/
  sigWord : List Bool
  /-- Binary challenge scalar `a`. -/
  aBits : List Bool
  /-- Binary challenge scalar `b`. -/
  bBits : List Bool
  /-- Signer's encoded response word. -/
  respWord : List Bool

/-- `enc_structure` encoding of `WordConfirmInput`. -/
enc_structure encWordConfirmInput (F : DecodablePrimeOrderGroupFamily) : WordConfirmInput F where
  groupParameters : F.encDesc, pkWord : encBits, sigWord : encBits,
  aBits : encBits, bBits : encBits, respWord : encBits

/-- Input to the word-level Chaum–van Antwerpen 2-challenge disavowal verifier check. -/
structure WordDisavowInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Public group parameters. -/
  groupParameters : F.Desc
  /-- Encoded public key `pk`. -/
  pkWord : List Bool
  /-- Encoded candidate signature `z`. -/
  sigWord : List Bool
  /-- First challenge scalar `a₁` in binary. -/
  ch₁aBits : List Bool
  /-- First challenge scalar `b₁` in binary. -/
  ch₁bBits : List Bool
  /-- Signer's encoded first response `d₁`. -/
  resp₁Word : List Bool
  /-- Second challenge scalar `a₂` in binary. -/
  ch₂aBits : List Bool
  /-- Second challenge scalar `b₂` in binary. -/
  ch₂bBits : List Bool
  /-- Signer's encoded second response `d₂`. -/
  resp₂Word : List Bool

/-- `enc_structure` encoding of `WordDisavowInput`. -/
enc_structure encWordDisavowInput (F : DecodablePrimeOrderGroupFamily) : WordDisavowInput F where
  groupParameters : F.encDesc, pkWord : encBits, sigWord : encBits,
  ch₁aBits : encBits, ch₁bBits : encBits, resp₁Word : encBits,
  ch₂aBits : encBits, ch₂bBits : encBits, resp₂Word : encBits

/-- Public CDH-shaped challenge `(groupParameters, pkWord, msgWord)` given to stage 1 of a
word-level no-oracle undeniable signature confirmation forger. -/
structure WordCDHInstance (F : DecodablePrimeOrderGroupFamily) where
  /-- Public group parameters. -/
  groupParameters : F.Desc
  /-- Encoded public key `pk`. -/
  pkWord : List Bool
  /-- Encoded target message `m`. -/
  msgWord : List Bool

/-- `enc_structure` encoding of `WordCDHInstance`, matching `encWordCDHInput`'s tail layout. -/
enc_structure encWordCDHInstance (F : DecodablePrimeOrderGroupFamily) : WordCDHInstance F where
  groupParameters : F.encDesc, pkWord : encBits, msgWord : encBits

/-- Stage-1 output `(sigWord, stateWord)` of a word-level confirmation forger. -/
structure WordForgeOutput where
  /-- Candidate forged signature word `z`. -/
  sigWord : List Bool
  /-- Saved adversary state passed to stage 2. -/
  stateWord : List Bool

/-- `enc_structure` encoding of `WordForgeOutput`. -/
enc_structure encWordForgeOutput : WordForgeOutput where
  sigWord : encBits, stateWord : encBits

/-- Stage-2 input `(stateWord, challengeWord)` to a word-level confirmation forger. -/
structure WordConfirmRespondInput where
  /-- Saved adversary state from stage 1. -/
  stateWord : List Bool
  /-- Encoded confirmation challenge group element. -/
  challengeWord : List Bool

/-- `enc_structure` encoding of `WordConfirmRespondInput`. -/
enc_structure encWordConfirmRespondInput : WordConfirmRespondInput where
  stateWord : encBits, challengeWord : encBits

/-- Input to a word-level single-key, no-oracle, random-message batch invisibility distinguisher. -/
structure WordBatchInvisNoOracleInput (F : DecodablePrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Public group parameters. -/
  groupParameters : F.Desc
  /-- Encoded public key `pk`. -/
  pkWord : List Bool
  /-- List of encoded `(msgWord, sigWord)` pairs. -/
  pairs : List (List Bool × List Bool)

/-- `enc_structure` encoding of `WordBatchInvisNoOracleInput`. -/
enc_structure encWordBatchInvisNoOracleInput (F : DecodablePrimeOrderGroupFamily) :
    WordBatchInvisNoOracleInput F where
  secParam : encUnary, groupParameters : F.encDesc,
  pkWord : encBits, pairs : (encList (encProd encBits encBits))

variable (F : DecodablePrimeOrderGroupFamily)

/-! ### Word-level algorithms and polynomial-time / PPT certificates -/

/-- Sample an approximately uniform encoded group element `y • g` using `sampleExp n d`. -/
@[expose] noncomputable def undeniableSampleElem (n : ℕ) (d : F.Desc) : ProbComp (List Bool) := do
  let y ← F.sampleExp n d
  return F.smul (d, y, F.encode d (F.generator d))

/-- `undeniableSampleElem` is uniform strict PPT in `(n, d)`. -/
theorem isPPTOn_undeniableSampleElem :
    IsPPTOn (encProd encUnary F.encDesc) encBits
      (fun x : ℕ × F.Desc => F.undeniableSampleElem x.1 x.2) := by
  realize_ppt [undeniableSampleElem]

/-- Word-level undeniable signing: validates canonical group-element encoding on `mW` and
returns `some (x • m)` (`none` on malformed message words, avoiding collision with `encode d 0`). -/
@[expose] def undeniableSignWord (d : F.Desc) (skW mW : List Bool) : Option (List Bool) :=
  if F.isElem (d, mW) then some (F.smul (d, ofBits skW, mW)) else none

/-- `undeniableSignWord` is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_undeniableSignWord :
    ComputableInPolyTime
      (fun p : F.Desc × List Bool × List Bool => F.undeniableSignWord p.1 p.2.1 p.2.2)
      (encProd F.encDesc (encProd encBits encBits)) (encSilentOption encBits) := by
  unfold undeniableSignWord
  fun_prop

/-- On a canonical scalar `x` and canonical message `m`, `undeniableSignWord` computes the encoded
Chaum–van Antwerpen signature `sign x m = x • m`. -/
@[simp] theorem undeniableSignWord_encode (d : F.Desc) (x : ZMod (F.order d)) (m : F.Carrier d) :
    F.undeniableSignWord d (F.encScalar d x) (F.encode d m) =
      some (F.encode d (sign x m)) := by
  simp only [undeniableSignWord, F.isElem_encode, ↓reduceIte, PrimeOrderGroupFamily.encScalar,
    Function.Embedding.coeFn_mk, Turing.MultiTapeTM.encNat_apply, ofBits_bits, F.smul_encode,
    ZMod.natCast_zmod_val, sign]

/-- Sample a Chaum–van Antwerpen confirmation/disavowal challenge `(aBits, bBits, a • m + b • g)`
using nonzero `a ← F.sampleNonzeroExp n d` and blinding `b ← F.sampleExp n d` when `mW` is a
canonical group-element encoding (`F.isElem (d, mW)`), and return `none` on malformed message
words. -/
@[expose] noncomputable def undeniableConfirmChallenge (n : ℕ) (d : F.Desc) (mW : List Bool) :
    ProbComp (Option WordChallenge) :=
  if F.isElem (d, mW) then do
    let a ← F.sampleNonzeroExp n d
    let b ← F.sampleExp n d
    return some ⟨(a % F.order d).bits, (b % F.order d).bits,
      F.add (d, F.smul (d, a, mW), F.smul (d, b, F.encode d (F.generator d)))⟩
  else return none

/-- `undeniableConfirmChallenge` is uniform strict PPT in `(n, d, mW)`. -/
theorem isPPTOn_undeniableConfirmChallenge :
    IsPPTOn (encProd encUnary (encProd F.encDesc encBits)) (encSilentOption encWordChallenge)
      (fun p : ℕ × F.Desc × List Bool => F.undeniableConfirmChallenge p.1 p.2.1 p.2.2) := by
  unfold undeniableConfirmChallenge
  realize_ppt

/-- Word-level confirmation check: validates canonical group-element encodings for `pk`, `z`, and
`resp`, canonical reduced scalar encodings (`F.isScalarWord d`) for `aBits` and `bBits`, a nonzero
challenge scalar `0 < ofBits input.aBits`, and `resp = a • z + b • pk` (so neither non-canonical
words nor `a ≡ 0 [MOD q]` challenges can confirm a signature). -/
@[expose] def undeniableConfirmCheck (input : WordConfirmInput F) : Bool :=
  let d := input.groupParameters
  F.isElem (d, input.pkWord) &&
    F.isElem (d, input.sigWord) &&
    F.isElem (d, input.respWord) &&
    F.isScalarWord d input.aBits &&
    F.isScalarWord d input.bBits &&
    decide (0 < ofBits input.aBits) &&
    (input.respWord == F.add (d,
      F.smul (d, ofBits input.aBits, input.sigWord),
      F.smul (d, ofBits input.bBits, input.pkWord)))

/-- `undeniableConfirmCheck` is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_undeniableConfirmCheck :
    ComputableInPolyTime F.undeniableConfirmCheck F.encWordConfirmInput encBool := by
  unfold undeniableConfirmCheck
  realize_ppt

/-- Characterization of `undeniableConfirmCheck` on canonical encodings. -/
@[simp] theorem undeniableConfirmCheck_encode (d : F.Desc) (pk z resp : F.Carrier d)
    (a b : ZMod (F.order d)) :
    F.undeniableConfirmCheck ⟨d, F.encode d pk, F.encode d z, F.encScalar d a,
        F.encScalar d b, F.encode d resp⟩ =
      decide (a ≠ 0 ∧ resp = Protocols.UndeniableSig.challenge pk z a b) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [undeniableConfirmCheck, F.isElem_encode,
    F.toPrimeOrderGroupFamily.isScalarWord_encScalar, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq, F.smul_encode, F.add_encode, Protocols.UndeniableSig.challenge,
    beq_iff_eq, (F.encode_injective d).eq_iff]
  simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk,
    Turing.MultiTapeTM.encNat_apply, ofBits_bits, Nat.pos_iff_ne_zero, ne_eq, ZMod.val_eq_zero,
    ZMod.natCast_zmod_val]

/-- Word-level disavowal check: validates canonical group-element encodings for `pk`, `z`, `d₁`,
`d₂`, canonical reduced scalar encodings (`F.isScalarWord d`) for `ch₁aBits`, `ch₁bBits`,
`ch₂aBits`, `ch₂bBits`, nonzero challenge scalars `0 < ofBits ch₁aBits` and `0 < ofBits ch₂aBits`,
inequalities `dᵢ ≠ aᵢ • z + bᵢ • pk`, and consistency
`a₂ • d₁ + (a₁ * b₂) • pk = a₁ • d₂ + (a₂ * b₁) • pk`. -/
@[expose] def undeniableDisavowCheck (input : WordDisavowInput F) : Bool :=
  ((F.isElem (input.groupParameters, input.pkWord) &&
    F.isElem (input.groupParameters, input.sigWord) &&
    F.isElem (input.groupParameters, input.resp₁Word) &&
    F.isElem (input.groupParameters, input.resp₂Word)) &&
   (F.isScalarWord input.groupParameters input.ch₁aBits &&
    F.isScalarWord input.groupParameters input.ch₁bBits &&
    F.isScalarWord input.groupParameters input.ch₂aBits &&
    F.isScalarWord input.groupParameters input.ch₂bBits)) &&
  ((decide (0 < ofBits input.ch₁aBits) && decide (0 < ofBits input.ch₂aBits)) &&
   ((input.resp₁Word != F.add (input.groupParameters,
      F.smul (input.groupParameters, ofBits input.ch₁aBits, input.sigWord),
      F.smul (input.groupParameters, ofBits input.ch₁bBits, input.pkWord))) &&
    (input.resp₂Word != F.add (input.groupParameters,
      F.smul (input.groupParameters, ofBits input.ch₂aBits, input.sigWord),
      F.smul (input.groupParameters, ofBits input.ch₂bBits, input.pkWord))) &&
    (F.add (input.groupParameters,
        F.smul (input.groupParameters, ofBits input.ch₂aBits, input.resp₁Word),
        F.smul (input.groupParameters, ofBits input.ch₁aBits * ofBits input.ch₂bBits,
          input.pkWord)) ==
      F.add (input.groupParameters,
        F.smul (input.groupParameters, ofBits input.ch₁aBits, input.resp₂Word),
        F.smul (input.groupParameters, ofBits input.ch₂aBits * ofBits input.ch₁bBits,
          input.pkWord)))))

/-- `undeniableDisavowCheck` is computable in deterministic polynomial time. -/
@[fun_prop] theorem computableInPolyTime_undeniableDisavowCheck :
    ComputableInPolyTime F.undeniableDisavowCheck F.encWordDisavowInput encBool := by
  unfold undeniableDisavowCheck
  realize_ppt

/-- Characterization of `undeniableDisavowCheck` on canonical encodings via `Disavows`. -/
@[simp] theorem undeniableDisavowCheck_encode (d : F.Desc) (pk z d₁ d₂ : F.Carrier d)
    (a₁ b₁ a₂ b₂ : ZMod (F.order d)) :
    F.undeniableDisavowCheck ⟨d, F.encode d pk, F.encode d z, F.encScalar d a₁,
        F.encScalar d b₁, F.encode d d₁, F.encScalar d a₂, F.encScalar d b₂, F.encode d d₂⟩ =
      decide (a₁ ≠ 0 ∧ a₂ ≠ 0 ∧ Disavows pk z a₁ b₁ a₂ b₂ d₁ d₂) := by
  have : NeZero (F.order d) := ⟨(F.prime_order d).ne_zero⟩
  have hcons :
      a₂ • d₁ + (a₁ * b₂) • pk = a₁ • d₂ + (a₂ * b₁) • pk ↔
        Consistent pk a₁ b₁ a₂ b₂ d₁ d₂ := by
    rw [Consistent, ← sub_eq_zero (b := a₁ • d₂ + (a₂ * b₁) • pk),
      show (a₂ • d₁ + (a₁ * b₂) • pk) - (a₁ • d₂ + (a₂ * b₁) • pk) =
        a₂ • (d₁ - b₁ • pk) - a₁ • (d₂ - b₂ • pk) by module]
    exact sub_eq_zero
  rw [Bool.eq_iff_iff, decide_eq_true_eq]
  simp only [undeniableDisavowCheck, F.isElem_encode,
    F.toPrimeOrderGroupFamily.isScalarWord_encScalar, Bool.true_and, Bool.and_eq_true,
    decide_eq_true_eq, bne_iff_ne, beq_iff_eq]
  simp only [PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk,
    Turing.MultiTapeTM.encNat_apply, ofBits_bits, Nat.pos_iff_ne_zero, ne_eq, ZMod.val_eq_zero,
    F.smul_encode, F.add_encode, ZMod.natCast_zmod_val, Nat.cast_mul,
    Protocols.UndeniableSig.challenge, (F.encode_injective d).eq_iff, Disavows, hcons, and_assoc]

/-! ### Output laws of the word-level samplers -/

/-- Output distribution of `undeniableSampleElem`: `encode d (y • g)` for `y` drawn from
`sampleExp`. -/
theorem eval_undeniableSampleElem (n : ℕ) (d : F.Desc) :
    ProbComp.eval (F.undeniableSampleElem n d) =
      (ProbComp.eval (F.sampleExp n d)).map fun y =>
        F.encode d ((y : ZMod (F.order d)) • F.generator d) := by
  simp only [undeniableSampleElem, pmf_norm, F.smul_encode, ← PMF.bind_pure_comp]

/-- Output distribution of `undeniableConfirmChallenge` on a canonical message `encode d m`:
a nonzero `sampleNonzeroExp` scalar `a`, an independent `sampleExp` blinding scalar `b`, and
`some` of the encoded challenge `a • m + b • g`. -/
theorem eval_undeniableConfirmChallenge (n : ℕ) (d : F.Desc) (m : F.Carrier d) :
    ProbComp.eval (F.undeniableConfirmChallenge n d (F.encode d m)) =
      (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleExp n d)).map fun b =>
          some (WordChallenge.mk
            (F.encScalar d (a : ZMod (F.order d)))
            (F.encScalar d (b : ZMod (F.order d)))
            (F.encode d (Protocols.UndeniableSig.challenge (F.generator d) m
              (a : ZMod (F.order d)) (b : ZMod (F.order d))))) := by
  simp only [undeniableConfirmChallenge, F.isElem_encode, ↓reduceIte, pmf_norm,
    ← PMF.bind_pure_comp, PrimeOrderGroupFamily.encScalar, Function.Embedding.coeFn_mk,
    Turing.MultiTapeTM.encNat_apply, ZMod.val_natCast, F.smul_encode, F.add_encode,
    Protocols.UndeniableSig.challenge]

private theorem succProbability_le_inv_order_pred (d : F.Desc) {g : Game}
    (h : g true ≤ ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹) :
    Game.succProbability g ≤ ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ := by
  have h2 : 2 ≤ F.order d := (F.prime_order d).two_le
  have hne : F.order d - 1 ≠ 0 := by omega
  ennreal_to_nnreal [Game.succProbability] using h

private theorem advantage_bind_sampleNonzeroExp_sampleExp_le (n : ℕ) (d : F.Desc)
    (step : ZMod (F.order d) → ZMod (F.order d) → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
        (ProbComp.eval (F.sampleExp n d)).bind fun b => step a b)
      ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
        (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b => step u b) ≤
      2 / 2 ^ n := by
  have h :
      Game.advantage
        ((ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a =>
          (ProbComp.eval (F.sampleExp n d)).bind fun b => step a b)
        ((PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b => step u b) ≤
        1 / 2 ^ n + 1 / 2 ^ n := by
    game_trans using [
      F.toPrimeOrderGroupFamily.advantage_bind_sampleNonzeroExp_units_le n d fun a =>
        (ProbComp.eval (F.sampleExp n d)).bind fun b => step a b,
      by peel_binds u; exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d (step u)]
  exact h.trans_eq (by ring)

/-- Completeness of challenge-response confirmation on supported keys from `schnorrSigKeyGen`,
canonical messages, and honest `undeniableSignWord` signatures and replies. -/
theorem undeniableConfirm_complete (n : ℕ) (d : F.Desc) {pkW skW : List Bool}
    (hkey : (pkW, skW) ∈ (ProbComp.eval (F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d)).support)
    (m : F.Carrier d) :
    ((ProbComp.eval (F.undeniableConfirmChallenge n d (F.encode d m))).bind fun ch? =>
      PMF.pure <|
        match ch? with
        | some ch =>
            match F.undeniableSignWord d skW (F.encode d m),
                F.undeniableSignWord d skW ch.challengeWord with
            | some zW, some respW =>
                F.undeniableConfirmCheck ⟨d, pkW, zW, ch.aBits, ch.bBits, respW⟩
            | _, _ => false
        | none => false) true = 1 := by
  simp only [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, PMF.mem_support_map_iff] at hkey
  obtain ⟨α, _, hα⟩ := hkey
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hα
  have hmatch (a b : ZMod (F.order d)) :
      sign α (Protocols.UndeniableSig.challenge (F.generator d) m a b) =
        Protocols.UndeniableSig.challenge (α • F.generator d) (sign α m) a b := by
    simp only [Protocols.UndeniableSig.challenge, sign]
    module
  refine (congrArg (fun p : PMF Bool => p true) ?_).trans (PMF.pure_apply_self true)
  simp only [F.eval_undeniableConfirmChallenge, pmf_norm, undeniableSignWord_encode,
    undeniableConfirmCheck_encode, hmatch, and_true]
  refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a ha => ?_).trans
    (PMF.bind_const _ _)
  simp only [F.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha, ne_eq, not_false_eq_true,
    decide_true, PMF.bind_const]

/-! ### Confirmation soundness against arbitrary cheating signers -/

/-- One-round Chaum–van Antwerpen confirmation game against a cheating signer `D` on `(m, x, zW)`:
the verifier samples `ch ← undeniableConfirmChallenge n d (encode d m)` and tests whether `D`'s
response satisfies `undeniableConfirmCheck`. -/
@[expose] noncomputable def undeniableConfirmSoundGame (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) (zW : List Bool) (D : F.Desc × List Bool → ProbComp (List Bool)) :
    Game :=
  ProbComp.eval do
    let ch? ← F.undeniableConfirmChallenge n d (F.encode d m)
    match ch? with
    | none => return false
    | some ch =>
        let respW ← D (d, ch.challengeWord)
        return F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), zW,
          ch.aBits, ch.bBits, respW⟩

/-- For any canonical message `m`, key `x`, forged candidate `zW ≠ encode d (sign x m)`, and any
(even computationally unbounded) signer `D`, one confirmation round accepts with probability at most
`((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ + 2 / 2 ^ n`. -/
theorem succProbability_undeniableConfirmSound_le (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) {zW : List Bool} (hz : zW ≠ F.encode d (sign x m))
    (D : F.Desc × List Bool → ProbComp (List Bool)) :
    Game.succProbability (F.undeniableConfirmSoundGame n d m x zW D) ≤
      ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ + 2 / 2 ^ n := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let step (a b : ZMod (F.order d)) : Game :=
    (ProbComp.eval (D (d, F.encode d
      (Protocols.UndeniableSig.challenge (F.generator d) m a b)))).bind fun respW =>
      PMF.pure <| F.undeniableConfirmCheck ⟨d, F.encode d (x • F.generator d), zW,
        F.encScalar d a, F.encScalar d b, respW⟩
  let exactGame : Game :=
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b => step (u : ZMod (F.order d)) b
  have hadv : Game.advantage (F.undeniableConfirmSoundGame n d m x zW D) exactGame ≤ 2 / 2 ^ n := by
    simpa only [undeniableConfirmSoundGame, F.eval_undeniableConfirmChallenge, pmf_norm] using
      F.advantage_bind_sampleNonzeroExp_sampleExp_le n d step
  have hexact : Game.succProbability exactGame ≤ ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ := by
    refine F.succProbability_le_inv_order_pred d ?_
    by_cases helem : F.isElem (d, zW) = true
    · obtain ⟨z, _, rfl⟩ := F.exists_decode_eq_some_of_isElem helem
      obtain ⟨μ, rfl⟩ := F.smul_generator_surjective d m
      have hδ : z - sign x (μ • F.generator d) ≠ 0 :=
        sub_ne_zero.mpr fun h => hz (congrArg (F.encode d) h)
      have h₂ (u v : ZMod (F.order d)) :
          Protocols.UndeniableSig.challenge (x • F.generator d) z u (v - u * μ) =
            u • (z - sign x (μ • F.generator d)) + v • x • F.generator d := by
        simp only [Protocols.UndeniableSig.challenge, sign]; module
      simp only [exactGame, step]
      rw [PMF.bind_comm, ← Probability.PMF.uniformOfFintype_bind_bind_sub_right _
        (fun u : (ZMod (F.order d))ˣ => (u : ZMod (F.order d)) * μ)]
      simp_rw [Protocols.UndeniableSig.challenge_smul_sub]
      refine PMF.bind_apply_le_on_support _ fun v _ => ?_
      rw [PMF.bind_comm]
      refine PMF.bind_apply_le_on_support _ fun respW _ => ?_
      cases hdec : F.decode d respW with
      | none =>
          simp [undeniableConfirmCheck, DecodablePrimeOrderGroupFamily.isElem, hdec]
      | some y =>
          simp only [F.encode_eq_of_decode_eq_some hdec, undeniableConfirmCheck_encode, h₂]
          have h := PMF.uniformOfFintype_bind_pure_apply_true_le
            (E := fun u : (ZMod (F.order d))ˣ =>
              decide ((u : ZMod (F.order d)) ≠ 0 ∧
                y = (u : ZMod (F.order d)) • (z - sign x (μ • F.generator d)) +
                  v • x • F.generator d))
            fun u hu u' hu' => Units.ext <| smul_left_injective (ZMod (F.order d)) hδ
              (add_right_cancel ((of_decide_eq_true hu).2.symm.trans (of_decide_eq_true hu').2))
          simpa only [Function.comp_apply, ZMod.card_units_eq_totient,
            Nat.totient_prime (F.prime_order d)] using h
    · simp [exactGame, step, undeniableConfirmCheck, Bool.eq_false_iff.mpr helem, PMF.bind_const]
  exact (Game.succProbability_le_add_of_advantage_le hadv).trans (add_le_add hexact le_rfl)

/-- Sequential `k`-round adaptive stateful confirmation protocol against a cheating signer `D`
returning `(respW, nextState)`. Rejects malformed message words via `F.isElem (d, mW)` and stops
with `false` on the first rejected exchange. -/
@[expose] noncomputable def undeniableConfirmMultiRun (n : ℕ) (d : F.Desc) (pkW mW zW : List Bool)
    (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (k : ℕ) (st : List Bool) : ProbComp Bool :=
  if F.isElem (d, mW) then
    Game.seqMultiRun (fun st' => do
      let ch? ← F.undeniableConfirmChallenge n d mW
      match ch? with
      | none => return (false, st')
      | some ch =>
          let (respW, nextSt) ← D (d, st', ch.challengeWord)
          return (F.undeniableConfirmCheck ⟨d, pkW, zW, ch.aBits, ch.bBits, respW⟩, nextSt)) k st
  else pure false

private theorem negligible_inv_order_pred_add_div_pow_two_pow (d : ℕ → F.Desc)
    (hd : ∀ᶠ n in Filter.atTop, 2 < F.order (d n)) {c N : ℕ}
    (hc : 4 * c ≤ 2 ^ N) (f : ℕ → ℝ≥0)
    (hf : ∀ n, f n ≤ (((F.order (d n) - 1 : ℕ) : ℝ≥0)⁻¹ + (c : ℝ≥0) / 2 ^ n) ^ n) :
    Negligible f := by
  negligible eventually (show ∀ᶠ n in Filter.atTop, f n ≤ (3 / 4 : ℝ≥0) ^ n by
    filter_upwards [Filter.eventually_ge_atTop N, hd] with n hn hq2
    refine (hf n).trans (pow_le_pow_left ?_ n)
    have hq : (2 : ℝ≥0) ≤ ((F.order (d n) - 1 : ℕ) : ℝ≥0) := by
      exact_mod_cast (by omega : 2 ≤ F.order (d n) - 1)
    have hinv : ((F.order (d n) - 1 : ℕ) : ℝ≥0)⁻¹ ≤ 1 / 2 := by
      rw [one_div]
      exact inv_anti₀ (by positivity) hq
    have hcn : (c : ℝ≥0) / 2 ^ n ≤ 1 / 4 := by
      have hpow : (4 * c : ℝ≥0) ≤ 2 ^ n := by
        exact_mod_cast hc.trans (Nat.pow_le_pow_right (by norm_num) hn)
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      simpa [mul_comm] using hpow
    exact (add_le_add hinv hcn).trans_eq (by ext; norm_num))

/-- Against any stateful cheating signer `D` (even computationally unbounded), passing `k`
sequential confirmation exchanges on a forged `zW ≠ encode d (sign x m)` occurs with probability at
most `(((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ + 2 / 2 ^ n) ^ k`. -/
theorem succProbability_undeniableConfirmMultiSound_le (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) {zW : List Bool} (hz : zW ≠ F.encode d (sign x m))
    (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (k : ℕ) (st : List Bool) :
    Game.succProbability
        (ProbComp.eval (F.undeniableConfirmMultiRun n d
          (F.encode d (x • F.generator d)) (F.encode d m) zW D k st)) ≤
      (((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ + 2 / 2 ^ n) ^ k := by
  simp only [undeniableConfirmMultiRun, F.isElem_encode, ↓reduceIte]
  exact Game.succProbability_seqMultiRun_le _ (fun st' => by
    simpa only [undeniableConfirmSoundGame, F.eval_undeniableConfirmChallenge, pmf_norm] using
      F.succProbability_undeniableConfirmSound_le n d m x hz
        fun p => Prod.fst <$> D (p.1, st', p.2)) k st

/-- Over `n` sequential confirmation exchanges on groups with `2 < F.order (d n)` eventually,
every stateful cheating signer succeeds in confirming a forgery with unconditionally negligible
probability (at most `(3 / 4) ^ n` eventually for `n ≥ 3`). -/
theorem negligible_undeniableConfirmMultiSound (d : ℕ → F.Desc)
    (hd : ∀ᶠ n in Filter.atTop, 2 < F.order (d n))
    (m : ∀ n, F.Carrier (d n)) (x : ∀ n, ZMod (F.order (d n)))
    (zW : ℕ → List Bool) (hz : ∀ n, zW n ≠ F.encode (d n) (sign (x n) (m n)))
    (D : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool))
    (st : ℕ → List Bool) :
    Negligible fun n => Game.succProbability (ProbComp.eval
      (F.undeniableConfirmMultiRun n (d n) (F.encode (d n) (x n • F.generator (d n)))
        (F.encode (d n) (m n)) (zW n) (D n) n (st n))) :=
  F.negligible_inv_order_pred_add_div_pow_two_pow d hd (by norm_num : 4 * 2 ≤ 2 ^ 3) _ fun n =>
    F.succProbability_undeniableConfirmMultiSound_le n (d n) (m n) (x n) (hz n) (D n) n (st n)

/-! ### No-oracle random-message unforgeability under `CDH` -/

private theorem isElem_and_some_beq_sign (d : F.Desc) (x : ZMod (F.order d))
    (m : F.Carrier d) (zW : List Bool) :
    (F.isElem (d, zW) && (some zW == F.undeniableSignWord d (F.encScalar d x) (F.encode d m))) =
      decide (zW = F.encode d (sign x m)) := by
  rw [undeniableSignWord_encode]
  by_cases he : zW = F.encode d (sign x m)
  · rw [he, F.isElem_encode]; simp
  · simp [Bool.beq_eq_decide_eq, he]

/-- No-oracle, random-message, single-key universal unforgeability game (`UUF-NMA`) for word-level
undeniable signatures: draw `d ← setup n`, keypair `(pkW, skW) ← schnorrSigKeyGen n d`, and random
target message `mW ← undeniableSampleElem n d`, run `A n (d, pkW, mW)` with no signing,
confirmation, or disavowal oracle, and accept iff `zW` is a canonical group element matching
`undeniableSignWord d skW mW`. -/
@[expose] noncomputable def undeniableUUFNoOracleGame (setup : ℕ → PMF F.Desc)
    (A : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let (pkW, skW) ← F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d
    let mW ← F.undeniableSampleElem n d
    let zW ← A n (d, pkW, mW)
    return F.isElem (d, zW) && (some zW == F.undeniableSignWord d skW mW)

/-- Concrete `2 / 2 ^ n` closeness bound reducing `undeniableUUFNoOracleGame` to `cdhWordGame`. -/
theorem succProbability_undeniableUUFNoOracleGame_le (setup : ℕ → PMF F.Desc)
    (A : ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool)) (n : ℕ) :
    Game.succProbability (F.undeniableUUFNoOracleGame setup A n) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup A n) + 2 / 2 ^ n := by
  refine Game.succProbability_le_add_of_advantage_le ?_
  unfold undeniableUUFNoOracleGame PrimeOrderGroupFamily.cdhWordGame Game.withSetup
  peel_binds d
  simp only [PrimeOrderGroupFamily.eval_schnorrSigKeyGen, F.eval_undeniableSampleElem,
    ProbComp.eval_uniform, pmf_norm, F.isElem_and_some_beq_sign, sign, smul_smul]
  exact F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d fun α β =>
    (ProbComp.eval (A n (d, F.encode d (α • F.generator d),
      F.encode d (β • F.generator d)))).bind fun zW =>
        PMF.pure (decide (zW = F.encode d ((α * β) • F.generator d)))

/-- Two-stage PPT forger in the no-oracle, random-message, single-key interactive confirmation
unforgeability game: given a `WordCDHInstance` with no signing, confirmation, or disavowal oracle,
stage 1 outputs a `WordForgeOutput` and stage 2 answers one confirmation challenge using its saved
state. -/
structure WordConfirmNoOracleForger (F : DecodablePrimeOrderGroupFamily) where
  /-- Stage 1: output candidate signature and saved state. -/
  forge : ℕ → WordCDHInstance F → ProbComp WordForgeOutput
  /-- Stage 2: respond to a confirmation challenge using the saved state. -/
  respond : ℕ → WordConfirmRespondInput → ProbComp (List Bool)

/-- A `WordConfirmNoOracleForger` is PPT when both stages are uniform strict PPT. -/
@[expose] def WordConfirmNoOracleForger.IsPPT {F : DecodablePrimeOrderGroupFamily}
    (A : WordConfirmNoOracleForger F) : Prop :=
  IsPPTOn (encProd encUnary F.encWordCDHInstance) encWordForgeOutput
      (fun x => A.forge x.1 x.2) ∧
    IsPPTOn (encProd encUnary encWordConfirmRespondInput) encBits
      (fun x => A.respond x.1 x.2)

/-- Extract the stage-1 candidate signature as a standalone word-level CDH adversary. -/
@[expose] noncomputable def WordConfirmNoOracleForger.toWordCDH
    {F : DecodablePrimeOrderGroupFamily} (A : WordConfirmNoOracleForger F) :
    ℕ → F.Desc × List Bool × List Bool → ProbComp (List Bool) :=
  fun n (d, pkW, mW) => WordForgeOutput.sigWord <$> A.forge n ⟨d, pkW, mW⟩

/-- `WordConfirmNoOracleForger.toWordCDH` is uniform strict PPT whenever `A` is PPT. -/
theorem WordConfirmNoOracleForger.isPPT_toWordCDH {F : DecodablePrimeOrderGroupFamily}
    {A : WordConfirmNoOracleForger F} (hA : A.IsPPT) :
    IsPPTOn F.toPrimeOrderGroupFamily.encWordCDHInput encBits
      (fun x => A.toWordCDH x.1 x.2) := by
  have _ := hA.1
  realize_ppt [WordConfirmNoOracleForger.toWordCDH]

/-- No-oracle, random-message, single-key interactive confirmation unforgeability game: `A` gets
`(pkW, mW)` sampled from `schnorrSigKeyGen` and `undeniableSampleElem` with no signing,
confirmation, or disavowal oracle, outputs `out : WordForgeOutput`, and passes one confirmation
challenge. -/
@[expose] noncomputable def undeniableConfirmForgeNoOracleGame (setup : ℕ → PMF F.Desc)
    (A : WordConfirmNoOracleForger F) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let (pkW, _) ← F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d
    let mW ← F.undeniableSampleElem n d
    let out ← A.forge n ⟨d, pkW, mW⟩
    let ch? ← F.undeniableConfirmChallenge n d mW
    match ch? with
    | none => return false
    | some ch =>
        let respW ← A.respond n ⟨out.stateWord, ch.challengeWord⟩
        return F.undeniableConfirmCheck ⟨d, pkW, out.sigWord, ch.aBits, ch.bBits, respW⟩

/-- Concrete bound reducing no-oracle, random-message interactive confirmation unforgeability to
`cdhWordGame`. -/
theorem succProbability_undeniableConfirmForgeNoOracleGame_le (setup : ℕ → PMF F.Desc)
    (A : WordConfirmNoOracleForger F) (n : ℕ) :
    Game.succProbability (F.undeniableConfirmForgeNoOracleGame setup A n) ≤
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup A.toWordCDH n) +
        (∑' d, setup n d * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹).toNNReal + 4 / 2 ^ n := by
  have hsum :
      (F.undeniableConfirmForgeNoOracleGame setup A n) true ≤
        (F.undeniableUUFNoOracleGame setup A.toWordCDH n) true +
          ((∑' d, setup n d * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹) + (2 / 2 ^ n : ℝ≥0)) := by
    simp only [undeniableConfirmForgeNoOracleGame, undeniableUUFNoOracleGame, Game.withSetup,
      PMF.bind_apply]
    rw [← one_mul ((2 / 2 ^ n : ℝ≥0) : ℝ≥0∞), ← PMF.tsum_coe (setup n), ← ENNReal.tsum_mul_right,
      ← tsum_add, ← tsum_add]
    refine tsum_le_tsum fun d => ?_
    rw [← mul_add, ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    simp only [WordConfirmNoOracleForger.toWordCDH,
      PrimeOrderGroupFamily.eval_schnorrSigKeyGen, F.eval_undeniableSampleElem, pmf_norm,
      F.isElem_and_some_beq_sign]
    refine Probability.PMF.bind_apply_le_add_const_on_support _ true fun x _ =>
      Probability.PMF.bind_apply_le_add_const_on_support _ true fun y _ =>
        Probability.PMF.bind_apply_le_add_const_on_support _ true fun out _ => ?_
    by_cases heq : out.sigWord = F.encode d (sign (x : ZMod (F.order d))
        ((y : ZMod (F.order d)) • F.generator d))
    · simp only [heq, decide_true, PMF.pure_apply_self]
      exact (PMF.coe_le_one _ _).trans le_self_add
    · simp only [heq, decide_false, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte, zero_add]
      have h2 : 2 ≤ F.order d := (F.prime_order d).two_le
      have hsound := ENNReal.coe_le_coe.mpr (F.succProbability_undeniableConfirmSound_le n d
        ((y : ZMod (F.order d)) • F.generator d) (x : ZMod (F.order d)) heq
        fun p => A.respond n ⟨out.stateWord, p.2⟩)
      rw [Game.coe_succProbability_ennreal, ENNReal.coe_add, ENNReal.coe_inv
        (by exact_mod_cast (by omega : F.order d - 1 ≠ 0)), ENNReal.coe_natCast] at hsound
      simpa only [undeniableConfirmSoundGame, pmf_norm] using hsound
  have hord_top : ∑' d, setup n d * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top <|
      (tsum_le_tsum fun d => mul_le_mul_of_nonneg_left (ENNReal.inv_le_one.mpr
        (by
          have h2 := (F.prime_order d).two_le
          exact_mod_cast (by omega : 1 ≤ F.order d - 1))) zero_le).trans_eq (by simp)
  have hnn :
      Game.succProbability (F.undeniableConfirmForgeNoOracleGame setup A n) ≤
        Game.succProbability (F.undeniableUUFNoOracleGame setup A.toWordCDH n) +
          (∑' d, setup n d * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹).toNNReal + 2 / 2 ^ n := by
    ennreal_to_nnreal [Game.succProbability, add_assoc] using hsum
  have huuf := F.succProbability_undeniableUUFNoOracleGame_le setup A.toWordCDH n
  calc Game.succProbability (F.undeniableConfirmForgeNoOracleGame setup A n)
      ≤ _ := hnn
    _ ≤ (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup A.toWordCDH n) +
          2 / 2 ^ n) + (∑' d, setup n d * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹).toNNReal +
          2 / 2 ^ n := by
          gcongr
    _ = _ := by ring

/-- **No-oracle, random-message, single-key interactive confirmation unforgeability under `CDH`:**
against a single public key with no signing, confirmation, or disavowal oracle, under `CDH setup`
no uniform strict PPT two-stage forger `WordConfirmNoOracleForger` outputs a candidate signature on
a random message and passes confirmation. -/
theorem CDH.undeniableConfirmForge_randMsg_noOracle {setup : ℕ → PMF F.Desc}
    (hCDH : F.toPrimeOrderGroupFamily.CDH setup)
    (A : WordConfirmNoOracleForger F) (hA : A.IsPPT) :
    Negligible fun n => Game.succProbability (F.undeniableConfirmForgeNoOracleGame setup A n) := by
  have hword : Negligible fun n =>
      Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup A.toWordCDH n) :=
    (F.cdh_iff_encoded setup).mp hCDH A.toWordCDH (WordConfirmNoOracleForger.isPPT_toWordCDH hA)
  have hord := hCDH.negligible_expected_inv_order
  have hpred_le (n : ℕ) :
      (∑' d, setup n d * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹).toNNReal ≤
        2 * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal := by
    have _ : ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top <|
        (tsum_le_tsum fun d => mul_le_mul_of_nonneg_left (ENNReal.inv_le_one.mpr
          (by exact_mod_cast (F.prime_order d).one_le)) zero_le).trans_eq (by simp)
    have hE : (∑' d, setup n d * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹) ≤
        2 * ∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun d => ?_
      rw [← mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      have hq2 : 2 ≤ F.order d := (F.prime_order d).two_le
      calc ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹
          = (F.order d : ℝ≥0∞) * (F.order d : ℝ≥0∞)⁻¹ * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (F.prime_order d).ne_zero)
              (ENNReal.natCast_ne_top _), one_mul]
        _ ≤ (2 * ((F.order d - 1 : ℕ) : ℝ≥0∞)) * (F.order d : ℝ≥0∞)⁻¹ *
              ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ zero_le) zero_le
            exact_mod_cast (by omega : F.order d ≤ 2 * (F.order d - 1))
        _ = 2 * (((F.order d - 1 : ℕ) : ℝ≥0∞) * ((F.order d - 1 : ℕ) : ℝ≥0∞)⁻¹) *
              (F.order d : ℝ≥0∞)⁻¹ := by ring
        _ = 2 * (F.order d : ℝ≥0∞)⁻¹ := by
            rw [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega))
              (ENNReal.natCast_ne_top _), mul_one]
    ennreal_to_nnreal using hE
  have hbound (n : ℕ) := (F.succProbability_undeniableConfirmForgeNoOracleGame_le setup A n).trans
    (add_le_add (add_le_add le_rfl (hpred_le n)) le_rfl)
  negligible using hbound

/-! ### Disavowal completeness and false-disavowal soundness -/

/-- Honest two-challenge disavowal experiment on `(d, m, x, zW)`: the verifier samples two
independent challenges via `undeniableConfirmChallenge`, the honest signer answers with
`undeniableSignWord`, and the verifier runs `undeniableDisavowCheck`. -/
@[expose] noncomputable def undeniableDisavowHonestGame (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) (zW : List Bool) : Game :=
  ProbComp.eval do
    let ch₁? ← F.undeniableConfirmChallenge n d (F.encode d m)
    let ch₂? ← F.undeniableConfirmChallenge n d (F.encode d m)
    match ch₁?, ch₂? with
    | some ch₁, some ch₂ =>
        match F.undeniableSignWord d (F.encScalar d x) ch₁.challengeWord,
            F.undeniableSignWord d (F.encScalar d x) ch₂.challengeWord with
        | some d₁W, some d₂W =>
            return F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d), zW,
              ch₁.aBits, ch₁.bBits, d₁W, ch₂.aBits, ch₂.bBits, d₂W⟩
        | _, _ => return false
    | _, _ => return false

/-- An honest signer never disavows a valid signature `encode d (sign x m)`. -/
theorem undeniableDisavowHonest_valid_eq_zero (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) :
    Game.succProbability (F.undeniableDisavowHonestGame n d m x (F.encode d (sign x m))) = 0 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  rw [Game.succProbability_eq_zero_iff]
  simp only [undeniableDisavowHonestGame, F.eval_undeniableConfirmChallenge, pmf_norm,
    undeniableSignWord_encode, undeniableDisavowCheck_encode, disavows_sign_iff, ne_eq,
    not_true_eq_false, and_false, decide_false, PMF.bind_const]

/-- Exact completeness of honest disavowal on canonical forgeries `zW = encode d z` with
`z ≠ sign x m`: because `undeniableConfirmChallenge` samples nonzero challenge scalars, honest
two-challenge disavowal fails with probability `0` (disavows with probability `1`). Non-canonical
`zW` fail `helem`, so non-canonical signature words can be neither confirmed nor disavowed. -/
theorem undeniableDisavowHonest_forgery_fail_eq_zero (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) {zW : List Bool} (helem : F.isElem (d, zW) = true)
    (hz : zW ≠ F.encode d (sign x m)) :
    Game.failProbability (F.undeniableDisavowHonestGame n d m x zW) = 0 := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  obtain ⟨z, _, rfl⟩ := F.exists_decode_eq_some_of_isElem helem
  have hz' : z ≠ sign x m := fun h => hz (congrArg (F.encode d) h)
  have heq : F.undeniableDisavowHonestGame n d m x (F.encode d z) = PMF.pure true := by
    simp only [undeniableDisavowHonestGame, F.eval_undeniableConfirmChallenge, pmf_norm,
      undeniableSignWord_encode, undeniableDisavowCheck_encode, disavows_sign_iff, hz', ne_eq,
      not_false_eq_true, and_true, PMF.bind_const]
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a₁ ha₁ => ?_).trans
      (PMF.bind_const _ _)
    refine (PMF.bind_congr_on_support _ _ (fun _ => PMF.pure true) fun a₂ ha₂ => ?_).trans
      (PMF.bind_const _ _)
    simp only [F.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha₁,
      F.natCast_ne_zero_of_mem_sampleNonzeroExp n d ha₂, not_false_eq_true, and_self, decide_true]
  simp only [heq, Game.failProbability, PMF.pure_apply, Bool.false_eq_true, ↓reduceIte,
    ENNReal.toNNReal_zero]

/-- Two-challenge false-disavowal game against an arbitrary cheating signer `D` on a valid
signature `(pk = x • g, z = sign x m)`. -/
@[expose] noncomputable def undeniableDisavowSoundGame (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d)) (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) :
    Game :=
  ProbComp.eval do
    let ch₁? ← F.undeniableConfirmChallenge n d (F.encode d m)
    let ch₂? ← F.undeniableConfirmChallenge n d (F.encode d m)
    match ch₁?, ch₂? with
    | some ch₁, some ch₂ =>
        let (d₁W, d₂W) ← D (d, ch₁.challengeWord, ch₂.challengeWord)
        return F.undeniableDisavowCheck ⟨d, F.encode d (x • F.generator d), F.encode d (sign x m),
          ch₁.aBits, ch₁.bBits, d₁W, ch₂.aBits, ch₂.bBits, d₂W⟩
    | _, _ => return false

/-- For any valid signature `sign x m` and any (even computationally unbounded) cheating signer `D`,
false disavowal succeeds with probability at most `((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ + 4 / 2 ^ n`. -/
theorem succProbability_undeniableDisavowSound_le (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d))
    (D : F.Desc × List Bool × List Bool → ProbComp (List Bool × List Bool)) :
    Game.succProbability (F.undeniableDisavowSoundGame n d m x D) ≤
      ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ + 4 / 2 ^ n := by
  have : Fact (F.order d).Prime := ⟨F.prime_order d⟩
  let g := F.generator d
  let step (a₁ b₁ a₂ b₂ : ZMod (F.order d)) : Game :=
    (ProbComp.eval (D (d, F.encode d (challenge g m a₁ b₁),
      F.encode d (challenge g m a₂ b₂)))).bind fun res =>
      PMF.pure <| F.undeniableDisavowCheck ⟨d, F.encode d (x • g), F.encode d (sign x m),
        F.encScalar d a₁, F.encScalar d b₁, res.1, F.encScalar d a₂, F.encScalar d b₂, res.2⟩
  let exactGame : Game :=
    (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u₁ =>
      (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b₁ =>
        (PMF.uniformOfFintype (ZMod (F.order d))ˣ).bind fun u₂ =>
          (PMF.uniformOfFintype (ZMod (F.order d))).bind fun b₂ => step u₁ b₁ u₂ b₂
  have hadv : Game.advantage (F.undeniableDisavowSoundGame n d m x D) exactGame ≤ 4 / 2 ^ n := by
    refine le_trans ?_ (by ring : (2 : ℝ≥0) / 2 ^ n + 2 / 2 ^ n = 4 / 2 ^ n).le
    simp only [undeniableDisavowSoundGame, F.eval_undeniableConfirmChallenge, pmf_norm]
    game_trans using [F.advantage_bind_sampleNonzeroExp_sampleExp_le n d fun a₁ b₁ =>
        (ProbComp.eval (F.sampleNonzeroExp n d)).bind fun a₂ =>
          (ProbComp.eval (F.sampleExp n d)).bind fun b₂ => step a₁ b₁ a₂ b₂,
      by peel_binds u₁ b₁; exact F.advantage_bind_sampleNonzeroExp_sampleExp_le n d (step u₁ b₁)]
  have hexact : Game.succProbability exactGame ≤ ((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ := by
    refine F.succProbability_le_inv_order_pred d ?_
    obtain ⟨μ, rfl⟩ := F.smul_generator_surjective d m
    simp only [exactGame, step, g]
    refine PMF.bind_apply_le_on_support _ fun u₁ _ => ?_
    rw [← Probability.PMF.uniformOfFintype_bind_sub_right ((u₁ : ZMod (F.order d)) * μ)]
    refine PMF.bind_apply_le_on_support _ fun v₁ _ => ?_
    rw [PMF.bind_comm, ← Probability.PMF.uniformOfFintype_bind_bind_sub_right _
      (fun u₂ : (ZMod (F.order d))ˣ => (u₂ : ZMod (F.order d)) * μ)]
    simp_rw [challenge_smul_sub]
    refine PMF.bind_apply_le_on_support _ fun v₂ _ => ?_
    rw [PMF.bind_comm]
    refine PMF.bind_apply_le_on_support _ fun res _ => ?_
    cases h1 : F.decode d res.1 with
    | none => simp [undeniableDisavowCheck, isElem, h1, PMF.bind_const]
    | some d₁ =>
      cases h2 : F.decode d res.2 with
      | none => simp [undeniableDisavowCheck, isElem, h2, PMF.bind_const]
      | some d₂ =>
        simp only [F.encode_eq_of_decode_eq_some h1, F.encode_eq_of_decode_eq_some h2,
          undeniableDisavowCheck_encode]
        by_cases hδ₁ : d₁ - sign x (v₁ • F.generator d) = 0
        · have hfalse (u₂ : (ZMod (F.order d))ˣ) :
              ¬ Disavows (x • F.generator d) (sign x (μ • F.generator d))
                (u₁ : ZMod (F.order d)) (v₁ - (u₁ : ZMod (F.order d)) * μ)
                (u₂ : ZMod (F.order d)) (v₂ - (u₂ : ZMod (F.order d)) * μ) d₁ d₂ := by
            rw [disavows_iff_of_valid (F.generator d) (μ • F.generator d), challenge_smul_sub]
            exact fun ⟨hne, _⟩ => hne (sub_eq_zero.mp hδ₁)
          simp [hfalse]
        · refine (PMF.uniformOfFintype_bind_pure_apply_true_le
            fun u₂ h₁' u₂' h₂' => Units.ext <| by
            have d₁' := (disavows_iff_of_valid (F.generator d) (μ • F.generator d) ..).mp
              (of_decide_eq_true h₁').2.2
            have d₂' := (disavows_iff_of_valid (F.generator d) (μ • F.generator d) ..).mp
              (of_decide_eq_true h₂').2.2
            rw [challenge_smul_sub, challenge_smul_sub] at d₁' d₂'
            exact smul_left_injective _ hδ₁ (d₁'.2.2.trans d₂'.2.2.symm)).trans_eq
            (by simp [ZMod.card_units_eq_totient, Nat.totient_prime (F.prime_order d)])
  exact (Game.succProbability_le_add_of_advantage_le hadv).trans (add_le_add hexact le_rfl)

/-- Repeated `k`-round adaptive stateful disavowal against a cheating signer `D` on an arbitrary
candidate signature word `zW`. Rejects malformed message words via `F.isElem (d, mW)` and stops
with `false` on the first rejected exchange. -/
@[expose] noncomputable def undeniableDisavowMultiRun (n : ℕ) (d : F.Desc) (pkW mW zW : List Bool)
    (D : F.Desc × List Bool × List Bool × List Bool →
      ProbComp ((List Bool × List Bool) × List Bool))
    (k : ℕ) (st : List Bool) : ProbComp Bool :=
  if F.isElem (d, mW) then
    Game.seqMultiRun (fun st' => do
      let ch₁? ← F.undeniableConfirmChallenge n d mW
      let ch₂? ← F.undeniableConfirmChallenge n d mW
      match ch₁?, ch₂? with
      | some ch₁, some ch₂ =>
          let ((d₁W, d₂W), st'') ← D (d, st', ch₁.challengeWord, ch₂.challengeWord)
          return (F.undeniableDisavowCheck ⟨d, pkW, zW, ch₁.aBits, ch₁.bBits, d₁W,
            ch₂.aBits, ch₂.bBits, d₂W⟩, st'')
      | _, _ => return (false, st')) k st
  else pure false

/-- False-disavowal probability over `k` sequential adaptive repetitions is at most
`(((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ + 4 / 2 ^ n) ^ k`. -/
theorem succProbability_undeniableDisavowMultiSound_le (n : ℕ) (d : F.Desc) (m : F.Carrier d)
    (x : ZMod (F.order d))
    (D : F.Desc × List Bool × List Bool × List Bool →
      ProbComp ((List Bool × List Bool) × List Bool))
    (k : ℕ) (st : List Bool) :
    Game.succProbability
        (ProbComp.eval (F.undeniableDisavowMultiRun n d
          (F.encode d (x • F.generator d)) (F.encode d m) (F.encode d (sign x m)) D k st)) ≤
      (((F.order d - 1 : ℕ) : ℝ≥0)⁻¹ + 4 / 2 ^ n) ^ k := by
  simp only [undeniableDisavowMultiRun, F.isElem_encode, ↓reduceIte]
  exact Game.succProbability_seqMultiRun_le _ (fun st' => by
    simpa only [undeniableDisavowSoundGame, F.eval_undeniableConfirmChallenge, pmf_norm] using
      F.succProbability_undeniableDisavowSound_le n d m x fun p =>
        Prod.fst <$> D (p.1, st', p.2.1, p.2.2)) k st

/-- Over `n` sequential repetitions on groups with `2 < F.order (d n)` eventually, false-disavowal
probability against any cheating signer is unconditionally negligible (at most `(3 / 4) ^ n`
eventually for `n ≥ 4`). -/
theorem negligible_undeniableDisavowMultiSound (d : ℕ → F.Desc)
    (hd : ∀ᶠ n in Filter.atTop, 2 < F.order (d n))
    (m : ∀ n, F.Carrier (d n)) (x : ∀ n, ZMod (F.order (d n)))
    (D : ℕ → F.Desc × List Bool × List Bool × List Bool →
      ProbComp ((List Bool × List Bool) × List Bool))
    (st : ℕ → List Bool) :
    Negligible fun n => Game.succProbability (ProbComp.eval
      (F.undeniableDisavowMultiRun n (d n) (F.encode (d n) (x n • F.generator (d n)))
        (F.encode (d n) (m n)) (F.encode (d n) (sign (x n) (m n))) (D n) n (st n))) :=
  F.negligible_inv_order_pred_add_div_pow_two_pow d hd (by norm_num : 4 * 4 ≤ 2 ^ 4) _ fun n =>
    F.succProbability_undeniableDisavowMultiSound_le n (d n) (m n) (x n) (D n) n (st n)

/-! ### Single-key, no-oracle, random-message batch invisibility under `DDH` -/

/-- Word-level distinguisher receiving a `WordBatchInvisNoOracleInput` for a single public key
with random messages and no signing, confirmation, or disavowal oracle. -/
abbrev WordBatchInvisNoOracleDistinguisher (F : DecodablePrimeOrderGroupFamily) : Type :=
  WordBatchInvisNoOracleInput F → ProbComp Bool

/-- A `WordBatchInvisNoOracleDistinguisher` is PPT when one uniform strict PPT machine reads
`encWordBatchInvisNoOracleInput`. -/
@[expose] def WordBatchInvisNoOracleDistinguisher.IsPPT {F : DecodablePrimeOrderGroupFamily}
    (D : WordBatchInvisNoOracleDistinguisher F) : Prop :=
  IsPPTOn F.encWordBatchInvisNoOracleInput encBool D

/-- Single-key, no-oracle, random-message batch invisibility real game with `count n` signed
random messages under one key. -/
@[expose] noncomputable def undeniableBatchInvisSingleKeyNoOracleRealGame
    (setup : ℕ → PMF F.Desc) (count : ℕ → ℕ)
    (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let (pkW, skW) ← F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d
    let msgs ← OracleComp.replicate (count n) (F.undeniableSampleElem n d)
    let pairs := msgs.map fun mW => (mW, (F.undeniableSignWord d skW mW).getD [])
    D ⟨n, d, pkW, pairs⟩

/-- Single-key, no-oracle, random-message batch invisibility random game with `count n`
independent random `(mᵢ, zᵢ)` pairs under one key. -/
@[expose] noncomputable def undeniableBatchInvisSingleKeyNoOracleRandGame
    (setup : ℕ → PMF F.Desc) (count : ℕ → ℕ)
    (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let (pkW, _) ← F.toPrimeOrderGroupFamily.schnorrSigKeyGen n d
    let pairs ← OracleComp.replicate (count n) do
      let mW ← F.undeniableSampleElem n d
      let zW ← F.undeniableSampleElem n d
      return (mW, zW)
    D ⟨n, d, pkW, pairs⟩

/-- Thin typed view turning a `WordBatchInvisNoOracleDistinguisher` into a
`PrimeOrderGroupFamily.SingleSecretMultiDDHDistinguisher` via word encoding. -/
@[expose] noncomputable def WordBatchInvisNoOracleDistinguisher.toSingleSecretMultiDDH
    {F : DecodablePrimeOrderGroupFamily} (D : WordBatchInvisNoOracleDistinguisher F) :
    F.toPrimeOrderGroupFamily.SingleSecretMultiDDHDistinguisher :=
  fun n d u pairs =>
    D ⟨n, d, F.encode d u, pairs.map fun p => (F.encode d p.1, F.encode d p.2)⟩

/-- `WordBatchInvisNoOracleDistinguisher.toSingleSecretMultiDDH` preserves uniform strict PPT. -/
theorem WordBatchInvisNoOracleDistinguisher.isPPT_toSingleSecretMultiDDH
    {F : DecodablePrimeOrderGroupFamily} {D : WordBatchInvisNoOracleDistinguisher F}
    (hD : D.IsPPT) : D.toSingleSecretMultiDDH.IsPPT := by
  rw [PrimeOrderGroupFamily.SingleSecretMultiDDHDistinguisher.isPPT_iff]
  refine hD.preprocess
    ((ComputableInPolyTime.id'
      (encIn := F.toPrimeOrderGroupFamily.encSingleSecretMultiDDHInput)).of_enc_eq fun x => ?_)
  rw [PrimeOrderGroupFamily.encSingleSecretMultiDDHInput_apply,
    encWordBatchInvisNoOracleInput_apply, PrimeOrderGroupFamily.encList_encCarrierPair]
  rfl

private theorem advantage_sampleExp_replicate_le {τ : Type} [Fintype τ] [Nonempty τ]
    (n : ℕ) (d : F.Desc) (k : ℕ) (sampler : ProbComp τ) {c : ℝ≥0}
    (hc : ∀ cont : τ → Game,
      Game.advantage ((ProbComp.eval sampler).bind cont)
        ((PMF.uniformOfFintype τ).bind cont) ≤ c)
    (cont : ZMod (F.order d) → List τ → Game) :
    Game.advantage
      ((ProbComp.eval (F.sampleExp n d)).bind fun x =>
        (ProbComp.eval (OracleComp.replicate k sampler)).bind (cont x))
      ((PMF.uniformOfFintype (ZMod (F.order d))).bind fun α =>
        (PMF.uniformOfFintype (Fin k → τ)).bind fun tuple => cont α (List.ofFn tuple)) ≤
      1 / 2 ^ n + (k : ℝ≥0) * c := by
  game_trans using [
    F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d fun α =>
      (ProbComp.eval (OracleComp.replicate k sampler)).bind (cont α),
    by peel_binds α
       exact Game.advantage_replicate_uniform_le k sampler hc (cont α)]

private theorem undeniableBatchInvisSingleKeyNoOracleReal_adv_exact (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) :
    Game.advantage (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n)
      (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup count
        D.toSingleSecretMultiDDH n) ≤
      (1 + count n : ℝ≥0) / 2 ^ n := by
  unfold undeniableBatchInvisSingleKeyNoOracleRealGame
    PrimeOrderGroupFamily.singleSecretMultiDDHRealGame Game.withSetup
  simp only [PMF.monad_bind_eq_bind]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  have hmsgs :
      OracleComp.replicate (count n) (F.undeniableSampleElem n d) =
        (List.map fun y : ZMod (F.order d) => F.encode d (y • F.generator d)) <$>
          OracleComp.replicate (count n)
            ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d) := by
    rw [← OracleComp.replicate_map]
    congr 1
    simp only [undeniableSampleElem, F.smul_encode, bind_pure_comp, Functor.map_map]
  have hsign (α : ZMod (F.order d)) (ys : List (ZMod (F.order d))) :
      (ys.map fun y => (F.encode d (y • F.generator d),
          (F.undeniableSignWord d (F.encScalar d α) (F.encode d (y • F.generator d))).getD [])) =
        ys.map fun y =>
          (F.encode d (y • F.generator d), F.encode d ((α * y) • F.generator d)) := by
    refine List.map_congr_left fun y _ => ?_
    simp only [undeniableSignWord_encode, Option.getD_some, sign, smul_smul]
  simp only [hmsgs, PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
    PrimeOrderGroupFamily.multiDDHRealTupleLaw,
    WordBatchInvisNoOracleDistinguisher.toSingleSecretMultiDDH, pmf_norm, List.map_map,
    List.map_ofFn, hsign]
  have hrep := F.advantage_sampleExp_replicate_le n d (count n)
    ((Nat.cast : ℕ → ZMod (F.order d)) <$> F.sampleExp n d)
    (fun k => by
      simpa only [pmf_norm] using F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_le n d k)
    fun α ys => ProbComp.eval (D ⟨n, d, F.encode d (α • F.generator d),
      ys.map fun y =>
        (F.encode d (y • F.generator d), F.encode d ((α * y) • F.generator d))⟩)
  simp only [List.map_ofFn, Function.comp_def] at hrep
  exact hrep.trans_eq (by ring)

private theorem undeniableBatchInvisSingleKeyNoOracleRand_adv_exact (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) :
    Game.advantage
      (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup count
        D.toSingleSecretMultiDDH n)
      (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n) ≤
        (1 + 2 * count n : ℝ≥0) / 2 ^ n := by
  rw [Game.advantage_comm]
  unfold undeniableBatchInvisSingleKeyNoOracleRandGame
    PrimeOrderGroupFamily.singleSecretMultiDDHRandomGame Game.withSetup
  simp only [PMF.monad_bind_eq_bind]
  refine Game.advantage_bind_le_nnreal (setup n) _ _ fun d => ?_
  let pairSample : ProbComp (ZMod (F.order d) × ZMod (F.order d)) := do
    let a ← F.sampleExp n d
    let b ← F.sampleExp n d
    return ((a : ZMod (F.order d)), (b : ZMod (F.order d)))
  have hsub :
      (OracleComp.replicate (count n) do
        let mW ← F.undeniableSampleElem n d
        let zW ← F.undeniableSampleElem n d
        return (mW, zW)) =
      (List.map fun p : ZMod (F.order d) × ZMod (F.order d) =>
        (F.encode d (p.1 • F.generator d), F.encode d (p.2 • F.generator d))) <$>
        OracleComp.replicate (count n) pairSample := by
    rw [← OracleComp.replicate_map]
    congr 1
    simp only [undeniableSampleElem, pairSample, F.smul_encode, map_bind, map_pure, bind_assoc,
      pure_bind]
  simp only [hsub, PrimeOrderGroupFamily.eval_schnorrSigKeyGen,
    PrimeOrderGroupFamily.multiDDHRandomTupleLaw,
    WordBatchInvisNoOracleDistinguisher.toSingleSecretMultiDDH, pmf_norm, List.map_ofFn]
  have hrep := F.advantage_sampleExp_replicate_le n d (count n) pairSample
    (fun k => by
      rw [← PMF.uniformOfFintype_prod]
      simpa only [pairSample, pmf_norm] using
        F.toPrimeOrderGroupFamily.advantage_bind_sampleExp_pair_le n d fun a b => k (a, b))
    fun α ps => ProbComp.eval (D ⟨n, d, F.encode d (α • F.generator d),
      ps.map fun p => (F.encode d (p.1 • F.generator d), F.encode d (p.2 • F.generator d))⟩)
  simp only [List.map_ofFn, Function.comp_def] at hrep
  exact hrep.trans_eq (by ring)

private theorem advantage_undeniableBatchInvisSingleKeyNoOracle_le_singleSecretMultiDDH
    (setup : ℕ → PMF F.Desc) (count : ℕ → ℕ) (D : WordBatchInvisNoOracleDistinguisher F)
    (n : ℕ) :
    Game.advantage (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRealGame setup count
          D.toSingleSecretMultiDDH n)
        (F.toPrimeOrderGroupFamily.singleSecretMultiDDHRandomGame setup count
          D.toSingleSecretMultiDDH n) +
        (2 + 3 * count n : ℝ≥0) / 2 ^ n := by
  game_trans using [F.undeniableBatchInvisSingleKeyNoOracleReal_adv_exact setup count D n, le_rfl,
    F.undeniableBatchInvisSingleKeyNoOracleRand_adv_exact setup count D n]

/-- Concrete `DDH` reduction bound for single-key, no-oracle, random-message batch signature
invisibility, obtained directly from `PrimeOrderGroupFamily.advantage_singleSecretMultiDDHGame_le`
and the two sampling hops. -/
theorem advantage_undeniableBatchInvisSingleKeyNoOracle_le_ddh (setup : ℕ → PMF F.Desc)
    (count : ℕ → ℕ) (D : WordBatchInvisNoOracleDistinguisher F) (n : ℕ) :
    Game.advantage (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n) ≤
      Game.advantage
        (F.toPrimeOrderGroupFamily.ddhRealGame setup
          (F.toPrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher count
            D.toSingleSecretMultiDDH) n)
        (F.toPrimeOrderGroupFamily.ddhRandomGame setup
          (F.toPrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher count
            D.toSingleSecretMultiDDH) n) +
        (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        (2 + 7 * count n : ℝ≥0) / 2 ^ n := by
  have hsingle := F.advantage_undeniableBatchInvisSingleKeyNoOracle_le_singleSecretMultiDDH
    setup count D n
  have hmulti := F.toPrimeOrderGroupFamily.advantage_singleSecretMultiDDHGame_le setup count
    D.toSingleSecretMultiDDH n
  calc
    Game.advantage (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n)
      ≤ (Game.advantage
          (F.toPrimeOrderGroupFamily.ddhRealGame setup
            (F.toPrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher count
              D.toSingleSecretMultiDDH) n)
          (F.toPrimeOrderGroupFamily.ddhRandomGame setup
            (F.toPrimeOrderGroupFamily.singleSecretMultiDDHToDDHDistinguisher count
              D.toSingleSecretMultiDDH) n) +
          (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
          (4 * count n : ℝ≥0) / 2 ^ n) +
          (2 + 3 * count n : ℝ≥0) / 2 ^ n :=
        hsingle.trans (add_le_add hmulti le_rfl)
    _ = _ := by ring

/-- **Single-key, no-oracle, random-message batch signature invisibility under `DDH`:** for any
polynomial-time batch count `count : ℕ → ℕ`, under `F.toPrimeOrderGroupFamily.DDH setup` every
uniform strict PPT distinguisher has negligible advantage distinguishing `count n` signed random
messages under a single public key from independent random pairs (without signing, confirmation,
or disavowal oracles). -/
theorem DDH.undeniableBatchInvis_singleKey_randMsg_noOracle {setup : ℕ → PMF F.Desc}
    (hDDH : F.toPrimeOrderGroupFamily.DDH setup) {count : ℕ → ℕ}
    (hcount : ComputableInPolyTime count encUnary encUnary)
    (D : WordBatchInvisNoOracleDistinguisher F) (hD : D.IsPPT) :
    Negligible fun n =>
      Game.advantage (F.undeniableBatchInvisSingleKeyNoOracleRealGame setup count D n)
        (F.undeniableBatchInvisSingleKeyNoOracleRandGame setup count D n) := by
  have hsingle := PrimeOrderGroupFamily.DDH.singleSecretMultiDDH hDDH hcount
    D.toSingleSecretMultiDDH (D.isPPT_toSingleSecretMultiDDH hD)
  negligible using
    F.advantage_undeniableBatchInvisSingleKeyNoOracle_le_singleSecretMultiDDH setup count D

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
