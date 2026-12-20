/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CCA
public import CslibFrontier.Crypto.Computational.WordSignature.OneTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.HiddenBit
import CslibFrontier.Crypto.Protocols.PKE.TagCHK
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# The word-level Canetti–Halevi–Katz / Kiltz IND-CCA2 transform

This module instantiates the Canetti–Halevi–Katz / Kiltz transform from
`CslibFrontier.Crypto.Protocols.PKE.TagCHK` over a uniform word-level tag-based public-key bit
encryption family (`WordTagPKE`) and a uniform word-level signature scheme (`WordSignatureScheme`),
certifies both reductions as uniform strict oracle PPT programs (`isPPT_wordCca2ToSelTag`,
`isOraclePPT_wordCca2ToForger`), and proves asymptotic single-challenge adaptive chosen-ciphertext
security `Cslib.Crypto.Encryption.INDCCA2` from selective-tag weak CCA security
(`WordTagPKE.SelTagCCA`) and strong one-time unforgeability (`WordSignatureScheme.OneTimeSUFCMA`)
([CanettiHaleviKatz2004], Section 3, Theorem 1, pp. 7–8 in IACR ePrint 2003/182; [Kiltz2006],
Section 3.2, pp. 586–588, and Section 4.1, Theorem 1, p. 591 in LNCS 3876).

Ciphertexts are framed bit-string triples `delimit vk ++ (delimit ct ++ sig)` matching
`enc_structure` on `CHKCiphertext`. `wordDecrypt` checks canonical framing before verifying the
one-time signature and invoking `T.decrypt`, so malformed encodings that decode to the challenge
ciphertext cannot bypass `Encryption.cca2Phase2Oracle`'s exact-word challenge rejection guard.

## Main definitions

* `Cslib.Crypto.Protocols.TagPKE.encTagEncryptInput`,
  `Cslib.Crypto.Protocols.TagPKE.encTagDecryptInput`: named input encodings for tag-based
  encryption and decryption.
* `Cslib.Crypto.Protocols.WordTagPKE`, `Cslib.Crypto.Protocols.WordTagPKE.Correct`,
  `Cslib.Crypto.Protocols.WordTagPKE.IsEfficient`: word-level tag-based public-key bit encryption
  family, correctness, and uniform strict PPT efficiency.
* `Cslib.Crypto.Protocols.WordSelTagAdversary`,
  `Cslib.Crypto.Protocols.WordSelTagAdversary.IsPPT`,
  `Cslib.Crypto.Protocols.WordTagPKE.selTagOracle`,
  `Cslib.Crypto.Protocols.WordTagPKE.selTagGame`,
  `Cslib.Crypto.Protocols.WordTagPKE.SelTagCCA`: word-level selective-tag weak CCA adversaries,
  experiment, and asymptotic security notion.
* `Cslib.Crypto.Protocols.TagPKE.wordKeyGen`, `Cslib.Crypto.Protocols.TagPKE.wordEncrypt`,
  `Cslib.Crypto.Protocols.TagPKE.wordDecrypt`: the word-level CHK bit encryption scheme.
* `Cslib.Crypto.Protocols.TagPKE.wordCca2ToSelTag`,
  `Cslib.Crypto.Protocols.TagPKE.wordCca2ToForger`: the certified word-level selective-tag and
  strong one-time forgery reductions.

## Main results

* `Cslib.Crypto.Protocols.WordTagPKE.SelTagCCA.negligible`: negligible selective-tag guessing
  advantage for every strict oracle-PPT `WordSelTagAdversary`.
* `Cslib.Crypto.Protocols.TagPKE.word_correct`: decryption correctness of the word-level CHK scheme
  from `WordTagPKE.Correct` and `WordSignatureScheme.verify_sign`.
* `Cslib.Crypto.Protocols.TagPKE.isPPTOn_wordKeyGen`,
  `Cslib.Crypto.Protocols.TagPKE.isPPTOn_wordEncrypt`,
  `Cslib.Crypto.Protocols.TagPKE.computableInPolyTime_wordDecrypt`: uniform strict PPT and
  deterministic polynomial-time certificates for the word-level CHK algorithms.
* `Cslib.Crypto.Protocols.TagPKE.isPPT_wordCca2ToSelTag`,
  `Cslib.Crypto.Protocols.TagPKE.isOraclePPT_wordCca2ToForger`: uniform strict oracle PPT
  certificates for the selective-tag and strong one-time forgery reductions.
* `Cslib.Crypto.Protocols.TagPKE.isQueryBounded_wordCca2ToSelTag_phase1`,
  `Cslib.Crypto.Protocols.TagPKE.isQueryBounded_wordCca2ToSelTag_phase2`,
  `Cslib.Crypto.Protocols.TagPKE.isQueryBounded_wordCca2ToForger`: concrete query-count upper
  bounds for `wordCca2ToSelTag` and `wordCca2ToForger`.
* `Cslib.Crypto.Protocols.TagPKE.advantage_cca2Game_word_le`: concrete pointwise IND-CCA2
  advantage bound supporting `word_indcca2`.
* `Cslib.Crypto.Protocols.TagPKE.word_indcca2`: asymptotic `Encryption.INDCCA2` security of the
  word-level CHK transform from `WordTagPKE.SelTagCCA`, `WordSignatureScheme.OneTimeSUFCMA`, and a
  polynomial-time injective verification-key-to-tag encoding `encodeVK`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 12.1 (Attack Game 12.1 and Definition 12.2, pp. 467–468), Section 13.1.1 (Attack
  Game 13.2 and Definition 13.3, p. 530), and Chapter 14 (Definition 14.2, p. 584).
* [R. Canetti, S. Halevi, J. Katz, *Chosen-Ciphertext Security from Identity-Based
  Encryption*][CanettiHaleviKatz2004], EUROCRYPT 2004, LNCS 3027, pp. 207–222; Section 3,
  Theorem 1 (pp. 7–8 in IACR ePrint 2003/182).
* [E. Kiltz, *Chosen-Ciphertext Security from Tag-Based Encryption*][Kiltz2006], TCC 2006, LNCS
  3876, pp. 581–600; Section 3.2 (pp. 586–588, experiment on p. 587) and Section 4.1, Theorem 1
  (p. 591).
-/

public section

namespace Cslib.Crypto.Protocols

open Probability Turing.MultiTapeTM
open Cslib.Encoding (delimit undelimit dropDelimited undelimit_delimit_append
  dropDelimited_delimit_append)
open scoped NNReal Encryption

/-! ### Word-level tag-based public-key bit encryption and selective-tag weak CCA -/

/-- Input `(1ⁿ, pk, tag, μ)` of word-level tag-based bit encryption: unary security parameter `n`,
public key `pk`, tag `tag`, and bit `μ`. The first three parts are framed; `μ` sits unframed at the
tail. -/
abbrev TagPKE.encTagEncryptInput : ℕ × List Bool × List Bool × Bool ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits encBool))

/-- Input `(1ⁿ, sk, pk, tag, ct)` of word-level tag-based decryption: unary security parameter `n`,
secret key `sk`, public key `pk`, tag `tag`, and ciphertext body `ct`. The first four parts are
framed; `ct` sits unframed at the tail. -/
abbrev TagPKE.encTagDecryptInput : ℕ × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))

/-- A uniform word-level tag-based public-key bit encryption family ([Kiltz2006], Section 3.2,
pp. 586–588 in LNCS 3876): keys, tags, and ciphertext bodies are bit strings (`List Bool`). -/
structure WordTagPKE where
  /-- Sample a public key and secret key `(pk, sk)` at security parameter `n`. -/
  keyGen : ℕ → ProbComp (List Bool × List Bool)
  /-- Encrypt a bit `μ` under public key `pk` and tag `tag` at security parameter `n`. -/
  encrypt : ℕ → List Bool → List Bool → Bool → ProbComp (List Bool)
  /-- Deterministically decrypt ciphertext body `ct` under `(sk, pk, tag)` at security parameter
  `n`. -/
  decrypt : ℕ → List Bool → List Bool → List Bool → List Bool → Option Bool

namespace WordTagPKE

/-- Correctness of a word-level tag-based bit encryption family: every honestly encrypted bit under
every tag and supported key pair decrypts to itself. -/
@[expose] def Correct (T : WordTagPKE) : Prop :=
  ∀ n, ∀ keys ∈ (ProbComp.eval (T.keyGen n)).support, ∀ tag μ,
    ∀ ct ∈ (ProbComp.eval (T.encrypt n keys.1 tag μ)).support,
      T.decrypt n keys.2 keys.1 tag ct = some μ

/-- Uniform strict PPT efficiency of key generation, encryption, and deterministic decryption of a
`WordTagPKE` family. -/
structure IsEfficient (T : WordTagPKE) : Prop where
  /-- Key generation is uniform strict PPT in the unary security parameter. -/
  keyGen : IsPPTOn encUnary (encProd encBits encBits) T.keyGen
  /-- Encryption is uniform strict PPT in `(1ⁿ, pk, tag, μ)`. -/
  encrypt : IsPPTOn TagPKE.encTagEncryptInput encBits
    (fun p => T.encrypt p.1 p.2.1 p.2.2.1 p.2.2.2)
  /-- Decryption is deterministic polynomial-time in `(1ⁿ, sk, pk, tag, ct)`. -/
  decrypt : ComputableInPolyTime
    (fun p => T.decrypt p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    TagPKE.encTagDecryptInput (encSilentOption encBool)

end WordTagPKE

/-- A uniform two-phase selective-tag weak chosen-ciphertext adversary on bit words ([Kiltz2006],
Section 3.2, pp. 586–588 in LNCS 3876): it commits to the challenge tag and initial state before
seeing `pk`, then runs `phase1` and `phase2` with `FunctionOracleComp Unit` access to the
tag-restricted decryption oracle (encoding query `(tag', ct')` as `delimit tag' ++ ct'` and reply
`Option Bool` via `encSilentOption encBool`). -/
structure WordSelTagAdversary where
  /-- Commit to `(challengeTag, st0)` at unary security parameter `n` before seeing `pk`. -/
  commit : ℕ → ProbComp (List Bool × List Bool)
  /-- Phase 1: given `n`, saved state `st0`, and `pk`, query the tag-restricted decryption oracle
  and output updated state `st1`. -/
  phase1 : ℕ → List Bool → List Bool → FunctionOracleComp Unit (List Bool)
  /-- Phase 2: given `n`, saved state `st1`, and challenge body `ct`, query the tag-restricted
  decryption oracle and guess the hidden bit. -/
  phase2 : ℕ → List Bool → List Bool → FunctionOracleComp Unit Bool

/-- Uniform strict oracle PPT admissibility of all three stages of a `WordSelTagAdversary`. -/
structure WordSelTagAdversary.IsPPT (A : WordSelTagAdversary) : Prop where
  /-- Tag commitment is uniform strict PPT in the unary security parameter. -/
  commit : IsPPTOn encUnary (encProd encBits encBits) A.commit
  /-- Phase 1 is uniform strict oracle PPT in `(1ⁿ, st0, pk)`. -/
  phase1 : IsOraclePPTOn (Operation := Unit) Encryption.encGuessInput encBits
    (fun p => A.phase1 p.1 p.2.1 p.2.2)
  /-- Phase 2 is uniform strict oracle PPT in `(1ⁿ, st1, ct)`. -/
  phase2 : IsOraclePPTOn (Operation := Unit) Encryption.encGuessInput encBool
    (fun p => A.phase2 p.1 p.2.1 p.2.2)

namespace WordTagPKE

/-- Word-level tag-restricted decryption oracle: unpacks `request.2` into `(qTag, qCt)` via
`undelimit` / `dropDelimited`, refuses queries with `qTag = tag` by returning `[]`, and otherwise
returns `encSilentOption encBool (T.decrypt n sk pk qTag qCt)`. -/
@[expose] def selTagOracle (T : WordTagPKE) (n : ℕ) (sk pk tag : List Bool)
    (request : Unit × List Bool) : StateT Unit ProbComp (List Bool) := fun s =>
  let qTag := undelimit request.2
  let qCt := dropDelimited request.2
  pure (if qTag == tag then [] else encSilentOption encBool (T.decrypt n sk pk qTag qCt), s)

/-- Word-level selective-tag weak CCA experiment ([Kiltz2006], Section 3.2, p. 587 in LNCS 3876):
outputs whether the adversary guessed the uniform hidden bit encrypted under its committed
challenge tag. -/
@[expose] noncomputable def selTagGame (T : WordTagPKE) (A : WordSelTagAdversary) (n : ℕ) :
    Experiment := do
  let (tag, st0) ← A.commit n
  let (pk, sk) ← T.keyGen n
  let decO := T.selTagOracle n sk pk tag
  let st1 ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) decO)
    (A.phase1 n st0 pk)).run ()
  let μ ← ProbComp.uniform Bool
  let ct ← T.encrypt n pk tag μ
  let μ' ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k)) decO)
    (A.phase2 n st1.1 ct)).run ()
  return (μ'.1 == μ)

/-- Selective-tag weak chosen-ciphertext security (`SelTagCCA`) for a word-level tag-based
public-key bit encryption family against uniform strict oracle-PPT adversaries ([Kiltz2006],
Section 3.2, pp. 586–588, experiment `Exp^{tbe-stag-cca}` on p. 587 in LNCS 3876): every strict
oracle-PPT `WordSelTagAdversary` has negligible guessing advantage in `selTagGame`. Specialized to
single-bit messages (`Bool`, with a uniform hidden bit `μ ← Bool` in place of adversary-chosen
equal-length `(M₀, M₁)`), bit-string tags and ciphertexts, and uniform strict oracle-PPT
adversaries with framed `(tag, ct)` queries. -/
@[expose] def SelTagCCA (T : WordTagPKE) : Prop :=
  Game.Indistinguishable
    (fun A n => ProbComp.eval (T.selTagGame A n))
    (fun _ _ => PMF.uniformOfFintype Bool)
    WordSelTagAdversary.IsPPT

/-- Selective-tag weak CCA security gives negligible guessing advantage for every strict oracle-PPT
adversary. -/
theorem SelTagCCA.negligible {T : WordTagPKE} (h : T.SelTagCCA)
    (A : WordSelTagAdversary) (hA : A.IsPPT) :
    Negligible (fun n => Game.guessingAdvantage (ProbComp.eval (T.selTagGame A n))) :=
  h A hA

end WordTagPKE

/-! ### Word-level CHK encodings, decoders, and scheme -/

namespace TagPKE

private dec_structure encWordCHKCiphertext decWordCHKCiphertext :
    CHKCiphertext (List Bool) (List Bool) (List Bool) where
  vk : Decoder.bits,
  ct : Decoder.bits,
  sig : Decoder.bits

/-- Checked canonical decoder for `CHKCiphertext` words: returns `some c` if and only if `w` is
the exact framed encoding `encWordCHKCiphertext c`, rejecting malformed framing. -/
private abbrev decCHKCiphertext? (w : List Bool) :
    Option (CHKCiphertext (List Bool) (List Bool) (List Bool)) :=
  (PartialDecoder.ofDecoder decWordCHKCiphertext).decode w

private theorem eq_enc_of_decCHKCiphertext?_eq_some {w : List Bool}
    {c : CHKCiphertext (List Bool) (List Bool) (List Bool)}
    (h : decCHKCiphertext? w = some c) :
    w = encWordCHKCiphertext c ∧ c = decWordCHKCiphertext.decode w := by
  have hw : encWordCHKCiphertext c = w :=
    ((PartialDecoder.ofDecoder decWordCHKCiphertext).decode_eq_some_iff w c).mp h
  exact ⟨hw.symm, by rw [← hw, decWordCHKCiphertext.decode_enc]⟩

/-- Saved state passed across phases of `wordCca2ToSelTag`: the one-time key pair `(vk, skOts)` and
the optional Phase 1 output of the underlying 1CCA adversary. -/
private structure SelTagState where
  vk : List Bool
  skOts : List Bool
  choice : Option (Encryption.ChoiceOut Bool)

private def choiceOutDecoder : Decoder (Encryption.encChoiceOut encBool) :=
  (Decoder.pair (Decoder.pair Decoder.bool Decoder.bool) Decoder.bits).map
    (fun ((m₀, m₁), st) => { msg₀ := m₀, msg₁ := m₁, state := st })
    (fun c => ((c.msg₀, c.msg₁), c.state))
    (fun _ => rfl) (fun _ => rfl)

private dec_structure encSelTagState decSelTagState : SelTagState where
  vk : Decoder.bits,
  skOts : Decoder.bits,
  choice : (Decoder.option choiceOutDecoder)

/-- Word-level CHK key generation: sample `(pk, sk) ← T.keyGen n` and store `delimit sk ++ pk` as
the secret key so decryption can supply both `sk` and `pk` to `T.decrypt`. -/
@[expose] def wordKeyGen (T : WordTagPKE) (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let (pk, sk) ← T.keyGen n
  return (pk, delimit sk ++ pk)

/-- Word-level CHK encryption: sample a fresh one-time key pair `(vk, skOts) ← OTS.keyGen n`,
encrypt `μ` under tag `encodeVK n vk`, sign the ciphertext body with `skOts`, and frame
`⟨vk, ct, σ⟩` as `delimit vk ++ (delimit ct ++ σ)`. -/
@[expose] def wordEncrypt (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (n : ℕ) (pk : List Bool) (μ : Bool) :
    ProbComp (List Bool) := do
  let (vk, skOts) ← OTS.keyGen n
  let ct ← T.encrypt n pk (encodeVK n vk) μ
  let σ ← OTS.sign skOts ct
  return delimit vk ++ (delimit ct ++ σ)

/-- Word-level CHK decryption: reject non-canonical ciphertext framing or invalid one-time
signatures with `none`, and otherwise decrypt `ct` under tag `encodeVK n vk`. -/
@[expose] def wordDecrypt (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (n : ℕ) (skWord cWord : List Bool) : Option Bool :=
  let r₁ := dropDelimited cWord
  let vk := undelimit cWord
  let ct := undelimit r₁
  let sig := dropDelimited r₁
  if delimit vk ++ (delimit ct ++ sig) == cWord && OTS.verify vk ct sig then
    T.decrypt n (undelimit skWord) (dropDelimited skWord) (encodeVK n vk) ct
  else none

private theorem wordDecrypt_eq_match (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (n : ℕ) (skWord cWord : List Bool) :
    wordDecrypt T OTS encodeVK n skWord cWord =
      match decCHKCiphertext? cWord with
      | none => none
      | some c =>
        if OTS.verify c.vk c.ct c.sig then
          T.decrypt n (undelimit skWord) (dropDelimited skWord) (encodeVK n c.vk) c.ct
        else none := by
  dsimp only [wordDecrypt, decCHKCiphertext?, PartialDecoder.ofDecoder, PartialDecoder.checked,
    decWordCHKCiphertext, Decoder.map, Decoder.pair, Decoder.bits, Option.elim_some, id_eq]
  rw [encWordCHKCiphertext_apply]
  simp only [encProd_apply, encBits_apply]
  by_cases hcan : delimit (undelimit cWord) ++
      (delimit (undelimit (dropDelimited cWord)) ++ dropDelimited (dropDelimited cWord)) =
      cWord
  · simp [hcan]
  · simp [hcan]

/-- **Correctness of the word-level CHK scheme**: when `T` is correct (`WordTagPKE.Correct`),
`wordDecrypt` recovers every honestly encrypted bit at every security parameter. -/
theorem word_correct {T : WordTagPKE} (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (hT : T.Correct) (n : ℕ) :
    ∀ keys ∈ (ProbComp.eval (wordKeyGen T n)).support, ∀ μ : Bool,
      ∀ cWord ∈ (ProbComp.eval (wordEncrypt T OTS encodeVK n keys.1 μ)).support,
        wordDecrypt T OTS encodeVK n keys.2 cWord = some μ := by
  intro keys hkeys μ cWord hc
  simp only [wordKeyGen, wordEncrypt] at hkeys hc
  supp_cases hkeys with ⟨k, hk, rfl⟩
  supp_cases hc with ⟨kOts, hkOts, ct, hct, σ, hσ, rfl⟩
  simp only [wordDecrypt, undelimit_delimit_append, dropDelimited_delimit_append, beq_self_eq_true,
    Bool.true_and, OTS.verify_sign n kOts.1 kOts.2 hkOts ct σ hσ, ↓reduceIte]
  exact hT n k hk (encodeVK n kOts.1) μ ct hct

/-! ### Efficiency of the word-level CHK algorithms -/

/-- Word-level CHK key generation is uniform strict PPT. -/
theorem isPPTOn_wordKeyGen {T : WordTagPKE} (hT : T.IsEfficient) :
    IsPPTOn encUnary (encProd encBits encBits) (wordKeyGen T) := by
  have := hT.keyGen
  have := ComputableInPolyTime.delimit
  realize_ppt [wordKeyGen]

/-- Word-level CHK encryption is uniform strict PPT. -/
theorem isPPTOn_wordEncrypt {T : WordTagPKE} (OTS : WordSignatureScheme)
    {encodeVK : ℕ → List Bool → List Bool} (hT : T.IsEfficient)
    (hencodeVK : ComputableInPolyTime (fun p : ℕ × List Bool => encodeVK p.1 p.2)
      (encProd encUnary encBits) encBits) :
    IsPPTOn (encKeyedInput encBool) encBits
      (fun p => wordEncrypt T OTS encodeVK p.1 p.2.1 p.2.2) := by
  have := hT.encrypt
  have := OTS.keyGen_ppt
  have := OTS.sign_ppt
  have := ComputableInPolyTime.delimit
  realize_ppt [wordEncrypt]

/-- Word-level CHK decryption is deterministic polynomial-time. -/
theorem computableInPolyTime_wordDecrypt {T : WordTagPKE} (OTS : WordSignatureScheme)
    {encodeVK : ℕ → List Bool → List Bool} (hT : T.IsEfficient)
    (hencodeVK : ComputableInPolyTime (fun p : ℕ × List Bool => encodeVK p.1 p.2)
      (encProd encUnary encBits) encBits) :
    ComputableInPolyTime (fun p => wordDecrypt T OTS encodeVK p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) (encSilentOption encBool) := by
  have := hT.decrypt
  have := OTS.verify_polyTime
  have := ComputableInPolyTime.delimit
  have := ComputableInPolyTime.undelimit
  have := ComputableInPolyTime.dropDelimited
  realize_ppt [wordDecrypt]

/-! ### Concrete typed instances at parameter `n` -/

private abbrev tagPkeAt (T : WordTagPKE) (n : ℕ) :
    TagPKE (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := T.keyGen n
  encrypt := T.encrypt n
  decrypt := T.decrypt n

/-- Phase 1 of the lifted `BitCCA2Adversary` at parameter `n`: runs `A.choose n pk`, forwarding
canonically framed `CHKCiphertext` queries to the typed decryption oracle and rejecting malformed
words locally with `[]`. -/
private noncomputable def concreteBitPhase1 (A : Encryption.CCA2Adversary) (n : ℕ)
    (pk : List Bool) :
    ProbOracleComp (fun _ : CHKCiphertext (List Bool) (List Bool) (List Bool) => Option Bool)
      (Encryption.ChoiceOut Bool) :=
  ProbOracleComp.simulate
    (fun q : Unit × List Bool =>
      match decCHKCiphertext? q.2 with
      | none => pure []
      | some c => encSilentOption encBool <$> ProbOracleComp.query c)
    (A.choose n pk)

/-- Phase 2 of the lifted `BitCCA2Adversary` at parameter `n`: runs `A.guess` when `m₀ ≠ m₁`
(XORing its guess with `m₀` so left-or-right distinguishing becomes hidden-bit guessing) and outputs
a uniform coin when `m₀ = m₁`. -/
private noncomputable def concreteBitPhase2 (A : Encryption.CCA2Adversary) (n : ℕ)
    (choice : Encryption.ChoiceOut Bool)
    (c : CHKCiphertext (List Bool) (List Bool) (List Bool)) :
    ProbOracleComp (fun _ : CHKCiphertext (List Bool) (List Bool) (List Bool) => Option Bool)
      Bool :=
  if choice.msg₀ = choice.msg₁ then
    ProbOracleComp.sample (ProbComp.uniform Bool)
  else
    (· ^^ choice.msg₀) <$>
      ProbOracleComp.simulate
        (fun q : Unit × List Bool =>
          match decCHKCiphertext? q.2 with
          | none => pure []
          | some c' => encSilentOption encBool <$> ProbOracleComp.query c')
        (A.guess n choice.state (encWordCHKCiphertext c))

/-- Lift a word-level 1CCA bit adversary `A` to a concrete `BitCCA2Adversary` at parameter `n`. -/
private noncomputable abbrev concreteBitAdv (A : Encryption.CCA2Adversary) (n : ℕ) :
    BitCCA2Adversary (List Bool) (CHKCiphertext (List Bool) (List Bool) (List Bool)) :=
  ⟨Encryption.ChoiceOut Bool, concreteBitPhase1 A n, concreteBitPhase2 A n⟩

private theorem run_interpret_unitOracle {α : Type} (prog : FunctionOracleComp Unit α)
    (f : Unit × List Bool → List Bool) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (fun q (s : Unit) => pure (f q, s))) prog).run () =
      (·, ()) <$> prog.run (fun q => pure (f q)) :=
  ProbOracleComp.runState_lift prog (fun q => pure (f q)) ()

private theorem run_concreteBitAdv_phase1 (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (A : Encryption.CCA2Adversary) (n : ℕ)
    (pk sk : List Bool) :
    (concreteBitPhase1 A n pk).run (fun c =>
        pure ((tagPkeAt T n).cca2Decrypt (OTS := OTS.toScheme n) (encodeVK n) sk pk c)) =
      Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (Encryption.cca2Phase1Oracle encBool (wordDecrypt T OTS encodeVK) n
            (delimit sk ++ pk)))
        (A.choose n pk)).run () := by
  have hlift : (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (Encryption.cca2Phase1Oracle encBool (wordDecrypt T OTS encodeVK) n (delimit sk ++ pk)))
      (A.choose n pk)).run () =
      (·, ()) <$> (A.choose n pk).run (fun q =>
        pure (encSilentOption encBool
          (wordDecrypt T OTS encodeVK n (delimit sk ++ pk) q.2))) :=
    run_interpret_unitOracle (A.choose n pk)
      (fun q => encSilentOption encBool (wordDecrypt T OTS encodeVK n (delimit sk ++ pk) q.2))
  rw [hlift]
  simp only [Functor.map_map, id_map', concreteBitPhase1, ProbOracleComp.run_simulate]
  congr 1
  funext q
  rw [wordDecrypt_eq_match]
  cases hdec : decCHKCiphertext? q.2 with
  | none =>
    simp
  | some c =>
    cases hv : OTS.verify c.vk c.ct c.sig <;>
      simp [cca2Decrypt, WordSignatureScheme.toScheme_verify,
        undelimit_delimit_append, dropDelimited_delimit_append, hv]

private theorem run_concreteBitAdv_phase2_ne (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (A : Encryption.CCA2Adversary) (n : ℕ)
    (pk sk : List Bool) (choice : Encryption.ChoiceOut Bool)
    (hne : choice.msg₀ ≠ choice.msg₁)
    (c : CHKCiphertext (List Bool) (List Bool) (List Bool)) :
    (concreteBitPhase2 A n choice c).run (fun c' =>
        pure (if c' = c then none
          else (tagPkeAt T n).cca2Decrypt (OTS := OTS.toScheme n) (encodeVK n) sk pk c')) =
      (· ^^ choice.msg₀) <$> (Prod.fst <$> (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (Encryption.cca2Phase2Oracle encBool (wordDecrypt T OTS encodeVK) n
            (delimit sk ++ pk) (encWordCHKCiphertext c)))
        (A.guess n choice.state (encWordCHKCiphertext c))).run ()) := by
  have horacle : Encryption.cca2Phase2Oracle encBool (wordDecrypt T OTS encodeVK) n
      (delimit sk ++ pk) (encWordCHKCiphertext c) = fun q (s : Unit) =>
        pure (if q.2 == encWordCHKCiphertext c then []
          else encSilentOption encBool
            (wordDecrypt T OTS encodeVK n (delimit sk ++ pk) q.2), s) := by
    funext q s
    dsimp only [Encryption.cca2Phase2Oracle]
    split_ifs <;> rfl
  rw [horacle, run_interpret_unitOracle]
  simp only [Functor.map_map, id_map', concreteBitPhase2, hne, ↓reduceIte, ProbOracleComp.run_map,
    ProbOracleComp.run_simulate]
  congr 2
  funext q
  rw [wordDecrypt_eq_match]
  cases hdec : decCHKCiphertext? q.2 with
  | none =>
    simp
  | some c' =>
    obtain ⟨hw, -⟩ := eq_enc_of_decCHKCiphertext?_eq_some hdec
    by_cases heqc : c' = c
    · subst heqc
      simp [hw]
    · have hneq : q.2 ≠ delimit c.vk ++ (delimit c.ct ++ c.sig) := fun heq =>
        heqc (encWordCHKCiphertext.injective (hw.symm.trans heq))
      cases hv : OTS.verify c'.vk c'.ct c'.sig <;>
        simp [heqc, hneq, cca2Decrypt, WordSignatureScheme.toScheme_verify,
          undelimit_delimit_append, dropDelimited_delimit_append, hv]

private theorem eval_guessBit_cca2Game_eq (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (A : Encryption.CCA2Adversary) (n : ℕ) :
    ProbComp.eval (Experiment.guessBit (fun b =>
        Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK) A b n)) =
      ProbComp.eval ((tagPkeAt T n).cca2Game (OTS := OTS.toScheme n) (encodeVK n)
        (concreteBitAdv A n)) := by
  simp only [Experiment.eval_guessBit, Encryption.cca2Game, Encryption.cca2GameOn, cca2Game,
    wordKeyGen, wordEncrypt, cca2Encrypt, ↓reduceIte,
    WordSignatureScheme.toScheme_keyGen, WordSignatureScheme.toScheme_sign, ProbComp.eval_uniform,
    pmf_norm]
  rw [PMF.bind_comm (PMF.uniformOfFintype Bool) (ProbComp.eval (T.keyGen n))]
  peel_binds k
  rw [run_concreteBitAdv_phase1 T OTS encodeVK A n k.1 k.2, ProbComp.eval_map, PMF.bind_map,
    PMF.bind_comm (PMF.uniformOfFintype Bool)]
  peel_binds choiceOut
  dsimp only [Function.comp_apply]
  by_cases heq : choiceOut.1.msg₀ = choiceOut.1.msg₁
  · simp only [concreteBitPhase2, heq, ite_self, ↓reduceIte, ProbOracleComp.run_sample,
      ProbComp.eval_uniform]
    let P : PMF Bool :=
      (ProbComp.eval (OTS.keyGen n)).bind fun kOts =>
      (ProbComp.eval (T.encrypt n k.1 (encodeVK n kOts.1)
        choiceOut.1.msg₁)).bind fun ct =>
      (ProbComp.eval (OTS.sign kOts.2 ct)).bind fun σ =>
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (Encryption.cca2Phase2Oracle encBool (wordDecrypt T OTS encodeVK) n (delimit k.2 ++ k.1)
            (delimit kOts.1 ++ (delimit ct ++ σ))))
        (A.guess n choiceOut.1.state
          (delimit kOts.1 ++ (delimit ct ++ σ)))).run ())).bind fun g => PMF.pure g.1
    refine (congrArg (PMF.bind _) (funext fun a =>
      show _ = P.map (· == a) by simp [P, PMF.map_bind, PMF.pure_map])).trans ?_
    rw [Game.uniform_bool_bind_map_beq_const]
    have hconst : ∀ μ : Bool,
        ((PMF.uniformOfFintype Bool).bind fun b => PMF.pure (b == μ)) =
          PMF.uniformOfFintype Bool := fun μ => by
      relabel_uniform (fun b => b == μ)
      cases μ <;> decide
    simp [hconst, PMF.bind_const]
  · cases hm₀ : choiceOut.1.msg₀ <;>
      cases hm₁ : choiceOut.1.msg₁
    · exact absurd (hm₀.trans hm₁.symm) heq
    · peel_binds b
      have hb : (if b = true then true else false) = b := by cases b <;> rfl
      rw [hb]
      peel_binds kOts ct σ
      rw [show delimit kOts.1 ++ (delimit ct ++ σ) = encWordCHKCiphertext ⟨kOts.1, ct, σ⟩ from rfl]
      rw [run_concreteBitAdv_phase2_ne T OTS encodeVK A n k.1 k.2 choiceOut.1 heq ⟨kOts.1, ct, σ⟩]
      simp [hm₀, ProbComp.eval_map, PMF.map, Function.comp_def]
    · relabel_uniform Bool.not with b
      have hb : (if b = true then false else true) = !b := by cases b <;> rfl
      rw [hb]
      peel_binds kOts ct σ
      rw [show delimit kOts.1 ++ (delimit ct ++ σ) = encWordCHKCiphertext ⟨kOts.1, ct, σ⟩ from rfl]
      rw [run_concreteBitAdv_phase2_ne T OTS encodeVK A n k.1 k.2 choiceOut.1 heq ⟨kOts.1, ct, σ⟩]
      simp only [hm₀, ProbComp.eval_map, PMF.map, PMF.bind_bind, PMF.pure_bind,
        Function.comp_def, Bool.bne_true]
      congr 1; funext g
      cases g.1 <;> cases b <;> rfl
    · exact absurd (hm₀.trans hm₁.symm) heq

/-! ### Certified word-level selective-tag reduction (`wordCca2ToSelTag`) -/

private def decSilentBool (w : List Bool) : Option Bool :=
  if w == [true, false] then some false
  else if w == [true, true] then some true
  else none

private theorem decSilentBool_enc (o : Option Bool) :
    decSilentBool (encSilentOption encBool o) = o := by
  cases o with
  | none => rfl
  | some b => cases b <;> rfl

private theorem decSilentBool_take_three (w : List Bool) :
    decSilentBool (List.take 3 w) = decSilentBool w := by
  rcases w with _ | ⟨a, _ | ⟨b, _ | ⟨c, _⟩⟩⟩ <;> simp [decSilentBool]

private def selTagWordQuery (q : List Bool × List Bool) :
    FunctionOracleComp Unit (Option Bool) :=
  decSilentBool <$> ProbOracleComp.query ((), delimit q.1 ++ q.2)

private def encTypedSelTagState
    (st : (List Bool × List Bool) × Option (Encryption.ChoiceOut Bool)) : List Bool :=
  encSelTagState ⟨st.1.1, st.1.2, st.2⟩

private def decTypedSelTagState (w : List Bool) :
    (List Bool × List Bool) × Option (Encryption.ChoiceOut Bool) :=
  let s := decSelTagState.decode w
  ((s.vk, s.skOts), s.choice)

private theorem decTypedSelTagState_enc
    (st : (List Bool × List Bool) × Option (Encryption.ChoiceOut Bool)) :
    decTypedSelTagState (encTypedSelTagState st) = st := by
  rcases st with ⟨⟨vk, skOts⟩, choice⟩
  simp only [decTypedSelTagState, encTypedSelTagState, decSelTagState.decode_enc]

private def selTagSimValid (OTS : WordSignatureScheme) (vk w : List Bool) : Bool :=
  match decCHKCiphertext? w with
  | none => false
  | some c => !(c.vk == vk) && OTS.verify c.vk c.ct c.sig

private def selTagSimQuery (encodeVK : ℕ → List Bool → List Bool) (n : ℕ) (w : List Bool) :
    Unit × List Bool :=
  let c := decWordCHKCiphertext.decode w
  ((), delimit (encodeVK n c.vk) ++ c.ct)

private def selTagSimOracle (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (n : ℕ) (vk : List Bool) (req : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  if selTagSimValid OTS vk req.2 then
    (fun r => encSilentOption encBool (decSilentBool r)) <$>
      (List.take 3 <$> ProbOracleComp.query (selTagSimQuery encodeVK n req.2))
  else pure []

/-- The word-level selective-tag weak CCA reduction built from a word-level 1CCA bit adversary `A`:
wraps `TagPKE.cca2ToSelTag` on `concreteBitAdv A n`, framing the cross-phase state with
`encSelTagState` and forwarding decryption queries to the word-level selective-tag oracle. -/
noncomputable def wordCca2ToSelTag (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (A : Encryption.CCA2Adversary) :
    WordSelTagAdversary where
  commit n :=
    (fun p => (p.1, encTypedSelTagState p.2)) <$>
      (cca2ToSelTag (OTS := OTS.toScheme n) (encodeVK n) (concreteBitAdv A n)).commit
  phase1 n st pk :=
    encTypedSelTagState <$> ProbOracleComp.simulate selTagWordQuery
      ((cca2ToSelTag (OTS := OTS.toScheme n) (encodeVK n) (concreteBitAdv A n)).phase1
        (decTypedSelTagState st) pk)
  phase2 n st ct :=
    ProbOracleComp.simulate selTagWordQuery
      ((cca2ToSelTag (OTS := OTS.toScheme n) (encodeVK n) (concreteBitAdv A n)).phase2
        (decTypedSelTagState st) ct)

private theorem simulate_selTagWordQuery_eq {α : Type} (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (n : ℕ) (vk : List Bool)
    (prog : FunctionOracleComp Unit α) :
    ProbOracleComp.simulate selTagWordQuery
      (ProbOracleComp.simulate
        (fun c : CHKCiphertext (List Bool) (List Bool) (List Bool) =>
          if c.vk = vk then pure none
          else if (OTS.toScheme n).verify c.vk c.ct c.sig then
            ProbOracleComp.query (encodeVK n c.vk, c.ct)
          else pure none)
        (ProbOracleComp.simulate
          (fun q : Unit × List Bool =>
            match decCHKCiphertext? q.2 with
            | none => pure []
            | some c => encSilentOption encBool <$> ProbOracleComp.query c)
          prog)) =
      ProbOracleComp.simulate (selTagSimOracle OTS encodeVK n vk) prog := by
  rw [ProbOracleComp.simulate_simulate, ProbOracleComp.simulate_simulate]
  congr 1
  funext req
  cases hdec : decCHKCiphertext? req.2 with
  | none => simp [selTagSimOracle, selTagSimValid, hdec]
  | some c =>
    obtain ⟨-, hc⟩ := eq_enc_of_decCHKCiphertext?_eq_some hdec
    by_cases hvk : c.vk = vk
    · simp [selTagSimOracle, selTagSimValid, hdec, hvk]
    · cases hv : OTS.verify c.vk c.ct c.sig with
      | false => simp [selTagSimOracle, selTagSimValid, hdec, hvk, hv]
      | true =>
        simp only [selTagSimOracle, selTagSimValid, selTagSimQuery, selTagWordQuery, hdec,
          beq_eq_false_iff_ne.mpr hvk, Bool.not_false, hv, Bool.and_self, ↓reduceIte,
          WordSignatureScheme.toScheme_verify, hvk, ProbOracleComp.simulate_map,
          ProbOracleComp.simulate_query, Functor.map_map, ← hc]
        exact congrArg (· <$> _) (funext fun r =>
          congrArg (encSilentOption encBool) (decSilentBool_take_three r).symm)

private theorem isOraclePPTOn_simulate_selTagSimOracle {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {OTS : WordSignatureScheme} {encodeVK : ℕ → List Bool → List Bool}
    (hencodeVK : ComputableInPolyTime (fun p : ℕ × List Bool => encodeVK p.1 p.2)
      (encProd encUnary encBits) encBits)
    {nOf : α → ℕ} {vkOf : α → List Bool}
    (hnOf : ComputableInPolyTime nOf encIn encUnary)
    (hvkOf : ComputableInPolyTime vkOf encIn encBits)
    {prog : α → FunctionOracleComp Unit β}
    (hprog : IsOraclePPTOn (Operation := Unit) encIn encOut prog) :
    IsOraclePPTOn (Operation := Unit) encIn encOut
      (fun a => ProbOracleComp.simulate (selTagSimOracle OTS encodeVK (nOf a) (vkOf a))
        (prog a)) := by
  have := OTS.verify_polyTime
  have := (PartialDecoder.ofDecoder decWordCHKCiphertext).computable
  have := ComputableInPolyTime.delimit
  have hhandler : IsOraclePPTOn (encStatelessHandlerCall encIn (encFinEnum Unit)) encBits
      (fun p => selTagSimOracle OTS encodeVK (nOf p.1) (vkOf p.1) p.2) := by
    realize_ppt [selTagSimOracle, selTagSimValid, selTagSimQuery, decSilentBool]
  exact hprog.isOraclePPTOn_simulate (operationEncoding := encFinEnum Unit)
    ComputableInPolyTime.id' hhandler

private theorem isOraclePPTOn_selTagPhase2Branch {OTS : WordSignatureScheme}
    {encodeVK : ℕ → List Bool → List Bool}
    (hencodeVK : ComputableInPolyTime (fun p : ℕ × List Bool => encodeVK p.1 p.2)
      (encProd encUnary encBits) encBits)
    {A : Encryption.CCA2Adversary} (hA : A.IsPPT) :
    IsOraclePPTOn (Operation := Unit)
      (encProd Encryption.encGuessInput (Encryption.encChoiceOut encBool)) encBool
      (fun p : (ℕ × List Bool × List Bool) × Encryption.ChoiceOut Bool => do
        let σ ← ProbOracleComp.sample (OTS.sign (decSelTagState.decode p.1.2.1).skOts p.1.2.2)
        if p.2.msg₀ == p.2.msg₁ then
          ProbOracleComp.sample (ProbComp.uniform Bool)
        else
          (· ^^ p.2.msg₀) <$>
            ProbOracleComp.simulate
              (selTagSimOracle OTS encodeVK p.1.1 (decSelTagState.decode p.1.2.1).vk)
              (A.guess p.1.1 p.2.state
                (encWordCHKCiphertext ⟨(decSelTagState.decode p.1.2.1).vk, p.1.2.2, σ⟩))) := by
  have := OTS.sign_ppt
  have := ComputableInPolyTime.delimit
  have hsim2 := (isOraclePPTOn_simulate_selTagSimOracle (OTS := OTS) hencodeVK
    (nOf := fun p : ((ℕ × List Bool × List Bool) × Encryption.ChoiceOut Bool) × List Bool =>
      p.1.1.1)
    (vkOf := fun p => (decSelTagState.decode p.1.1.2.1).vk)
    (by realize_ppt) (by realize_ppt)
    (hA.guess.preprocess (prepare := fun p : ((ℕ × List Bool × List Bool) ×
        Encryption.ChoiceOut Bool) × List Bool =>
      (p.1.1.1, p.1.2.state,
        delimit (decSelTagState.decode p.1.1.2.1).vk ++ (delimit p.1.1.2.2 ++ p.2)))
      (by realize_ppt))).map_with (output := encBool)
    (f := fun p b => b ^^ p.1.2.msg₀) (by realize_ppt)
  exact (show IsOraclePPTOn (Operation := Unit) _ encBits _ by realize_ppt).bind_with
    (IsOraclePPTOn.cond (by realize_ppt) (by realize_ppt) hsim2)

private theorem wordCca2ToSelTag_phase1_eq (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (A : Encryption.CCA2Adversary)
    (n : ℕ) (st pk : List Bool) :
    (wordCca2ToSelTag OTS encodeVK A).phase1 n st pk =
      (fun choice => encSelTagState
        ⟨(decSelTagState.decode st).vk, (decSelTagState.decode st).skOts, some choice⟩) <$>
      ProbOracleComp.simulate (selTagSimOracle OTS encodeVK n (decSelTagState.decode st).vk)
        (A.choose n pk) := by
  simp only [wordCca2ToSelTag, cca2ToSelTag, decTypedSelTagState, encTypedSelTagState,
    concreteBitPhase1, bind_pure_comp, ProbOracleComp.simulate_map, Functor.map_map]
  rw [simulate_selTagWordQuery_eq OTS encodeVK]

private theorem wordCca2ToSelTag_phase2_eq (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (A : Encryption.CCA2Adversary)
    (n : ℕ) (st ct : List Bool) :
    (wordCca2ToSelTag OTS encodeVK A).phase2 n st ct =
      (decSelTagState.decode st).choice.elim (pure false) (fun choice => do
        let σ ← ProbOracleComp.sample (OTS.sign (decSelTagState.decode st).skOts ct)
        if choice.msg₀ == choice.msg₁ then
          ProbOracleComp.sample (ProbComp.uniform Bool)
        else
          (· ^^ choice.msg₀) <$>
            ProbOracleComp.simulate (selTagSimOracle OTS encodeVK n (decSelTagState.decode st).vk)
              (A.guess n choice.state
                (encWordCHKCiphertext ⟨(decSelTagState.decode st).vk, ct, σ⟩))) := by
  dsimp only [wordCca2ToSelTag, cca2ToSelTag, decTypedSelTagState]
  cases hch : (decSelTagState.decode st).choice with
  | none => simp [ProbOracleComp.simulate_pure]
  | some choice =>
    simp only [Option.elim_some, WordSignatureScheme.toScheme_sign,
      ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    congr 1
    funext σ
    by_cases hmsg : choice.msg₀ = choice.msg₁
    · simp [hmsg, concreteBitPhase2, ProbOracleComp.simulate_sample]
    · simp only [beq_eq_false_iff_ne.mpr hmsg, Bool.false_eq_true, hmsg, ↓reduceIte,
        concreteBitPhase2, ProbOracleComp.simulate_map]
      rw [simulate_selTagWordQuery_eq OTS encodeVK]

/-- `wordCca2ToSelTag` is a uniform strict oracle-PPT `WordSelTagAdversary`. -/
theorem isPPT_wordCca2ToSelTag {OTS : WordSignatureScheme}
    {encodeVK : ℕ → List Bool → List Bool}
    (hencodeVK : ComputableInPolyTime (fun p : ℕ × List Bool => encodeVK p.1 p.2)
      (encProd encUnary encBits) encBits)
    {A : Encryption.CCA2Adversary} (hA : A.IsPPT) :
    (wordCca2ToSelTag OTS encodeVK A).IsPPT := by
  have := OTS.keyGen_ppt
  refine ⟨?_, ?_, ?_⟩
  · exact (show IsPPTOn encUnary (encProd encBits encBits)
        (fun n => (fun k => (encodeVK n k.1, encSelTagState ⟨k.1, k.2, none⟩)) <$> OTS.keyGen n)
      by realize_ppt).congr fun n => by
      simp [wordCca2ToSelTag, cca2ToSelTag, encTypedSelTagState, ProbComp.eval_map]
  · have hsim := isOraclePPTOn_simulate_selTagSimOracle (OTS := OTS) hencodeVK
      (nOf := fun p : ℕ × List Bool × List Bool => p.1)
      (vkOf := fun p => (decSelTagState.decode p.2.1).vk) (by realize_ppt) (by realize_ppt)
      (hA.choose.on.preprocess (prepare := fun p : ℕ × List Bool × List Bool => (p.1, p.2.2))
        (by realize_ppt))
    exact (hsim.map_with (output := encBits)
      (f := fun (p : ℕ × List Bool × List Bool) (choice : Encryption.ChoiceOut Bool) =>
        encSelTagState
          ⟨(decSelTagState.decode p.2.1).vk, (decSelTagState.decode p.2.1).skOts, some choice⟩)
      (by realize_ppt)).of_eq fun p =>
        (wordCca2ToSelTag_phase1_eq OTS encodeVK A p.1 p.2.1 p.2.2).symm
  · exact (IsOraclePPTOn.optionElim
      (opt := fun p : ℕ × List Bool × List Bool => (decSelTagState.decode p.2.1).choice)
      (by realize_ppt) (by realize_ppt)
      (isOraclePPTOn_selTagPhase2Branch (OTS := OTS) hencodeVK hA)).of_eq fun p =>
        (wordCca2ToSelTag_phase2_eq OTS encodeVK A p.1 p.2.1 p.2.2).symm

private theorem run_simulate_selTagWordQuery {α : Type} (T : WordTagPKE) (n : ℕ)
    (sk pk tag : List Bool)
    (prog : ProbOracleComp (fun _ : List Bool × List Bool => Option Bool) α) :
    Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (T.selTagOracle n sk pk tag))
      (ProbOracleComp.simulate selTagWordQuery prog)).run () =
      prog.run (fun q => pure ((tagPkeAt T n).restrictedDec sk pk tag q)) := by
  unfold WordTagPKE.selTagOracle
  rw [run_interpret_unitOracle]
  simp only [Functor.map_map, id_map', ProbOracleComp.run_simulate, selTagWordQuery,
    ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure, undelimit_delimit_append,
    dropDelimited_delimit_append, TagPKE.restrictedDec]
  refine congrArg _ (funext fun q => ?_)
  by_cases hq : q.1 = tag
  · simp [hq, decSilentBool]
  · simp [hq, decSilentBool_enc]

private theorem eval_selTagGame_wrap (T : WordTagPKE) (n : ℕ)
    (S : SelTagAdversary (List Bool) (List Bool) (List Bool))
    (encSt : S.St → List Bool) (decSt : List Bool → S.St)
    (hdec : ∀ s, decSt (encSt s) = s) :
    ProbComp.eval (T.selTagGame
      { commit := fun _ => (fun p => (p.1, encSt p.2)) <$> S.commit
        phase1 := fun _ st pk =>
          encSt <$> ProbOracleComp.simulate selTagWordQuery (S.phase1 (decSt st) pk)
        phase2 := fun _ st ct =>
          ProbOracleComp.simulate selTagWordQuery (S.phase2 (decSt st) ct) } n) =
      ProbComp.eval ((tagPkeAt T n).selTagGame S) := by
  simp only [WordTagPKE.selTagGame, TagPKE.selTagGame, OracleComp.interpret_map, StateT.run_map,
    pmf_norm]
  peel_binds c k
  simp only [hdec]
  rw [← run_simulate_selTagWordQuery T n k.2 k.1 c.1 (S.phase1 c.2 k.1), ProbComp.eval_map,
    PMF.bind_map]
  simp only [Function.comp_def]
  peel_binds st1 μ ct
  rw [← run_simulate_selTagWordQuery T n k.2 k.1 c.1 (S.phase2 st1.1 ct), ProbComp.eval_map,
    PMF.bind_map]
  rfl

private theorem eval_wordSelTagGame_eq (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (A : Encryption.CCA2Adversary) (n : ℕ) :
    ProbComp.eval (T.selTagGame (wordCca2ToSelTag OTS encodeVK A) n) =
      ProbComp.eval ((tagPkeAt T n).selTagGame
        (TagPKE.cca2ToSelTag (OTS := OTS.toScheme n) (encodeVK n) (concreteBitAdv A n))) :=
  eval_selTagGame_wrap T n
    (TagPKE.cca2ToSelTag (OTS := OTS.toScheme n) (encodeVK n) (concreteBitAdv A n))
    encTypedSelTagState decTypedSelTagState decTypedSelTagState_enc

/-! ### Certified word-level strong one-time forgery reduction (`wordCca2ToForger`) -/

private def forgerSimReply (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (n : ℕ) (vk sk pk : List Bool)
    (c : CHKCiphertext (List Bool) (List Bool) (List Bool)) : List Bool :=
  if c.vk == vk then []
  else if OTS.verify c.vk c.ct c.sig then
    encSilentOption encBool (T.decrypt n sk pk (encodeVK n c.vk) c.ct)
  else []

private def forgerLatchOracle (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (n : ℕ) (vk pk sk : List Bool)
    (bad : CHKCiphertext (List Bool) (List Bool) (List Bool) → Bool)
    (q : Unit × List Bool) : StateT (Option (List Bool × List Bool)) ProbComp (List Bool) :=
  fun found =>
    match decCHKCiphertext? q.2 with
    | none => pure ([], found)
    | some c =>
      pure (forgerSimReply T OTS encodeVK n vk sk pk c,
        match found with
        | some pair => some pair
        | none => if bad c then some (c.ct, c.sig) else none)

private abbrev forgerTypedLatch (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (n : ℕ) (vk pk sk : List Bool)
    (bad : CHKCiphertext (List Bool) (List Bool) (List Bool) → Bool) :
    CHKCiphertext (List Bool) (List Bool) (List Bool) →
      StateT (Option (List Bool × List Bool)) ProbComp (Option Bool) := fun c found =>
  pure (if c.vk = vk then none
    else if (OTS.toScheme n).verify c.vk c.ct c.sig then
      (tagPkeAt T n).decrypt sk pk (encodeVK n c.vk) c.ct
    else none,
    match found with
    | some pair => some pair
    | none => if bad c then some (c.ct, c.sig) else none)

/-- The word-level strong one-time signature forger built from a word-level 1CCA bit adversary `A`:
wraps `(tagPkeAt T n).cca2ToForger` on `concreteBitAdv A n`, truncating the single signing-oracle
reply to `sigBound n ct.length`. -/
noncomputable def wordCca2ToForger (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (sigBound : ℕ → ℕ → ℕ)
    (A : Encryption.CCA2Adversary) : Forger := fun n vk =>
  ProbOracleComp.simulate
    (fun ct => List.take (sigBound n ct.length) <$> ProbOracleComp.query ((), ct))
    ((tagPkeAt T n).cca2ToForger (OTS := OTS.toScheme n) (encodeVK n) (concreteBitAdv A n) vk)

private theorem length_forgerSimReply_le (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (n : ℕ) (vk sk pk : List Bool)
    (c : CHKCiphertext (List Bool) (List Bool) (List Bool)) :
    (forgerSimReply T OTS encodeVK n vk sk pk c).length ≤ 2 := by
  unfold forgerSimReply
  split_ifs
  · simp
  · cases T.decrypt n sk pk (encodeVK n c.vk) c.ct <;> simp [encBool]
  · simp

private theorem forgerLatch_resource_bound (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (n : ℕ) (vk pk sk : List Bool)
    (bad : CHKCiphertext (List Bool) (List Bool) (List Bool) → Bool)
    (req : Unit × List Bool) (state : Option (List Bool × List Bool))
    (result : List Bool × Option (List Bool × List Bool))
    (hresult : result ∈
      (ProbComp.eval (forgerLatchOracle T OTS encodeVK n vk pk sk bad req state)).support) :
    True ∧ result.1.length ≤
        2 + (encSilentOption (encProd encBits encBits)
          (some ((decWordCHKCiphertext.decode req.2).ct,
            (decWordCHKCiphertext.decode req.2).sig))).length ∧
      (encSilentOption (encProd encBits encBits) result.2).length ≤
        (encSilentOption (encProd encBits encBits) state).length +
          (2 + (encSilentOption (encProd encBits encBits)
            (some ((decWordCHKCiphertext.decode req.2).ct,
              (decWordCHKCiphertext.decode req.2).sig))).length) := by
  cases hdec : decCHKCiphertext? req.2 with
  | none =>
    simp only [forgerLatchOracle, hdec] at hresult
    supp_cases hresult
    exact ⟨trivial, by simp, Nat.le_add_right _ _⟩
  | some c =>
    obtain ⟨-, hc⟩ := eq_enc_of_decCHKCiphertext?_eq_some hdec
    simp only [forgerLatchOracle, hdec] at hresult
    supp_cases hresult
    refine ⟨trivial,
      (length_forgerSimReply_le T OTS encodeVK n vk sk pk c).trans (Nat.le_add_right _ _), ?_⟩
    cases state with
    | some _ => exact Nat.le_add_right _ _
    | none =>
      split_ifs
      · subst hc; simp
      · simp

private theorem runState_simulate_forgerLatch {α : Type} (T : WordTagPKE)
    (OTS : WordSignatureScheme) (encodeVK : ℕ → List Bool → List Bool)
    (n : ℕ) (vk pk sk : List Bool)
    (bad : CHKCiphertext (List Bool) (List Bool) (List Bool) → Bool)
    (prog : FunctionOracleComp Unit α) :
    ((ProbOracleComp.simulate
      (fun q : Unit × List Bool =>
        match decCHKCiphertext? q.2 with
        | none => pure []
        | some c => encSilentOption encBool <$> ProbOracleComp.query c)
      prog).runState (forgerTypedLatch T OTS encodeVK n vk pk sk bad)).run none =
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (forgerLatchOracle T OTS encodeVK n vk pk sk bad))
        prog).run none := by
  simp only [ProbOracleComp.runState, ProbOracleComp.interpret_simulate]
  congr 2
  funext q
  cases q with
  | inl m => rfl
  | inr req =>
    funext found
    dsimp only [OracleComp.sumHandler]
    cases hdec : decCHKCiphertext? req.2 with
    | none => simp only [forgerLatchOracle, hdec, OracleComp.interpret_pure]; rfl
    | some c =>
      simp only [OracleComp.interpret_map, ProbOracleComp.interpret_query]
      change ((encSilentOption encBool <$> forgerTypedLatch T OTS encodeVK n vk pk sk bad c).run
        found) = _
      rw [StateT.run_map]
      simp only [StateT.run, forgerTypedLatch, map_pure, forgerLatchOracle, forgerSimReply, hdec]
      dsimp only [WordSignatureScheme.toScheme]
      refine congrArg pure (Prod.ext ?_ rfl)
      by_cases hvk : c.vk = vk
      · simp [hvk]
      · by_cases hv : OTS.verify c.vk c.ct c.sig = true <;> simp [hvk, hv]

private theorem isPPTOn_runState_simulate_forgerLatch {α β : Type}
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool}
    {T : WordTagPKE} {OTS : WordSignatureScheme}
    {encodeVK : ℕ → List Bool → List Bool} (hT : T.IsEfficient)
    (hencodeVK : ComputableInPolyTime (fun p : ℕ × List Bool => encodeVK p.1 p.2)
      (encProd encUnary encBits) encBits)
    {keyOf : α → ℕ × List Bool × List Bool × List Bool}
    (hkeyOf : ComputableInPolyTime keyOf encIn
      (encProd encUnary (encProd encBits (encProd encBits encBits))))
    {bad : α → CHKCiphertext (List Bool) (List Bool) (List Bool) → Bool}
    (hbad : ComputableInPolyTime (fun p => bad p.1 p.2)
      (encProd encIn encWordCHKCiphertext) encBool)
    {prog : α → FunctionOracleComp Unit β}
    (hprog : IsOraclePPTOn (Operation := Unit) encIn encOut prog) :
    IsPPTOn encIn (encProd encOut (encSilentOption (encProd encBits encBits)))
      (fun a => ((ProbOracleComp.simulate
        (fun q : Unit × List Bool =>
          match decCHKCiphertext? q.2 with
          | none => pure []
          | some c => encSilentOption encBool <$> ProbOracleComp.query c)
        (prog a)).runState
          (forgerTypedLatch T OTS encodeVK (keyOf a).1 (keyOf a).2.1 (keyOf a).2.2.1
            (keyOf a).2.2.2 (bad a))).run
        none) := by
  have := hT.decrypt
  have := OTS.verify_polyTime
  have := (PartialDecoder.ofDecoder decWordCHKCiphertext).computable
  exact (hprog.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
    (input := encIn) (stateEncoding := encSilentOption (encProd encBits encBits))
    (handler := fun a => forgerLatchOracle T OTS encodeVK (keyOf a).1 (keyOf a).2.1
      (keyOf a).2.2.1 (keyOf a).2.2.2 (bad a))
    (prepare := id) (initial := fun _ => none)
    (resources := fun _ w =>
      2 + (encSilentOption (encProd encBits encBits)
        (some ((decWordCHKCiphertext.decode w).ct, (decWordCHKCiphertext.decode w).sig))).length)
    ComputableInPolyTime.id' (by realize_ppt [forgerLatchOracle, forgerSimReply]) (by realize_ppt)
    (fun _ _ => True) (fun _ => trivial) (by realize_ppt) fun a req state _ result hresult =>
      forgerLatch_resource_bound T OTS encodeVK (keyOf a).1 (keyOf a).2.1 (keyOf a).2.2.1
        (keyOf a).2.2.2 _ req state result hresult).congr fun a =>
    congrArg ProbComp.eval
      (runState_simulate_forgerLatch T OTS encodeVK (keyOf a).1 (keyOf a).2.1 (keyOf a).2.2.1
        (keyOf a).2.2.2 (bad a) (prog a)).symm

/-- `wordCca2ToForger` is a uniform strict oracle-PPT `Forger`. -/
theorem isOraclePPT_wordCca2ToForger {T : WordTagPKE} {OTS : WordSignatureScheme}
    {encodeVK : ℕ → List Bool → List Bool} {sigBound : ℕ → ℕ → ℕ}
    (hT : T.IsEfficient)
    (hencodeVK : ComputableInPolyTime (fun p : ℕ × List Bool => encodeVK p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hsigBound : ComputableInPolyTime (fun p : ℕ × ℕ => sigBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {A : Encryption.CCA2Adversary} (hA : A.IsPPT) :
    IsOraclePPT (encProd encBits encBits) (wordCca2ToForger T OTS encodeVK sigBound A) := by
  have := hT.keyGen
  have := hT.encrypt
  have := OTS.verify_polyTime
  let E1 := encProd encUnary (encProd encBits (encProd encBits encBits))
  let E2 := encProd E1 (encProd (Encryption.encChoiceOut encBool) (encProd encBits encBits))
  let run1 (n : ℕ) (vk pk sk : List Bool) :=
    ((concreteBitPhase1 A n pk).runState (forgerTypedLatch T OTS encodeVK n vk pk sk
      fun c' => c'.vk == vk && OTS.verify vk c'.ct c'.sig)).run none
  let run2 (n : ℕ) (vk pk sk : List Bool) (ch : Encryption.ChoiceOut Bool) (ct σ : List Bool) :=
    ((concreteBitPhase2 A n ch ⟨vk, ct, σ⟩).runState (forgerTypedLatch T OTS encodeVK n vk pk sk
      fun c' => c'.vk == vk && OTS.verify vk c'.ct c'.sig && !(c' == ⟨vk, ct, σ⟩))).run none
  have hPhase1 : IsPPTOn E1
      (encProd (Encryption.encChoiceOut encBool) (encSilentOption (encProd encBits encBits)))
      (fun (n, vk, pk, sk) => run1 n vk pk sk) :=
    isPPTOn_runState_simulate_forgerLatch (encIn := E1) (OTS := OTS) hT hencodeVK
      (keyOf := id) ComputableInPolyTime.id'
      (bad := fun p c' => c'.vk == p.2.1 && OTS.verify p.2.1 c'.ct c'.sig) (by realize_ppt)
      (hA.choose.on.preprocess (prepare := fun p : ℕ × List Bool × List Bool × List Bool =>
        (p.1, p.2.2.1)) (by realize_ppt))
  have hPhase2Ne := (isPPTOn_runState_simulate_forgerLatch (encIn := E2) (OTS := OTS) hT hencodeVK
    (keyOf := Prod.fst) (by realize_ppt)
    (bad := fun p c' => c'.vk == p.1.2.1 && OTS.verify p.1.2.1 c'.ct c'.sig &&
      !(c' == ⟨p.1.2.1, p.2.2.1, p.2.2.2⟩)) (by realize_ppt)
    (hA.guess.preprocess (prepare := fun p : (ℕ × List Bool × List Bool × List Bool) ×
        Encryption.ChoiceOut Bool × List Bool × List Bool =>
      (p.1.1, p.2.1.state, encWordCHKCiphertext ⟨p.1.2.1, p.2.2.1, p.2.2.2⟩))
      (by realize_ppt))).map_with
    (right := encProd encBool (encSilentOption (encProd encBits encBits)))
    (f := fun p out => (out.1 ^^ p.2.1.msg₀, out.2)) (by realize_ppt)
  have hPhase2 : IsPPTOn E2 (encProd encBool (encSilentOption (encProd encBits encBits)))
      (fun ((n, vk, pk, sk), ch, ct, σ) => run2 n vk pk sk ch ct σ) :=
    (IsPPTOn.cond (condition := fun p => p.2.1.msg₀ == p.2.1.msg₁) (by realize_ppt)
      (show IsPPTOn E2 (encProd encBool (encSilentOption (encProd encBits encBits)))
        (fun _ => (·, none) <$> ProbComp.uniform Bool) by realize_ppt)
      hPhase2Ne).congr fun ⟨⟨n, vk, pk, sk⟩, ch, ct, σ⟩ => by
        by_cases hmsg : ch.msg₀ = ch.msg₁
        · simp [run2, hmsg, concreteBitPhase2, ProbOracleComp.runState_sample, StateT.run_lift,
            ProbComp.eval_map, bind_pure_comp]
        · simp [run2, beq_eq_false_iff_ne.mpr hmsg, hmsg, concreteBitPhase2,
            ProbOracleComp.runState_map, StateT.run_map]
  have hflat : IsOraclePPT (encProd encBits encBits) (fun n vk => do
      let k ← ProbOracleComp.sample (T.keyGen n)
      let hit1 ← ProbOracleComp.sample (run1 n vk k.1 k.2)
      hit1.2.elim
        (do
          let μ ← ProbOracleComp.sample (ProbComp.uniform Bool)
          let ct ← ProbOracleComp.sample (T.encrypt n k.1 (encodeVK n vk) μ)
          let σ ← List.take (sigBound n ct.length) <$> ProbOracleComp.query ((), ct)
          let hit2 ← ProbOracleComp.sample (run2 n vk k.1 k.2 hit1.1 ct σ)
          pure (hit2.2.getD (ct, σ)))
        pure) := by
    realize_ppt
  have hRun {α} (prog : ProbOracleComp
      (fun _ : CHKCiphertext (List Bool) (List Bool) (List Bool) => Option Bool) α)
      {O₁ O₂ : CHKCiphertext (List Bool) (List Bool) (List Bool) →
        StateT (Option (List Bool × List Bool)) ProbComp (Option Bool)}
      (h : ∀ c found, O₁ c found = O₂ c found) :
      ProbOracleComp.sample (spec := fun _ : Unit × List Bool => List Bool)
        ((prog.runState O₁).run none) = ProbOracleComp.sample ((prog.runState O₂).run none) :=
    congrArg (fun O => ProbOracleComp.sample ((prog.runState O).run none))
      (funext fun c => funext (h c))
  exact hflat.of_eq fun ⟨n, vk⟩ => by
    simp only [wordCca2ToForger, cca2ToForger, run1, run2, ProbOracleComp.simulate_bind,
      ProbOracleComp.simulate_sample]
    refine congrArg (_ >>= ·) (funext fun ⟨pk, sk⟩ =>
      congr_arg₂ (Bind.bind (m := FunctionOracleComp Unit))
        (hRun _ fun c found => match found with
          | some _ => rfl
          | none => congrArg pure (Prod.ext rfl (if_congr
              (Iff.trans (by simp [WordSignatureScheme.toScheme_verify]) decide_eq_true_iff.symm)
              rfl rfl)))
        (funext fun ⟨st1, hit1⟩ => ?_))
    cases hit1 with
    | some pair => simp [ProbOracleComp.simulate_pure]
    | none =>
      simp only [Option.elim_none, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample,
        ProbOracleComp.simulate_query]
      refine congrArg (_ >>= ·) (funext fun μ => congrArg (_ >>= ·) (funext fun ct =>
        congrArg (_ >>= ·) (funext fun σ =>
          congr_arg₂ (Bind.bind (m := FunctionOracleComp Unit))
            (hRun _ fun c found => match found with
              | some _ => rfl
              | none => congrArg pure (Prod.ext rfl (if_congr
                  (Iff.trans (by simp [WordSignatureScheme.toScheme_verify, and_assoc])
                    decide_eq_true_iff.symm) rfl rfl)))
            (funext fun ⟨_, hit2⟩ => by cases hit2 <;> simp [ProbOracleComp.simulate_pure]))))

private theorem eval_runState_simulate_take {α σ : Type} (bound : ℕ → ℕ)
    (O : List Bool → StateT σ ProbComp (List Bool))
    (hO : ∀ m s p, p ∈ (ProbComp.eval (O m s)).support → p.1.length ≤ bound m.length)
    (prog : ProbOracleComp (fun _ : List Bool => List Bool) α) (s : σ) :
    ProbComp.eval (((ProbOracleComp.simulate
      (fun ct => List.take (bound ct.length) <$> ProbOracleComp.query ct)
      prog).runState O).run s) =
      ProbComp.eval ((prog.runState O).run s) := by
  simp only [ProbOracleComp.eval_runState, ProbOracleComp.runWith_simulate]
  congr 1
  funext ct s'
  simp only [ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, PMF.map]
  conv_rhs => rw [← PMF.bind_pure (ProbComp.eval (O ct s'))]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨sig, s''⟩ hp => ?_
  simp [List.take_of_length_le (hO ct s' ⟨sig, s''⟩ hp)]

private theorem eval_wordForgerGame_eq (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) {sigBound : ℕ → ℕ → ℕ}
    (n : ℕ)
    (hsigBound : ∀ keys ∈ (ProbComp.eval (OTS.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (OTS.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length)
    (A : Encryption.CCA2Adversary) :
    ProbComp.eval (OTS.sufOneTimeGame (wordCca2ToForger T OTS encodeVK sigBound A) n) =
      ProbComp.eval ((OTS.toScheme n).oneTimeSufCmaExperiment
        ((tagPkeAt T n).cca2ToForger (OTS := OTS.toScheme n) (encodeVK n)
          (concreteBitAdv A n))) := by
  rw [OTS.sufOneTimeGame_eq_oneTimeSufCmaExperiment]
  simp only [Signature.Scheme.oneTimeSufCmaExperiment, eval_forgeExperiment_eq,
    WordSignatureScheme.toScheme_keyGen, WordSignatureScheme.toScheme_sign,
    WordSignatureScheme.toScheme_verify]
  refine PMF.bind_congr_on_support _ _ _ fun kOts hkOts => congrArg (PMF.map _) ?_
  rw [show Forger.toTyped (wordCca2ToForger T OTS encodeVK sigBound A) n kOts.1 =
      ProbOracleComp.simulate
        (fun ct => List.take (sigBound n ct.length) <$> ProbOracleComp.query ct)
        ((tagPkeAt T n).cca2ToForger (OTS := OTS.toScheme n) (encodeVK n)
          (concreteBitAdv A n) kOts.1) by
    simp only [Forger.toTyped, wordCca2ToForger, ProbOracleComp.simulate,
      OracleComp.substitute_eq_interpret, OracleComp.interpret_interpret]
    exact congrArg (OracleComp.interpret · _) (funext fun q => by
      cases q <;> simp [OracleComp.sumHandler, ProbOracleComp.sample_unifFin, ProbOracleComp.query,
        OracleComp.interpret_map])]
  refine eval_runState_simulate_take (sigBound n) _ (fun msg log p hp => ?_) _ []
  rcases log with _ | ⟨hd, tl⟩
  · simp only [ProbOracleComp.logOracle, Signer.oneTime_nil, Signer.ofSign_apply,
      ProbComp.eval_map, PMF.mem_support_map_iff] at hp
    rcases hp with ⟨sig, hsig, rfl⟩
    exact hsigBound kOts hkOts msg sig hsig
  · simp only [ProbOracleComp.logOracle, Signer.oneTime_cons, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hp
    subst hp
    exact Nat.zero_le _

/-! ### Query bounds and concrete advantage inequality for word-level CHK -/

private theorem isQueryBounded_selTagSimOracle (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (n : ℕ) (vk : List Bool) (req : Unit × List Bool) :
    (selTagSimOracle OTS encodeVK n vk req).IsQueryBounded 1 := by
  unfold selTagSimOracle
  split_ifs
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      ((OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _))
  · exact .pure _ 1

/-- Phase 1 of `wordCca2ToSelTag` preserves `A.choose`'s decryption-query budget. -/
theorem isQueryBounded_wordCca2ToSelTag_phase1 (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (A : Encryption.CCA2Adversary)
    {n q₁ : ℕ} {st pk : List Bool} (hq : (A.choose n pk).IsQueryBounded q₁) :
    ((wordCca2ToSelTag OTS encodeVK A).phase1 n st pk).IsQueryBounded q₁ := by
  rw [wordCca2ToSelTag_phase1_eq]
  exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
    (ProbOracleComp.IsQueryBounded.simulate (isQueryBounded_selTagSimOracle OTS encodeVK n _) hq)

/-- Phase 2 of `wordCca2ToSelTag` preserves `A.guess`'s decryption-query budget. -/
theorem isQueryBounded_wordCca2ToSelTag_phase2 (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (A : Encryption.CCA2Adversary)
    {n q₂ : ℕ} (st ct : List Bool)
    (hq : ∀ s c, (A.guess n s c).IsQueryBounded q₂) :
    ((wordCca2ToSelTag OTS encodeVK A).phase2 n st ct).IsQueryBounded q₂ := by
  rw [wordCca2ToSelTag_phase2_eq]
  cases (decSelTagState.decode st).choice with
  | none => exact .pure _ q₂
  | some choice =>
    refine ProbOracleComp.isCostBounded_sample_bind fun _ => ?_
    split_ifs
    · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le q₂)
    · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
        (ProbOracleComp.IsQueryBounded.simulate (isQueryBounded_selTagSimOracle OTS encodeVK n _)
          (hq _ _))

/-- `wordCca2ToForger` makes at most `1` signing-oracle query unconditionally (zero queries when
Phase 1 already submits a forgery, and at most one challenge signing query otherwise). -/
theorem isQueryBounded_wordCca2ToForger (T : WordTagPKE) (OTS : WordSignatureScheme)
    (encodeVK : ℕ → List Bool → List Bool) (sigBound : ℕ → ℕ → ℕ)
    (A : Encryption.CCA2Adversary) (n : ℕ) (vk : List Bool) :
    (wordCca2ToForger T OTS encodeVK sigBound A n vk).IsQueryBounded 1 := by
  have h1 : ((tagPkeAt T n).cca2ToForger (OTS := OTS.toScheme n) (encodeVK n)
      (concreteBitAdv A n) vk).IsQueryBounded 1 := by
    refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun hit1 => ?_
    rcases hit1 with ⟨_, _ | _⟩
    · refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_query_bind (n := 0) fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun hit2 => by
          rcases hit2 with ⟨_, _ | _⟩ <;> exact .pure _ 0
    · exact .pure _ 1
  simpa only [wordCca2ToForger, one_mul] using ProbOracleComp.IsQueryBounded.simulate
    (fun ct => (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query _)) h1

/-- Concrete pointwise intermediate lemma supporting the registered asymptotic theorem
`word_indcca2` (not the cited asymptotic endpoint itself): for every
`A : Encryption.CCA2Adversary` and security level `n`, the two-world IND-CCA2 distinguishing
advantage of `(wordKeyGen T, wordEncrypt T OTS encodeVK, wordDecrypt T OTS encodeVK)` is at most
`2` times the sum of `wordCca2ToSelTag`'s selective-tag guessing advantage and
`wordCca2ToForger`'s one-time strong forgery probability.

Following the reduction pattern of [CanettiHaleviKatz2004] (Section 3, Theorem 1, originating in
the selective-ID IBE-to-CCA2 transform) and [Kiltz2006] (Section 4.1, Theorem 1, LNCS 3876,
p. 591), specialized to single-bit messages (`Bool`). -/
theorem advantage_cca2Game_word_le {T : WordTagPKE} {OTS : WordSignatureScheme}
    {encodeVK : ℕ → List Bool → List Bool} {sigBound : ℕ → ℕ → ℕ} {n : ℕ}
    (hsigBound : ∀ keys ∈ (ProbComp.eval (OTS.keyGen n)).support, ∀ msg sig,
      sig ∈ (ProbComp.eval (OTS.sign keys.2 msg)).support → sig.length ≤ sigBound n msg.length)
    (hencodeVK_inj : Function.Injective (encodeVK n))
    (A : Encryption.CCA2Adversary) :
    Game.advantage
        (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK) A false n))
        (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
          (wordDecrypt T OTS encodeVK) A true n)) ≤
      2 * (Game.guessingAdvantage
            (ProbComp.eval (T.selTagGame (wordCca2ToSelTag OTS encodeVK A) n)) +
          Game.succProbability (ProbComp.eval (OTS.sufOneTimeGame
            (wordCca2ToForger T OTS encodeVK sigBound A) n))) := by
  have h2 : Game.advantage
      (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
        (wordDecrypt T OTS encodeVK) A false n))
      (ProbComp.eval (Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
        (wordDecrypt T OTS encodeVK) A true n)) =
      2 * (tagPkeAt T n).cca2Advantage (OTS := OTS.toScheme n) (encodeVK n)
        (concreteBitAdv A n) := by
    have hg := Experiment.advantage_eq_two_mul_guessingAdvantage_guessBit (fun b =>
      Encryption.cca2Game encBool (wordKeyGen T) (wordEncrypt T OTS encodeVK)
        (wordDecrypt T OTS encodeVK) A b n)
    simpa only [Experiment.advantage, cca2Advantage, eval_guessBit_cca2Game_eq] using hg
  have hbound := (tagPkeAt T n).cca2Advantage_le (OTS := OTS.toScheme n) (encodeVK n)
    hencodeVK_inj (concreteBitAdv A n)
  have hselEq : (tagPkeAt T n).selTagAdvantage
      (cca2ToSelTag (OTS := OTS.toScheme n) (encodeVK n) (concreteBitAdv A n)) =
      Game.guessingAdvantage
        (ProbComp.eval (T.selTagGame (wordCca2ToSelTag OTS encodeVK A) n)) := by
    simp only [selTagAdvantage, eval_wordSelTagGame_eq]
  have hforgEq : ((OTS.toScheme n).oneTimeSufCmaExperiment
      ((tagPkeAt T n).cca2ToForger (OTS := OTS.toScheme n) (encodeVK n)
        (concreteBitAdv A n))).succProbability =
      Game.succProbability (ProbComp.eval (OTS.sufOneTimeGame
        (wordCca2ToForger T OTS encodeVK sigBound A) n)) := by
    simp only [Experiment.succProbability, eval_wordForgerGame_eq T OTS encodeVK n hsigBound]
  rw [hselEq, hforgEq] at hbound
  exact h2.le.trans (mul_le_mul_of_nonneg_left hbound zero_le)

/-! ### Asymptotic IND-CCA2 security of the word-level CHK transform -/

/-- **Asymptotic IND-CCA2 security of the word-level Canetti–Halevi–Katz / Kiltz transform**
([CanettiHaleviKatz2004], Section 3, Theorem 1, pp. 7–8 in IACR ePrint 2003/182; [Kiltz2006],
Section 4.1, Theorem 1, p. 591 in LNCS 3876): if `T` is an efficient, selective-tag weak CCA secure
word-level tag-based bit encryption family (`WordTagPKE.SelTagCCA`), `OTS` is a strongly
unforgeable one-time word signature scheme (`WordSignatureScheme.OneTimeSUFCMA`), and `encodeVK` is
polynomial-time computable and injective at every security parameter, then `(wordKeyGen T,
wordEncrypt T OTS encodeVK, wordDecrypt T OTS encodeVK)` is `Encryption.INDCCA2`-secure against
uniform strict oracle-PPT adversaries.

Deviations from [Kiltz2006] Theorem 1 (p. 591): specialized to single-bit messages (`Bool`, so
`Encryption.INDCCA2` is Boneh–Shoup Definition 12.2 single-challenge 1CCA, which implies full
multi-challenge CCA via `INDCCA2On.indcca2InterleavedOn`), uniform strict oracle-PPT adversaries,
explicit polynomial-time injective `encodeVK` mapping verification keys into tags (generalizing
Kiltz's identity map), and canonical-framing checks on CHK ciphertext words. -/
theorem word_indcca2 {T : WordTagPKE} {OTS : WordSignatureScheme}
    {encodeVK : ℕ → List Bool → List Bool}
    (hT : T.IsEfficient) (hSelTag : T.SelTagCCA) (hOTS : OTS.OneTimeSUFCMA)
    (hencodeVK_poly : ComputableInPolyTime (fun p : ℕ × List Bool => encodeVK p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hencodeVK_inj : ∀ n, Function.Injective (encodeVK n)) :
    Encryption.INDCCA2 (wordKeyGen T) (wordEncrypt T OTS encodeVK)
      (wordDecrypt T OTS encodeVK) := by
  obtain ⟨sigBound, hsigBound_poly, hsigBound⟩ := OTS.toSignatureScheme.exists_sign_length_bound
  intro A hA
  have hsel := hSelTag.negligible (wordCca2ToSelTag OTS encodeVK A)
    (isPPT_wordCca2ToSelTag hencodeVK_poly hA)
  have hforg := hOTS.negligible (wordCca2ToForger T OTS encodeVK sigBound A)
    (isOraclePPT_wordCca2ToForger hT hencodeVK_poly hsigBound_poly hA)
  negligible using fun n => advantage_cca2Game_word_le (hsigBound n) (hencodeVK_inj n) A

end TagPKE

end Cslib.Crypto.Protocols
