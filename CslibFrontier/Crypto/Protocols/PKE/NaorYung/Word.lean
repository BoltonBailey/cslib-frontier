/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.CCA.NonAdaptive
public import CslibFrontier.Crypto.Protocols.KEM.FujisakiOkamoto.Word
public import CslibFrontier.Crypto.Protocols.NIZK.CRS
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Structure
import CslibFrontier.Crypto.Computational.Encryption.CCA.Malleability
import CslibFrontier.Crypto.Protocols.PKE.NaorYung
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.RunState
import CslibFrontier.Languages.Probabilistic.QueryCount.Congr
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# The word-level Naor–Yung transform

This module instantiates the Naor–Yung transform `Cslib.Crypto.Protocols.NaorYung.scheme` over a
word-level explicit-coin public-key encryption family
`Cslib.Crypto.Protocols.FujisakiOkamoto.WordPKE`
and a word-level NIZK family `Cslib.Crypto.Protocols.WordCRSNIZK`, and lifts the six-hop bound to
asymptotic non-adaptive chosen-ciphertext security `Cslib.Crypto.Encryption.INDCCA1On`.

Keys, ciphertexts, statements and witnesses are framed bit-string tuples whose prefix fields use
`Cslib.Encoding.delimit` and whose final field sits unframed at the tail (matching
`enc_structure` on the structured records in `NaorYung`). `wordRel` enforces the message length
`P.msgLen n` and coin length `P.coinLen n` of `WordPKE`, so fixed-length `WordPKE` families
satisfy the correctness hypothesis.

The NIZK must only be zero knowledge and sound, not simulation sound [Sahai1999] (MIT author PDF
§1, Footnote 3, PDF p. 3). `malleable_not_indcca2On` formalizes that boundary: prepending a dummy
bit to every proof, which the verifier ignores (an equivalent list-order adaptation of Footnote 3's
ignored last bit), preserves zero knowledge and soundness, so the transformed scheme is still
`INDCCA1On`, but flipping that bit in the challenge gives a different valid ciphertext of the same
message, which breaks `INDCCA2On` with one decryption query after the challenge.

## Main definitions

* `Cslib.Crypto.Protocols.NaorYung.wordRel`, `Cslib.Crypto.Protocols.NaorYung.wordValid`: the
  word-level equal-plaintext relation and challenge-pair admissibility predicate.
* `Cslib.Crypto.Protocols.NaorYung.wordKeyGen`, `Cslib.Crypto.Protocols.NaorYung.wordEncrypt`,
  `Cslib.Crypto.Protocols.NaorYung.wordDecryptWith`,
  `Cslib.Crypto.Protocols.NaorYung.wordDecrypt`: the word-level Naor–Yung scheme.
* `Cslib.Crypto.Protocols.NaorYung.wordZKAdversary`,
  `Cslib.Crypto.Protocols.NaorYung.wordCPAAdversary`,
  `Cslib.Crypto.Protocols.NaorYung.wordSoundness`,
  `Cslib.Crypto.Protocols.NaorYung.wordCRS`: the certified word-level security reductions.
* `Cslib.Crypto.Protocols.NaorYung.padBitNIZK`: a NIZK family with a dummy leading proof bit.

## Main results

* `Cslib.Crypto.Protocols.NaorYung.word_correct`: correctness on messages of length `P.msgLen n`.
* `Cslib.Crypto.Protocols.NaorYung.isPPTOn_wordKeyGen`,
  `Cslib.Crypto.Protocols.NaorYung.isPPTOn_wordEncrypt`,
  `Cslib.Crypto.Protocols.NaorYung.computableInPolyTime_wordDecrypt`: efficiency certificates of
  the word-level scheme.
* `Cslib.Crypto.Protocols.NaorYung.isPPT_wordZKAdversary`,
  `Cslib.Crypto.Protocols.NaorYung.isPPT_wordCPAAdversary`,
  `Cslib.Crypto.Protocols.NaorYung.isPPTOn_wordSoundness`,
  `Cslib.Crypto.Protocols.NaorYung.isPPTOn_wordCRS`: efficiency certificates of the reductions.
* `Cslib.Crypto.Protocols.NaorYung.word_indcca1On`: IND-CPA security of the word family, and zero
  knowledge and adaptive soundness of the NIZK family, imply `INDCCA1On`.
* `Cslib.Crypto.Protocols.NaorYung.malleable_not_indcca2On`: with `padBitNIZK`, the scheme is
  `INDCCA1On` but not `INDCCA2On`.

## References

* [M. Naor and M. Yung, *Public-key cryptosystems provably secure against chosen ciphertext
  attacks*][NaorYung1990] (STOC '90; 1995 journal manuscript §3.3, printed pp. 12–13, and §4,
  Theorem 4.1, printed pp. 13–16).
* [A. Sahai, *Non-malleable non-interactive zero knowledge and adaptive chosen-ciphertext
  security*][Sahai1999] (FOCS '99; MIT author PDF §1 fn. 3 PDF p. 3, §2 Defs. 2.1–2.2 PDF p. 3 &
  Def. 2.3 PDF p. 4, §4 construction PDF p. 8, section PDF pp. 7–10).
-/

public section

namespace Cslib.Crypto.Protocols.NaorYung

open Probability Turing.MultiTapeTM FujisakiOkamoto
open scoped Encryption
open Cslib.Encoding (delimit undelimit dropDelimited undelimit_delimit_append
  dropDelimited_delimit_append)

/-! ### Structure encodings and decoders -/

private enc_structure encWordPublicKey : PublicKey (List Bool) (List Bool) where
  pk₀ : encBits,
  pk₁ : encBits,
  crs : encBits

private enc_structure encWordSecretKey : SecretKey (List Bool) (List Bool) (List Bool) where
  sk : encBits,
  pk₀ : encBits,
  pk₁ : encBits,
  crs : encBits

private enc_structure encWordCiphertext : Ciphertext (List Bool) (List Bool) where
  ct₀ : encBits,
  ct₁ : encBits,
  proof : encBits

private enc_structure encWordStatement : Statement (List Bool) (List Bool) where
  pk₀ : encBits,
  pk₁ : encBits,
  ct₀ : encBits,
  ct₁ : encBits

private enc_structure encWordWitness : Witness (List Bool) (List Bool) where
  msg : encBits,
  coin₀ : encBits,
  coin₁ : encBits

private enc_structure encWordZKState : ZKState (List Bool) (List Bool) where
  admissible : encBool,
  advState : encBits,
  ct₀ : encBits,
  ct₁ : encBits

private enc_structure encWordCPAState :
    CPAState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  admissible : encBool,
  advState : encBits,
  pk : encWordPublicKey,
  trap : encBits,
  otherCt : encBits

/-- Recording-oracle input `(1ⁿ, crs, k₀, k₁)` for `wordRecordingRun`. -/
private structure RecordingInput where
  n : ℕ
  crs : List Bool
  k₀ : List Bool × List Bool
  k₁ : List Bool × List Bool

private enc_structure encRecordingInput : RecordingInput where
  n : encUnary,
  crs : encBits,
  k₀ : (encProd encBits encBits),
  k₁ : (encProd encBits encBits)

private def decPublicKey (w : List Bool) : PublicKey (List Bool) (List Bool) :=
  let r₁ := dropDelimited w
  ⟨undelimit w, undelimit r₁, dropDelimited r₁⟩

private def decCiphertext (w : List Bool) : Ciphertext (List Bool) (List Bool) :=
  let r₁ := dropDelimited w
  ⟨undelimit w, undelimit r₁, dropDelimited r₁⟩

private def decWitness (w : List Bool) : Witness (List Bool) (List Bool) :=
  let r₁ := dropDelimited w
  ⟨undelimit w, undelimit r₁, dropDelimited r₁⟩

private def decBool (w : List Bool) : Bool := w == encBool true

private def decZKState (w : List Bool) : ZKState (List Bool) (List Bool) :=
  let r₁ := dropDelimited w
  let r₂ := dropDelimited r₁
  ⟨decBool (undelimit w), undelimit r₁, undelimit r₂, dropDelimited r₂⟩

private def decCPAState (w : List Bool) :
    CPAState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) :=
  let r₁ := dropDelimited w
  let r₂ := dropDelimited r₁
  let r₃ := dropDelimited r₂
  ⟨decBool (undelimit w), undelimit r₁, decPublicKey (undelimit r₂), undelimit r₃,
    dropDelimited r₃⟩

@[simp] private theorem decBool_list (b : Bool) : decBool [b] = b := by
  cases b <;> rfl

private theorem decCiphertext_enc (ct : Ciphertext (List Bool) (List Bool)) :
    decCiphertext (encWordCiphertext ct) = ct := by
  rcases ct with ⟨ct₀, ct₁, proof⟩
  simp [decCiphertext, encWordCiphertext_apply, encProd, encBits,
    undelimit_delimit_append, dropDelimited_delimit_append]

private theorem decZKState_enc (st : ZKState (List Bool) (List Bool)) :
    decZKState (encWordZKState st) = st := by
  rcases st with ⟨adm, adv, ct₀, ct₁⟩
  simp [decZKState, encWordZKState_apply, encProd, encBits,
    undelimit_delimit_append, dropDelimited_delimit_append]

private theorem decCPAState_enc
    (st : CPAState (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    decCPAState (encWordCPAState st) = st := by
  rcases st with ⟨adm, adv, ⟨pk₀, pk₁, crs⟩, trap, otherCt⟩
  simp [decCPAState, decPublicKey, encWordCPAState_apply, encWordPublicKey_apply, encProd, encBits,
    undelimit_delimit_append, dropDelimited_delimit_append]

private theorem encWordPublicKey_def (pk : PublicKey (List Bool) (List Bool)) :
    encWordPublicKey pk = delimit pk.pk₀ ++ (delimit pk.pk₁ ++ pk.crs) := rfl

private theorem encWordSecretKey_def (sk : SecretKey (List Bool) (List Bool) (List Bool)) :
    encWordSecretKey sk =
      delimit sk.sk ++ (delimit sk.pk₀ ++ (delimit sk.pk₁ ++ sk.crs)) := rfl

private theorem encWordCiphertext_def (ct : Ciphertext (List Bool) (List Bool)) :
    encWordCiphertext ct = delimit ct.ct₀ ++ (delimit ct.ct₁ ++ ct.proof) := rfl

private theorem encWordStatement_def (st : Statement (List Bool) (List Bool)) :
    encWordStatement st =
      delimit st.pk₀ ++ (delimit st.pk₁ ++ (delimit st.ct₀ ++ st.ct₁)) := rfl

@[local fun_prop] private theorem computableInPolyTime_decBool :
    ComputableInPolyTime decBool encBits encBool := by
  realize_ppt [decBool]

@[local fun_prop] private theorem computableInPolyTime_decPublicKey :
    ComputableInPolyTime decPublicKey encBits encWordPublicKey := by
  have := ComputableInPolyTime.undelimit
  have := ComputableInPolyTime.dropDelimited
  realize_ppt [decPublicKey]

@[local fun_prop] private theorem computableInPolyTime_decCiphertext :
    ComputableInPolyTime decCiphertext encBits encWordCiphertext := by
  have := ComputableInPolyTime.undelimit
  have := ComputableInPolyTime.dropDelimited
  realize_ppt [decCiphertext]

@[local fun_prop] private theorem computableInPolyTime_decZKState :
    ComputableInPolyTime decZKState encBits encWordZKState := by
  have := ComputableInPolyTime.undelimit
  have := ComputableInPolyTime.dropDelimited
  realize_ppt [decZKState]

@[local fun_prop] private theorem computableInPolyTime_decCPAState :
    ComputableInPolyTime decCPAState encBits encWordCPAState := by
  have := ComputableInPolyTime.undelimit
  have := ComputableInPolyTime.dropDelimited
  realize_ppt [decCPAState]

/-! ### The word-level scheme -/

variable (P : WordPKE) (N : WordCRSNIZK)

private theorem length_of_mem_support_coinSample (n : ℕ) {r : List Bool}
    (hr : r ∈ (ProbComp.eval (BitString.sampleList (P.coinLen n))).support) :
    r.length = P.coinLen n :=
  BitString.length_of_mem_support_uniformList ((BitString.eval_sampleList (P.coinLen n)).symm ▸ hr)

/-- The word-level equal-plaintext relation at parameter `n`: the witness `(m, r₀, r₁)` has valid
message length `P.msgLen n` and coin length `P.coinLen n`, and witnesses that the statement
`(pk₀, pk₁, c₀, c₁)` has `c₀ = encDet n pk₀ m r₀` and `c₁ = encDet n pk₁ m r₁`. -/
@[expose] def wordRel (n : ℕ) (w x : List Bool) : Prop :=
  let rx₁ := dropDelimited x
  let rx₂ := dropDelimited rx₁
  let rw₁ := dropDelimited w
  let m := undelimit w
  let r₀ := undelimit rw₁
  let r₁ := dropDelimited rw₁
  m.length = P.msgLen n ∧ r₀.length = P.coinLen n ∧ r₁.length = P.coinLen n ∧
    undelimit rx₂ = P.encDet n (undelimit x) m r₀ ∧
    dropDelimited rx₂ = P.encDet n (undelimit rx₁) m r₁

/-- Word-level key generation: two key pairs of `P` and an honest reference string; the public key
frames `pk₀`, `pk₁`, `crs` and the secret key frames `sk₀`, `pk₀`, `pk₁`, `crs`. -/
@[expose] def wordKeyGen (n : ℕ) : ProbComp (List Bool × List Bool) := do
  let k₀ ← P.keyGen n
  let k₁ ← P.keyGen n
  let crs ← (N n).setup
  return (delimit k₀.1 ++ (delimit k₁.1 ++ crs),
    delimit k₀.2 ++ (delimit k₀.1 ++ (delimit k₁.1 ++ crs)))

/-- Word-level encryption: encrypt under both public keys with uniform coins of length `P.coinLen n`
and prove plaintext equality; the ciphertext frames `c₀`, `c₁`, `π`. -/
@[expose] noncomputable def wordEncrypt (n : ℕ) (pk m : List Bool) : ProbComp (List Bool) := do
  let rpk₁ := dropDelimited pk
  let pk₀ := undelimit pk
  let pk₁ := undelimit rpk₁
  let crs := dropDelimited rpk₁
  let r₀ ← BitString.sampleList (P.coinLen n)
  let r₁ ← BitString.sampleList (P.coinLen n)
  let c₀ := P.encDet n pk₀ m r₀
  let c₁ := P.encDet n pk₁ m r₁
  let π ← (N n).prove crs (delimit pk₀ ++ (delimit pk₁ ++ (delimit c₀ ++ c₁)))
    (delimit m ++ (delimit r₀ ++ r₁))
  return delimit c₀ ++ (delimit c₁ ++ π)

/-- Word-level decryption with the key stored in `sk`: check the proof, then decrypt the first
ciphertext (or the second if `useSecond`). -/
@[expose] def wordDecryptWith (useSecond : Bool) (n : ℕ) (sk ct : List Bool) : Option (List Bool) :=
  let rsk₁ := dropDelimited sk
  let rsk₂ := dropDelimited rsk₁
  let rct₁ := dropDelimited ct
  let sk' := undelimit sk
  let pk₀ := undelimit rsk₁
  let pk₁ := undelimit rsk₂
  let crs := dropDelimited rsk₂
  let c₀ := undelimit ct
  let c₁ := undelimit rct₁
  let π := dropDelimited rct₁
  if (N n).verify crs (delimit pk₀ ++ (delimit pk₁ ++ (delimit c₀ ++ c₁))) π then
    P.dec n sk' (if useSecond then c₁ else c₀)
  else none

/-- Word-level decryption with `sk₀`. -/
abbrev wordDecrypt : ℕ → List Bool → List Bool → Option (List Bool) :=
  wordDecryptWith P N false

/-- A challenge pair is admissible for the word-level public key when it is admissible for both
component public keys. -/
@[expose] def wordValid (valid : ℕ → List Bool → List Bool → List Bool → Bool) (n : ℕ)
    (pk m₀ m₁ : List Bool) : Bool :=
  let rpk₁ := dropDelimited pk
  valid n (undelimit pk) m₀ m₁ && valid n (undelimit rpk₁) m₀ m₁

/-- **Correctness of the word-level Naor–Yung scheme** at every parameter on messages of length
`P.msgLen n`, from perfect correctness of `P` on generated keys, messages of length `P.msgLen n`,
and coins of length `P.coinLen n`, together with perfect completeness of `N` for `wordRel P`. -/
theorem word_correct
    (hP : ∀ n, ∀ keys ∈ (ProbComp.eval (P.keyGen n)).support, ∀ m, m.length = P.msgLen n →
      ∀ r, r.length = P.coinLen n → P.dec n keys.2 (P.encDet n keys.1 m r) = some m)
    (hN : N.Complete (wordRel P)) (n : ℕ) :
    ∀ keys ∈ (ProbComp.eval (wordKeyGen P N n)).support, ∀ m, m.length = P.msgLen n →
      ∀ ct ∈ (ProbComp.eval (wordEncrypt P N n keys.1 m)).support,
        wordDecrypt P N n keys.2 ct = some m := by
  intro keys hkeys m hm ct hct
  simp only [wordKeyGen, wordEncrypt] at hkeys hct
  supp_cases hkeys with ⟨k₀, hk₀, k₁, -, crs, hcrs, rfl⟩
  simp only [undelimit_delimit_append, dropDelimited_delimit_append] at hct
  supp_cases hct with ⟨r₀, hr₀, r₁, hr₁, π, hπ, rfl⟩
  have hr₀len := length_of_mem_support_coinSample P n hr₀
  have hr₁len := length_of_mem_support_coinSample P n hr₁
  have hrel : wordRel P n (delimit m ++ (delimit r₀ ++ r₁))
      (delimit k₀.1 ++ (delimit k₁.1 ++ (delimit (P.encDet n k₀.1 m r₀) ++
        P.encDet n k₁.1 m r₁))) := by
    simp [wordRel, undelimit_delimit_append, dropDelimited_delimit_append, hm, hr₀len, hr₁len]
  simp only [wordDecrypt, wordDecryptWith, undelimit_delimit_append,
    dropDelimited_delimit_append, hN n crs hcrs _ _ hrel π hπ, ↓reduceIte, Bool.false_eq_true]
  exact hP n k₀ hk₀ m hm r₀ hr₀len

/-! ### Efficiency of the word-level algorithms -/

variable {P N}

/-- Key generation of the word-level Naor–Yung scheme is uniform strict PPT. -/
theorem isPPTOn_wordKeyGen (hP : P.IsEfficient) (hN : N.IsPPT) :
    IsPPTOn encUnary (encProd encBits encBits) (wordKeyGen P N) := by
  have := hP.keyGen
  have := hN.setup
  have := ComputableInPolyTime.delimit
  realize_ppt [wordKeyGen]

/-- Encryption of the word-level Naor–Yung scheme is uniform strict PPT. -/
theorem isPPTOn_wordEncrypt (hP : P.IsEfficient) (hN : N.IsPPT) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun (n, pk, m) => wordEncrypt P N n pk m) := by
  have := hP.coinLen
  have := hP.encDet
  have := hN.prove
  have := ComputableInPolyTime.delimit
  have := ComputableInPolyTime.undelimit
  have := ComputableInPolyTime.dropDelimited
  realize_ppt [wordEncrypt]

private theorem computableInPolyTime_wordDecryptWith (hP : P.IsEfficient) (hN : N.IsPPT)
    (useSecond : Bool) :
    ComputableInPolyTime (fun (n, sk, ct) => wordDecryptWith P N useSecond n sk ct)
      (encKeyedInput encBits) (encSilentOption encBits) := by
  have := hP.dec
  have := hN.verify
  have := ComputableInPolyTime.delimit
  have := ComputableInPolyTime.undelimit
  have := ComputableInPolyTime.dropDelimited
  realize_ppt [wordDecryptWith]

/-- Decryption of the word-level Naor–Yung scheme is deterministic polynomial-time. -/
theorem computableInPolyTime_wordDecrypt (hP : P.IsEfficient) (hN : N.IsPPT) :
    ComputableInPolyTime (fun (n, sk, ct) => wordDecrypt P N n sk ct)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  computableInPolyTime_wordDecryptWith hP hN false

/-! ### The concrete scheme and adversary at one parameter -/

variable (P N)

private theorem wordRel_eq_enc (n : ℕ) (wit : Witness (List Bool) (List Bool))
    (st : Statement (List Bool) (List Bool)) :
    wordRel P n (encWordWitness wit) (encWordStatement st) ↔
      wit.msg.length = P.msgLen n ∧ wit.coin₀.length = P.coinLen n ∧
        wit.coin₁.length = P.coinLen n ∧ st.ct₀ = P.encDet n st.pk₀ wit.msg wit.coin₀ ∧
        st.ct₁ = P.encDet n st.pk₁ wit.msg wit.coin₁ := by
  rcases wit with ⟨m, r₀, r₁⟩
  rcases st with ⟨pk₀, pk₁, c₀, c₁⟩
  simp [wordRel, encWordWitness_apply, encWordStatement_apply, encProd, encBits,
    undelimit_delimit_append, dropDelimited_delimit_append]

/-- The explicit-coin scheme of `P` at parameter `n`, with uniform coins and raw decryption. -/
private noncomputable def pkeAt (n : ℕ) :
    ExplicitCoinPKE (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := P.keyGen n
  sampleCoins := BitString.sampleList (P.coinLen n)
  encDet := P.encDet n
  dec := P.dec n

/-- The NIZK of `N` at parameter `n` on structured statements and witnesses, encoded into words. -/
private def nizkAt (n : ℕ) :
    CRSNIZK (List Bool) (List Bool) (Statement (List Bool) (List Bool))
      (Witness (List Bool) (List Bool)) (List Bool) where
  setup := (N n).setup
  prove crs x w := (N n).prove crs (encWordStatement x) (encWordWitness w)
  verify crs x π := (N n).verify crs (encWordStatement x) π
  simSetup := (N n).simSetup
  simProve crs trap x := (N n).simProve crs trap (encWordStatement x)

/-- The guessing stage of a word adversary, run with an oracle that answers every query with the
empty word. For an adversary whose guessing stage makes no query, this is its guessing stage. -/
private def wordGuess (A : Encryption.WordCCA2Adversary) (n : ℕ) (st ct : List Bool) :
    ProbComp Bool :=
  Prod.fst <$> (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (Encryption.cca2Phase2Oracle encBits (fun _ _ _ => none) n [] ct))
    (A.guess n st ct)).run ()

/-- A word adversary as a concrete adversary at parameter `n`: decryption queries are unpacked and
replies encoded with `encSilentOption`. -/
private def concreteAdversary (A : Encryption.WordCCA2Adversary) (n : ℕ) :
    Adversary (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  choose pk := (fun c : Encryption.ChoiceOut (List Bool) => (c.toMessagePair, c.state)) <$>
    ProbOracleComp.simulate
      (fun q => encSilentOption encBits <$>
        ProbOracleComp.query
          (spec := fun _ : Ciphertext (List Bool) (List Bool) => Option (List Bool))
          (decCiphertext q.2))
      (A.choose n (encWordPublicKey pk))
  guess st ct := wordGuess A n st (encWordCiphertext ct)

/-- Phase 1 of `A` with the decryption oracle `wordDecryptWith P N useSecond n sk`. -/
private def wordRun (useSecond : Bool) (A : Encryption.WordCCA2Adversary) (n : ℕ)
    (pk sk : List Bool) : ProbComp (Encryption.ChoiceOut (List Bool)) :=
  ProbOracleComp.run (A.choose n pk) fun q =>
    pure (encSilentOption encBits (wordDecryptWith P N useSecond n sk q.2))

private theorem run_concreteAdversary_choose (A : Encryption.WordCCA2Adversary) (n : ℕ)
    (useSecond : Bool) (sk₀ pk₀ pk₁ crs : List Bool) :
    ProbOracleComp.run ((concreteAdversary A n).choose ⟨pk₀, pk₁, crs⟩) (fun c =>
        pure (decryptWith (pkeAt P n) (nizkAt N n) useSecond ⟨sk₀, pk₀, pk₁, crs⟩ c)) =
      (fun c : Encryption.ChoiceOut (List Bool) => (c.toMessagePair, c.state)) <$>
        wordRun P N useSecond A n (encWordPublicKey ⟨pk₀, pk₁, crs⟩)
          (encWordSecretKey ⟨sk₀, pk₀, pk₁, crs⟩) := by
  simp only [concreteAdversary, wordRun, ProbOracleComp.run_map, ProbOracleComp.run_simulate,
    ProbOracleComp.run_query, map_pure]
  congr 2
  funext q
  simp only [decryptWith, wordDecryptWith, decCiphertext, encWordSecretKey_def,
    encWordStatement_def, undelimit_delimit_append, dropDelimited_delimit_append, pkeAt, nizkAt]
  rfl

private theorem wordRun_eq_phase1 (useSecond : Bool) (A : Encryption.WordCCA2Adversary) (n : ℕ)
    (pk sk : List Bool) :
    (OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (Encryption.cca2Phase1Oracle encBits (wordDecryptWith P N useSecond) n sk))
        (A.choose n pk)).run () =
      (·, ()) <$> wordRun P N useSecond A n pk sk :=
  ProbOracleComp.runState_lift (A.choose n pk)
    (fun q => pure (encSilentOption encBits (wordDecryptWith P N useSecond n sk q.2))) ()

private theorem phase2_eq_wordGuess (A : Encryption.WordCCA2Adversary)
    (hA0 : ∀ n st ct, (A.guess n st ct).IsQueryBounded 0) (n : ℕ) (sk st ct : List Bool) :
    Prod.fst <$> (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (Encryption.cca2Phase2Oracle encBits (wordDecrypt P N) n sk ct)) (A.guess n st ct)).run () =
      wordGuess A n st ct := by
  unfold wordGuess
  rw [OracleComp.QueriesSatisfy.interpret_congr (hA0 n st ct).queriesSatisfy_false
    (handler' := OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (Encryption.cca2Phase2Oracle encBits (fun _ _ _ => none) n [] ct))
    (fun q hq => by cases q <;> simp_all)]

private theorem eval_cca2GameOn_eq (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (hA0 : ∀ n st ct, (A.guess n st ct).IsQueryBounded 0)
    (b : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.cca2GameOn (wordValid valid) encBits (wordKeyGen P N)
        (wordEncrypt P N) (wordDecrypt P N) A b n) =
      ProbComp.eval
        (cca1Experiment (valid n) (pkeAt P n) (nizkAt N n) (concreteAdversary A n) b) := by
  have hkeys : ∀ k₀ k₁ : List Bool × List Bool, ∀ crs,
      (delimit k₀.1 ++ (delimit k₁.1 ++ crs),
        delimit k₀.2 ++ (delimit k₀.1 ++ (delimit k₁.1 ++ crs))) =
        (encWordPublicKey ⟨k₀.1, k₁.1, crs⟩, encWordSecretKey ⟨k₀.2, k₀.1, k₁.1, crs⟩) :=
    fun _ _ _ => rfl
  simp only [Encryption.cca2GameOn, cca1Experiment, scheme, wordKeyGen, wordEncrypt, hkeys,
    wordRun_eq_phase1, run_concreteAdversary_choose, pmf_norm]
  simp only [pkeAt, nizkAt]
  peel_binds k₀ k₁ crs out
  simp only [validBoth, concreteAdversary, bind_pure_comp,
    phase2_eq_wordGuess P N A hA0,
    encWordPublicKey_def, undelimit_delimit_append, dropDelimited_delimit_append]
  cases b <;>
    by_cases hv : (valid n k₀.1 out.msg₀ out.msg₁ && valid n k₁.1 out.msg₀ out.msg₁) = true <;>
    simp [hv, wordValid, undelimit_delimit_append, dropDelimited_delimit_append,
      pmf_norm, MessagePair.select]

/-! ### Word-level reductions -/

/-- The word-level zero-knowledge distinguisher: `zkAdversary` at parameter `n`, with its state
encoded into a word. -/
noncomputable def wordZKAdversary (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (b : Bool) (n : ℕ) :
    TwoStage (List Bool) (List Bool × List Bool) (List Bool) Bool (List Bool) where
  choose crs := do
    let k₀ ← P.keyGen n
    let k₁ ← P.keyGen n
    let pk : PublicKey (List Bool) (List Bool) := ⟨k₀.1, k₁.1, crs⟩
    let sk : SecretKey (List Bool) (List Bool) (List Bool) := ⟨k₀.2, k₀.1, k₁.1, crs⟩
    let out ← wordRun P N false A n (encWordPublicKey pk) (encWordSecretKey sk)
    let r₀ ← BitString.sampleList (P.coinLen n)
    let r₁ ← BitString.sampleList (P.coinLen n)
    let ok := valid n k₀.1 out.msg₀ out.msg₁ && valid n k₁.1 out.msg₀ out.msg₁
    let m := if ok then (if b then out.msg₁ else out.msg₀) else List.replicate (P.msgLen n) false
    let c₀ := P.encDet n k₀.1 m r₀
    let c₁ := P.encDet n k₁.1 m r₁
    return ((encWordStatement ⟨k₀.1, k₁.1, c₀, c₁⟩, encWordWitness ⟨m, r₀, r₁⟩),
      encWordZKState ⟨ok, out.state, c₀, c₁⟩)
  guess st π :=
    let s := decZKState st
    if s.admissible then
      wordGuess A n s.advState (encWordCiphertext ⟨s.ct₀, s.ct₁, π⟩)
    else return false

private theorem eval_wordZK_eq (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (b : Bool) (n : ℕ) :
    ProbComp.eval ((N n).zkRealExperiment (wordZKAdversary P N valid A b n)) =
        ProbComp.eval ((nizkAt N n).zkRealExperiment
          (zkAdversary (valid n) (pkeAt P n) (nizkAt N n) (concreteAdversary A n)
            (List.replicate (P.msgLen n) false) b)) ∧
      ProbComp.eval ((N n).zkSimExperiment (wordZKAdversary P N valid A b n)) =
        ProbComp.eval ((nizkAt N n).zkSimExperiment
          (zkAdversary (valid n) (pkeAt P n) (nizkAt N n) (concreteAdversary A n)
            (List.replicate (P.msgLen n) false) b)) := by
  constructor <;>
  · simp only [CRSNIZK.zkRealExperiment, CRSNIZK.zkSimExperiment, wordZKAdversary, zkAdversary,
      run_concreteAdversary_choose, pmf_norm]
    simp only [pkeAt, nizkAt]
    peel_binds crs k₀ k₁ out
    simp only [decZKState_enc, concreteAdversary, validBoth]
    cases b <;>
      by_cases hv : (valid n k₀.1 out.msg₀ out.msg₁ && valid n k₁.1 out.msg₀ out.msg₁) = true <;>
      simp [hv, MessagePair.select, pmf_norm]

private theorem zkAdvantage_wordZK_eq (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (b : Bool) (n : ℕ) :
    (N n).zkAdvantage (wordZKAdversary P N valid A b n) =
      (nizkAt N n).zkAdvantage (zkAdversary (valid n) (pkeAt P n) (nizkAt N n)
        (concreteAdversary A n) (List.replicate (P.msgLen n) false) b) := by
  have h := eval_wordZK_eq P N valid A b n
  simp only [CRSNIZK.zkAdvantage, Experiment.advantage, h.1, h.2]

private theorem wordZKAdversary_valid (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (hvalid : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = true →
      m₀.length = P.msgLen n ∧ m₁.length = P.msgLen n)
    (A : Encryption.WordCCA2Adversary) (b : Bool) (n : ℕ) :
    CRSNIZK.ValidZKAdversary (wordRel P n) (wordZKAdversary P N valid A b n) := by
  intro crs x w st hp
  simp only [wordZKAdversary] at hp
  supp_cases hp with ⟨k₀, -, k₁, -, out, -, r₀, hr₀, r₁, hr₁, ⟨rfl, rfl⟩, -⟩
  have hr₀len := length_of_mem_support_coinSample P n hr₀
  have hr₁len := length_of_mem_support_coinSample P n hr₁
  rw [wordRel_eq_enc]
  refine ⟨?_, hr₀len, hr₁len, rfl, rfl⟩
  by_cases hv : (valid n k₀.1 out.msg₀ out.msg₁ && valid n k₁.1 out.msg₀ out.msg₁) = true
  · simp only [Bool.and_eq_true] at hv
    have hm := hvalid n k₀.1 out.msg₀ out.msg₁ hv.1
    cases b <;> simp [hv, hm.1, hm.2]
  · simp [hv]

/-- The word-level chosen-plaintext adversary: `cpaAdversary` at parameter `n`, with its state
encoded into a word. -/
noncomputable def wordCPAAdversary (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (useFirst : Bool) : Encryption.WordAdversary where
  choose n pkc := do
    let ko ← P.keyGen n
    let (crs, trap) ← (N n).simSetup
    let pk : PublicKey (List Bool) (List Bool) :=
      if useFirst then ⟨pkc, ko.1, crs⟩ else ⟨ko.1, pkc, crs⟩
    let sk : SecretKey (List Bool) (List Bool) (List Bool) :=
      ⟨ko.2, pk.pk₀, pk.pk₁, crs⟩
    let out ← wordRun P N useFirst A n (encWordPublicKey pk) (encWordSecretKey sk)
    let ro ← BitString.sampleList (P.coinLen n)
    return ⟨out.toMessagePair, encWordCPAState ⟨valid n ko.1 out.msg₀ out.msg₁, out.state, pk, trap,
      P.encDet n ko.1 (if useFirst then out.msg₁ else out.msg₀) ro⟩⟩
  guess n st cc := do
    let s := decCPAState st
    let c₀ := if useFirst then cc else s.otherCt
    let c₁ := if useFirst then s.otherCt else cc
    if s.admissible then
      let π ← (N n).simProve s.pk.crs s.trap (encWordStatement ⟨s.pk.pk₀, s.pk.pk₁, c₀, c₁⟩)
      wordGuess A n s.advState (encWordCiphertext ⟨c₀, c₁, π⟩)
    else
      return false

private theorem eval_wordCPA_eq (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (A : Encryption.WordCCA2Adversary) (useFirst b : Bool) (n : ℕ) :
    ProbComp.eval (Encryption.gameOn valid P.keyGen P.encrypt
        (wordCPAAdversary P N valid A useFirst) b n) =
      ProbComp.eval ((pkeAt P n).toPKE.cpaExperiment (valid n)
        (cpaAdversary (valid n) (pkeAt P n) (nizkAt N n) (concreteAdversary A n) useFirst) b) := by
  cases useFirst <;>
  · simp only [Encryption.gameOn, PKE.cpaExperiment, lrExperiment, ExplicitCoinPKE.toPKE,
      ExplicitCoinPKE.encrypt, WordPKE.encrypt, wordCPAAdversary, cpaAdversary, ↓reduceIte,
      Bool.false_eq_true, run_concreteAdversary_choose, pmf_norm]
    simp only [pkeAt, nizkAt]
    peel_binds kc ko ct out
    simp only [decCPAState_enc, concreteAdversary]
    cases b <;> by_cases hc : valid n kc.1 out.msg₀ out.msg₁ = true <;>
      by_cases ho : valid n ko.1 out.msg₀ out.msg₁ = true <;>
      simp [hc, ho, MessagePair.select, pmf_norm,
        show (fun _ : List Bool => false) = Function.const (List Bool) false from rfl,
        PMF.map_const]

/-- An unpacked decryption query is bad when its proof verifies but the two ciphertexts decrypt
differently under `sk₀` and `sk₁`. -/
private def wordBad (n : ℕ) (k₀ k₁ : List Bool × List Bool) (crs : List Bool)
    (ct : Ciphertext (List Bool) (List Bool)) : Bool :=
  (N n).verify crs (encWordStatement ⟨k₀.1, k₁.1, ct.ct₀, ct.ct₁⟩) ct.proof &&
    decide (P.dec n k₀.2 ct.ct₀ ≠ P.dec n k₁.2 ct.ct₁)

/-- The decryption oracle with `sk₀` that records the first bad query, unpacked. -/
private def wordRecordingOracle (n : ℕ) (k₀ k₁ : List Bool × List Bool) (crs : List Bool)
    (q : Unit × List Bool) :
    StateT (Option (Ciphertext (List Bool) (List Bool))) ProbComp (List Bool) := fun s =>
  let ct := decCiphertext q.2
  pure (encSilentOption encBits
      (wordDecryptWith P N false n (encWordSecretKey ⟨k₀.2, k₀.1, k₁.1, crs⟩) q.2),
    match s with
    | some c => some c
    | none => if wordBad P N n k₀ k₁ crs ct then some ct else none)

/-- Phase 1 of `A` with `wordRecordingOracle`, from the empty record. -/
private def wordRecordingRun (A : Encryption.WordCCA2Adversary) (n : ℕ) (crs : List Bool)
    (k₀ k₁ : List Bool × List Bool) :
    ProbComp (Encryption.ChoiceOut (List Bool) × Option (Ciphertext (List Bool) (List Bool))) :=
  (OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
    (wordRecordingOracle P N n k₀ k₁ crs))
    (A.choose n (encWordPublicKey ⟨k₀.1, k₁.1, crs⟩))).run none

/-- The word-level soundness prover: `soundnessAdversary` at parameter `n`. -/
def wordSoundness (A : Encryption.WordCCA2Adversary) (n : ℕ) (crs : List Bool) :
    ProbComp (Option (List Bool × List Bool)) := do
  let k₀ ← P.keyGen n
  let k₁ ← P.keyGen n
  let out ← wordRecordingRun P N A n crs k₀ k₁
  return out.2.map fun ct => (encWordStatement ⟨k₀.1, k₁.1, ct.ct₀, ct.ct₁⟩, ct.proof)

/-- The word-level reference-string distinguisher: whether `wordSoundness` finds a bad query. -/
def wordCRS (A : Encryption.WordCCA2Adversary) (n : ℕ) (crs : List Bool) : Experiment :=
  Option.isSome <$> wordSoundness P N A n crs

private theorem run_recordingOracle_concreteAdversary (A : Encryption.WordCCA2Adversary) (n : ℕ)
    (k₀ k₁ : List Bool × List Bool) (crs : List Bool) :
    (OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (recordingOracle (pkeAt P n) (nizkAt N n) k₀ k₁ crs))
        ((concreteAdversary A n).choose ⟨k₀.1, k₁.1, crs⟩)).run none =
      (fun p : Encryption.ChoiceOut (List Bool) × _ =>
          ((⟨p.1.msg₀, p.1.msg₁⟩, p.1.state), p.2)) <$>
        (OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (wordRecordingOracle P N n k₀ k₁ crs))
          (A.choose n (encWordPublicKey ⟨k₀.1, k₁.1, crs⟩))).run none := by
  simp only [concreteAdversary, OracleComp.interpret_map, ProbOracleComp.interpret_simulate,
    StateT.run_map]
  congr 3
  funext q
  rcases q with m | q
  · rfl
  · funext s
    change (encSilentOption encBits <$> recordingOracle (pkeAt P n) (nizkAt N n) k₀ k₁ crs
      (decCiphertext q.2)) s = wordRecordingOracle P N n k₀ k₁ crs q s
    simp only [wordRecordingOracle, wordDecryptWith, wordBad, decCiphertext,
      encWordSecretKey_def, encWordStatement_def, undelimit_delimit_append,
      dropDelimited_delimit_append, pkeAt, nizkAt]
    cases s <;> rfl

private theorem eval_wordSoundness_eq (A : Encryption.WordCCA2Adversary) (n : ℕ)
    (crs : List Bool) :
    ProbComp.eval (wordSoundness P N A n crs) =
      (ProbComp.eval (soundnessAdversary (pkeAt P n) (nizkAt N n) (concreteAdversary A n) crs)).map
        (Option.map fun p => (encWordStatement p.1, p.2)) := by
  simp only [wordSoundness, wordRecordingRun, soundnessAdversary,
    run_recordingOracle_concreteAdversary, pmf_norm]
  simp only [pkeAt]
  peel_binds k₀ k₁ out
  rcases out with ⟨_, _ | c⟩ <;> simp

private theorem exists_wordRel_enc_iff (n : ℕ) (st : Statement (List Bool) (List Bool)) :
    (∃ w, wordRel P n w (encWordStatement st)) ↔
      ∃ w, EqualRel (pkeAt P n) (fun m => m.length = P.msgLen n) w st := by
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨decWitness w, ?_⟩
    rcases st with ⟨pk₀, pk₁, c₀, c₁⟩
    simp only [wordRel, encWordStatement_def, undelimit_delimit_append,
      dropDelimited_delimit_append] at hw
    rcases hw with ⟨hm, hr₀, hr₁, hc₀, hc₁⟩
    refine ⟨hm, ?_, ?_, hc₀, hc₁⟩
    · rw [decWitness, pkeAt, BitString.eval_sampleList, BitString.mem_support_uniformList_iff]
      exact hr₀
    · rw [decWitness, pkeAt, BitString.eval_sampleList, BitString.mem_support_uniformList_iff]
      exact hr₁
  · rintro ⟨⟨m, r₀, r₁⟩, hm, hr₀, hr₁, hc₀, hc₁⟩
    refine ⟨encWordWitness ⟨m, r₀, r₁⟩, (wordRel_eq_enc P n ⟨m, r₀, r₁⟩ st).mpr ?_⟩
    rw [pkeAt, BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hr₀ hr₁
    exact ⟨hm, hr₀, hr₁, hc₀, hc₁⟩

private theorem eval_wordSoundnessExperiment_eq (A : Encryption.WordCCA2Adversary) (n : ℕ) :
    ProbComp.eval ((N n).soundnessExperiment (wordRel P n) (wordSoundness P N A n)) =
      ProbComp.eval ((nizkAt N n).soundnessExperiment
        (EqualRel (pkeAt P n) (fun m => m.length = P.msgLen n))
        (soundnessAdversary (pkeAt P n) (nizkAt N n) (concreteAdversary A n))) := by
  classical
  simp only [CRSNIZK.soundnessExperiment, eval_wordSoundness_eq, nizkAt, pmf_norm]
  peel_binds crs
  congr 1; funext out
  rcases out with _ | ⟨st, π⟩
  · rfl
  · simp only [Option.map_some]
    congr 2
    exact decide_eq_decide.mpr (not_congr (exists_wordRel_enc_iff P n st))

private theorem crsAdvantage_wordCRS_eq (A : Encryption.WordCCA2Adversary) (n : ℕ) :
    (N n).crsAdvantage (wordCRS P N A n) =
      (nizkAt N n).crsAdvantage
        (crsDistinguisher (pkeAt P n) (nizkAt N n) (concreteAdversary A n)) := by
  have h : ∀ crs, ProbComp.eval (wordCRS P N A n crs) =
      ProbComp.eval (crsDistinguisher (pkeAt P n) (nizkAt N n) (concreteAdversary A n) crs) :=
    fun crs => by
      simp only [wordCRS, crsDistinguisher, eval_wordSoundness_eq, pmf_norm]
      congr 1; funext x; cases x <;> rfl
  simp only [CRSNIZK.crsAdvantage, distAdvantage, Experiment.advantage, ProbComp.eval_bind, h]
  rfl

/-! ### Efficiency of the word-level reductions -/

variable {P N}

private theorem isPPTOn_wordRun (hP : P.IsEfficient) (hN : N.IsPPT)
    {A : Encryption.WordCCA2Adversary} (hA : A.IsPPT) (useSecond : Bool) :
    IsPPTOn encKeyPairInput (Encryption.encChoiceOut encBits)
      (fun (n, pk, sk) => wordRun P N useSecond A n pk sk) := by
  have h := (Encryption.isPPTOn_run_cca2Phase1Oracle
    (computableInPolyTime_wordDecryptWith hP hN useSecond) hA).map
      (ComputableInPolyTime.fst (Encryption.encChoiceOut encBits) (encFinEnum Unit))
  refine h.congr fun ⟨n, pk, sk⟩ => ?_
  simp [wordRun_eq_phase1]

private theorem isPPTOn_wordGuess {A : Encryption.WordCCA2Adversary} (hA : A.IsPPT) :
    IsPPTOn Encryption.encGuessInput encBool (fun (n, st, ct) => wordGuess A n st ct) :=
  ((Encryption.isPPTOn_run_cca2Phase2Oracle (encOut := encBits)
    (decrypt := fun _ _ _ => (none : Option (List Bool))) (.const none) hA).preprocess
      (prepare := fun p : ℕ × List Bool × List Bool =>
        (p.fst, ([] : List Bool), Prod.fst p.snd, Prod.snd p.snd))
      (by fun_prop)).map (ComputableInPolyTime.fst encBool (encFinEnum Unit))

/-- The word-level zero-knowledge distinguisher is uniform strict PPT. -/
theorem isPPT_wordZKAdversary (hP : P.IsEfficient) (hN : N.IsPPT)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun (n, pk, m₀, m₁) => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encBits) encBool)
    {A : Encryption.WordCCA2Adversary} (hA : A.IsPPT) (b : Bool) :
    TwoStage.IsPPT encBits (encProd encBits encBits) encBits encBool encBits
      (wordZKAdversary P N valid A b) := by
  have := isPPTOn_wordRun hP hN hA false
  have := isPPTOn_wordGuess hA
  have := hP.keyGen
  have := hP.msgLen
  have := hP.encDet
  have := hP.coinLen
  constructor
  · realize_ppt [wordZKAdversary]
  · realize_ppt [wordZKAdversary]

/-- The word-level chosen-plaintext adversary is uniform strict PPT. -/
theorem isPPT_wordCPAAdversary (hP : P.IsEfficient) (hN : N.IsPPT)
    {valid : ℕ → List Bool → List Bool → List Bool → Bool}
    (hvalid : ComputableInPolyTime (fun (n, pk, m₀, m₁) => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encBits) encBool)
    {A : Encryption.WordCCA2Adversary} (hA : A.IsPPT) (useFirst : Bool) :
    (wordCPAAdversary P N valid A useFirst).IsPPT := by
  have := isPPTOn_wordRun hP hN hA useFirst
  have := isPPTOn_wordGuess hA
  have := hP.keyGen
  have := hP.encDet
  have := hP.coinLen
  have := hN.simSetup
  have := hN.simProve
  constructor
  · realize_ppt [wordCPAAdversary]
  · realize_ppt [wordCPAAdversary]

/-- The word-level soundness prover is uniform strict PPT. -/
theorem isPPTOn_wordSoundness (hP : P.IsEfficient) (hN : N.IsPPT)
    {A : Encryption.WordCCA2Adversary} (hA : A.IsPPT) :
    IsPPTOn (encProd encUnary encBits) (encSilentOption (encProd encBits encBits))
      (fun (n, crs) => wordSoundness P N A n crs) := by
  have hRun : IsPPTOn encRecordingInput
      (encProd (Encryption.encChoiceOut encBits) (encSilentOption encWordCiphertext))
      (fun p : RecordingInput => wordRecordingRun P N A p.n p.crs p.k₀ p.k₁) := by
    have := hP.dec
    have := hN.verify
    have := computableInPolyTime_wordDecryptWith hP hN false
    have h := hA.choose.run_interpret_preprocess (operationEncoding := encFinEnum Unit)
      (input := encRecordingInput)
      (stateEncoding := encSilentOption encWordCiphertext)
      (handler := fun p => wordRecordingOracle P N p.n p.k₀ p.k₁ p.crs)
      (prepare := fun p => (p.n, encWordPublicKey ⟨p.k₀.1, p.k₁.1, p.crs⟩))
      (initial := fun _ => none)
      (resources := fun p w =>
        (encSilentOption encBits (wordDecryptWith P N false p.n
          (encWordSecretKey ⟨p.k₀.2, p.k₀.1, p.k₁.1, p.crs⟩) w)).length +
          (encSilentOption encWordCiphertext (some (decCiphertext w))).length)
      (by realize_ppt) (by realize_ppt [wordRecordingOracle, wordBad]) (by realize_ppt)
      (fun _ _ => True) (fun _ => trivial) (by realize_ppt) (fun a req state _ result hresult => by
        simp only [wordRecordingOracle, ProbComp.eval_pure, PMF.support_pure,
          Set.mem_singleton_iff] at hresult
        subst hresult
        refine ⟨trivial, Nat.le_add_right _ _, ?_⟩
        cases state <;> dsimp only [Option.none_or, Option.some_or] <;>
          first | (split_ifs <;> simp) | simp)
    exact h.congr fun _ => rfl
  have hRun' := hRun.preprocess
    (prepare := fun p : ((ℕ × List Bool) × (List Bool × List Bool)) × (List Bool × List Bool) =>
      match p with
      | (((n, crs), k₀), k₁) => RecordingInput.mk n crs k₀ k₁)
    (by realize_ppt)
  have := hP.keyGen
  realize_ppt [wordSoundness]

/-- The word-level reference-string distinguisher is uniform strict PPT. -/
theorem isPPTOn_wordCRS (hP : P.IsEfficient) (hN : N.IsPPT)
    {A : Encryption.WordCCA2Adversary} (hA : A.IsPPT) :
    IsPPTOn (encProd encUnary encBits) encBool (fun (n, crs) => wordCRS P N A n crs) := by
  have := isPPTOn_wordSoundness hP hN hA
  realize_ppt [wordCRS]

/-! ### Asymptotic security -/

/-- **Non-adaptive chosen-ciphertext security of the word-level Naor–Yung scheme**
[NaorYung1990] (1995 journal manuscript §3.3 printed pp. 12–13 and §4 Theorem 4.1 printed
pp. 13–16; multi-bit formulation with adaptive single-theorem NIZK as in [Sahai1999] MIT author PDF
§2 Defs. 2.1–2.2 PDF p. 3 and §4 construction PDF p. 8): if `P` is efficient, perfectly correct on
messages of length `P.msgLen n` and coins of length `P.coinLen n`, and IND-CPA secure, and `N` is
efficient, zero knowledge and adaptively sound for `wordRel P`, then the word-level scheme is
`INDCCA1On` for pairs in `P.IsMessagePair` under both component public keys.

Deviations from [NaorYung1990] Theorem 4.1: encrypts multi-bit messages directly rather than
bit-by-bit, uses adaptive single-theorem NIZK (`simSetup` independent of the statement) against
uniform strict PPT adversaries rather than non-adaptive certifying NIZK, and derives
reference-string indistinguishability from `IsZK.isCRSIndist` by encrypting
`List.replicate (P.msgLen n) false`. -/
theorem word_indcca1On (hP : P.IsEfficient)
    (hcorr : ∀ n, ∀ keys ∈ (ProbComp.eval (P.keyGen n)).support, ∀ m, m.length = P.msgLen n →
      ∀ r, r.length = P.coinLen n → P.dec n keys.2 (P.encDet n keys.1 m r) = some m)
    (hN : N.IsPPT) (hCPA : P.INDCPA) (hZK : N.IsZK (wordRel P)) (hSnd : N.IsSound (wordRel P)) :
    Encryption.INDCCA1On (wordValid P.IsMessagePair) encBits encBits (wordKeyGen P N)
      (wordEncrypt P N) (wordDecrypt P N) := by
  have := hP.keyGen; have := hP.encDet; have := hP.coinLen; have := hP.msgLen
  have hvalid : ComputableInPolyTime (fun (n, pk, m₀, m₁) => P.IsMessagePair n pk m₀ m₁)
      (Encryption.encChallengePairInput encBits) encBool := by realize_ppt [WordPKE.IsMessagePair]
  have hvalidLen : ∀ n pk m₀ m₁, P.IsMessagePair n pk m₀ m₁ = true →
      m₀.length = P.msgLen n ∧ m₁.length = P.msgLen n := fun n pk m₀ m₁ h => by
    simpa [WordPKE.IsMessagePair, Bool.and_eq_true, beq_iff_eq] using h
  have hCRS : N.IsCRSIndist := hZK.isCRSIndist
    (fun n => do
      let k ← P.keyGen n; let r ← BitString.sampleList (P.coinLen n)
      let m := List.replicate (P.msgLen n) false
      return (encWordStatement ⟨k.1, k.1, P.encDet n k.1 m r, P.encDet n k.1 m r⟩,
        encWordWitness ⟨m, r, r⟩))
    (by realize_ppt) (fun n p hp => by
      supp_cases hp with ⟨k, -, r, hr, rfl⟩
      have hrlen := length_of_mem_support_coinSample P n hr
      exact (wordRel_eq_enc P n _ _).mpr ⟨by simp, hrlen, hrlen, rfl, rfl⟩)
  set valid := P.IsMessagePair
  rintro A ⟨hA, hA0⟩
  have hzk : ∀ b, Negligible fun n => (N n).zkAdvantage (wordZKAdversary P N valid A b n) :=
    fun b => hZK.negligible_of_eventually_valid _ (isPPT_wordZKAdversary hP hN hvalid hA b)
      (Filter.Eventually.of_forall (wordZKAdversary_valid P N valid hvalidLen A b))
  have hcpa : ∀ u, Negligible fun n => Game.advantage
      (ProbComp.eval
        (Encryption.gameOn valid P.keyGen P.encrypt (wordCPAAdversary P N valid A u) false n))
      (ProbComp.eval
        (Encryption.gameOn valid P.keyGen P.encrypt (wordCPAAdversary P N valid A u) true n)) :=
    fun u => hCPA _ (isPPT_wordCPAAdversary hP hN hvalid hA u)
  have hcrs := hCRS _ (isPPTOn_wordCRS hP hN hA)
  have hsnd := hSnd _ (isPPTOn_wordSoundness hP hN hA)
  dsimp only
  negligible using fun n => by
    have hcorr' : ∀ keys ∈ (ProbComp.eval (pkeAt P n).keyGen).support, ∀ m,
        m.length = P.msgLen n → ∀ r ∈ (ProbComp.eval (pkeAt P n).sampleCoins).support,
          (pkeAt P n).dec keys.2 ((pkeAt P n).encDet keys.1 m r) = some m := by
      intro keys hk m hm r hr
      rw [pkeAt, BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hr
      exact hcorr n keys hk m hm r hr
    simpa only [cca1Advantage, Experiment.advantage, ← eval_cca2GameOn_eq P N valid A hA0,
      ← zkAdvantage_wordZK_eq P N valid A, ← eval_wordCPA_eq P N valid A,
      ← crsAdvantage_wordCRS_eq P N A n, Experiment.succProbability,
      ← eval_wordSoundnessExperiment_eq P N A n] using
      cca1On_advantage_le (valid n) (pkeAt P n) (nizkAt N n) (concreteAdversary A n)
        (fun m => m.length = P.msgLen n) (List.replicate (P.msgLen n) false) hcorr'

/-! ### Zero knowledge and soundness do not give chosen-ciphertext security after the challenge -/

variable (N)

/-- The NIZK family `N` with a dummy leading bit on every proof: proofs are `false :: π`, and the
verifier ignores the leading bit of a nonempty proof. -/
@[expose] def padBitNIZK : WordCRSNIZK := fun n =>
  { setup := (N n).setup
    prove crs x w := (false :: ·) <$> (N n).prove crs x w
    verify crs x π := !(π == []) && (N n).verify crs x π.tail
    simSetup := (N n).simSetup
    simProve crs trap x := (false :: ·) <$> (N n).simProve crs trap x }

/-- Flip the dummy leading bit of the proof of a word-level ciphertext to `true`. -/
private def maulFlipProofBit (ct : List Bool) : List Bool :=
  let c := decCiphertext ct
  encWordCiphertext ⟨c.ct₀, c.ct₁, true :: c.proof.tail⟩

variable {N}

private theorem padBitNIZK_isPPT (hN : N.IsPPT) : (padBitNIZK N).IsPPT := by
  have := hN.setup
  have := hN.prove
  have := hN.verify
  have := hN.simSetup
  have := hN.simProve
  exact ⟨by realize_ppt [padBitNIZK], by realize_ppt [padBitNIZK], by realize_ppt [padBitNIZK],
    by realize_ppt [padBitNIZK], by realize_ppt [padBitNIZK]⟩

private theorem padBitNIZK_isZK {Rel : ℕ → List Bool → List Bool → Prop} (hZK : N.IsZK Rel) :
    (padBitNIZK N).IsZK Rel := by
  rcases hZK with ⟨hsimSetup, hsimProve, hZK⟩
  refine ⟨hsimSetup, by realize_ppt [padBitNIZK], fun D hD => ?_⟩
  let D' : ℕ → TwoStage (List Bool) (List Bool × List Bool) (List Bool) Bool (List Bool) :=
    fun n => { choose := (D n).choose, guess := fun st π => (D n).guess st (false :: π) }
  have hD' : TwoStage.IsPPT encBits (encProd encBits encBits) encBits encBool encBits D' := by
    have := hD.choose
    have := hD.guess
    exact ⟨by realize_ppt [D'], by realize_ppt [D']⟩
  refine (hZK D' hD').congr fun n => ?_
  simp [CRSNIZK.zkAdvantage, CRSNIZK.zkRealExperiment, CRSNIZK.zkSimExperiment, padBitNIZK, D',
    CRSNIZK.ValidZKAdversary, pmf_norm]
  rfl

private theorem padBitNIZK_isSound {Rel : ℕ → List Bool → List Bool → Prop}
    (hSnd : N.IsSound Rel) : (padBitNIZK N).IsSound Rel := by
  intro B hB
  let strip : Option (List Bool × List Bool) → Option (List Bool × List Bool) := fun r =>
    match r with
    | none => none
    | some p => if p.2 = [] then none else some (p.1, p.2.tail)
  have hB' : IsPPTOn (encProd encUnary encBits) (encSilentOption (encProd encBits encBits))
      (fun (n, crs) => strip <$> B n crs) := by
    realize_ppt [strip]
  refine negligible_of_le (hSnd (fun n crs => strip <$> B n crs) hB') fun n =>
    le_of_eq (congrArg Game.succProbability ?_)
  classical
  simp only [CRSNIZK.soundnessExperiment, padBitNIZK, pmf_norm]
  peel_binds crs r
  rcases r with _ | ⟨x, _ | ⟨a, π⟩⟩ <;> simp [strip]

/-- **The Naor–Yung transform with a malleable NIZK** ([NaorYung1990], [Sahai1999] MIT author PDF
§1 fn. 3, PDF p. 3): with `padBitNIZK N` and non-empty messages (`∀ n, 1 ≤ P.msgLen n`), the
word-level scheme is still `INDCCA1On`, but flipping the dummy leading proof bit of the challenge
(an equivalent list-order adaptation of Footnote 3's ignored/flipped last bit) gives a different
valid encryption of the same message, so one decryption query after the challenge breaks
`INDCCA2On`. Chosen-ciphertext security after the challenge needs a stronger NIZK, such as a
simulation-sound one. -/
theorem malleable_not_indcca2On (hP : P.IsEfficient)
    (hcorr : ∀ n, ∀ keys ∈ (ProbComp.eval (P.keyGen n)).support, ∀ m, m.length = P.msgLen n →
      ∀ r, r.length = P.coinLen n → P.dec n keys.2 (P.encDet n keys.1 m r) = some m)
    (hN : N.IsPPT) (hNcomp : N.Complete (wordRel P)) (hCPA : P.INDCPA)
    (hZK : N.IsZK (wordRel P)) (hSnd : N.IsSound (wordRel P))
    (hmsg : ∀ n, 1 ≤ P.msgLen n) :
    Encryption.INDCCA1On (wordValid P.IsMessagePair) encBits encBits (wordKeyGen P (padBitNIZK N))
        (wordEncrypt P (padBitNIZK N)) (wordDecrypt P (padBitNIZK N)) ∧
      ¬Encryption.INDCCA2On (wordValid P.IsMessagePair) encBits encBits
        (wordKeyGen P (padBitNIZK N))
        (wordEncrypt P (padBitNIZK N)) (wordDecrypt P (padBitNIZK N)) := by
  have := hP.msgLen
  let msg₀ : ℕ → List Bool → List Bool := fun n _ => List.replicate (P.msgLen n) false
  let msg₁ : ℕ → List Bool → List Bool := fun n _ => List.replicate (P.msgLen n) true
  have hadm : ∀ n, ∀ keys ∈ (ProbComp.eval (wordKeyGen P (padBitNIZK N) n)).support,
      wordValid P.IsMessagePair n keys.1 (msg₀ n keys.1) (msg₁ n keys.1) = true := by
    intro n keys _; simp [wordValid, WordPKE.IsMessagePair, msg₀, msg₁]
  refine ⟨word_indcca1On (N := padBitNIZK N) hP hcorr (padBitNIZK_isPPT hN) hCPA
    (padBitNIZK_isZK hZK) (padBitNIZK_isSound hSnd),
    Encryption.not_indcca2On_of_maulAdversary (msg₀ := msg₀) (msg₁ := msg₁)
      (maul := fun _ _ ct => maulFlipProofBit ct)
      (target := fun n pk => encSilentOption encBits (some (msg₁ n pk)))
      (by realize_ppt [msg₀]) (by realize_ppt [msg₁]) (by realize_ppt [maulFlipProofBit])
      (by realize_ppt) hadm ?_⟩
  intro n bit keys hkeys ct hct
  simp only [wordKeyGen, wordEncrypt, padBitNIZK] at hkeys hct
  supp_cases hkeys with ⟨k₀, hk₀, k₁, hk₁, crs, hcrs, rfl⟩
  simp only [undelimit_delimit_append, dropDelimited_delimit_append] at hct
  supp_cases hct with ⟨r₀, hr₀, r₁, hr₁, _, ⟨π, hπ, rfl⟩, rfl⟩
  have hr₀len := length_of_mem_support_coinSample P n hr₀
  have hr₁len := length_of_mem_support_coinSample P n hr₁
  set m := if bit then msg₁ n (delimit k₀.1 ++ (delimit k₁.1 ++ crs))
    else msg₀ n (delimit k₀.1 ++ (delimit k₁.1 ++ crs))
  have hmlen : m.length = P.msgLen n := by cases bit <;> simp [m, msg₀, msg₁]
  have hrel : wordRel P n (delimit m ++ (delimit r₀ ++ r₁))
      (delimit k₀.1 ++ (delimit k₁.1 ++ (delimit (P.encDet n k₀.1 m r₀) ++
        P.encDet n k₁.1 m r₁))) := by
    simp [wordRel, undelimit_delimit_append, dropDelimited_delimit_append, hmlen, hr₀len, hr₁len]
  have hvis := hNcomp n crs hcrs _ _ hrel π hπ
  refine ⟨fun heq => ?_, ?_⟩
  · have h := congrArg (fun w => (decCiphertext w).proof) heq
    rw [show delimit (P.encDet n k₀.1 m r₀) ++ (delimit (P.encDet n k₁.1 m r₁) ++ (false :: π)) =
      encWordCiphertext ⟨P.encDet n k₀.1 m r₀, P.encDet n k₁.1 m r₁, false :: π⟩ from rfl] at h
    simp only [maulFlipProofBit, decCiphertext_enc] at h
    simp at h
  · have hdec : wordDecrypt P (padBitNIZK N) n
        (delimit k₀.2 ++ (delimit k₀.1 ++ (delimit k₁.1 ++ crs)))
        (maulFlipProofBit (delimit (P.encDet n k₀.1 m r₀) ++
          (delimit (P.encDet n k₁.1 m r₁) ++ (false :: π)))) = some m := by
      rw [show delimit (P.encDet n k₀.1 m r₀) ++ (delimit (P.encDet n k₁.1 m r₁) ++
          (false :: π)) = encWordCiphertext ⟨P.encDet n k₀.1 m r₀, P.encDet n k₁.1 m r₁,
            false :: π⟩ from rfl, maulFlipProofBit, decCiphertext_enc]
      simp only [wordDecrypt, wordDecryptWith, padBitNIZK, encWordCiphertext_def,
        undelimit_delimit_append, dropDelimited_delimit_append, List.tail_cons, hvis,
        ↓reduceIte, Bool.false_eq_true]
      exact hcorr n k₀ hk₀ m hmlen r₀ hr₀len
    rw [hdec, (encSilentOption encBits).injective.eq_iff, Option.some.injEq]
    cases bit
    · simp only [m, msg₀, msg₁, Bool.false_eq_true, ↓reduceIte, iff_false]
      intro hne
      have h0 := congrArg List.head? hne
      cases hm' : P.msgLen n with
      | zero => have := hmsg n; omega
      | succ k => simp [hm', List.replicate_succ] at h0
    · simp [m]

end Cslib.Crypto.Protocols.NaorYung

