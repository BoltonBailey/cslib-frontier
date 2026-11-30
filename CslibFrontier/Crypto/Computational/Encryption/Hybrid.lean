/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Basic
public import CslibFrontier.Crypto.Computational.Encryption.KEMDEM
public import CslibFrontier.Crypto.Computational.Encryption.PolyTime
public import CslibFrontier.Foundations.Data.BitString.List.Operations
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Probability.BitString.List
import CslibFrontier.Probability.PMF
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT

/-!
# KEM–DEM hybrid public-key encryption

A Key Encapsulation Mechanism (KEM) samples a public/secret key pair `(pk, sk) ← keyGen n` and
encapsulates a symmetric key `(k, ctKem) ← encaps n pk` ([BonehShoup2023], Exercise 11.9). Its
chosen-plaintext security `KEMINDCPA` asks that replacing the encapsulated key `k` with an
independent uniform `keyLen n`-bit key is computationally indistinguishable to every uniform strict
PPT distinguisher receiving `(pk, (k, ctKem))`. This is the KEM security of [CramerShoup2003],
Section 7.1.2, restricted to adversaries that make no decryption queries. It is stronger than the
semantic security of Exercise 11.9, whose challenger does not give the distinguisher `pk`.

A Data Encapsulation Mechanism (DEM) over message space `Msg` encrypts a single challenge message
under a fresh uniform `keyLen n`-bit key ([BonehShoup2023], Section 2.2, Attack Game 2.1, p. 16,
and Definition 2.2). As for public-key encryption (`Encryption.gameOn`), `demKeyGameOn` takes a
challenge-pair admissibility predicate `valid`, and an inadmissible pair makes it output `false`
in both experiments. `demKeyGame` and `DEMOneTimeKeyINDCPAOf` are the always-true case. The
normalized interfaces `demGameOn`, `demGame`, and `DEMOneTimeINDCPAOf` specialize to `keyLen n = n`;
`DEMOneTimeINDCPA` specializes further to single-bit messages, and `DEMOneTimeWordINDCPA` imposes
Attack Game 2.1's equal-length rule on bit words.

Combining `encaps` with `encryptSym` produces the hybrid public-key encryption scheme
`hybridEncrypt encaps encryptSym` (`hybridDecrypt ctSpace decaps decryptSym`, Exercise 11.9(a)). If
the KEM satisfies `KEMINDCPA` and the DEM is one-time IND-CPA secure, then
`hybridEncrypt encaps encryptSym` is IND-CPA secure: `KEMINDCPA.hybrid_indcpa` for unrestricted
challenge pairs, and `KEMINDCPA.hybrid_indcpaOn` under an admissibility predicate that ignores the
public key, such as the equal-length rule. This is a corrected form of Exercise 11.9(b), not the
printed exercise: under the exercise's KEM notion, whose challenger does not give the distinguisher
`pk`, part (b) is false (`KEMINDCPA` gives a counterexample). We formalize both the single
hidden-bit KEM distinguisher bound of the corrected form (`advantage_hybridGame_le_two_mul`) and its
two-distinguisher triangle-inequality variant (`advantage_hybridGame_le`), together with
non-vacuous single-bit and `n`-bit word one-time pad DEM instantiations (`otpEncrypt`,
`otpDecrypt`, `demOneTimeINDCPA_otpEncrypt`, `KEMINDCPA.hybrid_otpEncrypt_indcpa`,
`otpWordEncrypt`, `otpWordDecrypt`, `demOneTimeINDCPA_otpWordEncrypt`,
`demOneTimeWordINDCPA_otpWordEncrypt`, `KEMINDCPA.hybrid_otpWordEncrypt_indcpa`).

Relative to [Boneh and Shoup, Exercise 11.9][BonehShoup2023], this development has the following
representation conventions:
* Plaintext messages are parameterized by `Msg : Type` (with message encoding
  `encMsg : Msg ↪ List Bool` for PPT admissibility), matching `Encryption.gameOn` and
  `Encryption.INDCPAOn` in `CslibFrontier/Crypto/Computational/Encryption/Basic.lean`.
* The DEM adversary receives the empty public key `[]`; `demKeyGameOn valid` evaluates `valid`
  at it. `KEMINDCPA.hybrid_indcpaOn` therefore asks that `valid` ignore the public key.
* Both the ideal KEM key distribution and the one-time DEM key distribution at security parameter
  `n` are uniform `keyLen n`-bit strings (`BitString.sampleList (keyLen n)`). The schedule is
  a function of the security parameter; `fun n => n` recovers the normalized convention.
  A native unary polynomial-time certificate for `keyLen` certifies ideal sampling. The security
  reductions themselves do not sample ideal keys and need no such premise. Because `encaps` returns
  arbitrary bit lists and `KEMINDCPA` requires only negligible distinguishing advantage, finitely
  many or negligibly probable length deviations remain compatible with `KEMINDCPA`, whereas
  non-negligible length deviations are detectable (as in `not_kemINDCPA_leaking`).
* Decapsulation and symmetric decryption return `Option`, with `none` denoting rejection.
  `hybridDecrypt ctSpace decaps decryptSym` first checks canonical ciphertext-pair framing and KEM
  ciphertext-space membership `ctSpace n (undelimit ct)`, and propagates either component failure;
  accepted empty keys/messages remain distinct from rejection. `hybridDecrypt_hybridEncrypt`
  states exact recovery as `some msg` on supported ciphertexts under component correctness and
  KEM ciphertext-space membership.
* In `kemRealGame` and `kemIdealGame`, the KEM distinguisher receives the public key `pk`
  explicitly alongside `(k, ctKem)` (encoded as `(pk, (k, ctKem))`). Exercise 11.9 (p. 460) has the
  challenger send only `(k_b, c_kem)`. Giving `pk` makes `KEMINDCPA` a stronger assumption than the
  printed one, and part (b) needs it: the reduction distinguisher runs `adversary.choose n pk`, and
  under the printed notion part (b) is false (see `KEMINDCPA`).

## Main definitions

* `Cslib.Crypto.Encryption.kemRealGameWith`, `Cslib.Crypto.Encryption.kemIdealGameWith`:
  shared challenger continuations for the CPA and adaptive decapsulation experiments.
* `Cslib.Crypto.Encryption.encKEMChallenge`: the encoding of a KEM distinguisher's input
  `(pk, (k, ctKem))`.
* `Cslib.Crypto.Encryption.kemRealGame`, `Cslib.Crypto.Encryption.kemIdealGame`,
  `Cslib.Crypto.Encryption.KEMINDCPA`: real and ideal KEM IND-CPA experiments and security.
* `Cslib.Crypto.Encryption.demGameOn`, `Cslib.Crypto.Encryption.demGame`,
  `Cslib.Crypto.Encryption.demKeyGameOn`, `Cslib.Crypto.Encryption.demKeyGame`,
  `Cslib.Crypto.Encryption.DEMOneTimeINDCPAOn`, `Cslib.Crypto.Encryption.DEMOneTimeINDCPAOf`,
  `Cslib.Crypto.Encryption.DEMOneTimeINDCPA`,
  `Cslib.Crypto.Encryption.DEMOneTimeWordINDCPA`,
  `Cslib.Crypto.Encryption.DEMOneTimeKeyINDCPAOn`, `Cslib.Crypto.Encryption.DEMOneTimeKeyINDCPAOf`,
  `Cslib.Crypto.Encryption.DEMOneTimeKeyINDCPA`,
  `Cslib.Crypto.Encryption.DEMOneTimeKeyWordINDCPA`: one-time symmetric encryption experiments and
  security at normalized (`n`-bit) and arbitrary (`keyLen n`-bit) key lengths, with and without an
  admissibility predicate.
* `Cslib.Crypto.Encryption.hybridEncrypt`, `Cslib.Crypto.Encryption.hybridDecrypt`: KEM–DEM
  hybrid encryption and deterministic decryption.
* `Cslib.Crypto.Encryption.wordKEM`, `Cslib.Crypto.Encryption.wordCipher`,
  `Cslib.Crypto.Encryption.AdversaryOf.toHybridTwoStage`: the word-level KEM, DEM and adversary at
  security parameter `n`, viewed as a typed `KEM`, `Cipher` and two-stage hybrid adversary.
* `Cslib.Crypto.Encryption.hybridToKEMDistinguisher`,
  `Cslib.Crypto.Encryption.hybridToKEMHiddenBitDistinguisher`,
  `Cslib.Crypto.Encryption.hybridToDEMAdversary`: the certified uniform reductions.
* `Cslib.Crypto.Encryption.otpEncrypt`, `Cslib.Crypto.Encryption.otpDecrypt`,
  `Cslib.Crypto.Encryption.otpWordEncrypt`, `Cslib.Crypto.Encryption.otpWordDecrypt`,
  `Cslib.Crypto.Encryption.otpKeyWordEncrypt`, `Cslib.Crypto.Encryption.otpKeyWordDecrypt`:
  one-time pad single-bit, `n`-bit word, and `keyLen n`-bit word DEMs.

## Main results

* `Cslib.Crypto.Encryption.isPPTOn_kemRealGame`,
  `Cslib.Crypto.Encryption.isPPTOn_kemIdealGame`,
  `Cslib.Crypto.Encryption.isPPTOn_demGameOn`,
  `Cslib.Crypto.Encryption.isPPTOn_demGame`,
  `Cslib.Crypto.Encryption.isPPTOn_demKeyGameOn`,
  `Cslib.Crypto.Encryption.isPPTOn_demKeyGame`,
  `Cslib.Crypto.Encryption.isPPTOn_hybridEncrypt`,
  `Cslib.Crypto.Encryption.computableInPolyTime_hybridDecrypt`: polynomial-time certificates.
* `Cslib.Crypto.Encryption.hybridDecrypt_of_not_canonical`,
  `Cslib.Crypto.Encryption.hybridDecrypt_of_ctSpace_eq_false`: malformed encodings and
  out-of-space KEM components are rejected.
* `Cslib.Crypto.Encryption.hybridDecrypt_encPair`,
  `Cslib.Crypto.Encryption.hybridDecrypt_hybridEncrypt`: exact decryption correctness
  (Exercise 11.9(a)).
* `Cslib.Crypto.Encryption.eval_game_hybridEncrypt`,
  `Cslib.Crypto.Encryption.eval_kemRealGame_eq_cpaExperiment`,
  `Cslib.Crypto.Encryption.eval_kemIdealGame_eq_cpaExperiment`,
  `Cslib.Crypto.Encryption.eval_demKeyGame_eq_oneTimeExperiment`: the word-level hybrid, KEM and
  DEM experiments are the typed experiments of `wordKEM`, `wordCipher` and `toHybridTwoStage`.
* `Cslib.Crypto.Encryption.advantage_hybridGame_le_two_mul`,
  `Cslib.Crypto.Encryption.advantage_hybridGame_le`: the concrete bound for the corrected form of
  Boneh–Shoup Exercise 11.9(b) and its two-distinguisher variant, obtained from the typed bounds
  `Cslib.Crypto.KEM.advantage_hybrid_le_two_mul` and `Cslib.Crypto.KEM.advantage_hybrid_le`
  through these bridges.
* `Cslib.Crypto.Encryption.eval_demGame_restrict`,
  `Cslib.Crypto.Encryption.eval_demKeyGame_restrict`,
  `Cslib.Crypto.Encryption.DEMOneTimeINDCPAOf.demOneTimeINDCPAOn`,
  `Cslib.Crypto.Encryption.DEMOneTimeKeyINDCPAOf.demOneTimeKeyINDCPAOn`: unrestricted one-time
  security implies one-time security under every polynomial-time admissibility predicate.
* `Cslib.Crypto.Encryption.KEMINDCPA.hybrid_indcpa`,
  `Cslib.Crypto.Encryption.KEMINDCPA.hybrid_indcpaOn`: the asymptotic corrected form of
  Boneh–Shoup Exercise 11.9(b) under `KEMINDCPA`, without and with an admissibility predicate.
* `Cslib.Crypto.Encryption.demOneTimeINDCPA_otpEncrypt`,
  `Cslib.Crypto.Encryption.KEMINDCPA.hybrid_otpEncrypt_indcpa`,
  `Cslib.Crypto.Encryption.demOneTimeINDCPA_otpWordEncrypt`,
  `Cslib.Crypto.Encryption.demOneTimeWordINDCPA_otpWordEncrypt`,
  `Cslib.Crypto.Encryption.demOneTimeKeyINDCPA_otpKeyWordEncrypt`,
  `Cslib.Crypto.Encryption.demOneTimeKeyWordINDCPA_otpKeyWordEncrypt`,
  `Cslib.Crypto.Encryption.KEMINDCPA.hybrid_otpWordEncrypt_indcpa`: unconditional one-time pad DEM
  security and the KEM-to-PKE corollaries.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 2.2 (Attack Game 2.1 and Definition 2.2, p. 16) and
  Exercise 11.9 (pp. 460–461).
* [R. Cramer, V. Shoup, *Design and Analysis of Practical Public-Key Encryption Schemes Secure
  against Adaptive Chosen Ciphertext Attack*][CramerShoup2003], Section 7.1.2 (pp. 38–39 of the
  authors' revised manuscript of August 14, 2003).
-/

@[expose] public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Key Encapsulation Mechanisms -/

/-- The shared real KEM experiment: generate keys and encapsulate, then run the challenger
continuation with `(sk, pk, key, ciphertext)`. The secret key is internal challenger data, not an
adversary input. CPA and CCA experiments specialize the same sampling computation. -/
def kemRealGameWith (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (next : ℕ → List Bool → List Bool → List Bool → List Bool → ProbComp Bool)
    (n : ℕ) : ProbComp Bool := do
  let keys ← keyGen n
  let encapsulated ← encaps n keys.1
  next n keys.2 keys.1 encapsulated.1 encapsulated.2

/-- The shared ideal KEM experiment replaces only the key shown to the continuation with an
independent uniform `keyLen n`-bit word. Key generation, encapsulation, and their order are those
of `kemRealGameWith`; the secret key and ciphertext remain unchanged. -/
noncomputable def kemIdealGameWith (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (next : ℕ → List Bool → List Bool → List Bool → List Bool → ProbComp Bool)
    (n : ℕ) : ProbComp Bool :=
  kemRealGameWith keyGen encaps (fun n sk pk _ ct => do
    let kIdeal ← BitString.sampleList (keyLen n)
    next n sk pk kIdeal ct) n

/-- The encoding of a KEM distinguisher's input `(pk, (k, ctKem))`: the public key, the challenge
key and the encapsulation, as nested framed pairs. -/
abbrev encKEMChallenge : List Bool × List Bool × List Bool ↪ List Bool :=
  encPair encBits (encPair encBits encBits)

/-- The real experiment of `KEMINDCPA`, the KEM game of [CramerShoup2003] §7.1.2 without
decryption queries (Exercise 11.9's Experiment `0` of [BonehShoup2023] with `pk` also given):
sample `(pk, sk) ← keyGen n` and `(k, ctKem) ← encaps n pk`, and pass the encoded triple
`(pk, (k, ctKem))` to `distinguisher n`. -/
def kemRealGame (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (distinguisher : Distinguisher) (n : ℕ) : ProbComp Bool :=
  kemRealGameWith keyGen encaps (fun n _ pk k ct =>
    distinguisher n (encKEMChallenge (pk, (k, ct)))) n

/-- The ideal experiment of `KEMINDCPA`, the KEM game of [CramerShoup2003] §7.1.2 without
decryption queries (Exercise 11.9's Experiment `1` of [BonehShoup2023] with `pk` also given):
sample `(pk, sk) ← keyGen n`, `(k, ctKem) ← encaps n pk`, and an independent uniform
`keyLen n`-bit key `kIdeal ← BitString.sampleList (keyLen n)`,
and pass `(pk, (kIdeal, ctKem))` to `distinguisher n`. -/
noncomputable def kemIdealGame (keyLen : ℕ → ℕ) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (distinguisher : Distinguisher) (n : ℕ) : ProbComp Bool :=
  kemIdealGameWith keyLen keyGen encaps (fun n _ pk k ct =>
    distinguisher n (encKEMChallenge (pk, (k, ct)))) n

/-- The real KEM IND-CPA experiment is uniform strict PPT when key generation, encapsulation, and
the distinguisher have native certificates. -/
@[fun_prop]
theorem isPPTOn_kemRealGame {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    {distinguisher : Distinguisher} (hdist : IsPPT encBool distinguisher)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) :
    IsPPTOn input encBool (fun a => kemRealGame keyGen encaps distinguisher (n a)) := by
  ppt [kemRealGame, kemRealGameWith]

/-- The ideal KEM IND-CPA experiment is uniform strict PPT when key generation, encapsulation, and
the distinguisher have native certificates and `keyLen` is computable in polynomial time
in unary. -/
@[fun_prop]
theorem isPPTOn_kemIdealGame {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    {distinguisher : Distinguisher} (hdist : IsPPT encBool distinguisher)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ}
    (hn : ComputableInPolyTime n input encUnary) :
    IsPPTOn input encBool (fun a => kemIdealGame keyLen keyGen encaps distinguisher (n a)) := by
  ppt [kemIdealGame, kemIdealGameWith, kemRealGameWith]

/-- IND-CPA security for a Key Encapsulation Mechanism with the public key given to the
distinguisher: every uniform strict PPT distinguisher has negligible advantage between
`kemRealGame` and `kemIdealGame keyLen`, which pass it `(pk, (k, ctKem))`. This is the security
notion of [CramerShoup2003], Section 7.1.2 (pp. 38–39 of the authors' revised manuscript of
August 14, 2003), restricted to adversaries that make no decryption queries: the adversary
receives the public key (Stage 1) and the pair of a key and its encapsulation (Stage 3), the key
being the encapsulated one or uniform on `keyLen n`-bit words. The advantage is the two-experiment
form `AdvCCA'`, twice the source's `AdvCCA`. Security does not bundle correctness (soundness,
Section 7.1.1) or efficient honest algorithms.

[BonehShoup2023], Exercise 11.9 (§11.8, p. 460), defines a weaker notion: its challenger sends only
`(k_b, c_kem)`, without `pk`. That notion does not suffice for the exercise's part (b). If key
generation outputs a uniform `pk` with `sk = pk` and encapsulation returns `(pk, [])`, both printed
experiments show a uniform key and an empty encapsulation, so the KEM is secure there. Yet its
hybrid with the one-time pad encrypts `m` as `pk ⊕ m`, which anyone holding `pk` decrypts.
`KEMINDCPA` excludes this KEM. It holds for the hashed ElGamal KEM under DDH and a secure KDF
(`DDH.kemINDCPA_hashedElGamalEncapsProb`) and for the encrypted-key KEM of a `WordINDCPA` scheme
(`WordINDCPA.kemINDCPA_encryptKeyEncaps`). -/
def KEMINDCPA (keyLen : ℕ → ℕ) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)) : Prop :=
  Game.Indistinguishable
    (fun D n => ProbComp.eval (kemRealGame keyGen encaps D n))
    (fun D n => ProbComp.eval (kemIdealGame keyLen keyGen encaps D n))
    (IsPPT encBool)

/-! ### One-Time Symmetric Encryption (DEM) -/

/-- The one-time symmetric chosen-plaintext experiment over message space `Msg` with challenge-pair
admissibility predicate `valid` and key-length function `keyLen : ℕ → ℕ` ([BonehShoup2023],
Section 2.2, Attack Game 2.1, p. 16): sample a uniform `keyLen n`-bit key
`k ← BitString.sampleList (keyLen n)` and invoke `adversary.choose n []`; the adversary receives
the empty public key `[]`, and `valid` is evaluated at it. If the chosen pair is valid, encrypt the
selected message under `encryptSym n k` and pass the saved state and challenge ciphertext to
`adversary.guess n`; otherwise return `false`, in both experiments. -/
noncomputable def demKeyGameOn {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList (keyLen n)
  let choice ← adversary.choose n []
  if valid n [] (ChoiceOut.msg₀ choice) (ChoiceOut.msg₁ choice) then
    let ciphertext ← encryptSym n k
      (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice)
    adversary.guess n choice.2 ciphertext
  else
    return false

/-- The unrestricted one-time symmetric experiment at key-length function `keyLen`: `demKeyGameOn`
with every challenge pair admissible. -/
noncomputable abbrev demKeyGame {Msg : Type} (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) : ProbComp Bool :=
  demKeyGameOn (fun _ _ _ _ => true) keyLen encryptSym adversary bit n

/-- The normalized (`n`-bit key) one-time symmetric chosen-plaintext experiment over message space
`Msg` with challenge-pair admissibility predicate `valid` ([BonehShoup2023], Section 2.2, Attack
Game 2.1, p. 16): `demKeyGameOn` specialized to `keyLen n = n`. -/
noncomputable abbrev demGameOn {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) : ProbComp Bool :=
  demKeyGameOn valid (fun m => m) encryptSym adversary bit n

/-- The unrestricted `n`-bit key one-time symmetric experiment: `demGameOn` with every challenge
pair admissible. -/
noncomputable abbrev demGame {Msg : Type}
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) : ProbComp Bool :=
  demGameOn (fun _ _ _ _ => true) encryptSym adversary bit n

/-- At the normalized key length `keyLen n = n`, `demKeyGameOn` is definitionally `demGameOn`. -/
theorem demKeyGameOn_id {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    demKeyGameOn valid (fun m => m) encryptSym adversary bit n =
      demGameOn valid encryptSym adversary bit n :=
  rfl

/-- Whenever `keyLen n = n`, `demKeyGameOn` at security parameter `n` coincides with `demGameOn`. -/
theorem demKeyGameOn_eq_demGameOn_of_eq {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) {n : ℕ} (h : keyLen n = n) :
    demKeyGameOn valid keyLen encryptSym adversary bit n =
      demGameOn valid encryptSym adversary bit n := by
  simp only [demKeyGameOn, demGameOn, h]

/-- Running the unrestricted `demKeyGame` on `adversary.restrict valid` has the same output
distribution as running `demKeyGameOn valid` on `adversary`. -/
theorem eval_demKeyGame_restrict {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (keyLen : ℕ → ℕ) (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval (demKeyGame keyLen encryptSym (adversary.restrict valid) bit n) =
      ProbComp.eval (demKeyGameOn valid keyLen encryptSym adversary bit n) := by
  simp only [demKeyGame, demKeyGameOn, AdversaryOf.restrict, ↓reduceIte, apply_ite ProbComp.eval,
    pmf_norm]
  congr 1 with k : 1
  congr 1 with choice : 1
  cases valid n [] choice.1.1 choice.1.2 <;>
    simp [PMF.bind_const]

/-- Running the unrestricted `demGame` on `adversary.restrict valid` has the same output
distribution as running `demGameOn valid` on `adversary`. -/
theorem eval_demGame_restrict {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval (demGame encryptSym (adversary.restrict valid) bit n) =
      ProbComp.eval (demGameOn valid encryptSym adversary bit n) :=
  eval_demKeyGame_restrict valid (fun m => m) encryptSym adversary bit n

/-- The one-time symmetric experiment `demKeyGameOn valid keyLen` has a strict polynomial clock
when `valid` and `keyLen` are computable in polynomial time and symmetric encryption and both
adversary stages have native certificates. -/
@[fun_prop]
theorem isPPTOn_demKeyGameOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {keyLen : ℕ → ℕ}
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × Msg × Msg => valid p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encChallengePairInput encMsg) encBool)
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun p => encryptSym p.1 p.2.1 p.2.2))
    {adversary : AdversaryOf Msg} (hadversary : AdversaryOf.IsPPT encMsg adversary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBool
      (fun a => demKeyGameOn valid keyLen encryptSym adversary (bit a) (n a)) := by
  ppt [demKeyGameOn]

/-- The unrestricted one-time symmetric experiment `demKeyGame keyLen` has a strict polynomial
clock when `keyLen` is computable in polynomial time and symmetric encryption and both adversary
stages have native certificates. -/
@[fun_prop]
theorem isPPTOn_demKeyGame {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyLen : ℕ → ℕ} (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun p => encryptSym p.1 p.2.1 p.2.2))
    {adversary : AdversaryOf Msg} (hadversary : AdversaryOf.IsPPT encMsg adversary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBool (fun a => demKeyGame keyLen encryptSym adversary (bit a) (n a)) :=
  isPPTOn_demKeyGameOn (ComputableInPolyTime.const true) hkeyLen hencrypt hadversary hn hbit

/-- The normalized (`n`-bit key) one-time symmetric experiment `demGameOn valid` has a strict
polynomial clock when `valid` is computable in polynomial time and symmetric encryption and both
adversary stages have native certificates. -/
@[fun_prop]
theorem isPPTOn_demGameOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg))
    {adversary : AdversaryOf Msg} (hadversary : AdversaryOf.IsPPT encMsg adversary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBool (fun a => demGameOn valid encryptSym adversary (bit a) (n a)) :=
  isPPTOn_demKeyGameOn hvalid ComputableInPolyTime.id' hencrypt hadversary hn hbit

/-- The unrestricted `n`-bit key one-time symmetric experiment has a strict polynomial clock when
symmetric encryption and both adversary stages have native certificates. -/
@[fun_prop]
theorem isPPTOn_demGame {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencrypt : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg))
    {adversary : AdversaryOf Msg} (hadversary : AdversaryOf.IsPPT encMsg adversary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsPPTOn input encBool (fun a => demGame encryptSym adversary (bit a) (n a)) :=
  isPPTOn_demKeyGame ComputableInPolyTime.id' hencrypt hadversary hn hbit

/-- One-time symmetric IND-CPA / semantic security over message encoding `encMsg` with
challenge-pair admissibility predicate `valid` and key-length function `keyLen : ℕ → ℕ`
([BonehShoup2023], Section 2.2, Attack Game 2.1, p. 16, and Definition 2.2): every uniform strict
PPT `Encryption.AdversaryOf Msg` has negligible distinguishing advantage between
`demKeyGameOn valid keyLen encryptSym adversary false` and
`demKeyGameOn valid keyLen encryptSym adversary true`. -/
def DEMOneTimeKeyINDCPAOn {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool) (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (demKeyGameOn valid keyLen encryptSym adversary false n))
    (fun adversary n => ProbComp.eval (demKeyGameOn valid keyLen encryptSym adversary true n))
    (AdversaryOf.IsPPT encMsg)

/-- One-time symmetric IND-CPA at key-length function `keyLen` with every challenge pair
admissible: semantic security, [BonehShoup2023], Attack Game 2.1 and Definition 2.2 (p. 16), with
a uniform `keyLen n`-bit key and every pair of messages admitted as a challenge in place of the
source's rule that the two messages have the same length. The notion is generic in the message type
`Msg`. It is exactly the source's notion when all messages of `Msg` have one length. At `List Bool`
it is strictly stronger, so it is not the source's notion there; `DEMOneTimeKeyWordINDCPA` is. -/
abbrev DEMOneTimeKeyINDCPAOf {Msg : Type} (encMsg : Msg ↪ List Bool) (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)) : Prop :=
  DEMOneTimeKeyINDCPAOn (fun _ _ _ _ => true) encMsg keyLen encryptSym

/-- Unrestricted one-time symmetric IND-CPA at key length `keyLen` implies one-time symmetric
IND-CPA under every polynomial-time admissibility predicate. -/
theorem DEMOneTimeKeyINDCPAOf.demOneTimeKeyINDCPAOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {keyLen : ℕ → ℕ}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (h : DEMOneTimeKeyINDCPAOf encMsg keyLen encryptSym)
    (hvalid : ComputableInPolyTime
      (fun p : ℕ × List Bool × Msg × Msg => valid p.1 p.2.1 p.2.2.1 p.2.2.2)
      (encChallengePairInput encMsg) encBool) :
    DEMOneTimeKeyINDCPAOn valid encMsg keyLen encryptSym := by
  intro adversary hadversary
  simpa only [eval_demKeyGame_restrict] using
    h (adversary.restrict valid) (hadversary.restrict hvalid)

/-- One-time symmetric IND-CPA / semantic security for single-bit encryption at key length
`keyLen`. -/
abbrev DEMOneTimeKeyINDCPA (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → Bool → ProbComp (List Bool)) : Prop :=
  DEMOneTimeKeyINDCPAOf encBool keyLen encryptSym

/-- One-time symmetric IND-CPA / semantic security for bit-word encryption at key length `keyLen`
under Attack Game 2.1's equal-length rule ([BonehShoup2023], Section 2.2, p. 16). -/
abbrev DEMOneTimeKeyWordINDCPA (keyLen : ℕ → ℕ)
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool)) : Prop :=
  DEMOneTimeKeyINDCPAOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits keyLen encryptSym

/-- Normalized (`n`-bit key) one-time symmetric IND-CPA / semantic security over message encoding
`encMsg` with challenge-pair admissibility predicate `valid` ([BonehShoup2023], Section 2.2, Attack
Game 2.1, p. 16, and Definition 2.2): `DEMOneTimeKeyINDCPAOn` specialized to `keyLen n = n`. -/
abbrev DEMOneTimeINDCPAOn {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encMsg : Msg ↪ List Bool) (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)) : Prop :=
  DEMOneTimeKeyINDCPAOn valid encMsg (fun n => n) encryptSym

/-- Normalized (`n`-bit key) one-time symmetric IND-CPA with every challenge pair admissible:
semantic security, [BonehShoup2023], Attack Game 2.1 and Definition 2.2 (p. 16), with a uniform
`n`-bit key and every pair of messages admitted as a challenge in place of the source's rule that
the two messages have the same length. The notion is generic in the message type `Msg`. It is
exactly the source's notion when all messages of `Msg` have one length. At `List Bool` it is
strictly stronger, so it is not the source's notion there; `DEMOneTimeWordINDCPA` is. -/
abbrev DEMOneTimeINDCPAOf {Msg : Type} (encMsg : Msg ↪ List Bool)
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)) : Prop :=
  DEMOneTimeINDCPAOn (fun _ _ _ _ => true) encMsg encryptSym

/-- Unrestricted `n`-bit key one-time symmetric IND-CPA implies one-time symmetric IND-CPA under
every polynomial-time admissibility predicate. -/
theorem DEMOneTimeINDCPAOf.demOneTimeINDCPAOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (h : DEMOneTimeINDCPAOf encMsg encryptSym)
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool) :
    DEMOneTimeINDCPAOn valid encMsg encryptSym :=
  DEMOneTimeKeyINDCPAOf.demOneTimeKeyINDCPAOn h hvalid

/-- Normalized (`n`-bit key) one-time symmetric IND-CPA / semantic security for single-bit
encryption. -/
abbrev DEMOneTimeINDCPA (encryptSym : ℕ → List Bool → Bool → ProbComp (List Bool)) : Prop :=
  DEMOneTimeINDCPAOf encBool encryptSym

/-- Normalized (`n`-bit key) one-time symmetric IND-CPA / semantic security for bit-word encryption
under Attack Game 2.1's equal-length rule ([BonehShoup2023], Section 2.2, p. 16): challenge pairs
with `m₀.length ≠ m₁.length` are inadmissible. -/
abbrev DEMOneTimeWordINDCPA
    (encryptSym : ℕ → List Bool → List Bool → ProbComp (List Bool)) : Prop :=
  DEMOneTimeINDCPAOn (fun _ _ m₀ m₁ => m₀.length == m₁.length) encBits encryptSym

/-- At the normalized key length `keyLen n = n`, `DEMOneTimeKeyINDCPAOn` is definitionally
`DEMOneTimeINDCPAOn`. -/
theorem demOneTimeKeyINDCPAOn_id {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encMsg : Msg ↪ List Bool)
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)) :
    DEMOneTimeKeyINDCPAOn valid encMsg (fun n => n) encryptSym ↔
      DEMOneTimeINDCPAOn valid encMsg encryptSym :=
  Iff.rfl

/-- Whenever `keyLen n = n` for all `n`, `DEMOneTimeINDCPAOn` implies `DEMOneTimeKeyINDCPAOn`. -/
theorem DEMOneTimeINDCPAOn.demOneTimeKeyINDCPAOn {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool} {keyLen : ℕ → ℕ}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (h : DEMOneTimeINDCPAOn valid encMsg encryptSym) (hkeyLen : ∀ n, keyLen n = n) :
    DEMOneTimeKeyINDCPAOn valid encMsg keyLen encryptSym := by
  intro adversary hadversary
  simpa only [fun n => demKeyGameOn_eq_demGameOn_of_eq valid keyLen encryptSym adversary false
    (hkeyLen n),
    fun n => demKeyGameOn_eq_demGameOn_of_eq valid keyLen encryptSym adversary true
    (hkeyLen n)] using h adversary hadversary

/-! ### Hybrid Encryption Construction and Correctness -/

/-- KEM–DEM hybrid encryption ([BonehShoup2023], Exercise 11.9): encapsulate a symmetric key
`(k, ctKem) ← encaps n pk`, encrypt the plaintext message under `k` via
`ctDem ← encryptSym n k msg`, and encode `(ctKem, ctDem)` using `encPair encBits encBits`. -/
def hybridEncrypt {Msg : Type} (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (n : ℕ) (pk : List Bool) (msg : Msg) : ProbComp (List Bool) := do
  let encapsulated ← encaps n pk
  let ctDem ← encryptSym n encapsulated.1 msg
  return encPair encBits encBits (encapsulated.2, ctDem)

/-- Deterministic KEM–DEM hybrid decryption ([BonehShoup2023], Exercises 11.9 and 12.5).
Reject noncanonical ciphertext-pair encodings and KEM components outside `ctSpace`, decapsulate the
KEM component, and decrypt the DEM component. Either component may reject with `none`; accepted
empty keys/messages are preserved. -/
def hybridDecrypt {Msg : Type} (ctSpace : ℕ → List Bool → Bool)
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decryptSym : ℕ → List Bool → List Bool → Option Msg)
    (n : ℕ) (sk ct : List Bool) : Option Msg :=
  if encPair encBits encBits (undelimit ct, dropDelimited ct) == ct &&
      ctSpace n (undelimit ct) then do
    let k ← decaps n sk (undelimit ct)
    decryptSym n k (dropDelimited ct)
  else
    none

/-- Hybrid encryption is uniform strict PPT when encapsulation and symmetric encryption are. -/
@[fun_prop]
theorem isPPTOn_hybridEncrypt {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    IsPPTOn (encKeyedInput encMsg) encBits
      (fun ⟨n, pk, msg⟩ => hybridEncrypt encaps encryptSym n pk msg) := by
  ppt [hybridEncrypt]

/-- Hybrid decryption is computable in polynomial time when the KEM ciphertext-space test,
decapsulation, and symmetric decryption are computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_hybridDecrypt {Msg : Type} {encMsg : Msg ↪ List Bool}
    {ctSpace : ℕ → List Bool → Bool}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {decryptSym : ℕ → List Bool → List Bool → Option Msg}
    (hctSpace : ComputableInPolyTime
      (fun ⟨n, ctKem⟩ => ctSpace n ctKem)
      (encPair encUnary encBits) encBool)
    (hdecaps : ComputableInPolyTime
      (fun ⟨n, sk, ctKem⟩ => decaps n sk ctKem)
      (encKeyedInput encBits) (encOption encBits))
    (hdecryptSym : ComputableInPolyTime
      (fun ⟨n, k, ctDem⟩ => decryptSym n k ctDem)
      (encKeyedInput encBits) (encOption encMsg)) :
    ComputableInPolyTime
      (fun ⟨n, sk, ct⟩ => hybridDecrypt ctSpace decaps decryptSym n sk ct)
      (encKeyedInput encBits) (encOption encMsg) := by
  have hspace : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => ctSpace p.1 (undelimit p.2.2))
      (encKeyedInput encBits) encBool :=
    hctSpace.comp (show ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => (p.1, undelimit p.2.2))
      (encKeyedInput encBits) (encPair encUnary encBits) by polytime)
  have hbind : ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        (decaps p.1 p.2.1 (undelimit p.2.2)).elim none
          (fun k => decryptSym p.1 k (dropDelimited p.2.2)))
      (encKeyedInput encBits) (encOption encMsg) :=
    ComputableInPolyTime.optionElimWithInput (encB := encBits) (by polytime) (.const none)
      (by polytime)
  refine (ComputableInPolyTime.ite
    (c := fun p => encPair encBits encBits (undelimit p.2.2, dropDelimited p.2.2) == p.2.2 &&
      ctSpace p.1 (undelimit p.2.2))
    (by polytime) hbind (.const none)).of_enc_eq fun ⟨n, sk, ct⟩ => ?_
  simp only [hybridDecrypt]
  cases decaps n sk (undelimit ct) <;> rfl

/-- Malformed ciphertext-pair encodings are rejected before either component is used. -/
theorem hybridDecrypt_of_not_canonical {Msg : Type}
    (ctSpace : ℕ → List Bool → Bool)
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decryptSym : ℕ → List Bool → List Bool → Option Msg)
    (n : ℕ) (sk ct : List Bool)
    (hct : encPair encBits encBits (undelimit ct, dropDelimited ct) ≠ ct) :
    hybridDecrypt ctSpace decaps decryptSym n sk ct = none := by
  simp only [hybridDecrypt, beq_false_of_ne hct, Bool.false_and, Bool.false_eq_true, ↓reduceIte]

/-- Ciphertexts whose KEM projection lies outside `ctSpace` are rejected without decapsulating. -/
theorem hybridDecrypt_of_ctSpace_eq_false {Msg : Type}
    (ctSpace : ℕ → List Bool → Bool)
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decryptSym : ℕ → List Bool → List Bool → Option Msg)
    (n : ℕ) (sk ct : List Bool)
    (hct : ctSpace n (undelimit ct) = false) :
    hybridDecrypt ctSpace decaps decryptSym n sk ct = none := by
  simp only [hybridDecrypt, hct, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- Decryption of a canonical pair checks KEM ciphertext-space membership, decapsulates its KEM
component, and propagates any rejection before invoking symmetric decryption on the DEM
component. -/
theorem hybridDecrypt_encPair {Msg : Type}
    (ctSpace : ℕ → List Bool → Bool)
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decryptSym : ℕ → List Bool → List Bool → Option Msg)
    (n : ℕ) (sk ctKem ctDem : List Bool) :
    hybridDecrypt ctSpace decaps decryptSym n sk (encPair encBits encBits (ctKem, ctDem)) =
      if ctSpace n ctKem then do
        let k ← decaps n sk ctKem
        decryptSym n k ctDem
      else
        none := by
  simp [hybridDecrypt, encPair_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append]

/-- **Hybrid decryption correctness**: supported encapsulations lie in `ctSpace` and decapsulate to
`some k`, and supported symmetric ciphertexts decrypt to `some msg`. Then every supported hybrid
ciphertext decrypts to `some msg`, including the empty-key and empty-message cases. -/
theorem hybridDecrypt_hybridEncrypt {Msg : Type}
    {ctSpace : ℕ → List Bool → Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {decryptSym : ℕ → List Bool → List Bool → Option Msg}
    {n : ℕ} {pk sk ct : List Bool} {msg : Msg}
    (hctSpace : ∀ k ctKem, (k, ctKem) ∈ (ProbComp.eval (encaps n pk)).support →
      ctSpace n ctKem = true)
    (hkem : ∀ k ctKem, (k, ctKem) ∈ (ProbComp.eval (encaps n pk)).support →
      decaps n sk ctKem = some k)
    (hdem : ∀ k ctDem, (∃ ctKem, (k, ctKem) ∈ (ProbComp.eval (encaps n pk)).support) →
      ctDem ∈ (ProbComp.eval (encryptSym n k msg)).support →
      decryptSym n k ctDem = some msg)
    (hct : ct ∈ (ProbComp.eval (hybridEncrypt encaps encryptSym n pk msg)).support) :
    hybridDecrypt ctSpace decaps decryptSym n sk ct = some msg := by
  simp only [hybridEncrypt, ProbComp.eval_bind, ProbComp.eval_pure,
    PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hct
  rcases hct with ⟨⟨k, ctKem⟩, hkc, ctDem, hdemSupp, rfl⟩
  rw [hybridDecrypt_encPair, ite_eq_left (hctSpace k ctKem hkc), hkem k ctKem hkc]
  exact hdem k ctDem ⟨ctKem, hkc⟩ hdemSupp

/-! ### Reductions and Asymptotic Security for the Corrected Exercise 11.9(b) -/

/-- Direct per-bit KEM distinguisher $D_{\mathrm{kem}, b}$ constructed from an
`Encryption.AdversaryOf Msg` and DEM encryption `encryptSym` (for the two-distinguisher variant of
the corrected [BonehShoup2023], Exercise 11.9(b)): given an encoded KEM challenge
`(pk, (k, ctKem))`, run `adversary.choose n pk`, encrypt the `bit`-selected message under `k`, and
run `adversary.guess` on `(ctKem, ctDem)`. -/
def hybridToKEMDistinguisher {Msg : Type}
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) : Distinguisher := fun n challenge => do
  let pk := undelimit challenge
  let rest := dropDelimited challenge
  let k := undelimit rest
  let ctKem := dropDelimited rest
  let choice ← adversary.choose n pk
  let ctDem ← encryptSym n k
    (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice)
  adversary.guess n choice.2 (encPair encBits encBits (ctKem, ctDem))

/-- Single hidden-bit KEM distinguisher $\mathcal{B}_{\mathrm{kem}}$ for the corrected
[BonehShoup2023], Exercise 11.9(b): given an encoded KEM challenge `(pk, (k, ctKem))`, run
`adversary.choose n pk`, sample a fair challenge bit `bit ← ProbComp.uniform Bool`, encrypt the
selected message under `k`, run `adversary.guess`, and return `guess ^^ bit`. -/
noncomputable def hybridToKEMHiddenBitDistinguisher {Msg : Type}
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) : Distinguisher := fun n challenge => do
  let pk := undelimit challenge
  let rest := dropDelimited challenge
  let k := undelimit rest
  let ctKem := dropDelimited rest
  let choice ← adversary.choose n pk
  let bit ← ProbComp.uniform Bool
  let ctDem ← encryptSym n k
    (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice)
  let guess ← adversary.guess n choice.2 (encPair encBits encBits (ctKem, ctDem))
  return guess ^^ bit

/-- Two-stage DEM adversary $\mathcal{B}_{\mathrm{s}}$ constructed from `keyGen`, `encaps`, and a
hybrid `Encryption.AdversaryOf Msg` for the corrected [BonehShoup2023], Exercise 11.9(b): stage 1
samples `(pk, sk) ← keyGen n` and `(k, ctKem) ← encaps n pk`, runs `adversary.choose n pk`, and
saves `encPair encBits encBits (ctKem, choice.2)`; stage 2 combines `ctKem` with the DEM challenge
ciphertext `ctDem` and runs `adversary.guess`. -/
def hybridToDEMAdversary {Msg : Type} (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (adversary : AdversaryOf Msg) : AdversaryOf Msg where
  choose n _ := do
    let keys ← keyGen n
    let choice ← adversary.choose n keys.1
    let encapsulated ← encaps n keys.1
    return (choice.1, encPair encBits encBits (encapsulated.2, choice.2))
  guess n state ctDem :=
    adversary.guess n (dropDelimited state) (encPair encBits encBits (undelimit state, ctDem))

/-- `hybridToKEMDistinguisher` is uniform strict PPT whenever symmetric encryption and the hybrid
adversary are. -/
theorem isPPT_hybridToKEMDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {adversary : AdversaryOf Msg}
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg))
    (hadversary : AdversaryOf.IsPPT encMsg adversary) (bit : Bool) :
    IsPPT encBool (hybridToKEMDistinguisher encryptSym adversary bit) := by
  ppt [hybridToKEMDistinguisher]

/-- `hybridToKEMHiddenBitDistinguisher` is uniform strict PPT whenever symmetric encryption and the
hybrid adversary are. -/
theorem isPPT_hybridToKEMHiddenBitDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    {adversary : AdversaryOf Msg}
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg))
    (hadversary : AdversaryOf.IsPPT encMsg adversary) :
    IsPPT encBool (hybridToKEMHiddenBitDistinguisher encryptSym adversary) := by
  ppt [hybridToKEMHiddenBitDistinguisher]

/-- `hybridToDEMAdversary` is an admissible uniform strict PPT `Encryption.AdversaryOf Msg` whenever
key generation, encapsulation, and the hybrid adversary are. -/
theorem isPPT_hybridToDEMAdversary {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {adversary : AdversaryOf Msg}
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    (hadversary : AdversaryOf.IsPPT encMsg adversary) :
    AdversaryOf.IsPPT encMsg (hybridToDEMAdversary keyGen encaps adversary) :=
  ⟨by ppt [hybridToDEMAdversary], by ppt [hybridToDEMAdversary]⟩

/-! ### The word-level hybrid as an instance of the typed hybrid

At each parameter `n`, the word-level algorithms form a typed KEM (`wordKEM`) and cipher
(`wordCipher`). `hybridEncrypt` frames the pair of ciphertexts of their hybrid
`KEM.hybrid`, and a word-level adversary plays the typed experiment of the hybrid through
`AdversaryOf.toHybridTwoStage`, which frames the pair before guessing. The word-level games of the
Exercise 11.9(b) reductions are then the typed experiments of `KEM.hybridDistinguisher`,
`KEM.hybridHiddenBitDistinguisher` and `KEM.hybridCipherAdversary`, so the bounds below are
instances of `KEM.advantage_hybrid_le` and `KEM.advantage_hybrid_le_two_mul`. -/

/-- The word-level KEM at parameter `n` as a typed KEM; encapsulation returns the ciphertext
before the key, as in `KEM`. -/
def wordKEM (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool)) (n : ℕ) :
    KEM (List Bool) (List Bool) (List Bool) (List Bool) where
  keyGen := keyGen n
  encaps pk := Prod.swap <$> encaps n pk
  decaps := decaps n

/-- The word-level symmetric encryption at parameter `n` as a typed cipher. -/
def wordCipher {Msg : Type} (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (decryptSym : ℕ → List Bool → List Bool → Option Msg) (n : ℕ) :
    Cipher (List Bool) Msg (List Bool) where
  encrypt := encryptSym n
  decrypt := decryptSym n

/-- The two-stage adversary that `adversary` plays against the typed hybrid at parameter `n`: the
two-stage form `adversary.toTwoStage n`, guessing on the framed pair of ciphertexts, as
`hybridEncrypt` frames it. -/
def AdversaryOf.toHybridTwoStage {Msg : Type} (adversary : AdversaryOf Msg) (n : ℕ) :
    TwoStage (List Bool) (MessagePair Msg) (List Bool × List Bool) Bool (List Bool) where
  choose := (adversary.toTwoStage n).choose
  guess state ct := adversary.guess n state (encPair encBits encBits ct)

section WordHybrid

variable {Msg : Type} {keyGen : ℕ → ProbComp (List Bool × List Bool)}
  {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
  {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}

/-- At each parameter, the word-level hybrid experiment is the chosen-plaintext experiment of the
typed hybrid of `wordKEM` and `wordCipher`, played by `adversary.toHybridTwoStage n`. -/
theorem eval_game_hybridEncrypt (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decryptSym : ℕ → List Bool → List Bool → Option Msg) (adversary : AdversaryOf Msg)
    (bit : Bool) (n : ℕ) :
    ProbComp.eval (game keyGen (hybridEncrypt encaps encryptSym) adversary bit n) =
      ProbComp.eval (((wordKEM keyGen encaps decaps n).hybrid
        (wordCipher encryptSym decryptSym n)).cpaExperiment (fun _ _ _ => true)
          (adversary.toHybridTwoStage n) bit) := by
  cases bit <;>
    simp only [game, gameOn, PKE.cpaExperiment, KEM.hybrid, wordKEM, wordCipher,
      AdversaryOf.toHybridTwoStage, AdversaryOf.toTwoStage, hybridEncrypt, ↓reduceIte,
      Bool.false_eq_true, eval_lrExperiment, Prod.fst_swap, Prod.snd_swap, MessagePair.select_false,
      MessagePair.select_true, pmf_norm]

/-- The real KEM experiment of a word-level distinguisher is the typed KEM experiment with the
encapsulated key, for any typed distinguisher with the same output distribution on the framed
challenge `(pk, (key, ct))`. -/
theorem eval_kemRealGame_eq_cpaExperiment
    (decaps : ℕ → List Bool → List Bool → Option (List Bool)) (sampleKey : ProbComp (List Bool))
    {distinguisher : Distinguisher}
    {D : KEM.Challenge (List Bool) (List Bool) (List Bool) → ProbComp Bool} {n : ℕ}
    (hD : ∀ pk ct key, ProbComp.eval
      (distinguisher n (encKEMChallenge (pk, (key, ct)))) =
        ProbComp.eval (D ⟨pk, ct, key⟩)) :
    ProbComp.eval (kemRealGame keyGen encaps distinguisher n) =
      ProbComp.eval ((wordKEM keyGen encaps decaps n).cpaExperiment sampleKey D false) := by
  simp only [kemRealGame, kemRealGameWith, KEM.cpaExperiment, wordKEM, Bool.false_eq_true,
    ↓reduceIte, Prod.fst_swap, Prod.snd_swap, hD, pmf_norm]

/-- The ideal KEM experiment of a word-level distinguisher is the typed KEM experiment with a
uniform `keyLen n`-bit key, for any typed distinguisher with the same output distribution on the
framed challenge `(pk, (key, ct))`. -/
theorem eval_kemIdealGame_eq_cpaExperiment (keyLen : ℕ → ℕ)
    (decaps : ℕ → List Bool → List Bool → Option (List Bool)) {distinguisher : Distinguisher}
    {D : KEM.Challenge (List Bool) (List Bool) (List Bool) → ProbComp Bool} {n : ℕ}
    (hD : ∀ pk ct key, ProbComp.eval
      (distinguisher n (encKEMChallenge (pk, (key, ct)))) =
        ProbComp.eval (D ⟨pk, ct, key⟩)) :
    ProbComp.eval (kemIdealGame keyLen keyGen encaps distinguisher n) =
      ProbComp.eval ((wordKEM keyGen encaps decaps n).cpaExperiment
        (BitString.sampleList (keyLen n)) D true) := by
  simp only [kemIdealGame, kemIdealGameWith, kemRealGameWith, KEM.cpaExperiment, wordKEM,
    ↓reduceIte, Prod.fst_swap, hD, pmf_norm]

/-- On a framed challenge, `hybridToKEMDistinguisher` is the typed distinguisher
`KEM.hybridDistinguisher` of `wordCipher` and `adversary.toHybridTwoStage n`. -/
theorem eval_hybridToKEMDistinguisher_encKEMChallenge
    (decryptSym : ℕ → List Bool → List Bool → Option Msg) (adversary : AdversaryOf Msg)
    (bit : Bool) (n : ℕ) (pk ct key : List Bool) :
    ProbComp.eval (hybridToKEMDistinguisher encryptSym adversary bit n
      (encKEMChallenge (pk, (key, ct)))) =
      ProbComp.eval (KEM.hybridDistinguisher (wordCipher encryptSym decryptSym n)
        (fun _ _ => true) (adversary.toHybridTwoStage n) bit ⟨pk, ct, key⟩) := by
  cases bit <;>
    simp only [hybridToKEMDistinguisher, KEM.hybridDistinguisher, wordCipher,
      AdversaryOf.toHybridTwoStage, AdversaryOf.toTwoStage, encPair_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append, ↓reduceIte, Bool.false_eq_true,
      eval_lrExperiment, MessagePair.select_false, MessagePair.select_true, pmf_norm]

/-- On a framed challenge, `hybridToKEMHiddenBitDistinguisher` has the output distribution of the
typed distinguisher `KEM.hybridHiddenBitDistinguisher` of `wordCipher` and
`adversary.toHybridTwoStage n`. -/
theorem eval_hybridToKEMHiddenBitDistinguisher_encKEMChallenge
    (decryptSym : ℕ → List Bool → List Bool → Option Msg) (adversary : AdversaryOf Msg) (n : ℕ)
    (pk ct key : List Bool) :
    ProbComp.eval (hybridToKEMHiddenBitDistinguisher encryptSym adversary n
      (encKEMChallenge (pk, (key, ct)))) =
      ProbComp.eval (KEM.hybridHiddenBitDistinguisher (wordCipher encryptSym decryptSym n)
        (fun _ _ => true) (adversary.toHybridTwoStage n) ⟨pk, ct, key⟩) := by
  simp only [hybridToKEMHiddenBitDistinguisher, KEM.hybridHiddenBitDistinguisher,
    KEM.hybridDistinguisher, wordCipher, AdversaryOf.toHybridTwoStage, AdversaryOf.toTwoStage,
    encPair_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
    ↓reduceIte, eval_lrExperiment, ProbComp.eval_uniform, MessagePair.select, Bool.cond_eq_ite,
    pmf_norm]
  pmf_swap

/-- The one-time experiment of `hybridToDEMAdversary` is the typed one-time experiment of the
cipher adversary `KEM.hybridCipherAdversary` of `wordKEM` and `adversary.toHybridTwoStage n`. -/
theorem eval_demKeyGame_eq_oneTimeExperiment (keyLen : ℕ → ℕ)
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decryptSym : ℕ → List Bool → List Bool → Option Msg) (adversary : AdversaryOf Msg)
    (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (demKeyGame keyLen encryptSym (hybridToDEMAdversary keyGen encaps adversary) bit n) =
      ProbComp.eval ((wordCipher encryptSym decryptSym n).oneTimeExperiment
        (BitString.sampleList (keyLen n)) (fun _ _ => true)
        ((wordKEM keyGen encaps decaps n).hybridCipherAdversary (adversary.toHybridTwoStage n))
        bit) := by
  cases bit <;>
    simp only [demKeyGame, demKeyGameOn, Cipher.oneTimeExperiment, hybridToDEMAdversary,
      KEM.hybridCipherAdversary, wordKEM, wordCipher, AdversaryOf.toHybridTwoStage,
      AdversaryOf.toTwoStage, ChoiceOut.msgs, ChoiceOut.msg₀, ChoiceOut.msg₁, ChoiceOut.state,
      encPair_apply, encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append,
      ↓reduceIte, Bool.false_eq_true, eval_lrExperiment, Prod.fst_swap, MessagePair.select_false,
      MessagePair.select_true, pmf_norm]

end WordHybrid

/-- **Quantitative KEM–DEM reduction via two per-bit KEM distinguishers**, the concrete bound for
the corrected form of [BonehShoup2023], Exercise 11.9(b) (§11.8, pp. 460–461), in a
two-distinguisher variant: the hybrid IND-CPA advantage is bounded by the sum of the KEM
advantages of `hybridToKEMDistinguisher encryptSym adversary false` and
`hybridToKEMDistinguisher encryptSym adversary true`, plus the DEM advantage of
`hybridToDEMAdversary keyGen encaps adversary`. The KEM advantages are those of `kemRealGame` and
`kemIdealGame`, which give the distinguisher `pk`; the exercise's printed KEM game does not, and
under it part (b) is false (see `KEMINDCPA`). This is `KEM.advantage_hybrid_le` for `wordKEM` and
`wordCipher` at parameter `n`. -/
theorem advantage_hybridGame_le {Msg : Type} (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (game keyGen (hybridEncrypt encaps encryptSym) adversary false n))
      (ProbComp.eval (game keyGen (hybridEncrypt encaps encryptSym) adversary true n)) ≤
      Game.advantage
        (ProbComp.eval
          (kemRealGame keyGen encaps (hybridToKEMDistinguisher encryptSym adversary false) n))
        (ProbComp.eval
          (kemIdealGame keyLen keyGen encaps
            (hybridToKEMDistinguisher encryptSym adversary false) n)) +
      Game.advantage
        (ProbComp.eval
          (kemRealGame keyGen encaps (hybridToKEMDistinguisher encryptSym adversary true) n))
        (ProbComp.eval
          (kemIdealGame keyLen keyGen encaps
            (hybridToKEMDistinguisher encryptSym adversary true) n)) +
      Game.advantage
        (ProbComp.eval
          (demKeyGame keyLen encryptSym (hybridToDEMAdversary keyGen encaps adversary) false n))
        (ProbComp.eval
          (demKeyGame keyLen encryptSym
            (hybridToDEMAdversary keyGen encaps adversary) true n)) := by
  let decaps : ℕ → List Bool → List Bool → Option (List Bool) := fun _ _ _ => none
  let decryptSym : ℕ → List Bool → List Bool → Option Msg := fun _ _ _ => none
  simp only [eval_game_hybridEncrypt decaps decryptSym,
    eval_kemRealGame_eq_cpaExperiment decaps (BitString.sampleList (keyLen n))
      (eval_hybridToKEMDistinguisher_encKEMChallenge decryptSym adversary _ n),
    eval_kemIdealGame_eq_cpaExperiment keyLen decaps
      (eval_hybridToKEMDistinguisher_encKEMChallenge decryptSym adversary _ n),
    eval_demKeyGame_eq_oneTimeExperiment keyLen decaps decryptSym]
  exact KEM.advantage_hybrid_le _ _ _ _ _

/-- **Quantitative KEM–DEM reduction via a single hidden-bit KEM distinguisher**, the concrete
bound for the corrected form of [BonehShoup2023], Exercise 11.9(b) (§11.8, pp. 460–461): the
hybrid IND-CPA advantage is at most twice the KEM advantage of
`hybridToKEMHiddenBitDistinguisher encryptSym adversary`, plus the DEM advantage of
`hybridToDEMAdversary keyGen encaps adversary`, the exercise's
`SSadv[A, E] ≤ 2 · SSadv[B_kem, E_kem] + SSadv[B_s, E_s]`. The KEM advantage is that of
`kemRealGame` and `kemIdealGame`, which give the distinguisher `pk`; the exercise's printed KEM game
does not, and under it part (b) is false (see `KEMINDCPA`). This is
`KEM.advantage_hybrid_le_two_mul` for `wordKEM` and `wordCipher` at parameter `n`. -/
theorem advantage_hybridGame_le_two_mul {Msg : Type} (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (n : ℕ) :
    Game.advantage
      (ProbComp.eval (game keyGen (hybridEncrypt encaps encryptSym) adversary false n))
      (ProbComp.eval (game keyGen (hybridEncrypt encaps encryptSym) adversary true n)) ≤
      2 * Game.advantage
        (ProbComp.eval
          (kemRealGame keyGen encaps (hybridToKEMHiddenBitDistinguisher encryptSym adversary) n))
        (ProbComp.eval
          (kemIdealGame keyLen keyGen encaps
        (hybridToKEMHiddenBitDistinguisher encryptSym adversary) n)) +
      Game.advantage
        (ProbComp.eval
          (demKeyGame keyLen encryptSym (hybridToDEMAdversary keyGen encaps adversary) false n))
        (ProbComp.eval
          (demKeyGame keyLen encryptSym
            (hybridToDEMAdversary keyGen encaps adversary) true n)) := by
  let decaps : ℕ → List Bool → List Bool → Option (List Bool) := fun _ _ _ => none
  let decryptSym : ℕ → List Bool → List Bool → Option Msg := fun _ _ _ => none
  simp only [eval_game_hybridEncrypt decaps decryptSym,
    eval_kemRealGame_eq_cpaExperiment decaps (BitString.sampleList (keyLen n))
      (eval_hybridToKEMHiddenBitDistinguisher_encKEMChallenge decryptSym adversary n),
    eval_kemIdealGame_eq_cpaExperiment keyLen decaps
      (eval_hybridToKEMHiddenBitDistinguisher_encKEMChallenge decryptSym adversary n),
    eval_demKeyGame_eq_oneTimeExperiment keyLen decaps decryptSym]
  exact KEM.advantage_hybrid_le_two_mul _ _ _ _ _

/-- IND-CPA security of KEM–DEM hybrid encryption from `KEMINDCPA`, a corrected form of
[BonehShoup2023], Exercise 11.9(b) (§11.8, pp. 460–461): if `(keyGen, encaps)` satisfies
`KEMINDCPA` and `encryptSym` is a one-time IND-CPA secure DEM over `encMsg` at the same `keyLen`
(with uniform strict PPT honest algorithms), then `hybridEncrypt encaps encryptSym` is IND-CPA
secure over `encMsg`, with every challenge pair admissible.

The exercise's KEM game does not give the distinguisher `pk`, and under that premise the printed
statement is false; the docstring of `KEMINDCPA` gives the counterexample. `KEMINDCPA` gives the
distinguisher `pk`: it is the KEM security of [CramerShoup2003], Section 7.1.2, without decryption
queries, a stronger assumption than the printed one, and the one the statement needs. -/
theorem KEMINDCPA.hybrid_indcpa {keyLen : ℕ → ℕ} {Msg : Type} {encMsg : Msg ↪ List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hkem : KEMINDCPA keyLen keyGen encaps)
    (hdem : DEMOneTimeKeyINDCPAOf encMsg keyLen encryptSym)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    INDCPAOf encMsg keyGen (hybridEncrypt encaps encryptSym) := by
  intro adversary hadversary
  have hkemFalse := hkem (hybridToKEMDistinguisher encryptSym adversary false)
    (isPPT_hybridToKEMDistinguisher hencryptSym hadversary false)
  have hkemTrue := hkem (hybridToKEMDistinguisher encryptSym adversary true)
    (isPPT_hybridToKEMDistinguisher hencryptSym hadversary true)
  have hdemAdv := hdem (hybridToDEMAdversary keyGen encaps adversary)
    (isPPT_hybridToDEMAdversary hkeyGen hencaps hadversary)
  exact negligible_of_le ((hkemFalse.add hkemTrue).add hdemAdv)
    (advantage_hybridGame_le keyLen keyGen encaps encryptSym adversary)

/-- When `valid` ignores the public key, running the unrestricted `demKeyGame keyLen` on the DEM
adversary built from `adversary.restrict valid` has the same output distribution as running
`demKeyGameOn valid keyLen` on it: an invalid pair already makes the restricted
adversary's guess `false`. -/
theorem eval_demKeyGame_hybridToDEMAdversary_restrict {Msg : Type} (keyLen : ℕ → ℕ)
    (valid : ℕ → List Bool → Msg → Msg → Bool)
    (hpk : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = valid n [] m₀ m₁)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool))
    (adversary : AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    ProbComp.eval
      (demKeyGame keyLen encryptSym
        (hybridToDEMAdversary keyGen encaps (adversary.restrict valid)) bit n) =
      ProbComp.eval (demKeyGameOn valid keyLen encryptSym
        (hybridToDEMAdversary keyGen encaps (adversary.restrict valid)) bit n) := by
  simp only [demKeyGame, demKeyGameOn, hybridToDEMAdversary, AdversaryOf.restrict, ChoiceOut.msgs,
    ChoiceOut.msg₀, ChoiceOut.msg₁, ↓reduceIte, apply_ite ProbComp.eval, encPair_apply,
    encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, pmf_norm]
  congr 1 with k : 1
  congr 1 with keys : 1
  congr 1 with choice : 1
  rw [hpk n keys.1]
  cases valid n [] choice.1.1 choice.1.2 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons, PMF.bind_const]

/-- IND-CPA security of KEM–DEM hybrid encryption under an admissibility predicate, from
`KEMINDCPA`, a corrected form of [BonehShoup2023], Exercise 11.9(b) (§11.8, pp. 460–461):
for a polynomial-time predicate `valid` that ignores the public key, such as the equal-length
rule, if `(keyGen, encaps)` satisfies `KEMINDCPA` and `encryptSym` satisfies
`DEMOneTimeKeyINDCPAOn valid encMsg keyLen`, then `hybridEncrypt encaps encryptSym` satisfies
`INDCPAOn valid encMsg`.

The exercise's KEM game does not give the distinguisher `pk`, and under that premise the printed
statement is false; the docstring of `KEMINDCPA` gives the counterexample. `KEMINDCPA` gives the
distinguisher `pk`: it is the KEM security of [CramerShoup2003], Section 7.1.2, without decryption
queries, a stronger assumption than the printed one, and the one the statement needs. -/
theorem KEMINDCPA.hybrid_indcpaOn {keyLen : ℕ → ℕ} {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {encryptSym : ℕ → List Bool → Msg → ProbComp (List Bool)}
    (hkem : KEMINDCPA keyLen keyGen encaps)
    (hdem : DEMOneTimeKeyINDCPAOn valid encMsg keyLen encryptSym)
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (encChallengePairInput encMsg) encBool)
    (hpk : ∀ n pk m₀ m₁, valid n pk m₀ m₁ = valid n [] m₀ m₁)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    (hencryptSym : IsPPTOn (encKeyedInput encMsg) encBits (fun ⟨n, k, msg⟩ => encryptSym n k msg)) :
    INDCPAOn valid encMsg keyGen (hybridEncrypt encaps encryptSym) := by
  intro adversary hadversary
  have hA' := hadversary.restrict hvalid
  have hkemFalse := hkem (hybridToKEMDistinguisher encryptSym (adversary.restrict valid) false)
    (isPPT_hybridToKEMDistinguisher hencryptSym hA' false)
  have hkemTrue := hkem (hybridToKEMDistinguisher encryptSym (adversary.restrict valid) true)
    (isPPT_hybridToKEMDistinguisher hencryptSym hA' true)
  have hdemAdv := hdem (hybridToDEMAdversary keyGen encaps (adversary.restrict valid))
    (isPPT_hybridToDEMAdversary hkeyGen hencaps hA')
  refine negligible_of_le ((hkemFalse.add hkemTrue).add hdemAdv) fun n => ?_
  simpa only [eval_game_restrict, eval_demKeyGame_hybridToDEMAdversary_restrict keyLen valid hpk,
    Pi.add_apply] using
    advantage_hybridGame_le keyLen keyGen encaps encryptSym (adversary.restrict valid) n

/-! ### Non-vacuous One-Time Pad DEMs -/

/-- One-time pad single-bit symmetric encryption: XOR the first key bit `k.headD false` with the
plaintext bit `bit`. -/
def otpEncrypt (_ : ℕ) (k : List Bool) (bit : Bool) : ProbComp (List Bool) :=
  pure [k.headD false ^^ bit]

/-- One-time pad single-bit symmetric decryption: XOR the first key bit `k.headD false` with the
first ciphertext bit `ct.headD false`. -/
def otpDecrypt (_ : ℕ) (k ct : List Bool) : Bool :=
  k.headD false ^^ ct.headD false

/-- One-time pad decryption inverts one-time pad encryption on every supported ciphertext. -/
theorem otpDecrypt_otpEncrypt (n : ℕ) (k : List Bool) (bit : Bool) :
    otpDecrypt n k [k.headD false ^^ bit] = bit :=
  Bool.bne_self_left (k.headD false) bit

/-- One-time pad encryption is uniform strict PPT. -/
@[fun_prop]
theorem isPPTOn_otpEncrypt :
    IsPPTOn (encKeyedInput encBool) encBits (fun ⟨n, k, bit⟩ => otpEncrypt n k bit) := by
  change IsPPTOn _ _ (fun p : ℕ × List Bool × Bool => otpEncrypt p.1 p.2.1 p.2.2)
  ppt [otpEncrypt]

/-- One-time pad decryption is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_otpDecrypt :
    ComputableInPolyTime
      (fun ⟨n, k, ct⟩ => otpDecrypt n k ct)
      (encKeyedInput encBits) encBool := by
  change ComputableInPolyTime
    (fun p : ℕ × List Bool × List Bool => otpDecrypt p.1 p.2.1 p.2.2) _ _
  polytime [otpDecrypt]

/-- For `1 ≤ n`, a uniform `n`-bit key masks the challenge bit perfectly in `demGame otpEncrypt`,
so the `false` and `true` experiment distributions are identical. -/
theorem eval_demGame_otpEncrypt_false_eq_true {n : ℕ} (hn : 1 ≤ n) (adversary : Adversary) :
    ProbComp.eval (demGame otpEncrypt adversary false n) =
      ProbComp.eval (demGame otpEncrypt adversary true n) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [demGame, demGameOn, demKeyGameOn, otpEncrypt, ChoiceOut.msgs, ChoiceOut.msg₀,
    ChoiceOut.msg₁, BitString.eval_sampleList, BitString.uniformList_succ, List.headD_cons,
    Bool.false_eq_true, ↓reduceIte, pmf_norm]
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  congr 1 with tail : 1
  rw [PMF.bind_comm]
  conv_rhs => rw [PMF.bind_comm]
  congr 1 with choice : 1
  ext out
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply, Fintype.card_bool, tsum_bool]
  cases choice.1.1 <;> cases choice.1.2 <;>
    simp only [Bool.bne_true, Bool.bne_false, Bool.not_true, Bool.not_false, add_comm]

/-- For `1 ≤ n`, every adversary has exact advantage `0` in `demGame otpEncrypt`. -/
theorem advantage_demGame_otpEncrypt_eq_zero {n : ℕ} (hn : 1 ≤ n) (adversary : Adversary) :
    Game.advantage (ProbComp.eval (demGame otpEncrypt adversary false n))
      (ProbComp.eval (demGame otpEncrypt adversary true n)) = 0 := by
  rw [eval_demGame_otpEncrypt_false_eq_true hn adversary, Game.advantage_self]

/-- **The one-time pad is unconditionally one-time IND-CPA secure**
(`DEMOneTimeINDCPA otpEncrypt`). -/
theorem demOneTimeINDCPA_otpEncrypt : DEMOneTimeINDCPA otpEncrypt := by
  intro adversary _ c
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simp only [advantage_demGame_otpEncrypt_eq_zero hn adversary, mul_zero]

/-- Combining any KEM that satisfies `KEMINDCPA` with the one-time pad DEM yields an
IND-CPA secure public-key bit-encryption scheme, a corollary of `KEMINDCPA.hybrid_indcpa`. -/
theorem KEMINDCPA.hybrid_otpEncrypt_indcpa
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkem : KEMINDCPA (fun n => n) keyGen encaps)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2)) :
    INDCPA keyGen (hybridEncrypt encaps otpEncrypt) :=
  hkem.hybrid_indcpa demOneTimeINDCPA_otpEncrypt hkeyGen hencaps isPPTOn_otpEncrypt

/-- One-time pad `keyLen n`-bit word symmetric encryption: XOR the `keyLen n`-bit key `k` with the
plaintext word `m` at width `keyLen n` using `BitString.listXor (keyLen n) [k, m]`. -/
def otpKeyWordEncrypt (keyLen : ℕ → ℕ) (n : ℕ) (k m : List Bool) : ProbComp (List Bool) :=
  pure (BitString.listXor (keyLen n) [k, m])

/-- One-time pad `keyLen n`-bit word symmetric decryption: XOR the `keyLen n`-bit key `k` with the
ciphertext word `ct` at width `keyLen n` using `BitString.listXor (keyLen n) [k, ct]`. -/
def otpKeyWordDecrypt (keyLen : ℕ → ℕ) (n : ℕ) (k ct : List Bool) : List Bool :=
  BitString.listXor (keyLen n) [k, ct]

/-- One-time pad word decryption at key length `keyLen` inverts encryption on every
`keyLen n`-bit plaintext word `m`. -/
theorem otpKeyWordDecrypt_otpKeyWordEncrypt (keyLen : ℕ → ℕ) (n : ℕ) (k : List Bool)
    {m : List Bool} (hm : m.length = keyLen n) :
    otpKeyWordDecrypt keyLen n k (BitString.listXor (keyLen n) [k, m]) = m :=
  BitString.listXor_pair_self_left_of_length k hm

/-- `otpKeyWordEncrypt keyLen` is uniform strict PPT whenever `keyLen` is computable in polynomial
time in unary. -/
@[fun_prop]
theorem isPPTOn_otpKeyWordEncrypt {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    IsPPTOn (encKeyedInput encBits) encBits
      (fun p => otpKeyWordEncrypt keyLen p.1 p.2.1 p.2.2) := by
  ppt [otpKeyWordEncrypt]

/-- `otpKeyWordDecrypt keyLen` is computable in polynomial time whenever `keyLen` is computable in
polynomial time in unary. -/
@[fun_prop]
theorem computableInPolyTime_otpKeyWordDecrypt {keyLen : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool =>
        otpKeyWordDecrypt keyLen p.1 p.2.1 p.2.2)
      (encKeyedInput encBits) encBits := by
  polytime [otpKeyWordDecrypt]

/-- A uniform `keyLen n`-bit key masks any challenge word perfectly in
`demKeyGame keyLen (otpKeyWordEncrypt keyLen)`, so the `false` and `true` experiment distributions
are identical for every `keyLen` and `n`. -/
theorem eval_demKeyGame_otpKeyWordEncrypt_false_eq_true (keyLen : ℕ → ℕ) (n : ℕ)
    (adversary : WordAdversary) :
    ProbComp.eval (demKeyGame keyLen (otpKeyWordEncrypt keyLen) adversary false n) =
      ProbComp.eval (demKeyGame keyLen (otpKeyWordEncrypt keyLen) adversary true n) := by
  have hpad (msg state : List Bool) :
      (do
        let k ← BitString.uniformList (keyLen n)
        ProbComp.eval
          (adversary.guess n state (BitString.listXor (keyLen n) [k, msg]))) =
      (do
        let ct ← BitString.uniformList (keyLen n)
        ProbComp.eval (adversary.guess n state ct)) := by
    have h := congrArg
      (fun law : PMF (List Bool) => law.bind (ProbComp.eval ∘ adversary.guess n state))
      (BitString.uniformList_map_listXor (keyLen n) msg)
    simpa only [PMF.bind_map, Function.comp_def, PMF.monad_bind_eq_bind] using h
  simp only [demKeyGame, demKeyGameOn, ↓reduceIte, otpKeyWordEncrypt, ProbComp.eval_bind,
    ProbComp.eval_pure, BitString.eval_sampleList, PMF.pure_bind, Bool.false_eq_true]
  pmf_hoist (adversary.choose n []).eval
  congr 1 with choice : 1
  exact (hpad choice.1.1 choice.2).trans (hpad choice.1.2 choice.2).symm

/-- Every word adversary has exact advantage `0` in
`demKeyGame keyLen (otpKeyWordEncrypt keyLen)`. -/
theorem advantage_demKeyGame_otpKeyWordEncrypt_eq_zero (keyLen : ℕ → ℕ) (n : ℕ)
    (adversary : WordAdversary) :
    Game.advantage
      (ProbComp.eval (demKeyGame keyLen (otpKeyWordEncrypt keyLen) adversary false n))
      (ProbComp.eval (demKeyGame keyLen (otpKeyWordEncrypt keyLen) adversary true n)) = 0 := by
  rw [eval_demKeyGame_otpKeyWordEncrypt_false_eq_true keyLen n adversary, Game.advantage_self]

/-- **The `keyLen n`-bit word one-time pad is unconditionally one-time IND-CPA secure**
(`DEMOneTimeKeyINDCPAOf encBits keyLen (otpKeyWordEncrypt keyLen)`). -/
theorem demOneTimeKeyINDCPA_otpKeyWordEncrypt (keyLen : ℕ → ℕ) :
    DEMOneTimeKeyINDCPAOf encBits keyLen (otpKeyWordEncrypt keyLen) := by
  intro adversary _ c
  refine tendsto_const_nhds.congr' ?_
  filter_upwards with n
  simp only [advantage_demKeyGame_otpKeyWordEncrypt_eq_zero keyLen n adversary, mul_zero]

/-- **The `keyLen n`-bit word one-time pad satisfies equal-length word DEM security**
(`DEMOneTimeKeyWordINDCPA keyLen (otpKeyWordEncrypt keyLen)`). -/
theorem demOneTimeKeyWordINDCPA_otpKeyWordEncrypt (keyLen : ℕ → ℕ) :
    DEMOneTimeKeyWordINDCPA keyLen (otpKeyWordEncrypt keyLen) :=
  let hm := (ComputableInPolyTime.snd encUnary (encPair encBits (encPair encBits encBits))).snd'
  (demOneTimeKeyINDCPA_otpKeyWordEncrypt keyLen).demOneTimeKeyINDCPAOn
    (hm.fst'.length_bits_comp.beq hm.snd'.length_bits_comp)

/-- One-time pad `n`-bit word symmetric encryption: `otpKeyWordEncrypt` specialized to
`keyLen n = n`. -/
abbrev otpWordEncrypt (n : ℕ) (k m : List Bool) : ProbComp (List Bool) :=
  otpKeyWordEncrypt (fun m => m) n k m

/-- One-time pad `n`-bit word symmetric decryption: `otpKeyWordDecrypt` specialized to
`keyLen n = n`. -/
abbrev otpWordDecrypt (n : ℕ) (k ct : List Bool) : List Bool :=
  otpKeyWordDecrypt (fun m => m) n k ct

/-- One-time pad word decryption inverts one-time pad word encryption on every `n`-bit plaintext
word `m`. -/
theorem otpWordDecrypt_otpWordEncrypt {n : ℕ} (k : List Bool) {m : List Bool}
    (hm : m.length = n) :
    otpWordDecrypt n k (BitString.listXor n [k, m]) = m :=
  otpKeyWordDecrypt_otpKeyWordEncrypt (fun m => m) n k hm

/-- One-time pad word encryption is uniform strict PPT. -/
@[fun_prop]
theorem isPPTOn_otpWordEncrypt :
    IsPPTOn (encKeyedInput encBits) encBits (fun ⟨n, k, m⟩ => otpWordEncrypt n k m) :=
  isPPTOn_otpKeyWordEncrypt ComputableInPolyTime.id'

/-- One-time pad word decryption is computable in polynomial time. -/
@[fun_prop]
theorem computableInPolyTime_otpWordDecrypt :
    ComputableInPolyTime
      (fun ⟨n, k, ct⟩ => otpWordDecrypt n k ct)
      (encKeyedInput encBits) encBits :=
  computableInPolyTime_otpKeyWordDecrypt ComputableInPolyTime.id'

/-- A uniform `n`-bit key masks any challenge word perfectly in `demGame otpWordEncrypt`, so the
`false` and `true` experiment distributions are identical for every `n`. -/
theorem eval_demGame_otpWordEncrypt_false_eq_true (n : ℕ) (adversary : WordAdversary) :
    ProbComp.eval (demGame otpWordEncrypt adversary false n) =
      ProbComp.eval (demGame otpWordEncrypt adversary true n) :=
  eval_demKeyGame_otpKeyWordEncrypt_false_eq_true (fun m => m) n adversary

/-- Every word adversary has exact advantage `0` in `demGame otpWordEncrypt`. -/
theorem advantage_demGame_otpWordEncrypt_eq_zero (n : ℕ) (adversary : WordAdversary) :
    Game.advantage (ProbComp.eval (demGame otpWordEncrypt adversary false n))
      (ProbComp.eval (demGame otpWordEncrypt adversary true n)) = 0 :=
  advantage_demKeyGame_otpKeyWordEncrypt_eq_zero (fun m => m) n adversary

/-- **The `n`-bit word one-time pad is unconditionally one-time IND-CPA secure**
(`DEMOneTimeINDCPAOf encBits otpWordEncrypt`). -/
theorem demOneTimeINDCPA_otpWordEncrypt : DEMOneTimeINDCPAOf encBits otpWordEncrypt :=
  demOneTimeKeyINDCPA_otpKeyWordEncrypt (fun m => m)

/-- **The `n`-bit word one-time pad satisfies equal-length word DEM security**
(`DEMOneTimeWordINDCPA otpWordEncrypt`). -/
theorem demOneTimeWordINDCPA_otpWordEncrypt : DEMOneTimeWordINDCPA otpWordEncrypt :=
  demOneTimeKeyWordINDCPA_otpKeyWordEncrypt (fun m => m)

/-- Combining any KEM that satisfies `KEMINDCPA` with the `n`-bit word one-time pad DEM
yields a public-key word-encryption scheme satisfying `WordINDCPA`, through the equal-length
instance of `KEMINDCPA.hybrid_indcpaOn`. -/
theorem KEMINDCPA.hybrid_otpWordEncrypt_indcpa
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkem : KEMINDCPA (fun n => n) keyGen encaps)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2)) :
    WordINDCPA keyGen (hybridEncrypt encaps otpWordEncrypt) :=
  let hm := (ComputableInPolyTime.snd encUnary (encPair encBits (encPair encBits encBits))).snd'
  hkem.hybrid_indcpaOn demOneTimeWordINDCPA_otpWordEncrypt
    (hm.fst'.length_bits_comp.beq hm.snd'.length_bits_comp) (fun _ _ _ _ => rfl) hkeyGen hencaps
    isPPTOn_otpWordEncrypt

end Cslib.Crypto.Encryption
