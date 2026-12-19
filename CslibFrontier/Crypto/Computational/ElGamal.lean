/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiffieHellman
public import CslibFrontier.Crypto.Computational.ElGamal.Algebra
public import CslibFrontier.Crypto.Computational.Encryption.Basic
import CslibFrontier.Computability.Probabilistic.PPT.Extension
import CslibFrontier.Foundations.Data.ZMod.NatCast
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT

/-!
# ElGamal encryption, bit encoding, and key-derivation security under DDH

Over a `PrimeOrderGroupFamily`, multiplicative ElGamal encryption ([BonehShoup2023],
Exercise 11.5, p. 459) uses a group description `d`, a secret exponent `α : ZMod (F.order d)`,
and the public key `u = α • g`.
To encrypt a group element `m : F.Carrier d` with randomness `β : ZMod (F.order d)`, the sender
forms the ciphertext `(v, e) = (β • g, β • u + m) = (β • g, (α * β) • g + m)`. Decryption recovers
`e - α • v = m`, and the word-level operations `encodeElGamalPublicKey`, `encodeElGamalEncrypt`,
and `decodeElGamal` compute public-key generation, encryption, and decryption in polynomial time
from natural-number exponents and encoded group elements using `F.generator`, `F.order`, `F.smul`,
and `F.add`.

This module provides the shared algebraic/word operations and ideal-sampling infrastructure used by
the strict-PPT schemes and registered theorems in
`CslibFrontier/Crypto/Computational/ElGamal/ProbComp.lean`,
`CslibFrontier/Crypto/Computational/ElGamal/Decodable.lean`,
`CslibFrontier/Crypto/Computational/ElGamal/Homomorphism.lean`, and
`CslibFrontier/Crypto/Computational/ElGamal/KDF.lean`:
1. **Shared typed-message ElGamal reduction** (`elGamalMsgCPAGameOn`, `elGamalGroupCPAGameOn`,
   `elGamalMsgToDDHDistinguisher`, `advantage_elGamalMsgCPAGameOn_le_ideal`,
   `isPPT_elGamalMsgToDDHDistinguisher`, `DDH.negligible_elGamalMsgCPAGameOn_ideal`): an
   ideal-sampling IND-CPA step drawing exponents uniformly at the `PMF` level, parameterized by a
   polynomial-time admissibility predicate `valid : ℕ → List Bool → Msg → Msg → Bool` that admits
   only messages whose encodings are group elements (`AdmitsGroupElementsOn` /
   `AdmitsGroupElements`). `ProbComp.lean` bridges this step to the strict-PPT `Encryption.INDCPAOn`
   and `Encryption.INDCPA` theorems (`DDH.indcpaOn_elGamalEncryptProb`,
   `DDH.indcpa_elGamalBitEncryptProb`), and `bitElement` / `encodeBit` embed message bits as `0`
   and `g`.
2. **Key-derivation security** (`KDFDistinguisher`, `kdfRealGame`, `kdfIdealGame`, `SecureKDF`,
   `kdfToDDHDistinguisher`, [BonehShoup2023], Section 11.5.2, Attack Game 11.3 and Definition 11.5,
   pp. 448–449): indistinguishability of `H (d, encode (γ • g))` from a uniform `msgLen n`-bit key,
   together with the DDH-to-KDF reduction used by the strict-PPT Hashed ElGamal KEM and hybrid
   encryption theorems in `ProbComp.lean` (`DDH.kemINDCPA_hashedElGamalEncapsProb`,
   `DDH.wordINDCPA_hybrid_hashedElGamal`).

The reductions are typed distinguishers (`DDHDistinguisher`, `KDFDistinguisher`): they receive
group elements and encode them only where they build the public key and ciphertext words of the
adversary, whose games keep their word encodings.

## Limitations

In this module, `elGamalMsgCPAGameOn` draws key and challenge exponents exactly uniformly at the
`PMF` level (`PMF.uniformOfFintype (ZMod (F.order d))`), because an odd prime order `F.order d`
cannot be sampled with exact uniformity by a bounded-time fair-coin `ProbComp` machine;
deterministic public-key computation (`encodeElGamalPublicKey`), encryption given randomness
(`encodeElGamalEncrypt`), and decryption (`decodeElGamal`) are certified polynomial time on words.
Strict-PPT (`IsPPTOn`) key generation, KEM encapsulation/decapsulation, and encryption via
`ProbComp.sampleModNat` (connecting to `Encryption.KEMINDCPA`, `Encryption.INDCPAOn`,
`Encryption.WordINDCPA`, and `Encryption.INDCPA`) are provided in
`CslibFrontier/Crypto/Computational/ElGamal/ProbComp.lean`; non-degenerate `SecureKDF` instantiation
(`msgLen n > 0`) via `BitString.LinearHash` and the leftover hash lemma is provided in
`CslibFrontier/Crypto/Computational/ElGamal/KDF.lean`.

## Main definitions

* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalEncrypt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalDecrypt`: algebraic ElGamal encryption and decryption.
* `Cslib.Crypto.PrimeOrderGroupFamily.encodeElGamalPublicKey`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encodeElGamalEncrypt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.decodeElGamal`: polynomial-time public-key generation,
  encryption, and decryption on encoded group elements.
* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalMsgCPAGameOn`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalGroupCPAGameOn`,
  `Cslib.Crypto.PrimeOrderGroupFamily.elGamalMsgToDDHDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.AdmitsGroupElementsOn`,
  `Cslib.Crypto.PrimeOrderGroupFamily.AdmitsGroupElements`: shared typed-message ElGamal IND-CPA
  experiment with an admissibility predicate, group-element specialization, DDH reduction, and the
  condition that the predicate admits only group elements ([BonehShoup2023], Exercise 11.5(a),
  p. 459).
* `Cslib.Crypto.PrimeOrderGroupFamily.bitElement`, `Cslib.Crypto.PrimeOrderGroupFamily.encodeBit`:
  embedding and polynomial-time encoding of message bits as group elements.
* `Cslib.Crypto.PrimeOrderGroupFamily.KDFDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.kdfRealGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.kdfIdealGame`,
  `Cslib.Crypto.PrimeOrderGroupFamily.KDFInput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encKDFInput`,
  `Cslib.Crypto.PrimeOrderGroupFamily.KDFDistinguisher.IsPPT`,
  `Cslib.Crypto.PrimeOrderGroupFamily.KDFDistinguisher.IsPPT.comp`,
  `Cslib.Crypto.PrimeOrderGroupFamily.SecureKDF`: typed key-derivation distinguishers, the
  key-derivation experiments, their input record and its encoding, their uniform strict PPT
  predicate and its composition rule, and secure key derivation ([BonehShoup2023], Section 11.5.2,
  Attack Game 11.3 and Definition 11.5, pp. 448–449).
* `Cslib.Crypto.PrimeOrderGroupFamily.kdfToDDHDistinguisher`: a key-derivation distinguisher run
  on the key `H (d, encode w)` derived from a DDH candidate `w`; its random DDH game is the real
  key-derivation game.

## Main results

* `Cslib.Crypto.PrimeOrderGroupFamily.secureKDF_iff_encoded`: `SecureKDF` is the word-level
  key-derivation assumption.
* `Cslib.Crypto.PrimeOrderGroupFamily.elGamalDecrypt_elGamalEncrypt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encodeElGamalPublicKey_eq_encode`,
  `Cslib.Crypto.PrimeOrderGroupFamily.encodeElGamalEncrypt_encode`,
  `Cslib.Crypto.PrimeOrderGroupFamily.decodeElGamal_encode`,
  `Cslib.Crypto.PrimeOrderGroupFamily.decodeElGamal_elGamalEncrypt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.decodeElGamal_encodeElGamalEncrypt`: ElGamal correctness.
* `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_encodeElGamalPublicKey`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_encodeElGamalEncrypt`,
  `Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_decodeElGamal`: polynomial-time
  certificates for honest ElGamal operations.
* `Cslib.Crypto.PrimeOrderGroupFamily.ddhRandomGame_kdfToDDHDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_kdfToDDHDistinguisher`: the random DDH game of the
  key-derivation reduction is the real key-derivation game, and the reduction is PPT.

## Ideal-sampling steps

These results concern `elGamalMsgCPAGameOn`, which draws exponents exactly uniformly at the `PMF`
level. They are steps toward the native theorems of
`CslibFrontier/Crypto/Computational/ElGamal/ProbComp.lean` (`DDH.indcpaOn_elGamalEncryptProb`,
`DDH.indcpa_elGamalBitEncryptProb`) and
`CslibFrontier/Crypto/Computational/ElGamal/Decodable.lean`
(`DDH.indcpaOn_elGamalGroupEncryptProb`), not the cited results. They hold for an arbitrary setup
law, while the native theorems fix the group description at each security parameter.

* `Cslib.Crypto.PrimeOrderGroupFamily.advantage_elGamalMsgCPAGameOn_le_ideal`,
  `Cslib.Crypto.PrimeOrderGroupFamily.isPPT_elGamalMsgToDDHDistinguisher`,
  `Cslib.Crypto.PrimeOrderGroupFamily.DDH.negligible_elGamalMsgCPAGameOn_ideal`: shared
  typed-message reduction to DDH.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 11.5 (pp. 445–446, Remark 11.1), Section 11.5.2
  (pp. 448–449, Attack Game 11.3, Definition 11.5), and Exercise 11.5(a) (p. 459).
-/

@[expose] public section

namespace Cslib.Crypto.PrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped Encryption

variable (F : PrimeOrderGroupFamily)

/-! ### Group-element ElGamal encryption and decryption -/

/-- Algebraic ElGamal encryption of a group element `m : F.Carrier d` under public key
`u : F.Carrier d` with randomness `β : ZMod (F.order d)` (`Cslib.Crypto.ElGamal.encrypt` at the
generator of `F.Carrier d`). -/
def elGamalEncrypt (d : F.Desc) (u m : F.Carrier d) (β : ZMod (F.order d)) :
    F.Carrier d × F.Carrier d :=
  ElGamal.encrypt (F.generator d) u m β

/-- Under a genuine public key `u = α • g`, the second ciphertext component is
`(α * β) • g + m`. -/
theorem elGamalEncrypt_smul_generator (d : F.Desc) (α β : ZMod (F.order d)) (m : F.Carrier d) :
    F.elGamalEncrypt d (α • F.generator d) m β =
      (β • F.generator d, (α * β) • F.generator d + m) :=
  ElGamal.encrypt_smul_generator (F.generator d) m α β

/-- Algebraic ElGamal decryption of a ciphertext pair `(v, e)` using secret key
`α : ZMod (F.order d)` (`Cslib.Crypto.ElGamal.decrypt`). -/
def elGamalDecrypt (d : F.Desc) (α : ZMod (F.order d)) (ct : F.Carrier d × F.Carrier d) :
    F.Carrier d :=
  ElGamal.decrypt α ct

/-- **ElGamal decryption correctness**: decrypting an encryption under `u = α • g` with secret key
`α` recovers the message `m`. -/
@[simp] theorem elGamalDecrypt_elGamalEncrypt (d : F.Desc) (α β : ZMod (F.order d))
    (m : F.Carrier d) :
    F.elGamalDecrypt d α (F.elGamalEncrypt d (α • F.generator d) m β) = m :=
  ElGamal.decrypt_encrypt (F.generator d) m α β

/-- Word-level ElGamal public-key computation: given `(d, a)`, compute `encode ((a : ZMod q) • g)`
as `F.smul (d, a, F.encode d (F.generator d))`. -/
def encodeElGamalPublicKey (input : F.Desc × ℕ) : List Bool :=
  F.smul (input.1, input.2, F.encode input.1 (F.generator input.1))

/-- `encodeElGamalPublicKey` computes the group encoding of `(a : ZMod (F.order d)) • g`. -/
@[simp] theorem encodeElGamalPublicKey_eq_encode (d : F.Desc) (a : ℕ) :
    F.encodeElGamalPublicKey (d, a) =
      F.encode d ((a : ZMod (F.order d)) • F.generator d) := by
  simp only [encodeElGamalPublicKey, F.smul_encode]

/-- Word-level ElGamal public-key computation is computable in polynomial time. -/
theorem computableInPolyTime_encodeElGamalPublicKey :
    ComputableInPolyTime F.encodeElGamalPublicKey (encProd F.encDesc encNat) encBits := by
  realize_ppt [encodeElGamalPublicKey]

/-- Payload `(u, m, b)` of a 4-tuple encryption input `(d, u, m, b)`. -/
abbrev encPayload {Msg : Type} (input : F.Desc × List Bool × Msg × ℕ) : List Bool × Msg × ℕ :=
  input.2

/-- Encoded public-key component `u` of a 4-tuple encryption input `(d, u, m, b)`. -/
abbrev encPk {Msg : Type} (input : F.Desc × List Bool × Msg × ℕ) : List Bool :=
  (F.encPayload input).1

/-- Message and randomness pair `(m, b)` of a 4-tuple encryption input `(d, u, m, b)`. -/
abbrev encMsgRand {Msg : Type} (input : F.Desc × List Bool × Msg × ℕ) : Msg × ℕ :=
  (F.encPayload input).2

/-- Message component `m` of a 4-tuple encryption input `(d, u, m, b)`. -/
abbrev encMsg {Msg : Type} (input : F.Desc × List Bool × Msg × ℕ) : Msg :=
  (F.encMsgRand input).1

/-- Randomness component `b` of a 4-tuple encryption input `(d, u, m, b)`. -/
abbrev encRand {Msg : Type} (input : F.Desc × List Bool × Msg × ℕ) : ℕ :=
  (F.encMsgRand input).2

/-- Payload `(a, v, c)` of a 4-tuple decryption input `(d, a, v, c)`. -/
abbrev decPayload (input : F.Desc × ℕ × List Bool × List Bool) : ℕ × List Bool × List Bool :=
  input.2

/-- Secret-key exponent `a` of a 4-tuple decryption input `(d, a, v, c)`. -/
abbrev decSk (input : F.Desc × ℕ × List Bool × List Bool) : ℕ :=
  (F.decPayload input).1

/-- Ciphertext components `(v, c)` of a 4-tuple decryption input `(d, a, v, c)`. -/
abbrev decCt (input : F.Desc × ℕ × List Bool × List Bool) : List Bool × List Bool :=
  (F.decPayload input).2

/-- Encoded ephemeral element `v` of a 4-tuple decryption input `(d, a, v, c)`. -/
abbrev decEph (input : F.Desc × ℕ × List Bool × List Bool) : List Bool :=
  (F.decCt input).1

/-- Encoded body `c` of a 4-tuple decryption input `(d, a, v, c)`. -/
abbrev decBody (input : F.Desc × ℕ × List Bool × List Bool) : List Bool :=
  (F.decCt input).2

/-- Word-level ElGamal encryption: given `(d, encode u, encode m, b)`, compute
`(encode (b • g), encode (b • u + m))`. -/
def encodeElGamalEncrypt (input : F.Desc × List Bool × List Bool × ℕ) : List Bool × List Bool :=
  (F.smul (input.1, F.encRand input, F.encode input.1 (F.generator input.1)),
    F.add (input.1, F.smul (input.1, F.encRand input, F.encPk input), F.encMsg input))

/-- `encodeElGamalEncrypt` evaluates `elGamalEncrypt` on encoded group elements. -/
@[simp] theorem encodeElGamalEncrypt_encode (d : F.Desc) (u m : F.Carrier d) (b : ℕ) :
    F.encodeElGamalEncrypt (d, F.encode d u, F.encode d m, b) =
      (F.encode d (F.elGamalEncrypt d u m (b : ZMod (F.order d))).1,
        F.encode d (F.elGamalEncrypt d u m (b : ZMod (F.order d))).2) := by
  simp only [encodeElGamalEncrypt, elGamalEncrypt, ElGamal.encrypt, F.smul_encode, F.add_encode]

/-- Word-level ElGamal encryption is computable in polynomial time. -/
theorem computableInPolyTime_encodeElGamalEncrypt :
    ComputableInPolyTime F.encodeElGamalEncrypt
      (encProd F.encDesc (encProd encBits (encProd encBits encNat)))
      (encProd encBits encBits) := by
  realize_ppt [encodeElGamalEncrypt]

/-- Decryption on encoded group elements: given `(d, a, encode v, encode e)`, compute
`encode (e - a • v)` as `F.add (d, encode e, F.smul (d, F.order d - a % F.order d, encode v))`. -/
def decodeElGamal (input : F.Desc × ℕ × List Bool × List Bool) : List Bool :=
  F.add (input.1, F.decBody input,
    F.smul (input.1, F.order input.1 - F.decSk input % F.order input.1, F.decEph input))

/-- `decodeElGamal` computes `encode (elGamalDecrypt d a (v, e))` on encoded group elements. -/
theorem decodeElGamal_encode (d : F.Desc) (a : ℕ) (v e : F.Carrier d) :
    F.decodeElGamal (d, a, F.encode d v, F.encode d e) =
      F.encode d (F.elGamalDecrypt d (a : ZMod (F.order d)) (v, e)) := by
  simp only [decodeElGamal, F.smul_encode, ZMod.natCast_sub_mod_eq_neg, neg_smul, F.add_encode,
    elGamalDecrypt, ElGamal.decrypt, sub_eq_add_neg]

/-- Encoded ElGamal decryption of an honest encryption recovers the encoded message. -/
@[simp] theorem decodeElGamal_elGamalEncrypt (d : F.Desc) (a : ℕ) (β : ZMod (F.order d))
    (m : F.Carrier d) :
    F.decodeElGamal (d, a,
      F.encode d (F.elGamalEncrypt d ((a : ZMod (F.order d)) • F.generator d) m β).1,
      F.encode d (F.elGamalEncrypt d ((a : ZMod (F.order d)) • F.generator d) m β).2) =
      F.encode d m := by
  rw [F.decodeElGamal_encode, F.elGamalDecrypt_elGamalEncrypt]

/-- Word-level ElGamal decryption of `encodeElGamalEncrypt` under `encodeElGamalPublicKey` recovers
the encoded message. -/
theorem decodeElGamal_encodeElGamalEncrypt (d : F.Desc) (a b : ℕ) (m : F.Carrier d) :
    F.decodeElGamal (d, a,
      (F.encodeElGamalEncrypt (d, F.encodeElGamalPublicKey (d, a), F.encode d m, b)).1,
      (F.encodeElGamalEncrypt (d, F.encodeElGamalPublicKey (d, a), F.encode d m, b)).2) =
      F.encode d m := by
  simp only [encodeElGamalPublicKey_eq_encode, encodeElGamalEncrypt_encode,
    decodeElGamal_elGamalEncrypt]

/-- Encoded ElGamal decryption is computable in polynomial time. -/
theorem computableInPolyTime_decodeElGamal :
    ComputableInPolyTime F.decodeElGamal
      (encProd F.encDesc (encProd encNat (encProd encBits encBits))) encBits := by
  realize_ppt [decodeElGamal]

/-! ### Shared typed-message ElGamal IND-CPA reduction ([BonehShoup2023], Exercise 11.5(a)) -/

/-- The IND-CPA experiment for multiplicative ElGamal encryption over message type `Msg` via a
word-level message encoder `encodeMsg : F.Desc → Msg → List Bool`, with challenge-pair
admissibility predicate `valid` ([BonehShoup2023], Exercise 11.5(a), p. 459, played in Attack
Game 11.1, p. 436): draw `d ← setup n` and a uniform secret key `α : ZMod (F.order d)`, and pass
the encoded public key `pk = (d, encode (α • g))` to `adversary.choose`. If
`valid n pk m₀ m₁` holds, encrypt the selected message `m` under a fresh uniform exponent
`β : ZMod (F.order d)` via `F.add (d, encode ((α * β) • g), encodeMsg d m)` and pass the saved
state and encoded ciphertext to `adversary.guess`; otherwise output `false`, in both experiments,
as `Encryption.gameOn` does. -/
noncomputable def elGamalMsgCPAGameOn {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool) (setup : ℕ → PMF F.Desc)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) : Game := do
  let d ← setup n
  let α ← PMF.uniformOfFintype (ZMod (F.order d))
  let pk := encProd F.encDesc encBits (d, F.encode d (α • F.generator d))
  let choice ← ProbComp.eval (adversary.choose n pk)
  if valid n pk choice.msg₀ choice.msg₁ then
    let m := if bit then choice.msg₁ else choice.msg₀
    let β ← PMF.uniformOfFintype (ZMod (F.order d))
    let ct := encProd encBits encBits
      (F.encode d (β • F.generator d),
        F.add (d, F.encode d ((α * β) • F.generator d), encodeMsg d m))
    ProbComp.eval (adversary.guess n choice.state ct)
  else
    pure false

/-- The DDH distinguisher constructed from a typed-message ElGamal IND-CPA adversary
([BonehShoup2023], Exercise 11.5(a), p. 459): given group parameters `d` and elements `u`, `v`,
`w`, pass the encoded public key `pk = (d, encode u)` to the adversary; if `valid n pk m₀ m₁`
holds, mask the selected encoded message `encodeMsg d m` with `encode w` using `F.add`, send the
ciphertext `(encode v, _)` and return the adversary's guess, and otherwise return `false`. -/
def elGamalMsgToDDHDistinguisher {Msg : Type} (valid : ℕ → List Bool → Msg → Msg → Bool)
    (encodeMsg : F.Desc → Msg → List Bool)
    (adversary : Encryption.AdversaryOf Msg) (bit : Bool) : F.DDHDistinguisher :=
  fun n d u v w => do
    let pk := encProd F.encDesc encBits (d, F.encode d u)
    let choice ← adversary.choose n pk
    if valid n pk choice.msg₀ choice.msg₁ then
      let m := if bit then choice.msg₁ else choice.msg₀
      let ct := encProd encBits encBits (F.encode d v, F.add (d, F.encode d w, encodeMsg d m))
      adversary.guess n choice.state ct
    else
      return false

/-- In the real DDH game, `elGamalMsgToDDHDistinguisher` simulates `elGamalMsgCPAGameOn`
exactly. -/
theorem ddhRealGame_elGamalMsgToDDHDistinguisher {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (adversary : Encryption.AdversaryOf Msg) (bit : Bool) (n : ℕ) :
    F.ddhRealGame setup (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit) n =
      F.elGamalMsgCPAGameOn valid encodeMsg setup adversary bit n := by
  simp only [ddhRealGame_eq, Game.withSetup, eval_ddhRealExperiment, elGamalMsgToDDHDistinguisher,
    elGamalMsgCPAGameOn, ProbComp.eval_bind, PMF.monad_bind_eq_bind, apply_ite ProbComp.eval,
    ProbComp.eval_pure, PMF.monad_pure_eq_pure]
  pmf_swap with d α choice
  split_ifs <;> first | rfl | exact PMF.bind_const _ _

/-- The admissibility predicate `valid` admits only group elements under `encodeMsg` at groups
supported by `setup n`. -/
def AdmitsGroupElementsOn (setup : ℕ → PMF F.Desc) {Msg : Type}
    (encodeMsg : F.Desc → Msg → List Bool) (valid : ℕ → List Bool → Msg → Msg → Bool) : Prop :=
  ∀ n, ∀ d ∈ (setup n).support, ∀ u m₀ m₁, valid n (encProd F.encDesc encBits (d, u)) m₀ m₁ = true →
    (∃ x₀ : F.Carrier d, encodeMsg d m₀ = F.encode d x₀) ∧
      (∃ x₁ : F.Carrier d, encodeMsg d m₁ = F.encode d x₁)

/-- The admissibility predicate `valid` admits only group elements under `encodeMsg`: at every
public key `(d, u)`, an admissible pair `(m₀, m₁)` has both `encodeMsg d m₀` and `encodeMsg d m₁`
in `Set.range (F.encode d)`. -/
def AdmitsGroupElements {Msg : Type} (encodeMsg : F.Desc → Msg → List Bool)
    (valid : ℕ → List Bool → Msg → Msg → Bool) : Prop :=
  ∀ n d u m₀ m₁, valid n (encProd F.encDesc encBits (d, u)) m₀ m₁ = true →
    (∃ x₀ : F.Carrier d, encodeMsg d m₀ = F.encode d x₀) ∧
      (∃ x₁ : F.Carrier d, encodeMsg d m₁ = F.encode d x₁)

theorem AdmitsGroupElements.on {setup : ℕ → PMF F.Desc} {Msg : Type}
    {encodeMsg : F.Desc → Msg → List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    (h : F.AdmitsGroupElements encodeMsg valid) :
    F.AdmitsGroupElementsOn setup encodeMsg valid :=
  fun n d _ u m₀ m₁ hv => h n d u m₀ m₁ hv

/-- When `valid` admits only group elements under `encodeMsg` on `setup n`, the uniform element
`c • g` of the random DDH game perfectly masks both admissible candidate messages, so the
experiments for `bit = false` and `bit = true` are identical. -/
theorem ddhRandomGame_elGamalMsgToDDHDistinguisher_false_eq_true {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : ∀ d ∈ (setup n).support, ∀ u m₀ m₁,
      valid n (encProd F.encDesc encBits (d, u)) m₀ m₁ = true →
        (∃ x₀ : F.Carrier d, encodeMsg d m₀ = F.encode d x₀) ∧
          (∃ x₁ : F.Carrier d, encodeMsg d m₁ = F.encode d x₁)) :
    F.ddhRandomGame setup (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary false) n =
      F.ddhRandomGame setup (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary true) n := by
  simp only [ddhRandomGame_eq, Game.withSetup, eval_ddhRandomExperiment,
    elGamalMsgToDDHDistinguisher, ProbComp.eval_bind, Bool.false_eq_true, ↓reduceIte,
    apply_ite ProbComp.eval, ProbComp.eval_pure]
  refine Probability.PMF.bind_congr_on_support _ _ _ fun d hd => ?_
  pmf_swap with α β choice
  by_cases hv : valid n (encProd F.encDesc encBits (d, F.encode d (α • F.generator d)))
      choice.msg₀ choice.msg₁ = true
  · obtain ⟨⟨x₀, hx₀⟩, ⟨x₁, hx₁⟩⟩ := hsound d hd _ choice.msg₀ choice.msg₁ hv
    simp only [hv, ↓reduceIte, hx₀, hx₁, F.add_encode]
    let k x := ProbComp.eval (adversary.guess n choice.state
      (encProd encBits encBits (F.encode d (β • F.generator d), F.encode d x)))
    exact (F.uniform_smul_generator_add d x₀ k).trans (F.uniform_smul_generator_add d x₁ k).symm
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]

/-- Ideal-sampling step toward [BonehShoup2023], Exercise 11.5(a), p. 459, not the cited result:
in `elGamalMsgCPAGameOn`, whose key and challenge exponents are drawn exactly uniformly at the
`PMF` level, when `valid` admits only group elements under `encodeMsg` on `setup n`, the IND-CPA
distinguishing advantage of `adversary` is bounded by the sum of the DDH advantages of
`elGamalMsgToDDHDistinguisher valid encodeMsg adversary false` and
`elGamalMsgToDDHDistinguisher valid encodeMsg adversary true`. The cited result for the strict-PPT
scheme is `DDH.indcpaOn_elGamalEncryptProb`. -/
theorem advantage_elGamalMsgCPAGameOn_le_ideal {Msg : Type}
    (valid : ℕ → List Bool → Msg → Msg → Bool) (encodeMsg : F.Desc → Msg → List Bool)
    (setup : ℕ → PMF F.Desc) (adversary : Encryption.AdversaryOf Msg) (n : ℕ)
    (hsound : ∀ d ∈ (setup n).support, ∀ u m₀ m₁,
      valid n (encProd F.encDesc encBits (d, u)) m₀ m₁ = true →
        (∃ x₀ : F.Carrier d, encodeMsg d m₀ = F.encode d x₀) ∧
          (∃ x₁ : F.Carrier d, encodeMsg d m₁ = F.encode d x₁)) :
    Game.advantage (F.elGamalMsgCPAGameOn valid encodeMsg setup adversary false n)
      (F.elGamalMsgCPAGameOn valid encodeMsg setup adversary true n) ≤
      Game.advantage
        (F.ddhRealGame setup (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary false) n)
        (F.ddhRandomGame setup (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary false) n) +
      Game.advantage
        (F.ddhRealGame setup (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary true) n)
        (F.ddhRandomGame setup
          (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary true) n) := by
  rw [← F.ddhRealGame_elGamalMsgToDDHDistinguisher valid encodeMsg setup adversary false n,
    ← F.ddhRealGame_elGamalMsgToDDHDistinguisher valid encodeMsg setup adversary true n]
  game_trans using [le_rfl,
    F.ddhRandomGame_elGamalMsgToDDHDistinguisher_false_eq_true valid encodeMsg setup
      adversary n hsound,
    le_rfl]

/-- `elGamalMsgToDDHDistinguisher` is uniform strict PPT whenever `valid` and `encodeMsg` are
computable in polynomial time and `adversary` is uniform strict PPT. -/
theorem isPPT_elGamalMsgToDDHDistinguisher {Msg : Type} {encMsg : Msg ↪ List Bool}
    {valid : ℕ → List Bool → Msg → Msg → Bool}
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    {encodeMsg : F.Desc → Msg → List Bool}
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) (bit : Bool) :
    (F.elGamalMsgToDDHDistinguisher valid encodeMsg adversary bit).IsPPT := by
  realize_ppt [DDHDistinguisher.IsPPT,
    CyclicGroupFamily.DDHDistinguisherFor.IsPPTWith, elGamalMsgToDDHDistinguisher]

/-- Ideal-sampling step toward `DDH.indcpaOn_elGamalEncryptProb`, not the cited result: under DDH,
when `valid` admits only group elements under `encodeMsg` on groups supported by `setup`, every
uniform strict PPT adversary has negligible advantage in `elGamalMsgCPAGameOn valid encodeMsg`,
whose key and challenge exponents are drawn exactly uniformly at the `PMF` level (after
[BonehShoup2023], Exercise 11.5(a), p. 459). The setup law is arbitrary. -/
theorem DDH.negligible_elGamalMsgCPAGameOn_ideal {F : PrimeOrderGroupFamily}
    {setup : ℕ → PMF F.Desc}
    {Msg : Type} {encMsg : Msg ↪ List Bool} {valid : ℕ → List Bool → Msg → Msg → Bool}
    {encodeMsg : F.Desc → Msg → List Bool}
    (hDDH : F.DDH setup)
    (hvalid : ComputableInPolyTime
      (fun ⟨n, pk, m₀, m₁⟩ => valid n pk m₀ m₁)
      (Encryption.encChallengePairInput encMsg) encBool)
    (hsound : F.AdmitsGroupElementsOn setup encodeMsg valid)
    (hencMsg : ComputableInPolyTime (fun p : F.Desc × Msg => encodeMsg p.1 p.2)
      (encProd F.encDesc encMsg) encBits)
    {adversary : Encryption.AdversaryOf Msg}
    (hA : Encryption.AdversaryOf.IsPPT encMsg adversary) :
    Negligible fun n =>
      Game.advantage (F.elGamalMsgCPAGameOn valid encodeMsg setup adversary false n)
        (F.elGamalMsgCPAGameOn valid encodeMsg setup adversary true n) := by
  have h₀ := hDDH _ (F.isPPT_elGamalMsgToDDHDistinguisher hvalid hencMsg hA false)
  have h₁ := hDDH _ (F.isPPT_elGamalMsgToDDHDistinguisher hvalid hencMsg hA true)
  negligible using fun n =>
    F.advantage_elGamalMsgCPAGameOn_le_ideal valid encodeMsg setup adversary n (hsound n)

/-! ### Bit encoding for ElGamal -/

/-- Embed a message bit `b : Bool` into `F.Carrier d` as `0` (for `false`) or `g` (for `true`). -/
def bitElement (d : F.Desc) (b : Bool) : F.Carrier d :=
  if b then F.generator d else 0

/-- Distinct message bits map to distinct group elements. -/
theorem bitElement_injective (d : F.Desc) : Function.Injective (F.bitElement d) := by
  rintro (_ | _) (_ | _) h <;> simp [bitElement, F.generator_ne_zero d, Ne.symm] at h ⊢

/-- Encode a message bit `b : Bool` as an encoded element of `F.Carrier d` using `F.smul`. -/
def encodeBit (d : F.Desc) (b : Bool) : List Bool :=
  F.smul (d, if b then 1 else 0, F.encode d (F.generator d))

/-- `encodeBit` computes the group encoding of `bitElement`. -/
@[simp] theorem encodeBit_eq_encode_bitElement (d : F.Desc) (b : Bool) :
    F.encodeBit d b = F.encode d (F.bitElement d b) := by
  cases b <;> simp [encodeBit, bitElement, F.smul_encode]

/-- Every pair of bit messages encodes group elements, so the always-true predicate admits only
group elements under `encodeBit`. -/
theorem admitsGroupElements_encodeBit :
    F.AdmitsGroupElements F.encodeBit (fun _ _ _ _ => true) :=
  fun _ d _ m₀ m₁ _ =>
    ⟨⟨F.bitElement d m₀, F.encodeBit_eq_encode_bitElement d m₀⟩,
     ⟨F.bitElement d m₁, F.encodeBit_eq_encode_bitElement d m₁⟩⟩

/-- `encodeBit` is computable in polynomial time from the group description and the bit. -/
theorem computableInPolyTime_encodeBit :
    ComputableInPolyTime (fun p : F.Desc × Bool => F.encodeBit p.1 p.2)
      (encProd F.encDesc encBool) encBits := by
  realize_ppt [encodeBit]

/-! ### Group-element ElGamal CPA experiment -/

/-- The IND-CPA experiment for group-element ElGamal encryption with challenge-pair admissibility
predicate `valid` ([BonehShoup2023], Exercise 11.5(a), p. 459): specialization of
`elGamalMsgCPAGameOn` to word messages (`Encryption.WordAdversary`) with identity message
encoding. The message space of Exercise 11.5 is the group, so `valid` is meant to admit only
encoded group elements (`AdmitsGroupElements (fun _ m => m) valid`). -/
noncomputable abbrev elGamalGroupCPAGameOn (valid : ℕ → List Bool → List Bool → List Bool → Bool)
    (setup : ℕ → PMF F.Desc) (adversary : Encryption.WordAdversary) (bit : Bool) (n : ℕ) : Game :=
  F.elGamalMsgCPAGameOn valid (fun _ m => m) setup adversary bit n

/-! ### Key-derivation security ([BonehShoup2023], Section 11.5.2) -/

/-- A key-derivation distinguisher over the family ([BonehShoup2023], Section 11.5.2, Attack
Game 11.3, p. 448): given the security parameter, public group parameters `d`, two elements of
`F.Carrier d` and a candidate key word, it outputs a bit. `SecureKDF` states its efficiency on
encodings. -/
abbrev KDFDistinguisher : Type :=
  ℕ → (d : F.Desc) → F.Carrier d → F.Carrier d → List Bool → ProbComp Bool

/-- The real key-derivation security experiment ([BonehShoup2023], Section 11.5.2, Attack Game 11.3,
Experiment `0`, p. 448): draw `d ← setup n` and independent uniform `a, b, c : ZMod (F.order d)`,
and give the distinguisher `a • g`, `b • g` and the derived key `H (d, encode (c • g))`. -/
noncomputable def kdfRealGame (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (distinguisher : F.KDFDistinguisher) (n : ℕ) : Game := do
  let d ← setup n
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let b ← PMF.uniformOfFintype (ZMod (F.order d))
  let c ← PMF.uniformOfFintype (ZMod (F.order d))
  ProbComp.eval (distinguisher n d (a • F.generator d) (b • F.generator d)
    (H (d, F.encode d (c • F.generator d))))

/-- The ideal key-derivation security experiment ([BonehShoup2023], Section 11.5.2,
Attack Game 11.3, Experiment `1`, p. 448): draw `d ← setup n`, independent uniform
`a, b : ZMod (F.order d)` and an independent uniform `msgLen n`-bit key
`key ← Cslib.BitString.uniformList (msgLen n)`, and give the distinguisher `a • g`, `b • g` and
`key`. -/
noncomputable def kdfIdealGame (setup : ℕ → PMF F.Desc) (msgLen : ℕ → ℕ)
    (distinguisher : F.KDFDistinguisher) (n : ℕ) : Game := do
  let d ← setup n
  let a ← PMF.uniformOfFintype (ZMod (F.order d))
  let b ← PMF.uniformOfFintype (ZMod (F.order d))
  let key ← Cslib.BitString.uniformList (msgLen n)
  ProbComp.eval (distinguisher n d (a • F.generator d) (b • F.generator d) key)

/-- The input of a key-derivation distinguisher: a CDH input and a candidate key word, which is
`H (d, encode (c • g))` in the real experiment and uniform in the ideal one. -/
structure KDFInput extends toCDHInput : CyclicGroupFamily.CDHInputFor F.Desc F.Carrier where
  /-- The candidate key word. -/
  key : List Bool

/-- The encoding of a key-derivation input: the fields of its CDH input followed by the key word,
each framed except the last. This is the layout of `encDDHInput` with the key word in place of the
encoded candidate shared element. -/
enc_structure encKDFInput (F : PrimeOrderGroupFamily) : KDFInput F
    flattened toCDHInput : (F.encCDHInput) where
  secParam : encUnary, groupParameters : F.encDesc,
  leftPublic : (F.encode groupParameters) using (F.encode_injective groupParameters),
  rightPublic : (F.encode groupParameters) using (F.encode_injective groupParameters),
  key : encBits

variable {F} in
/-- A key-derivation distinguisher is uniform strict PPT: one machine reading the `encKDFInput`
encoding of its security parameter, group parameters, two group elements and key word realizes
it. -/
def KDFDistinguisher.IsPPT (distinguisher : F.KDFDistinguisher) : Prop :=
  IsPPTOn F.encKDFInput encBool fun x =>
    distinguisher x.secParam x.groupParameters x.leftPublic x.rightPublic x.key

variable {F} in
/-- A PPT key-derivation distinguisher run on computed inputs is uniform strict PPT. -/
theorem KDFDistinguisher.IsPPT.comp {distinguisher : F.KDFDistinguisher}
    (hD : distinguisher.IsPPT)
    {α : Type} {enc : α ↪ List Bool} {n : α → ℕ} {d : α → F.Desc}
    {u v : (a : α) → F.Carrier (d a)} {key : α → List Bool}
    (hn : ComputableInPolyTime n enc encUnary) (hd : ComputableInPolyTime d enc F.encDesc)
    (hu : ComputableInPolyTime (fun a => F.encode (d a) (u a)) enc encBits)
    (hv : ComputableInPolyTime (fun a => F.encode (d a) (v a)) enc encBits)
    (hkey : ComputableInPolyTime key enc encBits) :
    IsPPTOn enc encBool fun a => distinguisher (n a) (d a) (u a) (v a) (key a) :=
  IsPPTOn.preprocess hD (F.encKDFInput_mk_polyTime hn hd hu hv hkey)

/-- Secure key derivation for `H` over `F` ([BonehShoup2023], Section 11.5.2, Attack Game 11.3,
p. 448, and Definition 11.5, p. 449): every uniform strict PPT key-derivation distinguisher
(`KDFDistinguisher.IsPPT`) has negligible advantage between `kdfRealGame` and `kdfIdealGame`. No
nondegenerate `SecureKDF` instance (`msgLen n > 0`, e.g., via the leftover hash lemma) is
constructed in this module. -/
def SecureKDF (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (msgLen : ℕ → ℕ) : Prop :=
  Game.Indistinguishable (F.kdfRealGame setup H) (F.kdfIdealGame setup msgLen)
    KDFDistinguisher.IsPPT

/-- **`SecureKDF` is the word-level key-derivation assumption.** Quantifying over distinguishers
that read `(1ⁿ, d, encode u, encode v, key)` as words, each with one uniform strict PPT machine on
its flat layout, gives the same assumption as quantifying over typed distinguishers, as for DDH
(`ddh_iff_encoded`). -/
theorem secureKDF_iff_encoded (setup : ℕ → PMF F.Desc) (H : F.Desc × List Bool → List Bool)
    (msgLen : ℕ → ℕ) :
    F.SecureKDF setup H msgLen ↔
      ∀ W : ℕ → F.Desc × List Bool × List Bool × List Bool → ProbComp Bool,
        IsPPTOn (encProd encUnary (encProd F.encDesc (encProd encBits (encProd encBits encBits))))
          encBool (fun x => W x.1 x.2) →
        Negligible fun n => Game.advantage
          (F.kdfRealGame setup H (fun n d u v key => W n (d, F.encode d u, F.encode d v, key)) n)
          (F.kdfIdealGame setup msgLen
            (fun n d u v key => W n (d, F.encode d u, F.encode d v, key)) n) := by
  constructor
  · intro h W hW
    exact h _ (hW.preprocess (prepare := fun x : F.KDFInput => (x.secParam, x.groupParameters,
      F.encode _ x.leftPublic, F.encode _ x.rightPublic, x.key)) (by fun_prop))
  · intro h D hD
    obtain ⟨W, hW, hWD⟩ := hD.exists_bool_factor F.encKDFInput_apply
    obtain rfl : D = fun n d u v key => W (n, d, F.encode d u, F.encode d v, key) :=
      funext₂ fun n d => funext₃ fun u v key => hWD ⟨⟨n, d, u, v⟩, key⟩
    exact h (fun n t => W (n, t)) hW

/-- Run a key-derivation distinguisher as a DDH distinguisher: derive the candidate key
`H (d, encode w)` from the candidate shared element `w`. -/
def kdfToDDHDistinguisher (H : F.Desc × List Bool → List Bool)
    (distinguisher : F.KDFDistinguisher) : F.DDHDistinguisher :=
  fun n d u v w => distinguisher n d u v (H (d, F.encode d w))

/-- In the random DDH game, `kdfToDDHDistinguisher H` runs the real key-derivation game. -/
@[simp] theorem ddhRandomGame_kdfToDDHDistinguisher (setup : ℕ → PMF F.Desc)
    (H : F.Desc × List Bool → List Bool) (distinguisher : F.KDFDistinguisher) (n : ℕ) :
    F.ddhRandomGame setup (F.kdfToDDHDistinguisher H distinguisher) n =
      F.kdfRealGame setup H distinguisher n := by
  simp only [ddhRandomGame_eq, Game.withSetup, eval_ddhRandomExperiment, kdfToDDHDistinguisher,
    kdfRealGame, PMF.monad_bind_eq_bind]

/-- `kdfToDDHDistinguisher H` is uniform strict PPT whenever `H` is polynomial time and the
key-derivation distinguisher is uniform strict PPT. -/
theorem isPPT_kdfToDDHDistinguisher {H : F.Desc × List Bool → List Bool}
    (hH : ComputableInPolyTime H (encProd F.encDesc encBits) encBits)
    {distinguisher : F.KDFDistinguisher} (hD : distinguisher.IsPPT) :
    (F.kdfToDDHDistinguisher H distinguisher).IsPPT :=
  hD.comp (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (hH.comp (by fun_prop))

end Cslib.Crypto.PrimeOrderGroupFamily
