/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
public import CslibFrontier.Computability.Probabilistic.Parameter
public import CslibFrontier.Crypto.Computational.Encryption.SymmetricCPA
public import CslibFrontier.Crypto.Encoding
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Foundations.Data.BitString.List.Injectivity
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT

/-!
# Symmetric Ciphers and Adaptive / One-Time IND-CPA Security

This module defines uniform symmetric ciphers (`SymmetricCipher`) on `n`-bit plaintexts together
with adaptive and one-time chosen-plaintext security (`cpaGame`, `INDCPA`, `cpaOneTimeGame`,
`OneTimeINDCPA`) and the impossibility of deterministic and zero-expansion CPA-secure ciphers
following [BonehShoup2023], Section 2.2 (Attack Game 2.1 and Definition 2.2), Section 5.3
(Attack Game 5.2, Definition 5.2, and Example 5.1, printed pp. 181–182), Exercise 5.10(a)
(printed p. 211), and Section 9.1.1 (Definition 9.4, printed p. 360).

## Main definitions

* `Cslib.Crypto.CIAdversary`, `Cslib.Crypto.CCAAdversary`: adaptive ciphertext-integrity and
  chosen-ciphertext adversaries.
* `Cslib.Crypto.SymmetricCipher`: uniform symmetric cipher on `n`-bit messages, with a ciphertext
  space `ctSpace` outside which decryption rejects.
* `Cslib.Crypto.SymmetricCipher.decryptChecked`: length-checked decryption accepting only `κ`-bit
  plaintexts.
* `Cslib.Crypto.SymmetricCipher.CiphertextLength`, `CiphertextLengthLE`: exact and bounded
  ciphertext length on `n`-bit messages under supported keys.
* `Cslib.Crypto.SymmetricCipher.cpaGame`, `INDCPA`, `oneTimeCPAEncryptionOracle`,
  `cpaOneTimeGame`, `OneTimeINDCPA`: adaptive and one-time symmetric CPA games and predicates.
* `Cslib.Crypto.SymmetricCipher.cpaOneTimeFilterHandler`, `cpaLimitToOneQuery`,
  `detCPAAdversary`: the one-time query-limiting CPA reduction and the 2-query deterministic-cipher
  distinguisher.

## Main results

* `Cslib.Crypto.SymmetricCipher.computable_decryptChecked`: polynomial-time computability of
  length-checked decryption.
* `Cslib.Crypto.SymmetricCipher.exists_ciphertext_length_bound`,
  `Cslib.Crypto.SymmetricCipher.exists_ciphertext_length_bound_of_length_eq`,
  `Cslib.Crypto.SymmetricCipher.exists_decryption_length_bound`: polynomial-time length bounds on
  encryption and encoded decryption replies.
* `Cslib.Crypto.SymmetricCipher.isPPTOn_cpaGame`, `isPPT_cpaGame`, `isPPTOn_cpaOneTimeGame`,
  `isPPT_cpaOneTimeGame`: strict PPT certificates for the multi-query and one-time CPA experiments.
* `Cslib.Crypto.SymmetricCipher.isOraclePPT_oneTimeFilter`, `INDCPA.oneTimeINDCPA`: generic
  one-time filter admissibility and `INDCPA ⇒ OneTimeINDCPA`.
* `Cslib.Crypto.SymmetricCipher.encrypt_eq_of_ciphertext_length_eq`,
  `Cslib.Crypto.SymmetricCipher.exists_eval_encrypt_eq_pure_of_ciphertext_length_eq`,
  `Cslib.Crypto.SymmetricCipher.not_indcpa_of_deterministic`,
  `Cslib.Crypto.SymmetricCipher.not_indcpa_of_ciphertext_length_eq`: impossibility of deterministic
  and zero-expansion IND-CPA ciphers ([BonehShoup2023], Example 5.1 and Exercise 5.10(a)).

## Implementation notes

* `cpaGame` and `INDCPA` are `abbrev`s wrapping `symmetricCPAGameOn` and `SymmetricINDCPAOn`
  (`CslibFrontier.Crypto.Computational.Encryption.SymmetricCPA`) on `n`-bit message pairs, so
  generic CPA lemmas apply without unfolding wrappers.
* `isOraclePPT_oneTimeFilter` packages the `Bool`-state single-query filter PPT proof once so both
  `cpaLimitToOneQuery` (here) and `ciLimitToOneQuery` (in `Authenticated.IntegrityAndCCA`) reuse it.
* Program-law proofs normalize monadic oracle runs via `simp only [runWith_norm, pmf_norm]` and
  compare branches under `PMF.bind_congr_on_support`.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 2.2 (p. 16), Section 2.3.2 (Definition 2.10, p. 31),
  Section 5.3 (pp. 181–182), Exercise 5.10(a) (p. 211), and Section 9.1.1 (p. 360).
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- An adaptive ciphertext-integrity adversary receives the unary security parameter and an
auxiliary word, queries an encryption oracle on chosen messages, and outputs a candidate
ciphertext. -/
abbrev CIAdversary := ℕ → List Bool → FunctionOracleComp Unit (List Bool)

/-- An adaptive chosen-ciphertext distinguisher receives the unary security parameter and an
auxiliary word, queries a left-or-right encryption oracle (`false`) and a decryption oracle
(`true`), and outputs a distinguishing bit. -/
abbrev CCAAdversary := ℕ → List Bool → FunctionOracleComp Bool Bool

/-- A uniform symmetric cipher on `n`-bit messages at security parameter `n`, with strict
probabilistic polynomial-time key generation and encryption, deterministic polynomial-time
decryption (returning `Option (List Bool)`), a ciphertext space `ctSpace` outside which decryption
rejects, and perfect decryption completeness on supported keys, `n`-bit messages, and ciphertexts
([BonehShoup2023], Sections 5.3 and 9.1).

A source cipher defined over `(K, M, C)` ([BonehShoup2023], Section 2.3.2, Definition 2.10,
printed p. 31) decrypts only words of `C`. It is encoded with `ctSpace n` deciding `C` at
parameter `n` and with `decrypt` rejecting every other word, which
`decrypt_eq_none_of_ctSpace_eq_false` requires. The integrity and chosen-ciphertext games then
match the source's games on `C` (`ciGame` and `ccaOracle` in `Authenticated.IntegrityAndCCA` say
how). Both fields have defaults, every word and its trivial proof, for a cipher whose decryption is
meant for all words. Definition 2.10 also requires `C` to be efficiently recognizable; `ctSpace`
carries no complexity certificate, since no theorem here needs one. -/
structure SymmetricCipher where
  /-- Sample a symmetric secret key `k` at unary security parameter `n`. -/
  keyGen : ℕ → ProbComp (List Bool)
  /-- Probabilistically encrypt a message `msg` under secret key `k` at security parameter `n`. -/
  encrypt : ℕ → List Bool → List Bool → ProbComp (List Bool)
  /-- Deterministically decrypt a candidate ciphertext `ct` under secret key `k` at parameter `n`,
  returning `none` on rejection and `some msg` on acceptance. -/
  decrypt : ℕ → List Bool → List Bool → Option (List Bool)
  /-- The ciphertext space at security parameter `n`, as a membership test on words: the set `C`
  of the source cipher ([BonehShoup2023], Definition 2.10). By default every word. -/
  ctSpace : ℕ → List Bool → Bool := fun _ _ => true
  /-- Key generation is uniformly strict PPT in the unary security parameter. -/
  keyGen_ppt : IsPPTOn encUnary encBits keyGen
  /-- Encryption is uniformly strict PPT in `(n, k, msg)`. -/
  encrypt_ppt : IsPPTOn (encProd encUnary (encProd encBits encBits)) encBits
    (fun ⟨n, k, msg⟩ => encrypt n k msg)
  /-- Decryption is computable in plain polynomial time on `(n, k, ct)`. -/
  decrypt_polyTime : ComputableInPolyTime
    (fun ⟨n, k, ct⟩ => decrypt n k ct)
    (encProd encUnary (encProd encBits encBits)) (encSilentOption encBits)
  /-- Every ciphertext produced by `encrypt` on an `n`-bit message under a supported secret key at
  security parameter `n` decrypts to `some msg`. -/
  decrypt_encrypt : ∀ n k, k ∈ (ProbComp.eval (keyGen n)).support →
    ∀ msg, msg.length = n →
    ∀ ct, ct ∈ (ProbComp.eval (encrypt n k msg)).support →
    decrypt n k ct = some msg
  /-- Decryption rejects every word outside the ciphertext space, under every key. -/
  decrypt_eq_none_of_ctSpace_eq_false :
    ∀ n k ct, ctSpace n ct = false → decrypt n k ct = none := by simp

namespace SymmetricCipher

attribute [program_certificate] keyGen_ppt encrypt_ppt decrypt_polyTime

/-- `E.keyGen` composed with a plain polynomial-time parameter selector is uniformly strict PPT. -/
@[program_certificate, fun_prop]
theorem isPPTOn_keyGen_comp (E : SymmetricCipher) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} (hn : ComputableInPolyTime n encIn encUnary) :
    IsPPTOn encIn encBits (fun a => E.keyGen (n a)) :=
  E.keyGen_ppt.preprocess hn

/-- `E.encrypt` composed with plain polynomial-time parameter, key, and message selectors is
uniformly strict PPT. -/
@[program_certificate, fun_prop]
theorem isPPTOn_encrypt_comp (E : SymmetricCipher) {γ : Type} {encIn : γ ↪ List Bool}
    {n : γ → ℕ} {k msg : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits) :
    IsPPTOn encIn encBits (fun a => E.encrypt (n a) (k a) (msg a)) :=
  E.encrypt_ppt.preprocess (hn.prod (hk.prod hmsg))

/-- `E.decrypt` composed with plain polynomial-time parameter, key, and ciphertext selectors is
computable in plain polynomial time. -/
@[program_certificate, fun_prop]
theorem computableInPolyTime_decrypt_comp (E : SymmetricCipher)
    {γ : Type} {encIn : γ ↪ List Bool} {n : γ → ℕ} {k ct : γ → List Bool}
    (hn : ComputableInPolyTime n encIn encUnary)
    (hk : ComputableInPolyTime k encIn encBits)
    (hct : ComputableInPolyTime ct encIn encBits) :
    ComputableInPolyTime (fun a => E.decrypt (n a) (k a) (ct a))
      encIn (encSilentOption encBits) := by
  realize_ppt

/-- Decrypt `c` under `(κ, k)` and accept only plaintexts of exact bit length `κ`. -/
def decryptChecked (E : SymmetricCipher) (κ : ℕ) (k c : List Bool) : Option (List Bool) :=
  (E.decrypt κ k c).filter (fun m => m.length == κ)

/-- Applying the exact-length filter `(fun m => m.length == κ)` to `E.decryptChecked κ k c` is
idempotent. -/
theorem decryptChecked_filter_length (E : SymmetricCipher) (κ : ℕ) (k c : List Bool) :
    (E.decryptChecked κ k c).filter (fun m => m.length == κ) = E.decryptChecked κ k c := by
  unfold decryptChecked
  cases E.decrypt κ k c with
  | none => rfl
  | some m => by_cases h : (m.length == κ) = true <;> simp [Option.filter, h]

/-- Any plaintext accepted by `E.decryptChecked κ k c` has exact bit length `κ`. -/
theorem decryptChecked_length_eq (E : SymmetricCipher) (κ : ℕ) (k c m : List Bool)
    (hm : E.decryptChecked κ k c = some m) : m.length = κ :=
  beq_iff_eq.mp (Option.filter_eq_some_iff.mp hm).2

/-- Length-checked decryption `E.decryptChecked` is computable in polynomial time. -/
theorem computable_decryptChecked (E : SymmetricCipher) :
    ComputableInPolyTime (fun ⟨κ, k, c⟩ => E.decryptChecked κ k c)
      (encKeyedInput encBits) (encSilentOption encBits) :=
  (ComputableInPolyTime.optionElimWithInput
    (body := fun (x : ℕ × List Bool × List Bool) (m : List Bool) =>
      if m.length == x.1 then some m else none)
    E.decrypt_polyTime (ComputableInPolyTime.const (none : Option (List Bool)))
      (by realize_ppt)).of_enc_eq
    fun ⟨κ, k, c⟩ => by
      unfold decryptChecked
      cases h : E.decrypt κ k c <;> simp [h, Option.filter_some]

/-! ### Length Bounds -/

/-- Every encryption of an `n`-bit message under a key supported by `E.keyGen n` has exactly `len`
bits. Encrypt-then-MAC needs this to frame `(ciphertext, tag)` pairs canonically. -/
def CiphertextLength (E : SymmetricCipher) (n len : ℕ) : Prop :=
  ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, ∀ msg, msg.length = n →
    ∀ ct ∈ (ProbComp.eval (E.encrypt n k msg)).support, ct.length = len

/-- Every encryption of an `n`-bit message under a key supported by `E.keyGen n` has at most
`bound` bits; `exists_ciphertext_length_bound_of_length_eq` supplies a polynomial `bound`. -/
def CiphertextLengthLE (E : SymmetricCipher) (n bound : ℕ) : Prop :=
  ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, ∀ msg, msg.length = n →
    ∀ ct ∈ (ProbComp.eval (E.encrypt n k msg)).support, ct.length ≤ bound

/-- A unary polynomial-time ciphertext bound indexed separately by security parameter and message
length. The key is sampled at parameter `n`; the bound covers every message of length `ℓ`, even
outside the cipher's correctness and security domain of `n`-bit messages. -/
theorem exists_ciphertext_length_bound (E : SymmetricCipher) :
    ∃ ctBound : ℕ → ℕ → ℕ,
      ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
        (encProd encUnary encUnary) encUnary ∧
      ∀ (n ℓ : ℕ) (k : List Bool), k ∈ (ProbComp.eval (E.keyGen n)).support →
        ∀ (msg : List Bool), msg.length = ℓ →
        ∀ ct ∈ (ProbComp.eval (E.encrypt n k msg)).support, ct.length ≤ ctBound n ℓ := by
  obtain ⟨ck, dk, hlenKey⟩ := E.keyGen_ppt.length_le
  obtain ⟨ce, de, hlenEnc⟩ := E.encrypt_ppt.length_le
  refine ⟨fun n ℓ => ce * (2 * n + ℓ + 2 * (ck * (n + 1) ^ dk) + 4) ^ de,
    by fun_prop, fun n ℓ k hk msg hmsg ct hct => ?_⟩
  have hkLen := hlenKey n k hk
  have hctLen := hlenEnc (n, k, msg) ct hct
  exact hctLen.trans
    (Nat.mul_le_mul_left ce (Nat.pow_le_pow_left (by enc_len [hmsg] at hkLen ⊢) de))

/-- A unary polynomial-time ciphertext bound on `n`-bit messages at security parameter `n`,
derived as the diagonal of `exists_ciphertext_length_bound`. -/
theorem exists_ciphertext_length_bound_of_length_eq (E : SymmetricCipher) :
    ∃ ctBound : ℕ → ℕ,
      ComputableInPolyTime ctBound encUnary encUnary ∧ ∀ n, E.CiphertextLengthLE n (ctBound n) := by
  obtain ⟨bound, hbound, hctBound⟩ := E.exists_ciphertext_length_bound
  exact ⟨fun n => bound n n,
    hbound.comp (ComputableInPolyTime.id'.prod ComputableInPolyTime.id'),
    fun n => hctBound n n⟩

/-- A polynomial-time bound on encoded decryption replies, uniform over the actual key sampler.
It bounds rejection and successful empty messages without identifying their encodings. -/
theorem exists_decryption_length_bound (E : SymmetricCipher) :
    ∃ decBound : ℕ → List Bool → ℕ,
      ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
        (encProd encUnary encBits) encUnary ∧
      ∀ n k, k ∈ (ProbComp.eval (E.keyGen n)).support →
        ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ decBound n ct := by
  obtain ⟨ck, dk, hlenKey⟩ := E.keyGen_ppt.length_le
  obtain ⟨cd, dd, hlenDec⟩ := E.decrypt_polyTime.polyBounded_length.exists_le
  refine ⟨fun n ct => cd * (2 * n + 2 * (ck * (n + 1) ^ dk) + ct.length + 4) ^ dd,
    by fun_prop, fun n k hk ct => ?_⟩
  have hkLen := hlenKey n k hk
  have hdecLen := hlenDec (n, k, ct)
  exact hdecLen.trans (Nat.mul_le_mul_left cd (Nat.pow_le_pow_left (by enc_len at hkLen ⊢) dd))

/-! ### Adaptive and One-Time Chosen-Plaintext Security (`cpaGame`, `INDCPA`) -/

/-- The adaptive symmetric IND-CPA experiment ([BonehShoup2023], Section 5.3, Attack Game 5.2):
`symmetricCPAGameOn` for `E.keyGen` and `E.encrypt`, admitting a pair `(m₀, m₁)` exactly when both
messages have `n` bits. A key `k ← E.keyGen n` is sampled, and each query on an admitted pair is
answered with `E.encrypt n k (if bit then m₁ else m₀)`; any other query is answered with `[]`. -/
noncomputable abbrev cpaGame (E : SymmetricCipher) (adversary : OracleDistinguisher) (bit : Bool)
    (n : ℕ) : ProbComp Bool :=
  symmetricCPAGameOn (fun n m₀ m₁ => (m₀.length == n) && (m₁.length == n)) E.keyGen E.encrypt
    adversary bit n

/-- The symmetric CPA experiment is uniformly strict PPT in the unary security parameter. -/
@[program_certificate, fun_prop]
theorem isPPTOn_cpaGame (E : SymmetricCipher) {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsPPTOn encUnary encBool (E.cpaGame adversary bit) := by
  unfold cpaGame symmetricCPAGameOn
  exact E.keyGen_ppt.bind_with (hadversary.isPPTOn_run
    (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool))) (by realize_ppt)
    (by cases bit <;> realize_ppt [symmetricCPAReplyOn]))

/-- The symmetric CPA experiment is uniformly strict PPT, independently of unused auxiliary
input. -/
@[program_certificate]
theorem isPPT_cpaGame (E : SymmetricCipher) {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsPPT encBool (fun n _ => E.cpaGame adversary bit n) :=
  ((E.isPPTOn_cpaGame hadversary bit).preprocess (ComputableInPolyTime.fst _ _)).isPPT

/-- Adaptive chosen-plaintext security (`INDCPA`) for a symmetric cipher ([BonehShoup2023],
Section 5.3, Attack Game 5.2 and Definition 5.2): `SymmetricINDCPAOn` on pairs of `n`-bit
messages, so every uniform strict `IsOraclePPT encBool` distinguisher has negligible advantage
between `E.cpaGame adversary false` and `E.cpaGame adversary true`. -/
abbrev INDCPA (E : SymmetricCipher) : Prop :=
  SymmetricINDCPAOn (fun n m₀ m₁ => (m₀.length == n) && (m₁.length == n)) E.keyGen E.encrypt

/-- Stateful one-time left-or-right CPA encryption oracle ([BonehShoup2023], Section 2.2,
Attack Game 2.1 and Definition 2.2; Section 9.1.1, Definition 9.4, printed p. 360): answers at most
one valid `n`-bit left-or-right encryption query (`!alreadyQueried && m0.length == n &&
m1.length == n`), transitioning `alreadyQueried` from `false` to `true`, and returns `[]` on all
subsequent or malformed queries. -/
noncomputable def oneTimeCPAEncryptionOracle (E : SymmetricCipher) (n : ℕ) (k : List Bool)
    (bit : Bool) (request : Unit × List Bool) : StateT Bool ProbComp (List Bool) :=
  fun alreadyQueried =>
    let m0 := undelimit request.2
    let m1 := dropDelimited request.2
    if !alreadyQueried && (m0.length == n) && (m1.length == n) then do
      let ct ← E.encrypt n k (if bit then m1 else m0)
      return (ct, true)
    else
      return ([], alreadyQueried)

/-- The one-time symmetric CPA (semantic security) experiment ([BonehShoup2023], Section 2.2,
Attack Game 2.1 and Section 9.1.1, Definition 9.4): sample `k ← E.keyGen n` and run `adversary n []`
against `E.oneTimeCPAEncryptionOracle n k bit` starting from `alreadyQueried = false`. -/
noncomputable def cpaOneTimeGame (E : SymmetricCipher) (adversary : OracleDistinguisher)
    (bit : Bool) (n : ℕ) : ProbComp Bool := do
  let k ← E.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (E.oneTimeCPAEncryptionOracle n k bit)) (adversary n [])).run false
  return out.1

/-- Running an oracle-PPT distinguisher against `oneTimeCPAEncryptionOracle` is uniformly strict PPT
in `(n, k)` for each challenge bit `bit`. -/
@[program_certificate]
theorem isPPTOn_run_oneTimeCPAEncryptionOracle (E : SymmetricCipher)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsPPTOn (encProd encUnary encBits) (encProd encBool encBool)
      (fun caller : ℕ × List Bool =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (E.oneTimeCPAEncryptionOracle caller.1 caller.2 bit))
          (adversary caller.1 [])).run false) :=
  hadversary.run_interpret_preprocess_of_state_le
    (operationEncoding := encFinEnum Unit)
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (by realize_ppt) (by cases bit <;> realize_ppt [oneTimeCPAEncryptionOracle]) (.const false)
    (.const 1) fun _ b => by cases b <;> rfl

/-- The one-time symmetric CPA experiment is uniformly strict PPT in the unary security
parameter. -/
@[program_certificate, fun_prop]
theorem isPPTOn_cpaOneTimeGame (E : SymmetricCipher) {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsPPTOn encUnary encBool (E.cpaOneTimeGame adversary bit) := by
  have _ := E.isPPTOn_run_oneTimeCPAEncryptionOracle hadversary bit
  realize_ppt [cpaOneTimeGame]

/-- The one-time symmetric CPA experiment is uniformly strict PPT, independently of unused auxiliary
input. -/
@[program_certificate]
theorem isPPT_cpaOneTimeGame (E : SymmetricCipher) {adversary : OracleDistinguisher}
    (hadversary : IsOraclePPT encBool adversary) (bit : Bool) :
    IsPPT encBool (fun n _ => E.cpaOneTimeGame adversary bit n) :=
  ((E.isPPTOn_cpaOneTimeGame hadversary bit).preprocess (ComputableInPolyTime.fst _ _)).isPPT

/-- One-time chosen-plaintext security (semantic security under a single encryption query,
`OneTimeINDCPA`) for a symmetric cipher ([BonehShoup2023], Section 2.2, Attack Game 2.1 and
Definition 2.2; Section 9.1.1, Definition 9.4, printed p. 360): every uniform strict
`IsOraclePPT encBool` distinguisher has negligible advantage between
`E.cpaOneTimeGame adversary false` and `E.cpaOneTimeGame adversary true`. -/
def OneTimeINDCPA (E : SymmetricCipher) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (E.cpaOneTimeGame adversary false n))
    (fun adversary n => ProbComp.eval (E.cpaOneTimeGame adversary true n))
    (IsOraclePPT encBool)

/-! #### One-Time Query Limiter -/

/-- Stateful filter handler that forwards at most one valid `n`-bit CPA query to an external
multi-query CPA encryption oracle (truncating replies to `ctBound`). -/
noncomputable def cpaOneTimeFilterHandler (n ctBound : ℕ) (request : Unit × List Bool) :
    StateT Bool (FunctionOracleComp Unit) (List Bool) :=
  fun alreadyQueried =>
    let m0 := undelimit request.2
    let m1 := dropDelimited request.2
    if !alreadyQueried && (m0.length == n) && (m1.length == n) then
      (fun ct => (ct, true)) <$> (List.take ctBound <$> ProbOracleComp.query ((), request.2))
    else
      pure ([], alreadyQueried)

/-- Reduction from `cpaOneTimeGame` to `cpaGame`: run `adversary n []` against
`cpaOneTimeFilterHandler n (ctBound n)` starting from `alreadyQueried = false`. -/
noncomputable def cpaLimitToOneQuery (ctBound : ℕ → ℕ) (adversary : OracleDistinguisher) :
    OracleDistinguisher :=
  fun n _ => do
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (cpaOneTimeFilterHandler n (ctBound n)))
      (adversary n [])).run false
    return out.1

/-- Running a `FunctionOracleComp Unit` adversary through a single-query `Bool`-state filter oracle
that forwards a request when `!alreadyQueried && accept n req`, truncates the oracle reply to
`ctBound n` bits, and applies a polynomial-time postprocessing map `post` preserves strict
oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_oneTimeFilter {β : Type} {encOut : β ↪ List Bool}
    {accept : ℕ → List Bool → Bool} {ctBound : ℕ → ℕ}
    {post : List Bool → List Bool}
    (haccept : ComputableInPolyTime (fun p : ℕ × List Bool => accept p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    (hpost : ComputableInPolyTime post encBits encBits)
    {adversary : ℕ → List Bool → FunctionOracleComp Unit β}
    (hadversary : IsOraclePPT encOut adversary) :
    IsOraclePPT encOut (fun n _ => do
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (fun (request : Unit × List Bool) (alreadyQueried : Bool) =>
            if !alreadyQueried && accept n request.2 then
              (fun ct => (post ct, true)) <$>
                (List.take (ctBound n) <$> ProbOracleComp.query ((), request.2))
            else
              pure ([], alreadyQueried)))
        (adversary n [])).run false
      return out.1) := by
  have _ := hadversary.run_interpret_preprocess_open_of_state_le
    (input := encProd encUnary encBits) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encBool)
    (handler := fun (caller : ℕ × List Bool) (request : Unit × List Bool)
        (alreadyQueried : Bool) =>
      if !alreadyQueried && accept caller.1 request.2 then
        (fun ct => (post ct, true)) <$>
          (List.take (ctBound caller.1) <$> ProbOracleComp.query ((), request.2))
      else
        pure ([], alreadyQueried))
    (prepare := fun caller : ℕ × List Bool => (caller.1, ([] : List Bool)))
    (initial := fun _ => false)
    (by realize_ppt) (by realize_ppt) (.const false) (.const 1) fun _ b => by cases b <;> rfl
  realize_ppt

/-- `cpaLimitToOneQuery` preserves strict oracle-PPT admissibility (`IsOraclePPT`). -/
theorem isOraclePPT_cpaLimitToOneQuery {ctBound : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    {adversary : OracleDistinguisher} (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (cpaLimitToOneQuery ctBound adversary) := by
  unfold cpaLimitToOneQuery cpaOneTimeFilterHandler
  simpa only [Bool.and_assoc, id_eq] using isOraclePPT_oneTimeFilter
    (accept := fun n req => (undelimit req).length == n && (dropDelimited req).length == n)
    (post := id) (by fun_prop) hctBound (by fun_prop) hadversary

/-- When `ctBound n` bounds all ciphertext lengths produced by `E.encrypt n k` on `n`-bit messages,
running `cpaLimitToOneQuery ctBound adversary` in `cpaGame` has the exact same output distribution
as `cpaOneTimeGame adversary`. -/
theorem eval_cpaGame_cpaLimitToOneQuery (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (adversary : OracleDistinguisher) (bit : Bool) (n : ℕ)
    (hctBound : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.cpaGame (cpaLimitToOneQuery ctBound adversary) bit n) =
      ProbComp.eval (E.cpaOneTimeGame adversary bit n) := by
  -- Reduce both games to stateful runs over the same key draw.
  simp only [cpaGame, symmetricCPAGameOn, cpaOneTimeGame, cpaLimitToOneQuery, runWith_norm,
    pmf_norm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  congr 2
  funext request alreadyQueried
  simp only [oneTimeCPAEncryptionOracle, cpaOneTimeFilterHandler, StateT.run]
  by_cases hcond : (!alreadyQueried && ((undelimit request.2).length == n) &&
      ((dropDelimited request.2).length == n)) = true
  · -- Admitted first query: both branches encrypt the selected `n`-bit message and truncation is a
    -- no-op under `hctBound`.
    simp only [hcond, ↓reduceIte, symmetricCPAReplyOn, runWith_norm]
    simp only [Bool.and_eq_true, beq_iff_eq] at hcond
    obtain ⟨⟨-, hm0⟩, hm1⟩ := hcond
    simp only [hm0, hm1, beq_self_eq_true, Bool.and_self, ↓reduceIte, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ct hct => ?_
    have hmb : (if bit then dropDelimited request.2 else undelimit request.2).length = n :=
      Bool.casesOn bit hm0 hm1
    simp [List.take_of_length_le (hctBound k hk _ hmb ct hct)]
  · simp [hcond, runWith_norm, pmf_norm]

/-- Multi-query `INDCPA` security implies one-time `OneTimeINDCPA` security. -/
theorem INDCPA.oneTimeINDCPA {E : SymmetricCipher} (hcpa : E.INDCPA) :
    E.OneTimeINDCPA := by
  intro adversary hadversary
  obtain ⟨ctBound, hctBoundPoly, hctBound⟩ := E.exists_ciphertext_length_bound_of_length_eq
  have hneg := hcpa (cpaLimitToOneQuery ctBound adversary)
    (isOraclePPT_cpaLimitToOneQuery hctBoundPoly hadversary)
  refine hneg.congr fun n => ?_
  dsimp only
  rw [eval_cpaGame_cpaLimitToOneQuery E ctBound adversary false n (hctBound n),
    eval_cpaGame_cpaLimitToOneQuery E ctBound adversary true n (hctBound n)]

/-! ### Impossibility of Deterministic and Zero-Expansion CPA Security

Formalizes [BonehShoup2023], Section 5.3, Example 5.1 (p. 182) and Section 5.8, Exercise 5.10(a)
(p. 211): any cipher deterministic on `0^n` (in particular, any zero-expansion cipher) is broken
with advantage `1` by the two-query distinguisher `detCPAAdversary`. -/

/-- Two-query CPA distinguisher ([BonehShoup2023], Section 5.3, Example 5.1, printed p. 182):
queries `(0^n, 1^n)` followed by `(0^n, 0^n)`, truncates each reply to `ctBound n` bits, and
outputs `true` iff the two truncated replies coincide (`c₁ == c₂`). -/
def detCPAAdversary (ctBound : ℕ → ℕ) : OracleDistinguisher :=
  fun n _ => do
    let m0 := List.replicate n false
    let m1 := List.replicate n true
    let c₁ ← List.take (ctBound n) <$> ProbOracleComp.query ((), encProd encBits encBits (m0, m1))
    let c₂ ← List.take (ctBound n) <$> ProbOracleComp.query ((), encProd encBits encBits (m0, m0))
    return (c₁ == c₂)

/-- `detCPAAdversary ctBound` is uniformly strict oracle-PPT whenever `ctBound` is computable in
unary polynomial time. -/
theorem isOraclePPT_detCPAAdversary {ctBound : ℕ → ℕ}
    (hbound : ComputableInPolyTime ctBound encUnary encUnary) :
    IsOraclePPT encBool (detCPAAdversary ctBound) := by
  realize_ppt [detCPAAdversary]

/-- `n`-bit plaintexts with a common supported ciphertext under a supported key coincide by
decryption completeness. -/
private theorem eq_of_mem_support_encrypt (E : SymmetricCipher) {n : ℕ} {k m₁ m₂ c₁ c₂ : List Bool}
    (hk : k ∈ (ProbComp.eval (E.keyGen n)).support)
    (hm₁ : m₁.length = n) (hm₂ : m₂.length = n)
    (hc₁ : c₁ ∈ (ProbComp.eval (E.encrypt n k m₁)).support)
    (hc₂ : c₂ ∈ (ProbComp.eval (E.encrypt n k m₂)).support) (hEq : c₁ = c₂) :
    m₁ = m₂ :=
  Option.some.inj
    ((E.decrypt_encrypt n k hk m₁ hm₁ c₁ hc₁).symm.trans
      (hEq ▸ E.decrypt_encrypt n k hk m₂ hm₂ c₂ hc₂))

/-- **Zero ciphertext expansion forces deterministic encryption** ([BonehShoup2023],
Exercise 5.10(a), printed p. 211): if every supported ciphertext of an `n`-bit message under a
supported key `ke` at parameter `n` has length `n`, then decryption completeness
(`E.decrypt_encrypt`) gives an injection from the `2^n` plaintexts `BitString n` into `BitString n`
by choosing one supported ciphertext per plaintext; by finiteness of `BitString n`, this map is
surjective, forcing all supported ciphertexts of any `n`-bit plaintext `msg` under `ke` to
coincide. -/
theorem encrypt_eq_of_ciphertext_length_eq (E : SymmetricCipher) {n : ℕ} {ke : List Bool}
    (hke : ke ∈ (ProbComp.eval (E.keyGen n)).support)
    (hctLen : ∀ msg : List Bool, msg.length = n →
      ∀ c ∈ (ProbComp.eval (E.encrypt n ke msg)).support, c.length = n)
    {msg : List Bool} (hmsg : msg.length = n)
    {c₁ c₂ : List Bool}
    (hc₁ : c₁ ∈ (ProbComp.eval (E.encrypt n ke msg)).support)
    (hc₂ : c₂ ∈ (ProbComp.eval (E.encrypt n ke msg)).support) :
    c₁ = c₂ := by
  -- Pick one representative ciphertext per `n`-bit plaintext; correctness makes this map
  -- injective on the finite type `BitString n`, hence surjective.
  let chooseCt (v : BitString n) : List Bool :=
    (ProbComp.eval (E.encrypt n ke (List.ofFn v))).support_nonempty.some
  have hchooseMem (v : BitString n) :=
    (ProbComp.eval (E.encrypt n ke (List.ofFn v))).support_nonempty.some_mem
  have hchooseLen (v : BitString n) : (chooseCt v).length = n :=
    hctLen (List.ofFn v) List.length_ofFn (chooseCt v) (hchooseMem v)
  have hgInj : Function.Injective (fun v => BitString.ofList n (chooseCt v)) := fun v₁ v₂ hgv => by
    have hctEq := BitString.ofList_injOn _ (hchooseLen v₁) (hchooseLen v₂) hgv
    exact List.ofFn_injective
      (E.eq_of_mem_support_encrypt hke List.length_ofFn List.length_ofFn
        (hchooseMem v₁) (hchooseMem v₂) hctEq)
  -- Surjectivity forces every supported ciphertext of `msg` to equal the representative of `msg`.
  have huniq (c : List Bool) (hc : c ∈ (ProbComp.eval (E.encrypt n ke msg)).support) :
      c = chooseCt (BitString.ofList n msg) := by
    obtain ⟨v, hv⟩ := Finite.injective_iff_surjective.mp hgInj (BitString.ofList n c)
    have hcv := BitString.ofList_injOn _ (hchooseLen v) (hctLen msg hmsg c hc) hv
    have hmsgEq := E.eq_of_mem_support_encrypt hke List.length_ofFn hmsg (hchooseMem v) hc hcv
    rw [← hmsgEq, BitString.ofList_ofFn, hcv]
  rw [huniq c₁ hc₁, huniq c₂ hc₂]

/-- Under zero ciphertext expansion (`E.CiphertextLength n n`), encryption of any `n`-bit plaintext
`msg` under any supported key `ke` evaluates to a point mass `PMF.pure c₀` ([BonehShoup2023],
Section 5.8, Exercise 5.10(a), printed p. 211). -/
theorem exists_eval_encrypt_eq_pure_of_ciphertext_length_eq (E : SymmetricCipher) {n : ℕ}
    (hctLen : E.CiphertextLength n n) {ke : List Bool}
    (hke : ke ∈ (ProbComp.eval (E.keyGen n)).support) {msg : List Bool} (hmsg : msg.length = n) :
    ∃ c₀, ProbComp.eval (E.encrypt n ke msg) = PMF.pure c₀ := by
  obtain ⟨c₀, hc₀⟩ := (ProbComp.eval (E.encrypt n ke msg)).support_nonempty
  refine ⟨c₀, ?_⟩
  simpa [PMF.map_id] using (PMF.map_eq_pure_iff (f := id) (b := c₀)).mpr fun c hc =>
    E.encrypt_eq_of_ciphertext_length_eq hke (hctLen ke hke) hmsg hc hc₀

private theorem eval_cpaGame_detCPAAdversary_false (E : SymmetricCipher) (ctBound : ℕ → ℕ)
    (n : ℕ)
    (hdet : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∃ c, ProbComp.eval (E.encrypt n k (List.replicate n false)) = PMF.pure c) :
    ProbComp.eval (E.cpaGame (detCPAAdversary ctBound) false n) = PMF.pure true := by
  simp only [cpaGame, symmetricCPAGameOn, detCPAAdversary, runWith_norm, pmf_norm]
  refine PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
  obtain ⟨c, hc⟩ := hdet k hk
  simp [symmetricCPAReplyOn, hc]

private theorem eval_cpaGame_detCPAAdversary_true (E : SymmetricCipher) (ctBound : ℕ → ℕ) {n : ℕ}
    (hn : 1 ≤ n) (hctLen : E.CiphertextLengthLE n (ctBound n)) :
    ProbComp.eval (E.cpaGame (detCPAAdversary ctBound) true n) = PMF.pure false := by
  simp only [cpaGame, symmetricCPAGameOn, detCPAAdversary, runWith_norm, pmf_norm]
  have hneMsg : List.replicate n true ≠ List.replicate n false := fun h =>
    Bool.false_ne_true.symm
      (List.mem_replicate.mp (h ▸ List.mem_replicate.mpr ⟨Nat.ne_of_gt hn, rfl⟩)).2
  refine PMF.bind_eq_pure_of_forall_mem_support fun ke hke => ?_
  simp only [symmetricCPAReplyOn_encProd, List.length_replicate, beq_self_eq_true,
    Bool.and_self, ↓reduceIte]
  refine PMF.bind_eq_pure_of_forall_mem_support fun c₁ hc₁ => ?_
  have hc₁Len := hctLen ke hke (List.replicate n true) List.length_replicate c₁ hc₁
  refine PMF.bind_eq_pure_of_forall_mem_support fun c₂ hc₂ => ?_
  have hc₂Len := hctLen ke hke (List.replicate n false) List.length_replicate c₂ hc₂
  have hne : c₁ ≠ c₂ := fun hEq => hneMsg
    (E.eq_of_mem_support_encrypt hke List.length_replicate List.length_replicate hc₁ hc₂ hEq)
  simp [List.take_of_length_le hc₁Len, List.take_of_length_le hc₂Len, beq_eq_false_iff_ne.mpr hne]

/-- At any security parameter `1 ≤ n` where `ctBound n` bounds ciphertext lengths on `n`-bit
messages and `E.encrypt n k (0^n)` is deterministic under every supported key `k`,
`detCPAAdversary ctBound` achieves CPA advantage `1`
([BonehShoup2023], Section 5.3, Example 5.1, printed p. 182). -/
theorem advantage_cpaGame_detCPAAdversary (E : SymmetricCipher) (ctBound : ℕ → ℕ) {n : ℕ}
    (hn : 1 ≤ n) (hctLen : E.CiphertextLengthLE n (ctBound n))
    (hdet : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∃ c, ProbComp.eval (E.encrypt n k (List.replicate n false)) = PMF.pure c) :
    Game.advantage (ProbComp.eval (E.cpaGame (detCPAAdversary ctBound) false n))
      (ProbComp.eval (E.cpaGame (detCPAAdversary ctBound) true n)) = 1 := by
  rw [eval_cpaGame_detCPAAdversary_false E ctBound n hdet,
    eval_cpaGame_detCPAAdversary_true E ctBound hn hctLen, Game.advantage]
  simp [Game.succProbability]

/-- **No deterministic symmetric cipher is CPA-secure** ([BonehShoup2023], Section 5.3, Example 5.1,
printed p. 182): if from some security parameter `n₀` onward, `E.encrypt n k (0^n)` is a point mass
for every key `k` in the support of `E.keyGen n`, then `E` cannot satisfy `INDCPA`. -/
theorem not_indcpa_of_deterministic (E : SymmetricCipher) (n₀ : ℕ)
    (hdet : ∀ n, n₀ ≤ n → ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∃ c, ProbComp.eval (E.encrypt n k (List.replicate n false)) = PMF.pure c) :
    ¬ E.INDCPA := by
  intro hcpa
  obtain ⟨ctBound, hpoly, hctLen⟩ := E.exists_ciphertext_length_bound_of_length_eq
  have hneg := (hcpa (detCPAAdversary ctBound) (isOraclePPT_detCPAAdversary hpoly)).shift
    (max n₀ 1)
  have hcongr : Negligible (fun _ : ℕ => (1 : ℝ≥0)) :=
    hneg.congr fun n =>
      advantage_cpaGame_detCPAAdversary E ctBound (by lia) (hctLen _) (hdet _ (by lia))
  exact not_negligible_const one_ne_zero hcongr

/-- **No zero-expansion symmetric cipher is CPA-secure** ([BonehShoup2023], Section 5.8,
Exercise 5.10(a), printed p. 211): if for every security parameter `n`, every supported key `ke`,
and every `n`-bit message `msg`, every supported ciphertext of `msg` has length `n`, then `E`
cannot satisfy `INDCPA` (proved via Example 5.1's deterministic-cipher attack
`not_indcpa_of_deterministic`). -/
theorem not_indcpa_of_ciphertext_length_eq (E : SymmetricCipher)
    (hctLen : ∀ n, E.CiphertextLength n n) :
    ¬ E.INDCPA :=
  E.not_indcpa_of_deterministic 0 fun n _ _ hke =>
    E.exists_eval_encrypt_eq_pure_of_ciphertext_length_eq (hctLen n) hke List.length_replicate

end SymmetricCipher

end Cslib.Crypto
