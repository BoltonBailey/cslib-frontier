/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated.IntegrityAndCCA
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid
public import CslibFrontier.Crypto.Computational.MAC
public import CslibFrontier.Crypto.Computational.WordSignature
public import CslibFrontier.Crypto.Game.MultiUser
public import CslibFrontier.Crypto.Game.MultiUser.Forgery
public import CslibFrontier.Crypto.Game.MultiUser.Sample
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.RealizePPT

/-!
# Canonical Multi-User Security Instantiations

This module instantiates the generic multi-user hybrid and guessing reduction engines
(`CslibFrontier.Crypto.Game.MultiUser`, `CslibFrontier.Crypto.Game.MultiUser.Sample`, and
`CslibFrontier.Crypto.Game.MultiUser.Forgery`) across canonical cryptographic primitives without
duplicating hybrid or guessing proofs:

1. **`IND-CPA-MU` (`SymmetricCipher`)**: Lifts `SymmetricCipher.cpaGame` directly via
   `muOracleGame`, providing `cpaMUGame`, `INDCPAMU`, certified hybrid reduction
   `cpaMUToSingleHybrid` (`isOraclePPT_cpaMUToSingleHybrid`), concrete `≤ users n * single` bounds
   in `ℝ≥0`, dyadic strict-PPT bounds, and `SymmetricCipher.INDCPA.indcpaMU`.
2. **`INT-CTXT-MU` and `AE-MU` (`SymmetricCipher`)**: Lifts `SymmetricCipher.ciGame` via
   `MUForgeSpec` (`ciForgeSpec`), proving exact single-user equivalence
   (`eval_singleForgeGame_ciForgeSpec`), `ciMUGame`, `CiphertextIntegrityMU`, certified guessing
   reduction `ciMUToSingle` (`isOraclePPT_ciMUToSingle`), concrete `ℝ≥0` guessing bounds,
   `CiphertextIntegrity.ciphertextIntegrityMU`, `AuthenticatedEncryptionMU`, and
   `AuthenticatedEncryption.authenticatedEncryptionMU`.
3. **`EUF-CMA-MU` and `SUF-CMA-MU` (`WordSignatureScheme`, `SignatureScheme`, `MACScheme`)**:
   Instantiates `MUForgeSpec` for unrestricted and fixed-length digital signatures and for strong
   and fresh-message MACs, providing concrete `≤ users n * single` bounds in `ℝ≥0`, explicit strict
   oracle-PPT guessing reduction certificates, and asymptotic single-implies-MU theorems.
4. **`KEM-MU` (`Encryption.KEMINDCPA`)**: Lifts `Encryption.kemRealGame` and
   `Encryption.kemIdealGame` directly via `muSampleGame` (`MultiUser.Sample`), providing
   `kemMURealGame`, `kemMUIdealGame`, `KEMINDCPAMU`, certified PPT hybrid reduction
   `kemMUToSingleHybrid`, concrete `ℝ≥0` bounds, and `Encryption.KEMINDCPA.kemINDCPAMU`.

Scope for the `SymmetricCipher` multi-user notions (`INDCPAMU`, `CiphertextIntegrityMU`,
`AuthenticatedEncryptionMU`): plain `SymmetricCipher` authenticated encryption (`AE`, with no
associated data and no nonce; cf. `NonceCipher.AEAD` for nonce-based AEAD with associated data),
fixed `n`-bit plaintexts, a single global CPA challenge bit shared across users, single-attempt
ciphertext integrity without a decryption or verification oracle, and independent keys with no key
corruptions.

For multi-key PRF security and its connection to `muOracleGame`
(`eval_prfPolyMultiRealGame_eq_muOracleGame`), see
`CslibFrontier.Crypto.Computational.PseudorandomFunction.MultiKey`. For the tight multi-user
Encrypt-then-MAC AE composition theorem (with no extra `users n` loss between `MU` components
and `MU` Encrypt-then-MAC), see `CslibFrontier.Crypto.Game.MultiUser.EncryptThenMAC`.

## Main definitions

* `Cslib.Crypto.SymmetricCipher.cpaMUGame`, `INDCPAMU`, `cpaMUToSingleHybrid`: multi-user
  symmetric IND-CPA experiment, predicate, and hybrid reduction.
* `Cslib.Crypto.SymmetricCipher.ciForgeSpec`, `ciMUGame`, `CiphertextIntegrityMU`, `ciMUToSingle`,
  `AuthenticatedEncryptionMU`: multi-user ciphertext integrity and authenticated encryption.
* `Cslib.Crypto.WordSignatureScheme.eufForgeSpec`, `eufCmaMUGame`, `EUFCMAMU`, `eufMUToSingle`:
  multi-user EUF-CMA for unrestricted-message digital signatures.
* `Cslib.Crypto.SignatureScheme.eufForgeSpec`, `eufCmaMUGame`, `EUFCMAMU`, `eufMUToSingle`:
  multi-user EUF-CMA for `n`-bit digital signatures.
* `Cslib.Crypto.MACScheme.sufForgeSpec`, `sufCmaMUGame`, `SUFCMAMU`, `sufMUToSingle`,
  `eufForgeSpec`, `eufCmaMUGame`, `EUFCMAMU`, `eufMUToSingle`: multi-user SUF-CMA and EUF-CMA for
  symmetric MACs.
* `Cslib.Crypto.Encryption.kemRealChallenge`, `kemIdealChallenge`, `kemMURealGame`,
  `kemMUIdealGame`, `KEMINDCPAMU`, `kemMUToSingleHybrid`: multi-user KEM IND-CPA experiment,
  predicate, and hybrid reduction.

## Main results

* `Cslib.Crypto.SymmetricCipher.isOraclePPT_cpaMUToSingleHybrid`,
  `Cslib.Crypto.SymmetricCipher.advantage_cpaMUGame_le_mul_unif`,
  `Cslib.Crypto.SymmetricCipher.INDCPA.indcpaMU`.
* `Cslib.Crypto.SymmetricCipher.isOraclePPT_ciMUToSingle`,
  `Cslib.Crypto.SymmetricCipher.succProbability_ciMUGame_le_mul_unif`,
  `Cslib.Crypto.SymmetricCipher.CiphertextIntegrity.ciphertextIntegrityMU`,
  `Cslib.Crypto.SymmetricCipher.AuthenticatedEncryption.authenticatedEncryptionMU`.
* `Cslib.Crypto.WordSignatureScheme.isOraclePPT_eufMUToSingle`,
  `Cslib.Crypto.WordSignatureScheme.succProbability_eufCmaMUGame_le_mul_unif`,
  `Cslib.Crypto.WordSignatureScheme.EUFCMA.eufCmaMU`.
* `Cslib.Crypto.SignatureScheme.isOraclePPT_eufMUToSingle`,
  `Cslib.Crypto.SignatureScheme.succProbability_eufCmaMUGame_le_mul_unif`,
  `Cslib.Crypto.SignatureScheme.EUFCMA.eufCmaMU`.
* `Cslib.Crypto.MACScheme.isOraclePPT_sufMUToSingle`,
  `Cslib.Crypto.MACScheme.succProbability_sufCmaMUGame_le_mul_unif`,
  `Cslib.Crypto.MACScheme.SUFCMA.sufCmaMU`,
  `Cslib.Crypto.MACScheme.isOraclePPT_eufMUToSingle`,
  `Cslib.Crypto.MACScheme.succProbability_eufCmaMUGame_le_mul_unif`,
  `Cslib.Crypto.MACScheme.EUFCMA.eufCmaMU`.
* `Cslib.Crypto.Encryption.isPPT_kemMUToSingleHybrid`,
  `Cslib.Crypto.Encryption.advantage_kemMUGame_le_mul_unif`,
  `Cslib.Crypto.Encryption.KEMINDCPA.kemINDCPAMU`.
-/

public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped BigOperators NNReal

/-! ### 1. Multi-User Symmetric `IND-CPA-MU`, `INT-CTXT-MU`, and `AE-MU` -/

namespace SymmetricCipher

/-- The `n`-bit challenge-pair admissibility predicate of `SymmetricCipher.cpaGame`. -/
@[expose] def cpaPairValid (n : ℕ) (m₀ m₁ : List Bool) : Bool :=
  (m₀.length == n) && (m₁.length == n)

/-- Single-user left-or-right CPA oracle of `E` at security parameter `n`, key `k`, and challenge
bit `bit`. -/
@[expose] noncomputable def cpaOracle (E : SymmetricCipher) (bit : Bool) (n : ℕ) (k : List Bool)
    (req : Unit × List Bool) : ProbComp (List Bool) :=
  symmetricCPAReplyOn cpaPairValid E.encrypt n k bit req

/-- Multi-user adaptive symmetric IND-CPA experiment with `users n` independent keys, defined by
lifting `E.cpaOracle bit` through the generic `muOracleGame` combinator. -/
@[expose] noncomputable def cpaMUGame (E : SymmetricCipher) (users : ℕ → ℕ)
    (adversary : OracleDistinguisher) (bit : Bool) (n : ℕ) : Experiment :=
  muOracleGame users E.keyGen (E.cpaOracle bit) adversary n

/-- Multi-user adaptive chosen-plaintext security (`IND-CPA-MU`) for a symmetric cipher with
`users n` independent users. This single-port unary-framed multi-user notion is novel to this
library and is implied by standard single-user `SymmetricCipher.INDCPA` for every unary
polynomial-time user schedule via `SymmetricCipher.INDCPA.indcpaMU`. -/
@[expose] def INDCPAMU (E : SymmetricCipher) (users : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (E.cpaMUGame users adversary false n))
    (fun adversary n => ProbComp.eval (E.cpaMUGame users adversary true n))
    (IsOraclePPT encBool)

/-- Generic single-user hybrid distinguisher for `IND-CPA-MU`, instantiated directly from
`muToSingleUserHybrid`. -/
@[expose] noncomputable def cpaMUToSingleHybrid (E : SymmetricCipher) (users : ℕ → ℕ)
    (sampleSlot : ℕ → ProbComp ℕ) (replyBound : ℕ → List Bool → ℕ)
    (adversary : OracleDistinguisher) : OracleDistinguisher :=
  muToSingleUserHybrid users sampleSlot E.keyGen E.keyGen (E.cpaOracle false) (E.cpaOracle true)
    replyBound adversary

private theorem isPPTOn_cpaOracle (E : SymmetricCipher) (bit : Bool) :
    IsPPTOn (encMUOracleInput (encFinEnum Unit)) encBits
      (fun p => E.cpaOracle bit p.1 p.2.1 p.2.2) := by
  cases bit <;> realize_ppt [cpaOracle, symmetricCPAReplyOn, cpaPairValid]

/-- Explicit strict oracle-PPT efficiency certificate for `cpaMUToSingleHybrid`. -/
theorem isOraclePPT_cpaMUToSingleHybrid (E : SymmetricCipher) {users : ℕ → ℕ}
    {sampleSlot : ℕ → ProbComp ℕ} {replyBound : ℕ → List Bool → ℕ}
    {adversary : OracleDistinguisher}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hsampleSlot : IsPPTOn encUnary encUnary sampleSlot)
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × List Bool => replyBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hadversary : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (E.cpaMUToSingleHybrid users sampleSlot replyBound adversary) :=
  isOraclePPT_muToSingleUserHybrid (encOp := encFinEnum Unit) husers hsampleSlot E.keyGen_ppt
    E.keyGen_ppt (E.isPPTOn_cpaOracle false) (E.isPPTOn_cpaOracle true) hreplyBound hadversary

private theorem cpaOracle_reply_length_le (E : SymmetricCipher) {replyBound : ℕ → List Bool → ℕ}
    {n : ℕ}
    (hbound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, ∀ msg, msg.length = n →
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k msg)).support,
        ∀ w, ct.length ≤ replyBound n w) (b : Bool) :
    ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, ∀ req : Unit × List Bool,
      ∀ r ∈ (ProbComp.eval (E.cpaOracle b n k req)).support, r.length ≤ replyBound n req.2 := by
  intro k hk req r hr
  simp only [cpaOracle, symmetricCPAReplyOn] at hr
  by_cases hv : cpaPairValid n (undelimit req.2) (dropDelimited req.2) = true
  · simp only [hv, ↓reduceIte] at hr
    simp only [cpaPairValid, Bool.and_eq_true, beq_iff_eq] at hv
    cases b
    · exact hbound k hk _ hv.1 r hr req.2
    · exact hbound k hk _ hv.2 r hr req.2
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure,
      PMF.mem_support_pure_iff] at hr
    subst hr
    exact Nat.zero_le _

/-- Concrete `ℝ≥0` `IND-CPA-MU` hybrid bound with exact factor `users n` using uniform slot
sampling (`muUniformSlot`), whenever `replyBound` bounds ciphertexts on `n`-bit messages under
supported keys. -/
theorem advantage_cpaMUGame_le_mul_unif (E : SymmetricCipher) (users : ℕ → ℕ)
    (replyBound : ℕ → List Bool → ℕ) (adversary : OracleDistinguisher) (n : ℕ)
    (hbound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, ∀ msg, msg.length = n →
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k msg)).support,
        ∀ w, ct.length ≤ replyBound n w) :
    Game.advantage
        (ProbComp.eval (E.cpaMUGame users adversary false n))
        (ProbComp.eval (E.cpaMUGame users adversary true n)) ≤
      (users n : ℝ≥0) *
        Game.advantage
          (ProbComp.eval (E.cpaGame
            (E.cpaMUToSingleHybrid users (muUniformSlot users) replyBound adversary) false n))
          (ProbComp.eval (E.cpaGame
            (E.cpaMUToSingleHybrid users (muUniformSlot users) replyBound adversary) true n)) :=
  advantage_muOracleGame_le_mul_unif users E.keyGen E.keyGen (E.cpaOracle false)
    (E.cpaOracle true) replyBound adversary n
    (E.cpaOracle_reply_length_le hbound false) (E.cpaOracle_reply_length_le hbound true)

/-- Concrete `ℝ≥0` `IND-CPA-MU` hybrid bound for the strict fair-coin oracle-PPT dyadic reduction
(`muDyadicSlot`), with factor at most `2 * users n`. -/
theorem advantage_cpaMUGame_le_two_mul_dyadic (E : SymmetricCipher) (users : ℕ → ℕ)
    (replyBound : ℕ → List Bool → ℕ) (adversary : OracleDistinguisher) (n : ℕ)
    (hbound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, ∀ msg, msg.length = n →
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k msg)).support,
        ∀ w, ct.length ≤ replyBound n w) :
    Game.advantage
        (ProbComp.eval (E.cpaMUGame users adversary false n))
        (ProbComp.eval (E.cpaMUGame users adversary true n)) ≤
      ((2 * users n : ℕ) : ℝ≥0) *
        Game.advantage
          (ProbComp.eval (E.cpaGame
            (E.cpaMUToSingleHybrid users (muDyadicSlot users) replyBound adversary) false n))
          (ProbComp.eval (E.cpaGame
            (E.cpaMUToSingleHybrid users (muDyadicSlot users) replyBound adversary) true n)) :=
  advantage_muOracleGame_le_two_mul_dyadic users E.keyGen E.keyGen (E.cpaOracle false)
    (E.cpaOracle true) replyBound adversary n
    (E.cpaOracle_reply_length_le hbound false) (E.cpaOracle_reply_length_le hbound true)

/-- **Asymptotic `IND-CPA-MU` security**: single-user `INDCPA` implies `INDCPAMU users` for any
unary polynomial-time user count `users : ℕ → ℕ`, via the generic multi-user hybrid engine. -/
theorem INDCPA.indcpaMU {E : SymmetricCipher} (h : E.INDCPA) {users : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary) :
    E.INDCPAMU users :=
  indistinguishable_muOracleGame (encOp := encFinEnum Unit) husers E.keyGen_ppt E.keyGen_ppt
    (E.isPPTOn_cpaOracle false) (E.isPPTOn_cpaOracle true) h

/-! #### Multi-User Ciphertext Integrity (`INT-CTXT-MU`) and Authenticated Encryption (`AE-MU`) -/

/-- `MUForgeSpec` packaging the single-user ciphertext-integrity game `E.ciGame`. -/
@[expose] noncomputable def ciForgeSpec (E : SymmetricCipher) :
    MUForgeSpec (List Bool) (List Bool) where
  keyGen n := (fun k => ([], k)) <$> E.keyGen n
  exposePK := false
  oracleStep n k msg :=
    if msg.length == n then (fun ct => (ct, some ct)) <$> E.encrypt n k msg
    else pure ([], none)
  wins n _ k log ct := !log.contains ct && (E.decrypt n k ct).isSome

/-- `E.ciForgeSpec.singleForgeGame` has the exact distribution of `E.ciGame`. -/
theorem eval_singleForgeGame_ciForgeSpec (E : SymmetricCipher) (adversary : CIAdversary) (n : ℕ) :
    ProbComp.eval (E.ciForgeSpec.singleForgeGame adversary n) =
      ProbComp.eval (E.ciGame adversary n) := by
  simp only [MUForgeSpec.singleForgeGame, ciForgeSpec, ciGame, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  congr 1 with k : 1
  change (ProbComp.eval (((adversary n []).runState _).run [])).bind _ =
    (ProbComp.eval (((adversary n []).runState (E.ciEncryptionOracle n k)).run [])).bind _
  simp only [ProbOracleComp.eval_runState]
  congr 2 with req log : 2
  simp only [MUForgeSpec.singleForgeOracle, ciEncryptionOracle]
  split_ifs with hlen <;> simp

/-- Multi-user ciphertext-integrity (`INT-CTXT-MU`) experiment with `users n` independent keys:
each user has an independent secret key, queries are framed as `encMultiKeyRequest (u, msg)`, and
the adversary wins by outputting `(target, ct)` with `target < users n` such that `ct` was never
returned on slot `target` and decrypts without rejection under user `target`'s key. -/
@[expose] noncomputable def ciMUGame (E : SymmetricCipher) (users : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × List Bool)) (n : ℕ) : Experiment :=
  E.ciForgeSpec.muForgeGame users adversary n

/-- Multi-user ciphertext integrity (`INT-CTXT-MU`) for a symmetric cipher with `users n`
independent users. -/
@[expose] def CiphertextIntegrityMU (E : SymmetricCipher) (users : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (E.ciMUGame users adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encProd encUnary encBits))

/-- Generic single-user guessing reduction for `INT-CTXT-MU`, instantiated directly from
`MUForgeSpec.muForgeToSingle`. -/
@[expose] noncomputable def ciMUToSingle (E : SymmetricCipher) (users : ℕ → ℕ)
    (sampleSlot : ℕ → ProbComp ℕ) (replyBound : ℕ → List Bool → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × List Bool)) : CIAdversary :=
  E.ciForgeSpec.muForgeToSingle users sampleSlot replyBound [] adversary

private theorem isPPTOn_ciForgeSpec_keyGen (E : SymmetricCipher) :
    IsPPTOn encUnary (encProd encBits encBits) E.ciForgeSpec.keyGen := by
  realize_ppt [ciForgeSpec]

private theorem isPPTOn_ciForgeSpec_oracleReply (E : SymmetricCipher) :
    IsPPTOn encMUForgeOracleInput encBits
      (fun p => Prod.fst <$> E.ciForgeSpec.oracleStep p.1 p.2.1 p.2.2) := by
  have heq : (fun p : ℕ × List Bool × List Bool =>
      Prod.fst <$> E.ciForgeSpec.oracleStep p.1 p.2.1 p.2.2) =
      fun p => if p.2.2.length == p.1 then E.encrypt p.1 p.2.1 p.2.2 else pure [] := by
    funext ⟨n, k, msg⟩
    simp only [ciForgeSpec]
    split_ifs <;> simp [Functor.map_map]
  rw [heq]
  realize_ppt

/-- Explicit strict oracle-PPT efficiency certificate for `ciMUToSingle`. -/
theorem isOraclePPT_ciMUToSingle (E : SymmetricCipher) {users : ℕ → ℕ}
    {sampleSlot : ℕ → ProbComp ℕ} {replyBound : ℕ → List Bool → ℕ}
    {adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × List Bool)}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hsampleSlot : IsPPTOn encUnary encUnary sampleSlot)
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × List Bool => replyBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hadversary : IsOraclePPT (encProd encUnary encBits) adversary) :
    IsOraclePPT encBits (E.ciMUToSingle users sampleSlot replyBound adversary) :=
  E.ciForgeSpec.isOraclePPT_muForgeToSingle [] husers hsampleSlot E.isPPTOn_ciForgeSpec_keyGen
    E.isPPTOn_ciForgeSpec_oracleReply hreplyBound hadversary

/-- Concrete `ℝ≥0` `INT-CTXT-MU` guessing bound with exact factor `users n`. -/
theorem succProbability_ciMUGame_le_mul_unif (E : SymmetricCipher) (users : ℕ → ℕ)
    (replyBound : ℕ → List Bool → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × List Bool)) (n : ℕ)
    (hbound : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support, ∀ msg, msg.length = n →
      ∀ ct ∈ (ProbComp.eval (E.encrypt n k msg)).support, ct.length ≤ replyBound n msg) :
    Game.succProbability (ProbComp.eval (E.ciMUGame users adversary n)) ≤
      (users n : ℝ≥0) *
        Game.succProbability (ProbComp.eval (E.ciGame
          (E.ciMUToSingle users (muUniformSlot users) replyBound adversary) n)) := by
  rw [← E.eval_singleForgeGame_ciForgeSpec]
  refine E.ciForgeSpec.succProbability_muForgeGame_le_mul_unif users replyBound [] adversary n ?_
  intro kp hkp payload step hstep
  simp only [ciForgeSpec, ProbComp.eval_map, PMF.mem_support_map_iff] at hkp
  obtain ⟨k, hk, rfl⟩ := hkp
  simp only [ciForgeSpec] at hstep
  split_ifs at hstep with hlen
  · simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hstep
    obtain ⟨ct, hct, rfl⟩ := hstep
    exact hbound k hk payload (beq_iff_eq.mp hlen) ct hct
  · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hstep
    subst hstep
    exact Nat.zero_le _

/-- **Asymptotic `INT-CTXT-MU` security**: single-user `CiphertextIntegrity` implies
`CiphertextIntegrityMU users` for any unary polynomial-time user count `users : ℕ → ℕ`. -/
theorem CiphertextIntegrity.ciphertextIntegrityMU {E : SymmetricCipher} (h : E.CiphertextIntegrity)
    {users : ℕ → ℕ} (husers : ComputableInPolyTime users encUnary encUnary) :
    E.CiphertextIntegrityMU users := by
  refine E.ciForgeSpec.muForgeSecure_of_single [] husers E.isPPTOn_ciForgeSpec_keyGen
    E.isPPTOn_ciForgeSpec_oracleReply ?_
  intro adversary hadversary
  simpa only [E.eval_singleForgeGame_ciForgeSpec] using h adversary hadversary

/-- Multi-user authenticated encryption (`AE-MU`) for a plain `SymmetricCipher` (no associated data
and no nonce; cf. `NonceCipher.AEAD`) with `users n` independent users: both `INDCPAMU users` and
`CiphertextIntegrityMU users`. -/
@[expose] def AuthenticatedEncryptionMU (E : SymmetricCipher) (users : ℕ → ℕ) : Prop :=
  E.INDCPAMU users ∧ E.CiphertextIntegrityMU users

/-- **Asymptotic `AE-MU` security**: single-user `AuthenticatedEncryption` implies
`AuthenticatedEncryptionMU users` for any unary polynomial-time user count `users : ℕ → ℕ`. -/
theorem AuthenticatedEncryption.authenticatedEncryptionMU {E : SymmetricCipher}
    (h : E.AuthenticatedEncryption) {users : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary) :
    E.AuthenticatedEncryptionMU users :=
  ⟨h.1.indcpaMU husers, h.2.ciphertextIntegrityMU husers⟩

end SymmetricCipher

/-! ### 2. Multi-User Digital Signatures (`EUF-CMA-MU`) -/

/-- Encoding of a multi-user pair forgery `(target, (msg, sigOrTag))`: unary target user index,
message bit word, and signature or MAC tag bit word. -/
abbrev encMUPairForgery : ℕ × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits encBits)

namespace WordSignatureScheme

/-- `MUForgeSpec` packaging the single-user unrestricted-message EUF-CMA experiment
`S.eufCmaGame`. -/
@[expose] def eufForgeSpec (S : WordSignatureScheme) :
    MUForgeSpec (List Bool × List Bool) (List Bool) where
  keyGen := S.keyGen
  exposePK := true
  oracleStep _ sk msg := (fun sig => (sig, some msg)) <$> S.sign sk msg
  wins _ pk _ log out := !log.contains out.1 && S.verify pk out.1 out.2

/-- `S.eufForgeSpec.singleForgeGame` has the exact distribution of `S.eufCmaGame`. -/
theorem eval_singleForgeGame_eufForgeSpec (S : WordSignatureScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (S.eufForgeSpec.singleForgeGame adversary n) =
      ProbComp.eval (S.eufCmaGame adversary n) := by
  simp only [MUForgeSpec.singleForgeGame, eufForgeSpec, eufCmaGame, ↓reduceIte,
    ProbComp.eval_bind]
  congr 1 with keys : 1
  change (ProbComp.eval (((adversary n keys.1).runState _).run [])).bind _ =
    (ProbComp.eval (((adversary n keys.1).runState (S.signingOracle keys.2)).run [])).bind _
  simp only [ProbOracleComp.eval_runState]
  congr 2 with req log : 2
  simp [MUForgeSpec.singleForgeOracle, signingOracle, SignatureScheme.signingOracleOf,
    SignatureScheme.signingOracleOn]

/-- Multi-user unrestricted-message EUF-CMA experiment with `users n` independent signers:
the adversary receives all `users n` public keys encoded via `encList encBits`, queries framed
signing requests `encMultiKeyRequest (u, msg)`, and wins by outputting `(target, (msg, sig))` with
`target < users n` where `msg` was never signed under slot `target` and `sig` verifies under
user `target`'s public key. -/
@[expose] def eufCmaMUGame (S : WordSignatureScheme) (users : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))) (n : ℕ) :
    Experiment :=
  S.eufForgeSpec.muForgeGame users adversary n

/-- Multi-user existential unforgeability under adaptive chosen-message attack (`EUF-CMA-MU`) for
a `WordSignatureScheme` with `users n` independent users. -/
@[expose] def EUFCMAMU (S : WordSignatureScheme) (users : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (S.eufCmaMUGame users adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encMUPairForgery)

/-- Generic single-user guessing reduction for `WordSignatureScheme` `EUF-CMA-MU`. -/
@[expose] def eufMUToSingle (S : WordSignatureScheme) (users : ℕ → ℕ)
    (sampleSlot : ℕ → ProbComp ℕ) (replyBound : ℕ → List Bool → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))) : Forger :=
  S.eufForgeSpec.muForgeToSingle users sampleSlot replyBound ([], []) adversary

private theorem isPPTOn_eufForgeSpec_oracleReply (S : WordSignatureScheme) :
    IsPPTOn encMUForgeOracleInput encBits
      (fun p => Prod.fst <$> S.eufForgeSpec.oracleStep p.1 p.2.1 p.2.2) := by
  have heq : (fun p : ℕ × List Bool × List Bool =>
      Prod.fst <$> S.eufForgeSpec.oracleStep p.1 p.2.1 p.2.2) =
      fun p => S.sign p.2.1 p.2.2 := by
    funext ⟨n, sk, msg⟩
    simp [eufForgeSpec, Functor.map_map]
  rw [heq]
  realize_ppt

/-- Explicit strict oracle-PPT efficiency certificate for `WordSignatureScheme.eufMUToSingle`. -/
theorem isOraclePPT_eufMUToSingle (S : WordSignatureScheme) {users : ℕ → ℕ}
    {sampleSlot : ℕ → ProbComp ℕ} {replyBound : ℕ → List Bool → ℕ}
    {adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hsampleSlot : IsPPTOn encUnary encUnary sampleSlot)
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × List Bool => replyBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hadversary : IsOraclePPT encMUPairForgery adversary) :
    IsOraclePPT (encProd encBits encBits)
      (S.eufMUToSingle users sampleSlot replyBound adversary) :=
  S.eufForgeSpec.isOraclePPT_muForgeToSingle ([], []) husers hsampleSlot S.keyGen_ppt
    S.isPPTOn_eufForgeSpec_oracleReply hreplyBound hadversary

/-- Concrete `ℝ≥0` `EUF-CMA-MU` guessing bound for `WordSignatureScheme` with exact factor
`users n`. -/
theorem succProbability_eufCmaMUGame_le_mul_unif (S : WordSignatureScheme) (users : ℕ → ℕ)
    (replyBound : ℕ → List Bool → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))) (n : ℕ)
    (hbound : ∀ kp ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg,
      ∀ sig ∈ (ProbComp.eval (S.sign kp.2 msg)).support, sig.length ≤ replyBound n msg) :
    Game.succProbability (ProbComp.eval (S.eufCmaMUGame users adversary n)) ≤
      (users n : ℝ≥0) *
        Game.succProbability (ProbComp.eval (S.eufCmaGame
          (S.eufMUToSingle users (muUniformSlot users) replyBound adversary) n)) := by
  rw [← S.eval_singleForgeGame_eufForgeSpec]
  refine S.eufForgeSpec.succProbability_muForgeGame_le_mul_unif users replyBound ([], [])
    adversary n ?_
  intro kp hkp msg step hstep
  simp only [eufForgeSpec, ProbComp.eval_map, PMF.mem_support_map_iff] at hstep
  obtain ⟨sig, hsig, rfl⟩ := hstep
  exact hbound kp hkp msg sig hsig

/-- **Asymptotic `EUF-CMA-MU` security (`WordSignatureScheme`)**: single-user `EUFCMA` implies
`EUFCMAMU users` for any unary polynomial-time user count `users : ℕ → ℕ`. -/
theorem EUFCMA.eufCmaMU {S : WordSignatureScheme} (h : S.EUFCMA) {users : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary) :
    S.EUFCMAMU users := by
  refine S.eufForgeSpec.muForgeSecure_of_single ([], []) husers S.keyGen_ppt
    S.isPPTOn_eufForgeSpec_oracleReply ?_
  intro adversary hadversary
  simpa only [S.eval_singleForgeGame_eufForgeSpec] using h adversary hadversary

end WordSignatureScheme

namespace SignatureScheme

/-- `MUForgeSpec` packaging the single-user `n`-bit EUF-CMA experiment `S.eufCmaGame`. -/
@[expose] def eufForgeSpec (S : SignatureScheme) :
    MUForgeSpec (List Bool × List Bool) (List Bool) where
  keyGen := S.keyGen
  exposePK := true
  oracleStep n sk msg :=
    if msg.length == n then (fun sig => (sig, some msg)) <$> S.sign sk msg
    else pure ([], none)
  wins n pk _ log out := (out.1.length == n) && !log.contains out.1 && S.verify pk out.1 out.2

/-- `S.eufForgeSpec.singleForgeGame` has the exact distribution of `S.eufCmaGame`. -/
theorem eval_singleForgeGame_eufForgeSpec (S : SignatureScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (S.eufForgeSpec.singleForgeGame adversary n) =
      ProbComp.eval (S.eufCmaGame adversary n) := by
  simp only [MUForgeSpec.singleForgeGame, eufForgeSpec, eufCmaGame, ↓reduceIte,
    ProbComp.eval_bind]
  congr 1 with keys : 1
  change (ProbComp.eval (((adversary n keys.1).runState _).run [])).bind _ =
    (ProbComp.eval (((adversary n keys.1).runState (S.signingOracle n keys.2)).run [])).bind _
  simp only [ProbOracleComp.eval_runState]
  congr 2 with req log : 2
  simp only [MUForgeSpec.singleForgeOracle, signingOracle, signingOracleOn]
  split_ifs with hlen <;> simp

/-- Multi-user `n`-bit EUF-CMA experiment with `users n` independent signers. -/
@[expose] def eufCmaMUGame (S : SignatureScheme) (users : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))) (n : ℕ) :
    Experiment :=
  S.eufForgeSpec.muForgeGame users adversary n

/-- Multi-user existential unforgeability under adaptive chosen-message attack (`EUF-CMA-MU`) for
a `SignatureScheme` with `users n` independent users. -/
@[expose] def EUFCMAMU (S : SignatureScheme) (users : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (S.eufCmaMUGame users adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encMUPairForgery)

/-- Generic single-user guessing reduction for `SignatureScheme` `EUF-CMA-MU`. -/
@[expose] def eufMUToSingle (S : SignatureScheme) (users : ℕ → ℕ)
    (sampleSlot : ℕ → ProbComp ℕ) (replyBound : ℕ → List Bool → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))) : Forger :=
  S.eufForgeSpec.muForgeToSingle users sampleSlot replyBound ([], []) adversary

private theorem isPPTOn_eufForgeSpec_oracleReply (S : SignatureScheme) :
    IsPPTOn encMUForgeOracleInput encBits
      (fun p => Prod.fst <$> S.eufForgeSpec.oracleStep p.1 p.2.1 p.2.2) := by
  have heq : (fun p : ℕ × List Bool × List Bool =>
      Prod.fst <$> S.eufForgeSpec.oracleStep p.1 p.2.1 p.2.2) =
      fun p => if p.2.2.length == p.1 then S.sign p.2.1 p.2.2 else pure [] := by
    funext ⟨n, sk, msg⟩
    simp only [eufForgeSpec]
    split_ifs <;> simp [Functor.map_map]
  rw [heq]
  realize_ppt

/-- Explicit strict oracle-PPT efficiency certificate for `SignatureScheme.eufMUToSingle`. -/
theorem isOraclePPT_eufMUToSingle (S : SignatureScheme) {users : ℕ → ℕ}
    {sampleSlot : ℕ → ProbComp ℕ} {replyBound : ℕ → List Bool → ℕ}
    {adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hsampleSlot : IsPPTOn encUnary encUnary sampleSlot)
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × List Bool => replyBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hadversary : IsOraclePPT encMUPairForgery adversary) :
    IsOraclePPT (encProd encBits encBits)
      (S.eufMUToSingle users sampleSlot replyBound adversary) :=
  S.eufForgeSpec.isOraclePPT_muForgeToSingle ([], []) husers hsampleSlot S.keyGen_ppt
    S.isPPTOn_eufForgeSpec_oracleReply hreplyBound hadversary

/-- Concrete `ℝ≥0` `EUF-CMA-MU` guessing bound for `SignatureScheme` with exact factor `users n`. -/
theorem succProbability_eufCmaMUGame_le_mul_unif (S : SignatureScheme) (users : ℕ → ℕ)
    (replyBound : ℕ → List Bool → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))) (n : ℕ)
    (hbound : ∀ kp ∈ (ProbComp.eval (S.keyGen n)).support, ∀ msg, msg.length = n →
      ∀ sig ∈ (ProbComp.eval (S.sign kp.2 msg)).support, sig.length ≤ replyBound n msg) :
    Game.succProbability (ProbComp.eval (S.eufCmaMUGame users adversary n)) ≤
      (users n : ℝ≥0) *
        Game.succProbability (ProbComp.eval (S.eufCmaGame
          (S.eufMUToSingle users (muUniformSlot users) replyBound adversary) n)) := by
  rw [← S.eval_singleForgeGame_eufForgeSpec]
  refine S.eufForgeSpec.succProbability_muForgeGame_le_mul_unif users replyBound ([], [])
    adversary n ?_
  intro kp hkp msg step hstep
  simp only [eufForgeSpec] at hstep
  split_ifs at hstep with hlen
  · simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hstep
    obtain ⟨sig, hsig, rfl⟩ := hstep
    exact hbound kp hkp msg (beq_iff_eq.mp hlen) sig hsig
  · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hstep
    subst hstep
    exact Nat.zero_le _

/-- **Asymptotic `EUF-CMA-MU` security (`SignatureScheme`)**: single-user `EUFCMA` implies
`EUFCMAMU users` for any unary polynomial-time user count `users : ℕ → ℕ`. -/
theorem EUFCMA.eufCmaMU {S : SignatureScheme} (h : S.EUFCMA) {users : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary) :
    S.EUFCMAMU users := by
  refine S.eufForgeSpec.muForgeSecure_of_single ([], []) husers S.keyGen_ppt
    S.isPPTOn_eufForgeSpec_oracleReply ?_
  intro adversary hadversary
  simpa only [S.eval_singleForgeGame_eufForgeSpec] using h adversary hadversary

end SignatureScheme

/-! ### 3. Multi-User MAC Unforgeability (`SUF-CMA-MU` and `EUF-CMA-MU`) -/

namespace MACScheme

/-- `MUForgeSpec` packaging the single-user strong (fresh-pair) MAC experiment `M.sufCmaGame`. -/
@[expose] noncomputable def sufForgeSpec (M : MACScheme) :
    MUForgeSpec (List Bool × List Bool) (List Bool × List Bool) where
  keyGen n := (fun sk => ([], sk)) <$> M.keyGen n
  exposePK := false
  oracleStep n sk msg :=
    if msg.length == M.msgLen n then (fun tag => (tag, some (msg, tag))) <$> M.sign sk msg
    else pure ([], none)
  wins n _ sk log out :=
    (out.1.length == M.msgLen n) && !log.contains out && M.verify sk out.1 out.2

/-- `M.sufForgeSpec.singleForgeGame` has the exact distribution of `M.sufCmaGame`. -/
theorem eval_singleForgeGame_sufForgeSpec (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.sufForgeSpec.singleForgeGame adversary n) =
      ProbComp.eval (M.sufCmaGame adversary n) := by
  simp only [MUForgeSpec.singleForgeGame, sufForgeSpec, sufCmaGame, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  congr 1 with sk : 1
  change (ProbComp.eval (((adversary n []).runState _).run [])).bind _ =
    (ProbComp.eval (((adversary n []).runState (M.signingPairOracle n sk)).run [])).bind _
  simp only [ProbOracleComp.eval_runState]
  congr 2 with req log : 2
  simp only [MUForgeSpec.singleForgeOracle, signingPairOracle, signingPairOracleOn]
  split_ifs with hlen <;> simp

/-- Multi-user strong MAC unforgeability (`SUF-CMA-MU`) experiment with `users n` independent
keys. -/
@[expose] noncomputable def sufCmaMUGame (M : MACScheme) (users : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))) (n : ℕ) :
    Experiment :=
  M.sufForgeSpec.muForgeGame users adversary n

/-- Multi-user strong existential unforgeability (`SUF-CMA-MU`) for a symmetric MAC with `users n`
independent users. This single-port unary-framed multi-user notion is novel to this library and is
implied by standard single-user `MACScheme.SUFCMA` for every unary polynomial-time user schedule
via `MACScheme.SUFCMA.sufCmaMU`. -/
@[expose] def SUFCMAMU (M : MACScheme) (users : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.sufCmaMUGame users adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encMUPairForgery)

/-- Generic single-user guessing reduction for `MACScheme` `SUF-CMA-MU`. -/
@[expose] noncomputable def sufMUToSingle (M : MACScheme) (users : ℕ → ℕ)
    (sampleSlot : ℕ → ProbComp ℕ) (replyBound : ℕ → List Bool → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))) : Forger :=
  M.sufForgeSpec.muForgeToSingle users sampleSlot replyBound ([], []) adversary

private theorem isPPTOn_sufForgeSpec_keyGen (M : MACScheme) :
    IsPPTOn encUnary (encProd encBits encBits) M.sufForgeSpec.keyGen := by
  realize_ppt [sufForgeSpec]

private theorem isPPTOn_sufForgeSpec_oracleReply (M : MACScheme) :
    IsPPTOn encMUForgeOracleInput encBits
      (fun p => Prod.fst <$> M.sufForgeSpec.oracleStep p.1 p.2.1 p.2.2) := by
  have heq : (fun p : ℕ × List Bool × List Bool =>
      Prod.fst <$> M.sufForgeSpec.oracleStep p.1 p.2.1 p.2.2) =
      fun p => if p.2.2.length == M.msgLen p.1 then M.sign p.2.1 p.2.2 else pure [] := by
    funext ⟨n, sk, msg⟩
    simp only [sufForgeSpec]
    split_ifs <;> simp [Functor.map_map]
  rw [heq]
  realize_ppt

/-- Explicit strict oracle-PPT efficiency certificate for `MACScheme.sufMUToSingle`. -/
theorem isOraclePPT_sufMUToSingle (M : MACScheme) {users : ℕ → ℕ}
    {sampleSlot : ℕ → ProbComp ℕ} {replyBound : ℕ → List Bool → ℕ}
    {adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hsampleSlot : IsPPTOn encUnary encUnary sampleSlot)
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × List Bool => replyBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hadversary : IsOraclePPT encMUPairForgery adversary) :
    IsOraclePPT (encProd encBits encBits)
      (M.sufMUToSingle users sampleSlot replyBound adversary) :=
  M.sufForgeSpec.isOraclePPT_muForgeToSingle ([], []) husers hsampleSlot
    M.isPPTOn_sufForgeSpec_keyGen M.isPPTOn_sufForgeSpec_oracleReply hreplyBound hadversary

/-- Concrete `ℝ≥0` `SUF-CMA-MU` guessing bound for `MACScheme` with exact factor `users n`. -/
theorem succProbability_sufCmaMUGame_le_mul_unif (M : MACScheme) (users : ℕ → ℕ)
    (replyBound : ℕ → List Bool → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))) (n : ℕ)
    (hbound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ replyBound n msg) :
    Game.succProbability (ProbComp.eval (M.sufCmaMUGame users adversary n)) ≤
      (users n : ℝ≥0) *
        Game.succProbability (ProbComp.eval (M.sufCmaGame
          (M.sufMUToSingle users (muUniformSlot users) replyBound adversary) n)) := by
  rw [← M.eval_singleForgeGame_sufForgeSpec]
  refine M.sufForgeSpec.succProbability_muForgeGame_le_mul_unif users replyBound ([], [])
    adversary n ?_
  intro kp hkp msg step hstep
  simp only [sufForgeSpec, ProbComp.eval_map, PMF.mem_support_map_iff] at hkp
  obtain ⟨sk, hsk, rfl⟩ := hkp
  simp only [sufForgeSpec] at hstep
  split_ifs at hstep with hlen
  · simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hstep
    obtain ⟨tag, htag, rfl⟩ := hstep
    exact hbound sk hsk msg (beq_iff_eq.mp hlen) tag htag
  · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hstep
    subst hstep
    exact Nat.zero_le _

/-- **Asymptotic `SUF-CMA-MU` security (`MACScheme`)**: single-user `SUFCMA` implies
`SUFCMAMU users` for any unary polynomial-time user count `users : ℕ → ℕ`. -/
theorem SUFCMA.sufCmaMU {M : MACScheme} (h : M.SUFCMA) {users : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary) :
    M.SUFCMAMU users := by
  refine M.sufForgeSpec.muForgeSecure_of_single ([], []) husers M.isPPTOn_sufForgeSpec_keyGen
    M.isPPTOn_sufForgeSpec_oracleReply ?_
  intro adversary hadversary
  simpa only [M.eval_singleForgeGame_sufForgeSpec] using h adversary hadversary

/-- `MUForgeSpec` packaging the single-user fresh-message MAC experiment `M.eufCmaGame`. -/
@[expose] noncomputable def eufForgeSpec (M : MACScheme) :
    MUForgeSpec (List Bool × List Bool) (List Bool) where
  keyGen n := (fun sk => ([], sk)) <$> M.keyGen n
  exposePK := false
  oracleStep n sk msg :=
    if msg.length == M.msgLen n then (fun tag => (tag, some msg)) <$> M.sign sk msg
    else pure ([], none)
  wins n _ sk log out :=
    (out.1.length == M.msgLen n) && !log.contains out.1 && M.verify sk out.1 out.2

/-- `M.eufForgeSpec.singleForgeGame` has the exact distribution of `M.eufCmaGame`. -/
theorem eval_singleForgeGame_eufForgeSpec (M : MACScheme) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (M.eufForgeSpec.singleForgeGame adversary n) =
      ProbComp.eval (M.eufCmaGame adversary n) := by
  simp only [MUForgeSpec.singleForgeGame, eufForgeSpec, eufCmaGame, ProbComp.eval_bind,
    ProbComp.eval_map, PMF.bind_map, Function.comp_def]
  congr 1 with sk : 1
  change (ProbComp.eval (((adversary n []).runState _).run [])).bind _ =
    (ProbComp.eval (((adversary n []).runState (M.signingOracle n sk)).run [])).bind _
  simp only [ProbOracleComp.eval_runState]
  congr 2 with req log : 2
  simp only [MUForgeSpec.singleForgeOracle, signingOracle, SignatureScheme.signingOracleOn]
  split_ifs with hlen <;> simp

/-- Multi-user fresh-message MAC unforgeability (`EUF-CMA-MU`) experiment with `users n`
independent keys. -/
@[expose] noncomputable def eufCmaMUGame (M : MACScheme) (users : ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))) (n : ℕ) :
    Experiment :=
  M.eufForgeSpec.muForgeGame users adversary n

/-- Multi-user fresh-message existential unforgeability (`EUF-CMA-MU`) for a symmetric MAC with
`users n` independent users. -/
@[expose] def EUFCMAMU (M : MACScheme) (users : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (M.eufCmaMUGame users adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT encMUPairForgery)

/-- Generic single-user guessing reduction for `MACScheme` `EUF-CMA-MU`. -/
@[expose] noncomputable def eufMUToSingle (M : MACScheme) (users : ℕ → ℕ)
    (sampleSlot : ℕ → ProbComp ℕ) (replyBound : ℕ → List Bool → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))) : Forger :=
  M.eufForgeSpec.muForgeToSingle users sampleSlot replyBound ([], []) adversary

private theorem isPPTOn_eufForgeSpec_oracleReply (M : MACScheme) :
    IsPPTOn encMUForgeOracleInput encBits
      (fun p => Prod.fst <$> M.eufForgeSpec.oracleStep p.1 p.2.1 p.2.2) := by
  have heq : (fun p : ℕ × List Bool × List Bool =>
      Prod.fst <$> M.eufForgeSpec.oracleStep p.1 p.2.1 p.2.2) =
      fun p => if p.2.2.length == M.msgLen p.1 then M.sign p.2.1 p.2.2 else pure [] := by
    funext ⟨n, sk, msg⟩
    simp only [eufForgeSpec]
    split_ifs <;> simp [Functor.map_map]
  rw [heq]
  realize_ppt

/-- Explicit strict oracle-PPT efficiency certificate for `MACScheme.eufMUToSingle`. -/
theorem isOraclePPT_eufMUToSingle (M : MACScheme) {users : ℕ → ℕ}
    {sampleSlot : ℕ → ProbComp ℕ} {replyBound : ℕ → List Bool → ℕ}
    {adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hsampleSlot : IsPPTOn encUnary encUnary sampleSlot)
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × List Bool => replyBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hadversary : IsOraclePPT encMUPairForgery adversary) :
    IsOraclePPT (encProd encBits encBits)
      (M.eufMUToSingle users sampleSlot replyBound adversary) :=
  M.eufForgeSpec.isOraclePPT_muForgeToSingle ([], []) husers hsampleSlot
    M.isPPTOn_sufForgeSpec_keyGen M.isPPTOn_eufForgeSpec_oracleReply hreplyBound hadversary

/-- Concrete `ℝ≥0` `EUF-CMA-MU` guessing bound for `MACScheme` with exact factor `users n`. -/
theorem succProbability_eufCmaMUGame_le_mul_unif (M : MACScheme) (users : ℕ → ℕ)
    (replyBound : ℕ → List Bool → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit (ℕ × (List Bool × List Bool))) (n : ℕ)
    (hbound : ∀ sk ∈ (ProbComp.eval (M.keyGen n)).support, ∀ msg, msg.length = M.msgLen n →
      ∀ tag ∈ (ProbComp.eval (M.sign sk msg)).support, tag.length ≤ replyBound n msg) :
    Game.succProbability (ProbComp.eval (M.eufCmaMUGame users adversary n)) ≤
      (users n : ℝ≥0) *
        Game.succProbability (ProbComp.eval (M.eufCmaGame
          (M.eufMUToSingle users (muUniformSlot users) replyBound adversary) n)) := by
  rw [← M.eval_singleForgeGame_eufForgeSpec]
  refine M.eufForgeSpec.succProbability_muForgeGame_le_mul_unif users replyBound ([], [])
    adversary n ?_
  intro kp hkp msg step hstep
  simp only [eufForgeSpec, ProbComp.eval_map, PMF.mem_support_map_iff] at hkp
  obtain ⟨sk, hsk, rfl⟩ := hkp
  simp only [eufForgeSpec] at hstep
  split_ifs at hstep with hlen
  · simp only [ProbComp.eval_map, PMF.mem_support_map_iff] at hstep
    obtain ⟨tag, htag, rfl⟩ := hstep
    exact hbound sk hsk msg (beq_iff_eq.mp hlen) tag htag
  · rw [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hstep
    subst hstep
    exact Nat.zero_le _

/-- **Asymptotic `EUF-CMA-MU` security (`MACScheme`)**: single-user `EUFCMA` implies
`EUFCMAMU users` for any unary polynomial-time user count `users : ℕ → ℕ`. -/
theorem EUFCMA.eufCmaMU {M : MACScheme} (h : M.EUFCMA) {users : ℕ → ℕ}
    (husers : ComputableInPolyTime users encUnary encUnary) :
    M.EUFCMAMU users := by
  refine M.eufForgeSpec.muForgeSecure_of_single ([], []) husers M.isPPTOn_sufForgeSpec_keyGen
    M.isPPTOn_eufForgeSpec_oracleReply ?_
  intro adversary hadversary
  simpa only [M.eval_singleForgeGame_eufForgeSpec] using h adversary hadversary

end MACScheme

/-! ### 4. Multi-User Key Encapsulation (`KEM-MU`) -/

namespace Encryption

/-- Single-user real KEM challenge sampler returning `encKEMChallenge (pk, (k, ctKem))`. -/
@[expose] def kemRealChallenge (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)) (n : ℕ) : ProbComp (List Bool) := do
  let keys ← keyGen n
  let enc ← encaps n keys.1
  return encKEMChallenge (keys.1, (enc.1, enc.2))

/-- Single-user ideal KEM challenge sampler returning `encKEMChallenge (pk, (kIdeal, ctKem))`
where `kIdeal` is a fresh uniform `keyLen n`-bit word. -/
@[expose] noncomputable def kemIdealChallenge (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)) (n : ℕ) : ProbComp (List Bool) := do
  let keys ← keyGen n
  let enc ← encaps n keys.1
  let kIdeal ← BitString.sampleList (keyLen n)
  return encKEMChallenge (keys.1, (kIdeal, enc.2))

/-- `singleSampleGame (kemRealChallenge keyGen encaps)` matches `kemRealGame`. -/
theorem eval_singleSampleGame_kemRealChallenge (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)) (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (singleSampleGame (kemRealChallenge keyGen encaps) D n) =
      ProbComp.eval (kemRealGame keyGen encaps D n) := by
  simp [singleSampleGame, kemRealChallenge, kemRealGame, kemRealGameWith, ProbComp.eval_bind]

/-- `singleSampleGame (kemIdealChallenge keyLen keyGen encaps)` matches `kemIdealGame`. -/
theorem eval_singleSampleGame_kemIdealChallenge (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)) (D : Distinguisher) (n : ℕ) :
    ProbComp.eval (singleSampleGame (kemIdealChallenge keyLen keyGen encaps) D n) =
      ProbComp.eval (kemIdealGame keyLen keyGen encaps D n) := by
  simp [singleSampleGame, kemIdealChallenge, kemIdealGame, kemIdealGameWith, kemRealGameWith,
    ProbComp.eval_bind]

/-- Real multi-user KEM IND-CPA experiment with `users n` independent KEM instances, lifted
directly through `muSampleGame`. -/
@[expose] def kemMURealGame (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (users : ℕ → ℕ) (D : Distinguisher) (n : ℕ) : Experiment :=
  muSampleGame users (kemRealChallenge keyGen encaps) D n

/-- Ideal multi-user KEM IND-CPA experiment with `users n` independent KEM instances with uniform
random keys, lifted directly through `muSampleGame`. -/
@[expose] noncomputable def kemMUIdealGame (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (users : ℕ → ℕ) (D : Distinguisher) (n : ℕ) : Experiment :=
  muSampleGame users (kemIdealChallenge keyLen keyGen encaps) D n

/-- Multi-user KEM IND-CPA security (`KEM-MU`) for `users n` independent KEM instances. -/
@[expose] def KEMINDCPAMU (keyLen : ℕ → ℕ) (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)) (users : ℕ → ℕ) : Prop :=
  Game.Indistinguishable
    (fun D n => ProbComp.eval (kemMURealGame keyGen encaps users D n))
    (fun D n => ProbComp.eval (kemMUIdealGame keyLen keyGen encaps users D n))
    (IsPPT encBool)

/-- Generic single-user hybrid distinguisher for `KEM-MU`, instantiated directly from
`muSampleToSingleUserHybrid`. -/
@[expose] noncomputable def kemMUToSingleHybrid (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (users : ℕ → ℕ) (sampleSlot : ℕ → ProbComp ℕ) (D : Distinguisher) : Distinguisher :=
  muSampleToSingleUserHybrid users sampleSlot (kemRealChallenge keyGen encaps)
    (kemIdealChallenge keyLen keyGen encaps) D

private theorem isPPTOn_kemRealChallenge {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2)) :
    IsPPTOn encUnary encBits (kemRealChallenge keyGen encaps) := by
  realize_ppt [kemRealChallenge, encKEMChallenge]

private theorem isPPTOn_kemIdealChallenge {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2)) :
    IsPPTOn encUnary encBits (kemIdealChallenge keyLen keyGen encaps) := by
  realize_ppt [kemIdealChallenge, encKEMChallenge]

/-- Explicit strict PPT efficiency certificate for `kemMUToSingleHybrid`. -/
theorem isPPT_kemMUToSingleHybrid {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {users : ℕ → ℕ} {sampleSlot : ℕ → ProbComp ℕ} {D : Distinguisher}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hsampleSlot : IsPPTOn encUnary encUnary sampleSlot)
    (hD : IsPPT encBool D) :
    IsPPT encBool (kemMUToSingleHybrid keyLen keyGen encaps users sampleSlot D) :=
  isPPT_muSampleToSingleUserHybrid husers hsampleSlot (isPPTOn_kemRealChallenge hkeyGen hencaps)
    (isPPTOn_kemIdealChallenge hkeyLen hkeyGen hencaps) hD

/-- Concrete `ℝ≥0` `KEM-MU` hybrid bound with exact factor `users n` using uniform slot sampling
(`muUniformSlot`). -/
theorem advantage_kemMUGame_le_mul_unif (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (users : ℕ → ℕ) (D : Distinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemMURealGame keyGen encaps users D n))
        (ProbComp.eval (kemMUIdealGame keyLen keyGen encaps users D n)) ≤
      (users n : ℝ≥0) *
        Game.advantage
          (ProbComp.eval (kemRealGame keyGen encaps
            (kemMUToSingleHybrid keyLen keyGen encaps users (muUniformSlot users) D) n))
          (ProbComp.eval (kemIdealGame keyLen keyGen encaps
            (kemMUToSingleHybrid keyLen keyGen encaps users (muUniformSlot users) D) n)) := by
  rw [← eval_singleSampleGame_kemRealChallenge, ← eval_singleSampleGame_kemIdealChallenge]
  exact advantage_muSampleGame_le_mul_unif users (kemRealChallenge keyGen encaps)
    (kemIdealChallenge keyLen keyGen encaps) D n

/-- Concrete `ℝ≥0` `KEM-MU` hybrid bound for the strict fair-coin PPT dyadic reduction
(`muDyadicSlot`), with factor at most `2 * users n`. -/
theorem advantage_kemMUGame_le_two_mul_dyadic (keyLen : ℕ → ℕ)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (users : ℕ → ℕ) (D : Distinguisher) (n : ℕ) :
    Game.advantage
        (ProbComp.eval (kemMURealGame keyGen encaps users D n))
        (ProbComp.eval (kemMUIdealGame keyLen keyGen encaps users D n)) ≤
      ((2 * users n : ℕ) : ℝ≥0) *
        Game.advantage
          (ProbComp.eval (kemRealGame keyGen encaps
            (kemMUToSingleHybrid keyLen keyGen encaps users (muDyadicSlot users) D) n))
          (ProbComp.eval (kemIdealGame keyLen keyGen encaps
            (kemMUToSingleHybrid keyLen keyGen encaps users (muDyadicSlot users) D) n)) := by
  rw [← eval_singleSampleGame_kemRealChallenge, ← eval_singleSampleGame_kemIdealChallenge]
  exact advantage_muSampleGame_le_two_mul_dyadic users (kemRealChallenge keyGen encaps)
    (kemIdealChallenge keyLen keyGen encaps) D n

/-- **Asymptotic `KEM-MU` security**: single-user `KEMINDCPA` implies `KEMINDCPAMU users` for any
unary polynomial-time user count `users : ℕ → ℕ`, whenever key generation, encapsulation, and key
length are PPT / polynomial-time. -/
theorem KEMINDCPA.kemINDCPAMU {keyLen : ℕ → ℕ}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hkem : KEMINDCPA keyLen keyGen encaps)
    {users : ℕ → ℕ}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (husers : ComputableInPolyTime users encUnary encUnary) :
    KEMINDCPAMU keyLen keyGen encaps users := by
  refine indistinguishable_muSampleGame husers (isPPTOn_kemRealChallenge hkeyGen hencaps)
    (isPPTOn_kemIdealChallenge hkeyLen hkeyGen hencaps) ?_
  intro D hD
  simpa only [eval_singleSampleGame_kemRealChallenge, eval_singleSampleGame_kemIdealChallenge]
    using hkem D hD

end Encryption

end Cslib.Crypto
