/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.Authenticated
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid
public import CslibFrontier.Crypto.Computational.TwinDH.HashedElGamal
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.StatefulSubstitution
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-level Twin-DH Hashed ElGamal PKE and ROM IND-CCA2 step (toward #11843)

Over a `DecodablePrimeOrderGroupFamily`, this module defines an unregistered intermediate
word-level step toward #11843 (not a registered cited result; primary-source Cash–Kiltz–Shoup
locator verification and `CslibFrontierResults/` registration remain deferred to #11843):
it combines the word-level Twin Diffie–Hellman KEM (`TwinDH.HashedElGamal`) with an arbitrary
`SymmetricCipher` DEM `E` (via a poly-time key postprocessor `post` mapping uniform `keyLen n`-bit
KEM keys onto `E.keyGen n`, matching `Encryption.Hybrid.CompositionCCA`) to construct word-level
Twin-DH Hashed ElGamal PKE and prove concrete and asymptotic ROM IND-CCA2 security from
`WordCDH` / `CDH` and `E.OneTimeINDCCA` / `E.OneTimeAuthenticatedEncryption`.

* **Algorithms:** `twinDHKEMKeyGenWordProb` for key generation; `twinDHPKEEncryptWordProb` and
  `twinDHPKEDecryptFunctionOracle` (agreeing with `Encryption.hybridEncrypt`/`hybridDecrypt` on
  ciphertext space `F.isElem (d, ·)`).
* **KEM hop (`twinDHPKEToKEM`, `twinDHPKEToKEMHiddenBit`):** stateless reduction to
  `twinDHKEMCCAWordGame` preserving uniform strict oracle-PPT and total query budget `q₁ + q₂`.
* **Lazy-RO DEM hop (`twinDHPKEToDEM`):** association-list random-oracle simulation reducing
  `twinDHPKEDEMGame` with exact loss `1` to `E.ccaOneTimeGame`.
* **Scope:** single-challenge 1CCA on `n`-bit plaintexts with PPT group setup `setupProb`;
  primary-source Cash–Kiltz–Shoup locator verification and `CslibFrontierResults/` registration
  remain deferred to #11843.

## References

* Mathematical background context (primary-source locator verification deferred to #11843):
  D. Cash, E. Kiltz, and V. Shoup, *The Twin Diffie–Hellman Problem and Applications*,
  EUROCRYPT 2008 / *J. Cryptology* 2009.
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 9.2 and 12.1, Exercise 12.5.
-/

@[expose] public section

namespace Cslib.Crypto

open Probability Turing.MultiTapeTM
open scoped Cslib.Crypto.Encryption

/-- Oracle operations of a word-level ROM IND-CCA2 adversary against Twin-DH Hashed ElGamal PKE. -/
inductive TwinDHPKEOp where
  /-- Evaluate the random oracle `H` at a framed triple `(Y, Z₁, Z₂)`. -/
  | hash
  /-- Decrypt a candidate hybrid ciphertext word `ct`. -/
  | decrypt
  deriving DecidableEq

instance : FinEnum TwinDHPKEOp :=
  FinEnum.ofList [.hash, .decrypt] (by intro x; cases x <;> simp)

instance : Finite TwinDHPKEOp :=
  Finite.of_injective (fun | .hash => false | .decrypt => true) (by rintro (_ | _) (_ | _) <;> simp)

/-- Public key `(d, X₁, X₂)` of word-level Twin-DH Hashed ElGamal PKE. -/
structure TwinDHPKEPublicKey (F : PrimeOrderGroupFamily) where
  /-- Public parameters selecting the group, its prime order, and its generator. -/
  groupParameters : F.Desc
  /-- Encoded first public key element `X₁`. -/
  leftPublic : List Bool
  /-- Encoded second public key element `X₂`. -/
  rightPublic : List Bool

/-- Encoding of `TwinDHPKEPublicKey F` via nested `encProd` as `(d, (X₁, X₂))`. -/
enc_structure encTwinDHPKEPublicKey (F : PrimeOrderGroupFamily) : TwinDHPKEPublicKey F where
  groupParameters : F.encDesc, leftPublic : encBits, rightPublic : encBits

/-- Two-stage word-level ROM IND-CCA2 adversary against Twin-DH Hashed ElGamal PKE over `n`-bit
messages, with adaptive access to `.hash` and `.decrypt` in both phases. -/
structure TwinDHPKEROMAdversary where
  /-- Phase 1: given `n` and encoded public key `pk`, choose two messages and a saved state. -/
  choose : ℕ → List Bool → FunctionOracleComp TwinDHPKEOp (Encryption.ChoiceOut (List Bool))
  /-- Phase 2: given `n`, saved state, and challenge ciphertext `ct⋆`, output a guess bit. -/
  guess : ℕ → List Bool → List Bool → FunctionOracleComp TwinDHPKEOp Bool

/-- Uniform strict oracle-PPT admissibility of both stages of a `TwinDHPKEROMAdversary`. -/
structure TwinDHPKEROMAdversary.IsPPT (adversary : TwinDHPKEROMAdversary) : Prop where
  /-- Phase 1 message selection is uniform strict oracle PPT on `(n, pk)`. -/
  choose : IsOraclePPT (Operation := TwinDHPKEOp) (Encryption.encChoiceOut encBits) adversary.choose
  /-- Phase 2 guessing is uniform strict oracle PPT on `(n, state, ct)`. -/
  guess : IsOraclePPTOn (Operation := TwinDHPKEOp) Encryption.encGuessInput encBool
    (fun ⟨n, state, ct⟩ => adversary.guess n state ct)

/-- Per-stage total oracle-query bound `(Q₁ n, Q₂ n)` (covering `.hash` and `.decrypt`). -/
def TwinDHPKEROMAdversary.IsQueryBounded (adversary : TwinDHPKEROMAdversary)
    (Q₁ Q₂ : ℕ → ℕ) : Prop :=
  (∀ n pk, (adversary.choose n pk).IsQueryBounded (Q₁ n)) ∧
  (∀ n state ct, (adversary.guess n state ct).IsQueryBounded (Q₂ n))

end Cslib.Crypto

end

public section

namespace Cslib.Crypto.DecodablePrimeOrderGroupFamily

open Probability Turing.MultiTapeTM
open scoped Cslib.Crypto.Encryption
open scoped ENNReal NNReal

variable (F : DecodablePrimeOrderGroupFamily)

@[instance_reducible]
private noncomputable def pkeFintypeCarrier (d : F.Desc) : Fintype (F.Carrier d) :=
  Fintype.ofBijective _ (F.toPrimeOrderGroupFamily.smul_generator_bijective d)

@[instance_reducible]
private noncomputable def pkeFintypeTwinQuery (d : F.Desc) :
    Fintype (TwinDH.TwinQuery (F.Carrier d)) :=
  letI : Fintype (F.Carrier d) := F.pkeFintypeCarrier d
  Fintype.ofEquiv (F.Carrier d × F.Carrier d × F.Carrier d)
    ⟨fun (Y, Z₁, Z₂) => ⟨Y, Z₁, Z₂⟩, fun q => (q.Y, q.Z₁, q.Z₂),
      fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩

/-! ### Honest algorithms, correctness, and PPT certificates -/

section Scheme

variable (E : SymmetricCipher) (keyLen : ℕ → ℕ) (post : ℕ → List Bool → List Bool)

/-- Word-level ROM encryption for Twin-DH Hashed ElGamal PKE. -/
noncomputable def twinDHPKEEncryptWordProb (n : ℕ) (d : F.Desc)
    (leftPublic rightPublic msg : List Bool) : FunctionOracleComp Unit (List Bool) := do
  let out ← F.twinDHKEMEncapsWordProb keyLen n d leftPublic rightPublic
  let ctD ← ProbOracleComp.sample (E.encrypt n (post n out.key) msg)
  return encProd encBits encBits (out.ciphertext, ctD)

/-- Word-level ROM decryption for Twin-DH Hashed ElGamal PKE with canonical framing and `F.isElem`
validation. -/
def twinDHPKEDecryptFunctionOracle (n : ℕ) (d : F.Desc) (leftSecret rightSecret : ℕ)
    (ct : List Bool) : FunctionOracleComp Unit (Option (List Bool)) :=
  if encProd encBits encBits (undelimit ct, dropDelimited ct) == ct then do
    match ← F.twinDHKEMDecapsFunctionOracle keyLen n d leftSecret rightSecret (undelimit ct) with
    | some k => return E.decrypt n (post n k) (dropDelimited ct)
    | none => return none
  else
    return none

/-- Running `twinDHPKEEncryptWordProb` against `twinDHKEMROAnswer d H` coincides with
`Encryption.hybridEncrypt`. -/
theorem run_twinDHPKEEncryptWordProb (n : ℕ) (d : F.Desc)
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString (keyLen n)) (X₁ X₂ : F.Carrier d)
    (msg : List Bool) :
    (F.twinDHPKEEncryptWordProb E keyLen post n d (F.encode d X₁) (F.encode d X₂) msg).run
        (fun req => pure (F.twinDHKEMROAnswer d H req.2)) =
      Encryption.hybridEncrypt
        (fun _ _ => (fun y : ℕ =>
          let out := F.twinDHKEMEncapsWord d H X₁ X₂ (y : ZMod (F.order d))
          (post n out.key, out.ciphertext)) <$> F.toPrimeOrderGroupFamily.sampleExp n d)
        E.encrypt n [] msg := by
  simp only [twinDHPKEEncryptWordProb, Encryption.hybridEncrypt, ProbOracleComp.run_bind,
    ProbOracleComp.run_sample, ProbOracleComp.run_pure, F.run_twinDHKEMEncapsWordProb,
    bind_map_left]

/-- Running `twinDHPKEDecryptFunctionOracle` against `twinDHKEMROAnswer d H` coincides with
`Encryption.hybridDecrypt` on ciphertext space `F.isElem (d, ·)`. -/
@[simp] theorem run_twinDHPKEDecryptFunctionOracle (n : ℕ) (d : F.Desc)
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString (keyLen n))
    (leftSecret rightSecret : ℕ) (ct : List Bool) :
    (F.twinDHPKEDecryptFunctionOracle E keyLen post n d leftSecret rightSecret ct).run
        (fun req => pure (F.twinDHKEMROAnswer d H req.2)) =
      pure (Encryption.hybridDecrypt (fun _ c => F.isElem (d, c))
        (fun _ _ c => (F.twinDHKEMDecapsWord d H (leftSecret : ZMod (F.order d))
          (rightSecret : ZMod (F.order d)) c).map (post n))
        E.decrypt n [] ct) := by
  unfold twinDHPKEDecryptFunctionOracle Encryption.hybridDecrypt
  cases hc : (encProd encBits encBits (undelimit ct, dropDelimited ct) == ct)
  · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure]
  · simp only [Bool.true_and, ↓reduceIte, ProbOracleComp.run_bind,
      F.run_twinDHKEMDecapsFunctionOracle, pure_bind]
    cases his : F.isElem (d, undelimit ct)
    · simp only [Bool.false_eq_true, ↓reduceIte, F.twinDHKEMDecapsWord_of_not_isElem d H _ _ his,
        ProbOracleComp.run_pure]
    · cases F.twinDHKEMDecapsWord d H (leftSecret : ZMod (F.order d))
          (rightSecret : ZMod (F.order d)) (undelimit ct) <;> simp [ProbOracleComp.run_pure]

/-- Non-canonical ciphertext framing is rejected by `twinDHPKEDecryptFunctionOracle`. -/
theorem twinDHPKEDecryptFunctionOracle_of_not_canonical (n : ℕ) (d : F.Desc)
    (leftSecret rightSecret : ℕ) {ct : List Bool}
    (h : encProd encBits encBits (undelimit ct, dropDelimited ct) ≠ ct) :
    F.twinDHPKEDecryptFunctionOracle E keyLen post n d leftSecret rightSecret ct = pure none := by
  simp only [twinDHPKEDecryptFunctionOracle, beq_false_of_ne h, Bool.false_eq_true, ↓reduceIte]

/-- **Decryption correctness:** every supported output of `twinDHKEMKeyGenWordProb` and
`twinDHPKEEncryptWordProb` on an `n`-bit message decrypts to `some msg`. -/
theorem run_twinDHPKEDecryptFunctionOracle_of_mem_support (n : ℕ) (d : F.Desc)
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString (keyLen n)) {keys : TwinDHKEMKeyPair}
    (hkeys : keys ∈ (ProbComp.eval (F.twinDHKEMKeyGenWordProb n d)).support)
    {msg ct : List Bool} (hmsg : msg.length = n)
    (hsupport : ∀ k : List Bool, k.length = keyLen n →
      post n k ∈ (ProbComp.eval (E.keyGen n)).support)
    (hct : ct ∈ (ProbComp.eval ((F.twinDHPKEEncryptWordProb E keyLen post n d
      keys.leftPublic keys.rightPublic msg).run
        fun req => pure (F.twinDHKEMROAnswer d H req.2))).support) :
    (F.twinDHPKEDecryptFunctionOracle E keyLen post n d keys.leftSecret keys.rightSecret ct).run
        (fun req => pure (F.twinDHKEMROAnswer d H req.2)) = pure (some msg) := by
  supp_cases hkeys [twinDHKEMKeyGenWordProb, F.smul_encode] with ⟨x₁, -, x₂, -, rfl⟩
  rw [F.run_twinDHPKEEncryptWordProb] at hct
  rw [F.run_twinDHPKEDecryptFunctionOracle]
  refine congrArg pure (Encryption.hybridDecrypt_hybridEncrypt (hct := hct) ?_ ?_ ?_)
  · intro _ ctK hkc
    supp_cases hkc with ⟨y, -, _, hctK⟩
    rw [← hctK, F.twinDHKEMEncapsWord_ciphertext]
    exact F.isElem_encode d _
  · intro k ctK hkc
    supp_cases hkc with ⟨y, -, rfl, rfl⟩
    simp only [F.twinDHKEMDecapsWord_encapsWord, Option.map_some]
  · rintro k ctD ⟨ctK, hkc⟩ hctD
    supp_cases hkc with ⟨y, -, hkEq, _⟩
    rw [← hkEq] at hctD ⊢
    exact E.decrypt_encrypt n _
      (hsupport _ (by simp only [F.twinDHKEMEncapsWord_key, List.length_ofFn])) msg hmsg ctD hctD

/-- `twinDHPKEEncryptWordProb` is uniform strict oracle-PPT in poly-time inputs. -/
theorem isOraclePPTOn_twinDHPKEEncryptWordProb {γ : Type} {encIn : γ ↪ List Bool}
    {keyLen : ℕ → ℕ} {post : ℕ → List Bool → List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {pk₁ pk₂ msg : γ → List Bool}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hn : ComputableInPolyTime n encIn encUnary) (hd : ComputableInPolyTime d encIn F.encDesc)
    (hpk₁ : ComputableInPolyTime pk₁ encIn encBits)
    (hpk₂ : ComputableInPolyTime pk₂ encIn encBits)
    (hmsg : ComputableInPolyTime msg encIn encBits) :
    IsOraclePPTOn encIn encBits (fun a =>
      F.twinDHPKEEncryptWordProb E keyLen post (n a) (d a) (pk₁ a) (pk₂ a) (msg a)) := by
  have _ := F.isOraclePPTOn_twinDHKEMEncapsWordProb hkeyLen hn hd hpk₁ hpk₂
  realize_ppt [twinDHPKEEncryptWordProb]

/-- `twinDHPKEDecryptFunctionOracle` is uniform strict oracle-PPT in poly-time inputs. -/
theorem isOraclePPTOn_twinDHPKEDecryptFunctionOracle {γ : Type} {encIn : γ ↪ List Bool}
    {keyLen : ℕ → ℕ} {post : ℕ → List Bool → List Bool}
    {n : γ → ℕ} {d : γ → F.Desc} {sk₁ sk₂ : γ → ℕ} {ct : γ → List Bool}
    (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
    (hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hn : ComputableInPolyTime n encIn encUnary) (hd : ComputableInPolyTime d encIn F.encDesc)
    (hsk₁ : ComputableInPolyTime sk₁ encIn encNat) (hsk₂ : ComputableInPolyTime sk₂ encIn encNat)
    (hct : ComputableInPolyTime ct encIn encBits) :
    IsOraclePPTOn encIn (encSilentOption encBits) (fun a =>
      F.twinDHPKEDecryptFunctionOracle E keyLen post (n a) (d a) (sk₁ a) (sk₂ a) (ct a)) := by
  have _ : ComputableInPolyTime
      (fun a => encProd encBits encBits (undelimit (ct a), dropDelimited (ct a))) encIn encBits :=
    (by polytime : ComputableInPolyTime (fun a => (undelimit (ct a), dropDelimited (ct a)))
      encIn (encProd encBits encBits)).encoding_comp
  have _ := F.isOraclePPTOn_twinDHKEMDecapsFunctionOracle hkeyLen hn hd hsk₁ hsk₂
    (by polytime : ComputableInPolyTime (fun a => undelimit (ct a)) encIn encBits)
  realize_ppt [twinDHPKEDecryptFunctionOracle]

/-! ### Word-level ROM IND-CCA2 game, DEM intermediate game, and security definition -/

/-- Fixed-group word-level ROM IND-CCA2 game for Twin-DH Hashed ElGamal PKE at `(n, d)`. -/
@[expose] noncomputable def twinDHPKECCAWordGameAt (adversary : TwinDHPKEROMAdversary)
    (bit : Bool) (n : ℕ) (d : F.Desc) : Game :=
  letI : Fintype (F.Carrier d) :=
    Fintype.ofBijective _ (F.toPrimeOrderGroupFamily.smul_generator_bijective d)
  letI : Fintype (TwinDH.TwinQuery (F.Carrier d)) :=
    Fintype.ofEquiv (F.Carrier d × F.Carrier d × F.Carrier d)
      ⟨fun (Y, Z₁, Z₂) => ⟨Y, Z₁, Z₂⟩, fun q => (q.Y, q.Z₁, q.Z₂),
        fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩
  do
    let H ← Probability.PMF.pi fun _ : TwinDH.TwinQuery (F.Carrier d) =>
      ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))
    let keys ← ProbComp.eval (F.twinDHKEMKeyGenWordProb n d)
    let pk := encTwinDHPKEPublicKey F.toPrimeOrderGroupFamily ⟨d, keys.leftPublic, keys.rightPublic⟩
    let choice ← ProbComp.eval ((adversary.choose n pk).run fun
      | (.hash, w) => pure (F.twinDHKEMROAnswer d H w)
      | (.decrypt, ct) => encSilentOption encBits <$>
        (F.twinDHPKEDecryptFunctionOracle E keyLen post n d
          keys.leftSecret keys.rightSecret ct).run
          fun req => pure (F.twinDHKEMROAnswer d H req.2))
    if choice.msg₀.length == n && choice.msg₁.length == n then
      let ctStar ← ProbComp.eval ((F.twinDHPKEEncryptWordProb E keyLen post n d
        keys.leftPublic keys.rightPublic (if bit then choice.msg₁ else choice.msg₀)).run
          fun req => pure (F.twinDHKEMROAnswer d H req.2))
      ProbComp.eval ((adversary.guess n choice.state ctStar).run fun
        | (.hash, w) => pure (F.twinDHKEMROAnswer d H w)
        | (.decrypt, ct) =>
          if ct == ctStar then pure []
          else encSilentOption encBits <$>
            (F.twinDHPKEDecryptFunctionOracle E keyLen post n d
              keys.leftSecret keys.rightSecret ct).run
              fun req => pure (F.twinDHKEMROAnswer d H req.2))
    else
      PMF.pure false

/-- **Word-level ROM IND-CCA2 game** for Twin-DH Hashed ElGamal PKE. -/
@[expose] noncomputable def twinDHPKECCAWordGame (setup : ℕ → PMF F.Desc)
    (adversary : TwinDHPKEROMAdversary) (bit : Bool) (n : ℕ) : Game :=
  (setup n).bind (F.twinDHPKECCAWordGameAt E keyLen post adversary bit n)

@[simp] theorem twinDHPKECCAWordGame_pure (d : F.Desc) (adversary : TwinDHPKEROMAdversary)
    (bit : Bool) (n : ℕ) :
    F.twinDHPKECCAWordGame E keyLen post (fun _ => PMF.pure d) adversary bit n =
      F.twinDHPKECCAWordGameAt E keyLen post adversary bit n d :=
  PMF.pure_bind _ _

/-- **Random-oracle IND-CCA2 security** of Twin-DH Hashed ElGamal PKE (`n`-bit plaintexts). -/
@[expose] def TwinDHPKEROMINDCCA (setup : ℕ → PMF F.Desc) : Prop :=
  Game.Indistinguishable
    (fun A n => F.twinDHPKECCAWordGame E keyLen post setup A false n)
    (fun A n => F.twinDHPKECCAWordGame E keyLen post setup A true n)
    TwinDHPKEROMAdversary.IsPPT

private noncomputable def pkeIdealRun (n : ℕ) (d : F.Desc)
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString (keyLen n))
    (x₁ x₂ : ZMod (F.order d)) (pk ctK k : List Bool)
    (adversary : TwinDHPKEROMAdversary) (bit : Bool) : Game :=
  let dec (ct : List Bool) : Option (List Bool) :=
    Encryption.hybridDecrypt (fun _ c => F.isElem (d, c))
      (fun _ _ c => if c == ctK then some k else (F.twinDHKEMDecapsWord d H x₁ x₂ c).map (post n))
      E.decrypt n [] ct
  (ProbComp.eval ((adversary.choose n pk).run fun
    | (.hash, w) => pure (F.twinDHKEMROAnswer d H w)
    | (.decrypt, ct) => pure (encSilentOption encBits (dec ct)))).bind fun choice =>
    if choice.msg₀.length == n && choice.msg₁.length == n then
      (ProbComp.eval (E.encrypt n k (if bit then choice.msg₁ else choice.msg₀))).bind fun ctD =>
        let ctStar := encProd encBits encBits (ctK, ctD)
        ProbComp.eval ((adversary.guess n choice.state ctStar).run fun
          | (.hash, w) => pure (F.twinDHKEMROAnswer d H w)
          | (.decrypt, ct) =>
            pure (if ct == ctStar then [] else encSilentOption encBits (dec ct)))
    else PMF.pure false

/-- Fixed-group intermediate DEM game using an independent `k ← E.keyGen n` on `ctK`. -/
noncomputable def twinDHPKEDEMGameAt (adversary : TwinDHPKEROMAdversary)
    (bit : Bool) (n : ℕ) (d : F.Desc) : Game :=
  letI : Fintype (F.Carrier d) := F.pkeFintypeCarrier d
  letI : Fintype (TwinDH.TwinQuery (F.Carrier d)) := F.pkeFintypeTwinQuery d
  do
    let H ← Probability.PMF.pi fun _ : TwinDH.TwinQuery (F.Carrier d) =>
      ProbComp.eval (ProbComp.uniform (BitString (keyLen n)))
    let keys ← ProbComp.eval (F.twinDHKEMKeyGenWordProb n d)
    let y ← ProbComp.eval (F.toPrimeOrderGroupFamily.sampleExp n d)
    let k ← ProbComp.eval (E.keyGen n)
    F.pkeIdealRun E keyLen post n d H (keys.leftSecret : ZMod (F.order d))
      (keys.rightSecret : ZMod (F.order d))
      (encTwinDHPKEPublicKey F.toPrimeOrderGroupFamily ⟨d, keys.leftPublic, keys.rightPublic⟩)
      (F.encode d ((y : ZMod (F.order d)) • F.generator d)) k adversary bit

/-- Intermediate DEM game over `setup`. -/
@[expose] noncomputable def twinDHPKEDEMGame (setup : ℕ → PMF F.Desc)
    (adversary : TwinDHPKEROMAdversary) (bit : Bool) (n : ℕ) : Game :=
  (setup n).bind (F.twinDHPKEDEMGameAt E keyLen post adversary bit n)

end Scheme

/-! ### Hop 1: KEM reduction (`twinDHPKEToKEM` and `twinDHPKEToKEMHiddenBit`) -/

private def kemFieldsDecoder :
    Decoder (encProd encBits (encProd encBits (encProd encBits encBits))) :=
  Decoder.bits.pair (Decoder.bits.pair (Decoder.bits.pair Decoder.bits))

private theorem kemFieldsDecoder_dropDelimited (G : PrimeOrderGroupFamily)
    (ch : TwinDHKEMChallenge G) :
    kemFieldsDecoder.decode (dropDelimited (encTwinDHKEMChallenge G ch)) =
      (ch.leftPublic, ch.rightPublic, ch.ciphertext, ch.key) := by
  rw [encTwinDHKEMChallenge_apply, encProd_apply, dropDelimited_delimit_append, kemFieldsDecoder,
    Decoder.decode_enc]

private theorem undelimit_encTwinDHKEMChallenge (G : PrimeOrderGroupFamily)
    (ch : TwinDHKEMChallenge G) :
    undelimit (encTwinDHKEMChallenge G ch) = G.encDesc ch.groupParameters := by
  rw [encTwinDHKEMChallenge_apply, encProd_apply, undelimit_delimit_append]

private theorem encTwinDHPKEPublicKey_eq_bits (G : PrimeOrderGroupFamily)
    (d : G.Desc) (pk₁ pk₂ : List Bool) :
    encTwinDHPKEPublicKey G ⟨d, pk₁, pk₂⟩ =
      encProd encBits (encProd encBits encBits) (G.encDesc d, pk₁, pk₂) := by
  simp only [encTwinDHPKEPublicKey_apply, encProd_apply, encBits_apply]

private theorem twinQuery_decode_cases (d : F.Desc) (w : List Bool) :
    (∃ q : TwinDH.TwinQuery (F.Carrier d),
      w = encTwinOracleQuery ⟨F.encode d q.Y, F.encode d q.Z₁, F.encode d q.Z₂⟩ ∧
      encTwinOracleQuery (twinOracleQueryDecoder.decode w) = w ∧
      F.decode d (twinOracleQueryDecoder.decode w).base = some q.Y ∧
      F.decode d (twinOracleQueryDecoder.decode w).first = some q.Z₁ ∧
      F.decode d (twinOracleQueryDecoder.decode w).second = some q.Z₂) ∨
    (encTwinOracleQuery (twinOracleQueryDecoder.decode w) ≠ w ∨
      F.decode d (twinOracleQueryDecoder.decode w).base = none ∨
      F.decode d (twinOracleQueryDecoder.decode w).first = none ∨
      F.decode d (twinOracleQueryDecoder.decode w).second = none) := by
  by_cases hfr : encTwinOracleQuery (twinOracleQueryDecoder.decode w) = w
  · cases hb : F.decode d (twinOracleQueryDecoder.decode w).base with
    | none => exact Or.inr (Or.inr (Or.inl rfl))
    | some Y => cases h1 : F.decode d (twinOracleQueryDecoder.decode w).first with
      | none => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | some Z₁ => cases h2 : F.decode d (twinOracleQueryDecoder.decode w).second with
        | none => exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        | some Z₂ =>
          exact Or.inl ⟨⟨Y, Z₁, Z₂⟩, by
            rw [← hfr, ← F.encode_eq_of_decode_eq_some hb, ← F.encode_eq_of_decode_eq_some h1,
              ← F.encode_eq_of_decode_eq_some h2], hfr, rfl, rfl, rfl⟩
  · exact Or.inr (Or.inl hfr)

section KEMHop

variable (E : SymmetricCipher) (keyLen : ℕ → ℕ) (post : ℕ → List Bool → List Bool)

private noncomputable def twinDHPKEKEMHandler (n : ℕ) (key ctK : List Bool) :
    TwinDHPKEOp × List Bool → FunctionOracleComp TwinDHKEMOp (List Bool)
  | (.hash, w) => List.take (keyLen n) <$> ProbOracleComp.query (.hash, w)
  | (.decrypt, ct) =>
    if encProd encBits encBits (undelimit ct, dropDelimited ct) == ct then
      if undelimit ct == ctK then
        pure (encSilentOption encBits (E.decrypt n key (dropDelimited ct)))
      else do
        let reply ← List.take (keyLen n + 1) <$> ProbOracleComp.query (.decaps, undelimit ct)
        return encSilentOption encBits (((Decoder.option Decoder.bits).decode reply).elim none
          fun k => E.decrypt n (post n k) (dropDelimited ct))
    else
      pure []

private noncomputable def twinDHPKEKEMContinuation (adversary : TwinDHPKEROMAdversary)
    (bit : Bool) (n : ℕ) (pk key ctK : List Bool) : FunctionOracleComp TwinDHKEMOp Bool := do
  let handler := twinDHPKEKEMHandler E keyLen post n key ctK
  let choice ← ProbOracleComp.simulate handler (adversary.choose n pk)
  if choice.msg₀.length == n && choice.msg₁.length == n then
    let ctD ← ProbOracleComp.sample (E.encrypt n key (if bit then choice.msg₁ else choice.msg₀))
    let ctStar := encProd encBits encBits (ctK, ctD)
    ProbOracleComp.simulate
      (fun req => if req == (.decrypt, ctStar) then pure [] else handler req)
      (adversary.guess n choice.state ctStar)
  else
    pure false

/-- Fixed-bit KEM reduction from a `TwinDHPKEROMAdversary` to a `TwinDHKEMOp` distinguisher. -/
noncomputable def twinDHPKEToKEM (adversary : TwinDHPKEROMAdversary) (bit : Bool) :
    ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool := fun n input =>
  let (pk₁, pk₂, ctK, key) := kemFieldsDecoder.decode (dropDelimited input)
  twinDHPKEKEMContinuation E keyLen post adversary bit n
    (encProd encBits (encProd encBits encBits) (undelimit input, pk₁, pk₂))
    (post n key) ctK

/-- Single hidden-bit KEM reduction for the factor-`2` hybrid bound. -/
noncomputable def twinDHPKEToKEMHiddenBit (adversary : TwinDHPKEROMAdversary) :
    ℕ → List Bool → FunctionOracleComp TwinDHKEMOp Bool := fun n input => do
  let bit ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let guess ← twinDHPKEToKEM E keyLen post adversary bit n input
  return guess ^^ bit

private theorem twinDHKEMROAnswer_length_le (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m) (w : List Bool) :
    (F.twinDHKEMROAnswer d H w).length ≤ m := by
  rcases F.twinQuery_decode_cases d w with ⟨q, hw, -⟩ | hfail
  · rw [hw, F.twinDHKEMROAnswer_encTwinOracleQuery, List.length_ofFn]
  · rcases hfail with hne | h | h | h
    · rw [F.twinDHKEMROAnswer_of_ne d H hne]; simp
    · rw [F.twinDHKEMROAnswer_of_decode_eq_none d H (Or.inl h)]; simp
    · rw [F.twinDHKEMROAnswer_of_decode_eq_none d H (Or.inr (Or.inl h))]; simp
    · rw [F.twinDHKEMROAnswer_of_decode_eq_none d H (Or.inr (Or.inr h))]; simp

private theorem run_twinDHPKEKEMHandler (n : ℕ) (d : F.Desc)
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString (keyLen n))
    (x₁ x₂ : ZMod (F.order d)) (key : List Bool) (y : ZMod (F.order d))
    (req : TwinDHPKEOp × List Bool) :
    let ctK := F.encode d (y • F.generator d)
    (twinDHPKEKEMHandler E keyLen post n key ctK req).run
        (fun q => pure (F.twinDHKEMCCAWordAnswer d H x₁ x₂ ctK q)) =
      pure (match req with
        | (.hash, w) => F.twinDHKEMROAnswer d H w
        | (.decrypt, ct) =>
          encSilentOption encBits (Encryption.hybridDecrypt (fun _ c => F.isElem (d, c))
            (fun _ _ c => if c == ctK then some key else
              (F.twinDHKEMDecapsWord d H x₁ x₂ c).map (post n))
            E.decrypt n [] ct)) := by
  intro ctK; rcases req with ⟨_ | _, w⟩
  · simp only [twinDHPKEKEMHandler, ProbOracleComp.run_map, ProbOracleComp.run_query, map_pure,
      F.twinDHKEMCCAWordAnswer_hash, List.take_of_length_le (F.twinDHKEMROAnswer_length_le d H w)]
  · dsimp only [twinDHPKEKEMHandler, Encryption.hybridDecrypt]
    cases hc : (encProd encBits encBits (undelimit w, dropDelimited w) == w)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure,
        encSilentOption_none]
    · simp only [Bool.true_and, ↓reduceIte]; cases hk : (undelimit w == ctK)
      · have hne : undelimit w ≠ ctK := by simpa [beq_iff_eq] using hk
        simp only [Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_map,
          ProbOracleComp.run_query, ProbOracleComp.run_pure, map_pure, pure_bind,
          F.twinDHKEMCCAWordAnswer_decaps_of_ne d H x₁ x₂ hne]
        cases hdec : F.decode d (undelimit w) with
        | none =>
          have his : F.isElem (d, undelimit w) = false := by simp [isElem, hdec]
          have hnil : (Decoder.option Decoder.bits).decode [] = none :=
            (Decoder.option Decoder.bits).decode_enc none
          simp only [his, Bool.false_eq_true, ↓reduceIte,
            F.twinDHKEMDecapsWord_of_not_isElem d H x₁ x₂ his, List.take_nil,
            encSilentOption_none, hnil, Option.elim_none]
        | some Y =>
          have hw : undelimit w = F.encode d Y := F.encode_eq_of_decode_eq_some hdec
          have hlen : (encSilentOption encBits
              (some (List.ofFn (H ⟨Y, x₁ • Y, x₂ • Y⟩)))).length ≤ keyLen n + 1 := by
            simp [encSilentOption_some, encBits_apply]
          simp only [hw, F.isElem_encode, ↓reduceIte, F.twinDHKEMDecapsWord_encode,
            List.take_of_length_le hlen, Decoder.decode_enc, Option.elim_some, Option.map_some]; rfl
      · have his : F.isElem (d, undelimit w) = true := by
          rw [beq_iff_eq.mp hk]; exact F.isElem_encode d _
        simp only [his, ↓reduceIte, ProbOracleComp.run_pure]; rfl

private theorem eval_run_twinDHPKEToKEM (adversary : TwinDHPKEROMAdversary)
    (bit : Bool) (n : ℕ) (d : F.Desc)
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString (keyLen n))
    (x₁ x₂ y : ZMod (F.order d)) (kRaw : List Bool) :
    let g := F.generator d
    let ctK := F.encode d (y • g)
    let pk := encTwinDHPKEPublicKey F.toPrimeOrderGroupFamily
      ⟨d, F.encode d (x₁ • g), F.encode d (x₂ • g)⟩
    ProbComp.eval ((twinDHPKEToKEM E keyLen post adversary bit n
        (encTwinDHKEMChallenge F.toPrimeOrderGroupFamily
          ⟨d, F.encode d (x₁ • g), F.encode d (x₂ • g), ctK, kRaw⟩)).run
      fun q => pure (F.twinDHKEMCCAWordAnswer d H x₁ x₂ ctK q)) =
      F.pkeIdealRun E keyLen post n d H x₁ x₂ pk ctK (post n kRaw) adversary bit := by
  intro g ctK pk
  have h1 := F.run_twinDHPKEKEMHandler E keyLen post n d H x₁ x₂ (post n kRaw) y
  simp only [twinDHPKEToKEM, twinDHPKEKEMContinuation, pkeIdealRun, undelimit_encTwinDHKEMChallenge,
    kemFieldsDecoder_dropDelimited, ← encTwinDHPKEPublicKey_eq_bits, ProbOracleComp.run_bind,
    ProbOracleComp.run_simulate, ProbComp.eval_bind]
  congr 1
  · congr 3; funext ⟨op, w⟩; cases op <;> exact h1 _
  · funext choice
    by_cases hlen : (choice.msg₀.length == n && choice.msg₁.length == n) = true
    · simp only [hlen, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_simulate, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun ctD => ?_)
      congr 3; funext ⟨op, w⟩; cases op
      · simpa using h1 (.hash, w)
      · dsimp only; by_cases hct : w = encProd encBits encBits (ctK, ctD)
        · simp [hct]
        · have hne : (w == encProd encBits encBits (ctK, ctD)) = false := beq_false_of_ne hct
          have hne' : ((TwinDHPKEOp.decrypt, w) ==
              (TwinDHPKEOp.decrypt, encProd encBits encBits (ctK, ctD))) = false :=
            beq_false_of_ne fun h => hct (Prod.mk.inj h).2
          simp only [hne, hne', Bool.false_eq_true, ↓reduceIte]; exact h1 (.decrypt, w)
    · simp only [hlen, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure]

/-- In the real KEM world (`bit = true`), `twinDHPKEToKEM` runs `twinDHPKECCAWordGame`. -/
theorem eval_twinDHKEMCCAWordGame_toKEM_true (setup : ℕ → PMF F.Desc)
    (adversary : TwinDHPKEROMAdversary) (bit : Bool) (n : ℕ) :
    F.twinDHKEMCCAWordGame setup keyLen (twinDHPKEToKEM E keyLen post adversary bit) true n =
      F.twinDHPKECCAWordGame E keyLen post setup adversary bit n := by
  simp only [twinDHKEMCCAWordGame, twinDHPKECCAWordGame]; peel_binds d
  let _ : Fintype (F.Carrier d) := F.pkeFintypeCarrier d
  let _ : Fintype (TwinDH.TwinQuery (F.Carrier d)) := F.pkeFintypeTwinQuery d
  rw [F.twinDHKEMCCAWordGameAt_eq]
  simp only [twinDHPKECCAWordGameAt, twinDHKEMKeyGenWordProb, F.smul_encode,
    F.run_twinDHPKEEncryptWordProb, Encryption.hybridEncrypt, F.run_twinDHPKEDecryptFunctionOracle,
    F.twinDHKEMEncapsWord_ciphertext, F.twinDHKEMEncapsWord_key, ↓reduceIte, map_pure, pmf_norm,
    PMF.bind_const]
  simp_rw [F.eval_run_twinDHPKEToKEM, pkeIdealRun]
  have hdec (H : TwinDH.TwinQuery (F.Carrier d) → BitString (keyLen n)) (x₁ x₂ y : ℕ)
      (ct : List Bool) : Encryption.hybridDecrypt (fun _ c => F.isElem (d, c))
        (fun _ _ c => if c == F.encode d ((y : ZMod (F.order d)) • F.generator d) then
            some (post n (List.ofFn (H ⟨(y : ZMod (F.order d)) • F.generator d,
              (y : ZMod (F.order d)) • ((x₁ : ZMod (F.order d)) • F.generator d),
              (y : ZMod (F.order d)) • ((x₂ : ZMod (F.order d)) • F.generator d)⟩)))
          else (F.twinDHKEMDecapsWord d H (x₁ : ZMod (F.order d))
            (x₂ : ZMod (F.order d)) c).map (post n)) E.decrypt n [] ct =
      Encryption.hybridDecrypt (fun _ c => F.isElem (d, c))
        (fun _ _ c => (F.twinDHKEMDecapsWord d H (x₁ : ZMod (F.order d))
          (x₂ : ZMod (F.order d)) c).map (post n)) E.decrypt n [] ct := by
    unfold Encryption.hybridDecrypt
    cases hk : (undelimit ct == F.encode d ((y : ZMod (F.order d)) • F.generator d))
    · simp only [hk, Bool.false_eq_true, ↓reduceIte]
    · have hcap := F.twinDHKEMDecapsWord_encapsWord d H (x₁ : ZMod (F.order d))
        (x₂ : ZMod (F.order d)) (y : ZMod (F.order d))
      rw [F.twinDHKEMEncapsWord_ciphertext, F.twinDHKEMEncapsWord_key] at hcap
      rw [beq_iff_eq.mp hk]; simp only [beq_self_eq_true, ↓reduceIte, hcap, Option.map_some]
  simp_rw [hdec]; pmf_swap with H x₁ x₂; rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun choice => ?_)
  by_cases hlen : (choice.msg₀.length == n && choice.msg₁.length == n) = true
  · simp only [hlen, ↓reduceIte, pmf_norm, apply_ite pure]
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte, PMF.bind_const]

/-- In the ideal KEM world (`bit = false`), `twinDHPKEToKEM` runs `twinDHPKEDEMGame`. -/
theorem eval_twinDHKEMCCAWordGame_toKEM_false (setup : ℕ → PMF F.Desc)
    (adversary : TwinDHPKEROMAdversary) (bit : Bool) (n : ℕ)
    (hlaw : (BitString.uniformList (keyLen n)).map (post n) = ProbComp.eval (E.keyGen n)) :
    F.twinDHKEMCCAWordGame setup keyLen (twinDHPKEToKEM E keyLen post adversary bit) false n =
      F.twinDHPKEDEMGame E keyLen post setup adversary bit n := by
  simp only [twinDHKEMCCAWordGame, twinDHPKEDEMGame]
  peel_binds d
  let _ : Fintype (F.Carrier d) := F.pkeFintypeCarrier d
  let _ : Fintype (TwinDH.TwinQuery (F.Carrier d)) := F.pkeFintypeTwinQuery d
  rw [F.twinDHKEMCCAWordGameAt_eq]
  simp only [twinDHPKEDEMGameAt, twinDHKEMKeyGenWordProb, F.smul_encode,
    F.twinDHKEMEncapsWord_ciphertext, Bool.false_eq_true, ↓reduceIte, pmf_norm]
  simp_rw [F.eval_run_twinDHPKEToKEM]
  pmf_swap with H x₁ x₂ y
  rw [← hlaw, BitString.uniformList, PMF.bind_map, PMF.bind_map, ProbComp.eval_uniform]
  rfl

private theorem eval_twinDHKEMCCAWordGame_toKEMHiddenBit (setup : ℕ → PMF F.Desc)
    (adversary : TwinDHPKEROMAdversary) (kemBit : Bool) (n : ℕ) :
    F.twinDHKEMCCAWordGame setup keyLen
        (twinDHPKEToKEMHiddenBit E keyLen post adversary) kemBit n =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (F.twinDHKEMCCAWordGame setup keyLen
          (twinDHPKEToKEM E keyLen post adversary b) kemBit n).map fun guess => guess ^^ b := by
  simp only [twinDHKEMCCAWordGame]
  have hAt (d : F.Desc) : F.twinDHKEMCCAWordGameAt keyLen
        (twinDHPKEToKEMHiddenBit E keyLen post adversary) kemBit n d =
      (PMF.uniformOfFintype Bool).bind fun b =>
        (F.twinDHKEMCCAWordGameAt keyLen
          (twinDHPKEToKEM E keyLen post adversary b) kemBit n d).map fun guess => guess ^^ b := by
    let _ : Fintype (F.Carrier d) := F.pkeFintypeCarrier d
    let _ : Fintype (TwinDH.TwinQuery (F.Carrier d)) := F.pkeFintypeTwinQuery d
    rw [F.twinDHKEMCCAWordGameAt_eq]
    simp_rw [F.twinDHKEMCCAWordGameAt_eq]
    simp only [twinDHPKEToKEMHiddenBit, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
      ProbOracleComp.run_pure, ProbComp.eval_bind, ProbComp.eval_pure, ProbComp.eval_uniform,
      PMF.map_bind]
    pmf_hoist (PMF.uniformOfFintype Bool)
    rfl
  calc
    (setup n).bind (fun d => F.twinDHKEMCCAWordGameAt keyLen
        (twinDHPKEToKEMHiddenBit E keyLen post adversary) kemBit n d) =
      (setup n).bind fun d => (PMF.uniformOfFintype Bool).bind fun b =>
        (F.twinDHKEMCCAWordGameAt keyLen
          (twinDHPKEToKEM E keyLen post adversary b) kemBit n d).map fun guess => guess ^^ b := by
      peel_binds d
      exact hAt d
    _ = (PMF.uniformOfFintype Bool).bind fun b =>
        ((setup n).bind fun d => F.twinDHKEMCCAWordGameAt keyLen
          (twinDHPKEToKEM E keyLen post adversary b) kemBit n d).map fun guess => guess ^^ b := by
      rw [PMF.bind_comm]
      simp only [PMF.map_bind]

attribute [local fun_prop] Decoder.computableInPolyTime

@[local fun_prop]
private theorem computableInPolyTime_kemFieldsDecoder :
    ComputableInPolyTime kemFieldsDecoder.decode encBits
      (encProd encBits (encProd encBits (encProd encBits encBits))) :=
  kemFieldsDecoder.computableInPolyTime

section KEMPPT

variable {keyLen : ℕ → ℕ} {post : ℕ → List Bool → List Bool}
  (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
  (hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
    (encProd encUnary encBits) encBits)
include hkeyLen hpost

@[local fun_prop]
private theorem isOraclePPTOn_twinDHPKEKEMHandler
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {key ctK : α → List Bool}
    {op : α → TwinDHPKEOp} {arg : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hkey : ComputableInPolyTime key input encBits)
    (hctK : ComputableInPolyTime ctK input encBits)
    (hop : ComputableInPolyTime op input (encFinEnum TwinDHPKEOp))
    (harg : ComputableInPolyTime arg input encBits) :
    IsOraclePPTOn input encBits (fun a =>
      twinDHPKEKEMHandler E keyLen post (n a) (key a) (ctK a) (op a, arg a)) := by
  refine IsOraclePPTOn.finite_cases (Operation := TwinDHKEMOp) (input := input)
    (tagEncoding := encFinEnum TwinDHPKEOp) (tag := op)
    (branch := fun c a => twinDHPKEKEMHandler E keyLen post (n a) (key a) (ctK a) (c, arg a))
    hop fun c => ?_
  cases c <;> ppt [twinDHPKEKEMHandler]

@[local fun_prop]
private theorem isOraclePPTOn_twinDHPKEKEMInterpret
    {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {n : α → ℕ} {key ctK : α → List Bool} {program : α → FunctionOracleComp TwinDHPKEOp β}
    (hn : ComputableInPolyTime n input encUnary) (hkey : ComputableInPolyTime key input encBits)
    (hctK : ComputableInPolyTime ctK input encBits)
    (hprogram : IsOraclePPTOn input output program) :
    IsOraclePPTOn input output (fun a => ProbOracleComp.simulate
      (twinDHPKEKEMHandler E keyLen post (n a) (key a) (ctK a)) (program a)) :=
  hprogram.isOraclePPTOn_simulate (operationEncoding := encFinEnum TwinDHPKEOp) .id' (by ppt)

@[local fun_prop]
private theorem isOraclePPTOn_twinDHPKEKEMInterpret_reject
    {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {n : α → ℕ} {key ctK ctStar : α → List Bool} {program : α → FunctionOracleComp TwinDHPKEOp β}
    (hn : ComputableInPolyTime n input encUnary) (hkey : ComputableInPolyTime key input encBits)
    (hctK : ComputableInPolyTime ctK input encBits)
    (hctStar : ComputableInPolyTime ctStar input encBits)
    (hprogram : IsOraclePPTOn input output program) :
    IsOraclePPTOn input output (fun a => ProbOracleComp.simulate
      (fun req => if req == (.decrypt, ctStar a) then pure []
        else twinDHPKEKEMHandler E keyLen post (n a) (key a) (ctK a) req) (program a)) :=
  hprogram.isOraclePPTOn_simulate (operationEncoding := encFinEnum TwinDHPKEOp) .id' (by ppt)

private theorem isOraclePPTOn_twinDHPKEKEMContinuation
    {adversary : TwinDHPKEROMAdversary} (hA : adversary.IsPPT)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {pk key ctK : α → List Bool} {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary) (hpk : ComputableInPolyTime pk input encBits)
    (hkey : ComputableInPolyTime key input encBits) (hctK : ComputableInPolyTime ctK input encBits)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsOraclePPTOn input encBool (fun a =>
      twinDHPKEKEMContinuation E keyLen post adversary (bit a) (n a) (pk a) (key a) (ctK a)) := by
  have ⟨hchoose, hguess⟩ := hA; have hchooseOn := hchoose.on; ppt [twinDHPKEKEMContinuation]

attribute [local fun_prop] isOraclePPTOn_twinDHPKEKEMContinuation

/-- Uniform strict oracle-PPT certificate for the fixed-bit KEM reduction `twinDHPKEToKEM`. -/
theorem isOraclePPT_twinDHPKEToKEM {adversary : TwinDHPKEROMAdversary} (hA : adversary.IsPPT)
    (bit : Bool) : IsOraclePPT encBool (twinDHPKEToKEM E keyLen post adversary bit) := by
  ppt [twinDHPKEToKEM]

/-- Uniform strict oracle-PPT certificate for `twinDHPKEToKEMHiddenBit`. -/
theorem isOraclePPT_twinDHPKEToKEMHiddenBit {adversary : TwinDHPKEROMAdversary}
    (hA : adversary.IsPPT) :
    IsOraclePPT encBool (twinDHPKEToKEMHiddenBit E keyLen post adversary) := by
  ppt [twinDHPKEToKEMHiddenBit, twinDHPKEToKEM]

end KEMPPT

private theorem isQueryBounded_twinDHPKEKEMHandler (n : ℕ) (key ctK : List Bool)
    (req : TwinDHPKEOp × List Bool) :
    (twinDHPKEKEMHandler E keyLen post n key ctK req).IsQueryBounded 1 := by
  rcases req with ⟨_ | _, w⟩
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr (ProbOracleComp.IsQueryBounded.query _)
  · dsimp only [twinDHPKEKEMHandler]
    split_ifs
    · exact .pure _ 1
    · exact ProbOracleComp.isCostBounded_query_map_bind fun _ => .pure _ 0
    · exact .pure _ 1

/-- Total query preservation for `twinDHPKEToKEM` (`q₁ + q₂` queries). -/
theorem isQueryBounded_twinDHPKEToKEM (adversary : TwinDHPKEROMAdversary) (bit : Bool)
    (n q₁ q₂ : ℕ) (input : List Bool)
    (hchoose : ∀ pk, (adversary.choose n pk).IsQueryBounded q₁)
    (hguess : ∀ state ct, (adversary.guess n state ct).IsQueryBounded q₂) :
    (twinDHPKEToKEM E keyLen post adversary bit n input).IsQueryBounded (q₁ + q₂) := by
  dsimp only [twinDHPKEToKEM, twinDHPKEKEMContinuation]
  refine ((hchoose _).simulate
    (fun req => isQueryBounded_twinDHPKEKEMHandler E keyLen post n _ _ req)).bind
    fun choice => ?_
  by_cases hv : (choice.msg₀.length == n && choice.msg₁.length == n) = true
  · simp only [hv, ↓reduceIte]
    exact ProbOracleComp.isCostBounded_sample_bind fun ctD =>
      (hguess _ _).simulate fun req => by
        split_ifs
        · exact .pure _ 1
        · exact isQueryBounded_twinDHPKEKEMHandler E keyLen post n _ _ req
  · simp only [hv, Bool.false_eq_true, ↓reduceIte]
    exact .pure _ q₂

/-- Total query preservation for `twinDHPKEToKEMHiddenBit` (`q₁ + q₂` queries). -/
theorem isQueryBounded_twinDHPKEToKEMHiddenBit (adversary : TwinDHPKEROMAdversary)
    (n q₁ q₂ : ℕ) (input : List Bool)
    (hchoose : ∀ pk, (adversary.choose n pk).IsQueryBounded q₁)
    (hguess : ∀ state ct, (adversary.guess n state ct).IsQueryBounded q₂) :
    (twinDHPKEToKEMHiddenBit E keyLen post adversary n input).IsQueryBounded (q₁ + q₂) := by
  dsimp only [twinDHPKEToKEMHiddenBit]
  exact ProbOracleComp.isCostBounded_sample_bind fun b =>
    (isQueryBounded_twinDHPKEToKEM E keyLen post adversary b n q₁ q₂ input hchoose hguess).bind_pure

end KEMHop

/-! ### Hop 2: Lazy-RO DEM reduction (`twinDHPKEToDEM`) -/

section DEMHop

variable (E : SymmetricCipher) (keyLen : ℕ → ℕ) (post : ℕ → List Bool → List Bool)

private noncomputable def twinDHPKEDEMHandler (symBound : ℕ → List Bool → ℕ)
    (n : ℕ) (d : F.Desc) (x₁ x₂ : ℕ) (ctK : List Bool)
    (req : TwinDHPKEOp × List Bool) (cache : List (List Bool × List Bool)) :
    FunctionOracleComp Bool (List Bool × List (List Bool × List Bool)) :=
  match req with
  | (.hash, w) =>
    let q := twinOracleQueryDecoder.decode w
    if (encTwinOracleQuery q == w) && F.isElem (d, q.base) &&
        F.isElem (d, q.first) && F.isElem (d, q.second) then
      ProbOracleComp.sample (memoize (fun _ : List Bool => BitString.sampleList (keyLen n)) w cache)
    else
      pure ([], cache)
  | (.decrypt, ct) =>
    if encProd encBits encBits (undelimit ct, dropDelimited ct) == ct &&
        F.isElem (d, undelimit ct) then
      if undelimit ct == ctK then do
        let reply ← List.take (symBound n (dropDelimited ct)) <$>
          ProbOracleComp.query (true, dropDelimited ct)
        return (reply, cache)
      else do
        let c := undelimit ct
        let w := encTwinOracleQuery ⟨c, F.smul (d, x₁, c), F.smul (d, x₂, c)⟩
        let (kRaw, cache') ← ProbOracleComp.sample
          (memoize (fun _ : List Bool => BitString.sampleList (keyLen n)) w cache)
        return (encSilentOption encBits (E.decrypt n (post n kRaw) (dropDelimited ct)), cache')
    else
      pure ([], cache)

private noncomputable def demPhase1 (symBound : ℕ → List Bool → ℕ)
    (adversary : TwinDHPKEROMAdversary) (n : ℕ) (d : F.Desc) (keys : TwinDHKEMKeyPair)
    (ctK : List Bool) :
    FunctionOracleComp Bool (Encryption.ChoiceOut (List Bool) × List (List Bool × List Bool)) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (F.twinDHPKEDEMHandler E keyLen post symBound n d keys.leftSecret keys.rightSecret ctK))
    (adversary.choose n (encTwinDHPKEPublicKey F.toPrimeOrderGroupFamily
      ⟨d, keys.leftPublic, keys.rightPublic⟩))).run []

private noncomputable def demPhase2 (symBound : ℕ → List Bool → ℕ)
    (adversary : TwinDHPKEROMAdversary) (n : ℕ) (d : F.Desc) (keys : TwinDHKEMKeyPair)
    (ctK state ctD : List Bool) (cache : List (List Bool × List Bool)) :
    FunctionOracleComp Bool (Bool × List (List Bool × List Bool)) :=
  (OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
      (F.twinDHPKEDEMHandler E keyLen post symBound n d keys.leftSecret keys.rightSecret ctK))
    (adversary.guess n state (encProd encBits encBits (ctK, ctD)))).run cache

private noncomputable def twinDHPKEDEMContinuation (ctBound : ℕ → ℕ)
    (symBound : ℕ → List Bool → ℕ) (adversary : TwinDHPKEROMAdversary)
    (n : ℕ) (d : F.Desc) (keys : TwinDHKEMKeyPair) (ctK : List Bool) :
    FunctionOracleComp Bool Bool := do
  let (choice, cache₁) ← F.demPhase1 E keyLen post symBound adversary n d keys ctK
  if choice.msg₀.length == n && choice.msg₁.length == n then
    let ctD ← List.take (ctBound n) <$>
      ProbOracleComp.query (false, encProd encBits encBits (choice.msg₀, choice.msg₁))
    let (guess, _) ← F.demPhase2 E keyLen post symBound adversary n d keys ctK choice.state ctD
      cache₁
    return guess
  else
    return false

/-- One-time symmetric CCA adversary reducing `twinDHPKEDEMGame` to `E.ccaOneTimeGame` with exact
loss `1`, lazily simulating the Twin-DH random oracle across both phases. -/
noncomputable def twinDHPKEToDEM (setupProb : ℕ → ProbComp F.Desc)
    (ctBound : ℕ → ℕ) (symBound : ℕ → List Bool → ℕ)
    (adversary : TwinDHPKEROMAdversary) : CCAAdversary := fun n _ => do
  let d ← ProbOracleComp.sample (setupProb n)
  let keys ← ProbOracleComp.sample (F.twinDHKEMKeyGenWordProb n d)
  let y ← ProbOracleComp.sample (F.toPrimeOrderGroupFamily.sampleExp n d)
  F.twinDHPKEDEMContinuation E keyLen post ctBound symBound adversary n d keys
    (F.smul (d, y, F.encode d (F.generator d)))

private def twinQueryKeyMap (d : F.Desc) : TwinDH.TwinQuery (F.Carrier d) ↪ List Bool where
  toFun q := encTwinOracleQuery ⟨F.encode d q.Y, F.encode d q.Z₁, F.encode d q.Z₂⟩
  inj' := by
    rintro ⟨Y₁, A₁, B₁⟩ ⟨Y₂, A₂, B₂⟩ h
    have hq := encTwinOracleQuery.injective h
    simp only [TwinOracleQuery.mk.injEq] at hq
    rw [F.encode_injective d hq.1, F.encode_injective d hq.2.1, F.encode_injective d hq.2.2]

private def routeDEMToTwinRO (n : ℕ) (d : F.Desc) (x₁ x₂ : ZMod (F.order d))
    (ctK k : List Bool) (ctStar : Option (List Bool)) :
    TwinDHPKEOp × List Bool →
      ProbOracleComp (fun _ : TwinDH.TwinQuery (F.Carrier d) => List Bool) (List Bool)
  | (.hash, w) =>
    let q := twinOracleQueryDecoder.decode w
    if encTwinOracleQuery q == w then
      match F.decode d q.base, F.decode d q.first, F.decode d q.second with
      | some Y, some Z₁, some Z₂ => ProbOracleComp.query ⟨Y, Z₁, Z₂⟩
      | _, _, _ => pure []
    else pure []
  | (.decrypt, ct) =>
    if encProd encBits encBits (undelimit ct, dropDelimited ct) == ct then
      match F.decode d (undelimit ct) with
      | none => pure []
      | some C =>
        if F.encode d C == ctK then
          if some ct == ctStar then pure []
          else pure (encSilentOption encBits (E.decrypt n k (dropDelimited ct)))
        else
          (fun kRaw => encSilentOption encBits (E.decrypt n (post n kRaw) (dropDelimited ct))) <$>
            ProbOracleComp.query ⟨C, x₁ • C, x₂ • C⟩
    else pure []

private noncomputable def demROProg (adversary : TwinDHPKEROMAdversary)
    (bit : Bool) (n : ℕ) (d : F.Desc) (x₁ x₂ : ZMod (F.order d)) (pk ctK k : List Bool) :
    ProbOracleComp (fun _ : TwinDH.TwinQuery (F.Carrier d) => List Bool) Bool := do
  let choice ← ProbOracleComp.simulate (F.routeDEMToTwinRO E post n d x₁ x₂ ctK k none)
    (adversary.choose n pk)
  if choice.msg₀.length == n && choice.msg₁.length == n then
    let ctD ← ProbOracleComp.sample (E.encrypt n k (if bit then choice.msg₁ else choice.msg₀))
    let ctStar := encProd encBits encBits (ctK, ctD)
    ProbOracleComp.simulate (F.routeDEMToTwinRO E post n d x₁ x₂ ctK k (some ctStar))
      (adversary.guess n choice.state ctStar)
  else
    pure false

private theorem run_routeDEMToTwinRO (n : ℕ) (d : F.Desc) {m : ℕ}
    (H : TwinDH.TwinQuery (F.Carrier d) → BitString m)
    (x₁ x₂ : ZMod (F.order d)) (ctK k : List Bool) (ctStar : Option (List Bool))
    (hctK : F.isElem (d, ctK) = true)
    (hctStar : ctStar = none ∨ ∃ ctD, ctStar = some (encProd encBits encBits (ctK, ctD)))
    (req : TwinDHPKEOp × List Bool) :
    (F.routeDEMToTwinRO E post n d x₁ x₂ ctK k ctStar req).run
        (fun q => pure (List.ofFn (H q))) =
      pure (match req with
        | (.hash, w) => F.twinDHKEMROAnswer d H w
        | (.decrypt, ct) =>
          if some ct == ctStar then []
          else encSilentOption encBits (Encryption.hybridDecrypt (fun _ c => F.isElem (d, c))
            (fun _ _ c => if c == ctK then some k else
              (F.twinDHKEMDecapsWord d H x₁ x₂ c).map (post n))
            E.decrypt n [] ct)) := by
  have hne_star : ∀ {w : List Bool},
      (encProd encBits encBits (undelimit w, dropDelimited w) ≠ w ∨
        F.decode d (undelimit w) = none ∨
        ∃ C, F.decode d (undelimit w) = some C ∧ F.encode d C ≠ ctK) →
      (some w == ctStar) = false := by
    rintro w hw
    rcases hctStar with rfl | ⟨ctD, rfl⟩
    · rfl
    · refine beq_false_of_ne fun heq => ?_
      have hweq : w = encProd encBits encBits (ctK, ctD) := Option.some.inj heq
      have hfr : encProd encBits encBits (undelimit w, dropDelimited w) = w := by simp [hweq]
      have hu : undelimit w = ctK := by simp [hweq]
      rcases hw with h | h | ⟨C, hC, hne⟩
      · exact h hfr
      · rw [← hu] at hctK; simp [isElem, h] at hctK
      · exact hne (by rw [← F.encode_eq_of_decode_eq_some hC, hu])
  rcases req with ⟨_ | _, w⟩
  · dsimp only [routeDEMToTwinRO]
    rcases F.twinQuery_decode_cases d w with ⟨⟨Y, Z₁, Z₂⟩, hw, hfr, hb, h1, h2⟩ | hfail
    · rw [beq_iff_eq.mpr hfr]; simp only [↓reduceIte, hb, h1, h2]
      rw [hw, F.twinDHKEMROAnswer_encTwinOracleQuery, ProbOracleComp.run_query]
    · rcases hfail with hne | h | h | h
      · cases hfr : (encTwinOracleQuery (twinOracleQueryDecoder.decode w) == w)
        · simp [F.twinDHKEMROAnswer_of_ne d H hne, ProbOracleComp.run_pure]
        · exact absurd (beq_iff_eq.mp hfr) hne
      · simp [h, F.twinDHKEMROAnswer_of_decode_eq_none d H (Or.inl h)]
      · simp [h, F.twinDHKEMROAnswer_of_decode_eq_none d H (Or.inr (Or.inl h))]
      · simp [h, F.twinDHKEMROAnswer_of_decode_eq_none d H (Or.inr (Or.inr h))]
  · dsimp only [routeDEMToTwinRO, Encryption.hybridDecrypt]
    cases hc : (encProd encBits encBits (undelimit w, dropDelimited w) == w)
    · simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure,
        encSilentOption_none, hne_star (Or.inl (by simpa [beq_iff_eq] using hc))]
    · simp only [Bool.true_and, ↓reduceIte]; cases hdec : F.decode d (undelimit w) with
      | none =>
        have his : F.isElem (d, undelimit w) = false := by simp [isElem, hdec]
        simp only [his, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure,
          encSilentOption_none, hne_star (Or.inr (Or.inl hdec))]
      | some C =>
        rw [F.encode_eq_of_decode_eq_some hdec, F.twinDHKEMDecapsWord_encode]
        cases hk : (F.encode d C == ctK)
        · simp [hk, hne_star (Or.inr (Or.inr ⟨C, hdec, by simpa [beq_iff_eq] using hk⟩)),
            ProbOracleComp.run_map, ProbOracleComp.run_query]
        · simp [hk]; split_ifs <;> simp [ProbOracleComp.run_pure]

private theorem eval_demROProg_eager (adversary : TwinDHPKEROMAdversary) (bit : Bool) (n : ℕ)
    (d : F.Desc) (H : TwinDH.TwinQuery (F.Carrier d) → BitString (keyLen n))
    (x₁ x₂ : ZMod (F.order d)) (pk ctK k : List Bool) (hctK : F.isElem (d, ctK) = true) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (List.ofFn (H q)))
        (F.demROProg E post adversary bit n d x₁ x₂ pk ctK k) =
      F.pkeIdealRun E keyLen post n d H x₁ x₂ pk ctK k adversary bit := by
  have h0 := F.run_routeDEMToTwinRO E post n d H x₁ x₂ ctK k none hctK (Or.inl rfl)
  rw [ProbOracleComp.interpret_pure_eq_eval_run]
  simp only [demROProg, pkeIdealRun, ProbOracleComp.run_bind, ProbOracleComp.run_simulate,
    h0, ProbComp.eval_bind]
  congr 1
  · congr 3; funext ⟨op, w⟩; cases op
    · rfl
    · simp only [Option.some_beq_none, Bool.false_eq_true, ↓reduceIte]
  · funext choice
    by_cases hv : (choice.msg₀.length == n && choice.msg₁.length == n) = true
    · simp only [hv, ↓reduceIte, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
        ProbOracleComp.run_simulate, ProbComp.eval_bind]
      refine congrArg (PMF.bind _) (funext fun ctD => ?_)
      have h1 := F.run_routeDEMToTwinRO E post n d H x₁ x₂ ctK k _ hctK (Or.inr ⟨ctD, rfl⟩)
      simp only [h1]
      congr 3; funext ⟨op, w⟩; cases op
      · rfl
      · simp only [Option.some_beq_some]; rfl
    · simp only [hv, Bool.false_eq_true, ↓reduceIte, ProbOracleComp.run_pure, ProbComp.eval_pure]

private noncomputable abbrev demMemoOracle (n : ℕ) (d : F.Desc) :
    TwinDH.TwinQuery (F.Carrier d) → StateT (List (List Bool × List Bool)) PMF (List Bool) :=
  fun q => memoize (fun _ : List Bool => ProbComp.eval (BitString.sampleList (keyLen n)))
    (F.twinQueryKeyMap d q)

private noncomputable abbrev demOuter (E : SymmetricCipher) (n : ℕ) (k : List Bool) (bit : Bool) :=
  OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) (E.oneTimeCCAOracle n k bit)

private noncomputable abbrev demMemo (F : DecodablePrimeOrderGroupFamily) (keyLen : ℕ → ℕ) (n : ℕ)
    (d : F.Desc) :=
  OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifOracle m)) (F.demMemoOracle keyLen n d)

private theorem eval_demHandler_hash_step (symBound : ℕ → List Bool → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ : ℕ) (ctK k : List Bool) (bit : Bool) (log : List (List Bool))
    (ctStar : Option (List Bool)) (w : List Bool) (cache : List (List Bool × List Bool)) :
    ProbComp.eval ((OracleComp.interpret (demOuter E n k bit)
      (F.twinDHPKEDEMHandler E keyLen post symBound n d x₁ x₂ ctK (.hash, w) cache)).run log) =
      ((OracleComp.interpret (demMemo F keyLen n d)
        (F.routeDEMToTwinRO E post n d (x₁ : ZMod (F.order d)) (x₂ : ZMod (F.order d))
          ctK k ctStar (.hash, w))).run cache).map fun p => (p, log) := by
  dsimp only [twinDHPKEDEMHandler, routeDEMToTwinRO, demOuter, demMemo]
  rcases F.twinQuery_decode_cases d w with ⟨⟨Y, Z₁, Z₂⟩, hw, hfr, hb, h1, h2⟩ | hfail
  · have hkm : F.twinQueryKeyMap d ⟨Y, Z₁, Z₂⟩ = w := hw.symm
    simp [isElem, hb, h1, h2, hfr, demMemoOracle, hkm, runWith_norm, pmf_norm,
      ProbOracleComp.interpret_sample, OracleComp.run_interpret_lift, ProbComp.unifFin,
      ProbComp.eval_memoize, ProbOracleComp.interpret_query, OracleComp.interpret_query_eq_self,
      ProbComp.eval_map]; rfl
  · rcases hfail with hne | hb | h1 | h2
    · cases hfr : (encTwinOracleQuery (twinOracleQueryDecoder.decode w) == w)
      · simp [runWith_norm, pmf_norm, PMF.pure_map]
      · exact absurd (beq_iff_eq.mp hfr) hne
    · simp [isElem, hb, runWith_norm, pmf_norm, PMF.pure_map]
    · simp [isElem, h1, runWith_norm, pmf_norm, PMF.pure_map]
    · simp [isElem, h2, runWith_norm, pmf_norm, PMF.pure_map]

private theorem eval_demHandler_decrypt_step (symBound : ℕ → List Bool → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ : ℕ) (ctK k : List Bool) (bit : Bool) (log : List (List Bool))
    (ctStar : Option (List Bool))
    (hlog : (log = [] ∧ ctStar = none) ∨
      ∃ ctD, log = [ctD] ∧ ctStar = some (encProd encBits encBits (ctK, ctD)))
    (hsym : ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ symBound n ct)
    (w : List Bool) (cache : List (List Bool × List Bool)) :
    ProbComp.eval ((OracleComp.interpret (demOuter E n k bit)
      (F.twinDHPKEDEMHandler E keyLen post symBound n d x₁ x₂ ctK (.decrypt, w) cache)).run log) =
      ((OracleComp.interpret (demMemo F keyLen n d)
        (F.routeDEMToTwinRO E post n d (x₁ : ZMod (F.order d)) (x₂ : ZMod (F.order d))
          ctK k ctStar (.decrypt, w))).run cache).map fun p => (p, log) := by
  dsimp only [twinDHPKEDEMHandler, routeDEMToTwinRO, demOuter, demMemo]
  cases hc : (encProd encBits encBits (undelimit w, dropDelimited w) == w)
  · simp [runWith_norm, pmf_norm, PMF.pure_map]
  · have hpair : encProd encBits encBits (undelimit w, dropDelimited w) = w := beq_iff_eq.mp hc
    cases hdec : F.decode d (undelimit w) with
    | none => simp [isElem, hdec, runWith_norm, pmf_norm, PMF.pure_map]
    | some C =>
      have hcw : undelimit w = F.encode d C := F.encode_eq_of_decode_eq_some hdec
      simp only [show F.isElem (d, undelimit w) = true from hcw ▸ F.isElem_encode d C,
        Bool.and_true, ↓reduceIte]
      cases hk : (undelimit w == ctK)
      · have hk' : (F.encode d C == ctK) = false := by simpa [hcw] using hk
        have hkm : F.twinQueryKeyMap d ⟨C, (x₁ : ZMod (F.order d)) • C,
            (x₂ : ZMod (F.order d)) • C⟩ = encTwinOracleQuery ⟨undelimit w,
              F.smul (d, x₁, undelimit w), F.smul (d, x₂, undelimit w)⟩ := by
          simp only [twinQueryKeyMap, hcw, F.smul_encode]; rfl
        simp only [hk', Bool.false_eq_true, ↓reduceIte, OracleComp.interpret_bind,
          ProbOracleComp.interpret_sample, OracleComp.run_interpret_lift, ProbComp.unifFin,
          OracleComp.interpret_query_eq_self, StateT.run_bind, OracleComp.interpret_map,
          ProbOracleComp.interpret_query, ProbComp.eval_bind, ProbComp.eval_map,
          ProbComp.eval_memoize, demMemoOracle, hkm, StateT.run_map, PMF.monad_map_eq_map,
          OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure, PMF.map,
          Function.comp_def, PMF.bind_bind, PMF.pure_bind]; rfl
      · have hk' : F.encode d C = ctK := hcw ▸ beq_iff_eq.mp hk
        have hdecO (l : List (List Bool)) :
            (E.oneTimeCCAOracle n k bit (true, dropDelimited w)).run l =
              pure (if l.contains (dropDelimited w) then []
                else encSilentOption encBits (E.decrypt n k (dropDelimited w)), l) := by
          simp only [StateT.run, SymmetricCipher.oneTimeCCAOracle, ↓reduceIte]
          split_ifs <;> rfl
        simp only [hk', beq_self_eq_true, ↓reduceIte, OracleComp.interpret_bind,
          OracleComp.interpret_map, ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_map,
          hdecO, map_pure, pure_bind, OracleComp.interpret_pure, StateT.run_pure,
          ProbComp.eval_pure]
        rcases hlog with ⟨rfl, rfl⟩ | ⟨ctD, rfl, rfl⟩
        · simp [List.take_of_length_le (hsym _), PMF.monad_pure_eq_pure, PMF.pure_map]
        · have hiff : w = encProd encBits encBits (ctK, ctD) ↔ dropDelimited w = ctD := by
            rw [← hpair, hcw, hk', (encProd encBits encBits).injective.eq_iff, Prod.mk.injEq]; simp
          by_cases hd : dropDelimited w = ctD
          · rw [show [ctD].contains (dropDelimited w) = true by simp [hd]]
            simp [hiff.mpr hd, PMF.monad_pure_eq_pure, PMF.pure_map]
          · rw [show [ctD].contains (dropDelimited w) = false by simpa [beq_eq_false_iff_ne]]
            simp only [Bool.false_eq_true, ↓reduceIte, List.take_of_length_le (hsym _),
              Option.some_beq_some, beq_false_of_ne fun h => hd (hiff.mp h),
              OracleComp.interpret_pure, StateT.run_pure, PMF.monad_pure_eq_pure, PMF.pure_map]

private theorem eval_dem_phase {α : Type} (symBound : ℕ → List Bool → ℕ) (n : ℕ) (d : F.Desc)
    (x₁ x₂ : ℕ) (ctK k : List Bool) (bit : Bool) (log : List (List Bool))
    (ctStar : Option (List Bool))
    (hlog : (log = [] ∧ ctStar = none) ∨
      ∃ ctD, log = [ctD] ∧ ctStar = some (encProd encBits encBits (ctK, ctD)))
    (hsym : ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ symBound n ct)
    (prog : FunctionOracleComp TwinDHPKEOp α) (cache : List (List Bool × List Bool)) :
    ProbComp.eval ((OracleComp.interpret (demOuter E n k bit) ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (F.twinDHPKEDEMHandler E keyLen post symBound n d x₁ x₂ ctK)) prog).run cache)).run log) =
      ((OracleComp.interpret (demMemo F keyLen n d) (ProbOracleComp.simulate
        (F.routeDEMToTwinRO E post n d (x₁ : ZMod (F.order d)) (x₂ : ZMod (F.order d))
          ctK k ctStar) prog)).run cache).map fun p => (p, log) := by
  let hOuter : TwinDHPKEOp × List Bool →
      StateT (List (List Bool × List Bool) × List (List Bool)) PMF (List Bool) := fun req s =>
    (ProbComp.eval ((OracleComp.interpret (demOuter E n k bit)
      (F.twinDHPKEDEMHandler E keyLen post symBound n d x₁ x₂ ctK req s.1)).run s.2)).map
      fun z => (z.1.1, z.1.2, z.2)
  let hMemo : TwinDHPKEOp × List Bool → StateT (List (List Bool × List Bool)) PMF (List Bool) :=
    fun req c => (OracleComp.interpret (demMemo F keyLen n d)
      (F.routeDEMToTwinRO E post n d (x₁ : ZMod (F.order d)) (x₂ : ZMod (F.order d))
        ctK k ctStar req)).run c
  have hL : ProbComp.eval ((OracleComp.interpret (demOuter E n k bit) ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
        (F.twinDHPKEDEMHandler E keyLen post symBound n d x₁ x₂ ctK)) prog).run cache)).run log) =
      (ProbOracleComp.runWith hOuter prog (cache, log)).map fun z => ((z.1, z.2.1), z.2.2) := by
    simp only [runWith_norm]
    exact congrArg (PMF.map _) (congrArg (fun h => ProbOracleComp.runWith h prog (cache, log))
      (funext₂ fun req ⟨c, l⟩ => by simp only [hOuter, runWith_norm]; rfl))
  have hR : (OracleComp.interpret (demMemo F keyLen n d) (ProbOracleComp.simulate
      (F.routeDEMToTwinRO E post n d (x₁ : ZMod (F.order d)) (x₂ : ZMod (F.order d))
        ctK k ctStar) prog)).run cache = ProbOracleComp.runWith hMemo prog cache := by
    simp only [runWith_norm]
    exact congrArg (fun h => ProbOracleComp.runWith h prog cache)
      (funext₂ fun req c => by simp only [hMemo, runWith_norm])
  rw [hL, hR, ← ProbOracleComp.runWith_map_state hMemo hOuter (fun c => (c, log))
    (fun ⟨op, w⟩ c => by
      dsimp only [hOuter, hMemo]; cases op
      · rw [F.eval_demHandler_hash_step E keyLen post symBound n d x₁ x₂ ctK k bit log ctStar w c]
        simp only [pmf_norm]
      · rw [F.eval_demHandler_decrypt_step E keyLen post symBound n d x₁ x₂ ctK k bit log ctStar
          hlog hsym w c]
        simp only [pmf_norm]) prog cache]
  simp only [pmf_norm]

/-- Exact loss-`1` DEM game identity: running `twinDHPKEToDEM` inside `E.ccaOneTimeGame` produces
the exact distribution of `twinDHPKEDEMGame`. -/
theorem eval_twinDHPKEDEMGame (setupProb : ℕ → ProbComp F.Desc)
    (ctBound : ℕ → ℕ) (symBound : ℕ → List Bool → ℕ)
    (adversary : TwinDHPKEROMAdversary) (bit : Bool) (n : ℕ)
    (hct : E.CiphertextLengthLE n (ctBound n))
    (hsym : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ symBound n ct) :
    F.twinDHPKEDEMGame E keyLen post (fun n => ProbComp.eval (setupProb n)) adversary bit n =
      ProbComp.eval (E.ccaOneTimeGame
        (F.twinDHPKEToDEM E keyLen post setupProb ctBound symBound adversary) bit n) := by
  symm
  have hlift {α : Type} (k : List Bool) (p : ProbComp α) (l : List (List Bool)) :
      (OracleComp.interpret (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (E.oneTimeCCAOracle n k bit)) (ProbOracleComp.sample p)).run l = (·, l) <$> p := by
    simp [ProbOracleComp.interpret_sample, OracleComp.run_interpret_lift, ProbComp.unifFin]
  simp only [SymmetricCipher.ccaOneTimeGame, twinDHPKEToDEM, twinDHPKEDEMContinuation,
    demPhase1, demPhase2, twinDHPKEDEMGame, OracleComp.interpret_bind, StateT.run_bind, hlift,
    pmf_norm]
  rw [PMF.bind_comm]
  peel_binds d
  let _ : Fintype (F.Carrier d) := F.pkeFintypeCarrier d
  let _ : Fintype (TwinDH.TwinQuery (F.Carrier d)) := F.pkeFintypeTwinQuery d
  simp only [twinDHPKEDEMGameAt, PMF.monad_bind_eq_bind]
  rw [PMF.bind_comm (ProbComp.eval (E.keyGen n))]
  conv_rhs => rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  rw [PMF.bind_comm (ProbComp.eval (E.keyGen n))]
  conv_rhs => rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun y _ => ?_
  conv_rhs => rw [PMF.bind_comm]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  supp_cases hkeys [twinDHKEMKeyGenWordProb, F.smul_encode] with ⟨x₁, -, x₂, -, rfl⟩
  let ctK := F.encode d ((y : ZMod (F.order d)) • F.generator d)
  let pk := encTwinDHPKEPublicKey F.toPrimeOrderGroupFamily
    ⟨d, F.encode d ((x₁ : ZMod (F.order d)) • F.generator d),
      F.encode d ((x₂ : ZMod (F.order d)) • F.generator d)⟩
  have hctK : F.isElem (d, ctK) = true := F.isElem_encode d _
  have hlazy := RandomOracle.interpret_prob_eq_memoize_map (F.twinQueryKeyMap d)
    (List.ofFn : BitString (keyLen n) → List Bool)
    (fun _ => ProbComp.eval (ProbComp.uniform (BitString (keyLen n))))
    (fun _ => ProbComp.eval (BitString.sampleList (keyLen n)))
    (fun _ => by rw [BitString.eval_sampleList, BitString.uniformList, ProbComp.eval_uniform])
    (F.demROProg E post adversary bit n d (x₁ : ZMod (F.order d)) (x₂ : ZMod (F.order d)) pk ctK k)
  simp only [PMF.monad_bind_eq_bind, F.eval_demROProg_eager (hctK := hctK)] at hlazy
  rw [hlazy]
  simp only [F.smul_encode, demROProg, OracleComp.interpret_bind, StateT.run_bind, PMF.map_bind,
    PMF.monad_bind_eq_bind]
  rw [F.eval_dem_phase E keyLen post symBound n d x₁ x₂ ctK k bit [] none (Or.inl ⟨rfl, rfl⟩)
    (hsym k hk)]
  simp only [PMF.bind_map, Function.comp_def]
  refine PMF.bind_congr_on_support _ _ _ fun ⟨choice, cache₁⟩ _ => ?_
  by_cases hv : (choice.msg₀.length == n && choice.msg₁.length == n) = true
  · have henc : (E.oneTimeCCAOracle n k bit
        (false, encProd encBits encBits (choice.msg₀, choice.msg₁))).run [] =
      (E.encrypt n k (if bit then choice.msg₁ else choice.msg₀) >>= fun c => pure (c, [c])) := by
      simp [StateT.run, SymmetricCipher.oneTimeCCAOracle, encProd_apply, encBits_apply,
        undelimit_delimit_append, dropDelimited_delimit_append, hv]
    simp only [hv, ↓reduceIte, OracleComp.interpret_bind, OracleComp.interpret_map,
      ProbOracleComp.interpret_query, StateT.run_bind, StateT.run_map, henc,
      ProbOracleComp.interpret_sample, OracleComp.run_interpret_lift,
      ← OracleComp.evalWith_eq_interpret, pmf_norm]
    refine PMF.bind_congr_on_support _ _ _ fun ctD hctD => ?_
    rw [List.take_of_length_le (hct k hk _ (by cases bit <;> simp_all) ctD hctD),
      F.eval_dem_phase E keyLen post symBound n d x₁ x₂ ctK k bit [ctD]
        (some (encProd encBits encBits (ctK, ctD))) (Or.inr ⟨ctD, rfl, rfl⟩) (hsym k hk)]
    simp only [OracleComp.interpret_pure, StateT.run_pure, ProbComp.eval_pure, PMF.pure_bind,
      pmf_norm]
    rfl
  · simp [hv, pmf_norm, PMF.pure_map]

private structure DEMCall (G : DecodablePrimeOrderGroupFamily) where
  n : ℕ
  d : G.Desc
  x₁ : ℕ
  x₂ : ℕ
  ctK : List Bool
  op : TwinDHPKEOp
  arg : List Bool
  cache : List (List Bool × List Bool)

private enc_structure encDEMCall (G : DecodablePrimeOrderGroupFamily) : DEMCall G where
  n : encUnary, d : G.encDesc, x₁ : encNat, x₂ : encNat, ctK : encBits,
  op : (encFinEnum TwinDHPKEOp), arg : encBits, cache : (encList (encProd encBits encBits))

private theorem twinDHPKEDEMHandler_step_length_le {keyLen : ℕ → ℕ}
    {post : ℕ → List Bool → List Bool} {symBound : ℕ → List Bool → ℕ}
    {n : ℕ} {d : F.Desc} {x₁ x₂ : ℕ} {ctK : List Bool} {req : TwinDHPKEOp × List Bool}
    {cache : List (List Bool × List Bool)} {res : List Bool × List (List Bool × List Bool)}
    (hmem : res ∈ OracleComp.support
      (F.twinDHPKEDEMHandler E keyLen post symBound n d x₁ x₂ ctK req cache)) :
    res.2 = cache ∨ ∃ e : List Bool × List Bool, res.2 = e :: cache ∧
      (encProd encBits encBits e).length ≤ 2 * (req.2.length + (encTwinOracleQuery ⟨undelimit req.2,
        F.smul (d, x₁, undelimit req.2), F.smul (d, x₂, undelimit req.2)⟩).length) +
        keyLen n + 2 := by
  have hmemo (w : List Bool) (p : List Bool × List (List Bool × List Bool))
      (hp : p ∈ (ProbComp.eval (memoize (fun _ : List Bool => BitString.sampleList (keyLen n))
        w cache)).support) : p.2 = cache ∨ ∃ e : List Bool × List Bool, p.2 = e :: cache ∧
        (encProd encBits encBits e).length ≤ 2 * w.length + keyLen n + 2 := by
    rw [ProbComp.eval_memoize, RandomOracle.mem_support_memoize_iff] at hp
    rcases hp with ⟨_, hnext⟩ | ⟨_, hv, hnext⟩
    · exact Or.inl hnext
    · rw [BitString.eval_sampleList, BitString.mem_support_uniformList_iff] at hv
      exact Or.inr ⟨(w, p.1), hnext, by enc_len [encProd_apply, encBits_apply, hv]⟩
  rcases req with ⟨_ | _, w⟩ <;> dsimp only [twinDHPKEDEMHandler] at hmem <;> split_ifs at hmem
  · rw [ProbOracleComp.support_sample] at hmem
    rcases hmemo w res hmem with h | ⟨e, he, hl⟩
    · exact Or.inl h
    · exact Or.inr ⟨e, he, hl.trans (by dsimp only; omega)⟩
  · exact Or.inl (congrArg Prod.snd hmem)
  · rcases OracleComp.mem_supportWith_bind_iff.mp hmem with ⟨_, _, hres⟩
    exact Or.inl (congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hres))
  · rcases OracleComp.mem_supportWith_bind_iff.mp hmem with ⟨p, hp, hres⟩
    change p ∈ OracleComp.support (ProbOracleComp.sample _) at hp
    rw [ProbOracleComp.support_sample] at hp
    have hres2 : res.2 = p.2 := by
      simpa using congrArg Prod.snd (OracleComp.eq_of_mem_supportWith_pure hres)
    rcases hmemo _ p hp with h | ⟨e, he, hl⟩
    · exact Or.inl (hres2.trans h)
    · exact Or.inr ⟨e, hres2.trans he, hl.trans (by dsimp only; omega)⟩
  · exact Or.inl (congrArg Prod.snd hmem)

section DEMPPT

variable {keyLen : ℕ → ℕ} {post : ℕ → List Bool → List Bool} {symBound : ℕ → List Bool → ℕ}
  (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
  (hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
    (encProd encUnary encBits) encBits)
  (hsymBound : ComputableInPolyTime (fun p : ℕ × List Bool => symBound p.1 p.2)
    (encProd encUnary encBits) encUnary)
include hkeyLen hpost hsymBound

private theorem isOraclePPTOn_twinDHPKEDEMHandler :
    IsOraclePPTOn (encDEMCall F) (encProd encBits (encList (encProd encBits encBits)))
      (fun c => F.twinDHPKEDEMHandler E keyLen post symBound c.n c.d c.x₁ c.x₂ c.ctK
        (c.op, c.arg) c.cache) := by
  have hd : ComputableInPolyTime (fun c : DEMCall F => c.d) (encDEMCall F) F.encDesc := by polytime
  have harg : ComputableInPolyTime (fun c : DEMCall F => c.arg) (encDEMCall F) encBits := by
    polytime
  have hdec := twinOracleQueryDecoder.computableInPolyTime.comp harg
  have _ : ComputableInPolyTime (fun c : DEMCall F =>
      encTwinOracleQuery (twinOracleQueryDecoder.decode c.arg)) (encDEMCall F) encBits :=
    (ComputableInPolyTime.id'.encoding_comp (output := encTwinOracleQuery)).comp hdec
  have _ := F.computableInPolyTime_isElem_app hd (by polytime : ComputableInPolyTime
    (fun c : DEMCall F => (twinOracleQueryDecoder.decode c.arg).base) (encDEMCall F) encBits)
  have _ := F.computableInPolyTime_isElem_app hd (by polytime : ComputableInPolyTime
    (fun c : DEMCall F => (twinOracleQueryDecoder.decode c.arg).first) (encDEMCall F) encBits)
  have _ := F.computableInPolyTime_isElem_app hd (by polytime : ComputableInPolyTime
    (fun c : DEMCall F => (twinOracleQueryDecoder.decode c.arg).second) (encDEMCall F) encBits)
  have hu : ComputableInPolyTime (fun c : DEMCall F => undelimit c.arg) (encDEMCall F) encBits := by
    polytime
  have _ := F.computableInPolyTime_isElem_app hd hu
  have _ := (encTwinOracleQuery_mk_polyTime hu
    (by polytime : ComputableInPolyTime (fun c : DEMCall F => F.smul (c.d, c.x₁, undelimit c.arg))
      (encDEMCall F) encBits)
    (by polytime : ComputableInPolyTime (fun c : DEMCall F => F.smul (c.d, c.x₂, undelimit c.arg))
      (encDEMCall F) encBits)).encoding_comp
  refine IsOraclePPTOn.finite_cases (Operation := Bool) (input := encDEMCall F)
    (tagEncoding := encFinEnum TwinDHPKEOp) (tag := fun c => c.op)
    (branch := fun op c => F.twinDHPKEDEMHandler E keyLen post symBound c.n c.d c.x₁ c.x₂ c.ctK
      (op, c.arg) c.cache) (by polytime) fun op => ?_
  cases op <;> ppt [twinDHPKEDEMHandler]

private theorem isOraclePPTOn_twinDHPKEDEM_interpret {α β : Type}
    {encSrc : α ↪ List Bool} {encOut : β ↪ List Bool} {Caller : Type} {encIn : Caller ↪ List Bool}
    {program : α → FunctionOracleComp TwinDHPKEOp β} {n : Caller → ℕ} {d : Caller → F.Desc}
    {x₁ x₂ : Caller → ℕ} {ctK : Caller → List Bool} {prepare : Caller → α}
    {initial : Caller → List (List Bool × List Bool)}
    (hprogram : IsOraclePPTOn encSrc encOut program)
    (hn : ComputableInPolyTime n encIn encUnary) (hd : ComputableInPolyTime d encIn F.encDesc)
    (hx₁ : ComputableInPolyTime x₁ encIn encNat) (hx₂ : ComputableInPolyTime x₂ encIn encNat)
    (hctK : ComputableInPolyTime ctK encIn encBits)
    (hprepare : ComputableInPolyTime prepare encIn encSrc)
    (hinitial : ComputableInPolyTime initial encIn (encList (encProd encBits encBits))) :
    IsOraclePPTOn encIn (encProd encOut (encList (encProd encBits encBits))) (fun c =>
      (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (F.twinDHPKEDEMHandler E keyLen post symBound (n c) (d c) (x₁ c) (x₂ c) (ctK c)))
        (program (prepare c))).run (initial c)) := by
  have hqPoly : ComputableInPolyTime (fun p : Caller × List Bool => encTwinOracleQuery
      ⟨undelimit p.2, F.smul (d p.1, x₁ p.1, undelimit p.2), F.smul (d p.1, x₂ p.1, undelimit p.2)⟩)
      (encProd encIn encBits) encBits :=
    (encTwinOracleQuery_mk_polyTime
      (by polytime : ComputableInPolyTime (fun p : Caller × List Bool => undelimit p.2)
        (encProd encIn encBits) encBits)
      (by polytime : ComputableInPolyTime (fun p : Caller × List Bool =>
        F.smul (d p.1, x₁ p.1, undelimit p.2)) (encProd encIn encBits) encBits)
      (by polytime : ComputableInPolyTime (fun p : Caller × List Bool =>
        F.smul (d p.1, x₂ p.1, undelimit p.2)) (encProd encIn encBits) encBits)).encoding_comp
  have _ : PolyBounded (fun p : Caller × List Bool => (encProd encIn encBits p).length) (fun p =>
      (encTwinOracleQuery ⟨undelimit p.2, F.smul (d p.1, x₁ p.1, undelimit p.2),
        F.smul (d p.1, x₂ p.1, undelimit p.2)⟩).length) := by
    simpa [encBits_apply] using hqPoly.polyBounded_length
  have _ : PolyBounded (fun p : Caller × List Bool => (encProd encIn encBits p).length)
      (fun p => keyLen (n p.1)) := by
    simpa [encUnary_apply] using (hkeyLen.comp (by polytime :
      ComputableInPolyTime (fun p : Caller × List Bool => n p.1)
        (encProd encIn encBits) encUnary)).polyBounded_length
  have _ : PolyBounded (fun p : Caller × List Bool => (encProd encIn encBits p).length)
      (fun p => p.2.length) := by
    simpa [encBits_apply] using
      (by polytime : ComputableInPolyTime Prod.snd (encProd encIn encBits)
        encBits).polyBounded_length
  refine hprogram.run_interpret_preprocess_open_of_cons_le
    (entryEncoding := encProd encBits encBits)
    (entryBound := fun c w => 2 * (w.length + (encTwinOracleQuery ⟨undelimit w,
      F.smul (d c, x₁ c, undelimit w), F.smul (d c, x₂ c, undelimit w)⟩).length) +
      keyLen (n c) + 2) hprepare
    ((F.isOraclePPTOn_twinDHPKEDEMHandler E hkeyLen hpost hsymBound).preprocess
      (prepare := fun (((c, (op, w), tab)) :
          Caller × ((TwinDHPKEOp × List Bool) × List (List Bool × List Bool))) =>
        (⟨n c, d c, x₁ c, x₂ c, ctK c, op, w, tab⟩ : DEMCall F))
      (by realize_ppt [encHandlerCall]))
    hinitial (by growth_poly) (fun _ _ _ _ hmem => F.twinDHPKEDEMHandler_step_length_le E hmem)

@[local fun_prop]
private theorem isOraclePPTOn_demPhase1 {adversary : TwinDHPKEROMAdversary} (hA : adversary.IsPPT)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {d : α → F.Desc}
    {keys : α → TwinDHKEMKeyPair} {ctK : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input F.encDesc)
    (hkeys : ComputableInPolyTime keys input encTwinDHKEMKeyPair)
    (hctK : ComputableInPolyTime ctK input encBits) :
    IsOraclePPTOn input
      (encProd (Encryption.encChoiceOut encBits) (encList (encProd encBits encBits)))
      (fun a => F.demPhase1 E keyLen post symBound adversary (n a) (d a) (keys a) (ctK a)) := by
  have hpk : ComputableInPolyTime (fun a => encTwinDHPKEPublicKey F.toPrimeOrderGroupFamily
      ⟨d a, (keys a).leftPublic, (keys a).rightPublic⟩) input encBits := by
    simp_rw [encTwinDHPKEPublicKey_eq_bits]; polytime
  exact F.isOraclePPTOn_twinDHPKEDEM_interpret E hkeyLen hpost hsymBound hA.choose.on
    hn hd (by polytime) (by polytime) hctK (hn.prod hpk) (ComputableInPolyTime.const [])

@[local fun_prop]
private theorem isOraclePPTOn_demPhase2 {adversary : TwinDHPKEROMAdversary} (hA : adversary.IsPPT)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {d : α → F.Desc}
    {keys : α → TwinDHKEMKeyPair} {ctK state ctD : α → List Bool}
    {cache : α → List (List Bool × List Bool)}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input F.encDesc)
    (hkeys : ComputableInPolyTime keys input encTwinDHKEMKeyPair)
    (hctK : ComputableInPolyTime ctK input encBits)
    (hstate : ComputableInPolyTime state input encBits)
    (hctD : ComputableInPolyTime ctD input encBits)
    (hcache : ComputableInPolyTime cache input (encList (encProd encBits encBits))) :
    IsOraclePPTOn input (encProd encBool (encList (encProd encBits encBits)))
      (fun a => F.demPhase2 E keyLen post symBound adversary (n a) (d a) (keys a) (ctK a)
        (state a) (ctD a) (cache a)) :=
  F.isOraclePPTOn_twinDHPKEDEM_interpret E hkeyLen hpost hsymBound hA.guess
    hn hd (by polytime) (by polytime) hctK
    (prepare := fun a => (n a, state a, encProd encBits encBits (ctK a, ctD a)))
    (hn.prod (hstate.prod (by polytime))) hcache

private theorem isOraclePPTOn_twinDHPKEDEMContinuation {ctBound : ℕ → ℕ}
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    {adversary : TwinDHPKEROMAdversary} (hA : adversary.IsPPT)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {d : α → F.Desc}
    {keys : α → TwinDHKEMKeyPair} {ctK : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary) (hd : ComputableInPolyTime d input F.encDesc)
    (hkeys : ComputableInPolyTime keys input encTwinDHKEMKeyPair)
    (hctK : ComputableInPolyTime ctK input encBits) :
    IsOraclePPTOn input encBool (fun a =>
      F.twinDHPKEDEMContinuation E keyLen post ctBound symBound adversary
        (n a) (d a) (keys a) (ctK a)) := by
  ppt [twinDHPKEDEMContinuation]

attribute [local fun_prop] isOraclePPTOn_twinDHPKEDEMContinuation

/-- Uniform strict oracle-PPT certificate for the lazy-RO DEM reduction `twinDHPKEToDEM`. -/
theorem isOraclePPT_twinDHPKEToDEM {setupProb : ℕ → ProbComp F.Desc} {ctBound : ℕ → ℕ}
    (hsetup : IsPPTOn encUnary F.encDesc setupProb)
    (hctBound : ComputableInPolyTime ctBound encUnary encUnary)
    {adversary : TwinDHPKEROMAdversary} (hA : adversary.IsPPT) :
    IsOraclePPT encBool
      (F.twinDHPKEToDEM E keyLen post setupProb ctBound symBound adversary) := by
  have _ := F.isPPTOn_twinDHKEMKeyGenWordProb
    (encIn := encProd (encProd encUnary encBits) F.encDesc)
    (n := fun p => p.1.1) (d := fun p => p.2) (by polytime) (by polytime)
  ppt [twinDHPKEToDEM]

end DEMPPT

end DEMHop

/-! ### Concrete and asymptotic ROM IND-CCA2 security bounds -/

section SecurityBounds

variable (E : SymmetricCipher) (keyLen : ℕ → ℕ) (post : ℕ → List Bool → List Bool)
  (setupProb : ℕ → ProbComp F.Desc) (ctBound : ℕ → ℕ) (symBound : ℕ → List Bool → ℕ)
  (adversary : TwinDHPKEROMAdversary)

/-- Unregistered intermediate step toward #11843 (not a registered cited result):
concrete KEM–DEM ROM IND-CCA2 bound comparing Twin-DH PKE distinguishing advantage against twice
the Twin-DH KEM ROM IND-CCA advantage of `twinDHPKEToKEMHiddenBit` plus the one-time symmetric CCA
advantage of `twinDHPKEToDEM`. -/
theorem advantage_twinDHPKECCAWordGame_le_two_mul (n : ℕ)
    (hlaw : (BitString.uniformList (keyLen n)).map (post n) = ProbComp.eval (E.keyGen n))
    (hct : E.CiphertextLengthLE n (ctBound n))
    (hsym : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ symBound n ct) :
    let setup := fun k => ProbComp.eval (setupProb k)
    Game.advantage (F.twinDHPKECCAWordGame E keyLen post setup adversary false n)
        (F.twinDHPKECCAWordGame E keyLen post setup adversary true n) ≤
      2 * Game.advantage
        (F.twinDHKEMCCAWordGame setup keyLen
          (twinDHPKEToKEMHiddenBit E keyLen post adversary) true n)
        (F.twinDHKEMCCAWordGame setup keyLen
          (twinDHPKEToKEMHiddenBit E keyLen post adversary) false n) +
      Game.advantage
        (ProbComp.eval (E.ccaOneTimeGame
          (F.twinDHPKEToDEM E keyLen post setupProb ctBound symBound adversary) false n))
        (ProbComp.eval (E.ccaOneTimeGame
          (F.twinDHPKEToDEM E keyLen post setupProb ctBound symBound adversary) true n)) := by
  intro setup
  have h := Game.advantage_le_two_mul_uniform_bool_xor
    (fun b => F.twinDHKEMCCAWordGame setup keyLen
      (twinDHPKEToKEM E keyLen post adversary b) true n)
    (fun b => F.twinDHKEMCCAWordGame setup keyLen
      (twinDHPKEToKEM E keyLen post adversary b) false n)
  rw [← F.eval_twinDHKEMCCAWordGame_toKEMHiddenBit E keyLen post setup adversary true n,
    ← F.eval_twinDHKEMCCAWordGame_toKEMHiddenBit E keyLen post setup adversary false n,
    F.eval_twinDHKEMCCAWordGame_toKEM_true, F.eval_twinDHKEMCCAWordGame_toKEM_true,
    F.eval_twinDHKEMCCAWordGame_toKEM_false E keyLen post setup adversary false n hlaw,
    F.eval_twinDHKEMCCAWordGame_toKEM_false E keyLen post setup adversary true n hlaw] at h
  dsimp only [setup] at h ⊢
  rw [F.eval_twinDHPKEDEMGame E keyLen post setupProb ctBound symBound adversary false n hct hsym,
    F.eval_twinDHPKEDEMGame E keyLen post setupProb ctBound symBound adversary true n hct hsym] at h
  exact h

/-- Unregistered intermediate step toward #11843 (not a registered cited result):
concrete expected-inverse-order `WordCDH` + DEM bound under per-stage query budgets `(q₁, q₂)`
(`Q = q₁ + q₂`, `+ 16 / 2 ^ n` fair-coin `sampleExp` loss). -/
theorem advantage_twinDHPKECCAWordGame_le_expected_inv_order {n q₁ q₂ : ℕ}
    (hlaw : (BitString.uniformList (keyLen n)).map (post n) = ProbComp.eval (E.keyGen n))
    (hct : E.CiphertextLengthLE n (ctBound n))
    (hsym : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ symBound n ct)
    (hchoose : ∀ pk, (adversary.choose n pk).IsQueryBounded q₁)
    (hguess : ∀ state ct, (adversary.guess n state ct).IsQueryBounded q₂) :
    let setup := fun k => ProbComp.eval (setupProb k)
    let kemAdv := twinDHPKEToKEMHiddenBit E keyLen post adversary
    Game.advantage (F.twinDHPKECCAWordGame E keyLen post setup adversary false n)
        (F.twinDHPKECCAWordGame E keyLen post setup adversary true n) ≤
      2 * (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          (F.strongTwinDHToCDHWord (F.twinDHKEMToStrongTwinDHWord keyLen kemAdv)) n) +
        ((q₁ + q₂ : ℕ) : ℝ≥0) * (∑' d, setup n d * (F.order d : ℝ≥0∞)⁻¹).toNNReal +
        8 / 2 ^ n) +
      Game.advantage
        (ProbComp.eval (E.ccaOneTimeGame
          (F.twinDHPKEToDEM E keyLen post setupProb ctBound symBound adversary) false n))
        (ProbComp.eval (E.ccaOneTimeGame
          (F.twinDHPKEToDEM E keyLen post setupProb ctBound symBound adversary) true n)) := by
  intro setup kemAdv
  refine (F.advantage_twinDHPKECCAWordGame_le_two_mul E keyLen post setupProb ctBound symBound
    adversary n hlaw hct hsym).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      le_rfl)
  exact F.advantage_twinDHKEMCCAWordGame_le_expected_inv_order setup keyLen kemAdv
    fun _ _ _ _ _ _ _ => isQueryBounded_twinDHPKEToKEMHiddenBit E keyLen post adversary n q₁ q₂ _
      hchoose hguess

/-- Unregistered intermediate step toward #11843 (not a registered cited result):
concrete `WordCDH` + DEM bound over any positive group-order lower bound `m ≤ F.order d` on
`setupProb n` with per-stage query budgets `(q₁, q₂)`. -/
theorem advantage_twinDHPKECCAWordGame_le_cdhWordGame {n m q₁ q₂ : ℕ} (hm0 : 0 < m)
    (hm : ∀ d ∈ (ProbComp.eval (setupProb n)).support, m ≤ F.order d)
    (hlaw : (BitString.uniformList (keyLen n)).map (post n) = ProbComp.eval (E.keyGen n))
    (hct : E.CiphertextLengthLE n (ctBound n))
    (hsym : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ symBound n ct)
    (hchoose : ∀ pk, (adversary.choose n pk).IsQueryBounded q₁)
    (hguess : ∀ state ct, (adversary.guess n state ct).IsQueryBounded q₂) :
    let setup := fun k => ProbComp.eval (setupProb k)
    let kemAdv := twinDHPKEToKEMHiddenBit E keyLen post adversary
    Game.advantage (F.twinDHPKECCAWordGame E keyLen post setup adversary false n)
        (F.twinDHPKECCAWordGame E keyLen post setup adversary true n) ≤
      2 * (Game.succProbability (F.toPrimeOrderGroupFamily.cdhWordGame setup
          (F.strongTwinDHToCDHWord (F.twinDHKEMToStrongTwinDHWord keyLen kemAdv)) n) +
        ((q₁ + q₂ : ℕ) : ℝ≥0) / (m : ℝ≥0) + 8 / 2 ^ n) +
      Game.advantage
        (ProbComp.eval (E.ccaOneTimeGame
          (F.twinDHPKEToDEM E keyLen post setupProb ctBound symBound adversary) false n))
        (ProbComp.eval (E.ccaOneTimeGame
          (F.twinDHPKEToDEM E keyLen post setupProb ctBound symBound adversary) true n)) := by
  intro setup kemAdv
  refine (F.advantage_twinDHPKECCAWordGame_le_two_mul E keyLen post setupProb ctBound symBound
    adversary n hlaw hct hsym).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      le_rfl)
  exact F.advantage_twinDHKEMCCAWordGame_le_cdhWordGame setup keyLen kemAdv hm0 hm
    fun _ _ _ _ _ _ _ => isQueryBounded_twinDHPKEToKEMHiddenBit E keyLen post adversary n q₁ q₂ _
      hchoose hguess

/-- Unregistered intermediate step toward #11843 (not a registered cited result):
concrete typed `CDH` + DEM bound over any positive group-order lower bound `m ≤ F.order d` on
`setupProb n` with per-stage query budgets `(q₁, q₂)`. -/
theorem advantage_twinDHPKECCAWordGame_le_cdhGame {n m q₁ q₂ : ℕ} (hm0 : 0 < m)
    (hm : ∀ d ∈ (ProbComp.eval (setupProb n)).support, m ≤ F.order d)
    (hlaw : (BitString.uniformList (keyLen n)).map (post n) = ProbComp.eval (E.keyGen n))
    (hct : E.CiphertextLengthLE n (ctBound n))
    (hsym : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ symBound n ct)
    (hchoose : ∀ pk, (adversary.choose n pk).IsQueryBounded q₁)
    (hguess : ∀ state ct, (adversary.guess n state ct).IsQueryBounded q₂) :
    let setup := fun k => ProbComp.eval (setupProb k)
    let kemAdv := twinDHPKEToKEMHiddenBit E keyLen post adversary
    Game.advantage (F.twinDHPKECCAWordGame E keyLen post setup adversary false n)
        (F.twinDHPKECCAWordGame E keyLen post setup adversary true n) ≤
      2 * (Game.succProbability (F.toPrimeOrderGroupFamily.cdhGame setup
          (F.strongTwinDHToTypedCDH (F.twinDHKEMToStrongTwinDHWord keyLen kemAdv)) n) +
        ((q₁ + q₂ : ℕ) : ℝ≥0) / (m : ℝ≥0) + 8 / 2 ^ n) +
      Game.advantage
        (ProbComp.eval (E.ccaOneTimeGame
          (F.twinDHPKEToDEM E keyLen post setupProb ctBound symBound adversary) false n))
        (ProbComp.eval (E.ccaOneTimeGame
          (F.twinDHPKEToDEM E keyLen post setupProb ctBound symBound adversary) true n)) := by
  intro setup kemAdv
  refine (F.advantage_twinDHPKECCAWordGame_le_two_mul E keyLen post setupProb ctBound symBound
    adversary n hlaw hct hsym).trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      le_rfl)
  exact F.advantage_twinDHKEMCCAWordGame_le_cdhGame setup keyLen kemAdv hm0 hm
    fun _ _ _ _ _ _ _ => isQueryBounded_twinDHPKEToKEMHiddenBit E keyLen post adversary n q₁ q₂ _
      hchoose hguess

end SecurityBounds

section Asymptotic

variable {F : DecodablePrimeOrderGroupFamily} {E : SymmetricCipher}
  {setupProb : ℕ → ProbComp F.Desc} {keyLen : ℕ → ℕ} {post : ℕ → List Bool → List Bool}

private theorem exists_desc_length_bound (hsetup : IsPPTOn encUnary F.encDesc setupProb) :
    ∃ L : ℕ → ℕ, PolynomiallyBounded L ∧
      ∀ n, ∀ d ∈ (ProbComp.eval (setupProb n)).support, (F.encDesc d).length ≤ L n := by
  obtain ⟨c, k, hlen⟩ := hsetup.length_le
  exact ⟨fun n => c * (n + 1) ^ k, by fun_prop, fun n d hd => by
    simpa [encUnary_apply] using hlen n d hd⟩

variable (hsetup : IsPPTOn encUnary F.encDesc setupProb)
  (hkeyLen : ComputableInPolyTime keyLen encUnary encUnary)
  (hpost : ComputableInPolyTime (fun p : ℕ × List Bool => post p.1 p.2)
    (encProd encUnary encBits) encBits)
  (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (post n) = ProbComp.eval (E.keyGen n))
include hsetup hkeyLen hpost hlaw

/-- **ROM KEM–DEM composition for Twin-DH PKE:** `TwinDHKEMROMINDCCA` combined with
`E.OneTimeINDCCA` implies `TwinDHPKEROMINDCCA`. -/
private theorem TwinDHKEMROMINDCCA.twinDHPKEROMINDCCA
    (hkem : F.TwinDHKEMROMINDCCA (fun n => ProbComp.eval (setupProb n)) keyLen)
    (hdem : E.OneTimeINDCCA) :
    F.TwinDHPKEROMINDCCA E keyLen post (fun n => ProbComp.eval (setupProb n)) := by
  intro adversary hA
  obtain ⟨ctBound, hctPoly, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨symBound, hsymPoly, hsym⟩ := E.exists_decryption_length_bound
  have hk := hkem (twinDHPKEToKEMHiddenBit E keyLen post adversary)
    (isOraclePPT_twinDHPKEToKEMHiddenBit E hkeyLen hpost hA)
  have hd := hdem (F.twinDHPKEToDEM E keyLen post setupProb ctBound symBound adversary)
    (F.isOraclePPT_twinDHPKEToDEM E hkeyLen hpost hsymPoly hsetup hctPoly hA)
  negligible using fun n =>
    F.advantage_twinDHPKECCAWordGame_le_two_mul E keyLen post setupProb ctBound symBound adversary
      n (hlaw n) (hct n) (hsym n)

/-- Unregistered intermediate step toward #11843, not a registered cited result:
from the registered assumptions `WordCDH` and `OneTimeINDCCA`, derives `F.TwinDHPKEROMINDCCA`
under uniform strict-(oracle-)PPT setup, poly-time `keyLen`/`post`, and matching key-generation
law (Cash–Kiltz–Shoup / `[BonehShoup2023]` citation locators and `CslibFrontierResults/`
registration remain deferred to #11843). -/
theorem WordCDH.twinDHPKEROMINDCCA
    (hWordCDH : F.toPrimeOrderGroupFamily.WordCDH (fun n => ProbComp.eval (setupProb n)))
    (hdem : E.OneTimeINDCCA) :
    F.TwinDHPKEROMINDCCA E keyLen post (fun n => ProbComp.eval (setupProb n)) := by
  obtain ⟨L, hL, hDesc⟩ := exists_desc_length_bound hsetup
  exact (WordCDH.twinDHKEMROMINDCCA hWordCDH hL hDesc hkeyLen).twinDHPKEROMINDCCA
    hsetup hkeyLen hpost hlaw hdem

/-- Unregistered intermediate step toward #11843, not a registered cited result:
from the registered assumptions `CDH` and `OneTimeINDCCA`, derives `F.TwinDHPKEROMINDCCA` under
uniform strict-(oracle-)PPT setup, poly-time `keyLen`/`post`, and matching key-generation law
(citation locators and `CslibFrontierResults/` registration remain deferred to #11843). -/
theorem CDH.twinDHPKEROMINDCCA
    (hCDH : F.toPrimeOrderGroupFamily.CDH (fun n => ProbComp.eval (setupProb n)))
    (hdem : E.OneTimeINDCCA) :
    F.TwinDHPKEROMINDCCA E keyLen post (fun n => ProbComp.eval (setupProb n)) := by
  obtain ⟨L, hL, hDesc⟩ := exists_desc_length_bound hsetup
  exact (CDH.twinDHKEMROMINDCCA hCDH hL hDesc hkeyLen).twinDHPKEROMINDCCA
    hsetup hkeyLen hpost hlaw hdem

/-- Unregistered intermediate step toward #11843, not a registered cited result:
from the registered assumptions `CDH` and `OneTimeAuthenticatedEncryption` (via
`OneTimeAuthenticatedEncryption.oneTimeINDCCA`), derives `F.TwinDHPKEROMINDCCA` under uniform
strict-(oracle-)PPT setup, poly-time `keyLen`/`post`, and matching key-generation law (citation
locators and `CslibFrontierResults/` registration remain deferred to #11843). -/
theorem CDH.twinDHPKEROMINDCCA_of_oneTimeAE
    (hCDH : F.toPrimeOrderGroupFamily.CDH (fun n => ProbComp.eval (setupProb n)))
    (hAE : E.OneTimeAuthenticatedEncryption) :
    F.TwinDHPKEROMINDCCA E keyLen post (fun n => ProbComp.eval (setupProb n)) :=
  CDH.twinDHPKEROMINDCCA hsetup hkeyLen hpost hlaw hCDH hAE.oneTimeINDCCA

end Asymptotic

end Cslib.Crypto.DecodablePrimeOrderGroupFamily
