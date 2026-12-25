/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid.DEMCCA
import CslibFrontier.Crypto.Computational.Encryption.DecryptionBound
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.RealizeOraclePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Adaptive CCA security of hybrid encryption

The KEM key is postprocessed by a native function whose uniform-seed law is exactly the
symmetric cipher's actual key generator. The two KEM hops surround the actual-key DEM game.
Challenge messages have length exactly the security parameter, as in `SymmetricCipher`.
The conclusion is `INDCCA2On` with this admissibility rule, not unrestricted `WordINDCCA2`.

The results are steps toward [BonehShoup2023], Exercise 12.5(a), printed p. 513, not the exercise
itself. The proof constructs both reductions, a KEM distinguisher and a one-time symmetric CCA
adversary, with their efficiency certificates, and enforces the KEM ciphertext space `ctSpace`
(`C_kem`) in both `kemCCAContinuation` and `hybridDecrypt` (as well as in the reductions), so a
KEM that is secure on `C_kem` is never queried outside `C_kem`. On the KEM side, however,
`kemCCARealGame` and `kemCCAIdealGame` still strengthen the exercise's printed KEM game (p. 513) by
giving the distinguisher `(pk, (k, ct))`, where the printed challenger sends only the key and the
encapsulation (#5293; as the `KEMINDCPA` counterexample shows, hybrid security needs `pk`).
On the DEM side, `SymmetricCipher.ctSpace` models the ciphertext space `C` (by
`decrypt_eq_none_of_ctSpace_eq_false`, `decrypt` returns `none` outside `C`, which the oracle
encodes as `[]`), so `SymmetricCipher.OneTimeINDCCA` matches Attack Game 9.2 (printed p. 362) on
an efficiently recognizable `C` (default `C` is all words).

The source's uniform key space is represented by uniform `keyLen n`-bit seeds followed by `F n`.
An exact sampler identity relates this distribution to `E.keyGen n`; no uniformity of encoded
symmetric keys is assumed. Both KEM games retain their existing postchallenge decapsulation
schedule. The reduction answers the distinguished component locally before and after its own
hybrid challenge; other components use bounded external replies. The real-hop commutation is
conditional on the same original keypair and uses supported KEM correctness.

Security and perfect correctness are distinct. Correctness additionally needs postprocessed real
encapsulation keys in the DEM's support. A total saved-coins evaluator supplies this for all seeds;
a simple fixed-width key split instead needs a supported real-key length contract.

## Main definitions

* `Cslib.Crypto.Encryption.hybridKEMCCAHandler`: canonical parsing and bounded decapsulation.
* `Cslib.Crypto.Encryption.hybridKEMCCAContinuation`: both adaptive hybrid phases.
* `Cslib.Crypto.Encryption.hybridToKEMCCA`: the fixed-bit KEM reduction.
* `Cslib.Crypto.Encryption.hybridToKEMCCAHiddenBit`: the single reduction for the factor-two bound.

## Main results

* `Cslib.Crypto.Encryption.eval_kemCCARealGame_hybridToKEMCCA`,
  `Cslib.Crypto.Encryption.eval_kemCCAIdealGame_hybridToKEMCCA`: exact actual-game identities.
* `Cslib.Crypto.Encryption.advantage_hybridCCA_le_two_mul_oneTime`,
  `Cslib.Crypto.Encryption.exists_hybridCCA_explicit_reductions`: explicit combined concrete
  `2 * KEM + one-time DEM` bound directly on `hybridToKEMCCAHiddenBit` and
  `hybridToOneTimeCCAAdversary`, quantifying the polynomial length bounds before `∀ adversary`
  (a step toward Exercise 12.5(a)).
* `Cslib.Crypto.Encryption.hybrid_indcca2On`: n-bit-message adaptive CCA security (a step toward
  Exercise 12.5(a)).
* `Cslib.Crypto.Encryption.isPPTOn_hybridCCAGame`: native honest-game runtime.
* `Cslib.Crypto.Encryption.hybridDecrypt_postprocessed_hybridEncrypt`: separate supported-key
  correctness.

## References

* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Exercise 12.5(a), printed p. 513.
-/

@[expose] public section

namespace Cslib.Crypto.Encryption

open Probability Turing.MultiTapeTM

/-- Decrypt the distinguished component locally under the shown, postprocessed key when in
`ctSpace`. Other canonical in-space components use a bounded decapsulation reply, preserving
rejection and empty keys. This handler never queries outside `ctSpace` or on the distinguished KEM
ciphertext. -/
noncomputable def hybridKEMCCAHandler (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (F : ℕ → List Bool → List Bool) (decBound : ℕ → List Bool → ℕ)
    (n : ℕ) (key ctK : List Bool) (request : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  if encProd encBits encBits (undelimit request.2, dropDelimited request.2) == request.2 &&
      ctSpace n (undelimit request.2) then
    if undelimit request.2 == ctK then
      pure (encSilentOption encBits (E.decrypt n key (dropDelimited request.2)))
    else do
      let reply ← List.take (decBound n (undelimit request.2)) <$>
        ProbOracleComp.query ((), undelimit request.2)
      return encSilentOption encBits (((Decoder.option Decoder.bits).decode reply).elim none
        (fun k => E.decrypt n (F n k) (dropDelimited request.2)))
  else pure []

/-- Simulate the two public-key phases using the shown key and ciphertext. The same local
key override is present before challenge selection. After encryption, only the exact full
challenge word is rejected; a different in-space KEM component with the same DEM component is
allowed. -/
noncomputable def hybridKEMCCAContinuation (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (F : ℕ → List Bool → List Bool) (decBound : ℕ → List Bool → ℕ)
    (adversary : WordCCA2Adversary) (bit : Bool) (n : ℕ) (pk key ctK : List Bool) :
    FunctionOracleComp Unit Bool := do
  let handler := hybridKEMCCAHandler E ctSpace F decBound n key ctK
  let choice ← ProbOracleComp.simulate handler (adversary.choose n pk)
  if choice.msg₀.length == n && choice.msg₁.length == n then
    let ctD ← ProbOracleComp.sample
      (E.encrypt n key (if bit then choice.msg₁ else choice.msg₀))
    let ct := encProd encBits encBits (ctK, ctD)
    ProbOracleComp.simulate
      (fun request => if request.2 == ct then pure [] else handler request)
      (adversary.guess n choice.state ct)
  else pure false

/-- Fixed-bit KEM distinguisher. The input is the existing `(pk, (shownKey, ctK))` encoding;
no secret key is available to the reduction. -/
noncomputable def hybridToKEMCCA (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (F : ℕ → List Bool → List Bool) (decBound : ℕ → List Bool → ℕ)
    (adversary : WordCCA2Adversary) (bit : Bool) : OracleDistinguisher := fun n input =>
  hybridKEMCCAContinuation E ctSpace F decBound adversary bit n (undelimit input)
    (F n (undelimit (dropDelimited input))) (dropDelimited (dropDelimited input))

/-- An actual decapsulation reply is fully read. Neither the `ctSpace` guard nor the source KEM
challenge exclusion interferes, since out-of-space words and the distinguished component are
handled locally in both phases. -/
theorem run_hybridKEMCCAHandler (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (F : ℕ → List Bool → List Bool)
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (n : ℕ) (sk key ctK : List Bool)
    (hbound : ∀ ct, (encSilentOption encBits (decaps n sk ct)).length ≤ decBound n ct)
    (request : Unit × List Bool) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase2Oracle encBits
          (fun n sk q => if ctSpace n q then decaps n sk q else none) n sk ctK))
      (hybridKEMCCAHandler E ctSpace F decBound n key ctK request)).run () =
      pure (encSilentOption encBits (hybridDecrypt ctSpace
        (fun n sk ct => if ct == ctK then some key else (decaps n sk ct).map (F n))
        E.decrypt n sk request.2), ()) := by
  simp only [hybridKEMCCAHandler, hybridDecrypt]
  split_ifs with hc hk <;> try rfl
  simp only [Bool.and_eq_true] at hc
  simp only [OracleComp.interpret_bind, StateT.run_bind, OracleComp.interpret_map,
    ProbOracleComp.interpret_query, StateT.run_map]
  simp only [StateT.run, cca2Phase2Oracle, hk, hc.2, Bool.false_eq_true, ↓reduceIte, map_pure,
    pure_bind, List.take_of_length_le (hbound _), Decoder.decode_enc, OracleComp.interpret_pure]
  cases decaps n sk (undelimit request.2) <;> rfl

private theorem eval_kemCCAContinuation_hybridToKEMCCA (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool) (F : ℕ → List Bool → List Bool)
    (decaps decaps' : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (adversary : WordCCA2Adversary)
    (bit : Bool) (n : ℕ) (pk sk raw ctK : List Bool)
    (hbound : ∀ ct, (encSilentOption encBits (decaps n sk ct)).length ≤ decBound n ct)
    (hdec : ∀ ct, ctSpace n ct = true →
      decaps' n sk ct = if ct == ctK then some (F n raw) else (decaps n sk ct).map (F n)) :
    ProbComp.eval (kemCCAContinuation ctSpace decaps
      (hybridToKEMCCA E ctSpace F decBound adversary bit) n sk pk raw ctK) =
      ProbComp.eval (cca2GameOn (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits
        (fun _ => pure (pk, sk))
        (fun n _ msg => (fun ct => encProd encBits encBits (ctK, ct)) <$> E.encrypt n (F n raw) msg)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary bit n) := by
  have hstep (req : Unit × List Bool) (s : Unit) :
      ProbOracleComp.runWith (fun q s => ProbComp.eval (cca2Phase2Oracle encBits
          (fun n sk q => if ctSpace n q then decaps n sk q else none) n sk ctK q s))
        (hybridKEMCCAHandler E ctSpace F decBound n (F n raw) ctK req) s =
      PMF.pure
        (encSilentOption encBits (hybridDecrypt ctSpace decaps' E.decrypt n sk req.2), s) := by
    cases s
    have h := congrArg ProbComp.eval
      (run_hybridKEMCCAHandler E ctSpace F decaps decBound n sk (F n raw) ctK hbound req)
    simp only [runWith_norm, pmf_norm] at h
    refine h.trans (congrArg (fun x => PMF.pure (encSilentOption encBits x, ())) ?_)
    simp only [hybridDecrypt]
    split <;> [rw [hdec _ (Bool.and_eq_true _ _ |>.mp ‹_›).2]; rfl]
  simp only [kemCCAContinuation, hybridToKEMCCA, hybridKEMCCAContinuation, cca2GameOn,
    cca2Phase1Oracle, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, runWith_norm, pmf_norm, hstep]
  congr 1 with choice : 1
  by_cases hv : (choice.msg₀.length == n && choice.msg₁.length == n) = true
  · simp only [hv, ↓reduceIte, runWith_norm, pmf_norm]
    congr 1 with ctD : 1
    congr 2
    funext req s
    by_cases hct : (req.2 == delimit ctK ++ ctD) = true
    · simp only [cca2Phase2Oracle, hct, ↓reduceIte, runWith_norm, pmf_norm]
    · simp only [hct, Bool.false_eq_true, ↓reduceIte, hstep]
      simp only [cca2Phase2Oracle, hct, Bool.false_eq_true, ↓reduceIte, pmf_norm]
  · simp only [hv, Bool.false_eq_true, ↓reduceIte, runWith_norm, pmf_norm]

/-- The ideal KEM hop uses the actual DEM sampler, through an exact postprocessing law.
The original keypair and encapsulation retain their joint distribution. -/
theorem eval_kemCCAIdealGame_hybridToKEMCCA (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (adversary : WordCCA2Adversary)
    (bit : Bool) (n : ℕ)
    (hlaw : (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hbound : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ct, (encSilentOption encBits (decaps n keys.2 ct)).length ≤ decBound n ct) :
    ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
      (hybridToKEMCCA E ctSpace F decBound adversary bit) n) =
      ProbComp.eval (hybridDEMGame E ctSpace keyGen
        (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk)
        (fun n sk ct => (decaps n sk ct).map (F n)) adversary bit n) := by
  simp only [kemCCAIdealGame, kemIdealGameWith, kemRealGameWith, hybridDEMGame, pmf_norm]
  peel_binds keys kc
  rw [← hlaw, PMF.bind_map, BitString.eval_sampleList]
  congr 1 with raw : 1
  exact eval_kemCCAContinuation_hybridToKEMCCA E ctSpace F decaps _ decBound adversary bit n
    keys.1 keys.2 raw kc.2 (hbound keys keys_mem) fun _ _ => rfl

/-- Supported encapsulation correctness removes the local override in the real world.
Encapsulation is commuted with Phase 1 only after the original keypair has been fixed. -/
theorem eval_kemCCARealGame_hybridToKEMCCA (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (adversary : WordCCA2Adversary)
    (bit : Bool) (n : ℕ)
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1)
    (hbound : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ct, (encSilentOption encBits (decaps n keys.2 ct)).length ≤ decBound n ct) :
    ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps
      (hybridToKEMCCA E ctSpace F decBound adversary bit) n) =
      ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt)
        (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt)
        adversary bit n) := by
  simp only [kemCCARealGame, kemRealGameWith, cca2GameOn, pmf_norm]
  peel_binds keys
  rw [PMF.bind_congr_on_support _ _ _ fun kc hkc =>
    eval_kemCCAContinuation_hybridToKEMCCA E ctSpace F decaps
      (fun n sk ct => (decaps n sk ct).map (F n)) decBound adversary bit n keys.1 keys.2
      kc.1 kc.2 (hbound keys keys_mem) fun ct _ => by
        split_ifs with h <;> simp_all [hcorrect keys keys_mem kc hkc]]
  simp only [cca2GameOn, pmf_norm]
  rw [PMF.bind_comm]
  congr 1 with choice : 1
  split_ifs <;> simp only [hybridEncrypt, pmf_norm, PMF.bind_const]

@[local fun_prop]
private theorem computableInPolyTime_decodeOptionBits :
    ComputableInPolyTime (Decoder.option Decoder.bits).decode encBits (encOption encBits) :=
  (Decoder.option Decoder.bits).computableInPolyTime

/-- Native implementation of bounded KEM reply reading, including the cost of ciphertext-space
recognition, key postprocessing and decryption. The certificate holds for arbitrary external
replies. -/
@[fun_prop]
theorem isOraclePPTOn_hybridKEMCCAHandler (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encProd encUnary encBits) encBits)
    {decBound : ℕ → List Bool → ℕ}
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {key ctK request : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hkey : ComputableInPolyTime key input encBits)
    (hctK : ComputableInPolyTime ctK input encBits)
    (hrequest : ComputableInPolyTime request input encBits) :
    IsOraclePPTOn input encBits (fun a =>
      hybridKEMCCAHandler E ctSpace F decBound (n a) (key a) (ctK a) ((), request a)) := by
  ppt [hybridKEMCCAHandler]

/-- Native certificate for both simulated phases. All external reads have a unary-computable
cap; subsequent ciphertext-space recognition, key postprocessing, decryption and challenge handling
are charged. -/
theorem isOraclePPTOn_hybridKEMCCAContinuation (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encProd encUnary encBits) encBits)
    {decBound : ℕ → List Bool → ℕ}
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    {adversary : WordCCA2Adversary} (hA : adversary.IsPPT)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {pk key ctK : α → List Bool}
    {bit : α → Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hpk : ComputableInPolyTime pk input encBits)
    (hkey : ComputableInPolyTime key input encBits)
    (hctK : ComputableInPolyTime ctK input encBits)
    (hbit : ComputableInPolyTime bit input encBool) :
    IsOraclePPTOn input encBool (fun a =>
      hybridKEMCCAContinuation E ctSpace F decBound adversary
        (bit a) (n a) (pk a) (key a) (ctK a)) := by
  realize_oracle_ppt [hybridKEMCCAContinuation, hybridKEMCCAHandler]

/-- The fixed-bit KEM reduction is uniform strict oracle PPT. It does not sample ideal keys,
so its native certificate needs no efficiency assumption on the ideal key-length schedule. -/
theorem isOraclePPT_hybridToKEMCCA (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encProd encUnary encBits) encBits)
    {decBound : ℕ → List Bool → ℕ}
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    {adversary : WordCCA2Adversary} (hA : adversary.IsPPT) (bit : Bool) :
    IsOraclePPT encBool (hybridToKEMCCA E ctSpace F decBound adversary bit) :=
  (isOraclePPTOn_hybridKEMCCAContinuation E hctSpace hF hdecBound hA
    (by polytime) (by polytime) (by polytime) (by polytime) (.const bit)).isOraclePPT

/-- A single KEM reduction chooses the hybrid challenge bit privately and complements the
answer in the true world. This retains the signed difference between the two KEM hops. -/
noncomputable def hybridToKEMCCAHiddenBit (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (F : ℕ → List Bool → List Bool) (decBound : ℕ → List Bool → ℕ)
    (adversary : WordCCA2Adversary) : OracleDistinguisher := fun n input => do
  let bit ← ProbOracleComp.sample (ProbComp.uniform Bool)
  let guess ← hybridToKEMCCA E ctSpace F decBound adversary bit n input
  return guess ^^ bit

attribute [local fun_prop] isOraclePPTOn_hybridKEMCCAContinuation

/-- The hidden-bit reduction is uniform strict oracle PPT, including private bit selection
and answer complementation. -/
theorem isOraclePPT_hybridToKEMCCAHiddenBit (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encProd encUnary encBits) encBits)
    {decBound : ℕ → List Bool → ℕ}
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    {adversary : WordCCA2Adversary} (hA : adversary.IsPPT) :
    IsOraclePPT encBool (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) := by
  ppt [hybridToKEMCCAHiddenBit, hybridToKEMCCA]

private theorem eval_kemCCARealGame_hiddenBit (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (adversary : WordCCA2Adversary) (n : ℕ) :
    ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps
      (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n) =
      (PMF.uniformOfFintype Bool).bind (fun bit =>
        (ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps
          (hybridToKEMCCA E ctSpace F decBound adversary bit) n)).map
            (fun guess => guess ^^ bit)) := by
  simp only [kemCCARealGame, kemRealGameWith, kemCCAContinuation, hybridToKEMCCAHiddenBit,
    runWith_norm, pmf_norm, ProbComp.eval_uniform]
  peel_binds keys kc bit
  rfl

private theorem eval_kemCCAIdealGame_hiddenBit (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (adversary : WordCCA2Adversary) (n : ℕ) :
    ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
      (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n) =
      (PMF.uniformOfFintype Bool).bind (fun bit =>
        (ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
          (hybridToKEMCCA E ctSpace F decBound adversary bit) n)).map
            (fun guess => guess ^^ bit)) := by
  simp only [kemCCAIdealGame, kemIdealGameWith, kemRealGameWith, kemCCAContinuation,
    hybridToKEMCCAHiddenBit, runWith_norm, pmf_norm, ProbComp.eval_uniform]
  peel_binds keys kc raw bit
  rfl

/-- Exact signed real-world selector identity, before taking any absolute values. -/
theorem probability_kemCCARealGame_hybridToKEMCCAHiddenBit (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (adversary : WordCCA2Adversary) (n : ℕ) :
    (Game.succProbability (ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps
      (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n)) : ℝ) =
      (1 + (Game.succProbability (ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps
        (hybridToKEMCCA E ctSpace F decBound adversary false) n)) : ℝ) -
        Game.succProbability (ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps
          (hybridToKEMCCA E ctSpace F decBound adversary true) n))) / 2 := by
  rw [eval_kemCCARealGame_hiddenBit]
  exact Game.succProbability_uniform_bool_xor _

/-- Exact signed ideal-world selector identity, with the same bit and output conventions. -/
theorem probability_kemCCAIdealGame_hybridToKEMCCAHiddenBit (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (adversary : WordCCA2Adversary) (n : ℕ) :
    (Game.succProbability (ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
      (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n)) : ℝ) =
      (1 + (Game.succProbability (ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
        (hybridToKEMCCA E ctSpace F decBound adversary false) n)) : ℝ) -
        Game.succProbability (ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
          (hybridToKEMCCA E ctSpace F decBound adversary true) n))) / 2 := by
  rw [eval_kemCCAIdealGame_hiddenBit]
  exact Game.succProbability_uniform_bool_xor _

/-- The two KEM hops have total loss two, with one native hidden-bit KEM reduction.
The middle advantage is the existing actual-key DEM experiment, whose exact reduction to
one-time symmetric CCA is `eval_hybridDEMGame`. -/
theorem advantage_hybridCCA_le_two_mul (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (adversary : WordCCA2Adversary) (n : ℕ)
    (hlaw : (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1)
    (hbound : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ct, (encSilentOption encBits (decaps n keys.2 ct)).length ≤ decBound n ct) :
    let encaps' := fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk
    let decaps' := fun n sk ct => (decaps n sk ct).map (F n)
    Game.advantage
      (ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary false n))
      (ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary true n)) ≤
      2 * Game.advantage
        (ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps
          (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n))
        (ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
          (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n)) +
      Game.advantage
        (ProbComp.eval (hybridDEMGame E ctSpace keyGen encaps' decaps' adversary false n))
        (ProbComp.eval (hybridDEMGame E ctSpace keyGen encaps' decaps' adversary true n)) := by
  have h := Game.advantage_le_two_mul_uniform_bool_xor
    (fun bit => ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps
      (hybridToKEMCCA E ctSpace F decBound adversary bit) n))
    (fun bit => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
      (hybridToKEMCCA E ctSpace F decBound adversary bit) n))
  rw [← eval_kemCCARealGame_hiddenBit, ← eval_kemCCAIdealGame_hiddenBit] at h
  simpa only [eval_kemCCARealGame_hybridToKEMCCA E _ _ _ _ _ _ _ _ _ hcorrect hbound,
    eval_kemCCAIdealGame_hybridToKEMCCA E _ _ _ _ _ _ _ _ _ _ hlaw hbound] using h

/-- Combined concrete KEM-DEM adaptive CCA bound directly on the explicit reductions
`hybridToKEMCCAHiddenBit` and `hybridToOneTimeCCAAdversary`: composes
`advantage_hybridCCA_le_two_mul` with `eval_hybridDEMGame` for explicit length-bound schedules
`(decBound, ctBound, symBound)` at security parameter `n`. Callers retain the exact reduction
identities directly and can pair them with `isOraclePPT_hybridToKEMCCAHiddenBit`,
`isOraclePPT_hybridToOneTimeCCAAdversary`, and the external query-count bounds
`isQueryBounded_hybridToKEMCCAHiddenBit` / `isQueryBounded_hybridToOneTimeCCAAdversary` (in
`CompositionCCA.Concrete`). -/
theorem advantage_hybridCCA_le_two_mul_oneTime (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (ctBound : ℕ → ℕ) (symBound : ℕ → List Bool → ℕ)
    (adversary : WordCCA2Adversary) (n : ℕ)
    (hlaw : (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1)
    (hdec : ∀ keys ∈ (ProbComp.eval (keyGen n)).support,
      ∀ ct, (encSilentOption encBits (decaps n keys.2 ct)).length ≤ decBound n ct)
    (hct : E.CiphertextLengthLE n (ctBound n))
    (hsym : ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
      ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ symBound n ct) :
    let encaps' := fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk
    let decaps' := fun n sk ct => (decaps n sk ct).map (F n)
    Game.advantage
      (ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary false n))
      (ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt encaps' E.encrypt)
        (hybridDecrypt ctSpace decaps' E.decrypt) adversary true n)) ≤
      2 * Game.advantage
        (ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps
          (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n))
        (ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
          (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n)) +
      Game.advantage
        (ProbComp.eval (E.ccaOneTimeGame
          (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps' decaps' ctBound symBound
            adversary) false n))
        (ProbComp.eval (E.ccaOneTimeGame
          (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps' decaps' ctBound symBound
            adversary) true n)) := by
  simpa only [eval_hybridDEMGame E _ _ _ _ ctBound symBound adversary _ n hct hsym] using
    advantage_hybridCCA_le_two_mul E ctSpace keyLen F keyGen encaps decaps decBound adversary n
      hlaw hcorrect hdec

/-- Adversary-independent explicit KEM-DEM adaptive CCA reductions: existentially fixes the
polynomial-time length-bound schedules `(decBound, ctBound, symBound)` and their length-bound
witnesses **before** quantifying over `adversary : WordCCA2Adversary`, exposing the concrete
reduction identities `hybridToKEMCCAHiddenBit` and `hybridToOneTimeCCAAdversary`, their
`IsOraclePPT` certificates whenever `adversary.IsPPT`, and the combined concrete
`2 * KEM + one-time DEM` advantage bound at every `n` (for arbitrary `adversary`).

Callers needing external query-count preservation can pair the returned reductions with
`isQueryBounded_hybridToKEMCCAHiddenBit` / `isQueryBounded_hybridToOneTimeCCAAdversary` (in
`CompositionCCA.Concrete`). Like `hybrid_indcca2On`, the KEM games still give the distinguisher
`pk`, so this is a step toward [BonehShoup2023], Exercise 12.5(a) (#5293). -/
theorem exists_hybridCCA_explicit_reductions (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    {keyLen : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1) :
    let encaps' := fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk
    let decaps' := fun n sk ct => (decaps n sk ct).map (F n)
    ∃ (decBound : ℕ → List Bool → ℕ) (ctBound : ℕ → ℕ) (symBound : ℕ → List Bool → ℕ),
      ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
        (encProd encUnary encBits) encUnary ∧
      ComputableInPolyTime ctBound encUnary encUnary ∧
      ComputableInPolyTime (fun p : ℕ × List Bool => symBound p.1 p.2)
        (encProd encUnary encBits) encUnary ∧
      (∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
        ∀ ct, (encSilentOption encBits (decaps n keys.2 ct)).length ≤ decBound n ct) ∧
      (∀ n, E.CiphertextLengthLE n (ctBound n)) ∧
      (∀ n, ∀ k ∈ (ProbComp.eval (E.keyGen n)).support,
        ∀ ct, (encSilentOption encBits (E.decrypt n k ct)).length ≤ symBound n ct) ∧
      ∀ (adversary : WordCCA2Adversary),
        (adversary.IsPPT →
          IsOraclePPT encBool (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) ∧
          IsOraclePPT encBool (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps' decaps'
            ctBound symBound adversary)) ∧
        ∀ n,
          Game.advantage
            (ProbComp.eval (cca2GameOn
              (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
              (hybridEncrypt encaps' E.encrypt)
              (hybridDecrypt ctSpace decaps' E.decrypt) adversary false n))
            (ProbComp.eval (cca2GameOn
              (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
              (hybridEncrypt encaps' E.encrypt)
              (hybridDecrypt ctSpace decaps' E.decrypt) adversary true n)) ≤
            2 * Game.advantage
              (ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps
                (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n))
              (ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
                (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary) n)) +
            Game.advantage
              (ProbComp.eval (E.ccaOneTimeGame
                (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps' decaps' ctBound symBound
                  adversary) false n))
              (ProbComp.eval (E.ccaOneTimeGame
                (hybridToOneTimeCCAAdversary E ctSpace keyGen encaps' decaps' ctBound symBound
                  adversary) true n)) := by
  obtain ⟨decBound, hdecPoly, hdec⟩ := exists_decryption_length_bound hkeyGen hdecaps
  obtain ⟨ctBound, hctPoly, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨symBound, hsymPoly, hsym⟩ := E.exists_decryption_length_bound
  exact ⟨decBound, ctBound, symBound, hdecPoly, hctPoly, hsymPoly, hdec, hct, hsym,
    fun adversary =>
      ⟨fun hA =>
        ⟨isOraclePPT_hybridToKEMCCAHiddenBit E hctSpace hF hdecPoly hA,
         isOraclePPT_hybridToOneTimeCCAAdversary E hctSpace hkeyGen
           (by ppt) (by fun_prop) hctPoly hsymPoly hA⟩,
       fun n => advantage_hybridCCA_le_two_mul_oneTime E ctSpace keyLen F keyGen encaps decaps
         decBound ctBound symBound adversary n (hlaw n) (hcorrect n) (hdec n) (hct n) (hsym n)⟩⟩

/-- Adaptive CCA security of KEM–DEM encryption in the symmetric cipher's `n`-bit message model,
from a KEM CCA premise on `ctSpace` and `E.OneTimeINDCCA`: a step toward [BonehShoup2023],
Exercise 12.5(a), not the cited result, because its KEM premise gives the distinguisher `pk`
(#5293).

The proof constructs both reductions, `hybridToKEMCCAHiddenBit` and `hybridToOneTimeCCAAdversary`,
with their efficiency certificates. Relative to the exercise's premises (printed p. 513):
* KEM: `ctSpace` represents `C_kem`, and both `kemCCAContinuation` and `hybridDecrypt` (as well as
  `hybridKEMCCAHandler`) reject KEM ciphertexts outside `ctSpace` without calling `decaps`, matching
  the exercise's restriction of decapsulation queries to an efficiently recognizable `C_kem`.
  However, in `kemCCARealGame` and `kemCCAIdealGame` the distinguisher receives `(pk, (k, ct))`,
  where the printed challenger sends only the key and the encapsulation (#5293). The counterexample
  in the `KEMINDCPA` docstring (a KEM whose key is its public key) shows that the printed statement
  needs `pk` given to the distinguisher.
* DEM: `SymmetricCipher.ctSpace` represents `C`, and `E.decrypt_eq_none_of_ctSpace_eq_false` forces
  queries outside `C` to be answered with the rejection `[] = encSilentOption encBits none`. When
  `C` is efficiently recognizable, `E.OneTimeINDCCA` matches Attack Game 9.2 (Definition 9.6,
  printed pp. 362–363).

The same native postprocessor is used on the shown KEM key and on every successful decapsulation.
Its ideal-key distribution is the actual symmetric key sampler, uniformly in the security
parameter. KEM correctness is needed for the real-game hop. Correctness of hybrid decryption is a
separate supported-output contract; the security statement does not assert unrestricted
word-message CCA. -/
theorem hybrid_indcca2On (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    {keyLen : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (hkem : Game.Indistinguishable
      (fun B n => ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps B n))
      (fun B n => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps B n))
      (IsOraclePPT encBool))
    (hdem : E.OneTimeINDCCA)
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encProd encUnary encBits) encBits)
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1) :
    INDCCA2On (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits encBits keyGen
      (hybridEncrypt (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt)
      (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt) := by
  obtain ⟨_, _, _, -, -, -, -, -, -, hred⟩ :=
    exists_hybridCCA_explicit_reductions E hctSpace hkeyGen hencaps hdecaps hF hlaw hcorrect
  intro adversary hA
  obtain ⟨hPPT, hadv⟩ := hred adversary
  obtain ⟨hKemPPT, hDemPPT⟩ := hPPT hA
  have := hkem _ hKemPPT
  have := hdem _ hDemPPT
  negligible using hadv

/-- Native runtime of the actual postprocessed hybrid game, including both decryption phases.
No security or key-distribution assumption is required for runtime. -/
theorem isPPTOn_hybridCCAGame (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hkeyGen : IsPPTOn encUnary (encProd encBits encBits) keyGen)
    (hencaps : IsPPTOn (encProd encUnary encBits) (encProd encBits encBits)
      (fun p => encaps p.1 p.2))
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encKeyedInput encBits) (encSilentOption encBits))
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encProd encUnary encBits) encBits)
    {adversary : WordCCA2Adversary} (hA : adversary.IsPPT) (bit : Bool) :
    IsPPTOn encUnary encBool (cca2GameOn
      (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
      (hybridEncrypt (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt)
      (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt)
      adversary bit) :=
  isPPTOn_cca2GameOn (by fun_prop) hkeyGen (isPPTOn_hybridEncrypt (by ppt) E.encrypt_ppt)
    (computableInPolyTime_hybridDecrypt hctSpace (by fun_prop) E.decrypt_polyTime) hA bit

/-- Decryption correctness on supported ciphertexts requires supported encapsulations to lie in
`ctSpace` and postprocessed real encapsulation keys to be supported by the DEM. An ideal-key
sampler identity alone does not assert this real-key fact. -/
theorem hybridDecrypt_postprocessed_hybridEncrypt (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    {F : ℕ → List Bool → List Bool}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    {n : ℕ} {pk sk ct : List Bool} {msg : List Bool}
    (hctSpace : ∀ kc ∈ (ProbComp.eval (encaps n pk)).support, ctSpace n kc.2 = true)
    (hcorrect : ∀ kc ∈ (ProbComp.eval (encaps n pk)).support, decaps n sk kc.2 = some kc.1)
    (hsupport : ∀ kc ∈ (ProbComp.eval (encaps n pk)).support,
      F n kc.1 ∈ (ProbComp.eval (E.keyGen n)).support)
    (hmsg : msg.length = n)
    (hct : ct ∈ (ProbComp.eval (hybridEncrypt
      (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt n pk msg)).support) :
    hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt n sk ct =
      some msg := by
  supp_cases hct [hybridEncrypt] with ⟨_, ⟨kc, hkc, rfl⟩, ctD, hctD, rfl⟩
  simp [hybridDecrypt, encProd_apply, encBits_apply, undelimit_delimit_append,
    dropDelimited_delimit_append, hctSpace kc hkc, hcorrect kc hkc,
    E.decrypt_encrypt n _ (hsupport kc hkc) msg hmsg ctD hctD]

end Cslib.Crypto.Encryption
