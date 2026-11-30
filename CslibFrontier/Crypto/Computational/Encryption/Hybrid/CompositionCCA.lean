/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Crypto.Computational.Encryption.Hybrid.DEMCCA
import CslibFrontier.Computability.Probabilistic.Oracle.Substitution
import CslibFrontier.Crypto.Computational.Encryption.DecryptionBound
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.PPT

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
* `Cslib.Crypto.Encryption.HybridCCAReductions`: a KEM distinguisher and a one-time symmetric
  adversary with the concrete `2 * KEM advantage + symmetric CCA advantage` bound.

## Main results

* `Cslib.Crypto.Encryption.eval_kemCCARealGame_hybridToKEMCCA`,
  `Cslib.Crypto.Encryption.eval_kemCCAIdealGame_hybridToKEMCCA`: exact actual-game identities.
* `Cslib.Crypto.Encryption.exists_hybridCCA_reductions`: native `HybridCCAReductions` for every
  PPT adversary, uniformly for every parameter (a step toward Exercise 12.5(a)).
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
    WordOracleComp Unit (List Bool) :=
  if encPair encBits encBits (undelimit request.2, dropDelimited request.2) == request.2 &&
      ctSpace n (undelimit request.2) then
    if undelimit request.2 == ctK then
      pure (encOption encBits (E.decrypt n key (dropDelimited request.2)))
    else do
      let reply ← List.take (decBound n (undelimit request.2)) <$>
        ProbOracleComp.query ((), undelimit request.2)
      return encOption encBits (((Decoder.option Decoder.bits).decode reply).elim none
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
    WordOracleComp Unit Bool := do
  let handler := hybridKEMCCAHandler E ctSpace F decBound n key ctK
  let choice ← ProbOracleComp.simulate handler (adversary.choose n pk)
  if (ChoiceOut.msg₀ choice).length == n && (ChoiceOut.msg₁ choice).length == n then
    let ctD ← ProbOracleComp.sample
      (E.encrypt n key (if bit then ChoiceOut.msg₁ choice else ChoiceOut.msg₀ choice))
    let ct := encPair encBits encBits (ctK, ctD)
    ProbOracleComp.simulate
      (fun request => if request.2 == ct then pure [] else handler request)
      (adversary.guess n (ChoiceOut.state choice) ct)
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
    (hbound : ∀ ct, (encOption encBits (decaps n sk ct)).length ≤ decBound n ct)
    (request : Unit × List Bool) :
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (cca2Phase2Oracle encBits
          (fun n sk q => if ctSpace n q then decaps n sk q else none) n sk ctK))
      (hybridKEMCCAHandler E ctSpace F decBound n key ctK request)).run () =
      pure (encOption encBits (hybridDecrypt ctSpace
        (fun n sk ct => if ct == ctK then some key else (decaps n sk ct).map (F n))
        E.decrypt n sk request.2), ()) := by
  simp only [hybridKEMCCAHandler, hybridDecrypt]
  split_ifs with hc hk
  · rfl
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨_, hctSpace⟩ := hc
    simp only [OracleComp.interpret_bind, StateT.run_bind, OracleComp.interpret_map,
      ProbOracleComp.interpret_query, StateT.run_map]
    dsimp only [StateT.run, cca2Phase2Oracle]
    simp only [hk, hctSpace, Bool.false_eq_true, ↓reduceIte, map_pure, pure_bind,
      List.take_of_length_le (hbound _),
      Decoder.decode_enc, OracleComp.interpret_pure]
    cases decaps n sk (undelimit request.2) <;> rfl
  · rfl

private theorem interpret_substituted_unit {α : Type}
    (oracle : Unit × List Bool → StateT Unit ProbComp (List Bool))
    (handler : Unit × List Bool → WordOracleComp Unit (List Bool))
    (reply : Unit × List Bool → List Bool)
    (hstep : ∀ request, (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) oracle)
      (handler request)).run () = pure (reply request, ()))
    (program : WordOracleComp Unit α) :
    OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) oracle)
      (ProbOracleComp.simulate handler program) =
      OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (fun request s => pure (reply request, s))) program := by
  rw [ProbOracleComp.interpret_simulate]
  congr 2 with request : 1
  funext s
  cases s
  exact hstep request

private theorem run_hybridKEMCCAContinuation (E : SymmetricCipher)
    (ctSpace : ℕ → List Bool → Bool)
    (F : ℕ → List Bool → List Bool)
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (decBound : ℕ → List Bool → ℕ) (adversary : WordCCA2Adversary)
    (bit : Bool) (n : ℕ) (pk sk key ctK : List Bool)
    (hbound : ∀ ct, (encOption encBits (decaps n sk ct)).length ≤ decBound n ct) :
    (do
      let result ← (OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (cca2Phase2Oracle encBits
            (fun n sk q => if ctSpace n q then decaps n sk q else none) n sk ctK))
        (hybridKEMCCAContinuation E ctSpace F decBound adversary bit n pk key ctK)).run ()
      pure result.1) =
      cca2GameOn (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits
        (fun _ => pure (pk, sk))
        (fun n _ msg => (fun ct => encPair encBits encBits (ctK, ct)) <$> E.encrypt n key msg)
        (hybridDecrypt ctSpace (fun n sk ct =>
          if ct == ctK then some key else (decaps n sk ct).map (F n)) E.decrypt)
        adversary bit n := by
  let decrypt := hybridDecrypt ctSpace (fun n sk ct =>
    if ct == ctK then some key else (decaps n sk ct).map (F n)) E.decrypt
  have hchoose := interpret_substituted_unit
    (cca2Phase2Oracle encBits
      (fun n sk q => if ctSpace n q then decaps n sk q else none) n sk ctK)
    (hybridKEMCCAHandler E ctSpace F decBound n key ctK)
    (fun request => encOption encBits (decrypt n sk request.2))
    (run_hybridKEMCCAHandler E ctSpace F decaps decBound n sk key ctK hbound)
    (adversary.choose n pk)
  simp only [hybridKEMCCAContinuation, cca2GameOn, pure_bind, OracleComp.interpret_bind,
    StateT.run_bind]
  rw [hchoose]
  simp only [bind_assoc]
  congr 1 with choice : 1
  by_cases hv : ((ChoiceOut.msg₀ choice.1).length == n &&
      (ChoiceOut.msg₁ choice.1).length == n) = true
  · simp only [hv, ↓reduceIte, OracleComp.interpret_bind, StateT.run_bind,
      ProbOracleComp.interpret_sample, OracleComp.run_interpret_lift,
      ProbComp.unifFin, OracleComp.interpret_query_eq_self, bind_map_left, bind_assoc]
    congr 1 with ctD : 1
    have hguess := interpret_substituted_unit
      (cca2Phase2Oracle encBits
        (fun n sk q => if ctSpace n q then decaps n sk q else none) n sk ctK)
      (fun request => if request.2 == encPair encBits encBits (ctK, ctD) then pure []
        else hybridKEMCCAHandler E ctSpace F decBound n key ctK request)
      (fun request => if request.2 == encPair encBits encBits (ctK, ctD) then []
        else encOption encBits (decrypt n sk request.2))
      (fun request => by
        split_ifs
        · rfl
        · exact run_hybridKEMCCAHandler E ctSpace F decaps decBound n sk key ctK hbound request)
      (adversary.guess n (ChoiceOut.state choice.1) (encPair encBits encBits (ctK, ctD)))
    simp only [ProbComp.unifFin] at hguess
    rw [hguess]
    cases choice.2
    congr 2
    congr 1
    funext request s
    cases request with
    | inl m => rfl
    | inr request =>
      simp only [OracleComp.sumHandler, cca2Phase2Oracle]
      split_ifs <;> rfl
  · simp [hv]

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
      ∀ ct, (encOption encBits (decaps n keys.2 ct)).length ≤ decBound n ct) :
    ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
      (hybridToKEMCCA E ctSpace F decBound adversary bit) n) =
      ProbComp.eval (hybridDEMGame E ctSpace keyGen
        (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk)
        (fun n sk ct => (decaps n sk ct).map (F n)) adversary bit n) := by
  simp only [kemCCAIdealGame, kemIdealGameWith, kemRealGameWith, hybridDEMGame, pmf_norm]
  peel_binds keys kc
  rw [← hlaw, PMF.bind_map]
  simp only [BitString.eval_sampleList]
  congr 1 with raw : 1
  simp only [kemCCAContinuation, hybridToKEMCCA, encPair_apply, encBits_apply,
    undelimit_delimit_append, dropDelimited_delimit_append]
  exact congrArg ProbComp.eval
    (run_hybridKEMCCAContinuation E ctSpace F decaps decBound adversary bit n keys.1 keys.2
      (F n raw) kc.2 (hbound keys keys_mem))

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
      ∀ ct, (encOption encBits (decaps n keys.2 ct)).length ≤ decBound n ct) :
    ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps
      (hybridToKEMCCA E ctSpace F decBound adversary bit) n) =
      ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
        (hybridEncrypt (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt)
        (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt)
        adversary bit n) := by
  simp only [kemCCARealGame, kemRealGameWith, cca2GameOn, pmf_norm]
  peel_binds keys
  have hfixed : ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support,
      ProbComp.eval (kemCCAContinuation ctSpace decaps
        (hybridToKEMCCA E ctSpace F decBound adversary bit) n keys.2 keys.1 kc.1 kc.2) =
      ProbComp.eval (cca2GameOn
        (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits
        (fun _ => pure keys)
        (fun n _ msg => (fun ct => encPair encBits encBits (kc.2, ct)) <$>
          E.encrypt n (F n kc.1) msg)
        (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt)
        adversary bit n) := by
    intro kc hkc
    simp only [kemCCAContinuation, hybridToKEMCCA, encPair_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append]
    rw [run_hybridKEMCCAContinuation E ctSpace F decaps decBound adversary bit n keys.1 keys.2
      (F n kc.1) kc.2 (hbound keys keys_mem)]
    have hdec : ∀ ct, hybridDecrypt ctSpace
        (fun m sk ct => if ct == kc.2 then some (F n kc.1)
          else (decaps m sk ct).map (F m)) E.decrypt n keys.2 ct =
        hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt
          n keys.2 ct := by
      intro ct
      have hk : (if undelimit ct == kc.2 then some (F n kc.1)
          else (decaps n keys.2 (undelimit ct)).map (F n)) =
          (decaps n keys.2 (undelimit ct)).map (F n) := by
        split_ifs with hk
        · simp only [beq_iff_eq] at hk
          rw [hk, hcorrect keys keys_mem kc hkc]
          rfl
        · rfl
      simp only [hybridDecrypt, hk]
    simp only [cca2GameOn, pure_bind]
    have hphase1 : cca2Phase1Oracle encBits
        (hybridDecrypt ctSpace (fun m sk ct => if ct == kc.2 then some (F n kc.1)
          else (decaps m sk ct).map (F m)) E.decrypt) n keys.2 =
        cca2Phase1Oracle encBits
          (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt) n keys.2 :=
      funext₂ fun request s => by simp only [cca2Phase1Oracle, hdec]
    have hphase2 (ct : List Bool) : cca2Phase2Oracle encBits
        (hybridDecrypt ctSpace (fun m sk ct => if ct == kc.2 then some (F n kc.1)
          else (decaps m sk ct).map (F m)) E.decrypt) n keys.2 ct =
        cca2Phase2Oracle encBits
          (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt)
          n keys.2 ct :=
      funext₂ fun request s => by simp only [cca2Phase2Oracle, hdec]
    simp only [hphase1, hphase2]
    rfl
  rw [PMF.bind_congr_on_support _ _ _ hfixed]
  simp only [cca2GameOn, ProbComp.eval_bind, ProbComp.eval_pure, PMF.pure_bind]
  rw [PMF.bind_comm]
  congr 1 with choice : 1
  by_cases hv : ((ChoiceOut.msg₀ choice.1).length == n &&
      (ChoiceOut.msg₁ choice.1).length == n) = true
  · simp only [hv, ↓reduceIte, hybridEncrypt, ProbComp.eval_bind, ProbComp.eval_map,
      PMF.bind_bind, PMF.bind_map, Function.comp_def, ProbComp.eval_pure, PMF.pure_bind]
  · simp [hv]

private theorem computableInPolyTime_hybridKEMReply (E : SymmetricCipher)
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits) :
    ComputableInPolyTime
      (fun p : ℕ × List Bool × List Bool => encOption encBits
        (((Decoder.option Decoder.bits).decode p.2.2).elim none
          (fun k => E.decrypt p.1 (F p.1 k) p.2.1)))
      (encPair encUnary (encPair encBits encBits)) encBits :=
  (ComputableInPolyTime.optionElimWithInput
    ((Decoder.option Decoder.bits).computableInPolyTime.comp (by polytime))
    (.const none) (by polytime)).encoding_comp

@[local fun_prop]
private theorem computableInPolyTime_hybridKEMReply_comp (E : SymmetricCipher)
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {dem reply : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hdem : ComputableInPolyTime dem input encBits)
    (hreply : ComputableInPolyTime reply input encBits) :
    ComputableInPolyTime
      (fun a => encOption encBits
        (((Decoder.option Decoder.bits).decode (reply a)).elim none
          (fun k => E.decrypt (n a) (F (n a) k) (dem a))))
      input encBits :=
  (computableInPolyTime_hybridKEMReply E hF).comp (hn.prod (hdem.prod hreply))

/-- Native implementation of bounded KEM reply reading, including the cost of ciphertext-space
recognition, key postprocessing and decryption. The certificate holds for arbitrary external
replies. -/
@[fun_prop]
theorem isOraclePPTOn_hybridKEMCCAHandler (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encPair encUnary encBits) encBool)
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    {decBound : ℕ → List Bool → ℕ}
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
    {α : Type} {input : α ↪ List Bool} {n : α → ℕ} {key ctK request : α → List Bool}
    (hn : ComputableInPolyTime n input encUnary)
    (hkey : ComputableInPolyTime key input encBits)
    (hctK : ComputableInPolyTime ctK input encBits)
    (hrequest : ComputableInPolyTime request input encBits) :
    IsOraclePPTOn input encBits (fun a =>
      hybridKEMCCAHandler E ctSpace F decBound (n a) (key a) (ctK a) ((), request a)) := by
  ppt [hybridKEMCCAHandler]

private theorem isOraclePPTOn_hybridKEMCCAInterpret (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encPair encUnary encBits) encBool)
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    {decBound : ℕ → List Bool → ℕ}
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
    {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {n : α → ℕ} {key ctK : α → List Bool} {program : α → WordOracleComp Unit β}
    (hn : ComputableInPolyTime n input encUnary)
    (hkey : ComputableInPolyTime key input encBits)
    (hctK : ComputableInPolyTime ctK input encBits)
    (hprogram : IsOraclePPTOn input output program)
    {reject : α → List Bool → Bool}
    (hreject : ComputableInPolyTime (fun p : α × List Bool => reject p.1 p.2)
      (encPair input encBits) encBool) :
    IsOraclePPTOn input output (fun a => ProbOracleComp.simulate
      (fun request => if reject a request.2 then pure [] else
        hybridKEMCCAHandler E ctSpace F decBound (n a) (key a) (ctK a) request) (program a)) := by
  have hhandler : IsOraclePPTOn (encPair input (encPair (encFinEnum Unit) encBits)) encBits
      (fun p : α × (Unit × List Bool) => if reject p.1 p.2.2 then pure [] else
        hybridKEMCCAHandler E ctSpace F decBound (n p.1) (key p.1) (ctK p.1) p.2) :=
    IsOraclePPTOn.cond (by polytime) (ComputableInPolyTime.const ([] : List Bool)).isOraclePPTOn
      (isOraclePPTOn_hybridKEMCCAHandler E hctSpace hF hdecBound
        (by polytime) (by polytime) (by polytime) (by polytime))
  obtain ⟨c, d, hsize⟩ :=
    (computableInPolyTime_hybridKEMReply E hF).polyBounded_length.exists_le
  let resources := fun (a : α) (ct : List Bool) =>
    (encOption encBits (E.decrypt (n a) (key a) (dropDelimited ct))).length +
      c * (2 * n a + 2 * (dropDelimited ct).length + decBound (n a) (undelimit ct) + 5) ^ d
  have hres : ComputableInPolyTime (fun p : α × List Bool => resources p.1 p.2)
      (encPair input encBits) encUnary := by
    polytime [resources]
  simp only [ProbOracleComp.simulate, OracleComp.substitute_eq_interpret]
  apply IsOraclePPTOn.interpret_preprocess_open' hprogram ComputableInPolyTime.id' hhandler hres
  intro a request reply hreply
  split_ifs at hreply with hr
  · cases OracleComp.eq_of_mem_supportWith_pure hreply
    exact Nat.zero_le _
  · unfold hybridKEMCCAHandler at hreply
    split_ifs at hreply
    · cases OracleComp.eq_of_mem_supportWith_pure hreply
      exact Nat.le_add_right _ _
    · obtain ⟨raw, hraw, hreply⟩ := OracleComp.mem_supportWith_bind_iff.mp hreply
      cases OracleComp.eq_of_mem_supportWith_pure hreply
      obtain ⟨full, _, rfl⟩ := OracleComp.mem_supportWith_map_iff.mp hraw
      have hlen := List.length_take_le (decBound (n a) (undelimit request.2)) full
      have h := hsize (n a, dropDelimited request.2,
        full.take (decBound (n a) (undelimit request.2)))
      simp only [length_encPair, encUnary_apply, List.length_replicate, encBits_apply] at h
      exact (h.trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d))).trans
        (Nat.le_add_left _ _)
    · cases OracleComp.eq_of_mem_supportWith_pure hreply
      exact Nat.zero_le _

@[local fun_prop]
private theorem isOraclePPTOn_hybridKEMCCAInterpret_plain (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encPair encUnary encBits) encBool)
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    {decBound : ℕ → List Bool → ℕ}
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
    {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {n : α → ℕ} {key ctK : α → List Bool} {program : α → WordOracleComp Unit β}
    (hn : ComputableInPolyTime n input encUnary)
    (hkey : ComputableInPolyTime key input encBits)
    (hctK : ComputableInPolyTime ctK input encBits)
    (hprogram : IsOraclePPTOn input output program) :
    IsOraclePPTOn input output (fun a => ProbOracleComp.simulate
      (hybridKEMCCAHandler E ctSpace F decBound (n a) (key a) (ctK a)) (program a)) := by
  simpa only [Bool.false_eq_true, ↓reduceIte] using
    isOraclePPTOn_hybridKEMCCAInterpret E (reject := fun _ _ => false)
      hctSpace hF hdecBound hn hkey hctK hprogram (.const false)

@[local fun_prop]
private theorem isOraclePPTOn_hybridKEMCCAInterpret_reject (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encPair encUnary encBits) encBool)
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    {decBound : ℕ → List Bool → ℕ}
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
    {α β : Type} {input : α ↪ List Bool} {output : β ↪ List Bool}
    {n : α → ℕ} {key ctK ct : α → List Bool} {program : α → WordOracleComp Unit β}
    (hn : ComputableInPolyTime n input encUnary)
    (hkey : ComputableInPolyTime key input encBits)
    (hctK : ComputableInPolyTime ctK input encBits)
    (hct : ComputableInPolyTime ct input encBits)
    (hprogram : IsOraclePPTOn input output program) :
    IsOraclePPTOn input output (fun a => ProbOracleComp.simulate
      (fun request => if request.2 == ct a then pure [] else
        hybridKEMCCAHandler E ctSpace F decBound (n a) (key a) (ctK a) request) (program a)) :=
  isOraclePPTOn_hybridKEMCCAInterpret E (reject := fun a req => req == ct a)
    hctSpace hF hdecBound hn hkey hctK hprogram (by polytime)

/-- Native certificate for both simulated phases. All external reads have a unary-computable
cap; subsequent ciphertext-space recognition, key postprocessing, decryption and challenge handling
are charged. -/
theorem isOraclePPTOn_hybridKEMCCAContinuation (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encPair encUnary encBits) encBool)
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    {decBound : ℕ → List Bool → ℕ}
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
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
  have ⟨hchoose, hguess⟩ := hA
  have hchooseOn := hchoose.on
  ppt [hybridKEMCCAContinuation]

/-- The fixed-bit KEM reduction is uniform strict oracle PPT. It does not sample ideal keys,
so its native certificate needs no efficiency assumption on the ideal key-length schedule. -/
theorem isOraclePPT_hybridToKEMCCA (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encPair encUnary encBits) encBool)
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    {decBound : ℕ → List Bool → ℕ}
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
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
      (encPair encUnary encBits) encBool)
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    {decBound : ℕ → List Bool → ℕ}
    (hdecBound : ComputableInPolyTime (fun p : ℕ × List Bool => decBound p.1 p.2)
      (encPair encUnary encBits) encUnary)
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
      ∀ ct, (encOption encBits (decaps n keys.2 ct)).length ≤ decBound n ct) :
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
  dsimp only
  have h := Game.advantage_le_two_mul_uniform_bool_xor
    (fun bit => ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps
      (hybridToKEMCCA E ctSpace F decBound adversary bit) n))
    (fun bit => ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps
      (hybridToKEMCCA E ctSpace F decBound adversary bit) n))
  rw [← eval_kemCCARealGame_hiddenBit, ← eval_kemCCAIdealGame_hiddenBit] at h
  simpa only [eval_kemCCARealGame_hybridToKEMCCA E ctSpace F keyGen encaps decaps decBound
      adversary _ n hcorrect hbound,
    eval_kemCCAIdealGame_hybridToKEMCCA E ctSpace keyLen F keyGen encaps decaps decBound
      adversary _ n hlaw hbound] using h

private theorem isPPTOn_postprocessed_encaps
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2)) :
    IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => (fun kc => (F p.1 kc.1, kc.2)) <$> encaps p.1 p.2) := by
  ppt

private theorem computableInPolyTime_postprocessed_decaps
    {F : ℕ → List Bool → List Bool}
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encPair encUnary (encPair encBits encBits)) (encOption encBits)) :
    ComputableInPolyTime (fun ⟨n, sk, ct⟩ => (decaps n sk ct).map (F n))
      (encPair encUnary (encPair encBits encBits)) (encOption encBits) := by
  fun_prop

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
  queries outside `C` to be answered with the rejection `[] = encOption encBits none`. When `C` is
  efficiently recognizable, `E.OneTimeINDCCA` matches Attack Game 9.2 (Definition 9.6, printed
  pp. 362–363).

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
      (encPair encUnary encBits) encBool)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encKeyedInput encBits) (encOption encBits))
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1) :
    INDCCA2On (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits encBits keyGen
      (hybridEncrypt (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt)
      (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt) := by
  intro adversary hA
  obtain ⟨decBound, hdecBoundPoly, hdecBound⟩ := exists_decryption_length_bound hkeyGen hdecaps
  have hk := hkem (hybridToKEMCCAHiddenBit E ctSpace F decBound adversary)
    (isOraclePPT_hybridToKEMCCAHiddenBit E hctSpace hF hdecBoundPoly hA)
  have hd := hdem.indistinguishable_hybridDEMGame
    (encaps := fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk)
    (decaps := fun n sk ct => (decaps n sk ct).map (F n)) hctSpace hkeyGen
    (isPPTOn_postprocessed_encaps hF hencaps)
    (computableInPolyTime_postprocessed_decaps hF hdecaps) adversary hA
  negligible using fun n =>
    advantage_hybridCCA_le_two_mul E ctSpace keyLen F keyGen encaps decaps decBound adversary n
      (hlaw n) (hcorrect n) (hdecBound n)

/-- The two reductions for the postprocessed KEM–DEM hybrid against `adversary`, in the library's
games: a KEM CCA distinguisher `kem` and a one-time symmetric CCA adversary `dem`, both oracle PPT,
such that at every `n` the hybrid's `n`-bit-message CCA advantage is at most twice `kem`'s
advantage between `kemCCARealGame` and `kemCCAIdealGame` on `ctSpace` plus `dem`'s advantage in
`E.ccaOneTimeGame`. Both `kemCCAContinuation` and `hybridDecrypt` reject KEM ciphertexts outside
`ctSpace`, and `E.ccaOneTimeGame` rejects decryption queries outside `E.ctSpace`
(`decrypt_eq_none_of_ctSpace_eq_false`). The KEM games still give the distinguisher `pk`, so this is
a step toward the concrete bound of [BonehShoup2023], Exercise 12.5(a), not that bound
(`exists_hybridCCA_reductions`; #5293). -/
structure HybridCCAReductions (E : SymmetricCipher) (ctSpace : ℕ → List Bool → Bool)
    (keyLen : ℕ → ℕ) (F : ℕ → List Bool → List Bool)
    (keyGen : ℕ → ProbComp (List Bool × List Bool))
    (encaps : ℕ → List Bool → ProbComp (List Bool × List Bool))
    (decaps : ℕ → List Bool → List Bool → Option (List Bool))
    (adversary : WordCCA2Adversary) where
  /-- The KEM CCA distinguisher. -/
  kem : OracleDistinguisher
  /-- The one-time symmetric CCA adversary. -/
  dem : CCAAdversary
  /-- `kem` is oracle PPT. -/
  kem_isOraclePPT : IsOraclePPT encBool kem
  /-- `dem` is oracle PPT. -/
  dem_isOraclePPT : IsOraclePPT encBool dem
  /-- The hybrid advantage is at most twice the KEM advantage plus the symmetric advantage. -/
  advantage_le : ∀ n,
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
      2 * Game.advantage (ProbComp.eval (kemCCARealGame ctSpace keyGen encaps decaps kem n))
        (ProbComp.eval (kemCCAIdealGame ctSpace keyLen keyGen encaps decaps kem n)) +
      Game.advantage (ProbComp.eval (E.ccaOneTimeGame dem false n))
        (ProbComp.eval (E.ccaOneTimeGame dem true n))

/-- Native KEM and one-time symmetric CCA reductions for the postprocessed KEM–DEM hybrid, with
hybrid advantage at most twice the KEM advantage plus the symmetric advantage at every `n`: a
step toward the concrete bound of [BonehShoup2023], Exercise 12.5(a), not the cited result,
because the KEM games on its right-hand side give the distinguisher `pk` (#5293).

The proof constructs both reductions. The KEM advantage is measured in `kemCCARealGame` and
`kemCCAIdealGame` on `ctSpace`, which reject queries outside `ctSpace` (`C_kem`) with `[]` and give
the distinguisher `(pk, (k, ct))`, whereas the exercise's KEM challenger sends only the key and
encapsulation (printed p. 513). The symmetric advantage is measured in `E.ccaOneTimeGame`, which
rejects decryption queries outside `E.ctSpace` with `[]` (`decrypt_eq_none_of_ctSpace_eq_false`).
The hybrid game on the left likewise rejects KEM components outside `ctSpace` and DEM components
outside `E.ctSpace`. The reduction code and polynomial clocks are fixed before `n`. No security
assumption is needed for this quantitative statement. -/
theorem exists_hybridCCA_reductions (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    {keyLen : ℕ → ℕ} {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encPair encUnary encBits) encBool)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encKeyedInput encBits) (encOption encBits))
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    (hlaw : ∀ n, (BitString.uniformList (keyLen n)).map (F n) = ProbComp.eval (E.keyGen n))
    (hcorrect : ∀ n keys, keys ∈ (ProbComp.eval (keyGen n)).support →
      ∀ kc ∈ (ProbComp.eval (encaps n keys.1)).support, decaps n keys.2 kc.2 = some kc.1)
    (adversary : WordCCA2Adversary) (hA : adversary.IsPPT) :
    Nonempty (HybridCCAReductions E ctSpace keyLen F keyGen encaps decaps adversary) := by
  obtain ⟨decBound, hdecPoly, hdec⟩ := exists_decryption_length_bound hkeyGen hdecaps
  obtain ⟨ctBound, hctPoly, hct⟩ := E.exists_ciphertext_length_bound_of_length_eq
  obtain ⟨symBound, hsymPoly, hsym⟩ := E.exists_decryption_length_bound
  refine ⟨⟨hybridToKEMCCAHiddenBit E ctSpace F decBound adversary,
    hybridToOneTimeCCAAdversary E ctSpace keyGen
      (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk)
      (fun n sk ct => (decaps n sk ct).map (F n)) ctBound symBound adversary,
    isOraclePPT_hybridToKEMCCAHiddenBit E hctSpace hF hdecPoly hA,
    isOraclePPT_hybridToOneTimeCCAAdversary E hctSpace hkeyGen
      (isPPTOn_postprocessed_encaps hF hencaps)
      (computableInPolyTime_postprocessed_decaps hF hdecaps) hctPoly hsymPoly hA, fun n => ?_⟩⟩
  dsimp only
  simpa only [eval_hybridDEMGame E _ _ _ _ ctBound symBound adversary false n (hct n) (hsym n),
    eval_hybridDEMGame E _ _ _ _ ctBound symBound adversary true n (hct n) (hsym n)] using
    advantage_hybridCCA_le_two_mul E ctSpace keyLen F keyGen encaps decaps decBound adversary n
      (hlaw n) (hcorrect n) (hdec n)

/-- Native runtime of the actual postprocessed hybrid game, including both decryption phases.
No security or key-distribution assumption is required for runtime. -/
theorem isPPTOn_hybridCCAGame (E : SymmetricCipher)
    {ctSpace : ℕ → List Bool → Bool}
    {F : ℕ → List Bool → List Bool}
    {keyGen : ℕ → ProbComp (List Bool × List Bool)}
    {encaps : ℕ → List Bool → ProbComp (List Bool × List Bool)}
    {decaps : ℕ → List Bool → List Bool → Option (List Bool)}
    (hctSpace : ComputableInPolyTime (fun p : ℕ × List Bool => ctSpace p.1 p.2)
      (encPair encUnary encBits) encBool)
    (hkeyGen : IsPPTOn encUnary (encPair encBits encBits) keyGen)
    (hencaps : IsPPTOn (encPair encUnary encBits) (encPair encBits encBits)
      (fun p => encaps p.1 p.2))
    (hdecaps : ComputableInPolyTime (fun ⟨n, sk, ct⟩ => decaps n sk ct)
      (encKeyedInput encBits) (encOption encBits))
    (hF : ComputableInPolyTime (fun p : ℕ × List Bool => F p.1 p.2)
      (encPair encUnary encBits) encBits)
    {adversary : WordCCA2Adversary} (hA : adversary.IsPPT) (bit : Bool) :
    IsPPTOn encUnary encBool (cca2GameOn
      (fun n _ m0 m1 => (m0.length == n) && (m1.length == n)) encBits keyGen
      (hybridEncrypt (fun n pk => (fun kc => (F n kc.1, kc.2)) <$> encaps n pk) E.encrypt)
      (hybridDecrypt ctSpace (fun n sk ct => (decaps n sk ct).map (F n)) E.decrypt)
      adversary bit) :=
  isPPTOn_cca2GameOn (by fun_prop) hkeyGen
    (isPPTOn_hybridEncrypt (isPPTOn_postprocessed_encaps hF hencaps) E.encrypt_ppt)
    (computableInPolyTime_hybridDecrypt hctSpace
      (computableInPolyTime_postprocessed_decaps hF hdecaps) E.decrypt_polyTime) hA bit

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
  apply hybridDecrypt_hybridEncrypt (hct := hct)
  · intro k ctK hk
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hk
    obtain ⟨kc, hkc, rfl, rfl⟩ := hk
    exact hctSpace kc hkc
  · intro k ctK hk
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hk
    obtain ⟨kc, hkc, rfl, rfl⟩ := hk
    simp [hcorrect kc hkc]
  · rintro k ctD ⟨ctK, hk⟩ hctD
    rw [ProbComp.eval_map, PMF.mem_support_map_iff] at hk
    obtain ⟨kc, hkc, rfl, rfl⟩ := hk
    exact E.decrypt_encrypt n _ (hsupport kc hkc) msg hmsg ctD hctD

end Cslib.Crypto.Encryption
