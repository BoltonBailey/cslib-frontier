/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.CPA
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
public import CslibFrontier.Crypto.Computational.PseudorandomFunction.Domain
public import CslibFrontier.Crypto.Protocols.SSH.LengthHidingIntegrity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.Negligible
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# OpenSSH Dual-Key Header-Masked Per-Packet AEAD: Confidentiality (`INDCPAAD`) and `AEAD` Security

This module proves dual-key header-masked per-packet chosen-plaintext confidentiality
(`NonceCipher.INDCPAAD`) and authenticated-encryption (`NonceCipher.AEAD`) reductions for
`sshLengthHidingCipher` (defined in `CslibFrontier.Crypto.Protocols.SSH.LengthHidingIntegrity`),
an abstract word-level construction inspired by OpenSSH `chacha20-poly1305@openssh.com`
(`PROTOCOL.chacha20poly1305`, rev. 1.5, tag `V_9_9_P1`, Sections `Detailed Construction` and
`Packet Handling`, lines 31-82).

## Model and scope

Under `sshLHValidPair`, challenge pairs `(m₀, m₁)` need only satisfy `lenBits n ≤ m₀.length`,
`lenBits n ≤ m₁.length`, and `mainValidPair n (m₀.drop (lenBits n)) (m₁.drop (lenBits n))`: their
`lenBits n`-bit header prefixes `m₀.take (lenBits n)` and `m₁.take (lenBits n)` may be distinct.
The 3-hop `game_trans` reduction (`advantage_indcpaAD_sshLengthHiding_le`) replaces the header PRF
(`K_1`) with lazy uniform masks (`lhCPAToHeaderPRF`), appeals to `uniformList_map_xorMask` to make
`encLen` independent of the header prefix, and reduces the middle hop (`b = false` vs `b = true`)
to `NonceCipher.INDCPAAD` of `mainAEAD` (`K_2`) via `lhCPAToMainINDCPAAD`. Combining with
`sshLengthHiding_ciphertextIntegrity` yields per-packet `NonceCipher.AEAD` (`sshLengthHiding_aead`).

Explicit scope boundaries relative to OpenSSH's TCP-stream `chacha20-poly1305@openssh.com`:
* **Equal-length per-packet `INDCPAAD` (not unequal-length or stream boundary hiding)**: for any
  length-preserving `mainAEAD` (where `mainValidPair` enforces equal payload lengths),
  `sshLHValidPair` collapses to `lenBits n ≤ m₀.length ∧ m₀.length = m₁.length`. Neither
  unequal-length hiding nor concatenated-stream boundary hiding (`IND$-CPA`) is proved here, and
  distinct headers under an equal-length `mainValidPair` are synthetic/unlinked to payload length.
* **Pre-framed ciphertexts (no pre-MAC length-decryption or fragmentation oracle)**:
  `sshLengthHidingCipher.decrypt` operates on pre-framed `encLen ++ mainCt` ciphertexts and exposes
  no TCP-stream fragmentation or pre-MAC length-decryption oracle.
* **Single-forgery `CiphertextIntegrity` in `NonceCipher.AEAD`**: `sshLengthHiding_aead` proves
  `NonceCipher.AEAD` (`INDCPAAD ∧ CiphertextIntegrity`, single-forgery), which is distinct from the
  multi-verification-query `INTCTXT` theorem `sshLengthHiding_intCtxt` in `LengthHidingIntegrity`.
* **No byte-level bridge to `ChaCha20Poly1305.sshChaChaSeal`**: `sshLengthHidingCipher` operates on
  abstract `List Bool` passing `delimit ad ++ encLen` as associated data rather than byte-level
  `poly1305Mac` over `encLength.toList ++ encPayload`.

## Main definitions

* `Cslib.Crypto.Protocols.SSH.lhCPAToHeaderPRFHandler`, `lhCPAToHeaderPRF`: explicit uniform
  strict oracle-PPT reduction from header-masked per-packet `INDCPAAD` to header PRF (`K_1`).
* `Cslib.Crypto.Protocols.SSH.lhCPAToMainHandler`, `lhCPAToMainINDCPAAD`: explicit uniform strict
  oracle-PPT reduction from the ideal-header hybrid to `mainAEAD` `INDCPAAD` (`K_2`).

## Main results

* `Cslib.Crypto.Protocols.SSH.isOraclePPT_lhCPAToHeaderPRF`,
  `isOraclePPT_lhCPAToMainINDCPAAD`: uniform strict oracle-PPT certificates.
* `Cslib.Crypto.Protocols.SSH.advantage_indcpaAD_sshLengthHiding_le`: concrete 3-hop bound.
* `Cslib.Crypto.Protocols.SSH.sshLengthHiding_indcpaAD`, `sshLengthHiding_aead`:
  asymptotic dual-key header-masked per-packet `INDCPAAD` and `NonceCipher.AEAD` security theorems.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Attack Game 4.2 and Definitions 4.2 and 4.4 (pp. 132-133,
  139-141), Section 9.5, Definitions 9.7-9.9 (pp. 378-379).
* OpenSSH `PROTOCOL.chacha20poly1305`, rev. 1.5 (`2020/02/21`, `openssh-portable` tag `V_9_9_P1`),
  Sections `Detailed Construction` and `Packet Handling` (lines 31-82).
-/

public section

namespace Cslib.Crypto.Protocols.SSH

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open Cslib.Crypto.NonceCipher (adCPACodec adCPACodec_decodeQuery_eq_ite cpaOracle cpaExperiment
  eval_cpaExperiment CiphertextLengthLE take_encSilentOption_some_of_le INDCPAAD AEAD
  encValidPairInput)
open scoped NNReal

/-! ### 1. Header-PRF reduction (`lhCPAToHeaderPRF`) -/

/-- Framed input encoding `(n, key, msg, ad, nonce)` for uniform polynomial-time nonce-based AEAD
encryption families. -/
abbrev encAEADEncryptInput :
    ℕ × List Bool × List Bool × List Bool × List Bool ↪ List Bool :=
  encProd encUnary (encProd encBits (encProd encBits (encProd encBits encBits)))

/-- Stateful CPA handler querying the external header PRF (`K_1`) on fresh valid nonces while
computing `mainAEAD.encrypt` locally under a privately sampled key `kMain` (`K_2`). -/
@[expose] def lhCPAToHeaderPRFHandler (lenBits : ℕ)
    (mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (mainValidPair : List Bool → List Bool → Bool) (validNonce : List Bool → Bool)
    (kMain : List Bool) (b : Bool) (request : Unit × List Bool) :
    StateT (Bool × List (List Bool)) (FunctionOracleComp Unit) (List Bool)
  | (ok, seen) =>
    match adCPACodec.decodeQuery request with
    | none => pure ([], (ok, seen))
    | some (pair, ad, nonce) =>
      if ok && sshLHValidPair lenBits mainValidPair pair.msg₀ pair.msg₁ &&
          validNonce nonce && decide (nonce ∉ seen) then
        let msg := pair.select b
        (fun mask =>
          let encLen := xorMask lenBits (msg.take lenBits) mask
          let mainCt := mainAEAD.encrypt kMain (msg.drop lenBits) (delimit ad ++ encLen) nonce
          (encSilentOption encBits (some (encLen ++ mainCt)), (true, nonce :: seen))) <$>
          (List.take lenBits <$> ProbOracleComp.query ((), nonce))
      else
        pure ([], (false, seen))

/-- Explicit uniform strict oracle-PPT reduction from dual-key header-masked per-packet `INDCPAAD`
(at challenge bit `b`) to `PseudorandomFunctionOn validNonce lenBits hdrPRF`. -/
@[expose] noncomputable def lhCPAToHeaderPRF (lenBits : ℕ → ℕ)
    (mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleMainKey : ℕ → ProbComp (List Bool))
    (mainValidPair : ℕ → List Bool → List Bool → Bool) (validNonce : ℕ → List Bool → Bool)
    (adversary : OracleDistinguisher) (b : Bool) : OracleDistinguisher :=
  fun n _ => do
    let kMain ← ProbOracleComp.sample (sampleMainKey n)
    let (guess, ok, _) ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (lhCPAToHeaderPRFHandler (lenBits n) (mainAEAD n) (mainValidPair n) (validNonce n)
            kMain b))
        (adversary n [])).run (true, [])
    return (ok && guess)

private theorem lhCPAToHeaderPRFHandler_eq_ite (lenBits : ℕ)
    (mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (mainValidPair : List Bool → List Bool → Bool) (validNonce : List Bool → Bool)
    (kMain : List Bool) (b : Bool) (request : Unit × List Bool)
    (state : Bool × List (List Bool)) :
    lhCPAToHeaderPRFHandler lenBits mainAEAD mainValidPair validNonce kMain b request state =
      let m₀ := undelimit request.2
      let rest₁ := dropDelimited request.2
      let m₁ := undelimit rest₁
      let rest₂ := dropDelimited rest₁
      let ad := undelimit rest₂
      let nonce := dropDelimited rest₂
      if delimit m₀ ++ delimit m₁ ++ delimit ad ++ nonce == request.2 then
        if state.1 && sshLHValidPair lenBits mainValidPair m₀ m₁ &&
            validNonce nonce && decide (nonce ∉ state.2) then
          let msg := if b then m₁ else m₀
          (fun mask =>
            let encLen := xorMask lenBits (msg.take lenBits) mask
            let mainCt := mainAEAD.encrypt kMain (msg.drop lenBits) (delimit ad ++ encLen) nonce
            (encSilentOption encBits (some (encLen ++ mainCt)), (true, nonce :: state.2))) <$>
            (List.take lenBits <$> ProbOracleComp.query ((), nonce))
        else
          pure ([], (false, state.2))
      else
        pure ([], state) := by
  rcases state with ⟨ok, seen⟩
  unfold lhCPAToHeaderPRFHandler
  rw [adCPACodec_decodeQuery_eq_ite]
  dsimp only
  by_cases hc : (delimit (undelimit request.2) ++ delimit (undelimit (dropDelimited request.2)) ++
      delimit (undelimit (dropDelimited (dropDelimited request.2))) ++
      dropDelimited (dropDelimited (dropDelimited request.2)) == request.2) = true
  · simp only [hc, ↓reduceIte]
    cases b <;> rfl
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]

private theorem isOraclePPTOn_lhCPAToHeaderPRFHandler {lenBits : ℕ → ℕ}
    {mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {mainValidPair : ℕ → List Bool → List Bool → Bool} {validNonce : ℕ → List Bool → Bool}
    (hlenBits : ComputableInPolyTime lenBits encUnary encUnary)
    (hmainEnc : ComputableInPolyTime
      (fun ((n, k, m, ad, nonce) : ℕ × List Bool × List Bool × List Bool × List Bool) =>
        (mainAEAD n).encrypt k m ad nonce)
      encAEADEncryptInput encBits)
    (hmainValid : ComputableInPolyTime
      (fun ((n, m₀, m₁) : ℕ × List Bool × List Bool) => mainValidPair n m₀ m₁)
      encValidPairInput encBool)
    (hvalidNonce : ComputableInPolyTime (fun p : ℕ × List Bool => validNonce p.1 p.2)
      (encProd encUnary encBits) encBool) (b : Bool) :
    IsOraclePPTOn
      (encHandlerCall (encProd (encProd encUnary encBits) encBits) (encFinEnum Unit)
        (encProd encBool (encList encBits)))
      (encProd encBits (encProd encBool (encList encBits)))
      (fun (((n, _), kMain), req, st) =>
        lhCPAToHeaderPRFHandler (lenBits n) (mainAEAD n) (mainValidPair n) (validNonce n)
          kMain b req st) := by
  simp_rw [lhCPAToHeaderPRFHandler_eq_ite]
  cases b <;> realize_ppt [encHandlerCall, sshLHValidPair, xorMask, padOrTruncBits]

private theorem lhCPAToHeaderPRFHandler_step_bound {lenBits : ℕ → ℕ}
    {mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {mainValidPair : ℕ → List Bool → List Bool → Bool} {validNonce : ℕ → List Bool → Bool}
    {cEnc dEnc : ℕ}
    (hEncBound : ∀ n k m ad nonce,
      ((mainAEAD n).encrypt k m ad nonce).length ≤
        cEnc * ((encProd encUnary (encProd encBits (encProd encBits
          (encProd encBits encBits))) (n, k, m, ad, nonce)).length + 1) ^ dEnc)
    (b : Bool) (n : ℕ) (kMain word : List Bool) (ok : Bool) (seen : List (List Bool))
    (result : List Bool × (Bool × List (List Bool)))
    (hresult : result ∈ OracleComp.support
      (lhCPAToHeaderPRFHandler (lenBits n) (mainAEAD n) (mainValidPair n) (validNonce n)
        kMain b ((), word) (ok, seen))) :
    let budget := lenBits n + 2 * word.length + 2 +
      cEnc * (2 * n + 2 * kMain.length + 6 * word.length + 4 * lenBits n + 20) ^ dEnc
    True ∧ result.1.length ≤ budget ∧
      (encProd encBool (encList encBits) result.2).length ≤
        (encProd encBool (encList encBits) (ok, seen)).length + budget := by
  unfold lhCPAToHeaderPRFHandler at hresult
  cases hdec : adCPACodec.decodeQuery ((), word) with
  | none =>
    simp only [hdec] at hresult
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
    exact ⟨trivial, by simp, by dsimp only; omega⟩
  | some q =>
    rcases q with ⟨⟨m₀, m₁⟩, ad, nonce⟩
    simp only [hdec] at hresult
    have hword : delimit m₀ ++ delimit m₁ ++ delimit ad ++ nonce = word :=
      congrArg Prod.snd ((adCPACodec.decodeQuery_eq_some_iff ((), word) _).mp hdec)
    have hlen : 2 * m₀.length + 2 * m₁.length + 2 * ad.length + nonce.length + 3 = word.length := by
      simp [← hword, length_delimit]
      omega
    split_ifs at hresult with hif
    · supp_cases hresult with ⟨mask, ⟨w, _, rfl⟩, rfl⟩
      have hmsgLen : ((MessagePair.mk m₀ m₁).select b).length ≤ word.length := by
        cases b <;> simp [MessagePair.select] <;> omega
      have hencLen : (xorMask (lenBits n) (((MessagePair.mk m₀ m₁).select b).take (lenBits n))
          (List.take (lenBits n) w)).length ≤ lenBits n := by
        simp only [xorMask, List.length_zipWith, length_padOrTruncBits]
        exact Nat.min_le_right _ _
      have hmainLe := hEncBound n kMain (((MessagePair.mk m₀ m₁).select b).drop (lenBits n))
        (delimit ad ++ xorMask (lenBits n)
          (((MessagePair.mk m₀ m₁).select b).take (lenBits n)) (List.take (lenBits n) w))
        nonce
      have hpow : ((encProd encUnary (encProd encBits (encProd encBits
          (encProd encBits encBits))))
          (n, kMain, ((MessagePair.mk m₀ m₁).select b).drop (lenBits n),
            delimit ad ++ xorMask (lenBits n)
              (((MessagePair.mk m₀ m₁).select b).take (lenBits n)) (List.take (lenBits n) w),
            nonce)).length + 1 ≤
          2 * n + 2 * kMain.length + 6 * word.length + 4 * lenBits n + 20 := by
        enc_len [List.length_drop]
      have hmainBound :=
        hmainLe.trans (Nat.mul_le_mul_left cEnc (Nat.pow_le_pow_left hpow dEnc))
      refine ⟨trivial, ?_, ?_⟩
      · enc_len
      · enc_len [List.length_singleton]
    · supp_cases hresult
      exact ⟨trivial, by simp, by enc_len [List.length_singleton]⟩

/-- **Uniform strict oracle-PPT certificate** for `lhCPAToHeaderPRF`. -/
theorem isOraclePPT_lhCPAToHeaderPRF {lenBits : ℕ → ℕ}
    {mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleMainKey : ℕ → ProbComp (List Bool)}
    {mainValidPair : ℕ → List Bool → List Bool → Bool} {validNonce : ℕ → List Bool → Bool}
    (hlenBits : ComputableInPolyTime lenBits encUnary encUnary)
    (hsampleKey : IsPPTOn encUnary encBits sampleMainKey)
    (hmainEnc : ComputableInPolyTime
      (fun ((n, k, m, ad, nonce) : ℕ × List Bool × List Bool × List Bool × List Bool) =>
        (mainAEAD n).encrypt k m ad nonce)
      encAEADEncryptInput encBits)
    (hmainValid : ComputableInPolyTime
      (fun ((n, m₀, m₁) : ℕ × List Bool × List Bool) => mainValidPair n m₀ m₁)
      encValidPairInput encBool)
    (hvalidNonce : ComputableInPolyTime (fun p : ℕ × List Bool => validNonce p.1 p.2)
      (encProd encUnary encBits) encBool)
    {adversary : OracleDistinguisher} (hAdv : IsOraclePPT encBool adversary) (b : Bool) :
    IsOraclePPT encBool
      (lhCPAToHeaderPRF lenBits mainAEAD sampleMainKey mainValidPair validNonce adversary b) := by
  have hhandler := isOraclePPTOn_lhCPAToHeaderPRFHandler hlenBits hmainEnc hmainValid hvalidNonce b
  obtain ⟨cEnc, dEnc, hEncBound⟩ := hmainEnc.polyBounded_length.exists_le
  have hresP : ComputableInPolyTime
      (fun (((n, _), kMain), word) =>
        lenBits n + 2 * word.length + 2 +
          cEnc * (2 * n + 2 * kMain.length + 6 * word.length + 4 * lenBits n + 20) ^ dEnc)
      (encProd (encProd (encProd encUnary encBits) encBits) encBits) encUnary := by
    realize_ppt
  have _ : IsOraclePPTOn (encProd (encProd encUnary encBits) encBits)
      (encProd encBool (encProd encBool (encList encBits)))
      (fun ((n, _), kMain) =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (lhCPAToHeaderPRFHandler (lenBits n) (mainAEAD n) (mainValidPair n) (validNonce n)
              kMain b))
          (adversary n [])).run (true, [])) := by
    apply hAdv.run_interpret_preprocess_open
      (input := encProd (encProd encUnary encBits) encBits)
      (operationEncoding := encFinEnum Unit)
      (stateEncoding := encProd encBool (encList encBits))
      (handler := fun ((n, _), kMain) =>
        lhCPAToHeaderPRFHandler (lenBits n) (mainAEAD n) (mainValidPair n) (validNonce n) kMain b)
      (prepare := fun ((n, _), _) => (n, ([] : List Bool)))
      (initial := fun _ => (true, ([] : List (List Bool))))
      (resources := fun ((n, _), kMain) word =>
        lenBits n + 2 * word.length + 2 +
          cEnc * (2 * n + 2 * kMain.length + 6 * word.length + 4 * lenBits n + 20) ^ dEnc)
      (by realize_ppt) hhandler (ComputableInPolyTime.const _)
      (fun _ _ => True) (fun _ => trivial) hresP
    rintro ⟨⟨n, _⟩, kMain⟩ ⟨⟨⟩, word⟩ ⟨ok, seen⟩ _ result hresult
    exact lhCPAToHeaderPRFHandler_step_bound
      (fun n' k m ad nonce => hEncBound (n', k, m, ad, nonce))
      b n kMain word ok seen result hresult
  realize_ppt [lhCPAToHeaderPRF]

/-! ### 2. Main-AEAD `INDCPAAD` reduction (`lhCPAToMainINDCPAAD`) -/

/-- Stateful CPA handler for the middle hop: samples fresh uniform `lenBits`-bit `encLen` for each
admissible query and forwards `(m₀.drop, m₁.drop, delimit ad ++ encLen, nonce)` to `mainAEAD`'s
`INDCPAAD` oracle, latching `ok := false` on any inadmissible or nonce-repeating query. -/
@[expose] noncomputable def lhCPAToMainHandler (lenBits : ℕ)
    (mainValidPair : List Bool → List Bool → Bool) (validNonce : List Bool → Bool)
    (mainCtBound : ℕ → ℕ) (request : Unit × List Bool) :
    StateT (Bool × List (List Bool)) (FunctionOracleComp Unit) (List Bool)
  | (ok, seen) =>
    match adCPACodec.decodeQuery request with
    | none => pure ([], (ok, seen))
    | some (pair, ad, nonce) =>
      if ok && sshLHValidPair lenBits mainValidPair pair.msg₀ pair.msg₁ &&
          validNonce nonce && decide (nonce ∉ seen) then do
        let encLen ← ProbOracleComp.sample (BitString.sampleList lenBits)
        let pay₀ := pair.msg₀.drop lenBits
        let pay₁ := pair.msg₁.drop lenBits
        let qWord := delimit pay₀ ++ delimit pay₁ ++ delimit (delimit ad ++ encLen) ++ nonce
        let reply ← List.take (mainCtBound pay₀.length + mainCtBound pay₁.length + 1) <$>
          ProbOracleComp.query ((), qWord)
        match (Decoder.option Decoder.bits).decode reply with
        | some mainCt => pure (encSilentOption encBits (some (encLen ++ mainCt)),
            (true, nonce :: seen))
        | none => pure ([], (false, seen))
      else
        pure ([], (false, seen))

/-- Explicit uniform strict oracle-PPT reduction from the ideal-header hybrid of
`sshLengthHidingCipher` to `NonceCipher.INDCPAAD` of `mainAEAD`. -/
@[expose] noncomputable def lhCPAToMainINDCPAAD (lenBits : ℕ → ℕ)
    (mainValidPair : ℕ → List Bool → List Bool → Bool) (validNonce : ℕ → List Bool → Bool)
    (mainCtBound : ℕ → ℕ → ℕ) (adversary : OracleDistinguisher) : OracleDistinguisher :=
  fun n _ => do
    let (guess, ok, _) ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (lhCPAToMainHandler (lenBits n) (mainValidPair n) (validNonce n) (mainCtBound n)))
        (adversary n [])).run (true, [])
    return (ok && guess)

private theorem lhCPAToMainHandler_eq_ite (lenBits : ℕ)
    (mainValidPair : List Bool → List Bool → Bool) (validNonce : List Bool → Bool)
    (mainCtBound : ℕ → ℕ) (request : Unit × List Bool) (state : Bool × List (List Bool)) :
    lhCPAToMainHandler lenBits mainValidPair validNonce mainCtBound request state =
      let m₀ := undelimit request.2
      let rest₁ := dropDelimited request.2
      let m₁ := undelimit rest₁
      let rest₂ := dropDelimited rest₁
      let ad := undelimit rest₂
      let nonce := dropDelimited rest₂
      if delimit m₀ ++ delimit m₁ ++ delimit ad ++ nonce == request.2 then
        if state.1 && sshLHValidPair lenBits mainValidPair m₀ m₁ &&
            validNonce nonce && decide (nonce ∉ state.2) then do
          let encLen ← ProbOracleComp.sample (BitString.sampleList lenBits)
          let pay₀ := m₀.drop lenBits
          let pay₁ := m₁.drop lenBits
          let qWord := delimit pay₀ ++ delimit pay₁ ++ delimit (delimit ad ++ encLen) ++ nonce
          let reply ← List.take (mainCtBound pay₀.length + mainCtBound pay₁.length + 1) <$>
            ProbOracleComp.query ((), qWord)
          match (Decoder.option Decoder.bits).decode reply with
          | some mainCt => pure (encSilentOption encBits (some (encLen ++ mainCt)),
              (true, nonce :: state.2))
          | none => pure ([], (false, state.2))
        else
          pure ([], (false, state.2))
      else
        pure ([], state) := by
  rcases state with ⟨ok, seen⟩
  unfold lhCPAToMainHandler
  rw [adCPACodec_decodeQuery_eq_ite]
  dsimp only
  by_cases hc : (delimit (undelimit request.2) ++ delimit (undelimit (dropDelimited request.2)) ++
      delimit (undelimit (dropDelimited (dropDelimited request.2))) ++
      dropDelimited (dropDelimited (dropDelimited request.2)) == request.2) = true
  · simp only [hc, ↓reduceIte]
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]

private theorem isOraclePPTOn_lhCPAToMainHandler {lenBits : ℕ → ℕ}
    {mainValidPair : ℕ → List Bool → List Bool → Bool} {validNonce : ℕ → List Bool → Bool}
    {mainCtBound : ℕ → ℕ → ℕ}
    (hlenBits : ComputableInPolyTime lenBits encUnary encUnary)
    (hmainValid : ComputableInPolyTime
      (fun ((n, m₀, m₁) : ℕ × List Bool × List Bool) => mainValidPair n m₀ m₁)
      encValidPairInput encBool)
    (hvalidNonce : ComputableInPolyTime (fun p : ℕ × List Bool => validNonce p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => mainCtBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPTOn
      (encHandlerCall (encProd encUnary encBits) (encFinEnum Unit)
        (encProd encBool (encList encBits)))
      (encProd encBits (encProd encBool (encList encBits)))
      (fun ((n, _), req, st) =>
        lhCPAToMainHandler (lenBits n) (mainValidPair n) (validNonce n)
          (mainCtBound n) req st) := by
  have _ : ComputableInPolyTime (Decoder.option Decoder.bits).decode encBits
      (encSilentOption encBits) := (Decoder.option Decoder.bits).computableInPolyTime
  simp_rw [lhCPAToMainHandler_eq_ite]
  realize_ppt [encHandlerCall, sshLHValidPair]

private theorem lhCPAToMainHandler_step_bound {lenBits : ℕ → ℕ}
    {mainValidPair : ℕ → List Bool → List Bool → Bool} {validNonce : ℕ → List Bool → Bool}
    {mainCtBound : ℕ → ℕ → ℕ}
    (n : ℕ) (word : List Bool) (ok : Bool) (seen : List (List Bool))
    (result : List Bool × (Bool × List (List Bool)))
    (hresult : result ∈ OracleComp.support
      (lhCPAToMainHandler (lenBits n) (mainValidPair n) (validNonce n) (mainCtBound n)
        ((), word) (ok, seen))) :
    let budget := lenBits n + mainCtBound n ((undelimit word).drop (lenBits n)).length +
      mainCtBound n ((undelimit (dropDelimited word)).drop (lenBits n)).length +
      2 * word.length + 4
    True ∧ result.1.length ≤ budget ∧
      (encProd encBool (encList encBits) result.2).length ≤
        (encProd encBool (encList encBits) (ok, seen)).length + budget := by
  unfold lhCPAToMainHandler at hresult
  cases hdec : adCPACodec.decodeQuery ((), word) with
  | none =>
    simp only [hdec] at hresult
    obtain rfl := OracleComp.eq_of_mem_supportWith_pure hresult
    exact ⟨trivial, by simp, by dsimp only; omega⟩
  | some q =>
    rcases q with ⟨⟨m₀, m₁⟩, ad, nonce⟩
    simp only [hdec] at hresult
    have hword : delimit m₀ ++ delimit m₁ ++ delimit ad ++ nonce = word :=
      congrArg Prod.snd ((adCPACodec.decodeQuery_eq_some_iff ((), word) _).mp hdec)
    have hm₀ : undelimit word = m₀ := by
      rw [← hword, List.append_assoc, List.append_assoc, undelimit_delimit_append]
    have hm₁ : undelimit (dropDelimited word) = m₁ := by
      rw [← hword, List.append_assoc, List.append_assoc, dropDelimited_delimit_append,
        undelimit_delimit_append]
    have hlen : 2 * m₀.length + 2 * m₁.length + 2 * ad.length + nonce.length + 3 = word.length := by
      simp [← hword, length_delimit]
      omega
    split_ifs at hresult with hif
    · supp_cases hresult with ⟨encLen, hencMem, reply, ⟨raw, _, rfl⟩, hfin⟩
      change encLen ∈ OracleComp.support (ProbOracleComp.sample (BitString.sampleList (lenBits n)))
        at hencMem
      rw [ProbOracleComp.support_sample, BitString.eval_sampleList] at hencMem
      have hencLen : encLen.length = lenBits n :=
        BitString.length_of_mem_support_uniformList hencMem
      cases htake : List.take (mainCtBound n (m₀.drop (lenBits n)).length +
          mainCtBound n (m₁.drop (lenBits n)).length + 1) raw with
      | nil =>
        simp only [htake, Decoder.option, List.isEmpty_nil, ↓reduceIte] at hfin
        supp_cases hfin
        exact ⟨trivial, by simp, by enc_len [List.length_singleton]⟩
      | cons bit bs =>
        simp only [htake, Decoder.option, Decoder.bits, List.isEmpty_cons, Bool.false_eq_true,
          ↓reduceIte, List.tail_cons] at hfin
        supp_cases hfin
        have hbsLe : (bit :: bs).length ≤ mainCtBound n (m₀.drop (lenBits n)).length +
            mainCtBound n (m₁.drop (lenBits n)).length + 1 := by
          rw [← htake]
          exact List.length_take_le _ _
        refine ⟨trivial, ?_, ?_⟩
        · simp only [encSilentOption_some, encBits_apply, id_eq, List.length_cons,
            List.length_append, hencLen, hm₀, hm₁] at hbsLe ⊢
          omega
        · enc_len [List.length_singleton]
    · supp_cases hresult
      exact ⟨trivial, by simp, by enc_len [List.length_singleton]⟩

/-- **Uniform strict oracle-PPT certificate** for `lhCPAToMainINDCPAAD`. -/
theorem isOraclePPT_lhCPAToMainINDCPAAD {lenBits : ℕ → ℕ}
    {mainValidPair : ℕ → List Bool → List Bool → Bool} {validNonce : ℕ → List Bool → Bool}
    {mainCtBound : ℕ → ℕ → ℕ}
    (hlenBits : ComputableInPolyTime lenBits encUnary encUnary)
    (hmainValid : ComputableInPolyTime
      (fun ((n, m₀, m₁) : ℕ × List Bool × List Bool) => mainValidPair n m₀ m₁)
      encValidPairInput encBool)
    (hvalidNonce : ComputableInPolyTime (fun p : ℕ × List Bool => validNonce p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => mainCtBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : OracleDistinguisher} (hAdv : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool
      (lhCPAToMainINDCPAAD lenBits mainValidPair validNonce mainCtBound adversary) := by
  have hhandler := isOraclePPTOn_lhCPAToMainHandler hlenBits hmainValid hvalidNonce hctBound
  have hresP : ComputableInPolyTime
      (fun ((n, _), word) =>
        lenBits n + mainCtBound n ((undelimit word).drop (lenBits n)).length +
          mainCtBound n ((undelimit (dropDelimited word)).drop (lenBits n)).length +
          2 * word.length + 4)
      (encProd (encProd encUnary encBits) encBits) encUnary := by
    realize_ppt
  have _ : IsOraclePPTOn (encProd encUnary encBits)
      (encProd encBool (encProd encBool (encList encBits)))
      (fun (n, _) =>
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (lhCPAToMainHandler (lenBits n) (mainValidPair n) (validNonce n) (mainCtBound n)))
          (adversary n [])).run (true, [])) := by
    apply hAdv.run_interpret_preprocess_open
      (input := encProd encUnary encBits)
      (operationEncoding := encFinEnum Unit)
      (stateEncoding := encProd encBool (encList encBits))
      (handler := fun (n, _) =>
        lhCPAToMainHandler (lenBits n) (mainValidPair n) (validNonce n) (mainCtBound n))
      (prepare := fun (n, _) => (n, ([] : List Bool)))
      (initial := fun _ => (true, ([] : List (List Bool))))
      (resources := fun (n, _) word =>
        lenBits n + mainCtBound n ((undelimit word).drop (lenBits n)).length +
          mainCtBound n ((undelimit (dropDelimited word)).drop (lenBits n)).length +
          2 * word.length + 4)
      (by realize_ppt) hhandler (ComputableInPolyTime.const _)
      (fun _ _ => True) (fun _ => trivial) hresP
    rintro ⟨n, _⟩ ⟨⟨⟩, word⟩ ⟨ok, seen⟩ _ result hresult
    exact lhCPAToMainHandler_step_bound n word ok seen result hresult
  realize_ppt [lhCPAToMainINDCPAAD]

/-! ### 3. Intermediate ideal-header hybrid and exact hop identities -/

private noncomputable def sshLHIdealHdrOracle (lenBits : ℕ)
    (mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (mainValidPair : List Bool → List Bool → Bool) (validNonce : List Bool → Bool)
    (kMain : List Bool) (b : Bool) (request : Unit × List Bool) :
    StateT (Bool × List (List Bool)) PMF (List Bool)
  | (ok, seen) =>
    match adCPACodec.decodeQuery request with
    | none => PMF.pure ([], (ok, seen))
    | some (pair, ad, nonce) =>
      if ok && sshLHValidPair lenBits mainValidPair pair.msg₀ pair.msg₁ &&
          validNonce nonce && decide (nonce ∉ seen) then
        (BitString.uniformList lenBits).map fun encLen =>
          let mainCt := mainAEAD.encrypt kMain ((pair.select b).drop lenBits)
            (delimit ad ++ encLen) nonce
          (encSilentOption encBits (some (encLen ++ mainCt)), (true, nonce :: seen))
      else
        PMF.pure ([], (false, seen))

private noncomputable def sshLHIdealHdrGame (lenBits : ℕ)
    (mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleMainKey : ProbComp (List Bool)) (mainValidPair : List Bool → List Bool → Bool)
    (validNonce : List Bool → Bool) (adversary : FunctionOracleComp Unit Bool) (b : Bool) : Game :=
  (ProbComp.eval sampleMainKey).bind fun kMain =>
    (ProbOracleComp.runWith
      (sshLHIdealHdrOracle lenBits mainAEAD mainValidPair validNonce kMain b)
      adversary (true, [])).map fun (guess, ok, _) => ok && guess

private def hdrCacheInv :
    (Bool × List (List Bool)) × List (List Bool × List Bool) → Prop
  | ((_, seen), cache) => ∀ p ∈ cache, p.1 ∈ seen

private def mainStateInv :
    (Bool × List (List Bool)) × (Bool × List (List Bool)) → Prop
  | ((ok, seen), (mOk, mSeen)) => ok = true → mOk = true ∧ seen = mSeen

private theorem eval_prfRealGameOn_lhCPAToHeaderPRF
    {lenBits : ℕ → ℕ} {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleMainKey : ℕ → ProbComp (List Bool)}
    {mainValidPair : ℕ → List Bool → List Bool → Bool} {validNonce : ℕ → List Bool → Bool}
    (hHdrLen : ∀ k q, validNonce k.length q = true → (hdrPRF k q).length = lenBits k.length)
    (adversary : OracleDistinguisher) (b : Bool) (n : ℕ) :
    ProbComp.eval (prfRealGameOn validNonce hdrPRF
        (lhCPAToHeaderPRF lenBits mainAEAD sampleMainKey mainValidPair validNonce adversary b) n) =
      ProbComp.eval ((sshLengthHidingCipher (lenBits n) hdrPRF (mainAEAD n)).cpaExperiment
        (sampleDualKey sampleMainKey n) (sshLHValidPair (lenBits n) (mainValidPair n))
        (validNonce n) (adCPACodec.adapt (adversary n [])) b) := by
  rw [prfRealGameOn, eval_cpaExperiment]
  simp only [lhCPAToHeaderPRF, sampleDualKey, ProbComp.eval_bind, ProbComp.eval_pure,
    ProbOracleComp.eval_run_eq_evalWith, PMF.bind_bind, PMF.pure_bind]
  refine PMF.bind_congr_on_support _ _ _ fun kHdr hkHdr => ?_
  rw [BitString.eval_sampleList] at hkHdr
  have hkHdrLen : kHdr.length = n := BitString.length_of_mem_support_uniformList hkHdr
  rw [OracleComp.evalWith_bind, ProbOracleComp.evalWith_sumHandler_unifOracle_sample]
  refine congrArg (PMF.bind _) (funext fun kMain => ?_)
  rw [OracleComp.evalWith_bind, ProbOracleComp.evalWith_run_interpret, adCPACodec.runWith_adapt]
  have horacle : (fun q state =>
      OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle
          fun r => PMF.pure (prfOracleOn (validNonce n) hdrPRF kHdr r.2))
        ((lhCPAToHeaderPRFHandler (lenBits n) (mainAEAD n) (mainValidPair n) (validNonce n)
          kMain b q).run state)) =
      adCPACodec.functionOracle (m := StateT (Bool × List (List Bool)) PMF)
        fun q s => ProbComp.eval ((sshLengthHidingCipher (lenBits n) hdrPRF (mainAEAD n)).cpaOracle
          (sshLHValidPair (lenBits n) (mainValidPair n)) (validNonce n)
          (encProd encBits encBits (kHdr, kMain)) b q s) := by
    funext req ⟨ok, seen⟩
    dsimp only [lhCPAToHeaderPRFHandler, StateT.run]
    cases hdec : adCPACodec.decodeQuery req with
    | none =>
      rw [adCPACodec.functionOracle_stateT_of_none _ hdec]
      rfl
    | some q =>
      rcases q with ⟨pair, ad, nonce⟩
      rw [adCPACodec.functionOracle_stateT_of_some _ hdec]
      dsimp only
      simp only [cpaOracle]
      split_ifs
      · rename_i hif1 _
        have hvn : validNonce n nonce = true := by
          simp only [Bool.and_eq_true] at hif1
          obtain ⟨⟨_, hvn⟩, _⟩ := hif1
          exact hvn
        have hprfLen : (hdrPRF kHdr nonce).length = lenBits n := by
          rw [← hkHdrLen] at hvn ⊢
          exact hHdrLen kHdr nonce hvn
        simp only [Functor.map_map, OracleComp.evalWith_map,
          ProbOracleComp.evalWith_sumHandler_query, prfOracleOn, hvn, ↓reduceIte,
          List.take_of_length_le hprfLen.le, pmf_norm, sshLengthHidingCipher, encProd_apply,
          encBits_apply, undelimit_delimit_append, dropDelimited_delimit_append, adCPACodec]
      · rename_i hif1 hif2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hif1 hif2
        exact absurd hif1 hif2
      · rename_i hif1 hif2
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hif1 hif2
        exact absurd hif2 hif1
      · simp only [pmf_norm, adCPACodec]
        rfl
  rw [horacle]
  rfl

private noncomputable def hdrIdealComposedOracle (lenBits : ℕ)
    (mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (mainValidPair : List Bool → List Bool → Bool) (validNonce : List Bool → Bool)
    (kMain : List Bool) (b : Bool) (req : Unit × List Bool)
    (st : (Bool × List (List Bool)) × List (List Bool × List Bool)) :
    PMF (List Bool × (Bool × List (List Bool)) × List (List Bool × List Bool)) :=
  (ProbOracleComp.runWith
    (fun r c => ProbComp.eval (cachedRandomFunctionOracle validNonce lenBits r.2 c))
    ((lhCPAToHeaderPRFHandler lenBits mainAEAD mainValidPair validNonce kMain b req).run st.1)
    st.2).map fun ⟨⟨a, s⟩, c⟩ => (a, s, c)

private theorem hdrIdealComposed_eq (lenBits : ℕ)
    (mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (mainValidPair : List Bool → List Bool → Bool) (validNonce : List Bool → Bool)
    (kMain : List Bool) (b : Bool) (req : Unit × List Bool)
    (ok : Bool) (seen : List (List Bool)) (cache : List (List Bool × List Bool))
    (hinv : hdrCacheInv ((ok, seen), cache)) :
    hdrIdealComposedOracle lenBits mainAEAD mainValidPair validNonce kMain b req
        ((ok, seen), cache) =
      match adCPACodec.decodeQuery req with
      | none => PMF.pure ([], (ok, seen), cache)
      | some (pair, ad, nonce) =>
        if ok && sshLHValidPair lenBits mainValidPair pair.msg₀ pair.msg₁ &&
            validNonce nonce && decide (nonce ∉ seen) then
          (BitString.uniformList lenBits).map fun mask =>
            let encLen := xorMask lenBits ((pair.select b).take lenBits) mask
            let mainCt := mainAEAD.encrypt kMain ((pair.select b).drop lenBits)
              (delimit ad ++ encLen) nonce
            (encSilentOption encBits (some (encLen ++ mainCt)),
              (true, nonce :: seen), (nonce, mask) :: cache)
        else
          PMF.pure ([], (false, seen), cache) := by
  dsimp only [hdrIdealComposedOracle, lhCPAToHeaderPRFHandler, StateT.run]
  cases hdec : adCPACodec.decodeQuery req with
  | none => simp [runWith_norm, PMF.pure_map]
  | some q =>
    rcases q with ⟨pair, ad, nonce⟩
    dsimp only
    split_ifs with hif
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hif
      obtain ⟨⟨_, hvn⟩, hfresh⟩ := hif
      have hlookup : cache.lookup nonce = none :=
        List.lookup_eq_none_iff.2 fun p hp => bne_iff_ne.2 fun h => hfresh (h ▸ hinv p hp)
      simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query,
        eval_cachedSamplerOracle, cachedDistOracle, hvn, ↓reduceIte, memoize, hlookup,
        BitString.eval_sampleList, pmf_norm, Prod.map_apply, id_eq, PMF.map]
      refine PMF.bind_congr_on_support _ _ _ fun mask hmask => ?_
      have hmaskLen := BitString.length_of_mem_support_uniformList hmask
      simp [List.take_of_length_le hmaskLen.le]
    · simp [runWith_norm, PMF.pure_map]

private theorem hdrIdealComposed_preserve (lenBits : ℕ)
    (mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (mainValidPair : List Bool → List Bool → Bool) (validNonce : List Bool → Bool)
    (kMain : List Bool) (b : Bool) (req : Unit × List Bool)
    (st : (Bool × List (List Bool)) × List (List Bool × List Bool))
    (hinv : hdrCacheInv st)
    (ans : List Bool) (st' : (Bool × List (List Bool)) × List (List Bool × List Bool))
    (hmem : (ans, st') ∈
      (hdrIdealComposedOracle lenBits mainAEAD mainValidPair validNonce kMain b req st).support) :
    hdrCacheInv st' := by
  rcases st with ⟨⟨ok, seen⟩, cache⟩
  rw [hdrIdealComposed_eq lenBits mainAEAD mainValidPair validNonce kMain b req ok seen cache hinv]
    at hmem
  cases hdec : adCPACodec.decodeQuery req with
  | none =>
    simp only [hdec] at hmem
    supp_cases hmem
    exact hinv
  | some q =>
    rcases q with ⟨pair, ad, nonce⟩
    simp only [hdec] at hmem
    split_ifs at hmem with hif
    · supp_cases hmem with ⟨mask, _, _, rfl⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hinv p hp')
    · supp_cases hmem
      exact hinv

private theorem hdrIdealComposed_step (lenBits : ℕ)
    (mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (mainValidPair : List Bool → List Bool → Bool) (validNonce : List Bool → Bool)
    (kMain : List Bool) (b : Bool) (req : Unit × List Bool)
    (st : (Bool × List (List Bool)) × List (List Bool × List Bool))
    (hinv : hdrCacheInv st) :
    (hdrIdealComposedOracle lenBits mainAEAD mainValidPair validNonce kMain b req st).map
        (fun (a, s) => (a, s.1)) =
      sshLHIdealHdrOracle lenBits mainAEAD mainValidPair validNonce kMain b req st.1 := by
  rcases st with ⟨⟨ok, seen⟩, cache⟩
  rw [hdrIdealComposed_eq lenBits mainAEAD mainValidPair validNonce kMain b req ok seen cache hinv]
  dsimp only [sshLHIdealHdrOracle]
  cases hdec : adCPACodec.decodeQuery req with
  | none => simp
  | some q =>
    rcases q with ⟨pair, ad, nonce⟩
    dsimp only
    split_ifs with hif
    · have htakeLen : ((pair.select b).take lenBits).length = lenBits := by
        simp only [sshLHValidPair, Bool.and_eq_true, decide_eq_true_eq] at hif
        obtain ⟨⟨⟨_, ⟨h0, h1⟩, _⟩, _⟩, _⟩ := hif
        cases b <;> simp [MessagePair.select, List.length_take, h0, h1]
      conv_rhs => rw [← uniformList_map_xorMask htakeLen]
      rw [PMF.map_comp, PMF.map_comp]
      rfl
    · simp

private theorem eval_prfIdealGameOn_lhCPAToHeaderPRF
    {lenBits : ℕ → ℕ}
    {mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleMainKey : ℕ → ProbComp (List Bool)}
    {mainValidPair : ℕ → List Bool → List Bool → Bool} {validNonce : ℕ → List Bool → Bool}
    (adversary : OracleDistinguisher) (b : Bool) (n : ℕ) :
    ProbComp.eval (prfIdealGameOn validNonce lenBits
        (lhCPAToHeaderPRF lenBits mainAEAD sampleMainKey mainValidPair validNonce adversary b) n) =
      sshLHIdealHdrGame (lenBits n) (mainAEAD n) (sampleMainKey n) (mainValidPair n)
        (validNonce n) (adversary n []) b := by
  rw [prfIdealGameOn, sshLHIdealHdrGame, ProbComp.eval_map,
    ProbOracleComp.eval_run_interpret_eq_runWith]
  simp only [lhCPAToHeaderPRF, ProbOracleComp.runWith_sample_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun kMain => ?_)
  rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_run_interpret]
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (hdrIdealComposedOracle (lenBits n) (mainAEAD n) (mainValidPair n) (validNonce n) kMain b)
    (sshLHIdealHdrOracle (lenBits n) (mainAEAD n) (mainValidPair n) (validNonce n) kMain b)
    Prod.fst hdrCacheInv
    (hdrIdealComposed_preserve (lenBits n) (mainAEAD n) (mainValidPair n) (validNonce n) kMain b)
    (hdrIdealComposed_step (lenBits n) (mainAEAD n) (mainValidPair n) (validNonce n) kMain b)
    (adversary n []) ((true, []), []) (by simp [hdrCacheInv])
  rw [← hsim]
  simp only [PMF.map_bind, PMF.map_comp, PMF.bind_map, runWith_norm, PMF.pure_map,
    Function.comp_def]
  rfl

private noncomputable def mainCPAComposedOracle (lenBits : ℕ)
    (mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (mainValidPair : List Bool → List Bool → Bool) (validNonce : List Bool → Bool)
    (mainCtBound : ℕ → ℕ) (kMain : List Bool) (b : Bool) (req : Unit × List Bool)
    (st : (Bool × List (List Bool)) × (Bool × List (List Bool))) :
    PMF (List Bool × (Bool × List (List Bool)) × (Bool × List (List Bool))) :=
  let mainWordOracle := adCPACodec.functionOracle (m := StateT (Bool × List (List Bool)) PMF)
    fun q s => ProbComp.eval (mainAEAD.cpaOracle mainValidPair validNonce kMain b q s)
  (ProbOracleComp.runWith mainWordOracle
    ((lhCPAToMainHandler lenBits mainValidPair validNonce mainCtBound req).run st.1) st.2).map
    fun ⟨⟨a, s⟩, ms⟩ => (a, s, ms)

private theorem mainCPAComposed_eq {lenBits : ℕ}
    {mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {mainValidPair : List Bool → List Bool → Bool} {validNonce : List Bool → Bool}
    {mainCtBound : ℕ → ℕ} {kMain : List Bool} {b : Bool}
    (hct : ∀ pay₀ pay₁ ad nonce, mainValidPair pay₀ pay₁ = true → validNonce nonce = true →
      (mainAEAD.encrypt kMain ((MessagePair.mk pay₀ pay₁).select b) ad nonce).length ≤
        mainCtBound pay₀.length + mainCtBound pay₁.length)
    (req : Unit × List Bool) (ok : Bool) (seen : List (List Bool))
    (mOk : Bool) (mSeen : List (List Bool))
    (hinv : mainStateInv ((ok, seen), (mOk, mSeen))) :
    mainCPAComposedOracle lenBits mainAEAD mainValidPair validNonce mainCtBound kMain b req
        ((ok, seen), (mOk, mSeen)) =
      match adCPACodec.decodeQuery req with
      | none => PMF.pure ([], (ok, seen), (mOk, mSeen))
      | some (pair, ad, nonce) =>
        if ok && sshLHValidPair lenBits mainValidPair pair.msg₀ pair.msg₁ &&
            validNonce nonce && decide (nonce ∉ seen) then
          (BitString.uniformList lenBits).map fun encLen =>
            let mainCt := mainAEAD.encrypt kMain ((pair.select b).drop lenBits)
              (delimit ad ++ encLen) nonce
            (encSilentOption encBits (some (encLen ++ mainCt)),
              (true, nonce :: seen), (true, nonce :: mSeen))
        else
          PMF.pure ([], (false, seen), (mOk, mSeen)) := by
  dsimp only [mainCPAComposedOracle, lhCPAToMainHandler, StateT.run]
  cases hdec : adCPACodec.decodeQuery req with
  | none => simp [runWith_norm, PMF.pure_map]
  | some q =>
    rcases q with ⟨⟨m₀, m₁⟩, ad, nonce⟩
    dsimp only
    split_ifs with hif
    · simp only [sshLHValidPair, Bool.and_eq_true, decide_eq_true_eq] at hif
      obtain ⟨⟨⟨hok, ⟨_, _⟩, hmvp⟩, hvn⟩, hfresh⟩ := hif
      obtain ⟨hmOk, hseenEq⟩ := hinv hok
      have hfresh' : nonce ∉ mSeen := hseenEq ▸ hfresh
      simp only [ProbOracleComp.runWith_sample_bind, BitString.eval_sampleList, PMF.map_bind]
      change (BitString.uniformList lenBits).bind _ = (BitString.uniformList lenBits).bind _
      refine PMF.bind_congr_on_support _ _ _ fun encLen _ => ?_
      set pay₀ := m₀.drop lenBits
      set pay₁ := m₁.drop lenBits
      set mainCt := mainAEAD.encrypt kMain ((MessagePair.mk pay₀ pay₁).select b)
        (delimit ad ++ encLen) nonce
      have hqDec : adCPACodec.decodeQuery
          ((), delimit pay₀ ++ delimit pay₁ ++ delimit (delimit ad ++ encLen) ++ nonce) =
          some (⟨pay₀, pay₁⟩, delimit ad ++ encLen, nonce) :=
        (adCPACodec.decodeQuery_eq_some_iff _ _).mpr rfl
      have htake : List.take (mainCtBound pay₀.length + mainCtBound pay₁.length + 1)
          (encSilentOption encBits (some mainCt)) = encSilentOption encBits (some mainCt) :=
        take_encSilentOption_some_of_le (hct pay₀ pay₁ (delimit ad ++ encLen) nonce hmvp hvn)
      have hdecCt : (Decoder.option Decoder.bits).decode (encSilentOption encBits (some mainCt)) =
          some mainCt := (Decoder.option Decoder.bits).decode_enc _
      have hselDrop : ((MessagePair.mk pay₀ pay₁).select b) =
          ((MessagePair.mk m₀ m₁).select b).drop lenBits := by
        cases b <;> rfl
      simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query]
      rw [adCPACodec.functionOracle_stateT_of_some _ hqDec]
      simp only [cpaOracle]
      split_ifs with hif2
      · simp only [pmf_norm, adCPACodec, Prod.map_apply, id_eq]
        rw [show mainAEAD.encrypt kMain ((MessagePair.mk pay₀ pay₁).select b)
            (delimit ad ++ encLen) nonce = mainCt from rfl, htake, hdecCt]
        simp only [runWith_norm, PMF.pure_map, mainCt, hselDrop]
      · exact absurd (by simp [hmOk, hmvp, hvn, hfresh']) hif2
    · simp [runWith_norm, PMF.pure_map]

private theorem mainCPAComposed_preserve {lenBits : ℕ}
    {mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {mainValidPair : List Bool → List Bool → Bool} {validNonce : List Bool → Bool}
    {mainCtBound : ℕ → ℕ} {kMain : List Bool} {b : Bool}
    (hct : ∀ pay₀ pay₁ ad nonce, mainValidPair pay₀ pay₁ = true → validNonce nonce = true →
      (mainAEAD.encrypt kMain ((MessagePair.mk pay₀ pay₁).select b) ad nonce).length ≤
        mainCtBound pay₀.length + mainCtBound pay₁.length)
    (req : Unit × List Bool) (st : (Bool × List (List Bool)) × (Bool × List (List Bool)))
    (hinv : mainStateInv st)
    (ans : List Bool) (st' : (Bool × List (List Bool)) × (Bool × List (List Bool)))
    (hmem : (ans, st') ∈ (mainCPAComposedOracle lenBits mainAEAD mainValidPair validNonce
      mainCtBound kMain b req st).support) :
    mainStateInv st' := by
  rcases st with ⟨⟨ok, seen⟩, ⟨mOk, mSeen⟩⟩
  rw [mainCPAComposed_eq hct req ok seen mOk mSeen hinv] at hmem
  cases hdec : adCPACodec.decodeQuery req with
  | none =>
    simp only [hdec] at hmem
    supp_cases hmem
    exact hinv
  | some q =>
    rcases q with ⟨pair, ad, nonce⟩
    simp only [hdec] at hmem
    split_ifs at hmem with hif
    · simp only [Bool.and_eq_true] at hif
      obtain ⟨_, hseenEq⟩ := hinv hif.1.1.1
      supp_cases hmem with ⟨encLen, _, _, rfl⟩
      intro _
      exact ⟨rfl, congrArg (nonce :: ·) hseenEq⟩
    · supp_cases hmem
      intro hfalse
      cases hfalse

private theorem mainCPAComposed_step {lenBits : ℕ}
    {mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {mainValidPair : List Bool → List Bool → Bool} {validNonce : List Bool → Bool}
    {mainCtBound : ℕ → ℕ} {kMain : List Bool} {b : Bool}
    (hct : ∀ pay₀ pay₁ ad nonce, mainValidPair pay₀ pay₁ = true → validNonce nonce = true →
      (mainAEAD.encrypt kMain ((MessagePair.mk pay₀ pay₁).select b) ad nonce).length ≤
        mainCtBound pay₀.length + mainCtBound pay₁.length)
    (req : Unit × List Bool) (st : (Bool × List (List Bool)) × (Bool × List (List Bool)))
    (hinv : mainStateInv st) :
    (mainCPAComposedOracle lenBits mainAEAD mainValidPair validNonce mainCtBound kMain b req
        st).map (fun (a, s) => (a, s.1)) =
      sshLHIdealHdrOracle lenBits mainAEAD mainValidPair validNonce kMain b req st.1 := by
  rcases st with ⟨⟨ok, seen⟩, ⟨mOk, mSeen⟩⟩
  rw [mainCPAComposed_eq hct req ok seen mOk mSeen hinv]
  dsimp only [sshLHIdealHdrOracle]
  cases hdec : adCPACodec.decodeQuery req with
  | none => simp
  | some q =>
    rcases q with ⟨pair, ad, nonce⟩
    dsimp only
    split_ifs with hif
    · rw [PMF.map_comp]
      rfl
    · simp

private theorem eval_cpaExperiment_lhCPAToMainINDCPAAD
    {lenBits : ℕ → ℕ}
    {mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleMainKey : ℕ → ProbComp (List Bool)}
    {mainValidPair : ℕ → List Bool → List Bool → Bool} {validNonce : ℕ → List Bool → Bool}
    {mainCtBound : ℕ → ℕ → ℕ} (adversary : OracleDistinguisher) (b : Bool) (n : ℕ)
    (hctPair : ∀ k ∈ (ProbComp.eval (sampleMainKey n)).support,
      ∀ pay₀ pay₁ ad nonce, mainValidPair n pay₀ pay₁ = true → validNonce n nonce = true →
        ∀ b', ((mainAEAD n).encrypt k ((MessagePair.mk pay₀ pay₁).select b') ad nonce).length ≤
          mainCtBound n pay₀.length + mainCtBound n pay₁.length) :
    ProbComp.eval ((mainAEAD n).cpaExperiment (sampleMainKey n) (mainValidPair n) (validNonce n)
        (adCPACodec.adapt (lhCPAToMainINDCPAAD lenBits mainValidPair validNonce mainCtBound
          adversary n [])) b) =
      sshLHIdealHdrGame (lenBits n) (mainAEAD n) (sampleMainKey n) (mainValidPair n)
        (validNonce n) (adversary n []) b := by
  rw [eval_cpaExperiment, sshLHIdealHdrGame]
  refine PMF.bind_congr_on_support _ _ _ fun kMain hkMain => ?_
  rw [lhCPAToMainINDCPAAD, adCPACodec.runWith_adapt, ProbOracleComp.runWith_bind,
    ProbOracleComp.runWith_run_interpret]
  have hctB := fun pay₀ pay₁ ad nonce hvp hvn => hctPair kMain hkMain pay₀ pay₁ ad nonce hvp hvn b
  let jo := mainCPAComposedOracle (lenBits n) (mainAEAD n) (mainValidPair n) (validNonce n)
    (mainCtBound n) kMain b
  have hinvRun := ProbOracleComp.runWith_invariant jo mainStateInv (mainCPAComposed_preserve hctB)
    (adversary n []) ((true, []), (true, [])) (fun _ => ⟨rfl, rfl⟩)
  have hsim := ProbOracleComp.runWith_map_state_of_invariant jo
    (sshLHIdealHdrOracle (lenBits n) (mainAEAD n) (mainValidPair n) (validNonce n) kMain b)
    Prod.fst mainStateInv (mainCPAComposed_preserve hctB) (mainCPAComposed_step hctB)
    (adversary n []) ((true, []), (true, [])) (fun _ => ⟨rfl, rfl⟩)
  rw [← hsim]
  simp only [PMF.map_comp, PMF.bind_map, PMF.map_bind, runWith_norm, PMF.pure_map,
    Function.comp_def]
  change (ProbOracleComp.runWith jo (adversary n []) ((true, []), (true, []))).bind _ =
    (ProbOracleComp.runWith jo (adversary n []) ((true, []), (true, []))).bind _
  refine PMF.bind_congr_on_support _ _ _ fun ⟨guess, ⟨ok, seen⟩, ⟨mOk, mSeen⟩⟩ hmem => ?_
  have hi := hinvRun guess ((ok, seen), (mOk, mSeen)) hmem
  cases ok with
  | false => simp
  | true =>
    obtain ⟨hmOk, _⟩ := hi rfl
    simp [hmOk]

/-! ### 4. Concrete 3-hop bound, asymptotic `INDCPAAD`, and per-packet `NonceCipher.AEAD` -/

/-- **Concrete 3-hop header-masked per-packet `INDCPAAD` bound for `sshLengthHidingCipher`**:
bounded by twice the header PRF advantage (`K_1`) plus the main payload `INDCPAAD` advantage
(`K_2`), permitting distinct `lenBits n`-bit header prefixes
`m₀.take (lenBits n) ≠ m₁.take (lenBits n)` (on pre-framed per-packet ciphertexts; see module
`## Model and scope`). -/
theorem advantage_indcpaAD_sshLengthHiding_le
    (lenBits : ℕ → ℕ) (hdrPRF : List Bool → List Bool → List Bool)
    (mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleMainKey : ℕ → ProbComp (List Bool))
    (mainValidPair : ℕ → List Bool → List Bool → Bool) (validNonce : ℕ → List Bool → Bool)
    (mainCtBound : ℕ → ℕ → ℕ) (adversary : OracleDistinguisher) (n : ℕ)
    (hHdrLen : ∀ k q, validNonce k.length q = true → (hdrPRF k q).length = lenBits k.length)
    (hctPair : ∀ k ∈ (ProbComp.eval (sampleMainKey n)).support,
      ∀ pay₀ pay₁ ad nonce, mainValidPair n pay₀ pay₁ = true → validNonce n nonce = true →
        ∀ b, ((mainAEAD n).encrypt k ((MessagePair.mk pay₀ pay₁).select b) ad nonce).length ≤
          mainCtBound n pay₀.length + mainCtBound n pay₁.length) :
    Game.advantage
        (ProbComp.eval ((sshLengthHidingCipher (lenBits n) hdrPRF (mainAEAD n)).cpaExperiment
          (sampleDualKey sampleMainKey n) (sshLHValidPair (lenBits n) (mainValidPair n))
          (validNonce n) (adCPACodec.adapt (adversary n [])) false))
        (ProbComp.eval ((sshLengthHidingCipher (lenBits n) hdrPRF (mainAEAD n)).cpaExperiment
          (sampleDualKey sampleMainKey n) (sshLHValidPair (lenBits n) (mainValidPair n))
          (validNonce n) (adCPACodec.adapt (adversary n [])) true)) ≤
      Game.advantage
        (ProbComp.eval (prfRealGameOn validNonce hdrPRF
          (lhCPAToHeaderPRF lenBits mainAEAD sampleMainKey mainValidPair validNonce adversary false)
          n))
        (ProbComp.eval (prfIdealGameOn validNonce lenBits
          (lhCPAToHeaderPRF lenBits mainAEAD sampleMainKey mainValidPair validNonce adversary false)
          n)) +
      Game.advantage
        (ProbComp.eval ((mainAEAD n).cpaExperiment (sampleMainKey n) (mainValidPair n)
          (validNonce n) (adCPACodec.adapt
            (lhCPAToMainINDCPAAD lenBits mainValidPair validNonce mainCtBound adversary n []))
          false))
        (ProbComp.eval ((mainAEAD n).cpaExperiment (sampleMainKey n) (mainValidPair n)
          (validNonce n) (adCPACodec.adapt
            (lhCPAToMainINDCPAAD lenBits mainValidPair validNonce mainCtBound adversary n []))
          true)) +
      Game.advantage
        (ProbComp.eval (prfRealGameOn validNonce hdrPRF
          (lhCPAToHeaderPRF lenBits mainAEAD sampleMainKey mainValidPair validNonce adversary true)
          n))
        (ProbComp.eval (prfIdealGameOn validNonce lenBits
          (lhCPAToHeaderPRF lenBits mainAEAD sampleMainKey mainValidPair validNonce adversary true)
          n)) := by
  rw [eval_prfRealGameOn_lhCPAToHeaderPRF hHdrLen adversary false n,
    eval_prfIdealGameOn_lhCPAToHeaderPRF adversary false n,
    eval_prfRealGameOn_lhCPAToHeaderPRF hHdrLen adversary true n,
    eval_prfIdealGameOn_lhCPAToHeaderPRF adversary true n,
    eval_cpaExperiment_lhCPAToMainINDCPAAD adversary false n hctPair,
    eval_cpaExperiment_lhCPAToMainINDCPAAD adversary true n hctPair]
  game_trans [
    sshLHIdealHdrGame (lenBits n) (mainAEAD n) (sampleMainKey n) (mainValidPair n)
      (validNonce n) (adversary n []) false,
    sshLHIdealHdrGame (lenBits n) (mainAEAD n) (sampleMainKey n) (mainValidPair n)
      (validNonce n) (adversary n []) true]
    using [le_rfl, le_rfl, (Game.advantage_comm _ _).le]

/-- **Asymptotic dual-key header-masked per-packet `INDCPAAD` of `sshLengthHidingCipher`**:
under `PseudorandomFunctionOn validNonce lenBits hdrPRF` (`K_1`) and `NonceCipher.INDCPAAD` of
`mainAEAD` (`K_2`), `sshLengthHidingCipher` achieves `NonceCipher.INDCPAAD` over `sshLHValidPair`
on pre-framed per-packet ciphertexts (hiding both distinct `lenBits n`-bit header prefixes and
payload contents; for length-preserving `mainAEAD` where `mainValidPair` enforces equal payload
lengths, `sshLHValidPair` collapses to equal-length messages of length `≥ lenBits n`, so unequal-
length hiding and concatenated-stream boundary hiding / `IND$-CPA` are outside scope, and no bridge
to `ChaCha20Poly1305.sshChaChaSeal` is proved). -/
theorem sshLengthHiding_indcpaAD {lenBits : ℕ → ℕ}
    {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleMainKey : ℕ → ProbComp (List Bool)}
    {mainValidPair : ℕ → List Bool → List Bool → Bool} {validNonce : ℕ → List Bool → Bool}
    {mainCtBound : ℕ → ℕ → ℕ}
    (hlenBits : ComputableInPolyTime lenBits encUnary encUnary)
    (hsampleKey : IsPPTOn encUnary encBits sampleMainKey)
    (hmainEnc : ComputableInPolyTime
      (fun ((n, k, m, ad, nonce) : ℕ × List Bool × List Bool × List Bool × List Bool) =>
        (mainAEAD n).encrypt k m ad nonce)
      encAEADEncryptInput encBits)
    (hmainValid : ComputableInPolyTime
      (fun ((n, m₀, m₁) : ℕ × List Bool × List Bool) => mainValidPair n m₀ m₁)
      encValidPairInput encBool)
    (hvalidNonce : ComputableInPolyTime (fun p : ℕ × List Bool => validNonce p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => mainCtBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hctPair : ∀ n, ∀ k ∈ (ProbComp.eval (sampleMainKey n)).support,
      ∀ pay₀ pay₁ ad nonce, mainValidPair n pay₀ pay₁ = true → validNonce n nonce = true →
        ∀ b, ((mainAEAD n).encrypt k ((MessagePair.mk pay₀ pay₁).select b) ad nonce).length ≤
          mainCtBound n pay₀.length + mainCtBound n pay₁.length)
    (hHdrPRF : PseudorandomFunctionOn validNonce lenBits hdrPRF)
    (hMainCPA : INDCPAAD mainAEAD sampleMainKey mainValidPair validNonce) :
    INDCPAAD
      (fun n => sshLengthHidingCipher (lenBits n) hdrPRF (mainAEAD n))
      (sampleDualKey sampleMainKey)
      (fun n => sshLHValidPair (lenBits n) (mainValidPair n))
      validNonce := by
  intro adversary hAdv
  have h1 := hHdrPRF.secure
    (lhCPAToHeaderPRF lenBits mainAEAD sampleMainKey mainValidPair validNonce adversary false)
    (isOraclePPT_lhCPAToHeaderPRF hlenBits hsampleKey hmainEnc hmainValid hvalidNonce hAdv false)
  have h2 := hMainCPA
    (lhCPAToMainINDCPAAD lenBits mainValidPair validNonce mainCtBound adversary)
    (isOraclePPT_lhCPAToMainINDCPAAD hlenBits hmainValid hvalidNonce hctBound hAdv)
  have h3 := hHdrPRF.secure
    (lhCPAToHeaderPRF lenBits mainAEAD sampleMainKey mainValidPair validNonce adversary true)
    (isOraclePPT_lhCPAToHeaderPRF hlenBits hsampleKey hmainEnc hmainValid hvalidNonce hAdv true)
  negligible using fun n =>
    advantage_indcpaAD_sshLengthHiding_le lenBits hdrPRF mainAEAD sampleMainKey mainValidPair
      validNonce mainCtBound adversary n hHdrPRF.length_eq (hctPair n)

/-- **Dual-key header-masked per-packet `NonceCipher.AEAD` security of `sshLengthHidingCipher`**:
combines `sshLengthHiding_indcpaAD` with single-forgery `sshLengthHiding_ciphertextIntegrity`
(distinct from multi-verification-query `sshLengthHiding_intCtxt`), on pre-framed abstract
`List Bool` ciphertexts without unequal-length/stream-boundary hiding (`IND$-CPA`), pre-MAC
length-decryption or fragmentation oracles, or a byte-level bridge to
`ChaCha20Poly1305.sshChaChaSeal`. -/
theorem sshLengthHiding_aead {lenBits : ℕ → ℕ}
    {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleMainKey : ℕ → ProbComp (List Bool)}
    {mainValidPair : ℕ → List Bool → List Bool → Bool}
    {mainValidMsg validNonce : ℕ → List Bool → Bool} {mainCtBound : ℕ → ℕ → ℕ}
    (hlenBits : ComputableInPolyTime lenBits encUnary encUnary)
    (hsampleKey : IsPPTOn encUnary encBits sampleMainKey)
    (hmainEnc : ComputableInPolyTime
      (fun ((n, k, m, ad, nonce) : ℕ × List Bool × List Bool × List Bool × List Bool) =>
        (mainAEAD n).encrypt k m ad nonce)
      encAEADEncryptInput encBits)
    (hmainValid : ComputableInPolyTime
      (fun ((n, m₀, m₁) : ℕ × List Bool × List Bool) => mainValidPair n m₀ m₁)
      encValidPairInput encBool)
    (hvalidNonce : ComputableInPolyTime (fun p : ℕ × List Bool => validNonce p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => mainCtBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hValidSub : ∀ n pay₀ pay₁, mainValidPair n pay₀ pay₁ = true →
      mainValidMsg n pay₀ = true ∧ mainValidMsg n pay₁ = true)
    (hct : ∀ n, (mainAEAD n).CiphertextLengthLE (sampleMainKey n) (mainValidMsg n) (validNonce n)
      (mainCtBound n))
    (hHdrPRF : PseudorandomFunctionOn validNonce lenBits hdrPRF)
    (hMainAEAD : AEAD mainAEAD sampleMainKey mainValidPair mainValidMsg validNonce) :
    AEAD
      (fun n => sshLengthHidingCipher (lenBits n) hdrPRF (mainAEAD n))
      (sampleDualKey sampleMainKey)
      (fun n => sshLHValidPair (lenBits n) (mainValidPair n))
      (fun n => sshLHValidMsg (lenBits n) (mainValidMsg n))
      validNonce := by
  have hctPair : ∀ n, ∀ k ∈ (ProbComp.eval (sampleMainKey n)).support,
      ∀ pay₀ pay₁ ad nonce, mainValidPair n pay₀ pay₁ = true → validNonce n nonce = true →
        ∀ b, ((mainAEAD n).encrypt k ((MessagePair.mk pay₀ pay₁).select b) ad nonce).length ≤
          mainCtBound n pay₀.length + mainCtBound n pay₁.length := by
    intro n k hk pay₀ pay₁ ad nonce hvp hvn b
    obtain ⟨hm₀, hm₁⟩ := hValidSub n pay₀ pay₁ hvp
    cases b with
    | false => exact (hct n k hk pay₀ ad nonce hm₀ hvn).trans (Nat.le_add_right _ _)
    | true => exact (hct n k hk pay₁ ad nonce hm₁ hvn).trans (Nat.le_add_left _ _)
  exact ⟨
    sshLengthHiding_indcpaAD hlenBits hsampleKey hmainEnc hmainValid hvalidNonce hctBound hctPair
      hHdrPRF hMainAEAD.1,
    sshLengthHiding_ciphertextIntegrity hlenBits hHdrPRF.polyTime hctBound hct hMainAEAD.2⟩

end Cslib.Crypto.Protocols.SSH
