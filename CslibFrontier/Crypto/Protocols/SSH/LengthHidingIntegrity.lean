/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.CPA
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
public import CslibFrontier.Languages.Probabilistic.BitString
public import CslibFrontier.Probability.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Probabilistic.Oracle.StatelessSubstitution
import CslibFrontier.Crypto.Game.Eval
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Support
import CslibFrontier.Tactic.RealizePPT

/-!
# OpenSSH Dual-Key Header-Masked Per-Packet AEAD: Construction, Integrity, and Counterexample

This module defines the abstract word-level dual-key header-masked per-packet `NonceCipher`
construction (`sshLengthHidingCipher`) inspired by OpenSSH `chacha20-poly1305@openssh.com`
(`PROTOCOL.chacha20poly1305`, rev. 1.5, tag `V_9_9_P1`, Sections `Detailed Construction` and
`Packet Handling`), proves its correctness, tidiness, and 1-to-1 single-forgery
(`CiphertextIntegrity`) and multi-verification-query (`INTCTXT`) integrity reductions with **zero**
cryptographic assumption on the header key `K_1`, and proves a minimal defensive counterexample
showing that omitting the encrypted length field from associated data breaks `CiphertextIntegrity`
with probability `1`.

The companion confidentiality (`INDCPAAD`) and per-packet `NonceCipher.AEAD` reductions live in
`CslibFrontier.Crypto.Protocols.SSH.LengthHidingSecurity`.

## Model and scope

* **Equal-length per-packet framing (not unequal-length or stream boundary hiding)**: for any
  length-preserving `mainAEAD` (where `mainValidPair` enforces equal payload lengths),
  `sshLHValidPair` collapses to equal-length messages
  (`lenBits ≤ m₀.length ∧ m₀.length = m₁.length`).
  Thus this construction models dual-key header-masked per-packet `NonceCipher.AEAD` rather than
  unequal-length message hiding or concatenated-stream boundary hiding (`IND$-CPA`).
* **Pre-framed ciphertexts (no fragmentation or pre-MAC length-decryption oracle)**:
  `sshLengthHidingCipher.decrypt` takes pre-framed `encLen ++ mainCt` ciphertexts and exposes no
  TCP-stream ciphertext-fragmentation or pre-MAC length-decryption oracle.
* **Single-forgery `AEAD` vs multi-verification `INTCTXT`**: `NonceCipher.AEAD` (proved in
  `LengthHidingSecurity`) pairs `INDCPAAD` with single-forgery `CiphertextIntegrity`, which is
  distinct from the multi-verification-query `INTCTXT` reduction (`sshLengthHiding_intCtxt`) proved
  here.
* **Abstract word-level model (no byte-level bridge)**: `sshLengthHidingCipher` operates on
  `List Bool` passing `delimit ad ++ encLen` as associated data to an abstract `mainAEAD`; no
  formal bridge to byte-level `ChaCha20Poly1305.sshChaChaSeal` (which computes Poly1305 directly
  over `encLength.toList ++ encPayload`) is proved.

## Main definitions

* `Cslib.Crypto.Protocols.SSH.padOrTruncBits`, `xorMask`: fixed-width header XOR masking.
* `Cslib.Crypto.Protocols.SSH.sampleDualKey`, `sshLengthHidingCipher`, `sshLHValidMsg`,
  `sshLHValidPair`: dual-key header-masked per-packet `NonceCipher` construction and admissibility
  predicates.
* `Cslib.Crypto.Protocols.SSH.liftLHForgery`, `lhCIHandler`, `lhCIToMainCI`,
  `lhIntCtxtHandler`, `lhIntCtxtToMainIntCtxt`: explicit stateless integrity reductions.
* `Cslib.Crypto.Protocols.SSH.sshUnauthLengthCipher`, `flipFirstBit`,
  `unauthLengthFlipForger`: flawed variant omitting `encLen` from AD and its 1-query forger.

## Main results

* `Cslib.Crypto.Protocols.SSH.uniformList_map_xorMask`: uniformity of fixed-width header XOR.
* `Cslib.Crypto.Protocols.SSH.sshLengthHidingCipher_decrypt_encrypt`,
  `sshLengthHidingCipher_tidy`: correctness and tidiness.
* `Cslib.Crypto.Protocols.SSH.isOraclePPT_lhCIToMainCI`,
  `succProbability_ciGame_sshLengthHiding_le`, `sshLengthHiding_ciphertextIntegrity`:
  certified 1-to-1 `CiphertextIntegrity` reduction.
* `Cslib.Crypto.Protocols.SSH.isOraclePPT_lhIntCtxtToMainIntCtxt`,
  `succProbability_verifyIntCtxtGame_sshLengthHiding_le`, `sshLengthHiding_intCtxt`:
  certified 1-to-1 `INTCTXT` reduction.
* `Cslib.Crypto.Protocols.SSH.isOraclePPT_unauthLengthFlipForger`,
  `succProbability_ciGame_unauthLength_eq_one`, `not_ciphertextIntegrity_unauthenticatedLength`:
  defensive unauthenticated-length counterexample.

## References

* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 9.5, Attack Game 9.3 and Definition 9.8 (printed p. 379).
* OpenSSH `PROTOCOL.chacha20poly1305`, rev. 1.5 (`2020/02/21`, `openssh-portable` tag `V_9_9_P1`),
  Sections `Detailed Construction` and `Packet Handling` (lines 31-82).
-/

public section

namespace Cslib.Crypto.Protocols.SSH

open Cslib Cslib.Crypto Probability Turing.MultiTapeTM
open Cslib.Crypto.NonceCipher (EncQuery DecQuery Forgery IntCtxtState VerifyIntCtxtState
  encEncQuery encForgery decodeEncQuery decodeDecQuery decodeEncQuery_eq_some_iff
  decodeDecQuery_eq_some_iff decodeEncQuery_encEncQuery decodeDecQuery_encForgery
  decodeEncQuery_eq_ite decodeDecQuery_eq_ite encQueryCodec intCtxtTwoChannelCodec
  intCtxtOracle intCtxtWins intCtxtWins_none intCtxtWins_some eval_intCtxtExperiment ciGame
  verifyIntCtxtOracle eval_verifyIntCtxtExperiment verifyIntCtxtGame CiphertextLengthLE
  take_encSilentOption_some_of_le CiphertextIntegrity INTCTXT)
open scoped NNReal Cslib.Crypto.NonceCipher

/-! ### 1. Fixed-width header XOR masking and dual-key `sshLengthHidingCipher` -/

/-- Pad with `false` or truncate `bs` to exact bit length `len`. -/
@[expose] def padOrTruncBits (len : ℕ) (bs : List Bool) : List Bool :=
  bs.take len ++ List.replicate (len - bs.length) false

/-- Exact length of `padOrTruncBits len bs`. -/
@[simp, scoped grind =]
theorem length_padOrTruncBits (len : ℕ) (bs : List Bool) :
    (padOrTruncBits len bs).length = len := by
  simp only [padOrTruncBits, List.length_append, List.length_take, List.length_replicate]
  omega

/-- When `bs.length = len`, `padOrTruncBits len bs = bs`. -/
@[simp, scoped grind =]
theorem padOrTruncBits_of_length_eq {len : ℕ} {bs : List Bool} (h : bs.length = len) :
    padOrTruncBits len bs = bs := by
  rw [padOrTruncBits, List.take_of_length_le h.le, h, Nat.sub_self, List.replicate_zero,
    List.append_nil]

/-- Mask a `len`-bit header by XORing with `padOrTruncBits len mask`. -/
@[expose] def xorMask (len : ℕ) (header mask : List Bool) : List Bool :=
  List.zipWith Bool.xor header (padOrTruncBits len mask)

/-- Length of `xorMask len header mask` when `header.length = len`. -/
@[simp, scoped grind =]
theorem length_xorMask {len : ℕ} {header mask : List Bool} (h : header.length = len) :
    (xorMask len header mask).length = len := by
  simp only [xorMask, List.length_zipWith, length_padOrTruncBits, h, min_self]

/-- Masking twice with the same `mask` recovers any `len`-bit `header`. -/
@[simp, scoped grind =]
theorem xorMask_self {len : ℕ} {header mask : List Bool} (h : header.length = len) :
    xorMask len (xorMask len header mask) mask = header := by
  simp only [xorMask]
  exact BitString.zipWith_xor_self_right header (padOrTruncBits len mask)
    (by rw [h, length_padOrTruncBits])

/-- `xorMask len header` maps the uniform distribution on `len`-bit strings to itself whenever
`header.length = len`. -/
theorem uniformList_map_xorMask {len : ℕ} {header : List Bool} (h : header.length = len) :
    (BitString.uniformList len).map (xorMask len header) = BitString.uniformList len := by
  let f : List Bool → List Bool := fun mask =>
    if mask.length = len then List.zipWith Bool.xor header mask else mask
  have hinv : Function.Involutive f := by
    intro mask
    dsimp only [f]
    by_cases hm : mask.length = len
    · have hzip : (List.zipWith Bool.xor header mask).length = len := by simp [h, hm]
      simp [hm, hzip, BitString.zipWith_xor_self_left header mask (h.trans hm.symm)]
    · simp [hm]
  have hf : (BitString.uniformList len).map f = BitString.uniformList len :=
    BitString.uniformList_map_of_bijective f hinv.bijective
      (fun mask => by dsimp only [f]; split_ifs with hm <;> simp [h, hm]) len
  refine Eq.trans ?_ hf
  simp only [PMF.map]
  refine PMF.bind_congr_on_support _ _ _ fun mask hmask => ?_
  have hlen := BitString.length_of_mem_support_uniformList hmask
  simp [f, hlen, xorMask]

/-- Independent dual-key sampler `(kHdr, kMain)` encoded via `encProd encBits encBits`:
`kHdr` is a uniform `n`-bit header key (`K_1`) and `kMain` is drawn from `sampleMainKey n`
(`K_2`). -/
@[expose] noncomputable def sampleDualKey (sampleMainKey : ℕ → ProbComp (List Bool)) (n : ℕ) :
    ProbComp (List Bool) := do
  let kHdr ← BitString.sampleList n
  let kMain ← sampleMainKey n
  return encProd encBits encBits (kHdr, kMain)

/-- Abstract OpenSSH-inspired dual-key header-masked per-packet `NonceCipher` at header width
`lenBits`:
* `kHdr := undelimit key` (`K_1`) masks the `lenBits`-bit prefix `msg.take lenBits` via
  `xorMask lenBits _ (hdrPRF kHdr nonce)`;
* `kMain := dropDelimited key` (`K_2`) encrypts `msg.drop lenBits` under `mainAEAD`, authenticating
  `delimit ad ++ encLen` as associated data.
Ciphertexts are pre-framed (`encLen ++ mainCt`) with no pre-MAC length-decryption or stream
fragmentation oracle, and no formal bridge to byte-level `ChaCha20Poly1305.sshChaChaSeal` is
assumed or proved here. -/
@[expose] def sshLengthHidingCipher (lenBits : ℕ) (hdrPRF : List Bool → List Bool → List Bool)
    (mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt key msg ad nonce :=
    let kHdr := undelimit key
    let kMain := dropDelimited key
    let encLen := xorMask lenBits (msg.take lenBits) (hdrPRF kHdr nonce)
    let mainCt := mainAEAD.encrypt kMain (msg.drop lenBits) (delimit ad ++ encLen) nonce
    encLen ++ mainCt
  decrypt key ct ad nonce :=
    if ct.length < lenBits then none
    else
      let kHdr := undelimit key
      let kMain := dropDelimited key
      let encLen := ct.take lenBits
      let mainCt := ct.drop lenBits
      (mainAEAD.decrypt kMain mainCt (delimit ad ++ encLen) nonce).map fun payload =>
        xorMask lenBits encLen (hdrPRF kHdr nonce) ++ payload

/-- Admissible message predicate for `sshLengthHidingCipher`: message has at least `lenBits` bits
and its payload suffix satisfies `mainValidMsg`. -/
@[expose] def sshLHValidMsg (lenBits : ℕ) (mainValidMsg : List Bool → Bool)
    (msg : List Bool) : Bool :=
  decide (lenBits ≤ msg.length) && mainValidMsg (msg.drop lenBits)

/-- Admissible challenge-pair predicate for header-masked per-packet `INDCPAAD`: both messages have
at least `lenBits` bits and their payload suffixes satisfy `mainValidPair`. Their `lenBits`-bit
header prefixes `m₀.take lenBits` and `m₁.take lenBits` need not be equal; however, for any
length-preserving `mainAEAD` where `mainValidPair` enforces equal payload lengths, this predicate
collapses to equal-length messages (`lenBits ≤ m₀.length ∧ m₀.length = m₁.length`), so distinct
headers are synthetic/unlinked to actual payload length rather than unequal-length hiding or stream
boundary hiding. -/
@[expose] def sshLHValidPair (lenBits : ℕ) (mainValidPair : List Bool → List Bool → Bool)
    (m₀ m₁ : List Bool) : Bool :=
  decide (lenBits ≤ m₀.length) && decide (lenBits ≤ m₁.length) &&
    mainValidPair (m₀.drop lenBits) (m₁.drop lenBits)

/-- Correctness of `sshLengthHidingCipher` on every message of at least `lenBits` bits whenever
`mainAEAD` is `NonceCipher.Correct`. -/
@[simp, scoped grind =]
theorem sshLengthHidingCipher_decrypt_encrypt {lenBits : ℕ}
    {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hCorr : mainAEAD.Correct) (key msg ad nonce : List Bool) (hmsg : lenBits ≤ msg.length) :
    (sshLengthHidingCipher lenBits hdrPRF mainAEAD).decrypt key
      ((sshLengthHidingCipher lenBits hdrPRF mainAEAD).encrypt key msg ad nonce) ad nonce =
      some msg := by
  have htakeLen : (msg.take lenBits).length = lenBits := by
    simp only [List.length_take]
    omega
  have hencLen : (xorMask lenBits (msg.take lenBits) (hdrPRF (undelimit key) nonce)).length =
      lenBits := length_xorMask htakeLen
  have hge : ¬ ((xorMask lenBits (msg.take lenBits) (hdrPRF (undelimit key) nonce) ++
      mainAEAD.encrypt (dropDelimited key) (msg.drop lenBits)
        (delimit ad ++ xorMask lenBits (msg.take lenBits) (hdrPRF (undelimit key) nonce))
        nonce).length < lenBits) := by
    simp only [List.length_append, hencLen]
    omega
  simp only [sshLengthHidingCipher, hge, ↓reduceIte, List.take_left' hencLen,
    List.drop_left' hencLen, xorMask_self htakeLen]
  rw [hCorr]
  simp only [Option.map_some, List.take_append_drop]

/-- Tidiness of `sshLengthHidingCipher` from tidiness of `mainAEAD`. -/
theorem sshLengthHidingCipher_tidy {lenBits : ℕ}
    {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    (hTidy : mainAEAD.Tidy) :
    (sshLengthHidingCipher lenBits hdrPRF mainAEAD).Tidy := by
  intro key ct ad nonce msg hdec
  simp only [sshLengthHidingCipher] at hdec ⊢
  by_cases hlt : ct.length < lenBits
  · simp [hlt] at hdec
  · simp only [hlt, ↓reduceIte, Option.map_eq_some_iff] at hdec
    obtain ⟨payload, hmainDec, rfl⟩ := hdec
    have hctGe : lenBits ≤ ct.length := Nat.le_of_not_lt hlt
    have htakeLen : (ct.take lenBits).length = lenBits := by
      simp only [List.length_take]
      omega
    have hmaskLen : (xorMask lenBits (ct.take lenBits) (hdrPRF (undelimit key) nonce)).length =
        lenBits := length_xorMask htakeLen
    have hmainEnc := hTidy (dropDelimited key) (ct.drop lenBits) (delimit ad ++ ct.take lenBits)
      nonce payload hmainDec
    rw [List.take_left' hmaskLen, List.drop_left' hmaskLen, xorMask_self htakeLen, hmainEnc,
      List.take_append_drop]

/-! ### 2. Forgery encoding helpers and `CiphertextIntegrity` reduction -/

private theorem encEncQuery_word_eq (msg ad nonce : List Bool) :
    encEncQuery encBits encBits encBits ⟨msg, ad, nonce⟩ =
      delimit msg ++ delimit ad ++ nonce := by
  simp only [encEncQuery, List.append_assoc]
  rfl

private theorem encForgery_word_eq (ct ad nonce : List Bool) :
    encForgery encBits encBits encBits ⟨ct, ad, nonce⟩ =
      delimit ct ++ delimit ad ++ nonce := by
  simp only [encForgery, List.append_assoc]
  rfl

/-- Lift an `sshLengthHidingCipher` ciphertext/AD/nonce triple `(ct, ad, nonce)` with
`lenBits ≤ ct.length` into the corresponding `mainAEAD` forgery `(ct.drop, delimit ad ++ ct.take,
nonce)`. -/
@[expose] def liftLHForgery (lenBits : ℕ) (f : Forgery (List Bool) (List Bool) (List Bool)) :
    Option (Forgery (List Bool) (List Bool) (List Bool)) :=
  if lenBits ≤ f.ct.length then
    some ⟨f.ct.drop lenBits, delimit f.ad ++ f.ct.take lenBits, f.nonce⟩
  else
    none

private theorem liftLHForgery_inj {lenBits : ℕ}
    {f₁ f₂ g : Forgery (List Bool) (List Bool) (List Bool)}
    (h₁ : liftLHForgery lenBits f₁ = some g) (h₂ : liftLHForgery lenBits f₂ = some g) :
    f₁ = f₂ := by
  simp only [liftLHForgery, Option.ite_none_right_eq_some, Option.some.injEq] at h₁ h₂
  obtain ⟨_, rfl⟩ := h₁
  obtain ⟨_, heq⟩ := h₂
  rcases f₁ with ⟨ct₁, ad₁, n₁⟩
  rcases f₂ with ⟨ct₂, ad₂, n₂⟩
  simp only [Forgery.mk.injEq] at heq
  obtain ⟨hdrop, hadLen, rfl⟩ := heq
  have had : ad₁ = ad₂ := by
    have := congrArg undelimit hadLen.symm
    simpa only [undelimit_delimit_append] using this
  have htake : ct₁.take lenBits = ct₂.take lenBits := by
    have := congrArg dropDelimited hadLen.symm
    simpa only [dropDelimited_delimit_append] using this
  have hct : ct₁ = ct₂ := by
    rw [← List.take_append_drop lenBits ct₁, ← List.take_append_drop lenBits ct₂, htake, hdrop.symm]
  subst had hct
  rfl

/-- Stateless encryption-channel handler for the `CiphertextIntegrity` reduction from
`sshLengthHidingCipher` to `mainAEAD` given a privately sampled header key `kHdr`. -/
@[expose] noncomputable def lhCIHandler (lenBits : ℕ) (hdrPRF : List Bool → List Bool → List Bool)
    (mainCtBound : ℕ → ℕ) (kHdr : List Bool) (request : Unit × List Bool) :
    FunctionOracleComp Unit (List Bool) :=
  match decodeEncQuery request.2 with
  | none => pure []
  | some q =>
    if lenBits ≤ q.msg.length then
      let encLen := xorMask lenBits (q.msg.take lenBits) (hdrPRF kHdr q.nonce)
      let payload := q.msg.drop lenBits
      let innerQ : EncQuery (List Bool) (List Bool) (List Bool) :=
        ⟨payload, delimit q.ad ++ encLen, q.nonce⟩
      (fun reply =>
        match (Decoder.option Decoder.bits).decode reply with
        | some mainCt => encSilentOption encBits (some (encLen ++ mainCt))
        | none => []) <$>
        (List.take (mainCtBound payload.length + 1) <$>
          ProbOracleComp.query ((), encEncQuery encBits encBits encBits innerQ))
    else
      pure []

/-- Explicit stateless uniform strict oracle-PPT reduction from `CiphertextIntegrity` of
`sshLengthHidingCipher` to `CiphertextIntegrity` of `mainAEAD` (requiring **zero** cryptographic
assumption on `hdrPRF` / `K_1`). -/
@[expose] noncomputable def lhCIToMainCI (lenBits : ℕ → ℕ)
    (hdrPRF : List Bool → List Bool → List Bool) (mainCtBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool)))) :
    ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))) :=
  fun n _ => do
    let kHdr ← ProbOracleComp.sample (BitString.sampleList n)
    let out ← ProbOracleComp.simulate (lhCIHandler (lenBits n) hdrPRF (mainCtBound n) kHdr)
      (adversary n [])
    return out.bind (liftLHForgery (lenBits n))

private theorem lhCIHandler_eq_ite (lenBits : ℕ) (hdrPRF : List Bool → List Bool → List Bool)
    (mainCtBound : ℕ → ℕ) (kHdr : List Bool) (request : Unit × List Bool) :
    lhCIHandler lenBits hdrPRF mainCtBound kHdr request =
      let msg := undelimit request.2
      let rest := dropDelimited request.2
      let ad := undelimit rest
      let nonce := dropDelimited rest
      if delimit msg ++ delimit ad ++ nonce == request.2 then
        if lenBits ≤ msg.length then
          let encLen := xorMask lenBits (msg.take lenBits) (hdrPRF kHdr nonce)
          let payload := msg.drop lenBits
          let qWord := delimit payload ++ delimit (delimit ad ++ encLen) ++ nonce
          (fun reply =>
            match (Decoder.option Decoder.bits).decode reply with
            | some mainCt => encSilentOption encBits (some (encLen ++ mainCt))
            | none => []) <$>
            (List.take (mainCtBound payload.length + 1) <$>
              ProbOracleComp.query ((), qWord))
        else
          pure []
      else
        pure [] := by
  unfold lhCIHandler
  rw [decodeEncQuery_eq_ite]
  dsimp only
  by_cases hc : (delimit (undelimit request.2) ++ delimit (undelimit (dropDelimited request.2)) ++
      dropDelimited (dropDelimited request.2) == request.2) = true
  · simp only [hc, ↓reduceIte, encEncQuery_word_eq]
  · simp only [Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]

/-- **Uniform strict oracle-PPT certificate** for `lhCIToMainCI`. -/
theorem isOraclePPT_lhCIToMainCI {lenBits : ℕ → ℕ}
    {hdrPRF : List Bool → List Bool → List Bool} {mainCtBound : ℕ → ℕ → ℕ}
    (hlenBits : ComputableInPolyTime lenBits encUnary encUnary)
    (hhdrPRF : ComputableInPolyTime (fun p : List Bool × List Bool => hdrPRF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => mainCtBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool)))}
    (hAdv : IsOraclePPT (encSilentOption (encForgery encBits encBits encBits)) adversary) :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))
      (lhCIToMainCI lenBits hdrPRF mainCtBound adversary) := by
  have _ : ComputableInPolyTime (Decoder.option Decoder.bits).decode encBits
      (encSilentOption encBits) := (Decoder.option Decoder.bits).computableInPolyTime
  have hhandler : IsOraclePPTOn
      (encStatelessHandlerCall (encProd (encProd encUnary encBits) encBits) (encFinEnum Unit))
      encBits
      (fun (((n, _), kHdr), req) =>
        lhCIHandler (lenBits n) hdrPRF (mainCtBound n) kHdr req) := by
    simp_rw [lhCIHandler_eq_ite]
    realize_ppt [encStatelessHandlerCall, xorMask, padOrTruncBits]
  have _ := hAdv.isOraclePPTOn_simulate
    (input := encProd (encProd encUnary encBits) encBits)
    (operationEncoding := encFinEnum Unit)
    (handler := fun ((n, _), kHdr) => lhCIHandler (lenBits n) hdrPRF (mainCtBound n) kHdr)
    (prepare := fun ((n, _), _) => (n, ([] : List Bool)))
    (by realize_ppt) hhandler
  realize_ppt [lhCIToMainCI, liftLHForgery]

private def LHCICoupled (lenBits : ℕ)
    (st ciSt : IntCtxtState (List Bool) (List Bool) (List Bool)) : Prop :=
  st.ok = true →
    ciSt.ok = true ∧
    st.seen = ciSt.seen ∧
    (∀ f ∈ st.log, lenBits ≤ f.ct.length) ∧
    (∀ f ∈ st.log, ∀ g, liftLHForgery lenBits f = some g → g ∈ ciSt.log) ∧
    (∀ g ∈ ciSt.log, ∃ f ∈ st.log, liftLHForgery lenBits f = some g)

private theorem runWith_win_le_of_coupled_or_dead {Q S₁ S₂ α : Type} {spec : Q → Type}
    (o₁ : (q : Q) → StateT S₁ PMF (spec q)) (o₂ : (q : Q) → StateT S₂ PMF (spec q))
    (dead : S₁ → Prop) (C : S₁ → S₂ → Prop)
    (win₁ : α → S₁ → Bool) (win₂ : α → S₂ → Bool)
    (hdead_step : ∀ q s₁, dead s₁ → ∀ a s₁', (a, s₁') ∈ (o₁ q s₁).support → dead s₁')
    (hdead_win : ∀ a s₁, dead s₁ → win₁ a s₁ = false)
    (hwin : ∀ a s₁ s₂, C s₁ s₂ → win₁ a s₁ = true → win₂ a s₂ = true)
    (hstep : ∀ q s₁ s₂, ¬ dead s₁ → C s₁ s₂ →
      (∃ a s₁', o₁ q s₁ = PMF.pure (a, s₁') ∧ dead s₁') ∨
      (∃ a s₁' s₂', o₁ q s₁ = PMF.pure (a, s₁') ∧ o₂ q s₂ = PMF.pure (a, s₂') ∧ C s₁' s₂'))
    (prog : ProbOracleComp spec α) (s₁ : S₁) (s₂ : S₂) (hc : C s₁ s₂) :
    ((ProbOracleComp.runWith o₁ prog s₁).map fun x => win₁ x.1 x.2) true ≤
      ((ProbOracleComp.runWith o₂ prog s₂).map fun x => win₂ x.1 x.2) true := by
  classical
  have hzero (p : ProbOracleComp spec α) (s : S₁) (hd : dead s) :
      ((ProbOracleComp.runWith o₁ p s).map fun x => win₁ x.1 x.2) true = 0 := by
    have hp : (ProbOracleComp.runWith o₁ p s).map (fun x => win₁ x.1 x.2) = PMF.pure false :=
      Probability.PMF.map_eq_pure_iff.mpr fun (a, t) hmem =>
        hdead_win a t (ProbOracleComp.runWith_invariant o₁ dead hdead_step p s hd a t hmem)
    simp [hp]
  induction prog using ProbOracleComp.induction generalizing s₁ s₂ with
  | pure a =>
    simp only [ProbOracleComp.runWith_pure, PMF.pure_map]
    by_cases hw : win₁ a s₁ = true
    · rw [hw, hwin a s₁ s₂ hc hw]
    · simp [Bool.eq_false_iff.mpr hw]
  | sample_bind m next ih =>
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact Probability.PMF.bind_apply_mono_on_support _ true fun i _ => ih i s₁ s₂ hc
  | query_bind q next ih =>
    by_cases hd : dead s₁
    · rw [hzero _ s₁ hd]
      exact bot_le
    · rcases hstep q s₁ s₂ hd hc with ⟨a, s₁', hL, hd'⟩ | ⟨a, s₁', s₂', hL, hR, hc'⟩
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hL, PMF.pure_bind]
        rw [hzero _ s₁' hd']
        exact bot_le
      · simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, hL, hR, PMF.pure_bind]
        exact ih a s₁' s₂' hc'

private theorem lhEnc_reply_eq {lenBits : ℕ} {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleMainKey : ProbComp (List Bool)} {mainValidMsg validNonce : List Bool → Bool}
    {mainCtBound : ℕ → ℕ}
    (hct : mainAEAD.CiphertextLengthLE sampleMainKey mainValidMsg validNonce mainCtBound)
    {kHdr kMain : List Bool} (hkMain : kMain ∈ (ProbComp.eval sampleMainKey).support)
    (q : EncQuery (List Bool) (List Bool) (List Bool))
    (hlen : lenBits ≤ q.msg.length) (hvm : mainValidMsg (q.msg.drop lenBits) = true)
    (hvn : validNonce q.nonce = true) :
    let encLen := xorMask lenBits (q.msg.take lenBits) (hdrPRF kHdr q.nonce)
    let mainCt := mainAEAD.encrypt kMain (q.msg.drop lenBits) (delimit q.ad ++ encLen) q.nonce
    encLen.length = lenBits ∧
    (match (Decoder.option Decoder.bits).decode
        (List.take (mainCtBound (q.msg.drop lenBits).length + 1)
          (encOption encBits (some mainCt))) with
      | some ct => encSilentOption encBits (some (encLen ++ ct))
      | none => []) = encSilentOption encBits (some (encLen ++ mainCt)) := by
  intro encLen mainCt
  have hencLen : encLen.length = lenBits :=
    length_xorMask (by simp only [List.length_take]; omega)
  have htake : List.take (mainCtBound (q.msg.drop lenBits).length + 1)
      (encOption encBits (some mainCt)) = encSilentOption encBits (some mainCt) :=
    take_encSilentOption_some_of_le (hct kMain hkMain (q.msg.drop lenBits) (delimit q.ad ++ encLen)
      q.nonce hvm hvn)
  rw [htake, (Decoder.option Decoder.bits).decode_enc]
  exact ⟨hencLen, rfl⟩

private theorem lhLog_mem_iff {lenBits : ℕ}
    {log ciLog : List (Forgery (List Bool) (List Bool) (List Bool))}
    (hlogTo : ∀ f ∈ log, ∀ g, liftLHForgery lenBits f = some g → g ∈ ciLog)
    (hlogFrom : ∀ g ∈ ciLog, ∃ f ∈ log, liftLHForgery lenBits f = some g)
    {q : Forgery (List Bool) (List Bool) (List Bool)} (hge : lenBits ≤ q.ct.length) :
    q ∈ log ↔ Forgery.mk (q.ct.drop lenBits) (delimit q.ad ++ q.ct.take lenBits) q.nonce ∈ ciLog :=
  ⟨fun hm => hlogTo q hm _ (by simp [liftLHForgery, hge]), fun hm => by
    obtain ⟨f', hf', hlf'⟩ := hlogFrom _ hm
    exact liftLHForgery_inj (f₁ := q) (by simp [liftLHForgery, hge]) hlf' ▸ hf'⟩

private theorem liftLHForgery_log_cons {lenBits : ℕ}
    {log ciLog : List (Forgery (List Bool) (List Bool) (List Bool))}
    {encLen mainCt ad nonce : List Bool} (hencLen : encLen.length = lenBits)
    (hlenLog : ∀ f ∈ log, lenBits ≤ f.ct.length)
    (hlogTo : ∀ f ∈ log, ∀ g, liftLHForgery lenBits f = some g → g ∈ ciLog)
    (hlogFrom : ∀ g ∈ ciLog, ∃ f ∈ log, liftLHForgery lenBits f = some g) :
    let log' := Forgery.mk (encLen ++ mainCt) ad nonce :: log
    let ciLog' := Forgery.mk mainCt (delimit ad ++ encLen) nonce :: ciLog
    (∀ f ∈ log', lenBits ≤ f.ct.length) ∧
    (∀ f ∈ log', ∀ g, liftLHForgery lenBits f = some g → g ∈ ciLog') ∧
    (∀ g ∈ ciLog', ∃ f ∈ log', liftLHForgery lenBits f = some g) := by
  have hge' : lenBits ≤ (encLen ++ mainCt).length := by
    simp only [List.length_append, hencLen]
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf'
    · exact hge'
    · exact hlenLog f hf'
  · intro f hf g hg
    rcases List.mem_cons.mp hf with rfl | hf'
    · simp only [liftLHForgery, hge', ↓reduceIte, List.drop_left' hencLen,
        List.take_left' hencLen, Option.some.injEq] at hg
      subst hg
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hlogTo f hf' g hg)
  · intro g hg
    rcases List.mem_cons.mp hg with rfl | hg'
    · refine ⟨⟨encLen ++ mainCt, ad, nonce⟩, List.mem_cons_self, ?_⟩
      simp only [liftLHForgery, hge', ↓reduceIte, List.drop_left' hencLen,
        List.take_left' hencLen]
    · obtain ⟨f, hf, hfg⟩ := hlogFrom g hg'
      exact ⟨f, List.mem_cons_of_mem _ hf, hfg⟩

private noncomputable def lhCIWordOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : List Bool → Bool) (k : List Bool) :
    Unit × List Bool → StateT (IntCtxtState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
  encQueryCodec.functionOracle (m := StateT (IntCtxtState (List Bool) (List Bool) (List Bool)) PMF)
    fun q s => ProbComp.eval (E.intCtxtOracle validMsg validNonce k q s)

private theorem lhCI_step_coupled {lenBits : ℕ}
    {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleMainKey : ProbComp (List Bool)} {mainValidMsg validNonce : List Bool → Bool}
    {mainCtBound : ℕ → ℕ}
    (hct : mainAEAD.CiphertextLengthLE sampleMainKey mainValidMsg validNonce mainCtBound)
    {kHdr kMain : List Bool} (hkMain : kMain ∈ (ProbComp.eval sampleMainKey).support)
    (req : Unit × List Bool)
    (st ciSt : IntCtxtState (List Bool) (List Bool) (List Bool))
    (hok : st.ok = true) (hcoup : LHCICoupled lenBits st ciSt) :
    (∃ ans st',
      lhCIWordOracle (sshLengthHidingCipher lenBits hdrPRF mainAEAD)
        (sshLHValidMsg lenBits mainValidMsg) validNonce
        (encProd encBits encBits (kHdr, kMain)) req st = PMF.pure (ans, st') ∧
      st'.ok = false) ∨
    (∃ ans st' ciSt',
      lhCIWordOracle (sshLengthHidingCipher lenBits hdrPRF mainAEAD)
        (sshLHValidMsg lenBits mainValidMsg) validNonce
        (encProd encBits encBits (kHdr, kMain)) req st = PMF.pure (ans, st') ∧
      ProbOracleComp.runWith (lhCIWordOracle mainAEAD mainValidMsg validNonce kMain)
        (lhCIHandler lenBits hdrPRF mainCtBound kHdr req) ciSt = PMF.pure (ans, ciSt') ∧
      LHCICoupled lenBits st' ciSt') := by
  obtain ⟨hciOk, hseen, hlenLog, hlogTo, hlogFrom⟩ := hcoup hok
  rcases req with ⟨⟨⟩, word⟩
  cases hdec : decodeEncQuery word with
  | none =>
    refine Or.inr ⟨[], st, ciSt, ?_, ?_, hcoup⟩
    · rw [lhCIWordOracle, encQueryCodec.functionOracle_stateT_of_none _
        (show encQueryCodec.decodeQuery ((), word) = none from hdec)]
    · simp only [lhCIHandler, hdec, runWith_norm]
  | some q =>
    have hdec' : encQueryCodec.decodeQuery ((), word) = some q := hdec
    by_cases hcond : lenBits ≤ q.msg.length ∧ mainValidMsg (q.msg.drop lenBits) = true ∧
        validNonce q.nonce = true ∧ q.nonce ∉ st.seen
    · obtain ⟨hlen, hvm, hvn, hfresh⟩ := hcond
      have hfresh' : q.nonce ∉ ciSt.seen := hseen ▸ hfresh
      obtain ⟨hencLen, hreply⟩ := lhEnc_reply_eq (hdrPRF := hdrPRF) (kHdr := kHdr) hct hkMain q
        hlen hvm hvn
      set encLen := xorMask lenBits (q.msg.take lenBits) (hdrPRF kHdr q.nonce)
      set mainCt := mainAEAD.encrypt kMain (q.msg.drop lenBits) (delimit q.ad ++ encLen) q.nonce
      refine Or.inr ⟨encSilentOption encBits (some (encLen ++ mainCt)),
        ⟨true, q.nonce :: st.seen, ⟨encLen ++ mainCt, q.ad, q.nonce⟩ :: st.log⟩,
        ⟨true, q.nonce :: ciSt.seen, ⟨mainCt, delimit q.ad ++ encLen, q.nonce⟩ :: ciSt.log⟩,
        ?_, ?_, fun _ => ?_⟩
      · rw [lhCIWordOracle, encQueryCodec.functionOracle_stateT_of_some _ hdec']
        simp only [intCtxtOracle, hok, Bool.true_and, Bool.and_eq_true, sshLHValidMsg,
          decide_eq_true_eq, hlen, hvm, hvn, hfresh, not_false_eq_true, and_self, ↓reduceIte,
          pmf_norm, encQueryCodec, sshLengthHidingCipher, encProd_apply, encBits_apply,
          undelimit_delimit_append, dropDelimited_delimit_append, encLen, mainCt]
      · simp only [lhCIHandler, hdec, hlen, ↓reduceIte, Functor.map_map,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, lhCIWordOracle]
        rw [encQueryCodec.functionOracle_stateT_of_some _
          (show encQueryCodec.decodeQuery ((), encEncQuery encBits encBits encBits
              ⟨q.msg.drop lenBits, delimit q.ad ++ encLen, q.nonce⟩) =
            some ⟨q.msg.drop lenBits, delimit q.ad ++ encLen, q.nonce⟩ from
            decodeEncQuery_encEncQuery _)]
        simp only [intCtxtOracle, hciOk, hvm, hvn, hfresh', not_false_eq_true, decide_true,
          Bool.and_self, ↓reduceIte, pmf_norm, encQueryCodec, Prod.map_apply, id_eq]
        exact congrArg (fun a => PMF.pure (a, _)) hreply
      · obtain ⟨h1, h2, h3⟩ := liftLHForgery_log_cons hencLen hlenLog hlogTo hlogFrom
        exact ⟨rfl, congrArg (q.nonce :: ·) hseen, h1, h2, h3⟩
    · refine Or.inl ⟨[], ⟨false, st.seen, st.log⟩, ?_, rfl⟩
      rw [lhCIWordOracle, encQueryCodec.functionOracle_stateT_of_some _ hdec']
      simp only [intCtxtOracle, hok, Bool.true_and, Bool.and_eq_true, sshLHValidMsg,
        decide_eq_true_eq, and_assoc, hcond, ↓reduceIte, pmf_norm, encQueryCodec,
        encSilentOption_none]

private theorem lhCI_pure_win_le {lenBits : ℕ}
    {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {validNonce : List Bool → Bool} {kHdr kMain : List Bool}
    {out : Option (Forgery (List Bool) (List Bool) (List Bool))}
    {st ciSt : IntCtxtState (List Bool) (List Bool) (List Bool)}
    (hcoup : LHCICoupled lenBits st ciSt)
    (hw : (sshLengthHidingCipher lenBits hdrPRF mainAEAD).intCtxtWins validNonce
      (encProd encBits encBits (kHdr, kMain)) out st = true) :
    mainAEAD.intCtxtWins validNonce kMain (out.bind (liftLHForgery lenBits)) ciSt = true := by
  cases out with
  | none => simp [intCtxtWins_none] at hw
  | some f =>
    simp only [intCtxtWins_some, Bool.and_eq_true, decide_eq_true_eq] at hw
    obtain ⟨⟨⟨hok, hvn⟩, hnotIn⟩, hdec⟩ := hw
    obtain ⟨hciOk, _, _, hlogTo, hlogFrom⟩ := hcoup hok
    simp only [sshLengthHidingCipher, encProd_apply, encBits_apply,
      undelimit_delimit_append, dropDelimited_delimit_append] at hdec
    split_ifs at hdec with hlt
    · simp at hdec
    · have hge : lenBits ≤ f.ct.length := Nat.le_of_not_lt hlt
      simp only [Option.isSome_map] at hdec
      simp only [Option.bind_some, liftLHForgery, hge, ↓reduceIte, intCtxtWins_some, hciOk, hvn,
        decide_eq_true ((lhLog_mem_iff hlogTo hlogFrom hge).not.mp hnotIn), hdec, Bool.and_self]

/-- **Concrete 1-to-1 `CiphertextIntegrity` bound for `sshLengthHidingCipher`**:
for every `mainAEAD` with ciphertext length bound `mainCtBound n`, the forging probability against
`sshLengthHidingCipher` is at most the forging probability of `lhCIToMainCI` against `mainAEAD`,
with **zero** cryptographic assumption on `hdrPRF` (`K_1`). -/
theorem succProbability_ciGame_sshLengthHiding_le
    (lenBits : ℕ → ℕ) (hdrPRF : List Bool → List Bool → List Bool)
    (mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleMainKey : ℕ → ProbComp (List Bool)) (mainValidMsg validNonce : List Bool → Bool)
    (mainCtBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool)))) (n : ℕ)
    (hct : mainAEAD.CiphertextLengthLE (sampleMainKey n) mainValidMsg validNonce (mainCtBound n)) :
    Game.succProbability
        (ProbComp.eval ((sshLengthHidingCipher (lenBits n) hdrPRF mainAEAD).ciGame
          (sampleDualKey sampleMainKey n) (sshLHValidMsg (lenBits n) mainValidMsg) validNonce
          (adversary n []))) ≤
      Game.succProbability
        (ProbComp.eval (mainAEAD.ciGame (sampleMainKey n) mainValidMsg validNonce
          (lhCIToMainCI lenBits hdrPRF mainCtBound adversary n []))) := by
  apply Game.succProbability_mono
  simp only [ciGame, eval_intCtxtExperiment, sampleDualKey, lhCIToMainCI,
    ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kMain hkMain => ?_
  rw [encQueryCodec.runWith_adapt, ProbOracleComp.runWith_sample_bind]
  simp only [PMF.map_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kHdr _ => ?_
  rw [encQueryCodec.runWith_adapt, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_simulate]
  simp only [PMF.map_bind, ProbOracleComp.runWith_pure, PMF.pure_map]
  refine runWith_win_le_of_coupled_or_dead
    (lhCIWordOracle (sshLengthHidingCipher (lenBits n) hdrPRF mainAEAD)
      (sshLHValidMsg (lenBits n) mainValidMsg) validNonce
      (encProd encBits encBits (kHdr, kMain)))
    (fun req => ProbOracleComp.runWith (lhCIWordOracle mainAEAD mainValidMsg validNonce kMain)
      (lhCIHandler (lenBits n) hdrPRF (mainCtBound n) kHdr req))
    (fun s => s.ok = false) (LHCICoupled (lenBits n))
    (fun out s => (sshLengthHidingCipher (lenBits n) hdrPRF mainAEAD).intCtxtWins validNonce
      (encProd encBits encBits (kHdr, kMain)) out s)
    (fun out s => mainAEAD.intCtxtWins validNonce kMain (out.bind (liftLHForgery (lenBits n))) s)
    ?_ ?_ (fun _ _ _ hc hw => lhCI_pure_win_le hc hw)
    (fun req s₁ s₂ hd hc => lhCI_step_coupled (hdrPRF := hdrPRF) (kHdr := kHdr) hct hkMain req
      s₁ s₂ (Bool.eq_true_of_not_eq_false hd) hc)
    (adversary n []) ⟨true, [], []⟩ ⟨true, [], []⟩ (fun _ => ⟨rfl, rfl, by simp, by simp, by simp⟩)
  · intro req s hs a s' hstep
    unfold lhCIWordOracle at hstep
    cases hdec : encQueryCodec.decodeQuery req with
    | none =>
      rw [encQueryCodec.functionOracle_stateT_of_none _ hdec] at hstep
      simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hstep
      exact hstep.2 ▸ hs
    | some q =>
      rw [encQueryCodec.functionOracle_stateT_of_some _ hdec] at hstep
      simp only [intCtxtOracle, hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        pmf_norm, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hstep
      exact hstep.2.symm ▸ rfl
  · intro out s hs
    cases out <;> simp [intCtxtWins_none, intCtxtWins_some, hs]

/-- **Asymptotic `CiphertextIntegrity` of `sshLengthHidingCipher`**:
whenever `mainAEAD` satisfies `NonceCipher.CiphertextIntegrity` and has a polynomial-time
ciphertext length bound `mainCtBound`, `sshLengthHidingCipher` satisfies
`NonceCipher.CiphertextIntegrity` for **every** polynomial-time header function `hdrPRF` (no PRF
assumption on `K_1` is needed for integrity). -/
theorem sshLengthHiding_ciphertextIntegrity {lenBits : ℕ → ℕ}
    {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleMainKey : ℕ → ProbComp (List Bool)}
    {mainValidMsg validNonce : ℕ → List Bool → Bool} {mainCtBound : ℕ → ℕ → ℕ}
    (hlenBits : ComputableInPolyTime lenBits encUnary encUnary)
    (hhdrPRF : ComputableInPolyTime (fun p : List Bool × List Bool => hdrPRF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => mainCtBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hct : ∀ n, (mainAEAD n).CiphertextLengthLE (sampleMainKey n) (mainValidMsg n) (validNonce n)
      (mainCtBound n))
    (hCI : CiphertextIntegrity mainAEAD sampleMainKey mainValidMsg validNonce) :
    CiphertextIntegrity
      (fun n => sshLengthHidingCipher (lenBits n) hdrPRF (mainAEAD n))
      (sampleDualKey sampleMainKey)
      (fun n => sshLHValidMsg (lenBits n) (mainValidMsg n))
      validNonce := by
  refine CiphertextIntegrity.of_negligible fun adversary hAdv => ?_
  have hNeg := hCI.negligible
    (lhCIToMainCI lenBits hdrPRF mainCtBound adversary)
    (isOraclePPT_lhCIToMainCI hlenBits hhdrPRF hctBound hAdv)
  refine negligible_of_le hNeg fun n =>
    succProbability_ciGame_sshLengthHiding_le lenBits hdrPRF (mainAEAD n) sampleMainKey
      (mainValidMsg n) (validNonce n) mainCtBound adversary n (hct n)

/-! ### 3. Multi-verification-query `INTCTXT` reduction -/

/-- Stateless two-channel handler for multi-verification-query `INTCTXT` from
`sshLengthHidingCipher` to `mainAEAD` given a privately sampled header key `kHdr`. -/
@[expose] noncomputable def lhIntCtxtHandler (lenBits : ℕ)
    (hdrPRF : List Bool → List Bool → List Bool) (mainCtBound : ℕ → ℕ) (kHdr : List Bool)
    (request : Bool × List Bool) : FunctionOracleComp Bool (List Bool) :=
  if request.1 then
    match decodeDecQuery request.2 with
    | none => pure []
    | some q =>
      if lenBits ≤ q.ct.length then
        let innerQ : DecQuery (List Bool) (List Bool) (List Bool) :=
          ⟨q.ct.drop lenBits, delimit q.ad ++ q.ct.take lenBits, q.nonce⟩
        List.take 1 <$> ProbOracleComp.query (true, encForgery encBits encBits encBits innerQ)
      else
        pure (encBool false)
  else
    match decodeEncQuery request.2 with
    | none => pure []
    | some q =>
      if lenBits ≤ q.msg.length then
        let encLen := xorMask lenBits (q.msg.take lenBits) (hdrPRF kHdr q.nonce)
        let payload := q.msg.drop lenBits
        let innerQ : EncQuery (List Bool) (List Bool) (List Bool) :=
          ⟨payload, delimit q.ad ++ encLen, q.nonce⟩
        (fun reply =>
          match (Decoder.option Decoder.bits).decode reply with
          | some mainCt => encSilentOption encBits (some (encLen ++ mainCt))
          | none => []) <$>
          (List.take (mainCtBound payload.length + 1) <$>
            ProbOracleComp.query (false, encEncQuery encBits encBits encBits innerQ))
      else
        pure []

/-- Explicit stateless uniform strict oracle-PPT reduction from multi-verification-query `INTCTXT`
of `sshLengthHidingCipher` to `INTCTXT` of `mainAEAD` (zero assumption on `hdrPRF` / `K_1`). -/
@[expose] noncomputable def lhIntCtxtToMainIntCtxt (lenBits : ℕ → ℕ)
    (hdrPRF : List Bool → List Bool → List Bool) (mainCtBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) :
    ℕ → List Bool → FunctionOracleComp Bool Bool :=
  fun n _ => do
    let kHdr ← ProbOracleComp.sample (BitString.sampleList n)
    ProbOracleComp.simulate (lhIntCtxtHandler (lenBits n) hdrPRF (mainCtBound n) kHdr)
      (adversary n [])

private theorem lhIntCtxtHandler_eq_ite (lenBits : ℕ)
    (hdrPRF : List Bool → List Bool → List Bool) (mainCtBound : ℕ → ℕ) (kHdr : List Bool)
    (request : Bool × List Bool) :
    lhIntCtxtHandler lenBits hdrPRF mainCtBound kHdr request =
      let w0 := undelimit request.2
      let rest := dropDelimited request.2
      let w1 := undelimit rest
      let w2 := dropDelimited rest
      if request.1 then
        if delimit w0 ++ delimit w1 ++ w2 == request.2 then
          if lenBits ≤ w0.length then
            let qWord := delimit (w0.drop lenBits) ++ delimit (delimit w1 ++ w0.take lenBits) ++ w2
            List.take 1 <$> ProbOracleComp.query (true, qWord)
          else
            pure (encBool false)
        else
          pure []
      else
        if delimit w0 ++ delimit w1 ++ w2 == request.2 then
          if lenBits ≤ w0.length then
            let encLen := xorMask lenBits (w0.take lenBits) (hdrPRF kHdr w2)
            let payload := w0.drop lenBits
            let qWord := delimit payload ++ delimit (delimit w1 ++ encLen) ++ w2
            (fun reply =>
              match (Decoder.option Decoder.bits).decode reply with
              | some mainCt => encSilentOption encBits (some (encLen ++ mainCt))
              | none => []) <$>
              (List.take (mainCtBound payload.length + 1) <$>
                ProbOracleComp.query (false, qWord))
          else
            pure []
        else
          pure [] := by
  unfold lhIntCtxtHandler
  rw [decodeDecQuery_eq_ite, decodeEncQuery_eq_ite]
  dsimp only
  by_cases hch : request.1 = true
  · by_cases hc : (delimit (undelimit request.2) ++ delimit (undelimit (dropDelimited request.2)) ++
        dropDelimited (dropDelimited request.2) == request.2) = true
    · simp only [hch, hc, ↓reduceIte, encForgery_word_eq]
    · simp only [hch, Bool.eq_false_iff.mpr hc, Bool.false_eq_true, ↓reduceIte]
  · by_cases hc : (delimit (undelimit request.2) ++ delimit (undelimit (dropDelimited request.2)) ++
        dropDelimited (dropDelimited request.2) == request.2) = true
    · simp only [Bool.eq_false_iff.mpr hch, hc, Bool.false_eq_true, ↓reduceIte, encEncQuery_word_eq]
    · simp only [Bool.eq_false_iff.mpr hch, Bool.eq_false_iff.mpr hc, Bool.false_eq_true,
        ↓reduceIte]

/-- **Uniform strict oracle-PPT certificate** for `lhIntCtxtToMainIntCtxt`. -/
theorem isOraclePPT_lhIntCtxtToMainIntCtxt {lenBits : ℕ → ℕ}
    {hdrPRF : List Bool → List Bool → List Bool} {mainCtBound : ℕ → ℕ → ℕ}
    (hlenBits : ComputableInPolyTime lenBits encUnary encUnary)
    (hhdrPRF : ComputableInPolyTime (fun p : List Bool × List Bool => hdrPRF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => mainCtBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : ℕ → List Bool → FunctionOracleComp Bool Bool}
    (hAdv : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (lhIntCtxtToMainIntCtxt lenBits hdrPRF mainCtBound adversary) := by
  have _ : ComputableInPolyTime (Decoder.option Decoder.bits).decode encBits
      (encSilentOption encBits) := (Decoder.option Decoder.bits).computableInPolyTime
  have hhandler : IsOraclePPTOn
      (encStatelessHandlerCall (encProd (encProd encUnary encBits) encBits) encBool) encBits
      (fun (((n, _), kHdr), req) =>
        lhIntCtxtHandler (lenBits n) hdrPRF (mainCtBound n) kHdr req) := by
    simp_rw [lhIntCtxtHandler_eq_ite]
    realize_ppt [encStatelessHandlerCall, xorMask, padOrTruncBits]
  have _ := hAdv.isOraclePPTOn_simulate
    (input := encProd (encProd encUnary encBits) encBits)
    (operationEncoding := encBool)
    (handler := fun ((n, _), kHdr) => lhIntCtxtHandler (lenBits n) hdrPRF (mainCtBound n) kHdr)
    (prepare := fun ((n, _), _) => (n, ([] : List Bool)))
    (by realize_ppt) hhandler
  realize_ppt [lhIntCtxtToMainIntCtxt]

private def LHVerifyCoupled (lenBits : ℕ)
    (st ciSt : VerifyIntCtxtState (List Bool) (List Bool) (List Bool)) : Prop :=
  st.ok = true →
    ciSt.ok = true ∧
    st.forged = ciSt.forged ∧
    st.seenNonces = ciSt.seenNonces ∧
    (∀ f ∈ st.log, lenBits ≤ f.ct.length) ∧
    (∀ f ∈ st.log, ∀ g, liftLHForgery lenBits f = some g → g ∈ ciSt.log) ∧
    (∀ g ∈ ciSt.log, ∃ f ∈ st.log, liftLHForgery lenBits f = some g)

private noncomputable def lhVerifyWordOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (validMsg validNonce : List Bool → Bool) (k : List Bool) :
    Bool × List Bool →
      StateT (VerifyIntCtxtState (List Bool) (List Bool) (List Bool)) PMF (List Bool) :=
  intCtxtTwoChannelCodec.functionOracle
    (m := StateT (VerifyIntCtxtState (List Bool) (List Bool) (List Bool)) PMF)
    fun q s => ProbComp.eval (E.verifyIntCtxtOracle validMsg validNonce k q s)

private theorem lhVerify_step_ver_coupled {lenBits : ℕ}
    {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {mainValidMsg validNonce : List Bool → Bool} {mainCtBound : ℕ → ℕ}
    {kHdr kMain : List Bool} (word : List Bool)
    (st ciSt : VerifyIntCtxtState (List Bool) (List Bool) (List Bool))
    (hok : st.ok = true) (hcoup : LHVerifyCoupled lenBits st ciSt) :
    ∃ ans st' ciSt',
      lhVerifyWordOracle (sshLengthHidingCipher lenBits hdrPRF mainAEAD)
        (sshLHValidMsg lenBits mainValidMsg) validNonce
        (encProd encBits encBits (kHdr, kMain)) (true, word) st = PMF.pure (ans, st') ∧
      ProbOracleComp.runWith (lhVerifyWordOracle mainAEAD mainValidMsg validNonce kMain)
        (lhIntCtxtHandler lenBits hdrPRF mainCtBound kHdr (true, word)) ciSt =
          PMF.pure (ans, ciSt') ∧
      LHVerifyCoupled lenBits st' ciSt' := by
  obtain ⟨hciOk, hforg, hseen, hlenLog, hlogTo, hlogFrom⟩ := hcoup hok
  cases hdec : decodeDecQuery word with
  | none =>
    refine ⟨[], st, ciSt, ?_, ?_, hcoup⟩
    · rw [lhVerifyWordOracle, intCtxtTwoChannelCodec.functionOracle_stateT_of_none _
        (by simp [intCtxtTwoChannelCodec, hdec])]
    · simp only [lhIntCtxtHandler, ↓reduceIte, hdec, runWith_norm]
  | some q =>
    have hdec' : intCtxtTwoChannelCodec.decodeQuery (true, word) = some (Sum.inr q) := by
      simp [intCtxtTwoChannelCodec, hdec]
    by_cases hge : lenBits ≤ q.ct.length
    · set innerQ : DecQuery (List Bool) (List Bool) (List Bool) :=
        ⟨q.ct.drop lenBits, delimit q.ad ++ q.ct.take lenBits, q.nonce⟩
      have hmemIff : q ∈ st.log ↔ innerQ ∈ ciSt.log := lhLog_mem_iff hlogTo hlogFrom hge
      have hdecEq : ((sshLengthHidingCipher lenBits hdrPRF mainAEAD).decrypt
          (encProd encBits encBits (kHdr, kMain)) q.ct q.ad q.nonce).isSome =
          (mainAEAD.decrypt kMain innerQ.ct innerQ.ad innerQ.nonce).isSome := by
        simp [sshLengthHidingCipher, Nat.not_lt.mpr hge, innerQ]
      have hqDec : intCtxtTwoChannelCodec.decodeQuery
          (true, encForgery encBits encBits encBits innerQ) = some (Sum.inr innerQ) := by
        simp [intCtxtTwoChannelCodec]
      set acc := (mainAEAD.decrypt kMain innerQ.ct innerQ.ad innerQ.nonce).isSome
      have hL : lhVerifyWordOracle (sshLengthHidingCipher lenBits hdrPRF mainAEAD)
          (sshLHValidMsg lenBits mainValidMsg) validNonce
          (encProd encBits encBits (kHdr, kMain)) (true, word) st =
          if validNonce q.nonce = true ∧ q ∉ st.log then
            PMF.pure (encBool acc, ⟨true, st.forged || acc, st.seenNonces, st.log⟩)
          else PMF.pure (encBool false, st) := by
        rw [lhVerifyWordOracle, intCtxtTwoChannelCodec.functionOracle_stateT_of_some _ hdec']
        simp only [verifyIntCtxtOracle, hok, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]
        split_ifs <;> simp only [pmf_norm, intCtxtTwoChannelCodec, hdecEq, acc] <;> rfl
      have hR : ProbOracleComp.runWith (lhVerifyWordOracle mainAEAD mainValidMsg validNonce kMain)
          (lhIntCtxtHandler lenBits hdrPRF mainCtBound kHdr (true, word)) ciSt =
          if validNonce q.nonce = true ∧ q ∉ st.log then
            PMF.pure (encBool acc, ⟨true, ciSt.forged || acc, ciSt.seenNonces, ciSt.log⟩)
          else PMF.pure (encBool false, ciSt) := by
        simp only [lhIntCtxtHandler, ↓reduceIte, hdec, hge, ProbOracleComp.runWith_map,
          ProbOracleComp.runWith_query, lhVerifyWordOracle]
        rw [intCtxtTwoChannelCodec.functionOracle_stateT_of_some _ hqDec]
        simp only [verifyIntCtxtOracle, hciOk, Bool.true_and, Bool.and_eq_true, decide_eq_true_eq,
          innerQ, ← hmemIff]
        split_ifs <;> simp only [pmf_norm, intCtxtTwoChannelCodec, Prod.map_apply, id_eq, acc] <;>
          rfl
      by_cases hcond : validNonce q.nonce = true ∧ q ∉ st.log
      · exact ⟨encBool acc, ⟨true, st.forged || acc, st.seenNonces, st.log⟩,
          ⟨true, ciSt.forged || acc, ciSt.seenNonces, ciSt.log⟩,
          by simp only [hL, eq_true hcond, ↓reduceIte],
          by simp only [hR, eq_true hcond, ↓reduceIte],
          fun _ => ⟨rfl, congrArg (· || acc) hforg, hseen, hlenLog, hlogTo, hlogFrom⟩⟩
      · exact ⟨encBool false, st, ciSt, by simp only [hL, hcond, ↓reduceIte],
          by simp only [hR, hcond, ↓reduceIte], hcoup⟩
    · refine ⟨encBool false, st, ciSt, ?_, ?_, hcoup⟩
      · rw [lhVerifyWordOracle, intCtxtTwoChannelCodec.functionOracle_stateT_of_some _ hdec']
        simp only [verifyIntCtxtOracle]
        split_ifs
        · simp only [sshLengthHidingCipher, Nat.lt_of_not_ge hge, ↓reduceIte, Option.isSome_none,
            Bool.or_false, pmf_norm, intCtxtTwoChannelCodec]
          cases st
          cases hok
          rfl
        · simp only [pmf_norm, intCtxtTwoChannelCodec]
          rfl
      · simp only [lhIntCtxtHandler, ↓reduceIte, hdec, hge, runWith_norm]

private theorem lhVerify_step_enc_coupled {lenBits : ℕ}
    {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleMainKey : ProbComp (List Bool)} {mainValidMsg validNonce : List Bool → Bool}
    {mainCtBound : ℕ → ℕ}
    (hct : mainAEAD.CiphertextLengthLE sampleMainKey mainValidMsg validNonce mainCtBound)
    {kHdr kMain : List Bool} (hkMain : kMain ∈ (ProbComp.eval sampleMainKey).support)
    (word : List Bool)
    (st ciSt : VerifyIntCtxtState (List Bool) (List Bool) (List Bool))
    (hok : st.ok = true) (hcoup : LHVerifyCoupled lenBits st ciSt) :
    (∃ ans st',
      lhVerifyWordOracle (sshLengthHidingCipher lenBits hdrPRF mainAEAD)
        (sshLHValidMsg lenBits mainValidMsg) validNonce
        (encProd encBits encBits (kHdr, kMain)) (false, word) st = PMF.pure (ans, st') ∧
      st'.ok = false) ∨
    (∃ ans st' ciSt',
      lhVerifyWordOracle (sshLengthHidingCipher lenBits hdrPRF mainAEAD)
        (sshLHValidMsg lenBits mainValidMsg) validNonce
        (encProd encBits encBits (kHdr, kMain)) (false, word) st = PMF.pure (ans, st') ∧
      ProbOracleComp.runWith (lhVerifyWordOracle mainAEAD mainValidMsg validNonce kMain)
        (lhIntCtxtHandler lenBits hdrPRF mainCtBound kHdr (false, word)) ciSt =
          PMF.pure (ans, ciSt') ∧
      LHVerifyCoupled lenBits st' ciSt') := by
  obtain ⟨hciOk, hforg, hseen, hlenLog, hlogTo, hlogFrom⟩ := hcoup hok
  cases hdec : decodeEncQuery word with
  | none =>
    refine Or.inr ⟨[], st, ciSt, ?_, ?_, hcoup⟩
    · rw [lhVerifyWordOracle, intCtxtTwoChannelCodec.functionOracle_stateT_of_none _
        (by simp [intCtxtTwoChannelCodec, hdec])]
    · simp only [lhIntCtxtHandler, Bool.false_eq_true, ↓reduceIte, hdec, runWith_norm]
  | some q =>
    have hdec' : intCtxtTwoChannelCodec.decodeQuery (false, word) = some (Sum.inl q) := by
      simp [intCtxtTwoChannelCodec, hdec]
    by_cases hcond : lenBits ≤ q.msg.length ∧ mainValidMsg (q.msg.drop lenBits) = true ∧
        validNonce q.nonce = true ∧ q.nonce ∉ st.seenNonces
    · obtain ⟨hlen, hvm, hvn, hfresh⟩ := hcond
      have hfresh' : q.nonce ∉ ciSt.seenNonces := hseen ▸ hfresh
      obtain ⟨hencLen, hreply⟩ := lhEnc_reply_eq (hdrPRF := hdrPRF) (kHdr := kHdr) hct hkMain q
        hlen hvm hvn
      set encLen := xorMask lenBits (q.msg.take lenBits) (hdrPRF kHdr q.nonce)
      set mainCt := mainAEAD.encrypt kMain (q.msg.drop lenBits) (delimit q.ad ++ encLen) q.nonce
      refine Or.inr ⟨encSilentOption encBits (some (encLen ++ mainCt)),
        ⟨true, st.forged, q.nonce :: st.seenNonces, ⟨encLen ++ mainCt, q.ad, q.nonce⟩ :: st.log⟩,
        ⟨true, ciSt.forged, q.nonce :: ciSt.seenNonces,
          ⟨mainCt, delimit q.ad ++ encLen, q.nonce⟩ :: ciSt.log⟩, ?_, ?_, fun _ => ?_⟩
      · rw [lhVerifyWordOracle, intCtxtTwoChannelCodec.functionOracle_stateT_of_some _ hdec']
        simp only [verifyIntCtxtOracle, hok, Bool.true_and, Bool.and_eq_true, sshLHValidMsg,
          decide_eq_true_eq, hlen, hvm, hvn, hfresh, not_false_eq_true, and_self, ↓reduceIte,
          pmf_norm, intCtxtTwoChannelCodec, sshLengthHidingCipher, encProd_apply, encBits_apply,
          undelimit_delimit_append, dropDelimited_delimit_append, encLen, mainCt]
        rfl
      · simp only [lhIntCtxtHandler, Bool.false_eq_true, ↓reduceIte, hdec, hlen, Functor.map_map,
          ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, lhVerifyWordOracle]
        rw [intCtxtTwoChannelCodec.functionOracle_stateT_of_some _
          (show intCtxtTwoChannelCodec.decodeQuery (false, encEncQuery encBits encBits encBits
              ⟨q.msg.drop lenBits, delimit q.ad ++ encLen, q.nonce⟩) =
            some (Sum.inl ⟨q.msg.drop lenBits, delimit q.ad ++ encLen, q.nonce⟩) from by
            simp [intCtxtTwoChannelCodec])]
        simp only [verifyIntCtxtOracle, hciOk, hvm, hvn, hfresh', not_false_eq_true, decide_true,
          Bool.and_self, ↓reduceIte, pmf_norm, intCtxtTwoChannelCodec, Prod.map_apply, id_eq]
        exact congrArg (fun a => PMF.pure (a, _)) hreply
      · obtain ⟨h1, h2, h3⟩ := liftLHForgery_log_cons hencLen hlenLog hlogTo hlogFrom
        exact ⟨rfl, hforg, congrArg (q.nonce :: ·) hseen, h1, h2, h3⟩
    · refine Or.inl ⟨[], ⟨false, st.forged, st.seenNonces, st.log⟩, ?_, rfl⟩
      rw [lhVerifyWordOracle, intCtxtTwoChannelCodec.functionOracle_stateT_of_some _ hdec']
      simp only [verifyIntCtxtOracle, hok, Bool.true_and, Bool.and_eq_true, sshLHValidMsg,
        decide_eq_true_eq, and_assoc, hcond, ↓reduceIte, pmf_norm, intCtxtTwoChannelCodec]
      rfl

/-- **Concrete 1-to-1 `INTCTXT` bound for `sshLengthHidingCipher`**:
multi-verification-query forging probability against `sshLengthHidingCipher` is at most that of
`lhIntCtxtToMainIntCtxt` against `mainAEAD`, with zero cryptographic assumption on `hdrPRF`. -/
theorem succProbability_verifyIntCtxtGame_sshLengthHiding_le
    (lenBits : ℕ → ℕ) (hdrPRF : List Bool → List Bool → List Bool)
    (mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleMainKey : ℕ → ProbComp (List Bool)) (mainValidMsg validNonce : List Bool → Bool)
    (mainCtBound : ℕ → ℕ → ℕ) (adversary : ℕ → List Bool → FunctionOracleComp Bool Bool) (n : ℕ)
    (hct : mainAEAD.CiphertextLengthLE (sampleMainKey n) mainValidMsg validNonce (mainCtBound n)) :
    Game.succProbability
        (ProbComp.eval ((sshLengthHidingCipher (lenBits n) hdrPRF mainAEAD).verifyIntCtxtGame
          (sampleDualKey sampleMainKey n) (sshLHValidMsg (lenBits n) mainValidMsg) validNonce
          (adversary n []))) ≤
      Game.succProbability
        (ProbComp.eval (mainAEAD.verifyIntCtxtGame (sampleMainKey n) mainValidMsg validNonce
          (lhIntCtxtToMainIntCtxt lenBits hdrPRF mainCtBound adversary n []))) := by
  apply Game.succProbability_mono
  simp only [verifyIntCtxtGame, eval_verifyIntCtxtExperiment, sampleDualKey,
    lhIntCtxtToMainIntCtxt, ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
  rw [PMF.bind_comm]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kMain hkMain => ?_
  rw [intCtxtTwoChannelCodec.runWith_adapt, ProbOracleComp.runWith_sample_bind]
  simp only [PMF.map_bind]
  refine Probability.PMF.bind_apply_mono_on_support _ true fun kHdr _ => ?_
  rw [intCtxtTwoChannelCodec.runWith_adapt, ProbOracleComp.runWith_simulate]
  refine runWith_win_le_of_coupled_or_dead _ _ (fun s => s.ok = false) (LHVerifyCoupled (lenBits n))
    (fun _ s => s.ok && s.forged) (fun _ s => s.ok && s.forged) ?_ (fun _ s hs => by simp [hs])
    (fun _ _ _ hc hw => by
      simp only [Bool.and_eq_true] at hw ⊢
      obtain ⟨hok, hforg, _⟩ := hc hw.1
      exact ⟨hok, hforg ▸ hw.2⟩)
    (fun ⟨ch, word⟩ s₁ s₂ hd hc => by
      cases ch with
      | true =>
        exact Or.inr (lhVerify_step_ver_coupled word s₁ s₂ (Bool.eq_true_of_not_eq_false hd) hc)
      | false =>
        exact lhVerify_step_enc_coupled (hdrPRF := hdrPRF) (kHdr := kHdr) hct hkMain word s₁ s₂
          (Bool.eq_true_of_not_eq_false hd) hc)
    (adversary n []) ⟨true, false, [], []⟩ ⟨true, false, [], []⟩
    (fun _ => ⟨rfl, rfl, rfl, by simp, by simp, by simp⟩)
  intro req s hs a s' hstep
  cases hdec : intCtxtTwoChannelCodec.decodeQuery req with
  | none =>
    simp only [intCtxtTwoChannelCodec.functionOracle_stateT_of_none _ hdec,
      PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hstep
    exact hstep.2 ▸ hs
  | some q =>
    simp only [intCtxtTwoChannelCodec.functionOracle_stateT_of_some _ hdec] at hstep
    cases q <;>
      simp only [verifyIntCtxtOracle, hs, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
        pmf_norm, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hstep
    · exact hstep.2.symm ▸ rfl
    · exact hstep.2.symm ▸ hs

/-- Reduction step lifting multi-verification-query `NonceCipher.INTCTXT` from `mainAEAD` to
`sshLengthHidingCipher`, with zero cryptographic assumption on `hdrPRF`. -/
theorem sshLengthHiding_intCtxt {lenBits : ℕ → ℕ}
    {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleMainKey : ℕ → ProbComp (List Bool)}
    {mainValidMsg validNonce : ℕ → List Bool → Bool} {mainCtBound : ℕ → ℕ → ℕ}
    (hlenBits : ComputableInPolyTime lenBits encUnary encUnary)
    (hhdrPRF : ComputableInPolyTime (fun p : List Bool × List Bool => hdrPRF p.1 p.2)
      (encProd encBits encBits) encBits)
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => mainCtBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hct : ∀ n, (mainAEAD n).CiphertextLengthLE (sampleMainKey n) (mainValidMsg n) (validNonce n)
      (mainCtBound n))
    (hInt : INTCTXT mainAEAD sampleMainKey mainValidMsg validNonce) :
    INTCTXT
      (fun n => sshLengthHidingCipher (lenBits n) hdrPRF (mainAEAD n))
      (sampleDualKey sampleMainKey)
      (fun n => sshLHValidMsg (lenBits n) (mainValidMsg n))
      validNonce := by
  refine INTCTXT.of_negligible fun adversary hAdv => ?_
  have hNeg := hInt.negligible
    (lhIntCtxtToMainIntCtxt lenBits hdrPRF mainCtBound adversary)
    (isOraclePPT_lhIntCtxtToMainIntCtxt hlenBits hhdrPRF hctBound hAdv)
  refine negligible_of_le hNeg fun n =>
    succProbability_verifyIntCtxtGame_sshLengthHiding_le lenBits hdrPRF (mainAEAD n) sampleMainKey
      (mainValidMsg n) (validNonce n) mainCtBound adversary n (hct n)

/-! ### 4. Defensive counterexample: omitting `encLen` from AD breaks `CiphertextIntegrity` -/

/-- Flawed dual-key header-masked cipher that omits `encLen` from `mainAEAD`'s associated data:
`mainAEAD` authenticates only `ad` and `payload`, leaving the encrypted header `encLen`
unauthenticated. -/
@[expose] def sshUnauthLengthCipher (lenBits : ℕ) (hdrPRF : List Bool → List Bool → List Bool)
    (mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)) :
    NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool) where
  encrypt key msg ad nonce :=
    let kHdr := undelimit key
    let kMain := dropDelimited key
    let encLen := xorMask lenBits (msg.take lenBits) (hdrPRF kHdr nonce)
    let mainCt := mainAEAD.encrypt kMain (msg.drop lenBits) ad nonce
    encLen ++ mainCt
  decrypt key ct ad nonce :=
    if ct.length < lenBits then none
    else
      let kHdr := undelimit key
      let kMain := dropDelimited key
      let encLen := ct.take lenBits
      let mainCt := ct.drop lenBits
      (mainAEAD.decrypt kMain mainCt ad nonce).map fun payload =>
        xorMask lenBits encLen (hdrPRF kHdr nonce) ++ payload

/-- Flip the first bit of a nonempty bit list (returning `[]` on `[]`). -/
@[expose] def flipFirstBit : List Bool → List Bool
  | [] => []
  | b :: bs => (!b) :: bs

/-- `flipFirstBit` preserves length. -/
@[simp, scoped grind =]
theorem length_flipFirstBit (bs : List Bool) : (flipFirstBit bs).length = bs.length := by
  cases bs <;> rfl

/-- `flipFirstBit` changes every nonempty bit list. -/
theorem flipFirstBit_ne_self {bs : List Bool} (h : 1 ≤ bs.length) : flipFirstBit bs ≠ bs := by
  cases bs with
  | nil => simp at h
  | cons b bs =>
    simp only [flipFirstBit, ne_eq, List.cons.injEq, not_and]
    intro hb
    cases b <;> simp at hb

/-- Dropping at least `1` bit from `flipFirstBit bs` leaves the suffix unchanged. -/
@[simp, scoped grind =]
theorem drop_flipFirstBit {k : ℕ} (hk : 1 ≤ k) (bs : List Bool) :
    (flipFirstBit bs).drop k = bs.drop k := by
  cases k with
  | zero => simp at hk
  | succ k =>
    cases bs <;> rfl

/-- Construct the bit-flipped empty-AD forgery `(flipFirstBit ct, [], nonce n)`. -/
@[expose] def mkFlippedForgery (nonce : ℕ → List Bool) (n : ℕ) (ct : List Bool) :
    Forgery (List Bool) (List Bool) (List Bool) :=
  ⟨flipFirstBit ct, [], nonce n⟩

/-- Explicit 1-query uniform strict oracle-PPT forger breaking `CiphertextIntegrity` of
`sshUnauthLengthCipher`: queries encryption of `(msg n, [], nonce n)`, flips bit 0 of the returned
ciphertext (lying inside `encLen` when `1 ≤ lenBits n`), and outputs the modified ciphertext as a
fresh forgery. -/
@[expose] noncomputable def unauthLengthFlipForger (msg nonce : ℕ → List Bool)
    (ctBound : ℕ → ℕ → ℕ) :
    ℕ → List Bool →
      FunctionOracleComp Unit (Option (Forgery (List Bool) (List Bool) (List Bool))) :=
  fun n _ => do
    let qWord := delimit (msg n) ++ delimit [] ++ nonce n
    let reply ← List.take (ctBound n (msg n).length + 1) <$> ProbOracleComp.query ((), qWord)
    return ((Decoder.option Decoder.bits).decode reply).map (mkFlippedForgery nonce n)

/-- **Uniform strict oracle-PPT certificate** for `unauthLengthFlipForger`. -/
theorem isOraclePPT_unauthLengthFlipForger {msg nonce : ℕ → List Bool} {ctBound : ℕ → ℕ → ℕ}
    (hmsg : ComputableInPolyTime msg encUnary encBits)
    (hnonce : ComputableInPolyTime nonce encUnary encBits)
    (hctBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary) :
    IsOraclePPT (encSilentOption (encForgery encBits encBits encBits))
      (unauthLengthFlipForger msg nonce ctBound) := by
  have _ : ComputableInPolyTime (Decoder.option Decoder.bits).decode encBits
      (encSilentOption encBits) := (Decoder.option Decoder.bits).computableInPolyTime
  have _ : ComputableInPolyTime flipFirstBit encBits encBits := by
    have hEq : flipFirstBit = fun bs =>
        if bs.isEmpty then [] else (!(bs.headD false)) :: bs.tail := by
      funext bs
      cases bs <;> rfl
    rw [hEq]
    realize_ppt
  realize_ppt [unauthLengthFlipForger, mkFlippedForgery]

/-- **Exact probability-1 forgery against `sshUnauthLengthCipher`**:
whenever `1 ≤ lenBits n`, `msg n` and `nonce n` are admissible, and `mainAEAD` is
`NonceCipher.Correct`, `unauthLengthFlipForger` wins `NonceCipher.ciGame` with probability `1`. -/
theorem succProbability_ciGame_unauthLength_eq_one
    (lenBits : ℕ → ℕ) (hdrPRF : List Bool → List Bool → List Bool)
    (mainAEAD : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleMainKey : ℕ → ProbComp (List Bool)) (mainValidMsg validNonce : List Bool → Bool)
    (msg nonce : ℕ → List Bool) (ctBound : ℕ → ℕ → ℕ) (n : ℕ)
    (hCorr : mainAEAD.Correct) (hPos : 1 ≤ lenBits n)
    (hmsgLen : lenBits n ≤ (msg n).length)
    (hmsgV : mainValidMsg ((msg n).drop (lenBits n)) = true)
    (hnonceV : validNonce (nonce n) = true)
    (hctLen : ∀ k ∈ (ProbComp.eval (sampleDualKey sampleMainKey n)).support,
      ((sshUnauthLengthCipher (lenBits n) hdrPRF mainAEAD).encrypt k (msg n) [] (nonce n)).length ≤
        ctBound n (msg n).length) :
    Game.succProbability
        (ProbComp.eval ((sshUnauthLengthCipher (lenBits n) hdrPRF mainAEAD).ciGame
          (sampleDualKey sampleMainKey n) (sshLHValidMsg (lenBits n) mainValidMsg) validNonce
          (unauthLengthFlipForger msg nonce ctBound n []))) = 1 := by
  have heval : ProbComp.eval ((sshUnauthLengthCipher (lenBits n) hdrPRF mainAEAD).ciGame
      (sampleDualKey sampleMainKey n) (sshLHValidMsg (lenBits n) mainValidMsg) validNonce
      (unauthLengthFlipForger msg nonce ctBound n [])) = PMF.pure true := by
    rw [ciGame, eval_intCtxtExperiment]
    refine Probability.PMF.bind_eq_pure_of_forall_mem_support fun k hk => ?_
    rw [encQueryCodec.runWith_adapt]
    set ct := (sshUnauthLengthCipher (lenBits n) hdrPRF mainAEAD).encrypt k (msg n) [] (nonce n)
    have hqDec : encQueryCodec.decodeQuery ((), delimit (msg n) ++ delimit [] ++ nonce n) =
        some ⟨msg n, [], nonce n⟩ := by
      rw [← encEncQuery_word_eq]
      exact decodeEncQuery_encEncQuery _
    have htake : List.take (ctBound n (msg n).length + 1) (encSilentOption encBits (some ct)) =
        encSilentOption encBits (some ct) :=
      take_encSilentOption_some_of_le (hctLen k hk)
    have hdecCt : (Decoder.option Decoder.bits).decode (encSilentOption encBits (some ct)) =
        some ct := (Decoder.option Decoder.bits).decode_enc _
    have hencLen : (xorMask (lenBits n) ((msg n).take (lenBits n))
        (hdrPRF (undelimit k) (nonce n))).length = lenBits n :=
      length_xorMask (by simp only [List.length_take]; omega)
    have hctGe : lenBits n ≤ ct.length := by
      simp only [ct, sshUnauthLengthCipher, List.length_append, hencLen]
      omega
    have hflipNe : flipFirstBit ct ≠ ct := flipFirstBit_ne_self (le_trans hPos hctGe)
    have hdropFlip : (flipFirstBit ct).drop (lenBits n) =
        mainAEAD.encrypt (dropDelimited k) ((msg n).drop (lenBits n)) [] (nonce n) := by
      rw [drop_flipFirstBit hPos]
      simp only [ct, sshUnauthLengthCipher, List.drop_left' hencLen]
    have hdecFlip : ((sshUnauthLengthCipher (lenBits n) hdrPRF mainAEAD).decrypt k
        (flipFirstBit ct) [] (nonce n)).isSome = true := by
      have hnotLt : ¬ (flipFirstBit ct).length < lenBits n := by
        rw [length_flipFirstBit]
        omega
      simp only [sshUnauthLengthCipher, hnotLt, ↓reduceIte, hdropFlip]
      rw [hCorr]
      rfl
    simp only [unauthLengthFlipForger, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_map, ProbOracleComp.runWith_query, runWith_norm]
    rw [encQueryCodec.functionOracle_stateT_of_some _ hqDec]
    simp only [intCtxtOracle]
    split_ifs with hif
    · simp only [pmf_norm, encQueryCodec, Prod.map_apply, id_eq, htake, hdecCt, Option.map_some,
        mkFlippedForgery, intCtxtWins_some, hnonceV, hdecFlip, List.mem_singleton, Forgery.mk.injEq,
        hflipNe, false_and, not_false_eq_true, decide_true, Bool.and_self, ct]
    · exact absurd (by simp [sshLHValidMsg, hmsgLen, hmsgV, hnonceV]) hif
  rw [heval]
  exact Game.succProbability_pure_true

/-- **Defensive counterexample (`¬ CiphertextIntegrity` without length authentication)**:
if `encLen` is omitted from `mainAEAD`'s associated data (`sshUnauthLengthCipher`), no
`NonceCipher.Correct` payload cipher achieves `NonceCipher.CiphertextIntegrity` whenever
`1 ≤ lenBits n` and there exist polynomial-time valid `(msg, nonce)` schedules. -/
theorem not_ciphertextIntegrity_unauthenticatedLength {lenBits : ℕ → ℕ}
    {hdrPRF : List Bool → List Bool → List Bool}
    {mainAEAD : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleMainKey : ℕ → ProbComp (List Bool)}
    {mainValidMsg validNonce : ℕ → List Bool → Bool}
    {msg nonce : ℕ → List Bool} {ctBound : ℕ → ℕ → ℕ}
    (hCorr : ∀ n, (mainAEAD n).Correct) (hPos : ∀ n, 1 ≤ lenBits n)
    (hmsgP : ComputableInPolyTime msg encUnary encBits)
    (hnonceP : ComputableInPolyTime nonce encUnary encBits)
    (hctBoundP : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hmsgLen : ∀ n, lenBits n ≤ (msg n).length)
    (hmsgV : ∀ n, mainValidMsg n ((msg n).drop (lenBits n)) = true)
    (hnonceV : ∀ n, validNonce n (nonce n) = true)
    (hctLen : ∀ n, ∀ k ∈ (ProbComp.eval (sampleDualKey sampleMainKey n)).support,
      ((sshUnauthLengthCipher (lenBits n) hdrPRF (mainAEAD n)).encrypt k (msg n) []
        (nonce n)).length ≤ ctBound n (msg n).length) :
    ¬ CiphertextIntegrity
      (fun n => sshUnauthLengthCipher (lenBits n) hdrPRF (mainAEAD n))
      (sampleDualKey sampleMainKey)
      (fun n => sshLHValidMsg (lenBits n) (mainValidMsg n))
      validNonce := by
  intro hCI
  have hNeg := hCI.negligible
    (unauthLengthFlipForger msg nonce ctBound)
    (isOraclePPT_unauthLengthFlipForger hmsgP hnonceP hctBoundP)
  refine not_negligible_const (one_ne_zero : (1 : ℝ≥0) ≠ 0) (hNeg.congr fun n => ?_)
  exact succProbability_ciGame_unauthLength_eq_one lenBits hdrPRF (mainAEAD n) sampleMainKey
    (mainValidMsg n) (validNonce n) msg nonce ctBound n (hCorr n) (hPos n) (hmsgLen n)
    (hmsgV n) (hnonceV n) (hctLen n)

end Cslib.Crypto.Protocols.SSH
