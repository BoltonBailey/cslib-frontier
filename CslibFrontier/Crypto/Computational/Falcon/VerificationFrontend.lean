/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Falcon.Verification
public import CslibFrontier.Crypto.Primitives.ByteString

/-!
# Falcon v1.2 encoded verification frontend

This module formalizes the byte-level frontend used by the NIST API of the NIST-selected Falcon
Round 3 submission, version 1.2 ([Falcon2020], Sections 3.7, 3.10 and 3.11). It decodes the
public key from its `0000nnnn` header and big-endian 14-bit `modq_decode` payload; parses the
two-byte big-endian signature length, 40-byte salt, message and nonce-less signature; decodes the
canonical compressed second signature polynomial; maps a supplied SHAKE-256 output prefix to a
ring point by Algorithm 3's big-endian rejection rule; and then calls the algebraic verifier in
`Cslib.Crypto.Falcon.verify`.

The pinned dependencies do not contain a SHAKE-256 implementation. Accordingly,
`verifyNistWithXof` and `verifyNistWithEncodedKey` take a function supplying an output prefix and
pass it exactly the parsed `salt ++ message`. This exposes the interoperability boundary but does
not implement or assume the cryptographic properties of SHAKE-256. The module is sourced to Falcon
v1.2 and does not claim agreement with the still-developing FN-DSA / FIPS 206 standard.

## Main definitions

* `Cslib.Crypto.Falcon.ByteString`: bytes represented as values in `Fin 256`.
* `Cslib.Crypto.Falcon.decodeModqCoefficients`, `Cslib.Crypto.Falcon.decodePublicKey`: canonical
  public-key decoding matching Section 3.11.4 and `codec.c::modq_decode`.
* `Cslib.Crypto.Falcon.decompressCoefficients`, `Cslib.Crypto.Falcon.decompress`: canonical
  compressed-polynomial decoding for the variable-length NIST signature.
* `Cslib.Crypto.Falcon.NistSignedMessage`,
  `Cslib.Crypto.Falcon.parseNistSignedMessage`: the NIST signed-message layout and parser.
* `Cslib.Crypto.Falcon.hashToPointCoefficients`,
  `Cslib.Crypto.Falcon.hashToPointPrefix`: Algorithm 3 applied to a finite XOF output prefix.
* `Cslib.Crypto.Falcon.verifyNistWithXof`, `Cslib.Crypto.Falcon.verifyNistWithEncodedKey`: the
  encoded frontend connected to the algebraic verifier, with polynomial or encoded public key.

## Main results

* `Cslib.Crypto.Falcon.decodeModqCoefficients_spec`: valid payloads have exact length `⌈14n / 8⌉`
  and yield `n` coefficients strictly below `12289`.
* `Cslib.Crypto.Falcon.decodeModqCoefficients_injective`: canonicality of `modq_decode`.
* `Cslib.Crypto.Falcon.decodePublicKey_spec`: valid public keys enforce `P.q = 12289`, exact
  length `1 + ⌈14n / 8⌉`, header `0000nnnn` matching `P.n = 2^nnnn`, and exact coefficient values.
* `Cslib.Crypto.Falcon.decodePublicKey_injective`: canonicality of Falcon v1.2 public keys.

## References

* [Falcon team, *Falcon: Fast-Fourier Lattice-Based Compact Signatures over NTRU*, Round 3
  submission, version 1.2][Falcon2020], Algorithms 3, 16 and 18 and Sections 3.11.1, 3.11.4 and
  3.11.6.
* Pinned [Falcon2020] archive,
  `Reference_Implementation/falcon512/falcon512int/codec.c::modq_decode` (lines 76--113) and
  `Reference_Implementation/falcon512/falcon512int/nist.c::crypto_sign_open` (lines 211--220).
-/

public section

namespace Cslib.Crypto.Falcon

/-- A byte string, with each byte intrinsically restricted to the range `0,...,255`. -/
abbrev ByteString := List Cslib.Crypto.Byte

/-- Decode exactly `n` compressed Falcon coefficients from a byte string.

This is [Falcon2020], Algorithm 18, specialized to the variable-length NIST signature from
Section 3.11.6 and the submission's reference `comp_decode`: the sign and seven low magnitude
bits precede a unary high part, magnitudes above `2047` and negative zero are rejected, all unused
bits in the last byte must be zero, and a redundant whole zero byte is rejected. -/
@[expose] def decompressCoefficients (n : ℕ) (encoded : ByteString) : Option (List ℤ) := do
  let bitsToNat (bits : List Bool) : ℕ :=
    bits.foldl (fun acc b => 2 * acc + b.toNat) 0
  /- Decode the unary high magnitude, allowing at most fifteen zero bits. -/
  let rec decodeHigh : ℕ → List Bool → Option (ℕ × List Bool)
    | _, [] => none
    | _, true :: rest => some (0, rest)
    | 0, false :: _ => none
    | maxZeros + 1, false :: rest => do
        let (k, tail) ← decodeHigh maxZeros rest
        return (k + 1, tail)
  let decodeCoefficient (bits : List Bool) : Option (ℤ × List Bool) := do
    if bits.length < 8 then
      none
    else
      let sign := bits.headD false
      let low := bitsToNat ((bits.take 8).drop 1)
      let (high, tail) ← decodeHigh 15 (bits.drop 8)
      let magnitude := low + 128 * high
      if sign && magnitude = 0 then
        none
      else if sign then
        some (-(magnitude : ℤ), tail)
      else
        some ((magnitude : ℤ), tail)
  /- Decode the requested coefficient count while preserving the unused suffix. -/
  let rec decodeCoefficients : ℕ → List Bool → Option (List ℤ × List Bool)
    | 0, bits => some ([], bits)
    | count + 1, bits => do
        let (x, rest) ← decodeCoefficient bits
        let (xs, tail) ← decodeCoefficients count rest
        return (x :: xs, tail)
  let (coefficients, unused) ← decodeCoefficients n (bytesToBitsBE encoded)
  if unused.length < 8 && unused.all (fun b => !b) then
    some coefficients
  else
    none

attribute [nolint docBlame]
  decompressCoefficients.decodeHigh decompressCoefficients.decodeCoefficients

/-- Decode the compressed second signature polynomial for parameters `P`. -/
@[expose] def decompress (P : VerificationParams)
    (encoded : ByteString) : Option (IntegerPolynomial P) := do
  let coefficients ← decompressCoefficients P.n encoded
  return fun i => coefficients.getD i.val 0

/-- A successfully parsed Falcon v1.2 NIST signed message. The parser guarantees that `salt` has
40 bytes and that `second` came from the final nonce-less signature after its degree header was
checked. -/
structure NistSignedMessage (P : VerificationParams) where
  /-- The 40-byte random salt called `nonce` by the NIST API wrapper. -/
  salt : ByteString
  /-- The message bytes between the salt and the trailing signature. -/
  message : ByteString
  /-- The canonically decompressed second signature polynomial. -/
  second : IntegerPolynomial P

/-- The exact input injected into SHAKE-256 by Falcon verification: the 40-byte salt followed by
the message. -/
@[expose] def NistSignedMessage.hashInput {P : VerificationParams}
    (signed : NistSignedMessage P) : ByteString :=
  signed.salt ++ signed.message

/-- Parse [Falcon2020], Section 3.11.6's NIST API signed-message aggregate.

The first two bytes give the trailing signature length in big-endian order. They are followed by
the 40-byte salt, the message, and a signature whose header is `0010nnnn`; the low nibble is
accepted exactly when `P.n = 2^nnnn`. The remaining signature bytes are decoded canonically by
`decompress`. -/
@[expose] def parseNistSignedMessage (P : VerificationParams)
    (signedMessage : ByteString) : Option (NistSignedMessage P) :=
  match signedMessage with
  | lengthHigh :: lengthLow :: rest =>
      if rest.length < 40 then
        none
      else
        let signatureLength := 256 * lengthHigh.val + lengthLow.val
        let afterSalt := rest.drop 40
        if afterSalt.length < signatureLength then
          none
        else
          let messageLength := afterSalt.length - signatureLength
          let signature := afterSalt.drop messageLength
          match signature with
          | [] => none
          | header :: encoded =>
              if 33 ≤ header.val && header.val ≤ 42 &&
                  2 ^ (header.val - 32) = P.n then
                match decompress P encoded with
                | none => none
                | some second => some {
                    salt := rest.take 40
                    message := afterSalt.take messageLength
                    second := second
                  }
              else
                none
  | _ => none

/-- Apply [Falcon2020], Algorithm 3's rejection rule to a finite SHAKE-256 output prefix.

Success returns the first `n` accepted coefficients. Each consecutive byte pair is interpreted
big-endian as `t`; values below `⌊2^16 / q⌋ q` contribute `t mod q` and the others are discarded.
The result is `none` when `q` is outside the source range, `n = 0`, or the prefix has too few
accepted pairs. -/
@[expose] def hashToPointCoefficients (q n : ℕ) (xofOutput : ByteString) : Option (List ℕ) :=
  /- Parse consecutive byte pairs as big-endian 16-bit words. -/
  let rec xofWords : ByteString → List ℕ
    | high :: low :: rest => (256 * high.val + low.val) :: xofWords rest
    | _ => []
  if 0 < q && q ≤ 2 ^ 16 && 0 < n then
    let threshold := (2 ^ 16 / q) * q
    let accepted := (xofWords xofOutput).filter (fun t => t < threshold) |>.map (· % q)
    if n ≤ accepted.length then some (accepted.take n) else none
  else
    none

attribute [nolint docBlame] hashToPointCoefficients.xofWords

/-- Interpret enough accepted coefficients from a finite XOF output prefix as the Falcon hash
point in `ℤ_q[x]/(x^n + 1)`. -/
@[expose] def hashToPointPrefix (P : VerificationParams)
    (xofOutput : ByteString) : Option (Polynomial P) := do
  let coefficients ← hashToPointCoefficients P.q P.n xofOutput
  return Negacyclic.ofCoeffs fun i => coefficients.getD i.val 0

/-- Run the Falcon v1.2 NIST encoded verification frontend with an explicit XOF-prefix supplier.

On a successfully parsed aggregate, `xof` is called on exactly `salt ++ message`; its output is
processed by Algorithm 3 and the result and decoded `s₂` are passed to `verify`. Malformed input
or an insufficient XOF prefix is rejected. Instantiating `xof` with a correct SHAKE-256
implementation is a separate obligation. -/
@[expose] def verifyNistWithXof (P : VerificationParams) (xof : ByteString → ByteString)
    (h : Polynomial P) (signedMessage : ByteString) : Bool :=
  match parseNistSignedMessage P signedMessage with
  | none => false
  | some signed =>
      match hashToPointPrefix P (xof signed.hashInput) with
      | none => false
      | some c => verify P h c signed.second

/-- Decode `n` unsigned big-endian 14-bit coefficients below `q = 12289` from a byte string.

This is [Falcon2020], Section 3.11.4 and `codec.c::modq_decode` (lines 76--113), specialized to
the exact payload length `⌈14n / 8⌉` required by `nist.c::crypto_sign_open` (lines 217--220). Each
consecutive 14-bit MSB-first chunk must be strictly below `12289`, and any unused trailing bits in
the final byte must be zero. -/
@[expose] def decodeModqCoefficients (n : ℕ) (encoded : ByteString) : Option (List ℕ) :=
  if encoded.length = (14 * n + 7) / 8 then
    let rec decodeChunks : ℕ → List Bool → Option (List ℕ × List Bool)
      | 0, bits => some ([], bits)
      | count + 1, bits =>
          let chunk := bits.take 14
          if chunk.length = 14 then
            let coeff := Cslib.BitString.binaryValue chunk
            if coeff < 12289 then
              match decodeChunks count (bits.drop 14) with
              | none => none
              | some (coeffs, tail) => some (coeff :: coeffs, tail)
            else
              none
          else
            none
    match decodeChunks n (bytesToBitsBE encoded) with
    | none => none
    | some (coeffs, unused) =>
        if unused.all (fun b => !b) then some coeffs else none
  else
    none

attribute [nolint docBlame] decodeModqCoefficients.decodeChunks

/-- Decode a Falcon v1.2 public key from its NIST byte representation ([Falcon2020],
Section 3.11.4 and `nist.c::crypto_sign_open`, lines 211--220).

Requires modulus `P.q = 12289`, header byte `0000nnnn` with `1 ≤ nnnn ≤ 10` and `P.n = 2 ^ nnnn`,
and payload decoding via `decodeModqCoefficients` (exact length `⌈14n / 8⌉`, every 14-bit
coefficient below `12289`, and zero unused trailing bits). Returns the existing `Polynomial P`
representation. -/
@[expose] def decodePublicKey (P : VerificationParams)
    (encoded : ByteString) : Option (Polynomial P) :=
  if P.q = 12289 then
    match encoded with
    | [] => none
    | header :: payload =>
        if 1 ≤ header.val && header.val ≤ 10 && 2 ^ header.val = P.n then
          match decodeModqCoefficients P.n payload with
          | none => none
          | some coeffs =>
              some (Negacyclic.ofCoeffs fun i => (coeffs.getD i.val 0 : ZMod P.q))
        else
          none
  else
    none

/-- Decode a Falcon v1.2 public key and run `verifyNistWithXof` unchanged on the resulting
polynomial. Malformed public keys are rejected before invoking `verifyNistWithXof`. -/
@[expose] def verifyNistWithEncodedKey (P : VerificationParams) (xof : ByteString → ByteString)
    (publicKey signedMessage : ByteString) : Bool :=
  match decodePublicKey P publicKey with
  | none => false
  | some h => verifyNistWithXof P xof h signedMessage

private theorem decodeChunks_spec :
    ∀ (count : ℕ) {bits : List Bool} {coeffs : List ℕ} {tail : List Bool},
      decodeModqCoefficients.decodeChunks count bits = some (coeffs, tail) →
      coeffs.length = count ∧
        bits.length = 14 * count + tail.length ∧
        ∀ c ∈ coeffs, c < 12289
  | 0, bits, coeffs, tail, h => by
      simp only [decodeModqCoefficients.decodeChunks, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp
  | count + 1, bits, coeffs, tail, h => by
      unfold decodeModqCoefficients.decodeChunks at h
      dsimp only at h
      split_ifs at h with hlen hlt
      · cases hrec : decodeModqCoefficients.decodeChunks count (bits.drop 14) with
        | none => simp [hrec] at h
        | some p =>
            rcases p with ⟨restCoeffs, restTail⟩
            simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            have ih := decodeChunks_spec count hrec
            have h14 : 14 ≤ bits.length := by
              rw [List.length_take] at hlen
              omega
            refine ⟨by simp [ih.1], ?_, ?_⟩
            · have hdrop : (bits.drop 14).length = bits.length - 14 := List.length_drop
              omega
            · intro c hc
              rcases List.mem_cons.mp hc with rfl | hmem
              · exact hlt
              · exact ih.2.2 c hmem

private theorem decodeChunks_injective :
    ∀ (count : ℕ) {bits₁ bits₂ : List Bool} {coeffs : List ℕ} {tail : List Bool},
      decodeModqCoefficients.decodeChunks count bits₁ = some (coeffs, tail) →
      decodeModqCoefficients.decodeChunks count bits₂ = some (coeffs, tail) →
      bits₁ = bits₂
  | 0, bits₁, bits₂, coeffs, tail, h₁, h₂ => by
      simp only [decodeModqCoefficients.decodeChunks, Option.some.injEq, Prod.mk.injEq] at h₁ h₂
      exact h₁.2.trans h₂.2.symm
  | count + 1, bits₁, bits₂, coeffs, tail, h₁, h₂ => by
      unfold decodeModqCoefficients.decodeChunks at h₁ h₂
      dsimp only at h₁ h₂
      split_ifs at h₁ with hlen₁ hlt₁
      split_ifs at h₂ with hlen₂ hlt₂
      cases hrec₁ : decodeModqCoefficients.decodeChunks count (bits₁.drop 14) with
      | none => simp [hrec₁] at h₁
      | some p₁ =>
          rcases p₁ with ⟨cs₁, t₁⟩
          simp only [hrec₁, Option.some.injEq, Prod.mk.injEq] at h₁
          cases hrec₂ : decodeModqCoefficients.decodeChunks count (bits₂.drop 14) with
          | none => simp [hrec₂] at h₂
          | some p₂ =>
              rcases p₂ with ⟨cs₂, t₂⟩
              simp only [hrec₂, Option.some.injEq, Prod.mk.injEq] at h₂
              have hcons : Cslib.BitString.binaryValue (bits₁.take 14) :: cs₁ =
                  Cslib.BitString.binaryValue (bits₂.take 14) :: cs₂ :=
                h₁.1.trans h₂.1.symm
              rcases List.cons.inj hcons with ⟨hval, rfl⟩
              have ht : t₁ = t₂ := h₁.2.trans h₂.2.symm
              subst ht
              have hchunk : bits₁.take 14 = bits₂.take 14 :=
                Cslib.BitString.binaryValue_injective_of_length_eq (hlen₁.trans hlen₂.symm) hval
              have hdrop : bits₁.drop 14 = bits₂.drop 14 :=
                decodeChunks_injective count hrec₁ hrec₂
              rw [← List.take_append_drop 14 bits₁, ← List.take_append_drop 14 bits₂,
                hchunk, hdrop]

private theorem eq_replicate_false_of_all_not {bits : List Bool}
    (h : bits.all (fun b => !b) = true) : bits = List.replicate bits.length false := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
      simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at h
      rcases h with ⟨rfl, hrest⟩
      simpa only [List.length_cons, List.replicate_succ, List.cons.injEq, true_and] using ih hrest

/-- A valid `modq_decode` payload has exact byte length `⌈14n / 8⌉` and yields `n` coefficients
strictly below `12289`. -/
theorem decodeModqCoefficients_spec {n : ℕ} {encoded : ByteString} {coeffs : List ℕ}
    (h : decodeModqCoefficients n encoded = some coeffs) :
    encoded.length = (14 * n + 7) / 8 ∧ coeffs.length = n ∧ ∀ c ∈ coeffs, c < 12289 := by
  unfold decodeModqCoefficients at h
  split_ifs at h with hlen
  cases hdec : decodeModqCoefficients.decodeChunks n (bytesToBitsBE encoded) with
  | none => simp [hdec] at h
  | some p =>
      rcases p with ⟨cs, unused⟩
      simp only [hdec] at h
      split_ifs at h with hall
      simp only [Option.some.injEq] at h
      subst h
      have hspec := decodeChunks_spec n hdec
      exact ⟨hlen, hspec.1, hspec.2.2⟩

/-- **Canonicality of `modq_decode`.** Distinct valid byte payloads cannot decode to the same
coefficient list, because every 14-bit chunk is fixed-width big-endian and all unused trailing
bits are forced to zero. -/
theorem decodeModqCoefficients_injective {n : ℕ} {bytes₁ bytes₂ : ByteString}
    {coeffs : List ℕ}
    (h₁ : decodeModqCoefficients n bytes₁ = some coeffs)
    (h₂ : decodeModqCoefficients n bytes₂ = some coeffs) :
    bytes₁ = bytes₂ := by
  unfold decodeModqCoefficients at h₁ h₂
  split_ifs at h₁ with hlen₁
  split_ifs at h₂ with hlen₂
  cases hdec₁ : decodeModqCoefficients.decodeChunks n (bytesToBitsBE bytes₁) with
  | none => simp [hdec₁] at h₁
  | some p₁ =>
      rcases p₁ with ⟨cs₁, unused₁⟩
      simp only [hdec₁] at h₁
      split_ifs at h₁ with hall₁
      simp only [Option.some.injEq] at h₁
      subst h₁
      cases hdec₂ : decodeModqCoefficients.decodeChunks n (bytesToBitsBE bytes₂) with
      | none => simp [hdec₂] at h₂
      | some p₂ =>
          rcases p₂ with ⟨cs₂, unused₂⟩
          simp only [hdec₂] at h₂
          split_ifs at h₂ with hall₂
          simp only [Option.some.injEq] at h₂
          subst h₂
          have hspec₁ := decodeChunks_spec n hdec₁
          have hspec₂ := decodeChunks_spec n hdec₂
          have hunusedLen : unused₁.length = unused₂.length := by
            have hb₁ : (bytesToBitsBE bytes₁).length = 8 * bytes₁.length := length_bytesToBitsBE _
            have hb₂ : (bytesToBitsBE bytes₂).length = 8 * bytes₂.length := length_bytesToBitsBE _
            omega
          have hunused : unused₁ = unused₂ := by
            rw [eq_replicate_false_of_all_not hall₁, eq_replicate_false_of_all_not hall₂,
              hunusedLen]
          subst hunused
          exact bytesToBitsBE_injective (decodeChunks_injective n hdec₁ hdec₂)

/-- A valid encoded Falcon v1.2 public key requires `P.q = 12289`, has exact byte length
`1 + ⌈14n / 8⌉`, starts with a header byte `ℓ ∈ [1, 10]` satisfying `2 ^ ℓ = P.n`, and decodes to
`Polynomial P` with coefficient values matching `decodeModqCoefficients`. -/
theorem decodePublicKey_spec {P : VerificationParams} {encoded : ByteString}
    {h : Polynomial P} (hdec : decodePublicKey P encoded = some h) :
    P.q = 12289 ∧
      encoded.length = 1 + (14 * P.n + 7) / 8 ∧
      ∃ (header : Cslib.Crypto.Byte) (payload : ByteString) (coeffs : List ℕ),
        encoded = header :: payload ∧
        1 ≤ header.val ∧ header.val ≤ 10 ∧ 2 ^ header.val = P.n ∧
        decodeModqCoefficients P.n payload = some coeffs ∧
        ∀ i : Fin P.n, (h.coeffs i).val = coeffs.getD i.val 0 := by
  unfold decodePublicKey at hdec
  split_ifs at hdec with hq
  cases encoded with
  | nil => simp at hdec
  | cons header payload =>
      dsimp only at hdec
      split_ifs at hdec with hhdr
      cases hmodq : decodeModqCoefficients P.n payload with
      | none => simp [hmodq] at hdec
      | some coeffs =>
          simp only [hmodq, Option.some.injEq] at hdec
          subst hdec
          have hspec := decodeModqCoefficients_spec hmodq
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hhdr
          refine ⟨hq, ?_, header, payload, coeffs, rfl, hhdr.1.1, hhdr.1.2, hhdr.2, hmodq, ?_⟩
          · simp only [List.length_cons, hspec.1]
            omega
          · intro i
            have hi : i.val < coeffs.length := by
              rw [hspec.2.1]
              exact i.isLt
            have hlt : coeffs.getD i.val 0 < P.q := by
              rw [hq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
              exact hspec.2.2 _ (List.getElem_mem hi)
            change ((coeffs.getD i.val 0 : ZMod P.q)).val = coeffs.getD i.val 0
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

/-- **Canonicality of Falcon v1.2 public keys.** Distinct valid public-key byte strings cannot
decode to the same polynomial `h ∈ ℤ_q[x]/(x^n + 1)`. -/
theorem decodePublicKey_injective {P : VerificationParams} {pk₁ pk₂ : ByteString}
    {h : Polynomial P}
    (h₁ : decodePublicKey P pk₁ = some h)
    (h₂ : decodePublicKey P pk₂ = some h) :
    pk₁ = pk₂ := by
  rcases (decodePublicKey_spec h₁).2.2 with
    ⟨hdr₁, pay₁, cs₁, rfl, _, _, hpow₁, hmodq₁, hcoeff₁⟩
  rcases (decodePublicKey_spec h₂).2.2 with
    ⟨hdr₂, pay₂, cs₂, rfl, _, _, hpow₂, hmodq₂, hcoeff₂⟩
  have hhdr : hdr₁ = hdr₂ := by
    apply Fin.ext
    exact Nat.pow_right_injective (by decide : 1 < 2) (hpow₁.trans hpow₂.symm)
  have hlen₁ : cs₁.length = P.n := (decodeModqCoefficients_spec hmodq₁).2.1
  have hlen₂ : cs₂.length = P.n := (decodeModqCoefficients_spec hmodq₂).2.1
  have hcs : cs₁ = cs₂ := by
    apply List.ext_getElem (hlen₁.trans hlen₂.symm)
    intro i hi₁ hi₂
    have hi : i < P.n := hlen₁ ▸ hi₁
    have hc₁ := hcoeff₁ ⟨i, hi⟩
    have hc₂ := hcoeff₂ ⟨i, hi⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁, Option.getD_some] at hc₁
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂, Option.getD_some] at hc₂
    exact hc₁.symm.trans hc₂
  subst hcs
  rw [hhdr, decodeModqCoefficients_injective hmodq₁ hmodq₂]

/-- Encoded-key verification accepts exactly when public-key decoding succeeds and
`verifyNistWithXof` accepts for the decoded polynomial. -/
theorem verifyNistWithEncodedKey_eq_true_iff (P : VerificationParams)
    (xof : ByteString → ByteString) (publicKey signedMessage : ByteString) :
    verifyNistWithEncodedKey P xof publicKey signedMessage = true ↔
      ∃ h, decodePublicKey P publicKey = some h ∧
        verifyNistWithXof P xof h signedMessage = true := by
  unfold verifyNistWithEncodedKey
  cases hdec : decodePublicKey P publicKey with
  | none => simp
  | some h => simp

end Cslib.Crypto.Falcon
