/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Partial
public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
public import CslibFrontier.Crypto.Protocols.OHTTP.Chunked
public import CslibFrontier.Languages.Probabilistic.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString.BinaryWord
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Commands
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Computability.Probabilistic.Oracle.SubstitutionGrowth
import CslibFrontier.Languages.Probabilistic.Oracle.CodecState
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Tactic.EncLen
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases

/-!
# Chunked Oblivious HTTP: Word-Level Framing and Single-Stream AEAD-Layer CPA

This module formalizes word-level counter-XOR nonce & finality-AAD framing and asymptotic
single-stream AEAD-layer confidentiality (`OAE2`-style, after Hoang-Reyhanitabar-Rogaway-Vizár,
CRYPTO 2015, and T. Pauly and M. Thomson, `draft-ietf-ohai-chunked-ohttp`, locators not verified)
directly from `NonceCipher.INDCPAAD` ([BonehShoup2023], Section 9.5). Single-stream finalized
ciphertext integrity, prefix/final-chunk truncation immunity, combined `NonceCipher.AEAD` security,
and the word-level truncation counterexample live in
`CslibFrontier.Crypto.Protocols.OHTTP.ChunkedSecurity`.

## Scope and model boundaries

`ohttpChunkedCPAGame` and `ohttpChunkedCPA_indistinguishable_of_indcpaAD` model the **AEAD layer
of a single Chunked OHTTP message stream**, not full HRRV15 OAE2 or full Chunked OHTTP:

1. **AEAD-layer only:** omits the Chunked OHTTP HPKE/KEM/KDF/header/response-key derivation layer
   (which is formalized at the specification level in
   `CslibFrontier.Crypto.Protocols.OHTTP.Chunked`).
2. **Single-stream with secret uniform `baseNonce`:** samples a single secret uniform `nonceLen`-bit
   `baseNonce` (not an adversary-chosen public nonce and not multi-stream).
3. **Left-or-right `IND-CPA` (not `IND$`):** distinguishes encryption of `msg₀` vs `msg₁`, rather
   than real ciphertexts vs uniform random bits, with no decryption oracle and no caller-supplied
   per-chunk AD (only `[]` vs `"final"`).

## Main definitions

* `Cslib.Crypto.Protocols.OHTTP.chunkNonceWord`,
  `Cslib.Crypto.Protocols.OHTTP.chunkAADWord`: word-level Chunked OHTTP counter-XOR nonce and
  finality AAD.
* `Cslib.Crypto.Protocols.OHTTP.OHTTPChunkCPAQuery`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkCPACodec`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedCPAGame`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedCPARed`: word-level single-stream AEAD-layer CPA game
  and explicit reduction to `NonceCipher.INDCPAAD`.

## Main results

* `Cslib.Crypto.Protocols.OHTTP.chunkNonceWord_injective`,
  `Cslib.Crypto.Protocols.OHTTP.chunkAADWord_injective`,
  `Cslib.Crypto.Protocols.OHTTP.chunkNonceWord_bytesToBitsBE`: word-level nonce/AAD injectivity
  and exact bit-level agreement with byte-level `chunkNonceTotal`.
* `Cslib.Crypto.Protocols.OHTTP.computableInPolyTime_chunkAADWord`,
  `Cslib.Crypto.Protocols.OHTTP.computableInPolyTime_chunkNonceWord`: polynomial-time computability
  of the word-level Chunked OHTTP AAD and counter-XOR nonce schedules.
* `Cslib.Crypto.Protocols.OHTTP.isOraclePPT_ohttpChunkedCPARed`,
  `Cslib.Crypto.Protocols.OHTTP.eval_ohttpChunkedCPAGame_eq_cpa`,
  `Cslib.Crypto.Protocols.OHTTP.ohttpChunkedCPA_indistinguishable_of_indcpaAD`: single-stream
  AEAD-layer left-or-right CPA confidentiality from `NonceCipher.INDCPAAD`.

## References

* T. Pauly and M. Thomson, *Chunked Oblivious HTTP Messages*, IETF Internet-Draft
  `draft-ietf-ohai-chunked-ohttp` (locator not verified).
* V. T. Hoang, R. Reyhanitabar, P. Rogaway, and D. Vizár, *Online Authenticated-Encryption and its
  Nonce-Reuse Misuse-Resistance*, CRYPTO 2015 (OAE2-style streaming framing; locator not verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Section 9.5 (Definitions 9.7–9.9, printed pp. 378–379).
-/

public section

namespace Cslib.Crypto.Protocols.OHTTP

open Cslib Cslib.Crypto Cslib.Crypto.NonceCipher Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### 1. Word-level Chunked OHTTP counter-XOR nonces and finality AAD -/

/-- Word-level Chunked OHTTP per-chunk nonce `baseNonce ⊕ binaryWord w i`, computing the `w`-bit
big-endian counter-XOR schedule (`draft-ietf-ohai-chunked-ohttp`, locator not verified). -/
@[expose] def chunkNonceWord (w : ℕ) (baseNonce : List Bool) (i : ℕ) : List Bool :=
  List.zipWith Bool.xor baseNonce (BitString.binaryWord w i)

/-- Word-level Chunked OHTTP per-chunk AAD (`draft-ietf-ohai-chunked-ohttp`, locator not verified):
`[]` (`""`) for non-final chunks and `bytesToBitsBE chunkFinalAAD` (`"final"`, 40 bits) for the
final chunk. -/
@[expose] def chunkAADWord (isFinal : Bool) : List Bool :=
  if isFinal then bytesToBitsBE chunkFinalAAD else []

/-- Non-final word-level chunks use empty AAD `[]`. -/
@[simp, scoped grind =] theorem chunkAADWord_false : chunkAADWord false = [] := rfl

/-- Final word-level chunks use `bytesToBitsBE chunkFinalAAD`. -/
@[simp, scoped grind =] theorem chunkAADWord_true :
    chunkAADWord true = bytesToBitsBE chunkFinalAAD := rfl

/-- Word-level finality AAD has length at most `40` bits (`5` ASCII octets). -/
theorem length_chunkAADWord_le (isFinal : Bool) : (chunkAADWord isFinal).length ≤ 40 := by
  cases isFinal <;> decide

/-- Word-level finality AAD `chunkAADWord` is injective (`[] ≠ bytesToBitsBE "final"`). -/
theorem chunkAADWord_injective : Function.Injective chunkAADWord := by
  intro b₁ b₂ h
  cases b₁ <;> cases b₂
  · rfl
  · exact absurd (congrArg List.length h) (by decide)
  · exact absurd (congrArg List.length h) (by decide)
  · rfl

/-- In-range `chunkNonceWord w baseNonce i` has exact bit-length `w` whenever
`baseNonce.length = w` and `i < 2 ^ w`. -/
@[scoped grind =] theorem length_chunkNonceWord {w : ℕ} {baseNonce : List Bool} {i : ℕ}
    (hb : baseNonce.length = w) (hi : i < 2 ^ w) :
    (chunkNonceWord w baseNonce i).length = w := by
  simp [chunkNonceWord, hb, BitString.length_binaryWord hi]

/-- `chunkNonceWord w baseNonce i` never exceeds `baseNonce.length`. -/
theorem length_chunkNonceWord_le (w : ℕ) (baseNonce : List Bool) (i : ℕ) :
    (chunkNonceWord w baseNonce i).length ≤ baseNonce.length := by
  simp [chunkNonceWord]

/-- Strict injectivity of `chunkNonceWord` on `i < 2 ^ w` whenever `baseNonce.length = w`. -/
theorem chunkNonceWord_injective {w : ℕ} {baseNonce : List Bool} (hb : baseNonce.length = w)
    {i₁ i₂ : ℕ} (h₁ : i₁ < 2 ^ w) (h₂ : i₂ < 2 ^ w)
    (heq : chunkNonceWord w baseNonce i₁ = chunkNonceWord w baseNonce i₂) : i₁ = i₂ := by
  have hcancel := congrArg (List.zipWith Bool.xor baseNonce) heq
  dsimp only [chunkNonceWord] at hcancel
  rw [BitString.zipWith_xor_self_left baseNonce _ (hb.trans (BitString.length_binaryWord h₁).symm),
    BitString.zipWith_xor_self_left baseNonce _ (hb.trans (BitString.length_binaryWord h₂).symm)]
    at hcancel
  have hval := congrArg BitString.binaryValue hcancel
  simpa only [BitString.binaryValue_binaryWord] using hval

private theorem byteBitsBE_xorByte (a b : Byte) :
    byteBitsBE (xorByte a b) = List.zipWith Bool.xor (byteBitsBE a) (byteBitsBE b) := by
  have ha : (byteBitsBE a).length = 8 := BitString.length_binaryWord a.isLt
  have hb : (byteBitsBE b).length = 8 := BitString.length_binaryWord b.isLt
  have hab : (byteBitsBE (xorByte a b)).length = 8 := BitString.length_binaryWord (xorByte a b).isLt
  apply List.ext_getElem (by simp [ha, hb, hab])
  intro j hj _
  have hj8 : j < 8 := hab ▸ hj
  have hget (x : Byte) (hx : (byteBitsBE x).length = 8) :
      (byteBitsBE x)[j]'(hx.symm ▸ hj8) = x.val.testBit (7 - j) := by
    have hrev := BitString.binaryWord_reverse_eq_lowBits x.isLt
    have hidx : (byteBitsBE x).reverse[7 - j]'(by simp [hx]; omega) = x.val.testBit (7 - j) := by
      simp only [byteBitsBE, hrev, BitString.lowBits, List.getElem_map, List.getElem_range]
    rw [List.getElem_reverse] at hidx
    convert hidx using 2
    omega
  simp only [List.getElem_zipWith]
  rw [hget (xorByte a b) hab, hget a ha, hget b hb]
  exact Nat.testBit_xor a.val b.val (7 - j)

private theorem bytesToBitsBE_xorBytes (xs ys : List Byte) :
    bytesToBitsBE (xorBytes xs ys) =
      List.zipWith Bool.xor (bytesToBitsBE xs) (bytesToBitsBE ys) := by
  induction xs generalizing ys with
  | nil => simp [bytesToBitsBE]
  | cons x xs ih =>
    cases ys with
    | nil => simp [bytesToBitsBE]
    | cons y ys =>
      simp only [xorBytes_cons, bytesToBitsBE]
      rw [List.zipWith_append (by
        simp [byteBitsBE, BitString.length_binaryWord x.isLt, BitString.length_binaryWord y.isLt]),
        byteBitsBE_xorByte, ih]

/-- Exact bit-level bridge between `chunkNonceWord` and byte-level `chunkNonceTotal` from
`CslibFrontier.Crypto.Protocols.OHTTP.Chunked`. -/
theorem chunkNonceWord_bytesToBitsBE {nN : ℕ} {baseNonce : List Byte} {i : ℕ}
    (hi : i < 2 ^ (8 * nN)) :
    chunkNonceWord (8 * nN) (bytesToBitsBE baseNonce) i =
      bytesToBitsBE (chunkNonceTotal nN baseNonce i) := by
  have hi256 : i < 256 ^ nN := by
    simpa only [show (256 : ℕ) ^ nN = 2 ^ (8 * nN) by rw [Nat.pow_mul]] using hi
  have hi2osp : i2osp nN i = some (natToFixedBytesBE nN i).toList :=
    i2osp_eq_natToFixedBytesBE hi256
  simp only [chunkNonceWord, chunkNonceTotal, HPKE.computeNonce, hi2osp, Option.map_some,
    Option.getD_some, bytesToBitsBE_xorBytes, bytesToBitsBE_natToFixedBytesBE,
    Nat.mod_eq_of_lt hi]

/-! ### 2. Word-level Single-Stream AEAD-Layer CPA (`ohttpChunkedCPAGame`) -/

/-- A streaming Chunked OHTTP left-or-right challenge chunk query: candidate chunk plaintexts
`(msg₀, msg₁)` and finality flag `isFinal`. -/
structure OHTTPChunkCPAQuery where
  /-- Left candidate chunk plaintext. -/
  msg₀ : List Bool
  /-- Right candidate chunk plaintext. -/
  msg₁ : List Bool
  /-- Whether this chunk terminates the stream (`true` selects `"final"` AAD). -/
  isFinal : Bool
  deriving DecidableEq

/-- Canonical framed encoding and total decoder for `OHTTPChunkCPAQuery`. -/
dec_structure encOHTTPChunkCPAQuery decOHTTPChunkCPAQuery : OHTTPChunkCPAQuery where
  msg₀ : Decoder.bits, msg₁ : Decoder.bits, isFinal : Decoder.bool

/-- Strict partial decoder for `encOHTTPChunkCPAQuery` built via `PartialDecoder.ofDecoder`. -/
@[expose] def ohttpChunkCPAQueryDecoder : PartialDecoder encOHTTPChunkCPAQuery :=
  PartialDecoder.ofDecoder decOHTTPChunkCPAQuery

/-- Total decoder for `encOHTTPChunkCPAQuery`. -/
abbrev decodeOHTTPChunkCPAQuery (word : List Bool) : Option OHTTPChunkCPAQuery :=
  ohttpChunkCPAQueryDecoder.decode word

/-- `decodeOHTTPChunkCPAQuery word = some q` iff `encOHTTPChunkCPAQuery q = word`. -/
@[simp, scoped grind =] theorem decodeOHTTPChunkCPAQuery_eq_some_iff (word : List Bool)
    (q : OHTTPChunkCPAQuery) :
    decodeOHTTPChunkCPAQuery word = some q ↔ encOHTTPChunkCPAQuery q = word :=
  ohttpChunkCPAQueryDecoder.decode_eq_some_iff word q

/-- Canonical word codec for streaming Chunked OHTTP CPA queries. -/
@[expose] def ohttpChunkCPACodec :
    OracleCodec Unit OHTTPChunkCPAQuery (fun _ => Option (List Bool)) where
  encodeQuery q := ((), encOHTTPChunkCPAQuery q)
  decodeQuery req := decodeOHTTPChunkCPAQuery req.2
  decodeQuery_eq_some_iff := fun ⟨u, w⟩ q => by
    cases u
    simp [decodeOHTTPChunkCPAQuery_eq_some_iff]
  encodeReply _ := encSilentOption encBits

/-- Challenger state for the word-level streaming Chunked OHTTP CPA game. -/
structure OHTTPChunkCPAState where
  /-- Whether all chunk queries so far were admissible (pre-final, valid pair, in nonce range). -/
  ok : Bool
  /-- Next chunk sequence number `ctr`. -/
  ctr : ℕ
  /-- Whether a final chunk (`isFinal = true`) has already been encrypted. -/
  finished : Bool
  deriving DecidableEq

/-- Canonical encoding of `OHTTPChunkCPAState` (with unary chunk counter `ctr`). -/
enc_structure encOHTTPChunkCPAState : OHTTPChunkCPAState where
  ok : encBool, ctr : encUnary, finished : encBool

/-- Stateful left-or-right streaming encryption oracle for Chunked OHTTP. -/
@[expose] def ohttpChunkedCPAOracle
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ) (valid : List Bool → List Bool → Bool) (k baseNonce : List Bool) (b : Bool)
    (q : OHTTPChunkCPAQuery) : StateT OHTTPChunkCPAState ProbComp (Option (List Bool))
  | st =>
    if st.ok && !st.finished && valid q.msg₀ q.msg₁ && decide (st.ctr < 2 ^ nonceLen) then
      let ct := E.encrypt k (if b then q.msg₁ else q.msg₀) (chunkAADWord q.isFinal)
        (chunkNonceWord nonceLen baseNonce st.ctr)
      pure (some ct, ⟨true, st.ctr + 1, q.isFinal⟩)
    else
      pure (none, ⟨false, st.ctr, st.finished⟩)

/-- Typed single-stream AEAD-layer left-or-right CPA experiment for Chunked OHTTP (OAE2-style; not
full HRRV15 `IND$`): samples key `k` and secret uniform `nonceLen`-bit `baseNonce`, runs `adversary`
against `ohttpChunkedCPAOracle` with no caller AD or decryption oracle, and returns `st.ok &&
guess`. -/
@[expose] noncomputable def ohttpChunkedCPAExperiment
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (valid : List Bool → List Bool → Bool)
    (adversary : ProbOracleComp (fun _ : OHTTPChunkCPAQuery => Option (List Bool)) Bool)
    (b : Bool) : ProbComp Bool := do
  let k ← sampleKey
  let baseNonce ← BitString.sampleList nonceLen
  let (guess, st) ←
    (OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (ohttpChunkedCPAOracle E nonceLen valid k baseNonce b))
      adversary).run ⟨true, 0, false⟩
  return (st.ok && guess)

/-- Word-level single-stream AEAD-layer left-or-right CPA game for Chunked OHTTP, adapting a
`FunctionOracleComp Unit Bool` distinguisher via `ohttpChunkCPACodec`. -/
@[expose] noncomputable def ohttpChunkedCPAGame
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ) (valid : List Bool → List Bool → Bool)
    (adversary : FunctionOracleComp Unit Bool) (b : Bool) : ProbComp Bool :=
  ohttpChunkedCPAExperiment E sampleKey nonceLen valid (ohttpChunkCPACodec.adapt adversary) b

/-- Stateful handler translating streaming Chunked OHTTP CPA queries into unique-nonce
`NonceCipher.adCPACodec` queries using `chunkNonceWord` and `chunkAADWord`. -/
@[expose] noncomputable def ohttpChunkedCPARedHandler
    (nonceLen : ℕ → ℕ) (valid : ℕ → List Bool → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (n : ℕ) (baseNonce : List Bool) (req : Unit × List Bool) (st : OHTTPChunkCPAState) :
    FunctionOracleComp Unit (List Bool × OHTTPChunkCPAState) :=
  match decodeOHTTPChunkCPAQuery req.2 with
  | none => pure ([], st)
  | some q =>
    if st.ok && !st.finished && valid n q.msg₀ q.msg₁ && decide (st.ctr < 2 ^ nonceLen n) then
      let ad := chunkAADWord q.isFinal
      let nonce := chunkNonceWord (nonceLen n) baseNonce st.ctr
      let cap := max (ctBound n q.msg₀.length) (ctBound n q.msg₁.length) + 1
      let qWord := Cslib.Encoding.delimit q.msg₀ ++ Cslib.Encoding.delimit q.msg₁ ++
        Cslib.Encoding.delimit ad ++ nonce
      (fun r => (r, ⟨true, st.ctr + 1, q.isFinal⟩)) <$>
        (List.take cap <$> ProbOracleComp.query ((), qWord))
    else
      pure ([], ⟨false, st.ctr, st.finished⟩)

/-- Explicit streaming-CPA-to-`NonceCipher.INDCPAAD` reduction adversary. -/
@[expose] noncomputable def ohttpChunkedCPARed
    (nonceLen : ℕ → ℕ) (valid : ℕ → List Bool → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit Bool) :
    ℕ → List Bool → FunctionOracleComp Unit Bool :=
  fun n _ => do
    let baseNonce ← ProbOracleComp.sample (BitString.sampleList (nonceLen n))
    let (guess, st) ←
      (OracleComp.interpret
        (OracleComp.sumHandler
          (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
          (ohttpChunkedCPARedHandler nonceLen valid ctBound n baseNonce))
        (adversary n [])).run ⟨true, 0, false⟩
    return (st.ok && guess)

/-- Word-level Chunked OHTTP finality AAD `chunkAADWord` is computable in polynomial time. -/
theorem computableInPolyTime_chunkAADWord {α : Type} {enc : α ↪ List Bool}
    {f : α → Bool} (hf : ComputableInPolyTime f enc encBool) :
    ComputableInPolyTime (fun x => chunkAADWord (f x)) enc encBits :=
  (ComputableInPolyTime.ite' hf (.const (bytesToBitsBE chunkFinalAAD)) (.const []))

/-- Word-level Chunked OHTTP counter-XOR nonce `chunkNonceWord` is computable in polynomial time. -/
theorem computableInPolyTime_chunkNonceWord {α : Type} {enc : α ↪ List Bool}
    {w idx : α → ℕ} {base : α → List Bool}
    (hw : ComputableInPolyTime w enc encUnary)
    (hbase : ComputableInPolyTime base enc encBits)
    (hidx : ComputableInPolyTime idx enc encUnary) :
    ComputableInPolyTime (fun x => chunkNonceWord (w x) (base x) (idx x)) enc encBits :=
  ComputableInPolyTime.bitsZipWithInput Bool.xor hbase
    (Cslib.Complexity.binaryWord_polyTime hw (ComputableInPolyTime.unary_to_binary.comp hidx))

/-- `ohttpChunkedCPARed` is a uniform strict oracle-PPT reduction (`IsOraclePPT encBool`). -/
theorem isOraclePPT_ohttpChunkedCPARed
    {nonceLen : ℕ → ℕ} {valid : ℕ → List Bool → List Bool → Bool} {ctBound : ℕ → ℕ → ℕ}
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hValid : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => valid p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hCtBound : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    {adversary : ℕ → List Bool → FunctionOracleComp Unit Bool}
    (hAdv : IsOraclePPT encBool adversary) :
    IsOraclePPT encBool (ohttpChunkedCPARed nonceLen valid ctBound adversary) := by
  let callerEnc : (ℕ × List Bool) × List Bool ↪ List Bool :=
    encProd (encProd encUnary encBits) encBits
  let hEnc := encHandlerCall callerEnc (encFinEnum Unit) encOHTTPChunkCPAState
  have hhandler : IsOraclePPTOn hEnc (encProd encBits encOHTTPChunkCPAState)
      (fun ⟨caller, req, st⟩ =>
        ohttpChunkedCPARedHandler nonceLen valid ctBound caller.1.1 caller.2 req st) := by
    let bEnc := encProd hEnc encOHTTPChunkCPAQuery
    have hDec := ohttpChunkCPAQueryDecoder.computable.comp
      (g := fun x : ((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCPAState =>
        x.2.1.2) (encIn := hEnc) (by realize_ppt [hEnc, encHandlerCall, callerEnc])
    have hlt : ComputableInPolyTime
        (fun x : (((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCPAState) ×
            OHTTPChunkCPAQuery =>
          decide (x.1.2.2.ctr < 2 ^ nonceLen x.1.1.1.1)) bEnc encBool :=
      ComputableInPolyTime.binary_lt'
        (ComputableInPolyTime.unary_to_binary.comp
          (by realize_ppt [bEnc, hEnc, encHandlerCall, callerEnc]))
        (ComputableInPolyTime.binary_two_pow.comp
          (by realize_ppt [bEnc, hEnc, encHandlerCall, callerEnc]))
    have hvalidCall := hValid.comp
      (g := fun x : (((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCPAState) ×
          OHTTPChunkCPAQuery => (x.1.1.1.1, (x.2.msg₀, x.2.msg₁))) (encIn := bEnc)
      (by realize_ppt [bEnc, hEnc, encHandlerCall, callerEnc, encValidPairInput])
    have had := computableInPolyTime_chunkAADWord
      (f := fun x : (((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCPAState) ×
          OHTTPChunkCPAQuery => x.2.isFinal)
      (enc := bEnc) (by realize_ppt [bEnc, hEnc, encHandlerCall, callerEnc])
    have hnonce := computableInPolyTime_chunkNonceWord
      (w := fun x : (((ℕ × List Bool) × List Bool) × (Unit × List Bool) × OHTTPChunkCPAState) ×
          OHTTPChunkCPAQuery => nonceLen x.1.1.1.1)
      (base := fun x => x.1.1.2) (idx := fun x => x.1.2.2.ctr) (enc := bEnc)
      (by realize_ppt [bEnc, hEnc, encHandlerCall, callerEnc])
      (by realize_ppt [bEnc, hEnc, encHandlerCall, callerEnc])
      (by realize_ppt [bEnc, hEnc, encHandlerCall, callerEnc])
    unfold ohttpChunkedCPARedHandler decodeOHTTPChunkCPAQuery
    realize_ppt [hEnc, encHandlerCall, callerEnc]
  have hrun := hAdv.run_interpret_preprocess_open_of_bounded_growth
    (input := callerEnc) (operationEncoding := encFinEnum Unit)
    (stateEncoding := encOHTTPChunkCPAState)
    (handler := fun caller => ohttpChunkedCPARedHandler nonceLen valid ctBound caller.1.1 caller.2)
    (prepare := fun caller => (caller.1.1, ([] : List Bool)))
    (initial := fun _ => ⟨true, 0, false⟩)
    (by realize_ppt [callerEnc]) hhandler (.const _)
    (fun _ _ => True) (fun _ => trivial) (growth := fun _ _ => 2) (by growth_poly)
    (fun caller req st _ res hres => by
      refine ⟨trivial, ?_⟩
      simp only [ohttpChunkedCPARedHandler] at hres
      cases hdec : decodeOHTTPChunkCPAQuery req.2 with
      | none =>
        simp only [hdec] at hres
        supp_cases hres
        enc_len [encOHTTPChunkCPAState_apply]
      | some q =>
        simp only [hdec] at hres
        split_ifs at hres <;> (supp_cases hres; enc_len [encOHTTPChunkCPAState_apply]))
  realize_ppt [ohttpChunkedCPARed]

private theorem eval_ohttpChunkedCPAGame_eq_cpa_step
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (nonceLen : ℕ → ℕ) (valid : ℕ → List Bool → List Bool → Bool)
    (validMsg validNonce : ℕ → List Bool → Bool) (ctBound : ℕ → ℕ → ℕ)
    (n : ℕ) (k baseNonce : List Bool) (b : Bool)
    (hNonceValid : ∀ x, x.length = nonceLen n → validNonce n x = true)
    (hValidMsg : ∀ m₀ m₁, valid n m₀ m₁ = true → validMsg n m₀ = true ∧ validMsg n m₁ = true)
    (hCt : ∀ m d nonce, validMsg n m = true → validNonce n nonce = true →
      (E.encrypt k m d nonce).length ≤ ctBound n m.length)
    (hBase : baseNonce.length = nonceLen n)
    (req : Unit × List Bool)
    (p : OHTTPChunkCPAState × (Bool × List (List Bool)))
    (hinv : p.2.1 = true ∧ p.1.ctr ≤ 2 ^ nonceLen n ∧
      ∀ x ∈ p.2.2, ∃ i < p.1.ctr, x = chunkNonceWord (nonceLen n) baseNonce i) :
    let oOuter : Unit × List Bool → StateT (Bool × List (List Bool)) PMF (List Bool) :=
      adCPACodec.functionOracle (fun q st =>
        ProbComp.eval (E.cpaOracle (valid n) (validNonce n) k b q st))
    let oTarget : Unit × List Bool → StateT OHTTPChunkCPAState PMF (List Bool) :=
      ohttpChunkCPACodec.functionOracle (fun q st =>
        ProbComp.eval (ohttpChunkedCPAOracle E (nonceLen n) (valid n) k baseNonce b q st))
    (ProbOracleComp.runWith oOuter
      (ohttpChunkedCPARedHandler nonceLen valid ctBound n baseNonce req p.1) p.2).map
        (fun ((a, s'), _) => (a, s')) =
      oTarget req p.1 ∧
    ∀ res ∈ (ProbOracleComp.runWith oOuter
      (ohttpChunkedCPARedHandler nonceLen valid ctBound n baseNonce req p.1) p.2).support,
      res.2.1 = true ∧ res.1.2.ctr ≤ 2 ^ nonceLen n ∧
      ∀ x ∈ res.2.2, ∃ i < res.1.2.ctr, x = chunkNonceWord (nonceLen n) baseNonce i := by
  rcases p with ⟨st, okOut, seen⟩
  dsimp only at hinv
  rcases hinv with ⟨rfl, hctrLe, hseen⟩
  dsimp only [ohttpChunkedCPARedHandler]
  cases hdec : decodeOHTTPChunkCPAQuery req.2 with
  | none =>
    have hq : ohttpChunkCPACodec.decodeQuery req = none := hdec
    rw [ohttpChunkCPACodec.functionOracle_stateT_of_none _ hq]
    simp only [runWith_norm, pmf_norm]
    refine ⟨trivial, fun res hres => ?_⟩
    simp only [PMF.support_pure, Set.mem_singleton_iff] at hres
    subst hres
    exact ⟨rfl, hctrLe, hseen⟩
  | some q =>
    have hqTar : ohttpChunkCPACodec.decodeQuery req = some q := hdec
    rw [ohttpChunkCPACodec.functionOracle_stateT_of_some _ hqTar]
    dsimp only [ohttpChunkedCPAOracle]
    by_cases hcond : (st.ok && !st.finished && valid n q.msg₀ q.msg₁ &&
        decide (st.ctr < 2 ^ nonceLen n)) = true
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      have hcond' := hcond
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond'
      rcases hcond' with ⟨⟨⟨hstOk, hnotFin⟩, hval⟩, hlt⟩
      let ad := chunkAADWord q.isFinal
      let nonce := chunkNonceWord (nonceLen n) baseNonce st.ctr
      have hnonceLen : nonce.length = nonceLen n := length_chunkNonceWord hBase hlt
      have hnonceVal : validNonce n nonce = true := hNonceValid nonce hnonceLen
      have hfresh : nonce ∉ seen := by
        intro hmem
        obtain ⟨i, hi, heq⟩ := hseen nonce hmem
        have hlti : i < 2 ^ nonceLen n := hi.trans hlt
        have heqi := chunkNonceWord_injective hBase hlt hlti heq
        omega
      let outerQ : MessagePair (List Bool) × List Bool × List Bool :=
        (⟨q.msg₀, q.msg₁⟩, ad, nonce)
      have hqOut : adCPACodec.decodeQuery ((), Cslib.Encoding.delimit q.msg₀ ++
          Cslib.Encoding.delimit q.msg₁ ++ Cslib.Encoding.delimit ad ++ nonce) = some outerQ :=
        (adCPACodec.decodeQuery_eq_some_iff _ _).mpr (by
          simp [adCPACodec, outerQ, List.append_assoc])
      simp only [Functor.map_map, ProbOracleComp.runWith_map, ProbOracleComp.runWith_query]
      rw [adCPACodec.functionOracle_stateT_of_some _ hqOut]
      have hsel : (MessagePair.mk q.msg₀ q.msg₁).select b = if b then q.msg₁ else q.msg₀ := by
        cases b <;> rfl
      have hctLen : (E.encrypt k (if b then q.msg₁ else q.msg₀) ad nonce).length ≤
          max (ctBound n q.msg₀.length) (ctBound n q.msg₁.length) := by
        have hm := hValidMsg q.msg₀ q.msg₁ hval
        cases b
        · exact (hCt q.msg₀ ad nonce hm.1 hnonceVal).trans (Nat.le_max_left _ _)
        · exact (hCt q.msg₁ ad nonce hm.2 hnonceVal).trans (Nat.le_max_right _ _)
      have htake : List.take (max (ctBound n q.msg₀.length) (ctBound n q.msg₁.length) + 1)
          (encSilentOption encBits (some (E.encrypt k (if b then q.msg₁ else q.msg₀) ad nonce))) =
          encSilentOption encBits (some (E.encrypt k (if b then q.msg₁ else q.msg₀) ad nonce)) :=
        take_encSilentOption_some_of_le hctLen
      simp only [NonceCipher.cpaOracle, outerQ, hval, hnonceVal, Bool.true_and, Bool.and_true,
        decide_eq_true_eq, hfresh, not_false_eq_true, ↓reduceIte, hsel, pmf_norm, Prod.map, id_eq,
        adCPACodec, ohttpChunkCPACodec, htake]
      refine ⟨rfl, fun res hres => ?_⟩
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hres
      subst hres
      refine ⟨rfl, by dsimp only; omega, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨st.ctr, Nat.lt_succ_self _, rfl⟩
      · obtain ⟨i, hi, rfl⟩ := hseen x hx
        exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    · rw [ite_eq_right hcond, ite_eq_right hcond]
      simp only [runWith_norm, pmf_norm, ohttpChunkCPACodec]
      refine ⟨rfl, fun res hres => ?_⟩
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hres
      subst hres
      exact ⟨rfl, hctrLe, hseen⟩

/-- Exact distribution equality between `ohttpChunkedCPAGame` and `NonceCipher.cpaExperiment` on
the explicit reduction `ohttpChunkedCPARed`. -/
theorem eval_ohttpChunkedCPAGame_eq_cpa
    (E : NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ProbComp (List Bool)) (nonceLen : ℕ → ℕ)
    (valid : ℕ → List Bool → List Bool → Bool) (validMsg validNonce : ℕ → List Bool → Bool)
    (ctBound : ℕ → ℕ → ℕ)
    (adversary : ℕ → List Bool → FunctionOracleComp Unit Bool) (n : ℕ) (b : Bool)
    (hNonceValid : ∀ x, x.length = nonceLen n → validNonce n x = true)
    (hValidMsg : ∀ m₀ m₁, valid n m₀ m₁ = true → validMsg n m₀ = true ∧ validMsg n m₁ = true)
    (hCt : E.CiphertextLengthLE sampleKey (validMsg n) (validNonce n) (ctBound n)) :
    ProbComp.eval (ohttpChunkedCPAGame E sampleKey (nonceLen n) (valid n) (adversary n []) b) =
      ProbComp.eval (E.cpaExperiment sampleKey (valid n) (validNonce n)
        (adCPACodec.adapt (ohttpChunkedCPARed nonceLen valid ctBound adversary n [])) b) := by
  simp only [ohttpChunkedCPAGame, ohttpChunkedCPAExperiment, NonceCipher.eval_cpaExperiment,
    ohttpChunkedCPARed, ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun k hk => ?_
  rw [adCPACodec.runWith_adapt, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    PMF.map_bind, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun baseNonce hBase => ?_
  have hBaseLen : baseNonce.length = nonceLen n :=
    BitString.length_of_mem_support_uniformList (by simpa [BitString.eval_sampleList] using hBase)
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ohttpChunkCPACodec.runWith_adapt]
  let oOuter : Unit × List Bool → StateT (Bool × List (List Bool)) PMF (List Bool) :=
    adCPACodec.functionOracle (fun q st =>
      ProbComp.eval (E.cpaOracle (valid n) (validNonce n) k b q st))
  let oTarget : Unit × List Bool → StateT OHTTPChunkCPAState PMF (List Bool) :=
    ohttpChunkCPACodec.functionOracle (fun q st =>
      ProbComp.eval (ohttpChunkedCPAOracle E (nonceLen n) (valid n) k baseNonce b q st))
  let Inv : OHTTPChunkCPAState × (Bool × List (List Bool)) → Prop :=
    fun p => p.2.1 = true ∧ p.1.ctr ≤ 2 ^ nonceLen n ∧
      ∀ x ∈ p.2.2, ∃ i < p.1.ctr, x = chunkNonceWord (nonceLen n) baseNonce i
  let oWrap : Unit × List Bool →
      StateT (OHTTPChunkCPAState × (Bool × List (List Bool))) PMF (List Bool) :=
    fun req p =>
      (ProbOracleComp.runWith oOuter
        (ohttpChunkedCPARedHandler nonceLen valid ctBound n baseNonce req p.1) p.2).map
          fun ((a, s'), e') => (a, s', e')
  have hPreserve : ∀ req p, Inv p → ∀ a p', (a, p') ∈ (oWrap req p).support → Inv p' := by
    intro req p hinv a p' hr
    have hstep := eval_ohttpChunkedCPAGame_eq_cpa_step E nonceLen valid validMsg validNonce
      ctBound n k baseNonce b hNonceValid hValidMsg (hCt k hk) hBaseLen req p hinv
    rw [PMF.mem_support_map_iff] at hr
    obtain ⟨⟨⟨a₀, s'⟩, e'⟩, hres, heq⟩ := hr
    simp only [Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact hstep.2 ((a₀, s'), e') hres
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := oWrap) (oracle' := oTarget) (represent := Prod.fst) (invariant := Inv)
    (preserve := hPreserve)
    (step := fun req p hinv => by
      have hstep := eval_ohttpChunkedCPAGame_eq_cpa_step E nonceLen valid validMsg validNonce
        ctBound n k baseNonce b hNonceValid hValidMsg (hCt k hk) hBaseLen req p hinv
      simpa only [oWrap, PMF.map_comp, Function.comp_def] using hstep.1)
    (program := adversary n []) (s := (⟨true, 0, false⟩, (true, [])))
    (hs := ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩)
  have hInvRun : ∀ guess p',
      (guess, p') ∈ (ProbOracleComp.runWith oWrap (adversary n [])
        (⟨true, 0, false⟩, (true, []))).support → Inv p' :=
    ProbOracleComp.runWith_invariant oWrap Inv hPreserve (adversary n [])
      (⟨true, 0, false⟩, (true, [])) ⟨rfl, Nat.zero_le _, fun _ h => nomatch h⟩
  have hrunEq :
      (ProbOracleComp.runWith oOuter
        ((OracleComp.interpret
          (OracleComp.sumHandler
            (fun m => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin m)))
            (ohttpChunkedCPARedHandler nonceLen valid ctBound n baseNonce))
          (adversary n [])).run ⟨true, 0, false⟩) (true, [])).map
          (fun ((guess, st), (okOut, _)) => okOut && (st.ok && guess)) =
      (ProbOracleComp.runWith oTarget (adversary n []) ⟨true, 0, false⟩).map
        (fun (guess, st) => st.ok && guess) := by
    rw [ProbOracleComp.runWith_run_interpret]
    change ((ProbOracleComp.runWith oWrap (adversary n [])
        (⟨true, 0, false⟩, (true, []))).map (fun (a, s', e') => ((a, s'), e'))).map
          (fun ((guess, st), (okOut, _)) => okOut && (st.ok && guess)) = _
    rw [PMF.map_comp]
    have hmap :
        (ProbOracleComp.runWith oWrap (adversary n [])
          (⟨true, 0, false⟩, (true, []))).map
            ((fun ((guess, st), (okOut, _)) => okOut && (st.ok && guess)) ∘
              fun (a, s', e') => ((a, s'), e')) =
        (ProbOracleComp.runWith oWrap (adversary n [])
          (⟨true, 0, false⟩, (true, []))).map
            (fun (guess, (st, _)) => st.ok && guess) :=
      PMF.map_congr_on_support _ _ _ fun ⟨guess, st, okOut, seen⟩ hmem => by
        obtain ⟨hok, _, _⟩ := hInvRun guess (st, okOut, seen) hmem
        dsimp only at hok
        simp [hok]
    rw [hmap]
    simpa only [PMF.map_comp, Function.comp_def] using
      congrArg (PMF.map fun (guess, st) => st.ok && guess) hsim
  dsimp only [Function.comp_def]
  rw [ProbOracleComp.runWith_bind]
  simp only [ProbOracleComp.runWith_pure, PMF.map_bind, PMF.pure_map]
  exact hrunEq.symm

/-- Word-level Chunked OHTTP single-stream AEAD-layer left-or-right CPA confidentiality
(OAE2-style; secret uniform `baseNonce`, no caller AD, no decryption oracle, not `IND$`):
`NonceCipher.INDCPAAD` implies computational indistinguishability of `ohttpChunkedCPAGame` across
`b = false` and `b = true` against all uniform strict `IsOraclePPT encBool` distinguishers. -/
theorem ohttpChunkedCPA_indistinguishable_of_indcpaAD
    {E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool)}
    {sampleKey : ℕ → ProbComp (List Bool)} {nonceLen : ℕ → ℕ}
    {valid : ℕ → List Bool → List Bool → Bool} {validMsg validNonce : ℕ → List Bool → Bool}
    {ctBound : ℕ → ℕ → ℕ}
    (hNonceLen : ComputableInPolyTime nonceLen encUnary encUnary)
    (hValidPoly : ComputableInPolyTime (fun p : ℕ × List Bool × List Bool => valid p.1 p.2.1 p.2.2)
      encValidPairInput encBool)
    (hCtPoly : ComputableInPolyTime (fun p : ℕ × ℕ => ctBound p.1 p.2)
      (encProd encUnary encUnary) encUnary)
    (hNonceValid : ∀ n x, x.length = nonceLen n → validNonce n x = true)
    (hValidMsg : ∀ n m₀ m₁, valid n m₀ m₁ = true → validMsg n m₀ = true ∧ validMsg n m₁ = true)
    (hCt : ∀ n, (E n).CiphertextLengthLE (sampleKey n) (validMsg n) (validNonce n) (ctBound n))
    (hInd : NonceCipher.INDCPAAD E sampleKey valid validNonce) :
    Game.Indistinguishable
      (fun A n => ProbComp.eval
        (ohttpChunkedCPAGame (E n) (sampleKey n) (nonceLen n) (valid n) (A n []) false))
      (fun A n => ProbComp.eval
        (ohttpChunkedCPAGame (E n) (sampleKey n) (nonceLen n) (valid n) (A n []) true))
      (IsOraclePPT encBool) := by
  intro A hA
  have hRed := hInd (ohttpChunkedCPARed nonceLen valid ctBound A)
    (isOraclePPT_ohttpChunkedCPARed hNonceLen hValidPoly hCtPoly hA)
  refine hRed.congr fun n => ?_
  dsimp only
  rw [eval_ohttpChunkedCPAGame_eq_cpa (E n) (sampleKey n) nonceLen valid validMsg validNonce
    ctBound A n false (hNonceValid n) (hValidMsg n) (hCt n),
    eval_ohttpChunkedCPAGame_eq_cpa (E n) (sampleKey n) nonceLen valid validMsg validNonce
    ctBound A n true (hNonceValid n) (hValidMsg n) (hCt n)]

end Cslib.Crypto.Protocols.OHTTP
