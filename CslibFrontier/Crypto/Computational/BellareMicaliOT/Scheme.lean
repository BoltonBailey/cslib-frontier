/-
Copyright (c) 2026 Phillipp Schoppmann. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger, Phillipp Schoppmann
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.DiscreteLog.Decodable
public import CslibFrontier.Crypto.Computational.ElGamal
public import CslibFrontier.Crypto.Protocols.MPC.DDHOT
import CslibFrontier.Tactic.PPT
import CslibFrontier.Tactic.SuppCases

/-!
# Word-Level CRS Bellare–Micali 1-out-of-2 Oblivious Transfer

This module formalizes the two-message common-reference-string (CRS) Bellare–Micali 1-out-of-2
oblivious transfer protocol at the bit-string word level over any `DecodablePrimeOrderGroupFamily`
`F`, reusing the algebraic receiver-key construction `Cslib.Crypto.Protocols.MPC.ddhOTReceiverMsg`
(studied in `CslibFrontier/Crypto/Protocols/BellareMicaliOT.lean`) and the word-level ElGamal
operations (`encodeElGamalPublicKey`, `encodeElGamalEncrypt`, `decodeElGamal`) from
`CslibFrontier/Crypto/Computational/ElGamal.lean`:

1. **CRS generation (`bmOTSetup`):** sample `c ← F.sampleExp n d` and publish `C = c • g` as a
   word via `encodeElGamalPublicKey`. Neither party learns `c`.
2. **Receiver message (`bmOTReceiverQuery`):** given `(d, C, σ)`, sample `b ← F.sampleExp n d`,
   compute `v = b • g` and `other = C - v` (via `decodeElGamal` with exponent `1`), and output
   `pk_σ = v`, `pk_{1-σ} = C - v` (`BMOTReceiverMsg`) together with secret exponent `b`.
3. **Sender response (`bmOTSenderRespond`):** verify `bmOTValidQuery` (`F.isElem (d, pk₀)`,
   `F.isElem (d, pk₁)`, and `pk₀ + pk₁ = C`). If valid, sample two independent exponents
   `r₀, r₁ ← F.sampleExp n d` and return
   `⟨true, r₀ • g, r₁ • g, r₀ • pk₀ + m₀, r₁ • pk₁ + m₁⟩` (`BMOTSenderResp`); otherwise abort
   with `⟨false, [], [], [], []⟩`.
4. **Receiver decryption (`bmOTReceiverDecrypt`):** if `resp.accepted`, recover
   `body_σ - b • ephemeral_σ` via `decodeElGamal`.

Unlike `CslibFrontier/Crypto/Protocols/MPC/DDHOT.lean` (a three-message interactive protocol where
the sender samples and knows the discrete logarithm of its first message `u = a • g` and uses
independent per-branch coins `(rᵢ, sᵢ)`), here the CRS `C` has an unknown discrete logarithm.
Each branch is encrypted under its own fresh ElGamal exponent `(r₀, r₁)` (preventing the
shared-exponent linear-combination attack where a malicious receiver sends `pk₀ = pk₁ = 2⁻¹ • C`
and subtracts the two bodies to recover `m₀ - m₁`).

## Main definitions

* `Cslib.Crypto.BellareMicaliOT.BMOTReceiverMsg`, `Cslib.Crypto.BellareMicaliOT.BMOTSenderResp`:
  wire records for the receiver's public-key pair and sender's response, encoded via
  `encBMOTReceiverMsg` and `encBMOTSenderResp`.
* `Cslib.Crypto.BellareMicaliOT.BMOTQueryIn`, `Cslib.Crypto.BellareMicaliOT.BMOTRespondIn`,
  `Cslib.Crypto.BellareMicaliOT.BMOTDecryptIn`: structured algorithm inputs with `enc_structure`
  encodings.
* `Cslib.Crypto.BellareMicaliOT.bmOTSetup`, `Cslib.Crypto.BellareMicaliOT.bmOTReceiverMsgOf`,
  `Cslib.Crypto.BellareMicaliOT.bmOTReceiverQuery`,
  `Cslib.Crypto.BellareMicaliOT.bmOTValidQuery`,
  `Cslib.Crypto.BellareMicaliOT.bmOTSenderRespond`,
  `Cslib.Crypto.BellareMicaliOT.bmOTReceiverDecrypt`: word-level protocol algorithms.

## Main results

* `Cslib.Crypto.BellareMicaliOT.isPPTOn_bmOTSetup`,
  `Cslib.Crypto.BellareMicaliOT.computableInPolyTime_bmOTReceiverMsgOf`,
  `Cslib.Crypto.BellareMicaliOT.isPPTOn_bmOTReceiverQuery`,
  `Cslib.Crypto.BellareMicaliOT.computableInPolyTime_bmOTValidQuery`,
  `Cslib.Crypto.BellareMicaliOT.isPPTOn_bmOTSenderRespond`,
  `Cslib.Crypto.BellareMicaliOT.computableInPolyTime_bmOTReceiverDecrypt`: uniform strict-PPT and
  polynomial-time certificates for every protocol algorithm.
* `Cslib.Crypto.BellareMicaliOT.bmOTReceiverMsgOf_encode`,
  `Cslib.Crypto.BellareMicaliOT.bmOTValidQuery_eq_true_iff`,
  `Cslib.Crypto.BellareMicaliOT.bmOT_correct`: algebraic correspondence with `ddhOTReceiverMsg`,
  canonical query-check characterization, and protocol correctness.

## Scope

The protocol is inspired by M. Bellare and S. Micali, "Non-Interactive Oblivious Transfer and
Applications" (CRYPTO 1989); the primary paper was not consulted at source, and the definitions
and security theorems in `Security.lean` are standalone results for this word-level CRS Diffie–
Hellman OT construction.
-/

public section

namespace Cslib.Crypto.BellareMicaliOT

open Cslib.Probability Cslib.Crypto.Protocols.MPC Turing.MultiTapeTM

/-! ### Wire structures and algorithm inputs -/

/-- Receiver's Round 1 message: two encoded group elements `(pk₀, pk₁)` intended to satisfy
`pk₀ + pk₁ = C`. -/
@[ext] structure BMOTReceiverMsg where
  /-- Encoded public key for branch `false` (`0`). -/
  pk₀ : List Bool
  /-- Encoded public key for branch `true` (`1`). -/
  pk₁ : List Bool
deriving DecidableEq

/-- Canonical encoding for `BMOTReceiverMsg` (`pk₀` framed, `pk₁` unframed). -/
enc_structure encBMOTReceiverMsg : BMOTReceiverMsg where
  pk₀ : encBits,
  pk₁ : encBits

/-- Sender's Round 2 response: an acceptance flag, independent per-branch ElGamal ephemerals
`(r₀ • g, r₁ • g)`, and masked branch bodies `(r₀ • pk₀ + m₀, r₁ • pk₁ + m₁)`. -/
@[ext] structure BMOTSenderResp where
  /-- Whether the sender accepted the receiver's public-key pair as valid. -/
  accepted : Bool
  /-- Ephemeral group element `r₀ • g` for branch `false` (empty when `accepted = false`). -/
  ephemeral₀ : List Bool
  /-- Ephemeral group element `r₁ • g` for branch `true` (empty when `accepted = false`). -/
  ephemeral₁ : List Bool
  /-- Masked ciphertext body for branch `false` (empty when `accepted = false`). -/
  body₀ : List Bool
  /-- Masked ciphertext body for branch `true` (empty when `accepted = false`). -/
  body₁ : List Bool
deriving DecidableEq

/-- Canonical encoding for `BMOTSenderResp` (fields framed in declaration order except `body₁`). -/
enc_structure encBMOTSenderResp : BMOTSenderResp where
  accepted : encBool,
  ephemeral₀ : encBits,
  ephemeral₁ : encBits,
  body₀ : encBits,
  body₁ : encBits

/-- Input record for `bmOTReceiverQuery`. -/
structure BMOTQueryIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded CRS group element `C`. -/
  crs : List Bool
  /-- Receiver's choice bit `σ`. -/
  choice : Bool

/-- Canonical encoding for `BMOTQueryIn` (`secParam` in unary, `desc` via `F.encDesc`). -/
enc_structure encBMOTQueryIn (F : PrimeOrderGroupFamily) : BMOTQueryIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  crs : encBits,
  choice : encBool

/-- Input record for `bmOTSenderRespond`. -/
structure BMOTRespondIn (F : PrimeOrderGroupFamily) where
  /-- Unary security parameter. -/
  secParam : ℕ
  /-- Group description. -/
  desc : F.Desc
  /-- Encoded CRS group element `C`. -/
  crs : List Bool
  /-- Encoded branch-`false` message `m₀`. -/
  msg₀ : List Bool
  /-- Encoded branch-`true` message `m₁`. -/
  msg₁ : List Bool
  /-- Receiver's public-key pair `(pk₀, pk₁)`. -/
  query : BMOTReceiverMsg

/-- Canonical encoding for `BMOTRespondIn` (`secParam` in unary, `desc` via `F.encDesc`). -/
enc_structure encBMOTRespondIn (F : PrimeOrderGroupFamily) : BMOTRespondIn F where
  secParam : encUnary,
  desc : (F.encDesc),
  crs : encBits,
  msg₀ : encBits,
  msg₁ : encBits,
  query : encBMOTReceiverMsg

/-- Input record for `bmOTReceiverDecrypt`. -/
structure BMOTDecryptIn (F : PrimeOrderGroupFamily) where
  /-- Group description. -/
  desc : F.Desc
  /-- Receiver's choice bit `σ`. -/
  choice : Bool
  /-- Receiver's secret exponent `b` (binary natural number). -/
  secret : ℕ
  /-- Sender's response. -/
  resp : BMOTSenderResp

/-- Canonical encoding for `BMOTDecryptIn` (`secret` in binary `encNat`). -/
enc_structure encBMOTDecryptIn (F : PrimeOrderGroupFamily) : BMOTDecryptIn F where
  desc : (F.encDesc),
  choice : encBool,
  secret : encNat,
  resp : encBMOTSenderResp

/-! ### Word-level protocol algorithms and efficiency certificates -/

attribute [local program_certificate] Cslib.Crypto.PrimeOrderGroupFamily.isPPTOn_sampleExp
attribute [local fun_prop]
  Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_encodeElGamalPublicKey
  Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_encodeElGamalEncrypt
  Cslib.Crypto.PrimeOrderGroupFamily.computableInPolyTime_decodeElGamal

/-- Sample the CRS group element `C = c • g` as an encoded word using `F.sampleExp n d`. -/
@[expose] noncomputable def bmOTSetup (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc) :
    ProbComp (List Bool) := do
  let c ← F.sampleExp n d
  return F.encodeElGamalPublicKey (d, c)

/-- Uniform strict-PPT certificate for `bmOTSetup`. -/
@[program_certificate] theorem isPPTOn_bmOTSetup (F : PrimeOrderGroupFamily) :
    IsPPTOn (encProd encUnary F.encDesc) encBits (fun p : ℕ × F.Desc => bmOTSetup F p.1 p.2) := by
  ppt [bmOTSetup]

/-- Deterministic construction of the receiver's message `(pk₀, pk₁)` from group parameters `d`,
CRS word `cWord`, choice bit `σ`, and exponent `b : ℕ`: `pk_σ = b • g` and
`pk_{1-σ} = C - b • g`. -/
@[expose] def bmOTReceiverMsgOf (F : PrimeOrderGroupFamily) (d : F.Desc) (cWord : List Bool)
    (σ : Bool) (b : ℕ) : BMOTReceiverMsg :=
  let vWord := F.encodeElGamalPublicKey (d, b)
  let otherWord := F.decodeElGamal (d, 1, vWord, cWord)
  if σ then ⟨otherWord, vWord⟩ else ⟨vWord, otherWord⟩

/-- Polynomial-time certificate for `bmOTReceiverMsgOf`. -/
@[fun_prop] theorem computableInPolyTime_bmOTReceiverMsgOf (F : PrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {cWord : α → List Bool} {σ : α → Bool}
    {b : α → ℕ}
    (hd : ComputableInPolyTime d enc F.encDesc) (hc : ComputableInPolyTime cWord enc encBits)
    (hσ : ComputableInPolyTime σ enc encBool) (hb : ComputableInPolyTime b enc encNat) :
    ComputableInPolyTime (fun a => bmOTReceiverMsgOf F (d a) (cWord a) (σ a) (b a))
      enc encBMOTReceiverMsg := by
  polytime [bmOTReceiverMsgOf]

/-- Receiver Round 1 query algorithm: samples `b ← F.sampleExp n d` and outputs
`(bmOTReceiverMsgOf F d cWord σ b, b)`. -/
@[expose] noncomputable def bmOTReceiverQuery (F : PrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (cWord : List Bool) (σ : Bool) : ProbComp (BMOTReceiverMsg × ℕ) := do
  let b ← F.sampleExp n d
  return (bmOTReceiverMsgOf F d cWord σ b, b)

/-- Uniform strict-PPT certificate for `bmOTReceiverQuery`. -/
@[program_certificate] theorem isPPTOn_bmOTReceiverQuery (F : PrimeOrderGroupFamily) :
    IsPPTOn (encBMOTQueryIn F) (encProd encBMOTReceiverMsg encNat)
      (fun q : BMOTQueryIn F => bmOTReceiverQuery F q.secParam q.desc q.crs q.choice) := by
  ppt [bmOTReceiverQuery]

/-- Sender's validity check on a receiver message: both components are canonical group encodings
and sum to the CRS word `cWord`. -/
@[expose] def bmOTValidQuery (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (cWord : List Bool) (msg : BMOTReceiverMsg) : Bool :=
  F.isElem (d, msg.pk₀) && F.isElem (d, msg.pk₁) && (F.add (d, msg.pk₀, msg.pk₁) == cWord)

/-- Polynomial-time certificate for `bmOTValidQuery`. -/
@[fun_prop] theorem computableInPolyTime_bmOTValidQuery (F : DecodablePrimeOrderGroupFamily)
    {α : Type} {enc : α ↪ List Bool} {d : α → F.Desc} {cWord : α → List Bool}
    {msg : α → BMOTReceiverMsg}
    (hd : ComputableInPolyTime d enc F.encDesc) (hc : ComputableInPolyTime cWord enc encBits)
    (hmsg : ComputableInPolyTime msg enc encBMOTReceiverMsg) :
    ComputableInPolyTime (fun a => bmOTValidQuery F (d a) (cWord a) (msg a)) enc encBool := by
  polytime [bmOTValidQuery]

/-- Sender Round 2 response algorithm: checks `bmOTValidQuery` and, when valid, samples independent
exponents `r₀, r₁ ← F.sampleExp n d` and ElGamal-encrypts `(m₀Word, m₁Word)` under `(pk₀, pk₁)`. -/
@[expose] noncomputable def bmOTSenderRespond (F : DecodablePrimeOrderGroupFamily) (n : ℕ)
    (d : F.Desc) (cWord m₀Word m₁Word : List Bool) (msg : BMOTReceiverMsg) :
    ProbComp BMOTSenderResp :=
  if bmOTValidQuery F d cWord msg then do
    let r₀ ← F.sampleExp n d
    let r₁ ← F.sampleExp n d
    let eph₀ := F.encodeElGamalPublicKey (d, r₀)
    let eph₁ := F.encodeElGamalPublicKey (d, r₁)
    let body₀ := (F.encodeElGamalEncrypt (d, msg.pk₀, m₀Word, r₀)).2
    let body₁ := (F.encodeElGamalEncrypt (d, msg.pk₁, m₁Word, r₁)).2
    return ⟨true, eph₀, eph₁, body₀, body₁⟩
  else
    pure ⟨false, [], [], [], []⟩

/-- Uniform strict-PPT certificate for `bmOTSenderRespond`. -/
@[program_certificate] theorem isPPTOn_bmOTSenderRespond (F : DecodablePrimeOrderGroupFamily) :
    IsPPTOn (encBMOTRespondIn F.toPrimeOrderGroupFamily) encBMOTSenderResp
      (fun inp : BMOTRespondIn F.toPrimeOrderGroupFamily =>
        bmOTSenderRespond F inp.secParam inp.desc inp.crs inp.msg₀ inp.msg₁ inp.query) := by
  ppt [bmOTSenderRespond]

/-- Receiver output extraction: if the sender accepted, ElGamal-decrypt the chosen branch
ciphertext with secret exponent `b`; otherwise return `[]`. -/
@[expose] def bmOTReceiverDecrypt (F : PrimeOrderGroupFamily) (d : F.Desc) (σ : Bool) (b : ℕ)
    (resp : BMOTSenderResp) : List Bool :=
  if resp.accepted then
    F.decodeElGamal (d, b, if σ then resp.ephemeral₁ else resp.ephemeral₀,
      if σ then resp.body₁ else resp.body₀)
  else
    []

/-- Polynomial-time certificate for `bmOTReceiverDecrypt`. -/
@[program_certificate, fun_prop] theorem computableInPolyTime_bmOTReceiverDecrypt
    (F : PrimeOrderGroupFamily) :
    ComputableInPolyTime
      (fun inp : BMOTDecryptIn F => bmOTReceiverDecrypt F inp.desc inp.choice inp.secret inp.resp)
      (encBMOTDecryptIn F) encBits := by
  polytime [bmOTReceiverDecrypt]

/-! ### Algebraic correspondence and protocol correctness -/

/-- `bmOTReceiverMsgOf` encodes `Cslib.Crypto.Protocols.MPC.ddhOTReceiverMsg` componentwise. -/
theorem bmOTReceiverMsgOf_encode (F : PrimeOrderGroupFamily) (d : F.Desc) (C : F.Carrier d)
    (σ : Bool) (b : ℕ) :
    bmOTReceiverMsgOf F d (F.encode d C) σ b =
      ⟨F.encode d (ddhOTReceiverMsg (F.generator d) σ (b : ZMod (F.order d)) C).1,
        F.encode d (ddhOTReceiverMsg (F.generator d) σ (b : ZMod (F.order d)) C).2⟩ := by
  have hother : F.decodeElGamal (d, 1, F.encode d ((b : ZMod (F.order d)) • F.generator d),
      F.encode d C) = F.encode d (C - (b : ZMod (F.order d)) • F.generator d) := by
    rw [F.decodeElGamal_encode]
    simp [PrimeOrderGroupFamily.elGamalDecrypt, ElGamal.decrypt]
  cases σ <;>
    simp [bmOTReceiverMsgOf, ddhOTReceiverMsg, F.encodeElGamalPublicKey_eq_encode, hother]

/-- Canonical characterization of `bmOTValidQuery`: it returns `true` on `F.encode d C` if and only
if `msg.pk₀` and `msg.pk₁` encode group elements summing to `C`. -/
theorem bmOTValidQuery_eq_true_iff (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (C : F.Carrier d) (msg : BMOTReceiverMsg) :
    bmOTValidQuery F d (F.encode d C) msg = true ↔
      ∃ pk₀ pk₁ : F.Carrier d,
        msg.pk₀ = F.encode d pk₀ ∧ msg.pk₁ = F.encode d pk₁ ∧ pk₀ + pk₁ = C := by
  constructor
  · intro h
    simp only [bmOTValidQuery, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨he0, he1⟩, hadd⟩ := h
    obtain ⟨pk₀, _, h0⟩ := F.exists_decode_eq_some_of_isElem he0
    obtain ⟨pk₁, _, h1⟩ := F.exists_decode_eq_some_of_isElem he1
    refine ⟨pk₀, pk₁, h0.symm, h1.symm, ?_⟩
    rw [← h0, ← h1, F.add_encode] at hadd
    exact F.encode_injective d hadd
  · rintro ⟨pk₀, pk₁, h0, h1, hsum⟩
    simp [bmOTValidQuery, h0, h1, F.add_encode, hsum]

/-- Every honest receiver query built by `bmOTReceiverMsgOf` passes `bmOTValidQuery`. -/
theorem bmOTValidQuery_bmOTReceiverMsgOf (F : DecodablePrimeOrderGroupFamily) (d : F.Desc)
    (C : F.Carrier d) (σ : Bool) (b : ℕ) :
    bmOTValidQuery F d (F.encode d C)
      (bmOTReceiverMsgOf F.toPrimeOrderGroupFamily d (F.encode d C) σ b) = true := by
  rw [bmOTValidQuery_eq_true_iff, bmOTReceiverMsgOf_encode]
  exact ⟨_, _, rfl, rfl, ddhOTReceiverMsg_add (F.generator d) σ (b : ZMod (F.order d)) C⟩

/-- **Protocol correctness**: for every group element CRS `C`, messages `m₀, m₁`, and choice bit
`σ`, every honest execution of `bmOTReceiverQuery`, `bmOTSenderRespond`, and `bmOTReceiverDecrypt`
succeeds (`resp.accepted = true`) and outputs `F.encode d (if σ then m₁ else m₀)`. -/
theorem bmOT_correct (F : DecodablePrimeOrderGroupFamily) (n : ℕ) (d : F.Desc)
    (C m₀ m₁ : F.Carrier d) (σ : Bool) {msg : BMOTReceiverMsg} {b : ℕ} {resp : BMOTSenderResp}
    (hq : (msg, b) ∈
      (ProbComp.eval (bmOTReceiverQuery F.toPrimeOrderGroupFamily n d (F.encode d C) σ)).support)
    (hs : resp ∈ (ProbComp.eval (bmOTSenderRespond F n d (F.encode d C)
      (F.encode d m₀) (F.encode d m₁) msg)).support) :
    resp.accepted = true ∧
      bmOTReceiverDecrypt F.toPrimeOrderGroupFamily d σ b resp =
        F.encode d (if σ then m₁ else m₀) := by
  supp_cases hq [bmOTReceiverQuery] with ⟨b', _, rfl, rfl⟩
  have hvalid := bmOTValidQuery_bmOTReceiverMsgOf F d C σ b
  supp_cases hs [bmOTSenderRespond, hvalid] with ⟨r₀, _, r₁, _, rfl⟩
  refine ⟨rfl, ?_⟩
  simp only [bmOTReceiverDecrypt, ↓reduceIte, bmOTReceiverMsgOf_encode]
  cases σ <;>
    simp only [Bool.false_eq_true, ↓reduceIte, ddhOTReceiverMsg,
      F.encodeElGamalPublicKey_eq_encode, F.encodeElGamalEncrypt_encode,
      PrimeOrderGroupFamily.elGamalEncrypt, ElGamal.encrypt, F.decodeElGamal_encode,
      PrimeOrderGroupFamily.elGamalDecrypt, ElGamal.decrypt]
  · congr 1
    rw [smul_comm]
    abel
  · congr 1
    rw [smul_comm]
    abel

end Cslib.Crypto.BellareMicaliOT
