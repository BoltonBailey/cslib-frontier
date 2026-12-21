/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204ResponseBinding
public import CslibFrontier.Languages.Probabilistic.Oracle.EvalPure
public import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
public import CslibFrontier.Languages.Probabilistic.QueryCount
public import CslibFrontier.Languages.Probabilistic.Vector
import Batteries.Data.Vector.Lemmas
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Languages.Probabilistic.Norm

/-!
# Definitions of FIPS 204 signing and the strong chosen-message forgery experiment

[FIPS 204][NISTFIPS204], Algorithms 2, 6 and 7. The external signer accepts the encoded
private key, a bit-string message, a byte context and 32 bytes of randomness. A zero randomness
string selects deterministic signing. The bounded loop uses the 814-attempt option of Appendix C.
The adaptive strong-unforgeability experiment draws fresh hedging randomness for each signature
and records the context, message and exact bytes of every successful reply. Its sole external
service is signing. The `sufCmaGame` specialization evaluates FIPS 202 SHAKE in both signing and
verification. Its zero-signing-query lemma recovers the byte-level key-only experiment.

`verify_of_sign` proves that every successful signature under a generated key passes
Algorithm 3. On a fresh verifying triple whose digest occurs in the log, the extractor
finds a previous reply and computes two colliding SHAKE256 inputs or an integer MSIS vector.

`refreshFirstRequest_sufCmaGame` gives a classical resampling identity for the first request
and its first internal attempt. The requester may use the known SHAKE256 prefix at every raw
address. The signer consumes the refreshed Algorithm 29 bytes and uses the resulting table
through its retries, later signing requests and final verification.
-/

public section

namespace Cslib.Crypto.MLDSA.FIPS204

open Cslib.Probability

/-- Bytes consumed by Algorithm 34 for one mask polynomial, 576 at ML-DSA-44 and
640 at ML-DSA-65 and ML-DSA-87. -/
abbrev maskPolyBytes (s : Level) := 32 * (s.params.γ₁.log2 + 1)

/-- Unpack one 256-coefficient mask polynomial from its signed byte encoding. -/
abbrev decodeMaskRow (s : Level) (bytes : List Byte) : Vector (ZMod 8380417) 256 :=
  (unpackSigned 1 (s.params.γ₁.log2 + 1) s.params.γ₁ bytes).get 0

/-- Decode all `ℓ` mask polynomials starting at counter `κ` from a nonce-indexed byte reader. -/
@[expose] def expandMaskFrom (s : Level) (κ : ℕ) (read : ℕ → List Byte) :
    Vector (Vector (ZMod 8380417) 256) s.params.ℓ :=
  Vector.ofFn fun i : Fin s.params.ℓ => decodeMaskRow s (read (κ + i.val))

/-- The Algorithm 34 mask at counter `κ` from private bytes indexed by its two-byte nonce. -/
@[expose] def maskFromRow (s : Level) (row : FixedBytes 2 → FixedBytes (maskPolyBytes s)) (κ : ℕ) :
    Vector (Vector (ZMod 8380417) 256) s.params.ℓ :=
  expandMaskFrom s κ fun nonce => (row (nonceSuffix nonce)).toList

/-- ExpandMask (Algorithm 34). Each mask polynomial absorbs the same seed and its own
two-byte little-endian counter, and decodes 256 coefficients in [1 − γ₁, γ₁]. -/
@[expose] def Xofs.expandMask (H : Xofs) (s : Level) (seed : List Byte) (κ : ℕ) :
    Vector (Vector (ZMod 8380417) 256) s.params.ℓ :=
  expandMaskFrom s κ fun nonce => H.h256.readBytes (nonceInput seed nonce) (maskPolyBytes s)

/-- FIPS 202 specialization of `Xofs.expandMask`. -/
abbrev expandMask := Xofs.expandMask Xofs.shake

/-- The mask and materialized module product computed before the Algorithm 7 challenge. -/
structure AttemptCommitment (s : Level) where
  /-- The mask vector produced by Algorithm 34. -/
  mask : Fin s.params.ℓ → Poly
  /-- The full commitment before taking its high bits. -/
  product : Fin s.params.k → Poly

/-- Compute the materialized matrix-mask commitment product for one signing attempt. -/
@[expose] def AttemptCommitment.ofMask (s : Level) (A : PublicMatrix s)
    (y : Fin s.params.ℓ → Poly) : AttemptCommitment s :=
  ⟨y, ringVectorCoeffs (tabulateRingVector (moduleSISMap A y))⟩

/-- Prepare an actual signing attempt from its mask seed, retry counter and public matrix. -/
@[expose] def Xofs.prepareAttempt (H : Xofs) (s : Level) (A : PublicMatrix s)
    (maskSeed : List Byte) (κ : ℕ) : AttemptCommitment s :=
  AttemptCommitment.ofMask s A (ringVectorCoeffs (H.expandMask s maskSeed κ))

/-- Complete Algorithm 7 using the sampled challenge and digest. XOF exhaustion is fatal,
a failed norm or hint check rejects the mask, and success returns the encoded signature. -/
@[expose] def finishSigningAttempt (s : Level) (sk : PrivateKey s) (y : Fin s.params.ℓ → Poly)
    (w : Fin s.params.k → Poly) (digest : List Byte) (challenge : Option Poly) :
    Option (Option (List Byte)) := do
  let c ← challenge
  let response := compressedResponse s.params (hintLimit s) sk.s₁ sk.s₂ sk.t₀ y w
    (Vector.ofFn c).get
  return response.map (fun σ => encodeSignature s ⟨digest, σ.z, σ.h⟩)

/-- The length of every successful reply, including for decoded keys outside KeyGen's image. -/
theorem length_finishSigningAttempt {s : Level} {sk : PrivateKey s} {y w digest challenge sig}
    (hd : digest.length = digestBytes s)
    (h : finishSigningAttempt s sk y w digest challenge = some (some sig)) :
    sig.length = signatureBytes s := by
  obtain ⟨c, -, hc⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨σ, hresp, rfl⟩ := Option.map_eq_some_iff.mp (Option.some.inj hc)
  dsimp only [compressedResponse] at hresp
  split_ifs at hresp with _ hh
  exact (Option.some.inj hresp) ▸ length_encodeSignature _ _ hd hh.2

/-- Execute one Algorithm 7 signing attempt using an explicit mask vector `y`. -/
@[expose] def Xofs.attemptWithMask (H : Xofs) (s : Level) (sk : PrivateKey s)
    (matrix : PublicMatrix s) (μ : List Bool) (y : Fin s.params.ℓ → Poly) :
    Option (Option (List Byte)) :=
  let prep := AttemptCommitment.ofMask s matrix y
  let digest := H.commitmentDigest s (highBitsVec s.params prep.product) μ
  finishSigningAttempt s sk prep.mask prep.product digest (H.sampleInBall s digest)

/-- Execute one Algorithm 7 signing attempt by expanding the mask at counter `κ`. -/
@[expose] def Xofs.attempt (H : Xofs) (s : Level) (sk : PrivateKey s) (matrix : PublicMatrix s)
    (μ : List Bool) (maskSeed : List Byte) (κ : ℕ) : Option (Option (List Byte)) :=
  H.attemptWithMask s sk matrix μ (ringVectorCoeffs (H.expandMask s maskSeed κ))

private theorem id_bind_eq {α β : Type} (x : Id α) (f : α → Id β) : (x >>= f) = f x :=
  rfl

private theorem id_pure_eq {α : Type} (x : α) : (pure x : Id α) = x := rfl

/-- Iterate up to `fuel` attempts starting at counter `κ` with step `stride`, wrapping
exhaustion or acceptance with `reply` and continuing on rejection (`some none`). -/
@[expose] def signingRetryLoop {m : Type → Type} [Monad m] {α R : Type} (stride : ℕ)
    (reply : Option α → R) (tryAt : ℕ → m (Option (Option α))) : ℕ → ℕ → m R
  | 0, _ => pure (reply none)
  | fuel + 1, κ => do
    match ← tryAt κ with
    | none => pure (reply none)
    | some (some sig) => pure (reply (some sig))
    | some none => signingRetryLoop stride reply tryAt fuel (κ + stride)

/-- Run up to `fuel` signing attempts stepping the counter by `stride`, stopping on fatal
exhaustion (`none`) or acceptance (`some (some sig)`), and retrying on rejection (`some none`). -/
@[expose] def firstAccepted (stride : ℕ) (tryAt : ℕ → Option (Option (List Byte))) :
    ℕ → ℕ → Option (List Byte) :=
  signingRetryLoop (m := Id) stride id tryAt

/-- Convert a single signing-attempt outcome into a `findSome?` entry: fatal exhaustion becomes
`some none`, rejection becomes `none`, and acceptance becomes `some (some sig)`. -/
@[expose] def terminalReply {α : Type} : Option (Option α) → Option (Option α)
  | none => some none
  | some reply => reply.map some

/-- `firstAccepted` equals the joined first terminal reply across the `k` scheduled counters. -/
theorem firstAccepted_eq_terminal (stride : ℕ) (tryAt : ℕ → Option (Option (List Byte)))
    (k start : ℕ) :
    firstAccepted stride tryAt k start =
      (Fin.findSome? fun i : Fin k => terminalReply (tryAt (start + i.val * stride))).join := by
  unfold firstAccepted
  induction k generalizing start with
  | zero => rfl
  | succ k ih =>
    have next (i : Fin k) : start + i.succ.val * stride = start + stride + i.val * stride := by
      rw [Fin.val_succ, Nat.succ_mul]
      omega
    rw [Fin.findSome?_succ]
    simp only [Fin.val_zero, zero_mul, add_zero, next]
    cases h : tryAt start with
    | none => simp [signingRetryLoop, id_bind_eq, id_pure_eq, h, terminalReply]
    | some r =>
      cases r <;> simp [signingRetryLoop, id_bind_eq, id_pure_eq, h, terminalReply, ih]

/-- Unfold one step of `firstAccepted`. -/
theorem firstAccepted_succ (stride : ℕ) (tryAt : ℕ → Option (Option (List Byte))) (fuel start : ℕ) :
    firstAccepted stride tryAt (fuel + 1) start =
      match tryAt start with
      | none => none
      | some (some sig) => some sig
      | some none => firstAccepted stride tryAt fuel (start + stride) := by
  rw [firstAccepted, signingRetryLoop]
  rcases h : tryAt start with _ | (_ | sig) <;> simp [id_bind_eq, id_pure_eq]

/-- Split `firstAccepted` across a prefix of `pre` attempts and a suffix of `post` attempts. -/
theorem firstAccepted_add (stride : ℕ) (tryAt : ℕ → Option (Option (List Byte)))
    (pre post start : ℕ) :
    firstAccepted stride tryAt (pre + post) start =
      match Fin.findSome? (fun i : Fin pre => terminalReply (tryAt (start + i.val * stride))) with
      | some r => r
      | none => firstAccepted stride tryAt post (start + pre * stride) := by
  induction pre generalizing start with
  | zero => simp
  | succ pre ih =>
    have next (i : Fin pre) : start + i.succ.val * stride = start + stride + i.val * stride := by
      rw [Fin.val_succ, Nat.succ_mul]; omega
    rw [Nat.succ_add, firstAccepted_succ, Fin.findSome?_succ]
    simp only [Fin.val_zero, zero_mul, add_zero, next]
    rcases h : tryAt start with _ | (_ | sig)
    · simp [terminalReply]
    · have eq : start + (pre + 1) * stride = start + stride + pre * stride := by
        rw [Nat.succ_mul]
        omega
      simpa only [terminalReply, Option.map_none, Option.none_or, eq] using ih (start + stride)
    · simp [terminalReply]

/-- Algorithm 7's 814-attempt loop with an explicit mask at each retry counter. The ambient XOF
supplies the commitment digests and sparse challenges. -/
@[expose] def Xofs.signingRetries (H : Xofs) (s : Level) (sk : PrivateKey s) (A : PublicMatrix s)
    (μ : List Bool) (mask : ℕ → Vector (Vector (ZMod 8380417) 256) s.params.ℓ) :
    Option (List Byte) :=
  firstAccepted s.params.ℓ (fun nonce => H.attemptWithMask s sk A μ
    (ringVectorCoeffs (mask nonce))) 814 0

/-- Precomputed signing state shared across the 814 mask-expansion retry attempts. -/
structure SigningState (s : Level) where
  /-- Decoded ML-DSA secret key. -/
  sk : PrivateKey s
  /-- Expanded public matrix `A`. -/
  A : PublicMatrix s
  /-- Derived message representative `μ`. -/
  μ : List Bool
  /-- 64-byte private seed driving Algorithm 34 mask generation. -/
  maskSeed : List Byte

/-- Raw SHAKE256 input for the private mask seed in Algorithm 7, line 7. -/
@[expose] def maskSeedInput (key : List Byte) (rnd : FixedBytes 32) (μ : List Bool) : List Bool :=
  Keccak.bytesToBitsLE (key ++ rnd.toList) ++ μ

/-- The 32-byte hedge contributes 256 bits between the key and representative. -/
theorem length_maskSeedInput (key : List Byte) (rnd : FixedBytes 32) (μ : List Bool) :
    (maskSeedInput key rnd μ).length = 8 * (key.length + 32) + μ.length := by
  rw [maskSeedInput, List.length_append, Keccak.length_bytesToBitsLE, List.length_append,
    FixedBytes.length_toList]

/-- Initialize the signing loop from an already decoded private key using a custom mask-seed
derivation function. -/
@[expose] def Xofs.startDecodedSigning (H : Xofs) (s : Level) (sk : PrivateKey s)
    (formatted : List Bool) (derive : List Bool → List Byte) : Option (SigningState s) := do
  let matrix ← H.expandA s sk.rho
  let μ := H.representativeFromTr sk.tr formatted
  return ⟨sk, matrix, μ, derive μ⟩

/-- Decode an encoded secret key and initialize the signing loop using a custom mask-seed
derivation function. -/
@[expose] def Xofs.startSigningWithSeed (H : Xofs) (s : Level) (bytes : List Byte)
    (formatted : List Bool) (derive : PrivateKey s → List Bool → List Byte) :
    Option (SigningState s) := do
  let sk ← decodePrivate s bytes
  H.startDecodedSigning s sk formatted (derive sk)

/-- Initialize Algorithm 7 signing state from an encoded secret key, formatted message, and
32 hedging bytes. -/
@[expose] def Xofs.startSigning (H : Xofs) (s : Level) (bytes : List Byte)
    (formatted : List Bool) (rnd : FixedBytes 32) : Option (SigningState s) :=
  H.startSigningWithSeed s bytes formatted fun sk μ => H.h256.read (maskSeedInput sk.key rnd μ) 64

/-- Execute the 814-attempt signing retry loop from an initialized `SigningState`. -/
@[expose] def Xofs.runSigning (H : Xofs) (s : Level) (setup : Option (SigningState s)) :
    Option (List Byte) := do
  let st ← setup
  H.signingRetries s st.sk st.A st.μ (H.expandMask s st.maskSeed)

/-- Algorithm 7 on encoded secret keys, formatted bit-string messages and 32 hedging bytes.
The signer distinguishes a rejected attempt (advance κ by ℓ) from XOF exhaustion (abort).
After 814 rejected attempts it returns the single error of Appendix C. -/
@[expose] def Xofs.signInternal (H : Xofs) (s : Level) (bytes : List Byte)
    (formatted : List Bool) (rnd : FixedBytes 32) : Option (List Byte) :=
  H.runSigning s (H.startSigning s bytes formatted rnd)

/-- Unfold `Xofs.signInternal` into key decoding, matrix expansion, representative and mask-seed
derivation, and the 814-attempt retry loop. -/
theorem Xofs.signInternal_eq (H : Xofs) (s : Level) (bytes : List Byte) (formatted : List Bool)
    (rnd : FixedBytes 32) :
    H.signInternal s bytes formatted rnd = (do
      let sk ← decodePrivate s bytes
      let A ← H.expandA s sk.rho
      let μ := H.representativeFromTr sk.tr formatted
      let maskSeed := H.h256.read (maskSeedInput sk.key rnd μ) 64
      H.signingRetries s sk A μ (H.expandMask s maskSeed)) := by
  unfold Xofs.signInternal Xofs.runSigning Xofs.startSigning Xofs.startSigningWithSeed
    Xofs.startDecodedSigning
  cases decodePrivate s bytes with
  | none => rfl
  | some sk =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases H.expandA s sk.rho <;> rfl

/-- FIPS 202 specialization of `Xofs.signInternal`. -/
abbrev signInternal := Xofs.signInternal Xofs.shake

/-- Pure ML-DSA.Sign (Algorithm 2) with explicit hedging randomness. The deterministic
variant uses 32 zero bytes. Contexts longer than 255 bytes return an error. -/
@[expose] def Xofs.sign (H : Xofs) (s : Level) (sk : List Byte) (message : List Bool)
    (ctx : List Byte) (rnd : FixedBytes 32) : Option (List Byte) := do
  guard (ctx.length ≤ 255)
  H.signInternal s sk (formatMessage message ctx) rnd

/-- FIPS 202 specialization of `Xofs.sign`. -/
abbrev sign := Xofs.sign Xofs.shake

/-- ExpandMask (Algorithm 34). Each of the ℓ rows queries the same seed with its own
two-byte little-endian counter. All rows share their raw XOF with every other signing role. -/
@[expose] def expandMaskReads (s : Level) (seed : List Byte) (κ : ℕ) :
    ExtendableOutput.Reads (Vector (Vector (ZMod 8380417) 256) s.params.ℓ) :=
  Vector.ofFnM fun i : Fin s.params.ℓ => do
    let bytes ← OracleComp.query
      ⟨Keccak.bytesToBitsLE (nonceInput seed (κ + i.val)), maskPolyBytes s⟩
    return decodeMaskRow s bytes

private theorem evalPure_ofFnM {α : Type} {n : ℕ}
    (ans : (q : ExtendableOutput.Request) → List Byte) (g : Fin n → ExtendableOutput.Reads α) :
    OracleComp.evalPure ans (Vector.ofFnM g) =
      Vector.ofFn fun i => OracleComp.evalPure ans (g i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Vector.ofFnM_succ, OracleComp.evalPure_bind, ih]
    simp [Vector.ofFn_succ, Fin.last]

/-- Evaluating `expandMaskReads` against a stream answerer computes `Xofs.expandMask`. -/
@[simp] theorem evalPure_expandMaskReads (H : Xofs) (s : Level) (seed : List Byte) (κ : ℕ) :
    OracleComp.evalPure (ExtendableOutput.Request.answer H.h256) (expandMaskReads s seed κ) =
      H.expandMask s seed κ := by
  simp only [expandMaskReads, evalPure_ofFnM, OracleComp.evalPure_bind, OracleComp.evalPure_query,
    OracleComp.evalPure_pure, ExtendableOutput.Request.answer, Xofs.expandMask, expandMaskFrom,
    ExtendableOutput.readBytes]

/-- One signing-loop attempt modeled as SHAKE256 oracle reads for its mask polynomials,
commitment digest, and SampleInBall challenge stream. -/
@[expose] def signingAttemptReads (s : Level) (sk : PrivateKey s) (A : PublicMatrix s)
    (μ : List Bool) (seed : List Byte) (κ : ℕ) :
    ExtendableOutput.Reads (Option (Option (List Byte))) := do
  let masks ← expandMaskReads s seed κ
  let prep := AttemptCommitment.ofMask s A (ringVectorCoeffs masks)
  let digest ← OracleComp.query
    ⟨commitmentInput s (highBitsVec s.params prep.product) μ, digestBytes s⟩
  let stream ← OracleComp.query ⟨Keccak.bytesToBitsLE digest, 221⟩
  return finishSigningAttempt s sk prep.mask prep.product digest (sampleInBallBytes s stream)

/-- The capped signing loop. Each attempt reads all ExpandMask rows, the commitment digest
and the 221 SampleInBall bytes. Every request goes to one raw SHAKE256 interface. -/
@[expose] def signingQueries {R : Type} (s : Level) (sk : PrivateKey s) (A : PublicMatrix s)
    (μ : List Bool) (seed : List Byte) (reply : Option (List Byte) → R) :
    ℕ → ℕ → ExtendableOutput.Reads R :=
  signingRetryLoop s.params.ℓ reply (signingAttemptReads s sk A μ seed)

/-- With zero remaining attempts, `signingQueries` aborts immediately with `reply none`. -/
@[simp] theorem signingQueries_zero {R : Type} (s : Level) (sk : PrivateKey s) (A : PublicMatrix s)
    (μ : List Bool) (seed : List Byte) (reply : Option (List Byte) → R) (κ : ℕ) :
    signingQueries s sk A μ seed reply 0 κ = pure (reply none) := rfl

/-- Unfold one retry step of `signingQueries`. -/
theorem signingQueries_succ {R : Type} (s : Level) (sk : PrivateKey s) (A : PublicMatrix s)
    (μ : List Bool) (seed : List Byte) (reply : Option (List Byte) → R) (fuel κ : ℕ) :
    signingQueries s sk A μ seed reply (fuel + 1) κ =
      (do
        match ← signingAttemptReads s sk A μ seed κ with
        | none => pure (reply none)
        | some (some sig) => pure (reply (some sig))
        | some none => signingQueries s sk A μ seed reply fuel (κ + s.params.ℓ)) := by
  simp only [signingQueries, signingRetryLoop]
  congr 1
  funext r
  rcases r with _ | (_ | sig) <;> rfl

/-- The full internal signer. Matrix expansion uses SHAKE128; every use of SHAKE256, from
the message representative and masking seed through the rejection loop, is an oracle call. -/
@[expose] def Xofs.signInternalReads {R : Type} (H : Xofs) (s : Level) (key : List Byte)
    (formatted : List Bool) (rnd : FixedBytes 32) (reply : Option (List Byte) → R) :
    ExtendableOutput.Reads R :=
  match decodePrivate s key with
  | none => pure (reply none)
  | some sk =>
    match H.expandA s sk.rho with
    | none => pure (reply none)
    | some A => do
      let representative ← OracleComp.query ⟨representativeInput sk.tr formatted, 64⟩
      let μ := Keccak.bytesToBitsLE representative
      let seed ← OracleComp.query ⟨maskSeedInput sk.key rnd μ, 64⟩
      signingQueries s sk A μ seed reply 814 0

private theorem bounded_vector_reads {α : Type} {n : ℕ} (f : Fin n → ExtendableOutput.Reads α)
    (h : ∀ i, (f i).IsQueryBounded 1) : (Vector.ofFnM f).IsQueryBounded n := by
  induction n with
  | zero => rw [Vector.ofFnM_zero]; exact .pure _ _
  | succ n ih =>
    rw [Vector.ofFnM_succ]
    exact (ih _ fun i => h i.castSucc).bind fun _ => by
      simpa only [Nat.add_zero] using (h (Fin.last n)).bind (m := 0) fun _ => .pure _ _

private theorem signingRetryLoop_bounded {ι : Type} {spec : ι → Type} {α R : Type}
    (stride k : ℕ) (reply : Option α → R) (tryAt : ℕ → OracleComp spec (Option (Option α)))
    (htry : ∀ κ, (tryAt κ).IsQueryBounded k) (fuel κ : ℕ) :
    (signingRetryLoop stride reply tryAt fuel κ).IsQueryBounded (k * fuel) := by
  induction fuel generalizing κ with
  | zero => exact .pure _ _
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (k * n)]
    refine (htry κ).bind fun
      | none => .pure _ _
      | some none => ih (κ + stride)
      | some (some _) => .pure _ _

/-- Each FIPS trial uses ℓ mask-row reads, one commitment read and one challenge-expansion read.
Rejection and fatal expansion consume these reads before the result is examined. -/
theorem signingQueries_bounded {R : Type} (s : Level) (sk : PrivateKey s) (A : PublicMatrix s)
    (μ : List Bool) (seed : List Byte) (reply : Option (List Byte) → R) (fuel κ : ℕ) :
    (signingQueries s sk A μ seed reply fuel κ).IsQueryBounded ((s.params.ℓ + 2) * fuel) := by
  refine signingRetryLoop_bounded _ _ _ _ (fun nonce => ?_) fuel κ
  have hlen : s.params.ℓ + 2 = s.params.ℓ + (1 + (1 + 0)) := by omega
  rw [hlen]
  exact (bounded_vector_reads _ fun _ => .liftBind _ _ 0 fun _ => .pure _ _).bind fun _ =>
    .liftBind _ _ _ fun _ => .liftBind _ _ _ fun _ => .pure _ _

/-- Two prelude reads for the representative and hedging seed, followed by at most 814 trials. -/
theorem Xofs.signInternalReads_bounded {R : Type} (H : Xofs) (s : Level) (key : List Byte)
    (formatted : List Bool) (rnd : FixedBytes 32) (reply : Option (List Byte) → R) :
    (H.signInternalReads s key formatted rnd reply).IsQueryBounded
      ((s.params.ℓ + 2) * 814 + 2) := by
  unfold signInternalReads
  split <;> first | exact .pure _ _ | split
  all_goals try exact .pure _ _
  exact .liftBind _ _ _ fun _ => .liftBind _ _ _ fun _ => signingQueries_bounded ..

private theorem evalPure_signingRetryLoop {ι : Type} {spec : ι → Type} {α R : Type}
    (ans : (q : ι) → spec q) (stride : ℕ) (reply : Option α → R)
    (tryAt : ℕ → OracleComp spec (Option (Option α))) (fuel κ : ℕ) :
    OracleComp.evalPure ans (signingRetryLoop stride reply tryAt fuel κ) =
      reply (signingRetryLoop (m := Id) stride id
        (fun n => OracleComp.evalPure ans (tryAt n)) fuel κ) := by
  induction fuel generalizing κ with
  | zero => rfl
  | succ fuel ih =>
    simp only [signingRetryLoop, OracleComp.evalPure_bind, id_bind_eq, id_pure_eq, id_eq]
    rcases OracleComp.evalPure ans (tryAt κ) with _ | _ | _
    · rfl
    · exact ih (κ + stride)
    · rfl

private theorem evalPure_signingAttemptReads (H : Xofs) (s : Level) (sk : PrivateKey s)
    (A : PublicMatrix s) (μ : List Bool) (seed : List Byte) (κ : ℕ) :
    OracleComp.evalPure (ExtendableOutput.Request.answer H.h256)
      (signingAttemptReads s sk A μ seed κ) =
      H.attempt s sk A μ seed κ := by
  simp only [signingAttemptReads, OracleComp.evalPure_bind, OracleComp.evalPure_query,
    OracleComp.evalPure_pure]
  rw [evalPure_expandMaskReads]
  rfl

/-- Evaluating `signingQueries` against a stream answerer applies `reply` to the `id`
evaluation of the same loop. -/
theorem evalPure_signingQueries {R : Type} (H : Xofs) (s : Level) (sk : PrivateKey s)
    (A : PublicMatrix s) (μ : List Bool) (seed : List Byte)
    (reply : Option (List Byte) → R) (fuel κ : ℕ) :
    OracleComp.evalPure (ExtendableOutput.Request.answer H.h256)
      (signingQueries s sk A μ seed reply fuel κ) =
      reply (OracleComp.evalPure (ExtendableOutput.Request.answer H.h256)
        (signingQueries s sk A μ seed id fuel κ)) := by
  simp only [signingQueries, evalPure_signingRetryLoop, id_eq]

/-- Evaluating one trial of `signingQueries` executes `finishSigningAttempt` on the ambient
XOF's mask, commitment digest, and challenge bytes, terminating on failure or acceptance and
advancing the counter by `ℓ` on mask rejection. -/
theorem evalPure_signingQueries_succ {R : Type} (H : Xofs) (s : Level) (sk : PrivateKey s)
    (A : PublicMatrix s) (μ : List Bool) (seed : List Byte)
    (reply : Option (List Byte) → R) (fuel κ : ℕ) :
    OracleComp.evalPure (ExtendableOutput.Request.answer H.h256)
      (signingQueries s sk A μ seed reply (fuel + 1) κ) =
      let y := ringVectorCoeffs (H.expandMask s seed κ)
      let w := moduleSISMap A y
      let d := H.commitmentDigest s (highBitsVec s.params w) μ
      match finishSigningAttempt s sk y w d (H.sampleInBall s d) with
      | none => reply none
      | some (some sig) => reply (some sig)
      | some none =>
        OracleComp.evalPure (ExtendableOutput.Request.answer H.h256)
          (signingQueries s sk A μ seed reply fuel (κ + s.params.ℓ)) := by
  rw [signingQueries_succ]
  simp only [OracleComp.evalPure_bind, evalPure_signingAttemptReads, Xofs.attempt,
    Xofs.attemptWithMask, AttemptCommitment.ofMask, tabulateRingVector_eq]
  rcases finishSigningAttempt s sk (ringVectorCoeffs (H.expandMask s seed κ)) _ _ _ with
    _ | _ | _ <;> rfl

/-- Evaluating `signInternalReads` against a stream answerer applies `reply` to
`Xofs.signInternal` whenever both XOF pairs agree on SHAKE128. -/
theorem Xofs.evalPure_signInternalReads_of_h128 {R : Type} (B H : Xofs) (h128 : B.h128 = H.h128)
    (s : Level) (key : List Byte) (formatted : List Bool) (rnd : FixedBytes 32)
    (reply : Option (List Byte) → R) :
    OracleComp.evalPure (ExtendableOutput.Request.answer H.h256)
      (B.signInternalReads s key formatted rnd reply) =
      reply (H.signInternal s key formatted rnd) := by
  unfold Xofs.signInternalReads Xofs.signInternal Xofs.runSigning Xofs.startSigning
    Xofs.startSigningWithSeed Xofs.startDecodedSigning Xofs.signingRetries
  cases decodePrivate s key with
  | none => rfl
  | some sk =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    rw [Xofs.expandA_congr h128 s sk.rho]
    cases H.expandA s sk.rho with
    | none => rfl
    | some A =>
      simp only [Option.bind_some, Option.pure_def, OracleComp.evalPure_bind,
        OracleComp.evalPure_query, signingQueries, evalPure_signingRetryLoop, firstAccepted]
      generalize (814 : ℕ) = fuel
      generalize (0 : ℕ) = start
      refine congrArg (fun f => reply (signingRetryLoop (m := Id) s.params.ℓ id f fuel start)) ?_
      funext κ
      exact evalPure_signingAttemptReads H s sk A _ _ κ

/-- Evaluating `signInternalReads` with `id` recovers `Xofs.signInternal`. -/
theorem Xofs.evalPure_signInternalReads (H : Xofs) (s : Level) (key : List Byte)
    (formatted : List Bool) (rnd : FixedBytes 32) :
    OracleComp.evalPure (ExtendableOutput.Request.answer H.h256)
      (H.signInternalReads s key formatted rnd id) =
      H.signInternal s key formatted rnd :=
  H.evalPure_signInternalReads_of_h128 H rfl s key formatted rnd id

private theorem attempt_of_firstAccepted {stride fuel start : ℕ}
    {f : ℕ → Option (Option (List Byte))} {sig : List Byte}
    (h : firstAccepted stride f fuel start = some sig) : ∃ κ, f κ = some (some sig) := by
  unfold firstAccepted at h
  induction fuel generalizing start with
  | zero => simp [signingRetryLoop, id_pure_eq] at h
  | succ fuel ih =>
    rcases hf : f start with _ | _ | bytes
    · simp [signingRetryLoop, id_bind_eq, id_pure_eq, hf] at h
    · exact ih (by simpa [signingRetryLoop, id_bind_eq, hf] using h)
    · exact ⟨start,
        (by simpa [signingRetryLoop, id_bind_eq, id_pure_eq, hf] using h : bytes = sig) ▸ hf⟩

private theorem length_of_firstAccepted_attempt {H : Xofs} {s : Level} {sk : PrivateKey s}
    {A : PublicMatrix s} {μ : List Bool} {seed : List Byte} {fuel κ : ℕ} {sig : List Byte}
    (h : firstAccepted s.params.ℓ (H.attempt s sk A μ seed) fuel κ = some sig) :
    sig.length = signatureBytes s := by
  obtain ⟨nonce, htry⟩ := attempt_of_firstAccepted h
  exact length_finishSigningAttempt (length_commitmentDigest (H := H) ..) htry

/-- Every accepted output of `signingQueries` at `id` has length `signatureBytes s`. -/
theorem length_of_evalPure_signingQueries {H : Xofs} {s : Level} {sk : PrivateKey s}
    {A : PublicMatrix s} {μ : List Bool} {seed : List Byte} {fuel κ : ℕ} {sig : List Byte}
    (h : OracleComp.evalPure (ExtendableOutput.Request.answer H.h256)
      (signingQueries s sk A μ seed id fuel κ) = some sig) :
    sig.length = signatureBytes s := by
  rw [signingQueries, evalPure_signingRetryLoop, id_eq,
    funext (evalPure_signingAttemptReads H s sk A μ seed)] at h
  exact length_of_firstAccepted_attempt h

/-- Every signature returned by `Xofs.signInternal` has length `signatureBytes s`, including
for decoded keys outside `keyGen`'s image. -/
theorem Xofs.length_signInternal {H : Xofs} {s : Level} {key : List Byte} {formatted : List Bool}
    {rnd : FixedBytes 32} {sig : List Byte}
    (h : H.signInternal s key formatted rnd = some sig) :
    sig.length = signatureBytes s := by
  obtain ⟨_, -, hret⟩ := Option.bind_eq_some_iff.mp h
  exact length_of_firstAccepted_attempt hret

private theorem verified_of_attempt {H : Xofs} {s : Level} (sk : MLDSA.SecretKey s.params)
    (rho : FixedBytes 32) {key tr maskSeed : List Byte} {κ : ℕ} {f : Forgery}
    (hA : H.expandA s rho.toList = some sk.A) (hctx : f.context.length ≤ 255)
    (hs₂ : ∀ i j, |(sk.s₂ i j).valMinAbs| ≤ s.params.η)
    (hs : H.attempt s ⟨rho.toList, key, tr, sk.s₁, sk.s₂, publicKeyLowPart s.params 13 sk.publicKey⟩
      sk.A (H.messageRepresentative (encodePublic s rho.toList sk.publicKey.t) (formattedMessage f))
        maskSeed κ = some (some f.signature)) :
    H.verify s (encodePublic s rho.toList sk.publicKey.t) f.message f.context f.signature =
      some true := by
  let y := ringVectorCoeffs (H.expandMask s maskSeed κ)
  let w := moduleSISMap sk.A y
  let μ := H.messageRepresentative (encodePublic s rho.toList sk.publicKey.t) (formattedMessage f)
  let digest := H.commitmentDigest s (highBitsVec s.params w) μ
  have vecGet {n : ℕ} {α : Type} (g : Fin n → α) : (Vector.ofFn g).get = g :=
    funext (Vector.get_ofFn g)
  simp only [Xofs.attempt, Xofs.attemptWithMask, AttemptCommitment.ofMask, finishSigningAttempt,
    tabulateRingVector_eq, vecGet] at hs
  change ((H.sampleInBall s digest).bind _) = _ at hs
  cases hc : H.sampleInBall s digest with
  | none => simp [hc] at hs
  | some c =>
    let resp := compressedResponse s.params (hintLimit s) sk.s₁ sk.s₂
      (publicKeyLowPart s.params 13 sk.publicKey) y w c
    obtain ⟨σ, he, enc⟩ :
        ∃ σ, resp = some σ ∧ encodeSignature s ⟨digest, σ.z, σ.h⟩ = f.signature :=
      Option.map_eq_some_iff.mp (by simpa [hc, resp, y, w] using hs)
    obtain ⟨hz, hw, hchallenge, recovers⟩ := recovered_of_compressedResponse s.params s.valid
      (by cases s <;> decide) (inBall_of_sampleInBall hc) hs₂ he
    have dec := enc ▸ sigDecode_encodeSignature s ⟨digest, σ.z, σ.h⟩
      (length_commitmentDigest (H := H) ..) hz hw
    apply verifyWithExpansion_of_recovered (f := f) (c := c) hA hctx dec hc hz
    change H.commitmentDigest s _ μ = digest
    rw [← hchallenge]
    exact congrArg (fun high => H.commitmentDigest s high μ) recovers

/-- For any fixed pair of XOFs, Algorithm 3 accepts every successful signature produced
under a key generated with those same XOFs. This includes deterministic and hedged randomness. -/
theorem verify_of_sign {H : Xofs} {s : Level} {seed : FixedBytes 32} {keys : KeyPair} {f : Forgery}
    {rnd : FixedBytes 32} (hg : H.keyGen s seed = some keys)
    (hs : H.sign s keys.secretKey f.message f.context rnd = some f.signature) :
    H.verify s keys.publicKey f.message f.context f.signature = some true := by
  obtain ⟨rho, sk, hA, pk, decoded, _, short, _⟩ := privateKey_of_keyGen hg
  have ctx : f.context.length ≤ 255 := of_not_not fun h => by simp [Xofs.sign, guard, h] at hs
  simp only [Xofs.sign, guard, ctx, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
    Option.bind_some, Xofs.signInternal_eq, decoded, hA, Xofs.signingRetries] at hs
  obtain ⟨κ, htry⟩ := attempt_of_firstAccepted hs
  rw [pk] at htry ⊢
  exact verified_of_attempt sk rho hA ctx short htry

/-- A context and bit-string message chosen by an external signing caller. -/
structure SigningQuery where
  /-- The external context bytes. -/
  context : List Byte
  /-- The original message bits. -/
  message : List Bool

/-- An adaptive randomized adversary whose signing calls may return the FIPS error. -/
abbrev SigningForger :=
  List Byte → ProbOracleComp (fun _ : SigningQuery => Option (List Byte)) Forgery

/-- Keep each successful signature with the exact context and message presented to the signer. -/
@[expose] def SigningQuery.logReply (q : SigningQuery) (sig : Option (List Byte))
    (log : List Forgery) : List Forgery :=
  match sig with
  | none => log
  | some bytes => ⟨q.context, q.message, bytes⟩ :: log

/-- FIPS verifies the output triple and no signing call returned that triple. -/
@[expose] def Xofs.winsForgery (H : Xofs) (s : Level) (pk : List Byte) (f : Forgery)
    (log : List Forgery) : Bool :=
  (H.verify s pk f.message f.context f.signature).getD false && !log.contains f

/-- Sign with one 32-byte hedge value `rnd` and append any successful signature to `log`. -/
@[expose] def Xofs.signAndLog (H : Xofs) (s : Level) (sk : List Byte) (q : SigningQuery)
    (log : List Forgery) (rnd : FixedBytes 32) : Option (List Byte) × List Forgery :=
  let sig := H.sign s sk q.message q.context rnd
  (sig, q.logReply sig log)

/-- Sign with fresh hedging randomness and log the context and message of a successful reply. -/
@[expose] noncomputable def Xofs.signingOracle (H : Xofs) (s : Level) (sk : List Byte)
    (q : SigningQuery) (log : List Forgery) : PMF (Option (List Byte) × List Forgery) :=
  (PMF.uniformOfFintype (FixedBytes 32)).map (H.signAndLog s sk q log)

/-- Evaluating `Xofs.signingOracle` samples a uniform 32-byte hedge, signs, and logs the reply. -/
theorem Xofs.signingOracle_eq (H : Xofs) (s : Level) (sk : List Byte) (q : SigningQuery)
    (log : List Forgery) :
    H.signingOracle s sk q log =
      (PMF.uniformOfFintype (FixedBytes 32)).map fun rnd =>
        let sig := H.sign s sk q.message q.context rnd
        (sig, q.logReply sig log) := by
  rfl

/-- Run the forger against the actual signed responses with 32 independent byte draws per
request. The program returns the adversary's output and the full successful signing log. -/
@[expose] def Xofs.runSigningForger (H : Xofs) (s : Level) (keys : KeyPair)
    (adv : SigningForger) : ProbComp (Forgery × List Forgery) :=
  let handler (q : SigningQuery) (log : List Forgery) :=
    H.signAndLog s keys.secretKey q log <$> OracleComp.replicateFin 32 (ProbComp.unifFin 255)
  (OracleComp.interpret (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifFin n)) handler)
    (adv keys.publicKey)).run []

/-- The closed program produces the same joint transcript as the signing oracle in the
strong chosen-message experiment. -/
theorem eval_runSigningForger (H : Xofs) (s : Level) (keys : KeyPair) (adv : SigningForger) :
    (H.runSigningForger s keys adv).eval =
      ProbOracleComp.runWith (H.signingOracle s keys.secretKey) (adv keys.publicKey) [] := by
  unfold Xofs.runSigningForger
  rw [ProbOracleComp.eval_run_interpret_eq_runWith]
  simp only [ProbComp.eval_map, ProbComp.eval_replicateFin, ProbComp.eval_unifFin,
    PMF.pi_uniformOfFintype]
  rfl

/-- Signing service with the FIPS 202 XOFs. -/
noncomputable abbrev signingOracle := Xofs.signingOracle Xofs.shake

/-- A hedged signing call under a generated key preserves verification of every logged triple. -/
theorem signingOracle_preserves_verified {H : Xofs} {s : Level} {seed : FixedBytes 32}
    {keys : KeyPair} (hg : H.keyGen s seed = some keys) (q : SigningQuery) (hist : List Forgery)
    (ih : ∀ g ∈ hist, H.verify s keys.publicKey g.message g.context g.signature = some true)
    {reply : Option (List Byte)} {next : List Forgery}
    (hs : (reply, next) ∈ (H.signingOracle s keys.secretKey q hist).support) :
    ∀ g ∈ next, H.verify s keys.publicKey g.message g.context g.signature = some true := by
  obtain ⟨rnd, _, hr⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
  rcases Prod.mk.inj hr with ⟨rfl, rfl⟩
  cases sig : H.sign s keys.secretKey q.message q.context rnd with
  | none => exact ih
  | some bytes =>
    exact fun g hg' => (List.mem_cons.mp hg').elim (· ▸ verify_of_sign hg sig) (ih g)

/-- Every signature in the actual adaptive signing transcript passes the FIPS byte verifier
under the public key returned by the same seed. -/
theorem verify_of_mem_signingTranscript {H : Xofs} {s : Level} {seed : FixedBytes 32}
    {keys : KeyPair} {adv : SigningForger} {out f : Forgery} {log : List Forgery}
    (hg : H.keyGen s seed = some keys)
    (hrun : (out, log) ∈ (ProbOracleComp.runWith (H.signingOracle s keys.secretKey)
      (adv keys.publicKey) []).support) (hf : f ∈ log) :
    H.verify s keys.publicKey f.message f.context f.signature = some true :=
  ProbOracleComp.runWith_invariant _ (fun history => ∀ g ∈ history,
      H.verify s keys.publicKey g.message g.context g.signature = some true)
    (fun q hist ih _ _ hs => signingOracle_preserves_verified hg q hist ih hs)
    _ [] (fun _ h => nomatch h) out log hrun f hf

/-- Search the actual signing log for a reply sharing the forgery's digest, then extract from
the two triples using the public bytes and the matrix supplied to the solver. -/
@[expose] def Xofs.extractLoggedDigest (H : Xofs) (s : Level) (bytes : List Byte)
    (A : PublicMatrix s) (f : Forgery) (log : List Forgery) :
    Option (RepeatedDigestWitness s) := do
  let old ← log.find? fun g => g.signature.take (digestBytes s) == f.signature.take (digestBytes s)
  H.extractRepeatedDigest s bytes A f old

/-- A fresh verifying triple and a verified signing log at the same public matrix give a
computed witness whenever the full challenge digest occurs in the log. -/
theorem extractLoggedDigest_of_verifiedLog {H : Xofs} {s : Level} {pk : List Byte}
    {A : PublicMatrix s} {out : Forgery} {log : List Forgery}
    (matrix : H.expandA s (pk.take 32) = some A)
    (logged : ∀ g ∈ log, H.verify s pk g.message g.context g.signature = some true)
    (fresh : out ∉ log)
    (repeated : ∃ g ∈ log, g.signature.take (digestBytes s) = out.signature.take (digestBytes s))
    (valid : H.verify s pk out.message out.context out.signature = some true) :
    ∃ w, H.extractLoggedDigest s pk A out log = some w ∧ w.Valid H A := by
  let same (g : Forgery) := g.signature.take (digestBytes s) == out.signature.take (digestBytes s)
  cases h : log.find? same with
  | none =>
    obtain ⟨g, hg', eq⟩ := repeated
    exact absurd (beq_iff_eq.mpr eq) (by simpa only [same] using List.find?_eq_none.mp h g hg')
  | some old =>
    have prior := List.mem_of_find?_eq_some h
    obtain ⟨w, hw, good⟩ := extractRepeatedDigest_of_verify matrix
      (fun e : out = old => fresh (e ▸ prior))
      (beq_iff_eq.mp (List.find?_some (p := same) h)).symm valid (logged old prior)
    exact ⟨w, by simpa only [Xofs.extractLoggedDigest, same, h, Option.bind_eq_bind,
      Option.bind_some] using hw, good⟩

/-- Every fresh accepted forgery with a previously signed digest yields a valid computed witness.
Key generation, the adaptive hedged signing service, verification and extraction use one XOF pair.
The public matrix is the one obtained from the seed in the generated public key. -/
theorem extractLoggedDigest_of_signingTranscript {H : Xofs} {s : Level} {seed : FixedBytes 32}
    {keys : KeyPair} {adv : SigningForger} {out : Forgery} {log : List Forgery}
    (hg : H.keyGen s seed = some keys)
    (hrun : (out, log) ∈ (ProbOracleComp.runWith (H.signingOracle s keys.secretKey)
      (adv keys.publicKey) []).support) (fresh : out ∉ log)
    (repeated : ∃ g ∈ log, g.signature.take (digestBytes s) = out.signature.take (digestBytes s))
    (valid : H.verify s keys.publicKey out.message out.context out.signature = some true) :
    ∃ A w, H.expandA s (keys.publicKey.take 32) = some A ∧
      H.extractLoggedDigest s keys.publicKey A out log = some w ∧ w.Valid H A := by
  obtain ⟨_, sk, hA, hpk, _, _⟩ := privateKey_of_keyGen hg
  have matrix : H.expandA s (keys.publicKey.take 32) = some sk.A := by rwa [hpk, take_encodePublic]
  obtain ⟨w, he, good⟩ := extractLoggedDigest_of_verifiedLog matrix
    (fun _ h => verify_of_mem_signingTranscript hg hrun h) fresh repeated valid
  exact ⟨sk.A, w, matrix, he, good⟩

/-- The strong chosen-message forgery experiment for FIPS 204's finite parameter sets:
generate both keys from one uniform seed, answer adaptive signing calls with the secret key,
and accept a verifying triple precisely when the signer never returned it. -/
@[expose] noncomputable def Xofs.sufCmaGame (H : Xofs) (s : Level) (adv : SigningForger) : Game :=
  H.keyExperiment s fun keys =>
    (ProbOracleComp.runWith (H.signingOracle s keys.secretKey) (adv keys.publicKey) []).map
      fun (f, log) => H.winsForgery s keys.publicKey f log

/-- FIPS 202 specialization of the strong chosen-message game. -/
noncomputable abbrev sufCmaGame := Xofs.sufCmaGame Xofs.shake

/-- Restricting the strong chosen-message experiment to a forger that makes no signing calls
recovers the byte-verifier key-only experiment exactly, including key-generation failure. -/
theorem sufCmaGame_sample_eq_keyOnlyGame (s : Level) (adv : List Byte → ProbComp Forgery) :
    sufCmaGame s (fun pk => ProbOracleComp.sample (adv pk)) = keyOnlyGame s adv := by
  unfold sufCmaGame Xofs.sufCmaGame keyOnlyGame Xofs.winsForgery
  refine congrArg (Xofs.shake.keyExperiment s) (funext fun keys => ?_)
  simp [ProbOracleComp.runWith_sample, PMF.map_comp, Function.comp_def]

/-- The finite set of actual Algorithm 29 raw inputs at the parameter set's digest width. -/
@[expose] def digestRows (s : Level) : Finset (List Bool) :=
  Finset.univ.image (fun d : FixedBytes (digestBytes s) => Keccak.bytesToBitsLE d.toList)

/-- `digestRows s` consists precisely of the little-endian bit encodings of `digestBytes s`-byte
digests. -/
@[simp] theorem mem_digestRows {s : Level} {x : List Bool} :
    x ∈ digestRows s ↔ ∃ d : FixedBytes (digestBytes s), Keccak.bytesToBitsLE d.toList = x := by
  simp [digestRows]

/-- Package a validated `digestBytes s`-byte digest as an element of `digestRows s`. -/
@[expose] def expansionRow (s : Level) (d : List Byte) (hd : d.length = digestBytes s) :
    digestRows s :=
  ⟨Keccak.bytesToBitsLE d, by
    obtain ⟨v, hv⟩ := FixedBytes.exists_toList hd
    exact Finset.mem_image.mpr ⟨v, Finset.mem_univ _, congrArg _ hv⟩⟩

/-- A 221-byte suffix window after the previous read prefix at each SHAKE256 digest input.
SHAKE128 and all other SHAKE256 words retain their background streams. -/
@[expose] def Xofs.withExpansionRows (H : Xofs) (s : Level) (seen : List Bool → ℕ)
    (table : digestRows s → FixedBytes 221) : Xofs := { H with h256 := H.h256.fill seen table }

private theorem read_off_rows (H : Xofs) {s : Level} (seen : List Bool → ℕ)
    (table : digestRows s → FixedBytes 221) (x : List Bool)
    (hx : x.length ≠ 8 * digestBytes s) (n : ℕ) :
    (H.withExpansionRows s seen table).h256.read x n = H.h256.read x n := by
  apply H.h256.read_fill_of_notMem
  intro h
  obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp h
  exact hx (by rw [Keccak.length_bytesToBitsLE, FixedBytes.length_toList])

private theorem setup_off_rows (H : Xofs) (s : Level) (seen : List Bool → ℕ)
    (table : digestRows s → FixedBytes 221) (seed : FixedBytes 32) :
    (H.withExpansionRows s seen table).keyGen s seed = H.keyGen s seed :=
  Xofs.keyGen_congr_off_digest s seed rfl (read_off_rows H seen table)

private theorem startSigning_off_rows {H : Xofs} {s : Level} {seed : FixedBytes 32} {keys : KeyPair}
    (hg : H.keyGen s seed = some keys) (seen : List Bool → ℕ)
    (table : digestRows s → FixedBytes 221) (q : SigningQuery) (rnd : FixedBytes 32) :
    let K := H.withExpansionRows s seen table
    let fmt := formatMessage q.message q.context
    K.startSigning s keys.secretKey fmt rnd = H.startSigning s keys.secretKey fmt rnd ∧
      ∀ st, H.startSigning s keys.secretKey fmt rnd = some st →
        st.μ.length = 512 ∧ st.maskSeed.length = 64 := by
  intro K fmt
  obtain ⟨rho, sk, hA, _, dec, _⟩ := privateKey_of_keyGen hg
  let tr := H.h256.readBytes keys.publicKey 64
  have trlen : tr.length = 64 := H.h256.length_read ..
  have bound : 8 * digestBytes s ≤ 512 := by cases s <;> decide
  have formatted : 16 ≤ fmt.length := by
    simp only [fmt, formatMessage, List.length_append, Keccak.length_bytesToBitsLE,
      List.length_cons]
    omega
  have rep : K.representativeFromTr tr fmt = H.representativeFromTr tr fmt :=
    congrArg Keccak.bytesToBitsLE <| read_off_rows H seen table _ (by
      rw [representativeInput, List.length_append, Keccak.length_bytesToBitsLE, trlen]
      omega) _
  have mlen : (H.representativeFromTr tr fmt).length = 512 := by
    rw [Xofs.representativeFromTr, Keccak.length_bytesToBitsLE, H.h256.length_read]
  have mask : K.h256.read (maskSeedInput ((H.expandKeySeed s seed).drop 96) rnd
      (H.representativeFromTr tr fmt)) 64 =
      H.h256.read (maskSeedInput ((H.expandKeySeed s seed).drop 96) rnd
        (H.representativeFromTr tr fmt)) 64 :=
    read_off_rows H seen table _ (by
      rw [length_maskSeedInput, mlen]
      omega) _
  have matrix : K.expandA s rho.toList = some sk.A :=
    (Xofs.expandA_congr (K := K) (H := H) rfl s rho.toList).trans hA
  simp only [Xofs.startSigning, Xofs.startSigningWithSeed, Xofs.startDecodedSigning, dec,
    matrix, hA, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
  refine ⟨by rw [rep, mask], ?_⟩
  rintro _ ⟨⟩
  exact ⟨mlen, H.h256.length_read ..⟩

private theorem prepare_off_rows (H : Xofs) {s : Level} (seen : List Bool → ℕ)
    (table : digestRows s → FixedBytes 221) (A : PublicMatrix s) {seed : List Byte}
    (hlen : seed.length = 64) (κ : ℕ) :
    (H.withExpansionRows s seen table).prepareAttempt s A seed κ = H.prepareAttempt s A seed κ := by
  obtain ⟨v, rfl⟩ := FixedBytes.exists_toList hlen
  have raw (nonce n : ℕ) : (H.withExpansionRows s seen table).h256.readBytes
      (nonceInput v.toList nonce) n = H.h256.readBytes (nonceInput v.toList nonce) n := by
    apply H.h256.read_fill_of_notMem
    intro h
    obtain ⟨d, _, he⟩ := Finset.mem_image.mp h
    exact nonceInput_ne_digestInput v nonce (FixedBytes.length_toList d) he.symm
  simp only [Xofs.prepareAttempt, Xofs.expandMask, raw]

private theorem digest_off_rows (H : Xofs) {s : Level} (seen : List Bool → ℕ)
    (table : digestRows s → FixedBytes 221) (w : Fin s.params.k → Fin 256 → ℤ)
    {μ : List Bool} (hm : μ.length = 512) :
    (H.withExpansionRows s seen table).commitmentDigest s w μ = H.commitmentDigest s w μ := by
  apply H.h256.read_fill_of_notMem
  intro h
  obtain ⟨d, _, he⟩ := Finset.mem_image.mp h
  exact commitmentInput_ne_digestInput w hm (FixedBytes.length_toList d) he.symm

/-- Continue the 814-attempt loop after the initial attempt `0` has returned `result`. -/
@[expose] def afterAttempt {s : Level} (K : Xofs) (st : SigningState s)
    (result : Option (Option (List Byte))) : Option (List Byte) := do
  let answer ← result
  match answer with
  | some sig => return sig
  | none => firstAccepted s.params.ℓ (K.attempt s st.sk st.A st.μ st.maskSeed) 813 s.params.ℓ

private theorem firstAccepted_initial (K : Xofs) {s : Level} (st : SigningState s) :
    firstAccepted s.params.ℓ (K.attempt s st.sk st.A st.μ st.maskSeed) 814 0 =
      afterAttempt K st (K.attempt s st.sk st.A st.μ st.maskSeed 0) := by
  rw [firstAccepted, signingRetryLoop]
  simp only [id_bind_eq, id_pure_eq, id_eq, afterAttempt, Nat.zero_add]
  cases K.attempt s st.sk st.A st.μ st.maskSeed 0 with
  | none => rfl
  | some r => cases r <;> rfl

/-- Answer the distinguished first request by feeding fresh bytes into its actual first
Algorithm 29 expansion. The returned table is used by all later signing calls and verification.
Malformed requests return the FIPS error. A rejected response retries with the next counter. -/
@[expose] noncomputable def Xofs.refreshFirstSign (H : Xofs) (s : Level) (seen : List Bool → ℕ)
    (bytes : List Byte) (q : SigningQuery) (rnd : FixedBytes 32)
    (table : digestRows s → FixedBytes 221) :
    PMF ((digestRows s → FixedBytes 221) × Option (List Byte)) :=
  if q.context.length ≤ 255 then
    match H.startSigning s bytes (formatMessage q.message q.context) rnd with
    | none => PMF.pure (table, none)
    | some st =>
      let prep := H.prepareAttempt s st.A st.maskSeed 0
      let w := highBitsVec s.params prep.product
      let d := H.commitmentDigest s w st.μ
      let key := expansionRow s d (length_commitmentDigest (H := H) s w st.μ)
      (PMF.uniformOfFintype (FixedBytes 221)).map fun fresh =>
        let updated := Function.update table key fresh
        let K := H.withExpansionRows s seen updated
        let tape := (H.h256.read key (seen key) ++ List.ofFn fresh).take 221
        let result :=
          finishSigningAttempt s st.sk prep.mask prep.product d (sampleInBallBytes s tape)
        (updated, afterAttempt K st result)
  else PMF.pure (table, none)

private theorem refreshFirstSign_bind {α : Type} {H : Xofs} {s : Level} {seed : FixedBytes 32}
    {keys : KeyPair} (hg : H.keyGen s seed = some keys) (seen : List Bool → ℕ)
    (q : SigningQuery) (rnd : FixedBytes 32)
    (post : (digestRows s → FixedBytes 221) → Option (List Byte) → PMF α) :
    ((PMF.uniformOfFintype _).bind fun table =>
      (H.refreshFirstSign s seen keys.secretKey q rnd table).bind fun (t, ans) => post t ans) =
      (PMF.uniformOfFintype _).bind fun t => post t ((H.withExpansionRows s seen t).sign s
        keys.secretKey q.message q.context rnd) := by
  by_cases hc : q.context.length ≤ 255
  · cases hs : H.startSigning s keys.secretKey (formatMessage q.message q.context) rnd with
    | none =>
      refine congrArg (PMF.bind _) (funext fun t => ?_)
      simp [Xofs.refreshFirstSign, hc, hs, Xofs.sign, Xofs.signInternal, Xofs.runSigning,
        (startSigning_off_rows hg seen t q rnd).1.trans hs]
    | some st =>
      let prep := H.prepareAttempt s st.A st.maskSeed 0
      let w := highBitsVec s.params prep.product
      let d := H.commitmentDigest s w st.μ
      let key := expansionRow s d (length_commitmentDigest (H := H) s w st.μ)
      let run := fun t => post t ((H.withExpansionRows s seen t).sign s
        keys.secretKey q.message q.context rnd)
      have uniform := PMF.uniformOfFintype_bind_bind_adaptiveUpdate (fun _ => key)
        (fun _ _ => rfl) run
      refine Eq.trans (congrArg (PMF.bind _) (funext fun t => ?_)) uniform
      simp only [Xofs.refreshFirstSign, hc, ite_true, hs, PMF.bind_map]
      refine congrArg (PMF.bind _) (funext fun fresh => ?_)
      let updated := Function.update t key fresh
      let K := H.withExpansionRows s seen updated
      obtain ⟨hk, shape⟩ := startSigning_off_rows hg seen updated q rnd
      obtain ⟨hμ, hmask⟩ := shape st hs
      have sample : K.sampleInBall s d = sampleInBallBytes s
          ((H.h256.read key (seen key) ++ List.ofFn fresh).take 221) :=
        congrArg (sampleInBallBytes s)
          (Function.update_self key fresh t ▸
            H.h256.read_fill_window seen updated key (n := 221) (Nat.le_add_left ..))
      refine congrArg (post updated) (Eq.symm ?_)
      change K.sign s keys.secretKey q.message q.context rnd = _
      have start : K.startSigning s keys.secretKey (formatMessage q.message q.context) rnd =
          some st := hk.trans hs
      simp only [Xofs.sign, hc, guard, ↓reduceIte, Option.pure_def, Option.bind_eq_bind,
        Option.bind_some, Xofs.signInternal, Xofs.runSigning, Xofs.signingRetries, start]
      change firstAccepted s.params.ℓ (K.attempt s st.sk st.A st.μ st.maskSeed) 814 0 = _
      rw [firstAccepted_initial]
      dsimp only [Xofs.attempt, Xofs.attemptWithMask]
      rw [← Xofs.prepareAttempt, prepare_off_rows H seen updated st.A hmask 0,
        digest_off_rows H seen updated w hμ, sample]
  · exact congrArg (PMF.bind _) (funext fun t => by simp [Xofs.refreshFirstSign, hc, Xofs.sign])

/-- The continuation of an actual signing request. It receives the byte reply or failure
and can make more randomized, adaptive signing requests before returning its forgery. -/
abbrev SigningContinuation := Xofs → List Byte → Option (List Byte) →
  ProbOracleComp (fun _ : SigningQuery => Option (List Byte)) Forgery

/-- Deliver the first signing reply, log its successful triple, then run the remaining
chosen-message program and check freshness and verification under the same XOFs. -/
@[expose] noncomputable def Xofs.continueFirstSigning (K : Xofs) (s : Level) (keys : KeyPair)
    (q : SigningQuery) (ans : Option (List Byte)) (next : SigningContinuation) : Game :=
  (ProbOracleComp.runWith (K.signingOracle s keys.secretKey) (next K keys.publicKey ans)
    (q.logReply ans [])).map fun (f, log) => K.winsForgery s keys.publicKey f log

private theorem first_request {State : Type} (K : Xofs) (s : Level)
    (choose : List Byte → ProbComp (SigningQuery × State)) (next : State → SigningContinuation) :
    K.sufCmaGame s (fun pk => do
      let (q, st) ← ProbOracleComp.sample (choose pk)
      let reply ← ProbOracleComp.query q
      next st K pk reply) =
    K.keyExperiment s fun keys => (choose keys.publicKey).eval.bind fun (q, st) =>
      (PMF.uniformOfFintype (FixedBytes 32)).bind fun rnd =>
        K.continueFirstSigning s keys q (K.sign s keys.secretKey q.message q.context rnd)
          (next st) := by
  refine congrArg (K.keyExperiment s) (funext fun keys => ?_)
  simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
  refine congrArg (PMF.bind _) (funext fun ⟨q, st⟩ => ?_)
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query, Xofs.signingOracle,
    pmf_norm, Xofs.continueFirstSigning, Xofs.signAndLog]

/-- Refresh the Algorithm 29 row in the first signing request of a chosen-message run.
The adversary chooses the query from the generated public key and earlier raw SHAKE256
prefixes. The oracle draws a uniform hedge. The refreshed bytes drive the first attempt
with counter zero. Rejection executes the remaining 813 attempts; success or failure is
delivered to the continuation with the actual signing log. Subsequent signing and final
verification use the updated table. The raw-prefix view is classical. -/
theorem refreshFirstRequest_sufCmaGame {State : Type} (H : Xofs) (s : Level) (seen : List Bool → ℕ)
    (choose : (List Bool → List Byte) → List Byte → ProbComp (SigningQuery × State))
    (next : State → SigningContinuation) :
    (H.keyExperiment s fun keys => do
      let (q, st) ← (choose (fun x => H.h256.read x (seen x)) keys.publicKey).eval
      let rnd ← PMF.uniformOfFintype (FixedBytes 32)
      let table ← PMF.uniformOfFintype (digestRows s → FixedBytes 221)
      let (updated, ans) ← H.refreshFirstSign s seen keys.secretKey q rnd table
      (H.withExpansionRows s seen updated).continueFirstSigning s keys q ans (next st)) =
    ((PMF.uniformOfFintype _).bind fun table =>
      let K := H.withExpansionRows s seen table
      K.sufCmaGame s fun pk => do
        let (q, st) ← ProbOracleComp.sample (choose (fun x => K.h256.read x (seen x)) pk)
        let reply ← ProbOracleComp.query q
        next st K pk reply) := by
  let prior := fun x => H.h256.read x (seen x)
  have same (t : digestRows s → FixedBytes 221) :
      (fun x => (H.withExpansionRows s seen t).h256.read x (seen x)) = prior :=
    funext fun _ => H.h256.read_fill_of_le seen t le_rfl
  simp only [same, first_request _ s (choose prior) next, Xofs.keyExperiment, setup_off_rows,
    pmf_norm]
  symm
  rw [PMF.bind_comm]
  refine congrArg (PMF.bind _) (funext fun seed => ?_)
  cases hg : H.keyGen s seed with
  | none => exact PMF.bind_const ..
  | some keys =>
    dsimp only
    rw [PMF.bind_comm]
    refine congrArg (PMF.bind _) (funext fun ⟨q, st⟩ =>
      (PMF.bind_comm ..).trans (congrArg (PMF.bind _) (funext fun rnd =>
        (refreshFirstSign_bind hg seen q rnd fun t ans =>
          (H.withExpansionRows s seen t).continueFirstSigning s keys q ans (next st)).symm)))

end Cslib.Crypto.MLDSA.FIPS204
