/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (test driver)

import CslibFrontier.Crypto.Computational.MLDSA.DigestSigningQueries
import CslibFrontier.Crypto.Computational.MLDSA.ExpandAProgramming
import CslibFrontier.Crypto.Computational.MLDSA.FIPS204Signing
meta import CslibFrontier.Crypto.Computational.MLDSA.ExpandAProgramming
meta import CslibFrontier.Crypto.Computational.MLDSA.FIPS204Signing

/-!
# ML-DSA byte keys, signing and verification

Concrete NIST ACVP key-generation vector, Algorithm 29's signed shuffle and rejection stream,
Algorithm 21/27's canonical hint and signature decoding, Algorithm 22's public-key bit-packing,
and Algorithms 30–34's byte/nibble ordering and exhaustion boundaries.
-/

set_option linter.privateModule false
set_option linter.hashCommand false

open Cslib.Crypto Cslib.Crypto.MLDSA.FIPS204

-- At every standard level the bound counts the public-key rounding correction.
example (s : Level) : MLDSA.compressedSelfTargetRadius s.params 13 =
    match s with
    | .mlDSA44 => 350209
    | .mlDSA65 => 724481
    | .mlDSA87 => 769537 := by
  cases s <;> decide

-- Check low-before-high nibble order, the last accepted coefficient, and exhaustion with
-- 255 accepted coefficients after the final high nibble is rejected.
private def secretPrefixChecks (s : Level) : Bool :=
  let sample : Option (ZMod 8380417 × ZMod 8380417 × ZMod 8380417) :=
    (rejBoundedPoly s (16 :: List.replicate 127 0)).map fun p => (p 0, p 1, p 255)
  let eta : ZMod 8380417 := s.params.η
  sample == some (eta, eta - 1, eta) &&
    (rejBoundedPoly s (List.replicate 127 0 ++ [240])).isNone

#guard secretPrefixChecks .mlDSA44
#guard secretPrefixChecks .mlDSA65
#guard secretPrefixChecks .mlDSA87

-- Start with q itself (rejected), then accept a high-bit-set zero. The byte after the
-- last swapped triple is a sentinel. The shorter prefix contains only 255 accepted triples.
private def matrixStream (n : ℕ) : FixedBytes n := fun i =>
  match i.val with
  | 0 => 1
  | 1 => 224
  | 2 => 127
  | 5 => 128
  | 771 => 99
  | _ => 0

private def matrixStreamCheck : Bool := Id.run do
  let target : Poly := fun _ => 66051
  let (stream, saved) := exchangeRejNTT 894 (matrixStream 894, target)
  let first := (List.ofFn stream).take 9
  let (short, partialSaved) := exchangeRejNTT 768 (matrixStream 768, target)
  return first == [1, 224, 127, 3, 2, 129, 3, 2, 1] && saved 0 == 0 &&
    stream 771 == 99 && (rejNTTPoly (List.ofFn stream)).map (· 255) == some 66051 &&
    (rejNTTPoly (List.ofFn short)).isNone && partialSaved 254 == 0 && partialSaved 255 == 66051

#guard matrixStreamCheck

-- NIST ACVP-Server, ML-DSA-keyGen-FIPS204/internalProjection.json, tgId 1, tcId 1
-- (commit 975de31eb83d87039ec88934fdc47d8c312b892d). Compare a SHAKE256 fingerprint of
-- the complete expected key bytes to keep the fixtures out of the source.
private def keyGenSeed : List Byte := [
    0x71, 0x94, 0xb1, 0x3c, 0x95, 0x23, 0x10, 0x10, 0xaf, 0xd2, 0xc9, 0x09,
    0x99, 0x2b, 0xd2, 0x00, 0x3b, 0xa6, 0xf4, 0x37, 0xc3, 0x88, 0x6b, 0xdb,
    0xe3, 0xf6, 0xb8, 0x67, 0xa1, 0x4b, 0xa1, 0x61]

private def publicKeyFingerprint : List Byte := [
    0x0d, 0xb3, 0x22, 0x35, 0x94, 0xa1, 0xfc, 0xe8, 0xdb, 0x48, 0xc8, 0xf1,
    0x79, 0x36, 0x11, 0xa1, 0x7f, 0xcc, 0x00, 0x06, 0xff, 0xea, 0x26, 0xcf,
    0x70, 0x94, 0xd8, 0x32, 0x50, 0x37, 0x28, 0x8f]

private def secretKeyFingerprint : List Byte := [
    0xb2, 0xfc, 0xe5, 0xa6, 0xc1, 0xc6, 0xa3, 0x65, 0x20, 0x6e, 0xdc, 0x65,
    0x52, 0x20, 0x41, 0x45, 0x9d, 0xbd, 0xcd, 0x23, 0xde, 0x69, 0x8d, 0x5b,
    0x8b, 0xa9, 0x61, 0x04, 0x3c, 0x1f, 0x13, 0x62]

private def keyGenVectorCheck : Option Bool := do
  let keys ← keyGen .mlDSA44 fun i => keyGenSeed[i.val]!
  let sk ← decodePrivate .mlDSA44 keys.secretKey
  return Keccak.shake256 keys.publicKey 32 == publicKeyFingerprint &&
    Keccak.shake256 keys.secretKey 32 == secretKeyFingerprint &&
    sk.encode == keys.secretKey

#guard keyGenVectorCheck == some true
#guard (sign .mlDSA44 [] [] [] (fun _ => 0)).isNone

-- Fast synthetic XOF witnessing positive-path byte-level Algorithm 2/3 signing and verification
-- (exact 255-byte context acceptance vs 256-byte signing `none`, valid-signature `some true`,
-- mismatched-context `some false`, and 256-byte verify `some false` per the 2026-02-23 NIST
-- FIPS 204 Section 5.3 Algorithm 3 Step 2 erratum, distinct from XOF exhaustion `none`).
private def constantStream (value : List Bool → Byte) : ExtendableOutput where
  read x n := List.replicate n (value x)
  length_read _ _ := List.length_replicate
  take_read _ _ _ h := by simp [Nat.min_eq_left h]

private def syntheticSigningXofs : Xofs where
  h128 := constantStream (fun _ => 0)
  h256 := constantStream fun x =>
    if x.length == 528 then 0x22
    else
      let h := x.foldl (fun acc b => (acc * 3 + if b then 1 else 0) % 31) 0
      Fin.ofNat 256 (0x20 + h)

private def syntheticSignVerifyCheck : Option Bool := do
  let keys ← syntheticSigningXofs.keyGen .mlDSA44 (fun _ => 0)
  let msg := [true, false, true]
  let ctx := List.replicate 255 11
  let σ ← syntheticSigningXofs.sign .mlDSA44 keys.secretKey msg ctx (fun _ => 0)
  let exhausted : Xofs := ⟨constantStream (fun _ => 255), constantStream (fun _ => 255)⟩
  return ctx.length == 255 && (11 :: ctx).length == 256 &&
    (syntheticSigningXofs.sign .mlDSA44 keys.secretKey msg (11 :: ctx) (fun _ => 0)).isNone &&
    syntheticSigningXofs.verify .mlDSA44 keys.publicKey msg ctx σ == some true &&
    syntheticSigningXofs.verify .mlDSA44 keys.publicKey msg [11] σ == some false &&
    syntheticSigningXofs.verify .mlDSA44 keys.publicKey msg (11 :: ctx) σ == some false &&
    (exhausted.verify .mlDSA44 keys.publicKey msg ctx σ).isNone &&
    exhausted.verify .mlDSA44 keys.publicKey msg (11 :: ctx) σ == some false

#guard syntheticSignVerifyCheck == some true

-- Independent SHAKE256(0^256) expansion followed by the FIPS 204 Algorithm 29 shuffle.
private def zeroDigestCheck : Option Bool := do
  let c ← sampleInBall .mlDSA44 (List.replicate 32 0)
  let support (v : ZMod 8380417) := ((List.finRange 256).filter fun i => c i == v).map Fin.val
  return support 1 ==
      [5, 17, 23, 29, 30, 34, 51, 54, 59, 67, 88, 113, 127, 141, 147, 231, 233, 236, 248] &&
    support (-1) ==
      [18, 25, 38, 48, 70, 79, 86, 87, 98, 100, 114, 116, 129, 173, 195, 213, 219, 242, 244, 253]

#guard zeroDigestCheck == some true

private def signature (digest : List Byte) (hint : List Byte) : List Byte :=
  digest ++ List.replicate 2304 0 ++ hint

private def digest44 : List Byte := (List.finRange 32).map (fun i => Fin.ofNat 256 i.val)

#guard (sigDecode .mlDSA44 (signature digest44 (List.replicate 84 0))).map (·.digest) ==
  some digest44
#guard (sigDecode .mlDSA44 (signature digest44 (List.replicate 83 0))).isNone
-- Index 7 is used twice in the first row. A nonzero unused byte is also invalid.
#guard (sigDecode .mlDSA44 (signature digest44
  ([7, 7] ++ List.replicate 78 0 ++ [2, 2, 2, 2]))).isNone
#guard (sigDecode .mlDSA44 (signature digest44 (1 :: List.replicate 83 0))).isNone

#guard verify .mlDSA44 [] [] [] [] == some false
#guard verify .mlDSA44 [] [] (List.replicate 256 0) [] == some false

-- Concrete FIPS 202 SHAKE `verify` and `verifyWithExpansion` boundary check at `|ctx| = 255`
-- vs `|ctx| = 256` across all three FIPS 204 security levels on a well-formed encoded public key
-- and valid accepting signature (`A = 0, t = 0, z = 0, h = 0`), distinguishing Step 2
-- overlong-context rejection (`some false`) from Appendix C XOF exhaustion (`none`).
private def concreteVerifyContextBoundaryCheck (s : Level) : Bool :=
  let pk := encodePublic s (List.replicate 32 0) (fun _ _ => 0)
  let msg := [true, false, true, true]
  let ctx255 := List.replicate 255 0x42
  let ctx256 := 0x42 :: ctx255
  let μ := messageRepresentative pk (formatMessage msg ctx255)
  let d := commitmentDigest s (fun _ _ => 0) μ
  let sig := encodeSignature s ⟨d, fun _ _ => 0, fun _ _ => false⟩
  let zeroMatrix : PublicMatrix s := fun _ _ _ => 0
  ctx255.length == 255 && ctx256.length == 256 &&
    verifyWithExpansion s (fun _ => some zeroMatrix) pk msg ctx255 sig == some true &&
    verifyWithExpansion s (fun _ => some zeroMatrix) pk msg ctx256 sig == some false &&
    (verifyWithExpansion s (fun _ => none) pk msg ctx255 sig).isNone &&
    verifyWithExpansion s (fun _ => none) pk msg ctx256 sig == some false &&
    verify s pk msg ctx256 sig == some false

#guard concreteVerifyContextBoundaryCheck .mlDSA44
#guard concreteVerifyContextBoundaryCheck .mlDSA65
#guard concreteVerifyContextBoundaryCheck .mlDSA87

-- The ten-bit coefficients 0, 1, 1023 and 2 cross byte boundaries. The first two
-- distinguish the rounding tie at 4096 from its successor.
#guard ((encodePublic .mlDSA44 (List.replicate 32 0) fun _ i =>
    match i.val with
    | 0 => 4096 | 1 => 4097 | 2 => -1 | 3 => 16384 | _ => 0).drop 32).take 5 ==
  [0, 4, 240, 191, 0]

-- Algorithm 32 appends the column before the row. Adjacent addresses, bit-length variants
-- and longer reads exercise the same XOF that the verifier and an outside caller receive.
private def matrixAddressChecks : Bool := Id.run do
  let rho : List Byte := List.replicate 32 11
  let base := Xofs.mk (constantStream fun _ => 77) (constantStream fun _ => 88)
  let H := base.withMatrixPrefixes .mlDSA65 rho fun i j _ => Fin.ofNat 256 (16 * i.val + j.val)
  let input := rho ++ [2, 5]
  let x := Keccak.bytesToBitsLE input
  return (H.h128.readBytes input 896).drop 893 == [82, 77, 77] &&
    H.h128.readBytes (rho ++ [5, 2]) 1 == [77] &&
    H.h128.readBytes (rho ++ [2, 3]) 1 == [50] &&
    H.h128.read (x ++ [false]) 1 == [77] && H.h256.read x 1 == [88]

#guard matrixAddressChecks

-- External-module transparency witnesses for exposed `matrixCellAt` and `programMatrixPrefixes`:
-- `matrixCellAt` computes on concrete inputs and `programMatrixPrefixes` unfolds entrywise to
-- `exchangeRejNTT 894` (preserving unconsumed trailing bytes past the 256th accepted sample).
example (s : Level) (t : MatrixPrefixes s) (A : PublicMatrix s)
    (i : Fin s.params.k) (j : Fin s.params.ℓ) :
    programMatrixPrefixes s t A i j =
        (exchangeRejNTT 894 (t i j, fromNTTEquiv.symm (A i j))).1 ∧
      matrixCellAt .mlDSA44 [] [] = none ∧
      matrixCellAt .mlDSA44 [11]
        (matrixAddress (s := .mlDSA44) [11] (⟨0, by decide⟩, ⟨0, by decide⟩)) =
        some (⟨0, by decide⟩, ⟨0, by decide⟩) :=
  ⟨rfl, by decide, by decide⟩

#guard programMatrixPrefixes .mlDSA44 (fun _ _ => matrixStream 894) (fun _ _ _ => 66051)
    ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨771, by decide⟩ == 99

-- A single marked SHAKE256 address checks the little-endian nonce encoding `[1, 0]` in
-- both Algorithm 33 (`expandS`) and Algorithm 34 (`expandMask`).
private def markedNonce : Xofs :=
  let address := Keccak.bytesToBitsLE (List.replicate 64 0 ++ [1, 0])
  ⟨constantStream (fun _ => 0), constantStream (fun x => if x = address then 1 else 0)⟩

#guard (markedNonce.expandS .mlDSA44 (List.replicate 64 0)).map (fun p => p.1 ⟨1, by decide⟩ 0) ==
  some 1
#guard ((markedNonce.expandMask .mlDSA44 (List.replicate 64 0) 1).get ⟨0, by decide⟩).get 0 ==
  65279

-- Algorithm 32 (`Xofs.expandA`) absorbs `ρ || col || row` and applies `fromNTT`: marking
-- `ρ ++ [1, 0]` (`col = 1, row = 0`) with byte `1` (`nttCandidate 1 1 1 = 65793`) populates cell
-- `(row = 0, col = 1)` as constant polynomial `[65793, 0, ...]` while leaving `(row = 1, col = 0)`
-- zero. Algorithm 33 (`Xofs.expandS`) offsets `s₂[0]` to nonce `ℓ = 4` (`[4, 0]`, distinct from
-- `s₁[0]` at `[0, 0]`).
private def markedExpandA : Xofs :=
  let addrCol1Row0 := Keccak.bytesToBitsLE (List.replicate 32 7 ++ [1, 0])
  ⟨constantStream (fun x => if x = addrCol1Row0 then 1 else 0), constantStream (fun _ => 0)⟩

private def markedNonceS2 : Xofs :=
  let addrNonce4 := Keccak.bytesToBitsLE (List.replicate 64 0 ++ [4, 0])
  ⟨constantStream (fun _ => 0), constantStream (fun x => if x = addrNonce4 then 1 else 0)⟩

#guard (markedExpandA.expandA .mlDSA44 (List.replicate 32 7)).map
    (fun A => (A ⟨0, by decide⟩ ⟨1, by decide⟩ 0,
               A ⟨0, by decide⟩ ⟨1, by decide⟩ 1,
               A ⟨1, by decide⟩ ⟨0, by decide⟩ 0)) ==
  some (65793, 0, 0)

#guard (markedNonceS2.expandS .mlDSA44 (List.replicate 64 0)).map
    (fun p => (p.2 ⟨0, by decide⟩ 0, p.1 ⟨0, by decide⟩ 0)) ==
  some (1, 2)

example :
    markedExpandA.h128.readBytes (List.replicate 32 7 ++ [1, 0]) 1 = [1] ∧
    markedExpandA.h128.readBytes (List.replicate 32 7 ++ [0, 1]) 1 = [0] ∧
    markedNonceS2.h256.readBytes (nonceInput (List.replicate 64 0)
      (Level.mlDSA44.params.ℓ + 0)) 1 = [1] ∧
    markedNonceS2.h256.readBytes (nonceInput (List.replicate 64 0) 0) 1 = [0] := by
  decide +kernel

-- An XOF returning 0xff on every stream makes the matrix and the Algorithm 29 sampler
-- exhaust their bounded reads. Both failures must propagate through the FIPS code.
private def allOnesXof := constantStream (fun _ => 255)

#guard ((Xofs.mk allOnesXof allOnesXof).keyGen .mlDSA44 (fun _ => 0)).isNone
#guard ((Xofs.mk allOnesXof allOnesXof).sampleInBall .mlDSA87 []).isNone

-- Different 32-byte seeds can expand to the same sparse polynomial. Preserve their
-- eight exposed sign bytes while filling each rejection tape with zero bytes.
private def collidingExpansionRows : Option Bool := do
  let a := List.replicate 32 (0 : Byte)
  let b := (1 : Byte) :: List.replicate 31 0
  let rows : Finset (List Bool) := {Keccak.bytesToBitsLE a, Keccak.bytesToBitsLE b}
  let background := constantStream (fun _ => 247)
  let H : Xofs := ⟨background, background.fill (rows := rows) (width := 221)
    (fun _ => 8) (fun _ _ => 0)⟩
  let c ← H.sampleInBall .mlDSA44 a
  let c' ← H.sampleInBall .mlDSA44 b
  return a != b && c == c' && H.h256.readBytes a 9 == List.replicate 8 247 ++ [0] &&
    H.h256.readBytes [] 9 == List.replicate 9 247

#guard collidingExpansionRows == some true

-- Cross-module unfolding (`@[expose]`) checks for all 11 exposed `FIPS204Signing` defs:
-- `firstAccepted`, `Xofs.signInternal`, `expandMaskReads`, `signingQueries`,
-- `Xofs.signInternalReads`, `Xofs.signingOracle`, `Xofs.runSigningForger`,
-- `Xofs.extractLoggedDigest`, `Xofs.sufCmaGame`, `digestRows`, and `Xofs.refreshFirstSign`.
example :
    firstAccepted 2 (fun k => if k < 4 then some none else some (some [Fin.ofNat 256 k])) 5 0 =
      some [4] := by
  unfold firstAccepted signingRetryLoop
  rfl

example (H : Xofs) (s : Level) (bytes : List Byte) (formatted : List Bool)
    (rnd : FixedBytes 32) :
    H.signInternal s bytes formatted rnd = (do
      let sk ← decodePrivate s bytes
      let matrix ← H.expandA s sk.rho
      let μ := H.representativeFromTr sk.tr formatted
      let maskSeed := H.h256.read (maskSeedInput sk.key rnd μ) 64
      H.signingRetries s sk matrix μ (H.expandMask s maskSeed)) ∧
    H.signInternal .mlDSA44 [] formatted rnd = none := by
  refine ⟨?_, ?_⟩
  · unfold Xofs.signInternal Xofs.runSigning Xofs.startSigning
      Xofs.startSigningWithSeed Xofs.startDecodedSigning
    cases decodePrivate s bytes with
    | none => rfl
    | some sk =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      cases H.expandA s sk.rho <;> rfl
  · unfold Xofs.signInternal Xofs.runSigning Xofs.startSigning
      Xofs.startSigningWithSeed Xofs.startDecodedSigning
    rfl

example (s : Level) (seed : List Byte) (κ : ℕ) :
    expandMaskReads s seed κ =
      Vector.ofFnM fun i : Fin s.params.ℓ => do
        let bytes ← Cslib.OracleComp.query
          ⟨Keccak.bytesToBitsLE (nonceInput seed (κ + i.val)), maskPolyBytes s⟩
        return decodeMaskRow s bytes := by
  unfold expandMaskReads
  rfl

example {R : Type} (s : Level) (sk : PrivateKey s) (A : PublicMatrix s) (μ : List Bool)
    (seed : List Byte) (reply : Option (List Byte) → R) (fuel κ : ℕ) :
    signingQueries s sk A μ seed reply 0 κ = pure (reply none) ∧
    signingAttemptReads s sk A μ seed κ = (do
      let masks ← expandMaskReads s seed κ
      let prep := AttemptCommitment.ofMask s A (MLDSA.ringVectorCoeffs masks)
      let digest ← Cslib.OracleComp.query
        ⟨commitmentInput s (MLDSA.highBitsVec s.params prep.product) μ, digestBytes s⟩
      let stream ← Cslib.OracleComp.query ⟨Keccak.bytesToBitsLE digest, 221⟩
      return finishSigningAttempt s sk prep.mask prep.product digest
        (sampleInBallBytes s stream)) ∧
    signingQueries s sk A μ seed reply (fuel + 1) κ = (do
      match ← signingAttemptReads s sk A μ seed κ with
      | none => pure (reply none)
      | some (some sig) => pure (reply (some sig))
      | some none => signingQueries s sk A μ seed reply fuel (κ + s.params.ℓ)) := by
  refine ⟨by unfold signingQueries signingRetryLoop; rfl,
    by unfold signingAttemptReads; rfl, ?_⟩
  simp only [signingQueries, signingRetryLoop]
  congr 1
  funext r
  rcases r with _ | (_ | sig) <;> rfl

example {R : Type} (H : Xofs) (s : Level) (key : List Byte) (formatted : List Bool)
    (rnd : FixedBytes 32) (reply : Option (List Byte) → R) :
    H.signInternalReads .mlDSA44 [] formatted rnd reply = pure (reply none) ∧
    H.signInternalReads s key formatted rnd reply =
      (match decodePrivate s key with
      | none => pure (reply none)
      | some sk =>
        match H.expandA s sk.rho with
        | none => pure (reply none)
        | some A => do
          let representative ← Cslib.OracleComp.query ⟨representativeInput sk.tr formatted, 64⟩
          let μ := Keccak.bytesToBitsLE representative
          let seed ← Cslib.OracleComp.query ⟨maskSeedInput sk.key rnd μ, 64⟩
          signingQueries s sk A μ seed reply 814 0) := by
  refine ⟨?_, ?_⟩
  · unfold Xofs.signInternalReads; rfl
  · unfold Xofs.signInternalReads; rfl

example (H : Xofs) (s : Level) (bytes : List Byte) (A : PublicMatrix s) (f : Forgery)
    (log : List Forgery) :
    H.extractLoggedDigest s bytes A f log =
      (log.find? fun g => g.signature.take (digestBytes s) == f.signature.take (digestBytes s))
        >>= H.extractRepeatedDigest s bytes A f := by
  unfold Xofs.extractLoggedDigest
  rfl

example (s : Level) :
    Keccak.bytesToBitsLE (FixedBytes.toList (n := digestBytes s) (fun _ => 0)) ∈ digestRows s := by
  unfold digestRows
  exact Finset.mem_image.mpr ⟨fun _ => 0, Finset.mem_univ _, rfl⟩

example (H : Xofs) (s : Level) (sk : List Byte) (q : SigningQuery) (log : List Forgery)
    (keys : KeyPair) (adv : SigningForger) :
    H.signingOracle s sk q log =
        (Cslib.Probability.PMF.uniformOfFintype (FixedBytes 32)).map (fun rnd =>
          let sig := H.sign s sk q.message q.context rnd
          (sig, q.logReply sig log)) ∧
      H.runSigningForger s keys adv =
        (Cslib.OracleComp.interpret
          (Cslib.OracleComp.sumHandler (fun n => StateT.lift (Cslib.ProbComp.unifFin n))
            fun q log =>
              H.signAndLog s keys.secretKey q log <$>
                Cslib.OracleComp.replicateFin 32 (Cslib.ProbComp.unifFin 255))
          (adv keys.publicKey)).run [] ∧
      H.sufCmaGame s adv =
        H.keyExperiment s (fun keys =>
          (Cslib.ProbOracleComp.runWith (H.signingOracle s keys.secretKey)
            (adv keys.publicKey) []).map fun (f, log) =>
              H.winsForgery s keys.publicKey f log) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Xofs.signingOracle Xofs.signAndLog; rfl
  · unfold Xofs.runSigningForger; rfl
  · unfold Xofs.sufCmaGame; rfl

example (H : Xofs) (s : Level) (seen : List Bool → ℕ) (bytes : List Byte) (q : SigningQuery)
    (hq : q.context.length ≤ 255) (rnd : FixedBytes 32)
    (table : digestRows s → FixedBytes 221) :
    H.refreshFirstSign s seen bytes ⟨List.replicate 256 0, []⟩ rnd table = PMF.pure (table, none) ∧
    H.refreshFirstSign .mlDSA44 seen [] ⟨[], []⟩ rnd (fun _ => 0) =
      PMF.pure ((fun _ => 0), none) ∧
    H.refreshFirstSign s seen bytes q rnd table =
      match H.startSigning s bytes (formatMessage q.message q.context) rnd with
      | none => PMF.pure (table, none)
      | some st =>
        let prep := H.prepareAttempt s st.A st.maskSeed 0
        let w := MLDSA.highBitsVec s.params prep.product
        let d := H.commitmentDigest s w st.μ
        let key := expansionRow s d (length_commitmentDigest (H := H) s w st.μ)
        (Cslib.Probability.PMF.uniformOfFintype (FixedBytes 221)).map fun fresh =>
          let updated := Function.update table key fresh
          let K := H.withExpansionRows s seen updated
          let tape := (H.h256.read key (seen key) ++ List.ofFn fresh).take 221
          let result :=
            finishSigningAttempt s st.sk prep.mask prep.product d (sampleInBallBytes s tape)
          (updated, afterAttempt K st result) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold Xofs.refreshFirstSign
    have hnot : ¬ (List.replicate 256 (0 : Byte)).length ≤ 255 := by
      rw [List.length_replicate]; decide
    exact ite_eq_right_iff.mpr fun h => absurd h hnot
  · unfold Xofs.refreshFirstSign Xofs.startSigning Xofs.startSigningWithSeed
    have hle : (([] : List Byte).length : ℕ) ≤ 255 := by decide
    rw [ite_eq_left_iff.mpr fun h => absurd hle h]
    rfl
  · unfold Xofs.refreshFirstSign
    exact ite_eq_left_iff.mpr fun h => absurd hq h

section DigestSigningQueries

open Cslib Cslib.Crypto.MLDSA

-- The digest-register signing programs unfold across the `module` boundary.
example (H : Xofs) (s : Level) (sk : PrivateKey s) (A : PublicMatrix s)
    (μ : List.Vector Bool 512) (mask : ℕ → Vector (Vector (ZMod 8380417) 256) s.params.ℓ)
    (fuel nonce : ℕ) :
    H.retryDigestQueries s sk A μ mask fuel nonce =
      Option.join <$> (List.finRange fuel).findSomeM? fun i =>
        attemptQuery H s sk A μ.toList (ringVectorCoeffs (mask (nonce + i.val * s.params.ℓ))) :=
  rfl

example (H : Xofs) (s : Level) (D) (tr : List Byte) (fmt : List Bool)
    (h : (representativeInput tr fmt).length ≠ s.commitmentInputBits) :
    (OracleComp.evalPure D (representativeQuery H s tr fmt)).toList =
      H.representativeFromTr tr fmt := by
  simp only [representativeQuery, h, ↓reduceIte]
  rfl

example (H : Xofs) (s : Level) (key : List Byte) (q : SigningQuery) (rnd : FixedBytes 32) :
    H.signDigestQueries s key q rnd = H.signDigestQueriesWithMask s key q
      (fun sk μ => H.h256.read (maskSeedInput sk.key rnd μ) 64) (H.expandMask s) :=
  rfl

example {α : Type} (H : Xofs) (s : Level) (key : List Byte) (q : SigningQuery)
    (prepare : PrivateKey s → List Bool → α)
    (expand : α → ℕ → Vector (Vector (ZMod 8380417) 256) s.params.ℓ)
    (hq : 255 < q.context.length) :
    H.signDigestQueriesWithMask s key q prepare expand = pure none := by
  simp [Xofs.signDigestQueriesWithMask, Nat.not_le.mpr hq]

example (H : Xofs) (s : Level) (pk : List Byte) (f : Forgery) (hf : 255 < f.context.length) :
    H.verifyDigestQueries s pk f = pure (some false) := by
  simp [Xofs.verifyDigestQueries, hf]

end DigestSigningQueries

section DecodePrivateRange

open Cslib Cslib.Crypto.MLDSA

private def allFFPrivateKey (s : Level) : List Byte :=
  let width := (2 * s.params.η).log2 + 1
  List.replicate
    (128 + 32 * width * s.params.ℓ + 32 * width * s.params.k + 32 * 13 * s.params.k) 0xFF

#guard (decodePrivate .mlDSA44 (allFFPrivateKey .mlDSA44)).isNone
#guard (decodePrivate .mlDSA65 (allFFPrivateKey .mlDSA65)).isNone
#guard (decodePrivate .mlDSA87 (allFFPrivateKey .mlDSA87)).isNone

private theorem bytesToBitsLE_replicate_ff (m : ℕ) :
    Keccak.bytesToBitsLE (List.replicate m 0xFF) = List.replicate (8 * m) true := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [List.replicate_succ, Keccak.bytesToBitsLE, List.flatMap_cons]
    change Keccak.byteBitsLE 0xFF ++ Keccak.bytesToBitsLE (List.replicate m 0xFF) = _
    rw [show Keccak.byteBitsLE 0xFF = List.replicate 8 true by decide, ih, ← List.replicate_add]
    congr 1
    omega

private theorem lsbValue_replicate_true (w : ℕ) :
    BitString.lsbValue (List.replicate w true) = 2 ^ w - 1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    rw [List.replicate_succ, BitString.lsbValue, ih]
    have hpos : 1 ≤ 2 ^ w := Nat.one_le_two_pow
    simp only [Bool.toNat_true]
    omega

private theorem unpackSigned_replicate_ff_zero {rows width upper m : ℕ}
    (hr : 0 < rows) (hm : 32 * width * rows ≤ m) :
    ((unpackSigned rows width upper (List.replicate m 0xFF)).get ⟨0, hr⟩).get 0 =
      (upper : ZMod 8380417) - ((2 ^ width - 1 : ℕ) : ZMod 8380417) := by
  have hget {n : ℕ} {α : Type} (f : Fin n → α) (i : Fin n) : (Vector.ofFn f).get i = f i :=
    Vector.getElem_ofFn i.isLt
  unfold unpackSigned
  dsimp only
  rw [hget, hget, List.take_replicate, Nat.min_eq_left hm, bytesToBitsLE_replicate_ff]
  simp only [Fin.val_zero, mul_zero, add_zero, zero_add, Nat.sub_zero, Array.toList_extract,
    List.toList_toArray, List.extract_eq_take_drop, List.drop_zero, List.take_replicate]
  have hlen : width ≤ 8 * (32 * width * rows) := by nlinarith
  rw [Nat.min_eq_left hlen, lsbValue_replicate_true]

-- Exact FIPS 204 Table 2 encoded private-key lengths (2560, 4032, 4896) filled with 0xFF
-- unpack to out-of-range s1/s2 coefficients (-5 or -11) and must be rejected across all levels.
example :
    (allFFPrivateKey .mlDSA44).length = 2560 ∧
    (allFFPrivateKey .mlDSA65).length = 4032 ∧
    (allFFPrivateKey .mlDSA87).length = 4896 ∧
    ∀ s : Level, decodePrivate s (allFFPrivateKey s) = none := by
  refine ⟨by simp only [allFFPrivateKey, List.length_replicate]; decide,
    by simp only [allFFPrivateKey, List.length_replicate]; decide,
    by simp only [allFFPrivateKey, List.length_replicate]; decide, fun s => ?_⟩
  have h0 : 0 < s.params.ℓ := by cases s <;> decide
  have hgt : ¬ |(((s.params.η : ZMod 8380417) -
      ((2 ^ ((2 * s.params.η).log2 + 1) - 1 : ℕ) : ZMod 8380417))).valMinAbs| ≤ s.params.η := by
    cases s <;> decide
  let rem := 32 * ((2 * s.params.η).log2 + 1) * s.params.ℓ +
    32 * ((2 * s.params.η).log2 + 1) * s.params.k + 32 * 13 * s.params.k
  have hdrop : ((((allFFPrivateKey s).drop 32).drop 32).drop 64) = List.replicate rem 0xFF := by
    simp only [allFFPrivateKey, List.drop_replicate]
    exact congrArg (List.replicate · 0xFF) (by dsimp only [rem]; cases s <;> decide)
  have hm : 32 * ((2 * s.params.η).log2 + 1) * s.params.ℓ ≤ rem := by
    dsimp only [rem]
    cases s <;> decide
  by_contra h
  obtain ⟨sk, hd⟩ := Option.ne_none_iff_exists'.mp h
  have hshort := (short_of_decodePrivate hd).1 ⟨0, h0⟩ 0
  have hsk : sk.s₁ = ringVectorCoeffs (unpackSigned s.params.ℓ ((2 * s.params.η).log2 + 1)
      s.params.η ((((allFFPrivateKey s).drop 32).drop 32).drop 64)) := by
    simp only [decodePrivate, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some',
      Option.pure_def, Option.some.injEq] at hd
    obtain ⟨_, _, _, _, rfl⟩ := hd
    rfl
  rw [hsk] at hshort
  change |(((unpackSigned s.params.ℓ ((2 * s.params.η).log2 + 1) s.params.η
      ((((allFFPrivateKey s).drop 32).drop 32).drop 64)).get ⟨0, h0⟩).get 0).valMinAbs| ≤
        s.params.η at hshort
  rw [hdrop, unpackSigned_replicate_ff_zero h0 hm] at hshort
  exact hgt hshort

private def boundaryValidKey (s : Level) : PrivateKey s where
  rho := List.replicate 32 0x11
  key := List.replicate 32 0x22
  tr := List.replicate 64 0x33
  s₁ := fun _ j =>
    if j.val % 2 = 0 then (s.params.η : ZMod 8380417) else -(s.params.η : ZMod 8380417)
  s₂ := fun _ j =>
    if j.val % 2 = 0 then -(s.params.η : ZMod 8380417) else (s.params.η : ZMod 8380417)
  t₀ := fun _ j =>
    if j.val % 2 = 0 then (-4095 : ZMod 8380417) else (4096 : ZMod 8380417)

private def outOfRangeS1Key (s : Level) : PrivateKey s where
  rho := List.replicate 32 0
  key := List.replicate 32 0
  tr := List.replicate 64 0
  s₁ := fun i j =>
    if i.val + 1 = s.params.ℓ ∧ j.val = 255 then -((s.params.η + 1 : ℕ) : ZMod 8380417) else 0
  s₂ := fun _ _ => 0
  t₀ := fun _ _ => 0

private def outOfRangeS2Key (s : Level) : PrivateKey s where
  rho := List.replicate 32 0
  key := List.replicate 32 0
  tr := List.replicate 64 0
  s₁ := fun _ _ => 0
  s₂ := fun i j =>
    if i.val + 1 = s.params.k ∧ j.val = 255 then -((s.params.η + 1 : ℕ) : ZMod 8380417) else 0
  t₀ := fun _ _ => 0

-- Valid boundary keys (+/- eta on s1/s2 and -4095/+4096 on t0) round-trip cleanly and satisfy
-- short_of_decodePrivate; a single -(eta + 1) slot at the end of s1 or s2 is rejected.
example (s : Level) :
    decodePrivate s (boundaryValidKey s).encode = some (boundaryValidKey s) ∧
    (∀ sk, decodePrivate s (boundaryValidKey s).encode = some sk →
      (∀ i j, |(sk.s₁ i j).valMinAbs| ≤ s.params.η) ∧
      (∀ i j, |(sk.s₂ i j).valMinAbs| ≤ s.params.η)) ∧
    decodePrivate s (outOfRangeS1Key s).encode = none ∧
    decodePrivate s (outOfRangeS2Key s).encode = none := by
  refine ⟨?_, fun _ h => short_of_decodePrivate h, ?_, ?_⟩
  · refine decodePrivate_encode (boundaryValidKey s) List.length_replicate List.length_replicate
      List.length_replicate (fun _ j => ?_) (fun _ j => ?_) (fun _ j => ?_)
    · dsimp only [boundaryValidKey]; split_ifs <;> cases s <;> decide
    · dsimp only [boundaryValidKey]; split_ifs <;> cases s <;> decide
    · dsimp only [boundaryValidKey]; split_ifs <;> decide
  · by_contra h
    obtain ⟨sk, hd⟩ := Option.ne_none_iff_exists'.mp h
    let ilast : Fin s.params.ℓ := ⟨s.params.ℓ - 1, by cases s <;> decide⟩
    have hshort := (short_of_decodePrivate hd).1 ilast 255
    let w := (2 * s.params.η).log2 + 1
    have hsk : sk.s₁ = ringVectorCoeffs (unpackSigned s.params.ℓ w s.params.η
        (packSigned w s.params.η (outOfRangeS1Key s).s₁ ++
          (packSigned w s.params.η (outOfRangeS1Key s).s₂ ++
            packSigned 13 4096 (outOfRangeS1Key s).t₀))) := by
      simp only [decodePrivate, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.guard_eq_some', Option.pure_def, Option.some.injEq] at hd
      obtain ⟨_, _, _, _, rfl⟩ := hd
      dsimp only [w]
      rw [PrivateKey.encode,
        List.drop_left' (by simp only [outOfRangeS1Key, List.length_replicate]),
        List.drop_left' (by simp only [outOfRangeS1Key, List.length_replicate]),
        List.drop_left' (by simp only [outOfRangeS1Key, List.length_replicate])]
    have hunpack : sk.s₁ ilast 255 = (outOfRangeS1Key s).s₁ ilast 255 := by
      rw [hsk]
      exact unpackSigned_packSigned _ _ (fun i j => by
        dsimp only [outOfRangeS1Key, w]
        split_ifs <;> cases s <;> decide) ilast 255
    have hval : (outOfRangeS1Key s).s₁ ilast 255 = -((s.params.η + 1 : ℕ) : ZMod 8380417) := by
      dsimp only [outOfRangeS1Key, ilast]
      exact ite_eq_left_iff.mpr fun hnot => absurd ⟨by cases s <;> decide, rfl⟩ hnot
    rw [hunpack, hval] at hshort
    revert hshort
    cases s <;> decide
  · by_contra h
    obtain ⟨sk, hd⟩ := Option.ne_none_iff_exists'.mp h
    let ilast : Fin s.params.k := ⟨s.params.k - 1, by cases s <;> decide⟩
    have hshort := (short_of_decodePrivate hd).2 ilast 255
    let w := (2 * s.params.η).log2 + 1
    have hfirst := List.drop_left'
      (l₂ := packSigned w s.params.η (outOfRangeS2Key s).s₂ ++
        packSigned 13 4096 (outOfRangeS2Key s).t₀)
      (length_packSigned w s.params.η (outOfRangeS2Key s).s₁)
    have hsk : sk.s₂ = ringVectorCoeffs (unpackSigned s.params.k w s.params.η
        (packSigned w s.params.η (outOfRangeS2Key s).s₂ ++
          packSigned 13 4096 (outOfRangeS2Key s).t₀)) := by
      simp only [decodePrivate, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.guard_eq_some', Option.pure_def, Option.some.injEq] at hd
      obtain ⟨_, _, _, _, rfl⟩ := hd
      dsimp only [w] at hfirst ⊢
      rw [PrivateKey.encode,
        List.drop_left' (by simp only [outOfRangeS2Key, List.length_replicate]),
        List.drop_left' (by simp only [outOfRangeS2Key, List.length_replicate]),
        List.drop_left' (by simp only [outOfRangeS2Key, List.length_replicate]), hfirst]
    have hunpack : sk.s₂ ilast 255 = (outOfRangeS2Key s).s₂ ilast 255 := by
      rw [hsk]
      exact unpackSigned_packSigned _ _ (fun i j => by
        dsimp only [outOfRangeS2Key, w]
        split_ifs <;> cases s <;> decide) ilast 255
    have hval : (outOfRangeS2Key s).s₂ ilast 255 = -((s.params.η + 1 : ℕ) : ZMod 8380417) := by
      dsimp only [outOfRangeS2Key, ilast]
      exact ite_eq_left_iff.mpr fun hnot => absurd ⟨by cases s <;> decide, rfl⟩ hnot
    rw [hunpack, hval] at hshort
    revert hshort
    cases s <;> decide

end DecodePrivateRange
