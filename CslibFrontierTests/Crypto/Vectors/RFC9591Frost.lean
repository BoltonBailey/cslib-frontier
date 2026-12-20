/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: local-only (tests)

import CslibFrontier.Crypto.Primitives.Curves.HashToCurve
import CslibFrontier.Crypto.Protocols.FROST

/-!
# Official RFC 9591 Appendix E.4 `FROST(P-256, SHA-256)` test vectors

Kernel-checked conformance suite instantiating canonical `Cslib.Crypto.Protocols.FROST` over
`Cslib.Crypto.P256.P256Subgroup` (`p256N`, `subgroupGenerator`) with the SHA-256 / RFC 9380
`expand_message_xmd` hashes of RFC 9591 Section 6.4 (locator not verified; see
[FazHernandezScottSullivanWahbyWood2023], Sections 5.2–5.3, and [NISTSP800186], Section 3.2.1.3).

Existing suites (`CslibFrontierTests/Crypto/FROST.lean` and `FROSTScheme.lean`) test only toy
prime-order groups (`ZMod 7`, `ZMod 11`, order-11 Schnorr subgroup mod 23). This module adds
zero-duplication coverage of the full 256-bit RFC 9591 Appendix E.4 (`FROST(P-256, SHA-256)`)
2-of-3 published test vector and spec-derived security witnesses:

1. **Official RFC 9591 Appendix E.4 (locator not verified) Shamir weights & key shares:**
   `FROST.shamirWeight` mod `p256N` across `{1, 3}`, `{1, 2}`, `{2, 3}`, exact `Shamir.share`
   outputs (`s₁, s₂, s₃`), and secret reconstruction across all three quorums.
2. **Official RFC 9591 Appendix E.4 (locator not verified) group key & Round-1 commitments:**
   `P256.toRaw` coordinates and SEC 1 `P256.encodeCompressed` encodings of `group_public_key`,
   verification shares `VK₁`/`VK₃`, and `FROST.commitNonces` commitments `(D₁, E₁)`, `(D₃, E₃)`.
3. **Official RFC 9591 Section 6.4 & Appendix E.4 (locator not verified) hashes & group commit:**
   `H4`/`H5` via `SHA2.sha256Bytes`, `H1` binding factors `ρ₁, ρ₃` and `H2` challenge `c` via
   `HashToCurve.hashToFieldPrime` + `expandMessageXmdSHA256`, and `FROST.boundCommit`/`groupCommit`.
4. **Official RFC 9591 Appendix E.4 (locator not verified) Round-2 signing, aggregation & verify:**
   `FROST.partialSign` (`z₁, z₃`), `FROST.verifyShare`, `FROST.aggregate` (`z`, 65-byte `R || z`),
   and `FROST.verify` over `P256Subgroup` using the real RFC 9591 Section 6.4 `H2` challenge.
5. **Spec-derived tamper & reused-nonce witnesses:**
   Tampered share `z₁ + 1` rejected by `FROST.verifyShare`, tampered signature `⟨R, z + 1⟩` rejected
   by `FROST.verify`, and concrete reused-nonce extraction of participant 1's secret share `s₁`
   across `"test"` vs `"test2"` via `FROST.recoverShare_of_effectiveNonce_eq`.

All theorems are proved purely in the Lean kernel (`decide` / `decide +kernel`, zero
`native_decide`, zero `sorry`, default `maxHeartbeats`).
-/

-- Private test module: verifies concrete vectors and exports no library declarations.
set_option linter.privateModule false

namespace CslibFrontierTests.Crypto.Vectors.RFC9591Frost

open Cslib.Crypto Cslib.Crypto.P256 Cslib.Crypto.HashToCurve
open Cslib.Crypto.Protocols.FROST Cslib.Crypto.Protocols.SecretSharing

/-! ### RFC 9591 Section 6.4 ciphersuite DSTs and Appendix E.4 constants -/

private def dstPrefix : List Byte := [
  0x46, 0x52, 0x4f, 0x53, 0x54, 0x2d, 0x50, 0x32, 0x35, 0x36,
  0x2d, 0x53, 0x48, 0x41, 0x32, 0x35, 0x36, 0x2d, 0x76, 0x31]
private def dstRho : List Byte := dstPrefix ++ [0x72, 0x68, 0x6f]
private def dstChal : List Byte := dstPrefix ++ [0x63, 0x68, 0x61, 0x6c]
private def dstMsg : List Byte := dstPrefix ++ [0x6d, 0x73, 0x67]
private def dstCom : List Byte := dstPrefix ++ [0x63, 0x6f, 0x6d]
private def msgTest : List Byte := [0x74, 0x65, 0x73, 0x74]
private def msgTest2 : List Byte := [0x74, 0x65, 0x73, 0x74, 0x32]

-- Official RFC 9591 Appendix E.4 scalars (group secret, poly coeff, shares, nonces, outputs).
private def skNat : ℕ := 0x8ba9bba2e0fd8c4767154d35a0b7562244a4aaf6f36c8fb8735fa48b301bd8de
private def a1Nat : ℕ := 0x80f25e6c0709353e46bfbe882a11bdbb1f8097e46340eb8673b7e14556e6c3a4
private def s1Nat : ℕ := 0x0c9c1a0fe806c184add50bbdcac913dda73e482daf95dcb9f35dbb0d8a9f7731
private def s2Nat : ℕ := 0x8d8e787bef0ff6c2f494ca45f4dad198c6bee01212d6c84067159c52e1863ad5
private def s3Nat : ℕ := 0x0e80d6e8f6192c003b5488ce1eec8f5429587d48cf001541e713b2d53c09d928
private def lam13_1Nat : ℕ := 0x7fffffff800000007fffffffffffffffde737d56d38bcf4279dce5617e3192aa
private def lam13_3Nat : ℕ := 0x7fffffff800000007fffffffffffffffde737d56d38bcf4279dce5617e3192a8
private def d1Nat : ℕ := 0x9f0542a5ba879a58f255c09f06da7102ef6a2dec6279700c656d58394d8facd4
private def e1Nat : ℕ := 0x6513dfe7429aa2fc972c69bb495b27118c45bbc6e654bb9dc9be55385b55c0d7
private def d3Nat : ℕ := 0xf73444a8972bcda9e506bbca3d2b1c083c10facdf4bb5d47fef7c2dc1d9f2a0d
private def e3Nat : ℕ := 0x44c6a29075d6e7e4f8b97796205f9e22062e7835141470afe9417fd317c1c303
private def rho1Nat : ℕ := 0x7925f0d4693f204e6e59233e92227c7124664a99739d2c06b81cf64ddf90559e
private def rho3Nat : ℕ := 0xe10d24a8a403723bcb6f9bb4c537f316593683b472f7a89f166630dde11822c4
private def c1Nat : ℕ := 0xcc608fc1b3b800b417b746d6a248c4cde86437c58c5b7f40c914fdcf4b0c7dd9
private def c2Nat : ℕ := 0xa361249893a386c5e3e46bd0cb037b2bb68637e0f324af8b1595eebd106d68e1
private def z1Nat : ℕ := 0x400308eaed7a2ddee02a265abe6a1cfe04d946ee8720768899619cfabe7a3aeb
private def z3Nat : ℕ := 0x561da3c179edbb0502d941bb3e3ace3c37d122aaa46fb54499f15f3a3331de44
private def zAggNat : ℕ := 0x9620acac6767e8e3e3036815fca4eb3a3caa69992b902bcd3352fc34f1ac192f
private def z1AltNat : ℕ := 0xf357fc0046f9a50d1f9ed912d1b28f66580ab92767a57f67c18cb82e42364a95
private def invDenNat : ℕ := 0xde5ebf4810e40b203559683df609f43e46af92fee4628f2fc0ce7379b23c8e3d

-- Affine coordinates for P-256 points in RFC 9591 Appendix E.4.
private def rawPK : P256.AffineNat :=
  ⟨0x3a309ad94e9fe8a7ba45dfc58f38bf091959d3c99cfbd02b4dc00585ec45ab70,
   0x404607a5570a4e5158802b1a725978a0f472c260de9b1ed7243a8bf03d0f65c2⟩
private def rawVK1 : P256.AffineNat :=
  ⟨0xaf8464cf49091a4d1718d3391a80b7788b889c1b46283ccb6828075e6f6c2521,
   0xb02c3a4524eb9b7818c770aa98299f70c91db5d00abc7e7fa704665980c02b19⟩
private def rawVK3 : P256.AffineNat :=
  ⟨0x6a64c5443a7ae89a7f36bbab8952472164bc451446956b14ac0e7ab80d703c9f,
   0x0d533c657fec445301740bba6fc1d085c3910458ada2c1f0e97a78cffbb4109d⟩
private def rawD1 : P256.AffineNat :=
  ⟨0x13b3e6298bf8ad46fd5e9389519a8665d63d98f4ec6a1fcca434e809d2d8070e,
   0xda7cad4521f83fc0c9a034388fc7e035935b9e8fb7c8f6ed8835f9a26cf528c6⟩
private def rawE1 : P256.AffineNat :=
  ⟨0x188ff1390bf69374d7b272e454b1878ef10a6b6ea3ff36f114b300b4dbd5233b,
   0xe7b7bf71d7c24cc6f87e537b23bcc6638cbb730f4d224faf0a1dee628630ee66⟩
private def rawD3 : P256.AffineNat :=
  ⟨0x3ac9a5fe4a8b57316ba1c34e8a6de453033b750e8984924a984eb67a11e73a3f,
   0x00c418b2122c39ea3e7224412d01895bff796e088504f30e8af6bbcb2472d6a5⟩
private def rawE3 : P256.AffineNat :=
  ⟨0xa7a2480ee16199262e648aea3acab628a53e9b8c1945078f2ddfbdc98b7df369,
   0x4c224b57be034ffddd21d3bf33f699d64110ec96309fe31f66ee07342d6f0bfd⟩
private def rawB1 : P256.AffineNat :=
  ⟨0x16e3e5d6cad9b48020843b0c4a22127bcc26fecd0144044c1bca4d7520791d0d,
   0xba212016c80b9aaec5529f2cfb04a4f0d2177c8fa539ed215e3a7aa09425d288⟩
private def rawB3 : P256.AffineNat :=
  ⟨0xcdee350fa9127a73aba8971b3abddb0209d8a47ab70b1032cd502e7b4271db29,
   0x383952cb1ba53e8b53648d49b61e9a6059771512df1dc1fbe900677f81edbfa6⟩
private def rawR : P256.AffineNat :=
  ⟨0x6d8d434874f87bdb7bc0dfd239b2c00639044f9dcb195e9a04426f70bfa4b70d,
   0x4ae81d8097ceaa72c340a26acc97b885706d4a35b538d202e1da6e44a95bbf80⟩
private def rawZ1G : P256.AffineNat :=
  ⟨0x20eeb4c4b47d5d758326265aba9f16ea2a38d1805e04e49f97e7c5cf6df6b13c,
   0xcc9bbb9574630595c9647fb1fc639bf3650fc83871d78030f8bf4b591d3bcae6⟩
private def rawZG : P256.AffineNat :=
  ⟨0x0c2c51cc994dc0864b58f309f5c346bcb626004d93bb398cebad0190ff8ba102,
   0x94cec012d08df815a344a1442869aabf22a05cd6794e499d74765287a0cfdc2e⟩

-- Compressed SEC 1 encodings and intermediate SHA-256 digests from RFC 9591 Appendix E.4.
private def pkComp : List Byte := 0x02 :: [
  0x3a, 0x30, 0x9a, 0xd9, 0x4e, 0x9f, 0xe8, 0xa7, 0xba, 0x45, 0xdf, 0xc5, 0x8f, 0x38, 0xbf, 0x09,
  0x19, 0x59, 0xd3, 0xc9, 0x9c, 0xfb, 0xd0, 0x2b, 0x4d, 0xc0, 0x05, 0x85, 0xec, 0x45, 0xab, 0x70]
private def d1Comp : List Byte := 0x02 :: [
  0x13, 0xb3, 0xe6, 0x29, 0x8b, 0xf8, 0xad, 0x46, 0xfd, 0x5e, 0x93, 0x89, 0x51, 0x9a, 0x86, 0x65,
  0xd6, 0x3d, 0x98, 0xf4, 0xec, 0x6a, 0x1f, 0xcc, 0xa4, 0x34, 0xe8, 0x09, 0xd2, 0xd8, 0x07, 0x0e]
private def e1Comp : List Byte := 0x02 :: [
  0x18, 0x8f, 0xf1, 0x39, 0x0b, 0xf6, 0x93, 0x74, 0xd7, 0xb2, 0x72, 0xe4, 0x54, 0xb1, 0x87, 0x8e,
  0xf1, 0x0a, 0x6b, 0x6e, 0xa3, 0xff, 0x36, 0xf1, 0x14, 0xb3, 0x00, 0xb4, 0xdb, 0xd5, 0x23, 0x3b]
private def d3Comp : List Byte := 0x03 :: [
  0x3a, 0xc9, 0xa5, 0xfe, 0x4a, 0x8b, 0x57, 0x31, 0x6b, 0xa1, 0xc3, 0x4e, 0x8a, 0x6d, 0xe4, 0x53,
  0x03, 0x3b, 0x75, 0x0e, 0x89, 0x84, 0x92, 0x4a, 0x98, 0x4e, 0xb6, 0x7a, 0x11, 0xe7, 0x3a, 0x3f]
private def e3Comp : List Byte := 0x03 :: [
  0xa7, 0xa2, 0x48, 0x0e, 0xe1, 0x61, 0x99, 0x26, 0x2e, 0x64, 0x8a, 0xea, 0x3a, 0xca, 0xb6, 0x28,
  0xa5, 0x3e, 0x9b, 0x8c, 0x19, 0x45, 0x07, 0x8f, 0x2d, 0xdf, 0xbd, 0xc9, 0x8b, 0x7d, 0xf3, 0x69]
private def rComp : List Byte := 0x02 :: [
  0x6d, 0x8d, 0x43, 0x48, 0x74, 0xf8, 0x7b, 0xdb, 0x7b, 0xc0, 0xdf, 0xd2, 0x39, 0xb2, 0xc0, 0x06,
  0x39, 0x04, 0x4f, 0x9d, 0xcb, 0x19, 0x5e, 0x9a, 0x04, 0x42, 0x6f, 0x70, 0xbf, 0xa4, 0xb7, 0x0d]
private def h4Expected : List Byte := [
  0x82, 0x53, 0x71, 0x85, 0x3e, 0x97, 0x4b, 0xc3, 0x0a, 0xc5, 0xb9, 0x47, 0xb2, 0x16, 0xd7, 0x04,
  0x61, 0x91, 0x96, 0x66, 0x58, 0x4c, 0x70, 0xc5, 0x1f, 0x9f, 0x56, 0xf1, 0x17, 0x73, 0x6c, 0x5d]
private def h5Expected : List Byte := [
  0x17, 0x8d, 0xd0, 0xb5, 0x21, 0xad, 0x9c, 0x1a, 0xbe, 0x98, 0x04, 0x84, 0x19, 0xcb, 0xde, 0xc8,
  0x15, 0x04, 0xc8, 0x5e, 0x12, 0xeb, 0x40, 0xe3, 0xbc, 0xb6, 0xec, 0x73, 0xd3, 0xfc, 0x4a, 0xfd]
private def zAggBytes : List Byte := [
  0x96, 0x20, 0xac, 0xac, 0x67, 0x67, 0xe8, 0xe3, 0xe3, 0x03, 0x68, 0x15, 0xfc, 0xa4, 0xeb, 0x3a,
  0x3c, 0xaa, 0x69, 0x99, 0x2b, 0x90, 0x2b, 0xcd, 0x33, 0x52, 0xfc, 0x34, 0xf1, 0xac, 0x19, 0x2f]
private def scalar1Bytes : List Byte := List.replicate 31 0x00 ++ [0x01]
private def scalar3Bytes : List Byte := List.replicate 31 0x00 ++ [0x03]
private def bf1Input : List Byte := pkComp ++ h4Expected ++ h5Expected ++ scalar1Bytes
private def bf3Input : List Byte := pkComp ++ h4Expected ++ h5Expected ++ scalar3Bytes

/-! ### Protocol fixtures on canonical `P256Subgroup` and `FROST` -/

private def frostParams : Shamir.Params (ZMod p256N) (Fin 3) :=
  Shamir.zmodShamirParams (t := 1) (k := 3) (p := p256N) (by decide) (by decide)
private def frostRand : Shamir.Randomness frostParams := fun _ => (a1Nat : ZMod p256N)
private def quorum13 : Finset (Fin 3) := {0, 2}
private def quorum12 : Finset (Fin 3) := {0, 1}
private def quorum23 : Finset (Fin 3) := {1, 2}
private def frostPK : P256Subgroup := (skNat : ZMod p256N) • subgroupGenerator

private def frostVK : Fin 3 → P256Subgroup
  | 0 => (s1Nat : ZMod p256N) • subgroupGenerator
  | 1 => (s2Nat : ZMod p256N) • subgroupGenerator
  | 2 => (s3Nat : ZMod p256N) • subgroupGenerator
private def frostNonces : Fin 3 → NoncePair p256N
  | 0 => ⟨(d1Nat : ZMod p256N), (e1Nat : ZMod p256N)⟩
  | 1 => ⟨0, 0⟩
  | 2 => ⟨(d3Nat : ZMod p256N), (e3Nat : ZMod p256N)⟩
private def frostCommits (i : Fin 3) : CommitPair P256Subgroup :=
  commitNonces subgroupGenerator (frostNonces i)
private def frostRho : Fin 3 → ZMod p256N
  | 0 => (rho1Nat : ZMod p256N) | 1 => 0 | 2 => (rho3Nat : ZMod p256N)
private def frostR : P256Subgroup := groupCommit quorum13 frostCommits frostRho
/-- RFC 9591 Section 6.4 (locator not verified) signature challenge hash `H₂(R || PK || msg)`. -/
private def frostH2 (R pk : P256Subgroup) (msg : List Byte) : ZMod p256N :=
  match hashToFieldPrime expandMessageXmdSHA256 p256N 48 dstChal
      (P256.encodeCompressed R.val ++ P256.encodeCompressed pk.val ++ msg) 1 with
  | some [c] => (c : ZMod p256N)
  | _ => 0
private def frostSigShares : Fin 3 → ZMod p256N
  | 0 => partialSign (frostNonces 0) (rho1Nat : ZMod p256N) (lam13_1Nat : ZMod p256N)
      (s1Nat : ZMod p256N) (c1Nat : ZMod p256N)
  | 1 => 0
  | 2 => partialSign (frostNonces 2) (rho3Nat : ZMod p256N) (lam13_3Nat : ZMod p256N)
      (s3Nat : ZMod p256N) (c1Nat : ZMod p256N)

/-! ### Reusable kernel-bridge helpers (Shamir, P-256 affine & Jacobian) -/

private theorem zmod_cast_eq_of_mod {a b : ℕ} (h : a % p256N = b % p256N) :
    (a : ZMod p256N) = (b : ZMod p256N) :=
  (ZMod.natCast_eq_natCast_iff' a b p256N).mpr h

private theorem shamirWeight_pair {a b : Fin 3} (hab : a ≠ b) :
    shamirWeight frostParams {a, b} a =
      (frostParams.point a - frostParams.point b)⁻¹ * (-frostParams.point b) := by
  have ha : a ∈ ({a, b} : Finset (Fin 3)) := Finset.mem_insert_self a {b}
  have hb : b ∈ ({a, b} : Finset (Fin 3)) := Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  simp only [shamirWeight, ha, ↓reduceDIte, Shamir.Polynomial.lagrangeWeightAtZero_eq_eval_basis,
    Lagrange.basis, Polynomial.eval_prod]
  have herase : (Finset.univ : Finset ({a, b} : Finset (Fin 3))).erase ⟨a, ha⟩ = {⟨b, hb⟩} := by
    ext ⟨x, hx⟩
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_singleton, Subtype.mk.injEq]
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact ⟨fun h => absurd rfl h, fun h => absurd h hab⟩
    · rcases Finset.mem_singleton.mp hx' with rfl
      exact ⟨fun _ => rfl, fun _ h => hab (congrArg Subtype.val h).symm⟩
  rw [herase, Finset.prod_singleton, Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, zero_sub]

private theorem tailPolynomial_one (coeffs : Fin 1 → ZMod p256N) :
    Shamir.Polynomial.tailPolynomial 1 coeffs = _root_.Polynomial.C (coeffs 0) := by
  ext n; cases n with
  | zero =>
    rw [_root_.Polynomial.coeff_C_zero]
    exact Shamir.Polynomial.tailPolynomial_coeff 1 coeffs ⟨0, by decide⟩
  | succ k =>
    simp only [_root_.Polynomial.coeff_C, Nat.succ_ne_zero, ↓reduceIte]
    exact _root_.Polynomial.coeff_eq_zero_of_degree_lt
      (lt_of_lt_of_le (Shamir.Polynomial.tailPolynomial_degree_lt 1 coeffs) (by norm_cast; omega))
private theorem frostShare_eq (i : Fin 3) (v : ℕ)
    (h : (skNat + (i.val + 1) * a1Nat) % p256N = v % p256N) :
    Shamir.share frostParams frostRand (skNat : ZMod p256N) i = (v : ZMod p256N) := by
  simp only [Shamir.share, Shamir.Polynomial.sharingPolynomial_eval, frostParams,
    Shamir.point_zmodShamirParams]
  change (skNat : ZMod p256N) + ((i.val + 1 : ℕ) : ZMod p256N) *
    (Shamir.Polynomial.tailPolynomial 1 (fun _ => (a1Nat : ZMod p256N))).eval _ = _
  rw [tailPolynomial_one, _root_.Polynomial.eval_C, ← Nat.cast_mul, ← Nat.cast_add]
  exact zmod_cast_eq_of_mod h
private theorem toRaw_zmod_smul (a : ℕ) (ha : a < 2 ^ 256) (P : P256Subgroup)
    {rawP : Option P256.AffineNat} (rawOut : Option P256.AffineNat)
    (hP : P256.toRaw P.val = rawP) (hEq : P256.rawSmulAux 256 a rawP none = rawOut) :
    P256.toRaw (((a : ZMod p256N) • P).val) = rawOut := by
  rw [Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul]
  have h := P256.rawSmulAux_toRaw 256 a P.val 0 ha; rw [zero_add, hP] at h
  simp only [P256.toRaw, ShortWeierstrassRaw.toRaw_zero] at h ⊢; exact h.symm.trans hEq
private theorem toRaw_add (P Q : P256Subgroup) {rawP rawQ rawOut : Option P256.AffineNat}
    (hP : P256.toRaw P.val = rawP) (hQ : P256.toRaw Q.val = rawQ)
    (hEq : P256.rawAdd rawP rawQ = rawOut) : P256.toRaw (P + Q).val = rawOut := by
  rw [AddSubgroup.coe_add, ← P256.rawAdd_toRaw, hP, hQ, hEq]

-- Single-inversion Jacobian projective scalar-multiplication accelerator proved sound against
-- canonical `P256.toRaw` / `P256Point` addition so 256-bit P-256 checks run quickly in the kernel.
private def fAdd (a b : ℕ) : ℕ := (a + b) % p256P
private def fSub (a b : ℕ) : ℕ := ShortWeierstrassRaw.modSub p256P a b
private def fMul (a b : ℕ) : ℕ := (a * b) % p256P
private theorem fMul_lt (a b : ℕ) : fMul a b < p256P := Nat.mod_lt _ P256.p256P_prime.pos
private theorem cast_fAdd (a b : ℕ) : (fAdd a b : Fp256) = (a : Fp256) + (b : Fp256) := by
  simp only [fAdd, ZMod.natCast_mod, Nat.cast_add]
private theorem cast_fSub (a b : ℕ) : (fSub a b : Fp256) = (a : Fp256) - (b : Fp256) :=
  ShortWeierstrassRaw.natCast_modSub a b
private theorem cast_fMul (a b : ℕ) : (fMul a b : Fp256) = (a : Fp256) * (b : Fp256) := by
  simp only [fMul, ZMod.natCast_mod, Nat.cast_mul]

private def jacDouble (J : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let (X, Y, Z) := J
  if Z % p256P == 0 || Y % p256P == 0 then (0, 0, 0)
  else
    let zz := fMul Z Z; let m := fMul 3 (fMul (fSub X zz) (fAdd X zz))
    let yy := fMul Y Y; let s := fMul 4 (fMul X yy)
    let x' := fSub (fMul m m) (fMul 2 s)
    (x', fSub (fMul m (fSub s x')) (fMul 8 (fMul yy yy)), fMul 2 (fMul Y Z))

private def jacAddMixed (J : ℕ × ℕ × ℕ) (x2 y2 : ℕ) : ℕ × ℕ × ℕ :=
  let (X1, Y1, Z1) := J
  if Z1 % p256P == 0 then (x2 % p256P, y2 % p256P, 1)
  else
    let z1z1 := fMul Z1 Z1; let h := fSub (fMul x2 z1z1) X1
    let r := fSub (fMul y2 (fMul Z1 z1z1)) Y1
    if h == 0 then (if r == 0 then jacDouble (X1, Y1, Z1) else (0, 0, 0))
    else
      let hh := fMul h h; let hhh := fMul h hh; let v := fMul X1 hh
      let x3 := fSub (fSub (fMul r r) hhh) (fMul 2 v)
      (x3, fSub (fMul r (fSub v x3)) (fMul Y1 hhh), fMul Z1 h)

private def jacSmulRec (x2 y2 : ℕ) : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, _ => (0, 0, 0)
  | fuel + 1, k =>
    if k == 0 then (0, 0, 0)
    else
      let d := jacDouble (jacSmulRec x2 y2 fuel (k / 2))
      if k % 2 == 1 then jacAddMixed d x2 y2 else d

private def jacToRaw (J : ℕ × ℕ × ℕ) : Option P256.AffineNat :=
  let (X, Y, Z) := J
  if Z % p256P == 0 then none
  else
    let zi := ShortWeierstrassRaw.modInv p256P Z; let zi2 := fMul zi zi
    some ⟨fMul X zi2, fMul Y (fMul zi2 zi)⟩

private def jacRel (J : ℕ × ℕ × ℕ) (P : P256Point) : Prop :=
  if (J.2.2 : Fp256) = 0 then P = 0
  else ∃ h,
    P = .some ((J.1 : Fp256) / (J.2.2 : Fp256) ^ 2) ((J.2.1 : Fp256) / (J.2.2 : Fp256) ^ 3) h

private theorem fp256_cast_eq_zero (n : ℕ) : (n : Fp256) = 0 ↔ n % p256P = 0 :=
  (ZMod.natCast_eq_zero_iff n p256P).trans Nat.dvd_iff_mod_eq_zero
private theorem fp256_two_ne_zero : (2 : Fp256) ≠ 0 :=
  fun h => absurd ((fp256_cast_eq_zero 2).mp h) (by decide)
private theorem p256_negY (x y : Fp256) : P256Affine.negY x y = -y := by
  simp only [WeierstrassCurve.Affine.negY, P256Affine, p256Curve, WeierstrassCurve.toAffine,
    zero_mul, sub_zero]
private theorem exists_point_some {x1 y1 x2 y2 : Fp256} (h : P256Affine.Nonsingular x1 y1)
    (hx : x1 = x2) (hy : y1 = y2) :
    ∃ h', WeierstrassCurve.Affine.Point.some x1 y1 h = .some x2 y2 h' := by
  subst hx; subst hy; exact ⟨h, rfl⟩

private theorem jacToRaw_eq_toRaw {J : ℕ × ℕ × ℕ} {P : P256Point} (hJ : jacRel J P) :
    jacToRaw J = P256.toRaw P := by
  rcases J with ⟨X, Y, Z⟩; simp only [jacRel, jacToRaw] at hJ ⊢
  by_cases hZ : (Z : Fp256) = 0
  · simp only [hZ, ↓reduceIte] at hJ
    simp only [(fp256_cast_eq_zero Z).mp hZ, beq_self_eq_true, ↓reduceIte, hJ,
      P256.toRaw, ShortWeierstrassRaw.toRaw_zero]
  · simp only [hZ, ↓reduceIte] at hJ; rcases hJ with ⟨hns, rfl⟩
    have hZm : ¬(Z % p256P = 0) := fun hm => hZ ((fp256_cast_eq_zero Z).mpr hm)
    simp only [beq_iff_eq, hZm, ↓reduceIte, P256.toRaw, ShortWeierstrassRaw.toRaw_some,
      Option.some.injEq, ShortWeierstrassRaw.RawAffine.mk.injEq]
    set zi := ShortWeierstrassRaw.modInv p256P Z
    have hinv : (zi : Fp256) = (Z : Fp256)⁻¹ := ShortWeierstrassRaw.natCast_modInv hZ
    have hx : ((fMul X (fMul zi zi) : ℕ) : Fp256) = (X : Fp256) / (Z : Fp256) ^ 2 := by
      simp only [cast_fMul, hinv, div_eq_mul_inv]; ring
    have hy : ((fMul Y (fMul (fMul zi zi) zi) : ℕ) : Fp256) = (Y : Fp256) / (Z : Fp256) ^ 3 := by
      simp only [cast_fMul, hinv, div_eq_mul_inv]; ring
    exact ⟨by rw [← hx, ZMod.val_natCast_of_lt (fMul_lt _ _)],
      by rw [← hy, ZMod.val_natCast_of_lt (fMul_lt _ _)]⟩
private theorem jacDouble_alg (X Y Z : Fp256) (hZ : Z ≠ 0) (hY : Y ≠ 0) :
    let M := 3 * (X - Z ^ 2) * (X + Z ^ 2); let S := 4 * X * Y ^ 2
    let X' := M ^ 2 - 2 * S; let Y' := M * (S - X') - 8 * Y ^ 4; let Z' := 2 * Y * Z
    let lam := (3 * (X / Z ^ 2) ^ 2 + (-3)) / (2 * (Y / Z ^ 3))
    X' / Z' ^ 2 = lam ^ 2 - X / Z ^ 2 - X / Z ^ 2 ∧
    Y' / Z' ^ 3 = lam * (X / Z ^ 2 - X' / Z' ^ 2) - Y / Z ^ 3 := by
  intro M S X' Y' Z' lam
  have hZ' : Z' ≠ 0 := mul_ne_zero (mul_ne_zero fp256_two_ne_zero hY) hZ
  have hden : 2 * (Y / Z ^ 3) ≠ 0 :=
    mul_ne_zero fp256_two_ne_zero (div_ne_zero hY (pow_ne_zero 3 hZ))
  have hlam : lam = M / Z' := by
    apply (div_eq_div_iff hden hZ').mpr; apply mul_right_cancel₀ (pow_ne_zero 4 hZ)
    have h1 : (3 * (X / Z ^ 2) ^ 2 + (-3)) * Z ^ 4 = M := by
      rw [div_pow, ← pow_mul, add_mul, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 4 hZ)]
      dsimp only [M]; ring
    have h2y : 2 * (Y / Z ^ 3) * Z ^ 4 = Z' := by
      calc 2 * (Y / Z ^ 3) * Z ^ 4 = 2 * (Y / Z ^ 3 * Z ^ 3) * Z := by ring
        _ = Z' := by rw [div_mul_cancel₀ _ (pow_ne_zero 3 hZ)]
    calc (3 * (X / Z ^ 2) ^ 2 + (-3)) * Z' * Z ^ 4
        = ((3 * (X / Z ^ 2) ^ 2 + (-3)) * Z ^ 4) * Z' := by ring
      _ = M * (2 * (Y / Z ^ 3) * Z ^ 4) := by rw [h1, h2y]
      _ = M * (2 * (Y / Z ^ 3)) * Z ^ 4 := by ring
  have hXZ : X / Z ^ 2 * Z' ^ 2 = S := by
    calc X / Z ^ 2 * Z' ^ 2 = (X / Z ^ 2 * Z ^ 2) * (4 * Y ^ 2) := by dsimp only [Z']; ring
      _ = S := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hZ)]; dsimp only [S]; ring
  have hYZ : Y / Z ^ 3 * Z' ^ 3 = 8 * Y ^ 4 := by
    calc Y / Z ^ 3 * Z' ^ 3 = (Y / Z ^ 3 * Z ^ 3) * (8 * Y ^ 3) := by dsimp only [Z']; ring
      _ = 8 * Y ^ 4 := by rw [div_mul_cancel₀ _ (pow_ne_zero 3 hZ)]; ring
  constructor
  · rw [hlam, div_pow]; apply mul_right_cancel₀ (pow_ne_zero 2 hZ')
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hZ')]
    calc X' = M ^ 2 - S - S := by dsimp only [X']; ring
      _ = (M ^ 2 / Z' ^ 2 - X / Z ^ 2 - X / Z ^ 2) * Z' ^ 2 := by
          rw [sub_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hZ'), hXZ]
  · rw [hlam]; apply mul_right_cancel₀ (pow_ne_zero 3 hZ')
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hZ')]
    calc Y' = M * (X / Z ^ 2 * Z' ^ 2 - X' / Z' ^ 2 * Z' ^ 2) - Y / Z ^ 3 * Z' ^ 3 := by
          rw [hXZ, div_mul_cancel₀ _ (pow_ne_zero 2 hZ'), hYZ]
      _ = (M / Z' * Z') * (X / Z ^ 2 - X' / Z' ^ 2) * Z' ^ 2 - Y / Z ^ 3 * Z' ^ 3 := by
          rw [div_mul_cancel₀ _ hZ']; ring
      _ = (M / Z' * (X / Z ^ 2 - X' / Z' ^ 2) - Y / Z ^ 3) * Z' ^ 3 := by ring

private theorem jacAddMixed_alg (X1 Y1 Z1 qx qy : Fp256) (hZ1 : Z1 ≠ 0)
    (hH : qx * Z1 ^ 2 - X1 ≠ 0) :
    let H := qx * Z1 ^ 2 - X1; let R := qy * Z1 ^ 3 - Y1; let V := X1 * H ^ 2
    let X3 := R ^ 2 - H ^ 3 - 2 * V; let Y3 := R * (V - X3) - Y1 * H ^ 3; let Z3 := Z1 * H
    let lam := (Y1 / Z1 ^ 3 - qy) / (X1 / Z1 ^ 2 - qx)
    X3 / Z3 ^ 2 = lam ^ 2 - X1 / Z1 ^ 2 - qx ∧
    Y3 / Z3 ^ 3 = lam * (X1 / Z1 ^ 2 - X3 / Z3 ^ 2) - Y1 / Z1 ^ 3 := by
  intro H R V X3 Y3 Z3 lam
  have hZ3 : Z3 ≠ 0 := mul_ne_zero hZ1 hH
  have hxsub : X1 / Z1 ^ 2 - qx ≠ 0 := fun heq => hH (by
    have := congrArg (· * Z1 ^ 2) heq
    rw [zero_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hZ1)] at this
    linear_combination -this)
  have hlam : lam = R / Z3 := by
    apply (div_eq_div_iff hxsub hZ3).mpr; apply mul_right_cancel₀ (pow_ne_zero 3 hZ1)
    dsimp only [R, Z3, H]
    calc (Y1 / Z1 ^ 3 - qy) * (Z1 * (qx * Z1 ^ 2 - X1)) * Z1 ^ 3
        = (Y1 / Z1 ^ 3 * Z1 ^ 3 - qy * Z1 ^ 3) * (Z1 * (qx * Z1 ^ 2 - X1)) := by ring
      _ = (qy * Z1 ^ 3 - Y1) * (X1 / Z1 ^ 2 * Z1 ^ 2 - qx * Z1 ^ 2) * Z1 := by
          rw [div_mul_cancel₀ _ (pow_ne_zero 3 hZ1), div_mul_cancel₀ _ (pow_ne_zero 2 hZ1)]; ring
      _ = (qy * Z1 ^ 3 - Y1) * (X1 / Z1 ^ 2 - qx) * Z1 ^ 3 := by ring
  have hXZ : X1 / Z1 ^ 2 * Z3 ^ 2 = V := by
    calc X1 / Z1 ^ 2 * Z3 ^ 2 = (X1 / Z1 ^ 2 * Z1 ^ 2) * H ^ 2 := by dsimp only [Z3]; ring
      _ = V := by rw [div_mul_cancel₀ _ (pow_ne_zero 2 hZ1)]
  have hYZ : Y1 / Z1 ^ 3 * Z3 ^ 3 = Y1 * H ^ 3 := by
    calc Y1 / Z1 ^ 3 * Z3 ^ 3 = (Y1 / Z1 ^ 3 * Z1 ^ 3) * H ^ 3 := by dsimp only [Z3]; ring
      _ = Y1 * H ^ 3 := by rw [div_mul_cancel₀ _ (pow_ne_zero 3 hZ1)]
  have hqZ : qx * Z3 ^ 2 = H ^ 3 + V := by dsimp only [Z3, V, H]; ring
  constructor
  · rw [hlam, div_pow]; apply mul_right_cancel₀ (pow_ne_zero 2 hZ3)
    rw [div_mul_cancel₀ _ (pow_ne_zero 2 hZ3)]
    calc X3 = R ^ 2 - V - (H ^ 3 + V) := by dsimp only [X3]; ring
      _ = (R ^ 2 / Z3 ^ 2 - X1 / Z1 ^ 2 - qx) * Z3 ^ 2 := by
          rw [sub_mul, sub_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hZ3), hXZ, hqZ]
  · rw [hlam]; apply mul_right_cancel₀ (pow_ne_zero 3 hZ3)
    rw [div_mul_cancel₀ _ (pow_ne_zero 3 hZ3)]
    calc Y3 = R * (X1 / Z1 ^ 2 * Z3 ^ 2 - X3 / Z3 ^ 2 * Z3 ^ 2) - Y1 / Z1 ^ 3 * Z3 ^ 3 := by
          rw [hXZ, div_mul_cancel₀ _ (pow_ne_zero 2 hZ3), hYZ]
      _ = (R / Z3 * Z3) * (X1 / Z1 ^ 2 - X3 / Z3 ^ 2) * Z3 ^ 2 - Y1 / Z1 ^ 3 * Z3 ^ 3 := by
          rw [div_mul_cancel₀ _ hZ3]; ring
      _ = (R / Z3 * (X1 / Z1 ^ 2 - X3 / Z3 ^ 2) - Y1 / Z1 ^ 3) * Z3 ^ 3 := by ring

private theorem jacRel_jacDouble {J : ℕ × ℕ × ℕ} {P : P256Point} (hJ : jacRel J P) :
    jacRel (jacDouble J) (P + P) := by
  rcases J with ⟨X, Y, Z⟩; simp only [jacRel] at hJ
  by_cases hZ : (Z : Fp256) = 0
  · simp only [hZ, ↓reduceIte] at hJ; subst hJ
    simp only [jacDouble, (fp256_cast_eq_zero Z).mp hZ, beq_self_eq_true, Bool.true_or, ↓reduceIte,
      jacRel, Nat.cast_zero, add_zero]
  · simp only [hZ, ↓reduceIte] at hJ; rcases hJ with ⟨hns, rfl⟩
    have hZm : ¬(Z % p256P = 0) := fun hm => hZ ((fp256_cast_eq_zero Z).mpr hm)
    let x : Fp256 := (X : Fp256) / (Z : Fp256) ^ 2
    let y : Fp256 := (Y : Fp256) / (Z : Fp256) ^ 3
    by_cases hY : (Y : Fp256) = 0
    · have hneg : y = P256Affine.negY x y := by
        rw [p256_negY]; simp only [y, hY, zero_div, neg_zero]
      rw [WeierstrassCurve.Affine.Point.add_of_Y_eq rfl hneg]
      simp only [jacDouble, (fp256_cast_eq_zero Y).mp hY, beq_self_eq_true, Bool.or_true,
        ↓reduceIte, jacRel, Nat.cast_zero]
    · have hYm : ¬(Y % p256P = 0) := fun hm => hY ((fp256_cast_eq_zero Y).mpr hm)
      have hyne : y ≠ P256Affine.negY x y := by
        rw [p256_negY]; intro h
        exact (mul_eq_zero.mp (show (2 : Fp256) * y = 0 by linear_combination h)).elim
          fp256_two_ne_zero fun hd => hY ((div_eq_zero_iff.mp hd).resolve_right (pow_ne_zero 3 hZ))
      rw [WeierstrassCurve.Affine.Point.add_some (fun h => hyne h.2)]
      set zz := fMul Z Z; set m := fMul 3 (fMul (fSub X zz) (fAdd X zz))
      set yy := fMul Y Y; set s := fMul 4 (fMul X yy); set x' := fSub (fMul m m) (fMul 2 s)
      set y' := fSub (fMul m (fSub s x')) (fMul 8 (fMul yy yy)); set z' := fMul 2 (fMul Y Z)
      have hM : (m : Fp256) =
          3 * ((X : Fp256) - (Z : Fp256) ^ 2) * ((X : Fp256) + (Z : Fp256) ^ 2) := by
        simp only [m, zz, cast_fAdd, cast_fSub, cast_fMul, Nat.cast_ofNat]; ring
      have hS : (s : Fp256) = 4 * (X : Fp256) * (Y : Fp256) ^ 2 := by
        simp only [s, yy, cast_fMul, Nat.cast_ofNat]; ring
      have hX' : (x' : Fp256) = (m : Fp256) ^ 2 - 2 * (s : Fp256) := by
        simp only [x', cast_fSub, cast_fMul, Nat.cast_ofNat]; ring
      have hY' : (y' : Fp256) =
          (m : Fp256) * ((s : Fp256) - (x' : Fp256)) - 8 * (Y : Fp256) ^ 4 := by
        simp only [y', yy, cast_fSub, cast_fMul, Nat.cast_ofNat]; ring
      have hZ' : (z' : Fp256) = 2 * (Y : Fp256) * (Z : Fp256) := by
        simp only [z', cast_fMul, Nat.cast_ofNat]; ring
      have hz'ne : (z' : Fp256) ≠ 0 := by
        rw [hZ']; exact mul_ne_zero (mul_ne_zero fp256_two_ne_zero hY) hZ
      have hj : jacDouble (X, Y, Z) = (x', y', z') := by
        simp only [jacDouble, Bool.or_eq_true, beq_iff_eq, hZm, hYm, or_self, ↓reduceIte]; rfl
      rw [hj, jacRel, ite_eq_right hz'ne]; dsimp only
      obtain ⟨hxAlg, hyAlg⟩ := jacDouble_alg (X : Fp256) (Y : Fp256) (Z : Fp256) hZ hY
      have hsl : P256Affine.slope x x y y = (3 * x ^ 2 + (-3)) / (2 * y) := by
        rw [WeierstrassCurve.Affine.slope_of_Y_ne rfl hyne, p256_negY]
        simp only [P256Affine, p256Curve, WeierstrassCurve.toAffine, p256A, zero_mul,
          sub_neg_eq_add]; ring
      have haddX : P256Affine.addX x x (P256Affine.slope x x y y) =
          (x' : Fp256) / (z' : Fp256) ^ 2 := by
        rw [WeierstrassCurve.Affine.addX, hsl, hX', hM, hS, hZ', hxAlg]
        simp only [P256Affine, p256Curve, WeierstrassCurve.toAffine, zero_mul, add_zero, sub_zero]
        rfl
      have haddY : P256Affine.addY x x y (P256Affine.slope x x y y) =
          (y' : Fp256) / (z' : Fp256) ^ 3 := by
        rw [WeierstrassCurve.Affine.addY, p256_negY, WeierstrassCurve.Affine.negAddY, haddX, hsl,
          hY', hX', hM, hS, hZ', hyAlg]; ring
      exact exists_point_some _ haddX haddY

private theorem jacRel_jacAddMixed {J : ℕ × ℕ × ℕ} {P Q : P256Point} {x2 y2 : ℕ}
    (hJ : jacRel J P) (hQ : P256.toRaw Q = some ⟨x2, y2⟩) :
    jacRel (jacAddMixed J x2 y2) (P + Q) := by
  cases Q with
  | zero => cases hQ
  | some qx qy hqns =>
    simp only [P256.toRaw, ShortWeierstrassRaw.toRaw_some, Option.some.injEq,
      ShortWeierstrassRaw.RawAffine.mk.injEq] at hQ
    rcases hQ with ⟨rfl, rfl⟩; rcases J with ⟨X1, Y1, Z1⟩; simp only [jacRel] at hJ
    by_cases hZ1 : (Z1 : Fp256) = 0
    · simp only [hZ1, ↓reduceIte] at hJ; subst hJ
      simp only [jacAddMixed, (fp256_cast_eq_zero Z1).mp hZ1, beq_self_eq_true, ↓reduceIte,
        zero_add, jacRel, Nat.cast_one, one_ne_zero, ZMod.natCast_mod, ZMod.natCast_zmod_val,
        one_pow, div_one]
      exact ⟨hqns, trivial⟩
    · simp only [hZ1, ↓reduceIte] at hJ; rcases hJ with ⟨h1ns, rfl⟩
      have hZm : ¬(Z1 % p256P = 0) := fun hm => hZ1 ((fp256_cast_eq_zero Z1).mpr hm)
      set x1 : Fp256 := (X1 : Fp256) / (Z1 : Fp256) ^ 2
      set y1 : Fp256 := (Y1 : Fp256) / (Z1 : Fp256) ^ 3
      set h := fSub (fMul qx.val (fMul Z1 Z1)) X1
      set r := fSub (fMul qy.val (fMul Z1 (fMul Z1 Z1))) Y1
      have hHcast : (h : Fp256) = qx * (Z1 : Fp256) ^ 2 - (X1 : Fp256) := by
        simp only [h, cast_fSub, cast_fMul, ZMod.natCast_zmod_val]; ring
      have hRcast : (r : Fp256) = qy * (Z1 : Fp256) ^ 3 - (Y1 : Fp256) := by
        simp only [r, cast_fSub, cast_fMul, ZMod.natCast_zmod_val]; ring
      have hhlt : h < p256P := ShortWeierstrassRaw.modSub_lt P256.p256P_prime.pos _ _
      have hrlt : r < p256P := ShortWeierstrassRaw.modSub_lt P256.p256P_prime.pos _ _
      set hh := fMul h h; set hhh := fMul h hh; set v := fMul X1 hh
      set x3 := fSub (fSub (fMul r r) hhh) (fMul 2 v)
      set y3 := fSub (fMul r (fSub v x3)) (fMul Y1 hhh); set z3 := fMul Z1 h
      have hjDef : jacAddMixed (X1, Y1, Z1) qx.val qy.val =
          if h = 0 then (if r = 0 then jacDouble (X1, Y1, Z1) else (0, 0, 0))
          else (x3, y3, z3) := by
        simp only [jacAddMixed, beq_iff_eq, hZm, ↓reduceIte]; rfl
      rw [hjDef]
      by_cases hh0 : h = 0
      · have hxEq : x1 = qx := by
          rw [show x1 = (X1 : Fp256) / (Z1 : Fp256) ^ 2 from rfl, div_eq_iff (pow_ne_zero 2 hZ1)]
          have : qx * (Z1 : Fp256) ^ 2 - (X1 : Fp256) = 0 := by rw [← hHcast, hh0, Nat.cast_zero]
          linear_combination -this
        by_cases hr0 : r = 0
        · have hyEq : y1 = qy := by
            rw [show y1 = (Y1 : Fp256) / (Z1 : Fp256) ^ 3 from rfl, div_eq_iff (pow_ne_zero 3 hZ1)]
            have : qy * (Z1 : Fp256) ^ 3 - (Y1 : Fp256) = 0 := by rw [← hRcast, hr0, Nat.cast_zero]
            linear_combination -this
          have hPeqQ : WeierstrassCurve.Affine.Point.some qx qy hqns =
              WeierstrassCurve.Affine.Point.some x1 y1 h1ns := by simp only [hxEq, hyEq]
          simp only [hh0, hr0, ↓reduceIte, hPeqQ]
          exact jacRel_jacDouble (by simp only [jacRel, hZ1, ↓reduceIte]; exact ⟨h1ns, trivial⟩)
        · have hyNe : y1 ≠ qy := fun heq => hr0 (Nat.mod_eq_of_lt hrlt ▸ (fp256_cast_eq_zero r).mp
            (by rw [hRcast, ← heq]; simp only [y1, div_mul_cancel₀ _ (pow_ne_zero 3 hZ1)]
                exact sub_self _))
          have hsq : y1 ^ 2 = qy ^ 2 := by
            rw [(P256Affine_equation_iff _ _).mp ((P256Affine_nonsingular_iff _ _).mp h1ns), hxEq,
              (P256Affine_equation_iff _ _).mp ((P256Affine_nonsingular_iff _ _).mp hqns)]
          have hneg : y1 = P256Affine.negY qx qy := by
            rw [p256_negY]
            exact (mul_eq_zero.mp (show (y1 - qy) * (y1 + qy) = 0 by linear_combination hsq)).elim
              (fun hm => absurd (sub_eq_zero.mp hm) hyNe) eq_neg_of_add_eq_zero_left
          simp only [hh0, hr0, ↓reduceIte, jacRel, Nat.cast_zero]
          exact WeierstrassCurve.Affine.Point.add_of_Y_eq hxEq hneg
      · have hHne : (h : Fp256) ≠ 0 :=
          fun h0 => hh0 (Nat.mod_eq_of_lt hhlt ▸ (fp256_cast_eq_zero h).mp h0)
        have hHne' : qx * (Z1 : Fp256) ^ 2 - (X1 : Fp256) ≠ 0 := hHcast ▸ hHne
        have hxNe : x1 ≠ qx := fun heq => hHne' (by
          rw [← heq]; simp only [x1, div_mul_cancel₀ _ (pow_ne_zero 2 hZ1), sub_self])
        have hV : (v : Fp256) = (X1 : Fp256) * (h : Fp256) ^ 2 := by
          simp only [v, hh, cast_fMul]; ring
        have hX3 : (x3 : Fp256) = (r : Fp256) ^ 2 - (h : Fp256) ^ 3 - 2 * (v : Fp256) := by
          simp only [x3, hhh, hh, cast_fSub, cast_fMul, Nat.cast_ofNat]; ring
        have hY3 : (y3 : Fp256) =
            (r : Fp256) * ((v : Fp256) - (x3 : Fp256)) - (Y1 : Fp256) * (h : Fp256) ^ 3 := by
          simp only [y3, hhh, hh, cast_fSub, cast_fMul]; ring
        have hZ3 : (z3 : Fp256) = (Z1 : Fp256) * (h : Fp256) := by simp only [z3, cast_fMul]
        have hz3ne : (z3 : Fp256) ≠ 0 := by rw [hZ3]; exact mul_ne_zero hZ1 hHne
        rw [WeierstrassCurve.Affine.Point.add_some (fun h => hxNe h.1), ite_eq_right hh0, jacRel,
          ite_eq_right hz3ne]; dsimp only
        obtain ⟨hxAlg, hyAlg⟩ :=
          jacAddMixed_alg (X1 : Fp256) (Y1 : Fp256) (Z1 : Fp256) qx qy hZ1 hHne'
        have hsl :=
          WeierstrassCurve.Affine.slope_of_X_ne (W := P256Affine) hxNe (y₁ := y1) (y₂ := qy)
        have haddX : P256Affine.addX x1 qx (P256Affine.slope x1 qx y1 qy) =
            (x3 : Fp256) / (z3 : Fp256) ^ 2 := by
          rw [WeierstrassCurve.Affine.addX, hsl, hX3, hV, hZ3, hHcast, hRcast, hxAlg]
          simp only [P256Affine, p256Curve, WeierstrassCurve.toAffine, zero_mul, add_zero, sub_zero]
          rfl
        have haddY : P256Affine.addY x1 qx y1 (P256Affine.slope x1 qx y1 qy) =
            (y3 : Fp256) / (z3 : Fp256) ^ 3 := by
          rw [WeierstrassCurve.Affine.addY, p256_negY, WeierstrassCurve.Affine.negAddY, haddX, hsl,
            hY3, hX3, hV, hZ3, hHcast, hRcast, hyAlg]; ring
        exact exists_point_some _ haddX haddY

private theorem jacRel_jacSmulRec {x2 y2 : ℕ} {P : P256Point}
    (hP : P256.toRaw P = some ⟨x2, y2⟩) :
    ∀ (fuel k : ℕ), k < 2 ^ fuel → jacRel (jacSmulRec x2 y2 fuel k) (k • P)
  | 0, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0; simp only [jacSmulRec, jacRel, Nat.cast_zero, ↓reduceIte, zero_nsmul]
  | fuel + 1, k, hk => by
    unfold jacSmulRec
    by_cases hk0 : k = 0
    · subst hk0; simp only [beq_self_eq_true, ↓reduceIte, jacRel, Nat.cast_zero, zero_nsmul]
    · have hkdiv : k / 2 < 2 ^ fuel := by rw [Nat.pow_succ] at hk; omega
      have hd := jacRel_jacDouble (jacRel_jacSmulRec hP fuel (k / 2) hkdiv)
      simp only [beq_iff_eq, hk0, ↓reduceIte]
      split_ifs with hodd
      · exact (show (k / 2) • P + (k / 2) • P + P = k • P by
          conv_rhs => rw [← Nat.div_add_mod k 2, hodd]
          rw [add_nsmul, one_nsmul, mul_nsmul', two_nsmul]) ▸ jacRel_jacAddMixed hd hP
      · exact (show (k / 2) • P + (k / 2) • P = k • P by
          conv_rhs => rw [← Nat.div_add_mod k 2, show k % 2 = 0 by omega]
          rw [add_zero, mul_nsmul', two_nsmul]) ▸ hd
private theorem toRaw_zmod_smul_fast (a : ℕ) (ha : a < 2 ^ 256) (P : P256Subgroup)
    {x2 y2 : ℕ} (rawOut : Option P256.AffineNat) (hP : P256.toRaw P.val = some ⟨x2, y2⟩)
    (hEq : jacToRaw (jacSmulRec x2 y2 256 a) = rawOut) :
    P256.toRaw (((a : ZMod p256N) • P).val) = rawOut := by
  rw [Nat.cast_smul_eq_nsmul, AddSubgroup.coe_nsmul]
  exact (jacToRaw_eq_toRaw (jacRel_jacSmulRec hP 256 a ha)).symm.trans hEq
private theorem encodeCompressed_of_toRaw {P : P256Subgroup} {x y : ℕ}
    (hP : P256.toRaw P.val = some ⟨x, y⟩) (hx : x < 256 ^ 32) {tag : Byte} {xBytes : List Byte}
    (htag : (if y % 2 == 0 then (0x02 : Byte) else 0x03) = tag)
    (hxb : i2osp 32 x = some xBytes) : P256.encodeCompressed P.val = tag :: xBytes := by
  cases hval : P.val with
  | zero => rw [hval] at hP; cases hP
  | some px py hns =>
    rw [hval] at hP
    simp only [P256.toRaw, ShortWeierstrassRaw.toRaw_some, Option.some.injEq,
      ShortWeierstrassRaw.RawAffine.mk.injEq] at hP
    rcases hP with ⟨rfl, rfl⟩
    rw [P256.encodeCompressed, htag]
    rw [i2osp_eq_natToFixedBytesBE hx, Option.some.injEq] at hxb; rw [hxb]

-- Cached P-256 point, challenge, and partial-signature proofs (reused across theorems below).
private theorem toRaw_pk : P256.toRaw frostPK.val = some rawPK :=
  toRaw_zmod_smul skNat (by decide) subgroupGenerator (some rawPK) P256.toRaw_G (by decide +kernel)
private theorem encodeCompressed_pk : P256.encodeCompressed frostPK.val = pkComp :=
  encodeCompressed_of_toRaw toRaw_pk (by decide) (by decide) (by decide +kernel)
private theorem toRaw_vk1 : P256.toRaw (frostVK 0).val = some rawVK1 :=
  toRaw_zmod_smul_fast s1Nat (by decide) _ (some rawVK1) P256.toRaw_G (by decide +kernel)
private theorem toRaw_vk3 : P256.toRaw (frostVK 2).val = some rawVK3 :=
  toRaw_zmod_smul_fast s3Nat (by decide) _ (some rawVK3) P256.toRaw_G (by decide +kernel)
private theorem toRaw_D1 : P256.toRaw (frostCommits 0).D.val = some rawD1 :=
  toRaw_zmod_smul_fast d1Nat (by decide) _ (some rawD1) P256.toRaw_G (by decide +kernel)
private theorem toRaw_E1 : P256.toRaw (frostCommits 0).E.val = some rawE1 :=
  toRaw_zmod_smul_fast e1Nat (by decide) _ (some rawE1) P256.toRaw_G (by decide +kernel)
private theorem toRaw_D3 : P256.toRaw (frostCommits 2).D.val = some rawD3 :=
  toRaw_zmod_smul_fast d3Nat (by decide) _ (some rawD3) P256.toRaw_G (by decide +kernel)
private theorem toRaw_E3 : P256.toRaw (frostCommits 2).E.val = some rawE3 :=
  toRaw_zmod_smul_fast e3Nat (by decide) _ (some rawE3) P256.toRaw_G (by decide +kernel)
private theorem toRaw_rho1E1 :
    P256.toRaw (((rho1Nat : ZMod p256N) • (frostCommits 0).E).val) =
      some ⟨0x8db328794394f8f8eaed28e8dc8c50a1d2fe8013b48447587a1887dfab836234,
            0x9fe8d9816ccb3238d5ff8e430bc62eb8af7ceabcde8141492a379087a9c82317⟩ :=
  toRaw_zmod_smul_fast rho1Nat (by decide) _ _ toRaw_E1 (by decide +kernel)
private theorem toRaw_rho3E3 :
    P256.toRaw (((rho3Nat : ZMod p256N) • (frostCommits 2).E).val) =
      some ⟨0xa98a4acbae85cf8d38b2d592a0668bed9e00570f13974a5eae77ae6ca77df089,
            0xbe6219949eab7c785a23a9f02acde7f8ff11321cb4ce9b2cc92c65b36b60e9fa⟩ :=
  toRaw_zmod_smul_fast rho3Nat (by decide) _ _ toRaw_E3 (by decide +kernel)
private theorem toRaw_B1 :
    P256.toRaw (boundCommit (frostCommits 0) (rho1Nat : ZMod p256N)).val = some rawB1 :=
  toRaw_add _ _ toRaw_D1 toRaw_rho1E1 (by decide +kernel)
private theorem toRaw_B3 :
    P256.toRaw (boundCommit (frostCommits 2) (rho3Nat : ZMod p256N)).val = some rawB3 :=
  toRaw_add _ _ toRaw_D3 toRaw_rho3E3 (by decide +kernel)
private theorem toRaw_R : P256.toRaw frostR.val = some rawR := by
  have hsum : frostR = boundCommit (frostCommits 0) (rho1Nat : ZMod p256N) +
      boundCommit (frostCommits 2) (rho3Nat : ZMod p256N) := by
    simp only [frostR, groupCommit, quorum13, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
      frostRho]
  rw [hsum]; exact toRaw_add _ _ toRaw_B1 toRaw_B3 (by decide +kernel)
private theorem encodeCompressed_R : P256.encodeCompressed frostR.val = rComp :=
  encodeCompressed_of_toRaw toRaw_R (by decide) (by decide) (by decide +kernel)
private theorem toRaw_cLam1VK1 :
    P256.toRaw ((((c1Nat : ZMod p256N) * (lam13_1Nat : ZMod p256N)) • frostVK 0).val) =
      some ⟨0x4c89556156f771cde175829aa996ecae1b54b8400018f803c6a686505cc74669,
            0x48670d22c2bbfe8878af6bf19d57a18bb8b94e838cb87f13426be967c3fe8a6a⟩ := by
  rw [← Nat.cast_mul, ← ZMod.natCast_mod]
  exact toRaw_zmod_smul_fast _ (by decide) _ _ toRaw_vk1 (by decide +kernel)
private theorem toRaw_cLam3VK3 :
    P256.toRaw ((((c1Nat : ZMod p256N) * (lam13_3Nat : ZMod p256N)) • frostVK 2).val) =
      some ⟨0xbe68dffb1baad2f84f2632fedaf5938a02fd8ec3e2d2416aed78d74626c939e4,
            0x075b57a7583a041f851d295fc623176a20148da42bf1384684b81ddfcf747a0d⟩ := by
  rw [← Nat.cast_mul, ← ZMod.natCast_mod]
  exact toRaw_zmod_smul_fast _ (by decide) _ _ toRaw_vk3 (by decide +kernel)
private theorem toRaw_z1G :
    P256.toRaw (((z1Nat : ZMod p256N) • subgroupGenerator).val) = some rawZ1G :=
  toRaw_zmod_smul_fast z1Nat (by decide) _ (some rawZ1G) P256.toRaw_G (by decide +kernel)
private theorem toRaw_z3G :
    P256.toRaw (((z3Nat : ZMod p256N) • subgroupGenerator).val) =
      some ⟨0xa1e181d528454bea14f22888bc2d2da460eba76f56d0e5e14725bdcbc97d95cf,
            0x2da526280136cae630d109bf6496126e54d1119871e45e89c97438c51a0db87f⟩ :=
  toRaw_zmod_smul_fast z3Nat (by decide) _ _ P256.toRaw_G (by decide +kernel)
private theorem toRaw_cPK : P256.toRaw (((c1Nat : ZMod p256N) • frostPK).val) =
      some ⟨0xf5ec292fe605d1341153fb85a517a635dcb7cb71a559f68b49d04c2c477b1645,
            0x13017456a8ddc363167c96f1ce33bbb182ebe37470a85c7764b62658a4253e6b⟩ :=
  toRaw_zmod_smul_fast c1Nat (by decide) _ _ toRaw_pk (by decide +kernel)
private theorem toRaw_zG :
    P256.toRaw (((zAggNat : ZMod p256N) • subgroupGenerator).val) = some rawZG :=
  toRaw_zmod_smul_fast zAggNat (by decide) _ (some rawZG) P256.toRaw_G (by decide +kernel)
private theorem frostH2_msgTest : frostH2 frostR frostPK msgTest = (c1Nat : ZMod p256N) := by
  have hh2f : hashToFieldPrime expandMessageXmdSHA256 p256N 48 dstChal
      (rComp ++ pkComp ++ msgTest) 1 = some [c1Nat] := by decide +kernel
  simp only [frostH2, encodeCompressed_R, encodeCompressed_pk, hh2f]
private theorem frostH2_msgTest2 : frostH2 frostR frostPK msgTest2 = (c2Nat : ZMod p256N) := by
  have hh2f : hashToFieldPrime expandMessageXmdSHA256 p256N 48 dstChal
      (rComp ++ pkComp ++ msgTest2) 1 = some [c2Nat] := by decide +kernel
  simp only [frostH2, encodeCompressed_R, encodeCompressed_pk, hh2f]
private theorem frostSigShares_0 : frostSigShares 0 = (z1Nat : ZMod p256N) := by
  simp only [frostSigShares, partialSign, effectiveNonce, frostNonces]
  rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add]
  exact zmod_cast_eq_of_mod (by decide)
private theorem frostSigShares_2 : frostSigShares 2 = (z3Nat : ZMod p256N) := by
  simp only [frostSigShares, partialSign, effectiveNonce, frostNonces]
  rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add]
  exact zmod_cast_eq_of_mod (by decide)
private theorem frostAgg_z :
    (aggregate quorum13 frostR frostSigShares).z = (zAggNat : ZMod p256N) := by
  simp only [aggregate, quorum13, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    frostSigShares_0, frostSigShares_2]
  rw [← Nat.cast_add]; exact zmod_cast_eq_of_mod (by decide)

private theorem sw_eq {a b : Fin 3} (hab : a ≠ b) (w : ℕ)
    (hd : (a.val + 1 + p256N - (b.val + 1)) % p256N ≠ 0)
    (heq : ((a.val + 1 + p256N - (b.val + 1)) * w + (b.val + 1)) % p256N = 0) :
    shamirWeight frostParams {a, b} a = (w : ZMod p256N) := by
  rw [shamirWeight_pair hab]
  simp only [frostParams, Shamir.point_zmodShamirParams]
  have hle : b.val + 1 ≤ a.val + 1 + p256N := by
    have : 3 ≤ p256N := by decide
    omega
  have hcast : ((a.val + 1 + p256N - (b.val + 1) : ℕ) : ZMod p256N) =
      ((a.val + 1 : ℕ) : ZMod p256N) - ((b.val + 1 : ℕ) : ZMod p256N) := by
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_self, add_zero]
  have hne : ((a.val + 1 : ℕ) : ZMod p256N) - ((b.val + 1 : ℕ) : ZMod p256N) ≠ 0 := by
    rw [← hcast]; intro h0
    exact hd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ p256N).mp h0))
  apply (inv_mul_eq_iff_eq_mul₀ hne).mpr
  have h0 : (((a.val + 1 + p256N - (b.val + 1)) * w + (b.val + 1) : ℕ) : ZMod p256N) = 0 :=
    (ZMod.natCast_eq_zero_iff _ p256N).mpr (Nat.dvd_of_mod_eq_zero heq)
  rw [Nat.cast_add, Nat.cast_mul, hcast] at h0
  linear_combination -h0

private theorem recon_pair_eq {a b : Fin 3} (hab : a ≠ b) {wa wb sa sb : ℕ}
    (hwa : shamirWeight frostParams {a, b} a = (wa : ZMod p256N))
    (hwb : shamirWeight frostParams {a, b} b = (wb : ZMod p256N))
    (hsa : Shamir.share frostParams frostRand (skNat : ZMod p256N) a = (sa : ZMod p256N))
    (hsb : Shamir.share frostParams frostRand (skNat : ZMod p256N) b = (sb : ZMod p256N))
    (hmod : (wa * sa + wb * sb) % p256N = skNat % p256N) :
    (∑ i ∈ ({a, b} : Finset (Fin 3)), shamirWeight frostParams {a, b} i *
      Shamir.share frostParams frostRand (skNat : ZMod p256N) i) = (skNat : ZMod p256N) := by
  rw [Finset.sum_pair hab, hwa, hwb, hsa, hsb, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add]
  exact zmod_cast_eq_of_mod hmod

/-! ### 1. Official RFC 9591 Appendix E.4: Shamir Lagrange weights & key shares -/

/-- Official RFC 9591 Appendix E.4 (locator not verified): exact `FROST.shamirWeight` modulo
`p256N` across all three 2-of-3 quorums (`{1, 3}`, `{1, 2}`, `{2, 3}`), exact `Shamir.share`
participant shares (`s₁, s₂, s₃`), and exact Lagrange secret reconstruction for every quorum. -/
theorem rfc9591_e4_shamir_weights_and_shares :
    shamirWeight frostParams quorum13 0 = (lam13_1Nat : ZMod p256N) ∧
    shamirWeight frostParams quorum13 2 = (lam13_3Nat : ZMod p256N) ∧
    shamirWeight frostParams quorum12 0 = (2 : ZMod p256N) ∧
    shamirWeight frostParams quorum12 1 = ((p256N - 1 : ℕ) : ZMod p256N) ∧
    shamirWeight frostParams quorum23 1 = (3 : ZMod p256N) ∧
    shamirWeight frostParams quorum23 2 = ((p256N - 2 : ℕ) : ZMod p256N) ∧
    Shamir.share frostParams frostRand (skNat : ZMod p256N) 0 = (s1Nat : ZMod p256N) ∧
    Shamir.share frostParams frostRand (skNat : ZMod p256N) 1 = (s2Nat : ZMod p256N) ∧
    Shamir.share frostParams frostRand (skNat : ZMod p256N) 2 = (s3Nat : ZMod p256N) ∧
    (∑ i ∈ quorum13, shamirWeight frostParams quorum13 i *
        Shamir.share frostParams frostRand (skNat : ZMod p256N) i) = (skNat : ZMod p256N) ∧
    (∑ i ∈ quorum12, shamirWeight frostParams quorum12 i *
        Shamir.share frostParams frostRand (skNat : ZMod p256N) i) = (skNat : ZMod p256N) ∧
    (∑ i ∈ quorum23, shamirWeight frostParams quorum23 i *
        Shamir.share frostParams frostRand (skNat : ZMod p256N) i) = (skNat : ZMod p256N) := by
  have h13_1 := sw_eq (a := 0) (b := 2) (by decide) lam13_1Nat (by decide) (by decide)
  have h13_3 : shamirWeight frostParams quorum13 2 = (lam13_3Nat : ZMod p256N) := by
    rw [quorum13, Finset.pair_comm]; exact sw_eq (by decide) _ (by decide) (by decide)
  have h12_1 := sw_eq (a := 0) (b := 1) (by decide) 2 (by decide) (by decide)
  have h12_2 : shamirWeight frostParams quorum12 1 = ((p256N - 1 : ℕ) : ZMod p256N) := by
    rw [quorum12, Finset.pair_comm]; exact sw_eq (by decide) _ (by decide) (by decide)
  have h23_2 := sw_eq (a := 1) (b := 2) (by decide) 3 (by decide) (by decide)
  have h23_3 : shamirWeight frostParams quorum23 2 = ((p256N - 2 : ℕ) : ZMod p256N) := by
    rw [quorum23, Finset.pair_comm]; exact sw_eq (by decide) _ (by decide) (by decide)
  have hs1 := frostShare_eq 0 s1Nat (by decide)
  have hs2 := frostShare_eq 1 s2Nat (by decide)
  have hs3 := frostShare_eq 2 s3Nat (by decide)
  exact ⟨h13_1, h13_3, h12_1, h12_2, h23_2, h23_3, hs1, hs2, hs3,
    recon_pair_eq (by decide) h13_1 h13_3 hs1 hs3 (by decide),
    recon_pair_eq (by decide) h12_1 h12_2 hs1 hs2 (by decide),
    recon_pair_eq (by decide) h23_2 h23_3 hs2 hs3 (by decide)⟩

/-! ### 2. Official RFC 9591 Appendix E.4: group key, verification shares & Round-1 commitments -/

/-- Official RFC 9591 Appendix E.4 (locator not verified): exact `P256.toRaw` coordinates and
33-byte SEC 1 compressed encodings of `group_public_key`, verification shares `VK₁`/`VK₃`, and
`FROST.commitNonces` Round-1 commitments `(D₁, E₁)` and `(D₃, E₃)`. -/
theorem rfc9591_e4_public_key_and_round1_commitments :
    P256.toRaw frostPK.val = some rawPK ∧
    P256.encodeCompressed frostPK.val = pkComp ∧
    P256.toRaw (frostVK 0).val = some rawVK1 ∧
    P256.toRaw (frostVK 2).val = some rawVK3 ∧
    P256.encodeCompressed (frostCommits 0).D.val = d1Comp ∧
    P256.encodeCompressed (frostCommits 0).E.val = e1Comp ∧
    P256.encodeCompressed (frostCommits 2).D.val = d3Comp ∧
    P256.encodeCompressed (frostCommits 2).E.val = e3Comp :=
  ⟨toRaw_pk, encodeCompressed_pk, toRaw_vk1, toRaw_vk3,
    encodeCompressed_of_toRaw toRaw_D1 (by decide) (by decide) (by decide +kernel),
    encodeCompressed_of_toRaw toRaw_E1 (by decide) (by decide) (by decide +kernel),
    encodeCompressed_of_toRaw toRaw_D3 (by decide) (by decide) (by decide +kernel),
    encodeCompressed_of_toRaw toRaw_E3 (by decide) (by decide) (by decide +kernel)⟩

/-! ### 3. Official RFC 9591 Section 6.4 & Appendix E.4: `H₄`, `H₅`, `H₁`, `groupCommit`, `H₂` -/

/-- Official RFC 9591 Section 6.4 and Appendix E.4 (locator not verified): exact `H4(msg)` and
`H5(encoded_commitment_list)` SHA-256 digests, exact `H1` binding factors `ρ₁, ρ₃` via
`HashToCurve.hashToFieldPrime` + `expandMessageXmdSHA256`, exact `FROST.boundCommit` (`B₁, B₃`)
and `FROST.groupCommit` (`R`), and exact `H2(R || PK || msg)` challenge `c`. -/
theorem rfc9591_e4_hash_digests_and_group_commit :
    SHA2.sha256Bytes (dstMsg ++ msgTest) = h4Expected ∧
    SHA2.sha256Bytes (dstCom ++
        (scalar1Bytes ++ d1Comp ++ e1Comp ++ scalar3Bytes ++ d3Comp ++ e3Comp)) = h5Expected ∧
    hashToFieldPrime expandMessageXmdSHA256 p256N 48 dstRho bf1Input 1 = some [rho1Nat] ∧
    hashToFieldPrime expandMessageXmdSHA256 p256N 48 dstRho bf3Input 1 = some [rho3Nat] ∧
    P256.toRaw (boundCommit (frostCommits 0) (rho1Nat : ZMod p256N)).val = some rawB1 ∧
    P256.toRaw (boundCommit (frostCommits 2) (rho3Nat : ZMod p256N)).val = some rawB3 ∧
    P256.toRaw frostR.val = some rawR ∧
    P256.encodeCompressed frostR.val = rComp ∧
    frostH2 frostR frostPK msgTest = (c1Nat : ZMod p256N) :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    toRaw_B1, toRaw_B3, toRaw_R, encodeCompressed_R, frostH2_msgTest⟩

/-! ### 4. Official RFC 9591 Appendix E.4: Round-2 signing, `verifyShare`, `aggregate` & `verify` -/

/-- Official RFC 9591 Appendix E.4 (locator not verified): exact Round-2 `FROST.partialSign`
outputs `z₁, z₃`, canonical `FROST.verifyShare` acceptance for participants 1 and 3, exact
`FROST.aggregate` scalar `z` and 65-byte wire signature `R || z`, and canonical `FROST.verify`
acceptance over `P256Subgroup` using the real RFC 9591 Section 6.4 `H2` challenge. -/
theorem rfc9591_e4_round2_sign_aggregate_and_verify :
    let sig := aggregate quorum13 frostR frostSigShares
    frostSigShares 0 = (z1Nat : ZMod p256N) ∧
    frostSigShares 2 = (z3Nat : ZMod p256N) ∧
    verifyShare subgroupGenerator (frostCommits 0) (rho1Nat : ZMod p256N) (lam13_1Nat : ZMod p256N)
      (c1Nat : ZMod p256N) (frostVK 0) (frostSigShares 0) ∧
    verifyShare subgroupGenerator (frostCommits 2) (rho3Nat : ZMod p256N) (lam13_3Nat : ZMod p256N)
      (c1Nat : ZMod p256N) (frostVK 2) (frostSigShares 2) ∧
    sig.z = (zAggNat : ZMod p256N) ∧
    (P256.encodeCompressed sig.R.val ++ (i2osp 32 zAggNat).getD []) = rComp ++ zAggBytes ∧
    verify subgroupGenerator frostH2 frostPK msgTest sig := by
  refine ⟨frostSigShares_0, frostSigShares_2, ?_, ?_, frostAgg_z, ?_, ?_⟩
  · rw [verifyShare, frostSigShares_0]
    exact Subtype.ext (P256.toRaw_injective
      (toRaw_z1G.trans (toRaw_add _ _ toRaw_B1 toRaw_cLam1VK1 (by decide +kernel)).symm))
  · rw [verifyShare, frostSigShares_2]
    exact Subtype.ext (P256.toRaw_injective
      (toRaw_z3G.trans (toRaw_add _ _ toRaw_B3 toRaw_cLam3VK3 (by decide +kernel)).symm))
  · simp only [aggregate, encodeCompressed_R]
    exact congrArg (rComp ++ ·) (by decide +kernel)
  · rw [verify, frostAgg_z]
    change (zAggNat : ZMod p256N) • subgroupGenerator =
      frostR + frostH2 frostR frostPK msgTest • frostPK
    rw [frostH2_msgTest]
    exact Subtype.ext (P256.toRaw_injective
      (toRaw_zG.trans (toRaw_add _ _ toRaw_R toRaw_cPK (by decide +kernel)).symm))

/-! ### 5. Spec-derived tamper rejections and concrete reused-nonce key-share extraction -/

/-- Spec-derived security witnesses on the RFC 9591 Appendix E.4 session:
1. Tampering participant 1's partial signature (`z₁ + 1`) is rejected by `FROST.verifyShare`.
2. Tampering the aggregated signature scalar (`z + 1`) is rejected by `FROST.verify`.
3. Reusing participant 1's effective nonce across two distinct messages (`"test"` vs `"test2"`,
   yielding distinct RFC 9591 `H₂` challenges `c₁ ≠ c₂`) extracts participant 1's exact secret
   signing share `s₁` via `FROST.recoverShare_of_effectiveNonce_eq` and concrete modular inversion
   modulo `p256N`. -/
theorem rfc9591_e4_tamper_rejections_and_nonce_reuse_recovery :
    ¬ verifyShare subgroupGenerator (frostCommits 0) (rho1Nat : ZMod p256N)
        (lam13_1Nat : ZMod p256N) (c1Nat : ZMod p256N) (frostVK 0)
        (frostSigShares 0 + 1) ∧
    ¬ verify subgroupGenerator frostH2 frostPK msgTest
        ⟨frostR, (aggregate quorum13 frostR frostSigShares).z + 1⟩ ∧
    frostH2 frostR frostPK msgTest2 = (c2Nat : ZMod p256N) ∧
    frostH2 frostR frostPK msgTest ≠ frostH2 frostR frostPK msgTest2 ∧
    partialSign (frostNonces 0) (rho1Nat : ZMod p256N) (lam13_1Nat : ZMod p256N)
        (s1Nat : ZMod p256N) (frostH2 frostR frostPK msgTest2) = (z1AltNat : ZMod p256N) ∧
    ((z1Nat + p256N - z1AltNat) * invDenNat) % p256N = s1Nat ∧
    (partialSign (frostNonces 0) (rho1Nat : ZMod p256N) (lam13_1Nat : ZMod p256N)
        (s1Nat : ZMod p256N) (frostH2 frostR frostPK msgTest) -
      partialSign (frostNonces 0) (rho1Nat : ZMod p256N) (lam13_1Nat : ZMod p256N)
        (s1Nat : ZMod p256N) (frostH2 frostR frostPK msgTest2)) *
      ((lam13_1Nat : ZMod p256N) *
        (frostH2 frostR frostPK msgTest - frostH2 frostR frostPK msgTest2))⁻¹ =
      (s1Nat : ZMod p256N) := by
  have hcne : frostH2 frostR frostPK msgTest ≠ frostH2 frostR frostPK msgTest2 := by
    rw [frostH2_msgTest, frostH2_msgTest2]
    exact fun h => absurd ((ZMod.natCast_eq_natCast_iff' c1Nat c2Nat p256N).mp h) (by decide)
  have hlamNe : (lam13_1Nat : ZMod p256N) ≠ 0 := fun h =>
    absurd (Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff lam13_1Nat p256N).mp h)) (by decide)
  refine ⟨?_, ?_, frostH2_msgTest2, hcne, ?_, by decide,
    recoverShare_of_effectiveNonce_eq rfl hlamNe hcne⟩
  · intro h; rw [verifyShare, frostSigShares_0, add_smul, one_smul] at h
    have hraw := congrArg (fun P : P256Subgroup => P256.toRaw P.val) h
    have hrhs : P256.toRaw ((boundCommit (frostCommits 0) (rho1Nat : ZMod p256N) +
        ((c1Nat : ZMod p256N) * (lam13_1Nat : ZMod p256N)) • frostVK 0).val) = some rawZ1G :=
      toRaw_add _ _ toRaw_B1 toRaw_cLam1VK1 (by decide +kernel)
    rw [toRaw_add _ subgroupGenerator toRaw_z1G P256.toRaw_G rfl, hrhs] at hraw
    exact absurd hraw (by decide +kernel)
  · intro h; rw [verify, frostAgg_z, frostH2_msgTest, add_smul, one_smul] at h
    have hraw := congrArg (fun P : P256Subgroup => P256.toRaw P.val) h
    have hrhs : P256.toRaw ((frostR + (c1Nat : ZMod p256N) • frostPK).val) = some rawZG :=
      toRaw_add _ _ toRaw_R toRaw_cPK (by decide +kernel)
    rw [toRaw_add _ subgroupGenerator toRaw_zG P256.toRaw_G rfl, hrhs] at hraw
    exact absurd hraw (by decide +kernel)
  · rw [frostH2_msgTest2]; simp only [partialSign, effectiveNonce, frostNonces]
    rw [← Nat.cast_mul, ← Nat.cast_add, ← Nat.cast_mul, ← Nat.cast_mul, ← Nat.cast_add]
    exact zmod_cast_eq_of_mod (by decide)

end CslibFrontierTests.Crypto.Vectors.RFC9591Frost
