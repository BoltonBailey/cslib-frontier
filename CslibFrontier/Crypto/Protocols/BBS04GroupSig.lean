/-
Copyright (c) 2026 Abdulrahman Diaa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abdulrahman Diaa
-/

module
-- upstream: candidate

public import CslibFrontier.Init
public import CslibFrontier.Crypto.Protocols.SigmaProtocol.Linear
public import CslibFrontier.Probability.PMF
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearMap
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# BBS04 Short Group Signatures (Algebraic & Exact-`PMF` Core)

Formalizes the fixed-group algebraic and exact-`PMF` core of the group signature construction,
Protocol 1 Sigma-protocol algebra and fixed-ciphertext special HVZK/extraction steps, deterministic
signing/verification/opening algorithms, correctness, opening consistency under rewinding, and
member revocation update after Boneh, Boyen, and Shacham [BonehBoyenShacham2004] (CRYPTO 2004,
LNCS 3152, pp. 41–55; section, equation, lemma, and page locators below follow the authors' full
version `groupsigs.pdf`, 19 pp., as background correspondence; unregistered in
`CslibFrontierResults/`).

Groups `G₁`, `G₂`, `GT` are written additively as `ZMod q`-modules equipped with a `ZMod q`-bilinear
pairing `pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT` (matching `Cslib.Crypto.PairingGroupFamily` and
`Cslib.Crypto.BBSPlusSig`). In additive notation:
* `gpk = (g₁, g₂, h, u, v, w)` (together with `pair`) has `ξ₁ • u = h`, `ξ₂ • v = h`, and
  `w = γ • g₂`.
* Member `i` holds an SDH pair `gsk[i] = (Aᵢ, xᵢ)` with `Aᵢ = (γ + xᵢ)⁻¹ • g₁`, satisfying
  `pair Aᵢ (w + xᵢ • g₂) = pair g₁ g₂`.
* A Linear encryption of `A` with randomness `(α, β)` is `(T₁, T₂, T₃) = (α • u, β • v,
  A + (α + β) • h)`, decrypted by the group manager via `T₃ - (ξ₁ • T₁ + ξ₂ • T₂)`.
* For fixed `ct = (T₁, T₂, T₃)`, the five verification equations (4)–(8) of Protocol 1 (§4,
  pp. 4–5) form a single `ZMod q`-linear map `sdhLinearMap gpk ct` from `Fin 5 → ZMod q`
  (witness `(α, β, x, δ₁, δ₂)`) to `(Fin 4 → G₁) × GT` (commitments `(![R₁, R₂, R₄, R₅], R₃)`),
  instantiating `Cslib.Crypto.Protocols.SigmaProtocol.linear` directly.

## Overview

1. **Key generation and SDH relation (§3.1, §5, pp. 3, 7):** `GroupPublicKey`,
   `ManagerSecretKey`, `MemberSecretKey`, `KeyBundle`, `mkGroupPublicKey`, `mkMemberKey`,
   `keyGenVal`, `ValidManagerKey`, `IsSDHPair`, manager-key validity, SDH validity, uniqueness
   of `A` under left non-degeneracy (`eq_mkMemberKey_of_isSDHPair`), the `γ + x = 0` impossibility
   boundary (`not_isSDHPair_of_add_eq_zero`), and distinctness of user certificates `Aᵢ ≠ Aⱼ` for
   distinct `xᵢ ≠ xⱼ` (`injective_memberKey_A`).
2. **Linear encryption and exact opening recovery (§3.2.1, §5, pp. 4, 8):** `LinearCiphertext`,
   `linEncrypt`, `linDecrypt`, exact decryption (`linDecrypt_linEncrypt`), decryption from
   arbitrary `(α, β)` witnesses (`linDecrypt_eq_of_eq_smul`), and uniformity of `T₃` for a
   uniformly sampled plaintext `A` (`map_linEncrypt_uniform`).
3. **Protocol 1 Sigma-protocol core for SDH pairs (after §4, Equations (1)–(8), Lemmas 4.2–4.4,
   pp. 4–6; unregistered):**
   `SDHCommit`, `Protocol1Transcript`, `ExtractedSDH`, `sdhLinearMap`, `sdhTarget`,
   `proverWitness`, `protocol1Sigma` (via `SigmaProtocol.linear`), `protocol1Simulate`,
   `protocol1FullSimDist`, `protocol1ExtractSDH`, fixed-group completeness
   (`protocol1Sigma_complete`), pre-specified-`(T₁, T₂, T₃)` special HVZK
   (`protocol1Sigma_specialHVZK`), full simulator support acceptance and random-triple translation
   equivalence (`accepts_of_mem_support_protocol1FullSimDist`,
   `protocol1FullSimDist_eq_randomTriple`; computational DLIN hop of Lemma 4.3 / Theorem 4.1 not
   proved), and special-soundness SDH witness extraction with exact opening consistency
   (`protocol1Sigma_specialSoundness`).
4. **Compact group signatures, verification, opening, and correctness (after §5, Equations (9)–(11),
   Theorem 5.1, pp. 7–9; unregistered):** `GroupSignature`, `rederiveCommit`, `signWithCoins`,
   `verify`, `verifyBool`, `openSig`, `openMemberIdx`, `signDist`, verification completeness
   (`verify_signWithCoins`), opening correctness (`openSig_signWithCoins`,
   `openMemberIdx_signWithCoins`), support validity (`verify_of_mem_support_signDist`,
   `openSig_of_mem_support_signDist`), and rewinding-based opening consistency
   (`openSig_eq_extracted_of_fork`).
5. **Member revocation key update (§6, p. 13):** `revokeGroupPublicKey` and `revokeMemberKey`,
   preserving `ŵ = γ • ĝ₂` and `IsSDHPair` for every unrevoked member `x ≠ x₁`
   (`revoke_isSDHPair`).

## Scope

* This module is Layer 1 (algebraic and exact-`PMF` core in fixed additive `ZMod q`-modules)
  toward [BonehBoyenShacham2004] and is **unregistered in `CslibFrontierResults/`** (section,
  equation, lemma, and theorem numbers from `groupsigs.pdf` are background correspondence only; no
  cited BBS04 endpoint is registered here).
* **Protocol 1 zero knowledge (Theorem 4.1 and Lemma 4.3's DLIN hop) is not proved here:** no real
  full-transcript `PMF` or computational Decision Linear (DLIN) indistinguishability hop relating
  `protocol1FullSimDist` to a real Protocol 1 transcript for a fixed member certificate `sk.A` is
  formalized in this module. Only the pre-specified-ciphertext Sigma-protocol special HVZK step
  (`protocol1Sigma_specialHVZK`), simulator support acceptance
  (`accepts_of_mem_support_protocol1FullSimDist`), and the uniform-plaintext translation identity
  (`protocol1FullSimDist_eq_randomTriple`) are proved here (see `Cslib.Crypto.LinearEncryption` for
  the separate DLIN IND-CPA formalization of Linear encryption).
* Random-oracle CPA-full-anonymity reduction to DLIN/Linear Encryption (Theorem 5.2, p. 9),
  random-oracle full-traceability reduction to `q`-SDH via forking (Theorem 5.3, pp. 10–12),
  generic bilinear group lower bounds (§8, pp. 14–16), and asymptotic PPT uniformity are outside
  the scope of this module and deferred to Layer 2.
* `verify` and `signWithCoins` are parameterized by an explicit hash function
  `H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q` (matching Equations (9)–(11), p. 7)
  rather than an interactive `OracleComp` random oracle.
* `protocol1Sigma_specialSoundness` requires `gpk.u ≠ 0` and `gpk.v ≠ 0` (matching §4 p. 4 and
  §5 p. 7 where `h ∈ G₁ \ {0}` and `ξ₁, ξ₂ ∈ Z_q^*`); without `u ≠ 0`, `δ₁` is unconstrained in
  Equation (7) and can forge Equation (6) without an SDH witness.

## Main definitions

* `Cslib.Crypto.Protocols.BBS04GroupSig.GroupPublicKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.ManagerSecretKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.MemberSecretKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.KeyBundle`: BBS04 group public key `(g₁, g₂, h, u, v, w)`
  with pairing `pair`, manager tracing key, member SDH key, and key-generation bundle.
* `Cslib.Crypto.Protocols.BBS04GroupSig.mkGroupPublicKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.mkMemberKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.keyGenVal`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.ValidManagerKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.IsSDHPair`: key generation and SDH/manager validity.
* `Cslib.Crypto.Protocols.BBS04GroupSig.LinearCiphertext`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.linEncrypt`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.linDecrypt`: Linear encryption and manager opening core.
* `Cslib.Crypto.Protocols.BBS04GroupSig.SDHCommit`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.mkSDHCommit`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.mkSDHVec`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.Protocol1Transcript`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.ExtractedSDH`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.sdhLinearMap`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.sdhTarget`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.proverWitness`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.sdhKeyOfLinearPreimage`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1Sigma`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1Simulate`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1FullSimDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1ExtractSDH`: Protocol 1 Sigma-protocol,
  simulators, and SDH witness extractor.
* `Cslib.Crypto.Protocols.BBS04GroupSig.GroupSignature`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.rederiveCommit`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.signWithCoins`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.verify`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.verifyBool`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.openSig`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.openMemberIdx`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.signDist`: compact group signatures, verification, and
  opening.
* `Cslib.Crypto.Protocols.BBS04GroupSig.revokeGroupPublicKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.revokeMemberKey`: Section 6 revocation key updates.

## Main results

* `Cslib.Crypto.Protocols.BBS04GroupSig.validManagerKey_mkGroupPublicKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.isSDHPair_mkMemberKey`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.eq_mkMemberKey_of_isSDHPair`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.not_isSDHPair_of_add_eq_zero`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.injective_memberKey_A`: key-generation soundness,
  uniqueness, sharpness, and member-certificate injectivity.
* `Cslib.Crypto.Protocols.BBS04GroupSig.linDecrypt_linEncrypt`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.linDecrypt_eq_of_eq_smul`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.map_linEncrypt_uniform`: Linear encryption recovery and
  uniformity of `T₃` for a uniformly sampled plaintext `A`.
* `Cslib.Crypto.Protocols.BBS04GroupSig.sdhLinearMap_proverWitness`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.isSDHPair_sdhKeyOfLinearPreimage`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1Sigma_accepts_iff`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1Sigma_complete`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1Sigma_specialHVZK`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1FullSimDist_eq_randomTriple`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.accepts_of_mem_support_protocol1FullSimDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.protocol1Sigma_specialSoundness`: fixed-group Protocol 1
  completeness (after Lemma 4.2), pre-specified-ciphertext special HVZK and simulator translation
  steps toward Lemma 4.3 (DLIN indistinguishability hop from fixed `sk.A` and Theorem 4.1 not
  proved), and fixed-group SDH extraction with opening consistency (after Lemma 4.4); unregistered.
* `Cslib.Crypto.Protocols.BBS04GroupSig.rederiveCommit_eq_iff`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.verify_signWithCoins`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.openSig_signWithCoins`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.openMemberIdx_signWithCoins`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.verify_of_mem_support_signDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.openSig_of_mem_support_signDist`,
  `Cslib.Crypto.Protocols.BBS04GroupSig.openSig_eq_extracted_of_fork`: fixed-group signature
  verification/opening correctness (after Theorem 5.1; unregistered) and rewinding opening
  soundness.
* `Cslib.Crypto.Protocols.BBS04GroupSig.revoke_isSDHPair`: Section 6 revocation preserves SDH
  validity for every unrevoked member.

## References

* [D. Boneh, X. Boyen, and H. Shacham, *Short Group Signatures*][BonehBoyenShacham2004],
  CRYPTO 2004, LNCS 3152, pp. 41–55 (full version `groupsigs.pdf`, Sections 3.1, 3.2.1, 4, 5, 6,
  pp. 3–13).
-/

public section

namespace Cslib.Crypto.Protocols.BBS04GroupSig

open Cslib.Probability Cslib.Crypto.Protocols

/-! ### 1. Group Public Key, Keys, and SDH Membership Relation -/

/-- BBS04 group public key `gpk = (g₁, g₂, h, u, v, w)` together with the `ZMod q`-bilinear
pairing `pair : G₁ →ₗ G₂ →ₗ GT` ([BonehBoyenShacham2004], §5 `KeyGen`, p. 7). -/
structure GroupPublicKey (G₁ G₂ GT : Type) (q : ℕ)
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Base generator `g₁ ∈ G₁`. -/
  g₁ : G₁
  /-- Base generator `g₂ ∈ G₂`. -/
  g₂ : G₂
  /-- Linear encryption base `h ∈ G₁`. -/
  h : G₁
  /-- Linear encryption key `u ∈ G₁` satisfying `ξ₁ • u = h`. -/
  u : G₁
  /-- Linear encryption key `v ∈ G₁` satisfying `ξ₂ • v = h`. -/
  v : G₁
  /-- Issuer public key `w = γ • g₂ ∈ G₂`. -/
  w : G₂
  /-- Bilinear pairing `e : G₁ × G₂ → GT`. -/
  pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT

/-- Group manager tracing secret key `gmsk = (ξ₁, ξ₂)` ([BonehBoyenShacham2004], §5, p. 7). -/
@[ext] structure ManagerSecretKey (q : ℕ) where
  /-- First Linear decryption exponent `ξ₁`. -/
  ξ₁ : ZMod q
  /-- Second Linear decryption exponent `ξ₂`. -/
  ξ₂ : ZMod q

/-- Group member signing key `gsk[i] = (A, x)` ([BonehBoyenShacham2004], §5, p. 7). -/
@[ext] structure MemberSecretKey (G₁ : Type) (q : ℕ) where
  /-- SDH certificate `A = (γ + x)⁻¹ • g₁ ∈ G₁`. -/
  A : G₁
  /-- Member secret exponent `x ∈ ZMod q`. -/
  x : ZMod q
  deriving DecidableEq

/-- Complete output `(gpk, gmsk, gsk)` of `KeyGen(n)` ([BonehBoyenShacham2004], §5, p. 7). -/
structure KeyBundle (G₁ G₂ GT : Type) (q n : ℕ)
    [AddCommGroup G₁] [Module (ZMod q) G₁]
    [AddCommGroup G₂] [Module (ZMod q) G₂]
    [AddCommGroup GT] [Module (ZMod q) GT] where
  /-- Group public key. -/
  gpk : GroupPublicKey G₁ G₂ GT q
  /-- Group manager tracing key. -/
  gmsk : ManagerSecretKey q
  /-- Member signing keys indexed by `Fin n`. -/
  gsk : Fin n → MemberSecretKey G₁ q

section Algebra

variable {G₁ G₂ GT : Type} {q : ℕ}
variable [AddCommGroup G₁] [Module (ZMod q) G₁]
variable [AddCommGroup G₂] [Module (ZMod q) G₂]
variable [AddCommGroup GT] [Module (ZMod q) GT]

/-- Construct `gpk = (g₁, g₂, h, ξ₁⁻¹ • h, ξ₂⁻¹ • h, γ • g₂)` with pairing `pair`
([BonehBoyenShacham2004], §5 `KeyGen`, p. 7). -/
@[expose] def mkGroupPublicKey (g₁ : G₁) (g₂ : G₂) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (h : G₁) (gmsk : ManagerSecretKey q) (γ : ZMod q) : GroupPublicKey G₁ G₂ GT q where
  g₁ := g₁
  g₂ := g₂
  h := h
  u := gmsk.ξ₁⁻¹ • h
  v := gmsk.ξ₂⁻¹ • h
  w := γ • g₂
  pair := pair

/-- Construct member SDH key `gsk = ((γ + x)⁻¹ • g₁, x)` ([BonehBoyenShacham2004], §5, p. 7). -/
@[expose] def mkMemberKey (g₁ : G₁) (γ x : ZMod q) : MemberSecretKey G₁ q where
  A := (γ + x)⁻¹ • g₁
  x := x

/-- Deterministic BBS04 `KeyGen(n)` from chosen `(g₁, g₂, pair, h, gmsk, γ, xs)`
([BonehBoyenShacham2004], §5, p. 7). -/
@[expose] def keyGenVal {n : ℕ} (g₁ : G₁) (g₂ : G₂) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (h : G₁) (gmsk : ManagerSecretKey q) (γ : ZMod q) (xs : Fin n → ZMod q) :
    KeyBundle G₁ G₂ GT q n where
  gpk := mkGroupPublicKey g₁ g₂ pair h gmsk γ
  gmsk := gmsk
  gsk i := mkMemberKey g₁ γ (xs i)

/-- Manager-key consistency `ξ₁ • u = h ∧ ξ₂ • v = h` ([BonehBoyenShacham2004], §3.2.1, p. 4). -/
@[expose] def ValidManagerKey (gpk : GroupPublicKey G₁ G₂ GT q) (gmsk : ManagerSecretKey q) :
    Prop :=
  gmsk.ξ₁ • gpk.u = gpk.h ∧ gmsk.ξ₂ • gpk.v = gpk.h

/-- Pairing SDH relation `e(A, w + x • g₂) = e(g₁, g₂)` ([BonehBoyenShacham2004], §4, p. 4). -/
@[expose] def IsSDHPair (gpk : GroupPublicKey G₁ G₂ GT q) (sk : MemberSecretKey G₁ q) : Prop :=
  gpk.pair sk.A (gpk.w + sk.x • gpk.g₂) = gpk.pair gpk.g₁ gpk.g₂

/-- For prime `q` and nonzero manager exponents `ξ₁, ξ₂ ≠ 0`, `mkGroupPublicKey` satisfies
`ValidManagerKey`. -/
theorem validManagerKey_mkGroupPublicKey [Fact q.Prime] (g₁ : G₁) (g₂ : G₂)
    (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT) (h : G₁) (gmsk : ManagerSecretKey q) (γ : ZMod q)
    (hξ₁ : gmsk.ξ₁ ≠ 0) (hξ₂ : gmsk.ξ₂ ≠ 0) :
    ValidManagerKey (mkGroupPublicKey g₁ g₂ pair h gmsk γ) gmsk := by
  constructor
  · change gmsk.ξ₁ • (gmsk.ξ₁⁻¹ • h) = h
    rw [← mul_smul, mul_inv_cancel₀ hξ₁, one_smul]
  · change gmsk.ξ₂ • (gmsk.ξ₂⁻¹ • h) = h
    rw [← mul_smul, mul_inv_cancel₀ hξ₂, one_smul]

/-- For prime `q` and `γ + x ≠ 0`, `mkMemberKey gpk.g₁ γ x` satisfies the pairing SDH relation
with respect to `w = γ • g₂` ([BonehBoyenShacham2004], §5, p. 7). -/
theorem isSDHPair_mkMemberKey [Fact q.Prime] (gpk : GroupPublicKey G₁ G₂ GT q)
    (γ x : ZMod q) (hw : gpk.w = γ • gpk.g₂) (hγx : γ + x ≠ 0) :
    IsSDHPair gpk (mkMemberKey gpk.g₁ γ x) := by
  simp only [IsSDHPair, mkMemberKey, hw, ← add_smul, map_smul, LinearMap.smul_apply, ← mul_smul,
    mul_inv_cancel₀ hγx, one_smul]

/-- Under left non-degeneracy of `pair · g₂`, any SDH pair `(A, x)` with `γ + x ≠ 0` uniquely
determines `A = (γ + x)⁻¹ • g₁`. -/
theorem eq_mkMemberKey_of_isSDHPair [Fact q.Prime] (gpk : GroupPublicKey G₁ G₂ GT q)
    (γ : ZMod q) (hw : gpk.w = γ • gpk.g₂) (hnd : ∀ a : G₁, gpk.pair a gpk.g₂ = 0 → a = 0)
    (sk : MemberSecretKey G₁ q) (hγx : γ + sk.x ≠ 0) (hsdh : IsSDHPair gpk sk) :
    sk = mkMemberKey gpk.g₁ γ sk.x := by
  ext
  · have hcomp := isSDHPair_mkMemberKey gpk γ sk.x hw hγx
    rw [IsSDHPair, hw, ← add_smul, map_smul] at hsdh hcomp
    have hdiff : (γ + sk.x) • gpk.pair (sk.A - (mkMemberKey gpk.g₁ γ sk.x).A) gpk.g₂ = 0 := by
      rw [map_sub, LinearMap.sub_apply, smul_sub, sub_eq_zero]
      exact hsdh.trans hcomp.symm
    have hker : gpk.pair (sk.A - (mkMemberKey gpk.g₁ γ sk.x).A) gpk.g₂ = 0 := by
      have hmul := congrArg ((γ + sk.x)⁻¹ • ·) hdiff
      rwa [← mul_smul, inv_mul_cancel₀ hγx, one_smul, smul_zero] at hmul
    exact sub_eq_zero.mp (hnd _ hker)
  · rfl

/-- Boundary sharpness for `γ + x ≠ 0`: when `γ + sk.x = 0` and `pair g₁ g₂ ≠ 0`, no element
`sk.A : G₁` satisfies `IsSDHPair`. -/
theorem not_isSDHPair_of_add_eq_zero (gpk : GroupPublicKey G₁ G₂ GT q)
    (γ : ZMod q) (hw : gpk.w = γ • gpk.g₂) (hg : gpk.pair gpk.g₁ gpk.g₂ ≠ 0)
    (sk : MemberSecretKey G₁ q) (hγx : γ + sk.x = 0) :
    ¬ IsSDHPair gpk sk := by
  intro hsdh
  rw [IsSDHPair, hw, ← add_smul, hγx, zero_smul, map_zero] at hsdh
  exact hg hsdh.symm

omit [AddCommGroup G₂] [Module (ZMod q) G₂] [AddCommGroup GT] [Module (ZMod q) GT] in
/-- Distinct member exponents `x₁ ≠ x₂` produce distinct certificates `A₁ ≠ A₂` when `g₁ ≠ 0`,
guaranteeing unambiguous opening lookup. -/
theorem injective_memberKey_A [Fact q.Prime] (g₁ : G₁) (γ : ZMod q) (hg₁ : g₁ ≠ 0)
    {x₁ x₂ : ZMod q} (hA : (mkMemberKey g₁ γ x₁).A = (mkMemberKey g₁ γ x₂).A) :
    x₁ = x₂ := by
  change (γ + x₁)⁻¹ • g₁ = (γ + x₂)⁻¹ • g₁ at hA
  have hsub : ((γ + x₁)⁻¹ - (γ + x₂)⁻¹) • g₁ = 0 := by
    rw [sub_smul, hA, sub_self]
  have hinv : (γ + x₁)⁻¹ = (γ + x₂)⁻¹ := sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hg₁)
  exact add_left_cancel (inv_injective hinv)

/-! ### 2. Linear Encryption Core and Exact Manager Opening -/

/-- A Linear encryption triple `(T₁, T₂, T₃)` in `G₁` ([BonehBoyenShacham2004], §3.2.1, p. 4). -/
@[ext] structure LinearCiphertext (G₁ : Type) where
  /-- First blinding component `T₁ = α • u`. -/
  T₁ : G₁
  /-- Second blinding component `T₂ = β • v`. -/
  T₂ : G₁
  /-- Masked payload `T₃ = A + (α + β) • h`. -/
  T₃ : G₁
  deriving DecidableEq

/-- Linear encryption of `A ∈ G₁` under `gpk` with randomness `(α, β)`
([BonehBoyenShacham2004], §3.2.1, p. 4; §4 Eq. (1)). -/
@[expose] def linEncrypt (gpk : GroupPublicKey G₁ G₂ GT q) (A : G₁) (α β : ZMod q) :
    LinearCiphertext G₁ where
  T₁ := α • gpk.u
  T₂ := β • gpk.v
  T₃ := A + (α + β) • gpk.h

/-- Linear decryption `T₃ - (ξ₁ • T₁ + ξ₂ • T₂)` by the group manager
([BonehBoyenShacham2004], §3.2.1, p. 4; §5 `Open`, p. 8). -/
@[expose] def linDecrypt (gmsk : ManagerSecretKey q) (ct : LinearCiphertext G₁) : G₁ :=
  ct.T₃ - (gmsk.ξ₁ • ct.T₁ + gmsk.ξ₂ • ct.T₂)

/-- Any ciphertext whose first two components lie in the spans `α • u` and `β • v` decrypts
under a valid manager key to `T₃ - (α + β) • h` ([BonehBoyenShacham2004], Lemma 4.4, p. 6). -/
theorem linDecrypt_eq_of_eq_smul (gpk : GroupPublicKey G₁ G₂ GT q) (gmsk : ManagerSecretKey q)
    (hvalid : ValidManagerKey gpk gmsk) (ct : LinearCiphertext G₁) {α β : ZMod q}
    (hT₁ : ct.T₁ = α • gpk.u) (hT₂ : ct.T₂ = β • gpk.v) :
    linDecrypt gmsk ct = ct.T₃ - (α + β) • gpk.h := by
  rcases hvalid with ⟨hξ₁, hξ₂⟩
  simp only [linDecrypt, hT₁, hT₂]
  rw [smul_comm gmsk.ξ₁ α, smul_comm gmsk.ξ₂ β, hξ₁, hξ₂, ← add_smul]

/-- Exact decryption of an honest Linear ciphertext under any valid manager key
([BonehBoyenShacham2004], §3.2.1, p. 4). -/
theorem linDecrypt_linEncrypt (gpk : GroupPublicKey G₁ G₂ GT q) (gmsk : ManagerSecretKey q)
    (hvalid : ValidManagerKey gpk gmsk) (A : G₁) (α β : ZMod q) :
    linDecrypt gmsk (linEncrypt gpk A α β) = A := by
  rw [linDecrypt_eq_of_eq_smul gpk gmsk hvalid (linEncrypt gpk A α β) rfl rfl]
  exact add_sub_cancel_right A ((α + β) • gpk.h)

/-- Uniform-message Linear encryption produces `(α • u, β • v, C)` with uniform independent `C`
(used in the Protocol 1 full simulator of [BonehBoyenShacham2004], Lemma 4.3, p. 5). -/
theorem map_linEncrypt_uniform [Fintype G₁] [Nonempty G₁] (gpk : GroupPublicKey G₁ G₂ GT q)
    (α β : ZMod q) :
    (PMF.uniformOfFintype G₁).map (fun A => linEncrypt gpk A α β) =
      (PMF.uniformOfFintype G₁).map (fun C => ⟨α • gpk.u, β • gpk.v, C⟩) := by
  relabel_uniform (Equiv.addRight ((α + β) • gpk.h))

/-! ### 3. Protocol 1: Zero-Knowledge Proof of Knowledge of an SDH Pair (§4, pp. 4–6) -/

/-- Commitment space `(![R₁, R₂, R₄, R₅], R₃)` of Protocol 1 ([BonehBoyenShacham2004], §4 Eq. (2),
p. 4), laid out as `(Fin 4 → G₁) × GT` to match `SigmaProtocol.linear`. -/
abbrev SDHCommit (G₁ GT : Type) : Type :=
  (Fin 4 → G₁) × GT

/-- Construct a Protocol 1 commitment `(R₁, R₂, R₃, R₄, R₅)` in `SDHCommit G₁ GT`. -/
@[expose] def mkSDHCommit (R₁ R₂ : G₁) (R₃ : GT) (R₄ R₅ : G₁) : SDHCommit G₁ GT :=
  (fun i => match i with
    | ⟨0, _⟩ => R₁
    | ⟨1, _⟩ => R₂
    | ⟨2, _⟩ => R₄
    | ⟨3, _⟩ => R₅,
   R₃)

/-- Pack the five scalar witness coordinates `(α, β, x, δ₁, δ₂)` into `Fin 5 → ZMod q`
([BonehBoyenShacham2004], §4, p. 4). -/
@[expose] def mkSDHVec (α β x δ₁ δ₂ : ZMod q) : Fin 5 → ZMod q :=
  fun i => match i with
    | ⟨0, _⟩ => α
    | ⟨1, _⟩ => β
    | ⟨2, _⟩ => x
    | ⟨3, _⟩ => δ₁
    | ⟨4, _⟩ => δ₂

/-- Full Protocol 1 transcript `(ct, commit, challenge, response)` ([BonehBoyenShacham2004], §4,
pp. 4–6). -/
structure Protocol1Transcript (G₁ GT C : Type) (q : ℕ) where
  /-- Linear ciphertext `(T₁, T₂, T₃)`. -/
  ct : LinearCiphertext G₁
  /-- Prover commitment `(R₁, R₂, R₃, R₄, R₅)`. -/
  commit : SDHCommit G₁ GT
  /-- Verifier challenge `c`. -/
  challenge : C
  /-- Prover response `(sα, sβ, sₓ, sδ₁, sδ₂)`. -/
  response : Fin 5 → ZMod q

/-- Extracted SDH witness `(sk, α, β)` produced by Protocol 1's extractor
([BonehBoyenShacham2004], Lemma 4.4, p. 6). -/
structure ExtractedSDH (G₁ : Type) (q : ℕ) where
  /-- Extracted SDH member key `(Ã, x̃)`. -/
  sk : MemberSecretKey G₁ q
  /-- Extracted first Linear encryption randomness `α̃`. -/
  α : ZMod q
  /-- Extracted second Linear encryption randomness `β̃`. -/
  β : ZMod q

/-- Honest prover's 5-coordinate witness `(α, β, sk.x, sk.x * α, sk.x * β)` for Protocol 1
([BonehBoyenShacham2004], §4, p. 4). -/
@[expose] def proverWitness (sk : MemberSecretKey G₁ q) (α β : ZMod q) : Fin 5 → ZMod q :=
  mkSDHVec α β sk.x (sk.x * α) (sk.x * β)

/-- The `ZMod q`-linear map encoding the five left-hand sides of Protocol 1 Equations (4)–(8)
([BonehBoyenShacham2004], §4, pp. 4–5) for a fixed ciphertext `ct = (T₁, T₂, T₃)`. -/
@[expose] def sdhLinearMap (gpk : GroupPublicKey G₁ G₂ GT q) (ct : LinearCiphertext G₁) :
    (Fin 5 → ZMod q) →ₗ[ZMod q] SDHCommit G₁ GT where
  toFun v :=
    mkSDHCommit
      (v 0 • gpk.u)
      (v 1 • gpk.v)
      (v 2 • gpk.pair ct.T₃ gpk.g₂ -
        (v 0 + v 1) • gpk.pair gpk.h gpk.w -
        (v 3 + v 4) • gpk.pair gpk.h gpk.g₂)
      (v 2 • ct.T₁ - v 3 • gpk.u)
      (v 2 • ct.T₂ - v 4 • gpk.v)
  map_add' x y := by
    refine Prod.ext (funext fun i => ?_) ?_
    · fin_cases i <;>
        simp only [mkSDHCommit, Prod.fst_add, Pi.add_apply] <;>
        module
    · simp only [mkSDHCommit, Prod.snd_add, Pi.add_apply]
      module
  map_smul' a x := by
    refine Prod.ext (funext fun i => ?_) ?_
    · fin_cases i <;>
        simp only [mkSDHCommit, RingHom.id_apply, Prod.smul_fst, Pi.smul_apply, smul_eq_mul] <;>
        module
    · simp only [mkSDHCommit, RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
      module

/-- Target vector `(![T₁, T₂, 0, 0], e(g₁, g₂) - e(T₃, w))` for Protocol 1 Equations (4)–(8)
([BonehBoyenShacham2004], §4, pp. 4–5). -/
@[expose] def sdhTarget (gpk : GroupPublicKey G₁ G₂ GT q) (ct : LinearCiphertext G₁) :
    SDHCommit G₁ GT :=
  mkSDHCommit ct.T₁ ct.T₂ (gpk.pair gpk.g₁ gpk.g₂ - gpk.pair ct.T₃ gpk.w) 0 0

/-- An honest SDH pair `(A, x)` with `ct = linEncrypt gpk A α β` satisfies the five linear
relations of Protocol 1 ([BonehBoyenShacham2004], §4, p. 4). -/
theorem sdhLinearMap_proverWitness (gpk : GroupPublicKey G₁ G₂ GT q)
    (sk : MemberSecretKey G₁ q) (hsdh : IsSDHPair gpk sk) (α β : ZMod q) :
    sdhLinearMap gpk (linEncrypt gpk sk.A α β) (proverWitness sk α β) =
      sdhTarget gpk (linEncrypt gpk sk.A α β) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · fin_cases i <;>
      simp only [sdhLinearMap, sdhTarget, mkSDHCommit, proverWitness, mkSDHVec, linEncrypt,
        LinearMap.coe_mk, AddHom.coe_mk] <;>
      module
  · simp only [sdhLinearMap, sdhTarget, mkSDHCommit, proverWitness, mkSDHVec, linEncrypt,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hpair : gpk.pair sk.A gpk.w + sk.x • gpk.pair sk.A gpk.g₂ =
        gpk.pair gpk.g₁ gpk.g₂ := by
      simpa only [IsSDHPair, map_add, map_smul] using hsdh
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply]
    rw [← hpair]
    module

/-- Extract an SDH member key `(T₃ - (α + β) • h, x)` from a linear preimage `v = (α, β, x, δ₁,
δ₂)` of `sdhTarget` ([BonehBoyenShacham2004], Lemma 4.4, p. 6). -/
@[expose] def sdhKeyOfLinearPreimage (gpk : GroupPublicKey G₁ G₂ GT q) (ct : LinearCiphertext G₁)
    (v : Fin 5 → ZMod q) : MemberSecretKey G₁ q where
  A := ct.T₃ - (v 0 + v 1) • gpk.h
  x := v 2

private theorem isSDHPair_sdhKeyOfLinearPreimage_of_ann (gpk : GroupPublicKey G₁ G₂ GT q)
    (hu : ∀ a : ZMod q, a • gpk.u = 0 → a • gpk.h = 0)
    (hv : ∀ b : ZMod q, b • gpk.v = 0 → b • gpk.h = 0)
    (ct : LinearCiphertext G₁) (s : Fin 5 → ZMod q)
    (hpre : sdhLinearMap gpk ct s = sdhTarget gpk ct) :
    IsSDHPair gpk (sdhKeyOfLinearPreimage gpk ct s) ∧
      ct = linEncrypt gpk (sdhKeyOfLinearPreimage gpk ct s).A (s 0) (s 1) := by
  have h0 : s 0 • gpk.u = ct.T₁ := congrFun (congrArg Prod.fst hpre) 0
  have h1 : s 1 • gpk.v = ct.T₂ := congrFun (congrArg Prod.fst hpre) 1
  have h4 : s 2 • ct.T₁ - s 3 • gpk.u = 0 := congrFun (congrArg Prod.fst hpre) 2
  have h5 : s 2 • ct.T₂ - s 4 • gpk.v = 0 := congrFun (congrArg Prod.fst hpre) 3
  have h3 : s 2 • gpk.pair ct.T₃ gpk.g₂ -
      (s 0 + s 1) • gpk.pair gpk.h gpk.w -
      (s 3 + s 4) • gpk.pair gpk.h gpk.g₂ =
      gpk.pair gpk.g₁ gpk.g₂ - gpk.pair ct.T₃ gpk.w := congrArg Prod.snd hpre
  have hδ₁h : s 3 • gpk.h = (s 2 * s 0) • gpk.h := by
    have hmul : (s 2 * s 0 - s 3) • gpk.u = 0 := by
      rw [sub_smul, mul_smul, h0]
      exact h4
    have h0h := hu _ hmul
    rw [sub_smul] at h0h
    exact (sub_eq_zero.mp h0h).symm
  have hδ₂h : s 4 • gpk.h = (s 2 * s 1) • gpk.h := by
    have hmul : (s 2 * s 1 - s 4) • gpk.v = 0 := by
      rw [sub_smul, mul_smul, h1]
      exact h5
    have h0h := hv _ hmul
    rw [sub_smul] at h0h
    exact (sub_eq_zero.mp h0h).symm
  have hpair : (s 3 + s 4) • gpk.pair gpk.h gpk.g₂ =
      (s 2 * (s 0 + s 1)) • gpk.pair gpk.h gpk.g₂ := by
    rw [← LinearMap.smul_apply, ← map_smul, add_smul, hδ₁h, hδ₂h, ← add_smul, ← mul_add,
      map_smul, LinearMap.smul_apply]
  constructor
  · simp only [IsSDHPair, sdhKeyOfLinearPreimage, map_sub, map_add, map_smul,
      LinearMap.sub_apply, LinearMap.smul_apply]
    rw [hpair] at h3
    have h3' := eq_add_of_sub_eq h3.symm
    rw [h3']
    module
  · refine LinearCiphertext.ext h0.symm h1.symm ?_
    simp [linEncrypt, sdhKeyOfLinearPreimage]

/-- Any linear preimage `v` of `sdhTarget gpk ct` (for prime `q` and nonzero `u, v`)
yields a valid SDH pair `sk = sdhKeyOfLinearPreimage gpk ct v` such that `ct` is a Linear
encryption of `sk.A` with randomness `(v 0, v 1)` ([BonehBoyenShacham2004], Lemma 4.4, p. 6). -/
theorem isSDHPair_sdhKeyOfLinearPreimage [Fact q.Prime] (gpk : GroupPublicKey G₁ G₂ GT q)
    (hu : gpk.u ≠ 0) (hv : gpk.v ≠ 0) (ct : LinearCiphertext G₁) (s : Fin 5 → ZMod q)
    (hpre : sdhLinearMap gpk ct s = sdhTarget gpk ct) :
    IsSDHPair gpk (sdhKeyOfLinearPreimage gpk ct s) ∧
      ct = linEncrypt gpk (sdhKeyOfLinearPreimage gpk ct s).A (s 0) (s 1) :=
  isSDHPair_sdhKeyOfLinearPreimage_of_ann gpk
    (fun _ ha => by rw [(smul_eq_zero.mp ha).resolve_right hu, zero_smul])
    (fun _ hb => by rw [(smul_eq_zero.mp hb).resolve_right hv, zero_smul])
    ct s hpre

section SigmaInst

variable {C : Type}

/-- Protocol 1 as a `SigmaProtocol` via `SigmaProtocol.linear` ([BonehBoyenShacham2004], §4,
Equations (1)–(8), pp. 4–5) for fixed ciphertext statement `ct = (T₁, T₂, T₃)`. -/
@[expose] noncomputable def protocol1Sigma [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q) :
    SigmaProtocol (Fin 5 → ZMod q) (LinearCiphertext G₁) (SDHCommit G₁ GT) C (Fin 5 → ZMod q) :=
  SigmaProtocol.linear (sdhLinearMap gpk) (sdhTarget gpk) ι

/-- Protocol 1 pre-specified-`(T₁, T₂, T₃)` special HVZK simulator via
`SigmaProtocol.linearSimulate` ([BonehBoyenShacham2004], Lemma 4.3, p. 6). -/
@[expose] noncomputable def protocol1Simulate [NeZero q] (gpk : GroupPublicKey G₁ G₂ GT q)
    (ι : C ↪ ZMod q) :
    LinearCiphertext G₁ → C → PMF (SDHCommit G₁ GT × (Fin 5 → ZMod q)) :=
  SigmaProtocol.linearSimulate (sdhLinearMap gpk) (sdhTarget gpk) ι

/-- Explicit SDH witness extractor for Protocol 1 ([BonehBoyenShacham2004], Lemma 4.4, p. 6):
recovers `⟨⟨Ã, x̃⟩, α̃, β̃⟩` from two accepting conversations with distinct challenges. -/
@[expose] def protocol1ExtractSDH (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q)
    (ct : LinearCiphertext G₁) (R : SDHCommit G₁ GT) (c : C) (s : Fin 5 → ZMod q)
    (c' : C) (s' : Fin 5 → ZMod q) : ExtractedSDH G₁ q :=
  let v := SigmaProtocol.linearExtract ι ct R c s c' s'
  ⟨sdhKeyOfLinearPreimage gpk ct v, v 0, v 1⟩

/-- Protocol 1 verification is equivalent to the five BBS04 Equations (4)–(8)
([BonehBoyenShacham2004], §4, p. 5). -/
theorem protocol1Sigma_accepts_iff [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q)
    (ct : LinearCiphertext G₁) (R : SDHCommit G₁ GT) (c : C) (s : Fin 5 → ZMod q) :
    (protocol1Sigma gpk ι).Accepts ct R c s ↔
      s 0 • gpk.u = R.1 0 + ι c • ct.T₁ ∧
      s 1 • gpk.v = R.1 1 + ι c • ct.T₂ ∧
      s 2 • gpk.pair ct.T₃ gpk.g₂ -
          (s 0 + s 1) • gpk.pair gpk.h gpk.w -
          (s 3 + s 4) • gpk.pair gpk.h gpk.g₂ =
        R.2 + ι c • (gpk.pair gpk.g₁ gpk.g₂ - gpk.pair ct.T₃ gpk.w) ∧
      s 2 • ct.T₁ - s 3 • gpk.u = R.1 2 ∧
      s 2 • ct.T₂ - s 4 • gpk.v = R.1 3 := by
  rw [protocol1Sigma, SigmaProtocol.linear_accepts_iff, Prod.ext_iff, funext_iff]
  constructor
  · rintro ⟨hf, hs⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using hf 0
    · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using hf 1
    · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using hs
    · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using hf 2
    · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using hf 3
  · rintro ⟨h0, h1, h3, h4, h5⟩
    refine ⟨fun i => ?_, ?_⟩
    · fin_cases i
      · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using h0
      · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using h1
      · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using h4
      · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using h5
    · simpa [sdhLinearMap, sdhTarget, mkSDHCommit] using h3

/-- Fixed-group algebraic completeness step for Protocol 1 (unregistered, after
[BonehBoyenShacham2004], Lemma 4.2, p. 5): an honest prover with an SDH pair `sk` and
`ct = linEncrypt gpk sk.A α β` is always accepted. -/
theorem protocol1Sigma_complete [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q) :
    (protocol1Sigma gpk ι).Complete
      (fun v ct => ∃ sk α β, IsSDHPair gpk sk ∧ ct = linEncrypt gpk sk.A α β ∧
        v = proverWitness sk α β) :=
  (SigmaProtocol.linear_complete _ _ ι).mono fun _ _ ⟨sk, α, β, hsdh, hct, hv⟩ => by
    subst hct hv
    exact sdhLinearMap_proverWitness gpk sk hsdh α β

/-- Step of [BonehBoyenShacham2004], Lemma 4.3 (p. 6; unregistered): falls short of Lemma 4.3 and
Theorem 4.1 because it conditions on a pre-specified ciphertext `ct = (T₁, T₂, T₃)` and does not
prove the computational DLIN indistinguishability hop from a real full transcript for a fixed
member certificate `sk.A`. For every valid `(ct, proverWitness)` and fixed challenge `c`,
`protocol1Simulate` reproduces the exact honest Sigma-protocol transcript distribution and always
outputs accepting transcripts. -/
theorem protocol1Sigma_specialHVZK [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q) :
    (protocol1Sigma gpk ι).SpecialHVZK
      (fun v ct => ∃ sk α β, IsSDHPair gpk sk ∧ ct = linEncrypt gpk sk.A α β ∧
        v = proverWitness sk α β)
      (protocol1Simulate gpk ι) :=
  (SigmaProtocol.linear_specialHVZK _ _ ι).mono fun _ _ ⟨sk, α, β, hsdh, hct, hv⟩ => by
    subst hct hv
    exact sdhLinearMap_proverWitness gpk sk hsdh α β

/-- Full Protocol 1 transcript simulator distribution (step of [BonehBoyenShacham2004], Lemma 4.3,
pp. 5–6; unregistered, DLIN indistinguishability from real transcripts for fixed `sk.A` not
proved): samples uniform `A ← G₁`, `α, β ← ZMod q`, `c ← C`, forms `ct = linEncrypt gpk A α β`,
and runs `protocol1Simulate` on `(ct, c)`. -/
@[expose] noncomputable def protocol1FullSimDist [NeZero q] [Fintype G₁] [Nonempty G₁]
    [Fintype C] [Nonempty C] (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q) :
    PMF (Protocol1Transcript G₁ GT C q) := do
  let α ← PMF.uniformOfFintype (ZMod q)
  let β ← PMF.uniformOfFintype (ZMod q)
  let A ← PMF.uniformOfFintype G₁
  let c ← PMF.uniformOfFintype C
  let ct := linEncrypt gpk A α β
  let Rs ← protocol1Simulate gpk ι ct c
  return ⟨ct, Rs.1, c, Rs.2⟩

/-- Step of [BonehBoyenShacham2004], Lemma 4.3 (p. 6; unregistered): falls short of Lemma 4.3 and
Theorem 4.1 because the computational DLIN indistinguishability hop from real transcripts for a
fixed `sk.A` is not proved. Every transcript in the support of `protocol1FullSimDist` is
accepting. -/
theorem accepts_of_mem_support_protocol1FullSimDist [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    [Fintype G₁] [Nonempty G₁] [Fintype C] [Nonempty C]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q)
    {tr : Protocol1Transcript G₁ GT C q}
    (htr : tr ∈ (protocol1FullSimDist gpk ι).support) :
    (protocol1Sigma gpk ι).Accepts tr.ct tr.commit tr.challenge tr.response := by
  supp_cases htr [protocol1FullSimDist] with ⟨α, β, A, c, Rs, hRs, rfl⟩
  exact (SigmaProtocol.linear_specialHVZK (sdhLinearMap gpk) (sdhTarget gpk) ι).accepts
    (linEncrypt gpk A α β) c Rs hRs

/-- Step of [BonehBoyenShacham2004], Lemma 4.3 (p. 5; unregistered): falls short of Lemma 4.3 and
Theorem 4.1 because no real full-transcript `PMF` or computational DLIN indistinguishability hop
from a fixed member certificate `sk.A` is proved. Replacing `A + (α + β) • h` by an independent
uniform `T₃ ← G₁` leaves `protocol1FullSimDist` identically distributed. -/
theorem protocol1FullSimDist_eq_randomTriple [NeZero q] [Fintype G₁] [Nonempty G₁]
    [Fintype C] [Nonempty C] (gpk : GroupPublicKey G₁ G₂ GT q) (ι : C ↪ ZMod q) :
    protocol1FullSimDist gpk ι = do
      let α ← PMF.uniformOfFintype (ZMod q)
      let β ← PMF.uniformOfFintype (ZMod q)
      let T₃ ← PMF.uniformOfFintype G₁
      let c ← PMF.uniformOfFintype C
      let ct : LinearCiphertext G₁ := ⟨α • gpk.u, β • gpk.v, T₃⟩
      let Rs ← protocol1Simulate gpk ι ct c
      return ⟨ct, Rs.1, c, Rs.2⟩ := by
  simp only [protocol1FullSimDist, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure]
  congr 1
  funext α
  congr 1
  funext β
  have h := congrArg (fun d => d.bind fun ct =>
      (PMF.uniformOfFintype C).bind fun c =>
        (protocol1Simulate gpk ι ct c).bind fun Rs =>
          PMF.pure (Protocol1Transcript.mk ct Rs.1 c Rs.2))
    (map_linEncrypt_uniform gpk α β)
  simpa only [PMF.bind_map, Function.comp_def] using h

/-- Fixed-group special soundness and opening consistency step for Protocol 1 (unregistered, after
[BonehBoyenShacham2004], Lemma 4.4, p. 6): for prime `q` and nonzero `u, v`, two accepting
conversations `(ct, R, c, s)` and `(ct, R, c', s')` with `c ≠ c'` extract an SDH pair `e.sk` and
`(e.α, e.β)` such that `ct` is a Linear encryption of `e.sk.A` and every valid manager key decrypts
`ct` to `e.sk.A`. -/
theorem protocol1Sigma_specialSoundness [Fact q.Prime] [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (hu : gpk.u ≠ 0) (hv : gpk.v ≠ 0) (ι : C ↪ ZMod q) :
    (protocol1Sigma gpk ι).SpecialSoundness
      (fun (e : ExtractedSDH G₁ q) ct =>
        IsSDHPair gpk e.sk ∧
          ct = linEncrypt gpk e.sk.A e.α e.β ∧
          ∀ gmsk : ManagerSecretKey q, ValidManagerKey gpk gmsk → linDecrypt gmsk ct = e.sk.A)
      (protocol1ExtractSDH gpk ι) := by
  intro ct R c s c' s' hc hacc hacc'
  have hpre := SigmaProtocol.linear_specialSoundness (sdhLinearMap gpk)
    (sdhTarget gpk) ι ct R c s c' s' hc hacc hacc'
  obtain ⟨hsdh, hct⟩ := isSDHPair_sdhKeyOfLinearPreimage gpk hu hv ct _ hpre
  refine ⟨hsdh, hct, fun gmsk hvalid => ?_⟩
  conv_lhs => rw [hct]
  exact linDecrypt_linEncrypt gpk gmsk hvalid _ _ _

end SigmaInst

/-! ### 4. Compact Group Signatures, Verification, Opening, and Correctness (§5, pp. 7–9) -/

/-- Compact BBS04 group signature `σ = (T₁, T₂, T₃, c, sα, sβ, sₓ, sδ₁, sδ₂)`
([BonehBoyenShacham2004], §5, p. 7): 3 elements of `G₁` and 6 elements of `ZMod q`. -/
@[ext] structure GroupSignature (G₁ : Type) (q : ℕ) where
  /-- Linear encryption `(T₁, T₂, T₃)` of the signer's certificate `A`. -/
  ct : LinearCiphertext G₁
  /-- Fiat–Shamir challenge `c ∈ ZMod q`. -/
  c : ZMod q
  /-- Five Schnorr responses `(sα, sβ, sₓ, sδ₁, sδ₂) : Fin 5 → ZMod q`. -/
  s : Fin 5 → ZMod q

/-- Re-derive the Protocol 1 commitment `(R̃₁, R̃₂, R̃₃, R̃₄, R̃₅)` from `(ct, c, s)` via
Equations (10) ([BonehBoyenShacham2004], §5 `Verify`, p. 7). -/
@[expose] def rederiveCommit (gpk : GroupPublicKey G₁ G₂ GT q)
    (ct : LinearCiphertext G₁) (c : ZMod q) (s : Fin 5 → ZMod q) : SDHCommit G₁ GT :=
  sdhLinearMap gpk ct s - c • sdhTarget gpk ct

/-- Re-deriving `R` from `(ct, c, s)` is equivalent to Protocol 1 acceptance of `(ct, R, c, s)`
with the identity challenge embedding. -/
theorem rederiveCommit_eq_iff [NeZero q] [DecidableEq G₁] [DecidableEq GT]
    (gpk : GroupPublicKey G₁ G₂ GT q) (ct : LinearCiphertext G₁) (R : SDHCommit G₁ GT)
    (c : ZMod q) (s : Fin 5 → ZMod q) :
    rederiveCommit gpk ct c s = R ↔
      (protocol1Sigma gpk (Function.Embedding.refl (ZMod q))).Accepts ct R c s := by
  rw [rederiveCommit, protocol1Sigma, SigmaProtocol.linear_accepts_iff,
    Function.Embedding.refl_apply, sub_eq_iff_eq_add]

section Scheme

variable {Msg : Type}

/-- BBS04 `Sign` with explicit randomness `(α, β, r)` and hash function `H`
([BonehBoyenShacham2004], §5 Eq. (9), p. 7). -/
@[expose] def signWithCoins (gpk : GroupPublicKey G₁ G₂ GT q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (sk : MemberSecretKey G₁ q) (m : Msg) (α β : ZMod q) (r : Fin 5 → ZMod q) :
    GroupSignature G₁ q :=
  let ct := linEncrypt gpk sk.A α β
  let R := sdhLinearMap gpk ct r
  let c := H m ct R
  ⟨ct, c, r + c • proverWitness sk α β⟩

/-- BBS04 `Verify` predicate `c = H(m, T₁, T₂, T₃, R̃₁, ..., R̃₅)`
([BonehBoyenShacham2004], §5 Eq. (11), p. 7). -/
@[expose] def verify (gpk : GroupPublicKey G₁ G₂ GT q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (m : Msg) (σ : GroupSignature G₁ q) : Prop :=
  σ.c = H m σ.ct (rederiveCommit gpk σ.ct σ.c σ.s)

/-- Decidable Boolean checker for `verify`. -/
@[expose] def verifyBool (gpk : GroupPublicKey G₁ G₂ GT q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (m : Msg) (σ : GroupSignature G₁ q) : Bool :=
  decide (σ.c = H m σ.ct (rederiveCommit gpk σ.ct σ.c σ.s))

/-- BBS04 `Open` recovering the signer's certificate `A ∈ G₁` after verifying `σ`
([BonehBoyenShacham2004], §5 `Open`, p. 8). -/
@[expose] def openSig (gpk : GroupPublicKey G₁ G₂ GT q) (gmsk : ManagerSecretKey q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (m : Msg) (σ : GroupSignature G₁ q) : Option G₁ :=
  if verifyBool gpk H m σ then some (linDecrypt gmsk σ.ct) else none

/-- BBS04 `Open` with directory lookup returning the member index `i : Fin n` matching the
recovered certificate `A` ([BonehBoyenShacham2004], §5 `Open`, p. 8). -/
@[expose] def openMemberIdx [DecidableEq G₁] {n : ℕ} (gpk : GroupPublicKey G₁ G₂ GT q)
    (gmsk : ManagerSecretKey q) (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (certs : Fin n → G₁) (m : Msg) (σ : GroupSignature G₁ q) : Option (Fin n) :=
  (openSig gpk gmsk H m σ).bind fun A =>
    (List.finRange n).find? fun i => decide (certs i = A)

/-- Fixed-group verification correctness (unregistered, after [BonehBoyenShacham2004], Theorem 5.1,
p. 9): every signature produced by `signWithCoins` from an SDH pair verifies. -/
theorem verify_signWithCoins (gpk : GroupPublicKey G₁ G₂ GT q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (sk : MemberSecretKey G₁ q) (hsdh : IsSDHPair gpk sk)
    (m : Msg) (α β : ZMod q) (r : Fin 5 → ZMod q) :
    verify gpk H m (signWithCoins gpk H sk m α β r) := by
  simp only [verify, signWithCoins, rederiveCommit, map_add, map_smul,
    sdhLinearMap_proverWitness gpk sk hsdh α β, add_sub_cancel_right]

/-- Fixed-group opening certificate correctness (unregistered, after [BonehBoyenShacham2004],
Theorem 5.1, p. 9): opening any honest signature under a valid manager key recovers `some sk.A`. -/
theorem openSig_signWithCoins (gpk : GroupPublicKey G₁ G₂ GT q) (gmsk : ManagerSecretKey q)
    (hvalid : ValidManagerKey gpk gmsk)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (sk : MemberSecretKey G₁ q) (hsdh : IsSDHPair gpk sk)
    (m : Msg) (α β : ZMod q) (r : Fin 5 → ZMod q) :
    openSig gpk gmsk H m (signWithCoins gpk H sk m α β r) = some sk.A := by
  have hver := verify_signWithCoins gpk H sk hsdh m α β r
  rw [verify] at hver
  rw [openSig, verifyBool, decide_eq_true hver, ite_eq_left rfl]
  exact congrArg some (linDecrypt_linEncrypt gpk gmsk hvalid sk.A α β)

/-- Fixed-group index-opening correctness for `keyGenVal` (unregistered, after
[BonehBoyenShacham2004], Theorem 5.1, p. 9): for prime `q`, nonzero `g₁, ξ₁, ξ₂`, pairwise distinct
member exponents `xs`, and `γ + xs i ≠ 0`, opening a signature created by member `i` recovers
`some i`. -/
theorem openMemberIdx_signWithCoins [Fact q.Prime] [DecidableEq G₁] {n : ℕ}
    (g₁ : G₁) (g₂ : G₂) (pair : G₁ →ₗ[ZMod q] G₂ →ₗ[ZMod q] GT)
    (hg₁ : g₁ ≠ 0) (h : G₁) (gmsk : ManagerSecretKey q)
    (hξ₁ : gmsk.ξ₁ ≠ 0) (hξ₂ : gmsk.ξ₂ ≠ 0)
    (γ : ZMod q) (xs : Fin n → ZMod q) (hinj : Function.Injective xs)
    (i : Fin n) (hγxi : γ + xs i ≠ 0)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (m : Msg) (α β : ZMod q) (r : Fin 5 → ZMod q) :
    let kb := keyGenVal g₁ g₂ pair h gmsk γ xs
    openMemberIdx kb.gpk kb.gmsk H (fun j => (kb.gsk j).A) m
      (signWithCoins kb.gpk H (kb.gsk i) m α β r) = some i := by
  intro kb
  have hvalid := validManagerKey_mkGroupPublicKey g₁ g₂ pair h gmsk γ hξ₁ hξ₂
  have hsdh := isSDHPair_mkMemberKey kb.gpk γ (xs i) rfl hγxi
  have hopen := openSig_signWithCoins kb.gpk kb.gmsk hvalid H (kb.gsk i) hsdh m α β r
  simp only [openMemberIdx, hopen, Option.bind_some]
  rw [List.find?_eq_some_iff_getElem]
  refine ⟨by simp, i.val, by simp, ?_, ?_⟩
  · simp [List.getElem_finRange]
  · intro k hk
    simp only [List.getElem_finRange, Bool.not_eq_true', decide_eq_false_iff_not]
    intro hA
    have hx := injective_memberKey_A g₁ γ hg₁ hA
    have hidx := hinj hx
    exact absurd (congrArg Fin.val hidx) (Nat.ne_of_lt hk)

/-- Uniform honest signing distribution over `(α, β, r) : ZMod q × ZMod q × (Fin 5 → ZMod q)`. -/
@[expose] noncomputable def signDist [NeZero q] (gpk : GroupPublicKey G₁ G₂ GT q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (sk : MemberSecretKey G₁ q) (m : Msg) : PMF (GroupSignature G₁ q) :=
  (PMF.uniformOfFintype (ZMod q × ZMod q × (Fin 5 → ZMod q))).map
    fun ⟨α, β, r⟩ => signWithCoins gpk H sk m α β r

/-- Every signature in the support of `signDist` satisfies `verify`. -/
theorem verify_of_mem_support_signDist [NeZero q] (gpk : GroupPublicKey G₁ G₂ GT q)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (sk : MemberSecretKey G₁ q) (hsdh : IsSDHPair gpk sk) (m : Msg)
    {σ : GroupSignature G₁ q} (hσ : σ ∈ (signDist gpk H sk m).support) :
    verify gpk H m σ := by
  supp_cases hσ [signDist] with ⟨⟨α, β, r⟩, rfl⟩
  exact verify_signWithCoins gpk H sk hsdh m α β r

/-- Every signature in the support of `signDist` opens to `some sk.A` under a valid manager key. -/
theorem openSig_of_mem_support_signDist [NeZero q] (gpk : GroupPublicKey G₁ G₂ GT q)
    (gmsk : ManagerSecretKey q) (hvalid : ValidManagerKey gpk gmsk)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q)
    (sk : MemberSecretKey G₁ q) (hsdh : IsSDHPair gpk sk) (m : Msg)
    {σ : GroupSignature G₁ q} (hσ : σ ∈ (signDist gpk H sk m).support) :
    openSig gpk gmsk H m σ = some sk.A := by
  supp_cases hσ [signDist] with ⟨⟨α, β, r⟩, rfl⟩
  exact openSig_signWithCoins gpk gmsk hvalid H sk hsdh m α β r

/-- Fixed-group rewinding opening soundness step (unregistered, after [BonehBoyenShacham2004],
Lemma 4.4 & §5.1, pp. 6–12): given a valid signature `σ` and a rewound transcript `σ'` sharing the
same ciphertext `ct` and re-derived commitment `R` with distinct challenges `σ.c ≠ σ'.c`,
extracting via `protocol1ExtractSDH` yields a valid SDH pair `e.sk` whose certificate `e.sk.A`
equals the manager's opening `openSig` of `σ`, requiring only `ValidManagerKey gpk gmsk` (no
separate `u ≠ 0` or `v ≠ 0` hypothesis). -/
theorem openSig_eq_extracted_of_fork [Fact q.Prime] (gpk : GroupPublicKey G₁ G₂ GT q)
    (gmsk : ManagerSecretKey q) (hvalid : ValidManagerKey gpk gmsk)
    (H : Msg → LinearCiphertext G₁ → SDHCommit G₁ GT → ZMod q) (m : Msg)
    (σ σ' : GroupSignature G₁ q) (hct : σ'.ct = σ.ct)
    (hR : rederiveCommit gpk σ'.ct σ'.c σ'.s = rederiveCommit gpk σ.ct σ.c σ.s)
    (hc : σ.c ≠ σ'.c) (hver : verify gpk H m σ) :
    let e := protocol1ExtractSDH gpk (Function.Embedding.refl (ZMod q))
      σ.ct (rederiveCommit gpk σ.ct σ.c σ.s) σ.c σ.s σ'.c σ'.s
    IsSDHPair gpk e.sk ∧ openSig gpk gmsk H m σ = some e.sk.A := by
  have hdiff : sdhLinearMap gpk σ.ct (σ.s - σ'.s) = (σ.c - σ'.c) • sdhTarget gpk σ.ct := by
    rw [hct, rederiveCommit, rederiveCommit] at hR
    rw [map_sub, sub_smul]
    exact sub_eq_sub_iff_sub_eq_sub.mp hR.symm
  have hpre : sdhLinearMap gpk σ.ct
      (SigmaProtocol.linearExtract (Function.Embedding.refl (ZMod q)) σ.ct
        (rederiveCommit gpk σ.ct σ.c σ.s) σ.c σ.s σ'.c σ'.s) = sdhTarget gpk σ.ct := by
    simp only [SigmaProtocol.linearExtract, Function.Embedding.refl_apply, map_smul, hdiff,
      ← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hc), one_smul]
  obtain ⟨hsdh, hlin⟩ := isSDHPair_sdhKeyOfLinearPreimage_of_ann gpk
    (fun _ ha => by rw [← hvalid.1, smul_comm, ha, smul_zero])
    (fun _ hb => by rw [← hvalid.2, smul_comm, hb, smul_zero])
    σ.ct _ hpre
  rw [verify] at hver
  refine ⟨hsdh, ?_⟩
  rw [openSig, verifyBool, decide_eq_true hver, ite_eq_left rfl]
  exact congrArg some (by
    conv_lhs => rw [hlin]
    exact linDecrypt_linEncrypt gpk gmsk hvalid _ _ _)

end Scheme

/-! ### 5. Member Revocation Key Update (§6, p. 13) -/

/-- Updated group public key `(ψ(A₁*), A₁*, h, u, v, g₂ - x₁ • A₁*)` after revoking `(A₁*, x₁)`
([BonehBoyenShacham2004], §6, p. 13). -/
@[expose] def revokeGroupPublicKey (gpk : GroupPublicKey G₁ G₂ GT q) (ψ : G₂ →ₗ[ZMod q] G₁)
    (A₁Star : G₂) (x₁ : ZMod q) : GroupPublicKey G₁ G₂ GT q where
  g₁ := ψ A₁Star
  g₂ := A₁Star
  h := gpk.h
  u := gpk.u
  v := gpk.v
  w := gpk.g₂ - x₁ • A₁Star
  pair := gpk.pair

/-- Unrevoked member key update `Â = (x - x₁)⁻¹ • (ψ(A₁*) - A)` for `x ≠ x₁`
([BonehBoyenShacham2004], §6, p. 13). -/
@[expose] def revokeMemberKey (ψ : G₂ →ₗ[ZMod q] G₁) (A₁Star : G₂) (x₁ : ZMod q)
    (sk : MemberSecretKey G₁ q) : MemberSecretKey G₁ q where
  A := (sk.x - x₁)⁻¹ • (ψ A₁Star - sk.A)
  x := sk.x

/-- Revocation correctness ([BonehBoyenShacham2004], §6, p. 13): given a revoked token
`(A₁*, x₁)` satisfying `(γ + x₁) • A₁* = g₂` (under homomorphism `ψ : G₂ →ₗ G₁` with
`ψ g₂ = g₁`), the updated issuer key satisfies `ŵ = γ • ĝ₂` and every unrevoked member
`(A, x)` with `(γ + x) • A = g₁` and `x ≠ x₁` satisfies both the updated scaling equation
`(γ + x) • Â = ĝ₁` (allowing sequential revocations to chain directly) and `IsSDHPair` for the
new public key. -/
theorem revoke_isSDHPair [Fact q.Prime] (gpk : GroupPublicKey G₁ G₂ GT q)
    (ψ : G₂ →ₗ[ZMod q] G₁) (hψ : ψ gpk.g₂ = gpk.g₁)
    (γ x₁ : ZMod q) (A₁Star : G₂) (hrev : (γ + x₁) • A₁Star = gpk.g₂)
    (sk : MemberSecretKey G₁ q) (hmem : (γ + sk.x) • sk.A = gpk.g₁) (hne : sk.x ≠ x₁) :
    let gpk' := revokeGroupPublicKey gpk ψ A₁Star x₁
    gpk'.w = γ • gpk'.g₂ ∧
      (γ + sk.x) • (revokeMemberKey ψ A₁Star x₁ sk).A = gpk'.g₁ ∧
      IsSDHPair gpk' (revokeMemberKey ψ A₁Star x₁ sk) := by
  have hw : gpk.g₂ - x₁ • A₁Star = γ • A₁Star := by
    rw [← hrev]
    module
  have hψA : (γ + x₁) • ψ A₁Star = gpk.g₁ := by
    rw [← map_smul, hrev, hψ]
  have hscale : (γ + sk.x) • (revokeMemberKey ψ A₁Star x₁ sk).A = ψ A₁Star := by
    change (γ + sk.x) • ((sk.x - x₁)⁻¹ • (ψ A₁Star - sk.A)) = ψ A₁Star
    have hsplit : (γ + sk.x) • (ψ A₁Star - sk.A) = (sk.x - x₁) • ψ A₁Star := by
      have hdecomp : (γ + sk.x) • ψ A₁Star = (γ + x₁) • ψ A₁Star + (sk.x - x₁) • ψ A₁Star := by
        module
      rw [smul_sub, hdecomp, hψA, hmem]
      module
    rw [smul_comm, hsplit, ← mul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
  refine ⟨hw, hscale, ?_⟩
  dsimp only [IsSDHPair, revokeGroupPublicKey]
  rw [hw, ← add_smul, map_smul, ← LinearMap.smul_apply, ← map_smul]
  exact congrArg (fun a => gpk.pair a A₁Star) hscale

end Algebra

/-! ### 6. Concrete Non-Vacuous End-to-End Witness (`q = 7`) -/

private example :
    let pair7 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 := LinearMap.mul (ZMod 7) (ZMod 7)
    let gmsk : ManagerSecretKey 7 := ⟨2, 5⟩
    let xs : Fin 2 → ZMod 7 := ![1, 2]
    let kb := keyGenVal (1 : ZMod 7) (1 : ZMod 7) pair7 3 gmsk 4 xs
    let H : ℕ → LinearCiphertext (ZMod 7) → SDHCommit (ZMod 7) (ZMod 7) → ZMod 7 :=
      fun m ct R => (m : ZMod 7) + ct.T₁ + ct.T₂ + ct.T₃ + R.1 0 + R.2
    let r : Fin 5 → ZMod 7 := ![1, 3, 2, 4, 5]
    let σ₀ := signWithCoins kb.gpk H (kb.gsk 0) 42 2 3 r
    let σ₁ := signWithCoins kb.gpk H (kb.gsk 1) 42 5 1 r
    let s1 : Fin 5 → ZMod 7 := r + (1 : ZMod 7) • proverWitness (kb.gsk 0) 2 3
    let s2 : Fin 5 → ZMod 7 := r + (2 : ZMod 7) • proverWitness (kb.gsk 0) 2 3
    let e := protocol1ExtractSDH kb.gpk (Function.Embedding.refl (ZMod 7))
      σ₀.ct (sdhLinearMap kb.gpk σ₀.ct r) 1 s1 2 s2
    let A₁Star : ZMod 7 := (4 + 2 : ZMod 7)⁻¹
    ValidManagerKey kb.gpk kb.gmsk ∧
      IsSDHPair kb.gpk (kb.gsk 0) ∧
      IsSDHPair kb.gpk (kb.gsk 1) ∧
      (kb.gsk 0).A ≠ (kb.gsk 1).A ∧
      verifyBool kb.gpk H 42 σ₀ = true ∧
      verifyBool kb.gpk H 42 σ₁ = true ∧
      verifyBool kb.gpk H 43 σ₀ = false ∧
      openMemberIdx kb.gpk kb.gmsk H (fun j => (kb.gsk j).A) 42 σ₀ = some 0 ∧
      openMemberIdx kb.gpk kb.gmsk H (fun j => (kb.gsk j).A) 42 σ₁ = some 1 ∧
      openSig kb.gpk kb.gmsk H 43 σ₀ = none ∧
      e.sk = kb.gsk 0 ∧
      IsSDHPair (revokeGroupPublicKey kb.gpk LinearMap.id A₁Star 2)
        (revokeMemberKey LinearMap.id A₁Star 2 (kb.gsk 0)) := by
  intro pair7 gmsk xs kb H r σ₀ σ₁ s1 s2 e A₁Star
  have hinv : ∀ a b : ZMod 7, a * b = 1 → a⁻¹ = b := by
    have : Fact (Nat.Prime 7) := ⟨by decide⟩
    exact fun _ _ h => inv_eq_of_mul_eq_one_right h
  have h2 : (2 : ZMod 7)⁻¹ = 4 := hinv 2 4 (by decide)
  have h5 : (5 : ZMod 7)⁻¹ = 3 := hinv 5 3 (by decide)
  have h6 : (6 : ZMod 7)⁻¹ = 6 := hinv 6 6 (by decide)
  have hgpk : kb.gpk = ⟨1, 1, 3, 5, 2, 4, pair7⟩ := by
    simp only [kb, keyGenVal, mkGroupPublicKey, gmsk, smul_eq_mul, h2, h5]
    rfl
  have hgsk0 : kb.gsk 0 = ⟨3, 1⟩ := by
    simp only [kb, keyGenVal, mkMemberKey, xs, Matrix.cons_val_zero, smul_eq_mul]
    rw [show (4 + 1 : ZMod 7)⁻¹ = 3 from h5]
    decide
  have hgsk1 : kb.gsk 1 = ⟨6, 2⟩ := by
    simp only [kb, keyGenVal, mkMemberKey, xs, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    rw [show (4 + 2 : ZMod 7)⁻¹ = 6 from h6]
    decide
  have hA1 : A₁Star = 6 := h6
  have hcerts : (fun j => (kb.gsk j).A) = ![3, 6] := by
    funext j
    fin_cases j
    · simp [hgsk0]
    · simp [hgsk1]
  have hσ₀ : σ₀ = signWithCoins ⟨1, 1, 3, 5, 2, 4, pair7⟩ H ⟨3, 1⟩ 42 2 3 r := by
    simp only [σ₀, hgpk, hgsk0]
  have hσ₁ : σ₁ = signWithCoins ⟨1, 1, 3, 5, 2, 4, pair7⟩ H ⟨6, 2⟩ 42 5 1 r := by
    simp only [σ₁, hgpk, hgsk1]
  have hext : e.sk = ⟨3, 1⟩ := by
    dsimp only [e, protocol1ExtractSDH, sdhKeyOfLinearPreimage, SigmaProtocol.linearExtract,
      s1, s2]
    rw [hσ₀, hgpk, hgsk0]
    simp only [Function.Embedding.refl_apply]
    dsimp only [pair7, H, r]
    rw [show (1 - 2 : ZMod 7)⁻¹ = 6 from h6]
    decide
  have hrev : revokeMemberKey LinearMap.id A₁Star 2 (kb.gsk 0) = ⟨4, 1⟩ := by
    dsimp only [revokeMemberKey, LinearMap.id_apply]
    rw [hA1, hgsk0, show (1 - 2 : ZMod 7)⁻¹ = 6 from h6]
    decide
  have hgmsk : kb.gmsk = ⟨2, 5⟩ := rfl
  rw [hcerts, hσ₀, hσ₁, hext, hrev, hA1, hgpk, hgsk0, hgsk1, hgmsk]
  dsimp only [ValidManagerKey, IsSDHPair, revokeGroupPublicKey, pair7, H, r]
  decide

/-- Negative statistical witness (`q = 7`): every real Protocol 1 ciphertext for member `0` decrypts
to `(kb.gsk 0).A` under `gmsk`, whereas `protocol1FullSimDist` supports transcripts whose
ciphertext decrypts away from `(kb.gsk 0).A`, illustrating that Lemma 4.3 requires the unproved
computational DLIN hop rather than statistical equivalence. -/
private example :
    let pair7 : ZMod 7 →ₗ[ZMod 7] ZMod 7 →ₗ[ZMod 7] ZMod 7 := LinearMap.mul (ZMod 7) (ZMod 7)
    let gmsk : ManagerSecretKey 7 := ⟨2, 5⟩
    let xs : Fin 2 → ZMod 7 := ![1, 2]
    let kb := keyGenVal (1 : ZMod 7) (1 : ZMod 7) pair7 3 gmsk 4 xs
    (∀ α β : ZMod 7, linDecrypt gmsk (linEncrypt kb.gpk (kb.gsk 0).A α β) = (kb.gsk 0).A) ∧
      ∃ tr ∈ (protocol1FullSimDist kb.gpk (.refl (ZMod 7))).support,
        linDecrypt gmsk tr.ct ≠ (kb.gsk 0).A := by
  have h2ne : (2 : ZMod 7) ≠ 0 := by decide
  have h5ne : (5 : ZMod 7) ≠ 0 := by decide
  have h53 : (4 + 1 : ZMod 7) * 3 = 1 := by decide
  have h03 : (0 : ZMod 7) ≠ 3 := by decide
  intro pair7 gmsk xs kb
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hvalid : ValidManagerKey kb.gpk gmsk :=
    validManagerKey_mkGroupPublicKey (1 : ZMod 7) (1 : ZMod 7) pair7 3 gmsk 4 h2ne h5ne
  refine ⟨fun α β => linDecrypt_linEncrypt kb.gpk gmsk hvalid _ α β, ?_⟩
  obtain ⟨Rs, hRs⟩ :=
    (protocol1Simulate kb.gpk (.refl (ZMod 7)) (linEncrypt kb.gpk 0 0 0) 0).support_nonempty
  refine ⟨⟨linEncrypt kb.gpk 0 0 0, Rs.1, 0, Rs.2⟩, ?_, ?_⟩
  · simp only [protocol1FullSimDist, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_uniformOfFintype, PMF.mem_support_pure_iff,
      true_and]
    exact ⟨0, 0, 0, 0, Rs, hRs, rfl⟩
  · rw [linDecrypt_linEncrypt kb.gpk gmsk hvalid 0 0 0]
    have hA : (kb.gsk 0).A = (3 : ZMod 7) := by
      simp only [kb, keyGenVal, mkMemberKey, xs, Matrix.cons_val_zero, smul_eq_mul, mul_one]
      exact inv_eq_of_mul_eq_one_right h53
    rw [hA]
    exact h03

end Cslib.Crypto.Protocols.BBS04GroupSig
