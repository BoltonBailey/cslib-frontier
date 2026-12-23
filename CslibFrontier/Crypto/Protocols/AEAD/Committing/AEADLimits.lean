/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Computational.Encryption.NonceBased.IntCtxt
public import CslibFrontier.Crypto.Game.MultiUser.Forgery
public import CslibFrontier.Crypto.Primitives.PRF.MultiKey
public import CslibFrontier.Crypto.Primitives.PRP.Finite
public import CslibFrontier.Crypto.Protocols.AEAD.Committing.AESGCMSIV
public import CslibFrontier.Crypto.Protocols.AEAD.Committing.Polyval
public import CslibFrontier.Crypto.Protocols.MAC.GHASH
public import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Terminal
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Probability.PMF.UniformPoint
import CslibFrontier.Probability.PMF.Union
import CslibFrontier.Tactic.ENNRealToReal
import CslibFrontier.Tactic.LinarithCast
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.RealizePPT
import CslibFrontier.Tactic.SuppCases
import CslibFrontier.Tactic.UniformRelabel

/-!
# Multi-User AEAD Usage Limits (`draft-irtf-cfrg-aead-limits`)

This module formalizes concrete multi-user `(u, q, ℓ, v)` usage-limit bounds for AEAD schemes
following the IRTF CFRG AEAD usage-limits analysis (`draft-irtf-cfrg-aead-limits`; exact draft
section and page locators are not verified against a local PDF).

## Scope and exact models

1. **Usage profiles and isolated algebraic bound terms (`AEADUsageProfile`):**
   - `ctrBirthdayTerm q ℓ n := ((q * ℓ).choose 2) / 2^n` (per-user block-cipher PRP/PRF birthday
     term for `q * ℓ` block queries; note this omits GCM's per-message `J_0` mask and per-user
     `H = E_K(0^128)` block-cipher calls, which total `q * (ℓ + 1) + 1`),
   - `multiUserBirthdayTerm u q ℓ n := u * ctrBirthdayTerm q ℓ n` (`u`-user hybrid birthday sum),
   - `multiUserKeyCollisionTerm u k := u.choose 2 / 2^k` (probability that two of `u` independent
     uniform `k`-bit keys collide),
   - `ghashForgeryTerm v ℓ t := v * (ℓ + 1) / 2^t` and
     `polyvalSivForgeryTerm v ℓ t := v * (2 * (ℓ + 1)) / 2^t` (`v`-attempt polynomial-MAC and
     RFC 8452 `POLYVAL`-SIV forgery terms, **independent of the user count `u`**),
   - `profileBirthdayKeyCollisionTerm` and `profileIdealGhashForgeryTerm`: standalone profile
     wrappers combining the isolated terms above (unbridged to any full AEAD/GCM game; they omit
     single-key PRP/offline-query advantages, GCM `J_0`/`H` calls, and, for the GHASH term, key
     collisions and PRP-to-PRF switching).
2. **Multi-user key-collision probability (`prob_keys_not_injective_le`):**
   - Exact birthday upper bound `≤ u.choose 2 / |K|` for `u` independent uniform keys (via
     `Cslib.Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_le`), specialized to
     128-bit (`FixedBytes 16`) and 256-bit (`FixedBytes 32`) keys, together with defensive lower
     bounds (`prob_keys_not_injective_eq_one_of_gt` when `u > |K|` and
     `prob_keys_not_injective_ge_of_two_le` when `2 ≤ u`).
3. **Multi-user per-user-budgeted block-cipher confidentiality
   (`multiKeyBlockCipher_advantage_le`):**
   - Combines `PRF.multiKeyAdvantage_le_sum`, the per-channel query bound
     `PRF.isQueryBounded_multiKeyReduction_of_channel`, and `PRP.prfAdvantage_le_advantage_add` to
     bound `u`-user multi-key block-cipher PRF advantage for any adversary making at most `Q` block
     queries **per user** (up to `u * Q` total queries across all `u` users) by the sum of `u`
     single-key PRP advantages plus `u * Q.choose 2 / |D|`, specialized to 128-bit block ciphers at
     `Q = q * ℓ` per user (`multiKeyBlockCipher128_advantage_le_blocks`).
4. **Persistent-key multi-user `v`-verification-query integrity
   (`succProbability_muPersistentVerify_le_mul_v`):**
   - Samples a persistent `u`-tuple of independent uniform user keys `keys : Fin u → Key` **once**
     at game start. An adaptive adversary interacts with all `u` users through an encryption
     channel `encStep` (cost `0`, updating the shared per-user encryption log `aux : σ`
     independently of `keys`) and a verification channel (cost `1`, total budget `v`) that checks
     `check (keys i) (i, dq) aux` under user `i`'s persistent key `keys i` and returns the true
     acceptance bit to the adversary while latching `forged`.
   - Proves via reject-all shadow coupling (`eval_muPersistentVerify_fixedKeys`) that whenever every
     single verification check passes with probability at most `ε` over a uniform user key, any
     adaptive adversary making at most `v` verification queries across all `u` users forges with
     probability at most `v * ε` — **independent of `u` and `q`**.
   - Instantiates this directly with coupled nonce-respecting per-user encryption logs for:
     - Same-nonce-only, standalone query-only ideal-PRF-masked persistent `u`-user `ghash128`
       verification at fixed 128-bit tags (`ghashMultiUserEncStep`,
       `ghashMultiUserSameNonceCheck`, `uniform_ghash_add_mask`,
       `succProbability_muGhashSameNonceVerify_le`: `≤ ghashForgeryTerm v ℓ 128`; unlogged/fresh
       nonces are unconditionally rejected and bridging to a full GCM `NonceCipher` is tracked
       under `#18414`), and
     - Same-nonce-only, standalone query-only persistent `u`-user `POLYVAL`-SIV tag-input
       collision verification (`polyvalSivMultiUserEncStep`, `polyvalSivMultiUserSameNonceCheck`,
       `succProbability_muPolyvalSivSameNonceVerify_le`: `≤ polyvalSivForgeryTerm v ℓ 128`;
       unlogged/fresh nonces are unconditionally rejected, encryption logs are nonce-respecting,
       each user holds a single persistent `POLYVAL` key rather than RFC 8452 Section 4's
       per-nonce derived key, and bridging to a full AES-GCM-SIV `NonceCipher` is tracked under
       `#18414`).
   - Also lifts computational single-user nonce-based ciphertext integrity to `u` users via the
     generic certified guessing reduction `MUForgeSpec.muForgeToSingle` (`nonceIntCtxtForgeSpec`,
     `succProbability_muNonceForge_le_mul_unif`, `isOraclePPT_muNonceForgeToSingle`).
5. **Pure numerical inequalities on isolated bound terms and defensive saturation checks:**
   - Evaluates concrete `< 2^{-32}` / `< 2^{-43}` / `< 2^{-79}` arithmetic inequalities on the
     isolated `ctrBirthdayTerm`, `profileBirthdayKeyCollisionTerm`, and
     `profileIdealGhashForgeryTerm` formulas (these are pure numerical checks, not end-to-end
     AES-GCM security theorems; they omit PRP/offline-query advantages, GCM `J_0`/`H` blocks, and,
     for `ghashForgeryTerm`, key collisions and PRP-to-PRF switching).
   - Proves defensive limit-violation arithmetic bounds showing that exceeding the birthday or
     tag-forgery thresholds saturates `ctrBirthdayTerm ≥ 1/2`,
     `multiUserKeyCollisionTerm ≥ 1/2`, and `ghashForgeryTerm ≥ 1` (including the pure arithmetic
     check `shortTag32_forgery_saturation` at `t = 32`, `v = 2^24`, `ℓ = 2^8`, whereas
     `succProbability_muGhashSameNonceVerify_le` is proved at `t = 128` only).

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.Committing.AEADUsageProfile`
* `Cslib.Crypto.Protocols.AEAD.Committing.ctrBirthdayTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.multiUserBirthdayTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.multiUserKeyCollisionTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.ghashForgeryTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.polyvalSivForgeryTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.profileBirthdayKeyCollisionTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.profileIdealGhashForgeryTerm`
* `Cslib.Crypto.Protocols.AEAD.Committing.IsPerUserQueryBounded`
* `Cslib.Crypto.Protocols.AEAD.Committing.MUVerifyState`,
  `Cslib.Crypto.Protocols.AEAD.Committing.muPersistentVerifyOracle`,
  `Cslib.Crypto.Protocols.AEAD.Committing.muPersistentVerifyExperiment`,
  `Cslib.Crypto.Protocols.AEAD.Committing.muShadowVerifyOracle`,
  `Cslib.Crypto.Protocols.AEAD.Committing.IsVerifyQueryBounded`,
  `Cslib.Crypto.Protocols.AEAD.Committing.ghashMultiUserEncStep`,
  `Cslib.Crypto.Protocols.AEAD.Committing.ghashMultiUserSameNonceCheck`,
  `Cslib.Crypto.Protocols.AEAD.Committing.polyvalSivMultiUserEncStep`,
  `Cslib.Crypto.Protocols.AEAD.Committing.polyvalSivMultiUserSameNonceCheck`
* `Cslib.Crypto.Protocols.AEAD.Committing.nonceIntCtxtForgeSpec`

## Main results

* `Cslib.Crypto.Protocols.AEAD.Committing.prob_keys_not_injective_le`,
  `Cslib.Crypto.Protocols.AEAD.Committing.prob_keys_not_injective_fixedBytes_le`,
  `Cslib.Crypto.Protocols.AEAD.Committing.prob_keys_not_injective_eq_one_of_gt`,
  `Cslib.Crypto.Protocols.AEAD.Committing.prob_keys_not_injective_ge_of_two_le`
* `Cslib.Crypto.Protocols.AEAD.Committing.multiKeyBlockCipher_advantage_le`,
  `Cslib.Crypto.Protocols.AEAD.Committing.multiKeyBlockCipher128_advantage_le_blocks`
* `Cslib.Crypto.Protocols.AEAD.Committing.eval_muPersistentVerify_fixedKeys`,
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_muPersistentVerify_le_mul_v`,
  `Cslib.Crypto.Protocols.AEAD.Committing.uniform_ghash_add_mask`,
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_muGhashSameNonceVerify_le`,
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_muPolyvalSivSameNonceVerify_le`
* `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_muNonceForge_le_mul_unif`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPT_muNonceForgeToSingle`
* `Cslib.Crypto.Protocols.AEAD.Committing.ctrBirthdayTerm_ge_half_of_limit_exceeded`,
  `Cslib.Crypto.Protocols.AEAD.Committing.multiUserKeyCollisionTerm_ge_half_of_limit_exceeded`,
  `Cslib.Crypto.Protocols.AEAD.Committing.ghashForgeryTerm_ge_one_of_limit_exceeded`

## References

* IRTF CFRG, *Usage Limits on AEAD Algorithms* (`draft-irtf-cfrg-aead-limits`; draft section and
  page locators not verified against a local PDF).
* [D. Boneh, V. Shoup, *A Graduate Course in Applied Cryptography*, Version 0.6][BonehShoup2023],
  Section 4.4.3 (PRP/PRF switching lemma, Theorem 4.4) and Section 9.5 (nonce-based AEAD).
-/

public section

namespace Cslib.Crypto.Protocols.AEAD.Committing

open Cslib.Crypto Cslib.Crypto.NonceCipher Probability Turing.MultiTapeTM
open scoped BigOperators NNReal ENNReal

/-! ### 1. Usage profiles and explicit CFRG `(u, q, ℓ, v)` bound terms -/

/-- Parameter profile for multi-user AEAD usage-limit bounds (`draft-irtf-cfrg-aead-limits`):
`users` (`u`), per-user encryption queries `encQueries` (`q`), maximum blocks per message/AD
`maxBlocks` (`ℓ`), total verification attempts `verifyQueries` (`v`), key length `keyBits` (`k`),
block size `blockBits` (`n`), and authentication tag size `tagBits` (`t`). -/
@[ext]
structure AEADUsageProfile where
  /-- Number of independent users / keys (`u`). -/
  users : ℕ
  /-- Encryption queries per user (`q`). -/
  encQueries : ℕ
  /-- Maximum number of `n`-bit blocks per encrypted or verified message/AD (`ℓ`). -/
  maxBlocks : ℕ
  /-- Total decryption / forgery verification attempts across all users (`v`). -/
  verifyQueries : ℕ
  /-- Symmetric key bit length (`k`, e.g., `128` or `256`). -/
  keyBits : ℕ
  /-- Block cipher block size in bits (`n`, e.g., `128`). -/
  blockBits : ℕ
  /-- Authentication tag bit length (`t`, e.g., `128`). -/
  tagBits : ℕ
  deriving DecidableEq, Repr

/-- Per-user CTR / PRP-to-PRF birthday term `((q * ℓ).choose 2) / 2^n` for `q` encryptions of
length at most `ℓ` `n`-bit blocks. -/
@[expose]
noncomputable def ctrBirthdayTerm (q ℓ n : ℕ) : ℝ :=
  (((q * ℓ).choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ n

/-- Multi-user CTR / PRP-to-PRF birthday term `u * ((q * ℓ).choose 2) / 2^n` across `u`
independent users. -/
@[expose]
noncomputable def multiUserBirthdayTerm (u q ℓ n : ℕ) : ℝ :=
  (u : ℝ) * ctrBirthdayTerm q ℓ n

/-- Multi-user key-collision birthday term `u.choose 2 / 2^k` for `u` independent uniform
`k`-bit keys. -/
@[expose]
noncomputable def multiUserKeyCollisionTerm (u k : ℕ) : ℝ :=
  ((u.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ k

/-- Multi-user `v`-attempt polynomial-MAC (`GHASH`-style) forgery term `v * (ℓ + 1) / 2^t`
(independent of the user count `u`). -/
@[expose]
noncomputable def ghashForgeryTerm (v ℓ t : ℕ) : ℝ :=
  (v : ℝ) * (((ℓ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ t)

/-- Multi-user `v`-attempt RFC 8452 `POLYVAL`-SIV forgery term `v * (2 * (ℓ + 1)) / 2^t`
accounting for the 1-bit MSB mask (independent of the user count `u`). -/
@[expose]
noncomputable def polyvalSivForgeryTerm (v ℓ t : ℕ) : ℝ :=
  (v : ℝ) * (((2 * (ℓ + 1) : ℕ) : ℝ) / (2 : ℝ) ^ t)

/-- Standalone sum of the multi-user key-collision birthday term and the `u`-user `q * ℓ`-block
CTR birthday term for profile `p`. This isolated algebraic expression is not bridged to an
AEAD/GCM game: it omits single-key PRP/offline-query advantages as well as GCM's per-message `J_0`
mask and per-user `H = E_K(0^128)` block-cipher calls (`q * (ℓ + 1) + 1` vs `q * ℓ`). -/
@[expose]
noncomputable def profileBirthdayKeyCollisionTerm (p : AEADUsageProfile) : ℝ :=
  multiUserKeyCollisionTerm p.users p.keyBits +
    multiUserBirthdayTerm p.users p.encQueries p.maxBlocks p.blockBits

/-- Standalone ideal-PRF polynomial-MAC (`GHASH`) forgery term `ghashForgeryTerm p.verifyQueries
p.maxBlocks p.tagBits` for profile `p`. This isolated algebraic expression ignores `p.users`,
`p.encQueries`, `p.keyBits`, and `p.blockBits`: it omits multi-user key collisions, PRP-to-PRF
switching, and PRP/offline-query advantages, and is not bridged to a full AEAD/GCM game. -/
@[expose]
noncomputable def profileIdealGhashForgeryTerm (p : AEADUsageProfile) : ℝ :=
  ghashForgeryTerm p.verifyQueries p.maxBlocks p.tagBits

/-- `ctrBirthdayTerm` is nonnegative. -/
theorem ctrBirthdayTerm_nonneg (q ℓ n : ℕ) : 0 ≤ ctrBirthdayTerm q ℓ n :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- `multiUserBirthdayTerm` is nonnegative. -/
theorem multiUserBirthdayTerm_nonneg (u q ℓ n : ℕ) : 0 ≤ multiUserBirthdayTerm u q ℓ n :=
  mul_nonneg (Nat.cast_nonneg _) (ctrBirthdayTerm_nonneg q ℓ n)

/-- `multiUserKeyCollisionTerm` is nonnegative. -/
theorem multiUserKeyCollisionTerm_nonneg (u k : ℕ) : 0 ≤ multiUserKeyCollisionTerm u k :=
  div_nonneg (Nat.cast_nonneg _) (by positivity)

/-- `ghashForgeryTerm` is nonnegative. -/
theorem ghashForgeryTerm_nonneg (v ℓ t : ℕ) : 0 ≤ ghashForgeryTerm v ℓ t :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by positivity))

/-- `polyvalSivForgeryTerm` is nonnegative. -/
theorem polyvalSivForgeryTerm_nonneg (v ℓ t : ℕ) : 0 ≤ polyvalSivForgeryTerm v ℓ t :=
  mul_nonneg (Nat.cast_nonneg _) (div_nonneg (Nat.cast_nonneg _) (by positivity))

/-- `ctrBirthdayTerm` vanishes when `q = 0`. -/
@[simp, scoped grind =]
theorem ctrBirthdayTerm_zero_left (ℓ n : ℕ) : ctrBirthdayTerm 0 ℓ n = 0 := by
  simp [ctrBirthdayTerm]

/-- `multiUserBirthdayTerm` vanishes when `u = 0`. -/
@[simp, scoped grind =]
theorem multiUserBirthdayTerm_zero_users (q ℓ n : ℕ) : multiUserBirthdayTerm 0 q ℓ n = 0 := by
  simp [multiUserBirthdayTerm]

/-- `multiUserKeyCollisionTerm` vanishes for at most one user (`u = 0` or `u = 1`). -/
@[simp, scoped grind =]
theorem multiUserKeyCollisionTerm_one (k : ℕ) : multiUserKeyCollisionTerm 1 k = 0 := by
  simp [multiUserKeyCollisionTerm]

/-- `ghashForgeryTerm` vanishes when `v = 0`. -/
@[simp, scoped grind =]
theorem ghashForgeryTerm_zero (ℓ t : ℕ) : ghashForgeryTerm 0 ℓ t = 0 := by
  simp [ghashForgeryTerm]

/-- `polyvalSivForgeryTerm` equals twice `ghashForgeryTerm`. -/
theorem polyvalSivForgeryTerm_eq_two_mul_ghashForgeryTerm (v ℓ t : ℕ) :
    polyvalSivForgeryTerm v ℓ t = 2 * ghashForgeryTerm v ℓ t := by
  unfold polyvalSivForgeryTerm ghashForgeryTerm
  push_cast
  ring

scoped grind_pattern ctrBirthdayTerm_nonneg => ctrBirthdayTerm q ℓ n
scoped grind_pattern multiUserBirthdayTerm_nonneg => multiUserBirthdayTerm u q ℓ n
scoped grind_pattern multiUserKeyCollisionTerm_nonneg => multiUserKeyCollisionTerm u k
scoped grind_pattern ghashForgeryTerm_nonneg => ghashForgeryTerm v ℓ t
scoped grind_pattern polyvalSivForgeryTerm_nonneg => polyvalSivForgeryTerm v ℓ t

/-! ### 2. Multi-user key-collision birthday bound -/

section KeyCollision

/-- **Multi-user key-collision birthday bound**: when `u` users independently draw uniform keys
from `K`, the probability that any two distinct users receive the same key is at most
`u.choose 2 / |K|`. -/
theorem prob_keys_not_injective_le {u : ℕ} {K : Type} [Fintype K] [Nonempty K] :
    ((PMF.uniformOfFintype (Fin u → K)).toOuterMeasure
        {keys : Fin u → K | ¬ Function.Injective keys}).toReal ≤
      ((u.choose 2 : ℕ) : ℝ) / (Fintype.card K : ℝ) := by
  have h := Probability.PMF.toOuterMeasure_not_injective_uniformOfFintype_le (Fin u) K
  rw [Fintype.card_fin] at h
  ennreal_to_real using h

/-- Multi-user key-collision birthday bound for `k`-byte keys (`FixedBytes k`, `8 * k` bits):
`≤ multiUserKeyCollisionTerm u (8 * k)`. -/
theorem prob_keys_not_injective_fixedBytes_le (u k : ℕ) :
    ((PMF.uniformOfFintype (Fin u → FixedBytes k)).toOuterMeasure
        {keys : Fin u → FixedBytes k | ¬ Function.Injective keys}).toReal ≤
      multiUserKeyCollisionTerm u (8 * k) := by
  have hcard : Fintype.card (FixedBytes k) = 2 ^ (8 * k) := by
    simp only [FixedBytes, Byte, Fintype.card_fun, Fintype.card_fin]
    rw [← Nat.pow_mul]
  simpa only [multiUserKeyCollisionTerm, hcard, Nat.cast_pow, Nat.cast_ofNat] using
    prob_keys_not_injective_le (u := u) (K := FixedBytes k)

/-- Multi-user key-collision bound for 128-bit keys (`FixedBytes 16`): `≤ u.choose 2 / 2^128`. -/
theorem prob_keys_not_injective_aes128_le (u : ℕ) :
    ((PMF.uniformOfFintype (Fin u → FixedBytes 16)).toOuterMeasure
        {keys : Fin u → FixedBytes 16 | ¬ Function.Injective keys}).toReal ≤
      multiUserKeyCollisionTerm u 128 :=
  prob_keys_not_injective_fixedBytes_le u 16

/-- Multi-user key-collision bound for 256-bit keys (`FixedBytes 32`): `≤ u.choose 2 / 2^256`. -/
theorem prob_keys_not_injective_aes256_le (u : ℕ) :
    ((PMF.uniformOfFintype (Fin u → FixedBytes 32)).toOuterMeasure
        {keys : Fin u → FixedBytes 32 | ¬ Function.Injective keys}).toReal ≤
      multiUserKeyCollisionTerm u 256 :=
  prob_keys_not_injective_fixedBytes_le u 32

/-- **Defensive pigeonhole witness**: whenever the user count exceeds the key space (`|K| < u`),
a multi-user key collision occurs with probability `1`. -/
theorem prob_keys_not_injective_eq_one_of_gt {u : ℕ} {K : Type} [Fintype K] [Nonempty K]
    (hgt : Fintype.card K < u) :
    ((PMF.uniformOfFintype (Fin u → K)).toOuterMeasure
        {keys : Fin u → K | ¬ Function.Injective keys}).toReal = 1 := by
  have huniv : {keys : Fin u → K | ¬ Function.Injective keys} = Set.univ :=
    Set.eq_univ_of_forall fun keys hinj =>
      hgt.not_ge (Fintype.card_fin u ▸ Fintype.card_le_of_injective keys hinj)
  rw [huniv, PMF.toOuterMeasure_apply, Set.indicator_univ,
    (PMF.uniformOfFintype (Fin u → K)).tsum_coe, ENNReal.toReal_one]

/-- **Defensive lower bound**: for `2 ≤ u` independent users, key collision occurs with
probability at least `1 / |K|`. -/
theorem prob_keys_not_injective_ge_of_two_le {u : ℕ} {K : Type} [Fintype K] [Nonempty K]
    (hu : 2 ≤ u) :
    ((Fintype.card K : ℝ))⁻¹ ≤
      ((PMF.uniformOfFintype (Fin u → K)).toOuterMeasure
          {keys : Fin u → K | ¬ Function.Injective keys}).toReal := by
  classical
  have hne : (⟨0, by omega⟩ : Fin u) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have henn : (Fintype.card K : ℝ≥0∞)⁻¹ ≤
      (PMF.uniformOfFintype (Fin u → K)).toOuterMeasure {keys | ¬ Function.Injective keys} := by
    rw [← Probability.PMF.eval_uniformOfFintype_pi_eq_pair hne,
      Probability.PMF.bind_pure_decide_apply_true]
    exact MeasureTheory.measure_mono fun _ heq hinj => hne (hinj heq)
  ennreal_to_real using henn

end KeyCollision

/-! ### 3. Multi-user block-cipher CTR confidentiality (`PRF.multiKeyReduction` + PRP switching) -/

section MultiUserConfidentiality

/-- Predicate asserting that a `u`-user multi-key adversary makes at most `Q` queries **per user**
(i.e. at most `Q` queries on each channel `j : Fin u`, allowing up to `u * Q` total queries across
all `u` users). -/
@[expose]
def IsPerUserQueryBounded {u : ℕ} {D R : Type} (A : PRF.MultiKeyAdversary u D R) (Q : ℕ) : Prop :=
  ∀ j : Fin u,
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) fun q : Fin u × D => if q.1.val = j.val then 1 else 0) A Q

/-- **Multi-user block-cipher PRP-to-PRF switching bound** (`draft-irtf-cfrg-aead-limits`
multi-user CTR confidentiality core): for any finite block cipher `P : Key → Equiv.Perm D`,
`u` independent users, and any multi-key adversary `A` making at most `Q` block queries **per
user** (up to `u * Q` total queries), the multi-user distinguishing advantage from `u` independent
uniform random functions is at most the sum of `u` single-key PRP advantages (using the certified
`PRF.multiKeyReduction`) plus `u * Q.choose 2 / |D|`. -/
theorem multiKeyBlockCipher_advantage_le {Key D : Type} [Fintype Key] [Nonempty Key]
    [Fintype D] [DecidableEq D] [Nonempty D]
    (P : Key → Equiv.Perm D) {u Q : ℕ} {A : PRF.MultiKeyAdversary u D D}
    (hQ : IsPerUserQueryBounded A Q) :
    (Game.advantage
        (ProbComp.eval (PRF.multiKeyRealExperiment (fun k => ⇑(P k)) A))
        (ProbComp.eval (PRF.multiKeyIdealExperiment A)) : ℝ) ≤
      (∑ j ∈ Finset.range u,
        (PRP.advantage P (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ)) +
        (u : ℝ) * (((Q.choose 2 : ℕ) : ℝ) / (Fintype.card D : ℝ)) := by
  calc
    (Game.advantage
        (ProbComp.eval (PRF.multiKeyRealExperiment (fun k => ⇑(P k)) A))
        (ProbComp.eval (PRF.multiKeyIdealExperiment A)) : ℝ)
        ≤ ∑ j ∈ Finset.range u,
            (PRF.advantage (fun k => ⇑(P k))
              (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ) := by
          exact_mod_cast PRF.multiKeyAdvantage_le_sum (fun k => ⇑(P k)) A
    _ ≤ ∑ j ∈ Finset.range u,
            ((PRP.advantage P (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ) +
              (((Q.choose 2 : ℕ) : ℝ) / (Fintype.card D : ℝ))) :=
          Finset.sum_le_sum fun j hj => PRP.prfAdvantage_le_advantage_add P
            (PRF.isQueryBounded_multiKeyReduction_of_channel (fun k => ⇑(P k)) j
              (hQ ⟨j, Finset.mem_range.mp hj⟩))
    _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- **128-bit block cipher multi-user `(u, q, ℓ)` birthday bound**: specializing
`multiKeyBlockCipher_advantage_le` to `D = FixedBytes 16` (`|D| = 2^128`) and `Q = q * ℓ` block
queries **per user** (`q` messages of at most `ℓ` 128-bit blocks per user, up to `u * q * ℓ` total
queries) yields `∑ j, Adv_PRP + multiUserBirthdayTerm u q ℓ 128`. -/
theorem multiKeyBlockCipher128_advantage_le_blocks {Key : Type} [Fintype Key] [Nonempty Key]
    (P : Key → Equiv.Perm (FixedBytes 16)) {u q ℓ : ℕ}
    {A : PRF.MultiKeyAdversary u (FixedBytes 16) (FixedBytes 16)}
    (hQ : IsPerUserQueryBounded A (q * ℓ)) :
    (Game.advantage
        (ProbComp.eval (PRF.multiKeyRealExperiment (fun k => ⇑(P k)) A))
        (ProbComp.eval (PRF.multiKeyIdealExperiment A)) : ℝ) ≤
      (∑ j ∈ Finset.range u,
        (PRP.advantage P (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ)) +
        multiUserBirthdayTerm u q ℓ 128 := by
  have hcard : Fintype.card (FixedBytes 16) = 2 ^ 128 := by
    simp only [FixedBytes, Byte, Fintype.card_fun, Fintype.card_fin]
    decide
  simpa only [multiUserBirthdayTerm, ctrBirthdayTerm, hcard, Nat.cast_pow, Nat.cast_ofNat] using
    multiKeyBlockCipher_advantage_le P hQ

end MultiUserConfidentiality

/-! ### 4. Persistent-key multi-user `v`-verification-query integrity -/

section MultiUserVerifyIntegrity

/-- State of the persistent-key multi-user verification-query integrity experiment: tracks shared
per-user encryption/log state `aux : σ` and whether any verification query has succeeded
(`forged : Bool`). -/
@[ext]
structure MUVerifyState (σ : Type) where
  /-- Shared per-user encryption/log state. -/
  aux : σ
  /-- Latches `true` as soon as any verification query succeeds on any user. -/
  forged : Bool
  deriving DecidableEq

/-- Query specification for a two-channel `u`-user AEAD integrity game:
* `Sum.inl (i, eq)`: encryption query to user `i : Fin u`, returning `EncOut`,
* `Sum.inr (i, dq)`: verification query to user `i : Fin u`, returning `Bool`. -/
abbrev MUVerifySpec (u : ℕ) (EncIn DecIn EncOut : Type) :
    (Fin u × EncIn) ⊕ (Fin u × DecIn) → Type :=
  Sum.elim (fun _ => EncOut) (fun _ => Bool)

/-- Query cost counting **only verification queries** (`0` on private coins and encryption queries,
`1` on verification queries across all `u` users). -/
@[expose]
def verifyQueryCost (u : ℕ) (EncIn DecIn : Type) :
    ℕ ⊕ ((Fin u × EncIn) ⊕ (Fin u × DecIn)) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))

/-- Predicate asserting that a two-channel `u`-user adversary makes at most `v` total verification
queries across all `u` users (with arbitrarily many encryption queries `q` and private coins). -/
abbrev IsVerifyQueryBounded {u : ℕ} {EncIn DecIn EncOut α : Type}
    (A : ProbOracleComp (MUVerifySpec u EncIn DecIn EncOut) α) (v : ℕ) : Prop :=
  OracleComp.IsCostBounded (verifyQueryCost u EncIn DecIn) A v

/-- Two-channel stateful oracle for persistent-key `u`-user verification integrity under fixed user
keys `keys : Fin u → Key`: encryption queries run `encStep` on `aux` without touching `keys`,
while verification query `(i, dq)` checks `acc := check (keys i) (i, dq) st.aux`, returns `acc`
to the adversary, and latches `forged := st.forged || acc`. -/
@[expose]
noncomputable def muPersistentVerifyOracle {u : ℕ} {Key EncIn DecIn EncOut σ : Type}
    (encStep : Fin u × EncIn → StateT σ PMF EncOut)
    (check : Key → Fin u × DecIn → σ → Bool)
    (keys : Fin u → Key) :
    (q : (Fin u × EncIn) ⊕ (Fin u × DecIn)) →
      StateT (MUVerifyState σ) PMF (MUVerifySpec u EncIn DecIn EncOut q)
  | Sum.inl eq, st =>
    (encStep eq st.aux).map fun (out, aux') => (out, ⟨aux', st.forged⟩)
  | Sum.inr dq, st =>
    let acc := check (keys dq.1) dq st.aux
    PMF.pure (acc, ⟨st.aux, st.forged || acc⟩)

/-- **Persistent-key `u`-user multi-user verification experiment**: draws `u` independent uniform
user keys `keys : Fin u → Key` **once** at game start, runs `A` against
`muPersistentVerifyOracle encStep check keys` from `⟨initAux, false⟩`, and returns `st.forged`. -/
@[expose]
noncomputable def muPersistentVerifyExperiment {u : ℕ} {Key EncIn DecIn EncOut σ α : Type}
    [Fintype Key] [Nonempty Key]
    (encStep : Fin u × EncIn → StateT σ PMF EncOut)
    (check : Key → Fin u × DecIn → σ → Bool)
    (initAux : σ)
    (A : ProbOracleComp (MUVerifySpec u EncIn DecIn EncOut) α) : PMF Bool :=
  (PMF.uniformOfFintype (Fin u → Key)).bind fun keys =>
    (ProbOracleComp.runWith (muPersistentVerifyOracle encStep check keys) A
      ⟨initAux, false⟩).map fun (_, st) => st.forged

private example :
    Game.succProbability
      (muPersistentVerifyExperiment (u := 1) (Key := Unit)
        (fun (_ : Fin 1 × Unit) (_ : Unit) => PMF.pure ((), ()))
        (fun (_ : Unit) (_ : Fin 1 × Unit) (_ : Unit) => true) ()
        (ProbOracleComp.query
          (spec := MUVerifySpec 1 Unit Unit Unit) (Sum.inr ((0 : Fin 1), ())))) = 1 := by
  have hq (keys : Fin 1 → Unit) :
      ProbOracleComp.runWith
        (muPersistentVerifyOracle
          (fun (_ : Fin 1 × Unit) (_ : Unit) => PMF.pure ((), ()))
          (fun (_ : Unit) (_ : Fin 1 × Unit) (_ : Unit) => true) keys)
        (ProbOracleComp.query
          (spec := MUVerifySpec 1 Unit Unit Unit) (Sum.inr ((0 : Fin 1), ())))
        ⟨(), false⟩ = PMF.pure (true, ⟨(), true⟩) := by
    rw [ProbOracleComp.runWith, ProbOracleComp.query, OracleComp.runWith_query]
    rfl
  unfold Game.succProbability muPersistentVerifyExperiment
  simp only [hq]
  simp [pmf_norm]

/-- Reject-all shadow oracle coupled to `muPersistentVerifyOracle`: runs `encStep` identically on
encryption queries, always returns `false` on verification queries, and records every
`(dq, aux)` pair in its log independently of `keys`. -/
@[expose]
noncomputable def muShadowVerifyOracle {u : ℕ} {EncIn DecIn EncOut σ : Type}
    (encStep : Fin u × EncIn → StateT σ PMF EncOut) :
    (q : (Fin u × EncIn) ⊕ (Fin u × DecIn)) →
      StateT (σ × List ((Fin u × DecIn) × σ)) PMF (MUVerifySpec u EncIn DecIn EncOut q)
  | Sum.inl eq, (aux, log) =>
    (encStep eq aux).map fun (out, aux') => (out, (aux', log))
  | Sum.inr dq, (aux, log) =>
    PMF.pure (false, (aux, (dq, aux) :: log))

/-- **Pointwise reject-all shadow coupling**: for every fixed persistent key vector `keys`, the
probability distribution of `st.forged` in `muPersistentVerifyOracle` equals the distribution of
whether any logged verification query `(dq, aux)` in the key-independent reject-all shadow run
passes `check (keys dq.1) dq aux`. -/
theorem eval_muPersistentVerify_fixedKeys {u : ℕ} {Key EncIn DecIn EncOut σ α : Type}
    (encStep : Fin u × EncIn → StateT σ PMF EncOut)
    (check : Key → Fin u × DecIn → σ → Bool) (keys : Fin u → Key)
    (A : ProbOracleComp (MUVerifySpec u EncIn DecIn EncOut) α) (initAux : σ) :
    (ProbOracleComp.runWith (muPersistentVerifyOracle encStep check keys) A ⟨initAux, false⟩).map
        (fun (_, st) => st.forged) =
      (ProbOracleComp.runWith (muShadowVerifyOracle encStep) A (initAux, [])).map
        (fun (_, _, log) => log.any fun ((i, dec), aux) => check (keys i) (i, dec) aux) := by
  let P : (Fin u × DecIn) × σ → Bool := fun ((i, dec), aux) => check (keys i) (i, dec) aux
  suffices h : ∀ (aux : σ) (log : List ((Fin u × DecIn) × σ)), log.any P = false →
      (ProbOracleComp.runWith (muPersistentVerifyOracle encStep check keys) A ⟨aux, false⟩).map
          (fun (_, st) => st.forged) =
        (ProbOracleComp.runWith (muShadowVerifyOracle encStep) A (aux, log)).map
          (fun (_, _, l) => l.any P) from h initAux [] rfl
  induction A using ProbOracleComp.induction with
  | pure a =>
    intro aux log hlog
    simp [runWith_norm, pmf_norm, hlog]
  | sample_bind m cont ih =>
    intro aux log hlog
    simp only [ProbOracleComp.runWith_sample_bind, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r aux log hlog)
  | query_bind q cont ih =>
    intro aux log hlog
    cases q with
    | inl eq =>
      simp only [runWith_norm, muPersistentVerifyOracle, muShadowVerifyOracle, pmf_norm]
      exact congrArg _ (funext fun p => ih p.1 p.2 log hlog)
    | inr dq =>
      simp only [runWith_norm, muPersistentVerifyOracle, muShadowVerifyOracle,
        Bool.false_or, pmf_norm]
      cases hacc : check (keys dq.1) dq aux
      · exact ih false aux ((dq, aux) :: log) (by simp [P, hacc, hlog])
      · have h1 := ProbOracleComp.map_runWith_of_frozen
          (muPersistentVerifyOracle encStep check keys) (fun st => st.forged = true)
          MUVerifyState.forged (fun q st hst _ _ hp => by
            cases q <;> supp_cases hp [muPersistentVerifyOracle] <;> simp [hst])
          (cont true) ⟨aux, true⟩ rfl
        have h2 := ProbOracleComp.map_runWith_of_frozen
          (muShadowVerifyOracle encStep) (fun s => s.2.any P = true) (fun s => s.2.any P)
          (fun q ⟨_, _⟩ hs _ _ hp => by
            cases q <;> supp_cases hp [muShadowVerifyOracle] <;> simp [hs])
          (cont false) (aux, (dq, aux) :: log) (by simp [P, hacc])
        exact h1.trans (by simpa [P, hacc] using h2.symm)

private theorem shadowVerifyLog_length_le {u : ℕ} {EncIn DecIn EncOut σ α : Type}
    (encStep : Fin u × EncIn → StateT σ PMF EncOut)
    {A : ProbOracleComp (MUVerifySpec u EncIn DecIn EncOut) α} {v : ℕ}
    (hA : IsVerifyQueryBounded A v) :
    ∀ aux log res,
      res ∈ (ProbOracleComp.runWith (muShadowVerifyOracle encStep) A (aux, log)).support →
      res.2.2.length ≤ log.length + v := by
  induction hA with
  | pure a n =>
    intro aux log res hmem
    supp_cases hmem [runWith_norm]
    dsimp only
    omega
  | liftBind q cont n _ ih =>
    intro aux log res hmem
    rcases q with m | eq | dq
    · supp_cases hmem [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler] with ⟨_, ⟨r, _, rfl⟩, hcont⟩
      exact ih r aux log res hcont
    · supp_cases hmem [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler, muShadowVerifyOracle] with ⟨_, ⟨⟨out, aux'⟩, _, rfl⟩, hcont⟩
      exact ih out aux' log res hcont
    · supp_cases hmem [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        OracleComp.sumHandler, muShadowVerifyOracle]
      have hlen := ih false aux ((dq, aux) :: log) res hmem
      simp only [List.length_cons, verifyQueryCost, Sum.elim_inr] at hlen ⊢
      omega

private theorem map_any_check_uniform_le {u : ℕ} {Key DecIn σ : Type}
    [Fintype Key] [Nonempty Key] (check : Key → Fin u × DecIn → σ → Bool) {ε : ℝ≥0∞}
    (hcheck : ∀ dq aux,
      (PMF.uniformOfFintype Key).toOuterMeasure {k : Key | check k dq aux = true} ≤ ε)
    (log : List ((Fin u × DecIn) × σ)) :
    ((PMF.uniformOfFintype (Fin u → Key)).map
        fun keys => log.any fun ((i, dec), aux) => check (keys i) (i, dec) aux) true ≤
      (log.length : ℝ≥0∞) * ε := by
  have hdec : ((PMF.uniformOfFintype (Fin u → Key)).map
      fun keys => log.any fun ((i, dec), aux) => check (keys i) (i, dec) aux) true =
      (PMF.uniformOfFintype (Fin u → Key)).toOuterMeasure
        {keys | log.any (fun ((i, dec), aux) => check (keys i) (i, dec) aux) = true} := by
    simpa only [← PMF.bind_pure_comp, Function.comp_def, Bool.decide_eq_true] using
      Probability.PMF.bind_pure_decide_apply_true (PMF.uniformOfFintype (Fin u → Key))
        (fun keys => log.any (fun ((i, dec), aux) => check (keys i) (i, dec) aux) = true)
  rw [hdec]
  refine Probability.PMF.toOuterMeasure_any_le _ log
    (fun ((i, dec), aux) (keys : Fin u → Key) => check (keys i) (i, dec) aux)
    fun ⟨⟨i, dec⟩, aux⟩ _ => ?_
  rw [show {keys : Fin u → Key | check (keys i) (i, dec) aux = true} =
      (fun keys : Fin u → Key => keys i) ⁻¹' {k | check k (i, dec) aux = true} from rfl,
    ← PMF.toOuterMeasure_map_apply, PMF.uniformOfFintype_pi_map_eval]
  exact hcheck (i, dec) aux

/-- **Exact CFRG persistent-key `v`-verification-query multi-user forgery bound (independent of
`u` and `q`)**: when `u` users independently sample persistent uniform keys `keys : Fin u → Key`
once at game start, `encStep` updates the shared per-user encryption log independently of `keys`,
and each verification check accepts under a uniform key with probability at most `ε`, any adaptive
adversary making at most `v` verification queries across all `u` users forges with probability at
most `v * ε`. -/
-- game-spelling: exempt[ennreal-in-signature] (bridges toOuterMeasure ε to Game.succProbability)
theorem succProbability_muPersistentVerify_le_mul_v {u : ℕ} {Key EncIn DecIn EncOut σ α : Type}
    [Fintype Key] [Nonempty Key]
    (encStep : Fin u × EncIn → StateT σ PMF EncOut)
    (check : Key → Fin u × DecIn → σ → Bool)
    (initAux : σ) {ε : ℝ≥0∞} (hεfin : ε ≠ ⊤)
    (hcheck : ∀ dq aux,
      (PMF.uniformOfFintype Key).toOuterMeasure {k : Key | check k dq aux = true} ≤ ε)
    {A : ProbOracleComp (MUVerifySpec u EncIn DecIn EncOut) α} {v : ℕ}
    (hA : IsVerifyQueryBounded A v) :
    (Game.succProbability (muPersistentVerifyExperiment encStep check initAux A) : ℝ) ≤
      (v : ℝ) * ε.toReal := by
  have heq : muPersistentVerifyExperiment encStep check initAux A =
      (ProbOracleComp.runWith (muShadowVerifyOracle encStep) A (initAux, [])).bind
        fun (_, _, log) =>
          (PMF.uniformOfFintype (Fin u → Key)).map
            fun keys => log.any fun ((i, dec), aux) => check (keys i) (i, dec) aux := by
    unfold muPersistentVerifyExperiment
    simp only [eval_muPersistentVerify_fixedKeys]
    pmf_swap
  have henn : muPersistentVerifyExperiment encStep check initAux A true ≤ (v : ℝ≥0∞) * ε := by
    rw [heq]
    refine Probability.PMF.bind_apply_le_on_support _ fun res hmem =>
      (map_any_check_uniform_le check hcheck res.2.2).trans <|
        mul_le_mul' (Nat.cast_le.mpr (by
          simpa using shadowVerifyLog_length_le encStep hA initAux [] res hmem)) le_rfl
  change (muPersistentVerifyExperiment encStep check initAux A true).toReal ≤ (v : ℝ) * ε.toReal
  ennreal_to_real using henn

/-! #### Concrete persistent `u`-user `GHASH` and RFC 8452 `POLYVAL`-SIV instantiations -/

/-- **OTP-masking equivalence for ideal-PRF GCM tags**: adding an independent uniform 128-bit
counter mask `E_{K_i}(J_0)` to `ghash128 h x` produces a uniform 128-bit tag independent of `h`.
This motivates sampling ideal encryption tags independently of the persistent `GHASH` keys
`H : Fin u → BitString 128` in `ghashMultiUserEncStep` for nonce-respecting queries (as an
unbridged ideal-PRF step; no game hop from a GCM `NonceCipher` is proved in this module). -/
theorem uniform_ghash_add_mask (h : BitString 128) (x : List (BitString 128)) :
    (PMF.uniformOfFintype (BitString 128)).map (fun mask => ghash128 h x + mask) =
      PMF.uniformOfFintype (BitString 128) := by
  relabel_uniform (Equiv.addLeft (ghash128 h x))

/-- Persistent `u`-user nonce-respecting `ghash128` encryption log transition (an unbridged
ideal-PRF-masked step, motivated by `uniform_ghash_add_mask`): on encryption query
`(i, (nonce, ad, ct))` where `(i, nonce)` has not yet been encrypted by user `i` and `(ad, ct)`
respects the 64-bit `GHASH` length-block limit (`< 2^64` bits and `≤ ℓ + 1` `gcmHashInput` blocks;
note NIST SP 800-38D Section 5.2.1.1 caps GCM plaintext/ciphertext at `2^39 - 256` bits and AAD at
`< 2^64` bits), samples a uniform ideal OTP-masked 128-bit tag, logs `(i, nonce, ad, ct, tag)`,
and returns `some tag`. -/
@[expose]
noncomputable def ghashMultiUserEncStep {u : ℕ} {N : Type} [DecidableEq N] (ℓ : ℕ) :
    Fin u × (N × List Bool × List Bool) →
      StateT (List (Fin u × N × List Bool × List Bool × BitString 128)) PMF
        (Option (BitString 128))
  | (i, (nonce, ad, ct)), log =>
    if (log.all fun (j, n, _, _, _) => decide (j ≠ i ∨ n ≠ nonce)) ∧
        ad.length < 2 ^ 64 ∧ ct.length < 2 ^ 64 ∧ (gcmHashInput ad ct).length ≤ ℓ + 1 then
      (PMF.uniformOfFintype (BitString 128)).map fun tag =>
        (some tag, (i, nonce, ad, ct, tag) :: log)
    else
      PMF.pure (none, log)

/-- Same-nonce-only persistent `u`-user `ghash128` verification predicate under user `i`'s
persistent hash key `h : BitString 128` (fixed 128-bit tags, standalone query-only ideal-PRF step):
looks up user `i`'s logged encryption entry `(nonce, ad, ct, tag)` for the queried nonce,
**unconditionally returns `false` on unlogged (fresh) nonces**, and on logged nonces accepts iff
`(ad', ct') ≠ (ad, ct)`, both `(ad', ct')` and `(ad, ct)` lie within the 64-bit `GHASH`
length-block limit (`< 2^64` bits; NIST SP 800-38D Section 5.2.1.1 caps GCM ciphertext at
`2^39 - 256` bits) with `≤ ℓ + 1` `gcmHashInput` blocks, and
`ghash128 h (gcmHashInput ad' ct') - ghash128 h (gcmHashInput ad ct) = tag' - tag`. -/
@[expose]
noncomputable def ghashMultiUserSameNonceCheck {u : ℕ} {N : Type} [DecidableEq N] (ℓ : ℕ)
    (h : BitString 128) :
    Fin u × (N × List Bool × List Bool × BitString 128) →
      List (Fin u × N × List Bool × List Bool × BitString 128) → Bool
  | (i, (nonce, ad', ct', tag')), log =>
    match log.find? fun (j, n, _, _, _) => decide (j = i ∧ n = nonce) with
    | none => false
    | some (_, _, ad, ct, tag) =>
      decide ((ad', ct') ≠ (ad, ct) ∧
        ad'.length < 2 ^ 64 ∧ ct'.length < 2 ^ 64 ∧
        ad.length < 2 ^ 64 ∧ ct.length < 2 ^ 64 ∧
        (gcmHashInput ad' ct').length ≤ ℓ + 1 ∧
        (gcmHashInput ad ct).length ≤ ℓ + 1 ∧
        ghash128 h (gcmHashInput ad' ct') - ghash128 h (gcmHashInput ad ct) = tag' - tag)

private theorem toOuterMeasure_check_le {Key : Type} (μ : PMF Key)
    (check : Key → Bool) {ε : ℝ≥0∞}
    (h : ∀ k, check k = true → μ.toOuterMeasure {k' | check k' = true} ≤ ε) :
    μ.toOuterMeasure {k | check k = true} ≤ ε := by
  by_cases hne : ∃ k, check k = true
  · obtain ⟨k, hk⟩ := hne
    exact h k hk
  · push Not at hne
    simp [hne]

/-- **Same-nonce-only persistent-key multi-user ideal-PRF-masked `ghash128` verification step
(`t = 128`, standalone query-only bound; GCM `NonceCipher` bridge tracked under `#18414`)**: a
step of the `draft-irtf-cfrg-aead-limits` multi-user polynomial-MAC forgery analysis that falls
short of full GCM integrity because (1) verification queries on unlogged (fresh) nonces are
unconditionally rejected (`none => false` in `ghashMultiUserSameNonceCheck`), (2) tags are fixed
at `t = 128` bits, and (3) no game hop from a GCM `NonceCipher` (accounting for PRP-to-PRF
switching and key collisions) is proved here (tracked under `#18414`). With `u` users drawing
persistent uniform 128-bit `GHASH` keys `H : Fin u → BitString 128` once at game start and coupled
to `ghashMultiUserEncStep ℓ`, any adaptive adversary making arbitrarily many encryption queries and
at most `v` verification queries across all `u` users forges against a logged per-user nonce with
probability at most `ghashForgeryTerm v ℓ 128 = v * (ℓ + 1) / 2^128` (independent of `u` and `q`).
-/
theorem succProbability_muGhashSameNonceVerify_le {u ℓ v : ℕ} {N α : Type} [DecidableEq N]
    {A : ProbOracleComp
      (MUVerifySpec u (N × List Bool × List Bool)
        (N × List Bool × List Bool × BitString 128) (Option (BitString 128))) α}
    (hA : IsVerifyQueryBounded A v) :
    (Game.succProbability
        (muPersistentVerifyExperiment (ghashMultiUserEncStep (u := u) (N := N) ℓ)
          (ghashMultiUserSameNonceCheck (u := u) (N := N) ℓ) [] A) : ℝ) ≤
      ghashForgeryTerm v ℓ 128 := by
  have hε : (((ℓ + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128).toReal = ((ℓ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 128 := by
    ennreal_to_real
  rw [ghashForgeryTerm, ← hε]
  refine succProbability_muPersistentVerify_le_mul_v
    (ghashMultiUserEncStep (u := u) (N := N) ℓ)
    (ghashMultiUserSameNonceCheck (u := u) (N := N) ℓ) []
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity))
    (fun ⟨i, nonce, ad', ct', tag'⟩ log => ?_) hA
  simp only [ghashMultiUserSameNonceCheck]
  cases log.find? fun (j, n, _, _, _) => decide (j = i ∧ n = nonce) with
  | none => simp
  | some e =>
    rcases e with ⟨_, _, ad, ct, tag⟩
    refine toOuterMeasure_check_le _ _ fun _ hk => ?_
    rcases of_decide_eq_true hk with ⟨hne, ha', hc', ha, hc, hlen', hlen, _⟩
    let adOf : Bool → List Bool := fun b => bif b then ad else ad'
    let ctOf : Bool → List Bool := fun b => bif b then ct else ct'
    have hduf := isDeltaUniversalHash_ghash128_gcmHashInput (ℓ := ℓ + 1) (X := Bool) adOf ctOf
      (fun b₁ b₂ h1 h2 => by
        cases b₁ <;> cases b₂ <;> first | rfl | exact (hne (Prod.ext h1 h2)).elim |
          exact (hne (Prod.ext h1.symm h2.symm)).elim)
      (fun b => by cases b <;> assumption) (fun b => by cases b <;> assumption)
      (fun b => by cases b <;> assumption)
    refine (MeasureTheory.measure_mono fun h hh => (of_decide_eq_true hh).2.2.2.2.2.2.2).trans
      (by simpa [adOf, ctOf] using hduf false true (by decide) (tag' - tag))

/-- Persistent `u`-user nonce-respecting `POLYVAL`-SIV encryption log transition (standalone
query-only step): on encryption query `(i, (nonce, ad, pt))` where `(i, nonce)` has not yet been
encrypted by user `i` and `(ad, pt)` respects the 64-bit `POLYVAL` bit-length-block limit
(`< 2^61` bytes, i.e., `< 2^64` bits, and `≤ ℓ + 1` `gcmSivHashBlocks` blocks; note RFC 8452
Sections 4–5 cap plaintext and AAD at `2^36` bytes), samples an ideal uniform 16-byte tag, logs
`(i, nonce, ad, pt)`, and returns `some tag`. -/
@[expose]
noncomputable def polyvalSivMultiUserEncStep {u : ℕ} (ℓ : ℕ) :
    Fin u × (FixedBytes 12 × List Byte × List Byte) →
      StateT (List (Fin u × FixedBytes 12 × List Byte × List Byte)) PMF
        (Option (FixedBytes 16))
  | (i, (nonce, ad, pt)), log =>
    if (log.all fun (j, n, _, _) => decide (j ≠ i ∨ n ≠ nonce)) ∧
        ad.length < 2 ^ 61 ∧ pt.length < 2 ^ 61 ∧ (gcmSivHashBlocks ad pt).length ≤ ℓ + 1 then
      (PMF.uniformOfFintype (FixedBytes 16)).map fun tag =>
        (some tag, (i, nonce, ad, pt) :: log)
    else
      PMF.pure (none, log)

/-- Same-nonce-only persistent `u`-user `POLYVAL`-SIV verification predicate under user `i`'s
single persistent `POLYVAL` key `h : FixedBytes 16` (standalone query-only step; unlike RFC 8452
Section 4's per-nonce derived authentication key): looks up user `i`'s logged `(ad, pt)` entry for
`nonce`, **unconditionally returns `false` on unlogged (fresh) nonces**, and on logged nonces
accepts iff `(ad', pt') ≠ (ad, pt)`, both `(ad', pt')` and `(ad, pt)` lie within the 64-bit
`POLYVAL` bit-length-block limit (`< 2^61` bytes; RFC 8452 Sections 4–5 cap plaintext and AAD at
`2^36` bytes) with `≤ ℓ + 1` `gcmSivHashBlocks` blocks, and
`gcmSivTagInput h nonce ad' pt' = gcmSivTagInput h nonce ad pt`. -/
@[expose]
def polyvalSivMultiUserSameNonceCheck {u : ℕ} (ℓ : ℕ) (h : FixedBytes 16) :
    Fin u × (FixedBytes 12 × List Byte × List Byte) →
      List (Fin u × FixedBytes 12 × List Byte × List Byte) → Bool
  | (i, (nonce, ad', pt')), log =>
    match log.find? fun (j, n, _, _) => decide (j = i ∧ n = nonce) with
    | none => false
    | some (_, _, ad, pt) =>
      decide ((ad', pt') ≠ (ad, pt) ∧
        ad'.length < 2 ^ 61 ∧ pt'.length < 2 ^ 61 ∧
        ad.length < 2 ^ 61 ∧ pt.length < 2 ^ 61 ∧
        (gcmSivHashBlocks ad' pt').length ≤ ℓ + 1 ∧
        (gcmSivHashBlocks ad pt).length ≤ ℓ + 1 ∧
        gcmSivTagInput h nonce ad' pt' = gcmSivTagInput h nonce ad pt)

/-- **Same-nonce-only persistent-key multi-user `POLYVAL`-SIV `v`-attempt tag-input collision step
(`t = 128`, standalone query-only bound; AES-GCM-SIV `NonceCipher` bridge tracked under
`#18414`)**: a standalone tag-input collision bound that falls short of full RFC 8452 AES-GCM-SIV
integrity because (1) verification queries on unlogged (fresh) nonces are unconditionally rejected
(`none => false` in `polyvalSivMultiUserSameNonceCheck`), (2) the coupled encryption log
(`polyvalSivMultiUserEncStep ℓ`) is nonce-respecting, (3) each user draws a single persistent
uniform 128-bit `POLYVAL` key `H i : FixedBytes 16` once at game start (unlike RFC 8452 Section 4's
per-nonce derived authentication key), and (4) no game hop from an AES-GCM-SIV `NonceCipher` is
proved here (tracked under `#18414`). Against `u` users and arbitrarily many encryption queries,
any adaptive adversary making at most `v` verification queries across all `u` users causes a
`gcmSivTagInput` collision against a logged per-user nonce with probability at most
`polyvalSivForgeryTerm v ℓ 128 = v * (2 * (ℓ + 1)) / 2^128` (independent of `u` and `q`). -/
theorem succProbability_muPolyvalSivSameNonceVerify_le {u ℓ v : ℕ} {α : Type}
    {A : ProbOracleComp
      (MUVerifySpec u (FixedBytes 12 × List Byte × List Byte)
        (FixedBytes 12 × List Byte × List Byte) (Option (FixedBytes 16))) α}
    (hA : IsVerifyQueryBounded A v) :
    (Game.succProbability
        (muPersistentVerifyExperiment (polyvalSivMultiUserEncStep (u := u) ℓ)
          (polyvalSivMultiUserSameNonceCheck (u := u) ℓ) [] A) : ℝ) ≤
      polyvalSivForgeryTerm v ℓ 128 := by
  have hε : (2 * (((ℓ + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128)).toReal =
      ((2 * (ℓ + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 128 := by
    ennreal_to_real
    push_cast
    ring
  rw [polyvalSivForgeryTerm, ← hε]
  refine succProbability_muPersistentVerify_le_mul_v
    (polyvalSivMultiUserEncStep (u := u) ℓ) (polyvalSivMultiUserSameNonceCheck (u := u) ℓ) []
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)))
    (fun ⟨i, nonce, ad', pt'⟩ log => ?_) hA
  simp only [polyvalSivMultiUserSameNonceCheck]
  cases log.find? fun (j, n, _, _) => decide (j = i ∧ n = nonce) with
  | none => simp
  | some e =>
    rcases e with ⟨_, _, ad, pt⟩
    refine toOuterMeasure_check_le _ _ fun _ hk => ?_
    rcases of_decide_eq_true hk with ⟨hne, ha', hp', ha, hp, hlen', hlen, _⟩
    exact (MeasureTheory.measure_mono fun h hh => (of_decide_eq_true hh).2.2.2.2.2.2.2).trans
      (prob_gcmSivTagInput_collision_le (ℓ := ℓ + 1) nonce hne ha' hp' ha hp hlen' hlen)

/-! #### Computational multi-user nonce-based ciphertext integrity via `MUForgeSpec` -/

/-- `MUForgeSpec` lifting a word-level `NonceCipher` family `(E, sampleKey, validMsg, validNonce)`
into the generic multi-user forgery engine (`CslibFrontier.Crypto.Game.MultiUser.Forgery`):
encryption queries decode `decodeEncQuery` and log `(ct, ad, nonce)` for valid inputs, and
`wins` checks nonce-uniqueness across the user's logged encryption queries, freshness of the
candidate forgery, valid nonce, and decryption acceptance. -/
@[expose]
def nonceIntCtxtForgeSpec
    (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (validMsg validNonce : ℕ → List Bool → Bool) :
    MUForgeSpec (Option (Forgery (List Bool) (List Bool) (List Bool)))
      (Forgery (List Bool) (List Bool) (List Bool)) where
  keyGen n := (fun k => ([], k)) <$> sampleKey n
  exposePK := false
  oracleStep n k word :=
    match decodeEncQuery word with
    | none => pure ([], none)
    | some q =>
      if validMsg n q.msg && validNonce n q.nonce then
        let ct := (E n).encrypt k q.msg q.ad q.nonce
        pure (encSilentOption encBits (some ct), some ⟨ct, q.ad, q.nonce⟩)
      else
        pure (encSilentOption encBits none, none)
  wins n _ k log opt :=
    match opt with
    | none => false
    | some f =>
      decide (log.map Forgery.nonce).Nodup && validNonce n f.nonce &&
        decide (f ∉ log) && ((E n).decrypt k f.ct f.ad f.nonce).isSome

/-- **Concrete computational multi-user nonce-based forgery bound** (reusing the certified generic
guessing reduction `MUForgeSpec.muForgeToSingle`): the `users n`-user nonce-based forgery
probability is at most `users n` times the single-user forgery probability of
`muForgeToSingle`. -/
theorem succProbability_muNonceForge_le_mul_unif
    (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (validMsg validNonce : ℕ → List Bool → Bool)
    (users : ℕ → ℕ) (replyBound : ℕ → List Bool → ℕ)
    (A : ℕ → List Bool →
      FunctionOracleComp Unit (ℕ × Option (Forgery (List Bool) (List Bool) (List Bool))))
    (n : ℕ)
    (hreply : ∀ k ∈ (ProbComp.eval (sampleKey n)).support, ∀ q,
      validMsg n q.msg = true → validNonce n q.nonce = true →
      ((E n).encrypt k q.msg q.ad q.nonce).length + 1 ≤
        replyBound n (encEncQuery encBits encBits encBits q)) :
    Game.succProbability
        (ProbComp.eval ((nonceIntCtxtForgeSpec E sampleKey validMsg validNonce).muForgeGame
          users A n)) ≤
      (users n : ℝ≥0) *
        Game.succProbability
          (ProbComp.eval ((nonceIntCtxtForgeSpec E sampleKey validMsg validNonce).singleForgeGame
            ((nonceIntCtxtForgeSpec E sampleKey validMsg validNonce).muForgeToSingle users
              (muUniformSlot users) replyBound none A) n)) := by
  refine MUForgeSpec.succProbability_muForgeGame_le_mul_unif
    (nonceIntCtxtForgeSpec E sampleKey validMsg validNonce) users replyBound none A n ?_
  intro kp hkp payload out hout
  supp_cases hkp [nonceIntCtxtForgeSpec] with ⟨k, hk, rfl⟩
  simp only [nonceIntCtxtForgeSpec] at hout
  cases hdec : decodeEncQuery payload with
  | none =>
    supp_cases hout [hdec]
    exact Nat.zero_le _
  | some q =>
    simp only [hdec] at hout
    split_ifs at hout with hok
    · supp_cases hout
      rw [← (decodeEncQuery_eq_some_iff payload q).mp hdec]
      simp only [Bool.and_eq_true] at hok
      simpa only [encSilentOption_some, List.length_cons, encBits_apply] using
        hreply k hk q hok.1 hok.2
    · supp_cases hout
      simp [encSilentOption_none]

/-- **Strict oracle-PPT certificate** for the multi-user nonce-based forgery guessing reduction
`(nonceIntCtxtForgeSpec E sampleKey validMsg validNonce).muForgeToSingle`. -/
theorem isOraclePPT_muNonceForgeToSingle
    (E : ℕ → NonceCipher (List Bool) (List Bool) (List Bool) (List Bool) (List Bool))
    (sampleKey : ℕ → ProbComp (List Bool))
    (validMsg validNonce : ℕ → List Bool → Bool)
    {users : ℕ → ℕ} {sampleSlot : ℕ → ProbComp ℕ} {replyBound : ℕ → List Bool → ℕ}
    {A : ℕ → List Bool →
      FunctionOracleComp Unit (ℕ × Option (Forgery (List Bool) (List Bool) (List Bool)))}
    (husers : ComputableInPolyTime users encUnary encUnary)
    (hsampleSlot : IsPPTOn encUnary encUnary sampleSlot)
    (hkeyGen : IsPPTOn encUnary encBits sampleKey)
    (hEnc : ComputableInPolyTime
      (fun p : ℕ × (List Bool × List Bool) × (List Bool × List Bool) =>
        (E p.1).encrypt p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2)
      (encProd encUnary (encProd (encProd encBits encBits) (encProd encBits encBits))) encBits)
    (hVM : ComputableInPolyTime (fun p : ℕ × List Bool => validMsg p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hVN : ComputableInPolyTime (fun p : ℕ × List Bool => validNonce p.1 p.2)
      (encProd encUnary encBits) encBool)
    (hreplyBound : ComputableInPolyTime (fun p : ℕ × List Bool => replyBound p.1 p.2)
      (encProd encUnary encBits) encUnary)
    (hA : IsOraclePPT (encProd encUnary (encOption (encForgery encBits encBits encBits))) A) :
    IsOraclePPT (encOption (encForgery encBits encBits encBits))
      ((nonceIntCtxtForgeSpec E sampleKey validMsg validNonce).muForgeToSingle users
        sampleSlot replyBound none A) := by
  refine MUForgeSpec.isOraclePPT_muForgeToSingle
    (nonceIntCtxtForgeSpec E sampleKey validMsg validNonce) none
    husers hsampleSlot (hkeyGen.map (by realize_ppt)) ?_ hreplyBound hA
  let stepFn : ℕ × List Bool × List Bool → List Bool := fun p =>
    let w₀ := undelimit p.2.2
    let rest := dropDelimited p.2.2
    let ad := undelimit rest
    let nonce := dropDelimited rest
    if delimit w₀ ++ delimit ad ++ nonce == p.2.2 then
      if validMsg p.1 w₀ && validNonce p.1 nonce then
        true :: (E p.1).encrypt p.2.1 w₀ ad nonce
      else []
    else []
  have hdet : ComputableInPolyTime stepFn encMUForgeOracleInput encBits := by
    have hct : ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          (E p.1).encrypt p.2.1 (undelimit p.2.2) (undelimit (dropDelimited p.2.2))
            (dropDelimited (dropDelimited p.2.2)))
        encMUForgeOracleInput encBits :=
      hEnc.comp (show ComputableInPolyTime
        (fun p : ℕ × List Bool × List Bool =>
          (p.1, ((p.2.1, undelimit p.2.2),
            (undelimit (dropDelimited p.2.2), dropDelimited (dropDelimited p.2.2)))))
        encMUForgeOracleInput _ by realize_ppt [encMUForgeOracleInput])
    realize_ppt [stepFn, encMUForgeOracleInput]
  refine hdet.isPPTOn.congr fun ⟨n, k, word⟩ => ?_
  simp only [nonceIntCtxtForgeSpec, decodeEncQuery_eq_ite, stepFn, Bool.and_eq_true]
  split_ifs with h1 h2
  · simp [h2, ProbComp.eval_pure, encSilentOption_some, encBits_apply]
  · simp [h2, ProbComp.eval_pure, encSilentOption_none]
  · simp [ProbComp.eval_pure]

end MultiUserVerifyIntegrity

/-! ### 5. Pure numerical inequalities on isolated bound terms and saturation checks -/

section ConcreteRegimesAndLimits

/-- **Numerical inequality on the isolated single-user CTR birthday term**: at `n = 128`,
`q = 2^32`, `ℓ = 2^16` (`2^48` blocks), `ctrBirthdayTerm (2 ^ 32) (2 ^ 16) 128 < 2^{-32}`. This is
a pure arithmetic inequality on `ctrBirthdayTerm`, not an AES-128-GCM security theorem (it omits
key length, PRP/offline-query advantages, and GCM's per-message `J_0` and per-user `H` block
calls). -/
theorem ctrBirthdayTerm_singleUser_2pow32_2pow16_lt :
    ctrBirthdayTerm (2 ^ 32) (2 ^ 16) 128 < 1 / (2 : ℝ) ^ 32 := by
  rw [ctrBirthdayTerm, show (2 ^ 32 * 2 ^ 16 : ℕ) = 2 ^ 48 by norm_num, Nat.choose_two_right]
  norm_num

/-- **Numerical inequalities on isolated multi-user birthday, key-collision, and ideal-GHASH
terms**: at `u = 2^20`, `q = 2^20`, `ℓ = 2^12`, `v = 2^32`, `k = 256`, `n = t = 128`:
* `profileBirthdayKeyCollisionTerm p < 2^{-43}`, and
* `profileIdealGhashForgeryTerm p < 2^{-79}`.
These are pure arithmetic inequalities on the isolated terms, not an AES-256-GCM security theorem:
they omit single-key PRP/offline-query advantages, GCM's per-message `J_0` and per-user `H` block
calls, and (for the ideal GHASH term) multi-user key collisions and PRP-to-PRF switching. -/
theorem profileTerms_multiUser_2pow20_lt :
    let p : AEADUsageProfile :=
      { users := 2 ^ 20, encQueries := 2 ^ 20, maxBlocks := 2 ^ 12, verifyQueries := 2 ^ 32,
        keyBits := 256, blockBits := 128, tagBits := 128 }
    profileBirthdayKeyCollisionTerm p < 1 / (2 : ℝ) ^ 43 ∧
      profileIdealGhashForgeryTerm p < 1 / (2 : ℝ) ^ 79 := by
  dsimp only [profileBirthdayKeyCollisionTerm, profileIdealGhashForgeryTerm,
    multiUserKeyCollisionTerm, multiUserBirthdayTerm, ctrBirthdayTerm, ghashForgeryTerm]
  constructor
  · have hmul : (2 ^ 20 * 2 ^ 12 : ℕ) = 2 ^ 32 := by norm_num
    rw [hmul, Nat.choose_two_right, Nat.choose_two_right]
    norm_num
  · norm_num

private theorem choose_two_ge_half_pow {m k : ℕ} (hk : Even k) (hm : 2 ^ (k / 2) + 1 ≤ m) :
    (1 / 2 : ℝ) ≤ ((m.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  rcases hk with ⟨r, rfl⟩
  rw [show (r + r) / 2 = r by omega] at hm
  have hnat : 2 ^ (r + r) ≤ 2 * m.choose 2 := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd, Nat.pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  cast_linarith [hnat]

/-- **Defensive CTR birthday-limit violation theorem**: once a user encrypts `q * ℓ ≥ 2^(n/2) + 1`
blocks under an `n`-bit block cipher (for even `n`), the CTR/PRP birthday bound saturates to at
least `1 / 2`. -/
theorem ctrBirthdayTerm_ge_half_of_limit_exceeded {q ℓ n : ℕ} (hn : Even n)
    (hlim : 2 ^ (n / 2) + 1 ≤ q * ℓ) :
    (1 / 2 : ℝ) ≤ ctrBirthdayTerm q ℓ n :=
  choose_two_ge_half_pow hn hlim

/-- **Defensive multi-user key-collision limit violation theorem**: once `u ≥ 2^(k/2) + 1` users
independently draw `k`-bit keys (for even `k`), the multi-user key-collision birthday bound
saturates to at least `1 / 2`. -/
theorem multiUserKeyCollisionTerm_ge_half_of_limit_exceeded {u k : ℕ} (hk : Even k)
    (hlim : 2 ^ (k / 2) + 1 ≤ u) :
    (1 / 2 : ℝ) ≤ multiUserKeyCollisionTerm u k :=
  choose_two_ge_half_pow hk hlim

/-- **Defensive forgery-limit violation theorem**: whenever the verification-query / length product
satisfies `v * (ℓ + 1) ≥ 2^t`, the `ghashForgeryTerm` reaches `≥ 1` (vacuous integrity bound). -/
theorem ghashForgeryTerm_ge_one_of_limit_exceeded {v ℓ t : ℕ} (hlim : 2 ^ t ≤ v * (ℓ + 1)) :
    (1 : ℝ) ≤ ghashForgeryTerm v ℓ t := by
  unfold ghashForgeryTerm
  have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
  rw [← mul_div_assoc, one_le_div hpos]
  exact_mod_cast hlim

/-- **Defensive arithmetic short-tag saturation check**: evaluating the algebraic formula
`ghashForgeryTerm` at `t = 32`, `v = 2^24`, and `ℓ = 2^8` already gives `≥ 1` (pure arithmetic on
`ghashForgeryTerm`; `succProbability_muGhashSameNonceVerify_le` above is proved for `t = 128`
only). -/
theorem shortTag32_forgery_saturation :
    (1 : ℝ) ≤ ghashForgeryTerm (2 ^ 24) (2 ^ 8) 32 :=
  ghashForgeryTerm_ge_one_of_limit_exceeded (by norm_num)

end ConcreteRegimesAndLimits

end Cslib.Crypto.Protocols.AEAD.Committing
