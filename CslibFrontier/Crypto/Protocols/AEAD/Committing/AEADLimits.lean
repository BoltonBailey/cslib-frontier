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
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.UniformPi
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

1. **Usage profiles and explicit CFRG terms (`AEADUsageProfile`):**
   - `ctrBirthdayTerm q ℓ n := ((q * ℓ).choose 2) / 2^n` (per-user block-cipher PRP/PRF birthday
     term for `q` messages of at most `ℓ` `n`-bit blocks),
   - `multiUserBirthdayTerm u q ℓ n := u * ctrBirthdayTerm q ℓ n` (`u`-user hybrid birthday sum),
   - `multiUserKeyCollisionTerm u k := u.choose 2 / 2^k` (probability that two of `u` independent
     uniform `k`-bit keys collide),
   - `ghashForgeryTerm v ℓ t := v * (ℓ + 1) / 2^t` and
     `polyvalSivForgeryTerm v ℓ t := v * (2 * (ℓ + 1)) / 2^t` (`v`-attempt polynomial-MAC and
     RFC 8452 `POLYVAL`-SIV forgery terms, **independent of the user count `u`**).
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
     - Persistent `u`-user `ghash128` verification with ideal OTP-masked tags
       (`ghashMultiUserEncStep`, `ghashMultiUserCheck`, `uniform_ghash_add_mask`,
       `succProbability_muGhashVerify_le`: `≤ ghashForgeryTerm v ℓ 128`), and
     - Persistent `u`-user RFC 8452 `POLYVAL`-SIV tag-input collision verification
       (`polyvalSivMultiUserEncStep`, `polyvalSivMultiUserCheck`,
       `succProbability_muPolyvalSivVerify_le`: `≤ polyvalSivForgeryTerm v ℓ 128`).
   - Also lifts computational single-user nonce-based ciphertext integrity to `u` users via the
     generic certified guessing reduction `MUForgeSpec.muForgeToSingle` (`nonceIntCtxtForgeSpec`,
     `succProbability_muNonceForge_le_mul_unif`, `isOraclePPT_muNonceForgeToSingle`).
5. **Concrete CFRG numerical safety regimes and defensive saturation theorems:**
   - Proves concrete `< 2^{-32}` / `< 2^{-43}` / `< 2^{-79}` safety bounds for standard 128-bit
     and 256-bit AEAD deployment parameters.
   - Proves defensive limit-violation theorems showing that exceeding the birthday or tag-forgery
     thresholds saturates `ctrBirthdayTerm ≥ 1/2`, `multiUserKeyCollisionTerm ≥ 1/2`, and
     `ghashForgeryTerm ≥ 1` (including short 32-bit truncated tags at `v = 2^24, ℓ = 2^8`).

## Main definitions

* `Cslib.Crypto.Protocols.AEAD.Committing.AEADUsageProfile`
* `Cslib.Crypto.Protocols.AEAD.Committing.ctrBirthdayTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.multiUserBirthdayTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.multiUserKeyCollisionTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.ghashForgeryTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.polyvalSivForgeryTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cfrgConfidentialityTerm`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cfrgIntegrityTerm`
* `Cslib.Crypto.Protocols.AEAD.Committing.IsPerUserQueryBounded`
* `Cslib.Crypto.Protocols.AEAD.Committing.MUVerifyState`,
  `Cslib.Crypto.Protocols.AEAD.Committing.muPersistentVerifyOracle`,
  `Cslib.Crypto.Protocols.AEAD.Committing.muPersistentVerifyExperiment`,
  `Cslib.Crypto.Protocols.AEAD.Committing.muShadowVerifyOracle`,
  `Cslib.Crypto.Protocols.AEAD.Committing.IsVerifyQueryBounded`,
  `Cslib.Crypto.Protocols.AEAD.Committing.ghashMultiUserEncStep`,
  `Cslib.Crypto.Protocols.AEAD.Committing.ghashMultiUserCheck`,
  `Cslib.Crypto.Protocols.AEAD.Committing.polyvalSivMultiUserEncStep`,
  `Cslib.Crypto.Protocols.AEAD.Committing.polyvalSivMultiUserCheck`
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
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_muGhashVerify_le`,
  `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_muPolyvalSivVerify_le`
* `Cslib.Crypto.Protocols.AEAD.Committing.succProbability_muNonceForge_le_mul_unif`,
  `Cslib.Crypto.Protocols.AEAD.Committing.isOraclePPT_muNonceForgeToSingle`
* `Cslib.Crypto.Protocols.AEAD.Committing.cfrg_aes128_singleUser_safe`,
  `Cslib.Crypto.Protocols.AEAD.Committing.cfrg_aes256_multiUser_safe`,
  `Cslib.Crypto.Protocols.AEAD.Committing.ctrBirthdayTerm_ge_half_of_limit_exceeded`,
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

/-- Combined multi-user confidentiality usage-limit term for profile `p`: key-collision birthday
term plus `u`-user block-cipher birthday term. -/
@[expose]
noncomputable def cfrgConfidentialityTerm (p : AEADUsageProfile) : ℝ :=
  multiUserKeyCollisionTerm p.users p.keyBits +
    multiUserBirthdayTerm p.users p.encQueries p.maxBlocks p.blockBits

/-- Multi-user polynomial-MAC integrity usage-limit term for profile `p`. -/
@[expose]
noncomputable def cfrgIntegrityTerm (p : AEADUsageProfile) : ℝ :=
  ghashForgeryTerm p.verifyQueries p.maxBlocks p.tagBits

/-- `ctrBirthdayTerm` is nonnegative. -/
theorem ctrBirthdayTerm_nonneg (q ℓ n : ℕ) : 0 ≤ ctrBirthdayTerm q ℓ n := by
  unfold ctrBirthdayTerm
  positivity

/-- `multiUserBirthdayTerm` is nonnegative. -/
theorem multiUserBirthdayTerm_nonneg (u q ℓ n : ℕ) : 0 ≤ multiUserBirthdayTerm u q ℓ n := by
  unfold multiUserBirthdayTerm
  exact mul_nonneg (Nat.cast_nonneg _) (ctrBirthdayTerm_nonneg q ℓ n)

/-- `multiUserKeyCollisionTerm` is nonnegative. -/
theorem multiUserKeyCollisionTerm_nonneg (u k : ℕ) : 0 ≤ multiUserKeyCollisionTerm u k := by
  unfold multiUserKeyCollisionTerm
  positivity

/-- `ghashForgeryTerm` is nonnegative. -/
theorem ghashForgeryTerm_nonneg (v ℓ t : ℕ) : 0 ≤ ghashForgeryTerm v ℓ t := by
  unfold ghashForgeryTerm
  positivity

/-- `polyvalSivForgeryTerm` is nonnegative. -/
theorem polyvalSivForgeryTerm_nonneg (v ℓ t : ℕ) : 0 ≤ polyvalSivForgeryTerm v ℓ t := by
  unfold polyvalSivForgeryTerm
  positivity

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
  have huniv : {keys : Fin u → K | ¬ Function.Injective keys} = Set.univ := by
    ext keys
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro hinj
    have hle := Fintype.card_le_of_injective keys hinj
    rw [Fintype.card_fin] at hle
    omega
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
  let i0 : Fin u := ⟨0, by omega⟩
  let i1 : Fin u := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hpair : (Fintype.card K : ℝ≥0∞)⁻¹ =
      (PMF.uniformOfFintype (Fin u → K)).toOuterMeasure {keys | keys i0 = keys i1} := by
    rw [← Probability.PMF.eval_uniformOfFintype_pi_eq_pair hne, PMF.toOuterMeasure_apply,
      PMF.bind_apply]
    refine tsum_congr fun f => ?_
    by_cases h : f i0 = f i1 <;> simp [h, Set.indicator]
  have henn : (Fintype.card K : ℝ≥0∞)⁻¹ ≤
      (PMF.uniformOfFintype (Fin u → K)).toOuterMeasure {keys | ¬ Function.Injective keys} :=
    hpair.le.trans (MeasureTheory.measure_mono fun _ heq hinj => hne (hinj heq))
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
  have hhyb : (Game.advantage
        (ProbComp.eval (PRF.multiKeyRealExperiment (fun k => ⇑(P k)) A))
        (ProbComp.eval (PRF.multiKeyIdealExperiment A)) : ℝ) ≤
      ∑ j ∈ Finset.range u,
        (PRF.advantage (fun k => ⇑(P k)) (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ) := by
    exact_mod_cast PRF.multiKeyAdvantage_le_sum (fun k => ⇑(P k)) A
  have hterm : ∀ j ∈ Finset.range u,
      (PRF.advantage (fun k => ⇑(P k)) (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ) ≤
        (PRP.advantage P (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ) +
          (((Q.choose 2 : ℕ) : ℝ) / (Fintype.card D : ℝ)) := by
    intro j hj
    exact PRP.prfAdvantage_le_advantage_add P
      (PRF.isQueryBounded_multiKeyReduction_of_channel (fun k => ⇑(P k)) j
        (hQ ⟨j, Finset.mem_range.mp hj⟩))
  calc
    (Game.advantage
        (ProbComp.eval (PRF.multiKeyRealExperiment (fun k => ⇑(P k)) A))
        (ProbComp.eval (PRF.multiKeyIdealExperiment A)) : ℝ)
        ≤ ∑ j ∈ Finset.range u,
            ((PRP.advantage P (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ) +
              (((Q.choose 2 : ℕ) : ℝ) / (Fintype.card D : ℝ))) :=
          hhyb.trans (Finset.sum_le_sum hterm)
    _ = (∑ j ∈ Finset.range u,
          (PRP.advantage P (PRF.multiKeyReduction (fun k => ⇑(P k)) j A) : ℝ)) +
          (u : ℝ) * (((Q.choose 2 : ℕ) : ℝ) / (Fintype.card D : ℝ)) := by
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
  have hq : ∀ keys : Fin 1 → Unit,
      ProbOracleComp.runWith
        (muPersistentVerifyOracle
          (fun (_ : Fin 1 × Unit) (_ : Unit) => PMF.pure ((), ()))
          (fun (_ : Unit) (_ : Fin 1 × Unit) (_ : Unit) => true) keys)
        (ProbOracleComp.query
          (spec := MUVerifySpec 1 Unit Unit Unit) (Sum.inr ((0 : Fin 1), ())))
        ⟨(), false⟩ = PMF.pure (true, ⟨(), true⟩) := fun keys => by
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

private theorem runWith_map_const_of_invariant {Query σ α : Type} {spec : Query → Type}
    (oracle : (q : Query) → StateT σ PMF (spec q)) (inv : σ → Prop) (f : σ → Bool)
    (hstep : ∀ q s p, inv s → p ∈ (oracle q s).support → inv p.2)
    (hf : ∀ s, inv s → f s = true) (A : ProbOracleComp spec α) :
    ∀ s, inv s → (ProbOracleComp.runWith oracle A s).map (fun (_, s') => f s') = PMF.pure true := by
  induction A with
  | pure a =>
    intro s hs
    simp [runWith_norm, pmf_norm, hf s hs]
  | liftBind q cont ih =>
    intro s hs
    cases q with
    | inl m =>
      change (ProbOracleComp.runWith oracle (OracleComp.query (Sum.inl m) >>= cont) s).map
        (fun (_, s') => f s') = PMF.pure true
      rw [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query]
      simp only [OracleComp.sumHandler, PMF.map_bind, PMF.bind_map, Function.comp_def]
      drop_uniform with r
      exact ih r s hs
    | inr extq =>
      change (ProbOracleComp.runWith oracle (OracleComp.query (Sum.inr extq) >>= cont) s).map
        (fun (_, s') => f s') = PMF.pure true
      rw [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query]
      simp only [OracleComp.sumHandler, PMF.map_bind]
      refine (Probability.PMF.bind_congr_on_support (oracle extq s) _ (fun _ => PMF.pure true)
        fun p hp => ih p.1 p.2 (hstep extq s p hs hp)).trans ?_
      simp [pmf_norm]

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
  have hrealTrue (B : ProbOracleComp (MUVerifySpec u EncIn DecIn EncOut) α) (aux : σ) :
      (ProbOracleComp.runWith (muPersistentVerifyOracle encStep check keys) B ⟨aux, true⟩).map
        (fun (_, st) => st.forged) = PMF.pure true :=
    runWith_map_const_of_invariant (muPersistentVerifyOracle encStep check keys)
      (fun st => st.forged = true) MUVerifyState.forged
      (fun q st p hst hp => by
        cases q with
        | inl eq =>
          simp only [muPersistentVerifyOracle, PMF.mem_support_map_iff] at hp
          rcases hp with ⟨_, _, rfl⟩
          exact hst
        | inr dq =>
          simp only [muPersistentVerifyOracle, PMF.mem_support_pure_iff] at hp
          subst hp
          simp [hst])
      (fun _ h => h) B ⟨aux, true⟩ rfl
  have hshadowTrue (B : ProbOracleComp (MUVerifySpec u EncIn DecIn EncOut) α) (aux : σ)
      (log : List ((Fin u × DecIn) × σ)) (hl : log.any P = true) :
      (ProbOracleComp.runWith (muShadowVerifyOracle encStep) B (aux, log)).map
        (fun (_, _, l) => l.any P) = PMF.pure true :=
    runWith_map_const_of_invariant (muShadowVerifyOracle encStep)
      (fun s => s.2.any P = true) (fun s => s.2.any P)
      (fun q s p hs hp => by
        cases q with
        | inl eq =>
          simp only [muShadowVerifyOracle, PMF.mem_support_map_iff] at hp
          rcases hp with ⟨_, _, rfl⟩
          exact hs
        | inr dq =>
          simp only [muShadowVerifyOracle, PMF.mem_support_pure_iff] at hp
          subst hp
          simp [hs])
      (fun _ h => h) B (aux, log) hl
  suffices h : ∀ (aux : σ) (log : List ((Fin u × DecIn) × σ)), log.any P = false →
      (ProbOracleComp.runWith (muPersistentVerifyOracle encStep check keys) A ⟨aux, false⟩).map
          (fun (_, st) => st.forged) =
        (ProbOracleComp.runWith (muShadowVerifyOracle encStep) A (aux, log)).map
          (fun (_, _, l) => l.any P) from h initAux [] rfl
  induction A with
  | pure a =>
    intro aux log hlog
    simp [runWith_norm, pmf_norm, hlog]
  | liftBind q cont ih =>
    intro aux log hlog
    cases q with
    | inl m =>
      change (ProbOracleComp.runWith (muPersistentVerifyOracle encStep check keys)
          (OracleComp.query (Sum.inl m) >>= cont) ⟨aux, false⟩).map (fun (_, st) => st.forged) =
        (ProbOracleComp.runWith (muShadowVerifyOracle encStep)
          (OracleComp.query (Sum.inl m) >>= cont) (aux, log)).map (fun (_, _, l) => l.any P)
      rw [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
        ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query]
      simp only [OracleComp.sumHandler, PMF.map_bind, PMF.bind_map, Function.comp_def]
      exact congrArg (PMF.bind _) (funext fun r => ih r aux log hlog)
    | inr extq =>
      cases extq with
      | inl eq =>
        change (ProbOracleComp.runWith (muPersistentVerifyOracle encStep check keys)
            (OracleComp.query (Sum.inr (Sum.inl eq)) >>= cont) ⟨aux, false⟩).map
              (fun (_, st) => st.forged) =
          (ProbOracleComp.runWith (muShadowVerifyOracle encStep)
            (OracleComp.query (Sum.inr (Sum.inl eq)) >>= cont) (aux, log)).map
              (fun (_, _, l) => l.any P)
        rw [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
          ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query]
        simp only [OracleComp.sumHandler, muPersistentVerifyOracle, muShadowVerifyOracle,
          PMF.map_bind, PMF.bind_map, Function.comp_def]
        exact congrArg (PMF.bind _) (funext fun p => ih p.1 p.2 log hlog)
      | inr dq =>
        change (ProbOracleComp.runWith (muPersistentVerifyOracle encStep check keys)
            (OracleComp.query (Sum.inr (Sum.inr dq)) >>= cont) ⟨aux, false⟩).map
              (fun (_, st) => st.forged) =
          (ProbOracleComp.runWith (muShadowVerifyOracle encStep)
            (OracleComp.query (Sum.inr (Sum.inr dq)) >>= cont) (aux, log)).map
              (fun (_, _, l) => l.any P)
        rw [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query,
          ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query]
        simp only [OracleComp.sumHandler, muPersistentVerifyOracle, muShadowVerifyOracle,
          Bool.false_or, pmf_norm]
        cases hacc : check (keys dq.1) dq aux
        · exact ih false aux ((dq, aux) :: log) (by simp [P, hacc, hlog])
        · exact (hrealTrue (cont true) aux).trans
            (hshadowTrue (cont false) aux ((dq, aux) :: log) (by simp [P, hacc])).symm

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
    simp only [runWith_norm, pmf_norm, PMF.mem_support_pure_iff] at hmem
    subst hmem
    dsimp only
    omega
  | liftBind q cont n _ ih =>
    intro aux log res hmem
    cases q with
    | inl m =>
      have hcost : verifyQueryCost u EncIn DecIn (Sum.inl m) = 0 := rfl
      rw [hcost, Nat.add_zero]
      rw [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query] at hmem
      supp_cases hmem [OracleComp.sumHandler] with ⟨_, ⟨r, _, rfl⟩, hcont⟩
      exact ih r aux log res hcont
    | inr extq =>
      cases extq with
      | inl eq =>
        have hcost : verifyQueryCost u EncIn DecIn (Sum.inr (Sum.inl eq)) = 0 := rfl
        rw [hcost, Nat.add_zero]
        rw [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query] at hmem
        supp_cases hmem [OracleComp.sumHandler, muShadowVerifyOracle] with
          ⟨_, ⟨⟨out, aux'⟩, _, rfl⟩, hcont⟩
        exact ih out aux' log res hcont
      | inr dq =>
        have hcost : verifyQueryCost u EncIn DecIn (Sum.inr (Sum.inr dq)) = 1 := rfl
        rw [hcost]
        rw [ProbOracleComp.runWith, OracleComp.runWith_bind, OracleComp.runWith_query] at hmem
        simp only [OracleComp.sumHandler, muShadowVerifyOracle, PMF.pure_bind] at hmem
        have hlen := ih false aux ((dq, aux) :: log) res hmem
        simp only [List.length_cons] at hlen
        omega

private theorem map_any_check_uniform_le {u : ℕ} {Key DecIn σ : Type}
    [Fintype Key] [Nonempty Key] (check : Key → Fin u × DecIn → σ → Bool) {ε : ℝ≥0∞}
    (hcheck : ∀ dq aux,
      (PMF.uniformOfFintype Key).toOuterMeasure {k : Key | check k dq aux = true} ≤ ε)
    (log : List ((Fin u × DecIn) × σ)) :
    ((PMF.uniformOfFintype (Fin u → Key)).map
        fun keys => log.any fun ((i, dec), aux) => check (keys i) (i, dec) aux) true ≤
      (log.length : ℝ≥0∞) * ε := by
  have hmap (f : (Fin u → Key) → Bool) :
      ((PMF.uniformOfFintype (Fin u → Key)).map f) true =
        (PMF.uniformOfFintype (Fin u → Key)).toOuterMeasure {keys | f keys = true} := by
    rw [PMF.toOuterMeasure_apply, PMF.map_apply]
    refine tsum_congr fun keys => ?_
    cases hf : f keys <;> simp [hf, Set.indicator]
  rw [hmap]
  induction log with
  | nil => simp
  | cons hd tl ih =>
    have hsub : {keys : Fin u → Key |
        ((hd :: tl).any fun ((i, dec), aux) => check (keys i) (i, dec) aux) = true} ⊆
        {keys | check (keys hd.1.1) hd.1 hd.2 = true} ∪
          {keys | (tl.any fun ((i, dec), aux) => check (keys i) (i, dec) aux) = true} := by
      intro keys hmem
      simp only [Set.mem_ofPred_eq, List.any_cons, Bool.or_eq_true] at hmem
      exact hmem
    have hhd : (PMF.uniformOfFintype (Fin u → Key)).toOuterMeasure
          {keys : Fin u → Key | check (keys hd.1.1) hd.1 hd.2 = true} ≤ ε := by
      have hm := Probability.PMF.uniformOfFintype_pi_map_eval
        (π := fun _ : Fin u => Key) hd.1.1
      have heq : (PMF.uniformOfFintype (Fin u → Key)).toOuterMeasure
            {keys : Fin u → Key | check (keys hd.1.1) hd.1 hd.2 = true} =
          (PMF.uniformOfFintype Key).toOuterMeasure {k : Key | check k hd.1 hd.2 = true} := by
        rw [← hm, PMF.toOuterMeasure_map_apply]
        rfl
      rw [heq]
      exact hcheck hd.1 hd.2
    calc
      (PMF.uniformOfFintype (Fin u → Key)).toOuterMeasure
          {keys : Fin u → Key |
            ((hd :: tl).any fun ((i, dec), aux) => check (keys i) (i, dec) aux) = true}
          ≤ (PMF.uniformOfFintype (Fin u → Key)).toOuterMeasure
              {keys | check (keys hd.1.1) hd.1 hd.2 = true} +
            (PMF.uniformOfFintype (Fin u → Key)).toOuterMeasure
              {keys | (tl.any fun ((i, dec), aux) => check (keys i) (i, dec) aux) = true} :=
            (MeasureTheory.measure_mono hsub).trans (MeasureTheory.measure_union_le _ _)
      _ ≤ ε + (tl.length : ℝ≥0∞) * ε := add_le_add hhd ih
      _ = ((hd :: tl).length : ℝ≥0∞) * ε := by
            simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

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
    refine Probability.PMF.bind_apply_le_on_support _ fun res hmem => ?_
    have hlen : res.2.2.length ≤ v := by
      simpa only [List.length_nil, Nat.zero_add] using
        shadowVerifyLog_length_le encStep hA initAux [] res hmem
    have hstep := map_any_check_uniform_le check hcheck res.2.2
    exact (hstep.trans (mul_le_mul' (Nat.cast_le.mpr hlen) le_rfl))
  change (muPersistentVerifyExperiment encStep check initAux A true).toReal ≤ (v : ℝ) * ε.toReal
  ennreal_to_real using henn

/-! #### Concrete persistent `u`-user `GHASH` and RFC 8452 `POLYVAL`-SIV instantiations -/

/-- **OTP-masking equivalence for ideal-PRP GCM tags**: adding an independent uniform 128-bit
counter mask `E_{K_i}(J_0)` to `ghash128 h x` produces a uniform 128-bit tag independent of `h`.
This justifies sampling ideal encryption tags independently of the persistent `GHASH` keys
`H : Fin u → BitString 128` in `ghashMultiUserEncStep` for nonce-respecting queries. -/
theorem uniform_ghash_add_mask (h : BitString 128) (x : List (BitString 128)) :
    (PMF.uniformOfFintype (BitString 128)).map (fun mask => ghash128 h x + mask) =
      PMF.uniformOfFintype (BitString 128) := by
  relabel_uniform (Equiv.addLeft (ghash128 h x))

/-- Persistent `u`-user nonce-respecting GCM encryption log transition (after PRP-to-PRF
idealization of the counter pads, justified by `uniform_ghash_add_mask`): on encryption query
`(i, (nonce, ad, ct))` where `(i, nonce)` has not yet been encrypted by user `i` and `(ad, ct)`
respects GCM length limits (`< 2^64` bits and `≤ ℓ + 1` `gcmHashInput` blocks), samples a uniform
ideal OTP-masked 128-bit tag, logs `(i, nonce, ad, ct, tag)`, and returns `some tag`. -/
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

/-- Persistent `u`-user `ghash128` verification predicate under user `i`'s persistent hash key
`h : BitString 128`: looks up user `i`'s logged encryption entry `(nonce, ad, ct, tag)` for the
queried nonce and accepts iff `(ad', ct') ≠ (ad, ct)` (within GCM length bounds) satisfies the
exact polynomial-MAC forgery equation
`ghash128 h (gcmHashInput ad' ct') - ghash128 h (gcmHashInput ad ct) = tag' - tag`. -/
@[expose]
noncomputable def ghashMultiUserCheck {u : ℕ} {N : Type} [DecidableEq N] (ℓ : ℕ)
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

/-- **Persistent-key multi-user `ghash128` `v`-attempt forgery bound
(`draft-irtf-cfrg-aead-limits`)**: with `u` users drawing persistent uniform 128-bit `GHASH` keys
`H : Fin u → BitString 128` **once** at game start and coupled to the nonce-respecting encryption
oracle `ghashMultiUserEncStep ℓ`, any adaptive adversary making arbitrarily many encryption queries
and at most `v` verification queries across all `u` users forges against a logged per-user nonce
with probability at most `ghashForgeryTerm v ℓ 128 = v * (ℓ + 1) / 2^128` (independent of `u` and
`q`). -/
theorem succProbability_muGhashVerify_le {u ℓ v : ℕ} {N α : Type} [DecidableEq N]
    {A : ProbOracleComp
      (MUVerifySpec u (N × List Bool × List Bool)
        (N × List Bool × List Bool × BitString 128) (Option (BitString 128))) α}
    (hA : IsVerifyQueryBounded A v) :
    (Game.succProbability
        (muPersistentVerifyExperiment (ghashMultiUserEncStep (u := u) (N := N) ℓ)
          (ghashMultiUserCheck (u := u) (N := N) ℓ) [] A) : ℝ) ≤
      ghashForgeryTerm v ℓ 128 := by
  have hε : (((ℓ + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128).toReal = ((ℓ + 1 : ℕ) : ℝ) / (2 : ℝ) ^ 128 := by
    ennreal_to_real
  rw [ghashForgeryTerm, ← hε]
  refine succProbability_muPersistentVerify_le_mul_v
    (ghashMultiUserEncStep (u := u) (N := N) ℓ) (ghashMultiUserCheck (u := u) (N := N) ℓ) []
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity))
    (fun ⟨i, nonce, ad', ct', tag'⟩ log => ?_) hA
  simp only [ghashMultiUserCheck]
  cases log.find? fun (j, n, _, _, _) => decide (j = i ∧ n = nonce) with
  | none => simp
  | some e =>
    rcases e with ⟨_, _, ad, ct, tag⟩
    by_cases hcond : (ad', ct') ≠ (ad, ct) ∧
        ad'.length < 2 ^ 64 ∧ ct'.length < 2 ^ 64 ∧
        ad.length < 2 ^ 64 ∧ ct.length < 2 ^ 64 ∧
        (gcmHashInput ad' ct').length ≤ ℓ + 1 ∧ (gcmHashInput ad ct).length ≤ ℓ + 1
    · rcases hcond with ⟨hne, ha', hc', ha, hc, hlen', hlen⟩
      let adOf : Bool → List Bool := fun b => if b then ad else ad'
      let ctOf : Bool → List Bool := fun b => if b then ct else ct'
      have hduf := isDeltaUniversalHash_ghash128_gcmHashInput (ℓ := ℓ + 1) (X := Bool) adOf ctOf
        (fun b₁ b₂ h1 h2 => by
          cases b₁ <;> cases b₂
          · rfl
          · exact (hne (Prod.ext h1 h2)).elim
          · exact (hne (Prod.ext h1.symm h2.symm)).elim
          · rfl)
        (fun b => by cases b <;> simpa [adOf])
        (fun b => by cases b <;> simpa [ctOf])
        (fun b => by cases b <;> simpa [adOf, ctOf])
      refine (MeasureTheory.measure_mono fun h hh => ?_).trans
        (by simpa [adOf, ctOf] using hduf false true (by decide) (tag' - tag))
      simpa only [Set.mem_ofPred_eq, decide_eq_true_eq] using (of_decide_eq_true hh).2.2.2.2.2.2.2
    · have hempty : {h : BitString 128 |
          decide ((ad', ct') ≠ (ad, ct) ∧
            ad'.length < 2 ^ 64 ∧ ct'.length < 2 ^ 64 ∧
            ad.length < 2 ^ 64 ∧ ct.length < 2 ^ 64 ∧
            (gcmHashInput ad' ct').length ≤ ℓ + 1 ∧
            (gcmHashInput ad ct).length ≤ ℓ + 1 ∧
            ghash128 h (gcmHashInput ad' ct') - ghash128 h (gcmHashInput ad ct) = tag' - tag) =
            true} = ∅ := by
        ext h
        simp only [Set.mem_ofPred_eq, decide_eq_true_eq, Set.mem_empty_iff_false, iff_false]
        intro hc
        exact hcond ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.1⟩
      rw [hempty]
      simp

/-- Persistent `u`-user nonce-respecting RFC 8452 `POLYVAL`-SIV encryption log transition:
on encryption query `(i, (nonce, ad, pt))` where `(i, nonce)` has not yet been encrypted by user
`i` and `(ad, pt)` respects RFC 8452 length limits (`< 2^61` bytes and `≤ ℓ + 1` `gcmSivHashBlocks`
blocks), samples an ideal uniform 16-byte tag, logs `(i, nonce, ad, pt)`, and returns `some tag`. -/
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

/-- Persistent `u`-user RFC 8452 `POLYVAL`-SIV verification predicate under user `i`'s persistent
`POLYVAL` key `h : FixedBytes 16`: looks up user `i`'s logged `(ad, pt)` entry for `nonce` and
accepts iff `(ad', pt') ≠ (ad, pt)` (within RFC 8452 length bounds) collides in
`gcmSivTagInput h nonce`. -/
@[expose]
def polyvalSivMultiUserCheck {u : ℕ} (ℓ : ℕ) (h : FixedBytes 16) :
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

/-- **Persistent-key multi-user RFC 8452 `POLYVAL`-SIV `v`-attempt tag-input collision bound**:
with `u` users drawing persistent uniform 128-bit `POLYVAL` keys `H : Fin u → FixedBytes 16`
**once** at game start and coupled to `polyvalSivMultiUserEncStep ℓ`, any adaptive adversary making
arbitrarily many encryption queries and at most `v` verification queries across all `u` users
causes a `gcmSivTagInput` collision against a logged per-user nonce with probability at most
`polyvalSivForgeryTerm v ℓ 128 = v * (2 * (ℓ + 1)) / 2^128` (independent of `u` and `q`). -/
theorem succProbability_muPolyvalSivVerify_le {u ℓ v : ℕ} {α : Type}
    {A : ProbOracleComp
      (MUVerifySpec u (FixedBytes 12 × List Byte × List Byte)
        (FixedBytes 12 × List Byte × List Byte) (Option (FixedBytes 16))) α}
    (hA : IsVerifyQueryBounded A v) :
    (Game.succProbability
        (muPersistentVerifyExperiment (polyvalSivMultiUserEncStep (u := u) ℓ)
          (polyvalSivMultiUserCheck (u := u) ℓ) [] A) : ℝ) ≤
      polyvalSivForgeryTerm v ℓ 128 := by
  have hε : (2 * (((ℓ + 1 : ℕ) : ℝ≥0∞) / 2 ^ 128)).toReal =
      ((2 * (ℓ + 1) : ℕ) : ℝ) / (2 : ℝ) ^ 128 := by
    ennreal_to_real
    push_cast
    ring
  rw [polyvalSivForgeryTerm, ← hε]
  refine succProbability_muPersistentVerify_le_mul_v
    (polyvalSivMultiUserEncStep (u := u) ℓ) (polyvalSivMultiUserCheck (u := u) ℓ) []
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)))
    (fun ⟨i, nonce, ad', pt'⟩ log => ?_) hA
  simp only [polyvalSivMultiUserCheck]
  cases log.find? fun (j, n, _, _) => decide (j = i ∧ n = nonce) with
  | none => simp
  | some e =>
    rcases e with ⟨_, _, ad, pt⟩
    by_cases hcond : (ad', pt') ≠ (ad, pt) ∧
        ad'.length < 2 ^ 61 ∧ pt'.length < 2 ^ 61 ∧
        ad.length < 2 ^ 61 ∧ pt.length < 2 ^ 61 ∧
        (gcmSivHashBlocks ad' pt').length ≤ ℓ + 1 ∧ (gcmSivHashBlocks ad pt).length ≤ ℓ + 1
    · rcases hcond with ⟨hne, ha', hp', ha, hp, hlen', hlen⟩
      refine (MeasureTheory.measure_mono fun h hh => ?_).trans
        (prob_gcmSivTagInput_collision_le (ℓ := ℓ + 1) nonce hne ha' hp' ha hp hlen' hlen)
      simpa only [Set.mem_ofPred_eq, decide_eq_true_eq] using (of_decide_eq_true hh).2.2.2.2.2.2.2
    · have hempty : {h : FixedBytes 16 |
          decide ((ad', pt') ≠ (ad, pt) ∧
            ad'.length < 2 ^ 61 ∧ pt'.length < 2 ^ 61 ∧
            ad.length < 2 ^ 61 ∧ pt.length < 2 ^ 61 ∧
            (gcmSivHashBlocks ad' pt').length ≤ ℓ + 1 ∧
            (gcmSivHashBlocks ad pt).length ≤ ℓ + 1 ∧
            gcmSivTagInput h nonce ad' pt' = gcmSivTagInput h nonce ad pt) = true} = ∅ := by
        ext h
        simp only [Set.mem_ofPred_eq, decide_eq_true_eq, Set.mem_empty_iff_false, iff_false]
        intro hc
        exact hcond ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.1⟩
      rw [hempty]
      simp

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
  simp only [nonceIntCtxtForgeSpec, ProbComp.eval_map, PMF.mem_support_map_iff] at hkp
  rcases hkp with ⟨k, hk, rfl⟩
  simp only [nonceIntCtxtForgeSpec] at hout
  cases hdec : decodeEncQuery payload with
  | none =>
    simp only [hdec, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
    subst hout
    exact Nat.zero_le _
  | some q =>
    simp only [hdec] at hout
    split_ifs at hout with hok
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout
      have hpw : encEncQuery encBits encBits encBits q = payload :=
        (decodeEncQuery_eq_some_iff payload q).mp hdec
      simp only [Bool.and_eq_true] at hok
      rw [← hpw]
      simpa only [encSilentOption_some, List.length_cons, encBits_apply] using
        hreply k hk q hok.1 hok.2
    · simp only [ProbComp.eval_pure, PMF.mem_support_pure_iff] at hout
      subst hout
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
  have hkg : IsPPTOn encUnary (encProd encBits encBits)
      (nonceIntCtxtForgeSpec E sampleKey validMsg validNonce).keyGen :=
    hkeyGen.map (by realize_ppt)
  have hstep : IsPPTOn encMUForgeOracleInput encBits
      (fun p => Prod.fst <$>
        (nonceIntCtxtForgeSpec E sampleKey validMsg validNonce).oracleStep p.1 p.2.1 p.2.2) := by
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
      have harg : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool =>
            (p.1, ((p.2.1, undelimit p.2.2),
              (undelimit (dropDelimited p.2.2), dropDelimited (dropDelimited p.2.2)))))
          encMUForgeOracleInput
          (encProd encUnary (encProd (encProd encBits encBits) (encProd encBits encBits))) := by
        realize_ppt [encMUForgeOracleInput]
      have hct : ComputableInPolyTime
          (fun p : ℕ × List Bool × List Bool =>
            (E p.1).encrypt p.2.1 (undelimit p.2.2) (undelimit (dropDelimited p.2.2))
              (dropDelimited (dropDelimited p.2.2)))
          encMUForgeOracleInput encBits :=
        hEnc.comp harg
      realize_ppt [stepFn, encMUForgeOracleInput]
    refine hdet.isPPTOn.congr fun ⟨n, k, word⟩ => ?_
    simp only [nonceIntCtxtForgeSpec, decodeEncQuery_eq_ite, stepFn]
    split_ifs with h1 h2
    · simp only [Bool.and_eq_true] at h2
      simp [h2, ProbComp.eval_pure, encSilentOption_some, encBits_apply]
    · simp only [Bool.and_eq_true] at h2
      simp [h2, ProbComp.eval_pure, encSilentOption_none]
    · simp [ProbComp.eval_pure]
  exact MUForgeSpec.isOraclePPT_muForgeToSingle
    (nonceIntCtxtForgeSpec E sampleKey validMsg validNonce) none
    husers hsampleSlot hkg hstep hreplyBound hA

end MultiUserVerifyIntegrity

/-! ### 5. Concrete CFRG safety regimes & defensive limit-violation saturation theorems -/

section ConcreteRegimesAndLimits

/-- **Concrete single-user CFRG AES-GCM confidentiality safety regime**: at `n = 128` block bits,
`q = 2^32` encryptions of `ℓ = 2^16` blocks (`2^48` total blocks), the CTR/PRP birthday bound is
strictly below `2^{-32}`. -/
theorem cfrg_aes128_singleUser_safe :
    ctrBirthdayTerm (2 ^ 32) (2 ^ 16) 128 < 1 / (2 : ℝ) ^ 32 := by
  unfold ctrBirthdayTerm
  have hmul : (2 ^ 32 * 2 ^ 16 : ℕ) = 2 ^ 48 := by norm_num
  rw [hmul, Nat.choose_two_right]
  norm_num

/-- **Concrete multi-user CFRG AES-256-GCM deployment regime**: with `u = 2^20` users, `q = 2^20`
encryptions per user of `ℓ = 2^12` blocks (`2^32` blocks/user), `v = 2^32` total forgery attempts,
`k = 256` key bits, and `n = t = 128` block/tag bits:
* multi-user confidentiality usage-limit term is strictly below `2^{-43}`, and
* multi-user integrity usage-limit term is strictly below `2^{-79}`. -/
theorem cfrg_aes256_multiUser_safe :
    let p : AEADUsageProfile :=
      { users := 2 ^ 20, encQueries := 2 ^ 20, maxBlocks := 2 ^ 12, verifyQueries := 2 ^ 32,
        keyBits := 256, blockBits := 128, tagBits := 128 }
    cfrgConfidentialityTerm p < 1 / (2 : ℝ) ^ 43 ∧
      cfrgIntegrityTerm p < 1 / (2 : ℝ) ^ 79 := by
  dsimp only [cfrgConfidentialityTerm, cfrgIntegrityTerm, multiUserKeyCollisionTerm,
    multiUserBirthdayTerm, ctrBirthdayTerm, ghashForgeryTerm]
  constructor
  · have hmul : (2 ^ 20 * 2 ^ 12 : ℕ) = 2 ^ 32 := by norm_num
    rw [hmul, Nat.choose_two_right, Nat.choose_two_right]
    norm_num
  · norm_num

private theorem choose_two_ge_half_pow {m k : ℕ} (hk : Even k) (hm : 2 ^ (k / 2) + 1 ≤ m) :
    (1 / 2 : ℝ) ≤ ((m.choose 2 : ℕ) : ℝ) / (2 : ℝ) ^ k := by
  rcases hk with ⟨r, rfl⟩
  have hhalf : (r + r) / 2 = r := by omega
  rw [hhalf] at hm
  have hnat : 2 ^ (r + r) ≤ 2 * m.choose 2 := by
    rw [Nat.choose_two_right]
    have hmul2 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
      Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    rw [hmul2, Nat.pow_add]
    exact Nat.mul_le_mul (by omega) (by omega)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (r + r) := by positivity
  rw [div_le_div_iff₀ (by norm_num) hpos]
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

/-- **Defensive short-tag warning (`draft-irtf-cfrg-aead-limits`)**: truncating an AEAD tag to
`32` bits saturates the `GHASH` forgery bound (`≥ 1`) after only `v = 2^24` verification attempts
on `ℓ = 2^8`-block ciphertexts. -/
theorem shortTag32_forgery_saturation :
    (1 : ℝ) ≤ ghashForgeryTerm (2 ^ 24) (2 ^ 8) 32 :=
  ghashForgeryTerm_ge_one_of_limit_exceeded (by norm_num)

end ConcreteRegimesAndLimits

end Cslib.Crypto.Protocols.AEAD.Committing
