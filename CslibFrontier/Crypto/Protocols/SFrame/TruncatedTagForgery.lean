/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Forgery.VerificationQueries
public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Crypto.Primitives.PRF.Finite
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
public import CslibFrontier.Languages.Probabilistic.Vector
public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.RandomOracle.Probabilistic
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.ENNRealToNNReal
import CslibFrontier.Tactic.GameHop
import CslibFrontier.Tactic.GameHop.HybridStep
import CslibFrontier.Tactic.PMFSwap
import CslibFrontier.Tactic.UniformRelabel

/-!
# Multi-User Truncated-Tag Forgery Security for RFC 9605 SFrame (`mu-INT-CTXT`)

This module formalizes multi-user ciphertext integrity (`mu-INT-CTXT`) for RFC 9605 SFrame
Encrypt-then-MAC cipher suites with `τ`-bit truncated authentication tags (Section 4.5.1, profiles
`0x0001` / `τ = 80`, `0x0002` / `τ = 64`, `0x0003` / `τ = 32`, and Section 7.5).

## Security model and scope

* **Multi-user SFrame EtM challenger (`muTruncTagGame`):** Models `u` independent SFrame senders
  (`Fin u`), each holding an independent uniform base key `base_key_i` from which a per-user
  pseudorandom key `prk_i = extract base_key_i extractLabel`, encryption key `enc_key_i`,
  authentication key `auth_key_i`, and salt `salt_i` are derived via `expand prk_i` at distinct
  domain-separated labels `keyLabel i ≠ saltLabel i`. The adversary interleaves adaptive encryption
  queries `(user, ctr, aad, pt)` (receiving `(ct, tag)` with `τ`-bit truncated tag) and
  verification queries `(user, ctr, aad, ct, tag)`, winning iff any fresh verification query not
  previously returned by the encryption oracle passes tag verification.
* **Tight `q_v / 2 ^ τ` forgery term (no `u` factor on the guessing term):** After replacing the
  `u` users' `extract`, `expand`, and `fullMac` instances by independent uniform functions, `u`
  independent random functions `AuthIn → BitVec fullBits` truncated to `τ ≤ fullBits` bits collapse
  via `Equiv.curry` and `uniformOfFintype_map_truncate_fn` to a single uniform random function
  `(Fin u × AuthIn) → BitVec τ`. When `(ctr, aad, ct) ↦ authInput (deriveNonce salt ctr) aad ct` is
  injective (established for RFC 9605 Section 4.5.1 in `Spec.lean` via `deriveNonce_injective` and
  `ctrHmacAuthData_injective`), `succProbability_vqForgeExperiment_prf_le` bounds the final game by
  `q_v / 2 ^ τ`, matching RFC 9605 Section 7.5.
* **Fair-coin sampler parameterization:** Every explicit reduction (`muTruncTagToExtract`,
  `muTruncTagToExpand`, `muTruncTagToMAC`) takes explicit `ProbComp` key/tag samplers rather than
  hardcoding `ProbComp.uniform`, enabling direct strict oracle-PPT certificates in
  `CslibFrontier.Crypto.Protocols.SFrame.PolyTime.Forgery`.

## Main definitions

* `Cslib.Crypto.Protocols.SFrame.SFrameEtMScheme`: abstract finite-type RFC 9605 Encrypt-then-MAC
  truncated-tag SFrame scheme (HKDF extract/expand, salt-XOR nonce, encryption, AAD framing,
  `fullBits`-bit MAC truncated to `τ` bits).
* `Cslib.Crypto.Protocols.SFrame.MuEncQuery`, `Cslib.Crypto.Protocols.SFrame.MuVerQuery`,
  `Cslib.Crypto.Protocols.SFrame.muTruncTagSpec`, `Cslib.Crypto.Protocols.SFrame.MuTruncTagState`,
  `Cslib.Crypto.Protocols.SFrame.muTruncTagGame`: multi-user `mu-INT-CTXT` oracle interface and
  game.
* `Cslib.Crypto.Protocols.SFrame.IsMuEncQueryBounded`,
  `Cslib.Crypto.Protocols.SFrame.IsMuVerQueryBounded`: separate encryption and verification query
  budgets.
* `Cslib.Crypto.Protocols.SFrame.muTruncTagToExtract`,
  `Cslib.Crypto.Protocols.SFrame.muTruncTagToExpand`,
  `Cslib.Crypto.Protocols.SFrame.muTruncTagToMAC`: explicit per-user hybrid PRF reductions.

## Main results

* `Cslib.Crypto.Protocols.SFrame.isQueryBounded_muTruncTagToExtract`,
  `Cslib.Crypto.Protocols.SFrame.isQueryBounded_muTruncTagToExpand`,
  `Cslib.Crypto.Protocols.SFrame.isQueryBounded_muTruncTagToMAC`: exact query bounds (`1`, `2`, and
  `q_e + q_v`).
* `Cslib.Crypto.Protocols.SFrame.succProbability_muTruncTagGame_le`: concrete multi-user
  truncated-tag forgery upper bound scaling as
  `∑ j, Adv_Extract + ∑ j, Adv_Expand + ∑ j, Adv_MAC + q_v / 2 ^ τ`.
* `Cslib.Crypto.Protocols.SFrame.succProbability_muTruncTagGame_rfc9605_profile`: explicit
  specializations for RFC 9605 tag lengths `τ ∈ {32, 64, 80}` (`fullBits = 256`).

## References

* E. Omara, J. Uberti, S. G. Murillo, R. Barnes, and Y. Fablet, *Secure Frame (SFrame):
  Lightweight Authenticated Encryption for Real-Time Media*, IETF RFC 9605, August 2024, Sections
  4.4, 4.5.1, and 7.5 (primary text verified).
* [D. Boneh and V. Shoup, *A Graduate Course in Applied Cryptography*,
  Version 0.6][BonehShoup2023], Sections 4.4 and 6.2 (Attack Game 6.2 and Exercise 6.2).
-/

public section

namespace Cslib.Crypto.Protocols.SFrame

open Cslib.Crypto Cslib.Probability
open scoped ENNReal NNReal

/-! ## 1. Uniform Truncation and Shared Hybrid Helpers -/

private def bitVecTruncSplitEquiv {fullBits τ : ℕ} (hτ : τ ≤ fullBits) :
    BitVec fullBits ≃ BitVec (fullBits - τ) × BitVec τ where
  toFun x := ((x >>> τ).truncate (fullBits - τ), x.truncate τ)
  invFun p := (p.1 ++ p.2).cast (by omega)
  left_inv x := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.truncate,
      BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
    by_cases hit : i < τ
    · simp [hit]
    · have hsub : i - τ < fullBits - τ := by omega
      have hadd : τ + (i - τ) = i := by omega
      simp [hit, hsub, hadd]
  right_inv p := by
    rcases p with ⟨hiPart, loPart⟩
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_cast, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
      have hge : ¬ τ + i < τ := by omega
      have hsub : τ + i - τ = i := by omega
      simp [hge, hsub]
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_cast,
        BitVec.getLsbD_append, hi, decide_true, Bool.true_and, ↓reduceIte]

private theorem uniformOfFintype_map_truncate_fn {D : Type} [Fintype D] [DecidableEq D]
    {fullBits τ : ℕ} (hτ : τ ≤ fullBits) :
    (PMF.uniformOfFintype (D → BitVec fullBits)).map (fun f d => (f d).truncate τ) =
      PMF.uniformOfFintype (D → BitVec τ) := by
  let splitFn : (D → BitVec fullBits) ≃ (D → BitVec (fullBits - τ)) × (D → BitVec τ) :=
    (Equiv.arrowCongr (Equiv.refl D) (bitVecTruncSplitEquiv hτ)).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  rw [← PMF.uniformOfFintype_prod_map_snd (α := D → BitVec (fullBits - τ)) (β := D → BitVec τ)]
  relabel_uniform splitFn with f

/-! ## 2. Multi-User SFrame Encrypt-then-MAC Truncated-Tag Game (`mu-INT-CTXT`) -/

/-- Abstract finite-type RFC 9605 Encrypt-then-MAC SFrame scheme with `u` users, `fullBits`-bit
underlying MAC, and `τ`-bit truncated authentication tag. -/
structure SFrameEtMScheme (u fullBits τ : ℕ)
    (BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey Salt CTR Nonce AAD PT CT
      AuthIn : Type) where
  /-- Key-extraction step `HKDF-Extract` keyed by `base_key` on domain input `extractLabel`. -/
  extract : BaseKey → ExtractLabel → PRK
  /-- Public extraction input (RFC 9605 Section 4.4.2 uses empty salt `""` in `base_key`-keyed
  Dual-PRF `HKDF-Extract`). -/
  extractLabel : ExtractLabel
  /-- Key-expansion step `HKDF-Expand` keyed by `prk` on domain-separated labels. -/
  expand : PRK → ExpandLabel → KeyOut
  /-- Per-user key-derivation label (RFC 9605 Section 4.4.2 `"SFrame 1.0 Secret key ..."`). -/
  keyLabel : Fin u → ExpandLabel
  /-- Per-user salt-derivation label (RFC 9605 Section 4.4.2 `"SFrame 1.0 Secret salt ..."`). -/
  saltLabel : Fin u → ExpandLabel
  /-- Split expanded key material into `(enc_key, auth_key)` (RFC 9605 Section 4.5.1). -/
  splitKey : KeyOut → EncKey × AuthKey
  /-- Extract `Nn`-byte salt from expanded salt material. -/
  toSalt : KeyOut → Salt
  /-- Salt-XOR counter nonce derivation `salt ⊕ I2OSP(ctr, Nn)` (RFC 9605 Section 4.4.1). -/
  deriveNonce : Salt → CTR → Nonce
  /-- Deterministic symmetric encryption (e.g. `AES-128-CTR`). -/
  enc : EncKey → Nonce → PT → CT
  /-- Authenticated-data framing (RFC 9605 Section 4.5.1 `ctrHmacAuthData`). -/
  authInput : Nonce → AAD → CT → AuthIn
  /-- Full-width keyed MAC (e.g. `HMAC-SHA-256`, `fullBits = 256`). -/
  fullMac : AuthKey → AuthIn → BitVec fullBits

/-- Multi-user SFrame encryption query `(user, ctr, aad, pt)`. -/
structure MuEncQuery (u : ℕ) (CTR AAD PT : Type) where
  /-- Target sender / key slot `i : Fin u`. -/
  user : Fin u
  /-- Frame counter `CTR`. -/
  ctr : CTR
  /-- Framed associated data (`header || metadata`). -/
  aad : AAD
  /-- Plaintext frame payload. -/
  pt : PT
  deriving DecidableEq

/-- Multi-user SFrame verification query `(user, ctr, aad, ct, tag)` with `τ`-bit truncated tag. -/
structure MuVerQuery (u : ℕ) (CTR AAD CT : Type) (τ : ℕ) where
  /-- Target sender / key slot `i : Fin u`. -/
  user : Fin u
  /-- Frame counter `CTR`. -/
  ctr : CTR
  /-- Framed associated data (`header || metadata`). -/
  aad : AAD
  /-- Encrypted inner payload. -/
  ct : CT
  /-- Candidate `τ`-bit truncated authentication tag. -/
  tag : BitVec τ
  deriving DecidableEq

/-- Two-channel oracle specification for multi-user SFrame truncated-tag forgery:
* `Sum.inl`: encrypt `(user, ctr, aad, pt)` → `(ct, tag)`.
* `Sum.inr`: verify `(user, ctr, aad, ct, tag)` → `Bool`. -/
abbrev muTruncTagSpec (u : ℕ) (CTR AAD PT CT : Type) (τ : ℕ) :
    OracleSpec (MuEncQuery u CTR AAD PT ⊕ MuVerQuery u CTR AAD CT τ) :=
  Sum.elim (fun _ => CT × BitVec τ) (fun _ => Bool)

/-- Multi-user truncated-tag forgery adversary type. -/
abbrev MuTruncTagAdversary (u : ℕ) (CTR AAD PT CT : Type) (τ : ℕ) : Type :=
  ProbOracleComp (muTruncTagSpec u CTR AAD PT CT τ) Unit

/-- Pathwise bound on encryption queries issued by a `mu-INT-CTXT` adversary. -/
abbrev IsMuEncQueryBounded {u τ : ℕ} {CTR AAD PT CT : Type}
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) (q_e : ℕ) : Prop :=
  OracleComp.IsCostBounded
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0))) A q_e

/-- Pathwise bound on verification queries issued by a `mu-INT-CTXT` adversary. -/
abbrev IsMuVerQueryBounded {u τ : ℕ} {CTR AAD PT CT : Type}
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) (q_v : ℕ) : Prop :=
  OracleComp.IsCostBounded
    (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (fun _ => 1))) A q_v

/-- Challenger state for `muTruncTagGame`: transcript of honestly generated frames and latched
forgery win flag. -/
structure MuTruncTagState (u : ℕ) (CTR AAD CT : Type) (τ : ℕ) where
  /-- Honestly encrypted `(user, ctr, aad, ct, tag)` frames. -/
  log : List (MuVerQuery u CTR AAD CT τ)
  /-- `true` once any fresh verification query passes truncated-tag verification. -/
  won : Bool
  deriving DecidableEq

section GameAndReductions

variable {u fullBits τ : ℕ}
variable {BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey Salt CTR Nonce AAD PT CT
  AuthIn : Type}

/-- Stateful multi-user SFrame truncated-tag challenger oracle parameterized by per-user encryption
keys, salts, and `τ`-bit tag functions `tagFn`. -/
@[expose] def muTruncTagOracleWith [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt) (tagFn : Fin u → AuthIn → BitVec τ)
    (q : MuEncQuery u CTR AAD PT ⊕ MuVerQuery u CTR AAD CT τ) :
    StateT (MuTruncTagState u CTR AAD CT τ) ProbComp (muTruncTagSpec u CTR AAD PT CT τ q)
  | st =>
    match q with
    | Sum.inl eq =>
      let nonce := S.deriveNonce (salts eq.user) eq.ctr
      let ct := S.enc (encKeys eq.user) nonce eq.pt
      let tag := tagFn eq.user (S.authInput nonce eq.aad ct)
      pure ((ct, tag), ⟨⟨eq.user, eq.ctr, eq.aad, ct, tag⟩ :: st.log, st.won⟩)
    | Sum.inr vq =>
      let nonce := S.deriveNonce (salts vq.user) vq.ctr
      let valid := decide (tagFn vq.user (S.authInput nonce vq.aad vq.ct) = vq.tag)
      let fresh := decide (vq ∉ st.log)
      pure (valid, ⟨st.log, st.won || (valid && fresh)⟩)

/-- Run a `mu-INT-CTXT` adversary against fixed `(encKeys, salts, tagFn)` and return `st.won`. -/
@[expose] def muTruncTagRunWith [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt) (tagFn : Fin u → AuthIn → BitVec τ)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) : ProbComp Bool := do
  let (_, st) ← (A.runState (muTruncTagOracleWith S encKeys salts tagFn)).run ⟨[], false⟩
  return st.won

/-- Derive `(encKeys, authKeys, salts)` from per-user pseudorandom keys `prks` using `S.expand`. -/
@[expose] def deriveEtMKeysFromPRKs
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (prks : Fin u → PRK) : (Fin u → EncKey) × (Fin u → AuthKey) × (Fin u → Salt) :=
  (fun i => (S.splitKey (S.expand (prks i) (S.keyLabel i))).1,
   fun i => (S.splitKey (S.expand (prks i) (S.keyLabel i))).2,
   fun i => S.toSalt (S.expand (prks i) (S.saltLabel i)))

/-- **Multi-user RFC 9605 SFrame truncated-tag forgery experiment (`mu-INT-CTXT`)**:
samples `u` independent base keys via `sampleBaseKey`, derives each user's `(encKey, authKey, salt)`
through `S.extract` and `S.expand`, and runs `A` with adaptive encryption and `τ`-bit truncated-tag
verification oracles. -/
@[expose] def muTruncTagGame [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleBaseKey : ProbComp BaseKey)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) : ProbComp Bool := do
  let baseKeys ← OracleComp.replicateFin u sampleBaseKey
  let prks : Fin u → PRK := fun i => S.extract (baseKeys i) S.extractLabel
  let (encKeys, authKeys, salts) := deriveEtMKeysFromPRKs S prks
  muTruncTagRunWith S encKeys salts (fun i x => (S.fullMac (authKeys i) x).truncate τ) A

/-! ## 3. Explicit Fair-Coin-Compatible Hybrid PRF Reductions -/

/-- **Hop 1 reduction (`Extract` PRF)**: replaces user `j`'s `S.extract (baseKeys j) S.extractLabel`
with a single external `Extract` PRF query (`1` query total), using uniform `samplePRK` for users
`< j` and real `S.extract` for users `> j`. -/
@[expose] def muTruncTagToExtract [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleBaseKey : ProbComp BaseKey) (samplePRK : ProbComp PRK) (j : Fin u)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbOracleComp (fun _ : ExtractLabel => PRK) Bool := do
  let baseKeys ← ProbOracleComp.sample (OracleComp.replicateFin u sampleBaseKey)
  let prks ← ProbOracleComp.sample (OracleComp.replicateFin u samplePRK)
  let prkJ ← ProbOracleComp.query (spec := fun _ : ExtractLabel => PRK) S.extractLabel
  let effPRKs : Fin u → PRK := fun i =>
    if i.val < j.val then prks i
    else if i = j then prkJ
    else S.extract (baseKeys i) S.extractLabel
  let (encKeys, authKeys, salts) := deriveEtMKeysFromPRKs S effPRKs
  ProbOracleComp.sample
    (muTruncTagRunWith S encKeys salts (fun i x => (S.fullMac (authKeys i) x).truncate τ) A)

/-- `muTruncTagToExtract` makes at most `1` external `Extract` PRF query. -/
theorem isQueryBounded_muTruncTagToExtract [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleBaseKey : ProbComp BaseKey) (samplePRK : ProbComp PRK) (j : Fin u)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    (muTruncTagToExtract S sampleBaseKey samplePRK j A).IsQueryBounded 1 := by
  unfold muTruncTagToExtract
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query S.extractLabel)
        fun _ => ProbOracleComp.IsQueryBounded.sample _).mono (by omega)

/-- **Hop 2 reduction (`Expand` PRF)**: replaces user `j`'s two `S.expand` calls at `S.keyLabel j`
and `S.saltLabel j` with `2` external `Expand` PRF queries, using independent uniform
`(encKey, authKey, salt)` for users `< j` and `S.expand (prks i)` for users `> j`. -/
@[expose] def muTruncTagToExpand [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (samplePRK : ProbComp PRK) (sampleEncKey : ProbComp EncKey)
    (sampleAuthKey : ProbComp AuthKey) (sampleSalt : ProbComp Salt) (j : Fin u)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbOracleComp (fun _ : ExpandLabel => KeyOut) Bool := do
  let prks ← ProbOracleComp.sample (OracleComp.replicateFin u samplePRK)
  let encKeys ← ProbOracleComp.sample (OracleComp.replicateFin u sampleEncKey)
  let authKeys ← ProbOracleComp.sample (OracleComp.replicateFin u sampleAuthKey)
  let salts ← ProbOracleComp.sample (OracleComp.replicateFin u sampleSalt)
  let kOut ← ProbOracleComp.query (spec := fun _ : ExpandLabel => KeyOut) (S.keyLabel j)
  let sOut ← ProbOracleComp.query (spec := fun _ : ExpandLabel => KeyOut) (S.saltLabel j)
  let effEnc : Fin u → EncKey := fun i =>
    if i.val < j.val then encKeys i
    else if i = j then (S.splitKey kOut).1
    else (S.splitKey (S.expand (prks i) (S.keyLabel i))).1
  let effAuth : Fin u → AuthKey := fun i =>
    if i.val < j.val then authKeys i
    else if i = j then (S.splitKey kOut).2
    else (S.splitKey (S.expand (prks i) (S.keyLabel i))).2
  let effSalts : Fin u → Salt := fun i =>
    if i.val < j.val then salts i
    else if i = j then S.toSalt sOut
    else S.toSalt (S.expand (prks i) (S.saltLabel i))
  ProbOracleComp.sample
    (muTruncTagRunWith S effEnc effSalts (fun i x => (S.fullMac (effAuth i) x).truncate τ) A)

/-- `muTruncTagToExpand` makes at most `2` external `Expand` PRF queries. -/
theorem isQueryBounded_muTruncTagToExpand [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (samplePRK : ProbComp PRK) (sampleEncKey : ProbComp EncKey)
    (sampleAuthKey : ProbComp AuthKey) (sampleSalt : ProbComp Salt) (j : Fin u)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    (muTruncTagToExpand S samplePRK sampleEncKey sampleAuthKey sampleSalt j A).IsQueryBounded
      2 := by
  unfold muTruncTagToExpand
  refine ProbOracleComp.isCostBounded_sample_bind fun _ =>
    ProbOracleComp.isCostBounded_sample_bind fun _ =>
      ProbOracleComp.isCostBounded_sample_bind fun _ =>
        ProbOracleComp.isCostBounded_sample_bind fun _ =>
          (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query (S.keyLabel j))
            fun _ => OracleComp.IsCostBounded.bind
              (ProbOracleComp.IsQueryBounded.query (S.saltLabel j)) fun _ =>
                ProbOracleComp.IsQueryBounded.sample _).mono (by omega)

/-- Stateful handler forwarding a `mu-INT-CTXT` query to a multi-key `fullBits`-bit MAC oracle. -/
@[expose] def muTruncTagMultiMACHandler [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt)
    (q : MuEncQuery u CTR AAD PT ⊕ MuVerQuery u CTR AAD CT τ) :
    StateT (MuTruncTagState u CTR AAD CT τ)
      (ProbOracleComp (fun _ : Fin u × AuthIn => BitVec fullBits))
      (muTruncTagSpec u CTR AAD PT CT τ q)
  | st =>
    match q with
    | Sum.inl eq => do
      let nonce := S.deriveNonce (salts eq.user) eq.ctr
      let ct := S.enc (encKeys eq.user) nonce eq.pt
      let fullTag ← ProbOracleComp.query
        (spec := fun _ : Fin u × AuthIn => BitVec fullBits)
        (eq.user, S.authInput nonce eq.aad ct)
      let tag := fullTag.truncate τ
      return ((ct, tag), ⟨⟨eq.user, eq.ctr, eq.aad, ct, tag⟩ :: st.log, st.won⟩)
    | Sum.inr vq => do
      let nonce := S.deriveNonce (salts vq.user) vq.ctr
      let fullTag ← ProbOracleComp.query
        (spec := fun _ : Fin u × AuthIn => BitVec fullBits)
        (vq.user, S.authInput nonce vq.aad vq.ct)
      let valid := decide (fullTag.truncate τ = vq.tag)
      let fresh := decide (vq ∉ st.log)
      return (valid, ⟨st.log, st.won || (valid && fresh)⟩)

/-- Adapter lifting a `mu-INT-CTXT` adversary (at fixed `encKeys, salts`) into a multi-key
`fullBits`-bit MAC PRF adversary (`Fin u × AuthIn → BitVec fullBits`). -/
@[expose] def muTruncTagToMultiMAC [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbOracleComp (fun _ : Fin u × AuthIn => BitVec fullBits) Bool := do
  let (_, st) ← (ProbOracleComp.simulateState (muTruncTagMultiMACHandler S encKeys salts) A).run
    ⟨[], false⟩
  return st.won

private theorem isQueryBounded_muTruncTagToMultiMAC [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt)
    {A : MuTruncTagAdversary u CTR AAD PT CT τ} {q_e q_v : ℕ}
    (hE : IsMuEncQueryBounded A q_e) (hV : IsMuVerQueryBounded A q_v) :
    (muTruncTagToMultiMAC S encKeys salts A).IsQueryBounded (q_e + q_v) := by
  have htot : A.IsQueryBounded (q_e + q_v) := by
    refine (OracleComp.IsCostBounded.add hE hV).of_le fun q => ?_
    rcases q with _ | (_ | _) <;> simp
  have hrun := ProbOracleComp.simulateState_isQueryBounded (k := 1)
    (muTruncTagMultiMACHandler S encKeys salts)
    (fun q st => by
      cases q with
      | inl eq =>
        exact (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega)
      | inr vq =>
        exact (OracleComp.IsCostBounded.bind (ProbOracleComp.IsQueryBounded.query _) fun _ =>
          OracleComp.IsCostBounded.pure _ 0).mono (by omega))
    htot ⟨[], false⟩
  simpa only [muTruncTagToMultiMAC, one_mul] using hrun.bind_pure

/-- Cache of lazily sampled full-width tags for users `< j` in the MAC PRF hybrid reduction. -/
abbrev MuTagCache (u fullBits : ℕ) (AuthIn : Type) := List ((Fin u × AuthIn) × BitVec fullBits)

/-- Fair-coin-parameterized stateful handler for the `j`-th user MAC PRF hybrid reduction. -/
@[expose] def muTruncTagMACHandler [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleFullTag : ProbComp (BitVec fullBits)) (j : Fin u) (authKeys : Fin u → AuthKey) :
    Fin u × AuthIn →
      StateT (MuTagCache u fullBits AuthIn)
        (ProbOracleComp (fun _ : AuthIn => BitVec fullBits)) (BitVec fullBits)
  | (i, x), cache =>
    if i.val < j.val then
      ProbOracleComp.sample (memoize (fun _ => sampleFullTag) (i, x) cache)
    else if i = j then
      (fun reply => (reply, cache)) <$>
        ProbOracleComp.query (spec := fun _ : AuthIn => BitVec fullBits) x
    else
      pure (S.fullMac (authKeys i) x, cache)

/-- **Hop 3 reduction (`fullMac` PRF)**: fair-coin-parameterized `j`-th hybrid reduction from
multi-user truncated-tag forgery to single-key PRF security of `S.fullMac`. Users `< j` are lazily
simulated via `memoize` and `sampleFullTag`, user `j` forwards to the external MAC PRF oracle, and
users `> j` evaluate `S.fullMac (authKeys i)`. -/
@[expose] def muTruncTagToMAC [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleEncKey : ProbComp EncKey) (sampleAuthKey : ProbComp AuthKey)
    (sampleSalt : ProbComp Salt) (sampleFullTag : ProbComp (BitVec fullBits))
    (j : Fin u) (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbOracleComp (fun _ : AuthIn => BitVec fullBits) Bool := do
  let encKeys ← ProbOracleComp.sample (OracleComp.replicateFin u sampleEncKey)
  let salts ← ProbOracleComp.sample (OracleComp.replicateFin u sampleSalt)
  let authKeys ← ProbOracleComp.sample (OracleComp.replicateFin u sampleAuthKey)
  Prod.fst <$>
    (ProbOracleComp.simulateState (muTruncTagMACHandler S sampleFullTag j authKeys)
      (muTruncTagToMultiMAC S encKeys salts A)).run []

/-- `muTruncTagToMAC` makes at most `q_e + q_v` external `fullMac` PRF queries. -/
theorem isQueryBounded_muTruncTagToMAC [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (sampleEncKey : ProbComp EncKey) (sampleAuthKey : ProbComp AuthKey)
    (sampleSalt : ProbComp Salt) (sampleFullTag : ProbComp (BitVec fullBits))
    (j : Fin u) {A : MuTruncTagAdversary u CTR AAD PT CT τ} {q_e q_v : ℕ}
    (hE : IsMuEncQueryBounded A q_e) (hV : IsMuVerQueryBounded A q_v) :
    (muTruncTagToMAC S sampleEncKey sampleAuthKey sampleSalt sampleFullTag j A).IsQueryBounded
      (q_e + q_v) := by
  unfold muTruncTagToMAC
  refine ProbOracleComp.isCostBounded_sample_bind fun encKeys =>
    ProbOracleComp.isCostBounded_sample_bind fun salts =>
      ProbOracleComp.isCostBounded_sample_bind fun authKeys =>
        ProbOracleComp.IsCostBounded.run_interpret_map_fst (fun ⟨i, x⟩ cache => ?_)
          (isQueryBounded_muTruncTagToMultiMAC S encKeys salts hE hV) []
  simp only [StateT.run, muTruncTagMACHandler]
  split_ifs
  · exact (ProbOracleComp.IsQueryBounded.sample _).mono (Nat.zero_le 1)
  · exact (OracleComp.isCostBounded_map_iff _ _ _).mpr
      (ProbOracleComp.IsQueryBounded.query (spec := fun _ : AuthIn => BitVec fullBits) x)
  · exact OracleComp.IsCostBounded.pure _ 1

/-! ## 4. Hybrid Proof Steps and Tight `q_v / 2 ^ τ` Multi-User Bound -/

private noncomputable def extractHybrid [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) (j : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin u → BaseKey)).bind fun baseKeys =>
    (PMF.uniformOfFintype (Fin u → PRK)).bind fun prks =>
      let (encKeys, authKeys, salts) := deriveEtMKeysFromPRKs S
        (Game.hybridFamily (fun i => S.extract (baseKeys i) S.extractLabel) prks j)
      ProbComp.eval
        (muTruncTagRunWith S encKeys salts (fun i x => (S.fullMac (authKeys i) x).truncate τ) A)

private theorem eval_muTruncTagGame_eq_extractHybrid_zero
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    {sampleBaseKey : ProbComp BaseKey}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbComp.eval (muTruncTagGame S sampleBaseKey A) = extractHybrid S A 0 := by
  simp only [muTruncTagGame, extractHybrid, Game.hybridFamily_zero, ProbComp.eval_bind,
    ProbComp.eval_replicateFin, hBase, PMF.pi_uniformOfFintype, PMF.bind_const]

private theorem eval_real_muTruncTagToExtract
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (j : Fin u) (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbComp.eval
        (PRF.realExperiment S.extract (muTruncTagToExtract S sampleBaseKey samplePRK j A)) =
      extractHybrid S A j.val := by
  simp only [PRF.realExperiment, muTruncTagToExtract, extractHybrid, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, ProbComp.eval_replicateFin, hBase, hPRK,
    PMF.pi_uniformOfFintype]
  conv_rhs => rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with k baseKeys prks
  rw [Game.hybridFamily_step_real j k baseKeys prks (fun _ b => S.extract b S.extractLabel)]

private theorem eval_ideal_muTruncTagToExtract
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype ExtractLabel] [DecidableEq ExtractLabel]
    [Fintype PRK] [Nonempty PRK]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (j : Fin u) (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbComp.eval (PRF.idealExperiment (muTruncTagToExtract S sampleBaseKey samplePRK j A)) =
      extractHybrid S A (j.val + 1) := by
  simp only [PRF.idealExperiment, muTruncTagToExtract, extractHybrid, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, ProbComp.eval_replicateFin, hBase, hPRK,
    PMF.pi_uniformOfFintype]
  conv_rhs =>
    enter [2, baseKeys]
    rw [PMF.bind_uniformOfFintype_update j]
  conv_rhs =>
    rw [PMF.bind_comm, ← PMF.bind_uniformOfFintype_pi_eval S.extractLabel]
  pmf_swap with f baseKeys prks
  rw [Game.hybridFamily_step_ideal j (f S.extractLabel) prks
    (fun i => S.extract (baseKeys i) S.extractLabel)]

private noncomputable def expandHybrid [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [Fintype PRK] [Nonempty PRK] [Fintype EncKey] [Nonempty EncKey]
    [Fintype AuthKey] [Nonempty AuthKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) (j : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin u → PRK)).bind fun prks =>
    (PMF.uniformOfFintype (Fin u → EncKey)).bind fun encKeys =>
      (PMF.uniformOfFintype (Fin u → AuthKey)).bind fun authKeys =>
        (PMF.uniformOfFintype (Fin u → Salt)).bind fun salts =>
          let effEnc := Game.hybridFamily
            (fun i => (S.splitKey (S.expand (prks i) (S.keyLabel i))).1) encKeys j
          let effAuth := Game.hybridFamily
            (fun i => (S.splitKey (S.expand (prks i) (S.keyLabel i))).2) authKeys j
          let effSalts := Game.hybridFamily
            (fun i => S.toSalt (S.expand (prks i) (S.saltLabel i))) salts j
          ProbComp.eval (muTruncTagRunWith S effEnc effSalts
            (fun i x => (S.fullMac (effAuth i) x).truncate τ) A)

private theorem extractHybrid_u_eq_expandHybrid_zero
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    [Fintype EncKey] [Nonempty EncKey] [Fintype AuthKey] [Nonempty AuthKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    extractHybrid S A u = expandHybrid S A 0 := by
  simp only [extractHybrid, expandHybrid, deriveEtMKeysFromPRKs, Game.hybridFamily_self,
    Game.hybridFamily_zero, PMF.bind_const]

private theorem eval_real_muTruncTagToExpand
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [Fintype PRK] [Nonempty PRK] [Fintype EncKey] [Nonempty EncKey]
    [Fintype AuthKey] [Nonempty AuthKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    {samplePRK : ProbComp PRK} {sampleEncKey : ProbComp EncKey}
    {sampleAuthKey : ProbComp AuthKey} {sampleSalt : ProbComp Salt}
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (hEnc : ProbComp.eval sampleEncKey = PMF.uniformOfFintype EncKey)
    (hAuth : ProbComp.eval sampleAuthKey = PMF.uniformOfFintype AuthKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (j : Fin u) (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbComp.eval (PRF.realExperiment S.expand
        (muTruncTagToExpand S samplePRK sampleEncKey sampleAuthKey sampleSalt j A)) =
      expandHybrid S A j.val := by
  simp only [PRF.realExperiment, muTruncTagToExpand, expandHybrid, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, ProbComp.eval_replicateFin, hPRK, hEnc, hAuth, hSalt,
    PMF.pi_uniformOfFintype]
  conv_rhs => rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with prkJ prks encKeys authKeys salts
  have he1 := Game.hybridFamily_step_real j prkJ prks encKeys
    (fun i p => (S.splitKey (S.expand p (S.keyLabel i))).1)
  have he2 := fun i => congrFun (Game.hybridFamily_step_real j prkJ prks authKeys
    (fun i p => (S.splitKey (S.expand p (S.keyLabel i))).2)) i
  have he3 := Game.hybridFamily_step_real j prkJ prks salts
    (fun i p => S.toSalt (S.expand p (S.saltLabel i)))
  simp only [he1, he2, he3]

private theorem eval_ideal_muTruncTagToExpand
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [Fintype PRK] [Nonempty PRK] [Fintype ExpandLabel] [DecidableEq ExpandLabel]
    [Fintype KeyOut] [Nonempty KeyOut] [Fintype EncKey] [Nonempty EncKey]
    [Fintype AuthKey] [Nonempty AuthKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (j : Fin u)
    (hLabelNe : S.keyLabel j ≠ S.saltLabel j)
    (hSplitKey : (PMF.uniformOfFintype KeyOut).map S.splitKey =
      PMF.uniformOfFintype (EncKey × AuthKey))
    (hToSalt : (PMF.uniformOfFintype KeyOut).map S.toSalt = PMF.uniformOfFintype Salt)
    {samplePRK : ProbComp PRK} {sampleEncKey : ProbComp EncKey}
    {sampleAuthKey : ProbComp AuthKey} {sampleSalt : ProbComp Salt}
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (hEnc : ProbComp.eval sampleEncKey = PMF.uniformOfFintype EncKey)
    (hAuth : ProbComp.eval sampleAuthKey = PMF.uniformOfFintype AuthKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbComp.eval (PRF.idealExperiment
        (muTruncTagToExpand S samplePRK sampleEncKey sampleAuthKey sampleSalt j A)) =
      expandHybrid S A (j.val + 1) := by
  simp only [PRF.idealExperiment, muTruncTagToExpand, expandHybrid, ProbComp.eval_bind,
    ProbComp.eval_uniform, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, ProbComp.eval_replicateFin, hPRK, hEnc, hAuth, hSalt,
    PMF.pi_uniformOfFintype]
  conv_rhs =>
    enter [2, prks]
    rw [PMF.bind_uniformOfFintype_update j]
    enter [2, ek, 2, encKeys]
    rw [PMF.bind_uniformOfFintype_update j]
    enter [2, ak, 2, authKeys]
    rw [PMF.bind_uniformOfFintype_update j]
  conv_rhs =>
    simp only [PMF.bind_comm (PMF.uniformOfFintype (Fin u → _)) (PMF.uniformOfFintype EncKey),
      PMF.bind_comm (PMF.uniformOfFintype (Fin u → _)) (PMF.uniformOfFintype AuthKey),
      PMF.bind_comm (PMF.uniformOfFintype (Fin u → _)) (PMF.uniformOfFintype Salt)]
    enter [2, ek, 2, ak]
    rw [← PMF.bind_uniformOfFintype_comp hToSalt]
  conv_rhs =>
    rw [← PMF.bind_uniformOfFintype_comp_prod hSplitKey,
      ← PMF.bind_uniformOfFintype_pi_pair hLabelNe]
  pmf_swap with f prks encKeys authKeys salts
  simp only [Game.hybridFamily_step_ideal j (S.splitKey (f (S.keyLabel j))).1 encKeys (fun i =>
      (S.splitKey (S.expand (prks i) (S.keyLabel i))).1),
    fun i => congrFun (Game.hybridFamily_step_ideal j (S.splitKey (f (S.keyLabel j))).2 authKeys
      (fun i => (S.splitKey (S.expand (prks i) (S.keyLabel i))).2)) i,
    Game.hybridFamily_step_ideal j (S.toSalt (f (S.saltLabel j))) salts
      (fun i => S.toSalt (S.expand (prks i) (S.saltLabel i)))]

private theorem interpret_muTruncTagToMultiMAC
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ)
    (g : Fin u × AuthIn → BitVec fullBits) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (g q))
        (muTruncTagToMultiMAC S encKeys salts A) =
      ProbComp.eval
        (muTruncTagRunWith S encKeys salts (fun i x => (g (i, x)).truncate τ) A) := by
  have hl :
      OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q => PMF.pure (g q))
        (muTruncTagToMultiMAC S encKeys salts A) =
      ProbComp.eval ((muTruncTagToMultiMAC S encKeys salts A).run fun q => pure (g q)) := by
    simpa only [ProbComp.eval_pure] using
      (ProbOracleComp.eval_run (muTruncTagToMultiMAC S encKeys salts A) fun q => pure (g q)).symm
  rw [hl]
  simp only [muTruncTagToMultiMAC, muTruncTagRunWith, ProbOracleComp.run_bind,
    ProbOracleComp.run_pure, ProbOracleComp.run_simulateState]
  have hO : (fun q s => ((muTruncTagMultiMACHandler S encKeys salts q).run s).run
      fun q => pure (g q)) =
      muTruncTagOracleWith S encKeys salts (fun i x => (g (i, x)).truncate τ) := by
    funext q st
    cases q <;> rfl
  rw [hO]

private noncomputable def macHybrid [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [Fintype EncKey] [Nonempty EncKey] [Fintype AuthKey] [Nonempty AuthKey]
    [Fintype Salt] [Nonempty Salt] [Fintype AuthIn] [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) (j : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin u → EncKey)).bind fun encKeys =>
    (PMF.uniformOfFintype (Fin u → Salt)).bind fun salts =>
      (PMF.uniformOfFintype (Fin u → AuthKey)).bind fun authKeys =>
        (PMF.uniformOfFintype (Fin u → AuthIn → BitVec fullBits)).bind fun tables =>
          ProbComp.eval (muTruncTagRunWith S encKeys salts
            (fun i x =>
              (Game.hybridFamily (fun i => S.fullMac (authKeys i)) tables j i x).truncate τ) A)

private theorem expandHybrid_u_eq_macHybrid_zero
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [Fintype PRK] [Nonempty PRK] [Fintype EncKey] [Nonempty EncKey]
    [Fintype AuthKey] [Nonempty AuthKey] [Fintype Salt] [Nonempty Salt]
    [Fintype AuthIn] [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    expandHybrid S A u = macHybrid S A 0 := by
  simp only [expandHybrid, macHybrid, Game.hybridFamily_self, Game.hybridFamily_zero,
    PMF.bind_const]
  pmf_swap with encKeys authKeys salts
  rfl

private theorem interpret_muTruncTagToMAC
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    [Fintype EncKey] [Nonempty EncKey] [Fintype AuthKey] [Nonempty AuthKey]
    [Fintype Salt] [Nonempty Salt] [Fintype AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    {sampleEncKey : ProbComp EncKey} {sampleAuthKey : ProbComp AuthKey}
    {sampleSalt : ProbComp Salt} {sampleFullTag : ProbComp (BitVec fullBits)}
    (hEnc : ProbComp.eval sampleEncKey = PMF.uniformOfFintype EncKey)
    (hAuth : ProbComp.eval sampleAuthKey = PMF.uniformOfFintype AuthKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (hTag : ProbComp.eval sampleFullTag = PMF.uniformOfFintype (BitVec fullBits))
    (j : Fin u) (A : MuTruncTagAdversary u CTR AAD PT CT τ)
    (ext : AuthIn → BitVec fullBits) :
    OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (ext x))
        (muTruncTagToMAC S sampleEncKey sampleAuthKey sampleSalt sampleFullTag j A) =
      (PMF.uniformOfFintype (Fin u → EncKey)).bind fun encKeys =>
        (PMF.uniformOfFintype (Fin u → Salt)).bind fun salts =>
          (PMF.uniformOfFintype (Fin u → AuthKey)).bind fun authKeys =>
            (PMF.uniformOfFintype (Fin u → AuthIn → BitVec fullBits)).bind fun tables =>
              ProbComp.eval (muTruncTagRunWith S encKeys salts
                (fun i x =>
                  (if i.val < j.val then tables i x else if i = j then ext x
                    else S.fullMac (authKeys i) x).truncate τ) A) := by
  rw [← OracleComp.evalWith_eq_interpret]
  simp only [muTruncTagToMAC, ProbOracleComp.simulateState, runWith_norm,
    ProbComp.eval_replicateFin, hEnc, hSalt, hAuth, PMF.pi_uniformOfFintype]
  refine congrArg (PMF.bind _) (funext fun encKeys =>
    congrArg (PMF.bind _) (funext fun salts =>
      congrArg (PMF.bind _) (funext fun authKeys => ?_)))
  let adapter : Fin u × AuthIn → ProbOracleComp (fun _ : Fin u × AuthIn => BitVec fullBits)
      (BitVec fullBits)
    | (i, x) =>
      if i.val < j.val then ProbOracleComp.query (i, x)
      else pure (if i = j then ext x else S.fullMac (authKeys i) x)
  have hm := RandomOracle.interpret_prob_eq_memoize
    (fun _ : Fin u × AuthIn => PMF.uniformOfFintype (BitVec fullBits))
    (ProbOracleComp.simulate adapter (muTruncTagToMultiMAC S encKeys salts A))
  rw [ProbOracleComp.runWith_simulate] at hm
  have hlazy :
      (fun q => ProbOracleComp.runWith
        (memoize fun _ : Fin u × AuthIn => PMF.uniformOfFintype (BitVec fullBits)) (adapter q)) =
      fun q cache => OracleComp.evalWith
        (OracleComp.sumHandler ProbComp.unifOracle fun x => PMF.pure (ext x))
        ((muTruncTagMACHandler S sampleFullTag j authKeys q).run cache) := by
    funext ⟨i, x⟩ cache
    simp only [adapter, StateT.run, muTruncTagMACHandler]
    split_ifs
    · rw [ProbOracleComp.runWith_query, ProbOracleComp.evalWith_sumHandler_unifOracle_sample,
        ProbComp.eval_memoize]
      simp only [hTag]
    · simp only [ProbOracleComp.runWith_pure, runWith_norm, PMF.pure_map]
    · simp only [ProbOracleComp.runWith_pure, runWith_norm]
  have heager (table : Fin u × AuthIn → BitVec fullBits) :
      (fun q => OracleComp.interpret
        (OracleComp.sumHandler ProbComp.unifOracle fun q' => PMF.pure (table q')) (adapter q)) =
      fun q => PMF.pure (if q.1.val < j.val then table q else if q.1 = j then ext q.2
        else S.fullMac (authKeys q.1) q.2) := by
    funext ⟨i, x⟩
    simp only [adapter]
    split_ifs <;> simp
  simp only [ProbOracleComp.interpret_simulate, hlazy, heager, PMF.pi_uniformOfFintype,
    Probability.PMF.monad_bind_eq_bind] at hm
  rw [← hm]
  relabel_uniform (Equiv.curry (Fin u) AuthIn (BitVec fullBits)) with table
  exact interpret_muTruncTagToMultiMAC S encKeys salts A
    (fun q => if q.1.val < j.val then table q else if q.1 = j then ext q.2
      else S.fullMac (authKeys q.1) q.2)

private theorem eval_real_muTruncTagToMAC
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    [Fintype EncKey] [Nonempty EncKey] [Fintype AuthKey] [Nonempty AuthKey]
    [Fintype Salt] [Nonempty Salt] [Fintype AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    {sampleEncKey : ProbComp EncKey} {sampleAuthKey : ProbComp AuthKey}
    {sampleSalt : ProbComp Salt} {sampleFullTag : ProbComp (BitVec fullBits)}
    (hEnc : ProbComp.eval sampleEncKey = PMF.uniformOfFintype EncKey)
    (hAuth : ProbComp.eval sampleAuthKey = PMF.uniformOfFintype AuthKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (hTag : ProbComp.eval sampleFullTag = PMF.uniformOfFintype (BitVec fullBits))
    (j : Fin u) (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbComp.eval (PRF.realExperiment S.fullMac
        (muTruncTagToMAC S sampleEncKey sampleAuthKey sampleSalt sampleFullTag j A)) =
      macHybrid S A j.val := by
  rw [PRF.eval_realExperiment]
  simp only [interpret_muTruncTagToMAC S hEnc hAuth hSalt hTag j A, macHybrid]
  conv_rhs =>
    enter [2, encKeys, 2, salts]
    rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with encKeys salts ak authKeys tables
  refine congrArg (fun f => ProbComp.eval (muTruncTagRunWith S encKeys salts f A)) ?_
  funext i x
  have hfn := congrFun (congrFun (Game.hybridFamily_step_real j ak authKeys tables
    (fun _ a => S.fullMac a)) i) x
  simpa only [apply_ite (fun f : AuthIn → BitVec fullBits => f x)] using
    congrArg (BitVec.truncate τ) hfn

private theorem eval_ideal_muTruncTagToMAC
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    [Fintype EncKey] [Nonempty EncKey] [Fintype AuthKey] [Nonempty AuthKey]
    [Fintype Salt] [Nonempty Salt] [Fintype AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    {sampleEncKey : ProbComp EncKey} {sampleAuthKey : ProbComp AuthKey}
    {sampleSalt : ProbComp Salt} {sampleFullTag : ProbComp (BitVec fullBits)}
    (hEnc : ProbComp.eval sampleEncKey = PMF.uniformOfFintype EncKey)
    (hAuth : ProbComp.eval sampleAuthKey = PMF.uniformOfFintype AuthKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (hTag : ProbComp.eval sampleFullTag = PMF.uniformOfFintype (BitVec fullBits))
    (j : Fin u) (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbComp.eval (PRF.idealExperiment
        (muTruncTagToMAC S sampleEncKey sampleAuthKey sampleSalt sampleFullTag j A)) =
      macHybrid S A (j.val + 1) := by
  rw [PRF.eval_idealExperiment]
  simp only [interpret_muTruncTagToMAC S hEnc hAuth hSalt hTag j A, macHybrid]
  conv_rhs =>
    enter [2, encKeys, 2, salts, 2, authKeys]
    rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with encKeys salts authKeys tbl tables
  refine congrArg (fun f => ProbComp.eval (muTruncTagRunWith S encKeys salts f A)) ?_
  funext i x
  have hfn := congrFun (congrFun (Game.hybridFamily_step_ideal j tbl tables
    (fun i => S.fullMac (authKeys i))) i) x
  simpa only [apply_ite (fun f : AuthIn → BitVec fullBits => f x)] using
    congrArg (BitVec.truncate τ) hfn

/-- Translate a `mu-INT-CTXT` adversary at fixed `(encKeys, salts)` into a `vqForgeExperiment`
adversary over the combined domain `Fin u × AuthIn` with `τ`-bit tags. -/
private def muTruncTagToVq (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel
      KeyOut EncKey AuthKey Salt CTR Nonce AAD PT CT AuthIn)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    Unit → ProbOracleComp (forgeVqSpec (Fin u × AuthIn) (BitVec τ)) Unit :=
  fun () =>
    ProbOracleComp.simulate
      (fun q =>
        match q with
        | Sum.inl eq => do
          let nonce := S.deriveNonce (salts eq.user) eq.ctr
          let ct := S.enc (encKeys eq.user) nonce eq.pt
          let tag ← ProbOracleComp.query
            (spec := forgeVqSpec (Fin u × AuthIn) (BitVec τ))
            (Sum.inl (eq.user, S.authInput nonce eq.aad ct))
          return (ct, tag)
        | Sum.inr vq =>
          let nonce := S.deriveNonce (salts vq.user) vq.ctr
          ProbOracleComp.query
            (spec := forgeVqSpec (Fin u × AuthIn) (BitVec τ))
            (Sum.inr ((vq.user, S.authInput nonce vq.aad vq.ct), vq.tag)))
      A

private theorem isVerificationQueryBounded_muTruncTagToVq
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt)
    {A : MuTruncTagAdversary u CTR AAD PT CT τ} {q_v : ℕ}
    (hV : IsMuVerQueryBounded A q_v) :
    IsVerificationQueryBounded (muTruncTagToVq S encKeys salts A ()) q_v := by
  unfold muTruncTagToVq ProbOracleComp.simulate
  rw [OracleComp.substitute_eq_interpret]
  refine hV.interpret fun q => ?_
  rcases q with m | (eq | vq)
  · exact ProbOracleComp.isCostBounded_sample _ (ProbComp.unifFin m)
  · exact (OracleComp.IsCostBounded.bind
      (OracleComp.IsCostBounded.query (q := Sum.inr (Sum.inl _))) fun _ =>
        OracleComp.IsCostBounded.pure _ 0).mono (by simp)
  · exact (OracleComp.IsCostBounded.query (q := Sum.inr (Sum.inr _))).mono (by simp)

private theorem eval_muTruncTagRunWith_eq_vqForge
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    [Inhabited (BitVec τ)]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hAuthInj : ∀ s : Salt,
      Function.Injective fun ((ctr, aad, ct) : CTR × AAD × CT) =>
        S.authInput (S.deriveNonce s ctr) aad ct)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt)
    (g : Fin u × AuthIn → BitVec τ)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbComp.eval (muTruncTagRunWith S encKeys salts (fun i x => g (i, x)) A) =
      ProbComp.eval
        (vqForgeExperiment (pure ((), g))
          (Signer.ofSign fun f m => pure (f m))
          (fun _ f m σ => decide (f m = σ))
          (muTruncTagToVq S encKeys salts A)) := by
  let proj : MuVerQuery u CTR AAD CT τ → (Fin u × AuthIn) × BitVec τ :=
    fun q => ((q.user, S.authInput (S.deriveNonce (salts q.user) q.ctr) q.aad q.ct), q.tag)
  have hprojInj : Function.Injective proj :=
    fun ⟨u₁, c₁, a₁, ct₁, t₁⟩ ⟨u₂, c₂, a₂, ct₂, t₂⟩ h => by
      simp only [proj, Prod.mk.injEq] at h
      rcases h with ⟨⟨rfl, hauth⟩, rfl⟩
      have := @hAuthInj (salts u₁) (c₁, a₁, ct₁) (c₂, a₂, ct₂) hauth
      simp_all
  let mapSt : MuTruncTagState u CTR AAD CT τ → VqOracleState (Fin u × AuthIn) (BitVec τ) :=
    fun st => ⟨st.log.reverse.map proj, st.won⟩
  simp only [muTruncTagRunWith, vqForgeExperiment, vqForgeExperimentWithFreshness,
    ProbOracleComp.eval_runState, pmf_norm]
  rw [muTruncTagToVq, ProbOracleComp.runWith_simulate]
  simpa only [pmf_norm, Prod.map, mapSt, List.reverse_nil, List.map_nil, vqOracle, PMF.map] using
    congrArg (PMF.map fun p => p.2.won)
      (ProbOracleComp.runWith_map_state _ _ mapSt (fun q st => by
        cases q with
        | inl eq =>
          simp [muTruncTagOracleWith, mapSt, proj, vqOracleWithFreshness, Signer.ofSign,
            pmf_norm, ProbOracleComp.runWith_query]
        | inr vq =>
          have hdec : decide (vq ∉ st.log) = decide (proj vq ∉ st.log.reverse.map proj) :=
            decide_eq_decide.mpr (not_congr ((List.mem_map_of_injective hprojInj).trans
              List.mem_reverse).symm)
          dsimp only [muTruncTagSpec, Sum.elim_inr]
          rw [ProbOracleComp.runWith_query]
          simp only [muTruncTagOracleWith, mapSt, vqOracleWithFreshness, freshPair,
            Sum.elim_inr, ProbComp.eval_pure, PMF.pure_map, pmf_norm, hdec, proj]) A ⟨[], false⟩)

private theorem succProbability_macHybrid_u_le
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    [Fintype EncKey] [Nonempty EncKey] [Fintype AuthKey] [Nonempty AuthKey]
    [Fintype Salt] [Nonempty Salt] [Fintype AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hτ : τ ≤ fullBits)
    (hAuthInj : ∀ s : Salt,
      Function.Injective fun ((ctr, aad, ct) : CTR × AAD × CT) =>
        S.authInput (S.deriveNonce s ctr) aad ct)
    {A : MuTruncTagAdversary u CTR AAD PT CT τ} {q_v : ℕ}
    (hV : IsMuVerQueryBounded A q_v) :
    Game.succProbability (macHybrid S A u) ≤ (q_v : ℝ≥0) / (2 ^ τ : ℝ≥0) := by
  have henn : macHybrid S A u true ≤ ((q_v : ℝ≥0) / (2 ^ τ : ℝ≥0) : ℝ≥0) := by
    simp only [macHybrid, Game.hybridFamily_self, PMF.bind_const]
    refine PMF.bind_apply_le_on_support _ fun encKeys _ =>
      PMF.bind_apply_le_on_support _ fun salts _ => ?_
    have hle := succProbability_vqForgeExperiment_prf_le
      (id : (Fin u × AuthIn → BitVec τ) → Fin u × AuthIn → BitVec τ) q_v
      (isVerificationQueryBounded_muTruncTagToVq S encKeys salts hV)
    simp only [Experiment.succProbability, PRF.advantage, PRF.realExperiment, PRF.idealExperiment,
      Game.advantage_self, zero_add, FinEnum.card_eq_fintypeCard.symm.trans (FinEnum.card_bitVec τ),
      Nat.cast_pow, Nat.cast_ofNat, id_eq] at hle
    refine (congrArg (fun μ : PMF Bool => μ true) ?_).trans_le
      ((ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)).symm.trans_le (ENNReal.coe_le_coe.mpr hle))
    simp only [vqForgeExperiment, vqForgeExperimentWithFreshness, pmf_norm, ProbComp.eval_uniform]
    rw [← uniformOfFintype_map_truncate_fn (D := Fin u × AuthIn) hτ, PMF.bind_map]
    relabel_uniform ← (Equiv.curry (Fin u) AuthIn (BitVec fullBits)) with f
    simpa only [vqForgeExperiment, vqForgeExperimentWithFreshness, pmf_norm, Equiv.curry_apply,
      Function.curry_apply] using
      @eval_muTruncTagRunWith_eq_vqForge _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        (Classical.inhabited_of_nonempty inferInstance) S hAuthInj encKeys salts
        (fun q => (f q).truncate τ) A
  ennreal_to_nnreal [Game.succProbability] using henn

/-- **Main Theorem (Multi-User Truncated-Tag Forgery Security for RFC 9605 SFrame)**:
for `u` independent SFrame users, `τ ≤ fullBits`, domain-separated key/salt labels
`S.keyLabel j ≠ S.saltLabel j`, uniform-preserving `S.splitKey` / `S.toSalt`, and injective
nonce+AAD framing `hAuthInj`, any adversary making at most `q_v` verification queries wins
`muTruncTagGame` with probability at most:
`∑ j : Fin u, PRF.advantage S.extract (muTruncTagToExtract ... j A) +`
`∑ j : Fin u, PRF.advantage S.expand (muTruncTagToExpand ... j A) +`
`∑ j : Fin u, PRF.advantage S.fullMac (muTruncTagToMAC ... j A) +`
`q_v / 2 ^ τ` (with **no `u` factor** on `q_v / 2 ^ τ`). -/
theorem succProbability_muTruncTagGame_le
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype ExtractLabel] [DecidableEq ExtractLabel]
    [Fintype PRK] [Nonempty PRK] [Fintype ExpandLabel] [DecidableEq ExpandLabel]
    [Fintype KeyOut] [Nonempty KeyOut] [Fintype EncKey] [Nonempty EncKey]
    [Fintype AuthKey] [Nonempty AuthKey] [Fintype Salt] [Nonempty Salt] [Fintype AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hτ : τ ≤ fullBits)
    (hLabelNe : ∀ j : Fin u, S.keyLabel j ≠ S.saltLabel j)
    (hSplitKey : (PMF.uniformOfFintype KeyOut).map S.splitKey =
      PMF.uniformOfFintype (EncKey × AuthKey))
    (hToSalt : (PMF.uniformOfFintype KeyOut).map S.toSalt = PMF.uniformOfFintype Salt)
    (hAuthInj : ∀ s : Salt,
      Function.Injective fun ((ctr, aad, ct) : CTR × AAD × CT) =>
        S.authInput (S.deriveNonce s ctr) aad ct)
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    {sampleEncKey : ProbComp EncKey} {sampleAuthKey : ProbComp AuthKey}
    {sampleSalt : ProbComp Salt} {sampleFullTag : ProbComp (BitVec fullBits)}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (hEnc : ProbComp.eval sampleEncKey = PMF.uniformOfFintype EncKey)
    (hAuth : ProbComp.eval sampleAuthKey = PMF.uniformOfFintype AuthKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (hTag : ProbComp.eval sampleFullTag = PMF.uniformOfFintype (BitVec fullBits))
    {A : MuTruncTagAdversary u CTR AAD PT CT τ} {q_v : ℕ}
    (hV : IsMuVerQueryBounded A q_v) :
    Experiment.succProbability (muTruncTagGame S sampleBaseKey A) ≤
      (∑ j : Fin u, PRF.advantage S.extract (muTruncTagToExtract S sampleBaseKey samplePRK j A)) +
      (∑ j : Fin u, PRF.advantage S.expand
        (muTruncTagToExpand S samplePRK sampleEncKey sampleAuthKey sampleSalt j A)) +
      (∑ j : Fin u, PRF.advantage S.fullMac
        (muTruncTagToMAC S sampleEncKey sampleAuthKey sampleSalt sampleFullTag j A)) +
      (q_v : ℝ≥0) / (2 ^ τ : ℝ≥0) := by
  have h1 := (Game.advantage_hybrid_le_fin_sum (extractHybrid S A) u).trans <|
    Finset.sum_le_sum fun j _ => le_of_eq <| by
      rw [← eval_real_muTruncTagToExtract S hBase hPRK j A,
        ← eval_ideal_muTruncTagToExtract S hBase hPRK j A, ← PRF.advantage]
  have h2 := (Game.advantage_hybrid_le_fin_sum (expandHybrid S A) u).trans <|
    Finset.sum_le_sum fun j _ => le_of_eq <| by
      rw [← eval_real_muTruncTagToExpand S hPRK hEnc hAuth hSalt j A,
        ← eval_ideal_muTruncTagToExpand S j (hLabelNe j) hSplitKey hToSalt hPRK hEnc hAuth hSalt A,
        ← PRF.advantage]
  have h3 := (Game.advantage_hybrid_le_fin_sum (macHybrid S A) u).trans <|
    Finset.sum_le_sum fun j _ => le_of_eq <| by
      rw [← eval_real_muTruncTagToMAC S hEnc hAuth hSalt hTag j A,
        ← eval_ideal_muTruncTagToMAC S hEnc hAuth hSalt hTag j A, ← PRF.advantage]
  rw [Experiment.succProbability, eval_muTruncTagGame_eq_extractHybrid_zero S hBase A]
  game_trans [expandHybrid S A 0, macHybrid S A 0, macHybrid S A u] using
    [extractHybrid_u_eq_expandHybrid_zero S A ▸ h1, expandHybrid_u_eq_macHybrid_zero S A ▸ h2,
      h3, succProbability_macHybrid_u_le S hτ hAuthInj hV]

/-- **RFC 9605 Section 4.5.1 truncated-tag profiles (`τ ∈ {32, 64, 80}`, `fullBits = 256`)**:
instantiates `succProbability_muTruncTagGame_le` at the exact RFC 9605 HMAC-SHA-256 tag widths
`τ = 32` (`0x0003`), `τ = 64` (`0x0002`), and `τ = 80` (`0x0001`), where `τ ≤ 256` discharges
automatically. -/
theorem succProbability_muTruncTagGame_rfc9605_profile
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype ExtractLabel] [DecidableEq ExtractLabel]
    [Fintype PRK] [Nonempty PRK] [Fintype ExpandLabel] [DecidableEq ExpandLabel]
    [Fintype KeyOut] [Nonempty KeyOut] [Fintype EncKey] [Nonempty EncKey]
    [Fintype AuthKey] [Nonempty AuthKey] [Fintype Salt] [Nonempty Salt] [Fintype AuthIn]
    (hProfile : τ = 32 ∨ τ = 64 ∨ τ = 80)
    (S : SFrameEtMScheme u 256 τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hLabelNe : ∀ j : Fin u, S.keyLabel j ≠ S.saltLabel j)
    (hSplitKey : (PMF.uniformOfFintype KeyOut).map S.splitKey =
      PMF.uniformOfFintype (EncKey × AuthKey))
    (hToSalt : (PMF.uniformOfFintype KeyOut).map S.toSalt = PMF.uniformOfFintype Salt)
    (hAuthInj : ∀ s : Salt,
      Function.Injective fun ((ctr, aad, ct) : CTR × AAD × CT) =>
        S.authInput (S.deriveNonce s ctr) aad ct)
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    {sampleEncKey : ProbComp EncKey} {sampleAuthKey : ProbComp AuthKey}
    {sampleSalt : ProbComp Salt} {sampleFullTag : ProbComp (BitVec 256)}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (hEnc : ProbComp.eval sampleEncKey = PMF.uniformOfFintype EncKey)
    (hAuth : ProbComp.eval sampleAuthKey = PMF.uniformOfFintype AuthKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (hTag : ProbComp.eval sampleFullTag = PMF.uniformOfFintype (BitVec 256))
    {A : MuTruncTagAdversary u CTR AAD PT CT τ} {q_v : ℕ}
    (hV : IsMuVerQueryBounded A q_v) :
    Experiment.succProbability (muTruncTagGame S sampleBaseKey A) ≤
      (∑ j : Fin u, PRF.advantage S.extract (muTruncTagToExtract S sampleBaseKey samplePRK j A)) +
      (∑ j : Fin u, PRF.advantage S.expand
        (muTruncTagToExpand S samplePRK sampleEncKey sampleAuthKey sampleSalt j A)) +
      (∑ j : Fin u, PRF.advantage S.fullMac
        (muTruncTagToMAC S sampleEncKey sampleAuthKey sampleSalt sampleFullTag j A)) +
      (q_v : ℝ≥0) / (2 ^ τ : ℝ≥0) := by
  have hτ : τ ≤ 256 := by rcases hProfile with rfl | rfl | rfl <;> decide
  exact succProbability_muTruncTagGame_le S hτ hLabelNe hSplitKey hToSalt hAuthInj hBase hPRK
    hEnc hAuth hSalt hTag hV

end GameAndReductions

end Cslib.Crypto.Protocols.SFrame
