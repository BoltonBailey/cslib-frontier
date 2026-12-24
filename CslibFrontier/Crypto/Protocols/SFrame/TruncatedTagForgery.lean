/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import CslibFrontier.Crypto.Game.Forgery.VerificationQueries
public import CslibFrontier.Crypto.Game.Hybrid
public import CslibFrontier.Crypto.Primitives.PRF.Lazy
public import CslibFrontier.Foundations.Control.Monad.Memoize
public import CslibFrontier.Languages.Probabilistic.Oracle.SimulateState
public import CslibFrontier.Languages.Probabilistic.Vector
public import Mathlib.Data.BitVec
public import Mathlib.Data.FinEnum
import CslibFrontier.Languages.Probabilistic.Memoize
import CslibFrontier.Languages.Probabilistic.Oracle.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.QueryCount.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation.Combinators
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Probability.PMF.UniformPi
import CslibFrontier.Tactic.ENNRealToNNReal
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
* **Tight `q_v / 2 ^ τ` forgery term (no `u` factor on the guessing term) on arbitrary
  variable-length domains:** Replacing the `u` users' `extract`, `expand`, and `fullMac`
  instances via lazy-cache PRF security (`PRF.prfAdvantage`) requires only `[DecidableEq]` on
  `ExtractLabel`, `ExpandLabel`, and `AuthIn` (supporting unbounded `List Byte` labels, AAD,
  ciphertexts, and `ℕ` counters matching `Spec.lean`). On any admissible query domain
  `validAuth : Set (CTR × AAD × CT)` where
  `(ctr, aad, ct) ↦ authInput (deriveNonce salt ctr) aad ct` is injective (`Set.InjOn`,
  established for RFC 9605 Section 4.5.1 in `Spec.lean` via `deriveNonce_injective` and
  `ctrHmacAuthData_injective`), restricting the lazy random oracle to the finite set of keys
  reachable by `A` and applying `succProbability_vqForgeExperiment_prf_le` bounds the final game
  by `q_v / 2 ^ τ`, matching RFC 9605 Section 7.5.
* **Fair-coin sampler parameterization:** Every explicit reduction (`muTruncTagToExtract`,
  `muTruncTagToExpand`, `muTruncTagToMAC`) takes explicit `ProbComp` key/tag samplers rather than
  hardcoding `ProbComp.uniform`, enabling direct strict oracle-PPT certificates in
  `CslibFrontier.Crypto.Protocols.SFrame.PolyTime.Forgery`.

## Main definitions

* `Cslib.Crypto.Protocols.SFrame.SFrameEtMScheme`: abstract RFC 9605 Encrypt-then-MAC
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

/-- Abstract RFC 9605 Encrypt-then-MAC SFrame scheme with `u` users, `fullBits`-bit underlying MAC,
and `τ`-bit truncated authentication tag. -/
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
  /-- Salt-XOR counter nonce derivation `salt ⊕ I2OSP(ctr, Nn)` (RFC 9605 Section 4.4.3). -/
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
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq ExtractLabel]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (j : Fin u) (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbComp.eval
        (PRF.prfExperiment sampleBaseKey S.extract
          (muTruncTagToExtract S sampleBaseKey samplePRK j A) false) =
      extractHybrid S A j.val := by
  simp only [PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte, muTruncTagToExtract, extractHybrid,
    ProbComp.eval_bind, hBase, hPRK, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_query, pure_bind, ProbComp.eval_replicateFin, PMF.pi_uniformOfFintype]
  conv_rhs => rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with k baseKeys prks
  rw [Game.hybridFamily_step_real j k baseKeys prks (fun _ b => S.extract b S.extractLabel)]

private theorem eval_ideal_muTruncTagToExtract
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq ExtractLabel]
    [Fintype BaseKey] [Nonempty BaseKey] [Fintype PRK] [Nonempty PRK]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    {sampleBaseKey : ProbComp BaseKey} {samplePRK : ProbComp PRK}
    (hBase : ProbComp.eval sampleBaseKey = PMF.uniformOfFintype BaseKey)
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (j : Fin u) (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbComp.eval
        (PRF.prfExperiment sampleBaseKey S.extract
          (muTruncTagToExtract S sampleBaseKey samplePRK j A) true) =
      extractHybrid S A (j.val + 1) := by
  simp only [PRF.prfExperiment, ↓reduceIte, muTruncTagToExtract, extractHybrid, ProbComp.eval_map,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_query, ProbComp.eval_replicateFin, hBase, hPRK, PMF.pi_uniformOfFintype,
    memoize, List.lookup_nil, ProbComp.eval_uniform, pmf_norm, PMF.map_id']
  conv_rhs =>
    enter [2, baseKeys]
    rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with baseKeys prkJ prks
  rw [Game.hybridFamily_step_ideal j prkJ prks (fun i => S.extract (baseKeys i) S.extractLabel)]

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
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq ExpandLabel]
    [Fintype PRK] [Nonempty PRK] [Fintype KeyOut] [Nonempty KeyOut]
    [Fintype EncKey] [Nonempty EncKey] [Fintype AuthKey] [Nonempty AuthKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    {samplePRK : ProbComp PRK} {sampleEncKey : ProbComp EncKey}
    {sampleAuthKey : ProbComp AuthKey} {sampleSalt : ProbComp Salt}
    (hPRK : ProbComp.eval samplePRK = PMF.uniformOfFintype PRK)
    (hEnc : ProbComp.eval sampleEncKey = PMF.uniformOfFintype EncKey)
    (hAuth : ProbComp.eval sampleAuthKey = PMF.uniformOfFintype AuthKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (j : Fin u) (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbComp.eval (PRF.prfExperiment samplePRK S.expand
        (muTruncTagToExpand S samplePRK sampleEncKey sampleAuthKey sampleSalt j A) false) =
      expandHybrid S A j.val := by
  simp only [PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte, muTruncTagToExpand, expandHybrid,
    ProbComp.eval_bind, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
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
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq ExpandLabel]
    [Fintype PRK] [Nonempty PRK] [Fintype KeyOut] [Nonempty KeyOut]
    [Fintype EncKey] [Nonempty EncKey] [Fintype AuthKey] [Nonempty AuthKey]
    [Fintype Salt] [Nonempty Salt]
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
    ProbComp.eval (PRF.prfExperiment samplePRK S.expand
        (muTruncTagToExpand S samplePRK sampleEncKey sampleAuthKey sampleSalt j A) true) =
      expandHybrid S A (j.val + 1) := by
  simp only [PRF.prfExperiment, ↓reduceIte, muTruncTagToExpand, expandHybrid, ProbComp.eval_map,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_query, ProbComp.eval_replicateFin, hPRK, hEnc, hAuth, hSalt,
    PMF.pi_uniformOfFintype, memoize, List.lookup_nil, List.lookup_cons,
    beq_eq_false_iff_ne.mpr hLabelNe.symm, ProbComp.eval_uniform, pmf_norm, PMF.map_id']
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
    rw [← PMF.bind_uniformOfFintype_comp_prod hSplitKey]
  pmf_swap with kOut sOut prks encKeys authKeys salts
  simp only [Game.hybridFamily_step_ideal j (S.splitKey kOut).1 encKeys (fun i =>
      (S.splitKey (S.expand (prks i) (S.keyLabel i))).1),
    fun i => congrFun (Game.hybridFamily_step_ideal j (S.splitKey kOut).2 authKeys
      (fun i => (S.splitKey (S.expand (prks i) (S.keyLabel i))).2)) i,
    Game.hybridFamily_step_ideal j (S.toSalt sOut) salts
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

private noncomputable def lazyMacCacheOracle [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (authKeys : Fin u → AuthKey) (j : ℕ) :
    Fin u × AuthIn → StateT (Fin u × AuthIn → Option (BitVec fullBits)) PMF (BitVec fullBits)
  | (i, x), c =>
    if i.val < j then
      match c (i, x) with
      | some v => PMF.pure (v, c)
      | none => (PMF.uniformOfFintype (BitVec fullBits)).map fun v =>
          (v, Function.update c (i, x) (some v))
    else
      PMF.pure (S.fullMac (authKeys i) x, c)

private noncomputable def macHybrid [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT]
    [DecidableEq AuthIn]
    [Fintype EncKey] [Nonempty EncKey] [Fintype AuthKey] [Nonempty AuthKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) (j : ℕ) : Game :=
  (PMF.uniformOfFintype (Fin u → EncKey)).bind fun encKeys =>
    (PMF.uniformOfFintype (Fin u → Salt)).bind fun salts =>
      (PMF.uniformOfFintype (Fin u → AuthKey)).bind fun authKeys =>
        (ProbOracleComp.runWith (lazyMacCacheOracle S authKeys j)
          (muTruncTagToMultiMAC S encKeys salts A) (fun _ => none)).map Prod.fst

private theorem expandHybrid_u_eq_macHybrid_zero
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    [Fintype PRK] [Nonempty PRK] [Fintype EncKey] [Nonempty EncKey]
    [Fintype AuthKey] [Nonempty AuthKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    expandHybrid S A u = macHybrid S A 0 := by
  simp only [expandHybrid, macHybrid, Game.hybridFamily_self, PMF.bind_const]
  pmf_swap with encKeys salts authKeys
  rw [← interpret_muTruncTagToMultiMAC S encKeys salts A (fun q => S.fullMac (authKeys q.1) q.2),
    ← OracleComp.evalWith_eq_interpret]
  symm
  exact ProbOracleComp.runWith_map_fst_of_reply (lazyMacCacheOracle S authKeys 0)
    (fun q => PMF.pure (S.fullMac (authKeys q.1) q.2))
    (fun ⟨i, x⟩ _ => by simp [lazyMacCacheOracle])
    (muTruncTagToMultiMAC S encKeys salts A) (fun _ => none)

private theorem list_lookup_cons_eq_update {α β : Type} [DecidableEq α]
    (q : α) (v : β) (c : List (α × β)) :
    (fun p => List.lookup p ((q, v) :: c)) =
      Function.update (fun p => List.lookup p c) q (some v) := by
  funext p
  by_cases h : p = q
  · subst h
    simp
  · simp [List.lookup_cons, beq_eq_false_iff_ne.mpr h, Function.update_of_ne h]

private theorem eval_real_muTruncTagToMAC
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    [Fintype EncKey] [Nonempty EncKey] [Fintype AuthKey] [Nonempty AuthKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    {sampleEncKey : ProbComp EncKey} {sampleAuthKey : ProbComp AuthKey}
    {sampleSalt : ProbComp Salt} {sampleFullTag : ProbComp (BitVec fullBits)}
    (hEnc : ProbComp.eval sampleEncKey = PMF.uniformOfFintype EncKey)
    (hAuth : ProbComp.eval sampleAuthKey = PMF.uniformOfFintype AuthKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (hTag : ProbComp.eval sampleFullTag = PMF.uniformOfFintype (BitVec fullBits))
    (j : Fin u) (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbComp.eval (PRF.prfExperiment sampleAuthKey S.fullMac
        (muTruncTagToMAC S sampleEncKey sampleAuthKey sampleSalt sampleFullTag j A) false) =
      macHybrid S A j.val := by
  simp only [PRF.prfExperiment, Bool.false_eq_true, ↓reduceIte, muTruncTagToMAC, macHybrid,
    ProbComp.eval_bind, hAuth, ProbOracleComp.run_bind, ProbOracleComp.run_sample,
    ProbOracleComp.run_map, ProbOracleComp.run_simulateState, ProbComp.eval_map,
    ProbOracleComp.eval_runState, ProbComp.eval_replicateFin, hEnc, hSalt, PMF.pi_uniformOfFintype]
  conv_rhs =>
    enter [2, encKeys, 2, salts]
    rw [PMF.bind_uniformOfFintype_update j]
  pmf_swap with encKeys salts ak authKeys
  refine ProbOracleComp.runWith_map_fst_of_represent _ (lazyMacCacheOracle S
    (Function.update authKeys j ak) j.val) (fun c p => List.lookup p c) (fun ⟨i, x⟩ cache => ?_)
    (muTruncTagToMultiMAC S encKeys salts A) []
  simp only [StateT.run, muTruncTagMACHandler, lazyMacCacheOracle, memoize]
  split_ifs with hlt heq
  · cases List.lookup (i, x) cache <;>
      simp [ProbOracleComp.run_sample, hTag, PMF.map_comp, Function.comp_def,
        list_lookup_cons_eq_update]
  · simp [heq, ProbOracleComp.run_map, ProbOracleComp.run_query]
  · simp [heq]

private def mergeMacCaches [DecidableEq AuthIn] (j : Fin u)
    (p : MuTagCache u fullBits AuthIn × List (AuthIn × BitVec fullBits))
    (q : Fin u × AuthIn) : Option (BitVec fullBits) :=
  if q.1.val < j.val then List.lookup q p.1
  else if q.1 = j then List.lookup q.2 p.2
  else none

private theorem mergeMacCaches_cons_lt [DecidableEq AuthIn] (j : Fin u)
    {i : Fin u} (hlt : i.val < j.val) (x : AuthIn) (v : BitVec fullBits)
    (cLt : MuTagCache u fullBits AuthIn) (cJ : List (AuthIn × BitVec fullBits)) :
    mergeMacCaches j (((i, x), v) :: cLt, cJ) =
      Function.update (mergeMacCaches j (cLt, cJ)) (i, x) (some v) := by
  funext q
  by_cases hq : q = (i, x)
  · subst hq
    simp [mergeMacCaches, hlt]
  · rw [Function.update_of_ne hq]
    by_cases hql : q.1.val < j.val
    · simp [mergeMacCaches, hql, List.lookup_cons, beq_eq_false_iff_ne.mpr hq]
    · simp [mergeMacCaches, hql]

private theorem mergeMacCaches_cons_eq [DecidableEq AuthIn] (j : Fin u)
    (x : AuthIn) (v : BitVec fullBits)
    (cLt : MuTagCache u fullBits AuthIn) (cJ : List (AuthIn × BitVec fullBits)) :
    mergeMacCaches j (cLt, (x, v) :: cJ) =
      Function.update (mergeMacCaches j (cLt, cJ)) (j, x) (some v) := by
  funext q
  by_cases hq : q = (j, x)
  · subst hq
    simp [mergeMacCaches]
  · rw [Function.update_of_ne hq]
    by_cases hql : q.1.val < j.val
    · simp [mergeMacCaches, hql]
    · by_cases hqj : q.1 = j
      · have hqx : q.2 ≠ x := fun h => hq (Prod.ext hqj h)
        simp [mergeMacCaches, hqj, List.lookup_cons, beq_eq_false_iff_ne.mpr hqx]
      · simp [mergeMacCaches, hql, hqj]

private theorem eval_ideal_muTruncTagToMAC
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    [Fintype EncKey] [Nonempty EncKey] [Fintype AuthKey] [Nonempty AuthKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    {sampleEncKey : ProbComp EncKey} {sampleAuthKey : ProbComp AuthKey}
    {sampleSalt : ProbComp Salt} {sampleFullTag : ProbComp (BitVec fullBits)}
    (hEnc : ProbComp.eval sampleEncKey = PMF.uniformOfFintype EncKey)
    (hAuth : ProbComp.eval sampleAuthKey = PMF.uniformOfFintype AuthKey)
    (hSalt : ProbComp.eval sampleSalt = PMF.uniformOfFintype Salt)
    (hTag : ProbComp.eval sampleFullTag = PMF.uniformOfFintype (BitVec fullBits))
    (j : Fin u) (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    ProbComp.eval (PRF.prfExperiment sampleAuthKey S.fullMac
        (muTruncTagToMAC S sampleEncKey sampleAuthKey sampleSalt sampleFullTag j A) true) =
      macHybrid S A (j.val + 1) := by
  simp only [PRF.prfExperiment, ↓reduceIte, muTruncTagToMAC, macHybrid, ProbComp.eval_map,
    ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_map, ProbOracleComp.runWith_simulateState, ProbComp.eval_replicateFin,
    hEnc, hSalt, hAuth, PMF.pi_uniformOfFintype, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def, Prod.map_fst]
  pmf_swap with encKeys salts authKeys
  rw [show (fun _ => none) = mergeMacCaches j ([], []) from
    funext fun _ => by simp [mergeMacCaches]]
  refine ProbOracleComp.runWith_map_fst_of_represent _ (lazyMacCacheOracle S authKeys (j.val + 1))
    (mergeMacCaches j) (fun ⟨i, x⟩ ⟨cLt, cJ⟩ => ?_)
    (muTruncTagToMultiMAC S encKeys salts A) ([], [])
  simp only [StateT.run, muTruncTagMACHandler, lazyMacCacheOracle]
  by_cases hlt : i.val < j.val
  · simp only [hlt, Nat.lt_succ_of_lt hlt, ↓reduceIte, ProbOracleComp.runWith_sample, memoize,
      mergeMacCaches]
    cases List.lookup (i, x) cLt <;>
      simp [hTag, PMF.map_comp, Function.comp_def, mergeMacCaches_cons_lt j hlt]
  · by_cases heq : i = j
    · subst heq
      simp only [hlt, Nat.lt_succ_self, ↓reduceIte, ProbOracleComp.runWith_map,
        ProbOracleComp.runWith_query, memoize, mergeMacCaches]
      cases List.lookup x cJ <;>
        simp [ProbComp.eval_uniform, PMF.map_comp, Function.comp_def, mergeMacCaches_cons_eq]
    · simp [hlt, heq, show ¬ i.val < j.val + 1 by omega, ProbOracleComp.runWith_pure]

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

/-- Finite set of `(user, authIn)` keys reachable by `A` at fixed `(encKeys, salts)`. -/
private noncomputable def queriedAuthSet [DecidableEq AuthIn] {α : Type}
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt) :
    ProbOracleComp (muTruncTagSpec u CTR AAD PT CT τ) α → Finset (Fin u × AuthIn)
  | .pure _ => ∅
  | .liftBind (.inl m) cont =>
      Finset.univ.biUnion fun r : Fin (m + 1) => queriedAuthSet S encKeys salts (cont r)
  | .liftBind (.inr (.inl eq)) cont =>
      let nonce := S.deriveNonce (salts eq.user) eq.ctr
      let ct := S.enc (encKeys eq.user) nonce eq.pt
      insert (eq.user, S.authInput nonce eq.aad ct)
        (Finset.univ.biUnion fun tag : BitVec τ => queriedAuthSet S encKeys salts (cont (ct, tag)))
  | .liftBind (.inr (.inr vq)) cont =>
      let nonce := S.deriveNonce (salts vq.user) vq.ctr
      insert (vq.user, S.authInput nonce vq.aad vq.ct)
        (Finset.univ.biUnion fun b : Bool => queriedAuthSet S encKeys salts (cont b))

private theorem queriesSatisfy_muTruncTagToMultiMAC [DecidableEq CTR] [DecidableEq AAD]
    [DecidableEq CT] [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt)
    {Q : Finset (Fin u × AuthIn)} {α : Type}
    (prog : ProbOracleComp (muTruncTagSpec u CTR AAD PT CT τ) α)
    (hQ : queriedAuthSet S encKeys salts prog ⊆ Q) (st : MuTruncTagState u CTR AAD CT τ) :
    ((ProbOracleComp.simulateState (muTruncTagMultiMACHandler S encKeys salts) prog).run
        st).QueriesSatisfy (· ∈ Q) := by
  induction prog generalizing st with
  | pure a => exact OracleComp.QueriesSatisfy.pure _
  | liftBind q cont ih =>
    rcases q with m | (eq | vq)
    · exact OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun r =>
        ih r ((Finset.subset_biUnion_of_mem _ (Finset.mem_univ r)).trans hQ) st⟩
    · exact OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hQ (Finset.mem_insert_self _ _), fun t =>
        ih _ (((Finset.subset_biUnion_of_mem _ (Finset.mem_univ (t.truncate τ))).trans
          (Finset.subset_insert _ _)).trans hQ) _⟩
    · exact OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hQ (Finset.mem_insert_self _ _), fun t =>
        ih _ (((Finset.subset_biUnion_of_mem _
          (Finset.mem_univ (decide (t.truncate τ = vq.tag)))).trans
          (Finset.subset_insert _ _)).trans hQ) _⟩

private theorem queriesSatisfy_muTruncTagToVq [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt) {Q : Finset (Fin u × AuthIn)}
    (prog : MuTruncTagAdversary u CTR AAD PT CT τ) (hQ : queriedAuthSet S encKeys salts prog ⊆ Q) :
    (muTruncTagToVq S encKeys salts prog ()).QueriesSatisfy
      (Sum.elim (· ∈ Q) (fun p => p.1 ∈ Q)) := by
  induction prog using ProbOracleComp.induction with
  | pure _ => exact OracleComp.QueriesSatisfy.pure _
  | sample_bind _ _ ih =>
    simp only [muTruncTagToVq, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_sample]
    exact OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨trivial, fun r =>
      ih r ((Finset.subset_biUnion_of_mem _ (Finset.mem_univ r)).trans hQ)⟩
  | query_bind q _ ih =>
    rcases q with eq | vq <;>
      simp only [muTruncTagToVq, ProbOracleComp.simulate_bind, ProbOracleComp.simulate_query] <;>
      exact OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨hQ (Finset.mem_insert_self _ _), fun r =>
        ih _ (((Finset.subset_biUnion_of_mem _ (Finset.mem_univ r)).trans
          (Finset.subset_insert _ _)).trans hQ)⟩

private def restrictEnc {D : Type} [DecidableEq D] (Q : Finset D) (p : D) :
    Option { x // x ∈ Q } :=
  if h : p ∈ Q then some ⟨p, h⟩ else none

private def restrictVq {D : Type} [DecidableEq D] (Q : Finset D)
    (B : ProbOracleComp (forgeVqSpec D (BitVec τ)) Unit) :
    ProbOracleComp (forgeVqSpec (Option { p : D // p ∈ Q }) (BitVec τ)) Unit :=
  ProbOracleComp.simulate
    (fun q =>
      match q with
      | Sum.inl p => ProbOracleComp.query
          (spec := forgeVqSpec (Option { x // x ∈ Q }) (BitVec τ)) (Sum.inl (restrictEnc Q p))
      | Sum.inr (p, t) => ProbOracleComp.query
          (spec := forgeVqSpec (Option { x // x ∈ Q }) (BitVec τ)) (Sum.inr (restrictEnc Q p, t)))
    B

private theorem isVerificationQueryBounded_restrictVq {D : Type} [DecidableEq D]
    (Q : Finset D) {B : ProbOracleComp (forgeVqSpec D (BitVec τ)) Unit} {q_v : ℕ}
    (hV : IsVerificationQueryBounded B q_v) :
    IsVerificationQueryBounded (restrictVq Q B) q_v := by
  unfold restrictVq ProbOracleComp.simulate
  rw [OracleComp.substitute_eq_interpret]
  refine hV.interpret fun q => ?_
  rcases q with m | (p | ⟨p, t⟩)
  · exact ProbOracleComp.isCostBounded_sample _ (ProbComp.unifFin m)
  · exact (OracleComp.IsCostBounded.query (q := Sum.inr (Sum.inl _))).mono (by simp)
  · exact (OracleComp.IsCostBounded.query (q := Sum.inr (Sum.inr _))).mono (by simp)

private theorem runWith_memoize_enc_eq_lazyMac {D' : Type} [DecidableEq D'] [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (authKeys : Fin u → AuthKey) (Q : Finset (Fin u × AuthIn))
    (enc : Fin u × AuthIn → D') (henc : ∀ p, ∀ q ∈ Q, enc p = enc q → p = q)
    (prog : ProbOracleComp (fun _ : Fin u × AuthIn => BitVec fullBits) Bool)
    (hQ : prog.QueriesSatisfy (· ∈ Q)) :
    (ProbOracleComp.runWith (fun q => ProbOracleComp.runWith
      (memoize fun _ : D' => PMF.uniformOfFintype (BitVec fullBits))
      (ProbOracleComp.query (enc q))) prog []).map Prod.fst =
      (ProbOracleComp.runWith (lazyMacCacheOracle S authKeys u) prog (fun _ => none)).map
        Prod.fst := by
  let rep (c : List (D' × BitVec fullBits)) : Fin u × AuthIn → Option (BitVec fullBits) :=
    fun p => List.lookup (enc p) c
  have h := ProbOracleComp.runWith_map_fst_simulation_of_queries
    (fun q => ProbOracleComp.runWith
      (memoize fun _ : D' => PMF.uniformOfFintype (BitVec fullBits))
      (ProbOracleComp.query (enc q)))
    (lazyMacCacheOracle S authKeys u) (fun c => PMF.pure (rep c)) (· ∈ Q) (fun _ => True)
    (fun _ _ _ _ _ _ _ => trivial) (fun ⟨i, x⟩ c hq _ => ?_) prog [] hQ trivial
  · simpa [rep] using h
  · simp only [ProbOracleComp.runWith_query, memoize, lazyMacCacheOracle, i.isLt, ↓reduceIte,
      PMF.pure_bind, rep]
    cases hlook : List.lookup (enc (i, x)) c with
    | some v => simp [pmf_norm]
    | none =>
      simp only [pmf_norm, PMF.bind_bind, PMF.pure_bind, PMF.map]
      refine congrArg (PMF.bind _) (funext fun v => congrArg PMF.pure (Prod.ext rfl ?_))
      funext p
      by_cases hpq : p = (i, x)
      · subst hpq
        simp
      · have hne : enc p ≠ enc (i, x) := fun he => hpq (henc p (i, x) hq he)
        simp [List.lookup_cons, beq_eq_false_iff_ne.mpr hne, Function.update_of_ne hpq]

private theorem runWith_lazyMac_eq_ideal_restrict
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt) (authKeys : Fin u → AuthKey)
    (A : MuTruncTagAdversary u CTR AAD PT CT τ) :
    let Q := queriedAuthSet S encKeys salts A
    let progSub : ProbOracleComp (fun _ : Option { p : Fin u × AuthIn // p ∈ Q } =>
        BitVec fullBits) Bool :=
      ProbOracleComp.simulate (fun p => ProbOracleComp.query (restrictEnc Q p))
        (muTruncTagToMultiMAC S encKeys salts A)
    (ProbOracleComp.runWith (lazyMacCacheOracle S authKeys u)
        (muTruncTagToMultiMAC S encKeys salts A) (fun _ => none)).map Prod.fst =
      ProbComp.eval (PRF.idealExperiment progSub) := by
  intro Q progSub
  rw [PRF.eval_idealExperiment_eq_runWith_memoize, show progSub = _ from rfl,
    ProbOracleComp.runWith_simulate]
  refine (runWith_memoize_enc_eq_lazyMac S authKeys Q (restrictEnc Q) (fun p q hq he => ?_) _
    ((queriesSatisfy_muTruncTagToMultiMAC S encKeys salts A (Finset.Subset.refl _)
      ⟨[], false⟩).bind fun _ => OracleComp.QueriesSatisfy.pure _)).symm
  simp only [restrictEnc, hq, ↓reduceDIte] at he
  split_ifs at he with hp
  exact congrArg Subtype.val (Option.some.inj he)

private theorem decide_not_mem_log_eq_map_proj
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    {validAuth : Set (CTR × AAD × CT)}
    (hAuthInj : ∀ s : Salt,
      Set.InjOn (fun ((ctr, aad, ct) : CTR × AAD × CT) =>
        S.authInput (S.deriveNonce s ctr) aad ct) validAuth)
    (salts : Fin u → Salt) (log : List (MuVerQuery u CTR AAD CT τ))
    (vq : MuVerQuery u CTR AAD CT τ)
    (hlog : ∀ e ∈ log, (e.ctr, e.aad, e.ct) ∈ validAuth)
    (hvq : (vq.ctr, vq.aad, vq.ct) ∈ validAuth) :
    let proj : MuVerQuery u CTR AAD CT τ → (Fin u × AuthIn) × BitVec τ :=
      fun q => ((q.user, S.authInput (S.deriveNonce (salts q.user) q.ctr) q.aad q.ct), q.tag)
    decide (vq ∉ log) = decide (proj vq ∉ log.reverse.map proj) := by
  intro proj
  refine decide_eq_decide.mpr (not_congr
    ⟨fun hm => List.mem_map.mpr ⟨vq, List.mem_reverse.mpr hm, rfl⟩, fun hm => ?_⟩)
  rcases List.mem_map.mp hm with ⟨⟨u₁, c₁, a₁, t₁, g₁⟩, he, hpe⟩
  have he' := List.mem_reverse.mp he
  rcases vq with ⟨u₂, c₂, a₂, t₂, g₂⟩
  simp only [proj, Prod.mk.injEq] at hpe
  rcases hpe with ⟨⟨rfl, hauth⟩, rfl⟩
  obtain ⟨rfl, rfl, rfl⟩ := by
    simpa only [Prod.mk.injEq] using hAuthInj (salts _) (hlog _ he') hvq hauth
  exact he'

private theorem decide_not_mem_map_enc {D : Type} [DecidableEq D] (Q : Finset D)
    (log : List (D × BitVec τ)) (m : D) (σ : BitVec τ)
    (hlog : ∀ e ∈ log, e.1 ∈ Q) (hm : m ∈ Q)
    [d : Decidable ((restrictEnc Q m, σ) ∉ log.map (Prod.map (restrictEnc Q) id))] :
    decide ((m, σ) ∉ log) =
      @decide ((restrictEnc Q m, σ) ∉ log.map (Prod.map (restrictEnc Q) id)) d := by
  refine decide_eq_decide.mpr (not_congr
    ⟨fun h => List.mem_map.mpr ⟨(m, σ), h, rfl⟩, fun h => ?_⟩)
  rcases List.mem_map.mp h with ⟨⟨m', σ'⟩, hm', heq⟩
  simp only [Prod.map, id_eq, Prod.mk.injEq, restrictEnc, hlog _ hm', hm, ↓reduceDIte,
    Option.some.injEq, Subtype.mk.injEq] at heq
  rcases heq with ⟨rfl, rfl⟩
  exact hm'

private theorem runWith_bind_pure_of_simulation {Query : Type} {spec : Query → Type}
    {State State' α β : Type}
    (oracle : (q : Query) → StateT State PMF (spec q))
    (oracle' : (q : Query) → StateT State' PMF (spec q))
    (mapSt : State → State') (out : State → β) (out' : State' → β)
    (hout : ∀ s, out' (mapSt s) = out s)
    (queryInv : Query → Prop) (invariant : State → Prop)
    (preserve : ∀ q s, queryInv q → invariant s → ∀ a s',
      (a, s') ∈ (oracle q s).support → invariant s')
    (step : ∀ q s, queryInv q → invariant s →
      (oracle q s).bind (fun (a, s') => PMF.pure (a, mapSt s')) = oracle' q (mapSt s))
    (prog : ProbOracleComp spec α) (s : State) (hprog : prog.QueriesSatisfy queryInv)
    (hs : invariant s) :
    (ProbOracleComp.runWith oracle prog s).bind (fun p => PMF.pure (out p.2)) =
      (ProbOracleComp.runWith oracle' prog (mapSt s)).bind (fun p => PMF.pure (out' p.2)) := by
  have h := ProbOracleComp.runWith_simulation_of_queries oracle oracle'
    (fun st => PMF.pure (mapSt st)) queryInv invariant preserve
    (fun q st hq hst => by simpa [PMF.pure_map, PMF.pure_bind] using step q st hq hst)
    prog s hprog hs
  simpa [PMF.bind_bind, PMF.pure_bind, PMF.pure_map, hout] using
    congrArg (fun μ => μ.bind fun p => PMF.pure (out' p.2)) h

private theorem eval_muTruncTagRunWith_eq_vqForge
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    [Inhabited (BitVec τ)]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    {validAuth : Set (CTR × AAD × CT)}
    (hAuthInj : ∀ s : Salt,
      Set.InjOn (fun ((ctr, aad, ct) : CTR × AAD × CT) =>
        S.authInput (S.deriveNonce s ctr) aad ct) validAuth)
    (encKeys : Fin u → EncKey) (salts : Fin u → Salt)
    (f : Fin u × AuthIn → BitVec τ) (A : MuTruncTagAdversary u CTR AAD PT CT τ)
    (hValid : A.QueriesSatisfy (Sum.elim
      (fun eq => ∀ ek s, (eq.ctr, eq.aad, S.enc ek (S.deriveNonce s eq.ctr) eq.pt) ∈ validAuth)
      (fun vq => (vq.ctr, vq.aad, vq.ct) ∈ validAuth))) :
    ProbComp.eval (muTruncTagRunWith S encKeys salts (fun i x => f (i, x)) A) =
      ProbComp.eval
        (vqForgeExperiment (pure ((), f))
          (Signer.ofSign fun g m => pure (g m))
          (fun _ g m σ => decide (g m = σ))
          (muTruncTagToVq S encKeys salts A)) := by
  let proj (q : MuVerQuery u CTR AAD CT τ) :=
    ((q.user, S.authInput (S.deriveNonce (salts q.user) q.ctr) q.aad q.ct), q.tag)
  simp only [muTruncTagRunWith, vqForgeExperiment, vqForgeExperimentWithFreshness,
    ProbOracleComp.eval_runState, pmf_norm, muTruncTagToVq, ProbOracleComp.runWith_simulate]
  refine runWith_bind_pure_of_simulation _ _
    (fun st : MuTruncTagState u CTR AAD CT τ => VqOracleState.mk (st.log.reverse.map proj) st.won)
    (·.won) (·.won) (fun _ => rfl) _ (fun st => ∀ e ∈ st.log, (e.ctr, e.aad, e.ct) ∈ validAuth)
    ?_ ?_ A ⟨[], false⟩ hValid (by simp)
  · rintro (eq | vq) st hq hst a st' hmem <;>
      simp only [muTruncTagOracleWith, ProbComp.eval_pure, PMF.mem_support_pure_iff] at hmem
    · exact (Prod.mk.inj hmem).2 ▸ fun e he => (List.mem_cons.mp he).elim
        (· ▸ hq (encKeys eq.user) (salts eq.user)) (hst e)
    · exact (Prod.mk.inj hmem).2 ▸ hst
  · rintro (eq | vq) st hq hst
    · simp [muTruncTagOracleWith, proj, vqOracleWithFreshness, Signer.ofSign, pmf_norm,
        ProbOracleComp.runWith_query]
    · simp only [Sum.elim_inr, ProbOracleComp.runWith_query, muTruncTagOracleWith,
        vqOracleWithFreshness, freshPair, ProbComp.eval_pure, pmf_norm,
        decide_not_mem_log_eq_map_proj S hAuthInj salts st.log vq hst hq, proj]

private theorem eval_vqForge_restrict {D : Type} [DecidableEq D] [Inhabited (BitVec τ)]
    (Q : Finset D) (g : Option { p : D // p ∈ Q } → BitVec τ)
    (B : ProbOracleComp (forgeVqSpec D (BitVec τ)) Unit)
    (hB : B.QueriesSatisfy (Sum.elim (· ∈ Q) (fun p => p.1 ∈ Q))) :
    ProbComp.eval (vqForgeExperiment (pure ((), fun p => g (restrictEnc Q p)))
        (Signer.ofSign fun f m => pure (f m)) (fun _ f m σ => decide (f m = σ)) (fun () => B)) =
      ProbComp.eval (vqForgeExperiment (pure ((), g))
        (Signer.ofSign fun f m => pure (f m)) (fun _ f m σ => decide (f m = σ))
        (fun () => restrictVq Q B)) := by
  simp only [vqForgeExperiment, vqForgeExperimentWithFreshness, ProbOracleComp.eval_runState,
    pmf_norm, restrictVq, ProbOracleComp.runWith_simulate]
  refine runWith_bind_pure_of_simulation _ _ (fun st : VqOracleState D (BitVec τ) =>
    VqOracleState.mk (st.log.map (Prod.map (restrictEnc Q) id)) st.won) (·.won) (·.won)
    (fun _ => rfl) _ (fun st => ∀ e ∈ st.log, e.1 ∈ Q) ?_ ?_ B ⟨[], false⟩ hB (by simp)
  · rintro (m | ⟨m, σ⟩) st hq hst a st' hmem <;> simp only [vqOracleWithFreshness,
      ProbOracleComp.logOracle_run, Signer.ofSign, ProbComp.eval_pure, ProbComp.eval_map,
      PMF.mem_support_pure_iff, Prod.mk.injEq, pmf_norm] at hmem
    · exact hmem.2 ▸ fun e he => (List.mem_append.mp he).elim (hst e) (List.mem_singleton.mp · ▸ hq)
    · exact hmem.2 ▸ hst
  · rintro (m | ⟨m, σ⟩) st hq hst
    · simp [vqOracleWithFreshness, Signer.ofSign, ProbOracleComp.runWith_query, pmf_norm]
    · simp [ProbOracleComp.runWith_query, vqOracleWithFreshness, freshPair, pmf_norm,
        decide_not_mem_map_enc Q st.log m σ hst hq]

private theorem succProbability_macHybrid_u_le
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    [Fintype EncKey] [Nonempty EncKey] [Fintype AuthKey] [Nonempty AuthKey]
    [Fintype Salt] [Nonempty Salt]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hτ : τ ≤ fullBits)
    {validAuth : Set (CTR × AAD × CT)}
    (hAuthInj : ∀ s : Salt,
      Set.InjOn (fun ((ctr, aad, ct) : CTR × AAD × CT) =>
        S.authInput (S.deriveNonce s ctr) aad ct) validAuth)
    {A : MuTruncTagAdversary u CTR AAD PT CT τ} {q_v : ℕ}
    (hV : IsMuVerQueryBounded A q_v)
    (hValid : A.QueriesSatisfy (Sum.elim
      (fun eq => ∀ ek s, (eq.ctr, eq.aad, S.enc ek (S.deriveNonce s eq.ctr) eq.pt) ∈ validAuth)
      (fun vq => (vq.ctr, vq.aad, vq.ct) ∈ validAuth))) :
    Game.succProbability (macHybrid S A u) ≤ (q_v : ℝ≥0) / (2 ^ τ : ℝ≥0) := by
  have henn : macHybrid S A u true ≤ ((q_v : ℝ≥0) / (2 ^ τ : ℝ≥0) : ℝ≥0) := by
    refine PMF.bind_apply_le_on_support _ fun encKeys _ => PMF.bind_apply_le_on_support _ fun
      salts _ => PMF.bind_apply_le_on_support _ fun authKeys _ => ?_
    let Q := queriedAuthSet S encKeys salts A
    let D' := Option { p : Fin u × AuthIn // p ∈ Q }
    have hle := succProbability_vqForgeExperiment_prf_le (id : (D' → BitVec τ) → D' → BitVec τ) q_v
      (A := fun () => restrictVq Q (muTruncTagToVq S encKeys salts A ()))
      (isVerificationQueryBounded_restrictVq Q (isVerificationQueryBounded_muTruncTagToVq S
        encKeys salts hV))
    simp only [Experiment.succProbability, PRF.advantage, PRF.realExperiment, PRF.idealExperiment,
      Game.advantage_self, zero_add, FinEnum.card_eq_fintypeCard.symm.trans (FinEnum.card_bitVec τ),
      Nat.cast_pow, Nat.cast_ofNat, id_eq] at hle
    refine (congrArg (fun μ : PMF Bool => μ true) ?_).trans_le
      ((ENNReal.coe_toNNReal (PMF.apply_ne_top _ true)).symm.trans_le (ENNReal.coe_le_coe.mpr hle))
    rw [runWith_lazyMac_eq_ideal_restrict S encKeys salts authKeys A, PRF.eval_idealExperiment]
    simp only [ProbOracleComp.interpret_simulate, ProbOracleComp.interpret_query,
      interpret_muTruncTagToMultiMAC, vqForgeExperiment, vqForgeExperimentWithFreshness,
      pmf_norm, ProbComp.eval_uniform]
    rw [← uniformOfFintype_map_truncate_fn (D := D') hτ, PMF.bind_map]
    refine congrArg (PMF.bind _) (funext fun g => ?_)
    let _ : Inhabited (BitVec τ) := Classical.inhabited_of_nonempty inferInstance
    simpa only [vqForgeExperiment, vqForgeExperimentWithFreshness, pmf_norm, Function.comp_def]
      using (eval_muTruncTagRunWith_eq_vqForge S hAuthInj encKeys salts
        (fun p => (g (restrictEnc Q p)).truncate τ) A hValid).trans
        (eval_vqForge_restrict Q (fun q => (g q).truncate τ) (muTruncTagToVq S encKeys salts A ())
          (queriesSatisfy_muTruncTagToVq S encKeys salts A (Finset.Subset.refl _)))
  ennreal_to_nnreal [Game.succProbability] using henn

private theorem prf_hybrid_bound {u : ℕ} {K D R : Type} [DecidableEq D] [Fintype R] [Nonempty R]
    {H : ℕ → Game} {sampleK : ProbComp K} {F : K → D → R} {B : Fin u → PRF.Adversary D R}
    (hReal : ∀ j : Fin u, ProbComp.eval (PRF.prfExperiment sampleK F (B j) false) = H j.val)
    (hIdeal : ∀ j : Fin u, ProbComp.eval (PRF.prfExperiment sampleK F (B j) true) = H (j.val + 1)) :
    Game.advantage (H 0) (H u) ≤ ∑ j : Fin u, PRF.prfAdvantage sampleK F (B j) := by
  hybrid_step
  intro j
  dsimp only [PRF.prfAdvantage, Experiment.advantage]
  rw [hReal j, hIdeal j]

/-- **Multi-User Truncated-Tag Forgery Security Reduction for RFC 9605 SFrame**:
for `u` independent SFrame users, `τ ≤ fullBits`, domain-separated key/salt labels
`S.keyLabel j ≠ S.saltLabel j`, uniform-preserving `S.splitKey` / `S.toSalt`, and nonce+AAD framing
injective (`Set.InjOn`) on an admissible domain `validAuth`, any adversary making at most `q_v`
verification queries and querying within `validAuth` wins `muTruncTagGame` with probability at most:
`∑ j : Fin u, PRF.prfAdvantage sampleBaseKey S.extract (muTruncTagToExtract ... j A) +`
`∑ j : Fin u, PRF.prfAdvantage samplePRK S.expand (muTruncTagToExpand ... j A) +`
`∑ j : Fin u, PRF.prfAdvantage sampleAuthKey S.fullMac (muTruncTagToMAC ... j A) +`
`q_v / 2 ^ τ` (with **no `u` factor** on `q_v / 2 ^ τ`, and without requiring `[Fintype]` on
`ExtractLabel`, `ExpandLabel`, `CTR`, `AAD`, `CT`, or `AuthIn`). -/
theorem succProbability_muTruncTagGame_le
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    [Fintype BaseKey] [Nonempty BaseKey] [DecidableEq ExtractLabel]
    [Fintype PRK] [Nonempty PRK] [DecidableEq ExpandLabel]
    [Fintype KeyOut] [Nonempty KeyOut] [Fintype EncKey] [Nonempty EncKey]
    [Fintype AuthKey] [Nonempty AuthKey] [Fintype Salt] [Nonempty Salt]
    (S : SFrameEtMScheme u fullBits τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hτ : τ ≤ fullBits)
    (hLabelNe : ∀ j : Fin u, S.keyLabel j ≠ S.saltLabel j)
    (hSplitKey : (PMF.uniformOfFintype KeyOut).map S.splitKey =
      PMF.uniformOfFintype (EncKey × AuthKey))
    (hToSalt : (PMF.uniformOfFintype KeyOut).map S.toSalt = PMF.uniformOfFintype Salt)
    {validAuth : Set (CTR × AAD × CT)}
    (hAuthInj : ∀ s : Salt,
      Set.InjOn (fun ((ctr, aad, ct) : CTR × AAD × CT) =>
        S.authInput (S.deriveNonce s ctr) aad ct) validAuth)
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
    (hV : IsMuVerQueryBounded A q_v)
    (hValid : A.QueriesSatisfy (Sum.elim
      (fun eq => ∀ ek s, (eq.ctr, eq.aad, S.enc ek (S.deriveNonce s eq.ctr) eq.pt) ∈ validAuth)
      (fun vq => (vq.ctr, vq.aad, vq.ct) ∈ validAuth))) :
    Experiment.succProbability (muTruncTagGame S sampleBaseKey A) ≤
      (∑ j : Fin u, PRF.prfAdvantage sampleBaseKey S.extract
        (muTruncTagToExtract S sampleBaseKey samplePRK j A)) +
      (∑ j : Fin u, PRF.prfAdvantage samplePRK S.expand
        (muTruncTagToExpand S samplePRK sampleEncKey sampleAuthKey sampleSalt j A)) +
      (∑ j : Fin u, PRF.prfAdvantage sampleAuthKey S.fullMac
        (muTruncTagToMAC S sampleEncKey sampleAuthKey sampleSalt sampleFullTag j A)) +
      (q_v : ℝ≥0) / (2 ^ τ : ℝ≥0) := by
  have h1 := prf_hybrid_bound (eval_real_muTruncTagToExtract S hBase hPRK · A)
    (eval_ideal_muTruncTagToExtract S hBase hPRK · A)
  have h2 := prf_hybrid_bound (eval_real_muTruncTagToExpand S hPRK hEnc hAuth hSalt · A)
    (fun j => eval_ideal_muTruncTagToExpand S j (hLabelNe j) hSplitKey hToSalt hPRK hEnc hAuth
      hSalt A)
  have h3 := prf_hybrid_bound (eval_real_muTruncTagToMAC S hEnc hAuth hSalt hTag · A)
    (eval_ideal_muTruncTagToMAC S hEnc hAuth hSalt hTag · A)
  rw [Experiment.succProbability, eval_muTruncTagGame_eq_extractHybrid_zero S hBase A]
  game_trans [expandHybrid S A 0, macHybrid S A 0, macHybrid S A u] using
    [extractHybrid_u_eq_expandHybrid_zero S A ▸ h1, expandHybrid_u_eq_macHybrid_zero S A ▸ h2,
      h3, succProbability_macHybrid_u_le S hτ hAuthInj hV hValid]

/-- **RFC 9605 Section 4.5.1 truncated-tag profiles (`τ ∈ {32, 64, 80}`, `fullBits = 256`)**:
instantiates `succProbability_muTruncTagGame_le` at the exact RFC 9605 HMAC-SHA-256 tag widths
`τ = 32` (`0x0003`), `τ = 64` (`0x0002`), and `τ = 80` (`0x0001`), where `τ ≤ 256` discharges
automatically. -/
theorem succProbability_muTruncTagGame_rfc9605_profile
    [DecidableEq CTR] [DecidableEq AAD] [DecidableEq CT] [DecidableEq AuthIn]
    [Fintype BaseKey] [Nonempty BaseKey] [DecidableEq ExtractLabel]
    [Fintype PRK] [Nonempty PRK] [DecidableEq ExpandLabel]
    [Fintype KeyOut] [Nonempty KeyOut] [Fintype EncKey] [Nonempty EncKey]
    [Fintype AuthKey] [Nonempty AuthKey] [Fintype Salt] [Nonempty Salt]
    (hProfile : τ = 32 ∨ τ = 64 ∨ τ = 80)
    (S : SFrameEtMScheme u 256 τ BaseKey ExtractLabel PRK ExpandLabel KeyOut EncKey AuthKey
      Salt CTR Nonce AAD PT CT AuthIn)
    (hLabelNe : ∀ j : Fin u, S.keyLabel j ≠ S.saltLabel j)
    (hSplitKey : (PMF.uniformOfFintype KeyOut).map S.splitKey =
      PMF.uniformOfFintype (EncKey × AuthKey))
    (hToSalt : (PMF.uniformOfFintype KeyOut).map S.toSalt = PMF.uniformOfFintype Salt)
    {validAuth : Set (CTR × AAD × CT)}
    (hAuthInj : ∀ s : Salt,
      Set.InjOn (fun ((ctr, aad, ct) : CTR × AAD × CT) =>
        S.authInput (S.deriveNonce s ctr) aad ct) validAuth)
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
    (hV : IsMuVerQueryBounded A q_v)
    (hValid : A.QueriesSatisfy (Sum.elim
      (fun eq => ∀ ek s, (eq.ctr, eq.aad, S.enc ek (S.deriveNonce s eq.ctr) eq.pt) ∈ validAuth)
      (fun vq => (vq.ctr, vq.aad, vq.ct) ∈ validAuth))) :
    Experiment.succProbability (muTruncTagGame S sampleBaseKey A) ≤
      (∑ j : Fin u, PRF.prfAdvantage sampleBaseKey S.extract
        (muTruncTagToExtract S sampleBaseKey samplePRK j A)) +
      (∑ j : Fin u, PRF.prfAdvantage samplePRK S.expand
        (muTruncTagToExpand S samplePRK sampleEncKey sampleAuthKey sampleSalt j A)) +
      (∑ j : Fin u, PRF.prfAdvantage sampleAuthKey S.fullMac
        (muTruncTagToMAC S sampleEncKey sampleAuthKey sampleSalt sampleFullTag j A)) +
      (q_v : ℝ≥0) / (2 ^ τ : ℝ≥0) := by
  have hτ : τ ≤ 256 := by rcases hProfile with rfl | rfl | rfl <;> decide
  exact succProbability_muTruncTagGame_le S hτ hLabelNe hSplitKey hToSalt hAuthInj hBase hPRK
    hEnc hAuth hSalt hTag hV hValid

/-! ### Positive and negative boundary witnesses -/

/-- Positive witness: `succProbability_muTruncTagGame_rfc9605_profile` instantiates non-vacuously
at RFC 9605 profile `0x0003` (`τ = 32`, `fullBits = 256`) on infinite variable-length domains
(`CTR = ℕ`, `Nonce = BitVec 96`, `AAD = PT = CT = List UInt8`, `AuthIn = BitVec 96 × List UInt8 ×
List UInt8`) without `Fintype AuthIn` or global injectivity on `ℕ`. -/
private example :
    let S : SFrameEtMScheme 1 256 32 (BitVec 8) (List UInt8) (BitVec 8) (List UInt8)
        (BitVec 8 × BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) ℕ (BitVec 96)
        (List UInt8) (List UInt8) (List UInt8) (BitVec 96 × List UInt8 × List UInt8) :=
      { extract := fun k _ => k
        extractLabel := [0]
        expand := fun prk _ => (prk, prk)
        keyLabel := fun _ => [1]
        saltLabel := fun _ => [2]
        splitKey := id
        toSalt := Prod.fst
        deriveNonce := fun s ctr => BitVec.zeroExtend 96 s ^^^ BitVec.ofNat 96 ctr
        enc := fun _ _ pt => pt
        authInput := fun n aad ct => (n, aad, ct)
        fullMac := fun k x => BitVec.zeroExtend 256 (k ^^^ x.1.truncate 8) }
    let A : MuTruncTagAdversary 1 ℕ (List UInt8) (List UInt8) (List UInt8) 32 := do
      let r ← ProbOracleComp.query
        (spec := muTruncTagSpec 1 ℕ (List UInt8) (List UInt8) (List UInt8) 32)
        (Sum.inl ⟨0, 0, [1], [2]⟩)
      let _ ← ProbOracleComp.query
        (spec := muTruncTagSpec 1 ℕ (List UInt8) (List UInt8) (List UInt8) 32)
        (Sum.inr ⟨0, 1, [1], r.1, r.2 ^^^ 1#32⟩)
      pure ()
    Experiment.succProbability (muTruncTagGame S (ProbComp.uniform (BitVec 8)) A) ≤
      (∑ j : Fin 1, PRF.prfAdvantage (ProbComp.uniform (BitVec 8)) S.extract
        (muTruncTagToExtract S (ProbComp.uniform (BitVec 8)) (ProbComp.uniform (BitVec 8)) j A)) +
      (∑ j : Fin 1, PRF.prfAdvantage (ProbComp.uniform (BitVec 8)) S.expand
        (muTruncTagToExpand S (ProbComp.uniform (BitVec 8)) (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) (ProbComp.uniform (BitVec 8)) j A)) +
      (∑ j : Fin 1, PRF.prfAdvantage (ProbComp.uniform (BitVec 8)) S.fullMac
        (muTruncTagToMAC S (ProbComp.uniform (BitVec 8)) (ProbComp.uniform (BitVec 8))
          (ProbComp.uniform (BitVec 8)) (ProbComp.uniform (BitVec 256)) j A)) +
      (1 : ℝ≥0) / (2 ^ 32 : ℝ≥0) := by
  intro S A
  have hInj : ∀ s : BitVec 8, Set.InjOn (fun ((ctr, aad, ct) : ℕ × List UInt8 × List UInt8) =>
      S.authInput (S.deriveNonce s ctr) aad ct) {p | p.1 < 2 ^ 64} := by
    intro s ⟨c₁, a₁, t₁⟩ hc₁ ⟨c₂, a₂, t₂⟩ hc₂ h
    simp only [S, Prod.mk.injEq] at h
    have hx := congrArg (BitVec.zeroExtend 96 s ^^^ ·) h.1
    simp only [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor] at hx
    have hn := congrArg BitVec.toNat hx
    simp only [BitVec.toNat_ofNat] at hn
    exact Prod.ext (by simp only [Set.mem_ofPred_eq] at hc₁ hc₂; omega) (Prod.ext h.2.1 h.2.2)
  have hV : IsMuVerQueryBounded A 1 :=
    OracleComp.IsCostBounded.liftBind _ _ 1 fun _ =>
      OracleComp.IsCostBounded.liftBind _ _ 0 fun _ => OracleComp.IsCostBounded.pure () 0
  have hValid : A.QueriesSatisfy (Sum.elim
      (fun eq => ∀ ek s, (eq.ctr, eq.aad, S.enc ek (S.deriveNonce s eq.ctr) eq.pt) ∈
        {p : ℕ × List UInt8 × List UInt8 | p.1 < 2 ^ 64})
      (fun vq => (vq.ctr, vq.aad, vq.ct) ∈ {p : ℕ × List UInt8 × List UInt8 | p.1 < 2 ^ 64})) :=
    OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨fun _ _ => by norm_num, fun _ =>
      OracleComp.QueriesSatisfy.liftBind_iff.mpr ⟨by norm_num, fun _ =>
        OracleComp.QueriesSatisfy.pure _⟩⟩
  simpa only [Nat.cast_one] using
    succProbability_muTruncTagGame_rfc9605_profile (Or.inl rfl) S
      (fun _ => by dsimp [S]; decide) (by simp [S, PMF.map_id])
      PMF.uniformOfFintype_prod_map_fst hInj (ProbComp.eval_uniform _) (ProbComp.eval_uniform _)
      (ProbComp.eval_uniform _) (ProbComp.eval_uniform _) (ProbComp.eval_uniform _)
      (ProbComp.eval_uniform _) hV hValid

/-- Negative boundary witness: when an adversary violates the `Set.InjOn` counter domain by
replaying a tag at a counter that wraps modulo the nonce width (`ctr = 0` vs `ctr = 256` on an
8-bit nonce), `muTruncTagGame` is won with probability `1` using a single verification query. -/
private example :
    let S : SFrameEtMScheme 1 256 32 (BitVec 8) (List UInt8) (BitVec 8) (List UInt8)
        (BitVec 8 × BitVec 8) (BitVec 8) (BitVec 8) (BitVec 8) ℕ (BitVec 8)
        (List UInt8) (List UInt8) (List UInt8) (BitVec 8 × List UInt8 × List UInt8) :=
      { extract := fun k _ => k
        extractLabel := [0]
        expand := fun prk _ => (prk, prk)
        keyLabel := fun _ => [1]
        saltLabel := fun _ => [2]
        splitKey := id
        toSalt := Prod.fst
        deriveNonce := fun s ctr => s ^^^ BitVec.ofNat 8 ctr
        enc := fun _ _ pt => pt
        authInput := fun n aad ct => (n, aad, ct)
        fullMac := fun k x => BitVec.zeroExtend 256 (k ^^^ x.1) }
    let A : MuTruncTagAdversary 1 ℕ (List UInt8) (List UInt8) (List UInt8) 32 := do
      let r ← ProbOracleComp.query
        (spec := muTruncTagSpec 1 ℕ (List UInt8) (List UInt8) (List UInt8) 32)
        (Sum.inl ⟨0, 0, [], []⟩)
      let _ ← ProbOracleComp.query
        (spec := muTruncTagSpec 1 ℕ (List UInt8) (List UInt8) (List UInt8) 32)
        (Sum.inr ⟨0, 256, [], r.1, r.2⟩)
      pure ()
    IsMuVerQueryBounded A 1 ∧
      Experiment.succProbability (muTruncTagGame S (ProbComp.uniform (BitVec 8)) A) = 1 := by
  intro S A
  refine ⟨OracleComp.IsCostBounded.liftBind _ _ 1 fun _ =>
    OracleComp.IsCostBounded.liftBind _ _ 0 fun _ => OracleComp.IsCostBounded.pure () 0, ?_⟩
  have hwrap : BitVec.ofNat 8 256 = BitVec.ofNat 8 0 := by decide
  have hgame :
      ProbComp.eval (muTruncTagGame S (ProbComp.uniform (BitVec 8)) A) = PMF.pure true := by
    simp only [muTruncTagGame, muTruncTagRunWith, A, ProbComp.eval_bind,
      ProbOracleComp.eval_runState, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
      ProbOracleComp.runWith_pure, muTruncTagOracleWith, ProbComp.eval_pure, PMF.pure_bind, S,
      hwrap, decide_true, List.mem_singleton, Bool.true_and, Bool.false_or]
    have hne : ∀ t : BitVec 32,
        ({ user := (0 : Fin 1), ctr := 256, aad := [], ct := [], tag := t } :
            MuVerQuery 1 ℕ (List UInt8) (List UInt8) 32) ≠
          { user := 0, ctr := 0, aad := [], ct := [], tag := t } := fun t h => by
      cases h
    simp [hne, PMF.bind_const]
  simp [Experiment.succProbability, Game.succProbability, hgame]

end GameAndReductions

end Cslib.Crypto.Protocols.SFrame
